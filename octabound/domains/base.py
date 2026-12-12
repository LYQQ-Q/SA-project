"""Shared numeric helpers, Interval value object, LinearExpr, and AbstractDomain base."""

from __future__ import annotations

import math
from abc import ABC, abstractmethod
from dataclasses import dataclass
from typing import Dict, Iterable, List, Optional, Sequence, Tuple, Union

from ..frontend.ast_nodes import (
    ArraySubscript, BinaryOp, CallExpr, Expr, IntLit, NondetExpr,
    TernaryOp, UnaryOp, Var,
)

Bound = Union[int, float]  # int or math.inf / -math.inf
INF: float = math.inf
NEG_INF: float = -math.inf


def is_inf(x: Bound) -> bool:
    return isinstance(x, float) and math.isinf(x)


def add_bound(a: Bound, b: Bound) -> Bound:
    if a == INF or b == INF:
        if a == NEG_INF or b == NEG_INF:
            return INF  # conservative fallback for inf + (-inf)
        return INF
    if a == NEG_INF or b == NEG_INF:
        return NEG_INF
    return int(a) + int(b)


def sub_bound(a: Bound, b: Bound) -> Bound:
    return add_bound(a, neg_bound(b))


def neg_bound(a: Bound) -> Bound:
    if a == INF:
        return NEG_INF
    if a == NEG_INF:
        return INF
    return -int(a)


def mul_bound(a: Bound, b: Bound) -> Bound:
    if a == 0 or b == 0:
        return 0
    if is_inf(a) or is_inf(b):
        pos = (a > 0) == (b > 0)
        return INF if pos else NEG_INF
    return int(a) * int(b)


def c_div(a: int, b: int) -> int:
    """C99 integer division truncating toward zero."""
    q = abs(a) // abs(b)
    return -q if (a < 0) ^ (b < 0) else q


def div_bound(a: Bound, b: int) -> Bound:
    """Divide bound by non-zero finite integer b with C99 truncation toward zero."""
    assert b != 0
    if a == INF:
        return INF if b > 0 else NEG_INF
    if a == NEG_INF:
        return NEG_INF if b > 0 else INF
    return c_div(int(a), b)


def floor_div_int(a: Bound, b: int) -> Bound:
    """Floor division by positive integer b (used for integer inequality tightening)."""
    assert b > 0
    if is_inf(a):
        return a
    return int(a) // b


def fmt_bound(x: Bound) -> str:
    if x == INF:
        return "+inf"
    if x == NEG_INF:
        return "-inf"
    return str(int(x))


@dataclass(frozen=True)
class Interval:
    lo: Bound
    hi: Bound

    @staticmethod
    def top() -> "Interval":
        return Interval(NEG_INF, INF)

    @staticmethod
    def bottom() -> "Interval":
        return Interval(1, 0)

    @staticmethod
    def const(c: int) -> "Interval":
        return Interval(c, c)

    @property
    def is_bottom(self) -> bool:
        return self.lo > self.hi

    @property
    def is_top(self) -> bool:
        return self.lo == NEG_INF and self.hi == INF

    def is_const(self) -> Optional[int]:
        if not self.is_bottom and not is_inf(self.lo) and self.lo == self.hi:
            return int(self.lo)
        return None

    def join(self, other: "Interval") -> "Interval":
        if self.is_bottom:
            return other
        if other.is_bottom:
            return self
        return Interval(min(self.lo, other.lo), max(self.hi, other.hi))

    def meet(self, other: "Interval") -> "Interval":
        if self.is_bottom or other.is_bottom:
            return Interval.bottom()
        lo = max(self.lo, other.lo)
        hi = min(self.hi, other.hi)
        return Interval.bottom() if lo > hi else Interval(lo, hi)

    def leq(self, other: "Interval") -> bool:
        if self.is_bottom:
            return True
        if other.is_bottom:
            return False
        return other.lo <= self.lo and self.hi <= other.hi

    def __add__(self, other: "Interval") -> "Interval":
        if self.is_bottom or other.is_bottom:
            return Interval.bottom()
        return Interval(add_bound(self.lo, other.lo), add_bound(self.hi, other.hi))

    def __neg__(self) -> "Interval":
        if self.is_bottom:
            return Interval.bottom()
        return Interval(neg_bound(self.hi), neg_bound(self.lo))

    def __sub__(self, other: "Interval") -> "Interval":
        return self + (-other)

    def __mul__(self, other: "Interval") -> "Interval":
        if self.is_bottom or other.is_bottom:
            return Interval.bottom()
        prods = [
            mul_bound(self.lo, other.lo),
            mul_bound(self.lo, other.hi),
            mul_bound(self.hi, other.lo),
            mul_bound(self.hi, other.hi),
        ]
        return Interval(min(prods), max(prods))

    def c_truediv(self, other: "Interval") -> "Interval":
        if self.is_bottom or other.is_bottom:
            return Interval.bottom()
        # If divisor interval contains 0, split around 0 or conservatively return top
        if other.lo <= 0 <= other.hi:
            parts: List[Interval] = []
            if other.lo <= -1:
                parts.append(self.c_truediv(Interval(other.lo, -1)))
            if other.hi >= 1:
                parts.append(self.c_truediv(Interval(1, other.hi)))
            if not parts:
                return Interval.bottom()
            res = parts[0]
            for p in parts[1:]:
                res = res.join(p)
            return res
        # Divisor strictly positive or strictly negative
        d_lo = other.lo
        d_hi = other.hi
        cands: List[Bound] = []
        for num in (self.lo, self.hi):
            for den in (d_lo, d_hi):
                if is_inf(den):
                    cands.append(0)
                else:
                    cands.append(div_bound(num, int(den)))
        return Interval(min(cands), max(cands))

    def c_mod(self, other: "Interval") -> "Interval":
        if self.is_bottom or other.is_bottom:
            return Interval.bottom()
        c = other.is_const()
        if c is not None and c != 0:
            m = abs(c) - 1
            if self.lo >= 0:
                hi = min(self.hi, m) if not is_inf(self.hi) else m
                return Interval(0, hi)
            if self.hi <= 0:
                lo = max(self.lo, -m) if not is_inf(self.lo) else -m
                return Interval(lo, 0)
            return Interval(-m, m)
        if other.lo >= 1 and not is_inf(other.hi):
            m = int(other.hi) - 1
            if self.lo >= 0:
                return Interval(0, m)
            return Interval(-m, m)
        return Interval.top()

    def __str__(self) -> str:
        if self.is_bottom:
            return "bot"
        return f"[{fmt_bound(self.lo)}, {fmt_bound(self.hi)}]"


@dataclass(frozen=True)
class LinearExpr:
    """Exact integer linear expression: sum(coeffs[v] * v) + const."""
    coeffs: Dict[str, int]
    const: int = 0

    @staticmethod
    def zero() -> "LinearExpr":
        return LinearExpr({}, 0)

    @staticmethod
    def constant(c: int) -> "LinearExpr":
        return LinearExpr({}, c)

    @staticmethod
    def var(name: str, coeff: int = 1) -> "LinearExpr":
        return LinearExpr({name: coeff}, 0) if coeff != 0 else LinearExpr({}, 0)

    def add(self, other: "LinearExpr") -> "LinearExpr":
        merged = dict(self.coeffs)
        for v, c in other.coeffs.items():
            nv = merged.get(v, 0) + c
            if nv == 0:
                merged.pop(v, None)
            else:
                merged[v] = nv
        return LinearExpr(merged, self.const + other.const)

    def neg(self) -> "LinearExpr":
        return LinearExpr({v: -c for v, c in self.coeffs.items()}, -self.const)

    def sub(self, other: "LinearExpr") -> "LinearExpr":
        return self.add(other.neg())

    def scale(self, k: int) -> "LinearExpr":
        if k == 0:
            return LinearExpr.zero()
        return LinearExpr({v: c * k for v, c in self.coeffs.items()}, self.const * k)

    def __str__(self) -> str:
        parts: List[str] = []
        for v in sorted(self.coeffs):
            c = self.coeffs[v]
            if c == 1:
                parts.append(f"+{v}" if parts else v)
            elif c == -1:
                parts.append(f"-{v}")
            elif c > 0:
                parts.append(f"+{c}*{v}" if parts else f"{c}*{v}")
            else:
                parts.append(f"{c}*{v}")
        if self.const != 0 or not parts:
            if self.const > 0 and parts:
                parts.append(f"+{self.const}")
            else:
                parts.append(str(self.const))
        return "".join(parts)


def expr_to_linear(expr: Expr, known_vars: Optional[Iterable[str]] = None) -> Optional[LinearExpr]:
    """Convert an AST expression to LinearExpr if it is purely affine over variables."""
    if isinstance(expr, IntLit):
        return LinearExpr.constant(expr.value)
    if isinstance(expr, Var):
        if known_vars is not None and expr.name not in known_vars:
            return None
        return LinearExpr.var(expr.name)
    if isinstance(expr, UnaryOp):
        inner = expr_to_linear(expr.operand, known_vars)
        if inner is None:
            return None
        if expr.op == "+":
            return inner
        if expr.op == "-":
            return inner.neg()
        return None
    if isinstance(expr, BinaryOp):
        left = expr_to_linear(expr.left, known_vars)
        right = expr_to_linear(expr.right, known_vars)
        if left is None or right is None:
            return None
        if expr.op == "+":
            return left.add(right)
        if expr.op == "-":
            return left.sub(right)
        if expr.op == "*":
            if not left.coeffs:
                return right.scale(left.const)
            if not right.coeffs:
                return left.scale(right.const)
            return None
        return None
    return None


def match_midpoint_expr(expr: Expr, known_vars: Iterable[str]) -> Optional[Tuple[LinearExpr, LinearExpr]]:
    """Recognize sound midpoint patterns `(a + b) / 2` or `a + (b - a) / 2` or `(a + b) >> 1`.

    Returns `(lin_a, lin_b)` representing the two endpoints if matched.
    """
    if isinstance(expr, BinaryOp):
        # Pattern 1: (a + b) / 2  or  (a + b) >> 1
        if (
            (expr.op == "/" and isinstance(expr.right, IntLit) and expr.right.value == 2)
            or (expr.op == ">>" and isinstance(expr.right, IntLit) and expr.right.value == 1)
        ):
            if isinstance(expr.left, BinaryOp) and expr.left.op == "+":
                la = expr_to_linear(expr.left.left, known_vars)
                lb = expr_to_linear(expr.left.right, known_vars)
                if la is not None and lb is not None:
                    return la, lb
        # Pattern 2: a + (b - a) / 2  or  a + ((b - a) >> 1)
        if expr.op == "+":
            for base_e, div_e in ((expr.left, expr.right), (expr.right, expr.left)):
                if isinstance(div_e, BinaryOp) and (
                    (div_e.op == "/" and isinstance(div_e.right, IntLit) and div_e.right.value == 2)
                    or (div_e.op == ">>" and isinstance(div_e.right, IntLit) and div_e.right.value == 1)
                ):
                    if isinstance(div_e.left, BinaryOp) and div_e.left.op == "-":
                        la = expr_to_linear(base_e, known_vars)
                        lb = expr_to_linear(div_e.left.left, known_vars)
                        la2 = expr_to_linear(div_e.left.right, known_vars)
                        if la is not None and lb is not None and la2 is not None and la == la2:
                            return la, lb
    return None


class AbstractDomain(ABC):
    """Common interface for numerical abstract domains (Interval, Zone, Octagon)."""

    name: str = "base"

    @abstractmethod
    def copy(self) -> "AbstractDomain":
        ...

    @abstractmethod
    def is_bottom(self) -> bool:
        ...

    @abstractmethod
    def set_bottom(self) -> None:
        ...

    @abstractmethod
    def leq(self, other: "AbstractDomain") -> bool:
        ...

    @abstractmethod
    def join(self, other: "AbstractDomain") -> "AbstractDomain":
        ...

    @abstractmethod
    def widen(self, other: "AbstractDomain", thresholds: Sequence[int] = ()) -> "AbstractDomain":
        ...

    @abstractmethod
    def narrow(self, other: "AbstractDomain") -> "AbstractDomain":
        ...

    @abstractmethod
    def close(self) -> "AbstractDomain":
        """Return a canonical closed copy (no-op for Interval; closure for Zone/Octagon)."""
        ...

    @abstractmethod
    def forget(self, var: str) -> None:
        ...

    @abstractmethod
    def get_interval(self, var: str) -> Interval:
        ...

    @abstractmethod
    def upper_bound_linear(self, lin: LinearExpr) -> Bound:
        """Compute a sound upper bound for `lin` in this abstract state."""
        ...

    @abstractmethod
    def add_linear_le_zero(self, lin: LinearExpr) -> None:
        """Refine this state in-place with `lin <= 0`."""
        ...

    @abstractmethod
    def assign(self, var: str, expr: Expr) -> None:
        """Abstract transfer function for `var = expr`."""
        ...

    @abstractmethod
    def format_invariants(self, hide_internal: bool = True) -> List[str]:
        ...

    @abstractmethod
    def check_concrete_point(self, env: Dict[str, int]) -> Tuple[bool, Optional[str]]:
        """Check whether concrete valuation `env` satisfies all derived invariants (for soundness testing)."""
        ...

    # ------------------------------------------------------------------
    # Shared evaluation and guard helpers
    # ------------------------------------------------------------------

    def eval_interval(self, expr: Expr) -> Interval:
        """Soundly evaluate an arbitrary C expression to an Interval."""
        if self.is_bottom():
            return Interval.bottom()
        # First try linear exact evaluation (uses relational bounds in Zone/Octagon!)
        lin = expr_to_linear(expr)
        if lin is not None:
            ub = self.upper_bound_linear(lin)
            lb = neg_bound(self.upper_bound_linear(lin.neg()))
            if lb > ub:
                return Interval.bottom()
            return Interval(lb, ub)

        if isinstance(expr, IntLit):
            return Interval.const(expr.value)
        if isinstance(expr, Var):
            return self.get_interval(expr.name)
        if isinstance(expr, NondetExpr):
            return Interval(0, INF) if expr.non_negative else Interval.top()
        if isinstance(expr, (ArraySubscript, CallExpr)):
            return Interval.top()
        if isinstance(expr, UnaryOp):
            iv = self.eval_interval(expr.operand)
            if expr.op == "+":
                return iv
            if expr.op == "-":
                return -iv
            if expr.op == "!":
                if iv.lo == 0 and iv.hi == 0:
                    return Interval.const(1)
                if iv.lo > 0 or iv.hi < 0:
                    return Interval.const(0)
                return Interval(0, 1)
            return Interval.top()
        if isinstance(expr, BinaryOp):
            lv = self.eval_interval(expr.left)
            rv = self.eval_interval(expr.right)
            if expr.op == "+":
                return lv + rv
            if expr.op == "-":
                return lv - rv
            if expr.op == "*":
                return lv * rv
            if expr.op == "/":
                return lv.c_truediv(rv)
            if expr.op == "%":
                return lv.c_mod(rv)
            if expr.op == ">>":
                c = rv.is_const()
                if c is not None and 0 <= c <= 30 and lv.lo >= 0:
                    return lv.c_truediv(Interval.const(1 << c))
                return Interval.top()
            if expr.op == "<<":
                c = rv.is_const()
                if c is not None and 0 <= c <= 30:
                    return lv * Interval.const(1 << c)
                return Interval.top()
            if expr.op in ("<", "<=", ">", ">=", "==", "!=", "&&", "||"):
                return Interval(0, 1)
            return Interval.top()
        if isinstance(expr, TernaryOp):
            t_state = self.copy()
            t_state.guard_expr(expr.cond, negate=False)
            f_state = self.copy()
            f_state.guard_expr(expr.cond, negate=True)
            res = Interval.bottom()
            if not t_state.is_bottom():
                res = res.join(t_state.eval_interval(expr.then_expr))
            if not f_state.is_bottom():
                res = res.join(f_state.eval_interval(expr.else_expr))
            return res
        return Interval.top()

    def guard_expr(self, cond: Expr, negate: bool = False) -> None:
        """Refine state in-place with boolean condition `cond` (or `!cond` if negate=True)."""
        if self.is_bottom():
            return
        if isinstance(cond, UnaryOp) and cond.op == "!":
            self.guard_expr(cond.operand, negate=not negate)
            return
        if isinstance(cond, BinaryOp):
            if cond.op == "&&":
                if not negate:
                    self.guard_expr(cond.left, negate=False)
                    if not self.is_bottom():
                        self.guard_expr(cond.right, negate=False)
                else:
                    # !(A && B) == (!A) || (A && !B)
                    s1 = self.copy()
                    s1.guard_expr(cond.left, negate=True)
                    s2 = self.copy()
                    s2.guard_expr(cond.left, negate=False)
                    if not s2.is_bottom():
                        s2.guard_expr(cond.right, negate=True)
                    self._become(s1.join(s2))
                return
            if cond.op == "||":
                if not negate:
                    s1 = self.copy()
                    s1.guard_expr(cond.left, negate=False)
                    s2 = self.copy()
                    s2.guard_expr(cond.left, negate=True)
                    if not s2.is_bottom():
                        s2.guard_expr(cond.right, negate=False)
                    self._become(s1.join(s2))
                else:
                    self.guard_expr(cond.left, negate=True)
                    if not self.is_bottom():
                        self.guard_expr(cond.right, negate=True)
                return
            if cond.op in ("<", "<=", ">", ">=", "==", "!="):
                op = _negate_cmp(cond.op) if negate else cond.op
                self._guard_comparison(op, cond.left, cond.right)
                return

        # Truthiness guard: `if (e)` -> `e != 0`, `if (!e)` -> `e == 0`
        zero = IntLit(0, cond.loc)
        self._guard_comparison("==" if negate else "!=", cond, zero)

    def _guard_comparison(self, op: str, left: Expr, right: Expr) -> None:
        l_lin = expr_to_linear(left)
        r_lin = expr_to_linear(right)
        if l_lin is None or r_lin is None:
            # Soundly evaluate non-linear comparisons when constant/disjoint intervals decide them
            li = self.eval_interval(left)
            ri = self.eval_interval(right)
            if _intervals_contradict(op, li, ri):
                self.set_bottom()
            return
        diff = l_lin.sub(r_lin)  # left - right
        if op == "<=":
            self.add_linear_le_zero(diff)
        elif op == "<":
            # Integer strict inequality: left - right <= -1  <=>  left - right + 1 <= 0
            self.add_linear_le_zero(diff.add(LinearExpr.constant(1)))
        elif op == ">=":
            self.add_linear_le_zero(diff.neg())
        elif op == ">":
            self.add_linear_le_zero(diff.neg().add(LinearExpr.constant(1)))
        elif op == "==":
            self.add_linear_le_zero(diff)
            if not self.is_bottom():
                self.add_linear_le_zero(diff.neg())
        elif op == "!=":
            # left != right  <=>  (left <= right - 1) || (left >= right + 1)
            s1 = self.copy()
            s1.add_linear_le_zero(diff.add(LinearExpr.constant(1)))
            s2 = self.copy()
            s2.add_linear_le_zero(diff.neg().add(LinearExpr.constant(1)))
            self._become(s1.join(s2))

    @abstractmethod
    def _become(self, other: "AbstractDomain") -> None:
        """Overwrite self in-place with state from `other`."""
        ...

    def check_expr_holds(self, cond: Expr) -> str:
        """Return 'TRUE', 'FALSE', or 'UNKNOWN' for a boolean condition in this state."""
        if self.is_bottom():
            return "TRUE"  # vacuously true on unreachable state
        neg = self.copy()
        neg.guard_expr(cond, negate=True)
        if neg.is_bottom():
            return "TRUE"
        pos = self.copy()
        pos.guard_expr(cond, negate=False)
        if pos.is_bottom():
            return "FALSE"
        return "UNKNOWN"


def _negate_cmp(op: str) -> str:
    return {
        "<": ">=", "<=": ">", ">": "<=", ">=": "<", "==": "!=", "!=": "==",
    }[op]


def _intervals_contradict(op: str, a: Interval, b: Interval) -> bool:
    if a.is_bottom or b.is_bottom:
        return True
    if op == "<":
        return a.lo >= b.hi
    if op == "<=":
        return a.lo > b.hi
    if op == ">":
        return a.hi <= b.lo
    if op == ">=":
        return a.hi < b.lo
    if op == "==":
        return a.hi < b.lo or b.hi < a.lo
    if op == "!=":
        ca, cb = a.is_const(), b.is_const()
        return ca is not None and cb is not None and ca == cb
    return False
