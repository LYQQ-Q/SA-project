"""Non-relational Interval abstract domain (baseline for comparison)."""

from __future__ import annotations

from typing import Dict, Iterable, List, Optional, Sequence, Tuple

from ..frontend.ast_nodes import Expr
from .base import (
    AbstractDomain, Bound, INF, Interval, LinearExpr, NEG_INF,
    add_bound, floor_div_int, is_inf, mul_bound, neg_bound,
)


class IntervalDomain(AbstractDomain):
    name = "interval"

    def __init__(self, vars_list: Sequence[str], env: Optional[Dict[str, Interval]] = None, bottom: bool = False):
        self.vars: Tuple[str, ...] = tuple(vars_list)
        self._bottom: bool = bottom
        if bottom:
            self.env: Dict[str, Interval] = {}
        elif env is not None:
            self.env = dict(env)
            for v in self.vars:
                if v not in self.env:
                    self.env[v] = Interval.top()
                elif self.env[v].is_bottom:
                    self._bottom = True
                    self.env = {}
                    break
        else:
            self.env = {v: Interval.top() for v in self.vars}

    @classmethod
    def top(cls, vars_list: Iterable[str]) -> "IntervalDomain":
        return cls(list(vars_list))

    @classmethod
    def bottom(cls, vars_list: Iterable[str]) -> "IntervalDomain":
        return cls(list(vars_list), bottom=True)

    def copy(self) -> "IntervalDomain":
        return IntervalDomain(self.vars, self.env if not self._bottom else None, bottom=self._bottom)

    def is_bottom(self) -> bool:
        return self._bottom

    def set_bottom(self) -> None:
        self._bottom = True
        self.env = {}

    def _become(self, other: AbstractDomain) -> None:
        assert isinstance(other, IntervalDomain)
        self._bottom = other._bottom
        self.env = dict(other.env)

    def close(self) -> "IntervalDomain":
        return self.copy()

    def leq(self, other: AbstractDomain) -> bool:
        assert isinstance(other, IntervalDomain)
        if self._bottom:
            return True
        if other._bottom:
            return False
        return all(self.env[v].leq(other.env[v]) for v in self.vars)

    def join(self, other: AbstractDomain) -> "IntervalDomain":
        assert isinstance(other, IntervalDomain)
        if self._bottom:
            return other.copy()
        if other._bottom:
            return self.copy()
        return IntervalDomain(self.vars, {v: self.env[v].join(other.env[v]) for v in self.vars})

    def widen(self, other: AbstractDomain, thresholds: Sequence[int] = ()) -> "IntervalDomain":
        assert isinstance(other, IntervalDomain)
        if self._bottom:
            return other.copy()
        if other._bottom:
            return self.copy()
        sorted_t = sorted(set(thresholds)) if thresholds else ()
        new_env: Dict[str, Interval] = {}
        for v in self.vars:
            a, b = self.env[v], other.env[v]
            if b.lo < a.lo:
                lo: Bound = NEG_INF
                if sorted_t and not is_inf(b.lo):
                    cands = [t for t in sorted_t if t <= b.lo]
                    if cands:
                        lo = cands[-1]
            else:
                lo = a.lo
            if b.hi > a.hi:
                hi: Bound = INF
                if sorted_t and not is_inf(b.hi):
                    cands = [t for t in sorted_t if t >= b.hi]
                    if cands:
                        hi = cands[0]
            else:
                hi = a.hi
            new_env[v] = Interval(lo, hi)
        return IntervalDomain(self.vars, new_env)

    def narrow(self, other: AbstractDomain) -> "IntervalDomain":
        assert isinstance(other, IntervalDomain)
        if self._bottom or other._bottom:
            return IntervalDomain.bottom(self.vars)
        new_env: Dict[str, Interval] = {}
        for v in self.vars:
            a, b = self.env[v], other.env[v]
            lo = b.lo if a.lo == NEG_INF else a.lo
            hi = b.hi if a.hi == INF else a.hi
            new_env[v] = Interval(lo, hi)
        return IntervalDomain(self.vars, new_env)

    def forget(self, var: str) -> None:
        if not self._bottom and var in self.env:
            self.env[var] = Interval.top()

    def get_interval(self, var: str) -> Interval:
        if self._bottom:
            return Interval.bottom()
        return self.env.get(var, Interval.top())

    def upper_bound_linear(self, lin: LinearExpr) -> Bound:
        if self._bottom:
            return NEG_INF
        total: Bound = lin.const
        for v, c in lin.coeffs.items():
            iv = self.env.get(v, Interval.top())
            term = mul_bound(c, iv.hi) if c > 0 else mul_bound(c, iv.lo)
            total = add_bound(total, term)
            if total == INF:
                return INF
        return total

    def add_linear_le_zero(self, lin: LinearExpr) -> None:
        """Refine every variable appearing in `sum(c_i * v_i) + const <= 0` using current intervals."""
        if self._bottom:
            return
        if not lin.coeffs:
            if lin.const > 0:
                self.set_bottom()
            return
        # Run 2 passes so `i - n <= -1` refines both `i` and `n`
        for _ in range(2):
            changed = False
            for v, c in lin.coeffs.items():
                if v not in self.env:
                    continue
                # c * v <= -const - sum_{u != v} c_u * u
                # Max of RHS = -const + sum_{u != v} max(-c_u * u)
                rhs_ub: Bound = -lin.const
                for u, cu in lin.coeffs.items():
                    if u == v:
                        continue
                    iv_u = self.env.get(u, Interval.top())
                    neg_cu = -cu
                    term = mul_bound(neg_cu, iv_u.hi) if neg_cu > 0 else mul_bound(neg_cu, iv_u.lo)
                    rhs_ub = add_bound(rhs_ub, term)
                    if rhs_ub == INF:
                        break
                if rhs_ub == INF:
                    continue
                cur = self.env[v]
                if c > 0:
                    # c * v <= rhs_ub  =>  v <= floor(rhs_ub / c)
                    new_hi = floor_div_int(rhs_ub, c)
                    if new_hi < cur.hi:
                        cur = Interval(cur.lo, new_hi)
                        changed = True
                else:
                    # -(-c) * v <= rhs_ub  =>  (-c) * v >= -rhs_ub  =>  v >= ceil(-rhs_ub / (-c)) = -floor(rhs_ub / (-c))
                    pos_c = -c
                    new_lo = neg_bound(floor_div_int(rhs_ub, pos_c))
                    if new_lo > cur.lo:
                        cur = Interval(new_lo, cur.hi)
                        changed = True
                if cur.is_bottom:
                    self.set_bottom()
                    return
                self.env[v] = cur
            if not changed:
                break

    def assign(self, var: str, expr: Expr) -> None:
        if self._bottom or var not in self.env:
            return
        iv = self.eval_interval(expr)
        if iv.is_bottom:
            self.set_bottom()
        else:
            self.env[var] = iv

    def format_invariants(self, hide_internal: bool = True) -> List[str]:
        if self._bottom:
            return ["⊥ (unreachable)"]
        out: List[str] = []
        for v in self.vars:
            if hide_internal and v.startswith("__"):
                continue
            iv = self.env[v]
            if not iv.is_top:
                out.append(f"{v} ∈ {iv}")
        return out

    def check_concrete_point(self, env: Dict[str, int]) -> Tuple[bool, Optional[str]]:
        if self._bottom:
            return False, "reached state claimed to be ⊥ (unreachable)"
        for v, val in env.items():
            if v not in self.env:
                continue
            iv = self.env[v]
            if val < iv.lo or val > iv.hi:
                return False, f"{v}={val} violates invariant {v} ∈ {iv}"
        return True, None
