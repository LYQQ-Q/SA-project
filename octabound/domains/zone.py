"""Zone (Difference-Bound Matrix) relational abstract domain: x - y <= c."""

from __future__ import annotations

import math
from typing import Dict, Iterable, List, Optional, Sequence, Tuple

from ..frontend.ast_nodes import Expr
from .base import (
    AbstractDomain, Bound, INF, Interval, LinearExpr, NEG_INF,
    add_bound, expr_to_linear, floor_div_int, fmt_bound, is_inf,
    match_midpoint_expr, mul_bound, neg_bound,
)


class ZoneDomain(AbstractDomain):
    """DBM over variables V with dedicated zero reference variable v_0 = 0.

    Matrix convention: M[i][j] = c  iff  v_j - v_i <= c.
      - Upper bound: v_j <= c  <=>  M[0][j] <= c
      - Lower bound: v_i >= c  <=>  M[i][0] <= -c
    """

    name = "zone"

    def __init__(
        self,
        vars_list: Sequence[str],
        matrix: Optional[List[List[Bound]]] = None,
        bottom: bool = False,
        closed: bool = False,
    ):
        self.vars: Tuple[str, ...] = tuple(vars_list)
        self.var_idx: Dict[str, int] = {v: i + 1 for i, v in enumerate(self.vars)}
        self.dim: int = len(self.vars) + 1
        self._bottom: bool = bottom
        self._closed: bool = closed
        if bottom:
            self.m: List[List[Bound]] = []
        elif matrix is not None:
            self.m = [row[:] for row in matrix]
        else:
            d = self.dim
            self.m = [[0 if i == j else INF for j in range(d)] for i in range(d)]
            self._closed = True

    @classmethod
    def top(cls, vars_list: Iterable[str]) -> "ZoneDomain":
        return cls(list(vars_list))

    @classmethod
    def bottom(cls, vars_list: Iterable[str]) -> "ZoneDomain":
        return cls(list(vars_list), bottom=True)

    def copy(self) -> "ZoneDomain":
        return ZoneDomain(self.vars, self.m if not self._bottom else None, bottom=self._bottom, closed=self._closed)

    def is_bottom(self) -> bool:
        if not self._bottom and not self._closed:
            self._close_in_place()
        return self._bottom

    def set_bottom(self) -> None:
        self._bottom = True
        self._closed = True
        self.m = []

    def _become(self, other: AbstractDomain) -> None:
        assert isinstance(other, ZoneDomain)
        self._bottom = other._bottom
        self._closed = other._closed
        self.m = [r[:] for r in other.m] if not other._bottom else []

    def _close_in_place(self) -> None:
        if self._bottom or self._closed:
            return
        d = self.dim
        m = self.m
        for k in range(d):
            mk = m[k]
            for i in range(d):
                mik = m[i][k]
                if mik == INF:
                    continue
                mi = m[i]
                for j in range(d):
                    mkj = mk[j]
                    if mkj == INF:
                        continue
                    cand = mik + mkj
                    if cand < mi[j]:
                        mi[j] = cand
            if m[k][k] < 0:
                self.set_bottom()
                return
        for i in range(d):
            if m[i][i] < 0:
                self.set_bottom()
                return
            m[i][i] = 0
        self._closed = True

    def close(self) -> "ZoneDomain":
        c = self.copy()
        c._close_in_place()
        return c

    def leq(self, other: AbstractDomain) -> bool:
        assert isinstance(other, ZoneDomain)
        a = self.close()
        if a._bottom:
            return True
        if other._bottom:
            return False
        # a <= other iff every constraint in other (even unclosed) is implied by closed a
        d = self.dim
        for i in range(d):
            ai = a.m[i]
            oi = other.m[i]
            for j in range(d):
                if ai[j] > oi[j]:
                    return False
        return True

    def join(self, other: AbstractDomain) -> "ZoneDomain":
        assert isinstance(other, ZoneDomain)
        a = self.close()
        b = other.close()
        if a._bottom:
            return b
        if b._bottom:
            return a
        d = self.dim
        mat = [[max(a.m[i][j], b.m[i][j]) for j in range(d)] for i in range(d)]
        return ZoneDomain(self.vars, mat, closed=True)

    def widen(self, other: AbstractDomain, thresholds: Sequence[int] = ()) -> "ZoneDomain":
        """Standard DBM widening WITHOUT re-closing the result (Miné 2006) to guarantee termination."""
        assert isinstance(other, ZoneDomain)
        if self._bottom:
            return other.close()
        b = other.close()
        if b._bottom:
            return self.copy()
        sorted_t = sorted(set(thresholds)) if thresholds else ()
        d = self.dim
        mat: List[List[Bound]] = [[INF] * d for _ in range(d)]
        for i in range(d):
            for j in range(d):
                if i == j:
                    mat[i][j] = 0
                    continue
                old_v = self.m[i][j]
                new_v = b.m[i][j]
                if new_v <= old_v:
                    mat[i][j] = old_v
                elif sorted_t and not is_inf(new_v):
                    cands = [t for t in sorted_t if t >= new_v]
                    mat[i][j] = cands[0] if cands else INF
                else:
                    mat[i][j] = INF
        # Keep closed=False so subsequent widening steps monotonically reach thresholds / +inf!
        return ZoneDomain(self.vars, mat, closed=False)

    def narrow(self, other: AbstractDomain) -> "ZoneDomain":
        assert isinstance(other, ZoneDomain)
        if self._bottom:
            return ZoneDomain.bottom(self.vars)
        b = other.close()
        if b._bottom:
            return ZoneDomain.bottom(self.vars)
        d = self.dim
        mat = [
            [b.m[i][j] if self.m[i][j] == INF else self.m[i][j] for j in range(d)]
            for i in range(d)
        ]
        res = ZoneDomain(self.vars, mat, closed=False)
        res._close_in_place()
        return res

    def _add_raw_bound(self, i: int, j: int, c: Bound) -> None:
        if self._bottom or c == INF:
            return
        if c < self.m[i][j]:
            self.m[i][j] = c
            self._closed = False

    def forget(self, var: str) -> None:
        if self._bottom or var not in self.var_idx:
            return
        self._close_in_place()
        if self._bottom:
            return
        idx = self.var_idx[var]
        d = self.dim
        for k in range(d):
            self.m[idx][k] = INF
            self.m[k][idx] = INF
        self.m[idx][idx] = 0
        self._closed = True

    def get_interval(self, var: str) -> Interval:
        if self.is_bottom():
            return Interval.bottom()
        if var not in self.var_idx:
            return Interval.top()
        idx = self.var_idx[var]
        lo = neg_bound(self.m[idx][0])
        hi = self.m[0][idx]
        return Interval.bottom() if lo > hi else Interval(lo, hi)

    def upper_bound_linear(self, lin: LinearExpr) -> Bound:
        """Compute sound upper bound using Zone differences `v_j - v_i <= M[i][j]` when possible."""
        if self.is_bottom():
            return NEG_INF
        if not lin.coeffs:
            return lin.const
        # Single variable +/-v + c
        if len(lin.coeffs) == 1:
            (v, k), = lin.coeffs.items()
            iv = self.get_interval(v)
            term = mul_bound(k, iv.hi) if k > 0 else mul_bound(k, iv.lo)
            return add_bound(term, lin.const)
        # Exact Zone difference: a - b + c
        if len(lin.coeffs) == 2:
            items = list(lin.coeffs.items())
            (v1, c1), (v2, c2) = items
            if v1 in self.var_idx and v2 in self.var_idx:
                if c1 == 1 and c2 == -1:
                    return add_bound(self.m[self.var_idx[v2]][self.var_idx[v1]], lin.const)
                if c1 == -1 and c2 == 1:
                    return add_bound(self.m[self.var_idx[v1]][self.var_idx[v2]], lin.const)
                if c1 == -c2 and c1 > 0:
                    return add_bound(mul_bound(c1, self.m[self.var_idx[v2]][self.var_idx[v1]]), lin.const)
                if c1 == -c2 and c2 > 0:
                    return add_bound(mul_bound(c2, self.m[self.var_idx[v1]][self.var_idx[v2]]), lin.const)

        # Pair up matching +1/-1 terms first for sharper sound bounds on multi-term sums
        pos = [v for v, c in lin.coeffs.items() if c == 1 and v in self.var_idx]
        neg = [v for v, c in lin.coeffs.items() if c == -1 and v in self.var_idx]
        used: Dict[str, int] = {}
        total: Bound = lin.const
        while pos and neg:
            vp = pos.pop()
            vn = neg.pop()
            pair_b = self.m[self.var_idx[vn]][self.var_idx[vp]]
            iv_p = self.get_interval(vp)
            iv_n = self.get_interval(vn)
            iv_b = add_bound(iv_p.hi, neg_bound(iv_n.lo))
            total = add_bound(total, min(pair_b, iv_b))
            used[vp] = 1
            used[vn] = -1
        for v, c in lin.coeffs.items():
            if v in used:
                continue
            iv = self.get_interval(v)
            term = mul_bound(c, iv.hi) if c > 0 else mul_bound(c, iv.lo)
            total = add_bound(total, term)
        return total

    def add_linear_le_zero(self, lin: LinearExpr) -> None:
        if self.is_bottom():
            return
        if not lin.coeffs:
            if lin.const > 0:
                self.set_bottom()
            return
        # Divide out common GCD of coefficients: e.g. 2*x - 2*y + 3 <= 0 => x - y <= floor(-3/2) = -2
        g = 0
        for c in lin.coeffs.values():
            g = math.gcd(g, abs(c))
        if g > 1:
            # sum (c_i/g)*v_i <= floor(-const / g) => sum (c_i/g)*v_i - floor(-const/g) <= 0
            rhs = (-lin.const) // g
            lin = LinearExpr({v: c // g for v, c in lin.coeffs.items()}, -rhs)

        # Case 1: Single variable
        if len(lin.coeffs) == 1:
            (v, c), = lin.coeffs.items()
            if v not in self.var_idx:
                return
            idx = self.var_idx[v]
            if c > 0:
                self._add_raw_bound(0, idx, floor_div_int(-lin.const, c))
            else:
                self._add_raw_bound(idx, 0, floor_div_int(-lin.const, -c))
            self._close_in_place()
            return

        # Case 2: Exact Zone difference `v1 - v2 + const <= 0` => `v1 - v2 <= -const`
        if len(lin.coeffs) == 2:
            (v1, c1), (v2, c2) = list(lin.coeffs.items())
            if v1 in self.var_idx and v2 in self.var_idx:
                if c1 == 1 and c2 == -1:
                    self._add_raw_bound(self.var_idx[v2], self.var_idx[v1], -lin.const)
                    self._close_in_place()
                    return
                if c1 == -1 and c2 == 1:
                    self._add_raw_bound(self.var_idx[v1], self.var_idx[v2], -lin.const)
                    self._close_in_place()
                    return

        # Case 3: General linear inequality -> project to sound unary bounds using current intervals
        for v, c in lin.coeffs.items():
            if v not in self.var_idx:
                continue
            rest = LinearExpr({u: -cu for u, cu in lin.coeffs.items() if u != v}, -lin.const)
            rhs_ub = self.upper_bound_linear(rest)
            if rhs_ub == INF:
                continue
            idx = self.var_idx[v]
            if c > 0:
                self._add_raw_bound(0, idx, floor_div_int(rhs_ub, c))
            else:
                self._add_raw_bound(idx, 0, floor_div_int(rhs_ub, -c))
        self._close_in_place()

    def assign(self, var: str, expr: Expr) -> None:
        if self.is_bottom() or var not in self.var_idx:
            return
        idx = self.var_idx[var]
        lin = expr_to_linear(expr, self.var_idx)

        # Fast exact paths
        if lin is not None:
            # 1) x = c
            if not lin.coeffs:
                self.forget(var)
                self._add_raw_bound(0, idx, lin.const)
                self._add_raw_bound(idx, 0, -lin.const)
                self._close_in_place()
                return
            # 2) x = x + c (exact shift preserving all differences!)
            if len(lin.coeffs) == 1 and lin.coeffs.get(var) == 1:
                c = lin.const
                if c != 0:
                    d = self.dim
                    for k in range(d):
                        if k == idx:
                            continue
                        if self.m[k][idx] != INF:
                            self.m[k][idx] += c
                        if self.m[idx][k] != INF:
                            self.m[idx][k] -= c
                return
            # 3) x = y + c (y != x)
            if len(lin.coeffs) == 1:
                (y, cy), = lin.coeffs.items()
                if cy == 1 and y != var:
                    self.forget(var)
                    yi = self.var_idx[y]
                    self._add_raw_bound(yi, idx, lin.const)
                    self._add_raw_bound(idx, yi, -lin.const)
                    self._close_in_place()
                    return
            # 4) General affine expression `x = e`: project unary + all Zone differences before forgetting x!
            ub = self.upper_bound_linear(lin)
            lb = neg_bound(self.upper_bound_linear(lin.neg()))
            diff_bounds: List[Tuple[int, Bound, Bound]] = []
            for y, yi in self.var_idx.items():
                if y == var:
                    continue
                yv = LinearExpr.var(y)
                b_xy = self.upper_bound_linear(lin.sub(yv))   # x' - y <= b_xy
                b_yx = self.upper_bound_linear(yv.sub(lin))   # y - x' <= b_yx
                if b_xy != INF or b_yx != INF:
                    diff_bounds.append((yi, b_xy, b_yx))
            self.forget(var)
            if ub != INF:
                self._add_raw_bound(0, idx, ub)
            if lb != NEG_INF:
                self._add_raw_bound(idx, 0, neg_bound(lb))
            for yi, b_xy, b_yx in diff_bounds:
                self._add_raw_bound(yi, idx, b_xy)
                self._add_raw_bound(idx, yi, b_yx)
            self._close_in_place()
            return

        # Sound midpoint pattern: `mid = (l + r) / 2` or `mid = l + (r - l) / 2`
        mid = match_midpoint_expr(expr, self.var_idx)
        iv = self.eval_interval(expr)
        extra_le: List[Tuple[int, int, int]] = []  # (src, dst, bound)
        if mid is not None:
            la, lb_e = mid
            # Check if la <= lb_e and (la >= 0 or expr is `a + (b - a)/2`)
            gap_ub = self.upper_bound_linear(la.sub(lb_e))  # la - lb_e <= gap_ub
            la_lb = neg_bound(self.upper_bound_linear(la.neg()))
            lb_lb = neg_bound(self.upper_bound_linear(lb_e.neg()))
            if gap_ub <= 0 and la_lb >= 0 and lb_lb >= 0:
                # Sound mathematical fact: for 0 <= a <= b, a <= floor((a+b)/2) <= b;
                # and if a <= b - 1, then floor((a+b)/2) <= b - 1!
                if len(la.coeffs) == 1 and la.const == 0:
                    (va, ca), = la.coeffs.items()
                    if ca == 1 and va != var:
                        extra_le.append((idx, self.var_idx[va], 0))  # va - mid <= 0 => mid >= va
                if len(lb_e.coeffs) == 1 and lb_e.const == 0:
                    (vb, cb), = lb_e.coeffs.items()
                    if cb == 1 and vb != var:
                        extra_le.append((self.var_idx[vb], idx, -1 if gap_ub <= -1 else 0))

        self.forget(var)
        if iv.is_bottom:
            self.set_bottom()
            return
        if iv.hi != INF:
            self._add_raw_bound(0, idx, iv.hi)
        if iv.lo != NEG_INF:
            self._add_raw_bound(idx, 0, neg_bound(iv.lo))
        for src, dst, bnd in extra_le:
            self._add_raw_bound(src, dst, bnd)
        self._close_in_place()

    def format_invariants(self, hide_internal: bool = True) -> List[str]:
        if self.is_bottom():
            return ["⊥ (unreachable)"]
        out: List[str] = []
        vis = [v for v in self.vars if not (hide_internal and v.startswith("__"))]
        for v in vis:
            iv = self.get_interval(v)
            if not iv.is_top:
                out.append(f"{v} ∈ {iv}")
        # Relational differences
        for i, vi in enumerate(self.vars):
            if hide_internal and vi.startswith("__") and not vi.startswith("__len_"):
                continue
            ii = self.var_idx[vi]
            for j, vj in enumerate(self.vars):
                if i == j:
                    continue
                if hide_internal and vj.startswith("__") and not vj.startswith("__len_"):
                    continue
                jj = self.var_idx[vj]
                c = self.m[ii][jj]  # vj - vi <= c
                if c != INF:
                    # Skip redundant constraints implied solely by unary bounds
                    iv_j = self.get_interval(vj)
                    iv_i = self.get_interval(vi)
                    if add_bound(iv_j.hi, neg_bound(iv_i.lo)) <= c:
                        continue
                    disp_i = vi.replace("__len_", "len(") + (")" if vi.startswith("__len_") else "")
                    disp_j = vj.replace("__len_", "len(") + (")" if vj.startswith("__len_") else "")
                    out.append(f"{disp_j} - {disp_i} ≤ {fmt_bound(c)}")
        return out

    def check_concrete_point(self, env: Dict[str, int]) -> Tuple[bool, Optional[str]]:
        if self.is_bottom():
            return False, "reached state claimed to be ⊥ (unreachable)"
        for v, val in env.items():
            if v not in self.var_idx:
                continue
            iv = self.get_interval(v)
            if val < iv.lo or val > iv.hi:
                return False, f"{v}={val} violates {v} ∈ {iv}"
        for vi, val_i in env.items():
            if vi not in self.var_idx:
                continue
            ii = self.var_idx[vi]
            for vj, val_j in env.items():
                if vj not in self.var_idx or vi == vj:
                    continue
                jj = self.var_idx[vj]
                c = self.m[ii][jj]
                if c != INF and val_j - val_i > c:
                    return False, f"{vj}({val_j}) - {vi}({val_i}) = {val_j - val_i} > {c}"
        return True, None
