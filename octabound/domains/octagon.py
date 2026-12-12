"""Octagon relational abstract domain (Miné 2006; integer tight closure Bagnara et al. 2008).

Represents conjunctions of octagonal constraints: ±x ± y <= c, ±x <= c.
Each program variable v_k is split into two signed variables:
  pos(k) = 2*k     representing +v_k
  neg(k) = 2*k + 1 representing -v_k
Matrix convention: M[i][j] = c  iff  x_j - x_i <= c.
  - v_b - v_a <= c  <=>  M[2a][2b] <= c   and M[2b+1][2a+1] <= c
  - v_a + v_b <= c  <=>  M[2a+1][2b] <= c and M[2b+1][2a] <= c
  - -v_a - v_b <= c <=>  M[2a][2b+1] <= c and M[2b][2a+1] <= c
  - v_a <= c        <=>  M[2a+1][2a] <= 2c
  - v_a >= c        <=>  M[2a][2a+1] <= -2c
"""

from __future__ import annotations

import math
from typing import Dict, Iterable, List, Optional, Sequence, Tuple

from ..frontend.ast_nodes import Expr
from .base import (
    AbstractDomain, Bound, INF, Interval, LinearExpr, NEG_INF,
    add_bound, expr_to_linear, floor_div_int, fmt_bound, is_inf,
    match_midpoint_expr, mul_bound, neg_bound,
)


class OctagonDomain(AbstractDomain):
    name = "octagon"

    def __init__(
        self,
        vars_list: Sequence[str],
        matrix: Optional[List[List[Bound]]] = None,
        bottom: bool = False,
        closed: bool = False,
    ):
        self.vars: Tuple[str, ...] = tuple(vars_list)
        self.var_idx: Dict[str, int] = {v: i for i, v in enumerate(self.vars)}
        self.dim: int = 2 * len(self.vars)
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
    def top(cls, vars_list: Iterable[str]) -> "OctagonDomain":
        return cls(list(vars_list))

    @classmethod
    def bottom(cls, vars_list: Iterable[str]) -> "OctagonDomain":
        return cls(list(vars_list), bottom=True)

    def copy(self) -> "OctagonDomain":
        return OctagonDomain(self.vars, self.m if not self._bottom else None, bottom=self._bottom, closed=self._closed)

    def is_bottom(self) -> bool:
        if not self._bottom and not self._closed:
            self._tight_close_in_place()
        return self._bottom

    def set_bottom(self) -> None:
        self._bottom = True
        self._closed = True
        self.m = []

    def _become(self, other: AbstractDomain) -> None:
        assert isinstance(other, OctagonDomain)
        self._bottom = other._bottom
        self._closed = other._closed
        self.m = [r[:] for r in other.m] if not other._bottom else []

    def _tight_close_in_place(self) -> None:
        """Integer tight closure (Miné 2006 + Bagnara et al. 2008).

        1. Coherence: M[i][j] = min(M[i][j], M[j^1][i^1])
        2. Floyd-Warshall shortest paths + negative-cycle check
        3. Integer tightening: M[i][i^1] = 2 * floor(M[i][i^1] / 2)
        4. Strengthening: M[i][j] = min(M[i][j], (M[i][i^1] + M[j^1][j]) // 2)
        """
        if self._bottom or self._closed:
            return
        d = self.dim
        m = self.m
        if d == 0:
            self._closed = True
            return

        # Step 1: Coherence
        for i in range(d):
            ni = i ^ 1
            for j in range(d):
                nj = j ^ 1
                v = m[i][j]
                sym = m[nj][ni]
                if sym < v:
                    m[i][j] = sym
                elif v < sym:
                    m[nj][ni] = v

        # Step 2: Floyd-Warshall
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

        # Step 3: Integer tightening on unary bounds M[i][i^1] (must be even)
        for i in range(d):
            ni = i ^ 1
            val = m[i][ni]
            if val != INF:
                m[i][ni] = 2 * (int(val) // 2)
        for i in range(0, d, 2):
            a = m[i][i + 1]
            b = m[i + 1][i]
            if a != INF and b != INF and a + b < 0:
                self.set_bottom()
                return

        # Step 4: Strengthening
        for i in range(d):
            bi = m[i][i ^ 1]
            if bi == INF:
                continue
            mi = m[i]
            for j in range(d):
                bj = m[j ^ 1][j]
                if bj == INF:
                    continue
                cand = (int(bi) + int(bj)) // 2
                if cand < mi[j]:
                    mi[j] = cand

        for i in range(d):
            if m[i][i] < 0:
                self.set_bottom()
                return
            m[i][i] = 0

        self._closed = True

    def close(self) -> "OctagonDomain":
        c = self.copy()
        c._tight_close_in_place()
        return c

    def leq(self, other: AbstractDomain) -> bool:
        assert isinstance(other, OctagonDomain)
        a = self.close()
        if a._bottom:
            return True
        if other._bottom:
            return False
        d = self.dim
        for i in range(d):
            ai = a.m[i]
            oi = other.m[i]
            for j in range(d):
                if ai[j] > oi[j]:
                    return False
        return True

    def join(self, other: AbstractDomain) -> "OctagonDomain":
        assert isinstance(other, OctagonDomain)
        a = self.close()
        b = other.close()
        if a._bottom:
            return b
        if b._bottom:
            return a
        d = self.dim
        mat = [[max(a.m[i][j], b.m[i][j]) for j in range(d)] for i in range(d)]
        return OctagonDomain(self.vars, mat, closed=True)

    def widen(self, other: AbstractDomain, thresholds: Sequence[int] = ()) -> "OctagonDomain":
        """Octagon widening WITHOUT re-closing result (Miné 2006 Section 4.4)."""
        assert isinstance(other, OctagonDomain)
        if self._bottom:
            return other.close()
        b = other.close()
        if b._bottom:
            return self.copy()
        # Include 2*t for unary entries M[i][i^1] <= 2*c
        if thresholds:
            t_set = set(thresholds)
            for t in thresholds:
                t_set.add(2 * t)
            sorted_t = sorted(t_set)
        else:
            sorted_t = ()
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
        return OctagonDomain(self.vars, mat, closed=False)

    def narrow(self, other: AbstractDomain) -> "OctagonDomain":
        assert isinstance(other, OctagonDomain)
        if self._bottom:
            return OctagonDomain.bottom(self.vars)
        b = other.close()
        if b._bottom:
            return OctagonDomain.bottom(self.vars)
        d = self.dim
        mat = [
            [b.m[i][j] if self.m[i][j] == INF else self.m[i][j] for j in range(d)]
            for i in range(d)
        ]
        res = OctagonDomain(self.vars, mat, closed=False)
        res._tight_close_in_place()
        return res

    def _add_coherent(self, i: int, j: int, c: Bound) -> None:
        """Add x_j - x_i <= c together with its coherent twin x_{i^1} - x_{j^1} <= c."""
        if self._bottom or c == INF:
            return
        if c < self.m[i][j]:
            self.m[i][j] = c
            self._closed = False
        ni, nj = i ^ 1, j ^ 1
        if c < self.m[nj][ni]:
            self.m[nj][ni] = c
            self._closed = False

    def forget(self, var: str) -> None:
        if self._bottom or var not in self.var_idx:
            return
        self._tight_close_in_place()
        if self._bottom:
            return
        k = self.var_idx[var]
        p, n = 2 * k, 2 * k + 1
        d = self.dim
        for j in range(d):
            self.m[p][j] = INF
            self.m[n][j] = INF
            self.m[j][p] = INF
            self.m[j][n] = INF
        self.m[p][p] = 0
        self.m[n][n] = 0
        self._closed = True

    def get_interval(self, var: str) -> Interval:
        if self.is_bottom():
            return Interval.bottom()
        if var not in self.var_idx:
            return Interval.top()
        k = self.var_idx[var]
        p, n = 2 * k, 2 * k + 1
        hi_raw = self.m[n][p]  # 2*v <= hi_raw
        lo_raw = self.m[p][n]  # -2*v <= lo_raw
        hi: Bound = INF if hi_raw == INF else int(hi_raw) // 2
        lo: Bound = NEG_INF if lo_raw == INF else -(int(lo_raw) // 2)
        return Interval.bottom() if lo > hi else Interval(lo, hi)

    def _signed_idx(self, var: str, sign: int) -> int:
        k = self.var_idx[var]
        return 2 * k if sign > 0 else 2 * k + 1

    def _oct_pair_ub(self, v1: str, s1: int, v2: str, s2: int) -> Bound:
        """Return tight upper bound on (s1 * v1 + s2 * v2) where s1, s2 in {-1, +1}."""
        # s1*v1 + s2*v2 = (s2*v2) - (-s1*v1) = x_dst - x_src <= M[src][dst]
        src = self._signed_idx(v1, -s1)
        dst = self._signed_idx(v2, s2)
        return self.m[src][dst]

    def upper_bound_linear(self, lin: LinearExpr) -> Bound:
        """Compute sound upper bound exploiting all octagonal constraints (±x ± y <= c)."""
        if self.is_bottom():
            return NEG_INF
        if not lin.coeffs:
            return lin.const
        if len(lin.coeffs) == 1:
            (v, c), = lin.coeffs.items()
            iv = self.get_interval(v)
            term = mul_bound(c, iv.hi) if c > 0 else mul_bound(c, iv.lo)
            return add_bound(term, lin.const)
        if len(lin.coeffs) == 2:
            (v1, c1), (v2, c2) = list(lin.coeffs.items())
            if v1 in self.var_idx and v2 in self.var_idx and abs(c1) == abs(c2):
                k = abs(c1)
                s1 = 1 if c1 > 0 else -1
                s2 = 1 if c2 > 0 else -1
                oct_b = mul_bound(k, self._oct_pair_ub(v1, s1, v2, s2))
                return add_bound(oct_b, lin.const)

        # Multi-term linear expression: greedily pair unit-coefficient terms for sharpest octagonal bound!
        # E.g., `n - 1 - i` or `i + j - n` can try best pairing among +/-1 terms.
        unit_terms = [(v, c) for v, c in lin.coeffs.items() if abs(c) == 1 and v in self.var_idx]
        other_terms = [(v, c) for v, c in lin.coeffs.items() if not (abs(c) == 1 and v in self.var_idx)]

        best_unit_ub = self._best_unit_sum_ub(unit_terms)
        total: Bound = add_bound(lin.const, best_unit_ub)
        for v, c in other_terms:
            iv = self.get_interval(v)
            term = mul_bound(c, iv.hi) if c > 0 else mul_bound(c, iv.lo)
            total = add_bound(total, term)
        return total

    def _best_unit_sum_ub(self, terms: List[Tuple[str, int]]) -> Bound:
        """Sound upper bound for sum of (±v_i), trying all pairings when small (<= 6 terms)."""
        if not terms:
            return 0
        if len(terms) == 1:
            v, s = terms[0]
            iv = self.get_interval(v)
            return iv.hi if s > 0 else neg_bound(iv.lo)
        if len(terms) == 2:
            (v1, s1), (v2, s2) = terms
            return self._oct_pair_ub(v1, s1, v2, s2)
        if len(terms) <= 6:
            # Exact min over all pairwise decompositions (<= 15 pairings for 6 terms)
            v0, s0 = terms[0]
            # Option A: leave v0 unpaired
            iv0 = self.get_interval(v0)
            b0 = iv0.hi if s0 > 0 else neg_bound(iv0.lo)
            best = add_bound(b0, self._best_unit_sum_ub(terms[1:]))
            # Option B: pair v0 with each vj
            for j in range(1, len(terms)):
                vj, sj = terms[j]
                pair_b = self._oct_pair_ub(v0, s0, vj, sj)
                if pair_b != INF:
                    rest = terms[1:j] + terms[j + 1 :]
                    cand = add_bound(pair_b, self._best_unit_sum_ub(rest))
                    if cand < best:
                        best = cand
            return best
        # Fallback for large sums: interval sum
        tot: Bound = 0
        for v, s in terms:
            iv = self.get_interval(v)
            tot = add_bound(tot, iv.hi if s > 0 else neg_bound(iv.lo))
        return tot

    def add_linear_le_zero(self, lin: LinearExpr) -> None:
        if self.is_bottom():
            return
        if not lin.coeffs:
            if lin.const > 0:
                self.set_bottom()
            return
        g = 0
        for c in lin.coeffs.values():
            g = math.gcd(g, abs(c))
        if g > 1:
            rhs = (-lin.const) // g
            lin = LinearExpr({v: c // g for v, c in lin.coeffs.items()}, -rhs)

        # Case 1: Unary `±v + const <= 0`
        if len(lin.coeffs) == 1:
            (v, c), = lin.coeffs.items()
            if v not in self.var_idx:
                return
            k = self.var_idx[v]
            p, n = 2 * k, 2 * k + 1
            if c > 0:
                # v <= floor(-const / c)  <=>  2v <= 2*floor(...)
                bnd = floor_div_int(-lin.const, c)
                self._add_coherent(n, p, mul_bound(2, bnd))
            else:
                # -v <= floor(-const / (-c))  <=>  -2v <= 2*floor(...)
                bnd = floor_div_int(-lin.const, -c)
                self._add_coherent(p, n, mul_bound(2, bnd))
            self._tight_close_in_place()
            return

        # Case 2: Exact octagonal binary constraint `±v1 ± v2 + const <= 0`
        if len(lin.coeffs) == 2:
            (v1, c1), (v2, c2) = list(lin.coeffs.items())
            if v1 in self.var_idx and v2 in self.var_idx and abs(c1) == 1 and abs(c2) == 1:
                src = self._signed_idx(v1, -c1)
                dst = self._signed_idx(v2, c2)
                self._add_coherent(src, dst, -lin.const)
                self._tight_close_in_place()
                return

        # Case 3: General linear inequality -> project to unary & octagonal constraints
        for v, c in lin.coeffs.items():
            if v not in self.var_idx:
                continue
            rest = LinearExpr({u: -cu for u, cu in lin.coeffs.items() if u != v}, -lin.const)
            rhs_ub = self.upper_bound_linear(rest)
            if rhs_ub == INF:
                continue
            k = self.var_idx[v]
            p, n = 2 * k, 2 * k + 1
            if c > 0:
                self._add_coherent(n, p, mul_bound(2, floor_div_int(rhs_ub, c)))
            else:
                self._add_coherent(p, n, mul_bound(2, floor_div_int(rhs_ub, -c)))

        # Also extract binary octagonal projections for pairs with +/-1 coefficients!
        # E.g. `i + j <= n - 1` with `n <= 10` gives `i + j <= 9`; `i - n <= -j - 1` with `j >= 0` gives `i - n <= -1`!
        unit_vars = [(v, c) for v, c in lin.coeffs.items() if abs(c) == 1 and v in self.var_idx]
        if len(unit_vars) >= 2 and len(lin.coeffs) <= 5:
            for a_i in range(len(unit_vars)):
                v1, c1 = unit_vars[a_i]
                for b_i in range(a_i + 1, len(unit_vars)):
                    v2, c2 = unit_vars[b_i]
                    rest = LinearExpr(
                        {u: -cu for u, cu in lin.coeffs.items() if u != v1 and u != v2},
                        -lin.const,
                    )
                    rhs_ub = self.upper_bound_linear(rest)
                    if rhs_ub != INF:
                        self._add_coherent(self._signed_idx(v1, -c1), self._signed_idx(v2, c2), rhs_ub)

        self._tight_close_in_place()

    def _shift_var_in_place(self, var: str, c: int) -> None:
        """Exact transfer for `var = var + c`."""
        if c == 0:
            return
        k = self.var_idx[var]
        p, n = 2 * k, 2 * k + 1
        d = self.dim
        for j in range(d):
            if j == p or j == n:
                continue
            if self.m[j][p] != INF:
                self.m[j][p] += c
            if self.m[p][j] != INF:
                self.m[p][j] -= c
            if self.m[j][n] != INF:
                self.m[j][n] -= c
            if self.m[n][j] != INF:
                self.m[n][j] += c
        if self.m[n][p] != INF:
            self.m[n][p] += 2 * c
        if self.m[p][n] != INF:
            self.m[p][n] -= 2 * c

    def _negate_var_in_place(self, var: str) -> None:
        """Exact transfer for `var = -var` by swapping rows and cols (2k <-> 2k+1)."""
        k = self.var_idx[var]
        p, n = 2 * k, 2 * k + 1
        self.m[p], self.m[n] = self.m[n], self.m[p]
        for row in self.m:
            row[p], row[n] = row[n], row[p]

    def assign(self, var: str, expr: Expr) -> None:
        if self.is_bottom() or var not in self.var_idx:
            return
        k = self.var_idx[var]
        p, n = 2 * k, 2 * k + 1
        lin = expr_to_linear(expr, self.var_idx)

        if lin is not None:
            # 1) x = c
            if not lin.coeffs:
                self.forget(var)
                self._add_coherent(n, p, 2 * lin.const)
                self._add_coherent(p, n, -2 * lin.const)
                self._tight_close_in_place()
                return
            # 2) x = x + c (exact invertible!)
            if len(lin.coeffs) == 1 and lin.coeffs.get(var) == 1:
                self._shift_var_in_place(var, lin.const)
                return
            # 3) x = -x + c (exact invertible!)
            if len(lin.coeffs) == 1 and lin.coeffs.get(var) == -1:
                self._negate_var_in_place(var)
                self._shift_var_in_place(var, lin.const)
                return
            # 4) x = ±y + c (y != x)
            if len(lin.coeffs) == 1:
                (y, cy), = lin.coeffs.items()
                if abs(cy) == 1 and y != var:
                    self.forget(var)
                    yp, yn = 2 * self.var_idx[y], 2 * self.var_idx[y] + 1
                    if cy == 1:
                        # x - y = c
                        self._add_coherent(yp, p, lin.const)
                        self._add_coherent(p, yp, -lin.const)
                    else:
                        # x + y = c  =>  x - (-y) <= c  and  (-y) - x <= -c
                        self._add_coherent(yn, p, lin.const)
                        self._add_coherent(p, yn, -lin.const)
                    self._tight_close_in_place()
                    return
            # 5) General affine `x = e` (e.g., `j = n - 1 - i`, `k = i + j`):
            #    Algebraic cancellation projection onto unary + all octagonal relations with y != x!
            ub = self.upper_bound_linear(lin)
            lb = neg_bound(self.upper_bound_linear(lin.neg()))
            oct_rels: List[Tuple[int, int, Bound]] = []
            for y, yk in self.var_idx.items():
                if y == var:
                    continue
                yv = LinearExpr.var(y)
                yp, yn = 2 * yk, 2 * yk + 1
                # x' - y <= ub(e - y)
                b1 = self.upper_bound_linear(lin.sub(yv))
                if b1 != INF:
                    oct_rels.append((yp, p, b1))
                # y - x' <= ub(y - e)
                b2 = self.upper_bound_linear(yv.sub(lin))
                if b2 != INF:
                    oct_rels.append((p, yp, b2))
                # x' + y <= ub(e + y)
                b3 = self.upper_bound_linear(lin.add(yv))
                if b3 != INF:
                    oct_rels.append((yn, p, b3))
                # -x' - y <= ub(-e - y)
                b4 = self.upper_bound_linear(lin.neg().sub(yv))
                if b4 != INF:
                    oct_rels.append((p, yn, b4))
            self.forget(var)
            if ub != INF:
                self._add_coherent(n, p, mul_bound(2, ub))
            if lb != NEG_INF:
                self._add_coherent(p, n, mul_bound(2, neg_bound(lb)))
            for src, dst, bnd in oct_rels:
                self._add_coherent(src, dst, bnd)
            self._tight_close_in_place()
            return

        # Sound midpoint pattern: `mid = (l + r) / 2` or `mid = l + (r - l) / 2`
        mid = match_midpoint_expr(expr, self.var_idx)
        iv = self.eval_interval(expr)
        extra_oct: List[Tuple[int, int, Bound]] = []
        if mid is not None:
            la, lb_e = mid
            gap_ub = self.upper_bound_linear(la.sub(lb_e))
            la_lb = neg_bound(self.upper_bound_linear(la.neg()))
            lb_lb = neg_bound(self.upper_bound_linear(lb_e.neg()))
            if gap_ub <= 0 and la_lb >= 0 and lb_lb >= 0:
                if len(la.coeffs) == 1 and la.const == 0:
                    (va, ca), = la.coeffs.items()
                    if ca == 1 and va != var:
                        extra_oct.append((p, 2 * self.var_idx[va], 0))  # va - mid <= 0 => mid >= va
                if len(lb_e.coeffs) == 1 and lb_e.const == 0:
                    (vb, cb), = lb_e.coeffs.items()
                    if cb == 1 and vb != var:
                        extra_oct.append((2 * self.var_idx[vb], p, -1 if gap_ub <= -1 else 0))

        self.forget(var)
        if iv.is_bottom:
            self.set_bottom()
            return
        if iv.hi != INF:
            self._add_coherent(n, p, mul_bound(2, iv.hi))
        if iv.lo != NEG_INF:
            self._add_coherent(p, n, mul_bound(2, neg_bound(iv.lo)))
        for src, dst, bnd in extra_oct:
            self._add_coherent(src, dst, bnd)
        self._tight_close_in_place()

    def format_invariants(self, hide_internal: bool = True) -> List[str]:
        if self.is_bottom():
            return ["⊥ (unreachable)"]
        out: List[str] = []

        def disp(v: str) -> str:
            return f"len({v[6:]})" if v.startswith("__len_") else v

        def keep(v: str) -> bool:
            return not (hide_internal and v.startswith("__") and not v.startswith("__len_"))

        for v in self.vars:
            if hide_internal and v.startswith("__"):
                continue
            iv = self.get_interval(v)
            if not iv.is_top:
                out.append(f"{v} ∈ {iv}")

        n_vars = len(self.vars)
        for i in range(n_vars):
            vi = self.vars[i]
            if not keep(vi):
                continue
            iv_i = self.get_interval(vi)
            for j in range(i + 1, n_vars):
                vj = self.vars[j]
                if not keep(vj):
                    continue
                iv_j = self.get_interval(vj)
                # 1) vj - vi <= c
                c = self._oct_pair_ub(vj, 1, vi, -1)
                if c != INF and c < add_bound(iv_j.hi, neg_bound(iv_i.lo)):
                    out.append(f"{disp(vj)} - {disp(vi)} ≤ {fmt_bound(c)}")
                # 2) vi - vj <= c
                c = self._oct_pair_ub(vi, 1, vj, -1)
                if c != INF and c < add_bound(iv_i.hi, neg_bound(iv_j.lo)):
                    out.append(f"{disp(vi)} - {disp(vj)} ≤ {fmt_bound(c)}")
                # 3) vi + vj <= c
                c = self._oct_pair_ub(vi, 1, vj, 1)
                if c != INF and c < add_bound(iv_i.hi, iv_j.hi):
                    out.append(f"{disp(vi)} + {disp(vj)} ≤ {fmt_bound(c)}")
                # 4) -vi - vj <= c  =>  vi + vj >= -c
                c = self._oct_pair_ub(vi, -1, vj, -1)
                if c != INF and c < add_bound(neg_bound(iv_i.lo), neg_bound(iv_j.lo)):
                    out.append(f"{disp(vi)} + {disp(vj)} ≥ {fmt_bound(neg_bound(c))}")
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
        present = [(v, env[v]) for v in self.vars if v in env]
        for idx1 in range(len(present)):
            v1, x1 = present[idx1]
            for idx2 in range(idx1 + 1, len(present)):
                v2, x2 = present[idx2]
                for s1 in (1, -1):
                    for s2 in (1, -1):
                        bnd = self._oct_pair_ub(v1, s1, v2, s2)
                        if bnd != INF and s1 * x1 + s2 * x2 > bnd:
                            return False, f"({s1}*{v1} + {s2}*{v2}) = {s1*x1 + s2*x2} > {bnd}"
        return True, None
