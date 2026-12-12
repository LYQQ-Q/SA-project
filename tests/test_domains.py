"""Unit tests for Interval, Zone, and Octagon abstract domain properties."""

from __future__ import annotations

import unittest

from octabound.domains import (
    INF, Interval, IntervalDomain, LinearExpr, NEG_INF, OctagonDomain, ZoneDomain,
)
from octabound.frontend.ast_nodes import BinaryOp, IntLit, SourceLoc, UnaryOp, Var

LOC = SourceLoc(1, 1)


def v(name: str) -> Var:
    return Var(name, LOC)


def c(val: int) -> IntLit:
    return IntLit(val, LOC)


class TestIntervalDomain(unittest.TestCase):
    def test_arithmetic_and_c_div(self):
        a = Interval(-7, 5)
        b = Interval(2, 2)
        # C99 truncates toward zero: -7 / 2 == -3 (not -4!)
        self.assertEqual(a.c_truediv(b), Interval(-3, 2))
        self.assertEqual(Interval(0, 0) * Interval(NEG_INF, INF), Interval(0, 0))

    def test_guard_and_bottom(self):
        s = IntervalDomain.top(["x", "y"])
        s.assign("x", c(5))
        s.guard_expr(BinaryOp("<", v("x"), c(5), LOC))
        self.assertTrue(s.is_bottom())

    def test_widening_and_narrowing(self):
        a = IntervalDomain.top(["i"])
        a.assign("i", c(0))
        b = IntervalDomain.top(["i"])
        b.assign("i", c(1))
        w = a.widen(b)
        self.assertEqual(w.get_interval("i"), Interval(0, INF))
        # Narrow against [0, 10]
        c_st = IntervalDomain.top(["i"])
        c_st.guard_expr(BinaryOp(">=", v("i"), c(0), LOC))
        c_st.guard_expr(BinaryOp("<=", v("i"), c(10), LOC))
        n = w.narrow(c_st)
        self.assertEqual(n.get_interval("i"), Interval(0, 10))


class TestZoneDomain(unittest.TestCase):
    def test_difference_transitivity(self):
        z = ZoneDomain.top(["x", "y", "z"])
        # x <= y - 1 and y <= z - 2  =>  x <= z - 3
        z.add_linear_le_zero(LinearExpr({"x": 1, "y": -1}, 1))
        z.add_linear_le_zero(LinearExpr({"y": 1, "z": -1}, 2))
        self.assertEqual(z.upper_bound_linear(LinearExpr({"x": 1, "z": -1}, 0)), -3)

    def test_negative_cycle_bottom(self):
        z = ZoneDomain.top(["x", "y"])
        z.add_linear_le_zero(LinearExpr({"x": 1, "y": -1}, 1))  # x - y <= -1
        z.add_linear_le_zero(LinearExpr({"y": 1, "x": -1}, 0))  # y - x <= 0
        self.assertTrue(z.is_bottom())

    def test_join_upper_bound(self):
        a = ZoneDomain.top(["i", "n"])
        a.assign("i", c(0))
        a.guard_expr(BinaryOp(">=", v("n"), c(1), LOC))
        b = a.copy()
        b.assign("i", BinaryOp("+", v("i"), c(1), LOC))
        j = a.join(b)
        self.assertTrue(a.leq(j))
        self.assertTrue(b.leq(j))
        self.assertEqual(j.get_interval("i"), Interval(0, 1))
        self.assertEqual(j.upper_bound_linear(LinearExpr({"i": 1, "n": -1}, 0)), 0)


class TestOctagonDomain(unittest.TestCase):
    def test_integer_tightening(self):
        # x + y <= 3 and x - y <= 2  =>  2x <= 5  => integer tightening: 2x <= 4 => x <= 2!
        o = OctagonDomain.top(["x", "y"])
        o.add_linear_le_zero(LinearExpr({"x": 1, "y": 1}, -3))
        o.add_linear_le_zero(LinearExpr({"x": 1, "y": -1}, -2))
        self.assertEqual(o.get_interval("x").hi, 2)

    def test_integer_unsat_via_tightening(self):
        # 2x <= 1 (=> x <= 0) and -2x <= -1 (=> x >= 1) => bottom!
        o = OctagonDomain.top(["x", "y"])
        o.add_linear_le_zero(LinearExpr({"x": 1, "y": 1}, -1))   # x + y <= 1
        o.add_linear_le_zero(LinearExpr({"x": 1, "y": -1}, 0))   # x - y <= 0  => 2x <= 1 => x <= 0
        o.add_linear_le_zero(LinearExpr({"x": -1, "y": 1}, 0))   # -x + y <= 0
        o.add_linear_le_zero(LinearExpr({"x": -1, "y": -1}, 1))  # -x - y <= -1 => -2x <= -1 => x >= 1
        self.assertTrue(o.is_bottom())

    def test_sum_invariant_preserved_by_shift(self):
        o = OctagonDomain.top(["i", "j"])
        o.assign("i", c(0))
        o.assign("j", c(10))
        o.assign("i", BinaryOp("+", v("i"), c(1), LOC))
        o.assign("j", BinaryOp("-", v("j"), c(1), LOC))
        self.assertEqual(o.upper_bound_linear(LinearExpr({"i": 1, "j": 1}, 0)), 10)
        self.assertEqual(o.upper_bound_linear(LinearExpr({"i": -1, "j": -1}, 0)), -10)

    def test_affine_reflection_projection(self):
        # Given 0 <= i < n, assigning j = n - 1 - i must derive 0 <= j < n!
        o = OctagonDomain.top(["i", "j", "n"])
        o.guard_expr(BinaryOp(">=", v("i"), c(0), LOC))
        o.guard_expr(BinaryOp("<", v("i"), v("n"), LOC))
        o.assign("j", BinaryOp("-", BinaryOp("-", v("n"), c(1), LOC), v("i"), LOC))
        self.assertEqual(o.get_interval("j").lo, 0)
        self.assertLessEqual(o.upper_bound_linear(LinearExpr({"j": 1, "n": -1}, 0)), -1)

    def test_negate_var_in_place(self):
        o = OctagonDomain.top(["x", "y"])
        o.guard_expr(BinaryOp("==", BinaryOp("+", v("x"), v("y"), LOC), c(10), LOC))
        o.assign("x", UnaryOp("-", v("x"), LOC))
        # Now -x + y == 10 => y - x == 10
        self.assertEqual(o.upper_bound_linear(LinearExpr({"y": 1, "x": -1}, 0)), 10)
        self.assertEqual(o.upper_bound_linear(LinearExpr({"x": 1, "y": -1}, 0)), -10)

    def test_widening_terminates_without_reclosure_oscillation(self):
        # Classic Miné 2006 check: unclosed widening chain must converge in finite steps.
        cur = OctagonDomain.top(["i", "j"])
        cur.assign("i", c(0))
        cur.assign("j", c(0))
        raw = cur.copy()
        for step in range(1, 20):
            nxt = raw.close()
            nxt.assign("i", BinaryOp("+", v("i"), c(1), LOC))
            nxt.assign("j", BinaryOp("+", v("j"), c(2), LOC))
            if nxt.leq(raw.close()):
                break
            raw = raw.widen(nxt)
        else:
            self.fail("Octagon widening failed to stabilize within 20 iterations")
        closed = raw.close()
        self.assertEqual(closed.get_interval("i"), Interval(0, INF))
        self.assertEqual(closed.get_interval("j"), Interval(0, INF))
        # i - j <= 0 must remain preserved!
        self.assertLessEqual(closed.upper_bound_linear(LinearExpr({"i": 1, "j": -1}, 0)), 0)


if __name__ == "__main__":
    unittest.main()
