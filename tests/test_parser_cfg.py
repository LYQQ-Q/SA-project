"""Unit tests for the C subset lexer, parser, and CFG builder."""

from __future__ import annotations

import unittest

from octabound.frontend import build_cfg, parse_c


class TestFrontend(unittest.TestCase):
    def test_define_and_annotations(self):
        src = """
        #define CAP 12
        //@ length(arr) == len
        //@ requires len >= 1
        int foo(int *arr, int len) {
            int buf[CAP];
            return arr[0] + buf[CAP - 1];
        }
        """
        prog = parse_c(src)
        self.assertEqual(len(prog.functions), 1)
        fn = prog.functions[0]
        self.assertEqual(fn.length_bindings, [("arr", "len")])
        self.assertEqual(len(fn.requires), 1)
        cfg = build_cfg(fn)
        self.assertIn(("arr", 0), cfg.length_vars)
        self.assertIn(("buf", 0), cfg.length_vars)
        self.assertIn(12, cfg.constants)

    def test_for_comma_and_loop_header(self):
        src = """
        void rev(int *a, int n) {
            for (int l = 0, r = n - 1; l < r; l++, r--) {
                int t = a[l];
                a[l] = a[r];
                a[r] = t;
            }
        }
        """
        prog = parse_c(src)
        cfg = build_cfg(prog.functions[0])
        headers = [n for n in cfg.nodes.values() if n.is_loop_header]
        self.assertEqual(len(headers), 1)
        back_edges = [e for n in cfg.nodes.values() for e in n.out_edges if e.is_back_edge]
        self.assertEqual(len(back_edges), 1)
        self.assertEqual(back_edges[0].dst, headers[0].id)

    def test_ternary_and_post_increment_lowering(self):
        src = """
        int f(int *a, int n) {
            int i = 0;
            int x = (n > 0) ? a[i++] : 0;
            return x;
        }
        """
        prog = parse_c(src)
        cfg = build_cfg(prog.functions[0])
        # Ternary should introduce guarded branch edges
        self.assertGreater(len(cfg.nodes), 6)


if __name__ == "__main__":
    unittest.main()
