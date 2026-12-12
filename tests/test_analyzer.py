"""End-to-end regression tests across all 46 benchmark programs and all domains."""

from __future__ import annotations

import unittest
from pathlib import Path

from octabound.analysis import AnalysisConfig, analyze_source
from octabound.validation.benchmark import run_benchmarks

REPO_ROOT = Path(__file__).resolve().parent.parent
MANIFEST = str(REPO_ROOT / "benchmarks" / "manifest.json")


class TestAnalyzerBenchmarks(unittest.TestCase):
    def test_full_benchmark_monotonic_precision_and_zero_missed_oob(self):
        res = run_benchmarks(MANIFEST)
        by_label = {s.label: s for s in res.summaries}

        # Every configuration must catch 100% of true OOB cases and pass post-fixpoint check!
        for s in res.summaries:
            self.assertEqual(s.missed_oob_unsound, 0, f"{s.label} missed a true OOB bug!")
            self.assertEqual(s.oob_cases_caught, s.oob_cases_total)
            self.assertTrue(s.postfixpoint_all_ok, f"{s.label} produced invalid post-fixpoint!")

        # Strict precision hierarchy: Interval < Zone < Octagon (full)
        int_s = by_label["Interval"]
        zone_s = by_label["Zone"]
        oct_base = by_label["Octagon (base)"]
        oct_full = by_label["Octagon (+narrow+thresh)"]

        self.assertLess(int_s.safe_cases_proved, zone_s.safe_cases_proved)
        self.assertLess(zone_s.safe_cases_proved, oct_full.safe_cases_proved)
        self.assertLess(oct_base.safe_cases_proved, oct_full.safe_cases_proved)
        # All 32 octagonal-expressible SAFE benchmarks must be proved safe!
        self.assertEqual(oct_full.safe_cases_proved, 32)
        self.assertEqual(oct_full.safe_cases_total, 34)  # 2 honest limitation cases remain WARNING

    def test_definite_oob_detection(self):
        src = """
        void bad(void) {
            int a[5];
            a[-1] = 0;
            a[5] = 1;
        }
        """
        rep = analyze_source(src, config=AnalysisConfig(domain="octagon"))
        statuses = [c.status for c in rep.all_bounds_checks]
        self.assertEqual(statuses, ["DEFINITE_OOB", "DEFINITE_OOB"])

    def test_unreachable_dead_code_access(self):
        src = """
        int dead(int *a, int n) {
            if (n > 0 && n < 0) {
                return a[9999];
            }
            return 0;
        }
        """
        rep = analyze_source(src, config=AnalysisConfig(domain="octagon"))
        self.assertEqual(rep.all_bounds_checks[0].status, "UNREACHABLE")

    def test_short_circuit_guard_required(self):
        src = """
        int peek(int *a, int n, int i) {
            if (i >= 0 && i < n && a[i] > 0) {
                return a[i];
            }
            return 0;
        }
        """
        rep = analyze_source(src, config=AnalysisConfig(domain="octagon"))
        self.assertTrue(all(c.status == "SAFE" for c in rep.all_bounds_checks))


if __name__ == "__main__":
    unittest.main()
