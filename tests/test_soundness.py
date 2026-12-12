"""Dynamic soundness cross-validation tests (concrete CFG executor + clang ASan)."""

from __future__ import annotations

import shutil
import unittest
from pathlib import Path

from octabound.analysis import AnalysisConfig
from octabound.validation.soundness_fuzzer import verify_benchmark_soundness

REPO_ROOT = Path(__file__).resolve().parent.parent
MANIFEST = str(REPO_ROOT / "benchmarks" / "manifest.json")


class TestDynamicSoundness(unittest.TestCase):
    def test_all_three_domains_zero_invariant_violations(self):
        has_clang = shutil.which("clang") is not None
        for dom in ("interval", "zone", "octagon"):
            rep = verify_benchmark_soundness(
                MANIFEST,
                config=AnalysisConfig(domain=dom),
                trials=40,
                seed=2026,
                with_clang=(has_clang and dom == "octagon"),
            )
            self.assertTrue(
                rep.passed,
                f"Soundness violations in {dom}: {rep.violations[:3]}",
            )
            self.assertGreater(rep.state_checks, 100_000)
            self.assertEqual(rep.oob_confirmed_by_exec, 12)
            if has_clang and dom == "octagon":
                self.assertGreaterEqual(rep.clang_runs, 30)


if __name__ == "__main__":
    unittest.main()
