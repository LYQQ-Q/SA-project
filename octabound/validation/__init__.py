"""Benchmark harness and dynamic soundness verification (CFG executor + clang ASan)."""

from .benchmark import BenchmarkSuiteResult, run_benchmarks, format_markdown_table
from .soundness_fuzzer import SoundnessReport, verify_program_soundness, verify_benchmark_soundness

__all__ = [
    "BenchmarkSuiteResult",
    "run_benchmarks",
    "format_markdown_table",
    "SoundnessReport",
    "verify_program_soundness",
    "verify_benchmark_soundness",
]
