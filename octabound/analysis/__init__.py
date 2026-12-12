"""Abstract interpretation fixpoint engine and array-bounds / assert verifier."""

from .engine import AnalysisConfig, FixpointResult, run_fixpoint
from .verifier import (
    AnalysisReport,
    AssertCheckResult,
    BoundsCheckResult,
    FunctionReport,
    analyze_function,
    analyze_source,
)

__all__ = [
    "AnalysisConfig",
    "FixpointResult",
    "run_fixpoint",
    "BoundsCheckResult",
    "AssertCheckResult",
    "FunctionReport",
    "AnalysisReport",
    "analyze_function",
    "analyze_source",
]
