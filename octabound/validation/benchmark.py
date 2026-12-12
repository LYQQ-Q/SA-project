"""Automated multi-domain & ablation benchmark suite for OctaBound."""

from __future__ import annotations

import json
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Tuple

from ..analysis.engine import AnalysisConfig
from ..analysis.verifier import AnalysisReport, analyze_source


DEFAULT_CONFIGS: List[Tuple[str, AnalysisConfig]] = [
    ("Interval", AnalysisConfig(domain="interval", widening_delay=2, use_thresholds=True, narrowing_steps=2)),
    ("Zone", AnalysisConfig(domain="zone", widening_delay=2, use_thresholds=True, narrowing_steps=2)),
    ("Octagon (base)", AnalysisConfig(domain="octagon", widening_delay=2, use_thresholds=False, narrowing_steps=0)),
    ("Octagon (+narrow)", AnalysisConfig(domain="octagon", widening_delay=2, use_thresholds=False, narrowing_steps=2)),
    ("Octagon (+thresh)", AnalysisConfig(domain="octagon", widening_delay=2, use_thresholds=True, narrowing_steps=0)),
    ("Octagon (+narrow+thresh)", AnalysisConfig(domain="octagon", widening_delay=2, use_thresholds=True, narrowing_steps=2)),
]


@dataclass
class CaseOutcome:
    case_id: str
    file: str
    category: str
    expected: str  # 'SAFE' | 'OOB'
    total_accesses: int
    safe_proved: int
    warnings: int
    definite_oob: int
    verdict: str   # 'PASS_SAFE' | 'FALSE_ALARM' | 'CAUGHT_OOB' | 'MISSED_OOB_UNSOUND'
    soundness_ok: bool
    elapsed_ms: float


@dataclass
class ConfigSummary:
    label: str
    config: AnalysisConfig
    safe_cases_total: int = 0
    safe_cases_proved: int = 0
    safe_accesses_total: int = 0
    safe_accesses_proved: int = 0
    oob_cases_total: int = 0
    oob_cases_caught: int = 0
    oob_cases_definite: int = 0
    missed_oob_unsound: int = 0
    postfixpoint_all_ok: bool = True
    total_ms: float = 0.0
    cases: List[CaseOutcome] = field(default_factory=list)

    @property
    def safe_case_rate(self) -> float:
        return (100.0 * self.safe_cases_proved / self.safe_cases_total) if self.safe_cases_total else 0.0

    @property
    def safe_access_rate(self) -> float:
        return (100.0 * self.safe_accesses_proved / self.safe_accesses_total) if self.safe_accesses_total else 0.0

    @property
    def oob_catch_rate(self) -> float:
        return (100.0 * self.oob_cases_caught / self.oob_cases_total) if self.oob_cases_total else 0.0


@dataclass
class BenchmarkSuiteResult:
    manifest_path: str
    summaries: List[ConfigSummary]

    def to_dict(self) -> Dict:
        return {
            "manifest": self.manifest_path,
            "configs": [
                {
                    "label": s.label,
                    "domain": s.config.domain,
                    "use_thresholds": s.config.use_thresholds,
                    "narrowing_steps": s.config.narrowing_steps,
                    "safe_cases_proved": s.safe_cases_proved,
                    "safe_cases_total": s.safe_cases_total,
                    "safe_case_rate_pct": round(s.safe_case_rate, 1),
                    "safe_accesses_proved": s.safe_accesses_proved,
                    "safe_accesses_total": s.safe_accesses_total,
                    "safe_access_rate_pct": round(s.safe_access_rate, 1),
                    "oob_cases_caught": s.oob_cases_caught,
                    "oob_cases_total": s.oob_cases_total,
                    "oob_cases_definite": s.oob_cases_definite,
                    "missed_oob_unsound": s.missed_oob_unsound,
                    "postfixpoint_all_ok": s.postfixpoint_all_ok,
                    "total_ms": round(s.total_ms, 2),
                    "cases": [c.__dict__ for c in s.cases],
                }
                for s in self.summaries
            ],
        }


def run_benchmarks(
    manifest_path: str,
    configs: Optional[List[Tuple[str, AnalysisConfig]]] = None,
) -> BenchmarkSuiteResult:
    mpath = Path(manifest_path)
    base_dir = mpath.parent
    manifest = json.loads(mpath.read_text(encoding="utf-8"))
    cfg_list = configs or DEFAULT_CONFIGS

    # Pre-read files once
    loaded = [
        (entry, (base_dir / entry["file"]).read_text(encoding="utf-8"))
        for entry in manifest["cases"]
    ]

    summaries: List[ConfigSummary] = []
    for label, cfg in cfg_list:
        summary = ConfigSummary(label=label, config=cfg)
        for entry, src in loaded:
            rep: AnalysisReport = analyze_source(src, entry["file"], cfg)
            checks = rep.all_bounds_checks
            asserts = rep.all_assert_checks
            safe_n = sum(1 for c in checks if c.status in ("SAFE", "UNREACHABLE"))
            warn_n = sum(1 for c in checks if c.status == "WARNING")
            oob_n = sum(1 for c in checks if c.status == "DEFINITE_OOB")
            assert_bad = sum(1 for a in asserts if a.status in ("WARNING", "DEFINITE_FAIL"))
            sound_ok = all(f.soundness_verified for f in rep.functions)
            if not sound_ok:
                summary.postfixpoint_all_ok = False
            summary.total_ms += rep.total_ms

            expected = entry["expected"].upper()
            has_alarm = (warn_n + oob_n + assert_bad) > 0
            if expected == "SAFE":
                summary.safe_cases_total += 1
                summary.safe_accesses_total += len(checks)
                summary.safe_accesses_proved += safe_n
                if not has_alarm:
                    summary.safe_cases_proved += 1
                    verdict = "PASS_SAFE"
                else:
                    verdict = "FALSE_ALARM"
            else:
                summary.oob_cases_total += 1
                if has_alarm:
                    summary.oob_cases_caught += 1
                    if oob_n > 0:
                        summary.oob_cases_definite += 1
                    verdict = "CAUGHT_OOB"
                else:
                    summary.missed_oob_unsound += 1
                    verdict = "MISSED_OOB_UNSOUND"

            summary.cases.append(CaseOutcome(
                case_id=entry["id"],
                file=entry["file"],
                category=entry["category"],
                expected=expected,
                total_accesses=len(checks),
                safe_proved=safe_n,
                warnings=warn_n,
                definite_oob=oob_n,
                verdict=verdict,
                soundness_ok=sound_ok,
                elapsed_ms=round(rep.total_ms, 2),
            ))
        summaries.append(summary)

    return BenchmarkSuiteResult(manifest_path=str(mpath), summaries=summaries)


def format_markdown_table(result: BenchmarkSuiteResult) -> str:
    lines = [
        "| 配置 | 安全用例证明率 | 安全访问证明率 | 真越界检出率 (零漏报) | 确凿越界数 | 漏报数 (Unsound) | 总耗时 (ms) |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for s in result.summaries:
        lines.append(
            f"| {s.label} "
            f"| {s.safe_cases_proved}/{s.safe_cases_total} ({s.safe_case_rate:.1f}%) "
            f"| {s.safe_accesses_proved}/{s.safe_accesses_total} ({s.safe_access_rate:.1f}%) "
            f"| {s.oob_cases_caught}/{s.oob_cases_total} ({s.oob_catch_rate:.1f}%) "
            f"| {s.oob_cases_definite} "
            f"| {s.missed_oob_unsound} "
            f"| {s.total_ms:.1f} |"
        )
    return "\n".join(lines)
