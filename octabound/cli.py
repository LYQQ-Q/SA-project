"""Command-line interface for OctaBound."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from .analysis.engine import AnalysisConfig
from .analysis.verifier import analyze_source
from .frontend.cfg import build_cfg
from .frontend.parser import parse_c
from .validation.benchmark import format_markdown_table, run_benchmarks
from .validation.soundness_fuzzer import verify_benchmark_soundness


def _cmd_check(args: argparse.Namespace) -> int:
    fpath = Path(args.file)
    source = fpath.read_text(encoding="utf-8")
    cfg = AnalysisConfig(
        domain=args.domain,
        widening_delay=args.widening_delay,
        use_thresholds=not args.no_thresholds,
        narrowing_steps=0 if args.no_narrow else args.narrow_steps,
    )
    rep = analyze_source(source, str(fpath), cfg)

    if args.json:
        payload = {
            "file": rep.source_name,
            "domain": cfg.domain,
            "total_ms": round(rep.total_ms, 2),
            "functions": [
                {
                    "name": f.func_name,
                    "iterations": f.iterations,
                    "narrowing_applied": f.narrowing_applied,
                    "soundness_verified": f.soundness_verified,
                    "param_length_assumptions": f.param_length_assumptions,
                    "bounds_checks": [
                        {
                            "loc": str(c.loc), "array": c.array, "dim": c.dim,
                            "index": c.index_expr, "status": c.status,
                            "index_interval": c.index_interval,
                            "length_interval": c.length_interval,
                            "detail": c.detail,
                        }
                        for c in f.bounds_checks
                    ],
                    "assert_checks": [
                        {"loc": str(a.loc), "cond": a.cond_expr, "status": a.status, "detail": a.detail}
                        for a in f.assert_checks
                    ],
                    "loop_invariants": {f"N{k}": v for k, v in f.loop_invariants.items()},
                }
                for f in rep.functions
            ],
        }
        print(json.dumps(payload, indent=2, ensure_ascii=False))
        return 0

    print(f"=== OctaBound [{cfg.domain}] {fpath} ({rep.total_ms:.2f} ms) ===")
    any_alarm = False
    for f in rep.functions:
        assump = ", ".join(f"len({a})=={lp}" for a, lp in f.param_length_assumptions)
        assump_s = f" | assumed: {assump}" if assump else ""
        print(
            f"\nFunction `{f.func_name}` "
            f"(iters={f.iterations}, narrow={f.narrowing_applied}, "
            f"postfixpoint={'OK' if f.soundness_verified else 'FAIL'}{assump_s})"
        )
        if not f.bounds_checks and not f.assert_checks:
            print("  (no array accesses or assertions)")
        for c in f.bounds_checks:
            if c.status in ("WARNING", "DEFINITE_OOB"):
                any_alarm = True
            tag = f"[{c.status:12s}]"
            dim_s = f"[dim {c.dim}]" if c.dim > 0 else ""
            print(f"  {tag} {c.loc} {c.array}{dim_s}[{c.index_expr}]  ->  {c.detail}")
        for a in f.assert_checks:
            if a.status in ("WARNING", "DEFINITE_FAIL"):
                any_alarm = True
            print(f"  [{a.status:12s}] {a.loc} assert({a.cond_expr})  ->  {a.detail}")
        if args.show_invariants and f.loop_invariants:
            print("  Loop invariants:")
            for nid, invs in sorted(f.loop_invariants.items()):
                joined = ", ".join(invs) if invs else "⊤"
                print(f"    N{nid}: {joined}")

    return 1 if (any_alarm and args.strict) else 0


def _cmd_bench(args: argparse.Namespace) -> int:
    res = run_benchmarks(args.manifest)
    if args.json:
        print(json.dumps(res.to_dict(), indent=2, ensure_ascii=False))
        return 0
    print(format_markdown_table(res))
    if args.verbose:
        print("\nPer-case comparison (Interval vs Zone vs Octagon full):")
        s_int, s_zone, s_oct = res.summaries[0], res.summaries[1], res.summaries[-1]
        print(f"{'Case':34s} {'Exp':5s} {'Interval':13s} {'Zone':13s} {'Octagon':13s}")
        print("-" * 82)
        for ci, cz, co in zip(s_int.cases, s_zone.cases, s_oct.cases):
            print(f"{ci.case_id:34s} {ci.expected:5s} {ci.verdict:13s} {cz.verdict:13s} {co.verdict:13s}")
    return 0


def _cmd_verify_soundness(args: argparse.Namespace) -> int:
    cfg = AnalysisConfig(
        domain=args.domain,
        use_thresholds=not args.no_thresholds,
        narrowing_steps=0 if args.no_narrow else 2,
    )
    rep = verify_benchmark_soundness(
        args.manifest, config=cfg, trials=args.trials, seed=args.seed, with_clang=args.with_clang
    )
    print(f"=== Dynamic Soundness Verification [{cfg.domain}] ===")
    print(f"  Files checked           : {rep.files_checked}")
    print(f"  Functions checked       : {rep.functions_checked}")
    print(f"  Concrete CFG executions : {rep.concrete_runs}")
    print(f"  Invariant state checks  : {rep.state_checks}")
    print(f"  Clang ASan binaries run : {rep.clang_runs} (compiled={rep.clang_compiled})")
    print(f"  Buggy OOBs confirmed    : {rep.oob_confirmed_by_exec}")
    print(f"  Soundness violations    : {len(rep.violations)}")
    for v in rep.violations:
        print(f"  [VIOLATION] {v.file}::{v.func} ({v.kind}): {v.detail} | inputs={v.inputs}")
    return 0 if rep.passed else 1


def _cmd_dump_cfg(args: argparse.Namespace) -> int:
    src = Path(args.file).read_text(encoding="utf-8")
    prog = parse_c(src)
    for fn in prog.functions:
        print(build_cfg(fn, prog.globals).dump())
        print()
    return 0


def main(argv=None) -> int:
    p = argparse.ArgumentParser(
        prog="octabound",
        description="OctaBound: Relational Abstract Interpretation (Interval / Zone / Octagon) Array Bounds Verifier for C",
    )
    sub = p.add_subparsers(dest="cmd", required=True)

    pc = sub.add_parser("check", help="Analyze a C file for array out-of-bounds and assertions")
    pc.add_argument("file", help="Path to C source file")
    pc.add_argument("--domain", choices=["interval", "zone", "octagon"], default="octagon")
    pc.add_argument("--widening-delay", type=int, default=2)
    pc.add_argument("--no-thresholds", action="store_true")
    pc.add_argument("--no-narrow", action="store_true")
    pc.add_argument("--narrow-steps", type=int, default=2)
    pc.add_argument("--show-invariants", action="store_true")
    pc.add_argument("--json", action="store_true")
    pc.add_argument("--strict", action="store_true", help="Exit 1 if any warning or OOB is reported")
    pc.set_defaults(func=_cmd_check)

    pb = sub.add_parser("bench", help="Run multi-domain and ablation benchmark suite")
    pb.add_argument("--manifest", default="benchmarks/manifest.json")
    pb.add_argument("--verbose", "-v", action="store_true")
    pb.add_argument("--json", action="store_true")
    pb.set_defaults(func=_cmd_bench)

    pv = sub.add_parser("verify-soundness", help="Dynamically cross-check static invariants via CFG execution + clang ASan")
    pv.add_argument("--manifest", default="benchmarks/manifest.json")
    pv.add_argument("--domain", choices=["interval", "zone", "octagon"], default="octagon")
    pv.add_argument("--trials", type=int, default=50)
    pv.add_argument("--seed", type=int, default=2026)
    pv.add_argument("--no-thresholds", action="store_true")
    pv.add_argument("--no-narrow", action="store_true")
    pv.add_argument("--with-clang", action="store_true", default=True)
    pv.add_argument("--no-clang", dest="with_clang", action="store_false")
    pv.set_defaults(func=_cmd_verify_soundness)

    pd = sub.add_parser("dump-cfg", help="Dump lowered CFG of a C file")
    pd.add_argument("file")
    pd.set_defaults(func=_cmd_dump_cfg)

    args = p.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
