"""Dynamic soundness verification: concrete CFG execution oracle + optional clang ASan check."""

from __future__ import annotations

import os
import random
import shutil
import subprocess
import tempfile
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Tuple

from ..analysis.engine import AnalysisConfig, FixpointResult
from ..analysis.verifier import AnalysisReport, analyze_source
from ..domains.base import c_div
from ..frontend.ast_nodes import (
    ArraySubscript, BinaryOp, CallExpr, Expr, FunctionDef, IntLit,
    NondetExpr, TernaryOp, UnaryOp, Var,
)
from ..frontend.cfg import (
    ArrayDeclAction, ArrayWriteAction, AssertAction, AssignAction,
    CFG, ExprCheckAction, GuardAction, NoopAction, len_var_name,
)
from ..frontend.parser import parse_c


@dataclass
class SoundnessViolation:
    file: str
    func: str
    kind: str  # 'INVARIANT_BREACH' | 'SAFE_CLAIM_OOB' | 'CLANG_ASAN_FAIL'
    detail: str
    inputs: Dict[str, int]


@dataclass
class SoundnessReport:
    files_checked: int = 0
    functions_checked: int = 0
    concrete_runs: int = 0
    state_checks: int = 0
    clang_compiled: int = 0
    clang_runs: int = 0
    oob_confirmed_by_exec: int = 0
    violations: List[SoundnessViolation] = field(default_factory=list)

    @property
    def passed(self) -> bool:
        return len(self.violations) == 0


class _RuntimeStop(Exception):
    pass


class _AssumeFalse(_RuntimeStop):
    pass


class _RuntimeOOB(_RuntimeStop):
    def __init__(self, array: str, dim: int, idx: int, length: int, loc_str: str):
        super().__init__(f"{loc_str}: {array}[{idx}] out of bounds [0, {length})")
        self.array = array
        self.dim = dim
        self.idx = idx
        self.length = length
        self.loc_str = loc_str


class _RuntimeAssertFail(_RuntimeStop):
    def __init__(self, loc_str: str):
        super().__init__(f"{loc_str}: assertion failed")
        self.loc_str = loc_str


def _eval_concrete(
    expr: Expr,
    env: Dict[str, int],
    arrays: Dict[str, List[int]],
    array_dims: Dict[str, Tuple[int, ...]],
    rng: random.Random,
    check_oob: bool = True,
) -> int:
    if isinstance(expr, IntLit):
        return expr.value
    if isinstance(expr, Var):
        return env.get(expr.name, 0)
    if isinstance(expr, NondetExpr):
        return rng.randint(0, 20) if expr.non_negative else rng.randint(-15, 20)
    if isinstance(expr, ArraySubscript):
        dims = array_dims.get(expr.array, ())
        flat = 0
        for d, idx_e in enumerate(expr.indices):
            iv = _eval_concrete(idx_e, env, arrays, array_dims, rng, check_oob)
            dim_len = dims[d] if d < len(dims) else 0
            if check_oob and (iv < 0 or iv >= dim_len):
                raise _RuntimeOOB(expr.array, d, iv, dim_len, str(expr.loc))
            stride = 1
            for k in range(d + 1, len(dims)):
                stride *= max(1, dims[k])
            flat += iv * stride
        buf = arrays.get(expr.array)
        if buf is not None and 0 <= flat < len(buf):
            return buf[flat]
        return 0
    if isinstance(expr, UnaryOp):
        v = _eval_concrete(expr.operand, env, arrays, array_dims, rng, check_oob)
        if expr.op == "+":
            return +v
        if expr.op == "-":
            return -v
        if expr.op == "!":
            return 0 if v != 0 else 1
        if expr.op == "~":
            return ~v
        return v
    if isinstance(expr, BinaryOp):
        if expr.op == "&&":
            lv = _eval_concrete(expr.left, env, arrays, array_dims, rng, check_oob)
            if lv == 0:
                return 0
            return 1 if _eval_concrete(expr.right, env, arrays, array_dims, rng, check_oob) != 0 else 0
        if expr.op == "||":
            lv = _eval_concrete(expr.left, env, arrays, array_dims, rng, check_oob)
            if lv != 0:
                return 1
            return 1 if _eval_concrete(expr.right, env, arrays, array_dims, rng, check_oob) != 0 else 0
        lv = _eval_concrete(expr.left, env, arrays, array_dims, rng, check_oob)
        rv = _eval_concrete(expr.right, env, arrays, array_dims, rng, check_oob)
        if expr.op == "+":
            return lv + rv
        if expr.op == "-":
            return lv - rv
        if expr.op == "*":
            return lv * rv
        if expr.op == "/":
            if rv == 0:
                raise _AssumeFalse()
            return c_div(lv, rv)
        if expr.op == "%":
            if rv == 0:
                raise _AssumeFalse()
            return lv - c_div(lv, rv) * rv
        if expr.op == "<<":
            return lv << max(0, min(rv, 16))
        if expr.op == ">>":
            return lv >> max(0, min(rv, 16))
        if expr.op == "&":
            return lv & rv
        if expr.op == "|":
            return lv | rv
        if expr.op == "^":
            return lv ^ rv
        if expr.op == "<":
            return 1 if lv < rv else 0
        if expr.op == "<=":
            return 1 if lv <= rv else 0
        if expr.op == ">":
            return 1 if lv > rv else 0
        if expr.op == ">=":
            return 1 if lv >= rv else 0
        if expr.op == "==":
            return 1 if lv == rv else 0
        if expr.op == "!=":
            return 1 if lv != rv else 0
        return 0
    if isinstance(expr, TernaryOp):
        c = _eval_concrete(expr.cond, env, arrays, array_dims, rng, check_oob)
        branch = expr.then_expr if c != 0 else expr.else_expr
        return _eval_concrete(branch, env, arrays, array_dims, rng, check_oob)
    if isinstance(expr, CallExpr):
        for a in expr.args:
            _eval_concrete(a, env, arrays, array_dims, rng, check_oob)
        return rng.randint(-10, 10)
    return 0


def _run_concrete_trace(
    cfg: CFG,
    fp: FixpointResult,
    init_env: Dict[str, int],
    rng: random.Random,
    safe_locs: set,
    max_steps: int = 4000,
) -> Tuple[int, Optional[SoundnessViolation], bool]:
    """Execute one concrete run on `cfg`, checking every visited node against `fp.states`."""
    env: Dict[str, int] = dict(init_env)
    arrays: Dict[str, List[int]] = {}
    array_dims: Dict[str, Tuple[int, ...]] = {}
    # Pre-initialize parameter arrays whose length is in init_env
    for arr_name, ndims in cfg.array_info.items():
        dims = []
        for d in range(ndims):
            lv = len_var_name(arr_name, d)
            if lv in env:
                dims.append(max(0, env[lv]))
        if len(dims) == ndims:
            array_dims[arr_name] = tuple(dims)
            total = 1
            for s in dims:
                total *= max(0, s)
            arrays[arr_name] = [rng.randint(-20, 20) for _ in range(min(total, 4096))]

    cur = cfg.entry
    checks = 0
    hit_oob = False

    for _ in range(max_steps):
        # Verify soundness of static abstract state at node `cur`!
        st = fp.states[cur]
        ok, reason = st.check_concrete_point(env)
        checks += 1
        if not ok:
            return checks, SoundnessViolation(
                file="", func=cfg.func_name, kind="INVARIANT_BREACH",
                detail=f"Node N{cur} ({cfg.nodes[cur].label}): {reason}",
                inputs=dict(init_env),
            ), hit_oob

        node = cfg.nodes[cur]
        if cur == cfg.exit or not node.out_edges:
            return checks, None, hit_oob

        # Choose taken edge
        taken = None
        for edge in node.out_edges:
            act = edge.action
            if isinstance(act, GuardAction):
                try:
                    cval = _eval_concrete(act.cond, env, arrays, array_dims, rng, check_oob=True)
                except _RuntimeOOB as oob:
                    hit_oob = True
                    if oob.loc_str in safe_locs:
                        return checks, SoundnessViolation(
                            file="", func=cfg.func_name, kind="SAFE_CLAIM_OOB",
                            detail=f"Claimed SAFE but triggered OOB at {oob}",
                            inputs=dict(init_env),
                        ), True
                    return checks, None, True
                except _AssumeFalse:
                    return checks, None, hit_oob
                cond_true = (cval != 0)
                if cond_true != act.negate:
                    taken = edge
                    break
            else:
                taken = edge
                break

        if taken is None:
            # Guard condition was false with no alternate edge (e.g. `assume(false)` / `requires`)
            return checks, None, hit_oob

        act = taken.action
        try:
            if isinstance(act, AssignAction):
                val = _eval_concrete(act.expr, env, arrays, array_dims, rng, check_oob=True)
                env[act.var] = val
                # If this assigns a length var of an array param, ensure backing array exists
                for (aname, dim_i), lv in cfg.length_vars.items():
                    if lv == act.var and dim_i == 0 and aname not in array_dims:
                        sz = max(0, val)
                        array_dims[aname] = (sz,)
                        arrays[aname] = [rng.randint(-20, 20) for _ in range(min(sz, 4096))]
            elif isinstance(act, ArrayDeclAction):
                dims_resolved: List[int] = []
                for d, de in enumerate(act.dims):
                    sz = _eval_concrete(de, env, arrays, array_dims, rng, check_oob=True) if de is not None else 0
                    if sz < 0:
                        raise _AssumeFalse()
                    lv = len_var_name(act.name, d)
                    env[lv] = sz
                    dims_resolved.append(sz)
                array_dims[act.name] = tuple(dims_resolved)
                total = 1
                for s in dims_resolved:
                    total *= s
                arrays[act.name] = [rng.randint(-20, 20) for _ in range(min(total, 4096))]
            elif isinstance(act, ArrayWriteAction):
                dims = array_dims.get(act.array, ())
                flat = 0
                for d, idx_e in enumerate(act.indices):
                    iv = _eval_concrete(idx_e, env, arrays, array_dims, rng, check_oob=True)
                    dim_len = dims[d] if d < len(dims) else 0
                    if iv < 0 or iv >= dim_len:
                        raise _RuntimeOOB(act.array, d, iv, dim_len, str(act.loc))
                    stride = 1
                    for k in range(d + 1, len(dims)):
                        stride *= max(1, dims[k])
                    flat += iv * stride
                val = _eval_concrete(act.value, env, arrays, array_dims, rng, check_oob=True)
                buf = arrays.get(act.array)
                if buf is not None and 0 <= flat < len(buf):
                    buf[flat] = val
            elif isinstance(act, ExprCheckAction):
                _eval_concrete(act.expr, env, arrays, array_dims, rng, check_oob=True)
            elif isinstance(act, AssertAction):
                cval = _eval_concrete(act.cond, env, arrays, array_dims, rng, check_oob=True)
                if cval == 0:
                    raise _RuntimeAssertFail(str(act.loc))
        except _RuntimeOOB as oob:
            hit_oob = True
            if oob.loc_str in safe_locs:
                return checks, SoundnessViolation(
                    file="", func=cfg.func_name, kind="SAFE_CLAIM_OOB",
                    detail=f"Claimed SAFE but triggered OOB at {oob}",
                    inputs=dict(init_env),
                ), True
            return checks, None, True
        except (_AssumeFalse, _RuntimeAssertFail):
            return checks, None, hit_oob

        cur = taken.dst

    return checks, None, hit_oob


def _generate_param_envs(fn: FunctionDef, cfg: CFG, trials: int, rng: random.Random) -> List[Dict[str, int]]:
    """Generate boundary + random concrete inputs for a function."""
    scalar_params = [p for p in fn.params if not p.is_array]
    envs: List[Dict[str, int]] = []
    # Deterministic boundary cases first (0, 1, 2, 5, 10, 16)
    boundary_vals = [0, 1, 2, 3, 5, 8, 12]
    for b in boundary_vals:
        env: Dict[str, int] = {}
        for p in scalar_params:
            env[p.name] = b
        envs.append(env)
    # Random cases (including negative values for signed non-length params)
    len_params = {lp for _, lp in cfg.param_length_assumptions}
    for _ in range(max(0, trials - len(envs))):
        env = {}
        for p in scalar_params:
            if p.name in len_params or p.is_unsigned:
                env[p.name] = rng.randint(0, 24)
            else:
                env[p.name] = rng.randint(-12, 24)
        envs.append(env)
    return envs


def _try_clang_asan_check(source: str, fn: FunctionDef, cfg: CFG, report: SoundnessReport, filename: str) -> None:
    """Compile the real C function with `clang -fsanitize=address,undefined` and run concrete drivers."""
    clang = shutil.which("clang")
    if not clang:
        return
    # Only generate a driver for simple 1D int*/int[] + scalar int signatures (or void main-like functions)
    if fn.name == "main":
        return
    for p in fn.params:
        if p.is_array and len(p.array_dims) > 1:
            return

    len_map = dict(cfg.param_length_assumptions)
    # Build a small self-contained C harness that invokes `fn` on boundary sizes
    sizes_list = "{1, 2, 3, 5, 10, 16}" if fn.requires else "{0, 1, 2, 3, 5, 10, 16}"
    sizes_n = 6 if fn.requires else 7
    harness_lines = [
        "#include <assert.h>",
        "#include <stdlib.h>",
        "#include <stdint.h>",
        "static unsigned int __ob_seed = 12345u;",
        "int __VERIFIER_nondet_int(void) { __ob_seed = __ob_seed * 1103515245u + 12345u; return (int)((__ob_seed >> 16) & 31) - 10; }",
        "unsigned int __VERIFIER_nondet_uint(void) { __ob_seed = __ob_seed * 1103515245u + 12345u; return (__ob_seed >> 16) & 31u; }",
        "int nondet_int(void) { return __VERIFIER_nondet_int(); }",
        "void __VERIFIER_assume(int c) { if (!c) exit(0); }",
        "void assume(int c) { if (!c) exit(0); }",
        "void __VERIFIER_assert(int c) { if (!c) abort(); }",
        "void reach_error(void) { abort(); }",
        source,
        "int main(void) {",
        f"  int sizes[] = {sizes_list};",
        f"  for (int ti = 0; ti < {sizes_n}; ti++) {{",
        "    int __sz = sizes[ti];",
    ]
    call_args: List[str] = []
    allocs: List[str] = []
    for i, p in enumerate(fn.params):
        if p.is_array:
            arr_var = f"__arr_{i}"
            dim_sz = "__sz"
            if p.array_dims and p.array_dims[0] is not None and isinstance(p.array_dims[0], IntLit):
                dim_sz = str(max(1, p.array_dims[0].value))
            harness_lines.append(f"    int *{arr_var} = (int*)calloc((size_t)({dim_sz} > 0 ? {dim_sz} : 1), sizeof(int));")
            allocs.append(arr_var)
            call_args.append(arr_var)
        else:
            if p.name in len_map.values():
                call_args.append("__sz")
            else:
                call_args.append("(__sz > 1 ? __sz / 2 : 1)")
    harness_lines.append(f"    {fn.name}({', '.join(call_args)});")
    for av in allocs:
        harness_lines.append(f"    free({av});")
    harness_lines.append("  }")
    harness_lines.append("  return 0;")
    harness_lines.append("}")
    c_code = "\n".join(harness_lines)

    with tempfile.TemporaryDirectory(prefix="octabound_asan_") as td:
        src_path = os.path.join(td, "driver.c")
        bin_path = os.path.join(td, "driver")
        with open(src_path, "w", encoding="utf-8") as f:
            f.write(c_code)
        comp = subprocess.run(
            [clang, "-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-w", src_path, "-o", bin_path],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=15,
        )
        if comp.returncode != 0:
            return
        report.clang_compiled += 1
        run = subprocess.run([bin_path], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=10)
        report.clang_runs += 1
        if run.returncode != 0:
            report.violations.append(SoundnessViolation(
                file=filename, func=fn.name, kind="CLANG_ASAN_FAIL",
                detail=f"All checks claimed SAFE, but clang ASan/UBSan crashed (rc={run.returncode}): {run.stderr.strip()[:240]}",
                inputs={"sizes": 7},
            ))


def verify_program_soundness(
    source: str,
    filename: str = "<input>",
    config: Optional[AnalysisConfig] = None,
    trials: int = 50,
    seed: int = 2026,
    with_clang: bool = False,
) -> SoundnessReport:
    """Dynamically test static analysis soundness for all functions in `source`."""
    rep = SoundnessReport(files_checked=1)
    cfg_opt = config or AnalysisConfig(domain="octagon")
    analysis: AnalysisReport = analyze_source(source, filename, cfg_opt)
    prog = parse_c(source)
    rng = random.Random(seed)

    for fn, fn_rep in zip(prog.functions, analysis.functions):
        assert fn_rep.fixpoint is not None
        fp = fn_rep.fixpoint
        cfg = fp.cfg
        rep.functions_checked += 1
        safe_locs = {str(c.loc) for c in fn_rep.bounds_checks if c.status in ("SAFE", "UNREACHABLE")}

        envs = _generate_param_envs(fn, cfg, trials, rng)
        any_oob = False
        for env in envs:
            checks, viol, hit_oob = _run_concrete_trace(cfg, fp, env, rng, safe_locs)
            rep.concrete_runs += 1
            rep.state_checks += checks
            if hit_oob:
                any_oob = True
            if viol is not None:
                viol.file = filename
                rep.violations.append(viol)
                break
        if any_oob:
            rep.oob_confirmed_by_exec += 1

        # If static analyzer proved ALL array accesses & assertions SAFE, cross-check with real clang ASan!
        all_safe = (
            len(fn_rep.bounds_checks) > 0
            and fn_rep.warning_count == 0
            and fn_rep.oob_count == 0
            and all(a.status in ("SAFE", "UNREACHABLE") for a in fn_rep.assert_checks)
        )
        if with_clang and all_safe and rep.passed:
            _try_clang_asan_check(source, fn, cfg, rep, filename)

    return rep


def verify_benchmark_soundness(
    manifest_path: str,
    config: Optional[AnalysisConfig] = None,
    trials: int = 50,
    seed: int = 2026,
    with_clang: bool = True,
) -> SoundnessReport:
    """Run dynamic soundness verification across all benchmark files in manifest.json."""
    import json
    mpath = Path(manifest_path)
    base_dir = mpath.parent
    manifest = json.loads(mpath.read_text(encoding="utf-8"))
    total = SoundnessReport()
    for i, entry in enumerate(manifest["cases"]):
        fpath = base_dir / entry["file"]
        src = fpath.read_text(encoding="utf-8")
        sub = verify_program_soundness(
            src,
            filename=entry["file"],
            config=config,
            trials=trials,
            seed=seed + i * 31,
            with_clang=with_clang,
        )
        total.files_checked += sub.files_checked
        total.functions_checked += sub.functions_checked
        total.concrete_runs += sub.concrete_runs
        total.state_checks += sub.state_checks
        total.clang_compiled += sub.clang_compiled
        total.clang_runs += sub.clang_runs
        total.oob_confirmed_by_exec += sub.oob_confirmed_by_exec
        total.violations.extend(sub.violations)
    return total
