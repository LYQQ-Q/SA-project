"""Array-bounds and explicit assertion verifier built on top of the fixpoint engine."""

from __future__ import annotations

import time
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple

from ..domains.base import (
    AbstractDomain, INF, LinearExpr, expr_to_linear, is_inf, neg_bound,
)
from ..frontend.ast_nodes import (
    ArraySubscript, BinaryOp, CallExpr, Expr, FunctionDef, IntLit,
    NondetExpr, SourceLoc, TernaryOp, UnaryOp, Var,
)
from ..frontend.cfg import (
    ArrayDeclAction, ArrayWriteAction, AssertAction, AssignAction,
    CFG, ExprCheckAction, GuardAction, build_cfg, len_var_name,
)
from ..frontend.parser import parse_c
from .engine import AnalysisConfig, FixpointResult, run_fixpoint


@dataclass(frozen=True)
class BoundsCheckResult:
    func_name: str
    loc: SourceLoc
    array: str
    dim: int
    index_expr: str
    status: str  # 'SAFE' | 'DEFINITE_OOB' | 'WARNING' | 'UNREACHABLE'
    lower_proved: bool
    upper_proved: bool
    index_interval: str
    length_interval: str
    detail: str


@dataclass(frozen=True)
class AssertCheckResult:
    func_name: str
    loc: SourceLoc
    cond_expr: str
    status: str  # 'SAFE' | 'DEFINITE_FAIL' | 'WARNING' | 'UNREACHABLE'
    detail: str


@dataclass
class FunctionReport:
    func_name: str
    domain: str
    iterations: int
    narrowing_applied: int
    soundness_verified: bool
    elapsed_ms: float
    param_length_assumptions: List[Tuple[str, str]]
    bounds_checks: List[BoundsCheckResult] = field(default_factory=list)
    assert_checks: List[AssertCheckResult] = field(default_factory=list)
    loop_invariants: Dict[int, List[str]] = field(default_factory=dict)
    fixpoint: Optional[FixpointResult] = None

    @property
    def safe_count(self) -> int:
        return sum(1 for c in self.bounds_checks if c.status in ("SAFE", "UNREACHABLE"))

    @property
    def warning_count(self) -> int:
        return sum(1 for c in self.bounds_checks if c.status == "WARNING")

    @property
    def oob_count(self) -> int:
        return sum(1 for c in self.bounds_checks if c.status == "DEFINITE_OOB")


@dataclass
class AnalysisReport:
    source_name: str
    config: AnalysisConfig
    functions: List[FunctionReport]
    total_ms: float

    @property
    def all_bounds_checks(self) -> List[BoundsCheckResult]:
        return [c for f in self.functions for c in f.bounds_checks]

    @property
    def all_assert_checks(self) -> List[AssertCheckResult]:
        return [a for f in self.functions for a in f.assert_checks]


def format_expr(expr: Expr) -> str:
    if isinstance(expr, IntLit):
        return str(expr.value)
    if isinstance(expr, Var):
        return expr.name
    if isinstance(expr, NondetExpr):
        return "nondet_uint()" if expr.non_negative else "nondet_int()"
    if isinstance(expr, UnaryOp):
        return f"({expr.op}{format_expr(expr.operand)})"
    if isinstance(expr, BinaryOp):
        return f"({format_expr(expr.left)} {expr.op} {format_expr(expr.right)})"
    if isinstance(expr, TernaryOp):
        return f"({format_expr(expr.cond)} ? {format_expr(expr.then_expr)} : {format_expr(expr.else_expr)})"
    if isinstance(expr, ArraySubscript):
        idx_s = "".join(f"[{format_expr(i)}]" for i in expr.indices)
        return f"{expr.array}{idx_s}"
    if isinstance(expr, CallExpr):
        args_s = ", ".join(format_expr(a) for a in expr.args)
        return f"{expr.callee}({args_s})"
    return str(expr)


def _check_single_subscript(
    func_name: str,
    cfg: CFG,
    state: AbstractDomain,
    arr_name: str,
    dim: int,
    idx_expr: Expr,
    loc: SourceLoc,
) -> BoundsCheckResult:
    idx_str = format_expr(idx_expr)
    if state.is_bottom():
        return BoundsCheckResult(
            func_name=func_name, loc=loc, array=arr_name, dim=dim,
            index_expr=idx_str, status="UNREACHABLE",
            lower_proved=True, upper_proved=True,
            index_interval="⊥", length_interval="⊥",
            detail="unreachable code path",
        )

    lv = len_var_name(arr_name, dim)
    has_len = (arr_name, dim) in cfg.length_vars
    idx_iv = state.eval_interval(idx_expr)
    len_iv = state.get_interval(lv) if has_len else None

    lin = expr_to_linear(idx_expr)
    if lin is not None:
        idx_lb = neg_bound(state.upper_bound_linear(lin.neg()))
        idx_ub = state.upper_bound_linear(lin)
        lower_proved = idx_lb >= 0
        definite_neg = idx_ub <= -1

        if has_len:
            gap = lin.sub(LinearExpr.var(lv))  # idx - len(a)
            gap_ub = state.upper_bound_linear(gap)
            gap_lb = neg_bound(state.upper_bound_linear(gap.neg()))
            upper_proved = gap_ub <= -1
            definite_over = gap_lb >= 0
        else:
            upper_proved = False
            definite_over = False
    else:
        lower_proved = idx_iv.lo >= 0
        definite_neg = idx_iv.hi <= -1
        if has_len and len_iv is not None:
            upper_proved = idx_iv.hi < len_iv.lo
            definite_over = (not is_inf(len_iv.hi)) and (idx_iv.lo >= len_iv.hi)
        else:
            upper_proved = False
            definite_over = False

    if lower_proved and upper_proved:
        status = "SAFE"
        detail = f"proved 0 ≤ {idx_str} < len({arr_name})"
    elif definite_neg:
        status = "DEFINITE_OOB"
        detail = f"index {idx_str} ∈ {idx_iv} is definitely negative (< 0)"
    elif definite_over:
        status = "DEFINITE_OOB"
        detail = f"index {idx_str} ∈ {idx_iv} definitely reaches/exceeds len({arr_name}) ∈ {len_iv}"
    else:
        status = "WARNING"
        missing: List[str] = []
        if not lower_proved:
            missing.append(f"lower bound 0 ≤ {idx_str} unproved (idx ∈ {idx_iv})")
        if not upper_proved:
            if not has_len:
                missing.append(f"array length of {arr_name} is unknown")
            else:
                missing.append(f"upper bound {idx_str} < len({arr_name}) unproved (idx ∈ {idx_iv}, len ∈ {len_iv})")
        detail = "; ".join(missing)

    return BoundsCheckResult(
        func_name=func_name,
        loc=loc,
        array=arr_name,
        dim=dim,
        index_expr=idx_str,
        status=status,
        lower_proved=lower_proved,
        upper_proved=upper_proved,
        index_interval=str(idx_iv),
        length_interval=str(len_iv) if len_iv is not None else "unknown",
        detail=detail,
    )


def _collect_expr_checks(
    func_name: str,
    cfg: CFG,
    state: AbstractDomain,
    expr: Expr,
    out: List[BoundsCheckResult],
) -> None:
    """Recursively check every array subscript inside `expr`, respecting C short-circuiting."""
    if isinstance(expr, ArraySubscript):
        for dim, idx_e in enumerate(expr.indices):
            _collect_expr_checks(func_name, cfg, state, idx_e, out)
            out.append(_check_single_subscript(func_name, cfg, state, expr.array, dim, idx_e, expr.loc))
        return

    if isinstance(expr, BinaryOp):
        if expr.op == "&&":
            _collect_expr_checks(func_name, cfg, state, expr.left, out)
            rhs_state = state.copy()
            rhs_state.guard_expr(expr.left, negate=False)
            _collect_expr_checks(func_name, cfg, rhs_state, expr.right, out)
            return
        if expr.op == "||":
            _collect_expr_checks(func_name, cfg, state, expr.left, out)
            rhs_state = state.copy()
            rhs_state.guard_expr(expr.left, negate=True)
            _collect_expr_checks(func_name, cfg, rhs_state, expr.right, out)
            return
        _collect_expr_checks(func_name, cfg, state, expr.left, out)
        _collect_expr_checks(func_name, cfg, state, expr.right, out)
        return

    if isinstance(expr, UnaryOp):
        _collect_expr_checks(func_name, cfg, state, expr.operand, out)
        return

    if isinstance(expr, TernaryOp):
        _collect_expr_checks(func_name, cfg, state, expr.cond, out)
        t_st = state.copy()
        t_st.guard_expr(expr.cond, negate=False)
        _collect_expr_checks(func_name, cfg, t_st, expr.then_expr, out)
        f_st = state.copy()
        f_st.guard_expr(expr.cond, negate=True)
        _collect_expr_checks(func_name, cfg, f_st, expr.else_expr, out)
        return

    if isinstance(expr, CallExpr):
        for arg in expr.args:
            _collect_expr_checks(func_name, cfg, state, arg, out)


def analyze_function(
    fn: FunctionDef,
    globals_list=None,
    config: Optional[AnalysisConfig] = None,
) -> FunctionReport:
    t0 = time.perf_counter()
    cfg_opt = config or AnalysisConfig()
    cfg = build_cfg(fn, globals_list or [])
    fp = run_fixpoint(cfg, cfg_opt)

    bounds_checks: List[BoundsCheckResult] = []
    assert_checks: List[AssertCheckResult] = []
    seen_guards: set = set()  # avoid double-reporting array reads in paired True/False branch guards

    for nid in cfg.rpo_order():
        node = cfg.nodes[nid]
        pre_state = fp.states[nid]
        for edge in node.out_edges:
            act = edge.action
            if isinstance(act, AssignAction):
                _collect_expr_checks(fn.name, cfg, pre_state, act.expr, bounds_checks)
            elif isinstance(act, ArrayWriteAction):
                for dim, idx_e in enumerate(act.indices):
                    _collect_expr_checks(fn.name, cfg, pre_state, idx_e, bounds_checks)
                    bounds_checks.append(
                        _check_single_subscript(fn.name, cfg, pre_state, act.array, dim, idx_e, act.loc)
                    )
                _collect_expr_checks(fn.name, cfg, pre_state, act.value, bounds_checks)
            elif isinstance(act, ArrayDeclAction):
                for dim_e in act.dims:
                    if dim_e is not None:
                        _collect_expr_checks(fn.name, cfg, pre_state, dim_e, bounds_checks)
            elif isinstance(act, ExprCheckAction):
                _collect_expr_checks(fn.name, cfg, pre_state, act.expr, bounds_checks)
            elif isinstance(act, GuardAction):
                # True and False edges share the exact same condition evaluation at `src`
                key = (nid, id(act.cond))
                if key not in seen_guards:
                    seen_guards.add(key)
                    _collect_expr_checks(fn.name, cfg, pre_state, act.cond, bounds_checks)
            elif isinstance(act, AssertAction):
                _collect_expr_checks(fn.name, cfg, pre_state, act.cond, bounds_checks)
                if pre_state.is_bottom():
                    assert_checks.append(AssertCheckResult(
                        fn.name, act.loc, format_expr(act.cond), "UNREACHABLE", "unreachable assertion"
                    ))
                else:
                    verdict = pre_state.check_expr_holds(act.cond)
                    status = {"TRUE": "SAFE", "FALSE": "DEFINITE_FAIL", "UNKNOWN": "WARNING"}[verdict]
                    detail = {
                        "SAFE": f"proved {format_expr(act.cond)}",
                        "DEFINITE_FAIL": f"assertion {format_expr(act.cond)} definitely fails",
                        "WARNING": f"could not prove {format_expr(act.cond)}",
                    }[status]
                    assert_checks.append(AssertCheckResult(fn.name, act.loc, format_expr(act.cond), status, detail))

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    return FunctionReport(
        func_name=fn.name,
        domain=cfg_opt.domain,
        iterations=fp.iterations,
        narrowing_applied=fp.narrowing_applied,
        soundness_verified=fp.soundness_verified,
        elapsed_ms=elapsed_ms,
        param_length_assumptions=list(cfg.param_length_assumptions),
        bounds_checks=bounds_checks,
        assert_checks=assert_checks,
        loop_invariants=fp.loop_invariants,
        fixpoint=fp,
    )


def analyze_source(
    source: str,
    source_name: str = "<input>",
    config: Optional[AnalysisConfig] = None,
) -> AnalysisReport:
    t0 = time.perf_counter()
    cfg_opt = config or AnalysisConfig()
    prog = parse_c(source)
    fn_reports = [analyze_function(fn, prog.globals, cfg_opt) for fn in prog.functions]
    return AnalysisReport(
        source_name=source_name,
        config=cfg_opt,
        functions=fn_reports,
        total_ms=(time.perf_counter() - t0) * 1000.0,
    )
