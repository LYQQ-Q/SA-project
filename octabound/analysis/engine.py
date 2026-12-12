"""Chaotic iteration fixpoint engine with delayed widening, thresholds, and verified narrowing."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple

from ..domains import AbstractDomain, IntervalDomain, OctagonDomain, ZoneDomain
from ..frontend.ast_nodes import BinaryOp, Expr, IntLit, UnaryOp
from ..frontend.cfg import (
    Action, ArrayDeclAction, ArrayWriteAction, AssertAction, AssignAction,
    CFG, CFGEdge, ExprCheckAction, GuardAction, NoopAction, len_var_name,
)


@dataclass(frozen=True)
class AnalysisConfig:
    domain: str = "octagon"        # 'interval' | 'zone' | 'octagon'
    widening_delay: int = 2        # exact joins at loop header before widening kicks in
    use_thresholds: bool = True    # widening with program constants as thresholds
    narrowing_steps: int = 2       # descending narrowing iterations after fixpoint
    max_iterations: int = 200      # safety bound on outer RPO passes


@dataclass
class FixpointResult:
    cfg: CFG
    config: AnalysisConfig
    states: Dict[int, AbstractDomain]
    iterations: int
    narrowing_applied: int
    soundness_verified: bool
    loop_invariants: Dict[int, List[str]] = field(default_factory=dict)


def _make_bottom(domain: str, var_names: Sequence[str]) -> AbstractDomain:
    key = domain.lower()
    if key == "interval":
        return IntervalDomain.bottom(var_names)
    if key == "zone":
        return ZoneDomain.bottom(var_names)
    if key == "octagon":
        return OctagonDomain.bottom(var_names)
    raise ValueError(f"Unknown domain: {domain!r}")


def _make_top(domain: str, var_names: Sequence[str]) -> AbstractDomain:
    key = domain.lower()
    if key == "interval":
        return IntervalDomain.top(var_names)
    if key == "zone":
        return ZoneDomain.top(var_names)
    if key == "octagon":
        return OctagonDomain.top(var_names)
    raise ValueError(f"Unknown domain: {domain!r}")


def transfer_action(state: AbstractDomain, action: Action) -> AbstractDomain:
    """Apply abstract semantics of a single CFG edge action to a copy of `state`."""
    if state.is_bottom():
        return state.copy()
    out = state.copy()
    if isinstance(action, (NoopAction, ExprCheckAction, AssertAction)):
        return out
    if isinstance(action, GuardAction):
        out.guard_expr(action.cond, negate=action.negate)
        return out
    if isinstance(action, AssignAction):
        out.assign(action.var, action.expr)
        return out
    if isinstance(action, ArrayWriteAction):
        # Array element contents are abstracted as top; scalar vars are unchanged.
        return out
    if isinstance(action, ArrayDeclAction):
        for d, dim_expr in enumerate(action.dims):
            lv = len_var_name(action.name, d)
            if dim_expr is not None:
                out.assign(lv, dim_expr)
            # Every valid array dimension is non-negative
            out.guard_expr(
                BinaryOp(">=", _var_expr(lv, action.loc), IntLit(0, action.loc), action.loc),
                negate=False,
            )
        return out
    return out


def _var_expr(name: str, loc):
    from ..frontend.ast_nodes import Var
    return Var(name, loc)


def _compute_incoming_split(
    cfg: CFG, node_id: int, states: Dict[int, AbstractDomain], domain: str
) -> Tuple[AbstractDomain, AbstractDomain]:
    """Split incoming contributions into (non_back_edges, back_edges) for precise nested-loop widening."""
    node = cfg.nodes[node_id]
    entry_acc = _make_bottom(domain, cfg.scalar_vars)
    back_acc = _make_bottom(domain, cfg.scalar_vars)
    for edge in node.in_edges:
        src_state = states[edge.src]
        if src_state.is_bottom():
            continue
        post = transfer_action(src_state, edge.action)
        if edge.is_back_edge:
            back_acc = back_acc.join(post)
        else:
            entry_acc = entry_acc.join(post)
    return entry_acc, back_acc


def _compute_incoming(cfg: CFG, node_id: int, states: Dict[int, AbstractDomain], domain: str) -> AbstractDomain:
    entry_acc, back_acc = _compute_incoming_split(cfg, node_id, states, domain)
    return entry_acc.join(back_acc)


def _is_valid_postfixpoint(cfg: CFG, states: Dict[int, AbstractDomain]) -> bool:
    """Verify F(states) <= states on every CFG edge (guarantees soundness of narrowing!)."""
    for node in cfg.nodes.values():
        src_s = states[node.id]
        if src_s.is_bottom():
            continue
        for edge in node.out_edges:
            post = transfer_action(src_s, edge.action)
            if not post.leq(states[edge.dst]):
                return False
    return True


def run_fixpoint(cfg: CFG, config: Optional[AnalysisConfig] = None) -> FixpointResult:
    """Compute a sound post-fixpoint on `cfg` using RPO iteration + widening + verified narrowing."""
    cfg_opt = config or AnalysisConfig()
    domain = cfg_opt.domain.lower()
    rpo = cfg.rpo_order()
    thresholds: Tuple[int, ...] = tuple(sorted(cfg.constants)) if cfg_opt.use_thresholds else ()

    # Initialize ENTRY to top refined by unsigned >= 0, all other nodes to bottom
    entry_state = _make_top(domain, cfg.scalar_vars)
    loc0 = cfg.nodes[cfg.entry].loc
    for uv in sorted(cfg.unsigned_vars):
        entry_state.guard_expr(BinaryOp(">=", _var_expr(uv, loc0), IntLit(0, loc0), loc0), negate=False)

    states: Dict[int, AbstractDomain] = {
        nid: (entry_state.copy() if nid == cfg.entry else _make_bottom(domain, cfg.scalar_vars))
        for nid in cfg.nodes
    }

    # Unclosed widening states at loop headers (Miné 2006 Section 4.4 prevents widening oscillation)
    widen_raw: Dict[int, AbstractDomain] = {}
    header_visits: Dict[int, int] = {nid: 0 for nid, nd in cfg.nodes.items() if nd.is_loop_header}

    # ------------------------------------------------------------------
    # Phase 1: Ascending iteration with delayed widening (+ thresholds)
    # ------------------------------------------------------------------
    iterations = 0
    for it in range(1, cfg_opt.max_iterations + 1):
        iterations = it
        changed = False
        for nid in rpo:
            if nid == cfg.entry:
                continue
            node = cfg.nodes[nid]
            cur = states[nid]
            if node.is_loop_header:
                entry_in, back_in = _compute_incoming_split(cfg, nid, states, domain)
                incoming = entry_in.join(back_in)
                if incoming.leq(cur):
                    continue
                if cur.is_bottom():
                    nxt = incoming.close()
                    widen_raw[nid] = nxt.copy()
                    states[nid] = nxt
                elif back_in.is_bottom():
                    # Only entry edges arrived so far: join exactly without widening!
                    nxt = cur.join(entry_in)
                    widen_raw[nid] = nxt.copy()
                    states[nid] = nxt
                else:
                    header_visits[nid] += 1
                    if header_visits[nid] <= cfg_opt.widening_delay:
                        nxt = cur.join(incoming)
                        widen_raw[nid] = nxt.copy()
                        states[nid] = nxt
                    else:
                        # Absorb outer-loop entry updates via exact join; widen ONLY along back-edges!
                        prev_raw = widen_raw.get(nid, cur)
                        base_raw = prev_raw.join(entry_in) if not entry_in.is_bottom() else prev_raw
                        if back_in.leq(base_raw.close()):
                            new_raw = base_raw
                        else:
                            new_raw = base_raw.widen(back_in, thresholds)
                        widen_raw[nid] = new_raw
                        states[nid] = new_raw.close()
                changed = True
            else:
                incoming = _compute_incoming(cfg, nid, states, domain)
                if incoming.leq(cur):
                    continue
                nxt = cur.join(incoming)
                if not nxt.leq(cur):
                    states[nid] = nxt
                    changed = True

        if not changed:
            break

    # ------------------------------------------------------------------
    # Phase 2: Descending narrowing iterations with post-fixpoint guard
    # ------------------------------------------------------------------
    narrowing_applied = 0
    if cfg_opt.narrowing_steps > 0 and _is_valid_postfixpoint(cfg, states):
        for _ in range(cfg_opt.narrowing_steps):
            candidate = {nid: st.copy() for nid, st in states.items()}
            any_tighter = False
            for nid in rpo:
                if nid == cfg.entry:
                    continue
                incoming = _compute_incoming(cfg, nid, candidate, domain)
                if cfg.nodes[nid].is_loop_header:
                    narrowed = candidate[nid].narrow(incoming)
                else:
                    narrowed = incoming
                if not candidate[nid].leq(narrowed):
                    any_tighter = True
                candidate[nid] = narrowed
            if any_tighter and _is_valid_postfixpoint(cfg, candidate):
                states = candidate
                narrowing_applied += 1
            else:
                break

    sound_ok = _is_valid_postfixpoint(cfg, states)
    loop_invs: Dict[int, List[str]] = {}
    for nid, nd in cfg.nodes.items():
        if nd.is_loop_header:
            loop_invs[nid] = states[nid].format_invariants()

    return FixpointResult(
        cfg=cfg,
        config=cfg_opt,
        states=states,
        iterations=iterations,
        narrowing_applied=narrowing_applied,
        soundness_verified=sound_ok,
        loop_invariants=loop_invs,
    )
