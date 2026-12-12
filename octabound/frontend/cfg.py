"""Control-Flow Graph (CFG) builder with loop-header detection and expression lowering."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Set, Tuple

from .ast_nodes import (
    ArraySubscript, AssertStmt, AssignExpr, AssumeStmt, BinaryOp, Block,
    BreakStmt, CallExpr, CommaExpr, ContinueStmt, DeclGroup, DoWhileStmt,
    Expr, ExprStmt, ForStmt, FunctionDef, IfStmt, IntLit, NondetExpr,
    Program, ReturnStmt, SourceLoc, Stmt, TernaryOp, UnaryOp, UpdateExpr,
    Var, VarDecl, WhileStmt,
)


# ---------------------------------------------------------------------------
# CFG Actions
# ---------------------------------------------------------------------------

class Action:
    loc: Optional[SourceLoc] = None


@dataclass(frozen=True)
class NoopAction(Action):
    loc: Optional[SourceLoc] = None


@dataclass(frozen=True)
class AssignAction(Action):
    var: str
    expr: Expr
    loc: SourceLoc


@dataclass(frozen=True)
class ArrayWriteAction(Action):
    array: str
    indices: Tuple[Expr, ...]
    value: Expr
    loc: SourceLoc


@dataclass(frozen=True)
class ArrayDeclAction(Action):
    name: str
    dims: Tuple[Optional[Expr], ...]
    loc: SourceLoc


@dataclass(frozen=True)
class GuardAction(Action):
    cond: Expr
    negate: bool
    loc: SourceLoc


@dataclass(frozen=True)
class AssertAction(Action):
    cond: Expr
    loc: SourceLoc


@dataclass(frozen=True)
class ExprCheckAction(Action):
    expr: Expr
    loc: SourceLoc


# ---------------------------------------------------------------------------
# CFG Graph Structures
# ---------------------------------------------------------------------------

@dataclass
class CFGEdge:
    src: int
    dst: int
    action: Action
    is_back_edge: bool = False


@dataclass
class CFGNode:
    id: int
    kind: str  # 'ENTRY', 'EXIT', 'NORMAL', 'LOOP_HEADER'
    label: str = ""
    loc: Optional[SourceLoc] = None
    out_edges: List[CFGEdge] = field(default_factory=list)
    in_edges: List[CFGEdge] = field(default_factory=list)

    @property
    def is_loop_header(self) -> bool:
        return self.kind == "LOOP_HEADER"


@dataclass
class CFG:
    func_name: str
    entry: int
    exit: int
    nodes: Dict[int, CFGNode]
    scalar_vars: List[str]
    array_info: Dict[str, int]           # array_name -> num_dims (1 or 2)
    length_vars: Dict[Tuple[str, int], str]  # (array_name, dim_idx) -> virtual length var name
    param_length_assumptions: List[Tuple[str, str]]  # (array_name, length_param_name)
    unsigned_vars: Set[str]
    constants: Set[int]
    requires: List[Expr]

    def rpo_order(self) -> List[int]:
        """Compute reverse postorder (RPO) from entry for fast chaotic iteration."""
        visited: Set[int] = set()
        post: List[int] = []

        def dfs(u: int) -> None:
            visited.add(u)
            for edge in self.nodes[u].out_edges:
                if edge.dst not in visited:
                    dfs(edge.dst)
            post.append(u)

        dfs(self.entry)
        post.reverse()
        return post

    def dump(self) -> str:
        lines = [f"CFG({self.func_name}): entry=N{self.entry}, exit=N{self.exit}"]
        lines.append(f"  vars={self.scalar_vars}, arrays={self.array_info}, lengths={self.length_vars}")
        for nid in sorted(self.nodes):
            node = self.nodes[nid]
            tag = f" [{node.kind}]" if node.kind != "NORMAL" else ""
            loc_s = f" @{node.loc}" if node.loc else ""
            lines.append(f"  N{nid}{tag}{loc_s}: {node.label}")
            for e in node.out_edges:
                back = " <BACK>" if e.is_back_edge else ""
                lines.append(f"    -> N{e.dst}{back}: {e.action}")
        return "\n".join(lines)


def len_var_name(array_name: str, dim: int = 0) -> str:
    return f"__len_{array_name}" if dim == 0 else f"__len_{array_name}_{dim}"


_COMMON_LEN_NAMES = frozenset({"n", "N", "len", "length", "size", "sz", "count", "cnt", "num", "m", "M", "k", "rows", "cols"})


class CFGBuilder:
    def __init__(self, fn: FunctionDef, globals_list: List[VarDecl]):
        self.fn = fn
        self.globals = globals_list
        self.nodes: Dict[int, CFGNode] = {}
        self.next_id = 0
        self.scalar_vars: List[str] = []
        self._scalar_set: Set[str] = set()
        self.array_info: Dict[str, int] = {}
        self.length_vars: Dict[Tuple[str, int], str] = {}
        self.param_length_assumptions: List[Tuple[str, str]] = []
        self.unsigned_vars: Set[str] = set()
        self.constants: Set[int] = {0, 1, -1}
        self._loop_stack: List[Tuple[int, int]] = []  # (continue_target, break_target)
        self._tmp_counter = 0

    def _new_node(self, kind: str = "NORMAL", label: str = "", loc: Optional[SourceLoc] = None) -> int:
        nid = self.next_id
        self.next_id += 1
        self.nodes[nid] = CFGNode(id=nid, kind=kind, label=label, loc=loc)
        return nid

    def _add_edge(self, src: int, dst: int, action: Action, is_back_edge: bool = False) -> None:
        edge = CFGEdge(src=src, dst=dst, action=action, is_back_edge=is_back_edge)
        self.nodes[src].out_edges.append(edge)
        self.nodes[dst].in_edges.append(edge)

    def _reg_scalar(self, name: str, is_unsigned: bool = False) -> None:
        if name not in self._scalar_set:
            self._scalar_set.add(name)
            self.scalar_vars.append(name)
        if is_unsigned:
            self.unsigned_vars.add(name)

    def _reg_array(self, name: str, ndims: int) -> None:
        ndims = max(1, ndims)
        self.array_info[name] = ndims
        for d in range(ndims):
            lv = len_var_name(name, d)
            self.length_vars[(name, d)] = lv
            self._reg_scalar(lv, is_unsigned=True)

    def _collect_constants(self, expr: Optional[Expr]) -> None:
        if expr is None:
            return
        if isinstance(expr, IntLit):
            self.constants.add(expr.value)
            if -10000 <= expr.value <= 10000:
                self.constants.add(expr.value - 1)
                self.constants.add(expr.value + 1)
        elif isinstance(expr, UnaryOp):
            self._collect_constants(expr.operand)
            if expr.op == "-" and isinstance(expr.operand, IntLit):
                self.constants.add(-expr.operand.value)
        elif isinstance(expr, BinaryOp):
            self._collect_constants(expr.left)
            self._collect_constants(expr.right)
        elif isinstance(expr, ArraySubscript):
            for idx in expr.indices:
                self._collect_constants(idx)
        elif isinstance(expr, AssignExpr):
            self._collect_constants(expr.target)
            self._collect_constants(expr.value)
        elif isinstance(expr, TernaryOp):
            self._collect_constants(expr.cond)
            self._collect_constants(expr.then_expr)
            self._collect_constants(expr.else_expr)
        elif isinstance(expr, CallExpr):
            for a in expr.args:
                self._collect_constants(a)
        elif isinstance(expr, CommaExpr):
            for e in expr.exprs:
                self._collect_constants(e)
        elif isinstance(expr, UpdateExpr):
            self._collect_constants(expr.target)

    def build(self) -> CFG:
        entry = self._new_node("ENTRY", f"entry:{self.fn.name}", self.fn.loc)
        self.exit_node = self._new_node("EXIT", f"exit:{self.fn.name}", self.fn.loc)

        cur = entry

        # Register global declarations
        for g in self.globals:
            cur = self._lower_var_decl(cur, g)

        # Register parameters and bind array lengths
        scalar_params: List[str] = []
        array_params: List[Tuple[int, str, Tuple[Optional[Expr], ...]]] = []
        for idx, p in enumerate(self.fn.params):
            if p.is_array:
                ndims = max(1, len(p.array_dims))
                self._reg_array(p.name, ndims)
                array_params.append((idx, p.name, p.array_dims))
                for d, dim_expr in enumerate(p.array_dims):
                    if dim_expr is not None:
                        self._collect_constants(dim_expr)
                        nxt = self._new_node("NORMAL", f"param_len:{p.name}[{d}]", p.loc)
                        self._add_edge(cur, nxt, AssignAction(len_var_name(p.name, d), dim_expr, p.loc))
                        cur = nxt
            else:
                self._reg_scalar(p.name, is_unsigned=p.is_unsigned)
                scalar_params.append(p.name)

        # Explicit `//@ length(a) == n` annotations take highest priority
        explicit_bound: Set[str] = set()
        for arr_name, len_name in self.fn.length_bindings:
            if arr_name in self.array_info and len_name in self._scalar_set:
                lv = len_var_name(arr_name, 0)
                nxt = self._new_node("NORMAL", f"bind_len:{arr_name}=={len_name}", self.fn.loc)
                self._add_edge(cur, nxt, AssignAction(lv, Var(len_name, self.fn.loc), self.fn.loc))
                cur = nxt
                nxt2 = self._new_node("NORMAL", f"nonneg:{len_name}", self.fn.loc)
                self._add_edge(cur, nxt2, GuardAction(BinaryOp(">=", Var(len_name, self.fn.loc), IntLit(0, self.fn.loc), self.fn.loc), False, self.fn.loc))
                cur = nxt2
                self.param_length_assumptions.append((arr_name, len_name))
                explicit_bound.add(arr_name)

        # Standard C convention fallback for unsized pointer/array params:
        # 1) `a_len` / `a_size` / `len_a`
        # 2) Immediately following scalar length param (`int *a, int n`)
        # 3) Single shared length param (`n` / `len` / `size`) when all array params share it (e.g. `copy(int *a, int *b, int n)`)
        for idx, arr_name, dims in array_params:
            if arr_name in explicit_bound:
                continue
            if dims and dims[0] is not None:
                continue
            bound_param: Optional[str] = None
            for cand in (f"{arr_name}_len", f"{arr_name}_size", f"len_{arr_name}", f"n_{arr_name}"):
                if cand in scalar_params:
                    bound_param = cand
                    break
            if bound_param is None and idx + 1 < len(self.fn.params):
                next_p = self.fn.params[idx + 1]
                if not next_p.is_array and next_p.name in _COMMON_LEN_NAMES:
                    bound_param = next_p.name
            if bound_param is None:
                len_cands = [s for s in scalar_params if s in _COMMON_LEN_NAMES]
                if len(len_cands) == 1:
                    bound_param = len_cands[0]
            if bound_param is not None:
                lv = len_var_name(arr_name, 0)
                nxt = self._new_node("NORMAL", f"infer_len:{arr_name}=={bound_param}", self.fn.loc)
                self._add_edge(cur, nxt, AssignAction(lv, Var(bound_param, self.fn.loc), self.fn.loc))
                cur = nxt
                nxt2 = self._new_node("NORMAL", f"nonneg:{bound_param}", self.fn.loc)
                self._add_edge(cur, nxt2, GuardAction(BinaryOp(">=", Var(bound_param, self.fn.loc), IntLit(0, self.fn.loc), self.fn.loc), False, self.fn.loc))
                cur = nxt2
                self.param_length_assumptions.append((arr_name, bound_param))

        # Apply `//@ requires` preconditions
        for req in self.fn.requires:
            self._collect_constants(req)
            nxt = self._new_node("NORMAL", "requires", req.loc)
            self._add_edge(cur, nxt, GuardAction(req, False, req.loc))
            cur = nxt

        # Lower function body
        end = self._lower_stmt(cur, self.fn.body)
        if end is not None:
            self._add_edge(end, self.exit_node, NoopAction())

        return CFG(
            func_name=self.fn.name,
            entry=entry,
            exit=self.exit_node,
            nodes=self.nodes,
            scalar_vars=self.scalar_vars,
            array_info=self.array_info,
            length_vars=self.length_vars,
            param_length_assumptions=self.param_length_assumptions,
            unsigned_vars=self.unsigned_vars,
            constants=self.constants,
            requires=list(self.fn.requires),
        )

    def _lower_var_decl(self, cur: int, decl: VarDecl) -> int:
        if decl.is_array:
            ndims = max(1, len(decl.array_dims))
            self._reg_array(decl.name, ndims)
            for dim_e in decl.array_dims:
                self._collect_constants(dim_e)
            nxt = self._new_node("NORMAL", f"decl_arr:{decl.name}", decl.loc)
            self._add_edge(cur, nxt, ArrayDeclAction(decl.name, decl.array_dims, decl.loc))
            return nxt
        self._reg_scalar(decl.name, is_unsigned=decl.is_unsigned)
        if decl.init is not None:
            self._collect_constants(decl.init)
            return self._lower_assign_to_var(cur, decl.name, decl.init, decl.loc)
        return cur

    def _lower_stmt(self, cur: int, stmt: Stmt) -> Optional[int]:
        if isinstance(stmt, Block):
            for s in stmt.stmts:
                if cur is None:
                    return None
                cur = self._lower_stmt(cur, s)
            return cur

        if isinstance(stmt, DeclGroup):
            for d in stmt.decls:
                cur = self._lower_var_decl(cur, d)
            return cur

        if isinstance(stmt, VarDecl):
            return self._lower_var_decl(cur, stmt)

        if isinstance(stmt, ExprStmt):
            if stmt.expr is None:
                return cur
            self._collect_constants(stmt.expr)
            return self._lower_expr_stmt(cur, stmt.expr)

        if isinstance(stmt, AssumeStmt):
            self._collect_constants(stmt.cond)
            nxt = self._new_node("NORMAL", "assume", stmt.loc)
            self._add_edge(cur, nxt, GuardAction(stmt.cond, False, stmt.loc))
            return nxt

        if isinstance(stmt, AssertStmt):
            self._collect_constants(stmt.cond)
            chk = self._new_node("NORMAL", "assert", stmt.loc)
            self._add_edge(cur, chk, AssertAction(stmt.cond, stmt.loc))
            # After checking assert, assume it holds on continuing path (standard verification semantics)
            nxt = self._new_node("NORMAL", "post_assert", stmt.loc)
            self._add_edge(chk, nxt, GuardAction(stmt.cond, False, stmt.loc))
            return nxt

        if isinstance(stmt, ReturnStmt):
            if stmt.value is not None:
                self._collect_constants(stmt.value)
                cur = self._lower_expr_for_checks(cur, stmt.value)
            self._add_edge(cur, self.exit_node, NoopAction(stmt.loc))
            return None

        if isinstance(stmt, BreakStmt):
            if self._loop_stack:
                _, brk = self._loop_stack[-1]
                self._add_edge(cur, brk, NoopAction(stmt.loc))
            return None

        if isinstance(stmt, ContinueStmt):
            if self._loop_stack:
                cont, _ = self._loop_stack[-1]
                self._add_edge(cur, cont, NoopAction(stmt.loc), is_back_edge=True)
            return None

        if isinstance(stmt, IfStmt):
            self._collect_constants(stmt.cond)
            then_start = self._new_node("NORMAL", "if_then", stmt.loc)
            else_start = self._new_node("NORMAL", "if_else", stmt.loc)
            join = self._new_node("NORMAL", "if_join", stmt.loc)
            self._add_edge(cur, then_start, GuardAction(stmt.cond, False, stmt.loc))
            self._add_edge(cur, else_start, GuardAction(stmt.cond, True, stmt.loc))

            then_end = self._lower_stmt(then_start, stmt.then_branch)
            if then_end is not None:
                self._add_edge(then_end, join, NoopAction())

            if stmt.else_branch is not None:
                else_end = self._lower_stmt(else_start, stmt.else_branch)
                if else_end is not None:
                    self._add_edge(else_end, join, NoopAction())
            else:
                self._add_edge(else_start, join, NoopAction())
            return join

        if isinstance(stmt, WhileStmt):
            self._collect_constants(stmt.cond)
            header = self._new_node("LOOP_HEADER", "while_hdr", stmt.loc)
            body_start = self._new_node("NORMAL", "while_body", stmt.loc)
            after = self._new_node("NORMAL", "while_exit", stmt.loc)

            self._add_edge(cur, header, NoopAction())
            self._add_edge(header, body_start, GuardAction(stmt.cond, False, stmt.loc))
            self._add_edge(header, after, GuardAction(stmt.cond, True, stmt.loc))

            self._loop_stack.append((header, after))
            body_end = self._lower_stmt(body_start, stmt.body)
            self._loop_stack.pop()
            if body_end is not None:
                self._add_edge(body_end, header, NoopAction(), is_back_edge=True)
            return after

        if isinstance(stmt, DoWhileStmt):
            self._collect_constants(stmt.cond)
            header = self._new_node("LOOP_HEADER", "do_hdr", stmt.loc)
            cond_node = self._new_node("NORMAL", "do_cond", stmt.loc)
            after = self._new_node("NORMAL", "do_exit", stmt.loc)

            self._add_edge(cur, header, NoopAction())
            self._loop_stack.append((cond_node, after))
            body_end = self._lower_stmt(header, stmt.body)
            self._loop_stack.pop()
            if body_end is not None:
                self._add_edge(body_end, cond_node, NoopAction())
            self._add_edge(cond_node, header, GuardAction(stmt.cond, False, stmt.loc), is_back_edge=True)
            self._add_edge(cond_node, after, GuardAction(stmt.cond, True, stmt.loc))
            return after

        if isinstance(stmt, ForStmt):
            if stmt.init is not None:
                cur = self._lower_stmt(cur, stmt.init)
                if cur is None:
                    return None
            header = self._new_node("LOOP_HEADER", "for_hdr", stmt.loc)
            body_start = self._new_node("NORMAL", "for_body", stmt.loc)
            step_node = self._new_node("NORMAL", "for_step", stmt.loc)
            after = self._new_node("NORMAL", "for_exit", stmt.loc)

            self._add_edge(cur, header, NoopAction())
            if stmt.cond is not None:
                self._collect_constants(stmt.cond)
                self._add_edge(header, body_start, GuardAction(stmt.cond, False, stmt.loc))
                self._add_edge(header, after, GuardAction(stmt.cond, True, stmt.loc))
            else:
                self._add_edge(header, body_start, NoopAction())

            self._loop_stack.append((step_node, after))
            body_end = self._lower_stmt(body_start, stmt.body)
            self._loop_stack.pop()
            if body_end is not None:
                self._add_edge(body_end, step_node, NoopAction())

            if stmt.step is not None:
                self._collect_constants(stmt.step)
                step_end = self._lower_expr_stmt(step_node, stmt.step)
            else:
                step_end = step_node
            if step_end is not None:
                self._add_edge(step_end, header, NoopAction(), is_back_edge=True)
            return after

        return cur

    def _lower_expr_stmt(self, cur: int, expr: Expr) -> int:
        if isinstance(expr, CommaExpr):
            for sub in expr.exprs:
                cur = self._lower_expr_stmt(cur, sub)
            return cur

        if isinstance(expr, UpdateExpr):
            return self._lower_update_stmt(cur, expr)

        if isinstance(expr, AssignExpr):
            return self._lower_assign_expr(cur, expr)

        return self._lower_expr_for_checks(cur, expr)

    def _lower_update_stmt(self, cur: int, expr: UpdateExpr) -> int:
        delta = IntLit(1, expr.loc)
        op = "+" if expr.op == "++" else "-"
        if isinstance(expr.target, Var):
            self._reg_scalar(expr.target.name)
            nxt = self._new_node("NORMAL", f"{expr.target.name}{expr.op}", expr.loc)
            self._add_edge(cur, nxt, AssignAction(expr.target.name, BinaryOp(op, expr.target, delta, expr.loc), expr.loc))
            return nxt
        if isinstance(expr.target, ArraySubscript):
            nxt = self._new_node("NORMAL", f"arr_upd:{expr.target.array}", expr.loc)
            self._add_edge(
                cur, nxt,
                ArrayWriteAction(expr.target.array, expr.target.indices, BinaryOp(op, expr.target, delta, expr.loc), expr.loc),
            )
            return nxt
        return cur

    def _lower_assign_expr(self, cur: int, expr: AssignExpr) -> int:
        val = expr.value
        if expr.op != "=":
            bin_op = expr.op[:-1]
            val = BinaryOp(bin_op, expr.target, val, expr.loc)

        # Desugar embedded pre/post updates inside RHS (e.g., x = a[i++])
        pre_updates: List[UpdateExpr] = []
        post_updates: List[UpdateExpr] = []
        clean_val = self._extract_updates(val, pre_updates, post_updates)

        for u in pre_updates:
            cur = self._lower_update_stmt(cur, u)

        if isinstance(expr.target, Var):
            self._reg_scalar(expr.target.name)
            cur = self._lower_assign_to_var(cur, expr.target.name, clean_val, expr.loc)
        elif isinstance(expr.target, ArraySubscript):
            t_pre: List[UpdateExpr] = []
            t_post: List[UpdateExpr] = []
            clean_indices = tuple(self._extract_updates(idx, t_pre, t_post) for idx in expr.target.indices)
            for u in t_pre:
                cur = self._lower_update_stmt(cur, u)
            nxt = self._new_node("NORMAL", f"arr_wr:{expr.target.array}", expr.loc)
            self._add_edge(cur, nxt, ArrayWriteAction(expr.target.array, clean_indices, clean_val, expr.loc))
            cur = nxt
            for u in t_post:
                cur = self._lower_update_stmt(cur, u)
        else:
            cur = self._lower_expr_for_checks(cur, clean_val)

        for u in post_updates:
            cur = self._lower_update_stmt(cur, u)
        return cur

    def _lower_assign_to_var(self, cur: int, var: str, val: Expr, loc: SourceLoc) -> int:
        # Lower top-level ternary `x = c ? e1 : e2` into precise CFG branches!
        if isinstance(val, TernaryOp):
            t_node = self._new_node("NORMAL", f"tern_t:{var}", loc)
            f_node = self._new_node("NORMAL", f"tern_f:{var}", loc)
            join = self._new_node("NORMAL", f"tern_j:{var}", loc)
            self._add_edge(cur, t_node, GuardAction(val.cond, False, loc))
            self._add_edge(cur, f_node, GuardAction(val.cond, True, loc))
            t_end = self._lower_assign_to_var(t_node, var, val.then_expr, loc)
            f_end = self._lower_assign_to_var(f_node, var, val.else_expr, loc)
            self._add_edge(t_end, join, NoopAction())
            self._add_edge(f_end, join, NoopAction())
            return join

        nxt = self._new_node("NORMAL", f"assign:{var}", loc)
        self._add_edge(cur, nxt, AssignAction(var, val, loc))
        return nxt

    def _lower_expr_for_checks(self, cur: int, expr: Expr) -> int:
        pre: List[UpdateExpr] = []
        post: List[UpdateExpr] = []
        clean = self._extract_updates(expr, pre, post)
        for u in pre:
            cur = self._lower_update_stmt(cur, u)
        nxt = self._new_node("NORMAL", "expr_check", expr.loc)
        self._add_edge(cur, nxt, ExprCheckAction(clean, expr.loc))
        cur = nxt
        for u in post:
            cur = self._lower_update_stmt(cur, u)
        return cur

    def _extract_updates(self, expr: Expr, pre: List[UpdateExpr], post: List[UpdateExpr]) -> Expr:
        if isinstance(expr, UpdateExpr):
            if expr.prefix:
                pre.append(expr)
            else:
                post.append(expr)
            return expr.target
        if isinstance(expr, UnaryOp):
            return UnaryOp(expr.op, self._extract_updates(expr.operand, pre, post), expr.loc)
        if isinstance(expr, BinaryOp):
            return BinaryOp(
                expr.op,
                self._extract_updates(expr.left, pre, post),
                self._extract_updates(expr.right, pre, post),
                expr.loc,
            )
        if isinstance(expr, ArraySubscript):
            return ArraySubscript(
                expr.array,
                tuple(self._extract_updates(i, pre, post) for i in expr.indices),
                expr.loc,
            )
        if isinstance(expr, TernaryOp):
            return TernaryOp(
                self._extract_updates(expr.cond, pre, post),
                self._extract_updates(expr.then_expr, pre, post),
                self._extract_updates(expr.else_expr, pre, post),
                expr.loc,
            )
        if isinstance(expr, CallExpr):
            return CallExpr(
                expr.callee,
                tuple(self._extract_updates(a, pre, post) for a in expr.args),
                expr.loc,
            )
        return expr


def build_cfg(fn: FunctionDef, globals_list: Optional[List[VarDecl]] = None) -> CFG:
    """Build a CFG for a parsed C function."""
    return CFGBuilder(fn, globals_list or []).build()
