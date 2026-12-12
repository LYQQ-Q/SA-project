"""AST node definitions for the supported C subset."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple


@dataclass(frozen=True)
class SourceLoc:
    line: int
    col: int

    def __str__(self) -> str:
        return f"L{self.line}:{self.col}"


class Expr:
    loc: SourceLoc


@dataclass(frozen=True)
class IntLit(Expr):
    value: int
    loc: SourceLoc


@dataclass(frozen=True)
class Var(Expr):
    name: str
    loc: SourceLoc


@dataclass(frozen=True)
class ArraySubscript(Expr):
    array: str
    indices: Tuple[Expr, ...]
    loc: SourceLoc


@dataclass(frozen=True)
class UnaryOp(Expr):
    op: str
    operand: Expr
    loc: SourceLoc


@dataclass(frozen=True)
class BinaryOp(Expr):
    op: str
    left: Expr
    right: Expr
    loc: SourceLoc


@dataclass(frozen=True)
class TernaryOp(Expr):
    cond: Expr
    then_expr: Expr
    else_expr: Expr
    loc: SourceLoc


@dataclass(frozen=True)
class CallExpr(Expr):
    callee: str
    args: Tuple[Expr, ...]
    loc: SourceLoc


@dataclass(frozen=True)
class AssignExpr(Expr):
    target: Expr
    op: str
    value: Expr
    loc: SourceLoc


@dataclass(frozen=True)
class UpdateExpr(Expr):
    target: Expr
    op: str
    prefix: bool
    loc: SourceLoc


@dataclass(frozen=True)
class CommaExpr(Expr):
    exprs: Tuple[Expr, ...]
    loc: SourceLoc


@dataclass(frozen=True)
class NondetExpr(Expr):
    non_negative: bool
    loc: SourceLoc


class Stmt:
    loc: SourceLoc


@dataclass(frozen=True)
class VarDecl(Stmt):
    name: str
    is_array: bool
    array_dims: Tuple[Optional[Expr], ...]
    init: Optional[Expr]
    is_unsigned: bool
    loc: SourceLoc


@dataclass(frozen=True)
class DeclGroup(Stmt):
    decls: Tuple[VarDecl, ...]
    loc: SourceLoc


@dataclass(frozen=True)
class ExprStmt(Stmt):
    expr: Optional[Expr]
    loc: SourceLoc


@dataclass(frozen=True)
class Block(Stmt):
    stmts: Tuple[Stmt, ...]
    loc: SourceLoc


@dataclass(frozen=True)
class IfStmt(Stmt):
    cond: Expr
    then_branch: Stmt
    else_branch: Optional[Stmt]
    loc: SourceLoc


@dataclass(frozen=True)
class WhileStmt(Stmt):
    cond: Expr
    body: Stmt
    loc: SourceLoc


@dataclass(frozen=True)
class DoWhileStmt(Stmt):
    body: Stmt
    cond: Expr
    loc: SourceLoc


@dataclass(frozen=True)
class ForStmt(Stmt):
    init: Optional[Stmt]
    cond: Optional[Expr]
    step: Optional[Expr]
    body: Stmt
    loc: SourceLoc


@dataclass(frozen=True)
class BreakStmt(Stmt):
    loc: SourceLoc


@dataclass(frozen=True)
class ContinueStmt(Stmt):
    loc: SourceLoc


@dataclass(frozen=True)
class ReturnStmt(Stmt):
    value: Optional[Expr]
    loc: SourceLoc


@dataclass(frozen=True)
class AssumeStmt(Stmt):
    cond: Expr
    loc: SourceLoc


@dataclass(frozen=True)
class AssertStmt(Stmt):
    cond: Expr
    loc: SourceLoc


@dataclass(frozen=True)
class Param:
    name: str
    is_array: bool
    is_pointer: bool
    array_dims: Tuple[Optional[Expr], ...]
    is_unsigned: bool
    loc: SourceLoc


@dataclass
class FunctionDef:
    name: str
    params: List[Param]
    body: Block
    loc: SourceLoc
    requires: List[Expr] = field(default_factory=list)
    length_bindings: List[Tuple[str, str]] = field(default_factory=list)


@dataclass
class Program:
    globals: List[VarDecl]
    functions: List[FunctionDef]
    defines: Dict[str, int] = field(default_factory=dict)
