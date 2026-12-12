"""Expression parser mixin for the C subset."""

from __future__ import annotations

from typing import List, Optional

from .ast_nodes import (
    ArraySubscript, AssignExpr, BinaryOp, CallExpr, CommaExpr, Expr,
    IntLit, NondetExpr, SourceLoc, TernaryOp, UnaryOp, UpdateExpr, Var,
)
from .lexer import Token

NONDET_SIGNED = frozenset({
    "__VERIFIER_nondet_int", "__VERIFIER_nondet_short", "__VERIFIER_nondet_char",
    "__VERIFIER_nondet_long", "nondet_int", "nondet", "rand",
})
NONDET_UNSIGNED = frozenset({
    "__VERIFIER_nondet_uint", "__VERIFIER_nondet_ushort", "__VERIFIER_nondet_uchar",
    "__VERIFIER_nondet_ulong", "__VERIFIER_nondet_size_t", "nondet_uint",
})


class ParseError(SyntaxError):
    def __init__(self, msg: str, loc: SourceLoc):
        super().__init__(f"{loc}: {msg}")
        self.loc = loc


class ExprParserMixin:
    tokens: List[Token]
    pos: int

    _PREC = (
        ("||",), ("&&",), ("|",), ("^",), ("&",),
        ("==", "!="), ("<", "<=", ">", ">="), ("<<", ">>"), ("+", "-"), ("*", "/", "%"),
    )

    def peek(self, offset: int = 0) -> Token:
        idx = self.pos + offset
        return self.tokens[idx] if idx < len(self.tokens) else self.tokens[-1]

    def advance(self) -> Token:
        tok = self.peek()
        if self.pos < len(self.tokens) - 1:
            self.pos += 1
        return tok

    def match(self, kind: str, value: Optional[str] = None) -> Optional[Token]:
        tok = self.peek()
        if tok.kind == kind and (value is None or tok.value == value):
            self.pos += 1
            return tok
        return None

    def expect(self, kind: str, value: Optional[str] = None) -> Token:
        tok = self.peek()
        if tok.kind == kind and (value is None or tok.value == value):
            self.pos += 1
            return tok
        expected = f"{kind}({value!r})" if value is not None else kind
        raise ParseError(f"Expected {expected}, got {tok.kind}({tok.value!r})", tok.loc)

    def _parse_expr(self) -> Expr:
        first = self._parse_assignment()
        if not (self.peek().kind == "PUNCT" and self.peek().value == ","):
            return first
        exprs = [first]
        while self.match("PUNCT", ","):
            exprs.append(self._parse_assignment())
        return CommaExpr(exprs=tuple(exprs), loc=first.loc)

    def _parse_assignment(self) -> Expr:
        left = self._parse_ternary()
        tok = self.peek()
        if tok.kind == "OP" and tok.value in ("=", "+=", "-=", "*=", "/=", "%="):
            op = self.advance().value
            return AssignExpr(target=left, op=op, value=self._parse_assignment(), loc=tok.loc)
        return left

    def _parse_ternary(self) -> Expr:
        cond = self._parse_binop(0)
        if self.match("OP", "?"):
            then_e = self._parse_expr()
            self.expect("OP", ":")
            return TernaryOp(cond=cond, then_expr=then_e, else_expr=self._parse_ternary(), loc=cond.loc)
        return cond

    def _parse_binop(self, level: int) -> Expr:
        if level == len(self._PREC):
            return self._parse_unary()
        left = self._parse_binop(level + 1)
        ops = self._PREC[level]
        while self.peek().kind == "OP" and self.peek().value in ops:
            op = self.advance().value
            right = self._parse_binop(level + 1)
            left = BinaryOp(op=op, left=left, right=right, loc=left.loc)
        return left

    def _parse_unary(self) -> Expr:
        tok = self.peek()
        if tok.kind == "OP" and tok.value in ("++", "--"):
            self.advance()
            return UpdateExpr(target=self._parse_unary(), op=tok.value, prefix=True, loc=tok.loc)
        if tok.kind == "OP" and tok.value in ("+", "-", "!", "~", "*", "&"):
            self.advance()
            return UnaryOp(op=tok.value, operand=self._parse_unary(), loc=tok.loc)
        if tok.kind == "KW" and tok.value == "sizeof":
            self.advance()
            self.expect("PUNCT", "(")
            depth = 1
            while self.peek().kind != "EOF" and depth > 0:
                t = self.advance()
                if t.kind == "PUNCT" and t.value == "(":
                    depth += 1
                elif t.kind == "PUNCT" and t.value == ")":
                    depth -= 1
            return IntLit(4, tok.loc)
        if tok.kind == "PUNCT" and tok.value == "(" and self.is_type_start(1):
            saved = self.pos
            try:
                self.advance()
                self._parse_type_specifiers()
                while self.match("OP", "*"):
                    pass
                self.expect("PUNCT", ")")
                return self._parse_unary()
            except ParseError:
                self.pos = saved
        return self._parse_postfix()

    def _parse_postfix(self) -> Expr:
        expr = self._parse_primary()
        while True:
            tok = self.peek()
            if tok.kind == "PUNCT" and tok.value == "[":
                indices: List[Expr] = []
                while self.match("PUNCT", "["):
                    indices.append(self._parse_expr())
                    self.expect("PUNCT", "]")
                if isinstance(expr, Var):
                    expr = ArraySubscript(array=expr.name, indices=tuple(indices), loc=expr.loc)
                elif isinstance(expr, ArraySubscript):
                    expr = ArraySubscript(array=expr.array, indices=expr.indices + tuple(indices), loc=expr.loc)
                else:
                    raise ParseError("Unsupported array base expression", tok.loc)
            elif tok.kind == "PUNCT" and tok.value == "(":
                self.advance()
                args: List[Expr] = []
                if not (self.peek().kind == "PUNCT" and self.peek().value == ")"):
                    while True:
                        args.append(self._parse_assignment())
                        if not self.match("PUNCT", ","):
                            break
                self.expect("PUNCT", ")")
                if not isinstance(expr, Var):
                    raise ParseError("Indirect calls not supported", tok.loc)
                if expr.name in NONDET_SIGNED:
                    expr = NondetExpr(non_negative=False, loc=expr.loc)
                elif expr.name in NONDET_UNSIGNED:
                    expr = NondetExpr(non_negative=True, loc=expr.loc)
                else:
                    expr = CallExpr(callee=expr.name, args=tuple(args), loc=expr.loc)
            elif tok.kind == "OP" and tok.value in ("++", "--"):
                expr = UpdateExpr(target=expr, op=self.advance().value, prefix=False, loc=tok.loc)
            else:
                break
        return expr

    def _parse_primary(self) -> Expr:
        tok = self.peek()
        if tok.kind == "INT":
            self.advance()
            return IntLit(int(tok.value), tok.loc)
        if tok.kind == "FLOAT":
            self.advance()
            return NondetExpr(non_negative=False, loc=tok.loc)
        if tok.kind == "STRING":
            self.advance()
            return IntLit(1, tok.loc)
        if tok.kind == "ID":
            self.advance()
            return Var(tok.value, tok.loc)
        if tok.kind == "PUNCT" and tok.value == "(":
            self.advance()
            inner = self._parse_expr()
            self.expect("PUNCT", ")")
            return inner
        raise ParseError(f"Unexpected token {tok.kind}({tok.value!r})", tok.loc)
