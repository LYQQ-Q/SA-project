"""Statement and top-level parser for the supported C subset."""

from __future__ import annotations

import re
from typing import Dict, List, Optional, Tuple

from .ast_nodes import (
    AssertStmt, AssumeStmt, Block, BreakStmt, CallExpr, ContinueStmt,
    DeclGroup, DoWhileStmt, Expr, ExprStmt, ForStmt, FunctionDef,
    IfStmt, IntLit, Param, Program, ReturnStmt, SourceLoc, Stmt,
    VarDecl, WhileStmt,
)
from .expr_parser import ExprParserMixin, ParseError
from .lexer import Token, preprocess_and_lex

TYPE_KEYWORDS = frozenset({
    "int", "long", "short", "char", "void", "unsigned", "signed",
    "const", "static", "extern", "inline", "volatile", "register",
    "float", "double", "bool", "_Bool", "size_t", "ssize_t",
    "int8_t", "int16_t", "int32_t", "int64_t",
    "uint8_t", "uint16_t", "uint32_t", "uint64_t",
})
UNSIGNED_TYPES = frozenset({
    "unsigned", "size_t", "uint8_t", "uint16_t", "uint32_t", "uint64_t", "bool", "_Bool",
})
ASSUME_FUNCS = frozenset({"assume", "__VERIFIER_assume", "__octabound_assume"})
ASSERT_FUNCS = frozenset({"assert", "__VERIFIER_assert", "__octabound_assert"})
ERROR_FUNCS = frozenset({"reach_error", "__VERIFIER_error"})


class Parser(ExprParserMixin):
    def __init__(self, tokens: List[Token], defines: Dict[str, int], annotations: List[Tuple[int, str]]):
        self.tokens = tokens
        self.defines = defines
        self.annotations = annotations
        self.pos = 0

    def is_type_start(self, offset: int = 0) -> bool:
        tok = self.peek(offset)
        return tok.kind == "KW" and tok.value in TYPE_KEYWORDS

    def parse_program(self) -> Program:
        globals_list: List[VarDecl] = []
        functions: List[FunctionDef] = []
        while self.peek().kind != "EOF":
            if self.match("PUNCT", ";"):
                continue
            if self.peek().kind == "KW" and self.peek().value in ("typedef", "struct"):
                self._skip_until_semicolon()
                continue
            item = self._parse_top_level()
            if isinstance(item, FunctionDef):
                self._attach_annotations(item)
                functions.append(item)
            elif isinstance(item, list):
                globals_list.extend(item)
        return Program(globals=globals_list, functions=functions, defines=dict(self.defines))

    def _attach_annotations(self, fn: FunctionDef) -> None:
        start_line = fn.loc.line
        for ln, text in self.annotations:
            if not (start_line - 12 <= ln < start_line):
                continue
            m_len = re.match(r"^length\(\s*([A-Za-z_]\w*)\s*\)\s*==\s*([A-Za-z_]\w*)\s*$", text)
            if m_len:
                fn.length_bindings.append((m_len.group(1), m_len.group(2)))
            elif text.startswith("requires "):
                fn.requires.append(parse_c_expr(text[9:].strip().rstrip(";"), self.defines))

    def _skip_until_semicolon(self) -> None:
        depth = 0
        while self.peek().kind != "EOF":
            tok = self.advance()
            if tok.kind == "PUNCT" and tok.value == "{":
                depth += 1
            elif tok.kind == "PUNCT" and tok.value == "}":
                depth = max(0, depth - 1)
            elif tok.kind == "PUNCT" and tok.value == ";" and depth == 0:
                return

    def _parse_type_specifiers(self) -> Tuple[bool, SourceLoc]:
        start_loc = self.peek().loc
        is_unsigned = False
        seen = False
        while self.is_type_start():
            tok = self.advance()
            seen = True
            if tok.value in UNSIGNED_TYPES:
                is_unsigned = True
            elif tok.value == "signed":
                is_unsigned = False
        if not seen:
            raise ParseError(f"Expected type specifier, got {self.peek().value!r}", start_loc)
        return is_unsigned, start_loc

    def _parse_top_level(self):
        is_unsigned, start_loc = self._parse_type_specifiers()
        ptr_count = 0
        while self.match("OP", "*"):
            ptr_count += 1
            while self.peek().kind == "KW" and self.peek().value in ("const", "volatile"):
                self.advance()
        name_tok = self.expect("ID")
        if self.match("PUNCT", "("):
            params = self._parse_param_list()
            self.expect("PUNCT", ")")
            if self.match("PUNCT", ";"):
                return None
            return FunctionDef(name=name_tok.value, params=params, body=self._parse_block(), loc=start_loc)
        decls = [self._finish_var_decl(name_tok, is_unsigned, ptr_count)]
        while self.match("PUNCT", ","):
            p = 0
            while self.match("OP", "*"):
                p += 1
            decls.append(self._finish_var_decl(self.expect("ID"), is_unsigned, p))
        self.expect("PUNCT", ";")
        return decls

    def _parse_param_list(self) -> List[Param]:
        params: List[Param] = []
        if self.peek().kind == "PUNCT" and self.peek().value == ")":
            return params
        if (self.peek().kind == "KW" and self.peek().value == "void"
                and self.peek(1).kind == "PUNCT" and self.peek(1).value == ")"):
            self.advance()
            return params
        while True:
            is_unsigned, loc = self._parse_type_specifiers()
            ptr_count = 0
            while self.match("OP", "*"):
                ptr_count += 1
                while self.peek().kind == "KW" and self.peek().value in ("const", "volatile"):
                    self.advance()
            name = self.advance().value if self.peek().kind == "ID" else f"__anon_param_{len(params)}"
            dims: List[Optional[Expr]] = []
            while self.match("PUNCT", "["):
                dims.append(None if (self.peek().kind == "PUNCT" and self.peek().value == "]") else self._parse_expr())
                self.expect("PUNCT", "]")
            params.append(Param(
                name=name, is_array=(ptr_count > 0 or len(dims) > 0),
                is_pointer=(ptr_count > 0), array_dims=tuple(dims),
                is_unsigned=is_unsigned, loc=loc,
            ))
            if not self.match("PUNCT", ","):
                break
        return params

    def _finish_var_decl(self, name_tok: Token, is_unsigned: bool, ptr_count: int) -> VarDecl:
        dims: List[Optional[Expr]] = []
        while self.match("PUNCT", "["):
            dims.append(None if (self.peek().kind == "PUNCT" and self.peek().value == "]") else self._parse_expr())
            self.expect("PUNCT", "]")
        init_expr: Optional[Expr] = None
        if self.match("OP", "="):
            if self.peek().kind == "PUNCT" and self.peek().value == "{":
                count = self._skip_brace_initializer()
                if len(dims) == 1 and dims[0] is None and count > 0:
                    dims[0] = IntLit(count, name_tok.loc)
            else:
                init_expr = self._parse_assignment()
        return VarDecl(
            name=name_tok.value, is_array=(ptr_count > 0 or len(dims) > 0),
            array_dims=tuple(dims), init=init_expr, is_unsigned=is_unsigned, loc=name_tok.loc,
        )

    def _skip_brace_initializer(self) -> int:
        self.expect("PUNCT", "{")
        depth, elem_count, saw = 1, 0, False
        while self.peek().kind != "EOF" and depth > 0:
            tok = self.advance()
            if tok.kind == "PUNCT" and tok.value == "{":
                depth += 1
                saw = True
            elif tok.kind == "PUNCT" and tok.value == "}":
                depth -= 1
                if depth == 0 and saw:
                    elem_count += 1
            elif tok.kind == "PUNCT" and tok.value == "," and depth == 1:
                if saw:
                    elem_count += 1
                    saw = False
            else:
                saw = True
        return elem_count

    def _parse_block(self) -> Block:
        loc = self.expect("PUNCT", "{").loc
        stmts: List[Stmt] = []
        while not (self.peek().kind == "PUNCT" and self.peek().value == "}"):
            if self.peek().kind == "EOF":
                raise ParseError("Unterminated block", loc)
            stmts.append(self._parse_stmt())
        self.expect("PUNCT", "}")
        return Block(stmts=tuple(stmts), loc=loc)

    def _parse_stmt(self) -> Stmt:
        tok = self.peek()
        if tok.kind == "PUNCT" and tok.value == "{":
            return self._parse_block()
        if tok.kind == "PUNCT" and tok.value == ";":
            self.advance()
            return ExprStmt(expr=None, loc=tok.loc)
        if tok.kind == "KW":
            if tok.value == "if":
                return self._parse_if()
            if tok.value == "while":
                return self._parse_while()
            if tok.value == "do":
                return self._parse_do_while()
            if tok.value == "for":
                return self._parse_for()
            if tok.value == "break":
                self.advance(); self.expect("PUNCT", ";"); return BreakStmt(loc=tok.loc)
            if tok.value == "continue":
                self.advance(); self.expect("PUNCT", ";"); return ContinueStmt(loc=tok.loc)
            if tok.value == "return":
                self.advance()
                val = None if (self.peek().kind == "PUNCT" and self.peek().value == ";") else self._parse_expr()
                self.expect("PUNCT", ";")
                return ReturnStmt(value=val, loc=tok.loc)
            if tok.value in TYPE_KEYWORDS:
                decl = self._parse_decl_group()
                self.expect("PUNCT", ";")
                return decl
        expr = self._parse_expr()
        self.expect("PUNCT", ";")
        if isinstance(expr, CallExpr):
            if expr.callee in ASSUME_FUNCS and len(expr.args) == 1:
                return AssumeStmt(cond=expr.args[0], loc=expr.loc)
            if expr.callee in ASSERT_FUNCS and len(expr.args) >= 1:
                return AssertStmt(cond=expr.args[0], loc=expr.loc)
            if expr.callee in ERROR_FUNCS:
                return AssertStmt(cond=IntLit(0, expr.loc), loc=expr.loc)
        return ExprStmt(expr=expr, loc=tok.loc)

    def _parse_decl_group(self) -> DeclGroup:
        is_unsigned, start_loc = self._parse_type_specifiers()
        decls: List[VarDecl] = []
        while True:
            p = 0
            while self.match("OP", "*"):
                p += 1
            decls.append(self._finish_var_decl(self.expect("ID"), is_unsigned, p))
            if not self.match("PUNCT", ","):
                break
        return DeclGroup(decls=tuple(decls), loc=start_loc)

    def _parse_if(self) -> IfStmt:
        loc = self.expect("KW", "if").loc
        self.expect("PUNCT", "("); cond = self._parse_expr(); self.expect("PUNCT", ")")
        then_b = self._parse_stmt()
        else_b = self._parse_stmt() if self.match("KW", "else") else None
        return IfStmt(cond=cond, then_branch=then_b, else_branch=else_b, loc=loc)

    def _parse_while(self) -> WhileStmt:
        loc = self.expect("KW", "while").loc
        self.expect("PUNCT", "("); cond = self._parse_expr(); self.expect("PUNCT", ")")
        return WhileStmt(cond=cond, body=self._parse_stmt(), loc=loc)

    def _parse_do_while(self) -> DoWhileStmt:
        loc = self.expect("KW", "do").loc
        body = self._parse_stmt()
        self.expect("KW", "while"); self.expect("PUNCT", "(")
        cond = self._parse_expr()
        self.expect("PUNCT", ")"); self.expect("PUNCT", ";")
        return DoWhileStmt(body=body, cond=cond, loc=loc)

    def _parse_for(self) -> ForStmt:
        loc = self.expect("KW", "for").loc
        self.expect("PUNCT", "(")
        init_stmt: Optional[Stmt] = None
        if not (self.peek().kind == "PUNCT" and self.peek().value == ";"):
            if self.is_type_start():
                init_stmt = self._parse_decl_group()
            else:
                e = self._parse_expr()
                init_stmt = ExprStmt(expr=e, loc=e.loc)
        self.expect("PUNCT", ";")
        cond = None if (self.peek().kind == "PUNCT" and self.peek().value == ";") else self._parse_expr()
        self.expect("PUNCT", ";")
        step = None if (self.peek().kind == "PUNCT" and self.peek().value == ")") else self._parse_expr()
        self.expect("PUNCT", ")")
        return ForStmt(init=init_stmt, cond=cond, step=step, body=self._parse_stmt(), loc=loc)


def parse_c(source: str) -> Program:
    tokens, defines, annotations = preprocess_and_lex(source)
    return Parser(tokens, defines, annotations).parse_program()


def parse_c_expr(expr_source: str, defines: Optional[Dict[str, int]] = None) -> Expr:
    tokens, extra_defines, _ = preprocess_and_lex(expr_source)
    merged = dict(defines or {})
    merged.update(extra_defines)
    if defines:
        tokens = [
            Token("INT", str(merged[t.value]), t.loc) if (t.kind == "ID" and t.value in merged) else t
            for t in tokens
        ]
    return Parser(tokens, merged, [])._parse_expr()
