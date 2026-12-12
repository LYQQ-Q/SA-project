"""C subset frontend: lexer, parser, AST nodes, and CFG builder."""

from .ast_nodes import Program, FunctionDef
from .parser import parse_c
from .cfg import CFG, build_cfg

__all__ = ["Program", "FunctionDef", "parse_c", "CFG", "build_cfg"]
