"""C subset lexer with integer #define expansion and source location tracking."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple

from .ast_nodes import SourceLoc


@dataclass(frozen=True)
class Token:
    kind: str   # 'INT', 'ID', 'KW', 'OP', 'PUNCT', 'EOF'
    value: str
    loc: SourceLoc


KEYWORDS = frozenset({
    "int", "long", "short", "char", "void", "unsigned", "signed",
    "const", "static", "extern", "inline", "volatile", "register",
    "float", "double", "bool", "_Bool", "size_t", "ssize_t",
    "int8_t", "int16_t", "int32_t", "int64_t",
    "uint8_t", "uint16_t", "uint32_t", "uint64_t",
    "if", "else", "while", "for", "do", "break", "continue", "return",
    "sizeof", "typedef", "struct",
})

TWO_CHAR_OPS = frozenset({
    "<=", ">=", "==", "!=", "&&", "||", "++", "--",
    "+=", "-=", "*=", "/=", "%=", "<<", ">>", "->",
})

ONE_CHAR_OPS = frozenset({
    "+", "-", "*", "/", "%", "<", ">", "=", "!", "~", "&", "|", "^", "?", ":",
})

PUNCTS = frozenset({
    "(", ")", "{", "}", "[", "]", ";", ",", ".",
})


class LexError(SyntaxError):
    def __init__(self, msg: str, loc: SourceLoc):
        super().__init__(f"{loc}: {msg}")
        self.loc = loc


def preprocess_and_lex(source: str) -> Tuple[List[Token], Dict[str, int], List[Tuple[int, str]]]:
    """Tokenize C source code.

    Returns:
        tokens: list of Tokens ending with EOF
        defines: integer #define macro table (name -> int value)
        annotations: list of (line_no, annotation_text) for `//@ ...` comments
    """
    defines: Dict[str, int] = {}
    annotations: List[Tuple[int, str]] = []
    tokens: List[Token] = []

    lines = source.splitlines(keepends=True)
    # Strip block comments while preserving line counts, and handle preprocessor lines.
    cleaned_chars: List[str] = []
    i = 0
    n = len(source)
    line = 1
    col = 1
    at_line_start = True

    # First pass: collect //# annotations, #define integer macros, strip comments & directives
    # while keeping exact line/col mapping for tokens.
    while i < n:
        ch = source[i]

        # Line comment
        if ch == "/" and i + 1 < n and source[i + 1] == "/":
            start_i = i
            while i < n and source[i] != "\n":
                i += 1
            comment = source[start_i:i]
            if comment.startswith("//@"):
                annotations.append((line, comment[3:].strip()))
            cleaned_chars.append(" " * (i - start_i))
            continue

        # Block comment
        if ch == "/" and i + 1 < n and source[i + 1] == "*":
            cleaned_chars.append("  ")
            i += 2
            while i < n:
                if source[i] == "*" and i + 1 < n and source[i + 1] == "/":
                    cleaned_chars.append("  ")
                    i += 2
                    break
                if source[i] == "\n":
                    cleaned_chars.append("\n")
                    line += 1
                else:
                    cleaned_chars.append(" ")
                i += 1
            continue

        # Preprocessor directive at line start (ignoring leading whitespace)
        if ch == "#" and at_line_start:
            start_i = i
            while i < n and source[i] != "\n":
                # handle line continuation
                if source[i] == "\\" and i + 1 < n and source[i + 1] == "\n":
                    cleaned_chars.append(" \n")
                    i += 2
                    line += 1
                    continue
                i += 1
            directive = source[start_i:i].strip()
            _try_parse_define(directive, defines)
            cleaned_chars.append(" " * (i - start_i))
            at_line_start = False
            continue

        if ch == "\n":
            cleaned_chars.append("\n")
            line += 1
            col = 1
            at_line_start = True
            i += 1
            continue

        if ch not in (" ", "\t", "\r"):
            at_line_start = False
        cleaned_chars.append(ch)
        col += 1
        i += 1

    text = "".join(cleaned_chars)

    # Second pass: tokenize cleaned text
    i = 0
    n = len(text)
    line = 1
    col = 1

    while i < n:
        ch = text[i]
        if ch in (" ", "\t", "\r"):
            i += 1
            col += 1
            continue
        if ch == "\n":
            i += 1
            line += 1
            col = 1
            continue

        loc = SourceLoc(line, col)

        # String literal (used occasionally in assert/printf; skip safely as STRING token)
        if ch == '"':
            j = i + 1
            while j < n and text[j] != '"':
                if text[j] == "\\" and j + 1 < n:
                    j += 2
                elif text[j] == "\n":
                    raise LexError("Unterminated string literal", loc)
                else:
                    j += 1
            if j >= n:
                raise LexError("Unterminated string literal", loc)
            raw = text[i : j + 1]
            tokens.append(Token("STRING", raw, loc))
            col += (j + 1) - i
            i = j + 1
            continue

        # Char literal -> convert to INT
        if ch == "'":
            j = i + 1
            if j < n and text[j] == "\\":
                j += 2
            else:
                j += 1
            if j >= n or text[j] != "'":
                raise LexError("Malformed char literal", loc)
            inner = text[i + 1 : j]
            val = _decode_char(inner)
            tokens.append(Token("INT", str(val), loc))
            col += (j + 1) - i
            i = j + 1
            continue

        # Integer literal (decimal or hex)
        if ch.isdigit():
            j = i
            if ch == "0" and i + 1 < n and text[i + 1] in ("x", "X"):
                j += 2
                while j < n and (text[j].isdigit() or text[j] in "abcdefABCDEF"):
                    j += 1
                num_val = int(text[i:j], 16)
            else:
                while j < n and text[j].isdigit():
                    j += 1
                # Handle float literals gracefully by skipping fractional part
                if j < n and text[j] == ".":
                    j += 1
                    while j < n and text[j].isdigit():
                        j += 1
                    while j < n and text[j] in "fFlL":
                        j += 1
                    tokens.append(Token("FLOAT", text[i:j], loc))
                    col += j - i
                    i = j
                    continue
                num_val = int(text[i:j], 10)
            # Consume integer suffixes like U, L, UL, LL
            while j < n and text[j] in "uUlL":
                j += 1
            tokens.append(Token("INT", str(num_val), loc))
            col += j - i
            i = j
            continue

        # Identifier or keyword (with integer macro substitution)
        if ch.isalpha() or ch == "_":
            j = i + 1
            while j < n and (text[j].isalnum() or text[j] == "_"):
                j += 1
            word = text[i:j]
            if word in defines:
                tokens.append(Token("INT", str(defines[word]), loc))
            elif word in KEYWORDS:
                tokens.append(Token("KW", word, loc))
            else:
                tokens.append(Token("ID", word, loc))
            col += j - i
            i = j
            continue

        # Two-char operators
        if i + 1 < n and text[i : i + 2] in TWO_CHAR_OPS:
            op = text[i : i + 2]
            tokens.append(Token("OP", op, loc))
            i += 2
            col += 2
            continue

        # Single-char operators
        if ch in ONE_CHAR_OPS:
            tokens.append(Token("OP", ch, loc))
            i += 1
            col += 1
            continue

        # Punctuation
        if ch in PUNCTS:
            tokens.append(Token("PUNCT", ch, loc))
            i += 1
            col += 1
            continue

        raise LexError(f"Unexpected character {ch!r}", loc)

    tokens.append(Token("EOF", "", SourceLoc(line, col)))
    return tokens, defines, annotations


def _try_parse_define(directive: str, defines: Dict[str, int]) -> None:
    if not directive.startswith("#"):
        return
    rest = directive[1:].lstrip()
    if not rest.startswith("define"):
        return
    rest = rest[len("define"):]
    if not rest or not rest[0].isspace():
        return
    parts = rest.strip().split(None, 1)
    if len(parts) != 2:
        return
    name, val_str = parts[0], parts[1].strip()
    if "(" in name or not (name[0].isalpha() or name[0] == "_"):
        return
    # Strip optional outer parens like #define N (100)
    if val_str.startswith("(") and val_str.endswith(")"):
        val_str = val_str[1:-1].strip()
    try:
        defines[name] = int(val_str, 0)
    except ValueError:
        pass


def _decode_char(inner: str) -> int:
    escapes = {
        "\\n": 10,
        "\\r": 13,
        "\\t": 9,
        "\\0": 0,
        "\\\\": 92,
        "\\'": 39,
        '\\"': 34,
    }
    if inner in escapes:
        return escapes[inner]
    return ord(inner[-1]) if inner else 0
