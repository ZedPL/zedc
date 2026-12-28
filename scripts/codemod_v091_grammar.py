#!/usr/bin/env python3
"""Automated pre-v0.9.1 Zed grammar migration codemod (lexical + brace/scope-aware).

Safely migrates Zed source files to the normative pre-v0.9.1 grammar rules:
  1. Strips trailing `;` after non-bound braced `if { ... }` / `if ... { ... } else { ... }`
     and `for ... { ... }` statements (NEVER stripping `;` after bound `x = if ...;`,
     `ys = for ...;`, `if c then a else b;`, `loop { ... };`, `match ... { ... };`,
     record literals `{ a: 1 };`, `return`/`emit`/`<-`/`while`/`until`, or continuations)
     and strips stray empty `;` statements (`E_SYN_EMPTY_STMT`: standalone `;`, `;;`,
     `{ ; ... }`, trailing `;` after `struct`/`interface`/braced-`fn`/`proof`).
  2. Rewrites bare `acc` / `acc'` / `acc*.method(...)` (and punned `Foo(acc:)` / `{ acc: }` /
     `r with { acc }`) inside any `loop` declaring `initial .acc` into explicit `.acc` /
     `.acc'` / `.acc*.method(...)` (NEVER touching comments, strings, struct/record/arg labels
     `acc: val`, `with { acc = val }` field names, member accesses `obj.acc` / `obj?.acc` /
     `obj*.acc` / `obj::acc`, shadowed inner bindings/params/lambdas/match/for/nested-loop
     locals, or private non-dotted `initial acc` loop variables).

Usage:
  python3 scripts/codemod_v091_grammar.py --check [--stats] [--diff] [--jobs N] <paths...>
  python3 scripts/codemod_v091_grammar.py --dry-run [--stats] [--diff] [--jobs N] <paths...>
  python3 scripts/codemod_v091_grammar.py --write [--stats] [--jobs N] <paths...>
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
import difflib
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from typing import Iterable, Sequence

RESERVED_KEYWORDS: frozenset[str] = frozenset(
    {
        "as",
        "asc",
        "break",
        "desc",
        "div",
        "else",
        "emit",
        "false",
        "for",
        "grammar",
        "if",
        "import",
        "in",
        "initial",
        "interface",
        "into",
        "is",
        "law",
        "local",
        "loop",
        "match",
        "matching",
        "mod",
        "not",
        "proof",
        "return",
        "struct",
        "test",
        "this",
        "true",
        "type",
        "unordered",
        "until",
        "while",
        "with",
        "without",
    }
)

MULTI_OPS: tuple[str, ...] = (
    "...",
    "..<",
    "..=",
    "&&&",
    "|||",
    "<->",
    "->?",
    "..",
    "->",
    "<-",
    "><",
    "|>",
    "*.",
    "?.",
    "::",
    "==",
    "!=",
    "<=",
    ">=",
    "&&",
    "||",
    "++",
)

SINGLE_CHARS: frozenset[str] = frozenset("{}()[];,:.=+-*/^<>!&|\\?")

EXPR_END_KINDS: frozenset[str] = frozenset(
    {"IDENT", "NUM", "STRING", "ATOM", "WILD_ATOM", "WILD", "RPAREN", "RBRACKET", "RBRACE"}
)
EXPR_END_KWS: frozenset[str] = frozenset({"true", "false", "this"})

CONTINUATION_OPS: frozenset[str] = frozenset(
    {
        ".",
        "?.",
        "*.",
        "::",
        "+",
        "++",
        "-",
        "*",
        "/",
        "^",
        "==",
        "!=",
        "<",
        "<=",
        ">",
        ">=",
        "&",
        "&&",
        "&&&",
        "|",
        "||",
        "|||",
        "\\",
        "><",
        "|>",
        "..",
        "..=",
        "..<",
    }
)
CONTINUATION_KWS: frozenset[str] = frozenset(
    {"as", "div", "mod", "is", "in", "not", "with", "without", "else", "into", "matching"}
)

CONTEXTUAL_FIELD_KWS: frozenset[str] = frozenset({"desc", "test", "emit"})

DEFAULT_EXCLUDES: frozenset[str] = frozenset(
    {".git", ".zed-cache", "target", "dist", "node_modules", "__pycache__"}
)


@dataclass(frozen=True)
class Tok:
    """Single lexical token with exact character offsets into the source string."""

    kind: str
    text: str
    start: int
    end: int

    @property
    def base(self) -> str:
        """Identifier spelling without optional trailing generation prime `'`."""
        if self.kind == "IDENT" and self.text.endswith("'"):
            return self.text[:-1]
        return self.text

    @property
    def primed(self) -> bool:
        """Whether this identifier token carries a trailing prime `'`."""
        return self.kind == "IDENT" and self.text.endswith("'")


@dataclass(frozen=True)
class Edit:
    """Single surgical byte/char replacement edit on the source string."""

    start: int
    end: int
    replacement: str
    tag: str


@dataclass
class FileStats:
    """Per-file or aggregate migration counters."""

    files_scanned: int = 0
    files_changed: int = 0
    semi_stripped: int = 0
    empty_semi_stripped: int = 0
    dot_reads: int = 0
    dot_writes: int = 0
    dot_mut_calls: int = 0
    dot_unpunned: int = 0
    initial_dot_fields: int = 0
    continuation_guards: int = 0
    continuation_warnings: int = 0
    nested_tuple_unwrapped: int = 0
    loop_tail_guards: int = 0
    block_tail_guards: int = 0
    lines_over_110_new: int = 0
    lines_over_500_new: int = 0

    @property
    def edits_total(self) -> int:
        return (
            self.semi_stripped
            + self.empty_semi_stripped
            + self.continuation_guards
            + self.dot_reads
            + self.dot_writes
            + self.dot_mut_calls
            + self.dot_unpunned
            + self.nested_tuple_unwrapped
            + self.loop_tail_guards
            + self.block_tail_guards
        )

    def add(self, other: FileStats) -> None:
        self.files_scanned += other.files_scanned
        self.files_changed += other.files_changed
        self.semi_stripped += other.semi_stripped
        self.empty_semi_stripped += other.empty_semi_stripped
        self.dot_reads += other.dot_reads
        self.dot_writes += other.dot_writes
        self.dot_mut_calls += other.dot_mut_calls
        self.dot_unpunned += other.dot_unpunned
        self.initial_dot_fields += other.initial_dot_fields
        self.continuation_guards += other.continuation_guards
        self.continuation_warnings += other.continuation_warnings
        self.nested_tuple_unwrapped += other.nested_tuple_unwrapped
        self.loop_tail_guards += other.loop_tail_guards
        self.block_tail_guards += other.block_tail_guards
        self.lines_over_110_new += other.lines_over_110_new
        self.lines_over_500_new += other.lines_over_500_new


def _is_ident_start(ch: str) -> bool:
    return ("a" <= ch <= "z") or ("A" <= ch <= "Z") or ch == "_"


def _is_ident_cont(ch: str) -> bool:
    return _is_ident_start(ch) or ("0" <= ch <= "9")


def _scan_ident_end(src: str, pos: int) -> int:
    n = len(src)
    i = pos + 1
    while i < n and _is_ident_cont(src[i]):
        i += 1
    if i < n and src[i] == "'":
        i += 1
    return i


def _scan_number_end(src: str, pos: int) -> int:
    n = len(src)
    i = pos
    if i + 1 < n and src[i] == "0" and src[i + 1] in "xXoObB":
        i += 2
        while i < n and (_is_ident_cont(src[i])):
            i += 1
        return i
    while i < n and ("0" <= src[i] <= "9" or src[i] == "_"):
        i += 1
    if i + 1 < n and src[i] == "." and "0" <= src[i + 1] <= "9":
        i += 1
        while i < n and ("0" <= src[i] <= "9" or src[i] == "_"):
            i += 1
    if i < n and src[i] in "eE":
        j = i + 1
        if j < n and src[j] in "+-":
            j += 1
        if j < n and "0" <= src[j] <= "9":
            i = j
            while i < n and ("0" <= src[i] <= "9" or src[i] == "_"):
                i += 1
    while i < n and _is_ident_cont(src[i]):
        i += 1
    return i


def _scan_string_segment(
    src: str, pos: int, delim: str
) -> tuple[int, bool]:
    """Scans string/backtick content from `pos` until closing `delim` or unescaped `${`.

    Returns `(next_pos, hit_interpolation)`. Single-line `"` strings stop at unescaped newlines
    so malformed unterminated-string test fixtures never swallow subsequent lines.
    """
    n = len(src)
    dlen = len(delim)
    i = pos
    while i < n:
        if src[i] == "\\":
            i += 2 if i + 1 < n else 1
            continue
        if delim == '"' and src[i] in "\r\n":
            return i, False
        if delim != "`" and i + 1 < n and src[i] == "$" and src[i + 1] == "{":
            return i, True
        if src[i : i + dlen] == delim:
            return i + dlen, False
        i += 1
    return n, False


def tokenize(src: str) -> list[Tok]:
    """Lexes Zed source into tokens, skipping comments and handling nested string interpolations."""
    tokens: list[Tok] = []
    n = len(src)
    i = 0
    # Stack of active string interpolations: each entry is (delim, brace_depth_at_entry)
    interp_stack: list[tuple[str, int]] = []
    brace_depth = 0

    while i < n:
        ch = src[i]
        # Whitespace
        if ch in " \t\r\n":
            i += 1
            continue
        # Line comment (//, ///, //!, //>)
        if ch == "/" and i + 1 < n and src[i + 1] == "/":
            nl = src.find("\n", i + 2)
            i = n if nl < 0 else nl + 1
            continue
        # Nested block comment /* ... */
        if ch == "/" and i + 1 < n and src[i + 1] == "*":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if i + 1 < n and src[i] == "/" and src[i + 1] == "*":
                    depth += 1
                    i += 2
                elif i + 1 < n and src[i] == "*" and src[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            continue
        # Close of string interpolation `${ ... }`
        if ch == "}" and interp_stack and brace_depth == interp_stack[-1][1]:
            delim, _ = interp_stack.pop()
            tokens.append(Tok("INTERP_END", "}", i, i + 1))
            i += 1
            seg_start = i
            next_i, hit_interp = _scan_string_segment(src, i, delim)
            if hit_interp:
                tokens.append(Tok("STRING", src[seg_start:next_i], seg_start, next_i))
                tokens.append(Tok("INTERP_START", "${", next_i, next_i + 2))
                interp_stack.append((delim, brace_depth))
                i = next_i + 2
            else:
                tokens.append(Tok("STRING", src[seg_start:next_i], seg_start, next_i))
                i = next_i
            continue
        # Triple-quoted or double-quoted string or backtick shell string
        if ch == '"' or ch == "`":
            delim = '"""' if (ch == '"' and src[i : i + 3] == '"""') else ch
            start = i
            next_i, hit_interp = _scan_string_segment(src, i + len(delim), delim)
            if hit_interp:
                tokens.append(Tok("STRING", src[start:next_i], start, next_i))
                tokens.append(Tok("INTERP_START", "${", next_i, next_i + 2))
                interp_stack.append((delim, brace_depth))
                i = next_i + 2
            else:
                tokens.append(Tok("STRING", src[start:next_i], start, next_i))
                i = next_i
            continue
        # Atom `#ident` or `#_`
        if ch == "#":
            if i + 1 < n and src[i + 1] == "_" and (i + 2 >= n or not _is_ident_cont(src[i + 2])):
                tokens.append(Tok("WILD_ATOM", "#_", i, i + 2))
                i += 2
                continue
            if i + 1 < n and _is_ident_start(src[i + 1]):
                end = _scan_ident_end(src, i + 1)
                tokens.append(Tok("ATOM", src[i:end], i, end))
                i = end
                continue
        # Annotation `@ident`
        if ch == "@" and i + 1 < n and _is_ident_start(src[i + 1]):
            end = _scan_ident_end(src, i + 1)
            tokens.append(Tok("ANNOT", src[i:end], i, end))
            i = end
            continue
        # Infix call `~ident~`
        if ch == "~" and i + 1 < n and _is_ident_start(src[i + 1]):
            end = _scan_ident_end(src, i + 1)
            if end < n and src[end] == "~":
                tokens.append(Tok("INFIX", src[i : end + 1], i, end + 1))
                i = end + 1
                continue
        # Numbers
        if "0" <= ch <= "9":
            end = _scan_number_end(src, i)
            tokens.append(Tok("NUM", src[i:end], i, end))
            i = end
            continue
        # Identifiers / keywords / wildcard
        if _is_ident_start(ch):
            end = _scan_ident_end(src, i)
            word = src[i:end]
            if word == "_":
                tokens.append(Tok("WILD", word, i, end))
            elif word in RESERVED_KEYWORDS:
                tokens.append(Tok("KW", word, i, end))
            else:
                tokens.append(Tok("IDENT", word, i, end))
            i = end
            continue
        # Multi-char operators
        matched_multi = False
        for op in MULTI_OPS:
            if src.startswith(op, i):
                tokens.append(Tok("OP", op, i, i + len(op)))
                i += len(op)
                matched_multi = True
                break
        if matched_multi:
            continue
        # Single-char delimiters & operators
        if ch in SINGLE_CHARS:
            kind_map = {
                "{": "LBRACE",
                "}": "RBRACE",
                "(": "LPAREN",
                ")": "RPAREN",
                "[": "LBRACKET",
                "]": "RBRACKET",
                ";": "SEMI",
                ",": "COMMA",
                ":": "COLON",
                ".": "DOT",
                "=": "EQ",
            }
            if ch == "{":
                brace_depth += 1
            elif ch == "}":
                brace_depth = max(0, brace_depth - 1)
            tokens.append(Tok(kind_map.get(ch, "OP"), ch, i, i + 1))
            i += 1
            continue
        # Unknown character fallback (never hang)
        tokens.append(Tok("OTHER", ch, i, i + 1))
        i += 1

    return tokens


def build_delim_map(tokens: Sequence[Tok]) -> dict[int, int]:
    """Precomputes O(1) matching delimiter map for `{}`, `()`, `[]`, and `${...}`."""
    open_to_close = {
        "LBRACE": "RBRACE",
        "LPAREN": "RPAREN",
        "LBRACKET": "RBRACKET",
        "INTERP_START": "INTERP_END",
    }
    stack: list[tuple[int, str]] = []
    dmap: dict[int, int] = {}
    for idx, tok in enumerate(tokens):
        if tok.kind in open_to_close:
            stack.append((idx, open_to_close[tok.kind]))
        elif tok.kind in ("RBRACE", "RPAREN", "RBRACKET", "INTERP_END"):
            # Pop matching opener (gracefully skip mismatched delimiters if malformed)
            for k in range(len(stack) - 1, -1, -1):
                if stack[k][1] == tok.kind:
                    open_idx = stack[k][0]
                    dmap[open_idx] = idx
                    del stack[k:]
                    break
    return dmap


class CodemodWalker:
    """Scope- and brace-aware Zed token walker emitting non-overlapping migration edits."""

    def __init__(self, tokens: Sequence[Tok], src: str = "") -> None:
        self.tokens = tokens
        self.src = src
        self.n = len(tokens)
        self.dmap = build_delim_map(tokens)
        self.edits: list[Edit] = []
        self.edit_index_by_pos: dict[tuple[int, int], int] = {}
        self.stats = FileStats(files_scanned=1)
        self.in_unannot_fn: bool = False
        self.has_for: bool = any(t.kind == "KW" and t.text == "for" for t in tokens)
        self._effect_only_cache: dict[tuple[int, int], bool] = {}

    def _add_edit(self, start: int, end: int, replacement: str, tag: str) -> None:
        key = (start, end)
        if key in self.edit_index_by_pos:
            idx = self.edit_index_by_pos[key]
            existing = self.edits[idx]
            if start == end and existing.tag == "cont_guard" and tag in ("dot_read", "dot_write", "dot_mut"):
                self.edits[idx] = Edit(
                    start=start,
                    end=end,
                    replacement=existing.replacement + replacement,
                    tag=f"{existing.tag}+{tag}",
                )
            elif start == end and tag == "cont_guard" and existing.tag in ("dot_read", "dot_write", "dot_mut"):
                self.edits[idx] = Edit(
                    start=start,
                    end=end,
                    replacement=replacement + existing.replacement,
                    tag=f"{tag}+{existing.tag}",
                )
            else:
                return
        else:
            self.edit_index_by_pos[key] = len(self.edits)
            self.edits.append(Edit(start=start, end=end, replacement=replacement, tag=tag))
        if tag == "semi_strip":
            self.stats.semi_stripped += 1
        elif tag == "empty_semi_strip":
            self.stats.empty_semi_stripped += 1
        elif tag == "cont_guard":
            self.stats.continuation_guards += 1
        elif tag == "dot_read":
            self.stats.dot_reads += 1
        elif tag == "dot_write":
            self.stats.dot_writes += 1
        elif tag == "dot_mut":
            self.stats.dot_mut_calls += 1
        elif tag == "dot_unpun":
            self.stats.dot_unpunned += 1
        elif tag == "nested_tuple_unwrap":
            self.stats.nested_tuple_unwrapped += 1
        elif tag == "loop_tail_guard":
            self.stats.loop_tail_guards += 1
        elif tag == "block_tail_guard":
            self.stats.block_tail_guards += 1

    def _match(self, open_idx: int) -> int:
        return self.dmap.get(open_idx, self.n - 1)

    def _is_kw(self, idx: int, word: str) -> bool:
        return 0 <= idx < self.n and self.tokens[idx].kind == "KW" and self.tokens[idx].text == word

    def _is_op(self, idx: int, op: str) -> bool:
        return 0 <= idx < self.n and self.tokens[idx].kind == "OP" and self.tokens[idx].text == op

    def _is_kind(self, idx: int, kind: str) -> bool:
        return 0 <= idx < self.n and self.tokens[idx].kind == kind

    def _is_field_label_tok(self, idx: int, allow_else: bool = False) -> bool:
        """True iff `tokens[idx]` is a valid unprimed record/struct/named-arg field label (incl. ZED-010)."""
        if idx < 0 or idx >= self.n:
            return False
        tok = self.tokens[idx]
        if tok.kind == "IDENT" and not tok.primed:
            return True
        if tok.kind == "KW" and (tok.text in CONTEXTUAL_FIELD_KWS or (allow_else and tok.text == "else")):
            return True
        return False

    def _ends_head_operand(self, idx: int) -> bool:
        """Reports whether `tokens[idx]` ends a complete operand inside a control head."""
        if idx < 0 or idx >= self.n:
            return False
        tok = self.tokens[idx]
        if tok.kind in EXPR_END_KINDS:
            return True
        if tok.kind == "KW" and tok.text in EXPR_END_KWS:
            return True
        if tok.kind == "OP" and tok.text in ("..", "?"):
            return True
        return False

    def _is_continuation_tok(self, idx: int) -> bool:
        if idx >= self.n:
            return False
        tok = self.tokens[idx]
        if tok.kind in ("DOT", "LPAREN", "LBRACKET", "INFIX"):
            return True
        if tok.kind == "OP" and tok.text in CONTINUATION_OPS:
            return True
        if tok.kind == "KW" and tok.text in CONTINUATION_KWS:
            return True
        return False

    def _looks_like_dot_or_destruct_stmt(self, pos: int, hi: int) -> bool:
        """Mirrors `looks_like_dot_decl_item` in `syntax/parser/dot_bind.zed` plus `.f*.m(...)`."""
        if pos >= hi:
            return False
        tok = self.tokens[pos]
        if tok.kind == "DOT":
            if pos + 1 < hi and self._is_kind(pos + 1, "IDENT"):
                if pos + 2 < hi and self._is_op(pos + 2, "*."):
                    return True
            end_i, _ = self._find_stmt_end_semi(pos, hi)
            return self._find_binding_eq(pos, end_i) >= 0
        if tok.kind in ("LPAREN", "LBRACE"):
            end_i, _ = self._find_stmt_end_semi(pos, hi)
            return self._find_binding_eq(pos, end_i) >= 0
        return False

    def _is_expr_continuation_after_ctrl(self, pos: int, hi: int) -> bool:
        """True iff `tokens[pos]` continues a preceding braced `if`/`for` as an expression."""
        return self._is_continuation_tok(pos) and not self._looks_like_dot_or_destruct_stmt(pos, hi)

    def _skip_annots(self, pos: int, hi: int) -> int:
        i = pos
        while i < hi and self._is_kind(i, "ANNOT"):
            i += 1
            if i < hi and self._is_kind(i, "LPAREN"):
                i = self._match(i) + 1
        return i

    def _find_shallow_kind(self, start: int, hi: int, kind: str) -> int:
        i = start
        while i < hi:
            k = self.tokens[i].kind
            if k == kind:
                return i
            if k in ("LBRACE", "LPAREN", "LBRACKET", "INTERP_START"):
                i = self._match(i) + 1
            elif k == "SEMI":
                return hi
            else:
                i += 1
        return hi

    def _find_head_body_brace(self, start: int, hi: int, stop_on_then: bool = False) -> tuple[int, bool]:
        """Finds the `{` opening an `if` / `match` / `for` body, tracking nested `if`/`for`/`match`/`loop`
        and skipping display / record-type / `with { ... }` braces inside the head.

        Returns `(brace_idx_or_hi, saw_then)`.
        """
        i = start
        nested = 0
        prev_was_operand = False
        while i < hi:
            tok = self.tokens[i]
            k = tok.kind
            if k == "SEMI":
                return hi, False
            if k == "IDENT" and tok.text == "then" and prev_was_operand:
                if nested > 0:
                    nested -= 1
                    prev_was_operand = False
                    i += 1
                    continue
                if stop_on_then:
                    return i, True
                prev_was_operand = True
                i += 1
                continue
            if k in ("LPAREN", "LBRACKET", "INTERP_START"):
                i = self._match(i) + 1
                prev_was_operand = True
                continue
            if k == "LBRACE":
                if not prev_was_operand:
                    # Display / record type / `with { ... }` / `else { ... }` inside head
                    i = self._match(i) + 1
                    prev_was_operand = True
                    continue
                if nested > 0:
                    # Closing branch of a nested braced `if` inside this head
                    af = self._match(i) + 1
                    if af < hi and self._is_kw(af, "else"):
                        if af + 1 < hi and self._is_kw(af + 1, "if"):
                            i = af + 2
                            prev_was_operand = False
                            continue
                        if af + 1 < hi and self._is_kind(af + 1, "LBRACE"):
                            i = self._match(af + 1) + 1
                            nested -= 1
                            prev_was_operand = True
                            continue
                    nested -= 1
                    i = af
                    prev_was_operand = True
                    continue
                return i, False
            if k == "KW" and tok.text == "if":
                nested += 1
                prev_was_operand = False
                i += 1
                continue
            if k == "KW" and tok.text == "for":
                end_f = self._skip_for_structure(i, hi)
                if end_f is not None:
                    i = end_f
                    prev_was_operand = True
                    continue
                i += 1
                prev_was_operand = False
                continue
            if k == "KW" and tok.text in ("with", "without"):
                i += 1
                if i < hi and self._is_kind(i, "LBRACE"):
                    i = self._match(i) + 1
                    prev_was_operand = True
                    continue
                prev_was_operand = False
                continue
            if k == "KW" and tok.text == "match":
                m_lb, _ = self._find_head_body_brace(i + 1, hi, False)
                if m_lb < hi and self._is_kind(m_lb, "LBRACE"):
                    i = self._match(m_lb) + 1
                    prev_was_operand = True
                    continue
                i += 1
                prev_was_operand = False
                continue
            if k == "KW" and tok.text == "loop":
                j = i + 1
                if j < hi and self._is_kind(j, "IDENT"):
                    j += 1
                if j < hi and self._is_kind(j, "LBRACE"):
                    i = self._match(j) + 1
                    prev_was_operand = True
                    continue
                i += 1
                prev_was_operand = False
                continue
            prev_was_operand = self._ends_head_operand(i)
            i += 1
        return hi, False

    def _looks_like_block_in_expr(self, lb: int, rb: int) -> bool:
        """Determines whether `{ ... }` in expression position is a Block (True) or Display (False)."""
        if lb + 1 >= rb:
            return False
        i = lb + 1
        # Check leading `if` or `for` followed by another item (semicolon-elided control block)
        head = self._skip_annots(i, rb)
        if head < rb and (self._is_kw(head, "if") or self._is_kw(head, "for")):
            end_ctrl = self._skip_ctrl_chain_only(head, rb)
            if end_ctrl is not None and end_ctrl < rb:
                nxt = self.tokens[end_ctrl]
                if nxt.kind == "SEMI":
                    return True
                if (
                    nxt.kind != "COMMA"
                    and not self._is_op(end_ctrl, "->")
                    and not self._is_op(end_ctrl, "<->")
                    and not self._is_expr_continuation_after_ctrl(end_ctrl, rb)
                ):
                    return True
        while i < rb:
            tok = self.tokens[i]
            k = tok.kind
            if k in ("LBRACE", "LPAREN", "LBRACKET", "INTERP_START"):
                i = self._match(i) + 1
                continue
            if k in ("SEMI", "EQ"):
                return True
            if k == "OP" and tok.text == "<-":
                return True
            if k == "KW" and tok.text in ("return", "emit", "while", "until", "break", "initial", "local", "struct", "type", "import", "interface"):
                return True
            i += 1
        return False

    def _looks_like_record_display(self, lb: int, rb: int) -> bool:
        """True iff `{ ... }` is a record display (`{ a: 1, b: }`) rather than a statement block."""
        if lb + 2 >= rb:
            return False
        if self._looks_like_block_in_expr(lb, rb):
            return False
        return self._is_field_label_tok(lb + 1) and self._is_kind(lb + 2, "COLON")

    def _skip_ctrl_chain_only(self, head: int, hi: int) -> int | None:
        """Fast structural skip over a braced `if` chain or `for` header+body, returning index after `}`."""
        if self._is_kw(head, "if"):
            cur = head
            while cur < hi:
                lb, saw_then = self._find_head_body_brace(cur + 1, hi, stop_on_then=True)
                if saw_then or lb >= hi or not self._is_kind(lb, "LBRACE"):
                    return None
                rb = self._match(lb)
                af = rb + 1
                if af < hi and self._is_kw(af, "else"):
                    if af + 1 < hi and self._is_kw(af + 1, "if"):
                        cur = af + 1
                        continue
                    if af + 1 < hi and self._is_kind(af + 1, "LBRACE"):
                        return self._match(af + 1) + 1
                    return None
                return af
            return None
        if self._is_kw(head, "for"):
            body_end = self._skip_for_structure(head, hi)
            return body_end
        return None

    def _scan_for_iter_end(self, start: int, hi: int) -> int:
        """Finds end of a single `for` generator iterable expression (`,` / `where` / body `{` / `;`)."""
        i = start
        nested = 0
        prev_op = False
        while i < hi:
            tk = self.tokens[i]
            k = tk.kind
            if k == "SEMI":
                return i
            if k == "COMMA" and nested == 0:
                return i
            if k == "IDENT" and tk.text == "where" and nested == 0 and prev_op:
                return i
            if k == "IDENT" and tk.text == "then" and prev_op and nested > 0:
                nested -= 1
                prev_op = False
                i += 1
                continue
            if k in ("LPAREN", "LBRACKET", "INTERP_START"):
                i = self._match(i) + 1
                prev_op = True
                continue
            if k == "LBRACE":
                if not prev_op:
                    i = self._match(i) + 1
                    prev_op = True
                    continue
                if nested > 0:
                    af = self._match(i) + 1
                    if af < hi and self._is_kw(af, "else"):
                        if af + 1 < hi and self._is_kw(af + 1, "if"):
                            i = af + 2
                            prev_op = False
                            continue
                        if af + 1 < hi and self._is_kind(af + 1, "LBRACE"):
                            i = self._match(af + 1) + 1
                            nested -= 1
                            prev_op = True
                            continue
                    nested -= 1
                    i = af
                    prev_op = True
                    continue
                return i
            if k == "KW" and tk.text == "if":
                nested += 1
                prev_op = False
                i += 1
                continue
            if k == "KW" and tk.text == "match":
                m_lb, _ = self._find_head_body_brace(i + 1, hi, False)
                if m_lb < hi and self._is_kind(m_lb, "LBRACE"):
                    i = self._match(m_lb) + 1
                    prev_op = True
                    continue
                i += 1
                prev_op = False
                continue
            if k == "KW" and tk.text == "loop":
                j = i + 1
                if j < hi and self._is_kind(j, "IDENT"):
                    j += 1
                if j < hi and self._is_kind(j, "LBRACE"):
                    i = self._match(j) + 1
                    prev_op = True
                    continue
                i += 1
                prev_op = False
                continue
            if k == "KW" and tk.text == "for":
                ef = self._skip_for_structure(i, hi)
                if ef is not None:
                    i = ef
                    prev_op = True
                    continue
                i += 1
                prev_op = False
                continue
            if k == "KW" and tk.text in ("with", "without"):
                i += 1
                if i < hi and self._is_kind(i, "LBRACE"):
                    i = self._match(i) + 1
                    prev_op = True
                    continue
                prev_op = False
                continue
            prev_op = self._ends_head_operand(i)
            i += 1
        return hi

    def _parse_for_parts(
        self, head: int, hi: int
    ) -> tuple[list[tuple[int, int, int, int]], str, tuple[int, int, int] | None, int | None, int] | None:
        """Structurally parses a `for` construct starting at `head`.

        Returns `(generators, where_kind, where_info, body_lb, end_idx)` or `None` if malformed.
        - `generators`: list of `(pat_lo, pat_hi, iter_lo, iter_hi)`
        - `where_kind`: `""` | `"expr"` | `"match_bare"` | `"match_scrut"`
        - `where_info`:
            - `"expr"`: `(expr_lo, expr_hi, -1)`
            - `"match_bare"`: `(arms_lb, arms_rb, -1)`
            - `"match_scrut"`: `(scrut_lo, arms_lb, arms_rb)`
        - `body_lb`: index of body `{` (or `None` for body-less `for ... where match [scrut] { arms }`)
        - `end_idx`: token index immediately after the closing `}` of the `for` construct.
        """
        i = head + 1
        generators: list[tuple[int, int, int, int]] = []
        while i < hi:
            in_pos = i
            while in_pos < hi and not self._is_kw(in_pos, "in"):
                k = self.tokens[in_pos].kind
                if k == "SEMI":
                    return None
                if k in ("LPAREN", "LBRACKET", "LBRACE", "INTERP_START"):
                    in_pos = self._match(in_pos) + 1
                else:
                    in_pos += 1
            if in_pos >= hi:
                return None
            iter_lo = in_pos + 1
            iter_hi = self._scan_for_iter_end(iter_lo, hi)
            if iter_hi >= hi or self._is_kind(iter_hi, "SEMI"):
                return None
            generators.append((i, in_pos, iter_lo, iter_hi))
            i = iter_hi
            if self._is_kind(i, "COMMA"):
                i += 1
                continue
            break

        if not generators:
            return None

        where_kind = ""
        where_info: tuple[int, int, int] | None = None
        if i < hi and self._is_kind(i, "IDENT") and self.tokens[i].text == "where":
            w_start = i + 1
            if w_start < hi and self._is_kw(w_start, "match"):
                j = w_start + 1
                if j < hi and self._is_kind(j, "LBRACE"):
                    m_rb = self._match(j)
                    after_m = m_rb + 1
                    where_kind = "match_bare"
                    where_info = (j, m_rb, -1)
                    if after_m < hi and self._is_kind(after_m, "LBRACE"):
                        return generators, where_kind, where_info, after_m, self._match(after_m) + 1
                    return generators, where_kind, where_info, None, after_m
                m_lb, _ = self._find_head_body_brace(j, hi, False)
                if m_lb >= hi or not self._is_kind(m_lb, "LBRACE"):
                    return None
                m_rb = self._match(m_lb)
                after_m = m_rb + 1
                if after_m < hi and self._is_kind(after_m, "LBRACE"):
                    where_kind = "match_scrut"
                    where_info = (j, m_lb, m_rb)
                    return generators, where_kind, where_info, after_m, self._match(after_m) + 1
                if after_m < hi and self._is_continuation_tok(after_m):
                    # `match scrut { ... } && rest { body }` — part of a larger `where` expression!
                    body_lb, _ = self._find_head_body_brace(w_start, hi, False)
                    if body_lb >= hi or not self._is_kind(body_lb, "LBRACE"):
                        return None
                    where_kind = "expr"
                    where_info = (w_start, body_lb, -1)
                    return generators, where_kind, where_info, body_lb, self._match(body_lb) + 1
                where_kind = "match_scrut"
                where_info = (j, m_lb, m_rb)
                return generators, where_kind, where_info, None, after_m
            body_lb, _ = self._find_head_body_brace(w_start, hi, False)
            if body_lb >= hi or not self._is_kind(body_lb, "LBRACE"):
                return None
            where_kind = "expr"
            where_info = (w_start, body_lb, -1)
            return generators, where_kind, where_info, body_lb, self._match(body_lb) + 1

        if i < hi and self._is_kind(i, "LBRACE"):
            return generators, where_kind, where_info, i, self._match(i) + 1
        return None

    def _skip_for_structure(self, head: int, hi: int) -> int | None:
        """Finds end index (after closing `}`) of a `for` expression/statement."""
        parsed = self._parse_for_parts(head, hi)
        if parsed is None:
            return None
        return parsed[4]

    def _collect_loop_initials(self, lo: int, hi: int) -> tuple[set[str], set[str]]:
        """Scans direct `initial` statements inside a `loop` body `[lo, hi)`.

        Returns `(dot_fields, nondot_fields)`.
        """
        dot_fields: set[str] = set()
        nondot_fields: set[str] = set()
        i = lo
        while i < hi:
            k = self.tokens[i].kind
            if k in ("LBRACE", "LPAREN", "LBRACKET", "INTERP_START"):
                i = self._match(i) + 1
                continue
            if self._is_kw(i, "initial"):
                eq = self._find_shallow_kind(i + 1, hi, "EQ")
                # Check frame boundary `initial w::frames[-2].p = ...` (has `::` before `:` or `=`)
                has_meta = False
                j = i + 1
                while j < eq:
                    if self._is_kind(j, "COLON"):
                        break
                    if self._is_op(j, "::"):
                        has_meta = True
                        break
                    if self.tokens[j].kind in ("LPAREN", "LBRACKET", "LBRACE"):
                        j = self._match(j) + 1
                    else:
                        j += 1
                if not has_meta:
                    j = i + 1
                    while j < eq:
                        if self._is_kind(j, "COLON"):
                            # Skip `: Type` up to `=`
                            break
                        if self._is_kind(j, "LBRACKET"):
                            # `initial .dp[i] = ...`
                            j = self._match(j) + 1
                            continue
                        if self._is_kind(j, "DOT") and j + 1 < eq and self._is_kind(j + 1, "IDENT"):
                            dot_fields.add(self.tokens[j + 1].base)
                            j += 2
                            continue
                        if self._is_kind(j, "IDENT"):
                            nondot_fields.add(self.tokens[j].base)
                            j += 1
                            continue
                        j += 1
                # Advance past `initial ...;`
                semi = self._find_shallow_kind(eq + 1, hi, "SEMI")
                i = semi + 1 if semi < hi else hi
                continue
            i += 1
        return dot_fields, nondot_fields

    def _extract_param_names(
        self, lparen: int, rparen: int, dot_reads: frozenset[str], dot_writes: frozenset[str]
    ) -> set[str]:
        """Extracts bound parameter names from `(Params?)`, scanning default expressions in outer scope."""
        names: set[str] = set()
        i = lparen + 1
        while i < rparen:
            tok = self.tokens[i]
            if tok.kind == "ANNOT":
                i += 1
                if i < rparen and self._is_kind(i, "LPAREN"):
                    i = self._match(i) + 1
                continue
            if tok.kind == "LPAREN":
                sub_end = self._match(i)
                names |= self._extract_param_names(i, sub_end, dot_reads, dot_writes)
                i = sub_end + 1
                # Skip optional `: Type` after tuple param
                if i < rparen and self._is_kind(i, "COLON"):
                    i = self._skip_to_comma_or_end(i + 1, rparen)
                continue
            if tok.kind == "IDENT":
                names.add(tok.base)
                i += 1
                # Skip optional `: Type`
                if i < rparen and self._is_kind(i, "COLON"):
                    i += 1
                    while i < rparen and not self._is_kind(i, "COMMA") and not self._is_kind(i, "EQ"):
                        if self.tokens[i].kind in ("LPAREN", "LBRACKET", "LBRACE"):
                            i = self._match(i) + 1
                        else:
                            i += 1
                # Scan optional default `= expr`
                if i < rparen and self._is_kind(i, "EQ"):
                    end_def = self._skip_to_comma_or_end(i + 1, rparen)
                    self._scan_expr_range(i + 1, end_def, dot_reads, dot_writes)
                    i = end_def
                continue
            i += 1
        return names

    def _skip_to_comma_or_end(self, start: int, hi: int) -> int:
        i = start
        while i < hi:
            k = self.tokens[i].kind
            if k == "COMMA":
                return i
            if k in ("LBRACE", "LPAREN", "LBRACKET", "INTERP_START"):
                i = self._match(i) + 1
            else:
                i += 1
        return hi

    def _extract_pattern_binders(self, lo: int, hi: int) -> set[str]:
        """Extracts all variable names bound by a Zed `Pattern` in `[lo, hi)`."""
        binders: set[str] = set()
        i = lo
        while i < hi:
            tok = self.tokens[i]
            k = tok.kind
            if k in ("ATOM", "WILD_ATOM", "WILD", "NUM", "STRING", "COMMA", "OP", "DOT"):
                i += 1
                continue
            if k == "KW":
                if tok.text == "is":
                    # `(name is TypeUnion)` or `(is TypeUnion)` — skip full TypeUnion without leaking types
                    i += 1
                    if i < hi and self._is_kw(i, "not"):
                        i += 1
                    i = self._skip_type_in_expr(i, hi, frozenset(), frozenset())
                    continue
                # ZED-010 contextual field label `desc: subpat` / `test: subpat` / `emit: subpat`
                if tok.text in CONTEXTUAL_FIELD_KWS and i + 1 < hi and self._is_kind(i + 1, "COLON"):
                    i += 2
                    continue
                i += 1
                continue
            if k in ("LPAREN", "LBRACKET", "LBRACE"):
                close = self._match(i)
                binders |= self._extract_pattern_binders(i + 1, close)
                i = close + 1
                continue
            if k == "IDENT":
                # Constructor path `Point(...)` or `mod.Point(...)`
                if i + 1 < hi and (self._is_kind(i + 1, "LPAREN") or self._is_kind(i + 1, "DOT")):
                    i += 1
                    continue
                # Field label `field: subpat` vs punned `field:` (followed by `,`, `)`, `}`)
                if i + 1 < hi and self._is_kind(i + 1, "COLON"):
                    if i + 2 >= hi or self.tokens[i + 2].kind in ("COMMA", "RPAREN", "RBRACE"):
                        binders.add(tok.base)
                        i += 2
                        continue
                    # Label only — skip `field:` and continue to `subpat`
                    i += 2
                    continue
                # Bare identifier: uppercase starts a type test (not a binder), lowercase/underscore binds
                if tok.text and not ("A" <= tok.text[0] <= "Z"):
                    binders.add(tok.base)
                i += 1
                continue
            i += 1
        return binders

    def _is_lambda_at(self, pos: int, hi: int) -> tuple[bool, int, set[str]]:
        """Checks if `pos` starts a lambda `x -> ...` or `(params) -> ...`.

        Returns `(is_lambda, arrow_idx, param_names)`. Note: default expressions in `(params)` are NOT
        scanned here (caller scans them if `is_lambda` is True).
        """
        if pos >= hi:
            return False, -1, set()
        tok = self.tokens[pos]
        if tok.kind == "IDENT" and not tok.primed and pos + 1 < hi and self._is_op(pos + 1, "->"):
            return True, pos + 1, {tok.base}
        if tok.kind == "WILD" and pos + 1 < hi and self._is_op(pos + 1, "->"):
            return True, pos + 1, set()
        if tok.kind == "LPAREN":
            rp = self._match(pos)
            if rp + 1 < hi and self._is_op(rp + 1, "->"):
                # Validate inside parens looks like a param list (not `(a + b)`)
                if self._looks_like_param_list(pos + 1, rp):
                    return True, rp + 1, set()
        return False, -1, set()

    def _looks_like_param_list(self, lo: int, hi: int) -> bool:
        """Heuristic verifying `tokens[lo:hi]` is a valid parameter list (not an expression)."""
        if lo == hi:
            return True
        i = lo
        expect_param = True
        while i < hi:
            tok = self.tokens[i]
            if expect_param:
                if tok.kind == "ANNOT":
                    i += 1
                    if i < hi and self._is_kind(i, "LPAREN"):
                        i = self._match(i) + 1
                    continue
                if tok.kind == "LPAREN":
                    rp = self._match(i)
                    if not self._looks_like_param_list(i + 1, rp):
                        return False
                    i = rp + 1
                    if i < hi and self._is_kind(i, "COLON"):
                        i = self._skip_to_comma_or_end(i + 1, hi)
                    expect_param = False
                    continue
                if tok.kind in ("IDENT", "WILD") and not tok.primed:
                    i += 1
                    if i < hi and self._is_kind(i, "COLON"):
                        i += 1
                        while i < hi and not self._is_kind(i, "COMMA") and not self._is_kind(i, "EQ"):
                            if self.tokens[i].kind in ("LPAREN", "LBRACKET", "LBRACE"):
                                i = self._match(i) + 1
                            else:
                                i += 1
                    if i < hi and self._is_kind(i, "EQ"):
                        i = self._skip_to_comma_or_end(i + 1, hi)
                    expect_param = False
                    continue
                return False
            else:
                if tok.kind == "COMMA":
                    i += 1
                    expect_param = True
                    continue
                return False
        return True

    def _find_lambda_body_end(self, start: int, hi: int) -> int:
        """Finds end of a non-block lambda body expression."""
        i = start
        while i < hi:
            k = self.tokens[i].kind
            if k in ("COMMA", "SEMI", "RPAREN", "RBRACKET", "RBRACE", "INTERP_END"):
                return i
            if k in ("LBRACE", "LPAREN", "LBRACKET", "INTERP_START"):
                i = self._match(i) + 1
            else:
                i += 1
        return hi

    def _looks_like_fn_or_method_head(self, head: int, hi: int) -> bool:
        """Pure predicate checking whether `tokens[head:hi]` begins a function or method declaration."""
        i = head
        if self._is_kw(i, "local"):
            i += 1
        if i >= hi or not self._is_kind(i, "IDENT"):
            return False
        i += 1
        is_method = False
        if i + 1 < hi and self._is_kind(i, "DOT") and self._is_kind(i + 1, "IDENT"):
            is_method = True
            i += 2
        if i < hi and self._is_kind(i, "LPAREN"):
            i = self._match(i) + 1
        elif not is_method:
            return False
        if i < hi and self._is_op(i, "->"):
            i = self._skip_return_type(i + 1, hi, frozenset(), frozenset())
        return i < hi and (self._is_kind(i, "LBRACE") or self._is_kind(i, "EQ"))

    def _needs_continuation_guard(
        self,
        nxt_idx: int,
        hi: int,
        dot_reads: frozenset[str],
        dot_writes: frozenset[str],
        is_annotated: bool = False,
    ) -> bool:
        """True iff stripping `;` before `tokens[nxt_idx]` would cause the parser to continue the preceding
        non-bound `if`/`for` via `(`, `[`, `-`, `+`, `..`/`..=`/`..<`, `not`, or a non-binding leading-`.`
        expression (including after `.acc` / `.acc'` / `.st.field*.m(...)` dotting, and annotated
        `@annot if`/`for` before `.xs*.m(...)`)."""
        if nxt_idx >= hi:
            return False
        nxt = self.tokens[nxt_idx]
        if (
            nxt.kind == "LBRACKET"
            or (nxt.kind == "OP" and nxt.text in ("-", "+", "..", "..=", "..<"))
            or (nxt.kind == "KW" and nxt.text == "not")
        ):
            return True
        if nxt.kind == "LPAREN":
            end_i, _ = self._find_stmt_end_semi(nxt_idx, hi)
            return self._find_binding_eq(nxt_idx, end_i) < 0
        if nxt.kind == "DOT":
            if (
                is_annotated
                and nxt_idx + 2 < hi
                and self._is_kind(nxt_idx + 1, "IDENT")
                and self._is_op(nxt_idx + 2, "*.")
            ):
                return True
            return not self._looks_like_dot_or_destruct_stmt(nxt_idx, hi)
        if nxt.kind == "IDENT":
            end_i, _ = self._find_stmt_end_semi(nxt_idx, hi)
            if self._find_binding_eq(nxt_idx, end_i) >= 0:
                return False
            if nxt.primed:
                return nxt.base in dot_writes
            if nxt.base not in dot_reads:
                return False
            if nxt_idx + 1 < hi and (
                self._is_kind(nxt_idx + 1, "COLON")
                or self._is_op(nxt_idx + 1, "->")
                or (not is_annotated and self._is_op(nxt_idx + 1, "*."))
            ):
                return False
            if self._looks_like_fn_or_method_head(nxt_idx, hi):
                return False
            return True
        return False

    def _record_semi_strip(
        self,
        semi_idx: int,
        hi: int,
        dot_reads: frozenset[str],
        dot_writes: frozenset[str],
        is_annotated: bool = False,
    ) -> None:
        """Strips forbidden trailing `;` at `semi_idx`, inserting a clean `_ = ();` separator guard whenever
        the next item would otherwise be parsed as an expression continuation (`(`, `[`, `-`, or `.expr`)."""
        tok = self.tokens[semi_idx]
        self._add_edit(tok.start, tok.end, "", "semi_strip")
        nxt_idx = semi_idx + 1
        while nxt_idx < hi and self._is_kind(nxt_idx, "SEMI"):
            nxt_idx += 1
        if not self._needs_continuation_guard(nxt_idx, hi, dot_reads, dot_writes, is_annotated=is_annotated):
            return
        nxt = self.tokens[nxt_idx]
        guard_text = "_ = (); "
        if self.src:
            nl = self.src.rfind("\n", 0, nxt.start)
            if nl >= tok.end:
                indent = self.src[nl + 1 : nxt.start]
                if all(ch in " \t" for ch in indent):
                    eol = "\r\n" if (nl > 0 and self.src[nl - 1] == "\r") else "\n"
                    guard_text = f"_ = ();{eol}{indent}"
        self._add_edit(nxt.start, nxt.start, guard_text, "cont_guard")

    def _block_is_effect_only(self, lo: int, hi: int) -> bool:
        """Reports whether block `[lo, hi)` is effect-only (`#void` / `tail == #none`) prior to codemod."""
        key = (lo, hi)
        cached = self._effect_only_cache.get(key)
        if cached is not None:
            return cached
        pos = lo
        last_effect_only = True
        while pos < hi:
            if self._is_kind(pos, "SEMI"):
                pos += 1
                continue
            head = self._skip_annots(pos, hi)
            if head >= hi:
                break
            tok = self.tokens[head]
            if self._is_kw(head, "import") or self._is_kw(head, "type"):
                end_i, has_semi = self._find_stmt_end_semi(head, hi)
                last_effect_only = True
                pos = end_i + 1 if has_semi else end_i
                continue
            eff = head + 1 if self._is_kw(head, "local") else head
            if eff < hi and (self._is_kw(eff, "type") or self._is_kw(eff, "import")):
                end_i, has_semi = self._find_stmt_end_semi(head, hi)
                last_effect_only = True
                pos = end_i + 1 if has_semi else end_i
                continue
            if eff < hi and (
                self._is_kw(eff, "struct") or self._is_kw(eff, "interface") or self._is_kw(eff, "proof")
            ):
                lb = self._find_shallow_kind(eff + 1, hi, "LBRACE")
                last_effect_only = True
                pos = self._match(lb) + 1 if (lb < hi and self._is_kind(lb, "LBRACE")) else hi
                continue
            if eff < hi and self._is_kw(eff, "law"):
                end_i, has_semi = self._find_stmt_end_semi(head, hi)
                last_effect_only = True
                pos = end_i + 1 if has_semi else end_i
                continue
            if self._looks_like_fn_or_method_head(head, hi):
                j = eff + 1
                if j + 1 < hi and self._is_kind(j, "DOT") and self._is_kind(j + 1, "IDENT"):
                    j += 2
                if j < hi and self._is_kind(j, "LPAREN"):
                    j = self._match(j) + 1
                if j < hi and self._is_op(j, "->"):
                    j = self._skip_return_type(j + 1, hi, frozenset(), frozenset())
                last_effect_only = True
                if j < hi and self._is_kind(j, "LBRACE"):
                    pos = self._match(j) + 1
                    while pos < hi and (self._is_kw(pos, "test") or self._is_kw(pos, "proof")):
                        tlb = self._find_shallow_kind(pos + 1, hi, "LBRACE")
                        if tlb >= hi or not self._is_kind(tlb, "LBRACE"):
                            break
                        pos = self._match(tlb) + 1
                    continue
                end_i, has_semi = self._find_stmt_end_semi(j, hi)
                pos = end_i + 1 if has_semi else end_i
                continue
            if tok.kind == "KW" and tok.text in ("initial", "while", "until", "return", "emit", "break"):
                end_i, has_semi = self._find_stmt_end_semi(head, hi)
                last_effect_only = True
                pos = end_i + 1 if has_semi else end_i
                continue
            if self._is_kw(head, "if"):
                end_peek = self._skip_ctrl_chain_only(head, hi)
                if end_peek is not None and not (end_peek < hi and self._is_expr_continuation_after_ctrl(end_peek, hi)):
                    has_s = end_peek < hi and self._is_kind(end_peek, "SEMI")
                    if has_s:
                        last_effect_only = True
                        pos = end_peek + 1
                    else:
                        # Check if all branches of this bare `if` chain are effect-only (or one-armed)
                        br_has_else, br_blocks = self._collect_if_chain_blocks(head, hi)
                        last_effect_only = (not br_has_else) or all(
                            self._block_is_effect_only(bl + 1, br) for bl, br in br_blocks
                        )
                        pos = end_peek
                    continue
            if self._is_kw(head, "for"):
                end_peek = self._skip_for_structure(head, hi)
                if end_peek is not None and not (end_peek < hi and self._is_expr_continuation_after_ctrl(end_peek, hi)):
                    has_s = end_peek < hi and self._is_kind(end_peek, "SEMI")
                    last_effect_only = has_s
                    pos = end_peek + 1 if has_s else end_peek
                    continue
            end_i, has_semi = self._find_stmt_end_semi(head, hi)
            last_effect_only = has_semi
            pos = end_i + 1 if has_semi else end_i
        self._effect_only_cache[key] = last_effect_only
        return last_effect_only

    def _collect_if_chain_blocks(self, head: int, hi: int) -> tuple[bool, list[tuple[int, int]]]:
        """Collects `(has_else, [(lb, rb), ...])` for every branch block of a braced `if` chain."""
        has_else = False
        blocks: list[tuple[int, int]] = []
        cur = head
        while cur < hi:
            plb, psaw = self._find_head_body_brace(cur + 1, hi, stop_on_then=True)
            if psaw or plb >= hi or not self._is_kind(plb, "LBRACE"):
                break
            prb = self._match(plb)
            blocks.append((plb, prb))
            paf = prb + 1
            if paf < hi and self._is_kw(paf, "else"):
                has_else = True
                if paf + 1 < hi and self._is_kw(paf + 1, "if"):
                    cur = paf + 1
                    continue
                if paf + 1 < hi and self._is_kind(paf + 1, "LBRACE"):
                    erb = self._match(paf + 1)
                    blocks.append((paf + 1, erb))
                break
            break
        return has_else, blocks

    def _scan_braced_if(
        self,
        head: int,
        hi: int,
        dot_reads: frozenset[str],
        dot_writes: frozenset[str],
        is_nonbound_stmt: bool,
        is_annotated: bool = False,
    ) -> tuple[bool, int]:
        """Scans an `if` chain starting at `head`.

        Returns `(was_braced_if, next_pos)`. Strips trailing `;` iff `is_nonbound_stmt` and braced.
        """
        lb0, saw_then = self._find_head_body_brace(head + 1, hi, stop_on_then=True)
        if saw_then or lb0 >= hi or not self._is_kind(lb0, "LBRACE"):
            return False, head
        # Pre-check whether this `if` chain has an `else` branch so:
        # 1. Bare Form-2 `loop` tails inside multi-branch `if`/`else` keep `blk.tail == #none`.
        # 2. One-armed `if` or effect-only `if`/`else` chains guard trailing `;`-stripped `for`
        #    statements with `_ = ();` so they never turn a `#void` branch into `[T]`.
        has_else, chain_blocks = self._collect_if_chain_blocks(head, hi)
        guard_for = self.has_for and (
            (not has_else)
            or any(self._block_is_effect_only(bl + 1, br) for bl, br in chain_blocks)
        )
        cur = head
        while cur < hi:
            lb, saw_t = self._find_head_body_brace(cur + 1, hi, stop_on_then=True)
            if saw_t or lb >= hi or not self._is_kind(lb, "LBRACE"):
                return False, cur
            # Scan condition expression
            self._scan_expr_range(cur + 1, lb, dot_reads, dot_writes)
            rb = self._match(lb)
            # Scan `then` block
            self._scan_block(
                lb + 1,
                rb,
                dot_reads,
                dot_writes,
                is_unit=False,
                nested_in_loop=bool(dot_writes),
                preserve_tail_loop_no_tail=has_else,
                guard_tail_for=guard_for,
            )
            af = rb + 1
            if af < hi and self._is_kw(af, "else"):
                if af + 1 < hi and self._is_kw(af + 1, "if"):
                    cur = af + 1
                    continue
                if af + 1 < hi and self._is_kind(af + 1, "LBRACE"):
                    erb = self._match(af + 1)
                    self._scan_block(
                        af + 2,
                        erb,
                        dot_reads,
                        dot_writes,
                        is_unit=False,
                        nested_in_loop=bool(dot_writes),
                        preserve_tail_loop_no_tail=has_else,
                        guard_tail_for=guard_for,
                    )
                    af = erb + 1
                    break
            break
        if is_nonbound_stmt and af < hi and self._is_kind(af, "SEMI"):
            self._record_semi_strip(af, hi, dot_reads, dot_writes, is_annotated=is_annotated)
            return True, af + 1
        return True, af

    def _scan_for(
        self,
        head: int,
        hi: int,
        dot_reads: frozenset[str],
        dot_writes: frozenset[str],
        is_nonbound_stmt: bool,
        is_annotated: bool = False,
    ) -> tuple[bool, int]:
        """Scans `for Generator (, Generator)* [where ...] Block` starting at `head`."""
        parsed = self._parse_for_parts(head, hi)
        if parsed is None:
            return False, head
        generators, where_kind, where_info, body_lb, end_idx = parsed
        cur_reads = set(dot_reads)
        # Generator binders shadow reads only; primed writes still target outer loop state.
        cur_writes = dot_writes
        for pat_lo, pat_hi, iter_lo, iter_hi in generators:
            # Scan iterable expression BEFORE adding generator binders to shadow set!
            self._scan_expr_range(iter_lo, iter_hi, frozenset(cur_reads), cur_writes)
            cur_reads -= self._extract_pattern_binders(pat_lo, pat_hi)

        inner_r = frozenset(cur_reads)
        inner_w = cur_writes
        if where_kind == "expr" and where_info is not None:
            self._scan_expr_range(where_info[0], where_info[1], inner_r, inner_w)
        elif where_kind == "match_bare" and where_info is not None:
            self._scan_match_arms(where_info[0] + 1, where_info[1], inner_r, inner_w)
        elif where_kind == "match_scrut" and where_info is not None:
            self._scan_expr_range(where_info[0], where_info[1], inner_r, inner_w)
            self._scan_match_arms(where_info[1] + 1, where_info[2], inner_r, inner_w)

        if body_lb is not None:
            rb = self._match(body_lb)
            self._scan_block(body_lb + 1, rb, inner_r, inner_w, is_unit=False, nested_in_loop=bool(inner_w))

        if is_nonbound_stmt and end_idx < hi and self._is_kind(end_idx, "SEMI"):
            self._record_semi_strip(end_idx, hi, dot_reads, dot_writes, is_annotated=is_annotated)
            return True, end_idx + 1
        return True, end_idx

    def _loop_body_tail_info(self, lo: int, hi: int) -> tuple[bool, int, int]:
        """Inspects direct statements of a `loop` body `[lo, hi)` without emitting edits.

        Returns `(has_tail_ctrl_or_expr, last_ctrl_head, last_ctrl_close)` where:
        - `has_tail_ctrl_or_expr` is True iff the last non-empty statement is a non-bound braced `if`/`for`
          (whose trailing `;` will be stripped, becoming `blk.tail`) or a bare tail expression without `;`.
        - `last_ctrl_head` / `last_ctrl_close` are the token indices of that final non-bound `if`/`for`
          (or `-1, -1` if the last item is not a non-bound braced `if`/`for`).
        """
        pos = lo
        last_was_tail = False
        last_ctrl_head = -1
        last_ctrl_close = -1
        while pos < hi:
            if self._is_kind(pos, "SEMI"):
                pos += 1
                continue
            head = self._skip_annots(pos, hi)
            if head >= hi:
                break
            tok = self.tokens[head]
            if self._is_kw(head, "import") or self._is_kw(head, "type"):
                end_i, has_semi = self._find_stmt_end_semi(head, hi)
                last_was_tail = False
                last_ctrl_head = -1
                last_ctrl_close = -1
                pos = end_i + 1 if has_semi else end_i
                continue
            eff = head + 1 if self._is_kw(head, "local") else head
            if eff < hi and (self._is_kw(eff, "type") or self._is_kw(eff, "import")):
                end_i, has_semi = self._find_stmt_end_semi(head, hi)
                last_was_tail = False
                last_ctrl_head = -1
                last_ctrl_close = -1
                pos = end_i + 1 if has_semi else end_i
                continue
            if eff < hi and (self._is_kw(eff, "struct") or self._is_kw(eff, "interface") or self._is_kw(eff, "proof")):
                lb = self._find_shallow_kind(eff + 1, hi, "LBRACE")
                last_was_tail = False
                last_ctrl_head = -1
                last_ctrl_close = -1
                pos = self._match(lb) + 1 if (lb < hi and self._is_kind(lb, "LBRACE")) else hi
                continue
            if eff < hi and self._is_kw(eff, "law"):
                end_i, has_semi = self._find_stmt_end_semi(head, hi)
                last_was_tail = False
                last_ctrl_head = -1
                last_ctrl_close = -1
                pos = end_i + 1 if has_semi else end_i
                continue
            if self._looks_like_fn_or_method_head(head, hi):
                # Advance past nested function body
                j = eff + 1
                if j + 1 < hi and self._is_kind(j, "DOT") and self._is_kind(j + 1, "IDENT"):
                    j += 2
                if j < hi and self._is_kind(j, "LPAREN"):
                    j = self._match(j) + 1
                if j < hi and self._is_op(j, "->"):
                    j = self._skip_return_type(j + 1, hi, frozenset(), frozenset())
                last_was_tail = False
                last_ctrl_head = -1
                last_ctrl_close = -1
                if j < hi and self._is_kind(j, "LBRACE"):
                    pos = self._match(j) + 1
                    while pos < hi and (self._is_kw(pos, "test") or self._is_kw(pos, "proof")):
                        tlb = self._find_shallow_kind(pos + 1, hi, "LBRACE")
                        if tlb >= hi or not self._is_kind(tlb, "LBRACE"):
                            break
                        pos = self._match(tlb) + 1
                    continue
                end_i, has_semi = self._find_stmt_end_semi(j, hi)
                pos = end_i + 1 if has_semi else end_i
                continue
            if tok.kind == "KW" and tok.text in ("initial", "while", "until", "return", "emit", "break"):
                end_i, has_semi = self._find_stmt_end_semi(head, hi)
                last_was_tail = False
                last_ctrl_head = -1
                last_ctrl_close = -1
                pos = end_i + 1 if has_semi else end_i
                continue
            if self._is_kw(head, "if"):
                end_peek = self._skip_ctrl_chain_only(head, hi)
                if end_peek is not None and not (end_peek < hi and self._is_expr_continuation_after_ctrl(end_peek, hi)):
                    last_was_tail = True
                    last_ctrl_head = pos
                    last_ctrl_close = end_peek - 1
                    pos = end_peek + 1 if (end_peek < hi and self._is_kind(end_peek, "SEMI")) else end_peek
                    continue
            if self._is_kw(head, "for"):
                end_peek = self._skip_for_structure(head, hi)
                if end_peek is not None and not (end_peek < hi and self._is_expr_continuation_after_ctrl(end_peek, hi)):
                    last_was_tail = True
                    last_ctrl_head = pos
                    last_ctrl_close = end_peek - 1
                    pos = end_peek + 1 if (end_peek < hi and self._is_kind(end_peek, "SEMI")) else end_peek
                    continue
            end_i, has_semi = self._find_stmt_end_semi(head, hi)
            last_was_tail = not has_semi
            last_ctrl_head = -1
            last_ctrl_close = -1
            pos = end_i + 1 if has_semi else end_i
        return last_was_tail, last_ctrl_head, last_ctrl_close

    def _emit_tail_guard(
        self, rb: int, last_ctrl_head: int, last_ctrl_close: int, tag: str = "loop_tail_guard"
    ) -> None:
        """Inserts `_ = ();` after a block's final non-bound `if`/`for` statement so the block
        keeps `tail == #none` (`s5_div_check_ty`, `check_ret_infer`, one-armed `if`, Form-2 block)."""
        rb_tok = self.tokens[rb]
        head_tok = self.tokens[last_ctrl_head]
        last_tok_end = self.tokens[rb - 1].end if rb > 0 else self.tokens[last_ctrl_close].end
        if self.src:
            nl_rb = self.src.rfind("\n", 0, rb_tok.start)
            if nl_rb >= last_tok_end:
                eol = "\r\n" if (nl_rb > 0 and self.src[nl_rb - 1] == "\r") else "\n"
                nl_head = self.src.rfind("\n", 0, head_tok.start)
                indent = self.src[nl_head + 1 : head_tok.start]
                if not all(ch in " \t" for ch in indent):
                    rb_indent = self.src[nl_rb + 1 : rb_tok.start]
                    indent = (rb_indent + "    ") if all(ch in " \t" for ch in rb_indent) else "    "
                self._add_edit(nl_rb + 1, nl_rb + 1, f"{indent}_ = ();{eol}", tag)
                return
        self._add_edit(rb_tok.start, rb_tok.start, " _ = (); ", tag)

    def _emit_loop_tail_guard(self, rb: int, last_ctrl_head: int, last_ctrl_close: int) -> None:
        """Inserts `_ = ();` after a Form-2 `loop`'s final non-bound `if`/`for` statement."""
        self._emit_tail_guard(rb, last_ctrl_head, last_ctrl_close, tag="loop_tail_guard")

    def _range_uses_var_field_as_divisor(self, var_name: str, lo: int, hi: int) -> bool:
        """True iff `[lo, hi)` divides (`/`, `div`, `mod`) by `var_name.<field>`."""
        i = lo
        while i < hi:
            tk = self.tokens[i]
            if (tk.kind == "OP" and tk.text == "/") or (tk.kind == "KW" and tk.text in ("div", "mod")):
                j = i + 1
                while j < hi and (
                    self.tokens[j].kind == "LPAREN"
                    or (self.tokens[j].kind == "OP" and self.tokens[j].text == "-")
                ):
                    j += 1
                if (
                    j + 2 < hi
                    and self.tokens[j].kind == "IDENT"
                    and self.tokens[j].text == var_name
                    and self.tokens[j + 1].kind == "DOT"
                    and self.tokens[j + 2].kind == "IDENT"
                ):
                    return True
            i += 1
        return False

    def _scan_loop(
        self,
        head: int,
        hi: int,
        dot_reads: frozenset[str],
        dot_writes: frozenset[str],
        preserve_form2_no_tail: bool = False,
    ) -> int:
        """Scans `loop [idx] { ... }` starting at `head`, returning index after `}`."""
        i = head + 1
        idx_set: set[str] = set()
        if i < hi and self._is_kind(i, "IDENT"):
            idx_set.add(self.tokens[i].base)
            i += 1
        if i >= hi or not self._is_kind(i, "LBRACE"):
            return i
        rb = self._match(i)
        loop_dots, loop_nondots = self._collect_loop_initials(i + 1, rb)
        self.stats.initial_dot_fields += len(loop_dots)
        inner_r = (dot_reads - loop_nondots - idx_set) | loop_dots
        inner_w = (dot_writes - loop_nondots) | loop_dots
        has_tail_ctrl, last_ctrl_head, last_ctrl_close = self._loop_body_tail_info(i + 1, rb)
        need_tail_guard = (
            (preserve_form2_no_tail or self.in_unannot_fn) and bool(loop_dots) and last_ctrl_head >= 0
        )
        self._scan_block(
            i + 1,
            rb,
            inner_r,
            inner_w,
            is_unit=False,
            outer_for_initial=(dot_reads, dot_writes),
            unwrap_primed_tuples=(has_tail_ctrl and not need_tail_guard),
        )
        if need_tail_guard:
            self._emit_loop_tail_guard(rb, last_ctrl_head, last_ctrl_close)
        return rb + 1

    def _scan_match(self, head: int, hi: int, dot_reads: frozenset[str], dot_writes: frozenset[str]) -> int:
        """Scans `match scrut { arms }` starting at `head`, returning index after `}`."""
        lb, _ = self._find_head_body_brace(head + 1, hi, False)
        if lb >= hi or not self._is_kind(lb, "LBRACE"):
            return head + 1
        self._scan_expr_range(head + 1, lb, dot_reads, dot_writes)
        rb = self._match(lb)
        self._scan_match_arms(lb + 1, rb, dot_reads, dot_writes)
        return rb + 1

    def _scan_match_arms(self, lo: int, hi: int, dot_reads: frozenset[str], dot_writes: frozenset[str]) -> None:
        """Scans comma-separated match arms `pat [where guard] -> body` inside `[lo, hi)`."""
        # Pre-scan arm bodies to detect whether any arm is an effect-only block (`{}` or `;`-ended),
        # so sibling arm blocks ending in `;`-stripped `for` preserve `#void` (`branch type mismatch`).
        arms_info: list[tuple[int, int, int, int, int]] = []
        any_effect_arm = False
        i = lo
        while i < hi:
            arrow = i
            where_pos = -1
            while arrow < hi and not self._is_op(arrow, "->"):
                k = self.tokens[arrow].kind
                if k in ("LBRACE", "LPAREN", "LBRACKET", "INTERP_START"):
                    arrow = self._match(arrow) + 1
                elif k == "IDENT" and self.tokens[arrow].text == "where" and where_pos < 0:
                    where_pos = arrow
                    arrow += 1
                else:
                    arrow += 1
            if arrow >= hi:
                break
            body_start = arrow + 1
            if body_start < hi and self._is_kind(body_start, "LBRACE"):
                rb = self._match(body_start)
                if self.has_for and not any_effect_arm and not self._looks_like_record_display(body_start, rb):
                    if self._block_is_effect_only(body_start + 1, rb):
                        any_effect_arm = True
                next_i = rb + 1
                if next_i < hi and self._is_kind(next_i, "COMMA"):
                    next_i += 1
                arms_info.append((i, where_pos, arrow, body_start, rb))
                i = next_i
            else:
                body_end = self._skip_to_comma_or_end(body_start, hi)
                arms_info.append((i, where_pos, arrow, body_start, -1 - body_end))
                i = body_end + 1 if body_end < hi else hi

        for pat_lo, where_pos, arrow, body_start, body_end_enc in arms_info:
            pat_end = where_pos if where_pos >= 0 else arrow
            binders = self._extract_pattern_binders(pat_lo, pat_end)
            # Pattern binders shadow reads only; primed writes still target outer loop state.
            arm_r = dot_reads - binders
            arm_w = dot_writes
            if where_pos >= 0:
                self._scan_expr_range(where_pos + 1, arrow, arm_r, arm_w)
            if body_end_enc >= 0:
                rb = body_end_enc
                if self._looks_like_record_display(body_start, rb):
                    self._scan_display(body_start, rb, arm_r, arm_w)
                else:
                    self._scan_block(
                        body_start + 1,
                        rb,
                        arm_r,
                        arm_w,
                        is_unit=False,
                        nested_in_loop=bool(arm_w),
                        guard_tail_for=any_effect_arm,
                    )
            else:
                body_end = -1 - body_end_enc
                self._scan_expr_range(body_start, body_end, arm_r, arm_w)

    def _scan_with_update(self, lb: int, rb: int, dot_reads: frozenset[str], dot_writes: frozenset[str]) -> None:
        """Scans `with { field = expr, punned, punned:, a[k] = expr }` without dotting field names."""
        i = lb + 1
        while i < rb:
            item_end = self._skip_to_comma_or_end(i, rb)
            if i < item_end:
                eq = self._find_shallow_kind(i, item_end, "EQ")
                if eq < item_end:
                    # `KeyPath = expr`: scan only `[idx]` inside KeyPath, then scan `expr`
                    j = i
                    while j < eq:
                        if self._is_kind(j, "LBRACKET"):
                            br = self._match(j)
                            self._scan_expr_range(j + 1, br, dot_reads, dot_writes)
                            j = br + 1
                        else:
                            j += 1
                    self._scan_expr_range(eq + 1, item_end, dot_reads, dot_writes)
                else:
                    # Punned `with { acc }` or `with { acc: }` vs FacetCall `with { bits(8) }`
                    is_pun_bare = i + 1 == item_end
                    is_pun_colon = i + 2 == item_end and self._is_kind(i + 1, "COLON")
                    if (
                        self._is_kind(i, "IDENT")
                        and not self.tokens[i].primed
                        and self.tokens[i].base in dot_reads
                        and (is_pun_bare or is_pun_colon)
                    ):
                        if is_pun_bare:
                            # `with { acc }` -> `with { acc = .acc }`
                            tok = self.tokens[i]
                            self._add_edit(tok.end, tok.end, f" = .{tok.text}", "dot_unpun")
                        else:
                            # `with { acc: }` -> `with { acc = .acc }`
                            ctok = self.tokens[i + 1]
                            self._add_edit(ctok.start, ctok.end, f" = .{self.tokens[i].text}", "dot_unpun")
                    elif self._is_kind(i, "IDENT") and i + 1 < item_end and self._is_kind(i + 1, "LPAREN"):
                        # FacetCall `with { bits(8) }` / `with { acc(x) }`: never dot facet name
                        rp = self._match(i + 1)
                        self._scan_call_args(i + 1, rp, dot_reads, dot_writes)
                    else:
                        self._scan_expr_range(i, item_end, dot_reads, dot_writes)
            i = item_end + 1 if item_end < rb else rb

    def _scan_display(self, lb: int, rb: int, dot_reads: frozenset[str], dot_writes: frozenset[str]) -> None:
        """Scans a Display `{ k: v, pun:, ... }` or `{ k -> v }` or `{ a, b }`."""
        i = lb + 1
        while i < rb:
            entry_end = self._skip_to_comma_or_end(i, rb)
            if i < entry_end:
                # Record entry `name: expr` or punned `name:` (including ZED-010 contextual labels)
                if (
                    self._is_field_label_tok(i)
                    and i + 1 < entry_end
                    and self._is_kind(i + 1, "COLON")
                ):
                    if i + 2 == entry_end:
                        # Punned `{ acc: }` -> `{ acc: .acc }` when `acc` is an active loop dot-field
                        if self._is_kind(i, "IDENT") and self.tokens[i].base in dot_reads:
                            ctok = self.tokens[i + 1]
                            self._add_edit(ctok.end, ctok.end, f" .{self.tokens[i].text}", "dot_unpun")
                    else:
                        self._scan_expr_range(i + 2, entry_end, dot_reads, dot_writes)
                else:
                    # Map entry `k -> v` / `k <-> v` or set element `e`
                    # Scan map key & value separately so `k -> v` is NOT mistaken for a lambda!
                    sep = -1
                    j = i
                    while j < entry_end:
                        if self._is_op(j, "->") or self._is_op(j, "<->"):
                            sep = j
                            break
                        if self.tokens[j].kind in ("LBRACE", "LPAREN", "LBRACKET", "INTERP_START"):
                            j = self._match(j) + 1
                        else:
                            j += 1
                    if sep >= 0:
                        self._scan_expr_range(i, sep, dot_reads, dot_writes)
                        self._scan_expr_range(sep + 1, entry_end, dot_reads, dot_writes)
                    else:
                        self._scan_expr_range(i, entry_end, dot_reads, dot_writes)
            i = entry_end + 1 if entry_end < rb else rb

    def _scan_call_args(self, lp: int, rp: int, dot_reads: frozenset[str], dot_writes: frozenset[str]) -> None:
        """Scans argument list `(arg1, name: val, pun:, ...)` preserving named labels and un-punning dot-fields."""
        i = lp + 1
        while i < rp:
            arg_end = self._skip_to_comma_or_end(i, rp)
            if i < arg_end:
                # Named arg `(name | else | desc | test | emit) ':' Expr?`
                if (
                    self._is_field_label_tok(i, allow_else=True)
                    and i + 1 < arg_end
                    and self._is_kind(i + 1, "COLON")
                ):
                    if i + 2 == arg_end:
                        # Punned named arg `Foo(acc:)` -> `Foo(acc: .acc)` if `acc` is active dot-field
                        if self._is_kind(i, "IDENT") and self.tokens[i].base in dot_reads:
                            ctok = self.tokens[i + 1]
                            self._add_edit(ctok.end, ctok.end, f" .{self.tokens[i].text}", "dot_unpun")
                    else:
                        self._scan_expr_range(i + 2, arg_end, dot_reads, dot_writes)
                else:
                    self._scan_expr_range(i, arg_end, dot_reads, dot_writes)
            i = arg_end + 1 if arg_end < rp else rp

    def _looks_like_else_arm_at(self, pos: int, hi: int) -> tuple[bool, int]:
        """Checks if `tokens[pos:hi]` starts with a valid `ElsePat '->'` (`#a`, `#a(...)`, `#_`, `_`, `(#a|#b)`).

        Returns `(is_else_arm, arrow_idx)`.
        """
        if pos >= hi:
            return False, -1
        tk = self.tokens[pos]
        if tk.kind == "ATOM":
            j = pos + 1
            if j < hi and self._is_kind(j, "LPAREN"):
                j = self._match(j) + 1
            if j < hi and self._is_op(j, "->"):
                return True, j
            return False, -1
        if tk.kind in ("WILD_ATOM", "WILD"):
            if pos + 1 < hi and self._is_op(pos + 1, "->"):
                return True, pos + 1
            return False, -1
        if tk.kind == "LPAREN":
            rp = self._match(pos)
            if rp + 1 < hi and self._is_op(rp + 1, "->") and pos + 1 < rp:
                inner_k = self.tokens[pos + 1].kind
                if inner_k in ("ATOM", "WILD_ATOM", "WILD"):
                    return True, rp + 1
        return False, -1

    def _scan_else_tail(self, else_pos: int, hi: int, dot_reads: frozenset[str], dot_writes: frozenset[str]) -> int:
        """Scans `else { P -> body, ... }` or `else P -> body (, P -> body)*` starting at `else_pos`."""
        i = else_pos + 1
        if i < hi and self._is_kind(i, "LBRACE"):
            rb = self._match(i)
            self._scan_match_arms(i + 1, rb, dot_reads, dot_writes)
            return rb + 1
        # Unbraced `else P1 -> body1 (, P2 -> body2)*` — stop at `,` unless next token is a valid `ElsePat '->'`!
        while i < hi:
            ok_arm, arrow = self._looks_like_else_arm_at(i, hi)
            if not ok_arm:
                return i
            binders = self._extract_pattern_binders(i, arrow)
            # Pattern binders shadow reads only; primed writes still target outer loop state.
            arm_r = dot_reads - binders
            arm_w = dot_writes
            bstart = arrow + 1
            if bstart < hi and self._is_kind(bstart, "LBRACE"):
                rb = self._match(bstart)
                if self._looks_like_record_display(bstart, rb):
                    self._scan_display(bstart, rb, arm_r, arm_w)
                else:
                    self._scan_block(bstart + 1, rb, arm_r, arm_w, is_unit=False, nested_in_loop=bool(arm_w))
                i = rb + 1
            else:
                bend = self._skip_to_comma_or_end(bstart, hi)
                self._scan_expr_range(bstart, bend, arm_r, arm_w)
                i = bend
            if i < hi and self._is_kind(i, "COMMA"):
                nxt_ok, _ = self._looks_like_else_arm_at(i + 1, hi)
                if nxt_ok:
                    i += 1
                    continue
                return i
            return i
        return hi

    def _scan_out_pattern(
        self, lo: int, hi: int, dot_reads: frozenset[str], dot_writes: frozenset[str]
    ) -> None:
        """Scans `OutPattern` (`Level ('->' Level)+`) inside `into (...)`, splitting on shallow `->`."""
        i = lo
        while i < hi:
            sep = i
            while sep < hi and not self._is_op(sep, "->"):
                if self.tokens[sep].kind in ("LBRACE", "LPAREN", "LBRACKET", "INTERP_START"):
                    sep = self._match(sep) + 1
                else:
                    sep += 1
            self._scan_expr_range(i, sep, dot_reads, dot_writes)
            i = sep + 1 if sep < hi else hi

    def _scan_expr_range(self, lo: int, hi: int, dot_reads: frozenset[str], dot_writes: frozenset[str]) -> None:
        """Scans expression tokens `[lo, hi)` under active `(dot_reads, dot_writes)`."""
        i = lo
        while i < hi:
            tok = self.tokens[i]
            k = tok.kind
            # Skip annotations
            if k == "ANNOT":
                i += 1
                if i < hi and self._is_kind(i, "LPAREN"):
                    rp = self._match(i)
                    self._scan_call_args(i, rp, dot_reads, dot_writes)
                    i = rp + 1
                continue
            # Lambda check (before consuming IDENT or LPAREN)
            is_lam, arrow_idx, single_params = self._is_lambda_at(i, hi)
            if is_lam:
                if k == "LPAREN":
                    rp = self._match(i)
                    lam_params = self._extract_param_names(i, rp, dot_reads, dot_writes)
                else:
                    lam_params = single_params
                lam_r = dot_reads - lam_params
                lam_w = dot_writes
                bstart = arrow_idx + 1
                if bstart < hi and self._is_kind(bstart, "LBRACE"):
                    rb = self._match(bstart)
                    if self._looks_like_record_display(bstart, rb):
                        self._scan_display(bstart, rb, lam_r, lam_w)
                    else:
                        self._scan_block(bstart + 1, rb, lam_r, lam_w, is_unit=False, nested_in_loop=bool(lam_w))
                    i = rb + 1
                else:
                    bend = self._find_lambda_body_end(bstart, hi)
                    self._scan_expr_range(bstart, bend, lam_r, lam_w)
                    i = bend
                continue
            # Keywords with structure
            if k == "KW":
                w = tok.text
                if w == "if":
                    was_br, nxt = self._scan_braced_if(i, hi, dot_reads, dot_writes, is_nonbound_stmt=False)
                    if was_br:
                        i = nxt
                        continue
                    then_idx, saw_then = self._find_head_body_brace(i + 1, hi, stop_on_then=True)
                    if saw_then and then_idx < hi:
                        self._scan_expr_range(i + 1, then_idx, dot_reads, dot_writes)
                        i = then_idx + 1
                        continue
                    i += 1
                    continue
                if w == "for":
                    was_for, nxt = self._scan_for(i, hi, dot_reads, dot_writes, is_nonbound_stmt=False)
                    if was_for:
                        i = nxt
                        continue
                    i += 1
                    continue
                if w == "loop":
                    i = self._scan_loop(i, hi, dot_reads, dot_writes)
                    continue
                if w == "match":
                    i = self._scan_match(i, hi, dot_reads, dot_writes)
                    continue
                if w == "grammar":
                    if i + 1 < hi and self._is_kind(i + 1, "LBRACE"):
                        i = self._match(i + 1) + 1
                        continue
                    i += 1
                    continue
                if w == "with":
                    if i + 1 < hi and self._is_kind(i + 1, "LBRACE"):
                        rb = self._match(i + 1)
                        self._scan_with_update(i + 1, rb, dot_reads, dot_writes)
                        i = rb + 1
                        continue
                    if (
                        i + 1 < hi
                        and self._is_kind(i + 1, "IDENT")
                        and i + 2 < hi
                        and self._is_kind(i + 2, "LPAREN")
                    ):
                        # `expr with FacetCall(args)`: never dot facet name, scan args
                        rp = self._match(i + 2)
                        self._scan_call_args(i + 2, rp, dot_reads, dot_writes)
                        i = rp + 1
                        continue
                    i += 1
                    continue
                if w == "without":
                    if i + 1 < hi and self._is_kind(i + 1, "LBRACE"):
                        # `expr without { field1, field2 }`: never dot dropped field/facet names
                        i = self._match(i + 1) + 1
                        continue
                    if i + 1 < hi and self._is_kind(i + 1, "IDENT"):
                        if i + 2 < hi and self._is_kind(i + 2, "LPAREN"):
                            # `expr without FacetCall(args)`: never dot facet name, scan args
                            rp = self._match(i + 2)
                            self._scan_call_args(i + 2, rp, dot_reads, dot_writes)
                            i = rp + 1
                            continue
                        # `expr without fieldOrFacet`: never dot name
                        i += 2
                        continue
                    i += 1
                    continue
                if w == "else":
                    # Failure-handling `else P -> body` vs `if ... then ... else ...`
                    if self._looks_like_failure_else(i, hi):
                        i = self._scan_else_tail(i, hi, dot_reads, dot_writes)
                        continue
                    i += 1
                    continue
                if w == "as":
                    # Keyspace remap `as (k -> v) into RemapOutTail` or `as k -> v into RemapOutTail`
                    as_binders: set[str] = set()
                    if i + 1 < hi and self._is_kind(i + 1, "LPAREN"):
                        rp = self._match(i + 1)
                        as_binders = self._extract_pattern_binders(i + 2, rp)
                        i = rp + 1
                    else:
                        j = i + 1
                        while j < hi and not self._is_kw(j, "into") and not self._is_kind(j, "SEMI"):
                            if self._is_kind(j, "LPAREN"):
                                j = self._match(j) + 1
                            elif self._is_kind(j, "IDENT") or self._is_kind(j, "WILD") or self._is_op(j, "->"):
                                j += 1
                            else:
                                break
                        if j < hi and self._is_kw(j, "into"):
                            as_binders = self._extract_pattern_binders(i + 1, j)
                            i = j
                        else:
                            i += 1
                            continue
                    if i < hi and self._is_kw(i, "into"):
                        if i + 1 < hi and self._is_kind(i + 1, "LPAREN"):
                            irp = self._match(i + 1)
                            self._scan_out_pattern(i + 2, irp, dot_reads - as_binders, dot_writes)
                            i = irp + 1
                        else:
                            end_out = self._find_lambda_body_end(i + 1, hi)
                            self._scan_out_pattern(i + 1, end_out, dot_reads - as_binders, dot_writes)
                            i = end_out
                    continue
                if w == "into":
                    if i + 1 < hi and self._is_kind(i + 1, "LPAREN"):
                        irp = self._match(i + 1)
                        self._scan_out_pattern(i + 2, irp, dot_reads, dot_writes)
                        i = irp + 1
                        continue
                    i += 1
                    continue
                if w == "is":
                    # `x is [not] Type`: skip Type so type names/record type fields aren't touched
                    i += 1
                    if i < hi and self._is_kw(i, "not"):
                        i += 1
                    i = self._skip_type_in_expr(i, hi, dot_reads, dot_writes)
                    continue
                i += 1
                continue
            # Reduce operator `>< (op) [tree|compensated]`: never dot contextual reduce policy words
            if k == "OP" and tok.text == "><":
                if i + 1 < hi and self._is_kind(i + 1, "LPAREN"):
                    rp = self._match(i + 1)
                    self._scan_expr_range(i + 2, rp, dot_reads, dot_writes)
                    i = rp + 1
                    if (
                        i < hi
                        and self._is_kind(i, "IDENT")
                        and not self.tokens[i].primed
                        and self.tokens[i].text in ("tree", "compensated")
                    ):
                        i += 1
                    continue
                i += 1
                continue
            # Member access / facet read: skip the identifier directly after `.`, `?.`, `*.`, `::`
            if k == "DOT" or (k == "OP" and tok.text in ("?.", "*.", "::")):
                if i + 1 < hi and (self._is_kind(i + 1, "IDENT") or self._is_kind(i + 1, "KW")):
                    i += 2
                    continue
                i += 1
                continue
            # Parenthesized expression OR call arguments
            if k == "LPAREN":
                rp = self._match(i)
                prev_is_callee = i > lo and (
                    self.tokens[i - 1].kind in ("IDENT", "RPAREN", "RBRACKET", "ATOM")
                    or self._is_kw(i - 1, "this")
                    or (self.tokens[i - 1].kind == "KW" and self.tokens[i - 1].text in CONTEXTUAL_FIELD_KWS)
                )
                if prev_is_callee:
                    self._scan_call_args(i, rp, dot_reads, dot_writes)
                else:
                    self._scan_expr_range(i + 1, rp, dot_reads, dot_writes)
                i = rp + 1
                continue
            if k == "LBRACKET":
                rb = self._match(i)
                self._scan_expr_range(i + 1, rb, dot_reads, dot_writes)
                i = rb + 1
                continue
            if k == "INTERP_START":
                ie = self._match(i)
                self._scan_expr_range(i + 1, ie, dot_reads, dot_writes)
                i = ie + 1
                continue
            if k == "LBRACE":
                rb = self._match(i)
                if self._looks_like_block_in_expr(i, rb):
                    self._scan_block(i + 1, rb, dot_reads, dot_writes, is_unit=False, nested_in_loop=bool(dot_writes))
                else:
                    self._scan_display(i, rb, dot_reads, dot_writes)
                i = rb + 1
                continue
            # Bare identifier reference!
            if k == "IDENT":
                self._maybe_dot_ident(i, hi, dot_reads, dot_writes)
                i += 1
                continue
            i += 1

    def _looks_like_failure_else(self, else_pos: int, hi: int) -> bool:
        """Distinguishes `expr else #atom -> ...` / `else { #a -> ... }` from `if c then a else b`."""
        j = else_pos + 1
        if j >= hi:
            return False
        if self._is_kind(j, "LBRACE"):
            rb = self._match(j)
            ok_arm, _ = self._looks_like_else_arm_at(j + 1, rb)
            return ok_arm
        ok_arm, _ = self._looks_like_else_arm_at(j, hi)
        return ok_arm

    def _skip_type_in_expr(
        self, start: int, hi: int, dot_reads: frozenset[str], dot_writes: frozenset[str]
    ) -> int:
        """Advances past one `TypeUnion` after `is [not]`, scanning refinement `[...]` expressions.

        Strictly follows `TypeUnion` in `syntax.peg` so trailing `then <expr>`, `where`, or `{ ... }`
        bodies are NEVER swallowed!
        """
        i = start
        while i < hi:
            while i < hi and self.tokens[i].kind == "OP" and self.tokens[i].text in ("!", "-"):
                i += 1
            if i >= hi:
                break
            tk = self.tokens[i]
            k = tk.kind
            if k == "IDENT":
                i += 1
                while i + 1 < hi and self._is_kind(i, "DOT") and self._is_kind(i + 1, "IDENT"):
                    i += 2
                if i < hi and self._is_kind(i, "LPAREN"):
                    i = self._match(i) + 1
            elif k == "ATOM":
                i += 1
                if i < hi and self._is_kind(i, "LPAREN"):
                    i = self._match(i) + 1
            elif (
                k in ("WILD_ATOM", "WILD", "STRING")
                or (k == "KW" and tk.text in ("true", "false"))
                or (k == "OP" and tk.text == "?")
            ):
                i += 1
            elif k == "NUM":
                i += 1
                while i < hi and self.tokens[i].kind == "OP" and self.tokens[i].text in ("^", "*"):
                    i += 1
                    if i < hi and self.tokens[i].kind == "NUM":
                        i += 1
                    else:
                        break
            elif k in ("LPAREN", "LBRACE"):
                i = self._match(i) + 1
            elif k == "LBRACKET":
                rb = self._match(i)
                # ArrayType `[T; dims]`: scan only shape dims after shallow `;` (if any)
                semi = self._find_shallow_kind(i + 1, rb, "SEMI")
                if semi < rb:
                    self._scan_expr_range(semi + 1, rb, dot_reads, dot_writes)
                i = rb + 1
            else:
                break
            # Zero or more `TypeSuffix`: `[refinement]` or `matching grammar { ... }`
            while i < hi:
                if self._is_kind(i, "LBRACKET"):
                    rb = self._match(i)
                    self._scan_expr_range(i + 1, rb, dot_reads, dot_writes)
                    i = rb + 1
                elif (
                    self._is_kw(i, "matching")
                    and i + 1 < hi
                    and self._is_kw(i + 1, "grammar")
                    and i + 2 < hi
                    and self._is_kind(i + 2, "LBRACE")
                ):
                    i = self._match(i + 2) + 1
                else:
                    break
            # Continue ONLY on binary `TypeUnion` combinators: `|`, `&`, `\`
            if i < hi and self.tokens[i].kind == "OP" and self.tokens[i].text in ("|", "&", "\\"):
                i += 1
                continue
            break
        return i

    def _skip_return_type(
        self, start: int, hi: int, dot_reads: frozenset[str], dot_writes: frozenset[str]
    ) -> int:
        """Advances past a complete `Type` after `->` in a function/method signature, stopping at body `{` or `=`."""
        i = start
        # Arrow = TypeUnion (('->' | '->?' | '<->' | '..') Arrow)*
        while i < hi:
            nxt = self._skip_type_in_expr(i, hi, dot_reads, dot_writes)
            if nxt == i:
                break
            i = nxt
            if i < hi and self.tokens[i].kind == "OP" and self.tokens[i].text in ("->", "->?", "<->", ".."):
                i += 1
                continue
            break
        # TypeFacet* = ('with' (FacetCall | '{' ... '}' | 'type' Name '=' Arrow))*
        while i < hi and self._is_kw(i, "with"):
            i += 1
            if i < hi and self._is_kind(i, "LBRACE"):
                i = self._match(i) + 1
            elif i < hi and self._is_kw(i, "type"):
                eq = self._find_shallow_kind(i + 1, hi, "EQ")
                if eq < hi:
                    i = self._skip_return_type(eq + 1, hi, dot_reads, dot_writes)
                else:
                    break
            elif i < hi and self._is_kind(i, "IDENT"):
                i += 1
                if i < hi and self._is_kind(i, "LPAREN"):
                    i = self._match(i) + 1
            else:
                break
        # Optional TypeWhere = 'where' Expr12 (up to body `{`, `=`, `;`, or `for`)
        if i < hi and self._is_kind(i, "IDENT") and self.tokens[i].text == "where":
            i += 1
            while i < hi and not self._is_kind(i, "LBRACE") and not self._is_kind(i, "EQ") and not self._is_kind(i, "SEMI") and not self._is_kw(i, "for"):
                if self.tokens[i].kind in ("LPAREN", "LBRACKET", "LBRACE", "INTERP_START"):
                    i = self._match(i) + 1
                else:
                    i += 1
        # Optional TypeBounds = 'for' (Name 'in' TypeUnion) % ','
        if i < hi and self._is_kw(i, "for"):
            i += 1
            while i < hi:
                if self._is_kind(i, "IDENT") and i + 1 < hi and self._is_kw(i + 1, "in"):
                    i = self._skip_type_in_expr(i + 2, hi, dot_reads, dot_writes)
                    if i < hi and self._is_kind(i, "COMMA"):
                        i += 1
                        continue
                break
        return i

    def _maybe_dot_ident(
        self, idx: int, hi: int, dot_reads: frozenset[str], dot_writes: frozenset[str]
    ) -> None:
        """Inserts leading `.` before `tokens[idx]` if it is an undotted active `initial .field` ref."""
        tok = self.tokens[idx]
        if tok.kind != "IDENT":
            return
        # Guard against already-dotted / member-access tokens
        if idx > 0:
            prev = self.tokens[idx - 1]
            if prev.kind == "DOT" or (prev.kind == "OP" and prev.text in ("?.", "*.", "::")):
                return
        # Guard against named label `ident:` (non-primed)
        if not tok.primed and idx + 1 < hi and self._is_kind(idx + 1, "COLON"):
            return
        # Guard against quoted symbol reference `sym::ref` / `mod.f::ref` / `Type.m::ref`
        if not tok.primed and self._is_sym_ref_head(idx, hi):
            return
        base = tok.base
        if tok.primed:
            if base in dot_writes:
                self._add_edit(tok.start, tok.start, self._dot_prefix_for(idx), "dot_write")
        else:
            if base in dot_reads:
                if idx + 1 < hi and self._is_op(idx + 1, "*."):
                    self._add_edit(tok.start, tok.start, self._dot_prefix_for(idx), "dot_mut")
                else:
                    self._add_edit(tok.start, tok.start, self._dot_prefix_for(idx), "dot_read")

    def _is_sym_ref_head(self, idx: int, hi: int) -> bool:
        """Returns True iff `tokens[idx]` starts a quoted symbol path `sym::ref` / `a.b::ref`."""
        j = idx + 1
        while (
            j + 1 < hi
            and self._is_kind(j, "DOT")
            and self._is_kind(j + 1, "IDENT")
            and not self.tokens[j + 1].primed
        ):
            j += 2
        return (
            j + 1 < hi
            and self._is_op(j, "::")
            and self._is_kind(j + 1, "IDENT")
            and not self.tokens[j + 1].primed
            and self.tokens[j + 1].text == "ref"
        )

    def _dot_prefix_for(self, idx: int) -> str:
        """Returns '.' or ' .' when inserting '.' at `tokens[idx].start` would fuse with an
        immediately adjacent preceding '..', '*', or '?' operator into '...', '*.', or '?.'"""
        if idx > 0:
            prev = self.tokens[idx - 1]
            tok = self.tokens[idx]
            if prev.end == tok.start and prev.kind == "OP" and prev.text in ("..", "*", "?"):
                return " ."
        return "."

    def _try_scan_fn_or_method_decl(
        self, head: int, hi: int, dot_reads: frozenset[str], dot_writes: frozenset[str], is_unit: bool
    ) -> tuple[bool, int]:
        """Recognizes and scans a function or method declaration starting at `head`."""
        i = head
        if self._is_kw(i, "local"):
            i += 1
        if i >= hi or not self._is_kind(i, "IDENT"):
            return False, head
        fn_name = self.tokens[i].base
        i += 1
        is_method = False
        if i + 1 < hi and self._is_kind(i, "DOT") and self._is_kind(i + 1, "IDENT"):
            is_method = True
            i += 2
        params_names: set[str] = set()
        lp = -1
        rp = -1
        if i < hi and self._is_kind(i, "LPAREN"):
            lp = i
            rp = self._match(i)
            i = rp + 1
        elif not is_method:
            return False, head
        # Optional `-> RetType` (handles record return types `-> { a: int } { ... }`, unions, facets, etc.)
        has_ret = False
        if i < hi and self._is_op(i, "->"):
            has_ret = True
            i = self._skip_return_type(i + 1, hi, dot_reads, dot_writes)
        if i >= hi:
            return False, head
        if not (self._is_kind(i, "LBRACE") or self._is_kind(i, "EQ")):
            return False, head
        if not has_ret and lp < 0 and self._is_kind(i, "EQ"):
            # `p.x = expr;` without `->` or `(...)`: still a method/decl head, scan RHS cleanly
            pass
        if lp >= 0:
            params_names = self._extract_param_names(lp, rp, dot_reads, dot_writes)
        fn_shadow = set() if is_method else {fn_name}
        body_r = frozenset() if is_unit else (dot_reads - params_names - fn_shadow)
        body_w = frozenset()  # Nested functions never mutate outer loop generation state
        prev_unannot_fn = self.in_unannot_fn
        self.in_unannot_fn = not has_ret
        try:
            if self._is_kind(i, "LBRACE"):
                rb = self._match(i)
                self._scan_block(i + 1, rb, body_r, body_w, is_unit=False)
                pos = rb + 1
                pos, _ = self._scan_trailers(pos, hi, body_r, body_w)
                return True, pos
            # Equation body `= expr (';' | Trailer+)`
            eq_pos = i
            j = eq_pos + 1
            while j < hi:
                k = self.tokens[j].kind
                if k == "SEMI":
                    self._scan_expr_range(eq_pos + 1, j, body_r, body_w)
                    return True, j + 1
                if self._is_kw(j, "test") or self._is_kw(j, "proof"):
                    self._scan_expr_range(eq_pos + 1, j, body_r, body_w)
                    pos, saw_test = self._scan_trailers(j, hi, body_r, body_w)
                    # ZED-001: Allow at most one optional trailing `;` after an inline `test { ... }` trailer
                    # on expression-bodied functions; any second `;` or `;` after bare `proof` is stray.
                    if saw_test and pos < hi and self._is_kind(pos, "SEMI"):
                        pos += 1
                    return True, pos
                if k in ("LBRACE", "LPAREN", "LBRACKET", "INTERP_START"):
                    j = self._match(j) + 1
                else:
                    j += 1
            self._scan_expr_range(eq_pos + 1, hi, body_r, body_w)
            return True, hi
        finally:
            self.in_unannot_fn = prev_unannot_fn

    def _scan_trailers(
        self, pos: int, hi: int, dot_reads: frozenset[str], dot_writes: frozenset[str]
    ) -> tuple[int, bool]:
        """Scans zero or more `test [with ...] { ... }` / `proof { ... }` trailers.

        Returns `(next_pos, saw_test_trailer)`.
        """
        i = pos
        saw_test = False
        while i < hi and (self._is_kw(i, "test") or self._is_kw(i, "proof")):
            is_test = self._is_kw(i, "test")
            if is_test:
                saw_test = True
            if is_test and i + 1 < hi and self._is_kw(i + 1, "with"):
                lb, _ = self._find_head_body_brace(i + 2, hi, False)
                if lb < hi and self._is_kind(lb, "LBRACE"):
                    pj = i + 2
                    while pj < lb:
                        pend = self._skip_to_comma_or_end(pj, lb)
                        eq = self._find_shallow_kind(pj, pend, "EQ")
                        if eq < pend:
                            self._scan_expr_range(eq + 1, pend, dot_reads, dot_writes)
                        pj = pend + 1 if pend < lb else lb
            else:
                lb = self._find_shallow_kind(i + 1, hi, "LBRACE")
            if lb >= hi or not self._is_kind(lb, "LBRACE"):
                break
            rb = self._match(lb)
            if is_test:
                # Split comma-separated `input -> expected` test cases on shallow `->`
                c = lb + 1
                while c < rb:
                    cend = self._skip_to_comma_or_end(c, rb)
                    if c < cend:
                        sep = c
                        while sep < cend and not self._is_op(sep, "->"):
                            if self.tokens[sep].kind in ("LBRACE", "LPAREN", "LBRACKET", "INTERP_START"):
                                sep = self._match(sep) + 1
                            else:
                                sep += 1
                        if sep < cend:
                            self._scan_expr_range(c, sep, dot_reads, dot_writes)
                            self._scan_expr_range(sep + 1, cend, dot_reads, dot_writes)
                        else:
                            self._scan_expr_range(c, cend, dot_reads, dot_writes)
                    c = cend + 1 if cend < rb else rb
            else:
                self._scan_block(lb + 1, rb, dot_reads, dot_writes, is_unit=False)
            i = rb + 1
        return i, saw_test

    def _maybe_unwrap_nested_primed_tuple(
        self,
        lhs_lo: int,
        lhs_hi: int,
        cur_writes: set[str],
    ) -> None:
        """Unwraps nested `(a', b') = rhs;` inside inner blocks of a `loop` into comma-separated
        `.a', .b' = rhs;` so `syntax/parser/dot_destruct_target.zed` accepts nested `.acc'` updates."""
        i = lhs_lo
        if self._is_kw(i, "local"):
            i += 1
        if i >= lhs_hi or not self._is_kind(i, "LPAREN"):
            return
        rp = self._match(i)
        if rp + 1 != lhs_hi:
            return
        j = i + 1
        n_items = 0
        has_dot_primed = False
        trailing_comma = -1
        expect_item = True
        while j < rp:
            if expect_item:
                if self._is_kind(j, "DOT"):
                    if j + 1 >= rp or not self._is_kind(j + 1, "IDENT"):
                        return
                    if self.tokens[j + 1].primed:
                        has_dot_primed = True
                    j += 2
                elif self._is_kind(j, "IDENT"):
                    tok = self.tokens[j]
                    if tok.primed and tok.base in cur_writes:
                        has_dot_primed = True
                    j += 1
                elif self._is_kind(j, "WILD"):
                    j += 1
                else:
                    return
                n_items += 1
                expect_item = False
            else:
                if not self._is_kind(j, "COMMA"):
                    return
                if j + 1 == rp:
                    trailing_comma = j
                j += 1
                expect_item = True
        if n_items < 2 or not has_dot_primed:
            return
        lp_tok = self.tokens[i]
        rp_tok = self.tokens[rp]
        self._add_edit(lp_tok.start, lp_tok.end, "", "nested_tuple_unwrap")
        if trailing_comma >= 0:
            ctok = self.tokens[trailing_comma]
            self._add_edit(ctok.start, ctok.end, "", "nested_tuple_unwrap_part")
        self._add_edit(rp_tok.start, rp_tok.end, "", "nested_tuple_unwrap_part")

    def _inspect_indexed_lhs_keys(
        self, lhs_lo: int, lhs_hi: int, cur_reads: set[str], cur_writes: set[str]
    ) -> tuple[bool, set[str]]:
        """Scans `[...]` index keys on an indexed-def LHS (`dp[i in 0..n] = ...` or `dp[i] = ...`).

        Returns `(has_bound_key, bound_key_names)` and scans expression/iterable parts in outer scope.
        """
        i = lhs_lo
        if self._is_kw(i, "local"):
            i += 1
        if i < lhs_hi and self._is_kind(i, "DOT"):
            i += 1
        if i >= lhs_hi or not self._is_kind(i, "IDENT"):
            return False, set()
        i += 1
        if i >= lhs_hi or not self._is_kind(i, "LBRACKET"):
            return False, set()
        has_bound = False
        bound_names: set[str] = set()
        while i < lhs_hi and self._is_kind(i, "LBRACKET"):
            br = self._match(i)
            # Check for shallow `in` keyword (`k in iter`) inside `[i + 1, br)`
            in_pos = -1
            k = i + 1
            while k < br:
                tk = self.tokens[k].kind
                if self._is_kw(k, "in"):
                    in_pos = k
                    break
                if tk in ("LPAREN", "LBRACKET", "LBRACE", "INTERP_START"):
                    k = self._match(k) + 1
                else:
                    k += 1
            if in_pos >= 0:
                has_bound = True
                bound_names |= self._extract_pattern_binders(i + 1, in_pos)
                self._scan_expr_range(in_pos + 1, br, frozenset(cur_reads), frozenset(cur_writes))
            else:
                self._scan_expr_range(i + 1, br, frozenset(cur_reads), frozenset(cur_writes))
            i = br + 1
        return has_bound, bound_names

    def _has_exposed_dot_lhs(self, lo: int, hi: int) -> bool:
        """True iff binding LHS `[lo, hi)` directly exposes at least one non-primed `.field` target."""
        i = lo
        if self._is_kw(i, "local"):
            i += 1
        while i < hi:
            tk = self.tokens[i]
            k = tk.kind
            if k == "COLON":
                break
            if k == "LBRACKET":
                i = self._match(i) + 1
                continue
            if k == "DOT" and i + 1 < hi:
                nxt = self.tokens[i + 1]
                if nxt.kind in ("LPAREN", "LBRACE"):
                    return True
                if nxt.kind == "IDENT" and not nxt.primed:
                    is_idx = i + 2 < hi and self._is_kind(i + 2, "LBRACKET")
                    if not is_idx:
                        return True
                i += 2
                continue
            if k == "LPAREN":
                rp = self._match(i)
                if self._has_exposed_dot_lhs(i + 1, rp):
                    return True
                i = rp + 1
                continue
            if k == "LBRACE":
                rb = self._match(i)
                j = i + 1
                while j < rb:
                    end = self._skip_to_comma_or_end(j, rb)
                    if j < end:
                        if self._is_field_label_tok(j) and j + 1 < end and self._is_kind(j + 1, "COLON"):
                            if j + 2 < end and self._has_exposed_dot_lhs(j + 2, end):
                                return True
                        elif self._has_exposed_dot_lhs(j, end):
                            return True
                    j = end + 1 if end < rb else rb
                i = rb + 1
                continue
            i += 1
        return False

    def _shadow_import_names(self, lo: int, hi: int, cur_reads: set[str]) -> None:
        """Discards block-local imported aliases / selective names from `cur_reads`."""
        i = lo
        while i < hi:
            if self._is_kw(i, "as") and i + 1 < hi and self._is_kind(i + 1, "IDENT"):
                cur_reads.discard(self.tokens[i + 1].base)
                i += 2
                continue
            if self._is_kind(i, "LBRACE"):
                rb = self._match(i)
                j = i + 1
                while j < rb:
                    end = self._skip_to_comma_or_end(j, rb)
                    if j < end:
                        as_i = j
                        while as_i < end and not self._is_kw(as_i, "as"):
                            as_i += 1
                        if as_i + 1 < end and self._is_kind(as_i + 1, "IDENT"):
                            cur_reads.discard(self.tokens[as_i + 1].base)
                        elif self._is_kind(j, "IDENT"):
                            cur_reads.discard(self.tokens[j].base)
                    j = end + 1 if end < rb else rb
                i = rb + 1
                continue
            i += 1

    def _scan_binding_lhs(
        self,
        lhs_lo: int,
        lhs_hi: int,
        cur_reads: set[str],
        cur_writes: set[str],
        rhs_lo: int,
        rhs_hi: int,
        nested_in_loop: bool = False,
        unwrap_primed_tuples: bool = False,
        preserve_rhs_loop_no_tail: bool = False,
    ) -> None:
        """Scans RHS first (top-down scoping!), then processes LHS targets for `.acc'` and local shadows."""
        has_bound_idx_key, bound_idx_names = self._inspect_indexed_lhs_keys(
            lhs_lo, lhs_hi, cur_reads, cur_writes
        )
        rhs_reads = frozenset(cur_reads - bound_idx_names) if bound_idx_names else frozenset(cur_reads)
        if (
            preserve_rhs_loop_no_tail
            and rhs_lo < rhs_hi
            and self._is_kw(rhs_lo, "loop")
        ):
            end_l = self._scan_loop(
                rhs_lo,
                rhs_hi,
                rhs_reads,
                frozenset(cur_writes),
                preserve_form2_no_tail=True,
            )
            if end_l < rhs_hi:
                self._scan_expr_range(end_l, rhs_hi, rhs_reads, frozenset(cur_writes))
        else:
            self._scan_expr_range(rhs_lo, rhs_hi, rhs_reads, frozenset(cur_writes))
        if nested_in_loop or unwrap_primed_tuples:
            self._maybe_unwrap_nested_primed_tuple(lhs_lo, lhs_hi, cur_writes)
        # Scan LHS targets:
        #   - Indexed def `[idx]` keys were already scanned by `_inspect_indexed_lhs_keys`
        #   - Primed undotted target `acc'` with `acc in cur_writes` -> insert `.`
        #   - Non-bound indexed update `dp[idx] = ...` with `dp in cur_reads` -> insert `.`
        #   - Bound indexed def `dp[i in 0..n] = ...` or plain `name` -> shadows `cur_reads`
        i = lhs_lo
        whole_group_dot = False
        if i < lhs_hi and self._is_kind(i, "DOT") and i + 1 < lhs_hi and self.tokens[i + 1].kind in ("LPAREN", "LBRACE"):
            whole_group_dot = True
            i += 1
        self._walk_lhs_targets(
            i,
            lhs_hi,
            cur_reads,
            cur_writes,
            whole_group_dot,
            skip_brackets=True,
            has_bound_idx_key=has_bound_idx_key,
        )

    def _walk_lhs_targets(
        self,
        lo: int,
        hi: int,
        cur_reads: set[str],
        cur_writes: set[str],
        group_dotted: bool,
        skip_brackets: bool = False,
        has_bound_idx_key: bool = False,
    ) -> None:
        i = lo
        while i < hi:
            tok = self.tokens[i]
            k = tok.kind
            if k == "COLON":
                # Skip type annotation `: Type` at outer binding level
                break
            if k == "LBRACKET":
                br = self._match(i)
                if not skip_brackets:
                    self._scan_expr_range(i + 1, br, frozenset(cur_reads), frozenset(cur_writes))
                i = br + 1
                continue
            if k == "LPAREN":
                rp = self._match(i)
                self._walk_lhs_targets(i + 1, rp, cur_reads, cur_writes, group_dotted)
                i = rp + 1
                continue
            if k == "LBRACE":
                rb = self._match(i)
                self._walk_record_lhs_targets(i + 1, rb, cur_reads, cur_writes, group_dotted)
                i = rb + 1
                continue
            if k == "DOT" and i + 1 < hi and self._is_kind(i + 1, "IDENT"):
                nt = self.tokens[i + 1]
                is_indexed = i + 2 < hi and self._is_kind(i + 2, "LBRACKET")
                if not nt.primed and (has_bound_idx_key or not (is_indexed and nt.base in cur_reads)):
                    # Dot-exposed non-primed `.x = ...;` inside nested block shadows `x` in cur_reads
                    cur_reads.discard(nt.base)
                i += 2
                continue
            if k == "IDENT":
                is_indexed = i + 1 < hi and self._is_kind(i + 1, "LBRACKET")
                if tok.primed:
                    if not group_dotted and tok.base in cur_writes:
                        self._add_edit(tok.start, tok.start, self._dot_prefix_for(i), "dot_write")
                elif is_indexed and not has_bound_idx_key and tok.base in cur_reads:
                    if not group_dotted:
                        self._add_edit(tok.start, tok.start, self._dot_prefix_for(i), "dot_write")
                else:
                    cur_reads.discard(tok.base)
                i += 1
                continue
            i += 1

    def _walk_record_lhs_targets(
        self,
        lo: int,
        hi: int,
        cur_reads: set[str],
        cur_writes: set[str],
        group_dotted: bool,
    ) -> None:
        """Walks `{ field: target, field:, .a, b }` record destructuring LHS."""
        i = lo
        while i < hi:
            end = self._skip_to_comma_or_end(i, hi)
            if i < end:
                # `field: target` vs punned `field:` (including ZED-010 contextual labels `desc`/`test`/`emit`)
                if self._is_field_label_tok(i) and i + 1 < end and self._is_kind(i + 1, "COLON"):
                    if i + 2 == end:
                        # Punned `{ acc: } = r;` binds `acc`!
                        if self._is_kind(i, "IDENT"):
                            self._walk_lhs_targets(i, i + 1, cur_reads, cur_writes, group_dotted)
                    else:
                        self._walk_lhs_targets(i + 2, end, cur_reads, cur_writes, group_dotted)
                else:
                    self._walk_lhs_targets(i, end, cur_reads, cur_writes, group_dotted)
            i = end + 1 if end < hi else hi

    def _find_binding_eq(self, head: int, stmt_end: int) -> int:
        """If `[head, stmt_end)` is a binding / ack-push / indexed-def statement, returns index of `=`, else -1."""
        i = head
        if self._is_kw(i, "local"):
            i += 1
        if i >= stmt_end:
            return -1
        # Must start with `.`, `IDENT`, `WILD`, `(`, or `{`
        first_k = self.tokens[i].kind
        if first_k not in ("DOT", "IDENT", "WILD", "LPAREN", "LBRACE"):
            return -1
        if first_k == "DOT":
            i += 1
            if i >= stmt_end:
                return -1
            first_k = self.tokens[i].kind
        if first_k in ("LPAREN", "LBRACE"):
            close = self._match(i)
            if close >= stmt_end:
                return -1
            j = close + 1
            if j < stmt_end and self._is_kind(j, "COLON"):
                # Optional `: Type` before `=`
                j = self._find_shallow_kind(j + 1, stmt_end, "EQ")
            return j if j < stmt_end and self._is_kind(j, "EQ") else -1
        # Comma-separated targets / typed binding / indexed def before `=`
        j = i
        while j < stmt_end:
            tk = self.tokens[j]
            if tk.kind == "EQ":
                return j
            if tk.kind == "COLON":
                eq = self._find_shallow_kind(j + 1, stmt_end, "EQ")
                return eq if eq < stmt_end and self._is_kind(eq, "EQ") else -1
            if tk.kind == "LBRACKET":
                j = self._match(j) + 1
                continue
            if tk.kind in ("IDENT", "WILD", "DOT", "COMMA"):
                j += 1
                continue
            return -1
        return -1

    def _find_stmt_end_semi(self, head: int, hi: int) -> tuple[int, bool]:
        """Advances from `head` to the shallow terminating `;` (if any) or `hi`."""
        i = head
        while i < hi:
            k = self.tokens[i].kind
            if k == "SEMI":
                return i, True
            if k in ("LBRACE", "LPAREN", "LBRACKET", "INTERP_START"):
                i = self._match(i) + 1
            else:
                i += 1
        return hi, False

    def _scan_block(
        self,
        lo: int,
        hi: int,
        dot_reads: frozenset[str],
        dot_writes: frozenset[str],
        is_unit: bool,
        outer_for_initial: tuple[frozenset[str], frozenset[str]] | None = None,
        nested_in_loop: bool = False,
        unwrap_primed_tuples: bool = False,
        preserve_tail_loop_no_tail: bool = False,
        guard_tail_for: bool = False,
    ) -> None:
        """Scans statement sequence `[lo, hi)` (unit top-level or `{ ... }` block)."""
        cur_reads = set(dot_reads)
        cur_writes = set(dot_writes)
        block_has_exposed_dot = False
        pos = lo
        while pos < hi:
            if self._is_kind(pos, "SEMI"):
                # Stray empty `;` statement (`E_SYN_EMPTY_STMT`): strip cleanly!
                st_tok = self.tokens[pos]
                self._add_edit(st_tok.start, st_tok.end, "", "empty_semi_strip")
                pos += 1
                continue
            head = self._skip_annots(pos, hi)
            # Scan any expressions inside annotation arguments `@annot(expr)`
            if head > pos:
                self._scan_expr_range(pos, head, frozenset(cur_reads), frozenset(cur_writes))
            if head >= hi:
                break
            tok = self.tokens[head]
            # 1. `import` / `type` declarations
            if self._is_kw(head, "import") or self._is_kw(head, "type"):
                end_i, has_semi = self._find_stmt_end_semi(head, hi)
                if not is_unit and self._is_kw(head, "import") and cur_reads:
                    self._shadow_import_names(head + 1, end_i, cur_reads)
                pos = end_i + 1 if has_semi else end_i
                continue
            # 2. `local` prefix on top-level/braced declarations (`local struct`, `local type`, `local fn`)
            eff = head + 1 if self._is_kw(head, "local") else head
            if eff < hi and (self._is_kw(eff, "type") or self._is_kw(eff, "import")):
                end_i, has_semi = self._find_stmt_end_semi(head, hi)
                if not is_unit and self._is_kw(eff, "import") and cur_reads:
                    self._shadow_import_names(eff + 1, end_i, cur_reads)
                pos = end_i + 1 if has_semi else end_i
                continue
            if eff < hi and (self._is_kw(eff, "struct") or self._is_kw(eff, "interface")):
                lb = self._find_shallow_kind(eff + 1, hi, "LBRACE")
                if lb < hi and self._is_kind(lb, "LBRACE"):
                    rb = self._match(lb)
                    # Scan default field `= expr` and inline `law ... = expr` (skipping `grammar { ... }`)
                    if not (lb > eff and self._is_kw(lb - 1, "grammar")):
                        fi = lb + 1
                        while fi < rb:
                            fend = self._skip_to_comma_or_end(fi, rb)
                            eq = self._find_shallow_kind(fi, fend, "EQ")
                            if eq < fend:
                                self._scan_expr_range(eq + 1, fend, frozenset(), frozenset())
                            fi = fend + 1 if fend < rb else rb
                    pos = rb + 1
                else:
                    pos = hi
                continue
            if eff < hi and self._is_kw(eff, "law"):
                eq = self._find_shallow_kind(eff + 1, hi, "EQ")
                if eq < hi:
                    j = eq + 1
                    while j < hi and not self._is_kind(j, "SEMI") and not self._is_kw(j, "proof"):
                        if self.tokens[j].kind in ("LBRACE", "LPAREN", "LBRACKET", "INTERP_START"):
                            j = self._match(j) + 1
                        else:
                            j += 1
                    self._scan_expr_range(eq + 1, j, frozenset(), frozenset())
                    if j < hi and self._is_kw(j, "proof"):
                        pos, _ = self._scan_trailers(j, hi, frozenset(), frozenset())
                    else:
                        pos = j + 1 if j < hi else hi
                    continue
            if eff < hi and self._is_kw(eff, "proof"):
                lb = self._find_shallow_kind(eff + 1, hi, "LBRACE")
                if lb < hi and self._is_kind(lb, "LBRACE"):
                    rb = self._match(lb)
                    self._scan_block(lb + 1, rb, frozenset(), frozenset(), is_unit=False)
                    pos = rb + 1
                    continue
            # 3. Function or Method declaration
            is_fn, nxt_fn = self._try_scan_fn_or_method_decl(
                head, hi, frozenset(cur_reads), frozenset(cur_writes), is_unit
            )
            if is_fn:
                if not is_unit:
                    fn_tok = eff
                    if fn_tok < hi and self._is_kind(fn_tok, "IDENT") and not (
                        fn_tok + 1 < hi and self._is_kind(fn_tok + 1, "DOT")
                    ):
                        cur_reads.discard(self.tokens[fn_tok].base)
                pos = nxt_fn
                continue
            # 4. `initial` statement inside a `loop` (RHS and any `[idx]` keys scanned in OUTER scope!)
            if self._is_kw(head, "initial"):
                end_i, has_semi = self._find_stmt_end_semi(head, hi)
                eq = self._find_shallow_kind(head + 1, end_i, "EQ")
                if eq < end_i:
                    init_r, init_w = outer_for_initial if outer_for_initial is not None else (frozenset(cur_reads), frozenset(cur_writes))
                    # Scan any `[idx]` expressions in `initial .dp[idx] = ...` or `initial w::frames[idx].p = ...`
                    kj = head + 1
                    while kj < eq:
                        if self._is_kind(kj, "LBRACKET"):
                            kr = self._match(kj)
                            self._scan_expr_range(kj + 1, kr, init_r, init_w)
                            kj = kr + 1
                        else:
                            kj += 1
                    # Strip optional trailing `with carryForward`
                    rhs_end = end_i
                    if (
                        rhs_end >= eq + 3
                        and self._is_kw(rhs_end - 2, "with")
                        and self._is_kind(rhs_end - 1, "IDENT")
                        and self.tokens[rhs_end - 1].text == "carryForward"
                    ):
                        rhs_end -= 2
                    self._scan_expr_range(eq + 1, rhs_end, init_r, init_w)
                pos = end_i + 1 if has_semi else end_i
                continue
            # 5. Non-bound braced `if` statement!
            if self._is_kw(head, "if"):
                end_peek = self._skip_ctrl_chain_only(head, hi)
                if end_peek is not None and not (end_peek < hi and self._is_expr_continuation_after_ctrl(end_peek, hi)):
                    had_semi = end_peek < hi and self._is_kind(end_peek, "SEMI")
                    was_br, nxt = self._scan_braced_if(
                        head,
                        hi,
                        frozenset(cur_reads),
                        frozenset(cur_writes),
                        is_nonbound_stmt=True,
                        is_annotated=(head > pos),
                    )
                    if was_br:
                        if (
                            had_semi
                            and block_has_exposed_dot
                            and not is_unit
                            and outer_for_initial is None
                            and hi < self.n
                            and self._is_kind(hi, "RBRACE")
                            and all(self._is_kind(k, "SEMI") for k in range(nxt, hi))
                        ):
                            self._emit_tail_guard(hi, pos, end_peek - 1, tag="block_tail_guard")
                        pos = nxt
                        continue
            # 6. Non-bound braced `for` statement!
            if self._is_kw(head, "for"):
                end_peek = self._skip_for_structure(head, hi)
                if end_peek is not None and not (end_peek < hi and self._is_expr_continuation_after_ctrl(end_peek, hi)):
                    had_semi = end_peek < hi and self._is_kind(end_peek, "SEMI")
                    was_for, nxt = self._scan_for(
                        head,
                        hi,
                        frozenset(cur_reads),
                        frozenset(cur_writes),
                        is_nonbound_stmt=True,
                        is_annotated=(head > pos),
                    )
                    if was_for:
                        if (
                            had_semi
                            and (guard_tail_for or block_has_exposed_dot)
                            and not is_unit
                            and outer_for_initial is None
                            and hi < self.n
                            and self._is_kind(hi, "RBRACE")
                            and all(self._is_kind(k, "SEMI") for k in range(nxt, hi))
                        ):
                            self._emit_tail_guard(hi, pos, end_peek - 1, tag="block_tail_guard")
                        pos = nxt
                        continue
            # 7. `while` / `until` / `return` / `emit` / `break` statements
            if tok.kind == "KW" and tok.text in ("while", "until", "return", "emit", "break"):
                end_i, has_semi = self._find_stmt_end_semi(head, hi)
                if head + 1 < end_i:
                    self._scan_expr_range(head + 1, end_i, frozenset(cur_reads), frozenset(cur_writes))
                pos = end_i + 1 if has_semi else end_i
                continue
            # 8. General statement: binding OR expression statement (up to `;` or `hi`)
            end_i, has_semi = self._find_stmt_end_semi(head, hi)
            eq_idx = self._find_binding_eq(head, end_i)
            if eq_idx >= 0:
                if is_unit:
                    # Top-level module constant binding: scan RHS only
                    self._scan_expr_range(eq_idx + 1, end_i, frozenset(), frozenset())
                else:
                    if outer_for_initial is None and self._has_exposed_dot_lhs(head, eq_idx):
                        block_has_exposed_dot = True
                    preserve_rhs_loop = False
                    if (
                        head == eq_idx - 1
                        and self._is_kind(head, "IDENT")
                        and not self.tokens[head].primed
                        and eq_idx + 1 < end_i
                        and self._is_kw(eq_idx + 1, "loop")
                    ):
                        lj = eq_idx + 2
                        if lj < end_i and self._is_kind(lj, "IDENT"):
                            lj += 1
                        if lj < end_i and self._is_kind(lj, "LBRACE") and self._match(lj) + 1 == end_i:
                            var_name = self.tokens[head].text
                            if self._range_uses_var_field_as_divisor(var_name, end_i + 1, hi):
                                preserve_rhs_loop = True
                    self._scan_binding_lhs(
                        head,
                        eq_idx,
                        cur_reads,
                        cur_writes,
                        eq_idx + 1,
                        end_i,
                        nested_in_loop=nested_in_loop,
                        unwrap_primed_tuples=unwrap_primed_tuples,
                        preserve_rhs_loop_no_tail=preserve_rhs_loop,
                    )
            else:
                handled_tail_loop = False
                if (
                    preserve_tail_loop_no_tail
                    and not has_semi
                    and end_i == hi
                    and self._is_kw(head, "loop")
                ):
                    lj = head + 1
                    if lj < end_i and self._is_kind(lj, "IDENT"):
                        lj += 1
                    if lj < end_i and self._is_kind(lj, "LBRACE") and self._match(lj) + 1 == end_i:
                        self._scan_loop(
                            head,
                            end_i,
                            frozenset(cur_reads),
                            frozenset(cur_writes),
                            preserve_form2_no_tail=True,
                        )
                        handled_tail_loop = True
                if not handled_tail_loop:
                    self._scan_expr_range(head, end_i, frozenset(cur_reads), frozenset(cur_writes))
            pos = end_i + 1 if has_semi else end_i

    def run(self) -> list[Edit]:
        self._scan_block(0, self.n, frozenset(), frozenset(), is_unit=True)
        return self.edits


def apply_edits(src: str, edits: Sequence[Edit]) -> str:
    """Applies non-overlapping edits to `src` in descending offset order."""
    if not edits:
        return src
    ordered = sorted(edits, key=lambda e: (e.start, e.end), reverse=True)
    # Sanity verify non-overlapping
    prev_start = len(src) + 1
    out = src
    for ed in ordered:
        if ed.end > prev_start:
            raise ValueError(f"overlapping edits detected: ({ed.start},{ed.end}) vs prev {prev_start}")
        out = out[: ed.start] + ed.replacement + out[ed.end :]
        prev_start = ed.start
    return out


def _count_over_110_new(old_src: str, new_src: str) -> int:
    old_over = sum(1 for ln in old_src.splitlines() if len(ln) > 110)
    new_over = sum(1 for ln in new_src.splitlines() if len(ln) > 110)
    return max(0, new_over - old_over)


def _count_over_500_new(old_src: str, new_src: str) -> int:
    return 1 if len(old_src.splitlines()) <= 500 < len(new_src.splitlines()) else 0


def transform_source(src: str) -> tuple[str, FileStats]:
    """Transforms a single Zed source string and returns `(new_source, FileStats)`."""
    tokens = tokenize(src)
    walker = CodemodWalker(tokens, src)
    edits = walker.run()
    new_src = apply_edits(src, edits)
    if new_src != src:
        walker.stats.files_changed = 1
        walker.stats.lines_over_110_new = _count_over_110_new(src, new_src)
        walker.stats.lines_over_500_new = _count_over_500_new(src, new_src)
    return new_src, walker.stats


def _reformat_over_110(new_src: str, fmt_bin: str) -> str:
    """Reformats `new_src` via `<fmt_bin> fmt` and re-applies `transform_source` so newly
    >110C lines are canonically wrapped while preserving zero legacy syntax."""
    with tempfile.NamedTemporaryFile("w", suffix=".zed", encoding="utf-8", delete=False) as tf:
        tf.write(new_src)
        tmp_path = tf.name
    try:
        proc = subprocess.run([fmt_bin, "fmt", tmp_path], capture_output=True, text=True, check=False)
        if proc.returncode != 0 or not proc.stdout:
            return new_src
        cleaned, _ = transform_source(proc.stdout)
        return cleaned
    finally:
        try:
            os.unlink(tmp_path)
        except OSError:
            pass


def _process_one_file(args: tuple[str, bool, bool] | tuple[str, bool, bool, str | None]) -> tuple[str, bool, FileStats, str]:
    if len(args) == 3:
        path_str, write_mode, want_diff = args
        fmt_over_110 = None
    else:
        path_str, write_mode, want_diff, fmt_over_110 = args
    path = Path(path_str)
    src = path.read_text(encoding="utf-8")
    new_src, stats = transform_source(src)
    if fmt_over_110 and stats.lines_over_110_new > 0:
        new_src = _reformat_over_110(new_src, fmt_over_110)
        stats.lines_over_110_new = _count_over_110_new(src, new_src)
        stats.lines_over_500_new = _count_over_500_new(src, new_src)
    changed = new_src != src
    diff_text = ""
    if changed and want_diff:
        diff_text = "".join(
            difflib.unified_diff(
                src.splitlines(keepends=True),
                new_src.splitlines(keepends=True),
                fromfile=f"a/{path_str}",
                tofile=f"b/{path_str}",
            )
        )
    if changed and write_mode:
        tmp = path.with_suffix(path.suffix + ".codemod_tmp")
        tmp.write_text(new_src, encoding="utf-8")
        os.replace(tmp, path)
    return path_str, changed, stats, diff_text


def collect_zed_files(paths: Iterable[str], excludes: frozenset[str] = DEFAULT_EXCLUDES) -> list[str]:
    """Collects sorted `.zed` file paths from files and directories, skipping excluded dirs."""
    out: list[str] = []
    seen: set[str] = set()
    for raw in paths:
        p = Path(raw)
        if p.is_file():
            s = str(p)
            if s not in seen:
                seen.add(s)
                out.append(s)
        elif p.is_dir():
            for root, dirs, files in os.walk(p):
                dirs[:] = sorted(d for d in dirs if d not in excludes)
                for fn in sorted(files):
                    if fn.endswith(".zed"):
                        full = str(Path(root) / fn)
                        if full not in seen:
                            seen.add(full)
                            out.append(full)
    out.sort()
    return out


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Automated pre-v0.9.1 Zed grammar codemod (non-bound if/for `;` + mandatory `.acc`/`.acc'`)."
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--check",
        "--dry-run",
        dest="check",
        action="store_true",
        help="Dry-run / check files without modifying (exit 1 if changes needed).",
    )
    mode.add_argument("--write", action="store_true", help="Rewrite modified files in place.")
    parser.add_argument("--stats", action="store_true", help="Print detailed migration statistics.")
    parser.add_argument("--diff", action="store_true", help="Print unified diffs for changed files.")
    parser.add_argument("--jobs", "-j", type=int, default=max(1, min(16, os.cpu_count() or 1)), help="Worker processes.")
    parser.add_argument("--exclude", action="append", default=[], help="Additional directory names to exclude.")
    parser.add_argument(
        "--fmt-over-110",
        default=None,
        metavar="ZEDC_BIN",
        help="Optional compiler binary (e.g. /tmp/s1_v25) to run `fmt` on changed files that gain >110C lines.",
    )
    parser.add_argument("paths", nargs="+", help="Files or directories to process.")
    ns = parser.parse_args(argv)

    if not ns.check and not ns.write and not ns.stats and not ns.diff:
        ns.check = True

    excludes = DEFAULT_EXCLUDES | frozenset(ns.exclude)
    files = collect_zed_files(ns.paths, excludes=excludes)
    t0 = time.monotonic()
    total = FileStats()
    changed_files: list[str] = []

    work = [(f, ns.write, ns.diff, ns.fmt_over_110) for f in files]
    if ns.jobs > 1 and len(work) >= 16:
        with ProcessPoolExecutor(max_workers=ns.jobs) as pool:
            results = list(pool.map(_process_one_file, work, chunksize=max(1, len(work) // (ns.jobs * 4))))
    else:
        results = [_process_one_file(item) for item in work]

    for path_str, changed, st, diff_text in results:
        total.add(st)
        if changed:
            changed_files.append(path_str)
            if ns.diff and diff_text:
                sys.stdout.write(diff_text)
            elif ns.check:
                print(f"would-change: {path_str}")

    elapsed_ms = (time.monotonic() - t0) * 1000.0
    if ns.stats or ns.check or ns.write:
        action = "WRITE" if ns.write else "CHECK"
        print(
            f"CODEMOD_V091_{action}: files={total.files_scanned} changed={total.files_changed} "
            f"semi_stripped={total.semi_stripped} empty_semi_stripped={total.empty_semi_stripped} "
            f"dot_reads={total.dot_reads} "
            f"dot_writes={total.dot_writes} dot_mut_calls={total.dot_mut_calls} "
            f"dot_unpunned={total.dot_unpunned} initial_dot_fields={total.initial_dot_fields} "
            f"continuation_guards={total.continuation_guards} "
            f"continuation_warnings={total.continuation_warnings} "
            f"nested_tuple_unwrapped={total.nested_tuple_unwrapped} "
            f"loop_tail_guards={total.loop_tail_guards} "
            f"block_tail_guards={total.block_tail_guards} "
            f"lines_over_110_new={total.lines_over_110_new} "
            f"lines_over_500_new={total.lines_over_500_new} elapsed_ms={elapsed_ms:.1f}"
        )

    if ns.check and total.files_changed > 0:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
