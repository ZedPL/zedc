#!/usr/bin/env python3
"""Pre-v0.9.1 Evergreen Docs & Code-Example Highlighting Audit.

Strictly read-only verification script auditing ALL `.md` files across:
  - `README.md`
  - `INSTALL.md`
  - `BOOTSTRAP.md`
  - `design/**/*.md`
  - `docs/**/*.md`

Enforces five evergreen documentation & code-example invariants:
  1. Zero Zed release version numbers outside `CHANGELOG.md` and release notes
     (`RELEASE_NOTES*.md`), while permitting external protocol/ISA/schema tokens
     (e.g. `ZABI v1`, `OCP MX v1.0`, `DLPack v1.0`, `Safe Pickle v0-5`,
     `x86-64 v3+`, IP addresses, and `v*` globs).
  2. `<b>..</b>`/`<i>..</i>` syntax-highlighted `<pre><code>...</code></pre>`
     blocks across all evergreen docs, balanced/escaped HTML tags, highlighted
     Zed keywords/types/attributes/atoms/comments, and CommonMark-parsed fenced
     code blocks with an explicit non-Zed language tag (no bare fences, no
     `~~~zed`, no ```` ```{.zed} ````).
  3. Zero stale undotted loop fields (`acc`/`acc'`/`out*.push` -> `.acc`/`.acc'`/
     `.out*.push` when `initial .field` is declared), zero forbidden trailing `;`
     on non-bound `if`/`for` statements (`E_SYN_EMPTY_STMT`), zero stray `;;`,
     `; ;`, or `{;`, zero missing `;` on bound `if`/`for` expressions followed by
     another statement in a block, and balanced/syntactically sane Zed blocks
     (cross-checked with `codemod_v091_grammar`, failing closed on import error).
  4. `zedpl`/`ZedPL` branding everywhere with `@ZedLang` (official X/Twitter
     handle) as the sole allowed `ZedLang` exception (exempting only the handle
     or X/Twitter URL itself, never the rest of the line).
  5. Complete standalone Zed examples (`main(...)` without `...` or external
     imports) compiled with `zedc check` (required by default; reports
     `"not run"` and fails when no `zedc` binary is found unless
     `--allow-missing-zedc` is passed).

Exits 0 with a machine-readable JSON summary when all checks pass, or 1 on any
violation. Pass `--self-test` to execute built-in RED-then-GREEN positive and
negative controls proving every check fails closed.
"""

from __future__ import annotations

import argparse
import html
import importlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))


def load_codemod(module_name: str = "codemod_v091_grammar") -> Any:
    """Import the required grammar codemod module; fail loudly if unavailable."""
    return importlib.import_module(module_name)


_codemod: Any = load_codemod()


# ---------------------------------------------------------------------------
# Patterns & Constants
# ---------------------------------------------------------------------------

_VER_END = r"(?![A-Za-z0-9_-]|\.\d)"

VERSION_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    (
        "prefixed_zed_version",
        re.compile(
            r"(?<![A-Za-z0-9_-])(?:Zed|zedc|zedc-cross|zedi|zedsh|zedpl)"
            r"(?:(?:\s+(?:version|release))?\s+v?\d+(?:\.\d+)*"
            r"|-(?:v\d+(?:\.\d+)*|\d+\.\d+(?:\.\d+)*))\+?"
            + _VER_END,
            re.I,
        ),
    ),
    (
        "release_or_version_leading",
        re.compile(
            r"\b(?:releases?|released(?:\s+as)?|ships\s+in|targets)"
            r"\s+v?\d+(?:\.\d+)+\+?"
            + _VER_END,
            re.I,
        ),
    ),
    (
        "release_or_version_trailing",
        re.compile(
            r"(?<![0-9.])v?\d+\.\d+(?:\.\d+)*\+?\s+(?:release|version)\b",
            re.I,
        ),
    ),
    (
        "pre_version_tag",
        re.compile(
            r"\bpre-v?\d+(?:\.\d+)+" + _VER_END + r"|\bpre-v\d+" + _VER_END,
            re.I,
        ),
    ),
    ("inline_zed_semver", re.compile(r"\bv0\.\d+(?:\.\d+)*\+?" + _VER_END)),
)

BRANDING_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    (
        "deprecated_zedlang_domain",
        re.compile(r"(?<![A-Za-z0-9_])zed[-_]?lang\.(?:org|dev|io|com)(?![A-Za-z0-9_])", re.I),
    ),
    (
        "deprecated_zedlang_token",
        re.compile(r"(?<![A-Za-z0-9_])zed[-_\s]?lang(?:_[A-Za-z0-9_]+)?(?![A-Za-z0-9_])", re.I),
    ),
)

EXEMPT_X_HANDLE_URL_RE = re.compile(
    r"(?:https?://)?(?:twitter\.com|x\.com)/ZedLang(?![A-Za-z0-9_])"
)
EXEMPT_X_HANDLE_RE = re.compile(r"(?<![A-Za-z0-9_])@ZedLang(?![A-Za-z0-9_])")

COMMONMARK_FENCE_OPEN_RE = re.compile(r"^[ ]{0,3}(`{3,}|~{3,})(.*)$")

INVALID_ADJACENT_OP_RE = re.compile(
    r"(?:\+\s*\*|\*\s*\+|\+\s*/|/\s*\*|\*\s*/|%\s*\*|\*\s*%)"
)

ZED_KEYWORDS_AND_TYPES: tuple[str, ...] = (
    "type",
    "struct",
    "import",
    "if",
    "then",
    "else",
    "match",
    "loop",
    "initial",
    "while",
    "until",
    "for",
    "in",
    "where",
    "return",
    "break",
    "as",
    "into",
    "not",
    "div",
    "mod",
    "with",
    "without",
    "units",
    "taint",
    "endian",
    "commutes",
    "grammar",
    "test",
    "this",
    "true",
    "false",
    "int",
    "f64",
    "f32",
    "f16",
    "f4",
    "rat",
    "bool",
    "u8",
    "u16",
    "u32",
    "u64",
    "i8",
    "i16",
    "i32",
    "i64",
    "Utf8String",
    "Bytes",
    "MainArgs",
    "Map",
    "Stream",
    "IntervalSet",
)

ZED_KEYWORD_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = tuple(
    (kw, re.compile(rf"(?<![A-Za-z0-9_.#@-]){re.escape(kw)}(?![A-Za-z0-9_])"))
    for kw in ZED_KEYWORDS_AND_TYPES
)

NEGATIVE_EXAMPLE_MARKERS: tuple[str, ...] = (
    "✗",
    "REJECTED",
    "E_SYN_EMPTY_STMT",
    "E_SYN_UNDOTTED_FIELD_REF",
)

EXCLUDED_AUDIT_BASENAMES: frozenset[str] = frozenset(
    {"CLAUDE_AUDIT.md", "CODEX_AUDIT.md"}
)

ROOT_EVERGREEN_DOCS: tuple[str, ...] = ("README.md", "INSTALL.md", "BOOTSTRAP.md")


def is_excluded_version_doc(rel_path: str) -> bool:
    """Return True for CHANGELOG.md, RELEASE_NOTES*.md, and internal audit docs."""
    base = Path(rel_path).name
    return (
        base in EXCLUDED_AUDIT_BASENAMES
        or re.match(r"^CHANGELOG\b", base, re.I) is not None
        or re.match(r"^RELEASE_NOTES", base, re.I) is not None
    )


def collect_target_markdown_files(
    repo_root: Path,
) -> tuple[list[tuple[Path, str]], list[str]]:
    """Collect all .md files across README.md, INSTALL.md, BOOTSTRAP.md, design/, and docs/.

    Returns (evergreen_files, excluded_release_or_changelog_paths).
    """
    evergreen: list[tuple[Path, str]] = []
    excluded: list[str] = []

    for root_name in ROOT_EVERGREEN_DOCS:
        doc_path = repo_root / root_name
        if doc_path.is_file():
            evergreen.append((doc_path, root_name))

    for subdir in ("design", "docs"):
        root = repo_root / subdir
        if not root.is_dir():
            continue
        for path in sorted(root.rglob("*.md")):
            rel = path.relative_to(repo_root).as_posix()
            if is_excluded_version_doc(rel):
                excluded.append(rel)
            else:
                evergreen.append((path, rel))

    return evergreen, excluded


# ---------------------------------------------------------------------------
# Helpers for Code Extraction & Lexical Sanitization
# ---------------------------------------------------------------------------

def _strip_tags_to_plain_zed(body: str) -> str:
    return html.unescape(re.sub(r"</?(?:b|i)>", "", body))


def _is_negative_example_line(line: str) -> bool:
    return any(tok in line for tok in NEGATIVE_EXAMPLE_MARKERS)


def _is_negative_example_block(plain: str) -> bool:
    stripped = plain.lstrip()
    if not stripped:
        return False
    first_line = stripped.splitlines()[0]
    return re.match(r"^//\s*✗", first_line) is not None


def _strip_comments_and_strings_preserve_lines(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        ch = src[i]
        if ch == "/" and i + 1 < n and src[i + 1] == "/":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == '"':
            out.append('""')
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    i += 2
                elif src[i] == '"':
                    i += 1
                    break
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _find_loop_bodies(code: str) -> list[tuple[str, int]]:
    bodies: list[tuple[str, int]] = []
    for m in re.finditer(r"\bloop\b(?:\s+[A-Za-z_][A-Za-z0-9_]*)?\s*\{", code):
        open_idx = code.find("{", m.start())
        depth = 0
        end_idx = -1
        for i in range(open_idx, len(code)):
            if code[i] == "{":
                depth += 1
            elif code[i] == "}":
                depth -= 1
                if depth == 0:
                    end_idx = i
                    break
        if end_idx != -1:
            start_line_offset = code[:open_idx].count("\n")
            bodies.append((code[open_idx + 1 : end_idx], start_line_offset))
    return bodies


def _dedupe_overlapping_spans(
    matches: list[tuple[int, int, str, str]],
) -> list[tuple[int, int, str, str]]:
    """Keep non-overlapping matches, preferring earlier start and wider span."""
    ordered = sorted(matches, key=lambda item: (item[0], -(item[1] - item[0])))
    kept: list[tuple[int, int, str, str]] = []
    for start, end, pat_name, text in ordered:
        if any(not (end <= ks or start >= ke) for ks, ke, _, _ in kept):
            continue
        kept.append((start, end, pat_name, text))
    return kept


# ---------------------------------------------------------------------------
# Check 1: Version-Free Evergreen Docs
# ---------------------------------------------------------------------------

def check_version_free(rel_path: str, content: str) -> list[str]:
    violations: list[str] = []
    for lineno, line in enumerate(content.splitlines(), 1):
        raw_matches: list[tuple[int, int, str, str]] = []
        for pat_name, pat in VERSION_PATTERNS:
            for m in pat.finditer(line):
                raw_matches.append((m.start(), m.end(), pat_name, m.group(0)))
        for _, _, pat_name, matched in _dedupe_overlapping_spans(raw_matches):
            violations.append(
                f"{rel_path}:{lineno}: version number outside changelog/release notes "
                f"({pat_name}): {matched!r}"
            )
    return violations


# ---------------------------------------------------------------------------
# Check 2: Syntax-Highlighted <pre><code> Blocks & CommonMark Fenced Blocks
# ---------------------------------------------------------------------------

def _strip_fence_container_prefix(line: str) -> str:
    """Strip leading blockquote `>` prefixes and list-item indentation before fence testing."""
    s = line
    while True:
        m_bq = re.match(r"^[ \t]*>[ \t]?(.*)$", s)
        if m_bq:
            s = m_bq.group(1)
            continue
        m_li = re.match(r"^[ \t]*(?:[-*+]|\d+[.)])[ \t]+(.*)$", s)
        if m_li:
            s = m_li.group(1)
            continue
        break
    return s.lstrip(" \t")


def parse_commonmark_fenced_blocks(
    content: str,
) -> list[tuple[int, str, int, str, str]]:
    """Parse fenced code blocks per CommonMark §4.5 (both ``` and ~~~), including inside lists/quotes.

    Returns list of (start_line_1based, fence_char, fence_len, info_string, body).
    """
    lines = content.splitlines()
    blocks: list[tuple[int, str, int, str, str]] = []
    i = 0
    n = len(lines)
    while i < n:
        stripped = _strip_fence_container_prefix(lines[i])
        m = COMMONMARK_FENCE_OPEN_RE.match(stripped)
        if m:
            fence = m.group(1)
            ch = fence[0]
            flen = len(fence)
            info = m.group(2)
            # CommonMark §4.5: backtick fence info string cannot contain backticks.
            if ch == "`" and "`" in info:
                i += 1
                continue
            start_line = i + 1
            body_lines: list[str] = []
            i += 1
            close_re = re.compile(rf"^{re.escape(ch)}{{{flen},}}[ \t]*$")
            while i < n:
                if close_re.match(_strip_fence_container_prefix(lines[i])):
                    i += 1
                    break
                body_lines.append(lines[i])
                i += 1
            blocks.append((start_line, ch, flen, info.strip(), "\n".join(body_lines)))
        else:
            i += 1
    return blocks


def _extract_fence_language_tokens(info: str) -> list[str]:
    """Extract normalized language tokens from a CommonMark/Pandoc info string."""
    cleaned = info.strip()
    if not cleaned:
        return []
    tokens: list[str] = []
    for raw in re.split(r"[\s,{};]+", cleaned):
        tok = raw.strip().lstrip(".").lower()
        if not tok:
            continue
        for prefix in ("language-", "lang-", "language=", "lang="):
            if tok.startswith(prefix):
                tok = tok[len(prefix) :].strip("\"'")
                break
        if tok:
            tokens.append(tok)
    return tokens


def check_no_raw_zed_fences(rel_path: str, content: str) -> list[str]:
    violations: list[str] = []
    for start_line, ch, flen, info, _ in parse_commonmark_fenced_blocks(content):
        tokens = _extract_fence_language_tokens(info)
        if not tokens:
            violations.append(
                f"{rel_path}:{start_line}: fenced code block ({ch * flen}) missing language name "
                "(specify a non-Zed language or use <pre><code> with <b>/<i> highlighting for Zed)"
            )
            continue
        if any(tok in ("zed", "zedpl") for tok in tokens):
            violations.append(
                f"{rel_path}:{start_line}: raw Zed fence ({ch * flen}{info}) found "
                "(must use <pre><code> with <b>/<i> syntax highlighting)"
            )
    return violations


def _check_tag_balance_and_escaping(
    rel_path: str, block_line: int, body: str
) -> list[str]:
    violations: list[str] = []
    stack: list[str] = []
    for m in re.finditer(r"<(\/?)([a-zA-Z][a-zA-Z0-9]*)\b[^>]*>", body):
        is_close = m.group(1) == "/"
        tag = m.group(2)
        full = m.group(0)
        if tag not in ("b", "i"):
            violations.append(
                f"{rel_path}:{block_line}: disallowed HTML tag inside <pre><code>: {full}"
            )
            continue
        expected_literal = f"</{tag}>" if is_close else f"<{tag}>"
        if full != expected_literal:
            violations.append(
                f"{rel_path}:{block_line}: HTML tag inside <pre><code> must not carry attributes: {full}"
            )
            continue
        if not is_close:
            stack.append(tag)
        else:
            top = stack.pop() if stack else None
            if top != tag:
                expected_str = f"</{top}>" if top else "none"
                violations.append(
                    f"{rel_path}:{block_line}: mismatched closing tag </{tag}> "
                    f"(expected {expected_str})"
                )

    if stack:
        violations.append(
            f"{rel_path}:{block_line}: unclosed HTML tag(s) in <pre><code>: {', '.join(stack)}"
        )

    reversed_attrs = re.findall(r"<i><b>@[A-Za-z_][A-Za-z0-9_]*</b></i>", body)
    if reversed_attrs:
        violations.append(
            f"{rel_path}:{block_line}: reversed attribute nesting (use <b><i>@attr</i></b>): "
            f"{', '.join(reversed_attrs)}"
        )

    stripped = re.sub(r"</?(?:b|i)>", "", body)
    if "<" in stripped:
        violations.append(
            f"{rel_path}:{block_line}: unescaped '<' inside <pre><code>"
        )
    if ">" in stripped:
        violations.append(
            f"{rel_path}:{block_line}: unescaped '>' inside <pre><code>"
        )
    if re.search(r"&(?!lt;|gt;|amp;|quot;|#39;)", stripped):
        violations.append(
            f"{rel_path}:{block_line}: unescaped '&' inside <pre><code>"
        )
    return violations


def check_pre_code_highlighting(
    rel_path: str, content: str
) -> tuple[int, list[str]]:
    violations: list[str] = []
    for pm in re.finditer(r"<pre\b[^>]*>(?!<code>)", content, re.I):
        pline = content[: pm.start()].count("\n") + 1
        violations.append(
            f"{rel_path}:{pline}: <pre> tag without <code> (must use <pre><code>...</code></pre>)"
        )
    open_count = len(re.findall(r"<pre><code>", content))
    close_count = len(re.findall(r"</code></pre>", content))
    if open_count != close_count:
        violations.append(
            f"{rel_path}: mismatched <pre><code> ({open_count}) vs </code></pre> ({close_count})"
        )
        return 0, violations

    block_count = 0
    for m in re.finditer(r"<pre><code>([\s\S]*?)</code></pre>", content):
        block_count += 1
        block_line = content[: m.start()].count("\n") + 1
        body = m.group(1)

        if not re.search(r"<(?:b|i)>", body):
            violations.append(
                f"{rel_path}:{block_line}: <pre><code> block has no <b>/<i> syntax highlighting"
            )
            continue

        violations.extend(_check_tag_balance_and_escaping(rel_path, block_line, body))

        without_bold = re.sub(r"<b>(?:<i>)?[\s\S]*?(?:</i>)?</b>", "", body)
        for im in re.finditer(r"<i>([\s\S]*?)</i>", without_bold):
            if not im.group(1).lstrip().startswith(("//", "#!")):
                violations.append(
                    f"{rel_path}:{block_line}: standalone <i>...</i> must only wrap comments"
                )

        without_comments_and_strings = re.sub(r"<i>[\s\S]*?</i>", "", without_bold)
        without_comments_and_strings = re.sub(
            r'"(?:\\.|[^"\\])*"', '""', without_comments_and_strings
        )

        raw_comment = re.search(r"//[^\n]*", without_comments_and_strings)
        if raw_comment:
            violations.append(
                f"{rel_path}:{block_line}: unhighlighted comment(s): {raw_comment.group(0)}"
            )

        raw_attrs = sorted(
            set(re.findall(r"@[A-Za-z_][A-Za-z0-9_]*", without_comments_and_strings))
        )
        if raw_attrs:
            violations.append(
                f"{rel_path}:{block_line}: unhighlighted attribute(s): {', '.join(raw_attrs)}"
            )

        raw_atoms = sorted(
            set(re.findall(r"#[A-Za-z_][A-Za-z0-9_]*", without_comments_and_strings))
        )
        if raw_atoms:
            violations.append(
                f"{rel_path}:{block_line}: unhighlighted atom(s): {', '.join(raw_atoms)}"
            )

        for kw, kw_re in ZED_KEYWORD_PATTERNS:
            if kw_re.search(without_comments_and_strings):
                violations.append(
                    f"{rel_path}:{block_line}: unhighlighted Zed keyword/type "
                    f"'{kw}' (wrap in <b>{kw}</b>)"
                )

    return block_count, violations


# ---------------------------------------------------------------------------
# Check 3: Dotted Loop Fields, Strict if/for Semicolon Hygiene & Syntax Sanity
# ---------------------------------------------------------------------------

def check_zed_block_syntax(rel_path: str, block_line: int, code: str) -> list[str]:
    """Validate basic Zed structural syntax on any non-negative <pre><code> block."""
    stack: list[str] = []
    open_to_close = {"(": ")", "[": "]", "{": "}"}
    close_to_open = {")": "(", "]": "[", "}": "{"}
    for ch in code:
        if ch in open_to_close:
            stack.append(ch)
        elif ch in close_to_open:
            if not stack or stack[-1] != close_to_open[ch]:
                return [
                    f"{rel_path}:{block_line}: invalid Zed syntax in <pre><code> "
                    f"(unmatched closing delimiter {ch!r})"
                ]
            stack.pop()
    if stack:
        return [
            f"{rel_path}:{block_line}: invalid Zed syntax in <pre><code> "
            f"(unclosed delimiter(s): {''.join(stack)!r})"
        ]
    bad_op = INVALID_ADJACENT_OP_RE.search(code)
    if bad_op:
        return [
            f"{rel_path}:{block_line}: invalid Zed syntax in <pre><code> "
            f"(invalid operator sequence {bad_op.group(0)!r})"
        ]
    return []


def check_loop_fields_and_semicolons(
    rel_path: str, content: str
) -> tuple[int, int, list[str]]:
    """Verify dotted loop fields (.acc/.acc'), strict if/for semicolon hygiene, and syntax sanity.

    Returns (undotted_count, semi_violation_count, violations).
    """
    if _codemod is None:
        raise RuntimeError(
            "codemod_v091_grammar is unavailable; refusing to skip grammar cross-check"
        )

    violations: list[str] = []
    undotted_count = 0
    semi_count = 0

    inline_nonbound_semi_re = re.compile(
        r"(?:^|[;{])\s*(?:@[A-Za-z_][A-Za-z0-9_]*(?:\([^)]*\))?\s+)?"
        r"(?:if|for)\b[^{};=]*\{[^{}]*\}"
        r"(?:\s*else(?:\s+if\b[^{};=]*)?\s*\{[^{}]*\})*\s*;"
    )

    # 3a. Inline backtick code snippets
    for lineno, line in enumerate(content.splitlines(), 1):
        if _is_negative_example_line(line):
            continue
        for bm in re.finditer(r"`([^`]+)`", line):
            seg = bm.group(1)
            if "initial ." in seg:
                fields = re.findall(r"initial\s+\.([A-Za-z_][A-Za-z0-9_]*)", seg)
                after = seg.split("initial", 1)[1]
                for field in fields:
                    rest = re.sub(rf"\.{re.escape(field)}\b[^;]*;", "", after, count=1)
                    if re.search(
                        rf"(?<![.A-Za-z0-9_#@]){re.escape(field)}(?:'|\*\.|\s*[<>=!+\-*/])",
                        rest,
                    ):
                        undotted_count += 1
                        violations.append(
                            f"{rel_path}:{lineno}: stale inline undotted loop ref `{seg}`"
                        )
            if re.search(r"(?:^|[;{]\s*)(?:if|for)\b[^{}=;]*\{[^{}]*\}\s*;", seg):
                if not re.search(r"=\s*(?:if|for)\b", seg):
                    semi_count += 1
                    violations.append(
                        f"{rel_path}:{lineno}: forbidden trailing ';' on inline non-bound if/for `{seg}`"
                    )

    # 3b. Every <pre><code>...</code></pre> block
    for m in re.finditer(r"<pre><code>([\s\S]*?)</code></pre>", content):
        block_line = content[: m.start()].count("\n") + 1
        plain = _strip_tags_to_plain_zed(m.group(1))
        if _is_negative_example_block(plain):
            continue

        masked = "\n".join(
            "" if _is_negative_example_line(line) else line
            for line in plain.splitlines()
        )
        code = _strip_comments_and_strings_preserve_lines(masked)
        code_lines = code.split("\n")

        # Structural syntax sanity (catches unbalanced delimiters / nonsense non-Zed text)
        violations.extend(check_zed_block_syntax(rel_path, block_line, code))

        # Lexical loop-body check for undotted refs to `initial .field`
        block_undotted = 0
        for body, start_offset in _find_loop_bodies(code):
            lines = body.split("\n")
            dotted_fields: set[str] = set()
            for ln in lines:
                if not re.search(r"\binitial\b", ln):
                    continue
                lhs = ln.split("=", 1)[0]
                for fm in re.finditer(r"(?<![A-Za-z0-9_])\.([A-Za-z_][A-Za-z0-9_]*)", lhs):
                    dotted_fields.add(fm.group(1))
            if not dotted_fields:
                continue

            for idx, ln in enumerate(lines):
                abs_line = block_line + start_offset + idx
                for field in sorted(dotted_fields):
                    write_re = re.compile(
                        rf"(?<![.A-Za-z0-9_]){re.escape(field)}(?:'|\*\.)"
                    )
                    if write_re.search(ln):
                        block_undotted += 1
                        violations.append(
                            f"{rel_path}:{abs_line}: undotted write/mutating call on "
                            f"`initial .{field}` loop field (use `.{field}'` / `.{field}*.`)"
                        )
                        continue
                    check_target = (
                        ln.split("=", 1)[1]
                        if (re.search(r"\binitial\b", ln) and "=" in ln)
                        else ln
                    )
                    read_re = re.compile(
                        rf"(?<![.A-Za-z0-9_#@]){re.escape(field)}(?![A-Za-z0-9_']|\s*:(?!:))"
                    )
                    if read_re.search(check_target):
                        block_undotted += 1
                        violations.append(
                            f"{rel_path}:{abs_line}: undotted read of `initial .{field}` "
                            f"loop field (use `.{field}`)"
                        )

        # Semicolon hygiene: forbidden trailing `;` on non-bound if/for, stray `;;`/`; ;`/`{;`,
        # and missing `;` on single-line bound `x = if/for { ... }` followed by a statement.
        block_semi = 0
        prev_nonempty_trimmed = ""
        for idx, ln in enumerate(code_lines):
            abs_line = block_line + idx
            if re.search(r";\s*;", ln):
                block_semi += 1
                violations.append(
                    f"{rel_path}:{abs_line}: empty semicolon statement ';;' / '; ;' (E_SYN_EMPTY_STMT)"
                )
            elif prev_nonempty_trimmed.endswith(";") and ln.lstrip().startswith(";"):
                block_semi += 1
                violations.append(
                    f"{rel_path}:{abs_line}: stray leading ';' after previous ';' (E_SYN_EMPTY_STMT)"
                )
            if re.search(r"\{\s*;", ln):
                block_semi += 1
                violations.append(
                    f"{rel_path}:{abs_line}: stray empty ';' after '{{' (E_SYN_EMPTY_STMT)"
                )

            trimmed = ln.strip()
            prev_trimmed = code_lines[idx - 1].strip() if idx > 0 else ""
            is_bind_cont = prev_trimmed.endswith("=")

            if not is_bind_cont and (
                (
                    re.match(
                        r"^(?:@[A-Za-z_][A-Za-z0-9_]*(?:\([^)]*\))?\s+)?(?:if|for)\b",
                        trimmed,
                    )
                    and re.search(r"\}\s*;\s*$", trimmed)
                )
                or inline_nonbound_semi_re.search(trimmed)
            ):
                block_semi += 1
                violations.append(
                    f"{rel_path}:{abs_line}: forbidden trailing ';' after non-bound if/for (E_SYN_EMPTY_STMT)"
                )

            open_match = re.match(
                r"^(\s*)(?:@[A-Za-z_][A-Za-z0-9_]*(?:\([^)]*\))?\s+)?(if|for)\b", ln
            )
            if (
                not is_bind_cont
                and open_match
                and "{" in ln
                and not trimmed.endswith("}")
                and not trimmed.endswith("};")
            ):
                indent = re.escape(open_match.group(1))
                close_semi_re = re.compile(rf"^{indent}\}}\s*;\s*$")
                close_plain_re = re.compile(rf"^{indent}\}}\s*$")
                for j in range(idx + 1, len(code_lines)):
                    if close_semi_re.match(code_lines[j]):
                        block_semi += 1
                        violations.append(
                            f"{rel_path}:{block_line + j}: forbidden trailing ';' after "
                            f"non-bound `{open_match.group(2)}` block (E_SYN_EMPTY_STMT)"
                        )
                        break
                    if close_plain_re.match(code_lines[j]):
                        break

            # Bound `name = if ... { ... }` / `name = for ... { ... }` missing `;`
            # when followed by another non-closing statement line inside the same block.
            if re.match(
                r"^\s*(?:\.?[A-Za-z_][A-Za-z0-9_]*'?)\s*=\s*(?:if|for)\b.*\}\s*$",
                ln,
            ):
                next_nonempty = ""
                for j in range(idx + 1, len(code_lines)):
                    cand = code_lines[j].strip()
                    if cand:
                        next_nonempty = cand
                        break
                if next_nonempty and not next_nonempty.startswith(("}", "else")):
                    block_semi += 1
                    violations.append(
                        f"{rel_path}:{abs_line}: missing ';' on bound if/for expression"
                    )

            if trimmed:
                prev_nonempty_trimmed = trimmed

        # Cross-check with codemod_v091_grammar (mandatory; never silently skipped)
        _, st = _codemod.transform_source(masked)
        cm_undot = (
            st.dot_reads + st.dot_writes + st.dot_mut_calls + st.dot_unpunned
        )
        if cm_undot > 0 and block_undotted == 0:
            block_undotted += cm_undot
            violations.append(
                f"{rel_path}:{block_line}: {cm_undot} stale undotted loop-field ref(s) "
                "detected by codemod_v091_grammar"
            )
        if st.semi_stripped > 0 and block_semi == 0:
            block_semi += st.semi_stripped
            violations.append(
                f"{rel_path}:{block_line}: {st.semi_stripped} forbidden trailing ';' on "
                "non-bound if/for detected by codemod_v091_grammar"
            )

        undotted_count += block_undotted
        semi_count += block_semi

    return undotted_count, semi_count, violations


# ---------------------------------------------------------------------------
# Check 4: zedpl / ZedPL Branding (`@ZedLang` X Handle Only Exception)
# ---------------------------------------------------------------------------

def _scrub_allowed_x_handle_only(rel_path: str, line: str) -> str:
    """Remove only the exempt @ZedLang X/Twitter handle/URL, never the whole line."""
    scrubbed = EXEMPT_X_HANDLE_URL_RE.sub("", line)
    scrubbed = EXEMPT_X_HANDLE_RE.sub("", scrubbed)
    if rel_path == "README.md":
        scrubbed = scrubbed.replace("not ZedLang", "")
        scrubbed = scrubbed.replace(
            '"ZedLang" is used only in the official X/Twitter handle', ""
        )
    return scrubbed


def check_branding(rel_path: str, content: str) -> list[str]:
    violations: list[str] = []
    for lineno, line in enumerate(content.splitlines(), 1):
        scrubbed = _scrub_allowed_x_handle_only(rel_path, line)
        raw_matches: list[tuple[int, int, str, str]] = []
        for pat_name, pat in BRANDING_PATTERNS:
            for m in pat.finditer(scrubbed):
                raw_matches.append((m.start(), m.end(), pat_name, m.group(0)))
        for _, _, pat_name, matched in _dedupe_overlapping_spans(raw_matches):
            violations.append(
                f"{rel_path}:{lineno}: deprecated 'zedlang' branding ({pat_name}: {matched!r}); "
                "use 'zedpl'/'ZedPL' (sole exception: @ZedLang X handle)"
            )
    return violations


# ---------------------------------------------------------------------------
# Check 5: `zedc check` Compilation of Complete Standalone Examples
# ---------------------------------------------------------------------------

def resolve_zedc_binary(
    repo_root: Path, explicit: str | None = None
) -> tuple[Path | None, str | None]:
    """Locate a `zedc` binary for compiling complete doc examples."""
    if explicit:
        p = Path(explicit).expanduser()
        if p.is_file() and os.access(p, os.X_OK):
            return p.resolve(), None
        return None, f"explicit --zedc binary not found or not executable: {explicit}"

    env_zedc = os.environ.get("ZEDC")
    if env_zedc:
        p = Path(env_zedc).expanduser()
        if p.is_file() and os.access(p, os.X_OK):
            return p.resolve(), None

    on_path = shutil.which("zedc")
    if on_path:
        return Path(on_path).resolve(), None

    for cand in (
        repo_root / "target" / "release" / "zedc",
        repo_root / "target" / "debug" / "zedc",
        repo_root / "build" / "zedc",
    ):
        if cand.is_file() and os.access(cand, os.X_OK):
            return cand.resolve(), None

    return None, None


def is_complete_zed_example(plain: str) -> bool:
    """Return True iff `plain` is a standalone, non-negative Zed program with `main(`."""
    if _is_negative_example_block(plain):
        return False
    if any(_is_negative_example_line(ln) for ln in plain.splitlines()):
        return False
    code = _strip_comments_and_strings_preserve_lines(plain)
    if "..." in code:
        return False
    if re.search(r"^\s*import\b", code, re.M):
        return False
    return re.search(r"^\s*main\s*\(", code, re.M) is not None


def check_complete_examples_with_zedc(
    rel_path: str, content: str, zedc_bin: Path
) -> tuple[int, list[str]]:
    """Run `zedc check` on every complete standalone `<pre><code>` example in `content`."""
    checked = 0
    violations: list[str] = []
    candidates: list[tuple[int, str]] = []
    for m in re.finditer(r"<pre><code>([\s\S]*?)</code></pre>", content):
        block_line = content[: m.start()].count("\n") + 1
        plain = _strip_tags_to_plain_zed(m.group(1))
        if is_complete_zed_example(plain):
            candidates.append((block_line, plain))

    if not candidates:
        return 0, violations

    with tempfile.TemporaryDirectory(prefix="zed_evergreen_check_") as tmp_dir:
        tmp_root = Path(tmp_dir)
        for idx, (block_line, plain) in enumerate(candidates):
            checked += 1
            src_path = tmp_root / f"example_{idx}.zed"
            src_path.write_text(plain, encoding="utf-8")
            try:
                proc = subprocess.run(
                    [str(zedc_bin), "check", str(src_path)],
                    capture_output=True,
                    text=True,
                    timeout=15,
                    check=False,
                )
            except Exception as exc:
                violations.append(
                    f"{rel_path}:{block_line}: zedc check failed to run: {exc}"
                )
                continue
            if proc.returncode != 0:
                raw_err = (proc.stderr or proc.stdout).strip()
                first_err = raw_err.splitlines()[0] if raw_err else f"rc={proc.returncode}"
                violations.append(
                    f"{rel_path}:{block_line}: zedc check failed on complete example: {first_err}"
                )
    return checked, violations


# ---------------------------------------------------------------------------
# Full Repository Audit
# ---------------------------------------------------------------------------

def audit_repo(
    repo_root: Path,
    zedc_bin: Path | None = None,
    allow_missing_zedc: bool = False,
    require_zedc: bool | None = None,
) -> dict[str, Any]:
    t0 = time.monotonic()
    evergreen_docs, excluded_docs = collect_target_markdown_files(repo_root)

    version_violations: list[str] = []
    raw_fence_violations: list[str] = []
    highlight_violations: list[str] = []
    loop_semi_violations: list[str] = []
    branding_violations: list[str] = []
    compile_violations: list[str] = []

    if _codemod is None:
        loop_semi_violations.append(
            "codemod_v091_grammar failed to import; grammar cross-check disabled"
        )

    must_have_zedc = bool(require_zedc) if require_zedc is not None else not allow_missing_zedc
    if must_have_zedc and zedc_bin is None:
        compile_violations.append(
            "zedc binary not found; 5_complete_examples_zedc_check not run "
            "(pass --zedc <path> or --allow-missing-zedc)"
        )

    pre_code_blocks_total = 0
    complete_examples_checked = 0
    undotted_total = 0
    semi_total = 0
    readme_has_zedpl = False

    per_scope_counts = {
        "README.md": 0,
        "INSTALL.md": 0,
        "BOOTSTRAP.md": 0,
        "design": 0,
        "docs": 0,
    }

    for abs_path, rel in evergreen_docs:
        if rel in per_scope_counts:
            per_scope_counts[rel] += 1
        elif rel.startswith("design/"):
            per_scope_counts["design"] += 1
        elif rel.startswith("docs/"):
            per_scope_counts["docs"] += 1

        content = abs_path.read_text(encoding="utf-8")
        if rel == "README.md" and re.search(r"\bzedpl\b", content, re.I):
            readme_has_zedpl = True

        version_violations.extend(check_version_free(rel, content))
        raw_fence_violations.extend(check_no_raw_zed_fences(rel, content))
        blocks, hl_viols = check_pre_code_highlighting(rel, content)
        pre_code_blocks_total += blocks
        highlight_violations.extend(hl_viols)
        if _codemod is not None:
            undot, semi, ls_viols = check_loop_fields_and_semicolons(rel, content)
            undotted_total += undot
            semi_total += semi
            loop_semi_violations.extend(ls_viols)
        branding_violations.extend(check_branding(rel, content))
        if zedc_bin is not None:
            checked_n, cmp_viols = check_complete_examples_with_zedc(rel, content, zedc_bin)
            complete_examples_checked += checked_n
            compile_violations.extend(cmp_viols)

    # Also enforce branding (check 4) across excluded release notes so @ZedLang
    # remains the sole exception everywhere under README.md, design/, and docs/.
    for rel in excluded_docs:
        content = (repo_root / rel).read_text(encoding="utf-8")
        branding_violations.extend(check_branding(rel, content))

    if not readme_has_zedpl:
        branding_violations.append("README.md: missing 'zedpl'/'ZedPL' branding")

    all_violations = (
        version_violations
        + raw_fence_violations
        + highlight_violations
        + loop_semi_violations
        + branding_violations
        + compile_violations
    )
    elapsed_ms = round((time.monotonic() - t0) * 1000.0, 1)

    return {
        "status": "PASS" if not all_violations else "FAIL",
        "ok": len(all_violations) == 0,
        "elapsed_ms": elapsed_ms,
        "codemod_crosscheck_enabled": _codemod is not None,
        "files_scanned": {
            "evergreen_total": len(evergreen_docs),
            "by_scope": per_scope_counts,
            "excluded_release_notes_or_changelogs": excluded_docs,
        },
        "pre_code_blocks_checked": pre_code_blocks_total,
        "checks": {
            "1_version_free_evergreen_docs": {
                "ok": len(version_violations) == 0,
                "violations": len(version_violations),
            },
            "2_syntax_highlighted_pre_code_and_zero_raw_zed_fences": {
                "ok": len(raw_fence_violations) == 0 and len(highlight_violations) == 0,
                "raw_zed_fences": len(raw_fence_violations),
                "highlight_violations": len(highlight_violations),
                "pre_code_blocks_checked": pre_code_blocks_total,
            },
            "3_dotted_loop_fields_and_if_for_semicolon_hygiene": {
                "ok": len(loop_semi_violations) == 0,
                "stale_undotted_loop_refs": undotted_total,
                "if_for_semicolon_violations": semi_total,
            },
            "4_zedpl_branding_only_zedlang_x_handle_exception": {
                "ok": len(branding_violations) == 0,
                "readme_has_zedpl": readme_has_zedpl,
                "violations": len(branding_violations),
            },
            "5_complete_examples_zedc_check": {
                "status": (
                    "not run"
                    if zedc_bin is None
                    else ("PASS" if len(compile_violations) == 0 else "FAIL")
                ),
                "ok": (
                    (False if must_have_zedc else None)
                    if zedc_bin is None
                    else (len(compile_violations) == 0)
                ),
                "ran": zedc_bin is not None,
                "zedc_bin": str(zedc_bin) if zedc_bin is not None else None,
                "complete_examples_checked": complete_examples_checked,
                "violations": len(compile_violations),
            },
        },
        "violations": all_violations,
    }


# ---------------------------------------------------------------------------
# Built-in Self-Test (RED-then-GREEN Fail-Closed Proof)
# ---------------------------------------------------------------------------

def run_self_test(zedc_bin: Path | None = None) -> dict[str, Any]:
    cases: list[tuple[str, bool, str]] = []

    def check(name: str, cond: bool, detail: str = "") -> None:
        cases.append((name, cond, detail))

    # 0. Codemod fail-closed import check
    codemod_err_raised = False
    try:
        load_codemod("_nonexistent_codemod_v091_missing_")
    except ImportError:
        codemod_err_raised = True
    check("codemod_red_missing_import_raises", codemod_err_raised)

    # 1. Version-free checks
    check(
        "ver_red_inline_semver",
        len(check_version_free("docs/guide.md", "New in v0.9.1: dotted fields.")) == 1,
    )
    check(
        "ver_red_bare_semver",
        len(check_version_free("design/spec.md", "Targets 0.9.1 release.")) == 1,
    )
    check(
        "ver_red_bare_0_10_2",
        len(check_version_free("docs/a.md", "Targets 0.10.2 release.")) == 1,
    )
    check(
        "ver_red_bare_0_9",
        len(check_version_free("docs/a.md", "Targets 0.9 release.")) == 1,
    )
    check(
        "ver_red_zed_1_0",
        len(check_version_free("docs/a.md", "Zed 1.0 ships today.")) == 1,
    )
    check(
        "ver_red_zedc_1_2_3",
        len(check_version_free("docs/a.md", "Upgrade zedc 1.2.3 now.")) == 1,
    )
    check(
        "ver_red_prefixed_zed",
        len(check_version_free("README.md", "zedc v1.0 supports WASI.")) == 1,
    )
    check(
        "ver_red_pre_tag",
        len(check_version_free("docs/a.md", "pre-v0.9.1 checklist")) == 1,
    )
    check(
        "ver_green_external_protocols",
        check_version_free(
            "docs/a.md",
            "ZABI v1, OCP MX v1.0, DLPack v1.0, Safe Pickle v0-5, 10.0.0.12:5432, "
            "x86-64 v3+, v* tags, pure-Zed 7-target backend, 0.9 MB.",
        )
        == [],
    )
    # W67 RED: previously missed version texts
    check("w67_red_released_as_v1_0_dot", len(check_version_free("docs/a.md", "Released as v1.0.")) == 1)
    check("w67_red_ships_in_0_9_1_dot", len(check_version_free("docs/a.md", "It ships in 0.9.1.")) == 1)
    check("w67_red_zed_1", len(check_version_free("docs/a.md", "Zed 1")) == 1)
    check("w67_red_zed_version_1_0", len(check_version_free("docs/a.md", "Zed version 1.0")) == 1)
    check("w67_red_zedc_tarball", len(check_version_free("docs/a.md", "zedc-1.2.3.tar.gz")) == 1)
    check("w67_red_0_10_release", len(check_version_free("docs/a.md", "0.10 release")) == 1)
    # W67 GREEN: previously false-positive allowed texts
    check(
        "w67_green_external_and_floats",
        check_version_free(
            "docs/a.md",
            "xxhash 0.8.3 library, a probability of 0.9 or more, lr = 0.9, "
            "libzstd 0.7, added in v3.2 of the RISC-V spec, x86 since 4.18.",
        )
        == [],
    )
    # W67 RED: list-indented fence, blockquote fence, and <pre> without <code>
    check(
        "w67_red_list_indented_zed_fence",
        len(check_no_raw_zed_fences("docs/a.md", "- item:\n    ```zed\n    main() -> int = 0;\n    ```\n")) == 1,
    )
    check(
        "w67_red_blockquote_zed_fence",
        len(check_no_raw_zed_fences("docs/a.md", "> ```zed\n> main() -> int = 0;\n> ```\n")) == 1,
    )
    _, v_pre_nocode = check_pre_code_highlighting("docs/a.md", "<pre>main() -&gt; <b>int</b> = 0;</pre>")
    check("w67_red_pre_without_code", len(v_pre_nocode) >= 1)
    check("ver_exclude_changelog", is_excluded_version_doc("CHANGELOG.md") is True)
    check(
        "ver_exclude_release_notes",
        is_excluded_version_doc("docs/RELEASE_NOTES_v0.9.1.md") is True,
    )
    check(
        "ver_include_release_dist_setup",
        is_excluded_version_doc("docs/RELEASE_DISTRIBUTION_SETUP.md") is False,
    )

    # 2. Highlighting & CommonMark fenced code block checks
    check(
        "hl_red_raw_zed_fence",
        len(check_no_raw_zed_fences("docs/a.md", "```zed\nmain() -> int = 0;\n```\n")) == 1,
    )
    check(
        "hl_red_bare_fence_no_lang",
        len(check_no_raw_zed_fences("docs/a.md", "```\nmain() -> int = 0;\n```\n")) == 1,
    )
    check(
        "hl_red_tilde_zed_fence",
        len(check_no_raw_zed_fences("docs/a.md", "~~~zed\nmain() -> int = 0;\n~~~\n")) == 1,
    )
    check(
        "hl_red_brace_dot_zed_fence",
        len(check_no_raw_zed_fences("docs/a.md", "```{.zed}\nmain() -> int = 0;\n```\n")) == 1,
    )
    check(
        "hl_green_bash_fence",
        check_no_raw_zed_fences("docs/a.md", "```bash\nzedc check foo.zed\n```\n") == [],
    )
    _, v_no_tags = check_pre_code_highlighting("docs/a.md", "<pre><code>x = 1 + 2;</code></pre>")
    check("hl_red_unhighlighted_pre_code", len(v_no_tags) >= 1)
    _, v_unhl_kw = check_pre_code_highlighting(
        "docs/a.md", "<pre><code><b>if</b> ok { return 1; }</code></pre>"
    )
    check("hl_red_unhighlighted_keyword", any("'return'" in v for v in v_unhl_kw))
    _, v_bad_tag = check_pre_code_highlighting(
        "docs/a.md", "<pre><code><span><b>if</b></span></code></pre>"
    )
    check("hl_red_disallowed_html_tag", len(v_bad_tag) >= 1)
    _, v_good_hl = check_pre_code_highlighting(
        "docs/a.md",
        "<pre><code><i>// Clean example</i>\n<b>if</b> ok { <b>return</b> 1; }</code></pre>",
    )
    check("hl_green_valid_pre_code", v_good_hl == [])

    # 3. Dotted loop fields, if/for semicolons, spaced `; ;`, and nonsense Zed syntax
    good_loop = (
        "<pre><code>r = <b>loop</b> i {\n"
        "    <b>initial</b> .acc = 0;\n"
        "    <b>while</b> .acc &lt; 10;\n"
        "    <b>if</b> i <b>mod</b> 2 == 0 { .acc' = .acc + i; }\n"
        "}; r.acc</code></pre>"
    )
    u_ok, s_ok, v_ok = check_loop_fields_and_semicolons("docs/a.md", good_loop)
    check("loop_green_dotted", u_ok == 0 and s_ok == 0 and v_ok == [])

    bad_loop_write = (
        "<pre><code><b>loop</b> i { <b>initial</b> .acc = 0; <b>while</b> i &lt; 3; "
        "acc' = .acc + 1; }</code></pre>"
    )
    u_bw, _, _ = check_loop_fields_and_semicolons("docs/a.md", bad_loop_write)
    check("loop_red_undotted_write", u_bw >= 1)

    bad_loop_read = (
        "<pre><code><b>loop</b> i { <b>initial</b> .acc = 0; <b>while</b> acc &lt; 3; "
        ".acc' = acc + 1; }</code></pre>"
    )
    u_br, _, _ = check_loop_fields_and_semicolons("docs/a.md", bad_loop_read)
    check("loop_red_undotted_read", u_br >= 1)

    bad_if_semi = "<pre><code>f(c: <b>bool</b>) { <b>if</b> c { g(); }; }</code></pre>"
    _, s_bi, _ = check_loop_fields_and_semicolons("docs/a.md", bad_if_semi)
    check("semi_red_nonbound_if_trailing", s_bi >= 1)

    bad_for_semi = "<pre><code>f(xs: [<b>int</b>]) { <b>for</b> x <b>in</b> xs { h(x); }; }</code></pre>"
    _, s_bf, _ = check_loop_fields_and_semicolons("docs/a.md", bad_for_semi)
    check("semi_red_nonbound_for_trailing", s_bf >= 1)

    bad_spaced_semi = "<pre><code><b>if</b> c { x = 1; ; }</code></pre>"
    _, s_sp, v_sp = check_loop_fields_and_semicolons("docs/a.md", bad_spaced_semi)
    check("semi_red_spaced_double_semi", s_sp == 1 and len(v_sp) == 1)

    bad_nonsense = "<pre><code><b>if</b> ((( nonsense ]] +* 5</code></pre>"
    _, _, v_ns = check_loop_fields_and_semicolons("docs/a.md", bad_nonsense)
    check("syntax_red_nonsense_zed", len(v_ns) == 1)

    bad_bound_missing = (
        "<pre><code>f(c: <b>bool</b>) -&gt; <b>int</b> {\n"
        "    v = <b>if</b> c { 1 } <b>else</b> { 2 }\n"
        "    v + 1\n"
        "}</code></pre>"
    )
    _, s_bm, _ = check_loop_fields_and_semicolons("docs/a.md", bad_bound_missing)
    check("semi_red_bound_if_missing", s_bm >= 1)

    good_bound_and_nonbound = (
        "<pre><code>f(c: <b>bool</b>, xs: [<b>int</b>]) -&gt; <b>int</b> {\n"
        "    <b>if</b> c { g(); }\n"
        "    <b>for</b> x <b>in</b> xs { h(x); }\n"
        "    v = <b>if</b> c { 1 } <b>else</b> { 2 };\n"
        "    ys = <b>for</b> x <b>in</b> xs { x + 1 };\n"
        "    v + ys.len\n"
        "}</code></pre>"
    )
    u_g, s_g, v_g = check_loop_fields_and_semicolons("docs/a.md", good_bound_and_nonbound)
    check("semi_green_valid_if_for", u_g == 0 and s_g == 0 and v_g == [])

    # 4. Branding checks (exempt ONLY the @ZedLang handle, never the whole line)
    check(
        "brand_red_zedlang_body",
        len(check_branding("docs/guide.md", "Visit https://zedlang.org for ZedLang docs.")) == 2,
    )
    check(
        "brand_red_zed_lang_hyphen",
        len(check_branding("design/spec.md", "The zed-lang compiler.")) == 1,
    )
    check(
        "brand_red_zed_lang_space_with_handle",
        len(check_branding("docs/a.md", "Follow @ZedLang for Zed Lang updates.")) == 1,
    )
    check(
        "brand_red_zedlang_org_ident_with_handle",
        len(check_branding("docs/a.md", "Follow @ZedLang and zedlang_org.")) == 1,
    )
    check(
        "brand_red_zedlang_url_with_handle",
        len(check_branding("docs/a.md", "Follow @ZedLang at https://zedlang.org.")) == 1,
    )
    check(
        "brand_green_x_handle_exception",
        check_branding("README.md", "Follow us on X at [@ZedLang](https://twitter.com/ZedLang).") == [],
    )
    check(
        "brand_green_vscode_ext_id",
        check_branding("docs/CLI_REFERENCE.md", "`zedpl.zed-language-server`") == [],
    )
    check(
        "brand_green_zedpl",
        check_branding("docs/README.md", "Welcome to ZedPL (`zedpl`) documentation.") == [],
    )

    # 5. Complete example compilation via zedc check (when zedc_bin provided)
    if zedc_bin is not None:
        n_ok, v_ok_ex = check_complete_examples_with_zedc(
            "docs/a.md",
            "<pre><code>main() -&gt; <b>int</b> = 0;</code></pre>",
            zedc_bin,
        )
        check("compile_green_complete_example", n_ok == 1 and v_ok_ex == [])
        n_bad, v_bad_ex = check_complete_examples_with_zedc(
            "docs/a.md",
            "<pre><code>main() -&gt; <b>int</b> { <b>if</b> ((( nonsense ]] +* 5 }</code></pre>",
            zedc_bin,
        )
        check("compile_red_broken_complete_example", n_bad == 1 and len(v_bad_ex) == 1)

    # 6. P87 missing-zedc fail-closed & --allow-missing-zedc opt-out checks
    with tempfile.TemporaryDirectory(prefix="zed_evergreen_p87_") as td:
        td_root = Path(td)
        (td_root / "README.md").write_text(
            "# ZedPL\n\nWelcome to ZedPL (`zedpl`).\n\n"
            "<pre><code>main() -&gt; <b>int</b> = 0;</code></pre>\n",
            encoding="utf-8",
        )
        res_default = audit_repo(td_root, zedc_bin=None)
        c5_default = res_default["checks"]["5_complete_examples_zedc_check"]
        check(
            "p87_red_missing_zedc_fails_by_default",
            res_default["ok"] is False
            and res_default["status"] == "FAIL"
            and c5_default["status"] == "not run"
            and c5_default["ok"] is False
            and c5_default["ran"] is False,
        )
        res_allowed = audit_repo(td_root, zedc_bin=None, allow_missing_zedc=True)
        c5_allowed = res_allowed["checks"]["5_complete_examples_zedc_check"]
        check(
            "p87_green_allow_missing_zedc_reports_not_run",
            res_allowed["ok"] is True
            and res_allowed["status"] == "PASS"
            and c5_allowed["status"] == "not run"
            and c5_allowed["ok"] is None
            and c5_allowed["ran"] is False,
        )

    # 7. --zedc resolution & forwarding checks (offline mock compiler)
    with tempfile.TemporaryDirectory(prefix="zed_evergreen_zedc_fwd_") as td_fwd:
        fwd_root = Path(td_fwd)
        (fwd_root / "README.md").write_text(
            "# ZedPL\n\nWelcome to ZedPL (`zedpl`).\n\n"
            "<pre><code>main() -&gt; <b>int</b> = 0;</code></pre>\n",
            encoding="utf-8",
        )
        missing_bin, missing_err = resolve_zedc_binary(
            fwd_root, str(fwd_root / "no_such_zedc")
        )
        check(
            "zedc_fwd_red_missing_explicit_binary",
            missing_bin is None and missing_err is not None,
        )
        non_exec = fwd_root / "non_exec_zedc"
        non_exec.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
        os.chmod(non_exec, 0o644)
        ne_bin, ne_err = resolve_zedc_binary(fwd_root, str(non_exec))
        check(
            "zedc_fwd_red_non_executable_explicit_binary",
            ne_bin is None and ne_err is not None,
        )
        log_file = fwd_root / "invocations.log"
        mock_ok = fwd_root / "mock_zedc_ok.sh"
        mock_ok.write_text(
            f"#!/bin/sh\nprintf '%s\\n' \"$*\" >> {str(log_file)!r}\nexit 0\n",
            encoding="utf-8",
        )
        os.chmod(mock_ok, 0o755)
        ok_bin, ok_err = resolve_zedc_binary(fwd_root, str(mock_ok))
        check(
            "zedc_fwd_green_resolve_explicit_binary",
            ok_err is None and ok_bin == mock_ok.resolve(),
        )
        res_ok = audit_repo(fwd_root, zedc_bin=ok_bin)
        c5_ok = res_ok["checks"]["5_complete_examples_zedc_check"]
        logged_lines = (
            log_file.read_text(encoding="utf-8").splitlines()
            if log_file.is_file()
            else []
        )
        check(
            "zedc_fwd_green_runs_check_and_passes",
            res_ok["ok"] is True
            and c5_ok["status"] == "PASS"
            and c5_ok["ran"] is True
            and c5_ok["complete_examples_checked"] == 1
            and len(logged_lines) == 1
            and logged_lines[0].startswith("check "),
        )
        mock_fail = fwd_root / "mock_zedc_fail.sh"
        mock_fail.write_text(
            "#!/bin/sh\necho 'E_SYN_TEST: simulated failure' >&2\nexit 1\n",
            encoding="utf-8",
        )
        os.chmod(mock_fail, 0o755)
        res_fail = audit_repo(fwd_root, zedc_bin=mock_fail.resolve())
        c5_fail = res_fail["checks"]["5_complete_examples_zedc_check"]
        check(
            "zedc_fwd_red_nonzero_compiler_exit_fails",
            res_fail["ok"] is False
            and c5_fail["status"] == "FAIL"
            and c5_fail["violations"] == 1,
        )

    failed = [name for name, ok, _ in cases if not ok]
    return {
        "ok": len(failed) == 0,
        "total_cases": len(cases),
        "passed": len(cases) - len(failed),
        "failed": failed,
    }


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--repo-root",
        default=str(SCRIPT_DIR.parent),
        help="Repository root directory (default: parent of scripts/).",
    )
    ap.add_argument(
        "--zedc",
        default=None,
        help="Path to zedc compiler binary for `zedc check` on complete examples.",
    )
    ap.add_argument(
        "--require-zedc",
        action="store_true",
        help="Fail if no `zedc` binary is available to compile complete examples (default).",
    )
    ap.add_argument(
        "--allow-missing-zedc",
        action="store_true",
        help="Allow audit to pass when no `zedc` binary is found (still reports check 5 as 'not run').",
    )
    ap.add_argument(
        "--self-test",
        action="store_true",
        help="Run built-in RED-then-GREEN positive/negative unit tests before auditing.",
    )
    ap.add_argument(
        "--self-test-only",
        action="store_true",
        help="Run only the built-in self-tests without scanning the repository.",
    )
    ap.add_argument(
        "--compact",
        action="store_true",
        help="Emit single-line compact JSON output.",
    )
    return ap.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    repo_root = Path(args.repo_root).resolve()
    zedc_bin, zedc_err = resolve_zedc_binary(repo_root, args.zedc)
    payload: dict[str, Any] = {}
    ok = True

    if zedc_err is not None:
        payload["error"] = zedc_err
        payload["ok"] = False
        payload["status"] = "FAIL"
        if args.compact:
            print(json.dumps(payload, separators=(",", ":")))
        else:
            print(json.dumps(payload, indent=2))
        return 1

    if args.self_test or args.self_test_only:
        st = run_self_test(zedc_bin=zedc_bin)
        payload["self_test"] = st
        if not st["ok"]:
            ok = False

    if args.require_zedc and args.allow_missing_zedc:
        payload["error"] = "--require-zedc and --allow-missing-zedc cannot be combined"
        payload["ok"] = False
        payload["status"] = "FAIL"
        if args.compact:
            print(json.dumps(payload, separators=(",", ":")))
        else:
            print(json.dumps(payload, indent=2))
        return 1

    if not args.self_test_only:
        audit = audit_repo(
            repo_root, zedc_bin=zedc_bin, allow_missing_zedc=args.allow_missing_zedc
        )
        payload["audit"] = audit
        if not audit["ok"]:
            ok = False

    payload["ok"] = ok
    payload["status"] = "PASS" if ok else "FAIL"

    if args.compact:
        print(json.dumps(payload, separators=(",", ":")))
    else:
        print(json.dumps(payload, indent=2))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
