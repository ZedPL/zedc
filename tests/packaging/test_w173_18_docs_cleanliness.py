#!/usr/bin/env python3
"""Wave 173 Docs, README & HTML Highlighting Cleanliness Audit Test.

Audits `README.md` and ALL `.md` files under `docs/` (excluding release notes
and changelogs from the version-number check) for:
  1. Zero stray version numbers (e.g. `v0.9.x`, `0.8`, `since 0.9`, `Zed v0.9`,
     `pre-v0.9.1`), while allowing legitimate protocol, schema, ISA, OS, float,
     section, and binary-size tokens (`ZABI v1`, `zedc.*.v1`, `v2+`/`v3+`/`v4+`,
     `ubuntu-24.04-arm`, `v*`, `0.9\\text{ MB}`, `§10.0`, `0.0`).
  2. All Zed code examples use mandatory `.acc`/`.acc'` on `initial .<field>`
     loops and strict `;` hygiene (zero `;;`, `{;`, or trailing `;` after
     non-bound `if`/`for` statements; zero missing `;` on bound `if`/`for`
     followed by another statement; balanced delimiters; zero raw ```zed or
     bare untagged code fences).
  3. Consistent `<b>`/`<i>` HTML `<pre><code>` syntax highlighting across all
     HTML pre blocks (balanced bare `<b>`/`<i>` tags only, `<b><i>@attr</i></b>`,
     `<b>#atom</b>`, `<i>// comment</i>`, bold Zed keywords/builtin types,
     proper `&lt;`/`&gt;`/`&amp;` escaping, and `<= 110` decoded columns).
  4. Positive and negative Red-Then-Green (RTG) self-tests using
     `tempfile.TemporaryDirectory()` (never fixed `/tmp` paths).
"""

from __future__ import annotations

import html
from pathlib import Path
import re
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parents[2]
DOCS_ROOT = REPO_ROOT / "docs"
README_PATH = REPO_ROOT / "README.md"

MAX_PRE_CODE_COLS = 110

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

_VER_END = r"(?![A-Za-z0-9_-]|\.\d)"

STRAY_VERSION_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("inline_zed_semver", re.compile(r"\bv0\.\d+(?:\.\d+)*\+?" + _VER_END)),
    ("bare_zed_semver", re.compile(r"(?<![0-9.])0\.[789]\.\d+\+?" + _VER_END)),
    (
        "bare_zed_minor_with_x",
        re.compile(r"(?<![0-9.])v?0\.[789]\.x\+?" + _VER_END, re.I),
    ),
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
        "temporal_version_phrase",
        re.compile(
            r"\b(?:since|as of|starting in|new in|added in|introduced in|"
            r"removed in|deprecated in|planned for|releases?|released(?:\s+as)?|"
            r"ships\s+in)\s+(?:v\d+(?:\.\d+)*|0\.[789](?:\.\d+)*)\+?"
            + _VER_END,
            re.I,
        ),
    ),
    (
        "pre_version_tag",
        re.compile(r"\bpre-v?\d+(?:\.\d+)*\+?" + _VER_END, re.I),
    ),
)

_PRE_OPEN_NO_CODE_RE = re.compile(r"<pre\b[^>]*>(?!<code>)", re.I)
_PRE_CODE_RE = re.compile(r"<pre><code>([\s\S]*?)</code></pre>")
_HTML_TAG_RE = re.compile(r"<(/?)([A-Za-z][A-Za-z0-9]*)\b[^>]*>")
_REVERSED_ATTR_RE = re.compile(r"<i><b>@[A-Za-z_][A-Za-z0-9_]*</b></i>")
_INLINE_NONBOUND_SEMI_RE = re.compile(
    r"(?:^|[;{])\s*(?:@[A-Za-z_][A-Za-z0-9_]*(?:\([^)]*\))?\s+)?"
    r"(?:if|for)\b[^{};=]*\{[^{}]*\}(?:\s*else(?:\s+if\b[^{};=]*)?\s*\{[^{}]*\})*\s*;"
)
_COMMONMARK_FENCE_OPEN_RE = re.compile(r"^[ ]{0,3}(`{3,}|~{3,})(.*)$")

NEGATIVE_EXAMPLE_MARKERS: tuple[str, ...] = (
    "✗",
    "REJECTED",
    "E_SYN_EMPTY_STMT",
    "E_SYN_UNDOTTED_FIELD_REF",
)


def is_version_excluded_doc(rel_posix: str) -> bool:
    """Return True for release notes, changelogs, and internal audit logs."""
    if rel_posix.startswith("docs/site/runtime/"):
        return True
    name = Path(rel_posix).name
    return (
        name.startswith("RELEASE_NOTES")
        or name.startswith("CHANGELOG")
        or name in {"CLAUDE_AUDIT.md", "CODEX_AUDIT.md"}
    )


def collect_docs_and_readme(
    repo_root: Path = REPO_ROOT,
) -> tuple[list[tuple[Path, str]], list[tuple[Path, str]]]:
    """Return (evergreen_files, excluded_release_note_files) for README.md and docs/**/*.md."""
    evergreen: list[tuple[Path, str]] = []
    excluded: list[tuple[Path, str]] = []

    readme = repo_root / "README.md"
    if readme.is_file():
        evergreen.append((readme, "README.md"))

    docs_dir = repo_root / "docs"
    if docs_dir.is_dir():
        for abs_path in sorted(docs_dir.rglob("*.md")):
            if not abs_path.is_file():
                continue
            rel = abs_path.relative_to(repo_root).as_posix()
            if is_version_excluded_doc(rel):
                excluded.append((abs_path, rel))
            else:
                evergreen.append((abs_path, rel))

    return evergreen, excluded


def strip_tags_to_plain_zed(body: str) -> str:
    """Strip <b>/<i> markup and unescape HTML entities."""
    return html.unescape(re.sub(r"</?(?:b|i)>", "", body))


def is_negative_example_line(line: str) -> bool:
    """Return True if a code line is explicitly marked as an invalid example."""
    return any(tok in line for tok in NEGATIVE_EXAMPLE_MARKERS)


def is_negative_example_block(plain: str) -> bool:
    """Return True if a code block starts with an invalid-example marker."""
    first = plain.lstrip().splitlines()[0] if plain.strip() else ""
    return bool(re.match(r"^//\s*✗", first))


def strip_comments_and_strings_preserve_lines(src: str) -> str:
    """Strip // comments and string literal contents while preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        if src[i] == "/" and i + 1 < n and src[i + 1] == "/":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i] == '"':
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
        out.append(src[i])
        i += 1
    return "".join(out)


def find_loop_bodies(code: str) -> list[tuple[str, int]]:
    """Return list of (loop_body, start_line_offset) tuples."""
    bodies: list[tuple[str, int]] = []
    for m in re.finditer(r"\bloop\b(?:\s+[A-Za-z_][A-Za-z0-9_]*)?\s*\{", code):
        open_idx = code.index("{", m.start())
        depth = 0
        end_idx = -1
        for idx in range(open_idx, len(code)):
            ch = code[idx]
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth == 0:
                    end_idx = idx
                    break
        if end_idx != -1:
            line_off = code[:open_idx].count("\n")
            bodies.append((code[open_idx + 1 : end_idx], line_off))
    return bodies


def check_stray_versions(rel_path: str, content: str) -> list[str]:
    """Check an evergreen markdown document for stray Zed version numbers."""
    violations: list[str] = []
    for lineno, line in enumerate(content.splitlines(), 1):
        for name, pattern in STRAY_VERSION_PATTERNS:
            for m in pattern.finditer(line):
                violations.append(
                    f"{rel_path}:{lineno}: stray version reference ({name}): {m.group(0)!r}"
                )
    return violations


def _strip_fence_container_prefix(line: str) -> str:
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


def check_no_raw_zed_or_bare_fences(rel_path: str, content: str) -> list[str]:
    """Reject raw ```zed / ~~~zed / ```{.zed} fences and untagged bare fences."""
    violations: list[str] = []
    lines = content.splitlines()
    i = 0
    n = len(lines)
    while i < n:
        stripped = _strip_fence_container_prefix(lines[i])
        m = _COMMONMARK_FENCE_OPEN_RE.match(stripped)
        if not m:
            i += 1
            continue
        marker, info = m.group(1), m.group(2)
        ch = marker[0]
        flen = len(marker)
        if ch == "`" and "`" in info:
            i += 1
            continue
        start_line = i + 1
        tokens = [
            re.sub(r"^(?:language-|lang-|language=|lang=)", "", tok.lstrip(".").lower()).strip("\"'")
            for tok in re.split(r"[\s,{};]+", info.strip())
            if tok.strip()
        ]
        if not tokens:
            violations.append(
                f"{rel_path}:{start_line}: untagged bare code fence ({marker}); specify language or use <pre><code>"
            )
        elif any(tok in {"zed", "zedpl", "z"} for tok in tokens):
            violations.append(
                f"{rel_path}:{start_line}: raw Zed fence ({marker}{info.strip()}); use <pre><code> with <b>/<i>"
            )
        i += 1
        close_re = re.compile(rf"^{re.escape(ch)}{{{flen},}}[ \t]*$")
        while i < n:
            if close_re.match(_strip_fence_container_prefix(lines[i])):
                i += 1
                break
            i += 1
    return violations


def check_dotted_loop_fields(rel_path: str, content: str) -> list[str]:
    """Ensure every read/write/mut-call of `initial .<field>` uses leading `.`."""
    violations: list[str] = []

    # Inline backtick snippets
    for lineno, line in enumerate(content.splitlines(), 1):
        if is_negative_example_line(line):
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
                        violations.append(
                            f"{rel_path}:{lineno}: stale inline undotted loop ref `{seg}`"
                        )

    # HTML <pre><code> blocks
    for m in _PRE_CODE_RE.finditer(content):
        block_line = content[: m.start()].count("\n") + 1
        plain = strip_tags_to_plain_zed(m.group(1))
        if is_negative_example_block(plain):
            continue
        masked = "\n".join(
            "" if is_negative_example_line(ln) else ln for ln in plain.splitlines()
        )
        code = strip_comments_and_strings_preserve_lines(masked)
        for body, start_off in find_loop_bodies(code):
            lines = body.splitlines()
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
                abs_line = block_line + start_off + idx
                for field in sorted(dotted_fields):
                    write_re = re.compile(rf"(?<![.A-Za-z0-9_]){re.escape(field)}(?:'|\*\.)")
                    if write_re.search(ln):
                        violations.append(
                            f"{rel_path}:{abs_line}: undotted write/mutating call on `initial .{field}`"
                        )
                        continue
                    target = ln.split("=", 1)[1] if re.search(r"\binitial\b", ln) and "=" in ln else ln
                    read_re = re.compile(
                        rf"(?<![.A-Za-z0-9_#@]){re.escape(field)}(?![A-Za-z0-9_']|\s*:(?!:))"
                    )
                    if read_re.search(target):
                        violations.append(
                            f"{rel_path}:{abs_line}: undotted read of `initial .{field}`"
                        )
    return violations


def check_semicolon_and_delimiters(rel_path: str, content: str) -> list[str]:
    """Enforce strict `;` hygiene and balanced delimiters in Zed code examples."""
    violations: list[str] = []

    # Inline backtick snippets
    for lineno, line in enumerate(content.splitlines(), 1):
        if is_negative_example_line(line):
            continue
        for bm in re.finditer(r"`([^`]+)`", line):
            seg = bm.group(1)
            if re.search(r"(?:^|[;{]\s*)(?:if|for)\b[^{}=;]*\{[^{}]*\}\s*;", seg):
                if not re.search(r"=\s*(?:if|for)\b", seg):
                    violations.append(
                        f"{rel_path}:{lineno}: forbidden trailing ';' on inline non-bound if/for `{seg}`"
                    )

    # HTML <pre><code> blocks
    for m in _PRE_CODE_RE.finditer(content):
        block_line = content[: m.start()].count("\n") + 1
        plain = strip_tags_to_plain_zed(m.group(1))
        if is_negative_example_block(plain):
            continue
        masked = "\n".join(
            "" if is_negative_example_line(ln) else ln for ln in plain.splitlines()
        )
        code = strip_comments_and_strings_preserve_lines(masked)

        # Balanced (), [], {}
        stack: list[str] = []
        pairs = {"(": ")", "[": "]", "{": "}"}
        rev_pairs = {v: k for k, v in pairs.items()}
        for ch in code:
            if ch in pairs:
                stack.append(ch)
            elif ch in rev_pairs:
                if not stack or stack[-1] != rev_pairs[ch]:
                    violations.append(
                        f"{rel_path}:{block_line}: unmatched closing delimiter {ch!r}"
                    )
                    break
                stack.pop()
        if stack:
            violations.append(
                f"{rel_path}:{block_line}: unclosed delimiter(s) {''.join(stack)!r}"
            )

        code_lines = code.splitlines()
        prev_nonempty = ""
        for idx, ln in enumerate(code_lines):
            abs_line = block_line + idx
            if re.search(r";\s*;", ln):
                violations.append(f"{rel_path}:{abs_line}: empty semicolon statement `;;`")
            elif prev_nonempty.endswith(";") and ln.lstrip().startswith(";"):
                violations.append(f"{rel_path}:{abs_line}: stray leading `;` after previous `;`")
            if re.search(r"\{\s*;", ln):
                violations.append(f"{rel_path}:{abs_line}: stray `;` after `{{`")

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
                or _INLINE_NONBOUND_SEMI_RE.search(trimmed)
            ):
                violations.append(
                    f"{rel_path}:{abs_line}: forbidden trailing `;` on non-bound `if`/`for`"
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
                        violations.append(
                            f"{rel_path}:{block_line + j}: forbidden trailing `;` after non-bound `{open_match.group(2)}` block"
                        )
                        break
                    if close_plain_re.match(code_lines[j]):
                        break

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
                    violations.append(
                        f"{rel_path}:{abs_line}: missing `;` on bound `if`/`for` expression"
                    )

            if trimmed:
                prev_nonempty = trimmed

    return violations


def check_html_pre_highlighting(rel_path: str, content: str) -> tuple[int, list[str]]:
    """Validate <b>/<i> syntax highlighting consistency across all HTML <pre> blocks."""
    violations: list[str] = []

    for pm in _PRE_OPEN_NO_CODE_RE.finditer(content):
        pline = content[: pm.start()].count("\n") + 1
        violations.append(
            f"{rel_path}:{pline}: <pre> tag without <code> (must use <pre><code>...</code></pre>)"
        )

    open_cnt = content.count("<pre><code>")
    close_cnt = content.count("</code></pre>")
    if open_cnt != close_cnt:
        violations.append(
            f"{rel_path}: mismatched <pre><code> ({open_cnt}) vs </code></pre> ({close_cnt})"
        )
        return 0, violations

    block_count = 0
    for m in _PRE_CODE_RE.finditer(content):
        block_count += 1
        block_line = content[: m.start()].count("\n") + 1
        body = m.group(1)

        if not re.search(r"<(?:b|i)>", body):
            violations.append(f"{rel_path}:{block_line}: <pre><code> block lacks <b>/<i> highlighting")
            continue

        # 1. Tag balance, bare <b>/<i> tags only, proper HTML entity escaping.
        stack: list[str] = []
        for tm in _HTML_TAG_RE.finditer(body):
            is_close = tm.group(1) == "/"
            tag = tm.group(2)
            full = tm.group(0)
            if tag not in {"b", "i"}:
                violations.append(f"{rel_path}:{block_line}: disallowed HTML tag {full}")
                continue
            expected = f"</{tag}>" if is_close else f"<{tag}>"
            if full != expected:
                violations.append(f"{rel_path}:{block_line}: tag must not carry attributes: {full}")
                continue
            if not is_close:
                stack.append(tag)
            else:
                if not stack or stack[-1] != tag:
                    violations.append(f"{rel_path}:{block_line}: mismatched closing tag </{tag}>")
                else:
                    stack.pop()
        if stack:
            violations.append(f"{rel_path}:{block_line}: unclosed HTML tag(s): {', '.join(stack)}")

        rev = _REVERSED_ATTR_RE.findall(body)
        if rev:
            violations.append(
                f"{rel_path}:{block_line}: reversed attribute nesting (use <b><i>@attr</i></b>): {rev}"
            )

        stripped_tags = re.sub(r"</?(?:b|i)>", "", body)
        if "<" in stripped_tags:
            violations.append(f"{rel_path}:{block_line}: unescaped '<' inside <pre><code>")
        if ">" in stripped_tags:
            violations.append(f"{rel_path}:{block_line}: unescaped '>' inside <pre><code>")
        if re.search(r"&(?!lt;|gt;|amp;|quot;|#39;)", stripped_tags):
            violations.append(f"{rel_path}:{block_line}: unescaped '&' inside <pre><code>")

        # 2. Decoded line width ceiling (<= 110 cols).
        plain = html.unescape(stripped_tags)
        for idx, pl in enumerate(plain.splitlines()):
            if len(pl) > MAX_PRE_CODE_COLS:
                violations.append(
                    f"{rel_path}:{block_line + idx}: <pre><code> line length {len(pl)} > {MAX_PRE_CODE_COLS}"
                )

        # 3. Comments, attributes, atoms, keywords/types.
        without_bold = re.sub(r"<b>(?:<i>)?[\s\S]*?(?:</i>)?</b>", "", body)
        for im in re.finditer(r"<i>([\s\S]*?)</i>", without_bold):
            if not im.group(1).lstrip().startswith("//"):
                violations.append(
                    f"{rel_path}:{block_line}: standalone <i>...</i> must wrap comments only"
                )
        without_comments = re.sub(r"<i>[\s\S]*?</i>", "", without_bold)
        without_strings = re.sub(r'"(?:\\.|[^"\\])*"', '""', without_comments)

        raw_comment = re.search(r"//[^\n]*", without_strings)
        if raw_comment:
            violations.append(
                f"{rel_path}:{block_line}: unhighlighted comment: {raw_comment.group(0)!r}"
            )
        raw_attrs = re.findall(r"@[A-Za-z_][A-Za-z0-9_]*", without_strings)
        if raw_attrs:
            violations.append(
                f"{rel_path}:{block_line}: unhighlighted attribute(s): {sorted(set(raw_attrs))}"
            )
        raw_atoms = re.findall(r"#[A-Za-z_][A-Za-z0-9_]*", without_strings)
        if raw_atoms:
            violations.append(
                f"{rel_path}:{block_line}: unhighlighted atom(s): {sorted(set(raw_atoms))}"
            )
        for kw in ZED_KEYWORDS_AND_TYPES:
            if re.search(rf"(?<![A-Za-z0-9_.#@-]){re.escape(kw)}(?![A-Za-z0-9_])", without_strings):
                violations.append(
                    f"{rel_path}:{block_line}: unhighlighted Zed keyword/type {kw!r}"
                )

    return block_count, violations


def audit_markdown(rel_path: str, content: str, *, check_versions: bool = True) -> tuple[int, list[str]]:
    """Run all cleanliness checks on a markdown document."""
    violations: list[str] = []
    if check_versions:
        violations.extend(check_stray_versions(rel_path, content))
    violations.extend(check_no_raw_zed_or_bare_fences(rel_path, content))
    violations.extend(check_dotted_loop_fields(rel_path, content))
    violations.extend(check_semicolon_and_delimiters(rel_path, content))
    blocks, hl_violations = check_html_pre_highlighting(rel_path, content)
    violations.extend(hl_violations)
    return blocks, violations


class TestW173DocsCleanliness(unittest.TestCase):
    """Wave 173 cleanliness audit for README.md and docs/**/*.md."""

    def test_01_live_readme_and_docs_are_clean(self) -> None:
        evergreen, excluded = collect_docs_and_readme(REPO_ROOT)
        rel_set = {rel for _, rel in evergreen}
        for required in (
            "README.md",
            "docs/README.md",
            "docs/BOOTSTRAPPING.md",
            "docs/CLI_REFERENCE.md",
            "docs/RELEASE_DISTRIBUTION_SETUP.md",
            "docs/TWO_AXIS_COMPILER_SPECIALIZATION.md",
            "docs/ZED_STYLE_GUIDE.md",
            "docs/ZERO_ALIAS_BEYOND_PERCEUS_SPEC.md",
        ):
            self.assertIn(required, rel_set, f"Missing expected evergreen doc: {required}")

        all_violations: list[str] = []
        total_blocks = 0

        for abs_path, rel in evergreen:
            content = abs_path.read_text(encoding="utf-8")
            blocks, violations = audit_markdown(rel, content, check_versions=True)
            total_blocks += blocks
            all_violations.extend(violations)

        # Release notes / changelogs are excluded from version-number checks,
        # but still audited for fence / code / HTML highlighting cleanliness.
        for abs_path, rel in excluded:
            content = abs_path.read_text(encoding="utf-8")
            blocks, violations = audit_markdown(rel, content, check_versions=False)
            total_blocks += blocks
            all_violations.extend(violations)

        self.assertGreaterEqual(total_blocks, 25, f"Expected >= 25 <pre><code> blocks, saw {total_blocks}")
        self.assertEqual(
            all_violations,
            [],
            "Docs cleanliness violations found:\n" + "\n".join(all_violations),
        )

    def test_02_release_notes_and_changelogs_excluded_from_version_check(self) -> None:
        self.assertTrue(is_version_excluded_doc("docs/RELEASE_NOTES_v0.0.1.md"))
        self.assertTrue(is_version_excluded_doc("docs/RELEASE_NOTES_v0.9.0.md"))
        self.assertTrue(is_version_excluded_doc("docs/RELEASE_NOTES_v0.9.1.md"))
        self.assertTrue(is_version_excluded_doc("docs/CHANGELOG.md"))
        self.assertFalse(is_version_excluded_doc("README.md"))
        self.assertFalse(is_version_excluded_doc("docs/ZED_STYLE_GUIDE.md"))
        self.assertFalse(is_version_excluded_doc("docs/CLI_REFERENCE.md"))

    def test_03_negative_controls_fail_closed_in_temp_dir(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            tmp_docs = tmp_root / "docs"
            tmp_docs.mkdir()

            # 1. Stray version numbers
            for bad_ver in (
                "New in v0.9.1: fast builds.",
                "Works with v0.9.x toolchains.",
                "Deprecated since 0.9.",
                "See 0.8.2 migration guide.",
                "Zed v0.9.0 supports dot-setting.",
                "Run pre-v0.9.1 checks.",
                "Available since 0.8 for all targets.",
            ):
                p = tmp_docs / "bad_ver.md"
                p.write_text(bad_ver + "\n", encoding="utf-8")
                self.assertTrue(
                    check_stray_versions("docs/bad_ver.md", p.read_text(encoding="utf-8")),
                    f"Expected version audit to reject: {bad_ver!r}",
                )

            # 2. Raw ```zed fence and bare untagged fence
            self.assertTrue(check_no_raw_zed_or_bare_fences("docs/f.md", "```zed\nmain() = 1;\n```\n"))
            self.assertTrue(check_no_raw_zed_or_bare_fences("docs/f.md", "```\nplain\n```\n"))

            # 3. Undotted acc / acc' inside initial .acc loop
            bad_acc = (
                "<pre><code>r = <b>loop</b> i {\n"
                "    <b>initial</b> .acc = 0;\n"
                "    <b>while</b> i &lt; 10;\n"
                "    acc' = acc + i;\n"
                "};</code></pre>\n"
            )
            self.assertTrue(check_dotted_loop_fields("docs/acc.md", bad_acc))

            # 4. Strict `;` hygiene: trailing `;` on non-bound if/for, `;;`, missing `;` on bound if
            self.assertTrue(
                check_semicolon_and_delimiters(
                    "docs/s.md", "<pre><code><b>if</b> ok { .acc' = .acc + 1; };</code></pre>"
                )
            )
            self.assertTrue(
                check_semicolon_and_delimiters(
                    "docs/s.md",
                    "<pre><code><b>for</b> i <b>in</b> 0..&lt;3 {\n    x = i;\n};\n</code></pre>",
                )
            )
            self.assertTrue(
                check_semicolon_and_delimiters(
                    "docs/s.md", "<pre><code>x = 1;;</code></pre>"
                )
            )
            self.assertTrue(
                check_semicolon_and_delimiters(
                    "docs/s.md",
                    "<pre><code>a = <b>if</b> c { 1 } <b>else</b> { 2 }\nb = a + 1;</code></pre>",
                )
            )

            # 5. HTML <pre><code> highlighting consistency
            self.assertTrue(check_html_pre_highlighting("docs/h.md", "<pre>x = 1;</pre>")[1])
            self.assertTrue(check_html_pre_highlighting("docs/h.md", "<pre><code>x = 1;</code></pre>")[1])
            self.assertTrue(
                check_html_pre_highlighting("docs/h.md", "<pre><code>if x { <b>#ok</b> }</code></pre>")[1]
            )
            self.assertTrue(
                check_html_pre_highlighting("docs/h.md", "<pre><code><b>if</b> x { #ok }</code></pre>")[1]
            )
            self.assertTrue(
                check_html_pre_highlighting(
                    "docs/h.md", "<pre><code><b>if</b> x { <i><b>@sentinel</b></i> 0 }</code></pre>"
                )[1]
            )
            self.assertTrue(
                check_html_pre_highlighting(
                    "docs/h.md", "<pre><code><b>int</b> x = 1; // raw comment</code></pre>"
                )[1]
            )
            self.assertTrue(
                check_html_pre_highlighting(
                    "docs/h.md", "<pre><code><b>int</b> x = 1 &lt; 2 &amp; 3 < 4;</code></pre>"
                )[1]
            )
            long_comment = "<i>// " + ("x" * 112) + "</i>"
            self.assertTrue(
                check_html_pre_highlighting("docs/h.md", f"<pre><code>{long_comment}</code></pre>")[1]
            )

    def test_04_positive_controls_pass_cleanly(self) -> None:
        good_doc = (
            "# Evergreen Sample\n\n"
            "Uses `ZABI v1`, `zedc.error.v1`, `x86-64 v3+`, `ubuntu-24.04-arm`, "
            "real `v*` tags, and $\\le 0.9\\text{ MB}$ binaries.\n\n"
            "```bash\nzedc check app.zed\n```\n\n"
            "<pre><code><i>/// Sums 0..&lt;n with explicit `.acc` / `.acc'` loop fields.</i>\n"
            "sum_n(n: <b>int</b>[0..=100]) -&gt; <b>int</b> {\n"
            "    r = <b>loop</b> i {\n"
            "        <b>initial</b> .acc = 0;\n"
            "        <b>while</b> i &lt; n;\n"
            "        <b>if</b> i &gt;= 0 { .acc' = .acc + i; }\n"
            "    };\n"
            "    r.acc\n"
            "}\n"
            "fallback(xs: [<b>int</b>]) -&gt; <b>int</b> = xs &gt;&lt; (+) <b>else</b> <b>#empty</b> -&gt; <b><i>@sentinel</i></b> 0;\n"
            "</code></pre>\n"
        )
        blocks, violations = audit_markdown("docs/good.md", good_doc, check_versions=True)
        self.assertEqual(blocks, 1)
        self.assertEqual(violations, [])


if __name__ == "__main__":
    unittest.main(verbosity=2)
