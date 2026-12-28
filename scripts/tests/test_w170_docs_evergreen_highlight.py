#!/usr/bin/env python3
"""Wave 170 Pre-v0.9.1 Evergreen Docs & HTML <b>/<i> Highlighting Audit Test.

Audits all evergreen markdown files under `docs/` (explicitly excluding
`docs/RELEASE_NOTES*`, `docs/CHANGELOG*`, and `docs/site/runtime/**`) for:
  1. Zero stray language version numbers (`v0.9.0`, `v0.9.1`, `0.8`, `0.9.x`,
     `Zed v...`, `since v...`, `pre-v...`), while allowing legitimate protocol,
     ISA, schema, OS, float, section, and size tokens (`ZABI v1`, `zedc.*.v1`,
     `x86-64 v3+`/`v4+`, `ubuntu-24.04-arm`, `v*`, `0.9\\text{ MB}`, `§10.0`).
  2. Zero stale undotted loop field references (`acc`/`acc'`/`x*.method()`)
     inside loops declaring `initial .<field>` (mandatory `.acc`/`.acc'`).
  3. Zero unhighlighted Zed code blocks (no raw ```zed / ~~~zed / untagged
     bare code fences) and strict `<b>`/`<i>` HTML `<pre><code>` highlighting
     matching `README.md` (balanced tags, escaped entities, `<b><i>@attr</i></b>`,
     `<b>#atom</b>`, `<i>// comment</i>`, bold Zed keywords/types, and `<= 110`
     decoded columns per line).
  4. Strict `;` hygiene on non-bound `if` / `for` statements (`E_SYN_EMPTY_STMT`,
     no `;;` or `{;`).
  5. Positive and negative Red-Then-Green (RTG) self-tests using
     `tempfile.TemporaryDirectory()` (never fixed `/tmp/...` paths).
"""

from __future__ import annotations

import html
from pathlib import Path
import re
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parents[2]
DOCS_ROOT = REPO_ROOT / "docs"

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

STALE_VERSION_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("inline_zed_semver", re.compile(r"\bv0\.\d+(?:\.\d+)*\+?" + _VER_END)),
    ("bare_zed_semver", re.compile(r"(?<![0-9.])0\.[789]\.\d+\+?" + _VER_END)),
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

_PRE_CODE_RE = re.compile(r"<pre><code>([\s\S]*?)</code></pre>")
_HTML_TAG_RE = re.compile(r"<(/?)([A-Za-z][A-Za-z0-9]*)\b[^>]*>")
_REVERSED_ATTR_RE = re.compile(r"<i><b>@[A-Za-z_][A-Za-z0-9_]*</b></i>")
_INLINE_SEMI_RE = re.compile(
    r"(?:^|[;{])\s*(?:@[A-Za-z_][A-Za-z0-9_]*(?:\([^)]*\))?\s+)?"
    r"(?:if|for)\b[^{};=]*\{[^{}]*\}(?:\s*else(?:\s+if\b[^{};=]*)?\s*\{[^{}]*\})*\s*;"
)


def is_excluded_doc(rel_posix: str) -> bool:
    """Return True for changelogs, release notes, and docs/site/runtime/**."""
    if rel_posix.startswith("docs/site/runtime/"):
        return True
    name = Path(rel_posix).name
    return (
        name.startswith("RELEASE_NOTES")
        or name.startswith("CHANGELOG")
        or name in {"CLAUDE_AUDIT.md", "CODEX_AUDIT.md"}
    )


def collect_evergreen_docs_md(docs_dir: Path = DOCS_ROOT, repo_root: Path = REPO_ROOT) -> list[tuple[Path, str]]:
    """Return sorted (abs_path, rel_posix) pairs for evergreen docs/**/*.md."""
    out: list[tuple[Path, str]] = []
    for abs_path in sorted(docs_dir.rglob("*.md")):
        if not abs_path.is_file():
            continue
        rel_posix = abs_path.relative_to(repo_root).as_posix()
        if is_excluded_doc(rel_posix):
            continue
        out.append((abs_path, rel_posix))
    return out


def strip_tags_to_plain_zed(body: str) -> str:
    """Strip <b>/<i> markup and unescape HTML entities."""
    return html.unescape(re.sub(r"</?(?:b|i)>", "", body))


def is_negative_example_line(line: str) -> bool:
    """Return True if a code line is explicitly annotated as an invalid example."""
    return any(
        tok in line
        for tok in ("✗", "REJECTED", "E_SYN_EMPTY_STMT", "E_SYN_UNDOTTED_FIELD_REF")
    )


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


def check_evergreen_versions(rel_path: str, content: str) -> list[str]:
    """Check a markdown file for stray Zed language version numbers."""
    violations: list[str] = []
    for lineno, line in enumerate(content.splitlines(), 1):
        for name, pattern in STALE_VERSION_PATTERNS:
            for m in pattern.finditer(line):
                violations.append(
                    f"{rel_path}:{lineno}: stray version reference ({name}): {m.group(0)!r}"
                )
    return violations


def check_no_raw_or_bare_fences(rel_path: str, content: str) -> list[str]:
    """Reject raw ```zed / ~~~zed / ```{.zed} fences and untagged bare fences."""
    violations: list[str] = []
    in_fence = False
    fence_char = ""
    fence_len = 0
    for lineno, line in enumerate(content.splitlines(), 1):
        m = re.match(r"^\s*(`{3,}|~{3,})(.*)$", line)
        if not m:
            continue
        marker, rest = m.group(1), m.group(2).strip()
        if not in_fence:
            in_fence = True
            fence_char = marker[0]
            fence_len = len(marker)
            lang = rest.lstrip("{.").split()[0].rstrip("}") if rest else ""
            if not rest:
                violations.append(
                    f"{rel_path}:{lineno}: untagged bare code fence; specify language or use <pre><code>"
                )
            elif lang.lower() in {"zed", "z"}:
                violations.append(
                    f"{rel_path}:{lineno}: raw Zed fence ({rest!r}); use <pre><code> with <b>/<i> highlighting"
                )
        elif marker[0] == fence_char and len(marker) >= fence_len and not rest:
            in_fence = False
    return violations


def check_dotted_loop_field_refs(rel_path: str, content: str) -> list[str]:
    """Ensure every read/write/mut-call of `initial .<field>` uses leading `.`."""
    violations: list[str] = []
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


def check_if_for_semicolon_hygiene(rel_path: str, content: str) -> list[str]:
    """Reject `;;`, `{;`, and trailing `;` on non-bound `if`/`for` statements."""
    violations: list[str] = []
    for m in _PRE_CODE_RE.finditer(content):
        block_line = content[: m.start()].count("\n") + 1
        plain = strip_tags_to_plain_zed(m.group(1))
        if is_negative_example_block(plain):
            continue
        masked = "\n".join(
            "" if is_negative_example_line(ln) else ln for ln in plain.splitlines()
        )
        code_lines = strip_comments_and_strings_preserve_lines(masked).splitlines()
        for idx, ln in enumerate(code_lines):
            abs_line = block_line + idx
            if ";;" in ln:
                violations.append(f"{rel_path}:{abs_line}: double semicolon `;;` (E_SYN_EMPTY_STMT)")
            if re.search(r"\{\s*;", ln):
                violations.append(f"{rel_path}:{abs_line}: stray `;` after `{{` (E_SYN_EMPTY_STMT)")
            if _INLINE_SEMI_RE.search(ln):
                violations.append(
                    f"{rel_path}:{abs_line}: forbidden trailing `;` on non-bound `if`/`for` (E_SYN_EMPTY_STMT)"
                )
    return violations


def check_pre_code_highlights(rel_path: str, content: str) -> tuple[int, list[str]]:
    """Validate README.md-style <b>/<i> highlighting in every <pre><code> block."""
    violations: list[str] = []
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

        # 1. Tag balance, allowed tags, no attributes, proper entity escaping.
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
                violations.append(f"{rel_path}:{block_line}: tag must not have attributes: {full}")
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

        # 2. Decoded line length ceiling (<= 110 cols).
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


def audit_markdown_text(rel_path: str, content: str) -> tuple[int, list[str]]:
    """Run all evergreen & highlighting checks on a single markdown document."""
    violations: list[str] = []
    violations.extend(check_evergreen_versions(rel_path, content))
    violations.extend(check_no_raw_or_bare_fences(rel_path, content))
    violations.extend(check_dotted_loop_field_refs(rel_path, content))
    violations.extend(check_if_for_semicolon_hygiene(rel_path, content))
    blocks, hl_violations = check_pre_code_highlights(rel_path, content)
    violations.extend(hl_violations)
    return blocks, violations


class TestW170DocsEvergreenHighlight(unittest.TestCase):
    """Regression & RTG test suite for evergreen docs/** markdown hygiene."""

    def test_01_live_docs_evergreen_and_highlighted(self) -> None:
        docs_files = collect_evergreen_docs_md()
        self.assertGreaterEqual(len(docs_files), 7, "Expected >= 7 evergreen markdown files in docs/")
        all_violations: list[str] = []
        total_blocks = 0
        for abs_path, rel_posix in docs_files:
            content = abs_path.read_text(encoding="utf-8")
            blocks, violations = audit_markdown_text(rel_posix, content)
            total_blocks += blocks
            all_violations.extend(violations)
        self.assertGreaterEqual(total_blocks, 20, "Expected >= 20 highlighted <pre><code> blocks in docs/")
        self.assertEqual(
            all_violations,
            [],
            "Evergreen docs audit violations:\n" + "\n".join(all_violations),
        )

    def test_02_exclusions_preserve_release_notes_and_changelogs(self) -> None:
        self.assertTrue(is_excluded_doc("docs/RELEASE_NOTES_v0.9.0.md"))
        self.assertTrue(is_excluded_doc("docs/RELEASE_NOTES_v0.9.1.md"))
        self.assertTrue(is_excluded_doc("docs/CHANGELOG.md"))
        self.assertTrue(is_excluded_doc("docs/site/runtime/README.md"))
        self.assertFalse(is_excluded_doc("docs/ZED_STYLE_GUIDE.md"))
        self.assertFalse(is_excluded_doc("docs/TWO_AXIS_COMPILER_SPECIALIZATION.md"))

    def test_03_negative_controls_fail_closed_in_temp_dir(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_docs = Path(tmp) / "docs"
            tmp_docs.mkdir()

            # Negative 1: stray language version numbers
            for bad_ver in (
                "Introduced in v0.9.1 for fast builds.",
                "Zed v0.9.0 supports dot-setting.",
                "See 0.8.2 migration guide.",
                "Run pre-v0.9.1 checks.",
                "Available since 0.8 for all targets.",
            ):
                p = tmp_docs / "bad_ver.md"
                p.write_text(bad_ver + "\n", encoding="utf-8")
                self.assertTrue(
                    check_evergreen_versions("docs/bad_ver.md", p.read_text(encoding="utf-8")),
                    f"Expected version check to reject: {bad_ver!r}",
                )

            # Negative 2: raw ```zed fence and untagged bare fence
            self.assertTrue(check_no_raw_or_bare_fences("docs/f.md", "```zed\nmain() = 1;\n```\n"))
            self.assertTrue(check_no_raw_or_bare_fences("docs/f.md", "```\nplain\n```\n"))

            # Negative 3: undotted acc / acc' inside initial .acc loop
            bad_acc = (
                "<pre><code>r = <b>loop</b> i {\n"
                "    <b>initial</b> .acc = 0;\n"
                "    <b>while</b> i &lt; 10;\n"
                "    acc' = acc + i;\n"
                "};</code></pre>\n"
            )
            self.assertTrue(check_dotted_loop_field_refs("docs/acc.md", bad_acc))

            # Negative 4: unhighlighted keyword, atom, attribute, comment, reversed tag, >110 cols
            self.assertTrue(check_pre_code_highlights("docs/h.md", "<pre><code>x = 1;</code></pre>")[1])
            self.assertTrue(
                check_pre_code_highlights(
                    "docs/h.md", "<pre><code>if x { <b>#ok</b> }</code></pre>"
                )[1]
            )
            self.assertTrue(
                check_pre_code_highlights(
                    "docs/h.md", "<pre><code><b>if</b> x { #ok }</code></pre>"
                )[1]
            )
            self.assertTrue(
                check_pre_code_highlights(
                    "docs/h.md", "<pre><code><b>if</b> x { <i><b>@sentinel</b></i> 0 }</code></pre>"
                )[1]
            )
            self.assertTrue(
                check_pre_code_highlights(
                    "docs/h.md", "<pre><code><b>int</b> x = 1; // raw comment</code></pre>"
                )[1]
            )
            long_comment = "<i>// " + ("x" * 112) + "</i>"
            self.assertTrue(
                check_pre_code_highlights("docs/h.md", f"<pre><code>{long_comment}</code></pre>")[1]
            )

            # Negative 5: forbidden trailing semicolon on non-bound if
            bad_semi = "<pre><code><b>if</b> ok { .acc' = .acc + 1; };</code></pre>"
            self.assertTrue(check_if_for_semicolon_hygiene("docs/s.md", bad_semi))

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
        blocks, violations = audit_markdown_text("docs/good.md", good_doc)
        self.assertEqual(blocks, 1)
        self.assertEqual(violations, [])


if __name__ == "__main__":
    unittest.main(verbosity=2)
