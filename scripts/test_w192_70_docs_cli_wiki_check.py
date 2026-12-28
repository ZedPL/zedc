#!/usr/bin/env python3
"""Wave 192 (w192_70_docs_cli_wiki_check): Pre-v0.9.1 docs/ + wiki/ accuracy RTG test.

Verifies:
  1. Zero stale `zedlang` / `zed-lang` / `zed_lang` references across docs/ and wiki/
     (sole exceptions: `@ZedLang` X/Twitter handle and `zedpl.zed-language-server` extension ID).
  2. Zero `rt_shim.c` / `rt_shim.o` / `main_shim` / `ZED_RT_SHIM` user instructions across
     user-facing docs/ and wiki/ (v0.9.1 Zero-C-Shim pure-Zed runtime cutover).
  3. CLI accuracy: `docs/CLI_REFERENCE.md` stays synced with `SUBCMD_MAP` + Zero-C-Shim +
     Kintex-7 FPGA flags, and `docs/BOOTSTRAPPING.md` does not present planned subcommands
     (`bench`, `check-exe`) as runnable today.
  4. `docs/README.md` indexes the canonical `Dynamic-Libraries` and `FPGA-and-OpenXC7` Wiki guides.
  5. `verify_evergreen_docs_and_examples.py` accepts Zed shebang `<i>#!/usr/bin/env zedi|zedsh</i>`
     comments in `<pre><code>` blocks while rejecting non-comment standalone `<i>...</i>`.
  6. Wiki `Command-Line-Options.md` documents `--zero-c-shim`, `--rt-mode`, and `ZED_PURE_RT_ARCHIVE`.
  7. Wiki `FPGA-and-OpenXC7.md` examples & references: all cited `*.zed` / `*.lean` files exist in
     the repo, all 7 `<pre><code>` Zed examples pass v0.9.1 grammar & highlighting hygiene, and
     all cited `test_kintex7_bitstream_sim.sh` flags match the script.

Pass `--wiki-dir <path>` to audit a local `ZedPL/zedc.wiki.git` checkout (auto-detected at
`../zedc-wiki` or `./wiki` if present). Pass `--self-test` to verify fail-closed negative controls.
"""

from __future__ import annotations

import argparse
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SCRIPTS_DIR = ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import verify_evergreen_docs_and_examples as evergreen  # noqa: E402

# Stale `zedlang` matcher (excluding `@ZedLang`, `x.com/ZedLang`, `twitter.com/ZedLang`).
STALE_ZEDLANG_RE = re.compile(
    r"(?<![A-Za-z0-9_@])(?:zed[-_]?lang(?:\.(?:org|dev|io|com)|_[A-Za-z0-9_]+)?)(?![A-Za-z0-9_])",
    re.I,
)
ALLOWED_ZEDLANG_SUBSTR = re.compile(
    r"@ZedLang\b|https?://(?:x|twitter)\.com/ZedLang\b|zedpl[./]zed-language-server",
    re.I,
)

# User-facing legacy C-shim instructions (zero-C-shim cutover).
STALE_RT_SHIM_RE = re.compile(
    r"\brt_shim\.(?:c|o)\b|\bmain_shim\.(?:c|o)\b|\bZED_RT_SHIM\w*|\blibzed_rt\.c\b|"
    r"\bbundled\b[^.\n]{0,40}\brt_shim\b",
    re.I,
)


def _read_repo_file_or_git(rel_path: str) -> str:
    local = ROOT / rel_path
    if local.is_file():
        return local.read_text(encoding="utf-8")
    return subprocess.check_output(
        ["git", "-C", str(ROOT), "show", f"HEAD:{rel_path}"], text=True
    )


def _list_repo_files() -> set[str]:
    out = subprocess.check_output(
        ["git", "-C", str(ROOT), "ls-tree", "-r", "--name-only", "HEAD"], text=True
    )
    return set(out.splitlines())


def check_text_no_stale_zedlang(rel_path: str, text: str) -> list[str]:
    violations: list[str] = []
    for lineno, line in enumerate(text.splitlines(), 1):
        scrubbed = ALLOWED_ZEDLANG_SUBSTR.sub("", line)
        for m in STALE_ZEDLANG_RE.finditer(scrubbed):
            violations.append(
                f"{rel_path}:{lineno}: stale zedlang reference '{m.group(0)}' "
                "(sole exception: @ZedLang)"
            )
    return violations


def check_text_no_rt_shim_instructions(rel_path: str, text: str) -> list[str]:
    violations: list[str] = []
    for lineno, line in enumerate(text.splitlines(), 1):
        for m in STALE_RT_SHIM_RE.finditer(line):
            violations.append(
                f"{rel_path}:{lineno}: stale legacy C-shim user reference '{m.group(0)}' "
                "(use pure-Zed Zero-C-Shim libzed_rt_pure.a + zed_start.o)"
            )
    return violations


def audit_docs() -> list[str]:
    errors: list[str] = []

    # 1 & 2. Scan docs/*.md and user-facing docs/site files (excluding generated API HTML & internal wasm build scripts)
    doc_files: list[pathlib.Path] = sorted((ROOT / "docs").glob("*.md"))
    for rel in (
        "docs/site/index.html",
        "docs/site/benchmarks.html",
        "docs/site/install.sh",
        "docs/site/install.ps1",
        "docs/site/toc.json",
    ):
        p = ROOT / rel
        if p.is_file():
            doc_files.append(p)
    doc_files.extend(sorted((ROOT / "docs/site/pages").glob("*.json")))

    for path in doc_files:
        rel = path.relative_to(ROOT).as_posix()
        text = path.read_text(encoding="utf-8")
        errors.extend(check_text_no_stale_zedlang(rel, text))
        errors.extend(check_text_no_rt_shim_instructions(rel, text))

    # 3a. CLI_REFERENCE.md sync with SUBCMD_MAP + Zero-C-Shim + Kintex-7 FPGA flags
    ws_src = _read_repo_file_or_git("zed/selfhost/zedc_full/workspace_types.zed")
    m = re.search(r"local SUBCMD_MAP\s*=\s*\{(.*?)\};", ws_src, re.S)
    if not m:
        errors.append("SUBCMD_MAP not found in workspace_types.zed")
    else:
        subcmds = sorted(
            c for c in set(re.findall(r'"([^"]+)"\s*->', m.group(1))) if not c.startswith("-")
        )
        cli_doc = (ROOT / "docs/CLI_REFERENCE.md").read_text(encoding="utf-8")
        for cmd in subcmds:
            if f"`{cmd}`" not in cli_doc and f"[{cmd}]" not in cli_doc:
                errors.append(f"docs/CLI_REFERENCE.md: missing SUBCMD_MAP command `{cmd}`")
        for required_tok in (
            "--zero-c-shim",
            "--rt-mode=pure-zed",
            "ZED_PURE_RT_ARCHIVE",
            "--target=kintex7",
            "--part=xc7k70t",
            "--emit=bit",
        ):
            if required_tok not in cli_doc:
                errors.append(f"docs/CLI_REFERENCE.md: missing required CLI token `{required_tok}`")

    # 3b. docs/BOOTSTRAPPING.md must not present planned subcommands (`bench`, `check-exe`) as runnable today
    boot_doc = (ROOT / "docs/BOOTSTRAPPING.md").read_text(encoding="utf-8")
    for lineno, line in enumerate(boot_doc.splitlines(), 1):
        stripped = line.lstrip()
        if "natively supports" in line and "`bench`" in line:
            errors.append(
                f"docs/BOOTSTRAPPING.md:{lineno}: lists planned subcommand `bench` as natively supported"
            )
        if not stripped.startswith("#") and re.search(
            r"\./zedc[^\s]*\s+(?:bench|check-exe)\b", line
        ):
            errors.append(
                f"docs/BOOTSTRAPPING.md:{lineno}: invokes planned subcommand (`bench`/`check-exe`) as runnable"
            )

    # 4. docs/README.md must link to Dynamic-Libraries and FPGA-and-OpenXC7 Wiki guides
    docs_readme = (ROOT / "docs/README.md").read_text(encoding="utf-8")
    for page in ("Dynamic-Libraries", "FPGA-and-OpenXC7"):
        if f"https://github.com/ZedPL/zedc/wiki/{page}" not in docs_readme:
            errors.append(f"docs/README.md: missing canonical Wiki link for `{page}`")

    # 5. verify_evergreen_docs_and_examples.py must accept Zed shebang `<i>#!/usr/bin/env zedi</i>`
    shebang_sample = (
        "<pre><code><i>#!/usr/bin/env zedi</i>\n"
        "<i>// greeting</i>\n"
        "main() -&gt; <b>int</b> = 0;</code></pre>\n"
    )
    _, sb_viols = evergreen.check_pre_code_highlighting("synthetic.md", shebang_sample)
    if sb_viols:
        errors.append(
            f"scripts/verify_evergreen_docs_and_examples.py: false positive on shebang: {sb_viols[0]}"
        )
    bad_italic_sample = "<pre><code><i>not_a_comment</i>\nmain() -&gt; <b>int</b> = 0;</code></pre>\n"
    _, bad_viols = evergreen.check_pre_code_highlighting("synthetic_bad.md", bad_italic_sample)
    if not bad_viols:
        errors.append(
            "scripts/verify_evergreen_docs_and_examples.py: failed to reject non-comment standalone <i>"
        )

    return errors


def audit_wiki(wiki_dir: pathlib.Path) -> list[str]:
    errors: list[str] = []
    md_files = sorted(p for p in wiki_dir.glob("*.md") if p.name != "CLAUDE.md")
    if not md_files:
        return [f"wiki dir {wiki_dir} contains no .md files"]

    for md in md_files:
        rel = f"wiki/{md.name}"
        text = md.read_text(encoding="utf-8")
        # 6. Zero stale zedlang refs except @ZedLang
        errors.extend(check_text_no_stale_zedlang(rel, text))
        # 7. Zero rt_shim.c / rt_shim.o user instructions
        errors.extend(check_text_no_rt_shim_instructions(rel, text))
        # Evergreen checks across every wiki page
        errors.extend(evergreen.check_version_free(rel, text))
        errors.extend(evergreen.check_no_raw_zed_fences(rel, text))
        _, hl = evergreen.check_pre_code_highlighting(rel, text)
        errors.extend(hl)
        _, _, ls = evergreen.check_loop_fields_and_semicolons(rel, text)
        errors.extend(ls)
        errors.extend(evergreen.check_branding(rel, text))

    # 8. Command-Line-Options.md Zero-C-Shim & FPGA switches
    cli_wiki = wiki_dir / "Command-Line-Options.md"
    if cli_wiki.is_file():
        cli_text = cli_wiki.read_text(encoding="utf-8")
        for tok in ("--zero-c-shim", "--rt-mode", "ZED_PURE_RT_ARCHIVE", "--target=kintex7"):
            if tok not in cli_text:
                errors.append(f"wiki/Command-Line-Options.md: missing required CLI token `{tok}`")

    # 9. FPGA-and-OpenXC7.md examples, file references, and sim script flags
    fpga_wiki = wiki_dir / "FPGA-and-OpenXC7.md"
    if not fpga_wiki.is_file():
        errors.append("wiki/FPGA-and-OpenXC7.md: missing expected FPGA wiki guide")
    else:
        fpga_text = fpga_wiki.read_text(encoding="utf-8")
        repo_files = _list_repo_files()
        for zed_ref in sorted(set(re.findall(r"`([A-Za-z0-9_]+\.zed)`", fpga_text))):
            if not any(f.endswith("/" + zed_ref) or f == zed_ref for f in repo_files):
                errors.append(f"wiki/FPGA-and-OpenXC7.md: referenced module `{zed_ref}` not in repo")
        for lean_ref in sorted(set(re.findall(r"`((?:w93/)?[A-Za-z0-9_]+\.lean)`", fpga_text))):
            if not any(f.endswith("/" + lean_ref) or f == lean_ref for f in repo_files):
                errors.append(f"wiki/FPGA-and-OpenXC7.md: referenced proof `{lean_ref}` not in repo")

        blocks = re.findall(r"<pre><code>([\s\S]*?)</code></pre>", fpga_text)
        if len(blocks) < 7:
            errors.append(f"wiki/FPGA-and-OpenXC7.md: expected >=7 Zed examples, found {len(blocks)}")

        sim_script = (ROOT / "scripts/test_kintex7_bitstream_sim.sh").read_text(encoding="utf-8")
        for flag in ("--check-tools", "--bit", "--part", "--tb", "--top", "--sim"):
            if flag not in fpga_text:
                errors.append(f"wiki/FPGA-and-OpenXC7.md: missing sim flag `{flag}`")
            if flag not in sim_script:
                errors.append(f"scripts/test_kintex7_bitstream_sim.sh: missing documented flag `{flag}`")

    return errors


def run_self_test() -> int:
    # Negative controls proving every detector fails closed
    assert check_text_no_stale_zedlang("t.md", "Visit https://zedlang.org/ today"), "must catch zedlang.org"
    assert not check_text_no_stale_zedlang("t.md", "Follow @ZedLang on https://x.com/ZedLang"), "must allow @ZedLang"
    assert not check_text_no_stale_zedlang("t.md", "Install zedpl.zed-language-server"), "must allow vscode ext id"
    assert check_text_no_rt_shim_instructions("t.md", "cc out.o zed/selfhost/stage1_driver/rt_shim.c"), "must catch rt_shim.c"
    assert check_text_no_rt_shim_instructions("t.md", "bundles lib/zed/rt_shim.o"), "must catch rt_shim.o"
    assert check_text_no_rt_shim_instructions("t.md", "with bundled self-contained `rt_shim`"), "must catch bundled rt_shim"
    assert not check_text_no_rt_shim_instructions("t.md", "links libzed_rt_pure.a + zed_start.o"), "must allow pure-RT"
    print("ok: self-test negative & positive controls passed")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Wave 192 docs/ + wiki/ accuracy RTG test")
    parser.add_argument("--wiki-dir", type=pathlib.Path, default=None)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()

    if args.self_test:
        return run_self_test()

    errors = audit_docs()
    wiki_dir = args.wiki_dir
    if wiki_dir is None:
        for cand in (ROOT.parent / "zedc-wiki", ROOT / "wiki"):
            if cand.is_dir():
                wiki_dir = cand
                break
    if wiki_dir is not None:
        errors.extend(audit_wiki(wiki_dir))

    if errors:
        print(f"FAIL: {len(errors)} docs/wiki accuracy violation(s):", file=sys.stderr)
        for err in errors:
            print(f"  - {err}", file=sys.stderr)
        return 1

    scope = "docs/ + wiki/" if wiki_dir is not None else "docs/"
    print(f"ok: w192_70_docs_cli_wiki_check PASS ({scope}, 0 violations)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
