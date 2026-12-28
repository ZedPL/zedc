#!/usr/bin/env python3
"""Pre-v0.9.1 Evergreen Docs, Spec, Grammar & MCP Prompt Sync Regression Suite (`agy60r`).

Verifies end-to-end synchronization across `README.md`, `design/**`, `docs/**`
(excluding `docs/site/wasm/*`), and the embedded MCP prompt data modules:
1. `scripts/verify_evergreen_docs_and_examples.py --self-test --zedc /tmp/s1_v25`
   exits `rc=0` with ZERO version, raw-fence, `<b>`/`<i>` highlight, `.acc`/`.acc'`
   loop-field, `if`/`for` semicolon, `zedpl` branding, or `zedc check` violations.
2. Zero stale `E_HOST_ONLY_COMPILER` tokens anywhere across `README.md`, `design/`,
   `docs/` (excluding `docs/site/wasm/*`), or MCP prompt sources, with fail-closed
   Red-Then-Green negative controls.
3. Zero stale `zedlang` branding across `README.md`, `design/`, `docs/`, and MCP
   prompt sources (`@ZedLang` X/Twitter handle/URL and `README.md` Naming Style Guide
   sole exception; `zedpl.zed-language-server` extension ID allowed), with fail-closed
   negative controls.
4. Accurate, mutually consistent documentation of all pre-`v0.9.1` features across
   `README.md`, `design/`, `docs/`, and the MCP prompt (`zed/selfhost/zedc/mcp_*`):
   - mandatory `.acc`/`.acc'` (`E_SYN_UNDOTTED_FIELD_REF`),
   - strict non-bound `if`/`for` semicolon hygiene & zero stray `;` (`E_SYN_EMPTY_STMT`),
   - word-granularity `@dense [T]` (`+1` zero guard word, `E_DENSE_ELEM_PTR_BORROW`),
   - all 3 Hurwitz algebras (`Complex`/`Quat`/`Oct`),
   - all 5 performance/FFI/layout pillars (`@borrowed` `(ptr, len)` slice FFI + unique
     `RC == 1` out-buffers, packed `[f32]` 4-ISA SIMD, nested `cs[c]*.method(...)` auto
     swap-out `RC == 1`, monomorphized generics `Handle(T)`/`Assets(T)`, `@unboxed` `[Vec3]`),
   - direct pure-Zed Kintex-7 ZIR->`.bit` + bounded incremental CDCL SAT,
   - 4 standalone binaries (`zedc`, `zedc-cross`, `zedi`, `zedsh`) + Zero-C-Shim
     `libzed_rt_pure.a` + `zed_start.o`, and `zedpl` branding.
5. Zero stale contradictions (`1.0f4` invalid suffix, `E_DENSE_ELEM_PTR_BORROW, planned`,
   `@borrowed` "parsed/reserved", `Part 2 (§7.3–§7.7)` footer), `<= 110`-column `<pre><code>`
   blocks in `README.md`, `docs/*.md`, and `design/ZED_AUTHORING_PROMPT.md`, and
   `<= 500` LOC ceiling across normative `design/**/*.md` chapters.
"""

from __future__ import annotations

import html
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
VERIFY_SCRIPT = SCRIPTS_DIR / "verify_evergreen_docs_and_examples.py"
DEFAULT_ZEDC = Path(os.environ.get("ZEDC", "/tmp/s1_v25"))

if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import verify_evergreen_docs_and_examples as evergreen  # noqa: E402

FORBIDDEN_HOST_ONLY_TOKEN = "E_HOST_ONLY_" + "COMPILER"
FORBIDDEN_HOST_ONLY_RX = re.compile(FORBIDDEN_HOST_ONLY_TOKEN, re.IGNORECASE)

TEXT_SUFFIXES = frozenset({".md", ".txt", ".json", ".html", ".js", ".mjs", ".css", ".zed", ".sh", ".ps1"})

MCP_PROMPT_FILES = (
    "zed/selfhost/zedc/mcp_prompt_pillars_data.zed",
    "zed/selfhost/zedc/mcp_resources_prompts_data.zed",
)

MAX_PRE_CODE_COLS = 110


def _iter_scope_text_files() -> list[tuple[Path, str]]:
    """Collect text files across README.md, design/**, docs/** (excluding docs/site/wasm/*), and MCP prompts."""
    out: list[tuple[Path, str]] = [(REPO_ROOT / "README.md", "README.md")]
    for root_dir in ("design", "docs"):
        base = REPO_ROOT / root_dir
        for p in sorted(base.rglob("*")):
            if not p.is_file():
                continue
            rel = p.relative_to(REPO_ROOT).as_posix()
            if rel.startswith("docs/site/wasm/"):
                continue
            if p.suffix.lower() not in TEXT_SUFFIXES:
                continue
            out.append((p, rel))
    for rel in MCP_PROMPT_FILES:
        p = REPO_ROOT / rel
        if p.is_file():
            out.append((p, rel))
    return out


def _iter_branding_audit_files() -> list[tuple[Path, str]]:
    """Collect README.md, all design/**/*.md, all docs/**/*.md (incl. release notes), docs/site pages, and MCP prompts."""
    out: list[tuple[Path, str]] = [(REPO_ROOT / "README.md", "README.md")]
    for root_dir in ("design", "docs"):
        for p in sorted((REPO_ROOT / root_dir).rglob("*.md")):
            rel = p.relative_to(REPO_ROOT).as_posix()
            if rel.startswith("docs/site/wasm/"):
                continue
            out.append((p, rel))
    site_index = REPO_ROOT / "docs/site/index.html"
    if site_index.is_file():
        out.append((site_index, "docs/site/index.html"))
    pages_dir = REPO_ROOT / "docs/site/pages"
    if pages_dir.is_dir():
        for p in sorted(pages_dir.glob("*.json")):
            out.append((p, p.relative_to(REPO_ROOT).as_posix()))
    for rel in MCP_PROMPT_FILES:
        p = REPO_ROOT / rel
        if p.is_file():
            out.append((p, rel))
    return out


class Test60rEvergreenDocsAndMcpSync(unittest.TestCase):
    """Pre-v0.9.1 evergreen docs, language spec, grammar & MCP prompt synchronization tests."""

    def test_01_verify_evergreen_docs_and_examples_passes_with_s1_v25(self) -> None:
        self.assertTrue(
            DEFAULT_ZEDC.is_file() and os.access(DEFAULT_ZEDC, os.X_OK),
            f"Expected executable zedc compiler at {DEFAULT_ZEDC} (override via ZEDC env var)",
        )
        proc = subprocess.run(
            [
                sys.executable,
                str(VERIFY_SCRIPT),
                "--self-test",
                "--zedc",
                str(DEFAULT_ZEDC),
            ],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(
            proc.returncode,
            0,
            f"verify_evergreen_docs_and_examples.py failed (rc={proc.returncode}):\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )
        payload = json.loads(proc.stdout)
        self.assertTrue(payload["ok"], f"Audit payload not ok: {payload}")
        self.assertEqual(payload["status"], "PASS")
        self.assertTrue(payload["self_test"]["ok"], f"Self-test failed: {payload['self_test']}")

        audit = payload["audit"]
        self.assertTrue(audit["ok"])
        self.assertEqual(audit["violations"], [])

        checks = audit["checks"]
        self.assertEqual(checks["1_version_free_evergreen_docs"]["violations"], 0)
        self.assertEqual(checks["2_syntax_highlighted_pre_code_and_zero_raw_zed_fences"]["raw_zed_fences"], 0)
        self.assertEqual(checks["2_syntax_highlighted_pre_code_and_zero_raw_zed_fences"]["highlight_violations"], 0)
        self.assertEqual(
            checks["3_dotted_loop_fields_and_if_for_semicolon_hygiene"]["stale_undotted_loop_refs"],
            0,
        )
        self.assertEqual(
            checks["3_dotted_loop_fields_and_if_for_semicolon_hygiene"]["if_for_semicolon_violations"],
            0,
        )
        self.assertTrue(checks["4_zedpl_branding_only_zedlang_x_handle_exception"]["ok"])
        self.assertEqual(checks["4_zedpl_branding_only_zedlang_x_handle_exception"]["violations"], 0)

        c5 = checks["5_complete_examples_zedc_check"]
        self.assertEqual(c5["status"], "PASS")
        self.assertTrue(c5["ok"])
        self.assertTrue(c5["ran"])
        self.assertGreaterEqual(c5["complete_examples_checked"], 25)
        self.assertEqual(c5["violations"], 0)

    def test_02_zero_e_host_only_compiler_across_readme_design_docs_and_mcp(self) -> None:
        # RED-then-GREEN negative control: detector MUST flag retired error token.
        self.assertIsNotNone(
            FORBIDDEN_HOST_ONLY_RX.search("host-only zedc emits " + FORBIDDEN_HOST_ONLY_TOKEN),
            "fail-closed negative control failed to catch retired host-only error token",
        )

        hits: list[str] = []
        scanned = 0
        for abs_p, rel in _iter_scope_text_files():
            scanned += 1
            text = abs_p.read_text(encoding="utf-8", errors="replace")
            for lineno, line in enumerate(text.splitlines(), 1):
                if FORBIDDEN_HOST_ONLY_RX.search(line):
                    hits.append(f"{rel}:{lineno}: {line.strip()[:140]}")

        self.assertGreaterEqual(scanned, 70, f"Expected >= 70 scoped text files, scanned {scanned}")
        self.assertEqual(hits, [], "Retired host-only error token found:\n" + "\n".join(hits))

    def test_03_zero_stale_zedlang_branding_with_only_x_handle_exception(self) -> None:
        # RED-then-GREEN negative controls proving check_branding fails closed.
        for bad_sample in (
            "Visit https://zedlang.org for documentation.",
            "Install the ZedLang compiler today.",
            "The zed-lang toolchain builds fast.",
            "Follow @ZedLang and visit https://zedlang.org.",
            "Follow @ZedLang for zed_lang news.",
        ):
            self.assertTrue(
                bool(evergreen.check_branding("docs/sample.md", bad_sample)),
                f"fail-closed branding control missed stale token: {bad_sample!r}",
            )
        # Positive controls: @ZedLang handle/URL, zedpl, and zedpl.zed-language-server pass.
        for good_sample in (
            "Follow us on X at [@ZedLang](https://twitter.com/ZedLang) or https://x.com/ZedLang.",
            "Install `zedpl` and VS Code extension `zedpl.zed-language-server`.",
        ):
            self.assertEqual(
                evergreen.check_branding("docs/sample.md", good_sample),
                [],
                f"branding positive control falsely flagged: {good_sample!r}",
            )

        violations: list[str] = []
        for abs_p, rel in _iter_branding_audit_files():
            text = abs_p.read_text(encoding="utf-8")
            violations.extend(evergreen.check_branding(rel, text))

        self.assertEqual(violations, [], "Stale zedlang branding found:\n" + "\n".join(violations))

        for rel in (
            "README.md",
            "docs/README.md",
            "docs/CLI_REFERENCE.md",
            "docs/ZED_STYLE_GUIDE.md",
            "design/ZED_AUTHORING_PROMPT.md",
            *MCP_PROMPT_FILES,
        ):
            txt = (REPO_ROOT / rel).read_text(encoding="utf-8")
            self.assertRegex(txt, r"(?i)\bzedpl\b", f"{rel} missing required zedpl/ZedPL branding")

    def test_04_evergreen_version_hygiene_110col_pre_code_and_design_loc_limits(self) -> None:
        # Negative control in TemporaryDirectory: stray version number MUST fail check_version_free.
        with tempfile.TemporaryDirectory(prefix="zed_60r_rtg_") as td:
            sample = Path(td) / "guide.md"
            sample.write_text("Added in v0.9.1 for all targets.\n", encoding="utf-8")
            self.assertTrue(
                bool(evergreen.check_version_free("docs/guide.md", sample.read_text(encoding="utf-8"))),
                "fail-closed version check missed stray v0.9.1 in evergreen doc",
            )

        # Verify <= 110 cols on every decoded <pre><code> line across README.md, docs/*.md, and authoring prompt.
        over_110: list[str] = []
        highlight_targets = [
            REPO_ROOT / "README.md",
            REPO_ROOT / "design/ZED_AUTHORING_PROMPT.md",
            *sorted(
                p
                for p in (REPO_ROOT / "docs").glob("*.md")
                if not p.name.startswith("RELEASE_NOTES")
            ),
        ]
        for path in highlight_targets:
            rel = path.relative_to(REPO_ROOT).as_posix()
            txt = path.read_text(encoding="utf-8")
            for m in re.finditer(r"<pre><code>([\s\S]*?)</code></pre>", txt):
                start_line = txt[: m.start()].count("\n") + 1
                plain = html.unescape(re.sub(r"</?(?:b|i)>", "", m.group(1)))
                for idx, line in enumerate(plain.splitlines()):
                    if len(line) > MAX_PRE_CODE_COLS:
                        over_110.append(f"{rel}:{start_line + idx}: len={len(line)} > {MAX_PRE_CODE_COLS}")
        self.assertEqual(over_110, [], "<pre><code> lines exceed 110 cols:\n" + "\n".join(over_110))

        # Verify every normative design chapter stays <= 500 LOC (authoring prompt exempt).
        over_500: list[str] = []
        for p in sorted((REPO_ROOT / "design").rglob("*.md")):
            rel = p.relative_to(REPO_ROOT).as_posix()
            if rel == "design/ZED_AUTHORING_PROMPT.md":
                continue
            loc = len(p.read_text(encoding="utf-8").splitlines())
            if loc > 500:
                over_500.append(f"{rel}: {loc} LOC (> 500)")
        self.assertEqual(over_500, [], "Normative design chapters exceed 500 LOC:\n" + "\n".join(over_500))

    def test_05_pre_v091_features_and_mcp_prompt_fully_synced(self) -> None:
        required_tokens: dict[str, tuple[str, ...]] = {
            "README.md": (
                "zedc",
                "zedc-cross",
                "zedi",
                "zedsh",
                "E_SYN_EMPTY_STMT",
                "E_SYN_UNDOTTED_FIELD_REF",
                ".acc'",
                "@dense",
                "[Complex(T)]",
                "[Quat(T)]",
                "[Oct(T)]",
                "@borrowed",
                "E_DENSE_ELEM_PTR_BORROW",
                "f32x4",
                "f32x8",
                "auto swap-out",
                "Handle(T)",
                "Assets(T)",
                "@unboxed",
                "kintex7",
                "CDCL SAT",
                "libzed_rt_pure.a",
                "zed_start.o",
            ),
            "docs/ZED_STYLE_GUIDE.md": (
                "E_SYN_EMPTY_STMT",
                "E_SYN_UNDOTTED_FIELD_REF",
                ".acc'",
                "@dense",
                "[Complex(T)]",
                "[Quat(T)]",
                "[Oct(T)]",
                "@borrowed",
                "E_DENSE_ELEM_PTR_BORROW",
                "f32x4",
                "f32x8",
                "auto swap-out",
                "Handle(T)",
                "Assets(T)",
                "@unboxed",
                "kintex7",
                "CDCL SAT",
                "zedc-cross",
                "zedi",
                "zedsh",
            ),
            "docs/CLI_REFERENCE.md": (
                "zedc",
                "zedc-cross",
                "zedi",
                "zedsh",
                "kintex7",
                "CDCL SAT",
                "libzed_rt_pure.a",
                "zed_start.o",
                "--zero-c-shim",
            ),
            "design/ZED_AUTHORING_PROMPT.md": (
                "E_SYN_EMPTY_STMT",
                "E_SYN_UNDOTTED_FIELD_REF",
                ".acc'",
                "@dense [bool]",
                "@dense [f4]",
                "@dense [int[0..=7]]",
                "[Complex(T)]",
                "[Quat(T)]",
                "[Oct(T)]",
                "@borrowed",
                "E_DENSE_ELEM_PTR_BORROW",
                "f32x4",
                "f32x8",
                "auto swap-out",
                "Handle(T)",
                "Assets(T)",
                "@unboxed",
                "kintex7",
                "CDCL SAT",
                "zedc-cross",
                "zedi",
                "zedsh",
                "libzed_rt_pure.a",
            ),
            "design/02-lexical-and-syntax/02-grammar-and-surface.md": (
                "E_SYN_EMPTY_STMT",
                "E_SYN_UNDOTTED_FIELD_REF",
                ".acc'",
                "@unboxed",
                "Handle(T)",
                "@borrowed",
                "@dense",
                "E_DENSE_ELEM_PTR_BORROW",
            ),
            "design/04-type-system-and-verification/04-facets-units-and-security.md": (
                "@borrowed",
                "E_FFI_BORROWED_ESCAPE",
                "E_DENSE_ELEM_PTR_BORROW",
                "@dense",
                "@unboxed",
                "@sentinel",
            ),
            "design/04-type-system-and-verification/05-numerics-and-approx.md": (
                "Option A",
                "[complex(T)]",
                "[quat(T)]",
                "[oct(T)]",
                "@dense [bool]",
                "@dense [f4]",
                "@dense [int[0..=7]]",
                "E_DENSE_ELEM_PTR_BORROW",
                "boot_dense_borrow.zed",
            ),
            "design/05-compilation-and-runtime/04-codegen-and-targets.md": (
                "kintex7",
                "CDCL SAT",
                "kintex7_miter_fec.zed",
                "[Part 2 (§7.3–§7.9)]",
            ),
            "design/05-compilation-and-runtime/06-ffi-and-interoperability.md": (
                "@borrowed",
                "E_DENSE_ELEM_PTR_BORROW",
                "1.0f4e2m1",
                "borrowed_dense_ffi.zed",
            ),
            "design/05-compilation-and-runtime/09-perceus-resources-and-idempotency.md": (
                "s1_arr_take_slot",
                "s1_arr_put_slot",
                "s1_arr_restore_slot",
            ),
            "zed/selfhost/zedc/mcp_prompt_pillars_data.zed": (
                "@borrowed",
                "@dense [T]",
                "E_DENSE_ELEM_PTR_BORROW",
                "[complex(T)]",
                "[quat(T)]",
                "[oct(T)]",
                "f32x4",
                "f32x8",
                "auto swap-out",
                "Handle(T)",
                "Assets(T)",
                "@unboxed",
                "kintex7",
                "CDCL SAT",
                "zedc-cross",
                "zedi",
                "zedsh",
            ),
            "zed/selfhost/zedc/mcp_resources_prompts_data.zed": (
                "E_SYN_EMPTY_STMT",
                "E_SYN_UNDOTTED_FIELD_REF",
                ".acc'",
                "kintex7",
                "CDCL SAT",
                "zedc-cross",
                "zedi",
                "zedsh",
                "zedpl",
            ),
        }
        for rel, tokens in required_tokens.items():
            txt = (REPO_ROOT / rel).read_text(encoding="utf-8")
            for tok in tokens:
                self.assertIn(tok, txt, f"{rel} missing required pre-v0.9.1 sync token {tok!r}")

        # Guard against regressions of stale contradictions fixed in agy60r.
        stale_assertions: tuple[tuple[str, str], ...] = (
            ("design/05-compilation-and-runtime/06-ffi-and-interoperability.md", "1.0f4`"),
            ("design/04-type-system-and-verification/05-numerics-and-approx.md", "E_DENSE_ELEM_PTR_BORROW, planned"),
            ("design/04-type-system-and-verification/04-facets-units-and-security.md", "zed-check/src/ffi/model.rs"),
            ("design/05-compilation-and-runtime/04-codegen-and-targets.md", "Part 2 (§7.3–§7.7)"),
            ("design/ZED_AUTHORING_PROMPT.md", "optional `;` on non-bound `if`/`for`"),
            ("zed/selfhost/zedc/mcp_resources_prompts_data.zed", "optional `;` on non-bound `if`/`for`"),
        )
        for rel, forbidden in stale_assertions:
            txt = (REPO_ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(forbidden, txt, f"{rel} regressed stale claim {forbidden!r}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
