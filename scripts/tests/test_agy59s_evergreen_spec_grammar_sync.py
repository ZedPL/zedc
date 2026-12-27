#!/usr/bin/env python3
"""Pre-v0.9.1 Evergreen Docs, Language Spec, Grammar & Editors Final Sync Tests (`agy59s`).

Verifies:
1. Zero stale `E_HOST_ONLY_COMPILER` or `rt_shim` / `rt_shim.c` / `rt_shim.o` claims across
   `README.md`, `docs/*.md`, `docs/site/index.html`, `docs/site/pages/*.json`, `design/**/*.md`,
   `editors/textmate/README.md`, and `zed/grammar/*`.
2. Accurate documentation of the Zero-C-Shim pure-Zed runtime (`libzed_rt_pure.a` + `zed_start.o`),
   four standalone `main` binaries (`zedc`, `zedc-cross`, `zedi`, `zedsh`), `12` orthogonal
   `ZABI v1` plugins, and Option A packed primitives + 3 Hurwitz algebras + word-granularity
   `@dense [T]` (`+1` zero guard word, `E_DENSE_ELEM_PTR_BORROW`).
3. Evergreen doc hygiene across all 69 evergreen markdown docs via
   `scripts/verify_evergreen_docs_and_examples.py` (version-free, `<b>`/`<i>` highlighting,
   mandatory `.acc`/`.acc'` dotted loop fields, strict non-bound `if`/`for` semicolon hygiene,
   `zedpl` branding, and built-in RED-then-GREEN self-tests) plus `<= 500` LOC cap on `design/`.
4. Valid JSON & grammar files across `editors/textmate/` and `zed/grammar/`, byte-identical
   TextMate <-> VS Code asset parity, accurate `@dense` / Hurwitz / `.acc'` / `><` / `|>`
   highlighting in both `editors/textmate/zed.tmLanguage.json` and `docs/site/highlight.js`,
   and full `node editors/textmate/verify_grammar.mjs` pass.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import verify_evergreen_docs_and_examples as evergreen  # noqa: E402

FORBIDDEN_HOST_ONLY_RX = re.compile(r"E_HOST_ONLY_" + r"COMPILER", re.IGNORECASE)
FORBIDDEN_RT_SHIM_RX = re.compile(
    r"\brt_shim(?:\.(?:c|o))?\b|\brt_shim_ecs_v091\.h\b|\bmcp_tty_bridge\.(?:c|o)\b|\bmain_shim\.(?:c|o)\b",
    re.IGNORECASE,
)
STALE_TOOLCHAIN_RX = re.compile(
    r"three tightly integrated binaries|across all three binaries:\s*`zedc`,\s*`zedi`,\s*and\s*`zedsh`"
    r"|cargo test --workspace|cargo test -p zed-driver",
    re.IGNORECASE,
)


def _iter_doc_audit_files() -> list[tuple[Path, str]]:
    files: list[tuple[Path, str]] = []
    files.append((REPO_ROOT / "README.md", "README.md"))
    for p in sorted((REPO_ROOT / "docs").glob("*.md")):
        files.append((p, p.relative_to(REPO_ROOT).as_posix()))
    files.append((REPO_ROOT / "docs/site/index.html", "docs/site/index.html"))
    for p in sorted((REPO_ROOT / "docs/site/pages").glob("*.json")):
        files.append((p, p.relative_to(REPO_ROOT).as_posix()))
    for p in sorted((REPO_ROOT / "design").rglob("*.md")):
        files.append((p, p.relative_to(REPO_ROOT).as_posix()))
    files.append((REPO_ROOT / "editors/textmate/README.md", "editors/textmate/README.md"))
    for p in sorted((REPO_ROOT / "zed/grammar").iterdir()):
        if p.is_file():
            files.append((p, p.relative_to(REPO_ROOT).as_posix()))
    return files


class TestAgy59sEvergreenSpecGrammarSync(unittest.TestCase):
    def test_01_zero_stale_host_only_or_rt_shim_claims(self) -> None:
        # Negative fail-closed control on our regexes first.
        for bad in (
            "rejects with E_HOST_ONLY_" + "COMPILER",
            "requires rt_shim.c and -O2",
            "bundles lib/zed/rt_shim.o",
            "self-contained rt_shim bundling",
            "links mcp_tty_bridge.c",
        ):
            self.assertTrue(
                bool(FORBIDDEN_HOST_ONLY_RX.search(bad) or FORBIDDEN_RT_SHIM_RX.search(bad)),
                f"fail-closed regex missed stale token: {bad!r}",
            )

        hits: list[str] = []
        for abs_p, rel in _iter_doc_audit_files():
            text = abs_p.read_text(encoding="utf-8")
            for lineno, line in enumerate(text.splitlines(), 1):
                if FORBIDDEN_HOST_ONLY_RX.search(line):
                    hits.append(f"{rel}:{lineno}: stale host-only error token")
                if FORBIDDEN_RT_SHIM_RX.search(line):
                    hits.append(f"{rel}:{lineno}: stale rt_shim claim: {line.strip()[:120]}")
                if STALE_TOOLCHAIN_RX.search(line):
                    hits.append(f"{rel}:{lineno}: stale 3-binary/cargo claim: {line.strip()[:120]}")
        self.assertEqual(hits, [], "Stale claims found:\n" + "\n".join(hits))

    def test_02_zero_c_shim_four_bins_and_option_a_documented(self) -> None:
        required_tokens: dict[str, tuple[str, ...]] = {
            "README.md": (
                "zedc",
                "zedc-cross",
                "zedi",
                "zedsh",
                "libzed_rt_pure.a",
                "zed_start.o",
                "Option A",
                "@dense",
                "[complex(T)]",
                "[quat(T)]",
                "[oct(T)]",
                "E_DENSE_ELEM_PTR_BORROW",
            ),
            "docs/README.md": (
                "libzed_rt_pure.a",
                "zed_start.o",
                "Option A",
                "@dense",
                "E_DENSE_ELEM_PTR_BORROW",
            ),
            "docs/BOOTSTRAPPING.md": (
                "libzed_rt_pure.a",
                "zed_start.o",
                "--zero-c-shim",
                "zedc-cross",
                "zedi",
                "zedsh",
            ),
            "docs/CLI_REFERENCE.md": (
                "libzed_rt_pure.a",
                "zed_start.o",
                "--zero-c-shim",
                "zedc-cross",
                "zedi",
                "zedsh",
            ),
            "docs/RELEASE_DISTRIBUTION_SETUP.md": (
                "libzed_rt_pure.a",
                "zed_start.o",
                "--zero-c-shim",
                "zedc-cross",
            ),
            "design/04-type-system-and-verification/05-numerics-and-approx.md": (
                "Option A",
                "[complex(T)]",
                "[quat(T)]",
                "[oct(T)]",
                "@dense [bool]",
                "@dense [f4]",
                "@dense [int[0..=7]]",
                "alloc_words = data_words + 1",
            ),
            "design/05-compilation-and-runtime/09-dense-bitpacked-word-abi.md": (
                "libzed_rt_pure.a",
                "S1_ARR_AUX_DENSE",
                "guard word",
            ),
            "design/05-compilation-and-runtime/04-codegen-and-targets-part2.md": (
                "libzed_rt_pure.a",
                "zed_start.o",
                "--zero-c-shim",
                "444",
                "12",
                "zedc-cross",
                "zedi",
                "zedsh",
                "bin/lib",
            ),
            "design/ZED_AUTHORING_PROMPT.md": (
                "libzed_rt_pure.a",
                "zed_start.o",
                "--zero-c-shim",
                "Option A",
                "[Complex(T)]",
                "[Quat(T)]",
                "[Oct(T)]",
                "@dense [bool]",
                "@dense [f4]",
                "@dense [int[0..=7]]",
                "E_SYN_UNDOTTED_FIELD_REF",
                "E_SYN_EMPTY_STMT",
            ),
            "editors/textmate/README.md": (
                "zedc",
                "zedc-cross",
                "zedi",
                "zedsh",
                "libzed_rt_pure.a",
                "@dense",
                "complex(f64)",
                "quat(f32)",
                "oct(f64)",
            ),
        }
        for rel, tokens in required_tokens.items():
            txt = (REPO_ROOT / rel).read_text(encoding="utf-8")
            for tok in tokens:
                self.assertIn(tok, txt, f"{rel} missing required pre-release documentation token {tok!r}")

    def test_03_evergreen_hygiene_and_design_loc_limits(self) -> None:
        st = evergreen.run_self_test(zedc_bin=None)
        self.assertTrue(st["ok"], f"evergreen self-test failed: {st}")

        report = evergreen.audit_repo(REPO_ROOT, zedc_bin=None, allow_missing_zedc=True)
        self.assertTrue(report["ok"], f"evergreen audit violations:\n" + "\n".join(report["violations"]))
        self.assertEqual(report["checks"]["1_version_free_evergreen_docs"]["violations"], 0)
        self.assertEqual(report["checks"]["2_syntax_highlighted_pre_code_and_zero_raw_zed_fences"]["raw_zed_fences"], 0)
        self.assertEqual(
            report["checks"]["2_syntax_highlighted_pre_code_and_zero_raw_zed_fences"]["highlight_violations"],
            0,
        )
        self.assertEqual(
            report["checks"]["3_dotted_loop_fields_and_if_for_semicolon_hygiene"]["stale_undotted_loop_refs"],
            0,
        )
        self.assertEqual(
            report["checks"]["3_dotted_loop_fields_and_if_for_semicolon_hygiene"]["if_for_semicolon_violations"],
            0,
        )
        self.assertEqual(report["checks"]["4_zedpl_branding_only_zedlang_x_handle_exception"]["violations"], 0)

        for p in sorted((REPO_ROOT / "design").rglob("*.md")):
            rel = p.relative_to(REPO_ROOT).as_posix()
            if rel == "design/ZED_AUTHORING_PROMPT.md":
                continue
            loc = len(p.read_text(encoding="utf-8").splitlines())
            self.assertLessEqual(loc, 500, f"{rel} exceeds 500 LOC limit ({loc})")

    def test_04_editors_json_valid_and_textmate_vscode_parity(self) -> None:
        json_files = sorted((REPO_ROOT / "editors").rglob("*.json"))
        self.assertGreaterEqual(len(json_files), 4, "expected >= 4 JSON files under editors/")
        for jf in json_files:
            parsed = json.loads(jf.read_text(encoding="utf-8"))
            self.assertIsInstance(parsed, dict, f"{jf} must parse to a JSON object")

        for a_rel, b_rel in (
            ("editors/textmate/zed.tmLanguage.json", "zed/tooling/vscode_ext/syntaxes/zed.tmLanguage.json"),
            ("editors/textmate/language-configuration.json", "zed/tooling/vscode_ext/language-configuration.json"),
            ("editors/textmate/snippets/zed.json", "zed/tooling/vscode_ext/snippets/zed.json"),
        ):
            self.assertEqual(
                (REPO_ROOT / a_rel).read_bytes(),
                (REPO_ROOT / b_rel).read_bytes(),
                f"TextMate/VS Code drift detected between {a_rel} and {b_rel}",
            )

        tm = json.loads((REPO_ROOT / "editors/textmate/zed.tmLanguage.json").read_text(encoding="utf-8"))
        self.assertEqual(tm.get("scopeName"), "source.zed")
        annot_names = {p.get("name") for p in tm["repository"]["annotations"]["patterns"]}
        self.assertIn("storage.modifier.annotation.dense.zed", annot_names)
        self.assertIn("storage.modifier.annotation.unboxed.zed", annot_names)
        self.assertIn("storage.modifier.annotation.sentinel.zed", annot_names)
        op_names = {p.get("name") for p in tm["repository"]["operators"]["patterns"]}
        self.assertIn("keyword.operator.reduction.zed", op_names)
        self.assertIn("keyword.operator.pipe.zed", op_names)
        self.assertIn("dot-exposed", tm["repository"])

        proc = subprocess.run(
            ["node", "editors/textmate/verify_grammar.mjs"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, f"verify_grammar.mjs failed:\n{proc.stdout}\n{proc.stderr}")
        self.assertIn("TEXTMATE_NODE_VERIFY_OK", proc.stdout)

    def test_05_grammar_files_valid_and_synced(self) -> None:
        lex_txt = (REPO_ROOT / "zed/grammar/lexical.peg").read_text(encoding="utf-8")
        syn_txt = (REPO_ROOT / "zed/grammar/syntax.peg").read_text(encoding="utf-8")
        not_txt = (REPO_ROOT / "zed/grammar/notation.peg").read_text(encoding="utf-8")
        ebnf_txt = (REPO_ROOT / "zed/grammar/zed.ebnf").read_text(encoding="utf-8")

        self.assertIn("'><'", lex_txt)
        self.assertIn("'|>'", lex_txt)
        self.assertRegex(syn_txt, r"(?m)^IfStmt\s*=\s*'if'\s+head\(Expr12\)\s+Block.*Block\)\?\s+L1$")
        self.assertRegex(syn_txt, r"(?m)^ForStmt\s*=\s*For\s+L3$")
        self.assertRegex(syn_txt, r"(?m)^ExprStmt\s*=\s*Expr ';'\s+L1$")
        self.assertRegex(syn_txt, r"(?m)^DotFieldRef\s*=\s*'\.' Name\s+L6$")
        self.assertRegex(syn_txt, r"(?m)^BindTarget\s*=\s*'\.' Name \| Name \| WILD\s+L1$")
        self.assertIn("DocFence", not_txt)

        # Verify zed.ebnf stays non-normative, has zero undefined nonterminals, and matches lexical.peg FloatSuffix.
        header = "\n".join(ebnf_txt.splitlines()[:20])
        self.assertIn("lexical.peg", header)
        self.assertIn("syntax.peg", header)
        self.assertNotRegex(header, r"(?i)\bNormative EBNF reference\b")

        active = re.sub(r"\(\*.*?\*\)", "", ebnf_txt, flags=re.S)
        self.assertIn('"><"', active)
        self.assertIn('"|>"', active)
        self.assertNotRegex(active, r"\}\s*\+")

        lex_line = next(l for l in lex_txt.splitlines() if l.startswith("FloatSuffix"))
        peg_suffixes = set(re.findall(r"'([A-Za-z0-9_]+)'", lex_line))
        ebnf_fs = re.search(r"FloatSuffix\s*::=\s*(.*?);", active, flags=re.S)
        self.assertIsNotNone(ebnf_fs)
        assert ebnf_fs is not None
        ebnf_suffixes = set(re.findall(r'"([A-Za-z0-9_]+)"', ebnf_fs.group(1)))
        self.assertEqual(ebnf_suffixes, peg_suffixes)

        defs: set[str] = set()
        refs: set[str] = set()
        for rule in re.split(r";\s*", active):
            rule = rule.strip()
            if not rule or "::=" not in rule:
                continue
            lhs, rhs = rule.split("::=", 1)
            defs.add(lhs.strip())
            rhs_no_str = re.sub(r'"[^"]*"', " ", rhs)
            for ident in re.findall(r"\b[A-Z][A-Za-z0-9_]*\b", rhs_no_str):
                refs.add(ident)
        self.assertEqual(sorted(refs - defs), [], f"Undefined nonterminals in zed.ebnf: {sorted(refs - defs)}")

    def test_06_site_highlighter_covers_dense_hurwitz_dot_acc_reduce_and_pipe(self) -> None:
        js_probe = (
            "import { highlightZed } from './docs/site/highlight.js';\n"
            "import assert from 'node:assert/strict';\n"
            "assert.ok(highlightZed('@dense [bool]').includes('<span class=\"tok-ann\">@dense</span>'));\n"
            "for (const h of ['complex', 'quat', 'quaternion', 'oct', 'octonion', 'f4']) {\n"
            "  assert.ok(highlightZed(`${h}(f64)`).includes(`<span class=\"tok-type\">${h}</span>`), h);\n"
            "}\n"
            "assert.ok(highlightZed(\".acc' = .acc + 1;\").includes('<span class=\"tok-primed\">.acc\\'</span>'));\n"
            "assert.ok(highlightZed(\".acc' = .acc + 1;\").includes('<span class=\"tok-dotfield\">.acc</span>'));\n"
            "assert.ok(highlightZed('xs >< (+)').includes('<span class=\"tok-op\">&gt;&lt;</span>'));\n"
            "assert.ok(highlightZed('x |> f').includes('<span class=\"tok-op\">|&gt;</span>'));\n"
            "console.log('SITE_HIGHLIGHT_SYNC_OK');\n"
        )
        proc = subprocess.run(
            ["node", "--input-type=module", "-e", js_probe],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, f"site highlight check failed:\n{proc.stdout}\n{proc.stderr}")
        self.assertIn("SITE_HIGHLIGHT_SYNC_OK", proc.stdout)


if __name__ == "__main__":
    unittest.main(verbosity=2)
