#!/usr/bin/env python3
"""Pre-v0.9.1 final grammar flip readiness, codemod dry-run, and docs/grammar/MCP audit.

Strictly read-only verification script that:
  1. Dry-runs `scripts/codemod_v091_grammar.py` across `zed/` (reporting exact per-tree
     counts of remaining undotted block/loop state-field refs and remaining forbidden
     trailing `;` on non-bound `if`/`for` statements across `zed/prelude/`, `zed/lib/`,
     `zed/selfhost/`, `zed/backend/`, `zed/tests/`, `zed/corpus/`, and `zed/` total,
     plus asserting `continuation_warnings == 0`).
  2. Audits `README.md`, `design/**/*.md`, `zed/grammar/*`, TextMate/VS Code grammars,
     and the MCP authoring prompt (`design/ZED_AUTHORING_PROMPT.md` + embedded
     `zed/selfhost/zedc/mcp_*_data.zed`) for:
       - zero stale undotted loop-field examples (`E_SYN_UNDOTTED_FIELD_REF`),
       - zero forbidden trailing `;` on non-bound `if`/`for` or stray `;` (`E_SYN_EMPTY_STMT`),
       - zero Zed release version-number regressions in evergreen docs,
       - zero deprecated `zedlang` branding regressions (sole exception: `@ZedLang` X handle),
       - full 6-pillar pre-v0.9.1 spec/grammar/MCP coverage,
       - formal PEG/EBNF self-consistency and byte-identical TextMate <-> VS Code parity,
       - live design/docs/TextMate hygiene verification gates.

Exits 0 with a machine-readable JSON summary when all readiness gates pass, or 1 on any
violation (pass `--strict-zero-pending` after running the codemod to also require 0
remaining `.zed` edits across `zed/`).
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import html
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import codemod_v091_grammar as codemod  # noqa: E402

TREE_ORDER: tuple[str, ...] = (
    "zed/prelude",
    "zed/lib",
    "zed/selfhost",
    "zed/backend",
    "zed/tests",
    "zed/corpus",
    "zed/tooling",
    "zed/other",
)

VERSION_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("inline_zed_semver", re.compile(r"\bv0\.\d+(?:\.\d+)*\+?\b")),
    ("bare_zed_semver", re.compile(r"(?<![0-9.])0\.[789]\.\d+\b")),
    (
        "prefixed_zed_version",
        re.compile(r"\b(?:Zed|zedc|zedc-cross|zedi|zedsh|zedpl)\s+v\d+(?:\.\d+)*\+?\b", re.I),
    ),
    (
        "temporal_version_phrase",
        re.compile(
            r"\b(?:since|as of|starting in|new in|added in|introduced in|removed in|deprecated in|planned for)\s+v\d+(?:\.\d+)*\+?\b",
            re.I,
        ),
    ),
    ("pre_version_tag", re.compile(r"\bpre-v\d+(?:\.\d+)*\b", re.I)),
)

EXCLUDED_DOC_BASENAMES: frozenset[str] = frozenset({"CLAUDE_AUDIT.md", "CODEX_AUDIT.md"})


def _is_excluded_doc(rel_path: str) -> bool:
    base = Path(rel_path).name
    return (
        base in EXCLUDED_DOC_BASENAMES
        or re.match(r"^CHANGELOG", base, re.I) is not None
        or re.match(r"^RELEASE", base, re.I) is not None
    )


def _classify_zed_tree(rel_path: str) -> str:
    parts = rel_path.split("/")
    if len(parts) >= 2 and parts[0] == "zed":
        prefix = f"zed/{parts[1]}"
        if prefix in TREE_ORDER:
            return prefix
    return "zed/other"


def _dry_run_one_zed(path_str: str) -> tuple[str, dict[str, int]]:
    src = Path(path_str).read_text(encoding="utf-8")
    _, st = codemod.transform_source(src)
    return (
        path_str,
        {
            "files_scanned": 1,
            "files_changed": 1 if st.edits_total > 0 else 0,
            "semi_stripped": st.semi_stripped,
            "dot_reads": st.dot_reads,
            "dot_writes": st.dot_writes,
            "dot_mut_calls": st.dot_mut_calls,
            "dot_unpunned": st.dot_unpunned,
            "initial_dot_fields": st.initial_dot_fields,
            "continuation_guards": st.continuation_guards,
            "continuation_warnings": st.continuation_warnings,
            "edits_total": st.edits_total,
        },
    )


def _empty_bucket() -> dict[str, int]:
    return {
        "files_scanned": 0,
        "files_changed": 0,
        "semi_stripped": 0,
        "dot_reads": 0,
        "dot_writes": 0,
        "dot_mut_calls": 0,
        "dot_unpunned": 0,
        "initial_dot_fields": 0,
        "continuation_guards": 0,
        "continuation_warnings": 0,
        "edits_total": 0,
    }


def _format_bucket(raw: dict[str, int]) -> dict[str, Any]:
    undotted_total = (
        raw["dot_reads"] + raw["dot_writes"] + raw["dot_mut_calls"] + raw["dot_unpunned"]
    )
    return {
        "files_scanned": raw["files_scanned"],
        "files_changed": raw["files_changed"],
        "undotted_block_field_refs": {
            "total": undotted_total,
            "dot_reads": raw["dot_reads"],
            "dot_writes": raw["dot_writes"],
            "dot_mut_calls": raw["dot_mut_calls"],
            "dot_unpunned": raw["dot_unpunned"],
            "initial_dot_fields": raw["initial_dot_fields"],
        },
        "nonbound_if_for_trailing_semi": raw["semi_stripped"],
        "continuation_guards": raw["continuation_guards"],
        "continuation_warnings": raw["continuation_warnings"],
        "edits_total": raw["edits_total"],
    }


def run_codemod_dry_run(repo_root: Path, jobs: int) -> dict[str, Any]:
    t0 = time.monotonic()
    zed_root = repo_root / "zed"
    files = codemod.collect_zed_files([str(zed_root)])
    buckets: dict[str, dict[str, int]] = {name: _empty_bucket() for name in TREE_ORDER}
    totals = _empty_bucket()
    ranked: list[tuple[int, str, int, int]] = []

    if jobs > 1 and len(files) >= 64:
        with ProcessPoolExecutor(max_workers=jobs) as pool:
            results = list(pool.map(_dry_run_one_zed, files, chunksize=32))
    else:
        results = [_dry_run_one_zed(f) for f in files]

    for abs_path, rec in results:
        rel = Path(abs_path).resolve().relative_to(repo_root.resolve()).as_posix()
        tree = _classify_zed_tree(rel)
        for k, v in rec.items():
            buckets[tree][k] += v
            totals[k] += v
        if rec["edits_total"] > 0 and tree in ("zed/prelude", "zed/lib", "zed/selfhost"):
            undot = (
                rec["dot_reads"]
                + rec["dot_writes"]
                + rec["dot_mut_calls"]
                + rec["dot_unpunned"]
            )
            ranked.append((rec["edits_total"], rel, undot, rec["semi_stripped"]))

    ranked.sort(key=lambda item: (-item[0], item[1]))
    elapsed_ms = round((time.monotonic() - t0) * 1000.0, 1)
    return {
        "codemod_script": "scripts/codemod_v091_grammar.py",
        "mode": "dry-run (read-only)",
        "semicolon_rule": "forbidden_trailing_semi_on_nonbound_if_for_E_SYN_EMPTY_STMT_mandatory_semi_on_bound_forms",
        "elapsed_ms": elapsed_ms,
        "totals": _format_bucket(totals),
        "by_tree": {name: _format_bucket(buckets[name]) for name in TREE_ORDER},
        "top_pending_core_files": [
            {
                "file": rel,
                "edits_total": edits,
                "undotted_block_field_refs": undot,
                "nonbound_if_for_trailing_semi": semi,
            }
            for edits, rel, undot, semi in ranked[:10]
        ],
    }


def _collect_evergreen_docs(repo_root: Path) -> list[tuple[Path, str]]:
    out: list[tuple[Path, str]] = []
    readme = repo_root / "README.md"
    if readme.is_file():
        out.append((readme, "README.md"))
    design_dir = repo_root / "design"
    for p in sorted(design_dir.rglob("*.md")):
        rel = p.relative_to(repo_root).as_posix()
        if not _is_excluded_doc(rel):
            out.append((p, rel))
    return out


def _count_live_diag_catalog(repo_root: Path) -> int:
    diag_dir = repo_root / "zed" / "selfhost" / "diag"
    seen: set[str] = set()
    for p in sorted(diag_dir.glob("diag_catalog_part*.zed")):
        raw = p.read_text(encoding="utf-8")
        txt = re.sub(r'"\s*\n\s*\+\+\s*"', "", raw)
        for m in re.finditer(r'rule_explain_new\(\s*"([EWR]_[A-Z0-9_]+)"', txt):
            seen.add(m.group(1))
        for m in re.finditer(r'(?:^|"|\\n)([EWR]_[A-Z0-9_]+)\\t', txt, re.M):
            seen.add(m.group(1))
    return len(seen)


def audit_design_and_mcp(repo_root: Path) -> dict[str, Any]:
    docs = _collect_evergreen_docs(repo_root)
    mcp_zed_files = [
        ("zed/selfhost/zedc/mcp_prompt_pillars_data.zed", repo_root / "zed/selfhost/zedc/mcp_prompt_pillars_data.zed"),
        ("zed/selfhost/zedc/mcp_resources_prompts_data.zed", repo_root / "zed/selfhost/zedc/mcp_resources_prompts_data.zed"),
    ]
    violations: list[str] = []
    code_blocks_checked = 0
    stale_undotted_examples = 0
    stale_if_for_semi_examples = 0
    version_regressions = 0
    branding_regressions = 0
    loc_violations = 0
    raw_zed_fences = 0

    diag_catalog_count = _count_live_diag_catalog(repo_root)
    diag_count_re = re.compile(
        r"\b(\d{3,4})(?:-code)?\s+(?:(?:offline|permanent|E_/W_/R_)\s+)*(?:diagnostic|rule|cataloged|catalog)\b",
        re.I,
    )

    for abs_path, rel in docs:
        content = abs_path.read_text(encoding="utf-8")
        lines = content.splitlines()

        # 500 LOC limit for design/**/*.md except design/ZED_AUTHORING_PROMPT.md
        if rel.startswith("design/") and rel != "design/ZED_AUTHORING_PROMPT.md" and len(lines) > 500:
            loc_violations += 1
            violations.append(f"{rel}: exceeds 500 LOC ({len(lines)})")

        # Live diagnostic count parity in design/
        if rel.startswith("design/"):
            cleaned = content.replace("`", "").replace("*", "")
            for m in diag_count_re.finditer(cleaned):
                declared = int(m.group(1))
                if declared != diag_catalog_count:
                    violations.append(
                        f"{rel}: stale diagnostic count '{m.group(0)}' ({declared} != live {diag_catalog_count})"
                    )

        # Line-by-line version, raw fence, branding, and inline backtick checks
        for lineno, line in enumerate(lines, 1):
            if re.match(r"^\s*```+\s*zed\b", line, re.I):
                raw_zed_fences += 1
                violations.append(f"{rel}:{lineno}: raw ```zed fence (must use <pre><code> with <b>/<i>)")

            for pat_name, pat in VERSION_PATTERNS:
                for m in pat.finditer(line):
                    version_regressions += 1
                    violations.append(f"{rel}:{lineno}: version regression ({pat_name}): {m.group(0)!r}")

            # Branding check: zedlang is banned everywhere except the @ZedLang X handle note in README.md
            if re.search(r"zedlang", line, re.I):
                allowed_x_handle = rel == "README.md" and (
                    "@ZedLang" in line or "not ZedLang" in line
                )
                if not allowed_x_handle:
                    branding_regressions += 1
                    violations.append(f"{rel}:{lineno}: deprecated 'zedlang' branding")

            # Inline backtick undotted loop-field / non-bound if/for `;` check
            if not any(
                tok in line
                for tok in ("✗", "REJECTED", "E_SYN_EMPTY_STMT", "E_SYN_UNDOTTED_FIELD_REF")
            ):
                for bm in re.finditer(r"`([^`]+)`", line):
                    seg = bm.group(1)
                    if "initial ." in seg:
                        fields = re.findall(r"initial\s+\.([A-Za-z_][A-Za-z0-9_]*)", seg)
                        after = seg.split("initial", 1)[1]
                        for f in fields:
                            rest = re.sub(rf"\.{f}\b[^;]*;", "", after, count=1)
                            if re.search(rf"(?<![.A-Za-z0-9_#@]){f}(?:'|\*\.|\s*[<>=!+\-*/])", rest):
                                stale_undotted_examples += 1
                                violations.append(f"{rel}:{lineno}: stale inline undotted loop ref `{seg}`")
                    if re.search(r"(?:^|[;{]\s*)(?:if|for)\b[^{}=;]*\{[^{}]*\}\s*;", seg):
                        if not re.search(r"=\s*(?:if|for)\b", seg):
                            stale_if_for_semi_examples += 1
                            violations.append(
                                f"{rel}:{lineno}: stale inline trailing `;` on non-bound if/for `{seg}`"
                            )

        # Codemod AST/lexical sweep over every <pre><code> block
        for m in re.finditer(r"<pre><code>([\s\S]*?)</code></pre>", content):
            code_blocks_checked += 1
            block_line = content[: m.start()].count("\n") + 1
            plain = html.unescape(re.sub(r"</?(?:b|i)>", "", m.group(1)))
            first = plain.lstrip().splitlines()[0] if plain.strip() else ""
            if re.match(r"^//\s*✗", first):
                continue
            masked = "\n".join(
                ""
                if any(
                    tok in l
                    for tok in ("✗", "REJECTED", "E_SYN_EMPTY_STMT", "E_SYN_UNDOTTED_FIELD_REF")
                )
                else l
                for l in plain.splitlines()
            )
            _, st = codemod.transform_source(masked)
            undot = st.dot_reads + st.dot_writes + st.dot_mut_calls + st.dot_unpunned
            if undot > 0:
                stale_undotted_examples += undot
                violations.append(
                    f"{rel}:{block_line}: {undot} stale undotted loop-field ref(s) in <pre><code>"
                )
            if st.semi_stripped > 0:
                stale_if_for_semi_examples += st.semi_stripped
                violations.append(
                    f"{rel}:{block_line}: {st.semi_stripped} forbidden trailing `;` on non-bound if/for in <pre><code>"
                )

    # Check embedded MCP prompt .zed sources for zero version/branding/undotted regressions
    mcp_files_checked = 0
    for rel, abs_path in mcp_zed_files:
        if not abs_path.is_file():
            violations.append(f"{rel}: missing embedded MCP prompt source file")
            continue
        mcp_files_checked += 1
        text = abs_path.read_text(encoding="utf-8")
        for lineno, line in enumerate(text.splitlines(), 1):
            for pat_name, pat in VERSION_PATTERNS:
                for m in pat.finditer(line):
                    version_regressions += 1
                    violations.append(f"{rel}:{lineno}: MCP prompt version regression ({pat_name}): {m.group(0)!r}")
            if re.search(r"zedlang", line, re.I):
                branding_regressions += 1
                violations.append(f"{rel}:{lineno}: MCP prompt deprecated 'zedlang' branding")

    # Verify all 6 pre-v0.9.1 feature pillars are documented in design/ & MCP authoring prompt
    authoring_prompt = (repo_root / "design/ZED_AUTHORING_PROMPT.md").read_text(encoding="utf-8")
    codegen_part2 = (repo_root / "design/05-compilation-and-runtime/04-codegen-and-targets-part2.md").read_text(
        encoding="utf-8"
    )
    numerics = (repo_root / "design/04-type-system-and-verification/05-numerics-and-approx.md").read_text(
        encoding="utf-8"
    )
    ffi_doc = (repo_root / "design/05-compilation-and-runtime/06-ffi-and-interoperability.md").read_text(
        encoding="utf-8"
    )
    perceus_doc = (repo_root / "design/05-compilation-and-runtime/09-perceus-resources-and-idempotency.md").read_text(
        encoding="utf-8"
    )
    dense_doc = (repo_root / "design/05-compilation-and-runtime/09-dense-bitpacked-word-abi.md").read_text(
        encoding="utf-8"
    )
    grammar_doc = (repo_root / "design/02-lexical-and-syntax/02-grammar-and-surface.md").read_text(
        encoding="utf-8"
    )

    pillar_checks: dict[str, bool] = {
        "1_mandatory_dot_loop_fields": all(
            tok in authoring_prompt and tok in grammar_doc
            for tok in ("E_SYN_UNDOTTED_FIELD_REF", ".acc'", "initial .acc")
        ),
        "2_forbidden_nonbound_if_for_semi_and_empty_stmt": all(
            tok in authoring_prompt and tok in grammar_doc
            for tok in ("E_SYN_EMPTY_STMT", "non-bound", "FORBIDDEN")
        ),
        "3_option_a_packed_hurwitz_and_dense_guard_word": (
            all(tok in numerics for tok in ("Option A", "[oct(f64)]", "@dense [bool]", "@dense [f4]", "@dense [int[0..=7]]", "alloc_words = data_words + 1"))
            and all(tok in authoring_prompt for tok in ("Option A", "[Complex(T)]", "[Quat(T)]", "[Oct(T)]", "@dense [bool]", "@dense [f4]", "@dense [int[0..=7]]", "+1"))
            and "guard word" in dense_doc.lower()
        ),
        "4_all_5_min_aws_pillars": (
            "@borrowed" in ffi_doc
            and "f32x4" in numerics
            and "Handle(T)" in grammar_doc
            and "cs[c]*.method" in perceus_doc
            and "@unboxed" in grammar_doc
            and all(tok in authoring_prompt for tok in ("@borrowed", "f32x4", "Handle(T)", "cs[c]*.method", "@unboxed"))
        ),
        "5_zero_c_shim_and_4_standalone_bins_12_zabi_plugins": (
            all(tok in codegen_part2 for tok in ("libzed_rt_pure.a", "--zero-c-shim", "444", "12", "zedc-cross", "zedi", "zedsh", "bin/lib"))
            and all(tok in authoring_prompt for tok in ("libzed_rt_pure.a", "--zero-c-shim", "444", "12", "zedc-cross", "zedi", "zedsh", "bin/lib"))
        ),
        "6_evergreen_version_free_zedpl_branding": (
            version_regressions == 0 and branding_regressions == 0 and "zedpl" in authoring_prompt
        ),
    }
    for pillar_name, ok in pillar_checks.items():
        if not ok:
            violations.append(f"pillar coverage check failed: {pillar_name}")

    return {
        "evergreen_docs_checked": len(docs),
        "embedded_mcp_files_checked": mcp_files_checked,
        "pre_code_blocks_checked": code_blocks_checked,
        "live_diag_catalog_rules": diag_catalog_count,
        "stale_undotted_examples": stale_undotted_examples,
        "stale_if_for_semi_examples": stale_if_for_semi_examples,
        "version_regressions": version_regressions,
        "branding_regressions": branding_regressions,
        "loc_violations": loc_violations,
        "raw_zed_fences": raw_zed_fences,
        "pillar_checks": pillar_checks,
        "violations": violations,
        "ok": len(violations) == 0,
    }


def audit_grammar_and_textmate(repo_root: Path) -> dict[str, Any]:
    violations: list[str] = []
    lex_path = repo_root / "zed/grammar/lexical.peg"
    syn_path = repo_root / "zed/grammar/syntax.peg"
    ebnf_path = repo_root / "zed/grammar/zed.ebnf"
    tm_path = repo_root / "editors/textmate/zed.tmLanguage.json"
    vs_path = repo_root / "zed/tooling/vscode_ext/syntaxes/zed.tmLanguage.json"

    lex_txt = lex_path.read_text(encoding="utf-8")
    syn_txt = syn_path.read_text(encoding="utf-8")
    ebnf_txt = ebnf_path.read_text(encoding="utf-8")

    # 1. Check no version numbers or zedlang in zed/grammar/*
    for rel, txt in (
        ("zed/grammar/lexical.peg", lex_txt),
        ("zed/grammar/syntax.peg", syn_txt),
        ("zed/grammar/zed.ebnf", ebnf_txt),
    ):
        for lineno, line in enumerate(txt.splitlines(), 1):
            for pat_name, pat in VERSION_PATTERNS:
                for m in pat.finditer(line):
                    violations.append(f"{rel}:{lineno}: version regression ({pat_name}): {m.group(0)!r}")
            if re.search(r"zedlang", line, re.I):
                violations.append(f"{rel}:{lineno}: deprecated 'zedlang' branding")

    # 2. Check normative syntax.peg rules
    if not re.search(r"^IfStmt\s*=\s*'if'\s+head\(Expr12\)\s+Block.*Block\)\?\s+L1$", syn_txt, re.M):
        violations.append("zed/grammar/syntax.peg: IfStmt missing or carries unexpected trailing ';'")
    if not re.search(r"^ForStmt\s*=\s*For\s+L3$", syn_txt, re.M):
        violations.append("zed/grammar/syntax.peg: ForStmt missing or carries unexpected trailing ';'")
    if not re.search(r"^ExprStmt\s*=\s*Expr ';'\s+L1$", syn_txt, re.M):
        violations.append("zed/grammar/syntax.peg: ExprStmt must require ';'")
    if not re.search(r"^DotFieldRef\s*=\s*'\.' Name\s+L6$", syn_txt, re.M):
        violations.append("zed/grammar/syntax.peg: DotFieldRef missing")
    if not re.search(r"^BindTarget\s*=\s*'\.' Name \| Name \| WILD\s+L1$", syn_txt, re.M):
        violations.append("zed/grammar/syntax.peg: BindTarget missing dotted '.Name'")
    if not re.search(r"^SpreadSuffix\s*=\s*'\*\.' Name '\('", syn_txt, re.M):
        violations.append("zed/grammar/syntax.peg: SpreadSuffix missing")

    # 3. Check zed.ebnf self-consistency & W26 compliance
    header = "\n".join(ebnf_txt.splitlines()[:20])
    if re.search(r"\bNormative EBNF reference\b", header, re.I):
        violations.append("zed/grammar/zed.ebnf: header must remain non-normative")
    if "lexical.peg" not in header or "syntax.peg" not in header:
        violations.append("zed/grammar/zed.ebnf: header must defer to lexical.peg and syntax.peg")

    active = re.sub(r"\(\*.*?\*\)", "", ebnf_txt, flags=re.S)
    if re.search(r"\}\s*\+", active):
        violations.append("zed/grammar/zed.ebnf: contains unexplained '{ ... }+' notation")
    for forbidden in ("DenseArrayType", "UnboxedArrayType", "PackedArrayType", "HurwitzArrayType", "HurwitzType"):
        if re.search(rf"\b{forbidden}\b", active):
            violations.append(f"zed/grammar/zed.ebnf: active EBNF contains unimplemented {forbidden}")

    lex_line = next((l for l in lex_txt.splitlines() if l.startswith("FloatSuffix")), "")
    peg_suffixes = set(re.findall(r"'([A-Za-z0-9_]+)'", lex_line))
    ebnf_fs = re.search(r"FloatSuffix\s*::=\s*(.*?);", active, re.S)
    if not ebnf_fs:
        violations.append("zed/grammar/zed.ebnf: missing FloatSuffix")
    else:
        ebnf_suffixes = set(re.findall(r'"([A-Za-z0-9_]+)"', ebnf_fs.group(1)))
        if ebnf_suffixes != peg_suffixes:
            violations.append(
                f"zed/grammar/zed.ebnf: FloatSuffix drift vs lexical.peg ({ebnf_suffixes ^ peg_suffixes})"
            )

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
    undefined = sorted(refs - defs)
    if undefined:
        violations.append(f"zed/grammar/zed.ebnf: undefined nonterminals {undefined}")
    for req in (
        "IfStmt",
        "ForStmt",
        "ExprStmt",
        "Initial",
        "Binding",
        "BindTarget",
        "DotFieldRef",
        "PostfixSuffix",
        "StructDecl",
        "GrammarBlock",
        "TestTable",
    ):
        if req not in defs:
            violations.append(f"zed/grammar/zed.ebnf: missing production {req}")

    # 4. Check TextMate <-> VS Code byte-identical parity & required scopes
    asset_pairs = (
        ("editors/textmate/zed.tmLanguage.json", "zed/tooling/vscode_ext/syntaxes/zed.tmLanguage.json"),
        ("editors/textmate/language-configuration.json", "zed/tooling/vscode_ext/language-configuration.json"),
        ("editors/textmate/snippets/zed.json", "zed/tooling/vscode_ext/snippets/zed.json"),
    )
    byte_identical = True
    for a_rel, b_rel in asset_pairs:
        if (repo_root / a_rel).read_bytes() != (repo_root / b_rel).read_bytes():
            byte_identical = False
            violations.append(f"TextMate/VS Code drift: {a_rel} != {b_rel}")

    tm_json = json.loads(tm_path.read_text(encoding="utf-8"))
    annot_names = {p.get("name") for p in tm_json["repository"]["annotations"]["patterns"]}
    for req_scope in (
        "storage.modifier.annotation.dense.zed",
        "storage.modifier.annotation.unboxed.zed",
        "storage.modifier.annotation.sentinel.zed",
    ):
        if req_scope not in annot_names:
            violations.append(f"editors/textmate/zed.tmLanguage.json: missing {req_scope}")
    if "dot-exposed" not in tm_json["repository"]:
        violations.append("editors/textmate/zed.tmLanguage.json: missing dot-exposed repository rule")
    hurwitz_rule = next(
        (p for p in tm_json["repository"]["types"]["patterns"] if p.get("name") == "support.type.algebra.hurwitz.zed"),
        None,
    )
    if not hurwitz_rule:
        violations.append("editors/textmate/zed.tmLanguage.json: missing support.type.algebra.hurwitz.zed")
    else:
        h_re = re.compile(hurwitz_rule["match"])
        for sample in ("Complex(f64)", "Quat(f32)", "Oct(f64)", "complex(f64)", "quat(f32)", "oct(f64)"):
            if not h_re.search(sample):
                violations.append(f"editors/textmate/zed.tmLanguage.json: Hurwitz rule did not match {sample}")

    return {
        "ebnf_productions": len(defs),
        "ebnf_undefined_nonterminals": len(undefined),
        "textmate_vscode_byte_identical": byte_identical,
        "violations": violations,
        "ok": len(violations) == 0,
    }


def run_node_gates(repo_root: Path) -> dict[str, Any]:
    gates = (
        ("docs_grammar_hygiene", ["node", "scripts/tests/test_v091_docs_grammar_hygiene_rtg.mjs"]),
        ("design_hygiene", ["node", "docs/site/runtime/test_design_hygiene.mjs"]),
        ("textmate_verify", ["node", "editors/textmate/verify_grammar.mjs"]),
        ("vscode_ext_smoke", ["node", "zed/tooling/vscode_ext/test/smoke.test.js"]),
    )
    out: dict[str, Any] = {}
    all_ok = True
    for name, cmd in gates:
        proc = subprocess.run(cmd, cwd=repo_root, capture_output=True, text=True)
        ok = proc.returncode == 0
        if not ok:
            all_ok = False
        summary = (proc.stdout.strip() or proc.stderr.strip()).splitlines()[-1] if (proc.stdout or proc.stderr) else ""
        out[name] = {"ok": ok, "returncode": proc.returncode, "summary": summary}
    return {"ok": all_ok, "gates": out}


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--repo-root",
        default=str(SCRIPT_DIR.parent),
        help="Repository root directory (default: parent of scripts/).",
    )
    ap.add_argument(
        "--jobs",
        type=int,
        default=min(8, os.cpu_count() or 1),
        help="Worker processes for codemod dry-run across zed/.",
    )
    ap.add_argument(
        "--strict-zero-pending",
        action="store_true",
        help="Also fail if any .zed file under zed/ still needs codemod edits.",
    )
    ap.add_argument(
        "--compact",
        action="store_true",
        help="Emit single-line compact JSON instead of pretty-printed JSON.",
    )
    return ap.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    repo_root = Path(args.repo_root).resolve()

    dry_run = run_codemod_dry_run(repo_root, max(1, args.jobs))
    docs_mcp = audit_design_and_mcp(repo_root)
    grammar_tm = audit_grammar_and_textmate(repo_root)
    node_gates = run_node_gates(repo_root)

    codemod_safe = dry_run["totals"]["continuation_warnings"] == 0
    zero_pending_ok = (not args.strict_zero_pending) or (dry_run["totals"]["files_changed"] == 0)

    ready = bool(codemod_safe and zero_pending_ok and docs_mcp["ok"] and grammar_tm["ok"] and node_gates["ok"])

    report = {
        "status": "READY" if ready else "FAILED",
        "ok": ready,
        "codemod_safe": codemod_safe,
        "strict_zero_pending": bool(args.strict_zero_pending),
        "codemod_dry_run": dry_run,
        "design_and_mcp_audit": docs_mcp,
        "grammar_and_textmate_audit": grammar_tm,
        "external_gates": node_gates,
    }

    if args.compact:
        print(json.dumps(report, separators=(",", ":")))
    else:
        print(json.dumps(report, indent=2))
    return 0 if ready else 1


if __name__ == "__main__":
    raise SystemExit(main())
