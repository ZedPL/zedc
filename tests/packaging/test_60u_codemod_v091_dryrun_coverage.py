#!/usr/bin/env python3
"""Pre-v0.9.1 grammar codemod dry-run, edge-case & live-compiler coverage suite (`agy60u`).

Covers:
  1. Nested `.acc` / `.acc'` / `.acc*.method(...)` block field refs, nested loops,
     inner shadowing (locals, non-dot loops, index vars, nested recursive functions),
     un-punning, token-fusion safety (`0.. .acc`, `2* .acc`), nested primed tuple
     unwrapping, and Form-2 loop tail guards (`_ = ();`).
  2. Mandatory vs forbidden `;` on `if` / `for` (strip trailing `;` on non-bound braced
     `if` / `for`, preserve `;` on bound/expression/ternary/`loop`/`match`/`return`
     forms, insert indentation- & CRLF-preserving `_ = ();` continuation guards).
  3. Stray `;` (`E_SYN_EMPTY_STMT`) removal across top-level, blocks, loops, and
     declarations while preserving `[T; N]`, `@annot;`, and single ZED-001 `test` `;`.
  4. Comments (`//`, `///`, `//!`, nested `/* ... /* ... */ ... */`) and strings
     (double-quoted, triple-quoted, backtick, escaped `\\${acc}` vs live `${.acc}`).
  5. `<= 110C` line-length tracking (`lines_over_110_new`) and canonical wrapping
     preservation via `--fmt-over-110`.
  6. Fast `--dry-run` (zero repo mutation) and `--write` temp-copy roundtrip over
     representative `zed/selfhost/stage1_driver` + `zed/prelude` files verified with
     `/tmp/stage2_latest check` AND `/tmp/s1_v25 check` plus strict 2-pass idempotence.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parents[2]
CODEMOD_SCRIPT = REPO_ROOT / "scripts" / "codemod_v091_grammar.py"
STAGE2_BIN = Path(os.environ.get("ZED_STAGE2_BIN", "/tmp/stage2_latest"))
S1_V25_BIN = Path(os.environ.get("ZED_S1_V25_BIN", "/tmp/s1_v25"))

sys.path.insert(0, str(REPO_ROOT / "scripts"))
import codemod_v091_grammar as cm  # noqa: E402

# Curated fast-checking representative subset spanning stage1_driver + prelude:
# exercises semi_stripped, dot_reads, dot_writes, dot_mut_calls, continuation_guards,
# nested_tuple_unwrapped, loop_tail_guards, and lines_over_110_new -> 0 wrapping.
REPRESENTATIVE_STAGE1_DRIVER: tuple[str, ...] = (
    "zed/selfhost/stage1_driver/import_scan.zed",
    "zed/selfhost/stage1_driver/record_canon.zed",
    "zed/selfhost/stage1_driver/s1_dense_surface_meta.zed",
    "zed/selfhost/stage1_driver/static_range_const.zed",
    "zed/selfhost/stage1_driver/fs_io.zed",
)

REPRESENTATIVE_PRELUDE: tuple[str, ...] = (
    "zed/prelude/rt_core/rt_int_math.zed",
    "zed/prelude/rt_core/rt_bigint.zed",
    "zed/prelude/rt_core/rt_ecs_packed_store.zed",
    "zed/prelude/rt_core/rt_fmt_interp.zed",
    "zed/prelude/containers/deque.zed",
    "zed/prelude/containers/interval_set.zed",
    "zed/prelude/rt_exports_s1_num/s1_num_alg_ops.zed",
    "zed/prelude/rt_exports_s1_num/s1_num_alg_math.zed",
)

REPRESENTATIVE_FILES: tuple[str, ...] = REPRESENTATIVE_STAGE1_DRIVER + REPRESENTATIVE_PRELUDE

LEGACY_STAGE2_DOT_MARKERS: tuple[str, ...] = (
    "leading `.` is only valid on block-binding LHS targets",
    "leading `.` is not allowed on next-state update",
)


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _run_cmd(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    timeout: int = 30,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd is not None else None,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )


def _mirror_repo_for_temp_write(dst_root: Path, rel_paths: tuple[str, ...]) -> list[Path]:
    """Creates an isolated temp workspace mirroring `REPO_ROOT` where `rel_paths` are real
    writable copies and all untouched sibling files/directories are read-only symlinks."""
    copied_set = set(rel_paths)
    dirs_to_expand: set[Path] = {Path(".")}
    for rel in rel_paths:
        cur = Path(rel).parent
        while str(cur) != ".":
            dirs_to_expand.add(cur)
            cur = cur.parent

    for rel_dir in sorted(dirs_to_expand, key=lambda p: len(p.parts)):
        (dst_root / rel_dir).mkdir(parents=True, exist_ok=True)
        for item in (REPO_ROOT / rel_dir).iterdir():
            rel_item = item.relative_to(REPO_ROOT)
            dst_item = dst_root / rel_item
            if str(rel_item) in copied_set:
                shutil.copy2(item, dst_item)
            elif rel_item in dirs_to_expand:
                dst_item.mkdir(parents=True, exist_ok=True)
            elif not dst_item.exists() and not dst_item.is_symlink():
                dst_item.symlink_to(item)

    return [dst_root / rel for rel in rel_paths]


def _compiler_supports_v091_dot_refs(compiler_bin: Path) -> bool:
    """Probes whether `compiler_bin check` accepts v0.9.1 `.acc` / `.acc'` loop field refs."""
    probe_src = (
        "probe_v091_dot(n: int) -> int = loop i {\n"
        "    initial .acc = 0;\n"
        "    while i < n;\n"
        "    if i > 0 {\n"
        "        .acc' = .acc + i;\n"
        "    }\n"
        "}.acc;\n"
    )
    with tempfile.TemporaryDirectory(prefix="test60u_probe_") as td:
        fp = Path(td) / "probe.zed"
        fp.write_text(probe_src, encoding="utf-8")
        proc = _run_cmd([str(compiler_bin), "check", str(fp)], timeout=15)
        return proc.returncode == 0


class Test60uCodemodV091DryrunCoverage(unittest.TestCase):
    """Comprehensive pre-v0.9.1 grammar edge-case + dry-run + live-compiler roundtrip suite."""

    def assertTransform(self, src: str, expected: str) -> cm.FileStats:
        got, stats = cm.transform_source(src)
        self.assertEqual(
            got,
            expected,
            f"Pass-1 mismatch:\n--- GOT ---\n{got}\n--- EXPECTED ---\n{expected}",
        )
        got2, stats2 = cm.transform_source(got)
        self.assertEqual(
            got2,
            got,
            f"Not idempotent:\n--- PASS 1 ---\n{got}\n--- PASS 2 ---\n{got2}",
        )
        self.assertEqual(stats2.edits_total, 0, f"Pass-2 emitted unexpected edits: {stats2}")
        return stats

    # --- Group 1: Nested `.acc` / `.acc'` / `.acc*.method(...)` block field refs ---

    def test_01_nested_loops_dot_reads_writes_mut_calls_and_shadowing(self) -> None:
        src = (
            "nested_calc(n: int) -> int = loop i {\n"
            "    initial .outer = 0;\n"
            "    initial .acc = 1;\n"
            "    initial .buf: [int] = [];\n"
            "    while i < n;\n"
            "    mid = loop j {\n"
            "        initial .acc = acc + 2;\n"
            "        while j < 3;\n"
            "        inner = loop acc {\n"
            "            initial priv = outer + acc;\n"
            "            while acc < 2;\n"
            "            priv' = priv + outer;\n"
            "            priv'\n"
            "        };\n"
            "        buf*.push(acc + inner);\n"
            "        acc' = acc + inner;\n"
            "        outer' = outer + acc;\n"
            "    };\n"
            "    acc' = acc + mid.acc + buf.len;\n"
            "}.acc;\n"
        )
        exp = (
            "nested_calc(n: int) -> int = loop i {\n"
            "    initial .outer = 0;\n"
            "    initial .acc = 1;\n"
            "    initial .buf: [int] = [];\n"
            "    while i < n;\n"
            "    mid = loop j {\n"
            "        initial .acc = .acc + 2;\n"
            "        while j < 3;\n"
            "        inner = loop acc {\n"
            "            initial priv = .outer + .acc;\n"
            "            while acc < 2;\n"
            "            priv' = priv + .outer;\n"
            "            priv'\n"
            "        };\n"
            "        .buf*.push(.acc + inner);\n"
            "        .acc' = .acc + inner;\n"
            "        .outer' = .outer + .acc;\n"
            "    };\n"
            "    .acc' = .acc + mid.acc + .buf.len;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.initial_dot_fields, 4)
        self.assertEqual(st.dot_mut_calls, 1)
        self.assertEqual(st.dot_writes, 3)
        # Note: `initial priv = .outer + .acc;` evaluates in the enclosing loop's scope
        # (before inner `loop acc` index binds), whereas `while acc < 2;` uses inner index `acc`.
        self.assertEqual(st.dot_reads, 10)

    def test_02_loop_tail_guards_nested_fn_shadow_and_primed_tuple_unwrap(self) -> None:
        """Exercises `agy60u` codemod fixes: Form-2 loop tail guards, nested fn self-shadow,
        and top-level primed tuple unwrapping inside loops with trailing non-bound `if`/`for`."""
        src = (
            "f(c: bool, n: int) -> int {\n"
            "    branch_res = if c {\n"
            "        loop i {\n"
            "            initial .acc = 0;\n"
            "            while i < n;\n"
            "            if i > 0 {\n"
            "                acc' = acc + i;\n"
            "            };\n"
            "        }\n"
            "    } else {\n"
            "        { acc: 0 }\n"
            "    };\n"
            "    div_st = loop i {\n"
            "        initial .den = 1;\n"
            "        while i < n;\n"
            "        if i > 0 {\n"
            "            den' = den + 1;\n"
            "        };\n"
            "    };\n"
            "    q = 100 div div_st.den;\n"
            "    rec_st = loop i {\n"
            "        initial .acc = 0;\n"
            "        initial .b = 1;\n"
            "        while i < n;\n"
            "        acc(k: int) -> int {\n"
            "            if k <= 0 { 0 } else { acc(k - 1) + 1 }\n"
            "        }\n"
            "        v = acc(i);\n"
            "        (acc', b') = (v + b, b + 1);\n"
            "        if i > 0 {\n"
            "            (acc', b') = (v, b + 2);\n"
            "        };\n"
            "    };\n"
            "    branch_res.acc + q + rec_st.acc\n"
            "}\n"
        )
        exp = (
            "f(c: bool, n: int) -> int {\n"
            "    branch_res = if c {\n"
            "        loop i {\n"
            "            initial .acc = 0;\n"
            "            while i < n;\n"
            "            if i > 0 {\n"
            "                .acc' = .acc + i;\n"
            "            }\n"
            "            _ = ();\n"
            "        }\n"
            "    } else {\n"
            "        { acc: 0 }\n"
            "    };\n"
            "    div_st = loop i {\n"
            "        initial .den = 1;\n"
            "        while i < n;\n"
            "        if i > 0 {\n"
            "            .den' = .den + 1;\n"
            "        }\n"
            "        _ = ();\n"
            "    };\n"
            "    q = 100 div div_st.den;\n"
            "    rec_st = loop i {\n"
            "        initial .acc = 0;\n"
            "        initial .b = 1;\n"
            "        while i < n;\n"
            "        acc(k: int) -> int {\n"
            "            if k <= 0 { 0 } else { acc(k - 1) + 1 }\n"
            "        }\n"
            "        v = acc(i);\n"
            "        .acc', .b' = (v + .b, .b + 1);\n"
            "        if i > 0 {\n"
            "            .acc', .b' = (v, .b + 2);\n"
            "        }\n"
            "    };\n"
            "    branch_res.acc + q + rec_st.acc\n"
            "}\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.loop_tail_guards, 2)
        self.assertEqual(st.nested_tuple_unwrapped, 2)
        self.assertEqual(st.semi_stripped, 3)

    def test_03_dot_field_negative_controls_labels_punning_and_token_fusion(self) -> None:
        src = (
            "struct Rec { acc: int, ok: bool }\n"
            "f(r: Rec, n: int) -> int = loop i {\n"
            "    initial .acc = 1;\n"
            "    initial .ok = true;\n"
            "    initial .xs: [int] = [];\n"
            "    while i < n && ok;\n"
            "    m1 = r.acc;\n"
            "    m2 = r?.acc;\n"
            "    m3 = r::acc;\n"
            "    lit = Rec(acc: 7, ok: false);\n"
            "    pun = Rec(acc:, ok:);\n"
            "    rec = { acc:, ok: ok };\n"
            "    upd = lit with { acc, ok: };\n"
            "    drp = rec without { acc };\n"
            "    for k in 0..acc {\n"
            "        acc' = 2*acc + k;\n"
            "    };\n"
            "    t = 3*acc' + 4*xs*.len();\n"
            "    _ = (m1, m2, m3, pun, upd, drp, t);\n"
            "    ok' = !ok;\n"
            "}.acc;\n"
        )
        exp = (
            "struct Rec { acc: int, ok: bool }\n"
            "f(r: Rec, n: int) -> int = loop i {\n"
            "    initial .acc = 1;\n"
            "    initial .ok = true;\n"
            "    initial .xs: [int] = [];\n"
            "    while i < n && .ok;\n"
            "    m1 = r.acc;\n"
            "    m2 = r?.acc;\n"
            "    m3 = r::acc;\n"
            "    lit = Rec(acc: 7, ok: false);\n"
            "    pun = Rec(acc: .acc, ok: .ok);\n"
            "    rec = { acc: .acc, ok: .ok };\n"
            "    upd = lit with { acc = .acc, ok = .ok };\n"
            "    drp = rec without { acc };\n"
            "    for k in 0.. .acc {\n"
            "        .acc' = 2* .acc + k;\n"
            "    }\n"
            "    t = 3* .acc' + 4* .xs*.len();\n"
            "    _ = (m1, m2, m3, pun, upd, drp, t);\n"
            "    .ok' = !.ok;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_unpunned, 5)
        self.assertEqual(st.dot_mut_calls, 1)
        self.assertEqual(st.semi_stripped, 1)

    # --- Group 2: Mandatory vs forbidden `;` on `if` / `for` & continuation guards ---

    def test_04_nonbound_if_for_strip_vs_bound_expr_mandatory_semi(self) -> None:
        src = (
            "eq_if(c: bool) -> int = if c { 1 } else { 2 };\n"
            "eq_for(xs: [int]) -> [int] = for x in xs { x + 1 };\n"
            "work(c: bool, d: bool, xs: [int]) -> int {\n"
            "    if c { step1(); };\n"
            "    @likely if c { step1(); } else if d { step2(); } else { step3(); };\n"
            "    @unroll(4) for x in xs where x > 0 { sink(x); };\n"
            "    bound_if = if c { 10 } else { 20 };\n"
            "    (p, q) = if d { (1, 2) } else { (3, 4) };\n"
            "    bound_for = for x in xs { x * 2 };\n"
            "    tern = if c then 5 else 6;\n"
            "    if c then step1() else step2();\n"
            "    if c { 1 } else { 2 } + 3;\n"
            "    rec = { a: bound_if, b: p + q };\n"
            "    m = match tern { 5 -> 1, _ -> 2 };\n"
            "    _ = (bound_for, rec);\n"
            "    return if c { m } else { 0 };\n"
            "}\n"
        )
        exp = (
            "eq_if(c: bool) -> int = if c { 1 } else { 2 };\n"
            "eq_for(xs: [int]) -> [int] = for x in xs { x + 1 };\n"
            "work(c: bool, d: bool, xs: [int]) -> int {\n"
            "    if c { step1(); }\n"
            "    @likely if c { step1(); } else if d { step2(); } else { step3(); }\n"
            "    @unroll(4) for x in xs where x > 0 { sink(x); }\n"
            "    bound_if = if c { 10 } else { 20 };\n"
            "    (p, q) = if d { (1, 2) } else { (3, 4) };\n"
            "    bound_for = for x in xs { x * 2 };\n"
            "    tern = if c then 5 else 6;\n"
            "    if c then step1() else step2();\n"
            "    if c { 1 } else { 2 } + 3;\n"
            "    rec = { a: bound_if, b: p + q };\n"
            "    m = match tern { 5 -> 1, _ -> 2 };\n"
            "    _ = (bound_for, rec);\n"
            "    return if c { m } else { 0 };\n"
            "}\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 3)
        self.assertEqual(st.empty_semi_stripped, 0)
        self.assertEqual(st.continuation_guards, 0)

    def test_05_continuation_guards_and_crlf_preservation(self) -> None:
        src_lf = (
            "f(c: bool, xs: [int]) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    initial .buf: [int] = [];\n"
            "    while i < 2;\n"
            "    if c {\n"
            "        g();\n"
            "    };\n"
            "    (a, b) = (1, 2);\n"
            "    @likely if c {\n"
            "        buf*.push(a);\n"
            "    };\n"
            "    buf*.push(b);\n"
            "    for x in xs {\n"
            "        buf*.push(x);\n"
            "    };\n"
            "    -acc;\n"
            "    acc' = acc + 1;\n"
            "}.acc;\n"
        )
        exp_lf = (
            "f(c: bool, xs: [int]) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    initial .buf: [int] = [];\n"
            "    while i < 2;\n"
            "    if c {\n"
            "        g();\n"
            "    }\n"
            "    (a, b) = (1, 2);\n"
            "    @likely if c {\n"
            "        .buf*.push(a);\n"
            "    }\n"
            "    _ = ();\n"
            "    .buf*.push(b);\n"
            "    for x in xs {\n"
            "        .buf*.push(x);\n"
            "    }\n"
            "    _ = ();\n"
            "    -.acc;\n"
            "    .acc' = .acc + 1;\n"
            "}.acc;\n"
        )
        st_lf = self.assertTransform(src_lf, exp_lf)
        self.assertEqual(st_lf.semi_stripped, 3)
        self.assertEqual(st_lf.continuation_guards, 2)
        self.assertEqual(st_lf.continuation_warnings, 0)

        src_crlf = "g(c: bool) -> int {\r\n    if c {\r\n        h();\r\n    };\r\n    (1 + 2)\r\n}\r\n"
        exp_crlf = (
            "g(c: bool) -> int {\r\n"
            "    if c {\r\n"
            "        h();\r\n"
            "    }\r\n"
            "    _ = ();\r\n"
            "    (1 + 2)\r\n"
            "}\r\n"
        )
        st_crlf = self.assertTransform(src_crlf, exp_crlf)
        self.assertEqual(st_crlf.continuation_guards, 1)
        got_crlf, _ = cm.transform_source(src_crlf)
        self.assertNotIn("\n", got_crlf.replace("\r\n", ""))

    # --- Group 3: Stray `;` (`E_SYN_EMPTY_STMT`) ---

    def test_06_stray_semicolons_e_syn_empty_stmt_and_compiler_acceptance(self) -> None:
        src = (
            ";\n"
            "struct Boxed { v: int };\n"
            "sq(x: int) -> int = x * x test { 3 -> 9 };;\n"
            "run_clean(c: bool, xs: [int]) -> int {\n"
            "    ;\n"
            "    a: [int; 3] = [1, 2, 3];;\n"
            "    if c {\n"
            "        _ = a[0];;\n"
            "    };;\n"
            "    for v in xs {\n"
            "        _ = v;;\n"
            "    };;\n"
            "    sq(a[0])\n"
            "};\n"
        )
        exp = (
            "\n"
            "struct Boxed { v: int }\n"
            "sq(x: int) -> int = x * x test { 3 -> 9 };\n"
            "run_clean(c: bool, xs: [int]) -> int {\n"
            "    \n"
            "    a: [int; 3] = [1, 2, 3];\n"
            "    if c {\n"
            "        _ = a[0];\n"
            "    }\n"
            "    for v in xs {\n"
            "        _ = v;\n"
            "    }\n"
            "    sq(a[0])\n"
            "}\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 2)
        self.assertEqual(st.empty_semi_stripped, 10)

        # Live compiler verification on a semi/stray-semi-only valid module:
        # BOTH /tmp/stage2_latest check AND /tmp/s1_v25 check must accept the migrated output!
        self.assertTrue(STAGE2_BIN.exists(), f"missing stage2 compiler: {STAGE2_BIN}")
        self.assertTrue(S1_V25_BIN.exists(), f"missing s1_v25 compiler: {S1_V25_BIN}")
        live_src = (
            ";\n"
            "struct Boxed { v: int };\n"
            "run_clean(c: bool, xs: [int]) -> int {\n"
            "    ;\n"
            "    b = Boxed(v: 7);;\n"
            "    if c {\n"
            "        _ = b.v;;\n"
            "    };;\n"
            "    for v in xs {\n"
            "        _ = v;;\n"
            "    };;\n"
            "    b.v\n"
            "};\n"
        )
        with tempfile.TemporaryDirectory(prefix="test60u_stray_semi_") as td:
            fp = Path(td) / "stray_semi.zed"
            fp.write_text(live_src, encoding="utf-8")
            p_wr = _run_cmd([sys.executable, str(CODEMOD_SCRIPT), "--write", "--stats", str(fp)])
            self.assertEqual(p_wr.returncode, 0, p_wr.stdout + p_wr.stderr)
            self.assertIn("semi_stripped=2 empty_semi_stripped=9", p_wr.stdout)

            p_s2 = _run_cmd([str(STAGE2_BIN), "check", str(fp)])
            self.assertEqual(p_s2.returncode, 0, f"stage2_latest check failed:\n{p_s2.stdout}\n{p_s2.stderr}")
            p_s1 = _run_cmd([str(S1_V25_BIN), "check", str(fp)])
            self.assertEqual(p_s1.returncode, 0, f"s1_v25 check failed:\n{p_s1.stdout}\n{p_s1.stderr}")

    # --- Group 4: Comments & strings ---

    def test_07_comments_and_strings_preserved_and_interp_compiles(self) -> None:
        src = (
            "/// Doc comment: if c { g(); }; acc' = acc + 1;\n"
            "/* outer /* nested */ if c { g(); }; acc' = acc + 1; */\n"
            "fmt_loop(c: bool, n: int) -> Utf8String = loop i {\n"
            "    initial .acc = 0; // keep comment\n"
            '    initial .out = ""; /* keep block comment */\n'
            "    while i < n;\n"
            '    s_lit = "if c { g(); }; acc\' = acc + 1;";\n'
            '    s_tri = """acc = acc + 1; if c { g(); };""";\n'
            '    s_esc = "escaped \\${acc} and live \\\\${acc}";\n'
            '    s_live = "v=${acc} next=${acc + 1}";\n'
            "    if c { // then comment\n"
            "        acc' = acc + 1;\n"
            "    } /* before semi */; // after semi\n"
            "    out' = s_lit ++ s_tri ++ s_esc ++ s_live;\n"
            "}.out;\n"
        )
        exp = (
            "/// Doc comment: if c { g(); }; acc' = acc + 1;\n"
            "/* outer /* nested */ if c { g(); }; acc' = acc + 1; */\n"
            "fmt_loop(c: bool, n: int) -> Utf8String = loop i {\n"
            "    initial .acc = 0; // keep comment\n"
            '    initial .out = ""; /* keep block comment */\n'
            "    while i < n;\n"
            '    s_lit = "if c { g(); }; acc\' = acc + 1;";\n'
            '    s_tri = """acc = acc + 1; if c { g(); };""";\n'
            '    s_esc = "escaped \\${acc} and live \\\\${.acc}";\n'
            '    s_live = "v=${.acc} next=${.acc + 1}";\n'
            "    if c { // then comment\n"
            "        .acc' = .acc + 1;\n"
            "    } /* before semi */ // after semi\n"
            "    .out' = s_lit ++ s_tri ++ s_esc ++ s_live;\n"
            "}.out;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 1)
        self.assertEqual(st.dot_reads, 4)
        self.assertEqual(st.dot_writes, 2)

        # Verify a migrated loop with doc/nested comments and decoy string literals compiles cleanly with s1_v25.
        self.assertTrue(S1_V25_BIN.exists(), f"missing s1_v25 compiler: {S1_V25_BIN}")
        live_comments_src = (
            "/// Doc comment: if c { g(); }; acc' = acc + 1;\n"
            "/* outer /* nested */ if c { g(); }; acc' = acc + 1; */\n"
            "keep_comments_strings(c: bool, n: int) -> Utf8String = loop i {\n"
            "    initial .acc = 0; // keep comment\n"
            '    initial .out = ""; /* keep block comment */\n'
            "    while i < n;\n"
            '    s_lit = "if c { g(); }; acc\' = acc + 1;";\n'
            '    s_tri = """acc = acc + 1; if c { g(); };""";\n'
            "    if c { // then comment\n"
            "        acc' = acc + 1;\n"
            "    } /* before semi */; // after semi\n"
            "    out' = if acc > 0 then s_lit else s_tri;\n"
            "}.out;\n"
        )
        with tempfile.TemporaryDirectory(prefix="test60u_interp_") as td:
            fp = Path(td) / "interp_comments.zed"
            fp.write_text(live_comments_src, encoding="utf-8")
            p_wr = _run_cmd([sys.executable, str(CODEMOD_SCRIPT), "--write", "--stats", str(fp)])
            self.assertEqual(p_wr.returncode, 0, p_wr.stdout + p_wr.stderr)
            migrated_live = fp.read_text(encoding="utf-8")
            self.assertIn("/// Doc comment: if c { g(); }; acc' = acc + 1;", migrated_live)
            self.assertIn("/* outer /* nested */ if c { g(); }; acc' = acc + 1; */", migrated_live)
            self.assertIn('s_lit = "if c { g(); }; acc\' = acc + 1;";', migrated_live)
            self.assertIn(".acc' = .acc + 1;", migrated_live)
            p_s1 = _run_cmd([str(S1_V25_BIN), "check", str(fp)])
            self.assertEqual(p_s1.returncode, 0, f"s1_v25 check failed:\n{p_s1.stdout}\n{p_s1.stderr}")

    # --- Group 5: `<= 110C` wrapping preservation ---

    def test_08_le_110c_tracking_and_fmt_over_110_wrapping_preservation(self) -> None:
        # Line below is 108 chars before codemod (<= 110C) and 112 chars after adding 4 leading dots.
        long_line = (
            "    acc' = acc + acc + acc + alpha_delta_value + beta_delta_value + gamma_delta_value + delta_delta_val + i;"
        )
        self.assertEqual(len(long_line), 108, f"test setup line length was {len(long_line)}")
        self.assertGreater(len(long_line) + 4, 110)

        src = (
            "wide_loop(\n"
            "    alpha_delta_value: int,\n"
            "    beta_delta_value: int,\n"
            "    gamma_delta_value: int,\n"
            "    delta_delta_val: int,\n"
            "    n: int,\n"
            ") -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < n;\n"
            f"{long_line}\n"
            "}.acc;\n"
        )
        migrated, st = cm.transform_source(src)
        self.assertEqual(st.lines_over_110_new, 1)
        self.assertTrue(any(len(ln) > 110 for ln in migrated.splitlines()))

        # Without `--fmt-over-110`, CLI `--check` reports lines_over_110_new=1 and leaves file untouched.
        # With `--write --fmt-over-110 /tmp/s1_v25`, all lines are wrapped to <= 110C, pass s1_v25 check,
        # and are strictly idempotent on re-check!
        self.assertTrue(S1_V25_BIN.exists(), f"missing s1_v25 compiler: {S1_V25_BIN}")
        with tempfile.TemporaryDirectory(prefix="test60u_110c_") as td:
            fp = Path(td) / "wide_loop.zed"
            fp.write_text(src, encoding="utf-8")

            p_chk = _run_cmd([sys.executable, str(CODEMOD_SCRIPT), "--check", "--stats", str(fp)])
            self.assertEqual(p_chk.returncode, 1)
            self.assertIn("lines_over_110_new=1", p_chk.stdout)
            self.assertEqual(fp.read_text(encoding="utf-8"), src)

            p_wr = _run_cmd(
                [
                    sys.executable,
                    str(CODEMOD_SCRIPT),
                    "--write",
                    "--stats",
                    "--fmt-over-110",
                    str(S1_V25_BIN),
                    str(fp),
                ]
            )
            self.assertEqual(p_wr.returncode, 0, p_wr.stdout + p_wr.stderr)
            self.assertIn("lines_over_110_new=0", p_wr.stdout)

            wrapped = fp.read_text(encoding="utf-8")
            max_len = max(len(ln) for ln in wrapped.splitlines())
            self.assertLessEqual(max_len, 110, f"line still exceeded 110C ({max_len}C):\n{wrapped}")
            self.assertIn(".acc'", wrapped)
            self.assertIn(".acc", wrapped)

            p_idem = _run_cmd([sys.executable, str(CODEMOD_SCRIPT), "--check", "--stats", str(fp)])
            self.assertEqual(p_idem.returncode, 0, p_idem.stdout + p_idem.stderr)
            self.assertIn("changed=0", p_idem.stdout)

            p_s1 = _run_cmd([str(S1_V25_BIN), "check", str(fp)])
            self.assertEqual(p_s1.returncode, 0, f"s1_v25 check failed:\n{p_s1.stdout}\n{p_s1.stderr}")

    # --- Group 6: Representative `stage1_driver` + `prelude` dry-run & `--write` roundtrip ---

    def test_09_dryrun_representative_stage1_driver_and_prelude_no_mutation(self) -> None:
        paths = [REPO_ROOT / rel for rel in REPRESENTATIVE_FILES]
        for p in paths:
            self.assertTrue(p.is_file(), f"missing representative corpus file: {p}")

        before_hashes = {p: _sha256_file(p) for p in paths}
        p_dry = _run_cmd(
            [sys.executable, str(CODEMOD_SCRIPT), "--dry-run", "--stats", *[str(p) for p in paths]],
            cwd=REPO_ROOT,
        )
        self.assertEqual(p_dry.returncode, 1, p_dry.stdout + p_dry.stderr)
        stats_lines = [ln for ln in p_dry.stdout.splitlines() if ln.startswith("CODEMOD_V091_CHECK:")]
        self.assertEqual(len(stats_lines), 1, p_dry.stdout)
        kv: dict[str, str] = {}
        for tok in stats_lines[0].split()[1:]:
            if "=" in tok:
                k, v = tok.split("=", 1)
                kv[k] = v
        self.assertEqual(int(kv["files"]), len(paths))
        self.assertEqual(int(kv["changed"]), len(paths))
        self.assertEqual(int(kv["continuation_warnings"]), 0)
        for key in (
            "semi_stripped",
            "dot_reads",
            "dot_writes",
            "dot_mut_calls",
            "continuation_guards",
            "nested_tuple_unwrapped",
            "loop_tail_guards",
            "lines_over_110_new",
        ):
            self.assertGreater(int(kv[key]), 0, f"expected non-zero coverage for {key}: {stats_lines[0]}")

        for p, expected_hash in before_hashes.items():
            self.assertEqual(_sha256_file(p), expected_hash, f"--dry-run mutated repo file: {p}")

    def test_10_temp_copy_write_roundtrip_stage1_driver_and_prelude_stage2_and_s1_v25(self) -> None:
        self.assertTrue(STAGE2_BIN.exists(), f"missing stage2 compiler: {STAGE2_BIN}")
        self.assertTrue(S1_V25_BIN.exists(), f"missing s1_v25 compiler: {S1_V25_BIN}")

        stage2_supports_dot = _compiler_supports_v091_dot_refs(STAGE2_BIN)
        self.assertTrue(
            _compiler_supports_v091_dot_refs(S1_V25_BIN),
            f"{S1_V25_BIN} must support v0.9.1 .acc/.acc' syntax",
        )

        with tempfile.TemporaryDirectory(prefix="test60u_roundtrip_") as td:
            wt = Path(td) / "ws"
            copied_files = _mirror_repo_for_temp_write(wt, REPRESENTATIVE_FILES)

            # 1. Apply `--write --fmt-over-110 /tmp/s1_v25` to all 13 temp copies (repo stays untouched).
            p_wr = _run_cmd(
                [
                    sys.executable,
                    str(CODEMOD_SCRIPT),
                    "--write",
                    "--stats",
                    "--fmt-over-110",
                    str(S1_V25_BIN),
                    *[str(p) for p in copied_files],
                ],
                cwd=wt,
                timeout=60,
            )
            self.assertEqual(p_wr.returncode, 0, p_wr.stdout + p_wr.stderr)
            self.assertIn(
                f"CODEMOD_V091_WRITE: files={len(copied_files)} changed={len(copied_files)}",
                p_wr.stdout,
            )
            self.assertIn("continuation_warnings=0", p_wr.stdout)
            self.assertIn("lines_over_110_new=0", p_wr.stdout)

            # 2. Verify <= 110C preservation and strict 2-pass idempotence across all 13 temp copies.
            for rel, dst in zip(REPRESENTATIVE_FILES, copied_files):
                orig_over = sum(1 for ln in (REPO_ROOT / rel).read_text(encoding="utf-8").splitlines() if len(ln) > 110)
                new_over = sum(1 for ln in dst.read_text(encoding="utf-8").splitlines() if len(ln) > 110)
                self.assertLessEqual(
                    new_over,
                    orig_over,
                    f"{rel}: --write --fmt-over-110 increased >110C lines ({orig_over} -> {new_over})",
                )

            p_idem = _run_cmd(
                [sys.executable, str(CODEMOD_SCRIPT), "--check", "--stats", *[str(p) for p in copied_files]],
                cwd=wt,
            )
            self.assertEqual(p_idem.returncode, 0, f"roundtrip not idempotent:\n{p_idem.stdout}\n{p_idem.stderr}")
            self.assertIn("changed=0", p_idem.stdout)

            # 3. Check all 13 rewritten temp copies with `/tmp/s1_v25 check` AND check all 13 with
            # `/tmp/stage2_latest check` (in parallel for speed).
            def _check_one(rel: str, dst: Path) -> tuple[str, int, str, int, str, int, str]:
                r_s1 = _run_cmd([str(S1_V25_BIN), "check", str(dst)], cwd=wt, timeout=20)
                r_s2_orig = _run_cmd([str(STAGE2_BIN), "check", str(REPO_ROOT / rel)], cwd=REPO_ROOT, timeout=20)
                r_s2_new = _run_cmd([str(STAGE2_BIN), "check", str(dst)], cwd=wt, timeout=20)
                return (
                    rel,
                    r_s1.returncode,
                    (r_s1.stdout + r_s1.stderr).strip(),
                    r_s2_orig.returncode,
                    (r_s2_orig.stdout + r_s2_orig.stderr).strip(),
                    r_s2_new.returncode,
                    (r_s2_new.stdout + r_s2_new.stderr).strip(),
                )

            with ThreadPoolExecutor(max_workers=4) as pool:
                results = list(pool.map(lambda pair: _check_one(pair[0], pair[1]), zip(REPRESENTATIVE_FILES, copied_files)))

            for rel, rc_s1, out_s1, rc_s2_orig, out_s2_orig, rc_s2_new, out_s2_new in results:
                self.assertEqual(rc_s1, 0, f"/tmp/s1_v25 check failed on migrated {rel}:\n{out_s1}")
                self.assertEqual(rc_s2_orig, 0, f"/tmp/stage2_latest check failed on baseline {rel}:\n{out_s2_orig}")
                if stage2_supports_dot:
                    self.assertEqual(rc_s2_new, 0, f"/tmp/stage2_latest check failed on migrated {rel}:\n{out_s2_new}")
                else:
                    # Pre-v0.9.1 stage2_latest (stage2_v20) does not parse `.acc`/`.acc'` yet;
                    # verify it rejects ONLY with the expected legacy leading-dot parser error,
                    # never a semicolon/guard/formatting corruption.
                    self.assertNotEqual(rc_s2_new, 0, f"expected legacy stage2_latest rejection on {rel}")
                    self.assertTrue(
                        any(marker in out_s2_new for marker in LEGACY_STAGE2_DOT_MARKERS),
                        f"unexpected stage2_latest error on migrated {rel}:\n{out_s2_new}",
                    )


if __name__ == "__main__":
    unittest.main(verbosity=2)
