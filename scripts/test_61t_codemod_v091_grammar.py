#!/usr/bin/env python3
"""Unit test suite (`agy61t`) for `scripts/codemod_v091_grammar.py`.

Verifies:
  1. Strict 2-pass idempotency across legacy, partially migrated, and already-valid v0.9.1 inputs.
  2. Zero corruption of string literals (single-line, escaped quotes/backslashes, triple-quoted,
     escaped `\\${acc}` vs live `${acc}`, nested `${...}` interpolations, and backticks).
  3. Zero corruption of comments (line `//`, doc `///`/`//!`, nested `/* ... /* ... */ ... */`,
     and comment delimiters inside strings or other comments).
  4. Preservation of valid `.acc` / `.acc'` / `.acc*.method(...)` syntax, non-dotted private
     `initial acc` loops, member accesses (`obj.acc`, `obj?.acc`, `obj*.acc()`, `obj::acc`),
     atoms (`#acc`), annotations (`@acc`), infix ops (`~acc~`), struct/record labels, `with`
     updates, and `without` drops.
  5. Exact semicolon migration: strips trailing `;` after non-bound braced `if`/`for` statements
     and stray empty `;` (`E_SYN_EMPTY_STMT`), inserts `_ = ();` continuation guards when needed,
     and NEVER strips `;` from bound `x = if ...;`, `ys = for ...;`, `if c then a else b;`,
     `loop { ... };`, `match ... { ... };`, record literals `{ a: 1 };`, or `[T; N]` types.
  6. Regression tests for `agy61t` audit fixes:
     - contextual `then` keyword in `if ... then ... else ...` when `initial .then` is declared;
     - indexed loop state definitions `initial .dp[0] = 1; dp[i + 1] = dp[i] + acc;`;
     - contextual reduce policies `>< (+) tree` / `>< (+) compensated` when `initial .tree` or
       `initial .compensated` is declared.
  7. End-to-end CLI `--dry-run` / `--check` / `--write` / `--stats` / `--diff` verification
     (ensuring `--dry-run` never mutates files on disk and `--write` reaches a 0-edit fixpoint).
"""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import codemod_v091_grammar as cm  # noqa: E402


class Test61tCodemodV091Grammar(unittest.TestCase):
    """Focused pre-v0.9.1 codemod safety, idempotency, and edge-case test suite."""

    def assertCodemod(self, src: str, expected: str) -> cm.FileStats:
        got1, st1 = cm.transform_source(src)
        self.assertEqual(
            got1,
            expected,
            f"Pass-1 output mismatch:\n--- GOT ---\n{got1!r}\n--- EXPECTED ---\n{expected!r}",
        )
        got2, st2 = cm.transform_source(got1)
        self.assertEqual(
            got2,
            got1,
            f"Codemod is not idempotent:\n--- PASS 1 ---\n{got1!r}\n--- PASS 2 ---\n{got2!r}",
        )
        self.assertEqual(st2.edits_total, 0, f"Pass 2 emitted unexpected edits: {st2}")
        self.assertEqual(st2.files_changed, 0, f"Pass 2 reported files_changed={st2.files_changed}")
        return st1

    def assertUnchanged(self, src: str) -> None:
        st = self.assertCodemod(src, src)
        self.assertEqual(st.edits_total, 0, f"Expected 0 edits on valid v0.9.1 source, got {st}")
        self.assertEqual(st.files_changed, 0)

    def test_01_valid_v091_source_untouched_and_idempotent(self) -> None:
        src = (
            "//! Valid v0.9.1 module: explicit `.acc`/`.acc'`/`.xs*.push`, no `;` after non-bound if/for.\n"
            "summarize(xs: [int], flag: bool) -> int {\n"
            "    res = loop i {\n"
            "        initial .acc = 0;\n"
            "        initial .out: [int] = [];\n"
            "        while i < xs.len && .acc < 1000;\n"
            "        if flag && xs[i] > 0 {\n"
            "            .out*.push(xs[i]);\n"
            "            .acc' = .acc + xs[i];\n"
            "        } else {\n"
            "            .acc' = .acc + 1;\n"
            "        }\n"
            "        for k in 0..<2 {\n"
            "            _ = k + .acc;\n"
            "        }\n"
            "    };\n"
            "    bound_if = if flag { res.acc } else { 0 };\n"
            "    bound_for = for k in 0..<3 { k + res.out.len };\n"
            "    ternary = if flag then bound_if else bound_for.len;\n"
            "    rec = { acc: ternary, len: bound_for.len };\n"
            "    rec.acc + rec.len\n"
            "}\n"
        )
        self.assertUnchanged(src)

    def test_02_strings_comments_and_nested_block_comments_never_corrupted(self) -> None:
        src = (
            "//! Doc comment mentioning acc, acc', acc*.push(1), if c { x; }; and ;;\n"
            "f(c: bool, n: int) -> Utf8String = loop i {\n"
            "    initial .acc = 0; // line comment: acc = acc + 1; if c { acc' = 0; };\n"
            "    initial .msg = \"\"; /* outer /* nested acc acc' if c { acc; }; */ acc */\n"
            "    // /* fake block opener with acc and if c {};\n"
            "    while i < n;\n"
            "    s_plain = \"acc acc' acc*.push(1) if c { acc; }; ;;\";\n"
            "    s_esc_quote = \"escaped \\\"acc\\\" and \\\\\\\"acc'\\\"\";\n"
            "    s_esc_bslash = \"trailing-backslash\\\\\" ++ \"${acc}\";\n"
            "    s_esc_interp = \"\\${acc} vs \\\\${acc}\";\n"
            "    s_triple = \"\"\"line1 acc acc' if c { acc; };\n"
            "line2 ${acc + 1} and \\${acc} and \"acc\"\"\"\";\n"
            "    s_backtick = `echo acc acc' ${acc}`;\n"
            "    /* // */ msg' = s_plain ++ s_esc_quote ++ s_esc_bslash ++ s_esc_interp ++ s_triple ++ s_backtick;\n"
            "    acc' = acc + 1;\n"
            "}.msg;\n"
        )
        exp = (
            "//! Doc comment mentioning acc, acc', acc*.push(1), if c { x; }; and ;;\n"
            "f(c: bool, n: int) -> Utf8String = loop i {\n"
            "    initial .acc = 0; // line comment: acc = acc + 1; if c { acc' = 0; };\n"
            "    initial .msg = \"\"; /* outer /* nested acc acc' if c { acc; }; */ acc */\n"
            "    // /* fake block opener with acc and if c {};\n"
            "    while i < n;\n"
            "    s_plain = \"acc acc' acc*.push(1) if c { acc; }; ;;\";\n"
            "    s_esc_quote = \"escaped \\\"acc\\\" and \\\\\\\"acc'\\\"\";\n"
            "    s_esc_bslash = \"trailing-backslash\\\\\" ++ \"${.acc}\";\n"
            "    s_esc_interp = \"\\${acc} vs \\\\${.acc}\";\n"
            "    s_triple = \"\"\"line1 acc acc' if c { acc; };\n"
            "line2 ${.acc + 1} and \\${acc} and \"acc\"\"\"\";\n"
            "    s_backtick = `echo acc acc' ${acc}`;\n"
            "    /* // */ .msg' = s_plain ++ s_esc_quote ++ s_esc_bslash ++ s_esc_interp ++ s_triple ++ s_backtick;\n"
            "    .acc' = .acc + 1;\n"
            "}.msg;\n"
        )
        st = self.assertCodemod(src, exp)
        self.assertEqual(st.dot_reads, 4)
        self.assertEqual(st.dot_writes, 2)
        self.assertEqual(st.semi_stripped, 0)

    def test_03_member_access_atoms_annots_infix_labels_and_with_preserved(self) -> None:
        src = (
            "f(n: int, obj: Obj, r: Rec) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < n;\n"
            "    @acc\n"
            "    a = #acc;\n"
            "    b = obj.acc + obj?.acc + obj::acc + obj*.acc();\n"
            "    c = 1 ~acc~ 2;\n"
            "    d = r with { acc = acc + 1 };\n"
            "    e = r with { acc };\n"
            "    g = r without acc;\n"
            "    h = Foo(acc: acc, other: 1);\n"
            "    p = Foo(acc:);\n"
            "    q = { acc: };\n"
            "    acc' = b + c + d.acc + e.acc + g.x + h.x + p.x + q.acc;\n"
            "}.acc;\n"
        )
        exp = (
            "f(n: int, obj: Obj, r: Rec) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < n;\n"
            "    @acc\n"
            "    a = #acc;\n"
            "    b = obj.acc + obj?.acc + obj::acc + obj*.acc();\n"
            "    c = 1 ~acc~ 2;\n"
            "    d = r with { acc = .acc + 1 };\n"
            "    e = r with { acc = .acc };\n"
            "    g = r without acc;\n"
            "    h = Foo(acc: .acc, other: 1);\n"
            "    p = Foo(acc: .acc);\n"
            "    q = { acc: .acc };\n"
            "    .acc' = b + c + d.acc + e.acc + g.x + h.x + p.x + q.acc;\n"
            "}.acc;\n"
        )
        st = self.assertCodemod(src, exp)
        self.assertEqual(st.dot_reads, 2)
        self.assertEqual(st.dot_writes, 1)
        self.assertEqual(st.dot_unpunned, 3)

    def test_04_private_nondot_initial_and_shadowing_never_dotted(self) -> None:
        src = (
            "f(n: int, xs: [int]) -> int {\n"
            "    priv = loop i {\n"
            "        initial acc = 0;\n"
            "        while i < n;\n"
            "        acc' = acc + i;\n"
            "        acc'\n"
            "    };\n"
            "    exposed = loop i {\n"
            "        initial .acc = priv;\n"
            "        while i < n;\n"
            "        fn_lam = (acc: int) -> acc + 1;\n"
            "        for acc in xs {\n"
            "            _ = acc + fn_lam(acc);\n"
            "        };\n"
            "        acc = acc + 10;\n"
            "        acc' = acc;\n"
            "    }.acc;\n"
            "    exposed\n"
            "}\n"
        )
        exp = (
            "f(n: int, xs: [int]) -> int {\n"
            "    priv = loop i {\n"
            "        initial acc = 0;\n"
            "        while i < n;\n"
            "        acc' = acc + i;\n"
            "        acc'\n"
            "    };\n"
            "    exposed = loop i {\n"
            "        initial .acc = priv;\n"
            "        while i < n;\n"
            "        fn_lam = (acc: int) -> acc + 1;\n"
            "        for acc in xs {\n"
            "            _ = acc + fn_lam(acc);\n"
            "        }\n"
            "        acc = .acc + 10;\n"
            "        .acc' = acc;\n"
            "    }.acc;\n"
            "    exposed\n"
            "}\n"
        )
        st = self.assertCodemod(src, exp)
        self.assertEqual(st.semi_stripped, 1)
        self.assertEqual(st.dot_reads, 1)
        self.assertEqual(st.dot_writes, 1)

    def test_05_nonbound_if_for_semi_strip_vs_bound_and_continuation_guards(self) -> None:
        src = (
            "f(c: bool, xs: [int]) -> int {\n"
            "    if c { g(1); } else { g(2); };\n"
            "    for x in xs { g(x); };\n"
            "    (1 + 2)\n"
            "}\n"
            "g_bound(c: bool, xs: [int]) -> int {\n"
            "    a = if c { 1 } else { 2 };\n"
            "    b = for x in xs { x + 1 };\n"
            "    d = if c then a else b.len;\n"
            "    e = match c { true -> 1, false -> 0 };\n"
            "    arr: [int; 3] = [1, 2, 3];\n"
            "    a + d + e + arr.len\n"
            "}\n"
        )
        exp = (
            "f(c: bool, xs: [int]) -> int {\n"
            "    if c { g(1); } else { g(2); }\n"
            "    for x in xs { g(x); }\n"
            "    _ = ();\n"
            "    (1 + 2)\n"
            "}\n"
            "g_bound(c: bool, xs: [int]) -> int {\n"
            "    a = if c { 1 } else { 2 };\n"
            "    b = for x in xs { x + 1 };\n"
            "    d = if c then a else b.len;\n"
            "    e = match c { true -> 1, false -> 0 };\n"
            "    arr: [int; 3] = [1, 2, 3];\n"
            "    a + d + e + arr.len\n"
            "}\n"
        )
        st = self.assertCodemod(src, exp)
        self.assertEqual(st.semi_stripped, 2)
        self.assertEqual(st.continuation_guards, 1)

    def test_06_regression_initial_then_never_dots_if_then_keyword(self) -> None:
        """Regression (agy61t): `initial .then` must never corrupt the `then` keyword of `if ... then`."""
        src = (
            "f(c: bool, c2: bool, n: int) -> int = loop i {\n"
            "    initial .then = 0;\n"
            "    while i < n;\n"
            "    a = if c then then + 1 else then - 1;\n"
            "    b = if then > 0 then then else if c2 then then + 2 else 0;\n"
            "    d = if (if c then true else false) then then else 1;\n"
            "    then' = a + b + d;\n"
            "}.then;\n"
        )
        exp = (
            "f(c: bool, c2: bool, n: int) -> int = loop i {\n"
            "    initial .then = 0;\n"
            "    while i < n;\n"
            "    a = if c then .then + 1 else .then - 1;\n"
            "    b = if .then > 0 then .then else if c2 then .then + 2 else 0;\n"
            "    d = if (if c then true else false) then .then else 1;\n"
            "    .then' = a + b + d;\n"
            "}.then;\n"
        )
        st = self.assertCodemod(src, exp)
        self.assertEqual(st.dot_reads, 6)
        self.assertEqual(st.dot_writes, 1)

    def test_07_regression_indexed_initial_dp_dots_lhs_and_preserves_reads(self) -> None:
        """Regression (agy61t): `initial .dp[0] = 1` + `dp[i + 1] = dp[i] + acc` must dot LHS and later reads."""
        src = (
            "f(n: int) -> int = loop i {\n"
            "    initial .dp[0] = 1;\n"
            "    initial .acc = 0;\n"
            "    while i < n;\n"
            "    dp[i + 1] = dp[i] + acc;\n"
            "    acc' = acc + dp[i];\n"
            "}.acc;\n"
        )
        exp = (
            "f(n: int) -> int = loop i {\n"
            "    initial .dp[0] = 1;\n"
            "    initial .acc = 0;\n"
            "    while i < n;\n"
            "    .dp[i + 1] = .dp[i] + .acc;\n"
            "    .acc' = .acc + .dp[i];\n"
            "}.acc;\n"
        )
        st = self.assertCodemod(src, exp)
        self.assertEqual(st.dot_writes, 2)
        self.assertEqual(st.dot_reads, 4)

    def test_08_regression_reduce_policy_tree_and_compensated_never_dotted(self) -> None:
        """Regression (agy61t): `xs >< (+) tree` / `compensated` must not dot contextual policy keywords."""
        src = (
            "f(xs: [f64], n: int) -> f64 = loop i {\n"
            "    initial .tree = 0.0;\n"
            "    initial .compensated = 0.0;\n"
            "    while i < n;\n"
            "    a = xs >< (+) tree else #empty -> @sentinel 0.0;\n"
            "    b = xs >< (+) compensated else #empty -> @sentinel 0.0;\n"
            "    tree' = tree + a;\n"
            "    compensated' = compensated + b;\n"
            "}.tree;\n"
        )
        exp = (
            "f(xs: [f64], n: int) -> f64 = loop i {\n"
            "    initial .tree = 0.0;\n"
            "    initial .compensated = 0.0;\n"
            "    while i < n;\n"
            "    a = xs >< (+) tree else #empty -> @sentinel 0.0;\n"
            "    b = xs >< (+) compensated else #empty -> @sentinel 0.0;\n"
            "    .tree' = .tree + a;\n"
            "    .compensated' = .compensated + b;\n"
            "}.tree;\n"
        )
        st = self.assertCodemod(src, exp)
        self.assertEqual(st.dot_reads, 2)
        self.assertEqual(st.dot_writes, 2)

    def test_09_adjacent_operator_fusion_and_primed_member_access(self) -> None:
        src = (
            "f(n: int) -> int = loop i {\n"
            "    initial .acc = 1;\n"
            "    initial .xs = [1, 2];\n"
            "    while i < n;\n"
            "    for k in 0..acc { acc' = 2*acc + k; };\n"
            "    xs' = xs.push(acc);\n"
            "    m = xs'.len + xs'[0];\n"
            "    _ = m;\n"
            "}.acc;\n"
        )
        exp = (
            "f(n: int) -> int = loop i {\n"
            "    initial .acc = 1;\n"
            "    initial .xs = [1, 2];\n"
            "    while i < n;\n"
            "    for k in 0.. .acc { .acc' = 2* .acc + k; }\n"
            "    .xs' = .xs.push(.acc);\n"
            "    m = .xs'.len + .xs'[0];\n"
            "    _ = m;\n"
            "}.acc;\n"
        )
        st = self.assertCodemod(src, exp)
        self.assertEqual(st.semi_stripped, 1)
        self.assertEqual(st.dot_reads, 4)
        self.assertEqual(st.dot_writes, 4)

    def test_10_cli_dry_run_check_diff_and_write_fixpoint(self) -> None:
        script = str(SCRIPT_DIR / "codemod_v091_grammar.py")
        legacy = (
            "sum_pos(xs: [int]) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < xs.len;\n"
            "    if xs[i] > 0 {\n"
            "        acc' = acc + xs[i];\n"
            "    };\n"
            "}.acc;\n"
        )
        migrated = (
            "sum_pos(xs: [int]) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < xs.len;\n"
            "    if xs[i] > 0 {\n"
            "        .acc' = .acc + xs[i];\n"
            "    }\n"
            "}.acc;\n"
        )
        clean = "id(x: int) -> int = x;\n"

        with tempfile.TemporaryDirectory() as td:
            f_legacy = Path(td) / "legacy.zed"
            f_clean = Path(td) / "clean.zed"
            f_legacy.write_text(legacy, encoding="utf-8")
            f_clean.write_text(clean, encoding="utf-8")

            # --dry-run must report rc=1, emit stats/diff, and leave disk untouched.
            r_dry = subprocess.run(
                [sys.executable, script, "--dry-run", "--stats", "--diff", td],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(r_dry.returncode, 1, r_dry.stdout + r_dry.stderr)
            self.assertIn("CODEMOD_V091_CHECK: files=2 changed=1", r_dry.stdout)
            self.assertIn("+.acc' = .acc + xs[i];", r_dry.stdout.replace("        ", ""))
            self.assertEqual(f_legacy.read_text(encoding="utf-8"), legacy)
            self.assertEqual(f_clean.read_text(encoding="utf-8"), clean)

            # --write migrates legacy.zed and leaves clean.zed untouched.
            r_write = subprocess.run(
                [sys.executable, script, "--write", "--stats", td],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(r_write.returncode, 0, r_write.stdout + r_write.stderr)
            self.assertIn("CODEMOD_V091_WRITE: files=2 changed=1", r_write.stdout)
            self.assertEqual(f_legacy.read_text(encoding="utf-8"), migrated)
            self.assertEqual(f_clean.read_text(encoding="utf-8"), clean)

            # Second --dry-run must return rc=0 with changed=0 (fixpoint).
            r_idem = subprocess.run(
                [sys.executable, script, "--dry-run", "--stats", td],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(r_idem.returncode, 0, r_idem.stdout + r_idem.stderr)
            self.assertIn("CODEMOD_V091_CHECK: files=2 changed=0", r_idem.stdout)

    def test_11_continuation_guards_for_unary_minus_bracket_dot_expr_and_annot_mut(self) -> None:
        """Regression (agy62c): stripping `;` before `-`, `[`, `+`, `not`, `.expr`, nested `.st.xs*.m`,
        indexed `.g[0]*.m`, or annotated `@annot if` before `.xs*.m` inserts `_ = ();` guards."""
        src = (
            "f_cont(c: bool) -> int {\n"
            "    if c { _ = 1; };\n"
            "    -1\n"
            "}\n"
            "f_arr(c: bool) -> [int] {\n"
            "    if c { _ = 1; };\n"
            "    [1, 2]\n"
            "}\n"
            "f_defensive_ops(c: bool, n: int) -> bool = loop i {\n"
            "    initial .acc = true;\n"
            "    while i < n;\n"
            "    if c { _ = 1; };\n"
            "    not acc;\n"
            "    if c { _ = 1; };\n"
            "    +1;\n"
            "}.acc;\n"
            "f_dot_and_mut(c: bool, n: int) -> int = loop i {\n"
            "    initial .xs: [int] = [];\n"
            "    initial .st = { xs: [1] };\n"
            "    initial .g = [[1]];\n"
            "    initial .acc = 0;\n"
            "    while i < n;\n"
            "    if c { _ = 1; };\n"
            "    xs*.push(i);\n"
            "    @likely\n"
            "    if c { _ = 1; };\n"
            "    xs*.push(i);\n"
            "    if c { _ = 1; };\n"
            "    st.xs*.push(i);\n"
            "    if c { _ = 1; };\n"
            "    g[0]*.push(i);\n"
            "    if c { _ = 1; };\n"
            "    acc + 1;\n"
            "}.acc;\n"
        )
        exp = (
            "f_cont(c: bool) -> int {\n"
            "    if c { _ = 1; }\n"
            "    _ = ();\n"
            "    -1\n"
            "}\n"
            "f_arr(c: bool) -> [int] {\n"
            "    if c { _ = 1; }\n"
            "    _ = ();\n"
            "    [1, 2]\n"
            "}\n"
            "f_defensive_ops(c: bool, n: int) -> bool = loop i {\n"
            "    initial .acc = true;\n"
            "    while i < n;\n"
            "    if c { _ = 1; }\n"
            "    _ = ();\n"
            "    not .acc;\n"
            "    if c { _ = 1; }\n"
            "    _ = ();\n"
            "    +1;\n"
            "}.acc;\n"
            "f_dot_and_mut(c: bool, n: int) -> int = loop i {\n"
            "    initial .xs: [int] = [];\n"
            "    initial .st = { xs: [1] };\n"
            "    initial .g = [[1]];\n"
            "    initial .acc = 0;\n"
            "    while i < n;\n"
            "    if c { _ = 1; }\n"
            "    .xs*.push(i);\n"
            "    @likely\n"
            "    if c { _ = 1; }\n"
            "    _ = ();\n"
            "    .xs*.push(i);\n"
            "    if c { _ = 1; }\n"
            "    _ = ();\n"
            "    .st.xs*.push(i);\n"
            "    if c { _ = 1; }\n"
            "    _ = ();\n"
            "    .g[0]*.push(i);\n"
            "    if c { _ = 1; }\n"
            "    _ = ();\n"
            "    .acc + 1;\n"
            "}.acc;\n"
        )
        st = self.assertCodemod(src, exp)
        self.assertEqual(st.semi_stripped, 9)
        self.assertEqual(st.continuation_guards, 8)
        self.assertEqual(st.dot_mut_calls, 2)
        self.assertEqual(st.dot_reads, 4)

    def test_12_stray_empty_semicolons_hard_stripped_everywhere(self) -> None:
        """Regression (agy62c): every stray `;` (`E_SYN_EMPTY_STMT`) is stripped cleanly."""
        src = (
            ";\n"
            "struct S { x: int };\n"
            "interface I { y: int };\n"
            "f(c: bool) -> int {\n"
            "    x = 1;;\n"
            "    if c { ; };;\n"
            "    x\n"
            "};\n"
        )
        exp = (
            "\n"
            "struct S { x: int }\n"
            "interface I { y: int }\n"
            "f(c: bool) -> int {\n"
            "    x = 1;\n"
            "    if c {  }\n"
            "    x\n"
            "}\n"
        )
        st = self.assertCodemod(src, exp)
        self.assertEqual(st.semi_stripped, 1)
        self.assertEqual(st.empty_semi_stripped, 7)

    def test_13_nested_primed_tuple_unwrap_and_divisor_loop_tail_guard(self) -> None:
        """Regression (agy62c): nested `(a', b')` unwraps cleanly and divisor-used loops keep tail guard."""
        src = (
            "f(c: bool, n: int) -> int {\n"
            "    r = loop i {\n"
            "        initial .a = 1;\n"
            "        initial .b = 2;\n"
            "        while i < n;\n"
            "        if c {\n"
            "            (a', b') = (a + 1, b + 2);\n"
            "        };\n"
            "    };\n"
            "    (100 div r.a) else #divByZero -> 0\n"
            "}\n"
        )
        exp = (
            "f(c: bool, n: int) -> int {\n"
            "    r = loop i {\n"
            "        initial .a = 1;\n"
            "        initial .b = 2;\n"
            "        while i < n;\n"
            "        if c {\n"
            "            .a', .b' = (.a + 1, .b + 2);\n"
            "        }\n"
            "        _ = ();\n"
            "    };\n"
            "    (100 div r.a) else #divByZero -> 0\n"
            "}\n"
        )
        st = self.assertCodemod(src, exp)
        self.assertEqual(st.semi_stripped, 1)
        self.assertEqual(st.nested_tuple_unwrapped, 1)
        self.assertEqual(st.loop_tail_guards, 1)
        self.assertEqual(st.dot_reads, 2)
        self.assertEqual(st.dot_writes, 2)

    def test_14_nested_loop_outer_dot_in_init_sibling_init_and_for_iter_scoping(self) -> None:
        """Regression (agy62c): inner `initial` RHS sees outer `.x` (never sibling `.gi`), private inner
        `initial x` shadows outer `.x`, and `for xs in xs` dots iterable `.xs` while shadowing body `xs`."""
        src = (
            "f(n: int, pl: [int]) -> int = loop i {\n"
            "    initial .x = 0;\n"
            "    initial .xs = [1, 2];\n"
            "    initial .gi = 10;\n"
            "    initial .smp = gi(pl, 2);\n"
            "    while i < n;\n"
            "    y = loop j {\n"
            "        initial .y = x;\n"
            "        while j < 2;\n"
            "        y' = y + x;\n"
            "    }.y;\n"
            "    z = loop j {\n"
            "        initial x = 1;\n"
            "        while j < 2;\n"
            "        x' = x + 1;\n"
            "        x'\n"
            "    };\n"
            "    for xs in xs {\n"
            "        x' = x + xs + y + z + gi + smp;\n"
            "    };\n"
            "}.x;\n"
        )
        exp = (
            "f(n: int, pl: [int]) -> int = loop i {\n"
            "    initial .x = 0;\n"
            "    initial .xs = [1, 2];\n"
            "    initial .gi = 10;\n"
            "    initial .smp = gi(pl, 2);\n"
            "    while i < n;\n"
            "    y = loop j {\n"
            "        initial .y = .x;\n"
            "        while j < 2;\n"
            "        .y' = .y + .x;\n"
            "    }.y;\n"
            "    z = loop j {\n"
            "        initial x = 1;\n"
            "        while j < 2;\n"
            "        x' = x + 1;\n"
            "        x'\n"
            "    };\n"
            "    for xs in .xs {\n"
            "        .x' = .x + xs + y + z + .gi + .smp;\n"
            "    }\n"
            "}.x;\n"
        )
        st = self.assertCodemod(src, exp)
        self.assertEqual(st.semi_stripped, 1)
        self.assertEqual(st.dot_reads, 7)
        self.assertEqual(st.dot_writes, 2)

    def test_15_unannot_fn_form2_loop_tail_guard(self) -> None:
        """Regression (agy64d): Form-2 `loop` inside an unannotated Form-2 function keeps `tail == #none`."""
        src = (
            "local bool_preds_find(entries: [int], vid: int) {\n"
            "    st = loop i {\n"
            "        initial .found = false;\n"
            "        initial .val = 0;\n"
            "        while i < entries.len;\n"
            "        e = entries[i];\n"
            "        if e == vid {\n"
            "            found' = true;\n"
            "            val' = e;\n"
            "        };\n"
            "    };\n"
            "    .has = st.found;\n"
            "    .val = st.val;\n"
            "}\n"
        )
        exp = (
            "local bool_preds_find(entries: [int], vid: int) {\n"
            "    st = loop i {\n"
            "        initial .found = false;\n"
            "        initial .val = 0;\n"
            "        while i < entries.len;\n"
            "        e = entries[i];\n"
            "        if e == vid {\n"
            "            .found' = true;\n"
            "            .val' = e;\n"
            "        }\n"
            "        _ = ();\n"
            "    };\n"
            "    .has = st.found;\n"
            "    .val = st.val;\n"
            "}\n"
        )
        st = self.assertCodemod(src, exp)
        self.assertEqual(st.semi_stripped, 1)
        self.assertEqual(st.loop_tail_guards, 1)
        self.assertEqual(st.dot_writes, 2)

    def test_16_one_armed_if_effect_if_else_and_match_arm_tail_for_guards(self) -> None:
        """Regression (agy64d): stripping `;` from a trailing `for` inside one-armed `if`, effect-only
        `if`/`else`, or effect-only `match` arms preserves `#void` via `_ = ();`."""
        src = (
            "f(c: bool, k: int, xs: [int]) -> [int] {\n"
            "    if c {\n"
            "        for x in xs {\n"
            "            _ = x;\n"
            "        };\n"
            "    };\n"
            "    if c {\n"
            "        _ = 1;\n"
            "    } else {\n"
            "        for x in xs {\n"
            "            _ = x;\n"
            "        };\n"
            "    };\n"
            "    match k {\n"
            "        0 -> {\n"
            "            for x in xs {\n"
            "                _ = x;\n"
            "            };\n"
            "        },\n"
            "        _ -> {},\n"
            "    };\n"
            "    if c { for x in xs { x + 1 } } else { [] }\n"
            "}\n"
        )
        exp = (
            "f(c: bool, k: int, xs: [int]) -> [int] {\n"
            "    if c {\n"
            "        for x in xs {\n"
            "            _ = x;\n"
            "        }\n"
            "        _ = ();\n"
            "    }\n"
            "    if c {\n"
            "        _ = 1;\n"
            "    } else {\n"
            "        for x in xs {\n"
            "            _ = x;\n"
            "        }\n"
            "        _ = ();\n"
            "    }\n"
            "    match k {\n"
            "        0 -> {\n"
            "            for x in xs {\n"
            "                _ = x;\n"
            "            }\n"
            "            _ = ();\n"
            "        },\n"
            "        _ -> {},\n"
            "    };\n"
            "    if c { for x in xs { x + 1 } } else { [] }\n"
            "}\n"
        )
        st = self.assertCodemod(src, exp)
        self.assertEqual(st.semi_stripped, 5)
        self.assertEqual(st.block_tail_guards, 3)

    def test_17_form2_exposed_block_tail_if_for_guard(self) -> None:
        """Regression (agy64d): Form-2 exposed non-loop blocks (`{ .x = 1; ... }`) keep `tail == #none`
        when stripping `;` from a trailing non-bound `if`/`for`."""
        src = (
            "mk(c: bool, xs: [int]) {\n"
            "    .x = 1;\n"
            "    if c {\n"
            "        _ = 2;\n"
            "    };\n"
            "}\n"
            "mk2(xs: [int]) {\n"
            "    .x = 1;\n"
            "    for v in xs {\n"
            "        _ = v;\n"
            "    };\n"
            "}\n"
        )
        exp = (
            "mk(c: bool, xs: [int]) {\n"
            "    .x = 1;\n"
            "    if c {\n"
            "        _ = 2;\n"
            "    }\n"
            "    _ = ();\n"
            "}\n"
            "mk2(xs: [int]) {\n"
            "    .x = 1;\n"
            "    for v in xs {\n"
            "        _ = v;\n"
            "    }\n"
            "    _ = ();\n"
            "}\n"
        )
        st = self.assertCodemod(src, exp)
        self.assertEqual(st.semi_stripped, 2)
        self.assertEqual(st.block_tail_guards, 2)

    def test_18_indexed_def_bound_key_and_shadowed_local_dp(self) -> None:
        """Regression (agy64d): bound comprehension `dp[k in 0..acc]` and locally shadowed `dp[0] = 1`
        inside a loop with `initial .dp` match `v091_strict_ast` scoping."""
        src = (
            "f(n: int) -> int = loop step {\n"
            "    initial .dp[0] = 1;\n"
            "    initial .k = 2;\n"
            "    initial .acc = 0;\n"
            "    while step < n;\n"
            "    dp[step + 1] = dp[step] + k;\n"
            "    loc_res = {\n"
            "        dp[k in 0..k] = k + acc;\n"
            "        dp[0]\n"
            "    };\n"
            "    shad_res = {\n"
            "        dp = [0, 0];\n"
            "        dp[0] = acc;\n"
            "        dp[0]\n"
            "    };\n"
            "    acc' = acc + loc_res + shad_res;\n"
            "}.acc;\n"
        )
        exp = (
            "f(n: int) -> int = loop step {\n"
            "    initial .dp[0] = 1;\n"
            "    initial .k = 2;\n"
            "    initial .acc = 0;\n"
            "    while step < n;\n"
            "    .dp[step + 1] = .dp[step] + .k;\n"
            "    loc_res = {\n"
            "        dp[k in 0.. .k] = k + .acc;\n"
            "        dp[0]\n"
            "    };\n"
            "    shad_res = {\n"
            "        dp = [0, 0];\n"
            "        dp[0] = .acc;\n"
            "        dp[0]\n"
            "    };\n"
            "    .acc' = .acc + loc_res + shad_res;\n"
            "}.acc;\n"
        )
        st = self.assertCodemod(src, exp)
        self.assertEqual(st.dot_writes, 2)
        self.assertEqual(st.dot_reads, 6)

    def test_19_block_local_import_shadows_loop_dot_field(self) -> None:
        """Regression (agy64d): block-local `import` inside a loop shadows matching `.field` reads."""
        src = (
            "f(n: int) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    initial .cur = 1;\n"
            "    while i < n;\n"
            "    v = {\n"
            "        import foo.bar.{acc};\n"
            "        import foo.baz as cur;\n"
            "        acc() + cur.val\n"
            "    };\n"
            "    acc' = acc + cur + v;\n"
            "}.acc;\n"
        )
        exp = (
            "f(n: int) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    initial .cur = 1;\n"
            "    while i < n;\n"
            "    v = {\n"
            "        import foo.bar.{acc};\n"
            "        import foo.baz as cur;\n"
            "        acc() + cur.val\n"
            "    };\n"
            "    .acc' = .acc + .cur + v;\n"
            "}.acc;\n"
        )
        st = self.assertCodemod(src, exp)
        self.assertEqual(st.dot_reads, 2)
        self.assertEqual(st.dot_writes, 1)

    def test_20_sym_ref_preserved_in_loops_and_facets(self) -> None:
        """`sym::ref` / `mod.f::ref` / `Type.m::ref` quotes are never dotted inside loops, while
        non-`::ref` facet reads (`commit::units`, `commit::ref_count`) and plain `ref` vars still dot."""
        src = (
            "type Txn = int with mustConsume(by: [commit::ref, rollback::ref], else: rollback::ref)"
            " with onAbort(onAbort::ref);\n"
            "f(xs: [int]) -> int {\n"
            "    r = loop i {\n"
            "        initial .commit = 0;\n"
            "        initial .rollback = 0;\n"
            "        initial .onAbort = 0;\n"
            "        initial .mod = 0;\n"
            "        initial .ref = 0;\n"
            "        while i < xs.len;\n"
            "        tx = 0 with mustConsume(by: [commit::ref, rollback::ref], else: rollback::ref)"
            " with onAbort(onAbort::ref);\n"
            "        q = (commit::ref, mod.norm::ref, Point.scale::ref, Point.x::ref);\n"
            "        u = commit::units + commit::ref_count + ref;\n"
            "        if tx > 0 { commit' = commit + u; };\n"
            "        ref' = ref + 1;\n"
            "    };\n"
            "    r.commit + r.ref\n"
            "}\n"
        )
        exp = (
            "type Txn = int with mustConsume(by: [commit::ref, rollback::ref], else: rollback::ref)"
            " with onAbort(onAbort::ref);\n"
            "f(xs: [int]) -> int {\n"
            "    r = loop i {\n"
            "        initial .commit = 0;\n"
            "        initial .rollback = 0;\n"
            "        initial .onAbort = 0;\n"
            "        initial .mod = 0;\n"
            "        initial .ref = 0;\n"
            "        while i < xs.len;\n"
            "        tx = 0 with mustConsume(by: [commit::ref, rollback::ref], else: rollback::ref)"
            " with onAbort(onAbort::ref);\n"
            "        q = (commit::ref, mod.norm::ref, Point.scale::ref, Point.x::ref);\n"
            "        u = .commit::units + .commit::ref_count + .ref;\n"
            "        if tx > 0 { .commit' = .commit + u; }\n"
            "        .ref' = .ref + 1;\n"
            "    };\n"
            "    r.commit + r.ref\n"
            "}\n"
        )
        st = self.assertCodemod(src, exp)
        self.assertEqual(st.semi_stripped, 1)
        self.assertEqual(st.dot_reads, 5)
        self.assertEqual(st.dot_writes, 2)


if __name__ == "__main__":
    unittest.main()
