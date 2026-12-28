#!/usr/bin/env python3
"""Wave 170 comprehensive RTG edge-case test suite for scripts/codemod_v091_grammar.py.

Covers all 7 pre-v0.9.1 codemod audit dimensions (positive + negative controls + strict
2-pass idempotence + comment preservation):
  1. Nested loops with `initial .acc` (same-name shadowing, outer reads in inner RHS,
     inner non-dot shadowing outer dot, inner loop writing outer `.outer'`, loop-index
     shadowing, nested loop in `if`/`while` conditions, tuple/comma `initial` forms).
  2. `.acc'` updates inside `if`/`match`/lambdas/`else` handlers (unbraced lambdas,
     match guards, nested tuple unwrapping, primed reads, mixed unprimed+primed tuples).
  3. Shadowed local vs block fields (local binding RHS vs LHS, `for`/tuple/record/match/
     or-pattern/lambda/`as ... into` binders, branch-local non-leakage, `with` updates).
  4. String interpolations `${.acc}` (basic, arithmetic, primed, nested strings,
     triple-quoted strings, escaped `\\${acc}` vs `\\\\${acc}`, backticks untouched,
     nested loops/if/records inside `${...}`).
  5. Non-bound `if`/`for` trailing `;` stripping vs bound/expression `;` preservation,
     continuation guards, and CRLF line-ending preservation.
  6. Stray `;` (`E_SYN_EMPTY_STMT`) removal at top-level, in blocks, in loops/matches,
     and after non-bound `if`/`for`, while preserving `[T; N]` array syntax.
  7. Comments & formatting preservation plus adjacent-token fusion safety (`0..acc` ->
     `0.. .acc`, `2*acc` -> `2* .acc`, `2*acc'` -> `2* .acc'`, `2*acc*.len()`).
"""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import codemod_v091_grammar as cm  # noqa: E402


class TestW170CodemodV091EdgeCases(unittest.TestCase):
    def assertTransform(self, src: str, expected: str) -> cm.FileStats:
        got, stats = cm.transform_source(src)
        self.assertEqual(
            got,
            expected,
            f"Pass-1 mismatch:\n--- GOT ---\n{got!r}\n--- EXPECTED ---\n{expected!r}",
        )
        got2, stats2 = cm.transform_source(got)
        self.assertEqual(
            got2,
            got,
            f"Not idempotent:\n--- PASS 1 ---\n{got!r}\n--- PASS 2 ---\n{got2!r}",
        )
        self.assertEqual(stats2.edits_total, 0, f"Pass 2 emitted edits: {stats2}")
        return stats

    # --- 1. Nested loops with `initial .acc` ---

    def test_01_nested_loop_outer_read_and_same_name_initial_rhs(self) -> None:
        src = (
            "f(n: int) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < n;\n"
            "    inner = loop j {\n"
            "        initial .acc = acc + 1;\n"
            "        while j < 3;\n"
            "        acc' = acc + j;\n"
            "    };\n"
            "    acc' = inner.acc;\n"
            "}.acc;\n"
        )
        exp = (
            "f(n: int) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < n;\n"
            "    inner = loop j {\n"
            "        initial .acc = .acc + 1;\n"
            "        while j < 3;\n"
            "        .acc' = .acc + j;\n"
            "    };\n"
            "    .acc' = inner.acc;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_reads, 2)
        self.assertEqual(st.dot_writes, 2)

    def test_02_nested_loop_inner_nondot_shadows_outer_dot(self) -> None:
        src = (
            "f(n: int) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < n;\n"
            "    inner = loop j {\n"
            "        initial acc = acc + 1;\n"
            "        while j < 3;\n"
            "        acc' = acc + j;\n"
            "        acc'\n"
            "    };\n"
            "    acc' = inner;\n"
            "}.acc;\n"
        )
        exp = (
            "f(n: int) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < n;\n"
            "    inner = loop j {\n"
            "        initial acc = .acc + 1;\n"
            "        while j < 3;\n"
            "        acc' = acc + j;\n"
            "        acc'\n"
            "    };\n"
            "    .acc' = inner;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_reads, 1)
        self.assertEqual(st.dot_writes, 1)

    def test_03_nested_loop_writes_outer_dot_and_index_shadows(self) -> None:
        src = (
            "f(n: int) -> int = loop i {\n"
            "    initial .outer = 0;\n"
            "    initial .acc = 0;\n"
            "    while i < n;\n"
            "    loop acc {\n"
            "        initial .k = 0;\n"
            "        while acc < 3;\n"
            "        k' = k + acc;\n"
            "        outer' = outer + k;\n"
            "    };\n"
            "    acc' = acc + outer;\n"
            "}.outer;\n"
        )
        exp = (
            "f(n: int) -> int = loop i {\n"
            "    initial .outer = 0;\n"
            "    initial .acc = 0;\n"
            "    while i < n;\n"
            "    loop acc {\n"
            "        initial .k = 0;\n"
            "        while acc < 3;\n"
            "        .k' = .k + acc;\n"
            "        .outer' = .outer + .k;\n"
            "    };\n"
            "    .acc' = .acc + .outer;\n"
            "}.outer;\n"
        )
        self.assertTransform(src, exp)

    def test_04_nested_loop_in_while_and_if_conditions_plus_comma_initial(self) -> None:
        src = (
            "f(n: int) -> int = loop i {\n"
            "    initial .a, .b = (0, 1);\n"
            "    while loop j { initial .k = a; while j < 2; k' = k + 1; }.k < n;\n"
            "    if loop m { initial .t = b; while m < 1; t' = t + 1; }.t > 0 {\n"
            "        a' = a + b;\n"
            "        b' = b + 1;\n"
            "    };\n"
            "}.a;\n"
        )
        exp = (
            "f(n: int) -> int = loop i {\n"
            "    initial .a, .b = (0, 1);\n"
            "    while loop j { initial .k = .a; while j < 2; .k' = .k + 1; }.k < n;\n"
            "    if loop m { initial .t = .b; while m < 1; .t' = .t + 1; }.t > 0 {\n"
            "        .a' = .a + .b;\n"
            "        .b' = .b + 1;\n"
            "    }\n"
            "}.a;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 1)

    # --- 2. `.acc'` updates inside `if` / `match` / lambdas / `else` ---

    def test_05_updates_inside_if_match_lambda_and_else_handler(self) -> None:
        src = (
            "f(n: int, c: bool, k: int) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < n;\n"
            "    g = x -> acc' = acc + x;\n"
            "    g(i);\n"
            "    match k {\n"
            "        x where acc < 10 -> acc' = acc + x,\n"
            "        _ -> {},\n"
            "    };\n"
            "    v = may_fail(i) else #err -> {\n"
            "        if c {\n"
            "            acc' = acc + 1;\n"
            "        };\n"
            "        0\n"
            "    };\n"
            "    acc' = acc + v;\n"
            "    snap = acc';\n"
            "    _ = snap;\n"
            "}.acc;\n"
        )
        exp = (
            "f(n: int, c: bool, k: int) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < n;\n"
            "    g = x -> .acc' = .acc + x;\n"
            "    g(i);\n"
            "    match k {\n"
            "        x where .acc < 10 -> .acc' = .acc + x,\n"
            "        _ -> {},\n"
            "    };\n"
            "    v = may_fail(i) else #err -> {\n"
            "        if c {\n"
            "            .acc' = .acc + 1;\n"
            "        }\n"
            "        0\n"
            "    };\n"
            "    .acc' = .acc + v;\n"
            "    snap = .acc';\n"
            "    _ = snap;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 1)

    def test_06_nested_tuple_prime_unwrap_in_if_lambda_and_mixed_tuple(self) -> None:
        src = (
            "f(n: int) -> int = loop i {\n"
            "    initial .a = 0;\n"
            "    initial .b = 0;\n"
            "    while i < n;\n"
            "    if i > 0 {\n"
            "        (a', b',) = (a + 1, b + 2);\n"
            "        (tmp, a') = (1, a + 3);\n"
            "        _ = tmp;\n"
            "    };\n"
            "    cb = () -> {\n"
            "        (a', b') = (a + 4, b + 5);\n"
            "    };\n"
            "    cb();\n"
            "}.a;\n"
        )
        exp = (
            "f(n: int) -> int = loop i {\n"
            "    initial .a = 0;\n"
            "    initial .b = 0;\n"
            "    while i < n;\n"
            "    if i > 0 {\n"
            "        .a', .b' = (.a + 1, .b + 2);\n"
            "        tmp, .a' = (1, .a + 3);\n"
            "        _ = tmp;\n"
            "    }\n"
            "    cb = () -> {\n"
            "        .a', .b' = (.a + 4, .b + 5);\n"
            "    };\n"
            "    cb();\n"
            "}.a;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.nested_tuple_unwrapped, 3)

    # --- 3. Shadowed local vs block fields ---

    def test_07_shadowed_local_rhs_reads_dot_lhs_shadows_no_branch_leak(self) -> None:
        src = (
            "f(c: bool, n: int) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    initial .xs: [int] = [];\n"
            "    while i < n;\n"
            "    if c {\n"
            "        acc = acc + 10;\n"
            "        xs = [1, 2];\n"
            "        xs*.push(acc);\n"
            "        acc' = acc + 1;\n"
            "    } else {\n"
            "        xs*.push(acc);\n"
            "    };\n"
            "    acc' = acc + 1;\n"
            "}.acc;\n"
        )
        exp = (
            "f(c: bool, n: int) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    initial .xs: [int] = [];\n"
            "    while i < n;\n"
            "    if c {\n"
            "        acc = .acc + 10;\n"
            "        xs = [1, 2];\n"
            "        xs*.push(acc);\n"
            "        .acc' = acc + 1;\n"
            "    } else {\n"
            "        .xs*.push(.acc);\n"
            "    }\n"
            "    .acc' = .acc + 1;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_mut_calls, 1)

    def test_08_shadow_by_for_match_record_or_pat_lambda_and_as_into(self) -> None:
        src = (
            "f(n: int, xs: [int], r: R, v: V) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < n;\n"
            "    for acc in xs where acc > 0 { g(acc); };\n"
            "    match r { { acc: x } -> g(acc + x), { f: acc } -> g(acc) };\n"
            "    match v {\n"
            "        #a(acc) | #b(acc) -> g(acc),\n"
            "        acc where acc > 0 -> g(acc),\n"
            "        _ -> g(acc),\n"
            "    };\n"
            "    h = (acc: int = acc) -> acc + 1;\n"
            "    w = (acc + 1) as acc into acc * 2;\n"
            "    acc' = h() + w;\n"
            "}.acc;\n"
        )
        exp = (
            "f(n: int, xs: [int], r: R, v: V) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < n;\n"
            "    for acc in xs where acc > 0 { g(acc); }\n"
            "    match r { { acc: x } -> g(.acc + x), { f: acc } -> g(acc) };\n"
            "    match v {\n"
            "        #a(acc) | #b(acc) -> g(acc),\n"
            "        acc where acc > 0 -> g(acc),\n"
            "        _ -> g(.acc),\n"
            "    };\n"
            "    h = (acc: int = .acc) -> acc + 1;\n"
            "    w = (.acc + 1) as acc into acc * 2;\n"
            "    .acc' = h() + w;\n"
            "}.acc;\n"
        )
        self.assertTransform(src, exp)

    # --- 4. String interpolations `${.acc}` ---

    def test_09_string_interpolations_positive_and_negative_controls(self) -> None:
        src = (
            'f(c: bool, n: int) -> str = loop i {\n'
            '    initial .acc = 0;\n'
            '    initial .out = "";\n'
            '    while i < n;\n'
            '    s1 = "${acc} ${acc + 1} ${acc\'}";\n'
            '    s2 = "\\${acc}";\n'
            '    s3 = "\\\\${acc}";\n'
            '    s4 = `${acc}`;\n'
            '    s5 = """say ""hi"" ${acc} and \\${acc} and \\\\${acc}""";\n'
            '    s6 = "${"inner ${acc}"}";\n'
            '    s7 = "${fmt({ x: acc })} ${loop j { initial .k = acc; while j < 2; k\' = k + 1; }.k}";\n'
            '    s8 = "${if c { if c { g(acc); }; acc } else { 0 }}";\n'
            '    out\' = s1;\n'
            '}.out;\n'
        )
        exp = (
            'f(c: bool, n: int) -> str = loop i {\n'
            '    initial .acc = 0;\n'
            '    initial .out = "";\n'
            '    while i < n;\n'
            '    s1 = "${.acc} ${.acc + 1} ${.acc\'}";\n'
            '    s2 = "\\${acc}";\n'
            '    s3 = "\\\\${.acc}";\n'
            '    s4 = `${acc}`;\n'
            '    s5 = """say ""hi"" ${.acc} and \\${acc} and \\\\${.acc}""";\n'
            '    s6 = "${"inner ${.acc}"}";\n'
            '    s7 = "${fmt({ x: .acc })} ${loop j { initial .k = .acc; while j < 2; .k\' = .k + 1; }.k}";\n'
            '    s8 = "${if c { if c { g(.acc); } _ = (); .acc } else { 0 }}";\n'
            '    .out\' = s1;\n'
            '}.out;\n'
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 1)
        self.assertEqual(st.continuation_guards, 1)

    # --- 5. Non-bound `if`/`for` trailing `;` & CRLF continuation guards ---

    def test_10_crlf_continuation_guard_preserves_crlf_line_endings(self) -> None:
        """RTG: CRLF files must preserve `\\r\\n` when inserting `_ = ();` continuation guards."""
        src = "f(c: bool) -> int {\r\n    if c {\r\n        g();\r\n    };\r\n    (1 + 2)\r\n}\r\n"
        exp = "f(c: bool) -> int {\r\n    if c {\r\n        g();\r\n    }\r\n    _ = ();\r\n    (1 + 2)\r\n}\r\n"
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 1)
        self.assertEqual(st.continuation_guards, 1)
        # Ensure zero bare LF line endings were introduced.
        got, _ = cm.transform_source(src)
        self.assertNotIn("\n", got.replace("\r\n", ""))

    # --- 6. Stray `;` (`E_SYN_EMPTY_STMT`) removal + negative controls ---

    def test_11_stray_semicolons_removed_and_array_type_preserved(self) -> None:
        src = (
            "x = 1;;\n"
            ";\n"
            "f(c: bool, xs: [int]) -> int {\n"
            "    ;\n"
            "    if c { ; g(); ; };;\n"
            "    for v in xs { ; h(v); };;\n"
            "    a: [int; 4] = [0; 4];\n"
            "    st = loop i {\n"
            "        ;\n"
            "        initial .acc = 0;;\n"
            "        while i < 4;;\n"
            "        acc' = acc + a[i];;\n"
            "    };\n"
            "    st.acc\n"
            "};\n"
        )
        exp = (
            "x = 1;\n"
            "\n"
            "f(c: bool, xs: [int]) -> int {\n"
            "    \n"
            "    if c {  g();  }\n"
            "    for v in xs {  h(v); }\n"
            "    a: [int; 4] = [0; 4];\n"
            "    st = loop i {\n"
            "        \n"
            "        initial .acc = 0;\n"
            "        while i < 4;\n"
            "        .acc' = .acc + a[i];\n"
            "    };\n"
            "    st.acc\n"
            "}\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 2)
        self.assertEqual(st.empty_semi_stripped, 13)

    # --- 7. Comments, formatting, and adjacent-token fusion RTG tests ---

    def test_12_token_fusion_range_dotdot_no_space_rtg(self) -> None:
        """RTG: `0..acc` must become `0.. .acc`, NEVER `0...acc` (which fuses `..` + `.` into `...`)."""
        src = (
            "f(n: int) -> int = loop i {\n"
            "    initial .acc = 1;\n"
            "    while i < n;\n"
            "    for k in 0..acc {\n"
            "        acc' = acc + k;\n"
            "    };\n"
            "}.acc;\n"
        )
        exp = (
            "f(n: int) -> int = loop i {\n"
            "    initial .acc = 1;\n"
            "    while i < n;\n"
            "    for k in 0.. .acc {\n"
            "        .acc' = .acc + k;\n"
            "    }\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_reads, 2)
        self.assertEqual(st.dot_writes, 1)
        self.assertEqual(st.semi_stripped, 1)

    def test_13_token_fusion_mul_star_no_space_rtg(self) -> None:
        """RTG: `2*acc`, `2*acc'`, `2*acc*.len()` must become `2* .acc`, NEVER `2*.acc`."""
        src = (
            "f(n: int) -> int = loop i {\n"
            "    initial .acc = 1;\n"
            "    initial .xs: [int] = [];\n"
            "    while i < n;\n"
            "    acc' = 2*acc + n*acc;\n"
            "    y = 3*acc' + 4*xs*.len();\n"
            "    _ = y;\n"
            "}.acc;\n"
        )
        exp = (
            "f(n: int) -> int = loop i {\n"
            "    initial .acc = 1;\n"
            "    initial .xs: [int] = [];\n"
            "    while i < n;\n"
            "    .acc' = 2* .acc + n* .acc;\n"
            "    y = 3* .acc' + 4* .xs*.len();\n"
            "    _ = y;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_reads, 2)
        self.assertEqual(st.dot_writes, 2)
        self.assertEqual(st.dot_mut_calls, 1)

    def test_14_token_fusion_inside_string_interpolation_rtg(self) -> None:
        """RTG: `${0..acc}` and `${2*acc}` inside string interpolation must avoid `...` and `*.` fusion."""
        src = (
            'f(n: int) -> str = loop i {\n'
            '    initial .acc = 1;\n'
            '    initial .s = "";\n'
            '    while i < n;\n'
            '    s\' = "range=${0..acc} mul=${2*acc}";\n'
            '}.s;\n'
        )
        exp = (
            'f(n: int) -> str = loop i {\n'
            '    initial .acc = 1;\n'
            '    initial .s = "";\n'
            '    while i < n;\n'
            '    .s\' = "range=${0.. .acc} mul=${2* .acc}";\n'
            '}.s;\n'
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_reads, 2)
        self.assertEqual(st.dot_writes, 1)

    def test_15_comments_preserved_verbatim_around_all_edit_sites(self) -> None:
        src = (
            "f(c: bool, n: int) -> int = loop i {\n"
            "    initial .a = 0; // init a\n"
            "    initial .b = 0; /* init b */\n"
            "    while i < n; // cond\n"
            "    if c { // then\n"
            "        (a', /* mid */ b') = (a + 1, b + 2);\n"
            "    } /* before else */ else {\n"
            "        g(); /* body */\n"
            "    } /* before semi */; // after semi\n"
            "    (a + b)\n"
            "}.a;\n"
        )
        exp = (
            "f(c: bool, n: int) -> int = loop i {\n"
            "    initial .a = 0; // init a\n"
            "    initial .b = 0; /* init b */\n"
            "    while i < n; // cond\n"
            "    if c { // then\n"
            "        .a', /* mid */ .b' = (.a + 1, .b + 2);\n"
            "    } /* before else */ else {\n"
            "        g(); /* body */\n"
            "    } /* before semi */ // after semi\n"
            "    _ = ();\n"
            "    (.a + .b)\n"
            "}.a;\n"
        )
        self.assertTransform(src, exp)

    def test_16_cli_dry_run_and_apply_in_tempdir(self) -> None:
        """End-to-end CLI smoke test using tempfile.TemporaryDirectory (no fixed /tmp paths)."""
        sample = (
            "f(n: int) -> int = loop i {\n"
            "    initial .acc = 1;\n"
            "    while i < n;\n"
            "    for k in 0..acc { acc' = 2*acc + k; };\n"
            "}.acc;\n"
        )
        expected = (
            "f(n: int) -> int = loop i {\n"
            "    initial .acc = 1;\n"
            "    while i < n;\n"
            "    for k in 0.. .acc { .acc' = 2* .acc + k; }\n"
            "}.acc;\n"
        )
        script = str(Path(__file__).resolve().parents[1] / "codemod_v091_grammar.py")
        with tempfile.TemporaryDirectory() as td:
            fp = Path(td) / "sample.zed"
            fp.write_text(sample, encoding="utf-8")
            p_dry = subprocess.run(
                [sys.executable, script, "--dry-run", "--stats", str(fp)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_dry.returncode, 1)
            self.assertEqual(fp.read_text(encoding="utf-8"), sample)
            p_apply = subprocess.run(
                [sys.executable, script, "--write", "--stats", str(fp)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_apply.returncode, 0, p_apply.stderr)
            self.assertEqual(fp.read_text(encoding="utf-8"), expected)
            p_idem = subprocess.run(
                [sys.executable, script, "--dry-run", "--stats", str(fp)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_idem.returncode, 0, p_idem.stdout + p_idem.stderr)


if __name__ == "__main__":
    unittest.main()
