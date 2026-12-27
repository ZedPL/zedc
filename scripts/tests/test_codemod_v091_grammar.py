#!/usr/bin/env python3
"""Comprehensive self-test suite (>= 30 tricky edge cases) for scripts/codemod_v091_grammar.py."""

from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import codemod_v091_grammar as cm  # noqa: E402


class TestCodemodV091Grammar(unittest.TestCase):
    def assertTransform(self, src: str, expected: str) -> cm.FileStats:
        got, stats = cm.transform_source(src)
        self.assertEqual(got, expected, f"Mismatch:\n--- GOT ---\n{got}\n--- EXPECTED ---\n{expected}")
        # Verify strict idempotence: a second pass must make ZERO edits!
        got2, stats2 = cm.transform_source(got)
        self.assertEqual(got2, got, f"Not idempotent:\n--- PASS 1 ---\n{got}\n--- PASS 2 ---\n{got2}")
        self.assertEqual(stats2.edits_total, 0, f"Second pass emitted edits: {stats2}")
        return stats

    # --- Group 1: Non-bound if/for trailing `;` stripping ---

    def test_01_nonbound_if_strip(self) -> None:
        src = "f(c: bool) {\n    if c {\n        g();\n    };\n    h();\n}\n"
        exp = "f(c: bool) {\n    if c {\n        g();\n    }\n    h();\n}\n"
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 1)

    def test_02_nonbound_if_else_and_elseif_strip(self) -> None:
        src = "f(a: bool, b: bool) {\n    if a { f1(); } else if b { f2(); } else { f3(); };\n    k();\n}\n"
        exp = "f(a: bool, b: bool) {\n    if a { f1(); } else if b { f2(); } else { f3(); }\n    k();\n}\n"
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 1)

    def test_03_nonbound_for_and_for_where_strip(self) -> None:
        src = "f(xs: [int]) {\n    for x in xs { g(x); };\n    for y in xs where y > 0 { h(y); };\n}\n"
        exp = "f(xs: [int]) {\n    for x in xs { g(x); }\n    for y in xs where y > 0 { h(y); }\n}\n"
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 2)

    def test_04_annotated_nonbound_if_and_for_strip(self) -> None:
        src = "f(c: bool, xs: [int]) {\n    @likely if c { g(); };\n    @unroll(4) for x in xs { h(x); };\n}\n"
        exp = "f(c: bool, xs: [int]) {\n    @likely if c { g(); }\n    @unroll(4) for x in xs { h(x); }\n}\n"
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 2)

    def test_05_if_condition_with_display_and_with_update(self) -> None:
        src = (
            "f(k: int, p: P, q: P) {\n"
            "    if k in { 1, 2 } { g(); };\n"
            "    if p with { x = 3 } == q { h(); };\n"
            "}\n"
        )
        exp = (
            "f(k: int, p: P, q: P) {\n"
            "    if k in { 1, 2 } { g(); }\n"
            "    if p with { x = 3 } == q { h(); }\n"
            "}\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 2)

    def test_06_nested_nonbound_if_inside_bound_if(self) -> None:
        src = (
            "f(a: bool, b: bool) -> int {\n"
            "    x = if a {\n"
            "        if b { g(); };\n"
            "        1\n"
            "    } else {\n"
            "        2\n"
            "    };\n"
            "    x\n"
            "}\n"
        )
        exp = (
            "f(a: bool, b: bool) -> int {\n"
            "    x = if a {\n"
            "        if b { g(); }\n"
            "        1\n"
            "    } else {\n"
            "        2\n"
            "    };\n"
            "    x\n"
            "}\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 1)

    def test_07_preserve_bound_if_for_loop_match_record_while_then(self) -> None:
        src = (
            "f(c: bool, xs: [int]) -> int {\n"
            "    x = if c { 1 } else { 2 };\n"
            "    ys = for v in xs { v + 1 };\n"
            "    z = if c then 10 else 20;\n"
            "    if c then g() else h();\n"
            "    r = { a: 1, b: 2 };\n"
            "    m = match x { 1 -> 10, _ -> 20 };\n"
            "    match x { 1 -> { g(); }, _ -> {} };\n"
            "    st = loop i { initial tmp = 0; while i < 3; tmp' = tmp + i; tmp' };\n"
            "    loop i { initial tmp = 0; while i < 1; tmp' = tmp + 1; };\n"
            "    if c { 1 } else { 2 } + 3;\n"
            "    return if c { x } else { m };\n"
            "}\n"
        )
        st = self.assertTransform(src, src)
        self.assertEqual(st.edits_total, 0)

    def test_08_preserve_equation_fn_and_tuple_bind_if_for(self) -> None:
        src = (
            "g(c: bool) -> int = if c { 1 } else { 2 };\n"
            "h(xs: [int]) -> [int] = for x in xs { x * 2 };\n"
            "k(c: bool) -> int {\n"
            "    (a, b) = if c { (1, 2) } else { (3, 4) };\n"
            "    a + b\n"
            "}\n"
        )
        st = self.assertTransform(src, src)
        self.assertEqual(st.edits_total, 0)

    def test_09_nonbound_if_inside_match_arm_block(self) -> None:
        src = (
            "f(k: int, c: bool) {\n"
            "    match k {\n"
            "        0 -> {\n"
            "            if c { g(); };\n"
            "        },\n"
            "        _ -> {},\n"
            "    };\n"
            "}\n"
        )
        exp = (
            "f(k: int, c: bool) {\n"
            "    match k {\n"
            "        0 -> {\n"
            "            if c { g(); }\n"
            "        },\n"
            "        _ -> {},\n"
            "    };\n"
            "}\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 1)

    def test_10_for_where_match_nonbound_vs_bound(self) -> None:
        src = (
            "f(xs: [int | #none]) {\n"
            "    ys = for x in xs where match x { #none -> false, _ -> true } { x };\n"
            "    for x in xs where match x { #none -> false, _ -> true } { g(x); };\n"
            "    _ = ys;\n"
            "}\n"
        )
        exp = (
            "f(xs: [int | #none]) {\n"
            "    ys = for x in xs where match x { #none -> false, _ -> true } { x };\n"
            "    for x in xs where match x { #none -> false, _ -> true } { g(x); }\n"
            "    _ = ys;\n"
            "}\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 1)

    # --- Group 2: Mandatory `.acc` / `.acc'` / `.acc*.method` loop dot-prefix ---

    def test_11_basic_loop_initial_dot_read_write_while(self) -> None:
        src = (
            "f(n: int) -> int {\n"
            "    st = loop i {\n"
            "        initial .acc = 0;\n"
            "        while acc < n && i < n;\n"
            "        acc' = acc + i;\n"
            "    };\n"
            "    st.acc\n"
            "}\n"
        )
        exp = (
            "f(n: int) -> int {\n"
            "    st = loop i {\n"
            "        initial .acc = 0;\n"
            "        while .acc < n && i < n;\n"
            "        .acc' = .acc + i;\n"
            "    };\n"
            "    st.acc\n"
            "}\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_reads, 2)
        self.assertEqual(st.dot_writes, 1)

    def test_12_nested_if_and_match_inside_loop_combined_with_semi_strip(self) -> None:
        src = (
            "f(k: int, xs: [int]) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < xs.len;\n"
            "    if xs[i] > 0 {\n"
            "        acc' = acc + xs[i];\n"
            "    } else {\n"
            "        match k {\n"
            "            0 -> { acc' = acc - 1; },\n"
            "            _ -> {},\n"
            "        };\n"
            "    };\n"
            "}.acc;\n"
        )
        exp = (
            "f(k: int, xs: [int]) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < xs.len;\n"
            "    if xs[i] > 0 {\n"
            "        .acc' = .acc + xs[i];\n"
            "    } else {\n"
            "        match k {\n"
            "            0 -> { .acc' = .acc - 1; },\n"
            "            _ -> {},\n"
            "        };\n"
            "    }\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 1)
        self.assertEqual(st.dot_reads, 2)
        self.assertEqual(st.dot_writes, 2)

    def test_13_mutating_method_call_star_dot(self) -> None:
        src = (
            "f(n: int) -> [int] = loop i {\n"
            "    initial .out: [int] = [];\n"
            "    while i < n;\n"
            "    out*.push(i);\n"
            "}.out;\n"
        )
        exp = (
            "f(n: int) -> [int] = loop i {\n"
            "    initial .out: [int] = [];\n"
            "    while i < n;\n"
            "    .out*.push(i);\n"
            "}.out;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_mut_calls, 1)

    def test_14_initial_rhs_reads_outer_same_name_param(self) -> None:
        src = (
            "f(acc: int, n: int) -> int = loop i {\n"
            "    initial .acc = acc + 1;\n"
            "    while i < n;\n"
            "    acc' = acc + i;\n"
            "}.acc;\n"
        )
        exp = (
            "f(acc: int, n: int) -> int = loop i {\n"
            "    initial .acc = acc + 1;\n"
            "    while i < n;\n"
            "    .acc' = .acc + i;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_reads, 1)
        self.assertEqual(st.dot_writes, 1)

    def test_15_never_touch_strings_comments_and_triple_strings(self) -> None:
        src = (
            "f() -> int {\n"
            "    // if c { g(); }; acc' = acc + 1;\n"
            "    /* outer /* nested */ if c { g(); }; acc' = acc + 1; */\n"
            "    st = loop i {\n"
            "        initial .acc = 0;\n"
            "        while i < 2;\n"
            '        s1 = "acc = acc + 1; if c { g(); };";\n'
            '        s2 = """acc\' = acc + 1; if c { g(); };""";\n'
            '        s3 = "escaped \\${acc} stay";\n'
            "        _ = (s1, s2, s3);\n"
            "        acc' = acc + 1;\n"
            "    };\n"
            "    st.acc\n"
            "}\n"
        )
        exp = (
            "f() -> int {\n"
            "    // if c { g(); }; acc' = acc + 1;\n"
            "    /* outer /* nested */ if c { g(); }; acc' = acc + 1; */\n"
            "    st = loop i {\n"
            "        initial .acc = 0;\n"
            "        while i < 2;\n"
            '        s1 = "acc = acc + 1; if c { g(); };";\n'
            '        s2 = """acc\' = acc + 1; if c { g(); };""";\n'
            '        s3 = "escaped \\${acc} stay";\n'
            "        _ = (s1, s2, s3);\n"
            "        .acc' = .acc + 1;\n"
            "    };\n"
            "    st.acc\n"
            "}\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_reads, 1)
        self.assertEqual(st.dot_writes, 1)

    def test_16_string_interpolation_rewrites_live_expr_only(self) -> None:
        src = (
            "f() -> Utf8String = loop i {\n"
            "    initial .acc = 0;\n"
            '    initial .s = "";\n'
            "    while i < 2;\n"
            '    s\' = s ++ "v=${acc}";\n'
            "    acc' = acc + 1;\n"
            "}.s;\n"
        )
        exp = (
            "f() -> Utf8String = loop i {\n"
            "    initial .acc = 0;\n"
            '    initial .s = "";\n'
            "    while i < 2;\n"
            '    .s\' = .s ++ "v=${.acc}";\n'
            "    .acc' = .acc + 1;\n"
            "}.s;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_reads, 3)
        self.assertEqual(st.dot_writes, 2)

    def test_17_never_touch_member_access_or_labels_or_with_field_lhs(self) -> None:
        src = (
            "f(r: R) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    initial .st = State(acc: 0);\n"
            "    while i < 2;\n"
            "    a = r.acc;\n"
            "    b = r?.acc;\n"
            "    c = r*.acc();\n"
            "    d = r::acc;\n"
            "    e = { acc: 1, x: acc };\n"
            "    g = mk(acc: 2, y: acc);\n"
            "    st' = st with { acc = acc + a };\n"
            "    acc' = acc + b + c + d + e.x + g;\n"
            "}.acc;\n"
        )
        exp = (
            "f(r: R) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    initial .st = State(acc: 0);\n"
            "    while i < 2;\n"
            "    a = r.acc;\n"
            "    b = r?.acc;\n"
            "    c = r*.acc();\n"
            "    d = r::acc;\n"
            "    e = { acc: 1, x: .acc };\n"
            "    g = mk(acc: 2, y: .acc);\n"
            "    .st' = .st with { acc = .acc + a };\n"
            "    .acc' = .acc + b + c + d + e.x + g;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_reads, 5)
        self.assertEqual(st.dot_writes, 2)

    def test_18_unpun_call_record_and_with_punning(self) -> None:
        src = (
            "f(p: S) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    x = Foo(acc:, y: 1);\n"
            "    r = { acc:, z: 2 };\n"
            "    p1 = p with { acc };\n"
            "    p2 = p with { acc: };\n"
            "    _ = (x, r, p1, p2);\n"
            "    acc' = acc + 1;\n"
            "}.acc;\n"
        )
        exp = (
            "f(p: S) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    x = Foo(acc: .acc, y: 1);\n"
            "    r = { acc: .acc, z: 2 };\n"
            "    p1 = p with { acc = .acc };\n"
            "    p2 = p with { acc = .acc };\n"
            "    _ = (x, r, p1, p2);\n"
            "    .acc' = .acc + 1;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_unpunned, 4)

    def test_19_shadowing_by_lambda_param_vs_capture(self) -> None:
        src = (
            "f(xs: [int]) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    a = xs.map(x -> acc + x);\n"
            "    b = xs.map(acc -> acc + 1);\n"
            "    c = xs.foldl(acc, (acc, x) -> acc + x);\n"
            "    d = xs.foldl(0, (s: int, x: int) -> s + acc + x);\n"
            "    acc' = a.len + b.len + c + d;\n"
            "}.acc;\n"
        )
        exp = (
            "f(xs: [int]) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    a = xs.map(x -> .acc + x);\n"
            "    b = xs.map(acc -> acc + 1);\n"
            "    c = xs.foldl(.acc, (acc, x) -> acc + x);\n"
            "    d = xs.foldl(0, (s: int, x: int) -> s + .acc + x);\n"
            "    .acc' = a.len + b.len + c + d;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_reads, 3)
        self.assertEqual(st.dot_writes, 1)

    def test_20_shadowing_by_match_pattern_and_else_pattern(self) -> None:
        src = (
            "f(opt: int | #err(int)) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    v = match opt {\n"
            "        #err(acc) -> acc + 1,\n"
            "        n -> acc + n,\n"
            "    };\n"
            "    w = opt else #err(acc) -> acc + 2;\n"
            "    acc' = v + w;\n"
            "}.acc;\n"
        )
        exp = (
            "f(opt: int | #err(int)) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    v = match opt {\n"
            "        #err(acc) -> acc + 1,\n"
            "        n -> .acc + n,\n"
            "    };\n"
            "    w = opt else #err(acc) -> acc + 2;\n"
            "    .acc' = v + w;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_reads, 1)
        self.assertEqual(st.dot_writes, 1)

    def test_21_shadowing_by_for_binder_while_rewriting_iterable(self) -> None:
        src = (
            "f() -> [int] = loop i {\n"
            "    initial .acc: [int] = [1, 2];\n"
            "    while i < 2;\n"
            "    ys = for acc in acc where acc > 0 { acc + 1 };\n"
            "    acc' = ys;\n"
            "}.acc;\n"
        )
        exp = (
            "f() -> [int] = loop i {\n"
            "    initial .acc: [int] = [1, 2];\n"
            "    while i < 2;\n"
            "    ys = for acc in .acc where acc > 0 { acc + 1 };\n"
            "    .acc' = ys;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_reads, 1)
        self.assertEqual(st.dot_writes, 1)

    def test_22_shadowing_by_nested_local_keeps_primed_outer_write(self) -> None:
        src = (
            "f(c: bool) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 5;\n"
            "    if c {\n"
            "        acc = acc + 10;\n"
            "        acc' = acc;\n"
            "    };\n"
            "    v = acc;\n"
            "    _ = v;\n"
            "}.acc;\n"
        )
        exp = (
            "f(c: bool) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 5;\n"
            "    if c {\n"
            "        acc = .acc + 10;\n"
            "        .acc' = acc;\n"
            "    }\n"
            "    v = .acc;\n"
            "    _ = v;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 1)
        self.assertEqual(st.dot_reads, 2)
        self.assertEqual(st.dot_writes, 1)

    def test_23_nested_loop_shadow_nondot_and_index_var(self) -> None:
        src = (
            "f() -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    initial .outer = 1;\n"
            "    while i < 3;\n"
            "    sub1 = loop j {\n"
            "        initial acc = 10;\n"
            "        while j < 2;\n"
            "        acc' = acc + outer;\n"
            "        acc'\n"
            "    };\n"
            "    sub2 = loop acc {\n"
            "        initial .s = outer;\n"
            "        while acc < 2;\n"
            "        s' = s + acc;\n"
            "    }.s;\n"
            "    acc' = acc + sub1 + sub2;\n"
            "    outer' = outer + 1;\n"
            "}.acc;\n"
        )
        exp = (
            "f() -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    initial .outer = 1;\n"
            "    while i < 3;\n"
            "    sub1 = loop j {\n"
            "        initial acc = 10;\n"
            "        while j < 2;\n"
            "        acc' = acc + .outer;\n"
            "        acc'\n"
            "    };\n"
            "    sub2 = loop acc {\n"
            "        initial .s = .outer;\n"
            "        while acc < 2;\n"
            "        .s' = .s + acc;\n"
            "    }.s;\n"
            "    .acc' = .acc + sub1 + sub2;\n"
            "    .outer' = .outer + 1;\n"
            "}.acc;\n"
        )
        self.assertTransform(src, exp)

    def test_24_nondot_initial_never_rewritten(self) -> None:
        src = (
            "f(n: int) -> int = loop i {\n"
            "    initial tmp = 0;\n"
            "    while i < n;\n"
            "    tmp' = tmp + i;\n"
            "    tmp'\n"
            "};\n"
        )
        st = self.assertTransform(src, src)
        self.assertEqual(st.edits_total, 0)

    def test_25_non_loop_form2_dot_block_untouched(self) -> None:
        src = (
            "mk(n: int) {\n"
            "    .a = n + 1;\n"
            "    .b = a * 2;\n"
            "}\n"
        )
        st = self.assertTransform(src, src)
        self.assertEqual(st.edits_total, 0)

    def test_26_multi_target_initial_and_tuple_primed_assign(self) -> None:
        src = (
            "f() -> int = loop i {\n"
            "    initial .a, b = (0, 1);\n"
            "    while i < 3;\n"
            "    (a', b') = (a + b, b + 1);\n"
            "}.a;\n"
        )
        exp = (
            "f() -> int = loop i {\n"
            "    initial .a, b = (0, 1);\n"
            "    while i < 3;\n"
            "    (.a', b') = (.a + b, b + 1);\n"
            "}.a;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_reads, 1)
        self.assertEqual(st.dot_writes, 1)

    def test_27_comma_multibind_primed_and_discard(self) -> None:
        src = (
            "f() -> int = loop i {\n"
            "    initial .cur = 1;\n"
            "    while i < 4;\n"
            "    _, cur' = step(cur);\n"
            "}.cur;\n"
        )
        exp = (
            "f() -> int = loop i {\n"
            "    initial .cur = 1;\n"
            "    while i < 4;\n"
            "    _, .cur' = step(.cur);\n"
            "}.cur;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_reads, 1)
        self.assertEqual(st.dot_writes, 1)

    def test_28_map_display_arrow_not_mistaken_for_lambda(self) -> None:
        src = (
            "f() -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    m = { acc -> acc + 1 };\n"
            "    _ = m;\n"
            "    acc' = acc + 1;\n"
            "}.acc;\n"
        )
        exp = (
            "f() -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    m = { .acc -> .acc + 1 };\n"
            "    _ = m;\n"
            "    .acc' = .acc + 1;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_reads, 3)
        self.assertEqual(st.dot_writes, 1)

    def test_29_already_partially_migrated_no_double_dot(self) -> None:
        src = (
            "f() -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 5;\n"
            "    .acc' = acc + i;\n"
            "}.acc;\n"
        )
        exp = (
            "f() -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 5;\n"
            "    .acc' = .acc + i;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_reads, 1)
        self.assertEqual(st.dot_writes, 0)

    def test_30_cli_check_write_stats_and_parallel(self) -> None:
        script = str(Path(__file__).resolve().parents[1] / "codemod_v091_grammar.py")
        with tempfile.TemporaryDirectory(prefix="43x_cm_test_") as td:
            f1 = Path(td) / "a.zed"
            f2 = Path(td) / "b.zed"
            f1.write_text("f(c: bool) { if c { g(); }; }\n", encoding="utf-8")
            f2.write_text("f() -> int = loop i { initial .acc = 0; while i < 2; acc' = acc + 1; }.acc;\n", encoding="utf-8")
            # --check must exit 1 and leave files unmodified
            p_chk = subprocess.run(
                [sys.executable, script, "--check", "--stats", "--jobs", "2", td],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_chk.returncode, 1)
            self.assertIn("CODEMOD_V091_CHECK: files=2 changed=2", p_chk.stdout)
            self.assertIn("semi_stripped=1", p_chk.stdout)
            self.assertIn("if c { g(); };", f1.read_text(encoding="utf-8"))
            # --write must exit 0 and rewrite both files
            p_wr = subprocess.run(
                [sys.executable, script, "--write", "--stats", "--jobs", "2", td],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_wr.returncode, 0)
            self.assertEqual(f1.read_text(encoding="utf-8"), "f(c: bool) { if c { g(); } }\n")
            self.assertEqual(
                f2.read_text(encoding="utf-8"),
                "f() -> int = loop i { initial .acc = 0; while i < 2; .acc' = .acc + 1; }.acc;\n",
            )
            # Second --check must exit 0 (idempotent!)
            p_chk2 = subprocess.run(
                [sys.executable, script, "--check", "--stats", td],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_chk2.returncode, 0)
            self.assertIn("changed=0", p_chk2.stdout)

    def test_31_continuation_guard_vs_tuple_destructure(self) -> None:
        src_guard = "f(c: bool) -> () {\n    if c { g(); };\n    ()\n}\n"
        exp_guard = "f(c: bool) -> () {\n    if c { g(); }\n    _ = ();\n    ()\n}\n"
        st_w = self.assertTransform(src_guard, exp_guard)
        self.assertEqual(st_w.semi_stripped, 1)
        self.assertEqual(st_w.continuation_guards, 1)
        self.assertEqual(st_w.continuation_warnings, 0)

        src_destr = "f(c: bool) -> int {\n    if c { g(); };\n    (a, b) = pair();\n    a + b\n}\n"
        exp_destr = "f(c: bool) -> int {\n    if c { g(); }\n    (a, b) = pair();\n    a + b\n}\n"
        st_d = self.assertTransform(src_destr, exp_destr)
        self.assertEqual(st_d.semi_stripped, 1)
        self.assertEqual(st_d.continuation_guards, 0)
        self.assertEqual(st_d.continuation_warnings, 0)

    def test_32_top_level_nonbound_if_for_and_grammar_block_untouched(self) -> None:
        src = (
            "struct Hdr grammar { tag: u8 }\n"
            "if true { g(); };\n"
            "for x in xs { h(x); };\n"
            "x = if true { 1 } else { 2 };\n"
        )
        exp = (
            "struct Hdr grammar { tag: u8 }\n"
            "if true { g(); }\n"
            "for x in xs { h(x); }\n"
            "x = if true { 1 } else { 2 };\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 2)

    # --- Group 3: Hardened corpus edge cases (agy44w) ---

    def test_33_is_type_then_expression_does_not_swallow_then_branch(self) -> None:
        src = (
            "f(x: int | #none, op: int, tag: #a | #b | #c, cand: [int] | #err) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    initial .depth = 0;\n"
            "    initial .rev = 0;\n"
            "    initial .lp = 0;\n"
            "    initial .st = State(k: 0);\n"
            "    while i < 2;\n"
            "    acc' = if x is int then acc + 1 else acc;\n"
            "    depth' = if op is int[0x02..=0x04] then depth + 1 else depth - 1;\n"
            "    rev' = if tag is #a | #b then rev + 1 else rev;\n"
            "    (_, lp') = if cand is [int] then (cand, lp + 1) else (cand, lp);\n"
            "    st' = if x is #none then st with { k = 1 } else st;\n"
            "    in_rng = if op is int[0..<acc] then acc else 0;\n"
            "    _ = in_rng;\n"
            "}.acc;\n"
        )
        exp = (
            "f(x: int | #none, op: int, tag: #a | #b | #c, cand: [int] | #err) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    initial .depth = 0;\n"
            "    initial .rev = 0;\n"
            "    initial .lp = 0;\n"
            "    initial .st = State(k: 0);\n"
            "    while i < 2;\n"
            "    .acc' = if x is int then .acc + 1 else .acc;\n"
            "    .depth' = if op is int[0x02..=0x04] then .depth + 1 else .depth - 1;\n"
            "    .rev' = if tag is #a | #b then .rev + 1 else .rev;\n"
            "    (_, .lp') = if cand is [int] then (cand, .lp + 1) else (cand, .lp);\n"
            "    .st' = if x is #none then .st with { k = 1 } else .st;\n"
            "    in_rng = if op is int[0..<.acc] then .acc else 0;\n"
            "    _ = in_rng;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_writes, 5)
        self.assertEqual(st.dot_reads, 12)

    def test_34_else_tail_inside_tuple_and_array_does_not_eat_next_element(self) -> None:
        src = (
            "f(a: [int], b: [int], z: int) -> int = loop _s {\n"
            "    initial .i = 0;\n"
            "    initial .j = 1;\n"
            "    initial .mm = 2;\n"
            "    while i < 2;\n"
            "    p = (a[i] else #outOfBounds -> @sentinel z, b[j] else #outOfBounds -> @sentinel z, mm);\n"
            "    xs = [a[i] else #outOfBounds -> @sentinel 0, mm];\n"
            "    q = a[i] else #outOfBounds -> i, #other -> j;\n"
            "    _ = (p, xs, q);\n"
            "    i' = i + 1;\n"
            "}.i;\n"
        )
        exp = (
            "f(a: [int], b: [int], z: int) -> int = loop _s {\n"
            "    initial .i = 0;\n"
            "    initial .j = 1;\n"
            "    initial .mm = 2;\n"
            "    while .i < 2;\n"
            "    p = (a[.i] else #outOfBounds -> @sentinel z, b[.j] else #outOfBounds -> @sentinel z, .mm);\n"
            "    xs = [a[.i] else #outOfBounds -> @sentinel 0, .mm];\n"
            "    q = a[.i] else #outOfBounds -> .i, #other -> .j;\n"
            "    _ = (p, xs, q);\n"
            "    .i' = .i + 1;\n"
            "}.i;\n"
        )
        self.assertTransform(src, exp)

    def test_35_if_then_else_with_lambda_else_branch_not_failure_else(self) -> None:
        src = (
            "f(c: bool, xs: [int]) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    fn1 = if c then (x -> acc + x) else (y -> acc + y);\n"
            "    fn2 = if c then (x -> acc) else y -> acc + y;\n"
            "    acc' = fn1(1) + fn2(2);\n"
            "}.acc;\n"
        )
        exp = (
            "f(c: bool, xs: [int]) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    fn1 = if c then (x -> .acc + x) else (y -> .acc + y);\n"
            "    fn2 = if c then (x -> .acc) else y -> .acc + y;\n"
            "    .acc' = fn1(1) + fn2(2);\n"
            "}.acc;\n"
        )
        self.assertTransform(src, exp)

    def test_36_match_with_braced_if_scrutinee(self) -> None:
        src = (
            "f(gt: bool, xs: [int]) -> int = loop i {\n"
            "    initial .u = 1;\n"
            "    initial .id = 0;\n"
            "    while i < 2;\n"
            "    u' = match if gt { big_sub(u, 1) } else { big_sub(1, u) } {\n"
            "        x -> x,\n"
            "    };\n"
            "    v = match if id >= 0 && id < xs.len { xs[id] } else { -1 } {\n"
            "        n -> n + id,\n"
            "    };\n"
            "    _ = v;\n"
            "}.u;\n"
        )
        exp = (
            "f(gt: bool, xs: [int]) -> int = loop i {\n"
            "    initial .u = 1;\n"
            "    initial .id = 0;\n"
            "    while i < 2;\n"
            "    .u' = match if gt { big_sub(.u, 1) } else { big_sub(1, .u) } {\n"
            "        x -> x,\n"
            "    };\n"
            "    v = match if .id >= 0 && .id < xs.len { xs[.id] } else { -1 } {\n"
            "        n -> n + .id,\n"
            "    };\n"
            "    _ = v;\n"
            "}.u;\n"
        )
        self.assertTransform(src, exp)

    def test_37_nonbound_if_with_nested_if_then_is_and_nested_braced_if(self) -> None:
        src = (
            "f(allow_res: bool, strict: bool, b: int, k: int, key: int) -> int = loop _s {\n"
            "    initial .i = 0;\n"
            "    initial .lo = 0;\n"
            "    initial .hi = 10;\n"
            "    initial .xs: [int] = [];\n"
            "    while i < 2;\n"
            "    if if allow_res then b is UriUR else b is UriUnres {\n"
            "        xs*.push(b);\n"
            "        i' = i + 1;\n"
            "    } else {\n"
            "        i' = i + 2;\n"
            "    };\n"
            "    if if strict { k <= key } else { k < key } {\n"
            "        lo' = lo + 1;\n"
            "    } else if !if strict { true } else { false } {\n"
            "        hi' = hi - 1;\n"
            "    };\n"
            "}.i;\n"
        )
        exp = (
            "f(allow_res: bool, strict: bool, b: int, k: int, key: int) -> int = loop _s {\n"
            "    initial .i = 0;\n"
            "    initial .lo = 0;\n"
            "    initial .hi = 10;\n"
            "    initial .xs: [int] = [];\n"
            "    while .i < 2;\n"
            "    if if allow_res then b is UriUR else b is UriUnres {\n"
            "        .xs*.push(b);\n"
            "        .i' = .i + 1;\n"
            "    } else {\n"
            "        .i' = .i + 2;\n"
            "    }\n"
            "    if if strict { k <= key } else { k < key } {\n"
            "        .lo' = .lo + 1;\n"
            "    } else if !if strict { true } else { false } {\n"
            "        .hi' = .hi - 1;\n"
            "    }\n"
            "}.i;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 2)
        self.assertEqual(st.dot_mut_calls, 1)

    def test_38_nonbound_if_with_dot_then_member_in_condition(self) -> None:
        src = (
            "f(outer: P, inner: P) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    if outer.then(inner) {\n"
            "        acc' = acc + 1;\n"
            "    };\n"
            "    if outer.then {\n"
            "        acc' = acc + 2;\n"
            "    };\n"
            "}.acc;\n"
        )
        exp = (
            "f(outer: P, inner: P) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    if outer.then(inner) {\n"
            "        .acc' = .acc + 1;\n"
            "    }\n"
            "    if outer.then {\n"
            "        .acc' = .acc + 2;\n"
            "    }\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 2)

    def test_39_for_with_nested_if_open_range_and_where_match_continuation(self) -> None:
        src = (
            "f(n: int, xs: [#a | #b]) -> int = loop _s {\n"
            "    initial .acc = 0;\n"
            "    while acc < 10;\n"
            "    for k in 0..<if n < 0 { 0 } else { n } {\n"
            "        acc' = acc + k;\n"
            "    };\n"
            "    for j in 0.. {\n"
            "        if j >= 2 { break; };\n"
            "    };\n"
            "    for x in xs where match x { #a -> true, _ -> false } && acc < 5 {\n"
            "        acc' = acc + 1;\n"
            "    };\n"
            "    ys = for x in 0..<if n < 0 { 0 } else { n } { x + acc };\n"
            "    zs = for x in xs where match x { #a -> 1, #b -> acc };\n"
            "    _ = (ys, zs);\n"
            "}.acc;\n"
        )
        exp = (
            "f(n: int, xs: [#a | #b]) -> int = loop _s {\n"
            "    initial .acc = 0;\n"
            "    while .acc < 10;\n"
            "    for k in 0..<if n < 0 { 0 } else { n } {\n"
            "        .acc' = .acc + k;\n"
            "    }\n"
            "    for j in 0.. {\n"
            "        if j >= 2 { break; }\n"
            "    }\n"
            "    for x in xs where match x { #a -> true, _ -> false } && .acc < 5 {\n"
            "        .acc' = .acc + 1;\n"
            "    }\n"
            "    ys = for x in 0..<if n < 0 { 0 } else { n } { x + .acc };\n"
            "    zs = for x in xs where match x { #a -> 1, #b -> .acc };\n"
            "    _ = (ys, zs);\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 4)

    def test_40_match_for_else_binders_shadow_reads_but_preserve_primed_writes(self) -> None:
        src = (
            "f(opt: #some(int) | #none, xs: [int]) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    match opt {\n"
            "        #some(acc) -> { acc' = acc + 1; },\n"
            "        #none -> {},\n"
            "    };\n"
            "    for acc in xs {\n"
            "        acc' = acc + 2;\n"
            "    };\n"
            "    v = opt else #some(acc) -> { acc' = acc + 3; acc };\n"
            "    _ = v;\n"
            "}.acc;\n"
        )
        exp = (
            "f(opt: #some(int) | #none, xs: [int]) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    match opt {\n"
            "        #some(acc) -> { .acc' = acc + 1; },\n"
            "        #none -> {},\n"
            "    };\n"
            "    for acc in xs {\n"
            "        .acc' = acc + 2;\n"
            "    }\n"
            "    v = opt else #some(acc) -> { .acc' = acc + 3; acc };\n"
            "    _ = v;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 1)
        self.assertEqual(st.dot_writes, 3)
        self.assertEqual(st.dot_reads, 0)

    def test_41_idempotency_after_if_for_followed_by_tuple_destruct_or_dot_stmt(self) -> None:
        src = (
            "f(c: bool, xs: [int]) -> int = loop i {\n"
            "    initial .a = 0;\n"
            "    initial .out: [int] = [];\n"
            "    while i < 3;\n"
            "    if c { g(); };\n"
            "    (a, b) = pair();\n"
            "    x = a + b;\n"
            "    for k in xs { h(k); };\n"
            "    .out*.push(x);\n"
            "    if c { g(); };\n"
            "    .a = a + 1;\n"
            "    y = a;\n"
            "    if c { r1 } else { r2 }.foo;\n"
            "    _ = y;\n"
            "}.a;\n"
        )
        exp = (
            "f(c: bool, xs: [int]) -> int = loop i {\n"
            "    initial .a = 0;\n"
            "    initial .out: [int] = [];\n"
            "    while i < 3;\n"
            "    if c { g(); }\n"
            "    (a, b) = pair();\n"
            "    x = a + b;\n"
            "    for k in xs { h(k); }\n"
            "    .out*.push(x);\n"
            "    if c { g(); }\n"
            "    .a = a + 1;\n"
            "    y = a;\n"
            "    if c { r1 } else { r2 }.foo;\n"
            "    _ = y;\n"
            "}.a;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 3)
        self.assertEqual(st.dot_reads, 0)

    def test_42_record_return_type_function_header_and_nested_shadow(self) -> None:
        src = (
            "top_rec(c: bool) -> { a: int, b: int } {\n"
            "    if c { g(); };\n"
            "    { a: 1, b: 2 }\n"
            "}\n"
            "outer() -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 3;\n"
            "    helper(acc: int) -> { v: int } | #none {\n"
            "        if acc > 0 { g(); };\n"
            "        { v: acc + 1 }\n"
            "    }\n"
            "    acc' = acc + match helper(acc) { #none -> 0, r -> r.v };\n"
            "}.acc;\n"
        )
        exp = (
            "top_rec(c: bool) -> { a: int, b: int } {\n"
            "    if c { g(); }\n"
            "    { a: 1, b: 2 }\n"
            "}\n"
            "outer() -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 3;\n"
            "    helper(acc: int) -> { v: int } | #none {\n"
            "        if acc > 0 { g(); }\n"
            "        { v: acc + 1 }\n"
            "    }\n"
            "    .acc' = .acc + match helper(.acc) { #none -> 0, r -> r.v };\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 2)
        self.assertEqual(st.dot_reads, 2)
        self.assertEqual(st.dot_writes, 1)

    def test_43_comments_between_rbrace_and_semicolon_preserved(self) -> None:
        src = (
            "f(c: bool, xs: [int]) {\n"
            "    if c {\n"
            "        g();\n"
            "    } /* keep comment */ ;\n"
            "    if c {\n"
            "        h();\n"
            "    } // line comment\n"
            "    ;\n"
            "    for x in xs { k(x); } /* outer /* nested */ comment */ ;\n"
            "}\n"
        )
        exp = (
            "f(c: bool, xs: [int]) {\n"
            "    if c {\n"
            "        g();\n"
            "    } /* keep comment */ \n"
            "    if c {\n"
            "        h();\n"
            "    } // line comment\n"
            "    \n"
            "    for x in xs { k(x); } /* outer /* nested */ comment */ \n"
            "}\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 3)

    def test_44_record_destructuring_pun_and_match_arm_punned_record_lit(self) -> None:
        src = (
            "f(k: int, r: { acc: int }) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    m = match k {\n"
            "        0 -> { acc: },\n"
            "        _ -> { acc: acc + 1 },\n"
            "    };\n"
            "    { acc: } = r;\n"
            "    x = acc + m.acc;\n"
            "    acc' = x + 1;\n"
            "}.acc;\n"
        )
        exp = (
            "f(k: int, r: { acc: int }) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    m = match k {\n"
            "        0 -> { acc: .acc },\n"
            "        _ -> { acc: .acc + 1 },\n"
            "    };\n"
            "    { acc: } = r;\n"
            "    x = acc + m.acc;\n"
            "    .acc' = x + 1;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_unpunned, 1)
        self.assertEqual(st.dot_reads, 1)
        self.assertEqual(st.dot_writes, 1)

    def test_45_remap_as_into_out_pattern_and_with_facet_call(self) -> None:
        src = (
            "f(m: Map(int, int), r: R) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    initial .x = 1;\n"
            "    while i < 2;\n"
            "    m1 = m as (k -> v) into (acc -> v + acc);\n"
            "    m2 = m as k -> v into (acc -> v + x);\n"
            "    m3 = m into (acc -> acc + 1);\n"
            "    r2 = r with { acc(x) };\n"
            "    _ = (m1, m2, m3, r2);\n"
            "    acc' = acc + 1;\n"
            "}.acc;\n"
        )
        exp = (
            "f(m: Map(int, int), r: R) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    initial .x = 1;\n"
            "    while i < 2;\n"
            "    m1 = m as (k -> v) into (.acc -> v + .acc);\n"
            "    m2 = m as k -> v into (.acc -> v + .x);\n"
            "    m3 = m into (.acc -> .acc + 1);\n"
            "    r2 = r with { acc(.x) };\n"
            "    _ = (m1, m2, m3, r2);\n"
            "    .acc' = .acc + 1;\n"
            "}.acc;\n"
        )
        self.assertTransform(src, exp)

    def test_46_initial_indexed_key_and_struct_law_defaults(self) -> None:
        src = (
            "struct S { x: int = loop i { initial .acc = 0; while i < 2; acc' = acc + 1; }.acc }\n"
            "law nonneg(n: int) = loop i { initial .acc = 0; while i < n; acc' = acc + i; }.acc >= 0;\n"
            "f() -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    sub = loop j {\n"
            "        initial .dp[acc] = acc;\n"
            "        while j < 1;\n"
            "        dp' = dp;\n"
            "    }.dp;\n"
            "    _ = sub;\n"
            "    acc' = acc + 1;\n"
            "}.acc;\n"
        )
        exp = (
            "struct S { x: int = loop i { initial .acc = 0; while i < 2; .acc' = .acc + 1; }.acc }\n"
            "law nonneg(n: int) = loop i { initial .acc = 0; while i < n; .acc' = .acc + i; }.acc >= 0;\n"
            "f() -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    sub = loop j {\n"
            "        initial .dp[.acc] = .acc;\n"
            "        while j < 1;\n"
            "        .dp' = .dp;\n"
            "    }.dp;\n"
            "    _ = sub;\n"
            "    .acc' = .acc + 1;\n"
            "}.acc;\n"
        )
        self.assertTransform(src, exp)

    def test_47_unterminated_single_line_string_does_not_swallow_next_line(self) -> None:
        src = 's = "unterminated\nf(c: bool) { if c { g(); }; }\n'
        exp = 's = "unterminated\nf(c: bool) { if c { g(); } }\n'
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 1)

    def test_48_escaped_backslash_before_interp_and_nested_interp(self) -> None:
        src = (
            "f() -> Utf8String = loop i {\n"
            "    initial .acc = 0;\n"
            '    initial .s = "";\n'
            "    while i < 2;\n"
            '    s\' = s ++ "\\\\${acc} \\${acc} ${"inner=${acc}"}";\n'
            "    acc' = acc + 1;\n"
            "}.s;\n"
        )
        exp = (
            "f() -> Utf8String = loop i {\n"
            "    initial .acc = 0;\n"
            '    initial .s = "";\n'
            "    while i < 2;\n"
            '    .s\' = .s ++ "\\\\${.acc} \\${acc} ${"inner=${.acc}"}";\n'
            "    .acc' = .acc + 1;\n"
            "}.s;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_reads, 4)
        self.assertEqual(st.dot_writes, 2)

    def test_49_nested_loop_initial_rhs_unpuns_outer_dot_field(self) -> None:
        src = (
            "f(ast0: Ast) -> Ast = loop idx {\n"
            "    initial .ast = ast0;\n"
            "    while idx < 2;\n"
            "    sub = loop {\n"
            "        initial .p = Parser(pos: 0, ast:);\n"
            "        while p.pos < 1;\n"
            "        p' = step(p);\n"
            "    };\n"
            "    ast' = sub.p.ast;\n"
            "}.ast;\n"
        )
        exp = (
            "f(ast0: Ast) -> Ast = loop idx {\n"
            "    initial .ast = ast0;\n"
            "    while idx < 2;\n"
            "    sub = loop {\n"
            "        initial .p = Parser(pos: 0, ast: .ast);\n"
            "        while .p.pos < 1;\n"
            "        .p' = step(.p);\n"
            "    };\n"
            "    .ast' = sub.p.ast;\n"
            "}.ast;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_unpunned, 1)

    def test_50_test_trailer_arrow_not_mistaken_for_lambda(self) -> None:
        src = (
            "f() -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    g(x: int) -> int { x } test { acc -> acc }\n"
            "    acc' = g(acc) + 1;\n"
            "}.acc;\n"
        )
        exp = (
            "f() -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    g(x: int) -> int { x } test { .acc -> .acc }\n"
            "    .acc' = g(.acc) + 1;\n"
            "}.acc;\n"
        )
        self.assertTransform(src, exp)

    # --- Group 4: Pre-v0.9.1 Step 2b 3-repo hardening (agy47a) ---

    def test_51_continuation_guards_tuple_array_minus_and_inline(self) -> None:
        src = (
            "f_tup(n: int) -> (int, int) {\n"
            "    loop i {\n"
            "        initial a = 0;\n"
            "        initial b = 0;\n"
            "        while i < n;\n"
            "        if i > 0 {\n"
            "            a' = a + i;\n"
            "        };\n"
            "        (a', b')\n"
            "    }\n"
            "}\n"
            "f_arr(c: bool) -> [int] {\n"
            "    if c {\n"
            "        return [];\n"
            "    };\n"
            "    [1, 2]\n"
            "}\n"
            "f_neg(c: bool) -> int {\n"
            "    if c {\n"
            "        return 1;\n"
            "    }; // fallback\n"
            "    -1\n"
            "}\n"
            "f_inline(c: bool) -> () { if c { g(); }; () }\n"
        )
        exp = (
            "f_tup(n: int) -> (int, int) {\n"
            "    loop i {\n"
            "        initial a = 0;\n"
            "        initial b = 0;\n"
            "        while i < n;\n"
            "        if i > 0 {\n"
            "            a' = a + i;\n"
            "        }\n"
            "        _ = ();\n"
            "        (a', b')\n"
            "    }\n"
            "}\n"
            "f_arr(c: bool) -> [int] {\n"
            "    if c {\n"
            "        return [];\n"
            "    }\n"
            "    _ = ();\n"
            "    [1, 2]\n"
            "}\n"
            "f_neg(c: bool) -> int {\n"
            "    if c {\n"
            "        return 1;\n"
            "    } // fallback\n"
            "    _ = ();\n"
            "    -1\n"
            "}\n"
            "f_inline(c: bool) -> () { if c { g(); } _ = (); () }\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 4)
        self.assertEqual(st.continuation_guards, 4)
        self.assertEqual(st.continuation_warnings, 0)

    def test_52_continuation_guard_before_dotted_loop_expr_and_chained_mut_call(self) -> None:
        src = (
            "f(n: int) -> int {\n"
            "    r1 = loop i {\n"
            "        initial .st = Box(items: []);\n"
            "        initial .out: [int] = [];\n"
            "        initial .acc = 0;\n"
            "        while i < n;\n"
            "        if i == 0 {\n"
            "            st.items*.push(1);\n"
            "        };\n"
            "        st.items*.push(2);\n"
            "        if i == 1 {\n"
            "            out*.push(3);\n"
            "        };\n"
            "        out*.push(4);\n"
            "        if i == 2 {\n"
            "            acc' = acc + 1;\n"
            "        };\n"
            "        acc' = acc + 2;\n"
            "    };\n"
            "    r2 = loop i {\n"
            "        initial .acc = 0;\n"
            "        while i < n;\n"
            "        if i > 0 {\n"
            "            acc' = acc + i;\n"
            "        };\n"
            "        acc'\n"
            "    };\n"
            "    r3 = loop i {\n"
            "        initial .acc = 0;\n"
            "        while i < n;\n"
            "        if i > 0 {\n"
            "            acc' = acc + i;\n"
            "        };\n"
            "        acc\n"
            "    };\n"
            "    r1.acc + r2 + r3\n"
            "}\n"
        )
        exp = (
            "f(n: int) -> int {\n"
            "    r1 = loop i {\n"
            "        initial .st = Box(items: []);\n"
            "        initial .out: [int] = [];\n"
            "        initial .acc = 0;\n"
            "        while i < n;\n"
            "        if i == 0 {\n"
            "            .st.items*.push(1);\n"
            "        }\n"
            "        _ = ();\n"
            "        .st.items*.push(2);\n"
            "        if i == 1 {\n"
            "            .out*.push(3);\n"
            "        }\n"
            "        .out*.push(4);\n"
            "        if i == 2 {\n"
            "            .acc' = .acc + 1;\n"
            "        }\n"
            "        .acc' = .acc + 2;\n"
            "    };\n"
            "    r2 = loop i {\n"
            "        initial .acc = 0;\n"
            "        while i < n;\n"
            "        if i > 0 {\n"
            "            .acc' = .acc + i;\n"
            "        }\n"
            "        _ = ();\n"
            "        .acc'\n"
            "    };\n"
            "    r3 = loop i {\n"
            "        initial .acc = 0;\n"
            "        while i < n;\n"
            "        if i > 0 {\n"
            "            .acc' = .acc + i;\n"
            "        }\n"
            "        _ = ();\n"
            "        .acc\n"
            "    };\n"
            "    r1.acc + r2 + r3\n"
            "}\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 5)
        self.assertEqual(st.continuation_guards, 3)
        self.assertEqual(st.continuation_warnings, 0)

    def test_53_without_and_with_facet_call_never_dot_field_or_facet_names(self) -> None:
        src = (
            "f(r: R, s: R) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    a = r without acc;\n"
            "    b = r without acc(acc);\n"
            "    c = r without { acc, other };\n"
            "    d = r with acc(acc);\n"
            "    if r without { acc } == s {\n"
            "        acc' = acc + 1;\n"
            "    };\n"
            "    _ = (a, b, c, d);\n"
            "}.acc;\n"
        )
        exp = (
            "f(r: R, s: R) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    a = r without acc;\n"
            "    b = r without acc(.acc);\n"
            "    c = r without { acc, other };\n"
            "    d = r with acc(.acc);\n"
            "    if r without { acc } == s {\n"
            "        .acc' = .acc + 1;\n"
            "    }\n"
            "    _ = (a, b, c, d);\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 1)
        self.assertEqual(st.dot_reads, 3)
        self.assertEqual(st.dot_writes, 1)

    def test_54_for_record_pattern_label_does_not_shadow_loop_field(self) -> None:
        src = (
            "f(xs: [{ acc: int }]) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    ys = for { acc: v } in xs { acc + v };\n"
            "    zs = for { acc: } in xs { acc + 1 };\n"
            "    acc' = ys.len + zs.len;\n"
            "}.acc;\n"
        )
        exp = (
            "f(xs: [{ acc: int }]) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    ys = for { acc: v } in xs { .acc + v };\n"
            "    zs = for { acc: } in xs { acc + 1 };\n"
            "    .acc' = ys.len + zs.len;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_reads, 1)
        self.assertEqual(st.dot_writes, 1)

    def test_55_match_is_type_union_lowercase_type_does_not_shadow_loop_field(self) -> None:
        src = (
            "f(x: int | f64 | #none) -> f64 = loop i {\n"
            "    initial .f64 = 1.0;\n"
            "    while i < 2;\n"
            "    v = match x {\n"
            "        (n is int | f64) -> f64 + 1.0,\n"
            "        _ -> f64,\n"
            "    };\n"
            "    f64' = v;\n"
            "}.f64;\n"
        )
        exp = (
            "f(x: int | f64 | #none) -> f64 = loop i {\n"
            "    initial .f64 = 1.0;\n"
            "    while i < 2;\n"
            "    v = match x {\n"
            "        (n is int | f64) -> .f64 + 1.0,\n"
            "        _ -> .f64,\n"
            "    };\n"
            "    .f64' = v;\n"
            "}.f64;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_reads, 2)
        self.assertEqual(st.dot_writes, 1)

    def test_56_as_into_unparenthesized_out_pattern(self) -> None:
        src = (
            "f(m: Map(int, int)) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    initial .v = 10;\n"
            "    while i < 2;\n"
            "    m1 = m as (k -> v) into acc -> v + acc;\n"
            "    _ = m1;\n"
            "    acc' = acc + v;\n"
            "}.acc;\n"
        )
        exp = (
            "f(m: Map(int, int)) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    initial .v = 10;\n"
            "    while i < 2;\n"
            "    m1 = m as (k -> v) into .acc -> v + .acc;\n"
            "    _ = m1;\n"
            "    .acc' = .acc + .v;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_reads, 4)
        self.assertEqual(st.dot_writes, 1)

    def test_57_test_trailer_with_ports_containing_braces(self) -> None:
        src = (
            "f() -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    g(x: int) -> int { x } test with main::cfg = { acc: } { acc -> acc }\n"
            "    acc' = g(acc) + 1;\n"
            "}.acc;\n"
        )
        exp = (
            "f() -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    g(x: int) -> int { x } test with main::cfg = { acc: .acc } { .acc -> .acc }\n"
            "    .acc' = g(.acc) + 1;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_unpunned, 1)
        self.assertEqual(st.dot_reads, 3)
        self.assertEqual(st.dot_writes, 1)

    def test_58_cli_dry_run_flag_alias_and_idempotency(self) -> None:
        script = str(Path(__file__).resolve().parents[1] / "codemod_v091_grammar.py")
        with tempfile.TemporaryDirectory(prefix="47a_cli_test_") as td:
            f1 = Path(td) / "a.zed"
            f1.write_text("f(c: bool) -> () {\n    if c { g(); };\n    ()\n}\n", encoding="utf-8")
            p_dry1 = subprocess.run(
                [sys.executable, script, "--dry-run", "--stats", td],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_dry1.returncode, 1)
            self.assertIn("CODEMOD_V091_CHECK: files=1 changed=1", p_dry1.stdout)
            self.assertIn("continuation_guards=1", p_dry1.stdout)
            self.assertIn("if c { g(); };", f1.read_text(encoding="utf-8"))

            p_wr = subprocess.run(
                [sys.executable, script, "--write", "--stats", td],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_wr.returncode, 0)
            self.assertEqual(
                f1.read_text(encoding="utf-8"),
                "f(c: bool) -> () {\n    if c { g(); }\n    _ = ();\n    ()\n}\n",
            )

            p_dry2 = subprocess.run(
                [sys.executable, script, "--dry-run", "--diff", "--stats", td],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_dry2.returncode, 0)
            self.assertIn("changed=0", p_dry2.stdout)

    def test_59_nested_block_with_if_followed_by_cont_guard_and_already_dotted_tail(self) -> None:
        src = (
            "f(c: bool) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    x = {\n"
            "        if c {\n"
            "            acc' = acc + 1;\n"
            "        };\n"
            "        .acc'\n"
            "    };\n"
            "    _ = x;\n"
            "}.acc;\n"
        )
        exp = (
            "f(c: bool) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    x = {\n"
            "        if c {\n"
            "            .acc' = .acc + 1;\n"
            "        }\n"
            "        _ = ();\n"
            "        .acc'\n"
            "    };\n"
            "    _ = x;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 1)
        self.assertEqual(st.continuation_guards, 1)

    def test_60_preserve_legitimate_continuations_without_semicolon(self) -> None:
        src = (
            "f(c: bool, xs: [int], ys: [int]) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    if c { f1 } else { f2 }(acc);\n"
            "    if c { xs } else { ys }[acc];\n"
            "    if c { 1 } else { 2 } - acc;\n"
            "    if c { r1 } else { r2 }.foo;\n"
            "    acc' = acc + 1;\n"
            "}.acc;\n"
        )
        exp = (
            "f(c: bool, xs: [int], ys: [int]) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 2;\n"
            "    if c { f1 } else { f2 }(.acc);\n"
            "    if c { xs } else { ys }[.acc];\n"
            "    if c { 1 } else { 2 } - .acc;\n"
            "    if c { r1 } else { r2 }.foo;\n"
            "    .acc' = .acc + 1;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 0)
        self.assertEqual(st.continuation_guards, 0)
        self.assertEqual(st.dot_reads, 4)
        self.assertEqual(st.dot_writes, 1)

    # --- Group 5: Pre-v0.9.1 final flip prep (stray `;` E_SYN_EMPTY_STMT, ZED-010 labels, ok/acc loops) ---

    def test_61_parse_digits_while_ok_acc_and_nested_if_rewrite(self) -> None:
        src = (
            "parse_u64(s: Utf8String) -> int | #err {\n"
            "    r = loop i {\n"
            "        initial .acc = 0;\n"
            "        initial .ok = true;\n"
            "        while i < s.byte_len && ok;\n"
            "        b = s.byte_at(i);\n"
            "        if b >= 48 && b <= 57 {\n"
            "            acc' = acc * 10 + (b - 48);\n"
            "        } else {\n"
            "            ok' = false;\n"
            "        };\n"
            "    };\n"
            "    if r.ok then r.acc else #err\n"
            "}\n"
        )
        exp = (
            "parse_u64(s: Utf8String) -> int | #err {\n"
            "    r = loop i {\n"
            "        initial .acc = 0;\n"
            "        initial .ok = true;\n"
            "        while i < s.byte_len && .ok;\n"
            "        b = s.byte_at(i);\n"
            "        if b >= 48 && b <= 57 {\n"
            "            .acc' = .acc * 10 + (b - 48);\n"
            "        } else {\n"
            "            .ok' = false;\n"
            "        }\n"
            "    };\n"
            "    if r.ok then r.acc else #err\n"
            "}\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 1)
        self.assertEqual(st.empty_semi_stripped, 0)
        self.assertEqual(st.dot_reads, 2)
        self.assertEqual(st.dot_writes, 2)

    def test_62_stray_empty_semicolons_caught_and_stripped_e_syn_empty_stmt(self) -> None:
        src = (
            ";\n"
            "struct S { x: int };\n"
            "interface I { y: int };\n"
            "f(c: bool) -> int {\n"
            "    ;\n"
            "    x = 1;;\n"
            "    if c {\n"
            "        g();;\n"
            "    };;\n"
            "    x\n"
            "};\n"
            "proof p { 1 == 1 };\n"
        )
        exp = (
            "\n"
            "struct S { x: int }\n"
            "interface I { y: int }\n"
            "f(c: bool) -> int {\n"
            "    \n"
            "    x = 1;\n"
            "    if c {\n"
            "        g();\n"
            "    }\n"
            "    x\n"
            "}\n"
            "proof p { 1 == 1 }\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 1)
        self.assertEqual(st.empty_semi_stripped, 9)

    def test_63_double_semi_after_nonbound_if_keeps_continuation_guard(self) -> None:
        src = (
            "f(c: bool) -> (int, int) {\n"
            "    if c {\n"
            "        g();\n"
            "    };;\n"
            "    (1, 2)\n"
            "}\n"
        )
        exp = (
            "f(c: bool) -> (int, int) {\n"
            "    if c {\n"
            "        g();\n"
            "    }\n"
            "    _ = ();\n"
            "    (1, 2)\n"
            "}\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 1)
        self.assertEqual(st.empty_semi_stripped, 1)
        self.assertEqual(st.continuation_guards, 1)

    def test_64_unit_annot_and_zed001_test_trailer_preserve_one_semi_strip_stray_second(self) -> None:
        src = (
            "@log(#off);\n"
            "@cost(#required);;\n"
            "sq(x: int) -> int = x * x test { 2 -> 4 };\n"
            "cb(x: int) -> int = x * x * x test { 2 -> 8 };;\n"
            "id_p(x: int) -> int = x proof { x == x };\n"
            "blk(x: int) -> int { x } test { 1 -> 1 };\n"
        )
        exp = (
            "@log(#off);\n"
            "@cost(#required);\n"
            "sq(x: int) -> int = x * x test { 2 -> 4 };\n"
            "cb(x: int) -> int = x * x * x test { 2 -> 8 };\n"
            "id_p(x: int) -> int = x proof { x == x }\n"
            "blk(x: int) -> int { x } test { 1 -> 1 }\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.empty_semi_stripped, 4)

    def test_65_contextual_kw_field_labels_zed010_shadow_and_unpun(self) -> None:
        src = (
            "f(rs: [{ desc: int, test: int, emit: int }], k: int) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < rs.len;\n"
            "    r = rs[i];\n"
            "    v1 = { desc: acc, test: 1, emit: acc + 2 };\n"
            "    v2 = match k {\n"
            "        0 -> { desc: 1, acc: },\n"
            "        _ -> { desc: 0, acc: 0 },\n"
            "    };\n"
            "    v3 = {\n"
            "        { desc: acc } = r;\n"
            "        acc + v1.desc + v2.acc\n"
            "    };\n"
            "    if k == 1 {\n"
            "        { emit: acc' } = r;\n"
            "    } else {\n"
            "        acc' = acc + v3;\n"
            "    };\n"
            "}.acc;\n"
        )
        exp = (
            "f(rs: [{ desc: int, test: int, emit: int }], k: int) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < rs.len;\n"
            "    r = rs[i];\n"
            "    v1 = { desc: .acc, test: 1, emit: .acc + 2 };\n"
            "    v2 = match k {\n"
            "        0 -> { desc: 1, acc: .acc },\n"
            "        _ -> { desc: 0, acc: 0 },\n"
            "    };\n"
            "    v3 = {\n"
            "        { desc: acc } = r;\n"
            "        acc + v1.desc + v2.acc\n"
            "    };\n"
            "    if k == 1 {\n"
            "        { emit: .acc' } = r;\n"
            "    } else {\n"
            "        .acc' = .acc + v3;\n"
            "    }\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 1)
        self.assertEqual(st.dot_unpunned, 1)
        self.assertEqual(st.dot_reads, 3)
        self.assertEqual(st.dot_writes, 2)

    def test_66_initial_typed_with_colon_colon_not_mistaken_for_frame_boundary(self) -> None:
        src = (
            "f(n: int) -> int = loop i {\n"
            "    initial .acc: mod::MyInt = 0;\n"
            "    while i < n;\n"
            "    acc' = acc + i;\n"
            "}.acc;\n"
        )
        exp = (
            "f(n: int) -> int = loop i {\n"
            "    initial .acc: mod::MyInt = 0;\n"
            "    while i < n;\n"
            "    .acc' = .acc + i;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_reads, 1)
        self.assertEqual(st.dot_writes, 1)

    def test_67_preserve_struct_field_literals_and_shadowed_block_locals(self) -> None:
        src = (
            "struct Rec { acc: int, ok: bool }\n"
            "f(xs: [int]) -> Rec = loop i {\n"
            "    initial .acc = 0;\n"
            "    initial .ok = true;\n"
            "    while i < xs.len && ok;\n"
            "    lit = Rec(acc: 42, ok: false);\n"
            "    live = Rec(acc: acc + 1, ok: ok);\n"
            "    pun = Rec(acc:, ok:);\n"
            "    upd = lit with { acc = acc + 2, ok = !ok };\n"
            "    shadowed = {\n"
            "        acc = acc + 10;\n"
            "        ok = false;\n"
            "        Rec(acc: acc, ok: ok)\n"
            "    };\n"
            "    acc' = acc + live.acc + pun.acc + upd.acc + shadowed.acc;\n"
            "    ok' = ok && !shadowed.ok;\n"
            "};\n"
        )
        exp = (
            "struct Rec { acc: int, ok: bool }\n"
            "f(xs: [int]) -> Rec = loop i {\n"
            "    initial .acc = 0;\n"
            "    initial .ok = true;\n"
            "    while i < xs.len && .ok;\n"
            "    lit = Rec(acc: 42, ok: false);\n"
            "    live = Rec(acc: .acc + 1, ok: .ok);\n"
            "    pun = Rec(acc: .acc, ok: .ok);\n"
            "    upd = lit with { acc = .acc + 2, ok = !.ok };\n"
            "    shadowed = {\n"
            "        acc = .acc + 10;\n"
            "        ok = false;\n"
            "        Rec(acc: acc, ok: ok)\n"
            "    };\n"
            "    .acc' = .acc + live.acc + pun.acc + upd.acc + shadowed.acc;\n"
            "    .ok' = .ok && !shadowed.ok;\n"
            "};\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.dot_unpunned, 2)
        self.assertEqual(st.dot_reads, 8)
        self.assertEqual(st.dot_writes, 2)

    # --- Group 6: Hardened dry-run audit edge cases (agy59g) ---

    def test_68_nested_primed_tuple_unwrapped_in_if_match_for_block_and_lambda(self) -> None:
        src = (
            "f(c: bool, k: int, xs: [int]) -> int = loop i {\n"
            "    initial .a = 0;\n"
            "    initial .b = 1;\n"
            "    initial tmp = 2;\n"
            "    while i < 5;\n"
            "    (a', b') = (a + 1, b + 1);\n"
            "    if c {\n"
            "        (a', b') = (a + 2, b + 3);\n"
            "        (x, y) = (1, 2);\n"
            "        (tmp', z) = (tmp + x + y, 3);\n"
            "        _ = z;\n"
            "    } else {\n"
            "        (a', b') = (a + 4, b + 5);\n"
            "    };\n"
            "    match k {\n"
            "        0 -> {\n"
            "            (a', b') = (b, a);\n"
            "        },\n"
            "        _ -> {},\n"
            "    };\n"
            "    for v in xs {\n"
            "        (a', b') = (a + v, b + v);\n"
            "    };\n"
            "    blk = {\n"
            "        (a', b') = (a + 1, b + 1);\n"
            "        a\n"
            "    };\n"
            "    _ = blk;\n"
            "}.a;\n"
        )
        exp = (
            "f(c: bool, k: int, xs: [int]) -> int = loop i {\n"
            "    initial .a = 0;\n"
            "    initial .b = 1;\n"
            "    initial tmp = 2;\n"
            "    while i < 5;\n"
            "    (.a', .b') = (.a + 1, .b + 1);\n"
            "    if c {\n"
            "        .a', .b' = (.a + 2, .b + 3);\n"
            "        (x, y) = (1, 2);\n"
            "        (tmp', z) = (tmp + x + y, 3);\n"
            "        _ = z;\n"
            "    } else {\n"
            "        .a', .b' = (.a + 4, .b + 5);\n"
            "    }\n"
            "    match k {\n"
            "        0 -> {\n"
            "            .a', .b' = (.b, .a);\n"
            "        },\n"
            "        _ -> {},\n"
            "    };\n"
            "    for v in xs {\n"
            "        .a', .b' = (.a + v, .b + v);\n"
            "    }\n"
            "    blk = {\n"
            "        .a', .b' = (.a + 1, .b + 1);\n"
            "        .a\n"
            "    };\n"
            "    _ = blk;\n"
            "}.a;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 2)
        self.assertEqual(st.nested_tuple_unwrapped, 5)
        self.assertEqual(st.dot_writes, 12)

    def test_69_nested_primed_tuple_mixed_wild_local_trailing_comma_and_already_dotted(self) -> None:
        src = (
            "f(c: bool) -> int = loop i {\n"
            "    initial .a = 0;\n"
            "    initial .b = 1;\n"
            "    while i < 3;\n"
            "    if c {\n"
            "        (_, a') = (0, a + 1);\n"
            "        (a', _) = (a + 1, 0);\n"
            "        (a', loc) = (a + 1, 2);\n"
            "        (a', b',) = (a + loc, b + 1);\n"
            "        (.a', .b') = (.a + 1, .b + 1);\n"
            "        (a',) = (a + 1,);\n"
            "        (a', b'): (int, int) = (a + 1, b + 1);\n"
            "    };\n"
            "}.a;\n"
        )
        exp = (
            "f(c: bool) -> int = loop i {\n"
            "    initial .a = 0;\n"
            "    initial .b = 1;\n"
            "    while i < 3;\n"
            "    if c {\n"
            "        _, .a' = (0, .a + 1);\n"
            "        .a', _ = (.a + 1, 0);\n"
            "        .a', loc = (.a + 1, 2);\n"
            "        .a', .b' = (.a + loc, .b + 1);\n"
            "        .a', .b' = (.a + 1, .b + 1);\n"
            "        (.a',) = (.a + 1,);\n"
            "        (.a', .b'): (int, int) = (.a + 1, .b + 1);\n"
            "    }\n"
            "}.a;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 1)
        self.assertEqual(st.nested_tuple_unwrapped, 5)

    def test_70_nested_primed_tuple_after_nonbound_if_semi_strip_no_spurious_guard(self) -> None:
        src = (
            "f(c1: bool, c2: bool) -> int = loop i {\n"
            "    initial .a = 0;\n"
            "    initial .b = 1;\n"
            "    while i < 3;\n"
            "    if c1 {\n"
            "        if c2 {\n"
            "            g();\n"
            "        };\n"
            "        (a', b') = (a + 1, b + 2);\n"
            "    };\n"
            "}.a;\n"
        )
        exp = (
            "f(c1: bool, c2: bool) -> int = loop i {\n"
            "    initial .a = 0;\n"
            "    initial .b = 1;\n"
            "    while i < 3;\n"
            "    if c1 {\n"
            "        if c2 {\n"
            "            g();\n"
            "        }\n"
            "        .a', .b' = (.a + 1, .b + 2);\n"
            "    }\n"
            "}.a;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 2)
        self.assertEqual(st.nested_tuple_unwrapped, 1)
        self.assertEqual(st.continuation_guards, 0)

    def test_71_annotated_if_for_before_dot_mut_call_inserts_continuation_guard(self) -> None:
        src = (
            "f(c: bool, ys: [int]) -> [int] = loop i {\n"
            "    initial .xs: [int] = [];\n"
            "    while i < 2;\n"
            "    @likely if c {\n"
            "        xs*.push(1);\n"
            "    };\n"
            "    xs*.push(2);\n"
            "    @unroll(4) for k in ys {\n"
            "        xs*.push(k);\n"
            "    };\n"
            "    .xs*.push(3);\n"
            "    if c {\n"
            "        xs*.push(4);\n"
            "    };\n"
            "    xs*.push(5);\n"
            "}.xs;\n"
        )
        exp = (
            "f(c: bool, ys: [int]) -> [int] = loop i {\n"
            "    initial .xs: [int] = [];\n"
            "    while i < 2;\n"
            "    @likely if c {\n"
            "        .xs*.push(1);\n"
            "    }\n"
            "    _ = ();\n"
            "    .xs*.push(2);\n"
            "    @unroll(4) for k in ys {\n"
            "        .xs*.push(k);\n"
            "    }\n"
            "    _ = ();\n"
            "    .xs*.push(3);\n"
            "    if c {\n"
            "        .xs*.push(4);\n"
            "    }\n"
            "    .xs*.push(5);\n"
            "}.xs;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 3)
        self.assertEqual(st.continuation_guards, 2)
        self.assertEqual(st.dot_mut_calls, 5)

    def test_72_break_expr_and_contextual_kw_method_call_unpun(self) -> None:
        src = (
            "f(obj: Obj) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 5;\n"
            "    a = obj.emit(acc:);\n"
            "    b = obj.test(acc:);\n"
            "    c = obj.desc(acc:);\n"
            "    if a + b + c > 10 {\n"
            "        break acc;\n"
            "    };\n"
            "    acc' = acc + 1;\n"
            "}.acc;\n"
        )
        exp = (
            "f(obj: Obj) -> int = loop i {\n"
            "    initial .acc = 0;\n"
            "    while i < 5;\n"
            "    a = obj.emit(acc: .acc);\n"
            "    b = obj.test(acc: .acc);\n"
            "    c = obj.desc(acc: .acc);\n"
            "    if a + b + c > 10 {\n"
            "        break .acc;\n"
            "    }\n"
            "    .acc' = .acc + 1;\n"
            "}.acc;\n"
        )
        st = self.assertTransform(src, exp)
        self.assertEqual(st.semi_stripped, 1)
        self.assertEqual(st.dot_unpunned, 3)
        self.assertEqual(st.dot_reads, 2)
        self.assertEqual(st.dot_writes, 1)


if __name__ == "__main__":
    unittest.main(verbosity=2)
