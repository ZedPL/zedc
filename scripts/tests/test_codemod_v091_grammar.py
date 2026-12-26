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

    def test_31_continuation_warning_vs_tuple_destructure(self) -> None:
        src_warn = "f(c: bool) -> () {\n    if c { g(); };\n    ()\n}\n"
        exp_warn = "f(c: bool) -> () {\n    if c { g(); }\n    ()\n}\n"
        st_w = self.assertTransform(src_warn, exp_warn)
        self.assertEqual(st_w.semi_stripped, 1)
        self.assertEqual(st_w.continuation_warnings, 1)

        src_destr = "f(c: bool) -> int {\n    if c { g(); };\n    (a, b) = pair();\n    a + b\n}\n"
        exp_destr = "f(c: bool) -> int {\n    if c { g(); }\n    (a, b) = pair();\n    a + b\n}\n"
        st_d = self.assertTransform(src_destr, exp_destr)
        self.assertEqual(st_d.semi_stripped, 1)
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


if __name__ == "__main__":
    unittest.main(verbosity=2)
