//! Cat 3 & Cat 4 generators for Wave 37 `leaf_inline` `ValueRepr` boundary fuzzer:
//! - Cat 3: `int | #none` & multi-variant scalar+atom union returns (`NichedI64` / `Mixed`),
//!   refined `int[0..=1000]` domains, and nested `else` chains.
//! - Cat 4: `Apply` / `Gamma` boundaries (`if`/`else`, `match`) with divergent `ValueRepr`
//!   branches, `ElseHandle` inside `Gamma`, and `leaf_inline_restitute` guard edges.

use super::prng::{FuzzProgram, SeedRng, fmt_int_arr};

/// Cat 3: 20 programs exercising `int | #none`, `int | #none | #overflow`, `f64 | #nanErr`,
/// and refined scalar domains across `leaf_inline` boundaries.
pub fn generate_int_none_scalar_union_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20usize {
        let x = rng.range_i64(-40, 80);
        let y = rng.range_i64(1, 25);
        let arr_len = rng.range_usize(2, 6);
        let arr = fmt_int_arr(&rng.int_vec(arr_len, -25, 25));
        let tag = format!("w37_cat3_int_none_{idx:02}");
        let source = match idx % 4 {
            0 => gen_int_none_chain(x, y, &arr),
            1 => gen_int_multi_atom_refined(x.clamp(0, 500), y),
            2 => gen_f64_bool_union_leaves(x, y),
            _ => gen_int_none_and_str_err_combo(rng, x, y),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat3_int_none_scalar_unions",
            source,
            min_inlines: 2,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_int_none_chain(x: i64, y: i64, arr: &str) -> String {
    format!(
        r#"
safe_at(xs: Vec(int), i: int) -> int | #none =
    xs[i] else _ -> #none;

clamp_opt(v: int | #none, lo: int, hi: int) -> int | #none = match v {{
    #none -> #none,
    n -> if n < lo {{ lo }} else if n > hi {{ hi }} else {{ n }}
}};

unwrap_add(a: int | #none, b: int | #none) -> int =
    (a else #none -> -3) + (b else #none -> 7);

main() -> int = {{
    xs = {arr};
    a = clamp_opt(safe_at(xs, 0), -10, 20);
    b = clamp_opt(safe_at(xs, {x}), -10, 20);
    c = clamp_opt(safe_at(xs, 1), -5, {y});
    unwrap_add(a, b) + (c else _ -> 11)
}};
"#
    )
}

fn gen_int_multi_atom_refined(x: i64, y: i64) -> String {
    format!(
        r#"
checked_step(n: int[0..=1000], d: int[1..=50]) -> int | #none | #overflow =
    if n == 0 {{
        #none
    }} else if n * d > 4000 {{
        #overflow
    }} else {{
        (n * d) + (n mod d)
    }};

fold_opt(r: int | #none | #overflow, fb: int) -> int =
    r else #none -> fb, #overflow -> fb * 2;

main() -> int = {{
    r1 = fold_opt(checked_step({x}, {y}), 13);
    r2 = fold_opt(checked_step(0, {y}), 17);
    r3 = fold_opt(checked_step(500, 12), 19);
    r1 + r2 + r3
}};
"#
    )
}

fn gen_f64_bool_union_leaves(x: i64, y: i64) -> String {
    format!(
        r#"
safe_scale(v: f64, k: f64) -> f64 | #nanErr =
    if k == 0.0 {{ #nanErr }} else {{ (v + 1.5) * k }};

flag_or_miss(a: int, b: int) -> bool | #missing =
    if a == b {{ #missing }} else {{ a > b }};

to_score(f: f64 | #nanErr, b: bool | #missing) -> int = {{
    fv = f else #nanErr -> 2.0;
    bv = b else #missing -> false;
    base = if fv > 10.0 {{ 100 }} else {{ 10 }};
    if bv {{ base + 7 }} else {{ base - 3 }}
}};

main() -> int = {{
    f1 = safe_scale({x}.0, {y}.0);
    f2 = safe_scale({x}.0, 0.0);
    b1 = flag_or_miss({x}, {y});
    b2 = flag_or_miss({y}, {y});
    to_score(f1, b1) + to_score(f2, b2)
}};
"#
    )
}

fn gen_int_none_and_str_err_combo(rng: &mut SeedRng, x: i64, y: i64) -> String {
    let s1 = rng.ascii_word_range(3, 8);
    let s2 = rng.ascii_word_range(3, 8);
    format!(
        r#"
opt_int(n: int) -> int | #none =
    if n mod 4 == 0 {{ #none }} else {{ n * 2 + 1 }};

opt_str(n: int, s: Utf8String) -> Utf8String | #err =
    if n < 0 {{ #err }} else {{ s ++ ":{s1}" }};

combine_unions(a: int | #none, b: Utf8String | #err) -> int = {{
    iv = a else #none -> -9;
    sv = b else #err -> "{s2}";
    iv + len(sv) * 3
}};

main() -> int = {{
    r1 = combine_unions(opt_int({x}), opt_str({x}, "{s1}"));
    r2 = combine_unions(opt_int({y} * 4), opt_str(-5, "{s2}"));
    r3 = combine_unions(opt_int({y} + 1), opt_str({y}, "{s2}"));
    r1 + r2 + r3
}};
"#
    )
}

/// Cat 4: 20 programs exercising `Apply` / `Gamma` boundaries, divergent `ValueRepr` merges,
/// `ElseHandle` inside `Gamma`, and `leaf_inline_restitute` guard edges.
pub fn generate_apply_gamma_boundary_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20usize {
        let a = rng.range_i64(-30, 30);
        let b = rng.range_i64(1, 20);
        let s1 = rng.ascii_word_range(3, 9);
        let s2 = rng.ascii_word_range(3, 9);
        let arr_len = rng.range_usize(2, 6);
        let arr = fmt_int_arr(&rng.int_vec(arr_len, -20, 20));
        let tag = format!("w37_cat4_apply_gamma_{idx:02}");
        let source = match idx % 4 {
            0 => gen_gamma_divergent_repr_merge(a, b, &s1, &s2),
            1 => gen_leaf_with_inner_gamma_as_guard(a, b, &s1, &arr),
            2 => gen_gamma_else_restitute_leaf(a, b, &arr),
            _ => gen_nested_match_apply_mixed(a, b, &s1, &s2, &arr),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat4_apply_gamma_boundaries",
            source,
            min_inlines: 2,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_gamma_divergent_repr_merge(a: i64, b: i64, s1: &str, s2: &str) -> String {
    format!(
        r#"
leaf_int(n: int) -> int = if n > 0 {{ n * 3 + 1 }} else {{ 1 - n }};

leaf_str(s: Utf8String) -> Utf8String = if len(s) > 3 {{ s ++ "!" }} else {{ s ++ "{s1}" }};

eval_mixed(v: int | Utf8String | #none) -> int = match v {{
    #none -> 0,
    rest -> if rest is int {{ rest }} else {{ len(rest) * 4 }}
}};

main() -> int = {{
    m1: int | Utf8String | #none = if {a} > 0 {{
        leaf_int({a})
    }} else if {b} mod 2 == 0 {{
        leaf_str("{s2}")
    }} else {{
        #none
    }};
    m2: int | Utf8String | #none = if {a} <= 0 {{
        leaf_int({b})
    }} else {{
        leaf_str("{s1}")
    }};
    eval_mixed(m1) + eval_mixed(m2)
}};
"#
    )
}

fn gen_leaf_with_inner_gamma_as_guard(a: i64, b: i64, s1: &str, arr: &str) -> String {
    format!(
        r#"
classify_idx(xs: Vec(int), i: int) -> int | #none =
    if i < 0 || i >= len(xs) {{ #none }} else {{ xs[i] else _ -> #none }};

is_hot(v: int | #none, thresh: int) -> bool = match v {{
    #none -> false,
    n -> n >= thresh
}};

main() -> int = {{
    xs = {arr};
    g1 = if is_hot(classify_idx(xs, 0), {a}) {{
        "{s1}" ++ "-hot"
    }} else {{
        "{s1}"
    }};
    g2 = if is_hot(classify_idx(xs, 99), {b}) {{ 100 }} else {{ -5 }};
    len(g1) * 5 + g2 + len(xs)
}};
"#
    )
}

fn gen_gamma_else_restitute_leaf(a: i64, b: i64, arr: &str) -> String {
    format!(
        r#"
try_update(xs: Vec(int), idx: int, val: int) -> Vec(int) | #outOfBounds =
    if idx < 0 || idx >= len(xs) {{
        #outOfBounds
    }} else {{
        xs.set(idx, val) else _ -> xs
    }};

mix_val(x: int, y: int) -> int = x * 3 + y;

read_sum(xs: Vec(int)) -> int =
    (xs[0] else _ -> 0) + (xs[1] else _ -> 0) + len(xs);

main() -> int = {{
    v0 = {arr};
    v1 = if {a} mod 2 == 0 {{
        try_update(v0, 0, mix_val({a}, {b})) else #outOfBounds -> v0
    }} else {{
        try_update(v0, 99, mix_val({b}, {a})) else _ -> v0
    }};
    v2 = try_update(v1, 1, mix_val({b}, 3)) else _ -> v1;
    read_sum(v2)
}};
"#
    )
}

fn gen_nested_match_apply_mixed(a: i64, b: i64, s1: &str, s2: &str, arr: &str) -> String {
    format!(
        r#"
pick_union(k: int, s: Utf8String) -> int | Utf8String | #none | #skip =
    if k mod 4 == 0 {{
        #none
    }} else if k mod 4 == 1 {{
        k * 7
    }} else if k mod 4 == 2 {{
        s ++ "-m"
    }} else {{
        #skip
    }};

summarize(u: int | Utf8String | #none | #skip) -> int = match u {{
    #none -> -1,
    #skip -> -3,
    rest -> if rest is int {{ rest }} else {{ len(rest) * 2 }}
}};

vec_bias(xs: Vec(int), k: int) -> int = (xs[k mod 2] else _ -> 0) + len(xs);

main() -> int = {{
    xs = {arr};
    u0 = pick_union({a}, "{s1}");
    u1 = pick_union({a} + 1, "{s2}");
    u2 = pick_union({b} + 2, "{s1}");
    u3 = pick_union({b} + 3, "{s2}");
    summarize(u0) + summarize(u1) + summarize(u2) + summarize(u3) + vec_bias(xs, {a})
}};
"#
    )
}
