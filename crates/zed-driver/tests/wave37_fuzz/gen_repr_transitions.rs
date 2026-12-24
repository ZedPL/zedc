//! Cat 1 & Cat 2 generators for Wave 37 `leaf_inline` `ValueRepr` boundary fuzzer:
//! - Cat 1: `Mixed` / `UnboxedScalar` / `HeapRc` polymorphic and narrowing leaf calls.
//! - Cat 2: `NichedPtr` (`Utf8String | #err`, `Vec(int) | #none`, multi-atom niches)
//!   union-returning small leaves with `else` handlers and aliased `RC >= 2` values.

use super::prng::{FuzzProgram, SeedRng, fmt_int_arr, fmt_str_arr};

/// Cat 1: 20 programs exercising polymorphic / unannotated small leaves and union-typed
/// leaves called across `UnboxedScalar`, `HeapRc`, and `Mixed` boundaries.
pub fn generate_mixed_scalar_heaprc_poly_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20usize {
        let a = rng.range_i64(-50, 50);
        let b = rng.range_i64(1, 30);
        let s1 = rng.ascii_word_range(3, 10);
        let s2 = rng.ascii_word_range(4, 12);
        let arr_len = rng.range_usize(2, 6);
        let arr = fmt_int_arr(&rng.int_vec(arr_len, -20, 20));
        let tag = format!("w37_cat1_poly_repr_{idx:02}");
        let source = match idx % 4 {
            0 => gen_poly_id_pick_three_reprs(a, b, &s1, &s2, &arr),
            1 => gen_mixed_param_narrow_callsites(a, b, &s1, &s2),
            2 => gen_poly_pair_heap_and_scalar(a, b, &s1, &s2, &arr),
            _ => gen_aliased_heaprc_through_poly_leaf(a, b, &s1, &s2, &arr),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat1_mixed_scalar_heaprc_poly",
            source,
            min_inlines: 2,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_poly_id_pick_three_reprs(a: i64, b: i64, s1: &str, s2: &str, arr: &str) -> String {
    format!(
        r#"
poly_id(x: int | Utf8String | #none) -> int | Utf8String | #none = x;

poly_pick(flag: bool, x: int | Utf8String | #none, y: int | Utf8String | #none) -> int | Utf8String | #none =
    if flag {{ x }} else {{ y }};

vec_id(xs: Vec(int)) -> Vec(int) = xs;

score_mixed(v: int | Utf8String | #none) -> int = match v {{
    #none -> -7,
    rest -> if rest is int {{ rest * 2 + 1 }} else {{ len(rest) * 3 }}
}};

main() -> int = {{
    u_int = score_mixed(poly_id({a})) + score_mixed(poly_pick({a} > 0, {b}, -{b}));
    h_str = poly_pick({b} mod 2 == 0, "{s1}" ++ "{s2}", "{s2}" ++ "-tail");
    h_vec = vec_id({arr});
    m_val = poly_pick({a} mod 2 == 0, "{s1}", #none);
    m_int = poly_id({b});
    v0 = h_vec[0] else _ -> 0;
    u_int + score_mixed(h_str) + v0 + len(h_vec) + score_mixed(m_val) + score_mixed(m_int)
}};
"#
    )
}

fn gen_mixed_param_narrow_callsites(a: i64, b: i64, s1: &str, s2: &str) -> String {
    format!(
        r#"
narrow_mixed(x: int | Utf8String | #none, bias: int) -> int = match x {{
    #none -> bias - 5,
    rest -> if rest is int {{ rest * 3 - bias }} else {{ len(rest) + bias }}
}};

promote_to_mixed(flag: bool, n: int, s: Utf8String) -> int | Utf8String | #none =
    if flag {{ n + 1 }} else if len(s) > 4 {{ s ++ "!" }} else {{ #none }};

main() -> int = {{
    r1 = narrow_mixed({a}, {b});
    r2 = narrow_mixed("{s1}" ++ "{s2}", {b});
    r3 = narrow_mixed(#none, {b});
    m1 = promote_to_mixed({a} >= 0, {a}, "{s1}");
    m2 = promote_to_mixed({a} < 0, {b}, "{s2}");
    r1 + r2 + r3 + narrow_mixed(m1, 2) + narrow_mixed(m2, 3)
}};
"#
    )
}

fn gen_poly_pair_heap_and_scalar(a: i64, b: i64, s1: &str, s2: &str, arr: &str) -> String {
    format!(
        r#"
choose_first(x: int | Utf8String, _y: int | Utf8String) -> int | Utf8String = x;

choose_second(_x: int | Utf8String, y: int | Utf8String) -> int | Utf8String = y;

score_pair(v: int | Utf8String) -> int =
    if v is int {{ v * 5 - 3 }} else {{ len(v) * 4 + 1 }};

vec_second(_x: int, ys: Vec(int)) -> Vec(int) = ys;

main() -> int = {{
    n1 = score_pair(choose_first({a}, "{s1}"));
    s_out = score_pair(choose_second({b}, "{s2}" ++ "_ok"));
    v_out = {arr};
    v_alt = vec_second({a}, v_out.push({b}));
    v_last = v_alt[len(v_alt) - 1] else _ -> 0;
    n1 + s_out + len(v_alt) + v_last
}};
"#
    )
}

fn gen_aliased_heaprc_through_poly_leaf(a: i64, b: i64, s1: &str, s2: &str, arr: &str) -> String {
    format!(
        r#"
pass_str(s: Utf8String) -> Utf8String = s;

pick_str(flag: bool, a: Utf8String, b: Utf8String) -> Utf8String =
    if flag {{ pass_str(a) }} else {{ pass_str(b) }};

pick_vec(flag: bool, a: Vec(int), b: Vec(int)) -> Vec(int) =
    if flag {{ a }} else {{ b }};

inspect_vec(xs: Vec(int), idx: int) -> int = (xs[idx] else _ -> -1) + len(xs);

main() -> int = {{
    orig_s = "{s1}" ++ "_" ++ "{s2}";
    s_a = pick_str({a} >= 0, orig_s, "{s2}");
    s_b = pick_str({a} < 0, orig_s, "{s1}");
    orig_v = {arr};
    v_a = pick_vec({b} mod 2 == 0, orig_v, orig_v.push({a}));
    v_b = pick_vec({b} mod 2 != 0, orig_v, orig_v.push({b}));
    len(orig_s) + len(s_a) + len(s_b) + inspect_vec(v_a, 0) + inspect_vec(v_b, 1)
}};
"#
    )
}

/// Cat 2: 20 programs exercising `NichedPtr` (`Utf8String | #err`, multi-atom string/vec
/// niches, and `HeapRc -> NichedPtr -> HeapRc` round-trips) across `leaf_inline`.
pub fn generate_niched_ptr_union_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20usize {
        let k = rng.range_i64(-15, 25);
        let s1 = rng.ascii_word_range(3, 9);
        let s2 = rng.ascii_word_range(4, 11);
        let arr_len = rng.range_usize(2, 6);
        let arr = fmt_int_arr(&rng.int_vec(arr_len, -30, 30));
        let words = fmt_str_arr(&[
            rng.ascii_word_range(2, 6),
            rng.ascii_word_range(3, 7),
            rng.ascii_word_range(2, 8),
        ]);
        let tag = format!("w37_cat2_niched_ptr_{idx:02}");
        let source = match idx % 4 {
            0 => gen_str_err_niched_leaf(k, &s1, &s2),
            1 => gen_multi_atom_str_niched_leaf(k, &s1, &s2, &words),
            2 => gen_vec_none_oob_niched_leaf(k, &arr),
            _ => gen_aliased_niched_ptr_roundtrip(k, &s1, &s2, &arr),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat2_niched_ptr_str_err_unions",
            source,
            min_inlines: 2,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_str_err_niched_leaf(k: i64, s1: &str, s2: &str) -> String {
    format!(
        r#"
check_str(flag: bool, s: Utf8String) -> Utf8String | #err =
    if flag {{ s ++ "-ok" }} else {{ #err }};

unwrap_str(v: Utf8String | #err, fallback: Utf8String) -> Utf8String =
    v else #err -> fallback;

str_score(v: Utf8String | #err) -> int = match v {{
    #err -> -11,
    s -> len(s) * 2
}};

main() -> int = {{
    a = check_str({k} >= 0, "{s1}");
    b = check_str({k} < 0, "{s2}");
    u1 = unwrap_str(a, "{s2}");
    u2 = unwrap_str(b, "{s1}");
    str_score(a) + str_score(b) + len(u1) + len(u2)
}};
"#
    )
}

fn gen_multi_atom_str_niched_leaf(k: i64, s1: &str, s2: &str, words: &str) -> String {
    format!(
        r#"
fetch_word(xs: Vec(Utf8String), idx: int) -> Utf8String | #err | #empty | #oob =
    if len(xs) == 0 {{
        #empty
    }} else if idx < 0 || idx >= len(xs) {{
        #oob
    }} else {{
        w = xs[idx] else _ -> "";
        if len(w) == 0 {{ #err }} else {{ w ++ ":{s1}" }}
    }};

norm_word(r: Utf8String | #err | #empty | #oob) -> Utf8String =
    r else #empty -> "E", #oob -> "O", #err -> "X";

main() -> int = {{
    ws = {words};
    r0 = norm_word(fetch_word(ws, 0));
    r1 = norm_word(fetch_word(ws, {k}));
    r2 = norm_word(fetch_word([], 0));
    r3 = fetch_word(ws, 1) else _ -> "{s2}";
    len(r0) * 3 + len(r1) * 5 + len(r2) * 7 + len(r3)
}};
"#
    )
}

fn gen_vec_none_oob_niched_leaf(k: i64, arr: &str) -> String {
    format!(
        r#"
maybe_push(xs: Vec(int), v: int) -> Vec(int) | #none | #oob =
    if v < -100 {{
        #oob
    }} else if v == 0 {{
        #none
    }} else {{
        xs.push(v)
    }};

vec_head_or(r: Vec(int) | #none | #oob, fb: int) -> int = match r {{
    #none -> fb + 1,
    #oob -> fb,
    v -> (v[0] else _ -> fb) + len(v)
}};

main() -> int = {{
    base = {arr};
    a = maybe_push(base, {k});
    b = maybe_push(base, 0);
    c = maybe_push(base, -200);
    vec_head_or(a, 5) + vec_head_or(b, 9) + vec_head_or(c, 13) + len(base)
}};
"#
    )
}

fn gen_aliased_niched_ptr_roundtrip(k: i64, s1: &str, s2: &str, arr: &str) -> String {
    format!(
        r#"
guard_str(s: Utf8String, mode: int) -> Utf8String | #err =
    if mode mod 3 == 0 {{ #err }} else {{ s ++ "!" }};

retag_str(r: Utf8String | #err, alt: Utf8String) -> Utf8String | #err = match r {{
    #err -> if len(alt) > 2 {{ alt }} else {{ #err }},
    s -> s ++ ":{s2}"
}};

guard_vec(xs: Vec(int), idx: int, val: int) -> Vec(int) | #none =
    if idx < 0 {{ #none }} else {{ xs.set(idx, val) else _ -> xs }};

main() -> int = {{
    shared_s = "{s1}" ++ "_" ++ "{s2}";
    s_a = retag_str(guard_str(shared_s, {k}), shared_s) else #err -> "fb";
    s_b = retag_str(guard_str(shared_s, {k} + 1), "x") else #err -> shared_s;
    shared_v: Vec(int) = {arr};
    v_a = guard_vec(shared_v, 0, {k} * 2) else #none -> shared_v;
    v_b = guard_vec(shared_v, -1, {k}) else #none -> shared_v.push({k});
    len(shared_s) + len(s_a) + len(s_b) + (v_a[0] else _ -> 0) + len(v_b) + len(shared_v)
}};
"#
    )
}
