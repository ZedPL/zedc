//! Category 1 (20 programs): `.where`, `.whereMap` (1-arg & 2-arg),
//! `for ... where match`, `.any`, `.all`, `.none`, `.count`, `@sequential` vs
//! parallel equivalence, and fallible predicates over arrays, ranges, and maps.

use super::prng::{FuzzProgram, SeedRng, fmt_int_arr, fmt_map_entries};

fn gen_array_where_wheremap(rng: &mut SeedRng, idx: usize) -> String {
    let len = match idx % 4 {
        0 => 0,
        1 => 1,
        2 => 5 + rng.gen_range(8),
        _ => 18 + rng.gen_range(16),
    };
    let vals = rng.gen_i64_vec(len, -25, 35);
    let arr = fmt_int_arr(&vals);
    let cut = rng.gen_i64(-10, 18);
    let div = rng.gen_i64(2, 6);
    let mult = rng.gen_i64(2, 5);
    format!(
        r#"
main() -> (int, int, int, int, int, bool, bool, bool) = {{
    xs: [int] = {arr};
    w1 = xs.where(v -> v > {cut});
    w2 = xs.where((i, v) -> (i mod 2) == 0 && (v mod {div}) == 0);
    wm1 = xs.whereMap(v -> if v > {cut} {{ v * {mult} + 1 }} else {{ #none }});
    wm2 = xs.whereMap((i, v) -> if v >= 0 {{ i * 3 + v }} else {{ #none }});
    s1 = wm1.fold(0, (a, x) -> a + x);
    s2 = wm2.foldr(0, (x, a) -> a + x);
    cnt = xs.count(v -> v > {cut});
    p_any = xs.any(v -> v > {cut});
    p_all = xs.all(v -> v > -100);
    p_none = xs.none(v -> v > 500);
    (w1.len, w2.len, cnt, s1, s2, p_any, p_all, p_none)
}};
"#
    )
}

fn gen_where_match_and_seq_equiv(rng: &mut SeedRng, idx: usize) -> String {
    let len = match idx % 3 {
        0 => 0,
        1 => 1,
        _ => 8 + rng.gen_range(12),
    };
    let mut items = String::from("[");
    for i in 0..len {
        if i > 0 {
            items.push_str(", ");
        }
        let v = rng.gen_i64(-8, 30);
        match (i + idx) % 3 {
            0 => items.push_str(&format!("#ok({v})")),
            1 => items.push_str(&format!("#skip({v})")),
            _ => items.push_str(&format!("#boost({v})")),
        }
    }
    items.push(']');
    let lo = rng.gen_i64(-2, 12);
    let nums = rng.gen_i64_vec(len, -12, 28);
    let arr = fmt_int_arr(&nums);
    format!(
        r#"
main() -> (int, int, bool, bool, bool, bool) = {{
    tagged: [#ok(int) | #skip(int) | #boost(int)] = {items};
    picked = for e in tagged where match {{
        #ok(v) where v > {lo} -> v * 2,
        #boost(v) where v >= 0 -> v + 10
    }};
    p_sum = picked.fold(0, (a, x) -> a + x);
    xs: [int] = {arr};
    a_par = xs.any(v -> v > {lo});
    a_seq = @sequential xs.any(v -> v > {lo});
    b_par = xs.all(v -> v > -50);
    b_seq = @sequential xs.all(v -> v > -50);
    c_par = xs.none(v -> v > 999);
    c_seq = @sequential xs.none(v -> v > 999);
    cnt_eq = xs.count(v -> v > {lo}) == xs.where(v -> v > {lo}).len;
    (picked.len, p_sum, a_par == a_seq, b_par == b_seq, c_par == c_seq, cnt_eq)
}};
"#
    )
}

fn gen_map_where_and_quantifiers(rng: &mut SeedRng, idx: usize) -> String {
    let count = match idx % 3 {
        0 => 1,
        1 => 4 + rng.gen_range(5),
        _ => 10 + rng.gen_range(8),
    };
    let mut pairs = Vec::with_capacity(count);
    for k in 0..count {
        pairs.push(((k as i64) + 1, rng.gen_i64(-10, 25)));
    }
    let entries = fmt_map_entries(&pairs);
    let cut = rng.gen_i64(-3, 12);
    format!(
        r#"
main() -> (int, int, bool, bool, bool, int) = {{
    m = Map({entries});
    kept = m.where((k, v) -> v > {cut} || (k mod 2) == 0);
    m_any = m.any((k, v) -> k + v > {cut});
    m_all = m.all((k, v) -> k >= 1 && v >= -100);
    m_none = m.none((k, v) -> v > 500);
    m_cnt = m.count((k, v) -> v >= {cut});
    wm = m.whereMap((k, v) -> if v > {cut} {{ k * 10 + v }} else {{ #none }});
    (kept.len, m_cnt, m_any, m_all, m_none, wm.len)
}};
"#
    )
}

fn gen_range_and_fallible_where(rng: &mut SeedRng, idx: usize) -> String {
    let hi = match idx % 4 {
        0 => 0,
        1 => 1,
        2 => 10 + rng.gen_range(15),
        _ => 25 + rng.gen_range(25),
    };
    let div = 2 + rng.gen_range(5);
    let boom = rng.gen_i64(0, (hi as i64) + 5);
    let cut = rng.gen_i64(0, (hi as i64).max(1));
    format!(
        r#"
pred_fallible(v: int) -> bool | #bad =
    if v == {boom} {{ #bad }} else {{ (v mod {div}) == 0 }};

main() -> (int, int, bool, bool, bool, int) = {{
    r = 0..<{hi};
    r_cnt = r.count(v -> (v mod {div}) == 0);
    r_sum = r.where(v -> (v mod {div}) == 0).fold(0, (a, x) -> a + x);
    r_any = r.any(v -> v >= {cut});
    r_all = r.all(v -> v >= 0);
    r_none = r.none(v -> v < 0);
    f_res = (r.where(v -> pred_fallible(v)).len) else {{ #bad -> -77 }};
    (r_cnt, r_sum, r_any, r_all, r_none, f_res)
}};
"#
    )
}

/// Generates 20 deterministic Category 1 programs.
pub fn generate_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for i in 0..20 {
        let source = match i % 4 {
            0 => gen_array_where_wheremap(rng, i),
            1 => gen_where_match_and_seq_equiv(rng, i),
            2 => gen_map_where_and_quantifiers(rng, i),
            _ => gen_range_and_fallible_where(rng, i),
        };
        out.push(FuzzProgram {
            category: "cat1_where_quantifiers",
            tag: format!("wave33_c1_{i:02}"),
            source,
            audit_elf_deep: i % 4 == 0,
        });
    }
    out
}
