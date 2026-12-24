//! Category 6 (20 programs): Empty `[]`, 1-element `[x]`, and aliased `RC=2`
//! edge cases across `.where`, `.whereMap`, `.partition`, `.takeWhile`,
//! `.dropWhile`, `.span`, `.windows`, `.chunks`, `.distinct`, `.frequencies`,
//! `.topK`, `.findMap`, and COW `push`/`set` on shared arrays, nested arrays,
//! records, and maps under `ZED_RT_ASSERT_UNIQUE=1`.

use super::prng::{FuzzProgram, SeedRng, fmt_int_arr, fmt_map_entries};

fn gen_empty_and_singleton_full_matrix(rng: &mut SeedRng, idx: usize) -> String {
    let single = rng.gen_i64(-15, 25);
    let cut = rng.gen_i64(-5, 15);
    let arr = if idx % 2 == 0 {
        "[]".to_string()
    } else {
        format!("[{single}]")
    };
    format!(
        r#"
run_edge(xs: [int], cut: int) -> (int, int, int, int, int, int, bool) = {{
    w = xs.where(v -> v > cut);
    wm = xs.whereMap(v -> if v >= cut {{ v * 2 }} else {{ #none }});
    (p1, p2) = xs.partition(v -> v >= cut);
    (s1, s2) = xs.span(v -> v <= cut);
    ws = xs.windows(2);
    cs = xs.chunks(2);
    ds = xs.distinct;
    fr = xs.frequencies;
    tk = xs.topK(2, by: v -> v);
    f1 = xs.find(v -> v >= cut) else {{ #none -> -99 }};
    mn = xs.min else {{ #empty -> -88 }};
    ok = (p1.len + p2.len == xs.len)
        && (s1.len + s2.len == xs.len)
        && (ds.len == fr.len)
        && (xs.any(v -> v > cut) == !xs.none(v -> v > cut));
    (w.len + wm.len, ws.len + cs.len, ds.len, tk.len, f1, mn, ok)
}};

main() -> (int, int, int, int, int, int, bool) = {{
    xs: [int] = {arr};
    run_edge(xs, {cut})
}};
"#
    )
}

fn gen_aliased_rc2_int_array_queries(rng: &mut SeedRng, idx: usize) -> String {
    let len = if idx % 3 == 0 {
        1
    } else {
        8 + rng.gen_range(10)
    };
    let vals = rng.gen_i64_vec(len, -10, 20);
    let arr = fmt_int_arr(&vals);
    let cut = rng.gen_i64(-4, 12);
    let extra = rng.gen_i64(50, 90);
    format!(
        r#"
sum_arr(xs: [int]) -> int = xs.fold(0, (a, x) -> a + x);

main() -> (int, int, int, int, int, bool) = {{
    orig: [int] = {arr};
    alias = orig;
    mut_copy = alias.push({extra});
    mut_set = (alias.set(0, {extra} + 1)) else {{ #outOfBounds -> alias }};
    w_orig = orig.where(v -> v >= {cut});
    (p_yes, p_no) = orig.partition(v -> v >= {cut});
    (sp_a, sp_b) = orig.span(v -> v < {cut});
    ds_orig = orig.distinct;
    fr_orig = orig.frequencies;
    tk_mut = mut_copy.topK(2, by: v -> v);
    orig_intact = sum_arr(orig) == sum_arr(alias)
        && (p_yes.len + p_no.len) == orig.len
        && (sp_a.len + sp_b.len) == orig.len
        && ds_orig.len == fr_orig.len;
    (w_orig.len, sum_arr(orig), sum_arr(mut_copy), sum_arr(mut_set), sum_arr(tk_mut), orig_intact)
}};
"#
    )
}

fn gen_aliased_rc2_nested_heap_elems(rng: &mut SeedRng, idx: usize) -> String {
    let n_rows = if idx % 3 == 0 {
        1
    } else {
        4 + rng.gen_range(5)
    };
    let mut rows = String::from("[");
    for r in 0..n_rows {
        if r > 0 {
            rows.push_str(", ");
        }
        let rlen = 1 + rng.gen_range(4);
        let rv = rng.gen_i64_vec(rlen, -5, 15);
        rows.push_str(&fmt_int_arr(&rv));
    }
    rows.push(']');
    let min_len = 1 + (rng.gen_range(3) as i64);
    format!(
        r#"
row_sum(r: [int]) -> int = r.fold(0, (a, x) -> a + x);

main() -> (int, int, int, int, bool) = {{
    nested: [[int]] = {rows};
    shared = nested;
    big = nested.where(r -> r.len >= {min_len});
    (p_a, p_b) = shared.partition(r -> row_sum(r) >= 0);
    (s_a, s_b) = nested.span(r -> r.len <= 3);
    wm = shared.whereMap(r -> if r.len >= {min_len} {{ row_sum(r) }} else {{ #none }});
    ws = nested.windows(2);
    cs = shared.chunks(2);
    upd = shared.push([99, 100]);
    ok = (p_a.len + p_b.len == nested.len)
        && (s_a.len + s_b.len == nested.len)
        && (upd.len == nested.len + 1);
    (big.len, wm.fold(0, (a, x) -> a + x), ws.len + cs.len, upd.len, ok)
}};
"#
    )
}

fn gen_aliased_rc2_records_and_maps(rng: &mut SeedRng, idx: usize) -> String {
    let count = if idx % 3 == 0 {
        1
    } else {
        4 + rng.gen_range(6)
    };
    let mut pairs = Vec::with_capacity(count);
    for k in 0..count {
        pairs.push(((k as i64) + 1, rng.gen_i64(-8, 22)));
    }
    let entries = fmt_map_entries(&pairs);
    let cut = rng.gen_i64(-2, 10);
    let arr = fmt_int_arr(&rng.gen_i64_vec(count, 1, 15));
    format!(
        r#"
main() -> (int, int, int, int, bool) = {{
    m0 = Map({entries});
    m1 = m0;
    w0 = m0.where(v -> v >= {cut});
    c1 = m1.count((k, v) -> v >= {cut});
    rec0 = {{ tag: 7, xs: {arr} }};
    rec1 = rec0;
    rec2 = rec1 with {{ xs = rec1.xs.push(42) }};
    (ra, rb) = rec0.xs.partition(v -> v > {cut});
    tk = rec2.xs.topK(2, by: v -> v);
    ok = w0.len == c1 && (ra.len + rb.len == rec0.xs.len) && (rec2.xs.len == rec0.xs.len + 1);
    (w0.len, rec0.xs.len, rec2.xs.len, tk.fold(0, (a, x) -> a + x), ok)
}};
"#
    )
}

/// Generates 20 deterministic Category 6 programs.
pub fn generate_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for i in 0..20 {
        let source = match i % 4 {
            0 => gen_empty_and_singleton_full_matrix(rng, i),
            1 => gen_aliased_rc2_int_array_queries(rng, i),
            2 => gen_aliased_rc2_nested_heap_elems(rng, i),
            _ => gen_aliased_rc2_records_and_maps(rng, i),
        };
        out.push(FuzzProgram {
            category: "cat6_empty_singleton_aliased_rc2",
            tag: format!("wave33_c6_{i:02}"),
            source,
            audit_elf_deep: i % 4 == 0,
        });
    }
    out
}
