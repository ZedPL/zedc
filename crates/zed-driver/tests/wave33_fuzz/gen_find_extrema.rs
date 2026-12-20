//! Category 2 (20 programs): `.find`, `.findLast`, `.findMap`, `.findKey`,
//! `.findEntry`, `.min`, `.max`, `.minBy`, `.maxBy`, `.topK` (`topK(k, by: ...)`
//! and natural `topK(k)`, `k=0`, `k=1`, `k > len`, tie-breaks, `#empty`/`#none`,
//! and `@cryptosafe` linear scans).

use super::prng::{FuzzProgram, SeedRng, fmt_int_arr};

fn gen_find_family(rng: &mut SeedRng, idx: usize) -> String {
    let len = match idx % 4 {
        0 => 0,
        1 => 1,
        2 => 6 + rng.gen_range(8),
        _ => 14 + rng.gen_range(14),
    };
    let vals = rng.gen_i64_vec(len, -10, 35);
    let arr = fmt_int_arr(&vals);
    let target = rng.gen_i64(-5, 30);
    format!(
        r#"
run_find(xs: [int], target: int) -> (int, int, int, int, int) = {{
    f1 = xs.find(v -> v >= target) else {{ #none -> -101 }};
    f2 = xs.findLast(v -> v >= target) else {{ #none -> -102 }};
    fk = xs.findKey(v -> v >= target) else {{ #none -> -103 }};
    fm = xs.findMap(v -> if v >= target {{ v * 3 + 7 }} else {{ #none }}) else {{ #none -> -104 }};
    (ek, ev) = xs.findEntry(v -> v >= target) else {{ #none -> (-1, -105) }};
    (f1, f2, fk, fm, ek + ev)
}};

main() -> (int, int, int, int, int) = {{
    xs: [int] = {arr};
    run_find(xs, {target})
}};
"#
    )
}

fn gen_extrema_and_ties(rng: &mut SeedRng, idx: usize) -> String {
    let len = match idx % 4 {
        0 => 0,
        1 => 1,
        2 => 5 + rng.gen_range(7),
        _ => 12 + rng.gen_range(12),
    };
    let vals = rng.gen_i64_vec(len, -30, 50);
    let arr = fmt_int_arr(&vals);
    let mod_k = rng.gen_i64(3, 9);
    let bias = rng.gen_i64(10, 80);
    format!(
        r#"
run_extrema(xs: [int]) -> (int, int, int, int, int, int) = {{
    lo = xs.min else {{ #empty -> -901 }};
    hi = xs.max else {{ #empty -> -902 }};
    mby = xs.minBy(v -> {bias} - v) else {{ #empty -> -903 }};
    xby = xs.maxBy(v -> {bias} - v) else {{ #empty -> -904 }};
    tie_min = xs.minBy(v -> (v * v) mod {mod_k}) else {{ #empty -> -905 }};
    tie_max = xs.maxBy(v -> (v * v) mod {mod_k}) else {{ #empty -> -906 }};
    (lo, hi, mby, xby, tie_min, tie_max)
}};

main() -> (int, int, int, int, int, int) = {{
    xs: [int] = {arr};
    run_extrema(xs)
}};
"#
    )
}

fn gen_topk_variants(rng: &mut SeedRng, idx: usize) -> String {
    let len = match idx % 4 {
        0 => 0,
        1 => 1,
        2 => 6 + rng.gen_range(8),
        _ => 16 + rng.gen_range(14),
    };
    let vals = rng.gen_i64_vec(len, -40, 60);
    let arr = fmt_int_arr(&vals);
    let k = match idx % 5 {
        0 => 0,
        1 => 1,
        2 => 3,
        3 => 5,
        _ => (len as i64) + 4,
    };
    let key_mul = rng.gen_i64(3, 19);
    format!(
        r#"
sum_arr(xs: [int]) -> int = xs.fold(0, (a, x) -> a + x);

run_topk(xs: [int], k: int) -> (int, int, int, int, int) = {{
    t_nat = xs.topK(k);
    t_by = xs.topK(k, by: v -> (v * {key_mul} + 5) mod 97);
    t_zero = xs.topK(0, by: v -> v);
    b_by = xs.bottomK(k, by: v -> v);
    (t_nat.len, sum_arr(t_nat), t_by.len, sum_arr(t_by), t_zero.len + sum_arr(b_by))
}};

main() -> (int, int, int, int, int) = {{
    xs: [int] = {arr};
    run_topk(xs, {k})
}};
"#
    )
}

fn gen_cryptosafe_and_chained_search(rng: &mut SeedRng, idx: usize) -> String {
    let len = if idx % 3 == 0 {
        1
    } else {
        8 + rng.gen_range(12)
    };
    let vals = rng.gen_i64_vec(len, 0, 40);
    let arr = fmt_int_arr(&vals);
    let target = rng.gen_i64(0, 42);
    let cut = rng.gen_i64(5, 25);
    format!(
        r#"
@cryptosafe
ct_find(xs: [int], t: int) -> int = xs.find(v -> v == t) else {{ #none -> -1 }};

@cryptosafe
ct_find_last(xs: [int], t: int) -> int = xs.findLast(v -> v == t) else {{ #none -> -2 }};

main() -> (int, int, int, int, int) = {{
    xs: [int] = {arr};
    c1 = ct_find(xs, {target});
    c2 = ct_find_last(xs, {target});
    filtered = xs.where(v -> v >= {cut});
    f_min = filtered.min else {{ #empty -> -50 }};
    f_max = filtered.max else {{ #empty -> -60 }};
    f_map = filtered.findMap((i, v) -> if (i mod 2) == 0 {{ v + i }} else {{ #none }}) else {{ #none -> -70 }};
    (c1, c2, f_min, f_max, f_map)
}};
"#
    )
}

/// Generates 20 deterministic Category 2 programs.
pub fn generate_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for i in 0..20 {
        let source = match i % 4 {
            0 => gen_find_family(rng, i),
            1 => gen_extrema_and_ties(rng, i),
            2 => gen_topk_variants(rng, i),
            _ => gen_cryptosafe_and_chained_search(rng, i),
        };
        out.push(FuzzProgram {
            category: "cat2_find_extrema_topk",
            tag: format!("wave33_c2_{i:02}"),
            source,
            audit_elf_deep: i % 4 == 0,
        });
    }
    out
}
