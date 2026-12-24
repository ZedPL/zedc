//! Category 4 (20 programs): `.windows(k)`, `.chunks(k)`, `.distinct`,
//! `.frequencies` (plus `.distinctBy`, `.pairs`, `.dedup`), testing empty,
//! 1-elem, `k=1`, `k=2`, `k=3`, `k > len`, duplicate-heavy arrays, and
//! verifying frequency counts sum to `len(xs)` and `distinct.len == frequencies.len`.

use super::prng::{FuzzProgram, SeedRng, fmt_int_arr};

fn gen_windows_chunks_case(rng: &mut SeedRng, idx: usize) -> String {
    let len = match idx % 4 {
        0 => 0,
        1 => 1,
        2 => 5 + rng.gen_range(6),
        _ => 12 + rng.gen_range(12),
    };
    let vals = rng.gen_i64_vec(len, -10, 30);
    let arr = fmt_int_arr(&vals);
    let k = match idx % 5 {
        0 => 1,
        1 => 2,
        2 => 3,
        3 => 4,
        _ => (len as i64) + 3,
    };
    format!(
        r#"
sum_nested(xss: [[int]]) -> int =
    xss.fold(0, (acc, row) -> acc + row.fold(0, (a, x) -> a + x));

main() -> (int, int, int, int, bool) = {{
    xs: [int] = {arr};
    ws = xs.windows({k});
    cs = xs.chunks({k});
    ps = xs.pairs;
    c_sum = sum_nested(cs);
    x_sum = xs.fold(0, (a, x) -> a + x);
    w_sum = sum_nested(ws);
    (ws.len, cs.len, ps.len, w_sum, c_sum == x_sum)
}};
"#
    )
}

fn gen_distinct_frequencies_case(rng: &mut SeedRng, idx: usize) -> String {
    let len = match idx % 4 {
        0 => 0,
        1 => 1,
        2 => 8 + rng.gen_range(8),
        _ => 18 + rng.gen_range(16),
    };
    // Small value domain to create heavy duplicates.
    let vals = rng.gen_i64_vec(len, -3, 5);
    let arr = fmt_int_arr(&vals);
    let mod_k = rng.gen_i64(2, 5);
    format!(
        r#"
main() -> (int, int, int, int, bool, bool) = {{
    xs: [int] = {arr};
    ds = xs.distinct;
    db = xs.distinctBy(v -> v mod {mod_k});
    dd = xs.dedup;
    fr = xs.frequencies;
    freq_sum = fr.fold(0, (acc, c) -> acc + c);
    ds_sum = ds.fold(0, (a, x) -> a + x);
    (ds.len, db.len, dd.len, ds_sum, freq_sum == xs.len, ds.len == fr.len)
}};
"#
    )
}

fn gen_windows_chunks_exact_and_distinct(rng: &mut SeedRng, idx: usize) -> String {
    let len = if idx % 3 == 0 {
        1
    } else {
        7 + rng.gen_range(12)
    };
    let vals = rng.gen_i64_vec(len, 0, 8);
    let arr = fmt_int_arr(&vals);
    let w_k = 2 + rng.gen_range(3);
    let c_k = 2 + rng.gen_range(4);
    format!(
        r#"
sum_nested(xss: [[int]]) -> int =
    xss.fold(0, (acc, row) -> acc + row.fold(0, (a, x) -> a + x));

main() -> (int, int, int, int, bool) = {{
    xs: [int] = {arr};
    ws = xs.windows({w_k});
    (ce, rem) = xs.chunksExact({c_k});
    ce_sum = sum_nested(ce) + rem.fold(0, (a, x) -> a + x);
    x_sum = xs.fold(0, (a, x) -> a + x);
    ds = xs.distinct;
    fr = xs.frequencies;
    (ws.len, ce.len, rem.len, ds.len, ce_sum == x_sum && ds.len == fr.len)
}};
"#
    )
}

fn gen_pipeline_where_windows_distinct(rng: &mut SeedRng, idx: usize) -> String {
    let len = 8 + rng.gen_range(14);
    let vals = rng.gen_i64_vec(len, -6, 12);
    let arr = fmt_int_arr(&vals);
    let cut = rng.gen_i64(-3, 5);
    let k = if idx % 2 == 0 { 2 } else { 3 };
    format!(
        r#"
main() -> (int, int, int, int, bool) = {{
    xs: [int] = {arr};
    kept = xs.where(v -> v >= {cut});
    ds = kept.distinct;
    fr = kept.frequencies;
    ws = ds.windows({k});
    cs = kept.chunks({k});
    freq_sum = fr.fold(0, (acc, c) -> acc + c);
    (kept.len, ds.len, ws.len, cs.len, freq_sum == kept.len && ds.len == fr.len)
}};
"#
    )
}

/// Generates 20 deterministic Category 4 programs.
pub fn generate_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for i in 0..20 {
        let source = match i % 4 {
            0 => gen_windows_chunks_case(rng, i),
            1 => gen_distinct_frequencies_case(rng, i),
            2 => gen_windows_chunks_exact_and_distinct(rng, i),
            _ => gen_pipeline_where_windows_distinct(rng, i),
        };
        out.push(FuzzProgram {
            category: "cat4_windows_chunks_distinct_freq",
            tag: format!("wave33_c4_{i:02}"),
            source,
            audit_elf_deep: i % 4 == 0,
        });
    }
    out
}
