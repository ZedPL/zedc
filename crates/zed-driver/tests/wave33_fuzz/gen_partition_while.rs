//! Category 3 (20 programs): `.partition` (1-arg & 2-arg `(i, v)`),
//! `.takeWhile`, `.dropWhile`, `.span` (prefix/suffix equivalence, length & sum
//! conservation across empty, 1-elem, all-true, all-false, mixed arrays & ranges).

use super::prng::{FuzzProgram, SeedRng, fmt_int_arr};

fn gen_partition_conservation(rng: &mut SeedRng, idx: usize) -> String {
    let len = match idx % 4 {
        0 => 0,
        1 => 1,
        2 => 7 + rng.gen_range(8),
        _ => 16 + rng.gen_range(16),
    };
    let vals = rng.gen_i64_vec(len, -20, 40);
    let arr = fmt_int_arr(&vals);
    let cut = rng.gen_i64(-5, 25);
    let div = rng.gen_i64(2, 5);
    format!(
        r#"
sum_arr(xs: [int]) -> int = xs.fold(0, (a, x) -> a + x);

main() -> (int, int, bool, bool, int, int) = {{
    xs: [int] = {arr};
    (yes1, no1) = xs.partition(v -> v >= {cut});
    (yes2, no2) = xs.partition((i, v) -> (i mod 2) == 0 && (v mod {div}) == 0);
    len_ok = (yes1.len + no1.len) == xs.len && (yes2.len + no2.len) == xs.len;
    sum_ok = (sum_arr(yes1) + sum_arr(no1)) == sum_arr(xs);
    (yes1.len, no1.len, len_ok, sum_ok, sum_arr(yes2), sum_arr(no2))
}};
"#
    )
}

fn gen_take_drop_span_equiv(rng: &mut SeedRng, idx: usize) -> String {
    let len = match idx % 4 {
        0 => 0,
        1 => 1,
        2 => 6 + rng.gen_range(9),
        _ => 15 + rng.gen_range(15),
    };
    let mut vals = Vec::with_capacity(len);
    for i in 0..len {
        let v = match idx % 3 {
            0 => rng.gen_i64(0, 10),
            1 => rng.gen_i64(20, 50),
            _ => {
                if i < len / 2 {
                    rng.gen_i64(0, 12)
                } else {
                    rng.gen_i64(-10, 35)
                }
            }
        };
        vals.push(v);
    }
    let arr = fmt_int_arr(&vals);
    let limit = rng.gen_i64(8, 22);
    format!(
        r#"
sum_arr(xs: [int]) -> int = xs.fold(0, (a, x) -> a + x);

main() -> (int, int, bool, bool, int, int) = {{
    xs: [int] = {arr};
    tw = xs.takeWhile(v -> v < {limit});
    dw = xs.dropWhile(v -> v < {limit});
    (sp_pre, sp_rest) = xs.span(v -> v < {limit});
    len_eq = tw.len == sp_pre.len && dw.len == sp_rest.len && (tw.len + dw.len) == xs.len;
    sum_eq = sum_arr(tw) == sum_arr(sp_pre)
        && sum_arr(dw) == sum_arr(sp_rest)
        && (sum_arr(tw) + sum_arr(dw)) == sum_arr(xs);
    (tw.len, dw.len, len_eq, sum_eq, sum_arr(sp_pre), sum_arr(sp_rest))
}};
"#
    )
}

fn gen_indexed_while_and_range_span(rng: &mut SeedRng, idx: usize) -> String {
    let hi = match idx % 4 {
        0 => 0,
        1 => 1,
        2 => 8 + rng.gen_range(10),
        _ => 20 + rng.gen_range(20),
    };
    let k_cut = rng.gen_i64(0, (hi as i64) + 3);
    let len = if idx % 3 == 0 {
        0
    } else {
        6 + rng.gen_range(10)
    };
    let vals = rng.gen_i64_vec(len, 0, 25);
    let arr = fmt_int_arr(&vals);
    format!(
        r#"
sum_arr(xs: [int]) -> int = xs.fold(0, (a, x) -> a + x);

main() -> (int, int, int, int, bool) = {{
    r = 0..<{hi};
    rtw = r.takeWhile(v -> v < {k_cut});
    rdw = r.dropWhile(v -> v < {k_cut});
    (rsp1, rsp2) = r.span(v -> v < {k_cut});
    xs: [int] = {arr};
    itw = xs.takeWhile((i, v) -> i < 4 && v < 22);
    idw = xs.dropWhile((i, v) -> i < 4 && v < 22);
    (isp1, isp2) = xs.span((i, v) -> i < 4 && v < 22);
    ok = rtw.len == rsp1.len && rdw.len == rsp2.len && itw.len == isp1.len && idw.len == isp2.len;
    (sum_arr(rtw), sum_arr(rdw), sum_arr(itw), sum_arr(idw), ok)
}};
"#
    )
}

fn gen_chained_partition_and_span(rng: &mut SeedRng, idx: usize) -> String {
    let len = if idx % 3 == 0 {
        1
    } else {
        10 + rng.gen_range(14)
    };
    let vals = rng.gen_i64_vec(len, -15, 35);
    let arr = fmt_int_arr(&vals);
    let cut1 = rng.gen_i64(-2, 15);
    let cut2 = rng.gen_i64(5, 25);
    format!(
        r#"
sum_arr(xs: [int]) -> int = xs.fold(0, (a, x) -> a + x);

main() -> (int, int, int, int, bool) = {{
    xs: [int] = {arr};
    (pos, neg) = xs.partition(v -> v >= {cut1});
    (p_pre, p_rest) = pos.span(v -> v < {cut2});
    n_tw = neg.takeWhile(v -> v > -12);
    n_dw = neg.dropWhile(v -> v > -12);
    total_len = p_pre.len + p_rest.len + n_tw.len + n_dw.len;
    total_sum = sum_arr(p_pre) + sum_arr(p_rest) + sum_arr(n_tw) + sum_arr(n_dw);
    (p_pre.len, p_rest.len, n_tw.len, total_sum, total_len == xs.len)
}};
"#
    )
}

/// Generates 20 deterministic Category 3 programs.
pub fn generate_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for i in 0..20 {
        let source = match i % 4 {
            0 => gen_partition_conservation(rng, i),
            1 => gen_take_drop_span_equiv(rng, i),
            2 => gen_indexed_while_and_range_span(rng, i),
            _ => gen_chained_partition_and_span(rng, i),
        };
        out.push(FuzzProgram {
            category: "cat3_partition_while_span",
            tag: format!("wave33_c3_{i:02}"),
            source,
            audit_elf_deep: i % 4 == 0,
        });
    }
    out
}
