//! Seeded structure-aware generators for:
//! - Cat 1: Stacked UMP M1-M4 (`cross_fn_fuse`, `sm_fuse`) with aliased & uniquely-owned
//!   arrays, maps, strings, and records under `ZED_RT_ASSERT_UNIQUE=1`.
//! - Cat 2: `rec_fuse` (recursive `IntList` deforestation / TRMC), `slp_vec` (4-lane
//!   strict-IEEE `f64`), and `(0..<n).where(...).whereMap(...).fold(...)` pipelines.

use super::prng::{FuzzProgram, SeedRng};

fn gen_m1_m2_cross_map(rng: &mut SeedRng, idx: usize) -> FuzzProgram {
    let n = rng.range_usize(8, 28);
    let mul = rng.range_i64(2, 9);
    let add = rng.range_i64(1, 13);
    let mod_k = rng.range_usize(5, 11);
    let probe = rng.range_usize(0, mod_k);
    let aliased = rng.coin();
    let alias_use = if aliased {
        "m_snap = m; bonus = m_snap.len + (m_snap[0] else #notFound -> 0);"
    } else {
        "bonus = 0;"
    };
    let source = format!(
        r#"
struct AccRec {{ sum: int, tag: int }}
build_map(n: int) -> Map(int, int) = loop i {{
  initial m: Map(int, int) = Map();
  while i < n;
  m' = m.set(i mod {mod_k}, i * {mul} + {add});
  m'
}};
double_map(m: Map(int, int)) -> Map(int, int) {{
  ks = m.keys;
  loop j {{
    initial out: Map(int, int) = Map();
    while j < ks.len;
    k = ks[j] else #outOfBounds -> 0;
    v = m[k] else #notFound -> 0;
    out' = out.set(k, v * 2 + 1);
    out'
  }}
}}
sum_rec(m: Map(int, int)) -> AccRec {{
  vs = m.values;
  s = loop j {{
    initial acc = 0;
    while j < vs.len;
    v = vs[j] else #outOfBounds -> 0;
    acc' = acc + v;
    acc'
  }};
  AccRec(sum: s, tag: m[{probe}] else #notFound -> -7)
}}
main() -> int {{
  m = build_map({n});
  {alias_use}
  r = sum_rec(double_map(m));
  r.sum + r.tag + bonus
}}
"#
    );
    FuzzProgram {
        category: "cat1_ump_m1_m4",
        tag: format!("w16_c1_cross_map_{idx:02}"),
        source,
        audit_elf_deep: idx % 8 == 0,
    }
}

fn gen_m3_m4_sm_aliased_arr_str(rng: &mut SeedRng, idx: usize) -> FuzzProgram {
    let n = rng.range_usize(8, 26);
    let mod_s = rng.range_usize(5, 13);
    let stop_val = rng.range_i64(15, 60);
    let aliased_arr = rng.coin();
    let arr_tail = if aliased_arr {
        "xs_copy = xs; extra = xs_copy.len + (xs_copy[0] else #outOfBounds -> 0);"
    } else {
        "extra = 0;"
    };
    let source = format!(
        r#"
main() -> int {{
  s = loop i {{
    initial acc: Set(int) = Set();
    while i < {n};
    acc' = acc.insert((i * 5 + 3) mod {mod_s});
    acc'
  }};
  s_max = s >< (max) else #empty -> -1;
  xs = loop i {{
    initial out: [int] = [];
    while i < {n};
    a = out.push(i * 2 + 1);
    out' = a.push(i * 3);
    out'
  }};
  {arr_tail}
  sm_sum = loop j {{
    initial found = false;
    initial acc = 0;
    while !found && j < xs.len;
    v = xs[j] else #outOfBounds -> 0;
    found' = v > {stop_val};
    acc' = acc + v;
    acc'
  }};
  s1 = "zed_ump_";
  s2 = s1 ++ "m4";
  s_len = s1.byte_len + s2.byte_len;
  s_max + sm_sum + extra + s_len
}}
"#
    );
    FuzzProgram {
        category: "cat1_ump_m1_m4",
        tag: format!("w16_c1_sm_set_{idx:02}"),
        source,
        audit_elf_deep: idx == 15,
    }
}

/// Generates 16 seeded programs exercising stacked UMP M1-M4 (`cross_fn_fuse`,
/// `sm_fuse`) with aliased and uniquely-owned maps, sets, arrays, records, and strings.
pub fn generate_ump_m1_m4_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(16);
    for i in 0..16 {
        if i % 2 == 0 {
            out.push(gen_m1_m2_cross_map(rng, i));
        } else {
            out.push(gen_m3_m4_sm_aliased_arr_str(rng, i));
        }
    }
    out
}

fn gen_rec_fuse_and_range_fold(rng: &mut SeedRng, idx: usize) -> FuzzProgram {
    let n_list = rng.range_usize(6, 20);
    let n_range = rng.range_usize(12, 48);
    let s = rng.range_i64(2, 7);
    let b = rng.range_i64(1, 11);
    let div_w = rng.range_usize(2, 6);
    let fill_c = rng.range_i64(3, 19);
    let keep_alias = rng.coin();
    let alias_expr = if keep_alias {
        "xs_alias = xs; a_len = len_list(xs_alias, 0);"
    } else {
        "a_len = 0;"
    };
    let source = format!(
        r#"
type IntList = #nil | (int, IntList);
build_list(n: int) -> IntList = if n <= 0 then #nil else (n, build_list(n - 1));
sum_weighted(xs: IntList, acc: int, s: int, b: int) -> int =
  match xs {{ #nil -> acc, (hd, tl) -> sum_weighted(tl, acc + hd * s + b, s, b) }};
len_list(xs: IntList, acc: int) -> int =
  match xs {{ #nil -> acc, (_, tl) -> len_list(tl, acc + 1) }};
fill_const(xs: IntList, c: int) -> IntList =
  match xs {{ #nil -> #nil, (_, tl) -> (c, fill_const(tl, c)) }};
sum_plain(xs: IntList, acc: int) -> int =
  match xs {{ #nil -> acc, (hd, tl) -> sum_plain(tl, acc + hd) }};
local mk(a: int[0..=100], b: int[0..=100]) -> int[0..=1000] -> int[0..=1000002] =
  x -> (a * x + b) mod 1000003;
main() -> int {{
  xs = build_list({n_list});
  {alias_expr}
  w_sum = sum_weighted(xs, 0, {s}, {b});
  ys = fill_const(build_list({n_list}), {fill_c});
  f_sum = sum_plain(ys, 0);
  f = mk({s}, {b});
  r_sum = (0..<{n_range})
    .where(x -> x mod {div_w} != 0)
    .whereMap(x -> {{ y = f(x); if y mod 2 == 0 {{ y / 2 }} else {{ #none }} }})
    .fold(0, (acc, v) -> acc + v);
  w_sum + f_sum + r_sum + a_len
}}
"#
    );
    FuzzProgram {
        category: "cat2_rec_slp_range",
        tag: format!("w16_c2_rec_range_{idx:02}"),
        source,
        audit_elf_deep: idx % 8 == 0,
    }
}

fn gen_slp_vec_quad4(rng: &mut SeedRng, idx: usize) -> FuzzProgram {
    let n = rng.range_usize(8, 24);
    let bias_num = rng.range_i64(1, 9);
    let scale_num = rng.range_i64(1, 5);
    let aliased = rng.coin();
    let alias_line = if aliased {
        "u_keep = u; extra = u_keep.len;"
    } else {
        "extra = 0;"
    };
    let source = format!(
        r#"
make_buf(n: int, bias: f64) -> [f64] = loop i {{
  initial .xs: [f64] = [];
  while i < n;
  xs' = xs.push(if (i mod 2) == 0 then bias + 0.25 else bias - 0.125);
}}.xs;

slp_quad4(u: [f64], j0: int, s: f64) -> f64 {{
  u0 = u[j0] else #outOfBounds -> 0.0;
  u1 = u[j0 + 1] else #outOfBounds -> 0.0;
  u2 = u[j0 + 2] else #outOfBounds -> 0.0;
  u3 = u[j0 + 3] else #outOfBounds -> 0.0;
  d0 = u0 * s + 1.0;
  d1 = u1 * s + 2.0;
  d2 = u2 * s + 3.0;
  d3 = u3 * s + 4.0;
  (d0 * d0) + (d1 * d1) + (d2 * d2) + (d3 * d3)
}}

main() -> f64 {{
  u = make_buf({n}, {bias_num}.5);
  {alias_line}
  total = loop k {{
    initial .acc = 0.0;
    while k * 4 + 3 < u.len;
    acc' = acc + slp_quad4(u, k * 4, {scale_num}.25);
  }}.acc;
  total + (if extra > 0 then 0.5 else 0.0)
}}
"#
    );
    FuzzProgram {
        category: "cat2_rec_slp_range",
        tag: format!("w16_c2_slp_vec_{idx:02}"),
        source,
        audit_elf_deep: idx == 15,
    }
}

/// Generates 16 seeded programs exercising `rec_fuse`, `slp_vec`, and
/// `(0..<n).where(...).whereMap(...).fold(...)` deforestation.
pub fn generate_rec_slp_range_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(16);
    for i in 0..16 {
        if i % 2 == 0 {
            out.push(gen_rec_fuse_and_range_fold(rng, i));
        } else {
            out.push(gen_slp_vec_quad4(rng, i));
        }
    }
    out
}
