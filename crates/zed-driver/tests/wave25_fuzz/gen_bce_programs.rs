//! Deterministic seed-driven generator of 80 adversarial end-to-end Zed programs
//! exercising offset-based array indexing, multi-hop `x = y + c` chains,
//! Gamma/Theta BCE guards, `ArraySet` length-preserving recurrences,
//! fail-closed out-of-bounds / length-mutating loops, and `i64` boundary math.

use super::prng::{FuzzProgram, SeedRng, fmt_int_arr};

const PROGRAMS_PER_CAT: usize = 20;

/// Cat 1: Multi-hop offset-chain array indexing (`j = i + c1; k = j + c2; m = k - c3`).
pub fn generate_offset_chain_bce_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(PROGRAMS_PER_CAT);
    for idx in 0..PROGRAMS_PER_CAT {
        let len = rng.range_usize(10, 26);
        let arr = rng.int_vec(len, -50, 90);
        let c1 = rng.range_usize(1, 3);
        let c2 = rng.range_usize(1, 3);
        let c3 = rng.range_usize(0, c1);
        let max_off = c1 + c2;
        let sentinel = rng.range_i64(-11, -1);
        let w1 = rng.range_i64(1, 5);
        let w2 = rng.range_i64(1, 5);
        let source = format!(
            r#"
offset_chain_sum(xs: [int]) -> int {{
  n = xs.len;
  loop i {{
    initial .acc = 0;
    while i + {max_off} < n;
    j = i + {c1};
    k = j + {c2};
    m = k - {c3};
    a = xs[i] else #outOfBounds -> {sentinel};
    b = xs[j] else #outOfBounds -> {sentinel};
    c = xs[k] else #outOfBounds -> {sentinel};
    d = xs[m] else #outOfBounds -> {sentinel};
    acc' = acc + a * {w1} + b * {w2} + c - d;
  }}.acc
}}

main() -> int {{
  xs = {arr_lit};
  offset_chain_sum(xs)
}}
"#,
            arr_lit = fmt_int_arr(&arr),
        );
        out.push(FuzzProgram {
            tag: format!("w25_cat1_chain_{idx:02}"),
            category: "cat1_offset_chain_bce",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

/// Cat 2: Gamma-guarded offset indexing, `min(a.len, b.len)` zip loops, and
/// length-preserving `ArraySet` sliding-window recurrences.
pub fn generate_guarded_zip_and_arrayset_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(PROGRAMS_PER_CAT);
    for idx in 0..PROGRAMS_PER_CAT {
        let len_a = rng.range_usize(8, 22);
        let len_b = rng.range_usize(8, 22);
        let a = rng.int_vec(len_a, -30, 60);
        let b = rng.int_vec(len_b, -30, 60);
        let off = rng.range_usize(1, 3);
        let back = rng.range_usize(1, 2);
        let source = format!(
            r#"
zip_and_update(xs: [int], ys: [int]) -> int {{
  lim = if xs.len < ys.len then xs.len else ys.len;
  res = loop i {{
    initial .buf = xs;
    initial .acc = 0;
    while i + {off} < lim;
    j = i + {off};
    av = buf[i] else #outOfBounds -> 0;
    bv = ys[j] else #outOfBounds -> 0;
    prev = if i >= {back} then (buf[i - {back}] else #outOfBounds -> 0) else 0;
    next_val = av + bv - prev;
    buf' = buf.set(i, next_val) else #outOfBounds -> buf;
    acc' = acc + next_val;
  }};
  tail = res.buf[lim - 1] else #outOfBounds -> 0;
  res.acc + tail
}}

main() -> int {{
  xs = {a_lit};
  ys = {b_lit};
  zip_and_update(xs, ys)
}}
"#,
            a_lit = fmt_int_arr(&a),
            b_lit = fmt_int_arr(&b),
        );
        out.push(FuzzProgram {
            tag: format!("w25_cat2_guard_set_{idx:02}"),
            category: "cat2_guarded_zip_arrayset",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

/// Cat 3: Fail-closed boundary & out-of-bounds programs (negative offsets on early
/// iterations, tail overshoots, and length-mutating `push` loops) ensuring BCE
/// never unsafely elides live `#outOfBounds` handlers.
pub fn generate_fail_closed_oob_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(PROGRAMS_PER_CAT);
    for idx in 0..PROGRAMS_PER_CAT {
        let len = rng.range_usize(6, 18);
        let arr = rng.int_vec(len, -40, 40);
        let neg_shift = rng.range_usize(1, 4);
        let pos_shift = rng.range_usize(1, 4);
        let oob_lo = rng.range_i64(100, 300);
        let oob_hi = rng.range_i64(400, 700);
        let extra = rng.range_usize(1, 3);
        let source = format!(
            r#"
fail_closed_probe(xs: [int]) -> int {{
  n = xs.len;
  s1 = loop i {{
    initial .acc = 0;
    while i < n + {extra};
    lo_v = xs[i - {neg_shift}] else #outOfBounds -> {oob_lo};
    hi_v = xs[i + {pos_shift}] else #outOfBounds -> {oob_hi};
    acc' = acc + lo_v + hi_v;
  }}.acc;
  grown = loop i {{
    initial .buf = xs;
    initial .acc = 0;
    while i < n;
    v = buf[i + {pos_shift}] else #outOfBounds -> {oob_hi};
    buf' = buf.push(v);
    acc' = acc + v + buf.len;
  }};
  s1 + grown.acc
}}

main() -> int {{
  xs = {arr_lit};
  fail_closed_probe(xs)
}}
"#,
            arr_lit = fmt_int_arr(&arr),
        );
        out.push(FuzzProgram {
            tag: format!("w25_cat3_fail_closed_{idx:02}"),
            category: "cat3_fail_closed_oob",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

/// Cat 4: Reverse-indexed offset chains (`rev = n - 1 - i`), aliased offset
/// expressions, and large `i64` sentinel/boundary arithmetic under `@cryptosafe`.
pub fn generate_reverse_and_i64_edge_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(PROGRAMS_PER_CAT);
    for idx in 0..PROGRAMS_PER_CAT {
        let len = rng.range_usize(8, 20);
        let arr = rng.int_vec(len, -100, 100);
        let pad = rng.range_usize(1, 3);
        let big_const = if idx % 2 == 0 {
            1_000_000_000_000_i64 + rng.range_i64(0, 999)
        } else {
            -1_000_000_000_000_i64 - rng.range_i64(0, 999)
        };
        let source = format!(
            r#"
reverse_alias_sum(xs: [int]) -> int {{
  n = xs.len;
  loop i {{
    initial .acc = 0;
    while i + {pad} < n;
    fwd = i + {pad};
    rev = (n - 1) - i;
    alias_fwd = (fwd - {pad}) + {pad};
    a = xs[alias_fwd] else #outOfBounds -> 0;
    b = xs[rev] else #outOfBounds -> 0;
    delta = (a - b) + ({big_const} - {big_const});
    acc' = acc + delta;
  }}.acc
}}

main() -> int {{
  xs = {arr_lit};
  reverse_alias_sum(xs)
}}
"#,
            arr_lit = fmt_int_arr(&arr),
        );
        out.push(FuzzProgram {
            tag: format!("w25_cat4_rev_edge_{idx:02}"),
            category: "cat4_reverse_and_i64_edges",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}
