//! Seeded BigInt exactness fuzzer across `i61` small-int boundary transitions:
//! `+/-(2^60 - 1)`, `+/-2^60`, `+/-2^62`, `+/-2^63`, and `+/-2^128`.

use super::prng::{FuzzProgram, SeedRng};

const BOUNDARIES: &[&str] = &[
    "1152921504606846975",                      // +(2^60 - 1) max inline i61
    "-1152921504606846975",                     // -(2^60 - 1)
    "1152921504606846976",                      // +2^60 first positive BigInt
    "-1152921504606846976",                     // -2^60 min inline i61
    "-1152921504606846977",                     // -(2^60 + 1) first negative BigInt
    "4611686018427387904",                      // +2^62
    "-4611686018427387904",                     // -2^62
    "9223372036854775808",                      // +2^63
    "-9223372036854775808",                     // -2^63
    "340282366920938463463374607431768211456",  // +2^128
    "-340282366920938463463374607431768211456", // -2^128
];

fn gen_boundary_promote_demote(rng: &mut SeedRng, idx: usize) -> FuzzProgram {
    let a = *rng.pick(BOUNDARIES);
    let b = *rng.pick(BOUNDARIES);
    let delta = rng.range_i64(1, 17);
    let div_k = rng.range_i64(2, 13);
    let aliased = rng.coin();
    let alias_code = if aliased {
        "xs_ref = xs; a_check = (xs_ref[0] else #outOfBounds -> 0) - a;"
    } else {
        "a_check = 0;"
    };
    let source = format!(
        r#"
struct BigPair {{ lo: int, hi: int }}

main() -> int {{
  a = {a};
  b = {b};
  p1 = a + {delta};
  p2 = p1 - {delta};
  m1 = a - {delta};
  m2 = m1 + {delta};
  ok_rt = if p2 == a && m2 == a then 1 else 0;
  s_add = a + b;
  s_sub = a - b;
  prod = (a / {div_k}) * {div_k} + (a mod {div_k});
  ok_div = if prod == a then 10 else 0;
  neg_rt = if -(-a) == a then 100 else 0;
  cmp = if a < b then -1 else if a > b then 1 else 0;
  xs = [a, b, s_add, s_sub];
  {alias_code}
  rec = BigPair(lo: s_sub, hi: s_add);
  back = (rec.hi + rec.lo) / 2;
  ok_avg = if back == a then 1000 else 0;
  ok_rt + ok_div + neg_rt + ok_avg + cmp + (a_check mod 97) + ((s_add + s_sub) mod 1000003)
}}
"#
    );
    FuzzProgram {
        category: "cat3_bigint_i61",
        tag: format!("w16_c3_bigint_pd_{idx:02}"),
        source,
        audit_elf_deep: idx % 8 == 0,
    }
}

fn gen_boundary_loop_oscillation(rng: &mut SeedRng, idx: usize) -> FuzzProgram {
    let steps = rng.range_usize(6, 18);
    let base = *rng.pick(BOUNDARIES);
    let mul = rng.range_i64(2, 5);
    let source = format!(
        r#"
oscillate(n: int) -> int {{
  base = {base};
  end = loop i {{
    initial .acc = base;
    while i < n;
    step = if (i mod 2) == 0 then acc + (i + 1) * {mul} else acc - (i + 1) * {mul};
    acc' = step;
  }}.acc;
  diff = end - base;
  sq = (base / 1024) * {mul};
  q = (sq / {mul}) - (base / 1024);
  diff + q + (if end >= base then 1 else -1)
}}

main() -> int = oscillate({steps});
"#
    );
    FuzzProgram {
        category: "cat3_bigint_i61",
        tag: format!("w16_c3_bigint_loop_{idx:02}"),
        source,
        audit_elf_deep: idx == 15,
    }
}

/// Generates 16 seeded programs covering `i61` <-> `BigInt` promotion/demotion,
/// exact division/mod identities, comparisons, records/arrays, and loop oscillation.
pub fn generate_bigint_boundary_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(16);
    for i in 0..16 {
        if i % 2 == 0 {
            out.push(gen_boundary_promote_demote(rng, i));
        } else {
            out.push(gen_boundary_loop_oscillation(rng, i));
        }
    }
    out
}
