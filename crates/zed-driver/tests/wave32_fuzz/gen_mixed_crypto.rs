//! Category 3 (20 programs): Mixed fueled + unfueled callers (sequential fresh
//! budgets, fueled outer calling unfueled helper, fueled outer calling fueled inner
//! with recovery, and multi-hop mixed call chains).
//! Category 4 (20 programs): `@cryptosafe` constant-time branches/masks (secret
//! select/cswap, full-scan S-box/array lookup, custom `@cryptosafe(#label)`, and
//! partial-module `@cryptosafe` isolation alongside non-`@cryptosafe` callers).

use super::prng::{FuzzProgram, SeedRng, fmt_int_arr};

/// Category 3: 20 seeded programs mixing fueled and unfueled callers/callees.
pub fn generate_mixed_fueled_unfueled_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let variant = idx % 4;
        let source = match variant {
            0 => gen_unfueled_loop_calling_fueled(rng),
            1 => gen_fueled_calling_unfueled_helper(rng),
            2 => gen_nested_fueled_with_inner_recovery(rng),
            _ => gen_four_hop_mixed_chain(rng),
        };
        out.push(FuzzProgram {
            tag: format!("w32_c3_mixed_fuel_{idx:02}"),
            category: "cat3_mixed_fueled_unfueled",
            source,
            expect_fuel_limits: true,
            expect_cryptosafe: false,
            audit_elf_deep: idx % 4 == 0,
        });
    }
    out
}

fn gen_unfueled_loop_calling_fueled(rng: &mut SeedRng) -> String {
    // Unfueled loop invokes fueled callee repeatedly: each call must get a fresh budget!
    let fuel = rng.range_u64(4, 10);
    let rounds = rng.range_i64(5, 9);
    let fb = rng.range_i64(50, 150);
    let mul = rng.range_i64(2, 7);
    let mod_n = fuel + 3;
    format!(
        r#"
@fuel({fuel})
bounded_work(k: int, acc: int) -> int | #fuelExhausted =
  if k <= 0 {{ acc }} else {{ bounded_work(k - 1, acc + k * {mul}) }};

driver_unfueled(rounds: int) -> int = loop i {{
  while i < rounds;
  initial .total = 0;
  steps = (i * 2 + 1) mod {mod_n};
  r = bounded_work(steps, i + 1) else #fuelExhausted -> {fb};
  total' = (total + r) mod 1000003;
}}.total;

main() -> int = driver_unfueled({rounds});
"#
    )
}

fn gen_fueled_calling_unfueled_helper(rng: &mut SeedRng) -> String {
    let fuel = rng.range_u64(5, 14);
    let helper_k = rng.range_i64(3, 8);
    let fb = rng.range_i64(300, 700);
    let ok_n = fuel;
    let ex_n = fuel + 2;
    format!(
        r#"
pure_helper(x: int) -> int = loop j {{
  while j < {helper_k};
  initial .s = x;
  s' = (s * 3 + j + 1) mod 10007;
}}.s;

@fuel({fuel})
fueled_outer(n: int, acc: int) -> int | #fuelExhausted =
  if n <= 0 {{
    acc
  }} else {{
    h = pure_helper(acc + n);
    fueled_outer(n - 1, (acc + h) mod 1000003)
  }};

main() -> int {{
  a = fueled_outer({ok_n}, 1) else #fuelExhausted -> {fb};
  b = fueled_outer({ex_n}, 1) else #fuelExhausted -> {fb};
  (a + b) mod 1000003
}}
"#
    )
}

fn gen_nested_fueled_with_inner_recovery(rng: &mut SeedRng) -> String {
    let f_out = rng.range_u64(5, 11);
    let f_in = rng.range_u64(3, 7);
    let fb_in = rng.range_i64(40, 120);
    let fb_out = rng.range_i64(800, 999);
    let ok_n = f_out;
    let ex_n = f_out + 2;
    let inner_mod = f_in + 4;
    format!(
        r#"
@fuel({f_in})
inner_fueled(m: int) -> int | #fuelExhausted = loop j {{
  while j < m;
  initial .s = 0;
  s' = s + j * 2 + 1;
}}.s;

@fuel({f_out})
outer_fueled(n: int, acc: int) -> int | #fuelExhausted =
  if n <= 0 {{
    acc
  }} else {{
    sub = inner_fueled((n * 3) mod {inner_mod}) else #fuelExhausted -> {fb_in};
    outer_fueled(n - 1, (acc + sub) mod 1000003)
  }};

main() -> int {{
  a = outer_fueled({ok_n}, 0) else #fuelExhausted -> {fb_out};
  b = outer_fueled({ex_n}, 0) else #fuelExhausted -> {fb_out};
  (a + b) mod 1000003
}}
"#
    )
}

fn gen_four_hop_mixed_chain(rng: &mut SeedRng) -> String {
    let f1 = rng.range_u64(4, 9);
    let f2 = rng.range_u64(3, 8);
    let fb1 = rng.range_i64(100, 250);
    let fb2 = rng.range_i64(300, 450);
    let over1 = f1 + 1;
    let over2 = f2 + 2;
    format!(
        r#"
@fuel({f2})
leaf_fueled(k: int) -> int | #fuelExhausted =
  if k <= 0 {{ 11 }} else {{ leaf_fueled(k - 1) }};

bridge_unfueled(k: int, tag: int) -> int {{
  v = leaf_fueled(k) else #fuelExhausted -> {fb2};
  v + tag * 5
}}

@fuel({f1})
mid_fueled(n: int, acc: int) -> int | #fuelExhausted =
  if n <= 0 {{
    acc
  }} else {{
    b = bridge_unfueled(n, n mod 3);
    mid_fueled(n - 1, (acc + b) mod 1000003)
  }};

main() -> int {{
  a = mid_fueled({f1}, 0) else #fuelExhausted -> {fb1};
  b = mid_fueled({over1}, 0) else #fuelExhausted -> {fb1};
  c = bridge_unfueled({over2}, 2);
  (a + b + c) mod 1000003
}}
"#
    )
}

/// Category 4: 20 seeded programs testing `@cryptosafe` constant-time branches/masks,
/// full-scan S-box/table lookups, custom `@cryptosafe(#label)` isolation, and mixed modules.
pub fn generate_cryptosafe_ct_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let variant = idx % 4;
        let source = match variant {
            0 => gen_ct_select_cswap_chain(rng),
            1 => gen_ct_full_scan_table_and_sbox(rng),
            2 => gen_ct_custom_label_and_eq(rng),
            _ => gen_ct_mixed_module_with_untagged_caller(rng),
        };
        out.push(FuzzProgram {
            tag: format!("w32_c4_cryptosafe_{idx:02}"),
            category: "cat4_cryptosafe_ct",
            source,
            expect_fuel_limits: false,
            expect_cryptosafe: true,
            audit_elf_deep: idx % 4 == 0,
        });
    }
    out
}

fn gen_ct_select_cswap_chain(rng: &mut SeedRng) -> String {
    let a = rng.range_i64(1, 250);
    let b = rng.range_i64(1, 250);
    let k = rng.range_i64(1, 250);
    let bit1 = rng.range_i64(0, 1);
    let bit2 = rng.range_i64(0, 1);
    format!(
        r#"
@cryptosafe
ct_add256(x: int[0..=255] with taint(#secret), y: int[0..=255] with taint(#secret)) -> int[0..=255] {{
  s = x + y;
  if s >= 256 then s - 256 else s
}}

@cryptosafe
ct_sub256(x: int[0..=255] with taint(#secret), y: int[0..=255] with taint(#secret)) -> int[0..=255] {{
  d = x - y;
  if d >= 0 then d else d + 256
}}

@cryptosafe
ct_cswap_mix(
  sw: int[0..=1] with taint(#secret),
  a: int[0..=255] with taint(#secret),
  b: int[0..=255] with taint(#secret),
  k: int[0..=255] with taint(#secret),
) -> int[0..=65535] {{
  hi = if sw == 1 then b else a;
  lo = if sw == 1 then a else b;
  m1 = ct_add256(hi, k);
  m2 = ct_sub256(lo, k);
  m1 * 256 + m2
}}

main() -> int {{
  r1 = ct_cswap_mix({bit1}, {a}, {b}, {k});
  r2 = ct_cswap_mix({bit2}, {b}, {a}, {k});
  r1 + r2
}}
"#
    )
}

fn gen_ct_full_scan_table_and_sbox(rng: &mut SeedRng) -> String {
    let tbl = rng.int_vec(8, 0, 255);
    let arr_lit = fmt_int_arr(&tbl);
    let idx1 = rng.range_i64(0, 7);
    let idx2 = rng.range_i64(0, 7);
    let s0 = rng.range_i64(10, 240);
    let s1 = rng.range_i64(10, 240);
    let s2 = rng.range_i64(10, 240);
    let s3 = rng.range_i64(10, 240);
    let sb_idx = rng.range_i64(0, 3);
    format!(
        r#"
@cryptosafe
ct_sbox4(idx: int[0..=3] with taint(#secret)) -> int[0..=255] {{
  r0 = if idx == 0 then {s0} else 0;
  r1 = if idx == 1 then {s1} else r0;
  r2 = if idx == 2 then {s2} else r1;
  if idx == 3 then {s3} else r2
}}

@cryptosafe
ct_scan8(tbl: [int[0..=255]], secret_idx: int[0..=7] with taint(#secret)) -> int[0..=255] = loop i {{
  initial .acc: int[0..=255] = 0;
  while i < 8;
  entry = tbl[i] else #outOfBounds -> 0;
  acc' = if i == secret_idx then entry else acc;
}}.acc;

main() -> int {{
  tbl = {arr_lit};
  a = ct_scan8(tbl, {idx1});
  b = ct_scan8(tbl, {idx2});
  c = ct_sbox4({sb_idx});
  a + b * 2 + c
}}
"#
    )
}

fn gen_ct_custom_label_and_eq(rng: &mut SeedRng) -> String {
    let a0 = rng.range_i64(0, 255);
    let a1 = rng.range_i64(0, 255);
    let a2 = rng.range_i64(0, 255);
    let b2 = (a2 + rng.range_i64(1, 50)) % 256;
    let flag = rng.range_i64(0, 1);
    format!(
        r#"
@cryptosafe(#key)
ct_key_select(
  flag: int[0..=1] with taint(#key),
  x: int[0..=255] with taint(#key),
  y: int[0..=255] with taint(#key),
) -> int[0..=255] = if flag == 1 then x else y;

@cryptosafe
ct_eq3(
  x0: int[0..=255] with taint(#secret),
  x1: int[0..=255] with taint(#secret),
  x2: int[0..=255] with taint(#secret),
  y0: int[0..=255] with taint(#secret),
  y1: int[0..=255] with taint(#secret),
  y2: int[0..=255] with taint(#secret),
) -> int[0..=1] {{
  d0 = if x0 == y0 then 0 else 1;
  d1 = if x1 == y1 then 0 else 1;
  d2 = if x2 == y2 then 0 else 1;
  if d0 + d1 + d2 == 0 then 1 else 0
}}

main() -> int {{
  e1 = ct_eq3({a0}, {a1}, {a2}, {a0}, {a1}, {a2});
  e2 = ct_eq3({a0}, {a1}, {a2}, {a0}, {a1}, {b2});
  k1 = ct_key_select({flag}, {a0}, {a1});
  k2 = ct_key_select(1 - {flag}, {a2}, {b2});
  e1 * 1000 + e2 * 100 + k1 + k2
}}
"#
    )
}

fn gen_ct_mixed_module_with_untagged_caller(rng: &mut SeedRng) -> String {
    let rounds = rng.range_i64(6, 14);
    let seed = rng.range_i64(5, 200);
    format!(
        r#"
@cryptosafe
@noalloc
@stack(bytes: 256)
ct_round_mask(
  bit: int[0..=1] with taint(#secret),
  x: int[0..=255] with taint(#secret),
  m: int[0..=255] with taint(#secret),
) -> int[0..=255] {{
  s = x + m;
  wrapped = if s >= 256 then s - 256 else s;
  if bit == 1 then wrapped else x
}}

run_rounds(n: int, seed: int) -> int = loop i {{
  while i < n;
  initial .acc = seed;
  bit = if i mod 2 == 0 then 1 else 0;
  v = acc mod 256;
  m = (i * 19 + 7) mod 256;
  out = ct_round_mask(bit, v, m);
  acc' = (acc + out + 1) mod 65536;
}}.acc;

main() -> int = run_rounds({rounds}, {seed});
"#
    )
}
