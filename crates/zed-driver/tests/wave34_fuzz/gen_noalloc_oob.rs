//! Wave 34 Categories 5 & 6 (40 deterministic adversarial Zed programs):
//! - Cat 5 (20 programs): `@noalloc` + `@stack(bytes: ...)` counted loops (`0`/`1`/multi-iter,
//!   early exit, `else #outOfBounds` reads) and `@cryptosafe` / `@cryptosafe(#key)` constant-time
//!   functions composed with `Bytes`/`Vec`/`Record` drivers.
//! - Cat 6 (20 programs): Adversarial `else #outOfBounds` recovery stress across
//!   `Vec.set`, `Vec[i]`, `Bytes.get`, `String.byte_at`, `String.char_at` inside
//!   `0`/`1`/multi-iter loops, early-exit loops, nested `@fuel(k)` loops, and aliased records.

use super::prng::{FuzzProgram, SeedRng, fmt_bytes_lit, fmt_int_arr};

/// Category 5: 20 programs stressing `@noalloc` and `@cryptosafe` functions
/// alongside `0`/`1`/multi-iter loops, `else #outOfBounds` reads, and `Bytes`/`Vec` drivers.
pub fn generate_noalloc_cryptosafe_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w34_cat5_{idx:02}");
        let audit_elf_deep = idx % 5 == 0;
        let source = match idx % 4 {
            0 => gen_cat5_noalloc_loop_reads(rng, idx),
            1 => gen_cat5_cryptosafe_ct_scan(rng, idx),
            2 => gen_cat5_noalloc_and_cryptosafe_combo(rng, idx),
            _ => gen_cat5_cryptosafe_custom_label_and_bytes(rng, idx),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat5_noalloc_cryptosafe_edge_cases",
            source,
            audit_elf_deep,
        });
    }
    out
}

fn gen_cat5_noalloc_loop_reads(rng: &mut SeedRng, variant: usize) -> String {
    let vals = rng.int_vec_range(3, 8, -25, 45);
    let arr_lit = fmt_int_arr(&vals);
    let b_lit = fmt_bytes_lit(&rng.byte_vec_range(2, 6));
    let mult = rng.range_i64(3, 17);
    let stop_lim = match variant % 4 {
        0 => 0,
        1 => 1,
        2 => 4,
        _ => 9,
    };
    format!(
        r#"@noalloc
@stack(bytes: 256)
scan_vec_noalloc(xs: [int], n: int) -> int = loop i {{
  initial .acc = 0;
  while i < n;
  v = xs[i - 1] else #outOfBounds -> 3;
  w = xs[i] else #outOfBounds -> 7;
  acc' = (acc + v * {mult} + w) mod 1000003;
}}.acc;

@noalloc
@stack(bytes: 256)
scan_stride_noalloc(xs: [int], n: int) -> int = loop i {{
  initial .acc = 1;
  while i < n;
  c = xs[i * 2] else #outOfBounds -> 11;
  acc' = (acc * 31 + c + i) mod 1000003;
}}.acc;

main() -> int {{
  xs = {arr_lit};
  b = {b_lit};
  s1 = scan_vec_noalloc(xs, {stop_lim});
  s2 = scan_stride_noalloc(xs, xs.len + 2) + (b.get(0) else #outOfBounds -> 0);
  s3 = scan_vec_noalloc(xs, 0);
  s1 + s2 + s3
}}
"#
    )
}

fn gen_cat5_cryptosafe_ct_scan(rng: &mut SeedRng, variant: usize) -> String {
    let tbl: Vec<i64> = (0..8).map(|_| rng.range_i64(0, 255)).collect();
    let tbl_lit = fmt_int_arr(&tbl);
    let secret_idx = rng.range_i64(0, 7);
    let mask = rng.range_i64(1, 250);
    let swap_bit = (variant % 2) as i64;
    format!(
        r#"@cryptosafe
ct_select_u8(
  bit: int[0..=1] with taint(#secret),
  a: int[0..=255] with taint(#secret),
  b: int[0..=255] with taint(#secret),
) -> int[0..=255] = if bit == 1 then a else b;

@cryptosafe
ct_scan8(
  tbl: [int[0..=255]],
  sidx: int[0..=7] with taint(#secret),
) -> int[0..=255] = loop i {{
  initial .acc: int[0..=255] = 0;
  while i < 8;
  v = tbl[i] else #outOfBounds -> 0;
  acc' = if i == sidx then v else acc;
}}.acc;

main() -> int {{
  tbl = {tbl_lit};
  picked = ct_scan8(tbl, {secret_idx});
  alt = ct_scan8(tbl, ({secret_idx} + 3) mod 8);
  chosen = ct_select_u8({swap_bit}, picked, alt);
  chosen + ({mask} mod 256)
}}
"#
    )
}

fn gen_cat5_noalloc_and_cryptosafe_combo(rng: &mut SeedRng, variant: usize) -> String {
    let vals = rng.int_vec_range(4, 7, 0, 200);
    let arr_lit = fmt_int_arr(&vals);
    let a = rng.range_i64(0, 255);
    let b = rng.range_i64(0, 255);
    let flag = (variant % 2) as i64;
    format!(
        r#"@noalloc
@stack(bytes: 256)
dot_noalloc(xs: [int]) -> int = loop i {{
  initial .s = 0;
  while i < xs.len;
  v = xs[i] else #outOfBounds -> 0;
  s' = s + v * (i + 2);
}}.s;

@cryptosafe
ct_add256(
  x: int[0..=255] with taint(#secret),
  y: int[0..=255] with taint(#secret),
) -> int[0..=255] {{
  s = x + y;
  if s >= 256 then s - 256 else s
}}

@cryptosafe
ct_mix(
  bit: int[0..=1] with taint(#secret),
  x: int[0..=255] with taint(#secret),
  y: int[0..=255] with taint(#secret),
) -> int[0..=255] {{
  m = ct_add256(x, y);
  if bit == 1 then m else x
}}

main() -> int {{
  xs0 = {arr_lit};
  xs1 = xs0.push(ct_mix({flag}, {a}, {b}));
  dot_noalloc(xs0) + dot_noalloc(xs1)
}}
"#
    )
}

fn gen_cat5_cryptosafe_custom_label_and_bytes(rng: &mut SeedRng, variant: usize) -> String {
    let b_lit = fmt_bytes_lit(&rng.byte_vec_range(3, 6));
    let k0 = rng.range_i64(0, 255);
    let k1 = rng.range_i64(0, 255);
    let bit = (variant % 2) as i64;
    format!(
        r#"@cryptosafe(#key)
ct_key_pick(
  bit: int[0..=1] with taint(#key),
  a: int[0..=255] with taint(#key),
  b: int[0..=255] with taint(#key),
) -> int[0..=255] = if bit == 1 then a else b;

@noalloc
@stack(bytes: 128)
fold_ints_noalloc(xs: [int]) -> int = loop i {{
  initial .acc = 0;
  while i < xs.len;
  c = xs[i] else #outOfBounds -> 0;
  acc' = acc + c * (i + 1);
}}.acc;

main() -> int {{
  b0 = {b_lit};
  k = ct_key_pick({bit}, {k0}, {k1});
  b1 = b0 ++ Bytes(k);
  xs0 = [b0.get(0) else #outOfBounds -> 0, b0.get(1) else #outOfBounds -> 0, b0.len()];
  xs1 = [b1.get(0) else #outOfBounds -> 0, b1.get(b1.len() - 1) else #outOfBounds -> 0, b1.len()];
  fold_ints_noalloc(xs0) + fold_ints_noalloc(xs1)
}}
"#
    )
}

/// Category 6: 20 programs stressing adversarial `else #outOfBounds` recovery
/// across `Vec.set`, `Vec[i]`, `Bytes.get`, `String.byte_at`, `String.char_at`
/// combined with loop peeling, early exits, `@fuel`, and unique/shared records.
pub fn generate_oob_recovery_mixed_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w34_cat6_{idx:02}");
        let audit_elf_deep = idx % 5 == 0;
        let source = match idx % 4 {
            0 => gen_cat6_oob_vec_set_boundary_sweep(rng, idx),
            1 => gen_cat6_oob_bytes_str_sweep(rng, idx),
            2 => gen_cat6_oob_fuel_early_exit_combo(rng, idx),
            _ => gen_cat6_oob_record_unique_shared_combo(rng, idx),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat6_oob_recovery_mixed_stress",
            source,
            audit_elf_deep,
        });
    }
    out
}

fn gen_cat6_oob_vec_set_boundary_sweep(rng: &mut SeedRng, variant: usize) -> String {
    let vals = rng.int_vec_range(1, 5, -20, 40);
    let arr_lit = fmt_int_arr(&vals);
    let n = rng.range_i64(4, 14);
    let offset = rng.range_i64(1, 3);
    let keep_alias = variant % 2 == 1;
    let alias_term = if keep_alias {
        "  (v0[0] else #outOfBounds -> 99) + v0.len"
    } else {
        "  0"
    };
    format!(
        r#"sweep_oob(n: int, xs0: [int]) -> {{ xs: [int], misses: int }} = loop i {{
  initial .xs = xs0;
  initial .misses = 0;
  while i < n;
  idx = (i mod (xs.len + {offset} * 2)) - {offset};
  xs' = xs.set(idx, i * 11 + 3) else #outOfBounds -> xs;
  read_v = xs'[idx] else #outOfBounds -> -1;
  misses' = misses + (if read_v == -1 {{ 1 }} else {{ 0 }});
}};

main() -> int {{
  v0 = {arr_lit};
  r = sweep_oob({n}, v0);
  (r.xs[0] else #outOfBounds -> 0) + (r.xs[r.xs.len - 1] else #outOfBounds -> 0) * 3 + r.misses * 17 + {alias_term}
}}
"#
    )
}

fn gen_cat6_oob_bytes_str_sweep(rng: &mut SeedRng, variant: usize) -> String {
    let b_lit = fmt_bytes_lit(&rng.byte_vec_range(0, 4));
    let w = rng.ascii_word_range(0, 5);
    let n = rng.range_i64(3, 10);
    let fb = rng.range_i64(7, 31) + (variant as i64 % 5);
    format!(
        r#"sweep_bs(n: int, b0: Bytes, s0: String) -> int = loop i {{
  initial .b = b0;
  initial .s = s0;
  initial .acc = 0;
  while i < n;
  p = i - 2;
  bv = b.get(p) else #outOfBounds -> {fb};
  sv = s.byte_at(p) else #outOfBounds -> {fb};
  cv = s.char_at(p) else #outOfBounds -> "";
  b' = if i mod 2 == 0 {{ b ++ Bytes((65 + i) mod 122) }} else {{ b }};
  s' = if i mod 3 == 0 {{ s ++ "z" }} else {{ s }};
  acc' = acc + bv + sv + cv.byte_len() * 5;
}}.acc;

main() -> int {{
  sweep_bs({n}, {b_lit}, "{w}")
}}
"#
    )
}

fn gen_cat6_oob_fuel_early_exit_combo(rng: &mut SeedRng, variant: usize) -> String {
    let fuel = rng.range_i64(3, 7);
    let vals = rng.int_vec_range(2, 5, 1, 20);
    let arr_lit = fmt_int_arr(&vals);
    let stop_at = rng.range_i64(1, fuel + 1);
    let extra = (variant as i64 % 3) + 2;
    format!(
        r#"@fuel({fuel})
fueled_oob_loop(n: int, stop_at: int, xs0: [int]) -> int | #fuelExhausted = {{
  r = loop i {{
    initial .xs = xs0;
    initial .acc = 0;
    while i < n && i < stop_at;
    idx = i - 1;
    xs' = xs.set(idx, i * 5 + {extra}) else #outOfBounds -> xs.push(i + 1);
    v = xs'[idx + 1] else #outOfBounds -> 13;
    acc' = acc + v;
  }};
  r.acc + r.xs.len * 11
}};

main() -> int {{
  base = {arr_lit};
  a = fueled_oob_loop({fuel}, {stop_at}, base) else #fuelExhausted -> 101;
  b = fueled_oob_loop({fuel} + 3, {fuel} + 3, base) else #fuelExhausted -> 202;
  c = fueled_oob_loop(0, {stop_at}, base) else #fuelExhausted -> 303;
  a + b + c + base.len
}}
"#
    )
}

fn gen_cat6_oob_record_unique_shared_combo(rng: &mut SeedRng, variant: usize) -> String {
    let vals = rng.int_vec_range(2, 6, -10, 30);
    let arr_lit = fmt_int_arr(&vals);
    let b_lit = fmt_bytes_lit(&rng.byte_vec_range(2, 4));
    let n = rng.range_i64(1, 9);
    let keep_alias = variant % 2 == 0;
    let alias_term = if keep_alias {
        "  (r0.xs[0] else #outOfBounds -> 0) + r0.b.len() * 3"
    } else {
        "  0"
    };
    format!(
        r#"oob_rec_loop(n: int, r0: {{ xs: [int], b: Bytes, err_cnt: int }}) -> {{ xs: [int], b: Bytes, err_cnt: int }} = loop i {{
  initial .st = r0;
  while i < n;
  idx = if i mod 3 == 0 {{ -1 }} else if i mod 3 == 1 {{ st.xs.len + 1 }} else {{ i mod (st.xs.len + 1) }};
  xs1: [int] = st.xs.set(idx, i * 13 + 1) else #outOfBounds -> st.xs;
  bv = st.b.get(idx) else #outOfBounds -> -1;
  b1 = if bv == -1 {{ st.b ++ Bytes((70 + i) mod 122) }} else {{ st.b }};
  st' = st with {{ xs = xs1, b = b1, err_cnt = st.err_cnt + (if bv == -1 {{ 1 }} else {{ 0 }}) }};
}}.st;

main() -> int {{
  r0 = {{ xs: {arr_lit}, b: {b_lit}, err_cnt: 0 }};
  fin = oob_rec_loop({n}, r0);
  (fin.xs[0] else #outOfBounds -> 0) + fin.b.len() * 7 + fin.err_cnt * 19 + {alias_term}
}}
"#
    )
}
