//! Category 5 (20 programs): `@noalloc` / `@stack(bytes: ...)` bounded functions
//! (including unit-qualified KiB/kB budgets, zero-alloc loops, read-only array scans,
//! transitive `@noalloc` call chains, and combined `@fuel(n) @noalloc @stack`).
//! Category 6 (20 programs): `else #fuelExhausted` recovery with refcounted values
//! (`Vec(int)`, records, strings, aliased `RC == 2` fallbacks, and looped recovery)
//! aggressively stressing poisoned-heap uniqueness and zero-leak cleanup.

use super::prng::{FuzzProgram, SeedRng, fmt_int_arr};

/// Category 5: 20 seeded programs testing `@noalloc` and `@stack` bounded functions.
pub fn generate_noalloc_stack_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let variant = idx % 4;
        let (source, expect_fuel, expect_crypto) = match variant {
            0 => (gen_noalloc_stack_units_chain(rng), false, false),
            1 => (gen_noalloc_readonly_array_scan(rng), false, false),
            2 => (gen_noalloc_stack_with_fuel_loop(rng), true, false),
            _ => (gen_noalloc_stack_with_cryptosafe(rng), false, true),
        };
        out.push(FuzzProgram {
            tag: format!("w32_c5_noalloc_stack_{idx:02}"),
            category: "cat5_noalloc_stack",
            source,
            expect_fuel_limits: expect_fuel,
            expect_cryptosafe: expect_crypto,
            audit_elf_deep: idx % 4 == 0,
        });
    }
    out
}

fn gen_noalloc_stack_units_chain(rng: &mut SeedRng) -> String {
    let a = rng.range_i64(2, 15);
    let b = rng.range_i64(1, 31);
    let lo = rng.range_i64(0, 20);
    let hi = rng.range_i64(80, 200);
    let x0 = rng.range_i64(1, 50);
    format!(
        r#"
@noalloc
@stack(bytes: 64)
step_affine(x: int) -> int = (x * {a} + {b}) mod 4096;

@noalloc
@stack(bytes: 1 with units("KiB"))
step_clamp(x: int) -> int {{
  t = if x < {lo} then {lo} else x;
  if t > {hi} then {hi} else t
}}

@noalloc
@stack(bytes: 1 with units("kB"))
step_chain(x: int) -> int {{
  m = step_affine(x);
  c = step_clamp(m);
  c * 3 + (m mod 17)
}}

main() -> int = step_chain({x0}) + step_chain({x0} + 7);
"#
    )
}

fn gen_noalloc_readonly_array_scan(rng: &mut SeedRng) -> String {
    let len = rng.range_usize(6, 14);
    let vals = rng.int_vec(len, -50, 120);
    let arr_lit = fmt_int_arr(&vals);
    let seed = rng.range_i64(1, 99);
    format!(
        r#"
@noalloc
@stack(bytes: 256)
scan_weighted(xs: [int], seed: int) -> int = loop i {{
  initial .acc = seed;
  while i < xs.len;
  v = xs[i] else #outOfBounds -> 0;
  acc' = (acc * 13 + v * (i + 1) + 5) mod 1000003;
}}.acc;

main() -> int {{
  xs = {arr_lit};
  scan_weighted(xs, {seed})
}}
"#
    )
}

fn gen_noalloc_stack_with_fuel_loop(rng: &mut SeedRng) -> String {
    let fuel = rng.range_u64(6, 18);
    let mul = rng.range_i64(3, 11);
    let fb = rng.range_i64(100, 400);
    let n_ok = fuel + 1;
    let n_ex = fuel + 2;
    format!(
        r#"
@fuel({fuel})
@noalloc
@stack(bytes: 256)
fueled_noalloc_hash(n: int, seed: int) -> int | #fuelExhausted = loop i {{
  initial .h = seed;
  while i < n;
  h' = (h * {mul} + i + 7) mod 1000003;
}}.h;

@noalloc
@stack(bytes: 256)
run_both(seed: int) -> int {{
  a = fueled_noalloc_hash({n_ok}, seed) else #fuelExhausted -> {fb};
  b = fueled_noalloc_hash({n_ex}, seed) else #fuelExhausted -> {fb};
  (a + b) mod 1000003
}}

main() -> int = run_both(17);
"#
    )
}

fn gen_noalloc_stack_with_cryptosafe(rng: &mut SeedRng) -> String {
    let n = rng.range_i64(8, 20);
    let bias = rng.range_i64(3, 40);
    format!(
        r#"
@cryptosafe
@noalloc
@stack(bytes: 128)
ct_pick(
  bit: int[0..=1] with taint(#secret),
  hi: int[0..=255] with taint(#secret),
  lo: int[0..=255] with taint(#secret),
) -> int[0..=255] = if bit == 1 then hi else lo;

@noalloc
@stack(bytes: 256)
run_ct_noalloc(n: int) -> int = loop i {{
  initial .acc = 0;
  while i < n;
  bit = if i mod 2 == 0 then 1 else 0;
  hi = (i * 7 + {bias}) mod 256;
  lo = (i * 5 + 11) mod 256;
  acc' = (acc + ct_pick(bit, hi, lo)) mod 1000003;
}}.acc;

main() -> int = run_ct_noalloc({n});
"#
    )
}

/// Category 6: 20 seeded programs stressing `else #fuelExhausted` recovery with
/// refcounted values (`Vec(int)`, records, strings, aliased `RC == 2` fallbacks,
/// and looped alternating ok/exhaust recovery).
pub fn generate_fuel_rc_recovery_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let variant = idx % 4;
        let source = match variant {
            0 => gen_fuel_vec_build_exhaust_drop(rng),
            1 => gen_fuel_aliased_rc2_fallback(rng),
            2 => gen_fuel_record_and_string_recovery(rng),
            _ => gen_fuel_looped_alternating_rc_recovery(rng),
        };
        out.push(FuzzProgram {
            tag: format!("w32_c6_fuel_rc_rec_{idx:02}"),
            category: "cat6_fuel_rc_recovery",
            source,
            expect_fuel_limits: true,
            expect_cryptosafe: false,
            audit_elf_deep: idx % 4 == 0,
        });
    }
    out
}

fn gen_fuel_vec_build_exhaust_drop(rng: &mut SeedRng) -> String {
    // Builds a refcounted Vec(int) inside a fueled function; when fuel exhausts mid-build,
    // every partially built Vec must be cleanly dropped (live_objects() == 0).
    let fuel = rng.range_u64(4, 12);
    let fb_vals = rng.int_vec(3, 10, 90);
    let fb_lit = fmt_int_arr(&fb_vals);
    let n_ok = fuel + 1;
    let n_ex = fuel + 4;
    format!(
        r#"
@fuel({fuel})
build_vec_fueled(n: int) -> [int] | #fuelExhausted {{
  seed: [int] = [];
  loop i {{
    while i < n;
    initial .xs = seed;
    xs' = xs.push(i * 3 + 7);
  }}.xs
}}

sum_vec(xs: [int]) -> int = loop i {{
  while i < xs.len;
  initial .s = 0;
  v = xs[i] else #outOfBounds -> 0;
  s' = s + v;
}}.s;

main() -> int {{
  v1 = build_vec_fueled({n_ok}) else #fuelExhausted -> {fb_lit};
  v2 = build_vec_fueled({n_ex}) else #fuelExhausted -> {fb_lit};
  sum_vec(v1) + sum_vec(v2) + v1.len + v2.len
}}
"#
    )
}

fn gen_fuel_aliased_rc2_fallback(rng: &mut SeedRng) -> String {
    // Caller retains `orig` (RC == 2 across call + fallback) and passes it to a fueled mutator.
    let fuel = rng.range_u64(4, 10);
    let init_vals = rng.int_vec(6, 5, 80);
    let arr_lit = fmt_int_arr(&init_vals);
    let n_ok = fuel;
    let n_ex = fuel + 3;
    format!(
        r#"
@fuel({fuel})
mutate_rec(k: int, xs: [int]) -> [int] | #fuelExhausted =
  if k <= 0 {{
    xs
  }} else {{
    idx = k mod 6;
    next = xs.set(idx, k * 11 + 3) else #outOfBounds -> xs;
    mutate_rec(k - 1, next)
  }};

main() -> int {{
  orig: [int] = {arr_lit};
  v_ok = mutate_rec({n_ok}, orig) else #fuelExhausted -> orig;
  v_ex = mutate_rec({n_ex}, orig) else #fuelExhausted -> orig;
  a = orig[0] else #outOfBounds -> 0;
  b = v_ok[0] else #outOfBounds -> 0;
  c = v_ex[0] else #outOfBounds -> 0;
  d = v_ok[1] else #outOfBounds -> 0;
  a + b + c + d + orig.len + v_ok.len + v_ex.len
}}
"#
    )
}

fn gen_fuel_record_and_string_recovery(rng: &mut SeedRng) -> String {
    let fuel = rng.range_u64(3, 9);
    let w1 = rng.ascii_word(4);
    let w2 = rng.ascii_word(5);
    let n_ok = fuel + 1;
    let n_ex = fuel + 3;
    format!(
        r#"
@fuel({fuel})
build_rec_fueled(n: int, prefix: Utf8String) -> {{ xs: [int], label: Utf8String }} | #fuelExhausted {{
  seed: [int] = [];
  loop i {{
    while i < n;
    initial .st = {{ xs: seed, label: prefix }};
    st' = st with {{ xs = st.xs.push(i + 10), label = st.label }};
  }}.st
}}

main() -> int {{
  fb_xs: [int] = [1, 2];
  fb = {{ xs: fb_xs, label: "{w2}" }};
  r1 = build_rec_fueled({n_ok}, "{w1}") else #fuelExhausted -> fb;
  r2 = build_rec_fueled({n_ex}, "{w1}") else #fuelExhausted -> fb;
  h1 = r1.xs[0] else #outOfBounds -> 0;
  h2 = r2.xs[0] else #outOfBounds -> 0;
  h1 + h2 + r1.xs.len * 10 + r2.xs.len * 10 + r1.label.len + r2.label.len
}}
"#
    )
}

fn gen_fuel_looped_alternating_rc_recovery(rng: &mut SeedRng) -> String {
    let fuel = rng.range_u64(4, 8);
    let rounds = rng.range_i64(5, 8);
    let seed_vals = rng.int_vec(4, 1, 30);
    let seed_lit = fmt_int_arr(&seed_vals);
    let mod_n = fuel + 4;
    format!(
        r#"
@fuel({fuel})
try_grow(k: int, xs: [int]) -> [int] | #fuelExhausted =
  if k <= 0 {{
    xs
  }} else {{
    try_grow(k - 1, xs.push(k * 5 + 1))
  }};

main() -> int {{
  base = {seed_lit};
  final_st = loop i {{
    while i < {rounds};
    initial .xs, .hits = (base, 0);
    steps = (i * 3 + 2) mod {mod_n};
    next = try_grow(steps, xs) else #fuelExhausted -> xs;
    xs' = next;
    hits' = hits + next.len;
  }};
  h = final_st.xs[0] else #outOfBounds -> 0;
  h + final_st.xs.len + final_st.hits
}}
"#
    )
}
