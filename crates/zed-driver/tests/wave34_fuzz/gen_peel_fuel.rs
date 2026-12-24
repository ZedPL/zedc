//! Wave 34 Categories 3 & 4 (40 deterministic adversarial Zed programs):
//! - Cat 3 (20 programs): Early exits inside counted loops (`while i < n && cond`,
//!   `until ...`, and tail-recursive loops with early return) mutating unique and
//!   shared `Bytes`/`Vec`/`String`/`Record` carriers.
//! - Cat 4 (20 programs): Nested counted loops and recursive helpers under `@fuel(k)`
//!   bounds (exact-fit, boundary exhaustion, `else #fuelExhausted` recovery, and
//!   outer/inner `@fuel` composition with `Bytes`/`Vec`/`Record` mutations).

use super::prng::{FuzzProgram, SeedRng, fmt_bytes_lit, fmt_int_arr};

/// Category 3: 20 programs stressing early exits inside counted loops mutating
/// unique and shared `Bytes`/`Vec`/`String`/`Record` values.
pub fn generate_early_exit_loop_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w34_cat3_{idx:02}");
        let audit_elf_deep = idx % 5 == 0;
        let source = match idx % 4 {
            0 => gen_cat3_while_early_exit_vec(rng, idx),
            1 => gen_cat3_while_early_exit_bytes_str(rng, idx),
            2 => gen_cat3_until_early_exit_record(rng, idx),
            _ => gen_cat3_tailrec_early_exit_mixed(rng, idx),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat3_early_exit_loop_mutations",
            source,
            audit_elf_deep,
        });
    }
    out
}

fn gen_cat3_while_early_exit_vec(rng: &mut SeedRng, variant: usize) -> String {
    let vals = rng.int_vec_range(4, 9, 1, 30);
    let arr_lit = fmt_int_arr(&vals);
    let limit = rng.range_i64(4, 14);
    let stop_at = match variant % 5 {
        0 => 0,
        1 => 1,
        2 => 2,
        3 => limit / 2,
        _ => limit + 5,
    };
    let keep_alias = variant % 2 == 1;
    let alias_term = if keep_alias {
        "  (v0[0] else #outOfBounds -> 0) + v0.len * 3"
    } else {
        "  0"
    };
    format!(
        r#"early_vec(n: int, stop_at: int, xs0: [int]) -> {{ xs: [int], steps: int }} = loop i {{
  initial .xs = xs0;
  initial .steps = 0;
  initial .done = false;
  while i < n && !done;
  hit = i >= stop_at;
  xs' = if hit {{ xs }} else {{ xs.set(i mod (xs.len + 1), i * 7 + 5) else #outOfBounds -> xs.push(i) }};
  steps' = steps + 1;
  done' = hit;
}};

main() -> int {{
  v0 = {arr_lit};
  r = early_vec({limit}, {stop_at}, v0);
  (r.xs[0] else #outOfBounds -> 0) + (r.xs[r.xs.len - 1] else #outOfBounds -> 0) * 5 + r.steps * 11 + r.xs.len * 7 + {alias_term}
}}
"#
    )
}

fn gen_cat3_while_early_exit_bytes_str(rng: &mut SeedRng, variant: usize) -> String {
    let b_lit = fmt_bytes_lit(&rng.byte_vec_range(2, 5));
    let w = rng.ascii_word_range(2, 5);
    let limit = rng.range_i64(3, 12);
    let cap_len = rng.range_i64(3, 10);
    let keep_alias = variant % 2 == 0;
    let alias_term = if keep_alias {
        "  b0.len() * 5 + s0.byte_len() * 7"
    } else {
        "  0"
    };
    format!(
        r#"early_bs(n: int, cap: int, b0: Bytes, s0: String) -> {{ b: Bytes, s: String, stopped: int }} = loop i {{
  initial .b = b0;
  initial .s = s0;
  initial .stopped = 0;
  while i < n && b.len() < cap;
  b' = b ++ Bytes((65 + i * 5) mod 122);
  s' = s ++ "k";
  stopped' = i + 1;
}};

main() -> int {{
  b0 = {b_lit};
  s0 = "{w}";
  r = early_bs({limit}, {cap_len}, b0, s0);
  gb = r.b.get(r.b.len() - 1) else #outOfBounds -> 0;
  gs = r.s.byte_at(0) else #outOfBounds -> 0;
  gb + gs + r.b.len() * 13 + r.s.len() * 17 + r.stopped * 19 + {alias_term}
}}
"#
    )
}

fn gen_cat3_until_early_exit_record(rng: &mut SeedRng, variant: usize) -> String {
    let vals = rng.int_vec_range(3, 6, 1, 20);
    let arr_lit = fmt_int_arr(&vals);
    let target = rng.range_i64(15, 65);
    let max_steps = rng.range_i64(2, 10);
    let keep_alias = variant % 2 == 1;
    let alias_term = if keep_alias {
        "  st0.acc + (st0.xs[0] else #outOfBounds -> 0)"
    } else {
        "  0"
    };
    format!(
        r#"until_rec(st0: {{ xs: [int], acc: int, step: int }}, target: int, max_steps: int) -> {{ xs: [int], acc: int, step: int }} = loop {{
  initial .st = st0;
  idx = st.step mod (st.xs.len + 1);
  xs1: [int] = st.xs.set(idx, st.acc + st.step * 3) else #outOfBounds -> st.xs;
  v = xs1[0] else #outOfBounds -> 0;
  st' = st with {{ xs = xs1, acc = st.acc + v + 7, step = st.step + 1 }};
  until st'.acc >= target || st'.step >= max_steps;
}}.st;

main() -> int {{
  st0 = {{ xs: {arr_lit}, acc: 2, step: 0 }};
  fin = until_rec(st0, {target}, {max_steps});
  fin.acc + fin.step * 23 + (fin.xs[fin.xs.len - 1] else #outOfBounds -> 0) + {alias_term}
}}
"#
    )
}

fn gen_cat3_tailrec_early_exit_mixed(rng: &mut SeedRng, variant: usize) -> String {
    let vals = rng.int_vec_range(3, 7, -10, 25);
    let arr_lit = fmt_int_arr(&vals);
    let b_lit = fmt_bytes_lit(&rng.byte_vec_range(2, 4));
    let n = rng.range_i64(3, 12);
    let threshold = rng.range_i64(0, n + 2);
    let keep_alias = variant % 2 == 0;
    let alias_term = if keep_alias {
        "  (xs0[0] else #outOfBounds -> 0) + b0.len()"
    } else {
        "  0"
    };
    format!(
        r#"tail_exit(i: int, n: int, thresh: int, xs: [int], b: Bytes) -> int =
  if i >= n || i >= thresh {{
    (xs[0] else #outOfBounds -> 0) + (b.get(b.len() - 1) else #outOfBounds -> 0) + xs.len * 11 + b.len() * 7 + i * 3
  }} else {{
    xs1: [int] = xs.set(i mod (xs.len + 2) - 1, i * 9 + 4) else #outOfBounds -> xs;
    b1 = b ++ Bytes((i * 7 + 48) mod 251);
    tail_exit(i + 1, n, thresh, xs1, b1)
  }};

main() -> int {{
  xs0 = {arr_lit};
  b0 = {b_lit};
  tail_exit(0, {n}, {threshold}, xs0, b0) + {alias_term}
}}
"#
    )
}

/// Category 4: 20 programs stressing nested counted loops and recursive helpers
/// under `@fuel(k)` bounds (exact-fit, boundary exhaustion, `else #fuelExhausted`
/// recovery, and mutations of `Bytes`/`Vec`/`String`/`Record`).
pub fn generate_nested_fuel_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w34_cat4_{idx:02}");
        let audit_elf_deep = idx % 5 == 0;
        let source = match idx % 4 {
            0 => gen_cat4_nested_fuel_loops_exact_and_exhaust(rng, idx),
            1 => gen_cat4_fuel_vec_bytes_mutation(rng, idx),
            2 => gen_cat4_fuel_mutual_scc_and_loop(rng, idx),
            _ => gen_cat4_fuel_outer_inner_record(rng, idx),
        };
        out.push(FuzzProgram {
            tag,
            category: "cat4_nested_loops_under_fuel",
            source,
            audit_elf_deep,
        });
    }
    out
}

fn gen_cat4_nested_fuel_loops_exact_and_exhaust(rng: &mut SeedRng, variant: usize) -> String {
    let inner_fuel = rng.range_i64(2, 6);
    let outer_fuel = rng.range_i64(3, 7);
    let outer_fit = outer_fuel;
    let outer_over = outer_fuel + 2;
    let inner_fit = inner_fuel;
    let inner_over = inner_fuel + 2;
    let mult = rng.range_i64(2, 7) + (variant as i64 % 3);
    format!(
        r#"@fuel({inner_fuel})
inner_fueled(m: int, seed: int) -> int | #fuelExhausted = loop j {{
  initial .acc = seed;
  while j < m;
  acc' = acc + j * {mult} + 1;
}}.acc;

@fuel({outer_fuel})
outer_fueled(n: int, m: int) -> int | #fuelExhausted = loop i {{
  initial .tot = 0;
  while i < n;
  sub = inner_fueled(m, i) else #fuelExhausted -> 99;
  tot' = tot + sub;
}}.tot;

main() -> int {{
  a = outer_fueled({outer_fit}, {inner_fit}) else #fuelExhausted -> -10;
  b = outer_fueled({outer_fit}, {inner_over}) else #fuelExhausted -> -20;
  c = outer_fueled({outer_over}, {inner_fit}) else #fuelExhausted -> 333;
  d = outer_fueled(0, {inner_over}) else #fuelExhausted -> -40;
  e = outer_fueled(1, 1) else #fuelExhausted -> -50;
  a + b + c + d + e
}}
"#
    )
}

fn gen_cat4_fuel_vec_bytes_mutation(rng: &mut SeedRng, variant: usize) -> String {
    let fuel = rng.range_i64(3, 8);
    let vals = rng.int_vec_range(3, 6, 1, 20);
    let arr_lit = fmt_int_arr(&vals);
    let b_lit = fmt_bytes_lit(&rng.byte_vec_range(2, 4));
    let fit_n = fuel;
    let over_n = fuel + 3;
    let add_c = rng.range_i64(1, 9) + (variant as i64 % 2);
    format!(
        r#"@fuel({fuel})
fuel_mut_vb(n: int, xs0: [int], b0: Bytes) -> int | #fuelExhausted = {{
  r = loop i {{
    initial .xs = xs0;
    initial .b = b0;
    while i < n;
    xs' = xs.set(i mod (xs.len + 1), i * 3 + {add_c}) else #outOfBounds -> xs;
    b' = b ++ Bytes((65 + i) mod 122);
  }};
  (r.xs[0] else #outOfBounds -> 0) + (r.b.get(r.b.len() - 1) else #outOfBounds -> 0) + r.b.len() * 5
}};

main() -> int {{
  xs0 = {arr_lit};
  b0 = {b_lit};
  ok1 = fuel_mut_vb({fit_n}, xs0, b0) else #fuelExhausted -> -7;
  ex1 = fuel_mut_vb({over_n}, xs0, b0) else #fuelExhausted -> 777;
  z0 = fuel_mut_vb(0, xs0, b0) else #fuelExhausted -> -9;
  ok1 + ex1 + z0 + xs0.len + b0.len()
}}
"#
    )
}

fn gen_cat4_fuel_mutual_scc_and_loop(rng: &mut SeedRng, variant: usize) -> String {
    let fuel = rng.range_i64(4, 9);
    let fit_k = fuel - 1;
    let over_k = fuel + 2;
    let shift = rng.range_i64(1, 5) + (variant as i64 % 3);
    format!(
        r#"@fuel({fuel})
ping_step(k: int, acc: int) -> int | #fuelExhausted =
  if k <= 0 {{ acc + 10 }} else {{ pong_step(k - 1, acc + {shift}) }};

@fuel({fuel})
pong_step(k: int, acc: int) -> int | #fuelExhausted =
  if k <= 0 {{ acc + 20 }} else {{ ping_step(k - 1, acc + 1) }};

run_loop_over_scc(n: int) -> int = loop i {{
  initial .s = 0;
  while i < n;
  v = ping_step(if i mod 2 == 0 {{ {fit_k} }} else {{ {over_k} }}, i) else #fuelExhausted -> 55;
  s' = s + v;
}}.s;

main() -> int {{
  run_loop_over_scc(5) + (ping_step(0, 3) else #fuelExhausted -> 0)
}}
"#
    )
}

fn gen_cat4_fuel_outer_inner_record(rng: &mut SeedRng, variant: usize) -> String {
    let fuel_out = rng.range_i64(3, 6);
    let fuel_in = rng.range_i64(2, 5);
    let vals = rng.int_vec_range(2, 5, 1, 15);
    let arr_lit = fmt_int_arr(&vals);
    let w = rng.ascii_word_range(2, 4);
    let extra = (variant as i64 % 4) + 1;
    format!(
        r#"@fuel({fuel_in})
inner_rec_sum(k: int, xs: [int]) -> int | #fuelExhausted = loop j {{
  initial .acc = 0;
  while j < k;
  v = xs[j] else #outOfBounds -> {extra};
  acc' = acc + v;
}}.acc;

@fuel({fuel_out})
outer_rec_step(n: int, st0: {{ xs: [int], tag: String, tot: int }}) -> int | #fuelExhausted = {{
  fin = loop i {{
    initial .st = st0;
    while i < n;
    s = inner_rec_sum(i + 2, st.xs) else #fuelExhausted -> 41;
    xs1: [int] = st.xs.set(i mod (st.xs.len + 1), s) else #outOfBounds -> st.xs;
    st' = st with {{ xs = xs1, tag = st.tag ++ "a", tot = st.tot + s }};
  }}.st;
  fin.tot + fin.tag.byte_len() * 11 + (fin.xs[0] else #outOfBounds -> 0)
}};

main() -> int {{
  st0 = {{ xs: {arr_lit}, tag: "{w}", tot: 0 }};
  r1 = outer_rec_step({fuel_out}, st0) else #fuelExhausted -> -1;
  r2 = outer_rec_step({fuel_out} + 2, st0) else #fuelExhausted -> 222;
  r1 + r2 + st0.tag.len()
}}
"#
    )
}
