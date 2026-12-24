//! Category 1 (20 programs): `@fuel(n)` across counted `Theta` loops directly
//! guarding Bug #12 against unroll/peel/loop-nest/fusion regressions.
//! Category 2 (20 programs): `@fuel(n)` mutual-recursion SCCs (2-node, 3-node,
//! branching accumulators, and multi-SCC modules).

use super::prng::{FuzzProgram, SeedRng, fmt_int_arr};

/// Category 1: 20 seeded programs testing `@fuel(n)` step accounting on counted `Theta` loops
/// (exact ok vs exhaust boundaries at 4x/8x trip counts, nested counted loops, multi-accumulator
/// loops, and array-reduction loops).
pub fn generate_fuel_counted_theta_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let variant = idx % 4;
        let source = match variant {
            0 => gen_counted_unroll_boundary(rng),
            1 => gen_nested_counted_theta(rng),
            2 => gen_multi_accum_theta_peel(rng),
            _ => gen_array_reduction_theta_fusion(rng),
        };
        out.push(FuzzProgram {
            tag: format!("w32_c1_fuel_theta_{idx:02}"),
            category: "cat1_fuel_counted_theta",
            source,
            expect_fuel_limits: true,
            expect_cryptosafe: false,
            audit_elf_deep: idx % 4 == 0,
        });
    }
    out
}

fn gen_counted_unroll_boundary(rng: &mut SeedRng) -> String {
    // Choose fuel around multiples of 4 and 8 so 4x loop unrolling would distort back-edge count.
    let mult = rng.range_u64(2, 10);
    let tweak = rng.range_u64(0, 2);
    let fuel = mult * 4 + tweak;
    let mul = rng.range_i64(2, 9);
    let bias = rng.range_i64(1, 13);
    let fb_ok = rng.range_i64(100, 300);
    let fb_ex = rng.range_i64(500, 900);
    let n_under = fuel;
    let n_exact = fuel + 1;
    let n_over = fuel + 2;
    let n_far = fuel + 7;
    format!(
        r#"
@fuel({fuel})
counted_sum(n: int) -> int | #fuelExhausted = loop t {{
  while t < n;
  initial .s = 0;
  s' = (s + t * {mul} + {bias}) mod 1000003;
}}.s;

main() -> int {{
  a = counted_sum({n_under}) else #fuelExhausted -> {fb_ok};
  b = counted_sum({n_exact}) else #fuelExhausted -> {fb_ok};
  c = counted_sum({n_over}) else #fuelExhausted -> {fb_ex};
  d = counted_sum({n_far}) else #fuelExhausted -> {fb_ex};
  (a + b + c + d) mod 1000003
}}
"#
    )
}

fn gen_nested_counted_theta(rng: &mut SeedRng) -> String {
    let outer_ok = rng.range_u64(3, 5);
    let inner_ok = rng.range_u64(3, 6);
    // Exact back-edges for outer_ok x inner_ok nested loops:
    // outer takes (outer_ok - 1) back-edges; each outer iter runs inner_ok iters = (inner_ok - 1)
    // back-edges. Choose a fuel budget right around that threshold to catch loop-nest distortion.
    let exact_edges = (outer_ok - 1) + outer_ok * (inner_ok - 1);
    let fuel = exact_edges + rng.range_u64(1, 4);
    let weight = rng.range_i64(2, 7);
    let fb1 = rng.range_i64(1000, 2000);
    let fb2 = rng.range_i64(3000, 4000);
    let outer_over = outer_ok + 3;
    let inner_over = inner_ok + 3;
    format!(
        r#"
@fuel({fuel})
nested_grid(rows: int, cols: int) -> int | #fuelExhausted = loop i {{
  while i < rows;
  initial .acc = 0;
  row_sum = loop j {{
    while j < cols;
    initial .rs = 0;
    rs' = rs + (i + 1) * {weight} + j;
  }}.rs;
  acc' = (acc + row_sum) mod 1000003;
}}.acc;

main() -> int {{
  a = nested_grid({outer_ok}, {inner_ok}) else #fuelExhausted -> {fb1};
  b = nested_grid({outer_over}, {inner_over}) else #fuelExhausted -> {fb2};
  c = nested_grid(1, {inner_ok}) else #fuelExhausted -> {fb1};
  (a + b + c) mod 1000003
}}
"#
    )
}

fn gen_multi_accum_theta_peel(rng: &mut SeedRng) -> String {
    let fuel = rng.range_u64(7, 25);
    let k1 = rng.range_i64(3, 11);
    let k2 = rng.range_i64(2, 9);
    let fb1 = rng.range_i64(200, 500);
    let fb2 = rng.range_i64(600, 950);
    let n_exact = fuel + 1;
    let n_over = fuel + 2;
    format!(
        r#"
@fuel({fuel})
multi_acc_loop(n: int) -> int | #fuelExhausted {{
  st = loop t {{
    while t < n;
    initial .s, .p, .c = (0, 1, 0);
    s' = (s + t * {k1} + 1) mod 1000003;
    p' = (p + s + {k2}) mod 1000003;
    c' = c + (if t mod 2 == 0 then 1 else 2);
  }};
  (st.s + st.p + st.c) mod 1000003
}}

main() -> int {{
  a = multi_acc_loop({n_exact}) else #fuelExhausted -> {fb1};
  b = multi_acc_loop({n_over}) else #fuelExhausted -> {fb2};
  c = multi_acc_loop(0) else #fuelExhausted -> {fb1};
  (a + b + c) mod 1000003
}}
"#
    )
}

fn gen_array_reduction_theta_fusion(rng: &mut SeedRng) -> String {
    let len = rng.range_usize(8, 16);
    let vals = rng.int_vec(len, 1, 40);
    let arr_lit = fmt_int_arr(&vals);
    let fuel = rng.range_u64(5, (len as u64) - 2);
    let scale = rng.range_i64(2, 7);
    let fb_ok = rng.range_i64(70, 190);
    let fb_ex = rng.range_i64(400, 800);
    let n_ok = fuel + 1;
    let n_ex = fuel + 2;
    format!(
        r#"
@fuel({fuel})
scan_prefix(xs: [int], limit: int) -> int | #fuelExhausted = loop i {{
  while i < limit;
  initial .acc = 0;
  v = xs[i] else #outOfBounds -> 0;
  acc' = (acc + v * {scale} + i) mod 1000003;
}}.acc;

main() -> int {{
  xs = {arr_lit};
  a = scan_prefix(xs, {n_ok}) else #fuelExhausted -> {fb_ok};
  b = scan_prefix(xs, {n_ex}) else #fuelExhausted -> {fb_ex};
  c = scan_prefix(xs, xs.len) else #fuelExhausted -> {fb_ex};
  (a + b + c) mod 1000003
}}
"#
    )
}

/// Category 2: 20 seeded programs testing `@fuel(n)` across mutual-recursion SCCs
/// (2-node ping/pong, 3-node ring, branching payload SCCs, and dual-SCC modules).
pub fn generate_fuel_mutual_scc_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let variant = idx % 4;
        let source = match variant {
            0 => gen_two_node_scc(rng),
            1 => gen_three_node_ring_scc(rng),
            2 => gen_branching_payload_scc(rng),
            _ => gen_dual_independent_sccs(rng),
        };
        out.push(FuzzProgram {
            tag: format!("w32_c2_fuel_scc_{idx:02}"),
            category: "cat2_fuel_mutual_scc",
            source,
            expect_fuel_limits: true,
            expect_cryptosafe: false,
            audit_elf_deep: idx % 4 == 0,
        });
    }
    out
}

fn gen_two_node_scc(rng: &mut SeedRng) -> String {
    let fuel = rng.range_u64(4, 14);
    let base_a = rng.range_i64(10, 50);
    let base_b = rng.range_i64(60, 120);
    let fb = rng.range_i64(700, 999);
    let over = fuel + 1;
    format!(
        r#"
@fuel({fuel})
ping(n: int) -> int | #fuelExhausted =
  if n <= 0 {{ {base_a} }} else {{ pong(n - 1) }};

@fuel({fuel})
pong(n: int) -> int | #fuelExhausted =
  if n <= 0 {{ {base_b} }} else {{ ping(n - 1) }};

main() -> int {{
  a = ping({fuel}) else #fuelExhausted -> {fb};
  b = ping({over}) else #fuelExhausted -> {fb};
  c = pong({fuel}) else #fuelExhausted -> {fb};
  d = pong({over}) else #fuelExhausted -> {fb};
  a + b + c + d
}}
"#
    )
}

fn gen_three_node_ring_scc(rng: &mut SeedRng) -> String {
    let fuel = rng.range_u64(5, 15);
    let a_val = rng.range_i64(11, 33);
    let b_val = rng.range_i64(44, 77);
    let c_val = rng.range_i64(88, 120);
    let fb = rng.range_i64(500, 899);
    let over = fuel + 1;
    format!(
        r#"
@fuel({fuel})
ring_a(n: int, acc: int) -> int | #fuelExhausted =
  if n <= 0 {{ acc + {a_val} }} else {{ ring_b(n - 1, acc + 3) }};

@fuel({fuel})
ring_b(n: int, acc: int) -> int | #fuelExhausted =
  if n <= 0 {{ acc + {b_val} }} else {{ ring_c(n - 1, acc + 5) }};

@fuel({fuel})
ring_c(n: int, acc: int) -> int | #fuelExhausted =
  if n <= 0 {{ acc + {c_val} }} else {{ ring_a(n - 1, acc + 7) }};

main() -> int {{
  r1 = ring_a({fuel}, 0) else #fuelExhausted -> {fb};
  r2 = ring_a({over}, 0) else #fuelExhausted -> {fb};
  r3 = ring_b({fuel}, 1) else #fuelExhausted -> {fb};
  r4 = ring_c({over}, 2) else #fuelExhausted -> {fb};
  r1 + r2 + r3 + r4
}}
"#
    )
}

fn gen_branching_payload_scc(rng: &mut SeedRng) -> String {
    let fuel = rng.range_u64(6, 16);
    let add_ev = rng.range_i64(2, 11);
    let add_od = rng.range_i64(3, 13);
    let fb = rng.range_i64(400, 750);
    let ok_n = fuel;
    let ex_n = fuel + 2;
    format!(
        r#"
@fuel({fuel})
ev_step(n: int, acc: int) -> int | #fuelExhausted =
  if n <= 0 {{
    acc
  }} else if n mod 2 == 0 {{
    od_step(n - 1, acc + {add_ev})
  }} else {{
    ev_step(n - 1, acc + 1)
  }};

@fuel({fuel})
od_step(n: int, acc: int) -> int | #fuelExhausted =
  if n <= 0 {{
    acc + 100
  }} else {{
    ev_step(n - 1, acc + {add_od})
  }};

main() -> int {{
  x = ev_step({ok_n}, 0) else #fuelExhausted -> {fb};
  y = ev_step({ex_n}, 0) else #fuelExhausted -> {fb};
  z = od_step({ok_n}, 5) else #fuelExhausted -> {fb};
  x + y + z
}}
"#
    )
}

fn gen_dual_independent_sccs(rng: &mut SeedRng) -> String {
    let f1 = rng.range_u64(4, 10);
    let f2 = rng.range_u64(6, 14);
    let fb1 = rng.range_i64(111, 222);
    let fb2 = rng.range_i64(333, 444);
    let f1_over = f1 + 1;
    let f2_over = f2 + 1;
    format!(
        r#"
@fuel({f1})
scc1_a(n: int) -> int | #fuelExhausted =
  if n <= 0 {{ 17 }} else {{ scc1_b(n - 1) }};

@fuel({f1})
scc1_b(n: int) -> int | #fuelExhausted =
  if n <= 0 {{ 29 }} else {{ scc1_a(n - 1) }};

@fuel({f2})
scc2_x(n: int, s: int) -> int | #fuelExhausted =
  if n <= 0 {{ s + 7 }} else {{ scc2_y(n - 1, s + n) }};

@fuel({f2})
scc2_y(n: int, s: int) -> int | #fuelExhausted =
  if n <= 0 {{ s + 13 }} else {{ scc2_x(n - 1, s + 2) }};

main() -> int {{
  a = scc1_a({f1}) else #fuelExhausted -> {fb1};
  b = scc1_a({f1_over}) else #fuelExhausted -> {fb1};
  c = scc2_x({f2}, a) else #fuelExhausted -> {fb2};
  d = scc2_x({f2_over}, b) else #fuelExhausted -> {fb2};
  a + b + c + d
}}
"#
    )
}
