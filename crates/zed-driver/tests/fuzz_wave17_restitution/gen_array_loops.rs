//! Categories 1 & 2 (40 programs):
//! - Cat 1 (20): Unique `Array`/`Vec` `xs.set(i, v) else #outOfBounds -> xs`, `else _ -> xs`,
//!   chained multi-set restitution, and `pop()` Gamma tag-guard restitution loops.
//! - Cat 2 (20): Shared (`rc >= 2`) vs unique `Array`/`Vec` aliasing firewalls: diamond
//!   aliasing, mid-loop snapshot captures, and nested `Vec(Vec(int))` COW isolation.

use super::prng::{FuzzProgram, SeedRng, fmt_int_vec};

/// Generates 20 deterministic programs for Cat 1 (unique `Array`/`Vec` restitution & reuse).
pub fn generate_unique_array_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w17_c1_uniq_arr_{idx:02}");
        let src = match idx % 4 {
            0 => gen_tailrec_set_oob_mix(rng),
            1 => gen_loop_set_wildcard_restitute(rng),
            2 => gen_chained_double_set_restitute(rng),
            _ => gen_pop_gamma_and_set_mix(rng),
        };
        out.push(FuzzProgram {
            tag,
            category: "unique_array_restitute",
            source: src,
            min_restitute: 1,
            min_dismantle: 0,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

/// Generates 20 deterministic programs for Cat 2 (shared `rc >= 2` vs unique aliasing firewalls).
pub fn generate_shared_array_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w17_c2_shared_arr_{idx:02}");
        let src = match idx % 4 {
            0 => gen_shared_vs_unique_loop(rng),
            1 => gen_diamond_alias_restitute(rng),
            2 => gen_midloop_snapshot_cow(rng),
            _ => gen_nested_vec_shared_restitute(rng),
        };
        out.push(FuzzProgram {
            tag,
            category: "shared_array_aliasing",
            source: src,
            min_restitute: 1,
            min_dismantle: 0,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_tailrec_set_oob_mix(rng: &mut SeedRng) -> String {
    let len = rng.range_usize(4, 10);
    let init = fmt_int_vec(&rng.int_vec(len, -50, 50));
    let steps = rng.range_usize(12, 28);
    let mod_span = len + rng.range_usize(3, 6);
    let bias = rng.range_i64(-2, 0);
    format!(
        r#"
local step_vec(n: int, xs: Vec(int)) -> Vec(int) =
  if n <= 0 {{
    xs
  }} else {{
    idx = (n mod {mod_span}) + ({bias});
    xs2 = xs.set(idx, n * 7 + idx) else #outOfBounds -> xs;
    step_vec(n - 1, xs2)
  }};

main() -> (int, int, int) {{
  u = step_vec({steps}, {init});
  a = u[0] else #outOfBounds -> -999;
  b = u[u.len - 1] else #outOfBounds -> -999;
  (a, b, u.len)
}}
"#
    )
}

fn gen_loop_set_wildcard_restitute(rng: &mut SeedRng) -> String {
    let len = rng.range_usize(5, 11);
    let init = fmt_int_vec(&rng.int_vec(len, 1, 90));
    let steps = rng.range_usize(10, 24);
    let mod_span = len + 4;
    let mult = rng.range_i64(3, 11);
    format!(
        r#"
local run_wildcard(xs0: Vec(int)) -> Vec(int) =
  loop i {{
    initial .xs = xs0;
    while i < {steps};
    idx = (i * 3) mod {mod_span} - 1;
    xs' = xs.set(idx, i * {mult} + 1) else _ -> xs;
  }}.xs;

main() -> (int, int, int) {{
  res = run_wildcard({init});
  first = res[0] else #outOfBounds -> -1;
  mid = res[res.len div 2] else #outOfBounds -> -1;
  last = res[res.len - 1] else #outOfBounds -> -1;
  (first, mid, last)
}}
"#
    )
}

fn gen_chained_double_set_restitute(rng: &mut SeedRng) -> String {
    let len = rng.range_usize(4, 9);
    let init = fmt_int_vec(&rng.int_vec(len, 0, 40));
    let steps = rng.range_usize(8, 20);
    let span_a = len + 3;
    let span_b = len + 5;
    format!(
        r#"
local set_or_keep(xs: Vec(int), idx: int, v: int) -> Vec(int) =
  xs.set(idx, v) else #outOfBounds -> xs;

local double_step(n: int, xs: Vec(int)) -> Vec(int) =
  if n <= 0 {{
    xs
  }} else {{
    i1 = (n mod {span_a}) - 1;
    xs1 = set_or_keep(xs, i1, n * 5);
    i2 = (n * 2) mod {span_b};
    xs2 = xs1.set(i2, n * 11 + 2) else #outOfBounds -> xs1;
    double_step(n - 1, xs2)
  }};

main() -> (int, int, int) {{
  u = double_step({steps}, {init});
  s = loop i {{
    initial .acc = 0;
    while i < u.len;
    v = u[i] else #outOfBounds -> 0;
    acc' = acc + v;
  }}.acc;
  (s, u[0] else #outOfBounds -> -1, u.len)
}}
"#
    )
}

fn gen_pop_gamma_and_set_mix(rng: &mut SeedRng) -> String {
    let len = rng.range_usize(4, 9);
    let init = fmt_int_vec(&rng.int_vec(len, 5, 60));
    let steps = rng.range_usize(6, 16);
    let span = len + 3;
    format!(
        r#"
local pop_or_keep(s: Vec(int)) -> Vec(int) =
  match s.pop() {{
    #empty -> s,
    (rest, _) -> rest
  }};

local mix_loop(n: int, xs: Vec(int)) -> Vec(int) =
  if n <= 0 {{
    xs
  }} else {{
    xs1 = xs.set(n mod {span}, n * 13) else #outOfBounds -> xs;
    xs2 = if n mod 5 == 0 {{ pop_or_keep(xs1) }} else {{ xs1 }};
    mix_loop(n - 1, xs2)
  }};

main() -> (int, int, int) {{
  u = mix_loop({steps}, {init});
  e = pop_or_keep([]);
  h = u[0] else #outOfBounds -> -7;
  (h, u.len, e.len)
}}
"#
    )
}

fn gen_shared_vs_unique_loop(rng: &mut SeedRng) -> String {
    let len = rng.range_usize(4, 9);
    let init = fmt_int_vec(&rng.int_vec(len, 10, 80));
    let steps = rng.range_usize(8, 18);
    let span = len + 4;
    format!(
        r#"
local mutate_loop(n: int, xs: Vec(int)) -> Vec(int) =
  if n <= 0 {{
    xs
  }} else {{
    idx = (n mod {span}) - 1;
    xs2 = xs.set(idx, n * 19 + 3) else #outOfBounds -> xs;
    mutate_loop(n - 1, xs2)
  }};

main() -> (int, int, int, int) {{
  orig = {init};
  sh = mutate_loop({steps}, orig);
  o0 = orig[0] else #outOfBounds -> -1;
  o_last = orig[orig.len - 1] else #outOfBounds -> -1;
  s0 = sh[0] else #outOfBounds -> -1;
  s_last = sh[sh.len - 1] else #outOfBounds -> -1;
  (o0, o_last, s0, s_last)
}}
"#
    )
}

fn gen_diamond_alias_restitute(rng: &mut SeedRng) -> String {
    let len = rng.range_usize(4, 8);
    let init = fmt_int_vec(&rng.int_vec(len, 1, 50));
    let steps_a = rng.range_usize(6, 14);
    let steps_b = rng.range_usize(7, 15);
    let span = len + 3;
    format!(
        r#"
local bump(n: int, delta: int, xs: Vec(int)) -> Vec(int) =
  if n <= 0 {{
    xs
  }} else {{
    xs2 = xs.set(n mod {span}, n + delta) else #outOfBounds -> xs;
    bump(n - 1, delta, xs2)
  }};

main() -> (int, int, int, int) {{
  root = {init};
  left = bump({steps_a}, 100, root);
  right = bump({steps_b}, 500, root);
  r0 = root[0] else #outOfBounds -> -1;
  l0 = left[0] else #outOfBounds -> -1;
  rg0 = right[0] else #outOfBounds -> -1;
  r1 = root[1] else #outOfBounds -> -1;
  (r0, r1, l0, rg0)
}}
"#
    )
}

fn gen_midloop_snapshot_cow(rng: &mut SeedRng) -> String {
    let len = rng.range_usize(4, 8);
    let init = fmt_int_vec(&rng.int_vec(len, 2, 40));
    let steps = rng.range_usize(10, 20);
    let snap_at = steps / 2;
    let span = len + 3;
    format!(
        r#"
local run_snap(xs0: Vec(int), snap0: Vec(int)) -> (int, int, int, int) {{
  st = loop i {{
    initial .xs = xs0;
    initial .snap = snap0;
    while i < {steps};
    idx = (i mod {span}) - 1;
    xs' = xs.set(idx, i * 23 + 7) else #outOfBounds -> xs;
    snap' = if i == {snap_at} {{ xs' }} else {{ snap }};
  }};
  x0 = st.xs[0] else #outOfBounds -> -1;
  x1 = st.xs[1] else #outOfBounds -> -1;
  p0 = st.snap[0] else #outOfBounds -> -1;
  p1 = st.snap[1] else #outOfBounds -> -1;
  (x0, x1, p0, p1)
}}

main() -> (int, int, int, int) = run_snap({init}, [0]);
"#
    )
}

fn gen_nested_vec_shared_restitute(rng: &mut SeedRng) -> String {
    let r0 = fmt_int_vec(&rng.int_vec(4, 1, 30));
    let r1 = fmt_int_vec(&rng.int_vec(4, 31, 60));
    let steps = rng.range_usize(6, 14);
    format!(
        r#"
local upd_row(n: int, row: Vec(int)) -> Vec(int) =
  if n <= 0 {{
    row
  }} else {{
    row2 = row.set(n mod 7, n * 9) else #outOfBounds -> row;
    upd_row(n - 1, row2)
  }};

local run_grid(base_row: Vec(int), grid: Vec(Vec(int))) -> (int, int, int, int) {{
  row_mut = upd_row({steps}, base_row);
  grid2 = grid.set(0, row_mut) else #outOfBounds -> grid;
  grid3 = grid2.set(5, base_row) else #outOfBounds -> grid2;
  b0 = base_row[0] else #outOfBounds -> -1;
  m0 = row_mut[0] else #outOfBounds -> -1;
  g0 = grid3[0] else #outOfBounds -> base_row;
  g00 = g0[0] else #outOfBounds -> -1;
  (b0, m0, g00, grid3.len)
}}

main() -> (int, int, int, int) {{
  base_row = {r0};
  run_grid(base_row, [base_row, {r1}])
}}
"#
    )
}
