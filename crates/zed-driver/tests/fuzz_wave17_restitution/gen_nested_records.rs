//! Categories 3 & 4 (40 programs):
//! - Cat 3 (20): Nested 2D loops and multi-stage fallible pipeline restitution
//!   (monotone outcome summary join & chain composition).
//! - Cat 4 (20): Record/Tuple dismantle + `ShellRefill` (`state with { xs = state.xs.set(...)
//!   else #outOfBounds -> state.xs }`), unique vs shared records, and tuple swaps.

use super::prng::{FuzzProgram, SeedRng, fmt_int_vec};

/// Generates 20 deterministic programs for Cat 3 (nested loops & multi-stage pipelines).
pub fn generate_nested_loop_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w17_c3_nested_pipe_{idx:02}");
        let src = match idx % 4 {
            0 => gen_nested_2d_restitute_loop(rng),
            1 => gen_two_stage_fallible_pipeline(rng),
            2 => gen_nested_inner_shared_outer_unique(rng),
            _ => gen_three_arm_outcome_join_chain(rng),
        };
        out.push(FuzzProgram {
            tag,
            category: "nested_loops_pipelines",
            source: src,
            min_restitute: 1,
            min_dismantle: 0,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

/// Generates 20 deterministic programs for Cat 4 (record/tuple dismantle & `ShellRefill`).
pub fn generate_record_dismantle_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let tag = format!("w17_c4_rec_dismantle_{idx:02}");
        let src = match idx % 4 {
            0 => gen_record_shell_refill_v2(rng),
            1 => gen_record_shared_vs_unique_v1_v2(rng),
            2 => gen_record_two_vec_fields_dismantle(rng),
            _ => gen_tuple_dismantle_and_restitute(rng),
        };
        out.push(FuzzProgram {
            tag,
            category: "record_tuple_dismantle",
            source: src,
            min_restitute: 1,
            min_dismantle: 1,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_nested_2d_restitute_loop(rng: &mut SeedRng) -> String {
    let len = rng.range_usize(4, 8);
    let init = fmt_int_vec(&rng.int_vec(len, 1, 25));
    let outer = rng.range_usize(3, 6);
    let inner = rng.range_usize(4, 8);
    let span = len + 3;
    format!(
        r#"
local inner_pass(j: int, o: int, xs: Vec(int)) -> Vec(int) =
  if j <= 0 {{
    xs
  }} else {{
    idx = ((o * 3 + j) mod {span}) - 1;
    xs2 = xs.set(idx, o * 31 + j) else #outOfBounds -> xs;
    inner_pass(j - 1, o, xs2)
  }};

local outer_pass(o: int, xs: Vec(int)) -> Vec(int) =
  if o <= 0 {{
    xs
  }} else {{
    xs2 = inner_pass({inner}, o, xs);
    outer_pass(o - 1, xs2)
  }};

main() -> (int, int, int) {{
  res = outer_pass({outer}, {init});
  a = res[0] else #outOfBounds -> -1;
  b = res[res.len - 1] else #outOfBounds -> -1;
  (a, b, res.len)
}}
"#
    )
}

fn gen_two_stage_fallible_pipeline(rng: &mut SeedRng) -> String {
    let len = rng.range_usize(4, 8);
    let init = fmt_int_vec(&rng.int_vec(len, 1, 40));
    let steps = rng.range_usize(8, 16);
    let span = len + 3;
    format!(
        r#"
local stage1(xs: Vec(int), idx: int, v: int) -> Vec(int) | #outOfBounds | #negVal =
  if v < 0 {{
    #negVal
  }} else {{
    xs.set(idx, v)
  }};

local stage2(xs: Vec(int), idx: int, v: int) -> Vec(int) | #outOfBounds | #tooBig =
  if v > 200 {{
    #tooBig
  }} else {{
    xs.set(idx, v + 5)
  }};

local run_pipe(n: int, xs: Vec(int)) -> Vec(int) =
  if n <= 0 {{
    xs
  }} else {{
    v1 = if n mod 4 == 0 {{ -n }} else {{ n * 17 }};
    xs1 = stage1(xs, n mod {span}, v1) else #outOfBounds -> xs, #negVal -> xs;
    xs2 = stage2(xs1, (n + 1) mod {span}, n * 25) else #outOfBounds -> xs1, #tooBig -> xs1;
    run_pipe(n - 1, xs2)
  }};

main() -> (int, int, int) {{
  u = run_pipe({steps}, {init});
  a = u[0] else #outOfBounds -> -1;
  b = u[1] else #outOfBounds -> -1;
  (a, b, u.len)
}}
"#
    )
}

fn gen_nested_inner_shared_outer_unique(rng: &mut SeedRng) -> String {
    let len = rng.range_usize(4, 8);
    let init = fmt_int_vec(&rng.int_vec(len, 5, 45));
    let outer = rng.range_usize(3, 6);
    let span = len + 3;
    format!(
        r#"
local inner_upd(k: int, xs: Vec(int)) -> Vec(int) =
  if k <= 0 {{
    xs
  }} else {{
    xs2 = xs.set((k mod {span}) - 1, k * 11) else #outOfBounds -> xs;
    inner_upd(k - 1, xs2)
  }};

local run_nested(xs0: Vec(int)) -> (int, int, int, int) {{
  res = loop o {{
    initial .xs = xs0;
    initial .acc = 0;
    while o < {outer};
    snap = xs;
    xs' = inner_upd(5, xs);
    s0 = snap[0] else #outOfBounds -> 0;
    acc' = acc + s0;
  }};
  f0 = res.xs[0] else #outOfBounds -> -1;
  f1 = res.xs[1] else #outOfBounds -> -1;
  (res.acc, f0, f1, res.xs.len)
}}

main() -> (int, int, int, int) = run_nested({init});
"#
    )
}

fn gen_three_arm_outcome_join_chain(rng: &mut SeedRng) -> String {
    let len = rng.range_usize(4, 8);
    let init = fmt_int_vec(&rng.int_vec(len, 0, 35));
    let steps = rng.range_usize(9, 18);
    let span = len + 2;
    format!(
        r#"
local checked_write(xs: Vec(int), idx: int, v: int) -> Vec(int) | #outOfBounds | #zeroSkip | #oddSkip =
  if v == 0 {{
    #zeroSkip
  }} else if v mod 5 == 0 {{
    #oddSkip
  }} else {{
    xs.set(idx, v)
  }};

local drive(n: int, xs: Vec(int)) -> Vec(int) =
  if n <= 0 {{
    xs
  }} else {{
    v = if n mod 6 == 0 {{ 0 }} else {{ n * 3 }};
    xs2 = checked_write(xs, n mod {span}, v) else _ -> xs;
    drive(n - 1, xs2)
  }};

main() -> (int, int, int) {{
  orig = {init};
  mutated = drive({steps}, orig);
  o0 = orig[0] else #outOfBounds -> -1;
  m0 = mutated[0] else #outOfBounds -> -1;
  m1 = mutated[1] else #outOfBounds -> -1;
  (o0, m0, m1)
}}
"#
    )
}

fn gen_record_shell_refill_v2(rng: &mut SeedRng) -> String {
    let len = rng.range_usize(4, 8);
    let init = fmt_int_vec(&rng.int_vec(len, 1, 40));
    let steps = rng.range_usize(8, 18);
    let span = len + 3;
    format!(
        r#"
local loop_v2(n: int, state: {{ xs: Vec(int), count: int }}) -> {{ xs: Vec(int), count: int }} =
  if n <= 0 {{
    state
  }} else {{
    loop_v2(
      n - 1,
      state with {{
        xs = state.xs.set(n mod {span}, n * 7) else #outOfBounds -> state.xs,
        count = state.count + 1
      }}
    )
  }};

main() -> (int, int, int) {{
  st = loop_v2({steps}, {{ xs: {init}, count: 0 }});
  a = st.xs[0] else #outOfBounds -> -1;
  b = st.xs[1] else #outOfBounds -> -1;
  (a, b, st.count)
}}
"#
    )
}

fn gen_record_shared_vs_unique_v1_v2(rng: &mut SeedRng) -> String {
    let len = rng.range_usize(4, 7);
    let init = fmt_int_vec(&rng.int_vec(len, 10, 50));
    let steps = rng.range_usize(6, 14);
    let span = len + 3;
    format!(
        r#"
local loop_v1(n: int, state: {{ xs: Vec(int), tag: int }}) -> {{ xs: Vec(int), tag: int }} =
  if n <= 0 {{
    state
  }} else {{
    xs = state.xs;
    xs2 = xs.set(n mod {span}, n * 5) else #outOfBounds -> xs;
    loop_v1(n - 1, state with {{ xs = xs2, tag = state.tag + 1 }})
  }};

local loop_v2(n: int, state: {{ xs: Vec(int), tag: int }}) -> {{ xs: Vec(int), tag: int }} =
  if n <= 0 {{
    state
  }} else {{
    loop_v2(
      n - 1,
      state with {{
        xs = state.xs.set(n mod {span}, n * 5) else #outOfBounds -> state.xs,
        tag = state.tag + 1
      }}
    )
  }};

main() -> (int, int, int, int) {{
  sh = {{ xs: {init}, tag: 3 }};
  u1 = loop_v1({steps}, sh);
  u2 = loop_v2({steps}, sh);
  o0 = sh.xs[0] else #outOfBounds -> -1;
  a0 = u1.xs[0] else #outOfBounds -> -1;
  b0 = u2.xs[0] else #outOfBounds -> -1;
  (o0, a0, b0, u1.tag + u2.tag + sh.tag)
}}
"#
    )
}

fn gen_record_two_vec_fields_dismantle(rng: &mut SeedRng) -> String {
    let init_a = fmt_int_vec(&rng.int_vec(4, 1, 20));
    let init_b = fmt_int_vec(&rng.int_vec(4, 21, 40));
    let steps = rng.range_usize(6, 14);
    format!(
        r#"
local step_pair(
  n: int,
  st: {{ a: Vec(int), b: Vec(int), k: int }}
) -> {{ a: Vec(int), b: Vec(int), k: int }} =
  if n <= 0 {{
    st
  }} else {{
    step_pair(
      n - 1,
      st with {{
        a = st.a.set(n mod 7, n * 3) else #outOfBounds -> st.a,
        b = st.b.set((n + 2) mod 7, n * 4) else #outOfBounds -> st.b,
        k = st.k + 1
      }}
    )
  }};

main() -> (int, int, int) {{
  fin = step_pair({steps}, {{ a: {init_a}, b: {init_b}, k: 0 }});
  x = fin.a[0] else #outOfBounds -> -1;
  y = fin.b[1] else #outOfBounds -> -1;
  (x, y, fin.k)
}}
"#
    )
}

fn gen_tuple_dismantle_and_restitute(rng: &mut SeedRng) -> String {
    let init_a = fmt_int_vec(&rng.int_vec(4, 1, 30));
    let init_b = fmt_int_vec(&rng.int_vec(5, 31, 60));
    let steps = rng.range_usize(10, 18);
    format!(
        r#"
local set_or_keep(xs: Vec(int), idx: int, v: int) -> Vec(int) =
  xs.set(idx, v) else #outOfBounds -> xs;

local swap_and_set(n: int, pair: (Vec(int), Vec(int))) -> (Vec(int), Vec(int)) =
  if n <= 0 {{
    pair
  }} else {{
    match pair {{
      (a, b) -> {{
        a2 = set_or_keep(a, n mod 7, n * 6);
        b2 = set_or_keep(b, (n + 1) mod 8, n * 9);
        swap_and_set(n - 1, (b2, a2))
      }}
    }}
  }};

main() -> (int, int, int) {{
  sh = ({init_a}, {init_b});
  res = swap_and_set({steps}, sh);
  o = match sh {{ (a, _) -> a[0] else #outOfBounds -> -1 }};
  match res {{
    (a, b) -> {{
      a0 = a[0] else #outOfBounds -> -1;
      b0 = b[0] else #outOfBounds -> -1;
      (a0 + o, b0, a.len + b.len)
    }}
  }}
}}
"#
    )
}
