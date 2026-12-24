//! Family 2 (`closure_defunc`): multi-variant closure switches with asymmetric
//! capture counts (`0, 1, 2, 3, 5` captures), mixing scalar and RC-managed heap
//! captures (`[int]`, records), factory closures, stream pipelines, and
//! `MayFailPure` `#divByZero` closures under `ZED_RT_ASSERT_UNIQUE=1`.

use super::{FuzzCase, Rng};

/// Generates `count` adversarial `closure_defunc` programs.
#[must_use]
pub fn generate(base_seed: u64, count: usize) -> Vec<FuzzCase> {
    let mut rng = Rng::new(base_seed);
    (0..count)
        .map(|idx| {
            let seed = rng.next_u64();
            let mut sub = Rng::new(seed);
            let source = match idx % 4 {
                0 => gen_five_way_asym_scalar_switch(&mut sub),
                1 => gen_five_way_asym_heap_switch(&mut sub),
                2 => gen_factory_pipeline_asym_switch(&mut sub),
                _ => gen_asym_mayfail_closure_switch(&mut sub),
            };
            FuzzCase {
                seed,
                family: "closure_defunc_asym_switch",
                name: format!("w21_defunc_{idx:03}"),
                source,
            }
        })
        .collect()
}

fn gen_five_way_asym_scalar_switch(rng: &mut Rng) -> String {
    let a = rng.i64_range(1, 9);
    let b = rng.i64_range(2, 11);
    let c = rng.i64_range(3, 13);
    let d = rng.i64_range(4, 15);
    let e = rng.i64_range(5, 17);
    let n = rng.i64_range(8, 24);
    format!(
        r#"
local run_asym(sel: int, a: int, b: int, c: int, d: int, e: int, n: int) -> int {{
  op: int -> int =
    if sel == 0 {{
      // 0 captures
      (x -> x * 3 + 1)
    }} else if sel == 1 {{
      // 1 capture
      (x -> x + a)
    }} else if sel == 2 {{
      // 2 captures
      (x -> a * x + b)
    }} else if sel == 3 {{
      // 3 captures
      (x -> a * x + b - c)
    }} else {{
      // 5 captures
      (x -> (a * x + b) + (c - d) + e)
    }};
  loop i {{
    initial .acc = 0;
    while i < n;
    acc' = acc + op(i);
  }}.acc
}}

main() -> int {{
  r0 = run_asym(0, {a}, {b}, {c}, {d}, {e}, {n});
  r1 = run_asym(1, {a}, {b}, {c}, {d}, {e}, {n});
  r2 = run_asym(2, {a}, {b}, {c}, {d}, {e}, {n});
  r3 = run_asym(3, {a}, {b}, {c}, {d}, {e}, {n});
  r5 = run_asym(4, {a}, {b}, {c}, {d}, {e}, {n});
  r0 + r1 * 2 + r2 * 3 + r3 * 5 + r5 * 7
}}
"#
    )
}

fn gen_five_way_asym_heap_switch(rng: &mut Rng) -> String {
    let n = rng.i64_range(6, 16);
    let k1 = rng.i64_range(2, 9);
    let k2 = rng.i64_range(3, 11);
    format!(
        r#"
type Bias = {{ lo: int, hi: int }};

local eval_heap_switch(sel: int, xs: [int], ys: [int], bias: Bias, k1: int, k2: int) -> int {{
  f: int -> int =
    if sel == 0 {{
      // 0 captures
      (i -> i * 2 + 5)
    }} else if sel == 1 {{
      // 1 heap capture ([int])
      (i -> xs[i] else #outOfBounds -> 0)
    }} else if sel == 2 {{
      // 2 captures (heap [int] + scalar)
      (i -> (xs[i] else #outOfBounds -> 0) + k1)
    }} else if sel == 3 {{
      // 3 captures (heap [int] + record + scalar)
      (i -> (xs[i] else #outOfBounds -> 0) + bias.lo + k2)
    }} else {{
      // 5 captures (two heap arrays + record + two scalars)
      (i -> (xs[i] else #outOfBounds -> 0)
        + (ys[i] else #outOfBounds -> 0)
        + bias.hi + k1 - k2)
    }};
  loop i {{
    initial .tot = 0;
    while i < {n};
    tot' = tot + f(i);
  }}.tot
}}

main() -> int {{
  xs = loop i {{
    initial .a: [int] = [];
    while i < {n};
    a' = a.push(i * {k1} + 1);
  }}.a;
  ys = loop i {{
    initial .a: [int] = [];
    while i < {n};
    a' = a.push(i * {k2} + 3);
  }}.a;
  bias: Bias = {{ .lo = {k1}; .hi = {k2}; }};
  s0 = eval_heap_switch(0, xs, ys, bias, {k1}, {k2});
  s1 = eval_heap_switch(1, xs, ys, bias, {k1}, {k2});
  s2 = eval_heap_switch(2, xs, ys, bias, {k1}, {k2});
  s3 = eval_heap_switch(3, xs, ys, bias, {k1}, {k2});
  s5 = eval_heap_switch(4, xs, ys, bias, {k1}, {k2});
  s0 + s1 + s2 + s3 + s5 + xs.len + ys.len
}}
"#
    )
}

fn gen_factory_pipeline_asym_switch(rng: &mut Rng) -> String {
    let n = rng.i64_range(12, 32);
    let a = rng.i64_range(2, 7);
    let b = rng.i64_range(1, 9);
    let c = rng.i64_range(3, 11);
    let d = rng.i64_range(2, 8);
    let e = rng.i64_range(5, 13);
    format!(
        r#"
local mk0() -> int -> int = x -> x + 11;
local mk1(a: int) -> int -> int = x -> x * a;
local mk2(a: int, b: int) -> int -> int = x -> x * a + b;
local mk3(a: int, b: int, c: int) -> int -> int = x -> (x + a) * b - c;
local mk5(a: int, b: int, c: int, d: int, e: int) -> int -> int =
  x -> (x * a + b) + (c * d - e);

local run_pipe(mode: int, n: int) -> int {{
  fn_op: int -> int =
    if mode == 0 {{ mk0() }}
    else if mode == 1 {{ mk1({a}) }}
    else if mode == 2 {{ mk2({a}, {b}) }}
    else if mode == 3 {{ mk3({a}, {b}, {c}) }}
    else {{ mk5({a}, {b}, {c}, {d}, {e}) }};
  (0..<n)
    .where(x -> x mod 2 == 0)
    .whereMap(x -> {{
      y = fn_op(x);
      if y mod 3 != 0 {{ y }} else {{ #none }}
    }})
    .fold(0, (acc, v) -> acc + v)
}}

main() -> int {{
  run_pipe(0, {n}) + run_pipe(1, {n}) + run_pipe(2, {n}) + run_pipe(3, {n}) + run_pipe(4, {n})
}}
"#
    )
}

fn gen_asym_mayfail_closure_switch(rng: &mut Rng) -> String {
    let n = rng.i64_range(6, 18);
    let d1 = rng.i64_range(1, 5);
    let d2 = rng.i64_range(2, 6);
    let c1 = rng.i64_range(1, 9);
    let c2 = rng.i64_range(2, 11);
    let c3 = rng.i64_range(3, 13);
    format!(
        r#"
local run_div_switch(sel: int, d1: int, d2: int, c1: int, c2: int, c3: int, n: int) -> int {{
  op: int -> (int | #divByZero) =
    if sel == 0 {{
      // 0 captures
      (x -> (x + 7) div (x mod 3))
    }} else if sel == 1 {{
      // 1 capture
      (x -> (x + c1) div (x - d1))
    }} else if sel == 2 {{
      // 2 captures
      (x -> (x * c1 + c2) div (x - d2))
    }} else if sel == 3 {{
      // 3 captures
      (x -> (x * c1 + c2 + c3) div ((x + d1) mod 4))
    }} else {{
      // 5 captures
      (x -> (x * c1 + c2 - c3 + d1) div ((x + d2) mod 5))
    }};
  loop i {{
    initial .acc = 0;
    while i < n;
    v = op(i) else #divByZero -> -(i + 1);
    acc' = acc + v;
  }}.acc
}}

main() -> int {{
  a0 = run_div_switch(0, {d1}, {d2}, {c1}, {c2}, {c3}, {n});
  a1 = run_div_switch(1, {d1}, {d2}, {c1}, {c2}, {c3}, {n});
  a2 = run_div_switch(2, {d1}, {d2}, {c1}, {c2}, {c3}, {n});
  a3 = run_div_switch(3, {d1}, {d2}, {c1}, {c2}, {c3}, {n});
  a5 = run_div_switch(4, {d1}, {d2}, {c1}, {c2}, {c3}, {n});
  a0 + a1 + a2 + a3 + a5
}}
"#
    )
}
