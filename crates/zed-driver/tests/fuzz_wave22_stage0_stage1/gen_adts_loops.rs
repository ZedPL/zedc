//! Categories 3 & 4 (40 programs):
//! - Cat 3 (20): ADTs, `match` (ranges, guards, OR-patterns, `is int[...]`), `else` error handlers.
//! - Cat 4 (20): `loop` (`initial`, `while`, `until`, `break`, `.acc`) & `for ... where ...` comprehensions.

use super::prng::{FuzzProgram, SeedRng};

/// Generates 20 deterministic programs exercising ADTs, `match`, `is`, and `else`.
pub fn generate_adts_match_else_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let a = rng.range_i64(-20, 40);
        let b = rng.range_i64(1, 15);
        let c = rng.range_i64(-12, 30);
        let k = rng.range_i64(2, 9);
        let src = match idx % 4 {
            0 => format!(
                r#"type Opt = #some(int) | #none;
type Res = #ok(int) | #err(int);
safe_div(x: int, y: int) -> Res = if y == 0 then #err(-7) else #ok(x div y);
wrap_pos(x: int) -> Opt = if x > 0 then #some(x * {k}) else #none;
score_res(r: Res) -> int = match r {{ #ok(v) -> v + 100, #err(code) -> code * 5 }};
unwrap_or(o: Opt, d: int) -> int = match o {{ #some(v) -> v, #none -> d }};
main() -> int {{
  r1 = score_res(safe_div({a} + 60, {b}));
  r2 = score_res(safe_div({a}, 0));
  o1 = unwrap_or(wrap_pos({b}), 11) + unwrap_or(wrap_pos(-{b}), 13);
  r1 + r2 + o1
}}
"#
            ),
            1 => format!(
                r#"type Op = #add(int) | #sub(int) | #mul(int) | #zero;
apply_op(acc: int, op: Op) -> int = match op {{
  #add(v) -> acc + v,
  #sub(v) -> acc - v,
  #mul(v) -> acc * v,
  #zero -> 0,
}};
pick_op(i: int) -> Op = match i mod 4 {{
  0 -> #add({b}),
  1 -> #mul({k}),
  2 -> #sub({c}),
  _ -> #zero,
}};
main() -> int {{
  v0 = apply_op({a}, pick_op(0));
  v1 = apply_op(v0, pick_op(1));
  v2 = apply_op(v1, pick_op(2));
  v3 = apply_op(v2, pick_op(3));
  v1 + v2 + v3 + apply_op(v3, #add({b} * 3))
}}
"#
            ),
            2 => format!(
                r#"classify_range(x: int) -> int = match x {{
  (0..=3) -> 10,
  (4..<9) -> 25,
  (10 | 15 | 20) -> 70,
  n where n < -5 -> -n * 2,
  (is int[21..=35, 50..]) -> 111,
  n -> n + {k},
}};
check_is(x: int) -> int {{
  p = if x is int[-4..=4, 10, 15..<20] {{ 30 }} else {{ 0 }};
  q = if x is int[0..=10] {{ 0 }} else {{ 5 }};
  p + q
}}
main() -> int {{
  s1 = classify_range(2) + classify_range(6) + classify_range(15) + classify_range(-9) + classify_range(28) + classify_range({a});
  s2 = check_is(3) + check_is(10) + check_is(17) + check_is({c});
  s1 + s2
}}
"#
            ),
            _ => format!(
                r#"div_guard(x: int, y: int) -> int = x div y else #divByZero -> -41;
mod_guard(x: int, y: int) -> int = x mod y else #divByZero -> -19;
arr_guard(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> -7;
main() -> int {{
  xs = [{a}, {b}, {c}, {k}];
  d1 = div_guard({a} + 40, {b}) + div_guard({a}, 0);
  m1 = mod_guard({a} + 40, {b}) + mod_guard({a}, 0);
  e1 = arr_guard(xs, 1) + arr_guard(xs, -1) + arr_guard(xs, 9);
  d1 + m1 + e1
}}
"#
            ),
        };
        out.push(FuzzProgram::single(
            "cat3_adts_match_else",
            format!("w22_c3_adt_{idx:02}"),
            src,
            idx,
        ));
    }
    out
}

/// Generates 20 deterministic programs exercising loops (`while`, `until`, `break`) & `for` comprehensions.
pub fn generate_loops_comprehensions_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let n = rng.range_i64(8, 28);
        let cap = rng.range_i64(30, 140);
        let step = rng.range_i64(2, 7);
        let bias = rng.range_i64(1, 13);
        let src = match idx % 4 {
            0 => format!(
                r#"sum_loop(n: int) -> int = loop i {{
  initial .acc = 0;
  while i < n;
  k = i + 1;
  delta = if k mod {step} == 0 {{ k * 3 }} else {{ k + {bias} }};
  acc' = acc + delta;
}}.acc;
main() -> int = sum_loop({n});
"#
            ),
            1 => format!(
                r#"capped_scan(n: int, cap: int) -> int {{
  r = loop i {{
    initial .acc = 0;
    initial .hits = 0;
    while i < n;
    if acc >= cap {{ break; }};
    if i mod 2 == 0 {{
      acc' = acc + i * {step} + {bias};
      hits' = hits + 1;
    }};
  }};
  r.acc * 10 + r.hits
}}
main() -> int = capped_scan({n}, {cap});
"#
            ),
            2 => format!(
                r#"until_growth(lim: int) -> int = loop {{
  initial v = 1;
  initial k = 0;
  v' = v * 2 + (k mod {step});
  k' = k + 1;
  until v >= lim;
  v' + k' * 100
}};
nested_grid(rows: int, cols: int) -> int = loop r {{
  initial .tot = 0;
  while r < rows;
  row_sum = loop c {{
    initial .s = 0;
    while c < cols;
    s' = s + (r + 1) * (c + 1);
  }}.s;
  tot' = tot + row_sum;
}}.tot;
main() -> int = until_growth({cap}) + nested_grid({step}, {bias});
"#
            ),
            _ => format!(
                r#"sum_arr(xs: [int]) -> int = loop i {{
  initial .acc = 0;
  while i < xs.len;
  acc' = acc + (xs[i] else #outOfBounds -> 0);
}}.acc;
main() -> int {{
  a = for x in 1..={n} where x mod 2 == 1 {{ x * {step} + {bias} }};
  b = for x in 0..<{step}, y in [3, 7, 11] {{ x * 20 + y }};
  c = for v in a where v > {bias} * 2 {{ v - 1 }};
  sum_arr(a) + sum_arr(b) + sum_arr(c) + a.len + b.len
}}
"#
            ),
        };
        out.push(FuzzProgram::single(
            "cat4_loops_comprehensions",
            format!("w22_c4_loop_{idx:02}"),
            src,
            idx,
        ));
    }
    out
}
