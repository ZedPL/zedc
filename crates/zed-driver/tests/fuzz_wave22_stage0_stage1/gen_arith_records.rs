//! Categories 1 & 2 (40 programs):
//! - Cat 1 (20): Arithmetic, Euclidean div/mod, bitwise, f64 SSE2, `@cryptosafe` CMOV, recursion.
//! - Cat 2 (20): Structs, anonymous records, `with { ... }` updates, tuples & destructuring.

use super::prng::{FuzzProgram, SeedRng};

/// Generates 20 deterministic programs exercising arithmetic, bitwise, f64, `@cryptosafe`, and calls.
pub fn generate_arith_ctrl_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let a = rng.range_i64(-80, 120);
        let b = rng.range_i64(2, 29);
        let c = rng.range_i64(1, 17);
        let shift = rng.range_i64(1, 5);
        let scale = rng.range_i64(3, 13);
        let src = match idx % 4 {
            0 => format!(
                r#"SCALE = {scale};
compute(x: int, y: int) -> int {{
  q = x div y else #divByZero -> 0;
  r = x mod y else #divByZero -> 0;
  bw = bitXor(bitOr(x, y), bitAnd(x + y, 63));
  sh = shl(c_abs(y), {shift}) + shr(256 + c_abs(x), {shift});
  flag = if (x >= 0) && (y != 0) then 1 else -1;
  (q * SCALE) + r + bw + sh + flag
}}
c_abs(v: int) -> int = if v < 0 then -v else v;
main() -> int = compute({a}, {b}) + compute({a} - {c}, {b} + 1);
"#
            ),
            1 => {
                let n = rng.range_i64(12, 35);
                format!(
                    r#"tail_acc(n: int, acc: int) -> int = if n <= 0 then acc else tail_acc(n - 1, acc + n * {c} - (n mod {b}));
is_even(n: int) -> int = if n == 0 then 1 else is_odd(n - 1);
is_odd(n: int) -> int = if n == 0 then 0 else is_even(n - 1);
main() -> int = tail_acc({n}, {a}) + is_even({n}) * 100 + is_odd({n} + 1) * 10;
"#
                )
            }
            2 => {
                let f1 = rng.range_i64(3, 25);
                let f2 = rng.range_i64(2, 15);
                format!(
                    r#"f64_mix(a: f64, b: f64) -> f64 {{
  s = a + b;
  d = s - 0.75;
  p = d * 1.5;
  q = p / 0.5;
  if q > 4.0 && a != b then q - b else q + a
}}
main() -> int {{
  x = f64_mix(f64({f1}) + 0.25, f64({f2}) + 0.5);
  xi = int(x * 100.0) else #notFinite -> -1;
  cmp = (if x >= 0.0 then 1 else 0) * 10 + (if f64({f1}) < f64({f2}) then 1 else 0);
  xi + cmp + ({a} mod {b})
}}
"#
                )
            }
            _ => format!(
                r#"@cryptosafe
ct_pick(cond: int[-100000..=100000] with taint(#secret), x: int[-100000..=100000] with taint(#secret), y: int[-100000..=100000] with taint(#secret)) -> int = if cond != 0 then x else y;
branch_score(v: int) -> int {{
  if v < -20 {{ -v * 2 }} else if v == 0 {{ 99 }} else if v > 30 {{ v + {scale} }} else {{ v * 3 - {c} }}
}}
main() -> int = ct_pick(1, {a} + 50, {b}) + ct_pick(0, {a}, {b} * {scale}) + branch_score({a}) + branch_score({b});
"#
            ),
        };
        out.push(FuzzProgram::single(
            "cat1_arith_ctrl",
            format!("w22_c1_arith_{idx:02}"),
            src,
            idx,
        ));
    }
    out
}

/// Generates 20 deterministic programs exercising structs, anonymous records, `with`, and tuples.
pub fn generate_records_tuples_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let x0 = rng.range_i64(-30, 50);
        let y0 = rng.range_i64(-25, 45);
        let z0 = rng.range_i64(1, 20);
        let dx = rng.range_i64(1, 11);
        let dy = rng.range_i64(-7, 9);
        let src = match idx % 4 {
            0 => format!(
                r#"struct Vec3 {{ x: int, y: int, z: int }}
shift_vec(v: Vec3, dx: int, dy: int) -> Vec3 = v with {{ x = v.x + dx, y = v.y + dy }};
dot_self(v: Vec3) -> int = v.x * v.x + v.y * v.y + v.z * v.z;
main() -> int {{
  v0 = Vec3(x: {x0}, y: {y0}, z: {z0});
  v1 = shift_vec(v0, {dx}, {dy});
  v2 = v1 with {{ z = v1.z * 2 + 1 }};
  dot_self(v2) - dot_self(v0)
}}
"#
            ),
            1 => format!(
                r#"struct Inner {{ a: int, b: int }}
struct Outer {{ head: Inner, weight: int }}
bump_outer(o: Outer, k: int) -> Outer = o with {{
  head = o.head with {{ a = o.head.a + k, b = o.head.b * 2 }},
  weight = o.weight + 1,
}};
main() -> int {{
  o0 = Outer(head: Inner(a: {x0}, b: {y0}), weight: {z0});
  o1 = bump_outer(o0, {dx});
  o2 = bump_outer(o1, {dy});
  o2.head.a * 7 + o2.head.b * 3 + o2.weight * 11
}}
"#
            ),
            2 => format!(
                r#"swap_scale(p: (int, int), k: int) -> (int, int, int) {{
  (a, b) = p;
  (b * k, a + k, a * b)
}}
main() -> int {{
  t0 = ({x0}, {y0});
  t1 = swap_scale(t0, {dx});
  (p, q, r) = t1;
  p + q * 2 + r + t1[0] - t1[1] + t0[0]
}}
"#
            ),
            _ => format!(
                r#"struct Boxed {{ tag: int, val: int }}
eval_rec(a: int, b: int) -> int {{
  r0 = {{ lo: a, hi: b, span: b - a }};
  r1 = r0 with {{ hi = r0.hi + {dx}, span = (r0.hi + {dx}) - r0.lo }};
  pair = (Boxed(tag: {z0}, val: r1.lo + r1.hi), r1.span);
  (bx, sp) = pair;
  bx2 = bx with {{ val = bx.val + sp * 2 }};
  bx2.tag * 100 + bx2.val + r0.lo
}}
main() -> int = eval_rec({x0}, {y0});
"#
            ),
        };
        out.push(FuzzProgram::single(
            "cat2_records_tuples",
            format!("w22_c2_rec_{idx:02}"),
            src,
            idx,
        ));
    }
    out
}
