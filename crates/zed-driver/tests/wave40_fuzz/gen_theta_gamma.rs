//! Wave 40 Categories 1 & 2 (40 programs):
//! - Cat 1 (20 programs): Dense `Theta` loops (`vjp`/`grad`/`jvp`) over scalar and
//!   array-carrying recurrences, nested loops, and smooth nonlinearities.
//! - Cat 2 (20 programs): `Gamma` branches (`if`/`else`, nested `Gamma` inside `Theta`,
//!   multi-branch piecewise smooth functions) through `vjp`/`grad`/`jvp`.

use super::prng::{FdSpec, FuzzProgram, SeedRng};

fn fmt_arr(vals: &[f64]) -> String {
    let inner: Vec<String> = vals.iter().map(|v| SeedRng::fmt_f64(*v)).collect();
    format!("[{}]", inner.join(", "))
}

/// Cat 1: 20 dense `Theta` loop programs testing `vjp`, `grad`, and `jvp`.
pub fn generate_dense_theta_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for i in 0..20_usize {
        let variant = i % 4;
        let x = rng.smooth_f64();
        let y = rng.smooth_f64();
        let dx = rng.probe_f64();
        let dy = rng.probe_f64();
        let u = rng.probe_f64();
        let c1 = rng.pos_coeff();
        let c2 = rng.pos_coeff();
        let steps = 4 + rng.range_usize(6);
        let (sx, sy, sdx, sdy, su) = (
            SeedRng::fmt_f64(x),
            SeedRng::fmt_f64(y),
            SeedRng::fmt_f64(dx),
            SeedRng::fmt_f64(dy),
            SeedRng::fmt_f64(u),
        );
        let (sc1, sc2) = (SeedRng::fmt_f64(c1), SeedRng::fmt_f64(c2));

        let (source, fd_spec) = match variant {
            0 => {
                // Scalar coupled 2-state dense Theta recurrence.
                let src = format!(
                    r#"
primal(x: f64, y: f64) -> f64 {{
  st = loop k {{
    initial .a = x;
    initial .b = y;
    while k < {steps};
    na = 0.72 * a + 0.15 * b + 0.08 * a * b / (1.0 + a * a);
    nb = 0.68 * b - 0.12 * a + 0.05 * {sc1} * (a * a + 1.0);
    a' = na;
    b' = nb;
  }};
  st.a * st.a * {sc1} + st.b * {sc2}
}}

run_grad(x: f64, y: f64) -> [f64] {{ (gx, gy) = grad(primal, x, y); [gx, gy] }}
run_vjp(x: f64, y: f64, u: f64) -> [f64] {{ (p, vg) = vjp(primal, x, y, u); (vx, vy) = vg; [p, vx, vy] }}
run_jvp(x: f64, y: f64, dx: f64, dy: f64) -> [f64] {{ (p, dj) = jvp(primal, x, y, dx, dy); [p, dj] }}

main() -> f64 {{
  g = run_grad({sx}, {sy});
  v = run_vjp({sx}, {sy}, {su});
  j = run_jvp({sx}, {sy}, {sdx}, {sdy});
  (v[0] else #outOfBounds -> 0.0) + (g[0] else #outOfBounds -> 0.0) + (g[1] else #outOfBounds -> 0.0) + (v[1] else #outOfBounds -> 0.0) + (v[2] else #outOfBounds -> 0.0) + (j[1] else #outOfBounds -> 0.0)
}}
"#
                );
                (src, FdSpec::Scalar2 { x, y, dx, dy, u })
            }
            1 => {
                // Nested Theta loops with smooth rational/exp kernel.
                let outer = 3 + rng.range_usize(3);
                let inner = 2 + rng.range_usize(3);
                let src = format!(
                    r#"
primal(x: f64, y: f64) -> f64 {{
  loop i {{
    initial .acc = x * 0.5 + y * 0.3;
    while i < {outer};
    sub = loop j {{
      initial .t = acc * 0.6 + y * 0.2;
      while j < {inner};
      t' = t * 0.75 + (x * {sc1}) / (2.0 + t * t);
    }}.t;
    acc' = acc * 0.5 + sub * 0.4 + 0.05 * exp(-0.25 * sub * sub);
  }}.acc
}}

run_grad(x: f64, y: f64) -> [f64] {{ (gx, gy) = grad(primal, x, y); [gx, gy] }}
run_vjp(x: f64, y: f64, u: f64) -> [f64] {{ (p, pb) = vjp(primal, x, y); (vx, vy) = pb(u); [p, vx, vy] }}
run_jvp(x: f64, y: f64, dx: f64, dy: f64) -> [f64] {{ (p, dj) = jvp(primal, x, y, dx, dy); [p, dj] }}

main() -> f64 {{
  g = run_grad({sx}, {sy});
  v = run_vjp({sx}, {sy}, {su});
  j = run_jvp({sx}, {sy}, {sdx}, {sdy});
  (v[0] else #outOfBounds -> 0.0) + (g[0] else #outOfBounds -> 0.0) + (g[1] else #outOfBounds -> 0.0) + (v[1] else #outOfBounds -> 0.0) + (v[2] else #outOfBounds -> 0.0) + (j[1] else #outOfBounds -> 0.0)
}}
"#
                );
                (src, FdSpec::Scalar2 { x, y, dx, dy, u })
            }
            2 => {
                // Dense Theta loop accumulating over an input array [f64] + scalar s.
                let n = 4 + rng.range_usize(3);
                let xs: Vec<f64> = (0..n).map(|_| rng.smooth_f64()).collect();
                let dxs: Vec<f64> = (0..n).map(|_| rng.probe_f64()).collect();
                let (sxs, sdxs) = (fmt_arr(&xs), fmt_arr(&dxs));
                let src = format!(
                    r#"
primal(xs: [f64], s: f64) -> f64 {{
  loop i {{
    initial .acc = s * {sc1};
    while i < {n};
    xi = xs[i] else #outOfBounds -> 0.0;
    acc' = acc * 0.8 + xi * (s + {sc2}) + 0.1 * xi * xi;
  }}.acc
}}

run_grad(xs: [f64], s: f64) -> [f64] {{ (gxs, gs) = grad(primal, xs, s); gxs.push(gs) }}
run_vjp(xs: [f64], s: f64, u: f64) -> [f64] {{ (p, vg) = vjp(primal, xs, s, u); (vxs, vs) = vg; vxs.push(vs).push(p) }}
run_jvp(xs: [f64], s: f64, dxs: [f64], ds: f64) -> [f64] {{ (p, dj) = jvp(primal, xs, s, dxs, ds); [p, dj] }}

main() -> f64 {{
  xs = {sxs};
  dxs = {sdxs};
  g = run_grad(xs, {sx});
  v = run_vjp(xs, {sx}, {su});
  j = run_jvp(xs, {sx}, dxs, {sdx});
  (v[v.len - 1] else #outOfBounds -> 0.0) + (g[g.len - 1] else #outOfBounds -> 0.0) + (v[v.len - 2] else #outOfBounds -> 0.0) + (j[1] else #outOfBounds -> 0.0) + (g[0] else #outOfBounds -> 0.0) + (v[0] else #outOfBounds -> 0.0)
}}
"#
                );
                (
                    src,
                    FdSpec::ArrScalar {
                        xs,
                        s: x,
                        dxs,
                        ds: dx,
                        u,
                    },
                )
            }
            _ => {
                // Dense Theta loop building a new array via push and reducing it.
                let n = 4 + rng.range_usize(3);
                let xs: Vec<f64> = (0..n).map(|_| rng.smooth_f64()).collect();
                let dxs: Vec<f64> = (0..n).map(|_| rng.probe_f64()).collect();
                let (sxs, sdxs) = (fmt_arr(&xs), fmt_arr(&dxs));
                let src = format!(
                    r#"
primal(xs: [f64], s: f64) -> f64 {{
  ys = loop i {{
    initial .out = xs;
    while i < {n};
    xi = xs[i] else #outOfBounds -> 0.0;
    out' = out.set(i, xi * s * {sc1} + xi * xi * 0.25 + {sc2}) else #outOfBounds -> out;
  }}.out;
  loop j {{
    initial .acc = 0.0;
    while j < {n};
    yj = ys[j] else #outOfBounds -> 0.0;
    acc' = acc + yj * (1.0 + 0.1 * yj);
  }}.acc
}}

run_grad(xs: [f64], s: f64) -> [f64] {{ (gxs, gs) = grad(primal, xs, s); gxs.push(gs) }}
run_vjp(xs: [f64], s: f64, u: f64) -> [f64] {{ (p, pb) = vjp(primal, xs, s); (vxs, vs) = pb(u); vxs.push(vs).push(p) }}
run_jvp(xs: [f64], s: f64, dxs: [f64], ds: f64) -> [f64] {{ (p, dj) = jvp(primal, xs, s, dxs, ds); [p, dj] }}

main() -> f64 {{
  xs = {sxs};
  dxs = {sdxs};
  g = run_grad(xs, {sx});
  v = run_vjp(xs, {sx}, {su});
  j = run_jvp(xs, {sx}, dxs, {sdx});
  (v[v.len - 1] else #outOfBounds -> 0.0) + (g[g.len - 1] else #outOfBounds -> 0.0) + (v[v.len - 2] else #outOfBounds -> 0.0) + (j[1] else #outOfBounds -> 0.0) + (g[0] else #outOfBounds -> 0.0) + (v[0] else #outOfBounds -> 0.0)
}}
"#
                );
                (
                    src,
                    FdSpec::ArrScalar {
                        xs,
                        s: x,
                        dxs,
                        ds: dx,
                        u,
                    },
                )
            }
        };

        out.push(FuzzProgram {
            tag: format!("w40_c1_theta_{i:02}"),
            category: "cat1_dense_theta",
            source,
            fd_spec,
            fd_tol: 5e-4,
            audit_elf_deep: i % 5 == 0,
            middle_end_debug: false,
        });
    }
    out
}

/// Cat 2: 20 `Gamma` branch programs (smooth piecewise `if/else`, nested `Gamma`
/// inside `Theta`, multi-branch array/scalar routing) testing `vjp`, `grad`, `jvp`.
pub fn generate_gamma_branch_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for i in 0..20_usize {
        let variant = i % 4;
        let x = rng.smooth_f64();
        let y = rng.smooth_f64();
        let dx = rng.probe_f64();
        let dy = rng.probe_f64();
        let u = rng.probe_f64();
        let c1 = rng.pos_coeff();
        let c2 = rng.pos_coeff();
        let (sx, sy, sdx, sdy, su) = (
            SeedRng::fmt_f64(x),
            SeedRng::fmt_f64(y),
            SeedRng::fmt_f64(dx),
            SeedRng::fmt_f64(dy),
            SeedRng::fmt_f64(u),
        );
        let (sc1, sc2) = (SeedRng::fmt_f64(c1), SeedRng::fmt_f64(c2));

        let (source, fd_spec) = match variant {
            0 => {
                // Nested Gamma branches with distinct variable usage per arm.
                let src = format!(
                    r#"
primal(x: f64, y: f64) -> f64 {{
  a = if x > 0.0 {{
    x * x * {sc1} + y * 0.75
  }} else {{
    x * 0.5 - y * y * {sc2}
  }};
  b = if y > 0.0 {{
    a * y + sin(x * 0.5)
  }} else {{
    a * 0.6 + cos(y * 0.5) - x * {sc1}
  }};
  a * 0.4 + b * 0.6
}}

run_grad(x: f64, y: f64) -> [f64] {{ (gx, gy) = grad(primal, x, y); [gx, gy] }}
run_vjp(x: f64, y: f64, u: f64) -> [f64] {{ (p, vg) = vjp(primal, x, y, u); (vx, vy) = vg; [p, vx, vy] }}
run_jvp(x: f64, y: f64, dx: f64, dy: f64) -> [f64] {{ (p, dj) = jvp(primal, x, y, dx, dy); [p, dj] }}

main() -> f64 {{
  g = run_grad({sx}, {sy});
  v = run_vjp({sx}, {sy}, {su});
  j = run_jvp({sx}, {sy}, {sdx}, {sdy});
  (v[0] else #outOfBounds -> 0.0) + (g[0] else #outOfBounds -> 0.0) + (g[1] else #outOfBounds -> 0.0) + (v[1] else #outOfBounds -> 0.0) + (v[2] else #outOfBounds -> 0.0) + (j[1] else #outOfBounds -> 0.0)
}}
"#
                );
                (src, FdSpec::Scalar2 { x, y, dx, dy, u })
            }
            1 => {
                // Gamma inside Theta with alternating parity & data-dependent branch.
                let steps = 5 + rng.range_usize(5);
                let src = format!(
                    r#"
primal(x: f64, y: f64) -> f64 {{
  loop k {{
    initial .acc = x * 0.5 + y * 0.25;
    while k < {steps};
    delta = if (k mod 2) == 0 {{
      x * {sc1} + 0.1 * y * y
    }} else {{
      -y * {sc2} + 0.08 * x * x
    }};
    acc' = acc * 0.7 + delta;
  }}.acc
}}

run_grad(x: f64, y: f64) -> [f64] {{ (gx, gy) = grad(primal, x, y); [gx, gy] }}
run_vjp(x: f64, y: f64, u: f64) -> [f64] {{ (p, pb) = vjp(primal, x, y); (vx, vy) = pb(u); [p, vx, vy] }}
run_jvp(x: f64, y: f64, dx: f64, dy: f64) -> [f64] {{ (p, dj) = jvp(primal, x, y, dx, dy); [p, dj] }}

main() -> f64 {{
  g = run_grad({sx}, {sy});
  v = run_vjp({sx}, {sy}, {su});
  j = run_jvp({sx}, {sy}, {sdx}, {sdy});
  (v[0] else #outOfBounds -> 0.0) + (g[0] else #outOfBounds -> 0.0) + (g[1] else #outOfBounds -> 0.0) + (v[1] else #outOfBounds -> 0.0) + (v[2] else #outOfBounds -> 0.0) + (j[1] else #outOfBounds -> 0.0)
}}
"#
                );
                (src, FdSpec::Scalar2 { x, y, dx, dy, u })
            }
            2 => {
                // Multi-branch Gamma over [f64] selecting different array slices/elements.
                let n = 4 + rng.range_usize(3);
                let xs: Vec<f64> = (0..n).map(|_| rng.smooth_f64()).collect();
                let dxs: Vec<f64> = (0..n).map(|_| rng.probe_f64()).collect();
                let (sxs, sdxs) = (fmt_arr(&xs), fmt_arr(&dxs));
                let src = format!(
                    r#"
primal(xs: [f64], s: f64) -> f64 {{
  loop i {{
    initial .acc = 0.0;
    while i < {n};
    xi = xs[i] else #outOfBounds -> 0.0;
    contrib = if xi > 0.0 {{
      xi * xi * {sc1} + s * xi
    }} else {{
      xi * {sc2} - 0.25 * s * xi * xi
    }};
    acc' = acc + contrib;
  }}.acc
}}

run_grad(xs: [f64], s: f64) -> [f64] {{ (gxs, gs) = grad(primal, xs, s); gxs.push(gs) }}
run_vjp(xs: [f64], s: f64, u: f64) -> [f64] {{ (p, vg) = vjp(primal, xs, s, u); (vxs, vs) = vg; vxs.push(vs).push(p) }}
run_jvp(xs: [f64], s: f64, dxs: [f64], ds: f64) -> [f64] {{ (p, dj) = jvp(primal, xs, s, dxs, ds); [p, dj] }}

main() -> f64 {{
  xs = {sxs};
  dxs = {sdxs};
  g = run_grad(xs, {sx});
  v = run_vjp(xs, {sx}, {su});
  j = run_jvp(xs, {sx}, dxs, {sdx});
  (v[v.len - 1] else #outOfBounds -> 0.0) + (g[g.len - 1] else #outOfBounds -> 0.0) + (v[v.len - 2] else #outOfBounds -> 0.0) + (j[1] else #outOfBounds -> 0.0) + (g[0] else #outOfBounds -> 0.0) + (v[0] else #outOfBounds -> 0.0)
}}
"#
                );
                (
                    src,
                    FdSpec::ArrScalar {
                        xs,
                        s: x,
                        dxs,
                        ds: dx,
                        u,
                    },
                )
            }
            _ => {
                // Gamma returning an array [f64] from each arm, then reduced in Theta.
                let n = 4 + rng.range_usize(3);
                let xs: Vec<f64> = (0..n).map(|_| rng.smooth_f64()).collect();
                let dxs: Vec<f64> = (0..n).map(|_| rng.probe_f64()).collect();
                let (sxs, sdxs) = (fmt_arr(&xs), fmt_arr(&dxs));
                let src = format!(
                    r#"
primal(xs: [f64], s: f64) -> f64 {{
  arr = if s > 0.0 {{
    xs.push(s * {sc1})
  }} else {{
    xs.set(0, (xs[0] else #outOfBounds -> 0.0) * {sc2} + s) else #outOfBounds -> xs
  }};
  loop i {{
    initial .acc = 0.0;
    while i < arr.len;
    ai = arr[i] else #outOfBounds -> 0.0;
    acc' = acc + ai * (0.5 + 0.1 * ai);
  }}.acc
}}

run_grad(xs: [f64], s: f64) -> [f64] {{ (gxs, gs) = grad(primal, xs, s); gxs.push(gs) }}
run_vjp(xs: [f64], s: f64, u: f64) -> [f64] {{ (p, vg) = vjp(primal, xs, s, u); (vxs, vs) = vg; vxs.push(vs).push(p) }}
run_jvp(xs: [f64], s: f64, dxs: [f64], ds: f64) -> [f64] {{ (p, dj) = jvp(primal, xs, s, dxs, ds); [p, dj] }}

main() -> f64 {{
  xs = {sxs};
  dxs = {sdxs};
  g = run_grad(xs, {sx});
  v = run_vjp(xs, {sx}, {su});
  j = run_jvp(xs, {sx}, dxs, {sdx});
  (v[v.len - 1] else #outOfBounds -> 0.0) + (g[g.len - 1] else #outOfBounds -> 0.0) + (v[v.len - 2] else #outOfBounds -> 0.0) + (j[1] else #outOfBounds -> 0.0) + (g[0] else #outOfBounds -> 0.0) + (v[0] else #outOfBounds -> 0.0)
}}
"#
                );
                (
                    src,
                    FdSpec::ArrScalar {
                        xs,
                        s: x,
                        dxs,
                        ds: dx,
                        u,
                    },
                )
            }
        };

        out.push(FuzzProgram {
            tag: format!("w40_c2_gamma_{i:02}"),
            category: "cat2_gamma_branches",
            source,
            fd_spec,
            fd_tol: 5e-4,
            audit_elf_deep: i % 5 == 0,
            middle_end_debug: true,
        });
    }
    out
}
