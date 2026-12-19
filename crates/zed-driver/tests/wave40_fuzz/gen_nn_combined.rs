//! Wave 40 Categories 5 & 6 (40 programs):
//! - Cat 5 (20 programs): Neural-network layer kernels (dense linear + bias + SiLU/Swish,
//!   residual MLP block, 1D conv via `bget`/`bset`, RMSNorm/LayerNorm + MSE loss)
//!   differentiated via `vjp`/`grad`/`jvp`.
//! - Cat 6 (20 programs): Adversarial combined edge cases (`Theta` + `Gamma` +
//!   `ElseHandle` + `ArraySet` + `bget`/`bset` + negative-zero `-0.0` + boundary
//!   indices `0`, `len - 1`, `-1`, `len` + aliased arrays).

use super::prng::{FdSpec, FuzzProgram, SeedRng};

fn fmt_arr(vals: &[f64]) -> String {
    let inner: Vec<String> = vals.iter().map(|v| SeedRng::fmt_f64(*v)).collect();
    format!("[{}]", inner.join(", "))
}

/// Cat 5: 20 neural-network layer kernel AD programs (`vjp`, `grad`, `jvp`).
pub fn generate_nn_kernel_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for i in 0..20_usize {
        let variant = i % 4;
        let n = 4 + rng.range_usize(3);
        let xs: Vec<f64> = (0..n).map(|_| rng.smooth_f64()).collect();
        let dxs: Vec<f64> = (0..n).map(|_| rng.probe_f64()).collect();
        let s = rng.smooth_f64();
        let ds = rng.probe_f64();
        let u = rng.probe_f64();
        let c1 = rng.pos_coeff();
        let c2 = rng.pos_coeff();
        let (sxs, sdxs) = (fmt_arr(&xs), fmt_arr(&dxs));
        let (ss, sds, su) = (
            SeedRng::fmt_f64(s),
            SeedRng::fmt_f64(ds),
            SeedRng::fmt_f64(u),
        );
        let (sc1, sc2) = (SeedRng::fmt_f64(c1), SeedRng::fmt_f64(c2));

        let source = match variant {
            0 => {
                // Dense linear projection + SiLU activation + MSE loss.
                format!(
                    r#"
bget(xs: [f64], i: int) -> f64 = xs[i] else #outOfBounds -> 0.0;
silu(z: f64) -> f64 = z / (1.0 + exp(-z));

primal(xs: [f64], s: f64) -> f64 {{
  h = loop r {{
    initial .out = xs;
    while r < {n};
    z = loop c {{
      initial .acc = s * 0.2;
      while c < {n};
      w = if ((r + c) mod 2) == 0 {{ 0.35 * {sc1} }} else {{ -0.22 * {sc1} }};
      acc' = acc + w * bget(xs, c);
    }}.acc;
    out' = out.set(r, silu(z)) else #outOfBounds -> out;
  }}.out;
  loop j {{
    initial .loss = 0.0;
    while j < {n};
    diff = bget(h, j) - (0.25 * {sc2});
    loss' = loss + 0.5 * diff * diff;
  }}.loss
}}

run_grad(xs: [f64], s: f64) -> [f64] {{ (gxs, gs) = grad(primal, xs, s); gxs.push(gs) }}
run_vjp(xs: [f64], s: f64, u: f64) -> [f64] {{ (p, vg) = vjp(primal, xs, s, u); (vxs, vs) = vg; vxs.push(vs).push(p) }}
run_jvp(xs: [f64], s: f64, dxs: [f64], ds: f64) -> [f64] {{ (p, dj) = jvp(primal, xs, s, dxs, ds); [p, dj] }}

main() -> f64 {{
  xs = {sxs};
  dxs = {sdxs};
  g = run_grad(xs, {ss});
  v = run_vjp(xs, {ss}, {su});
  j = run_jvp(xs, {ss}, dxs, {sds});
  bget(v, v.len - 1) + bget(g, g.len - 1) + bget(v, v.len - 2) + bget(j, 1) + bget(g, 0) + bget(v, 0)
}}
"#
                )
            }
            1 => {
                // RMSNorm epilogue + residual skip connection via bget/bset.
                format!(
                    r#"
bget(xs: [f64], i: int) -> f64 = xs[i] else #outOfBounds -> 0.0;
bset(xs: [f64], i: int, v: f64) -> [f64] = xs.set(i, v) else #outOfBounds -> xs;

primal(xs: [f64], s: f64) -> f64 {{
  ms = loop i {{
    initial .acc = 0.0;
    while i < {n};
    xi = bget(xs, i);
    acc' = acc + xi * xi;
  }}.acc / {n}.0;
  inv_rms = 1.0 / sqrt(ms + 0.05);
  ys = loop i {{
    initial .arr = xs;
    while i < {n};
    xi = bget(arr, i);
    normed = xi * inv_rms * s;
    arr' = bset(arr, i, xi + 0.4 * normed / (1.0 + normed * normed));
  }}.arr;
  loop j {{
    initial .acc = 0.0;
    while j < {n};
    yj = bget(ys, j);
    acc' = acc + yj * yj * {sc1} + yj * {sc2};
  }}.acc
}}

run_grad(xs: [f64], s: f64) -> [f64] {{ (gxs, gs) = grad(primal, xs, s); gxs.push(gs) }}
run_vjp(xs: [f64], s: f64, u: f64) -> [f64] {{ (p, pb) = vjp(primal, xs, s); (vxs, vs) = pb(u); vxs.push(vs).push(p) }}
run_jvp(xs: [f64], s: f64, dxs: [f64], ds: f64) -> [f64] {{ (p, dj) = jvp(primal, xs, s, dxs, ds); [p, dj] }}

main() -> f64 {{
  xs = {sxs};
  dxs = {sdxs};
  g = run_grad(xs, {ss});
  v = run_vjp(xs, {ss}, {su});
  j = run_jvp(xs, {ss}, dxs, {sds});
  bget(v, v.len - 1) + bget(g, g.len - 1) + bget(v, v.len - 2) + bget(j, 1) + bget(g, 0) + bget(v, 0)
}}
"#
                )
            }
            2 => {
                // 1D conv3 layer + smooth leaky-gate Gamma activation + L2 loss.
                format!(
                    r#"
bget(xs: [f64], i: int) -> f64 = xs[i] else #outOfBounds -> 0.0;
bset(xs: [f64], i: int, v: f64) -> [f64] = xs.set(i, v) else #outOfBounds -> xs;

primal(xs: [f64], s: f64) -> f64 {{
  conv = loop i {{
    initial .arr = xs;
    while i < {n};
    il = if i > 0 {{ i - 1 }} else {{ 0 }};
    ir = if i + 1 < {n} {{ i + 1 }} else {{ {n} - 1 }};
    z = 0.25 * bget(xs, il) + 0.5 * bget(xs, i) * s + 0.25 * bget(xs, ir) + 0.12;
    act = if z > 0.0 {{ z * {sc1} }} else {{ 0.2 * z * {sc2} }};
    arr' = bset(arr, i, act);
  }}.arr;
  loop j {{
    initial .acc = 0.0;
    while j < {n};
    cj = bget(conv, j);
    acc' = acc + 0.5 * cj * cj;
  }}.acc
}}

run_grad(xs: [f64], s: f64) -> [f64] {{ (gxs, gs) = grad(primal, xs, s); gxs.push(gs) }}
run_vjp(xs: [f64], s: f64, u: f64) -> [f64] {{ (p, vg) = vjp(primal, xs, s, u); (vxs, vs) = vg; vxs.push(vs).push(p) }}
run_jvp(xs: [f64], s: f64, dxs: [f64], ds: f64) -> [f64] {{ (p, dj) = jvp(primal, xs, s, dxs, ds); [p, dj] }}

main() -> f64 {{
  xs = {sxs};
  dxs = {sdxs};
  g = run_grad(xs, {ss});
  v = run_vjp(xs, {ss}, {su});
  j = run_jvp(xs, {ss}, dxs, {sds});
  bget(v, v.len - 1) + bget(g, g.len - 1) + bget(v, v.len - 2) + bget(j, 1) + bget(g, 0) + bget(v, 0)
}}
"#
                )
            }
            _ => {
                // Softmax-weighted attention readout over [f64] values + scalar temperature s.
                format!(
                    r#"
bget(xs: [f64], i: int) -> f64 = xs[i] else #outOfBounds -> 0.0;

primal(xs: [f64], s: f64) -> f64 {{
  denom = loop i {{
    initial .acc = 0.0;
    while i < {n};
    xi = bget(xs, i);
    acc' = acc + exp(0.35 * xi * s);
  }}.acc;
  loop j {{
    initial .acc = 0.0;
    while j < {n};
    xj = bget(xs, j);
    w = exp(0.35 * xj * s) / denom;
    acc' = acc + w * (xj * {sc1} + {sc2});
  }}.acc
}}

run_grad(xs: [f64], s: f64) -> [f64] {{ (gxs, gs) = grad(primal, xs, s); gxs.push(gs) }}
run_vjp(xs: [f64], s: f64, u: f64) -> [f64] {{ (p, vg) = vjp(primal, xs, s, u); (vxs, vs) = vg; vxs.push(vs).push(p) }}
run_jvp(xs: [f64], s: f64, dxs: [f64], ds: f64) -> [f64] {{ (p, dj) = jvp(primal, xs, s, dxs, ds); [p, dj] }}

main() -> f64 {{
  xs = {sxs};
  dxs = {sdxs};
  g = run_grad(xs, {ss});
  v = run_vjp(xs, {ss}, {su});
  j = run_jvp(xs, {ss}, dxs, {sds});
  bget(v, v.len - 1) + bget(g, g.len - 1) + bget(v, v.len - 2) + bget(j, 1) + bget(g, 0) + bget(v, 0)
}}
"#
                )
            }
        };

        out.push(FuzzProgram {
            tag: format!("w40_c5_nn_kernel_{i:02}"),
            category: "cat5_nn_layer_kernels",
            source,
            fd_spec: FdSpec::ArrScalar { xs, s, dxs, ds, u },
            fd_tol: 5e-4,
            audit_elf_deep: i % 5 == 0,
            middle_end_debug: true,
        });
    }
    out
}

/// Cat 6: 20 adversarial combined programs stressing `Theta` + `Gamma` +
/// `ElseHandle` + `ArraySet` + `bget`/`bset` + boundary/aliasing edge cases.
pub fn generate_adversarial_combined_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for i in 0..20_usize {
        let variant = i % 4;
        let n = 4 + rng.range_usize(3);
        let xs: Vec<f64> = (0..n).map(|_| rng.smooth_f64()).collect();
        let dxs: Vec<f64> = (0..n).map(|_| rng.probe_f64()).collect();
        let s = rng.smooth_f64();
        let ds = rng.probe_f64();
        let u = rng.probe_f64();
        let c1 = rng.pos_coeff();
        let c2 = rng.pos_coeff();
        let (sxs, sdxs) = (fmt_arr(&xs), fmt_arr(&dxs));
        let (ss, sds, su) = (
            SeedRng::fmt_f64(s),
            SeedRng::fmt_f64(ds),
            SeedRng::fmt_f64(u),
        );
        let (sc1, sc2) = (SeedRng::fmt_f64(c1), SeedRng::fmt_f64(c2));

        let source = match variant {
            0 => {
                // Boundary indices: -1, 0, n-1, n with ElseHandle + Gamma inside Theta.
                let iters = n + 2;
                format!(
                    r#"
bget(xs: [f64], i: int) -> f64 = xs[i] else #outOfBounds -> 0.0;
bset(xs: [f64], i: int, v: f64) -> [f64] = xs.set(i, v) else #outOfBounds -> xs;

primal(xs: [f64], s: f64) -> f64 {{
  ys = loop k {{
    initial .arr = xs;
    while k < {iters};
    idx = k mod {n};
    idx1 = (idx + 1) mod {n};
    v = bget(arr, idx) * {sc1} + bget(arr, idx1) * 0.3 + s * 0.2;
    arr' = if (k mod 2) == 0 {{
      bset(arr, idx, v)
    }} else {{
      arr.set(idx, v * {sc2} - 0.1 * s) else _ -> arr
    }};
  }}.arr;
  bget(ys, 0) * bget(ys, {n} - 1) + bget(ys, 1) * s
}}

run_grad(xs: [f64], s: f64) -> [f64] {{ (gxs, gs) = grad(primal, xs, s); gxs.push(gs) }}
run_vjp(xs: [f64], s: f64, u: f64) -> [f64] {{ (p, vg) = vjp(primal, xs, s, u); (vxs, vs) = vg; vxs.push(vs).push(p) }}
run_jvp(xs: [f64], s: f64, dxs: [f64], ds: f64) -> [f64] {{ (p, dj) = jvp(primal, xs, s, dxs, ds); [p, dj] }}

main() -> f64 {{
  xs = {sxs};
  dxs = {sdxs};
  g = run_grad(xs, {ss});
  v = run_vjp(xs, {ss}, {su});
  j = run_jvp(xs, {ss}, dxs, {sds});
  bget(v, v.len - 1) + bget(g, g.len - 1) + bget(v, v.len - 2) + bget(j, 1) + bget(g, 0) + bget(v, 0)
}}
"#
                )
            }
            1 => {
                // Dual aliased array forks mutated independently under Gamma + ElseHandle.
                format!(
                    r#"
bget(xs: [f64], i: int) -> f64 = xs[i] else #outOfBounds -> 0.0;
bset(xs: [f64], i: int, v: f64) -> [f64] = xs.set(i, v) else #outOfBounds -> xs;

primal(xs: [f64], s: f64) -> f64 {{
  a = loop i {{
    initial .arr = xs;
    while i < {n};
    arr' = bset(arr, i, bget(arr, i) * {sc1} + s * 0.15);
  }}.arr;
  b = loop i {{
    initial .arr = xs;
    while i < {n};
    v = bget(arr, {n} - 1 - i);
    arr' = arr.set(i, v * {sc2} - s * 0.1) else _ -> arr;
  }}.arr;
  loop j {{
    initial .acc = 0.0;
    while j < {n};
    aj = bget(a, j);
    bj = bget(b, j);
    acc' = acc + (if aj + bj > 0.0 {{ aj * bj }} else {{ aj * 0.5 - bj * 0.5 }});
  }}.acc
}}

run_grad(xs: [f64], s: f64) -> [f64] {{ (gxs, gs) = grad(primal, xs, s); gxs.push(gs) }}
run_vjp(xs: [f64], s: f64, u: f64) -> [f64] {{ (p, vg) = vjp(primal, xs, s, u); (vxs, vs) = vg; vxs.push(vs).push(p) }}
run_jvp(xs: [f64], s: f64, dxs: [f64], ds: f64) -> [f64] {{ (p, dj) = jvp(primal, xs, s, dxs, ds); [p, dj] }}

main() -> f64 {{
  xs = {sxs};
  dxs = {sdxs};
  g = run_grad(xs, {ss});
  v = run_vjp(xs, {ss}, {su});
  j = run_jvp(xs, {ss}, dxs, {sds});
  bget(v, v.len - 1) + bget(g, g.len - 1) + bget(v, v.len - 2) + bget(j, 1) + bget(g, 0) + bget(v, 0)
}}
"#
                )
            }
            2 => {
                // Negative-zero `-0.0` + dead overwrite + local closure + Theta + Gamma.
                format!(
                    r#"
bget(xs: [f64], i: int) -> f64 = xs[i] else #outOfBounds -> 0.0;
bset(xs: [f64], i: int, v: f64) -> [f64] = xs.set(i, v) else #outOfBounds -> xs;

primal(xs: [f64], s: f64) -> f64 {{
  nz = -0.0;
  affine = (t: f64) -> t * {sc1} + s * 0.25 + nz;
  a1 = bset(xs, 0, affine(bget(xs, 1)));
  a2 = bset(a1, 0, affine(bget(xs, 2)) + 0.1 * bget(a1, 0));
  loop i {{
    initial .acc = nz;
    while i < {n};
    vi = bget(a2, i);
    acc' = acc + (if s > 0.0 {{ vi * vi * 0.4 + vi }} else {{ vi * {sc2} - 0.2 * vi * vi }});
  }}.acc
}}

run_grad(xs: [f64], s: f64) -> [f64] {{ (gxs, gs) = grad(primal, xs, s); gxs.push(gs) }}
run_vjp(xs: [f64], s: f64, u: f64) -> [f64] {{ (p, pb) = vjp(primal, xs, s); (vxs, vs) = pb(u); vxs.push(vs).push(p) }}
run_jvp(xs: [f64], s: f64, dxs: [f64], ds: f64) -> [f64] {{ (p, dj) = jvp(primal, xs, s, dxs, ds); [p, dj] }}

main() -> f64 {{
  xs = {sxs};
  dxs = {sdxs};
  g = run_grad(xs, {ss});
  v = run_vjp(xs, {ss}, {su});
  j = run_jvp(xs, {ss}, dxs, {sds});
  bget(v, v.len - 1) + bget(g, g.len - 1) + bget(v, v.len - 2) + bget(j, 1) + bget(g, 0) + bget(v, 0)
}}
"#
                )
            }
            _ => {
                // 2-stage NN residual + Gamma + ElseHandle ArraySet + Theta recurrence.
                format!(
                    r#"
bget(xs: [f64], i: int) -> f64 = xs[i] else #outOfBounds -> 0.0;
bset(xs: [f64], i: int, v: f64) -> [f64] = xs.set(i, v) else _ -> xs;
silu(z: f64) -> f64 = z / (1.0 + exp(-z));

primal(xs: [f64], s: f64) -> f64 {{
  ys = loop step {{
    initial .h = xs;
    while step < 2;
    h' = loop i {{
      initial .cur = h;
      while i < {n};
      il = if i > 0 {{ i - 1 }} else {{ 0 }};
      ir = if i + 1 < {n} {{ i + 1 }} else {{ {n} - 1 }};
      z = 0.5 * bget(h, i) + 0.2 * bget(h, il) + 0.2 * bget(h, ir) + 0.1 * s;
      upd = if z > -0.1 {{ silu(z * {sc1}) }} else {{ 0.3 * z * {sc2} }};
      cur' = bset(cur, i, bget(cur, i) + 0.35 * upd);
    }}.cur;
  }}.h;
  loop j {{
    initial .acc = 0.0;
    while j < {n};
    yj = bget(ys, j);
    acc' = acc + 0.5 * yj * yj + 0.1 * yj * s;
  }}.acc
}}

run_grad(xs: [f64], s: f64) -> [f64] {{ (gxs, gs) = grad(primal, xs, s); gxs.push(gs) }}
run_vjp(xs: [f64], s: f64, u: f64) -> [f64] {{ (p, vg) = vjp(primal, xs, s, u); (vxs, vs) = vg; vxs.push(vs).push(p) }}
run_jvp(xs: [f64], s: f64, dxs: [f64], ds: f64) -> [f64] {{ (p, dj) = jvp(primal, xs, s, dxs, ds); [p, dj] }}

main() -> f64 {{
  xs = {sxs};
  dxs = {sdxs};
  g = run_grad(xs, {ss});
  v = run_vjp(xs, {ss}, {su});
  j = run_jvp(xs, {ss}, dxs, {sds});
  bget(v, v.len - 1) + bget(g, g.len - 1) + bget(v, v.len - 2) + bget(j, 1) + bget(g, 0) + bget(v, 0)
}}
"#
                )
            }
        };

        out.push(FuzzProgram {
            tag: format!("w40_c6_combined_{i:02}"),
            category: "cat6_adversarial_combined",
            source,
            fd_spec: FdSpec::ArrScalar { xs, s, dxs, ds, u },
            fd_tol: 5e-4,
            audit_elf_deep: i % 5 == 0,
            middle_end_debug: true,
        });
    }
    out
}
