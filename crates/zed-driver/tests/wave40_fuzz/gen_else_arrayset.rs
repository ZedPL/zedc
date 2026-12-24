//! Wave 40 Categories 3 & 4 (40 programs):
//! - Cat 3 (20 programs): `ElseHandle` `ArraySet` updates (`else #outOfBounds -> xs`,
//!   `else _ -> xs`, chained overwrites, OOB fallbacks, `Gamma`-guarded `ArraySet`
//!   inside `Theta`) under `vjp`/`grad`/`jvp`.
//! - Cat 4 (20 programs): `bget`/`bset` helper patterns across loops, 1D stencils,
//!   scatter-gather, swaps, and aliased + unique persistent arrays.

use super::prng::{FdSpec, FuzzProgram, SeedRng};

fn fmt_arr(vals: &[f64]) -> String {
    let inner: Vec<String> = vals.iter().map(|v| SeedRng::fmt_f64(*v)).collect();
    format!("[{}]", inner.join(", "))
}

/// Cat 3: 20 `ElseHandle` + `ArraySet` programs testing `vjp`, `grad`, and `jvp`.
pub fn generate_else_arrayset_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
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
                // Chained ArraySet overwrites on the same index + different index via ElseHandle.
                let idx_a = rng.range_usize(n);
                let idx_b = (idx_a + 1) % n;
                format!(
                    r#"
primal(xs: [f64], s: f64) -> f64 {{
  x0 = xs[{idx_a}] else #outOfBounds -> 0.0;
  x1 = xs[{idx_b}] else #outOfBounds -> 0.0;
  a1 = xs.set({idx_a}, x0 * {sc1} + s * 0.7) else #outOfBounds -> xs;
  a2 = a1.set({idx_a}, x1 * {sc2} - s * s * 0.25) else #outOfBounds -> a1;
  a3 = a2.set({idx_b}, (a2[{idx_a}] else #outOfBounds -> 0.0) * s + x0) else _ -> a2;
  loop i {{
    initial .acc = 0.0;
    while i < {n};
    ai = a3[i] else #outOfBounds -> 0.0;
    acc' = acc + ai * (1.0 + 0.15 * ai);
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
  (v[v.len - 1] else #outOfBounds -> 0.0) + (g[g.len - 1] else #outOfBounds -> 0.0) + (v[v.len - 2] else #outOfBounds -> 0.0) + (j[1] else #outOfBounds -> 0.0) + (g[0] else #outOfBounds -> 0.0) + (v[0] else #outOfBounds -> 0.0)
}}
"#
                )
            }
            1 => {
                // Theta loop with in-bounds AND out-of-bounds ArraySet ElseHandle fallbacks.
                let iters = n + 3;
                format!(
                    r#"
primal(xs: [f64], s: f64) -> f64 {{
  ys = loop k {{
    initial .arr = xs;
    while k < {iters};
    idx = k mod {n};
    prev = arr[k mod {n}] else #outOfBounds -> 0.0;
    arr' = arr.set(idx, prev * {sc1} + s * 0.4 + 0.1 * prev * prev) else #outOfBounds -> arr;
  }}.arr;
  loop i {{
    initial .acc = 0.0;
    while i < {n};
    yi = ys[i] else #outOfBounds -> 0.0;
    acc' = acc + yi * ({sc2} + 0.05 * s);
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
  (v[v.len - 1] else #outOfBounds -> 0.0) + (g[g.len - 1] else #outOfBounds -> 0.0) + (v[v.len - 2] else #outOfBounds -> 0.0) + (j[1] else #outOfBounds -> 0.0) + (g[0] else #outOfBounds -> 0.0) + (v[0] else #outOfBounds -> 0.0)
}}
"#
                )
            }
            2 => {
                // Gamma-guarded ArraySet inside Theta with wildcard `else _ -> arr`.
                let iters = n + 2;
                format!(
                    r#"
primal(xs: [f64], s: f64) -> f64 {{
  ys = loop k {{
    initial .arr = xs;
    while k < {iters};
    idx = k mod {n};
    cur = arr[idx] else #outOfBounds -> 0.0;
    arr' = if cur > 0.0 {{
      arr.set(idx, cur * {sc1} + s * 0.3) else _ -> arr
    }} else {{
      arr.set(idx, cur * {sc2} - s * 0.25) else _ -> arr
    }};
  }}.arr;
  loop i {{
    initial .acc = 0.0;
    while i < {n};
    yi = ys[i] else #outOfBounds -> 0.0;
    xi = xs[i] else #outOfBounds -> 0.0;
    acc' = acc + yi * xi + 0.2 * yi;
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
  (v[v.len - 1] else #outOfBounds -> 0.0) + (g[g.len - 1] else #outOfBounds -> 0.0) + (v[v.len - 2] else #outOfBounds -> 0.0) + (j[1] else #outOfBounds -> 0.0) + (g[0] else #outOfBounds -> 0.0) + (v[0] else #outOfBounds -> 0.0)
}}
"#
                )
            }
            _ => {
                // Aliased original `xs` read AFTER mutated `ys` via ElseHandle ArraySet.
                let k1 = rng.range_usize(n);
                let k2 = (k1 + 2) % n;
                let k3 = (k2 + 1) % n;
                format!(
                    r#"
primal(xs: [f64], s: f64) -> f64 {{
  a = xs.set({k1}, (xs[{k2}] else #outOfBounds -> 0.0) * s + {sc1}) else #outOfBounds -> xs;
  b = a.set({k2}, (xs[{k1}] else #outOfBounds -> 0.0) * {sc2} - s) else _ -> a;
  c = b.set({k3}, (b[{k1}] else #outOfBounds -> 0.0) * 0.5 + s * 0.3) else #outOfBounds -> b;
  loop i {{
    initial .acc = 0.0;
    while i < {n};
    ci = c[i] else #outOfBounds -> 0.0;
    xi = xs[i] else #outOfBounds -> 0.0;
    acc' = acc + ci * 0.7 + xi * ci * 0.2;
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
  (v[v.len - 1] else #outOfBounds -> 0.0) + (g[g.len - 1] else #outOfBounds -> 0.0) + (v[v.len - 2] else #outOfBounds -> 0.0) + (j[1] else #outOfBounds -> 0.0) + (g[0] else #outOfBounds -> 0.0) + (v[0] else #outOfBounds -> 0.0)
}}
"#
                )
            }
        };

        out.push(FuzzProgram {
            tag: format!("w40_c3_else_set_{i:02}"),
            category: "cat3_else_arrayset",
            source,
            fd_spec: FdSpec::ArrScalar { xs, s, dxs, ds, u },
            fd_tol: 5e-4,
            audit_elf_deep: i % 5 == 0,
            middle_end_debug: variant != 0,
        });
    }
    out
}

/// Cat 4: 20 `bget`/`bset` helper pattern programs testing `vjp`, `grad`, and `jvp`.
pub fn generate_bget_bset_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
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
                // 1D 3-point stencil update loop using bget/bset helpers.
                format!(
                    r#"
bget(xs: [f64], i: int) -> f64 = xs[i] else #outOfBounds -> 0.0;
bset(xs: [f64], i: int, v: f64) -> [f64] = xs.set(i, v) else #outOfBounds -> xs;

primal(xs: [f64], s: f64) -> f64 {{
  ys = loop i {{
    initial .arr = xs;
    while i < {n};
    il = if i > 0 {{ i - 1 }} else {{ 0 }};
    ir = if i + 1 < {n} {{ i + 1 }} else {{ {n} - 1 }};
    l = bget(arr, il);
    c = bget(arr, i);
    r = bget(arr, ir);
    arr' = bset(arr, i, 0.25 * l + 0.5 * c * {sc1} + 0.25 * r + 0.1 * s);
  }}.arr;
  loop j {{
    initial .acc = 0.0;
    while j < {n};
    yj = bget(ys, j);
    acc' = acc + yj * yj * {sc2} + yj * s;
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
            1 => {
                // Pairwise swap & scale via bget/bset inside Theta + Gamma.
                let half = n / 2;
                format!(
                    r#"
bget(xs: [f64], i: int) -> f64 = xs[i] else #outOfBounds -> 0.0;
bset(xs: [f64], i: int, v: f64) -> [f64] = xs.set(i, v) else _ -> xs;

swap_mix(arr: [f64], a: int, b: int, s: f64) -> [f64] {{
  va = bget(arr, a);
  vb = bget(arr, b);
  t1 = bset(arr, a, vb * {sc1} + s * 0.2);
  bset(t1, b, va * {sc2} - s * 0.15)
}}

primal(xs: [f64], s: f64) -> f64 {{
  ys = loop k {{
    initial .arr = xs;
    while k < {half};
    arr' = if s > 0.0 {{
      swap_mix(arr, k, {n} - 1 - k, s)
    }} else {{
      bset(arr, k, bget(arr, k) * 0.8 + s * 0.5)
    }};
  }}.arr;
  loop i {{
    initial .acc = 0.0;
    while i < {n};
    acc' = acc + bget(ys, i) * (0.6 + 0.2 * bget(xs, i));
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
                // bget/bset composed with push + slice + concat.
                format!(
                    r#"
bget(xs: [f64], i: int) -> f64 = xs[i] else #outOfBounds -> 0.0;
bset(xs: [f64], i: int, v: f64) -> [f64] = xs.set(i, v) else #outOfBounds -> xs;

primal(xs: [f64], s: f64) -> f64 {{
  ext = xs.push(s * {sc1}) ++ [bget(xs, 0) * {sc2}];
  upd = bset(ext, 1, bget(ext, 0) + bget(ext, {n}) * s);
  seg = upd.slice(0, {n});
  loop i {{
    initial .acc = 0.0;
    while i < {n};
    vi = bget(seg, i);
    acc' = acc + vi * vi * 0.3 + vi * 0.7;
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
                // Multi-pass prefix-style accumulation using bget/bset in two sequential Theta loops.
                format!(
                    r#"
bget(xs: [f64], i: int) -> f64 = xs[i] else #outOfBounds -> 0.0;
bset(xs: [f64], i: int, v: f64) -> [f64] = xs.set(i, v) else #outOfBounds -> xs;

primal(xs: [f64], s: f64) -> f64 {{
  fwd = loop i {{
    initial .arr = xs;
    while i < {n};
    ip = if i > 0 {{ i - 1 }} else {{ 0 }};
    prev = bget(arr, ip);
    cur = bget(arr, i);
    arr' = bset(arr, i, cur * {sc1} + prev * 0.35 + s * 0.1);
  }}.arr;
  bwd = loop k {{
    initial .arr = fwd;
    while k < {n};
    idx = {n} - 1 - k;
    inxt = if idx + 1 < {n} {{ idx + 1 }} else {{ {n} - 1 }};
    nxt = bget(arr, inxt);
    cur = bget(arr, idx);
    arr' = bset(arr, idx, cur * 0.8 + nxt * 0.2 * {sc2});
  }}.arr;
  bget(bwd, 0) * bget(bwd, {n} - 1) + bget(bwd, 1) * s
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
            tag: format!("w40_c4_bget_bset_{i:02}"),
            category: "cat4_bget_bset_patterns",
            source,
            fd_spec: FdSpec::ArrScalar { xs, s, dxs, ds, u },
            fd_tol: 5e-4,
            audit_elf_deep: i % 5 == 0,
            middle_end_debug: true,
        });
    }
    out
}
