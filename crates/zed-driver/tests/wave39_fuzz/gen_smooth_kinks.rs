//! Generators for Wave 39 Categories 1–3 (60 deterministic seeded AD programs):
//! - Cat 1 (20 programs): Smooth scalar & bivariate functions via `jvp`, `vjp`, `grad`, `hvp`
//!   with in-Zed + host-side central finite-difference & Hessian symmetry oracles.
//! - Cat 2 (20 programs): Piecewise-kinked functions (`abs`, `min`, `max`, ReLU, clamp, `if/else`)
//!   testing `#notDifferentiable` at kinks, `kinks: #zero` subgradients, and off-kink FD agreement.
//! - Cat 3 (20 programs): Dead-kink elision (`ad_opt`) and `kinks: #zero` across `jvp`/`vjp`/`grad`/`hvp`
//!   including `+0.0` / `-0.0` signed-zero boundary points.

use super::prng::{FdOracleSpec, FuzzProgram, SeedRng, fmt_f64};

const APPROX_HELPERS: &str = r#"
approx(a: f64, b: f64, tol: f64) -> bool = {
    d = a - b;
    (if d < 0.0 { -d } else { d }) <= tol
};
"#;

/// Category 1 (20 programs): Smooth scalar & bivariate `jvp`/`vjp`/`grad`/`hvp` + FD & Hessian symmetry.
pub fn generate_smooth_scalar_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20_usize {
        let a = rng.nonzero_eighth_f64(2, 10);
        let b = rng.nonzero_eighth_f64(2, 10);
        let c = rng.eighth_f64(-6, 6);
        let x0 = rng.eighth_f64(-8, 8);
        let y0 = rng.eighth_f64(-8, 8);
        let vx = rng.nonzero_eighth_f64(2, 8);
        let vy = rng.nonzero_eighth_f64(2, 8);
        let wx = rng.nonzero_eighth_f64(2, 8);
        let wy = rng.nonzero_eighth_f64(2, 8);
        let u = rng.nonzero_eighth_f64(2, 8);

        let body_2d = match idx % 5 {
            0 => format!(
                "({a}) * sin(x) * exp(0.25 * y) + ({b}) * cos(x * y) + ({c}) * (x * x - y * y)",
                a = fmt_f64(a),
                b = fmt_f64(b),
                c = fmt_f64(c),
            ),
            1 => format!(
                "({a}) * sqrt(x * x + 1.5) + ({b}) * log(y * y + 2.0) + (x * y) / (1.0 + x * x + y * y) + ({c}) * x",
                a = fmt_f64(a),
                b = fmt_f64(b),
                c = fmt_f64(c),
            ),
            2 => format!(
                "({a}) * x * x * x + ({b}) * x * y * y + ({c}) * y * y + sin(0.5 * x + 0.25 * y)",
                a = fmt_f64(a),
                b = fmt_f64(b),
                c = fmt_f64(c),
            ),
            3 => format!(
                "({a}) * tan(0.25 * x) + ({b}) * exp(0.2 * (x - y)) + ({c}) * (x * y + 1.0) / (2.0 + x * x)",
                a = fmt_f64(a),
                b = fmt_f64(b),
                c = fmt_f64(c),
            ),
            _ => format!(
                "({a}) * cos(x) * log(y * y + 2.5) + ({b}) * sin(y) * sqrt(x * x + 2.0) + ({c}) * x * y",
                a = fmt_f64(a),
                b = fmt_f64(b),
                c = fmt_f64(c),
            ),
        };

        let a_s = fmt_f64(a);
        let b_s = fmt_f64(b);
        let c_s = fmt_f64(c);
        let y0_s = fmt_f64(y0);
        let x0_s = fmt_f64(x0);
        let vx_s = fmt_f64(vx);
        let vy_s = fmt_f64(vy);
        let wx_s = fmt_f64(wx);
        let wy_s = fmt_f64(wy);
        let u_s = fmt_f64(u);

        let src = format!(
            "{APPROX_HELPERS}
smooth2(x: f64, y: f64) -> f64 = {body_2d};
slice1(x: f64) -> f64 = ({a_s}) * x * x * x + ({b_s}) * x * x + ({c_s}) * x + ({y0_s});
slice1_grad(x: f64) -> f64 = grad(slice1, x);
slice1_hvp(x: f64, v: f64) -> f64 = hvp(slice1, x, v);

main() -> bool = {{
    f0 = smooth2({x0_s}, {y0_s});
    jy, jdy = jvp(smooth2, {x0_s}, {y0_s}, {vx_s}, {vy_s});
    gx, gy = grad(smooth2, {x0_s}, {y0_s});
    vy0, pb = vjp(smooth2, {x0_s}, {y0_s});
    pgx, pgy = pb({u_s});
    vy1, vg1 = vjp(smooth2, {x0_s}, {y0_s}, {u_s});
    agx, agy = vg1;

    h = 1.0e-5;
    fd_dir = (smooth2({x0_s} + h * ({vx_s}), {y0_s} + h * ({vy_s}))
        - smooth2({x0_s} - h * ({vx_s}), {y0_s} - h * ({vy_s}))) / (2.0 * h);

    hvx, hvy = hvp(smooth2, {x0_s}, {y0_s}, {vx_s}, {vy_s});
    hwx, hwy = hvp(smooth2, {x0_s}, {y0_s}, {wx_s}, {wy_s});
    gpx, gpy = grad(smooth2, {x0_s} + h * ({vx_s}), {y0_s} + h * ({vy_s}));
    gmx, gmy = grad(smooth2, {x0_s} - h * ({vx_s}), {y0_s} - h * ({vy_s}));
    fd_hvx = (gpx - gmx) / (2.0 * h);
    fd_hvy = (gpy - gmy) / (2.0 * h);

    _, jg_dy = jvp(grad(slice1), {x0_s}, {vx_s});
    sh = slice1_hvp({x0_s}, {vx_s});

    ok_primal = approx(jy, f0, 1.0e-11) && approx(vy0, f0, 1.0e-11) && approx(vy1, f0, 1.0e-11);
    ok_jvp = approx(jdy, gx * ({vx_s}) + gy * ({vy_s}), 1.0e-10) && approx(jdy, fd_dir, 1.0e-5);
    ok_vjp = approx(pgx, ({u_s}) * gx, 1.0e-10) && approx(pgy, ({u_s}) * gy, 1.0e-10)
        && approx(agx, pgx, 1.0e-11) && approx(agy, pgy, 1.0e-11);
    ok_hvp = approx(hvx, fd_hvx, 1.0e-4) && approx(hvy, fd_hvy, 1.0e-4)
        && approx(hvx * ({wx_s}) + hvy * ({wy_s}), hwx * ({vx_s}) + hwy * ({vy_s}), 1.0e-9)
        && approx(jg_dy, sh, 1.0e-10);
    ok_primal && ok_jvp && ok_vjp && ok_hvp
}};
"
        );

        out.push(FuzzProgram {
            tag: format!("w39_c1_smooth_{idx:02}"),
            category: "cat1_smooth_scalar",
            source: src,
            expected_canonical: "bool:true",
            audit_elf_deep: idx % 4 == 0,
            fd_probe: Some(FdOracleSpec {
                primal_fn: "slice1",
                grad_fn: "slice1_grad",
                hvp_fn: Some("slice1_hvp"),
                x0,
                v0: vx,
                step_h: 1.0e-4,
                grad_tol: 1.0e-7,
                hvp_tol: 1.0e-5,
            }),
        });
    }
    out
}

/// Category 2 (20 programs): Piecewise-kinked functions (`abs`, `min`, `max`, ReLU, clamp, `if/else`).
pub fn generate_piecewise_kink_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20_usize {
        let a = rng.nonzero_eighth_f64(2, 8);
        let b = rng.eighth_f64(-6, 6);
        let shift = rng.eighth_f64(-6, 6);
        let vx = rng.nonzero_eighth_f64(2, 6);
        let u = rng.nonzero_eighth_f64(2, 6);

        let a_s = fmt_f64(a);
        let b_s = fmt_f64(b);
        let sh_s = fmt_f64(shift);
        let vx_s = fmt_f64(vx);
        let u_s = fmt_f64(u);
        let x_right = fmt_f64(shift + 0.75);
        let x_left = fmt_f64(shift - 0.75);

        let src = match idx % 4 {
            0 => format!(
                "{APPROX_HELPERS}
is_nd_f64(v: f64 | #notDifferentiable) -> bool = match v {{
    #notDifferentiable -> true,
    _ -> false,
}};
kink_f(x: f64) -> f64 = ({a_s}) * abs(x - ({sh_s})) + ({b_s}) * x * x;
kink_grad_zero(x: f64) -> f64 = grad(kink_f, x, kinks: #zero);

main() -> bool = {{
    _, j_at = jvp(kink_f, {sh_s}, {vx_s});
    _, v_at = vjp(kink_f, {sh_s}, {u_s});
    g_at = grad(kink_f, {sh_s});
    ok_nd = is_nd_f64(j_at) && is_nd_f64(v_at) && is_nd_f64(g_at);

    gz_at = grad(kink_f, {sh_s}, kinks: #zero);
    want_gz = 2.0 * ({b_s}) * ({sh_s});
    ok_zero = approx(gz_at, want_gz, 1.0e-11);

    h = 1.0e-5;
    fd_r = (kink_f({x_right} + h) - kink_f({x_right} - h)) / (2.0 * h);
    fd_l = (kink_f({x_left} + h) - kink_f({x_left} - h)) / (2.0 * h);
    gr = kink_grad_zero({x_right});
    gl = kink_grad_zero({x_left});
    ok_off = approx(gr, fd_r, 1.0e-5) && approx(gl, fd_l, 1.0e-5);
    ok_nd && ok_zero && ok_off
}};
"
            ),
            1 => format!(
                "{APPROX_HELPERS}
is_nd_f64(v: f64 | #notDifferentiable) -> bool = match v {{
    #notDifferentiable -> true,
    _ -> false,
}};
relu_f(x: f64) -> f64 = {{
    z0: f64 = 0.0;
    max(z0, x - ({sh_s})) * ({a_s}) + ({b_s}) * sin(x)
}};
relu_grad_zero(x: f64) -> f64 = grad(relu_f, x, kinks: #zero);

main() -> bool = {{
    _, j_at = jvp(relu_f, {sh_s}, {vx_s});
    g_at = grad(relu_f, {sh_s});
    ok_nd = is_nd_f64(j_at) && is_nd_f64(g_at);

    gz_at = grad(relu_f, {sh_s}, kinks: #zero);
    want_gz = ({b_s}) * cos({sh_s});
    ok_zero = approx(gz_at, want_gz, 1.0e-10);

    h = 1.0e-5;
    fd_r = (relu_f({x_right} + h) - relu_f({x_right} - h)) / (2.0 * h);
    fd_l = (relu_f({x_left} + h) - relu_f({x_left} - h)) / (2.0 * h);
    ok_off = approx(relu_grad_zero({x_right}), fd_r, 1.0e-5)
        && approx(relu_grad_zero({x_left}), fd_l, 1.0e-5);
    ok_nd && ok_zero && ok_off
}};
"
            ),
            2 => format!(
                "{APPROX_HELPERS}
is_nd_f64(v: f64 | #notDifferentiable) -> bool = match v {{
    #notDifferentiable -> true,
    _ -> false,
}};
slope_is(v: f64 | #notDifferentiable, want: f64, tol: f64) -> bool = match v {{
    #notDifferentiable -> false,
    s -> approx(s, want, tol),
}};
mm_f(x: f64, y: f64) -> f64 = ({a_s}) * min(x, y) + ({b_s}) * max(x, y) + 0.25 * x * y;
mm_slice(x: f64) -> f64 = mm_f(x, {sh_s});
mm_slice_grad(x: f64) -> f64 = grad(mm_slice, x, kinks: #zero);

main() -> bool = {{
    _, j_tie = jvp(mm_f, {sh_s}, {sh_s}, {vx_s}, 0.0);
    ok_nd = is_nd_f64(j_tie);

    _, j_off = jvp(mm_f, {x_right}, {sh_s}, {vx_s}, {u_s});
    h = 1.0e-5;
    fd_off = (mm_f({x_right} + h * ({vx_s}), {sh_s} + h * ({u_s}))
        - mm_f({x_right} - h * ({vx_s}), {sh_s} - h * ({u_s}))) / (2.0 * h);
    ok_off = slope_is(j_off, fd_off, 1.0e-5)
        && approx(mm_slice_grad({x_right}), ({b_s}) + 0.25 * ({sh_s}), 1.0e-10)
        && approx(mm_slice_grad({x_left}), ({a_s}) + 0.25 * ({sh_s}), 1.0e-10);
    ok_nd && ok_off
}};
"
            ),
            _ => format!(
                "{APPROX_HELPERS}
is_nd_f64(v: f64 | #notDifferentiable) -> bool = match v {{
    #notDifferentiable -> true,
    _ -> false,
}};
clamp_f(x: f64) -> f64 = {{
    lo: f64 = {sh_s};
    hi: f64 = ({sh_s}) + 1.0;
    min(hi, max(lo, x)) * ({a_s})
        + (if x > ({sh_s}) + 0.5 {{ ({b_s}) * x * x }} else {{ ({b_s}) * 0.5 * x }})
}};
clamp_grad_zero(x: f64) -> f64 = grad(clamp_f, x, kinks: #zero);

main() -> bool = {{
    g_lo = grad(clamp_f, {sh_s});
    ok_nd = is_nd_f64(g_lo);

    x_mid = ({sh_s}) + 0.75;
    x_below = ({sh_s}) - 0.5;
    h = 1.0e-5;
    fd_mid = (clamp_f(x_mid + h) - clamp_f(x_mid - h)) / (2.0 * h);
    fd_below = (clamp_f(x_below + h) - clamp_f(x_below - h)) / (2.0 * h);
    ok_off = approx(clamp_grad_zero(x_mid), fd_mid, 1.0e-5)
        && approx(clamp_grad_zero(x_below), fd_below, 1.0e-5);
    ok_nd && ok_off
}};
"
            ),
        };

        let (primal_fn, grad_fn) = match idx % 4 {
            0 => ("kink_f", "kink_grad_zero"),
            1 => ("relu_f", "relu_grad_zero"),
            2 => ("mm_slice", "mm_slice_grad"),
            _ => ("clamp_f", "clamp_grad_zero"),
        };

        out.push(FuzzProgram {
            tag: format!("w39_c2_kink_{idx:02}"),
            category: "cat2_piecewise_kinks",
            source: src,
            expected_canonical: "bool:true",
            audit_elf_deep: idx % 4 == 0,
            fd_probe: Some(FdOracleSpec {
                primal_fn,
                grad_fn,
                hvp_fn: None,
                x0: shift + 0.75,
                v0: vx,
                step_h: 1.0e-4,
                grad_tol: 1.0e-7,
                hvp_tol: 1.0e-5,
            }),
        });
    }
    out
}

/// Category 3 (20 programs): Dead-kink elision & `kinks: #zero` across signed zero (`0.0`/`-0.0`).
pub fn generate_dead_kink_and_zero_subgrad_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20_usize {
        let a = rng.nonzero_eighth_f64(2, 8);
        let b = rng.nonzero_eighth_f64(2, 8);
        let c = rng.eighth_f64(-6, 6);
        let a_s = fmt_f64(a);
        let b_s = fmt_f64(b);
        let c_s = fmt_f64(c);

        let src = if idx % 2 == 0 {
            format!(
                "{APPROX_HELPERS}
slope_is(v: f64 | #notDifferentiable, want: f64, tol: f64) -> bool = match v {{
    #notDifferentiable -> false,
    s -> approx(s, want, tol),
}};
dead_abs(x: f64) -> f64 = {{
    _d1 = abs(x);
    z0: f64 = 0.0;
    _d2 = max(x, z0);
    ({a_s}) * x * x + ({b_s}) * x + ({c_s})
}};
dead_abs_grad(x: f64) -> f64 = grad(dead_abs, x, kinks: #zero);
dead_abs_hvp(x: f64, v: f64) -> f64 = hvp(dead_abs, x, v, kinks: #zero);

main() -> bool = {{
    _, j0 = jvp(dead_abs, 0.0, 1.0);
    _, jn = jvp(dead_abs, -0.0, 1.0);
    _, v0 = vjp(dead_abs, 0.0, 1.0);
    _, vn = vjp(dead_abs, -0.0, 1.0);
    ok_dead = slope_is(grad(dead_abs, 0.0), {b_s}, 1.0e-11)
        && slope_is(grad(dead_abs, -0.0), {b_s}, 1.0e-11)
        && slope_is(j0, {b_s}, 1.0e-11)
        && slope_is(jn, {b_s}, 1.0e-11)
        && slope_is(v0, {b_s}, 1.0e-11)
        && slope_is(vn, {b_s}, 1.0e-11);
    ok_hvp = approx(dead_abs_hvp(0.0, 1.0), 2.0 * ({a_s}), 1.0e-11)
        && approx(dead_abs_hvp(-0.0, 1.0), 2.0 * ({a_s}), 1.0e-11);
    ok_dead && ok_hvp
}};
"
            )
        } else {
            format!(
                "{APPROX_HELPERS}
is_nd_f64(v: f64 | #notDifferentiable) -> bool = match v {{
    #notDifferentiable -> true,
    _ -> false,
}};
live_zero_f(x: f64) -> f64 = ({a_s}) * abs(x) + ({b_s}) * x * x + ({c_s}) * sin(x);
live_zero_grad(x: f64) -> f64 = grad(live_zero_f, x, kinks: #zero);
live_zero_hvp(x: f64, v: f64) -> f64 = hvp(live_zero_f, x, v, kinks: #zero);

main() -> bool = {{
    ok_nd = is_nd_f64(grad(live_zero_f, 0.0)) && is_nd_f64(grad(live_zero_f, -0.0));
    _, jz = jvp(live_zero_f, 0.0, 1.0, kinks: #zero);
    _, vz = vjp(live_zero_f, -0.0, 1.0, kinks: #zero);
    gz0 = live_zero_grad(0.0);
    gzn = live_zero_grad(-0.0);
    hz0 = live_zero_hvp(0.0, 1.0);
    ok_sub = approx(jz, {c_s}, 1.0e-11)
        && approx(vz, {c_s}, 1.0e-11)
        && approx(gz0, {c_s}, 1.0e-11)
        && approx(gzn, {c_s}, 1.0e-11)
        && approx(hz0, 2.0 * ({b_s}), 1.0e-11);
    ok_nd && ok_sub
}};
"
            )
        };

        let (primal_fn, grad_fn, hvp_fn, x0) = if idx % 2 == 0 {
            ("dead_abs", "dead_abs_grad", Some("dead_abs_hvp"), 0.5)
        } else {
            ("live_zero_f", "live_zero_grad", Some("live_zero_hvp"), 0.75)
        };

        out.push(FuzzProgram {
            tag: format!("w39_c3_dead_zero_{idx:02}"),
            category: "cat3_dead_kink_and_zero_subgrad",
            source: src,
            expected_canonical: "bool:true",
            audit_elf_deep: idx % 4 == 0,
            fd_probe: Some(FdOracleSpec {
                primal_fn,
                grad_fn,
                hvp_fn,
                x0,
                v0: 1.0,
                step_h: 1.0e-4,
                grad_tol: 1.0e-7,
                hvp_tol: 1.0e-5,
            }),
        });
    }
    out
}
