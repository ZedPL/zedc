//! Generators for Wave 39 Categories 4–6 (60 deterministic seeded AD programs):
//! - Cat 4 (20 programs): Revolve-checkpointed `Theta` loops verifying exact
//!   `Linear == Revolve(checkpoints: C, steps: T) == Online(checkpoints: C)` parity
//!   for both `grad` and `hvp` plus analytical-vs-FD agreement.
//! - Cat 5 (20 programs): Vector (`[f64]`), record, and closure AD verifying `jvp`/`vjp`
//!   transpose identity and central FD directional derivative agreement.
//! - Cat 6 (20 programs): Adversarial combined kinked `Theta` loops under Revolve/Online
//!   checkpointing (`kinks: #zero`) and higher-order `jvp(grad(f))` vs `hvp(f)` parity.

use super::prng::{FdOracleSpec, FuzzProgram, SeedRng, fmt_f64};

const APPROX_HELPERS: &str = r#"
approx(a: f64, b: f64, tol: f64) -> bool = {
    d = a - b;
    (if d < 0.0 { -d } else { d }) <= tol
};
"#;

/// Category 4 (20 programs): Revolve-checkpointed `Theta` loops (`Linear == Revolve == Online`).
pub fn generate_revolve_theta_loop_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20_usize {
        let steps = rng.range_usize(4, 14);
        let ckpts = rng.range_usize(2, 4);
        let alpha = rng.eighth_f64(3, 5);
        let beta = rng.nonzero_eighth_f64(1, 2) * 0.5;
        let gamma = rng.eighth_f64(-2, 2);
        let x0 = rng.eighth_f64(-4, 4);
        let v0 = rng.nonzero_eighth_f64(2, 6);

        let a_s = fmt_f64(alpha);
        let b_s = fmt_f64(beta);
        let g_s = fmt_f64(gamma);
        let x0_s = fmt_f64(x0);
        let v0_s = fmt_f64(v0);

        let loop_body = match idx % 3 {
            0 => format!(
                "loop k {{
    while k < n;
    initial .s = x;
    s' = s * ({a_s}) + ({b_s}) * s * s + ({g_s});
}}.s"
            ),
            1 => format!(
                "loop k {{
    while k < n;
    initial .s = x;
    s' = s * ({a_s}) + ({b_s}) * sin(s) + ({g_s});
}}.s"
            ),
            _ => format!(
                "loop k {{
    while k < n;
    initial .s = x;
    initial t = x * 0.5 + 0.125;
    s' = s * ({a_s}) + ({b_s}) * t * t + ({g_s});
    t' = t * 0.5 + 0.125 * s;
}}.s"
            ),
        };

        let src = format!(
            "{APPROX_HELPERS}
theta_dyn(x: f64, n: int) -> f64 = {loop_body};
theta_fixed(x: f64) -> f64 = theta_dyn(x, {steps});
theta_grad_rev(x: f64) -> f64 = {{
    gx, _ = grad(theta_dyn, x, {steps}, checkpoints: {ckpts}, steps: {steps});
    gx
}};
theta_hvp_rev(x: f64, v: f64) -> f64 = {{
    hx, _ = hvp(theta_dyn, x, {steps}, v, (), checkpoints: {ckpts}, steps: {steps});
    hx
}};

main() -> bool = {{
    gl, _ = grad(theta_dyn, {x0_s}, {steps});
    gr, _ = grad(theta_dyn, {x0_s}, {steps}, checkpoints: {ckpts}, steps: {steps});
    go, _ = grad(theta_dyn, {x0_s}, {steps}, checkpoints: {ckpts});
    ok_grad_eq = (gl == gr) && (gl == go);

    hl, _ = hvp(theta_dyn, {x0_s}, {steps}, {v0_s}, ());
    hr, _ = hvp(theta_dyn, {x0_s}, {steps}, {v0_s}, (), checkpoints: {ckpts}, steps: {steps});
    ho, _ = hvp(theta_dyn, {x0_s}, {steps}, {v0_s}, (), checkpoints: {ckpts});
    ok_hvp_eq = (hl == hr) && (hl == ho);

    _, jdy = jvp(theta_fixed, {x0_s}, {v0_s});
    h = 1.0e-5;
    fd_g = (theta_fixed({x0_s} + h) - theta_fixed({x0_s} - h)) / (2.0 * h);
    fd_h = (theta_grad_rev({x0_s} + h * ({v0_s})) - theta_grad_rev({x0_s} - h * ({v0_s}))) / (2.0 * h);
    ok_fd = approx(jdy, gl * ({v0_s}), 1.0e-10)
        && approx(gr, fd_g, 1.0e-5)
        && approx(hr, fd_h, 1.0e-4);
    ok_grad_eq && ok_hvp_eq && ok_fd
}};
"
        );

        out.push(FuzzProgram {
            tag: format!("w39_c4_revolve_{idx:02}"),
            category: "cat4_revolve_theta_loops",
            source: src,
            expected_canonical: "bool:true",
            audit_elf_deep: idx % 4 == 0,
            fd_probe: Some(FdOracleSpec {
                primal_fn: "theta_fixed",
                grad_fn: "theta_grad_rev",
                hvp_fn: Some("theta_hvp_rev"),
                x0,
                v0,
                step_h: 1.0e-4,
                grad_tol: 1.0e-6,
                hvp_tol: 1.0e-4,
            }),
        });
    }
    out
}

/// Category 5 (20 programs): Vector (`[f64]`), record, and closure AD transpose + FD agreement.
pub fn generate_vector_record_ad_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20_usize {
        let x0 = rng.eighth_f64(-6, 6);
        let x1 = rng.eighth_f64(-6, 6);
        let x2 = rng.eighth_f64(-6, 6);
        let dx0 = rng.nonzero_eighth_f64(2, 6);
        let dx1 = rng.nonzero_eighth_f64(2, 6);
        let dx2 = rng.nonzero_eighth_f64(2, 6);
        let pw = rng.nonzero_eighth_f64(2, 8);
        let pb = rng.eighth_f64(-6, 6);
        let dpw = rng.nonzero_eighth_f64(1, 5);
        let dpb = rng.nonzero_eighth_f64(1, 5);
        let s = rng.nonzero_eighth_f64(2, 6);
        let ds = rng.nonzero_eighth_f64(1, 5);
        let u = rng.nonzero_eighth_f64(2, 6);
        let iters = rng.range_usize(2, 5);

        let x0_s = fmt_f64(x0);
        let x1_s = fmt_f64(x1);
        let x2_s = fmt_f64(x2);
        let dx0_s = fmt_f64(dx0);
        let dx1_s = fmt_f64(dx1);
        let dx2_s = fmt_f64(dx2);
        let pw_s = fmt_f64(pw);
        let pb_s = fmt_f64(pb);
        let dpw_s = fmt_f64(dpw);
        let dpb_s = fmt_f64(dpb);
        let s_s = fmt_f64(s);
        let ds_s = fmt_f64(ds);
        let u_s = fmt_f64(u);

        let extra_term = match idx % 3 {
            0 => "base * s + p.b * p.b",
            1 => "base * 0.5 + sin(s * p.w) + p.b",
            _ => "base * p.w + (s * s) / (1.0 + p.b * p.b)",
        };

        let src = format!(
            "{APPROX_HELPERS}
type Params = {{ b: f64, w: f64 }};

vec_agg(xs: [f64], p: Params, s: f64) -> f64 = {{
    affine = (t: f64) -> p.w * t + p.b;
    pushed = xs.push(s * 0.5);
    patched = pushed.set(0, (xs[0] else #outOfBounds -> 0.0) * p.w + p.b)
        else #outOfBounds -> pushed;
    joined = patched ++ [s * p.w];
    seg = joined.slice(0, 3);
    base = affine(seg[0] else #outOfBounds -> 0.0)
        + (seg[1] else #outOfBounds -> 0.0) * (seg[2] else #outOfBounds -> 0.0);
    branch = if s > 0.0 {{ {extra_term} }} else {{ base * 0.5 - s * p.w }};
    loop k {{
        while k < {iters};
        initial .acc = branch;
        acc' = acc * 0.625 + p.b * 0.25 + (xs[1] else #outOfBounds -> 0.0) * 0.125;
    }}.acc
}};

scalar_slice(t: f64) -> f64 =
    vec_agg([{x0_s} + t * ({dx0_s}), {x1_s} + t * ({dx1_s}), {x2_s} + t * ({dx2_s})],
        {{ b: {pb_s} + t * ({dpb_s}), w: {pw_s} + t * ({dpw_s}) }},
        {s_s} + t * ({ds_s}));
scalar_slice_grad(t: f64) -> f64 = grad(scalar_slice, t);

main() -> bool = {{
    xs = [{x0_s}, {x1_s}, {x2_s}];
    dxs = [{dx0_s}, {dx1_s}, {dx2_s}];
    p = {{ b: {pb_s}, w: {pw_s} }};
    dp = {{ b: {dpb_s}, w: {dpw_s} }};

    jy, jdy = jvp(vec_agg, xs, p, {s_s}, dxs, dp, {ds_s});
    vy, pb_fn = vjp(vec_agg, xs, p, {s_s});
    gxs, gp, gs = pb_fn({u_s});

    lhs = jdy * ({u_s});
    rhs = (gxs[0] else #outOfBounds -> 0.0) * ({dx0_s})
        + (gxs[1] else #outOfBounds -> 0.0) * ({dx1_s})
        + (gxs[2] else #outOfBounds -> 0.0) * ({dx2_s})
        + gp.b * ({dpb_s}) + gp.w * ({dpw_s}) + gs * ({ds_s});

    h = 1.0e-5;
    fd_dir = (scalar_slice(h) - scalar_slice(-h)) / (2.0 * h);
    approx(jy, vy, 1.0e-11)
        && approx(lhs, rhs, 1.0e-9)
        && approx(jdy, fd_dir, 1.0e-5)
}};
"
        );

        out.push(FuzzProgram {
            tag: format!("w39_c5_vec_ad_{idx:02}"),
            category: "cat5_vector_record_ad",
            source: src,
            expected_canonical: "bool:true",
            audit_elf_deep: idx % 4 == 0,
            fd_probe: Some(FdOracleSpec {
                primal_fn: "scalar_slice",
                grad_fn: "scalar_slice_grad",
                hvp_fn: None,
                x0: 0.0,
                v0: 1.0,
                step_h: 1.0e-4,
                grad_tol: 1.0e-6,
                hvp_tol: 1.0e-4,
            }),
        });
    }
    out
}

/// Category 6 (20 programs): Kinked Revolve loops (`kinks: #zero`) & higher-order `jvp(grad(f)) == hvp(f)`.
pub fn generate_higher_order_kinked_revolve_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20_usize {
        let steps = rng.range_usize(4, 10);
        let ckpts = rng.range_usize(2, 4);
        let a = rng.eighth_f64(2, 4);
        let b = rng.nonzero_eighth_f64(1, 2) * 0.5;
        let x0 = rng.eighth_f64(2, 6);
        let v0 = rng.nonzero_eighth_f64(2, 6);

        let a_s = fmt_f64(a);
        let b_s = fmt_f64(b);
        let x0_s = fmt_f64(x0);
        let v0_s = fmt_f64(v0);

        let src = if idx % 2 == 0 {
            format!(
                "{APPROX_HELPERS}
kink_loop(x: f64, n: int) -> f64 = loop k {{
    while k < n;
    initial .s = x;
    s' = 0.5 * s + ({a_s}) * abs(s) + ({b_s}) * s * s + 0.25;
}}.s;
kink_loop_fixed(x: f64) -> f64 = kink_loop(x, {steps});
kink_loop_grad(x: f64) -> f64 = {{
    gx, _ = grad(kink_loop, x, {steps}, checkpoints: {ckpts}, steps: {steps}, kinks: #zero);
    gx
}};

main() -> bool = {{
    gl, _ = grad(kink_loop, {x0_s}, {steps}, kinks: #zero);
    gr, _ = grad(kink_loop, {x0_s}, {steps}, checkpoints: {ckpts}, steps: {steps}, kinks: #zero);
    go, _ = grad(kink_loop, {x0_s}, {steps}, checkpoints: {ckpts}, kinks: #zero);
    ok_eq = (gl == gr) && (gl == go);

    _, jdy = jvp(kink_loop_fixed, {x0_s}, {v0_s}, kinks: #zero);
    h = 1.0e-5;
    fd_g = (kink_loop_fixed({x0_s} + h) - kink_loop_fixed({x0_s} - h)) / (2.0 * h);
    ok_eq && approx(jdy, gl * ({v0_s}), 1.0e-10) && approx(gr, fd_g, 1.0e-5)
}};
"
            )
        } else {
            format!(
                "{APPROX_HELPERS}
ho_loop(x: f64, n: int) -> f64 = {{
    _dead = abs(x);
    loop k {{
        while k < n;
        initial .s = x;
        s' = 0.5 * s + ({b_s}) * s * s + ({a_s}) * 0.25;
    }}.s
}};
ho_fixed(x: f64) -> f64 = ho_loop(x, {steps});
ho_grad(x: f64) -> f64 = {{
    g, _ = grad(ho_loop, x, {steps}, checkpoints: {ckpts}, steps: {steps}, kinks: #zero);
    g
}};
ho_hvp(x: f64, v: f64) -> f64 = {{
    hv, _ = hvp(ho_loop, x, {steps}, v, (), checkpoints: {ckpts}, steps: {steps}, kinks: #zero);
    hv
}};

main() -> bool = {{
    hv_lin, _ = hvp(ho_loop, {x0_s}, {steps}, {v0_s}, (), kinks: #zero);
    hv_rev = ho_hvp({x0_s}, {v0_s});
    hv_onl, _ = hvp(ho_loop, {x0_s}, {steps}, {v0_s}, (), checkpoints: {ckpts}, kinks: #zero);
    hv_neg0 = ho_hvp(-0.0, {v0_s});
    hv_pos0 = ho_hvp(0.0, {v0_s});
    h = 1.0e-5;
    fd_h = (ho_grad({x0_s} + h * ({v0_s})) - ho_grad({x0_s} - h * ({v0_s}))) / (2.0 * h);
    approx(hv_lin, hv_rev, 1.0e-12)
        && approx(hv_lin, hv_onl, 1.0e-12)
        && approx(hv_rev, fd_h, 1.0e-4)
        && approx(hv_neg0, hv_pos0, 1.0e-11)
}};
"
            )
        };

        let (primal_fn, grad_fn, hvp_fn) = if idx % 2 == 0 {
            ("kink_loop_fixed", "kink_loop_grad", None)
        } else {
            ("ho_fixed", "ho_grad", Some("ho_hvp"))
        };

        out.push(FuzzProgram {
            tag: format!("w39_c6_ho_revolve_{idx:02}"),
            category: "cat6_higher_order_kinked_revolve",
            source: src,
            expected_canonical: "bool:true",
            audit_elf_deep: idx % 4 == 0,
            fd_probe: Some(FdOracleSpec {
                primal_fn,
                grad_fn,
                hvp_fn,
                x0,
                v0,
                step_h: 1.0e-4,
                grad_tol: 1.0e-6,
                hvp_tol: 1.0e-4,
            }),
        });
    }
    out
}
