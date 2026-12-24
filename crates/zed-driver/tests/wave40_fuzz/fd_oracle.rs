//! Central finite-difference `(f(x + h) - f(x - h)) / (2h)` and
//! `<u, jvp(f)(x, v)> == <vjp(f)(x, u), v>` transpose oracle for Wave 40.

use std::error::Error;

use zed_codegen::JitModule;
use zed_driver::{CompiledUnit, word_to_kernel};
use zed_intern::SymId;
use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext};

use super::prng::FdSpec;

const FD_STEP: f64 = 1e-6;
const TRANSPOSE_TOL: f64 = 1e-7;

struct OracleCtx<'a> {
    tag: &'a str,
    unit: &'a CompiledUnit,
    jit: &'a JitModule,
    fd_tol: f64,
}

fn sym_of(unit: &CompiledUnit, name: &str) -> Result<SymId, Box<dyn Error>> {
    unit.interner
        .get(name)
        .ok_or_else(|| format!("missing function `{name}`").into())
}

fn alloc_f64_pvec(ctx: &mut RtContext, vals: &[f64]) -> Result<OwnedWord, Box<dyn Error>> {
    let elems: Vec<OwnedWord> = vals.iter().map(|&x| OwnedWord::f64(x)).collect();
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_pvec_owned(&refs)?;
    for e in elems {
        ctx.heap.release(e)?;
    }
    Ok(arr)
}

fn call_jit_val(
    jit: &JitModule,
    sym: SymId,
    ctx: &mut RtContext,
    args: &[&OwnedWord],
) -> Result<Value, Box<dyn Error>> {
    let out = jit.call_by_name_owned(sym, ctx, args)?;
    let val = word_to_kernel(ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    Ok(val)
}

fn as_f64(v: &Value) -> Result<f64, Box<dyn Error>> {
    match v {
        Value::F64(f) => Ok(f.get()),
        other => Err(format!("expected F64, got {other:?}").into()),
    }
}

fn as_f64_vec(v: &Value) -> Result<Vec<f64>, Box<dyn Error>> {
    match v {
        Value::Family(map) => map.values().map(as_f64).collect(),
        Value::Tuple(es) => es.iter().map(as_f64).collect(),
        other => Err(format!("expected f64 array/tuple, got {other:?}").into()),
    }
}

fn rel_abs_err(got: f64, want: f64) -> f64 {
    if !got.is_finite() || !want.is_finite() {
        return f64::INFINITY;
    }
    let diff = (got - want).abs();
    let denom = 1.0_f64.max(want.abs()).max(got.abs());
    diff / denom
}

/// Runs central FD + transpose identity verification on `spec`.
pub fn verify_fd_and_transpose(
    tag: &str,
    unit: &CompiledUnit,
    jit: &JitModule,
    ctx: &mut RtContext,
    spec: &FdSpec,
    fd_tol: f64,
) -> Result<(f64, f64), Box<dyn Error>> {
    let oc = OracleCtx {
        tag,
        unit,
        jit,
        fd_tol,
    };
    match spec {
        FdSpec::Scalar2 { x, y, dx, dy, u } => verify_scalar2(&oc, ctx, (*x, *y, *dx, *dy, *u)),
        FdSpec::ArrScalar { xs, s, dxs, ds, u } => {
            verify_arr_scalar(&oc, ctx, xs, dxs, (*s, *ds, *u))
        }
    }
}

fn verify_scalar2(
    oc: &OracleCtx<'_>,
    ctx: &mut RtContext,
    (x, y, dx, dy, u): (f64, f64, f64, f64, f64),
) -> Result<(f64, f64), Box<dyn Error>> {
    let s_primal = sym_of(oc.unit, "primal")?;
    let s_grad = sym_of(oc.unit, "run_grad")?;
    let s_vjp = sym_of(oc.unit, "run_vjp")?;
    let s_jvp = sym_of(oc.unit, "run_jvp")?;

    let (wx, wy, wdx, wdy, wu) = (
        OwnedWord::f64(x),
        OwnedWord::f64(y),
        OwnedWord::f64(dx),
        OwnedWord::f64(dy),
        OwnedWord::f64(u),
    );
    let p0 = as_f64(&call_jit_val(oc.jit, s_primal, ctx, &[&wx, &wy])?)?;
    let g_vec = as_f64_vec(&call_jit_val(oc.jit, s_grad, ctx, &[&wx, &wy])?)?;
    if g_vec.len() != 2 {
        return Err(format!("[{}] expected 2 grad elems, got {}", oc.tag, g_vec.len()).into());
    }
    let (gx, gy) = (g_vec[0], g_vec[1]);

    let vjp_vec = as_f64_vec(&call_jit_val(oc.jit, s_vjp, ctx, &[&wx, &wy, &wu])?)?;
    if vjp_vec.len() != 3 {
        return Err(format!("[{}] expected 3 vjp elems, got {}", oc.tag, vjp_vec.len()).into());
    }
    let (vjp_p, vx, vy) = (vjp_vec[0], vjp_vec[1], vjp_vec[2]);

    let jvp_vec = as_f64_vec(&call_jit_val(oc.jit, s_jvp, ctx, &[&wx, &wy, &wdx, &wdy])?)?;
    if jvp_vec.len() != 2 {
        return Err(format!("[{}] expected 2 jvp elems, got {}", oc.tag, jvp_vec.len()).into());
    }
    let (jvp_p, jvp_d) = (jvp_vec[0], jvp_vec[1]);

    if rel_abs_err(vjp_p, p0) > TRANSPOSE_TOL || rel_abs_err(jvp_p, p0) > TRANSPOSE_TOL {
        return Err(format!(
            "[{}] primal mismatch: p0={p0} vjp={vjp_p} jvp={jvp_p}",
            oc.tag
        )
        .into());
    }
    let lhs = u * jvp_d;
    let rhs = vx * dx + vy * dy;
    let tr_err = rel_abs_err(lhs, rhs)
        .max(rel_abs_err(vx, u * gx))
        .max(rel_abs_err(vy, u * gy));
    if tr_err > TRANSPOSE_TOL {
        return Err(format!(
            "[{}] transpose/grad mismatch: err={tr_err:.3e} lhs={lhs} rhs={rhs} g=({gx},{gy})",
            oc.tag
        )
        .into());
    }

    let (wxp, wxm, wyp, wym) = (
        OwnedWord::f64(x + FD_STEP),
        OwnedWord::f64(x - FD_STEP),
        OwnedWord::f64(y + FD_STEP),
        OwnedWord::f64(y - FD_STEP),
    );
    let fd_x = (as_f64(&call_jit_val(oc.jit, s_primal, ctx, &[&wxp, &wy])?)?
        - as_f64(&call_jit_val(oc.jit, s_primal, ctx, &[&wxm, &wy])?)?)
        / (2.0 * FD_STEP);
    let fd_y = (as_f64(&call_jit_val(oc.jit, s_primal, ctx, &[&wx, &wyp])?)?
        - as_f64(&call_jit_val(oc.jit, s_primal, ctx, &[&wx, &wym])?)?)
        / (2.0 * FD_STEP);
    let fd_err = rel_abs_err(gx, fd_x).max(rel_abs_err(gy, fd_y));
    if fd_err > oc.fd_tol {
        return Err(format!(
            "[{}] central FD mismatch: err={fd_err:.3e} > {:.1e} | grad=({gx:.8},{gy:.8}) fd=({fd_x:.8},{fd_y:.8})",
            oc.tag, oc.fd_tol
        )
        .into());
    }
    Ok((fd_err, tr_err))
}

fn verify_arr_scalar(
    oc: &OracleCtx<'_>,
    ctx: &mut RtContext,
    xs: &[f64],
    dxs: &[f64],
    (s, ds, u): (f64, f64, f64),
) -> Result<(f64, f64), Box<dyn Error>> {
    let s_primal = sym_of(oc.unit, "primal")?;
    let s_grad = sym_of(oc.unit, "run_grad")?;
    let s_vjp = sym_of(oc.unit, "run_vjp")?;
    let s_jvp = sym_of(oc.unit, "run_jvp")?;

    let wxs = alloc_f64_pvec(ctx, xs)?;
    let wdxs = alloc_f64_pvec(ctx, dxs)?;
    let (ws, wds, wu) = (OwnedWord::f64(s), OwnedWord::f64(ds), OwnedWord::f64(u));

    let p0 = as_f64(&call_jit_val(oc.jit, s_primal, ctx, &[&wxs, &ws])?)?;
    let mut g_vec = as_f64_vec(&call_jit_val(oc.jit, s_grad, ctx, &[&wxs, &ws])?)?;
    let g_s = g_vec.pop().ok_or("empty grad array")?;
    let g_xs = g_vec;

    let mut vjp_vec = as_f64_vec(&call_jit_val(oc.jit, s_vjp, ctx, &[&wxs, &ws, &wu])?)?;
    let vjp_p = vjp_vec.pop().ok_or("empty vjp array (primal)")?;
    let v_s = vjp_vec.pop().ok_or("empty vjp array (scalar)")?;
    let v_xs = vjp_vec;

    let jvp_vec = as_f64_vec(&call_jit_val(
        oc.jit,
        s_jvp,
        ctx,
        &[&wxs, &ws, &wdxs, &wds],
    )?)?;
    if jvp_vec.len() != 2 {
        return Err(format!("[{}] expected 2 jvp elems, got {}", oc.tag, jvp_vec.len()).into());
    }
    let (jvp_p, jvp_d) = (jvp_vec[0], jvp_vec[1]);

    ctx.heap.release(wxs)?;
    ctx.heap.release(wdxs)?;

    if rel_abs_err(vjp_p, p0) > TRANSPOSE_TOL || rel_abs_err(jvp_p, p0) > TRANSPOSE_TOL {
        return Err(format!(
            "[{}] primal mismatch: p0={p0} vjp={vjp_p} jvp={jvp_p}",
            oc.tag
        )
        .into());
    }
    let lhs = u * jvp_d;
    let dot_xs: f64 = v_xs.iter().zip(dxs.iter()).map(|(a, b)| a * b).sum();
    let rhs = dot_xs + v_s * ds;
    let mut tr_err = rel_abs_err(lhs, rhs).max(rel_abs_err(v_s, u * g_s));
    if g_xs.len() != xs.len() || v_xs.len() != xs.len() {
        return Err(format!(
            "[{}] cotangent len mismatch: g={} v={} want={}",
            oc.tag,
            g_xs.len(),
            v_xs.len(),
            xs.len()
        )
        .into());
    }
    for (gi, vi) in g_xs.iter().zip(v_xs.iter()) {
        tr_err = tr_err.max(rel_abs_err(*vi, u * *gi));
    }
    if tr_err > TRANSPOSE_TOL {
        return Err(format!("[{}] array transpose mismatch: err={tr_err:.3e}", oc.tag).into());
    }

    let mut max_fd_err = 0.0_f64;
    for idx in 0..xs.len() {
        let mut xp = xs.to_vec();
        let mut xm = xs.to_vec();
        xp[idx] += FD_STEP;
        xm[idx] -= FD_STEP;
        let wxp = alloc_f64_pvec(ctx, &xp)?;
        let wxm = alloc_f64_pvec(ctx, &xm)?;
        let fp = as_f64(&call_jit_val(oc.jit, s_primal, ctx, &[&wxp, &ws])?)?;
        let fm = as_f64(&call_jit_val(oc.jit, s_primal, ctx, &[&wxm, &ws])?)?;
        ctx.heap.release(wxp)?;
        ctx.heap.release(wxm)?;
        let fd_i = (fp - fm) / (2.0 * FD_STEP);
        let err_i = rel_abs_err(g_xs[idx], fd_i);
        max_fd_err = max_fd_err.max(err_i);
        if err_i > oc.fd_tol {
            return Err(format!(
                "[{}] array FD mismatch at xs[{idx}]: err={err_i:.3e} > {:.1e} | grad={:.8} fd={:.8}",
                oc.tag, oc.fd_tol, g_xs[idx], fd_i
            )
            .into());
        }
    }
    let wxs2 = alloc_f64_pvec(ctx, xs)?;
    let (wsp, wsm) = (OwnedWord::f64(s + FD_STEP), OwnedWord::f64(s - FD_STEP));
    let fp = as_f64(&call_jit_val(oc.jit, s_primal, ctx, &[&wxs2, &wsp])?)?;
    let fm = as_f64(&call_jit_val(oc.jit, s_primal, ctx, &[&wxs2, &wsm])?)?;
    ctx.heap.release(wxs2)?;
    let fd_s = (fp - fm) / (2.0 * FD_STEP);
    let err_s = rel_abs_err(g_s, fd_s);
    max_fd_err = max_fd_err.max(err_s);
    if err_s > oc.fd_tol {
        return Err(format!(
            "[{}] scalar FD mismatch at s: err={err_s:.3e} > {:.1e} | grad={g_s:.8} fd={fd_s:.8}",
            oc.tag, oc.fd_tol
        )
        .into());
    }
    Ok((max_fd_err, tr_err))
}
