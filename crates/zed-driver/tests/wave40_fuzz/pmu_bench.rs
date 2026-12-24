//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`)
//! for Wave 40 Reverse-Mode AD (`vjp`/`grad`) over `Theta`, `Gamma`, `ElseHandle`,
//! `ArraySet`, `bget`/`bset`, and NN layer kernels, plus `ZED_RT_ASSERT_UNIQUE=1`
//! (`unique_poison_trips() == 0`, `live_objects() == 0`) and fail-closed negative controls.

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BytesExpectation, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_allocating, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, MiddleEndLevel, SyntaxMode, compile_source_with_mode};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

use super::harness::TestRes;

const SCALAR_SMALL_N: usize = 512;
const ARRAY_SMALL_N: usize = 64;
const SAMPLES: usize = 5;
const O1_HEAP_MAX_RATIO: f64 = 1.5;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const PMU_WORKLOAD_SRC: &str = r#"
bget(xs: [f64], i: int) -> f64 = xs[i] else #outOfBounds -> 0.0;
bset(xs: [f64], i: int, v: f64) -> [f64] = xs.set(i, v) else #outOfBounds -> xs;
silu(z: f64) -> f64 = z / (1.0 + exp(-z));

energy(x: f64, y: f64) -> f64 =
  0.25 * (x * x - 1.0) * (x * x - 1.0) + 0.5 * y * y + 0.1 * x * y;

bench_theta_vjp_zero_alloc(n: int) -> f64 {
  loop i {
    initial .x = 0.35;
    while i < n;
    (val, vg) = vjp(energy, x, 0.5, 1.0);
    (gx, _) = vg;
    x' = x - 0.001 * (gx + 0.05 * val);
  }.x
}

stencil_gamma_loss(xs: [f64], s: f64) -> f64 {
  n = xs.len;
  loop i {
    initial .acc = 0.0;
    while i < n;
    c = bget(xs, i);
    upd = if c > 0.0 { c * 0.8 + s * 0.1 } else { c * 0.6 - s * 0.05 };
    acc' = acc + 0.5 * upd * upd;
  }.acc
}

bench_gamma_bget_bset_grad(n: int) -> f64 {
  base = [0.35, -0.25, 0.45, -0.15];
  loop k {
    initial .acc = 0.0;
    while k < n;
    (gxs, gs) = grad(stencil_gamma_loss, base, 0.5);
    acc' = acc + gs + bget(gxs, 0) + bget(gxs, 3);
  }.acc
}

nn_conv_silu_loss(xs: [f64], s: f64) -> f64 {
  n = xs.len;
  loop i {
    initial .acc = 0.0;
    while i < n;
    il = if i > 0 { i - 1 } else { 0 };
    ir = if i + 1 < n { i + 1 } else { n - 1 };
    z = 0.25 * bget(xs, il) + 0.5 * bget(xs, i) * s + 0.25 * bget(xs, ir);
    a = silu(z);
    acc' = acc + 0.5 * a * a;
  }.acc
}

bench_nn_silu_grad(n: int) -> f64 {
  base = [0.35, -0.25, 0.45, -0.15];
  loop k {
    initial .acc = 0.0;
    while k < n;
    (gxs, gs) = grad(nn_conv_silu_loss, base, 0.75);
    acc' = acc + gs + bget(gxs, 0) + bget(gxs, 3);
  }.acc
}

make_f64_vec(n: int) -> [f64] = loop i {
  initial .out: [f64] = [];
  while i < n;
  out' = out.push(0.25 + f64(i mod 7) * 0.1);
}.out;

bench_else_arrayset_inplace_grad(n: int) -> f64 {
  base = make_f64_vec(32);
  v = loop k {
    initial .arr = base;
    while k < n;
    idx = (k mod 40) - 4;
    cur = bget(arr, k mod 32);
    (gx, _) = grad(energy, cur, 0.5);
    arr' = arr.set(idx, cur - 0.001 * gx) else _ -> arr;
  }.arr;
  bget(v, 0) + bget(v, 15)
}

inner_quad(j: int, acc: int) -> int =
  if j <= 0 { acc } else { inner_quad(j - 1, (acc + j * 3) mod 1000003) };
outer_quad(i: int, n: int, acc: int) -> int =
  if i <= 0 { acc } else { outer_quad(i - 1, n, inner_quad(n, acc)) };
bench_neg_zed_quadratic(n: int) -> int = outer_quad(n, n, 0);

main() -> f64 {
  bench_theta_vjp_zero_alloc(8) + bench_gamma_bget_bset_grad(4)
    + bench_nn_silu_grad(4) + bench_else_arrayset_inplace_grad(8)
    + f64(bench_neg_zed_quadratic(4))
}
"#;

fn compile_post_pe_jit(
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<SymId>), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "wave40_pmu_workloads.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Debug),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err(format!(
            "Wave 40 PMU workload compile errors:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        )
        .into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let syms: Vec<SymId> = names
        .iter()
        .map(|n| {
            unit.interner
                .get(n)
                .ok_or_else(|| format!("missing function `{n}`"))
        })
        .collect::<Result<_, _>>()?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    Ok((jit, syms))
}

fn verify_ctx_clean(label: &str, ctx: &RefCell<RtContext>) -> TestRes {
    let c = ctx.borrow();
    if c.heap.unique_poison_trips() != 0 {
        return Err(format!(
            "{label}: ZED_RT_ASSERT_UNIQUE tripped {} times",
            c.heap.unique_poison_trips()
        )
        .into());
    }
    if c.heap.live_objects() != 0 {
        return Err(format!("{label}: live_objects() == {}", c.heap.live_objects()).into());
    }
    Ok(())
}

fn invoke_owned_release(
    jit: &JitModule,
    sym: SymId,
    ctx: &RefCell<RtContext>,
    arg: &OwnedWord,
) -> TestRes {
    let out = jit.call_by_name_owned(sym, &mut ctx.borrow_mut(), &[arg])?;
    black_box(&out);
    ctx.borrow_mut().heap.release(out)?;
    Ok(())
}

fn check_linear_report(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes_ratio: Option<f64>,
) -> TestRes {
    eprintln!(
        "[wave40-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)
        .map_err(|e| format!("{}: bytes check ({bytes_exp:?}) failed: {e}", rep.name))?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
        .map_err(|e| format!("{}: linear work check failed: {e}", rep.name))?;
    if rep.work_ratio > max_work {
        return Err(format!(
            "{}: work_ratio {:.2}x > {:.2}x",
            rep.name, rep.work_ratio, max_work
        )
        .into());
    }
    if let (Some(limit), Some(br)) = (max_bytes_ratio, rep.bytes_ratio)
        && br > limit
    {
        return Err(format!("{}: bytes_ratio {:.2}x > {:.2}x", rep.name, br, limit).into());
    }
    Ok(())
}

fn run_array_ad_bench(name: &str, jit: &JitModule, sym: SymId) -> TestRes {
    let rep = check_scaling_fresh(
        name,
        ARRAY_SMALL_N,
        SAMPLES,
        |n| {
            let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
            c.heap.set_assert_unique_poison(true);
            (RefCell::new(c), OwnedWord::int(n as i64))
        },
        |(fresh_ctx, arg)| {
            let res = invoke_owned_release(jit, sym, &fresh_ctx, &arg);
            assert!(res.is_ok(), "{name}: {res:?}");
            assert!(verify_ctx_clean(name, &fresh_ctx).is_ok());
        },
    )?;
    check_linear_report(
        &rep,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        Some(HARD_LIMIT_RATIO),
    )
}

/// Runs all Wave 40 Core-0 PMU scaling benchmarks and fail-closed negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, syms) = compile_post_pe_jit(
        PMU_WORKLOAD_SRC,
        &[
            "bench_theta_vjp_zero_alloc",
            "bench_gamma_bget_bset_grad",
            "bench_nn_silu_grad",
            "bench_else_arrayset_inplace_grad",
            "bench_neg_zed_quadratic",
        ],
    )?;

    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let ctx = RefCell::new(rt);

    // 1. Scalar Theta VJP loop: O(n) instructions, 0 heap bytes.
    let rep_scalar = check_scaling(
        "wave40_ad_theta_vjp_zero_alloc",
        SCALAR_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let res = invoke_owned_release(&jit, syms[0], &ctx, arg);
            assert!(res.is_ok(), "wave40_ad_theta_vjp_zero_alloc: {res:?}");
        },
    )?;
    verify_ctx_clean("wave40_ad_theta_vjp_zero_alloc", &ctx)?;
    check_linear_report(
        &rep_scalar,
        BytesExpectation::ExpectZero,
        LINEAR_WORK_CAP,
        None,
    )?;

    // 2. Gamma + ElseHandle + bget/bset ArraySet grad over [f64]: O(n) work, MustAllocate.
    run_array_ad_bench("wave40_ad_gamma_bget_bset_linear", &jit, syms[1])?;

    // 3. NN 1D-conv + SiLU + MSE layer grad over [f64]: O(n) work, MustAllocate.
    run_array_ad_bench("wave40_ad_nn_silu_layer_linear", &jit, syms[2])?;

    // 4. ElseHandle ArraySet in-place loop + grad: O(n) work, O(1) heap (<= 1.5x).
    let rep_o1 = check_scaling_fresh(
        "wave40_ad_else_arrayset_o1_heap",
        SCALAR_SMALL_N,
        SAMPLES,
        |n| {
            let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
            c.heap.set_assert_unique_poison(true);
            (RefCell::new(c), OwnedWord::int(n as i64))
        },
        |(fresh_ctx, arg)| {
            let res = invoke_owned_release(&jit, syms[3], &fresh_ctx, &arg);
            assert!(res.is_ok(), "wave40_ad_else_arrayset_o1_heap: {res:?}");
            assert!(verify_ctx_clean("wave40_ad_else_arrayset_o1_heap", &fresh_ctx).is_ok());
        },
    )?;
    check_linear_report(
        &rep_o1,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        Some(O1_HEAP_MAX_RATIO),
    )?;

    run_fail_closed_negative_controls(&jit, syms[4], &ctx)
}

fn run_fail_closed_negative_controls(
    jit: &JitModule,
    zed_quad_sym: SymId,
    ctx: &RefCell<RtContext>,
) -> TestRes {
    // 1. Real compiled Zed O(n^2) loop MUST fail 1x -> 8x scaling check.
    let zed_quad_res = check_scaling(
        "wave40_neg_zed_quadratic",
        64,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let _ = invoke_owned_release(jit, zed_quad_sym, ctx, arg);
        },
    );
    verify_ctx_clean("wave40_neg_zed_quadratic", ctx)?;
    if let Ok(rep) = zed_quad_res
        && rep.work_ratio <= HARD_LIMIT_RATIO
    {
        return Err(format!(
            "neg_zed_quad failed: O(n^2) Zed loop ratio {:.2}x <= {:.1}x",
            rep.work_ratio, HARD_LIMIT_RATIO
        )
        .into());
    }

    // 2. Rust O(n^2) loop negative control.
    let quad_res = check_scaling(
        "wave40_neg_rust_quadratic",
        128,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s);
        },
    );
    if let Ok(rep) = quad_res
        && rep.work_ratio <= HARD_LIMIT_RATIO
    {
        return Err(format!(
            "neg_rust_quad failed: ratio {:.2}x <= {:.1}x",
            rep.work_ratio, HARD_LIMIT_RATIO
        )
        .into());
    }

    // 3. Constant-work LCG negative control must fail WorkExpectation::Linear(3.0).
    let sub_rep = check_scaling(
        "wave40_neg_sub_lcg",
        SCALAR_SMALL_N,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = (n as u64) | 1;
            for i in 0..512_usize {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s);
        },
    )?;
    if sub_rep
        .assert_work(WorkExpectation::Linear { min_ratio: 3.0 })
        .is_ok()
    {
        return Err(format!(
            "neg_sub_lcg failed: constant LCG passed Linear(3.0): {:.2}x",
            sub_rep.work_ratio
        )
        .into());
    }

    // 4. Allocation polarity negative controls + invalid Zed rejection.
    let alloc_rep = check_scaling_allocating(
        "wave40_neg_expect_zero_on_alloc",
        1_024,
        SAMPLES,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    if alloc_rep.assert_bytes(BytesExpectation::ExpectZero).is_ok() {
        return Err("neg_alloc failed: allocating closure passed ExpectZero".into());
    }

    let zero_rep = check_scaling(
        "wave40_neg_must_alloc_on_zero",
        2_048,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = 0_u64;
            for i in 0..n as u64 {
                s = s.wrapping_add(black_box(i));
            }
            black_box(s);
        },
    )?;
    if zero_rep
        .assert_bytes(BytesExpectation::MustAllocate)
        .is_ok()
    {
        return Err("neg_zero failed: zero-alloc closure passed MustAllocate".into());
    }

    let bad_unit = compile_source_with_mode(
        "wave40_neg_invalid.zed",
        "main() -> f64 = grad(undefined_wave40_fn, 1.0);",
        CompileConfig::at(MiddleEndLevel::Debug),
        SyntaxMode::DotAssign,
    )?;
    if !bad_unit.has_errors() {
        return Err("neg_invalid_zed failed: invalid Zed source compiled without errors".into());
    }
    Ok(())
}
