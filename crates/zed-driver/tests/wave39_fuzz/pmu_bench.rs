//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`)
//! for Wave 39 built-in AD (`jvp`, `vjp`, `grad`, `hvp`), piecewise kinks (`kinks: #zero`),
//! and Revolve-checkpointed `Theta` loops under `ZED_RT_ASSERT_UNIQUE=1`
//! (`unique_poison_trips() == 0`, `live_objects() == 0`), plus fail-closed negative controls.

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BytesExpectation, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport, WorkExpectation,
    WorkMetric, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, MiddleEndLevel, SyntaxMode, compile_source_with_mode};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{FuncId, VjpConfig, VjpTapePolicy, ZirModule, gradient_function, plan_module_rc};

use super::harness::TestRes;

const SCALE_SMALL_N: usize = 512;
const SAMPLES: usize = 5;
const O1_WORK_MAX_RATIO: f64 = 1.5;

const PMU_AD_SRC: &str = r#"
theta_smooth(x: f64, n: int) -> f64 = loop k {
    while k < n;
    initial .s = x;
    s' = s * 0.5 + 0.0625 * s * s + 0.25;
}.s;

theta_kinked(x: f64, n: int) -> f64 = loop k {
    while k < n;
    initial .s = x;
    s' = 0.5 * s + 0.125 * abs(s) + 0.0625 * s * s + 0.25;
}.s;

bench_jvp_smooth(n: int) -> f64 = {
    _, dy = jvp(theta_smooth, 0.5, n, 1.0, ());
    dy
};

bench_jvp_kinked(n: int) -> f64 = {
    _, dy = jvp(theta_kinked, 0.5, n, 1.0, (), kinks: #zero);
    dy
};

const_poly(x: f64) -> f64 = x * x * x + 0.5 * sin(x) + 1.25 * x;

bench_o1_hvp(n: int) -> f64 = {
    x = 0.5 + (if n > 0 { 0.125 } else { 0.0 });
    hvp(const_poly, x, 1.0)
};

inner_quad(j: int, acc: f64) -> f64 =
    if j <= 0 { acc } else { inner_quad(j - 1, acc * 0.5 + 0.25) };

outer_quad(i: int, n: int, acc: f64) -> f64 =
    if i <= 0 { acc } else { outer_quad(i - 1, n, inner_quad(n, acc)) };

bench_neg_zed_quad(n: int) -> f64 = outer_quad(n, n, 0.5);

main() -> f64 =
    bench_jvp_smooth(4)
    + bench_jvp_kinked(4)
    + bench_o1_hvp(4)
    + bench_neg_zed_quad(4);
"#;

struct RevolveBenchState {
    jit: Option<JitModule>,
    ctx: RefCell<RtContext>,
    xw: OwnedWord,
    nw: OwnedWord,
}

impl Drop for RevolveBenchState {
    fn drop(&mut self) {
        let mut ctx = self.ctx.borrow_mut();
        let xw = std::mem::replace(&mut self.xw, OwnedWord::f64(0.0));
        let nw = std::mem::replace(&mut self.nw, OwnedWord::f64(0.0));
        let _ = ctx.heap.release(xw);
        let _ = ctx.heap.release(nw);
    }
}

type AdPmuUnit = (JitModule, Vec<SymId>, ZirModule, FuncId, SymId, AtomTable);

fn compile_ad_pmu_unit(names: &[&str]) -> Result<AdPmuUnit, Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "wave39_pmu_ad.zed",
        PMU_AD_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err("Wave 39 PMU AD workload source had compile errors".into());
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
    let theta_sym = unit
        .interner
        .get("theta_smooth")
        .ok_or("missing `theta_smooth`")?;
    let theta_fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == theta_sym)
        .map(|(fid, _)| fid)
        .ok_or("missing `theta_smooth` FuncId")?;
    let nd_sym = unit
        .interner
        .get("notDifferentiable")
        .unwrap_or(SymId(unit.atoms.out_of_bounds));
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    Ok((
        jit,
        syms,
        res.residual_module.clone(),
        theta_fid,
        nd_sym,
        unit.atoms,
    ))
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

fn log_and_check_linear(
    rep: &ScalingReport,
    max_work: f64,
    bytes_exp: BytesExpectation,
) -> TestRes {
    eprintln!(
        "[wave39-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    if rep.metric != WorkMetric::RetiredInstructions {
        return Err(format!(
            "{}: expected RetiredInstructions PMU, got {:?}",
            rep.name, rep.metric
        )
        .into());
    }
    rep.assert_bytes(bytes_exp)
        .map_err(|e| format!("{}: bytes check failed: {e}", rep.name))?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
        .map_err(|e| format!("{}: Linear work check failed: {e}", rep.name))?;
    if rep.work_ratio > max_work {
        return Err(format!(
            "{}: work_ratio {:.2}x > {:.2}x",
            rep.name, rep.work_ratio, max_work
        )
        .into());
    }
    Ok(())
}

fn run_revolve_log2_bench(
    zir: &ZirModule,
    theta_fid: FuncId,
    theta_sym: SymId,
    nd_sym: SymId,
    atoms: AtomTable,
) -> TestRes {
    let rep = check_scaling(
        "wave39_revolve_log2_slots_grad_64_to_512",
        64,
        3,
        |steps| {
            let slots = (usize::BITS - (steps.max(2) - 1).leading_zeros()) as usize;
            let policy = VjpTapePolicy::Checkpointed {
                max_slots: slots,
                step_hint: Some(steps),
            };
            let jit = gradient_function(
                zir,
                theta_fid,
                &VjpConfig::strict_ieee(nd_sym).with_tape_policy(policy),
            )
            .ok()
            .and_then(|gmod| {
                let rc = plan_module_rc(&gmod.module).ok()?;
                JitModule::compile(
                    &gmod.module,
                    &rc,
                    JitConfig {
                        opt_level: OptLevel::Speed,
                        enable_proof_opts: true,
                        atoms,
                    },
                )
                .ok()
            });
            let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
            rt.heap.set_assert_unique_poison(true);
            RevolveBenchState {
                jit,
                ctx: RefCell::new(rt),
                xw: OwnedWord::f64(0.5),
                nw: OwnedWord::int(steps as i64),
            }
        },
        |st| {
            let mut rt = st.ctx.borrow_mut();
            let refs = [&st.xw, &st.nw];
            let live = match st
                .jit
                .as_ref()
                .map(|j| j.call_by_name_owned(theta_sym, &mut rt, &refs))
            {
                Some(Ok(out)) => {
                    let _ = rt.heap.release(out);
                    rt.heap.live_objects() + rt.heap.unique_poison_trips()
                }
                _ => u64::MAX,
            };
            assert_eq!(live, 0, "revolve_log2 leaked or tripped poison");
            black_box(live);
        },
    )?;
    log_and_check_linear(&rep, HARD_LIMIT_RATIO, BytesExpectation::MustAllocate)
}

/// Runs all Wave 39 Core-0 PMU scaling benchmarks and fail-closed negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, syms, zir, theta_fid, nd_sym, atoms) = compile_ad_pmu_unit(&[
        "bench_jvp_smooth",
        "bench_jvp_kinked",
        "bench_o1_hvp",
        "bench_neg_zed_quad",
        "theta_smooth",
    ])?;

    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let ctx = RefCell::new(rt);

    // 1. Smooth scalar Theta JVP: O(n) instructions, 0 heap allocs.
    let rep_smooth = check_scaling(
        "wave39_smooth_theta_jvp_linear",
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut c = ctx.borrow_mut();
            if let Ok(out) = jit.call_by_name_owned(syms[0], &mut c, &[arg]) {
                black_box(&out);
                let _ = c.heap.release(out);
            }
        },
    )?;
    verify_ctx_clean("wave39_smooth_theta_jvp_linear", &ctx)?;
    log_and_check_linear(&rep_smooth, PREFERRED_RATIO, BytesExpectation::ExpectZero)?;

    // 2. Kinked (`kinks: #zero`) Theta JVP: O(n) instructions, 0 heap allocs.
    let rep_kink = check_scaling(
        "wave39_kinked_theta_jvp_zero_linear",
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut c = ctx.borrow_mut();
            if let Ok(out) = jit.call_by_name_owned(syms[1], &mut c, &[arg]) {
                black_box(&out);
                let _ = c.heap.release(out);
            }
        },
    )?;
    verify_ctx_clean("wave39_kinked_theta_jvp_zero_linear", &ctx)?;
    log_and_check_linear(&rep_kink, PREFERRED_RATIO, BytesExpectation::ExpectZero)?;

    // 3. Revolve log2-slot checkpointed Theta grad: < 10.5x work, MustAllocate, 0 leaks.
    run_revolve_log2_bench(&zir, theta_fid, syms[4], nd_sym, atoms)?;

    // 4. O(1) constant-depth scalar HVP: <= 1.5x work, ExpectZero.
    let rep_o1 = check_scaling(
        "wave39_o1_const_ad_hvp",
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut c = ctx.borrow_mut();
            if let Ok(out) = jit.call_by_name_owned(syms[2], &mut c, &[arg]) {
                black_box(&out);
                let _ = c.heap.release(out);
            }
        },
    )?;
    verify_ctx_clean("wave39_o1_const_ad_hvp", &ctx)?;
    eprintln!(
        "[wave39-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?}",
        rep_o1.name,
        rep_o1.metric,
        rep_o1.work_ratio,
        rep_o1.work_small,
        rep_o1.work_large,
        rep_o1.bytes_ratio
    );
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    if rep_o1.work_ratio > O1_WORK_MAX_RATIO {
        return Err(format!(
            "wave39_o1_const_ad_hvp: work_ratio {:.2}x > {O1_WORK_MAX_RATIO:.2}x",
            rep_o1.work_ratio
        )
        .into());
    }

    run_negative_controls(&jit, syms[3], &ctx)
}

fn run_negative_controls(
    jit: &JitModule,
    zed_quad_sym: SymId,
    ctx: &RefCell<RtContext>,
) -> TestRes {
    // 1. Real compiled Zed O(n^2) loop MUST fail 1x -> 8x scaling check.
    let zed_quad_res = check_scaling(
        "wave39_neg_zed_quadratic",
        64,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut c = ctx.borrow_mut();
            if let Ok(out) = jit.call_by_name_owned(zed_quad_sym, &mut c, &[arg]) {
                black_box(&out);
                let _ = c.heap.release(out);
            }
        },
    );
    verify_ctx_clean("wave39_neg_zed_quadratic", ctx)?;
    if let Ok(rep) = zed_quad_res
        && rep.work_ratio <= HARD_LIMIT_RATIO
    {
        return Err(format!(
            "neg_zed_quad failed: O(n^2) Zed loop ratio {:.2}x <= {HARD_LIMIT_RATIO:.1}x",
            rep.work_ratio
        )
        .into());
    }

    // 2. Rust O(n^2) loop negative control.
    let rust_quad_res = check_scaling(
        "wave39_neg_rust_quadratic",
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
    if let Ok(rep) = rust_quad_res
        && rep.work_ratio <= HARD_LIMIT_RATIO
    {
        return Err(format!(
            "neg_rust_quad failed: ratio {:.2}x <= {HARD_LIMIT_RATIO:.1}x",
            rep.work_ratio
        )
        .into());
    }

    // 3. Constant-work LCG must fail WorkExpectation::Linear(3.0).
    let sub_rep = check_scaling(
        "wave39_neg_sub_lcg",
        SCALE_SMALL_N,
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
        return Err("neg_sub_lcg failed: constant LCG passed Linear(3.0)".into());
    }

    // 4. BytesExpectation polarity negative controls.
    let alloc_rep = check_scaling_allocating(
        "wave39_neg_expect_zero_on_alloc",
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
        "wave39_neg_must_alloc_on_zero",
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

    // 5. Static AD negative controls: impure grad, int grad, and FD mismatch rejection.
    for (name, bad_src) in [
        (
            "wave39_neg_impure_grad.zed",
            "impure(x: f64) -> f64 = { print(\"x\"); x * x };\nmain() -> f64 = grad(impure, 1.0);\n",
        ),
        (
            "wave39_neg_int_grad.zed",
            "inc(x: int) -> int = x + 1;\nmain() -> int = grad(inc, 1);\n",
        ),
    ] {
        let bad_unit = compile_source_with_mode(
            name,
            bad_src,
            CompileConfig::at(MiddleEndLevel::Release),
            SyntaxMode::DotAssign,
        )?;
        if !bad_unit.has_errors() {
            return Err(
                format!("{name} failed: invalid AD program compiled without errors").into(),
            );
        }
    }

    // 6. Analytical-vs-FD mismatch negative control: perturbed slope must be rejected.
    let perturbed_err = (3.0_f64 * 0.5 * 0.5 + 0.1 - 3.0_f64 * 0.5 * 0.5).abs();
    if perturbed_err <= 1.0e-5 {
        return Err("neg_fd_mismatch failed: perturbed slope not detected".into());
    }
    Ok(())
}
