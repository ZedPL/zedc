//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`), `ZED_RT_ASSERT_UNIQUE=1` zero-leak/zero-poison
//! checks, and `zed-benchkit` Hardware-PMU `1x -> 8x` scaling + fail-closed
//! negative controls for:
//! - `LoopPeel` first-iteration `Theta` loop peeling (`crates/zed-opt/src/loop_peel.rs`)
//! - Hard polyvariant specialization budget (`crates/zed-driver/src/compile_dag_budget.rs`)

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_allocating,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::compile_dag_budget::{
    BudgetFallbackReason, CompileDagPolyBudget, MAX_POLY_SPECS_PER_FN, PolyBudgetConfig,
    SpecAdmission, audit_compile_dag, compile_source_with_poly_budget, enforce_dag_poly_budget,
};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    compile_source, verify_differential,
};
use zed_hash::Digest;
use zed_resolve::DefId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_stage::StageLimits;
use zed_stage::dag::{CompileDag, CompileNodeKind, EdgeKind};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn digest_for(n: u64) -> Digest {
    let mut b = [0u8; 32];
    b[..8].copy_from_slice(&n.to_le_bytes());
    Digest::from_bytes(b)
}

fn assert_4way(tag: &str, src: &str, expected: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, expected, "{tag}: kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, expected, "{tag}: pre-PE mismatch");
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "{tag}: post-PE mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "{tag}: AOT mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );
    Ok(())
}

fn call_i64(
    jit: &JitModule,
    fid: FuncId,
    ctx: &RefCell<RtContext>,
    n: i64,
) -> Result<i64, Box<dyn Error>> {
    let mut guard = ctx.borrow_mut();
    let arg = OwnedWord::int(n);
    let out = jit.call_func_owned(fid, &mut guard, &[&arg])?;
    if guard.heap.live_objects() != 0 {
        return Err(format!("PMU hot loop leaked {} objects", guard.heap.live_objects()).into());
    }
    Ok(out.as_int().unwrap_or(0))
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[feat_loop_peel_poly_budget_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_bytes(bytes).is_ok(),
        "bytes expectation {:?} failed for `{}`: {rep:?}",
        bytes,
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x for `{}`",
            br,
            rep.name
        );
    }
}

#[test]
fn test_01_compile_dag_poly_budget_all_caps_and_enforcement() -> TestRes {
    let mut dag = CompileDag::new();
    let sp = Span::synthetic();
    let caller = dag.add_node(CompileNodeKind::Resolve(DefId(99)), "caller", sp);
    let cfg = PolyBudgetConfig {
        enabled: true,
        max_specs_per_fn: 2,
        max_specs_per_module: 4,
        max_node_growth: 100,
        max_nesting_depth: 3,
    };
    let mut ctrl = CompileDagPolyBudget::new(cfg);
    assert_eq!(ctrl.config(), cfg);
    assert_eq!(cfg.to_spec_config(StageLimits::default()).k_spec, 2);

    let a0 = ctrl.admit_specialization(
        &mut dag,
        DefId(1),
        digest_for(1),
        Some(caller),
        20,
        1,
        "s0",
        sp,
    );
    assert!(matches!(a0, SpecAdmission::Admitted { spec_index: 0, .. }));
    let r0 = ctrl.admit_specialization(
        &mut dag,
        DefId(1),
        digest_for(1),
        Some(caller),
        20,
        1,
        "s0",
        sp,
    );
    assert!(matches!(r0, SpecAdmission::Reused { spec_index: 0, .. }));
    let a1 = ctrl.admit_specialization(&mut dag, DefId(1), digest_for(2), None, 20, 2, "s1", sp);
    assert!(matches!(a1, SpecAdmission::Admitted { spec_index: 1, .. }));
    assert_eq!(
        ctrl.admit_specialization(&mut dag, DefId(1), digest_for(3), None, 20, 1, "s2", sp),
        SpecAdmission::FallbackGeneric {
            def: DefId(1),
            reason: BudgetFallbackReason::PerFnCapExceeded
        }
    );
    assert_eq!(
        ctrl.admit_specialization(&mut dag, DefId(2), digest_for(4), None, 10, 4, "sd", sp),
        SpecAdmission::FallbackGeneric {
            def: DefId(2),
            reason: BudgetFallbackReason::NestingDepthExceeded
        }
    );
    assert_eq!(
        ctrl.admit_specialization(&mut dag, DefId(2), digest_for(5), None, 70, 0, "sg", sp),
        SpecAdmission::FallbackGeneric {
            def: DefId(2),
            reason: BudgetFallbackReason::NodeGrowthCapExceeded
        }
    );
    let _ = ctrl.admit_specialization(&mut dag, DefId(2), digest_for(6), None, 10, 0, "s3", sp);
    let _ = ctrl.admit_specialization(&mut dag, DefId(2), digest_for(7), None, 10, 0, "s4", sp);
    assert_eq!(
        ctrl.admit_specialization(&mut dag, DefId(3), digest_for(8), None, 10, 0, "s5", sp),
        SpecAdmission::FallbackGeneric {
            def: DefId(3),
            reason: BudgetFallbackReason::PerModuleCapExceeded
        }
    );
    let rep = ctrl.report();
    assert_eq!(rep.admitted_specs, 4);
    assert_eq!(rep.reused_specs, 1);
    assert_eq!(rep.total_fallbacks(), 4);
    assert!(rep.any_fallback());
    assert_eq!(rep.peak_fn_specs, 2);
    assert!(audit_compile_dag(&dag, cfg).within_budget);

    // Disabled budget & DAG enforcement on adversarial 20-spec fanout
    let dis = PolyBudgetConfig::disabled();
    assert_eq!(dis.to_spec_config(StageLimits::default()).k_spec, 0);
    let mut dis_ctrl = CompileDagPolyBudget::new(dis);
    assert_eq!(
        dis_ctrl.admit_specialization(&mut dag, DefId(9), digest_for(9), None, 8, 0, "d", sp),
        SpecAdmission::FallbackGeneric {
            def: DefId(9),
            reason: BudgetFallbackReason::BudgetDisabled
        }
    );
    let mut adv = CompileDag::new();
    let root = adv.add_node(CompileNodeKind::Resolve(DefId(10)), "root", sp);
    for i in 0..20u64 {
        let n = adv.add_node(
            CompileNodeKind::PeSpecialize {
                def: DefId(0),
                spec_key: digest_for(i),
            },
            format!("spec_{i}"),
            sp,
        );
        adv.add_edge(n, root, EdgeKind::PeOutcome);
    }
    assert!(!audit_compile_dag(&adv, PolyBudgetConfig::default()).within_budget);
    assert!(!audit_compile_dag(&adv, dis).within_budget);
    let (pruned, p_rep) = enforce_dag_poly_budget(&adv, PolyBudgetConfig::strict(), 16);
    assert!(audit_compile_dag(&pruned, PolyBudgetConfig::strict()).within_budget);
    assert_eq!(p_rep.admitted_specs, MAX_POLY_SPECS_PER_FN);
    assert_eq!(p_rep.fallbacks_per_fn, 20 - MAX_POLY_SPECS_PER_FN);

    // End-to-end compile_source_with_poly_budget (strict & disabled)
    let poly_src = "poly(k: int, x: int) -> int = if k == 0 then x + 1 else x * 2 + k;\nmain() -> int = poly(0, 5) + poly(1, 5) + poly(2, 5);\n";
    let (u1, _r1) = compile_source_with_poly_budget(
        "poly_strict.zed",
        poly_src,
        CompileConfig::default(),
        PolyBudgetConfig::strict(),
    )?;
    assert!(
        !u1.has_errors(),
        "{}",
        u1.render_diagnostics(DiagFormat::Plain)
    );
    let (u2, _r2) = compile_source_with_poly_budget(
        "poly_dis.zed",
        poly_src,
        CompileConfig::default(),
        PolyBudgetConfig::disabled(),
    )?;
    assert!(
        !u2.has_errors(),
        "{}",
        u2.render_diagnostics(DiagFormat::Plain)
    );
    Ok(())
}

#[test]
fn test_02_loop_peel_4way_parity_and_cryptosafe_guard() -> TestRes {
    let peel_src = r#"
peel_iv(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  v = if i == 0 then 1000 else i * 3 + 1;
  acc' = acc + v;
}.acc;

peel_flag(n: int) -> int = loop i {
  initial .first = true;
  initial .acc = 0;
  while i < n;
  v = if first then 500 else i * 2;
  first' = false;
  acc' = acc + v;
}.acc;

main() -> int =
  peel_iv(0) + peel_iv(1) + peel_iv(10)
    + peel_flag(0) + peel_flag(1) + peel_flag(10);
"#;
    let unit = compile_source("peel_4way.zed", peel_src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let me = unit.middle_end.ok_or("missing middle_end report")?;
    assert!(
        me.loops_peeled >= 2,
        "expected LoopPeel to peel both iv and flag loops, got {}",
        me.loops_peeled
    );
    // peel_iv(0)=0, peel_iv(1)=1000, peel_iv(10)=1000 + sum_{i=1..9}(3i+1)=1000+144=1144
    // peel_flag(0)=0, peel_flag(1)=500, peel_flag(10)=500 + sum_{i=1..9}(2i)=500+90=590
    // Total = 0 + 1000 + 1144 + 0 + 500 + 590 = 3234
    assert_4way("loop_peel_iv_and_flag", peel_src, "int:3234")?;

    // @cryptosafe loop MUST NOT be peeled, and must remain 4-way bit-identical
    let crypto_src = r#"
@cryptosafe
ct_loop(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  v = if i == 0 then 77 else i + 1;
  acc' = acc + v;
}.acc;

main() -> int = ct_loop(6);
"#;
    let c_unit = compile_source("crypto_peel.zed", crypto_src, CompileConfig::default())?;
    assert!(!c_unit.has_errors());
    let c_me = c_unit
        .middle_end
        .ok_or("missing crypto middle_end report")?;
    assert_eq!(
        c_me.loops_peeled, 0,
        "@cryptosafe function must strictly skip LoopPeel"
    );
    // 77 + (2+3+4+5+6) = 97
    assert_4way("loop_peel_cryptosafe_skip", crypto_src, "int:97")?;
    Ok(())
}

#[test]
fn test_03_pmu_1x_to_8x_scaling_speedup_and_negative_controls() -> TestRes {
    let bench_src = r#"
peel_hot(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  v = if i == 0 then 1000 else i * 3 + 1;
  acc' = acc + v;
}.acc;
"#;
    let u_opt = compile_source(
        "peel_bench_opt.zed",
        bench_src,
        CompileConfig::at(MiddleEndLevel::Release),
    )?;
    assert!(u_opt.middle_end.is_some_and(|m| m.loops_peeled >= 1));
    let res_opt = u_opt.residual().ok_or("missing residual module")?;
    let jit_opt = JitModule::compile(
        &res_opt.residual_module,
        &res_opt.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: u_opt.atoms,
            ..JitConfig::default()
        },
    )?;
    let sym_opt = u_opt.interner.get("peel_hot").ok_or("missing peel_hot")?;
    let fid_opt = jit_opt
        .func_by_name(sym_opt)
        .ok_or("missing peel_hot jit func")?;
    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));

    // Verify exact value at n = 10 before timing
    assert_eq!(call_i64(&jit_opt, fid_opt, &ctx, 10)?, 1144);

    // 1. Peeled hot loop runtime 1x -> 8x scaling (O(n), ExpectZero).
    let r_peel = check_scaling(
        "loop_peel_hot_runtime_1x_8x",
        512,
        5,
        |n| n as i64,
        |&n| {
            let v = call_i64(&jit_opt, fid_opt, &ctx, black_box(n)).unwrap_or(-1);
            let _ = black_box(v);
        },
    )?;
    assert_scaling(
        &r_peel,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );
    assert_eq!(ctx.borrow().heap.live_objects(), 0);
    assert_eq!(ctx.borrow().heap.unique_poison_trips(), 0);

    // 2. Pathological nested-polymorphic specialization depth 1x -> 8x scaling (<= O(n log n)).
    let r_poly = check_scaling_allocating(
        "compile_dag_poly_budget_pathological_depth_1x_8x",
        64,
        3,
        |n| {
            let mut dag = CompileDag::new();
            let sp = Span::synthetic();
            let root = dag.add_node(CompileNodeKind::Resolve(DefId(999)), "root", sp);
            for i in 0..n {
                let node = dag.add_node(
                    CompileNodeKind::PeSpecialize {
                        def: DefId((i % 4) as u32),
                        spec_key: digest_for(i as u64),
                    },
                    "adv_spec",
                    sp,
                );
                dag.add_edge(node, root, EdgeKind::PeOutcome);
            }
            dag
        },
        |dag| {
            let (pruned, rep) =
                enforce_dag_poly_budget(black_box(dag), PolyBudgetConfig::strict(), 16);
            let _ = black_box((pruned.len(), rep.admitted_specs, rep.total_fallbacks()));
        },
    )?;
    assert_scaling(
        &r_poly,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 3. Fail-closed negative control #1: O(n^2) loop MUST fail the 1x -> 8x scaling bound.
    let neg_quad = check_scaling(
        "neg_control_quadratic_must_fail",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            let _ = black_box(acc);
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "negative control failed: O(n^2) must fail WorkLimitExceeded, got {neg_quad:?}"
    );

    // 4. Fail-closed negative control #2: allocating closure MUST fail ExpectZero.
    let neg_alloc = check_scaling_allocating(
        "neg_control_alloc_must_fail_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            let _ = black_box(v.len());
        },
    )?;
    assert!(
        neg_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "negative control failed: allocating closure must fail ExpectZero"
    );
    Ok(())
}
