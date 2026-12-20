//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks (`ExpectZero`, `MustAllocate`, `O(1)`,
//! and Stage0 compile scaling) plus fail-closed negative controls proving every check can fail.

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, MiddleEndLevel, SyntaxMode, compile_source_with_mode};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

use super::harness::{TestRes, verify_program_5way};
use super::prng::FuzzProgram;
use super::stage1_runner::assert_stage1_rejects_invalid;

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const O1_CAP: f64 = 1.5;

const SRC_PMU_SCALAR_ZERO: &str = r#"
struct Step { acc: int, cur: int }
Step.advance(k: int) -> Step = Step(
  acc: (this.acc + this.cur * 3 + k) mod 1000003,
  cur: (this.cur + 7) mod 997,
);

bench_scalar_method_loop(n: int[0..=200000]) -> int = loop i {
  initial .st = Step(acc: 0, cur: 1);
  while i < n;
  st' = st.advance(i mod 13);
}.st.acc;

OPS = { #add <-> 11, #sub <-> 22, #mul <-> 33, #div <-> 44 };

bench_o1_bimap_lookup(k: int) -> int {
  a = OPS[#add];
  b = match OPS.inv[22] { #add -> 1, #sub -> 2, #mul -> 3, #div -> 4 };
  c = OPS.inv.inv[#div];
  a + b + c + (k mod 7)
}

main() -> int = bench_scalar_method_loop(32) + bench_o1_bimap_lookup(5);
"#;

const SRC_PMU_ALLOC: &str = r#"
bench_alloc_where_fold(n: int[0..=20000]) -> int {
  xs = for i in 0..<n { (i * 17 + 3) mod 101 };
  kept = xs.where((v: int) -> v > 20);
  tot = kept.foldl(0, (acc: int, v: int) -> (acc + v) mod 1000003);
  tot + kept.len
}

main() -> int = bench_alloc_where_fold(32);
"#;

const SRC_PMU_QUAD_NEG: &str = r#"
bench_quad_neg(n: int[0..=2000]) -> int = loop i {
  initial .acc = 0;
  while i < n;
  inner = loop j {
    initial .s = 0;
    while j < n;
    s' = (s + i + j) mod 1000003;
  }.s;
  acc' = (acc + inner) mod 1000003;
}.acc;

main() -> int = bench_quad_neg(8);
"#;

fn compile_jit(name: &str, src: &str) -> Result<(JitModule, zed_intern::Interner), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        name,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err(format!(
            "PMU compile errors in `{name}`:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        )
        .into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    Ok((jit, unit.interner))
}

fn lookup_fn(
    jit: &JitModule,
    interner: &zed_intern::Interner,
    name: &str,
) -> Result<FuncId, Box<dyn Error>> {
    let sym = interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    jit.func_by_name(sym)
        .ok_or_else(|| format!("missing compiled fn `{name}`").into())
}

fn call_int_arg(
    jit: &JitModule,
    fid: FuncId,
    rt: &mut RtContext,
    arg_val: i64,
    had_err: &mut bool,
) -> i64 {
    let arg = OwnedWord::int(arg_val);
    let Ok(out) = jit.call_func_owned(fid, rt, &[&arg]) else {
        *had_err = true;
        return 0;
    };
    let Some(v) = out.as_int() else {
        let _ = rt.heap.release(out);
        *had_err = true;
        return 0;
    };
    if rt.heap.release(out).is_err() {
        *had_err = true;
    }
    v
}

fn assert_linear_report(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    eprintln!(
        "[wave22-PMU 1x->8x] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    if rep.work_ratio > max_work {
        return Err(format!(
            "{}: work_ratio {:.2}x > {max_work:.2}x",
            rep.name, rep.work_ratio
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > max_bytes
    {
        return Err(format!("{}: bytes_ratio {:.2}x > {max_bytes:.2}x", rep.name, br).into());
    }
    Ok(())
}

fn generate_n_fn_module(n_fns: usize) -> String {
    let mut s = String::with_capacity(n_fns * 64 + 64);
    for i in 0..n_fns {
        s.push_str(&format!(
            "fn_{i}(x: int) -> int = (x + {}) * {} mod 997;\n",
            i + 1,
            (i % 7) + 2
        ));
    }
    s.push_str("main() -> int = fn_0(10);\n");
    s
}

/// Runs all Wave 22 Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    // 0. Verify native first-class BiMap (`{ k <-> v }`, `.inv`, `.inv.inv`) 4-way Stage0 parity
    //    and zero-leak poison heap on the PMU scalar workload.
    let mut bimap_prog = FuzzProgram::single(
        "pmu_bimap_4way",
        "w22_pmu_scalar_bimap".to_owned(),
        SRC_PMU_SCALAR_ZERO.to_owned(),
        0,
    );
    bimap_prog.stage1_parity = false;
    let _ = verify_program_5way(&bimap_prog)?;

    // 1. O(n) zero-alloc scalar method loop (BytesExpectation::ExpectZero).
    let (jit_zero, int_zero) = compile_jit("w22_pmu_zero.zed", SRC_PMU_SCALAR_ZERO)?;
    let fn_scalar = lookup_fn(&jit_zero, &int_zero, "bench_scalar_method_loop")?;
    let fn_o1 = lookup_fn(&jit_zero, &int_zero, "bench_o1_bimap_lookup")?;

    let mut rt_zero = RtContext::new(DEFAULT_STACK_LIMIT);
    rt_zero.heap.set_assert_unique_poison(true);
    let mut err_zero = false;
    let rep_zero = check_scaling(
        "w22_scalar_method_zero_alloc",
        4_000,
        3,
        |n| n,
        |&n| {
            black_box(call_int_arg(
                &jit_zero,
                fn_scalar,
                &mut rt_zero,
                n as i64,
                &mut err_zero,
            ))
        },
    )?;
    assert!(!err_zero, "scalar method jit call failed");
    assert_eq!(rt_zero.heap.live_objects(), 0);
    assert_eq!(rt_zero.heap.unique_poison_trips(), 0);
    assert_linear_report(
        &rep_zero,
        BytesExpectation::ExpectZero,
        LINEAR_CAP,
        LINEAR_CAP,
    )?;

    // 2. O(1) constant-time BiMap lookup (<= 1.5x, ExpectZero).
    let mut err_o1 = false;
    let rep_o1 = check_scaling(
        "w22_o1_bimap_lookup",
        1_000,
        3,
        |n| n,
        |&n| {
            let mut acc = 0i64;
            for i in 0..500 {
                let v = call_int_arg(&jit_zero, fn_o1, &mut rt_zero, (n + i) as i64, &mut err_o1);
                acc = acc.wrapping_add(v);
            }
            black_box(acc)
        },
    )?;
    assert!(!err_o1, "o1 bimap jit call failed");
    eprintln!(
        "[wave22-PMU O(1)] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?}",
        rep_o1.name,
        rep_o1.metric,
        rep_o1.work_ratio,
        rep_o1.work_small,
        rep_o1.work_large,
        rep_o1.bytes_ratio,
    );
    assert_eq!(rep_o1.metric, WorkMetric::RetiredInstructions);
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    if rep_o1.work_ratio > O1_CAP {
        return Err(format!(
            "O(1) bimap work_ratio {:.2}x > {O1_CAP:.2}x",
            rep_o1.work_ratio
        )
        .into());
    }

    // 3. O(n) allocating Array `.where` + `.foldl` pipeline (BytesExpectation::MustAllocate).
    let (jit_alloc, int_alloc) = compile_jit("w22_pmu_alloc.zed", SRC_PMU_ALLOC)?;
    let fn_alloc = lookup_fn(&jit_alloc, &int_alloc, "bench_alloc_where_fold")?;
    let mut rt_alloc = RtContext::new(DEFAULT_STACK_LIMIT);
    rt_alloc.heap.set_assert_unique_poison(true);
    let mut err_alloc = false;
    let rep_alloc = check_scaling_allocating(
        "w22_alloc_where_fold_linear",
        512,
        3,
        |n| n,
        |&n| {
            black_box(call_int_arg(
                &jit_alloc,
                fn_alloc,
                &mut rt_alloc,
                n as i64,
                &mut err_alloc,
            ))
        },
    )?;
    assert!(!err_alloc, "alloc jit call failed");
    assert_eq!(rt_alloc.heap.live_objects(), 0);
    assert_eq!(rt_alloc.heap.unique_poison_trips(), 0);
    assert_linear_report(
        &rep_alloc,
        BytesExpectation::MustAllocate,
        LINEAR_CAP,
        LINEAR_CAP,
    )?;

    // 4. O(n) Stage0 compile scaling across 1x -> 8x generated functions (MustAllocate).
    let mut err_compile = false;
    let rep_compile = check_scaling_allocating(
        "w22_stage0_compile_linear",
        8,
        3,
        generate_n_fn_module,
        |src| {
            let ok = match compile_source_with_mode(
                "w22_scale_mod.zed",
                src,
                CompileConfig::at(MiddleEndLevel::Release),
                SyntaxMode::DotAssign,
            ) {
                Ok(unit) if !unit.has_errors() => true,
                _ => {
                    err_compile = true;
                    false
                }
            };
            black_box(ok)
        },
    )?;
    assert!(!err_compile, "compile linear module failed");
    assert_linear_report(
        &rep_compile,
        BytesExpectation::MustAllocate,
        LINEAR_CAP,
        LINEAR_CAP,
    )?;

    // 5. Fail-closed negative controls proving every check can fail.
    run_negative_controls(&rep_zero, &rep_alloc)?;
    Ok(())
}

fn run_negative_controls(rep_zero: &ScalingReport, rep_alloc: &ScalingReport) -> TestRes {
    // 5a. BytesExpectation::ExpectZero MUST reject an allocating report.
    assert!(
        rep_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "negative control failed: ExpectZero accepted allocating report"
    );

    // 5b. BytesExpectation::MustAllocate MUST reject a zero-alloc report.
    assert!(
        rep_zero
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err(),
        "negative control failed: MustAllocate accepted zero-alloc report"
    );

    // 5c. Intentional O(n^2) workload MUST fail scaling hard cap (`Err(BenchError::WorkLimitExceeded)`
    //     or ratio > HARD_LIMIT_RATIO).
    let (jit_quad, int_quad) = compile_jit("w22_pmu_quad_neg.zed", SRC_PMU_QUAD_NEG)?;
    let fn_quad = lookup_fn(&jit_quad, &int_quad, "bench_quad_neg")?;
    let mut rt_quad = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut err_quad = false;
    let quad_res = check_scaling(
        "w22_neg_quadratic_must_fail",
        40,
        2,
        |n| n,
        |&n| {
            black_box(call_int_arg(
                &jit_quad,
                fn_quad,
                &mut rt_quad,
                n as i64,
                &mut err_quad,
            ))
        },
    );
    assert!(!err_quad, "quad jit call failed");
    match quad_res {
        Err(BenchError::WorkLimitExceeded { .. }) => {}
        Ok(rep) if rep.work_ratio > HARD_LIMIT_RATIO => {}
        other => {
            return Err(format!(
                "negative control failed: quadratic loop did not exceed hard cap: {other:?}"
            )
            .into());
        }
    }

    // 5d. Stage1 compiler MUST fail closed on invalid programs (non-zero exit, no .o written).
    assert_stage1_rejects_invalid(
        "neg_type_mismatch",
        "main() -> int = false;\n",
        "type mismatch",
    )?;
    assert_stage1_rejects_invalid(
        "neg_non_exhaustive",
        "type Opt = #some(int) | #none;\nf(o: Opt) -> int = match o { #some(v) -> v };\nmain() -> int = f(#none);\n",
        "non-exhaustive",
    )?;
    assert_stage1_rejects_invalid(
        "neg_div_zero_const",
        "main() -> int = 10 div 0;\n",
        "division by zero",
    )?;

    eprintln!("[wave22-PMU] all 5 fail-closed negative controls verified PASS");
    Ok(())
}
