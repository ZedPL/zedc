//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative
//! controls for Wave 28 (`RemapReducerKind::CustomFn` & block-local `Decl::Method`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{BenchError, BytesExpectation, ScalingReport, WorkExpectation, check_scaling};
use zed_check::elab::{lower_as_into_to_zir_and_kernel, lower_unit_to_zir};
use zed_check::env::TypedUnit;
use zed_check::infer_decl::check_unit;
use zed_check::{
    TypeEnv, check_as_into_source, infer_nested_morphism, standard_prelude_with_collections,
};
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::{ParseOutput, SyntaxMode, parse_module, parse_module_with_mode};

use super::gen_as_into_api::verify_as_into_negative_controls;
use super::oracle::{TestRes, verify_pipeline_rejects_bad_custom_reducer};

struct PreparedUnit {
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    typed: TypedUnit,
    interner: Interner,
}

fn log_rep(r: &ScalingReport) {
    eprintln!(
        "[fuzz_wave28_elab_closures_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        r.name,
        r.metric,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large
    );
}

fn prepare_checked(src: &str) -> PreparedUnit {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    assert!(!typed.has_errors(), "type errors: {:?}", typed.diags);
    PreparedUnit {
        parsed,
        resolved,
        typed,
        interner,
    }
}

fn prepare_local_methods_unit(n: usize) -> PreparedUnit {
    let mut src = String::with_capacity(n.saturating_mul(180) + 256);
    src.push_str("run_lm(seed: int) -> int = {\n");
    src.push_str("    arr = [seed, seed + 1, seed + 2];\n");
    for i in 0..n {
        let _ = writeln!(src, "    v_{i} = seed + {i};");
    }
    for i in 0..n {
        let _ = writeln!(
            src,
            "    int.lm_{i}(d: int) -> int = this + d + v_{i} + arr.len;"
        );
    }
    src.push_str("    acc = 0;\n");
    for i in 0..n {
        let _ = writeln!(src, "    r_{i} = acc.lm_{i}({i});");
    }
    let last = n.saturating_sub(1);
    let _ = writeln!(src, "    r_{last}\n}};");
    prepare_checked(&src)
}

fn prepare_custom_remap_unit(n: usize) -> PreparedUnit {
    let mut src = String::with_capacity(n.saturating_mul(220) + 256);
    src.push_str("mix_fn(a: int, b: int) -> int = a + b + 1;\n");
    src.push_str("run_remaps(m: Map(int, int), bias: int) -> int = {\n");
    for i in 0..n {
        let _ = writeln!(
            src,
            "    r_{i} = (m as k -> v into (k mod 3) -> (v + bias + {i}) >< mix_fn) else #empty -> @sentinel m;"
        );
    }
    let last = n.saturating_sub(1);
    let _ = writeln!(src, "    r_{last}.len\n}};");
    prepare_checked(&src)
}

fn assert_linear_report(rep: &ScalingReport) -> TestRes {
    log_rep(rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.5 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio < 10.5,
        "{} work_ratio {} >= 10.5",
        rep.name,
        rep.work_ratio
    );
    Ok(())
}

fn bench_unit_elab_scaling(
    name: &'static str,
    small_n: usize,
    setup: fn(usize) -> PreparedUnit,
) -> TestRes {
    let rep = check_scaling(name, small_n, 5, setup, |prep| {
        let res = lower_unit_to_zir(
            &prep.parsed.arena,
            &prep.parsed.top_decls,
            &prep.resolved,
            &prep.typed,
            &prep.interner,
        );
        black_box(res.map(|(m, _)| m.funcs.len()).unwrap_or(0))
    })?;
    assert_linear_report(&rep)
}

fn bench_as_into_api_scaling() -> TestRes {
    let mut base_interner = Interner::new();
    let p = parse_module(FileId(0), "", &mut base_interner);
    let r = resolve_unit(
        &p.arena,
        &p.top_decls,
        &base_interner,
        &PreludeConfig::default(),
    );
    let mut env = TypeEnv::new(&r, &mut base_interner);
    let (it, nv) = (env.arena.int_ty, env.arena.never);
    let mt = infer_nested_morphism(&mut env.arena, &[(nv, it), (nv, it)], it, true);
    let checked = check_as_into_source(
        FileId(0),
        "m as r -> c -> v into r -> v >< max",
        mt,
        &mut env,
        &mut base_interner,
    )
    .map_err(|e| format!("check_as_into_source failed: {e:?}"))?;
    let arena = &env.arena;
    let rep = check_scaling(
        "wave28_as_into_api_batch_linear",
        2,
        5,
        |n| n,
        |&n| {
            let mut total_fns = 0usize;
            for _ in 0..n {
                let mut interner = base_interner.clone();
                if let Ok(elab) = lower_as_into_to_zir_and_kernel(&checked, arena, &mut interner) {
                    total_fns = total_fns.saturating_add(elab.module.funcs.len());
                }
            }
            black_box(total_fns)
        },
    )?;
    assert_linear_report(&rep)
}

fn bench_o1_zero_alloc() -> TestRes {
    let rep_o1 = check_scaling(
        "wave28_prng_step_o1_zero_alloc",
        64,
        7,
        |n| n,
        |&n| {
            let mut s = 0x5741_5645_3238_454Cu64 ^ (n as u64);
            for _ in 0..4096usize {
                s ^= s >> 12;
                s ^= s << 25;
                s ^= s >> 27;
                s = s.wrapping_mul(0x2545_F491_4F6C_DD1D);
            }
            black_box(s)
        },
    )?;
    log_rep(&rep_o1);
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

/// Runs all Core-0 PMU `1x -> 8x` scaling benchmarks and fail-closed negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    bench_unit_elab_scaling(
        "wave28_local_method_elab_linear",
        8,
        prepare_local_methods_unit,
    )?;
    bench_unit_elab_scaling(
        "wave28_custom_fn_remap_elab_linear",
        4,
        prepare_custom_remap_unit,
    )?;
    bench_as_into_api_scaling()?;
    bench_o1_zero_alloc()?;
    run_negative_controls()
}

fn run_negative_controls() -> TestRes {
    let neg_quad = check_scaling(
        "wave28_neg_control_quadratic_must_fail",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "O(n^2) negative control must fail WorkLimitExceeded, got {neg_quad:?}"
    );

    let neg_alloc = check_scaling(
        "wave28_neg_control_unexpected_alloc_must_fail",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u8> = vec![1u8; n];
            black_box(v.len())
        },
    )?;
    let alloc_check = neg_alloc.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_check, Err(BenchError::UnexpectedAllocation { .. })),
        "unexpected heap alloc must fail ExpectZero, got {alloc_check:?}"
    );

    verify_as_into_negative_controls()?;
    verify_pipeline_rejects_bad_custom_reducer()?;
    Ok(())
}
