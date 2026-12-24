//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`)
//! for PLDI 2025 `LabeledUf` (`O(n alpha(n))` zero-alloc offset chains & BCE,
//! `O(1)` post-compression queries, `O(n alpha(n))` allocating `join`/`meet`,
//! and Post-PE JIT offset-chain BCE loop) + fail-closed negative controls.

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
    check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_domains::{LabeledUf, VarId};
use zed_driver::{CompileConfig, MiddleEndLevel, SyntaxMode, compile_source_with_mode};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

use super::harness::TestRes;

const SAMPLES: usize = 5;
const O1_MAX_RATIO: f64 = 1.5;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const PMU_BCE_ZED_SRC: &str = r#"
bench_offset_chain_bce(n: int) -> int {
  xs = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59];
  m = xs.len;
  loop i {
    initial .acc = 0;
    while i < n;
    base = i mod (m - 3);
    j = base + 1;
    k = j + 1;
    p = k + 1;
    a = xs[base] else #outOfBounds -> 0;
    b = xs[j] else #outOfBounds -> 0;
    c = xs[k] else #outOfBounds -> 0;
    d = xs[p] else #outOfBounds -> 0;
    acc' = acc + a + b + c + d;
  }.acc
}

main() -> int = bench_offset_chain_bce(16);
"#;

fn assert_pmu_report(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    max_work: f64,
    work_exp: Option<WorkExpectation>,
) -> TestRes {
    if std::env::var("ZED_BENCH_REQUIRE_PMU").is_ok() {
        assert_eq!(
            rep.metric,
            WorkMetric::RetiredInstructions,
            "ZED_BENCH_REQUIRE_PMU=1 requires hardware RetiredInstructions PMU"
        );
    }
    eprintln!(
        "[wave25-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
        .map_err(|e| format!("{}: bytes check failed: {e}", rep.name))?;
    if let Some(exp) = work_exp {
        rep.assert_work(exp)
            .map_err(|e| format!("{}: work expectation failed: {e}", rep.name))?;
    }
    if rep.work_ratio > max_work {
        return Err(format!(
            "{}: work_ratio {:.2}x > {max_work:.2}x (metric={:?})",
            rep.name, rep.work_ratio, rep.metric
        )
        .into());
    }
    Ok(())
}

fn run_uf_chain_bce(mut uf: LabeledUf) -> i128 {
    let n = uf.var_count();
    let _ = uf.constrain_bounds(VarId(0), Some(0), None);
    for i in 0..(n - 1) {
        let step = ((i % 3) as i128) + 1;
        let _ = uf.union_offset(VarId((i + 1) as u32), VarId(i as u32), step);
    }
    let len = VarId((n - 1) as u32);
    let mut acc: i128 = 0;
    for i in 0..(n - 1) {
        let v = VarId(i as u32);
        if uf.prove_in_bounds(v, len) {
            acc = acc.wrapping_add(uf.diff(len, v).unwrap_or(0));
        }
    }
    black_box(acc)
}

fn build_compressed_uf(n: usize) -> LabeledUf {
    let mut uf = LabeledUf::new(n);
    let _ = uf.constrain_bounds(VarId(0), Some(0), None);
    for i in 0..(n - 1) {
        let _ = uf.union_offset(VarId((i + 1) as u32), VarId(i as u32), 1);
    }
    for i in 0..n {
        let _ = uf.canonical_repr(VarId(i as u32));
    }
    uf
}

fn build_lattice_pair(n: usize) -> (LabeledUf, LabeledUf) {
    let mut a = LabeledUf::new(n);
    let mut b = LabeledUf::new(n);
    let _ = a.constrain_bounds(VarId(0), Some(0), Some(100));
    let _ = b.constrain_bounds(VarId(0), Some(10), Some(200));
    for i in 0..(n - 1) {
        let u = VarId(i as u32);
        let v = VarId((i + 1) as u32);
        let _ = a.union_offset(v, u, 2);
        let _ = b.union_offset(v, u, if i % 4 == 0 { 5 } else { 2 });
    }
    (a, b)
}

fn compile_post_pe_bce_jit() -> Result<(JitModule, SymId), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "wave25_pmu_bce.zed",
        PMU_BCE_ZED_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err("wave25 PMU BCE source had compile errors".into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let sym = unit
        .interner
        .get("bench_offset_chain_bce")
        .ok_or("missing bench_offset_chain_bce")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    Ok((jit, sym))
}

/// Runs all Wave 25 Core-0 PMU `1x -> 8x` scaling benchmarks and fail-closed controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. O(n alpha(n)) zero-alloc LabeledUf offset chain + BCE (4,096 -> 32,768 vars).
    let rep_chain = check_scaling_fresh(
        "wave25_luf_chain_bce_4k_to_32k",
        4_096,
        SAMPLES,
        LabeledUf::new,
        run_uf_chain_bce,
    )?;
    assert_pmu_report(
        &rep_chain,
        BytesExpectation::ExpectZero,
        LINEAR_WORK_CAP,
        Some(WorkExpectation::Linear { min_ratio: 4.0 }),
    )?;

    // 2. O(1) post-compression repeated diff + prove_in_bounds query (<= 1.5x, 0 B heap).
    let rep_o1 = check_scaling_fresh(
        "wave25_luf_compressed_query_o1",
        4_096,
        SAMPLES,
        build_compressed_uf,
        |mut uf| {
            let last = VarId((uf.var_count() - 1) as u32);
            let mut acc: i128 = 0;
            for k in 0..512u32 {
                let idx = VarId(k);
                if uf.prove_in_bounds(idx, last) {
                    acc = acc.wrapping_add(uf.diff(last, idx).unwrap_or(0));
                }
            }
            black_box(acc)
        },
    )?;
    assert_pmu_report(
        &rep_o1,
        BytesExpectation::ExpectZero,
        O1_MAX_RATIO,
        Some(WorkExpectation::Sublinear {
            max_ratio: O1_MAX_RATIO,
        }),
    )?;

    // 3. O(n alpha(n)) allocating LabeledUf::join (1,024 -> 8,192 vars, MustAllocate).
    let rep_join = check_scaling_allocating(
        "wave25_luf_join_1k_to_8k",
        1_024,
        SAMPLES,
        build_lattice_pair,
        |(a, b)| {
            let j = a.join(b);
            black_box(j.var_count())
        },
    )?;
    assert_pmu_report(
        &rep_join,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        Some(WorkExpectation::Linear { min_ratio: 4.0 }),
    )?;

    // 4. End-to-end Post-PE JIT offset-chain BCE loop (1,024 -> 8,192 iters, 0 B heap).
    let (jit, sym) = compile_post_pe_bce_jit()?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let ctx = RefCell::new(rt);
    let rep_jit = check_scaling(
        "wave25_jit_offset_chain_bce_1k_to_8k",
        1_024,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let out = jit.call_by_name_owned(sym, &mut ctx.borrow_mut(), &[arg]);
            if let Ok(w) = out {
                black_box(&w);
                let _ = ctx.borrow_mut().heap.release(w);
            }
        },
    )?;
    assert_eq!(ctx.borrow().heap.unique_poison_trips(), 0);
    assert_eq!(ctx.borrow().heap.live_objects(), 0);
    assert_pmu_report(
        &rep_jit,
        BytesExpectation::ExpectZero,
        LINEAR_WORK_CAP,
        Some(WorkExpectation::Linear { min_ratio: 4.5 }),
    )?;

    run_fail_closed_negative_controls()
}

fn run_fail_closed_negative_controls() -> TestRes {
    // 1. O(n^2) quadratic workload MUST fail the 1x -> 8x scaling check.
    let quad = check_scaling(
        "wave25_neg_quad_256_to_2048",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    match quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            assert!(
                ratio > 20.0,
                "expected quadratic ratio > 20x, got {ratio:.2}x"
            );
            eprintln!("[wave25-pmu] neg_quad: rejected at {ratio:.2}x");
        }
        Ok(rep) if rep.work_ratio > HARD_LIMIT_RATIO => {
            eprintln!(
                "[wave25-pmu] neg_quad: exceeded cap at {:.2}x",
                rep.work_ratio
            );
        }
        other => return Err(format!("neg_quad failed to reject O(n^2): {other:?}").into()),
    }

    // 2. O(1) LCG workload MUST fail WorkExpectation::Linear.
    let sub = check_scaling(
        "wave25_neg_sub_lcg",
        1_024,
        3,
        |n| n,
        |&n| {
            let mut s = (n as u64) | 1;
            for i in 0..512usize {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s)
        },
    )?;
    if sub
        .assert_work(WorkExpectation::Linear { min_ratio: 3.0 })
        .is_ok()
    {
        return Err("neg_sub_lcg unexpectedly passed Linear(3.0)".into());
    }

    // 3. Allocating closure MUST fail BytesExpectation::ExpectZero.
    let alloc_rep = check_scaling_allocating(
        "wave25_neg_expect_zero_on_alloc",
        512,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    if alloc_rep.assert_bytes(BytesExpectation::ExpectZero).is_ok() {
        return Err("neg_alloc unexpectedly passed ExpectZero".into());
    }

    // 4. Zero-alloc closure MUST fail BytesExpectation::MustAllocate.
    let zero_rep = check_scaling(
        "wave25_neg_must_alloc_on_zero",
        1_024,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                acc = acc.wrapping_add(black_box(i));
            }
            black_box(acc)
        },
    )?;
    if zero_rep
        .assert_bytes(BytesExpectation::MustAllocate)
        .is_ok()
    {
        return Err("neg_zero unexpectedly passed MustAllocate".into());
    }

    // 5. Invalid Zed source MUST be rejected with compile errors.
    let bad = compile_source_with_mode(
        "wave25_neg_invalid.zed",
        "main() -> int = nonexistent_wave25_ident + 1;",
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if !bad.has_errors() {
        return Err("neg_invalid_zed compiled without errors".into());
    }
    Ok(())
}
