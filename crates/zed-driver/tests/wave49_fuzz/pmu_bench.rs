//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`,
//! `ZED_RT_ASSERT_UNIQUE=1`, `small_n >= 64` for heap-allocating kernels) and fail-closed
//! negative controls for Wave 49.

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_codegen::JitModule;
use zed_driver::{CompiledUnit, MiddleEndLevel};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

use super::harness::{StagedSelfhost, TestRes, compile_staged_jit, verify_probe_hygiene};
use super::selfhost_pmu_probe::{PROBE_PMU_SRC, PROBE_PMU_ZALLOC_SRC};

const SAMPLES: usize = 5;

fn call_i64(jit: &JitModule, sym: SymId, rt: &mut RtContext, arg: &OwnedWord) -> i64 {
    let mut ans = 0_i64;
    if let Ok(out) = jit.call_by_name_owned(sym, rt, &[arg]) {
        ans = out
            .as_ref(&rt.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(0);
        let _ = rt.heap.release(out);
    }
    ans
}

fn sym(unit: &CompiledUnit, n: &str) -> Result<SymId, Box<dyn Error>> {
    unit.interner
        .get(n)
        .ok_or_else(|| format!("missing `{n}`").into())
}

fn assert_pmu(rep: &ScalingReport, bytes: BytesExpectation, max_w: f64, max_b: f64) {
    assert!(rep.assert_bytes(bytes).is_ok(), "{}: {rep:?}", rep.name);
    assert!(
        rep.work_ratio <= max_w,
        "{}: work_ratio {:.2}x > {:.2}x",
        rep.name,
        rep.work_ratio,
        max_w
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_b,
            "{}: bytes_ratio {:.2}x > {:.2}x",
            rep.name,
            br,
            max_b
        );
    }
    eprintln!(
        "[wave49-pmu] {}: work_ratio={:.2}x bytes_ratio={:?}",
        rep.name, rep.work_ratio, rep.bytes_ratio
    );
}

/// Runs Core-0 PMU `1x -> 8x` scaling benchmarks and fail-closed negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    verify_probe_hygiene("w49_pmu_zalloc.zed", PROBE_PMU_ZALLOC_SRC)?;
    verify_probe_hygiene("w49_pmu_probe.zed", PROBE_PMU_SRC)?;

    // 1. O(1) and O(n) zero-allocation kernels compiled without hash constant tables.
    let z_staged = StagedSelfhost::new("pmu_zalloc", "w49_pmu_zalloc.zed", PROBE_PMU_ZALLOC_SRC)?;
    let (z_unit, z_jit) = compile_staged_jit(&z_staged, "w49_pmu_zalloc.zed", MiddleEndLevel::Off)?;
    let rt = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    rt.borrow_mut().heap.set_assert_unique_poison(true);

    let s_o1 = sym(&z_unit, "w49_bench_o1_guards")?;
    let r_o1 = check_scaling(
        "w49_o1_guards",
        512,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |a| black_box(call_i64(&z_jit, s_o1, &mut rt.borrow_mut(), a)),
    )?;
    assert_pmu(&r_o1, BytesExpectation::ExpectZero, 1.5, 1.0);

    let s_zl = sym(&z_unit, "w49_bench_zalloc_linear_guards")?;
    let r_zl = check_scaling(
        "w49_zalloc_linear_guards",
        2_048,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |a| black_box(call_i64(&z_jit, s_zl, &mut rt.borrow_mut(), a)),
    )?;
    assert_pmu(&r_zl, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0);
    assert_eq!(
        (
            rt.borrow().heap.live_objects(),
            rt.borrow().heap.unique_poison_trips()
        ),
        (0, 0)
    );

    // 2. Pure-Zed O(n^2) negative control (must trip WorkLimitExceeded ~59x >> 10.5x).
    let s_quad = sym(&z_unit, "w49_bench_neg_quadratic")?;
    let neg_zed_quad = check_scaling(
        "w49_neg_zed_quadratic",
        64,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |a| black_box(call_i64(&z_jit, s_quad, &mut rt.borrow_mut(), a)),
    );
    assert!(
        matches!(neg_zed_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "negative control failed: Zed O(n^2) did not fail closed: {neg_zed_quad:?}"
    );
    eprintln!("[wave49-pmu] w49_neg_zed_quadratic: fail-closed {neg_zed_quad:?}");
    drop((z_jit, z_unit, z_staged));

    // 3. O(n) heap-allocating kernels with small_n >= 64 (clears FlatSlab BUCKET_POOL_LIMIT=64).
    let staged = StagedSelfhost::new("pmu", "w49_pmu_probe.zed", PROBE_PMU_SRC)?;
    let (unit, jit) = compile_staged_jit(&staged, "w49_pmu_probe.zed", MiddleEndLevel::Off)?;
    let mut alloc_sample: Option<ScalingReport> = None;
    for (name, fn_name, small_n) in [
        (
            "w49_alloc_mem_plan_cert",
            "w49_bench_alloc_mem_plan_cert",
            128_usize,
        ),
        (
            "w49_alloc_rc_arena_linear",
            "w49_bench_alloc_rc_arena_linear",
            64_usize,
        ),
    ] {
        let s = sym(&unit, fn_name)?;
        let setup = |n| {
            let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
            c.heap.set_assert_unique_poison(true);
            (c, OwnedWord::int(n as i64))
        };
        let body = |(mut c, a): (RtContext, OwnedWord)| {
            let v = call_i64(&jit, s, &mut c, &a);
            debug_assert_eq!(
                (c.heap.live_objects(), c.heap.unique_poison_trips()),
                (0, 0)
            );
            black_box(v)
        };
        let rep = check_scaling_fresh(name, small_n, SAMPLES, setup, body)?;
        assert_pmu(
            &rep,
            BytesExpectation::MustAllocate,
            HARD_LIMIT_RATIO,
            HARD_LIMIT_RATIO,
        );
        if alloc_sample.is_none() {
            alloc_sample = Some(rep);
        }
    }

    // 4. Rust O(n^2) negative control + BytesExpectation polarity inversion controls.
    let neg_rust_quad = check_scaling(
        "w49_neg_rust_quadratic",
        64,
        SAMPLES,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_rust_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "negative control failed: Rust O(n^2) did not fail closed: {neg_rust_quad:?}"
    );
    eprintln!("[wave49-pmu] w49_neg_rust_quadratic: fail-closed {neg_rust_quad:?}");
    assert!(
        matches!(
            r_zl.assert_bytes(BytesExpectation::MustAllocate),
            Err(BenchError::UnexpectedZeroBytes { .. })
        ),
        "negative control failed: ExpectZero workload passed MustAllocate"
    );
    if let Some(ar) = alloc_sample {
        assert!(
            matches!(
                ar.assert_bytes(BytesExpectation::ExpectZero),
                Err(BenchError::UnexpectedAllocation { .. })
            ),
            "negative control failed: MustAllocate workload passed ExpectZero"
        );
    }
    Ok(())
}
