//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`)
//! and fail-closed negative controls for Wave 31:
//! - `BytesExpectation::ExpectZero` on lowered constant maps & `BiMap.inv` lookups
//! - `BytesExpectation::MustAllocate` via `check_scaling_fresh` (fresh `RtContext`,
//!   `n_small >= 128`, `ZED_RT_ASSERT_UNIQUE=1`) on `RC=1` in-place map overwrites,
//!   `RC=1` linear map build with duplicate-key overwrites, dynamic tuple-key maps,
//!   and `RC=2` aliased snapshot CoW map loops.
//! - Uses `JitModule::call_func_owned` resolved via `residual_module.funcs` and
//!   `JitConfig { atoms: unit.atoms, .. }`.

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BytesExpectation, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_allocating, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, MiddleEndLevel, SyntaxMode, compile_source_with_mode};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

use super::harness::{TestRes, assert_compile_rejected};

const SCALE_ZERO_N: usize = 512;
const SCALE_ALLOC_N: usize = 256;
const SCALE_BUILD_N: usize = 128;
const SAMPLES: usize = 5;
const O1_HEAP_MAX_RATIO: f64 = 1.5;

const PMU_WORKLOAD_SRC: &str = r#"
local BM_OPS = { #add <-> 10, #sub <-> 20, #mul <-> 30, #div <-> 40 };
local ATOM_COST = { #a -> 3, #b -> 7, #c -> 11, #d -> 19 };
local TUP_LUT = { (0, 0) -> 5, (0, 1) -> 13, (1, 0) -> 29, (1, 1) -> 47 };

type AtomKey = #a | #b | #c | #d;

pick_atom(i: int) -> AtomKey = match i mod 4 {
  0 -> #a,
  1 -> #b,
  2 -> #c,
  _ -> #d,
};

bench_const_bimap_inv_zero_alloc(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  code = ((i mod 4) + 1) * 10;
  k = BM_OPS.inv[code];
  v = BM_OPS.inv.inv[k];
  acc' = acc + v;
}.acc;

bench_total_const_atom_map_zero_alloc(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  acc' = acc + ATOM_COST[pick_atom(i)];
}.acc;

make_seed_map(k: int, m: Map(int, int)) -> Map(int, int) =
  if k <= 0 { m } else { make_seed_map(k - 1, m.set(k, k * 3 + 1)) };

loop_map_inplace(n: int, m: Map(int, int)) -> Map(int, int) =
  if n <= 0 {
    m
  } else {
    k = (n mod 24) + 1;
    loop_map_inplace(n - 1, m.set(k, n * 5 + 1))
  };

bench_rc1_map_inplace_overwrite(n: int) -> int = {
  m0 = make_seed_map(24, Map());
  m1 = loop_map_inplace(n, m0);
  (m1[1] else #notFound -> 0) + (m1[12] else #notFound -> 0) + m1.len
};

bench_rc1_map_build_dup_lww(n: int) -> int = {
  m = loop i {
    initial .acc: Map(int, int) = Map();
    while i < n;
    half = if n > 1 { n div 2 } else { 1 };
    k = i mod half;
    acc' = acc.set(k, i * 7 + 3);
  }.acc;
  (m[0] else #notFound -> 0) + m.len
};

bench_tuple_key_map_lookup_linear(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  k = (i mod 2, (i div 2) mod 2);
  acc' = acc + TUP_LUT[k];
}.acc;

bench_rc2_snapshot_cow_map_linear(n: int) -> int = {
  snap = make_seed_map(24, Map());
  upd = loop_map_inplace(n, snap);
  (snap[1] else #notFound -> 0) + (upd[1] else #notFound -> 0) + snap.len + upd.len
};

inner_quad(j: int, acc: int) -> int =
  if j <= 0 { acc } else { inner_quad(j - 1, (acc + j * 3) mod 1000003) };

outer_quad(i: int, n: int, acc: int) -> int =
  if i <= 0 { acc } else { outer_quad(i - 1, n, inner_quad(n, acc)) };

bench_neg_zed_quadratic(n: int) -> int = outer_quad(n, n, 0);

main() -> int =
  bench_const_bimap_inv_zero_alloc(8)
  + bench_total_const_atom_map_zero_alloc(8)
  + bench_rc1_map_inplace_overwrite(8)
  + bench_rc1_map_build_dup_lww(8)
  + bench_tuple_key_map_lookup_linear(8)
  + bench_rc2_snapshot_cow_map_linear(8)
  + bench_neg_zed_quadratic(4);
"#;

fn compile_post_pe_jit(
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<FuncId>), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "wave31_pmu_workloads.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err("Wave 31 PMU workload source had compile errors".into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let mut fids = Vec::with_capacity(names.len());
    for &name in names {
        let fid = res
            .residual_module
            .funcs
            .iter_enumerated()
            .find_map(|(id, fdef)| (unit.interner.resolve(fdef.name) == Some(name)).then_some(id))
            .ok_or_else(|| format!("missing residual function `{name}`"))?;
        fids.push(fid);
    }
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    Ok((jit, fids))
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

fn invoke_func(jit: &JitModule, fid: FuncId, ctx: &RefCell<RtContext>, arg: &OwnedWord) -> TestRes {
    let out = jit.call_func_owned(fid, &mut ctx.borrow_mut(), &[arg])?;
    black_box(&out);
    ctx.borrow_mut().heap.release(out)?;
    Ok(())
}

fn log_and_check_linear(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes_ratio: Option<f64>,
) -> TestRes {
    eprintln!(
        "[wave31-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
        .map_err(|e| format!("{}: Linear work check failed: {e}", rep.name))?;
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
        return Err(format!("{}: heap bytes ratio {:.2}x > {:.2}x", rep.name, br, limit).into());
    }
    Ok(())
}

fn run_zero_alloc_bench(name: &str, jit: &JitModule, fid: FuncId) -> TestRes {
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let ctx = RefCell::new(rt);
    let rep = check_scaling(
        name,
        SCALE_ZERO_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let r = invoke_func(jit, fid, &ctx, arg);
            assert!(r.is_ok(), "{name}: {r:?}");
        },
    )?;
    verify_ctx_clean(name, &ctx)?;
    log_and_check_linear(&rep, BytesExpectation::ExpectZero, PREFERRED_RATIO, None)
}

fn run_fresh_alloc_bench(
    name: &str,
    n_small: usize,
    jit: &JitModule,
    fid: FuncId,
    max_work: f64,
    max_bytes_ratio: Option<f64>,
) -> TestRes {
    let rep = check_scaling_fresh(
        name,
        n_small,
        SAMPLES,
        |n| {
            let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
            rt.heap.set_assert_unique_poison(true);
            (RefCell::new(rt), OwnedWord::int(n as i64))
        },
        |(fresh_ctx, arg)| {
            let r = invoke_func(jit, fid, &fresh_ctx, &arg);
            assert!(r.is_ok(), "{name}: {r:?}");
            assert!(verify_ctx_clean(name, &fresh_ctx).is_ok());
        },
    )?;
    log_and_check_linear(
        &rep,
        BytesExpectation::MustAllocate,
        max_work,
        max_bytes_ratio,
    )
}

/// Runs all Wave 31 Core-0 PMU benchmarks and fail-closed negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, fids) = compile_post_pe_jit(
        PMU_WORKLOAD_SRC,
        &[
            "bench_const_bimap_inv_zero_alloc",
            "bench_total_const_atom_map_zero_alloc",
            "bench_rc1_map_inplace_overwrite",
            "bench_rc1_map_build_dup_lww",
            "bench_tuple_key_map_lookup_linear",
            "bench_rc2_snapshot_cow_map_linear",
            "bench_neg_zed_quadratic",
        ],
    )?;

    run_zero_alloc_bench("wave31_const_bimap_inv_zero_alloc", &jit, fids[0])?;
    run_zero_alloc_bench("wave31_total_const_atom_map_zero_alloc", &jit, fids[1])?;
    run_fresh_alloc_bench(
        "wave31_rc1_map_inplace_overwrite",
        SCALE_ALLOC_N,
        &jit,
        fids[2],
        PREFERRED_RATIO,
        Some(O1_HEAP_MAX_RATIO),
    )?;
    run_fresh_alloc_bench(
        "wave31_rc1_map_build_dup_lww",
        SCALE_BUILD_N,
        &jit,
        fids[3],
        HARD_LIMIT_RATIO,
        None,
    )?;
    run_fresh_alloc_bench(
        "wave31_tuple_key_map_lookup_linear",
        SCALE_ALLOC_N,
        &jit,
        fids[4],
        PREFERRED_RATIO,
        None,
    )?;
    run_fresh_alloc_bench(
        "wave31_rc2_snapshot_cow_map_linear",
        SCALE_ALLOC_N,
        &jit,
        fids[5],
        PREFERRED_RATIO,
        None,
    )?;

    run_work_negative_controls(&jit, fids[6])?;
    run_alloc_and_static_negative_controls()
}

fn run_work_negative_controls(jit: &JitModule, zed_quad_fid: FuncId) -> TestRes {
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let ctx = RefCell::new(rt);

    // 1. Real compiled Zed O(n^2) loop MUST fail 1x -> 8x check.
    let zed_quad = check_scaling(
        "wave31_neg_zed_quadratic",
        64,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let _ = invoke_func(jit, zed_quad_fid, &ctx, arg);
        },
    );
    verify_ctx_clean("wave31_neg_zed_quadratic", &ctx)?;
    if let Ok(rep) = zed_quad
        && rep.work_ratio <= HARD_LIMIT_RATIO
    {
        return Err(format!(
            "neg_zed_quad failed: O(n^2) Zed ratio {:.2}x <= {:.1}x",
            rep.work_ratio, HARD_LIMIT_RATIO
        )
        .into());
    }

    // 2. Rust O(n^2) loop negative control.
    let rust_quad = check_scaling(
        "wave31_neg_rust_quadratic",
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
    if let Ok(rep) = rust_quad
        && rep.work_ratio <= HARD_LIMIT_RATIO
    {
        return Err(format!(
            "neg_rust_quad failed: ratio {:.2}x <= {:.1}x",
            rep.work_ratio, HARD_LIMIT_RATIO
        )
        .into());
    }

    // 3. Constant-work LCG must fail WorkExpectation::Linear(3.0).
    let sub_rep = check_scaling(
        "wave31_neg_sub_lcg",
        SCALE_ZERO_N,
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
    Ok(())
}

fn run_alloc_and_static_negative_controls() -> TestRes {
    // 4. Allocation polarity negative controls.
    let alloc_rep = check_scaling_allocating(
        "wave31_neg_expect_zero_on_alloc",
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
        "wave31_neg_must_alloc_on_zero",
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

    // 5. Static BiMap duplicate-key / duplicate-value & invalid Zed rejections.
    let static_cases = [
        (
            "w31_neg_dup_bimap_key_atom",
            "main() -> any = { #a <-> 1, #a <-> 2 };",
            Some("E_DUP_BIMAP_KEY"),
        ),
        (
            "w31_neg_dup_bimap_key_tuple",
            "main() -> any = { (1, 2) <-> #x, (1, 2) <-> #y };",
            Some("E_DUP_BIMAP_KEY"),
        ),
        (
            "w31_neg_dup_bimap_val_int",
            "main() -> any = { #a <-> 7, #b <-> 7 };",
            Some("E_DUP_BIMAP_VAL"),
        ),
        (
            "w31_neg_dup_bimap_val_tuple",
            "main() -> any = { #a <-> (3, 4), #b <-> (3, 4) };",
            Some("E_DUP_BIMAP_VAL"),
        ),
        (
            "w31_neg_invalid_symbol",
            "main() -> int = undefined_wave31_symbol + 1;",
            None,
        ),
    ];
    for (tag, src, code) in static_cases {
        assert_compile_rejected(tag, src, code)?;
    }
    Ok(())
}
