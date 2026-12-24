//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`,
//! `ZED_RT_ASSERT_UNIQUE=1`, `small_n >= 64` to clear `FlatSlab` `BUCKET_POOL_LIMIT=64`,
//! zero setup/teardown noise inside measured closures) and fail-closed negative controls
//! for Wave 48 selfhost `opt` & `stage` mirrors.

use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, ScalingReport, WorkExpectation, WorkMetric, check_scaling,
    check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::ir::FuncId;

use super::harness::{JitRunner, TestRes, link_selfhost_driver, verify_program_4way};
use super::prng::FuzzProgram;

const HARD_CAP_LINEAR: f64 = 10.5;
const HARD_CAP_O1: f64 = 1.5;

/// Lean pure-Zed PMU benchmark driver combining `opt.egraph`, `opt.deep_part_a_kernels`,
/// and `stage.core_const` + `stage.eval_cache` (`< 26k` transitive LOC).
const PMU_BENCH_DRIVER_SRC: &str = r#"
import intern.interner.{sym_id};
import opt.deep_part_a_kernels.{
  certify_within_growth_cap,
  compute_fast_div_const_plan,
  fast_div_eval_div,
  fast_div_eval_mod,
  kb_const,
  kb_transfer_bitop,
  static_gamma_arm,
};
import opt.egraph.analysis.{mr_explicit, rs_secret_safe};
import opt.egraph.core.{eg_add, eg_find, eg_new};
import opt.egraph.node.{enode_const_int, enode_var};
import opt.egraph.rebuild.{eg_rebuild, eg_union};
import resolve.model.{DefId};
import stage.core_const.{const_val_mem_bytes};
import stage.eval_cache.{pe_cache_get, pe_cache_insert, pe_cache_key_for_call, pe_cache_new};

/// O(n) heap-allocating e-graph insert + union + congruence rebuild (`small_n >= 64`).
bench_egraph_insert_rebuild(n: int) -> int {
  r0 = eg_add(eg_new(), enode_const_int(0));
  built = loop i {
    initial .eg = r0.eg;
    initial .last = r0.id;
    while i < n;
    rv = eg_add(eg, enode_var(i));
    u = if i mod 4 == 3 {
      eg_union(rv.eg, rv.id, last, mr_explicit(1, rs_secret_safe())).eg
    } else {
      rv.eg
    };
    eg' = u;
    last' = rv.id;
  };
  rb = eg_rebuild(built.eg);
  f = eg_find(rb.eg, built.last);
  f.id
}

/// O(n) zero-allocation `opt` const-fold / KnownBits / fast-div / loop-unroll growth-cap kernel.
bench_opt_kernels_zero_alloc(n: int) -> int {
  plan_opt = compute_fast_div_const_plan(n + 100, 7);
  loop i {
    initial .acc = 0;
    while i < n;
    q = match plan_opt {
      #some(p) -> fast_div_eval_div(p, i) + fast_div_eval_mod(p, i, 7),
      #none -> 0,
    };
    kb = kb_transfer_bitop(#bitXor, kb_const(i), kb_const(i + 1));
    arm = static_gamma_arm(#boolVal(i mod 2 == 0), 2);
    cap = if certify_within_growth_cap(100, 100, i mod 40) { 1 } else { 0 };
    acc' = acc + q + kb.ones + arm + cap;
  }.acc
}

/// O(n) heap-allocating `stage.eval_cache` key hashing + insert + hit lookup (`small_n >= 64`).
bench_stage_pe_cache_insert_get(n: int) -> int {
  loop i {
    initial .cache = pe_cache_new();
    initial .hits = 0;
    while i < n;
    v = #int(i);
    k = pe_cache_key_for_call(DefId(raw: 7), [v], #none);
    c1 = pe_cache_insert(cache, k, #evaluated(v));
    (c2, got) = pe_cache_get(c1, k);
    h_inc = match got { #evaluated(_) -> 1, _ -> 0 };
    cache' = c2;
    hits' = hits + h_inc;
  }.hits
}

/// O(1) zero-allocation `stage.core_const` constant-map byte-size dispatch (independent of `n`).
bench_stage_core_const_o1(n: int) -> int {
  sym = sym_id(n mod 17);
  b0 = const_val_mem_bytes(#unit);
  b1 = const_val_mem_bytes(#bool(n mod 2 == 0));
  b2 = const_val_mem_bytes(#atom(sym));
  b0 + b1 + b2
}

main() -> int = bench_opt_kernels_zero_alloc(16) + bench_stage_core_const_o1(7);
"#;

fn call_jit_i64(runner: &JitRunner, fid: FuncId, ctx: &mut RtContext, n: i64) -> i64 {
    let arg = OwnedWord::int(black_box(n));
    let Ok(w) = runner.jit.call_func_owned(fid, ctx, &[&arg]) else {
        return 0;
    };
    let val = w
        .as_ref(&ctx.heap)
        .ok()
        .and_then(|r| r.as_word().as_int())
        .unwrap_or(0);
    let _ = ctx.heap.release(w);
    val
}

fn assert_pmu_report(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_ratio: f64,
) -> TestRes {
    eprintln!(
        "[Wave48 PMU 1x->8x] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    if std::env::var("ZED_BENCH_REQUIRE_PMU").ok().as_deref() == Some("1")
        && rep.metric != WorkMetric::RetiredInstructions
    {
        return Err(format!(
            "{}: ZED_BENCH_REQUIRE_PMU=1 requires RetiredInstructions, got {:?}",
            rep.name, rep.metric
        )
        .into());
    }
    rep.assert_work(work_exp)?;
    rep.assert_bytes(bytes_exp)?;
    if rep.work_ratio > max_ratio {
        return Err(format!(
            "{}: work_ratio {:.2}x exceeds cap {max_ratio:.2}x",
            rep.name, rep.work_ratio
        )
        .into());
    }
    if let BytesExpectation::MustAllocate = bytes_exp {
        let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
        if br > max_ratio {
            return Err(format!(
                "{}: bytes_ratio {:.2}x exceeds cap {max_ratio:.2}x",
                rep.name, br
            )
            .into());
        }
    }
    Ok(())
}

/// Runs Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks (`small_n >= 64`) and
/// 5 fail-closed negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    let linked = link_selfhost_driver("wave48_pmu", &[], &[], PMU_BENCH_DRIVER_SRC)?;
    let runner = JitRunner::compile("wave48_pmu_jit", &linked)?;

    let f_egraph = runner.fid("bench_egraph_insert_rebuild")?;
    let f_opt_k = runner.fid("bench_opt_kernels_zero_alloc")?;
    let f_cache = runner.fid("bench_stage_pe_cache_insert_get")?;
    let f_o1 = runner.fid("bench_stage_core_const_o1")?;

    // Verify poisoned-heap zero-leak on every benchmark function before timing.
    for &(name, fid) in &[
        ("bench_egraph_insert_rebuild", f_egraph),
        ("bench_opt_kernels_zero_alloc", f_opt_k),
        ("bench_stage_pe_cache_insert_get", f_cache),
        ("bench_stage_core_const_o1", f_o1),
    ] {
        let _ = runner
            .call_ints_i64(fid, &[64])
            .map_err(|e| format!("{name}: {e}"))?;
    }

    // 1. O(n) heap-allocating e-graph insert + union + rebuild (`small_n = 64 >= BUCKET_POOL_LIMIT`).
    let rep_eg = check_scaling_fresh(
        "wave48_egraph_insert_rebuild",
        64,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            ctx.heap.set_assert_unique_poison(true);
            (ctx, n as i64)
        },
        |(mut ctx, n)| black_box(call_jit_i64(&runner, f_egraph, &mut ctx, n)),
    )?;
    assert_pmu_report(
        &rep_eg,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        HARD_CAP_LINEAR,
    )?;

    // 2. O(n) zero-allocation opt const-fold / KnownBits / fast-div / unroll-cap kernel (`small_n = 64`).
    let mut ctx_opt = RtContext::new(DEFAULT_STACK_LIMIT);
    ctx_opt.heap.set_assert_unique_poison(true);
    let rep_opt = check_scaling(
        "wave48_opt_kernels_zero_alloc",
        64,
        5,
        |n| n as i64,
        |&n| black_box(call_jit_i64(&runner, f_opt_k, &mut ctx_opt, n)),
    )?;
    assert_eq!(ctx_opt.heap.live_objects(), 0);
    assert_eq!(ctx_opt.heap.unique_poison_trips(), 0);
    assert_pmu_report(
        &rep_opt,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::ExpectZero,
        HARD_CAP_LINEAR,
    )?;

    // 3. O(n) heap-allocating stage PE eval-cache insert + hit lookup (`small_n = 64`).
    let rep_cache = check_scaling_fresh(
        "wave48_stage_pe_cache_insert_get",
        64,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            ctx.heap.set_assert_unique_poison(true);
            (ctx, n as i64)
        },
        |(mut ctx, n)| black_box(call_jit_i64(&runner, f_cache, &mut ctx, n)),
    )?;
    assert_pmu_report(
        &rep_cache,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        HARD_CAP_LINEAR,
    )?;

    // 4. O(1) zero-allocation stage.core_const dispatch (`small_n = 64`, `<= 1.5x`).
    let mut ctx_o1 = RtContext::new(DEFAULT_STACK_LIMIT);
    ctx_o1.heap.set_assert_unique_poison(true);
    let rep_o1 = check_scaling(
        "wave48_stage_core_const_o1",
        64,
        5,
        |n| n as i64,
        |&n| black_box(call_jit_i64(&runner, f_o1, &mut ctx_o1, n)),
    )?;
    assert_eq!(ctx_o1.heap.live_objects(), 0);
    assert_eq!(ctx_o1.heap.unique_poison_trips(), 0);
    assert_pmu_report(
        &rep_o1,
        WorkExpectation::Sublinear {
            max_ratio: HARD_CAP_O1,
        },
        BytesExpectation::ExpectZero,
        HARD_CAP_O1,
    )?;

    run_fail_closed_negative_controls()
}

fn run_fail_closed_negative_controls() -> TestRes {
    // Negative Control 1: Super-linear O(n^2) work must be rejected by Linear cap.
    if let Ok(rep_quad) = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    ) && rep_quad
        .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
        .is_ok()
        && rep_quad.work_ratio <= HARD_CAP_LINEAR
    {
        return Err(format!(
            "neg_ctrl_quadratic_work failed to trip: work_ratio={:.2}x",
            rep_quad.work_ratio
        )
        .into());
    }

    // Negative Control 2: Constant O(1) work must be rejected by Linear { min_ratio: 4.0 }.
    let rep_const = check_scaling(
        "neg_ctrl_constant_work",
        64,
        3,
        |n| n as u64,
        |&n| black_box(n.wrapping_mul(31).wrapping_add(7)),
    )?;
    if rep_const
        .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
        .is_ok()
    {
        return Err(format!(
            "neg_ctrl_constant_work failed to trip: work_ratio={:.2}x",
            rep_const.work_ratio
        )
        .into());
    }

    // Negative Control 3: Unexpected heap allocation must be rejected by ExpectZero.
    let rep_alloc = check_scaling_allocating(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n as u64,
        |&n| {
            let v: Vec<u64> = (0..n).collect();
            keep(&v);
        },
    )?;
    if rep_alloc.assert_bytes(BytesExpectation::ExpectZero).is_ok() {
        return Err("neg_ctrl_unexpected_alloc failed to trip ExpectZero".into());
    }

    // Negative Control 4: Zero-allocation closure must be rejected by MustAllocate.
    let rep_zero = check_scaling(
        "neg_ctrl_missing_alloc",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                s = s.wrapping_add(black_box(i));
            }
            black_box(s)
        },
    )?;
    if rep_zero
        .assert_bytes(BytesExpectation::MustAllocate)
        .is_ok()
    {
        return Err("neg_ctrl_missing_alloc failed to trip MustAllocate".into());
    }

    // Negative Control 5: Intentional 4-way canonical mismatch must fail closed.
    let bad_prog = FuzzProgram {
        category: "neg_ctrl_4way",
        tag: "w48_neg_ctrl_mismatch".to_string(),
        source: "main() -> int = 42;".to_string(),
        expected_canonical: Some("int:999999".to_string()),
        audit_elf_deep: false,
    };
    if verify_program_4way(&bad_prog).is_ok() {
        return Err("neg_ctrl_4way failed to reject canonical mismatch".into());
    }

    eprintln!(
        "[wave48-pmu] 4/4 Core-0 PMU scaling checks PASS + 5/5 fail-closed negative controls PASS"
    );
    Ok(())
}
