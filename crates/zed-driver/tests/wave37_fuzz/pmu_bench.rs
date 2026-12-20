//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`)
//! for Wave 37 `leaf_inline` across `UnboxedScalar`, `Mixed` (`int | #none`),
//! `NichedPtr` (`Utf8String | #err`, `Vec(int) | #none`), `Theta` loops, and
//! nested small-leaf chains, with `ZED_RT_ASSERT_UNIQUE=1` (`unique_poison_trips() == 0`,
//! `live_objects() == 0`) and fail-closed negative controls.

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BytesExpectation, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_allocating, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, MiddleEndLevel, SyntaxMode, compile_source_with_mode};
use zed_intern::SymId;
use zed_opt::inline_small_leaf_calls;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

use super::harness::TestRes;

const SCALE_SMALL_N: usize = 512;
const SCALAR_SMALL_N: usize = 2_048;
const SAMPLES: usize = 5;
const O1_HEAP_MAX_RATIO: f64 = 1.5;

const PMU_WORKLOAD_SRC: &str = r#"
opt_step(i: int, acc: int) -> int | #none =
    if (i mod 7) == 0 { #none } else { (acc + i * 3 + 1) mod 1000003 };

unwrap_opt(v: int | #none, fallback: int) -> int =
    v else #none -> fallback;

bench_theta_int_none_leaf(n: int) -> int = loop i {
    initial .acc = 1;
    while i < n;
    acc' = unwrap_opt(opt_step(i, acc), acc + 1);
}.acc;

chain_l2(x: int) -> int | #none =
    if (x mod 11) == 0 { #none } else { x * 5 + 3 };

chain_l1(x: int, y: int) -> int =
    (chain_l2(x) else #none -> y) + (x mod 7);

chain_l0(i: int, acc: int) -> int =
    (acc + chain_l1(i, acc)) mod 1000003;

bench_nested_leaf_chain_scalar(n: int) -> int = loop i {
    initial .acc = 7;
    while i < n;
    acc' = chain_l0(i, acc);
}.acc;

make_vec_n(k: int, acc: Vec(int)) -> Vec(int) =
    if k <= 0 { acc } else { make_vec_n(k - 1, acc.push(k)) };

leaf_vec_idx(n: int) -> int = (n mod 40) - 4;

leaf_vec_val(n: int) -> int = n * 3 + 1;

loop_niched_vec_inplace(n: int, xs: Vec(int)) -> Vec(int) =
    if n <= 0 {
        xs
    } else {
        idx = leaf_vec_idx(n);
        xs2 = xs.set(idx, leaf_vec_val(n)) else _ -> xs;
        loop_niched_vec_inplace(n - 1, xs2)
    };

bench_theta_heaprc_leaf_inplace(n: int) -> int = {
    v = loop_niched_vec_inplace(n, make_vec_n(32, []));
    (v[0] else _ -> 0) + (v[15] else _ -> 0) + len(v)
};

leaf_str_guard(i: int, s: Utf8String) -> Utf8String | #err =
    if (i mod 5) == 0 { #err } else { s };

bench_theta_niched_str_err(n: int) -> int = {
    base = "zedpl-wave37";
    loop i {
        initial .sum = 0;
        while i < n;
        got = leaf_str_guard(i, base) else #err -> "";
        sum' = sum + len(got);
    }.sum
};

inner_quad(j: int, acc: int) -> int =
    if j <= 0 { acc } else { inner_quad(j - 1, (acc + j * 3) mod 1000003) };

outer_quad(i: int, n: int, acc: int) -> int =
    if i <= 0 { acc } else { outer_quad(i - 1, n, inner_quad(n, acc)) };

bench_neg_zed_quadratic(n: int) -> int = outer_quad(n, n, 0);

main() -> int =
    bench_theta_int_none_leaf(16)
    + bench_nested_leaf_chain_scalar(16)
    + bench_theta_heaprc_leaf_inplace(16)
    + bench_theta_niched_str_err(16)
    + bench_neg_zed_quadratic(4);
"#;

fn compile_post_pe_jit(
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<SymId>, usize), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "wave37_pmu_workloads.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err("Wave 37 PMU workload source had compile errors".into());
    }
    let elaborated = unit
        .staged
        .elaborated
        .as_ref()
        .ok_or("missing elaborated ZIR")?;
    let mut probe = elaborated.module.clone();
    probe.ddg_ranks.clear();
    let inlined = inline_small_leaf_calls(&mut probe).calls_inlined;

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
    Ok((jit, syms, inlined))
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

fn invoke_and_check_allocs(
    jit: &JitModule,
    sym: SymId,
    ctx: &RefCell<RtContext>,
    arg: &OwnedWord,
    max_delta_allocs: Option<u64>,
) -> TestRes {
    let before = ctx.borrow().heap.stats().total_allocs;
    let out = jit.call_by_name_owned(sym, &mut ctx.borrow_mut(), &[arg])?;
    black_box(&out);
    ctx.borrow_mut().heap.release(out)?;
    let delta = ctx.borrow().heap.stats().total_allocs - before;
    if let Some(limit) = max_delta_allocs
        && delta > limit
    {
        return Err(format!(
            "allocation budget violated: allocated {delta} objects (limit {limit})"
        )
        .into());
    }
    Ok(())
}

fn check_linear_zero_alloc(rep: &ScalingReport, max_work: f64) -> TestRes {
    eprintln!(
        "[wave37-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)
        .map_err(|e| format!("{}: ExpectZero failed: {e}", rep.name))?;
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

fn check_o1_heap_linear_work(rep: &ScalingReport, max_work: f64) -> TestRes {
    eprintln!(
        "[wave37-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)
        .map_err(|e| format!("{}: MustAllocate failed: {e}", rep.name))?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
        .map_err(|e| format!("{}: Linear work check failed: {e}", rep.name))?;
    if rep.work_ratio > max_work {
        return Err(format!(
            "{}: work_ratio {:.2}x > {:.2}x",
            rep.name, rep.work_ratio, max_work
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > O1_HEAP_MAX_RATIO
    {
        return Err(format!(
            "{}: heap bytes scaled {:.2}x > {:.2}x (expected O(1) heap)",
            rep.name, br, O1_HEAP_MAX_RATIO
        )
        .into());
    }
    Ok(())
}

fn run_zero_alloc_bench(
    name: &str,
    jit: &JitModule,
    sym: SymId,
    ctx: &RefCell<RtContext>,
) -> TestRes {
    let probe = OwnedWord::int(SCALAR_SMALL_N as i64);
    invoke_and_check_allocs(jit, sym, ctx, &probe, Some(0))?;
    verify_ctx_clean(name, ctx)?;
    let rep = check_scaling(
        name,
        SCALAR_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let res = invoke_and_check_allocs(jit, sym, ctx, arg, Some(0));
            assert!(res.is_ok(), "{name}: {res:?}");
        },
    )?;
    verify_ctx_clean(name, ctx)?;
    check_linear_zero_alloc(&rep, PREFERRED_RATIO)
}

fn run_o1_heap_bench(
    name: &str,
    jit: &JitModule,
    sym: SymId,
    ctx: &RefCell<RtContext>,
    max_delta_allocs: u64,
) -> TestRes {
    let probe = OwnedWord::int(SCALE_SMALL_N as i64);
    invoke_and_check_allocs(jit, sym, ctx, &probe, Some(max_delta_allocs))?;
    verify_ctx_clean(name, ctx)?;
    let rep = check_scaling_fresh(
        name,
        SCALE_SMALL_N,
        SAMPLES,
        |n| {
            let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
            rt.heap.set_assert_unique_poison(true);
            (RefCell::new(rt), OwnedWord::int(n as i64))
        },
        |(fresh_ctx, arg)| {
            let res = invoke_and_check_allocs(jit, sym, &fresh_ctx, &arg, Some(max_delta_allocs));
            assert!(res.is_ok(), "{name}: {res:?}");
            assert!(verify_ctx_clean(name, &fresh_ctx).is_ok());
        },
    )?;
    check_o1_heap_linear_work(&rep, PREFERRED_RATIO)
}

/// Runs all Wave 37 Core-0 PMU scaling benchmarks and fail-closed negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, syms, inlined_count) = compile_post_pe_jit(
        PMU_WORKLOAD_SRC,
        &[
            "bench_theta_int_none_leaf",
            "bench_nested_leaf_chain_scalar",
            "bench_theta_heaprc_leaf_inplace",
            "bench_theta_niched_str_err",
            "bench_neg_zed_quadratic",
        ],
    )?;
    if inlined_count < 4 {
        return Err(format!(
            "expected >= 4 leaf_inline call sites in Wave 37 PMU workload, got {inlined_count}"
        )
        .into());
    }

    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let ctx = RefCell::new(rt);

    run_zero_alloc_bench("wave37_theta_int_none_leaf", &jit, syms[0], &ctx)?;
    run_zero_alloc_bench("wave37_nested_leaf_chain_scalar", &jit, syms[1], &ctx)?;
    run_o1_heap_bench("wave37_theta_heaprc_leaf_inplace", &jit, syms[2], &ctx, 48)?;
    run_zero_alloc_bench("wave37_theta_niched_str_err", &jit, syms[3], &ctx)?;

    run_fail_closed_negative_controls(&jit, syms[4], &ctx)
}

fn run_fail_closed_negative_controls(
    jit: &JitModule,
    zed_quad_sym: SymId,
    ctx: &RefCell<RtContext>,
) -> TestRes {
    run_work_negative_controls(jit, zed_quad_sym, ctx)?;
    run_alloc_and_syntax_negative_controls()
}

fn run_work_negative_controls(
    jit: &JitModule,
    zed_quad_sym: SymId,
    ctx: &RefCell<RtContext>,
) -> TestRes {
    let zed_quad_res = check_scaling(
        "wave37_neg_zed_quadratic",
        64,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let _ = invoke_and_check_allocs(jit, zed_quad_sym, ctx, arg, None);
        },
    );
    verify_ctx_clean("wave37_neg_zed_quadratic", ctx)?;
    if let Ok(rep) = zed_quad_res
        && rep.work_ratio <= HARD_LIMIT_RATIO
    {
        return Err(format!(
            "neg_zed_quad failed: O(n^2) Zed loop ratio {:.2}x <= {:.1}x",
            rep.work_ratio, HARD_LIMIT_RATIO
        )
        .into());
    }

    let quad_res = check_scaling(
        "wave37_neg_rust_quadratic",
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

    let sub_rep = check_scaling(
        "wave37_neg_sub_lcg",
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
        return Err(format!(
            "neg_sub_lcg failed: constant LCG passed Linear(3.0): {:.2}x",
            sub_rep.work_ratio
        )
        .into());
    }
    Ok(())
}

fn run_alloc_and_syntax_negative_controls() -> TestRes {
    let alloc_rep = check_scaling_allocating(
        "wave37_neg_expect_zero_on_alloc",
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
        "wave37_neg_must_alloc_on_zero",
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
        "wave37_neg_invalid.zed",
        "main() -> int = undefined_wave37_symbol + 1;",
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if !bad_unit.has_errors() {
        return Err("neg_invalid_zed failed: invalid Zed source compiled without errors".into());
    }
    Ok(())
}
