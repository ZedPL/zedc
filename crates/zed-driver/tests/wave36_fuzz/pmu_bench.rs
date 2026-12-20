//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`)
//! proving `RegionArena` bulk teardown across self-tail loops, direct `return_call`,
//! indirect `return_call_indirect`, `Theta` loops, and `ElseHandle` unwinding stays
//! `O(n)` instructions & `O(1)` heap bytes (`arena_live_objects() == 0`,
//! `live_objects() == 0`, `unique_poison_trips() == 0`), plus fail-closed negative controls.

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BytesExpectation, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_allocating,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, MiddleEndLevel, SyntaxMode, compile_source_with_mode};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

use super::harness::TestRes;

const SCALE_SMALL_N: usize = 512;
const SAMPLES: usize = 5;

const PMU_WORKLOAD_SRC: &str = r#"
self_tail_arena(n: int, acc: int) -> int =
    if n <= 0 {
        acc
    } else {
        arr = [n, n + 1, n + 2];
        tup = (arr, n * 2);
        v = match tup { (a, y) -> a[1] + len(a) + y };
        self_tail_arena(n - 1, acc + v)
    };

bench_self_tail_arena(n: int) -> int = self_tail_arena(n, 0);

ping_arena(n: int, acc: int) -> int =
    if n <= 0 {
        acc
    } else {
        arr = [n, n + 3, n + 5];
        tup = (arr, n);
        v = match tup { (a, y) -> a[0] + len(a) + y };
        pong_arena(n - 1, acc + v)
    };

pong_arena(n: int, acc: int) -> int =
    if n <= 0 {
        acc + 1
    } else {
        arr = [n + 1, n + 2];
        v = arr[1] + len(arr);
        ping_arena(n - 1, acc + v)
    };

bench_mutual_tail_arena(n: int) -> int = ping_arena(n, 0);

type Step = (int, int, Step, Step) -> int;

mk_ev(bias: int) -> Step =
    (n: int, acc: int, ev: Step, od: Step) ->
        if n <= 0 {
            acc + bias
        } else {
            arr = [n, n + bias];
            tup = (arr, n);
            v = match tup { (a, y) -> a[0] + len(a) + y };
            od(n - 1, acc + v, ev, od)
        };

mk_od(bias: int) -> Step =
    (n: int, acc: int, ev: Step, od: Step) ->
        if n <= 0 {
            acc + bias
        } else {
            arr = [n + 1, n + bias];
            v = arr[1] + len(arr);
            ev(n - 1, acc + v, ev, od)
        };

bench_indirect_tail_arena(n: int) -> int = {
    ev = mk_ev(3);
    od = mk_od(7);
    ev(n, 0, ev, od)
};

bench_theta_else_arena(n: int) -> int =
    loop i {
        while i < n;
        initial .s = 0;
        arr = [i, i + 1, i + 2];
        tup = (arr, i);
        idx = if (i mod 4) == 0 { 9 } else { 1 };
        v = match tup { (a, y) -> (a[idx] else #outOfBounds -> len(a)) + y };
        s' = s + v;
    }.s;

inner_quad(j: int, acc: int) -> int =
    if j <= 0 { acc } else { inner_quad(j - 1, (acc + j * 3) mod 1000003) };

outer_quad(i: int, n: int, acc: int) -> int =
    if i <= 0 { acc } else { outer_quad(i - 1, n, inner_quad(n, acc)) };

bench_neg_zed_quadratic(n: int) -> int = outer_quad(n, n, 0);

main() -> int =
    bench_self_tail_arena(8)
    + bench_mutual_tail_arena(8)
    + bench_indirect_tail_arena(8)
    + bench_theta_else_arena(8)
    + bench_neg_zed_quadratic(4);
"#;

fn compile_post_pe_jit(
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<SymId>), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "wave36_pmu_workloads.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err(format!(
            "Wave 36 PMU workload source had compile errors:\n{}",
            unit.render_diagnostics(DiagFormat::Plain),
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
    if c.heap.arena_live_objects() != 0 || c.heap.arena_live_bytes() != 0 {
        return Err(format!(
            "{label}: arena_live_objects() == {}, arena_live_bytes() == {}",
            c.heap.arena_live_objects(),
            c.heap.arena_live_bytes(),
        )
        .into());
    }
    Ok(())
}

fn invoke_clean(jit: &JitModule, sym: SymId, ctx: &RefCell<RtContext>, arg: &OwnedWord) -> TestRes {
    let out = jit.call_by_name_owned(sym, &mut ctx.borrow_mut(), &[arg])?;
    black_box(&out);
    ctx.borrow_mut().heap.release(out)?;
    Ok(())
}

fn check_linear_zero_alloc(rep: &ScalingReport, expect_zero: bool) -> TestRes {
    eprintln!(
        "[wave36-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    if expect_zero {
        rep.assert_bytes(BytesExpectation::ExpectZero)
            .map_err(|e| format!("{}: ExpectZero failed: {e}", rep.name))?;
    } else {
        rep.assert_bytes(BytesExpectation::MustAllocate)
            .map_err(|e| format!("{}: MustAllocate failed: {e}", rep.name))?;
    }
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
        .map_err(|e| format!("{}: Linear work check failed: {e}", rep.name))?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{}: work_ratio {:.2}x > {:.2}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

fn run_warm_arena_bench(
    name: &str,
    jit: &JitModule,
    sym: SymId,
    ctx: &RefCell<RtContext>,
    expect_zero_bytes: bool,
) -> TestRes {
    let warm_arg = OwnedWord::int(SCALE_SMALL_N as i64);
    invoke_clean(jit, sym, ctx, &warm_arg)?;
    verify_ctx_clean(name, ctx)?;
    let rep = check_scaling(
        name,
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let res = invoke_clean(jit, sym, ctx, arg);
            assert!(res.is_ok(), "{name}: {res:?}");
        },
    )?;
    verify_ctx_clean(name, ctx)?;
    check_linear_zero_alloc(&rep, expect_zero_bytes)
}

/// Runs all Wave 36 Core-0 PMU scaling benchmarks and fail-closed negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, syms) = compile_post_pe_jit(
        PMU_WORKLOAD_SRC,
        &[
            "bench_self_tail_arena",
            "bench_mutual_tail_arena",
            "bench_indirect_tail_arena",
            "bench_theta_else_arena",
            "bench_neg_zed_quadratic",
        ],
    )?;
    let stats = jit.ump_stats();
    if stats.arena_regions_lowered == 0 || stats.arena_allocs_lowered == 0 {
        return Err(format!(
            "expected RegionArena lowering in Wave 36 PMU workload, got {stats:?}"
        )
        .into());
    }

    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let ctx = RefCell::new(rt);

    run_warm_arena_bench("wave36_self_tail_arena_o1_reset", &jit, syms[0], &ctx, true)?;
    run_warm_arena_bench(
        "wave36_mutual_tail_arena_o1_reset",
        &jit,
        syms[1],
        &ctx,
        true,
    )?;
    run_warm_arena_bench(
        "wave36_indirect_tail_arena_o1_reset",
        &jit,
        syms[2],
        &ctx,
        true,
    )?;
    run_warm_arena_bench(
        "wave36_theta_else_arena_o1_reset",
        &jit,
        syms[3],
        &ctx,
        true,
    )?;

    run_fail_closed_negative_controls(&jit, syms[4], &ctx)
}

fn run_fail_closed_negative_controls(
    jit: &JitModule,
    zed_quad_sym: SymId,
    ctx: &RefCell<RtContext>,
) -> TestRes {
    // 1. Compiled Zed O(n^2) loop MUST fail 1x -> 8x scaling check.
    let zed_quad_res = check_scaling(
        "wave36_neg_zed_quadratic",
        64,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let _ = invoke_clean(jit, zed_quad_sym, ctx, arg);
        },
    );
    verify_ctx_clean("wave36_neg_zed_quadratic", ctx)?;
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
        "wave36_neg_rust_quadratic",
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
        "wave36_neg_sub_lcg",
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

    // 4. BytesExpectation polarity negative controls + invalid Zed rejection.
    let alloc_rep = check_scaling_allocating(
        "wave36_neg_expect_zero_on_alloc",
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
        "wave36_neg_must_alloc_on_zero",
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
        "wave36_neg_invalid.zed",
        "main() -> int = undefined_wave36_symbol + 1;",
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if !bad_unit.has_errors() {
        return Err("neg_invalid_zed failed: invalid Zed source compiled without errors".into());
    }
    Ok(())
}
