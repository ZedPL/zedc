//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`)
//! for Wave 34 (`Bytes` concat peeling, `Vec.set` `else #outOfBounds` in-place
//! `O(1)` heap reuse, `Record` + `Bytes` + `Vec` loop peeling, `@fuel` bounded
//! loops, and `@noalloc` / `@cryptosafe` zero-alloc scans) with
//! `ZED_RT_ASSERT_UNIQUE=1` (`unique_poison_trips() == 0`, `live_objects() == 0`)
//! and fail-closed negative controls.

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BytesExpectation, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_allocating, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, MiddleEndLevel, SyntaxMode, compile_source_with_mode};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

use super::harness::TestRes;

const SCALE_SMALL_N: usize = 512;
const SAMPLES: usize = 5;
const O1_HEAP_MAX_RATIO: f64 = 1.5;

const PMU_WORKLOAD_SRC: &str = r#"
make_vec_n(k: int) -> [int] = loop i {
  initial .xs: [int] = [];
  while i < k;
  xs' = xs.push(i + 1);
}.xs;

bench_vec_oob_inplace(n: int) -> int {
  v = loop i {
    initial .xs = make_vec_n(32);
    while i < n;
    idx = (i mod 40) - 4;
    xs' = xs.set(idx, i * 3 + 1) else #outOfBounds -> xs;
  }.xs;
  (v[0] else #outOfBounds -> 0) + (v[15] else #outOfBounds -> 0) + v.len
}

bench_bytes_peel_linear(n: int) -> int {
  b = loop i {
    initial .buf = Bytes(65, 66);
    while i < n;
    buf' = buf ++ Bytes((65 + (i mod 26)));
  }.buf;
  (b.get(0) else #outOfBounds -> 0) + (b.get(b.len() - 1) else #outOfBounds -> 0) + b.len()
}

bench_record_peel_inplace(n: int) -> int {
  fin = loop i {
    initial .st: { xs: [int], count: int } = { xs: make_vec_n(32), count: 0 };
    while i < n;
    idx = (i mod 40) - 4;
    xs1: [int] = st.xs.set(idx, i * 5 + 7) else #outOfBounds -> st.xs;
    st' = st with { xs = xs1, count = st.count + 1 };
  }.st;
  fin.count + (fin.xs[0] else #outOfBounds -> 0)
}

@fuel(8)
fueled_step(k: int, seed: int) -> int | #fuelExhausted = loop j {
  initial .acc = seed;
  while j < k;
  acc' = (acc * 17 + j + 3) mod 1000003;
}.acc;

bench_nested_fuel_linear(n: int) -> int = loop i {
  initial .tot = 0;
  while i < n;
  v = fueled_step(4, i) else #fuelExhausted -> 19;
  tot' = (tot + v) mod 1000003;
}.tot;

@noalloc
@stack(bytes: 256)
bench_noalloc_scan_zero(n: int) -> int = loop i {
  initial .h = 11;
  while i < n;
  h' = (h * 31 + i + 7) mod 1000003;
}.h;

@cryptosafe
ct_step_u8(
  bit: int[0..=1] with taint(#secret),
  a: int[0..=255] with taint(#secret),
  b: int[0..=255] with taint(#secret),
) -> int[0..=255] = if bit == 1 then a else b;

@noalloc
@stack(bytes: 256)
bench_cryptosafe_loop_zero(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  acc' = (acc + ct_step_u8(i mod 2, (i * 7) mod 256, (i * 13) mod 256)) mod 1000003;
}.acc;

inner_quad(j: int, acc: int) -> int =
  if j <= 0 { acc } else { inner_quad(j - 1, (acc + j * 3) mod 1000003) };

outer_quad(i: int, n: int, acc: int) -> int =
  if i <= 0 { acc } else { outer_quad(i - 1, n, inner_quad(n, acc)) };

bench_neg_zed_quadratic(n: int) -> int = outer_quad(n, n, 0);

main() -> int =
  bench_vec_oob_inplace(8)
  + bench_bytes_peel_linear(8)
  + bench_record_peel_inplace(8)
  + bench_nested_fuel_linear(8)
  + bench_noalloc_scan_zero(8)
  + bench_cryptosafe_loop_zero(8)
  + bench_neg_zed_quadratic(4);
"#;

fn compile_post_pe_jit(
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<SymId>), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "wave34_pmu_workloads.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err(format!(
            "Wave 34 PMU workload source had compile errors:\n{}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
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
        return Err(
            format!("in-place reuse violated: allocated {delta} objects (limit {limit})").into(),
        );
    }
    Ok(())
}

fn check_linear_report(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes_ratio: Option<f64>,
) -> TestRes {
    eprintln!(
        "[wave34-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
        .map_err(|e| format!("{}: {bytes_exp:?} failed: {e}", rep.name))?;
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
        return Err(format!("{}: heap bytes scaled {:.2}x > {:.2}x", rep.name, br, limit).into());
    }
    Ok(())
}

fn run_fresh_alloc_bench(
    name: &str,
    jit: &JitModule,
    sym: SymId,
    max_delta_allocs: Option<u64>,
    max_bytes_ratio: Option<f64>,
) -> TestRes {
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
            let res = invoke_and_check_allocs(jit, sym, &fresh_ctx, &arg, max_delta_allocs);
            assert!(res.is_ok(), "{name}: {res:?}");
            assert!(verify_ctx_clean(name, &fresh_ctx).is_ok());
        },
    )?;
    check_linear_report(
        &rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        max_bytes_ratio,
    )
}

fn run_zero_alloc_bench(
    name: &str,
    jit: &JitModule,
    sym: SymId,
    ctx: &RefCell<RtContext>,
) -> TestRes {
    let probe = OwnedWord::int(SCALE_SMALL_N as i64);
    invoke_and_check_allocs(jit, sym, ctx, &probe, Some(0))?;
    verify_ctx_clean(name, ctx)?;
    let rep = check_scaling(
        name,
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let res = invoke_and_check_allocs(jit, sym, ctx, arg, Some(0));
            assert!(res.is_ok(), "{name}: {res:?}");
        },
    )?;
    verify_ctx_clean(name, ctx)?;
    check_linear_report(&rep, BytesExpectation::ExpectZero, PREFERRED_RATIO, None)
}

/// Runs all Wave 34 Core-0 PMU scaling benchmarks and fail-closed negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, syms) = compile_post_pe_jit(
        PMU_WORKLOAD_SRC,
        &[
            "bench_vec_oob_inplace",
            "bench_bytes_peel_linear",
            "bench_record_peel_inplace",
            "bench_nested_fuel_linear",
            "bench_noalloc_scan_zero",
            "bench_cryptosafe_loop_zero",
            "bench_neg_zed_quadratic",
        ],
    )?;

    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let ctx = RefCell::new(rt);

    run_fresh_alloc_bench(
        "wave34_vec_oob_inplace_o1_heap",
        &jit,
        syms[0],
        Some(48),
        Some(O1_HEAP_MAX_RATIO),
    )?;
    run_fresh_alloc_bench(
        "wave34_bytes_peel_linear",
        &jit,
        syms[1],
        None,
        Some(PREFERRED_RATIO),
    )?;
    run_fresh_alloc_bench(
        "wave34_record_peel_inplace_o1_heap",
        &jit,
        syms[2],
        Some(64),
        Some(O1_HEAP_MAX_RATIO),
    )?;
    run_zero_alloc_bench("wave34_nested_fuel_linear_zero", &jit, syms[3], &ctx)?;
    run_zero_alloc_bench("wave34_noalloc_scan_zero", &jit, syms[4], &ctx)?;
    run_zero_alloc_bench("wave34_cryptosafe_loop_zero", &jit, syms[5], &ctx)?;

    run_work_negative_controls(&jit, syms[6], &ctx)?;
    run_alloc_and_syntax_negative_controls()
}

fn run_work_negative_controls(
    jit: &JitModule,
    zed_quad_sym: SymId,
    ctx: &RefCell<RtContext>,
) -> TestRes {
    let zed_quad_res = check_scaling(
        "wave34_neg_zed_quadratic",
        64,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let _ = invoke_and_check_allocs(jit, zed_quad_sym, ctx, arg, None);
        },
    );
    verify_ctx_clean("wave34_neg_zed_quadratic", ctx)?;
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
        "wave34_neg_rust_quadratic",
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
        "wave34_neg_sub_lcg",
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
        "wave34_neg_expect_zero_on_alloc",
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
        "wave34_neg_must_alloc_on_zero",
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

    let bad_noalloc = compile_source_with_mode(
        "wave34_neg_noalloc_violation.zed",
        "@noalloc\nbad_alloc(n: int) -> [int] = [n, n + 1];\nmain() -> int = bad_alloc(1).len;\n",
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if !bad_noalloc.has_errors() {
        return Err("neg_noalloc failed: @noalloc heap allocation compiled without errors".into());
    }
    Ok(())
}
