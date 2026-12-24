//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`)
//! for Wave 32 (`@fuel(n)` counted `Theta` loops, `@cryptosafe` constant-time scan,
//! `@noalloc`/`@stack` O(1) kernel, and fueled refcounted `else #fuelExhausted`
//! recovery via `check_scaling_fresh` + `call_func_owned` + `compile_with_fuel`),
//! plus fail-closed negative controls (Zed & Rust `O(n^2)` rejection, LCG sublinear
//! rejection, `BytesExpectation` polarity checks, and static-checker rejection of
//! `@noalloc` heap alloc, `@cryptosafe` secret branch/div, and `@fuel` SCC mismatch).

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, MiddleEndLevel, SyntaxMode, compile_source_with_mode};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

use super::harness::{TestRes, compile_jit_with_fuel_map, extract_fuel_by_name};

const SAMPLES: usize = 5;
const O1_MAX_WORK_RATIO: f64 = 1.5;

const PMU_WORKLOAD_SRC: &str = r#"
@noalloc
@stack(bytes: 128)
bench_o1_noalloc_ct_select(n: int) -> int {
  bit = n mod 2;
  hi = (n * 7 + 13) mod 256;
  lo = (n * 11 + 29) mod 256;
  sel = if bit == 1 then hi else lo;
  (sel + 90) mod 256
}

@fuel(65536)
@noalloc
@stack(bytes: 256)
fueled_theta_accum(n: int) -> int | #fuelExhausted = loop i {
  initial .acc = 0;
  while i < n;
  acc' = (acc + i * 3 + 1) mod 1048576;
}.acc;

@noalloc
@stack(bytes: 256)
bench_linear_zero_fuel_theta(n: int) -> int =
  fueled_theta_accum(n) else #fuelExhausted -> -1;

@cryptosafe
@noalloc
@stack(bytes: 128)
ct_mix_byte(
  bit: int[0..=1] with taint(#secret),
  a: int[0..=255] with taint(#secret),
  b: int[0..=255] with taint(#secret),
) -> int[0..=255] = if bit == 1 then a else b;

@noalloc
@stack(bytes: 256)
bench_linear_zero_cryptosafe_scan(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  bit = if i mod 2 == 0 then 1 else 0;
  hi = (i * 3 + 5) mod 256;
  lo = (i * 5 + 11) mod 256;
  acc' = (acc + ct_mix_byte(bit, hi, lo)) mod 1048576;
}.acc;

@fuel(4)
try_step_push(k: int, xs: [int]) -> [int] | #fuelExhausted =
  if k <= 0 {
    xs
  } else {
    try_step_push(k - 1, xs.push(k * 7 + 1))
  };

bench_linear_alloc_fuel_rc_recovery(n: int) -> int {
  seed: [int] = [];
  out = loop i {
    initial .xs, .rec = (seed, 0);
    while i < n;
    xs1 = xs.push(i * 3 + 1);
    probe = if i mod 32 == 0 {
      (try_step_push(6, [i]) else #fuelExhausted -> []).len
    } else {
      0
    };
    xs' = xs1;
    rec' = rec + (if i mod 32 == 0 then 1 + probe else 0);
  };
  h = out.xs[0] else #outOfBounds -> 0;
  h + out.xs.len + out.rec
}

inner_quad(j: int, acc: int) -> int =
  if j <= 0 { acc } else { inner_quad(j - 1, (acc + j * 3) mod 1000003) };

outer_quad(i: int, n: int, acc: int) -> int =
  if i <= 0 { acc } else { outer_quad(i - 1, n, inner_quad(n, acc)) };

bench_neg_zed_quadratic(n: int) -> int = outer_quad(n, n, 0);

main() -> int =
  bench_o1_noalloc_ct_select(7)
  + bench_linear_zero_fuel_theta(16)
  + bench_linear_zero_cryptosafe_scan(16)
  + bench_linear_alloc_fuel_rc_recovery(16)
  + bench_neg_zed_quadratic(4);
"#;

fn compile_post_pe_jit_with_fuel(
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<FuncId>), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "wave32_pmu_workloads.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err(format!(
            "Wave 32 PMU workload source had compile errors:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        )
        .into());
    }
    let fuel_by_name = extract_fuel_by_name(&unit)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let mut fids = Vec::with_capacity(names.len());
    for &name in names {
        let sym = unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`"))?;
        let fid = res
            .residual_module
            .funcs
            .iter_enumerated()
            .find_map(|(id, f)| if f.name == sym { Some(id) } else { None })
            .ok_or_else(|| format!("missing FuncId for `{name}` in residual_module.funcs"))?;
        fids.push(fid);
    }
    let jit = compile_jit_with_fuel_map(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
        &fuel_by_name,
    )?;
    Ok((jit, fids))
}

fn call_i64_func(jit: &JitModule, fid: FuncId, rt: &mut RtContext, arg: &OwnedWord) -> TestRes {
    let out = jit.call_func_owned(fid, rt, &[arg])?;
    black_box(&out);
    rt.heap.release(out)?;
    Ok(())
}

fn verify_ctx_clean(label: &str, rt: &RtContext) -> TestRes {
    if rt.heap.unique_poison_trips() != 0 {
        return Err(format!(
            "{label}: ZED_RT_ASSERT_UNIQUE tripped {} times",
            rt.heap.unique_poison_trips()
        )
        .into());
    }
    if rt.heap.live_objects() != 0 {
        return Err(format!("{label}: live_objects() == {}", rt.heap.live_objects()).into());
    }
    Ok(())
}

fn log_and_assert_pmu(
    rep: &ScalingReport,
    bytes: BytesExpectation,
    work_expect: Option<WorkExpectation>,
    max_work: f64,
    max_bytes: Option<f64>,
) -> TestRes {
    eprintln!(
        "[wave32-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes)
        .map_err(|e| format!("{}: bytes expectation failed: {e}", rep.name))?;
    if let Some(we) = work_expect {
        rep.assert_work(we)
            .map_err(|e| format!("{}: work expectation failed: {e}", rep.name))?;
    }
    if rep.work_ratio > max_work {
        return Err(format!(
            "{}: work_ratio {:.2}x > {:.2}x",
            rep.name, rep.work_ratio, max_work
        )
        .into());
    }
    if let (Some(limit), Some(br)) = (max_bytes, rep.bytes_ratio)
        && br > limit
    {
        return Err(format!("{}: bytes_ratio {br:.2}x > {limit:.2}x", rep.name).into());
    }
    Ok(())
}

/// Runs all Wave 32 Core-0 PMU scaling benchmarks and fail-closed negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, fids) = compile_post_pe_jit_with_fuel(
        PMU_WORKLOAD_SRC,
        &[
            "bench_o1_noalloc_ct_select",
            "bench_linear_zero_fuel_theta",
            "bench_linear_zero_cryptosafe_scan",
            "bench_linear_alloc_fuel_rc_recovery",
            "bench_neg_zed_quadratic",
        ],
    )?;

    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let ctx = RefCell::new(rt);

    // 1. O(1) @noalloc @stack(bytes: 128) constant-time select (<= 1.5x, ExpectZero).
    let rep_o1 = check_scaling(
        "wave32_o1_noalloc_ct_select",
        512,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let r = call_i64_func(&jit, fids[0], &mut ctx.borrow_mut(), arg);
            assert!(r.is_ok(), "o1 call failed: {r:?}");
        },
    )?;
    verify_ctx_clean("wave32_o1_noalloc_ct_select", &ctx.borrow())?;
    log_and_assert_pmu(
        &rep_o1,
        BytesExpectation::ExpectZero,
        None,
        O1_MAX_WORK_RATIO,
        Some(1.0),
    )?;

    // 2. O(n) @fuel(65536) @noalloc counted Theta loop (<= 9.0x, ExpectZero).
    let rep_fuel = check_scaling(
        "wave32_linear_zero_fuel_theta",
        1_024,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let r = call_i64_func(&jit, fids[1], &mut ctx.borrow_mut(), arg);
            assert!(r.is_ok(), "fuel theta call failed: {r:?}");
        },
    )?;
    verify_ctx_clean("wave32_linear_zero_fuel_theta", &ctx.borrow())?;
    log_and_assert_pmu(
        &rep_fuel,
        BytesExpectation::ExpectZero,
        Some(WorkExpectation::Linear { min_ratio: 4.0 }),
        PREFERRED_RATIO,
        Some(1.0),
    )?;

    // 3. O(n) @cryptosafe constant-time scan loop (<= 9.0x, ExpectZero).
    let rep_ct = check_scaling(
        "wave32_linear_zero_cryptosafe_scan",
        1_024,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let r = call_i64_func(&jit, fids[2], &mut ctx.borrow_mut(), arg);
            assert!(r.is_ok(), "cryptosafe scan call failed: {r:?}");
        },
    )?;
    verify_ctx_clean("wave32_linear_zero_cryptosafe_scan", &ctx.borrow())?;
    log_and_assert_pmu(
        &rep_ct,
        BytesExpectation::ExpectZero,
        Some(WorkExpectation::Linear { min_ratio: 4.0 }),
        PREFERRED_RATIO,
        Some(1.0),
    )?;

    // 4. O(n) allocating fueled RC recovery via check_scaling_fresh (n_small = 256 >= 128).
    let rep_rc = check_scaling_fresh(
        "wave32_linear_alloc_fuel_rc_recovery",
        256,
        SAMPLES,
        |n| {
            let mut fresh = RtContext::new(DEFAULT_STACK_LIMIT);
            fresh.heap.set_assert_unique_poison(true);
            (fresh, OwnedWord::int(n as i64))
        },
        |(mut fresh, arg)| {
            let r = call_i64_func(&jit, fids[3], &mut fresh, &arg);
            assert!(r.is_ok(), "fuel rc recovery failed: {r:?}");
            let clean = verify_ctx_clean("wave32_linear_alloc_fuel_rc_recovery", &fresh);
            assert!(clean.is_ok(), "{clean:?}");
        },
    )?;
    log_and_assert_pmu(
        &rep_rc,
        BytesExpectation::MustAllocate,
        Some(WorkExpectation::Linear { min_ratio: 4.0 }),
        PREFERRED_RATIO,
        Some(10.5),
    )?;

    run_fail_closed_negative_controls(&jit, fids[4], &ctx)
}

fn run_fail_closed_negative_controls(
    jit: &JitModule,
    zed_quad_fid: FuncId,
    ctx: &RefCell<RtContext>,
) -> TestRes {
    run_work_negative_controls(jit, zed_quad_fid, ctx)?;
    run_alloc_and_static_negative_controls()
}

fn run_work_negative_controls(
    jit: &JitModule,
    zed_quad_fid: FuncId,
    ctx: &RefCell<RtContext>,
) -> TestRes {
    // 1. Compiled Zed O(n^2) loop MUST fail 1x -> 8x check.
    let zed_quad_res = check_scaling(
        "wave32_neg_zed_quadratic",
        64,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let _ = call_i64_func(jit, zed_quad_fid, &mut ctx.borrow_mut(), arg);
        },
    );
    verify_ctx_clean("wave32_neg_zed_quadratic", &ctx.borrow())?;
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
        "wave32_neg_rust_quadratic",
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
    if !matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })) {
        return Err(format!("neg_rust_quad expected WorkLimitExceeded, got {quad_res:?}").into());
    }

    // 3. Constant-work LCG negative control must fail WorkExpectation::Linear(3.0).
    let sub_rep = check_scaling(
        "wave32_neg_sub_lcg",
        512,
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
        "wave32_neg_expect_zero_on_alloc",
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
        "wave32_neg_must_alloc_on_zero",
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

    // 5. Static fail-closed rejection controls for @noalloc, @cryptosafe, and @fuel SCC mismatch.
    let reject_cases = [
        (
            "neg_noalloc_heap_alloc.zed",
            "@noalloc\nbad_alloc(x: int) -> [int] = [x, x + 1];\n",
        ),
        (
            "neg_cryptosafe_secret_div.zed",
            concat!(
                "@cryptosafe\n",
                "bad_div(a: int[1..=255] with taint(#secret), ",
                "b: int[1..=255] with taint(#secret)) -> int[0..=255] = a div b;\n",
            ),
        ),
        (
            "neg_fuel_scc_mismatch.zed",
            concat!(
                "@fuel(4)\np(n: int) -> int | #fuelExhausted = ",
                "if n <= 0 { 1 } else { q(n - 1) };\n",
                "@fuel(8)\nq(n: int) -> int | #fuelExhausted = ",
                "if n <= 0 { 2 } else { p(n - 1) };\n",
            ),
        ),
    ];
    for (file, src) in reject_cases {
        let u = compile_source_with_mode(
            file,
            src,
            CompileConfig::at(MiddleEndLevel::Release),
            SyntaxMode::DotAssign,
        )?;
        if !u.has_errors() {
            return Err(format!("{file} unexpectedly compiled without errors").into());
        }
    }
    Ok(())
}
