//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`)
//! for Wave 35 UTF-8 multi-byte slices, string interpolation, `ReadFacet` views
//! (`::u8`, `::codepoints`, `::nfc`, `::nfd`), and `byte_at`/`char_at` `else #outOfBounds`,
//! with `ZED_RT_ASSERT_UNIQUE=1` (`unique_poison_trips() == 0`, `live_objects() == 0`)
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

const SCALE_SMALL_N: usize = 256;
const SAMPLES: usize = 5;
const OLOGN_MAX_RATIO: f64 = 2.0;

const PMU_WORKLOAD_SRC: &str = r#"
build_mb_rope(k: int, unit: Utf8String, acc: Utf8String) -> Utf8String =
  if k <= 0 { acc } else { build_mb_rope(k - 1, unit, acc ++ unit) };

loop_slice_concat(n: int, acc: Utf8String, sum: int) -> int =
  if n <= 0 {
    sum + acc.len + acc.byte_len
  } else {
    pair = "a\u{00E9}\u{20AC}\u{1F600}" ++ "b\u{03A9}\u{D55C}\u{1F680}";
    sub = pair.slice(1, 5);
    nxt = acc ++ sub;
    b = sub.byte_at(n mod 12) else #outOfBounds -> 0;
    loop_slice_concat(n - 1, nxt, sum + sub.byte_len + b)
  };

bench_utf8_concat_slice_linear(n: int) -> int =
  loop_slice_concat(n, "", 0);

loop_interp_u8(n: int, base: Utf8String, sum: int) -> int =
  if n <= 0 {
    sum
  } else {
    msg = "${base.slice(0, 3)}:\u{00E9}\u{1F680}";
    bs = msg::u8;
    cps = msg::codepoints;
    b0 = bs[n mod 16] else #outOfBounds -> 0;
    loop_interp_u8(n - 1, base, sum + bs.len + cps.len + b0)
  };

bench_utf8_interp_readfacet_linear(n: int) -> int =
  loop_interp_u8(n, "x\u{03A9}\u{D55C}\u{1F600}", 0);

loop_norm_nfc_nfd(n: int, s: Utf8String, sum: int) -> int =
  if n <= 0 {
    sum
  } else {
    c = s::nfc;
    d = s::nfd;
    loop_norm_nfc_nfd(n - 1, s, sum + c.byte_len + d.byte_len)
  };

bench_utf8_norm_readfacet_linear(n: int) -> int =
  loop_norm_nfc_nfd(n, "cafe\u{0301} \u{D55C}\u{AE00} \u{1F600}", 0);

loop_byte_at_oob(n: int, s: Utf8String, sum: int) -> int =
  if n <= 0 {
    sum
  } else {
    idx = (n mod 48) - 4;
    b = s.byte_at(idx) else #outOfBounds -> 7;
    loop_byte_at_oob(n - 1, s, sum + b)
  };

bench_utf8_byte_at_oob_zero_alloc(n: int, s: Utf8String) -> int =
  loop_byte_at_oob(n, s, 0);

loop_char_at_fixed(k: int, s: Utf8String, sum: int) -> int = {
  n = s.len;
  if k <= 0 {
    sum
  } else if n <= 0 {
    sum
  } else {
    idx = (k * 37) mod n;
    ch = s.char_at(idx) else #outOfBounds -> "";
    loop_char_at_fixed(k - 1, s, sum + ch.byte_len)
  }
};

bench_utf8_make_rope(n: int) -> Utf8String =
  build_mb_rope(n, "a\u{00E9}\u{20AC}\u{1F600}", "");

bench_utf8_char_at_ologn(s: Utf8String) -> int =
  loop_char_at_fixed(64, s, 0);

inner_quad(j: int, acc: int) -> int =
  if j <= 0 { acc } else { inner_quad(j - 1, (acc + j * 3) mod 1000003) };

outer_quad(i: int, n: int, acc: int) -> int =
  if i <= 0 { acc } else { outer_quad(i - 1, n, inner_quad(n, acc)) };

bench_neg_zed_quadratic(n: int) -> int = outer_quad(n, n, 0);

main() -> int =
  bench_utf8_concat_slice_linear(4)
  + bench_utf8_interp_readfacet_linear(4)
  + bench_utf8_norm_readfacet_linear(4)
  + bench_utf8_byte_at_oob_zero_alloc(4, bench_utf8_make_rope(4))
  + bench_utf8_char_at_ologn(bench_utf8_make_rope(8))
  + bench_neg_zed_quadratic(4);
"#;

fn compile_post_pe_jit(
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<SymId>), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "wave35_pmu_workloads.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err(format!(
            "Wave 35 PMU workload source had compile errors:\n{}",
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

fn invoke_owned_args(
    jit: &JitModule,
    sym: SymId,
    ctx: &RefCell<RtContext>,
    args: &[&OwnedWord],
) -> TestRes {
    let out = jit.call_by_name_owned(sym, &mut ctx.borrow_mut(), args)?;
    black_box(&out);
    ctx.borrow_mut().heap.release(out)?;
    Ok(())
}

fn check_linear_alloc_report(rep: &ScalingReport, max_work: f64) -> TestRes {
    eprintln!(
        "[wave35-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
        && br > HARD_LIMIT_RATIO
    {
        return Err(format!(
            "{}: heap bytes ratio {:.2}x > {:.2}x",
            rep.name, br, HARD_LIMIT_RATIO
        )
        .into());
    }
    Ok(())
}

fn run_one_fresh_linear_bench(name: &str, jit: &JitModule, sym: SymId, small_n: usize) -> TestRes {
    let rep = check_scaling_fresh(
        name,
        small_n,
        SAMPLES,
        |n| {
            let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
            rt.heap.set_assert_unique_poison(true);
            (RefCell::new(rt), OwnedWord::int(n as i64))
        },
        |(fresh_ctx, arg)| {
            let res = invoke_owned_args(jit, sym, &fresh_ctx, &[&arg]);
            assert!(res.is_ok(), "{name}: {res:?}");
            assert!(verify_ctx_clean(name, &fresh_ctx).is_ok());
        },
    )?;
    check_linear_alloc_report(&rep, PREFERRED_RATIO)
}

fn run_byte_at_zero_alloc_bench(jit: &JitModule, make_sym: SymId, byte_sym: SymId) -> TestRes {
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let seed_n = OwnedWord::int(8);
    let rope = jit.call_by_name_owned(make_sym, &mut rt, &[&seed_n])?;
    let ctx = RefCell::new(rt);
    let rep = check_scaling(
        "wave35_utf8_byte_at_oob_zero_alloc",
        SCALE_SMALL_N * 2,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let res = invoke_owned_args(jit, byte_sym, &ctx, &[arg, &rope]);
            assert!(res.is_ok(), "wave35_utf8_byte_at_oob_zero_alloc: {res:?}");
        },
    )?;
    ctx.borrow_mut().heap.release(rope)?;
    verify_ctx_clean("wave35_utf8_byte_at_oob_zero_alloc", &ctx)?;
    eprintln!(
        "[wave35-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
        .map_err(|e| format!("{}: Linear work failed: {e}", rep.name))?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{}: work_ratio {:.2}x > {:.2}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

fn run_char_at_ologn_bench(jit: &JitModule, make_sym: SymId, char_sym: SymId) -> TestRes {
    let rep = check_scaling_fresh(
        "wave35_utf8_char_at_ologn",
        128,
        SAMPLES,
        |n| {
            let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
            rt.heap.set_assert_unique_poison(true);
            let arg = OwnedWord::int(n as i64);
            let rope = jit.call_by_name_owned(make_sym, &mut rt, &[&arg]).ok();
            (RefCell::new(rt), rope)
        },
        |(fresh_ctx, rope)| {
            assert!(
                rope.is_some(),
                "wave35_utf8_char_at_ologn rope setup failed"
            );
            if let Some(rope_word) = rope {
                let res = invoke_owned_args(jit, char_sym, &fresh_ctx, &[&rope_word]);
                assert!(res.is_ok(), "wave35_utf8_char_at_ologn: {res:?}");
                let rel = fresh_ctx.borrow_mut().heap.release(rope_word);
                assert!(rel.is_ok(), "wave35_utf8_char_at_ologn release: {rel:?}");
            }
            assert!(verify_ctx_clean("wave35_utf8_char_at_ologn", &fresh_ctx).is_ok());
        },
    )?;
    eprintln!(
        "[wave35-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    if rep.work_ratio > OLOGN_MAX_RATIO {
        return Err(format!(
            "{}: O(log n) work_ratio {:.2}x > {:.2}x",
            rep.name, rep.work_ratio, OLOGN_MAX_RATIO
        )
        .into());
    }
    Ok(())
}

/// Runs all Wave 35 Core-0 PMU scaling benchmarks and fail-closed negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, syms) = compile_post_pe_jit(
        PMU_WORKLOAD_SRC,
        &[
            "bench_utf8_concat_slice_linear",
            "bench_utf8_interp_readfacet_linear",
            "bench_utf8_norm_readfacet_linear",
            "bench_utf8_byte_at_oob_zero_alloc",
            "bench_utf8_make_rope",
            "bench_utf8_char_at_ologn",
            "bench_neg_zed_quadratic",
        ],
    )?;

    run_one_fresh_linear_bench(
        "wave35_utf8_concat_slice_linear",
        &jit,
        syms[0],
        SCALE_SMALL_N,
    )?;
    run_one_fresh_linear_bench(
        "wave35_utf8_interp_readfacet_linear",
        &jit,
        syms[1],
        SCALE_SMALL_N,
    )?;
    run_one_fresh_linear_bench(
        "wave35_utf8_norm_readfacet_linear",
        &jit,
        syms[2],
        SCALE_SMALL_N / 2,
    )?;
    run_byte_at_zero_alloc_bench(&jit, syms[4], syms[3])?;
    run_char_at_ologn_bench(&jit, syms[4], syms[5])?;

    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let ctx = RefCell::new(rt);
    run_work_negative_controls(&jit, syms[6], &ctx)?;
    run_alloc_and_syntax_negative_controls()
}

fn run_work_negative_controls(
    jit: &JitModule,
    zed_quad_sym: SymId,
    ctx: &RefCell<RtContext>,
) -> TestRes {
    let zed_quad_res = check_scaling(
        "wave35_neg_zed_quadratic",
        64,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let _ = invoke_owned_args(jit, zed_quad_sym, ctx, &[arg]);
        },
    );
    verify_ctx_clean("wave35_neg_zed_quadratic", ctx)?;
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
        "wave35_neg_rust_quadratic",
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
        "wave35_neg_sub_lcg",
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
        "wave35_neg_expect_zero_on_alloc",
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
        "wave35_neg_must_alloc_on_zero",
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
        "wave35_neg_invalid.zed",
        "main() -> int = undefined_wave35_symbol + 1;",
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if !bad_unit.has_errors() {
        return Err("neg_invalid_zed failed: invalid Zed source compiled without errors".into());
    }
    Ok(())
}
