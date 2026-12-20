//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks (`ExpectZero` on fused
//! range/where/whereMap/fold + const `BiMap.inv` loop, `MustAllocate` on BigInt
//! `+/-2^128` boundary loop + Unicode `::nfc`/`::nfkd` loop) and fail-closed
//! negative controls (`O(N^2)` quadratic work + unexpected heap allocation).

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, MiddleEndLevel, SyntaxMode, compile_source_with_mode};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

use super::harness::TestRes;

const SRC_PMU_ZERO_ALLOC: &str = r#"
OPS = { #add <-> 1, #sub <-> 2, #mul <-> 3, #div <-> 4 };

bench_fused_range_bimap(n: int[0..=200000]) -> int {
  r_sum = (0..<n)
    .where(x -> x mod 5 != 0)
    .whereMap(x -> { y = (x * 3 + 7) mod 1000003; if y mod 2 == 0 { y / 2 } else { #none } })
    .fold(0, (acc, v) -> acc + v);
  b_sum = loop i {
    initial .acc = 0;
    while i < n;
    op = match i mod 4 { 0 -> #add, 1 -> #sub, 2 -> #mul, _ -> #div };
    code = OPS[op];
    back = OPS.inv[code];
    inc = match back { #add -> 1, #sub -> 2, #mul -> 3, #div -> 4 };
    acc' = acc + code + inc;
  }.acc;
  r_sum + b_sum
}

main() -> int = bench_fused_range_bimap(16);
"#;

const SRC_PMU_ALLOC_AND_NEG: &str = r#"
bench_bigint_unicode_alloc(n: int[0..=50000]) -> int {
  base = 340282366920938463463374607431768211456;
  raw = "cafe\u{0301} \u{FB01}le";
  loop i {
    initial .acc = 0;
    while i < n;
    big = base + i * 17;
    back = big - base;
    nfc_len = raw::nfc.byte_len;
    nfkd_len = raw::nfkd.byte_len;
    acc' = (acc + back + nfc_len + nfkd_len) mod 1000003;
  }.acc
}

neg_quadratic(n: int[0..=20000]) -> int = loop i {
  initial .acc = 0;
  while i < n;
  inner = loop j {
    initial .s = 0;
    while j < n;
    s' = s + ((i + j) mod 7);
  }.s;
  acc' = acc + inner;
}.acc;

main() -> int = bench_bigint_unicode_alloc(8) + neg_quadratic(4);
"#;

fn compile_pmu_module(
    name: &str,
    src: &str,
) -> Result<(JitModule, zed_intern::Interner), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        name,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "PMU compile errors in {name}:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    Ok((jit, unit.interner))
}

fn lookup_fn(
    jit: &JitModule,
    interner: &zed_intern::Interner,
    name: &str,
) -> Result<FuncId, Box<dyn Error>> {
    let sym = interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    jit.func_by_name(sym)
        .ok_or_else(|| format!("missing compiled fn `{name}`").into())
}

fn call_i64_checked(jit: &JitModule, f: FuncId, ctx: &mut RtContext, arg: &OwnedWord) -> i64 {
    jit.call_func_owned(f, ctx, &[arg])
        .map(|out| {
            let v = out.as_int().unwrap_or(0);
            let _ = ctx.heap.release(out);
            v
        })
        .unwrap_or(0)
}

fn log_and_assert_linear(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    eprintln!(
        "[WAVE16 PMU 1x->8x] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(
        rep.work_ratio <= max_work,
        "{}: work ratio {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{}: bytes ratio {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn assert_negative_controls(
    jit_a: &JitModule,
    f_quad: FuncId,
    ctx: &mut RtContext,
    r_alloc: &ScalingReport,
) {
    let small_q = 32usize;
    let arg_qs = OwnedWord::int(small_q as i64);
    let arg_ql = OwnedWord::int((small_q * 8) as i64);
    let res_quad = check_scaling(
        "wave16_neg_quadratic",
        small_q,
        3,
        |n| n,
        |&n| {
            let arg = if n == small_q { &arg_qs } else { &arg_ql };
            black_box(call_i64_checked(jit_a, f_quad, ctx, arg));
        },
    );
    eprintln!("[WAVE16 NEG_QUAD] fail-closed result: {res_quad:?}");
    assert!(matches!(
        res_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let res_alloc = r_alloc.assert_bytes(BytesExpectation::ExpectZero);
    eprintln!("[WAVE16 NEG_ALLOC] fail-closed result: {res_alloc:?}");
    assert!(matches!(
        res_alloc,
        Err(BenchError::UnexpectedAllocation { .. })
    ));
}

/// Runs Core-0 Hardware-PMU `1x -> 8x` scaling (`ExpectZero` + `MustAllocate`)
/// and fail-closed negative controls (quadratic work + unexpected allocation).
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit_z, int_z) = compile_pmu_module("w16_pmu_zero.zed", SRC_PMU_ZERO_ALLOC)?;
    let (jit_a, int_a) = compile_pmu_module("w16_pmu_alloc.zed", SRC_PMU_ALLOC_AND_NEG)?;
    let f_zero = lookup_fn(&jit_z, &int_z, "bench_fused_range_bimap")?;
    let f_alloc = lookup_fn(&jit_a, &int_a, "bench_bigint_unicode_alloc")?;
    let f_quad = lookup_fn(&jit_a, &int_a, "neg_quadratic")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    ctx.heap.set_assert_unique_poison(true);

    // 1. ExpectZero: fused (0..<n).where.whereMap.fold + const BiMap.inv loop.
    let small_z = 512usize;
    let arg_zs = OwnedWord::int(small_z as i64);
    let arg_zl = OwnedWord::int((small_z * 8) as i64);
    let _ = black_box(call_i64_checked(&jit_z, f_zero, &mut ctx, &arg_zs));
    let r_zero = check_scaling(
        "wave16_fused_range_bimap_zero_alloc",
        small_z,
        5,
        |n| n,
        |&n| {
            let arg = if n == small_z { &arg_zs } else { &arg_zl };
            black_box(call_i64_checked(&jit_z, f_zero, &mut ctx, arg));
        },
    )?;
    log_and_assert_linear(&r_zero, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0)?;

    // 2. MustAllocate: BigInt +/-2^128 boundary + Unicode ::nfc/::nfkd linear loop.
    let small_a = 128usize;
    let arg_as = OwnedWord::int(small_a as i64);
    let arg_al = OwnedWord::int((small_a * 8) as i64);
    let _ = black_box(call_i64_checked(&jit_a, f_alloc, &mut ctx, &arg_as));
    let r_alloc = check_scaling_allocating(
        "wave16_bigint_unicode_linear_alloc",
        small_a,
        5,
        |n| n,
        |&n| {
            let arg = if n == small_a { &arg_as } else { &arg_al };
            black_box(call_i64_checked(&jit_a, f_alloc, &mut ctx, arg));
        },
    )?;
    log_and_assert_linear(
        &r_alloc,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    // 3 & 4. Fail-closed negative controls (O(N^2) work + unexpected heap alloc).
    assert_negative_controls(&jit_a, f_quad, &mut ctx, &r_alloc);

    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
