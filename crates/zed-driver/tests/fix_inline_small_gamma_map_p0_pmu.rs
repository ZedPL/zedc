//! P0 regression, 4-way `< 1 MB` stripped ELF parity, and Core-0 hardware-PMU
//! `1x -> 8x` scaling test for `inline_small_helpers` preserving prelude fast-math
//! intrinsics (`log`, `exp`, `sin`, `cos`, `sqrt`) across constant (`SCALE_F64`)
//! and dynamic maps with multi-level `Gamma` control flow.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, build_aot,
    compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

/// Exact P0 repro: `SCALE_F64` constant map live across `log(v)` in `log10_safe`,
/// plus `exp_of(97.0) == 1` and `nice_number` on `[97.0, 0.31, 25.0, 0.1] == 10000520010`.
const SCALE_F64_NICE_NUMBER_SRC: &str = r#"
SCALE_F64 = {#scaleEps -> 1.0e-12, #ln10 -> 2.302585092994046};

local f64_floor_int(x: f64) -> int {
  neg = x < 0.0;
  mag = if neg { 0.0 - x } else { x };
  top = loop step {
    initial .p = 1.0;
    initial .k = 0;
    initial .b = 1;
    while step < 54 && p * 2.0 <= mag;
    p' = p * 2.0;
    k' = k + 1;
    b' = b * 2;
  };
  res = loop step {
    initial rem = mag;
    initial p = top.p;
    initial .acc = 0;
    initial bit = top.b;
    while step <= top.k;
    take = rem >= p;
    rem' = if take { rem - p } else { rem };
    acc' = if take { acc + bit } else { acc };
    p' = p * 0.5;
    bit' = bit / 2;
  };
  if neg {
    if f64(res.acc) == mag { 0 - res.acc } else { 0 - res.acc - 1 }
  } else {
    res.acc
  }
}

local pow10_int(e: int) -> f64 {
  neg = e < 0;
  n = if neg { 0 - e } else { e };
  p = loop i {
    initial acc = 1.0;
    while i < n;
    acc' = acc * 10.0;
    acc'
  };
  if neg { 1.0 / p } else { p }
}

local log10_safe(x: f64) -> f64 {
  eps = SCALE_F64[#scaleEps];
  v = if x <= eps { eps } else { x };
  log(v) / SCALE_F64[#ln10]
}

exp_of(r: f64) -> int = f64_floor_int(log10_safe(r));

local nice_number(r: f64, rnd: bool) -> f64 {
  e = exp_of(r);
  p = pow10_int(e);
  f = r / p;
  nf = if rnd {
    if f < 1.5 { 1.0 } else if f < 3.0 { 2.0 } else if f < 7.0 { 5.0 } else { 10.0 }
  } else {
    if f <= 1.0 { 1.0 } else if f <= 2.0 { 2.0 } else if f <= 5.0 { 5.0 } else { 10.0 }
  };
  nf * p
}

local round_scaled(v: f64, mult: f64) -> int = f64_floor_int(v * mult + 0.5);

bench_scale_log10(n: int) -> int = loop i {
  initial acc = 0;
  while i < n;
  x = f64(i - (i / 97) * 97 + 1);
  acc' = acc + exp_of(x);
  acc'
};

main() -> int {
  e97 = exp_of(97.0);
  n0 = round_scaled(nice_number(97.0, false), 1.0);
  n1 = round_scaled(nice_number(0.31, false), 10.0);
  n2 = round_scaled(nice_number(25.0, true), 1.0);
  n3 = round_scaled(nice_number(0.1, true), 100.0);
  packed = n0 * 100000000 + n1 * 100000 + n2 * 1000 + n3;
  if e97 == 1 { packed } else { 0 - e97 }
}
"#;

/// Dynamic (non-constant) map live across BOTH `log(v)` and a custom 3-level `Gamma`
/// helper that IS inlined by `inline_small_helpers`.
const DYNAMIC_MAP_MULTI_GAMMA_SRC: &str = r#"
local custom_3gamma(x: f64) -> f64 =
  if x != x { x }
  else if x < 0.0 { 0.0 - x }
  else if x == 0.0 { 1.0 }
  else { x * 2.0 + 3.0 };

local dyn_log10(x: f64) -> f64 {
  d = if x > 100000.0 { 1.0 } else { 2.302585092994046 };
  m = {#scaleEps -> 1.0e-12, #ln10 -> d};
  eps = m[#scaleEps];
  v = if x <= eps { eps } else { x };
  log(v) / m[#ln10]
}

local dyn_custom(x: f64) -> f64 {
  d = if x > 100000.0 { 1.0 } else { 2.0 };
  m = {#scaleEps -> 1.0e-12, #div -> d};
  eps = m[#scaleEps];
  v = if x <= eps { eps } else { x };
  custom_3gamma(v) / m[#div]
}

local wrap_dyn_log(x: f64) -> f64 = dyn_log10(x) + 0.0;
local wrap_dyn_custom(x: f64) -> f64 = dyn_custom(x) + 0.0;

main() -> int {
  tot = loop i {
    initial acc = 0.0;
    while i < 4;
    x = if i == 0 { 97.0 } else if i == 1 { 10.0 } else if i == 2 { 100.0 } else { 1000.0 };
    acc' = acc + wrap_dyn_log(x) + wrap_dyn_custom(x);
    acc'
  };
  int(tot * 100.0) else #notFinite -> 0
}
"#;

/// Non-inlined `(f64) -> f64` wrappers around ALL 5 prelude fast-math intrinsics
/// (`log`, `exp`, `sin`, `cos`, `sqrt`), verifying none are hijacked by `math_fast`.
const ALL_FIVE_FAST_MATH_WRAPPERS_SRC: &str = r#"
local w_log(x: f64) -> f64 {
  a = if x < 0.1 { 0.1 } else { x };
  b = if a > 1000.0 { 1000.0 } else { a };
  log(b) / 2.302585092994046
}

local w_exp(x: f64) -> f64 {
  a = if x < -10.0 { -10.0 } else { x };
  b = if a > 10.0 { 10.0 } else { a };
  c = if b == 999.0 { 4.0 } else { b };
  exp(c) * 2.0
}

local w_sin(x: f64) -> f64 {
  a = if x < -100.0 { -100.0 } else { x };
  b = if a > 100.0 { 100.0 } else { a };
  c = if b == 999.0 { 4.0 } else { b };
  d = if c == -999.0 { 5.0 } else { c };
  e = if d == 888.0 { 6.0 } else { d };
  sin(e) + 10.0
}

local w_cos(x: f64) -> f64 {
  a = if x < -100.0 { -100.0 } else { x };
  b = if a > 100.0 { 100.0 } else { a };
  c = if b == 999.0 { 4.0 } else { b };
  d = if c == -999.0 { 5.0 } else { c };
  e = if d == 888.0 { 6.0 } else { d };
  cos(e) + 20.0
}

local w_sqrt(x: f64) -> f64 {
  a = if x < 0.0 { 0.0 } else { x };
  b = if a > 10000.0 { 10000.0 } else { a };
  sqrt(b) + 5.0
}

local call_all(x: f64) -> f64 =
  (w_log(x) + 0.0) + (w_exp(x * 0.1) + 0.0) + (w_sin(x) + 0.0)
    + (w_cos(x) + 0.0) + (w_sqrt(x) + 0.0);

main() -> int {
  tot = loop i {
    initial acc = 0.0;
    while i < 3;
    x = f64(i + 1) * 4.0;
    acc' = acc + call_all(x);
    acc'
  };
  int(tot * 100.0) else #notFinite -> 0
}
"#;

fn run_cfg(use_residual: bool, opt_level: OptLevel, enable_proof_opts: bool) -> RunConfig {
    RunConfig {
        use_residual,
        opt_level,
        enable_proof_opts,
        ..RunConfig::default()
    }
}

fn verify_case_4way(name: &str, src: &str, expected_exact: Option<&str>) -> TestRes {
    let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
    let mut expected: Option<String> = expected_exact.map(str::to_owned);
    for cfg in [
        run_cfg(false, OptLevel::Fast, false),
        run_cfg(true, OptLevel::Fast, false),
        run_cfg(false, OptLevel::Speed, true),
        run_cfg(true, OptLevel::Speed, true),
    ] {
        let out = run_jit(&unit, &cfg, None)?;
        assert_eq!(out.live_objects, 0, "{name} leaked under {cfg:?}");
        if let Some(exp) = &expected {
            assert_eq!(&out.canonical, exp, "{name} mismatch under {cfg:?}");
        } else {
            expected = Some(out.canonical);
        }
    }

    let diff = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
    let exp = expected.as_deref().unwrap_or("");
    assert_eq!(
        [
            diff.kernel_canonical.as_str(),
            diff.jit_pre_pe_canonical.as_str(),
            diff.jit_post_pe_canonical.as_str(),
            diff.aot_canonical.as_str(),
        ],
        [exp; 4]
    );
    assert!(diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let elf_p = std::env::temp_dir().join(format!("zed_{name}_{}.bin", std::process::id()));
    let _ = fs::remove_file(&elf_p);
    let mut bcfg = BuildConfig::new(elf_p.clone());
    bcfg.strip = true;
    let _ = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&elf_p)?;
    let _ = fs::remove_file(&elf_p);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty());
    eprintln!(
        "[p0_4way] {name} canonical={} stripped_elf={} B debug_bytes={} live_objects=0",
        diff.aot_canonical, audit.total_bytes, audit.debug_bytes
    );
    Ok(())
}

#[test]
fn p0_scale_f64_exp_of_and_nice_number_4way_parity() -> TestRes {
    verify_case_4way(
        "p0_scale_f64_nice_number",
        SCALE_F64_NICE_NUMBER_SRC,
        Some("int:10000520010"),
    )
}

#[test]
fn p0_dynamic_map_multi_gamma_4way_parity() -> TestRes {
    verify_case_4way("p0_dyn_map_multi_gamma", DYNAMIC_MAP_MULTI_GAMMA_SRC, None)
}

#[test]
fn p0_all_five_prelude_fast_math_wrappers_4way_parity() -> TestRes {
    verify_case_4way(
        "p0_all_five_fast_math_wrappers",
        ALL_FIVE_FAST_MATH_WRAPPERS_SRC,
        None,
    )
}

#[test]
fn p0_scale_log10_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let unit = compile_source_with_mode(
        "p0_scale_log10_pmu",
        SCALE_F64_NICE_NUMBER_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
    let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| unit.interner.resolve(f.name) == Some("bench_scale_log10"))
        .map(|(id, _)| id)
        .ok_or("missing bench_scale_log10")?;

    let mut ctx = RtContext::default();
    let rep = check_scaling(
        "bench_scale_log10",
        64,
        512,
        |n| n,
        |&n| {
            let arg = OwnedWord::int(i64::try_from(n).unwrap_or(64));
            if let Ok(out) = jit.call_func_owned(fid, &mut ctx, &[&arg]) {
                let _ = (
                    black_box(out.as_ref(&ctx.heap).is_ok()),
                    ctx.heap.release(out),
                );
            }
            let _ = ctx.heap.release(arg);
        },
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    eprintln!(
        "[p0_pmu] {} {:?} {:.2}x ({}->{}) b={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_ratio
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 2.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} {:.2}x",
        rep.name,
        rep.work_ratio
    );

    let neg_super = check_scaling(
        "p0_neg_super",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(
        neg_super,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "p0_neg_alloc",
        64,
        512,
        |n| n,
        |&n| {
            black_box((0..n as u64).collect::<Vec<u64>>().len());
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_zero_bytes = check_scaling(
        "p0_neg_zero_bytes",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc.wrapping_add((i as u64).wrapping_mul(0x9e37_79b9));
            }
            black_box(acc);
        },
    )?;
    assert!(matches!(
        neg_zero_bytes.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
