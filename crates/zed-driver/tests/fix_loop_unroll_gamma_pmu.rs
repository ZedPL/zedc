//! Permanent 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` RPATHs, `ZED_RT_ASSERT_UNIQUE=1`,
//! `live_objects() == 0`, `unique_poison_trips() == 0`) and Core-0 Hardware-PMU `1x -> 8x`
//! scaling + fail-closed negative controls for all 3 P0 `loop_unroll` `Gamma` bugs:
//! 1. `GammaBranch` `LoadParam { index }` inside counted `Theta` loops.
//! 2. Outer `ThetaBody`-defined values referenced inside `GammaBranch`.
//! 3. Multi-output `Gamma` returning two loop accumulators + nested `Gamma`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, assert_bytes_ratio,
    check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, RunConfig,
    build_aot, compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LOOP_UNROLL_GAMMA_REPRO_SRC: &str = r#"
// Bug 2 + Bug 1: outer ThetaBody-defined `scaled` referenced inside GammaBranch + branch params.
gamma_outer_capture(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  scaled = i * 3 + 1;
  delta = if i < 64 { scaled + 5 } else { scaled * 2 - 1 };
  acc' = acc + delta;
}.acc;

// Bug 3: multi-output Gamma updating two loop accumulators + nested Gamma inside a branch.
gamma_multi_out_nested(n: int) -> int = {
  res = loop i {
    initial .a1 = 7;
    initial .a2 = 13;
    while i < n;
    outer_k = i * 5 + 2;
    (na1, na2) = if a1 < a2 {
      (a1 + outer_k, a2 + 1)
    } else {
      inner = if i < 32 { a2 + outer_k } else { a2 + i };
      (a1 + 3, inner + 1)
    };
    a1' = na1;
    a2' = na2;
  };
  res.a1 + res.a2 * 3
};

main() -> int {
  c = gamma_outer_capture(-3)
    + gamma_outer_capture(0)
    + gamma_outer_capture(1)
    + gamma_outer_capture(2)
    + gamma_outer_capture(3)
    + gamma_outer_capture(4)
    + gamma_outer_capture(5)
    + gamma_outer_capture(7)
    + gamma_outer_capture(8)
    + gamma_outer_capture(9)
    + gamma_outer_capture(128);
  m = gamma_multi_out_nested(-2)
    + gamma_multi_out_nested(0)
    + gamma_multi_out_nested(1)
    + gamma_multi_out_nested(3)
    + gamma_multi_out_nested(4)
    + gamma_multi_out_nested(5)
    + gamma_multi_out_nested(8)
    + gamma_multi_out_nested(9)
    + gamma_multi_out_nested(128);
  c + m
}
"#;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_fix_loop_unroll_gamma_{label}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn compile_gamma_jit(level: MiddleEndLevel) -> Result<(JitModule, FuncId, FuncId), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "fix_loop_unroll_gamma_bench",
        LOOP_UNROLL_GAMMA_REPRO_SRC,
        CompileConfig::at(level),
        DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual module")?;
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?;
    let lookup = |name: &str| -> Result<FuncId, Box<dyn Error>> {
        let sym = unit.interner.get(name).ok_or("missing bench symbol")?;
        Ok(jit.func_by_name(sym).ok_or("missing bench func")?)
    };
    let cap = lookup("gamma_outer_capture")?;
    let multi = lookup("gamma_multi_out_nested")?;
    Ok((jit, cap, multi))
}

fn call_i64(
    jit: &JitModule,
    fid: FuncId,
    ctx: &RefCell<RtContext>,
    n: i64,
) -> Result<i64, Box<dyn Error>> {
    let mut guard = ctx.borrow_mut();
    let arg = OwnedWord::int(n);
    let out = jit.call_func_owned(fid, &mut guard, &[&arg])?;
    if guard.heap.live_objects() != 0 || guard.heap.unique_poison_trips() != 0 {
        return Err(format!(
            "PMU hot loop heap violation: live={} poison={}",
            guard.heap.live_objects(),
            guard.heap.unique_poison_trips()
        )
        .into());
    }
    Ok(out.as_int().unwrap_or(0))
}

#[test]
fn loop_unroll_gamma_4way_differential_and_stripped_elf() -> TestRes {
    let rep = verify_differential_with_mode(
        "fix_loop_unroll_gamma_repro",
        LOOP_UNROLL_GAMMA_REPRO_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        "fix_loop_unroll_gamma_elf",
        LOOP_UNROLL_GAMMA_REPRO_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let guard = TempDirGuard::new("elf")?;
    let elf_path = guard.0.join("fix_loop_unroll_gamma_elf");
    let mut bcfg = BuildConfig::new(elf_path.clone());
    bcfg.strip = true;
    let _ = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&elf_path)?;
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty());

    let out = Command::new(&elf_path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(format!("AOT failed under ZED_RT_ASSERT_UNIQUE=1: {stderr}").into());
    }
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "JIT leaked heap objects");
    Ok(())
}

fn run_negative_controls() -> TestRes {
    // 1. neg_super: O(n^2) must fail linear check with WorkLimitExceeded.
    let neg_super = check_scaling(
        "neg_super_gamma_unroll",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    match neg_super {
        Err(BenchError::WorkLimitExceeded { .. }) => {}
        other => return Err(format!("neg_super expected WorkLimitExceeded, got {other:?}").into()),
    }

    // 2. neg_sub: O(1) LCG must fail Linear { min_ratio: 4.0 }.
    let neg_sub = check_scaling(
        "neg_sub_gamma_unroll_lcg",
        256,
        5,
        |n| n as u64,
        |&seed| {
            let mut x = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            x ^= x >> 33;
            black_box(x)
        },
    )?;
    match neg_sub.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }) {
        Err(BenchError::WorkBelowMinimum { .. }) => {}
        other => return Err(format!("neg_sub expected WorkBelowMinimum, got {other:?}").into()),
    }

    // 3. neg_alloc: heap allocation must fail ExpectZero.
    let neg_alloc = check_scaling(
        "neg_alloc_gamma_unroll",
        64,
        5,
        |n| n,
        |&n| {
            let mut v = Vec::with_capacity(n);
            for i in 0..n {
                v.push(black_box(i as u64));
            }
            black_box(v)
        },
    )?;
    match assert_bytes_ratio(&neg_alloc, BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => Ok(()),
        other => Err(format!("neg_alloc expected UnexpectedAllocation, got {other:?}").into()),
    }
}

#[test]
fn core0_hw_pmu_gamma_loop_unroll_scaling_and_negative_controls() -> TestRes {
    let (jit_rel, cap_rel, multi_rel) = compile_gamma_jit(MiddleEndLevel::Release)?;

    let rep_cap = check_scaling(
        "gamma_outer_capture_256_to_2048",
        256,
        5,
        |n| (n, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| {
            let v = call_i64(&jit_rel, cap_rel, ctx, *n as i64).unwrap_or(-1);
            assert_ne!(v, -1);
            black_box(v)
        },
    )?;
    rep_cap.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_bytes_ratio(&rep_cap, BytesExpectation::ExpectZero)?;

    let rep_multi = check_scaling(
        "gamma_multi_out_nested_256_to_2048",
        256,
        5,
        |n| (n, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| {
            let v = call_i64(&jit_rel, multi_rel, ctx, *n as i64).unwrap_or(-1);
            assert_ne!(v, -1);
            black_box(v)
        },
    )?;
    rep_multi.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_bytes_ratio(&rep_multi, BytesExpectation::ExpectZero)?;

    eprintln!(
        "[PMU] gamma_outer_capture scaling={:.2}x ({}->{}) bytes={}->{} B; gamma_multi_out_nested scaling={:.2}x ({}->{}) bytes={}->{} B",
        rep_cap.work_ratio,
        rep_cap.work_small,
        rep_cap.work_large,
        rep_cap.bytes_small,
        rep_cap.bytes_large,
        rep_multi.work_ratio,
        rep_multi.work_small,
        rep_multi.work_large,
        rep_multi.bytes_small,
        rep_multi.bytes_large,
    );

    run_negative_controls()
}
