//! 4-way differential parity oracle and zero-leak / ELF audit harness for Wave 28.
//!
//! Verifies bit-identical execution across all 4 tiers:
//! `zed-kernel` == Pre-PE JIT == Post-PE JIT == stripped AOT ELF (`< 1 MB`,
//! `0` compiler symbols, `0` debug bytes, `live_objects() == 0`,
//! `unique_poison_trips() == 0` under `ZED_RT_ASSERT_UNIQUE=1`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, SyntaxMode as DriverSyntaxMode, build_aot, compile_source_with_mode,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

use super::prng::FuzzCase;

/// Common fallible test result alias.
pub type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Summary statistics for a verified 4-way batch.
#[derive(Clone, Copy, Debug, Default)]
pub struct ParityStats {
    pub cases: usize,
    pub max_aot_bytes: usize,
    pub audited_elfs: usize,
}

/// Runs full 4-way differential parity (`zed-kernel` == Pre-PE JIT == Post-PE JIT
/// == stripped AOT ELF `< 1 MB`) plus Release JIT zero-leak / unique-poison checks.
/// When `audit_standalone_elf` is true, also builds and runs a standalone Release
/// stripped ELF checking `COMPILER_SYMBOL_DENYLIST` and `debug_bytes == 0`.
pub fn verify_case_4way(
    case: &FuzzCase,
    audit_standalone_elf: bool,
) -> Result<usize, Box<dyn Error>> {
    let report = verify_differential_with_mode(
        &case.name,
        &case.source,
        &OracleConfig::default(),
        DriverSyntaxMode::DotAssign,
    )
    .map_err(|e| {
        format!(
            "[wave28:{}:{}] 4-way differential failed: {e}\n---SOURCE---\n{}",
            case.family, case.name, case.source
        )
    })?;

    assert_4way_report_matches(case, &report);

    let unit = compile_source_with_mode(
        &format!("{}_rel", case.name),
        &case.source,
        CompileConfig::at(MiddleEndLevel::Release),
        DriverSyntaxMode::DotAssign,
    )?;
    if unit.has_errors() || unit.diagnostics.warning_count() > 0 {
        return Err(format!(
            "[wave28:{}:{}] release compile diagnostics:\n{}",
            case.family,
            case.name,
            unit.render_diagnostics(DiagFormat::Plain)
        )
        .into());
    }

    verify_release_jit_zero_leak(&unit, case)?;

    let mut elf_size = usize::try_from(report.aot_size_bytes).unwrap_or(usize::MAX);
    if audit_standalone_elf {
        elf_size = audit_stripped_elf(&unit, case, &report.aot_canonical)?;
    }
    Ok(elf_size)
}

fn assert_4way_report_matches(case: &FuzzCase, report: &zed_driver::OracleReport) {
    assert_eq!(
        report.kernel_canonical, report.jit_pre_pe_canonical,
        "[wave28:{}:{}] kernel != Pre-PE JIT\n---SOURCE---\n{}",
        case.family, case.name, case.source
    );
    assert_eq!(
        report.jit_pre_pe_canonical, report.jit_post_pe_canonical,
        "[wave28:{}:{}] Pre-PE JIT != Post-PE JIT\n---SOURCE---\n{}",
        case.family, case.name, case.source
    );
    assert_eq!(
        report.jit_post_pe_canonical, report.aot_canonical,
        "[wave28:{}:{}] Post-PE JIT != AOT ELF\n---SOURCE---\n{}",
        case.family, case.name, case.source
    );
    assert!(
        report.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[wave28:{}:{}] AOT ELF {} bytes >= 1 MB",
        case.family,
        case.name,
        report.aot_size_bytes
    );
}

fn verify_release_jit_zero_leak(unit: &CompiledUnit, case: &FuzzCase) -> TestRes {
    let residual = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &residual.residual_module,
        &residual.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let entry = residual
        .residual_module
        .entry
        .ok_or("missing residual entry function")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_func_owned(entry, &mut ctx, &[])?;
    ctx.heap.release(out)?;
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "[wave28:{}:{}] Release JIT heap leak: {} live objects",
        case.family,
        case.name,
        ctx.heap.live_objects()
    );
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "[wave28:{}:{}] Release JIT unique poison trips: {}",
        case.family,
        case.name,
        ctx.heap.unique_poison_trips()
    );
    Ok(())
}

fn audit_stripped_elf(
    unit: &CompiledUnit,
    case: &FuzzCase,
    expected_stdout: &str,
) -> Result<usize, Box<dyn Error>> {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin = std::env::temp_dir().join(format!(
        "zed_wave28_{}_{}_{seq}",
        case.name,
        std::process::id()
    ));
    let built = build_aot(unit, &BuildConfig::new(&out_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(
        audit.debug_bytes, 0,
        "[wave28:{}:{}] stripped ELF has debug bytes",
        case.family, case.name
    );
    let run = Command::new(&built.binary.path).output()?;
    assert!(
        run.status.success(),
        "[wave28:{}:{}] standalone AOT failed: {run:?}",
        case.family,
        case.name
    );
    let stdout = String::from_utf8(run.stdout)?;
    assert_eq!(
        stdout.trim(),
        expected_stdout,
        "[wave28:{}:{}] standalone AOT stdout mismatch",
        case.family,
        case.name
    );
    let _ = fs::remove_file(&built.binary.path);
    Ok(elf_bytes.len())
}

/// Verifies a full batch of [`FuzzCase`]s across all 4 tiers, auditing standalone
/// stripped ELFs every `elf_stride` cases (and always on the first case).
pub fn verify_batch_4way(
    family: &str,
    cases: &[FuzzCase],
    elf_stride: usize,
) -> Result<ParityStats, Box<dyn Error>> {
    let mut stats = ParityStats::default();
    let stride = elf_stride.max(1);
    for (idx, case) in cases.iter().enumerate() {
        let do_elf = idx == 0 || (idx % stride == 0);
        let sz = verify_case_4way(case, do_elf)?;
        stats.cases += 1;
        stats.max_aot_bytes = stats.max_aot_bytes.max(sz);
        if do_elf {
            stats.audited_elfs += 1;
        }
    }
    eprintln!(
        "[wave28:{family}] PASS {} cases (max_aot_bytes={}, audited_elfs={})",
        stats.cases, stats.max_aot_bytes, stats.audited_elfs
    );
    Ok(stats)
}

/// Fail-closed negative control proving invalid syntax / type errors are rejected
/// cleanly by the compiler pipeline rather than silently accepted.
pub fn verify_pipeline_rejects_bad_custom_reducer() -> TestRes {
    let bad_src = r#"
main() -> int = {
    m = Map((1, 10), (2, 20));
    r = m as k -> v into (k mod 2) -> v >< nonexistent_reducer;
    r.len
};
"#;
    let unit = compile_source_with_mode(
        "wave28_neg_bad_reducer",
        bad_src,
        CompileConfig::at(MiddleEndLevel::Release),
        DriverSyntaxMode::DotAssign,
    )?;
    assert!(
        unit.has_errors(),
        "expected undefined custom reducer to fail closed with compile errors"
    );
    Ok(())
}
