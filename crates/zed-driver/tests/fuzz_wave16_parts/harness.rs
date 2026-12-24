//! 4-way differential parity harness (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` debug bytes, `0` RPATHs,
//! `live_objects() == 0`) with `ZED_RT_ASSERT_UNIQUE` poison-heap verification.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    SyntaxMode, build_aot, compile_source_with_mode, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

use super::prng::FuzzProgram;

pub type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// RAII temporary directory guard for stripped AOT ELF inspection.
struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_w16_fuzz_{tag}_{}_{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Runs the full 4-way differential oracle, poisoned-heap `live_objects() == 0` check,
/// and (when `prog.audit_elf_deep`) explicit stripped AOT ELF symbol/debug/RPATH audit.
pub fn verify_program_4way(prog: &FuzzProgram) -> Result<u64, Box<dyn Error>> {
    let mut unit = compile_source_with_mode(
        &format!("{}.zed", prog.tag),
        &prog.source,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "[{}:{}] compile errors:\n{}",
        prog.category,
        prog.tag,
        unit.render_diagnostics(DiagFormat::Plain)
    );

    let oracle_cfg = OracleConfig {
        middle_end: MiddleEndLevel::Release,
        strip_aot: true,
        ..OracleConfig::default()
    };
    let rep = verify_unit_differential(&prog.tag, &mut unit, &oracle_cfg)?;
    assert!(
        rep.max_check_executions <= 1,
        "[{}] duplicate check executions: {}",
        prog.tag,
        rep.max_check_executions
    );
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "[{}] kernel vs pre-PE JIT mismatch",
        prog.tag
    );
    assert_eq!(
        rep.kernel_canonical, rep.jit_post_pe_canonical,
        "[{}] kernel vs post-PE JIT mismatch",
        prog.tag
    );
    assert_eq!(
        rep.kernel_canonical, rep.aot_canonical,
        "[{}] kernel vs AOT ELF mismatch",
        prog.tag
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{}] stripped AOT ELF {} B >= {MAX_STANDALONE_AOT_BYTES}",
        prog.tag,
        rep.aot_size_bytes
    );

    verify_poisoned_heap_zero_leaks(&prog.tag, &unit, &rep.aot_canonical)?;

    if prog.audit_elf_deep {
        audit_stripped_elf_deep(&prog.tag, &unit)?;
    }
    Ok(rep.aot_size_bytes)
}

fn verify_poisoned_heap_zero_leaks(
    tag: &str,
    unit: &zed_driver::CompiledUnit,
    expected_canonical: &str,
) -> TestRes {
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
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let out = jit.call_entry_owned(&mut rt)?;
    let canonical = {
        let wref = out.as_ref(&rt.heap)?;
        format_word_canonical(&rt, wref)
    };
    rt.heap.release(out)?;
    assert_eq!(
        canonical, expected_canonical,
        "[{tag}] poisoned-heap JIT canonical mismatch"
    );
    assert_eq!(
        rt.heap.unique_poison_trips(),
        0,
        "[{tag}] ZED_RT_ASSERT_UNIQUE poison tripped"
    );
    assert_eq!(rt.heap.live_objects(), 0, "[{tag}] Perceus RC leak in JIT");
    Ok(())
}

fn audit_stripped_elf_deep(tag: &str, unit: &zed_driver::CompiledUnit) -> TestRes {
    let guard = TempDirGuard::new(tag)?;
    let elf_path = guard.0.join(tag);
    let mut build_cfg = BuildConfig::new(elf_path.clone());
    build_cfg.strip = true;
    build_cfg.opt_level = OptLevel::Speed;
    build_cfg.enable_proof_opts = true;
    let _ = build_aot(unit, &build_cfg)?;
    let elf_bytes = fs::read(&elf_path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        audit.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] ELF {} B >= 1 MB",
        audit.total_bytes
    );
    assert_eq!(audit.debug_bytes, 0, "[{tag}] ELF debug_bytes != 0");
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "[{tag}] stripped ELF retained RPATH"
    );
    Ok(())
}

/// Runs a batch of programs and asserts 4-way parity + zero leaks on every case.
pub fn verify_batch(batch_name: &str, programs: &[FuzzProgram]) -> TestRes {
    let mut max_elf = 0u64;
    let mut deep_count = 0usize;
    for prog in programs {
        let aot_bytes = verify_program_4way(prog)?;
        max_elf = max_elf.max(aot_bytes);
        if prog.audit_elf_deep {
            deep_count += 1;
        }
    }
    eprintln!(
        "[WAVE16] {batch_name}: {}/{} 4-way PASS (max_elf={} B, deep_audits={})",
        programs.len(),
        programs.len(),
        max_elf,
        deep_count
    );
    Ok(())
}
