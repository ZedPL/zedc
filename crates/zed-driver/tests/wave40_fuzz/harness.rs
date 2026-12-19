//! 4-way differential parity + `ZED_RT_ASSERT_UNIQUE=1` poisoned-heap +
//! stripped AOT ELF `< 1 MB` harness for Wave 40.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, SyntaxMode, build_aot, compile_source_with_mode, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

use super::fd_oracle::verify_fd_and_transpose;
use super::prng::FuzzProgram;

pub type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Summary metrics for one 4-way + FD verified Wave 40 program.
#[derive(Clone, Debug)]
pub struct ProgramOutcome {
    pub aot_size_bytes: u64,
    pub max_fd_err: f64,
    pub max_transpose_err: f64,
    pub deep_elf_audited: bool,
}

/// RAII temporary directory guard for stripped AOT ELF inspection.
struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_wave40_fuzz_{tag}_{}_{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Runs 4-way differential parity, poisoned-heap JIT + central FD + transpose checks,
/// and optional deep stripped ELF audit on one Wave 40 program.
pub fn verify_program_4way(prog: &FuzzProgram) -> Result<ProgramOutcome, Box<dyn Error>> {
    let me_level = if prog.middle_end_debug {
        MiddleEndLevel::Debug
    } else {
        MiddleEndLevel::Release
    };
    let mut unit = compile_source_with_mode(
        &format!("{}.zed", prog.tag),
        &prog.source,
        CompileConfig::at(me_level),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err(format!(
            "[{}:{}] compile errors:\n{}",
            prog.category,
            prog.tag,
            unit.render_diagnostics(DiagFormat::Plain),
        )
        .into());
    }

    let oracle_cfg = OracleConfig {
        middle_end: me_level,
        strip_aot: true,
        ..OracleConfig::default()
    };
    let rep = verify_unit_differential(&prog.tag, &mut unit, &oracle_cfg)
        .map_err(|e| format!("[{}] 4-way parity error: {e}", prog.tag))?;

    if rep.max_check_executions > 1 {
        return Err(format!(
            "[{}] duplicate check executions: {}",
            prog.tag, rep.max_check_executions
        )
        .into());
    }
    if rep.kernel_canonical != rep.jit_pre_pe_canonical
        || rep.kernel_canonical != rep.jit_post_pe_canonical
        || rep.kernel_canonical != rep.aot_canonical
    {
        return Err(format!(
            "[{}] 4-way mismatch: kernel={} pre={} post={} aot={}",
            prog.tag,
            rep.kernel_canonical,
            rep.jit_pre_pe_canonical,
            rep.jit_post_pe_canonical,
            rep.aot_canonical,
        )
        .into());
    }
    if rep.aot_size_bytes >= MAX_STANDALONE_AOT_BYTES {
        return Err(format!(
            "[{}] stripped AOT ELF {} B >= {MAX_STANDALONE_AOT_BYTES}",
            prog.tag, rep.aot_size_bytes
        )
        .into());
    }

    let (max_fd_err, max_transpose_err) =
        verify_poisoned_heap_and_oracles(prog, &unit, &rep.aot_canonical)?;

    if prog.audit_elf_deep {
        audit_stripped_elf_deep(&prog.tag, &unit)?;
    }

    Ok(ProgramOutcome {
        aot_size_bytes: rep.aot_size_bytes,
        max_fd_err,
        max_transpose_err,
        deep_elf_audited: prog.audit_elf_deep,
    })
}

fn verify_poisoned_heap_and_oracles(
    prog: &FuzzProgram,
    unit: &CompiledUnit,
    expected_canonical: &str,
) -> Result<(f64, f64), Box<dyn Error>> {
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
    if canonical != expected_canonical {
        return Err(format!(
            "[{}] poisoned-heap JIT canonical mismatch: got {canonical}, want {expected_canonical}",
            prog.tag
        )
        .into());
    }

    let (fd_err, tr_err) =
        verify_fd_and_transpose(&prog.tag, unit, &jit, &mut rt, &prog.fd_spec, prog.fd_tol)?;

    if rt.heap.unique_poison_trips() != 0 {
        return Err(format!(
            "[{}] ZED_RT_ASSERT_UNIQUE poison tripped {} times",
            prog.tag,
            rt.heap.unique_poison_trips()
        )
        .into());
    }
    if rt.heap.live_objects() != 0 {
        return Err(format!(
            "[{}] heap leak: live_objects() == {}",
            prog.tag,
            rt.heap.live_objects()
        )
        .into());
    }
    Ok((fd_err, tr_err))
}

fn audit_stripped_elf_deep(tag: &str, unit: &CompiledUnit) -> TestRes {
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
    if audit.total_bytes >= MAX_STANDALONE_AOT_BYTES {
        return Err(format!("[{tag}] ELF {} B >= 1 MB", audit.total_bytes).into());
    }
    if audit.debug_bytes != 0 {
        return Err(format!("[{tag}] ELF debug_bytes == {} != 0", audit.debug_bytes).into());
    }
    if !extract_elf_rpaths(&elf_bytes)?.is_empty() {
        return Err(format!("[{tag}] stripped ELF retained RPATH").into());
    }
    Ok(())
}

/// Runs a batch of programs and reports 4-way, FD, transpose, and ELF stats.
pub fn verify_batch(
    batch_name: &str,
    programs: &[FuzzProgram],
) -> Result<Vec<ProgramOutcome>, Box<dyn Error>> {
    let mut outcomes = Vec::with_capacity(programs.len());
    let mut max_elf = 0u64;
    let mut max_fd = 0.0_f64;
    let mut max_tr = 0.0_f64;
    let mut deep_count = 0usize;
    for prog in programs {
        let out = verify_program_4way(prog)?;
        max_elf = max_elf.max(out.aot_size_bytes);
        max_fd = max_fd.max(out.max_fd_err);
        max_tr = max_tr.max(out.max_transpose_err);
        if out.deep_elf_audited {
            deep_count += 1;
        }
        outcomes.push(out);
    }
    eprintln!(
        "[wave40-4way] {batch_name}: {}/{} PASS | max_fd_err={max_fd:.2e} | max_tr_err={max_tr:.2e} | max_elf={max_elf} B (< 1 MB) | deep_elf={deep_count} | poison=0 | live=0",
        outcomes.len(),
        programs.len(),
    );
    Ok(outcomes)
}
