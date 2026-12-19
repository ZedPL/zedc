//! 4-way differential parity harness (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` debug bytes, `0` RPATHs,
//! `unique_poison_trips() == 0`, `live_objects() == 0`) with `ZED_RT_ASSERT_UNIQUE=1`
//! poisoned-heap verification and `@fuel(n)` `FuelLimits` / `FuelSccPlan` enforcement.

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, FuelLimits, FuelSccPlan, JitConfig, JitModule, OptLevel,
    check_standalone_elf,
};
use zed_diag::Severity;
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64,
    verify_unit_differential,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_zir::{ModuleRcPlan, ZirModule};

use super::prng::FuzzProgram;

pub type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Summary metrics for one 4-way verified program.
#[derive(Clone, Debug)]
pub struct ProgramOutcome {
    pub aot_size_bytes: u64,
    pub fuel_func_count: usize,
    pub cryptosafe_func_count: usize,
    pub deep_elf_audited: bool,
}

/// RAII temporary directory guard for stripped AOT ELF inspection.
struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_wave32_fuzz_{tag}_{}_{seq}",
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

/// Extracts `@fuel(n)` limits keyed by function symbol name from a compiled unit.
pub fn extract_fuel_by_name(unit: &CompiledUnit) -> Result<BTreeMap<SymId, u64>, Box<dyn Error>> {
    let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
    let mut fuel_by_name = BTreeMap::new();
    for &def_id in unit.staged.rec_effects.defs.keys() {
        if let Some(lim) = unit
            .staged
            .typed
            .termination_verdict(def_id)
            .and_then(|v| v.fuel_limit)
            && let Some(f) = elab
                .func_ids
                .get(def_id)
                .and_then(|&fid| elab.module.funcs.get(fid))
        {
            fuel_by_name.insert(f.name, lim);
        }
    }
    Ok(fuel_by_name)
}

/// Compiles a ZIR module with `compile_with_fuel` when fuel limits exist, or `compile` otherwise.
pub fn compile_jit_with_fuel_map(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    jcfg: JitConfig,
    fuel_by_name: &BTreeMap<SymId, u64>,
) -> Result<JitModule, Box<dyn Error>> {
    let mut fl = FuelLimits::new();
    for (fid, f) in module.funcs.iter_enumerated() {
        if let Some(&lim) = fuel_by_name.get(&f.name) {
            fl.insert(fid, lim);
        }
    }
    let jit = if fl.is_empty() {
        JitModule::compile(module, rc_plan, jcfg)?
    } else {
        let scc = FuelSccPlan::build(module, &fl);
        let fl = fl.with_scc_plan(&scc);
        JitModule::compile_with_fuel(module, rc_plan, jcfg, &fl)?
    };
    Ok(jit)
}

/// Runs the full 4-way differential oracle, verifies zero warnings, runs poisoned-heap
/// Pre-PE and Post-PE JIT (`unique_poison_trips() == 0`, `live_objects() == 0`) with
/// `FuelLimits`, and (when `prog.audit_elf_deep`) audits the stripped standalone AOT ELF.
pub fn verify_program_4way(prog: &FuzzProgram) -> Result<ProgramOutcome, Box<dyn Error>> {
    let mut unit = compile_source_with_mode(
        &format!("{}.zed", prog.tag),
        &prog.source,
        CompileConfig::at(MiddleEndLevel::Release),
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
    let warns = unit
        .diagnostics
        .as_slice()
        .iter()
        .filter(|d| d.severity == Severity::Warning)
        .count();
    if warns != 0 {
        return Err(format!(
            "[{}:{}] unexpected compiler warnings ({warns}):\n{}",
            prog.category,
            prog.tag,
            unit.render_diagnostics(DiagFormat::Plain),
        )
        .into());
    }

    let fuel_by_name = extract_fuel_by_name(&unit)?;
    if prog.expect_fuel_limits && fuel_by_name.is_empty() {
        return Err(format!(
            "[{}:{}] expected >= 1 @fuel(n) limit, got 0",
            prog.category, prog.tag
        )
        .into());
    }
    let cryptosafe_func_count = unit
        .residual()
        .ok_or("missing residual ZIR")?
        .residual_module
        .cryptosafe_funcs
        .len();
    if prog.expect_cryptosafe && cryptosafe_func_count == 0 {
        return Err(format!(
            "[{}:{}] expected >= 1 @cryptosafe function in residual ZIR, got 0",
            prog.category, prog.tag
        )
        .into());
    }

    let oracle_cfg = OracleConfig {
        middle_end: MiddleEndLevel::Release,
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

    verify_poisoned_heap_zero_leaks(&prog.tag, &unit, &fuel_by_name, &rep.aot_canonical)?;

    if prog.audit_elf_deep {
        audit_stripped_elf_deep(&prog.tag, &unit)?;
    }

    Ok(ProgramOutcome {
        aot_size_bytes: rep.aot_size_bytes,
        fuel_func_count: fuel_by_name.len(),
        cryptosafe_func_count,
        deep_elf_audited: prog.audit_elf_deep,
    })
}

fn verify_poisoned_heap_zero_leaks(
    tag: &str,
    unit: &CompiledUnit,
    fuel_by_name: &BTreeMap<SymId, u64>,
    expected_canonical: &str,
) -> TestRes {
    let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jcfg = JitConfig {
        atoms: unit.atoms,
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
    };
    for (stage, m, rc) in [
        ("pre_pe", &elab.module, &elab.rc_plan),
        ("post_pe", &res.residual_module, &res.residual_rc_plan),
    ] {
        let jit = compile_jit_with_fuel_map(m, rc, jcfg, fuel_by_name)?;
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
                "[{tag}:{stage}] poisoned-heap JIT mismatch: got {canonical}, want {expected_canonical}"
            )
            .into());
        }
        if rt.heap.unique_poison_trips() != 0 {
            return Err(format!(
                "[{tag}:{stage}] ZED_RT_ASSERT_UNIQUE poison tripped {} times",
                rt.heap.unique_poison_trips()
            )
            .into());
        }
        if rt.heap.live_objects() != 0 {
            return Err(format!(
                "[{tag}:{stage}] heap leak: live_objects() == {}",
                rt.heap.live_objects()
            )
            .into());
        }
    }
    Ok(())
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
    if inspect_elf64(&elf_bytes)?.text_bytes == 0 {
        return Err(format!("[{tag}] stripped ELF text_bytes == 0").into());
    }
    Ok(())
}

/// Runs a batch of programs and returns all outcomes or fails with exact tag + diagnostics.
pub fn verify_batch(
    batch_name: &str,
    programs: &[FuzzProgram],
) -> Result<Vec<ProgramOutcome>, Box<dyn Error>> {
    let mut outcomes = Vec::with_capacity(programs.len());
    let mut max_elf = 0u64;
    let mut total_fuel = 0usize;
    let mut total_crypto = 0usize;
    let mut deep_count = 0usize;
    for prog in programs {
        let out = verify_program_4way(prog)?;
        if out.aot_size_bytes > max_elf {
            max_elf = out.aot_size_bytes;
        }
        total_fuel += out.fuel_func_count;
        total_crypto += out.cryptosafe_func_count;
        if out.deep_elf_audited {
            deep_count += 1;
        }
        outcomes.push(out);
    }
    eprintln!(
        "[wave32-4way] {batch_name}: {}/{} PASS | fuel={total_fuel} | crypto={total_crypto} \
         | max_elf={max_elf} B (< 1 MB) | deep={deep_count} | poison=0 | live=0",
        outcomes.len(),
        programs.len(),
    );
    Ok(outcomes)
}
