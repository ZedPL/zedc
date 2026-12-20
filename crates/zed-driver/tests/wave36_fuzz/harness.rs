//! 4-way differential parity harness (`zed-kernel == Pre-PE JIT (po=false & po=true) ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` debug bytes, `0` RPATHs,
//! `unique_poison_trips() == 0`, `live_objects() == 0`, `arena_live_objects() == 0`)
//! with `ZED_RT_ASSERT_UNIQUE=1` poisoned-heap verification and `RegionArena` telemetry.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, FuelLimits, FuelSccPlan, JitConfig, JitModule, OptLevel,
    check_standalone_elf,
};
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, SyntaxMode, build_aot, compile_source_with_mode, verify_unit_differential,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_stage::PublishedEndingVerdict;
use zed_zir::{ModuleRcPlan, ZirModule};

use super::prng::FuzzProgram;

pub type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Summary metrics for one 4-way verified program.
#[derive(Clone, Debug)]
pub struct ProgramOutcome {
    pub aot_size_bytes: u64,
    pub arena_regions_lowered: usize,
    pub arena_allocs_lowered: usize,
    pub arena_resets: u64,
    pub deep_elf_audited: bool,
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_wave36_fuzz_{tag}_{}_{seq}",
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

fn extract_fuel_limits(unit: &CompiledUnit) -> FuelLimits {
    let Some(elab) = unit.elaborated() else {
        return FuelLimits::new();
    };
    let default_atom = SymId(unit.atoms.fuel_exhausted);
    let mut limits = FuelLimits::new();
    for (&def_id, eff) in &unit.staged.rec_effects.defs {
        let fuel = match eff.ending {
            PublishedEndingVerdict::FuelBounded { fuel, .. } => Some(fuel),
            _ => unit.staged.typed.termination_verdict(def_id).and_then(|v| {
                v.fuel_limit
                    .map(|l| (l, v.fuel_exhaust_atom.unwrap_or(default_atom)).0)
            }),
        };
        if let Some(lim) = fuel
            && let Some(&fid) = elab.func_ids.get(def_id)
        {
            limits.insert(fid, lim);
        }
    }
    if limits.is_empty() {
        return limits;
    }
    let plan = FuelSccPlan::build(&elab.module, &limits);
    limits.with_scc_plan(&plan)
}

fn compile_jit_with_optional_fuel(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    cfg: JitConfig,
    fuel: &FuelLimits,
) -> Result<JitModule, Box<dyn Error>> {
    if fuel.is_empty() {
        Ok(JitModule::compile(module, rc_plan, cfg)?)
    } else {
        Ok(JitModule::compile_with_fuel(module, rc_plan, cfg, fuel)?)
    }
}

fn diagnose_tier(
    tier: &str,
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    atoms: zed_codegen::AtomTable,
    enable_proof_opts: bool,
    fuel: &FuelLimits,
) -> String {
    let cfg = JitConfig {
        atoms,
        opt_level: OptLevel::Speed,
        enable_proof_opts,
    };
    let Ok(jit) = compile_jit_with_optional_fuel(module, rc_plan, cfg, fuel) else {
        return format!("{tier}=COMPILE_ERR");
    };
    let stats = jit.ump_stats();
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let out = match jit.call_entry_owned(&mut rt) {
        Ok(w) => w,
        Err(e) => return format!("{tier}=CALL_ERR({e})"),
    };
    let canonical = out
        .as_ref(&rt.heap)
        .map(|w| format_word_canonical(&rt, w))
        .unwrap_or_else(|e| format!("FMT_ERR({e})"));
    let _ = rt.heap.release(out);
    format!(
        "{tier}=(val={canonical} live={} arena_live={} arena_bytes={} arena_regs={} arena_allocs={} arena_elided={} arena_resets={} poison={})",
        rt.heap.live_objects(),
        rt.heap.arena_live_objects(),
        rt.heap.arena_live_bytes(),
        stats.arena_regions_lowered,
        stats.arena_allocs_lowered,
        stats.arena_rc_ops_elided,
        rt.heap.arena_reset_count(),
        rt.heap.unique_poison_trips(),
    )
}

/// Runs the full 4-way differential oracle plus explicit Pre-PE JIT (`po=false` & `po=true`)
/// and Post-PE JIT (`po=true`) poisoned-heap verification (`unique_poison_trips() == 0`,
/// `live_objects() == 0`, `arena_live_objects() == 0`, `arena_live_bytes() == 0`).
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

    let fuel = extract_fuel_limits(&unit);
    let oracle_cfg = OracleConfig {
        middle_end: MiddleEndLevel::Release,
        strip_aot: true,
        ..OracleConfig::default()
    };
    let rep = match verify_unit_differential(&prog.tag, &mut unit, &oracle_cfg) {
        Ok(r) => r,
        Err(e) => {
            if let (Some(elab), Some(res)) = (unit.elaborated(), unit.residual()) {
                let d1 = diagnose_tier(
                    "pre_po_false",
                    &elab.module,
                    &elab.rc_plan,
                    unit.atoms,
                    false,
                    &fuel,
                );
                let d2 = diagnose_tier(
                    "pre_po_true",
                    &elab.module,
                    &elab.rc_plan,
                    unit.atoms,
                    true,
                    &fuel,
                );
                let d3 = diagnose_tier(
                    "post_po_true",
                    &res.residual_module,
                    &res.residual_rc_plan,
                    unit.atoms,
                    true,
                    &fuel,
                );
                eprintln!(
                    "[wave36-BUG] {} oracle_err={e}\n  {d1}\n  {d2}\n  {d3}\n--- SOURCE ({}) ---\n{}\n--- END SOURCE ---",
                    prog.tag,
                    prog.tag,
                    prog.source.trim(),
                );
            }
            return Err(format!("[{}] 4-way parity error: {e}", prog.tag).into());
        }
    };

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

    let elab = unit.elaborated().ok_or("missing elaborated Pre-PE ZIR")?;
    let res = unit.residual().ok_or("missing residual Post-PE ZIR")?;

    let _ = verify_jit_tier(
        &prog.tag,
        "pre_pe_po_false",
        &elab.module,
        &elab.rc_plan,
        unit.atoms,
        false,
        &fuel,
        &rep.kernel_canonical,
    )?;
    let (pre_regs, pre_allocs, pre_resets) = verify_jit_tier(
        &prog.tag,
        "pre_pe_po_true",
        &elab.module,
        &elab.rc_plan,
        unit.atoms,
        true,
        &fuel,
        &rep.kernel_canonical,
    )?;
    let (post_regs, post_allocs, post_resets) = verify_jit_tier(
        &prog.tag,
        "post_pe_po_true",
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        true,
        &fuel,
        &rep.kernel_canonical,
    )?;

    if prog.audit_elf_deep {
        audit_stripped_elf_deep(&prog.tag, &unit)?;
    }

    Ok(ProgramOutcome {
        aot_size_bytes: rep.aot_size_bytes,
        arena_regions_lowered: pre_regs.max(post_regs),
        arena_allocs_lowered: pre_allocs.max(post_allocs),
        arena_resets: pre_resets.max(post_resets),
        deep_elf_audited: prog.audit_elf_deep,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "verifies one JIT tier with fuel, proof-opts, and expected canonical output"
)]
fn verify_jit_tier(
    tag: &str,
    tier: &str,
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    atoms: zed_codegen::AtomTable,
    enable_proof_opts: bool,
    fuel: &FuelLimits,
    expected_canonical: &str,
) -> Result<(usize, usize, u64), Box<dyn Error>> {
    let jit = compile_jit_with_optional_fuel(
        module,
        rc_plan,
        JitConfig {
            atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts,
        },
        fuel,
    )?;
    let stats = jit.ump_stats();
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
            "[{tag}:{tier}] canonical mismatch: got {canonical}, want {expected_canonical}"
        )
        .into());
    }
    if rt.heap.unique_poison_trips() != 0 {
        return Err(format!(
            "[{tag}:{tier}] ZED_RT_ASSERT_UNIQUE poison tripped {} times",
            rt.heap.unique_poison_trips()
        )
        .into());
    }
    if rt.heap.live_objects() != 0 {
        return Err(format!(
            "[{tag}:{tier}] heap leak: live_objects() == {} (arena_regs={}, arena_allocs={})",
            rt.heap.live_objects(),
            stats.arena_regions_lowered,
            stats.arena_allocs_lowered,
        )
        .into());
    }
    if rt.heap.arena_live_objects() != 0 || rt.heap.arena_live_bytes() != 0 {
        return Err(format!(
            "[{tag}:{tier}] RegionArena leak: arena_live_objects() == {}, arena_live_bytes() == {}",
            rt.heap.arena_live_objects(),
            rt.heap.arena_live_bytes(),
        )
        .into());
    }
    Ok((
        stats.arena_regions_lowered,
        stats.arena_allocs_lowered,
        rt.heap.arena_reset_count(),
    ))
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

/// Runs a batch of programs and logs arena & ELF telemetry, reporting all failures in the batch.
pub fn verify_batch(
    batch_name: &str,
    programs: &[FuzzProgram],
) -> Result<Vec<ProgramOutcome>, Box<dyn Error>> {
    let mut outcomes = Vec::with_capacity(programs.len());
    let mut failures = Vec::new();
    let mut max_elf = 0u64;
    let mut total_arena_regions = 0usize;
    let mut total_arena_allocs = 0usize;
    let mut total_arena_resets = 0u64;
    let mut deep_count = 0usize;
    for prog in programs {
        match verify_program_4way(prog) {
            Ok(out) => {
                max_elf = max_elf.max(out.aot_size_bytes);
                total_arena_regions += out.arena_regions_lowered;
                total_arena_allocs += out.arena_allocs_lowered;
                total_arena_resets += out.arena_resets;
                if out.deep_elf_audited {
                    deep_count += 1;
                }
                outcomes.push(out);
            }
            Err(e) => failures.push(e.to_string()),
        }
    }
    eprintln!(
        "[wave36-4way] {batch_name}: {}/{} PASS ({} FAIL) | arena_regions={} arena_allocs={} arena_resets={} | max_elf={} B (< 1 MB) | deep_elf_audits={}",
        outcomes.len(),
        programs.len(),
        failures.len(),
        total_arena_regions,
        total_arena_allocs,
        total_arena_resets,
        max_elf,
        deep_count,
    );
    if !failures.is_empty() {
        return Err(format!(
            "{batch_name}: {}/{} failed; first={} (all: {})",
            failures.len(),
            programs.len(),
            failures[0],
            failures.join(" | "),
        )
        .into());
    }
    Ok(outcomes)
}
