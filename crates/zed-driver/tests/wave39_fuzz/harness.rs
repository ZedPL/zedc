//! 4-way differential parity harness (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` debug bytes, `0` RPATHs,
//! `unique_poison_trips() == 0`, `live_objects() == 0`) with `ZED_RT_ASSERT_UNIQUE=1`
//! poisoned-heap verification and host-side central finite-difference oracle checks.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::value_codec::{format_word_canonical, word_to_kernel};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, SyntaxMode, build_aot, compile_source_with_mode, verify_unit_differential,
};
use zed_kernel::Value;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

use super::prng::{FdOracleSpec, FuzzProgram};

pub type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Summary metrics for one 4-way verified AD program.
#[derive(Clone, Debug)]
pub struct ProgramOutcome {
    pub aot_size_bytes: u64,
    pub deep_elf_audited: bool,
    pub fd_oracle_checked: bool,
}

/// RAII temporary directory guard for stripped AOT ELF inspection.
struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_wave39_fuzz_{tag}_{}_{seq}",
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

/// Runs the full 4-way differential oracle, poisoned-heap JIT (`unique_poison_trips() == 0`,
/// `live_objects() == 0`), optional host-side central finite-difference oracle check, and
/// optional deep stripped AOT ELF audit.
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
    if rep.kernel_canonical != prog.expected_canonical
        || rep.kernel_canonical != rep.jit_pre_pe_canonical
        || rep.kernel_canonical != rep.jit_post_pe_canonical
        || rep.kernel_canonical != rep.aot_canonical
    {
        return Err(format!(
            "[{}] 4-way mismatch: want={} kernel={} pre={} post={} aot={}",
            prog.tag,
            prog.expected_canonical,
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

    verify_poisoned_heap_and_fd(&prog.tag, &unit, &rep.aot_canonical, prog.fd_probe.as_ref())?;

    if prog.audit_elf_deep {
        audit_stripped_elf_deep(&prog.tag, &unit)?;
    }

    Ok(ProgramOutcome {
        aot_size_bytes: rep.aot_size_bytes,
        deep_elf_audited: prog.audit_elf_deep,
        fd_oracle_checked: prog.fd_probe.is_some(),
    })
}

fn verify_poisoned_heap_and_fd(
    tag: &str,
    unit: &CompiledUnit,
    expected_canonical: &str,
    fd_probe: Option<&FdOracleSpec>,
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
    if canonical != expected_canonical {
        return Err(format!(
            "[{tag}] poisoned-heap JIT canonical mismatch: got {canonical}, want {expected_canonical}"
        )
        .into());
    }
    if let Some(spec) = fd_probe {
        verify_host_fd_oracle(tag, &jit, unit, &mut rt, spec)?;
    }
    if rt.heap.unique_poison_trips() != 0 {
        return Err(format!(
            "[{tag}] ZED_RT_ASSERT_UNIQUE poison tripped {} times",
            rt.heap.unique_poison_trips()
        )
        .into());
    }
    if rt.heap.live_objects() != 0 {
        return Err(format!(
            "[{tag}] heap leak: live_objects() == {}",
            rt.heap.live_objects()
        )
        .into());
    }
    Ok(())
}

fn call_f64_1(
    jit: &JitModule,
    unit: &CompiledUnit,
    rt: &mut RtContext,
    name: &str,
    x: f64,
) -> Result<f64, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing exported fn `{name}`"))?;
    let ax = OwnedWord::f64(x);
    let out = jit.call_by_name_owned(sym, rt, &[&ax])?;
    let val = {
        let wref = out.as_ref(&rt.heap)?;
        word_to_kernel(rt, wref)?
    };
    rt.heap.release(out)?;
    match &val {
        Value::F64(v) => Ok(v.get()),
        Value::Tuple(es) if !es.is_empty() => match &es[0] {
            Value::F64(v) => Ok(v.get()),
            other => Err(format!("`{name}` tuple[0] expected f64, got {other:?}").into()),
        },
        other => Err(format!("`{name}` expected f64, got {other:?}").into()),
    }
}

fn call_f64_2(
    jit: &JitModule,
    unit: &CompiledUnit,
    rt: &mut RtContext,
    name: &str,
    x: f64,
    v: f64,
) -> Result<f64, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing exported fn `{name}`"))?;
    let ax = OwnedWord::f64(x);
    let av = OwnedWord::f64(v);
    let out = jit.call_by_name_owned(sym, rt, &[&ax, &av])?;
    let val = {
        let wref = out.as_ref(&rt.heap)?;
        word_to_kernel(rt, wref)?
    };
    rt.heap.release(out)?;
    match &val {
        Value::F64(v) => Ok(v.get()),
        Value::Tuple(es) if !es.is_empty() => match &es[0] {
            Value::F64(v) => Ok(v.get()),
            other => Err(format!("`{name}` tuple[0] expected f64, got {other:?}").into()),
        },
        other => Err(format!("`{name}` expected f64, got {other:?}").into()),
    }
}

/// Checks analytical `grad` and optional `hvp` against host-computed central finite differences
/// with Richardson extrapolation.
pub fn verify_host_fd_oracle(
    tag: &str,
    jit: &JitModule,
    unit: &CompiledUnit,
    rt: &mut RtContext,
    spec: &FdOracleSpec,
) -> TestRes {
    let h = spec.step_h;
    let fp1 = call_f64_1(jit, unit, rt, spec.primal_fn, spec.x0 + h)?;
    let fm1 = call_f64_1(jit, unit, rt, spec.primal_fn, spec.x0 - h)?;
    let fd1 = (fp1 - fm1) / (2.0 * h);

    let h2 = h * 0.5;
    let fp2 = call_f64_1(jit, unit, rt, spec.primal_fn, spec.x0 + h2)?;
    let fm2 = call_f64_1(jit, unit, rt, spec.primal_fn, spec.x0 - h2)?;
    let fd2 = (fp2 - fm2) / (2.0 * h2);
    let rich = (4.0 * fd2 - fd1) / 3.0;

    let analytical_g = call_f64_1(jit, unit, rt, spec.grad_fn, spec.x0)?;
    let scale = analytical_g.abs().max(rich.abs()).max(1.0);
    if (analytical_g - rich).abs() > spec.grad_tol * scale {
        return Err(format!(
            "[{tag}] host FD grad mismatch at x={}: analytical={analytical_g:.12}, rich_fd={rich:.12}",
            spec.x0
        )
        .into());
    }

    if let Some(hvp_name) = spec.hvp_fn {
        let gp = call_f64_1(jit, unit, rt, spec.grad_fn, spec.x0 + h * spec.v0)?;
        let gm = call_f64_1(jit, unit, rt, spec.grad_fn, spec.x0 - h * spec.v0)?;
        let fd_hvp = (gp - gm) / (2.0 * h);
        let analytical_h = call_f64_2(jit, unit, rt, hvp_name, spec.x0, spec.v0)?;
        let hscale = analytical_h.abs().max(fd_hvp.abs()).max(1.0);
        if (analytical_h - fd_hvp).abs() > spec.hvp_tol * hscale {
            return Err(format!(
                "[{tag}] host FD HVP mismatch at x={}, v={}: analytical={analytical_h:.12}, fd={fd_hvp:.12}",
                spec.x0, spec.v0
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
    Ok(())
}

/// Runs a batch of programs and returns all outcomes or fails with exact tag + diagnostics.
pub fn verify_batch(
    batch_name: &str,
    programs: &[FuzzProgram],
) -> Result<Vec<ProgramOutcome>, Box<dyn Error>> {
    let mut outcomes = Vec::with_capacity(programs.len());
    let mut max_elf = 0u64;
    let mut deep_count = 0usize;
    let mut fd_count = 0usize;
    for prog in programs {
        let out = verify_program_4way(prog)?;
        if out.aot_size_bytes > max_elf {
            max_elf = out.aot_size_bytes;
        }
        if out.deep_elf_audited {
            deep_count += 1;
        }
        if out.fd_oracle_checked {
            fd_count += 1;
        }
        outcomes.push(out);
    }
    eprintln!(
        "[wave39-4way] {batch_name}: {}/{} PASS | host_fd_probes={} | max_elf={} B (< 1 MB) | deep_elf_audits={} | poison=0 | live=0",
        outcomes.len(),
        programs.len(),
        fd_count,
        max_elf,
        deep_count,
    );
    Ok(outcomes)
}
