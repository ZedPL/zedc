//! Shared selfhost linking, 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`), poisoned-heap (`ZED_RT_ASSERT_UNIQUE=1`,
//! `live_objects() == 0`, `unique_poison_trips() == 0`), deep ELF audit, and JIT runner
//! helpers for Wave 48.

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, PackageConfig, SyntaxMode, build_aot, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::ir::FuncId;

use super::prng::FuzzProgram;

pub type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// RAII temporary directory guard cleaned up on drop.
pub struct TempDirGuard(pub PathBuf);

impl TempDirGuard {
    pub fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_wave48_fuzz_{tag}_{}_{seq}",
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

/// Returns the repository root path.
pub fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

const SELFHOST_LIB_SUBDIRS: &[&str] = &[
    "check", "diag", "domains", "ds", "hash", "intern", "kernel", "num", "resolve", "rt", "span",
    "syntax", "types", "verify", "zir", "opt", "stage",
];

fn copy_zed_dir(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for ent in fs::read_dir(src)? {
        let p = ent?.path();
        let d = dst.join(p.file_name().ok_or("missing file name")?);
        if p.is_dir() {
            copy_zed_dir(&p, &d)?;
        } else if p.extension().is_some_and(|e| e == "zed")
            && !d.exists()
            && fs::hard_link(&p, &d).is_err()
        {
            fs::copy(&p, &d)?;
        }
    }
    Ok(())
}

/// Links a pure-Zed selfhost driver against the `zed/selfhost/` library tree.
/// `load_workspace_from_file` only links units transitively imported by `_driver.zed`.
pub fn link_selfhost_driver(
    tag: &str,
    _subdirs: &[&str],
    _extra_files: &[&str],
    entry_src: &str,
) -> Result<String, Box<dyn Error>> {
    let dir = TempDirGuard::new(tag)?;
    let selfhost_root = repo_root().join("zed/selfhost");
    fs::write(
        dir.0.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n",
    )?;
    for sub in SELFHOST_LIB_SUBDIRS {
        let src_sub = selfhost_root.join(sub);
        if src_sub.is_dir() {
            copy_zed_dir(&src_sub, &dir.0.join(sub))?;
        }
    }
    let entry = dir.0.join("_driver.zed");
    fs::write(&entry, entry_src)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    if ws.has_errors() {
        return Err(format!("[{tag}] workspace link errors: {:?}", ws.diagnostics).into());
    }
    Ok(link_workspace_to_source(&ws))
}

/// Summary metrics for one 4-way verified program.
#[derive(Clone, Debug)]
pub struct ProgramOutcome {
    pub canonical: String,
    pub aot_size_bytes: u64,
    pub deep_elf_audited: bool,
}

/// Compiles `prog`, runs the 4-way differential oracle, runs poisoned-heap JIT
/// (`ZED_RT_ASSERT_UNIQUE=1`, `live_objects() == 0`, `unique_poison_trips() == 0`),
/// and performs deep stripped AOT ELF audit when requested.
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
    if let Some(want) = &prog.expected_canonical
        && &rep.aot_canonical != want
    {
        return Err(format!(
            "[{}] canonical mismatch: got {}, want {want}",
            prog.tag, rep.aot_canonical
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

    verify_poisoned_heap_zero_leaks(&prog.tag, &unit, &rep.aot_canonical)?;

    if prog.audit_elf_deep {
        audit_stripped_elf_deep(&prog.tag, &unit)?;
    }

    Ok(ProgramOutcome {
        canonical: rep.aot_canonical,
        aot_size_bytes: rep.aot_size_bytes,
        deep_elf_audited: prog.audit_elf_deep,
    })
}

fn verify_poisoned_heap_zero_leaks(
    tag: &str,
    unit: &CompiledUnit,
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
    if canonical != expected_canonical {
        return Err(format!(
            "[{tag}] poisoned-heap JIT canonical mismatch: got {canonical}, want {expected_canonical}"
        )
        .into());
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

/// Compiled Post-PE JIT runner for calling parameterized pure-Zed selfhost functions
/// under `ZED_RT_ASSERT_UNIQUE=1` with zero-leak & zero-poison verification.
pub struct JitRunner {
    pub jit: JitModule,
    pub interner: zed_intern::Interner,
}

impl JitRunner {
    pub fn compile(label: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let unit = compile_source_with_mode(
            label,
            src,
            CompileConfig::at(MiddleEndLevel::Release),
            SyntaxMode::DotAssign,
        )?;
        if unit.has_errors() {
            return Err(format!(
                "[{label}] JIT compile errors:\n{}",
                unit.render_diagnostics(DiagFormat::Plain)
            )
            .into());
        }
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms: unit.atoms,
            },
        )?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    pub fn fid(&self, name: &str) -> Result<FuncId, Box<dyn Error>> {
        let sym = self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing function `{name}`"))?;
        self.jit
            .func_by_name(sym)
            .ok_or_else(|| format!("missing FuncId `{name}`").into())
    }

    pub fn call_ints_i64(&self, fid: FuncId, args: &[i64]) -> Result<i64, Box<dyn Error>> {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        ctx.heap.set_assert_unique_poison(true);
        let owned: Vec<OwnedWord> = args.iter().map(|&v| OwnedWord::int(v)).collect();
        let refs: Vec<&OwnedWord> = owned.iter().collect();
        let out = self.jit.call_func_owned(fid, &mut ctx, &refs)?;
        let val = out
            .as_ref(&ctx.heap)?
            .as_word()
            .as_int()
            .ok_or("expected int return value")?;
        ctx.heap.release(out)?;
        if ctx.heap.unique_poison_trips() != 0 {
            return Err(format!("poison trips == {}", ctx.heap.unique_poison_trips()).into());
        }
        if ctx.heap.live_objects() != 0 {
            return Err(format!("live_objects == {}", ctx.heap.live_objects()).into());
        }
        Ok(val)
    }
}
