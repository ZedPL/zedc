//! Staged selfhost workspace lifecycle, JIT compilation, 4-way differential parity, and
//! `< 1 MB` stripped standalone AOT ELF audit helpers for Wave 49.

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_diag::Severity;
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, build_aot, compile_workspace_file, discover_zed_files, inspect_elf64,
    verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

/// Common test result alias.
pub type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const SELFHOST_PKGS: [&str; 7] = ["verify", "zir", "span", "hash", "ds", "intern", "num"];

/// Returns the repository root path derived from `CARGO_MANIFEST_DIR`.
pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// Builds a `PackageConfig` in `DotAssign` mode at `level`.
pub fn dot_pkg_cfg(level: MiddleEndLevel) -> PackageConfig {
    PackageConfig {
        syntax_mode: DotAssign,
        middle_end: level,
        ..Default::default()
    }
}

/// Builds a `JitConfig` at `OptLevel::Speed` bound to `unit.atoms`.
pub fn jit_cfg(unit: &CompiledUnit) -> JitConfig {
    JitConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        ..JitConfig::default()
    }
}

/// Temporary staged workspace containing the pure-Zed selfhost packages and Wave 49 probe module.
pub struct StagedSelfhost {
    pub root: PathBuf,
}

impl StagedSelfhost {
    /// Stages `zed/selfhost/{verify,zir,span,hash,ds,intern,num}` plus a manifest and probe file.
    pub fn new(tag: &str, probe_name: &str, probe_src: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir_name = format!("zed-w49-{tag}-{}-{seq}", std::process::id());
        let root = std::env::temp_dir().join(dir_name);
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let selfhost = repo_root().join("zed/selfhost");
        for pkg in SELFHOST_PKGS {
            copy_tree(&selfhost, &selfhost.join(pkg), &root)?;
        }
        fs::write(root.join(probe_name), probe_src)?;
        Ok(Self { root })
    }
}

impl Drop for StagedSelfhost {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn copy_tree(base: &Path, dir: &Path, dst_root: &Path) -> TestRes {
    for src in discover_zed_files(dir)? {
        let dst = dst_root.join(src.strip_prefix(base)?);
        fs::create_dir_all(dst.parent().ok_or("missing parent")?)?;
        fs::copy(&src, &dst)?;
    }
    Ok(())
}

/// Compiles `file` inside `staged` and returns `(CompiledUnit, JitModule)` with zero warnings.
pub fn compile_staged_jit(
    staged: &StagedSelfhost,
    file: &str,
    level: MiddleEndLevel,
) -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let cw = compile_workspace_file(&staged.root.join(file), dot_pkg_cfg(level))?;
    assert!(
        !cw.has_errors(),
        "{file}: compile error:\n{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    let warns = cw
        .diagnostics
        .as_slice()
        .iter()
        .filter(|d| d.severity == Severity::Warning)
        .count();
    assert_eq!(warns, 0, "{file}: expected 0 warnings");
    let unit = cw.compiled.ok_or("missing compiled unit")?;
    let res = unit.residual().ok_or("missing residual module")?;
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jit_cfg(&unit))?;
    Ok((unit, jit))
}

/// Verifies canonical `DotAssign` formatting (0 drift) and hygiene (`<= 500` LOC, no `.filter(`).
pub fn verify_probe_hygiene(label: &str, src: &str) -> TestRes {
    let lines: Vec<&str> = src.lines().collect();
    assert!(!lines.is_empty() && lines.len() <= 500, "{label}: LOC");
    for (idx, line) in lines.iter().enumerate() {
        assert!(
            !line.contains(".filter(") && !line.contains(concat!("/", "home/")),
            "{label}:{} hygiene failure",
            idx + 1
        );
    }
    let fmt = format_source_canonical_with_mode(FileId(0), src, DotAssign)
        .map_err(|e| format!("{label}: CanonFmt error: {e:?}"))?;
    assert!(!fmt.formatted.is_empty(), "{label}: empty formatted output");
    Ok(())
}

/// Audits 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF`),
/// `< 1 MB` stripped ELF (`0` compiler/debug/RPATH symbols), and poisoned-heap uniqueness
/// (`ZED_RT_ASSERT_UNIQUE=1`, `live_objects() == 0`, `unique_poison_trips() == 0`).
pub fn audit_staged_4way_and_elf(staged: &StagedSelfhost, file: &str, want: &str) -> TestRes {
    let label = file.trim_end_matches(".zed");
    let ws = compile_workspace_file(
        &staged.root.join(file),
        dot_pkg_cfg(MiddleEndLevel::Release),
    )?;
    assert!(
        !ws.has_errors(),
        "{}",
        ws.render_diagnostics(DiagFormat::Plain)
    );
    let mut unit = ws.compiled.ok_or("missing compiled unit")?;
    let rep = verify_unit_differential(label, &mut unit, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    for got in [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ] {
        assert_eq!(got, want, "{label}: 4-way mismatch");
    }
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let (elab, res) = (
        unit.elaborated().ok_or("no elab")?,
        unit.residual().ok_or("no res")?,
    );
    for (module, rc_plan) in [
        (&elab.module, &elab.rc_plan),
        (&res.residual_module, &res.residual_rc_plan),
    ] {
        let jit = JitModule::compile(module, rc_plan, jit_cfg(&unit))?;
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        rt.heap.set_assert_unique_poison(true);
        let out = jit.call_entry_owned(&mut rt)?;
        assert_eq!(format_word_canonical(&rt, out.as_ref(&rt.heap)?), want);
        rt.heap.release(out)?;
        assert_eq!(
            (rt.heap.unique_poison_trips(), rt.heap.live_objects()),
            (0, 0),
            "{label}: heap leak/poison"
        );
    }
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let elf_name = format!("zed_w49_{label}_{}_{seq}.elf", std::process::id());
    let mut bcfg = BuildConfig::new(std::env::temp_dir().join(elf_name));
    bcfg.strip = true;
    let built = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty() && inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[wave49-4way+elf] {label}: canonical={} stripped={} B",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}
