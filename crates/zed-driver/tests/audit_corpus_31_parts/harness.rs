//! Shared 4-way differential parity, `< 1 MB` stripped ELF audit, and fail-closed
//! verification helpers for the 31-program corpus verification suite.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{AotOutputMode, COMPILER_SYMBOL_DENYLIST, OptLevel};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, SyntaxMode,
    compile_source_with_mode, emit_aot_object, inspect_elf64, link_aot_object, run_zir_jit,
    verify_compiled_trace_order, verify_differential_with_mode,
};

/// Result alias for integration tests.
pub(crate) type TestRes = Result<(), Box<dyn Error>>;

/// One executable Zed corpus workload paired with its corpus index, slug,
/// and expected canonical output across all 4 execution tiers.
#[derive(Clone, Copy, Debug)]
pub(crate) struct CorpusCase {
    pub(crate) id: u8,
    pub(crate) slug: &'static str,
    pub(crate) src: &'static str,
    pub(crate) expected: &'static str,
}

/// Verified ELF64 audit summary for a linked standalone stripped AOT binary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ElfAuditStats {
    pub(crate) size_bytes: u64,
    pub(crate) debug_bytes: u64,
    pub(crate) defined_syms: usize,
    pub(crate) undefined_syms: usize,
    pub(crate) rpath_count: usize,
}

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// RAII temporary directory guard removed on drop.
pub(crate) struct TempDirGuard(PathBuf);

impl TempDirGuard {
    pub(crate) fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed-audit-c31-{tag}-{}-{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    pub(crate) fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Returns the path to `zed/corpus` relative to `CARGO_MANIFEST_DIR`.
pub(crate) fn corpus_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/corpus")
}

/// Audits raw ELF64 bytes against `< max_bytes`, `debug_bytes == 0`,
/// `0` compiler denylist symbols (defined + undefined), and `0` host RPATHs.
pub(crate) fn audit_elf_bytes(
    tag: &str,
    elf_bytes: &[u8],
    max_bytes: u64,
) -> Result<ElfAuditStats, String> {
    let size_bytes = elf_bytes.len() as u64;
    if size_bytes >= max_bytes {
        return Err(format!(
            "[{tag}] stripped ELF size {size_bytes} B >= budget {max_bytes} B"
        ));
    }
    let info = inspect_elf64(elf_bytes).map_err(|e| format!("[{tag}] ELF inspect: {e}"))?;
    if info.debug_bytes != 0 {
        return Err(format!(
            "[{tag}] stripped ELF contains {} debug bytes (expected 0)",
            info.debug_bytes
        ));
    }
    for name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let lower = name.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            if lower.contains(bad) {
                return Err(format!(
                    "[{tag}] compiler symbol `{name}` matched denylist `{bad}`"
                ));
            }
        }
    }
    let rpaths =
        extract_elf_rpaths(elf_bytes).map_err(|e| format!("[{tag}] RPATH inspect: {e}"))?;
    if !rpaths.is_empty() {
        return Err(format!(
            "[{tag}] host RPATH leaked into stripped ELF: {rpaths:?}"
        ));
    }
    Ok(ElfAuditStats {
        size_bytes,
        debug_bytes: info.debug_bytes,
        defined_syms: info.defined.len(),
        undefined_syms: info.undefined.len(),
        rpath_count: rpaths.len(),
    })
}

/// Runs full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
/// stripped standalone AOT ELF < 1 MB`), checks `live_objects == 0` in both JIT tiers,
/// checks `max_check_executions <= 1`, verifies `TraceOrderCert`, and audits the linked
/// stripped ELF for `0` debug bytes, `0` compiler symbols, and `0` RPATHs.
pub(crate) fn verify_case_four_way(
    tag: &str,
    src: &str,
    expected: &str,
) -> Result<ElfAuditStats, String> {
    let unit = compile_source_with_mode(
        &format!("{tag}.zed"),
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )
    .map_err(|e| format!("[{tag}] compile error: {e}"))?;
    if unit.has_errors() {
        return Err(format!("[{tag}] diagnostics: {:?}", unit.diagnostics));
    }
    for use_res in [false, true] {
        let tr = verify_compiled_trace_order(&unit, use_res)
            .map_err(|e| format!("[{tag}] TraceOrderCert(res={use_res}): {e}"))?;
        if tr.tier1_count + tr.tier2_count + tr.tier3_count == 0 {
            return Err(format!("[{tag}] empty TraceOrderCert (res={use_res})"));
        }
    }

    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)
            .map_err(|e| format!("[{tag}] 4-way oracle failed: {e}"))?;
    if rep.max_check_executions > 1 {
        return Err(format!(
            "[{tag}] duplicate check executions: {}",
            rep.max_check_executions
        ));
    }
    for (tier, actual) in [
        ("zed-kernel", rep.kernel_canonical.as_str()),
        ("Pre-PE JIT", rep.jit_pre_pe_canonical.as_str()),
        ("Post-PE JIT", rep.jit_post_pe_canonical.as_str()),
        ("AOT ELF", rep.aot_canonical.as_str()),
    ] {
        if actual != expected {
            return Err(format!(
                "[{tag}] {tier} mismatch: expected `{expected}`, got `{actual}`"
            ));
        }
    }

    verify_jit_zero_live_objects(tag, &unit, expected)?;
    emit_and_audit_stripped_elf(tag, &unit, expected)
}

fn verify_jit_zero_live_objects(
    tag: &str,
    unit: &zed_driver::CompiledUnit,
    expected: &str,
) -> Result<(), String> {
    let elab = unit
        .elaborated()
        .ok_or_else(|| format!("[{tag}] missing elaborated ZIR"))?;
    let pre = run_zir_jit(
        &elab.module,
        &elab.rc_plan,
        unit.atoms,
        &unit.interner,
        &RunConfig {
            opt_level: OptLevel::Speed,
            use_residual: false,
            ..RunConfig::default()
        },
        None,
    )
    .map_err(|e| format!("[{tag}] Pre-PE JIT run failed: {e}"))?;
    if pre.live_objects != 0 || pre.canonical != expected {
        return Err(format!(
            "[{tag}] Pre-PE JIT leak/mismatch: live={}, out=`{}`",
            pre.live_objects, pre.canonical
        ));
    }

    let res = unit
        .residual()
        .ok_or_else(|| format!("[{tag}] missing residual ZIR"))?;
    let post = run_zir_jit(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        &unit.interner,
        &RunConfig {
            opt_level: OptLevel::Speed,
            use_residual: true,
            ..RunConfig::default()
        },
        None,
    )
    .map_err(|e| format!("[{tag}] Post-PE JIT run failed: {e}"))?;
    if post.live_objects != 0 || post.canonical != expected {
        return Err(format!(
            "[{tag}] Post-PE JIT leak/mismatch: live={}, out=`{}`",
            post.live_objects, post.canonical
        ));
    }
    Ok(())
}

fn emit_and_audit_stripped_elf(
    tag: &str,
    unit: &zed_driver::CompiledUnit,
    expected: &str,
) -> Result<ElfAuditStats, String> {
    let tmp = TempDirGuard::new(tag).map_err(|e| format!("[{tag}] tempdir: {e}"))?;
    let exe_path = tmp.path().join(tag);
    let build_cfg = BuildConfig {
        strip: true,
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(&exe_path)
    };
    let obj = emit_aot_object(unit, &build_cfg).map_err(|e| format!("[{tag}] emit obj: {e}"))?;
    let linked = link_aot_object(&obj, &build_cfg).map_err(|e| format!("[{tag}] link elf: {e}"))?;
    let elf_bytes = fs::read(&linked.binary.path).map_err(|e| format!("[{tag}] read elf: {e}"))?;
    let stats = audit_elf_bytes(tag, &elf_bytes, MAX_STANDALONE_AOT_BYTES)?;

    let out = Command::new(&linked.binary.path)
        .output()
        .map_err(|e| format!("[{tag}] exec elf: {e}"))?;
    if !out.status.success() {
        return Err(format!("[{tag}] stripped ELF exited non-zero: {out:?}"));
    }
    let stdout = String::from_utf8(out.stdout).map_err(|e| format!("[{tag}] utf8: {e}"))?;
    if stdout.trim() != expected {
        return Err(format!(
            "[{tag}] stripped ELF stdout mismatch: expected `{expected}`, got `{}`",
            stdout.trim()
        ));
    }
    Ok(stats)
}
