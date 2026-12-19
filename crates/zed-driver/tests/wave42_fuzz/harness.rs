#![forbid(unsafe_code)]

//! Deterministic PRNG, 4-way differential + poisoned-heap oracle (`live_objects() == 0`,
//! `unique_poison_trips() == 0`), deep stripped AOT ELF audit, and JIT compilation helpers
//! for the Wave 42 adversarial differential fuzzer.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    OracleReport, build_aot, compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_zir::FuncId;

pub type TestRes = Result<(), Box<dyn Error>>;

/// Deterministic xorshift64* PRNG with zero external dependencies.
#[derive(Clone, Debug)]
pub struct SeededRng {
    state: u64,
}

impl SeededRng {
    pub const fn new(seed: u64) -> Self {
        let s = if seed == 0 {
            0x9E37_79B9_7F4A_7C15
        } else {
            seed
        };
        Self { state: s }
    }

    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.state = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    pub fn gen_i64_range(&mut self, lo: i64, hi: i64) -> i64 {
        if hi <= lo {
            return lo;
        }
        let span = (hi - lo) as u64;
        lo + (self.next_u64() % span) as i64
    }
}

/// Summary statistics recorded across a family of 4-way differential fuzz cases.
#[derive(Clone, Debug, Default)]
pub struct FamilySummary {
    pub passed: usize,
    pub min_elf_bytes: u64,
    pub max_elf_bytes: u64,
}

impl FamilySummary {
    pub fn record(&mut self, elf_bytes: u64) {
        if self.passed == 0 {
            self.min_elf_bytes = elf_bytes;
            self.max_elf_bytes = elf_bytes;
        } else {
            self.min_elf_bytes = self.min_elf_bytes.min(elf_bytes);
            self.max_elf_bytes = self.max_elf_bytes.max(elf_bytes);
        }
        self.passed += 1;
    }
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_w42_fuzz_{label}_{}_{id}", std::process::id()));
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

/// Runs Pre-PE (`OptLevel::Fast`) and Post-PE (`OptLevel::Speed`) JIT execution on fresh
/// `RtContext`s and asserts `live_objects() == 0` and `unique_poison_trips() == 0`.
pub fn assert_jit_zero_leak_and_poison_free(tag: &str, src: &str) -> TestRes {
    let cu = compile_source_with_mode(
        &format!("{tag}.zed"),
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if cu.has_errors() {
        return Err(format!(
            "{tag}: compile errors:\n{}\n--- SOURCE ---\n{src}",
            cu.render_diagnostics(DiagFormat::Plain)
        )
        .into());
    }
    let main_sym = cu
        .interner
        .get("main")
        .ok_or_else(|| format!("{tag}: missing main symbol"))?;

    let elab = cu
        .staged
        .elaborated
        .as_ref()
        .ok_or_else(|| format!("{tag}: missing elaborated ZIR"))?;
    let pre_jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms: cu.atoms,
            opt_level: OptLevel::Fast,
            ..JitConfig::default()
        },
    )?;
    let mut pre_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let pre_out = pre_jit.call_by_name_owned(main_sym, &mut pre_ctx, &[])?;
    pre_ctx.heap.release(pre_out)?;
    assert_eq!(
        pre_ctx.heap.live_objects(),
        0,
        "{tag}: Pre-PE JIT leaked {} object(s)",
        pre_ctx.heap.live_objects()
    );
    assert_eq!(
        pre_ctx.heap.unique_poison_trips(),
        0,
        "{tag}: Pre-PE JIT tripped poisoned heap ({} trips)",
        pre_ctx.heap.unique_poison_trips()
    );

    let res = cu
        .residual()
        .ok_or_else(|| format!("{tag}: missing residual ZIR"))?;
    let post_jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: cu.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let mut post_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let post_out = post_jit.call_by_name_owned(main_sym, &mut post_ctx, &[])?;
    post_ctx.heap.release(post_out)?;
    assert_eq!(
        post_ctx.heap.live_objects(),
        0,
        "{tag}: Post-PE JIT leaked {} object(s)",
        post_ctx.heap.live_objects()
    );
    assert_eq!(
        post_ctx.heap.unique_poison_trips(),
        0,
        "{tag}: Post-PE JIT tripped poisoned heap ({} trips)",
        post_ctx.heap.unique_poison_trips()
    );
    Ok(())
}

/// Verifies 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
/// stripped AOT ELF < 1 MB`), `live_objects() == 0`, and `unique_poison_trips() == 0`.
pub fn assert_4way_and_poison_free(tag: &str, src: &str) -> Result<OracleReport, Box<dyn Error>> {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)
        .map_err(|e| format!("{tag}: 4-way oracle failed: {e}\n--- SOURCE ---\n{src}"))?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{tag}: kernel vs pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.kernel_canonical, rep.jit_post_pe_canonical,
        "{tag}: kernel vs post-PE JIT mismatch"
    );
    assert_eq!(
        rep.kernel_canonical, rep.aot_canonical,
        "{tag}: kernel vs stripped AOT ELF mismatch"
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF {} B >= {} B",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    assert_jit_zero_leak_and_poison_free(tag, src)?;
    Ok(rep)
}

/// Deeply audits a stripped standalone AOT ELF binary: `< 1 MB`, `0` debug bytes,
/// `0` compiler symbols from `COMPILER_SYMBOL_DENYLIST`, `0` RPATHs, and clean exit.
pub fn assert_deep_elf_audit(tag: &str, src: &str, expected: &str) -> Result<u64, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
    let guard = TempDirGuard::new(tag)?;
    let elf_path = guard.0.join(tag);
    let mut bcfg = BuildConfig::new(&elf_path);
    bcfg.strip = true;
    let _ = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&elf_path)?;
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0, "{tag}: non-zero debug bytes in ELF");
    assert!(
        extract_elf_rpaths(&bytes)?.is_empty(),
        "{tag}: RPATH/RUNPATH leaked into stripped ELF"
    );
    let run = Command::new(&elf_path).output()?;
    assert!(run.status.success(), "{tag}: AOT binary exited non-zero");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), expected);
    Ok(audit.total_bytes)
}

/// Compiles a Post-PE (`OptLevel::Speed`) `JitModule` and resolves `entry_name` to a `FuncId`.
pub fn compile_jit_entry(
    tag: &str,
    src: &str,
    entry_name: &str,
) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let cu = compile_source_with_mode(
        &format!("{tag}.zed"),
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    let res = cu.residual().ok_or("missing residual ZIR")?;
    let fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| cu.interner.resolve(f.name) == Some(entry_name))
        .map(|(fid, _)| fid)
        .ok_or_else(|| format!("entry `{entry_name}` not found"))?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: cu.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, fid))
}
