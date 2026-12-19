//! Adversarial Wave 24 — 160-Case Fuzzer for `@foreign` C-ABI Layouts,
//! `ffi_ctor_audit` (ELF/Mach-O/PE/Unix `ar` + malformed headers + `isolate: true`
//! & manifest waivers), `-MMD` Transitive Header BLAKE3-256 Pinning, and
//! Generation-Tagged `ffi_handle` / `ffi_isolate` Traps.

#![forbid(unsafe_code)]

mod abi_layout;
mod ctor_audit;
mod handle_isolate;
mod mmd_pinning;

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, build_aot,
    compile_source_with_mode, run_jit, verify_differential_with_mode,
};

pub(crate) type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Debug)]
pub(crate) struct Rng(u64);

impl Rng {
    pub(crate) const fn new(seed: u64) -> Self {
        Self(if seed == 0 {
            0x9E37_79B9_7F4A_7C15
        } else {
            seed
        })
    }

    pub(crate) fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    pub(crate) fn range(&mut self, n: usize) -> usize {
        if n <= 1 {
            0
        } else {
            (self.next_u64() as usize) % n
        }
    }
}

pub(crate) struct TempDirGuard(PathBuf);

impl TempDirGuard {
    pub(crate) fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_w24_ffi_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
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

pub(crate) fn assert_4way_and_elf(
    tag: &str,
    src: &str,
    deep_elf: bool,
) -> Result<u64, Box<dyn Error>> {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)
        .map_err(|e| format!("{tag}: 4-way oracle failed: {e}\n--- SRC ---\n{src}"))?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{tag}: pre-PE"
    );
    assert_eq!(
        rep.kernel_canonical, rep.jit_post_pe_canonical,
        "{tag}: post-PE"
    );
    assert_eq!(rep.kernel_canonical, rep.aot_canonical, "{tag}: AOT");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: ELF >= 1 MB"
    );
    if !deep_elf {
        return Ok(rep.aot_size_bytes);
    }
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
    let tmp = TempDirGuard::new(tag)?;
    let exe = tmp.path().join(tag);
    let mut bcfg = BuildConfig::new(exe.clone());
    bcfg.strip = true;
    let _ = build_aot(&unit, &bcfg)?;
    let elf = fs::read(&exe)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0, "{tag}: stripped ELF kept debug bytes");
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "{tag}: RPATH leaked");
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "{tag}: JIT leaked heap objects");
    Ok(audit.total_bytes)
}

#[test]
fn fuzz_wave24_all_160_cases_adversarial_ffi_abi_ctor_mmd_isolate() -> TestRes {
    let f1 = abi_layout::run_40_cases()?;
    let f2 = ctor_audit::run_40_cases()?;
    let f3 = mmd_pinning::run_40_cases()?;
    let f4 = handle_isolate::run_40_cases()?;
    let total = f1 + f2 + f3 + f4;
    assert_eq!(total, 160, "expected 160 adversarial Wave 24 cases");
    eprintln!(
        "[W24-FUZZ] PASS {total}/160 cases (abi={f1}, ctor={f2}, mmd={f3}, handle_isolate={f4})"
    );
    Ok(())
}
