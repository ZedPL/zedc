//! Fail-closed SHA-256 fixpoint comparators, Wheeler DDC convergence checks,
//! ELF hygiene auditing, hermetic env probes, and negative-control mutation suites.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use zed_codegen::ffi_call::{extract_elf_dt_needed, extract_elf_rpaths};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::inspect_elf64;

use crate::crypto::{
    HermeticEnvSpec, OptProfile, StageArtifact, TempDirGuard, TestResult, is_valid_sha256_hex,
    mutate_byte_copy, sha256_bytes,
};

/// Standard dynamic libraries permitted on self-hosted Linux x86-64 compiler ELFs.
const ALLOWED_DT_NEEDED: &[&str] = &[
    "libc.so.6",
    "libm.so.6",
    "libgcc_s.so.1",
    "ld-linux-x86-64.so.2",
    "libpthread.so.0",
    "libdl.so.2",
    "librt.so.1",
];

fn normalize_workdir_key(path: &Path) -> String {
    let raw = path.to_string_lossy().trim().to_owned();
    let trimmed = raw.trim_end_matches(['/', '\\']);
    if trimmed.is_empty() && !raw.is_empty() {
        "/".to_owned()
    } else {
        trimmed.to_owned()
    }
}

fn validate_artifact(role: &str, art: &StageArtifact) -> Result<(), String> {
    if art.stage_name.trim().is_empty() {
        return Err(format!("{role}: stage_name must be non-empty"));
    }
    if normalize_workdir_key(&art.workdir).is_empty() {
        return Err(format!("{role}: workdir must be non-empty"));
    }
    if !is_valid_sha256_hex(&art.bin_sha256) {
        return Err(format!(
            "{role}: invalid SHA-256 digest `{}`",
            art.bin_sha256
        ));
    }
    if art.byte_size == 0 {
        return Err(format!("{role}: binary size must be positive"));
    }
    Ok(())
}

/// Verified summary of a `stage1_full -> stage2_full == stage3_full` SHA-256 fixpoint check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FixpointReport {
    /// Genesis `stage1_full` SHA-256 digest.
    pub stage1_sha256: String,
    /// Shared bit-identical `stage2_full == stage3_full` SHA-256 digest.
    pub fixpoint_sha256: String,
    /// Shared bit-identical `stage2_full == stage3_full` BLAKE3 digest.
    pub fixpoint_blake3: String,
    /// Shared binary size in bytes.
    pub byte_size: usize,
}

/// Verifies `stage1_full -> stage2_full == stage3_full` bit-for-bit across independent dirs.
pub fn verify_stage2_eq_stage3(
    stage1: &StageArtifact,
    stage2: &StageArtifact,
    stage3: &StageArtifact,
) -> Result<FixpointReport, String> {
    validate_artifact("stage1_full", stage1)?;
    validate_artifact("stage2_full", stage2)?;
    validate_artifact("stage3_full", stage3)?;
    let d2 = normalize_workdir_key(&stage2.workdir);
    let d3 = normalize_workdir_key(&stage3.workdir);
    if d2 == d3 {
        return Err(format!(
            "same-directory trap: stage2_full and stage3_full share workdir `{d2}`"
        ));
    }
    if stage1.bin_sha256 == stage2.bin_sha256 {
        return Err(format!(
            "stage1 genesis trap: stage1_full SHA-256 equals stage2_full ({})",
            stage1.bin_sha256
        ));
    }
    if stage2.bin_sha256 != stage3.bin_sha256 {
        return Err(format!(
            "SHA-256 fixpoint mismatch: stage2_full={} != stage3_full={}",
            stage2.bin_sha256, stage3.bin_sha256
        ));
    }
    if stage2.bin_blake3 != stage3.bin_blake3 {
        return Err(format!(
            "BLAKE3 fixpoint mismatch: stage2_full={} != stage3_full={}",
            stage2.bin_blake3, stage3.bin_blake3
        ));
    }
    if stage2.byte_size != stage3.byte_size {
        return Err(format!(
            "fixpoint byte-size mismatch: stage2_full={} != stage3_full={}",
            stage2.byte_size, stage3.byte_size
        ));
    }
    Ok(FixpointReport {
        stage1_sha256: stage1.bin_sha256.clone(),
        fixpoint_sha256: stage2.bin_sha256.clone(),
        fixpoint_blake3: stage2.bin_blake3.clone(),
        byte_size: stage2.byte_size,
    })
}

/// Verified summary of Diverse Double-Compiling (`stage1_off -> stage2_off -> stage3_off`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DdcReport {
    /// Genesis release `stage1_full` SHA-256 digest.
    pub stage1_rel_sha256: String,
    /// Diverse `--opt-level=0` `stage1_off` SHA-256 digest.
    pub stage1_off_sha256: String,
    /// Converged `stage3_off == stage3_full` SHA-256 digest.
    pub converged_stage3_sha256: String,
    /// Converged binary size in bytes.
    pub byte_size: usize,
}

/// Verifies Wheeler Diverse Double-Compiling: `stage1_off != stage1_full`,
/// `stage2_off == stage3_off`, and `sha256(stage3_off) == sha256(stage3_full)`.
pub fn verify_ddc_stage3_convergence(
    stage1_rel: &StageArtifact,
    stage3_rel: &StageArtifact,
    stage1_off: &StageArtifact,
    stage2_off: &StageArtifact,
    stage3_off: &StageArtifact,
) -> Result<DdcReport, String> {
    validate_artifact("ddc.stage1_rel", stage1_rel)?;
    validate_artifact("ddc.stage3_rel", stage3_rel)?;
    validate_artifact("ddc.stage1_off", stage1_off)?;
    validate_artifact("ddc.stage2_off", stage2_off)?;
    validate_artifact("ddc.stage3_off", stage3_off)?;
    if stage1_off.bin_sha256 == stage1_rel.bin_sha256 {
        return Err(format!(
            "DDC non-diverse genesis: stage1_off and stage1_full share SHA-256 {}",
            stage1_off.bin_sha256
        ));
    }
    let _off_fp = verify_stage2_eq_stage3(stage1_off, stage2_off, stage3_off)?;
    if stage3_off.bin_sha256 != stage3_rel.bin_sha256 {
        return Err(format!(
            "DDC divergence detected: sha256(stage3_off)={} != sha256(stage3_full)={}",
            stage3_off.bin_sha256, stage3_rel.bin_sha256
        ));
    }
    if stage3_off.bin_blake3 != stage3_rel.bin_blake3
        || stage3_off.byte_size != stage3_rel.byte_size
    {
        return Err(format!(
            "DDC digest/size divergence: stage3_off={} B vs stage3_full={} B",
            stage3_off.byte_size, stage3_rel.byte_size
        ));
    }
    Ok(DdcReport {
        stage1_rel_sha256: stage1_rel.bin_sha256.clone(),
        stage1_off_sha256: stage1_off.bin_sha256.clone(),
        converged_stage3_sha256: stage3_rel.bin_sha256.clone(),
        byte_size: stage3_rel.byte_size,
    })
}

/// Checks that `data` contains none of the forbidden host directory byte needles.
pub fn check_no_host_path_leaks(tag: &str, data: &[u8], needles: &[&[u8]]) -> Result<(), String> {
    for &needle in needles {
        if !needle.is_empty() && data.windows(needle.len()).any(|w| w == needle) {
            return Err(format!(
                "[{tag}] leaked host path fragment `{}`",
                String::from_utf8_lossy(needle)
            ));
        }
    }
    Ok(())
}

/// Audits a compiled compiler ELF for zero DWARF, zero RPATHs, zero compiler symbols,
/// and standard C/loader `DT_NEEDED` libraries only.
pub fn audit_compiler_elf(tag: &str, elf_bytes: &[u8]) -> TestResult<()> {
    let summary = check_standalone_elf(elf_bytes, COMPILER_SYMBOL_DENYLIST, None)?;
    if summary.debug_bytes != 0 {
        return Err(format!(
            "[{tag}] non-zero DWARF debug bytes: {}",
            summary.debug_bytes
        )
        .into());
    }
    let rpaths = extract_elf_rpaths(elf_bytes)?;
    if !rpaths.is_empty() {
        return Err(format!("[{tag}] host RPATHs leaked: {rpaths:?}").into());
    }
    let bad_libs: Vec<String> = extract_elf_dt_needed(elf_bytes)?
        .into_iter()
        .filter(|lib| !ALLOWED_DT_NEEDED.contains(&lib.as_str()))
        .collect();
    if !bad_libs.is_empty() {
        return Err(format!("[{tag}] unexpected DT_NEEDED libraries: {bad_libs:?}").into());
    }
    let info = inspect_elf64(elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|e| e.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            if low.contains(&bad.to_ascii_lowercase()) {
                return Err(format!("[{tag}] disallowed symbol `{sym}` matched `{bad}`").into());
            }
        }
    }
    Ok(())
}

/// Verifies `HermeticEnvSpec::build_command` emits strict `env -i SOURCE_DATE_EPOCH=0 PATH=...`
/// both statically via `Command::get_envs()` and live via `/usr/bin/env` when present.
pub fn verify_hermetic_command_builder(spec: &HermeticEnvSpec) -> TestResult<()> {
    let tmp = TempDirGuard::new("hermetic_probe")?;
    let args = vec!["--version".to_owned()];
    let cmd = spec.build_command(Path::new("/usr/bin/true"), tmp.path(), &args)?;
    assert_eq!(cmd.get_program(), "/usr/bin/true");
    assert_eq!(cmd.get_current_dir(), Some(tmp.path()));

    let env_map: BTreeMap<String, Option<String>> = cmd
        .get_envs()
        .map(|(k, v)| {
            (
                k.to_string_lossy().into_owned(),
                v.map(|val| val.to_string_lossy().into_owned()),
            )
        })
        .collect();
    assert_eq!(
        env_map.get("SOURCE_DATE_EPOCH"),
        Some(&Some("0".to_owned()))
    );
    assert_eq!(env_map.get("PATH"), Some(&Some(spec.path.clone())));
    assert_eq!(env_map.get("LC_ALL"), Some(&Some("C".to_owned())));
    assert_eq!(env_map.get("TZ"), Some(&Some("UTC".to_owned())));
    assert_eq!(
        env_map.get("ZED_COMPILE_JOBS"),
        Some(&Some(spec.jobs.to_string()))
    );
    assert!(!env_map.contains_key("USER"));
    assert!(!env_map.contains_key("RUSTUP_TOOLCHAIN"));

    let mut bad_epoch = spec.clone();
    bad_epoch.source_date_epoch = 1;
    assert!(bad_epoch.validate().is_err());

    let mut bad_jobs = spec.clone();
    bad_jobs.jobs = 0;
    assert!(bad_jobs.validate().is_err());

    let mut bad_path = spec.clone();
    bad_path.path = "./bin:/usr/bin".to_owned();
    assert!(bad_path.validate().is_err());

    let env_bin = Path::new("/usr/bin/env");
    if env_bin.is_file() {
        let mut live_cmd = spec.build_command(env_bin, tmp.path(), &[])?;
        let out = live_cmd.output()?;
        assert!(out.status.success(), "hermetic /usr/bin/env probe failed");
        let lines: BTreeMap<String, String> = String::from_utf8(out.stdout)?
            .lines()
            .filter_map(|line| line.split_once('='))
            .map(|(k, v)| (k.to_owned(), v.to_owned()))
            .collect();
        assert_eq!(
            lines.get("SOURCE_DATE_EPOCH").map(String::as_str),
            Some("0")
        );
        assert_eq!(
            lines.get("PATH").map(String::as_str),
            Some(spec.path.as_str())
        );
        assert_eq!(lines.get("LC_ALL").map(String::as_str), Some("C"));
        assert_eq!(lines.get("TZ").map(String::as_str), Some("UTC"));
        assert!(!lines.contains_key("CARGO_MANIFEST_DIR"));
    }
    Ok(())
}

fn synthetic_artifact(name: &str, dir: &str, bytes: &[u8], opt: OptProfile) -> StageArtifact {
    StageArtifact::from_bytes(
        name,
        PathBuf::from(dir),
        PathBuf::from(dir).join(name),
        bytes,
        opt,
    )
}

/// Runs negative controls proving SHA-256 fixpoint mismatch detection, DDC divergence detection,
/// same-directory trap rejection, and host path leak checks all fail closed on mutated bytes.
pub fn run_negative_control_digest_suite() -> TestResult<()> {
    let s1_rel_b = b"stage1_full_host_zedc_release_elf_payload_v1";
    let s1_off_b = b"stage1_off_host_zedc_opt_level_0_elf_payload_v1";
    let s23_b = b"stage2_full_eq_stage3_full_pure_zed_elf_payload_v1";

    let s1_rel = synthetic_artifact(
        "stage1_full",
        "/tmp/r11_dir_a",
        s1_rel_b,
        OptProfile::Release,
    );
    let s2_rel = synthetic_artifact("stage2_full", "/tmp/r11_dir_a", s23_b, OptProfile::Release);
    let s3_rel = synthetic_artifact("stage3_full", "/tmp/r11_dir_b", s23_b, OptProfile::Release);
    let s1_off = synthetic_artifact(
        "stage1_off",
        "/tmp/r11_ddc_a",
        s1_off_b,
        OptProfile::OptLevel0,
    );
    let s2_off = synthetic_artifact("stage2_off", "/tmp/r11_ddc_a", s23_b, OptProfile::OptLevel0);
    let s3_off = synthetic_artifact("stage3_off", "/tmp/r11_ddc_b", s23_b, OptProfile::OptLevel0);

    // Positive control: clean 3-stage fixpoint and DDC convergence pass.
    let fp = verify_stage2_eq_stage3(&s1_rel, &s2_rel, &s3_rel)?;
    assert_eq!(fp.fixpoint_sha256, sha256_bytes(s23_b));
    let ddc = verify_ddc_stage3_convergence(&s1_rel, &s3_rel, &s1_off, &s2_off, &s3_off)?;
    assert_eq!(ddc.converged_stage3_sha256, fp.fixpoint_sha256);

    // Negative control 1: 1-byte mutation in stage3_full MUST fail SHA-256 fixpoint check.
    let mut_s3 = mutate_byte_copy(s23_b, 7);
    let s3_mut = synthetic_artifact(
        "stage3_full",
        "/tmp/r11_dir_b",
        &mut_s3,
        OptProfile::Release,
    );
    let fp_err = verify_stage2_eq_stage3(&s1_rel, &s2_rel, &s3_mut)
        .err()
        .ok_or("expected SHA-256 fixpoint mismatch error on mutated stage3_full")?;
    assert!(
        fp_err.contains("SHA-256 fixpoint mismatch"),
        "got: {fp_err}"
    );

    // Negative control 2: same-directory trap (with trailing slash alias) MUST fail closed.
    let mut s3_same = s3_rel.clone();
    s3_same.workdir = PathBuf::from("/tmp/r11_dir_a/");
    let dir_err = verify_stage2_eq_stage3(&s1_rel, &s2_rel, &s3_same)
        .err()
        .ok_or("expected same-directory trap error")?;
    assert!(dir_err.contains("same-directory trap"), "got: {dir_err}");

    // Negative control 3: genesis copy trap (stage1_full == stage2_full) MUST fail closed.
    let s2_copy = synthetic_artifact(
        "stage2_full",
        "/tmp/r11_dir_a",
        s1_rel_b,
        OptProfile::Release,
    );
    let gen_err = verify_stage2_eq_stage3(&s1_rel, &s2_copy, &s3_rel)
        .err()
        .ok_or("expected genesis copy trap error")?;
    assert!(gen_err.contains("stage1 genesis trap"), "got: {gen_err}");

    // Negative control 4: 1-byte mutation in stage3_off (and stage2_off) MUST fail DDC check.
    let mut_ddc = mutate_byte_copy(s23_b, 19);
    let s2_om = synthetic_artifact(
        "stage2_off",
        "/tmp/r11_ddc_a",
        &mut_ddc,
        OptProfile::OptLevel0,
    );
    let s3_om = synthetic_artifact(
        "stage3_off",
        "/tmp/r11_ddc_b",
        &mut_ddc,
        OptProfile::OptLevel0,
    );
    let ddc_err = verify_ddc_stage3_convergence(&s1_rel, &s3_rel, &s1_off, &s2_om, &s3_om)
        .err()
        .ok_or("expected DDC divergence error on mutated stage3_off")?;
    assert!(
        ddc_err.contains("DDC divergence detected"),
        "got: {ddc_err}"
    );

    // Negative control 5: non-diverse genesis (stage1_off == stage1_full) MUST fail DDC check.
    let non_div_err = verify_ddc_stage3_convergence(&s1_rel, &s3_rel, &s1_rel, &s2_off, &s3_off)
        .err()
        .ok_or("expected DDC non-diverse genesis error")?;
    assert!(
        non_div_err.contains("DDC non-diverse genesis"),
        "got: {non_div_err}"
    );

    // Negative control 6: embedded host build-dir fragment MUST trigger path leak detector.
    let leaked = b"elf-header-/tmp/r11_alpha_dir_a_01/stage2-tail";
    assert!(check_no_host_path_leaks("stage2", leaked, &[b"r11_alpha_dir_a_01"]).is_err());
    assert!(check_no_host_path_leaks("stage2", s23_b, &[b"r11_alpha_dir_a_01"]).is_ok());
    Ok(())
}
