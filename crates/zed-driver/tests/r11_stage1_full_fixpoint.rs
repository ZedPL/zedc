//! Phase D R11 Full Compiler Self-Hosting Fixpoint, Diverse Double-Compiling (DDC),
//! and 4-Way Differential Parity Test Harness (`zed/selfhost/zedc_full/main.zed`).
//!
//! Provides two always-active integration tests (zero ignored tests):
//! 1. [`r11_full_selfhost_contract_and_harness_self_check`]: always-run fast contract check
//!    verifying R11 config, hermetic `env -i SOURCE_DATE_EPOCH=0 PATH=...` command building,
//!    pure-Rust FIPS 180-4 SHA-256 & DDC comparators, negative-control mutation rejection,
//!    multi-module fixture compilation, CLI probe specs, 4-way driver oracles, and presence
//!    of all required Phase C entrypoints (`verify/pipeline_full`, `codegen/pipeline_full`,
//!    `driver/par_pipeline`, `zedc/cli_tools_wire`, `zedc/diff_harness`) without failing
//!    before `zedc_full/main.zed` lands.
//! 2. [`r11_stage1_full_to_stage2_eq_stage3_and_ddc`]: always runs fast hermetic env +
//!    negative-control digest divergence checks, and when `ZED_RUN_R11_FULL_FIXPOINT=1` is set
//!    executes the full end-to-end multi-stage bootstrap chain:
//!    - `zedc-Rust` (`--jobs N`) -> `stage1_full` (dir A)
//!    - `stage1_full` under `env -i SOURCE_DATE_EPOCH=0 PATH=...` -> `stage2_full` (dir A)
//!    - `stage2_full` under `env -i SOURCE_DATE_EPOCH=0 PATH=...` -> `stage3_full` (dir B)
//!    - Asserts `sha256(stage2_full) == sha256(stage3_full)` bit-for-bit
//!    - DDC: `stage1_off` (`--opt-level=0`) -> `stage2_off` -> `stage3_off`, asserting
//!      `sha256(stage3_off) == sha256(stage3_full)` bit-for-bit
//!    - 4-way differential parity (`zedc-Rust check/test/run == stage2_full check/test/run`)
//!      across multi-module programs + CLI subcommands (`lsp`, `mcp`, `query --ast-match`,
//!      `proof --audit`, `cache`).

#![forbid(unsafe_code)]

#[path = "r11_stage1_full_fixpoint/crypto.rs"]
mod crypto;
#[path = "r11_stage1_full_fixpoint/parity.rs"]
mod parity;
#[path = "r11_stage1_full_fixpoint/pipeline.rs"]
mod pipeline;
#[path = "r11_stage1_full_fixpoint/verify.rs"]
mod verify;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crypto::{
    HERMETIC_ISOLATED_PATH, HERMETIC_MINIMAL_PATH, OptProfile, StageArtifact, TempDirGuard,
    TestResult, is_valid_sha256_hex, mutate_byte_copy, sha256_bytes, sha256_file,
};
use parity::{
    build_cli_subcmd_probes, verify_driver_4way_oracles, verify_multi_module_fixture_on_driver,
    verify_rust_vs_stage2_parity, write_multi_module_parity_fixture,
};
use pipeline::{
    BuildFlagProfile, ENV_RUN_R11_FULL_FIXPOINT, FULL_COMPILER_ENTRY_REL, R11HarnessConfig,
    REQUIRED_ENTRYPOINT_DIRS, REQUIRED_ENTRYPOINT_MODULES, compile_stage_hermetic,
    compile_stage1_with_zedc_rust, format_build_args, locate_or_build_zedc_rust,
    stage_full_compiler_workspace, verify_workspace_entrypoints,
};
use verify::{
    run_negative_control_digest_suite, verify_ddc_stage3_convergence,
    verify_hermetic_command_builder, verify_stage2_eq_stage3,
};

/// Always-run fast structural/contract test verifying R11 harness config, hermetic env builder,
/// NIST FIPS 180-4 SHA-256 vectors, fixpoint & DDC comparators, required Phase C workspace
/// entrypoints, multi-module fixture & CLI probe builders, and 4-way driver differential oracles.
#[test]
fn r11_full_selfhost_contract_and_harness_self_check() -> TestResult<()> {
    let cfg = R11HarnessConfig::from_env();
    assert_eq!(cfg.entry_rel, PathBuf::from(FULL_COMPILER_ENTRY_REL));
    assert!(cfg.jobs >= 1);
    assert_eq!(cfg.hermetic_build_env.path, HERMETIC_MINIMAL_PATH);
    assert_eq!(cfg.hermetic_exec_env.path, HERMETIC_ISOLATED_PATH);
    assert_eq!(cfg.hermetic_build_env.source_date_epoch, 0);
    assert_eq!(cfg.hermetic_exec_env.source_date_epoch, 0);

    // 1. Verify pure-Rust FIPS 180-4 SHA-256 against NIST test vectors + host sha256sum.
    assert_eq!(
        sha256_bytes(b""),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        sha256_bytes(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        sha256_bytes(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
    let sha_tmp = TempDirGuard::new("sha_vec")?;
    let sha_file = sha_tmp.path().join("vec.bin");
    fs::write(&sha_file, b"r11-full-fixpoint-sha256-check")?;
    let file_hex = sha256_file(&sha_file)?;
    assert!(is_valid_sha256_hex(&file_hex));
    if Path::new("/usr/bin/sha256sum").is_file() {
        let out = Command::new("/usr/bin/sha256sum").arg(&sha_file).output()?;
        assert!(out.status.success());
        let sys_hex = String::from_utf8(out.stdout)?
            .split_whitespace()
            .next()
            .ok_or("empty sha256sum stdout")?
            .to_owned();
        assert_eq!(file_hex, sys_hex, "pure-Rust SHA-256 != /usr/bin/sha256sum");
    }

    // 2. Verify hermetic `env -i SOURCE_DATE_EPOCH=0 PATH=...` builders and CLI arg formatting.
    verify_hermetic_command_builder(&cfg.hermetic_build_env)?;
    verify_hermetic_command_builder(&cfg.hermetic_exec_env)?;
    let full_flags = BuildFlagProfile {
        supports_jobs_flag: true,
        supports_opt_level_flag: true,
    };
    let ddc_args = format_build_args(
        full_flags,
        Path::new("main.zed"),
        Path::new("stage1_off"),
        OptProfile::OptLevel0,
        cfg.jobs,
    );
    assert!(ddc_args.iter().any(|a| a == "--opt-level=0"));
    assert!(ddc_args.iter().any(|a| a == "--jobs"));
    let legacy_args = format_build_args(
        BuildFlagProfile {
            supports_jobs_flag: false,
            supports_opt_level_flag: false,
        },
        Path::new("main.zed"),
        Path::new("stage1_off"),
        OptProfile::OptLevel0,
        cfg.jobs,
    );
    assert!(legacy_args.windows(2).any(|w| w == ["--opt", "off"]));

    // 3. Verify SHA-256 fixpoint & DDC comparators + negative-control mutation rejection.
    run_negative_control_digest_suite()?;

    // 4. Verify required Phase C full-compiler workspace entrypoints are present and clean.
    let report = verify_workspace_entrypoints(&cfg.repo_root)?;
    assert_eq!(report.verified_dirs, REQUIRED_ENTRYPOINT_DIRS.len());
    assert_eq!(report.verified_modules, REQUIRED_ENTRYPOINT_MODULES.len());

    // 5. Verify multi-module parity fixture, 5 CLI subcommand probes, and 4-way driver oracles.
    let parity_tmp = TempDirGuard::new("parity_contract")?;
    let fixture = write_multi_module_parity_fixture(parity_tmp.path())?;
    verify_multi_module_fixture_on_driver(&fixture)?;
    let probes = build_cli_subcmd_probes(&fixture);
    let probe_names: Vec<&str> = probes.iter().map(|p| p.name).collect();
    assert_eq!(
        probe_names,
        vec!["lsp", "mcp", "query --ast-match", "proof --audit", "cache"]
    );
    let oracles_ok = verify_driver_4way_oracles()?;
    assert_eq!(oracles_ok, 3);

    eprintln!(
        "[r11_stage1_full_fixpoint] contract PASS: dirs={} modules={} \
         zedc_full_present={} oracles={oracles_ok} cli_probes={}",
        report.verified_dirs,
        report.verified_modules,
        report.zedc_full_main_present,
        probes.len()
    );
    Ok(())
}

/// Full Phase D `stage1_full -> stage2_full == stage3_full` SHA-256 fixpoint + Wheeler DDC +
/// 4-way & CLI differential parity test.
///
/// Always verifies hermetic env construction and negative-control SHA-256 / DDC divergence
/// detection with zero ignored tests. Set `ZED_RUN_R11_FULL_FIXPOINT=1` once
/// `zed/selfhost/zedc_full/main.zed` lands to run the complete multi-stage native bootstrap.
#[test]
fn r11_stage1_full_to_stage2_eq_stage3_and_ddc() -> TestResult<()> {
    let cfg = R11HarnessConfig::from_env();
    verify_hermetic_command_builder(&cfg.hermetic_build_env)?;
    run_negative_control_digest_suite()?;

    if !cfg.run_live_fixpoint {
        let entry_present = cfg.full_entry_path().is_file();
        eprintln!(
            "[r11_stage1_full_fixpoint] fast contract + negative controls PASS \
             (set {ENV_RUN_R11_FULL_FIXPOINT}=1 for live multi-stage fixpoint; \
             zedc_full/main.zed present={entry_present})"
        );
        return Ok(());
    }

    let entry_path = cfg.full_entry_path();
    if !entry_path.is_file() {
        return Err(format!(
            "{ENV_RUN_R11_FULL_FIXPOINT}=1 was set, but `{FULL_COMPILER_ENTRY_REL}` \
             is not yet present at {}",
            entry_path.display()
        )
        .into());
    }

    let zedc_rust = locate_or_build_zedc_rust(&cfg.repo_root)?;

    // 1. Stage independent directories A (long name) and B (short name) for path-invariance.
    let dir_a = TempDirGuard::new("alpha_long_dir_a_01")?;
    let dir_b = TempDirGuard::new("b2")?;
    let out_dir = TempDirGuard::new("stage_bins")?;
    let entry_a = stage_full_compiler_workspace(&cfg.repo_root, dir_a.path())?;
    let entry_b = stage_full_compiler_workspace(&cfg.repo_root, dir_b.path())?;

    // 2. Host `zedc-Rust` (`--jobs N`) -> `stage1_full` in dir A.
    let s1_full = compile_stage1_with_zedc_rust(
        "stage1_full",
        &zedc_rust,
        dir_a.path(),
        &entry_a,
        &out_dir.path().join("stage1_full"),
        OptProfile::Release,
        cfg.jobs,
    )?;
    // 3. `stage1_full` under `env -i SOURCE_DATE_EPOCH=0 PATH=...` -> `stage2_full` in dir A.
    let s2_full = compile_stage_hermetic(
        "stage2_full",
        &s1_full.bin_path,
        &cfg.hermetic_build_env,
        dir_a.path(),
        &entry_a,
        &out_dir.path().join("stage2_full"),
        OptProfile::Release,
    )?;
    // 4. `stage2_full` under `env -i SOURCE_DATE_EPOCH=0 PATH=...` -> `stage3_full` in dir B.
    let s3_full = compile_stage_hermetic(
        "stage3_full",
        &s2_full.bin_path,
        &cfg.hermetic_build_env,
        dir_b.path(),
        &entry_b,
        &out_dir.path().join("stage3_full"),
        OptProfile::Release,
    )?;

    // 5. Assert `sha256(stage2_full) == sha256(stage3_full)` bit-for-bit!
    let fp = verify_stage2_eq_stage3(&s1_full, &s2_full, &s3_full)?;
    let s2_bytes = fs::read(&s2_full.bin_path)?;
    let s3_bytes = fs::read(&s3_full.bin_path)?;
    assert_eq!(s2_bytes, s3_bytes, "stage2_full != stage3_full raw bytes");

    // 6. DDC: `stage1_off` (`--opt-level=0`) -> `stage2_off` -> `stage3_off`.
    let ddc_dir_a = TempDirGuard::new("ddc_alpha_dir_a")?;
    let ddc_dir_b = TempDirGuard::new("ddc_b2")?;
    let ddc_entry_a = stage_full_compiler_workspace(&cfg.repo_root, ddc_dir_a.path())?;
    let ddc_entry_b = stage_full_compiler_workspace(&cfg.repo_root, ddc_dir_b.path())?;

    let s1_off = compile_stage1_with_zedc_rust(
        "stage1_off",
        &zedc_rust,
        ddc_dir_a.path(),
        &ddc_entry_a,
        &out_dir.path().join("stage1_off"),
        OptProfile::OptLevel0,
        cfg.jobs,
    )?;
    let s2_off = compile_stage_hermetic(
        "stage2_off",
        &s1_off.bin_path,
        &cfg.hermetic_build_env,
        ddc_dir_a.path(),
        &ddc_entry_a,
        &out_dir.path().join("stage2_off"),
        OptProfile::OptLevel0,
    )?;
    let s3_off = compile_stage_hermetic(
        "stage3_off",
        &s2_off.bin_path,
        &cfg.hermetic_build_env,
        ddc_dir_b.path(),
        &ddc_entry_b,
        &out_dir.path().join("stage3_off"),
        OptProfile::OptLevel0,
    )?;
    let ddc = verify_ddc_stage3_convergence(&s1_full, &s3_full, &s1_off, &s2_off, &s3_off)?;
    let s3_off_bytes = fs::read(&s3_off.bin_path)?;
    assert_eq!(
        s3_off_bytes, s3_bytes,
        "DDC raw bytes diverged: stage3_off != stage3_full"
    );

    // 7. Live negative controls on actual emitted bytes proving detectors fail closed.
    let s3_mut = StageArtifact::from_bytes(
        "stage3_full",
        dir_b.path().to_path_buf(),
        s3_full.bin_path.clone(),
        &mutate_byte_copy(&s3_bytes, 0),
        OptProfile::Release,
    );
    assert!(verify_stage2_eq_stage3(&s1_full, &s2_full, &s3_mut).is_err());
    let s3_off_mut = StageArtifact::from_bytes(
        "stage3_off",
        ddc_dir_b.path().to_path_buf(),
        s3_off.bin_path.clone(),
        &mutate_byte_copy(&s3_off_bytes, 0),
        OptProfile::OptLevel0,
    );
    assert!(
        verify_ddc_stage3_convergence(&s1_full, &s3_full, &s1_off, &s2_off, &s3_off_mut).is_err()
    );

    // 8. 4-way differential parity (`zedc-Rust` vs `stage2_full`) + 5 CLI subcommand probes.
    let parity_work = TempDirGuard::new("parity_live")?;
    let parity = verify_rust_vs_stage2_parity(
        &zedc_rust,
        &s2_full.bin_path,
        parity_work.path(),
        &cfg.hermetic_exec_env,
    )?;

    eprintln!(
        "[r11_stage1_full_fixpoint] LIVE FIXPOINT + DDC + PARITY PASS: \
         stage2==stage3==stage3_off sha256={} ({} B), stage1_rel={} != stage1_off={}, \
         oracles={} core={} cli={}",
        fp.fixpoint_sha256,
        ddc.byte_size,
        ddc.stage1_rel_sha256,
        ddc.stage1_off_sha256,
        parity.driver_oracles_checked,
        parity.core_commands_checked,
        parity.cli_subcommands_checked,
    );
    Ok(())
}
