//! Phase D R11 workspace entrypoint contract verification, harness configuration,
//! `zedc-Rust` discovery, and hermetic multi-stage compiler build runners.

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::crypto::{HermeticEnvSpec, OptProfile, StageArtifact, TestResult, sha256_file};
use crate::verify::{audit_compiler_elf, check_no_host_path_leaks};

/// Environment variable enabling the full multi-stage binary execution & DDC fixpoint.
pub const ENV_RUN_R11_FULL_FIXPOINT: &str = "ZED_RUN_R11_FULL_FIXPOINT";

/// Environment variable overriding parallel compiler worker count (`--jobs N`).
pub const ENV_COMPILE_JOBS: &str = "ZED_COMPILE_JOBS";

/// Workspace-relative entrypoint for the Phase C assembled pure-Zed full compiler.
pub const FULL_COMPILER_ENTRY_REL: &str = "zed/selfhost/zedc_full/main.zed";

/// Maximum permitted LOC per `.zed` module under workspace hygiene rules.
const MAX_ZED_MODULE_LOC: usize = 500;

/// Default parallel worker count for host `zedc-Rust` builds (`--jobs N`).
const DEFAULT_R11_JOBS: usize = 4;

/// Required full-compiler workspace entrypoint directories verified before `zedc_full` lands.
pub const REQUIRED_ENTRYPOINT_DIRS: &[&str] = &[
    "zed/selfhost/verify/pipeline_full",
    "zed/selfhost/codegen/pipeline_full",
    "zed/selfhost/driver/par_pipeline",
    "zed/selfhost/zedc/cli_tools_wire",
    "zed/selfhost/zedc/diff_harness",
];

/// Required full-compiler `.zed` entrypoint modules verified by the always-run contract test.
pub const REQUIRED_ENTRYPOINT_MODULES: &[&str] = &[
    "zed/selfhost/verify/pipeline_full/inputs.zed",
    "zed/selfhost/verify/pipeline_full/policy.zed",
    "zed/selfhost/verify/pipeline_full/runner.zed",
    "zed/selfhost/verify/pipeline_full/stage_memory_rc.zed",
    "zed/selfhost/verify/pipeline_full/stage_numeric_cost.zed",
    "zed/selfhost/verify/pipeline_full/stage_opt_core.zed",
    "zed/selfhost/verify/pipeline_full/stage_opt_fusion.zed",
    "zed/selfhost/codegen/pipeline_full/analysis_plan.zed",
    "zed/selfhost/codegen/pipeline_full/artifact_plan.zed",
    "zed/selfhost/codegen/pipeline_full/lower_bridge.zed",
    "zed/selfhost/codegen/pipeline_full/target_cfg.zed",
    "zed/selfhost/driver/par_pipeline/rc_par_plan.zed",
    "zed/selfhost/driver/par_pipeline/release_schedule.zed",
    "zed/selfhost/zedc/cli_tools_wire/lsp_and_query_dispatch.zed",
    "zed/selfhost/zedc/cli_tools_wire/router.zed",
    "zed/selfhost/zedc/cli_tools_wire/subcmd_types.zed",
    "zed/selfhost/zedc/cli_tools_wire/trust_and_cache_dispatch.zed",
    "zed/selfhost/zedc/diff_harness/fixpoint.zed",
    "zed/selfhost/zedc/diff_harness/four_way.zed",
    "zed/selfhost/zedc/diff_harness/report.zed",
];

/// Configuration resolved for one R11 full-compiler fixpoint & DDC test run.
#[derive(Clone, Debug)]
pub struct R11HarnessConfig {
    /// Repository root directory (`crates/zed-driver/../..`).
    pub repo_root: PathBuf,
    /// Workspace-relative entrypoint (`zed/selfhost/zedc_full/main.zed`).
    pub entry_rel: PathBuf,
    /// Parallel worker job count (`--jobs N` / `ZED_COMPILE_JOBS`).
    pub jobs: usize,
    /// True iff `ZED_RUN_R11_FULL_FIXPOINT=1` is set in the environment.
    pub run_live_fixpoint: bool,
    /// Hermetic environment for stage builds (`env -i SOURCE_DATE_EPOCH=0 PATH=/usr/bin:/bin`).
    pub hermetic_build_env: HermeticEnvSpec,
    /// Strictly isolated environment (`env -i SOURCE_DATE_EPOCH=0 PATH=/nonexistent`).
    pub hermetic_exec_env: HermeticEnvSpec,
}

impl R11HarnessConfig {
    /// Resolves `R11HarnessConfig` from workspace compile-time paths and process environment.
    pub fn from_env() -> Self {
        let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
        let jobs = std::env::var(ENV_COMPILE_JOBS)
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .filter(|&n| n >= 1)
            .unwrap_or(DEFAULT_R11_JOBS);
        let run_live_fixpoint = std::env::var(ENV_RUN_R11_FULL_FIXPOINT)
            .ok()
            .is_some_and(|v| v.trim() == "1");
        Self {
            repo_root,
            entry_rel: PathBuf::from(FULL_COMPILER_ENTRY_REL),
            jobs,
            run_live_fixpoint,
            hermetic_build_env: HermeticEnvSpec::for_build(jobs),
            hermetic_exec_env: HermeticEnvSpec::isolated(jobs),
        }
    }

    /// Returns the full path to `zed/selfhost/zedc_full/main.zed` inside the workspace.
    pub fn full_entry_path(&self) -> PathBuf {
        self.repo_root.join(&self.entry_rel)
    }
}

/// Summary produced by verifying required full-compiler entrypoints in the workspace.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorkspaceContractReport {
    /// Number of required entrypoint directories verified present.
    pub verified_dirs: usize,
    /// Number of required `.zed` entrypoint modules verified non-empty and `<= 500` LOC.
    pub verified_modules: usize,
    /// Conditional status of `zed/selfhost/zedc_full/main.zed` (false before Phase C merge).
    pub zedc_full_main_present: bool,
}

/// Verifies all required Phase C full-compiler entrypoints exist and satisfy hygiene caps.
pub fn verify_workspace_entrypoints(repo_root: &Path) -> Result<WorkspaceContractReport, String> {
    for rel_dir in REQUIRED_ENTRYPOINT_DIRS {
        let dir = repo_root.join(rel_dir);
        if !dir.is_dir() {
            return Err(format!("missing required entrypoint directory `{rel_dir}`"));
        }
    }
    for rel_mod in REQUIRED_ENTRYPOINT_MODULES {
        let path = repo_root.join(rel_mod);
        let src = fs::read_to_string(&path)
            .map_err(|e| format!("missing required entrypoint `{rel_mod}`: {e}"))?;
        if src.trim().is_empty() {
            return Err(format!("required entrypoint `{rel_mod}` is empty"));
        }
        let loc = src.lines().count();
        if loc > MAX_ZED_MODULE_LOC {
            return Err(format!(
                "entrypoint `{rel_mod}` has {loc} LOC (> {MAX_ZED_MODULE_LOC})"
            ));
        }
    }
    Ok(WorkspaceContractReport {
        verified_dirs: REQUIRED_ENTRYPOINT_DIRS.len(),
        verified_modules: REQUIRED_ENTRYPOINT_MODULES.len(),
        zedc_full_main_present: repo_root.join(FULL_COMPILER_ENTRY_REL).is_file(),
    })
}

/// CLI flag capability profile detected from `<compiler> build --help`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BuildFlagProfile {
    /// Compiler `build` subcommand accepts explicit `--jobs <N>`.
    pub supports_jobs_flag: bool,
    /// Compiler `build` subcommand accepts `--opt-level=0` (otherwise uses `--opt off`).
    pub supports_opt_level_flag: bool,
}

/// Probes `<compiler> build --help` to detect supported `--jobs` / `--opt-level` flags.
pub fn probe_build_flags(compiler: &Path) -> BuildFlagProfile {
    let text = Command::new(compiler)
        .args(["build", "--help"])
        .output()
        .map(|o| {
            format!(
                "{}\n{}",
                String::from_utf8_lossy(&o.stdout),
                String::from_utf8_lossy(&o.stderr)
            )
        })
        .unwrap_or_default();
    BuildFlagProfile {
        supports_jobs_flag: text.contains("--jobs"),
        supports_opt_level_flag: text.contains("--opt-level"),
    }
}

/// Formats deterministic `build` CLI arguments for `entry -> out_bin` under `opt` and `jobs`.
pub fn format_build_args(
    flags: BuildFlagProfile,
    entry: &Path,
    out_bin: &Path,
    opt: OptProfile,
    jobs: usize,
) -> Vec<String> {
    let mut args = vec![
        "build".to_owned(),
        "--dot-assign".to_owned(),
        "--strip".to_owned(),
        "--no-dwarf".to_owned(),
    ];
    match opt {
        OptProfile::Release => {
            args.push("--opt".to_owned());
            args.push("release".to_owned());
        }
        OptProfile::OptLevel0 => {
            if flags.supports_opt_level_flag {
                args.push("--opt-level=0".to_owned());
            } else {
                args.push("--opt".to_owned());
                args.push("off".to_owned());
            }
        }
    }
    if flags.supports_jobs_flag {
        args.push("--jobs".to_owned());
        args.push(jobs.to_string());
    }
    args.push(entry.to_string_lossy().into_owned());
    args.push("-o".to_owned());
    args.push(out_bin.to_string_lossy().into_owned());
    args
}

/// Locates an existing `zedc` binary or builds `zedc` offline in the current workspace.
pub fn locate_or_build_zedc_rust(repo_root: &Path) -> TestResult<PathBuf> {
    if let Ok(p) = std::env::var("CARGO_BIN_EXE_zedc") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Ok(pb);
        }
    }
    let exe = std::env::current_exe()?;
    for anc in exe.ancestors().skip(1) {
        let cand = anc.join("zedc");
        if cand.is_file() {
            return Ok(cand);
        }
    }
    let out = Command::new("cargo")
        .current_dir(repo_root)
        .args(["build", "--offline", "-p", "zedc", "--bin", "zedc"])
        .output()?;
    if !out.status.success() {
        return Err(format!(
            "failed to build zedc-Rust offline:\n{}",
            String::from_utf8_lossy(&out.stderr)
        )
        .into());
    }
    let target_dir = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root.join("build/cargo"));
    let cand = target_dir.join("debug/zedc");
    if !cand.is_file() {
        return Err(format!("missing zedc-Rust binary at {}", cand.display()).into());
    }
    Ok(cand)
}

fn copy_tree(src: &Path, dst: &Path) -> TestResult<()> {
    fs::create_dir_all(dst)?;
    let mut entries: Vec<PathBuf> = fs::read_dir(src)?
        .map(|e| e.map(|x| x.path()))
        .collect::<Result<_, _>>()?;
    entries.sort();
    for path in entries {
        let name = path.file_name().ok_or("missing file name during copy")?;
        let target = dst.join(name);
        if path.is_dir() {
            copy_tree(&path, &target)?;
        } else {
            fs::copy(&path, &target)?;
        }
    }
    Ok(())
}

/// Copies `zed/selfhost/` (and `zed/backend/` if present) into an independent workspace dir.
pub fn stage_full_compiler_workspace(repo_root: &Path, dest: &Path) -> TestResult<PathBuf> {
    copy_tree(&repo_root.join("zed/selfhost"), &dest.join("zed/selfhost"))?;
    let backend_src = repo_root.join("zed/backend");
    if backend_src.is_dir() {
        copy_tree(&backend_src, &dest.join("zed/backend"))?;
    }
    let staged_entry = dest.join(FULL_COMPILER_ENTRY_REL);
    if !staged_entry.is_file() {
        return Err(format!(
            "staged full compiler entrypoint missing at {}",
            staged_entry.display()
        )
        .into());
    }
    Ok(staged_entry)
}

/// Compiles `staged_entry` into `out_bin` using host `zedc-Rust` (`--jobs N` / `ZED_COMPILE_JOBS`).
pub fn compile_stage1_with_zedc_rust(
    stage_name: &str,
    zedc_rust: &Path,
    workdir: &Path,
    staged_entry: &Path,
    out_bin: &Path,
    opt: OptProfile,
    jobs: usize,
) -> TestResult<StageArtifact> {
    let flags = probe_build_flags(zedc_rust);
    let args = format_build_args(flags, staged_entry, out_bin, opt, jobs);
    let jobs_str = jobs.to_string();
    let out = Command::new(zedc_rust)
        .current_dir(workdir)
        .env("SOURCE_DATE_EPOCH", "0")
        .env(ENV_COMPILE_JOBS, &jobs_str)
        .env("ZED_CODEGEN_THREADS", &jobs_str)
        .args(&args)
        .output()?;
    if !out.status.success() {
        return Err(format!(
            "[{stage_name}] host zedc-Rust ({}) build failed ({:?}):\nstdout:\n{}\nstderr:\n{}",
            opt.label(),
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        )
        .into());
    }
    let elf = fs::read(out_bin)?;
    audit_compiler_elf(stage_name, &elf)?;
    StageArtifact::from_file(
        stage_name,
        workdir.to_path_buf(),
        out_bin.to_path_buf(),
        opt,
    )
}

/// Compiles `staged_entry` using `parent_bin` under strict `env -i SOURCE_DATE_EPOCH=0 PATH=...`.
pub fn compile_stage_hermetic(
    stage_name: &str,
    parent_bin: &Path,
    hermetic: &HermeticEnvSpec,
    workdir: &Path,
    staged_entry: &Path,
    out_bin: &Path,
    opt: OptProfile,
) -> TestResult<StageArtifact> {
    let parent_before = sha256_file(parent_bin)?;
    let flags = probe_build_flags(parent_bin);
    let args = format_build_args(
        flags,
        staged_entry,
        out_bin,
        OptProfile::Release,
        hermetic.jobs,
    );
    let mut cmd = hermetic.build_command(parent_bin, workdir, &args)?;
    let out = cmd.output()?;
    if !out.status.success() {
        return Err(format!(
            "[{stage_name}] hermetic self-compile failed ({:?}):\nstdout:\n{}\nstderr:\n{}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        )
        .into());
    }
    let parent_after = sha256_file(parent_bin)?;
    if parent_before != parent_after {
        return Err(format!("[{stage_name}] parent compiler mutated on disk").into());
    }
    let elf = fs::read(out_bin)?;
    audit_compiler_elf(stage_name, &elf)?;
    if let Some(dir_tag) = workdir.file_name().and_then(|s| s.to_str()) {
        check_no_host_path_leaks(stage_name, &elf, &[dir_tag.as_bytes()])?;
    }
    StageArtifact::from_file(
        stage_name,
        workdir.to_path_buf(),
        out_bin.to_path_buf(),
        opt,
    )
}
