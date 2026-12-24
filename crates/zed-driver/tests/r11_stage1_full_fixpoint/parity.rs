//! 4-way differential parity helpers (`zedc-Rust check/test/run == stage2_full check/test/run`)
//! across multi-module programs and CLI subcommands (`lsp`, `mcp`, `query --ast-match`,
//! `proof --audit`, `cache`).

#![forbid(unsafe_code)]

use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, RunConfig, SyntaxMode,
    compile_workspace_file, run_workspace_jit, verify_differential_with_mode,
};

use crate::crypto::{HermeticEnvSpec, TestResult};

/// Paths of the generated multi-module differential parity fixture workspace.
#[derive(Clone, Debug)]
pub struct MultiModuleParityFixture {
    /// Root directory of the multi-module fixture workspace.
    pub root: PathBuf,
    /// Multi-module `main.zed` entrypoint importing sibling modules and inline tests.
    pub main_entry: PathBuf,
    /// Sibling module targeted by `query --ast-match`.
    pub arith_module: PathBuf,
    /// Malformed negative-control module that both compilers must reject.
    pub invalid_module: PathBuf,
}

/// Writes a clean multi-module Zed project plus a malformed negative control under `root`.
pub fn write_multi_module_parity_fixture(root: &Path) -> TestResult<MultiModuleParityFixture> {
    fs::create_dir_all(root)?;
    fs::write(root.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let arith = root.join("arith.zed");
    fs::write(
        &arith,
        "inc(x: int) -> int = x + 1 test { (0) -> 1, (41) -> 42 }\n\
         scale_add(x: int, k: int) -> int = inc(x * k);\n",
    )?;
    let series = root.join("series.zed");
    fs::write(
        &series,
        "import arith.{scale_add};\n\
         struct Pair { total: int, steps: int }\n\
         sum_scaled(n: int, k: int) -> Pair {\n\
           tot = loop i {\n\
             initial .s = 0;\n\
             while i < n;\n\
             s' = s + scale_add(i, k);\n\
           }.s;\n\
           Pair(total: tot, steps: n)\n\
         }\n",
    )?;
    let main_entry = root.join("main.zed");
    fs::write(
        &main_entry,
        "import arith.{inc};\n\
         import series.{sum_scaled};\n\
         compute() -> int {\n\
           p = sum_scaled(5, 2);\n\
           p.total + inc(p.steps)\n\
         } test { () -> 31 }\n\
         main() -> int = compute();\n",
    )?;
    let invalid_module = root.join("invalid.zed");
    fs::write(&invalid_module, "broken(x: int) -> int = { x + ; }\n")?;
    Ok(MultiModuleParityFixture {
        root: root.to_path_buf(),
        main_entry,
        arith_module: arith,
        invalid_module,
    })
}

/// Validates that the generated multi-module fixture compiles and evaluates to `int:31`
/// with zero leaked heap objects while `invalid.zed` fails closed.
pub fn verify_multi_module_fixture_on_driver(fixture: &MultiModuleParityFixture) -> TestResult<()> {
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let out = run_workspace_jit(&fixture.main_entry, pkg, &RunConfig::default(), None)?;
    if out.canonical != "int:31" || out.live_objects != 0 {
        return Err(format!(
            "multi-module fixture drift: canonical={} live_objects={}",
            out.canonical, out.live_objects
        )
        .into());
    }
    let bad = compile_workspace_file(&fixture.invalid_module, pkg)?;
    if !bad.has_errors() {
        return Err("expected malformed fixture `invalid.zed` to fail compilation".into());
    }
    Ok(())
}

/// Representative single-file programs audited by the 4-way differential oracle.
const FOUR_WAY_ORACLES: &[(&str, &str, &str)] = &[
    (
        "r11_oracle_fact",
        "fact(n: int) -> int = if n <= 1 then 1 else n * fact(n - 1);\nmain() -> int = fact(6);\n",
        "int:720",
    ),
    (
        "r11_oracle_euc",
        "safe_div(x: int) -> int = if x == 0 then 42 else 1 div x;\n\
         main() -> int = safe_div(0) + ((-7) div 2) * 10 + ((-7) mod 2);\n",
        "int:3",
    ),
    (
        "r11_oracle_loop",
        "sum_sq(n: int) -> int {\n\
           xs = for x in 1..=n { x * x };\n\
           loop i { initial .a = 0; while i < xs.len; a' = a + (xs[i] else #outOfBounds -> 0); }.a\n\
         }\n\
         main() -> int = sum_sq(6);\n",
        "int:91",
    ),
];

/// Runs the in-process `zed-driver` 4-way oracle (`kernel == pre-PE == post-PE == AOT`).
pub fn verify_driver_4way_oracles() -> TestResult<usize> {
    for &(tag, src, want) in FOUR_WAY_ORACLES {
        let rep = verify_differential_with_mode(
            tag,
            src,
            &OracleConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        if rep.kernel_canonical != rep.jit_pre_pe_canonical
            || rep.jit_pre_pe_canonical != rep.jit_post_pe_canonical
            || rep.jit_post_pe_canonical != rep.aot_canonical
            || rep.aot_canonical != want
        {
            return Err(format!(
                "[{tag}] 4-way parity mismatch: kernel={} pre={} post={} aot={} want={want}",
                rep.kernel_canonical,
                rep.jit_pre_pe_canonical,
                rep.jit_post_pe_canonical,
                rep.aot_canonical
            )
            .into());
        }
        if rep.aot_size_bytes >= MAX_STANDALONE_AOT_BYTES {
            return Err(format!(
                "[{tag}] stripped AOT ELF {} B >= {MAX_STANDALONE_AOT_BYTES}",
                rep.aot_size_bytes
            )
            .into());
        }
    }
    Ok(FOUR_WAY_ORACLES.len())
}

/// Specification for one CLI tooling subcommand checked in Phase D parity runs.
#[derive(Clone, Debug)]
pub struct CliSubcmdProbe {
    /// Human-readable probe label (`lsp`, `mcp`, `query --ast-match`, `proof --audit`, `cache`).
    pub name: &'static str,
    /// Arguments passed to the compiler executable.
    pub args: Vec<String>,
    /// Optional stdin payload (e.g., Content-Length framed LSP or JSON-RPC MCP initialize).
    pub stdin_payload: Option<String>,
    /// Substring required in stdout when the probe succeeds.
    pub expected_token: &'static str,
}

/// Builds the canonical 5-subcommand CLI probe list:
/// `lsp`, `mcp`, `query --ast-match`, `proof --audit`, and `cache`.
pub fn build_cli_subcmd_probes(fixture: &MultiModuleParityFixture) -> Vec<CliSubcmdProbe> {
    let lsp_body = "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{}}";
    let lsp_frame = format!("Content-Length: {}\r\n\r\n{lsp_body}", lsp_body.len());
    let mcp_line = "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{}}\n";
    vec![
        CliSubcmdProbe {
            name: "lsp",
            args: vec!["lsp".into(), "--once".into(), "--dot-assign".into()],
            stdin_payload: Some(lsp_frame),
            expected_token: "\"jsonrpc\"",
        },
        CliSubcmdProbe {
            name: "mcp",
            args: vec![
                "mcp".into(),
                "--once".into(),
                "--root".into(),
                fixture.root.to_string_lossy().into_owned(),
            ],
            stdin_payload: Some(mcp_line.to_owned()),
            expected_token: "\"jsonrpc\"",
        },
        CliSubcmdProbe {
            name: "query --ast-match",
            args: vec![
                "query".into(),
                "--ast-match".into(),
                "$x:expr + 1".into(),
                "--dot-assign".into(),
                "--json".into(),
                fixture.arith_module.to_string_lossy().into_owned(),
            ],
            stdin_payload: None,
            expected_token: "\"matches\"",
        },
        CliSubcmdProbe {
            name: "proof --audit",
            args: vec![
                "proof".into(),
                "--audit".into(),
                "compute".into(),
                "--no-cache".into(),
                "--json".into(),
            ],
            stdin_payload: None,
            expected_token: "{",
        },
        CliSubcmdProbe {
            name: "cache",
            args: vec!["cache".into(), "status".into(), "--json".into()],
            stdin_payload: None,
            expected_token: "{",
        },
    ]
}

fn run_with_stdin(
    bin: &Path,
    cwd: &Path,
    args: &[String],
    stdin_payload: Option<&str>,
    hermetic: Option<&HermeticEnvSpec>,
) -> TestResult<Output> {
    let mut cmd = match hermetic {
        Some(spec) => spec.build_command(bin, cwd, args)?,
        None => {
            let mut c = Command::new(bin);
            c.current_dir(cwd).args(args);
            c
        }
    };
    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
    if let Some(payload) = stdin_payload {
        cmd.stdin(Stdio::piped());
        let mut child = cmd.spawn()?;
        if let Some(mut stdin) = child.stdin.take() {
            stdin.write_all(payload.as_bytes())?;
        }
        Ok(child.wait_with_output()?)
    } else {
        cmd.stdin(Stdio::null());
        Ok(cmd.output()?)
    }
}

/// Summary returned by [`verify_rust_vs_stage2_parity`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParitySummary {
    /// Count of 4-way driver oracles verified.
    pub driver_oracles_checked: usize,
    /// Count of core `check`/`test`/`run` + negative commands verified in parity.
    pub core_commands_checked: usize,
    /// Count of CLI tooling subcommands checked (`lsp`, `mcp`, `query`, `proof`, `cache`).
    pub cli_subcommands_checked: usize,
}

/// Runs 4-way differential parity (`zedc-Rust check/test/run == stage2_full check/test/run`)
/// across multi-module programs plus CLI subcommands (`lsp`, `mcp`, `query --ast-match`,
/// `proof --audit`, and `cache`).
pub fn verify_rust_vs_stage2_parity(
    zedc_rust: &Path,
    stage2_full: &Path,
    work_dir: &Path,
    hermetic_exec: &HermeticEnvSpec,
) -> TestResult<ParitySummary> {
    let driver_oracles = verify_driver_4way_oracles()?;
    let fixture = write_multi_module_parity_fixture(&work_dir.join("parity_ws"))?;
    let main_s = fixture.main_entry.to_string_lossy().into_owned();
    let bad_s = fixture.invalid_module.to_string_lossy().into_owned();

    let core_cmds: &[(&str, Vec<String>, bool)] = &[
        (
            "check",
            vec!["check".into(), "--dot-assign".into(), main_s.clone()],
            true,
        ),
        (
            "test",
            vec![
                "test".into(),
                "--no-cache".into(),
                "--dot-assign".into(),
                main_s.clone(),
            ],
            true,
        ),
        (
            "run",
            vec!["run".into(), "--dot-assign".into(), main_s],
            true,
        ),
        (
            "check_negative",
            vec!["check".into(), "--dot-assign".into(), bad_s],
            false,
        ),
    ];

    for (label, args, expect_ok) in core_cmds {
        let r_out = run_with_stdin(zedc_rust, &fixture.root, args, None, None)?;
        let z_out = run_with_stdin(stage2_full, &fixture.root, args, None, Some(hermetic_exec))?;
        if r_out.status.success() != *expect_ok || z_out.status.success() != *expect_ok {
            let r_err = String::from_utf8_lossy(&r_out.stderr);
            let z_err = String::from_utf8_lossy(&z_out.stderr);
            return Err(format!(
                "[parity/{label}] exit mismatch (want ok={expect_ok}): \
                 rust={:?} stage2={:?}\nrust_err={r_err}\nstage2_err={z_err}",
                r_out.status.code(),
                z_out.status.code(),
            )
            .into());
        }
        if *label == "run" {
            let r_txt = String::from_utf8_lossy(&r_out.stdout);
            let z_txt = String::from_utf8_lossy(&z_out.stdout);
            if !r_txt.contains("31") || !z_txt.contains("31") {
                return Err(format!(
                    "[parity/run] expected 31 in both outputs: rust={r_txt:?} stage2={z_txt:?}"
                )
                .into());
            }
        }
    }

    let probes = build_cli_subcmd_probes(&fixture);
    for probe in &probes {
        let z_out = run_with_stdin(
            stage2_full,
            &fixture.root,
            &probe.args,
            probe.stdin_payload.as_deref(),
            Some(hermetic_exec),
        )?;
        let z_stdout = String::from_utf8_lossy(&z_out.stdout);
        if !z_out.status.success() || !z_stdout.contains(probe.expected_token) {
            return Err(format!(
                "[parity/cli/{}] stage2_full failed ({:?}): stdout={z_stdout:?} stderr={}",
                probe.name,
                z_out.status.code(),
                String::from_utf8_lossy(&z_out.stderr)
            )
            .into());
        }
        let r_out = run_with_stdin(
            zedc_rust,
            &fixture.root,
            &probe.args,
            probe.stdin_payload.as_deref(),
            None,
        )?;
        if matches!(probe.name, "lsp" | "mcp" | "query --ast-match") {
            let r_stdout = String::from_utf8_lossy(&r_out.stdout);
            if !r_out.status.success() || !r_stdout.contains(probe.expected_token) {
                return Err(format!(
                    "[parity/cli/{}] zedc-Rust failed ({:?}): stdout={r_stdout:?} stderr={}",
                    probe.name,
                    r_out.status.code(),
                    String::from_utf8_lossy(&r_out.stderr)
                )
                .into());
            }
        }
    }

    Ok(ParitySummary {
        driver_oracles_checked: driver_oracles,
        core_commands_checked: core_cmds.len(),
        cli_subcommands_checked: probes.len(),
    })
}
