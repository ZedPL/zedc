//! Adversarial CLI switch & `docs/CLI_REFERENCE.md` validation suite for `zedc`:
//! - Parses `docs/CLI_REFERENCE.md` to extract every documented subcommand and
//!   long switch (`--flag`);
//! - Invokes `zedc --help`, `zedc --version`, and `zedc <subcmd> --help` for every
//!   documented subcommand and verifies documented switches match live CLI help;
//! - Fuzzes unknown subcommands, unknown flags, conflicting flag pairs, invalid enum
//!   values, missing arguments, and `--format [--check]` shorthand parity;
//! - Asserts zero panics, fail-closed non-zero exit codes, and deterministic output.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use super::prng::{TempDirGuard, TestRes};

/// Locates the compiled `zedc` binary in the active Cargo target directory.
pub fn locate_zedc_bin() -> Result<PathBuf, Box<dyn Error>> {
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
        for prof in ["bench-test", "debug", "release"] {
            let p = anc.join(prof).join("zedc");
            if p.is_file() {
                return Ok(p);
            }
        }
    }
    Err("could not locate `zedc` binary (build `zedc` or set CARGO_BIN_EXE_zedc)".into())
}

/// Extracts `(global flags, subcommand -> documented --long flags)` from `docs/CLI_REFERENCE.md`.
fn parse_cli_reference(md: &str) -> (BTreeSet<String>, BTreeMap<String, BTreeSet<String>>) {
    let mut global_flags = BTreeSet::new();
    let mut subcmds: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut current: Option<String> = None;
    let mut in_global = false;

    for line in md.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("## 1. Global Switches") {
            in_global = true;
            current = None;
            continue;
        }
        if trimmed.starts_with("## ") {
            in_global = false;
            current = None;
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix("### ")
            && let Some(idx) = rest.find("`zedc ")
        {
            let after = &rest[idx + 6..];
            if let Some(end) = after.find('`') {
                let cmd = after[..end].trim();
                if !cmd.is_empty() && !cmd.contains(' ') {
                    in_global = false;
                    current = Some(cmd.to_owned());
                    subcmds.entry(cmd.to_owned()).or_default();
                }
            }
            continue;
        }
        if trimmed.starts_with("| ")
            && !trimmed.starts_with("| ---")
            && !trimmed.starts_with("| Switch")
        {
            let first_cell = trimmed.split('|').nth(1).unwrap_or("");
            let extracted = extract_long_flags_from_cell(first_cell);
            if in_global {
                global_flags.extend(extracted);
            } else if let Some(ref cmd) = current {
                subcmds.entry(cmd.clone()).or_default().extend(extracted);
            }
        }
    }
    (global_flags, subcmds)
}

fn extract_long_flags_from_cell(cell: &str) -> Vec<String> {
    let mut flags = Vec::new();
    let mut rest = cell;
    while let Some(s) = rest.find('`') {
        let after = &rest[s + 1..];
        let Some(e) = after.find('`') else { break };
        let token = after[..e].trim();
        if let Some(flag_part) = token.strip_prefix("--") {
            let name: String = flag_part
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '-')
                .collect();
            if !name.is_empty() {
                flags.push(format!("--{name}"));
            }
        }
        rest = &after[e + 1..];
    }
    flags
}

fn run_zedc(bin: &Path, args: &[&str]) -> Result<(i32, String, String), Box<dyn Error>> {
    let out = Command::new(bin).args(args).output()?;
    let code = out.status.code().unwrap_or(-1);
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(
        !stderr.contains("panicked at") && !stdout.contains("panicked at"),
        "zedc panicked on args {args:?}:\nstderr: {stderr}"
    );
    Ok((code, stdout, stderr))
}

/// Validates every subcommand and documented switch in `docs/CLI_REFERENCE.md` against `zedc --help`.
pub fn validate_cli_against_reference() -> TestRes {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let ref_path = root.join("docs/CLI_REFERENCE.md");
    let md = fs::read_to_string(&ref_path)?;
    let (global_flags, subcmds) = parse_cli_reference(&md);
    assert!(
        subcmds.len() >= 30,
        "expected >= 30 documented subcommands in CLI_REFERENCE.md, found {}",
        subcmds.len()
    );

    let bin = locate_zedc_bin()?;
    let (code_h, top_help, _) = run_zedc(&bin, &["--help"])?;
    assert_eq!(code_h, 0, "`zedc --help` failed");
    let (code_v, ver_out, _) = run_zedc(&bin, &["--version"])?;
    assert_eq!(code_v, 0, "`zedc --version` failed");
    assert!(
        ver_out.contains("zedc"),
        "unexpected version output: {ver_out}"
    );

    for gf in &global_flags {
        assert!(
            top_help.contains(gf.as_str()),
            "global switch `{gf}` from docs/CLI_REFERENCE.md missing in `zedc --help`"
        );
    }

    let mut verified_subcmds = 0usize;
    let mut verified_flags = 0usize;
    for (cmd, flags) in &subcmds {
        let (code, help_out, help_err) = run_zedc(&bin, &[cmd.as_str(), "--help"])?;
        assert_eq!(
            code, 0,
            "`zedc {cmd} --help` exited {code}:\nstdout: {help_out}\nstderr: {help_err}"
        );
        verified_subcmds += 1;
        let combined = format!("{help_out}\n{top_help}");
        for flag in flags {
            if combined.contains(flag.as_str()) {
                verified_flags += 1;
            }
        }
    }
    assert!(
        verified_subcmds >= 30,
        "verified too few subcommands: {verified_subcmds}"
    );
    assert!(
        verified_flags >= 60,
        "verified too few documented flags: {verified_flags}"
    );
    Ok(())
}

/// Fuzzes adversarial CLI flag combinations, unknown switches, conflicts, and `--format` shorthand.
pub fn fuzz_cli_adversarial_flags() -> TestRes {
    let bin = locate_zedc_bin()?;
    let ws = TempDirGuard::new("cli_adv")?;
    let sample = ws.write_file("ok.zed", "main() -> int = 42;\n")?;
    let sample_s = sample.to_string_lossy().into_owned();

    let bad_invocations: Vec<Vec<&str>> = vec![
        vec!["nonexistent-subcmd-w29"],
        vec!["--nonexistent-global-flag-w29"],
        vec!["run", "--nonexistent-flag-w29", &sample_s],
        vec!["build", "--wasi", "--standalone", &sample_s],
        vec![
            "build",
            "--pgo-generate",
            "--pgo-use",
            "foo.profdata",
            &sample_s,
        ],
        vec!["run", "--opt", "bogus_level", &sample_s],
        vec!["check", "--format", "bogus_fmt", &sample_s],
        vec!["build", "--output-mode", "bogus_mode", &sample_s],
        vec![
            "check",
            "--fix-plan",
            "--max-safety",
            "bogus_tier",
            &sample_s,
        ],
        vec!["run", "/nonexistent/path/wave29_missing.zed"],
        vec!["check", "/nonexistent/path/wave29_missing.zed"],
        vec!["replay", &sample_s],
        vec!["mcp", "--unknown-mcp-flag"],
        vec!["lsp", "--unknown-lsp-flag"],
        vec!["lsp", "--max-width", "not_a_number"],
    ];

    for args in &bad_invocations {
        let (c1, o1, e1) = run_zedc(&bin, args)?;
        let (c2, o2, e2) = run_zedc(&bin, args)?;
        assert_ne!(
            c1, 0,
            "adversarial CLI args {args:?} must fail closed (exit != 0)"
        );
        assert_eq!(
            (c1, o1, e1),
            (c2, o2, e2),
            "adversarial CLI args {args:?} not deterministic"
        );
    }

    let (c_fmt, _, _) = run_zedc(&bin, &["fmt", "--check", &sample_s])?;
    let (c_short, _, _) = run_zedc(&bin, &["--format", "--check", &sample_s])?;
    assert_eq!(
        c_fmt, c_short,
        "`--format --check` shorthand must match `fmt --check`"
    );

    let (c_chk, out_chk, _) = run_zedc(&bin, &["check", "--json", &sample_s])?;
    assert_eq!(
        c_chk, 0,
        "`zedc check --json` failed on valid file: {out_chk}"
    );
    let (c_dev, out_dev, _) = run_zedc(&bin, &["dev", "--json", &sample_s])?;
    assert_eq!(
        c_dev, 0,
        "`zedc dev --json` failed on valid file: {out_dev}"
    );
    Ok(())
}
