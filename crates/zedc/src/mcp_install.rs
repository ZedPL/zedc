//! OS-aware `zedc mcp install` auto-installer for AI coding agent harnesses.
//!
//! Scans standard per-OS configuration directories (Linux, macOS, Windows) for installed
//! MCP-capable agent harnesses, safely merges the `"zed"` MCP server entry without
//! clobbering existing settings, reports every detected directory and file updated, and
//! reminds the user to restart their agent harnesses.

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};
use clap::Args;

use crate::mcp_install_fmt::{
    render_install_json, render_install_text, upsert_codex_toml, upsert_json_config,
};

/// CLI arguments for `zedc mcp install`.
#[derive(Debug, Args)]
pub(crate) struct McpInstallArgs {
    /// Preview detected harnesses and planned config changes without writing to disk.
    #[arg(long)]
    pub(crate) dry_run: bool,
    /// Optional workspace root passed to `--root` (defaults to `.`, `${workspaceFolder}` for VS Code, or CWD for desktop apps).
    #[arg(long)]
    pub(crate) root: Option<PathBuf>,
    /// Override the `zedc` binary command written into harness configs.
    #[arg(long)]
    pub(crate) binary: Option<String>,
    /// Emit deterministic JSON summary.
    #[arg(long)]
    pub(crate) json: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum HostOs {
    Linux,
    MacOs,
    Windows,
}

impl HostOs {
    fn current() -> Self {
        if cfg!(target_os = "macos") {
            Self::MacOs
        } else if cfg!(target_os = "windows") {
            Self::Windows
        } else {
            Self::Linux
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct InstallEnv {
    pub(crate) os: HostOs,
    pub(crate) home: PathBuf,
    pub(crate) appdata: Option<PathBuf>,
    pub(crate) xdg_config: Option<PathBuf>,
    pub(crate) cwd: PathBuf,
}

impl InstallEnv {
    fn detect() -> Result<Self> {
        let os = HostOs::current();
        let home = match os {
            HostOs::Windows => std::env::var_os("USERPROFILE")
                .or_else(|| std::env::var_os("HOME"))
                .map(PathBuf::from),
            HostOs::Linux | HostOs::MacOs => std::env::var_os("HOME").map(PathBuf::from),
        }
        .context("unable to resolve home directory (`HOME` / `USERPROFILE`)")?;
        let appdata = std::env::var_os("APPDATA").map(PathBuf::from);
        let xdg_config = std::env::var_os("XDG_CONFIG_HOME")
            .filter(|v| !v.is_empty())
            .map(PathBuf::from);
        let cwd = std::env::current_dir().unwrap_or_else(|_| home.clone());
        Ok(Self {
            os,
            home,
            appdata,
            xdg_config,
            cwd,
        })
    }

    fn config_base(&self) -> PathBuf {
        match self.os {
            HostOs::MacOs => self.home.join("Library").join("Application Support"),
            HostOs::Windows => self
                .appdata
                .clone()
                .unwrap_or_else(|| self.home.join("AppData").join("Roaming")),
            HostOs::Linux => self
                .xdg_config
                .clone()
                .unwrap_or_else(|| self.home.join(".config")),
        }
    }

    fn xdg_or_dot_config(&self) -> PathBuf {
        self.xdg_config
            .clone()
            .unwrap_or_else(|| self.home.join(".config"))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ConfigFormat {
    JsonMcpServers,
    JsonVsCodeServers,
    JsonOpenCodeMcp,
    TomlCodex,
}

struct HarnessCandidate {
    name: &'static str,
    detect_dirs: Vec<PathBuf>,
    detect_file: Option<PathBuf>,
    config_path: PathBuf,
    format: ConfigFormat,
    needs_abs_root: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum InstallStatus {
    Installed,
    AlreadyConfigured,
    WouldInstall,
    SkippedInvalid,
}

impl InstallStatus {
    pub(crate) const fn label(self) -> &'static str {
        match self {
            Self::Installed => "installed",
            Self::AlreadyConfigured => "up-to-date",
            Self::WouldInstall => "would-install",
            Self::SkippedInvalid => "skipped",
        }
    }
}

pub(crate) struct InstallRecord {
    pub(crate) harness: &'static str,
    pub(crate) detected_dir: PathBuf,
    pub(crate) config_path: PathBuf,
    pub(crate) status: InstallStatus,
    pub(crate) note: Option<String>,
}

fn build_candidates(env: &InstallEnv) -> Vec<HarnessCandidate> {
    let app_cfg = env.config_base();
    let code_user = app_cfg.join("Code").join("User");
    let opencode_dir = match env.os {
        HostOs::Windows => env
            .appdata
            .as_ref()
            .map(|p| p.join("opencode"))
            .filter(|p| p.is_dir())
            .unwrap_or_else(|| env.xdg_or_dot_config().join("opencode")),
        HostOs::Linux | HostOs::MacOs => env.xdg_or_dot_config().join("opencode"),
    };
    let cline_dir = code_user
        .join("globalStorage")
        .join("saoudrizwan.claude-dev")
        .join("settings");
    let roo_dir = code_user
        .join("globalStorage")
        .join("rooveterinaryinc.roo-cline")
        .join("settings");
    let claude_desktop_dir = app_cfg.join("Claude");
    let agy_dir = env.home.join(".gemini").join("antigravity");
    let windsurf_dir = env.home.join(".codeium").join("windsurf");

    vec![
        HarnessCandidate {
            name: "Claude Code",
            detect_dirs: vec![env.home.join(".claude")],
            detect_file: Some(env.home.join(".claude.json")),
            config_path: env.home.join(".claude.json"),
            format: ConfigFormat::JsonMcpServers,
            needs_abs_root: false,
        },
        HarnessCandidate {
            name: "OpenAI Codex CLI",
            detect_dirs: vec![env.home.join(".codex")],
            detect_file: None,
            config_path: env.home.join(".codex").join("config.toml"),
            format: ConfigFormat::TomlCodex,
            needs_abs_root: false,
        },
        HarnessCandidate {
            name: "Gemini CLI",
            detect_dirs: vec![env.home.join(".gemini")],
            detect_file: None,
            config_path: env.home.join(".gemini").join("settings.json"),
            format: ConfigFormat::JsonMcpServers,
            needs_abs_root: false,
        },
        HarnessCandidate {
            name: "Google Antigravity",
            detect_dirs: vec![
                agy_dir.clone(),
                env.home.join(".gemini").join("antigravity-cli"),
            ],
            detect_file: None,
            config_path: agy_dir.join("mcp_config.json"),
            format: ConfigFormat::JsonMcpServers,
            needs_abs_root: false,
        },
        HarnessCandidate {
            name: "Cursor",
            detect_dirs: vec![env.home.join(".cursor")],
            detect_file: None,
            config_path: env.home.join(".cursor").join("mcp.json"),
            format: ConfigFormat::JsonMcpServers,
            needs_abs_root: false,
        },
        HarnessCandidate {
            name: "Windsurf",
            detect_dirs: vec![windsurf_dir.clone()],
            detect_file: None,
            config_path: windsurf_dir.join("mcp_config.json"),
            format: ConfigFormat::JsonMcpServers,
            needs_abs_root: false,
        },
        HarnessCandidate {
            name: "Claude Desktop",
            detect_dirs: vec![claude_desktop_dir.clone()],
            detect_file: None,
            config_path: claude_desktop_dir.join("claude_desktop_config.json"),
            format: ConfigFormat::JsonMcpServers,
            needs_abs_root: true,
        },
        HarnessCandidate {
            name: "VS Code / GitHub Copilot",
            detect_dirs: vec![code_user.clone()],
            detect_file: None,
            config_path: code_user.join("mcp.json"),
            format: ConfigFormat::JsonVsCodeServers,
            needs_abs_root: false,
        },
        HarnessCandidate {
            name: "OpenCode",
            detect_dirs: vec![opencode_dir.clone()],
            detect_file: None,
            config_path: opencode_dir.join("opencode.json"),
            format: ConfigFormat::JsonOpenCodeMcp,
            needs_abs_root: false,
        },
        HarnessCandidate {
            name: "Cline (VS Code)",
            detect_dirs: vec![cline_dir.clone()],
            detect_file: None,
            config_path: cline_dir.join("cline_mcp_settings.json"),
            format: ConfigFormat::JsonMcpServers,
            needs_abs_root: false,
        },
        HarnessCandidate {
            name: "Roo Code (VS Code)",
            detect_dirs: vec![roo_dir.clone()],
            detect_file: None,
            config_path: roo_dir.join("mcp_settings.json"),
            format: ConfigFormat::JsonMcpServers,
            needs_abs_root: false,
        },
    ]
}

fn detect_candidate_dir(cand: &HarnessCandidate) -> Option<PathBuf> {
    for dir in &cand.detect_dirs {
        if dir.is_dir() {
            return Some(dir.clone());
        }
    }
    if let Some(f) = &cand.detect_file
        && f.is_file()
    {
        return f.parent().map(Path::to_path_buf);
    }
    None
}

fn default_binary_cmd() -> String {
    let exe_name = if cfg!(target_os = "windows") {
        "zedc.exe"
    } else {
        "zedc"
    };
    if let Some(path_env) = std::env::var_os("PATH")
        && std::env::split_paths(&path_env).any(|dir| dir.join(exe_name).is_file())
    {
        return "zedc".to_owned();
    }
    std::env::current_exe()
        .ok()
        .and_then(|p| p.to_str().map(ToOwned::to_owned))
        .unwrap_or_else(|| "zedc".to_owned())
}

fn resolve_root_for(
    cand: &HarnessCandidate,
    env: &InstallEnv,
    override_root: Option<&Path>,
) -> String {
    if let Some(r) = override_root {
        return r.to_string_lossy().into_owned();
    }
    if cand.format == ConfigFormat::JsonVsCodeServers {
        return "${workspaceFolder}".to_owned();
    }
    if cand.needs_abs_root {
        return env.cwd.to_string_lossy().into_owned();
    }
    ".".to_owned()
}

pub(crate) fn run_mcp_install_in_env(args: &McpInstallArgs, env: &InstallEnv) -> Result<String> {
    let bin = args.binary.clone().unwrap_or_else(default_binary_cmd);
    let candidates = build_candidates(env);
    let mut records = Vec::new();

    for cand in &candidates {
        let Some(det_dir) = detect_candidate_dir(cand) else {
            continue;
        };
        let root_str = resolve_root_for(cand, env, args.root.as_deref());
        let existing = if cand.config_path.is_file() {
            Some(
                fs::read_to_string(&cand.config_path)
                    .with_context(|| format!("failed to read `{}`", cand.config_path.display()))?,
            )
        } else {
            None
        };
        let merged = match cand.format {
            ConfigFormat::TomlCodex => Ok(upsert_codex_toml(existing.as_deref(), &bin, &root_str)),
            fmt => upsert_json_config(existing.as_deref(), fmt, &bin, &root_str),
        };
        match merged {
            Err(reason) => records.push(InstallRecord {
                harness: cand.name,
                detected_dir: det_dir,
                config_path: cand.config_path.clone(),
                status: InstallStatus::SkippedInvalid,
                note: Some(reason),
            }),
            Ok((content, changed)) => {
                let status = if !changed {
                    InstallStatus::AlreadyConfigured
                } else if args.dry_run {
                    InstallStatus::WouldInstall
                } else {
                    if let Some(parent) = cand.config_path.parent() {
                        fs::create_dir_all(parent).with_context(|| {
                            format!("failed to create directory `{}`", parent.display())
                        })?;
                    }
                    fs::write(&cand.config_path, content.as_bytes()).with_context(|| {
                        format!("failed to write `{}`", cand.config_path.display())
                    })?;
                    InstallStatus::Installed
                };
                records.push(InstallRecord {
                    harness: cand.name,
                    detected_dir: det_dir,
                    config_path: cand.config_path.clone(),
                    status,
                    note: None,
                });
            }
        }
    }

    if args.json {
        return Ok(render_install_json(&records, args.dry_run, &bin));
    }
    Ok(render_install_text(&records, args.dry_run, &bin))
}

/// Entrypoint for `zedc mcp install`.
pub(crate) fn cmd_mcp_install(args: McpInstallArgs) -> Result<String> {
    let env = InstallEnv::detect()?;
    run_mcp_install_in_env(&args, &env)
}
