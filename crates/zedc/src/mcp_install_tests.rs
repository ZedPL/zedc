//! Unit tests for OS-aware `zedc mcp install` harness discovery and config upserts.

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;

use crate::mcp_install::{HostOs, InstallEnv, McpInstallArgs, run_mcp_install_in_env};

fn mk_tmp(tag: &str) -> PathBuf {
    let p = std::env::temp_dir().join(format!("zedc_mcp_install_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&p);
    fs::create_dir_all(&p).expect("mkdir");
    p
}

#[test]
fn installs_into_detected_linux_harnesses_and_preserves_existing_entries() {
    let root = mk_tmp("linux");
    let home = root.join("home");
    let xdg = home.join(".config");
    fs::create_dir_all(home.join(".claude")).unwrap();
    fs::create_dir_all(home.join(".codex")).unwrap();
    fs::create_dir_all(home.join(".gemini").join("antigravity")).unwrap();
    fs::create_dir_all(home.join(".cursor")).unwrap();
    fs::create_dir_all(xdg.join("Code").join("User")).unwrap();
    fs::create_dir_all(xdg.join("opencode")).unwrap();
    fs::write(
        home.join(".claude.json"),
        "{\"theme\":\"dark\",\"mcpServers\":{\"other\":{\"command\":\"other-mcp\"}}}\n",
    )
    .unwrap();
    fs::write(
        home.join(".codex").join("config.toml"),
        "model = \"gpt-5\"\n\n[mcp_servers.other]\ncommand = \"other\"\n",
    )
    .unwrap();
    let env = InstallEnv {
        os: HostOs::Linux,
        home: home.clone(),
        appdata: None,
        xdg_config: Some(xdg),
        cwd: root.clone(),
    };
    let args = McpInstallArgs {
        dry_run: false,
        root: None,
        binary: Some("zedc".to_owned()),
        json: false,
    };
    let out = run_mcp_install_in_env(&args, &env).unwrap();
    assert!(out.contains("Claude Code"));
    assert!(out.contains("OpenAI Codex CLI"));
    assert!(out.contains("Google Antigravity"));
    assert!(out.contains("VS Code / GitHub Copilot"));
    assert!(out.contains("OpenCode"));
    assert!(out.contains("restart your agent harnesses"));

    let claude = fs::read_to_string(home.join(".claude.json")).unwrap();
    assert!(claude.contains("\"other-mcp\""));
    assert!(claude.contains("\"zed\""));
    assert!(claude.contains("\"theme\": \"dark\""));

    let codex = fs::read_to_string(home.join(".codex").join("config.toml")).unwrap();
    assert!(codex.contains("[mcp_servers.other]"));
    assert!(codex.contains("[mcp_servers.zed]"));

    let out2 = run_mcp_install_in_env(&args, &env).unwrap();
    assert!(out2.contains("[up-to-date] Claude Code"));
    assert!(out2.contains("[up-to-date] OpenAI Codex CLI"));
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn detects_macos_and_windows_os_specific_paths_and_handles_invalid_json() {
    let root = mk_tmp("os_paths");
    let mac_home = root.join("mac");
    let mac_claude = mac_home
        .join("Library")
        .join("Application Support")
        .join("Claude");
    fs::create_dir_all(&mac_claude).unwrap();
    fs::write(mac_claude.join("claude_desktop_config.json"), "{broken").unwrap();
    let mac_env = InstallEnv {
        os: HostOs::MacOs,
        home: mac_home,
        appdata: None,
        xdg_config: None,
        cwd: root.clone(),
    };
    let args_json = McpInstallArgs {
        dry_run: true,
        root: None,
        binary: Some("zedc".to_owned()),
        json: true,
    };
    let j = run_mcp_install_in_env(&args_json, &mac_env).unwrap();
    assert!(j.contains("\"status\":\"skipped\""));
    assert!(j.contains("Claude Desktop"));

    let win_home = root.join("win");
    let win_appdata = win_home.join("AppData").join("Roaming");
    fs::create_dir_all(win_appdata.join("Claude")).unwrap();
    let win_env = InstallEnv {
        os: HostOs::Windows,
        home: win_home,
        appdata: Some(win_appdata.clone()),
        xdg_config: None,
        cwd: root.clone(),
    };
    let args = McpInstallArgs {
        dry_run: false,
        root: None,
        binary: Some("zedc".to_owned()),
        json: false,
    };
    let wout = run_mcp_install_in_env(&args, &win_env).unwrap();
    assert!(wout.contains("Claude Desktop"));
    assert!(
        win_appdata
            .join("Claude")
            .join("claude_desktop_config.json")
            .is_file()
    );
    let _ = fs::remove_dir_all(&root);
}
