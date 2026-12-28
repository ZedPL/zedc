# Installing Zed (`zedpl`)

All official **`zedpl`** releases publish signed binaries across **16 automated distribution channels** (see [`docs/RELEASE_DISTRIBUTION_SETUP.md`](docs/RELEASE_DISTRIBUTION_SETUP.md)) for all **4 standalone binaries** — **`zedc`** (host-only compiler, verifier, formatter, test/benchmark runner, Language Server (LSP) & Model Context Protocol (MCP) server), **`zedc-cross`** (modular cross-target compiler backed by orthogonal `ZABI v1` `lib/zed/backends/` plugins), **`zedi`** (*"Jedi"* — standalone interpreter, JIT script runner & REPL), and **`zedsh`** (interactive & scripting shell) — alongside the bundled pure-Zed zero-C-shim runtime (`lib/zed/rt/libzed_rt_pure.a` + `lib/zed/rt/zed_start.o`) targeting **6 native OS × CPU-architecture pairs** (`{linux, macos, windows} × {x86_64, aarch64}`) plus portable **`wasm32-wasip1`** (`zedc-wasm32-wasi.wasm`, `zedc-cross-wasm32-wasi.wasm`), backed by `SHA256SUMS.txt` and SLSA (Supply-chain Levels for Software Artifacts) build provenance. Every installed toolchain delivers **fast zero-LLVM native builds** and **out-of-the-box zero-Xcode / zero-Windows-SDK cross-compilation** via `zedc-cross` across all OS/architecture targets.

---

## Quick One-Line Installers (SHA-256 Verified)

- **macOS & Linux (`x86_64` & `aarch64`):**
  ```bash
  curl -fsSL https://zedpl.org/install.sh | sh
  ```
  Installs `zedc`, `zedc-cross`, `zedi`, and `zedsh` into `~/.local/bin` and the pure-Zed runtime + `ZABI v1` backend plugins into sibling `~/.local/lib/zed/{rt,backends}` (override with `ZED_INSTALL_DIR=/usr/local/bin` or pin a specific release tag with `ZED_VERSION=<tag>`).

- **Windows (`x86_64` & `ARM64`, Authenticode-signed via Azure Artifact Signing):**
  ```powershell
  irm https://zedpl.org/install.ps1 | iex
  ```
  Installs `zedc.exe`, `zedc-cross.exe`, `zedi.exe`, and `zedsh.exe` into `%LOCALAPPDATA%\Programs\zedpl\bin` (with sibling `lib\zed\{rt,backends}`) and adds `bin` to your User `PATH`.

---

## macOS

- **Homebrew** (Developer ID signed & notarized binaries):
  ```bash
  brew install zedpl/tap/zedpl
  ```
- **Universal installer, Nix Flakes, PyPI, Docker, or GitHub Releases:** see the sections below.

---

## Linux

> **Minimum Linux requirement:** Prebuilt Linux binaries (`x86_64` and `aarch64`, including `.tar.xz`, `.deb`, `.rpm`, `.pkg.tar.zst`, npm, and PyPI `manylinux_2_34` wheels) require **glibc 2.34 or newer** (e.g., Ubuntu 22.04+, Debian 12+, Fedora 35+, RHEL/Rocky/Alma 9+, Arch Linux). On older glibc or musl systems, use the Docker/OCI image or the portable `wasm32-wasip1` binary below.

- **Homebrew on Linux:**
  ```bash
  brew install zedpl/tap/zedpl
  ```
- **Fedora / RHEL / EPEL (COPR):**
  ```bash
  sudo dnf copr enable zedpl/zedpl
  sudo dnf install zedpl
  ```
- **Debian / Ubuntu (`.deb` from [GitHub Releases](https://github.com/ZedPL/zedc/releases/latest)):**
  ```bash
  # Replace <version> with the latest release version and amd64 with arm64 on aarch64
  curl -fsSLO https://github.com/ZedPL/zedc/releases/latest/download/zedpl_<version>_amd64.deb
  sudo apt install ./zedpl_<version>_amd64.deb
  ```
- **Arch Linux & Omarchy (`.pkg.tar.zst` from [GitHub Releases](https://github.com/ZedPL/zedc/releases/latest)):**
  ```bash
  # Replace <version> with the latest release version and x86_64 with aarch64 on ARM64
  curl -fsSLO https://github.com/ZedPL/zedc/releases/latest/download/zedpl-bin-<version>-1-x86_64.pkg.tar.zst
  sudo pacman -U ./zedpl-bin-<version>-1-x86_64.pkg.tar.zst
  ```
  *(Omarchy upstream recipe `omarchy pkg add zedpl-bin` is submitted in [`omacom/omarchy-pkgs#6532`](https://github.com/omacom/omarchy-pkgs/pull/6532).)*
- **Nix Flakes:**
  ```bash
  nix profile install github:ZedPL/zedc
  # or run ephemerally:
  nix run github:ZedPL/zedc -- --version
  ```

---

## Windows

- **Scoop:**
  ```powershell
  scoop bucket add zedpl https://github.com/ZedPL/scoop-bucket
  scoop install zedpl
  ```
- **WinGet** *(initial submission pending review in [`microsoft/winget-pkgs#515765`](https://github.com/microsoft/winget-pkgs/pull/515765))*:
  ```powershell
  winget install ZedPL.Zed
  ```
- **Chocolatey** *(community moderation in progress)*:
  ```powershell
  choco install zedpl
  ```

---

## Cross-Platform, Containers, CI, & WebAssembly

- **PyPI (`uv`, `pipx`, or `pip`, Linux requires glibc 2.34+ / `manylinux_2_34`):**
  ```bash
  uv tool install zedpl
  # or: pip install zedpl
  ```
- **Docker / OCI (GitHub Container Registry):**
  ```bash
  docker run --rm -v "$PWD:/work" -w /work ghcr.io/zedpl/zedpl:latest zedc --version
  ```
- **GitHub Actions:**
  ```yaml
  - uses: ZedPL/setup-zed@main
  ```
- **Portable WebAssembly (`wasm32-wasip1`, runs on any OS/ISA with `wasmtime`):**
  ```bash
  curl -fsSLO https://github.com/ZedPL/zedc/releases/latest/download/zedc-wasm32-wasi.wasm
  wasmtime --dir=. zedc-wasm32-wasi.wasm --version
  ```
- **Direct Tarballs / Zips & Checksums:** Download platform archives (`zedpl-<tag>-<arch>-<os>.{tar.xz,zip}`) and verify against `SHA256SUMS.txt` on the [`ZedPL/zedc` Releases](https://github.com/ZedPL/zedc/releases) page.
- **npm (`@zedpl/cli`):** `npm i -g @zedpl/cli` / `npx @zedpl/cli`.

---

## Verify Your Installation

```bash
zedc --version && zedc-cross --version && zedi --version && zedsh --version
zedc-cross targets
```

### Verify Checksums & SLSA Build Provenance

Every official release publishes `SHA256SUMS.txt` alongside cryptographic SLSA build provenance
attestations bound to the `ZedPL/zedc` GitHub Actions release workflow. In addition to checking
SHA-256 digests, you can verify any downloaded archive or binary independently with the GitHub CLI
(`gh attestation verify`):

```bash
# 1. Verify SHA-256 integrity against SHA256SUMS.txt (Linux / macOS)
sha256sum -c --ignore-missing SHA256SUMS.txt
# macOS alternative: shasum -a 256 -c --ignore-missing SHA256SUMS.txt

# 2. Verify cryptographic SLSA build provenance attestation
gh attestation verify zedpl-<tag>-x86_64-linux.tar.xz --repo ZedPL/zedc
```

On Windows (PowerShell):

```powershell
Get-FileHash .\zedpl-<tag>-x86_64-windows.zip -Algorithm SHA256
gh attestation verify .\zedpl-<tag>-x86_64-windows.zip --repo ZedPL/zedc
```

---

## Editor Extensions & Syntax Highlighting

- **VS Code, Cursor, Windsurf ([VS Code Marketplace](https://marketplace.visualstudio.com/items?itemName=zedpl.zed-language-server)):**
  ```bash
  code --install-extension zedpl.zed-language-server
  ```
- **VSCodium, Positron, Eclipse Theia ([Open VSX Registry](https://open-vsx.org/extension/zedpl/zed-language-server)):**
  ```bash
  codium --install-extension zedpl.zed-language-server
  ```
- **Standalone TextMate Grammar:** [`editors/textmate/`](editors/textmate/README.md) (`zed.tmLanguage.json`, `language-configuration.json`, and snippets) works in TextMate, Sublime Text, JetBrains IDEs, Shiki, and any TextMate-compatible editor.

---

## AI Agent MCP Server Setup

The easiest way to configure the Zed MCP server (`zedc mcp`) for all installed AI coding agent harnesses on Linux, macOS, and Windows is:

```bash
zedc mcp install
```

`zedc mcp install` scans standard OS-specific config directories for up to **46 AI coding agent harnesses**, safely adds or updates the `zed` MCP server entry without overwriting existing settings, prints every agent directory it updated, and reminds you to restart your agent harnesses. Pass `--dry-run` to preview changes first or `--uninstall` to remove the entry cleanly.

Once connected, prompt your agent simply with:

> *"Use the `zed` MCP server to develop a project in Zed that..."*

### Manual MCP Server Configuration

If you prefer to configure a harness manually (or check in a project-level config file), wire `zedc mcp --root .` over stdio:

- **Claude Code:** `claude mcp add --transport stdio zed -- zedc mcp --root .` (or `.mcp.json` with `"mcpServers": { "zed": { "command": "zedc", "args": ["mcp", "--root", "."] } }`)
- **OpenAI Codex CLI:** `codex mcp add zed -- zedc mcp --root .` (or `[mcp_servers.zed]` in `~/.codex/config.toml`)
- **Gemini CLI / Google Antigravity / Cursor / Windsurf / Claude Desktop:** add `"zed": { "command": "zedc", "args": ["mcp", "--root", "."] }` under `"mcpServers"` (use an absolute project path for Claude Desktop)
- **VS Code / GitHub Copilot (`.vscode/mcp.json`):** `"servers": { "zed": { "type": "stdio", "command": "zedc", "args": ["mcp", "--root", "${workspaceFolder}"] } }`
- **OpenCode (`opencode.json`):** `"mcp": { "zed": { "type": "local", "command": ["zedc", "mcp", "--root", "."], "enabled": true } }`

Smoke-test the stdio server from any terminal:

```bash
printf '{"jsonrpc":"2.0","id":1,"method":"tools/list","params":{}}\n' | zedc mcp --once
```
