# ZedPL Multi-Channel Release, Code Signing & Distribution Setup Guide

This document enumerates every external account, repository, signing certificate, and GitHub Actions secret required to run the single-action unified pure-Zed release pipeline ([`.github/workflows/release.yml`](../.github/workflows/release.yml)), which ships **four genuinely separate standalone `main` binaries** — self-contained statically-linked host-only **`zedc`** (`host_main.zed`, compiler/LSP/MCP; `zedc.wasm` compiling unconditionally to WASM32), **`zedc-cross`** (`cross_main.zed` + portable **`zedc-cross.wasm`** + `libzed_{be,os}_*.wasm`, loading orthogonal `libzed_be_{x64,arm64,riscv64,wasm,kintex7,ptx,spirv,mcu}` × `libzed_os_{linux,macos,windows,wasi}` `ZABI v1` dynlibs from `<prefix>/lib[64]/zed/backends/`, NEVER `bin/lib`, zero `LD_LIBRARY_PATH`), standalone REPL/interpreter **`zedi`** (`zedi_main.zed`), and standalone shell **`zedsh`** (`zedsh_main.zed`) — across all 16 channels strictly after all Cross-OS × Cross-ISA (native + `riscv64` QEMU + WASI + direct Kintex-7 `.bit` bit-exact `int[0..=N]` hardware synthesis) pure-Zed tests and hermetic Stage 2 → Stage 3 → Stage 4 fixpoint checks pass.

---

## 0. Pure-Zed Zero-LLVM / Zero-Cargo / Zero-C++ Bootstrap & 16-Channel Four-Binary Architecture

`.github/workflows/release.yml` requires **zero Rust/Cargo, zero LLVM, and zero C++ compiler toolchain** (`dtolnay/rust-toolchain` and `cargo` are retired), keeping CI and local self-builds tiny and deterministic:

1. **Zero-Rust / Zero-LLVM / Zero-C-Shim Bootstrap ([`scripts/build_pure_zed_release.sh`](../scripts/build_pure_zed_release.sh)):**
   - Downloads and SHA-256-verifies (before execution) the pinned prior pure-Zed GitHub Release `zedc` binary for the host OS/arch (or an explicit `bootstrap_tag` workflow dispatch input).
   - Builds the **Zero-C-Shim pure-Zed runtime** (`lib/zed/rt/libzed_rt_pure.a` + CRT-free `lib/zed/rt/zed_start.o`) directly from pure Zed (`zed/prelude/{rt_kernel,rt_kernel_ext,rt_core,rt_os}/`) with **zero C runtime shims, zero `libc`, and zero `-lm`** (default `--zero-c-shim`).
   - Compiles `zed/selfhost/zedc_full/boot_main.zed` → `s2.o` → `s2_zedc` (Stage 2), then runs hermetic Stage 3 (`s2_zedc` → `s3.o` → `s3_zedc`) and Stage 4 (`s3_zedc` → `s4.o`) with `ZED_S1_VERIFY_LIVE_ZERO=1` and asserts `sha256(s3.o) == sha256(s4.o)`.
2. **Four Standalone `main` Binaries, `12` `ZABI v1` Dynlibs & Zero-C-Shim Pure-Zed Runtime Packaging:**
   - Ships four genuinely separate standalone executables in `bin/{zedc,zedc-cross,zedi,zedsh}` (`.exe` on Windows; zero `ln -sf zedc` symlinks or hardlinks), each with its own CLI option set and PE/tree-shaken dependency closure: **`zedc`** (`host_main.zed`, host-only static compiler with no `--target`/`--backend-dir`/`--list-backends` options; `zedc.wasm` via `docs/site/wasm/zedc_wasm_host.zed` compiles unconditionally to WASM32 with only a `wasi` mode flag), **`zedc-cross`** (`cross_main.zed` + portable `zedc-cross.wasm` + `libzed_{be,os}_*.wasm`), **`zedi`** (`zedi_main.zed`, standalone REPL/interpreter), and **`zedsh`** (`zedsh_main.zed`, standalone shell).
   - Pairs **`zedc-cross`** with **`12` orthogonal `ZABI v1` dynlibs** (`8` `libzed_be_{x64,arm64,riscv64,wasm,kintex7,ptx,spirv,mcu}` + `4` `libzed_os_{linux,macos,windows,wasi}`) installed strictly under `<prefix>/lib/zed/backends/` or `<prefix>/lib64/zed/backends/` (NEVER `bin/lib`, zero `LD_LIBRARY_PATH`), enforcing `@export("c")`-only symbol isolation (`__zed_zabi_v1_manifest`), shared `ZedRtContext` Perceus RC conservation, and W^X `.zed_got` + `Zed-RELRO`.
   - Bundles the **Zero-C-Shim pure-Zed static runtime** (`lib/zed/rt/libzed_rt_pure.a` + CRT-free `lib/zed/rt/zed_start.o`, zero legacy C shims) across all 16 channels, with live self-executable (`/proc/self/exe`, `_NSGetExecutablePath`, `GetModuleFileNameW`) and `PATH` resolution gated in CI via `scripts/test_clean_tarball_smoke.sh --require-bare-path --require-two-binary`.
3. **Full Pure-Zed Test Suite Across All Cross-Compilation Targets:**
   - Every native target (`x86_64-linux`, `aarch64-linux`, `x86_64-macos`, `aarch64-macos`, `x86_64-windows`, `aarch64-windows`), emulated `riscv64-linux` under `qemu-riscv64`, and `wasm32-wasi` under `wasmtime` executes the fail-closed pure-Zed `zedc test` suite + cross-OS/ISA syscall tests with `ZED_S1_VERIFY_LIVE_ZERO=1` (alongside native pure-Zed Kintex-7 `.bit` backend verification via `scripts/test_kintex7_bitstream_sim.sh`).
4. **Channel 16 — Automated Docs Site & API Docs ([`scripts/update_docs_site_release.sh`](../scripts/update_docs_site_release.sh)):**
   - Stages the freshly built pure-Zed compiler-backed playground WASM (`docs/site/wasm/zed_playground.wasm`), compiles HTML API documentation into `docs/site/api/` via `zedc doc --out docs/site/api/ --strict-links` for `libzed` and the Zed prelude/stdlib, verifies `docs/site/install.{sh,ps1}` remain byte-identical to `packaging/`, runs `docs/site` `npm test`, and atomically deploys to Firebase Hosting (`zed-live-docs`).

### Complete 16-Channel Distribution Matrix

| # | Distribution Channel | Targets / Artifact | Secret Required |
| --- | --- | --- | --- |
| 1 | **GitHub Releases + SLSA Provenance** *(+ Nix Flakes `flake.nix`)* | All 7 targets (`.tar.xz`/`.zip`, `.deb`, `.rpm`, `.pkg.tar.zst`, `.wasm`, `SHA256SUMS.txt`) | `GITHUB_TOKEN` (automatic) |
| 2 | **Docker / GHCR Multi-Arch OCI** (`ghcr.io/zedpl/zedpl`) | `linux/amd64`, `linux/arm64` | `GITHUB_TOKEN` (automatic) |
| 3 | **Homebrew Tap** (`ZedPL/homebrew-tap`) | macOS & Linux (`x86_64`, `aarch64`) | `CHANNEL_BOT_PAT` |
| 4 | **Scoop Bucket** (`ZedPL/scoop-bucket`) | Windows (`x86_64`, `aarch64`) | `CHANNEL_BOT_PAT` |
| 5 | **`zedpl.org` Universal Installers** (`install.sh` / `install.ps1`) | All 6 native OS × ISA targets | `CHANNEL_BOT_PAT` |
| 6 | **GitHub Actions** (`ZedPL/setup-zed`) | Linux, macOS, Windows runners | `CHANNEL_BOT_PAT` |
| 7 | **`mise` / `asdf` Plugin** (`packaging/mise-asdf/`) | All 6 native OS × ISA targets | `CHANNEL_BOT_PAT` (optional repo) |
| 8 | **WinGet** (`ZedPL.Zed`) | Windows (`x86_64`, `aarch64`) | `WINGET_TOKEN` |
| 9 | **Omarchy & Arch Linux** (`zedpl-bin` `.pkg.tar.zst` + `pacman` repo + `omarchy-pkgs`) | Linux (`x86_64`, `aarch64`) *(Channel 9b AUR deferred)* | `CHANNEL_BOT_PAT` |
| 10 | **Fedora / RHEL / EPEL COPR** (`zedpl/zedpl`) | Fedora & EPEL (`x86_64`, `aarch64`) | `COPR_CONFIG` |
| 11 | **npm** (`@zedpl/cli` + 6 platform packages) | All 6 native OS × ISA targets | `NPM_TOKEN` / OIDC |
| 12 | **PyPI** (`zedpl` native wheels for `uv`/`pipx`/`pip`) | All 6 native OS × ISA targets (`manylinux_2_34` on Linux) | `PYPI_ENABLED` (OIDC) / `PYPI_API_TOKEN` |
| 13 | **Chocolatey** (`zedpl`) | Windows (`x86_64`, `aarch64`) | `CHOCO_API_KEY` |
| 14 | **VS Code Marketplace** (`zedpl.zed-language-server`) | Lockstep VS Code extension + TextMate grammar | `VSCE_PAT` / OIDC |
| 15 | **Open VSX Registry** (`zedpl/zed-language-server`) | VSCodium / Positron / Theia lockstep extension | `OVSX_PAT` |
| 16 | **`zedpl.org` Playground WASM & `libzed` API Docs** | Compiler-backed WASM playground + `zedpl.org/api/` | `FIREBASE_SERVICE_ACCOUNT_ZED_LIVE_DOCS` |

---

## 1. Code Signing & Notarization Secrets (Fail-Closed on Real Releases)

Dry-run dispatches (`workflow_dispatch` with `dry_run: true`) run without signing secrets. Real `v*` tag releases **require** macOS and Windows signing secrets so users never hit Gatekeeper or SmartScreen blocks.

### A. macOS Developer ID Signing & Apple Notarization (`org.zedpl.*`)
*(Requires an Apple Developer Program membership, $99/year, and your Mac for the one-time `.p12` export. Notarization runs with an automatic 3-attempt retry loop to absorb transient Apple Notary outages.)*

1. **Create a "Developer ID Application" certificate:**
   - Sign in at <https://developer.apple.com/account/resources/certificates/add> → choose **Developer ID Application** → upload a CSR generated in **Keychain Access → Certificate Assistant → Request a Certificate from a Certificate Authority** on your Mac.
   - Download the `.cer`, double-click to install it into your Mac's `login` Keychain.
2. **Export the `.p12` bundle on your Mac:**
   - Open **Keychain Access → My Certificates**, right-click `Developer ID Application: <Your Name / Org> (<TEAM_ID>)` → **Export…** → save as `zedpl_dev_id.p12` with a strong export password.
   - Base64-encode on your Mac:
     ```bash
     base64 -i zedpl_dev_id.p12 | pbcopy
     ```
3. **Create an App-Specific Password for `notarytool`:**
   - Go to <https://account.apple.com/> → **Sign-In and Security → App-Specific Passwords** → generate one labeled `ZedPL GitHub Notarization`.
4. **Add these 6 GitHub Secrets** in `ZedPL/zedc` → **Settings → Secrets and variables → Actions**:
   - `APPLE_DEVELOPER_CERT_P12` — base64 string from step 2
   - `APPLE_DEVELOPER_CERT_PASSWORD` — `.p12` export password
   - `APPLE_DEVELOPER_IDENTITY` — exact string, e.g. `Developer ID Application: Luke Hutchison (ABCDE12345)`
   - `APPLE_ID` — your Apple ID email
   - `APPLE_TEAM_ID` — 10-character Apple Developer Team ID
   - `APPLE_APP_SPECIFIC_PASSWORD` — password from step 3

### B. Windows Authenticode Code Signing
Windows binaries are signed with **Azure Artifact Signing** (already set up). GitHub signs in with OIDC, so there is no certificate file or password to store.
- **Azure:** signing account `zedpl` (East US, resource group `zedpl-signing`), certificate profile `zedpl-public`, app registration `zedpl-github-release`. The app can only sign with that profile, and only from this repo's `windows-signing` environment.
- **GitHub:** repository variables `AZURE_CLIENT_ID`, `AZURE_TENANT_ID` and `AZURE_SUBSCRIPTION_ID` (identifiers, not secrets), and the `windows-signing` environment, limited to `main`, `release-test/*` and `v*` tags.
- **Renewal:** the identity validation expires on 2027-12-23. Renew it in the Azure portal before then, or signing stops.
- Azure's signing action does not support Windows ARM runners, so both Windows targets are signed on x64 and then verified on their own architecture.

---

## 2. Companion GitHub Repositories (under `ZedPL` org) + `CHANNEL_BOT_PAT`

Create these empty public GitHub repos under `https://github.com/ZedPL/`:
1. `ZedPL/homebrew-tap` (receives `Formula/zedpl.rb` → `brew install zedpl/tap/zedpl`)
2. `ZedPL/scoop-bucket` (receives `bucket/zedpl.json` → `scoop bucket add zedpl https://github.com/ZedPL/scoop-bucket && scoop install zedpl`)
3. `ZedPL/setup-zed` (receives `action.yml` → `uses: ZedPL/setup-zed@<tag>`)
4. *(Optional)* `ZedPL/asdf-zedpl` (copy `packaging/mise-asdf/` → `mise use asdf:ZedPL/asdf-zedpl`)

Create a **Fine-Grained GitHub PAT** with `Contents: Read and write` scoped to `ZedPL/homebrew-tap`, `ZedPL/scoop-bucket`, `ZedPL/setup-zed`, and `ZedPL/zedpl.github.io`, and save it as secret:
- `CHANNEL_BOT_PAT`

*(GitHub Releases, GitHub Container Registry (GHCR) `ghcr.io/zedpl/zedpl`, SLSA build provenance, and `flake.nix` require **zero** extra secrets — they use `GITHUB_TOKEN` automatically!)*

---

## 3. External Package Registry Accounts & Secrets

Every external publisher below skips cleanly if its secret is unset, so you can enable them incrementally or all at once:

| Channel | Account / Setup Steps | GitHub Secret(s) in `ZedPL/zedc` |
| --- | --- | --- |
| **WinGet (`ZedPL.Zed`)** | Fork `microsoft/winget-pkgs` (the workflow uses the `lukehutch` fork) and create a **classic** PAT with `public_repo` scope. Submit the first version to `microsoft/winget-pkgs` by hand; the action can only update a package that already exists there. | `WINGET_TOKEN` |
| **Omarchy & Arch Linux (`zedpl-bin` packages + `omarchy-pkgs` recipe)** | **Zero external account required!** CI automatically builds `.pkg.tar.zst` packages (`x86_64` & `aarch64`, installing all 4 standalone binaries `zedc`, `zedc-cross`, `zedi`, and `zedsh` plus `/usr/lib/zed/backends/libzed_*.so`) and publishes them to GitHub Releases. It also commits a `pacman` repo to `ZedPL/zedpl.github.io` (using `CHANNEL_BOT_PAT`), and generates the `omacom/omarchy-pkgs`-compatible `PKGBUILD` + `.omarchy/package.json` recipe. | Uses `CHANNEL_BOT_PAT` (no extra secret) |
| **Arch AUR (`zedpl-bin`) *(Deferred — AUR sign-ups closed)*** | **Currently skipped automatically** because AUR is not accepting new account sign-ups. Omarchy and Arch Linux users are served directly via the Channel 9 `zedpl` pacman repo and `PKGBUILD`. When AUR reopens sign-ups, create an account at <https://aur.archlinux.org/>, upload an Ed25519 SSH key, and add `AUR_SSH_PRIVATE_KEY` to activate automatically. | `AUR_SSH_PRIVATE_KEY` *(optional / deferred)* |
| **Fedora COPR (`zedpl/zedpl`)** | Create a Fedora Account at <https://accounts.fedoraproject.org/>, sign in at <https://copr.fedorainfracloud.org/>, create project `zedpl` (enable Fedora + EPEL x86_64/aarch64 chroots), and copy your API token block from <https://copr.fedorainfracloud.org/api/>. | `COPR_CONFIG` (full `~/.config/copr` block), optional `COPR_PROJECT` (defaults to `zedpl/zedpl`) |
| **npm (`@zedpl/cli`)** | The npm user `zedpl` owns the `@zedpl` scope, so no organization is needed. Shortly before the release, create a granular access token limited to staged publishing for `@zedpl/*`. The workflow stages all 7 packages; approve the 6 platform packages and then `@zedpl/cli` on npmjs.com. After that, switch to Trusted Publishing (a new configuration expires if unused for 2 days). | `NPM_TOKEN` |
| **PyPI (`zedpl`)** | Create PyPI account at <https://pypi.org/>; under **Your Account → Publishing → Add a new pending publisher**, add GitHub owner `ZedPL`, repo `zedc`, workflow `release.yml` (passwordless OpenID Connect, OIDC!), then set secret `PYPI_ENABLED=true` (or provide `PYPI_API_TOKEN`). | `PYPI_ENABLED` (`true`) or `PYPI_API_TOKEN` |
| **Chocolatey (`zedpl`)** | Create account at <https://community.chocolatey.org/> and copy your API key. | `CHOCO_API_KEY` |
| **VS Code Marketplace** | Sign in to Azure DevOps / Visual Studio Marketplace under publisher `zedpl`. Do not run `vsce unpublish`: it deletes the whole extension, not one version (see section 4). Enable OIDC Trusted Publishing or create a Marketplace PAT. | `VSCE_PAT` (optional if OIDC configured) |
| **Open VSX Registry** | Sign in at <https://open-vsx.org/>, claim namespace `zedpl`, and generate an access token. | `OVSX_PAT` |
| **Live Doc Playground & API Docs (`zedpl.org`, Channel 16)** | Automatically runs [`scripts/update_docs_site_release.sh`](../scripts/update_docs_site_release.sh) on every real `v*` release (`publish_docs_playground` job) with zero Rust: updates playground WASM, generates HTML API docs (`docs/site/api/`) via `zedc doc --out docs/site/api/` for `libzed` and Zed prelude/stdlib, verifies `docs/site/install.{sh,ps1}` byte-identity, runs `docs/site` `npm test`, and deploys to Firebase Hosting (`zed-live-docs`). | `FIREBASE_SERVICE_ACCOUNT_ZED_LIVE_DOCS` |

---

## 4. Dry-Run Testing & Cutting a Release

1. **Test everything safely with zero external publishing:**
   Go to **GitHub Actions → Release & Publish All Channels → Run workflow** with `dry_run = true`, `release_tag = <release-tag>` (and optional `bootstrap_tag = <seed-tag>`). This verifies all 6 native OS×ISA runners, hermetic Stage 2 → Stage 3 → Stage 4 fixpoint (`sha256(s3.o) == sha256(s4.o)`), QEMU `riscv64`, WASI, `.deb`/`.rpm`, npm, PyPI wheels, and channel manifests end-to-end with zero Rust.
2. **Never run `vsce unpublish`:** `vsce unpublish` cannot remove a single version; it deletes the entire VS Code extension permanently. Always release forward with a higher SemVer version in lockstep with `zedc`.
3. **Cut the real release (single action pushes ALL 16 channels after every test passes):**
   ```bash
   git tag -a <release-tag> -m "Zed <release-tag>"
   git push origin <release-tag>
   ```
