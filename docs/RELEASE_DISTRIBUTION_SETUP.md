# ZedPL Multi-Channel Release, Code Signing & Distribution Setup Guide

This document enumerates every external account, repository, signing certificate, and GitHub Actions secret required to run the single-action unified release pipeline ([`.github/workflows/release.yml`](../.github/workflows/release.yml)), which ships **`zedc`** (compiler/LSP/MCP), **`zedi`** (interpreter/JIT/REPL), and **`zedsh`** (shell) under package **`zedpl`** across all 16 channels (including rebuilding and redeploying the live `zedpl.org` browser playground WASM compiler via [`scripts/update_playground_wasm.sh`](../scripts/update_playground_wasm.sh)) strictly after all Cross-OS × Cross-ISA (native + QEMU + WASI) tests pass.

---

## 1. Code Signing & Notarization Secrets (Fail-Closed on Real Releases)

Dry-run dispatches (`workflow_dispatch` with `dry_run: true`) run without signing secrets. Real `v*` tag releases **require** macOS and Windows signing secrets so users never hit Gatekeeper or SmartScreen blocks.

### A. macOS Developer ID Signing & Apple Notarization (`org.zedpl.*`)
*(Requires an Apple Developer Program membership, $99/year, and your Mac for the one-time `.p12` export.)*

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
3. `ZedPL/setup-zed` (receives `action.yml` → `uses: ZedPL/setup-zed@v0.0.1`)
4. *(Optional)* `ZedPL/asdf-zedpl` (copy `packaging/mise-asdf/` → `mise use asdf:ZedPL/asdf-zedpl`)

Create a **Fine-Grained GitHub PAT** with `Contents: Read and write` scoped to `ZedPL/homebrew-tap`, `ZedPL/scoop-bucket`, `ZedPL/setup-zed`, and `ZedPL/zedpl.github.io`, and save it as secret:
- `CHANNEL_BOT_PAT`

*(GitHub Releases, GHCR `ghcr.io/zedpl/zedpl`, SLSA provenance, and `flake.nix` require **zero** extra secrets — they use `GITHUB_TOKEN` automatically!)*

---

## 3. External Package Registry Accounts & Secrets

Every external publisher below skips cleanly if its secret is unset, so you can enable them incrementally or all at once:

| Channel | Account / Setup Steps | GitHub Secret(s) in `ZedPL/zedc` |
| --- | --- | --- |
| **WinGet (`ZedPL.Zed`)** | Fork `microsoft/winget-pkgs` (the workflow uses the `lukehutch` fork) and create a **classic** PAT with `public_repo` scope. Submit the first version to `microsoft/winget-pkgs` by hand; the action can only update a package that already exists there. | `WINGET_TOKEN` |
| **Omarchy & Arch Linux (`zedpl-bin` packages + `omarchy-pkgs` recipe)** | **Zero external account required!** CI automatically builds `.pkg.tar.zst` packages (`x86_64` & `aarch64`) and publishes them to GitHub Releases. It also commits a `pacman` repo to `ZedPL/zedpl.github.io` (using `CHANNEL_BOT_PAT`), but `zedpl.org` is served by Firebase, so that repo has no public `zedpl.org` URL yet. CI also generates the `omacom/omarchy-pkgs`-compatible `PKGBUILD` + `.omarchy/package.json` recipe (`omarchy pkg add zedpl-bin` once upstreamed to `omacom/omarchy-pkgs`). | Uses `CHANNEL_BOT_PAT` (no extra secret) |
| **Arch AUR (`zedpl-bin`) *(Deferred — AUR sign-ups closed)*** | **Currently skipped automatically** because AUR is not accepting new account sign-ups. Omarchy and Arch Linux users are served directly via the Channel 9 `zedpl` pacman repo and `PKGBUILD`. When AUR reopens sign-ups, create an account at <https://aur.archlinux.org/>, upload an Ed25519 SSH key, and add `AUR_SSH_PRIVATE_KEY` to activate automatically. | `AUR_SSH_PRIVATE_KEY` *(optional / deferred)* |
| **Fedora COPR (`zedpl/zedpl`)** | Create a Fedora Account at <https://accounts.fedoraproject.org/>, sign in at <https://copr.fedorainfracloud.org/>, create project `zedpl` (enable Fedora + EPEL x86_64/aarch64 chroots), and copy your API token block from <https://copr.fedorainfracloud.org/api/>. | `COPR_CONFIG` (full `~/.config/copr` block), optional `COPR_PROJECT` (defaults to `zedpl/zedpl`) |
| **npm (`@zedpl/cli`)** | The npm user `zedpl` owns the `@zedpl` scope, so no organization is needed. Shortly before the release, create a granular access token limited to staged publishing for `@zedpl/*`. The workflow stages all 7 packages; approve the 6 platform packages and then `@zedpl/cli` on npmjs.com. After that, switch to Trusted Publishing (a new configuration expires if unused for 2 days). | `NPM_TOKEN` |
| **PyPI (`zedpl`)** | Create PyPI account at <https://pypi.org/>; under **Your Account → Publishing → Add a new pending publisher**, add GitHub owner `ZedPL`, repo `zedc`, workflow `release.yml` (passwordless OIDC!), then set secret `PYPI_ENABLED=true` (or provide `PYPI_API_TOKEN`). | `PYPI_ENABLED` (`true`) or `PYPI_API_TOKEN` |
| **Chocolatey (`zedpl`)** | Create account at <https://community.chocolatey.org/> and copy your API key. | `CHOCO_API_KEY` |
| **VS Code Marketplace** | Sign in to Azure DevOps / Visual Studio Marketplace under publisher `zedpl`. Do not run `vsce unpublish`: it deletes the whole extension, not one version (see section 4). Enable OIDC Trusted Publishing or create a Marketplace PAT. | `VSCE_PAT` (optional if OIDC configured) |
| **Open VSX Registry** | Sign in at <https://open-vsx.org/>, claim namespace `zedpl`, and generate an access token. | `OVSX_PAT` |
| **Live Doc Playground (`zedpl.org`)** | Automatically runs [`scripts/update_playground_wasm.sh`](../scripts/update_playground_wasm.sh) on every real `v*` release (`publish_docs_playground` job), rebuilds `docs/site/wasm/zed_playground.wasm` for the released `zedc` version, runs `docs/site` `npm test`, and commits the updated WASM binary back to `main` so Firebase/Pages hosting immediately serves the newly released `zedc` version. | Uses `GITHUB_TOKEN` (no extra secret) |

---

## 4. Dry-Run Testing & Cutting a Release

1. **Test everything safely with zero external publishing:**
   Go to **GitHub Actions → Release & Publish All Channels → Run workflow** with `dry_run = true`, `release_tag = v0.9.1`. This verifies all 6 native OS×ISA runners, QEMU `riscv64`, WASI, `.deb`/`.rpm`, npm, PyPI wheels, and channel manifests end-to-end.
2. **Never run `vsce unpublish`:** `vsce unpublish` cannot remove a single version; it deletes the entire VS Code extension permanently. Always release forward with a higher SemVer version (`0.9.0`, `0.9.1`, …) in lockstep with `zedc`.
3. **Cut the real release (single action pushes ALL 16 channels after every test passes):**
   ```bash
   git tag -a v0.9.1 -m "Zed v0.9.1"
   git push origin v0.9.1
   ```
