# `libzed` 3-Tier Distribution, Monotonic Timestamps, and `.zed_meta` Specification

**Status:** Normative (release packaging & installer contract)
**Helper:** `scripts/package_libzed_3tier.sh` (pure POSIX `sh`) & `zed/selfhost/stage1_driver/lib_tier_resolver.zed`
**Zero-Source LSP/MCP:** `zed/selfhost/stage1_driver/zabi_zed_meta_{types,codec,elf}.zed`, `zed/selfhost/lsp/lib_meta_provider.zed`, `zed/selfhost/bins/zedc_host/host_mcp_lib_meta.zed`
**Split Architecture:** Tier-1 Platform Core ([`ZedPL/libzed`](https://github.com/ZedPL/libzed)) vs Tier-2 Domain Frameworks ([`ZedPL/libzed-framework`](https://github.com/ZedPL/libzed-framework)), verified `0` upward edges by `scripts/verify_libzed_framework_split.zed`
**RTG Test Suite:** `scripts/tests/test_w225_05_libzed_3tier_packaging_rtg.sh`
**Related Spec:** [`COMPILER_ZABI_PACKAGING_AND_WASI.md`](./COMPILER_ZABI_PACKAGING_AND_WASI.md)

---

## 1. Overview

Every official ZedPL release archive and platform installer ships the `libzed` standard library as a **3-tier hierarchy** alongside a machine-readable `.zed_meta` manifest:

```text
<prefix>/<libdir>/libzed/
  ├── src/                       # Tier 1: pure-Zed .zed source modules      (mtime = T0)
  ├── zir/                       # Tier 2: pre-compiled .zir typed IR        (mtime = T1)
  ├── libzed.{so,dylib,dll,wasm} # Tier 3: pre-compiled shared lib / WASI    (mtime = T2)
  └── .zed_meta                  # libzed.meta/v1 manifest & mtime receipt   (mtime = T2)
```

where `<libdir>` is `lib` on Debian/Ubuntu, Arch/AUR, Omarchy, macOS/Homebrew, Nix, Windows, npm, WASI, Docker, mise/asdf, and PyPI, and `lib64` (`%{_libdir}`) on Fedora/RHEL/COPR `.rpm` packages.

The 3-tier layout enables:
1. **Zero-rebuild fast path (`Tier 3`)**: `zedc`, `zedc-cross`, and `zedi` link or load `libzed.{so,dylib,dll,wasm}` directly when host/target ABI matches.
2. **Cross-target specialization & inlining (`Tier 2`)**: `zedc-cross` consumes pre-lowered `.zir` modules from `zir/` without re-parsing or re-typechecking `libzed` sources.
3. **Full source transparency (`Tier 1`)**: LSP go-to-definition, hover docs, proof/law inspection, and source-level fallback read the exact `.zed` sources in `src/`.

This layout sits cleanly beside the existing runtime (`<libdir>/zed/rt/`) and orthogonal backend dynlibs (`<libdir>/zed/backends/libzed_{be,os}_*`).

---

## 2. Strict Monotonic Timestamp Contract (`src < zir < lib`)

To prevent spurious incremental cache invalidation or unnecessary recompilation of `libzed` on first invocation, every packaged and installed `libzed` tree **MUST** satisfy the strict monotonic modification-time (`mtime`) invariant:

$$\max_{f \in \text{src/}} \text{mtime}(f) \;<\; \min_{f \in \text{zir/}} \text{mtime}(f) \;\le\; \max_{f \in \text{zir/}} \text{mtime}(f) \;<\; \text{mtime}(\text{libzed.*})$$

and:

$$\max_{f \in \text{zir/}} \text{mtime}(f) \;<\; \text{mtime}(\text{.zed\_meta})$$

### 2.1 Deterministic Stamping Epochs

For reproducible builds, `scripts/package_libzed_3tier.sh` derives three strictly ascending Unix epochs from `SOURCE_DATE_EPOCH` (defaulting to `1767225600` = `2026-01-01T00:00:00Z`) and a positive step `S` (default `60` seconds):

| Tier | Contents | Stamped Epoch | Mode |
|------|----------|---------------|------|
| Tier 1 (`src/`) | All `.zed` source files & subdirectories | `T0 = BASE_EPOCH` | `0644` files / `0755` dirs |
| Tier 2 (`zir/`) | All `.zir` IR files & subdirectories | `T1 = BASE_EPOCH + S` | `0644` files / `0755` dirs |
| Tier 3 (`libzed.*`) | `libzed.so` / `libzed.dylib` / `libzed.dll` / `libzed.wasm` | `T2 = BASE_EPOCH + 2*S` | `0755` native / `0644` `.wasm` |
| Metadata (`.zed_meta`) | `libzed.meta/v1` manifest | `T2 = BASE_EPOCH + 2*S` | `0644` |

Equal timestamps (`T0 == T1` or `T1 == T2`) and inverted timestamps (`T0 > T1` or `T1 > T2`) are **hard errors** rejected by `package_libzed_3tier.sh verify`.

### 2.2 Archive & Package-Manager Preservation Rules

- **Tarballs (`.tar.xz`, `.tar.gz`)**: Pack after running `package_libzed_3tier.sh stage` (do **not** pass a single global `tar --mtime=...` override that collapses `T0`, `T1`, `T2` to one value). Extract without `-m` (`--touch`) so archive mtimes are preserved.
- **ZIP archives (Windows / Scoop / Chocolatey / WinGet)**: Preserve file timestamps at 2-second DOS granularity (the default `S = 60` seconds is well above the 2-second ZIP resolution).
- **`.deb` / `.rpm` (`nfpm`, `rpmbuild`)**: Install files with `cp -a` / `install -p` or run `package_libzed_3tier.sh stamp` at the end of `%install` / `package()` before archive assembly.
- **Nix (`flake.nix`)**: Because the Nix store resets all file mtimes to epoch `1` (`1970-01-01T00:00:01Z`) upon store registration, the Nix derivation stamps `src < zir < lib` inside `$out/lib/libzed` during `installPhase` and embeds the monotonic receipt in `.zed_meta`; `zedc` treats store paths where all three tiers equal epoch `1` with a valid `.zed_meta` receipt as immutable pre-verified store artifacts.
- **Homebrew (`Formula`)**: Copy `lib/libzed` preserving timestamps (`cp_r` or post-install `package_libzed_3tier.sh stamp`) inside `def install`.
- **Windows MSI (WiX)**: Preserve source file mtimes from the staged 3-tier tree during MSI harvest/packaging so `src < zir < libzed.dll` holds after installation.

---

## 3. `.zed_meta` Manifest Format (`libzed.meta/v1`)

Every staged `libzed` directory **MUST** contain a non-empty regular file `<libdir>/libzed/.zed_meta` (never a symlink) conforming to `libzed.meta/v1` (matching `libzed_meta_schema_version()` in `zed/selfhost/driver/analyzer_plugin_meta.zed`).

### Required `key=value` Fields

```ini
schema_version=libzed.meta/v1
package=libzed
version=<release-version>
target=x86_64-linux
tier1_src=src
tier2_zir=zir
tier3_lib=libzed.so
src_file_count=128
zir_file_count=128
mtime_src_epoch=1767225600
mtime_zir_epoch=1767225660
mtime_lib_epoch=1767225720
mtime_meta_epoch=1767225720
monotonic_invariant=src<zir<lib
```

In addition to the tree-level `.zed_meta` manifest, compiled Zed-native dynamic libraries and `.zir` artifacts embed binary `.zed_meta` (`ZMET\x00\x01`) container sections (`.zed_meta` in ELF, `__ZED,__zed_meta` in Mach-O, `.zedmeta` in PE, `zed_meta` in Wasm; `zabi_zed_meta_{types,codec,elf}.zed`, `extract_zed_meta_docs.zed`) carrying full type signatures, taint labels, 3-state blocking lattice values, units/facets, `mustConsume`/`onAbort` refs, and docstrings — enabling zero-source LSP 3.17 hover/completions/signature help (`lib_meta_provider.zed`) and MCP introspection (`host_mcp_lib_meta.zed`: `lib_meta_inspect`, `lib_meta_complete`, `lib_meta_signature`, `lib_meta_definition`), while automatically enabling go-to-definition into `src/` when Tier 1 source is installed.

Verification rules enforced by `package_libzed_3tier.sh verify`:
1. `.zed_meta` exists, is a regular file (not a symlink), and is non-empty.
2. `schema_version=libzed.meta/v1`, `package=libzed`, `tier1_src=src`, and `tier2_zir=zir` are present verbatim.
3. `tier3_lib=<name>` matches the single canonical Tier 3 artifact present in `<libdir>/libzed/` (`libzed.so`, `libzed.dylib`, `libzed.dll`, or `libzed.wasm`).
4. No symlinks exist anywhere under `src/`, `zir/`, `libzed.*`, or `.zed_meta`.

---

## 4. Path Resolution & `bin/lib` Prohibition

Consistent with `COMPILER_ZABI_PACKAGING_AND_WASI.md` and `zed/selfhost/bins/zedc_cross/libdir_resolver.zed`:

1. **Resolution Order**:
   - Explicit override: `$ZED_LIBZED_DIR` (if set, must pass path-safety checks).
   - Executable-relative sibling: `<exe_dir>/../lib/libzed` then `<exe_dir>/../lib64/libzed`.
   - System prefix fallbacks: `/usr/local/lib/libzed`, `/usr/lib/libzed`, `/usr/lib64/libzed` (Unix) or `%LOCALAPPDATA%\Programs\zedpl\lib\libzed`, `%ProgramFiles%\ZedPL\lib\libzed` (Windows).
2. **Hard Security Invariants (Fail-Closed)**:
   - **NEVER** install or resolve `libzed` under `bin/lib` or `bin/lib64` (`#errBinLibForbidden`).
   - **NEVER** accept `..` path-traversal segments in explicit stage roots, `--libzed-dir`, or `$ZED_LIBZED_DIR` (`#errPathTraversal`).
   - Stage roots containing `bin/lib` or `bin/lib64` are unconditionally rejected by `package_libzed_3tier.sh`.

---

## 5. Canonical Install Paths Across ALL Distribution Channels

Every release channel installs the 4 toolchain binaries (`zedc`, `zedc-cross`, `zedi`, `zedsh`) into `<prefix>/bin/`, pure-Zed runtime into `<prefix>/<libdir>/zed/rt/`, orthogonal backend dynlibs into `<prefix>/<libdir>/zed/backends/`, and the 3-tier `libzed` tree into `<prefix>/<libdir>/libzed/`.

| Distribution Channel | Recipe / Template | Binaries Path | Canonical 3-Tier `libzed` Path | Tier 3 Artifact |
|---|---|---|---|---|
| **Unix Installer (`install.sh`)** | `packaging/install.sh` | `~/.local/bin/` (or `$ZED_INSTALL_DIR`) | `~/.local/lib/libzed/` (sibling of `bin/`) | `libzed.so` / `libzed.dylib` |
| **Windows Installer (`install.ps1`)** | `packaging/install.ps1` | `%LOCALAPPDATA%\Programs\zedpl\bin\` | `%LOCALAPPDATA%\Programs\zedpl\lib\libzed\` | `libzed.dll` |
| **Debian / Ubuntu (`.deb`)** | `packaging/nfpm.yaml` | `/usr/bin/` | `/usr/lib/libzed/` | `libzed.so` |
| **Fedora / RHEL / COPR (`.rpm`)** | `packaging/copr/zedpl.spec.tmpl`, `packaging/nfpm.yaml` | `/usr/bin/` | `%{_libdir}/libzed/` (`/usr/lib64/libzed/`) | `libzed.so` |
| **Arch Linux AUR (`PKGBUILD`)** | `packaging/aur/PKGBUILD.tmpl` | `/usr/bin/` | `/usr/lib/libzed/` | `libzed.so` |
| **Omarchy (`PKGBUILD`)** | `packaging/omarchy/PKGBUILD.tmpl` | `/usr/bin/` | `/usr/lib/libzed/` | `libzed.so` |
| **Homebrew (`Formula`)** | `packaging/homebrew/zedpl.rb.tmpl` | `$(brew --prefix)/bin/` | `$(brew --prefix)/lib/libzed/` (`lib/"libzed"`) | `libzed.dylib` / `libzed.so` |
| **Nix Flake (`flake.nix`)** | `flake.nix` | `$out/bin/` | `$out/lib/libzed/` | `libzed.so` / `libzed.dylib` |
| **Windows MSI (WiX)** | Windows MSI installer | `%ProgramFiles%\ZedPL\bin\` | `%ProgramFiles%\ZedPL\lib\libzed\` | `libzed.dll` |
| **Windows Winget (`ZedPL.Zed`)** | WinGet package manifest | `<prefix>\bin\` | `<prefix>\lib\libzed\` | `libzed.dll` |
| **Windows Scoop** | `packaging/scoop/zedpl.json.tmpl` | `$dir\bin\` | `$dir\lib\libzed\` | `libzed.dll` |
| **Windows Chocolatey** | `packaging/chocolatey/tools/chocolateyinstall.ps1.tmpl` | `<extractDir>\bin\` | `<extractDir>\lib\libzed\` | `libzed.dll` |
| **npm (`@zedpl/cli-*`)** | `packaging/npm/build_npm_packages.mjs` | `<pkgDir>/bin/` | `<pkgDir>/lib/libzed/` | `libzed.so` / `libzed.dylib` / `libzed.dll` |
| **WASI Tarball** | `scripts/build_pure_zed_release.sh` | `<extractDir>/bin/{zedc,zedc-cross}.wasm` | `<extractDir>/lib/libzed/` | `libzed.wasm` |
| **Docker / GHCR** | `packaging/Dockerfile` | `/usr/local/bin/` | `/usr/local/lib/libzed/` | `libzed.so` |
| **mise / asdf** | `packaging/mise-asdf/bin/install` | `$ASDF_INSTALL_PATH/bin/` | `$ASDF_INSTALL_PATH/lib/libzed/` | `libzed.so` / `libzed.dylib` |
| **PyPI Wheels** | `packaging/pypi/build_wheels.mjs` | `<dataRoot>/scripts/` | `<dataRoot>/lib/libzed/` | `libzed.so` / `libzed.dylib` / `libzed.dll` |

### Per-Channel Notes

- **`install.sh` / `install.ps1`**: Derive `<prefix>` by stripping the trailing `/bin` (or `\bin`) segment from the install directory, reject `bin/lib` and `bin/lib64` both in the extracted archive and in any user-supplied `ZED_LIB_DIR` / `ZED_LIBZED_DIR`, and preserve extracted mtimes (`tar -xf` without `-m`; PowerShell `Expand-Archive` preserves ZIP entry timestamps).
- **`.deb` / `.rpm`**: `.deb` maps staged `lib/libzed/` -> `/usr/lib/libzed/`; `.rpm` maps staged `lib64/libzed/` (or `lib/libzed/`) -> `%{_libdir}/libzed/` (`/usr/lib64/libzed/` on 64-bit Fedora/RHEL). Both verify `package_libzed_3tier.sh verify` prior to packaging.
- **AUR & Omarchy (`PKGBUILD`)**: Copy `lib/libzed/{src,zir,libzed.so,.zed_meta}` into `${pkgdir}/usr/lib/libzed/` with timestamps preserved (`cp -a`), then run `package_libzed_3tier.sh verify --libzed-dir "${pkgdir}/usr/lib/libzed" --stage-root "${pkgdir}/usr"`.
- **Homebrew**: Install `lib/libzed` into `lib/"libzed"` inside `def install`, keeping `bin/` free of nested `lib/` directories.
- **Nix (`flake.nix`)**: Stage `$out/lib/libzed/{src,zir,libzed.{so,dylib},.zed_meta}` in `installPhase` and verify in `checkPhase` before Nix store normalization.
- **Windows MSI / Winget / Scoop / Chocolatey**: Unpack the `lib\libzed\` directory as a sibling of `bin\`; `libzed.dll` is the Tier 3 artifact and `.zed_meta` records `tier3_lib=libzed.dll`.
- **npm & WASI**: Platform npm packages (`@zedpl/cli-linux-x64`, `@zedpl/cli-linux-arm64`, `@zedpl/cli-darwin-x64`, `@zedpl/cli-darwin-arm64`, `@zedpl/cli-win32-x64`, `@zedpl/cli-win32-arm64`) include `lib/libzed/` matching their `dylibExt`; WASI release tarballs include `lib/libzed/libzed.wasm` alongside `src/`, `zir/`, and `.zed_meta`.

---

## 6. Helper CLI & Verification

### Staging a 3-Tier `libzed` Tree

```sh
scripts/package_libzed_3tier.sh stage \
  --stage-root /path/to/release-stage \
  --src-dir /path/to/libzed/src \
  --zir-dir /path/to/libzed/zir \
  --lib-file /path/to/build/libzed.so \
  --lib-subdir lib \
  --version <release-version> \
  --target x86_64-linux
```

### Re-Stamping Monotonic Timestamps

```sh
scripts/package_libzed_3tier.sh stamp \
  --libzed-dir /path/to/release-stage/lib/libzed \
  --base-epoch "${SOURCE_DATE_EPOCH:-1767225600}" \
  --step 60
```

### Verifying Layout, `.zed_meta`, and Timestamp Invariants

```sh
scripts/package_libzed_3tier.sh verify \
  --libzed-dir /path/to/release-stage/lib/libzed \
  --stage-root /path/to/release-stage
```

### Built-In Self-Test & RTG Suite

```sh
scripts/package_libzed_3tier.sh --self-test
scripts/tests/test_w225_05_libzed_3tier_packaging_rtg.sh
```
