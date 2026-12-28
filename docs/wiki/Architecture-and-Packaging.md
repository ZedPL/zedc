# Architecture and Packaging (`ZedPL` `v0.9.1`)

This wiki guide summarizes the `ZedPL` `v0.9.1` compiler architecture, Zero-C-Shim runtime, four-binary split, `ZABI v1` plugin layout, and WebAssembly/WASI distribution model. For deep technical internals and verification scripts, see [`docs/v091_features/COMPILER_ZABI_PACKAGING_AND_WASI.md`](../v091_features/COMPILER_ZABI_PACKAGING_AND_WASI.md).

## Four-Binary Toolchain Split

`ZedPL` `v0.9.1` ships four tree-shaken standalone binaries compiled from separate `main.zed` entrypoints under `zed/selfhost/bins/` (zero symlinks):

- **`zedc`** (`zed/selfhost/bins/zedc_host/main.zed`): Statically linked host-only compiler, checker, formatter, test/PMU runner, LSP 3.17 server, and MCP server. Zero foreign backends and zero shared-library dependencies; `--target`, `--backend-dir`, and `--list-backends` are intentionally absent.
- **`zedc-cross`** (`zed/selfhost/bins/zedc_cross/main.zed`): Dynamic cross-compiler owning `--target`, `--list-backends`, `--backend-dir`, `--part`, and `--emit=bit|fasm|sv`. Dynamically loads `12` orthogonal `ZABI v1` plugins (`8` `libzed_be_*` ISA backends × `4` `libzed_os_*` OS layers).
- **`zedi`** (`zed/selfhost/bins/zedi/main.zed`): Standalone interpreter/JIT script runner and multi-line REPL.
- **`zedsh`** (`zed/selfhost/bins/zedsh/main.zed`): Standalone interactive shell.

```mermaid
flowchart LR
    SRC["Zed Source (.zed)"]
    HOST["zedc (host-only static)"]
    CROSS["zedc-cross (ZABI v1 loader)"]
    PLUG["12 Plugins in lib/zed/backends/"]
    RT["Pure-Zed RT (libzed_rt_pure.a + zed_start.o)"]
    OUT["Native ELF / Mach-O / PE / WASI / Kintex-7 .bit"]
    SRC --> HOST --> RT --> OUT
    SRC --> CROSS --> PLUG --> OUT
```

## Zero-C-Shim Runtime and `BOOT v27`

All production `v0.9.1` binaries link against the pure-Zed runtime (`lib/zed/rt/libzed_rt_pure.a`) and CRT-free startup object (`lib/zed/rt/zed_start.o`) using `ld.lld -static -nostdlib` with zero C runtime shims and zero `libc` or `-lm` dependencies. The `BOOT v27` release pipeline (`scripts/run_boot_v27_zero_c_shim_release_pipeline.py`) proves byte-identical self-hosting (`sha256(s3) == sha256(s4)`) with zero Perceus RC leaks under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`.

## Directory Layout and Installer Channels

Every installer and package manager places binaries in `<prefix>/bin/` and `ZABI v1` plugins in a sibling `lib` or `lib64` directory — **never** `bin/lib/`. `zedc-cross` discovers plugins automatically from its own executable path with zero `LD_LIBRARY_PATH`:

| Platform / Channel | Install Command | `ZABI v1` Backends Path |
| --- | --- | --- |
| Linux / macOS (`install.sh`) | `curl -fsSL https://zedpl.org/install.sh \| sh` | `~/.local/lib/zed/backends/` |
| Homebrew | `brew install zedpl/tap/zedpl` | `$(brew --prefix)/lib/zed/backends/` |
| Debian / Ubuntu (`.deb`) | `packaging/nfpm.yaml` | `/usr/lib/zed/backends/` |
| Fedora / RHEL (`.rpm` / COPR) | `packaging/copr/zedpl.spec.tmpl` | `/usr/lib64/zed/backends/` |
| Arch / AUR / Omarchy | `packaging/aur/PKGBUILD.tmpl` | `/usr/lib/zed/backends/` |
| Nix Flake | `flake.nix` | `$out/lib/zed/backends/` |
| Docker / GHCR | `packaging/Dockerfile` | `/usr/local/lib/zed/backends/` |
| Windows (`install.ps1` / Scoop / Chocolatey / WinGet) | `winget install ZedPL.Zed` | `<prefix>\lib\zed\backends\` |
| WASI Bundle (`wasm32-wasip1`) | `zedpl-v0.9.1-wasm32-wasi.tar.xz` | `lib/zed/backends/libzed_*.wasm` |

### Bare-Metal and Accelerator Targets

Four backends run under `#osNoneBareMetal` (`zed/selfhost/bins/zabi_plugin_manifest.zed`) and require **zero** OS plugin:

- `libzed_be_mcu` (AVR8, Cortex-M, RV32)
- `libzed_be_kintex7` (Xilinx Series-7 / Kintex-7 FPGA `.bit`, `.fasm`, `.sv`)
- `libzed_be_ptx` (CUDA PTX)
- `libzed_be_spirv` (Vulkan / OpenCL SPIR-V)

## macOS Hardened Runtime, Symbol Isolation, and WASI

- **macOS Zero-Xcode JIT:** Signed with `com.apple.security.cs.allow-jit`, `com.apple.security.cs.allow-unsigned-executable-memory`, and `com.apple.security.cs.disable-library-validation` (`packaging/macos/entitlements.plist`); enforces `MAP_JIT` and `_pthread_jit_write_protect_np` in `zed/prelude/rt_exports_macos/rt_exp_macos_libsystem.zed`.
- **Symbol Isolation & W^X `.zed_got`:** Only explicit `@export("c", ...)` / `@export_c(...)` symbols enter `.dynsym` (`DEFAULT` visibility); Zed-native exports stay `STV_HIDDEN` behind `.zed_abi` 128-bit type hashes, with indirect calls routed through `.zed_got` slots locked read-only via `s1_mprotect_ro` (`Zed-RELRO`).
- **WASI Self-Hosting:** `zedc.wasm` and `zedc-cross.wasm` run directly under `wasmtime` (`wasm32-wasip1`) and emit runnable Gen-2 `.wasm` modules; the browser playground (`docs/site/wasm/zed_playground.wasm`) runs the real compiler ABI with zero imports.

## Quick Verification Commands

```bash
# Verify all four standalone binaries (zero LD_LIBRARY_PATH)
zedc --version && zedc-cross --version && zedi --version && zedsh --version

# Inspect loaded ZABI v1 backend/OS plugins
zedc-cross --list-backends --json

# Run WASI compiler under wasmtime
wasmtime run zedc-wasm32-wasi.wasm version
wasmtime run zedc-cross-wasm32-wasi.wasm --list-backends
```
