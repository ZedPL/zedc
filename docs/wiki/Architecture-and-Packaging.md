# Architecture and Packaging (`ZedPL`)

This wiki guide summarizes the `ZedPL` compiler architecture, Zero-C-Shim pure-RT runtime, opt-in `--valgrind-slab` Memcheck mode (0% default overhead), four-binary split, `12` orthogonal `ZABI v1` plugins, lazy user dylib loading, macOS Hardened Runtime JIT support, WASI `wasmtime` parity, and direct Kintex-7 FPGA OpenXC7 flow. For deep technical internals and verification scripts, see [`docs/v091_features/COMPILER_ZABI_PACKAGING_AND_WASI.md`](../v091_features/COMPILER_ZABI_PACKAGING_AND_WASI.md).

## Four-Binary Toolchain Split

`ZedPL` ships four tree-shaken standalone binaries compiled from separate `main.zed` entrypoints under `zed/selfhost/bins/` (zero symlinks), all sharing the pure-Zed declarative `@cli` schema engine (`zed/selfhost/bins/cli_main_schemas.zed`):

- **`zedc`** (`zed/selfhost/bins/zedc_host/main.zed`): Statically linked host-only compiler, checker, formatter, test/PMU runner, LSP 3.17 server, and MCP server. Zero foreign backends and zero shared-library dependencies; `--target`, `--backend-dir`, and `--list-backends` are intentionally absent.
- **`zedc-cross`** (`zed/selfhost/bins/zedc_cross/main.zed`): Dynamic cross-compiler owning `--target`, `--list-backends`, `--backend-dir`, `--part`, and `--emit=bit|fasm|sv`. Dynamically loads `12` orthogonal `ZABI v1` plugins (`8` `libzed_be_*` ISA backends × `4` `libzed_os_*` OS layers).
- **`zedi`** (`zed/selfhost/bins/zedi/main.zed`): Standalone interpreter/JIT script runner and multi-line REPL.
- **`zedsh`** (`zed/selfhost/bins/zedsh/main.zed`): Standalone `/etc/shells`-compatible interactive and scripting shell.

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

## Zero-C-Shim Pure-RT, `BOOT v27`, & Opt-In `--valgrind-slab`

- **Zero-C-Shim pure-RT:** All production binaries link against the pure-Zed runtime (`lib/zed/rt/libzed_rt_pure.a`) and CRT-free startup object (`lib/zed/rt/zed_start.o`) using `ld.lld -static -nostdlib` (with `--wrap=__rt_sys_mmap` / `--wrap=__rt_sys_munmap`) — zero C runtime shims and zero `libc` or `-lm` dependencies. `BOOT v27` (`scripts/run_boot_v27_zero_c_shim_release_pipeline.py`) proves byte-identical self-hosting (`sha256(s3) == sha256(s4)`) with `0` Perceus RC leaks under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`.
- **Opt-in `--valgrind-slab` (`0%` default overhead):** Default builds compile `s1_abi_slab_hooks.zed` (`SLAB_HOOKS_ENABLED = 0`) with zero Valgrind symbols, magic NOPs, or redzones. Passing `--valgrind-slab` to `scripts/pure_zed_rt_link_helper.py` or `scripts/stage_z20d_zero_c_shim_cutover_gate.py` builds `libzed_rt_pure_valgrind.a` with `s1_vg_slab_enabled.zed` + pure-Zed `s1_vg_client_req_elf.zed` (`688 B` `z20a_vg_client_req.o`), adding 16-byte leading/trailing `NOACCESS` redzones and Memcheck client-request hooks catching leaks, UAF, OOB writes, and uninitialized recycled-slot reads.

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
| WASI Bundle (`wasm32-wasip1`) | `zedpl-<version>-wasm32-wasi.tar.xz` | `lib/zed/backends/libzed_*.wasm` |

### Bare-Metal, Accelerator, & Kintex-7 OpenXC7 Targets

Four backends run under `#osNoneBareMetal` (`zed/selfhost/bins/zabi_plugin_manifest.zed`) and require **zero** OS plugin:

- `libzed_be_mcu` (AVR8, Cortex-M, RV32)
- `libzed_be_kintex7` (Xilinx Series-7 / Kintex-7 FPGA direct `.bit`, `.fasm`, `.sv` via `prjxray-db` / OpenXC7 flow, EXDC `LUT6`, CDCL SAT-sweep, miter FEC, UG470 Word-50 ECC + CRC32-C)
- `libzed_be_ptx` (CUDA PTX)
- `libzed_be_spirv` (Vulkan / OpenCL SPIR-V)

## macOS Hardened Runtime, Lazy Dylibs, and WASI `wasmtime` Parity

- **macOS Hardened Runtime without JIT `SIGKILL`:** Signed with `com.apple.security.cs.allow-jit`, `com.apple.security.cs.allow-unsigned-executable-memory`, and `com.apple.security.cs.disable-library-validation` (`packaging/macos/entitlements.plist`); enforces `MAP_JIT` and `_pthread_jit_write_protect_np` (`rt_exp_macos_libsystem.zed`) and embeds pure-Zed `LC_CODE_SIGNATURE` superblobs with zero Xcode dependency.
- **Symbol Isolation & Lazy User `ZABI v1` Dylibs (`s1_gap_zabi_user_dl.zed`):** Only explicit `@export("c", ...)` / `@export_c(...)` symbols enter `.dynsym` (`DEFAULT` visibility); Zed-native exports stay `STV_HIDDEN` behind `.zed_abi` 128-bit type hashes. `s1_zabi_user_dl_*` binds `.zed_got` slots atomically, locks them read-only via hardware `s1_mprotect_ro` (`Zed-RELRO`), and shares host Perceus RC across `.so` boundaries (`0` leaks verified by `scripts/test_w213_07_user_zabi_dylib_e2e.py`).
- **WASI `wasmtime` Parity:** `zedc.wasm` and `zedc-cross.wasm` (+ `12` modular `.wasm` plugins) run directly under `wasmtime` (`wasm32-wasip1`) and emit runnable Gen-2 `.wasm` modules; the browser playground (`docs/site/wasm/zed_playground.wasm`) runs the real compiler ABI with zero imports.

## Quick Verification Commands

```bash
# Verify all four standalone binaries (zero LD_LIBRARY_PATH)
zedc --version && zedc-cross --version && zedi --version && zedsh --version

# Inspect loaded ZABI v1 backend/OS plugins
zedc-cross --list-backends --json

# Run WASI compiler under wasmtime
wasmtime run zedc-wasm32-wasi.wasm version
wasmtime run zedc-cross-wasm32-wasi.wasm --list-backends

# Build Kintex-7 FPGA bitstream (direct ZIR -> .bit)
zedc-cross build --target=kintex7 --part=xc7k70t --emit=bit design.zed -o design.bit
```
