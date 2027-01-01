# Architecture and Packaging (`ZedPL`)

This wiki guide summarizes the `ZedPL` 100% pure-Zed (`0` `.py` files) compiler architecture, shared Low-ZIR canonicalization, target instruction-selection, & final peephole passes (Waves L1–L3), Zero-C-Shim pure-RT runtime, opt-in `--valgrind-slab` Memcheck mode (0% default overhead), four-binary split, `12` orthogonal `ZABI v1` plugins, 3-tier `libzed` distribution + `.zed_meta` zero-source LSP/MCP vs `ZedPL/libzed-framework` split, lazy user dylib loading, macOS Hardened Runtime JIT support, WASI `wasmtime` parity, and direct Kintex-7 FPGA OpenXC7 flow. For deep technical internals, see [`COMPILER_ZABI_PACKAGING_AND_WASI.md`](../v091_features/COMPILER_ZABI_PACKAGING_AND_WASI.md) and [`LIBZED_DISTRIBUTION_AND_METADATA.md`](../v091_features/LIBZED_DISTRIBUTION_AND_METADATA.md).

## Four-Binary Toolchain Split & Zero-Python Tooling

`ZedPL` ships four tree-shaken standalone binaries compiled from separate `main.zed` entrypoints under `zed/selfhost/bins/` (zero symlinks), all powered by declarative `@cli` schemas (`zed/selfhost/bins/cli_main_schemas.zed`, `static_cli_args.zed`, `lower_cli_args.zed`):

- **`zedc`** (`zed/selfhost/bins/zedc_host/main.zed`): Statically linked host-only compiler, checker, formatter, test/PMU runner, LSP 3.17 server, and MCP server. Zero foreign backends and zero shared-library dependencies; `--target`, `--backend-dir`, and `--list-backends` are intentionally absent.
- **`zedc-cross`** (`zed/selfhost/bins/zedc_cross/main.zed`): Dynamic cross-compiler owning `--target`, `--list-backends`, `--backend-dir`, `--part`, and `--emit=bit|fasm|sv`. Dynamically loads `12` orthogonal `ZABI v1` plugins (`8` `libzed_be_*` ISA backends × `4` `libzed_os_*` OS layers).
- **`zedi`** (`zed/selfhost/bins/zedi/main.zed`): Standalone interpreter/JIT script runner and multi-line REPL.
- **`zedsh`** (`zed/selfhost/bins/zedsh/main.zed`): Standalone `/etc/shells`-compatible interactive and scripting shell.
- **Zero-Python Pure-Zed Repository (`0` `.py` files):** All CI, release, codemod, evergreen-docs, packaging, bootstrap, Valgrind, and benchmark gates run in pure Zed via `zed/selfhost/tooling/check_zero_python.zed` and `zed/selfhost/tooling/zed_repo_gate.zed` (`scripts/lib_zed_repo_gate.sh`).

```mermaid
%%{init: {'flowchart': {'wrappingWidth': 300, 'padding': 16, 'nodeSpacing': 28, 'rankSpacing': 36}}}%%
flowchart LR
    SRC["`**Zed Source**
    (.zed)`"]
    HOST["`**zedc**
    Host-only static compiler`"]
    CROSS["`**zedc-cross**
    ZABI v1 dynamic loader`"]
    PLUG["`**12 Backend Plugins**
    lib/zed/backends/`"]
    RT["`**Pure-Zed RT**
    libzed&#95;rt&#95;pure.a + zed&#95;start.o`"]
    OUT["`**Target Artifact**
    Native ELF / Mach-O / PE / WASI / Kintex-7 .bit`"]
    SRC --> HOST --> RT --> OUT
    SRC --> CROSS --> PLUG --> OUT
```

## Shared Low-ZIR Canonicalization, Selection & Peephole Passes (Waves L1–L3)

Before ISA emission, the pure-Zed Low-ZIR optimizer runs three synergistic waves (all `@cryptosafe`-preserving and fail-closed on `ir_validate`):

- **Wave L1 (`zed/selfhost/stage1_driver/low_zir_peephole_final.zed`, step `41`):** Bounded 4-round fixpoint combining algebraic/bitwise identities, pow2 strength reduction, redundant narrow-mask elision, intra-block load-after-store forwarding & DSE, compare/branch/trampoline/diamond `IR[#select]` cleanup, local Perceus RC pair cancellation & immortal elision, and cascading pure DCE (plus `ZABI_PERCEUS_LAYOUT_HASH` and `-20..-23` pseudo-symbol isolation).
- **Wave L2 (`zed/selfhost/stage1_driver/ir_opt_lowzir_canon.zed`):** Dominated bounds-check & niche/tag-discriminant elimination (`bounds_niche_elim.zed`), `[base + idx*scale + disp]` SIB address-mode folding + overflow-safe constant-divisor magic-multiplier strength reduction (`addrmode_constdiv.zed`), and cold failure-path/bounds-trap outlining + identical stub tail-merging (`cold_trap_outline.zed`).
- **Wave L3 (`zed/selfhost/opt/lowzir_{prims,select,peep}/`):** Cross-ISA Low-ZIR primitives (bitops/saturating, dense bitpack, RC reuse, SIMD `f32x4`, structured CFG), direct target instruction-selection rules (`x64`, `arm64`, `rv64`, `wasm`, `gpu_ptx_spirv`, `mcu_fpga` narrow legalization), and peepholes (`local_cse_gvn`, `licm_hoist_pure`, `copy_dse_lse`, `cfg_select_thread`, `epilogue_tailmerge`, `iv_strength_red`, `rc_loop_hoist`, `fat_slice_sroa`, `tagged_union_niche`, `const_div_bitmask`, `slab_bump_fastpath`).

## 3-Tier `libzed` Platform Core, Binary `.zed_meta` Zero-Source LSP/MCP, & `libzed-framework` Split

- **Platform vs Framework DAG Split (`0` Upward Edges):** Official libraries split cleanly into Tier-1 Platform Core ([`ZedPL/libzed`](https://github.com/ZedPL/libzed): `16` core packages + isolated `src/linalg/`, `388` `src/` files) and Tier-2 Domain Frameworks ([`ZedPL/libzed-framework`](https://github.com/ZedPL/libzed-framework): `zedqlite`, `db`, `ml*`, ML/AD/quant `tensor`, `dataframe`, `charting`, `smt`/`fuzz_smt`/`tla_model`, `net_server`, robotics/MCU/audio/DSP/sim/cluster, `431` `src/` files), verified `0` upward edges by `scripts/verify_libzed_framework_split.zed` and `zed/selfhost/tooling/check_libzed_no_duplication.zed`.
- **3-Tier Layout (`src/` + `zir/` + `libzed.*` + `.zed_meta`):** Every installer stages `<libdir>/libzed/{src/,zir/,libzed.{so,dylib,dll,wasm},.zed_meta}` with strict monotonic timestamps (`mtime(src) < mtime(zir) < mtime(lib)`, staged & audited by `scripts/package_libzed_3tier.sh` and resolved in precedence `dylib > .zir > .zed` by `zed/selfhost/stage1_driver/lib_tier_resolver.zed`).
- **Zero-Source LSP & MCP via Binary `.zed_meta` (`ZMET\x00\x01`):** Embedded `.zed_meta` sections (`.zed_meta` ELF, `__ZED,__zed_meta` Mach-O, `.zedmeta` PE, `zed_meta` Wasm; `zabi_zed_meta_{types,codec,elf}.zed`, `extract_zed_meta_docs.zed`) deliver full types, taint labels, blocking states, units/facets, `mustConsume`/`onAbort` refs, and docstrings to LSP 3.17 (`zed/selfhost/lsp/lib_meta_provider.zed`) and MCP (`zed/selfhost/bins/zedc_host/host_mcp_lib_meta.zed`: `lib_meta_inspect`, `lib_meta_complete`, `lib_meta_signature`, `lib_meta_definition`) with zero source present, automatically enabling go-to-definition into `src/` when installed.

## Zero-C-Shim Pure-RT, `BOOT v27`, & Opt-In `--valgrind-slab`

- **Zero-C-Shim pure-RT:** All production binaries link against the pure-Zed runtime (`lib/zed/rt/libzed_rt_pure.a`) and CRT-free startup object (`lib/zed/rt/zed_start.o`) using `ld.lld -static -nostdlib` (with `--wrap=__rt_sys_mmap` / `--wrap=__rt_sys_munmap`) — zero C runtime shims and zero `libc` or `-lm` dependencies. `BOOT v27` (`bash scripts/lib_zed_repo_gate.sh run boot-v27`, `zed/selfhost/tooling/verify_boot_fixpoint.zed`) proves byte-identical self-hosting (`sha256(s3) == sha256(s4)`) with `0` Perceus RC leaks under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`.
- **Opt-in `--valgrind-slab` (`0%` default overhead):** Default builds compile `s1_abi_slab_hooks.zed` (`SLAB_HOOKS_ENABLED = 0`) with zero Valgrind symbols, magic NOPs, or redzones. Passing `--valgrind-slab` via `bash scripts/lib_zed_repo_gate.sh run rt-link-helper -- --valgrind-slab` or `run stage-z20d -- --valgrind-slab` builds `libzed_rt_pure_valgrind.a` with `s1_vg_slab_enabled.zed` + pure-Zed `s1_vg_client_req_elf.zed` (`688 B` `z20a_vg_client_req.o`), adding 16-byte leading/trailing `NOACCESS` redzones and Memcheck client-request hooks catching leaks, UAF, OOB writes, and uninitialized recycled-slot reads.

## Directory Layout and Installer Channels

Every installer and package manager places binaries in `<prefix>/bin/`, `ZABI v1` plugins in `<prefix>/<libdir>/zed/backends/`, pure-Zed runtime in `<prefix>/<libdir>/zed/rt/`, and 3-tier `libzed` in `<prefix>/<libdir>/libzed/` — **never** `bin/lib/`. `zedc-cross` discovers plugins automatically from its own executable path with zero `LD_LIBRARY_PATH`:

| Platform / Channel | Install Command | `ZABI v1` Backends & 3-Tier `libzed` Paths |
| --- | --- | --- |
| Linux / macOS (`install.sh`) | `curl -fsSL https://zedpl.org/install.sh \| sh` | `~/.local/lib/zed/backends/`, `~/.local/lib/libzed/` |
| Homebrew | `brew install zedpl/tap/zedpl` | `$(brew --prefix)/lib/zed/backends/`, `$(brew --prefix)/lib/libzed/` |
| Debian / Ubuntu (`.deb`) | `packaging/nfpm.yaml` | `/usr/lib/zed/backends/`, `/usr/lib/libzed/` |
| Fedora / RHEL (`.rpm` / COPR) | `packaging/copr/zedpl.spec.tmpl` | `/usr/lib64/zed/backends/`, `/usr/lib64/libzed/` |
| Arch / AUR / Omarchy | `packaging/aur/PKGBUILD.tmpl` | `/usr/lib/zed/backends/`, `/usr/lib/libzed/` |
| Nix Flake | `flake.nix` | `$out/lib/zed/backends/`, `$out/lib/libzed/` |
| Docker / GHCR | `packaging/Dockerfile` | `/usr/local/lib/zed/backends/`, `/usr/local/lib/libzed/` |
| Windows (`install.ps1` / Scoop / Chocolatey / WinGet) | `winget install ZedPL.Zed` | `<prefix>\lib\zed\backends\`, `<prefix>\lib\libzed\` |
| WASI Bundle (`wasm32-wasip1`) | `zedpl-<version>-wasm32-wasi.tar.xz` | `lib/zed/backends/libzed_*.wasm`, `lib/libzed/` |

### Bare-Metal, Accelerator, & Kintex-7 OpenXC7 Targets

Four backends run under `#osNoneBareMetal` (`zed/selfhost/bins/zabi_plugin_manifest.zed`) and require **zero** OS plugin:

- `libzed_be_mcu` (AVR8, Cortex-M, RV32)
- `libzed_be_kintex7` (Xilinx Series-7 / Kintex-7 FPGA direct `.bit`, `.fasm`, `.sv` via `prjxray-db` / OpenXC7 flow, EXDC `LUT6`, CDCL SAT-sweep, miter FEC, UG470 Word-50 ECC + CRC32-C)
- `libzed_be_ptx` (CUDA PTX)
- `libzed_be_spirv` (Vulkan / OpenCL SPIR-V)

## macOS Hardened Runtime, Lazy Dylibs, and WASI `wasmtime` Parity

- **macOS Hardened Runtime without JIT `SIGKILL`:** Signed with `com.apple.security.cs.allow-jit`, `com.apple.security.cs.allow-unsigned-executable-memory`, and `com.apple.security.cs.disable-library-validation` (`packaging/macos/entitlements.plist`); enforces `MAP_JIT` and `_pthread_jit_write_protect_np` (`rt_exp_macos_libsystem.zed`) and embeds pure-Zed `LC_CODE_SIGNATURE` superblobs with zero Xcode dependency.
- **Symbol Isolation & Lazy User `ZABI v1` Dylibs (`s1_gap_zabi_user_dl.zed`):** Only explicit `@export("c", ...)` / `@export_c(...)` symbols enter `.dynsym` (`DEFAULT` visibility); Zed-native exports stay `STV_HIDDEN` behind `.zed_abi` 128-bit type hashes. `s1_zabi_user_dl_*` binds `.zed_got` slots atomically, locks them read-only via hardware `s1_mprotect_ro` (`Zed-RELRO`), and shares host Perceus RC across `.so` boundaries (`0` leaks verified by `bash scripts/lib_zed_repo_gate.sh run user-zabi-dylib`).
- **WASI `wasmtime` Parity:** `zedc.wasm` and `zedc-cross.wasm` (+ `12` modular `.wasm` plugins) run directly under `wasmtime` (`wasm32-wasip1`) and emit runnable Gen-2 `.wasm` modules; the browser playground (`docs/site/wasm/zed_playground.wasm`) runs the real compiler ABI with zero imports.

## Quick Verification Commands

```bash
# Verify all four standalone binaries (zero LD_LIBRARY_PATH)
zedc --version && zedc-cross --version && zedi --version && zedsh --version

# Enforce zero Python files and verify 3-tier libzed + DAG split
bash scripts/lib_zed_repo_gate.sh --zero-python --root .
bash scripts/lib_zed_repo_gate.sh run libzed-3tier
bash scripts/lib_zed_repo_gate.sh run libzed-split

# Inspect loaded ZABI v1 backend/OS plugins
zedc-cross --list-backends --json

# Run WASI compiler under wasmtime
wasmtime run zedc-wasm32-wasi.wasm version
wasmtime run zedc-cross-wasm32-wasi.wasm --list-backends

# Build Kintex-7 FPGA bitstream (direct ZIR -> .bit)
zedc-cross build --target=kintex7 --part=xc7k70t --emit=bit design.zed -o design.bit
```
