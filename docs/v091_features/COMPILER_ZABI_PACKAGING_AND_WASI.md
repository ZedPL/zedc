# Zed Compiler Architecture, Zero-C-Shim Pure-RT, `--valgrind-slab`, `ZABI v1` Packaging, WASI, and Kintex-7 FPGA

Zed (`ZedPL`) ships a 100% pure-Zed, Zero-C-Shim self-hosting toolchain across **7 distribution targets** and **16 distribution channels** with zero Rust dependency, zero C runtime shims, and zero `libc` or `-lm` links. This document covers the `BOOT v27` hermetic bootstrap pipeline, opt-in `--valgrind-slab` Memcheck instrumentation (0% default overhead), the four standalone tree-shaken binaries, the `12` orthogonal `ZABI v1` dynamic plugins, user-facing lazy singleton dylib loading and `.so` Perceus RC boundary sharing, per-installer library layouts, macOS Hardened Runtime JIT support (without JIT `SIGKILL`), symbol visibility and W^X lazy call-site binding, full `wasm32-wasip1` WASI self-hosting (`wasmtime` parity), and the direct pure-Zed Kintex-7 FPGA OpenXC7 flow.

- **Website & Docs:** <https://zedpl.org/> and <https://zedpl.org/api/>
- **Compiler Repository:** <https://github.com/ZedPL/zedc>
- **Standard Library (`libzed`):** <https://github.com/ZedPL/libzed>
- **Benchmarks:** <https://github.com/ZedPL/zed-benchmarks>
- **Related Docs:** [`docs/BOOTSTRAPPING.md`](../BOOTSTRAPPING.md) · [`docs/CLI_REFERENCE.md`](../CLI_REFERENCE.md) · [`docs/wiki/Architecture-and-Packaging.md`](../wiki/Architecture-and-Packaging.md) · [`docs/wiki/Verification-and-Fuzzing.md`](../wiki/Verification-and-Fuzzing.md)

## 1. Zero-C-Shim Self-Hosting Bootstrap (`BOOT v27`) & Zero-Python Tooling

The `BOOT v27` pipeline (`bash scripts/lib_zed_repo_gate.sh run boot-v27`, `zed/selfhost/tooling/verify_boot_fixpoint.zed`) orchestrates a 6-stage pure-Zed self-hosting build and release verification with **zero Python (`0` `.py` files, gated by `zed/selfhost/tooling/check_zero_python.zed`)**, **zero legacy C shims**, **zero `cc`**, and **zero `libc`**. Every linked executable is produced via `ld.lld -static -nostdlib` (with `--wrap=__rt_sys_mmap` / `--wrap=__rt_sys_munmap`) against the pure-Zed static runtime archive (`libzed_rt_pure.a` / `libzed_rt_pure_full.a`) and CRT-free entry object (`zed_start.o` / `z20a_start.o`).

```mermaid
flowchart LR
    S1["Stage 1: Verify zero C shims and build pure-Zed RT archive"]
    S2["Stage 2: Compile stage1_driver to s2 via ld.lld -static -nostdlib"]
    S3["Stage 3: Rebuild pure-Zed RT archive and emit s3 using s2"]
    S4["Stage 4: Emit s4 using s3 and assert sha256(s3) == sha256(s4)"]
    S5["Stage 5: Build 4 tree-shaken binaries (zedc, zedc-cross, zedi, zedsh)"]
    S6["Stage 6: Build 12 ZABI v1 plugins into lib/zed/backends/"]
    S1 --> S2 --> S3 --> S4 --> S5 --> S6
```

### Six-Stage `BOOT v27` Pipeline Invariants

| Stage | Primary Entrypoint / Script | Key Verification Invariants |
| --- | --- | --- |
| Stage 1 | `bash scripts/lib_zed_repo_gate.sh run stage-z20d` | Asserts zero legacy C shim files on disk; builds `libzed_rt_pure_full.a` and CRT-free `z20a_start.o`; records baseline `readelf -r` Perceus RC/box relocation counts. |
| Stage 2 | `zed/selfhost/stage1_driver/main.zed` | Emits `s2.o`, links `s2` with `ld.lld -static -nostdlib`, audits `0 NEEDED`, `0 PT_INTERP`, `0` libc/C-shim symbols, and runs `s2 --version` with `0` leaks. |
| Stage 3 | `s2` rebuilding `libzed_rt_pure_full_v27.a` | Recompiles the pure-Zed runtime and `z20a_start_v27.o` using `s2`, measures the `readelf -r` relocation delta vs `stage0`, and emits `s3.o` + `s3`. |
| Stage 4 | `s3` emitting `s4.o` + `s4` | Asserts byte-identical fixpoint `sha256(s3.o) == sha256(s4.o)` and `sha256(s3) == sha256(s4)` under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`. |
| Stage 5 | `zed/selfhost/bins/{zedc_host,zedc_cross,zedi,zedsh}/main.zed` | Links all four standalone tree-shaken binaries into `<out-dir>/bin/`, auditing distinct declarative `@cli` option sets, `0 NEEDED`, `0 PT_INTERP`, `0` leaks, and `zedc < zedc-cross` size delta. |
| Stage 6 | `scripts/build_backend_dynlibs.sh --zero-c-shim` | Builds all `12` pure-Zed `ZABI v1` plugins into `<out-dir>/lib/zed/backends/` (never `bin/lib/`), auditing exact 3-symbol exports via `nm -D` and `0 NEEDED`, writing `boot_v27_receipt.json`. |

### Pure-Zed CRT-Free `_start` and Core Prelude Modules

All runtime primitives live in pure-Zed modules under `zed/prelude/`:

- **CRT-free startup and OS syscalls (`zed/prelude/rt_os/`):** `entry_crt_abi.zed`, `os_entry_crt.zed`, `os_fs_stdio_clock.zed`, `os_dynlib_relro.zed`, `os_thread_futex.zed`, `os_tty_raw.zed`, `os_pmu_linux.zed`, `os_linux_arm64_rv64.zed`, `os_macos_libsystem.zed`, `os_windows_kernel32*.zed`, `os_wasi_preview1.zed`, and `os_net_{linux,macos,windows,wasi,dns,dns_sys,dns_wire}.zed`.
- **Pure-Zed core allocator and data structures (`zed/prelude/rt_core/`, `zed/prelude/rt_exports_s1_abi/`):**
  - Slab allocator and Perceus RC: `rt_slab_alloc.zed`, `rt_perceus_rc.zed`, `rt_perceus_slab34.zed`, `rt_perceus_slab34_core.zed`, `s1_abi_slab_rc.zed`, `s1_abi_slab_pool.zed` (power-of-2 anonymous page pool `4 KiB..256 KiB`), and `s1_abi_slab_hooks.zed` (compile-time disabled default hooks).
  - Arbitrary-precision and numeric types: `rt_bigint.zed`, `rt_bigint_div.zed` (`BigInt`), `rt_rat.zed` (`rat`), `rt_dec_fmt_parse.zed`, `rt_dec_tables.zed`, `rt_f64_elem.zed`, `rt_f64_trig.zed`, `rt_ad_dual.zed`, `rt_ad_tape.zed`.
  - Collections, sockets, DNS, actors/channels, and user dylibs: `rt_zset_dbsp.zed`, `rt_iset_ranges.zed`, `rt_map_avl.zed`, `rt_vec_trie*.zed`, `rt_packed_{prim,hurwitz,dense}.zed`, `rt_ecs_packed_store.zed`, `rt_utf8_str.zed`, `rt_regex_thompson.zed`, `s1_gap_net{,_dgram,_dns*}.zed`, `s1_gap_actor_chan.zed`, and `s1_gap_zabi_user_dl.zed`.

---

## 2. Opt-In `--valgrind-slab` Memcheck Instrumentation (Strictly 0% Default Overhead)

Because Zed's pure-RT slab allocator manages custom anonymous page pools (`4 KiB..256 KiB`) without `libc` `malloc`, opt-in **`--valgrind-slab`** wires native Valgrind Memcheck slab client-request hooks while keeping default production builds completely uninstrumented:

- **Default builds (`libzed_rt_pure_full.a` — strictly `0%` overhead):** Import `zed/prelude/rt_exports_s1_abi/s1_abi_slab_hooks.zed` where `SLAB_HOOKS_ENABLED = 0` and `SLAB_HOOK_RZ_BYTES = 0` (`0` foreign symbols, `0` Valgrind magic-NOP bytes, `0` `z20a_vg_client_req.o` object, `0` hook relocations in `z13_slab_rc.o`). Constant folding and DCE erase 100% of hook branches and redzones.
- **Opt-in `--valgrind-slab` builds (`libzed_rt_pure_valgrind.a`):** Passed via `bash scripts/lib_zed_repo_gate.sh run rt-link-helper -- build-rt --valgrind-slab` or `bash scripts/lib_zed_repo_gate.sh run stage-z20d -- --valgrind-slab`. Substitutes `zed/prelude/rt_exports_s1_abi/s1_vg_slab_enabled.zed` (`SLAB_HOOKS_ENABLED = 1`, `SLAB_HOOK_RZ_BYTES = 16`) and links the pure-Zed ELF64 emitter `zed/prelude/rt_exports_s1_abi/s1_vg_client_req_elf.zed` (`z20a_vg_client_req.o`, `688 B`, exporting `__rt_vg_client_req` and `__rt_vg_req5` with zero `cc`/`as`):
  - Emits Linux x86-64 Valgrind client requests: `VG_USERREQ__MALLOCLIKE_BLOCK` (`0x1301`), `VG_USERREQ__FREELIKE_BLOCK` (`0x1302`), `MAKE_MEM_NOACCESS` (`0x4d430000`), `MAKE_MEM_UNDEFINED` (`0x4d430001`), and `MAKE_MEM_DEFINED` (`0x4d430002`).
  - Wraps small-slab payloads (`64 + (16 << cls)` stride) in **16-byte leading and trailing `NOACCESS` redzones**, tags large-slab allocations with `VG_LARGE_MAGIC` (`0x5647534C41423636`), and marks pooled freelist pages `NOACCESS` / `UNDEFINED`.
  - Audited by 5-way controls (`zed/tests/v091_vg_slab_fuzz/`, `bash scripts/lib_zed_repo_gate.sh run valgrind-gate`): Control 0 (zero VG bytes/symbols in default build), Control 1 (small-slab leak caught with `rc=99` even without `ZED_S1_VERIFY_LIVE_ZERO`), Control 2 (use-after-free `Invalid read` `rc=99`), Control 3 (leading & trailing 16 B redzone OOB `Invalid write` `rc=99`), and Control 4 (recycled-slot uninitialized read `rc=99`), plus `2,342/2,342` live zero-leak runs (`SYS_madvise` tail probes + lazy tail-ext slab cleanup).

---

## 3. Four Standalone Tree-Shaken Binaries and `12` Orthogonal `ZABI v1` Plugins

Instead of shipping a monolithic binary or shell symlinks (`ln -sf zedc`), Zed compiles four genuinely separate `main` entrypoints (`zed/selfhost/bins/`), each tree-shaken to its own module closure and sharing the pure-Zed declarative `@cli` schema engine (`zed/selfhost/bins/{cli_main_schemas,cli_main_parsers,cli_shell_parsers}.zed`):

| Binary | Entrypoint Source | Role & Tree-Shaking Scope | Exclusive CLI Surface |
| --- | --- | --- | --- |
| `zedc` | `zed/selfhost/bins/zedc_host/main.zed` | Self-contained statically linked host-only compiler, checker, formatter, test/PMU runner, LSP 3.17 server, and dual-framing MCP server. Zero foreign backends, zero shared-library dependencies. | Host-only flags (`build`, `check`, `run`, `test`, `fmt`, `lsp`, `mcp`, `proof`, `skill`, `--verified-only`, `--zero-c-shim`, `--rt-mode`). Does **not** define `--target`, `--backend-dir`, or `--list-backends`. |
| `zedc-cross` | `zed/selfhost/bins/zedc_cross/main.zed` | Multi-target dynamic cross-compiler loading orthogonal `ZABI v1` backend and OS plugins at runtime with zero `LD_LIBRARY_PATH`. | Owns `--target`, `--list-backends`, `--backend-dir`, `--part`, `--emit=bit\|fasm\|sv`, `--wasi`, `--standalone`, `--emit-wat`. |
| `zedi` | `zed/selfhost/bins/zedi/main.zed` | Standalone interpreter/JIT script runner and syntax-highlighted multi-line REPL ("Jedi"). Excludes compiler backends, LSP, and MCP. | `-e`/`--eval`, `--interp`, `--batch`/`-`, `--json`, `--dot-assign`, `<script.zed> [args]`. |
| `zedsh` | `zed/selfhost/bins/zedsh/main.zed` | Standalone `/etc/shells`-compatible interactive and scripting shell. Excludes compiler backends, LSP, and MCP. | `-c`, `-i`, `-l`/`--login`, `--interp`, `--json`, `--dot-assign`, `<script.zed> [args]`. |

### Orthogonal `8 x 4 = 12` `ZABI v1` Plugin Matrix

Defined canonically in `zed/selfhost/bins/zabi_plugin_manifest.zed` (`ZABI_V1_TOTAL_PLUGINS = 12`, `ZABI_V1_BE_COUNT = 8`, `ZABI_V1_OS_COUNT = 4`), `zedc-cross` separates ISA code generation from OS syscall/ABI lowering:

```mermaid
flowchart TD
    XC["zedc-cross (host binary)"]
    BE["8 ISA Backends: libzed_be_{x64,arm64,riscv64,wasm,kintex7,ptx,spirv,mcu}"]
    OS["4 OS Layers: libzed_os_{linux,macos,windows,wasi}"]
    BM["Bare-Metal / Accelerator Mode (#osNoneBareMetal): Zero OS Plugin"]
    XC --> BE
    XC --> OS
    BE --> BM
```

| Layer | Plugin Stem | Source Module | OS Pairing Policy (`ZabiOsPolicy`) |
| --- | --- | --- | --- |
| ISA Backend (1) | `libzed_be_x64` | `zed/backend/plugins/be_x64_plugin.zed` | `#osRequiredHosted` (`linux`, `macos`, `windows`) |
| ISA Backend (2) | `libzed_be_arm64` | `zed/backend/plugins/be_arm64_plugin.zed` | `#osRequiredHosted` (`linux`, `macos`, `windows`) |
| ISA Backend (3) | `libzed_be_riscv64` | `zed/backend/plugins/be_riscv64_plugin.zed` | `#osRequiredHosted` (`linux`) |
| ISA Backend (4) | `libzed_be_wasm` | `zed/backend/plugins/be_wasm_plugin.zed` | `#osOptionalWasm` (`wasi` or standalone `#none`) |
| ISA Backend (5) | `libzed_be_kintex7` | `zed/backend/plugins/be_kintex7_plugin.zed` | `#osNoneBareMetal` (zero OS plugin) |
| ISA Backend (6) | `libzed_be_ptx` | `zed/backend/plugins/be_ptx_plugin.zed` | `#osNoneBareMetal` (zero OS plugin) |
| ISA Backend (7) | `libzed_be_spirv` | `zed/backend/plugins/be_spirv_plugin.zed` | `#osNoneBareMetal` (zero OS plugin) |
| ISA Backend (8) | `libzed_be_mcu` | `zed/backend/plugins/be_mcu_plugin.zed` | `#osNoneBareMetal` (zero OS plugin; AVR8, Cortex-M, RV32) |
| OS Layer (9) | `libzed_os_linux` | `zed/backend/os_plugins/os_linux_plugin.zed` | `#osSelfLayer` |
| OS Layer (10) | `libzed_os_macos` | `zed/backend/os_plugins/os_macos_plugin.zed` | `#osSelfLayer` |
| OS Layer (11) | `libzed_os_windows` | `zed/backend/os_plugins/os_windows_plugin.zed` | `#osSelfLayer` |
| OS Layer (12) | `libzed_os_wasi` | `zed/backend/os_plugins/os_wasi_plugin.zed` | `#osSelfLayer` |

Every `ZABI v1` plugin exports **only** three C-ABI symbols (`zabi_v1_exported_symbols()` in `zed/selfhost/bins/zabi_plugin_manifest.zed` and `zed/backend/zabi_v1/zabi_v1_plugin_abi.zed`):

1. `__zed_zabi_v1_manifest`: Immutable 128-byte `.rodata` descriptor (`ZABI_V1_MANIFEST_BYTES = 128`, validated via `dlsym` before initialization).
2. `__zed_zabi_v1_init`: Accepts the host-owned `ZedRtContextV1` (`CTX_MAGIC_V1 = 0x5A41424931000001`) so the plugin allocates response buffers strictly through the host's Perceus allocator, preserving zero-leak RC conservation across the shared-library boundary.
3. `__zed_zabi_v1_dispatch`: Executes typed wire requests without linking a duplicate runtime.

---

## 4. Per-Installer Dynlib Locations and Zero-`LD_LIBRARY_PATH` Resolution

`zedc-cross` resolves its own executable path at runtime via `/proc/self/exe` (Linux), `_NSGetExecutablePath` (macOS), or `GetModuleFileNameW` (Windows) (`zed/selfhost/zedc_full/os_dynlib.zed` and `zed/selfhost/bins/zedc_cross/libdir_resolver.zed`), strips any trailing `/bin` component, and probes directories in strict non-`bin/lib` priority order:

1. `--backend-dir <DIR>`
2. `$ZED_BACKEND_DIR`
3. `<prefix>/lib64/zed/backends`
4. `<prefix>/lib/zed/backends`
5. `<exe_dir>/backends`
6. `<home>/.local/lib/zed/backends`
7. `/usr/local/lib64/zed/backends`
8. `/usr/local/lib/zed/backends`
9. `/usr/lib64/zed/backends`
10. `/usr/lib/zed/backends`

Any path containing `bin/lib` or `..` traversal is rejected fail-closed (`#errBinLibForbidden`, `#errPathTraversal` in `libdir_resolver.zed`).

### Exact Per-Installer Binary, Runtime, and Dynlib Locations

| Installer / Channel | Manifest / Script | Binaries Location | `ZABI v1` Backends Directory (NEVER `bin/lib`) |
| --- | --- | --- | --- |
| Universal Shell (`install.sh`) | `packaging/install.sh` | `~/.local/bin/{zedc,zedc-cross,zedi,zedsh}` | `~/.local/lib/zed/backends/libzed_*.{so,dylib}` |
| Universal PowerShell (`install.ps1`) | `packaging/install.ps1` | `<prefix>\bin\{zedc,zedc-cross,zedi,zedsh}.exe` | `<prefix>\lib\zed\backends\libzed_*.dll` |
| Homebrew (macOS & Linux) | `packaging/homebrew/zedpl.rb.tmpl` | `$(brew --prefix)/bin/` | `$(brew --prefix)/lib/zed/backends/libzed_*.{dylib,so}` |
| Debian / Ubuntu (`.deb` via `nfpm`) | `packaging/nfpm.yaml` | `/usr/bin/` | `/usr/lib/zed/backends/libzed_*.so` |
| Fedora / RHEL (`.rpm` / COPR) | `packaging/nfpm.yaml`, `packaging/copr/zedpl.spec.tmpl` | `/usr/bin/` | `/usr/lib64/zed/backends/libzed_*.so` (`%{_libdir}/zed/backends`) |
| Arch / AUR / Omarchy | `packaging/aur/PKGBUILD.tmpl`, `packaging/omarchy/PKGBUILD.tmpl` | `/usr/bin/` | `/usr/lib/zed/backends/libzed_*.so` |
| Nix Flake | `flake.nix` | `$out/bin/` | `$out/lib/zed/backends/libzed_*.{so,dylib}` |
| Docker / GHCR OCI | `packaging/Dockerfile` | `/usr/local/bin/` | `/usr/local/lib/zed/backends/libzed_*.so` |
| mise / asdf | `packaging/mise-asdf/bin/install` | `$ASDF_INSTALL_PATH/bin/` | `$ASDF_INSTALL_PATH/lib/zed/backends/libzed_*` |
| Scoop (Windows) | `packaging/scoop/zedpl.json.tmpl` | `$dir\bin\` | `$dir\lib\zed\backends\libzed_*.dll` |
| Chocolatey (Windows) | `packaging/chocolatey/tools/chocolateyinstall.ps1.tmpl` | `<extractDir>\bin\` | `<extractDir>\lib\zed\backends\libzed_*.dll` |
| WinGet (`ZedPL.Zed`) | `INSTALL.md`, `docs/RELEASE_DISTRIBUTION_SETUP.md` | Package `<prefix>\bin\` | Package `<prefix>\lib\zed\backends\libzed_*.dll` |
| npm Platform Packages | `packaging/npm/build_npm_packages.mjs` | `<pkgDir>/bin/` | `<pkgDir>/lib/zed/backends/libzed_*` |
| PyPI Wheels | `packaging/pypi/build_wheels.mjs` | `<dataRoot>/scripts/` | `<dataRoot>/lib/zed/backends/libzed_*` |
| WASI Release Tarball | `scripts/build_pure_zed_release.sh` | `bin/{zedc.wasm,zedc-cross.wasm}` | `lib/zed/backends/libzed_{be,os}_*.wasm` |

Every native channel also bundles the pure-Zed runtime at `<prefix>/lib/zed/rt/libzed_rt_pure.a` and `<prefix>/lib/zed/rt/zed_start.o` (`lib64` on RPM systems).

---

## 5. macOS Hardened Runtime Without JIT `SIGKILL` (Zero Xcode Dependency)

On Apple Silicon (`aarch64-macos`) and Intel macOS (`x86_64-macos`), Zed executes JIT code and loads signed `.dylib` plugins under Apple's Hardened Runtime without triggering `SIGKILL` (`CODESIGNING` / `CS_KILL`) and without requiring Xcode or Apple Command Line Tools:

- **Entitlements (`packaging/macos/entitlements.plist` and `zed/selfhost/bins/zabi_plugin_manifest.zed`):** Release binaries are signed and notarized with Apple Developer ID using three explicit Hardened Runtime keys:
  - `com.apple.security.cs.allow-jit`
  - `com.apple.security.cs.allow-unsigned-executable-memory`
  - `com.apple.security.cs.disable-library-validation`
- **Pure-Zed Mach-O `LC_CODE_SIGNATURE` & W^X State Machine (`zed/prelude/rt_exports_macos/rt_exp_macos_libsystem.zed`, `rt_exp_macos_macho_verify.zed`):**
  - Enforces `MAP_JIT` (`MACOS_MAP_JIT = 2048`) on any `PROT_WRITE | PROT_EXEC` mapping in `s1_macos_mmap`, returning `MACOS_JIT_ERR_NO_MAP_JIT` (`-21`) if `MAP_JIT` is omitted.
  - Toggles per-thread write/execute permissions strictly via `_pthread_jit_write_protect_np` (`s1_macos_jit_write_protect`: `0` to enter write mode, `1` to enter execute mode).
  - Pure-Zed Mach-O emission (`rt_exp_macos_emit_exec_macho`, `zed/lib/dynlib/zabi_macho_dylib_codesign.zed`) embeds ad-hoc/hardened `CS_EXECSEG_JIT` + `0xFADE7171` entitlements superblobs so locally compiled binaries run immediately on macOS with zero `codesign`/Xcode invocation.
  - User-facing lazy dylib dispatch (`s1_zabi_user_dl_select_strategy`) automatically selects GOT + hardware RELRO (`strategy = 1`, zero runtime code patching) on macOS Hardened Runtime (`plat == 3 || plat == 4 || hardened != 0`) so dynamic loading never violates Apple Silicon W^X or triggers `SIGKILL`.

---

## 6. Symbol Visibility Isolation, Lazy User `ZABI v1` Dylib Loading, and Live `.so` Perceus RC

Zed enforces a strict boundary between C-ABI dynamic symbols and Zed-native typed dynamic libraries (`zed/lib/dynlib/zabi_visibility_export.zed`, `zed/lib/dynlib_v2/zabi_w101_c_export_vs_zabi.zed`):

- **Default-Hidden OS Visibility:** All internal and compiler/runtime helpers (`zed_rt_*`) receive `STB_LOCAL` binding, and all Zed-native public exports receive `STV_HIDDEN` in `.dynsym` / Mach-O / PE Export Directory so C `dlsym` cannot accidentally bind them.
- **Explicit C-ABI Surface (`@export("c", ...)` / `@export_c(...)`):** Only functions explicitly annotated with `@export("c", ...)` (or `@export_c("...")` in freestanding runtime/plugin modules such as `zabi_v1_plugin_abi.zed`) and passing C-ABI type validation enter the OS C export table (`DEFAULT` visibility). Building a C-ABI library uses `zedc build --c-library`.
- **Typed Zed-Native Exports (`.zed_abi`):** Zed-native dylib exports are indexed solely in the `.zed_abi` section with canonical 128-bit typed signature hashes (`SigHash` / `zabi_type_hash_canon.zed`) and 80-byte fail-closed `ZabiHeaderV1` headers (`zabi_header_v1.zed`).

### 6.1 Pure-RT Lazy Singleton Dylib Loader (`s1_zabi_user_dl_*`) & W^X `Zed-RELRO`

`zed/prelude/rt_exports_s1_gap/s1_gap_zabi_user_dl.zed` ships 14 `@export_c("s1_zabi_user_dl_*")` pure-RT primitives for user-facing lazy singleton dynamic library loading and W^X-safe dispatch (zero libc, zero executable `.text` patching):

```mermaid
stateDiagram-v2
    [*] --> Unloaded
    Unloaded --> Loading: "s1_zabi_user_dl_lazy_bind_dl (atomic ticket + s1_dl_open/s1_dl_sym)"
    Loading --> Bound: "Commit target into 8B-aligned RW .zed_got slot"
    Loading --> Failed: "Fail closed (-5 dl_open / -6 dl_sym / -7 abi_mismatch)"
    Bound --> RelroLocked: "s1_zabi_user_dl_seal_relro (s1_mprotect_ro: RW -> RO)"
    RelroLocked --> [*]
```

- **2-page table (`s1_zabi_user_dl_table_new` / `s1_zabi_user_dl_table_destroy`):** Page 0 holds slot metadata & counters (`ZUDL_MAX_SLOTS = 64`), Page 1 holds the 8-byte-aligned `.zed_got` slots (`s1_zabi_user_dl_got_slot_addr`).
- **Platform-safe dispatch (`s1_zabi_user_dl_select_strategy`, `s1_zabi_user_dl_page_size`, `s1_zabi_user_dl_prot_wx_safe`):** Selects GOT + hardware `s1_mprotect_ro` RELRO (`strategy = 1`) on macOS ARM64 (`16 KiB` pages), macOS x64, Windows, and hardened Linux, or optional Linux W^X `PROT_RW -> PROT_RX` CET `endbr64` direct jump trampolines (`s1_zabi_user_dl_patch_trampoline` + `s1_zabi_user_dl_seal_trampoline_rx`, never `PROT_RWX`).
- **Zero-vtable direct dispatch (`s1_zabi_user_dl_dispatch0/1/2`):** Dispatches directly through `.zed_got` or sealed `PROT_RX` trampolines after ABI hash validation; x86-64 (`FF 15 <disp32>` + `endbr64`), ARM64 (`ADRP`/`LDR`/`BLR` + `BTI c`), and RISC-V 64 (`AUIPC`/`LD`/`JALR`) call-site thunks live in `zed/lib/dynlib/zabi_callsite_thunk_{x64,arm64,rv64}.zed`.
- **Live Zed-to-Zed `.so` Perceus RC E2E (`bash scripts/lib_zed_repo_gate.sh run user-zabi-dylib`):** Compiles user `.zed` modules with `zedc emit-obj` + `ld.lld -shared -nostdlib -z relro -z now` (zero C compilers, `0 NEEDED`, `PT_GNU_RELRO`, non-exec `PT_GNU_STACK`, 128 B `__zed_zabi_v1_manifest`) and passes owned & borrowed `Utf8String`, `[int]`, `[Utf8String]`, and `Map(Utf8String, int)` across the `.so` boundary with CoW aliasing and `0` leaks under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` and Valgrind Memcheck.

---

## 7. Full WASI (`wasm32-wasip1`) Self-Hosting (`wasmtime` Parity) & Browser Playground

Zed ships a complete pure-Zed WebAssembly System Interface (`wasi_snapshot_preview1`) toolchain with zero C shims and zero `@foreign("c")` calls:

- **`zedc.wasm` (`zed/selfhost/stage1_driver/wasi_main.zed`, `docs/site/wasm/zedc_wasm_host.zed`):** Standalone WASI Preview 1 host compiler supporting `version`, `info`, `targets`, `check`, `fmt`, `test`, `run`, `bench`, `emit-summary`, and `emit-wasm`. Takes real Zed source text via WASI filesystem or linear memory and emits valid Generation-2 `.wasm` modules (`00 61 73 6d 01 00 00 00`).
- **`zedc-cross.wasm` + `12` Modular `.wasm` Plugins (`zed/selfhost/zedc_full/wasi_cross_main.zed`, `docs/site/wasm/zedc_wasm_cross.zed`):** Distinct from `zedc.wasm` (verified non-byte-identical by `scripts/build_pure_zed_release.sh`), exposing `--list-backends [--json]` and packaging all `12` modular `lib/zed/backends/libzed_{be,os}_*.wasm` plugins inside `zedpl-<version>-wasm32-wasi.tar.xz`.
- **Browser Playground (`docs/site/wasm/playground_main.zed`, `build_playground_wasm.sh`):** Real compiler-backed standalone zero-import `zed_playground.wasm` exporting `memory`, `alloc`, `dealloc`, `eval_zed`, `check_zed`, and `format_zed`, verified with `wasm-validate` and `node --test docs/site/runtime/test_playground_wasm_e2e.mjs`.

```bash
# Validate WASI compiler modules and run self-hosted commands under wasmtime
wasm-validate zedc-wasm32-wasi.wasm zedc-cross-wasm32-wasi.wasm
wasmtime run zedc-wasm32-wasi.wasm version
wasmtime run zedc-cross-wasm32-wasi.wasm --list-backends --json

# Run end-to-end WASI parity suite against native x86-64
bash scripts/run_wasm_wasi_parity.sh --compiler /path/to/zedc

# Rebuild and verify zedc.wasm + zedc-cross.wasm + 12 .wasm plugins + Gen-2 execution
bash docs/site/wasm/build_zedc_wasm.sh --zedc /path/to/zedc
```

---

## 8. Direct Pure-Zed Kintex-7 FPGA OpenXC7 Bitstream Flow (`--target=kintex7`)

`zedc-cross` loads `libzed_be_kintex7` under `#osNoneBareMetal` (zero OS plugin) to compile pure Zed directly from ZIR to Xilinx Series-7 / Kintex-7 silicon (`zed/backend/fpga_kintex7/`):

- **Bit-exact synthesis & formal equivalence:** Lowers exact integer refinement widths (`int[lo..=hi]`) directly to `LUT6`, `CARRY4`, `DSP48E1`, `BRAM36E1`, and `SRLC32E` primitives, running external don't-care (EXDC) LUT6 minimization, conflict-budgeted incremental CDCL SAT sweeping (`500` conflicts, `kintex7_sat_sweep.zed`), and cut-point XOR miter formal equivalence checking (`2,000` conflicts, `kintex7_miter_fec.zed`).
- **OpenXC7 / `prjxray-db` silicon-exact P&R & bitstream framing:** Performs HeAP placement, `router2` PIP routing, static timing analysis (STA), and silicon-exact `prjxray-db` `xc7k70t` FAR geometry emission with `.bit` TLV headers, UG470 Word-50 Hamming ECC, CRC32-C verification, and optional `--emit=fasm` / `--emit=sv` inspection outputs verified via OpenXC7 / `fasm2bels` / Verilator / Icarus Verilog (`scripts/test_kintex7_bitstream_sim.sh --check-tools --bit ... --part xc7k70t --tb ... --top ... --sim ...`).

```bash
zedc-cross build --target=kintex7 --part=xc7k70t --emit=bit design.zed -o design.bit
zedc-cross build --target=kintex7 --part=xc7k70t --emit=fasm design.zed -o design.fasm
zedc-cross build --target=kintex7 --part=xc7k70t --emit=sv design.zed -o design.sv
```
