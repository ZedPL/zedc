# `zedc`, `zedc-cross`, `zedi`, & `zedsh` Command-Line Reference (`zedpl`)

Authoritative reference for the **`zedpl`** toolchain's **four genuinely separate standalone `main` binaries** — **`zedc`** (`host_main.zed`, self-contained statically-linked host-only compiler/LSP/MCP; `zedc.wasm` compiles unconditionally to WASM32 with only a `wasi` mode flag), **`zedc-cross`** (`cross_main.zed`, cross-compiler loading orthogonal `ZABI v1` backend & OS dynlibs from `<prefix>/lib[64]/zed/backends/` with zero `LD_LIBRARY_PATH`, plus portable **`zedc-cross.wasm`** + `libzed_{be,os}_*.wasm`), **`zedi`** (`zedi_main.zed`, *"Jedi"* — standalone interpreter/JIT script runner/REPL), and **`zedsh`** (`zedsh_main.zed`, standalone interactive & scripting shell) — each defining its own minimal CLI option set and tree-shaken dependency closure, covering every switch, subcommand, flag, shorthand, portable path rule, and environment variable.

- **Related specifications:** [`design/05-04 §7.8`](../design/05-compilation-and-runtime/04-codegen-and-targets.md#78-four-standalone-toolchain-binaries-zedc-zedc-cross-zedi-zedsh-and-orthogonal-zabi-v1-dynamic-libraries) · [`design/06-01 §1.1`](../design/06-tooling-and-architecture/01-tooling-and-ide.md#11-the-zedc-command-line-interface-and-build-modes) · [`design/06-05`](../design/06-tooling-and-architecture/05-zed-executor-zedsh-and-shell-semantics.md) · [`design/ZED_AUTHORING_PROMPT.md`](../design/ZED_AUTHORING_PROMPT.md) · [`docs/README.md`](./README.md)
- **MCP access:** Served directly by `zedc mcp` at resource URI `zed://docs/cli-reference` and MCP prompt `zed-cli`.
- **Portable Unix-structured paths on Windows:** All Zed path arguments and runtime port paths use Unix `/` separators (`/c/work/app.zed` ↔ `\\?\C:\work\app.zed`, `//server/share/a.zed` ↔ `\\?\UNC\server\share\a.zed`, relative `a/b` ↔ `a\b`; `zed/selfhost/rt/win_path.zed`). Raw `\`, `..` traversal, forbidden Win32 characters, trailing `.`/space, and DOS device names (`CON`, `NUL`, `COM0..9`, `LPT0..9`) fail closed with `#invalidPath`.
- **Top-level formatting shorthand:** `zedc --format [--check] <PATH>`, `zedc --format=<PATH>`, `zedc --check --format <PATH>`, and `zedc --check --format=<PATH>` are normalized directly to `zedc fmt [--check] <PATH>`.
- **FFI child-crash containment (`--zed-isolate-worker`):** `zedc --zed-isolate-worker` (`zed/selfhost/zedc_full/main.zed`) is reserved for internal child-worker spawning of `isolate: true` `@foreign` FFI calls (guarded by Landlock/OS sandboxing, framed inter-process communication (IPC), and handle-loss tracking in `zed/selfhost/rt/ffi_isolate_handle/` so foreign library crashes or aborts are contained to the child worker and fail deterministically with `#lost` without crashing or corrupting the host process) and is not intended for direct user invocation.

### The Four Standalone `main` Binaries (`zedc`, `zedc-cross`, `zedi`, `zedsh`)

Each binary compiles from its own standalone `main` entrypoint, defines its own minimal CLI option set, and includes strictly what it needs via compile-time partial evaluation and dead-code tree-shaking (zero `argv[0]` symlink dispatch):

| Binary | Entrypoint & Role | Own CLI Option Set & Typical Invocations |
| --- | --- | --- |
| **`zedc`** | **Self-contained statically-linked host-only compiler**, verifier, formatter, test/PMU runner, LSP server, and MCP `2024-11-05` server (`zed/selfhost/zedc_full/host_main.zed`). Includes strictly the single host backend (no foreign backends, no `zedi`/`zedsh`); `--target`, `--backend-dir`, and `--list-backends` do **not** exist in `zedc`'s CLI option set (passing `--target` is simply an unrecognized CLI option, usage exit code `2`). `zedc.wasm` (`docs/site/wasm/zedc_wasm_host.zed`) compiles unconditionally to WASM32 with only a `wasi` mode flag. | `zedc build app.zed -o app`, `zedc check`, `zedc run`, `zedc test`, `zedc cover`, `zedc lsp`, `zedc mcp` *(host-only flags; no `--target`, `--backend-dir`, or `--list-backends`)* |
| **`zedc-cross`** | **Orthogonal `ZABI v1` dynamic cross-compiler** (`zed/selfhost/zedc_full/cross_main.zed`, also shipping as portable **`zedc-cross.wasm`** + `libzed_{be,os}_*.wasm`; zero `zedi`/`zedsh`). Loads orthogonal **`libzed_be_{x64,arm64,riscv64,wasm,kintex7,ptx,spirv,mcu}`** × **`libzed_os_{linux,macos,windows,wasi}`** `ZABI v1` dynlibs relative to the executable prefix from `<prefix>/lib64/zed/backends/` or `<prefix>/lib/zed/backends/` (**NEVER** `bin/lib`, **zero `LD_LIBRARY_PATH`**; overridable via `--backend-dir <DIR>` or `$ZED_BACKEND_DIR`). Enforces strict `@export("c")`-only C symbol isolation (`__zed_zabi_v1_manifest`), shared `ZedRtContext` Perceus RC conservation, and W^X `.zed_got` + `Zed-RELRO`. | `zedc-cross --list-backends [--json]`, `zedc-cross targets [--json]`, `zedc-cross build --target aarch64-macos app.zed -o app`, `zedc-cross build --target=kintex7 --part=xc7k70t --emit=bit design.zed -o design.bit`; owns `--target`, `--list-backends`, `--backend-dir`, `--part`, `--emit=bit\|fasm\|sv`, `--standalone`, `--wasi` |
| **`zedi`** (*"Jedi"*) | **Standalone interpreter, JIT script runner, and interactive REPL** (`zed/selfhost/zedc_full/zedi_main.zed`; zero AOT/cross backends, zero `zedsh`, zero LSP/MCP). | `zedi` (syntax-highlighted multi-line TTY REPL), `zedi -e '<expr>'`, `zedi [--interp] <script.zed> [args...]`, `zedi -` (stdin); own flags: `-e`/`--eval`, `--interp`, `--batch`, `--json`, `-h`/`--help`, `-V`/`--version` |
| **`zedsh`** | **Standalone interactive and scripting shell** (`zed/selfhost/zedc_full/zedsh_main.zed`; zero compiler backends, zero `zedi`, zero LSP/MCP). | `zedsh` (interactive), `zedsh -c '<code...>'`, `zedsh <script.zed> [args...]`; own flags: `-c`, `-i`, `-l`/`--login`, `--interp`, `--json`, `-h`/`--help`, `-V`/`--version` |

---

## 1. Global Switches & Shorthands

Global switches apply across `run` / `build` (or top-level invocation) and may be placed before or after the subcommand name. Cross-target switches (`--target`, `--part`, `--emit`, `--backend-dir`, `--list-backends`, `--standalone`, `--wasi`) belong exclusively to `zedc-cross` (they are not defined in host-only `zedc`, where passing them produces a standard unrecognized-option usage error with exit code `2`).

| Switch | Values / Default | Applies To | Description |
| --- | --- | --- | --- |
| `-h`, `--help` | — | All binaries / commands | Print usage help for the invoked binary (`zedc`, `zedc-cross`, `zedi`, or `zedsh`) or subcommand. |
| `-V`, `--version` | — | All binaries (top-level) | Print the invoked binary's release version. |
| `--target <TARGET>` | `cpu`, `wasm`, `gpu`, `cluster`, `hdl`, `kintex7`, `c-library`, `mcu`, or cross-compilation triple (`x86_64-linux`, `aarch64-linux`, `x86_64-macos`, `aarch64-macos`, `x86_64-windows`, `aarch64-windows`, `riscv64-linux`, `wasm32-wasi`, `wasm32-standalone`, plus standard GNU/musl/Darwin/MSVC aliases) | `zedc-cross` (`build`, `emit-obj`, `run`) | Select compilation target class, direct pure-Zed Xilinx Series-7 / Kintex-7 FPGA `.bit` bitstream target (`--target=kintex7 --part=xc7k70t --emit=bit\|fasm\|sv`), or zero-LLVM / zero-Cargo / zero-C++ / zero-Xcode / zero-Windows-SDK cross-compilation triple via orthogonal `ZABI v1` dynlibs in `<prefix>/lib[64]/zed/backends/`. Defined only in `zedc-cross` (not in host-only `zedc`, where `--target` is simply an unrecognized CLI option, usage exit code `2`). |
| `--part <PART>` | Xilinx Series-7 part (e.g. `xc7k70t`, `xc7k160t`, `xc7k325t`, `xc7k410t`, `xc7a100t`, `xc7a200t`) | `zedc-cross build` (with `--target=kintex7`) | Select target Xilinx Series-7 / Kintex-7 FPGA silicon geometry (`prjxray-db` FAR layout, bit-exact `int[0..=N]` / `int[lo..=hi]` `CARRY4`/`DSP48E1`/`BRAM36E1`/`SRL` hardware bit-width synthesis, bounded incremental CDCL SAT LUT6/miter pass, word-50 Hamming ECC, CRC32-C, UG470 startup). |
| `--emit <FMT>` | `bit` (default), `fasm`, `sv` | `zedc-cross build` (with `--target=kintex7`) | Select Kintex-7 emitted artifact (`--emit=bit` direct silicon `.bit` bitstream, `--emit=fasm` FPGA Assembly, `--emit=sv` SystemVerilog). |
| `--backend-dir <DIR>` | directory path | `zedc-cross` (all commands) | Override the `ZABI v1` backend dynlib search directory before `$ZED_BACKEND_DIR`, `<prefix>/lib64/zed/backends/`, `<prefix>/lib/zed/backends/`, and `<exe_dir>/backends` (defined only in `zedc-cross`; unrecognized option on host-only `zedc`, usage exit code `2`). |
| `--list-backends` | flag (optional `--json`) | `zedc-cross` | Print resolved `ZABI v1` search directories, all 8 `libzed_be_*` + 4 `libzed_os_*` dynlib filenames, and every target's orthogonal `(be_lib, os_lib)` mapping (defined only in `zedc-cross`; unrecognized option on host-only `zedc`, usage exit code `2`). |
| `--backend <BACKEND>` | `pure-zed` (default), `cranelift`, `mlir-llvm`, `wami` | `build`, `run` | Select the codegen backend — `pure-zed` runs the fast self-hosted pure-Zed native compiler with **zero LLVM, zero Cargo/Rust, zero C++, zero Xcode, and zero Windows SDK** for tiny build times (no silent fallback; unsupported pairs fail closed with `TargetBlocker`). |
| `--gpu-backend <DEVICE>` | `cuda`, `spirv` | `zedc-cross` (`build`, `run` with `--target gpu`) | Select CUDA executable or validated Vulkan SPIR-V shader format. |
| `--wasi` | flag (default for `--target wasm`, conflicts with `--standalone`) | `zedc-cross` (`build`, `run`) | Build/run a WASI Preview 1 command module. |
| `--standalone` | flag (conflicts with `--wasi`) | `zedc-cross build` (`--target wasm`) | Build a core Wasm module for a browser or custom embedding host. |
| `--emit-wat` | flag | `zedc-cross build` (`--target wasm`) | Emit WebAssembly text format (`.wat`) for Wasm targets. |
| `--debug-nan-origin` | flag | `run`, `build` | Record the first numerical node producing an IEEE-754 NaN (not supported with `--backend pure-zed` or cross-target release triples). |
| `--emit-obj` | flag | `build` (`--backend pure-zed`) | Emit a relocatable native `.o` object file without linking (`x86_64-linux`, `aarch64-linux`, `aarch64-macos`). |
| `--pgo-generate[=<DIR>]` | optional path (conflicts with `--pgo-use`) | `build` (`--backend mlir-llvm`) | Emit LLVM PGO instrumentation (`-fprofile-generate[=<dir>]`). |
| `--pgo-use <PATH>` | `.profdata` path (conflicts with `--pgo-generate`) | `build` (`--backend mlir-llvm`) | Optimize MLIR/LLVM output using a merged LLVM `.profdata` file. |
| `--format` / `--format=<PATH>` | top-level shorthand | Top-level | Shorthand rewritten to `zedc fmt [--check] <PATH>`. |

---

## 2. Subcommand Index

> **Implemented vs. Planned Subcommands (`zed/selfhost/zedc_full/workspace_types.zed` `SUBCMD_MAP`):**
> Commands marked **Implemented** below are accepted by the current `zedc` binary. Commands marked **Planned** are part of the target CLI design but are **not yet wired into `SUBCMD_MAP`** and currently return usage exit code `2` (verified by `zed/selfhost/tooling/verify_evergreen_docs.zed` / `bash scripts/lib_zed_repo_gate.sh run cli-ref-sync`).

### Implemented `zedc` Subcommands (21 canonical + aliases)

| Category | Implemented Subcommands |
| --- | --- |
| **Core build, run & check** | [`run`](#31-zedc-run), [`build`](#32-zedc-build), `emit-obj`, [`check`](#33-zedc-check), [`fmt`](#34-zedc-fmt) (`--format`) |
| **Testing, simulation & profiling** | [`test`](#41-zedc-test), [`cover`](#45-zedc-cover), [`sim`](#47-zedc-sim), [`profile`](#48-zedc-profile) |
| **Inspection, proofs & auditing** | [`targets`](#54-zedc-targets--zedc-cross---list-backends), [`proof`](#56-zedc-proof), [`cache`](#510-zedc-kernel-gate-cache-and-opt-audit), [`opt-audit`](#510-zedc-kernel-gate-cache-and-opt-audit) (`opt-ledger`), [`info`](#59-zedc-info) ([`skill`](#611-zedc-skill)) |
| **Semantic query, docs & protocols** | [`query`](#63-zedc-query), [`explain`](#68-zedc-explain), [`doc`](#71-zedc-doc), [`mcp`](#72-zedc-mcp), [`lsp`](#73-zedc-lsp), `version` (`--version`, `-V`), `help` (`--help`, `-h`) |

### Planned / Not-Yet-Implemented Subcommands (23 — currently refused with exit code `2`)

`abi`, `bench`, `check-exe`, `context`, `dev`, `diff`, `edit`, `inspect`, `kernel`, `kernel-gate` *(use `zedc proof --kernel-gate` today)*, `live-debug`, `mem`, `merge-driver`, `pin`, `ports`, `repl` *(use `zedi` today)*, `replay`, `rewrite`, `size`, `skills`, `spec`, `trace`, `view`.

---

## 3. Core Build, Run & Check Commands

### 3.1 `zedc run`

> **Currently accepted flags (`cli_parse_flags.zed` `parse_single_file_cli_args_core`):** `--check`, `--json`, `--deny-warnings`, `--no-cache`, `--dot-assign`, `--legacy`, and `-- <ARGS>...`. All other flags in the target design table below (including `--opt`, `--interp`, `--max-steps`, `--max-wall-ms`, `--max-heap-bytes`, `--mock-ports`, `--replay-log`, `--single-core`, `--no-threads`, `--freestanding`) are **planned** and currently refused with exit code `2`.

Compile and execute a `.zed` file or multi-unit package natively via the fast pure-Zed JIT/compiler by default (or selected `--target` / `--backend`, with automatic **Zero-C-Shim pure-Zed runtime** `lib/zed/rt/{libzed_rt_pure.a,zed_start.o}` resolution via executable path and `PATH`).

```text
zedc run <FILE> [OPTIONS] [-- <ARGS>...]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Entry `.zed` source file. |
| `--opt <LEVEL>` | `release` (default), `off`, `debug`, `fast`, `speed` | Optimization & middle-end level (`off` disables middle-end optimizations, Unified Memory Plan (UMP) allocation elision, and proof-driven opts for debugging; `debug`/`fast` = fast codegen + debug middle-end; `release`/`speed` = full UMP + release middle-end + speed codegen). |
| `--no-proof-opts` | flag | Disable proof-driven lowering optimizations (automatically disabled under `--opt off`). |
| `--stack-limit <N>` | `4096` (`DEFAULT_STACK_LIMIT`, `u32`) | Maximum recursion call depth. |
| `--verify-pins` | flag | Enforce strict framed BLAKE3 `@hash` import and `zed.pins` verification. |
| `--remarks <CAT>` | `none` (default), `all`, `opt`, `reuse`, `tailcall`, `reactive` | Emit structured compiler optimization remarks. |
| `--deny-warnings` | flag | Promote all compiler warnings to fatal errors. |
| `--interp` | flag | Execute through the unoptimized reference kernel interpreter (`zed-kernel`). |
| `--diff-interp` | flag | Differentially compare JIT output against `zed-kernel` and fail on mismatch. |
| `--replay-record <PATH>` (alias `--record-log`) | path | Record external port interactions to a deterministic replay log. |
| `--mock-ports` | flag | Run against a deterministic in-memory `MockPortHost` instead of ambient OS ports. |
| `--mock-spec <PATH>` | path | Line-based `MockPortHost` fixture (`stdin=`, `clock=`, `file:`, `proc:`). |
| `--replay-log <PATH>` | path | Replay execution offline from a `ZEDRLOG3` / `ZEDRLOG2` file. |
| `--max-steps <N>` | `u64` | Override `MainLimits.max_steps` deterministic step budget. |
| `--max-wall-ms <MS>` | `u64` | Override `MainLimits.max_wall_ns` wall-clock budget in milliseconds. |
| `--max-heap-bytes <BYTES>` | `usize` | Override `MainLimits.max_heap_bytes` live heap memory budget. |
| `--single-core` | flag | Target specialization: restrict to 1 core (`SchedulerModel::SerialCooperative`, lowers parallel constructs inline). |
| `--no-threads` | flag | Target specialization: forbid OS threads (lowers parallel constructs inline). |
| `--freestanding` | flag | Target specialization: freestanding environment (implies `--no-threads`). |
| `--debug-nan-origin` | global flag | Track the first numerical node producing a NaN. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker (default canonical syntax). |
| `-- <ARGS>...` | trailing args | Positional arguments forwarded to `main(m: MainArgs)` as `m.args`. |

### 3.2 `zedc build`

> **Currently accepted host `zedc build` flags (`host_only_dispatch.zed`):** value flags `-o`/`--output`, `--opt`/`--opt-level`, `--jobs`, `--size-budget`/`--max-size-bytes`, `--output-mode`, `--backend`, `--rt-mode`; boolean flags `--dot-assign`, `--legacy`, `--deny-warnings`, `--no-cache`, `--json`, `--verified-only`, `--zero-c-shim`, `--pipeline-report`, `--proof-report`, `-O0`, `-O1`, `-O2`, `-O3`, `--fast`, `--debug`, `--release`, `--strip`, `--no-strip`, `--no-dwarf`, `--no-size-limit`. Other switches in the design table below (such as `--debug-info`, `--strict`, `--stack-limit`, `--cpu-tiers`, `--c-library`, `--verify-pins`, `--remarks`, `--single-core`, `--no-threads`, `--freestanding`) are **planned** and currently refused with exit code `2`.

Compile a `.zed` file or multi-unit package into a standalone native executable (`< 1 MB` stripped), cross-target release binary, `riscv64-linux` ELF, Wasm module (WASI Preview 1 or standalone), GPU kernel, direct Xilinx Kintex-7 FPGA `.bit` bitstream (`--target=kintex7 --part=xc7k70t`), object file, or C-ABI library — with zero LLVM, zero Cargo/Rust, zero C++, zero C runtime shims, zero Xcode, and zero Windows SDK for tiny build times, plus automatic **Zero-C-Shim pure-Zed runtime** (`lib/zed/rt/{libzed_rt_pure.a,zed_start.o}`) discovery via executable path and `PATH`.

```text
zedc build <FILE> [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Entry `.zed` source file. |
| `-o`, `--output <PATH>` | optional path | Output binary/object/library path. |
| `--opt <LEVEL>` | `release` (default), `off`, `debug`, `fast`, `speed` | Optimization & middle-end level (`--opt off` disables UMP allocation elision and proof opts). |
| `--strip` | flag | Strip symbol tables and debug sections for minimal standalone binaries (`< 1 MB`). |
| `--no-dwarf` | flag | Omit DWARF debug sections. |
| `--debug` | flag | Force debug middle-end lowering (`MiddleEndLevel::Debug`). |
| `--debug-info` | flag | Emit full DWARF debug information. |
| `--strict` | flag | Reject `@assume` / `proof-waiver` sites and deny warnings. |
| `--stack-limit <N>` | `4096` (`DEFAULT_STACK_LIMIT`, `u32`) | Maximum recursion call depth compiled into the standalone entrypoint. |
| `--output-mode <MODE>` | `print` (default), `silent`, `exit-code` | Standalone entrypoint result mode (`print` prints canonical result; `silent` suppresses print; `exit-code` exits with integer status). |
| `--cpu-tiers <SPEC>` | `multi`, or comma-separated host tiers (x86-64: `baseline`, `v2+`, `v3`, `v3+`, `crypto`, `v4`, `v4+`; aarch64: `baseline`, `crypto`, `sve2`; arm: `softfp`, `vfpv4-neon`; wasm32: `baseline`, `simd128`; riscv64: `rv64imac`, `rv64gc_zbb_zkt`) | Compile multi-versioned CPU microarchitecture tiers (`multi` expands to `baseline,v3+,v4+` on x86-64, with `v4+` sole 512-bit auto-vectorization). |
| `--c-library` | flag | Build a C-ABI static/shared library exposing `@export` declarations (conflicts with cross-target triples). |
| `--verify-pins` | flag | Enforce strict BLAKE3 `@hash` import and `zed.pins` verification. |
| `--remarks <CAT>` | `none`, `all`, `opt`, `reuse`, `tailcall`, `reactive` | Emit structured compiler optimization remarks. |
| `--deny-warnings` | flag | Promote warnings to errors. |
| `--single-core` | flag | Collapse runtime onto `SchedulerModel::SerialCooperative` (`0 B` scheduler/thread-pool code). |
| `--no-threads` | flag | Forbid OS threads (`SerialCooperative`). |
| `--freestanding` | flag | Freestanding target specialization (implies `--no-threads`). |
| `--zero-c-shim` / `--rt-mode=pure-zed` | default | Link against the pure-Zed Zero-C-Shim runtime archive (`lib/zed/rt/libzed_rt_pure.a` + CRT-free `zed_start.o`) with zero C shims and zero `libc` dependency (fail-closed, zero silent C fallback). |
| `--valgrind-slab` | opt-in flag (off by default) | Strictly opt-in Valgrind Memcheck slab memory auditor (`libzed_rt_pure_valgrind.a` via `s1_vg_slab_enabled.zed` + pure-Zed ELF64 emitter `s1_vg_client_req_elf.zed`): injects Memcheck client requests (`MALLOCLIKE_BLOCK`, `FREELIKE_BLOCK`, `MAKE_MEM_NOACCESS`/`UNDEFINED`/`DEFINED`) and 16-byte leading/trailing `NOACCESS` redzones for full UAF, OOB, recycled-uninit, and leak auditing of Zed's slab allocator. Default production builds (`libzed_rt_pure_full.a`) contain **zero** Valgrind client-request NOPs, **zero** Valgrind symbols, and `0%` overhead. |
| `--json` | flag | Emit deterministic JSON build summary. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

*(Host-only `zedc build` accepts `--backend`, `--emit-obj`, `--debug-nan-origin`, `--pgo-generate`, `--pgo-use`; cross-target switches `--target`, `--part`, `--emit`, `--backend-dir`, `--gpu-backend`, `--wasi`, `--standalone`, and `--emit-wat` belong exclusively to `zedc-cross build`.)*

### 3.3 `zedc check`

> **Currently accepted flags (`cli_parse_flags.zed` `parse_single_file_cli_args_core`):** `--check`, `--json`, `--deny-warnings`, `--no-cache`, `--dot-assign`, `--legacy`. Other flags below (`--format`, `--fix-plan`, `--max-safety`, `--verify-pins`, `--opt`, `--remarks`, `--incremental`) are **planned** and currently refused with exit code `2`.

Run multi-unit loading, manifest grant/pin verification, type/refinement/domain/effect/cost checking, and optional fix-plan projection.

```text
zedc check <FILE> [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Entry `.zed` file or package file. |
| `--format <FMT>` | `plain` (default), `ansi`, `json` | Diagnostic rendering format. |
| `--json` | flag | Force deterministic JSON diagnostics (equivalent to `--format json`). |
| `--fix-plan` | flag | Project a non-mutating ordered repair plan without editing disk. |
| `--max-safety <TIER>` | `format-only`, `behavior-preserving`, `local-control-or-fallback`, `api-changing`, `capability-or-target-changing`, `precision-or-order-relaxing`, `proof-waiver` (default for `--fix-plan`) | Filter `--fix-plan` repairs to `safety <= <TIER>` (also accepts snake_case or PascalCase). |
| `--verify-pins` | flag | Verify `@hash` import pins and `zed.pins`. |
| `--opt <LEVEL>` | `fast` (default), `off`, `debug`, `release`, `speed` | Middle-end analysis level during checking. |
| `--remarks <CAT>` | `none`, `all`, `opt`, `reuse`, `tailcall`, `reactive` | Emit compiler optimization remarks. |
| `--deny-warnings` | flag | Fail on any warning. |
| `--incremental` | flag | Verify workspace units via the `DirtyConeEngine` incremental session. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 3.4 `zedc fmt`

Canonically format a `.zed` file or directory tree in `O(n)` time (`CanonFmt(DotAssign)`).

```text
zedc fmt <FILE> [--check]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | file or directory path (required) | File (edited in place) or directory tree to format. |
| `--check` | flag | Dry-run verification: exit non-zero if any file deviates from canonical formatting. |

### 3.5 `zedc pin`

> **Status: Planned — not yet implemented in `zedc` `SUBCMD_MAP` (currently refused with exit code `2`).**

Compute, write, or verify framed BLAKE3 `@hash` import pins and `zed.pins`.

```text
zedc pin <PATH> [--check] [--repin]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<PATH>` | file or workspace path (required) | Target package or `.zed` source path. |
| `--check` | flag | Verify existing pins without modifying files; exit non-zero on mismatch or missing pin. |
| `--repin` | flag | Recompute and overwrite existing `@hash` pins and `zed.pins` with live digests. |

---

## 4. Testing, Benchmarking & Replay Commands

### 4.1 `zedc test`

> **Currently accepted flags (`cli_parse_flags.zed` `parse_single_file_cli_args_core`):** `--check`, `--json`, `--deny-warnings`, `--no-cache`, `--dot-assign`, `--legacy`, `--compile-only`. Other flags below (`--stack-limit`, `--only`, `--skip`, `--replay-only`, `--mutate`, `--max-mutants`, `--black-box`, `--seed`, `--trials`, `--cache-dir`, `--bench`, `--require-pmu`, `--bench-size`, `--bench-runs`, `--distrust`, `--hostile`, `--fault-all`, `--fault-budget`) are **planned** and currently refused with exit code `2`.

Execute inline `test { ... }` / `test reject` suites, property tests, mutation tests, hardening probes, proof replay, and optional `1x -> 8x` PMU scaling benchmarks.

The tests are compiled like `zedc build` compiles a program (optimization level from `ZED_OPT_LEVEL`, default `2`), and each test runs in its own process with the reference-count and leak checks on. A false result, a leak, a crash, or a stack overflow fails only that test; a compile error in one test fails the whole file. `--compile-only` compiles the tests and does not run them.

```text
zedc test <FILE> [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | `.zed` source file to test. |
| `--stack-limit <N>` | `4096` (`DEFAULT_STACK_LIMIT`, `u32`) | Maximum recursion depth per test case. |
| `--only <SUBSTR>` | string | Run only test cases whose label contains `<SUBSTR>`. |
| `--skip <SUBSTR>` | string | Skip test cases whose label contains `<SUBSTR>`. |
| `--replay-only` | flag | Verify sibling `zed.proof` witnesses via cold-cache replay with search disabled. |
| `--mutate` | flag | Run deterministic boundary mutation testing over checked expressions. |
| `--max-mutants <N>` | `usize` | Deterministic upper cap on evaluated mutants during `--mutate` (`O(M * T)`). |
| `--black-box` | flag | Restrict all test blocks to public/exported declarations (reject `local` access). |
| `--seed <U64>` | `0` (default) | Deterministic replay seed for generated integer property tests. |
| `--trials <N>` | `100` (default) | Number of generated examples per property test. |
| `--no-cache` | flag | Re-execute pure test cases and refresh saved verdict cache entries. |
| `--cache-dir <DIR>` | path (overrides `ZED_VERDICT_CACHE_DIR`) | Directory storing verified test verdicts. |
| `--bench` | flag | Also run `1x -> 8x` hardware-PMU and heap scaling benchmarks (`bench_*`). |
| `--require-pmu` | flag | Fail closed if Linux hardware PMU instruction counters are unavailable or multiplexed. |
| `--bench-size <N>` | `64` (default) | Base small input size `n` for `--bench` (compared against `8 * n`). |
| `--bench-runs <N>` | `5` (default) | Measured repetitions per size for `--bench`. |
| `--distrust` | flag | Run deterministic boundary-value probing over checked scalar functions. |
| `--hostile` | flag | Run all 6 adversarial hostile-environment profiles (`universal: true` check). |
| `--fault-all` | flag | Enumerate bounded exhaustive multi-fault site combinations across checked ZIR. |
| `--fault-budget <N>` | `64` (default) | Maximum deterministic fault combinations explored by `--fault-all`. |
| `--json` | flag | Emit deterministic JSON (`zedc.test.v1` / `zedc.mutate.v1` / `zedc.test_bench.v1`). |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 4.2 `zedc bench`

> **Status: Planned — not yet implemented in `zedc` `SUBCMD_MAP` (currently refused with exit code `2`).**

Run `1x -> 8x` hardware-PMU retired-instruction and heap-allocation scaling verdicts over `bench*(n: int)` functions.

```text
zedc bench <FILE> [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | `.zed` source file containing `bench*(n: int)` functions. |
| `--require-pmu` | flag (also honors `ZED_BENCH_REQUIRE_PMU=1`) | Fail closed if Linux hardware PMU instruction counters are unavailable or multiplexed. |
| `--size <N>` | `64` (default) | Base input size `n` (measured at `n` vs `8 * n`). |
| `--runs <N>` | `5` (default) | Number of measured repetitions per size (minimum work sample chosen). |
| `--stack-limit <N>` | `4096` (`DEFAULT_STACK_LIMIT`, `u32`) | Maximum recursion depth per benchmark invocation. |
| `--only <SUBSTR>` | string | Run only benchmarks whose name contains `<SUBSTR>`. |
| `--skip <SUBSTR>` | string | Skip benchmarks whose name contains `<SUBSTR>`. |
| `--json` | flag | Emit deterministic JSON (`zedc.bench.v1`). |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 4.3 `zedc trace`

> **Status: Planned — not yet implemented in `zedc` `SUBCMD_MAP` (currently refused with exit code `2`).**

Execute a `.zed` program while capturing a canonical JSONL port trace and Merkle root.

```text
zedc trace <FILE> [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Entry `.zed` source file. |
| `-o`, `--out <PATH>` | optional path | Write canonical JSONL trace to `<PATH>` (prints to stdout when omitted). |
| `--stack-limit <N>` | `4096` (`DEFAULT_STACK_LIMIT`, `u32`) | Maximum recursion call depth. |
| `--mock-ports`, `--mock-spec <PATH>`, `--replay-log <PATH>`, `--max-steps <N>`, `--max-wall-ms <MS>`, `--max-heap-bytes <BYTES>` | `RunPortArgs` | Same deterministic port test-double and resource budget flags as [`zedc run`](#31-zedc-run). |
| `--json` | flag | Emit structured JSON summary (with `--out`, writes JSONL to `--out`). |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 4.4 `zedc replay`

> **Status: Planned — not yet implemented in `zedc` `SUBCMD_MAP` (currently refused with exit code `2`).**

Deterministically replay a `.zed` file against a recorded `ZEDRLOG` file or verify a canonical JSONL trace (`--check`).

```text
zedc replay <FILE> [<LOG>] [--check <TRACE_FILE>] [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Entry `.zed` source file. |
| `<LOG>` | optional path | Binary `ZEDRLOG3` / `ZEDRLOG2` file (required unless `--check` is provided). |
| `--check <TRACE_FILE>` | path | Verify execution against a canonical JSONL trace file produced by `zedc trace`. |
| `--stack-limit <N>` | `4096` (`DEFAULT_STACK_LIMIT`, `u32`) | Maximum recursion call depth. |
| `--json` | flag | Emit structured JSON verification report. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 4.5 `zedc cover`

> **Currently accepted flags (`cli_parse_flags.zed` `parse_single_file_cli_args_core`):** `--check`, `--json`, `--deny-warnings`, `--no-cache`, `--dot-assign`, `--legacy`. Other flags below are **planned** and currently refused with exit code `2`.

Execute static branch and function reachability probes, workspace-wide branch/function coverage verification, and failure-atom exit-site auditing.

```text
zedc cover <FILE_OR_DIR> [--workspace] [--min-pct <PCT>] [--jobs <N>] [--json] [--dot-assign]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE_OR_DIR>` | path (required) | Entry `.zed` source file or package directory (with `--workspace`). |
| `--workspace` | flag | Execute all pure-Zed package tests and enforce per-directory function/branch coverage and `shadow_violations=0`. |
| `--min-pct <PCT>` | float (e.g. `95.0`) | Minimum required unrounded branch/function coverage percentage. |
| `--jobs <N>` | positive integer | Worker parallelism for workspace test coverage runs. |
| `--json` | flag | Emit deterministic JSON report. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 4.6 `zedc live-debug`

> **Status: Planned — not yet implemented in `zedc` `SUBCMD_MAP` (currently refused with exit code `2`).**

Time-travel `Replay`/`Continue` checkpoint resume and `--debug-nan-origin` provenance inspector.

```text
zedc live-debug <FILE> [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Primary `.zed` source file to inspect or record. |
| `--edit-file <PATH>` | path | Edited `.zed` source file to resume via `Replay` or `Continue`. |
| `--continue-from <WAVE>` | `u64` | Checkpoint wave epoch (`None` = strict `Replay`; `Some(w)` = `Continue` at wave `w`). |
| `--debug-nan-origin` | flag | Enable debug-only numerical NaN/divergence stage provenance tracking. |
| `--json` | flag | Emit deterministic RFC-8259 JSON report. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 4.7 `zedc sim`

VOPR deterministic fault-injection simulator (`zed/selfhost/rt/vopr_sim/`, `zed/selfhost/zedc/cli_tools_wire/sim_dispatch.zed`) running multi-seed chaos campaigns over unreliable-I/O `MockPortHost` / `WalVfs` with zero-leak checking (`live_objects == 0 && open_resources == 0`) and 1-minimal delta-debugging trace shrinking.

```text
zedc sim <FILE> [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` (or `--file <PATH>`) | path (required) | Target `.zed` program or simulation suite path. |
| `--jobs <N>` | `1` (default, `>= 1`) | Deterministic worker shards (`--jobs 1` and `--jobs N` always report the same lowest failing seed). |
| `--seeds <M>` | `16` (default, `>= 1`) | Total number of consecutive seeds executed starting from `--seed`. |
| `--seed <S>` | `1` (default, `>= 0`) | Starting simulation seed. |
| `--shrink` | flag | Delta-debug any failing fault mask to a 1-minimal `ZED_SIM_TRACE` reproducer command. |
| `--faults <SPEC>` | `"all"` (default, `250_000` ppm) | `"all"`, `"none"`, or comma-separated tokens from `io`/`eintr`, `torn`/`torn-write`, `crash`/`wal`, `clock`/`clock-skew`, `leak`, and `ppm=<0..=1000000>`. |
| `--trace <HEX>` | optional hex mask | Pin a hexadecimal `ZED_SIM_TRACE` 4,096-event fault mask for deterministic single-command reproduction (`ZED_SIM_TRACE=<hex> zedc sim --seed <S>`). |
| `--json` | flag | Emit deterministic RFC-8259 JSON report (including `failing_seed`, `trace_hex`, `live_objects`, `open_resources`, `is_one_minimal`, and `repro_cmd`). |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 4.8 `zedc profile`

Quartz critical-path profiler (`zed/selfhost/rt/quartz_trace/`, `zed/selfhost/zedc/cli_tools_wire/profile_dispatch.zed`) computing normalized `quartz_wall_ns`, `alone_ns`, `busy_ns`, `max_concurrency`, and causal critical-path spans with optional Chrome / Perfetto JSON trace export. Fails closed (non-zero exit) on malformed span ranges, duplicate/unknown span IDs, or cyclic dependency DAGs.

```text
zedc profile <FILE> [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` (or `--file <PATH>`) | path (required) | Target `.zed` source file or trace subject path. |
| `--chrome-trace <OUT>` | optional path | Export a Chrome / Perfetto JSON trace (`export_chrome_trace_json`) highlighting critical-path spans. |
| `--json` | flag | Emit deterministic RFC-8259 JSON summary (`total_wall_ns`, `total_quartz_wall_ns`, `total_alone_ns`, `total_busy_ns`, `max_concurrency`, `critical_path_ns`, `critical_path_spans`, per-phase `QuartzPhaseRow` metrics, and `chrome_trace`). |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

---

## 5. Inspection, Proofs, ABI & Binary Auditing Commands

### 5.1 `zedc mem`

> **Status: Planned — not yet implemented in `zedc` `SUBCMD_MAP` (currently refused with exit code `2`).**

Project `zed-zir::ModuleRcPlan` value representations, UMP ownership classifications, and Perceus RC/reuse counts.

```text
zedc mem <FILE> [--json]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Canonical `.zed` source file. |
| `--json` | flag | Emit deterministic JSON report. |

### 5.2 `zedc size`

> **Status: Planned — not yet implemented in `zedc` `SUBCMD_MAP` (currently refused with exit code `2`).**

Report per-function / runtime-helper byte sizes and shortest reachability retention chains.

```text
zedc size <TARGET> [--json]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<TARGET>` | path (required) | Canonical `.zed` source file OR compiled ELF binary/object. |
| `--json` | flag | Emit deterministic JSON report. |

### 5.3 `zedc inspect`

> **Status: Planned — not yet implemented in `zedc` `SUBCMD_MAP` (currently refused with exit code `2`).**

Inspect per-function lowered IR (`clif`), native target machine code (`vcode`), multi-tier codegen, or active algebraic/refinement laws.

```text
zedc inspect <FILE> [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Entry `.zed` source file. |
| `--emit <TIER>` | `vcode` (default), `clif` | Lowered IR output tier. |
| `--fn <NAME>` | string | Restrict output to a single top-level function (defaults to all top-level functions). |
| `--opt <LEVEL>` | `speed` (default), `off`, `debug`, `release`, `fast` | Optimization level. |
| `--no-proof-opts` | flag | Disable proof-driven lowering optimizations. |
| `--cpu-tiers <SPEC>` | tier list or `multi` | Inspect multi-versioned CPU microarchitecture tier output. |
| `--relevant-laws <TARGET>` (alias `--relevant_laws`) | symbol/expr name | Return algebraic, refinement, and security laws active on `<TARGET>`. |
| `--json` | flag | Emit deterministic JSON report. |

### 5.4 `zedc targets` & `zedc-cross --list-backends`

Display host-confined targets on `zedc` (`zedc.host_targets.v1`) or the full orthogonal `ZABI v1` backend catalog (`libzed_be_*` × `libzed_os_*`) and search directories on `zedc-cross` (`zedc_cross.targets.v1` / `zedc_cross.backends.v1`).

```text
zedc targets [--json]
zedc-cross targets [--json]
zedc-cross --list-backends [--json]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `--check <TARGET>` | target slug or release triple | Verify readiness for `<TARGET>` (fails closed with `TargetBlocker` if blocked). |
| `--backend <BACKEND>` | `cranelift`, `pure-zed`, `mlir-llvm`, `wami` | Optional backend paired with `--check`. |
| `--json` | flag | Emit deterministic JSON matrix/check output. |

### 5.5 `zedc ports`

> **Status: Planned — not yet implemented in `zedc` `SUBCMD_MAP` (currently refused with exit code `2`).**

Linear `O(|V| + |E|)` call-graph capability and port reachability audit.

```text
zedc ports <FILE> [--json] [--dot-assign]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Entry `.zed` source file. |
| `--json` | flag | Emit deterministic JSON audit report. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 5.6 `zedc proof`

> **Currently accepted flags (`cli_tools_trust.zed` `parse_proof_cli_args`):** `--audit <FN>`, `--kernel-gate`, `--file <PATH>`, `--baseline <PATH>`, `--axioms <PATH>`, `--json`, `--strict`, `--strict-pure`, `--mutate`, `--self-test`, `--require-evidence`. Other flags below are **planned** and currently refused with exit code `2`.

Manage canonical `zed.proof` witness artifacts and run cache-bypassing transitive trust-closure audits.

```text
zedc proof update <FILE> [--proof-file <PATH>] [--json] [--dot-assign]
zedc proof check  <FILE> [--proof-file <PATH>] [--replay-only] [--json] [--dot-assign]
zedc proof inspect <FILE> [--proof-file <PATH>] [--json] [--dot-assign]
zedc proof --audit <SYMBOL> --no-cache [--strict] [--json]
```

| Subcommand / Switch | Values / Default | Description |
| --- | --- | --- |
| `update <FILE>` | — | Compile and write `zed.proof` with live proof witnesses. |
| `check <FILE>` | — | Verify `zed.proof` against the live unit via cold-cache replay. |
| `inspect <FILE>` | — | Print per-certificate obligation and trace-order summaries. |
| `--audit <SYMBOL> --no-cache` | symbol name | Run cache-bypassing transitive trust-closure audit & soundness mutation ledger (`zed/selfhost/verify/proof_audit/`, `#pureProved` / `#assumed` / `#unverifiedWaiver`). |
| `--proof-file <PATH>` | sibling `zed.proof` (default) | Custom path for the proof artifact. |
| `--replay-only` | flag (`check` only) | Enforce strict cold-cache replay-only verification with proof search disabled. |
| `--strict` | flag (`--audit` only) | Fail closed unless the audited closure reaches `#pureProved` with zero waivers. |
| `--json` | flag | Emit structured JSON output. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 5.7 `zedc abi`

> **Status: Planned — not yet implemented in `zedc` `SUBCMD_MAP` (currently refused with exit code `2`).**

Emit canonical C ABI JSON metadata, C11/C++11 headers, or typed FFI bindings.

```text
zedc abi dump <FILE> [--prefix <P>] [--header] [--json] [--target-abi <ABI>] [--std <STD>] [--dot-assign]
zedc abi bindings <FILE> [--lang <c|python>] [--prefix <P>] [-o|--out <PATH>] [--target-abi <ABI>] [--std <STD>] [--dot-assign]
```

| Subcommand / Switch | Values / Default | Description |
| --- | --- | --- |
| `dump <FILE>` | — | Emit canonical C ABI JSON metadata (default) or a C11/C++11 header (`--header`). |
| `bindings <FILE>` | — | Emit typed C11 (`--lang c`) or Python `ctypes` (`--lang python`) bindings. |
| `--prefix <PREFIX>` | sanitized file stem (default) | C symbol/type prefix. |
| `--header` | flag (`dump`) | Emit a C11/C++11 header instead of JSON metadata. |
| `--json` | flag (`dump`) | Emit deterministic JSON (default when `--header` is unset). |
| `--lang <LANG>` | `c` (default), `python` (`bindings`) | Target binding language. |
| `-o`, `--out <PATH>` | stdout (default) (`bindings`) | Write generated bindings to `<PATH>`. |
| `--target-abi <ABI>` | `sysv-amd64`, `aarch64-aapcs64`, `win64`, `wasm32`, `rv32im`, `cortex-m` | Target C psABI profile. |
| `--std <STD>` | `c11`, `cpp11` | Target header language standard. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 5.8 `zedc check-exe`

> **Status: Planned — not yet implemented in `zedc` `SUBCMD_MAP` (currently refused with exit code `2`).**

Audit a standalone AOT ELF binary (`< 1 MB`, `0` compiler symbols, `0` host RPATHs).

```text
zedc check-exe <BINARY> <SOURCE_OR_ZIR> [--max-bytes <N>] [--json] [--dot-assign]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<BINARY>` | path (required) | Standalone AOT ELF executable to audit. |
| `<SOURCE_OR_ZIR>` | path (required) | Corresponding `.zed` source file or `.zir` artifact. |
| `--max-bytes <N>` | `1000000` (`1 MB`, `MAX_STANDALONE_AOT_BYTES`, default) | Strict maximum ELF size ceiling in bytes. |
| `--json` | flag | Emit deterministic JSON (`zedc.check_exe.v1`). |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 5.9 `zedc info`

Print compiler version, host target triple, embedded prelude BLAKE3 digest, workspace root, and detected `libzed` root.

```text
zedc info [--path <DIR_OR_FILE>] [--json]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `--path <PATH>` | CWD (default) | Workspace directory or `.zed` file to inspect. |
| `--json` | flag | Emit deterministic JSON (`zedc.info.v1`). |

### 5.10 `zedc kernel-gate`, `cache`, and `opt-audit`

> **Status:** `zedc cache` and `zedc opt-audit` (alias `opt-ledger`) are **implemented**. Top-level `zedc kernel-gate` is **planned** (currently returns exit code `2`; use `zedc proof --kernel-gate` today).

Formal-kernel verification, content-addressed build caching, and optimizer telemetry commands wired in `zed/selfhost/zedc/cli_tools_wire/`:

```text
zedc kernel-gate [--self-test] [--json]
zedc cache [status] [--strict] [--json]
zedc cache gc --max-bytes <N> [--json]
zedc opt-audit [--pass <P>] [--func <FN>] [--hot-limit <N>] [--max-fallbacks <N>] [--strict] [--json] [--dot-assign]
```

| Command / Switch | Purpose |
| --- | --- |
| `zedc kernel-gate [--self-test] [--json]` | Verify Lean 4 `--trust=0` baseline manifest lock (`verify/lean/baseline.lock`), scan 28 forbidden bypass patterns, audit `#print axioms`, and run tamper self-tests (`zed/selfhost/verify/kernel_gate/`). |
| `zedc cache [status]` / `zedc cache gc --max-bytes <N>` | Inspect or deterministically evict the single global content-addressed bounded-LRU build cache (`$ZED_CACHE_DIR`, `zed/selfhost/driver/global_cache/`) with `.zedi` export-signature early cutoff and fail-closed corruption quarantine. |
| `zedc opt-audit` (alias `opt-ledger`) | Inspect the structured `OptFallback` optimizer fallback ledger (`zed/selfhost/opt/fallback_ledger/`), reporting per-pass and per-loss counts (`--pass`, `--func`), top hot fallback functions (`--hot-limit`), LSP inlay hints, and fail-closed CI budget enforcement (`--max-fallbacks <N>`, `--strict` rejecting any recorded fallback or truncation). |

---

## 6. Agent, Semantic Query & Refactoring Commands

### 6.1 `zedc dev`

> **Status: Planned — not yet implemented in `zedc` `SUBCMD_MAP` (currently refused with exit code `2`).**

Stateless single-shot agent check returning diagnostics, declaration outline, exported symbols, and interface fingerprints.

```text
zedc dev <FILE> [--json]
```

### 6.2 `zedc view`

> **Status: Planned — not yet implemented in `zedc` `SUBCMD_MAP` (currently refused with exit code `2`).**

Scoped, token-efficient source inspection with deterministic BLAKE3 `#handle` tags.

```text
zedc view <FILE> [--outline | --decl <NAME_OR_HANDLE> | --around <LINE_OR_TEXT>] [--radius <N>] [--handles] [--json]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Canonical `.zed` file. |
| `--outline` | flag (conflicts with `--decl`, `--around`) | Print declaration signatures and doc summaries without bodies. |
| `--decl <SPEC>` | name or `#handle` (conflicts with `--outline`, `--around`) | Print exact source slice for one declaration. |
| `--around <LOC>` | 1-based line number or text substring (conflicts with `--outline`, `--decl`) | Print lines centered on `<LOC>`. |
| `--radius <N>` | `10` (default) | Context line radius above and below `--around`. |
| `--handles` | flag | Annotate declarations with deterministic `O(n log n)` BLAKE3 `#handle` tags. |
| `--json` | flag | Emit deterministic JSON. |

### 6.3 `zedc query`

> **Currently accepted flags (`cli_tools.zed` `run_query_cli`):** `--ast-match <PAT>`, `--idioms`, `--dot-assign`, `--legacy`, `--json`, `--exported-only`. The remaining 13 design flags below (`--sig-match`, `--kind`, `--slots-json`, `--where-json`, `--root`, `--refs`, `--calls`, `--uses-port`, `--type`, `--by-hash`, `--duplicates`, `--relevant-laws`, `--holes`, plus `--handle`, `--pure`, `--no-writes`, `--include-types`, `--include-defs`) are **planned** on the CLI and currently refused with exit code `2` (use MCP `lsp_ast_match` for `kind`/`slots`/`where` queries).

Exact resolved structural, AST-pattern, type-signature, α-hash, hole, and law queries over a `.zed` file or package workspace.

```text
zedc query [<FILE>] <MODE_FLAG> [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (optional for `--ast-match` / `--sig-match` with `--root`) | Canonical `.zed` file. |
| `--ast-match <PAT>` | pattern string (mutually exclusive mode) | Whole-package Ch. VI.6 structural AST search using conflict-free `${var:kind}` slots (bare `$var:` is always plain `$var` + `:`, zero conflict with `with prop: val`), strict unique `$` names (`E_PAT_DUPLICATE_SYMBOL`), emitting `$match`/`$sym` JSON span maps. |
| `--sig-match <SIG>` | signature pattern (mutually exclusive mode) | Whole-package type-signature search (`--type-mode structural\|subtype\|union_contains`). |
| `--kind <K>` | `auto`..`signature` (for `--ast-match`) | Explicit pattern entry root (`auto`, `expr`, `stmt`, `stmts`, `decl`, `type`, `pat`, `arm`, `else_arm`, `annot`, `unit`, `signature`). |
| `--slots-json <JSON>` / `--where-json <JSON>` | JSON strings (for `--ast-match`) | Per-slot constraints (`slots`) and cross-slot relations (`where`: `same_symbol`, `same_ast`, `same_def`, `same_type`, `subtype`, `disjoint_type`, `overlaps_type`, `in_scope_of`). |
| `--root <DIR>` / `--include-types` / `--include-defs` / `--exported-only` | options (for `--ast-match` / `--sig-match`) | Confine workspace scan root, attach inferred types/definitions, or restrict to exported declarations. |
| `--refs <NAME>` | symbol name (mutually exclusive mode) | Find all definition and resolved reference sites for `<NAME>`. |
| `--calls <NAME>` | fn/method name (mutually exclusive mode) | Find all incoming callers and outgoing callees for `<NAME>`. |
| `--uses-port <PORT>` | port name (mutually exclusive mode) | Find all push/reference sites interacting with `<PORT>`. |
| `--handle <HANDLE>` | `#a3f1` (mutually exclusive mode) | Resolve a shortest-unique-prefix structural handle. |
| `--type <SIG>` | type signature (mutually exclusive mode) | Search declarations whose type is a subtype of `<SIG>` (`F <: Q`). |
| `--pure` | flag (requires `--type`) | Restrict `--type` matches to pure declarations (`!readsExternal && !writesExternal`). |
| `--no-writes` | flag (requires `--type`) | Restrict `--type` matches to declarations without external writes (`!writesExternal`). |
| `--by-hash <HEX>` | BLAKE3 hex prefix (mutually exclusive mode) | Lookup declarations matching an α-invariant ZIR/AST hash prefix. |
| `--duplicates` | flag (mutually exclusive mode) | Detect α-invariant structurally duplicate declarations (`O(N log N)`). |
| `--holes` | flag (mutually exclusive mode) | Report all typed `?` holes (`E_TYPED_HOLE`) with expected types, candidates, and repairs. |
| `--relevant-laws <TARGET>` (alias `--relevant_laws`) | decl/expr name (mutually exclusive mode) | Return algebraic, refinement, and security laws active on `<TARGET>`. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |
| `--json` | flag | Emit deterministic JSON. |

### 6.4 `zedc edit`

> **Status: Planned — not yet implemented in `zedc` `SUBCMD_MAP` (currently refused with exit code `2`).**

Hash-guarded, type-checked atomic semantic edits over canonical `.zed` source.

```text
zedc edit <FILE> --expect-hash <BLAKE3> <ACTION_FLAG> [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Canonical `.zed` file to edit atomically. |
| `--expect-hash <HEX>` | BLAKE3 hex digest (required) | Exact expected digest of existing file (fail-closed on drift). |
| `--replace-decl <SPEC>` | name or `#handle` (conflicts with `--rename`, `--add-param`) | Replace top-level declaration matched by name or `#handle`. |
| `--body <SRC>` | string (conflicts with `--body-file`) | Inline replacement source for `--replace-decl`. |
| `--body-file <PATH>` | path (conflicts with `--body`) | File containing replacement source for `--replace-decl`. |
| `--rename <OLD> <NEW>` | 2 args (conflicts with `--replace-decl`, `--add-param`) | Capture-safe rename across definitions and resolved references. |
| `--add-param <FN> <PARAM>` | 2 args (conflicts with `--replace-decl`, `--rename`) | Add parameter `<name:Type>` to `<FN>` and update every resolved call site with `--default`. |
| `--default <EXPR>` | expression string | Default argument expression inserted at call sites for `--add-param`. |
| `--dry-run` | flag | Preview canonically formatted edit without modifying disk. |
| `--force` | flag | Allow writing even when post-edit type checking reports errors. |
| `--json` | flag | Emit deterministic JSON. |

### 6.5 `zedc rewrite`

> **Status: Planned — not yet implemented in `zedc` `SUBCMD_MAP` (currently refused with exit code `2`).**

Structural `$A..$Z` AST rewrite-by-example with optional proof-backed semantic equivalence verification.

```text
zedc rewrite <PATTERN_OR_FILE> [<FILE>] [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<PATTERN_OR_FILE>` | pattern or `.zed` path (required) | `$A..$Z` AST pattern (with `<FILE>` + `--to`), or target `.zed` file (with `--after-file`). |
| `<FILE>` | optional path | Target `.zed` source file when using `<pattern> --to <template>`. |
| `--to <TEMPLATE>` | string | Replacement AST template using `$A..$Z` metavariables. |
| `--after-file <PATH>` | path | Candidate rewritten `.zed` file to verify against `<PATTERN_OR_FILE>`. |
| `--scope <DECL>` | declaration name | Restrict rewrite and equivalence proof scope to one top-level declaration. |
| `--verify-equiv` | flag | Certify semantic equivalence via direct partial evaluation (`mix`) and kernel verification. |
| `--apply` | flag | Atomically write rewritten source to disk (dry-run by default; gated on `--verify-equiv` when set). |
| `--work-limit <N>` | `100000000` (`DEFAULT_WORK_LIMIT`, `u64`) | Explicit partial-evaluation work bound `W`. |
| `--mem-limit <BYTES>` | `67108864` (`64 MiB`, `DEFAULT_MEM_LIMIT_BYTES`, `usize`) | Explicit partial-evaluation memory bound `M` in bytes. |
| `--json` | flag | Emit deterministic JSON (`zedc.rewrite.v1`). |

### 6.7 `zedc merge-driver`

> **Status: Planned — not yet implemented in `zedc` `SUBCMD_MAP` (currently refused with exit code `2`).**

Canonical declaration-level Git 3-way semantic merge driver.

```text
zedc merge-driver <BASE> <OURS> <THEIRS> [-o|--output <PATH>] [--json] [--dot-assign]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<BASE>`, `<OURS>`, `<THEIRS>` | 3 paths (required) | Common ancestor (`%O`), current branch (`%A`, overwritten unless `-o`), incoming branch (`%B`). |
| `-o`, `--output <PATH>` | `<OURS>` (default) | Explicit merged output file path. |
| `--json` | flag | Emit deterministic JSON merge summary. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 6.8 `zedc explain`

Offline `O(1)` lookup of any permanent diagnostic rule contract and repair safety tier (or `list` for the complete catalog).

```text
zedc explain <RULE_ID> [--json]
```

### 6.9 `zedc spec`

> **Status: Planned — not yet implemented in `zedc` `SUBCMD_MAP` (currently refused with exit code `2`).**

Extract compiler-verified function signatures, effects, capabilities, and contracts (`zedc.spec.v1`).

```text
zedc spec <FILE> [--json] [--dot-assign]
```

### 6.10 `zedc context`

> **Status: Planned — not yet implemented in `zedc` `SUBCMD_MAP` (currently refused with exit code `2`).**

Token-budgeted `O(V + E)` BFS dependency-graph digest of signatures, effects, and contracts (`zedc.context.v1`).

```text
zedc context <FILE> [--budget <N>] [--entry <FN>] [--json] [--dot-assign]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | `.zed` source file. |
| `--budget <N>` | `512` (default) | Maximum deterministic token budget for the packed digest. |
| `--entry <FN>` | `main` or first decl (default) | Entry function name rooting the BFS traversal. |
| `--json` | flag | Emit deterministic JSON (`zedc.context.v1`). |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 6.11 `zedc skill`

Print concise summary or complete verbatim version-pinned `design/ZED_AUTHORING_PROMPT.md`.

```text
zedc skill [--full] [--json]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `--full` | flag | Print the complete verbatim authoring prompt (`design/ZED_AUTHORING_PROMPT.md`). |
| `--json` | flag | Emit deterministic JSON (`zedc.skill.v1`). |

### 6.12 `zedc skills`

> **Status: Planned — not yet implemented in `zedc` `SUBCMD_MAP` (currently refused with exit code `2`).**

Serve version-locked, ring-accurate embedded compiler skill topics.

```text
zedc skills [--json] [list | get <TOPIC> [--section <HEADING>]]
```

| Subcommand / Switch | Values / Default | Description |
| --- | --- | --- |
| `list` (default) | — | List all embedded skill topics with token budgets and prelude digest. |
| `get <TOPIC>` | `core`, `types`, `collections`, `diagnostics`, `cli`, `prelude` | Fetch a specific embedded skill topic. |
| `--section <HEADING>` | prefix string (`get` only) | Optional `##`/`###` section heading prefix filter. |
| `--json` | global flag | Emit deterministic JSON. |

---

## 7. Documentation, Protocol Servers & Interactive Commands

### 7.1 `zedc doc`

> **Currently accepted flags (`cli_parse_flags.zed` `parse_doc_cli_args`):** `--out <DIR>`, `--strict-links`, `--document-private`, `--json`, `--dot-assign`, `--no-cache`, `--cache-dir <DIR>`. Other flags below (`--test`, `--markdown`) are **planned** and currently refused with exit code `2`.

Generate API documentation (honoring `@docHidden`), verify intra-doc `[symbol]` links (`[param]`, `[field]`, `[Struct.field]`, `[Type]`, `[fn_name]`, `[module.symbol]`, `[#atom]` in `///` and `//!` comments; implemented in `zed/selfhost/lsp/doc_links_parse.zed` and `zed/selfhost/zedc/doc_gen_links.zed`), and execute documentation code fences. Markdown links `` `[text](url)` ``, reference links `` `[text][ref]` ``, inline code spans `` `[...]` ``, and fenced code blocks are ignored as non-link brackets.

```text
zedc doc <FILE> [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | file or package directory (required) | Target `.zed` file or workspace directory. |
| `--out <DIR>` | directory path | Generate a self-contained static HTML documentation site in `<DIR>`. |
| `--test` | flag | Check cross-links, `{@...}` directives, and compile/execute ```` ```zed ```` doc fences. |
| `--markdown` | flag | Render Markdown documentation including Trust-Boundary Summary Boxes. |
| `--document-private` | flag | Include `local` declarations in extracted docs and generated HTML. |
| `--strict-links` | flag | Fail `--out` / `--test` on unresolved `[symbol]` cross-links, missing HTML `id="..."` anchors, missing target pages, unsafe `href`s, or bogus section bullets (`#brokenRef`, `#missingAnchor`, `#missingTargetPage`, `#unsafeHref`). |
| `--no-cache` | flag | Re-execute pure doc tests and refresh cached verdicts. |
| `--cache-dir <DIR>` | path | Override verdict cache directory. |
| `--json` | flag | Emit deterministic JSON report. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 7.2 `zedc mcp`

Run the stdio Model Context Protocol (`2024-11-05`) server exposing **20** compiler/LSP tools (including `lsp_ast_match` plus zero-source `.zed_meta` library introspection `lib_meta_inspect`, `lib_meta_complete`, `lib_meta_signature`, `lib_meta_definition`), MCP resources (`zed://prompt/authoring`, `zed://docs/style-guide`, `zed://docs/cli-reference`, `zed://docs/tooling-sync`, `zed://grammar/full`, `zed://grammar/{syntax,lexical,notation}`, `zed://skills/index`, `zed://skills/<topic>`), and MCP prompts (`zed-authoring`, `zed-style-guide`, `zed-engineering`, `zed-cli`, `zed-grammar`, `zed-skill`), or auto-configure installed AI agent harnesses via `zedc mcp install`.

```text
zedc mcp [--once] [--root <DIR>]
zedc mcp install [--dry-run] [--uninstall] [--root <DIR>] [--binary <PATH>] [--json]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `--once` | flag | Exit cleanly after processing a single JSON-RPC request. |
| `--root <DIR>` | directory path | Optional workspace root directory. |
| `install` | subcommand | Scan standard OS-specific config directories (Linux, macOS, Windows; implemented in `zed/selfhost/zedc_full/mcp_install.zed`) for up to **46** AI coding agent harnesses (including **Claude Code**, **OpenAI Codex CLI**, **Gemini CLI**, **Google Antigravity**, **Cursor**, **Windsurf**, **Claude Desktop**, **VS Code / GitHub Copilot**, **Zed Editor**, **OpenCode**, **Cline**, **Roo Code**, **Devin**, **Trae**, **LM Studio**, and more), idempotently upsert the `zed` MCP server entry into JSON/JSONC, YAML, or TOML configs without clobbering existing settings, print every detected harness directory updated, and prompt you to restart your agent harnesses. |
| `install --uninstall` (alias `--remove`) | flag | Cleanly remove the `zed` MCP server entry from detected/selected agent harness configs. |
| `install --dry-run` | flag | Preview detected agent harness directories and planned config changes without writing files. |
| `install --binary <PATH>` | command/path | Override the `zedc` binary path written into harness configs (defaults to `zedc` when on `PATH`). |
| `install --json` | flag | Emit deterministic JSON summary (`zedc.mcp_install.v1`). |

### 7.3 `zedc lsp`

Run the stdio Language Server Protocol server with incremental reverse-propagation dependency-graph (RP-DAG) file watching (partitioning static inputs, unchanged dynamic inputs reused in `O(1)`, and changed dynamic inputs seeding minimal reverse-dependency dirty-cone recomputation with `.zedi` early cutoff), diagnostics, hover, goto-definition, intra-doc `[symbol]` link hover/definition/`textDocument/documentLink` (`zed/selfhost/lsp/doc_links_*.zed`), references, symbols, trigger-aware completions (`.`, `?`, `:`, `@`, `#`), inlay hints, inferred `blocking` / `may_block` / `#nonBlocking` status badges (`host_lsp_blocking.zed`), zero-source `.zed_meta` library hover/completions/signature help (`lib_meta_provider.zed`, upgrading to `src/` go-to-definition when installed), code actions (`@sentinel`, disjoint domain-atom rewrite, `.where(`), `zed/astSearch`, rename, formatting, semantic tokens, and live comment reflow.

```text
zedc lsp [--max-width <N>] [--dot-assign] [--once] [--live-patch]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `--max-width <N>` | `110` (default, `CANON_LINE_WIDTH`) | Target max rendered line width for comment reflow. |
| `--dot-assign` | flag | Format documents using `SyntaxMode::DotAssign`. |
| `--once` | flag | Exit cleanly after processing a single framed JSON-RPC message. |
| `--live-patch` | flag | Authorize Write-XOR-Execute (W^X) single-function live patching (`zed/livePatch`). |

### 7.4 `zedc kernel`

> **Status: Planned — not yet implemented in `zedc` `SUBCMD_MAP` (currently refused with exit code `2`).**

Run the interactive JSON-framed execution and inspection kernel (Jupyter-compatible).

```text
zedc kernel [--connection-file <PATH>] [--once] [--dot-assign]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `--connection-file <PATH>` | path | Optional Jupyter connection JSON file. |
| `--once` | flag | Exit cleanly after handling a single request. |
| `--dot-assign` | flag | Parse snippets using `SyntaxMode::DotAssign`. |

### 7.5 `zedc repl`

> **Status: Planned — not yet implemented in `zedc` `SUBCMD_MAP` (currently refused with exit code `2`).**

Evaluate an interactive or batch incremental JIT REPL session with multi-line buffering.

```text
zedc repl [--batch] [--json] [--dot-assign] [--stack-limit <N>]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `--batch` | flag | Suppress interactive terminal prompts. |
| `--json` | flag | Emit one JSON object per response. |
| `--dot-assign` | flag | Parse `DotAssign` syntax. |
| `--stack-limit <N>` | `4096` (`DEFAULT_STACK_LIMIT`, `u32`) | Maximum recursion depth. |

---

## 8. Compiler & Runtime Environment Variables

| Environment Variable | Component | Effect |
| --- | --- | --- |
| `ZED_BACKEND_DIR` | `zedc-cross`, `zed/lib/dynlib_v2/prefix_libdir_resolver.zed` | Optional override directory for `ZABI v1` `libzed_be_*` / `libzed_os_*` dynlibs (priority: `--backend-dir` -> `$ZED_BACKEND_DIR` -> `<prefix>/lib64/zed/backends/` -> `<prefix>/lib/zed/backends/` -> `<exe_dir>/backends`; NEVER `bin/lib`, zero `LD_LIBRARY_PATH` required). |
| `ZED_COMPILE_JOBS` | `zed-driver`, `zed-ds`, `zed/selfhost/ds/par_exec` | Worker parallelism for deterministic `jobs=1 == jobs=N` SHA-256 identical compilation (clamped to `[1, 256]`; falls back to `ZED_CODEGEN_THREADS`, then host core count). |
| `ZED_PROFILE_PHASES` | `zed-ds`, `zed/selfhost/ds/par_exec` | Set to `1` for zero-overhead opt-in `[zed-prof]` per-phase wall-time and current/peak RSS telemetry on `stderr`. |
| `ZED_SIM_TRACE` | `zedc sim`, `zed/selfhost/rt/vopr_sim` | Compact hexadecimal 4,096-event `FaultMask` printed by `zedc sim --shrink` for exact 1-minimal failure replay (`ZED_SIM_TRACE=<hex> zedc sim --seed <S>`). |
| `ZED_BENCH_REQUIRE_PMU` | `zedc bench`, `zed-benchkit` | Set to `1` to fail closed if Linux hardware PMU retired-instruction counters are unavailable or multiplexed. |
| `ZED_RT_ASSERT_UNIQUE` | `zed-codegen`, `zed-rt` | Set to `1` to enable poisoned-heap runtime assertions verifying `rc == 1` at every UMP `Unique`-certified operation. |
| `ZED_THREADS` / `ZED_RT_WORKERS` | `zed-rt` | Override worker thread count (`1` skips pool spawn and runs serial fast path). |
| `ZED_CACHE_DIR` | `zed-driver` | Root directory for the global bounded-LRU content-addressed `.zedi` build cache (defaults to `$XDG_CACHE_HOME/zed`). |
| `ZED_VERDICT_CACHE_DIR` | `zedc test`, `zedc doc` | Default directory for cached pure test/doc verdicts (overridden by `--cache-dir`). |
| `ZED_LIBZED_DIR` | `zed-driver`, `lib_tier_resolver.zed` | Explicit path override for the 3-tier `libzed` hierarchy `<prefix>/lib[64]/libzed/{src/,zir/,libzed.{so,dylib,dll,wasm},.zed_meta}` (`T0(src) < T1(zir) < T2(lib, .zed_meta)`; link priority Tier-3 native -> Tier-2 `.zir` -> Tier-1 `.zed` source; NEVER `bin/lib`). |
| `ZED_DNS_HOSTS_FILE` / `ZED_DNS_RESOLV_CONF` / `ZED_DNS_PORT` / `ZED_DNS_TIMEOUT_MS` | `rt_os.os_net_dns` | Hermetic test overrides for pure-Zed RFC 1035 DNS resolution (zero `libc` `getaddrinfo`; `/etc/hosts`, `/etc/resolv.conf`, UDP/TCP port, and timeout ms). |
| `ZED_WORKSPACE_ROOT` | `zed-codegen` | Explicit workspace root override used during native AOT linking and runtime archive resolution. |
| `ZED_RT_ARCHIVE` | `zed-codegen` | Explicit path to a prebuilt `libzed_aot_rt.a` static runtime archive. |
| `ZED_AOT_RT_CACHE_DIR` | `zed-codegen` | Directory for cached AOT runtime archives (`libzed_aot_rt.a`). |
| `ZED_AOT_RT_LOW_MEM` | `zed-codegen` | Force low-memory AOT runtime archive compilation mode (`1`/`true`). |
| `ZED_PURE_ZED_ROOT` | `zed-driver` | Explicit repo root override containing `zed/selfhost/stage1_driver/main.zed` and `zed/backend/x64_full/elf64.zed` for `--backend pure-zed`. |
| `ZED_PURE_ZED_BACKEND_BIN` | `zed-driver` | Explicit path to a prebuilt pure-Zed backend executable. |
| `ZED_PURE_ZED_ALLOW_CWD_ROOT` | `zed-driver` | Set to `1` to allow discovering the pure-Zed backend root from the current working directory. |
| `ZED_PURE_ZED_CACHE_DIR` | `zed-driver` | Cache directory for `--backend pure-zed` artifacts. |
| `ZED_PURE_RT_ARCHIVE` | `zedc`, `zedc-cross` | Explicit path override to the Zero-C-Shim pure-Zed runtime archive (`libzed_rt_pure.a`, paired with sibling `zed_start.o`). |
| `ZED_CUDA_ARCH` | `zed-codegen` | Override CUDA SM target architecture for `--target gpu --gpu-backend cuda` (default: `sm_86`). |
| `ZED_FFI_LIB_PATH` | `zed-rt` | Additional search path for `@foreign` shared libraries. |
| `ZED_FFI_ISOLATE_WORKER_EXE` | `zed-rt` | Override worker executable path for `isolate: true` sandboxed `@foreign` FFI calls. |
| `SOURCE_DATE_EPOCH` | Hermetic builds | Unix timestamp (e.g. `0`) pinning deterministic timestamps during reproducible bootstrap builds. |
---

## 9. Common CLI Examples

```sh
# Format and verify a Zed source file in canonical DotAssign style (<= 110 cols)
zedc fmt app.zed
zedc --format --check app.zed

# Strict type/refinement/domain check with warnings denied and JSON diagnostics
zedc check app.zed --deny-warnings --dot-assign --json

# Build a stripped standalone native ELF (< 1 MB) via fast pure-Zed compilation and audit it
zedc build app.zed -o app --backend pure-zed --strip --opt release --deny-warnings --dot-assign
zedc check-exe ./app app.zed --dot-assign --json

# Zero-LLVM / zero-Cargo / zero-C++ / zero-Xcode native cross-compilation via `zedc-cross` (`ZABI v1` dynlibs)
zedc-cross --list-backends
zedc-cross build --target aarch64-macos --strip --no-dwarf app.zed -o app-macos
zedc-cross build --target x86_64-windows --strip --no-dwarf app.zed -o app.exe
zedc-cross build --target riscv64-linux --strip --no-dwarf app.zed -o app-rv64
zedc-cross build --target wasm32-wasi --wasi app.zed -o app.wasm

# Direct pure-Zed ZIR -> Xilinx Kintex-7 FPGA .bit bitstream (+ FASM / SystemVerilog)
zedc-cross build --target=kintex7 --part=xc7k70t --emit=bit design.zed -o design.bit
zedc-cross build --target=kintex7 --part=xc7k70t --emit=fasm design.zed -o design.fasm
zedc-cross build --target=kintex7 --part=xc7k70t --emit=sv design.zed -o design.sv

# Run inline tests, mutation testing, and Core-0 hardware-PMU 1x -> 8x benchmarks
zedc test app.zed --mutate --max-mutants 64 --dot-assign --json
zedc bench app.zed --require-pmu --size 64 --runs 5 --dot-assign --json

# Verify ZedDoc cross-links and executable documentation fences
zedc doc app.zed --test --document-private --strict-links --dot-assign

# Query typed holes, extract compiler-verified specs, auto-configure AI agents, and run MCP
zedc query app.zed --holes --dot-assign --json
zedc spec app.zed --dot-assign --json
zedc mcp install --dry-run
zedc mcp install
zedc mcp --root .

# Run VOPR fault-injection simulation, Quartz critical-path profiling, and OptFallback audit
zedc sim app.zed --jobs 4 --seeds 64 --shrink --faults all --json
zedc profile app.zed --chrome-trace trace.json --json
zedc opt-audit --max-fallbacks 0 --strict --json
```

---

## 10. All 16 Package Distribution Channels, 3-Tier `libzed`, Declarative `@cli`, & Cross-Compilation Platforms

### 3-Tier `libzed` Distribution & `libzed` vs. `libzed-framework` Architecture

Every release channel installs the Tier-1 platform standard library **`libzed`** alongside the 4 binaries as a strictly monotonic 3-tier tree (`<prefix>/lib/libzed/`, or `<prefix>/lib64/libzed/` on RPM; **NEVER** `bin/lib`):

- **Layout & Monotonic Timestamps (`scripts/package_libzed_3tier.sh {stage|stamp|verify}`):** `src/` (Tier-1 `.zed` sources, `T0`), `zir/` (Tier-2 pre-compiled `.zir` IR, `T1`), `libzed.{so,dylib,dll,wasm}` (Tier-3 pre-compiled native/WASI library, `T2`), and `.zed_meta` (`libzed.meta/v1` manifest & receipt, `T2`), enforcing `T0(src) < T1(zir) < T2(lib, .zed_meta)`.
- **Link Resolution Priority (`lib_tier_resolver.zed`):** Tier-3 native library (`libzed.*`) -> Tier-2 `.zir` -> Tier-1 `.zed` source.
- **Zero-Source `.zed_meta` Metadata (`ZMET`):** Embedded binary `.zed_meta` sections carry full type signatures, taint labels, 3-state blocking effects, units/facets, `mustConsume`/`onAbort` refs, and docstrings — enabling zero-source compiler, linker, LSP, and MCP operation, while automatically upgrading to source-level go-to-definition when `src/` is installed.
- **Platform Core vs. Domain Frameworks:** **`libzed`** (`ZedPL/libzed`, shipped with the compiler) provides the lean platform core (including live multi-OS sockets `PortCaps = [#net]` across Linux/macOS/Windows/WASI Preview 2 and pure-Zed RFC 1035 DNS `os_net_dns`, colorless implicit blocking / `may_block` M:N parking, and Perceus single-RC elision + cross-function producer-consumer fusion); **`libzed-framework`** (`ZedPL/libzed-framework`, `0` upward edges) provides domain frameworks such as `zedqlite` (`with store(zedqlite(...))`, linear `mustConsume`/`onAbort`, SQLi `taint(#clean)`/`@sanitizer`), ML, `dataframe`, `tensor`, and dataviz (`charting`).
- **Declarative `@opt` / `@positional` & `@cli` `main` Parsing:** Executable programs attach `@opt(...)` and `@positional` (or postfix `with opt(...)` / `with positional(...)`) directly to `struct Opts` fields and mark `main(m: MainArgs, opts: Opts) -> int` with `@cli(prog:, summary:)`, automatically inferring `takesArg` from non-`bool` types, defaults from `= expr`, and `required` from missing defaults, validating `requiredIf: [Opts.<field>::ref]` strictly against `Opts` fields, and supporting short (`-n`), long (`--name`), stacked short (`-cstn`, `<= 1` trailing arg-taking switch), typed parsing (`int`, `int[lo..=hi]`, `f64`, `bool`, `char`, `Utf8String`, ISO 8601 `IsoDate`), reserved `-h`/`--help`, and `<= 1` `@positional` `[Utf8String]` collector field.

### Distribution Channels & Cross-Compilation Targets

The **`zedpl`** release ships **four genuinely separate standalone `main` binaries** — host-only static **`zedc`** (`host_main.zed`, plus `zedc.wasm` compiling unconditionally to WASM32 with only a `wasi` mode flag), **`zedc-cross`** (`cross_main.zed` + portable **`zedc-cross.wasm`** + `libzed_{be,os}_*.wasm`, loading **`12` orthogonal `ZABI v1` plugins** — `8` `libzed_be_{x64,arm64,riscv64,wasm,kintex7,ptx,spirv,mcu}` × `4` `libzed_os_{linux,macos,windows,wasi}` — from `<prefix>/lib[64]/zed/backends/`, NEVER `bin/lib`, zero `LD_LIBRARY_PATH`), standalone REPL/interpreter **`zedi`** (`zedi_main.zed`), and standalone shell **`zedsh`** (`zedsh_main.zed`), all bundling the **Zero-C-Shim pure-Zed runtime** (`lib/zed/rt/libzed_rt_pure.a` + CRT-free `lib/zed/rt/zed_start.o`, zero C shims, zero `libc`) — shipping signed binaries across **7 distribution targets** (`x86_64-linux`, `aarch64-linux`, `x86_64-macos`, `aarch64-macos`, `x86_64-windows`, `aarch64-windows`, `wasm32-wasi`) — plus out-of-the-box cross-compilation to `riscv64-linux`, `wasm32-standalone`, CUDA/SPIR-V GPUs, embedded MCUs, and Xilinx Kintex-7 FPGAs (`--target=kintex7 --part=xc7k70t --emit=bit|fasm|sv`) — across all **16 automated distribution channels** (see [`INSTALL.md`](../INSTALL.md) and [`docs/RELEASE_DISTRIBUTION_SETUP.md`](./RELEASE_DISTRIBUTION_SETUP.md)):

1. **GitHub Releases & SLSA Build Provenance** (`.tar.xz`/`.zip`, `.deb`, `.rpm`, `.pkg.tar.zst`, `zedc-wasm32-wasi.wasm`, `zedc-cross-wasm32-wasi.wasm`, `libzed_{be,os}_*.wasm`, `SHA256SUMS.txt`), plus **Nix Flakes** (`github:ZedPL/zedc`)
2. **Docker / GHCR Multi-Arch OCI Image** (`ghcr.io/zedpl/zedpl`)
3. **Homebrew** (`brew install zedpl/tap/zedpl`)
4. **Scoop** (`ZedPL/scoop-bucket`)
5. **Universal One-Line Installers on `zedpl.org`** (`install.sh` / `install.ps1`)
6. **GitHub Actions** (`ZedPL/setup-zed`)
7. **`mise` / `asdf`** (`packaging/mise-asdf/`)
8. **WinGet** (`ZedPL.Zed`)
9. **Omarchy & Arch Linux (`zedpl-bin`):** CI publishes prebuilt `.pkg.tar.zst` packages (`x86_64` and `aarch64`) to GitHub Releases (install with `sudo pacman -U`), updates the `pacman` repo on `ZedPL/zedpl.github.io`, and emits an `omacom/omarchy-pkgs`-compatible `PKGBUILD`, `zedpl-bin.install`, and `.omarchy/package.json` recipe (providing `zedpl`, `zedc`, `zedi`, and `zedsh`). *(Channel 9b — Arch Linux AUR `zedpl-bin` is deferred while AUR new-account sign-ups remain closed; the release job auto-skips until `AUR_SSH_PRIVATE_KEY` is configured.)*
10. **Fedora / RHEL / EPEL COPR** (`zedpl/zedpl`) + Debian/Ubuntu `.deb` / `.rpm`
11. **npm** (`@zedpl/cli` + 6 platform packages)
12. **PyPI** (`zedpl` native wheels for `uv` / `pipx` / `pip`, Linux `manylinux_2_34`)
13. **Chocolatey** (`zedpl`)
14. **VS Code Marketplace** (`zedpl.zed-language-server`)
15. **Open VSX Registry** (`zedpl/zed-language-server`)
16. **`zedpl.org` Live Compiler-Backed Browser Playground WASM & `libzed` HTML API Docs** (`zedpl.org/api/`)
