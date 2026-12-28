# Changelog

All notable changes to the **Zed** compiler, runtime, standard libraries, and toolchain (`zedpl`) are documented in this file.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.9.1] - Unreleased

See [`docs/RELEASE_NOTES_v0.9.1.md`](docs/RELEASE_NOTES_v0.9.1.md) for full artifact tables and verification commands.

### Added
- **Zero-C-Shim Pure-Zed Runtime (`0` LOC legacy C shims in production):** Default `--zero-c-shim` pure-Zed runtime archive (`lib/zed/rt/libzed_rt_pure.a`) plus CRT-free startup object (`lib/zed/rt/zed_start.o`) compiled directly from `zed/prelude/{rt_kernel,rt_kernel_ext,rt_core,rt_os}/` with zero legacy C shims, zero `libc` / `-lm` dependency, and `0` production C-shim callers across CI, release, and all 16 distribution channels (including live self-executable `/proc/self/exe` / `_NSGetExecutablePath` / `GetModuleFileNameW` and `PATH` resolution).
- **Four Standalone Tree-Shaken Binaries + `12` Orthogonal `ZABI v1` Plugins:** Ships four genuinely separate `main` executables — host-only static **`zedc`** (`host_main.zed`), dynamic cross-compiler **`zedc-cross`** (`cross_main.zed`), standalone interpreter/JIT/REPL **`zedi`** (`zedi_main.zed`), and standalone shell **`zedsh`** (`zedsh_main.zed`) — alongside portable WebAssembly (`zedc.wasm`, `zedc-cross.wasm`, `libzed_{be,os}_*.wasm`) and **`12` orthogonal `ZABI v1` plugins** (`8` ISA backends `libzed_be_{x64,arm64,riscv64,wasm,kintex7,ptx,spirv,mcu}` + `4` OS layers `libzed_os_{linux,macos,windows,wasi}`, with bare-metal MCU/FPGA/GPU/standalone Wasm requiring zero OS plugin under `os = #none`), loaded automatically from `<prefix>/lib[64]/zed/backends/` (never `bin/lib/`, zero `LD_LIBRARY_PATH`), with default-hidden `@export("c")` symbol isolation, shared `ZedRtContextV1` Perceus RC conservation, W^X `.zed_got` + Zed-RELRO locking, and 6 zero-trust Lean 4 proofs.
- **Direct ZIR-to-Kintex-7 FPGA Bitstream Backend (`--target=kintex7 --part=xc7k70t`):** Pure-Zed ZIR-to-silicon `.bit` compilation (`zed/backend/fpga_kintex7/`) with bit-exact `int[lo..=hi]` hardware width synthesis (`CARRY4`, `DSP48E1`, `BRAM36`/`SRL`), external don't-care (EXDC) LUT6 truth-table minimization, bounded-conflict incremental CDCL SAT sweeping / CLB packing / miter formal equivalence checking, silicon-exact `prjxray-db` `xc7k70t` FAR geometry with TLV headers, word-50 Hamming ECC, and UG470 startup sequences, a pure-Zed cycle-accurate `.bit` verifier, and `--emit=bit|fasm|sv` outputs.
- **All-Types Perceus RC-Elision, Option A Packed Primitives, Hurwitz Algebras, & Word-Granularity `@dense [T]`:** Generalized Perceus stack-local / `Card == 1` / borrow / loop-preheader uniqueness RC-elision across all carrier types (zero-leak audited under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`), Option A 1-byte sub-byte & exact `1/2/4/8/16 B` packed primitives (`[f32]` auto-vectorized to NEON `f32x4`, AVX2 `f32x8`, RVV `e32`, and WASM SIMD128 `f32x4`), inline-packed Hurwitz division algebras (`[complex(T)]`, `[quat(T)]`, `[oct(T)]`), opt-in word-granularity `@dense [T]` bit-packed arrays (`1 <= W <= 63`, LSB-first with `+1` zero guard word, canonical tail-zero bits, and strict raw-byte `@borrowed` FFI), nested container `cs[c]*.method(...)` `RC == 1` auto swap-out, monomorphized user generics (`Handle(T)`), and `@unboxed` flat value structs (`[Vec3]`).
- **`zedqlite` Direct SQLite 3 Port in `libzed`:** Added pure-Zed `zedqlite` direct SQLite 3 database engine port in [`ZedPL/libzed`](https://github.com/ZedPL/libzed) alongside expanded pure-Zed numeric parsers (`parse_int`, `parse_pos_int`, `parse_hex`, `parse_f64`, `parse_bool`) and HTML API docs at `zedpl.org/api/`.
- **Automated Grammar Migration & Interactive 46-Harness MCP TUI:** Added `scripts/codemod_v091_grammar.py` for lexical/scope-aware `.acc`/`;` source migration, real compiler-backed browser playground WASM (`docs/site/wasm/zed_playground.wasm`), and an interactive 46-harness `zedc mcp install` terminal UI.

### Changed
- **Final `.acc` / `;` Surface Grammar Flip:** Made leading `.` mandatory on all reads (`.acc`), next-state writes (`.acc' = ...`), and mutating calls (`.acc*.method(...)`) of `initial .acc` loop fields (`E_SYN_UNDOTTED_FIELD_REF`); forbade trailing `;` after non-bound braced `if`/`for` statements and stray empty `;` (`E_SYN_EMPTY_STMT`) while keeping `;` mandatory on bound expressions (`x = if ...;`, `ys = for ...;`); unified redundant block/record return diagnostics into `W_REDUNDANT_BLOCK_RETURN`; and synchronized PEG grammars, TextMate/VS Code grammars, LSP quick-fixes, and MCP authoring prompts.
- **Zero-Rust Hermetic Self-Hosting & Compile-Speed Passes:** Removed the Rust toolchain dependency from builds (`s3 == s4` hermetic pure-Zed fixpoint), eliminated quadratic middle-end hotspots, added incremental per-function caching (`s1_incr_cache`), expanded `x64_full` / ARM64 / RV64GCV / Wasm32 optimizations, and grew zero-trust Lean 4 proofs to `1,085+` locked top-level modules (`1,260+` `.lean` files, `2,241` axiom-guarded core theorems in `verify/lean/ZedVerify.lean`).

### Fixed
- **`CLAUDE_AUDIT` & `CODEX_AUDIT` Closure:** Resolved `CLAUDE_AUDIT` and `CODEX_AUDIT` soundness, backend, runtime, tooling, Lean-audit, and packaging findings — including register spill/codegen correctness, range/taint/`@cryptosafe`/units/AD/failure-atom static checks, nested container and cross-dylib Perceus zero-leak parity (`live_objects() == 0`), fail-closed `zedc proof --audit` / `--kernel-gate`, `O(n)` overflow-safe runtime buffers with OOM checks, fail-closed pure-Zed test discovery (`0` unaccounted tests), SHA-pinned Node 24 CI workflows, bootstrap seed SHA-256 verification before execution, and atomic `zedpl.org` docs/playground publishing.

## [0.9.0]

See [`docs/RELEASE_NOTES_v0.9.0.md`](docs/RELEASE_NOTES_v0.9.0.md).

- First public beta multi-platform release of `zedc`, `zedi`, and `zedsh` across 7 signed targets (`x86_64`/`aarch64` Linux, macOS, Windows, plus `wasm32-wasi`) with lockstep VS Code extension (`zedpl.zed-language-server`), `S0` universal partial evaluation, nanosecond monotonic timer, value-threaded `Random` + NIST SP 800-90B entropy monitor, zero-SDK 7-target linkers, and immutable signed genesis bootstrap seed.

## [0.0.1]

See [`docs/RELEASE_NOTES_v0.0.1.md`](docs/RELEASE_NOTES_v0.0.1.md).

- Initial multi-platform release of the bootstrapped `zedc` / `zedi` / `zedsh` toolchain, value-dependency DAG core, Perceus reference counting, hermetic `stage2 == stage3` fixpoint, Wheeler Diverse Double-Compiling (DDC) verification, and machine-checked Lean 4 soundness models.
