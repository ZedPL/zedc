# Zed `v0.9.1` Release Notes (`zedpl`)

Zed `v0.9.1` is the first pure self-hosted **`zedc-Zed`** multi-platform release of the **four-standalone-binary `zedpl` toolchain** — **`zedc`** (`host_main.zed`, self-contained **host-only static** compiler / LSP / MCP / formatter / doc generator with its own host-only CLI option set), **`zedc-cross`** (`cross_main.zed`, multi-target **dynlib cross-compiler** owning `--target`/`--list-backends`/`--backend-dir`/`--part`/`--emit` and dynamically loading orthogonal **`ZABI v1`** `libzed_be_<isa>` × `libzed_os_<os>` libraries with **zero `LD_LIBRARY_PATH`**), **`zedi`** (`zedi_main.zed`, standalone *"Jedi"* interpreter/JIT/REPL), and **`zedsh`** (`zedsh_main.zed`, standalone shell), plus WebAssembly artifacts (**`zedc.wasm`** + **`zedc-cross.wasm`** + **`libzed_{be,os}_*.wasm`**) — shipping together with the lockstep `v0.9.1` VS Code extension (`zedpl.zed-language-server`) across **7 targets** and **16 distribution channels** with **zero Rust toolchain dependency** (`s3 == s4` hermetic self-hosting fixpoint).

- **Website, Playground & API Docs:** <https://zedpl.org/> & <https://zedpl.org/api/>
- **Compiler Repository:** <https://github.com/ZedPL/zedc>
- **Standard Library (`libzed`):** <https://github.com/ZedPL/libzed>
- **Benchmarks:** <https://github.com/ZedPL/zed-benchmarks>
- **Bootstrapping Guide:** [`docs/BOOTSTRAPPING.md`](BOOTSTRAPPING.md)
- **CLI Reference:** [`docs/CLI_REFERENCE.md`](CLI_REFERENCE.md)

---

## 1. Distribution Artifacts (7 Targets, 16 Channels, Signed & Verified)

Every release artifact is built from the pinned `v0.9.0` bootstrap seed with SHA-256 verification before execution, verified via hermetic pure-Zed `s3 == s4` fixpoint, code-signed (Apple Developer ID + notarization on macOS; Azure Artifact Signing + timestamp on Windows x64 and ARM64), and validated across native targets, `qemu-riscv64`, and `wasmtime` before publishing:

| # | Target | Artifacts | Format & Signing |
| --- | --- | --- | --- |
| 1 | `x86_64-linux` | `zedc-x86_64-linux`, `zedc-cross-x86_64-linux`, `lib/zed/backends/libzed_{be,os}_*.so` | ELF64 (SysV AMD64) + `.tar.xz`, `.deb`, `.rpm`, `.pkg.tar.zst`, npm, PyPI (`manylinux_2_34`) |
| 2 | `aarch64-linux` | `zedc-aarch64-linux`, `zedc-cross-aarch64-linux`, `lib/zed/backends/libzed_{be,os}_*.so` | ELF64 (AAPCS64 Linux) + `.tar.xz`, `.deb`, `.rpm`, `.pkg.tar.zst`, npm, PyPI (`manylinux_2_34`) |
| 3 | `x86_64-macos` | `zedc-x86_64-macos`, `zedc-cross-x86_64-macos`, `lib/zed/backends/libzed_{be,os}_*.dylib` | Mach-O 64 (SysV AMD64) — Apple Developer ID signed & notarized (`zedc`, `zedc-cross`, & all `.dylib`s) |
| 4 | `aarch64-macos` | `zedc-aarch64-macos`, `zedc-cross-aarch64-macos`, `lib/zed/backends/libzed_{be,os}_*.dylib` | Mach-O 64 (Apple ARM64) — Apple Developer ID signed & notarized (`zedc`, `zedc-cross`, & all `.dylib`s) |
| 5 | `x86_64-windows` | `zedc-x86_64-windows.exe`, `zedc-cross-x86_64-windows.exe`, `lib/zed/backends/libzed_{be,os}_*.dll` | PE32+ (Win64 x64) — Azure Artifact Signed & timestamped (`*.exe` & `*.dll`) |
| 6 | `aarch64-windows` | `zedc-aarch64-windows.exe`, `zedc-cross-aarch64-windows.exe`, `lib/zed/backends/libzed_{be,os}_*.dll` | PE32+ (Windows ARM64) — Azure Artifact Signed & timestamped (`*.exe` & `*.dll`) |
| 7 | `wasm32-wasi` | `zedc-wasm32-wasi.wasm` (`zedc.wasm`), `zedc-cross-wasm32-wasi.wasm` (`zedc-cross.wasm`), `zedpl-v0.9.1-wasm32-wasi.tar.xz` (`libzed_{be,os}_*.wasm`) | Wasm32 / WASI Preview 1 (`wasi_snapshot_preview1`) — `wasm-validate` & `wasmtime` verified |
| — | Checksums | `SHA256SUMS.txt` | Deterministic SHA-256 manifest + SLSA build provenance |

### Quick Install & Verification

```bash
# macOS / Linux universal installer (installs bin/{zedc,zedc-cross,zedi,zedsh} + ~/.local/lib/zed/backends/)
curl -fsSL https://zedpl.org/install.sh | sh

# Homebrew (macOS & Linux)
brew install zedpl/tap/zedpl

# Verify checksums, all four standalone binaries (zero LD_LIBRARY_PATH), and WASM modules
sha256sum -c SHA256SUMS.txt
zedc --version && zedc-cross --version && zedi --version && zedsh --version
wasm-validate zedc-wasm32-wasi.wasm zedc-cross-wasm32-wasi.wasm
wasmtime run zedc-wasm32-wasi.wasm version && wasmtime run zedc-cross-wasm32-wasi.wasm version
```

---

## 2. Release Highlights in `v0.9.1`

### Four Standalone `main` Binaries (`zedc`, `zedc-cross`, `zedi`, `zedsh`) & `ZABI v1` Dynamic Backends
- **`zedc` (`host_main.zed`, Self-Contained Host-Only Static Binary):** Fast, standalone host-target compiler/LSP/MCP/formatter/doc generator with **zero runtime shared-library dependencies**, zero foreign backends, its own host-only CLI option set (no `--target`, `--backend-dir`, or `--list-backends` flags), hermetic pure-Zed `s3 == s4` fixpoint verification, and the bundled **Zero-C-Shim pure-Zed runtime** (`lib/zed/rt/libzed_rt_pure.a` + CRT-free `lib/zed/rt/zed_start.o`, zero C shims).
- **`zedi` (`zedi_main.zed`) & `zedsh` (`zedsh_main.zed`):** Genuinely separate standalone REPL/interpreter and shell binaries, each defining its own minimal CLI option set and tree-shaken to exclude compiler backends, LSP, and MCP (zero `ln -sf zedc` symlinks across all 16 packaging channels).
- **`zedc-cross` (`cross_main.zed`, Orthogonal `libzed_be_*` × `libzed_os_*` `ZABI v1` Cross-Compiler):** Dynamically loads **`12` orthogonal `ZABI v1` plugins** — `8` ISA backends (`libzed_be_{x64,arm64,riscv64,wasm,kintex7,ptx,spirv,mcu}`) and `4` OS-intrinsic layers (`libzed_os_{linux,macos,windows,wasi}`) — covering `16` valid target combinations (bare-metal MCU, Kintex-7 FPGA, GPU PTX/SPIR-V, and standalone Wasm targets run under OS mode `#none` with zero OS plugin).
- **Zero `LD_LIBRARY_PATH` & Exact Non-`bin/lib` Backend Search Paths Across All 16 Channels:** `zed/selfhost/zedc_full/os_dynlib.zed` resolves backends from its own executable path (`/proc/self/exe`, `_NSGetExecutablePath`, `GetModuleFileNameW`) in strict priority order — `--backend-dir`, `$ZED_BACKEND_DIR`, `<prefix>/lib64/zed/backends` (e.g., `/usr/lib64/zed/backends/` on Fedora/RHEL COPR), `<prefix>/lib/zed/backends` (e.g., `~/.local/lib/zed/backends/`, `/usr/lib/zed/backends/`, `/usr/local/lib/zed/backends/`), and `<exe_dir>/backends` — stripping any trailing `/bin` component so packages and installers **never** create `bin/lib/`.
- **`ZABI v1` Binary Safety & Formal Verification (`zed/lib/dynlib/` + 6 Lean 4 `--trust=0` Proofs):**
  - 80-byte fail-closed `ZabiHeaderV1` + canonical SHA-256 / BLAKE3 structural type-signature hashing (`zabi_header_v1.zed`, `zabi_type_hash_canon.zed`).
  - Strict default-hidden OS symbol visibility (`zabi_visibility_export.zed`): only explicit `@export("c", ...)` entrypoints enter `.dynsym` / PE Export Directory.
  - Single host-owned `ZedRtContextV1` Perceus RC & allocator handshake (`__zed_zabi_v1_init`, `__zed_zabi_v1_manifest` via pure-Zed `libzed_rt_pure.a` and `zabi_rt_context_bridge.zed`) preserving exact cross-dylib RC conservation and zero-leak execution.
  - Strict W^X `.zed_got` indirect call-slot thunks (`x86_64` RIP-relative + CET `endbr64`, `ARM64` 16 KiB Apple Silicon `ADRP`/`LDR`/`BLR` + `BTI c`, `RV64` `AUIPC`/`LD`/`JALR`) locked read-only via monotonic `PROT_NONE -> PROT_RW -> PROT_RO` Zed-RELRO (`s1_mprotect_ro`), paired with pure-Zed `ELF64 ET_DYN`, `Mach-O MH_DYLIB`, and `PE32+ IMAGE_FILE_DLL` emitters.
- **Standalone WebAssembly (`wasm32-wasi`) Release Bundle:** Ships **`zedc.wasm`** (`zedc-wasm32-wasi.wasm`, compiling unconditionally to WASM32 with only a `wasi` mode flag), **`zedc-cross.wasm`** (`zedc-cross-wasm32-wasi.wasm`), and **`libzed_{be,os}_*.wasm`** inside `zedpl-v0.9.1-wasm32-wasi.tar.xz` (`bin/zedc.wasm`, `bin/zedc-cross.wasm`, `lib/zed/backends/libzed_{be,os}_*.wasm`), all verified via `wasm-validate` and `wasmtime`.

### Full Audit Closure, 100% Pure-Zed Test Discovery & Hermetic Bootstrap
- **Complete Audit Closure:** Closed `10/10` `CLAUDE_AUDIT` Top-10 findings (soundness, range/taint/failure-atom checking, strict zero-leak runtime parity, fail-closed `zedc proof --audit`, multi-file `fmt --check`, `zedc run` dispatch, and MCP optimistic-lock editing) and `64/64` `CODEX_AUDIT` findings (immutable seed SHA-256 verification before execution, `O(n)` / overflow-safe runtime windows with OOM checks, supply-chain SHA-pinned CI workflows on Node 24, and atomic docs-site publishing).
- **100% Pure-Zed Test Discovery:** Fail-closed test discovery across `5,900+` pure-Zed test files (`5,957` discovered test files / `5,997` test & corpus files across `zed/tests`, `zed/selfhost`, `zed/backend`, `zed/lib`, `zed/extended`, and `zed/corpus`) with honest `executed` vs `checked_only` manifest accounting and parallel 4-shard CI execution.
- **Zero-Rust Hermetic Self-Hosting (`s3 == s4`):** Stage 2 → Stage 3 → Stage 4 pure-Zed self-hosting fixpoint verified with `ZED_S1_VERIFY_LIVE_ZERO=1` and zero `-lm` dependency.

### Zero-C-Shim Pure-Zed Runtime (`0` LOC Legacy C Shims, GitHub Issue #18), All-Types Perceus RC-Elision, & Option A Packed Primitives / Hurwitz / `@dense`
- **Bundled `lib/zed/rt/libzed_rt_pure.a` + CRT-Free `lib/zed/rt/zed_start.o` Across All 16 Channels (`0` LOC Legacy C Shims in Production):** Release tarballs, universal installers (`install.sh` / `install.ps1`), Homebrew, Scoop, WinGet, Chocolatey, `.deb`/`.rpm` (`nfpm`), Fedora COPR, Omarchy/Arch packages, Docker/GHCR OCI images, Nix flake, npm platform packages, and PyPI wheels now bundle the pure-Zed Zero-C-Shim runtime archive `lib/zed/rt/libzed_rt_pure.a` and CRT-free startup object `lib/zed/rt/zed_start.o` (`0` LOC legacy C shims in production builds, `0` production C-shim callers, zero `libc` / `-lm` dependency).
- **Live Self-Executable + `PATH` Auto-Resolution:** `zedc build` / `zedc run` resolves its own executable path at runtime via `/proc/self/exe` (Linux), `_NSGetExecutablePath` (macOS), and `GetModuleFileNameW` (Windows) plus `PATH` lookup — enabling zero-config native compilation from a clean machine with no repo checkout and no `ZED_*` environment variables (gated in CI via `test_clean_tarball_smoke.sh --require-bare-path --require-two-binary`).
- **All-Types Perceus RC-Elision, Option A Packed Primitives, 3 Hurwitz Algebras (`complex`/`quat`/`oct`), & Word-Granularity `@dense [T]`:** Generalized stack-local, `Card == 1`, region-borrow, and loop-preheader uniqueness Perceus RC-elision across all carrier types (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`), alongside nested container `cs[c]*.method(...)` `RC == 1` auto swap-out, monomorphized user generics (`Handle(T)`), and `@unboxed` flat structs (`[Vec3]`). Sub-byte primitives (`[bool]`, `[f4]`, `[u1..u7]`, `[i1..i7]`, `[int[0..=255]]`) default to 1-byte flat storage while wider primitives use exact `1`/`2`/`4`/`8`/`16 B` widths (`[f32]` NEON `f32x4` / AVX2 `f32x8` / RVV `e32` / WASM SIMD128 auto-vectorization), all 3 Hurwitz algebras (`[complex(T)]`, `[quat(T)]`, `[oct(T)]` = 64 B cache line for `[oct(f64)]`) pack inline, and opt-in word-granularity `@dense [T]` (`1 <= W <= 63`) packs LSB-first with a `+1` zero guard word for straddling widths, canonical tail-zero bits, and strict raw-byte `@borrowed` FFI (`E_DENSE_ELEM_PTR_BORROW` on typed element pointers).

### Final `v0.9.1` Surface Grammar & Tooling Sync
- **Clean Semicolon & Block-Return Rules:** Trailing `;` after non-bound `if` and `for` statements is now forbidden (`E_SYN_EMPTY_STMT` with automated quick-fix), and redundant trailing record/value return blocks emit a single unified `W_REDUNDANT_BLOCK_RETURN` diagnostic across compiler lint, warnings, and LSP quick-fixes.
- **Mandatory Explicit Loop Field Prefix (`.acc` / `.acc'`):** Inside any `loop` declaring `initial .acc = ...;`, every read (`.acc`, `while .acc < n;`), next-state write (`.acc' = ...;` at top level and inside nested `if`/`match`), and mutating method call (`.acc*.push(v);`) now requires the explicit leading `.` prefix (`E_SYN_UNDOTTED_FIELD_REF`).
- **End-to-End Tooling & Migration Parity:** Updated TextMate grammar (`editors/textmate/`), byte-identical VS Code extension (`zed/tooling/vscode_ext/`), PEG grammar (`zed/grammar/syntax.peg`), LSP quick-fixes, MCP resources/prompts, `zedc skill --full`, and added `scripts/codemod_v091_grammar.py` for automated source migration.

### Direct Pure-Zed ZIR → Kintex-7 `.bit` Hardware Backend
- **Direct Silicon Bitstream Pipeline (`--target=kintex7 --part=xc7k70t`):** Pure-Zed ZIR-to-bitstream lowering supporting arbitrary bit-exact integer widths (`int[lo..=hi]`, `CARRY4`, `DSP48E1`, `BRAM36`/`SRL`), silicon-exact `prjxray-db` `xc7k70t` FAR geometry, `.bit` TLV headers, word-50 Hamming ECC, and UG470 startup sequences.
- **EXDC LUT6 Minimization & Incremental CDCL SAT Verification:** External don't-care (EXDC) LUT6 truth-table minimization (`kintex7_exdc_kcut_synth.zed`, `bool_dontcare_lut6.zed`) coupled with bounded-conflict incremental CDCL SAT sweeping, CLB packing, and miter formal equivalence checking (`kintex7_sat_sweep.zed`, `kintex7_miter_fec.zed`, `kintex7_sat_clb_pack.zed`).
- **Cycle-Accurate Verification & Inspection Outputs:** Pure-Zed `.bit` cycle emulator/verifier (`k7_bitstream_verifier.zed`), `prjxray` / `fasm2bels` / `verilator` verification harness support, and optional `--emit=fasm` and `--emit=sv` inspection emitters.

### Interactive 46-Harness MCP TUI, `zedi` Editor & Futamura-Unified REPL
- **46-Harness `zedc mcp install` TUI:** Interactive checkbox terminal UI covering all 46 supported AI coding agent harnesses across Linux, macOS, and Windows with non-destructive, idempotent JSON, JSONC, TOML, and YAML configuration merges and optimistic-lock MCP patch editing.
- **`zedi` Multi-Line Editor & Futamura-Unified REPL Semantics:** Syntax-highlighted auto-indent multi-line editor in `zedi`, backed by REPL evaluation unified with compiler semantics (`reduce`, trailing `;`, expressions, pattern matching, and loop state updates).

### Wasm32/WASI, Real Compiler-Backed Browser Playground & `libzed` API Docs
- **Wasm32/WASI & Standalone Wasm Hardening:** Fixed `funcref` closures, bit-63 safe 64-bit shifts, checked integer overflow traps and BigInt promotion, IEEE-754 `-0.0`/NaN total-order parity, exact `Utf8String(f64)`, `SeqConcat`, `RangeContains`, 16-class freelist RC reclamation, WASI ports (`fd_read`, `clock_time_get`, `environ`), and SIMD128 + `return_call` TCO passes (verified against native x86-64 under `wasmtime`).
- **Real Pure-Zed Browser Playground WASM ABI:** Replaced echo stubs in `docs/site/wasm/playground_main.zed` with the real pure-Zed compiler-backed WASM ABI (`playground_compiler_bridge.zed`, `playground_eval*.zed`, `playground_inspect.zed`).
- **`libzed` HTML API Documentation on `zedpl.org/api/`:** Automated pure-Zed HTML API site generation covering `libzed` (`535`-module standard library ecosystem) and Zed prelude/stdlib with LSP-parity `[symbol]` hyperlinks, strict CSP compliance, and atomic staged deployment.

### Compile-Speed Optimization, Sub-C Native Backends, Formal Proofs, Benchmarks, Stdlib & Self-Fuzzing
- **Compile-Speed & Incremental Cache:** Eliminated quadratic compile-time hotspots across analysis caching, IV strength reduction, integer-range loop analysis, BigInt elimination, and RC coalescing (`O(N)` passes), paired with incremental per-function caching (`s1_incr_cache`).
- **Sub-C Native Backends (`x64_full`, ARM64, RV64GCV):** Wired FMA3/AVX2 vectorization, loop scalarization/unrolling, CMOV/SIB/LEA peepholes, spill bypass, and hot-cold splitting into `x64_full`, alongside ARM64 NEON/CSEL/LDP-STP passes and RV64GCV register-allocation and PC-relative branch fixes.
- **Formal Proofs (`1,085+` Locked Top-Level Lean 4 Modules / `1,260+` `.lean` Files):** Expanded machine-checked zero-trust proofs to `1,085` locked top-level modules (`1,268` `.lean` files total, `2,241` axiom-guarded core theorems in `verify/lean/ZedVerify.lean`) verified under `lean --trust=0` with an external `.olean` axiom auditor and `leanchecker`.
- **Benchmarks (`660+` C99-vs-Zed Pairs):** Expanded bit-exact C99-vs-Zed hardware-PMU benchmark coverage to `722` C99 reference pairs (`scripts/bench_c_vs_zed_pmu.sh`) with retired-instruction, cycle, and heap-allocation parity gating.
- **`zedqlite` SQLite 3 Port, Stdlib Strict Parsers, & Unified Bootstrapped Self-Fuzzing:** Added the pure-Zed `zedqlite` direct SQLite 3 port in [`ZedPL/libzed`](https://github.com/ZedPL/libzed), added fail-closed pure-Zed number/boolean parsers (`parse_int`, `parse_pos_int`, `parse_hex`, `parse_f64`, `parse_bool` in `zed/lib/text/parse_num*.zed`), expanded coreutils and `@cryptosafe` RFC vector suites, and added deterministic multi-shard local and Colab bootstrapped self-fuzzing harnesses (`scripts/run_bootstrapped_self_fuzz.sh`, `scripts/run_colab_self_fuzz.py`) with bounded `ddmin` reproducer minimization.
