# Zed `v0.9.1` Release Notes (`zedpl`)

Zed `v0.9.1` is the first pure self-hosted **`zedc-Zed`** multi-platform release of the single-binary multicall **`zedpl`** toolchain — **`zedc`** (compiler / LSP / MCP / formatter / doc generator), **`zedi`** (*"Jedi"* — interpreter / JIT / REPL), and **`zedsh`** (shell) — shipping together with the lockstep `v0.9.1` VS Code extension (`zedpl.zed-language-server`) across **7 targets** and **16 distribution channels** with **zero Rust toolchain dependency** (`s3 == s4` hermetic self-hosting fixpoint).

- **Website, Playground & API Docs:** <https://zedpl.org/> & <https://zedpl.org/api/>
- **Compiler Repository:** <https://github.com/ZedPL/zedc>
- **Standard Library (`libzed`):** <https://github.com/ZedPL/libzed>
- **Benchmarks:** <https://github.com/ZedPL/zed-benchmarks>
- **Bootstrapping Guide:** [`docs/BOOTSTRAPPING.md`](BOOTSTRAPPING.md)
- **CLI Reference:** [`docs/CLI_REFERENCE.md`](CLI_REFERENCE.md)

---

## 1. Distribution Artifacts (7 Targets, 16 Channels, Signed & Verified)

Every release artifact is built from the pinned `v0.9.0` bootstrap seed with SHA-256 verification before execution, verified via hermetic pure-Zed `s3 == s4` fixpoint, code-signed (Apple Developer ID + notarization on macOS; Azure Artifact Signing + timestamp on Windows x64 and ARM64), and validated across native targets, `qemu-riscv64`, and `wasmtime` before publishing:

| # | Target | Artifact | Format & Signing |
| --- | --- | --- | --- |
| 1 | `x86_64-linux` | `zedc-x86_64-linux` | ELF64 (SysV AMD64) + `.tar.xz`, `.deb`, `.rpm`, `.pkg.tar.zst`, npm, PyPI (`manylinux_2_34`) |
| 2 | `aarch64-linux` | `zedc-aarch64-linux` | ELF64 (AAPCS64 Linux) + `.tar.xz`, `.deb`, `.rpm`, `.pkg.tar.zst`, npm, PyPI (`manylinux_2_34`) |
| 3 | `x86_64-macos` | `zedc-x86_64-macos` | Mach-O 64 (SysV AMD64) — Apple Developer ID signed & notarized |
| 4 | `aarch64-macos` | `zedc-aarch64-macos` | Mach-O 64 (Apple ARM64) — Apple Developer ID signed & notarized |
| 5 | `x86_64-windows` | `zedc-x86_64-windows.exe` | PE32+ (Win64 x64) — Azure Artifact Signed & timestamped |
| 6 | `aarch64-windows` | `zedc-aarch64-windows.exe` | PE32+ (Windows ARM64) — Azure Artifact Signed & timestamped |
| 7 | `wasm32-wasi` | `zedc-wasm32-wasi.wasm` | Wasm32 / WASI Preview 1 (`wasi_snapshot_preview1`) |
| — | Checksums | `SHA256SUMS.txt` | Deterministic SHA-256 manifest + SLSA build provenance |

### Quick Install & Verification

```bash
# macOS / Linux universal installer
curl -fsSL https://zedpl.org/install.sh | sh

# Homebrew (macOS & Linux)
brew install zedpl/tap/zedpl

# Verify checksums, multicall personas, and standalone native build (Issue #18)
sha256sum -c SHA256SUMS.txt
zedc --version && zedi --version && zedsh --version
wasm-validate zedc-wasm32-wasi.wasm && wasmtime run zedc-wasm32-wasi.wasm version
```

---

## 2. Release Highlights in `v0.9.1`

### Full Audit Closure, 100% Pure-Zed Test Discovery & Hermetic Bootstrap
- **Complete Audit Closure:** Closed `10/10` `CLAUDE_AUDIT` Top-10 findings (soundness, range/taint/failure-atom checking, strict zero-leak runtime parity, fail-closed `zedc proof --audit`, multi-file `fmt --check`, `zedc run` dispatch, and MCP optimistic-lock editing) and `64/64` `CODEX_AUDIT` findings (immutable seed SHA-256 verification before execution, `O(n)` / overflow-safe runtime windows with OOM checks, supply-chain SHA-pinned CI workflows on Node 24, and atomic docs-site publishing).
- **100% Pure-Zed Test Discovery:** Fail-closed test discovery across `5,900+` pure-Zed test files (`5,957` discovered test files / `5,997` test & corpus files across `zed/tests`, `zed/selfhost`, `zed/backend`, `zed/lib`, `zed/extended`, and `zed/corpus`) with honest `executed` vs `checked_only` manifest accounting and parallel 4-shard CI execution.
- **Zero-Rust Hermetic Self-Hosting (`s3 == s4`):** Stage 2 → Stage 3 → Stage 4 pure-Zed self-hosting fixpoint verified with `ZED_S1_VERIFY_LIVE_ZERO=1` and zero `-lm` dependency.

### Self-Contained Runtime Shim Packaging (GitHub Issue #18)
- **Bundled `lib/zed/rt_shim.o` + `share/zed/rt_shim.c` Across All 16 Channels:** Release tarballs, universal installers (`install.sh` / `install.ps1`), Homebrew, Scoop, WinGet, Chocolatey, `.deb`/`.rpm` (`nfpm`), Fedora COPR, Omarchy/Arch packages, Docker/GHCR OCI images, Nix flake, npm platform packages, and PyPI wheels now bundle precompiled `lib/zed/rt_shim.o` alongside fallback `share/zed/rt_shim.c`.
- **Live Self-Executable + `PATH` Auto-Resolution:** `zedc build` / `zedc run` resolves its own executable path at runtime via `/proc/self/exe` (Linux), `_NSGetExecutablePath` (macOS), and `GetModuleFileNameW` (Windows) plus `PATH` lookup — enabling zero-config native compilation from a clean machine with no repo checkout and no `ZED_*` environment variables (gated in CI via `test_clean_tarball_smoke.sh --require-bare-path`).

### Final `v0.9.1` Surface Grammar & Tooling Sync
- **Clean Semicolon & Block-Return Rules:** Trailing `;` after non-bound `if` and `for` statements is now forbidden (`E_SYN_EMPTY_STMT` with automated quick-fix), and redundant trailing record/value return blocks emit a single unified `W_REDUNDANT_BLOCK_RETURN` diagnostic across compiler lint, warnings, and LSP quick-fixes.
- **Mandatory Explicit Loop Field Prefix (`.acc` / `.acc'`):** Inside any `loop` declaring `initial .acc = ...;`, every read (`.acc`, `while .acc < n;`), next-state write (`.acc' = ...;` at top level and inside nested `if`/`match`), and mutating method call (`.acc*.push(v);`) now requires the explicit leading `.` prefix (`E_SYN_UNDOTTED_FIELD_REF`).
- **End-to-End Tooling & Migration Parity:** Updated TextMate grammar (`editors/textmate/`), byte-identical VS Code extension (`zed/tooling/vscode_ext/`), PEG grammar (`zed/grammar/syntax.peg`), LSP quick-fixes, MCP resources/prompts, `zedc skill --full`, and added `scripts/codemod_v091_grammar.py` for automated source migration.

### Direct Pure-Zed ZIR → Kintex-7 `.bit` Hardware Backend
- **Direct Silicon Bitstream Pipeline (`--target=kintex7 --part=xc7k70t`):** Pure-Zed ZIR-to-bitstream lowering supporting arbitrary bit-exact integer widths (`int[lo..=hi]`, `CARRY4`, `DSP48E1`, `BRAM36`/`SRL`), silicon-exact `prjxray-db` `xc7k70t` FAR geometry, `.bit` TLV headers, word-50 Hamming ECC, and UG470 startup sequences.
- **EXDC LUT6 Minimization & Incremental CDCL SAT Verification:** External don't-care (EXDC) LUT6 truth-table minimization (`kintex7_exdc_kcut_synth.zed`, `bool_dontcare_lut6.zed`) coupled with bounded-conflict incremental CDCL SAT sweeping, CLB packing, and miter formal equivalence checking (`kintex7_sat_sweep.zed`, `kintex7_miter_fec.zed`, `kintex7_sat_clb_pack.zed`).
- **Cycle-Accurate Verification & Inspection Outputs:** Pure-Zed `.bit` cycle emulator/verifier (`k7_bitstream_verifier.zed`), `prjxray` / `fasm2bels` / `verilator` verification harness support, and optional `--emit=fasm` and `--emit=sv` inspection emitters.

### Interactive 44-Harness MCP TUI, `zedi` Editor & Futamura-Unified REPL
- **44-Harness `zedc mcp install` TUI:** Interactive checkbox terminal UI covering all 44 `rea-agents` harnesses across Linux, macOS, and Windows with non-destructive, idempotent JSON, JSONC, TOML, and YAML configuration merges and optimistic-lock MCP patch editing.
- **`zedi` Multi-Line Editor & Futamura-Unified REPL Semantics:** Syntax-highlighted auto-indent multi-line editor in `zedi`, backed by REPL evaluation unified with compiler semantics (`reduce`, trailing `;`, expressions, pattern matching, and loop state updates).

### Wasm32/WASI, Real Compiler-Backed Browser Playground & `libzed` API Docs
- **Wasm32/WASI & Standalone Wasm Hardening:** Fixed `funcref` closures, bit-63 safe 64-bit shifts, checked integer overflow traps and BigInt promotion, IEEE-754 `-0.0`/NaN total-order parity, exact `Utf8String(f64)`, `SeqConcat`, `RangeContains`, 16-class freelist RC reclamation, WASI ports (`fd_read`, `clock_time_get`, `environ`), and SIMD128 + `return_call` TCO passes (verified against native x86-64 under `wasmtime`).
- **Real Pure-Zed Browser Playground WASM ABI:** Replaced echo stubs in `docs/site/wasm/playground_main.zed` with the real pure-Zed compiler-backed WASM ABI (`playground_compiler_bridge.zed`, `playground_eval*.zed`, `playground_inspect.zed`).
- **`libzed` HTML API Documentation on `zedpl.org/api/`:** Automated pure-Zed HTML API site generation covering `libzed` (`535`-module standard library ecosystem) and Zed prelude/stdlib with LSP-parity `[symbol]` hyperlinks, strict CSP compliance, and atomic staged deployment.

### Compile-Speed Optimization, Sub-C Native Backends, Formal Proofs, Benchmarks, Stdlib & Self-Fuzzing
- **Compile-Speed & Incremental Cache:** Eliminated quadratic compile-time hotspots across analysis caching, IV strength reduction, integer-range loop analysis, BigInt elimination, and RC coalescing (`O(N)` passes), paired with incremental per-function caching (`s1_incr_cache`).
- **Sub-C Native Backends (`x64_full`, ARM64, RV64GCV):** Wired FMA3/AVX2 vectorization, loop scalarization/unrolling, CMOV/SIB/LEA peepholes, spill bypass, and hot-cold splitting into `x64_full`, alongside ARM64 NEON/CSEL/LDP-STP passes and RV64GCV register-allocation and PC-relative branch fixes.
- **Formal Proofs (`1,110+` Lean 4.36.0 Modules):** Expanded machine-checked zero-trust proofs to `1,113` standalone `.lean` proof modules verified under `lean --trust=0` with an external `.olean` axiom auditor and `leanchecker`.
- **Benchmarks (`660+` C99-vs-Zed Pairs):** Expanded bit-exact C99-vs-Zed hardware-PMU benchmark coverage to `722` C99 reference pairs (`scripts/bench_c_vs_zed_pmu.sh`) with retired-instruction, cycle, and heap-allocation parity gating.
- **Stdlib Strict Parsers & Unified Bootstrapped Self-Fuzzing:** Added fail-closed pure-Zed number/boolean parsers (`parse_int`, `parse_pos_int`, `parse_hex`, `parse_f64`, `parse_bool` in `zed/lib/text/parse_num*.zed`), expanded coreutils and `@cryptosafe` RFC vector suites, and added deterministic multi-shard local and Colab bootstrapped self-fuzzing harnesses (`scripts/run_bootstrapped_self_fuzz.sh`, `scripts/run_colab_self_fuzz.py`) with bounded `ddmin` reproducer minimization.
