# Zed `v0.9.0` Release Notes (`zedpl`)

Zed `v0.9.0` is the first public beta multi-platform release of the 3-binary **`zedpl`** suite — **`zedc`** (compiler/LSP/MCP), **`zedi`** (*"Jedi"* — interpreter/JIT/REPL), and **`zedsh`** (shell) — together with the lockstep `v0.9.0` VS Code extension (`zedpl.zed-language-server`) across **7 distribution targets** (6 signed native OS/architecture binaries plus portable `wasm32-wasi`).

This release serves as the immutable, signed **`zedc-Rust` genesis oracle** ahead of our `v0.9.1+` pure self-hosted `zedc-Zed` releases and optimization blitz.

- **Website & Interactive Docs:** <https://zedpl.org/>
- **Compiler Repository:** <https://github.com/ZedPL/zedc>
- **Standard Library:** <https://github.com/ZedPL/libzed>
- **Benchmarks:** <https://github.com/ZedPL/zed-benchmarks>
- **Bootstrapping Guide:** [`docs/BOOTSTRAPPING.md`](BOOTSTRAPPING.md) (Wiki: <https://github.com/ZedPL/zedc/wiki/Bootstrapping>)
- **Partial Evaluation Guide:** [Partial Evaluation on the GitHub Wiki](https://github.com/ZedPL/zedc/wiki/Partial-Evaluation)

---

## 1. Distribution Artifacts (7 Targets + Signed Packages + `SHA256SUMS.txt`)

Every release artifact is built, code-signed (Apple Developer ID + Apple notarization on macOS; Azure Artifact Signing + timestamp + native verification on Windows x64 and ARM64), and natively self-tested (`zedc check --deny-warnings` and `zedc test --no-cache` across the full pure-Zed test suites, `selfhost_bench_suite`, `zed/backend/`, and `zed/lib/` — plus hermetic `stage2 == stage3` fixpoint verification on Linux `x86_64` and `wasm-validate` + `wasmtime` execution for `wasm32-wasi`) before publication:

| # | Target | Artifact | Format & Signing |
| --- | --- | --- | --- |
| 1 | `x86_64-linux` | `zedc-x86_64-linux` | ELF64 (SysV AMD64) + `.tar.xz`, `.deb`, `.rpm` |
| 2 | `aarch64-linux` | `zedc-aarch64-linux` | ELF64 (AAPCS64 Linux) + `.tar.xz`, `.deb`, `.rpm` |
| 3 | `x86_64-macos` | `zedc-x86_64-macos` | Mach-O 64 (SysV AMD64) — Apple Developer ID signed & notarized |
| 4 | `aarch64-macos` | `zedc-aarch64-macos` | Mach-O 64 (Apple ARM64) — Apple Developer ID signed & notarized |
| 5 | `x86_64-windows` | `zedc-x86_64-windows.exe` | PE32+ (Win64 x64) — Azure Artifact Signed & timestamped |
| 6 | `aarch64-windows` | `zedc-aarch64-windows.exe` | PE32+ (Windows ARM64) — Azure Artifact Signed & timestamped |
| 7 | `wasm32-wasi` | `zedc-wasm32-wasi.wasm` | Wasm32 / WASI Preview 1 (`wasi_snapshot_preview1`) |
| — | Checksums | `SHA256SUMS.txt` | Deterministic SHA-256 manifest covering all release assets |

### Quick Install & Verification

```bash
# macOS / Linux universal installer
curl -fsSL https://zedpl.org/install.sh | sh

# Homebrew (macOS & Linux)
brew install zedpl/tap/zedpl

# Verify version & checksums
sha256sum -c SHA256SUMS.txt
zedc --version && zedi --version && zedsh --version
wasm-validate zedc-wasm32-wasi.wasm && wasmtime run zedc-wasm32-wasi.wasm version
```

---

## 2. Highlights in `v0.9.0`

- **Value-Dependency DAG Semantics & Automatic Parallelism:** Acyclic dataflow over a 7-generator core (`fam`, `reindex`, `discard`, `fold`, `fix`, `gen`, `port`), deterministic `1-core == N-core` reductions, and exact pause-free Perceus RC with in-place `rc == 1` reuse (`live_objects() == 0`).
- **Universal Partial Evaluation (`S0` Staging) & Cross-Platform Tree-Shaking:** Ordinary `target_os()`, `target_isa()`, and immutable `TargetSpec` guards fold at `S0` (zero `#ifdef`/`#[cfg]`), tree-shaking unselected OS/ISA branches and unused subsystems to `0 B`.
- **Nanosecond Monotonic Timer & Value-Threaded `Random` + Entropy Monitor:** Low-overhead `#monoTimerFast` timer (`libzed.sys.timer`), deterministic SplitMix64 + Xoshiro256++ `Random.from_seed` with parallel `split()`, and capability-gated `Random.system` ChaCha20 CSPRNG with continuous NIST SP 800-90B RCT & APT health checks.
- **Zero-LLVM / Zero-Xcode Native Cross-Compilation & Fast Pure-Zed Builds:** Built-in pure-Zed emitters and linkers (`zed/backend/link/`: ELF64, Mach-O 64 + ad-hoc SHA-256 `LC_CODE_SIGNATURE`, PE32+ + SEH/IAT, Wasm32 WASI) cross-compile across all 7 targets from any OS with zero LLVM, Xcode, or Windows SDK dependencies, alongside fast pure-Zed compilation (`--backend pure-zed`, `ZED_COMPILE_JOBS=<N>`).
- **Full Developer & Agent Tooling:** `zedc` (`check`, `run`, `build`, `test`, `bench`, `sim`, `profile`, `fmt`, `doc` with checked `[symbol]` intra-doc links, `cover`, `query`, `lsp` with RP-DAG file watching, `[symbol]` link navigation, & `zed/astSearch`, `mcp` `2024-11-05` server + `zedc mcp install` for 12 AI agent harnesses, `opt-audit`, `proof`, `cache`), `zedi` (interpreter/JIT/REPL), `zedsh` (shell), and the lockstep `v0.9.0` VS Code extension (`zedpl.zed-language-server`).
- **Bootstrapping & Formal Verification:** Pinned Rust genesis anchor (`rust-bootstrap-v0.1`, commit `96d04e55267b5d28ba0c5eeb716d9fdf40fb6660`), hermetic bit-identical `stage1 -> stage2 == stage3` fixpoint (`7.57s`, `4.53 MB` stripped), and machine-checked Lean 4 verification (`lean --trust=0 -DwarningAsError=true verify/lean/ZedVerify.lean`).
