# Zed Compiler & Runtime Documentation

This directory holds reference manuals, release notes, normative compiler specifications, interactive site assets, and artwork for [`ZedPL/zedc`](https://github.com/ZedPL/zedc).

Long-form conceptual guides and walkthroughs live in the canonical **[`ZedPL/zedc` GitHub Wiki](https://github.com/ZedPL/zedc/wiki)** (`https://github.com/ZedPL/zedc.wiki.git`) rather than being duplicated in this repository.

**Current Ground-Truth Status on `main`:**
- **Pure-Zed Self-Hosted Compiler & Zero-Trust Formal Soundness:** Pure-Zed self-hosted compiler (`zedc`) verified by hermetic bit-identical self-hosting fixpoints, fail-closed discovery across **5,900+ pure-Zed test files**, strict zero-leak Perceus runtime auditing (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`), and **1,120+ zero-trust Lean 4 proof files** (`lean --trust=0 -DwarningAsError=true`).
- **Four Standalone `zedpl` Binaries (`zedc`, `zedc-cross`, `zedi`, `zedsh`) & `ZABI v1` Dynlibs:** Ships four genuinely separate standalone `main` binaries — each with its own minimal CLI option set and compile-time partial-evaluation/tree-shaken dependency closure: **`zedc`** (`host_main.zed`, self-contained statically-linked host-only compiler/LSP/MCP with zero foreign backends and zero `--target`/`--backend-dir`/`--list-backends` flags — passing `--target` is simply an unrecognized CLI option, usage exit code `2`; `zedc.wasm` via `docs/site/wasm/zedc_wasm_host.zed` compiles unconditionally to WASM32 with only a `wasi` mode flag), **`zedc-cross`** (`cross_main.zed` + portable **`zedc-cross.wasm`** + `libzed_{be,os}_*.wasm`, owning `--target`/`--list-backends`/`--backend-dir`/`--part`/`--emit`/`--standalone`/`--wasi` and loading orthogonal `libzed_be_{x64,arm64,riscv64,wasm,kintex7,ptx,spirv,mcu}` × `libzed_os_{linux,macos,windows,wasi}` **`ZABI v1`** dynamic libraries from `<prefix>/lib/zed/backends/` or `<prefix>/lib64/zed/backends/`, NEVER `bin/lib`, zero `LD_LIBRARY_PATH`; strict `@export("c")`-only symbol isolation with hidden `__zed_zabi_v1_manifest`, shared `ZedRtContext` Perceus RC conservation, and W^X `.zed_got` + `Zed-RELRO`), **`zedi`** (`zedi_main.zed`, standalone *"Jedi"* interpreter/JIT/REPL with syntax-highlighted multi-line TTY editor and zero AOT/cross backends/LSP/MCP), and **`zedsh`** (`zedsh_main.zed`, standalone shell with zero compiler backends/LSP/MCP). The built-in LSP-backed MCP `2024-11-05` server (`zedc mcp`) exposes **20 tools** (7 core compiler/skill tools + **13 `lsp_*` semantic tools** including `lsp_ast_match`), `resources/*` (`zed://prompt/authoring`, `zed://docs/style-guide`, `zed://docs/cli-reference`, `zed://docs/tooling-sync`, `zed://grammar/full`, `zed://skills/index`, `zed://skills/<topic>`), and `prompts/*` (`zed-authoring`, `zed-style-guide`, `zed-engineering`, `zed-cli`, `zed-grammar`, `zed-skill`).
- **Zero-LLVM / Zero-Cargo / Zero-C++ Tiny Build Times, Cross-Compilation & 16 Distribution Channels:** Built-in pure-Zed native backends and linkers (`zed/backend/link/`: ELF64, Mach-O 64 with ad-hoc SHA-256 `LC_CODE_SIGNATURE`, PE32+ with SEH/IAT, and Wasm32 WASI) deliver tiny build times and zero-SDK cross-compilation across all 6 native OS × CPU-architecture pairs (`{linux, macos, windows} × {x86_64, aarch64}`), `riscv64-linux`, and `wasm32-wasi` / `wasm32-standalone` without LLVM, Cargo/Rust, C++, Xcode/`ld64`/`codesign`, or Windows SDK/`link.exe`, shipping across all **16 automated distribution channels** with self-contained `rt_shim` bundling and non-`bin/lib` `ZABI v1` backend dynlib layout.
- **Native Pure-Zed Kintex-7 Direct Bitstream Backend (`--target=kintex7 --part=xc7k70t --emit=bit|fasm|sv`):** Direct ZIR-to-silicon `.bit` compilation (`zed/backend/fpga_kintex7/`) with bit-exact `int[0..=N]` / `int[lo..=hi]` hardware bit-width synthesis (`CARRY4`, `DSP48E1`, `BRAM36E1`/`SRL`), EXDC LUT6 minimization, bounded incremental CDCL SAT sweeping / CLB packing / miter formal equivalence checking, silicon-exact `prjxray-db` `xc7k70t` FAR/TLV/word-50 Hamming ECC/CRC32-C/UG470 startup emission, cycle-accurate `.bit` verification, and `--emit=bit|fasm|sv` outputs.
- **Checked `[symbol]` Doc Links & 1-Command Agent Setup:** Intra-doc `[symbol]` links (`[param]`, `[field]`, `[Struct.field]`, `[Type]`, `[fn_name]`, `[module.symbol]`, `[#atom]`) are verified by `zedc doc --test --strict-links` and resolved live by `zedc lsp` (`definition`/`hover`/`documentLink`); `zedc mcp install` idempotently configures the `zed` MCP server across 46 AI coding agent harnesses on Linux, macOS, and Windows.
- **FFI Child-Crash Containment & Chunked-50 Matrix-Chain DP:** Process-isolated `@foreign` calls (`isolate: true`, `--zed-isolate-worker`) enforce Landlock/OS sandboxing, framed inter-process communication (IPC), and handle-loss tracking (`zed/selfhost/rt/ffi_isolate_handle/`) so foreign C/C++ crashes or aborts are contained to the child worker and return deterministic `#lost` atoms without crashing the host process; `zed/lib/linalg/matrix_chain_dp.zed` combines exact $O(n^3)$ dynamic programming (DP) up to 50 matrices with $O(n)$ chunked-50 hierarchical DP for longer chains.

---

## GitHub Wiki Guides (`ZedPL/zedc` Wiki — Simplest to Deepest)

1. **[Home](https://github.com/ZedPL/zedc/wiki)** — Overview of Zed's core capabilities, guides, and specifications.
2. **[Solving the Multicore Dilemma](https://github.com/ZedPL/zedc/wiki/Solving-the-Multicore-Dilemma)** — First-principles introduction to static value-dependency DAGs, automatic parallelization, and GC-free memory management.
3. **[Language Guide](https://github.com/ZedPL/zedc/wiki/Language-Guide)** — Authoritative quick-reference for writing idiomatic, compiler-verified Zed (canonical `.field = val;` dot-assignment syntax).
4. **[Features](https://github.com/ZedPL/zedc/wiki/Features)** — Inverted-pyramid catalog of Zed's language, zero-RAM cross-function fusion, verification, numeric formats, and hardware targets.
5. **[Command-Line Options](https://github.com/ZedPL/zedc/wiki/Command-Line-Options)** — Complete CLI switches, subcommands, and environment-variable reference for `zedc`, `zedi`, and `zedsh`.
6. **[Zedi and Zedsh](https://github.com/ZedPL/zedc/wiki/Zedi-and-Zedsh)** — Practical guide and Bash-to-Zed migration examples for `zedi` and `zedsh`.
7. **[Partial Evaluation](https://github.com/ZedPL/zedc/wiki/Partial-Evaluation)** — Concrete before/after guide unifying static/dynamic checking, `mix` staging, Futamura projections, `TargetSpec` runtime collapse (`< 1 MB` / `536 B`), units, and ML compiler-pushdown.
8. **[Unified Memory Plan](https://github.com/ZedPL/zedc/wiki/Unified-Memory-Plan)** — Unified compile-time Perceus elision, certified reference-count specialization, inter-procedural scalar replacement of aggregates (SROA), scoped bump `RegionArena`, and cross-function allocation-eliding fusion.
9. **[Motivations and Design Philosophy Behind Zed](https://github.com/ZedPL/zedc/wiki/Motivations-and-Design-Philosophy-Behind-Zed)** — Architectural walkthrough of design goals `G1`–`G10`, three-tier acyclic data-dependency graphs (DDGs), deterministic Perceus resource management, set-theoretic refinement types, effect-oriented programming (EOP) without monads, and static vulnerability-class (CWE/CVE) elimination.
10. **[Tooling & MCP](https://github.com/ZedPL/zedc/wiki/Tooling-and-MCP)** — Complete guide to `zedc`'s developer tooling, canonical formatter, checked documentation engine, `zedc mcp install`, and the 20-tool LSP-backed MCP `2024-11-05` server.
11. **[Verification & Formal Proofs](https://github.com/ZedPL/zedc/wiki/Verification)** — End-to-end verification architecture (zero-trust Lean 4 theorems, `zed-verify` replay, 4-way parity, and adversarial satisfiability-modulo-theories (SMT) fuzzing).
12. **[Bootstrapping](https://github.com/ZedPL/zedc/wiki/Bootstrapping)** — Reproducible self-rebuild across native targets + `wasm32-wasi`, cross-compilation, and hermetic Wheeler Diverse Double-Compiling (DDC) fixpoint verification.
13. **[Fuzzing & Concolic Testing](https://github.com/ZedPL/zedc/wiki/Fuzzing-and-Concolic-Testing)** — Structure-aware compiler and binary-format fuzzing, deterministic fault-injection simulation (VOPR via `zedc sim`), and pure-Zed concolic SMT testing.
14. **[Wiki Sidebar Index](https://github.com/ZedPL/zedc/wiki/_Sidebar)** — Canonical navigation sidebar ordering all Wiki guides and companion `ZedPL/*` links.

---

## Reference & Specification Documents in `docs/`

| Document | Purpose |
| --- | --- |
| [`CLI_REFERENCE.md`](CLI_REFERENCE.md) | Complete reference for the **`zedpl`** toolchain's four standalone `main` binaries (`zedc` host-only static / `zedc.wasm`, `zedc-cross` / `zedc-cross.wasm` `ZABI v1` dynlibs, `zedi`, and `zedsh`), per-binary switches, subcommands, flags, portable path rules, and environment variables (also served by `zedc mcp` at `zed://docs/cli-reference`). |
| [`ZED_STYLE_GUIDE.md`](ZED_STYLE_GUIDE.md) | Canonical idiomatic Zed style guide & package durability standards (`.field = val;` dot-setting in blocks/`for`/`loop`, mandatory `.acc`/`.acc'` on `initial .acc` loop fields, forbidden trailing `;` on non-bound `if`/`for` & zero empty `;`, no redundant anonymous record return blocks or block-tail `return`, `@sentinel`, bounded totality, `RC == 1` reuse, checked `[symbol]` ZedDoc links; served at `zed://docs/style-guide`). |
| [`RELEASE_DISTRIBUTION_SETUP.md`](RELEASE_DISTRIBUTION_SETUP.md) | Multi-channel signed release, code-signing, and 16-channel distribution setup guide for `zedpl` (four standalone binaries `zedc`/`zedc-cross`/`zedi`/`zedsh` + `ZABI v1` backend dynlibs) and the live `zedpl.org` playground. |
| [`BOOTSTRAPPING.md`](BOOTSTRAPPING.md) | Step-by-step self-rebuild, hermetic fixpoint, Wheeler DDC, and cross-compilation commands. |
| [GitHub Releases](https://github.com/ZedPL/zedc/releases) | Release announcements, multi-platform binaries, and changelogs (`docs/RELEASE_NOTES_*.md`). |
| [`TWO_AXIS_COMPILER_SPECIALIZATION.md`](TWO_AXIS_COMPILER_SPECIALIZATION.md) | Normative specification for `CompilerBuild = HostSpec × CompilerTargetProfile` compile-time (stage 0, `S0`) specialization. |
| [`ZERO_ALIAS_BEYOND_PERCEUS_SPEC.md`](ZERO_ALIAS_BEYOND_PERCEUS_SPEC.md) | Normative specification for zero-aliasing Perceus extensions, static invariants, and Lean 4 soundness obligations. |
| [`site/`](site/) | Interactive browser playground, API docs, and 8-lesson showcase site deployed to [zedpl.org](https://zedpl.org/). |
| [`assets/`](assets/) | Repository banner and logo ([`assets/banner.svg`](assets/banner.svg), [`assets/logo.png`](assets/logo.png)). |

---

## Formal Language Specification & Companion Repositories

- **[`design/README.md`](../design/README.md)** — Complete 7-part, 36-chapter formal language specification and compiler architecture.
- **[`design/ZED_AUTHORING_PROMPT.md`](../design/ZED_AUTHORING_PROMPT.md)** — Dense authoring reference (also embedded in `zedc skill --full`).
- **[`BOOTSTRAP.md`](../BOOTSTRAP.md)** — Top-level self-hosting bootstrap policy and retirement criteria.
- **[`ZedPL/libzed`](https://github.com/ZedPL/libzed)** — Pure-Zed standard library (`core`, `math`, `algo`, `text`, `sys`, `proto`, `codec`, `vfs`).
- **[`ZedPL/zed-benchmarks`](https://github.com/ZedPL/zed-benchmarks)** — Reproducible cross-language performance and scaling benchmarks.
