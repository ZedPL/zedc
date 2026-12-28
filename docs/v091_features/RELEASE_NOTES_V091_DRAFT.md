# Zed `v0.9.1` Release Notes (Draft)

Zed `v0.9.1` (`ZedPL`) is the first pure self-hosted, **Zero-C-Shim** multi-platform release of the four-binary `zedpl` toolchain (`zedc`, `zedc-cross`, `zedi`, `zedsh`) plus standalone WebAssembly/WASI compiler bundles (`zedc.wasm`, `zedc-cross.wasm`, and `12` modular `.wasm` plugins), shipping across **7 targets** and **16 distribution channels** with zero Rust dependency, zero C runtime shims, and zero `libc` or `-lm` links.

- **Website, Playground & API Docs:** <https://zedpl.org/> · <https://zedpl.org/api/>
- **Repositories:** [`ZedPL/zedc`](https://github.com/ZedPL/zedc) · [`ZedPL/libzed`](https://github.com/ZedPL/libzed) · [`ZedPL/zed-benchmarks`](https://github.com/ZedPL/zed-benchmarks)
- **X / Twitter:** [@ZedLang](https://twitter.com/ZedLang)
- **Feature Deep Dives:** [`COMPILER_ZABI_PACKAGING_AND_WASI.md`](./COMPILER_ZABI_PACKAGING_AND_WASI.md) · [`FPGA_KINTEX7_AND_VERIFICATION.md`](./FPGA_KINTEX7_AND_VERIFICATION.md)

## Architecture & Packaging Milestones

- **Zero-C-Shim Self-Hosting (`BOOT v27`):** Complete 6-stage pure-Zed bootstrap (`scripts/run_boot_v27_zero_c_shim_release_pipeline.py`) linking via `ld.lld -static -nostdlib` against `lib/zed/rt/libzed_rt_pure.a` and CRT-free `lib/zed/rt/zed_start.o`. Verified byte-identical fixpoint (`sha256(s3) == sha256(s4)`) with `0 NEEDED`, `0 PT_INTERP`, `0` libc/C-shim symbols, and `0` Perceus RC leaks.
- **Four Tree-Shaken Standalone Binaries:** Genuinely separate `main.zed` executables under `zed/selfhost/bins/` (zero symlinks):
  - `zedc`: Statically linked host-only compiler, checker, formatter, test/PMU runner, LSP 3.17 server, and dual-framing MCP server (no `--target`, `--backend-dir`, or `--list-backends`).
  - `zedc-cross`: Dynamic cross-compiler owning `--target`, `--list-backends`, `--backend-dir`, `--part`, and `--emit=bit|fasm|sv`.
  - `zedi`: Standalone interpreter/JIT script runner and syntax-highlighted multi-line REPL.
  - `zedsh`: Standalone interactive shell.
- **12 Orthogonal `ZABI v1` Plugins (`8` ISA × `4` OS):** `libzed_be_{x64,arm64,riscv64,wasm,kintex7,ptx,spirv,mcu}` and `libzed_os_{linux,macos,windows,wasi}` (bare-metal `mcu`, `kintex7`, `ptx`, and `spirv` require zero OS plugin). Every plugin exports only `__zed_zabi_v1_manifest`, `__zed_zabi_v1_init`, and `__zed_zabi_v1_dispatch`, enforces default-hidden `STV_HIDDEN` symbol isolation, shares host `ZedRtContextV1` Perceus RC, and locks `.zed_got` read-only via monotonic `Zed-RELRO` (`s1_mprotect_ro`).
- **Zero-`LD_LIBRARY_PATH` & Non-`bin/lib` Layouts Across 16 Channels:** Universal `install.sh` (`~/.local/lib/zed/backends/`), `install.ps1`, Homebrew, `.deb`/`.rpm` (`nfpm`), Fedora COPR (`/usr/lib64/zed/backends/`), Arch/AUR/Omarchy, Nix flake, Docker/GHCR, mise/asdf, Scoop, Chocolatey, WinGet (`ZedPL.Zed`), npm, PyPI wheels, and WASI tarball.
- **macOS Hardened Runtime Zero-Xcode JIT:** Apple Developer ID signed & notarized binaries with `com.apple.security.cs.allow-jit`, `com.apple.security.cs.allow-unsigned-executable-memory`, and `com.apple.security.cs.disable-library-validation`, plus pure-Zed `MAP_JIT` + `_pthread_jit_write_protect_np` W^X enforcement and embedded `LC_CODE_SIGNATURE` emission.

## Compiler, Backends, WASI, and FPGA Features

- **Full WASI (`wasm32-wasip1`) Self-Hosting & Real Browser Playground:** `zedc.wasm` emits runnable Gen-2 `.wasm` modules; `zedc-cross.wasm` ships with all `12` modular `libzed_{be,os}_*.wasm` plugins (`wasm-validate` and `wasmtime` verified). Replaced playground stubs with the real compiler-backed zero-import `docs/site/wasm/zed_playground.wasm`.
- **Direct Pure-Zed ZIR to Kintex-7 `.bit` FPGA Backend:** `--target=kintex7 --part=xc7k70t` lowers bit-exact refinement widths (`int[lo..=hi]`) directly to `LUT6`, `CARRY4`, `DSP48E1`, `BRAM36E1`, and `SRLC32E` with EXDC `LUT6` minimization, bounded incremental CDCL SAT-sweeping (`500` conflicts), cut-point XOR miter FEC (`2,000` conflicts), HeAP placement, `router2` PIP routing, STA, UG470 Word-50 ECC + CRC32-C `.bit` verification, and optional `--emit=fasm` / `--emit=sv`.
- **All-Types Perceus RC Elision, Option A Packed Primitives, Hurwitz Algebras, & `@dense [T]`:** Stack-local, `Card == 1`, region-borrow, and loop-preheader uniqueness RC elision across all carrier types; 1-byte flat storage for sub-byte primitives, exact `1/2/4/8/16 B` widths for wider primitives, inline `[complex(T)]`/`[quat(T)]`/`[oct(T)]`, and word-granularity `@dense [T]` (`1 <= W <= 63`) with `+1` guard words.
- **Final `v0.9.1` Surface Grammar & Tooling Sync:** Explicit leading `.` required for loop state fields (`.acc` / `.acc'`, `E_SYN_UNDOTTED_FIELD_REF`), forbidden trailing `;` after non-bound `if`/`for` (`E_SYN_EMPTY_STMT`), unified `W_REDUNDANT_BLOCK_RETURN`, automated `scripts/codemod_v091_grammar.py`, and lockstep VS Code extension (`zedpl.zed-language-server`).
- **46-Harness MCP TUI, LSP 3.17, & `--verified-only` ELF64 Sealing:** Interactive `zedc mcp install` checkbox TUI covering 46 AI coding harnesses, dual-framing NDJSON + `Content-Length` MCP server, and `--verified-only` ELF sealing parity in `zedc_host`.

## Standard Library (`libzed`) & Live Networking

- **Pure-RT Multi-OS Live Sockets (`PortCaps = [#net]`):** Added 25 `s1_net_*` pure-RT exports supporting TCP, UDP, Unix domain sockets, `poll`, and socket options across Linux, macOS, Windows, and WASI (`zed/prelude/rt_os/os_net_*.zed`), wired to `libzed::net::socket` (`ZedPL/libzed/src/net/socket.zed`), `http1`, `http2_hpack`, `websocket`, `quic_v1_frames`, and `dns_live`.
- **`zedqlite` Pure-Zed SQLite 3 Port (`ZedPL/libzed/src/zedqlite/`):** Register-based VDBE bytecode VM (`vdbe_exec.zed`), B-tree table/index cursors (`btree.zed`, `btree_cursor.zed`, `btree_index.zed`), copy-on-write page pool with rollback journal, nested savepoints, WAL, and `.sqlite` binary format import/export (`pager.zed`, `format.zed`).
- **Fail-Closed Strict Parsers & API Docs:** Pure-Zed `parse_int`, `parse_pos_int`, `parse_hex`, `parse_f64`, and `parse_bool` (`zed/lib/text/parse_num*.zed`), plus automated HTML API documentation at <https://zedpl.org/api/> covering `535` `libzed` modules.

## Performance Speedups

- **18x Pure-RT Self-Compile Speedup:** Eliminated quadratic hotspots and routed pure-RT headers through `slab_alloc_raw`/`s1_slab_buf_alloc` + `--wrap=__rt_sys_mmap` (`s1_abi_slab_rc` compile time `>180s -> 10.2s`; `s1_num_bytes_any` `>600s -> 64.4s`; `s2` Stage 3 self-compile `>180s -> 39.3s`).
- **`O(N)` Self-Host Optimization & Incremental Cache:** Landed 14 Wave 196-198 compiler speedup patches across `ir_dom`, `validate`, `sroa`, `inline`, `sccp`, `kleene`, `licm`, and `parser`, plus per-function incremental caching (`s1_incr_cache`).
- **Sub-C Native Codegen:** Wired FMA3/AVX2 vectorization, loop scalarization/unrolling, CMOV/SIB/LEA peepholes, spill bypass, and hot-cold splitting in `x64_full`, alongside ARM64 NEON/CSEL/LDP-STP and RV64GCV register-allocation improvements.

## Verification, Audits, and Notable Bugfixes

- **Complete Audit Closure:** Sealed `10/10` `CLAUDE_AUDIT` findings and `64/64` `CODEX_AUDIT` findings, plus Codex `B1-B12`, `F1-F6`, `T1-T12`, and `R/C/M/E/PK/D` fixes across ARM64 `a64_op_writes_gpr_rd`, GPU host-op fail-closed guards, PMU `st+56` slot collisions, non-ASCII `s1_str_concat` short-circuiting, BigInt-aware `s1_arr_contains`/`s1_arr_eq`, `IntervalSet`/`Array` map membership, and CoW `pop` leak closure.
- **Verification Gates:** `5,957` discovered pure-Zed test files (`5,997` test & corpus files), `1,085` locked Lean 4 `--trust=0` modules (`1,268` `.lean` files, `2,241` theorems), Valgrind Memcheck zero-leak gates (`0` errors, `0` leaks), unified bootstrapped multi-core self-fuzzing (`scripts/run_bootstrapped_self_fuzz.sh`), and the `933`-benchmark `1/2/4/8`-core bit-identical C parity gate (`scripts/run_v091_full_933_benchmarks_1248_gate.py`).
