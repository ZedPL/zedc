# Zed `v0.9.1` Release Notes (`zedpl`)

Zed `v0.9.1` is the first pure self-hosted **`zedc-Zed`** multi-platform release of the **four-standalone-binary `zedpl` toolchain** — **`zedc`** (`host_main.zed`, self-contained **host-only static** compiler / LSP / MCP / formatter / doc generator with its own host-only CLI option set), **`zedc-cross`** (`cross_main.zed`, multi-target **dynlib cross-compiler** owning `--target`/`--list-backends`/`--backend-dir`/`--part`/`--emit` and dynamically loading `12` pure-Zed orthogonal **`ZABI v1`** `libzed_be_<isa>` × `libzed_os_<os>` libraries with **zero `LD_LIBRARY_PATH`**), **`zedi`** (`zedi_main.zed`, standalone *"Jedi"* interpreter/JIT/REPL), and **`zedsh`** (`zedsh_main.zed`, standalone shell), plus WebAssembly artifacts (**`zedc.wasm`** + **`zedc-cross.wasm`** + **`libzed_{be,os}_*.wasm`**) — shipping together with the lockstep `v0.9.1` VS Code extension (`zedpl.zed-language-server`), bundled **Zero-C-Shim pure-Zed runtime** (`libzed_rt_pure.a` + `zed_start.o`), and **3-tier `libzed`** (native + WASI) across **7 OS/Arch targets + `wasm32-wasi`** and **16 distribution channels with automatic `PATH` wiring**, with **zero Rust toolchain dependency** (`s2 == s3` / `s3 == s4` hermetic self-hosting fixpoint) and **strict Valgrind `0/0`** (`0` errors, `0` leaks, `in use at exit: 0 bytes in 0 blocks`).

- **Website, Playground & API Docs:** <https://zedpl.org/> & <https://zedpl.org/api/>
- **Compiler Repository:** <https://github.com/ZedPL/zedc> (`100%` pure Zed, `0` `.py` files)
- **Platform Standard Library (`libzed`):** <https://github.com/ZedPL/libzed> (3-tier native + WASI: `src/` + `zir/` + `libzed.{so,dylib,dll,wasm}` + `.zed_meta`)
- **Domain Frameworks (`libzed-framework`):** <https://github.com/ZedPL/libzed-framework> (`zedqlite`, ML/AD/quant `tensor`, `dataframe`, `charting`, `smt`, `db`)
- **Benchmarks:** <https://github.com/ZedPL/zed-benchmarks>
- **Bootstrapping Guide:** [`docs/BOOTSTRAPPING.md`](BOOTSTRAPPING.md)
- **CLI Reference:** [`docs/CLI_REFERENCE.md`](CLI_REFERENCE.md)

---

## 1. Distribution Artifacts (7 OS/Arch Targets + `wasm32-wasi`, 16 Channels, Auto-`PATH`, Signed & Verified)

Every release artifact is built from the SHA-256-verified pinned bootstrap seed, verified via hermetic pure-Zed self-hosting fixpoint, code-signed (Apple Developer ID + notarization on macOS; Azure Artifact Signing + timestamp on Windows x64 and ARM64), and validated across native targets, `qemu-riscv64`, strict Valgrind `0/0`, and `wasm-validate` + `wasmtime` before publishing:

| # | Target | Artifacts | Format & Signing |
| --- | --- | --- | --- |
| 1 | `x86_64-linux` | `bin/{zedc,zedc-cross,zedi,zedsh}`, `lib/zed/rt/{libzed_rt_pure.a,zed_start.o}`, `lib/zed/backends/libzed_{be,os}_*.so`, 3-tier `libzed` | ELF64 (SysV AMD64) + `.tar.xz`, `.deb`, `.rpm`, `.pkg.tar.zst`, Docker/GHCR, Nix, npm, PyPI (`manylinux_2_34`) |
| 2 | `aarch64-linux` | `bin/{zedc,zedc-cross,zedi,zedsh}`, `lib/zed/rt/{libzed_rt_pure.a,zed_start.o}`, `lib/zed/backends/libzed_{be,os}_*.so`, 3-tier `libzed` | ELF64 (AAPCS64 Linux) + `.tar.xz`, `.deb`, `.rpm`, `.pkg.tar.zst`, Docker/GHCR, Nix, npm, PyPI (`manylinux_2_34`) |
| 3 | `riscv64-linux` | `bin/{zedc,zedc-cross,zedi,zedsh}`, `lib/zed/rt/{libzed_rt_pure.a,zed_start.o}`, `lib/zed/backends/libzed_{be,os}_*.so`, 3-tier `libzed` | ELF64 (RV64GC Linux) — cross-compiled pure-Zed Zero-C-Shim & verified under `qemu-riscv64` |
| 4 | `x86_64-macos` | `bin/{zedc,zedc-cross,zedi,zedsh}`, `lib/zed/rt/{libzed_rt_pure.a,zed_start.o}`, `lib/zed/backends/libzed_{be,os}_*.dylib`, 3-tier `libzed` | Mach-O 64 (SysV AMD64) — Apple Developer ID signed & notarized (`zedc*`, `zedi`, `zedsh`, & all `.dylib`s) |
| 5 | `aarch64-macos` | `bin/{zedc,zedc-cross,zedi,zedsh}`, `lib/zed/rt/{libzed_rt_pure.a,zed_start.o}`, `lib/zed/backends/libzed_{be,os}_*.dylib`, 3-tier `libzed` | Mach-O 64 (Apple ARM64) — Apple Developer ID signed & notarized (`zedc*`, `zedi`, `zedsh`, & all `.dylib`s) |
| 6 | `x86_64-windows` | `bin/{zedc,zedc-cross,zedi,zedsh}.exe`, `lib/zed/rt/{libzed_rt_pure.a,zed_start.o}`, `lib/zed/backends/libzed_{be,os}_*.dll`, 3-tier `libzed` | PE32+ (Win64 x64) — Azure Artifact Signed & timestamped (`*.exe` & `*.dll`) |
| 7 | `aarch64-windows` | `bin/{zedc,zedc-cross,zedi,zedsh}.exe`, `lib/zed/rt/{libzed_rt_pure.a,zed_start.o}`, `lib/zed/backends/libzed_{be,os}_*.dll`, 3-tier `libzed` | PE32+ (Windows ARM64) — Azure Artifact Signed & timestamped (`*.exe` & `*.dll`) |
| 8 | `wasm32-wasi` | `zedc-wasm32-wasi.wasm` (`zedc.wasm`), `zedc-cross-wasm32-wasi.wasm` (`zedc-cross.wasm`), `zedpl-v0.9.1-wasm32-wasi.tar.xz` (`libzed_{be,os}_*.wasm` + 3-tier WASI `libzed`) | Wasm32 / WASI Preview 1 (`wasi_snapshot_preview1`) — `wasm-validate` & `wasmtime` verified |
| — | Checksums | `SHA256SUMS.txt` | Deterministic SHA-256 manifest + SLSA build provenance |

### 16 Distribution Channels & Automatic `PATH` Wiring

All 16 distribution channels ship the 4 standalone binaries, bundled pure-Zed runtime (`libzed_rt_pure.a` + `zed_start.o`), 12 pure-Zed `ZABI v1` backend plugins, and 3-tier `libzed`, with automatic `PATH` wiring when the install directory is absent from `PATH`:
1. **GitHub Releases + SLSA Provenance & Nix Flake** (`flake.nix`)
2. **Docker / GHCR Multi-Arch OCI** (`ghcr.io/zedpl/zedpl`, `linux/amd64` + `linux/arm64`)
3. **Homebrew Tap** (`ZedPL/homebrew-tap`, macOS & Linux)
4. **Scoop Bucket** (`ZedPL/scoop-bucket`, Windows `x86_64` & `aarch64`)
5. **`zedpl.org` Universal Installers** (`install.sh` auto-wires bash/zsh/POSIX `.profile`/fish `PATH` idempotently when absent; `install.ps1` auto-wires Windows User `PATH` registry + live session)
6. **GitHub Actions** (`ZedPL/setup-zed`, automatic `$GITHUB_PATH` wiring)
7. **`mise` / `asdf` Plugin** (`packaging/mise-asdf/`)
8. **WinGet** (`ZedPL.Zed`)
9. **Omarchy & Arch Linux** (`zedpl-bin` `.pkg.tar.zst` + `pacman` repo)
10. **Fedora / RHEL / EPEL COPR** (`zedpl/zedpl`, `/usr/lib64/zed/{backends,rt}/`)
11. **npm** (`@zedpl/cli` + per-platform native packages)
12. **PyPI** (`zedpl` native wheels for `uv`/`pipx`/`pip`)
13. **Chocolatey** (`zedpl`)
14. **VS Code Marketplace** (`zedpl.zed-language-server`)
15. **Open VSX Registry** (`zedpl/zed-language-server`)
16. **`zedpl.org` Compiler-Backed WASM Playground & `libzed` API Docs** (`https://zedpl.org/api/`)

### Quick Install & Verification

```bash
# macOS / Linux universal installer (auto-wires PATH if absent; installs bin/{zedc,zedc-cross,zedi,zedsh}, lib/zed/{rt,backends}, & 3-tier libzed)
curl -fsSL https://zedpl.org/install.sh | sh

# Windows PowerShell universal installer (auto-wires User PATH if absent)
irm https://zedpl.org/install.ps1 | iex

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

### Issue #21 (`ZedPL/zedc#21`): Native SSE2 Scalar `f32` Codegen & Bounded `int -> f32` Elimination
- **Native x86-64 SSE2 Scalar Single-Precision (`f32`) Promotion & 4× Loop Unrolling (`x64_f32_scalar_opt.zed`, `ir_opt_loop_unroll_helpers.zed`):** Promotes statically-typed `f32` arithmetic chains (`+`, `-`, `*`, `/`, `sqrt`) directly to baseline SSE2 scalar single-precision instructions (`addss`, `subss`, `mulss`, `divss`, `sqrtss`, `movss`) and enables 4× loop unrolling (`step32` emits 4× `mulss`/`addss` per loop body with **zero** `mulsd`/`addsd`/`movq` and only 1 `cvtsd2ss`/`cvtss2sd` per 4 iterations — keeping loop-carried `f32` PHIs unboxed across backedges is scheduled for `v0.9.2`). Preserves bit-exact IEEE-754 binary32 semantics (including gradual subnormal underflow, `-0.0` sign preservation, `@cryptosafe` DOIT rejection, and non-narrowing soundness for `f32(f64_a + f64_b)`).
- **Bounded `int -> f32` & `f32(f64(int))` Elimination (`ir_opt_i2f_elim.zed`):** Static integer-range analysis (`|x| <= 2^24`, e.g., `bitAnd(i, 2047)`) rewrites both `f32(x)` (`direct`) and `f32(f64(x))` (`via_double`) directly to hardware `cvtsi2sd` with **zero** `s1_int_to_lowfloat` calls and **zero** `cvtsd2ss`/`cvtss2sd` round-trips in hot loops. For general proved non-BigInt integers (`|x| > 2^24`), `f32(x)` lowers inline to single-rounding hardware `cvtsi2ss` + `cvtss2sd` — guaranteeing bit-exact single rounding without double-rounding through `f64` (verified on `±(2^54 + 2^31 + 2^30 - 1)` witnesses against Rust and C).

### Performance & Unloaded Benchmark Results (`v0.9.1`)

#### Issue #21 Microbenchmarks (`x86_64-linux`, unloaded 5-process median of 21 rotating rounds × 131,072 iterations, 75/75 bit-exact across Rust, C, and Zed)

| Kernel | Description | Rust (`rustc -O`) | C (`gcc -O3 -fno-fast-math`) | Zed `v0.9.1` (`zedc -O3`) | Zed / Rust | Zed / C |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `step32` | Part A scalar `f32` loop (`mulss`/`addss`, 4× unrolled) | `1.2660 ns/it` | `1.2751 ns/it` | `1.6787 ns/it` | `1.33×` | `1.32×` |
| `step64` | Part A scalar `f64` loop (`mulsd`/`addsd`, 4× unrolled) | `1.2712 ns/it` | `1.2734 ns/it` | `1.3535 ns/it` | `1.06×` | `1.06×` |
| `direct` | Part B `f64(f32(bitAnd(i, 2047)))` (`0` helper calls) | `0.6351 ns/it` | `0.6369 ns/it` | `1.0659 ns/it` | `1.68×` | `1.67×` |
| `via_double` | Part B `f64(f32(f64(bitAnd(i, 2047))))` (`0` `cvtsd2ss`) | `0.6365 ns/it` | `0.6370 ns/it` | `1.0504 ns/it` | `1.65×` | `1.65×` |

#### `zed-benchmarks` Unloaded Suite Summary (`ZedPL/zed-benchmarks`, pinned-core hardware PMU, AMD Ryzen 9 5950X, 100% SHA-256 Parity)

- **Core-8 Cross-Language Geomean vs C (`gcc -O3 -march=native -flto -ffp-contract=off`):** **`2.53×`** (`binary_trees` **`0.41×`** — `2.45×` faster than C, `graph_dijkstra` `1.46×`, `nbody` `1.79×`, `fannkuch_redux` `2.07×`, `spectral_norm` `2.50×`, `mandelbrot` `2.96×`, `json_escape_scan` `10.06×`, `word_freq_hash` `10.16×`; faster than Julia `1.57×` and Python `12.24×` in `BENCHMARK_REPORT.md`).
- **ML-3 Suite (`ml_jax_vmap_scan`, `ml_torch_autograd`, `ml_llama_q4_gemv`):** `ml_jax_vmap_scan` `1.29×` C (`3.46 ms` vs `2.68 ms`), `ml_torch_autograd` `3.61×` C (`28.98 ms` vs `8.03 ms`), `ml_llama_q4_gemv` `13.98×` C (`92.00 ms` vs `6.58 ms`), all `100%` bit-exact SHA-256 parity.
- **`xorfilter` (FastFilter `Xor8` & `BinaryFuse8`, `N = 500,000`, bit-exact C11 + Go oracle parity, Valgrind `0/0`):** C11 `69.09 ms` vs Zed `284.54 ms` (`4.12×`, `0` Valgrind errors/leaks).
- **Futamura 256 (`N = 100,000`, `mix(step, 0..255)`, bit-exact C11 parity, Valgrind `0/0`):** C11 `66.51 ms` vs Zed `9,288.98 ms` (`139.65×` unspecialized runtime loop; `zed_rules_only.o` `.text = 120,678 B` vs `c_rules_only.o` `44,316 B`; Valgrind `0/0`; prioritized for `v0.9.2` PE/aegraph lowering).
- **Multicore 1→16 Hardware-PMU Scaling:** Verified `37/37` benchmarks across `1, 2, 4, 8, 12, 16` cores (`100%` `parity_ok` + real hardware-PMU `instructions`/`cycles`, regenerated all 27 SVG charts in `ZedPL/zed-benchmarks`).
- **Self-Hosting Fixpoint (`s1 == s2`, `-O3`) & Stripped Binary Sizes (`x86_64-linux`):** Bit-identical cross-dir `-O3` fixpoint (`sha256=ce943d03...`, `388s`/`391s` cold fixpoint; `222s` `zedc`, `216s` `zedc-cross`, `98s` parallel `zedi`+`zedsh` under `ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1` + Valgrind `0/0`). Stripped zero-C-shim binaries: `zedc` `128 MiB`, `zedc-cross` `136 MiB`, `zedi` `49 MiB`, `zedsh` `49 MiB`, `libzed_rt_pure.a` `18 MiB`, `zed_start.o` `1.1 KiB`, `zed_playground.wasm` `5.3 MiB` (`5,523,644 B`, `720 KB` linear memory after 150 ABI cycles), `zedc-wasm32-wasi.wasm` `67 MiB`, `zedc-cross-wasm32-wasi.wasm` `67 MiB`.

### P0 Soundness & Correctness Fixes
- **Container Algebraic Builtin Tag Verification (`lower_coll_ext.zed`, `lower_builtins_ext.zed`, `s1_full_gap_exports.zed`, `s1_gap_misc.zed`):** Statically rejects non-`Set` / mismatched container arguments in `Set.{union,intersect,diff}` (e.g., `Set().union([1, 2, 3])`) and guards `s1_set_{union,diff,intersect}` and `s1_map_to_{keys,vals}_arr` with `O(1)` runtime heap-header tag checks, eliminating array-as-tree-node reinterpretation SIGSEGVs.
- **Unannotated Return Refinement, Contextual Lambda Typing, & `#unit <-> #void` Compatibility (`check_ret_refine.zed`, `lam_ret_ctx.zed`, `lam_ret_want.zed`, `lower_call_typecheck*.zed`):** Refines unannotated function, method, and constant return types across arbitrary declaration orders, propagates declared function types into untyped lambdas across bindings, `if`/`match`/block results, structs, `with`, collections, comprehensions, and loop state, and enforces `#unit <-> #void` return compatibility so statement-only `main(m: MainArgs) { m.stdout <- ...; }` and helper functions type-check and lower cleanly.
- **Unit-Checker Topological Upstream-Only Isolation & Dimensionless Tuple Joins (`static_units_table.zed`, `static_units_infer_types.zed`, `static_units_lower*.zed`):** Isolates per-module unit/alias tables topologically so downstream re-exporters never clobber upstream struct unit metadata, allows dimensionless heterogeneous tuple branch joins, and preserves strict physical-unit mismatch rejection.
- **17 Scalar-SSE Reload Passes & Tier-3 `sret` `rt_lo` Gating (`x64_full`, `ir_opt_pipeline.zed`):** Sealed all 17 live/sibling `x64_full` passes so `movsd` memory loads never lose required upper-lane zeroing, and gated x64 Tier-3 `sret` optimization on `rt_lo` liveness.
- **Wasm32 v0.9.1 Runtime Parity & Cross-Target Minimal Entry (`wasm_rt_embed_v091*.zed`, `cross_link_rt.zed`):** Fixed Wasm32 `str_replace`, `sort`/`sortBy`/`sortWith`, `findLast`, and borrowed array operations (`wasm-validate` + `wasmtime` verified), and fixed minimal cross-target entrypoints (`s1_int_drop` + `s1_int_return_main`) across all 6 cross-link native targets.
- **Integer-Width, Closure ABI, BigInt, Actor, & Loop-Binding Soundness:** Rejects function values with mismatched integer widths, passes/returns `u64`/`i128`/`u128` cleanly through closures, compares and converts mixed-width containers by value, accepts `serializeText` on 128-bit integers, adds proven-plain-`i64` BigInt guards to bitwise idioms (`ir_opt_v9_bitwise_idioms*`), bounds BigInt `ctz`/`popcnt`, enforces generational actor handles, compiles `as ... into ...` remapping with `#collision`, rejects primed writes to per-step loop bindings, and preserves lone-lambda block parentheses in `zedc fmt`.

### Four Standalone `main` Binaries (`zedc`, `zedc-cross`, `zedi`, `zedsh`) & 12 Pure-Zed `ZABI v1` Dynamic Backends
- **`zedc` (`host_main.zed`, Self-Contained Host-Only Static Binary):** Fast, standalone host-target compiler/LSP/MCP/formatter/doc generator with **zero runtime shared-library dependencies**, zero foreign backends, its own host-only CLI option set (no `--target`, `--backend-dir`, or `--list-backends` flags), hermetic pure-Zed fixpoint verification, and the bundled **Zero-C-Shim pure-Zed runtime** (`lib/zed/rt/libzed_rt_pure.a` + CRT-free `lib/zed/rt/zed_start.o`).
- **`zedi` (`zedi_main.zed`) & `zedsh` (`zedsh_main.zed`):** Genuinely separate standalone REPL/interpreter and shell binaries, each defining its own minimal CLI option set and tree-shaken to `0` leaked compiler/backend/LSP/MCP symbols (zero `ln -sf zedc` symlinks across all 16 packaging channels).
- **`zedc-cross` (`cross_main.zed`, Orthogonal `libzed_be_*` × `libzed_os_*` `ZABI v1` Cross-Compiler):** Dynamically loads **`12` pure-Zed orthogonal `ZABI v1` plugins** — `8` ISA backends (`libzed_be_{x64,arm64,riscv64,wasm,kintex7,ptx,spirv,mcu}`) and `4` OS-intrinsic layers (`libzed_os_{linux,macos,windows,wasi}`) — compiled 100% in pure Zed via `zedc-cross --emit=dylib` across all 8 release targets (zero C plugins, zero host C compiler required), covering `16` valid target combinations (bare-metal MCU, Kintex-7 FPGA, GPU PTX/SPIR-V, and standalone Wasm targets run under OS mode `#none` with zero OS plugin).
- **Zero `LD_LIBRARY_PATH` & Exact Non-`bin/lib` Backend Search Paths Across All 16 Channels:** `zed/selfhost/zedc_full/os_dynlib.zed` resolves backends and runtime archives from its own executable path (`/proc/self/exe`, `_NSGetExecutablePath`, `GetModuleFileNameW`) in strict priority order — `--backend-dir`, `$ZED_BACKEND_DIR`, `$ZED_LIB_DIR`, `<prefix>/lib64/zed/backends` (e.g., `/usr/lib64/zed/backends/` on Fedora/RHEL COPR), `<prefix>/lib/zed/backends` (e.g., `~/.local/lib/zed/backends/`, Homebrew prefix, `/usr/lib/zed/backends/`, `/usr/local/lib/zed/backends/`), and `<exe_dir>/backends` — stripping any trailing `/bin` component so packages and installers **never** create `bin/lib/`.
- **`ZABI v1` Binary Safety & Formal Verification (`zed/lib/dynlib/` + 6 Lean 4 `--trust=0` Proofs):**
  - 80-byte fail-closed `ZabiHeaderV1` + canonical SHA-256 / BLAKE3 structural type-signature hashing (`zabi_header_v1.zed`, `zabi_type_hash_canon.zed`).
  - Strict default-hidden OS symbol visibility (`zabi_visibility_export.zed`): only explicit `@export("c", ...)` entrypoints enter `.dynsym` / PE Export Directory.
  - Real 160-byte host-owned `ZedRtContextV1` Perceus RC & allocator handshake (`__zed_zabi_v1_init`, `__zed_zabi_v1_manifest` via pure-Zed `libzed_rt_pure.a` and `zabi_rt_context_bridge.zed`) preserving exact cross-dylib RC conservation and zero-leak execution.
  - Strict W^X `.zed_got` indirect call-slot thunks with multi-page GOT spacing (`x86_64` RIP-relative + CET `endbr64`, `ARM64` 16 KiB Apple Silicon `ADRP`/`LDR`/`BLR` + `BTI c`, `RV64` `AUIPC`/`LD`/`JALR`) locked read-only via monotonic `PROT_NONE -> PROT_RW -> PROT_RO` Zed-RELRO (`s1_mprotect_ro`), paired with pure-Zed `ELF64 ET_DYN`, `Mach-O MH_DYLIB`, and `PE32+ IMAGE_FILE_DLL` emitters.
- **Standalone WebAssembly (`wasm32-wasi`) Release Bundle:** Ships **`zedc.wasm`** (`zedc-wasm32-wasi.wasm`), **`zedc-cross.wasm`** (`zedc-cross-wasm32-wasi.wasm`), **`libzed_{be,os}_*.wasm`**, and 3-tier WASI `libzed` inside `zedpl-v0.9.1-wasm32-wasi.tar.xz`, all verified via `wasm-validate` and `wasmtime`.

### Zero-C-Shim Pure-Zed Runtime (`libzed_rt_pure.a` + `zed_start.o`) & Strict Valgrind `0/0`
- **Bundled `lib/zed/rt/libzed_rt_pure.a` + CRT-Free `lib/zed/rt/zed_start.o` Across All 16 Channels (`0` C Shims):** Release tarballs, universal installers (`install.sh` / `install.ps1`), Homebrew, Scoop, WinGet, Chocolatey, `.deb`/`.rpm` (`nfpm`), Fedora COPR, Omarchy/Arch packages, Docker/GHCR OCI images, Nix flake, npm platform packages, and PyPI wheels bundle the pure-Zed Zero-C-Shim runtime archive `lib/zed/rt/libzed_rt_pure.a` and CRT-free startup object `lib/zed/rt/zed_start.o` (`0` production C shims, zero `libc` / `-lm` dependency).
- **Strict Valgrind `0/0` & Opt-In `--valgrind-slab` Memcheck Instrumentation (`0%` Default Overhead):** Default pure-RT builds (`s1_abi_slab_hooks.zed`, `SLAB_HOOKS_ENABLED = 0`) emit zero Valgrind symbols, magic NOPs, or redzones while achieving strict Valgrind Memcheck `0` errors / `0` leaks (`in use at exit: 0 bytes in 0 blocks`, including exit-time release of the cached self-executable path buffer in `s1_abi_slab_rc.zed`). Opt-in `--valgrind-slab` builds `libzed_rt_pure_valgrind.a` using `s1_vg_slab_enabled.zed` + pure-Zed ELF64 emitter `s1_vg_client_req_elf.zed`, adding 16-byte leading/trailing `NOACCESS` redzones and Memcheck client requests passing all 5 negative controls and live zero-leak runs (`SYS_madvise` tail probes + lazy tail-ext slab cleanup).
- **Cross-OS Zero-C-Shim File Metadata (`fs_stat`, `fs_lstat`, `fs_list_dir_with_meta`):** Wired `fs_stat`/`fs_lstat` (`FileMeta`) and `fs_list_dir_with_meta` (`[DirEntryMeta]`) via `lower_fs_meta.zed` to pure-RT binary decoders (`s1_gap_fs_meta.zed`, `s1_gap_fs_meta_os.zed`) across Linux x86-64/ARM64/RV64, macOS Darwin 64-bit, Windows (`WIN32_FILE_ATTRIBUTE_DATA`/`WIN32_FIND_DATAW`), and WASI Preview 1 with fail-closed `#notFound | #permissionDenied | #ioError`.
- **Live Self-Executable + `PATH` Auto-Resolution:** `zedc build` / `zedc run` resolves its own executable path at runtime via `/proc/self/exe` (Linux), `_NSGetExecutablePath` (macOS), and `GetModuleFileNameW` (Windows) plus `PATH` lookup — enabling zero-config native compilation from a clean machine with no repo checkout and no `ZED_*` environment variables.
- **All-Types Perceus RC-Elision, Option A Packed Primitives, 3 Hurwitz Algebras (`complex`/`quat`/`oct`), & Word-Granularity `@dense [T]`:** Generalized stack-local, `Card == 1`, region-borrow, and loop-preheader uniqueness Perceus RC-elision across all carrier types (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`), alongside nested container `cs[c]*.method(...)` `RC == 1` auto swap-out, monomorphized user generics (`Handle(T)`), and `@unboxed` flat structs (`[Vec3]`). Sub-byte primitives (`[bool]`, `[f4]`, `[u1..u7]`, `[i1..i7]`, `[int[0..=255]]`) default to 1-byte flat storage while wider primitives use exact `1`/`2`/`4`/`8`/`16 B` widths (`[f32]` NEON `f32x4` / AVX2 `f32x8` / RVV `e32` / WASM SIMD128 auto-vectorization), all 3 Hurwitz algebras (`[complex(T)]`, `[quat(T)]`, `[oct(T)]`) pack inline, and opt-in word-granularity `@dense [T]` (`1 <= W <= 63`) packs LSB-first with a `+1` zero guard word, canonical tail-zero bits, and strict raw-byte `@borrowed` FFI.

### 3-Tier `libzed` Platform Core (Native + WASI) vs `ZedPL/libzed-framework` Split
- **Clean Platform vs Framework DAG Split (`0` Upward Edges):** Split the standard library ecosystem into Tier-1 Platform Core ([`ZedPL/libzed`](https://github.com/ZedPL/libzed): native `src/lib.zed` (`242` modules) + WASI-safe `src/lib_wasi.zed` (`228` modules), including pure-Zed `tensor/eigen.zed` and `graph/cyclic_arena_ffi.zed` on both native & WASI) and Tier-2 Domain Frameworks ([`ZedPL/libzed-framework`](https://github.com/ZedPL/libzed-framework): `zedqlite`, `db`, `ml`/`ml_ext`/`ml_unified`, `dataframe`, `charting`, `smt`/`fuzz_smt`/`tla_model`, `net_server`/`http_arena_server`, robotics/MCU/audio/DSP/sim/cluster), mechanically verified to have `0` upward `Platform -> Framework` edges.
- **3-Tier Monotonic Layout (Native & WASI) & Binary `.zed_meta` Zero-Source LSP/MCP Introspection:** Every release archive and installer stages `<libdir>/libzed/{src/,zir/,libzed.{so,dylib,dll,wasm},.zed_meta}` with strict monotonic timestamps (`mtime(src) < mtime(zir) < mtime(lib)`, `scripts/package_libzed_3tier.sh`, `lib_tier_resolver.zed`), with WASI artifacts verified via `wasm-validate` and `--audit-libzed`. Embedded binary `.zed_meta` (`ZMET\x00\x01`, `zabi_zed_meta_*.zed`, `extract_zed_meta_docs.zed`) serves complete types, taint labels, blocking states, units/facets, and docstrings directly to LSP 3.17 (`lib_meta_provider.zed`) and MCP (`host_mcp_lib_meta.zed`) even when `src/` is absent, automatically unlocking go-to-definition when `src/` is installed.

### Full Audit Closure, 100% Pure-Zed Test Discovery, & Zero-Python Tooling (`0` `.py` Files)
- **Complete Audit Closure:** Closed `10/10` `CLAUDE_AUDIT` Top-10 findings and `64/64` `CODEX_AUDIT` findings (immutable seed SHA-256 verification before execution, `O(n)` / overflow-safe runtime windows with OOM checks, supply-chain SHA-pinned CI workflows on Node 24, and atomic docs-site publishing), plus `672` verified Codex polish fixes across the compiler, x64 backend, linkers, LSP, playground, packaging, Unicode 18, and stdlib.
- **100% Pure-Zed Test Discovery & `0` `.py` Files:** Fail-closed test discovery across `5,900+` pure-Zed test files with honest `executed` vs `checked_only` manifest accounting and parallel 4-shard CI execution. Completed the Zero-Python repository cutover (`0` `.py` files), migrating all CI/release/packaging/evergreen/bootstrap/Valgrind/benchmark gates to pure Zed (`zed/selfhost/tooling/*.zed`, launched via `scripts/lib_zed_repo_gate.sh`).

### Low-ZIR Canonicalization, Target Instruction Selection & Final Peephole Passes (Waves L1–L3)
- **Wave L1 (`low_zir_peephole_final.zed`):** Bounded 4-round fail-closed Low-ZIR peephole & canonicalization pass (algebraic/bitwise identities, pow2 strength reduction, redundant narrow-mask elision, intra-block load-after-store forwarding & DSE, compare/branch/trampoline/diamond `IR[#select]`, local Perceus RC pair cancellation & immortal elision, cascading pure DCE).
- **Wave L2 (`ir_opt_lowzir_canon.zed`):** Dominated bounds-check & niche/tag-discriminant elimination (`bounds_niche_elim.zed`), `[base + idx*scale + disp]` SIB address-mode folding + overflow-safe constant-divisor magic-multiplier strength reduction (`addrmode_constdiv.zed`), and cold trap outlining + identical stub tail-merging (`cold_trap_outline.zed`).
- **Wave L3:** Cross-ISA shared Low-ZIR abstractions, target instruction selection, and peephole passes (`zed/selfhost/opt/lowzir_prims/`, `lowzir_select/`, `lowzir_peep/`): bitops/saturating, dense bitpack, RC reuse, SIMD `f32x4`, structured CFG, x64/ARM64/RV64/Wasm/GPU/MCU-FPGA selection rules, local CSE/GVN, LICM, copy/DSE/LSE, CFG select-thread, epilogue tail-merge, IV strength reduction, RC loop-hoist, fat-slice SROA, tagged-union niche, const-div bitmask, and slab-bump fastpath — all `@cryptosafe`-preserving and gated by `ir_validate`.

### Final `v0.9.1` Surface Grammar, `sym::ref`, `@cli(...)`, Implicit Async / M:N Park-on-Block, `mustConsume`/`onAbort`, `with store`, & `zedqlite` SQLi Taint
- **Clean Semicolon & Block-Return Rules:** Trailing `;` after non-bound `if` and `for` statements is forbidden (`E_SYN_EMPTY_STMT` with automated quick-fix), and redundant trailing record/value return blocks emit `W_REDUNDANT_BLOCK_RETURN`.
- **Mandatory Explicit Loop Field Prefix (`.acc` / `.acc'`):** Inside any `loop` declaring `initial .acc = ...;`, every read (`.acc`, `while .acc < n;`), next-state write (`.acc' = ...;` at top level and inside nested `if`/`match`), and mutating method call (`.acc*.push(v);`) requires the explicit leading `.` prefix (`E_SYN_UNDOTTED_FIELD_REF`).
- **Uninvoked `sym::ref` & Workspace-Wide Linear `mustConsume` / `onAbort`:** First-class `sym::ref` (`mod.f::ref`, `Type.method::ref`, `Struct.field::ref`) powers workspace-wide compile-time enforcement and lowering of linear `with mustConsume(by: [...::ref], else: ...::ref)` and `with onAbort(...::ref)`.
- **Declarative `@opt` / `@positional` Struct Facets & `@cli` on `main`:** Field-level `@opt(...)` / `@positional` on `struct Opts` paired with `@cli(prog:, summary:)` on `main(m: MainArgs, opts: Opts)` infers `takesArg`, defaults, and `requiredIf: [Opts.<field>::ref]`, with bundled short-flag stacking, `--` terminators, auto `--help`, and fail-closed exit code `2` diagnostics.
- **Colorless Implicit Async, 3-State Blocking Lattice, & M:N Park-on-Block Scheduler:** Zero `async`/`await` or `@blocking` function coloring; interprocedural 3-state blocking propagation (`#nonBlocking < #mayBlock < #blocking`) elides all scheduler overhead on `#nonBlocking` paths while blocked continuations park threadlessly on the pure-RT M:N park-on-block work-stealing scheduler + OS reactor (`epoll`/`io_uring`, `kqueue`, IOCP/`WSAPoll`, WASI `poll_oneoff`) alongside built-in actors, cooperative `spawn` tasks, and MPMC channels.
- **DB-Backed `with store(...)` & `zedqlite` SQLi `taint(#clean)` / `@sanitizer`:** DB-backed `with store(...)` Map index lookups (`s1_gap_store.zed`, Valgrind `0` leaks) support memory, atomic durable KV/file, and pluggable `zedqlite` hooks, while `zedqlite` SQLi defense statically requires `Utf8String with taint(#clean)` on SQL query sinks (`E_TAINT_PARAM_VIOLATION` / `E_TAINT_RETURN_VIOLATION`) with lowering strictly through auditable `@sanitizer` functions or bound parameters.
- **End-to-End Tooling & Migration Parity:** Synced TextMate grammar (`editors/textmate/`), byte-identical VS Code extension (`zed/tooling/vscode_ext/`), PEG grammar (`zed/grammar/syntax.peg`), LSP quick-fixes, MCP resources/prompts, `zedc skill --full`, and pure-Zed `codemod_v091_grammar.zed`.

### Direct Pure-Zed ZIR → Kintex-7 `.bit` Hardware Backend, 46-Harness MCP TUI, Browser Playground, & Formal Verification
- **Direct Silicon Bitstream Pipeline (`--target=kintex7 --part=xc7k70t`):** Pure-Zed ZIR-to-bitstream lowering supporting arbitrary bit-exact integer widths (`int[lo..=hi]`, `CARRY4`, `DSP48E1`, `BRAM36`/`SRL`), silicon-exact `prjxray-db` `xc7k70t` FAR geometry, word-50 Hamming ECC, EXDC LUT6 minimization + bounded-conflict incremental CDCL SAT sweeping/packing/miter FEC, pure-Zed `.bit` cycle emulator/verifier, and optional `--emit=fasm` / `--emit=sv`.
- **46-Harness `zedc mcp install` TUI & `zedi` Multi-Line Editor:** Interactive checkbox terminal UI covering all 46 supported AI coding agent harnesses across Linux, macOS, and Windows with non-destructive JSON/JSONC/TOML/YAML merges and optimistic-lock MCP patch editing; syntax-highlighted auto-indent multi-line editor in `zedi` with Futamura-unified REPL semantics.
- **Real Pure-Zed Browser Playground WASM ABI & `libzed` HTML API Docs (`zedpl.org/api/`):** Compiler-backed pure-Zed WASM playground bridge (`docs/site/wasm/`) and automated pure-Zed HTML API docs with LSP-parity `[symbol]` hyperlinks and strict CSP compliance.
- **Formal Proofs (`1,268` `.lean` Files, `0` `sorry`, All Lean Citations Synced):** Machine-checked zero-trust proofs verified under `lean --trust=0 -DwarningAsError=true` with external `.olean` axiom auditing and `leanchecker`.
- **Compile-Speed, Sub-C Native Backends, & Bootstrapped Self-Fuzzing:** Eliminated quadratic compile-time hotspots (`O(N)` passes + `s1_incr_cache`), wired FMA3/AVX2/NEON/RV64GCV/SSE2 scalar-`f32` passes, expanded bit-exact C99-vs-Zed hardware-PMU benchmark coverage (`722+` pairs + FastFilter `xorfilter`), and shipped deterministic multi-shard local/Colab bootstrapped self-fuzzing harnesses with bounded `ddmin` minimization.

### Known Limitations & Experimental Surfaces (Targeted for `v0.9.2`)
- **Experimental `--proof-report` / `--emit-lean`:** Per-function `@refines` certificate synthesis and `--emit-lean` export in `zedc check` are experimental in `v0.9.1` and will be tightened to fail-closed proof obligation checking in `v0.9.2` (the compiler's own `1,268`-file `verify/lean/` formal proof suite is independently checked under `lean --trust=0 -DwarningAsError=true`).
- **`zedi` / `zedsh` Execution Engine:** W^X native JIT fast-path is enabled on `x86_64-linux` for pure constant integer expressions; all general expressions and all non-`x86_64-linux` targets (`aarch64-linux`, `riscv64-linux`, macOS, Windows) execute through the checked `ws_eval` interpreter, with full multi-ISA JIT planned for `v0.9.2`.
- **`libzed` Cross-Platform I/O & Networking:** `os_proc_run` and `os_random_bytes` currently target Linux x86-64 syscalls and `socket_rt.zed` currently implements loopback TCP (full cross-OS process/CSPRNG, UDP/Unix/remote TCP, and exporting the remaining internal `libzed` modules are scheduled for `v0.9.2`).
