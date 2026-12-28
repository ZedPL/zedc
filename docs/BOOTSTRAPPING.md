# Bootstrapping Zed (`zedc` & `zedc-cross`) from Source

This guide documents how to independently reproduce the fast, pure-Zed self-hosted four-standalone-binary release — **`zedc`** (`host_main.zed`, self-contained statically-linked host-only compiler; `zedc.wasm` compiling unconditionally to WASM32 with only a `wasi` mode flag), **`zedc-cross`** (`cross_main.zed` + portable **`zedc-cross.wasm`** + `libzed_{be,os}_*.wasm`, loading orthogonal `libzed_be_{x64,arm64,riscv64,wasm,kintex7,ptx,spirv,mcu}` × `libzed_os_{linux,macos,windows,wasi}` **`ZABI v1`** dynlibs from `<prefix>/lib[64]/zed/backends/`, NEVER `bin/lib`, zero `LD_LIBRARY_PATH`; strict `@export("c")` symbol isolation, shared `ZedRtContext` Perceus RC conservation, W^X `.zed_got` + `Zed-RELRO`), **`zedi`** (`zedi_main.zed`, standalone interpreter/JIT/REPL), and **`zedsh`** (`zedsh_main.zed`, standalone shell) — with **zero LLVM, zero Rust/Cargo, and zero C++ toolchain** (delivering tiny build times), verify the hermetic bit-identical multi-stage fixpoint (`stage3.o == stage4.o`) and Wheeler Diverse Double-Compiling (DDC) equivalence, validate **zero-LLVM / zero-Cargo / zero-C++ / zero-Xcode / zero-Windows-SDK** cross-compilation across all 7 signed distribution targets plus `riscv64-linux` and direct Kintex-7 FPGA `.bit` bitstreams (`--target=kintex7 --part=xc7k70t --emit=bit|fasm|sv`, bit-exact `int[0..=N]` / `int[lo..=hi]` hardware bit-width synthesis), and verify zero external SDK dependencies.

- **Repository:** <https://github.com/ZedPL/zedc>
- **Standard Library:** <https://github.com/ZedPL/libzed>
- **Documentation & Live Playground:** <https://zedpl.org/>

---

## 1. Pure-Zed Seed Anchor (Zero-Rust Bootstrap)

Compiled executables are never committed to Git history. Rebuilding `zedc` from source requires **no Rust/Cargo toolchain and no C runtime shims** — only a verified prior pure-Zed `zedc` release binary (or any installed `zedc`) and the **Zero-C-Shim pure-Zed runtime** (`lib/zed/rt/libzed_rt_pure.a` + CRT-free `lib/zed/rt/zed_start.o`, built directly from `zed/prelude/{rt_kernel,rt_kernel_ext,rt_core,rt_os}/`, zero `libc` / `-lm` dependency).

### Fetch and Verify a Pinned Pure-Zed Seed Binary

```bash
git clone https://github.com/ZedPL/zedc.git
git clone https://github.com/ZedPL/libzed.git
cd zedc
export ZED_LIBZED_DIR="$(cd ../libzed && pwd)"

# Download and SHA-256 verify a pinned prior pure-Zed release seed binary
scripts/build_pure_zed_release.sh bootstrap --out build/bootstrap/seed_zedc
build/bootstrap/seed_zedc --version
build/bootstrap/seed_zedc info --json
```

You can also verify any downloaded release archive independently against `SHA256SUMS.txt` and its cryptographic SLSA (Supply-chain Levels for Software Artifacts) build provenance attestation (`gh attestation verify <archive> --repo ZedPL/zedc`).

> **Pure-Zed Seed Contract:** Self-hosting builds of `main` strictly require a SHA-256-verified pure-Zed `zedc` seed supporting `emit-obj` (supplied via `--bootstrap-bin` / `ZED_BOOTSTRAP_BIN` or `--bootstrap-tag <pure-zed-tag>`). The retired Rust genesis binary has no `emit-obj` subcommand, rejects bare `build --emit-obj` without `--backend pure-zed`, and predates the current `boot_main.zed` module graph.

---

## 2. Verify Workspace Formatting, Type Safety, & Formal Lean 4 Soundness

Before building the next stage, verify canonical formatting, static checking, capability isolation, and zero-trust Lean 4 proof kernel soundness (`--trust=0`, zero `sorryAx`):

```bash
build/bootstrap/seed_zedc fmt --check zed/selfhost/zedc_full/boot_main.zed
build/bootstrap/seed_zedc check --deny-warnings --dot-assign zed/selfhost/zedc_full/boot_main.zed
# Planned command (not yet implemented in zedc): `zedc ports ...`; use `check` today:
build/bootstrap/seed_zedc check zed/selfhost/zedc_full/boot_main.zed
lean --trust=0 -DwarningAsError=true verify/lean/ZedVerify.lean
```

---

## 3. Compile `stage2` (`zedc`) from the Pure-Zed Seed (Zero-C-Shim)

Use the verified seed binary (`seed_zedc`) to build the pure-Zed Zero-C-Shim runtime bundle (`libzed_rt_pure.a` + CRT-free `zed_start.o`), compile the pure-Zed self-hosting compiler (`zed/selfhost/zedc_full/boot_main.zed`), and link statically with **zero C runtime shims, zero `libc`, and zero `-lm`**:

```bash
mkdir -p build/bootstrap/{dir_a/zed,dir_b/zed,out}
cp -R zed/prelude zed/lib zed/selfhost zed/backend build/bootstrap/dir_a/zed/
cp -R zed/prelude zed/lib zed/selfhost zed/backend build/bootstrap/dir_b/zed/

# Build the Zero-C-Shim pure-Zed runtime archive + CRT-free entrypoint (zero C shims, zero libc/-lm, zero Python)
bash scripts/lib_zed_repo_gate.sh run unified-rt-pure -- \
  --compiler build/bootstrap/seed_zedc \
  --out-archive build/bootstrap/out/libzed_rt_pure.a \
  --out-start build/bootstrap/out/zed_start.o

# Seed binary compiles the pure-Zed compiler -> stage2.o -> stage2 (CRT-free static ELF)
ZED_S1_VERIFY_LIVE_ZERO=1 build/bootstrap/seed_zedc emit-obj \
  zed/selfhost/zedc_full/boot_main.zed \
  build/bootstrap/out/stage2.o

ld.lld -static -nostdlib --build-id=none -s \
  build/bootstrap/out/zed_start.o \
  build/bootstrap/out/stage2.o \
  build/bootstrap/out/libzed_rt_pure.a \
  -o build/bootstrap/out/stage2
```

For automated end-to-end Zero-C-Shim native or WASI release builds (building all four standalone binaries `zedc`, `zedc-cross`, `zedi`, and `zedsh`, all `12` `ZABI v1` plugins, `lib/zed/rt/{libzed_rt_pure.a,zed_start.o}`, and full Stage 3 == Stage 4 fixpoint verification), run:

```bash
scripts/build_pure_zed_release.sh build-native --target x86_64-linux --zero-c-shim --fixpoint --tag <release-tag>
```

---

## 4. Verify Hermetic Bit-Identical Fixpoint (`stage3 == stage4`)

Every self-compilation step runs under a completely cleared environment (`env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0 ZED_S1_VERIFY_LIVE_ZERO=1`) from two distinct source directory paths (`dir_a` vs. `dir_b`) to prove zero ambient tool dependency, zero timestamp leakage, zero host-path leakage, and zero runtime memory leaks:

```bash
# Stage 2 compiles the pure-Zed compiler from dir_a -> stage3.o / stage3
env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0 ZED_S1_VERIFY_LIVE_ZERO=1 \
  ./build/bootstrap/out/stage2 emit-obj \
  build/bootstrap/dir_a/zed/selfhost/zedc_full/boot_main.zed \
  build/bootstrap/out/stage3.o

ld.lld -static -nostdlib --build-id=none -s \
  build/bootstrap/out/zed_start.o \
  build/bootstrap/out/stage3.o \
  build/bootstrap/out/libzed_rt_pure.a \
  -o build/bootstrap/out/stage3

# Stage 3 compiles the identical pure-Zed compiler from dir_b -> stage4.o / stage4
env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0 ZED_S1_VERIFY_LIVE_ZERO=1 \
  ./build/bootstrap/out/stage3 emit-obj \
  build/bootstrap/dir_b/zed/selfhost/zedc_full/boot_main.zed \
  build/bootstrap/out/stage4.o

ld.lld -static -nostdlib --build-id=none -s \
  build/bootstrap/out/zed_start.o \
  build/bootstrap/out/stage4.o \
  build/bootstrap/out/libzed_rt_pure.a \
  -o build/bootstrap/out/stage4
```

### Cryptographic Fixpoint Check (SHA-256 and BLAKE3)

Both the relocatable object files and the linked stripped executables must be bit-for-bit identical:

```bash
cmp -s build/bootstrap/out/stage3.o build/bootstrap/out/stage4.o
cmp -s build/bootstrap/out/stage3   build/bootstrap/out/stage4

sha256sum build/bootstrap/out/stage3.o build/bootstrap/out/stage4.o \
          build/bootstrap/out/stage3   build/bootstrap/out/stage4

b3sum build/bootstrap/out/stage3.o build/bootstrap/out/stage4.o \
      build/bootstrap/out/stage3   build/bootstrap/out/stage4
```

Self-compiled `zedc` natively supports `--version`, `targets`, `fmt [--check] <in.zed>`, `check [--deny-warnings] [--dot-assign] <in.zed>`, `test`, `lsp`, `mcp`, and hermetic `emit-obj <in.zed> <out.o>` with zero external compiler dependencies.

### Wheeler Diverse Double-Compiling (DDC) Verification

To guard against self-reproducing Trusting-Trust compiler backdoors, build from two genuinely distinct seed compilers (e.g., a native `x86_64-linux` seed vs. the portable `zedc-wasm32-wasi.wasm` seed executed under `wasmtime`), hermetically compile the pure-Zed compiler source with each, and verify:

1. `sha256(seed_A) != sha256(seed_B)` (genuinely diverse compilation paths), AND
2. `sha256(stage3_A.o) == sha256(stage3_B.o)` and `blake3(stage3_A.o) == blake3(stage3_B.o)` (bit-identical self-compiled outputs).

For the permanent **Trusting-Trust genesis migration plan**, stepping-stone invariant (`bootstrap-step-N`), and full breaking-change migration ledger, see [Bootstrapping §5 on the GitHub Wiki](https://github.com/ZedPL/zedc/wiki/Bootstrapping#5-trusting-trust-bootstrap-chain--breaking-change-migration-ledger).

---

## 5. Verify Four Standalone Binaries (`zedc`, `zedc-cross`, `zedi`, `zedsh` + `ZABI v1`) & All 7 Zero-SDK Cross-Compilation Targets (+ `riscv64-linux` & Kintex-7 FPGA)

Zed ships **four genuinely separate standalone `main` binaries** across **7 signed distribution targets** and all **16 automated distribution channels** — each defining its own minimal CLI option set and tree-shaking unused subsystems via compile-time partial evaluation: host-only static **`zedc`** (`zed/selfhost/zedc_full/host_main.zed`, containing strictly the host backend with zero `--target`/`--backend-dir`/`--list-backends` options, plus `zedc.wasm` via `docs/site/wasm/zedc_wasm_host.zed` compiling unconditionally to WASM32 with only a `wasi` mode flag), **`zedc-cross`** (`zed/selfhost/zedc_full/cross_main.zed`, owning `--target`/`--list-backends`/`--backend-dir`/`--part`/`--emit`/`--standalone`/`--wasi` and dynamically loading **`12` orthogonal `ZABI v1` plugins** — `8` `libzed_be_{x64,arm64,riscv64,wasm,kintex7,ptx,spirv,mcu}` × `4` `libzed_os_{linux,macos,windows,wasi}` — from `<prefix>/lib64/zed/backends/` or `<prefix>/lib/zed/backends/`, NEVER `bin/lib`, zero `LD_LIBRARY_PATH`, enforcing `@export("c")`-only symbol isolation with hidden `__zed_zabi_v1_manifest`, shared `ZedRtContext` Perceus RC conservation, and W^X `.zed_got` + `Zed-RELRO`), standalone REPL/interpreter **`zedi`** (`zed/selfhost/zedc_full/zedi_main.zed`), and standalone shell **`zedsh`** (`zed/selfhost/zedc_full/zedsh_main.zed`) — each bundling the **Zero-C-Shim pure-Zed runtime** (`lib/zed/rt/libzed_rt_pure.a` + CRT-free `lib/zed/rt/zed_start.o`, zero C shims, zero `libc`) and compiled/linked directly by fast pure-Zed emitters and linkers (`zed/backend/x64_full/`, `zed/backend/arm64_full/`, `zed/backend/riscv64_full/`, `zed/backend/wasm_full/`, `zed/backend/fpga_kintex7/`, `zed/backend/link/`) with **zero LLVM, zero Cargo/Rust, zero C++, zero Xcode (`ld64`/`codesign`), and zero Windows SDK (`link.exe`)**:

| # | Target ID | Distribution Artifact | ABI Profile | Binary Format | Native CI Runner |
| --- | --- | --- | --- | --- | --- |
| 1 | `x86_64-linux` | `zedc-x86_64-linux` | SysV AMD64 | ELF64 (Write-XOR-Execute `W^X`, static/dynamic) | `ubuntu-latest` |
| 2 | `aarch64-linux` | `zedc-aarch64-linux` | AAPCS64 Linux | ELF64 (`W^X`, static/dynamic) | `ubuntu-24.04-arm` |
| 3 | `x86_64-macos` | `zedc-x86_64-macos` | SysV AMD64 (`_` prefix) | Mach-O 64 + chained fixups + ad-hoc SHA-256 `LC_CODE_SIGNATURE` | `macos-15-intel` |
| 4 | `aarch64-macos` | `zedc-aarch64-macos` | Apple ARM64 (`x18` reserved) | Mach-O 64 + chained fixups + ad-hoc SHA-256 `LC_CODE_SIGNATURE` | `macos-15` |
| 5 | `x86_64-windows` | `zedc-x86_64-windows.exe` | Win64 x64 (32 B shadow, Windows SEH unwind) | PE32+ / COFF + import table (IAT) + `.pdata`/`.xdata` + `.reloc` | `windows-latest` |
| 6 | `aarch64-windows` | `zedc-aarch64-windows.exe` | Windows ARM64 (`x18` TEB, SEH unwind) | PE32+ / COFF ARM64 + IAT + `.pdata`/`.xdata` + `.reloc` | `windows-11-arm` |
| 7 | `wasm32-wasi` | `zedc-wasm32-wasi.wasm` (`zedc.wasm`), `zedc-cross-wasm32-wasi.wasm` (`zedc-cross.wasm`), `libzed_{be,os}_*.wasm` | Wasm32 WASI Preview 1 | Wasm32 binary (`wasi_snapshot_preview1`) | `ubuntu-latest` (`wasmtime`) |

### Native Self-Test & Release Checksum Verification

Run the built compiler's own checks and tests directly on the target OS/architecture:

```bash
# Native binary verification (Linux / macOS / Windows)
./zedc-x86_64-linux --version
./zedc-x86_64-linux info --json
./zedc-x86_64-linux targets
./zedc-x86_64-linux check --deny-warnings --dot-assign zed/backend/abi/spec.zed
./zedc-x86_64-linux check --deny-warnings --dot-assign zed/backend/link/dispatch.zed
./zedc-x86_64-linux test --no-cache --dot-assign zed/tests/syntax/dot_assign_blocks.zed

# Run all 15 pure-Zed selfhost verification suites (95 modules), selfhost_bench_suite (15 modules),
# pure_zed_gap_closure (11 modules, t01..t11, PortCaps=[]), and pure_zed_pre_retire_parity (30 modules)
for dir in \
  zed/tests/selfhost_suite \
  zed/tests/selfhost_suite_part2 \
  zed/tests/selfhost_suite_part3 \
  zed/tests/selfhost_suite_part4 \
  zed/tests/selfhost_suite_part5 \
  zed/tests/selfhost_suite_part6 \
  zed/tests/selfhost_suite_part7 \
  zed/tests/selfhost_suite_part8 \
  zed/tests/selfhost_suite_part9 \
  zed/tests/selfhost_suite_part10 \
  zed/tests/selfhost_suite_part11 \
  zed/tests/selfhost_suite_part12 \
  zed/tests/selfhost_suite_part13 \
  zed/tests/selfhost_suite_part14 \
  zed/tests/selfhost_suite_part15 \
  zed/tests/selfhost_bench_suite \
  zed/tests/pure_zed_gap_closure \
  zed/tests/pure_zed_pre_retire_parity; do
  for suite in "$dir"/*.zed; do
    ./zedc-x86_64-linux check --deny-warnings --dot-assign "$suite"
    ./zedc-x86_64-linux test --no-cache --dot-assign "$suite"
  done
done
# Planned command (not yet implemented in zedc; refused with exit code 2): `zedc bench ...`.
# Today, verify the benchmark suite modules via `check` and `test` above.

# WASI Preview 1 validation and live execution
wasm-validate zedc-wasm32-wasi.wasm
wasmtime run zedc-wasm32-wasi.wasm --version

# Verify all 7 published release artifacts against SHA256SUMS.txt
sha256sum -c SHA256SUMS.txt
```

### Cross-Host Bit-Identity & FPGA Bitstream Attestation

Selecting `--target <target_id>` on `zedc-cross` constructs a pure compile-time (stage 0, `S0`) `TargetSpec` containing zero host-environment paths, timestamps, or host endianness leakage. Compiling the same pure-Zed workspace for any target triple — including `riscv64-linux` (verified under `qemu-riscv64`), `wasm32-standalone`, CUDA/SPIR-V GPUs, embedded MCUs, or the direct pure-Zed Xilinx Kintex-7 `.bit` backend (`--target=kintex7 --part=xc7k70t --emit=bit|fasm|sv`, with bit-exact `int[0..=N]` / `int[lo..=hi]` hardware bit-width synthesis and bounded incremental CDCL SAT LUT6/miter pass, verified by `zed/backend/fpga_kintex7/k7_bitstream_verifier.zed` and `scripts/test_kintex7_bitstream_sim.sh`) — produces identical SHA-256 and BLAKE3 digests across every host.

---

## 6. Verify Zero LLVM, Zero Xcode, & Zero External SDK Dependencies

Self-hosted `zedc` embeds declarative ABI specs (`zed/backend/abi/`), compile-time (`S0`) selected OS/architecture adapters (`libzed.sys.arch`), and built-in pure-Zed 7-target binary emitters/linkers (`zed/backend/link/`: ELF64, Mach-O 64 with ad-hoc SHA-256 `LC_CODE_SIGNATURE`, PE32+ with synthesized OS DLL import tables and Windows SEH `.pdata`/`.xdata` unwind tables, and Wasm32 WASI Preview 1).

Verify zero ambient SDK, C-compiler, or system-linker reliance:

1. **Empty `PATH` hermetic invocation:**
   ```bash
   env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0 \
     ./build/bootstrap/out/stage3 emit-obj input.zed output.o
   ```
   A build that attempts to shell out to `gcc`, `clang`, `ld`, `lld`, `link.exe`, Apple `ld64`, `codesign`, or `wasm-ld` fails immediately when `PATH=/nonexistent`.
2. **Standalone binary hygiene audit:**
   ```bash
   # Planned command (not yet implemented in zedc; refused with exit code 2): `zedc check-exe <bin>`
   readelf -d path/to/built_user_binary   # verify zero DT_RPATH / DT_RUNPATH
   readelf -S path/to/built_user_binary   # verify zero .debug_* sections
   readelf -l path/to/built_user_binary   # verify zero RWX PT_LOAD segments and non-exec GNU_STACK
   ```
   - Every stripped standalone user executable stays strictly below `1,000,000` bytes (`< 1 MB`), with `0` leaked compiler symbols across both defined and undefined symbol tables, `0` host `DT_RPATH`/`DT_RUNPATH` entries, `0` DWARF debug bytes, and `live_objects() == 0` on exit.
   - Cross-compiled macOS Mach-O binaries depend strictly on `/usr/lib/libSystem.B.dylib` with a self-computed ad-hoc SHA-256 `LC_CODE_SIGNATURE` (zero Xcode SDK or `codesign` required).
   - Cross-compiled Windows PE32+ binaries import strictly standard OS DLLs (`kernel32.dll`, `ws2_32.dll`, `bcrypt.dll`, `ntdll.dll`) with synthesized `.pdata`/`.xdata` SEH unwind tables and `.reloc` ASLR blocks (zero Windows SDK or `link.exe` required).

---

## 7. Hardware-PMU Scaling & Native vs. WASI Parity Verification

To reproduce bare-metal hardware performance-counter (PMU) `1x -> 8x` scaling checks and native vs. WASI Preview 1 output parity using pure-Zed `zedc` (zero Cargo/Rust), run the pinned single-core benchmark suite:

```bash
# Note: `zedc bench` is currently planned (exit code 2); use `check`/`test` for pure-Zed suite validation today:
for suite in zed/tests/selfhost_bench_suite/b0[1-8]_*.zed zed/tests/selfhost_bench_suite/b1[0-5]_*.zed; do
  ZED_RT_ASSERT_UNIQUE=1 taskset -c 0 \
    ./zedc-x86_64-linux test --no-cache --dot-assign "$suite"
done
```

This verifies bit-identical differential parity (`zed-kernel == JIT == stripped AOT ELF < 1 MB`), exact `native == wasi` output equality, `1x -> 8x` hardware `RetiredInstructions` scaling (`<= 9.0x` preferred / `< 10.5x` hard cap), peak RSS, binary sizes, and zero live heap leaks (`live_objects() == 0`).
