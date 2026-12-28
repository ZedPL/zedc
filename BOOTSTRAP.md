# Zed Reproducible Bootstrap & `Zed0` Release Chain

This document specifies the pure-Zed reproducible bootstrap chain (`scripts/build_pure_zed_release.sh`), the zero-C-shim pure-Zed runtime bundle (`lib/zed/rt/libzed_rt_pure.a` + `lib/zed/rt/zed_start.o`), live self-hosting fixpoint verification, Wheeler Diverse Double-Compiling (DDC) and Trusted Computing Base (TCB) audit criteria, and the completed Rust-bootstrap retirement record.

> **Current Status (100% Pure-Zed Self-Hosted, Zero C Shims):** The Rust `stage0` bootstrap compiler (`crates/`, `Cargo.toml`), legacy pre-retirement compiler prototypes (`zed/compiler/`, `zed/bootstrap_full/`), and legacy C99 runtime/TTY shims have been **retired** from `main`, with historical genesis sources permanently preserved at the immutable genesis git tag. Zed builds end-to-end as a pure-Zed self-hosted compiler: [`zed/selfhost/zedc_full/boot_main.zed`](zed/selfhost/zedc_full/boot_main.zed) + [`zed/selfhost/stage1_driver/`](zed/selfhost/stage1_driver/main.zed) + [`zed/backend/`](zed/backend/x64_full/zed.manifest) + [`zed/prelude/`](zed/prelude/rt_unified_pure/rt_unified_manifest.zed) live-bootstrap through a bit-for-bit hermetic `stage2 -> stage3 == stage4` zero-leak (`ZED_S1_VERIFY_LIVE_ZERO=1`) fixpoint linked directly against pure-Zed `libzed_rt_pure.a` + `zed_start.o` with zero Rust, zero Cargo, zero Cranelift, zero LLVM, zero C runtime shims, and zero `-lm`. Pure-Zed releases build via [`scripts/build_pure_zed_release.sh`](scripts/build_pure_zed_release.sh) using a SHA-256-verified pure-Zed `zedc` bootstrap binary supporting `emit-obj`.

See [Self-Hosting and Bootstrap Architecture](design/06-tooling-and-architecture/02-self-hosting-and-bootstrap.md) for the normative specification.

---

## 1. Repository Hygiene & Binary-Free History

Compiled executables are **never** committed to git history. Instead:

1. The retired Rust `stage0` host compiler sources and genesis release assets are permanently preserved at the archived Rust genesis tag in git history (with logical lineage labels recorded inside [`zed/bootstrap/manifest.zed`](zed/bootstrap/manifest.zed) and [Section 6](#6-manifest-schema-zedbootstrapzed0v1)).
2. `scripts/build_pure_zed_release.sh` refuses floating `releases/latest` downloads unless `--allow-latest` is explicitly passed, verifies every downloaded or cached bootstrap binary against its expected per-host SHA-256 digest **before** setting executable permissions (`chmod +x`), and accepts an explicit pure-Zed bootstrap binary via `--bootstrap-bin` / `ZED_BOOTSTRAP_BIN` (with optional `--bootstrap-sha256` / `ZED_BOOTSTRAP_SHA256`).
3. Every release publishes a machine-verifiable [`zed.bootstrap.zed0.v1`](#6-manifest-schema-zedbootstrapzed0v1) JSON manifest recording full 256-bit BLAKE3 digests for every stage in the linear append-only chain anchored back to `stage0`.
4. **Strict ELF Hygiene:**
   - Every stripped standalone **user** executable emitted by self-compiled `zedc` stays strictly below `1,048,576` bytes (`< 1 MB`), with zero compiler symbols (defined or undefined), zero host `DT_RPATH` / `DT_RUNPATH` entries, zero DWARF debug bytes, and zero unexpected `DT_NEEDED` dynamic libraries.
   - Stripped self-hosted **compiler** executables have zero host RPATHs, zero DWARF debug bytes, zero RWX `PT_LOAD` segments, zero `-lm` linkage, and zero Rust/Cranelift code linked in.

---

## 2. Pure-Zed Bootstrap Architecture & Zero-C-Shim Runtime

The self-hosted compiler and bootstrap verification modules live in two layers:

| Layer / Module | Role |
| --- | --- |
| [`zed/selfhost/zedc_full/boot_main.zed`](zed/selfhost/zedc_full/boot_main.zed) + [`zed/selfhost/stage1_driver/`](zed/selfhost/stage1_driver/main.zed) | Pure-Zed multi-module self-hosting compiler and four-standalone-binary CLI (`zedc` via `host_main.zed`, `zedc-cross` via `cross_main.zed`, `zedi` via `zedi_main.zed`, `zedsh` via `zedsh_main.zed`) compiling workspaces directly to native object files (`emit-obj`) and WASI (`wasm32-wasip1`) with zero Rust and zero Cranelift. |
| [`zed/prelude/rt_unified_pure/`](zed/prelude/rt_unified_pure/rt_unified_manifest.zed) + [`zed/prelude/rt_exports_s1_full/`](zed/prelude/rt_exports_s1_full/s1_full_gap_exports.zed) + [`zed/prelude/rt_exports_s1_gap/`](zed/prelude/rt_exports_s1_gap/s1_gap_os_cli.zed) + [`zed/prelude/rt_exports_s1_tail/`](zed/prelude/rt_exports_s1_tail/s1_tail_dl_zabi_abi.zed) | Pure-Zed zero-C-shim runtime archive (`lib/zed/rt/libzed_rt_pure.a`) and CRT-free startup entry (`lib/zed/rt/zed_start.o`), including pure-Zed POSIX/Win32 raw-mode TTY handling for interactive `zedc mcp install` (zero C runtime shims, zero Rust, zero Cranelift, zero GC, zero `-lm`). |
| [`zed/bootstrap/stage1.zed`](zed/bootstrap/stage1.zed) + [`stage1/`](zed/bootstrap/stage1/manifest.zed) | Self-hosted frontend, ZIR elaborator, optimizer, certificate checker (`s1_verify_zir_cert`), bounded evaluator, and ELF planner. |
| [`zed/bootstrap/fixpoint.zed`](zed/bootstrap/fixpoint.zed) | Hermetic fixpoint verifier, cross-directory path-invariance checker, and `zed.fixpoint.stage23.v1` JSON emitter. |
| [`zed/bootstrap/ddc.zed`](zed/bootstrap/ddc.zed) + [`ddc/elf_audit.zed`](zed/bootstrap/ddc/elf_audit.zed) | Wheeler Diverse Double-Compiling (DDC) verifier, Trusting-Trust detector, post-link ELF64 `W^X` & x86-64 machine-code verifier, and `zed.tcb.ddc.v1` report emitter. |
| [`zed/bootstrap/equiv_scale_bench.zed`](zed/bootstrap/equiv_scale_bench.zed) | 70/70 equivalence verifier and 1-to-16 core compilation-time scaling analyzer (`zed.bootstrap.equiv_scale.v1`). |
| [`zed/bootstrap/manifest.zed`](zed/bootstrap/manifest.zed) | Full 256-bit `Zed0` release-chain seal verifier, `O(1)` seal slot comparator, and `zed.bootstrap.zed0.v1` manifest emitter. |

### Zero-C-Shim Pure-Zed Runtime Architecture

`lib/zed/rt/libzed_rt_pure.a` and `lib/zed/rt/zed_start.o` — staged directly from pure-Zed sources via `scripts/build_pure_zed_release.sh stage-pure-rt` with zero C compiler invocations — form the complete host runtime boundary. It has zero C shims, zero `libc` / `<math.h>` (`-lm`) dependencies on Linux (`-static -nostdlib`), and zero garbage-collector dependencies, providing:

- **Cross-OS & Cross-ISA Portability:** Freestanding syscall/OS-intrinsic runtime bundles for Linux (`x86_64`, `aarch64`, `riscv64`), macOS (`x86_64`, `aarch64`), and Windows (`x86_64`, `aarch64`), plus pure-Zed raw-mode TTY support.
- **Exact Deterministic Perceus Reference Counting:** Deterministic heap refcounting with `rc == 1` in-place reuse, zero-leak exit verification (`ZED_S1_VERIFY_LIVE_ZERO=1`, asserting `g_s1_live_objects == 0` with `rc=86` leak trap), and opt-in hardened audit checks (`ZED_RT_STRICT=1`).
- **Box, Pair, String & Bytes Layouts:** Box/pair allocation with in-place reuse and inline 16-byte immortal-header UTF-8 strings and `Bytes` matching `.rodata` layouts.
- **Persistent Collections:** Persistent arrays (`[T]`) with CoW reuse, persistent AVL trees (`Map` and `Set`), coalescing `IntervalSet`, and `ZSet` collections.
- **OS I/O & Arbitrary-Precision Numerics:** CLI `argv` capture, direct OS stdio and bulk filesystem I/O, 120-bit incremental cache hashing, and exact Perceus-RC `BigInt` and `Rational` arithmetic.
- **Standard Builtins, Pure-Zed Math, Dispatch & `ZABI v1`:** Pure-Zed transcendental/floating-point builtins (zero `-lm`), higher-order array methods, structural equality, membership, streams, codecs, dynamic dispatch, a zero-leak scoped recursion memoizer, and `ZABI v1` dynlib loading / shared Perceus context / RELRO primitives.

### Pure-Zed Release & Fixpoint Flow (`scripts/build_pure_zed_release.sh`)

1. **SHA-256-Verified Bootstrap Acquisition (`bootstrap`):** Accepts a local pure-Zed bootstrap binary directly via `--bootstrap-bin` (or copies `ZED_BOOTSTRAP_BIN` with optional `--bootstrap-sha256` / `ZED_BOOTSTRAP_SHA256` verification), or downloads a release asset for `--bootstrap-tag` into `dist/bootstrap/<tag>-<asset>` (never floating `releases/latest` unless `--allow-latest` is passed), verifying its SHA-256 digest against `--bootstrap-sha256`, the pinned per-host table, or release `SHA256SUMS.txt` **before** `chmod +x` and on every cache reuse.
2. **Pre-Flight Capability Check (`detect_emit_obj_mode`) & Pure-Zed Seed Contract:** Probes the supplied bootstrap binary on a minimal one-line module (`main() -> int = 0;`) for `emit-obj` (falling back to `build --emit-obj` only if the binary produces a non-empty object file) and aborts fail-closed before staging the pure-Zed runtime if neither succeeds.
   > **Pure-Zed Bootstrap Seed Contract:** The retired Rust genesis binary does **not** pass `detect_emit_obj_mode` or adapt cleanly to `build --emit-obj`: it has no `emit-obj` subcommand, rejects bare `build --emit-obj` unless `--backend pure-zed` is passed, and predates the current self-hosted `boot_main.zed` module graph. Self-hosting builds of `main` strictly require a pure-Zed `zedc` bootstrap seed supporting `emit-obj` (supplied via `--bootstrap-bin` / `ZED_BOOTSTRAP_BIN`, or via `--bootstrap-tag <pure-zed-tag>`).
3. **Pure-Zed Runtime Staging, Stage 2 Build & Version Sync (`build-native`):** Stages `lib/zed/rt/libzed_rt_pure.a` and `lib/zed/rt/zed_start.o` directly from pure-Zed sources (`stage-pure-rt`, zero C shims, zero `-lm`), injects the validated release version and build commit into isolated staged copies of `zed/selfhost/zedc/version_info.zed`, `zed/selfhost/stage1_driver/cli_targets.zed`, and `zed/selfhost/zedc_full/cli_parse_flags.zed` (leaving tracked sources untouched), emits `s2.o` from `zed/selfhost/zedc_full/host_main.zed`, and links `s2_zedc` directly against `zed_start.o` + `libzed_rt_pure.a`.
4. **Hermetic Stage 3 == Stage 4 Fixpoint (`--fixpoint`):** Runs `s2_zedc` and `s3_zedc` inside `env -i PATH=/nonexistent ZED_S1_VERIFY_LIVE_ZERO=1`, asserting bit-for-bit equality `sha256(s3.o) == sha256(s4.o)`.
5. **Four-Binary Staging & Test Suite (`test-suite`):** Compiles and stages all four standalone binaries (`zedc` from `host_main.zed`, `zedc-cross` from `cross_main.zed`, `zedi` from `zedi_main.zed`, `zedsh` from `zedsh_main.zed` — zero `ln -sf` symlinks) plus orthogonal `lib/zed/backends/` dynlibs into `dist/stage/zedpl-<tag>-<target>/`, verifies `--version` parity against the release tag, and executes the curated release smoke suite plus discovered RTG, stdlib, and corpus checks under `ZED_S1_VERIFY_LIVE_ZERO=1` (with full repository discovery run by [`scripts/check_all_test_suites.sh`](scripts/check_all_test_suites.sh)).
6. **WASI Build (`build-wasi`):** Builds a host `zedc` in an isolated staging directory (cleaned up automatically via an `EXIT`/`INT`/`TERM` trap), compiles `wasi_main.zed` to `wasm32-wasip1`, validates with `wasm-validate`, and runs `wasmtime` smoke and test suites.

---

## 3. Historical Rust-Genesis Fixpoint & Wheeler DDC Record

Before retiring the Rust `stage0` host compiler, the initial self-hosting cutover verified both hermetic `stage1 -> stage2 == stage3` fixpoint convergence and Wheeler Diverse Double-Compiling (DDC) across distinct host compilation paths.

### Verified Genesis Fixpoint Artifacts (`x86_64-unknown-linux-gnu`)

| Artifact | Size (bytes) | SHA-256 Digest | Notes |
| --- | ---: | --- | --- |
| `stage1_A` (historical Rust `zedc`: `Release` + `OptLevel::Speed` + `ld.lld`) | `6,558,576` | `b2b79b3deb7da745b1778b9a007ce5f9f56f013fd2e2bd0b3b432951cb27ed48` | Host-compiled genesis compiler (`stage1 != stage2`). |
| `stage2.o == stage3.o` (self-emitted ELF64 `.o`, `1,344` functions) | `1,761,096` | `ad75b0e6c9fd1646c172e5be8616406f20f40bef4174ed8af810b556328542c0` | Bit-identical across `stage1 -> stage2` (`~117 s`) and `stage2 -> stage3` (`~5 s`, `> 22x` faster) from distinct directories. |
| `stage2 == stage3` (stripped `-O2 -g0 -no-pie -Wl,--build-id=none -s`) | `1,293,328` | `c4bf5b444bfcda91e41f64f6f912de4be25830e27c1e1f184e8a84cfedb79371` | Bit-identical ELF (`blake3 = 243a856518328501a198cd1583856e5f57f059b60aad8bc7895b743856bdff20`), `0` debug bytes, `0` RWX segments, `0` compiler syms. |
| `stage2 == stage3` (unstripped `-g0` link) | `1,382,816` | `2ef6dd93bfb9199de9f90033f3a15a525b8def08f6fc17e9607046cfd9301994` | Linked from the exact same `1,761,096`-byte `stage2.o == stage3.o`. |

### Wheeler Diverse Double-Compiling (DDC) & Post-Link TCB Audit

1. **Genuinely Diverse Host Compilation Paths (`stage1_A != stage1_B -> stage2_A == stage2_B`):**
   - **Path A (`stage1_A`):** Historical Rust `zedc` with `MiddleEndLevel::Release`, `OptLevel::Speed`, proof-driven lowering enabled, and `ld.lld` (`6,558,576` B, `sha256 = b2b79b3deb7da745b1778b9a007ce5f9f56f013fd2e2bd0b3b432951cb27ed48`).
   - **Path B (`stage1_B`):** Historical Rust `zedc` with `MiddleEndLevel::Off`, `OptLevel::Fast`, proof-driven lowering disabled, and the system `cc` linker (`7,907,224` B, `sha256 = 301110c3c18b7bd08c1223fcaa95f0b801a1525d2e0c7bdc58e78af6b8b957f0`).
   - Both hermetically compiled the same source tree from distinct directories under `env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0`, yielding bit-identical `stage2_A.o == stage2_B.o` (`1,761,096` B) and `stage2_A == stage2_B` (`1,293,328` B).
2. **Real Trusting-Trust Trojan Negative Control:** Injecting a self-reproducing source payload into Path A produces a self-consistent trojan fixpoint (`stage2_trojan == stage3_trojan`) that is deterministically caught when compared against clean diverse `stage2_B` (`trojan_detected: true`, `error_code: 4`).
3. **Formal Kernel & `TraceOrderCert` Self-Verification:**
   - Sealed proof kernel axioms and compiler-pass formal models (all top-level Lean 4 proof modules locked by `verify/lean/baseline.lock`, alongside the `2,241` axiom-guarded core theorems in `verify/lean/ZedVerify.lean`) are machine-checked under `bash scripts/check_lean_proofs.sh` (`lean --trust=0 -DwarningAsError=true`) using only standard Lean core axioms (`propext`, `Classical.choice`, `Quot.sound`; zero `sorryAx`).
   - Compiled self-hosted bootstrap TCB modules pass independent `TraceOrderCert` verification (`Grade::Proved`) on both `PreSpecZir` and `ResidualZir`, with 1-byte digest tampers and uncertified recursive call-graph SCCs rejected fail-closed.
4. **Post-Link Native ELF64 & x86-64 Machine-Code Audit:**
   - `elf_audit.zed` verifies every `PT_LOAD` segment satisfies `W^X` (`0` `RWX` segments), `PT_GNU_STACK` is non-executable, `.text` is executable and non-writable, and `.debug_*` byte count is `0`.
   - `31` linked x86-64 routines are decoded at instruction boundaries, verifying zero privileged/shellcode opcodes (`syscall`, `sysenter`, `sysret`, `int imm8`, `hlt`, `cli`, `sti`, `in`/`out`, `wrmsr`/`rdmsr`), bounded instruction-aligned branch targets, and valid `ret`/`ud2`/tail-`jmp` terminators.

---

## 4. Historical Genesis Equivalence & 1-to-16 Core Scaling Baseline

At the Rust-retirement cutover, apples-to-apples native code generation between the retired Rust `zedc` and self-compiled native `stage2` established:

- **Equivalence Coverage (`70 / 70` targets, `0` divergences):** `25/25` compiler/language live hardware equivalence targets, `14/14` `libzed` core-domain equivalence programs, and `31/31` falsification corpus programs (`zed/corpus/01-word-count` through `31-typechecker`).
- **Live 1-to-16 Core Native `.o` Emission Scaling (`64` multi-function Zed units, bit-identical aggregate 256-bit BLAKE3 across `1, 2, 4, 8, 16` cores, `stage2` digest `17e5ce92de029e705a734e6911af7e1d215c68ccfac3c9f8662912bdbe9cc111`):**

| Cores | Retired Rust `zedc` (`us`) | Self-Compiled `stage2` (`us`) | Aggregate Output Invariance |
| ---: | ---: | ---: | --- |
| 1 | `354,421` | `164,389` | Exact 256-bit match (`parity_1c = 0.46x`, `stage2` `2.16x` faster) |
| 2 | `181,186` | `84,627` | Exact 256-bit match |
| 4 | `91,653` | `45,310` | Exact 256-bit match |
| 8 | `48,721` | `22,179` | Exact 256-bit match |
| 16 | `33,071` (`10.72x`) | `19,082` (`8.61x`) | Exact 256-bit match (`parity_16c = 0.58x`, `stage2` `1.73x` faster) |

---

## 5. Verification Commands

Run the pure-Zed bootstrap, hermetic `stage2 -> stage3 == stage4` fixpoint verification, full zero-leak test suite, WASI build, and Lean 4 formal proofs:

```bash
# 1. Supply a SHA-256-verified pure-Zed zedc bootstrap binary supporting `emit-obj`
#    (or fetch a published pure-Zed release tag with `--bootstrap-tag <tag> --bootstrap-sha256 <hex>`)
BOOT_BIN="/path/to/pure-zed-zedc"

# 2. Build pure-Zed zedc and verify hermetic Stage 3 == Stage 4 fixpoint (zero Rust, zero Cargo, zero LLVM, zero -lm)
bash scripts/build_pure_zed_release.sh build-native \
  --target x86_64-linux \
  --tag <release-tag> \
  --bootstrap-bin "$BOOT_BIN" \
  --out-dir dist/out \
  --fixpoint

# 3. Run the pure-Zed four-binary, ABI, language, and selfhost test suites (ZED_S1_VERIFY_LIVE_ZERO=1)
bash scripts/build_pure_zed_release.sh test-suite \
  --bin-dir dist/stage/zedpl-<release-tag>-x86_64-linux/bin

# 4. Optional: build and validate the WASI target (requires wasm-validate and wasmtime)
bash scripts/build_pure_zed_release.sh build-wasi \
  --tag <release-tag> \
  --bootstrap-bin "$BOOT_BIN" \
  --out-dir dist/out

# 5. Verify Lean 4 formal soundness proofs (--trust=0, zero sorryAx) and baseline lock
bash scripts/check_lean_proofs.sh
bash scripts/check_lean_proofs.sh --check-baseline-lock
```

---

## 6. Manifest Schema (`zed.bootstrap.zed0.v1`)

`zed/bootstrap/manifest.zed` emits strict RFC-8259 JSON conforming to schema `zed.bootstrap.zed0.v1` (illustrated below with the sealed genesis dimensions):

```json
{
  "schema": "zed.bootstrap.zed0.v1",
  "ok": true,
  "error_code": 0,
  "tags": {
    "rust_bootstrap": "<rust-genesis-tag>",
    "zed0": "<zed0-seal-tag>"
  },
  "chain": {
    "stage0_digest": "<64-hex BLAKE3-256>",
    "stage1_digest": "<64-hex BLAKE3-256>",
    "stage2_digest": "243a856518328501a198cd1583856e5f57f059b60aad8bc7895b743856bdff20",
    "stage3_digest": "243a856518328501a198cd1583856e5f57f059b60aad8bc7895b743856bdff20",
    "ddc_stage2_b_digest": "243a856518328501a198cd1583856e5f57f059b60aad8bc7895b743856bdff20",
    "seal_digest": "<64-hex BLAKE3-256>",
    "stage2_elf_bytes": 1293328
  },
  "verdicts": {
    "fixpoint_equal": true,
    "ddc_equal": true,
    "chain_linked": true,
    "hygiene_clean": true,
    "tags_valid": true,
    "rust_retired": true
  },
  "coverage": {
    "compiler_units": 25,
    "libzed_core_count": 14,
    "corpus_passed": 31,
    "postlink_tcb_routines": 31
  }
}
```

---

## 7. Completed Rust-Bootstrap Retirement Criteria

All seven retirement criteria were satisfied prior to removing `crates/` and `Cargo.toml` from `main` (preserving the historical Rust genesis sources in git history):

1. `70/70` end-to-end equivalence across compiler units, `libzed` core modules, and `31/31` corpus programs compiled directly by `stage2`.
2. Zero open soundness defects.
3. Reproducible `1 -> 16` core compilation-time baseline recorded.
4. `TraceOrderCert` + Lean 4 `--trust=0` proof kernel replay.
5. Self-hosted runtime replacing all host Rust runtime dependencies (subsequently cut over to the zero-C-shim pure-Zed `libzed_rt_pure.a` + `zed_start.o` runtime).
6. Post-link TCB machine-code verification on stripped `stage2`.
7. Hermetic `stage2 == stage3` fixpoint and Wheeler DDC `stage2_A == stage2_B`.
