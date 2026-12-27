# Codegen and Targets (Part 2 (§7.3–§7.9))

> **Previous:** [Part 1 (§1–§7.2)](./04-codegen-and-targets.md)

### 7.3 Per-OS / Per-ISA ABI and FFI Call-Lowering Architecture

Both internal Zed calls (which may optimize private calling conventions freely after whole-module analysis) and OS/FFI (`@foreign` / `@export("c")`) call boundaries are driven by one declarative `AbiSpec` covering all **6 ABI profiles**:

| ABI Profile | Targets | Arg Registers | Return Registers | Callee-Saved Registers | Shadow / Stack / Alignment | Platform-Specific Mandatory Rules |
|---|---|---|---|---|---|---|
| **SysV AMD64** | `x86_64-linux`, `x86_64-macos` | GPR: `rdi, rsi, rdx, rcx, r8, r9`; FP: `xmm0..xmm7` (`al` = XMM count for varargs) | `rax, rdx` (16 B `Word` direct) / `xmm0, xmm1` | `rbx, rbp, r12..r15` | `0 B` shadow; `rsp % 16 == 0` before `call`; 128 B red zone (disabled in `@cryptosafe`) | Leading `_` symbol prefix on `x86_64-macos`; raw `syscall` (`rax, rdi, rsi, rdx, r10, r8, r9`) on Linux. |
| **Win64 x64** | `x86_64-windows` | 4 shared register slots (`rcx/xmm0, rdx/xmm1, r8/xmm2, r9/xmm3`); rest on stack | `rax` / `xmm0`; 16 B `Word` & aggregates `> 8 B` via hidden caller pointer in `rcx` (shifting args to `rdx, r8, r9`) | `rbx, rbp, rdi, rsi, r12..r15` **AND `xmm6..xmm15`** (160 B!) | **Mandatory 32 B shadow (home) space** above return address on every call; `rsp % 16 == 0`; `0 B` red zone | Synthesized pure-Zed **`__chkstk`** invoked for frames `>= 4096 B` (probing every 4 KiB guard page downward); mandatory **SEH `.pdata` (`RUNTIME_FUNCTION`) + `.xdata` (`UNWIND_INFO` / `UNWIND_CODE`)** on every non-leaf function with canonical epilogue sequence. |
| **AAPCS64 Linux** | `aarch64-linux` | GPR: `x0..x7`; FP/SIMD: `v0..v7`; indirect struct ptr in `x8` | `x0, x1` (16 B `Word` direct) / `v0..v3` (HFAs) | `x19..x28, x29 (fp), x30 (lr), d8..d15` | `0 B` shadow; hardware-enforced 16 B `sp` alignment; `0 B` red zone | Raw Linux `svc #0` (`x8` = syscall nr, `x0..x5` args); LSE atomics feature-gated with LL/SC baseline. |
| **Apple ARM64** | `aarch64-macos` | GPR: `x0..x7`; FP/SIMD: `v0..v7`; indirect ptr in `x8`; **all variadic args on stack** | `x0, x1` (16 B `Word` direct) / `v0..v3` | `x19..x28, x29, x30, d8..d15` | `0 B` shadow; 16 B `sp` align; stack args `< 8 B` pack to natural alignment | **`x18` strictly reserved** (excluded from allocatable set); **leading `_` symbol prefix**; `ADRP` + `ADD`/`LDR` `PAGE21`/`PAGEOFF12` (and `GOT_LOAD_PAGE21`/`PAGEOFF12` via `__got`); JIT pages use `MAP_JIT` + `pthread_jit_write_protect_np` + `sys_icache_invalidate`. |
| **Windows ARM64** | `aarch64-windows` | GPR: `x0..x7`; FP/SIMD: `v0..v7`; indirect ptr in `x8` | `x0, x1` (16 B `Word` direct) / `v0..v3` | `x19..x28, x29, x30, d8..d15` | `0 B` shadow; 16 B `sp` align; `0 B` red zone | **`x18` strictly reserved** for Windows TEB (excluded from allocatable set); **`__chkstk`** invoked for frames `>= 4096 B` (`x15 = bytes / 16`); mandatory **ARM64 SEH `.pdata`/`.xdata`** (packed 1-word `RUNTIME_FUNCTION` where eligible or full ARM64 unwind codes). |
| **Wasm32 WASI** | `wasm32-wasip1` / `wasm32-wasi` | Typed Wasm value-stack params (`i32`/`i64`/`f32`/`f64`/`v128`) | Multi-value `(i64, i64)` for 16 B `Word` or linear-memory out-pointer | Structured Wasm locals (no physical spill registers) | Linear-memory shadow stack via global `$__stack_pointer` (16 B aligned) | Direct `wasi_snapshot_preview1` imports; zero raw syscalls or hardware unwind tables. |

**Win64 16-Byte `Word` ABI & Unix-Structured Path Note:** On SysV AMD64 and all AArch64 ABIs, Zed's 16-byte `Word { tag: u64, payload: u64 }` passes and returns in two registers (`(rax, rdx)` or `(x0, x1)`). On Win64 x64, external C ABI functions (`@export("c")` / `@foreign`) strictly follow Microsoft's rule (16-byte structs pass and return by hidden pointer in `rcx`), while Zed-internal `fastcc` functions keep `(rax, rdx)` register-pair returns with zero stack round-trip! On both `x86_64-windows` and `aarch64-windows`, the runtime OS boundary (`zed/selfhost/rt/win_path.zed`) translates canonical Unix-structured Zed paths (`/c/work/app.zed` ↔ `\\?\C:\work\app.zed`, `//server/share/a.zed` ↔ `\\?\UNC\server\share\a.zed`, relative `a/b` ↔ `a\b`) while rejecting `..`, raw `\`, forbidden Win32 characters, trailing `.`/space, and reserved DOS device names ([Part III, 06 §6.3](../03-core-calculus-and-semantics/06-ports-capabilities-and-units.md#portable-unix-structured-paths-and-win32-boundary-translation)).

### 7.4 Parameterized Lowerer, `ArchRegModel`, and `ArchSchedModel`

To prevent N-target code duplication and divergence across `x86_64`, `aarch64`, and `wasm32`, the pure-Zed backend shares one SSA block-parameter lowerer, one `O(N log N)` Wimmer–Franz SSA linear-scan register allocator, and one list instruction scheduler parameterized purely by declarative per-target tables:

1. **Parameterized MIR Lowerer (`AbiSpec` + `IsaLowering`):**
   - Lowers legalized Low ZIR (post-tree-shake, post-contification, post-Perceus RC) into SSA block-parameter MIR (`zed/backend/x64_full/`, `zed/backend/arm64_full/`, `zed/backend/wasm_full/`).
   - Call/return/prologue/epilogue synthesis reads `AbiSpec` directly (`shadow_space_bytes`, `callee_saved_gpr`, `callee_saved_vec`, `reserved_regs`, `stack_probe_threshold`, `symbol_prefix`, `emit_seh_unwind`), so Linux, macOS, and Windows share the exact same x86-64 or AArch64 instruction selection rules.
   - All instruction encoders compute encodings algorithmically (REX/VEX/EVEX/ModRM/SIB on x86-64; 32-bit fixed instruction fields on AArch64; LEB128/bytecode on Wasm32) and enforce `decode(encode(inst)) == inst` round-trip verification.
2. **Wimmer–Franz SSA Linear-Scan Register Allocator (`ArchRegModel`):**
   - Operates strictly in `O(N log N)` using a start-position min-heap for unhandled intervals and per-register balanced interval trees for active/inactive intervals, parameterized by `ArchRegModel`:
     - **`allocatable_gpr` / `allocatable_vec`:** Computed as `isa_regs & ~abi.reserved_regs` (automatically removing `rsp`/`rbp` on x86-64, `sp`/`x29`/`x30` on all AArch64 targets, and **`x18`** on `aarch64-macos` and `aarch64-windows`).
     - **`operand_form`:** Handles x86-64 two-address destructive ops (`dst == src0`, inserting minimal coalesced moves only when `src0` remains live) vs. AArch64 three-address non-destructive ops (`add xd, xn, xm`).
     - **`fixed_constraints`:** Pre-colors fixed-register operands (x86-64 `idiv` in `rax:rdx`, variable shift count in `cl`, call argument/return registers, callee-saved clobber masks including `xmm6..xmm15` on Win64).
     - **`par_copy` resolution:** Lowers SSA block-parameter parallel copies cycle-safely using a dedicated scratch register (`r11` on x86-64, `x16`/`x17` IP0/IP1 on AArch64) or register swap without corrupting live values.
     - **`spill_layout`:** Assigns `8 B` aligned GPR spill slots and `16 B` aligned vector spill slots, reserving `32 B` below frame locals on Win64 for outgoing shadow space and emitting exact SEH `UNWIND_CODE` / DWARF CFI frame offsets simultaneously.
     - **Rideau–Leroy allocation validator & three-tier unified-ABI codegen:** `zed/backend/x64_full/check_alloc.zed` and `zed/backend/arm64_full/tier_codegen/alloc_validate.zed` (backed by `verify/lean/RegAllocCheck.lean`) validate semantic `(vreg -> phys_reg | spill_slot)` preservation across register allocation and parallel copies; `zed/backend/x64_full/tier_codegen/tier_config.zed` and `zed/backend/arm64_full/tier_codegen/tier_config.zed` formalize three unified-ABI presets (`baseline` / `quick` / `o3`), while `zed/tooling/zed_cert_verify/stack_depth.zed` certifies concrete post-link binary stack depth against `@stack(bytes: N)`.
3. **Register-Pressure-Aware Instruction Scheduler (`ArchSchedModel`):**
   - Runs a deterministic `O(N log N)` list scheduler per basic block parameterized by `ArchSchedModel`:
     - **Latency & critical-path ranking:** Hides load-to-use (`3–5` cycles), integer multiply (`3–4` cycles), and FP/FMA (`4–5` cycles) latencies by prioritizing nodes on the longest downward latency chain.
     - **Pressure throttling:** Tracks live GPR and vector counts against `ArchRegModel` headroom (`14` allocatable GPRs on x86-64 vs. `26–27` on AArch64), immediately preferring value-killing instructions when live pressure approaches `allocatable - 2` to prevent avoidable spills.
     - **ISA macro-fusion & pairing:** Keeps `cmp`/`test` adjacent to `jcc` on x86-64; keeps `adds`/`subs`/`cmp` adjacent to `b.cc` and pairs adjacent stack/frame loads & stores into `ldp`/`stp` on AArch64.
     - **`@cryptosafe` barrier:** Forbids hoisting or reordering secret-tainted operations across `DOIT`/`DIT` boundaries or breaking `select_spectre_guard` sequences.

### 7.5 Built-In Pure-Zed Binary Emitters and Zero-External-Linker Linkers

Implemented as the pure-Zed package **`zed/backend/link/`** (`PortCaps = []`, `24` `.zed` modules + `zed.manifest`), format-neutral `UnitImage` caches (`unit_image.zed`, `reloc_apply.zed`, `reg_sched_model.zed`, `link_bytes.zed`) are dispatched through `dispatch.zed` (`link_for_target`, `link_demo_by_index`, `link_all_seven_demos`) and `abi_spec.zed` (`TargetTriple`: `#x86_64Linux`, `#aarch64Linux`, `#x86_64Macos`, `#aarch64Macos`, `#x86_64Windows`, `#aarch64Windows`, `#wasm32Wasi`) into four built-in pure-Zed binary emitters & linkers (`elf64_link.zed`, `macho64_link.zed` + `macho64_lc.zed` + `macho64_fixups.zed` + `macho64_codesign.zed` + `sha256.zed`, `pe_coff_link.zed` + `pe_coff_tables.zed`, and `wasm32_wasi_link.zed`, verified by canonical target demos in `link_demos.zed` and `link_demos_win.zed`) — eliminating every external system linker and OS SDK on the cross-compilation path:

1. **ELF64 Emitter & Static/Dynamic Linker (`x86_64-linux`, `aarch64-linux`):**
   - Performs `--gc-sections` atom reachability mark-sweep from `_start` / `@export` roots and deterministic section layout (`PT_LOAD` RX `.text`, RO `.rodata`, RW `.data`/`.bss`, `PT_GNU_STACK` non-executable).
   - Resolves all x86-64 (`R_X86_64_PC32`, `PLT32`, `64`, `GOTPCREL`) and AArch64 (`R_AARCH64_CALL26`, `JUMP26`, `ADR_PREL_PG_HI21`, `ADD_ABS_LO12_NC`, `LDST64_ABS_LO12_NC`) relocations directly into linked section bytes, synthesizing branch veneers/islands automatically when call distance exceeds AArch64's `±128 MiB` `BL` range.
   - Emits pure-Zed Linux syscall startup `_start` (`argc`/`argv`/`envp` extraction -> `main` -> `exit_group`), producing **zero-`PT_INTERP`, zero-`DT_NEEDED` fully static ELF64 binaries `< 1 MB`** with optional `.debug_line` DWARF 5 sections and Sealed Object Boundary local symbol binding.
2. **Mach-O 64 Emitter, Chained-Fixups Linker & Built-In Ad-Hoc SHA-256 Code Signer (`x86_64-macos`, `aarch64-macos`):**
   - Emits 64-bit Mach-O executables (`MH_MAGIC_64`, `CPU_TYPE_X86_64` / `CPU_TYPE_ARM64`, `MH_EXECUTE`, `MH_NOUNDEFS | MH_DYLDLINK | MH_TWOLEVEL | MH_PIE`) laid out on 16 KiB Apple Silicon page alignment (compatible with both 4 KiB x86-64 and 16 KiB ARM64 macOS kernels!):
     - Segments: `__PAGEZERO` (`0..4 GiB`), `__TEXT` (RX: `__text`, `__stubs`, `__const`, `__cstring`), `__DATA_CONST` (RO-after-fixup: `__got`), `__DATA` (RW: `__data`, `__bss`), and `__LINKEDIT` (RO).
     - Load commands: `LC_SEGMENT_64`, `LC_DYLD_CHAINED_FIXUPS`, `LC_DYLD_EXPORTS_TRIE`, `LC_SYMTAB`, `LC_DYSYMTAB`, `LC_LOAD_DYLINKER` (`/usr/lib/dyld`), `LC_LOAD_DYLIB` (`/usr/lib/libSystem.B.dylib` only — no macOS SDK `.tbd` files required because Zed embeds the minimal typed symbol table for POSIX/Mach primitives in `libSystem.B.dylib`), `LC_BUILD_VERSION`, `LC_MAIN`, deterministic BLAKE3-derived `LC_UUID`, and `LC_CODE_SIGNATURE`.
   - **Chained fixups (`LC_DYLD_CHAINED_FIXUPS`):** Encodes modern `dyld_chained_fixups_header`, `dyld_chained_starts_in_image`, and `DYLD_CHAINED_PTR_64_BIND` / `DYLD_CHAINED_PTR_64_REBASE` chains directly inside `__DATA_CONST.__got` and `__DATA`, linking `__stubs` trampolines (`adrp x16, slot@GOTPAGE; ldr x16, [x16, slot@GOTPAGEOFF]; br x16` on ARM64; `jmp [rip + got_slot]` on x86-64) with zero Apple `ld64` dependency.
   - **Built-in ad-hoc SHA-256 `LC_CODE_SIGNATURE`:** Because Apple Silicon enforces mandatory code signatures on every executed Mach-O image, the Mach-O linker computes and appends a complete `CS_MAGIC_EMBEDDED_SIGNATURE` SuperBlob containing a `CS_MAGIC_CODEDIRECTORY` (`version = 0x20400`, `flags = CS_ADHOC | CS_LINKER_SIGNED`, `hashType = CS_HASHTYPE_SHA256`, `pageSize = 12` [4 KiB], `execSegBase`/`execSegLimit`/`execSegFlags = CS_EXECSEG_MAIN_BINARY`) hashing every 4 KiB code page from offset `0` to the signature offset. Cross-compiled binaries from Linux, Windows, or `zedc.wasm` execute immediately on macOS ARM64/x86-64 with zero `codesign` step.
3. **PE32+ / COFF Emitter & Linker (`x86_64-windows`, `aarch64-windows`):**
   - Emits DOS stub + `PE\0\0` signature + COFF header (`IMAGE_FILE_MACHINE_AMD64` `0x8664` / `IMAGE_FILE_MACHINE_ARM64` `0xAA64`) + PE32+ Optional Header (`Magic = 0x20B`, `Subsystem = IMAGE_SUBSYSTEM_WINDOWS_CUI | GUI`, `DllCharacteristics = HIGH_ENTROPY_VA | DYNAMIC_BASE | NX_COMPAT | TERMINAL_SERVER_AWARE`, deterministic zero `TimeDateStamp`, computed PE checksum).
   - Sections: `.text` (RX), `.rdata` (RO: `.rodata` constants, `.xdata` SEH unwind tables, and synthesized Import Directory Table / ILT / IAT / Hint-Name entries importing strictly standard OS DLLs `kernel32.dll`, `ws2_32.dll`, `bcrypt.dll`, `ntdll.dll`), `.pdata` (RO: address-sorted `RUNTIME_FUNCTION` array registered in Data Directory #3 `Exception Table`), `.data` (RW), and `.reloc` (RO: base relocation directory enabling full 64-bit ASLR).
   - Emits indirect IAT call thunks (`call [rip + iat_rva]` on x64; `adrp + ldr + blr` on ARM64) directly from declarative OS import tables — requiring zero Windows SDK `.lib` files, zero `link.exe`, and zero MinGW toolchain.
4. **Wasm32 / WASI Preview 1 Emitter (`wasm32-wasip1` / `wasm32-wasi`):**
   - Emits validated Wasm32 binaries directly from structured RVSDG `Gamma`/`Theta` regions (Type, Import `wasi_snapshot_preview1`, Function, Table, Memory, Global `$__stack_pointer`, Export `memory`/`_start`, Element, Code, and Data sections) with Wasm SIMD128 vector lowering (CLI `--simd128` flag planned) and zero external `wasm-ld` invocation.

### 7.6 Native vs. WASI (`zedc-wasm32-wasi.wasm`) PMU Benchmark Methodology and 7-Artifact CI Release Pipeline

#### Empirical Native vs. WASI (`zedc-wasm32-wasi.wasm`) Compile-Speed PMU Decision Benchmark

Because self-hosted `zedc` compiles to `wasm32-wasip1` (`wasm32-wasi`, published as `zedc-wasm32-wasi.wasm`) as well as all 6 native OS/ISA binaries, compiler distribution policy is grounded in reproducible hardware-PMU measurements comparing native host `zedc` against `zedc-wasm32-wasi.wasm` (executed under `wasmtime` and V8/Node):

1. **Benchmark Workloads:**
   - **Workload A (Full Self-Compilation):** Compiling the entire self-hosted `zedc` compiler (`zed/selfhost/` + `zed/backend/`) from scratch to native `stage3`.
   - **Workload B (Corpus & Pure-Zed Verification Suites):** Compiling and checking all 39 falsification corpus `.zed` files (25 top-level programs) plus the 15-part pure-Zed selfhost verification suite (95 modules), 15-module `selfhost_bench_suite` (110 modules total), 11-module `pure_zed_gap_closure` suite, and 25-module `pure_zed_pre_retire_parity` suite.
   - **Workload C (Incremental Edit Latency):** Single-module dirty-cone re-check and `UnitImage` relink (modeling LSP / `zedc dev` turnaround).
2. **Pinned Hardware-PMU & Scaling Protocol:**
   - Executed on a quiet, CPU-pinned host with `ZED_BENCH_REQUIRE_PMU=1` (failing closed on counter multiplexing), recording wall-clock time, hardware `RetiredInstructions`, peak RSS, cold startup latency, and **multi-core scaling at `1, 2, 4, 8, 12, 16` cores** (`Speedup(p)` and parallel efficiency vs. single-threaded WASI Preview 1).
   - **Distribution policy:** Native hosts receive minimal peak RSS (`~2.4 MiB` vs. `~21 MiB` for Wasm runtimes), full 1-to-16 core work-stealing speed, and zero external runtime dependency via the 6 native release binaries, while **`zedc-wasm32-wasi.wasm`** ships alongside them as the universal zero-install portable compiler, interactive browser playground compiler, and independent Diverse Double-Compiling (DDC) cross-check host.

#### Seven-Artifact CI Release Pipeline

Every tagged release executes a deterministic, self-tested 5-stage release pipeline:

1. **Hermetic Fixpoint & Wheeler DDC Verification:** Build `stage1 -> stage2 == stage3` on Linux `x86_64` under `env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0` across distinct directories (`dir_a` vs. `dir_b`), assert bit-for-bit SHA-256 and BLAKE3 equality (`stage2.o == stage3.o` and `stage2 == stage3`), and verify Wheeler DDC (`stage2_A == stage2_B` via diverse host compilation and `zedc-wasm32-wasi.wasm`).
2. **Seven-Target Build & Zero-SDK Cross-Compilation (`6 Native + wasm32-wasip1`):** Produce and validate all **7 release binaries** with zero external platform SDKs:
   - `zedc-x86_64-linux` (ELF64, SysV AMD64)
   - `zedc-aarch64-linux` (ELF64, AAPCS64 Linux)
   - `zedc-x86_64-macos` (Mach-O 64 + chained fixups + ad-hoc SHA-256 `LC_CODE_SIGNATURE`, SysV AMD64)
   - `zedc-aarch64-macos` (Mach-O 64 + chained fixups + ad-hoc SHA-256 `LC_CODE_SIGNATURE`, Apple ARM64)
   - `zedc-x86_64-windows.exe` (PE32+ / COFF + IAT + SEH `.pdata`/`.xdata` + `.reloc`, Win64 x64)
   - `zedc-aarch64-windows.exe` (PE32+ / COFF ARM64 + IAT + SEH `.pdata`/`.xdata` + `.reloc`, Windows ARM64)
   - `zedc-wasm32-wasi.wasm` (`--target wasm32-wasip1 --wasi`, Wasm32 WASI Preview 1)
3. **Cross-Host Bit-Identity Attestation:** Cross-compile identical pure-Zed target workspaces across Linux, macOS, Windows, and `zedc-wasm32-wasi.wasm` (`wasmtime`) and assert **identical SHA-256 and BLAKE3 digests across all 7 outputs** regardless of host OS or ISA.
4. **Native Self-Test & Pure-Zed Suite Matrix:** Execute every artifact natively on its platform runner (`ubuntu-latest`, `ubuntu-24.04-arm`, `macos-15-intel`, `macos-15` Apple Silicon, `windows-latest` x64, `windows-11-arm`, and `wasm-validate` + live `wasmtime` for `zedc-wasm32-wasi.wasm`), running `zedc --version`, `zedc info --json`, `zedc targets`, `zed/lib/arch/arch_test.zed`, and all 110 pure-Zed selfhost verification and benchmark modules (`zedc check --deny-warnings --dot-assign` + `zedc test --no-cache --dot-assign` + `zedc bench --dot-assign --size 64`) with `live_objects() == 0`.
5. **Checksums & Bootstrap Chain Attestation:** Publish all 7 release binaries alongside deterministic `SHA256SUMS.txt` and machine-verifiable `zed.bootstrap.zed0.v1` bootstrap chain records ([`BOOTSTRAP.md`](../../BOOTSTRAP.md), [`docs/BOOTSTRAPPING.md`](../../docs/BOOTSTRAPPING.md)).

### 7.7 Two-Axis `S0` Compiler Specialization (`HostSpec × TargetProfile`), Modular Entry Points & Compact Release Matrix

**Normative:** Because `zedc` is a self-hosted pure-Zed program compiled through Universal Partial Evaluation (`S0` PE) and interprocedural tree-shaking, compiling `zedc` itself is parameterized along **two completely orthogonal `S0` architectural specification axes** so adding new CPU, GPU, Wasm, or embedded MCU backends (AVR, ARM Cortex-M, RISC-V RV32, Xtensa) NEVER bloats compilers that do not need them:

1. **Axis 1 — `HostSpec` (the platform `zedc` itself runs on):**
   - Specifies `{ os, isa, abi, cores, simd_tier, numeric_impl, sched_mode }` for the `zedc` executable itself (e.g., `x86_64-linux`, `aarch64-macos`, `x86_64-windows`, `wasm32-wasip1`).
   - `S0` PE specializes `zedc`'s own OS substrate (`libzed.sys.arch.os.*`), ISA primitives (`libzed.sys.arch.isa.*`), concurrency runtime (erasing the multi-core work-stealing scheduler and atomic RC instructions completely on single-core or `wasm32-wasip1` hosts), and host numeric implementations (erasing irrelevant alternative software/hardware numeric implementations for the chosen host ISA).
2. **Axis 2 — `TargetProfile` (the exact set of output targets & capabilities compiled into that `zedc` build, independent of `HostSpec`):**
   - A compile-time `S0` descriptor `{ targets: TargetSet, gpu: GpuTargetSet, mcu: McuTargetSet, jit: bool, lsp: bool, dwarf: bool, numeric_emulation: NumFormatSet }` specifying every target architecture and optional compiler subsystem that the resulting `zedc` binary can emit.
   - Because target-backend dispatch (`lower_for_target`, `abi_for_target`, `link_for_target`, `numeric_lower_for_target`, `gpu_emit_for_target`) branches over `S0`-constant `TargetProfile` membership, `S0` PE + dead-code/dead-data elimination strips **every unrequested ISA lowerer, instruction encoder, object/executable linker (`ELF64`/`Mach-O`/`PE32+`/`Wasm`/`HEX`/`UF2`), GPU emitter (`PTX`/`SPIR-V`/`Metal`/`WGSL`), MCU backend, unused numeric emulation table, and unused scheduler/runtime helper** down to **zero emitted bytes**.
   - Requesting an omitted `--target <t>` at runtime fails closed with `#targetNotCompiledIn(t, enabled_targets)` (and `zedc targets` / `zedc info --json` report the exact compiled-in `TargetProfile`).

#### Modular Library & CLI Entry Points

Rather than hard-wiring a single monolithic `main`, `zedc` exposes its compiler driver as a `TargetProfile`-parameterized pure-Zed library with pre-wired CLI entry points (selectable via `zedc build --entry <name> --target <host>`):

<pre><code><b>struct</b> TargetProfile {
    targets: TargetSet,
    gpu: GpuTargetSet,
    mcu: McuTargetSet,
    jit: <b>bool</b>,
    lsp: <b>bool</b>,
    dwarf: <b>bool</b>,
}

<i>/// General library entry point specialized at S0 to `profile`.</i>
compile_with_profile(p: TargetProfile, req: CompileReq) -&gt; CompileOut | CompileErr { ... }

run_cli_with_profile(p: TargetProfile, args: [<b>Utf8String</b>]) -&gt; <b>int</b> { ... }

<i>/// Pre-wired CLI entry points for compact &amp; general zedc builds:</i>
main(args: [<b>Utf8String</b>]) -&gt; <b>int</b> = run_cli_with_profile(PROFILE_ALL, args);

main_self(args: [<b>Utf8String</b>]) -&gt; <b>int</b> = run_cli_with_profile(PROFILE_SELF, args);

main_cpu_only(args: [<b>Utf8String</b>]) -&gt; <b>int</b> = run_cli_with_profile(PROFILE_CPU_ONLY, args);

main_wasm_only(args: [<b>Utf8String</b>]) -&gt; <b>int</b> = run_cli_with_profile(PROFILE_WASM_ONLY, args);

main_mcu_avr(args: [<b>Utf8String</b>]) -&gt; <b>int</b> = run_cli_with_profile(PROFILE_MCU_AVR, args);</code></pre>

#### Dual-Flavor Release Matrix (`full` + `self` per Native Host + `wasm32-wasi` + Specialized Profiles)

| Release Artifact Pattern | `HostSpec` | Compiled-In `TargetProfile` | Purpose |
|---|---|---|---|
| `zedc-<host>-full` (all 6 native hosts) | `{x86_64,aarch64}-{linux,macos,windows}` | `PROFILE_ALL` (all CPU + Wasm + enabled GPU/MCU targets) | Universal zero-SDK cross-compiler |
| `zedc-<host>-self` (all 6 native hosts) | `{x86_64,aarch64}-{linux,macos,windows}` | `profile_same_as(HOST_SPEC)` (strictly its own OS + ISA only) | Minimal-footprint native compiler (single lowerer + single linker, zero GPU/MCU/cross tables) |
| `zedc-<host>-cpu` (optional profile) | Any native host | `PROFILE_CPU_ONLY` (CPU + Wasm, `gpu = {}`) | GPU-less server/CI compute compiler |
| `zedc-wasm32-wasi.wasm` (`full` + `wasm-only`) | `wasm32-wasip1` (single-core, no scheduler) | `PROFILE_ALL` / `PROFILE_WASM_ONLY` | Portable universal cross-compiler & tiny browser playground compiler |
| `zedc-<host>-mcu-<family>` (post-§14) | Any native host or `wasm32-wasip1` | `{#avr8}` / `{#armCortexM}` / `{#rv32imac}` / `{#xtensa}` | Compact embedded / Arduino cross-compiler (zero desktop linkers/GPU/scheduler) |

**Specialization Bit-Identity Invariant:** Compiling any Zed workspace `W` for target `T` using `zedc-<host>-self` (or any specialized `TargetProfile` with `T in profile.targets`) **MUST** emit a **bit-for-bit identical** SHA-256 / BLAKE3 output binary to compiling `W` for `T` using `zedc-<host>-full` (and identical across all hosts).

### 7.8 Four Standalone Toolchain Binaries (`zedc`, `zedc-cross`, `zedi`, `zedsh`) and Orthogonal `ZABI v1` Dynamic Libraries

**Normative:** Official Zed toolchains ship **four genuinely separate standalone `main` binaries** — each defining its own minimal CLI option set in its own `main` entrypoint and including **only** what it needs via compile-time (`S0`) partial evaluation and dead-code tree-shaking (zero `argv[0]` symlink dispatch, zero runtime foreign-target error gates):

1. **`zedc` (`zed/selfhost/zedc_full/host_main.zed`; `zedc.wasm` via `docs/site/wasm/zedc_wasm_host.zed`):**
   - A **self-contained, statically-linked host-only compiler** containing strictly the host's native ISA backend and OS linker via partial evaluation + dead-code tree-shaking (zero foreign backends, zero dynamic backend loader, zero `zedi`, zero `zedsh`).
   - Defines its **own host-only CLI option set**: `--target`, `--backend-dir`, and `--list-backends` do **not** exist in `zedc`'s CLI parser — passing any of them is simply an unrecognized CLI option (usage exit code `2`), because foreign backends are structurally absent rather than rejected by a special target-gate error code.
   - The WebAssembly host build (`zedc.wasm`, `docs/site/wasm/zedc_wasm_host.zed`) compiles unconditionally to WASM32 with only a `wasi` mode flag (no target-slug parameter; `zedc-cross.wasm` owns multi-target selection).
2. **`zedc-cross` (`zed/selfhost/zedc_full/cross_main.zed`; `zedc-cross.wasm` + `libzed_{be,os}_*.wasm`):**
   - Standalone **orthogonal `ZABI v1` dynamic cross-compiler** defining its own multi-target CLI option set (`--target`, `--list-backends`, `--backend-dir`, `--part`, `--emit=bit|fasm|sv`, `--standalone`, `--wasi`) with zero `zedi` or `zedsh` code.
   - Dynamically loads an **orthogonal pair** from the **`12` `ZABI v1` shared-library plugins** (`8` ISA/accelerator backends × `4` OS-intrinsic libraries, `#none` for bare-metal targets) on demand — including direct ZIR -> Kintex-7 `.bit` FPGA synthesis with bit-exact `int[0..=N]` / `int[lo..=hi]` hardware bit-widths in `libzed_be_kintex7` — and exposes `zedc-cross --list-backends [--json]`, `zedc-cross targets [--json]`, and `--backend-dir <dir>`:
     - **8 ISA/accelerator backend dynlibs:** `libzed_be_x64`, `libzed_be_arm64`, `libzed_be_riscv64`, `libzed_be_wasm`, `libzed_be_kintex7`, `libzed_be_ptx`, `libzed_be_spirv`, `libzed_be_mcu` (platform suffix `.so` on Linux, `.dylib` on macOS, `.dll` on Windows, `.wasm` for `zedc-cross.wasm`).
     - **4 OS-intrinsic dynlibs:** `libzed_os_linux`, `libzed_os_macos`, `libzed_os_windows`, `libzed_os_wasi` (`#none` for `kintex7`, `ptx`, `spirv`, `mcu`, and `wasm32-standalone`).
   - **Executable-relative backend lookup (NEVER `bin/lib`, zero `LD_LIBRARY_PATH`):** `zed/lib/dynlib_v2/prefix_libdir_resolver.zed` and `zed/selfhost/bins/zedc_cross/libdir_resolver.zed` resolve backend directories strictly relative to the live executable path (stripping repeated `/` or `\` separators and any trailing `/bin`, `\bin`, or Windows `shims` segment so `~/.local/bin///` resolves to `~/.local/lib/zed/backends/`, failing closed with `#errBinLibForbidden` if any derived path contains `bin/lib`). Exact search priority:
     1. `--backend-dir <dir>` CLI flag,
     2. `$ZED_BACKEND_DIR` environment variable,
     3. `<prefix>/lib64/zed/backends/` (Fedora / RHEL / multilib `lib64`),
     4. `<prefix>/lib/zed/backends/` (Debian / Arch / Homebrew / Nix / Windows / tarballs),
     5. `<exe_dir>/backends` (or relative `./backends/` URLs for `zedc-cross.wasm`).
     Users NEVER set `LD_LIBRARY_PATH`, `DYLD_LIBRARY_PATH`, or `PATH` overrides to load backends.
3. **`zedi` (`zed/selfhost/zedc_full/zedi_main.zed`) & `zedsh` (`zed/selfhost/zedc_full/zedsh_main.zed`):**
   - **`zedi`** (*"Jedi"*) is a standalone REPL/interpreter binary with its own CLI option set (`-e`/`--eval`, script execution, syntax-highlighted multi-line TTY editor, `--interp`, `--batch`, `--json`, `--version`, `--help`) — tree-shaken to exclude all AOT/cross compiler backends, `zedsh`, LSP, and MCP.
   - **`zedsh`** is a standalone shell binary with its own CLI option set (`-c`, script+args, interactive shell, `-i`, `-l`/`--login`, `--interp`, `--json`, `--version`, `--help`) — tree-shaken to exclude compiler backends, `zedi`, LSP, and MCP.
4. **Strict C Symbol Isolation (`@export("c")` Only & Hidden `__zed_zabi_v1_manifest`):**
   - Enforced fail-closed by `zed/lib/dynlib_v2/zabi_c_export_visibility_gate.zed` and formally proved in `verify/lean/zed_zabi_hidden_c_isolation.lean`: every `ZABI v1` shared library defaults to **hidden symbol visibility** (`STV_HIDDEN` on ELF64, `N_PEXT` private-extern on Mach-O 64, non-dllexport on PE/COFF).
   - **ONLY** declarations explicitly annotated `@export("c")` (plus the single immutable manifest anchor) enter the OS C dynamic export table (ELF `.dynsym`, Mach-O export trie, PE Export Directory). All Zed-native functions and runtime symbols stay strictly hidden from the OS C namespace and are discovered solely through the immutable, canonical-digest-verified **`__zed_zabi_v1_manifest`** table (`ZABM` format, 128-bit signature digests, zero leakage across System V visibility merging).
5. **Shared `ZedRtContext` Perceus RC Conservation Across Dylib Boundaries:**
   - Host `zedc-cross` and each loaded `ZABI v1` dynlib execute a fail-closed wire handshake (`zed/lib/dynlib_v2/zabi_plugin_wire_codec.zed`: `ZABIP1\0\1` header, `abi_major = 1`, `rc_layout_version = 1`, `perceus_layout_hash`, 62-bit Perceus context cookie, and trailing 32-byte BLAKE3-256 digest) binding both sides to a single shared **`ZedRtContext`** allocator and RC table.
   - Owned transfers (`ownedTransfer`), scoped cross-dylib borrows (`borrowEnter` / `borrowDup` / `borrowExit`), and final drops (`dropToZero`) preserve exact Perceus refcount conservation (`live_objects() == 0`, zero double-free, zero dangling handles across arbitrary dylib chains; mechanized under `lean --trust=0` in `verify/lean/zed_zabi_perceus_cross_dylib.lean`, `zabi_rc_conservation_proof.lean`, and `zabi_borrow_mask_sound_proof.lean`).
6. **W^X `.zed_got` Dispatch Tables and Monotonic `Zed-RELRO`:**
   - Implemented by `zed/lib/dynlib_v2/zabi_got_relro_builder.zed` and proved in `verify/lean/zed_zabi_wx_relro_monotonic.lean`, `zabi_wx_relro_safety_proof.lean`, and `eager_startup_relro_proof.lean`: every cross-dylib call resolves through a page-aligned **`.zed_got`** table obeying strict Write-XOR-Execute (**`W^X`**: `.text` is `PROT_READ | PROT_EXEC` and never writable; `.zed_got` is never executable).
   - Supports **Mode A (lazy singleton `call_once`)** — populating a dylib's dedicated `.zed_got` pages once on first load with optional per-page `PROT_READ` sealing — and **Mode B (eager `DynLibs = [...]` startup verification)** — verifying every manifest digest and ABI hash before `main`, populating all slots, and applying an irreversible full-segment **`Zed-RELRO`** lock (`mprotect(.zed_got, PROT_READ)`) before transferring control to `main`, making every GOT target address permanently immutable thereafter.

### 7.9 Zero-C-Shim Pure-Zed Runtime (`libzed_rt_pure.a`), Wave-0 `__rt_*` Lowering & CRT-Free Entrypoints

**Normative:** To achieve a 100% C-free, `libc`-free native and WebAssembly execution stack, Zed replaces every legacy C runtime shim (`rt_shim.c`, `rt_shim_ecs_v091.h`, `mcp_tty_bridge.c`, `main_shim.c`) with a layered, non-circular **Zero-C-Shim pure-Zed runtime** selected via `--zero-c-shim` / `--rt-mode=pure-zed`:

| Runtime Tier | Pure-Zed Package / Module | Responsibility & Non-Circularity Invariant |
|---|---|---|
| **Wave-0 `__rt_*` Intrinsics** | `zed/backend/{x64,arm64,riscv64,wasm}_full/*_rt_lower_live.zed`, `zed/selfhost/stage1_driver/zero_shim_cutover/s1_rt_builtin_lower.zed` | Lowers primitive raw-pointer loads/stores, atomic RC CAS, inline `syscall`/`svc`/`ecall`/WASI imports, and CRT-free `_start` / `LC_MAIN` / `mainCRTStartup` directly to target ISA encodings with zero C compiler or libc CRT (`crt1.o`). |
| **Tier-0 Raw-Ptr Kernel** | `zed/prelude/rt_kernel/` (`rtk_mem_slab`, `rtk_vec_buf`, `rtk_str_box`, `rtk_os_linux_fs`) + `zed/prelude/rt_kernel_ext/` (`rtke_packed_dense_raw`, `rtke_os_portable_raw`) | Non-circular pure-Zed allocator, Perceus RC headers, flat vectors/strings, Option A packed primitives, Hurwitz `[Complex]`/`[Quat]`/`[Oct]` buffers, word-granularity `@dense` (`+1` zero guard word), and `@unboxed` flat structs — using strictly raw word/byte offsets (zero `Map()`, `Set()`, `.push()`, `++`, or `s1_*` calls). |
| **Tier-1 Drop-In & OS Units** | `zed/prelude/rt_core/`, `zed/prelude/rt_os/`, `zed/selfhost/codegen/rt_cutover/cutover_export_c_abi.zed` | Maps 100% of `s1_*` / `zed_s1_*` / `g_s1_*` C-ABI symbols via pure-Zed `@export_c("s1_*")` wrappers and emits native `Elf64_Sym` / `nlist_64` / `IMAGE_SYMBOL` tables with zero `.c` sources. |
| **Pure-Zed `.a` Archive & Deletion Gate** | `zed/selfhost/codegen/rt_archive/{rt_archive_builder,rt_archive_elf,rt_delete_c_shim_gate}.zed` | Emits standard GNU/SVR4 `ar` archive **`libzed_rt_pure.a`** (`!<arch>\n`, big-endian `/` SYMTAB, GNU `//` extended names) compatible with `ar`, `nm`, `ld`, `lld`, and Zed's static ELF64 linker (`cutover_static_elf_linker.zed`), gated fail-closed by an exhaustive **`444`-symbol `CShimDeletionCertificate`** (`405` `rt_shim.c` + `28` `rt_shim_ecs_v091.h` + `10` `mcp_tty_bridge.c` + `1` `main_shim.c`). |

1. **Zero silent C-shim fallback (`zero_shim_cli_bridge.zed`):** Under `--zero-c-shim` / `--rt-mode=pure-zed`, the driver verifies that every required runtime symbol resolves to a pure-Zed Tier-0/Tier-1/OS/CRT-free unit and rejects any reference to `rt_shim.c`, `rt_shim_ecs_v091.h`, `mcp_tty_bridge.c`, `main_shim.c`, or `libc` fail-closed.
2. **CRT-free static execution:** Linked Linux ELF64 executables enter directly at pure-Zed `_start` (`argc`/`argv`/`envp` extraction -> `main` -> `exit_group` syscall), macOS Mach-O binaries enter at `LC_MAIN`, Windows PE32+ binaries enter at `mainCRTStartup`, and Wasm32 WASI modules export `_start` — achieving `live_objects() == 0` under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` with zero C runtime glue.
