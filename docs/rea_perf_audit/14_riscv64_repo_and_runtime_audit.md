# RISC-V 64 (`riscv64-linux`) Full-Repository & Runtime Readiness Audit

**Audit Scope:** Full-repo survey of RISC-V 64 (`riscv64-linux`, `EM_RISCV = 243`, LP64D) readiness across `/home/luke/Work/zed-impl`: C runtime shims (`rt_shim.c`, `main_shim`, `mcp_tty_bridge.c`), `zed/backend/mcu_full/rv64_*.zed`, `zed/backend/riscv64_full/`, `zed/backend/link/`, `zed/backend/mcu_rv32/`, `zed/backend/mlir_llvm/`, `zed/selfhost/stage1_driver/`, `zed/selfhost/zedc_full/`, `.github/workflows/`, `scripts/build_pure_zed_release.sh`, and `verify/lean/`.

**Host & Verification Environment:** Fedora 45 `x86_64`, Clang `23.1.6` + `ld.lld 23.1.6` (no host `/usr/riscv64-linux-gnu` sysroot or `qemu-riscv64`), Zig `0.18.0-dev.1005+75d48dfff` (`/opt/zig-x86_64-linux-0.18.0-dev.1005+75d48dfff/zig cc` with bundled `riscv64-linux-gnu` glibc & `riscv64-linux-musl` sysroots + `lld`), Pure-Zed `/tmp/stage2_latest` (`/tmp/stage2_v19`) + `/tmp/rt_shim_v14.o` + `/tmp/main_shim_p6.o`, Lean `4.36.0`.

---

## 1. Executive Scorecard — Current RV64 Readiness by Subsystem

| Subsystem | Files Audited | Current Status | Key Blockers / Bugs |
|---|---|---|---|
| **C Runtime Shims** | `stage1_driver/rt_shim.c` (12,800 LOC), `/tmp/main_shim_p6.c`, `zedc_full/mcp_tty_bridge.c` | **99% Ready** (cross-compiles & full-links to RV64GC glibc/musl via `zig cc`) | **1 Clang `-Werror` bug:** `rt_shim.c:4519` unguarded GCC-only `noclone` attribute; no host `/usr/riscv64-linux-gnu` sysroot for bare `clang`. |
| **MCU/RV64 Encoder & ABI** | `zed/backend/mcu_full/rv64_{isa,encode,linux_abi,regalloc,backend_test}.zed` | **Unit tests PASS** (`ZED_RT_STRICT=0/1`) — **0 production callers** | RV64IM+CSR only (**0 RV64D/F FP ops**, 0 RV64A/C/Zba/Zbb); **live ABI bug** in `rv64_regalloc.zed` (`s1` allocated, `s0` saved); `rv64_linux_abi.zed` emits 120-byte bare `ET_EXEC` with `e_flags = 0` (**fails LP64D link**). |
| **RV64 Peephole & RVV 1.0** | `zed/backend/riscv64_full/peephole_rvv.zed`, `tests/peephole_rvv_tests.zed` | **Unit tests PASS** (`ZED_RT_STRICT=0/1`) — **0 production callers** | Standalone duplicate IR/opcodes (no `zed.manifest`); **CRITICAL bug** if wired: omits `blt`/`bltu`/`bgeu`/`jal` from barrier marking & displacement remapping (silent jump corruption). |
| **Built-In Linker** | `zed/backend/link/{abi_spec,elf_consts,elf64_link,unit_image,reloc_apply,dispatch,icf_relax}.zed` | **0% RV64 Support** | No `#riscv64` in `IsaKind`, no `EM_RISCV (243)`, no `e_flags` (`0x4`/`0x5`), no `R_RISCV_*` relocations, no `.rela.text` / PLT / GOT / `Bcc` relaxation. |
| **Stage 1 Driver (`stage1_driver`)** | `compiler.zed`, `main.zed`, `cli_post_retire.zed` | **0% RV64 Support** | `canonicalize_target` rejects `riscv64-linux`; no `riscv64_bridge` / `riscv64_elf64_emit` (clean 3-file drop-in mirrors `agy16b` ARM64 worktree). |
| **Selfhost CLI (`zedc_full`) & CI** | `boot_main.zed`, `target_types.zed`, `release.yml`, `cross-os-isa-syscalls.yml`, `build_pure_zed_release.sh` | **CI WIRED BUT BROKEN** | CI invokes `emit-obj --target riscv64-linux boot_main.zed s2.o`, but neither `boot_main.zed` nor `zedc_full/target_types.zed` nor `stage1_driver` accepts `riscv64-linux`! |
| **MLIR/LLVM & Certs** | `zed/backend/mlir_llvm/{intrinsics,targets,llvm_text}.zed`, `zed/tooling/zed_cert_verify/` | **Partial metadata only** | `mlir_llvm/intrinsics.zed` has `#arch_riscv64` (`Zbb`/`FD`), but `targets.zed`/`llvm_text.zed` only have `mcu_rv32im`; `mop_verify/selfcert_e2e.zed` returns `#badIsa` for `#riscv64`. |
| **Lean 4 Proofs** | `verify/lean/RiscvPeepholeSound.lean` + 5 CT/Zkt files | **VERIFIED (`--trust=0`)** | `RiscvPeepholeSound.lean` (**33 theorems**) passes `lean --trust=0 -DwarningAsError=true` with 0 errors/warnings; `Zkt` CT whitelist proved across 5 modules. |

---

## 2. Runtime C Shims (`rt_shim.c`, `main_shim`, `mcp_tty_bridge.c`) — RV64GC Cross-Compile & Portability Audit

### 2.1 Direct `clang` vs `zig cc` Cross-Compilation Results

1. **Bare host `clang --target=riscv64-linux-gnu -march=rv64gc -O2 -Wall -Wextra -Werror -c`:**
   - **Fails identically on all three files** (`rt_shim.c`, `/tmp/main_shim_p6.c`, `mcp_tty_bridge.c`) at:
     ```
     /usr/include/gnu/stubs.h:7:11: fatal error: 'gnu/stubs-32.h' file not found
     ```
   - **Root cause:** No `riscv64-linux-gnu` sysroot is installed on the host (`/usr/riscv64-linux-gnu` does not exist; `riscv64-linux-gnu-gcc` and `qemu-riscv64` are absent). Clang falls back to host x86-64 `/usr/include/bits/wordsize.h`, which sets `#define __WORDSIZE 32` whenever `!defined(__x86_64__)`, causing `/usr/include/gnu/stubs.h` to pull `<gnu/stubs-32.h>`.
   - **Sysroot requirement:** Either install `gcc-riscv64-linux-gnu` + `libc6-dev-riscv64-cross` (as in CI) or use the already-installed **`/opt/zig-x86_64-linux-0.18.0-dev.1005+75d48dfff/zig cc -target riscv64-linux-gnu`** (or `riscv64-linux-musl`), which ships complete RV64 glibc & musl sysroots + Clang + `lld` on this host!

2. **Verified RV64GC compilation & full linking via `zig cc` (Clang frontend + RV64 glibc/musl sysroots):**

   | Source File | Command (`-target riscv64-linux-gnu -march=rv64gc -O2 -Wall -Wextra -Werror -c`) | Result | Output ELF64 Header |
   |---|---|---|---|
   | `/tmp/main_shim_p6.c` | Exact strict flags | **PASS (0 warnings)** | `ELF64 LSB REL`, `EM_RISCV (243)`, `Flags: 0x5 (RVC, double-float ABI)` |
   | `zed/selfhost/zedc_full/mcp_tty_bridge.c` | Exact strict flags | **PASS (0 warnings)** | `ELF64 LSB REL`, `EM_RISCV (243)`, `Flags: 0x5` |
   | `zed/selfhost/stage1_driver/rt_shim.c` | Exact strict flags | **1 ERROR (line 4519)** | `error: unknown attribute 'noclone' ignored [-Werror,-Wunknown-attributes]` |
   | `zed/selfhost/stage1_driver/rt_shim.c` | Same + `-Wno-unknown-attributes -g0 -fno-sanitize=undefined -fomit-frame-pointer` | **PASS (0 other warnings)** | `ELF64 LSB REL`, `EM_RISCV (243)`, `Flags: 0x5`, `.text = 0x35ac4` (`219,844 B`) |
   | Full link (glibc dynamic + dummy `zed_main`, **zero `-lm`**) | `zig cc -target riscv64-linux-gnu -march=rv64gc` | **PASS** | `ELF64 EXEC`, `EM_RISCV`, `Flags: 0x5` (`1.8 MB`) |
   | Full link (musl static + dummy `zed_main`, **zero `-lm`**) | `zig cc -target riscv64-linux-musl -march=rv64gc -static` | **PASS** | `ELF64 EXEC`, `EM_RISCV`, `Flags: 0x5` (`2.6 MB`) |

### 2.2 Single Fix Needed in `rt_shim.c` for Clean Clang `-Werror`

- **`zed/selfhost/stage1_driver/rt_shim.c:4519`:**
  ```c
  static int64_t __attribute__((noinline, noclone)) s1_arr_push_empty_fast(...)
  ```
  Line 7268 already defines a Clang-safe `S1_NOIPA` macro (`#if defined(__GNUC__) && !defined(__clang__) && __GNUC__ >= 8`), whereas line 4519 uses bare `noclone` (GCC-only). Guarding `noclone` with `!defined(__clang__)` (or hoisting `S1_NOCLONE`/`S1_NOIPA` to top of file) makes `rt_shim.c` compile cleanly under **both GCC and Clang `-Wall -Wextra -Werror`**.

### 2.3 Deep RV64GC Portability, ABI, & Performance Findings in `rt_shim.c`

- **Inline assembly (`22` blocks total, all `#if defined(__x86_64__)`):** Every single block (`rep movsq`, `rep movsb`, `bsf`, `addq $1`, RC `cmpq/subq`, `testb $3, g_s1_slow_flags`) has a verified portable C99 `#else` fallback (`memcpy`, `__builtin_ctzll`, standard loads/stores). Zero unguarded x86_64 or ARM64 inline asm exists.
- **Zero `long double`, zero atomics/threads/signals/raw `syscall()`/`mmap`/`mprotect`/stack probes:** Only standard POSIX headers (`errno.h`, `fcntl.h`, `stdint.h`, `stdio.h`, `stdlib.h`, `string.h`, `sys/stat.h`, `time.h`, `unistd.h`). Strictly zero `<math.h>` / `-lm` imports; uses `clock_gettime(CLOCK_MONOTONIC, &ts)`.
- **Struct layouts & LP64D ABI (verified via `llvm-objdump` on compiled RV64GC `rt_shim.o`):**
  - Compile-time ABI checks `sizeof(S1Slab) == 16 && sizeof(void *) == 8` (`rt_shim.c:235`) and `sizeof(S1BigIntInline) == 48 && sizeof(S1BigInt) == 16` (`rt_shim.c:276`) pass on LP64D.
  - `S1Word { int64_t tag; int64_t val; }` (16 bytes `<= 2*XLEN`): confirmed in `s1_box_get_rc_word` disassembly to return in **`(a0, a1)`** (matching x86-64 `rax:rdx` and ARM64 `x0:x1`).
  - `double` ABI (`s1_f64_to_bits`, `s1_f64_from_bits`, `s1_f64_floor/min/max/...`): confirmed to pass/return in **`fa0..fa7`** (`fmv.x.d`, `fmv.d.x`, `feq.d`, `fcvt.l.d`). All closure function pointers (`S1Clo0..S1Clo5`, `S1CloFn6`) pass `int64_t` bit-patterns (no FP/GPR signature aliasing). `s1_f64_min`/`s1_f64_max` explicitly check `a != a || b != b` and return canonical quiet NaN (`0x7FF8000000000000`) rather than misusing IEEE-754-2008 `fmin.d`/`fmax.d`.
- **Four RV64GC-specific caveats / slowdowns discovered:**
  1. **47-bit VA ceiling (`rt_shim.c:321`) & 48-bit `hi48` pointer packing (`rt_shim.c:69-73`):** `s1_is_heap_ptr` hard-codes `if (u >= 0x0000800000000000ULL) return 0;` (47-bit user VA) and `S1_PAIR_TAG_IN`/`S1_PAIR_TAG_NOTIN` pack `.rodata` pointers into `S1RcHdr.meta >> 16` (48 bits). This holds on RV64 `Sv39` (`< 2^38`), `Sv48` (`< 2^47`), and standard Linux `Sv57` (`DEFAULT_MAP_WINDOW = 2^47`), **but would fail if QEMU user-mode or a custom `Sv57` allocator placed heap/rodata at VA `>= 2^47`**. (`g_s1_fast_ptr_floor` signed comparisons at `rt_shim.c:107-111` are safe on Linux since user VAs always have bit 63 = 0.)
  2. **`__int128` division/modulo pulls `compiler-rt`/`libgcc` builtins (`__udivti3`, `__umodti3`):** Lines 10833 and 12369–12526 use bare `__int128` (valid on RV64 LP64, though unguarded by `#if defined(__SIZEOF_INT128__)`). `s1_rat_from_i128` emits undefined symbols **`__udivti3`** and **`__umodti3`** (total 35 undefined symbols in `rt_shim.o`: 33 libc + 2 libgcc/compiler-rt). Bare `ld.lld` links without `libgcc`/`libclang_rt.builtins` will fail.
  3. **No hardware bitmanip (`Zbb`/`Zba`) on baseline `-march=rv64gc`:** `rt_shim.c` calls `__builtin_ctzll` (6×, including hot slab allocator `s1_buf_slab_bi_unchecked` & box-drop bitmask loops), `__builtin_clzll` (7×), `__builtin_clz` (5×), `__builtin_popcountll` (1×). On baseline `rv64gc`, Clang expands each to a 25–40 instruction software sequence (confirmed in `s1_math_clz`/`s1_math_popcnt`). Compiling with **`-mcpu=rva22u64`** (`RV64GC+Zba+Zbb`) emits **1,328** `ctz`/`clz`/`cpop`/`sh{1,2,3}add` instructions across `rt_shim.o` and reduces `.text` by **3.0%** (`219,844 B -> 213,204 B`).
  4. **Clang `-O2` emits `bcmp`:** `rt_shim.o` references `bcmp` (from `memcmp == 0`). Present in glibc and musl, but pass `-fno-builtin-bcmp` if targeting a minimal C runtime.

---

## 3. Audit of `zed/backend/mcu_full/rv64_*.zed` and `zed/backend/riscv64_full/`

### 3.1 Verification Matrix (`/tmp/stage2_latest` + `/tmp/rt_shim_v14.o` + `/tmp/main_shim_p6.o`)

| File | LOC | `stage2_latest check` | `emit-obj` + Link + Run (`ZED_RT_STRICT=0`) | `ZED_RT_STRICT=1` |
|---|---:|---|---|---|
| `zed/backend/mcu_full/rv64_isa.zed` | 289 | **PASS** (21 fns, 1,230 insts) | library | library |
| `zed/backend/mcu_full/rv64_encode.zed` | 269 | **PASS** (33 fns, 3,319 insts) | library | library |
| `zed/backend/mcu_full/rv64_linux_abi.zed` | 224 | **PASS** (34 fns, 3,299 insts) | library | library |
| `zed/backend/mcu_full/rv64_regalloc.zed` | 206 | **PASS** (34 fns, 2,192 insts) | library | library |
| `zed/backend/mcu_full/rv64_backend_test.zed` | 354 | **PASS** (68 fns, 9,606 insts) | **PASS** (`299,864 B .o`, `exit=0`) | **PASS** (`exit=0`) |
| `zed/backend/riscv64_full/peephole_rvv.zed` | 494 | **PASS** (42 fns, 4,812 insts) | library | library |
| `zed/backend/riscv64_full/tests/peephole_rvv_tests.zed` | 418 | **PASS** (61 fns, 7,599 insts) | **PASS** (`209,992 B .o`, `exit=0`) | **PASS** (`exit=0`) |

*(Note: `/tmp/stage2_latest check` does not accept a `--strict` CLI flag; strict Perceus RC/poison/slab-audit verification is exercised at runtime via `ZED_RT_STRICT=1`.)*

### 3.2 Concrete Gaps, Stubs, and Live Bugs Found

1. **Zero production callers anywhere:** Neither `mcu_full/rv64_*.zed` nor `riscv64_full/peephole_rvv.zed` is imported outside its own unit test. No Low-ZIR-to-RV64 CFG instruction selector or code emitter exists yet.
2. **`mcu_full/rv64_isa.zed` & `rv64_encode.zed`:**
   - Complete, well-tested RV64IM + 3 user CSRs (`rdcycle`, `rdtime`, `rdinstret`) + `ecall`/`ebreak` 32-bit encoder/decoder.
   - **Missing for RV64GC (`LP64D`):** **0 floating-point (F/D) instructions** (`fld`, `fsd`, `fadd.d`, `fsub.d`, `fmul.d`, `fdiv.d`, `fsqrt.d`, `fmadd.d`, `fcvt.d.l`, `fcvt.l.d`, `fmv.x.d`, `fmv.d.x`, `feq.d`, `flt.d`, `fle.d`, `fsgnj*.d`), **0 RV64A atomics**, **0 RV64C 16-bit compressed instructions** (despite doc comment saying `RV64IMAC`), **0 Zba/Zbb bitmanip ops** (`sh{1,2,3}add`, `clz`/`ctz`/`cpop`, `rol`/`ror`, `andn`/`orn`/`xnor`), and no `fence`.
   - Minor inconsistency in `rv64_encode.zed:99, 210, 213, 222`: matches `#outOfBounds` on `BiMap.inv[...]` misses (`RV64_CSR.inv`, `RV64_LOAD_F3.inv`, `RV64_STORE_F3.inv`) instead of `#notFound` used elsewhere in the same file.
3. **`mcu_full/rv64_regalloc.zed` — Live Callee-Saved ABI Bug & Stub Allocator:**
   - **LIVE ABI BUG (`rv64_regalloc.zed:47, 54, 175`):** `rv64_alloc_pool_reg(15)` allocates **`s1`** (skipping `s0`!) and increments `used_callee_saved = 1`, **but `rv64_callee_saved_reg(0)` returns `s0` (`x8`)**, so `rv64_emit_prologue` with `saved_regs = 1` saves `s0` and **leaves `s1` unsaved and clobbered!**
   - `rv64_alloc_vregs` is a trivial bump counter (`0..25 -> t0..t6, a0..a7, s1..s11`, rest spill) with zero liveness analysis, zero call-crossing preservation, zero `f0..f31` FP register bank, and a hard `2032 B` frame ceiling (`#frameTooLarge`).
4. **`mcu_full/rv64_linux_abi.zed` — Bare Static `ET_EXEC` Stub (`e_flags = 0`):**
   - Linux `asm-generic/unistd.h` syscall numbers (`openat=56`, `close=57`, `read=63`, `write=64`, `exit=93`, `exitGroup=94`, `clockGettime=113`, `getpid=172`, `brk=214`, `mmap=222`), `ecall` lowering, and `clock_gettime`/`rdtime` sequences are accurate (matching Clang's `s1_clock_now` codegen).
   - `rv64_emit_elf64_header` only emits a 120-byte `ET_EXEC` header + 1 `PT_LOAD (PF_RX)` with **`e_flags = 0`** (soft-float!), zero `.rodata`/`.data`/`.bss`, zero section headers, zero `.symtab`/`.rela.text`.
5. **`riscv64_full/peephole_rvv.zed` — CRITICAL Branch-Corruption Bug if Wired:**
   - **CRITICAL SILENT MISCOMPILATION (`peephole_rvv.zed:162, 240-264`):** `decode_rv64_word` ONLY decodes 3 of 6 RV64 conditional branches (`beq`, `bne`, `bge`) and **completely omits `blt` (`funct3=4`), `bltu` (`funct3=6`), `bgeu` (`funct3=7`), and `jal` (`opcode=0x6F`)**! Any instruction stream containing `blt`/`bltu`/`bgeu`/`jal` will neither mark their targets as fusion barriers (`dm.t`) nor remap their PC-relative displacements when an earlier instruction is eliminated/fused — **silently jumping to the wrong instruction**!
   - Also lacks relocation-aware barriers for `auipc + addi`/`ld` (`R_RISCV_PCREL_LO12_I` binds to `auipc`'s exact PC), has no `zed.manifest`, defines duplicate `Rv64Op`/`RvIrFunc` types, and does not yet implement the Zbb (`andn`/`orn`/`xnor`), `slt+bne -> blt`, or `sd+ld` forwarding rewrites proved in `verify/lean/RiscvPeepholeSound.lean`.

---

## 4. Audit of `zed/backend/link/` (ELF64 `EM_RISCV` & Relocation Gaps)

**Current state:** `zed/backend/link/` has **0% RISC-V 64 support** (`abi_spec.zed` defines only `IsaKind = #x86_64 | #aarch64 | #wasm32`; `elf_consts.zed` only defines `#emX8664 -> 62` and `#emAarch64 -> 183`; `elf64_link.zed` hardcodes `e_machine = if a64 then 183 else 62` and `e_flags = 0` at line 330; `unit_image.zed`/`reloc_apply.zed` define only 15 x64/AArch64/Wasm relocations). *(By contrast, `zed/backend/mcu_rv32/elf_static_link.zed` implements ELF32 `EM_RISCV = 243` with `EF_RISCV_RVC = 1` and 3 bare-metal relocations `R_RISCV_JAL=17`, `R_RISCV_HI20=26`, `R_RISCV_LO12_I=27`.)*

### 4.1 Empirically Verified `lld` Linking Rules & Missing Relocation Inventory

Empirical tests with `clang --target=riscv64-linux-gnu` + `zig cc` (`ld.lld`) against our compiled RV64GC `rt_shim.o` + `main_shim.o` proved three hard ELF64 `EM_RISCV` invariants:

1. **`e_flags` ABI compatibility (CRITICAL):**
   - `e_flags = 0x0` (soft-float) **HARD-FAILS** linking: `ld.lld: error: cannot link object files with different floating-point ABI from crt1.o`.
   - `e_flags = 0x4` (`EF_RISCV_FLOAT_ABI_DOUBLE`, for pure 32-bit RV64G code without 16-bit RVC) **AND** `e_flags = 0x5` (`EF_RISCV_RVC | EF_RISCV_FLOAT_ABI_DOUBLE`) **both link cleanly** with `rv64gc` `rt_shim.o` + `crt1.o` (`ld.lld` ORs `EF_RISCV_RVC` into output `0x5`). Emit `0x4` if emitting strictly 32-bit RV64G instructions (spec-pure) or `0x5` once RVC is emitted.
2. **`R_RISCV_PCREL_LO12_I` / `R_RISCV_PCREL_LO12_S` local-symbol rule (CRITICAL):**
   - `ld.lld` **explicitly ignores non-zero `r_addend`** on `R_RISCV_PCREL_LO12_I` (`warning: non-zero addend in R_RISCV_PCREL_LO12 relocation ... is ignored`).
   - Therefore, every `auipc` site paired with `R_RISCV_PCREL_LO12_I`/`S` **must** emit a distinct `STB_LOCAL` symbol (`st_shndx = SHN[#text]`, `st_value = auipc_off`, `st_name = 0`) placed before `sh_info` (`first_global`) in `.symtab`, and reference it with `r_addend = 0`!
3. **Full missing inventory in `zed/backend/link/`:**
   - **`abi_spec.zed`:** Add `#riscv64Linux` (`TargetTriple`), `#riscv64` (`IsaKind`), `#lp64dLinux` (`AbiProfile`): `arg_gpr = [10..17]` (`a0..a7`), `arg_vec = [10..17]` (`fa0..fa7`), `ret_gpr = [10, 11]` (`a0, a1`), `ret_vec = [10, 11]` (`fa0, fa1`), `callee_saved_gpr = [8, 9, 18..27]` (`s0..s11`), `callee_saved_vec = [8, 9, 18..27]` (`fs0..fs11`), `reserved_regs = [0, 1, 2, 3, 4, 8]` (`zero, ra, sp, gp, tp, s0`), `stack_align = 16`, `red_zone_bytes = 0`, `page_size = 4096`, `syscall_regs = [17, 10, 11, 12, 13, 14, 15]` (`a7, a0..a5`).
   - **`elf_consts.zed` & `elf64_link.zed`:** Add `#emRiscv -> 243`, `#efRiscvRvc -> 1`, `#efRiscvFloatAbiDouble -> 4`, `#efRiscvRv64gcLp64d -> 5`, `ET_REL = 1`, `SHT_SYMTAB = 2`, `SHT_RELA = 4`; parameterize `e_flags` in `ElfLayout`/`elf_emit` (currently hardcoded `0` at `elf64_link.zed:330`).
   - **`unit_image.zed` & `reloc_apply.zed`:** Add RISC-V relocations:

     | Relocation | ELF ID | Width / Encoding | Formula / Notes |
     |---|---:|---|---|
     | `R_RISCV_64` | `2` | 8 B data | `S + A` (fn pointers, vtables, `.data`) |
     | `R_RISCV_BRANCH` | `16` | 4 B B-type | `S + A - P` (`±4 KiB`, 2 B aligned) |
     | `R_RISCV_JAL` | `17` | 4 B J-type | `S + A - P` (`±1 MiB`, 2 B aligned) |
     | `R_RISCV_CALL` / `R_RISCV_CALL_PLT` | `18` / `19` | 8 B `auipc+jalr` | `S + A - P` (`±2 GiB`; hi20 `((v + 0x800) >> 12)` in `auipc`, lo12 `v & 0xFFF` in `jalr`); preferred `19` (`CALL_PLT`) for external/libc calls |
     | `R_RISCV_GOT_HI20` | `20` | 4 B U-type `auipc` | `G + GOT + A - P` (with paired `R_RISCV_PCREL_LO12_I` `ld`) |
     | `R_RISCV_PCREL_HI20` | `23` | 4 B U-type `auipc` | `S + A - P` (hi20 with `+0x800` sign-extension carry) |
     | `R_RISCV_PCREL_LO12_I` | `24` | 4 B I-type `addi`/`ld`/`fld` | Low 12 bits of the `R_RISCV_PCREL_HI20` at symbol `S` (`r_addend == 0` required!) |
     | `R_RISCV_PCREL_LO12_S` | `25` | 4 B S-type `sd`/`fsd` | Split low 12 bits of the `R_RISCV_PCREL_HI20` at symbol `S` (`r_addend == 0`) |
     | `R_RISCV_HI20` / `LO12_I` / `LO12_S` | `26`/`27`/`28` | 4 B U/I/S-type | Absolute `medlow` `< 2 GiB` (`lui + addi/ld/sd`, optional) |
     | `R_RISCV_RELAX` | `51` | 0 B marker | Optional linker relaxation hint (omit for deterministic fixed-length `.o`!) |

   - **PLT/GOT & Relaxation (`reloc_apply.zed`, `icf_relax.zed`):** For static/dynamic linking inside `zed/backend/link/`, add 16-byte RV64 PLT stub (`auipc t3, %pcrel_hi(got); ld t3, %pcrel_lo(t3); jalr t1, t3; nop`) and `Rv64MachBuffer` `±4 KiB` `Bcc` -> inverted `Bcc +8; jal x0, target` (`±1 MiB`) relaxation.

---

## 5. CI, `zedc_full`, `mlir_llvm`, & Lean 4 Cross-Repo Audit

- **CI Workflows (`.github/workflows/release.yml:37-103`, `.github/workflows/cross-os-isa-syscalls.yml:72-112`, `scripts/build_pure_zed_release.sh:81-84, 191-204`):**
  - CI ALREADY defines `cross_os_isa_qemu` / `qemu-emulated-isa` jobs installing `gcc-riscv64-linux-gnu libc6-dev-riscv64-cross qemu-user` and running `scripts/build_pure_zed_release.sh build-native --target riscv64-linux`.
  - **Live Gap:** `build_pure_zed_release.sh` invokes `$bootstrap_bin emit-obj --target riscv64-linux zed/selfhost/zedc_full/boot_main.zed s2.o`. However:
    1. `zed/selfhost/zedc_full/boot_main.zed:78-88` (`is_selfhost_emit_obj_call`) ONLY intercepts 4-arg `emit-obj <in.zed> <out.o>` (rejects `--target`) and falls through to `zedc_full/main.zed`.
    2. `zed/selfhost/zedc_full/target_types.zed:19-24, 88-112` has `#mcuRv32imac` (`elf32-riscv` stub in `target_emit_hw.zed`), **NO `#riscv64LinuxElf`**, so `--target riscv64-linux` fails with `#unknownTarget`.
    3. `zed/selfhost/stage1_driver/cli_post_retire.zed:39-57` (`canonicalize_target`) has **no `riscv64-linux` / `riscv64-unknown-linux-gnu` entries**.
- **`zed/backend/mlir_llvm/`:** `intrinsics.zed` already defines `#arch_riscv64 -> 4` with `#mask_rv_zbb` and `#mask_rv_fd` across all 26 intrinsics, whereas `targets.zed` and `llvm_text.zed` only define `#mcu_rv32im -> 8` (`riscv32-unknown-none-elf`).
- **Compiler Metadata & Certificates:** `zed/selfhost/{stage,zir,codegen,driver}` and `zed/tooling/zed_cert_verify/` already declare `#riscv64`, `rv64imac`, `rv64gc_zbb_zkt`, and `CERT_ISA[#riscv64] = 3` (`zed/backend/mop_verify/selfcert_e2e.zed:409` still returns `#badIsa` for `#riscv64`).
- **Lean 4.36.0 Formal Proofs (`verify/lean/`):**
  - `verify/lean/RiscvPeepholeSound.lean`: **33 zero-trust theorems** — verified live with `lean --trust=0 -DwarningAsError=true verify/lean/RiscvPeepholeSound.lean` (**PASS, 0 errors, 0 warnings**). Covers `addi 0`/`mv` elision, Zba `sh{1,2,3}add`, Zbb `andn`/`orn`/`xnor`, `slt`/`sltu + bne x0 -> blt`/`bltu`, `sd + ld` forwarding, and 3 counterexamples.
  - `SwarCryptosafeCtSound.lean`, `MopUnmodeledCrypto.lean`, `ZedVerify/{CryptoSafeMOpTrace,MOpFootprintCryptosafe,UnmodeledFootprint}.lean`, `ZedVerify.lean`: all verify `riscv64` / `riscvZkt` constant-time whitelists.

---

## 6. Minimal Hook Design for `emit-riscv64` & `build --target riscv64-linux` (Matching `agy16b`)

The `agy16b` worktree (`/tmp/agy2b_wt/agy16b_stage1_emit_arm64_elf64_obj`) establishes a clean, zero-churn 3-file + 2-hook pattern in `zed/selfhost/stage1_driver/` that compiles the exact post-optimization `x64_full.ir.IrFunc` workspace (`v4_optimize_workspace(optimize_workspace_full(...))`) directly into a target ELF64 `.o` without disturbing x86-64 codegen. Mirroring `agy16b` cleanly for RISC-V 64 requires:

### 6.1 Three New Pure Modules in `zed/selfhost/stage1_driver/` (`PortCaps = []`)

1. **`riscv64_bridge.zed`** *(mirrors `arm64_bridge.zed`)*:
   - Defines `Rv64IrFunc` (or consumes `x64_full.ir.IrFunc` directly with `ir_build_block_map`) and `Rv64RegAlloc` (proper `$O(N)` CFG linear-scan allocator over LP64D **26 GPRs**: 10 callee-saved `s2..s11` + 13 caller-saved `t2..t6, a0..a7` + 2 scratch `t0, t1` + `s0` FP / `s1` or `s1..s11` **consistently matching save list!**; and **29 FPRs**: 12 callee-saved `fs0..fs11` + 14 caller-saved `ft3..ft11, fa0..fa7` + 3 scratch `ft0..ft2`).
   - Reuses `arm64_materialize_helpers` logic (or shared `materialize_bi_helpers`) to map BigInt sentinel relocations `BI_RELOC[#sym_active..-15]` (`-3..-15`) to undefined external symbols (`g_s1_bigint_active`, `s1_int_*_slow`).
2. **`riscv64_bridge_helpers.zed`** *(mirrors `arm64_bridge_helpers.zed`)*:
   - Complete 32-bit **RV64GC** encoder covering RV64IM (`rv64_isa`/`rv64_encode`) **plus** RV64D (`fld`, `fsd`, `fadd.d`, `fsub.d`, `fmul.d`, `fdiv.d`, `fsqrt.d`, `fmadd.d`, `fcvt.d.l`, `fcvt.l.d`, `fmv.x.d`, `fmv.d.x`, `feq.d`, `flt.d`, `fle.d`, `fsgnjn.d`, `fsgnjx.d`), optional Zba/Zbb (`sh{1,2,3}add`, `clz`/`ctz`/`cpop`) with baseline RV64GC software fallback, 64-bit immediate materializer (`lui + addi` + `slli` + `addi` / `.rodata` PC-relative load), 16-byte-aligned LP64D prologue/epilogue (supporting frames `> 2048 B` via `li t0, -frame; add sp, sp, t0`), and parallel edge-move lowering.
3. **`riscv64_elf64_emit.zed`** *(mirrors `arm64_elf64_emit.zed`)*:
   - Exports `emit_units_riscv64_elf64(fns: [FnSig], irs: [IrFunc], exts: ExtPool, rd: RodataPool) -> [int[0..=255]] | CompileErr`.
   - Emits standard 8-section ELF64 `ET_REL` object reusing `elf64_consts.{ELF, SHN, SYM_INFO, emit_all_shdrs, emit_sym}` + `elf64.{strtab_add_all}` with:
     - `e_machine = 243` (`EM_RISCV`), **`e_flags = 0x4`** (`EF_RISCV_FLOAT_ABI_DOUBLE`; or `0x5` if RVC enabled).
     - `.rela.text` using ONLY **`R_RISCV_CALL_PLT` (19)** for direct/tail/BigInt calls (`auipc ra/t1, 0; jalr ra/x0, ra/t1, 0`, `r_addend = 0`) and **`R_RISCV_PCREL_HI20` (23) + `R_RISCV_PCREL_LO12_I` (24)** for `.rodata` / `g_s1_bigint_active` / `sym_addr_*` loads, with **one unnamed `STB_LOCAL` `.text` symbol (`st_value = auipc_off`, `st_name = 0`) emitted per `auipc` site before `sh_info` (`first_global`)** so `r_addend = 0` holds cleanly under both `ld.lld` and GNU `ld`.
     - Zero `R_RISCV_RELAX` emitted, ensuring 100% fixed instruction offsets and deterministic SHA-256 fixpoint builds.

### 6.2 Exact Minimal Diffs to Existing `stage1_driver` Files (+ `boot_main.zed`)

| File | Exact Minimal Change |
|---|---|
| `zed/selfhost/stage1_driver/rt_shim.c:4519` | Guard GCC-only `noclone` attribute with `!defined(__clang__)` (reuse `S1_NOIPA` / `S1_NOCLONE`) so Clang `-Wall -Wextra -Werror` compiles with 0 warnings. |
| `zed/selfhost/stage1_driver/cli_post_retire.zed:39-84` | Add `("riscv64-unknown-linux-gnu" \| "riscv64-linux" \| "linux-riscv64" \| "rv64-linux") -> "riscv64-unknown-linux-gnu"` and `"riscv64-unknown-linux-musl" -> "riscv64-unknown-linux-musl"` to `canonicalize_target`, plus list entries in `render_targets_list`, `render_targets_json`, and `render_info_output`. |
| `zed/selfhost/stage1_driver/compiler.zed:16, 314-345, 425-435` | Generalize `agy16b`'s `is_arm64: bool` in `compile_workspace_target` to a 3-way target tag (`type ObjTarget = #x86_64 \| #aarch64 \| #riscv64`), dispatching `#riscv64 -> emit_units_riscv64_elf64(all_fns, opt, exts, rd)`, and export `compile_workspace_to_riscv64_elf64_obj` + `compile_source_to_riscv64_elf64_obj`. |
| `zed/selfhost/stage1_driver/main.zed:17, 150-210, 265-325` | Add `emit-riscv64 <in.zed> <out.o>` alongside `emit-obj` / `emit-arm64`, route `run_build_opts` for `opts.target == "riscv64-unknown-linux-gnu" \|\| opts.target == "riscv64-unknown-linux-musl"` to `compile_workspace_to_riscv64_elf64_obj`, and accept optional `--target <triple>` in `emit-obj` so `scripts/build_pure_zed_release.sh` works out-of-the-box! |
| `zed/selfhost/zedc_full/boot_main.zed:78-115` | Extend `is_selfhost_emit_obj_call` to recognize `emit-obj --target <triple> <in.zed> <out.o>` and route `riscv64-linux` / `aarch64-linux` directly to `compile_workspace_to_{riscv64,arm64}_elf64_obj`, immediately fixing the broken CI `cross_os_isa_qemu` / `qemu-emulated-isa` jobs! |

---

## 7. Prioritized Implementation Checklist

1. **P0 (1-line fix):** Guard `noclone` at `zed/selfhost/stage1_driver/rt_shim.c:4519` for Clang `-Werror` parity (`riscv64-linux-gnu` & `riscv64-linux-musl`).
2. **P0 (bug fixes before reuse):** Fix the `s1`-vs-`s0` callee-saved mismatch in `zed/backend/mcu_full/rv64_regalloc.zed:47,54,175` and add `blt`/`bltu`/`bgeu`/`jal` decoding + barrier/remapping to `zed/backend/riscv64_full/peephole_rvv.zed:162,240-264`.
3. **P1 (Stage 1 RV64GC `.o` backend):** Land `riscv64_bridge.zed`, `riscv64_bridge_helpers.zed`, and `riscv64_elf64_emit.zed` (`EM_RISCV = 243`, `e_flags = 0x4`, `R_RISCV_CALL_PLT` + `R_RISCV_PCREL_HI20`/`R_RISCV_PCREL_LO12_I` with unnamed local `.text` symbols) + minimal hooks in `cli_post_retire.zed`, `compiler.zed`, `main.zed`, and `boot_main.zed`.
4. **P1 (End-to-end verification on host):** Cross-link emitted RV64GC `.o` + `rt_shim.o` + `main_shim.o` via `zig cc -target riscv64-linux-gnu` (and `-target riscv64-linux-musl -static`) and verify under `qemu-riscv64` in CI (`cross_os_isa_qemu`) or local `qemu-user`.
5. **P2 (Zero-SDK linker & performance):** Extend `zed/backend/link/` (`abi_spec.zed`, `elf_consts.zed`, `elf64_link.zed`, `unit_image.zed`, `reloc_apply.zed`, `icf_relax.zed`) with `#riscv64Linux` / `EM_RISCV` / `R_RISCV_*` + `Bcc` relaxation, and enable `-mcpu=rva22u64` (Zba+Zbb) / wire `peephole_rvv.zed` (after fixing `blt`/`bltu`/`bgeu`/`jal` + adding Zbb/forwarding rules from `RiscvPeepholeSound.lean`).
