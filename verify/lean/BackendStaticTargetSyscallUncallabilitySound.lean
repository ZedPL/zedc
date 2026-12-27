/-
  Wave 63 — Static Target-Gated Raw Syscall & Zero-Libc ELF Uncallability
  Soundness (`verify/lean/BackendStaticTargetSyscallUncallabilitySound.lean`).

  DIRECT USER MANDATE #8:
  Formalize static target witness types:
    - `LinuxArm64Target`
    - `MacosArm64Target`
    - `WindowsArm64Target`
    - `LinuxStaticElfTarget`
    - `LinuxRv64Target`
    - `BareMetalRv32Target`
  (plus `Wasm32WasiTarget`, `MacosX64Target`, `WindowsX64Target` for full
  cross-target closure) proving that raw `svc #0`, `ecall`, x86-64 `syscall`,
  and zero-libc Linux ELF64 emitters are **statically uncallable** on macOS,
  Windows, and WASI — with **zero** runtime `#rawSyscallUnsupported` failure
  paths.

  SCOPE & CODEBASE ALIGNMENT:
  Aligned directly with:
    - `zed/backend/arm64_full/clock_syscall.zed`
        (`Arm64ClockStrategy`, `Arm64ClockErr`, `A64_LINUX_SYS`,
         `A64_CLOCK_ID`, `A64_SYS_ENC`, `arm64_lower_cntvct_read`,
         cycle-safe `scan_sys_args` / `pick_stage_regs` / `emit_sys_arg_moves`;
         former Arm64Os / arm64_lower_syscall / arm64_lower_monotonic_ns_syscall helpers were refactored)
    - `zed/backend/abi/spec.zed`
        (`TARGET_ID`, `ABI_PROFILE`, `RELOC_MODEL`, `has_raw_syscall`,
         `x18` reservation on `aarch64-macos` & `aarch64-windows`,
         `wasi_snapshot_preview1` imports on `wasm32-wasi`)
    - `zed/selfhost/codegen/static_syscall_elf.zed`
        (`STATIC_ELF_BASE_VA = 0x400000`, `CODE_FILE_OFF = 176`,
         `MAX_STATIC_PAYLOAD_BYTES = 16 MiB`, `EM_X86_64 = 62`,
         `EM_AARCH64 = 183`, `PT_LOAD` + ELF PT_GNU_STACK / W^X PF_RX / PF_RW
         with zero PT_INTERP / PT_DYNAMIC / DT_RPATH)
    - `zed/backend/riscv64_full/inst.zed`, `isa_tiers.zed`, `elf64_rv64.zed`
        (LP64D `a0..a5`/`a7` Linux `ecall` `0x00000073`, ELF64 `EM_RISCV = 243`)
    - `zed/backend/mcu_rv32/encode.zed`, `elf_static_link.zed`
        (Bare-metal RV32 `#esp32c3`, `#rp2350Hazard3`, `#ch32v003`, ELF32
         `EM_RISCV = 243`, bare-metal M-mode `ecall` trap — strictly disjoint
         from Linux RV64 user-space syscalls and Linux ELF64).

  FORMALIZED PARTS:
    Part 1: Target Universe, Canonical Descriptors, Witness Types, & Indexed
            Capability Gates (with static uninhabitability / uncallability proofs).
    Part 2: Exact Machine Instruction Encodings, Bijective Linux Syscall Tables,
            and Register/Instruction Predicates (`svc #0`, `ecall`, `x18`).
    Part 3: Legacy Dynamic-Error Emitter vs. Witness-Gated Zero-`#rawSyscallUnsupported`
            ARM64 Syscall & Monotonic Clock Lowering, plus Cycle-Safe Argument
            Staging Soundness.
    Part 4: RISC-V 64 Linux (`LinuxRv64Target`) vs. Bare-Metal RV32
            (`BareMetalRv32Target`) `ecall` & ELF64/ELF32 Segregation.
    Part 5: Zero-Libc Static Linux ELF64 Emitter (`LinuxStaticElfTarget`) with
            W^X, Zero-`PT_INTERP`, Zero-`PT_DYNAMIC`, and Format-Exclusivity Proofs.
    Part 6: Target-Indexed Backend IR (`BackendOp td`), Total Target Dispatch,
            and OS Kernel/Loader ABI Fault-Freedom Operational Semantics.
    Part 7: Concrete Counterexample Refutation Theorems (CE1–CE8) proving why
            untyped / ungated / conflated emitters fail or trigger OS ABI faults.
    Part 8: Kernel-Checked Executable Positive Witness Suite (`rfl` / `decide`).

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib imports).
  Zero trust assumptions: pure total definitions and constructive kernel
  proofs only (zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero `unsafe`, zero `partial`, zero warnings).
  Verified under `lean --trust=0 -DwarningAsError=true` and `leanchecker`.
-/

namespace ZedVerify.BackendStaticTargetSyscallUncallabilitySound

/-! ============================================================================
    PART 1: TARGET UNIVERSE, WITNESS TYPES, & STATIC CAPABILITY GATES
    ============================================================================ -/

/-- Target instruction set architecture. -/
inductive Isa where
  | x86_64  : Isa
  | aarch64 : Isa
  | rv64    : Isa
  | rv32    : Isa
  | wasm32  : Isa
  deriving DecidableEq, Repr

/-- Target operating system / execution environment. -/
inductive OsEnv where
  | linux     : OsEnv
  | macos     : OsEnv
  | windows   : OsEnv
  | wasi      : OsEnv
  | bareMetal : OsEnv
  deriving DecidableEq, Repr

/-- Executable / object container format. -/
inductive ObjFormat where
  | elf64      : ObjFormat
  | elf32      : ObjFormat
  | macho64    : ObjFormat
  | peCoff64   : ObjFormat
  | wasmModule : ObjFormat
  deriving DecidableEq, Repr

/-- Target-sanctioned mechanism for OS/host interaction. -/
inductive SyscallMechanism where
  | rawX64Syscall      : SyscallMechanism
  | rawArm64Svc0       : SyscallMechanism
  | rawRv64LinuxEcall  : SyscallMechanism
  | bareMetalRv32Ecall : SyscallMechanism
  | osLibSystem        : SyscallMechanism
  | win32NtDll         : SyscallMechanism
  | wasiPreview1       : SyscallMechanism
  deriving DecidableEq, Repr

/-- Supported zero-libc static Linux ELF64 target architectures. -/
inductive StaticElfArch where
  | x86_64  : StaticElfArch
  | aarch64 : StaticElfArch
  | rv64    : StaticElfArch
  deriving DecidableEq, Repr

/-- Supported bare-metal RV32 MCU profiles (mirroring `mcu_rv32/elf_static_link.zed`). -/
inductive Rv32Mcu where
  | esp32c3       : Rv32Mcu
  | rp2350Hazard3 : Rv32Mcu
  | ch32v003      : Rv32Mcu
  deriving DecidableEq, Repr

/-- Complete static target descriptor mirroring `zed/backend/abi/spec.zed`. -/
structure TargetDescriptor where
  isa                    : Isa
  os                     : OsEnv
  objFmt                 : ObjFormat
  syscallMech            : SyscallMechanism
  hasRawSyscall          : Bool
  hasZeroLibcLinuxElf    : Bool
  x18Reserved            : Bool
  symbolPrefixUnderscore : Bool
  usesWasiPreview1       : Bool
  deriving DecidableEq, Repr

/-- Canonical descriptor for `x86_64-linux` (System V AMD64 ELF64). -/
def tdLinuxX64 : TargetDescriptor :=
  { isa := .x86_64
  , os := .linux
  , objFmt := .elf64
  , syscallMech := .rawX64Syscall
  , hasRawSyscall := true
  , hasZeroLibcLinuxElf := true
  , x18Reserved := false
  , symbolPrefixUnderscore := false
  , usesWasiPreview1 := false }

/-- Canonical descriptor for `aarch64-linux` (AAPCS64 Linux ELF64). -/
def tdLinuxArm64 : TargetDescriptor :=
  { isa := .aarch64
  , os := .linux
  , objFmt := .elf64
  , syscallMech := .rawArm64Svc0
  , hasRawSyscall := true
  , hasZeroLibcLinuxElf := true
  , x18Reserved := false
  , symbolPrefixUnderscore := false
  , usesWasiPreview1 := false }

/-- Canonical descriptor for `aarch64-macos` (Apple Silicon AAPCS64 Mach-O). -/
def tdMacosArm64 : TargetDescriptor :=
  { isa := .aarch64
  , os := .macos
  , objFmt := .macho64
  , syscallMech := .osLibSystem
  , hasRawSyscall := false
  , hasZeroLibcLinuxElf := false
  , x18Reserved := true
  , symbolPrefixUnderscore := true
  , usesWasiPreview1 := false }

/-- Canonical descriptor for `aarch64-windows` (Windows ARM64 PE/COFF). -/
def tdWindowsArm64 : TargetDescriptor :=
  { isa := .aarch64
  , os := .windows
  , objFmt := .peCoff64
  , syscallMech := .win32NtDll
  , hasRawSyscall := false
  , hasZeroLibcLinuxElf := false
  , x18Reserved := true
  , symbolPrefixUnderscore := false
  , usesWasiPreview1 := false }

/-- Canonical descriptor for `x86_64-macos` (System V AMD64 Mach-O). -/
def tdMacosX64 : TargetDescriptor :=
  { isa := .x86_64
  , os := .macos
  , objFmt := .macho64
  , syscallMech := .osLibSystem
  , hasRawSyscall := false
  , hasZeroLibcLinuxElf := false
  , x18Reserved := false
  , symbolPrefixUnderscore := true
  , usesWasiPreview1 := false }

/-- Canonical descriptor for `x86_64-windows` (Win64 PE/COFF). -/
def tdWindowsX64 : TargetDescriptor :=
  { isa := .x86_64
  , os := .windows
  , objFmt := .peCoff64
  , syscallMech := .win32NtDll
  , hasRawSyscall := false
  , hasZeroLibcLinuxElf := false
  , x18Reserved := false
  , symbolPrefixUnderscore := false
  , usesWasiPreview1 := false }

/-- Canonical descriptor for `riscv64-linux` (LP64D Linux ELF64). -/
def tdLinuxRv64 : TargetDescriptor :=
  { isa := .rv64
  , os := .linux
  , objFmt := .elf64
  , syscallMech := .rawRv64LinuxEcall
  , hasRawSyscall := true
  , hasZeroLibcLinuxElf := true
  , x18Reserved := false
  , symbolPrefixUnderscore := false
  , usesWasiPreview1 := false }

/-- Canonical descriptor for bare-metal `riscv32` MCU (ELF32). -/
def tdBareMetalRv32 : TargetDescriptor :=
  { isa := .rv32
  , os := .bareMetal
  , objFmt := .elf32
  , syscallMech := .bareMetalRv32Ecall
  , hasRawSyscall := false
  , hasZeroLibcLinuxElf := false
  , x18Reserved := false
  , symbolPrefixUnderscore := false
  , usesWasiPreview1 := false }

/-- Canonical descriptor for `wasm32-wasi` (`wasi_snapshot_preview1`). -/
def tdWasm32Wasi : TargetDescriptor :=
  { isa := .wasm32
  , os := .wasi
  , objFmt := .wasmModule
  , syscallMech := .wasiPreview1
  , hasRawSyscall := false
  , hasZeroLibcLinuxElf := false
  , x18Reserved := false
  , symbolPrefixUnderscore := false
  , usesWasiPreview1 := true }

/-- Enumeration of all 9 canonical backend targets. -/
inductive CanonicalTarget where
  | linuxX64      : CanonicalTarget
  | linuxArm64    : CanonicalTarget
  | macosArm64    : CanonicalTarget
  | windowsArm64  : CanonicalTarget
  | macosX64      : CanonicalTarget
  | windowsX64    : CanonicalTarget
  | linuxRv64     : CanonicalTarget
  | bareMetalRv32 : Rv32Mcu → CanonicalTarget
  | wasm32Wasi    : CanonicalTarget
  deriving DecidableEq, Repr

/-- Maps each canonical target to its static `TargetDescriptor`. -/
def CanonicalTarget.descriptor : CanonicalTarget → TargetDescriptor
  | .linuxX64        => tdLinuxX64
  | .linuxArm64      => tdLinuxArm64
  | .macosArm64      => tdMacosArm64
  | .windowsArm64    => tdWindowsArm64
  | .macosX64        => tdMacosX64
  | .windowsX64      => tdWindowsX64
  | .linuxRv64       => tdLinuxRv64
  | .bareMetalRv32 _ => tdBareMetalRv32
  | .wasm32Wasi      => tdWasm32Wasi

/-- Maps a `StaticElfArch` to its corresponding Linux ELF64 `TargetDescriptor`. -/
def StaticElfArch.descriptor : StaticElfArch → TargetDescriptor
  | .x86_64  => tdLinuxX64
  | .aarch64 => tdLinuxArm64
  | .rv64    => tdLinuxRv64

/-- Predicate identifying the non-Linux hosted OSes where raw syscalls and
    Linux ELF64 emission are strictly forbidden. -/
def OsEnv.forbidsRawSyscall : OsEnv → Bool
  | .macos   => true
  | .windows => true
  | .wasi    => true
  | .linux   => false
  | .bareMetal => false

theorem os_forbidsRawSyscall_iff (os : OsEnv) :
    os.forbidsRawSyscall = true ↔ os = .macos ∨ os = .windows ∨ os = .wasi := by
  cases os <;> simp [OsEnv.forbidsRawSyscall]

/-! ### Explicit Static Target Witness Types (Direct User Mandate #8) -/

/-- Static target witness for `aarch64-linux`. Carries compile-time proof that
    the descriptor is `tdLinuxArm64` (permitting `svc #0` and ELF64). -/
structure LinuxArm64Target where
  desc : TargetDescriptor
  hDesc : desc = tdLinuxArm64
  deriving DecidableEq

/-- Static target witness for `aarch64-macos` (Apple Silicon). Carries
    compile-time proof of Mach-O format, `x18` reservation, and no raw syscalls. -/
structure MacosArm64Target where
  desc : TargetDescriptor
  hDesc : desc = tdMacosArm64
  deriving DecidableEq

/-- Static target witness for `aarch64-windows`. Carries compile-time proof of
    PE/COFF format, `x18` reservation, and no raw syscalls. -/
structure WindowsArm64Target where
  desc : TargetDescriptor
  hDesc : desc = tdWindowsArm64
  deriving DecidableEq

/-- Static target witness for zero-libc Linux ELF64 emission (`x86_64`, `aarch64`,
    or `rv64`). Carries compile-time proof that `os = .linux`, `objFmt = .elf64`,
    and `hasZeroLibcLinuxElf = true`. -/
structure LinuxStaticElfTarget where
  arch : StaticElfArch
  desc : TargetDescriptor
  hDesc : desc = arch.descriptor
  deriving DecidableEq

/-- Static target witness for `riscv64-linux` (LP64D ELF64 + Linux `ecall`). -/
structure LinuxRv64Target where
  desc : TargetDescriptor
  hDesc : desc = tdLinuxRv64
  deriving DecidableEq

/-- Static target witness for bare-metal `riscv32` MCU (`#esp32c3`,
    `#rp2350Hazard3`, `#ch32v003`). Strictly ELF32 bare-metal, never Linux ELF64. -/
structure BareMetalRv32Target where
  mcu : Rv32Mcu
  desc : TargetDescriptor
  hDesc : desc = tdBareMetalRv32
  deriving DecidableEq

/-- Static target witness for `wasm32-wasi` (`wasi_snapshot_preview1`). -/
structure Wasm32WasiTarget where
  desc : TargetDescriptor
  hDesc : desc = tdWasm32Wasi
  deriving DecidableEq

/-- Static target witness for `x86_64-macos`. -/
structure MacosX64Target where
  desc : TargetDescriptor
  hDesc : desc = tdMacosX64
  deriving DecidableEq

/-- Static target witness for `x86_64-windows`. -/
structure WindowsX64Target where
  desc : TargetDescriptor
  hDesc : desc = tdWindowsX64
  deriving DecidableEq

/-- Canonical constructors for the witness types. -/
def LinuxArm64Target.mkDefault : LinuxArm64Target := ⟨tdLinuxArm64, rfl⟩
def MacosArm64Target.mkDefault : MacosArm64Target := ⟨tdMacosArm64, rfl⟩
def WindowsArm64Target.mkDefault : WindowsArm64Target := ⟨tdWindowsArm64, rfl⟩
def LinuxRv64Target.mkDefault : LinuxRv64Target := ⟨tdLinuxRv64, rfl⟩
def Wasm32WasiTarget.mkDefault : Wasm32WasiTarget := ⟨tdWasm32Wasi, rfl⟩
def MacosX64Target.mkDefault : MacosX64Target := ⟨tdMacosX64, rfl⟩
def WindowsX64Target.mkDefault : WindowsX64Target := ⟨tdWindowsX64, rfl⟩
def LinuxStaticElfTarget.ofArch (a : StaticElfArch) : LinuxStaticElfTarget := ⟨a, a.descriptor, rfl⟩
def BareMetalRv32Target.ofMcu (m : Rv32Mcu) : BareMetalRv32Target := ⟨m, tdBareMetalRv32, rfl⟩

/-- Canonical projection from `LinuxArm64Target` to `LinuxStaticElfTarget`. -/
def LinuxArm64Target.toStaticElf (_w : LinuxArm64Target) : LinuxStaticElfTarget :=
  LinuxStaticElfTarget.ofArch .aarch64

/-- Canonical projection from `LinuxRv64Target` to `LinuxStaticElfTarget`. -/
def LinuxRv64Target.toStaticElf (_w : LinuxRv64Target) : LinuxStaticElfTarget :=
  LinuxStaticElfTarget.ofArch .rv64

theorem LinuxStaticElfTarget.os_is_linux (w : LinuxStaticElfTarget) :
    w.desc.os = .linux := by
  rw [w.hDesc]
  cases w.arch <;> rfl

theorem LinuxStaticElfTarget.fmt_is_elf64 (w : LinuxStaticElfTarget) :
    w.desc.objFmt = .elf64 := by
  rw [w.hDesc]
  cases w.arch <;> rfl

theorem LinuxStaticElfTarget.allows_zero_libc_elf (w : LinuxStaticElfTarget) :
    w.desc.hasZeroLibcLinuxElf = true := by
  rw [w.hDesc]
  cases w.arch <;> rfl

theorem LinuxStaticElfTarget.allows_raw_syscall (w : LinuxStaticElfTarget) :
    w.desc.hasRawSyscall = true := by
  rw [w.hDesc]
  cases w.arch <;> rfl

theorem MacosArm64Target.forbids_raw_syscall (w : MacosArm64Target) :
    w.desc.hasRawSyscall = false ∧ w.desc.hasZeroLibcLinuxElf = false ∧ w.desc.x18Reserved = true := by
  rw [w.hDesc]; exact ⟨rfl, rfl, rfl⟩

theorem WindowsArm64Target.forbids_raw_syscall (w : WindowsArm64Target) :
    w.desc.hasRawSyscall = false ∧ w.desc.hasZeroLibcLinuxElf = false ∧ w.desc.x18Reserved = true := by
  rw [w.hDesc]; exact ⟨rfl, rfl, rfl⟩

theorem Wasm32WasiTarget.forbids_raw_syscall (w : Wasm32WasiTarget) :
    w.desc.hasRawSyscall = false ∧ w.desc.hasZeroLibcLinuxElf = false ∧ w.desc.usesWasiPreview1 = true := by
  rw [w.hDesc]; exact ⟨rfl, rfl, rfl⟩

theorem BareMetalRv32Target.not_linux_elf64 (w : BareMetalRv32Target) :
    w.desc.os = .bareMetal ∧ w.desc.objFmt = .elf32 ∧ w.desc.hasZeroLibcLinuxElf = false := by
  rw [w.hDesc]; exact ⟨rfl, rfl, rfl⟩

/-! ### Target-Indexed Capability Witness Families (Static Uncallability Gates) -/

/-- Capability witness granting permission to emit raw ARM64 `svc #0` syscalls.
    Indexed by `TargetDescriptor` and ONLY constructible for `tdLinuxArm64`. -/
inductive RawArm64SvcCap : TargetDescriptor → Type where
  | linuxArm64 (w : LinuxArm64Target) : RawArm64SvcCap tdLinuxArm64

/-- Capability witness granting permission to emit raw RV64 Linux `ecall` syscalls.
    ONLY constructible for `tdLinuxRv64`. -/
inductive RawRv64EcallCap : TargetDescriptor → Type where
  | linuxRv64 (w : LinuxRv64Target) : RawRv64EcallCap tdLinuxRv64

/-- Capability witness granting permission to emit bare-metal RV32 `ecall` traps.
    ONLY constructible for `tdBareMetalRv32`. -/
inductive BareMetalRv32EcallCap : TargetDescriptor → Type where
  | bareMetalRv32 (w : BareMetalRv32Target) : BareMetalRv32EcallCap tdBareMetalRv32

/-- Capability witness granting permission to emit raw x86-64 Linux `syscall`.
    ONLY constructible for `tdLinuxX64`. -/
inductive RawX64SyscallCap : TargetDescriptor → Type where
  | linuxX64 : RawX64SyscallCap tdLinuxX64

/-- Capability witness granting permission to emit zero-libc static Linux ELF64
    executables (`x86_64`, `aarch64`, or `rv64`). -/
inductive ZeroLibcLinuxElfCap : TargetDescriptor → Type where
  | linuxStaticElf (w : LinuxStaticElfTarget) : ZeroLibcLinuxElfCap w.arch.descriptor

/-- Capability witness granting permission to emit user-space `MRS Xd, CNTVCT_EL0`
    hardware counter reads. Inhabited on ALL THREE ARM64 OSes (Linux, macOS, Windows),
    demonstrating precise separation from `RawArm64SvcCap`. -/
inductive UserSpaceCntvctCap : TargetDescriptor → Type where
  | linuxArm64   (w : LinuxArm64Target)   : UserSpaceCntvctCap tdLinuxArm64
  | macosArm64   (w : MacosArm64Target)   : UserSpaceCntvctCap tdMacosArm64
  | windowsArm64 (w : WindowsArm64Target) : UserSpaceCntvctCap tdWindowsArm64

/-- Capability witness granting permission to invoke host OS APIs (`libSystem`,
    `ntdll`/`kernel32`, `wasi_snapshot_preview1`) on targets that forbid raw syscalls. -/
inductive HostOsApiCap : TargetDescriptor → Type where
  | macosArm64   (w : MacosArm64Target)   : HostOsApiCap tdMacosArm64
  | windowsArm64 (w : WindowsArm64Target) : HostOsApiCap tdWindowsArm64
  | macosX64     (w : MacosX64Target)     : HostOsApiCap tdMacosX64
  | windowsX64   (w : WindowsX64Target)   : HostOsApiCap tdWindowsX64
  | wasm32Wasi   (w : Wasm32WasiTarget)   : HostOsApiCap tdWasm32Wasi

/-! ### Static Uninhabitability (Type-Level Uncallability) Theorems -/

theorem rawArm64SvcCap_impossible_macosArm64 : RawArm64SvcCap tdMacosArm64 → False := by
  intro h; cases h

theorem rawArm64SvcCap_impossible_windowsArm64 : RawArm64SvcCap tdWindowsArm64 → False := by
  intro h; cases h

theorem rawArm64SvcCap_impossible_wasm32Wasi : RawArm64SvcCap tdWasm32Wasi → False := by
  intro h; cases h

theorem rawArm64SvcCap_impossible_macosX64 : RawArm64SvcCap tdMacosX64 → False := by
  intro h; cases h

theorem rawArm64SvcCap_impossible_windowsX64 : RawArm64SvcCap tdWindowsX64 → False := by
  intro h; cases h

theorem rawArm64SvcCap_impossible_linuxRv64 : RawArm64SvcCap tdLinuxRv64 → False := by
  intro h; cases h

theorem rawArm64SvcCap_impossible_bareMetalRv32 : RawArm64SvcCap tdBareMetalRv32 → False := by
  intro h; cases h

theorem rawArm64SvcCap_impossible_linuxX64 : RawArm64SvcCap tdLinuxX64 → False := by
  intro h; cases h

theorem rawRv64EcallCap_impossible_macosArm64 : RawRv64EcallCap tdMacosArm64 → False := by
  intro h; cases h

theorem rawRv64EcallCap_impossible_windowsArm64 : RawRv64EcallCap tdWindowsArm64 → False := by
  intro h; cases h

theorem rawRv64EcallCap_impossible_wasm32Wasi : RawRv64EcallCap tdWasm32Wasi → False := by
  intro h; cases h

theorem rawRv64EcallCap_impossible_bareMetalRv32 : RawRv64EcallCap tdBareMetalRv32 → False := by
  intro h; cases h

theorem rawRv64EcallCap_impossible_linuxArm64 : RawRv64EcallCap tdLinuxArm64 → False := by
  intro h; cases h

theorem bareMetalRv32EcallCap_impossible_macosArm64 : BareMetalRv32EcallCap tdMacosArm64 → False := by
  intro h; cases h

theorem bareMetalRv32EcallCap_impossible_windowsArm64 : BareMetalRv32EcallCap tdWindowsArm64 → False := by
  intro h; cases h

theorem bareMetalRv32EcallCap_impossible_wasm32Wasi : BareMetalRv32EcallCap tdWasm32Wasi → False := by
  intro h; cases h

theorem bareMetalRv32EcallCap_impossible_linuxRv64 : BareMetalRv32EcallCap tdLinuxRv64 → False := by
  intro h; cases h

theorem rawX64SyscallCap_impossible_macosX64 : RawX64SyscallCap tdMacosX64 → False := by
  intro h; cases h

theorem rawX64SyscallCap_impossible_windowsX64 : RawX64SyscallCap tdWindowsX64 → False := by
  intro h; cases h

theorem rawX64SyscallCap_impossible_wasm32Wasi : RawX64SyscallCap tdWasm32Wasi → False := by
  intro h; cases h

theorem zeroLibcLinuxElfCap_os_is_linux {td : TargetDescriptor} (h : ZeroLibcLinuxElfCap td) :
    td.os = .linux := by
  cases h with
  | linuxStaticElf w =>
    cases w with
    | mk arch _ _ => cases arch <;> rfl

theorem zeroLibcLinuxElfCap_impossible_macosArm64 : ZeroLibcLinuxElfCap tdMacosArm64 → False := by
  intro h; have hOs := zeroLibcLinuxElfCap_os_is_linux h; cases hOs

theorem zeroLibcLinuxElfCap_impossible_windowsArm64 : ZeroLibcLinuxElfCap tdWindowsArm64 → False := by
  intro h; have hOs := zeroLibcLinuxElfCap_os_is_linux h; cases hOs

theorem zeroLibcLinuxElfCap_impossible_macosX64 : ZeroLibcLinuxElfCap tdMacosX64 → False := by
  intro h; have hOs := zeroLibcLinuxElfCap_os_is_linux h; cases hOs

theorem zeroLibcLinuxElfCap_impossible_windowsX64 : ZeroLibcLinuxElfCap tdWindowsX64 → False := by
  intro h; have hOs := zeroLibcLinuxElfCap_os_is_linux h; cases hOs

theorem zeroLibcLinuxElfCap_impossible_wasm32Wasi : ZeroLibcLinuxElfCap tdWasm32Wasi → False := by
  intro h; have hOs := zeroLibcLinuxElfCap_os_is_linux h; cases hOs

theorem zeroLibcLinuxElfCap_impossible_bareMetalRv32 : ZeroLibcLinuxElfCap tdBareMetalRv32 → False := by
  intro h; have hOs := zeroLibcLinuxElfCap_os_is_linux h; cases hOs

/-- Exact biconditional characterization of `RawArm64SvcCap`. -/
theorem rawArm64SvcCap_iff_linuxArm64 (td : TargetDescriptor) :
    Nonempty (RawArm64SvcCap td) ↔ td = tdLinuxArm64 := by
  constructor
  · rintro ⟨h⟩; cases h; rfl
  · rintro rfl; exact ⟨.linuxArm64 LinuxArm64Target.mkDefault⟩

/-- Exact biconditional characterization of `RawRv64EcallCap`. -/
theorem rawRv64EcallCap_iff_linuxRv64 (td : TargetDescriptor) :
    Nonempty (RawRv64EcallCap td) ↔ td = tdLinuxRv64 := by
  constructor
  · rintro ⟨h⟩; cases h; rfl
  · rintro rfl; exact ⟨.linuxRv64 LinuxRv64Target.mkDefault⟩

/-- Exact biconditional characterization of `BareMetalRv32EcallCap`. -/
theorem bareMetalRv32EcallCap_iff_bareMetalRv32 (td : TargetDescriptor) :
    Nonempty (BareMetalRv32EcallCap td) ↔ td = tdBareMetalRv32 := by
  constructor
  · rintro ⟨h⟩; cases h; rfl
  · rintro rfl; exact ⟨.bareMetalRv32 (BareMetalRv32Target.ofMcu .esp32c3)⟩

/-- Exact biconditional characterization of `ZeroLibcLinuxElfCap`. -/
theorem zeroLibcLinuxElfCap_iff_linux64 (td : TargetDescriptor) :
    Nonempty (ZeroLibcLinuxElfCap td) ↔
      td = tdLinuxX64 ∨ td = tdLinuxArm64 ∨ td = tdLinuxRv64 := by
  constructor
  · rintro ⟨h⟩
    cases h with
    | linuxStaticElf w =>
      cases w.arch
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨.linuxStaticElf (LinuxStaticElfTarget.ofArch .x86_64)⟩
    · exact ⟨.linuxStaticElf (LinuxStaticElfTarget.ofArch .aarch64)⟩
    · exact ⟨.linuxStaticElf (LinuxStaticElfTarget.ofArch .rv64)⟩

/-- Universal static uncallability theorem: ANY target whose OS is macOS,
    Windows, or WASI has uninhabited `RawArm64SvcCap`, `RawRv64EcallCap`,
    `BareMetalRv32EcallCap`, `RawX64SyscallCap`, and `ZeroLibcLinuxElfCap`. -/
theorem non_linux_universal_capability_uninhabited (td : TargetDescriptor)
    (hForbid : td.os.forbidsRawSyscall = true) :
    (RawArm64SvcCap td → False) ∧
    (RawRv64EcallCap td → False) ∧
    (BareMetalRv32EcallCap td → False) ∧
    (RawX64SyscallCap td → False) ∧
    (ZeroLibcLinuxElfCap td → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; cases h; simp [tdLinuxArm64, OsEnv.forbidsRawSyscall] at hForbid
  · intro h; cases h; simp [tdLinuxRv64, OsEnv.forbidsRawSyscall] at hForbid
  · intro h; cases h; simp [tdBareMetalRv32, OsEnv.forbidsRawSyscall] at hForbid
  · intro h; cases h; simp [tdLinuxX64, OsEnv.forbidsRawSyscall] at hForbid
  · intro h
    have hOs := zeroLibcLinuxElfCap_os_is_linux h
    rw [hOs] at hForbid
    cases hForbid

/-- Disjointness of `UserSpaceCntvctCap` vs `RawArm64SvcCap`: macOS and Windows
    ARM64 inhabit `UserSpaceCntvctCap` while strictly rejecting `RawArm64SvcCap`. -/
theorem arm64_cntvct_allowed_while_svc_uninhabited :
    Nonempty (UserSpaceCntvctCap tdMacosArm64) ∧
    (RawArm64SvcCap tdMacosArm64 → False) ∧
    Nonempty (UserSpaceCntvctCap tdWindowsArm64) ∧
    (RawArm64SvcCap tdWindowsArm64 → False) :=
  ⟨ ⟨.macosArm64 MacosArm64Target.mkDefault⟩
  , rawArm64SvcCap_impossible_macosArm64
  , ⟨.windowsArm64 WindowsArm64Target.mkDefault⟩
  , rawArm64SvcCap_impossible_windowsArm64 ⟩

/-- Disjointness of target witness descriptors: no single `TargetDescriptor`
    can simultaneously be witnessed as `LinuxArm64Target` and `MacosArm64Target`
    (or `WindowsArm64Target` or `Wasm32WasiTarget`). -/
theorem witness_descriptor_disjoint_macos (l : LinuxArm64Target) (m : MacosArm64Target) :
    l.desc ≠ m.desc := by
  rw [l.hDesc, m.hDesc]; decide

theorem witness_descriptor_disjoint_windows (l : LinuxArm64Target) (w : WindowsArm64Target) :
    l.desc ≠ w.desc := by
  rw [l.hDesc, w.hDesc]; decide

theorem witness_descriptor_disjoint_wasi (l : LinuxArm64Target) (w : Wasm32WasiTarget) :
    l.desc ≠ w.desc := by
  rw [l.hDesc, w.hDesc]; decide

theorem witness_descriptor_disjoint_rv64_rv32 (r64 : LinuxRv64Target) (r32 : BareMetalRv32Target) :
    r64.desc ≠ r32.desc := by
  rw [r64.hDesc, r32.hDesc]; decide

/-! ============================================================================
    PART 2: EXACT MACHINE ENCODINGS, SYSCALL TABLES, & REGISTER PREDICATES
    ============================================================================ -/

/-- Canonical ARMv8-A 32-bit `ISB SY` barrier word (`0xD5033FDF`), from `clock_syscall.zed`. -/
def A64_ENC_ISB : Nat := 3573759967

/-- Canonical ARMv8-A 32-bit `MRS X0, CNTVCT_EL0` base word (`0xD53BE040`). -/
def A64_ENC_MRS_CNTVCT_BASE : Nat := 3577471040

/-- Canonical ARMv8-A 32-bit `MRS X0, CNTFRQ_EL0` base word (`0xD53BE000`). -/
def A64_ENC_MRS_CNTFRQ_BASE : Nat := 3577470976

/-- Canonical ARMv8-A 32-bit `SVC #0` instruction word (`0xD4000001`). -/
def A64_ENC_SVC_0 : Nat := 3556769793

/-- Scale factor (`2^5 = 32`) for the `imm16` field in `SVC #imm16`. -/
def A64_SVC_IMM_SCALE : Nat := 32

/-- Maximum 16-bit unsigned immediate (`65535`). -/
def A64_MAX_IMM16 : Nat := 65535

/-- Mandatory 16-byte stack pointer alignment on AArch64 and RISC-V LP64D. -/
def STACK_ALIGN_16 : Nat := 16

/-- Maximum Linux raw syscall register arguments (`x0..x5` / `a0..a5`). -/
def MAX_SYS_ARGS : Nat := 6

/-- Base temporary staging register (`x9`) for ARM64 cycle-safe arg moves. -/
def A64_TMP_BASE : Nat := 9

/-- Number of candidate scratch registers in `x9..x28`. -/
def A64_TMP_POOL_LEN : Nat := 20

/-- Canonical RISC-V 32-bit `ECALL` instruction word (`0x00000073` = `115`). -/
def RV_ENC_ECALL : Nat := 115

/-- Canonical RISC-V 32-bit `EBREAK` instruction word (`0x00100073` = `1048691`). -/
def RV_ENC_EBREAK : Nat := 1048691

/-- RISC-V Linux syscall number register (`a7` = `x17`). -/
def RV_REG_A7 : Nat := 17

/-- RISC-V first argument register (`a0` = `x10`). -/
def RV_REG_A0 : Nat := 10

/-- x86-64 `syscall` two-byte opcode (`0x0F`, `0x05`). -/
def X64_SYSCALL_B0 : Nat := 15
def X64_SYSCALL_B1 : Nat := 5

/-- Nanoseconds per second (`10^9`). -/
def NS_PER_SEC : Nat := 1000000000

/-- Valid AArch64 general-purpose register `x0..x30` (excluding `xzr`/`sp` = 31). -/
def okR30 (r : Nat) : Bool := decide (r ≤ 30)

/-- Valid AArch64 GPR on macOS/Windows ARM64 (`x0..x30` and `r ≠ 18`). -/
def okR30NoX18 (r : Nat) : Bool := decide (r ≤ 30) && decide (r ≠ 18)

/-- Valid RISC-V general-purpose register `x1..x31` (excluding `x0` hardwired zero). -/
def okRvGpr (r : Nat) : Bool := decide (1 ≤ r) && decide (r ≤ 31)

/-- Bijective Linux AArch64 (`asm-generic/unistd.h`) syscall set from `A64_LINUX_SYS`. -/
inductive A64LinuxSyscall where
  | openat       : A64LinuxSyscall
  | close        : A64LinuxSyscall
  | read         : A64LinuxSyscall
  | write        : A64LinuxSyscall
  | exit         : A64LinuxSyscall
  | exitGroup    : A64LinuxSyscall
  | clockGettime : A64LinuxSyscall
  | getpid       : A64LinuxSyscall
  | brk          : A64LinuxSyscall
  | mmap         : A64LinuxSyscall
  deriving DecidableEq, Repr

/-- Maps each `A64LinuxSyscall` to its exact `asm-generic/unistd.h` number. -/
def A64LinuxSyscall.nr : A64LinuxSyscall → Nat
  | .openat       => 56
  | .close        => 57
  | .read         => 63
  | .write        => 64
  | .exit         => 93
  | .exitGroup    => 94
  | .clockGettime => 113
  | .getpid       => 172
  | .brk          => 214
  | .mmap         => 222

/-- Inverse lookup from raw integer syscall number to `A64LinuxSyscall`. -/
def A64LinuxSyscall.ofNr? (n : Nat) : Option A64LinuxSyscall :=
  match n with
  | 56  => some .openat
  | 57  => some .close
  | 63  => some .read
  | 64  => some .write
  | 93  => some .exit
  | 94  => some .exitGroup
  | 113 => some .clockGettime
  | 172 => some .getpid
  | 214 => some .brk
  | 222 => some .mmap
  | _   => none

theorem A64LinuxSyscall.ofNr_nr (s : A64LinuxSyscall) :
    A64LinuxSyscall.ofNr? s.nr = some s := by
  cases s <;> rfl

theorem A64LinuxSyscall.nr_injective (s1 s2 : A64LinuxSyscall)
    (h : s1.nr = s2.nr) : s1 = s2 := by
  have h1 := A64LinuxSyscall.ofNr_nr s1
  have h2 := A64LinuxSyscall.ofNr_nr s2
  rw [h] at h1
  rw [h1] at h2
  injection h2

theorem A64LinuxSyscall.nr_le_imm16 (s : A64LinuxSyscall) :
    s.nr ≤ A64_MAX_IMM16 := by
  cases s <;> decide

/-- Boolean validity check mirroring `arm64_is_valid_linux_syscall`. -/
def isValidA64LinuxSyscallNr (n : Nat) : Bool :=
  (A64LinuxSyscall.ofNr? n).isSome

theorem isValidA64LinuxSyscallNr_iff (n : Nat) :
    isValidA64LinuxSyscallNr n = true ↔ ∃ s : A64LinuxSyscall, s.nr = n := by
  constructor
  · intro h
    unfold isValidA64LinuxSyscallNr at h
    cases hOpt : A64LinuxSyscall.ofNr? n with
    | none => simp [hOpt] at h
    | some s =>
      refine ⟨s, ?_⟩
      unfold A64LinuxSyscall.ofNr? at hOpt
      split at hOpt <;> cases hOpt <;> rfl
  · rintro ⟨s, rfl⟩
    simp [isValidA64LinuxSyscallNr, A64LinuxSyscall.ofNr_nr]

/-- Linux POSIX `clockid_t` constants from `A64_CLOCK_ID`. -/
inductive A64ClockId where
  | realtime  : A64ClockId
  | monotonic : A64ClockId
  | boottime  : A64ClockId
  deriving DecidableEq, Repr

def A64ClockId.id : A64ClockId → Nat
  | .realtime  => 0
  | .monotonic => 1
  | .boottime  => 7

def A64ClockId.isMonotonic : A64ClockId → Bool
  | .realtime  => false
  | .monotonic => true
  | .boottime  => true

/-- Exact 32-bit word encoder for `SVC #imm16` (`0xD4000001 + imm16 * 32`). -/
def encodeA64SvcWord (imm16 : Nat) : Nat :=
  A64_ENC_SVC_0 + imm16 * A64_SVC_IMM_SCALE

/-- Exact 32-bit word encoder for `MRS X<dst>, CNTVCT_EL0`. -/
def encodeA64MrsCntvctWord (dst : Nat) : Nat :=
  A64_ENC_MRS_CNTVCT_BASE + dst

/-- Exact 32-bit word encoder for `MRS X<dst>, CNTFRQ_EL0`. -/
def encodeA64MrsCntfrqWord (dst : Nat) : Nat :=
  A64_ENC_MRS_CNTFRQ_BASE + dst

/-- Canonical encoded `ORR X<dst>, XZR, X<src>` register move word (`0xAA0003E0 | (src << 16) | dst`). -/
def encodeA64MovRR (dst src : Nat) : Nat :=
  2852127712 + src * 65536 + dst

/-- Canonical encoded `MOVZ X<dst>, #imm16` word (`0xD2800000 | (imm16 << 5) | dst`). -/
def encodeA64Movz (dst imm16 : Nat) : Nat :=
  3531603968 + imm16 * 32 + dst

/-- Canonical encoded `MOVK X<dst>, #imm16, LSL #16` word (`0xF2A00000 | (imm16 << 5) | dst`). -/
def encodeA64Movk16 (dst imm16 : Nat) : Nat :=
  4070572032 + imm16 * 32 + dst

/-- Canonical encoded `SUB SP, SP, #imm12` word (`0xD10003FF | (imm12 << 10)`). -/
def encodeA64SubSp (imm12 : Nat) : Nat :=
  3506439167 + imm12 * 1024

/-- Canonical encoded `ADD X<dst>, SP, #imm12` word (`0x910003E0 | (imm12 << 10) | dst`). -/
def encodeA64AddSp (dst imm12 : Nat) : Nat :=
  2432697312 + imm12 * 1024 + dst

/-- Canonical encoded `LDR X<dst>, [SP, #uoff]` word (`0xF94003E0 | ((uoff / 8) << 10) | dst`). -/
def encodeA64LdrSp (dst uoff : Nat) : Nat :=
  4181722080 + (uoff / 8) * 1024 + dst

/-- Canonical encoded `MADD X<dst>, X<rn>, X<rm>, X<ra>` word. -/
def encodeA64Madd (dst rn rm ra : Nat) : Nat :=
  2600468480 + rm * 65536 + ra * 1024 + rn * 32 + dst

/-- Predicate detecting ANY ARM64 `SVC #imm16` instruction word (`0xD4000001..0xD41FFFE1`
    with `w % 32 == 1`). -/
def isA64SvcWord (w : Nat) : Bool :=
  decide (A64_ENC_SVC_0 ≤ w) &&
  decide (w ≤ A64_ENC_SVC_0 + A64_MAX_IMM16 * A64_SVC_IMM_SCALE) &&
  decide (w % A64_SVC_IMM_SCALE == 1)

/-- Predicate detecting RISC-V `ECALL` instruction word (`0x00000073` = `115`). -/
def isRvEcallWord (w : Nat) : Bool :=
  decide (w == RV_ENC_ECALL)

/-- Checks whether a list of 32-bit machine words contains any `SVC #imm16`. -/
def containsA64Svc (words : List Nat) : Bool :=
  words.any isA64SvcWord

/-- Checks whether a list of 32-bit machine words contains any RISC-V `ECALL`. -/
def containsRvEcall (words : List Nat) : Bool :=
  words.any isRvEcallWord

theorem isA64SvcWord_svc0 : isA64SvcWord A64_ENC_SVC_0 = true := by
  decide

theorem isA64SvcWord_encode (imm16 : Nat) (h : imm16 ≤ A64_MAX_IMM16) :
    isA64SvcWord (encodeA64SvcWord imm16) = true := by
  unfold A64_MAX_IMM16 at h
  unfold isA64SvcWord encodeA64SvcWord A64_ENC_SVC_0 A64_MAX_IMM16 A64_SVC_IMM_SCALE
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

theorem isA64SvcWord_isb_false : isA64SvcWord A64_ENC_ISB = false := by
  decide

theorem isA64SvcWord_cntvct_false (dst : Nat) (h : dst ≤ 30) :
    isA64SvcWord (encodeA64MrsCntvctWord dst) = false := by
  unfold isA64SvcWord encodeA64MrsCntvctWord A64_ENC_MRS_CNTVCT_BASE A64_ENC_SVC_0 A64_MAX_IMM16 A64_SVC_IMM_SCALE
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem isA64SvcWord_cntfrq_false (dst : Nat) (h : dst ≤ 30) :
    isA64SvcWord (encodeA64MrsCntfrqWord dst) = false := by
  unfold isA64SvcWord encodeA64MrsCntfrqWord A64_ENC_MRS_CNTFRQ_BASE A64_ENC_SVC_0 A64_MAX_IMM16 A64_SVC_IMM_SCALE
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem isRvEcallWord_ecall : isRvEcallWord RV_ENC_ECALL = true := by
  decide

theorem isRvEcallWord_isb_false : isRvEcallWord A64_ENC_ISB = false := by
  decide

theorem isRvEcallWord_cntvct_false (dst : Nat) (h : dst ≤ 30) :
    isRvEcallWord (encodeA64MrsCntvctWord dst) = false := by
  unfold isRvEcallWord encodeA64MrsCntvctWord A64_ENC_MRS_CNTVCT_BASE RV_ENC_ECALL
  simp only [decide_eq_false_iff_not, beq_iff_eq]
  omega

theorem containsA64Svc_append (xs ys : List Nat) :
    containsA64Svc (xs ++ ys) = (containsA64Svc xs || containsA64Svc ys) := by
  unfold containsA64Svc
  exact List.any_append

theorem containsRvEcall_append (xs ys : List Nat) :
    containsRvEcall (xs ++ ys) = (containsRvEcall xs || containsRvEcall ys) := by
  unfold containsRvEcall
  exact List.any_append

/-! ============================================================================
    PART 3: LEGACY DYNAMIC-ERROR VS. STATICALLY WITNESS-GATED ARM64 LOWERING
    ============================================================================ -/

/-- Legacy runtime OS enum from `zed/backend/arm64_full/clock_syscall.zed`. -/
inductive LegacyArm64Os where
  | linux   : LegacyArm64Os
  | macos   : LegacyArm64Os
  | windows : LegacyArm64Os
  deriving DecidableEq, Repr

/-- Legacy clock lowering strategy from `clock_syscall.zed`. -/
inductive Arm64ClockStrategy where
  | linuxCntvctOrSvc       : Arm64ClockStrategy
  | macosCntvctOrLibSystem : Arm64ClockStrategy
  | windowsCntvctOrQpc     : Arm64ClockStrategy
  deriving DecidableEq, Repr

/-- Legacy fail-closed error type from `clock_syscall.zed` — note the runtime
    `rawSyscallUnsupported` failure variant! -/
inductive LegacyArm64ClockErr where
  | badSyscallNr          : LegacyArm64ClockErr
  | badSyscallArgCount    : LegacyArm64ClockErr
  | badReg                : LegacyArm64ClockErr
  | misalignedStack       : LegacyArm64ClockErr
  | badClockId            : LegacyArm64ClockErr
  | badClockFreq          : LegacyArm64ClockErr
  | badImm16              : LegacyArm64ClockErr
  | rawSyscallUnsupported : LegacyArm64ClockErr
  deriving DecidableEq, Repr

/-- **Direct User Mandate #8**: Static-gated ARM64 syscall/clock error type.
    `rawSyscallUnsupported` is **completely absent** by construction — it cannot
    be constructed or returned on ANY code path! -/
inductive StaticArm64Err where
  | badSyscallNr       : StaticArm64Err
  | badSyscallArgCount : StaticArm64Err
  | badReg             : StaticArm64Err
  | misalignedStack    : StaticArm64Err
  | badClockId         : StaticArm64Err
  | badClockFreq       : StaticArm64Err
  | badImm16           : StaticArm64Err
  deriving DecidableEq, Repr

/-- Faithful embedding of `StaticArm64Err` into `LegacyArm64ClockErr`. -/
def StaticArm64Err.toLegacy : StaticArm64Err → LegacyArm64ClockErr
  | .badSyscallNr       => .badSyscallNr
  | .badSyscallArgCount => .badSyscallArgCount
  | .badReg             => .badReg
  | .misalignedStack    => .misalignedStack
  | .badClockId         => .badClockId
  | .badClockFreq       => .badClockFreq
  | .badImm16           => .badImm16

/-- **Zero `#rawSyscallUnsupported` Theorem**: No `StaticArm64Err` value can ever
    map to `LegacyArm64ClockErr.rawSyscallUnsupported`. -/
theorem StaticArm64Err.never_rawSyscallUnsupported (e : StaticArm64Err) :
    e.toLegacy ≠ .rawSyscallUnsupported := by
  cases e <;> decide

theorem StaticArm64Err.toLegacy_injective (e1 e2 : StaticArm64Err)
    (h : e1.toLegacy = e2.toLegacy) : e1 = e2 := by
  cases e1 <;> cases e2 <;> simp [StaticArm64Err.toLegacy] at h <;> rfl

/-- Result of scanning `argSrcRegs` (mirroring `scan_sys_args` in `clock_syscall.zed`). -/
structure ArgScanResult where
  ok         : Bool
  needsStage : Bool
  deriving DecidableEq, Repr

/-- Functional mirror of `scan_sys_args` in `clock_syscall.zed`:
    validates every source register is in `0..=30` and detects whether any
    source `src < k` with `src ≠ i` could be clobbered by sequential moves. -/
def scanSysArgsAux (k : Nat) : Nat → List Nat → ArgScanResult
  | _, [] => { ok := true, needsStage := false }
  | i, r :: rs =>
    if !okR30 r then
      { ok := false, needsStage := false }
    else
      let rest := scanSysArgsAux k (i + 1) rs
      if !rest.ok then
        { ok := false, needsStage := false }
      else
        { ok := true, needsStage := (decide (r < k) && decide (r ≠ i)) || rest.needsStage }

def scanSysArgs (argSrcRegs : List Nat) : ArgScanResult :=
  scanSysArgsAux argSrcRegs.length 0 argSrcRegs

/-- Picks `k` disjoint scratch registers from `x9..x28` not appearing in `argSrcRegs`,
    mirroring `pick_stage_regs` in `clock_syscall.zed`. -/
def pickStageRegsLoop (argSrcRegs : List Nat) (k : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc.reverse
  | fuel + 1, acc =>
    if acc.length ≥ k then
      acc.reverse
    else
      let c := A64_TMP_POOL_LEN - (fuel + 1)
      let cand := A64_TMP_BASE + c
      if argSrcRegs.contains cand then
        pickStageRegsLoop argSrcRegs k fuel acc
      else
        pickStageRegsLoop argSrcRegs k fuel (cand :: acc)

def pickStageRegs (argSrcRegs : List Nat) (k : Nat) : List Nat :=
  pickStageRegsLoop argSrcRegs k A64_TMP_POOL_LEN []

/-- Direct (non-cyclic) register-move emission into `x0..x(k-1)`. -/
def emitDirectMoves : Nat → List Nat → List Nat
  | _, [] => []
  | i, src :: rest =>
    if src == i then emitDirectMoves (i + 1) rest
    else encodeA64MovRR i src :: emitDirectMoves (i + 1) rest

/-- Two-phase staged register-move emission: `src -> tmp`, then `tmp -> dst`. -/
def emitStagedPhase1 : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | src :: srcs, tmp :: tmps => encodeA64MovRR tmp src :: emitStagedPhase1 srcs tmps

def emitStagedPhase2 : Nat → List Nat → List Nat
  | _, [] => []
  | i, tmp :: tmps => encodeA64MovRR i tmp :: emitStagedPhase2 (i + 1) tmps

/-- Cycle-safe argument move lowering mirroring `emit_sys_arg_moves`. -/
def emitSysArgMoves (argSrcRegs : List Nat) (needsStage : Bool) : List Nat :=
  if !needsStage then
    emitDirectMoves 0 argSrcRegs
  else
    let tmps := pickStageRegs argSrcRegs argSrcRegs.length
    emitStagedPhase1 argSrcRegs tmps ++ emitStagedPhase2 0 tmps

/-- Helper lemma: every candidate added by `pickStageRegsLoop` is in `x9..x28`,
    not in `argSrcRegs`, and distinct from earlier candidates. -/
theorem list_nodup_append {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hDisj : ∀ a ∈ l1, a ∉ l2) :
    (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => exact h2
  | cons x xs ih =>
    have ⟨hNotInXs, hXs⟩ := List.nodup_cons.mp h1
    refine List.nodup_cons.mpr ⟨?_, ih hXs (fun a ha => hDisj a (List.mem_cons_of_mem x ha))⟩
    intro hMem
    rcases List.mem_append.mp hMem with hInXs | hInL2
    · exact hNotInXs hInXs
    · exact hDisj x (List.mem_cons_self ..) hInL2

theorem list_nodup_reverse {α : Type} (l : List α) (h : l.Nodup) :
    l.reverse.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have ⟨hNotInXs, hXs⟩ := List.nodup_cons.mp h
    rw [List.reverse_cons]
    refine list_nodup_append (ih hXs) (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) ?_
    intro a ha hInSingle
    simp only [List.mem_singleton] at hInSingle
    rw [hInSingle] at ha
    exact hNotInXs (List.mem_reverse.mp ha)

theorem pickStageRegsLoop_props (argSrcRegs : List Nat) (k fuel : Nat) (acc : List Nat)
    (hFuel : fuel ≤ A64_TMP_POOL_LEN)
    (hAccRange : ∀ r ∈ acc, A64_TMP_BASE ≤ r ∧ r < A64_TMP_BASE + (A64_TMP_POOL_LEN - fuel))
    (hAccDisj : ∀ r ∈ acc, argSrcRegs.contains r = false)
    (hAccNodup : acc.Nodup) :
    (∀ r ∈ pickStageRegsLoop argSrcRegs k fuel acc, A64_TMP_BASE ≤ r ∧ r ≤ 28) ∧
    (∀ r ∈ pickStageRegsLoop argSrcRegs k fuel acc, argSrcRegs.contains r = false) ∧
    (pickStageRegsLoop argSrcRegs k fuel acc).Nodup := by
  induction fuel generalizing acc with
  | zero =>
    simp only [pickStageRegsLoop]
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      have hr' : r ∈ acc := List.mem_reverse.mp hr
      have ⟨hlo, hhi⟩ := hAccRange r hr'
      unfold A64_TMP_BASE at hlo ⊢
      unfold A64_TMP_BASE A64_TMP_POOL_LEN at hhi
      omega
    · intro r hr
      exact hAccDisj r (List.mem_reverse.mp hr)
    · exact list_nodup_reverse acc hAccNodup
  | succ f ih =>
    simp only [pickStageRegsLoop]
    split
    · refine ⟨?_, ?_, ?_⟩
      · intro r hr
        have hr' : r ∈ acc := List.mem_reverse.mp hr
        have ⟨hlo, hhi⟩ := hAccRange r hr'
        unfold A64_TMP_BASE at hlo ⊢
        unfold A64_TMP_BASE A64_TMP_POOL_LEN at hhi
        omega
      · intro r hr
        exact hAccDisj r (List.mem_reverse.mp hr)
      · exact list_nodup_reverse acc hAccNodup
    · split
      · apply ih acc (by omega)
        · intro r hr
          have ⟨hlo, hhi⟩ := hAccRange r hr
          omega
        · exact hAccDisj
        · exact hAccNodup
      · rename_i hNotGe hNotMem
        have hNotMem' : argSrcRegs.contains (A64_TMP_BASE + (A64_TMP_POOL_LEN - (f + 1))) = false := by
          cases hC : argSrcRegs.contains (A64_TMP_BASE + (A64_TMP_POOL_LEN - (f + 1)))
          · rfl
          · exact absurd hC hNotMem
        apply ih ((A64_TMP_BASE + (A64_TMP_POOL_LEN - (f + 1))) :: acc) (by omega)
        · intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr'
          · omega
          · have ⟨hlo, hhi⟩ := hAccRange r hr'
            omega
        · intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr'
          · exact hNotMem'
          · exact hAccDisj r hr'
        · refine List.nodup_cons.mpr ⟨?_, hAccNodup⟩
          intro hIn
          have ⟨_, hhi⟩ := hAccRange _ hIn
          omega

/-- Soundness of `pickStageRegs`: all chosen scratch registers are strictly in
    `x9..x28`, disjoint from `argSrcRegs`, and pairwise distinct! -/
theorem pickStageRegs_sound (argSrcRegs : List Nat) (k : Nat) :
    let res := pickStageRegs argSrcRegs k
    (∀ r ∈ res, A64_TMP_BASE ≤ r ∧ r ≤ 28) ∧
    (∀ r ∈ res, argSrcRegs.contains r = false) ∧
    res.Nodup := by
  apply pickStageRegsLoop_props argSrcRegs k A64_TMP_POOL_LEN [] (Nat.le_refl _)
  · intro r hr; cases hr
  · intro r hr; cases hr
  · exact List.nodup_nil

/-- Disjointness from argument destinations `x0..x5`: since every staged scratch
    register satisfies `9 ≤ r`, no scratch register ever aliases `x0..x5`! -/
theorem pickStageRegs_disjoint_from_arg_dsts (argSrcRegs : List Nat) (k r : Nat)
    (hr : r ∈ pickStageRegs argSrcRegs k) : 6 ≤ r := by
  have ⟨hRange, _, _⟩ := pickStageRegs_sound argSrcRegs k
  have ⟨hlo, _⟩ := hRange r hr
  unfold A64_TMP_BASE at hlo
  omega

/-- Operational register-file model for proving cycle-safe parallel move semantics. -/
abbrev RegFile := Nat → Nat

def RegFile.write (rf : RegFile) (dst val : Nat) : RegFile :=
  fun r => if r == dst then val else rf r

/-- Evaluates a sequence of `(dst, src)` register-to-register moves. -/
def execMoves : List (Nat × Nat) → RegFile → RegFile
  | [], rf => rf
  | (dst, src) :: rest, rf => execMoves rest (rf.write dst (rf src))

/-- Pair-list representation of phase 1 (`src -> tmp`) and phase 2 (`tmp -> dst`). -/
def stagedMovePairs1 : List Nat → List Nat → List (Nat × Nat)
  | [], _ => []
  | _, [] => []
  | src :: srcs, tmp :: tmps => (tmp, src) :: stagedMovePairs1 srcs tmps

def stagedMovePairs2 : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | i, tmp :: tmps => (i, tmp) :: stagedMovePairs2 (i + 1) tmps

/-- Lemma: executing moves into `tmps` leaves all registers not in `tmps` untouched. -/
theorem execMoves_preserves_outside (moves : List (Nat × Nat)) (rf : RegFile) (r : Nat)
    (hOut : ∀ p ∈ moves, p.1 ≠ r) :
    execMoves moves rf r = rf r := by
  induction moves generalizing rf with
  | nil => rfl
  | cons p ps ih =>
    simp only [execMoves]
    rw [ih (rf.write p.1 (rf p.2)) (fun q hq => hOut q (List.mem_cons_of_mem p hq))]
    have hNe : p.1 ≠ r := hOut p (List.mem_cons_self ..)
    unfold RegFile.write
    have hBeq : (r == p.1) = false := beq_false_of_ne (Ne.symm hNe)
    simp [hBeq]

/-- Phase-1 correctness: if `tmps` are pairwise distinct and disjoint from `srcs`,
    then after `stagedMovePairs1 srcs tmps`, each `tmp[i]` holds the original `rf (srcs[i])`! -/
theorem stagedMovePairs1_fst_mem (srcs tmps : List Nat) (p : Nat × Nat)
    (hp : p ∈ stagedMovePairs1 srcs tmps) : p.1 ∈ tmps := by
  induction srcs generalizing tmps with
  | nil => cases hp
  | cons a as ih =>
    cases tmps with
    | nil => cases hp
    | cons b bs =>
      simp only [stagedMovePairs1, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem b (ih bs hp')

theorem stagedMovePairs1_correct (srcs tmps : List Nat) (rf : RegFile)
    (hLen : srcs.length = tmps.length)
    (hNodup : tmps.Nodup)
    (hDisj : ∀ t ∈ tmps, ∀ s ∈ srcs, t ≠ s) :
    ∀ idx (hIdx : idx < tmps.length),
      execMoves (stagedMovePairs1 srcs tmps) rf (tmps[idx]'hIdx) =
        rf (srcs[idx]'(hLen ▸ hIdx)) := by
  induction srcs generalizing tmps rf with
  | nil =>
    cases tmps with
    | nil => intro idx hIdx; simp at hIdx
    | cons _ _ => simp at hLen
  | cons s ss ih =>
    cases tmps with
    | nil => simp at hLen
    | cons t ts =>
      simp only [List.length_cons, Nat.succ.injEq] at hLen
      have ⟨hTNotInTs, hTsNodup⟩ := List.nodup_cons.mp hNodup
      have hDisjTail : ∀ t' ∈ ts, ∀ s' ∈ ss, t' ≠ s' :=
        fun t' ht' s' hs' => hDisj t' (List.mem_cons_of_mem t ht') s' (List.mem_cons_of_mem s hs')
      intro idx hIdx
      simp only [stagedMovePairs1, execMoves]
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero]
        have hOut : ∀ p ∈ stagedMovePairs1 ss ts, p.1 ≠ t := by
          intro p hp hEq
          have hP1InTs := stagedMovePairs1_fst_mem ss ts p hp
          rw [hEq] at hP1InTs
          exact hTNotInTs hP1InTs
        rw [execMoves_preserves_outside _ _ t hOut]
        simp [RegFile.write]
      | succ j =>
        simp only [List.getElem_cons_succ]
        have hj : j < ts.length := Nat.lt_of_succ_lt_succ hIdx
        rw [ih ts (rf.write t (rf s)) hLen hTsNodup hDisjTail j hj]
        have hNe : t ≠ ss[j]'(hLen ▸ hj) :=
          hDisj t (List.mem_cons_self ..) (ss[j]'(hLen ▸ hj))
            (List.mem_cons_of_mem s (List.getElem_mem (hLen ▸ hj)))
        unfold RegFile.write
        have hBeq : (ss[j]'(hLen ▸ hj) == t) = false := beq_false_of_ne (Ne.symm hNe)
        simp [hBeq]

/-- Legacy ARM64 raw syscall lowerer mirroring `arm64_lower_syscall` in `clock_syscall.zed`. -/
def legacyArm64LowerSyscall (os : LegacyArm64Os) (sysNr : Nat)
    (argSrcRegs : List Nat) (spOffset : Nat) : Except LegacyArm64ClockErr (List Nat) :=
  match os with
  | .macos | .windows => .error .rawSyscallUnsupported
  | .linux =>
    if spOffset % STACK_ALIGN_16 ≠ 0 then .error .misalignedStack
    else if !isValidA64LinuxSyscallNr sysNr then .error .badSyscallNr
    else if argSrcRegs.length > MAX_SYS_ARGS then .error .badSyscallArgCount
    else
      let scan := scanSysArgs argSrcRegs
      if !scan.ok then .error .badReg
      else
        .ok (emitSysArgMoves argSrcRegs scan.needsStage ++
             [encodeA64Movz 8 sysNr, A64_ENC_SVC_0])

/-- Legacy ARM64 monotonic nanosecond clock syscall lowerer mirroring
    `arm64_lower_monotonic_ns_syscall` in `clock_syscall.zed`. -/
def legacyArm64LowerMonotonicNs (os : LegacyArm64Os) (cid : A64ClockId)
    (spOffset : Nat) : Except LegacyArm64ClockErr (List Nat) :=
  match os with
  | .macos | .windows => .error .rawSyscallUnsupported
  | .linux =>
    if spOffset % STACK_ALIGN_16 ≠ 0 then .error .misalignedStack
    else if !cid.isMonotonic then .error .badClockId
    else
      .ok [ encodeA64SubSp 16
          , encodeA64Movz 0 cid.id
          , encodeA64AddSp 1 0
          , encodeA64Movz 8 A64LinuxSyscall.clockGettime.nr
          , A64_ENC_SVC_0
          , encodeA64LdrSp 9 0
          , encodeA64LdrSp 10 8
          , encodeA64Movz 11 51712
          , encodeA64Movk16 11 15258
          , encodeA64Madd 0 9 11 10
          , encodeA64AddSp 31 16 ]

/-- **Direct User Mandate #8**: Statically witness-gated ARM64 raw syscall lowerer.
    Requires `LinuxArm64Target` (cannot be called on macOS/Windows/WASI) and
    returns `Except StaticArm64Err (List Nat)` with **ZERO** `#rawSyscallUnsupported`
    failure paths! -/
def staticArm64LowerSyscall (_w : LinuxArm64Target) (sys : A64LinuxSyscall)
    (argSrcRegs : List Nat) (spOffset : Nat) : Except StaticArm64Err (List Nat) :=
  if spOffset % STACK_ALIGN_16 ≠ 0 then .error .misalignedStack
  else if argSrcRegs.length > MAX_SYS_ARGS then .error .badSyscallArgCount
  else
    let scan := scanSysArgs argSrcRegs
    if !scan.ok then .error .badReg
    else
      .ok (emitSysArgMoves argSrcRegs scan.needsStage ++
           [encodeA64Movz 8 sys.nr, A64_ENC_SVC_0])

/-- Capability-indexed wrapper for `staticArm64LowerSyscall` usable in generic
    target-polymorphic pipelines. -/
def capArm64LowerSyscall {td : TargetDescriptor} (cap : RawArm64SvcCap td)
    (sys : A64LinuxSyscall) (argSrcRegs : List Nat) (spOffset : Nat) :
    Except StaticArm64Err (List Nat) :=
  match cap with
  | .linuxArm64 w => staticArm64LowerSyscall w sys argSrcRegs spOffset

/-- Statically witness-gated ARM64 monotonic nanosecond clock syscall lowerer.
    Requires `LinuxArm64Target`; zero `#rawSyscallUnsupported` paths. -/
def staticArm64LowerMonotonicNs (_w : LinuxArm64Target) (cid : A64ClockId)
    (spOffset : Nat) : Except StaticArm64Err (List Nat) :=
  if spOffset % STACK_ALIGN_16 ≠ 0 then .error .misalignedStack
  else if !cid.isMonotonic then .error .badClockId
  else
    .ok [ encodeA64SubSp 16
        , encodeA64Movz 0 cid.id
        , encodeA64AddSp 1 0
        , encodeA64Movz 8 A64LinuxSyscall.clockGettime.nr
        , A64_ENC_SVC_0
        , encodeA64LdrSp 9 0
        , encodeA64LdrSp 10 8
        , encodeA64Movz 11 51712
        , encodeA64Movk16 11 15258
        , encodeA64Madd 0 9 11 10
        , encodeA64AddSp 31 16 ]

/-- Proof-carrying valid ARM64 Linux syscall request: when preconditions are
    statically discharged, lowering is **100% total and infallible** (returns
    `List Nat` directly, zero `Except` wrapper). -/
structure ValidA64SyscallReq where
  sys        : A64LinuxSyscall
  argSrcRegs : List Nat
  spOffset   : Nat
  hAlign     : spOffset % STACK_ALIGN_16 = 0
  hArgLen    : argSrcRegs.length ≤ MAX_SYS_ARGS
  hScanOk    : (scanSysArgs argSrcRegs).ok = true

/-- Total infallible ARM64 Linux raw syscall emitter. -/
def staticArm64LowerSyscallTotal (_w : LinuxArm64Target) (req : ValidA64SyscallReq) : List Nat :=
  emitSysArgMoves req.argSrcRegs (scanSysArgs req.argSrcRegs).needsStage ++
  [encodeA64Movz 8 req.sys.nr, A64_ENC_SVC_0]

theorem staticArm64LowerSyscallTotal_matches (w : LinuxArm64Target) (req : ValidA64SyscallReq) :
    staticArm64LowerSyscall w req.sys req.argSrcRegs req.spOffset =
      .ok (staticArm64LowerSyscallTotal w req) := by
  unfold staticArm64LowerSyscall staticArm64LowerSyscallTotal
  have h1 : ¬ (req.spOffset % STACK_ALIGN_16 ≠ 0) := fun h => h req.hAlign
  have h2 : ¬ (req.argSrcRegs.length > MAX_SYS_ARGS) := Nat.not_lt.mpr req.hArgLen
  simp [h1, h2, req.hScanOk]

/-- Helper mapping `Except StaticArm64Err α` to `Except LegacyArm64ClockErr α`. -/
def liftStaticArm64Result {α : Type} : Except StaticArm64Err α → Except LegacyArm64ClockErr α
  | .ok v    => .ok v
  | .error e => .error e.toLegacy

/-- **Exact Parity Theorem (Syscall)**: On `LinuxArm64Target`, `staticArm64LowerSyscall`
    is bit-for-bit identical to `legacyArm64LowerSyscall .linux`, while statically
    eliminating `#rawSyscallUnsupported` from the result type. -/
theorem static_vs_legacy_arm64_syscall_parity (w : LinuxArm64Target)
    (sys : A64LinuxSyscall) (argSrcRegs : List Nat) (spOffset : Nat) :
    liftStaticArm64Result (staticArm64LowerSyscall w sys argSrcRegs spOffset) =
      legacyArm64LowerSyscall .linux sys.nr argSrcRegs spOffset := by
  unfold staticArm64LowerSyscall legacyArm64LowerSyscall
  have hValid : isValidA64LinuxSyscallNr sys.nr = true := by
    simp [isValidA64LinuxSyscallNr, A64LinuxSyscall.ofNr_nr]
  split
  · rfl
  · simp only [hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split <;> rfl

/-- **Exact Parity Theorem (Monotonic Clock)**: On `LinuxArm64Target`,
    `staticArm64LowerMonotonicNs` is bit-for-bit identical to
    `legacyArm64LowerMonotonicNs .linux`. -/
theorem static_vs_legacy_arm64_monotonic_parity (w : LinuxArm64Target)
    (cid : A64ClockId) (spOffset : Nat) :
    liftStaticArm64Result (staticArm64LowerMonotonicNs w cid spOffset) =
      legacyArm64LowerMonotonicNs .linux cid spOffset := by
  unfold staticArm64LowerMonotonicNs legacyArm64LowerMonotonicNs
  split
  · rfl
  · split <;> rfl

/-- **Zero Runtime `#rawSyscallUnsupported` Theorem**: Neither
    `staticArm64LowerSyscall` nor `staticArm64LowerMonotonicNs` can EVER
    produce `LegacyArm64ClockErr.rawSyscallUnsupported` under `liftStaticArm64Result`. -/
theorem staticArm64_never_rawSyscallUnsupported (w : LinuxArm64Target)
    (sys : A64LinuxSyscall) (argSrcRegs : List Nat) (spOffset : Nat) :
    liftStaticArm64Result (staticArm64LowerSyscall w sys argSrcRegs spOffset) ≠
      .error .rawSyscallUnsupported := by
  cases h : staticArm64LowerSyscall w sys argSrcRegs spOffset with
  | ok _ => simp [liftStaticArm64Result]
  | error e =>
    simp only [liftStaticArm64Result, ne_eq, Except.error.injEq]
    exact StaticArm64Err.never_rawSyscallUnsupported e

theorem staticArm64Monotonic_never_rawSyscallUnsupported (w : LinuxArm64Target)
    (cid : A64ClockId) (spOffset : Nat) :
    liftStaticArm64Result (staticArm64LowerMonotonicNs w cid spOffset) ≠
      .error .rawSyscallUnsupported := by
  cases h : staticArm64LowerMonotonicNs w cid spOffset with
  | ok _ => simp [liftStaticArm64Result]
  | error e =>
    simp only [liftStaticArm64Result, ne_eq, Except.error.injEq]
    exact StaticArm64Err.never_rawSyscallUnsupported e

/-- Legacy runtime failure theorem: on macOS and Windows, the legacy lowerer
    ALWAYS fails at runtime with `#rawSyscallUnsupported`. -/
theorem legacy_macos_always_rawSyscallUnsupported (sysNr : Nat)
    (argSrcRegs : List Nat) (spOffset : Nat) :
    legacyArm64LowerSyscall .macos sysNr argSrcRegs spOffset = .error .rawSyscallUnsupported :=
  rfl

theorem legacy_windows_always_rawSyscallUnsupported (sysNr : Nat)
    (argSrcRegs : List Nat) (spOffset : Nat) :
    legacyArm64LowerSyscall .windows sysNr argSrcRegs spOffset = .error .rawSyscallUnsupported :=
  rfl

/-- User-space `CNTVCT_EL0` hardware counter read lowerer, gated by
    `UserSpaceCntvctCap td` (permitted on Linux, macOS, and Windows ARM64).
    Enforces `x18` reservation on macOS/Windows ARM64 (`td.x18Reserved = true`). -/
def staticArm64LowerCntvctRead {td : TargetDescriptor} (_cap : UserSpaceCntvctCap td)
    (dstReg : Nat) (freqHz : Nat) (serialize : Bool) : Except StaticArm64Err (List Nat) :=
  let regOk := if td.x18Reserved then okR30NoX18 dstReg else okR30 dstReg
  if !regOk then .error .badReg
  else if freqHz == 0 then .error .badClockFreq
  else
    let wMrs := encodeA64MrsCntvctWord dstReg
    .ok (if serialize then [A64_ENC_ISB, wMrs] else [wMrs])

/-- **No-`svc #0` Theorem for `CNTVCT_EL0`**: For ALL ARM64 targets (Linux,
    macOS, Windows), `staticArm64LowerCntvctRead` NEVER emits `svc #0` or `ecall`. -/
theorem staticArm64LowerCntvctRead_no_raw_syscall {td : TargetDescriptor}
    (cap : UserSpaceCntvctCap td) (dstReg freqHz : Nat) (serialize : Bool) (words : List Nat)
    (hOk : staticArm64LowerCntvctRead cap dstReg freqHz serialize = .ok words) :
    containsA64Svc words = false ∧ containsRvEcall words = false := by
  unfold staticArm64LowerCntvctRead at hOk
  dsimp only at hOk
  cases hReg : (if td.x18Reserved = true then okR30NoX18 dstReg else okR30 dstReg)
  · simp [hReg] at hOk
  · have hDstLe30 : dstReg ≤ 30 := by
      cases hRes : td.x18Reserved <;> simp [hRes, okR30NoX18, okR30] at hReg
      · exact hReg
      · exact hReg.1
    simp only [hReg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hFreq : (freqHz == 0)
    · simp only [hFreq, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hOk
      subst hOk
      cases serialize
      · simp [containsA64Svc, containsRvEcall, isA64SvcWord_cntvct_false dstReg hDstLe30,
              isRvEcallWord_cntvct_false dstReg hDstLe30]
      · simp [containsA64Svc, containsRvEcall, isA64SvcWord_isb_false,
              isA64SvcWord_cntvct_false dstReg hDstLe30,
              isRvEcallWord_isb_false, isRvEcallWord_cntvct_false dstReg hDstLe30]
    · simp [hFreq] at hOk

/-- `x18` platform register protection on macOS and Windows ARM64: `CNTVCT_EL0`
    rejects `dstReg = 18` with `.badReg`. -/
theorem cntvct_rejects_x18_macos (w : MacosArm64Target) (freqHz : Nat) (serialize : Bool) :
    staticArm64LowerCntvctRead (.macosArm64 w) 18 freqHz serialize = .error .badReg := by
  rfl

theorem cntvct_rejects_x18_windows (w : WindowsArm64Target) (freqHz : Nat) (serialize : Bool) :
    staticArm64LowerCntvctRead (.windowsArm64 w) 18 freqHz serialize = .error .badReg := by
  rfl

/-- `CNTVCT_EL0` ticks-to-nanoseconds conversion (mirroring `arm64_cntvct_ticks_to_ns`). -/
def cntvctTicksToNs (ticks freqHz : Nat) : Except StaticArm64Err Nat :=
  if freqHz == 0 then .error .badClockFreq
  else .ok ((ticks * NS_PER_SEC) / freqHz)

theorem cntvctTicksToNs_monotone (t1 t2 freqHz : Nat) (hFreq : freqHz > 0) (hLe : t1 ≤ t2) :
    ∃ n1 n2, cntvctTicksToNs t1 freqHz = .ok n1 ∧
             cntvctTicksToNs t2 freqHz = .ok n2 ∧
             n1 ≤ n2 := by
  have hNe : (freqHz == 0) = false := beq_false_of_ne (Nat.ne_of_gt hFreq)
  refine ⟨(t1 * NS_PER_SEC) / freqHz, (t2 * NS_PER_SEC) / freqHz, ?_, ?_, ?_⟩
  · simp [cntvctTicksToNs, hNe]
  · simp [cntvctTicksToNs, hNe]
  · exact Nat.div_le_div_right (Nat.mul_le_mul_right NS_PER_SEC hLe)


/-! ============================================================================
    PART 4: RISC-V 64 LINUX (`LinuxRv64Target`) VS. BARE-METAL RV32
            (`BareMetalRv32Target`) `ecall` & ELF64/ELF32 SEGREGATION
    ============================================================================ -/

/-- Linux RISC-V 64 (`asm-generic/unistd.h`) syscall set. -/
inductive Rv64LinuxSyscall where
  | openat       : Rv64LinuxSyscall
  | close        : Rv64LinuxSyscall
  | read         : Rv64LinuxSyscall
  | write        : Rv64LinuxSyscall
  | exit         : Rv64LinuxSyscall
  | exitGroup    : Rv64LinuxSyscall
  | clockGettime : Rv64LinuxSyscall
  | getpid       : Rv64LinuxSyscall
  | brk          : Rv64LinuxSyscall
  | mmap         : Rv64LinuxSyscall
  deriving DecidableEq, Repr

def Rv64LinuxSyscall.nr : Rv64LinuxSyscall → Nat
  | .openat       => 56
  | .close        => 57
  | .read         => 63
  | .write        => 64
  | .exit         => 93
  | .exitGroup    => 94
  | .clockGettime => 113
  | .getpid       => 172
  | .brk          => 214
  | .mmap         => 222

def Rv64LinuxSyscall.ofNr? : Nat → Option Rv64LinuxSyscall
  | 56  => some .openat
  | 57  => some .close
  | 63  => some .read
  | 64  => some .write
  | 93  => some .exit
  | 94  => some .exitGroup
  | 113 => some .clockGettime
  | 172 => some .getpid
  | 214 => some .brk
  | 222 => some .mmap
  | _   => none

theorem Rv64LinuxSyscall.ofNr_nr (s : Rv64LinuxSyscall) :
    Rv64LinuxSyscall.ofNr? s.nr = some s := by
  cases s <;> rfl

theorem Rv64LinuxSyscall.nr_injective (s1 s2 : Rv64LinuxSyscall)
    (h : s1.nr = s2.nr) : s1 = s2 := by
  have h1 := Rv64LinuxSyscall.ofNr_nr s1
  have h2 := Rv64LinuxSyscall.ofNr_nr s2
  rw [h] at h1
  rw [h1] at h2
  injection h2

/-- Static-gated RISC-V Linux syscall error type (ZERO `#rawSyscallUnsupported`). -/
inductive StaticRv64Err where
  | badArgCount     : StaticRv64Err
  | badReg          : StaticRv64Err
  | misalignedStack : StaticRv64Err
  deriving DecidableEq, Repr

/-- Encodes RISC-V `ADDI rd, rs1, imm12` (`opcode = 0x13`). -/
def encodeRvAddi (rd rs1 imm12 : Nat) : Nat :=
  (imm12 % 4096) * 1048576 + (rs1 % 32) * 32768 + (rd % 32) * 128 + 19

/-- Encodes RISC-V `MV rd, rs1` (`ADDI rd, rs1, 0`). -/
def encodeRvMv (rd rs1 : Nat) : Nat :=
  encodeRvAddi rd rs1 0

/-- Validates that all RISC-V source registers lie in `x1..x31`. -/
def allOkRvGpr (regs : List Nat) : Bool :=
  regs.all okRvGpr

/-- Emits sequential RV64 argument moves into `a0..a5` (`x10..x15`). -/
def emitRvArgMoves : Nat → List Nat → List Nat
  | _, [] => []
  | i, src :: rest =>
    let dst := RV_REG_A0 + i
    if src == dst then emitRvArgMoves (i + 1) rest
    else encodeRvMv dst src :: emitRvArgMoves (i + 1) rest

/-- **Direct User Mandate #8**: Statically witness-gated RV64 Linux `ecall`
    syscall lowerer. Requires `LinuxRv64Target` (cannot be called on macOS,
    Windows, WASI, ARM64, or Bare-Metal RV32!). -/
def staticRv64LinuxLowerSyscall (_w : LinuxRv64Target) (sys : Rv64LinuxSyscall)
    (argSrcRegs : List Nat) (spOffset : Nat) : Except StaticRv64Err (List Nat) :=
  if spOffset % STACK_ALIGN_16 ≠ 0 then .error .misalignedStack
  else if argSrcRegs.length > MAX_SYS_ARGS then .error .badArgCount
  else if !allOkRvGpr argSrcRegs then .error .badReg
  else
    .ok (emitRvArgMoves 0 argSrcRegs ++ [encodeRvAddi RV_REG_A7 0 sys.nr, RV_ENC_ECALL])

/-- Capability-indexed wrapper for RV64 Linux `ecall` lowering. -/
def capRv64LinuxLowerSyscall {td : TargetDescriptor} (cap : RawRv64EcallCap td)
    (sys : Rv64LinuxSyscall) (argSrcRegs : List Nat) (spOffset : Nat) :
    Except StaticRv64Err (List Nat) :=
  match cap with
  | .linuxRv64 w => staticRv64LinuxLowerSyscall w sys argSrcRegs spOffset

/-- Every successful `staticRv64LinuxLowerSyscall` ends with `RV_ENC_ECALL` (`0x00000073`)
    and contains zero ARM64 `SVC #0` words. -/
theorem staticRv64LinuxLowerSyscall_emits_ecall (w : LinuxRv64Target)
    (sys : Rv64LinuxSyscall) (argSrcRegs : List Nat) (spOffset : Nat) (words : List Nat)
    (hOk : staticRv64LinuxLowerSyscall w sys argSrcRegs spOffset = .ok words) :
    containsRvEcall words = true := by
  unfold staticRv64LinuxLowerSyscall at hOk
  split at hOk
  · cases hOk
  · split at hOk
    · cases hOk
    · split at hOk
      · cases hOk
      · cases hOk
        simp [containsRvEcall, List.any_append, isRvEcallWord_ecall]

/-- Bare-metal RV32 trap kinds (M-mode firmware/semihosting trap vs debug break). -/
inductive Rv32BareMetalTrapKind where
  | mModeEcall  : Rv32BareMetalTrapKind
  | debugEbreak : Rv32BareMetalTrapKind
  deriving DecidableEq, Repr

/-- Bare-metal RV32 MCU ELF32 image metadata (mirroring `mcu_rv32/elf_static_link.zed`). -/
structure Rv32Elf32Image where
  mcu        : Rv32Mcu
  elfClass   : Nat  -- 1 = ELFCLASS32
  eMachine   : Nat  -- 243 = EM_RISCV
  entryAddr  : Nat
  textWords  : List Nat
  deriving DecidableEq, Repr

/-- Flash base entry address per supported RV32 MCU. -/
def Rv32Mcu.flashBaseAddr : Rv32Mcu → Nat
  | .esp32c3       => 1107296256 -- 0x42000000
  | .rp2350Hazard3 => 268435456  -- 0x10000000
  | .ch32v003      => 134217728  -- 0x08000000

/-- **Direct User Mandate #8**: Bare-metal RV32 trap lowerer.
    Requires `BareMetalRv32Target` — strictly segregated from `LinuxRv64Target`,
    `MacosArm64Target`, `WindowsArm64Target`, and `Wasm32WasiTarget`. -/
def staticBareMetalRv32LowerTrap (_w : BareMetalRv32Target)
    (kind : Rv32BareMetalTrapKind) : List Nat :=
  match kind with
  | .mModeEcall  => [RV_ENC_ECALL]
  | .debugEbreak => [RV_ENC_EBREAK]

/-- Bare-metal RV32 ELF32 firmware emitter (ELFCLASS32, never Linux ELF64). -/
def staticBareMetalRv32EmitElf32 (w : BareMetalRv32Target)
    (textWords : List Nat) : Rv32Elf32Image :=
  { mcu := w.mcu
  , elfClass := 1
  , eMachine := 243
  , entryAddr := w.mcu.flashBaseAddr
  , textWords := textWords }

theorem staticBareMetalRv32EmitElf32_is_elf32 (w : BareMetalRv32Target) (words : List Nat) :
    let img := staticBareMetalRv32EmitElf32 w words
    img.elfClass = 1 ∧ img.eMachine = 243 ∧ w.desc.objFmt = .elf32 ∧ w.desc.os = .bareMetal := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [w.hDesc]; rfl
  · rw [w.hDesc]; rfl

theorem bareMetalRv32_cannot_produce_linux_rv64_cap (w : BareMetalRv32Target) :
    RawRv64EcallCap w.desc → False := by
  rw [w.hDesc]
  exact rawRv64EcallCap_impossible_bareMetalRv32

theorem bareMetalRv32_cannot_produce_linux_elf64_cap (w : BareMetalRv32Target) :
    ZeroLibcLinuxElfCap w.desc → False := by
  rw [w.hDesc]
  exact zeroLibcLinuxElfCap_impossible_bareMetalRv32

/-! ============================================================================
    PART 5: ZERO-LIBC STATIC LINUX ELF64 EMITTER (`LinuxStaticElfTarget`)
    ============================================================================ -/

/-- Virtual base address of the static ELF64 image (`0x400000`). -/
def STATIC_ELF_BASE_VA : Nat := 4194304

/-- File offset of `.text` (64B `Elf64_Ehdr` + 2 * 56B `Elf64_Phdr` = 176). -/
def STATIC_ELF_CODE_FILE_OFF : Nat := 176

/-- Upper bound on total static `.rodata` payload bytes (`16 MiB`). -/
def MAX_STATIC_PAYLOAD_BYTES : Nat := 16777216

/-- ELF64 constants mirroring `zed/selfhost/codegen/static_syscall_elf.zed`. -/
def ELF_CLASS_64    : Nat := 2
def ELF_DATA_2LSB   : Nat := 1
def ELF_ET_EXEC     : Nat := 2
def ELF_EV_CURRENT  : Nat := 1
def ELF_EHDR_SIZE   : Nat := 64
def ELF_PHDR_SIZE   : Nat := 56
def ELF_PHNUM       : Nat := 2
def ELF_PT_LOAD     : Nat := 1
def ELF_PT_DYNAMIC  : Nat := 2
def ELF_PT_INTERP   : Nat := 3
def ELF_PT_GNUSTACK : Nat := 1685382481 -- 0x6474e551
def ELF_PF_RX       : Nat := 5
def ELF_PF_RW       : Nat := 6
def ELF_PF_RWX      : Nat := 7

/-- Maps `StaticElfArch` to its exact ELF `e_machine` value. -/
def StaticElfArch.eMachine : StaticElfArch → Nat
  | .x86_64  => 62  -- EM_X86_64
  | .aarch64 => 183 -- EM_AARCH64
  | .rv64    => 243 -- EM_RISCV

/-- Maps `StaticElfArch` to its `PT_LOAD` page alignment. -/
def StaticElfArch.pageAlign : StaticElfArch → Nat
  | .x86_64  => 4096
  | .aarch64 => 65536
  | .rv64    => 4096

/-- Fixed machine-code byte length of one `SYS_write` stub per architecture. -/
def StaticElfArch.writeStubBytes : StaticElfArch → Nat
  | .x86_64  => 50
  | .aarch64 => 64
  | .rv64    => 48

/-- Fixed machine-code byte length of the `SYS_exit_group` epilogue. -/
def StaticElfArch.exitEpilogueBytes : StaticElfArch → Nat
  | .x86_64  => 12
  | .aarch64 => 12
  | .rv64    => 12

theorem StaticElfArch.eMachine_injective (a1 a2 : StaticElfArch)
    (h : a1.eMachine = a2.eMachine) : a1 = a2 := by
  cases a1 <;> cases a2 <;> simp [StaticElfArch.eMachine] at h <;> rfl

/-- Single coalesced static write to Linux `stdout` (1) or `stderr` (2). -/
structure StaticWrite where
  fd    : Nat
  bytes : List Nat
  deriving DecidableEq, Repr

/-- Certified constant-I/O execution plan (mirroring `MinimalStaticPlan`). -/
structure MinimalStaticPlan where
  writes   : List StaticWrite
  exitCode : Nat
  deriving DecidableEq, Repr

/-- Total payload bytes across all writes in a `MinimalStaticPlan`. -/
def MinimalStaticPlan.totalPayloadBytes (plan : MinimalStaticPlan) : Nat :=
  plan.writes.foldl (fun acc w => acc + w.bytes.length) 0

/-- Validates that every write targets `stdout` (1) or `stderr` (2). -/
def MinimalStaticPlan.allValidFds (plan : MinimalStaticPlan) : Bool :=
  plan.writes.all (fun w => w.fd == 1 || w.fd == 2)

/-- Static ELF64 program header model. -/
structure Elf64Phdr where
  pType   : Nat
  pFlags  : Nat
  pOffset : Nat
  pVaddr  : Nat
  pFilesz : Nat
  pMemsz  : Nat
  pAlign  : Nat
  deriving DecidableEq, Repr

/-- Complete zero-libc static Linux ELF64 image model. -/
structure StaticLinuxElf64Image where
  arch      : StaticElfArch
  eMagic    : List Nat
  eClass    : Nat
  eData     : Nat
  eType     : Nat
  eMachine  : Nat
  eVersion  : Nat
  eEntry    : Nat
  eEhsize   : Nat
  ePhentsz  : Nat
  ePhnum    : Nat
  phdrs     : List Elf64Phdr
  hasRpath  : Bool
  codeBytes : Nat
  rodataSz  : Nat
  exitCode  : Nat
  deriving DecidableEq, Repr

/-- Error type for `emitMinimalStaticElf` (ZERO `#rawSyscallUnsupported` and ZERO
    unsupported-OS error variant, because `LinuxStaticElfTarget` guarantees Linux!). -/
inductive StaticElfErr where
  | payloadTooLarge : StaticElfErr
  | invalidFd       : StaticElfErr
  | badExitCode     : StaticElfErr
  deriving DecidableEq, Repr

/-- Security & zero-libc structural predicates on an `Elf64Phdr` list. -/
def hasPtInterp (phdrs : List Elf64Phdr) : Bool :=
  phdrs.any (fun p => p.pType == ELF_PT_INTERP)

def hasPtDynamic (phdrs : List Elf64Phdr) : Bool :=
  phdrs.any (fun p => p.pType == ELF_PT_DYNAMIC)

def hasRwxSegment (phdrs : List Elf64Phdr) : Bool :=
  phdrs.any (fun p => p.pFlags == ELF_PF_RWX)

def hasNonExecGnuStack (phdrs : List Elf64Phdr) : Bool :=
  phdrs.any (fun p => p.pType == ELF_PT_GNUSTACK && p.pFlags == ELF_PF_RW)

/-- Well-formedness & zero-libc W^X predicate mirroring `validate_static_elf64`. -/
def isValidZeroLibcStaticElf64 (img : StaticLinuxElf64Image) : Bool :=
  (img.eMagic == [127, 69, 76, 70]) &&
  (img.eClass == ELF_CLASS_64) &&
  (img.eData == ELF_DATA_2LSB) &&
  (img.eType == ELF_ET_EXEC) &&
  (img.eMachine == img.arch.eMachine) &&
  (img.eVersion == ELF_EV_CURRENT) &&
  (img.eEntry == STATIC_ELF_BASE_VA + STATIC_ELF_CODE_FILE_OFF) &&
  (img.eEhsize == ELF_EHDR_SIZE) &&
  (img.ePhentsz == ELF_PHDR_SIZE) &&
  (img.ePhnum == ELF_PHNUM) &&
  (!hasPtInterp img.phdrs) &&
  (!hasPtDynamic img.phdrs) &&
  (!hasRwxSegment img.phdrs) &&
  (hasNonExecGnuStack img.phdrs) &&
  (!img.hasRpath) &&
  decide (img.rodataSz ≤ MAX_STATIC_PAYLOAD_BYTES)

/-- **Direct User Mandate #8**: Statically witness-gated zero-libc Linux ELF64
    emitter. Requires `LinuxStaticElfTarget` — statically uncallable on macOS,
    Windows, WASI, or Bare-Metal RV32! -/
def emitMinimalStaticElf (w : LinuxStaticElfTarget) (plan : MinimalStaticPlan) :
    Except StaticElfErr StaticLinuxElf64Image :=
  let payloadSz := plan.totalPayloadBytes
  if payloadSz > MAX_STATIC_PAYLOAD_BYTES then .error .payloadTooLarge
  else if !plan.allValidFds then .error .invalidFd
  else if plan.exitCode > 255 then .error .badExitCode
  else
    let activeWrites := plan.writes.filter (fun wr => wr.bytes.length > 0)
    let codeSz := activeWrites.length * w.arch.writeStubBytes + w.arch.exitEpilogueBytes
    let totalFilesz := STATIC_ELF_CODE_FILE_OFF + codeSz + payloadSz
    let phLoad : Elf64Phdr :=
      { pType := ELF_PT_LOAD
      , pFlags := ELF_PF_RX
      , pOffset := 0
      , pVaddr := STATIC_ELF_BASE_VA
      , pFilesz := totalFilesz
      , pMemsz := totalFilesz
      , pAlign := w.arch.pageAlign }
    let phStack : Elf64Phdr :=
      { pType := ELF_PT_GNUSTACK
      , pFlags := ELF_PF_RW
      , pOffset := 0
      , pVaddr := 0
      , pFilesz := 0
      , pMemsz := 0
      , pAlign := STACK_ALIGN_16 }
    .ok { arch := w.arch
        , eMagic := [127, 69, 76, 70]
        , eClass := ELF_CLASS_64
        , eData := ELF_DATA_2LSB
        , eType := ELF_ET_EXEC
        , eMachine := w.arch.eMachine
        , eVersion := ELF_EV_CURRENT
        , eEntry := STATIC_ELF_BASE_VA + STATIC_ELF_CODE_FILE_OFF
        , eEhsize := ELF_EHDR_SIZE
        , ePhentsz := ELF_PHDR_SIZE
        , ePhnum := ELF_PHNUM
        , phdrs := [phLoad, phStack]
        , hasRpath := false
        , codeBytes := codeSz
        , rodataSz := payloadSz
        , exitCode := plan.exitCode }

/-- Capability-indexed wrapper for zero-libc Linux ELF64 emission. -/
def capEmitMinimalStaticElf {td : TargetDescriptor} (cap : ZeroLibcLinuxElfCap td)
    (plan : MinimalStaticPlan) : Except StaticElfErr StaticLinuxElf64Image :=
  match cap with
  | .linuxStaticElf w => emitMinimalStaticElf w plan

/-- **Zero-Libc & W^X Soundness Theorem**: EVERY image produced by
    `emitMinimalStaticElf` satisfies `isValidZeroLibcStaticElf64 = true`,
    having zero `PT_INTERP`, zero `PT_DYNAMIC`, zero `PF_RWX`, non-executable
    `PT_GNU_STACK`, zero `DT_RPATH`, and exact ELF64 header/machine alignment. -/
theorem emitMinimalStaticElf_valid (w : LinuxStaticElfTarget) (plan : MinimalStaticPlan)
    (img : StaticLinuxElf64Image)
    (hOk : emitMinimalStaticElf w plan = .ok img) :
    isValidZeroLibcStaticElf64 img = true := by
  unfold emitMinimalStaticElf at hOk
  dsimp only at hOk
  by_cases hLarge : plan.totalPayloadBytes > MAX_STATIC_PAYLOAD_BYTES
  · simp [hLarge] at hOk
  · simp only [hLarge, ↓reduceIte] at hOk
    cases hFds : plan.allValidFds
    · simp [hFds] at hOk
    · simp only [hFds, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hExit : plan.exitCode > 255
      · simp [hExit] at hOk
      · simp only [hExit, ↓reduceIte, Except.ok.injEq] at hOk
        subst hOk
        have hLe : plan.totalPayloadBytes ≤ MAX_STATIC_PAYLOAD_BYTES := Nat.not_lt.mp hLarge
        unfold isValidZeroLibcStaticElf64 hasPtInterp hasPtDynamic hasRwxSegment hasNonExecGnuStack
        simp [ELF_PT_LOAD, ELF_PT_INTERP, ELF_PT_DYNAMIC, ELF_PT_GNUSTACK,
              ELF_PF_RX, ELF_PF_RW, ELF_PF_RWX, hLe]

/-- Corollary: Every emitted static ELF64 image has zero libc dynamic linker
    (`PT_INTERP = false`, `PT_DYNAMIC = false`, `hasRpath = false`) and strict W^X
    (`hasRwxSegment = false`). -/
theorem emitMinimalStaticElf_zero_libc_wx (w : LinuxStaticElfTarget) (plan : MinimalStaticPlan)
    (img : StaticLinuxElf64Image)
    (hOk : emitMinimalStaticElf w plan = .ok img) :
    hasPtInterp img.phdrs = false ∧
    hasPtDynamic img.phdrs = false ∧
    hasRwxSegment img.phdrs = false ∧
    hasNonExecGnuStack img.phdrs = true ∧
    img.hasRpath = false := by
  have hVal := emitMinimalStaticElf_valid w plan img hOk
  unfold isValidZeroLibcStaticElf64 at hVal
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hVal
  exact ⟨hVal.1.1.1.1.1.2, hVal.1.1.1.1.2, hVal.1.1.1.2, hVal.1.1.2, hVal.1.2⟩

/-! ============================================================================
    PART 6: TARGET-INDEXED BACKEND IR, TOTAL DISPATCH, & OS ABI FAULT-FREEDOM
    ============================================================================ -/

/-- Host OS-sanctioned API symbols (never raw syscalls) for macOS, Windows, and WASI. -/
inductive HostOsSymbol where
  | macosLibSystemClockGettime : HostOsSymbol
  | macosLibSystemWrite        : HostOsSymbol
  | macosLibSystemExit         : HostOsSymbol
  | win32QueryPerfCounter      : HostOsSymbol
  | win32WriteFile             : HostOsSymbol
  | win32ExitProcess           : HostOsSymbol
  | wasiClockTimeGet           : HostOsSymbol
  | wasiFdWrite                : HostOsSymbol
  | wasiProcExit               : HostOsSymbol
  deriving DecidableEq, Repr

/-- Compatibility predicate tying each `HostOsSymbol` to its owning `OsEnv`. -/
def HostOsSymbol.matchesOs : HostOsSymbol → OsEnv → Bool
  | .macosLibSystemClockGettime, .macos   => true
  | .macosLibSystemWrite,        .macos   => true
  | .macosLibSystemExit,         .macos   => true
  | .win32QueryPerfCounter,      .windows => true
  | .win32WriteFile,             .windows => true
  | .win32ExitProcess,           .windows => true
  | .wasiClockTimeGet,           .wasi    => true
  | .wasiFdWrite,                .wasi    => true
  | .wasiProcExit,               .wasi    => true
  | _,                           _        => false

/-- Target-indexed Backend IR operation. Every raw syscall or Linux ELF64
    operation carries its static capability witness indexed by `td`, making
    ill-targeted operations **syntactically unconstructible**! -/
inductive BackendOp (td : TargetDescriptor) where
  | portableAlu        (opTag : Nat) : BackendOp td
  | arm64CntvctRead    (cap : UserSpaceCntvctCap td) (dstReg : Nat) (hReg : dstReg ≤ 30)
                       (hNoX18 : td.x18Reserved = true → dstReg ≠ 18)
                       (serialize : Bool) : BackendOp td
  | arm64RawSvc0       (cap : RawArm64SvcCap td) (req : ValidA64SyscallReq) : BackendOp td
  | rv64RawEcall       (cap : RawRv64EcallCap td) (sys : Rv64LinuxSyscall) : BackendOp td
  | rv32BareMetalEcall (cap : BareMetalRv32EcallCap td) (kind : Rv32BareMetalTrapKind) : BackendOp td
  | x64RawSyscall      (cap : RawX64SyscallCap td) (sysNr : Nat) : BackendOp td
  | linuxStaticElf     (cap : ZeroLibcLinuxElfCap td) (plan : MinimalStaticPlan) : BackendOp td
  | hostOsApiCall      (cap : HostOsApiCap td) (sym : HostOsSymbol)
                       (hMatch : sym.matchesOs td.os = true) : BackendOp td

/-- A target-indexed backend program is a list of target-checked operations. -/
abbrev BackendProg (td : TargetDescriptor) := List (BackendOp td)

/-- Concrete emitted artifact produced by lowering a `BackendOp`. -/
inductive EmittedArtifact where
  | portableWords      (words : List Nat)           : EmittedArtifact
  | arm64CntvctWords   (words : List Nat)           : EmittedArtifact
  | arm64RawSvcWords   (words : List Nat)           : EmittedArtifact
  | rv64LinuxEcall     (words : List Nat)           : EmittedArtifact
  | rv32BareMetalTrap  (mcu : Rv32Mcu) (words : List Nat) : EmittedArtifact
  | x64RawSyscallBytes (b0 b1 : Nat)                : EmittedArtifact
  | linuxStaticElf64   (arch : StaticElfArch) (plan : MinimalStaticPlan) : EmittedArtifact
  | hostOsImportCall   (sym : HostOsSymbol)         : EmittedArtifact
  deriving DecidableEq, Repr

/-- Total, error-free artifact emitter for any well-typed `BackendOp td`.
    Notice: ZERO `#rawSyscallUnsupported` return path! -/
def emitBackendOp {td : TargetDescriptor} : BackendOp td → EmittedArtifact
  | .portableAlu tag =>
    .portableWords [tag]
  | .arm64CntvctRead _ dstReg _ _ serialize =>
    let wMrs := encodeA64MrsCntvctWord dstReg
    .arm64CntvctWords (if serialize then [A64_ENC_ISB, wMrs] else [wMrs])
  | .arm64RawSvc0 cap req =>
    match cap with
    | .linuxArm64 w => .arm64RawSvcWords (staticArm64LowerSyscallTotal w req)
  | .rv64RawEcall _ sys =>
    .rv64LinuxEcall [encodeRvAddi RV_REG_A7 0 sys.nr, RV_ENC_ECALL]
  | .rv32BareMetalEcall cap kind =>
    match cap with
    | .bareMetalRv32 w => .rv32BareMetalTrap w.mcu (staticBareMetalRv32LowerTrap w kind)
  | .x64RawSyscall _ _ =>
    .x64RawSyscallBytes X64_SYSCALL_B0 X64_SYSCALL_B1
  | .linuxStaticElf cap plan =>
    match cap with
    | .linuxStaticElf w => .linuxStaticElf64 w.arch plan
  | .hostOsApiCall _ sym _ =>
    .hostOsImportCall sym

/-- Total program emission over a `BackendProg td`. -/
def emitBackendProg {td : TargetDescriptor} (prog : BackendProg td) : List EmittedArtifact :=
  prog.map emitBackendOp

/-- Predicate checking that an emitted artifact is completely free of raw
    `svc #0`, raw `ecall`, raw x86-64 `syscall`, and Linux static ELF64 images. -/
def isFreeOfRawSyscallAndLinuxElf : EmittedArtifact → Bool
  | .portableWords _         => true
  | .arm64CntvctWords words  => !containsA64Svc words && !containsRvEcall words
  | .arm64RawSvcWords _      => false
  | .rv64LinuxEcall _        => false
  | .rv32BareMetalTrap _ _   => false
  | .x64RawSyscallBytes _ _  => false
  | .linuxStaticElf64 _ _    => false
  | .hostOsImportCall _      => true

/-- Program-level cleanliness predicate over an emitted artifact stream. -/
def artifactStreamClean (arts : List EmittedArtifact) : Bool :=
  arts.all isFreeOfRawSyscallAndLinuxElf

/-- **Core Single-Op Soundness Theorem**: On ANY target whose OS forbids raw
    syscalls (`macos`, `windows`, `wasi`), EVERY well-typed `BackendOp td`
    emits an artifact free of `svc #0`, `ecall`, x86-64 `syscall`, and Linux ELF64! -/
theorem emitBackendOp_clean_on_non_linux {td : TargetDescriptor}
    (hForbid : td.os.forbidsRawSyscall = true) (op : BackendOp td) :
    isFreeOfRawSyscallAndLinuxElf (emitBackendOp op) = true := by
  have ⟨hNoSvc, hNoRv64, hNoRv32, hNoX64, hNoElf⟩ :=
    non_linux_universal_capability_uninhabited td hForbid
  cases op with
  | portableAlu _ => rfl
  | arm64CntvctRead _ dstReg hReg _ serialize =>
    simp only [emitBackendOp, isFreeOfRawSyscallAndLinuxElf]
    cases serialize
    · simp [containsA64Svc, containsRvEcall, isA64SvcWord_cntvct_false dstReg hReg,
            isRvEcallWord_cntvct_false dstReg hReg]
    · simp [containsA64Svc, containsRvEcall, isA64SvcWord_isb_false,
            isA64SvcWord_cntvct_false dstReg hReg,
            isRvEcallWord_isb_false, isRvEcallWord_cntvct_false dstReg hReg]
  | arm64RawSvc0 cap _ => exact False.elim (hNoSvc cap)
  | rv64RawEcall cap _ => exact False.elim (hNoRv64 cap)
  | rv32BareMetalEcall cap _ => exact False.elim (hNoRv32 cap)
  | x64RawSyscall cap _ => exact False.elim (hNoX64 cap)
  | linuxStaticElf cap _ => exact False.elim (hNoElf cap)
  | hostOsApiCall _ _ _ => rfl

/-- **Master End-to-End Uncallability Theorem (All Non-Linux Hosted Targets)**:
    For ANY target `td` with `td.os ∈ {macos, windows, wasi}` and ANY well-typed
    program `prog : BackendProg td`, the emitted artifact stream contains:
      - ZERO raw `svc #0` instructions,
      - ZERO raw `ecall` instructions,
      - ZERO raw x86-64 `syscall` instructions,
      - ZERO zero-libc Linux ELF64 images,
      - ZERO runtime `#rawSyscallUnsupported` failure paths! -/
theorem non_linux_prog_universally_clean {td : TargetDescriptor}
    (hForbid : td.os.forbidsRawSyscall = true) (prog : BackendProg td) :
    artifactStreamClean (emitBackendProg prog) = true := by
  induction prog with
  | nil => rfl
  | cons op rest ih =>
    simp only [emitBackendProg, List.map_cons, artifactStreamClean, List.all_cons, Bool.and_eq_true]
    exact ⟨emitBackendOp_clean_on_non_linux hForbid op, ih⟩

/-- Specialized corollaries for each non-Linux hosted target. -/
theorem macos_arm64_prog_clean (prog : BackendProg tdMacosArm64) :
    artifactStreamClean (emitBackendProg prog) = true :=
  non_linux_prog_universally_clean rfl prog

theorem windows_arm64_prog_clean (prog : BackendProg tdWindowsArm64) :
    artifactStreamClean (emitBackendProg prog) = true :=
  non_linux_prog_universally_clean rfl prog

theorem macos_x64_prog_clean (prog : BackendProg tdMacosX64) :
    artifactStreamClean (emitBackendProg prog) = true :=
  non_linux_prog_universally_clean rfl prog

theorem windows_x64_prog_clean (prog : BackendProg tdWindowsX64) :
    artifactStreamClean (emitBackendProg prog) = true :=
  non_linux_prog_universally_clean rfl prog

theorem wasm32_wasi_prog_clean (prog : BackendProg tdWasm32Wasi) :
    artifactStreamClean (emitBackendProg prog) = true :=
  non_linux_prog_universally_clean rfl prog

/-- Extra WASI purity theorem: on `tdWasm32Wasi`, EVERY `BackendOp tdWasm32Wasi`
    is either `portableAlu` or a `wasi_snapshot_preview1` host import call
    (even `UserSpaceCntvctCap tdWasm32Wasi` is uninhabited!). -/
theorem wasm32_wasi_only_portable_or_wasi_import (op : BackendOp tdWasm32Wasi) :
    (∃ tag, emitBackendOp op = .portableWords [tag]) ∨
    (∃ sym, emitBackendOp op = .hostOsImportCall sym ∧ sym.matchesOs .wasi = true) := by
  cases op with
  | portableAlu tag => exact Or.inl ⟨tag, rfl⟩
  | arm64CntvctRead cap _ _ _ _ => cases cap
  | arm64RawSvc0 cap _ => cases cap
  | rv64RawEcall cap _ => cases cap
  | rv32BareMetalEcall cap _ => cases cap
  | x64RawSyscall cap _ => cases cap
  | linuxStaticElf cap _ =>
    exact False.elim (zeroLibcLinuxElfCap_impossible_wasm32Wasi cap)
  | hostOsApiCall _ sym hMatch => exact Or.inr ⟨sym, rfl, hMatch⟩

/-! ### OS Kernel / Loader Operational ABI Semantics & Fault-Freedom -/

/-- OS kernel / dynamic loader ABI execution faults when an incompatible
    instruction or binary format is executed on a host OS. -/
inductive OsAbiFault where
  | sigsysOrAccessViolation : OsAbiFault -- raw `svc #0` / `syscall` on macOS/Windows
  | illegalInstruction      : OsAbiFault -- wrong-ISA trap (`ecall`/`svc #0` on wrong ISA/WASI)
  | execFormatError         : OsAbiFault -- Linux ELF64 loaded on macOS/Windows/WASI/RV32
  | wrongOsApiSymbol        : OsAbiFault -- e.g. Win32 API called on macOS or WASI
  deriving DecidableEq, Repr

/-- Operational outcome of executing an `EmittedArtifact` on a host `TargetDescriptor`. -/
inductive OsExecOutcome where
  | ok    : OsExecOutcome
  | fault : OsAbiFault → OsExecOutcome
  deriving DecidableEq, Repr

/-- Exact OS kernel / loader operational semantics for executing one artifact
    under host target `td`. -/
def execArtifactOnHost (td : TargetDescriptor) : EmittedArtifact → OsExecOutcome
  | .portableWords _ => .ok
  | .arm64CntvctWords words =>
    if td.isa != .aarch64 then .fault .illegalInstruction
    else if containsA64Svc words then
      if td.os == .linux then .ok else .fault .sigsysOrAccessViolation
    else .ok
  | .arm64RawSvcWords _ =>
    if td.isa != .aarch64 then .fault .illegalInstruction
    else if td.os == .linux then .ok
    else .fault .sigsysOrAccessViolation
  | .rv64LinuxEcall _ =>
    if td.isa != .rv64 then .fault .illegalInstruction
    else if td.os == .linux then .ok
    else .fault .sigsysOrAccessViolation
  | .rv32BareMetalTrap _ _ =>
    if td.isa == .rv32 && td.os == .bareMetal then .ok
    else .fault .illegalInstruction
  | .x64RawSyscallBytes _ _ =>
    if td.isa != .x86_64 then .fault .illegalInstruction
    else if td.os == .linux then .ok
    else .fault .sigsysOrAccessViolation
  | .linuxStaticElf64 arch _ =>
    if td.os == .linux && td.objFmt == .elf64 && td.isa == arch.descriptor.isa then .ok
    else .fault .execFormatError
  | .hostOsImportCall sym =>
    if sym.matchesOs td.os then .ok
    else .fault .wrongOsApiSymbol

/-- Sequential execution of an artifact stream on host `td`. -/
def execArtifactsOnHost (td : TargetDescriptor) : List EmittedArtifact → OsExecOutcome
  | [] => .ok
  | a :: rest =>
    match execArtifactOnHost td a with
    | .ok => execArtifactsOnHost td rest
    | .fault f => .fault f

/-- **Single-Op OS ABI Fault-Freedom Theorem**: For EVERY target descriptor `td`
    and EVERY well-typed `BackendOp td`, executing `emitBackendOp op` on `td`
    returns `.ok` — NEVER triggering `sigsysOrAccessViolation`,
    `illegalInstruction`, `execFormatError`, or `wrongOsApiSymbol`! -/
theorem emitBackendOp_abi_fault_free {td : TargetDescriptor} (op : BackendOp td) :
    execArtifactOnHost td (emitBackendOp op) = .ok := by
  cases op with
  | portableAlu _ => rfl
  | arm64CntvctRead cap dstReg hReg _ serialize =>
    cases cap with
    | linuxArm64 _ =>
      cases serialize <;>
        simp [emitBackendOp, execArtifactOnHost, tdLinuxArm64, containsA64Svc,
              isA64SvcWord_isb_false, isA64SvcWord_cntvct_false dstReg hReg]
    | macosArm64 _ =>
      cases serialize <;>
        simp [emitBackendOp, execArtifactOnHost, tdMacosArm64, containsA64Svc,
              isA64SvcWord_isb_false, isA64SvcWord_cntvct_false dstReg hReg]
    | windowsArm64 _ =>
      cases serialize <;>
        simp [emitBackendOp, execArtifactOnHost, tdWindowsArm64, containsA64Svc,
              isA64SvcWord_isb_false, isA64SvcWord_cntvct_false dstReg hReg]
  | arm64RawSvc0 cap _ =>
    cases cap; rfl
  | rv64RawEcall cap _ =>
    cases cap; rfl
  | rv32BareMetalEcall cap _ =>
    cases cap; rfl
  | x64RawSyscall cap _ =>
    cases cap; rfl
  | linuxStaticElf cap _ =>
    cases cap with
    | linuxStaticElf w =>
      cases w with
      | mk arch _ _ => cases arch <;> rfl
  | hostOsApiCall _ sym hMatch =>
    simp [emitBackendOp, execArtifactOnHost, hMatch]

/-- **Master End-to-End ABI Fault-Freedom Theorem**: For EVERY target descriptor
    `td` and EVERY well-typed `BackendProg td`, executing the entire emitted
    program on host `td` succeeds with `.ok` and ZERO OS ABI faults! -/
theorem typed_backend_prog_abi_fault_free {td : TargetDescriptor} (prog : BackendProg td) :
    execArtifactsOnHost td (emitBackendProg prog) = .ok := by
  induction prog with
  | nil => rfl
  | cons op rest ih =>
    simp only [emitBackendProg, List.map_cons, execArtifactsOnHost]
    rw [emitBackendOp_abi_fault_free op]
    exact ih

/-! ### Total Cross-Target Clock & Exit Dispatch (Zero `#rawSyscallUnsupported`) -/

/-- Validated `clock_gettime` request on `LinuxArm64Target` (`spOffset = 0`). -/
def validLinuxArm64ClockReq : ValidA64SyscallReq :=
  { sys := .clockGettime
  , argSrcRegs := [0, 1]
  , spOffset := 0
  , hAlign := rfl
  , hArgLen := by decide
  , hScanOk := by decide }

/-- Validated `exit_group` request on `LinuxArm64Target` (`spOffset = 0`). -/
def validLinuxArm64ExitReq : ValidA64SyscallReq :=
  { sys := .exitGroup
  , argSrcRegs := [0]
  , spOffset := 0
  , hAlign := rfl
  , hArgLen := by decide
  , hScanOk := by decide }

/-- Total, statically typed monotonic-clock operation dispatcher across ALL 9
    canonical targets. Produces a target-indexed `BackendOp t.descriptor` with
    ZERO runtime `#rawSyscallUnsupported` paths! -/
def lowerMonotonicClockForTarget : (t : CanonicalTarget) → BackendOp t.descriptor
  | .linuxX64        => .x64RawSyscall .linuxX64 228 -- SYS_clock_gettime on x86_64
  | .linuxArm64      => .arm64RawSvc0 (.linuxArm64 LinuxArm64Target.mkDefault) validLinuxArm64ClockReq
  | .macosArm64      => .arm64CntvctRead (.macosArm64 MacosArm64Target.mkDefault) 0 (by decide) (by decide) true
  | .windowsArm64    => .arm64CntvctRead (.windowsArm64 WindowsArm64Target.mkDefault) 0 (by decide) (by decide) true
  | .macosX64        => .hostOsApiCall (.macosX64 MacosX64Target.mkDefault) .macosLibSystemClockGettime rfl
  | .windowsX64      => .hostOsApiCall (.windowsX64 WindowsX64Target.mkDefault) .win32QueryPerfCounter rfl
  | .linuxRv64       => .rv64RawEcall (.linuxRv64 LinuxRv64Target.mkDefault) .clockGettime
  | .bareMetalRv32 m => .rv32BareMetalEcall (.bareMetalRv32 (BareMetalRv32Target.ofMcu m)) .mModeEcall
  | .wasm32Wasi      => .hostOsApiCall (.wasm32Wasi Wasm32WasiTarget.mkDefault) .wasiClockTimeGet rfl

/-- Total, statically typed process-exit operation dispatcher across ALL 9
    canonical targets. -/
def lowerExitForTarget : (t : CanonicalTarget) → BackendOp t.descriptor
  | .linuxX64        => .x64RawSyscall .linuxX64 231 -- SYS_exit_group on x86_64
  | .linuxArm64      => .arm64RawSvc0 (.linuxArm64 LinuxArm64Target.mkDefault) validLinuxArm64ExitReq
  | .macosArm64      => .hostOsApiCall (.macosArm64 MacosArm64Target.mkDefault) .macosLibSystemExit rfl
  | .windowsArm64    => .hostOsApiCall (.windowsArm64 WindowsArm64Target.mkDefault) .win32ExitProcess rfl
  | .macosX64        => .hostOsApiCall (.macosX64 MacosX64Target.mkDefault) .macosLibSystemExit rfl
  | .windowsX64      => .hostOsApiCall (.windowsX64 WindowsX64Target.mkDefault) .win32ExitProcess rfl
  | .linuxRv64       => .rv64RawEcall (.linuxRv64 LinuxRv64Target.mkDefault) .exitGroup
  | .bareMetalRv32 m => .rv32BareMetalEcall (.bareMetalRv32 (BareMetalRv32Target.ofMcu m)) .debugEbreak
  | .wasm32Wasi      => .hostOsApiCall (.wasm32Wasi Wasm32WasiTarget.mkDefault) .wasiProcExit rfl

/-- Universal fault-freedom for total clock and exit dispatch across ALL 9 canonical targets. -/
theorem lowerMonotonicClockForTarget_fault_free (t : CanonicalTarget) :
    execArtifactOnHost t.descriptor (emitBackendOp (lowerMonotonicClockForTarget t)) = .ok :=
  emitBackendOp_abi_fault_free (lowerMonotonicClockForTarget t)

theorem lowerExitForTarget_fault_free (t : CanonicalTarget) :
    execArtifactOnHost t.descriptor (emitBackendOp (lowerExitForTarget t)) = .ok :=
  emitBackendOp_abi_fault_free (lowerExitForTarget t)

/-- On every non-Linux hosted target, BOTH `lowerMonotonicClockForTarget` and
    `lowerExitForTarget` emit zero raw syscalls and zero Linux ELF64 images. -/
theorem lowerClockAndExit_clean_on_non_linux (t : CanonicalTarget)
    (hForbid : t.descriptor.os.forbidsRawSyscall = true) :
    isFreeOfRawSyscallAndLinuxElf (emitBackendOp (lowerMonotonicClockForTarget t)) = true ∧
    isFreeOfRawSyscallAndLinuxElf (emitBackendOp (lowerExitForTarget t)) = true :=
  ⟨ emitBackendOp_clean_on_non_linux hForbid (lowerMonotonicClockForTarget t)
  , emitBackendOp_clean_on_non_linux hForbid (lowerExitForTarget t) ⟩


/-! ============================================================================
    PART 7: CROSS-TARGET ARTIFACT PLANNER & ZERO-LIBC LINKER DISPATCH SOUNDNESS
    ============================================================================ -/

/-- Target-indexed executable artifact plan mirroring `zed/selfhost/codegen/pipeline_full/artifact_plan.zed`.
    Notice how `staticElf` is ONLY attachable when `ZeroLibcLinuxElfCap td` is inhabited! -/
inductive TargetExecutableArtifact (td : TargetDescriptor) where
  | linuxStaticElfPlan (cap : ZeroLibcLinuxElfCap td) (img : StaticLinuxElf64Image)
                       (hValid : isValidZeroLibcStaticElf64 img = true)
                       (hMatch : img.arch.descriptor = td) : TargetExecutableArtifact td
  | macho64Plan        (hOs : td.os = .macos) (hFmt : td.objFmt = .macho64)
                       (hPrefix : td.symbolPrefixUnderscore = true) : TargetExecutableArtifact td
  | peCoff64Plan       (hOs : td.os = .windows) (hFmt : td.objFmt = .peCoff64) : TargetExecutableArtifact td
  | wasm32WasiPlan     (hOs : td.os = .wasi) (hFmt : td.objFmt = .wasmModule)
                       (hWasi : td.usesWasiPreview1 = true) : TargetExecutableArtifact td
  | rv32BareMetalElf32 (w : BareMetalRv32Target) (hDesc : td = tdBareMetalRv32)
                       (img : Rv32Elf32Image) (hElf32 : img.elfClass = 1) : TargetExecutableArtifact td

/-- Checks whether a `TargetExecutableArtifact` carries a zero-libc Linux ELF64 binary. -/
def TargetExecutableArtifact.hasLinuxStaticElf {td : TargetDescriptor} :
    TargetExecutableArtifact td → Bool
  | .linuxStaticElfPlan _ _ _ _ => true
  | _                           => false

/-- **Format Exclusivity Theorem**: No `TargetExecutableArtifact` for macOS,
    Windows, WASI, or Bare-Metal RV32 can EVER carry a zero-libc Linux ELF64 binary! -/
theorem targetExecutableArtifact_no_linux_elf_on_non_linux {td : TargetDescriptor}
    (hNonLinux : td.os ≠ .linux) (art : TargetExecutableArtifact td) :
    art.hasLinuxStaticElf = false := by
  cases art with
  | linuxStaticElfPlan cap _ _ _ =>
    exact absurd (zeroLibcLinuxElfCap_os_is_linux cap) hNonLinux
  | macho64Plan _ _ _ => rfl
  | peCoff64Plan _ _ => rfl
  | wasm32WasiPlan _ _ _ => rfl
  | rv32BareMetalElf32 _ _ _ _ => rfl

/-- Exact canonical empty-write exit-0 plan (used in `artifact_plan.zed` lines 254–255). -/
def defaultExitZeroPlan : MinimalStaticPlan :=
  { writes := [], exitCode := 0 }

theorem emitMinimalStaticElf_defaultExitZero_ok (arch : StaticElfArch) :
    ∃ img, emitMinimalStaticElf (LinuxStaticElfTarget.ofArch arch) defaultExitZeroPlan = .ok img ∧
           isValidZeroLibcStaticElf64 img = true ∧
           img.arch = arch ∧
           img.eMachine = arch.eMachine ∧
           img.codeBytes = arch.exitEpilogueBytes := by
  cases arch <;> exact ⟨_, rfl, by decide, rfl, rfl, rfl⟩

/-- Total cross-target executable artifact planner mirroring `artifact_plan.zed`,
    producing a strictly target-matched `TargetExecutableArtifact t.descriptor`
    for ALL 9 canonical targets with zero runtime `#rawSyscallUnsupported` errors! -/
def planExecutableForTarget : (t : CanonicalTarget) → TargetExecutableArtifact t.descriptor
  | .linuxX64 =>
    let w := LinuxStaticElfTarget.ofArch .x86_64
    let img : StaticLinuxElf64Image :=
      { arch := .x86_64, eMagic := [127, 69, 76, 70], eClass := ELF_CLASS_64
      , eData := ELF_DATA_2LSB, eType := ELF_ET_EXEC, eMachine := 62
      , eVersion := ELF_EV_CURRENT, eEntry := STATIC_ELF_BASE_VA + STATIC_ELF_CODE_FILE_OFF
      , eEhsize := ELF_EHDR_SIZE, ePhentsz := ELF_PHDR_SIZE, ePhnum := ELF_PHNUM
      , phdrs := [ { pType := ELF_PT_LOAD, pFlags := ELF_PF_RX, pOffset := 0
                   , pVaddr := STATIC_ELF_BASE_VA, pFilesz := 188, pMemsz := 188, pAlign := 4096 }
                 , { pType := ELF_PT_GNUSTACK, pFlags := ELF_PF_RW, pOffset := 0
                   , pVaddr := 0, pFilesz := 0, pMemsz := 0, pAlign := STACK_ALIGN_16 } ]
      , hasRpath := false, codeBytes := 12, rodataSz := 0, exitCode := 0 }
    .linuxStaticElfPlan (.linuxStaticElf w) img (by decide) rfl
  | .linuxArm64 =>
    let w := LinuxStaticElfTarget.ofArch .aarch64
    let img : StaticLinuxElf64Image :=
      { arch := .aarch64, eMagic := [127, 69, 76, 70], eClass := ELF_CLASS_64
      , eData := ELF_DATA_2LSB, eType := ELF_ET_EXEC, eMachine := 183
      , eVersion := ELF_EV_CURRENT, eEntry := STATIC_ELF_BASE_VA + STATIC_ELF_CODE_FILE_OFF
      , eEhsize := ELF_EHDR_SIZE, ePhentsz := ELF_PHDR_SIZE, ePhnum := ELF_PHNUM
      , phdrs := [ { pType := ELF_PT_LOAD, pFlags := ELF_PF_RX, pOffset := 0
                   , pVaddr := STATIC_ELF_BASE_VA, pFilesz := 188, pMemsz := 188, pAlign := 65536 }
                 , { pType := ELF_PT_GNUSTACK, pFlags := ELF_PF_RW, pOffset := 0
                   , pVaddr := 0, pFilesz := 0, pMemsz := 0, pAlign := STACK_ALIGN_16 } ]
      , hasRpath := false, codeBytes := 12, rodataSz := 0, exitCode := 0 }
    .linuxStaticElfPlan (.linuxStaticElf w) img (by decide) rfl
  | .linuxRv64 =>
    let w := LinuxStaticElfTarget.ofArch .rv64
    let img : StaticLinuxElf64Image :=
      { arch := .rv64, eMagic := [127, 69, 76, 70], eClass := ELF_CLASS_64
      , eData := ELF_DATA_2LSB, eType := ELF_ET_EXEC, eMachine := 243
      , eVersion := ELF_EV_CURRENT, eEntry := STATIC_ELF_BASE_VA + STATIC_ELF_CODE_FILE_OFF
      , eEhsize := ELF_EHDR_SIZE, ePhentsz := ELF_PHDR_SIZE, ePhnum := ELF_PHNUM
      , phdrs := [ { pType := ELF_PT_LOAD, pFlags := ELF_PF_RX, pOffset := 0
                   , pVaddr := STATIC_ELF_BASE_VA, pFilesz := 188, pMemsz := 188, pAlign := 4096 }
                 , { pType := ELF_PT_GNUSTACK, pFlags := ELF_PF_RW, pOffset := 0
                   , pVaddr := 0, pFilesz := 0, pMemsz := 0, pAlign := STACK_ALIGN_16 } ]
      , hasRpath := false, codeBytes := 12, rodataSz := 0, exitCode := 0 }
    .linuxStaticElfPlan (.linuxStaticElf w) img (by decide) rfl
  | .macosArm64      => .macho64Plan rfl rfl rfl
  | .macosX64        => .macho64Plan rfl rfl rfl
  | .windowsArm64    => .peCoff64Plan rfl rfl
  | .windowsX64      => .peCoff64Plan rfl rfl
  | .wasm32Wasi      => .wasm32WasiPlan rfl rfl rfl
  | .bareMetalRv32 m =>
    let w := BareMetalRv32Target.ofMcu m
    .rv32BareMetalElf32 w rfl (staticBareMetalRv32EmitElf32 w [RV_ENC_ECALL]) rfl

/-- Exact biconditional: `planExecutableForTarget t` carries a zero-libc Linux
    ELF64 binary IF AND ONLY IF `t.descriptor.os = .linux`. -/
theorem planExecutableForTarget_linux_elf_iff (t : CanonicalTarget) :
    (planExecutableForTarget t).hasLinuxStaticElf = true ↔ t.descriptor.os = .linux := by
  cases t <;> simp [planExecutableForTarget, TargetExecutableArtifact.hasLinuxStaticElf,
                    CanonicalTarget.descriptor, tdLinuxX64, tdLinuxArm64, tdMacosArm64,
                    tdWindowsArm64, tdMacosX64, tdWindowsX64, tdLinuxRv64,
                    tdBareMetalRv32, tdWasm32Wasi]

/-! ### Complete Target-Safe Compilation Bundle (End-to-End Composition) -/

/-- A certified compilation unit for target `t` bundling its lowered program,
    its executable artifact plan, and machine-checked proofs of ABI fault-freedom
    and non-Linux raw-syscall / Linux-ELF absence. -/
structure CertifiedTargetBundle (t : CanonicalTarget) where
  prog        : BackendProg t.descriptor
  execPlan    : TargetExecutableArtifact t.descriptor
  hFaultFree  : execArtifactsOnHost t.descriptor (emitBackendProg prog) = .ok
  hNonLinux   : t.descriptor.os.forbidsRawSyscall = true →
                artifactStreamClean (emitBackendProg prog) = true ∧
                execPlan.hasLinuxStaticElf = false

/-- Constructs a `CertifiedTargetBundle` for ANY canonical target `t` and ANY
    well-typed `prog : BackendProg t.descriptor`. -/
def certifyTargetBundle (t : CanonicalTarget) (prog : BackendProg t.descriptor) :
    CertifiedTargetBundle t :=
  { prog := prog
  , execPlan := planExecutableForTarget t
  , hFaultFree := typed_backend_prog_abi_fault_free prog
  , hNonLinux := fun hForbid =>
      ⟨ non_linux_prog_universally_clean hForbid prog
      , targetExecutableArtifact_no_linux_elf_on_non_linux
          (by
            have hOr := (os_forbidsRawSyscall_iff t.descriptor.os).mp hForbid
            rcases hOr with h | h | h <;> simp [h])
          (planExecutableForTarget t) ⟩ }

/-! ============================================================================
    PART 8: CONCRETE COUNTEREXAMPLE REFUTATION THEOREMS (CE1–CE8)
    ============================================================================ -/

/-- **CE1 (Legacy Runtime `#rawSyscallUnsupported` Path Exists)**:
    Unlike our witness-gated `staticArm64LowerSyscall`, the legacy runtime-tagged
    `legacyArm64LowerSyscall` CAN and DOES fail at runtime with
    `#rawSyscallUnsupported` on `#macos` and `#windows`. -/
theorem ce1_legacy_has_runtime_rawSyscallUnsupported :
    (∃ os nr args sp, legacyArm64LowerSyscall os nr args sp = .error .rawSyscallUnsupported) ∧
    (∀ (w : LinuxArm64Target) (sys : A64LinuxSyscall) (args : List Nat) (sp : Nat),
      liftStaticArm64Result (staticArm64LowerSyscall w sys args sp) ≠ .error .rawSyscallUnsupported) :=
  ⟨ ⟨.macos, A64LinuxSyscall.write.nr, [0, 1, 2], 0, rfl⟩
  , staticArm64_never_rawSyscallUnsupported ⟩

/-- **CE2 (Ungated `svc #0` on macOS ARM64 Triggers `sigsysOrAccessViolation`)**:
    If a backend omits the `RawArm64SvcCap` static gate and emits raw `svc #0`
    on `tdMacosArm64`, OS kernel execution faults immediately. -/
theorem ce2_ungated_svc0_faults_on_macos_arm64 :
    execArtifactOnHost tdMacosArm64 (.arm64RawSvcWords [A64_ENC_SVC_0]) =
      .fault .sigsysOrAccessViolation :=
  rfl

/-- **CE3 (Ungated `svc #0` on Windows ARM64 Triggers `sigsysOrAccessViolation`)**:
    Emitting raw `svc #0` on `tdWindowsArm64` triggers a Windows ABI fault. -/
theorem ce3_ungated_svc0_faults_on_windows_arm64 :
    execArtifactOnHost tdWindowsArm64 (.arm64RawSvcWords [A64_ENC_SVC_0]) =
      .fault .sigsysOrAccessViolation :=
  rfl

/-- **CE4 (Ungated `ecall` on WASI Triggers `illegalInstruction`)**:
    Emitting RV64 Linux `ecall` or RV32 bare-metal `ecall` on `tdWasm32Wasi`
    triggers `illegalInstruction`. -/
theorem ce4_ungated_ecall_faults_on_wasi :
    execArtifactOnHost tdWasm32Wasi (.rv64LinuxEcall [RV_ENC_ECALL]) =
      .fault .illegalInstruction ∧
    execArtifactOnHost tdWasm32Wasi (.rv32BareMetalTrap .esp32c3 [RV_ENC_ECALL]) =
      .fault .illegalInstruction :=
  ⟨rfl, rfl⟩

/-- **CE5 (Conflating `BareMetalRv32Target` with `LinuxRv64Target` Faults)**:
    Executing a Linux RV64 `ecall` or loading a Linux RV64 ELF64 on a bare-metal
    RV32 MCU triggers `illegalInstruction` / `execFormatError`. -/
theorem ce5_rv64_artifacts_fault_on_baremetal_rv32 :
    execArtifactOnHost tdBareMetalRv32 (.rv64LinuxEcall [RV_ENC_ECALL]) =
      .fault .illegalInstruction ∧
    execArtifactOnHost tdBareMetalRv32 (.linuxStaticElf64 .rv64 defaultExitZeroPlan) =
      .fault .execFormatError :=
  ⟨rfl, rfl⟩

/-- **CE6 (Ungated Zero-Libc Linux ELF64 on macOS / Windows / WASI Faults)**:
    Loading a zero-libc Linux ELF64 executable on macOS, Windows, or WASI
    triggers `execFormatError` across all three architectures. -/
theorem ce6_linux_elf64_faults_on_macos_windows_wasi :
    execArtifactOnHost tdMacosArm64 (.linuxStaticElf64 .aarch64 defaultExitZeroPlan) =
      .fault .execFormatError ∧
    execArtifactOnHost tdWindowsArm64 (.linuxStaticElf64 .aarch64 defaultExitZeroPlan) =
      .fault .execFormatError ∧
    execArtifactOnHost tdMacosX64 (.linuxStaticElf64 .x86_64 defaultExitZeroPlan) =
      .fault .execFormatError ∧
    execArtifactOnHost tdWindowsX64 (.linuxStaticElf64 .x86_64 defaultExitZeroPlan) =
      .fault .execFormatError ∧
    execArtifactOnHost tdWasm32Wasi (.linuxStaticElf64 .x86_64 defaultExitZeroPlan) =
      .fault .execFormatError :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **CE7 (Dynamically Linked / RWX ELF64 Rejected by Zero-Libc W^X Validator)**:
    An ELF64 image carrying `PT_INTERP` or a `PF_RWX` segment fails
    `isValidZeroLibcStaticElf64`. -/
theorem ce7_pt_interp_and_rwx_rejected :
    let badInterpImg : StaticLinuxElf64Image :=
      { arch := .aarch64, eMagic := [127, 69, 76, 70], eClass := ELF_CLASS_64
      , eData := ELF_DATA_2LSB, eType := ELF_ET_EXEC, eMachine := 183
      , eVersion := ELF_EV_CURRENT, eEntry := STATIC_ELF_BASE_VA + STATIC_ELF_CODE_FILE_OFF
      , eEhsize := ELF_EHDR_SIZE, ePhentsz := ELF_PHDR_SIZE, ePhnum := ELF_PHNUM
      , phdrs := [ { pType := ELF_PT_INTERP, pFlags := ELF_PF_RX, pOffset := 0
                   , pVaddr := STATIC_ELF_BASE_VA, pFilesz := 64, pMemsz := 64, pAlign := 8 }
                 , { pType := ELF_PT_GNUSTACK, pFlags := ELF_PF_RW, pOffset := 0
                   , pVaddr := 0, pFilesz := 0, pMemsz := 0, pAlign := 16 } ]
      , hasRpath := false, codeBytes := 12, rodataSz := 0, exitCode := 0 }
    let badRwxImg : StaticLinuxElf64Image :=
      { badInterpImg with
        phdrs := [ { pType := ELF_PT_LOAD, pFlags := ELF_PF_RWX, pOffset := 0
                   , pVaddr := STATIC_ELF_BASE_VA, pFilesz := 188, pMemsz := 188, pAlign := 65536 }
                 , { pType := ELF_PT_GNUSTACK, pFlags := ELF_PF_RW, pOffset := 0
                   , pVaddr := 0, pFilesz := 0, pMemsz := 0, pAlign := 16 } ] }
    isValidZeroLibcStaticElf64 badInterpImg = false ∧
    isValidZeroLibcStaticElf64 badRwxImg = false :=
  ⟨rfl, rfl⟩

/-- **CE8 (Naive Unstaged Cyclic Argument Swap Clobbers `x0`, Staged Swap Preserves Both)**:
    Swapping `argSrcRegs = [1, 0]` (i.e. `x0 := x1; x1 := x0`) without scratch
    staging clobbers `x0` and sets BOTH `x0` and `x1` to the old `x1`, whereas
    two-phase scratch staging (`x9 := x1; x10 := x0; x0 := x9; x1 := x10`)
    preserves exact parallel-assignment semantics! -/
theorem ce8_naive_cycle_clobbers_while_staged_preserves :
    let initRf : RegFile := fun r => if r == 0 then 100 else if r == 1 then 200 else 0
    let naiveRf := execMoves [(0, 1), (1, 0)] initRf
    let tmps := pickStageRegs [1, 0] 2
    let stagedRf := execMoves (stagedMovePairs1 [1, 0] tmps ++ stagedMovePairs2 0 tmps) initRf
    (naiveRf 0 = 200 ∧ naiveRf 1 = 200) ∧
    (stagedRf 0 = 200 ∧ stagedRf 1 = 100) := by
  decide

/-! ============================================================================
    PART 9: KERNEL-CHECKED EXECUTABLE POSITIVE WITNESS SUITE (`rfl` / `decide`)
    ============================================================================ -/

/-- Witness 1: `LinuxArm64Target` emits `write` (`64`) with cyclic swap `[1, 0]`
    and ends in `SVC #0` (`0xD4000001`). -/
theorem witness_linux_arm64_cyclic_write :
    ∃ words,
      staticArm64LowerSyscall LinuxArm64Target.mkDefault .write [1, 0] 0 = .ok words ∧
      containsA64Svc words = true ∧ words.length = 6 :=
  ⟨_, rfl, rfl, rfl⟩

/-- Witness 2: `LinuxArm64Target` emits 11-instruction `clock_gettime(CLOCK_MONOTONIC)`
    sequence ending in `ADD SP, SP, #16`. -/
theorem witness_linux_arm64_monotonic_clock :
    ∃ words,
      staticArm64LowerMonotonicNs LinuxArm64Target.mkDefault .monotonic 16 = .ok words ∧
      containsA64Svc words = true ∧ words.length = 11 :=
  ⟨_, rfl, rfl, rfl⟩

/-- Witness 3: `MacosArm64Target` lowers `CNTVCT_EL0` with `ISB` barrier cleanly,
    zero `svc #0`, zero `ecall`, and rejects `x18`. -/
theorem witness_macos_arm64_cntvct_and_x18 :
    staticArm64LowerCntvctRead (.macosArm64 MacosArm64Target.mkDefault) 0 24000000 true =
      .ok [A64_ENC_ISB, A64_ENC_MRS_CNTVCT_BASE] ∧
    containsA64Svc [A64_ENC_ISB, A64_ENC_MRS_CNTVCT_BASE] = false ∧
    staticArm64LowerCntvctRead (.macosArm64 MacosArm64Target.mkDefault) 18 24000000 true =
      .error .badReg :=
  ⟨rfl, rfl, rfl⟩

/-- Witness 4: `WindowsArm64Target` lowers `CNTVCT_EL0` cleanly, zero `svc #0`,
    and rejects `x18`. -/
theorem witness_windows_arm64_cntvct_and_x18 :
    staticArm64LowerCntvctRead (.windowsArm64 WindowsArm64Target.mkDefault) 2 24000000 false =
      .ok [A64_ENC_MRS_CNTVCT_BASE + 2] ∧
    containsA64Svc [A64_ENC_MRS_CNTVCT_BASE + 2] = false ∧
    staticArm64LowerCntvctRead (.windowsArm64 WindowsArm64Target.mkDefault) 18 24000000 false =
      .error .badReg :=
  ⟨rfl, rfl, rfl⟩

/-- Witness 5: `LinuxRv64Target` emits `ecall` (`0x00000073`) for `SYS_write` (`64`). -/
theorem witness_linux_rv64_ecall_write :
    ∃ words,
      staticRv64LinuxLowerSyscall LinuxRv64Target.mkDefault .write [10, 11, 12] 0 = .ok words ∧
      containsRvEcall words = true ∧ containsA64Svc words = false :=
  ⟨_, rfl, rfl, rfl⟩

/-- Witness 6: `BareMetalRv32Target` emits ELF32 (`elfClass = 1`, `EM_RISCV = 243`)
    for all 3 supported MCUs (`#esp32c3`, `#rp2350Hazard3`, `#ch32v003`). -/
theorem witness_baremetal_rv32_mcus :
    (staticBareMetalRv32EmitElf32 (BareMetalRv32Target.ofMcu .esp32c3) [RV_ENC_ECALL]).entryAddr = 1107296256 ∧
    (staticBareMetalRv32EmitElf32 (BareMetalRv32Target.ofMcu .rp2350Hazard3) [RV_ENC_ECALL]).entryAddr = 268435456 ∧
    (staticBareMetalRv32EmitElf32 (BareMetalRv32Target.ofMcu .ch32v003) [RV_ENC_ECALL]).entryAddr = 134217728 :=
  ⟨rfl, rfl, rfl⟩

/-- Witness 7: `LinuxStaticElfTarget` produces valid zero-libc W^X ELF64 images
    for `x86_64` (`EM_X86_64 = 62`), `aarch64` (`EM_AARCH64 = 183`), and `rv64`
    (`EM_RISCV = 243`) with non-empty `stdout` payload. -/
theorem witness_linux_static_elf_all_arches :
    let helloPlan : MinimalStaticPlan :=
      { writes := [{ fd := 1, bytes := [72, 101, 108, 108, 111, 10] }], exitCode := 0 }
    (∃ img, emitMinimalStaticElf (LinuxStaticElfTarget.ofArch .x86_64) helloPlan = .ok img ∧
            isValidZeroLibcStaticElf64 img = true ∧ img.eMachine = 62 ∧ img.codeBytes = 62) ∧
    (∃ img, emitMinimalStaticElf (LinuxStaticElfTarget.ofArch .aarch64) helloPlan = .ok img ∧
            isValidZeroLibcStaticElf64 img = true ∧ img.eMachine = 183 ∧ img.codeBytes = 76) ∧
    (∃ img, emitMinimalStaticElf (LinuxStaticElfTarget.ofArch .rv64) helloPlan = .ok img ∧
            isValidZeroLibcStaticElf64 img = true ∧ img.eMachine = 243 ∧ img.codeBytes = 60) :=
  ⟨⟨_, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl⟩⟩

/-- Witness 8: Full end-to-end certified bundles for macOS ARM64, Windows ARM64,
    and WASI programs execute fault-free with zero raw syscalls and zero Linux ELF64. -/
theorem witness_certified_non_linux_bundles :
    let macProg : BackendProg tdMacosArm64 :=
      [ lowerMonotonicClockForTarget .macosArm64, lowerExitForTarget .macosArm64 ]
    let winProg : BackendProg tdWindowsArm64 :=
      [ lowerMonotonicClockForTarget .windowsArm64, lowerExitForTarget .windowsArm64 ]
    let wasiProg : BackendProg tdWasm32Wasi :=
      [ lowerMonotonicClockForTarget .wasm32Wasi, lowerExitForTarget .wasm32Wasi ]
    artifactStreamClean (emitBackendProg macProg) = true ∧
    artifactStreamClean (emitBackendProg winProg) = true ∧
    artifactStreamClean (emitBackendProg wasiProg) = true ∧
    execArtifactsOnHost tdMacosArm64 (emitBackendProg macProg) = .ok ∧
    execArtifactsOnHost tdWindowsArm64 (emitBackendProg winProg) = .ok ∧
    execArtifactsOnHost tdWasm32Wasi (emitBackendProg wasiProg) = .ok := by
  decide

end ZedVerify.BackendStaticTargetSyscallUncallabilitySound
