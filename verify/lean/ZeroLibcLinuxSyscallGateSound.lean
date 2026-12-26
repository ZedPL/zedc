/-
  Wave w83 — Autonomous Zero-Trust Lean 4.36 Formal Soundness Proof (`w83_lean_12_zero_libc_syscalls`)
  Repository: ZedPL/zedc
  Module: verify/lean/ZeroLibcLinuxSyscallGateSound.lean

  Req #52: Compile-Time Target-Witness Static Gating of Linux/MCU Raw Syscalls.
  Formally proves that gating raw `syscall` (Linux x86_64, `0x0F05`), `svc #0` (Linux AArch64
  `0xD4000001` & MCU Cortex-M Thumb-2 `0xDF00`), and `ecall` (Linux RV64 & MCU RV32 `0x00000073`)
  bindings on compile-time target witness types makes cross-OS invalid syscalls statically
  uncallable (impossible to typecheck on macOS, Windows, WASI, or MMIO-only AVR8), eliminates
  runtime `#unsupportedOs` fallback paths, and guarantees fault-free operational execution.

  Zero external dependencies (pure Lean 4 `Init` only; zero `sorry`, `admit`, `axiom`,
  `unsafe`, `implemented_by`, `partial`, or `native_decide`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/ZeroLibcLinuxSyscallGateSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/ZeroLibcLinuxSyscallGateSound.lean
-/

namespace ZedVerify.ZeroLibcLinuxSyscallGateSound

/-! ## Section 1: Target Universe, OS/MCU Profiles, and Exact Raw Trap Encodings -/

/-- Processor instruction set architectures targeted by ZedC native and MCU backends. -/
inductive Isa where
  | x86_64
  | aarch64
  | rv64
  | rv32
  | cortexM
  | avr8
  | wasm32
  deriving DecidableEq, Repr

/-- Operating system / execution environment classification. -/
inductive OsEnv where
  | linux
  | macos
  | windows
  | wasi
  | bareMetal
  deriving DecidableEq, Repr

/-- Binary object format emitted by the target backend. -/
inductive ObjFmt where
  | elf64
  | elf32
  | macho64
  | peCoff64
  | wasmModule
  | rawHex
  deriving DecidableEq, Repr

/-- Raw hardware trap / supervisor call instructions for Linux and MCU raw syscalls. -/
inductive TrapInstr where
  | x64Syscall
  | arm64Svc0
  | thumbSvc0
  | rvEcall
  deriving DecidableEq, Repr

/-- Exact machine opcode encoding for each raw trap instruction. -/
def trapEncoding : TrapInstr → Nat
  | .x64Syscall => 0x0F05
  | .arm64Svc0  => 0xD4000001
  | .thumbSvc0  => 0xDF00
  | .rvEcall    => 0x00000073

/-- Complete compile-time target descriptor. -/
structure TargetProfile where
  isa        : Isa
  os         : OsEnv
  fmt        : ObjFmt
  stackAlign : Nat
  deriving DecidableEq, Repr

def tpLinuxX64     : TargetProfile := ⟨.x86_64,  .linux,     .elf64,      16⟩
def tpLinuxArm64   : TargetProfile := ⟨.aarch64, .linux,     .elf64,      16⟩
def tpLinuxRv64    : TargetProfile := ⟨.rv64,    .linux,     .elf64,      16⟩
def tpMcuRv32      : TargetProfile := ⟨.rv32,    .bareMetal, .elf32,      16⟩
def tpMcuCortexM   : TargetProfile := ⟨.cortexM, .bareMetal, .elf32,      8⟩
def tpMcuAvr8      : TargetProfile := ⟨.avr8,    .bareMetal, .rawHex,     1⟩
def tpMacosX64     : TargetProfile := ⟨.x86_64,  .macos,     .macho64,    16⟩
def tpMacosArm64   : TargetProfile := ⟨.aarch64, .macos,     .macho64,    16⟩
def tpWindowsX64   : TargetProfile := ⟨.x86_64,  .windows,   .peCoff64,   16⟩
def tpWindowsArm64 : TargetProfile := ⟨.aarch64, .windows,   .peCoff64,   16⟩
def tpWasm32Wasi   : TargetProfile := ⟨.wasm32,  .wasi,      .wasmModule, 16⟩

/-- Canonical Linux zero-libc syscall identifiers (matching `A64_LINUX_SYS` / `RV64_LINUX_SYS` / x86_64). -/
inductive LinuxSyscallId where
  | openat
  | close
  | read
  | write
  | exit
  | exitGroup
  | clockGettime
  | getpid
  | brk
  | mmap
  deriving DecidableEq, Repr

/-- Exact kernel ABI syscall numbers per Linux ISA (`x86_64` vs `asm-generic/unistd.h`). -/
def linuxSyscallNr (isa : Isa) (id : LinuxSyscallId) : Nat :=
  match isa, id with
  | .x86_64, .openat       => 257
  | .x86_64, .close        => 3
  | .x86_64, .read         => 0
  | .x86_64, .write        => 1
  | .x86_64, .exit         => 60
  | .x86_64, .exitGroup    => 231
  | .x86_64, .clockGettime => 228
  | .x86_64, .getpid       => 39
  | .x86_64, .brk          => 12
  | .x86_64, .mmap         => 9
  | _, .openat             => 56
  | _, .close              => 57
  | _, .read               => 63
  | _, .write              => 64
  | _, .exit               => 93
  | _, .exitGroup          => 94
  | _, .clockGettime       => 113
  | _, .getpid             => 172
  | _, .brk                => 214
  | _, .mmap               => 222

/-- Syscall-number architectural register index per ISA (`rax=0`, `x8=8`, `a7=17`, `r12=12`). -/
def syscallNrReg : Isa → Option Nat
  | .x86_64  => some 0
  | .aarch64 => some 8
  | .rv64    => some 17
  | .rv32    => some 17
  | .cortexM => some 12
  | .avr8    => none
  | .wasm32  => none

/-- Maximum register-passed syscall argument count per target profile. -/
def maxSyscallArgs (tp : TargetProfile) : Nat :=
  match tp.os, tp.isa with
  | .linux, .x86_64      => 6
  | .linux, .aarch64     => 6
  | .linux, .rv64        => 6
  | .bareMetal, .rv32    => 4
  | .bareMetal, .cortexM => 4
  | _, _                 => 0

/-- Decidable specification of whether target `tp` permits raw trap instruction `ins`. -/
def permitsRawTrap (tp : TargetProfile) (ins : TrapInstr) : Bool :=
  (tp == tpLinuxX64   && ins == .x64Syscall) ||
  (tp == tpLinuxArm64 && ins == .arm64Svc0)  ||
  (tp == tpLinuxRv64  && ins == .rvEcall)    ||
  (tp == tpMcuRv32    && ins == .rvEcall)    ||
  (tp == tpMcuCortexM && ins == .thumbSvc0)

/-- Decidable specification of whether target `tp` permits Linux zero-libc raw syscalls. -/
def permitsLinuxSyscall (tp : TargetProfile) (ins : TrapInstr) : Bool :=
  (tp == tpLinuxX64   && ins == .x64Syscall) ||
  (tp == tpLinuxArm64 && ins == .arm64Svc0)  ||
  (tp == tpLinuxRv64  && ins == .rvEcall)

/-! ## Section 2: Compile-Time Target Witness Types and Indexed Capability Gates -/

/-- Nominal compile-time target witness structs mirroring ZedC's backend capability types. -/
structure LinuxX64Witness where
  profile  : TargetProfile
  hProfile : profile = tpLinuxX64

structure LinuxArm64Witness where
  profile  : TargetProfile
  hProfile : profile = tpLinuxArm64

structure LinuxRv64Witness where
  profile  : TargetProfile
  hProfile : profile = tpLinuxRv64

structure McuRv32Witness where
  profile  : TargetProfile
  hProfile : profile = tpMcuRv32

structure McuCortexMWitness where
  profile  : TargetProfile
  hProfile : profile = tpMcuCortexM

structure McuAvr8Witness where
  profile  : TargetProfile
  hProfile : profile = tpMcuAvr8

structure MacosX64Witness where
  profile  : TargetProfile
  hProfile : profile = tpMacosX64

structure MacosArm64Witness where
  profile  : TargetProfile
  hProfile : profile = tpMacosArm64

structure WindowsX64Witness where
  profile  : TargetProfile
  hProfile : profile = tpWindowsX64

structure WindowsArm64Witness where
  profile  : TargetProfile
  hProfile : profile = tpWindowsArm64

structure Wasm32WasiWitness where
  profile  : TargetProfile
  hProfile : profile = tpWasm32Wasi

def LinuxX64Witness.mkDefault     : LinuxX64Witness     := ⟨tpLinuxX64, rfl⟩
def LinuxArm64Witness.mkDefault   : LinuxArm64Witness   := ⟨tpLinuxArm64, rfl⟩
def LinuxRv64Witness.mkDefault    : LinuxRv64Witness    := ⟨tpLinuxRv64, rfl⟩
def McuRv32Witness.mkDefault      : McuRv32Witness      := ⟨tpMcuRv32, rfl⟩
def McuCortexMWitness.mkDefault   : McuCortexMWitness   := ⟨tpMcuCortexM, rfl⟩
def McuAvr8Witness.mkDefault      : McuAvr8Witness      := ⟨tpMcuAvr8, rfl⟩
def MacosX64Witness.mkDefault     : MacosX64Witness     := ⟨tpMacosX64, rfl⟩
def MacosArm64Witness.mkDefault   : MacosArm64Witness   := ⟨tpMacosArm64, rfl⟩
def WindowsX64Witness.mkDefault   : WindowsX64Witness   := ⟨tpWindowsX64, rfl⟩
def WindowsArm64Witness.mkDefault : WindowsArm64Witness := ⟨tpWindowsArm64, rfl⟩
def Wasm32WasiWitness.mkDefault   : Wasm32WasiWitness   := ⟨tpWasm32Wasi, rfl⟩

/-- Target-indexed compile-time capability gate for Linux and MCU raw trap syscalls. -/
inductive RawSyscallGate : TargetProfile → TrapInstr → Type where
  | linuxX64   : LinuxX64Witness   → RawSyscallGate tpLinuxX64   .x64Syscall
  | linuxArm64 : LinuxArm64Witness → RawSyscallGate tpLinuxArm64 .arm64Svc0
  | linuxRv64  : LinuxRv64Witness  → RawSyscallGate tpLinuxRv64  .rvEcall
  | mcuRv32    : McuRv32Witness    → RawSyscallGate tpMcuRv32    .rvEcall
  | mcuCortexM : McuCortexMWitness → RawSyscallGate tpMcuCortexM .thumbSvc0

/-- Target-indexed compile-time capability gate strictly for Linux zero-libc kernel syscalls. -/
inductive LinuxZeroLibcGate : TargetProfile → TrapInstr → Type where
  | linuxX64   : LinuxX64Witness   → LinuxZeroLibcGate tpLinuxX64   .x64Syscall
  | linuxArm64 : LinuxArm64Witness → LinuxZeroLibcGate tpLinuxArm64 .arm64Svc0
  | linuxRv64  : LinuxRv64Witness  → LinuxZeroLibcGate tpLinuxRv64  .rvEcall

/-- Every Linux zero-libc gate lifts to a raw trap syscall gate. -/
def LinuxZeroLibcGate.toRawGate : LinuxZeroLibcGate tp ins → RawSyscallGate tp ins
  | .linuxX64 w   => .linuxX64 w
  | .linuxArm64 w => .linuxArm64 w
  | .linuxRv64 w  => .linuxRv64 w

/-- Total fail-closed compile-time gate acquisition from a target profile and trap instruction. -/
def acquireRawSyscallGate (tp : TargetProfile) (ins : TrapInstr) :
    Option (RawSyscallGate tp ins) :=
  if h1 : tp = tpLinuxX64 then
    if h2 : ins = .x64Syscall then
      h1 ▸ h2 ▸ some (.linuxX64 LinuxX64Witness.mkDefault)
    else none
  else if h3 : tp = tpLinuxArm64 then
    if h4 : ins = .arm64Svc0 then
      h3 ▸ h4 ▸ some (.linuxArm64 LinuxArm64Witness.mkDefault)
    else none
  else if h5 : tp = tpLinuxRv64 then
    if h6 : ins = .rvEcall then
      h5 ▸ h6 ▸ some (.linuxRv64 LinuxRv64Witness.mkDefault)
    else none
  else if h7 : tp = tpMcuRv32 then
    if h8 : ins = .rvEcall then
      h7 ▸ h8 ▸ some (.mcuRv32 McuRv32Witness.mkDefault)
    else none
  else if h9 : tp = tpMcuCortexM then
    if h10 : ins = .thumbSvc0 then
      h9 ▸ h10 ▸ some (.mcuCortexM McuCortexMWitness.mkDefault)
    else none
  else none

/-- Exact decidable characterization of raw syscall gate inhabitance. -/
theorem rawSyscallGate_iff_permits (tp : TargetProfile) (ins : TrapInstr) :
    Nonempty (RawSyscallGate tp ins) ↔ permitsRawTrap tp ins = true := by
  constructor
  · rintro ⟨g⟩
    cases g <;> rfl
  · intro h
    simp only [permitsRawTrap, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
    · exact ⟨.linuxX64 LinuxX64Witness.mkDefault⟩
    · exact ⟨.linuxArm64 LinuxArm64Witness.mkDefault⟩
    · exact ⟨.linuxRv64 LinuxRv64Witness.mkDefault⟩
    · exact ⟨.mcuRv32 McuRv32Witness.mkDefault⟩
    · exact ⟨.mcuCortexM McuCortexMWitness.mkDefault⟩

/-- Exact decidable characterization of Linux zero-libc gate inhabitance. -/
theorem linuxZeroLibcGate_iff_permits (tp : TargetProfile) (ins : TrapInstr) :
    Nonempty (LinuxZeroLibcGate tp ins) ↔ permitsLinuxSyscall tp ins = true := by
  constructor
  · rintro ⟨g⟩
    cases g <;> rfl
  · intro h
    simp only [permitsLinuxSyscall, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
    · exact ⟨.linuxX64 LinuxX64Witness.mkDefault⟩
    · exact ⟨.linuxArm64 LinuxArm64Witness.mkDefault⟩
    · exact ⟨.linuxRv64 LinuxRv64Witness.mkDefault⟩

/-! ### Type-Level Static Uncallability Theorems -/

/-- Any target with OS `macos`, `windows`, or `wasi` can never inhabit `RawSyscallGate`. -/
theorem non_linux_non_mcu_os_uncallable {tp : TargetProfile} {ins : TrapInstr}
    (hOs : tp.os = .macos ∨ tp.os = .windows ∨ tp.os = .wasi) :
    RawSyscallGate tp ins → False := by
  intro g
  cases g <;> simp [tpLinuxX64, tpLinuxArm64, tpLinuxRv64, tpMcuRv32, tpMcuCortexM] at hOs

theorem macos_x64_raw_syscall_uncallable (ins : TrapInstr) :
    RawSyscallGate tpMacosX64 ins → False :=
  non_linux_non_mcu_os_uncallable (Or.inl rfl)

theorem macos_arm64_raw_syscall_uncallable (ins : TrapInstr) :
    RawSyscallGate tpMacosArm64 ins → False :=
  non_linux_non_mcu_os_uncallable (Or.inl rfl)

theorem windows_x64_raw_syscall_uncallable (ins : TrapInstr) :
    RawSyscallGate tpWindowsX64 ins → False :=
  non_linux_non_mcu_os_uncallable (Or.inr (Or.inl rfl))

theorem windows_arm64_raw_syscall_uncallable (ins : TrapInstr) :
    RawSyscallGate tpWindowsArm64 ins → False :=
  non_linux_non_mcu_os_uncallable (Or.inr (Or.inl rfl))

theorem wasi_raw_syscall_uncallable (ins : TrapInstr) :
    RawSyscallGate tpWasm32Wasi ins → False :=
  non_linux_non_mcu_os_uncallable (Or.inr (Or.inr rfl))

theorem avr8_raw_syscall_uncallable (ins : TrapInstr) :
    RawSyscallGate tpMcuAvr8 ins → False := by
  intro g
  cases g

/-- MCU bare-metal targets cannot inhabit `LinuxZeroLibcGate` (no Linux kernel ABI on MCUs). -/
theorem mcu_cannot_invoke_linux_syscall {tp : TargetProfile} {ins : TrapInstr}
    (hBm : tp.os = .bareMetal) :
    LinuxZeroLibcGate tp ins → False := by
  intro g
  cases g <;> simp [tpLinuxX64, tpLinuxArm64, tpLinuxRv64] at hBm

/-- Cross-ISA instruction mismatch is uninhabited even on Linux targets. -/
theorem cross_isa_linux_mismatch_uncallable :
    (RawSyscallGate tpLinuxX64 .arm64Svc0 → False) ∧
    (RawSyscallGate tpLinuxX64 .rvEcall → False) ∧
    (RawSyscallGate tpLinuxX64 .thumbSvc0 → False) ∧
    (RawSyscallGate tpLinuxArm64 .x64Syscall → False) ∧
    (RawSyscallGate tpLinuxArm64 .rvEcall → False) ∧
    (RawSyscallGate tpLinuxArm64 .thumbSvc0 → False) ∧
    (RawSyscallGate tpLinuxRv64 .x64Syscall → False) ∧
    (RawSyscallGate tpLinuxRv64 .arm64Svc0 → False) ∧
    (RawSyscallGate tpLinuxRv64 .thumbSvc0 → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro g; cases g)

/-! ## Section 3: Nominal Stage-1 Typechecker & Static Call-Site Uncheckability -/

/-- Nominal Stage-1 types in Zed's typechecker (no structural subtyping across distinct structs). -/
inductive NominalTy where
  | linuxX64
  | linuxArm64
  | linuxRv64
  | mcuRv32
  | mcuCortexM
  | mcuAvr8
  | macosX64
  | macosArm64
  | windowsX64
  | windowsArm64
  | wasm32Wasi
  | unrefinedOsSum
  | bareProofAtom
  | rawInt
  deriving DecidableEq, Repr

/-- Maps a compile-time build target profile to the unique ambient target witness type in scope. -/
def ambientWitnessTy (tp : TargetProfile) : Option NominalTy :=
  if tp == tpLinuxX64     then some .linuxX64
  else if tp == tpLinuxArm64   then some .linuxArm64
  else if tp == tpLinuxRv64    then some .linuxRv64
  else if tp == tpMcuRv32      then some .mcuRv32
  else if tp == tpMcuCortexM   then some .mcuCortexM
  else if tp == tpMcuAvr8      then some .mcuAvr8
  else if tp == tpMacosX64     then some .macosX64
  else if tp == tpMacosArm64   then some .macosArm64
  else if tp == tpWindowsX64   then some .windowsX64
  else if tp == tpWindowsArm64 then some .windowsArm64
  else if tp == tpWasm32Wasi   then some .wasm32Wasi
  else none

/-- Partial inverse mapping each canonical target witness type back to its unique `TargetProfile`. -/
def profileOfNominalTy : NominalTy → Option TargetProfile
  | .linuxX64       => some tpLinuxX64
  | .linuxArm64     => some tpLinuxArm64
  | .linuxRv64      => some tpLinuxRv64
  | .mcuRv32        => some tpMcuRv32
  | .mcuCortexM     => some tpMcuCortexM
  | .mcuAvr8        => some tpMcuAvr8
  | .macosX64       => some tpMacosX64
  | .macosArm64     => some tpMacosArm64
  | .windowsX64     => some tpWindowsX64
  | .windowsArm64   => some tpWindowsArm64
  | .wasm32Wasi     => some tpWasm32Wasi
  | .unrefinedOsSum => none
  | .bareProofAtom  => none
  | .rawInt         => none

/-- `profileOfNominalTy` is a left inverse of `ambientWitnessTy`. -/
theorem ambientWitnessTy_left_inv {tp : TargetProfile} {ty : NominalTy}
    (h : ambientWitnessTy tp = some ty) :
    profileOfNominalTy ty = some tp := by
  unfold ambientWitnessTy at h
  repeat (
    first
    | (split at h
       · cases h; simp_all [profileOfNominalTy])
    | cases h
  )

/-- Injectivity of `ambientWitnessTy` on every target profile that produces `some ty`. -/
theorem ambientWitnessTy_injective {tp1 tp2 : TargetProfile} {ty : NominalTy}
    (h1 : ambientWitnessTy tp1 = some ty) (h2 : ambientWitnessTy tp2 = some ty) :
    tp1 = tp2 := by
  have p1 := ambientWitnessTy_left_inv h1
  have p2 := ambientWitnessTy_left_inv h2
  rw [p1] at p2
  exact Option.some.inj p2

/-- Raw syscall wrapper binding signature gated by a required nominal witness type. -/
structure SyscallBindingSig where
  name            : String
  targetProfile   : TargetProfile
  instr           : TrapInstr
  requiredWitness : NominalTy
  maxArgs         : Nat
  hValid          : permitsRawTrap targetProfile instr = true
  hAmbient        : ambientWitnessTy targetProfile = some requiredWitness

def sigLinuxX64Syscall : SyscallBindingSig :=
  ⟨"x64_lower_linux_syscall", tpLinuxX64, .x64Syscall, .linuxX64, 6, rfl, rfl⟩

def sigLinuxArm64Svc0 : SyscallBindingSig :=
  ⟨"arm64_lower_linux_syscall", tpLinuxArm64, .arm64Svc0, .linuxArm64, 6, rfl, rfl⟩

def sigLinuxRv64Ecall : SyscallBindingSig :=
  ⟨"rv64_lower_linux_ecall", tpLinuxRv64, .rvEcall, .linuxRv64, 6, rfl, rfl⟩

def sigMcuRv32Ecall : SyscallBindingSig :=
  ⟨"mcu_rv32_lower_ecall", tpMcuRv32, .rvEcall, .mcuRv32, 4, rfl, rfl⟩

def sigMcuCortexMSvc0 : SyscallBindingSig :=
  ⟨"mcu_cortexm_lower_svc0", tpMcuCortexM, .thumbSvc0, .mcuCortexM, 4, rfl, rfl⟩

/-- Stage-1 nominal call-site typecheck for calling raw syscall binding `sig` under active
    compilation target `activeTarget` with argument witness type `passedArgTy` and argument count
    `argc`. Fails closed unless:
    1. `passedArgTy` is the exact nominal witness type `sig.requiredWitness`,
    2. `activeTarget` provides that exact ambient witness type (cannot forge another OS's witness),
    3. `argc ≤ sig.maxArgs`. -/
def stage1TypecheckRawCall (activeTarget : TargetProfile) (sig : SyscallBindingSig)
    (passedArgTy : NominalTy) (argc : Nat) : Bool :=
  (passedArgTy == sig.requiredWitness) &&
  (ambientWitnessTy activeTarget == some sig.requiredWitness) &&
  decide (argc ≤ sig.maxArgs)

/-- Soundness of Stage-1 static typechecking: any call that typechecks under `activeTarget`
    guarantees `activeTarget = sig.targetProfile`, exact nominal witness match, ABI arity bound,
    and inhabitance of `RawSyscallGate activeTarget sig.instr`. -/
theorem stage1TypecheckRawCall_sound (activeTarget : TargetProfile) (sig : SyscallBindingSig)
    (passedArgTy : NominalTy) (argc : Nat)
    (hOk : stage1TypecheckRawCall activeTarget sig passedArgTy argc = true) :
    activeTarget = sig.targetProfile ∧
    passedArgTy = sig.requiredWitness ∧
    argc ≤ sig.maxArgs ∧
    Nonempty (RawSyscallGate activeTarget sig.instr) := by
  simp only [stage1TypecheckRawCall, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOk
  rcases hOk with ⟨⟨hArg, hAmb⟩, hArity⟩
  have hTp : activeTarget = sig.targetProfile := ambientWitnessTy_injective hAmb sig.hAmbient
  refine ⟨hTp, hArg, hArity, ?_⟩
  rw [rawSyscallGate_iff_permits, hTp]
  exact sig.hValid

/-- Any call to ANY raw syscall binding is statically impossible to typecheck on macOS,
    Windows, or WASI, regardless of what argument type or arity the caller supplies. -/
theorem stage1_impossible_on_unsupported_os (activeTarget : TargetProfile)
    (hOs : activeTarget.os = .macos ∨ activeTarget.os = .windows ∨ activeTarget.os = .wasi)
    (sig : SyscallBindingSig) (passedArgTy : NominalTy) (argc : Nat) :
    stage1TypecheckRawCall activeTarget sig passedArgTy argc = false := by
  cases hCheck : stage1TypecheckRawCall activeTarget sig passedArgTy argc with
  | false => rfl
  | true =>
    have ⟨_, _, _, ⟨g⟩⟩ := stage1TypecheckRawCall_sound activeTarget sig passedArgTy argc hCheck
    exact False.elim (non_linux_non_mcu_os_uncallable hOs g)

/-- Passing an unrefined cross-OS sum type, a bare proof atom, or a raw integer is statically
    rejected for every raw syscall binding even when compiling on Linux or MCU targets. -/
theorem stage1_rejects_unrefined_and_forged_args (activeTarget : TargetProfile)
    (sig : SyscallBindingSig) (argc : Nat) :
    stage1TypecheckRawCall activeTarget sig .unrefinedOsSum argc = false ∧
    stage1TypecheckRawCall activeTarget sig .bareProofAtom argc = false ∧
    stage1TypecheckRawCall activeTarget sig .rawInt argc = false := by
  have hInv : profileOfNominalTy sig.requiredWitness = some sig.targetProfile :=
    ambientWitnessTy_left_inv sig.hAmbient
  refine ⟨?_, ?_, ?_⟩
  · cases h : stage1TypecheckRawCall activeTarget sig .unrefinedOsSum argc with
    | false => rfl
    | true =>
      have ⟨_, hEq, _, _⟩ := stage1TypecheckRawCall_sound activeTarget sig .unrefinedOsSum argc h
      rw [← hEq] at hInv
      cases hInv
  · cases h : stage1TypecheckRawCall activeTarget sig .bareProofAtom argc with
    | false => rfl
    | true =>
      have ⟨_, hEq, _, _⟩ := stage1TypecheckRawCall_sound activeTarget sig .bareProofAtom argc h
      rw [← hEq] at hInv
      cases hInv
  · cases h : stage1TypecheckRawCall activeTarget sig .rawInt argc with
    | false => rfl
    | true =>
      have ⟨_, hEq, _, _⟩ := stage1TypecheckRawCall_sound activeTarget sig .rawInt argc h
      rw [← hEq] at hInv
      cases hInv

/-! ## Section 4: Witness-Gated Lowering, Zero-Fallback Parity, and Operational Execution -/

/-- Lowered machine-level raw syscall packet emitted by the ZedC backend. -/
structure LoweredSyscall where
  instr    : TrapInstr
  encoding : Nat
  nrReg    : Nat
  sysNr    : Nat
  argc     : Nat
  zeroLibc : Bool
  deriving DecidableEq, Repr

/-- Total witness-gated raw syscall lowering: requires `RawSyscallGate tp ins` at compile time,
    so no `.errUnsupportedOs` error branch exists in its return type. -/
def lowerRawSyscallGated {tp : TargetProfile} {ins : TrapInstr}
    (gate : RawSyscallGate tp ins) (sysNr : Nat) (argc : Nat) : LoweredSyscall :=
  match gate with
  | .linuxX64 _   => ⟨.x64Syscall, trapEncoding .x64Syscall, 0,  sysNr, argc, true⟩
  | .linuxArm64 _ => ⟨.arm64Svc0,  trapEncoding .arm64Svc0,  8,  sysNr, argc, true⟩
  | .linuxRv64 _  => ⟨.rvEcall,    trapEncoding .rvEcall,    17, sysNr, argc, true⟩
  | .mcuRv32 _    => ⟨.rvEcall,    trapEncoding .rvEcall,    17, sysNr, argc, true⟩
  | .mcuCortexM _ => ⟨.thumbSvc0,  trapEncoding .thumbSvc0,  12, sysNr, argc, true⟩

/-- Total Linux zero-libc syscall lowering resolving exact ISA syscall numbers. -/
def lowerLinuxSyscallGated {tp : TargetProfile} {ins : TrapInstr}
    (gate : LinuxZeroLibcGate tp ins) (id : LinuxSyscallId) (argc : Nat) : LoweredSyscall :=
  lowerRawSyscallGated gate.toRawGate (linuxSyscallNr tp.isa id) argc

/-- Legacy dynamically-checked lowering outcome with an `#unsupportedOs` runtime fallback. -/
inductive LegacyLowerResult where
  | ok (ls : LoweredSyscall)
  | errUnsupportedOs
  | errTooManyArgs
  deriving DecidableEq, Repr

/-- Legacy dynamic lowering without compile-time witness gating. -/
def lowerRawSyscallLegacy (tp : TargetProfile) (ins : TrapInstr)
    (sysNr : Nat) (argc : Nat) : LegacyLowerResult :=
  if argc > maxSyscallArgs tp then
    .errTooManyArgs
  else if tp == tpLinuxX64 && ins == .x64Syscall then
    .ok ⟨.x64Syscall, trapEncoding .x64Syscall, 0, sysNr, argc, true⟩
  else if tp == tpLinuxArm64 && ins == .arm64Svc0 then
    .ok ⟨.arm64Svc0, trapEncoding .arm64Svc0, 8, sysNr, argc, true⟩
  else if tp == tpLinuxRv64 && ins == .rvEcall then
    .ok ⟨.rvEcall, trapEncoding .rvEcall, 17, sysNr, argc, true⟩
  else if tp == tpMcuRv32 && ins == .rvEcall then
    .ok ⟨.rvEcall, trapEncoding .rvEcall, 17, sysNr, argc, true⟩
  else if tp == tpMcuCortexM && ins == .thumbSvc0 then
    .ok ⟨.thumbSvc0, trapEncoding .thumbSvc0, 12, sysNr, argc, true⟩
  else
    .errUnsupportedOs

/-- Zero-runtime-fallback parity: whenever a compile-time `RawSyscallGate` is held and `argc`
    satisfies the target's ABI register limit, legacy lowering is guaranteed to return `.ok` with
    the exact same `LoweredSyscall` — proving `.errUnsupportedOs` is statically unreachable. -/
theorem gated_eliminates_unsupported_os_fallback {tp : TargetProfile} {ins : TrapInstr}
    (gate : RawSyscallGate tp ins) (sysNr argc : Nat)
    (hArgc : argc ≤ maxSyscallArgs tp) :
    lowerRawSyscallLegacy tp ins sysNr argc = .ok (lowerRawSyscallGated gate sysNr argc) := by
  cases gate <;>
    (simp [lowerRawSyscallLegacy, lowerRawSyscallGated, maxSyscallArgs,
      tpLinuxX64, tpLinuxArm64, tpLinuxRv64, tpMcuRv32, tpMcuCortexM] at hArgc ⊢;
     exact hArgc)

/-- Operational hardware/OS execution fault reasons for raw trap execution. -/
inductive TrapFault where
  | osForbidsRawSyscall
  | isaEncodingMismatch
  | wrongNrRegister
  | argCountOverflow
  | libcDependencyPresent
  deriving DecidableEq, Repr

/-- Operational outcome of executing a lowered raw syscall on target `tp`. -/
inductive ExecOutcome where
  | ok (dispatchedNr : Nat)
  | trap (reason : TrapFault)
  deriving DecidableEq, Repr

/-- Concrete operational semantics of executing `ls` on hardware/OS target `tp`. -/
def execTrapOnTarget (tp : TargetProfile) (ls : LoweredSyscall) : ExecOutcome :=
  if tp.os == .macos || tp.os == .windows || tp.os == .wasi || tp.isa == .avr8 then
    .trap .osForbidsRawSyscall
  else if !(permitsRawTrap tp ls.instr) || ls.encoding != trapEncoding ls.instr then
    .trap .isaEncodingMismatch
  else if syscallNrReg tp.isa != some ls.nrReg then
    .trap .wrongNrRegister
  else if ls.argc > maxSyscallArgs tp then
    .trap .argCountOverflow
  else if !ls.zeroLibc then
    .trap .libcDependencyPresent
  else
    .ok ls.sysNr

/-- Operational soundness: every witness-gated lowered raw syscall executes fault-free on its
    target with exact syscall number dispatch and zero libc dependency. -/
theorem gated_lower_exec_sound {tp : TargetProfile} {ins : TrapInstr}
    (gate : RawSyscallGate tp ins) (sysNr argc : Nat)
    (hArgc : argc ≤ maxSyscallArgs tp) :
    execTrapOnTarget tp (lowerRawSyscallGated gate sysNr argc) = .ok sysNr := by
  cases gate <;>
    (simp [execTrapOnTarget, lowerRawSyscallGated, permitsRawTrap, syscallNrReg,
      maxSyscallArgs, tpLinuxX64, tpLinuxArm64, tpLinuxRv64, tpMcuRv32, tpMcuCortexM] at hArgc ⊢;
     exact hArgc)

/-- Operational soundness specialized to Linux zero-libc syscalls (`x86_64`, `aarch64`, `rv64`). -/
theorem gated_linux_syscall_exec_sound {tp : TargetProfile} {ins : TrapInstr}
    (gate : LinuxZeroLibcGate tp ins) (id : LinuxSyscallId) (argc : Nat)
    (hArgc : argc ≤ maxSyscallArgs tp) :
    execTrapOnTarget tp (lowerLinuxSyscallGated gate id argc) =
      .ok (linuxSyscallNr tp.isa id) :=
  gated_lower_exec_sound gate.toRawGate (linuxSyscallNr tp.isa id) argc hArgc

/-- Any attempt to execute ANY lowered raw syscall on macOS, Windows, WASI, or AVR8
    unconditionally traps with `.osForbidsRawSyscall`. -/
theorem unsupported_os_exec_always_traps (tp : TargetProfile) (ls : LoweredSyscall)
    (hForbid : tp.os = .macos ∨ tp.os = .windows ∨ tp.os = .wasi ∨ tp.isa = .avr8) :
    execTrapOnTarget tp ls = .trap .osForbidsRawSyscall := by
  unfold execTrapOnTarget
  rcases hForbid with h | h | h | h <;> simp [h]

/-! ## Section 5: Master Soundness Composition Theorem -/

/-- Master zero-trust soundness theorem for Req #52 compile-time target-witness static gating of
    Linux (`syscall`, `svc #0`, `ecall`) and MCU (`ecall`, Thumb-2 `svc #0`) raw syscalls. -/
theorem zero_libc_syscall_static_gate_master_sound :
    -- (1) Exact inhabitance characterization of compile-time raw syscall capability gates
    (∀ tp ins, Nonempty (RawSyscallGate tp ins) ↔ permitsRawTrap tp ins = true) ∧
    -- (2) Static uncallability on macOS, Windows, WASI, and AVR8
    (∀ tp ins, (tp.os = .macos ∨ tp.os = .windows ∨ tp.os = .wasi) →
      RawSyscallGate tp ins → False) ∧
    (∀ ins, RawSyscallGate tpMcuAvr8 ins → False) ∧
    -- (3) Impossible to typecheck any raw syscall binding on macOS, Windows, or WASI
    (∀ tp sig argTy argc,
      (tp.os = .macos ∨ tp.os = .windows ∨ tp.os = .wasi) →
      stage1TypecheckRawCall tp sig argTy argc = false) ∧
    -- (4) Stage-1 static typecheck soundness & rejection of unrefined/forged witness types
    (∀ tp sig argTy argc,
      stage1TypecheckRawCall tp sig argTy argc = true →
      tp = sig.targetProfile ∧ Nonempty (RawSyscallGate tp sig.instr)) ∧
    -- (5) Witness-gated lowering eliminates runtime `#unsupportedOs` fallback and executes fault-free
    (∀ tp ins (g : RawSyscallGate tp ins) sysNr argc,
      argc ≤ maxSyscallArgs tp →
      lowerRawSyscallLegacy tp ins sysNr argc = .ok (lowerRawSyscallGated g sysNr argc) ∧
      execTrapOnTarget tp (lowerRawSyscallGated g sysNr argc) = .ok sysNr) ∧
    -- (6) Bypassing static gating onto macOS/Windows/WASI/AVR8 unconditionally traps
    (∀ tp ls,
      (tp.os = .macos ∨ tp.os = .windows ∨ tp.os = .wasi ∨ tp.isa = .avr8) →
      execTrapOnTarget tp ls = .trap .osForbidsRawSyscall) := by
  refine ⟨rawSyscallGate_iff_permits,
          fun _ _ hOs g => non_linux_non_mcu_os_uncallable hOs g,
          avr8_raw_syscall_uncallable,
          fun tp sig argTy argc hOs => stage1_impossible_on_unsupported_os tp hOs sig argTy argc,
          fun tp sig argTy argc hOk => ?_,
          fun tp ins g sysNr argc hArgc =>
            ⟨gated_eliminates_unsupported_os_fallback g sysNr argc hArgc,
             gated_lower_exec_sound g sysNr argc hArgc⟩,
          unsupported_os_exec_always_traps⟩
  have ⟨hTp, _, _, hGate⟩ := stage1TypecheckRawCall_sound tp sig argTy argc hOk
  exact ⟨hTp, hGate⟩

/-! ## Section 6: Positive Concrete Witnesses & Negative-Control Counterexamples -/

/-- Positive 1: Linux x86_64 `syscall` (`0x0F05`, `rax`, `write=1`, `exitGroup=231`). -/
theorem pos_linux_x64_syscall :
    stage1TypecheckRawCall tpLinuxX64 sigLinuxX64Syscall .linuxX64 3 = true ∧
    execTrapOnTarget tpLinuxX64
      (lowerLinuxSyscallGated (.linuxX64 LinuxX64Witness.mkDefault) .write 3) = .ok 1 ∧
    execTrapOnTarget tpLinuxX64
      (lowerLinuxSyscallGated (.linuxX64 LinuxX64Witness.mkDefault) .exitGroup 1) = .ok 231 := by
  decide

/-- Positive 2: Linux AArch64 `svc #0` (`0xD4000001`, `x8`, `clockGettime=113`, `write=64`). -/
theorem pos_linux_arm64_svc0 :
    stage1TypecheckRawCall tpLinuxArm64 sigLinuxArm64Svc0 .linuxArm64 2 = true ∧
    execTrapOnTarget tpLinuxArm64
      (lowerLinuxSyscallGated (.linuxArm64 LinuxArm64Witness.mkDefault) .clockGettime 2) = .ok 113 ∧
    execTrapOnTarget tpLinuxArm64
      (lowerLinuxSyscallGated (.linuxArm64 LinuxArm64Witness.mkDefault) .write 3) = .ok 64 := by
  decide

/-- Positive 3: Linux RV64 `ecall` (`0x00000073`, `a7`, `exitGroup=94`, `mmap=222`). -/
theorem pos_linux_rv64_ecall :
    stage1TypecheckRawCall tpLinuxRv64 sigLinuxRv64Ecall .linuxRv64 6 = true ∧
    execTrapOnTarget tpLinuxRv64
      (lowerLinuxSyscallGated (.linuxRv64 LinuxRv64Witness.mkDefault) .exitGroup 1) = .ok 94 ∧
    execTrapOnTarget tpLinuxRv64
      (lowerLinuxSyscallGated (.linuxRv64 LinuxRv64Witness.mkDefault) .mmap 6) = .ok 222 := by
  decide

/-- Positive 4: Bare-metal MCU RV32 `ecall` (`0x00000073`, `a7`) and Cortex-M `svc #0` (`0xDF00`, `r12`). -/
theorem pos_mcu_rv32_and_cortexm_traps :
    stage1TypecheckRawCall tpMcuRv32 sigMcuRv32Ecall .mcuRv32 4 = true ∧
    execTrapOnTarget tpMcuRv32
      (lowerRawSyscallGated (.mcuRv32 McuRv32Witness.mkDefault) 7 4) = .ok 7 ∧
    stage1TypecheckRawCall tpMcuCortexM sigMcuCortexMSvc0 .mcuCortexM 4 = true ∧
    execTrapOnTarget tpMcuCortexM
      (lowerRawSyscallGated (.mcuCortexM McuCortexMWitness.mkDefault) 3 4) = .ok 3 := by
  decide

/-- Negative Control 1: macOS AArch64 cannot typecheck `svc #0` and traps if bypassed. -/
theorem neg_ctrl_1_macos_arm64_svc0_rejected_and_traps :
    stage1TypecheckRawCall tpMacosArm64 sigLinuxArm64Svc0 .macosArm64 3 = false ∧
    stage1TypecheckRawCall tpMacosArm64 sigLinuxArm64Svc0 .linuxArm64 3 = false ∧
    acquireRawSyscallGate tpMacosArm64 .arm64Svc0 = none ∧
    execTrapOnTarget tpMacosArm64
      (lowerLinuxSyscallGated (.linuxArm64 LinuxArm64Witness.mkDefault) .write 3) =
        .trap .osForbidsRawSyscall := by
  decide

/-- Negative Control 2: macOS x86_64 cannot typecheck `syscall` and traps if bypassed. -/
theorem neg_ctrl_2_macos_x64_syscall_rejected_and_traps :
    stage1TypecheckRawCall tpMacosX64 sigLinuxX64Syscall .macosX64 3 = false ∧
    stage1TypecheckRawCall tpMacosX64 sigLinuxX64Syscall .linuxX64 3 = false ∧
    acquireRawSyscallGate tpMacosX64 .x64Syscall = none ∧
    execTrapOnTarget tpMacosX64
      (lowerLinuxSyscallGated (.linuxX64 LinuxX64Witness.mkDefault) .write 3) =
        .trap .osForbidsRawSyscall := by
  decide

/-- Negative Control 3: Windows x86_64 and Windows AArch64 reject raw syscalls statically and trap. -/
theorem neg_ctrl_3_windows_x64_and_arm64_rejected_and_traps :
    stage1TypecheckRawCall tpWindowsX64 sigLinuxX64Syscall .windowsX64 1 = false ∧
    stage1TypecheckRawCall tpWindowsArm64 sigLinuxArm64Svc0 .windowsArm64 1 = false ∧
    execTrapOnTarget tpWindowsX64
      (lowerLinuxSyscallGated (.linuxX64 LinuxX64Witness.mkDefault) .exitGroup 1) =
        .trap .osForbidsRawSyscall ∧
    execTrapOnTarget tpWindowsArm64
      (lowerLinuxSyscallGated (.linuxArm64 LinuxArm64Witness.mkDefault) .exitGroup 1) =
        .trap .osForbidsRawSyscall := by
  decide

/-- Negative Control 4: WASI and MMIO-only AVR8 reject raw trap syscalls statically and trap. -/
theorem neg_ctrl_4_wasi_and_avr8_rejected_and_traps :
    stage1TypecheckRawCall tpWasm32Wasi sigLinuxX64Syscall .wasm32Wasi 1 = false ∧
    stage1TypecheckRawCall tpMcuAvr8 sigMcuRv32Ecall .mcuAvr8 1 = false ∧
    execTrapOnTarget tpWasm32Wasi
      (lowerLinuxSyscallGated (.linuxX64 LinuxX64Witness.mkDefault) .exitGroup 1) =
        .trap .osForbidsRawSyscall ∧
    execTrapOnTarget tpMcuAvr8
      (lowerRawSyscallGated (.mcuRv32 McuRv32Witness.mkDefault) 1 1) =
        .trap .osForbidsRawSyscall := by
  decide

/-- Negative Control 5: Cross-ISA witness/encoding mismatch fails typechecking and traps. -/
theorem neg_ctrl_5_cross_isa_witness_and_encoding_mismatch :
    stage1TypecheckRawCall tpLinuxArm64 sigLinuxX64Syscall .linuxArm64 3 = false ∧
    stage1TypecheckRawCall tpLinuxX64 sigLinuxArm64Svc0 .linuxX64 3 = false ∧
    execTrapOnTarget tpLinuxArm64
      (lowerLinuxSyscallGated (.linuxX64 LinuxX64Witness.mkDefault) .write 3) =
        .trap .isaEncodingMismatch := by
  decide

/-- Negative Control 6: Unrefined cross-OS sum types and bare proof atoms fail Stage-1 checks. -/
theorem neg_ctrl_6_unrefined_sum_and_bare_atom_rejected :
    stage1TypecheckRawCall tpLinuxArm64 sigLinuxArm64Svc0 .unrefinedOsSum 2 = false ∧
    stage1TypecheckRawCall tpLinuxArm64 sigLinuxArm64Svc0 .bareProofAtom 2 = false ∧
    stage1TypecheckRawCall tpLinuxRv64 sigLinuxRv64Ecall .rawInt 1 = false := by
  decide

/-- Negative Control 7: ABI argument overflow and non-zero-libc flag trap even on Linux/MCU. -/
theorem neg_ctrl_7_abi_argc_overflow_and_libc_flag_traps :
    stage1TypecheckRawCall tpLinuxArm64 sigLinuxArm64Svc0 .linuxArm64 7 = false ∧
    stage1TypecheckRawCall tpMcuRv32 sigMcuRv32Ecall .mcuRv32 5 = false ∧
    execTrapOnTarget tpLinuxArm64
      (lowerLinuxSyscallGated (.linuxArm64 LinuxArm64Witness.mkDefault) .mmap 7) =
        .trap .argCountOverflow ∧
    execTrapOnTarget tpLinuxX64
      { lowerLinuxSyscallGated (.linuxX64 LinuxX64Witness.mkDefault) .write 3 with zeroLibc := false } =
        .trap .libcDependencyPresent := by
  decide

end ZedVerify.ZeroLibcLinuxSyscallGateSound

#print axioms ZedVerify.ZeroLibcLinuxSyscallGateSound.zero_libc_syscall_static_gate_master_sound
