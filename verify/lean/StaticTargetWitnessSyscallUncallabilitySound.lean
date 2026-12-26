/-
  Wave 70 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/StaticTargetWitnessSyscallUncallabilitySound.lean
  Static Target-Witness Capability Gating for Raw OS Syscalls & Zero-Libc Linux ELF Emitters:
  Formalizes compile-time target witness types (`LinuxX64Target`, `LinuxArm64Target`,
  `LinuxRv64Target`, `MacosArm64Target`, `WindowsArm64Target`, `Wasm32WasiTarget`,
  `BareMetalRv32Target`, `LinuxStaticElfTarget`) and target-indexed capability gates
  (`RawSyscallCap`, `ZeroLibcElfCap`), proving:
    1. Type-level uncallability (`RawSyscallCap td → False`, `ZeroLibcElfCap td → False`)
       on macOS, Windows, WASI, and bare-metal RV32 targets.
    2. Exact capability characterization (`Nonempty (RawSyscallCap td)` iff `td` is a
       supported Linux target) and total fail-closed dispatch (`acquireRawSyscallCap`).
    3. Concrete operational kernel semantics (`execSyscallOnTarget`) with exact ISA
       instruction encodings (`syscall`, `svc #0`, `ecall`), syscall-number registers
       (`rax`, `x8`, `a7`), and ABI syscall tables, proving witness-gated lowering is
       total, fault-free, and parity-equivalent to the legacy dynamic-error emitter with
       zero `#rawSyscallUnsupported` runtime paths.
    4. Concrete zero-libc static Linux ELF64 emitter (`emitZeroLibcElf`) and OS loader
       operational model (`loadElfOnTarget`), proving W^X hygiene, zero `PT_INTERP` /
       zero `PT_DYNAMIC` dependencies, machine-ID agreement, and fault-free loading.
    5. Positive concrete witnesses and 8 negative-control counterexample theorems proving
       every target, ISA, arity, format, W^X, and zero-libc precondition is necessary.
  Zero external dependencies (pure Lean 4 `Init` only; pure total constructive proofs).
  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/StaticTargetWitnessSyscallUncallabilitySound.lean
-/

namespace ZedVerify.StaticTargetWitnessSyscallUncallabilitySound

/-! ## Section 1: Target Universe and Compile-Time Target Witness Types -/

inductive Isa where
  | x86_64 | aarch64 | rv64 | rv32 | wasm32
  deriving DecidableEq, Repr
inductive OsEnv where
  | linux | macos | windows | wasi | bareMetal
  deriving DecidableEq, Repr
inductive ObjFormat where
  | elf64 | elf32 | macho64 | peCoff64 | wasmModule
  deriving DecidableEq, Repr
structure TargetDesc where
  isa            : Isa
  os             : OsEnv
  fmt            : ObjFormat
  supportsRawSys : Bool
  zeroLibcElf64  : Bool
  deriving DecidableEq, Repr
def tdLinuxX64      : TargetDesc := ⟨.x86_64,  .linux,     .elf64,      true,  true⟩
def tdLinuxArm64    : TargetDesc := ⟨.aarch64, .linux,     .elf64,      true,  true⟩
def tdLinuxRv64     : TargetDesc := ⟨.rv64,    .linux,     .elf64,      true,  true⟩
def tdMacosX64      : TargetDesc := ⟨.x86_64,  .macos,     .macho64,    false, false⟩
def tdMacosArm64    : TargetDesc := ⟨.aarch64, .macos,     .macho64,    false, false⟩
def tdWindowsX64    : TargetDesc := ⟨.x86_64,  .windows,   .peCoff64,   false, false⟩
def tdWindowsArm64  : TargetDesc := ⟨.aarch64, .windows,   .peCoff64,   false, false⟩
def tdWasm32Wasi    : TargetDesc := ⟨.wasm32,  .wasi,      .wasmModule, false, false⟩
def tdBareMetalRv32 : TargetDesc := ⟨.rv32,    .bareMetal, .elf32,      false, false⟩

/-- Compile-time target witness types mirroring Zed's static backend capabilities. -/
structure LinuxX64Target where
  desc  : TargetDesc
  hDesc : desc = tdLinuxX64
structure LinuxArm64Target where
  desc  : TargetDesc
  hDesc : desc = tdLinuxArm64
structure LinuxRv64Target where
  desc  : TargetDesc
  hDesc : desc = tdLinuxRv64
structure MacosArm64Target where
  desc  : TargetDesc
  hDesc : desc = tdMacosArm64
structure WindowsArm64Target where
  desc  : TargetDesc
  hDesc : desc = tdWindowsArm64
structure Wasm32WasiTarget where
  desc  : TargetDesc
  hDesc : desc = tdWasm32Wasi
structure BareMetalRv32Target where
  desc  : TargetDesc
  hDesc : desc = tdBareMetalRv32
structure LinuxStaticElfTarget where
  desc  : TargetDesc
  hOs   : desc.os = .linux
  hFmt  : desc.fmt = .elf64
  hZero : desc.zeroLibcElf64 = true
def LinuxX64Target.mkDefault   : LinuxX64Target   := ⟨tdLinuxX64,   rfl⟩
def LinuxArm64Target.mkDefault : LinuxArm64Target := ⟨tdLinuxArm64, rfl⟩
def LinuxRv64Target.mkDefault  : LinuxRv64Target  := ⟨tdLinuxRv64,  rfl⟩
def LinuxX64Target.toStaticElf (w : LinuxX64Target) : LinuxStaticElfTarget :=
  ⟨w.desc, by rw [w.hDesc]; rfl, by rw [w.hDesc]; rfl, by rw [w.hDesc]; rfl⟩
def LinuxArm64Target.toStaticElf (w : LinuxArm64Target) : LinuxStaticElfTarget :=
  ⟨w.desc, by rw [w.hDesc]; rfl, by rw [w.hDesc]; rfl, by rw [w.hDesc]; rfl⟩
def LinuxRv64Target.toStaticElf (w : LinuxRv64Target) : LinuxStaticElfTarget :=
  ⟨w.desc, by rw [w.hDesc]; rfl, by rw [w.hDesc]; rfl, by rw [w.hDesc]; rfl⟩
theorem witness_disjoint_arm64_macos (l : LinuxArm64Target) (m : MacosArm64Target) :
    l.desc ≠ m.desc := by rw [l.hDesc, m.hDesc]; decide
theorem witness_disjoint_arm64_windows (l : LinuxArm64Target) (w : WindowsArm64Target) :
    l.desc ≠ w.desc := by rw [l.hDesc, w.hDesc]; decide
theorem witness_disjoint_arm64_wasi (l : LinuxArm64Target) (w : Wasm32WasiTarget) :
    l.desc ≠ w.desc := by rw [l.hDesc, w.hDesc]; decide
theorem witness_disjoint_rv64_rv32 (r64 : LinuxRv64Target) (r32 : BareMetalRv32Target) :
    r64.desc ≠ r32.desc := by rw [r64.hDesc, r32.hDesc]; decide

/-! ## Section 2: Target-Indexed Capability Gates & Static Uncallability -/

/-- Type-level capability permitting raw OS syscall emission for target `td`. -/
inductive RawSyscallCap : TargetDesc → Type where
  | linuxX64   (w : LinuxX64Target)   : RawSyscallCap tdLinuxX64
  | linuxArm64 (w : LinuxArm64Target) : RawSyscallCap tdLinuxArm64
  | linuxRv64  (w : LinuxRv64Target)  : RawSyscallCap tdLinuxRv64

/-- Type-level capability permitting zero-libc static Linux ELF64 emission for `td`. -/
inductive ZeroLibcElfCap : TargetDesc → Type where
  | linuxX64   (w : LinuxX64Target)   : ZeroLibcElfCap tdLinuxX64
  | linuxArm64 (w : LinuxArm64Target) : ZeroLibcElfCap tdLinuxArm64
  | linuxRv64  (w : LinuxRv64Target)  : ZeroLibcElfCap tdLinuxRv64
def RawSyscallCap.toElfCap {td : TargetDesc} : RawSyscallCap td → ZeroLibcElfCap td
  | .linuxX64 w   => .linuxX64 w
  | .linuxArm64 w => .linuxArm64 w
  | .linuxRv64 w  => .linuxRv64 w
def ZeroLibcElfCap.toStaticElfTarget {td : TargetDesc} : ZeroLibcElfCap td → LinuxStaticElfTarget
  | .linuxX64 w   => w.toStaticElf
  | .linuxArm64 w => w.toStaticElf
  | .linuxRv64 w  => w.toStaticElf

/-- Unsupported OS targets cannot inhabit `RawSyscallCap` at the type level. -/
theorem macos_arm64_raw_syscall_uncallable : RawSyscallCap tdMacosArm64 → False := fun c => nomatch c
theorem macos_x64_raw_syscall_uncallable : RawSyscallCap tdMacosX64 → False := fun c => nomatch c
theorem windows_arm64_raw_syscall_uncallable : RawSyscallCap tdWindowsArm64 → False := fun c => nomatch c
theorem windows_x64_raw_syscall_uncallable : RawSyscallCap tdWindowsX64 → False := fun c => nomatch c
theorem wasi_raw_syscall_uncallable : RawSyscallCap tdWasm32Wasi → False := fun c => nomatch c
theorem bare_metal_rv32_raw_syscall_uncallable : RawSyscallCap tdBareMetalRv32 → False := fun c => nomatch c

/-- Unsupported OS targets cannot inhabit `ZeroLibcElfCap` at the type level. -/
theorem macos_arm64_elf_uncallable : ZeroLibcElfCap tdMacosArm64 → False := fun c => nomatch c
theorem windows_arm64_elf_uncallable : ZeroLibcElfCap tdWindowsArm64 → False := fun c => nomatch c
theorem wasi_elf_uncallable : ZeroLibcElfCap tdWasm32Wasi → False := fun c => nomatch c
theorem bare_metal_rv32_elf_uncallable : ZeroLibcElfCap tdBareMetalRv32 → False := fun c => nomatch c
theorem raw_syscall_cap_implies_linux {td : TargetDesc} (c : RawSyscallCap td) :
    td.os = .linux ∧ td.supportsRawSys = true ∧ td.fmt = .elf64 := by
  cases c <;> exact ⟨rfl, rfl, rfl⟩
theorem zero_libc_elf_cap_implies_linux_elf64 {td : TargetDesc} (c : ZeroLibcElfCap td) :
    td.os = .linux ∧ td.fmt = .elf64 ∧ td.zeroLibcElf64 = true := by
  cases c <;> exact ⟨rfl, rfl, rfl⟩
theorem non_linux_raw_syscall_uncallable {td : TargetDesc} (h : td.os ≠ .linux) :
    RawSyscallCap td → False := fun c => h (raw_syscall_cap_implies_linux c).1
theorem non_linux_elf_uncallable {td : TargetDesc} (h : td.os ≠ .linux) :
    ZeroLibcElfCap td → False := fun c => h (zero_libc_elf_cap_implies_linux_elf64 c).1
theorem raw_syscall_cap_iff_canonical_linux (td : TargetDesc) :
    Nonempty (RawSyscallCap td) ↔
      td = tdLinuxX64 ∨ td = tdLinuxArm64 ∨ td = tdLinuxRv64 := by
  constructor
  · rintro ⟨c⟩
    cases c
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨.linuxX64 LinuxX64Target.mkDefault⟩
    · exact ⟨.linuxArm64 LinuxArm64Target.mkDefault⟩
    · exact ⟨.linuxRv64 LinuxRv64Target.mkDefault⟩

/-- Fail-closed compile-time target capability acquisition. -/
def acquireRawSyscallCap (td : TargetDesc) : Option (RawSyscallCap td) :=
  if h1 : td = tdLinuxX64 then
    some (h1 ▸ RawSyscallCap.linuxX64 LinuxX64Target.mkDefault)
  else if h2 : td = tdLinuxArm64 then
    some (h2 ▸ RawSyscallCap.linuxArm64 LinuxArm64Target.mkDefault)
  else if h3 : td = tdLinuxRv64 then
    some (h3 ▸ RawSyscallCap.linuxRv64 LinuxRv64Target.mkDefault)
  else
    none
theorem acquireRawSyscallCap_none_of_non_linux {td : TargetDesc} (h : td.os ≠ .linux) :
    acquireRawSyscallCap td = none := by
  unfold acquireRawSyscallCap
  have h1 : td ≠ tdLinuxX64 := fun heq => h (by rw [heq]; rfl)
  have h2 : td ≠ tdLinuxArm64 := fun heq => h (by rw [heq]; rfl)
  have h3 : td ≠ tdLinuxRv64 := fun heq => h (by rw [heq]; rfl)
  simp [h1, h2, h3]
theorem acquireRawSyscallCap_some_iff (td : TargetDesc) :
    (acquireRawSyscallCap td).isSome = true ↔ Nonempty (RawSyscallCap td) := by
  rw [raw_syscall_cap_iff_canonical_linux]
  unfold acquireRawSyscallCap
  by_cases h1 : td = tdLinuxX64
  · subst h1; decide
  · by_cases h2 : td = tdLinuxArm64
    · subst h2; decide
    · by_cases h3 : td = tdLinuxRv64
      · subst h3; decide
      · simp [h1, h2, h3]

/-! ## Section 3: Raw Syscall Lowering & OS Kernel Operational Semantics -/

inductive SyscallInstr where
  | x64Syscall | arm64Svc0 | rv64Ecall
  deriving DecidableEq, Repr
def SyscallInstr.encoding : SyscallInstr → Nat
  | .x64Syscall => 0x0F05
  | .arm64Svc0  => 0xD4000001
  | .rv64Ecall  => 0x00000073
inductive LinuxSyscallId where
  | read | write | exitGroup | clockGettime | mmap
  deriving DecidableEq, Repr

/-- Exact Linux syscall numbers per ISA (`x86_64` vs `asm-generic` for ARM64/RV64). -/
def linuxSyscallNr : Isa → LinuxSyscallId → Nat
  | .x86_64, .read         => 0
  | .x86_64, .write        => 1
  | .x86_64, .mmap         => 9
  | .x86_64, .clockGettime => 228
  | .x86_64, .exitGroup    => 231
  | _,       .read         => 63
  | _,       .write        => 64
  | _,       .exitGroup    => 94
  | _,       .clockGettime => 113
  | _,       .mmap         => 222
def expectedSyscallInstr : Isa → Option SyscallInstr
  | .x86_64  => some .x64Syscall
  | .aarch64 => some .arm64Svc0
  | .rv64    => some .rv64Ecall
  | .rv32    => none
  | .wasm32  => none

/-- Architectural syscall-number register index (`rax=0`, `x8=8`, `a7=17`). -/
def expectedNrReg : Isa → Option Nat
  | .x86_64  => some 0
  | .aarch64 => some 8
  | .rv64    => some 17
  | .rv32    => none
  | .wasm32  => none
structure LoweredSyscall where
  instr    : SyscallInstr
  encoding : Nat
  nr       : Nat
  nrReg    : Nat
  argc     : Nat
  deriving DecidableEq, Repr

/-- Witness-gated total raw syscall lowerer: zero `#rawSyscallUnsupported` error paths. -/
def emitRawSyscall {td : TargetDesc} (cap : RawSyscallCap td)
    (id : LinuxSyscallId) (argc : Nat) : LoweredSyscall :=
  match cap with
  | .linuxX64 _   => ⟨.x64Syscall, SyscallInstr.x64Syscall.encoding, linuxSyscallNr .x86_64 id, 0, argc⟩
  | .linuxArm64 _ => ⟨.arm64Svc0, SyscallInstr.arm64Svc0.encoding, linuxSyscallNr .aarch64 id, 8, argc⟩
  | .linuxRv64 _  => ⟨.rv64Ecall, SyscallInstr.rv64Ecall.encoding, linuxSyscallNr .rv64 id, 17, argc⟩
inductive LegacyErr where | rawSyscallUnsupported deriving DecidableEq, Repr

/-- Legacy dynamic-error emitter retained solely to prove parity & error-path elimination. -/
def legacyEmitRawSyscall (td : TargetDesc) (id : LinuxSyscallId) (argc : Nat) :
    Except LegacyErr LoweredSyscall :=
  match acquireRawSyscallCap td with
  | some cap => Except.ok (emitRawSyscall cap id argc)
  | none     => Except.error .rawSyscallUnsupported
inductive TrapReason where
  | osRejectsRawSyscall | isaInstrMismatch | badEncoding | badNrReg | tooManyArgs
  deriving DecidableEq, Repr
inductive KernelOutcome where
  | ok (syscallNr : Nat)
  | trap (reason : TrapReason)
  deriving DecidableEq, Repr

/-- Operational OS kernel ABI verifier & dispatcher for a lowered raw syscall. -/
def execSyscallOnTarget (td : TargetDesc) (ls : LoweredSyscall) : KernelOutcome :=
  if td.os ≠ .linux ∨ td.supportsRawSys = false then
    .trap .osRejectsRawSyscall
  else if expectedSyscallInstr td.isa ≠ some ls.instr then
    .trap .isaInstrMismatch
  else if ls.encoding ≠ ls.instr.encoding then
    .trap .badEncoding
  else if expectedNrReg td.isa ≠ some ls.nrReg then
    .trap .badNrReg
  else if ls.argc > 6 then
    .trap .tooManyArgs
  else
    .ok ls.nr
theorem emitRawSyscall_abi_match {td : TargetDesc} (cap : RawSyscallCap td)
    (id : LinuxSyscallId) (argc : Nat) :
    let ls := emitRawSyscall cap id argc
    expectedSyscallInstr td.isa = some ls.instr ∧
    ls.encoding = ls.instr.encoding ∧
    expectedNrReg td.isa = some ls.nrReg ∧
    ls.nr = linuxSyscallNr td.isa id ∧
    ls.argc = argc := by
  cases cap <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Core Soundness Theorem (Syscall Fault-Freedom)**: Every witness-gated raw syscall
    with `argc ≤ 6` executes fault-free on its target Linux kernel with exact ABI nr. -/
theorem emitRawSyscall_never_traps {td : TargetDesc} (cap : RawSyscallCap td)
    (id : LinuxSyscallId) (argc : Nat) (hArgc : argc ≤ 6) :
    execSyscallOnTarget td (emitRawSyscall cap id argc) =
      .ok (linuxSyscallNr td.isa id) := by
  have hNotGt : ¬ (argc > 6) := by omega
  cases cap <;>
    simp [execSyscallOnTarget, emitRawSyscall, tdLinuxX64, tdLinuxArm64, tdLinuxRv64,
      expectedSyscallInstr, expectedNrReg, SyscallInstr.encoding, hNotGt]

/-- **Exact Parity Theorem**: On any target with a `RawSyscallCap`, the legacy emitter
    always returns `.ok` with the exact result of `emitRawSyscall`. -/
theorem static_vs_legacy_syscall_parity {td : TargetDesc} (cap : RawSyscallCap td)
    (id : LinuxSyscallId) (argc : Nat) :
    legacyEmitRawSyscall td id argc = Except.ok (emitRawSyscall cap id argc) := by
  cases cap <;>
    simp [legacyEmitRawSyscall, acquireRawSyscallCap, emitRawSyscall,
      tdLinuxX64, tdLinuxArm64, tdLinuxRv64]
theorem legacy_rejects_non_linux {td : TargetDesc} (h : td.os ≠ .linux)
    (id : LinuxSyscallId) (argc : Nat) :
    legacyEmitRawSyscall td id argc = Except.error .rawSyscallUnsupported := by
  simp [legacyEmitRawSyscall, acquireRawSyscallCap_none_of_non_linux h]

/-! ## Section 4: Zero-Libc Static Linux ELF64 Emitter & Loader Soundness -/

def emX86_64         : Nat := 62
def emAarch64        : Nat := 183
def emRiscv          : Nat := 243
def staticElfBaseVa  : Nat := 0x400000
def staticElfCodeOff : Nat := 176
def maxStaticPayload : Nat := 16777216
inductive PhdrKind where
  | ptLoad | ptGnuStack | ptInterp | ptDynamic
  deriving DecidableEq, Repr
inductive SegmentFlags where
  | pfR | pfRX | pfRW | pfRWX
  deriving DecidableEq, Repr
structure Elf64Image where
  eMachine   : Nat
  baseVa     : Nat
  entryVa    : Nat
  phdrs      : List (PhdrKind × SegmentFlags)
  codeSize   : Nat
  maxPayload : Nat
  deriving DecidableEq, Repr
def expectedElfMachine : Isa → Option Nat
  | .x86_64  => some emX86_64
  | .aarch64 => some emAarch64
  | .rv64    => some emRiscv
  | .rv32    => none
  | .wasm32  => none

/-- Witness-gated zero-libc static Linux ELF64 emitter. -/
def emitZeroLibcElf {td : TargetDesc} (cap : ZeroLibcElfCap td) (codeSize : Nat) : Elf64Image :=
  let mach :=
    match cap with
    | .linuxX64 _   => emX86_64
    | .linuxArm64 _ => emAarch64
    | .linuxRv64 _  => emRiscv
  { eMachine   := mach
    baseVa     := staticElfBaseVa
    entryVa    := staticElfBaseVa + staticElfCodeOff
    phdrs      := [(.ptLoad, .pfRX), (.ptLoad, .pfRW), (.ptGnuStack, .pfRW)]
    codeSize   := codeSize
    maxPayload := maxStaticPayload }
def isWxClean (phdrs : List (PhdrKind × SegmentFlags)) : Bool :=
  phdrs.all (fun p => p.2 != .pfRWX)
def isZeroLibcPhdrs (phdrs : List (PhdrKind × SegmentFlags)) : Bool :=
  phdrs.all (fun p => p.1 != .ptInterp && p.1 != .ptDynamic)
inductive LoaderReject where
  | wrongOsOrFormat | wrongMachine | wxViolation | dynamicLinkerPresent | invalidPayloadSize
  deriving DecidableEq, Repr
inductive LoaderOutcome where
  | loaded (entryVa : Nat)
  | rejected (reason : LoaderReject)
  deriving DecidableEq, Repr

/-- Operational Linux static ELF64 loader verifier enforcing format, machine, W^X, and zero-libc. -/
def loadElfOnTarget (td : TargetDesc) (img : Elf64Image) : LoaderOutcome :=
  if td.os ≠ .linux ∨ td.fmt ≠ .elf64 ∨ td.zeroLibcElf64 = false then
    .rejected .wrongOsOrFormat
  else if expectedElfMachine td.isa ≠ some img.eMachine then
    .rejected .wrongMachine
  else if isWxClean img.phdrs = false then
    .rejected .wxViolation
  else if isZeroLibcPhdrs img.phdrs = false then
    .rejected .dynamicLinkerPresent
  else if img.codeSize = 0 ∨ img.codeSize > img.maxPayload then
    .rejected .invalidPayloadSize
  else
    .loaded img.entryVa
theorem emitZeroLibcElf_wx_and_zero_libc {td : TargetDesc} (cap : ZeroLibcElfCap td)
    (codeSize : Nat) :
    let img := emitZeroLibcElf cap codeSize
    isWxClean img.phdrs = true ∧ isZeroLibcPhdrs img.phdrs = true := by
  cases cap <;> exact ⟨rfl, rfl⟩

/-- **Core Soundness Theorem (Zero-Libc ELF64 Loading)**: Every witness-gated static
    ELF64 image with a non-empty bounded payload loads cleanly on its target Linux kernel. -/
theorem emitZeroLibcElf_loader_sound {td : TargetDesc} (cap : ZeroLibcElfCap td)
    (codeSize : Nat) (hPos : 0 < codeSize) (hBound : codeSize ≤ maxStaticPayload) :
    loadElfOnTarget td (emitZeroLibcElf cap codeSize) =
      .loaded (staticElfBaseVa + staticElfCodeOff) := by
  have hNe0 : codeSize ≠ 0 := by omega
  have hNotGt : ¬ (codeSize > maxStaticPayload) := by omega
  cases cap <;>
    simp [loadElfOnTarget, emitZeroLibcElf, tdLinuxX64, tdLinuxArm64, tdLinuxRv64,
      expectedElfMachine, isWxClean, isZeroLibcPhdrs, hNe0, hNotGt]

/-- **End-to-End Composed Soundness**: A single `RawSyscallCap td` simultaneously
    authorizes fault-free raw syscall execution and fault-free zero-libc ELF64 loading. -/
theorem end_to_end_target_witness_sound {td : TargetDesc} (cap : RawSyscallCap td)
    (id : LinuxSyscallId) (argc codeSize : Nat)
    (hArgc : argc ≤ 6) (hPos : 0 < codeSize) (hBound : codeSize ≤ maxStaticPayload) :
    execSyscallOnTarget td (emitRawSyscall cap id argc) = .ok (linuxSyscallNr td.isa id) ∧
    loadElfOnTarget td (emitZeroLibcElf cap.toElfCap codeSize) =
      .loaded (staticElfBaseVa + staticElfCodeOff) :=
  ⟨emitRawSyscall_never_traps cap id argc hArgc,
   emitZeroLibcElf_loader_sound cap.toElfCap codeSize hPos hBound⟩

/-! ## Section 5: Positive Witnesses & Negative-Control Counterexamples -/

theorem pos_linux_x64_write_and_elf :
    let cap := RawSyscallCap.linuxX64 LinuxX64Target.mkDefault
    execSyscallOnTarget tdLinuxX64 (emitRawSyscall cap .write 3) = .ok 1 ∧
    loadElfOnTarget tdLinuxX64 (emitZeroLibcElf cap.toElfCap 512) = .loaded (0x400000 + 176) := by
  decide
theorem pos_linux_arm64_clock_and_elf :
    let cap := RawSyscallCap.linuxArm64 LinuxArm64Target.mkDefault
    execSyscallOnTarget tdLinuxArm64 (emitRawSyscall cap .clockGettime 2) = .ok 113 ∧
    loadElfOnTarget tdLinuxArm64 (emitZeroLibcElf cap.toElfCap 1024) = .loaded (0x400000 + 176) := by
  decide
theorem pos_linux_rv64_exit_and_elf :
    let cap := RawSyscallCap.linuxRv64 LinuxRv64Target.mkDefault
    execSyscallOnTarget tdLinuxRv64 (emitRawSyscall cap .exitGroup 1) = .ok 94 ∧
    loadElfOnTarget tdLinuxRv64 (emitZeroLibcElf cap.toElfCap 256) = .loaded (0x400000 + 176) := by
  decide
/-- CE1: Bypassing `RawSyscallCap` to run ARM64 `svc #0` on macOS ARM64 traps. -/
theorem neg_ctrl_macos_arm64_traps :
    let ls := emitRawSyscall (.linuxArm64 LinuxArm64Target.mkDefault) .write 3
    execSyscallOnTarget tdMacosArm64 ls = .trap .osRejectsRawSyscall := by decide
/-- CE2: Bypassing `RawSyscallCap` to run ARM64 `svc #0` on Windows ARM64 traps. -/
theorem neg_ctrl_windows_arm64_traps :
    let ls := emitRawSyscall (.linuxArm64 LinuxArm64Target.mkDefault) .write 3
    execSyscallOnTarget tdWindowsArm64 ls = .trap .osRejectsRawSyscall := by decide
/-- CE3: Bypassing `RawSyscallCap` to run a raw syscall on WASI traps. -/
theorem neg_ctrl_wasi_traps :
    let ls := emitRawSyscall (.linuxX64 LinuxX64Target.mkDefault) .exitGroup 1
    execSyscallOnTarget tdWasm32Wasi ls = .trap .osRejectsRawSyscall := by decide
/-- CE4: Conflating bare-metal RV32 with `LinuxRv64Target` traps on Linux syscall execution. -/
theorem neg_ctrl_rv32_bare_metal_traps :
    let ls := emitRawSyscall (.linuxRv64 LinuxRv64Target.mkDefault) .write 3
    execSyscallOnTarget tdBareMetalRv32 ls = .trap .osRejectsRawSyscall := by decide
/-- CE5: Cross-ISA syscall dispatch (`x86_64` syscall on Linux ARM64) traps on ISA mismatch. -/
theorem neg_ctrl_cross_isa_mismatch_traps :
    let ls := emitRawSyscall (.linuxX64 LinuxX64Target.mkDefault) .write 3
    execSyscallOnTarget tdLinuxArm64 ls = .trap .isaInstrMismatch := by decide
/-- CE6: Dropping the `argc ≤ 6` ABI precondition traps with `.tooManyArgs`. -/
theorem neg_ctrl_argc_gt_6_traps :
    let ls := emitRawSyscall (.linuxArm64 LinuxArm64Target.mkDefault) .mmap 7
    execSyscallOnTarget tdLinuxArm64 ls = .trap .tooManyArgs := by decide
/-- CE7: Bypassing `ZeroLibcElfCap` to load a Linux ARM64 ELF64 on macOS ARM64 is rejected. -/
theorem neg_ctrl_elf_on_macos_rejected :
    let img := emitZeroLibcElf (.linuxArm64 LinuxArm64Target.mkDefault) 512
    loadElfOnTarget tdMacosArm64 img = .rejected .wrongOsOrFormat := by decide
/-- CE8: Violating W^X (`pfRWX`) or zero-libc (`ptInterp`) causes loader rejection even on Linux. -/
theorem neg_ctrl_elf_rwx_and_interp_rejected :
    let baseImg := emitZeroLibcElf (.linuxArm64 LinuxArm64Target.mkDefault) 512
    let rwxImg := { baseImg with phdrs := [(.ptLoad, .pfRWX)] }
    let dynImg := { baseImg with phdrs := [(.ptLoad, .pfRX), (.ptInterp, .pfR)] }
    loadElfOnTarget tdLinuxArm64 rwxImg = .rejected .wxViolation ∧
    loadElfOnTarget tdLinuxArm64 dynImg = .rejected .dynamicLinkerPresent := by decide

end ZedVerify.StaticTargetWitnessSyscallUncallabilitySound
