/-
  Wave w91 — Zero-Trust Lean 4 Formal Soundness Proof (`w91_lean_09_mcu_static_gate`)
  Repository: ZedPL/zedc
  Module: verify/lean/w91/StaticTargetSyscallGateSound.lean

  Type-Level Non-Reachability Proof for Static Target-Gated Linux & MCU Raw Syscalls:
  Formalizes compile-time target capability gating across Linux, bare-metal MCU, desktop,
  WASI, and GPU targets, proving that target-gated Linux and MCU raw syscall capabilities
  are statically uncallable and dynamically unreachable on unsupported OS/ISA targets.

  Contents:
    1. Concrete target universe (`Isa`, `OsEnv`, `Target`), syscall domains
       (`SyscallDomain`), exact ISA trap encodings, and ABI register/arity contracts.
    2. Target-indexed capability gate type family (`SyscallGate : Target → SyscallDomain → Type`),
       decidable support characterization (`Nonempty (SyscallGate t d) ↔ supportsSyscall t d = true`),
       canonical proof uniqueness (`SyscallGate` subsingleton), and total fail-closed acquisition.
    3. Type-level uncallability theorems (`SyscallGate t d → False`) for macOS, Windows,
       WASI, GPU kernels, cross-domain Linux/MCU mismatches, cross-ISA mismatches, and
       unsupported Linux/MCU ISA pairings.
    4. Typed IR (`Expr`) with compile-time `targetDispatch` gating, static dead-branch
       specialization (`specializeForTarget`), and static capability-and-arity typing
       (`WellTyped`).
    5. Small-step operational semantics (`Step`, `Steps`) with explicit hardware trap states
       (`.ok`, `.illegalSyscallTrap`, `.arityFault`), proving single-step preservation,
       multi-step type-level non-reachability of trap states, and syscall-log soundness.
    6. Interprocedural call-graph reachability closure (`ReachableFn`) proving that no
       function reachable from a well-typed entry point on an unsupported OS/ISA target
       can ever invoke a Linux or MCU raw syscall.
    7. Concrete executable witnesses (`decide`/`rfl`) and 8 negative-control counterexample
       theorems demonstrating that every static gate precondition is strictly necessary.

  Pure core Lean 4 (zero external imports, zero unfinished proofs, zero custom axioms).
  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/w91/StaticTargetSyscallGateSound.lean
-/

namespace ZedVerify.W91.StaticTargetSyscallGateSound

/-! ============================================================================
    Section 1: Target Universe, Syscall Domains, ISA Encodings, and ABI Specs
    ============================================================================ -/

/-- Instruction set architectures targeted by ZedPL native, MCU, WebAssembly, and GPU backends. -/
inductive Isa where
  | x86_64
  | aarch64
  | rv64
  | rv32
  | thumb2
  | avr8
  | wasm32
  | ptx
  | spirv
  deriving DecidableEq, Repr

/-- Operating system or execution environment targeted by a compilation unit. -/
inductive OsEnv where
  | linux
  | bareMetalMcu
  | macos
  | windows
  | wasi
  | gpuKernel
  deriving DecidableEq, Repr

/-- A concrete compilation target pairing an ISA with an OS/execution environment. -/
structure Target where
  isa : Isa
  os  : OsEnv
  deriving DecidableEq, Repr

/-- Raw syscall/supervisor trap domains gated by compile-time target capabilities. -/
inductive SyscallDomain where
  | linuxRaw (isa : Isa)
  | mcuTrap  (isa : Isa)
  deriving DecidableEq, Repr

/-- Machine-level trap instruction opcode and byte width. -/
structure TrapEncoding where
  mnemonic  : String
  opcodeHex : Nat
  byteWidth : Nat
  deriving DecidableEq, Repr

/-- Hardware register and argument-arity specification for a syscall/trap ABI. -/
structure SyscallAbiSpec where
  sysnoReg : String
  retReg   : String
  maxArgs  : Nat
  encoding : TrapEncoding
  deriving DecidableEq, Repr

/-- Canonical ABI specification for each supported Linux or MCU raw syscall domain. -/
def abiSpec : SyscallDomain → Option SyscallAbiSpec
  | .linuxRaw .x86_64  => some ⟨"rax", "rax", 6, ⟨"syscall", 0x0F05, 2⟩⟩
  | .linuxRaw .aarch64 => some ⟨"x8",  "x0",  6, ⟨"svc #0",  0xD4000001, 4⟩⟩
  | .linuxRaw .rv64    => some ⟨"a7",  "a0",  6, ⟨"ecall",   0x00000073, 4⟩⟩
  | .mcuTrap  .thumb2  => some ⟨"r7",  "r0",  4, ⟨"svc #0",  0xDF00, 2⟩⟩
  | .mcuTrap  .rv32    => some ⟨"a7",  "a0",  4, ⟨"ecall",   0x00000073, 4⟩⟩
  | .mcuTrap  .avr8    => some ⟨"r24", "r24", 2, ⟨"break",   0x9598, 2⟩⟩
  | _                  => none

/-- Maximum argument arity allowed by a domain (0 if unsupported). -/
def maxArgsFor (d : SyscallDomain) : Nat :=
  match abiSpec d with
  | some spec => spec.maxArgs
  | none      => 0

/-- Canonical target constants covering supported and unsupported OS/ISA combinations. -/
def targetLinuxX64     : Target := ⟨.x86_64,  .linux⟩
def targetLinuxArm64   : Target := ⟨.aarch64, .linux⟩
def targetLinuxRv64    : Target := ⟨.rv64,    .linux⟩
def targetMcuThumb2    : Target := ⟨.thumb2,  .bareMetalMcu⟩
def targetMcuRv32      : Target := ⟨.rv32,    .bareMetalMcu⟩
def targetMcuAvr8      : Target := ⟨.avr8,    .bareMetalMcu⟩
def targetMacosX64     : Target := ⟨.x86_64,  .macos⟩
def targetMacosArm64   : Target := ⟨.aarch64, .macos⟩
def targetWindowsX64   : Target := ⟨.x86_64,  .windows⟩
def targetWindowsArm64 : Target := ⟨.aarch64, .windows⟩
def targetWasiWasm32   : Target := ⟨.wasm32,  .wasi⟩
def targetGpuPtx       : Target := ⟨.ptx,     .gpuKernel⟩
def targetGpuSpirv     : Target := ⟨.spirv,   .gpuKernel⟩

/-- Decidable hardware support relation for `(Target, SyscallDomain)` pairs. -/
def supportsSyscall (t : Target) (d : SyscallDomain) : Bool :=
  match t, d with
  | ⟨.x86_64,  .linux⟩,        .linuxRaw .x86_64  => true
  | ⟨.aarch64, .linux⟩,        .linuxRaw .aarch64 => true
  | ⟨.rv64,    .linux⟩,        .linuxRaw .rv64    => true
  | ⟨.thumb2,  .bareMetalMcu⟩, .mcuTrap  .thumb2  => true
  | ⟨.rv32,    .bareMetalMcu⟩, .mcuTrap  .rv32    => true
  | ⟨.avr8,    .bareMetalMcu⟩, .mcuTrap  .avr8    => true
  | _,                         _                  => false

theorem supportsSyscall_has_abi (t : Target) (d : SyscallDomain)
    (h : supportsSyscall t d = true) : (abiSpec d).isSome = true := by
  cases t with
  | mk isa os =>
    cases isa <;> cases os <;> cases d with
    | linuxRaw disa => cases disa <;> simp [supportsSyscall, abiSpec] at h ⊢
    | mcuTrap disa  => cases disa <;> simp [supportsSyscall, abiSpec] at h ⊢

/-! ============================================================================
    Section 2: Target-Indexed Capability Gate Type Family & Characterization
    ============================================================================ -/

/--
  Compile-time target-indexed capability witness `SyscallGate t d`.
  A value of `SyscallGate t d` can only be constructed when `t` natively supports
  the raw syscall or MCU supervisor trap domain `d`. On every unsupported OS or ISA,
  the type is provably uninhabited.
-/
inductive SyscallGate : Target → SyscallDomain → Type where
  | linuxX64   : SyscallGate targetLinuxX64   (.linuxRaw .x86_64)
  | linuxArm64 : SyscallGate targetLinuxArm64 (.linuxRaw .aarch64)
  | linuxRv64  : SyscallGate targetLinuxRv64  (.linuxRaw .rv64)
  | mcuThumb2  : SyscallGate targetMcuThumb2  (.mcuTrap  .thumb2)
  | mcuRv32    : SyscallGate targetMcuRv32    (.mcuTrap  .rv32)
  | mcuAvr8    : SyscallGate targetMcuAvr8    (.mcuTrap  .avr8)
  deriving DecidableEq, Repr

/-- Every inhabited `SyscallGate t d` implies `supportsSyscall t d = true`. -/
theorem gate_implies_supported {t : Target} {d : SyscallDomain}
    (g : SyscallGate t d) : supportsSyscall t d = true := by
  cases g <;> rfl

/-- Total, fail-closed compile-time gate acquisition function. -/
def acquireGate (t : Target) (d : SyscallDomain) : Option (SyscallGate t d) :=
  match t, d with
  | ⟨.x86_64,  .linux⟩,        .linuxRaw .x86_64  => some .linuxX64
  | ⟨.aarch64, .linux⟩,        .linuxRaw .aarch64 => some .linuxArm64
  | ⟨.rv64,    .linux⟩,        .linuxRaw .rv64    => some .linuxRv64
  | ⟨.thumb2,  .bareMetalMcu⟩, .mcuTrap  .thumb2  => some .mcuThumb2
  | ⟨.rv32,    .bareMetalMcu⟩, .mcuTrap  .rv32    => some .mcuRv32
  | ⟨.avr8,    .bareMetalMcu⟩, .mcuTrap  .avr8    => some .mcuAvr8
  | _,                         _                  => none

/-- Completeness of `acquireGate`: every supported `(t, d)` yields a gate witness. -/
theorem supported_implies_acquireGate {t : Target} {d : SyscallDomain}
    (h : supportsSyscall t d = true) : ∃ g : SyscallGate t d, acquireGate t d = some g := by
  cases t with
  | mk isa os =>
    cases isa <;> cases os <;> cases d with
    | linuxRaw disa =>
      cases disa <;> simp [supportsSyscall] at h
      all_goals exact ⟨_, rfl⟩
    | mcuTrap disa =>
      cases disa <;> simp [supportsSyscall] at h
      all_goals exact ⟨_, rfl⟩

/-- Soundness of `acquireGate`: returning `some g` implies hardware support. -/
theorem acquireGate_some_implies_supported {t : Target} {d : SyscallDomain}
    {g : SyscallGate t d} (_h : acquireGate t d = some g) :
    supportsSyscall t d = true :=
  gate_implies_supported g

/-- Exact biconditional characterization of `SyscallGate` inhabitance. -/
theorem nonempty_gate_iff_supported (t : Target) (d : SyscallDomain) :
    Nonempty (SyscallGate t d) ↔ supportsSyscall t d = true := by
  constructor
  · rintro ⟨g⟩
    exact gate_implies_supported g
  · intro h
    obtain ⟨g, _⟩ := supported_implies_acquireGate h
    exact ⟨g⟩

/-- Canonical uniqueness: any two gate witnesses for the same `(t, d)` are equal. -/
theorem gate_subsingleton {t : Target} {d : SyscallDomain}
    (g1 g2 : SyscallGate t d) : g1 = g2 := by
  cases g1 <;> cases g2 <;> rfl

/-- Extract the exact verified ABI specification directly from a `SyscallGate`. -/
def gateAbiSpec {t : Target} {d : SyscallDomain} : SyscallGate t d → SyscallAbiSpec
  | .linuxX64   => ⟨"rax", "rax", 6, ⟨"syscall", 0x0F05, 2⟩⟩
  | .linuxArm64 => ⟨"x8",  "x0",  6, ⟨"svc #0",  0xD4000001, 4⟩⟩
  | .linuxRv64  => ⟨"a7",  "a0",  6, ⟨"ecall",   0x00000073, 4⟩⟩
  | .mcuThumb2  => ⟨"r7",  "r0",  4, ⟨"svc #0",  0xDF00, 2⟩⟩
  | .mcuRv32    => ⟨"a7",  "a0",  4, ⟨"ecall",   0x00000073, 4⟩⟩
  | .mcuAvr8    => ⟨"r24", "r24", 2, ⟨"break",   0x9598, 2⟩⟩

/-- `gateAbiSpec` agrees identically with the partial table `abiSpec`. -/
theorem gateAbiSpec_agrees {t : Target} {d : SyscallDomain} (g : SyscallGate t d) :
    abiSpec d = some (gateAbiSpec g) := by
  cases g <;> rfl

/-! ============================================================================
    Section 3: Type-Level Uncallability Theorems (`SyscallGate t d → False`)
    ============================================================================ -/

/-- No raw Linux or MCU syscall gate is inhabitable on macOS (for any ISA). -/
theorem uncallable_on_macos (isa : Isa) (d : SyscallDomain) :
    SyscallGate ⟨isa, .macos⟩ d → False := by
  intro g
  have h := gate_implies_supported g
  cases isa <;> cases d with
  | linuxRaw disa => cases disa <;> simp [supportsSyscall] at h
  | mcuTrap disa  => cases disa <;> simp [supportsSyscall] at h

/-- No raw Linux or MCU syscall gate is inhabitable on Windows (for any ISA). -/
theorem uncallable_on_windows (isa : Isa) (d : SyscallDomain) :
    SyscallGate ⟨isa, .windows⟩ d → False := by
  intro g
  have h := gate_implies_supported g
  cases isa <;> cases d with
  | linuxRaw disa => cases disa <;> simp [supportsSyscall] at h
  | mcuTrap disa  => cases disa <;> simp [supportsSyscall] at h

/-- No raw Linux or MCU syscall gate is inhabitable on WASI (for any ISA). -/
theorem uncallable_on_wasi (isa : Isa) (d : SyscallDomain) :
    SyscallGate ⟨isa, .wasi⟩ d → False := by
  intro g
  have h := gate_implies_supported g
  cases isa <;> cases d with
  | linuxRaw disa => cases disa <;> simp [supportsSyscall] at h
  | mcuTrap disa  => cases disa <;> simp [supportsSyscall] at h

/-- No raw Linux or MCU syscall gate is inhabitable on GPU kernels (PTX/SPIR-V/any ISA). -/
theorem uncallable_on_gpu (isa : Isa) (d : SyscallDomain) :
    SyscallGate ⟨isa, .gpuKernel⟩ d → False := by
  intro g
  have h := gate_implies_supported g
  cases isa <;> cases d with
  | linuxRaw disa => cases disa <;> simp [supportsSyscall] at h
  | mcuTrap disa  => cases disa <;> simp [supportsSyscall] at h

/-- Cross-domain uncallability: Linux targets cannot inhabit bare-metal MCU trap gates. -/
theorem uncallable_mcuTrap_on_linux (isa disa : Isa) :
    SyscallGate ⟨isa, .linux⟩ (.mcuTrap disa) → False := by
  intro g
  have h := gate_implies_supported g
  cases isa <;> cases disa <;> simp [supportsSyscall] at h

/-- Cross-domain uncallability: Bare-metal MCU targets cannot inhabit Linux raw syscall gates. -/
theorem uncallable_linuxRaw_on_mcu (isa disa : Isa) :
    SyscallGate ⟨isa, .bareMetalMcu⟩ (.linuxRaw disa) → False := by
  intro g
  have h := gate_implies_supported g
  cases isa <;> cases disa <;> simp [supportsSyscall] at h

/-- Cross-ISA uncallability: a target cannot inhabit a Linux gate for a different ISA. -/
theorem uncallable_cross_isa_linux {isa disa : Isa} {os : OsEnv}
    (hne : isa ≠ disa) : SyscallGate ⟨isa, os⟩ (.linuxRaw disa) → False := by
  intro g
  cases g <;> exact hne rfl

/-- Cross-ISA uncallability: a target cannot inhabit an MCU trap gate for a different ISA. -/
theorem uncallable_cross_isa_mcu {isa disa : Isa} {os : OsEnv}
    (hne : isa ≠ disa) : SyscallGate ⟨isa, os⟩ (.mcuTrap disa) → False := by
  intro g
  cases g <;> exact hne rfl

/-- Unsupported Linux ISAs (e.g., MCU/Wasm/GPU ISAs) cannot inhabit any Linux syscall gate. -/
theorem uncallable_linux_on_non_linux_isa (d : SyscallDomain)
    (isa : Isa)
    (hnon : isa = .rv32 ∨ isa = .thumb2 ∨ isa = .avr8 ∨ isa = .wasm32 ∨ isa = .ptx ∨ isa = .spirv) :
    SyscallGate ⟨isa, .linux⟩ d → False := by
  intro g
  have h := gate_implies_supported g
  rcases hnon with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases d with
    | linuxRaw disa => cases disa <;> simp [supportsSyscall] at h
    | mcuTrap disa  => cases disa <;> simp [supportsSyscall] at h

/-- Unsupported MCU ISAs (64-bit desktop/server/Wasm/GPU ISAs) cannot inhabit any MCU gate. -/
theorem uncallable_mcu_on_non_mcu_isa (d : SyscallDomain)
    (isa : Isa)
    (hnon : isa = .x86_64 ∨ isa = .aarch64 ∨ isa = .rv64 ∨ isa = .wasm32 ∨ isa = .ptx ∨ isa = .spirv) :
    SyscallGate ⟨isa, .bareMetalMcu⟩ d → False := by
  intro g
  have h := gate_implies_supported g
  rcases hnon with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases d with
    | linuxRaw disa => cases disa <;> simp [supportsSyscall] at h
    | mcuTrap disa  => cases disa <;> simp [supportsSyscall] at h

/--
  Master static uncallability theorem: any target-gated API function taking a
  `SyscallGate t d` argument is vacuously uncallable whenever `supportsSyscall t d = false`.
-/
theorem api_uncallable_when_unsupported {α : Type} {t : Target} {d : SyscallDomain}
    (hunsup : supportsSyscall t d = false)
    (_api : SyscallGate t d → α) :
    SyscallGate t d → False := by
  intro g
  have hsup := gate_implies_supported g
  rw [hsup] at hunsup
  exact Bool.noConfusion hunsup

/-! ============================================================================
    Section 4: Target-Gated Typed IR, Static Specialization, and Well-Typedness
    ============================================================================ -/

/--
  Core expression IR with compile-time `targetDispatch` gating and raw syscall invocation.
  - `constInt n`: integer literal value
  - `add e1 e2`: pure addition
  - `seq e1 e2`: sequential evaluation (evaluates `e1`, discards result, evaluates `e2`)
  - `branch cond tBranch fBranch`: runtime conditional (`cond ≠ 0` takes `tBranch`)
  - `targetDispatch req d tBranch fBranch`: compile-time static target gate; `tBranch`
    is only live when compiling for `req` with `supportsSyscall req d = true`, and grants
    capability `d` inside `tBranch`
  - `invokeRawSyscall d sysno args`: raw Linux or MCU syscall trap instruction
-/
inductive Expr where
  | constInt         (n : Nat)
  | add              (e1 e2 : Expr)
  | seq              (e1 e2 : Expr)
  | branch           (cond tBranch fBranch : Expr)
  | targetDispatch   (req : Target) (d : SyscallDomain) (tBranch fBranch : Expr)
  | invokeRawSyscall (d : SyscallDomain) (sysno : Nat) (args : List Nat)
  deriving DecidableEq, Repr

/-- Predicate stating an expression is a reduced value. -/
def Expr.isValue : Expr → Bool
  | .constInt _ => true
  | _           => false

/--
  Static capability-and-arity typing judgment `WellTyped target caps e`.
  Every live `invokeRawSyscall d sysno args` must:
    1. Hold capability `d` in the lexical capability set `caps`,
    2. Inhabit `SyscallGate target d` (type-level target gate), and
    3. Satisfy the ABI argument-count bound `args.length ≤ maxArgsFor d`.
  At a `targetDispatch req d tBranch fBranch` node:
    - If `req = target` and `supportsSyscall target d = true`, `tBranch` is type-checked
      with `d :: caps` and `fBranch` is type-checked with `caps`.
    - Otherwise, `tBranch` is statically dead on `target` (never lowered or executed),
      and only `fBranch` must be well-typed under `caps`.
-/
inductive WellTyped (target : Target) : List SyscallDomain → Expr → Prop where
  | constInt {caps : List SyscallDomain} (n : Nat) :
      WellTyped target caps (.constInt n)
  | add {caps : List SyscallDomain} {e1 e2 : Expr}
      (h1 : WellTyped target caps e1)
      (h2 : WellTyped target caps e2) :
      WellTyped target caps (.add e1 e2)
  | seq {caps : List SyscallDomain} {e1 e2 : Expr}
      (h1 : WellTyped target caps e1)
      (h2 : WellTyped target caps e2) :
      WellTyped target caps (.seq e1 e2)
  | branch {caps : List SyscallDomain} {c t f : Expr}
      (hc : WellTyped target caps c)
      (ht : WellTyped target caps t)
      (hf : WellTyped target caps f) :
      WellTyped target caps (.branch c t f)
  | targetDispatchMatch {caps : List SyscallDomain} {req : Target} {d : SyscallDomain}
      {t f : Expr}
      (hreq : req = target)
      (hsup : supportsSyscall target d = true)
      (ht : WellTyped target (d :: caps) t)
      (hf : WellTyped target caps f) :
      WellTyped target caps (.targetDispatch req d t f)
  | targetDispatchPrune {caps : List SyscallDomain} {req : Target} {d : SyscallDomain}
      {t f : Expr}
      (hprune : req ≠ target ∨ supportsSyscall target d = false)
      (hf : WellTyped target caps f) :
      WellTyped target caps (.targetDispatch req d t f)
  | invokeRawSyscall {caps : List SyscallDomain} {d : SyscallDomain}
      {sysno : Nat} {args : List Nat}
      (hcap : d ∈ caps)
      (hgate : Nonempty (SyscallGate target d))
      (harity : args.length ≤ maxArgsFor d) :
      WellTyped target caps (.invokeRawSyscall d sysno args)

/--
  Compile-time target specialization pass: statically resolves every `targetDispatch`
  node for the concrete compilation `target`, eliminating dead target-gated branches
  prior to code generation.
-/
def specializeForTarget (target : Target) : Expr → Expr
  | .constInt n => .constInt n
  | .add e1 e2 => .add (specializeForTarget target e1) (specializeForTarget target e2)
  | .seq e1 e2 => .seq (specializeForTarget target e1) (specializeForTarget target e2)
  | .branch c t f =>
      .branch (specializeForTarget target c)
              (specializeForTarget target t)
              (specializeForTarget target f)
  | .targetDispatch req d t f =>
      if req = target ∧ supportsSyscall target d = true then
        specializeForTarget target t
      else
        specializeForTarget target f
  | .invokeRawSyscall d sysno args => .invokeRawSyscall d sysno args

/-- Syntactic predicate: expression contains zero unsupported `invokeRawSyscall` nodes. -/
def noUnsupportedSyscallNode (target : Target) : Expr → Bool
  | .constInt _ => true
  | .add e1 e2 => noUnsupportedSyscallNode target e1 && noUnsupportedSyscallNode target e2
  | .seq e1 e2 => noUnsupportedSyscallNode target e1 && noUnsupportedSyscallNode target e2
  | .branch c t f =>
      noUnsupportedSyscallNode target c &&
      noUnsupportedSyscallNode target t &&
      noUnsupportedSyscallNode target f
  | .targetDispatch _ _ t f =>
      noUnsupportedSyscallNode target t && noUnsupportedSyscallNode target f
  | .invokeRawSyscall d _ args =>
      supportsSyscall target d && decide (args.length ≤ maxArgsFor d)

/-- Syntactic predicate: expression contains zero `invokeRawSyscall` nodes at all. -/
def syscallFree : Expr → Bool
  | .constInt _ => true
  | .add e1 e2 => syscallFree e1 && syscallFree e2
  | .seq e1 e2 => syscallFree e1 && syscallFree e2
  | .branch c t f => syscallFree c && syscallFree t && syscallFree f
  | .targetDispatch _ _ t f => syscallFree t && syscallFree f
  | .invokeRawSyscall _ _ _ => false

/-- Syntactic predicate: expression has zero residual `targetDispatch` nodes. -/
def dispatchFree : Expr → Bool
  | .constInt _ => true
  | .add e1 e2 => dispatchFree e1 && dispatchFree e2
  | .seq e1 e2 => dispatchFree e1 && dispatchFree e2
  | .branch c t f => dispatchFree c && dispatchFree t && dispatchFree f
  | .targetDispatch _ _ _ _ => false
  | .invokeRawSyscall _ _ _ => true

/-- Capability weakening: enlarging the lexical capability set preserves `WellTyped`. -/
theorem wellTyped_weaken {target : Target} {caps1 caps2 : List SyscallDomain} {e : Expr}
    (hsub : ∀ d, d ∈ caps1 → d ∈ caps2)
    (hwt : WellTyped target caps1 e) :
    WellTyped target caps2 e := by
  induction hwt generalizing caps2 with
  | constInt n => exact .constInt n
  | add _ _ ih1 ih2 => exact .add (ih1 hsub) (ih2 hsub)
  | seq _ _ ih1 ih2 => exact .seq (ih1 hsub) (ih2 hsub)
  | branch _ _ _ ihc iht ihf => exact .branch (ihc hsub) (iht hsub) (ihf hsub)
  | targetDispatchMatch hreq hsup _ _ iht ihf =>
      refine .targetDispatchMatch hreq hsup ?_ (ihf hsub)
      apply iht
      intro x hx
      cases hx with
      | head => exact List.Mem.head _
      | tail _ htail => exact List.Mem.tail _ (hsub x htail)
  | targetDispatchPrune hprune _ ihf =>
      exact .targetDispatchPrune hprune (ihf hsub)
  | invokeRawSyscall hcap hgate harity =>
      exact .invokeRawSyscall (hsub _ hcap) hgate harity

/-- Specialization always removes all `targetDispatch` nodes. -/
theorem specialize_dispatchFree (target : Target) (e : Expr) :
    dispatchFree (specializeForTarget target e) = true := by
  induction e with
  | constInt _ => rfl
  | add _ _ ih1 ih2 => simp [specializeForTarget, dispatchFree, ih1, ih2]
  | seq _ _ ih1 ih2 => simp [specializeForTarget, dispatchFree, ih1, ih2]
  | branch _ _ _ ihc iht ihf => simp [specializeForTarget, dispatchFree, ihc, iht, ihf]
  | targetDispatch req d t f iht ihf =>
      unfold specializeForTarget
      split
      · exact iht
      · exact ihf
  | invokeRawSyscall _ _ _ => rfl

/--
  Static specialization eliminates every unsupported `invokeRawSyscall` node from
  any well-typed expression.
-/
theorem specialize_preserves_wellTyped {target : Target} {caps : List SyscallDomain} {e : Expr}
    (hwt : WellTyped target caps e) :
    noUnsupportedSyscallNode target (specializeForTarget target e) = true := by
  induction hwt with
  | constInt _ => rfl
  | add _ _ ih1 ih2 => simp [specializeForTarget, noUnsupportedSyscallNode, ih1, ih2]
  | seq _ _ ih1 ih2 => simp [specializeForTarget, noUnsupportedSyscallNode, ih1, ih2]
  | branch _ _ _ ihc iht ihf =>
      simp [specializeForTarget, noUnsupportedSyscallNode, ihc, iht, ihf]
  | targetDispatchMatch hreq hsup _ _ iht _ =>
      simp [specializeForTarget, hreq, hsup, iht]
  | targetDispatchPrune hprune _ ihf =>
      unfold specializeForTarget
      split
      · rename_i hcond
        rcases hcond with ⟨hreq, hsup⟩
        rcases hprune with hne | hfalse
        · exact False.elim (hne hreq)
        · rw [hsup] at hfalse
          exact Bool.noConfusion hfalse
      · exact ihf
  | invokeRawSyscall _ hgate harity =>
      have hsup : supportsSyscall target _ = true :=
        (nonempty_gate_iff_supported target _).mp hgate
      simp [specializeForTarget, noUnsupportedSyscallNode, hsup, harity]

/--
  Stronger static theorem for unsupported OS environments (macOS, Windows, WASI, GPU):
  specializing ANY well-typed expression for an unsupported OS yields an AST that is
  100% `syscallFree` (not a single `invokeRawSyscall` node survives dead-branch pruning).
-/
theorem specialize_syscallFree_on_unsupported_os {target : Target} {caps : List SyscallDomain}
    {e : Expr}
    (hunsup : ∀ d, supportsSyscall target d = false)
    (hwt : WellTyped target caps e) :
    syscallFree (specializeForTarget target e) = true := by
  induction hwt with
  | constInt _ => rfl
  | add _ _ ih1 ih2 => simp [specializeForTarget, syscallFree, ih1, ih2]
  | seq _ _ ih1 ih2 => simp [specializeForTarget, syscallFree, ih1, ih2]
  | branch _ _ _ ihc iht ihf => simp [specializeForTarget, syscallFree, ihc, iht, ihf]
  | targetDispatchMatch _ hsup _ _ _ _ =>
      rw [hunsup] at hsup
      exact Bool.noConfusion hsup
  | targetDispatchPrune _ _ ihf =>
      unfold specializeForTarget
      split
      · rename_i hcond
        have hsup := hcond.2
        rw [hunsup] at hsup
        exact Bool.noConfusion hsup
      · exact ihf
  | invokeRawSyscall _ hgate _ =>
      have hsup := (nonempty_gate_iff_supported target _).mp hgate
      rw [hunsup] at hsup
      exact Bool.noConfusion hsup

/-! ============================================================================
    Section 5: Small-Step Operational Semantics, Preservation & Non-Reachability
    ============================================================================ -/

/-- Hardware execution status of the target abstract machine. -/
inductive FaultKind where
  | ok
  | illegalSyscallTrap
  | arityFault
  deriving DecidableEq, Repr

/-- Record of a single raw syscall/supervisor trap executed by the target machine. -/
structure SyscallEvent where
  domain : SyscallDomain
  sysno  : Nat
  argc   : Nat
  opcode : Nat
  deriving DecidableEq, Repr

/-- Runtime machine state for small-step operational execution on a concrete `Target`. -/
structure ExecState where
  expr  : Expr
  log   : List SyscallEvent
  fault : FaultKind
  deriving DecidableEq, Repr

/-- Deterministic return value model for a valid raw syscall/trap invocation. -/
def syscallReturnVal (sysno : Nat) (args : List Nat) : Nat :=
  sysno + args.foldl (· + ·) 0

/--
  Small-step operational transition relation `Step target s1 s2`.
  - Pure operations reduce left-to-right.
  - `targetDispatch req d t f` reduces to `t` iff `req = target ∧ supportsSyscall target d = true`,
    else to `f`.
  - `invokeRawSyscall d sysno args`:
      * If `supportsSyscall target d = false`: traps immediately to `.illegalSyscallTrap`!
      * Else if `args.length > maxArgsFor d`: traps immediately to `.arityFault`!
      * Else: executes the hardware trap, records a `SyscallEvent` with the exact ISA
        opcode, and produces `.constInt (syscallReturnVal sysno args)`.
-/
inductive Step (target : Target) : ExecState → ExecState → Prop where
  | addLeft {e1 e1' e2 : Expr} {log log' : List SyscallEvent} {f' : FaultKind}
      (h : Step target ⟨e1, log, .ok⟩ ⟨e1', log', f'⟩) :
      Step target ⟨.add e1 e2, log, .ok⟩ ⟨.add e1' e2, log', f'⟩
  | addRight {n1 : Nat} {e2 e2' : Expr} {log log' : List SyscallEvent} {f' : FaultKind}
      (h : Step target ⟨e2, log, .ok⟩ ⟨e2', log', f'⟩) :
      Step target ⟨.add (.constInt n1) e2, log, .ok⟩ ⟨.add (.constInt n1) e2', log', f'⟩
  | addEval {n1 n2 : Nat} {log : List SyscallEvent} :
      Step target ⟨.add (.constInt n1) (.constInt n2), log, .ok⟩
                  ⟨.constInt (n1 + n2), log, .ok⟩
  | seqLeft {e1 e1' e2 : Expr} {log log' : List SyscallEvent} {f' : FaultKind}
      (h : Step target ⟨e1, log, .ok⟩ ⟨e1', log', f'⟩) :
      Step target ⟨.seq e1 e2, log, .ok⟩ ⟨.seq e1' e2, log', f'⟩
  | seqDrop {n1 : Nat} {e2 : Expr} {log : List SyscallEvent} :
      Step target ⟨.seq (.constInt n1) e2, log, .ok⟩ ⟨e2, log, .ok⟩
  | branchCond {c c' t f : Expr} {log log' : List SyscallEvent} {f' : FaultKind}
      (h : Step target ⟨c, log, .ok⟩ ⟨c', log', f'⟩) :
      Step target ⟨.branch c t f, log, .ok⟩ ⟨.branch c' t f, log', f'⟩
  | branchTrue {n : Nat} {t f : Expr} {log : List SyscallEvent}
      (hn : n ≠ 0) :
      Step target ⟨.branch (.constInt n) t f, log, .ok⟩ ⟨t, log, .ok⟩
  | branchFalse {t f : Expr} {log : List SyscallEvent} :
      Step target ⟨.branch (.constInt 0) t f, log, .ok⟩ ⟨f, log, .ok⟩
  | dispatchTrue {req : Target} {d : SyscallDomain} {t f : Expr} {log : List SyscallEvent}
      (hreq : req = target)
      (hsup : supportsSyscall target d = true) :
      Step target ⟨.targetDispatch req d t f, log, .ok⟩ ⟨t, log, .ok⟩
  | dispatchFalse {req : Target} {d : SyscallDomain} {t f : Expr} {log : List SyscallEvent}
      (hfail : req ≠ target ∨ supportsSyscall target d = false) :
      Step target ⟨.targetDispatch req d t f, log, .ok⟩ ⟨f, log, .ok⟩
  | syscallOk {d : SyscallDomain} {sysno : Nat} {args : List Nat} {log : List SyscallEvent}
      (g : SyscallGate target d)
      (harity : args.length ≤ maxArgsFor d) :
      Step target
        ⟨.invokeRawSyscall d sysno args, log, .ok⟩
        ⟨.constInt (syscallReturnVal sysno args),
         ⟨d, sysno, args.length, (gateAbiSpec g).encoding.opcodeHex⟩ :: log,
         .ok⟩
  | syscallIllegal {d : SyscallDomain} {sysno : Nat} {args : List Nat} {log : List SyscallEvent}
      (hunsup : supportsSyscall target d = false) :
      Step target
        ⟨.invokeRawSyscall d sysno args, log, .ok⟩
        ⟨.invokeRawSyscall d sysno args, log, .illegalSyscallTrap⟩
  | syscallArityFault {d : SyscallDomain} {sysno : Nat} {args : List Nat} {log : List SyscallEvent}
      (hsup : supportsSyscall target d = true)
      (hover : args.length > maxArgsFor d) :
      Step target
        ⟨.invokeRawSyscall d sysno args, log, .ok⟩
        ⟨.invokeRawSyscall d sysno args, log, .arityFault⟩

/-- Reflexive-transitive closure of `Step target`. -/
inductive Steps (target : Target) : ExecState → ExecState → Prop where
  | refl (s : ExecState) : Steps target s s
  | tail {s1 s2 s3 : ExecState}
      (h1 : Step target s1 s2)
      (h2 : Steps target s2 s3) :
      Steps target s1 s3

/-- Every logged syscall event in `log` is hardware-supported on `target`. -/
def LogSafe (target : Target) (log : List SyscallEvent) : Prop :=
  ∀ ev, ev ∈ log → supportsSyscall target ev.domain = true ∧ ev.argc ≤ maxArgsFor ev.domain

/--
  Semantic machine safety invariant `StateSafe target s`:
  1. No hardware fault has occurred (`s.fault = .ok`),
  2. There exists a capability context `caps` under which `s.expr` is `WellTyped target caps`,
  3. Every syscall event in `s.log` is valid and supported on `target`.
-/
def StateSafe (target : Target) (s : ExecState) : Prop :=
  s.fault = .ok ∧ (∃ caps, WellTyped target caps s.expr) ∧ LogSafe target s.log

/-- Core helper: single-step preservation with explicit capability context. -/
theorem step_preserves_wellTyped_aux {target : Target} {e e' : Expr}
    {log log' : List SyscallEvent} {f' : FaultKind}
    (hstep : Step target ⟨e, log, .ok⟩ ⟨e', log', f'⟩) :
    ∀ {caps : List SyscallDomain},
      WellTyped target caps e →
      LogSafe target log →
      f' = .ok ∧ (∃ caps', WellTyped target caps' e') ∧ LogSafe target log' := by
  generalize hs1 : (⟨e, log, .ok⟩ : ExecState) = s1 at hstep
  generalize hs2 : (⟨e', log', f'⟩ : ExecState) = s2 at hstep
  induction hstep generalizing e e' log log' f' with
  | addLeft hsub ih =>
      cases hs1; cases hs2
      intro caps hwt hlog
      cases hwt with
      | add h1 h2 =>
        obtain ⟨hf', ⟨caps1, h1'⟩, hlog'⟩ := ih rfl rfl h1 hlog
        refine ⟨hf', ⟨caps1 ++ caps, .add ?_ ?_⟩, hlog'⟩
        · exact wellTyped_weaken (fun d hd => List.mem_append_left caps hd) h1'
        · exact wellTyped_weaken (fun d hd => List.mem_append_right caps1 hd) h2
  | addRight hsub ih =>
      cases hs1; cases hs2
      intro caps hwt hlog
      cases hwt with
      | add _ h2 =>
        obtain ⟨hf', ⟨caps2, h2'⟩, hlog'⟩ := ih rfl rfl h2 hlog
        exact ⟨hf', ⟨caps2, .add (.constInt _) h2'⟩, hlog'⟩
  | addEval =>
      cases hs1; cases hs2
      intro caps _ hlog
      exact ⟨rfl, ⟨caps, .constInt _⟩, hlog⟩
  | seqLeft hsub ih =>
      cases hs1; cases hs2
      intro caps hwt hlog
      cases hwt with
      | seq h1 h2 =>
        obtain ⟨hf', ⟨caps1, h1'⟩, hlog'⟩ := ih rfl rfl h1 hlog
        refine ⟨hf', ⟨caps1 ++ caps, .seq ?_ ?_⟩, hlog'⟩
        · exact wellTyped_weaken (fun d hd => List.mem_append_left caps hd) h1'
        · exact wellTyped_weaken (fun d hd => List.mem_append_right caps1 hd) h2
  | seqDrop =>
      cases hs1; cases hs2
      intro caps hwt hlog
      cases hwt with
      | seq _ h2 => exact ⟨rfl, ⟨caps, h2⟩, hlog⟩
  | branchCond hsub ih =>
      cases hs1; cases hs2
      intro caps hwt hlog
      cases hwt with
      | branch hc ht hf =>
        obtain ⟨hf', ⟨capsc, hc'⟩, hlog'⟩ := ih rfl rfl hc hlog
        refine ⟨hf', ⟨capsc ++ caps, .branch ?_ ?_ ?_⟩, hlog'⟩
        · exact wellTyped_weaken (fun d hd => List.mem_append_left caps hd) hc'
        · exact wellTyped_weaken (fun d hd => List.mem_append_right capsc hd) ht
        · exact wellTyped_weaken (fun d hd => List.mem_append_right capsc hd) hf
  | branchTrue _ =>
      cases hs1; cases hs2
      intro caps hwt hlog
      cases hwt with
      | branch _ ht _ => exact ⟨rfl, ⟨caps, ht⟩, hlog⟩
  | branchFalse =>
      cases hs1; cases hs2
      intro caps hwt hlog
      cases hwt with
      | branch _ _ hf => exact ⟨rfl, ⟨caps, hf⟩, hlog⟩
  | dispatchTrue hreq hsup =>
      cases hs1; cases hs2
      intro caps hwt hlog
      cases hwt with
      | targetDispatchMatch _ _ ht _ =>
        exact ⟨rfl, ⟨_ :: caps, ht⟩, hlog⟩
      | targetDispatchPrune hprune _ =>
        rcases hprune with hne | hfalse
        · exact False.elim (hne hreq)
        · rw [hsup] at hfalse
          exact Bool.noConfusion hfalse
  | dispatchFalse hfail =>
      cases hs1; cases hs2
      intro caps hwt hlog
      cases hwt with
      | targetDispatchMatch _ _ _ hf =>
        exact ⟨rfl, ⟨caps, hf⟩, hlog⟩
      | targetDispatchPrune _ hf =>
        exact ⟨rfl, ⟨caps, hf⟩, hlog⟩
  | syscallOk g harity =>
      cases hs1; cases hs2
      intro caps _ hlog
      refine ⟨rfl, ⟨caps, .constInt _⟩, ?_⟩
      intro ev hev
      cases hev with
      | head => exact ⟨gate_implies_supported g, harity⟩
      | tail _ hmem => exact hlog ev hmem
  | syscallIllegal hunsup =>
      cases hs1; cases hs2
      intro caps hwt _
      cases hwt with
      | invokeRawSyscall _ hgate _ =>
        have hsup := (nonempty_gate_iff_supported target _).mp hgate
        rw [hsup] at hunsup
        exact Bool.noConfusion hunsup
  | syscallArityFault _ hover =>
      cases hs1; cases hs2
      intro caps hwt _
      cases hwt with
      | invokeRawSyscall _ _ harity =>
        exact False.elim (Nat.not_lt.mpr harity hover)

/-- Single-step safety preservation: `Step target s1 s2` preserves `StateSafe target`. -/
theorem step_preserves_safety {target : Target} {s1 s2 : ExecState}
    (hsafe : StateSafe target s1)
    (hstep : Step target s1 s2) :
    StateSafe target s2 := by
  rcases s1 with ⟨e1, log1, f1⟩
  rcases s2 with ⟨e2, log2, f2⟩
  rcases hsafe with ⟨hf1, ⟨caps, hwt⟩, hlog⟩
  subst hf1
  exact step_preserves_wellTyped_aux hstep hwt hlog

/-- Multi-step safety preservation over arbitrary execution traces `Steps target s0 sN`. -/
theorem steps_preserves_safety {target : Target} {s0 sN : ExecState}
    (hsafe : StateSafe target s0)
    (hsteps : Steps target s0 sN) :
    StateSafe target sN := by
  induction hsteps with
  | refl _ => exact hsafe
  | tail h1 _ ih => exact ih (step_preserves_safety hsafe h1)

/--
  Progress theorem: every well-typed, non-value expression in an `.ok` state can take
  a concrete operational step (never gets stuck).
-/
theorem progress {target : Target} {caps : List SyscallDomain} {e : Expr}
    {log : List SyscallEvent}
    (hwt : WellTyped target caps e) :
    e.isValue = true ∨ ∃ s', Step target ⟨e, log, .ok⟩ s' := by
  induction hwt with
  | constInt _ => exact Or.inl rfl
  | add h1 h2 ih1 ih2 =>
      right
      rcases ih1 with hv1 | ⟨⟨e1', log', f'⟩, hstep1⟩
      · cases h1 with
        | constInt n1 =>
          rcases ih2 with hv2 | ⟨⟨e2', log', f'⟩, hstep2⟩
          · cases h2 with
            | constInt n2 => exact ⟨_, .addEval⟩
            | _ => simp [Expr.isValue] at hv2
          · exact ⟨_, .addRight hstep2⟩
        | _ => simp [Expr.isValue] at hv1
      · exact ⟨_, .addLeft hstep1⟩
  | seq h1 _ ih1 _ =>
      right
      rcases ih1 with hv1 | ⟨⟨e1', log', f'⟩, hstep1⟩
      · cases h1 with
        | constInt n1 => exact ⟨_, .seqDrop⟩
        | _ => simp [Expr.isValue] at hv1
      · exact ⟨_, .seqLeft hstep1⟩
  | branch hc _ _ ihc _ _ =>
      right
      rcases ihc with hvc | ⟨⟨c', log', f'⟩, hstepc⟩
      · cases hc with
        | constInt n =>
          cases n with
          | zero => exact ⟨_, .branchFalse⟩
          | succ k => exact ⟨_, .branchTrue (Nat.succ_ne_zero k)⟩
        | _ => simp [Expr.isValue] at hvc
      · exact ⟨_, .branchCond hstepc⟩
  | targetDispatchMatch hreq hsup _ _ _ _ =>
      exact Or.inr ⟨_, .dispatchTrue hreq hsup⟩
  | targetDispatchPrune hprune _ _ =>
      exact Or.inr ⟨_, .dispatchFalse hprune⟩
  | invokeRawSyscall _ hgate harity =>
      obtain ⟨g⟩ := hgate
      exact Or.inr ⟨_, .syscallOk g harity⟩

/--
  Master Type-Level Non-Reachability Theorem (Dynamic Execution):
  From ANY initial well-typed program `e` on `target` (starting with empty capability
  context `[]`, empty log `[]`, and `.ok` status), NO reachable execution state `sN`
  can ever:
    1. Trap with `.illegalSyscallTrap`,
    2. Trap with `.arityFault`, or
    3. Log any `SyscallEvent` for an unsupported domain on `target`.
-/
theorem type_level_non_reachability {target : Target} {e : Expr} {sN : ExecState}
    (hwt : WellTyped target [] e)
    (hsteps : Steps target ⟨e, [], .ok⟩ sN) :
    sN.fault = .ok ∧
    sN.fault ≠ .illegalSyscallTrap ∧
    sN.fault ≠ .arityFault ∧
    (∀ ev, ev ∈ sN.log → supportsSyscall target ev.domain = true) := by
  have hinit : StateSafe target ⟨e, [], .ok⟩ :=
    ⟨rfl, ⟨[], hwt⟩, fun _ h => nomatch h⟩
  have hfinal := steps_preserves_safety hinit hsteps
  rcases hfinal with ⟨hfok, _, hlog⟩
  refine ⟨hfok, ?_, ?_, fun ev hev => (hlog ev hev).1⟩
  · rw [hfok]; intro h; exact FaultKind.noConfusion h
  · rw [hfok]; intro h; exact FaultKind.noConfusion h

/--
  Corollary for unsupported OS targets (macOS, Windows, WASI, GPU):
  Any well-typed program executed on an unsupported OS target ALWAYS finishes every
  reachable prefix with an EMPTY raw syscall log (`sN.log = []`).
-/
theorem unsupported_os_empty_syscall_log {target : Target} {e : Expr} {sN : ExecState}
    (hunsup : ∀ d, supportsSyscall target d = false)
    (hwt : WellTyped target [] e)
    (hsteps : Steps target ⟨e, [], .ok⟩ sN) :
    sN.log = [] := by
  have hnr := type_level_non_reachability hwt hsteps
  cases hlog : sN.log with
  | nil => rfl
  | cons ev rest =>
      have hsup := hnr.2.2.2 ev (by rw [hlog]; exact List.Mem.head rest)
      have hf := hunsup ev.domain
      rw [hsup] at hf
      exact Bool.noConfusion hf

/-! ============================================================================
    Section 6: Interprocedural Call-Graph Non-Reachability Closure
    ============================================================================ -/

/-- A function declaration in a compiled module, with its body and statically live callees. -/
structure FnDecl where
  fnId    : Nat
  body    : Expr
  callees : List Nat
  deriving DecidableEq, Repr

/-- A module is a list of function declarations. -/
abbrev Module := List FnDecl

/-- Direct call edge `u → v` in `mod` (only from live functions present in `mod`). -/
def DirectCall (mod : Module) (u v : Nat) : Prop :=
  ∃ fn, fn ∈ mod ∧ fn.fnId = u ∧ v ∈ fn.callees

/-- Reflexive-transitive interprocedural call-graph reachability from `entry` to `callee`. -/
inductive ReachableFn (mod : Module) : Nat → Nat → Prop where
  | refl (u : Nat) : ReachableFn mod u u
  | step {u v w : Nat}
      (hedge : DirectCall mod u v)
      (hrest : ReachableFn mod v w) :
      ReachableFn mod u w

/-- A module is well-typed for `target` iff every function body is `WellTyped target []`. -/
def ModuleWellTyped (target : Target) (mod : Module) : Prop :=
  ∀ fn, fn ∈ mod → WellTyped target [] fn.body

/--
  Interprocedural Call-Graph Non-Reachability Theorem:
  If `mod` is well-typed for `target`, then for EVERY function `fn` reachable along any
  call chain from `entry` in `mod`, its target-specialized body contains zero unsupported
  syscall nodes. Moreover, on macOS, Windows, WASI, or GPU targets, every reachable
  function body is completely `syscallFree`.
-/
theorem callGraph_non_reachability {target : Target} {mod : Module} {entry fid : Nat}
    (hmod : ModuleWellTyped target mod)
    (_hreach : ReachableFn mod entry fid)
    (fn : FnDecl)
    (hmem : fn ∈ mod)
    (_hid : fn.fnId = fid) :
    noUnsupportedSyscallNode target (specializeForTarget target fn.body) = true :=
  specialize_preserves_wellTyped (hmod fn hmem)

theorem callGraph_syscallFree_on_unsupported_os {target : Target} {mod : Module}
    {entry fid : Nat}
    (hunsup : ∀ d, supportsSyscall target d = false)
    (hmod : ModuleWellTyped target mod)
    (_hreach : ReachableFn mod entry fid)
    (fn : FnDecl)
    (hmem : fn ∈ mod)
    (_hid : fn.fnId = fid) :
    syscallFree (specializeForTarget target fn.body) = true :=
  specialize_syscallFree_on_unsupported_os hunsup (hmod fn hmem)

/-! ============================================================================
    Section 7: Executable Interpreter & Concrete Positive Witnesses (`decide`/`rfl`)
    ============================================================================ -/

/-- Structural single-step evaluator on `Expr` (terminates by structural recursion on `Expr`). -/
def evalExprStep (target : Target) (log : List SyscallEvent) : Expr → Option ExecState
  | .constInt _ => none
  | .add (.constInt n1) (.constInt n2) =>
      some ⟨.constInt (n1 + n2), log, .ok⟩
  | .add (.constInt n1) e2 =>
      match evalExprStep target log e2 with
      | some s' => some ⟨.add (.constInt n1) s'.expr, s'.log, s'.fault⟩
      | none    => none
  | .add e1 e2 =>
      match evalExprStep target log e1 with
      | some s' => some ⟨.add s'.expr e2, s'.log, s'.fault⟩
      | none    => none
  | .seq (.constInt _) e2 =>
      some ⟨e2, log, .ok⟩
  | .seq e1 e2 =>
      match evalExprStep target log e1 with
      | some s' => some ⟨.seq s'.expr e2, s'.log, s'.fault⟩
      | none    => none
  | .branch (.constInt 0) _ f =>
      some ⟨f, log, .ok⟩
  | .branch (.constInt _) t _ =>
      some ⟨t, log, .ok⟩
  | .branch c t f =>
      match evalExprStep target log c with
      | some s' => some ⟨.branch s'.expr t f, s'.log, s'.fault⟩
      | none    => none
  | .targetDispatch req d t f =>
      if req = target ∧ supportsSyscall target d = true then
        some ⟨t, log, .ok⟩
      else
        some ⟨f, log, .ok⟩
  | .invokeRawSyscall d sysno args =>
      match acquireGate target d with
      | some g =>
          if args.length ≤ maxArgsFor d then
            some ⟨.constInt (syscallReturnVal sysno args),
                  ⟨d, sysno, args.length, (gateAbiSpec g).encoding.opcodeHex⟩ :: log,
                  .ok⟩
          else
            some ⟨.invokeRawSyscall d sysno args, log, .arityFault⟩
      | none =>
          some ⟨.invokeRawSyscall d sysno args, log, .illegalSyscallTrap⟩

/-- Total executable stepper mirroring `Step target` for concrete witnesses. -/
def evalStep (target : Target) (s : ExecState) : Option ExecState :=
  if s.fault ≠ .ok then none
  else evalExprStep target s.log s.expr

/-- Multi-step fuel-bounded executable evaluator. -/
def runEval (target : Target) : Nat → ExecState → ExecState
  | 0,     s => s
  | k + 1, s =>
      match evalStep target s with
      | some s' => runEval target k s'
      | none    => s

/--
  Cross-platform ZedPL-style program dispatching across Linux x86_64 (`write` sysno 1),
  Cortex-M Thumb-2 MCU (`svc #0` semihost 4), RV32IMAC MCU (`ecall` 64), with a safe
  portable fallback (`constInt 42`) for macOS, Windows, WASI, and GPU targets.
-/
def crossPlatformWriteExpr : Expr :=
  .targetDispatch targetLinuxX64 (.linuxRaw .x86_64)
    (.invokeRawSyscall (.linuxRaw .x86_64) 1 [1, 100, 12])
    (.targetDispatch targetMcuThumb2 (.mcuTrap .thumb2)
      (.invokeRawSyscall (.mcuTrap .thumb2) 4 [1, 100])
      (.targetDispatch targetMcuRv32 (.mcuTrap .rv32)
        (.invokeRawSyscall (.mcuTrap .rv32) 64 [1, 100, 12])
        (.constInt 42)))

/-- Witness 1: All 6 valid `(Target, SyscallDomain)` pairs acquire gates with exact opcodes. -/
theorem witness_all_six_supported_targets :
    (acquireGate targetLinuxX64   (.linuxRaw .x86_64)).isSome   = true ∧
    (acquireGate targetLinuxArm64 (.linuxRaw .aarch64)).isSome  = true ∧
    (acquireGate targetLinuxRv64  (.linuxRaw .rv64)).isSome     = true ∧
    (acquireGate targetMcuThumb2  (.mcuTrap  .thumb2)).isSome   = true ∧
    (acquireGate targetMcuRv32    (.mcuTrap  .rv32)).isSome     = true ∧
    (acquireGate targetMcuAvr8    (.mcuTrap  .avr8)).isSome     = true := by
  decide

/-- Witness 2: Exact ISA trap opcode table verification. -/
theorem witness_exact_isa_opcodes :
    (gateAbiSpec SyscallGate.linuxX64).encoding.opcodeHex   = 0x0F05 ∧
    (gateAbiSpec SyscallGate.linuxArm64).encoding.opcodeHex = 0xD4000001 ∧
    (gateAbiSpec SyscallGate.linuxRv64).encoding.opcodeHex  = 0x00000073 ∧
    (gateAbiSpec SyscallGate.mcuThumb2).encoding.opcodeHex  = 0xDF00 ∧
    (gateAbiSpec SyscallGate.mcuRv32).encoding.opcodeHex    = 0x00000073 ∧
    (gateAbiSpec SyscallGate.mcuAvr8).encoding.opcodeHex    = 0x9598 := by
  decide

/-- Witness 3: Linux x86_64 specializes to `syscall` (0x0F05) and executes fault-free. -/
theorem witness_linux_x64_exec :
    runEval targetLinuxX64 10 ⟨specializeForTarget targetLinuxX64 crossPlatformWriteExpr, [], .ok⟩ =
      ⟨.constInt 114, [⟨.linuxRaw .x86_64, 1, 3, 0x0F05⟩], .ok⟩ := by
  rfl

/-- Witness 4: Cortex-M Thumb-2 MCU specializes to `svc #0` (0xDF00) and executes fault-free. -/
theorem witness_mcu_thumb2_exec :
    runEval targetMcuThumb2 10 ⟨specializeForTarget targetMcuThumb2 crossPlatformWriteExpr, [], .ok⟩ =
      ⟨.constInt 105, [⟨.mcuTrap .thumb2, 4, 2, 0xDF00⟩], .ok⟩ := by
  rfl

/-- Witness 5: RV32IMAC MCU specializes to `ecall` (0x00000073) and executes fault-free. -/
theorem witness_mcu_rv32_exec :
    runEval targetMcuRv32 10 ⟨specializeForTarget targetMcuRv32 crossPlatformWriteExpr, [], .ok⟩ =
      ⟨.constInt 177, [⟨.mcuTrap .rv32, 64, 3, 0x00000073⟩], .ok⟩ := by
  rfl

/-- Witness 6: macOS ARM64 statically prunes all raw syscalls (`syscallFree = true`) and returns 42. -/
theorem witness_macos_arm64_pruned :
    syscallFree (specializeForTarget targetMacosArm64 crossPlatformWriteExpr) = true ∧
    runEval targetMacosArm64 10 ⟨specializeForTarget targetMacosArm64 crossPlatformWriteExpr, [], .ok⟩ =
      ⟨.constInt 42, [], .ok⟩ := by
  decide

/-- Witness 7: Windows x86_64 statically prunes all raw syscalls and returns 42. -/
theorem witness_windows_x64_pruned :
    syscallFree (specializeForTarget targetWindowsX64 crossPlatformWriteExpr) = true ∧
    runEval targetWindowsX64 10 ⟨specializeForTarget targetWindowsX64 crossPlatformWriteExpr, [], .ok⟩ =
      ⟨.constInt 42, [], .ok⟩ := by
  decide

/-- Witness 8: WASI Wasm32 and GPU PTX statically prune all raw syscalls and return 42. -/
theorem witness_wasi_and_gpu_pruned :
    syscallFree (specializeForTarget targetWasiWasm32 crossPlatformWriteExpr) = true ∧
    syscallFree (specializeForTarget targetGpuPtx crossPlatformWriteExpr) = true ∧
    runEval targetWasiWasm32 10 ⟨specializeForTarget targetWasiWasm32 crossPlatformWriteExpr, [], .ok⟩ =
      ⟨.constInt 42, [], .ok⟩ ∧
    runEval targetGpuPtx 10 ⟨specializeForTarget targetGpuPtx crossPlatformWriteExpr, [], .ok⟩ =
      ⟨.constInt 42, [], .ok⟩ := by
  decide

/-! ============================================================================
    Section 8: Negative-Control Counterexample Theorems
    ============================================================================ -/

/--
  Counterexample 1: Bypassing the OS gate on macOS ARM64 to invoke a Linux AArch64
  raw syscall immediately traps with `.illegalSyscallTrap` in a single machine step.
-/
theorem neg_macos_arm64_linux_syscall_traps :
    Step targetMacosArm64
      ⟨.invokeRawSyscall (.linuxRaw .aarch64) 64 [1, 100, 12], [], .ok⟩
      ⟨.invokeRawSyscall (.linuxRaw .aarch64) 64 [1, 100, 12], [], .illegalSyscallTrap⟩ :=
  .syscallIllegal (by rfl)

/--
  Counterexample 2: Bypassing the OS gate on Windows x86_64 to invoke a Linux x86_64
  raw syscall immediately traps with `.illegalSyscallTrap`.
-/
theorem neg_windows_x64_linux_syscall_traps :
    Step targetWindowsX64
      ⟨.invokeRawSyscall (.linuxRaw .x86_64) 1 [1, 100, 12], [], .ok⟩
      ⟨.invokeRawSyscall (.linuxRaw .x86_64) 1 [1, 100, 12], [], .illegalSyscallTrap⟩ :=
  .syscallIllegal (by rfl)

/--
  Counterexample 3: Bypassing the OS gate on WASI Wasm32 to invoke an MCU RV32 trap
  immediately traps with `.illegalSyscallTrap`.
-/
theorem neg_wasi_wasm32_mcu_trap_traps :
    Step targetWasiWasm32
      ⟨.invokeRawSyscall (.mcuTrap .rv32) 64 [1, 100], [], .ok⟩
      ⟨.invokeRawSyscall (.mcuTrap .rv32) 64 [1, 100], [], .illegalSyscallTrap⟩ :=
  .syscallIllegal (by rfl)

/--
  Counterexample 4: Cross-domain violation — Linux x86_64 attempting a bare-metal MCU
  Thumb-2 trap immediately traps with `.illegalSyscallTrap`.
-/
theorem neg_cross_domain_linux_calls_mcu_traps :
    Step targetLinuxX64
      ⟨.invokeRawSyscall (.mcuTrap .thumb2) 4 [1], [], .ok⟩
      ⟨.invokeRawSyscall (.mcuTrap .thumb2) 4 [1], [], .illegalSyscallTrap⟩ :=
  .syscallIllegal (by rfl)

/--
  Counterexample 5: Cross-domain violation — Bare-metal MCU RV32 attempting a Linux
  RV64 raw syscall immediately traps with `.illegalSyscallTrap`.
-/
theorem neg_cross_domain_mcu_calls_linux_traps :
    Step targetMcuRv32
      ⟨.invokeRawSyscall (.linuxRaw .rv64) 64 [1], [], .ok⟩
      ⟨.invokeRawSyscall (.linuxRaw .rv64) 64 [1], [], .illegalSyscallTrap⟩ :=
  .syscallIllegal (by rfl)

/--
  Counterexample 6: Cross-ISA violation — Linux x86_64 attempting a Linux AArch64
  `svc #0` syscall immediately traps with `.illegalSyscallTrap`.
-/
theorem neg_cross_isa_linux_x64_calls_arm64_traps :
    Step targetLinuxX64
      ⟨.invokeRawSyscall (.linuxRaw .aarch64) 64 [1], [], .ok⟩
      ⟨.invokeRawSyscall (.linuxRaw .aarch64) 64 [1], [], .illegalSyscallTrap⟩ :=
  .syscallIllegal (by rfl)

/--
  Counterexample 7: Arity overflow — even on a supported target (Linux x86_64, max 6 args),
  passing 7 arguments without the static arity guard triggers `.arityFault`.
-/
theorem neg_arity_overflow_traps :
    Step targetLinuxX64
      ⟨.invokeRawSyscall (.linuxRaw .x86_64) 1 [1, 2, 3, 4, 5, 6, 7], [], .ok⟩
      ⟨.invokeRawSyscall (.linuxRaw .x86_64) 1 [1, 2, 3, 4, 5, 6, 7], [], .arityFault⟩ :=
  .syscallArityFault (by rfl) (by decide)

/--
  Counterexample 8: Necessity of static dead-branch specialization — before running
  `specializeForTarget`, `crossPlatformWriteExpr` is NOT `syscallFree` on macOS ARM64,
  whereas after `specializeForTarget` it IS `syscallFree`.
-/
theorem neg_unspecialized_ast_not_syscallFree :
    syscallFree crossPlatformWriteExpr = false ∧
    syscallFree (specializeForTarget targetMacosArm64 crossPlatformWriteExpr) = true := by
  decide

end ZedVerify.W91.StaticTargetSyscallGateSound
