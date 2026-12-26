/-
  ZedPL v0.9.1 / ZABI v1 — Bare-Metal & Standalone Zero-OS-Library Invariant
  Zero-trust Lean 4 formal proof (`--trust=0 -DwarningAsError=true`).

  Models ZedPL's v0.9.1 ZABI v1 dynamic library loader, modular backend packaging,
  and static OS syscall capability gating across hosted/WASI and bare-metal /
  hardware / standalone targets (`mcu`, `kintex7`, `ptx`, `spirv`,
  `wasm32-standalone`).

  Core safety guarantees proved with pure constructive kernel checking:
    1. Every bare-metal/hardware/standalone target (`mcu`, `kintex7`, `ptx`,
       `spirv`, `wasm32-standalone`) has `os = none`.
    2. Whenever `spec.os = none`, no `libzed_os_*` dynamic library is selected
       or loaded in the ZABI v1 library resolution plan.
    3. Whenever `spec.os = none`, the OS syscall capability set is empty and the
       dependent capability type `OsSyscallCap spec sc` is uninhabited (`→ False`),
       making OS syscalls statically uncallable.
    4. Every ZIR program accepted by the static target-capability checker on a
       target with `os = none` is provably free of `osSyscall` instructions, while
       pure compute/local-memory programs remain accepted.
    5. Exact biconditionals (`osLibLoaded ↔ spec.os.isSome`, `Nonempty OsSyscallCap
       ↔ spec.os.isSome`), hosted-target OS-library uniqueness, and negative-control
       counterexamples demonstrating why the `os = none` guard and WASI vs.
       `wasm32-standalone` separation are necessary.

  Zero external dependencies (pure Lean 4 `Init` only; total constructive proofs).
  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/baremetal_no_os_lib_proof.lean
-/

namespace ZedVerify.BaremetalNoOsLib

/-! ## Section 1: Target Universe, Operating Systems, and ZABI v1 Libraries -/

/-- Hosted or WASI operating-system environments that ship a `libzed_os_*` library. -/
inductive TargetOs where
  | linux
  | macos
  | windows
  | wasi
  deriving DecidableEq, Repr

/-- Target execution architecture / silicon or virtual ISA. -/
inductive TargetArch where
  | x86_64
  | aarch64
  | riscv64
  | wasm32
  | cortexM
  | fpgaKintex7
  | nvptx
  | spirvIsa
  deriving DecidableEq, Repr

/-- Canonical ZedPL v0.9.1 compilation targets covering hosted, WASI, and
    bare-metal / hardware / standalone targets. -/
inductive TargetId where
  | x86_64Linux
  | aarch64Linux
  | riscv64Linux
  | x86_64Macos
  | aarch64Macos
  | x86_64Windows
  | aarch64Windows
  | wasm32Wasi
  | mcu
  | kintex7
  | ptx
  | spirv
  | wasm32Standalone
  deriving DecidableEq, Repr

/-- Compile-time (`S0`) target specification for ZABI v1 packaging and loading. -/
structure TargetSpec where
  id          : TargetId
  arch        : TargetArch
  os          : Option TargetOs
  isBaremetal : Bool
  deriving DecidableEq, Repr

/-- Canonical `TargetSpec` table for ZedPL v0.9.1. -/
def targetSpecOf : TargetId → TargetSpec
  | .x86_64Linux      => ⟨.x86_64Linux,      .x86_64,      some .linux,   false⟩
  | .aarch64Linux     => ⟨.aarch64Linux,     .aarch64,     some .linux,   false⟩
  | .riscv64Linux     => ⟨.riscv64Linux,     .riscv64,     some .linux,   false⟩
  | .x86_64Macos      => ⟨.x86_64Macos,      .x86_64,      some .macos,   false⟩
  | .aarch64Macos     => ⟨.aarch64Macos,     .aarch64,     some .macos,   false⟩
  | .x86_64Windows    => ⟨.x86_64Windows,    .x86_64,      some .windows, false⟩
  | .aarch64Windows   => ⟨.aarch64Windows,   .aarch64,     some .windows, false⟩
  | .wasm32Wasi       => ⟨.wasm32Wasi,       .wasm32,      some .wasi,    false⟩
  | .mcu              => ⟨.mcu,              .cortexM,     none,          true⟩
  | .kintex7          => ⟨.kintex7,          .fpgaKintex7, none,          true⟩
  | .ptx              => ⟨.ptx,              .nvptx,       none,          true⟩
  | .spirv            => ⟨.spirv,            .spirvIsa,    none,          true⟩
  | .wasm32Standalone => ⟨.wasm32Standalone, .wasm32,      none,          true⟩

/-- The five bare-metal / hardware / standalone targets in ZedPL v0.9.1. -/
def baremetalTargets : List TargetId :=
  [.mcu, .kintex7, .ptx, .spirv, .wasm32Standalone]

/-- Modular dynamic libraries managed by ZedPL v0.9.1 / ZABI v1. -/
inductive ZabiLibrary where
  | runtimeCore
  | backend (arch : TargetArch)
  | osLib (os : TargetOs)
  deriving DecidableEq, Repr

/-- Predicate identifying `libzed_os_*` libraries. -/
def ZabiLibrary.isOsLib : ZabiLibrary → Bool
  | .osLib _ => true
  | _        => false

/-- Canonical shared-object stem for each ZABI v1 library. -/
def ZabiLibrary.stem : ZabiLibrary → String
  | .runtimeCore          => "libzed_rt_core"
  | .backend .x86_64      => "libzed_backend_x86_64"
  | .backend .aarch64     => "libzed_backend_aarch64"
  | .backend .riscv64     => "libzed_backend_riscv64"
  | .backend .wasm32      => "libzed_backend_wasm32"
  | .backend .cortexM     => "libzed_backend_mcu"
  | .backend .fpgaKintex7 => "libzed_backend_kintex7"
  | .backend .nvptx       => "libzed_backend_ptx"
  | .backend .spirvIsa    => "libzed_backend_spirv"
  | .osLib .linux         => "libzed_os_linux"
  | .osLib .macos         => "libzed_os_macos"
  | .osLib .windows       => "libzed_os_windows"
  | .osLib .wasi          => "libzed_os_wasi"

/-- Optional `libzed_os_*` selection derived purely from `spec.os`. -/
def osLibForTarget (spec : TargetSpec) : Option ZabiLibrary :=
  spec.os.map ZabiLibrary.osLib

/-- Complete ZABI v1 modular library load plan for a target. -/
def resolvedLibraries (spec : TargetSpec) : List ZabiLibrary :=
  match spec.os with
  | none   => [.runtimeCore, .backend spec.arch]
  | some o => [.runtimeCore, .backend spec.arch, .osLib o]

/-! ## Section 2: OS Syscalls, Static Capability Witnesses, and ZIR Checker -/

/-- OS-provided syscall primitives exported only through `libzed_os_*`. -/
inductive OsSyscall where
  | sysOpen
  | sysRead
  | sysWrite
  | sysClose
  | sysMmap
  | sysClockGettime
  | sysSocket
  | sysSpawn
  | sysExit
  deriving DecidableEq, Repr

/-- Syscall set exported by each `libzed_os_*` implementation. -/
def syscallsForOs : TargetOs → List OsSyscall
  | .linux =>
      [.sysOpen, .sysRead, .sysWrite, .sysClose, .sysMmap,
       .sysClockGettime, .sysSocket, .sysSpawn, .sysExit]
  | .macos =>
      [.sysOpen, .sysRead, .sysWrite, .sysClose, .sysMmap,
       .sysClockGettime, .sysSocket, .sysSpawn, .sysExit]
  | .windows =>
      [.sysOpen, .sysRead, .sysWrite, .sysClose, .sysMmap,
       .sysClockGettime, .sysSocket, .sysSpawn, .sysExit]
  | .wasi =>
      [.sysOpen, .sysRead, .sysWrite, .sysClose, .sysClockGettime, .sysExit]

/-- Computable OS syscall capability table for a target specification. -/
def osSyscallCapabilities (spec : TargetSpec) : List OsSyscall :=
  match spec.os with
  | none   => []
  | some o => syscallsForOs o

/-- Dependent static capability witness required to emit or invoke an OS syscall
    on `spec`. Constructing a value requires an active `TargetOs`, a loaded
    `libzed_os_*` library, and membership in that OS's capability table. -/
inductive OsSyscallCap (spec : TargetSpec) (sc : OsSyscall) : Type where
  | mk
      (os : TargetOs)
      (hOs : spec.os = some os)
      (hLoaded : ZabiLibrary.osLib os ∈ resolvedLibraries spec)
      (hCap : sc ∈ osSyscallCapabilities spec) :
      OsSyscallCap spec sc

/-- Statically verified OS syscall call site carrying its capability witness. -/
structure VerifiedSyscallSite (spec : TargetSpec) (sc : OsSyscall) where
  argCount : Nat
  cap      : OsSyscallCap spec sc

/-- Abstract ZIR instruction set distinguishing freestanding operations from
    OS-backed syscall invocations. -/
inductive ZirInstr where
  | compute (opCode : Nat)
  | memLocal (offset : Nat)
  | osSyscall (sc : OsSyscall)
  deriving DecidableEq, Repr

/-- Compile-time target capability check diagnostics. -/
inductive CheckError where
  | noOsLibraryForTarget (id : TargetId) (sc : OsSyscall)
  | unsupportedOsSyscall (id : TargetId) (os : TargetOs) (sc : OsSyscall)
  deriving DecidableEq, Repr

/-- Static per-instruction target capability checker. -/
def typecheckInstr (spec : TargetSpec) : ZirInstr → Except CheckError Unit
  | .compute _    => .ok ()
  | .memLocal _   => .ok ()
  | .osSyscall sc =>
      match spec.os with
      | none => .error (.noOsLibraryForTarget spec.id sc)
      | some o =>
          if sc ∈ syscallsForOs o then
            .ok ()
          else
            .error (.unsupportedOsSyscall spec.id o sc)

/-- Static whole-program target capability checker. -/
def typecheckProgram (spec : TargetSpec) : List ZirInstr → Except CheckError Unit
  | [] => .ok ()
  | instr :: rest =>
      match typecheckInstr spec instr with
      | .ok ()   => typecheckProgram spec rest
      | .error e => .error e

/-- Negative-control buggy loader: erroneously falls back to `libzed_os_linux`
    when `spec.os = none`. -/
def buggyLoaderWithHostFallback (spec : TargetSpec) : List ZabiLibrary :=
  match spec.os with
  | none   => [.runtimeCore, .backend spec.arch, .osLib .linux]
  | some o => [.runtimeCore, .backend spec.arch, .osLib o]

/-- Negative-control buggy checker: omits the `spec.os = none` gate and accepts
    every instruction unconditionally. -/
def buggyTypecheckInstrIgnoringOs (_spec : TargetSpec) (_instr : ZirInstr) :
    Except CheckError Unit :=
  .ok ()

/-! ## Section 3: Core Safety, Isolation, and Static Uncallability Theorems -/

/-- Theorem 1: A canonical ZedPL target has `os = none` if and only if it is one
    of the five bare-metal/hardware/standalone targets (`mcu`, `kintex7`, `ptx`,
    `spirv`, `wasm32-standalone`). -/
theorem target_os_none_iff_baremetal (t : TargetId) :
    (targetSpecOf t).os = none ↔ t ∈ baremetalTargets := by
  cases t <;> simp [targetSpecOf, baremetalTargets]

/-- Theorem 2: Every canonical bare-metal/hardware/standalone target has
    `os = none` and `isBaremetal = true`. -/
theorem baremetal_targets_have_os_none :
    ∀ t ∈ baremetalTargets,
      (targetSpecOf t).os = none ∧ (targetSpecOf t).isBaremetal = true := by
  intro t ht
  simp only [baremetalTargets, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [targetSpecOf]

/-- Theorem 3: Whenever `spec.os = none`, no `libzed_os_*` library is selected. -/
theorem no_os_lib_selected_when_os_none (spec : TargetSpec) (hNone : spec.os = none) :
    osLibForTarget spec = none := by
  simp [osLibForTarget, hNone]

/-- Theorem 4: Whenever `spec.os = none`, no library in `resolvedLibraries spec`
    is a `libzed_os_*` library (`isOsLib = false`). -/
theorem no_os_lib_loaded_when_os_none (spec : TargetSpec) (hNone : spec.os = none) :
    ∀ lib ∈ resolvedLibraries spec, lib.isOsLib = false := by
  intro lib hMem
  simp only [resolvedLibraries, hNone, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl <;> rfl

/-- Theorem 5: Equivalently, when `spec.os = none`, no `ZabiLibrary.osLib o` is
    present in `resolvedLibraries spec` for any `o : TargetOs`. -/
theorem os_lib_not_mem_resolved_when_os_none
    (spec : TargetSpec) (hNone : spec.os = none) (o : TargetOs) :
    ZabiLibrary.osLib o ∉ resolvedLibraries spec := by
  intro hMem
  have hFalse := no_os_lib_loaded_when_os_none spec hNone (.osLib o) hMem
  simp [ZabiLibrary.isOsLib] at hFalse

/-- Theorem 6: On all five bare-metal/hardware/standalone targets (`mcu`,
    `kintex7`, `ptx`, `spirv`, `wasm32-standalone`), no `libzed_os_*` library is
    ever loaded. -/
theorem baremetal_targets_load_no_os_lib
    (t : TargetId) (ht : t ∈ baremetalTargets) (o : TargetOs) :
    ZabiLibrary.osLib o ∉ resolvedLibraries (targetSpecOf t) := by
  have hNone : (targetSpecOf t).os = none := (baremetal_targets_have_os_none t ht).1
  exact os_lib_not_mem_resolved_when_os_none (targetSpecOf t) hNone o

/-- Theorem 7: Whenever `spec.os = none`, the OS syscall capability list is empty. -/
theorem os_syscall_capabilities_empty_when_os_none
    (spec : TargetSpec) (hNone : spec.os = none) :
    osSyscallCapabilities spec = [] := by
  simp [osSyscallCapabilities, hNone]

/-- Theorem 8 (Static Uncallability): Whenever `spec.os = none`, the dependent
    capability type `OsSyscallCap spec sc` is uninhabited (`→ False`) for every
    OS syscall `sc`. -/
theorem os_syscall_cap_uninhabited_when_os_none
    (spec : TargetSpec) (hNone : spec.os = none) (sc : OsSyscall) :
    OsSyscallCap spec sc → False := by
  intro cap
  cases cap with
  | mk os hOs _ _ =>
      rw [hNone] at hOs
      cases hOs

/-- Theorem 9: Static uncallability of verified OS syscall call sites across all
    five bare-metal/hardware/standalone targets (`mcu`, `kintex7`, `ptx`, `spirv`,
    `wasm32-standalone`). -/
theorem baremetal_verified_syscall_site_uninhabited
    (t : TargetId) (ht : t ∈ baremetalTargets) (sc : OsSyscall) :
    VerifiedSyscallSite (targetSpecOf t) sc → False := by
  intro site
  have hNone : (targetSpecOf t).os = none := (baremetal_targets_have_os_none t ht).1
  exact os_syscall_cap_uninhabited_when_os_none (targetSpecOf t) hNone sc site.cap

/-- Theorem 10 (Exact Library Characterization): A `libzed_os_*` library is
    loaded in `resolvedLibraries spec` if and only if `spec.os.isSome = true`. -/
theorem os_lib_loaded_iff_os_some (spec : TargetSpec) :
    (∃ o : TargetOs, ZabiLibrary.osLib o ∈ resolvedLibraries spec) ↔
      spec.os.isSome = true := by
  cases hOs : spec.os with
  | none =>
      constructor
      · rintro ⟨o, hMem⟩
        exact False.elim (os_lib_not_mem_resolved_when_os_none spec hOs o hMem)
      · intro h
        simp at h
  | some o =>
      constructor
      · intro _
        rfl
      · intro _
        refine ⟨o, ?_⟩
        simp [resolvedLibraries, hOs]

/-- Theorem 11 (Hosted OS Library Uniqueness): Even on hosted/WASI targets where
    `spec.os = some o`, `resolvedLibraries spec` never loads a foreign
    `libzed_os_<o'>` (`o' ≠ o`). -/
theorem hosted_os_lib_unique
    (spec : TargetSpec) (o o' : TargetOs)
    (hOs : spec.os = some o)
    (hMem : ZabiLibrary.osLib o' ∈ resolvedLibraries spec) :
    o' = o := by
  simp only [resolvedLibraries, hOs, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with h1 | h2 | h3
  · cases h1
  · cases h2
  · cases h3
    rfl

/-- Theorem 12 (Exact Static Capability Characterization for Universal Syscalls):
    For `sysExit` (supported by every `TargetOs`), `OsSyscallCap spec .sysExit`
    is inhabited if and only if `spec.os.isSome = true`. -/
theorem sysExit_cap_nonempty_iff_os_some (spec : TargetSpec) :
    Nonempty (OsSyscallCap spec .sysExit) ↔ spec.os.isSome = true := by
  cases hOs : spec.os with
  | none =>
      constructor
      · rintro ⟨cap⟩
        exact False.elim (os_syscall_cap_uninhabited_when_os_none spec hOs .sysExit cap)
      · intro h
        simp at h
  | some o =>
      constructor
      · intro _
        rfl
      · intro _
        have hLoaded : ZabiLibrary.osLib o ∈ resolvedLibraries spec := by
          simp [resolvedLibraries, hOs]
        have hCap : OsSyscall.sysExit ∈ osSyscallCapabilities spec := by
          cases o <;> simp [osSyscallCapabilities, hOs, syscallsForOs]
        exact ⟨OsSyscallCap.mk o hOs hLoaded hCap⟩

/-! ## Section 4: Static ZIR Typechecker Soundness & Bare-Metal Liveness -/

/-- Theorem 13: On any target with `spec.os = none`, `typecheckInstr` rejects
    every `osSyscall` instruction with `CheckError.noOsLibraryForTarget`. -/
theorem typecheckInstr_rejects_os_syscall_when_os_none
    (spec : TargetSpec) (hNone : spec.os = none) (sc : OsSyscall) :
    typecheckInstr spec (.osSyscall sc) = .error (.noOsLibraryForTarget spec.id sc) := by
  simp [typecheckInstr, hNone]

/-- Theorem 14 (Program-Level Static Uncallability Soundness): If `spec.os = none`
    and a ZIR program `prog` passes `typecheckProgram spec prog = .ok ()`, then
    `prog` contains zero `osSyscall` instructions. -/
theorem typecheckProgram_sound_no_os_syscalls
    (spec : TargetSpec) (hNone : spec.os = none) :
    ∀ prog : List ZirInstr,
      typecheckProgram spec prog = .ok () →
      ∀ sc : OsSyscall, ZirInstr.osSyscall sc ∉ prog := by
  intro prog hOk sc hMem
  induction prog with
  | nil =>
      cases hMem
  | cons instr rest ih =>
      simp only [typecheckProgram] at hOk
      cases hStep : typecheckInstr spec instr with
      | error e =>
          rw [hStep] at hOk
          cases hOk
      | ok u =>
          rw [hStep] at hOk
          simp only [List.mem_cons] at hMem
          rcases hMem with rfl | hTail
          · rw [typecheckInstr_rejects_os_syscall_when_os_none spec hNone sc] at hStep
            cases hStep
          · exact ih hOk hTail

/-- Theorem 15 (Bare-Metal Liveness / Positive Completeness): Any freestanding
    ZIR program containing only `.compute` and `.memLocal` instructions passes
    `typecheckProgram` on every target, including all five bare-metal targets. -/
theorem typecheckProgram_accepts_freestanding_prog
    (spec : TargetSpec) (prog : List ZirInstr)
    (hPure : ∀ instr ∈ prog, ∀ sc : OsSyscall, instr ≠ .osSyscall sc) :
    typecheckProgram spec prog = .ok () := by
  induction prog with
  | nil =>
      rfl
  | cons instr rest ih =>
      have hHead : ∀ sc : OsSyscall, instr ≠ .osSyscall sc :=
        fun sc => hPure instr (List.mem_cons_self ..) sc
      have hTail : ∀ i ∈ rest, ∀ sc : OsSyscall, i ≠ .osSyscall sc :=
        fun i hi sc => hPure i (List.mem_cons_of_mem instr hi) sc
      cases instr with
      | compute op =>
          simpa [typecheckProgram, typecheckInstr] using ih hTail
      | memLocal off =>
          simpa [typecheckProgram, typecheckInstr] using ih hTail
      | osSyscall sc =>
          exact False.elim (hHead sc rfl)

/-! ## Section 5: Concrete Witnesses, Hosted Contrast, & Negative-Control Counterexamples -/

/-- Theorem 16 (Concrete Counterexample / Rejection Across All 5 Bare-Metal Targets):
    A program that executes local compute and then invokes `sysWrite` is rejected
    on `mcu`, `kintex7`, `ptx`, `spirv`, and `wasm32-standalone`. -/
theorem counterexample_baremetal_syscall_program_rejected :
    let prog : List ZirInstr := [.compute 1, .memLocal 0, .osSyscall .sysWrite]
    typecheckProgram (targetSpecOf .mcu) prog =
      .error (.noOsLibraryForTarget .mcu .sysWrite) ∧
    typecheckProgram (targetSpecOf .kintex7) prog =
      .error (.noOsLibraryForTarget .kintex7 .sysWrite) ∧
    typecheckProgram (targetSpecOf .ptx) prog =
      .error (.noOsLibraryForTarget .ptx .sysWrite) ∧
    typecheckProgram (targetSpecOf .spirv) prog =
      .error (.noOsLibraryForTarget .spirv .sysWrite) ∧
    typecheckProgram (targetSpecOf .wasm32Standalone) prog =
      .error (.noOsLibraryForTarget .wasm32Standalone .sysWrite) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 17 (WASM32 Target Separation — `wasm32-standalone` vs. `wasm32-wasi`):
    Although both share `arch = .wasm32`, `wasm32-standalone` loads no `libzed_os_*`
    and rejects `sysWrite`, whereas `wasm32-wasi` loads `libzed_os_wasi` and
    provides a valid `OsSyscallCap` for `sysWrite` (while still rejecting `sysSocket`). -/
theorem wasm32_standalone_vs_wasi_separation :
    (targetSpecOf .wasm32Standalone).arch = (targetSpecOf .wasm32Wasi).arch ∧
    osLibForTarget (targetSpecOf .wasm32Standalone) = none ∧
    osLibForTarget (targetSpecOf .wasm32Wasi) = some (.osLib .wasi) ∧
    ZabiLibrary.osLib .wasi ∈ resolvedLibraries (targetSpecOf .wasm32Wasi) ∧
    ZabiLibrary.osLib .wasi ∉ resolvedLibraries (targetSpecOf .wasm32Standalone) ∧
    typecheckInstr (targetSpecOf .wasm32Standalone) (.osSyscall .sysWrite) =
      .error (.noOsLibraryForTarget .wasm32Standalone .sysWrite) ∧
    typecheckInstr (targetSpecOf .wasm32Wasi) (.osSyscall .sysWrite) = .ok () ∧
    typecheckInstr (targetSpecOf .wasm32Wasi) (.osSyscall .sysSocket) =
      .error (.unsupportedOsSyscall .wasm32Wasi .wasi .sysSocket) := by
  exact ⟨rfl, rfl, rfl, by decide, by decide, rfl, rfl, rfl⟩

/-- Theorem 18 (Negative Control A — Buggy Host-Fallback Loader):
    If a ZABI v1 loader forgets the `os = none` rule and falls back to
    `libzed_os_linux`, it leaks an OS library (`isOsLib = true`) onto `kintex7`
    (and every other bare-metal target), violating the bare-metal isolation invariant. -/
theorem counterexample_buggy_fallback_loader_leaks_os_lib :
    ∃ lib ∈ buggyLoaderWithHostFallback (targetSpecOf .kintex7),
      lib.isOsLib = true ∧ lib.stem = "libzed_os_linux" := by
  refine ⟨.osLib .linux, ?_, rfl, rfl⟩
  simp [buggyLoaderWithHostFallback, targetSpecOf]

/-- Theorem 19 (Negative Control B — Buggy Checker Ignoring `os = none`):
    A checker that omits the `spec.os = none` guard erroneously accepts
    `.osSyscall .sysSpawn` on `wasm32-standalone`, even though `osLibForTarget`
    is `none` and `OsSyscallCap` is provably empty. -/
theorem counterexample_buggy_checker_accepts_uncallable_syscall :
    buggyTypecheckInstrIgnoringOs (targetSpecOf .wasm32Standalone) (.osSyscall .sysSpawn) =
      .ok () ∧
    osLibForTarget (targetSpecOf .wasm32Standalone) = none ∧
    (OsSyscallCap (targetSpecOf .wasm32Standalone) .sysSpawn → False) := by
  refine ⟨rfl, rfl, ?_⟩
  exact os_syscall_cap_uninhabited_when_os_none
    (targetSpecOf .wasm32Standalone) rfl .sysSpawn

end ZedVerify.BaremetalNoOsLib
