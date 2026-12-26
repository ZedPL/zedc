/-!
# WASI Capability Confinement for `PortCaps = []` Pure Modules

Task: `w102_34_lean_wasi_cap_confine` — Standalone Lean 4 (`Init` only; zero trust, zero warnings).
Verify: `lean --trust=0 -DwarningAsError=true verify/lean/W102_WasiCapConfinement.lean`

Formalizes Zed's `PortCaps = []` pure modules vs. WASI (`wasi_snapshot_preview1`)
capability-gated modules under both static compile/link-time validation (`RawStep`) and
defense-in-depth runtime capability gating (`GuardedStep`). Proves:
1. A validated `PortCaps = []` pure module has an empty WASI import table and invokes zero
   syscalls—and specifically zero ambient filesystem, network, or clock syscalls—across all
   execution traces of arbitrary length.
2. Under runtime capability gating, even an unvalidated `PortCaps = []` module invokes zero
   syscalls across all execution traces (any `callImport` traps immediately).
3. For any capability-gated module, every syscall invoked in any trace requires a capability
   present in `m.portCaps`, yielding per-class isolation (no `.fs` ⇒ zero filesystem syscalls;
   no `.net` ⇒ zero network syscalls; no `.clock` ⇒ zero clock syscalls).
4. Static validation is preserved by module linking and monotone under capability widening,
   and `RawStep` coincides with `GuardedStep` on all validated modules.
-/

namespace ZedVerify.W102WasiCapConfinement

/-! ## 1. Port Capabilities & WASI Syscall Taxonomy -/

inductive PortCap where
  | fs | net | clock | console | process | env | random
  deriving DecidableEq, Repr

abbrev PortCaps := List PortCap

inductive SyscallClass where
  | filesystem | network | clock | console | process | env | random
  deriving DecidableEq, Repr

/-- Ambient authority classes targeted by confinement: filesystem, network, and clock. -/
def SyscallClass.isAmbient : SyscallClass → Bool
  | .filesystem | .network | .clock => true
  | _ => false

/-- Canonical `wasi_snapshot_preview1` syscalls modeled for capability gating. -/
inductive WasiSyscall where
  | path_open | fd_read | fd_write | fd_close | path_unlink_file | path_create_directory
  | sock_open | sock_accept | sock_recv | sock_send | sock_shutdown
  | clock_time_get | clock_res_get
  | console_write | proc_exit | environ_get | random_get
  deriving DecidableEq, Repr

def WasiSyscall.syscallClass : WasiSyscall → SyscallClass
  | .path_open | .fd_read | .fd_write | .fd_close
  | .path_unlink_file | .path_create_directory => .filesystem
  | .sock_open | .sock_accept | .sock_recv | .sock_send | .sock_shutdown => .network
  | .clock_time_get | .clock_res_get => .clock
  | .console_write => .console
  | .proc_exit => .process
  | .environ_get => .env
  | .random_get => .random

def WasiSyscall.requiredCap : WasiSyscall → PortCap
  | .path_open | .fd_read | .fd_write | .fd_close
  | .path_unlink_file | .path_create_directory => .fs
  | .sock_open | .sock_accept | .sock_recv | .sock_send | .sock_shutdown => .net
  | .clock_time_get | .clock_res_get => .clock
  | .console_write => .console
  | .proc_exit => .process
  | .environ_get => .env
  | .random_get => .random

def WasiSyscall.isAmbientSyscall (sc : WasiSyscall) : Bool := sc.syscallClass.isAmbient
def WasiSyscall.permittedBy (sc : WasiSyscall) (caps : PortCaps) : Bool := caps.contains sc.requiredCap

theorem WasiSyscall.permittedBy_iff_mem (sc : WasiSyscall) (caps : PortCaps) :
    sc.permittedBy caps = true ↔ sc.requiredCap ∈ caps := by simp [WasiSyscall.permittedBy]

theorem WasiSyscall.pure_permits_no_syscall (sc : WasiSyscall) : sc.permittedBy [] = false := rfl

theorem WasiSyscall.fs_class_requires_fs (sc : WasiSyscall) (h : sc.syscallClass = .filesystem) :
    sc.requiredCap = .fs := by
  cases sc <;> simp [WasiSyscall.syscallClass, WasiSyscall.requiredCap] at h ⊢

theorem WasiSyscall.net_class_requires_net (sc : WasiSyscall) (h : sc.syscallClass = .network) :
    sc.requiredCap = .net := by
  cases sc <;> simp [WasiSyscall.syscallClass, WasiSyscall.requiredCap] at h ⊢

theorem WasiSyscall.clock_class_requires_clock (sc : WasiSyscall) (h : sc.syscallClass = .clock) :
    sc.requiredCap = .clock := by
  cases sc <;> simp [WasiSyscall.syscallClass, WasiSyscall.requiredCap] at h ⊢

theorem WasiSyscall.ambient_requires_fs_net_or_clock (sc : WasiSyscall)
    (h : sc.isAmbientSyscall = true) :
    sc.requiredCap = .fs ∨ sc.requiredCap = .net ∨ sc.requiredCap = .clock := by
  cases sc <;> simp [WasiSyscall.isAmbientSyscall, WasiSyscall.syscallClass,
    SyscallClass.isAmbient, WasiSyscall.requiredCap] at h ⊢

/-! ## 2. Module Representation, Static Validation & Composition -/

structure WasiImport where
  moduleName : String
  syscall : WasiSyscall
  deriving DecidableEq, Repr

inductive Instr where
  | nop | pushConst (v : Nat) | addTop | localOp (tag : Nat)
  | branch (target : Nat) | callInternal (fnIdx : Nat) | callImport (impIdx : Nat)
  deriving DecidableEq, Repr

structure WasmModule where
  name : String
  portCaps : PortCaps
  imports : List WasiImport
  code : List Instr
  deriving DecidableEq, Repr

/-- A module is pure iff its capability header is `PortCaps = []`. -/
def WasmModule.isPure (m : WasmModule) : Prop := m.portCaps = []

/-- Fail-closed check for a single WASI import against a module's declared `PortCaps`. -/
def importAllowed (caps : PortCaps) (imp : WasiImport) : Bool :=
  (imp.moduleName == "wasi_snapshot_preview1") && imp.syscall.permittedBy caps

def importsValid (m : WasmModule) : Prop := ∀ imp ∈ m.imports, importAllowed m.portCaps imp = true
def importsValidBool (m : WasmModule) : Bool := m.imports.all (importAllowed m.portCaps)

theorem importsValidBool_iff (m : WasmModule) : importsValidBool m = true ↔ importsValid m := by
  simp [importsValidBool, importsValid]

theorem importAllowed_implies_permitted {caps : PortCaps} {imp : WasiImport}
    (h : importAllowed caps imp = true) : imp.syscall.permittedBy caps = true := by
  simp [importAllowed] at h; exact h.2

theorem importAllowed_implies_mem {caps : PortCaps} {imp : WasiImport}
    (h : importAllowed caps imp = true) : imp.syscall.requiredCap ∈ caps :=
  (WasiSyscall.permittedBy_iff_mem imp.syscall caps).mp (importAllowed_implies_permitted h)

theorem pure_valid_module_has_zero_imports (m : WasmModule)
    (hpure : m.isPure) (hval : importsValid m) : m.imports = [] := by
  cases himp : m.imports with
  | nil => rfl
  | cons imp _ =>
    have hcap := importAllowed_implies_mem (hval imp (by simp [himp]))
    rw [hpure] at hcap; cases hcap

/-- Capability widening preserves static import validity (monotonicity). -/
theorem importsValid_mono {m : WasmModule} {caps' : PortCaps}
    (hval : importsValid m) (hsub : ∀ c ∈ m.portCaps, c ∈ caps') :
    importsValid { m with portCaps := caps' } := by
  intro imp hmem
  have hall := hval imp hmem
  simp [importAllowed, WasiSyscall.permittedBy] at hall ⊢
  exact ⟨hall.1, hsub _ hall.2⟩

def linkModules (m₁ m₂ : WasmModule) : WasmModule :=
  { name := m₁.name ++ "+" ++ m₂.name, portCaps := m₁.portCaps ++ m₂.portCaps
  , imports := m₁.imports ++ m₂.imports, code := m₁.code ++ m₂.code }

theorem link_preserves_importsValid {m₁ m₂ : WasmModule}
    (h₁ : importsValid m₁) (h₂ : importsValid m₂) : importsValid (linkModules m₁ m₂) := by
  intro imp hmem
  simp [linkModules] at hmem ⊢
  cases hmem with
  | inl hm₁ =>
    have hall := h₁ imp hm₁; simp [importAllowed, WasiSyscall.permittedBy] at hall ⊢
    exact ⟨hall.1, Or.inl hall.2⟩
  | inr hm₂ =>
    have hall := h₂ imp hm₂; simp [importAllowed, WasiSyscall.permittedBy] at hall ⊢
    exact ⟨hall.1, Or.inr hall.2⟩

theorem link_pure_modules_is_pure {m₁ m₂ : WasmModule}
    (h₁ : m₁.isPure) (h₂ : m₂.isPure) : (linkModules m₁ m₂).isPure := by
  simp [WasmModule.isPure, linkModules]; exact ⟨h₁, h₂⟩

/-! ## 3. Small-Step Operational Semantics & Execution Traces -/

inductive TraceEvent where
  | compute | syscall (sc : WasiSyscall) | trapped
  deriving DecidableEq, Repr

abbrev ExecTrace := List TraceEvent

structure ExecState where
  pc : Nat
  stack : List Nat
  halted : Bool
  trapped : Bool
  deriving DecidableEq, Repr

inductive PureInstrStep : Instr → ExecState → ExecState → Prop where
  | nop (s : ExecState) : PureInstrStep .nop s { s with pc := s.pc + 1 }
  | pushConst (v : Nat) (s : ExecState) :
      PureInstrStep (.pushConst v) s { s with pc := s.pc + 1, stack := v :: s.stack }
  | addTop (a b : Nat) (rest : List Nat) (s : ExecState) (h : s.stack = a :: b :: rest) :
      PureInstrStep .addTop s { s with pc := s.pc + 1, stack := (a + b) :: rest }
  | localOp (tag : Nat) (s : ExecState) : PureInstrStep (.localOp tag) s { s with pc := s.pc + 1 }
  | branch (target : Nat) (s : ExecState) : PureInstrStep (.branch target) s { s with pc := target }
  | callInternal (fnIdx : Nat) (s : ExecState) :
      PureInstrStep (.callInternal fnIdx) s { s with pc := fnIdx }

/-- Un-gated (`RawStep`) host semantics relying strictly on static `PortCaps` validation. -/
inductive RawStep (m : WasmModule) : ExecState → TraceEvent → ExecState → Prop where
  | pure {instr : Instr} {s₁ s₂ : ExecState}
      (hrun : s₁.halted = false) (hfetch : m.code[s₁.pc]? = some instr)
      (hstep : PureInstrStep instr s₁ s₂) : RawStep m s₁ .compute s₂
  | callImportOk {idx : Nat} {imp : WasiImport} {s : ExecState}
      (hrun : s.halted = false) (hfetch : m.code[s.pc]? = some (.callImport idx))
      (himp : m.imports[idx]? = some imp) :
      RawStep m s (.syscall imp.syscall) { s with pc := s.pc + 1 }
  | callImportOob {idx : Nat} {s : ExecState}
      (hrun : s.halted = false) (hfetch : m.code[s.pc]? = some (.callImport idx))
      (himp : m.imports[idx]? = none) :
      RawStep m s .trapped { s with halted := true, trapped := true }
  | fetchOob {s : ExecState}
      (hrun : s.halted = false) (hfetch : m.code[s.pc]? = none) :
      RawStep m s .trapped { s with halted := true, trapped := true }

/-- Defense-in-depth (`GuardedStep`) host semantics checking `permittedBy m.portCaps` at dispatch. -/
inductive GuardedStep (m : WasmModule) : ExecState → TraceEvent → ExecState → Prop where
  | pure {instr : Instr} {s₁ s₂ : ExecState}
      (hrun : s₁.halted = false) (hfetch : m.code[s₁.pc]? = some instr)
      (hstep : PureInstrStep instr s₁ s₂) : GuardedStep m s₁ .compute s₂
  | callImportOk {idx : Nat} {imp : WasiImport} {s : ExecState}
      (hrun : s.halted = false) (hfetch : m.code[s.pc]? = some (.callImport idx))
      (himp : m.imports[idx]? = some imp) (hperm : imp.syscall.permittedBy m.portCaps = true) :
      GuardedStep m s (.syscall imp.syscall) { s with pc := s.pc + 1 }
  | callImportDenied {idx : Nat} {imp : WasiImport} {s : ExecState}
      (hrun : s.halted = false) (hfetch : m.code[s.pc]? = some (.callImport idx))
      (himp : m.imports[idx]? = some imp) (hdeny : imp.syscall.permittedBy m.portCaps = false) :
      GuardedStep m s .trapped { s with halted := true, trapped := true }
  | callImportOob {idx : Nat} {s : ExecState}
      (hrun : s.halted = false) (hfetch : m.code[s.pc]? = some (.callImport idx))
      (himp : m.imports[idx]? = none) :
      GuardedStep m s .trapped { s with halted := true, trapped := true }
  | fetchOob {s : ExecState}
      (hrun : s.halted = false) (hfetch : m.code[s.pc]? = none) :
      GuardedStep m s .trapped { s with halted := true, trapped := true }

inductive Exec (stepRel : ExecState → TraceEvent → ExecState → Prop) :
    ExecState → ExecTrace → ExecState → Prop where
  | refl (s : ExecState) : Exec stepRel s [] s
  | cons {s₁ s₂ s₃ : ExecState} {ev : TraceEvent} {tr : ExecTrace} :
      stepRel s₁ ev s₂ → Exec stepRel s₂ tr s₃ → Exec stepRel s₁ (ev :: tr) s₃

theorem Exec.trans {stepRel : ExecState → TraceEvent → ExecState → Prop}
    {s₁ s₂ s₃ : ExecState} {tr₁ tr₂ : ExecTrace}
    (h₁ : Exec stepRel s₁ tr₁ s₂) (h₂ : Exec stepRel s₂ tr₂ s₃) :
    Exec stepRel s₁ (tr₁ ++ tr₂) s₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | cons hstep _ ih => exact Exec.cons hstep (ih h₂)

theorem rawStep_iff_guardedStep_of_valid {m : WasmModule} (hval : importsValid m)
    (s₁ : ExecState) (ev : TraceEvent) (s₂ : ExecState) :
    RawStep m s₁ ev s₂ ↔ GuardedStep m s₁ ev s₂ := by
  constructor
  · intro h; cases h with
    | pure hrun hfetch hstep => exact GuardedStep.pure hrun hfetch hstep
    | callImportOk hrun hfetch himp =>
      exact GuardedStep.callImportOk hrun hfetch himp
        (importAllowed_implies_permitted (hval _ (List.mem_of_getElem? himp)))
    | callImportOob hrun hfetch himp => exact GuardedStep.callImportOob hrun hfetch himp
    | fetchOob hrun hfetch => exact GuardedStep.fetchOob hrun hfetch
  · intro h; cases h with
    | pure hrun hfetch hstep => exact RawStep.pure hrun hfetch hstep
    | callImportOk hrun hfetch himp _ => exact RawStep.callImportOk hrun hfetch himp
    | callImportDenied _ _ himp hdeny =>
      have hperm := importAllowed_implies_permitted (hval _ (List.mem_of_getElem? himp))
      rw [hperm] at hdeny; cases hdeny
    | callImportOob hrun hfetch himp => exact RawStep.callImportOob hrun hfetch himp
    | fetchOob hrun hfetch => exact RawStep.fetchOob hrun hfetch

/-! ## 4. Trace Projections & Confinement Theorems -/

def invokedSyscalls : ExecTrace → List WasiSyscall
  | [] => []
  | .syscall sc :: rest => sc :: invokedSyscalls rest
  | _ :: rest => invokedSyscalls rest

def ambientSyscalls (tr : ExecTrace) : List WasiSyscall :=
  (invokedSyscalls tr).filter WasiSyscall.isAmbientSyscall

def fsSyscalls (tr : ExecTrace) : List WasiSyscall :=
  (invokedSyscalls tr).filter (fun sc => sc.syscallClass == .filesystem)

def netSyscalls (tr : ExecTrace) : List WasiSyscall :=
  (invokedSyscalls tr).filter (fun sc => sc.syscallClass == .network)

def clockSyscalls (tr : ExecTrace) : List WasiSyscall :=
  (invokedSyscalls tr).filter (fun sc => sc.syscallClass == .clock)

theorem invokedSyscalls_append (tr₁ tr₂ : ExecTrace) :
    invokedSyscalls (tr₁ ++ tr₂) = invokedSyscalls tr₁ ++ invokedSyscalls tr₂ := by
  induction tr₁ with
  | nil => rfl
  | cons ev _ ih => cases ev <;> simp [invokedSyscalls, ih]

theorem rawStep_syscall_cap {m : WasmModule} (hval : importsValid m)
    {s₁ s₂ : ExecState} {sc : WasiSyscall}
    (hstep : RawStep m s₁ (.syscall sc) s₂) : sc.requiredCap ∈ m.portCaps := by
  cases hstep with
  | callImportOk _ _ himp => exact importAllowed_implies_mem (hval _ (List.mem_of_getElem? himp))

theorem guardedStep_syscall_cap {m : WasmModule} {s₁ s₂ : ExecState} {sc : WasiSyscall}
    (hstep : GuardedStep m s₁ (.syscall sc) s₂) : sc.requiredCap ∈ m.portCaps := by
  cases hstep with
  | callImportOk _ _ _ hperm => exact (WasiSyscall.permittedBy_iff_mem _ m.portCaps).mp hperm

/-- **Theorem 1 (Static Capability Confinement):** every syscall in any `RawStep` trace of a
validated module `m` requires a capability present in `m.portCaps`. -/
theorem raw_exec_cap_confinement (m : WasmModule) (hval : importsValid m)
    {s₁ s₂ : ExecState} {tr : ExecTrace} (hexec : Exec (RawStep m) s₁ tr s₂) :
    ∀ sc ∈ invokedSyscalls tr, sc.requiredCap ∈ m.portCaps := by
  induction hexec with
  | refl _ => intro _ h; cases h
  | cons hstep _ ih =>
    intro sc hmem
    cases hstep with
    | pure _ _ _ | callImportOob _ _ _ | fetchOob _ _ => exact ih sc hmem
    | callImportOk hrun hfetch himp =>
      simp [invokedSyscalls] at hmem
      cases hmem with
      | inl heq => subst heq; exact rawStep_syscall_cap hval (RawStep.callImportOk hrun hfetch himp)
      | inr htail => exact ih sc htail

/-- **Theorem 2 (Defense-in-Depth Runtime Confinement):** every syscall in any `GuardedStep`
trace of any module `m` (even unvalidated) requires a capability present in `m.portCaps`. -/
theorem guarded_exec_cap_confinement (m : WasmModule)
    {s₁ s₂ : ExecState} {tr : ExecTrace} (hexec : Exec (GuardedStep m) s₁ tr s₂) :
    ∀ sc ∈ invokedSyscalls tr, sc.requiredCap ∈ m.portCaps := by
  induction hexec with
  | refl _ => intro _ h; cases h
  | cons hstep _ ih =>
    intro sc hmem
    cases hstep with
    | pure _ _ _ | callImportDenied _ _ _ _ | callImportOob _ _ _ | fetchOob _ _ => exact ih sc hmem
    | callImportOk hrun hfetch himp hperm =>
      simp [invokedSyscalls] at hmem
      cases hmem with
      | inl heq => subst heq; exact guardedStep_syscall_cap (GuardedStep.callImportOk hrun hfetch himp hperm)
      | inr htail => exact ih sc htail

/-- **Theorem 3 (`PortCaps = []` Pure Module Zero-Syscall Confinement, Static).** -/
theorem pure_module_zero_syscalls_raw (m : WasmModule)
    (hpure : m.isPure) (hval : importsValid m)
    {s₁ s₂ : ExecState} {tr : ExecTrace} (hexec : Exec (RawStep m) s₁ tr s₂) :
    invokedSyscalls tr = [] := by
  cases hinv : invokedSyscalls tr with
  | nil => rfl
  | cons sc _ =>
    have hcap := raw_exec_cap_confinement m hval hexec sc (by simp [hinv])
    rw [hpure] at hcap; cases hcap

/-- **Theorem 4 (`PortCaps = []` Zero Ambient Filesystem/Network/Clock Syscalls, Static).** -/
theorem pure_module_zero_ambient_syscalls_raw (m : WasmModule)
    (hpure : m.isPure) (hval : importsValid m)
    {s₁ s₂ : ExecState} {tr : ExecTrace} (hexec : Exec (RawStep m) s₁ tr s₂) :
    (ambientSyscalls tr).length = 0 ∧ (fsSyscalls tr).length = 0 ∧
    (netSyscalls tr).length = 0 ∧ (clockSyscalls tr).length = 0 := by
  have hzero := pure_module_zero_syscalls_raw m hpure hval hexec
  simp [ambientSyscalls, fsSyscalls, netSyscalls, clockSyscalls, hzero]

/-- **Theorem 5 (`PortCaps = []` Zero Ambient Syscalls, Runtime Defense-in-Depth).** -/
theorem pure_module_zero_ambient_syscalls_guarded (m : WasmModule) (hpure : m.isPure)
    {s₁ s₂ : ExecState} {tr : ExecTrace} (hexec : Exec (GuardedStep m) s₁ tr s₂) :
    invokedSyscalls tr = [] ∧ ambientSyscalls tr = [] ∧
    fsSyscalls tr = [] ∧ netSyscalls tr = [] ∧ clockSyscalls tr = [] := by
  have hzero : invokedSyscalls tr = [] := by
    cases hinv : invokedSyscalls tr with
    | nil => rfl
    | cons sc _ =>
      have hcap := guarded_exec_cap_confinement m hexec sc (by simp [hinv])
      rw [hpure] at hcap; cases hcap
  simp [ambientSyscalls, fsSyscalls, netSyscalls, clockSyscalls, hzero]

/-! ## 5. Per-Class Capability Isolation & Executable Witnesses -/

private theorem filter_eq_nil_of_forall_false {α : Type} {p : α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, p x = false) : xs.filter p = [] := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem no_fs_cap_zero_fs_syscalls (m : WasmModule) (hval : importsValid m)
    (hnofs : PortCap.fs ∉ m.portCaps) {s₁ s₂ : ExecState} {tr : ExecTrace}
    (hexec : Exec (RawStep m) s₁ tr s₂) : fsSyscalls tr = [] := by
  unfold fsSyscalls; apply filter_eq_nil_of_forall_false; intro sc hmem
  cases hcls : (sc.syscallClass == .filesystem) with
  | false => rfl
  | true =>
    have hcap := raw_exec_cap_confinement m hval hexec sc hmem
    rw [WasiSyscall.fs_class_requires_fs sc (beq_iff_eq.mp hcls)] at hcap
    exact False.elim (hnofs hcap)

theorem no_net_cap_zero_net_syscalls (m : WasmModule) (hval : importsValid m)
    (hnonet : PortCap.net ∉ m.portCaps) {s₁ s₂ : ExecState} {tr : ExecTrace}
    (hexec : Exec (RawStep m) s₁ tr s₂) : netSyscalls tr = [] := by
  unfold netSyscalls; apply filter_eq_nil_of_forall_false; intro sc hmem
  cases hcls : (sc.syscallClass == .network) with
  | false => rfl
  | true =>
    have hcap := raw_exec_cap_confinement m hval hexec sc hmem
    rw [WasiSyscall.net_class_requires_net sc (beq_iff_eq.mp hcls)] at hcap
    exact False.elim (hnonet hcap)

theorem no_clock_cap_zero_clock_syscalls (m : WasmModule) (hval : importsValid m)
    (hnoclk : PortCap.clock ∉ m.portCaps) {s₁ s₂ : ExecState} {tr : ExecTrace}
    (hexec : Exec (RawStep m) s₁ tr s₂) : clockSyscalls tr = [] := by
  unfold clockSyscalls; apply filter_eq_nil_of_forall_false; intro sc hmem
  cases hcls : (sc.syscallClass == .clock) with
  | false => rfl
  | true =>
    have hcap := raw_exec_cap_confinement m hval hexec sc hmem
    rw [WasiSyscall.clock_class_requires_clock sc (beq_iff_eq.mp hcls)] at hcap
    exact False.elim (hnoclk hcap)

private def pureComputeMod : WasmModule :=
  { name := "pure_math", portCaps := [], imports := []
  , code := [.pushConst 21, .pushConst 21, .addTop] }

private def roguePureMod : WasmModule :=
  { name := "rogue_pure", portCaps := []
  , imports := [{ moduleName := "wasi_snapshot_preview1", syscall := .path_open }]
  , code := [.callImport 0] }

private def clockOnlyMod : WasmModule :=
  { name := "clock_reader", portCaps := [.clock]
  , imports := [{ moduleName := "wasi_snapshot_preview1", syscall := .clock_time_get }]
  , code := [.callImport 0] }

theorem witness_pure_valid : importsValidBool pureComputeMod = true := by decide
theorem witness_rogue_pure_rejected : importsValidBool roguePureMod = false := by decide
theorem witness_clock_only_valid : importsValidBool clockOnlyMod = true := by decide

/-- Non-vacuity witness: a `[.clock]`-gated module can invoke `clock_time_get` while remaining
provably confined to zero filesystem and zero network syscalls. -/
theorem witness_clock_module_can_invoke_clock :
    ∃ s₂ tr, Exec (RawStep clockOnlyMod) ⟨0, [], false, false⟩ tr s₂ ∧
      clockSyscalls tr = [.clock_time_get] ∧ fsSyscalls tr = [] ∧ netSyscalls tr = [] := by
  refine ⟨⟨1, [], false, false⟩, [.syscall .clock_time_get], ?_, rfl, rfl, rfl⟩
  exact Exec.cons
    (RawStep.callImportOk (idx := 0)
      (imp := { moduleName := "wasi_snapshot_preview1", syscall := .clock_time_get })
      rfl rfl rfl)
    (Exec.refl _)

end ZedVerify.W102WasiCapConfinement
