/-
  Zero-Trust Lean 4.36.0 Proof:
  Stage1 Effect & Port Capability Manifest Least-Privilege Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Stage1PortCapabilityManifestSound.lean

  Pure Lean 4 core + Init only. Standalone zero-trust kernel-verified proof.
-/

namespace ZedVerify.Stage1PortCapabilityManifestSound

/-! ============================================================================
    Part 1: Port Capabilities and `PortCaps` Set Algebra
    ============================================================================ -/

/-- Host port capabilities governed by Zed Stage1 module and function manifests. -/
inductive PortCap where
  | fsRead | fsWrite | netClient | netListen | clockWall | clockMono
  | envRead | procSpawn | sysRandom | stdio | gpuCompute | custom (id : Nat)
  deriving DecidableEq, Repr

/-- A capability set (`PortCaps = [...]`) represented as a list of `PortCap`. -/
abbrev CapSet := List PortCap

namespace CapSet

/-- `@pure` capability set (`PortCaps = []`). -/
def pure : CapSet := []

def Subset (s1 s2 : CapSet) : Prop := ∀ c, c ∈ s1 → c ∈ s2
def Equiv (s1 s2 : CapSet) : Prop := Subset s1 s2 ∧ Subset s2 s1
def memB (c : PortCap) (s : CapSet) : Bool := s.any (fun x => decide (x = c))
def subsetB (s1 s2 : CapSet) : Bool := s1.all (fun c => memB c s2)
def union (s1 s2 : CapSet) : CapSet := s1 ++ s2
def inter (s1 s2 : CapSet) : CapSet := s1.filter (fun c => memB c s2)
def diff (s1 s2 : CapSet) : CapSet := s1.filter (fun c => !(memB c s2))

def unionAll : List CapSet → CapSet
  | [] => []
  | s :: rest => union s (unionAll rest)

theorem memB_eq_true_iff (c : PortCap) (s : CapSet) :
    memB c s = true ↔ c ∈ s := by
  induction s with
  | nil => simp [memB]
  | cons x xs ih =>
    simp only [memB, List.any_cons, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (hEq | hTail)
      · exact Or.inl hEq.symm
      · exact Or.inr (ih.mp hTail)
    · rintro (hEq | hTail)
      · exact Or.inl hEq.symm
      · exact Or.inr (ih.mpr hTail)

theorem subsetB_eq_true_iff (s1 s2 : CapSet) :
    subsetB s1 s2 = true ↔ Subset s1 s2 := by
  induction s1 with
  | nil => simp [subsetB, Subset]
  | cons x xs ih =>
    simp only [subsetB, List.all_cons, Bool.and_eq_true, memB_eq_true_iff]
    constructor
    · intro ⟨hx, hxs⟩ c hc
      cases List.mem_cons.mp hc with
      | inl hEq => rw [hEq]; exact hx
      | inr hMem => exact (ih.mp hxs) c hMem
    · intro hSub
      refine ⟨hSub x List.mem_cons_self, ih.mpr fun c hc => hSub c (List.mem_cons_of_mem x hc)⟩

theorem subset_refl (s : CapSet) : Subset s s := fun _ hc => hc

theorem subset_trans {s1 s2 s3 : CapSet}
    (h12 : Subset s1 s2) (h23 : Subset s2 s3) : Subset s1 s3 :=
  fun c hc => h23 c (h12 c hc)

theorem pure_subset (s : CapSet) : Subset CapSet.pure s := by
  intro _ hc; cases hc

theorem subset_pure_iff (s : CapSet) : Subset s CapSet.pure ↔ s = [] := by
  cases s with
  | nil => simp [Subset, CapSet.pure]
  | cons x xs =>
    constructor
    · intro h; cases h x List.mem_cons_self
    · intro h; cases h

theorem mem_union_iff (c : PortCap) (s1 s2 : CapSet) :
    c ∈ union s1 s2 ↔ c ∈ s1 ∨ c ∈ s2 := List.mem_append

theorem subset_union_left (s1 s2 : CapSet) : Subset s1 (union s1 s2) :=
  fun _ hc => List.mem_append_left s2 hc

theorem subset_union_right (s1 s2 : CapSet) : Subset s2 (union s1 s2) :=
  fun _ hc => List.mem_append_right s1 hc

theorem union_subset_iff (s1 s2 s3 : CapSet) :
    Subset (union s1 s2) s3 ↔ Subset s1 s3 ∧ Subset s2 s3 := by
  constructor
  · intro h
    exact ⟨subset_trans (subset_union_left s1 s2) h, subset_trans (subset_union_right s1 s2) h⟩
  · intro ⟨h1, h2⟩ c hc
    cases (mem_union_iff c s1 s2).mp hc with
    | inl h => exact h1 c h
    | inr h => exact h2 c h

theorem union_mono {a1 a2 b1 b2 : CapSet}
    (ha : Subset a1 a2) (hb : Subset b1 b2) :
    Subset (union a1 b1) (union a2 b2) := by
  rw [union_subset_iff]
  exact ⟨subset_trans ha (subset_union_left a2 b2), subset_trans hb (subset_union_right a2 b2)⟩

theorem mem_inter_iff (c : PortCap) (s1 s2 : CapSet) :
    c ∈ inter s1 s2 ↔ c ∈ s1 ∧ c ∈ s2 := by
  simp [inter, List.mem_filter, memB_eq_true_iff]

theorem subset_inter_iff (s s1 s2 : CapSet) :
    Subset s (inter s1 s2) ↔ Subset s s1 ∧ Subset s s2 := by
  constructor
  · intro h
    exact ⟨fun c hc => ((mem_inter_iff c s1 s2).mp (h c hc)).1,
           fun c hc => ((mem_inter_iff c s1 s2).mp (h c hc)).2⟩
  · intro ⟨h1, h2⟩ c hc
    exact (mem_inter_iff c s1 s2).mpr ⟨h1 c hc, h2 c hc⟩

theorem mem_diff_iff (c : PortCap) (s1 s2 : CapSet) :
    c ∈ diff s1 s2 ↔ c ∈ s1 ∧ c ∉ s2 := by
  simp only [diff, List.mem_filter, Bool.not_eq_true']
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨h1, fun hMem => ?_⟩
    rw [(memB_eq_true_iff c s2).mpr hMem] at h2; cases h2
  · intro ⟨h1, hNot⟩
    refine ⟨h1, ?_⟩
    cases hB : memB c s2 with
    | false => rfl
    | true => exact False.elim (hNot ((memB_eq_true_iff c s2).mp hB))

theorem mem_unionAll_iff (c : PortCap) (ss : List CapSet) :
    c ∈ unionAll ss ↔ ∃ s, s ∈ ss ∧ c ∈ s := by
  induction ss with
  | nil => simp [unionAll]
  | cons s rest ih =>
    simp only [unionAll, mem_union_iff, ih, List.mem_cons]
    constructor
    · rintro (hs | ⟨s', hs', hc⟩)
      · exact ⟨s, Or.inl rfl, hs⟩
      · exact ⟨s', Or.inr hs', hc⟩
    · rintro ⟨s', rfl | hMem, hc⟩
      · exact Or.inl hc
      · exact Or.inr ⟨s', hMem, hc⟩

theorem unionAll_subset_iff (ss : List CapSet) (target : CapSet) :
    Subset (unionAll ss) target ↔ ∀ s, s ∈ ss → Subset s target := by
  constructor
  · intro h s hs c hc; exact h c ((mem_unionAll_iff c ss).mpr ⟨s, hs, hc⟩)
  · intro h c hc
    rcases (mem_unionAll_iff c ss).mp hc with ⟨s, hs, hcs⟩
    exact h s hs c hcs

end CapSet

/-! ============================================================================
    Part 2: Port Operations, Call Graph, Functions, and Module Manifests
    ============================================================================ -/

abbrev ModId := Nat
abbrev FnId  := Nat

/-- A concrete host port operation invoked inside a function body.
    `ambientAttempt = true` models an illegal attempt to access ambient OS/host
    authority without an explicitly threaded port handle. -/
structure PortOp where
  opId           : Nat
  requiredCap    : PortCap
  ambientAttempt : Bool
  deriving DecidableEq, Repr

/-- Kinds of call-graph edges tracked by Stage1 capability analysis. -/
inductive CallKind where
  | direct | method | callback | crossModule
  deriving DecidableEq, Repr

structure CallEdge where
  callee : FnId
  kind   : CallKind
  deriving DecidableEq, Repr

structure FnDecl where
  fnId            : FnId
  ownerMod        : ModId
  declaredCaps    : CapSet
  isPureAnnotated : Bool
  explicitPorts   : CapSet
  directOps       : List PortOp
  callees         : List CallEdge
  deriving DecidableEq, Repr

structure ModManifest where
  modId            : ModId
  declaredPortCaps : CapSet
  deriving DecidableEq, Repr

structure Program where
  mods : ModId → Option ModManifest
  fns  : FnId → Option FnDecl

/-! ============================================================================
    Part 3: Stage1 Static Capability Checker & Executable Verifier Reflection
    ============================================================================ -/

def DirectOpValid (fn : FnDecl) (op : PortOp) : Prop :=
  op.ambientAttempt = false ∧
  op.requiredCap ∈ fn.declaredCaps ∧
  op.requiredCap ∈ fn.explicitPorts

def FnWellChecked (prog : Program) (fn : FnDecl) : Prop :=
  (fn.isPureAnnotated = true → fn.declaredCaps = CapSet.pure) ∧
  (∃ m, prog.mods fn.ownerMod = some m ∧ CapSet.Subset fn.declaredCaps m.declaredPortCaps) ∧
  (∀ op, op ∈ fn.directOps → DirectOpValid fn op) ∧
  (∀ e calleeFn,
    e ∈ fn.callees →
    prog.fns e.callee = some calleeFn →
    CapSet.Subset calleeFn.declaredCaps fn.declaredCaps ∧
    CapSet.Subset calleeFn.explicitPorts fn.explicitPorts)

def ProgramWellChecked (prog : Program) : Prop :=
  ∀ f fn, prog.fns f = some fn → FnWellChecked prog fn

def checkDirectOpB (fn : FnDecl) (op : PortOp) : Bool :=
  (!op.ambientAttempt) &&
  CapSet.memB op.requiredCap fn.declaredCaps &&
  CapSet.memB op.requiredCap fn.explicitPorts

def checkCallEdgeB (prog : Program) (fn : FnDecl) (e : CallEdge) : Bool :=
  match prog.fns e.callee with
  | none => true
  | some calleeFn =>
    CapSet.subsetB calleeFn.declaredCaps fn.declaredCaps &&
    CapSet.subsetB calleeFn.explicitPorts fn.explicitPorts

def checkFnB (prog : Program) (fn : FnDecl) : Bool :=
  let pureOk := (!fn.isPureAnnotated) || fn.declaredCaps.isEmpty
  let modOk := match prog.mods fn.ownerMod with
    | none => false
    | some m => CapSet.subsetB fn.declaredCaps m.declaredPortCaps
  let opsOk := fn.directOps.all (checkDirectOpB fn)
  let callsOk := fn.callees.all (checkCallEdgeB prog fn)
  pureOk && modOk && opsOk && callsOk

theorem checkDirectOpB_eq_true_iff (fn : FnDecl) (op : PortOp) :
    checkDirectOpB fn op = true ↔ DirectOpValid fn op := by
  simp only [checkDirectOpB, DirectOpValid, Bool.and_eq_true, Bool.not_eq_true',
             CapSet.memB_eq_true_iff, and_assoc]

theorem checkFnB_sound (prog : Program) (fn : FnDecl)
    (h : checkFnB prog fn = true) : FnWellChecked prog fn := by
  simp only [checkFnB, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hPure, hMod⟩, hOps⟩, hCalls⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hAnn
    simp only [hAnn, Bool.not_true, Bool.false_or] at hPure
    cases hCaps : fn.declaredCaps with
    | nil => rfl
    | cons _ _ => simp [hCaps] at hPure
  · cases hM : prog.mods fn.ownerMod with
    | none => simp [hM] at hMod
    | some m =>
      simp only [hM] at hMod
      exact ⟨m, rfl, (CapSet.subsetB_eq_true_iff fn.declaredCaps m.declaredPortCaps).mp hMod⟩
  · intro op hOp
    exact (checkDirectOpB_eq_true_iff fn op).mp (List.all_eq_true.mp hOps op hOp)
  · intro e calleeFn hEdge hLookup
    have hB : checkCallEdgeB prog fn e = true := List.all_eq_true.mp hCalls e hEdge
    simp only [checkCallEdgeB, hLookup, Bool.and_eq_true] at hB
    exact ⟨(CapSet.subsetB_eq_true_iff _ _).mp hB.1,
           (CapSet.subsetB_eq_true_iff _ _).mp hB.2⟩

/-! ============================================================================
    Part 4: Transitive Call-Graph Reachability & Operational Execution Traces
    ============================================================================ -/

inductive CallsTrans (prog : Program) : FnId → FnId → Prop where
  | refl (f : FnId) : CallsTrans prog f f
  | step {f g h : FnId} {fnF : FnDecl} {e : CallEdge}
      (hLookup : prog.fns f = some fnF)
      (hEdge : e ∈ fnF.callees)
      (hEq : e.callee = g)
      (hRest : CallsTrans prog g h) :
      CallsTrans prog f h

inductive CanInvokeOp (prog : Program) : FnId → PortOp → Prop where
  | direct {f : FnId} {fnF : FnDecl} {op : PortOp}
      (hLookup : prog.fns f = some fnF) (hOp : op ∈ fnF.directOps) :
      CanInvokeOp prog f op
  | viaCall {f : FnId} {fnF : FnDecl} {e : CallEdge} {op : PortOp}
      (hLookup : prog.fns f = some fnF) (hEdge : e ∈ fnF.callees)
      (hSub : CanInvokeOp prog e.callee op) :
      CanInvokeOp prog f op

inductive CanInvokeOpDepth (prog : Program) : Nat → FnId → PortOp → Prop where
  | direct {f : FnId} {fnF : FnDecl} {op : PortOp}
      (hLookup : prog.fns f = some fnF) (hOp : op ∈ fnF.directOps) :
      CanInvokeOpDepth prog 0 f op
  | viaCall {d : Nat} {f : FnId} {fnF : FnDecl} {e : CallEdge} {op : PortOp}
      (hLookup : prog.fns f = some fnF) (hEdge : e ∈ fnF.callees)
      (hSub : CanInvokeOpDepth prog d e.callee op) :
      CanInvokeOpDepth prog (d + 1) f op

inductive ExecEvent where
  | enter (f : FnId) | invoke (op : PortOp) | exit (f : FnId)
  deriving DecidableEq, Repr

inductive ValidTrace (prog : Program) : FnId → List ExecEvent → Prop where
  | empty (f : FnId) : ValidTrace prog f [.enter f, .exit f]
  | invokeDirect {f : FnId} {fnF : FnDecl} {op : PortOp}
      (hLookup : prog.fns f = some fnF) (hOp : op ∈ fnF.directOps) :
      ValidTrace prog f [.enter f, .invoke op, .exit f]
  | callCallee {f : FnId} {fnF : FnDecl} {e : CallEdge} {subTr : List ExecEvent}
      (hLookup : prog.fns f = some fnF) (hEdge : e ∈ fnF.callees)
      (hSub : ValidTrace prog e.callee subTr) :
      ValidTrace prog f ([.enter f] ++ subTr ++ [.exit f])
  | seq {f : FnId} {tr1 tr2 : List ExecEvent}
      (h1 : ValidTrace prog f tr1) (h2 : ValidTrace prog f tr2) :
      ValidTrace prog f (tr1 ++ tr2)

theorem callsTrans_trans {prog : Program} {f g h : FnId}
    (hfg : CallsTrans prog f g) (hgh : CallsTrans prog g h) :
    CallsTrans prog f h := by
  induction hfg with
  | refl _ => exact hgh
  | step hLookup hEdge hEq _ ih => exact CallsTrans.step hLookup hEdge hEq (ih hgh)

theorem callsTrans_declaredCaps_subset {prog : Program}
    (hProg : ProgramWellChecked prog)
    {f g : FnId} (hReach : CallsTrans prog f g) :
    ∀ {fnF fnG : FnDecl},
      prog.fns f = some fnF → prog.fns g = some fnG →
      CapSet.Subset fnG.declaredCaps fnF.declaredCaps := by
  induction hReach with
  | refl _ =>
    intro fnF fnG h1 h2; rw [h1] at h2; injection h2 with hEq; subst hEq
    exact CapSet.subset_refl _
  | @step a _ _ fnA e hLookup hEdge hEq hRest ih =>
    intro fnF fnG hF hG
    rw [hLookup] at hF; injection hF with hEqA; subst hEqA; subst hEq
    cases hMid : prog.fns e.callee with
    | none =>
      cases hRest with
      | refl _ => rw [hMid] at hG; cases hG
      | step hMid' _ _ _ => rw [hMid] at hMid'; cases hMid'
    | some fnB =>
      exact CapSet.subset_trans (ih hMid hG) ((hProg a fnA hLookup).2.2.2 e fnB hEdge hMid).1

theorem callsTrans_explicitPorts_subset {prog : Program}
    (hProg : ProgramWellChecked prog)
    {f g : FnId} (hReach : CallsTrans prog f g) :
    ∀ {fnF fnG : FnDecl},
      prog.fns f = some fnF → prog.fns g = some fnG →
      CapSet.Subset fnG.explicitPorts fnF.explicitPorts := by
  induction hReach with
  | refl _ =>
    intro fnF fnG h1 h2; rw [h1] at h2; injection h2 with hEq; subst hEq
    exact CapSet.subset_refl _
  | @step a _ _ fnA e hLookup hEdge hEq hRest ih =>
    intro fnF fnG hF hG
    rw [hLookup] at hF; injection hF with hEqA; subst hEqA; subst hEq
    cases hMid : prog.fns e.callee with
    | none =>
      cases hRest with
      | refl _ => rw [hMid] at hG; cases hG
      | step hMid' _ _ _ => rw [hMid] at hMid'; cases hMid'
    | some fnB =>
      exact CapSet.subset_trans (ih hMid hG) ((hProg a fnA hLookup).2.2.2 e fnB hEdge hMid).2

theorem canInvokeOp_iff_exists_callsTrans (prog : Program) (f : FnId) (op : PortOp) :
    CanInvokeOp prog f op ↔
      ∃ g fnG, CallsTrans prog f g ∧ prog.fns g = some fnG ∧ op ∈ fnG.directOps := by
  constructor
  · intro h
    induction h with
    | @direct a fnA op hLookup hOp => exact ⟨a, fnA, CallsTrans.refl a, hLookup, hOp⟩
    | @viaCall a fnA e op hLookup hEdge _ ih =>
      rcases ih with ⟨g, fnG, hReach, hG, hOp⟩
      exact ⟨g, fnG, CallsTrans.step hLookup hEdge rfl hReach, hG, hOp⟩
  · intro ⟨g, fnG, hReach, hG, hOp⟩
    induction hReach with
    | refl _ => exact CanInvokeOp.direct hG hOp
    | step hLookup hEdge hEq _ ih => subst hEq; exact CanInvokeOp.viaCall hLookup hEdge (ih hG)

theorem canInvokeOp_iff_exists_depth (prog : Program) (f : FnId) (op : PortOp) :
    CanInvokeOp prog f op ↔ ∃ d, CanInvokeOpDepth prog d f op := by
  constructor
  · intro h
    induction h with
    | direct hLookup hOp => exact ⟨0, CanInvokeOpDepth.direct hLookup hOp⟩
    | viaCall hLookup hEdge _ ih =>
      rcases ih with ⟨d, hd⟩; exact ⟨d + 1, CanInvokeOpDepth.viaCall hLookup hEdge hd⟩
  · intro ⟨_, hd⟩
    induction hd with
    | direct hLookup hOp => exact CanInvokeOp.direct hLookup hOp
    | viaCall hLookup hEdge _ ih => exact CanInvokeOp.viaCall hLookup hEdge ih

/-! ============================================================================
    Part 5: Core Least-Privilege, `@pure`, Ambient-Authority & Trace Soundness
    ============================================================================ -/

/-- **Main Theorem 1 (Function Least-Privilege Soundness):**
    Every port operation transitively invocable from `f` lies inside `fnF.declaredCaps`. -/
theorem fn_least_privilege_sound {prog : Program}
    (hProg : ProgramWellChecked prog)
    {f : FnId} {fnF : FnDecl} {op : PortOp}
    (hLookup : prog.fns f = some fnF)
    (hInv : CanInvokeOp prog f op) :
    op.requiredCap ∈ fnF.declaredCaps := by
  rcases (canInvokeOp_iff_exists_callsTrans prog f op).mp hInv with ⟨g, fnG, hReach, hG, hOp⟩
  exact callsTrans_declaredCaps_subset hProg hReach hLookup hG op.requiredCap
    ((hProg g fnG hG).2.2.1 op hOp).2.1

/-- **Main Theorem 2 (Function Capability Exclusion):**
    A function declared with capability set `C` can NEVER transitively invoke
    any port operation outside `C`. -/
theorem fn_never_invokes_outside_declared_caps {prog : Program}
    (hProg : ProgramWellChecked prog)
    {f : FnId} {fnF : FnDecl} {op : PortOp}
    (hLookup : prog.fns f = some fnF)
    (hOutside : op.requiredCap ∉ fnF.declaredCaps) :
    ¬ CanInvokeOp prog f op :=
  fun hInv => hOutside (fn_least_privilege_sound hProg hLookup hInv)

/-- **Main Theorem 3 (Module Manifest Least-Privilege Soundness):**
    A function in a module with `PortCaps = M` can NEVER transitively invoke
    any port operation outside `M`. -/
theorem mod_manifest_least_privilege_sound {prog : Program}
    (hProg : ProgramWellChecked prog)
    {f : FnId} {fnF : FnDecl} {m : ModManifest} {op : PortOp}
    (hLookup : prog.fns f = some fnF)
    (hMod : prog.mods fnF.ownerMod = some m)
    (hOutside : op.requiredCap ∉ m.declaredPortCaps) :
    ¬ CanInvokeOp prog f op := by
  intro hInv
  have hCapInFn := fn_least_privilege_sound hProg hLookup hInv
  rcases (hProg f fnF hLookup).2.1 with ⟨m', hMod', hSub⟩
  rw [hMod] at hMod'; injection hMod' with hEq; subst hEq
  exact hOutside (hSub op.requiredCap hCapInFn)

/-- **Main Theorem 4 (`@pure` Empty-CapSet Zero-Effect Soundness):** -/
theorem pure_caps_fn_never_invokes_any_port_op {prog : Program}
    (hProg : ProgramWellChecked prog)
    {f : FnId} {fnF : FnDecl}
    (hLookup : prog.fns f = some fnF)
    (hPure : fnF.declaredCaps = CapSet.pure) :
    ∀ op : PortOp, ¬ CanInvokeOp prog f op := by
  intro op
  apply fn_never_invokes_outside_declared_caps hProg hLookup
  rw [hPure]; intro hMem; cases hMem

/-- **Main Theorem 5 (`@pure` Annotation Soundness):** -/
theorem pure_annotated_fn_never_invokes_any_port_op {prog : Program}
    (hProg : ProgramWellChecked prog)
    {f : FnId} {fnF : FnDecl}
    (hLookup : prog.fns f = some fnF)
    (hAnn : fnF.isPureAnnotated = true) :
    ∀ op : PortOp, ¬ CanInvokeOp prog f op :=
  pure_caps_fn_never_invokes_any_port_op hProg hLookup ((hProg f fnF hLookup).1 hAnn)

/-- **Main Theorem 6 (`PortCaps = []` Module Zero-Effect Soundness):** -/
theorem pure_mod_never_invokes_any_port_op {prog : Program}
    (hProg : ProgramWellChecked prog)
    {f : FnId} {fnF : FnDecl} {m : ModManifest}
    (hLookup : prog.fns f = some fnF)
    (hMod : prog.mods fnF.ownerMod = some m)
    (hPureMod : m.declaredPortCaps = CapSet.pure) :
    ∀ op : PortOp, ¬ CanInvokeOp prog f op := by
  intro op
  apply mod_manifest_least_privilege_sound hProg hLookup hMod
  rw [hPureMod]; intro hMem; cases hMem

/-- **Main Theorem 7 (Ambient-Authority Denial):** -/
theorem ambient_authority_denied {prog : Program}
    (hProg : ProgramWellChecked prog)
    {f : FnId} {op : PortOp}
    (hAmbient : op.ambientAttempt = true) :
    ¬ CanInvokeOp prog f op := by
  intro hInv
  rcases (canInvokeOp_iff_exists_callsTrans prog f op).mp hInv with ⟨g, fnG, _, hG, hOp⟩
  have hNoAmb : op.ambientAttempt = false := ((hProg g fnG hG).2.2.1 op hOp).1
  rw [hAmbient] at hNoAmb; cases hNoAmb

/-- **Main Theorem 8 (Explicit Port Handle Threading Soundness):** -/
theorem explicit_port_handle_required {prog : Program}
    (hProg : ProgramWellChecked prog)
    {f : FnId} {fnF : FnDecl} {op : PortOp}
    (hLookup : prog.fns f = some fnF)
    (hInv : CanInvokeOp prog f op) :
    op.requiredCap ∈ fnF.explicitPorts := by
  rcases (canInvokeOp_iff_exists_callsTrans prog f op).mp hInv with ⟨g, fnG, hReach, hG, hOp⟩
  exact callsTrans_explicitPorts_subset hProg hReach hLookup hG op.requiredCap
    ((hProg g fnG hG).2.2.1 op hOp).2.2

theorem validTrace_invoke_implies_canInvokeOp {prog : Program}
    {f : FnId} {tr : List ExecEvent}
    (hTr : ValidTrace prog f tr) :
    ∀ op, ExecEvent.invoke op ∈ tr → CanInvokeOp prog f op := by
  induction hTr with
  | empty _ => intro _ hMem; simp at hMem
  | invokeDirect hLookup hOp =>
    intro op' hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with h1 | h2 | h3
    · cases h1
    · injection h2 with hEq; subst hEq; exact CanInvokeOp.direct hLookup hOp
    · cases h3
  | callCallee hLookup hEdge _ ih =>
    intro op hMem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with (hEnter | hSubMem) | hExit
    · cases hEnter
    · exact CanInvokeOp.viaCall hLookup hEdge (ih op hSubMem)
    · cases hExit
  | seq _ _ ih1 ih2 =>
    intro op hMem
    cases List.mem_append.mp hMem with
    | inl h1 => exact ih1 op h1
    | inr h2 => exact ih2 op h2

/-- **Main Theorem 9 (Operational Trace Least-Privilege & No-Ambient Soundness):** -/
theorem trace_all_invoked_ops_within_caps {prog : Program}
    (hProg : ProgramWellChecked prog)
    {f : FnId} {fnF : FnDecl} {tr : List ExecEvent}
    (hLookup : prog.fns f = some fnF)
    (hTr : ValidTrace prog f tr) :
    ∀ op, ExecEvent.invoke op ∈ tr →
      op.requiredCap ∈ fnF.declaredCaps ∧
      op.requiredCap ∈ fnF.explicitPorts ∧
      op.ambientAttempt = false := by
  intro op hMem
  have hInv := validTrace_invoke_implies_canInvokeOp hTr op hMem
  refine ⟨fn_least_privilege_sound hProg hLookup hInv,
          explicit_port_handle_required hProg hLookup hInv, ?_⟩
  cases hAmb : op.ambientAttempt with
  | false => rfl
  | true => exact False.elim (ambient_authority_denied hProg hAmb hInv)

/-- **Main Theorem 10 (`@pure` Operational Trace Purity):** -/
theorem pure_trace_contains_no_port_invocations {prog : Program}
    (hProg : ProgramWellChecked prog)
    {f : FnId} {fnF : FnDecl} {tr : List ExecEvent}
    (hLookup : prog.fns f = some fnF)
    (hAnn : fnF.isPureAnnotated = true)
    (hTr : ValidTrace prog f tr) :
    ∀ op, ExecEvent.invoke op ∉ tr := by
  intro op hMem
  exact pure_annotated_fn_never_invokes_any_port_op hProg hLookup hAnn op
    (validTrace_invoke_implies_canInvokeOp hTr op hMem)

/-! ============================================================================
    Part 6: Bottom-Up Transitive Call-Graph Capability Propagation (Fixpoint)
    ============================================================================ -/

def directRequiredCaps (fn : FnDecl) : CapSet :=
  fn.directOps.map (fun op => op.requiredCap)

def stepPropagate (prog : Program) (env : FnId → CapSet) (f : FnId) : CapSet :=
  match prog.fns f with
  | none => []
  | some fnF =>
    CapSet.union (directRequiredCaps fnF)
      (CapSet.unionAll (fnF.callees.map (fun e => env e.callee)))

def iterPropagate (prog : Program) : Nat → FnId → CapSet
  | 0 => fun _ => CapSet.pure
  | n + 1 => stepPropagate prog (iterPropagate prog n)

def EnvLe (env1 env2 : FnId → CapSet) : Prop := ∀ f, CapSet.Subset (env1 f) (env2 f)
def IsPostFixpoint (prog : Program) (env : FnId → CapSet) : Prop := EnvLe (stepPropagate prog env) env

def declaredEnv (prog : Program) (f : FnId) : CapSet :=
  match prog.fns f with | none => [] | some fnF => fnF.declaredCaps

theorem stepPropagate_monotone (prog : Program) {env1 env2 : FnId → CapSet}
    (hLe : EnvLe env1 env2) :
    EnvLe (stepPropagate prog env1) (stepPropagate prog env2) := by
  intro f; unfold stepPropagate
  cases prog.fns f with
  | none => exact CapSet.subset_refl _
  | some fnF =>
    apply CapSet.union_mono (CapSet.subset_refl _)
    rw [CapSet.unionAll_subset_iff]
    intro s hs; rcases List.mem_map.mp hs with ⟨e, hEdge, rfl⟩
    intro c hc
    exact (CapSet.mem_unionAll_iff c _).mpr
      ⟨env2 e.callee, List.mem_map.mpr ⟨e, hEdge, rfl⟩, hLe e.callee c hc⟩

theorem iterPropagate_monotone_step (prog : Program) (n : Nat) :
    EnvLe (iterPropagate prog n) (iterPropagate prog (n + 1)) := by
  induction n with
  | zero => intro _; exact CapSet.pure_subset _
  | succ _ ih => exact stepPropagate_monotone prog ih

theorem iterPropagate_monotone (prog : Program) {m n : Nat} (h : m ≤ n) :
    EnvLe (iterPropagate prog m) (iterPropagate prog n) := by
  induction h with
  | refl => intro _; exact CapSet.subset_refl _
  | step _ ih => intro f; exact CapSet.subset_trans (ih f) (iterPropagate_monotone_step prog _ f)

theorem declaredEnv_is_postfixpoint {prog : Program}
    (hProg : ProgramWellChecked prog) :
    IsPostFixpoint prog (declaredEnv prog) := by
  intro f; unfold stepPropagate declaredEnv
  cases hF : prog.fns f with
  | none => exact CapSet.subset_refl _
  | some fnF =>
    have hWC := hProg f fnF hF
    rw [CapSet.union_subset_iff]
    constructor
    · intro c hc; rcases List.mem_map.mp hc with ⟨op, hOp, rfl⟩; exact (hWC.2.2.1 op hOp).2.1
    · rw [CapSet.unionAll_subset_iff]
      intro s hs; rcases List.mem_map.mp hs with ⟨e, hEdge, rfl⟩
      cases hCallee : prog.fns e.callee with
      | none => exact CapSet.pure_subset _
      | some calleeFn => exact (hWC.2.2.2 e calleeFn hEdge hCallee).1

theorem iterPropagate_le_postfixpoint {prog : Program} {env : FnId → CapSet}
    (hPost : IsPostFixpoint prog env) (n : Nat) :
    EnvLe (iterPropagate prog n) env := by
  induction n with
  | zero => intro _; exact CapSet.pure_subset _
  | succ _ ih => intro f; exact CapSet.subset_trans (stepPropagate_monotone prog ih f) (hPost f)

theorem iterPropagate_within_declaredCaps {prog : Program}
    (hProg : ProgramWellChecked prog) (n : Nat)
    {f : FnId} {fnF : FnDecl} (hLookup : prog.fns f = some fnF) :
    CapSet.Subset (iterPropagate prog n f) fnF.declaredCaps := by
  have hLe := iterPropagate_le_postfixpoint (declaredEnv_is_postfixpoint hProg) n f
  unfold declaredEnv at hLe; rw [hLookup] at hLe; exact hLe

theorem canInvokeOpDepth_in_iterPropagate {prog : Program}
    {d : Nat} {f : FnId} {op : PortOp}
    (hInv : CanInvokeOpDepth prog d f op) :
    op.requiredCap ∈ iterPropagate prog (d + 1) f := by
  induction hInv with
  | @direct a fnA op hLookup hOp =>
    simp only [iterPropagate, stepPropagate, hLookup]
    exact CapSet.subset_union_left _ _ _ (List.mem_map.mpr ⟨op, hOp, rfl⟩)
  | @viaCall k a fnA e op hLookup hEdge _ ih =>
    simp only [iterPropagate, stepPropagate, hLookup]
    apply CapSet.subset_union_right
    exact (CapSet.mem_unionAll_iff op.requiredCap _).mpr
      ⟨iterPropagate prog (k + 1) e.callee, List.mem_map.mpr ⟨e, hEdge, rfl⟩, ih⟩

theorem postfixpoint_covers_all_reachable_ops {prog : Program} {env : FnId → CapSet}
    (hPost : IsPostFixpoint prog env)
    {f : FnId} {op : PortOp} (hInv : CanInvokeOp prog f op) :
    op.requiredCap ∈ env f := by
  rcases (canInvokeOp_iff_exists_depth prog f op).mp hInv with ⟨d, hd⟩
  exact iterPropagate_le_postfixpoint hPost (d + 1) f op.requiredCap
    (canInvokeOpDepth_in_iterPropagate hd)

/-! ============================================================================
    Part 7: Manifest Monotonicity, Concrete Negative Controls & Positive Witness
    ============================================================================ -/

theorem widen_mod_manifest_preserves_wellChecked
    (prog : Program) (targetMod : ModId) (extraCaps : CapSet)
    (hProg : ProgramWellChecked prog) :
    let prog' : Program :=
      { mods := fun mId =>
          match prog.mods mId with
          | none => none
          | some m =>
            if mId = targetMod then
              some { m with declaredPortCaps := CapSet.union m.declaredPortCaps extraCaps }
            else some m
        fns := prog.fns }
    ProgramWellChecked prog' := by
  intro prog' f fn hF
  have hWC := hProg f fn hF
  refine ⟨hWC.1, ?_, hWC.2.2.1, hWC.2.2.2⟩
  rcases hWC.2.1 with ⟨m, hMod, hSub⟩
  by_cases hEq : fn.ownerMod = targetMod
  · refine ⟨{ m with declaredPortCaps := CapSet.union m.declaredPortCaps extraCaps }, ?_, ?_⟩
    · change (match prog.mods fn.ownerMod with
        | none => none
        | some m =>
          if fn.ownerMod = targetMod then
            some { m with declaredPortCaps := CapSet.union m.declaredPortCaps extraCaps }
          else some m) = _
      rw [hMod]; simp only [hEq, ↓reduceIte]
    · exact CapSet.subset_trans hSub (CapSet.subset_union_left _ _)
  · refine ⟨m, ?_, hSub⟩
    change (match prog.mods fn.ownerMod with
      | none => none
      | some m =>
        if fn.ownerMod = targetMod then
          some { m with declaredPortCaps := CapSet.union m.declaredPortCaps extraCaps }
        else some m) = _
    rw [hMod]; simp only [hEq, ↓reduceIte]

/-- **Negative Control 1:** A `@pure` function invoking `fsWrite` via a
    `CallKind.callback` edge MUST be rejected. -/
theorem negative_control_callback_escape_rejected :
    let modPure : ModManifest := { modId := 0, declaredPortCaps := CapSet.pure }
    let modIo   : ModManifest := { modId := 1, declaredPortCaps := [.fsWrite] }
    let opWrite : PortOp := { opId := 1, requiredCap := .fsWrite, ambientAttempt := false }
    let fnPure : FnDecl :=
      { fnId := 0, ownerMod := 0, declaredCaps := CapSet.pure,
        isPureAnnotated := true, explicitPorts := CapSet.pure,
        directOps := [], callees := [{ callee := 1, kind := .callback }] }
    let fnWriter : FnDecl :=
      { fnId := 1, ownerMod := 1, declaredCaps := [.fsWrite],
        isPureAnnotated := false, explicitPorts := [.fsWrite],
        directOps := [opWrite], callees := [] }
    let prog : Program :=
      { mods := fun | 0 => some modPure | 1 => some modIo | _ => none
        fns  := fun | 0 => some fnPure  | 1 => some fnWriter | _ => none }
    CanInvokeOp prog 0 opWrite ∧ ¬ ProgramWellChecked prog := by
  intro modPure modIo opWrite fnPure fnWriter prog
  have hInv : CanInvokeOp prog 0 opWrite :=
    CanInvokeOp.viaCall (f := 0) (fnF := fnPure) (e := { callee := 1, kind := .callback })
      rfl List.mem_cons_self
      (CanInvokeOp.direct (f := 1) (fnF := fnWriter) rfl List.mem_cons_self)
  exact ⟨hInv, fun hWC =>
    pure_annotated_fn_never_invokes_any_port_op hWC (f := 0) (fnF := fnPure) rfl rfl opWrite hInv⟩

/-- **Negative Control 2:** An ambient-authority port operation (`ambientAttempt = true`)
    MUST be rejected even when the capability is declared. -/
theorem negative_control_ambient_authority_rejected :
    let modFs : ModManifest := { modId := 0, declaredPortCaps := [.fsRead] }
    let opAmb : PortOp := { opId := 2, requiredCap := .fsRead, ambientAttempt := true }
    let fnAmb : FnDecl :=
      { fnId := 0, ownerMod := 0, declaredCaps := [.fsRead],
        isPureAnnotated := false, explicitPorts := [.fsRead],
        directOps := [opAmb], callees := [] }
    let prog : Program :=
      { mods := fun | 0 => some modFs | _ => none
        fns  := fun | 0 => some fnAmb | _ => none }
    CanInvokeOp prog 0 opAmb ∧ ¬ ProgramWellChecked prog := by
  intro modFs opAmb fnAmb prog
  have hInv : CanInvokeOp prog 0 opAmb :=
    CanInvokeOp.direct (f := 0) (fnF := fnAmb) rfl List.mem_cons_self
  exact ⟨hInv, fun hWC => ambient_authority_denied hWC (f := 0) (op := opAmb) rfl hInv⟩

/-- **Negative Control 3:** Cross-module privilege escalation (`[clockMono]` calling
    `[netClient]`) MUST be rejected. -/
theorem negative_control_cross_module_escalation_rejected :
    let modClock : ModManifest := { modId := 0, declaredPortCaps := [.clockMono] }
    let modNet   : ModManifest := { modId := 1, declaredPortCaps := [.netClient] }
    let opNet : PortOp := { opId := 3, requiredCap := .netClient, ambientAttempt := false }
    let fnCaller : FnDecl :=
      { fnId := 0, ownerMod := 0, declaredCaps := [.clockMono],
        isPureAnnotated := false, explicitPorts := [.clockMono, .netClient],
        directOps := [], callees := [{ callee := 1, kind := .crossModule }] }
    let fnNet : FnDecl :=
      { fnId := 1, ownerMod := 1, declaredCaps := [.netClient],
        isPureAnnotated := false, explicitPorts := [.netClient],
        directOps := [opNet], callees := [] }
    let prog : Program :=
      { mods := fun | 0 => some modClock | 1 => some modNet | _ => none
        fns  := fun | 0 => some fnCaller | 1 => some fnNet  | _ => none }
    CanInvokeOp prog 0 opNet ∧ ¬ ProgramWellChecked prog := by
  intro modClock modNet opNet fnCaller fnNet prog
  have hInv : CanInvokeOp prog 0 opNet :=
    CanInvokeOp.viaCall (f := 0) (fnF := fnCaller) (e := { callee := 1, kind := .crossModule })
      rfl List.mem_cons_self
      (CanInvokeOp.direct (f := 1) (fnF := fnNet) rfl List.mem_cons_self)
  refine ⟨hInv, fun hWC => ?_⟩
  have hOut : opNet.requiredCap ∉ modClock.declaredPortCaps := by simp [opNet, modClock]
  exact mod_manifest_least_privilege_sound hWC (f := 0) (fnF := fnCaller) (m := modClock)
    rfl rfl hOut hInv

/-- **Negative Control 4:** Declaring `netClient` without an explicitly threaded
    port handle in `explicitPorts` MUST be rejected. -/
theorem negative_control_missing_port_handle_rejected :
    let modNet : ModManifest := { modId := 0, declaredPortCaps := [.netClient] }
    let opNet : PortOp := { opId := 4, requiredCap := .netClient, ambientAttempt := false }
    let fnUnthreaded : FnDecl :=
      { fnId := 0, ownerMod := 0, declaredCaps := [.netClient],
        isPureAnnotated := false, explicitPorts := [],
        directOps := [opNet], callees := [] }
    let prog : Program :=
      { mods := fun | 0 => some modNet | _ => none
        fns  := fun | 0 => some fnUnthreaded | _ => none }
    CanInvokeOp prog 0 opNet ∧ ¬ ProgramWellChecked prog := by
  intro modNet opNet fnUnthreaded prog
  have hInv : CanInvokeOp prog 0 opNet :=
    CanInvokeOp.direct (f := 0) (fnF := fnUnthreaded) rfl List.mem_cons_self
  refine ⟨hInv, fun hWC => ?_⟩
  cases explicit_port_handle_required hWC (f := 0) (fnF := fnUnthreaded) rfl hInv

/-- **Positive Witness:** A multi-module program combining a `@pure` helper and
    an `fsRead` caller verified via executable `checkFnB` reflecting to `ProgramWellChecked`. -/
theorem positive_witness_well_checked_program :
    let modPure : ModManifest := { modId := 0, declaredPortCaps := CapSet.pure }
    let modApp  : ModManifest := { modId := 1, declaredPortCaps := [.clockMono, .fsRead] }
    let opRead  : PortOp := { opId := 10, requiredCap := .fsRead, ambientAttempt := false }
    let fnHelper : FnDecl :=
      { fnId := 0, ownerMod := 0, declaredCaps := CapSet.pure,
        isPureAnnotated := true, explicitPorts := CapSet.pure,
        directOps := [], callees := [] }
    let fnApp : FnDecl :=
      { fnId := 1, ownerMod := 1, declaredCaps := [.fsRead],
        isPureAnnotated := false, explicitPorts := [.fsRead],
        directOps := [opRead], callees := [{ callee := 0, kind := .crossModule }] }
    let prog : Program :=
      { mods := fun | 0 => some modPure  | 1 => some modApp | _ => none
        fns  := fun | 0 => some fnHelper | 1 => some fnApp  | _ => none }
    ProgramWellChecked prog := by
  intro modPure modApp opRead fnHelper fnApp prog f fn hF
  cases f with
  | zero =>
    injection hF with hEq; subst hEq
    exact checkFnB_sound prog fnHelper (by decide)
  | succ k =>
    cases k with
    | zero =>
      injection hF with hEq; subst hEq
      exact checkFnB_sound prog fnApp (by decide)
    | succ _ => cases hF

end ZedVerify.Stage1PortCapabilityManifestSound
