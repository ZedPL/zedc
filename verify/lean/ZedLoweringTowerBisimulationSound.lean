/-
  Wave 60 — Compositional Lowering Tower Observational Bisimulation & Fail-Closed
  Error Preservation Soundness (`verify/lean/ZedLoweringTowerBisimulationSound.lean`).

  IMPORTANT SCOPE STATEMENT:
  This file is a formal soundness proof about a self-contained Lean 4 model of
  the Zed compiler lowering tower invariant (`Kernel -> ZIR -> PE -> LowZIR ->
  Machine`), inspired by compositional towers of implementations (`fare/towers`).
  It uses pure Lean 4 `Init` with zero external Mathlib dependencies and zero
  trusted escape hatches (`--trust=0`, `leanchecker --fresh`).

  Summary of formalization:
  1. Fail-closed observable outcomes (`ErrKind`, `ObsEvent`, `Outcome`),
     relational outcome bisimulation (`OutcomeRel`), and algebraic laws
     (reflexivity, symmetry, transitivity, monadic bind congruence, no error
     swallowing, no spurious error introduction, exact trace preservation).
  2. Abstract `fare/towers` semantic-layer algebra (`SemLayer`, `LayerMorphism`,
     vertical morphism composition `LayerMorphism.comp`, arbitrary-depth
     inductive towers `LoweringTower`, tower collapse `LoweringTower.collapse`,
     tower concatenation `LoweringTower.append`, and projection-based
     observational bisimulation `ObsLayerMorphism`).
  3. Five concrete, executable Zed compiler semantic layers and four verified
     lowering passes:
     - Layer 0 (`Kernel`): structured expression AST with lexical `letIn`,
       checked signed division (`sdiv` -> `ErrKind.divByZero`), observable
       branching (`ifZero`), observable output (`emit`), and explicit traps.
     - Layer 1 (`ZIR`): SSA/ANF three-address virtual-register IR with
       structured `branchZero` blocks (`lowerKernelToZir`).
     - Layer 2 (`PE`): partial evaluation pass performing constant folding,
       algebraic identity simplification, fail-closed constant `divByZero`
       trap lowering, and dead-branch elimination with preserved `obsBranch`
       trace events (`lowerZirToPe`).
     - Layer 3 (`LowZIR`): flattened linear instruction stream with explicit
       relative forward jumps (`jnz`, `jmp`) and linear fuel-independent
       execution (`lowerPeToLowZir`).
     - Layer 4 (`Machine`): concrete register-window machine with explicit
       frame-slot bounds checking (`ErrKind.stackOverflow`) and machine opcodes
       (`lowerLowZirToMach`).
  4. Master end-to-end transitive composition theorem (`zed_tower_end_to_end_bisim`),
     fail-closed error preservation (`zed_tower_fail_closed_error_preservation`),
     compiler-rejection fail-closedness (`zed_tower_compile_fail_closed`), and
     sub-tower split associativity (`zed_tower_subtower_split`).
  5. Constructive `decide` positive witnesses and 5 negative controls proving
     that error swallowing, dropped branch observations, corrupted jump offsets,
     frame overflow, and error-kind mutation are all rejected.
-/

namespace ZedVerify.ZedLoweringTowerBisimulationSound

/-! ## 1. Fail-Closed Observable Outcomes & Bisimulation Algebra -/

/-- Structured fail-closed error taxonomy shared across all compiler & runtime layers. -/
inductive ErrKind where
  | divByZero
  | outOfBounds
  | invalidTag
  | stackOverflow
  | capabilityDenied
  | loweringReject
  | typeMismatch
  | fuelExhausted
  deriving DecidableEq, Repr

/-- Observable side-effect events emitted during program execution. -/
inductive ObsEvent where
  | emitVal (v : Int)
  | branchObs (taken : Bool)
  | memFence
  | trapObs (k : ErrKind)
  deriving DecidableEq, Repr

/-- Finite execution trace of observable events. -/
abbrev Trace := List ObsEvent

/-- Fail-closed execution outcome: either a value with its observable trace,
    or a structured error with the exact prefix trace emitted prior to trapping. -/
inductive Outcome (V : Type) where
  | ok (val : V) (trace : Trace)
  | err (kind : ErrKind) (trace : Trace)
  deriving DecidableEq, Repr

/-- Prepend an observable event to an outcome's trace. -/
def Outcome.consObs {V : Type} (ev : ObsEvent) : Outcome V → Outcome V
  | .ok v tr  => .ok v (ev :: tr)
  | .err k tr => .err k (ev :: tr)

/-- Prepend a prefix trace to an outcome's trace. -/
def Outcome.prependTrace {V : Type} (pfx : Trace) : Outcome V → Outcome V
  | .ok v tr  => .ok v (pfx ++ tr)
  | .err k tr => .err k (pfx ++ tr)

/-- Extract the observable trace of any outcome (normal or trapping). -/
def Outcome.traceOf {V : Type} : Outcome V → Trace
  | .ok _ tr  => tr
  | .err _ tr => tr

/-- Map a function over the value payload while preserving errors and traces verbatim. -/
def Outcome.mapVal {V₁ V₂ : Type} (f : V₁ → V₂) : Outcome V₁ → Outcome V₂
  | .ok v tr  => .ok (f v) tr
  | .err k tr => .err k tr

/-- Fail-closed sequential monadic bind on `Outcome`: errors short-circuit immediately
    with their exact error kind and prefix trace. -/
def Outcome.bind {V₁ V₂ : Type} (o : Outcome V₁) (k : V₁ → Outcome V₂) : Outcome V₂ :=
  match o with
  | .ok v tr1 => (k v).prependTrace tr1
  | .err e tr => .err e tr

/-- Strict fail-closed observational bisimulation relation on `Outcome`s parameterized
    by a value relation `R : V₁ → V₂ → Prop`.
    - Normal outcomes must both succeed with `R`-related values and identical traces.
    - Trapping outcomes must both trap with identical `ErrKind` and identical prefix traces. -/
inductive OutcomeRel {V₁ V₂ : Type} (R : V₁ → V₂ → Prop) :
    Outcome V₁ → Outcome V₂ → Prop where
  | ok {v₁ : V₁} {v₂ : V₂} {tr : Trace} (hv : R v₁ v₂) :
      OutcomeRel R (.ok v₁ tr) (.ok v₂ tr)
  | err {k : ErrKind} {tr : Trace} :
      OutcomeRel R (.err k tr) (.err k tr)

theorem Outcome.prependTrace_nil {V : Type} (o : Outcome V) :
    o.prependTrace [] = o := by
  cases o <;> rfl

theorem Outcome.prependTrace_append {V : Type} (t1 t2 : Trace) (o : Outcome V) :
    o.prependTrace (t1 ++ t2) = (o.prependTrace t2).prependTrace t1 := by
  cases o <;> simp [Outcome.prependTrace, List.append_assoc]

theorem Outcome.consObs_eq_prependTrace {V : Type} (ev : ObsEvent) (o : Outcome V) :
    o.consObs ev = o.prependTrace [ev] := by
  cases o <;> rfl

theorem Outcome.consObs_prependTrace {V : Type} (ev : ObsEvent) (pfx : Trace) (o : Outcome V) :
    (o.prependTrace pfx).consObs ev = o.prependTrace (ev :: pfx) := by
  cases o <;> rfl

theorem Outcome.bind_pure_right {V : Type} (o : Outcome V) :
    o.bind (fun v => .ok v []) = o := by
  cases o <;> simp [Outcome.bind, Outcome.prependTrace]

theorem Outcome.bind_assoc {V₁ V₂ V₃ : Type}
    (o : Outcome V₁) (f : V₁ → Outcome V₂) (g : V₂ → Outcome V₃) :
    (o.bind f).bind g = o.bind (fun x => (f x).bind g) := by
  cases o with
  | err e tr => rfl
  | ok v1 tr1 =>
    simp only [Outcome.bind]
    cases f v1 with
    | err e2 tr2 => simp [Outcome.prependTrace]
    | ok v2 tr2 =>
      simp only [Outcome.prependTrace]
      cases g v2 <;> simp [List.append_assoc]

theorem Outcome.bind_consObs {V₁ V₂ : Type} (ev : ObsEvent)
    (o : Outcome V₁) (k : V₁ → Outcome V₂) :
    (o.consObs ev).bind k = (o.bind k).consObs ev := by
  cases o with
  | err e tr => rfl
  | ok v tr =>
    simp only [Outcome.consObs, Outcome.bind]
    cases k v <;> rfl

theorem outcomeRel_refl {V : Type} {R : V → V → Prop}
    (hrefl : ∀ v, R v v) (o : Outcome V) : OutcomeRel R o o := by
  cases o with
  | ok v tr  => exact .ok (hrefl v)
  | err k tr => exact .err

theorem outcomeRel_symm {V₁ V₂ : Type} {R : V₁ → V₂ → Prop} {S : V₂ → V₁ → Prop}
    (hsymm : ∀ v₁ v₂, R v₁ v₂ → S v₂ v₁)
    {o₁ : Outcome V₁} {o₂ : Outcome V₂}
    (h : OutcomeRel R o₁ o₂) : OutcomeRel S o₂ o₁ := by
  cases h with
  | ok hv => exact .ok (hsymm _ _ hv)
  | err   => exact .err

theorem outcomeRel_trans {V₁ V₂ V₃ : Type}
    {R₁₂ : V₁ → V₂ → Prop} {R₂₃ : V₂ → V₃ → Prop} {R₁₃ : V₁ → V₃ → Prop}
    (hcomp : ∀ v₁ v₂ v₃, R₁₂ v₁ v₂ → R₂₃ v₂ v₃ → R₁₃ v₁ v₃)
    {o₁ : Outcome V₁} {o₂ : Outcome V₂} {o₃ : Outcome V₃}
    (h₁₂ : OutcomeRel R₁₂ o₁ o₂) (h₂₃ : OutcomeRel R₂₃ o₂ o₃) :
    OutcomeRel R₁₃ o₁ o₃ := by
  cases h₁₂ with
  | ok hv₁₂ =>
    cases h₂₃ with
    | ok hv₂₃ => exact .ok (hcomp _ _ _ hv₁₂ hv₂₃)
  | err =>
    cases h₂₃ with
    | err => exact .err

theorem outcomeRel_mono {V₁ V₂ : Type} {R S : V₁ → V₂ → Prop}
    (himp : ∀ v₁ v₂, R v₁ v₂ → S v₁ v₂)
    {o₁ : Outcome V₁} {o₂ : Outcome V₂}
    (h : OutcomeRel R o₁ o₂) : OutcomeRel S o₁ o₂ := by
  cases h with
  | ok hv => exact .ok (himp _ _ hv)
  | err   => exact .err

theorem outcomeRel_eq_iff {V : Type} {o₁ o₂ : Outcome V} :
    OutcomeRel Eq o₁ o₂ ↔ o₁ = o₂ := by
  constructor
  · intro h
    cases h with
    | ok hv => subst hv; rfl
    | err   => rfl
  · intro h
    subst h
    exact outcomeRel_refl (fun _ => rfl) o₁

theorem outcomeRel_trace_eq {V₁ V₂ : Type} {R : V₁ → V₂ → Prop}
    {o₁ : Outcome V₁} {o₂ : Outcome V₂} (h : OutcomeRel R o₁ o₂) :
    o₁.traceOf = o₂.traceOf := by
  cases h <;> rfl

theorem outcomeRel_no_error_swallow {V₁ V₂ : Type} {R : V₁ → V₂ → Prop}
    {k : ErrKind} {tr₁ tr₂ : Trace} {v₂ : V₂} :
    ¬ OutcomeRel R (.err k tr₁) (.ok v₂ tr₂) := by
  intro h
  cases h

theorem outcomeRel_no_spurious_error {V₁ V₂ : Type} {R : V₁ → V₂ → Prop}
    {v₁ : V₁} {k : ErrKind} {tr₁ tr₂ : Trace} :
    ¬ OutcomeRel R (.ok v₁ tr₁) (.err k tr₂) := by
  intro h
  cases h

theorem outcomeRel_err_exact {V₁ V₂ : Type} {R : V₁ → V₂ → Prop}
    {k₁ k₂ : ErrKind} {tr₁ tr₂ : Trace}
    (h : OutcomeRel R (.err k₁ tr₁) (.err k₂ tr₂)) :
    k₁ = k₂ ∧ tr₁ = tr₂ := by
  cases h
  exact ⟨rfl, rfl⟩

theorem outcomeRel_prependTrace {V₁ V₂ : Type} {R : V₁ → V₂ → Prop}
    (pfx : Trace) {o₁ : Outcome V₁} {o₂ : Outcome V₂}
    (h : OutcomeRel R o₁ o₂) :
    OutcomeRel R (o₁.prependTrace pfx) (o₂.prependTrace pfx) := by
  cases h with
  | ok hv => exact .ok hv
  | err   => exact .err

theorem outcomeRel_consObs {V₁ V₂ : Type} {R : V₁ → V₂ → Prop}
    (ev : ObsEvent) {o₁ : Outcome V₁} {o₂ : Outcome V₂}
    (h : OutcomeRel R o₁ o₂) :
    OutcomeRel R (o₁.consObs ev) (o₂.consObs ev) := by
  cases h with
  | ok hv => exact .ok hv
  | err   => exact .err

theorem outcomeRel_bind {V₁ V₂ W₁ W₂ : Type}
    {RV : V₁ → V₂ → Prop} {RW : W₁ → W₂ → Prop}
    {o₁ : Outcome V₁} {o₂ : Outcome V₂}
    {f₁ : V₁ → Outcome W₁} {f₂ : V₂ → Outcome W₂}
    (ho : OutcomeRel RV o₁ o₂)
    (hf : ∀ v₁ v₂, RV v₁ v₂ → OutcomeRel RW (f₁ v₁) (f₂ v₂)) :
    OutcomeRel RW (o₁.bind f₁) (o₂.bind f₂) := by
  cases ho with
  | ok hv => exact outcomeRel_prependTrace _ (hf _ _ hv)
  | err   => exact .err

theorem outcomeRel_mapVal {V₁ V₂ W₁ W₂ : Type}
    {RV : V₁ → V₂ → Prop} {RW : W₁ → W₂ → Prop}
    {f₁ : V₁ → W₁} {f₂ : V₂ → W₂}
    (hf : ∀ v₁ v₂, RV v₁ v₂ → RW (f₁ v₁) (f₂ v₂))
    {o₁ : Outcome V₁} {o₂ : Outcome V₂}
    (ho : OutcomeRel RV o₁ o₂) :
    OutcomeRel RW (o₁.mapVal f₁) (o₂.mapVal f₂) := by
  cases ho with
  | ok hv => exact .ok (hf _ _ hv)
  | err   => exact .err

/-! ## 2. Abstract Compositional Tower Framework (`fare/towers`) -/

/-- A semantic layer in a compiler lowering tower: programs, input environments,
    output values, a static well-formedness predicate, and a fail-closed evaluator. -/
structure SemLayer where
  Prog : Type
  Env  : Type
  Val  : Type
  wf   : Prog → Prop
  eval : Prog → Env → Outcome Val

/-- Relational composition of two binary relations. -/
def RelComp {A B C : Type} (R : A → B → Prop) (S : B → C → Prop) : A → C → Prop :=
  fun a c => ∃ b, R a b ∧ S b c

/-- Fail-closed sequential composition of two fallible compiler passes. -/
def compileCompose {P₁ P₂ P₃ : Type}
    (c₁ : P₁ → Except ErrKind P₂)
    (c₂ : P₂ → Except ErrKind P₃) : P₁ → Except ErrKind P₃ :=
  fun p₁ =>
    match c₁ p₁ with
    | .error e => .error e
    | .ok p₂   => c₂ p₂

/-- A verified lowering morphism between semantic layers `L₁` and `L₂`.
    Carries a fallible compiler pass, input/output representation relations,
    well-formedness preservation, and fail-closed observational bisimulation. -/
structure LayerMorphism (L₁ L₂ : SemLayer) where
  compile : L₁.Prog → Except ErrKind L₂.Prog
  envRel  : L₁.Env → L₂.Env → Prop
  valRel  : L₁.Val → L₂.Val → Prop
  wf_pres : ∀ p₁ p₂, L₁.wf p₁ → compile p₁ = .ok p₂ → L₂.wf p₂
  bisim   : ∀ p₁ p₂ e₁ e₂,
    L₁.wf p₁ →
    compile p₁ = .ok p₂ →
    envRel e₁ e₂ →
    OutcomeRel valRel (L₁.eval p₁ e₁) (L₂.eval p₂ e₂)

/-- Identity morphism on any semantic layer. -/
def LayerMorphism.id (L : SemLayer) : LayerMorphism L L where
  compile := Except.ok
  envRel  := Eq
  valRel  := Eq
  wf_pres := fun _ _ hwf h => by cases h; exact hwf
  bisim   := fun _ _ _ _ _ hc he => by
    cases hc
    subst he
    exact outcomeRel_refl (fun _ => rfl) _

/-- Vertical composition of two adjacent lowering morphisms. -/
def LayerMorphism.comp {L₁ L₂ L₃ : SemLayer}
    (m₁ : LayerMorphism L₁ L₂) (m₂ : LayerMorphism L₂ L₃) :
    LayerMorphism L₁ L₃ where
  compile := compileCompose m₁.compile m₂.compile
  envRel  := RelComp m₁.envRel m₂.envRel
  valRel  := RelComp m₁.valRel m₂.valRel
  wf_pres := fun p₁ p₃ hwf₁ hc => by
    unfold compileCompose at hc
    cases h1 : m₁.compile p₁ with
    | error e => rw [h1] at hc; cases hc
    | ok p₂ =>
      rw [h1] at hc
      exact m₂.wf_pres p₂ p₃ (m₁.wf_pres p₁ p₂ hwf₁ h1) hc
  bisim := fun p₁ p₃ e₁ e₃ hwf₁ hc ⟨e₂, he₁₂, he₂₃⟩ => by
    unfold compileCompose at hc
    cases h1 : m₁.compile p₁ with
    | error e => rw [h1] at hc; cases hc
    | ok p₂ =>
      rw [h1] at hc
      have hwf₂ := m₁.wf_pres p₁ p₂ hwf₁ h1
      have h12 := m₁.bisim p₁ p₂ e₁ e₂ hwf₁ h1 he₁₂
      have h23 := m₂.bisim p₂ p₃ e₂ e₃ hwf₂ hc he₂₃
      exact outcomeRel_trans (fun _ v₂ _ h₁ h₂ => ⟨v₂, h₁, h₂⟩) h12 h23

/-- Fail-closed compilation: if stage 1 rejects with error `e`, composition rejects with `e`. -/
theorem LayerMorphism.comp_fail_closed_left {L₁ L₂ L₃ : SemLayer}
    (m₁ : LayerMorphism L₁ L₂) (m₂ : LayerMorphism L₂ L₃)
    (p₁ : L₁.Prog) (e : ErrKind) (h : m₁.compile p₁ = .error e) :
    (m₁.comp m₂).compile p₁ = .error e := by
  simp [LayerMorphism.comp, compileCompose, h]

/-- Fail-closed compilation: if stage 1 accepts `p₂` and stage 2 rejects with `e`,
    composition rejects with `e`. -/
theorem LayerMorphism.comp_fail_closed_right {L₁ L₂ L₃ : SemLayer}
    (m₁ : LayerMorphism L₁ L₂) (m₂ : LayerMorphism L₂ L₃)
    (p₁ : L₁.Prog) (p₂ : L₂.Prog) (e : ErrKind)
    (h₁ : m₁.compile p₁ = .ok p₂) (h₂ : m₂.compile p₂ = .error e) :
    (m₁.comp m₂).compile p₁ = .error e := by
  simp [LayerMorphism.comp, compileCompose, h₁, h₂]

/-- Compilation composition is associative. -/
theorem compileCompose_assoc {P₁ P₂ P₃ P₄ : Type}
    (c₁ : P₁ → Except ErrKind P₂)
    (c₂ : P₂ → Except ErrKind P₃)
    (c₃ : P₃ → Except ErrKind P₄)
    (p₁ : P₁) :
    compileCompose (compileCompose c₁ c₂) c₃ p₁ =
      compileCompose c₁ (compileCompose c₂ c₃) p₁ := by
  unfold compileCompose
  cases c₁ p₁ with
  | error e => rfl
  | ok p₂ =>
    cases c₂ p₂ with
    | error e => rfl
    | ok p₃ => rfl

/-- Arbitrary-depth inductive tower of verified lowering morphisms. -/
inductive LoweringTower : SemLayer → SemLayer → Type 1 where
  | nil  (L : SemLayer) : LoweringTower L L
  | cons {L₁ L₂ L₃ : SemLayer}
      (head : LayerMorphism L₁ L₂) (tail : LoweringTower L₂ L₃) :
      LoweringTower L₁ L₃

/-- Collapse an arbitrary-depth tower into a single verified `LayerMorphism`. -/
def LoweringTower.collapse {L₁ L₂ : SemLayer} : LoweringTower L₁ L₂ → LayerMorphism L₁ L₂
  | .nil L         => LayerMorphism.id L
  | .cons head tl  => head.comp tl.collapse

/-- Concatenate (stack) two sub-towers `L₁ -> L₂` and `L₂ -> L₃`. -/
def LoweringTower.append {L₁ L₂ L₃ : SemLayer} :
    LoweringTower L₁ L₂ → LoweringTower L₂ L₃ → LoweringTower L₁ L₃
  | .nil _,        t₂ => t₂
  | .cons head tl, t₂ => .cons head (tl.append t₂)

/-- Depth (number of compiler passes) in a lowering tower. -/
def LoweringTower.depth {L₁ L₂ : SemLayer} : LoweringTower L₁ L₂ → Nat
  | .nil _       => 0
  | .cons _ tail => 1 + tail.depth

theorem LoweringTower.depth_append {L₁ L₂ L₃ : SemLayer}
    (t₁ : LoweringTower L₁ L₂) (t₂ : LoweringTower L₂ L₃) :
    (t₁.append t₂).depth = t₁.depth + t₂.depth := by
  induction t₁ with
  | nil _ => simp [LoweringTower.append, LoweringTower.depth]
  | cons _ _ ih => simp [LoweringTower.append, LoweringTower.depth, ih, Nat.add_assoc]

/-- Collapsing an appended tower produces the exact same compiler function as
    composing the collapsed sub-towers. -/
theorem LoweringTower.collapse_append_compile {L₁ L₂ L₃ : SemLayer}
    (t₁ : LoweringTower L₁ L₂) (t₂ : LoweringTower L₂ L₃) (p₁ : L₁.Prog) :
    (t₁.append t₂).collapse.compile p₁ =
      compileCompose t₁.collapse.compile t₂.collapse.compile p₁ := by
  induction t₁ with
  | nil _ =>
    simp [LoweringTower.append, LoweringTower.collapse, LayerMorphism.id, compileCompose]
  | cons head tail ih =>
    simp only [LoweringTower.append, LoweringTower.collapse, LayerMorphism.comp]
    unfold compileCompose
    cases h : head.compile p₁ with
    | error e => rfl
    | ok p₂ =>
      have hih := ih t₂ p₂
      simpa [compileCompose] using hih

/-- Projection-based observational morphism: when every layer projects its values
    into a common observable domain `ObsVal`, transitive composition yields direct
    equality on `ObsVal` with no existential overhead. -/
structure ObsLayerMorphism (ObsVal : Type)
    (L₁ L₂ : SemLayer) (obs₁ : L₁.Val → ObsVal) (obs₂ : L₂.Val → ObsVal) where
  compile : L₁.Prog → Except ErrKind L₂.Prog
  envRel  : L₁.Env → L₂.Env → Prop
  wf_pres : ∀ p₁ p₂, L₁.wf p₁ → compile p₁ = .ok p₂ → L₂.wf p₂
  bisim   : ∀ p₁ p₂ e₁ e₂,
    L₁.wf p₁ →
    compile p₁ = .ok p₂ →
    envRel e₁ e₂ →
    OutcomeRel (fun v₁ v₂ => obs₁ v₁ = obs₂ v₂) (L₁.eval p₁ e₁) (L₂.eval p₂ e₂)

/-- Convert an `ObsLayerMorphism` into a general `LayerMorphism`. -/
def ObsLayerMorphism.toLayerMorphism {ObsVal : Type}
    {L₁ L₂ : SemLayer} {obs₁ : L₁.Val → ObsVal} {obs₂ : L₂.Val → ObsVal}
    (m : ObsLayerMorphism ObsVal L₁ L₂ obs₁ obs₂) : LayerMorphism L₁ L₂ where
  compile := m.compile
  envRel  := m.envRel
  valRel  := fun v₁ v₂ => obs₁ v₁ = obs₂ v₂
  wf_pres := m.wf_pres
  bisim   := m.bisim

/-- Direct transitive composition of two `ObsLayerMorphism`s preserving exact
    observable equality `obs₁ v₁ = obs₃ v₃`. -/
def ObsLayerMorphism.comp {ObsVal : Type}
    {L₁ L₂ L₃ : SemLayer}
    {obs₁ : L₁.Val → ObsVal} {obs₂ : L₂.Val → ObsVal} {obs₃ : L₃.Val → ObsVal}
    (m₁ : ObsLayerMorphism ObsVal L₁ L₂ obs₁ obs₂)
    (m₂ : ObsLayerMorphism ObsVal L₂ L₃ obs₂ obs₃) :
    ObsLayerMorphism ObsVal L₁ L₃ obs₁ obs₃ where
  compile := compileCompose m₁.compile m₂.compile
  envRel  := RelComp m₁.envRel m₂.envRel
  wf_pres := fun p₁ p₃ hwf₁ hc => by
    unfold compileCompose at hc
    cases h1 : m₁.compile p₁ with
    | error e => rw [h1] at hc; cases hc
    | ok p₂ =>
      rw [h1] at hc
      exact m₂.wf_pres p₂ p₃ (m₁.wf_pres p₁ p₂ hwf₁ h1) hc
  bisim := fun p₁ p₃ e₁ e₃ hwf₁ hc ⟨e₂, he₁₂, he₂₃⟩ => by
    unfold compileCompose at hc
    cases h1 : m₁.compile p₁ with
    | error e => rw [h1] at hc; cases hc
    | ok p₂ =>
      rw [h1] at hc
      have hwf₂ := m₁.wf_pres p₁ p₂ hwf₁ h1
      have h12 := m₁.bisim p₁ p₂ e₁ e₂ hwf₁ h1 he₁₂
      have h23 := m₂.bisim p₂ p₃ e₂ e₃ hwf₂ hc he₂₃
      exact outcomeRel_trans (fun _ _ _ h₁ h₂ => h₁.trans h₂) h12 h23

/-! ## 3. Shared Register & Environment Primitives -/

abbrev VReg := Nat
abbrev RegFile := VReg → Int

/-- Constructive point update on total maps `Nat → α`. -/
def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun x => if x = k then v else f x

theorem upd_eq {α : Type} (f : Nat → α) (k : Nat) (v : α) :
    upd f k v k = v := by
  simp [upd]

theorem upd_ne {α : Type} (f : Nat → α) (k x : Nat) (v : α) (hne : x ≠ k) :
    upd f k v x = f x := by
  simp [upd, hne]

/-- Binary arithmetic operators shared across `Kernel`, `ZIR`, `PE`, `LowZIR`, and `Machine`. -/
inductive BinOp where
  | add
  | sub
  | mul
  | sdiv
  deriving DecidableEq, Repr

/-- Fail-closed binary operation semantics: `sdiv` traps with `.divByZero` when divisor is 0. -/
def evalBinOp (op : BinOp) (a b : Int) : Outcome Int :=
  match op with
  | .add  => .ok (a + b) []
  | .sub  => .ok (a - b) []
  | .mul  => .ok (a * b) []
  | .sdiv => if b == 0 then .err .divByZero [] else .ok (a / b) []

/-! ## 4. Layer 0: `Kernel` (High-Level Structured Expression AST) -/

/-- High-level Zed Kernel expression AST. -/
inductive KExpr where
  | lit (n : Int)
  | var (x : Nat)
  | bin (op : BinOp) (lhs rhs : KExpr)
  | ifZero (cond tBranch fBranch : KExpr)
  | letIn (x : Nat) (rhs body : KExpr)
  | emit (e : KExpr)
  | fail (k : ErrKind)
  deriving DecidableEq, Repr

/-- Kernel program paired with its declared input-variable arity (`numInputs`). -/
structure KProg where
  numInputs : Nat
  body      : KExpr
  deriving DecidableEq, Repr

/-- Static lexical scope well-formedness: every free variable reference satisfies `defined`. -/
def KExpr.wfIn (defined : Nat → Prop) : KExpr → Prop
  | .lit _           => True
  | .var x           => defined x
  | .bin _ a b       => a.wfIn defined ∧ b.wfIn defined
  | .ifZero c t f    => c.wfIn defined ∧ t.wfIn defined ∧ f.wfIn defined
  | .letIn x rhs b   => rhs.wfIn defined ∧ b.wfIn (fun y => y = x ∨ defined y)
  | .emit e          => e.wfIn defined
  | .fail _          => True

/-- Monotonicity of `KExpr.wfIn` under scope widening. -/
theorem KExpr.wfIn_mono {e : KExpr} {d₁ d₂ : Nat → Prop}
    (himp : ∀ x, d₁ x → d₂ x) (h : e.wfIn d₁) : e.wfIn d₂ := by
  induction e generalizing d₁ d₂ with
  | lit _ => trivial
  | var x => exact himp x h
  | bin _ a b iha ihb => exact ⟨iha himp h.1, ihb himp h.2⟩
  | ifZero c t f ihc iht ihf => exact ⟨ihc himp h.1, iht himp h.2.1, ihf himp h.2.2⟩
  | letIn x rhs b ihr ihb =>
    refine ⟨ihr himp h.1, ihb (fun y hy => ?_) h.2⟩
    cases hy with
    | inl hEq => exact Or.inl hEq
    | inr hd1 => exact Or.inr (himp y hd1)
  | emit e ih => exact ih himp h
  | fail _ => trivial

/-- Big-step fail-closed evaluator for `Kernel` expressions. -/
def evalKernelExpr (e : KExpr) (env : Nat → Int) : Outcome Int :=
  match e with
  | .lit n => .ok n []
  | .var x => .ok (env x) []
  | .bin op a b =>
    (evalKernelExpr a env).bind fun va =>
      (evalKernelExpr b env).bind fun vb =>
        evalBinOp op va vb
  | .ifZero c t f =>
    (evalKernelExpr c env).bind fun vc =>
      let taken := vc == 0
      (if taken then evalKernelExpr t env else evalKernelExpr f env).consObs (.branchObs taken)
  | .letIn x rhs body =>
    (evalKernelExpr rhs env).bind fun vr =>
      evalKernelExpr body (upd env x vr)
  | .emit e =>
    (evalKernelExpr e env).bind fun v =>
      .ok v [.emitVal v]
  | .fail k => .err k []

def evalKernelProg (p : KProg) (env : Nat → Int) : Outcome Int :=
  evalKernelExpr p.body env

/-- Layer 0 (`Kernel`) semantic layer instance. -/
def KernelLayer : SemLayer where
  Prog := KProg
  Env  := Nat → Int
  Val  := Int
  wf   := fun p => p.body.wfIn (fun x => x < p.numInputs)
  eval := evalKernelProg

/-! ## 5. Layer 1: `ZIR` (ANF / Virtual-Register Structured IR) & Pass 1 (`Kernel -> ZIR`) -/

/-- ZIR three-address virtual-register statements with structured `branchZero`. -/
inductive ZirStmt where
  | constI (dst : VReg) (n : Int)
  | copy (dst src : VReg)
  | binOp (dst : VReg) (op : BinOp) (lhs rhs : VReg)
  | emitReg (src : VReg)
  | obsBranch (taken : Bool)
  | branchZero (cond : VReg) (tBlock fBlock : List ZirStmt) (dst tRes fRes : VReg)
  | trap (k : ErrKind)

/-- A ZIR program with its statement body, return register, and register high-water mark. -/
structure ZirProg where
  numInputs : Nat
  body      : List ZirStmt
  retReg    : VReg
  nextFree  : VReg

mutual
/-- Operational semantics of a single `ZirStmt`. -/
def evalZirStmt (st : ZirStmt) (regs : RegFile) : Outcome RegFile :=
  match st with
  | .constI dst n => .ok (upd regs dst n) []
  | .copy dst src => .ok (upd regs dst (regs src)) []
  | .binOp dst op lhs rhs =>
    (evalBinOp op (regs lhs) (regs rhs)).mapVal (fun v => upd regs dst v)
  | .emitReg src => .ok regs [.emitVal (regs src)]
  | .obsBranch taken => .ok regs [.branchObs taken]
  | .branchZero cond tBlock fBlock dst tRes fRes =>
    let taken := regs cond == 0
    let branchRes :=
      if taken then
        (evalZirBlock tBlock regs).mapVal (fun r => upd r dst (r tRes))
      else
        (evalZirBlock fBlock regs).mapVal (fun r => upd r dst (r fRes))
    branchRes.consObs (.branchObs taken)
  | .trap k => .err k []

/-- Operational semantics of a list of `ZirStmt`s. -/
def evalZirBlock (stmts : List ZirStmt) (regs : RegFile) : Outcome RegFile :=
  match stmts with
  | [] => .ok regs []
  | s :: ss => (evalZirStmt s regs).bind (evalZirBlock ss)
end

/-- Program-level ZIR evaluator returning the value in `p.retReg`. -/
def evalZirProg (p : ZirProg) (regs : RegFile) : Outcome Int :=
  (evalZirBlock p.body regs).mapVal (fun r => r p.retReg)

theorem evalZirBlock_append (s1 s2 : List ZirStmt) (regs : RegFile) :
    evalZirBlock (s1 ++ s2) regs = (evalZirBlock s1 regs).bind (evalZirBlock s2) := by
  induction s1 generalizing regs with
  | nil =>
    simp [evalZirBlock, Outcome.bind, Outcome.prependTrace_nil]
  | cons s ss ih =>
    simp only [List.cons_append, evalZirBlock, Outcome.bind_assoc]
    cases evalZirStmt s regs with
    | err k tr => rfl
    | ok r1 tr1 =>
      simp only [Outcome.bind, ih r1]

/-- Layer 1 (`ZIR`) semantic layer instance. -/
def ZirLayer : SemLayer where
  Prog := ZirProg
  Env  := RegFile
  Val  := Int
  wf   := fun p => p.numInputs ≤ p.nextFree ∧ p.retReg < p.nextFree
  eval := evalZirProg

/-- Pass 1 compiler: lower a `Kernel` expression to ZIR statements with monotonic
    fresh virtual-register allocation starting at `next`. -/
def lowerKExpr (e : KExpr) (vmap : Nat → VReg) (next : VReg) :
    List ZirStmt × VReg × VReg :=
  match e with
  | .lit n =>
    ([.constI next n], next, next + 1)
  | .var x =>
    ([], vmap x, next)
  | .bin op a b =>
    let (s1, r1, n1) := lowerKExpr a vmap next
    let (s2, r2, n2) := lowerKExpr b vmap n1
    (s1 ++ s2 ++ [.binOp n2 op r1 r2], n2, n2 + 1)
  | .ifZero c t f =>
    let (sc, rc, n1) := lowerKExpr c vmap next
    let (st, rt, n2) := lowerKExpr t vmap n1
    let (sf, rf, n3) := lowerKExpr f vmap n2
    (sc ++ [.branchZero rc st sf n3 rt rf], n3, n3 + 1)
  | .letIn x rhs body =>
    let (sr, rr, n1) := lowerKExpr rhs vmap next
    let (sb, rb, n2) := lowerKExpr body (upd vmap x rr) n1
    (sr ++ sb, rb, n2)
  | .emit inner =>
    let (si, ri, n1) := lowerKExpr inner vmap next
    (si ++ [.emitReg ri], ri, n1)
  | .fail k =>
    ([.trap k], next, next + 1)

/-- Top-level Pass 1 (`Kernel -> ZIR`) compiler function. -/
def lowerKernelToZir (p : KProg) : Except ErrKind ZirProg :=
  let (body, retReg, nextFree) := lowerKExpr p.body (fun x => x) p.numInputs
  .ok { numInputs := p.numInputs, body := body, retReg := retReg, nextFree := nextFree }

/-- Monotonicity and result-register bound for `lowerKExpr`. -/
theorem lowerKExpr_bounds (e : KExpr) (defined : Nat → Prop) (vmap : Nat → VReg) (next : VReg)
    (hwf : e.wfIn defined)
    (hvmap : ∀ x, defined x → vmap x < next) :
    let res := lowerKExpr e vmap next
    next ≤ res.2.2 ∧ res.2.1 < res.2.2 := by
  induction e generalizing defined vmap next with
  | lit n =>
    simp [lowerKExpr]
  | var x =>
    simp only [lowerKExpr]
    exact ⟨Nat.le_refl _, hvmap x hwf⟩
  | bin op a b iha ihb =>
    simp only [lowerKExpr]
    have ha := iha defined vmap next hwf.1 hvmap
    have hb := ihb defined vmap (lowerKExpr a vmap next).2.2 hwf.2
      (fun x hx => Nat.lt_of_lt_of_le (hvmap x hx) ha.1)
    exact ⟨Nat.le_trans ha.1 (Nat.le_trans hb.1 (Nat.le_succ _)), Nat.lt_succ_self _⟩
  | ifZero c t f ihc iht ihf =>
    simp only [lowerKExpr]
    have hc := ihc defined vmap next hwf.1 hvmap
    have ht := iht defined vmap (lowerKExpr c vmap next).2.2 hwf.2.1
      (fun x hx => Nat.lt_of_lt_of_le (hvmap x hx) hc.1)
    have hf := ihf defined vmap (lowerKExpr t vmap (lowerKExpr c vmap next).2.2).2.2 hwf.2.2
      (fun x hx => Nat.lt_of_lt_of_le (hvmap x hx) (Nat.le_trans hc.1 ht.1))
    exact ⟨Nat.le_trans hc.1 (Nat.le_trans ht.1 (Nat.le_trans hf.1 (Nat.le_succ _))),
      Nat.lt_succ_self _⟩
  | letIn x rhs body ihr ihb =>
    simp only [lowerKExpr]
    have hr := ihr defined vmap next hwf.1 hvmap
    have hvmap' : ∀ y, (y = x ∨ defined y) →
        upd vmap x (lowerKExpr rhs vmap next).2.1 y < (lowerKExpr rhs vmap next).2.2 := by
      intro y hy
      by_cases hyx : y = x
      · subst hyx; simp [upd_eq, hr.2]
      · simp only [upd_ne _ _ _ _ hyx]
        cases hy with
        | inl hEq => exact absurd hEq hyx
        | inr hdef => exact Nat.lt_of_lt_of_le (hvmap y hdef) hr.1
    have hb := ihb (fun y => y = x ∨ defined y) (upd vmap x (lowerKExpr rhs vmap next).2.1)
      (lowerKExpr rhs vmap next).2.2 hwf.2 hvmap'
    exact ⟨Nat.le_trans hr.1 hb.1, hb.2⟩
  | emit inner ih =>
    simp only [lowerKExpr]
    exact ih defined vmap next hwf hvmap
  | fail k =>
    simp [lowerKExpr]

/-- Frame-preservation & correctness theorem for Pass 1 (`lowerKExpr`):
    Evaluating the lowered ZIR statements produces the exact same outcome as
    `evalKernelExpr` (value at `resReg`, identical trace, identical fail-closed
    errors) AND leaves every register `< next` completely unmodified. -/
theorem lowerKExpr_sound (e : KExpr) (defined : Nat → Prop) (vmap : Nat → VReg) (next : VReg)
    (env : Nat → Int) (regs : RegFile)
    (hwf : e.wfIn defined)
    (hvmap : ∀ x, defined x → vmap x < next)
    (hagree : ∀ x, defined x → regs (vmap x) = env x) :
    let res := lowerKExpr e vmap next
    OutcomeRel
      (fun v regs' => regs' res.2.1 = v ∧ ∀ r, r < next → regs' r = regs r)
      (evalKernelExpr e env)
      (evalZirBlock res.1 regs) := by
  induction e generalizing defined vmap next env regs with
  | lit n =>
    simp only [lowerKExpr, evalKernelExpr, evalZirBlock, evalZirStmt, Outcome.bind,
      Outcome.prependTrace_nil]
    apply OutcomeRel.ok
    refine ⟨upd_eq regs next n, fun r hr => upd_ne regs next r n (Nat.ne_of_lt hr)⟩
  | var x =>
    simp only [lowerKExpr, evalKernelExpr, evalZirBlock]
    apply OutcomeRel.ok
    exact ⟨hagree x hwf, fun _ _ => rfl⟩
  | bin op a b iha ihb =>
    simp only [lowerKExpr, evalKernelExpr]
    have haB := lowerKExpr_bounds a defined vmap next hwf.1 hvmap
    have ha := iha defined vmap next env regs hwf.1 hvmap hagree
    rw [evalZirBlock_append, evalZirBlock_append, Outcome.bind_assoc]
    apply outcomeRel_bind ha
    intro va regs1 ⟨hva, hframe1⟩
    have hvmap1 : ∀ x, defined x → vmap x < (lowerKExpr a vmap next).2.2 :=
      fun x hx => Nat.lt_of_lt_of_le (hvmap x hx) haB.1
    have hagree1 : ∀ x, defined x → regs1 (vmap x) = env x :=
      fun x hx => (hframe1 (vmap x) (hvmap x hx)).trans (hagree x hx)
    have hbB := lowerKExpr_bounds b defined vmap (lowerKExpr a vmap next).2.2 hwf.2 hvmap1
    have hb := ihb defined vmap (lowerKExpr a vmap next).2.2 env regs1 hwf.2 hvmap1 hagree1
    apply outcomeRel_bind hb
    intro vb regs2 ⟨hvb, hframe2⟩
    simp only [evalZirBlock, evalZirStmt, Outcome.bind_pure_right]
    have hr1_eq : regs2 (lowerKExpr a vmap next).2.1 = va :=
      (hframe2 _ haB.2).trans hva
    rw [hr1_eq, hvb]
    cases evalBinOp op va vb with
    | err k tr => exact .err
    | ok v tr =>
      apply OutcomeRel.ok
      dsimp only
      refine ⟨upd_eq _ _ _, fun r hr => ?_⟩
      have hr_lt2 : r < (lowerKExpr b vmap (lowerKExpr a vmap next).2.2).2.2 :=
        Nat.lt_of_lt_of_le hr (Nat.le_trans haB.1 hbB.1)
      rw [upd_ne _ _ _ _ (Nat.ne_of_lt hr_lt2)]
      rw [hframe2 r (Nat.lt_of_lt_of_le hr haB.1)]
      exact hframe1 r hr
  | ifZero c t f ihc iht ihf =>
    simp only [lowerKExpr, evalKernelExpr]
    have hcB := lowerKExpr_bounds c defined vmap next hwf.1 hvmap
    have hc := ihc defined vmap next env regs hwf.1 hvmap hagree
    rw [evalZirBlock_append]
    apply outcomeRel_bind hc
    intro vc regs1 ⟨hvc, hframe1⟩
    simp only [evalZirBlock, evalZirStmt, Outcome.bind_pure_right]
    rw [hvc]
    apply outcomeRel_consObs
    have hvmap1 : ∀ x, defined x → vmap x < (lowerKExpr c vmap next).2.2 :=
      fun x hx => Nat.lt_of_lt_of_le (hvmap x hx) hcB.1
    have hagree1 : ∀ x, defined x → regs1 (vmap x) = env x :=
      fun x hx => (hframe1 (vmap x) (hvmap x hx)).trans (hagree x hx)
    have htB := lowerKExpr_bounds t defined vmap (lowerKExpr c vmap next).2.2 hwf.2.1 hvmap1
    have hvmap2 : ∀ x, defined x →
        vmap x < (lowerKExpr t vmap (lowerKExpr c vmap next).2.2).2.2 :=
      fun x hx => Nat.lt_of_lt_of_le (hvmap1 x hx) htB.1
    have hfB := lowerKExpr_bounds f defined vmap
      (lowerKExpr t vmap (lowerKExpr c vmap next).2.2).2.2 hwf.2.2 hvmap2
    cases hcond : (vc == 0) with
    | true =>
      simp only [↓reduceIte]
      have ht := iht defined vmap (lowerKExpr c vmap next).2.2 env regs1 hwf.2.1 hvmap1 hagree1
      dsimp only at ht
      generalize evalKernelExpr t env = ot1 at ht ⊢
      generalize evalZirBlock (lowerKExpr t vmap (lowerKExpr c vmap next).2.2).1 regs1 = ot2 at ht ⊢
      cases ht with
      | err => exact .err
      | ok hpair =>
        rcases hpair with ⟨hvt, hfrt⟩
        apply OutcomeRel.ok
        dsimp only
        refine ⟨by rw [upd_eq, hvt], fun r hr => ?_⟩
        have hr_lt3 :
            r < (lowerKExpr f vmap (lowerKExpr t vmap (lowerKExpr c vmap next).2.2).2.2).2.2 :=
          Nat.lt_of_lt_of_le hr (Nat.le_trans hcB.1 (Nat.le_trans htB.1 hfB.1))
        rw [upd_ne _ _ _ _ (Nat.ne_of_lt hr_lt3)]
        rw [hfrt r (Nat.lt_of_lt_of_le hr hcB.1)]
        exact hframe1 r hr
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hf := ihf defined vmap (lowerKExpr t vmap (lowerKExpr c vmap next).2.2).2.2
        env regs1 hwf.2.2 hvmap2 hagree1
      dsimp only at hf
      generalize evalKernelExpr f env = of1 at hf ⊢
      generalize evalZirBlock (lowerKExpr f vmap (lowerKExpr t vmap (lowerKExpr c vmap next).2.2).2.2).1 regs1 = of2 at hf ⊢
      cases hf with
      | err => exact .err
      | ok hpair =>
        rcases hpair with ⟨hvf, hfrf⟩
        apply OutcomeRel.ok
        dsimp only
        refine ⟨by rw [upd_eq, hvf], fun r hr => ?_⟩
        have hr_lt3 :
            r < (lowerKExpr f vmap (lowerKExpr t vmap (lowerKExpr c vmap next).2.2).2.2).2.2 :=
          Nat.lt_of_lt_of_le hr (Nat.le_trans hcB.1 (Nat.le_trans htB.1 hfB.1))
        rw [upd_ne _ _ _ _ (Nat.ne_of_lt hr_lt3)]
        rw [hfrf r (Nat.lt_of_lt_of_le hr (Nat.le_trans hcB.1 htB.1))]
        exact hframe1 r hr
  | letIn x rhs body ihr ihb =>
    simp only [lowerKExpr, evalKernelExpr]
    have hrB := lowerKExpr_bounds rhs defined vmap next hwf.1 hvmap
    have hr := ihr defined vmap next env regs hwf.1 hvmap hagree
    rw [evalZirBlock_append]
    apply outcomeRel_bind hr
    intro vr regs1 ⟨hvr, hframe1⟩
    have hvmap' : ∀ y, (y = x ∨ defined y) →
        upd vmap x (lowerKExpr rhs vmap next).2.1 y < (lowerKExpr rhs vmap next).2.2 := by
      intro y hy
      by_cases hyx : y = x
      · subst hyx; simp [upd_eq, hrB.2]
      · simp only [upd_ne _ _ _ _ hyx]
        cases hy with
        | inl hEq => exact absurd hEq hyx
        | inr hdef => exact Nat.lt_of_lt_of_le (hvmap y hdef) hrB.1
    have hagree' : ∀ y, (y = x ∨ defined y) →
        regs1 (upd vmap x (lowerKExpr rhs vmap next).2.1 y) = upd env x vr y := by
      intro y hy
      by_cases hyx : y = x
      · subst hyx; simp [upd_eq, hvr]
      · simp only [upd_ne _ _ _ _ hyx]
        cases hy with
        | inl hEq => exact absurd hEq hyx
        | inr hdef => exact (hframe1 (vmap y) (hvmap y hdef)).trans (hagree y hdef)
    have hb := ihb (fun y => y = x ∨ defined y) (upd vmap x (lowerKExpr rhs vmap next).2.1)
      (lowerKExpr rhs vmap next).2.2 (upd env x vr) regs1 hwf.2 hvmap' hagree'
    exact outcomeRel_mono
      (fun v r ⟨hv, hfrb⟩ =>
        ⟨hv, fun q hq => (hfrb q (Nat.lt_of_lt_of_le hq hrB.1)).trans (hframe1 q hq)⟩)
      hb
  | emit inner ih =>
    simp only [lowerKExpr, evalKernelExpr]
    have hi := ih defined vmap next env regs hwf hvmap hagree
    rw [evalZirBlock_append]
    apply outcomeRel_bind hi
    intro vi regs1 ⟨hvi, hframe1⟩
    simp only [evalZirBlock, evalZirStmt, Outcome.bind_pure_right]
    rw [hvi]
    exact .ok ⟨hvi, hframe1⟩
  | fail k =>
    simp only [lowerKExpr, evalKernelExpr, evalZirBlock, evalZirStmt, Outcome.bind]
    exact .err

/-- Verified Pass 1 morphism: `Kernel -> ZIR`. -/
def morphKernelToZir : LayerMorphism KernelLayer ZirLayer where
  compile := lowerKernelToZir
  envRel  := Eq
  valRel  := Eq
  wf_pres := fun p₁ p₂ hwf hc => by
    unfold lowerKernelToZir at hc
    cases hc
    exact lowerKExpr_bounds p₁.body (fun x => x < p₁.numInputs) (fun x => x) p₁.numInputs
      hwf (fun _ hx => hx)
  bisim := fun p₁ p₂ e₁ e₂ hwf hc he => by
    subst he
    unfold lowerKernelToZir at hc
    cases hc
    simp only [KernelLayer, ZirLayer, evalKernelProg, evalZirProg]
    have hs := lowerKExpr_sound p₁.body (fun x => x < p₁.numInputs) (fun x => x) p₁.numInputs
      e₁ e₁ hwf (fun _ hx => hx) (fun _ _ => rfl)
    have hmap := outcomeRel_mapVal
      (f₁ := fun v => v)
      (f₂ := fun r => r (lowerKExpr p₁.body (fun x => x) p₁.numInputs).2.1)
      (RW := Eq)
      (fun _ _ h => h.1.symm)
      hs
    cases h : evalKernelExpr p₁.body e₁ with
    | ok v tr =>
      rw [h] at hmap
      simpa [Outcome.mapVal] using hmap
    | err k tr =>
      rw [h] at hmap
      simpa [Outcome.mapVal] using hmap

/-! ## 6. Layer 2: `PE` (Partially Evaluated ZIR) & Pass 2 (`ZIR -> PE`) -/

/-- Layer 2 (`PE`) shares the `ZirProg` representation after constant folding,
    algebraic identity simplification, and dead-branch elimination. -/
abbrev PeProg := ZirProg

def PeLayer : SemLayer := ZirLayer

/-- Static constant environment mapping virtual registers to statically known `Int`s. -/
abbrev ConstEnv := VReg → Option Int

/-- Empty static constant environment. -/
def ConstEnv.empty : ConstEnv := fun _ => none

/-- Invariant linking a static `ConstEnv` to a runtime `RegFile`. -/
def ConstAgree (cenv : ConstEnv) (regs : RegFile) : Prop :=
  ∀ r v, cenv r = some v → regs r = v

theorem constAgree_empty (regs : RegFile) : ConstAgree ConstEnv.empty regs := by
  intro r v h
  cases h

theorem constAgree_upd_some {cenv : ConstEnv} {regs : RegFile}
    (ha : ConstAgree cenv regs) (dst : VReg) (n : Int) :
    ConstAgree (upd cenv dst (some n)) (upd regs dst n) := by
  intro r v h
  by_cases hrd : r = dst
  · subst hrd
    rw [upd_eq] at h ⊢
    cases h
    rfl
  · rw [upd_ne _ _ _ _ hrd] at h ⊢
    exact ha r v h

theorem constAgree_upd_none {cenv : ConstEnv} {regs : RegFile}
    (ha : ConstAgree cenv regs) (dst : VReg) (n : Int) :
    ConstAgree (upd cenv dst none) (upd regs dst n) := by
  intro r v h
  by_cases hrd : r = dst
  · subst hrd
    rw [upd_eq] at h
    cases h
  · rw [upd_ne _ _ _ _ hrd] at h ⊢
    exact ha r v h

/-- Non-recursive partial evaluation helper for `copy dst src`. -/
def peCopy (cenv : ConstEnv) (dst src : VReg) : List ZirStmt × ConstEnv :=
  match cenv src with
  | some v => ([.constI dst v], upd cenv dst (some v))
  | none   => ([.copy dst src], upd cenv dst none)

/-- Soundness of `peCopy`: preserves exact register state and `ConstAgree`. -/
theorem peCopy_sound (cenv : ConstEnv) (dst src : VReg) (regs : RegFile)
    (ha : ConstAgree cenv regs) :
    OutcomeRel
      (fun r₁ r₂ => r₁ = r₂ ∧ ConstAgree (peCopy cenv dst src).2 r₂)
      (evalZirStmt (.copy dst src) regs)
      (evalZirBlock (peCopy cenv dst src).1 regs) := by
  simp only [peCopy, evalZirStmt]
  cases hc : cenv src with
  | none =>
    simp only [evalZirBlock, evalZirStmt, Outcome.bind_pure_right]
    exact .ok ⟨rfl, constAgree_upd_none ha dst _⟩
  | some v =>
    have hv : regs src = v := ha src v hc
    simp only [evalZirBlock, evalZirStmt, Outcome.bind_pure_right, hv]
    exact .ok ⟨rfl, constAgree_upd_some ha dst v⟩

/- Partial evaluation of `ZirStmt` / `List ZirStmt` under static constant environment `cenv`:
   - Constant folds `binOp` (turning constant `/ 0` into fail-closed `.trap .divByZero`)
   - Applies algebraic identities (`x + 0`, `x - 0`, `x * 1`, `x * 0`)
   - Eliminates dead branches in `branchZero` when `cond` is statically known while
     emitting `.obsBranch taken` to preserve exact observable traces. -/
mutual
/-- Partial evaluation of a single `ZirStmt`. -/
def peStmt (cenv : ConstEnv) (st : ZirStmt) : List ZirStmt × ConstEnv :=
  match st with
  | .constI dst n =>
    ([.constI dst n], upd cenv dst (some n))
  | .copy dst src =>
    peCopy cenv dst src
  | .binOp dst op lhs rhs =>
    match cenv lhs, cenv rhs with
    | some a, some b =>
      match op with
      | .add  => ([.constI dst (a + b)], upd cenv dst (some (a + b)))
      | .sub  => ([.constI dst (a - b)], upd cenv dst (some (a - b)))
      | .mul  => ([.constI dst (a * b)], upd cenv dst (some (a * b)))
      | .sdiv =>
        if b == 0 then ([.trap .divByZero], ConstEnv.empty)
        else ([.constI dst (a / b)], upd cenv dst (some (a / b)))
    | none, some b =>
      match op with
      | .add =>
        if b == 0 then ([.copy dst lhs], upd cenv dst none)
        else ([.binOp dst .add lhs rhs], upd cenv dst none)
      | .sub =>
        if b == 0 then ([.copy dst lhs], upd cenv dst none)
        else ([.binOp dst .sub lhs rhs], upd cenv dst none)
      | .mul =>
        if b == 1 then ([.copy dst lhs], upd cenv dst none)
        else if b == 0 then ([.constI dst 0], upd cenv dst (some 0))
        else ([.binOp dst .mul lhs rhs], upd cenv dst none)
      | .sdiv =>
        if b == 0 then ([.trap .divByZero], ConstEnv.empty)
        else ([.binOp dst .sdiv lhs rhs], upd cenv dst none)
    | some a, none =>
      match op with
      | .add =>
        if a == 0 then ([.copy dst rhs], upd cenv dst none)
        else ([.binOp dst .add lhs rhs], upd cenv dst none)
      | .mul =>
        if a == 1 then ([.copy dst rhs], upd cenv dst none)
        else if a == 0 then ([.constI dst 0], upd cenv dst (some 0))
        else ([.binOp dst .mul lhs rhs], upd cenv dst none)
      | _ => ([.binOp dst op lhs rhs], upd cenv dst none)
    | none, none =>
      ([.binOp dst op lhs rhs], upd cenv dst none)
  | .emitReg src =>
    ([.emitReg src], cenv)
  | .obsBranch taken =>
    ([.obsBranch taken], cenv)
  | .branchZero cond tBlock fBlock dst tRes fRes =>
    match cenv cond with
    | some vc =>
      if vc == 0 then
        let (pt, ct) := peBlock cenv tBlock
        let (pCopy, cOut) := peCopy ct dst tRes
        (.obsBranch true :: (pt ++ pCopy), cOut)
      else
        let (pf, cf) := peBlock cenv fBlock
        let (pCopy, cOut) := peCopy cf dst fRes
        (.obsBranch false :: (pf ++ pCopy), cOut)
    | none =>
      let (pt, _) := peBlock cenv tBlock
      let (pf, _) := peBlock cenv fBlock
      ([.branchZero cond pt pf dst tRes fRes], ConstEnv.empty)
  | .trap k =>
    ([.trap k], ConstEnv.empty)

/-- Partial evaluation of a block of `ZirStmt`s. -/
def peBlock (cenv : ConstEnv) (stmts : List ZirStmt) : List ZirStmt × ConstEnv :=
  match stmts with
  | [] => ([], cenv)
  | s :: ss =>
    let (ps, c1) := peStmt cenv s
    let (pss, c2) := peBlock c1 ss
    (ps ++ pss, c2)
end

/-- Top-level Pass 2 (`ZIR -> PE`) compiler function. -/
def lowerZirToPe (p : ZirProg) : Except ErrKind PeProg :=
  let (peBody, _) := peBlock ConstEnv.empty p.body
  .ok { numInputs := p.numInputs, body := peBody, retReg := p.retReg, nextFree := p.nextFree }

/- Soundness of Partial Evaluation (`peStmt` & `peBlock`):
   Under `ConstAgree cenv regs`, the partially evaluated code produces the
   exact same `Outcome RegFile` (identical register file, identical trace,
   identical fail-closed error) AND maintains `ConstAgree` for the exit `ConstEnv`. -/
mutual
/-- Soundness of partial evaluation for a single `ZirStmt`. -/
theorem peStmt_sound (cenv : ConstEnv) (st : ZirStmt) (regs : RegFile)
    (ha : ConstAgree cenv regs) :
    OutcomeRel
      (fun r₁ r₂ => r₁ = r₂ ∧ ConstAgree (peStmt cenv st).2 r₂)
      (evalZirStmt st regs)
      (evalZirBlock (peStmt cenv st).1 regs) := by
  cases st with
  | constI dst n =>
    simp only [peStmt, evalZirStmt, evalZirBlock, Outcome.bind_pure_right]
    exact .ok ⟨rfl, constAgree_upd_some ha dst n⟩
  | copy dst src =>
    exact peCopy_sound cenv dst src regs ha
  | binOp dst op lhs rhs =>
    simp only [peStmt, evalZirStmt]
    cases hl : cenv lhs with
    | some a =>
      have hla : regs lhs = a := ha lhs a hl
      cases hr : cenv rhs with
      | some b =>
        have hrb : regs rhs = b := ha rhs b hr
        cases op with
        | add =>
          simp only [evalBinOp, Outcome.mapVal, evalZirBlock, evalZirStmt, Outcome.bind_pure_right,
            hla, hrb]
          exact .ok ⟨rfl, constAgree_upd_some ha dst (a + b)⟩
        | sub =>
          simp only [evalBinOp, Outcome.mapVal, evalZirBlock, evalZirStmt, Outcome.bind_pure_right,
            hla, hrb]
          exact .ok ⟨rfl, constAgree_upd_some ha dst (a - b)⟩
        | mul =>
          simp only [evalBinOp, Outcome.mapVal, evalZirBlock, evalZirStmt, Outcome.bind_pure_right,
            hla, hrb]
          exact .ok ⟨rfl, constAgree_upd_some ha dst (a * b)⟩
        | sdiv =>
          cases hb0 : (b == 0) with
          | true =>
            simp only [evalBinOp, Outcome.mapVal, evalZirBlock, evalZirStmt, Outcome.bind,
              hrb, hb0, ↓reduceIte]
            exact .err
          | false =>
            simp only [evalBinOp, Outcome.mapVal, evalZirBlock, evalZirStmt, Outcome.bind_pure_right,
              hla, hrb, hb0, Bool.false_eq_true, ↓reduceIte]
            exact .ok ⟨rfl, constAgree_upd_some ha dst (a / b)⟩
      | none =>
        cases op with
        | add =>
          cases ha0 : (a == 0) with
          | true =>
            have ha0' : a = 0 := beq_iff_eq.mp ha0
            simp only [evalBinOp, Outcome.mapVal, hla, ha0', Int.zero_add]
            exact .ok ⟨rfl, constAgree_upd_none ha dst _⟩
          | false =>
            simp only [evalBinOp, Outcome.mapVal, evalZirBlock, evalZirStmt, Outcome.bind_pure_right,
              ha0, Bool.false_eq_true, ↓reduceIte]
            exact .ok ⟨rfl, constAgree_upd_none ha dst _⟩
        | sub =>
          simp only [evalBinOp, Outcome.mapVal, evalZirBlock, evalZirStmt, Outcome.bind_pure_right]
          exact .ok ⟨rfl, constAgree_upd_none ha dst _⟩
        | mul =>
          cases ha1 : (a == 1) with
          | true =>
            have ha1' : a = 1 := beq_iff_eq.mp ha1
            simp only [evalBinOp, Outcome.mapVal, hla, ha1', Int.one_mul]
            exact .ok ⟨rfl, constAgree_upd_none ha dst _⟩
          | false =>
            cases ha0 : (a == 0) with
            | true =>
              have ha0' : a = 0 := beq_iff_eq.mp ha0
              simp only [evalBinOp, Outcome.mapVal, hla, ha0', Int.zero_mul]
              exact .ok ⟨rfl, constAgree_upd_some ha dst 0⟩
            | false =>
              simp only [evalBinOp, Outcome.mapVal, evalZirBlock, evalZirStmt,
                Outcome.bind_pure_right, ha1, ha0, Bool.false_eq_true, ↓reduceIte]
              exact .ok ⟨rfl, constAgree_upd_none ha dst _⟩
        | sdiv =>
          simp only [evalBinOp, evalZirBlock, evalZirStmt, Outcome.bind_pure_right]
          cases hrb0 : (regs rhs == 0) with
          | true =>
            simp only [↓reduceIte, Outcome.mapVal]
            exact .err
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Outcome.mapVal]
            exact .ok ⟨rfl, constAgree_upd_none ha dst _⟩
    | none =>
      cases hr : cenv rhs with
      | some b =>
        have hrb : regs rhs = b := ha rhs b hr
        cases op with
        | add =>
          cases hb0 : (b == 0) with
          | true =>
            have hb0' : b = 0 := beq_iff_eq.mp hb0
            simp only [evalBinOp, Outcome.mapVal, hrb, hb0', Int.add_zero]
            exact .ok ⟨rfl, constAgree_upd_none ha dst _⟩
          | false =>
            simp only [evalBinOp, Outcome.mapVal, evalZirBlock, evalZirStmt, Outcome.bind_pure_right,
              hb0, Bool.false_eq_true, ↓reduceIte]
            exact .ok ⟨rfl, constAgree_upd_none ha dst _⟩
        | sub =>
          cases hb0 : (b == 0) with
          | true =>
            have hb0' : b = 0 := beq_iff_eq.mp hb0
            simp only [evalBinOp, Outcome.mapVal, hrb, hb0', Int.sub_zero]
            exact .ok ⟨rfl, constAgree_upd_none ha dst _⟩
          | false =>
            simp only [evalBinOp, Outcome.mapVal, evalZirBlock, evalZirStmt, Outcome.bind_pure_right,
              hb0, Bool.false_eq_true, ↓reduceIte]
            exact .ok ⟨rfl, constAgree_upd_none ha dst _⟩
        | mul =>
          cases hb1 : (b == 1) with
          | true =>
            have hb1' : b = 1 := beq_iff_eq.mp hb1
            simp only [evalBinOp, Outcome.mapVal, hrb, hb1', Int.mul_one]
            exact .ok ⟨rfl, constAgree_upd_none ha dst _⟩
          | false =>
            cases hb0 : (b == 0) with
            | true =>
              have hb0' : b = 0 := beq_iff_eq.mp hb0
              simp only [evalBinOp, Outcome.mapVal, hrb, hb0', Int.mul_zero]
              exact .ok ⟨rfl, constAgree_upd_some ha dst 0⟩
            | false =>
              simp only [evalBinOp, Outcome.mapVal, evalZirBlock, evalZirStmt,
                Outcome.bind_pure_right, hb1, hb0, Bool.false_eq_true, ↓reduceIte]
              exact .ok ⟨rfl, constAgree_upd_none ha dst _⟩
        | sdiv =>
          cases hb0 : (b == 0) with
          | true =>
            simp only [evalBinOp, Outcome.mapVal, evalZirBlock, evalZirStmt, Outcome.bind,
              hrb, hb0, ↓reduceIte]
            exact .err
          | false =>
            simp only [evalBinOp, Outcome.mapVal, evalZirBlock, evalZirStmt, Outcome.bind_pure_right,
              hrb, hb0, Bool.false_eq_true, ↓reduceIte]
            exact .ok ⟨rfl, constAgree_upd_none ha dst _⟩
      | none =>
        cases op with
        | add | sub | mul =>
          simp only [evalBinOp, Outcome.mapVal, evalZirBlock, evalZirStmt, Outcome.bind_pure_right]
          exact .ok ⟨rfl, constAgree_upd_none ha dst _⟩
        | sdiv =>
          simp only [evalBinOp, evalZirBlock, evalZirStmt, Outcome.bind_pure_right]
          cases hrb0 : (regs rhs == 0) with
          | true =>
            simp only [↓reduceIte, Outcome.mapVal]
            exact .err
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Outcome.mapVal]
            exact .ok ⟨rfl, constAgree_upd_none ha dst _⟩
  | emitReg src =>
    simp only [peStmt, evalZirStmt, evalZirBlock, Outcome.bind_pure_right]
    exact .ok ⟨rfl, ha⟩
  | obsBranch taken =>
    simp only [peStmt, evalZirStmt, evalZirBlock, Outcome.bind_pure_right]
    exact .ok ⟨rfl, ha⟩
  | branchZero cond tBlock fBlock dst tRes fRes =>
    simp only [peStmt, evalZirStmt]
    cases hc : cenv cond with
    | some vc =>
      have hvc : regs cond = vc := ha cond vc hc
      rw [hvc]
      cases h0 : (vc == 0) with
      | true =>
        simp only [h0, ↓reduceIte, evalZirBlock, evalZirStmt, Outcome.bind, evalZirBlock_append]
        have hbt := peBlock_sound cenv tBlock regs ha
        rw [Outcome.consObs_eq_prependTrace]
        apply outcomeRel_prependTrace
        generalize evalZirBlock tBlock regs = ot1 at hbt ⊢
        generalize evalZirBlock (peBlock cenv tBlock).1 regs = ot2 at hbt ⊢
        cases hbt with
        | err =>
          simp only [Outcome.mapVal]
          exact .err
        | ok hpair =>
          rcases hpair with ⟨hr1, ha1⟩
          subst hr1
          simp only [Outcome.mapVal]
          have hcp := peCopy_sound (peBlock cenv tBlock).2 dst tRes _ ha1
          simpa [evalZirStmt, Outcome.prependTrace] using outcomeRel_prependTrace _ hcp
      | false =>
        simp only [h0, Bool.false_eq_true, ↓reduceIte, evalZirBlock, evalZirStmt, Outcome.bind,
          evalZirBlock_append]
        have hbf := peBlock_sound cenv fBlock regs ha
        rw [Outcome.consObs_eq_prependTrace]
        apply outcomeRel_prependTrace
        generalize evalZirBlock fBlock regs = of1 at hbf ⊢
        generalize evalZirBlock (peBlock cenv fBlock).1 regs = of2 at hbf ⊢
        cases hbf with
        | err =>
          simp only [Outcome.mapVal]
          exact .err
        | ok hpair =>
          rcases hpair with ⟨hr1, ha1⟩
          subst hr1
          simp only [Outcome.mapVal]
          have hcp := peCopy_sound (peBlock cenv fBlock).2 dst fRes _ ha1
          simpa [evalZirStmt, Outcome.prependTrace] using outcomeRel_prependTrace _ hcp
    | none =>
      simp only [evalZirBlock, evalZirStmt, Outcome.bind_pure_right]
      apply outcomeRel_consObs
      cases h0 : (regs cond == 0) with
      | true =>
        simp only [↓reduceIte]
        have hbt := peBlock_sound cenv tBlock regs ha
        exact outcomeRel_mapVal (fun r1 r2 ⟨heq, _⟩ => ⟨by rw [heq], constAgree_empty _⟩) hbt
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hbf := peBlock_sound cenv fBlock regs ha
        exact outcomeRel_mapVal (fun r1 r2 ⟨heq, _⟩ => ⟨by rw [heq], constAgree_empty _⟩) hbf
  | trap k =>
    simp only [peStmt, evalZirStmt, evalZirBlock, Outcome.bind]
    exact .err

/-- Soundness of partial evaluation for a block of `ZirStmt`s. -/
theorem peBlock_sound (cenv : ConstEnv) (stmts : List ZirStmt) (regs : RegFile)
    (ha : ConstAgree cenv regs) :
    OutcomeRel
      (fun r₁ r₂ => r₁ = r₂ ∧ ConstAgree (peBlock cenv stmts).2 r₂)
      (evalZirBlock stmts regs)
      (evalZirBlock (peBlock cenv stmts).1 regs) := by
  cases stmts with
  | nil =>
    simp only [peBlock, evalZirBlock]
    exact .ok ⟨rfl, ha⟩
  | cons s ss =>
    simp only [peBlock, evalZirBlock, evalZirBlock_append]
    have hs := peStmt_sound cenv s regs ha
    apply outcomeRel_bind hs
    intro r1 r2 ⟨heq, ha1⟩
    subst heq
    exact peBlock_sound (peStmt cenv s).2 ss r1 ha1
end

/-- Verified Pass 2 morphism: `ZIR -> PE`. -/
def morphZirToPe : LayerMorphism ZirLayer PeLayer where
  compile := lowerZirToPe
  envRel  := Eq
  valRel  := Eq
  wf_pres := fun p₁ p₂ hwf hc => by
    unfold lowerZirToPe at hc
    cases hc
    exact hwf
  bisim := fun p₁ p₂ e₁ e₂ _ hc he => by
    subst he
    unfold lowerZirToPe at hc
    cases hc
    simp only [ZirLayer, PeLayer, evalZirProg]
    have hb := peBlock_sound ConstEnv.empty p₁.body e₁ (constAgree_empty e₁)
    exact outcomeRel_mapVal (fun r₁ r₂ ⟨heq, _⟩ => by rw [heq]) hb

/-! ## 7. Layer 3: `LowZIR` (Flattened Linear Instruction Stream) & Pass 3 (`PE -> LowZIR`) -/

/-- Flattened linear LowZIR instructions with explicit relative forward jumps. -/
inductive LowInstr where
  | constI (dst : VReg) (n : Int)
  | copy (dst src : VReg)
  | binOp (dst : VReg) (op : BinOp) (lhs rhs : VReg)
  | emitReg (src : VReg)
  | obsBranch (taken : Bool)
  | jnz (cond : VReg) (skip : Nat)
  | jmp (skip : Nat)
  | trap (k : ErrKind)
  deriving DecidableEq, Repr

/-- A flattened `LowZIR` program. -/
structure LowZirProg where
  numInputs : Nat
  code      : List LowInstr
  retReg    : VReg
  nextFree  : VReg
  deriving DecidableEq, Repr

/-- Fuel-bounded linear evaluator for `LowZIR` instruction streams. -/
def evalLowFuel (fuel : Nat) (code : List LowInstr) (regs : RegFile) : Outcome RegFile :=
  match fuel with
  | 0 => .err .fuelExhausted []
  | fuel' + 1 =>
    match code with
    | [] => .ok regs []
    | instr :: rest =>
      match instr with
      | .constI dst n => evalLowFuel fuel' rest (upd regs dst n)
      | .copy dst src => evalLowFuel fuel' rest (upd regs dst (regs src))
      | .binOp dst op lhs rhs =>
        (evalBinOp op (regs lhs) (regs rhs)).bind fun v =>
          evalLowFuel fuel' rest (upd regs dst v)
      | .emitReg src =>
        (evalLowFuel fuel' rest regs).consObs (.emitVal (regs src))
      | .obsBranch taken =>
        (evalLowFuel fuel' rest regs).consObs (.branchObs taken)
      | .jnz cond skip =>
        let taken := regs cond == 0
        let nextCode := if taken then rest else rest.drop skip
        (evalLowFuel fuel' nextCode regs).consObs (.branchObs taken)
      | .jmp skip =>
        evalLowFuel fuel' (rest.drop skip) regs
      | .trap k => .err k []

/-- Fuel irrelevance theorem: because every linear instruction strictly decreases
    remaining code length, any two fuels strictly exceeding `code.length` yield
    the exact same `Outcome RegFile`. -/
theorem evalLowFuel_irrel (f₁ f₂ : Nat) (code : List LowInstr) (regs : RegFile)
    (h1 : code.length < f₁) (h2 : code.length < f₂) :
    evalLowFuel f₁ code regs = evalLowFuel f₂ code regs := by
  induction f₁ generalizing f₂ code regs with
  | zero => omega
  | succ f₁' ih =>
    cases f₂ with
    | zero => omega
    | succ f₂' =>
      cases code with
      | nil => rfl
      | cons instr rest =>
        simp only [List.length_cons] at h1 h2
        cases instr with
        | constI dst n =>
          exact ih f₂' rest (upd regs dst n) (by omega) (by omega)
        | copy dst src =>
          exact ih f₂' rest (upd regs dst (regs src)) (by omega) (by omega)
        | binOp dst op lhs rhs =>
          simp only [evalLowFuel]
          cases evalBinOp op (regs lhs) (regs rhs) with
          | err e tr => rfl
          | ok v tr =>
            simp only [Outcome.bind]
            rw [ih f₂' rest (upd regs dst v) (by omega) (by omega)]
        | emitReg src =>
          simp only [evalLowFuel]
          rw [ih f₂' rest regs (by omega) (by omega)]
        | obsBranch taken =>
          simp only [evalLowFuel]
          rw [ih f₂' rest regs (by omega) (by omega)]
        | jnz cond skip =>
          simp only [evalLowFuel]
          cases hcond : (regs cond == 0) with
          | true =>
            simp only [↓reduceIte]
            rw [ih f₂' rest regs (by omega) (by omega)]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hdrop : (rest.drop skip).length ≤ rest.length := by simp [List.length_drop]
            rw [ih f₂' (rest.drop skip) regs (by omega) (by omega)]
        | jmp skip =>
          simp only [evalLowFuel]
          have hdrop : (rest.drop skip).length ≤ rest.length := by simp [List.length_drop]
          exact ih f₂' (rest.drop skip) regs (by omega) (by omega)
        | trap k => rfl

/-- Canonical fuel-independent evaluator for `LowZIR` instruction streams. -/
def evalLow (code : List LowInstr) (regs : RegFile) : Outcome RegFile :=
  evalLowFuel (code.length + 1) code regs

theorem evalLow_eq_fuel (fuel : Nat) (code : List LowInstr) (regs : RegFile)
    (h : code.length < fuel) :
    evalLowFuel fuel code regs = evalLow code regs :=
  evalLowFuel_irrel fuel (code.length + 1) code regs h (Nat.lt_succ_self _)

/-- Program-level `LowZIR` evaluator returning the value in `p.retReg`. -/
def evalLowZirProg (p : LowZirProg) (regs : RegFile) : Outcome Int :=
  (evalLow p.code regs).mapVal (fun r => r p.retReg)

/-- Layer 3 (`LowZIR`) semantic layer instance. -/
def LowZirLayer : SemLayer where
  Prog := LowZirProg
  Env  := RegFile
  Val  := Int
  wf   := fun p => p.numInputs ≤ p.nextFree ∧ p.retReg < p.nextFree
  eval := evalLowZirProg

/- Pass 3 compiler: flatten structured `PE` statements into linear `LowZIR` with
   exact relative forward jump offsets. -/
mutual
/-- Flatten a single `ZirStmt` into linear `LowInstr`s. -/
def flattenStmt : ZirStmt → List LowInstr
  | .constI dst n => [.constI dst n]
  | .copy dst src => [.copy dst src]
  | .binOp dst op lhs rhs => [.binOp dst op lhs rhs]
  | .emitReg src => [.emitReg src]
  | .obsBranch taken => [.obsBranch taken]
  | .branchZero cond tBlock fBlock dst tRes fRes =>
    let tCode := flattenBlock tBlock
    let fCode := flattenBlock fBlock
    let tArm  := tCode ++ [.copy dst tRes, .jmp (fCode.length + 1)]
    let fArm  := fCode ++ [.copy dst fRes]
    .jnz cond tArm.length :: (tArm ++ fArm)
  | .trap k => [.trap k]

/-- Flatten a block of `ZirStmt`s into linear `LowInstr`s. -/
def flattenBlock : List ZirStmt → List LowInstr
  | []      => []
  | s :: ss => flattenStmt s ++ flattenBlock ss
end

/-- Top-level Pass 3 (`PE -> LowZIR`) compiler function. -/
def lowerPeToLowZir (p : PeProg) : Except ErrKind LowZirProg :=
  .ok {
    numInputs := p.numInputs
    code      := flattenBlock p.body
    retReg    := p.retReg
    nextFree  := p.nextFree
  }

/-- Helper lemma: `List.drop` over an exact prefix leaves the suffix untouched. -/
theorem list_drop_append_exact {α : Type} (xs ys : List α) :
    (xs ++ ys).drop xs.length = ys := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/- Continuation-passing bisimulation for Pass 3 (`flattenStmt` & `flattenBlock`):
   Executing `flattenBlock stmts ++ k` behaves identically to running
   `evalZirBlock stmts` followed by `evalLow k`. -/
mutual
/-- Continuation-passing soundness for a single flattened `ZirStmt`. -/
theorem flattenStmt_cont_sound (st : ZirStmt) (k : List LowInstr) (regs : RegFile) :
    evalLow (flattenStmt st ++ k) regs = (evalZirStmt st regs).bind (evalLow k) := by
  cases st with
  | constI dst n =>
    simp only [flattenStmt, List.singleton_append, evalLow, List.length_cons, evalLowFuel,
      evalZirStmt, Outcome.bind, Outcome.prependTrace_nil]
  | copy dst src =>
    simp only [flattenStmt, List.singleton_append, evalLow, List.length_cons, evalLowFuel,
      evalZirStmt, Outcome.bind, Outcome.prependTrace_nil]
  | binOp dst op lhs rhs =>
    simp only [flattenStmt, List.singleton_append, evalLow, List.length_cons]
    rw [evalLowFuel]
    simp only [evalZirStmt]
    cases evalBinOp op (regs lhs) (regs rhs) with
    | err e tr => rfl
    | ok v tr => rfl
  | emitReg src =>
    simp only [flattenStmt, List.singleton_append, evalLow, List.length_cons, evalLowFuel,
      evalZirStmt, Outcome.bind, Outcome.consObs_eq_prependTrace]
  | obsBranch taken =>
    simp only [flattenStmt, List.singleton_append, evalLow, List.length_cons, evalLowFuel,
      evalZirStmt, Outcome.bind, Outcome.consObs_eq_prependTrace]
  | trap errk =>
    simp only [flattenStmt, List.singleton_append, evalLow, evalLowFuel, evalZirStmt, Outcome.bind]
  | branchZero cond tBlock fBlock dst tRes fRes =>
    simp only [flattenStmt, List.cons_append, evalLow, List.length_cons]
    rw [evalLowFuel]
    simp only [evalZirStmt]
    rw [Outcome.bind_consObs]
    cases h0 : (regs cond == 0) with
    | true =>
      simp only [↓reduceIte]
      rw [evalLow_eq_fuel _ _ _ (Nat.lt_succ_self _)]
      have hassoc :
          ((flattenBlock tBlock ++ [LowInstr.copy dst tRes, LowInstr.jmp ((flattenBlock fBlock).length + 1)]) ++
            (flattenBlock fBlock ++ [LowInstr.copy dst fRes])) ++ k =
          flattenBlock tBlock ++
            ([LowInstr.copy dst tRes, LowInstr.jmp ((flattenBlock fBlock).length + 1)] ++
              ((flattenBlock fBlock ++ [LowInstr.copy dst fRes]) ++ k)) := by
        simp [List.append_assoc]
      rw [hassoc, flattenBlock_cont_sound]
      cases evalZirBlock tBlock regs with
      | err e tr =>
        simp [Outcome.bind, Outcome.mapVal]
      | ok r1 tr1 =>
        simp only [Outcome.bind, Outcome.mapVal, List.cons_append, List.nil_append, evalLow,
          List.length_cons]
        rw [evalLowFuel, evalLowFuel]
        have hlen : (flattenBlock fBlock ++ [LowInstr.copy dst fRes]).length =
            (flattenBlock fBlock).length + 1 := by simp
        rw [← hlen, list_drop_append_exact]
        have hfuel : k.length < ((flattenBlock fBlock ++ [LowInstr.copy dst fRes]) ++ k).length + 1 := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        rw [evalLow_eq_fuel _ _ _ hfuel]
        rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hassoc :
          ((flattenBlock tBlock ++ [LowInstr.copy dst tRes, LowInstr.jmp ((flattenBlock fBlock).length + 1)]) ++
            (flattenBlock fBlock ++ [LowInstr.copy dst fRes])) ++ k =
          (flattenBlock tBlock ++ [LowInstr.copy dst tRes, LowInstr.jmp ((flattenBlock fBlock).length + 1)]) ++
            ((flattenBlock fBlock ++ [LowInstr.copy dst fRes]) ++ k) := by
        simp [List.append_assoc]
      rw [hassoc, list_drop_append_exact]
      have hfuel : ((flattenBlock fBlock ++ [LowInstr.copy dst fRes]) ++ k).length <
          ((flattenBlock tBlock ++ [LowInstr.copy dst tRes, LowInstr.jmp ((flattenBlock fBlock).length + 1)]) ++
            ((flattenBlock fBlock ++ [LowInstr.copy dst fRes]) ++ k)).length + 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      rw [evalLow_eq_fuel _ _ _ hfuel]
      have hassoc2 :
          (flattenBlock fBlock ++ [LowInstr.copy dst fRes]) ++ k =
          flattenBlock fBlock ++ (LowInstr.copy dst fRes :: k) := by
        simp [List.append_assoc]
      rw [hassoc2, flattenBlock_cont_sound]
      cases evalZirBlock fBlock regs with
      | err e tr =>
        simp [Outcome.bind, Outcome.mapVal]
      | ok r1 tr1 =>
        simp only [Outcome.bind, Outcome.mapVal, evalLow, List.length_cons]
        rw [evalLowFuel]

/-- Continuation-passing soundness for a flattened block of `ZirStmt`s. -/
theorem flattenBlock_cont_sound (stmts : List ZirStmt) (k : List LowInstr) (regs : RegFile) :
    evalLow (flattenBlock stmts ++ k) regs = (evalZirBlock stmts regs).bind (evalLow k) := by
  cases stmts with
  | nil =>
    simp [flattenBlock, evalZirBlock, Outcome.bind, Outcome.prependTrace_nil]
  | cons s ss =>
    simp only [flattenBlock, List.append_assoc, evalZirBlock, Outcome.bind_assoc]
    rw [flattenStmt_cont_sound]
    cases evalZirStmt s regs with
    | err e tr => rfl
    | ok r1 tr1 =>
      simp only [Outcome.bind]
      rw [flattenBlock_cont_sound]
      rfl
end

/-- Standalone block soundness for Pass 3 (`k = []`). -/
theorem flattenBlock_sound (stmts : List ZirStmt) (regs : RegFile) :
    evalLow (flattenBlock stmts) regs = evalZirBlock stmts regs := by
  have h := flattenBlock_cont_sound stmts [] regs
  rw [List.append_nil] at h
  rw [h]
  cases evalZirBlock stmts regs with
  | err e tr => rfl
  | ok r1 tr1 => simp [Outcome.bind, evalLow, evalLowFuel, Outcome.prependTrace]

/-- Verified Pass 3 morphism: `PE -> LowZIR`. -/
def morphPeToLowZir : LayerMorphism PeLayer LowZirLayer where
  compile := lowerPeToLowZir
  envRel  := Eq
  valRel  := Eq
  wf_pres := fun p₁ p₂ hwf hc => by
    unfold lowerPeToLowZir at hc
    cases hc
    exact hwf
  bisim := fun p₁ p₂ e₁ e₂ _ hc he => by
    subst he
    unfold lowerPeToLowZir at hc
    cases hc
    have h := flattenBlock_sound p₁.body e₁
    exact outcomeRel_eq_iff.mpr (by
      show evalZirProg p₁ e₁ =
        evalLowZirProg { numInputs := p₁.numInputs, code := flattenBlock p₁.body,
                         retReg := p₁.retReg, nextFree := p₁.nextFree } e₁
      simp only [evalZirProg, evalLowZirProg, h])

/-! ## 8. Layer 4: `Machine` (Bounded Register-Window Machine) & Pass 4 (`LowZIR -> Machine`) -/

/-- Concrete bounded-register machine opcodes. -/
inductive MachOp where
  | movImm (dst : Nat) (imm : Int)
  | movReg (dst src : Nat)
  | aluAdd (dst lhs rhs : Nat)
  | aluSub (dst lhs rhs : Nat)
  | aluMul (dst lhs rhs : Nat)
  | aluSdiv (dst lhs rhs : Nat)
  | syscallEmit (src : Nat)
  | recordBranch (taken : Bool)
  | branchNez (cond : Nat) (skip : Nat)
  | jumpRel (skip : Nat)
  | ud2Trap (k : ErrKind)
  deriving DecidableEq, Repr

/-- Concrete machine program with fixed register-frame slot capacity `frameLimit`. -/
structure MachProg where
  frameLimit : Nat
  numInputs  : Nat
  ops        : List MachOp
  retSlot    : Nat
  deriving DecidableEq, Repr

/-- Concrete machine state: bounded slot file `slots` with capacity `frameLimit`. -/
structure MachState where
  slots      : Nat → Int
  frameLimit : Nat

/-- Fail-closed machine register read: traps with `.stackOverflow` if `r ≥ frameLimit`. -/
def readSlot (st : MachState) (r : Nat) : Outcome Int :=
  if r < st.frameLimit then .ok (st.slots r) [] else .err .stackOverflow []

/-- Fail-closed machine register write: traps with `.stackOverflow` if `r ≥ frameLimit`. -/
def writeSlot (st : MachState) (r : Nat) (v : Int) : Outcome MachState :=
  if r < st.frameLimit then .ok { st with slots := upd st.slots r v } []
  else .err .stackOverflow []

/-- Fuel-bounded concrete machine operational semantics with fail-closed bounds checks. -/
def evalMachFuel (fuel : Nat) (ops : List MachOp) (st : MachState) : Outcome MachState :=
  match fuel with
  | 0 => .err .fuelExhausted []
  | fuel' + 1 =>
    match ops with
    | [] => .ok st []
    | op :: rest =>
      match op with
      | .movImm dst imm =>
        (writeSlot st dst imm).bind (evalMachFuel fuel' rest)
      | .movReg dst src =>
        (readSlot st src).bind fun v =>
          (writeSlot st dst v).bind (evalMachFuel fuel' rest)
      | .aluAdd dst lhs rhs =>
        (readSlot st lhs).bind fun a =>
          (readSlot st rhs).bind fun b =>
            (writeSlot st dst (a + b)).bind (evalMachFuel fuel' rest)
      | .aluSub dst lhs rhs =>
        (readSlot st lhs).bind fun a =>
          (readSlot st rhs).bind fun b =>
            (writeSlot st dst (a - b)).bind (evalMachFuel fuel' rest)
      | .aluMul dst lhs rhs =>
        (readSlot st lhs).bind fun a =>
          (readSlot st rhs).bind fun b =>
            (writeSlot st dst (a * b)).bind (evalMachFuel fuel' rest)
      | .aluSdiv dst lhs rhs =>
        (readSlot st lhs).bind fun a =>
          (readSlot st rhs).bind fun b =>
            (evalBinOp .sdiv a b).bind fun q =>
              (writeSlot st dst q).bind (evalMachFuel fuel' rest)
      | .syscallEmit src =>
        (readSlot st src).bind fun v =>
          (evalMachFuel fuel' rest st).consObs (.emitVal v)
      | .recordBranch taken =>
        (evalMachFuel fuel' rest st).consObs (.branchObs taken)
      | .branchNez cond skip =>
        (readSlot st cond).bind fun vc =>
          let taken := vc == 0
          let nextOps := if taken then rest else rest.drop skip
          (evalMachFuel fuel' nextOps st).consObs (.branchObs taken)
      | .jumpRel skip =>
        evalMachFuel fuel' (rest.drop skip) st
      | .ud2Trap k => .err k []

/-- Program-level concrete machine evaluator. -/
def evalMachProg (p : MachProg) (st : MachState) : Outcome Int :=
  (evalMachFuel (p.ops.length + 1) p.ops st).bind fun st' =>
    readSlot st' p.retSlot

/-- Static register-bounds check for a single `LowInstr`. -/
def lowInstrInBounds (limit : Nat) : LowInstr → Bool
  | .constI dst _       => decide (dst < limit)
  | .copy dst src       => decide (dst < limit) && decide (src < limit)
  | .binOp dst _ l r    => decide (dst < limit) && decide (l < limit) && decide (r < limit)
  | .emitReg src        => decide (src < limit)
  | .obsBranch _        => true
  | .jnz cond _         => decide (cond < limit)
  | .jmp _              => true
  | .trap _             => true

/-- Static register-bounds check for a `LowZIR` instruction list. -/
def lowCodeInBounds (limit : Nat) : List LowInstr → Bool
  | []      => true
  | i :: is => lowInstrInBounds limit i && lowCodeInBounds limit is

theorem lowCodeInBounds_drop (limit : Nat) (code : List LowInstr) (n : Nat)
    (h : lowCodeInBounds limit code = true) :
    lowCodeInBounds limit (code.drop n) = true := by
  induction code generalizing n with
  | nil => simp [lowCodeInBounds]
  | cons i rest ih =>
    simp only [lowCodeInBounds, Bool.and_eq_true] at h
    cases n with
    | zero =>
      simp [lowCodeInBounds, h.1, h.2]
    | succ n' =>
      exact ih n' h.2

/-- Lower a single `LowInstr` to a concrete `MachOp`. -/
def lowerLowInstrToMachOp : LowInstr → MachOp
  | .constI dst n       => .movImm dst n
  | .copy dst src       => .movReg dst src
  | .binOp dst .add l r => .aluAdd dst l r
  | .binOp dst .sub l r => .aluSub dst l r
  | .binOp dst .mul l r => .aluMul dst l r
  | .binOp dst .sdiv l r => .aluSdiv dst l r
  | .emitReg src        => .syscallEmit src
  | .obsBranch taken    => .recordBranch taken
  | .jnz cond skip      => .branchNez cond skip
  | .jmp skip           => .jumpRel skip
  | .trap k             => .ud2Trap k

/-- Fail-closed Pass 4 (`LowZIR -> Machine`) compiler with explicit `frameLimit`
    register-window check: rejects with `.error .stackOverflow` if any operand or
    return register exceeds `frameLimit`. -/
def lowerLowZirToMach (frameLimit : Nat) (p : LowZirProg) : Except ErrKind MachProg :=
  if decide (p.retReg < frameLimit) && lowCodeInBounds frameLimit p.code then
    .ok {
      frameLimit := frameLimit
      numInputs  := p.numInputs
      ops        := p.code.map lowerLowInstrToMachOp
      retSlot    := p.retReg
    }
  else
    .error .stackOverflow

/-- Layer 4 (`Machine`) semantic layer parameterized by hardware `frameLimit`. -/
def MachLayer (frameLimit : Nat) : SemLayer where
  Prog := MachProg
  Env  := MachState
  Val  := Int
  wf   := fun p => p.frameLimit = frameLimit ∧ p.retSlot < frameLimit
  eval := evalMachProg

/-- Helper: `List.map` commutes with `List.drop`. -/
theorem list_map_drop {α β : Type} (f : α → β) (l : List α) (n : Nat) :
    (l.drop n).map f = (l.map f).drop n := by
  induction l generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n' => exact ih n'

/-- Step-by-step lockstep bisimulation between `evalLowFuel` and `evalMachFuel`
    for any bounds-validated `LowZIR` instruction stream. -/
theorem evalMachFuel_bisim (limit : Nat) (fuel : Nat) (code : List LowInstr)
    (regs : RegFile) (st : MachState)
    (hlim : st.frameLimit = limit)
    (hslots : st.slots = regs)
    (hbnd : lowCodeInBounds limit code = true) :
    OutcomeRel (fun r s => s.slots = r ∧ s.frameLimit = limit)
      (evalLowFuel fuel code regs)
      (evalMachFuel fuel (code.map lowerLowInstrToMachOp) st) := by
  induction fuel generalizing code regs st with
  | zero => exact .err
  | succ fuel' ih =>
    cases code with
    | nil =>
      simp only [List.map_nil, evalLowFuel, evalMachFuel]
      exact .ok ⟨hslots, hlim⟩
    | cons instr rest =>
      simp only [lowCodeInBounds, Bool.and_eq_true] at hbnd
      rcases hbnd with ⟨hi, hrest⟩
      simp only [List.map_cons, evalLowFuel, evalMachFuel]
      cases instr with
      | constI dst n =>
        simp only [lowInstrInBounds, decide_eq_true_eq] at hi
        subst hlim
        simp only [lowerLowInstrToMachOp, writeSlot, hi, ↓reduceIte,
          Outcome.bind, Outcome.prependTrace_nil]
        exact ih rest (upd regs dst n) { slots := upd st.slots dst n, frameLimit := st.frameLimit }
          rfl (by simp [hslots]) hrest
      | copy dst src =>
        simp only [lowInstrInBounds, Bool.and_eq_true, decide_eq_true_eq] at hi
        rcases hi with ⟨hd, hs⟩
        subst hlim
        simp only [lowerLowInstrToMachOp, readSlot, writeSlot, hs, hd, ↓reduceIte,
          Outcome.bind, Outcome.prependTrace_nil, hslots]
        exact ih rest (upd regs dst (regs src))
          { slots := upd regs dst (regs src), frameLimit := st.frameLimit }
          rfl rfl hrest
      | binOp dst op lhs rhs =>
        simp only [lowInstrInBounds, Bool.and_eq_true, decide_eq_true_eq] at hi
        rcases hi with ⟨⟨hd, hl⟩, hr⟩
        cases op with
        | add =>
          subst hlim
          simp only [lowerLowInstrToMachOp, evalBinOp, readSlot, writeSlot, hl, hr, hd,
            ↓reduceIte, Outcome.bind, Outcome.prependTrace_nil, hslots]
          exact ih rest (upd regs dst (regs lhs + regs rhs))
            { slots := upd regs dst (regs lhs + regs rhs), frameLimit := st.frameLimit }
            rfl rfl hrest
        | sub =>
          subst hlim
          simp only [lowerLowInstrToMachOp, evalBinOp, readSlot, writeSlot, hl, hr, hd,
            ↓reduceIte, Outcome.bind, Outcome.prependTrace_nil, hslots]
          exact ih rest (upd regs dst (regs lhs - regs rhs))
            { slots := upd regs dst (regs lhs - regs rhs), frameLimit := st.frameLimit }
            rfl rfl hrest
        | mul =>
          subst hlim
          simp only [lowerLowInstrToMachOp, evalBinOp, readSlot, writeSlot, hl, hr, hd,
            ↓reduceIte, Outcome.bind, Outcome.prependTrace_nil, hslots]
          exact ih rest (upd regs dst (regs lhs * regs rhs))
            { slots := upd regs dst (regs lhs * regs rhs), frameLimit := st.frameLimit }
            rfl rfl hrest
        | sdiv =>
          subst hlim
          simp only [lowerLowInstrToMachOp, evalBinOp, readSlot, writeSlot, hl, hr, hd,
            ↓reduceIte, Outcome.bind, Outcome.prependTrace_nil, hslots]
          cases h0 : (regs rhs == 0) with
          | true =>
            simp only [↓reduceIte]
            exact .err
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Outcome.prependTrace_nil]
            exact ih rest (upd regs dst (regs lhs / regs rhs))
              { slots := upd regs dst (regs lhs / regs rhs), frameLimit := st.frameLimit }
              rfl rfl hrest
      | emitReg src =>
        simp only [lowInstrInBounds, decide_eq_true_eq] at hi
        simp only [lowerLowInstrToMachOp, readSlot, hlim, hi, ↓reduceIte,
          Outcome.bind, Outcome.prependTrace_nil, hslots]
        exact outcomeRel_consObs (.emitVal (regs src)) (ih rest regs st hlim hslots hrest)
      | obsBranch taken =>
        simp only [lowerLowInstrToMachOp]
        exact outcomeRel_consObs (.branchObs taken) (ih rest regs st hlim hslots hrest)
      | jnz cond skip =>
        simp only [lowInstrInBounds, decide_eq_true_eq] at hi
        simp only [lowerLowInstrToMachOp, readSlot, hlim, hi, ↓reduceIte,
          Outcome.bind, Outcome.prependTrace_nil, hslots]
        cases h0 : (regs cond == 0) with
        | true =>
          simp only [↓reduceIte]
          exact outcomeRel_consObs (.branchObs true) (ih rest regs st hlim hslots hrest)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← list_map_drop]
          exact outcomeRel_consObs (.branchObs false)
            (ih (rest.drop skip) regs st hlim hslots (lowCodeInBounds_drop limit rest skip hrest))
      | jmp skip =>
        simp only [lowerLowInstrToMachOp]
        rw [← list_map_drop]
        exact ih (rest.drop skip) regs st hlim hslots (lowCodeInBounds_drop limit rest skip hrest)
      | trap k =>
        simp only [lowerLowInstrToMachOp]
        exact .err

/-- Input environment relation between `LowZIR` and `Machine`: initial slot files
    match and hardware `frameLimit` matches the compiled program's frame limit. -/
def machEnvRel (frameLimit : Nat) (regs : RegFile) (st : MachState) : Prop :=
  st.slots = regs ∧ st.frameLimit = frameLimit

/-- Verified Pass 4 morphism: `LowZIR -> Machine`. -/
def morphLowZirToMach (frameLimit : Nat) :
    LayerMorphism LowZirLayer (MachLayer frameLimit) where
  compile := lowerLowZirToMach frameLimit
  envRel  := machEnvRel frameLimit
  valRel  := Eq
  wf_pres := fun p₁ p₂ _ hc => by
    unfold lowerLowZirToMach at hc
    cases hchk : (decide (p₁.retReg < frameLimit) && lowCodeInBounds frameLimit p₁.code) with
    | false => rw [hchk] at hc; simp at hc
    | true =>
      rw [hchk] at hc
      simp only [↓reduceIte] at hc
      cases hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact ⟨rfl, hchk.1⟩
  bisim := fun p₁ p₂ e₁ st _ hc ⟨hslots, hlim⟩ => by
    unfold lowerLowZirToMach at hc
    cases hchk : (decide (p₁.retReg < frameLimit) && lowCodeInBounds frameLimit p₁.code) with
    | false => rw [hchk] at hc; simp at hc
    | true =>
      rw [hchk] at hc
      simp only [↓reduceIte] at hc
      cases hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨hret, hcode⟩
      simp only [LowZirLayer, MachLayer, evalLowZirProg, evalLow, evalMachProg, List.length_map]
      have hbisim := evalMachFuel_bisim frameLimit (p₁.code.length + 1) p₁.code e₁ st
        hlim hslots hcode
      generalize evalLowFuel (p₁.code.length + 1) p₁.code e₁ = oL at hbisim ⊢
      generalize evalMachFuel (p₁.code.length + 1) (p₁.code.map lowerLowInstrToMachOp) st = oM at hbisim ⊢
      cases hbisim with
      | err =>
        simp [Outcome.mapVal, Outcome.bind]
        exact .err
      | ok hpair =>
        rcases hpair with ⟨hsEq, hlEq⟩
        simp only [Outcome.mapVal, Outcome.bind, readSlot, hlEq, hret, ↓reduceIte,
          Outcome.prependTrace, List.append_nil, hsEq]
        exact .ok rfl

/-! ## 9. Master 5-Layer Zed Lowering Tower & Transitive Composition Theorems -/

/-- Default machine register-window capacity (`64` virtual slots). -/
def defaultFrameLimit : Nat := 64

/-- The full 4-pass, 5-layer Zed lowering tower:
    `Kernel -> ZIR -> PE -> LowZIR -> Machine`. -/
def zedLoweringTower (frameLimit : Nat) :
    LoweringTower KernelLayer (MachLayer frameLimit) :=
  .cons morphKernelToZir
    (.cons morphZirToPe
      (.cons morphPeToLowZir
        (.cons (morphLowZirToMach frameLimit)
          (.nil (MachLayer frameLimit)))))

/-- Front-half sub-tower: `Kernel -> ZIR -> PE`. -/
def zedFrontTower : LoweringTower KernelLayer PeLayer :=
  .cons morphKernelToZir
    (.cons morphZirToPe
      (.nil PeLayer))

/-- Back-half sub-tower: `PE -> LowZIR -> Machine`. -/
def zedBackTower (frameLimit : Nat) : LoweringTower PeLayer (MachLayer frameLimit) :=
  .cons morphPeToLowZir
    (.cons (morphLowZirToMach frameLimit)
      (.nil (MachLayer frameLimit)))

/-- Collapsed end-to-end morphism `Kernel -> Machine`. -/
def zedFullPipeline (frameLimit : Nat) :
    LayerMorphism KernelLayer (MachLayer frameLimit) :=
  (zedLoweringTower frameLimit).collapse

/-- Direct executable compiler function for the 4-pass Zed lowering tower. -/
def compileZedTower (frameLimit : Nat) (p : KProg) : Except ErrKind MachProg :=
  (zedFullPipeline frameLimit).compile p

/-- Helper: collapsing the 4-pass `valRel` chain yields exact `Int` equality. -/
theorem zedFullPipeline_valRel_eq (frameLimit : Nat) {v₁ v₂ : Int}
    (h : (zedFullPipeline frameLimit).valRel v₁ v₂) : v₁ = v₂ := by
  rcases h with ⟨a, rfl, b, rfl, c, rfl, d, rfl, rfl⟩
  rfl

/-- Helper: constructing the 4-pass `envRel` witness from matching `slots` and `frameLimit`. -/
theorem zedFullPipeline_envRel_mk (frameLimit : Nat) (env : Nat → Int) (st : MachState)
    (hslots : st.slots = env) (hlim : st.frameLimit = frameLimit) :
    (zedFullPipeline frameLimit).envRel env st :=
  ⟨env, rfl, env, rfl, env, rfl, st, ⟨hslots, hlim⟩, rfl⟩

/-- **Master Theorem 1 (`zed_tower_end_to_end_bisim`)**:
    For any well-formed `Kernel` program `p` that compiles through all 4 passes
    (`Kernel -> ZIR -> PE -> LowZIR -> Machine`) to `m : MachProg`, evaluating
    `p` in `Kernel` and `m` on `Machine` with matching initial environment yields
    **identical** `Outcome Int` (exact same return value, exact same observable
    trace, and exact same fail-closed error kind). -/
theorem zed_tower_end_to_end_bisim (frameLimit : Nat)
    (p : KProg) (m : MachProg) (env : Nat → Int) (st : MachState)
    (hwf : KernelLayer.wf p)
    (hcomp : compileZedTower frameLimit p = .ok m)
    (hslots : st.slots = env) (hlim : st.frameLimit = frameLimit) :
    evalKernelProg p env = evalMachProg m st := by
  have hrel := (zedFullPipeline frameLimit).bisim p m env st hwf hcomp
    (zedFullPipeline_envRel_mk frameLimit env st hslots hlim)
  exact outcomeRel_eq_iff.mp
    (outcomeRel_mono (fun _ _ hv => zedFullPipeline_valRel_eq frameLimit hv) hrel)

/-- **Master Theorem 2 (`zed_tower_fail_closed_error_preservation`)**:
    Fail-closed error preservation across all 5 layers:
    1. If `Kernel` traps with `.err k tr`, `Machine` MUST trap with `.err k tr`
       (never returns `.ok`, never mutates `k`, never alters prefix trace `tr`).
    2. Conversely, if `Machine` traps with `.err k tr`, `Kernel` MUST trap with `.err k tr`
       (no pass can introduce spurious runtime traps on valid programs). -/
theorem zed_tower_fail_closed_error_preservation (frameLimit : Nat)
    (p : KProg) (m : MachProg) (env : Nat → Int) (st : MachState)
    (hwf : KernelLayer.wf p)
    (hcomp : compileZedTower frameLimit p = .ok m)
    (hslots : st.slots = env) (hlim : st.frameLimit = frameLimit) :
    (∀ k tr, evalKernelProg p env = .err k tr ↔ evalMachProg m st = .err k tr) ∧
    (∀ v tr, evalKernelProg p env = .ok v tr ↔ evalMachProg m st = .ok v tr) := by
  have heq := zed_tower_end_to_end_bisim frameLimit p m env st hwf hcomp hslots hlim
  constructor
  · intro k tr; rw [heq]
  · intro v tr; rw [heq]

/-- **Master Theorem 3 (`zed_tower_compile_fail_closed`)**:
    If Pass 4 (`LowZIR -> Machine`) rejects due to register-window overflow
    (`.error .stackOverflow`), the entire 4-stage tower fails closed with
    `.error .stackOverflow`. -/
theorem zed_tower_compile_fail_closed (frameLimit : Nat)
    (p : KProg) (z : ZirProg) (pe : PeProg) (lz : LowZirProg) (e : ErrKind)
    (h1 : lowerKernelToZir p = .ok z)
    (h2 : lowerZirToPe z = .ok pe)
    (h3 : lowerPeToLowZir pe = .ok lz)
    (h4 : lowerLowZirToMach frameLimit lz = .error e) :
    compileZedTower frameLimit p = .error e := by
  simp only [compileZedTower, zedFullPipeline, zedLoweringTower, LoweringTower.collapse,
    LayerMorphism.comp, LayerMorphism.id, compileCompose,
    morphKernelToZir, morphZirToPe, morphPeToLowZir, morphLowZirToMach,
    h1, h2, h3, h4]
  rfl

/-- **Master Theorem 4 (`zed_tower_subtower_split`)**:
    Splitting the 5-layer tower at `PE` (`Kernel -> ZIR -> PE` stacked with
    `PE -> LowZIR -> Machine`) has identical depth (`2 + 2 = 4`) and produces
    the exact same compiled machine program (or error) as the monolithic tower. -/
theorem zed_tower_subtower_split (frameLimit : Nat) (p : KProg) :
    (zedFrontTower.append (zedBackTower frameLimit)).depth = 4 ∧
    (zedFrontTower.append (zedBackTower frameLimit)).collapse.compile p =
      compileZedTower frameLimit p := by
  constructor
  · rfl
  · rfl

/-! ## 10. Constructive `decide` Positive Witnesses & Negative Controls -/

/-- Constructive `DecidableEq` on `Except` for zero-trust `decide` witnesses. -/
instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error e₁, .error e₂ =>
    match decEq e₁ e₂ with
    | isTrue h  => isTrue (by subst h; rfl)
    | isFalse h => isFalse (fun heq => h (by cases heq; rfl))
  | .ok v₁, .ok v₂ =>
    match decEq v₁ v₂ with
    | isTrue h  => isTrue (by subst h; rfl)
    | isFalse h => isFalse (fun heq => h (by cases heq; rfl))
  | .error _, .ok _ => isFalse (fun h => by cases h)
  | .ok _, .error _ => isFalse (fun h => by cases h)

/-- Sample runtime input environment: `x0 = 10`, `x1 = 3`, `x2 = 0`, others `0`. -/
def sampleEnv : Nat → Int
  | 0 => 10
  | 1 => 3
  | 2 => 0
  | _ => 0

/-- Sample concrete machine initial state matching `sampleEnv` with `frameLimit = 64`. -/
def sampleMachState : MachState :=
  { slots := sampleEnv, frameLimit := defaultFrameLimit }

/-- Sample Kernel Program 1: exercises `letIn`, arithmetic (`add`, `mul`, `sdiv`),
    observable `emit`, and dynamic `ifZero`.
    `let x3 = emit (x0 + x1) in ifZero x2 then (x3 * 2) / x1 else 99`
    With `x0 = 10, x1 = 3, x2 = 0`: emits `13`, takes `branchObs true`, returns `(13 * 2) / 3 = 8`. -/
def sampleProg1 : KProg :=
  { numInputs := 3
    body :=
      .letIn 3 (.emit (.bin .add (.var 0) (.var 1)))
        (.ifZero (.var 2)
          (.bin .sdiv (.bin .mul (.var 3) (.lit 2)) (.var 1))
          (.lit 99)) }

/-- Helper: execute all 5 layers on a `KProg` and return their outcomes. -/
def runAll5Layers (frameLimit : Nat) (p : KProg) (env : Nat → Int) :
    Except ErrKind (Outcome Int × Outcome Int × Outcome Int × Outcome Int × Outcome Int) := do
  let oK := evalKernelProg p env
  let z  ← lowerKernelToZir p
  let oZ := evalZirProg z env
  let pe ← lowerZirToPe z
  let oP := evalZirProg pe env
  let lz ← lowerPeToLowZir pe
  let oL := evalLowZirProg lz env
  let m  ← lowerLowZirToMach frameLimit lz
  let oM := evalMachProg m { slots := env, frameLimit := frameLimit }
  pure (oK, oZ, oP, oL, oM)

/-- Positive Witness 1: All 5 layers (`Kernel`, `ZIR`, `PE`, `LowZIR`, `Machine`)
    produce the exact same outcome `.ok 8 [.emitVal 13, .branchObs true]`. -/
theorem witness_5layer_full_parity :
    let expected : Outcome Int := .ok 8 [.emitVal 13, .branchObs true]
    runAll5Layers defaultFrameLimit sampleProg1 sampleEnv =
      .ok (expected, expected, expected, expected, expected) := by
  decide

/-- Sample Kernel Program 2: exercises PE constant folding `(2 + 3) * 4 = 20`,
    dead-branch elimination on `ifZero 0`, and preserved `.branchObs true` trace. -/
def sampleProg2 : KProg :=
  { numInputs := 1
    body :=
      .ifZero (.lit 0)
        (.emit (.bin .mul (.bin .add (.lit 2) (.lit 3)) (.lit 4)))
        (.fail .capabilityDenied) }

/-- Positive Witness 2: PE folds `(2 + 3) * 4` and eliminates the untaken
    `.fail .capabilityDenied` branch while preserving `[.branchObs true, .emitVal 20]`
    identically across all 5 layers. -/
theorem witness_pe_fold_dead_branch_preserves_trace :
    let expected : Outcome Int := .ok 20 [.branchObs true, .emitVal 20]
    runAll5Layers defaultFrameLimit sampleProg2 sampleEnv =
      .ok (expected, expected, expected, expected, expected) := by
  decide

/-- Sample Kernel Program 3: emits `x0 = 10` then divides by `x2 = 0`, trapping
    fail-closed with `.err .divByZero [.emitVal 10]`. -/
def sampleProg3DivZero : KProg :=
  { numInputs := 3
    body :=
      .bin .sdiv (.emit (.var 0)) (.var 2) }

/-- Positive Witness 3: Fail-closed `divByZero` with prefix trace `[.emitVal 10]`
    is preserved identically across all 5 layers. -/
theorem witness_fail_closed_div_by_zero_5layers :
    let expected : Outcome Int := .err .divByZero [.emitVal 10]
    runAll5Layers defaultFrameLimit sampleProg3DivZero sampleEnv =
      .ok (expected, expected, expected, expected, expected) := by
  decide

/-- Negative Control 1 (Buggy PE Swallowing Constant DivByZero):
    A broken PE pass that folds `10 / 0` to `constI 0` instead of `trap .divByZero`
    breaks fail-closed `OutcomeRel Eq`. -/
def buggyPeSwallowDivZero : ZirStmt → List ZirStmt
  | .binOp dst .sdiv _ _ => [.constI dst 0]
  | s                    => [s]

theorem refutation_buggy_pe_swallows_div_by_zero :
    let zProg : ZirProg :=
      { numInputs := 0
        body := [.constI 0 10, .constI 1 0, .binOp 2 .sdiv 0 1]
        retReg := 2
        nextFree := 3 }
    let buggyBody := zProg.body.flatMap buggyPeSwallowDivZero
    let buggyProg : ZirProg := { zProg with body := buggyBody }
    evalZirProg zProg sampleEnv = .err .divByZero [] ∧
    evalZirProg buggyProg sampleEnv = .ok 0 [] ∧
    evalZirProg zProg sampleEnv ≠ evalZirProg buggyProg sampleEnv := by
  decide

/-- Negative Control 2 (Buggy PE Dropping Branch Observation):
    A broken PE pass that eliminates `branchZero` on a known constant without
    emitting `.obsBranch true` breaks observable trace bisimulation. -/
theorem refutation_buggy_pe_drops_branch_obs :
    let origProg : ZirProg :=
      { numInputs := 0
        body := [.constI 0 0, .branchZero 0 [.constI 1 42] [.constI 2 99] 3 1 2]
        retReg := 3
        nextFree := 4 }
    let buggyNoObsProg : ZirProg :=
      { numInputs := 0
        body := [.constI 0 0, .constI 1 42, .copy 3 1]
        retReg := 3
        nextFree := 4 }
    evalZirProg origProg sampleEnv = .ok 42 [.branchObs true] ∧
    evalZirProg buggyNoObsProg sampleEnv = .ok 42 [] ∧
    evalZirProg origProg sampleEnv ≠ evalZirProg buggyNoObsProg sampleEnv := by
  decide

/-- Negative Control 3 (Corrupted LowZIR Jump Offset):
    Off-by-one forward jump offset in `LowZIR` executes the wrong arm and
    diverges from `PE` / `Kernel`. -/
theorem refutation_corrupted_lowzir_jump_offset :
    let goodLow : LowZirProg :=
      { numInputs := 0
        code := [.constI 0 1, .jnz 0 2, .constI 1 10, .jmp 1, .constI 1 20]
        retReg := 1
        nextFree := 2 }
    let badJumpLow : LowZirProg :=
      { numInputs := 0
        code := [.constI 0 1, .jnz 0 1, .constI 1 10, .jmp 1, .constI 1 20]
        retReg := 1
        nextFree := 2 }
    evalLowZirProg goodLow sampleEnv = .ok 20 [.branchObs false] ∧
    evalLowZirProg badJumpLow sampleEnv = .ok 3 [.branchObs false] ∧
    evalLowZirProg goodLow sampleEnv ≠ evalLowZirProg badJumpLow sampleEnv := by
  decide

/-- Negative Control 4 (Frame-Limit Overflow Rejected Fail-Closed):
    Compiling `sampleProg1` with an undersized `frameLimit = 4` fails closed
    at Pass 4 (`LowZIR -> Machine`) with `.error .stackOverflow`. -/
theorem refutation_frame_overflow_rejected_fail_closed :
    compileZedTower 4 sampleProg1 = .error .stackOverflow := by
  decide

/-- Negative Control 5 (Error-Kind Mutation Rejected by `OutcomeRel`):
    Mutating `.err .divByZero tr` to `.err .outOfBounds tr` violates strict
    fail-closed `OutcomeRel Eq` even though both outcomes trap with the same trace. -/
theorem refutation_error_kind_mutation_breaks_bisim :
    ¬ OutcomeRel (V₁ := Int) (V₂ := Int) Eq
        (.err .divByZero [.emitVal 10])
        (.err .outOfBounds [.emitVal 10]) := by
  intro h
  have ⟨hk, _⟩ := outcomeRel_err_exact h
  cases hk

end ZedVerify.ZedLoweringTowerBisimulationSound
