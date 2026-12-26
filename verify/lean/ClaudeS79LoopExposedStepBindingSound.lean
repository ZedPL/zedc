/-
  CLAUDE_AUDIT L11 & S79 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/ClaudeS79LoopExposedStepBindingSound.lean

  Formalizes loop-body exposed step bindings (`.k = e`) with hidden 3-state execution-status
  flags (`init_k` ∈ {`0` = `#outOfBounds`, `1` = bound, `2` = `#skippedByBreak`}) and the
  design-spec transitive `break`-condition decision-closure semantics
  (`design/03-core-calculus-and-semantics/04-generations-and-recursion.md` §4.3–4.4,
   `zed/selfhost/stage1_driver/lower_loop_exposed.zed`,
   `zed/selfhost/stage1_driver/lower_loop_break.zed`):

    1. Concrete runtime values, null-pointer fault model, 3-state hidden flag `init_k`,
       and guarded readout `wrapExposed` (exact model of `wrap_exposed_step_val`).
    2. Multi-binding loop-step syntax (`StepBinding` with explicit `reads`, `BreakGuard`
       with explicit `reads`, `StepItem`) and acyclic dataflow well-formedness.
    3. Exact transitive decision-closure computation `closeBindingsRev` with fixed-point
       completeness, minimality, and frame / closure-sufficiency theorem: evaluating ONLY
       the bindings in a guard's transitive decision closure yields the exact same guard
       decision and values as full step evaluation.
    4. Design-spec reference semantics (`evalDesignStep`, `runDesignSpec`):
       - 0 iterations -> `#outOfBounds` (zero null-pointer dereferences);
       - firing `break` with cumulative transitive closure `cumU`:
           * every binding `x ∈ cumU` (read directly or transitively by the firing break
             or an earlier passed checkpoint) IS evaluated and exposed as `.ok v` with its
             breaking-step value (never stale from iter `t - 1`, never `#skippedByBreak`);
           * every binding `x ∉ cumU` (WHETHER WRITTEN BEFORE OR AFTER THE `break`, e.g.
             `.k = t + 7; if t == n { break; };`) yields `#skippedByBreak` (never stale
             from an earlier iteration, never `nullDerefFault`);
       - completed loop (>= 1 iteration, no firing `break`) -> exact last bound value.
    5. Lowered IR model (`staticMaySkip`, `staticExposedType`, `applyBreakTrampoline`,
       `loweredExecStep`, `runLoweredTrace`) and main equivalence theorem proving that
       `wrapExposed (staticExposedType ...) ((runLoweredTrace initMultiState steps).1 x)`
       equals `runDesignSpec emptyEnv false steps x`, inhabits `ExposedType`, and NEVER
       faults with `nullDerefFault`, plus unguarded fast-path equivalence when
       `mayZero = false ∧ mayBrk = false`.
    6. Fixed single-binding trace specialization (`breakSkipsBind`, `bindReadByBreak`,
       `bindContinue` — eliminating the bogus `bindThenBreak` rule from `5601e0d5`).
    7. Concrete `decide`-verified positive witnesses for every design/audit case (L11
       `.k = t + 7; if t == n { break; };`, S79 direct and transitive break-read, mixed
       before/required/after bindings, multi-break checkpoints, 0 iterations) and 7
       negative-control counterexample theorems proving each bug class fails closed.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/ClaudeS79LoopExposedStepBindingSound.lean
-/

namespace ZedVerify.ClaudeS79LoopExposedStepBindingSound

/-! ## Section 1: Runtime Values, Null-Pointer Faults, Hidden Flag `init_k`, and `wrapExposed` -/

/-- Runtime slot value for an exposed step binding `.k = e`; starts as `uninitNull` (`0`/NULL). -/
inductive Val where
  | uninitNull
  | int (n : Int)
  | ptr (addr : Nat)
  deriving DecidableEq, Repr

/-- A runtime value is non-null iff it is not the uninitialized `0`/NULL placeholder. -/
def NonNull (v : Val) : Prop := v ≠ .uninitNull

/-- Three-state hidden execution-status flag `init_k` matching `lower_loop_exposed.zed`:
    `0` (`uninit`), `1` (`bound`), `2` (`skippedByBreak`). -/
inductive InitFlag where
  | uninit
  | bound
  | skippedByBreak
  deriving DecidableEq, Repr

/-- IR integer encoding (`0` / `1` / `2`) used by `irb_const_i64` in `lower_loop_exposed.zed`. -/
def InitFlag.toCode : InitFlag → Nat
  | .uninit         => 0
  | .bound          => 1
  | .skippedByBreak => 2

/-- Inverse decoding from IR flag code to `InitFlag`. -/
def InitFlag.ofCode : Nat → Option InitFlag
  | 0 => some .uninit
  | 1 => some .bound
  | 2 => some .skippedByBreak
  | _ => none

theorem initFlag_code_roundtrip (f : InitFlag) : InitFlag.ofCode f.toCode = some f := by
  cases f <;> rfl

theorem initFlag_code_injective {f1 f2 : InitFlag} (h : f1.toCode = f2.toCode) : f1 = f2 := by
  cases f1 <;> cases f2 <;> simp_all [InitFlag.toCode]

/-- Result of reading `r.k` after the loop terminates. -/
inductive Readout where
  | ok (v : Val)
  | outOfBounds
  | skippedByBreak
  | nullDerefFault
  deriving DecidableEq, Repr

/-- Models `promote_to_tagged_box_for` / dereferencing slot `lv`; `uninitNull` faults. -/
def derefAndBox : Val → Readout
  | .uninitNull => .nullDerefFault
  | v           => .ok v

theorem derefAndBox_nonNull {v : Val} (h : NonNull v) : derefAndBox v = .ok v := by
  cases v with
  | uninitNull => exact absurd rfl h
  | int _      => rfl
  | ptr _      => rfl

theorem derefAndBox_no_fault {v : Val} (h : NonNull v) : derefAndBox v ≠ .nullDerefFault := by
  rw [derefAndBox_nonNull h]
  intro hc
  cases hc

/-- Static union type computed by `wrap_exposed_step_val` for `r.k`:
    `T | (if mayZero then #outOfBounds) | (if mayBrk then #skippedByBreak)`. -/
structure ExposedType where
  mayZero : Bool
  mayBrk  : Bool
  deriving DecidableEq, Repr

/-- Semantic inhabitation of `ExposedType` by a `Readout` (never admits `nullDerefFault`). -/
def Inhabits (ty : ExposedType) : Readout → Prop
  | .ok v           => NonNull v
  | .outOfBounds    => ty.mayZero = true
  | .skippedByBreak => ty.mayBrk = true
  | .nullDerefFault => False

/-- Loop-carried register state for exposed binding `.k = e` and its hidden flag `init_k`. -/
structure LoopState where
  slot      : Val
  initFlag  : InitFlag
  completed : Nat
  lastBound : Option Val
  deriving DecidableEq, Repr

/-- Initial loop-header state before iteration 0: placeholder `uninitNull`, `init_k = 0`. -/
def initLoopState : LoopState :=
  { slot := .uninitNull, initFlag := .uninit, completed := 0, lastBound := none }

/-- Operational model of `wrap_exposed_step_val` in `lower_loop_exposed.zed`:
    - `mayZero = false ∧ mayBrk = false`: unguarded fast path (`derefAndBox st.slot`).
    - Otherwise checks `initFlag == .bound` (`flag_v == 1`) before touching `slot`;
      when `flag_v != 1`, never reads `slot` and returns `#skippedByBreak` or `#outOfBounds`. -/
def wrapExposed (ty : ExposedType) (st : LoopState) : Readout :=
  if !ty.mayZero && !ty.mayBrk then
    derefAndBox st.slot
  else if st.initFlag == .bound then
    derefAndBox st.slot
  else if ty.mayZero && ty.mayBrk then
    if st.initFlag == .skippedByBreak then .skippedByBreak else .outOfBounds
  else if ty.mayZero then
    .outOfBounds
  else
    .skippedByBreak

/-- Core loop-carried invariant maintained at every loop header and exit. -/
structure StateInv (st : LoopState) : Prop where
  bound_nonNull : st.initFlag = .bound → NonNull st.slot
  bound_pos     : st.initFlag = .bound → 0 < st.completed
  bound_eq_last : st.initFlag = .bound → st.lastBound = some st.slot
  uninit_zero   : st.initFlag = .uninit → st.completed = 0 ∧ st.lastBound = none
  last_nonNull  : ∀ v, st.lastBound = some v → NonNull v

theorem initLoopState_inv : StateInv initLoopState where
  bound_nonNull := by intro h; cases h
  bound_pos     := by intro h; cases h
  bound_eq_last := by intro h; cases h
  uninit_zero   := fun _ => ⟨rfl, rfl⟩
  last_nonNull  := by intro _ h; cases h

theorem wrapExposed_of_bound (ty : ExposedType) {st : LoopState} {v : Val}
    (hfl : st.initFlag = .bound) (hsl : st.slot = v) (hnn : NonNull v) :
    wrapExposed ty st = .ok v := by
  cases hmz : ty.mayZero <;> cases hmb : ty.mayBrk <;>
    simp [wrapExposed, hmz, hmb, hfl, hsl, derefAndBox_nonNull hnn]

theorem wrapExposed_of_uninit (ty : ExposedType) {st : LoopState}
    (hfl : st.initFlag = .uninit) (hmz : ty.mayZero = true) :
    wrapExposed ty st = .outOfBounds := by
  cases hmb : ty.mayBrk <;> simp [wrapExposed, hmz, hmb, hfl]

theorem wrapExposed_of_skipped (ty : ExposedType) {st : LoopState}
    (hfl : st.initFlag = .skippedByBreak) (hmb : ty.mayBrk = true) :
    wrapExposed ty st = .skippedByBreak := by
  cases hmz : ty.mayZero <;> simp [wrapExposed, hmz, hmb, hfl]


/-! ## Section 2: Multi-Binding Loop Step Syntax, Acyclic DAG, and Transitive Decision Closure -/

/-- Variable identifier for exposed step bindings and break-guard read-sets. -/
abbrev VarName := String

/-- Per-iteration evaluation environment mapping step-local variable names to values. -/
abbrev VarEnv := VarName → Option Val

/-- Empty per-iteration environment before any step binding has executed. -/
def emptyEnv : VarEnv := fun _ => none

/-- Functional update of `VarEnv` at variable `x` with value `v`. -/
def updateEnv (env : VarEnv) (x : VarName) (v : Val) : VarEnv :=
  fun y => if y = x then some v else env y

/-- A single step binding `.name = eval(env)` declaring the exact step-local names `reads` it reads. -/
structure StepBinding where
  name  : VarName
  reads : List VarName
  eval  : VarEnv → Val

/-- A conditional `break` guard declaring the exact step-local names `reads` its condition reads. -/
structure BreakGuard where
  reads : List VarName
  cond  : VarEnv → Bool

/-- An item in a loop step body: either a step binding or a conditional `break` guard. -/
inductive StepItem where
  | bind  (b : StepBinding)
  | guard (g : BreakGuard)

/-- Read-set soundness for a binding expression `eval`. -/
def ReadsOnlyVal (reads : List VarName) (f : VarEnv → Val) : Prop :=
  ∀ env1 env2 : VarEnv, (∀ x, x ∈ reads → env1 x = env2 x) → f env1 = f env2

/-- Read-set soundness for a `break` guard condition `cond`. -/
def ReadsOnly (reads : List VarName) (cond : VarEnv → Bool) : Prop :=
  ∀ env1 env2 : VarEnv, (∀ x, x ∈ reads → env1 x = env2 x) → cond env1 = cond env2

/-- Names bound by a list of `StepBinding`s. -/
def bindingNames : List StepBinding → List VarName
  | []        => []
  | b :: rest => b.name :: bindingNames rest

/-- Names bound by a sequence of `StepItem`s. -/
def boundNames : List StepItem → List VarName
  | []               => []
  | .bind b :: rest  => b.name :: boundNames rest
  | .guard _ :: rest => boundNames rest

/-- Acyclic well-formedness of a reversed prefix of step bindings (`b :: bs` means `b` was defined
    strictly after every binding in `bs`, so `b.name` is fresh and `b.reads ⊆ bindingNames bs`). -/
def BindingsWellFormedRev : List StepBinding → Prop
  | [] => True
  | b :: bs =>
      b.name ∉ bindingNames bs ∧
      (∀ x, x ∈ b.reads → x ∈ bindingNames bs) ∧
      ReadsOnlyVal b.reads b.eval ∧
      (∀ env, NonNull (b.eval env)) ∧
      BindingsWellFormedRev bs

/-- Well-formedness of a loop step suffix given already-defined bindings `defined`:
    - unique binding names (acyclic DAG),
    - every binding's `reads` are defined strictly before it and satisfy `ReadsOnlyVal` & `NonNull`,
    - every break guard's `reads` are defined strictly before it and satisfy `ReadsOnly`. -/
def StepWellFormedFrom (defined : List VarName) : List StepItem → Prop
  | [] => True
  | .bind b :: rest =>
      b.name ∉ defined ∧
      (∀ x, x ∈ b.reads → x ∈ defined) ∧
      ReadsOnlyVal b.reads b.eval ∧
      (∀ env, NonNull (b.eval env)) ∧
      StepWellFormedFrom (b.name :: defined) rest
  | .guard g :: rest =>
      (∀ x, x ∈ g.reads → x ∈ defined) ∧
      ReadsOnly g.reads g.cond ∧
      StepWellFormedFrom defined rest

/-- Top-level well-formedness of a complete loop step body. -/
def StepWellFormed (step : List StepItem) : Prop :=
  StepWellFormedFrom [] step

theorem stepWellFormedFrom_disjoint :
    ∀ (items : List StepItem) (defined : List VarName),
      StepWellFormedFrom defined items →
      ∀ x, x ∈ defined → x ∉ boundNames items
  | [], _, _, _, _ => by simp [boundNames]
  | .bind b :: rest, defined, ⟨hnd, _, _, _, hwf⟩, x, hdef => by
      intro hmem
      simp only [boundNames, List.mem_cons] at hmem
      cases hmem with
      | inl h =>
          subst h
          exact hnd hdef
      | inr h =>
          exact stepWellFormedFrom_disjoint rest (b.name :: defined) hwf x
            (List.mem_cons_of_mem b.name hdef) h
  | .guard _ :: rest, defined, ⟨_, _, hwf⟩, x, hdef =>
      stepWellFormedFrom_disjoint rest defined hwf x hdef

/-- Exact transitive decision closure over a reversed acyclic prefix of bindings `preRev`:
    scans from newest binding to oldest, adding `b.reads` whenever `b.name` is needed. -/
def closeBindingsRev : List StepBinding → List VarName → List VarName
  | [], need => need
  | b :: bs, need =>
      if b.name ∈ need then
        closeBindingsRev bs (b.reads ++ need)
      else
        closeBindingsRev bs need

/-- A variable set `S` is transitively closed under dependencies of every binding in `bs`. -/
def ClosedUnder (bs : List StepBinding) (S : List VarName) : Prop :=
  ∀ b, b ∈ bs → b.name ∈ S → ∀ z, z ∈ b.reads → z ∈ S

theorem mem_closeBindingsRev_of_mem :
    ∀ (bs : List StepBinding) (need : List VarName) (x : VarName),
      x ∈ need → x ∈ closeBindingsRev bs need
  | [], _, _, hx => hx
  | b :: bs, need, x, hx => by
      simp only [closeBindingsRev]
      split
      · exact mem_closeBindingsRev_of_mem bs (b.reads ++ need) x (List.mem_append_right _ hx)
      · exact mem_closeBindingsRev_of_mem bs need x hx

theorem closeBindingsRev_subset_of_prop :
    ∀ (bs : List StepBinding) (need : List VarName) (P : VarName → Prop),
      (∀ y, y ∈ need → P y) →
      (∀ b, b ∈ bs → P b.name → ∀ z, z ∈ b.reads → P z) →
      ∀ x, x ∈ closeBindingsRev bs need → P x
  | [], _, _, hneed, _, x, hx => hneed x hx
  | b :: bs, need, P, hneed, hcl, x, hx => by
      simp only [closeBindingsRev] at hx
      split at hx
      · rename_i hbn
        apply closeBindingsRev_subset_of_prop bs (b.reads ++ need) P _ (fun b' hb' => hcl b' (List.mem_cons_of_mem b hb')) x hx
        intro y hy
        rcases List.mem_append.mp hy with hyr | hyn
        · exact hcl b (List.mem_cons_self ..) (hneed b.name hbn) y hyr
        · exact hneed y hyn
      · exact closeBindingsRev_subset_of_prop bs need P hneed
          (fun b' hb' => hcl b' (List.mem_cons_of_mem b hb')) x hx

theorem mem_bindingNames_of_mem :
    ∀ {bs : List StepBinding} {b : StepBinding}, b ∈ bs → b.name ∈ bindingNames bs
  | [], _, h => by cases h
  | b0 :: rest, b, h => by
      simp only [List.mem_cons] at h
      cases h with
      | inl heq => subst heq; exact List.mem_cons_self ..
      | inr hr  => exact List.mem_cons_of_mem b0.name (mem_bindingNames_of_mem hr)

theorem closeBindingsRev_sub_defined :
    ∀ (bs : List StepBinding) (need : List VarName),
      BindingsWellFormedRev bs →
      (∀ y, y ∈ need → y ∈ bindingNames bs) →
      ∀ x, x ∈ closeBindingsRev bs need → x ∈ bindingNames bs := by
  intro bs need hwf hneed x hx
  apply closeBindingsRev_subset_of_prop bs need (fun y => y ∈ bindingNames bs) hneed _ x hx
  clear hneed hx x
  induction bs with
  | nil => intro b hb; cases hb
  | cons b0 rest ih =>
      rcases hwf with ⟨_, hb0r, _, _, hwfR⟩
      intro b hb _ z hz
      simp only [List.mem_cons] at hb
      cases hb with
      | inl heq =>
          subst heq
          exact List.mem_cons_of_mem b.name (hb0r z hz)
      | inr hmem =>
          exact List.mem_cons_of_mem b0.name (ih hwfR b hmem (mem_bindingNames_of_mem hmem) z hz)

theorem not_mem_closeBindingsRev_of_fresh :
    ∀ (bs : List StepBinding) (need : List VarName) (x : VarName),
      BindingsWellFormedRev bs →
      x ∉ bindingNames bs →
      x ∉ need →
      x ∉ closeBindingsRev bs need
  | [], _, _, _, _, hnn => hnn
  | b :: bs, need, x, ⟨_, hbr, _, _, hwf⟩, hnb, hnn => by
      have hnb' : x ∉ bindingNames bs := fun h => hnb (List.mem_cons_of_mem b.name h)
      have hnr : x ∉ b.reads := fun h => hnb' (hbr x h)
      simp only [closeBindingsRev]
      split
      · apply not_mem_closeBindingsRev_of_fresh bs (b.reads ++ need) x hwf hnb'
        intro hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · exact hnr h1
        · exact hnn h2
      · exact not_mem_closeBindingsRev_of_fresh bs need x hwf hnb' hnn

/-- Theorem 1a (Exact Transitive Closure): `closeBindingsRev preRev seed` is transitively closed
    under every binding's `reads` in an acyclic well-formed prefix `preRev`. -/
theorem closeBindingsRev_closed :
    ∀ (bs : List StepBinding) (need : List VarName),
      BindingsWellFormedRev bs →
      ClosedUnder bs (closeBindingsRev bs need)
  | [], _, _ => fun _ h => by cases h
  | b :: bs, need, ⟨hfresh, _, _, _, hwf⟩ => by
      intro b' hb' hbmem z hz
      simp only [List.mem_cons] at hb'
      cases hb' with
      | inl heq =>
          subst heq
          simp only [closeBindingsRev] at hbmem ⊢
          by_cases hbn : b'.name ∈ need
          · simp only [hbn, ↓reduceIte]
            exact mem_closeBindingsRev_of_mem bs (b'.reads ++ need) z (List.mem_append_left need hz)
          · simp only [hbn, ↓reduceIte] at hbmem
            exact absurd hbmem (not_mem_closeBindingsRev_of_fresh bs need b'.name hwf hfresh hbn)
      | inr hmem =>
          simp only [closeBindingsRev] at hbmem ⊢
          split at hbmem <;> rename_i hbn <;> simp only [hbn, ↓reduceIte]
          · exact closeBindingsRev_closed bs (b.reads ++ need) hwf b' hmem hbmem z hz
          · exact closeBindingsRev_closed bs need hwf b' hmem hbmem z hz

theorem closedUnder_append {bs : List StepBinding} {u1 u2 : List VarName}
    (h1 : ClosedUnder bs u1) (h2 : ClosedUnder bs u2) :
    ClosedUnder bs (u1 ++ u2) := by
  intro b hb hmem z hz
  rcases List.mem_append.mp hmem with hm1 | hm2
  · exact List.mem_append_left u2 (h1 b hb hm1 z hz)
  · exact List.mem_append_right u1 (h2 b hb hm2 z hz)

theorem closedUnder_cons_of_not_mem {b : StepBinding} {bs : List StepBinding} {u : List VarName}
    (hfresh : b.name ∉ u) (hcl : ClosedUnder bs u) :
    ClosedUnder (b :: bs) u := by
  intro b' hb' hmem z hz
  simp only [List.mem_cons] at hb'
  cases hb' with
  | inl heq =>
      subst heq
      exact absurd hmem hfresh
  | inr hmem' =>
      exact hcl b' hmem' hmem z hz

/-- Full evaluation of a reversed binding prefix `preRev` (oldest binding evaluated first). -/
def evalBindingsRev (env0 : VarEnv) : List StepBinding → VarEnv
  | []      => env0
  | b :: bs =>
      let e := evalBindingsRev env0 bs
      updateEnv e b.name (b.eval e)

/-- Selective evaluation of ONLY bindings whose name lies in `keep` (skipping all bindings
    outside the decision closure `keep`). -/
def evalBindingsRevOnly (keep : List VarName) (env0 : VarEnv) : List StepBinding → VarEnv
  | []      => env0
  | b :: bs =>
      let e := evalBindingsRevOnly keep env0 bs
      if b.name ∈ keep then
        updateEnv e b.name (b.eval e)
      else
        e

theorem evalBindingsRev_defined_some_nonNull :
    ∀ (bs : List StepBinding),
      BindingsWellFormedRev bs →
      ∀ x, x ∈ bindingNames bs →
        ∃ v, evalBindingsRev emptyEnv bs x = some v ∧ NonNull v
  | [], _, _, hx => by cases hx
  | b :: bs, ⟨_, _, _, hnn, hwf⟩, x, hx => by
      simp only [bindingNames, List.mem_cons] at hx
      simp only [evalBindingsRev]
      by_cases hxb : x = b.name
      · subst hxb
        refine ⟨b.eval (evalBindingsRev emptyEnv bs), ?_, hnn _⟩
        simp [updateEnv]
      · cases hx with
        | inl h => exact absurd h hxb
        | inr hr =>
            obtain ⟨v, hv, hvnn⟩ := evalBindingsRev_defined_some_nonNull bs hwf x hr
            exact ⟨v, by simp [updateEnv, hxb, hv], hvnn⟩

/-- Theorem 1b (Closure-Sufficiency / Frame Theorem):
    Evaluating ONLY bindings in any transitively closed set `keep` produces the EXACT same
    value for every `x ∈ keep` as evaluating ALL bindings in `bs`. -/
theorem evalBindingsRevOnly_eq_full :
    ∀ (bs : List StepBinding) (keep : List VarName),
      BindingsWellFormedRev bs →
      ClosedUnder bs keep →
      ∀ x, x ∈ keep →
        evalBindingsRevOnly keep emptyEnv bs x = evalBindingsRev emptyEnv bs x
  | [], _, _, _, _, _ => rfl
  | b :: bs, keep, ⟨_, _, hro, _, hwf⟩, hcl, x, hx => by
      have hclBs : ClosedUnder bs keep := fun b' hb' => hcl b' (List.mem_cons_of_mem b hb')
      have ih := evalBindingsRevOnly_eq_full bs keep hwf hclBs
      simp only [evalBindingsRevOnly, evalBindingsRev]
      by_cases hxb : x = b.name
      · subst hxb
        simp only [hx, ↓reduceIte, updateEnv]
        have heval : b.eval (evalBindingsRevOnly keep emptyEnv bs) = b.eval (evalBindingsRev emptyEnv bs) := by
          apply hro
          intro z hz
          exact ih z (hcl b (List.mem_cons_self ..) hx z hz)
        rw [heval]
      · split
        · simp only [updateEnv, hxb, ↓reduceIte]
          exact ih x hx
        · simp only [updateEnv, hxb, ↓reduceIte]
          exact ih x hx

/-- Corollary 1c (Guard Condition Frame Independence):
    A `break` guard `g` evaluated under selective closure evaluation `evalBindingsRevOnly cumU`
    produces the EXACT same boolean decision as under full sequential evaluation. -/
theorem guard_cond_eq_on_closed (bs : List StepBinding) (g : BreakGuard) (cumU : List VarName)
    (hwf : BindingsWellFormedRev bs) (hcl : ClosedUnder bs cumU)
    (hro : ReadsOnly g.reads g.cond) (hsub : ∀ x, x ∈ g.reads → x ∈ cumU) :
    g.cond (evalBindingsRevOnly cumU emptyEnv bs) = g.cond (evalBindingsRev emptyEnv bs) := by
  apply hro
  intro x hx
  exact evalBindingsRevOnly_eq_full bs cumU hwf hcl x (hsub x hx)


/-! ## Section 3: Design-Spec Reference Semantics (`04-generations-and-recursion.md` §4.3–4.4) -/

/-- Outcome of one loop iteration under the design-spec checkpoint decision-closure semantics:
    - `broke cumU envU`: a `break` fired with cumulative transitive closure `cumU`; ONLY
      bindings in `cumU` were evaluated (in `envU`), and every binding outside `cumU`
      (whether written BEFORE or AFTER the firing `break`) is `#skippedByBreak`.
    - `completed envFull`: no `break` fired; all step bindings completed in `envFull`. -/
inductive StepDesignResult where
  | broke     (cumU : List VarName) (envU : VarEnv)
  | completed (envFull : VarEnv)

/-- Design-spec single-step evaluator walking items with accumulated reversed binding prefix
    `preRev` and cumulative checkpoint closure `cumU`. Bindings outside `cumU` NEVER commit
    when a `break` fires (even when written textually before the `break`). -/
def evalDesignStepAux (preRev : List StepBinding) (cumU : List VarName) :
    List StepItem → StepDesignResult
  | [] =>
      .completed (evalBindingsRev emptyEnv preRev)
  | .bind b :: rest =>
      evalDesignStepAux (b :: preRev) cumU rest
  | .guard g :: rest =>
      let cumU' := closeBindingsRev preRev g.reads ++ cumU
      let envU := evalBindingsRevOnly cumU' emptyEnv preRev
      if g.cond envU then
        .broke cumU' envU
      else
        evalDesignStepAux preRev cumU' rest

/-- Design-spec single-step semantics for a complete step body. -/
def evalDesignStep (step : List StepItem) : StepDesignResult :=
  evalDesignStepAux [] [] step

/-- Multi-iteration design-spec readout semantics for exposed variable `x`:
    - 0 iterations (`steps = []`) -> `#outOfBounds`;
    - firing `break` with closure `cumU` -> `.ok v` if `x ∈ cumU`, else `#skippedByBreak`
      (for any `x ∈ boundNames step`, even if earlier iterations bound `x`!);
    - completed iterations without breaking -> `.ok v` from the final iteration. -/
def runDesignSpec (last : VarEnv) (ran : Bool) : List (List StepItem) → VarName → Readout
  | [], x =>
      if ran then
        match last x with
        | some v => .ok v
        | none   => .outOfBounds
      else
        .outOfBounds
  | step :: rest, x =>
      match evalDesignStep step with
      | .broke cumU envU =>
          if x ∈ cumU then
            match envU x with
            | some v => .ok v
            | none   => .skippedByBreak
          else if x ∈ boundNames step then
            .skippedByBreak
          else if ran then
            match last x with
            | some v => .ok v
            | none   => .outOfBounds
          else
            .outOfBounds
      | .completed envFull =>
          runDesignSpec envFull true rest x


/-! ## Section 4: Lowered IR Execution Model (`lower_loop_exposed.zed` + `lower_loop_break.zed`) -/

/-- Static analysis mirroring `binding_skipped_by_break` (`lower_loop_break.zed`):
    returns `true` iff SOME `break` guard in the step does NOT include `x` in its cumulative
    transitive decision closure (so `x` needs `#skippedByBreak` in its union type and flag). -/
def staticMaySkipAux (preRev : List StepBinding) (cumU : List VarName) (x : VarName) :
    List StepItem → Bool
  | []               => false
  | .bind b :: rest  => staticMaySkipAux (b :: preRev) cumU x rest
  | .guard g :: rest =>
      let cumU' := closeBindingsRev preRev g.reads ++ cumU
      if x ∈ cumU' then
        staticMaySkipAux preRev cumU' x rest
      else
        true

/-- Top-level static `#skippedByBreak` predicate for exposed binding `x` in `step`. -/
def staticMaySkip (step : List StepItem) (x : VarName) : Bool :=
  staticMaySkipAux [] [] x step

/-- Static union type assigned to exposed binding `x` by `append_body_exposed_loop_vars`. -/
def staticExposedType (mayZero : Bool) (step : List StepItem) (x : VarName) : ExposedType :=
  { mayZero := mayZero, mayBrk := staticMaySkip step x }

/-- Loop-carried `LoopState` map across all exposed variable names in a loop. -/
abbrev MultiState := VarName → LoopState

/-- Initial multi-variable loop state before iteration 0 (`uninitNull`, `initFlag = .uninit`). -/
def initMultiState : MultiState := fun _ => initLoopState

/-- Pointwise update of `MultiState` at variable `x`. -/
def setMulti (ms : MultiState) (x : VarName) (st : LoopState) : MultiState :=
  fun y => if y = x then st else ms y

theorem initMultiState_inv (x : VarName) : StateInv (initMultiState x) :=
  initLoopState_inv

/-- Per-break trampoline mirroring `open_break_flag_trampoline` / `replace_break_flag_vregs`:
    marks EVERY exposed step binding `y ∈ allBound` outside the firing break's cumulative
    decision closure `keep` with `initFlag := .skippedByBreak` (`two_v = 2`), whether `y`
    appeared BEFORE or AFTER the firing `break`, while preserving every `y ∈ keep` with its
    evaluated breaking-step value and `initFlag = .bound`. -/
def applyBreakTrampoline (ms : MultiState) (allBound : List VarName) (keep : List VarName) : MultiState :=
  fun y =>
    if y ∈ allBound ∧ y ∉ keep then
      { ms y with initFlag := .skippedByBreak }
    else
      ms y

theorem applyBreakTrampoline_preserves_inv (ms : MultiState) (allBound keep : List VarName)
    (hinv : ∀ y, StateInv (ms y)) (y : VarName) :
    StateInv (applyBreakTrampoline ms allBound keep y) := by
  simp only [applyBreakTrampoline]
  split
  · refine ⟨?_, ?_, ?_, ?_, (hinv y).last_nonNull⟩ <;> (intro h; cases h)
  · exact hinv y

/-- Lowered sequential execution of one loop iteration with per-break closure trampoline. -/
def loweredExecStepAux (allBound : List VarName) (preRev : List StepBinding) (cumU : List VarName)
    (ms : MultiState) (env : VarEnv) :
    List StepItem → MultiState × Option (List VarName)
  | [] => (ms, none)
  | .bind b :: rest =>
      let v := b.eval env
      let st := ms b.name
      let st' : LoopState :=
        { slot := v, initFlag := .bound, completed := st.completed + 1, lastBound := some v }
      loweredExecStepAux allBound (b :: preRev) cumU (setMulti ms b.name st') (updateEnv env b.name v) rest
  | .guard g :: rest =>
      let cumU' := closeBindingsRev preRev g.reads ++ cumU
      if g.cond env then
        (applyBreakTrampoline ms allBound cumU', some cumU')
      else
        loweredExecStepAux allBound preRev cumU' ms env rest

/-- Lowered execution of a complete loop step body. -/
def loweredExecStep (ms : MultiState) (step : List StepItem) : MultiState × Option (List VarName) :=
  loweredExecStepAux (boundNames step) [] [] ms emptyEnv step

/-- Multi-iteration lowered loop execution until `while` exits (`[]`) or a `break` fires. -/
def runLoweredTrace (ms : MultiState) : List (List StepItem) → MultiState × Option (List VarName)
  | [] => (ms, none)
  | step :: rest =>
      match loweredExecStep ms step with
      | (ms', none)      => runLoweredTrace ms' rest
      | (ms', some cumU) => (ms', some cumU)


/-! ## Section 5: Core Equivalence & Soundness Theorems (Lowered IR == Design Spec) -/

/-- Invariant asserting that every already-executed binding in `preRev` is stored in `ms`
    with `initFlag = .bound` and exact slot value matching `evalBindingsRev emptyEnv preRev`. -/
def PrefixSynced (preRev : List StepBinding) (ms : MultiState) : Prop :=
  ∀ x, x ∈ bindingNames preRev →
    ∃ v, evalBindingsRev emptyEnv preRev x = some v ∧ NonNull v ∧
         (ms x).initFlag = .bound ∧ (ms x).slot = v ∧ (ms x).lastBound = some v

theorem prefixSynced_cons {b : StepBinding} {preRev : List StepBinding} {ms : MultiState}
    (hnn : NonNull (b.eval (evalBindingsRev emptyEnv preRev)))
    (hsync : PrefixSynced preRev ms) :
    let v := b.eval (evalBindingsRev emptyEnv preRev)
    let st' : LoopState :=
      { slot := v, initFlag := .bound, completed := (ms b.name).completed + 1, lastBound := some v }
    PrefixSynced (b :: preRev) (setMulti ms b.name st') := by
  dsimp only
  intro x hx
  simp only [bindingNames, List.mem_cons] at hx
  by_cases hxb : x = b.name
  · subst hxb
    refine ⟨b.eval (evalBindingsRev emptyEnv preRev), ?_, hnn, ?_, ?_, ?_⟩
    · simp [evalBindingsRev, updateEnv]
    · simp [setMulti]
    · simp [setMulti]
    · simp [setMulti]
  · cases hx with
    | inl h => exact absurd h hxb
    | inr hr =>
        obtain ⟨w, hew, hwnn, hfl, hsl, hlb⟩ := hsync x hr
        refine ⟨w, ?_, hwnn, ?_, ?_, ?_⟩
        · simp [evalBindingsRev, updateEnv, hxb, hew]
        · simp [setMulti, hxb, hfl]
        · simp [setMulti, hxb, hsl]
        · simp [setMulti, hxb, hlb]

/-- Helper connecting `allBound = bindingNames preRev ++ boundNames rest` (as membership). -/
def CoversAll (allBound : List VarName) (preRev : List StepBinding) (rest : List StepItem) : Prop :=
  ∀ x, x ∈ allBound ↔ x ∈ bindingNames preRev ∨ x ∈ boundNames rest

theorem coversAll_init (step : List StepItem) : CoversAll (boundNames step) [] step := by
  intro x
  simp [bindingNames]

theorem coversAll_bind {allBound : List VarName} {preRev : List StepBinding}
    {b : StepBinding} {rest : List StepItem}
    (hcov : CoversAll allBound preRev (.bind b :: rest)) :
    CoversAll allBound (b :: preRev) rest := by
  intro x
  rw [hcov x]
  simp only [bindingNames, boundNames, List.mem_cons]
  constructor
  · intro h
    rcases h with hp | (hb | hr)
    · exact Or.inl (Or.inr hp)
    · exact Or.inl (Or.inl hb)
    · exact Or.inr hr
  · intro h
    rcases h with (hb | hp) | hr
    · exact Or.inr (Or.inl hb)
    · exact Or.inl hp
    · exact Or.inr (Or.inr hr)

theorem coversAll_guard {allBound : List VarName} {preRev : List StepBinding}
    {g : BreakGuard} {rest : List StepItem}
    (hcov : CoversAll allBound preRev (.guard g :: rest)) :
    CoversAll allBound preRev rest := by
  intro x
  rw [hcov x]
  simp [boundNames]

/-- Theorem 2 (Single-Step Lowering-to-Design Agreement):
    For any well-formed loop step, `loweredExecStepAux` and `evalDesignStepAux` take the EXACT
    same break/complete branch, preserve `StateInv`, maintain `staticMaySkipAux` soundness, and
    match on every exposed binding (evaluated & `.bound` inside `cumU`, `.skippedByBreak` outside). -/
theorem loweredExecStepAux_agrees_with_design :
    ∀ (rest : List StepItem) (allBound : List VarName) (preRev : List StepBinding)
      (cumU : List VarName) (ms : MultiState),
      StepWellFormedFrom (bindingNames preRev) rest →
      BindingsWellFormedRev preRev →
      CoversAll allBound preRev rest →
      ClosedUnder preRev cumU →
      (∀ y, y ∈ cumU → y ∈ bindingNames preRev) →
      (∀ y, StateInv (ms y)) →
      PrefixSynced preRev ms →
      let lr := loweredExecStepAux allBound preRev cumU ms (evalBindingsRev emptyEnv preRev) rest
      let dr := evalDesignStepAux preRev cumU rest
      (∀ y, StateInv (lr.1 y)) ∧
      match dr with
      | .broke cumU' envU =>
          lr.2 = some cumU' ∧
          (∀ x, x ∈ cumU' →
            ∃ v, envU x = some v ∧ NonNull v ∧
                 (lr.1 x).initFlag = .bound ∧ (lr.1 x).slot = v ∧ (lr.1 x).lastBound = some v) ∧
          (∀ x, x ∈ allBound → x ∉ cumU' →
            (lr.1 x).initFlag = .skippedByBreak ∧ staticMaySkipAux preRev cumU x rest = true)
      | .completed envFull =>
          lr.2 = none ∧
          (∀ x, x ∈ allBound →
            ∃ v, envFull x = some v ∧ NonNull v ∧
                 (lr.1 x).initFlag = .bound ∧ (lr.1 x).slot = v ∧ (lr.1 x).lastBound = some v)
  | [], allBound, preRev, _, ms, _, _, hcov, _, _, hinv, hsync => by
      simp only [loweredExecStepAux, evalDesignStepAux]
      refine ⟨hinv, trivial, ?_⟩
      intro x hx
      have hxp : x ∈ bindingNames preRev := by
        have h := (hcov x).mp hx
        simp only [boundNames, List.not_mem_nil, or_false] at h
        exact h
      exact hsync x hxp
  | .bind b :: rest, allBound, preRev, cumU, ms,
      ⟨hfresh, hreads, hro, hnn, hwfR⟩, hwfPre, hcov, hclU, hsubU, hinv, hsync => by
      let env := evalBindingsRev emptyEnv preRev
      let v := b.eval env
      let st' : LoopState :=
        { slot := v, initFlag := .bound, completed := (ms b.name).completed + 1, lastBound := some v }
      let ms1 := setMulti ms b.name st'
      have hwfPre1 : BindingsWellFormedRev (b :: preRev) :=
        ⟨hfresh, hreads, hro, hnn, hwfPre⟩
      have hinv1 : ∀ y, StateInv (ms1 y) := by
        intro y
        by_cases hy : y = b.name
        · subst hy
          simp only [ms1, setMulti, ↓reduceIte]
          refine ⟨fun _ => hnn env, fun _ => Nat.succ_pos _, fun _ => rfl, ?_, ?_⟩
          · intro h; cases h
          · intro w hw; cases hw; exact hnn env
        · simp only [ms1, setMulti, hy, ↓reduceIte]
          exact hinv y
      have hsync1 : PrefixSynced (b :: preRev) ms1 :=
        prefixSynced_cons (hnn env) hsync
      have hbNotU : b.name ∉ cumU := fun h => hfresh (hsubU b.name h)
      have hclU1 : ClosedUnder (b :: preRev) cumU :=
        closedUnder_cons_of_not_mem hbNotU hclU
      have hsubU1 : ∀ y, y ∈ cumU → y ∈ bindingNames (b :: preRev) :=
        fun y hy => List.mem_cons_of_mem b.name (hsubU y hy)
      have hcov1 : CoversAll allBound (b :: preRev) rest := coversAll_bind hcov
      have ih := loweredExecStepAux_agrees_with_design rest allBound (b :: preRev) cumU ms1
        hwfR hwfPre1 hcov1 hclU1 hsubU1 hinv1 hsync1
      simpa only [loweredExecStepAux, evalDesignStepAux, staticMaySkipAux, evalBindingsRev] using ih
  | .guard g :: rest, allBound, preRev, cumU, ms,
      ⟨hgreads, hgro, hwfR⟩, hwfPre, hcov, hclU, hsubU, hinv, hsync => by
      let u_g := closeBindingsRev preRev g.reads
      let cumU' := u_g ++ cumU
      have hclUg : ClosedUnder preRev u_g := closeBindingsRev_closed preRev g.reads hwfPre
      have hclU' : ClosedUnder preRev cumU' := closedUnder_append hclUg hclU
      have hsubUg : ∀ y, y ∈ u_g → y ∈ bindingNames preRev :=
        closeBindingsRev_sub_defined preRev g.reads hwfPre hgreads
      have hsubU' : ∀ y, y ∈ cumU' → y ∈ bindingNames preRev := by
        intro y hy
        rcases List.mem_append.mp hy with h1 | h2
        · exact hsubUg y h1
        · exact hsubU y h2
      have hreadsSub : ∀ x, x ∈ g.reads → x ∈ cumU' :=
        fun x hx => List.mem_append_left cumU (mem_closeBindingsRev_of_mem preRev g.reads x hx)
      have hcondEq :
          g.cond (evalBindingsRevOnly cumU' emptyEnv preRev) =
          g.cond (evalBindingsRev emptyEnv preRev) :=
        guard_cond_eq_on_closed preRev g cumU' hwfPre hclU' hgro hreadsSub
      simp only [loweredExecStepAux, evalDesignStepAux, staticMaySkipAux]
      rw [hcondEq]
      cases hcond : g.cond (evalBindingsRev emptyEnv preRev) with
      | true =>
          simp only [↓reduceIte]
          refine ⟨applyBreakTrampoline_preserves_inv ms allBound cumU' hinv, trivial, ?_, ?_⟩
          · intro x hx
            have hxp : x ∈ bindingNames preRev := hsubU' x hx
            obtain ⟨v, hev, hvnn, hfl, hsl, hlb⟩ := hsync x hxp
            have heqOnly :
                evalBindingsRevOnly cumU' emptyEnv preRev x = evalBindingsRev emptyEnv preRev x :=
              evalBindingsRevOnly_eq_full preRev cumU' hwfPre hclU' x hx
            have htr : applyBreakTrampoline ms allBound cumU' x = ms x := by
              simp [applyBreakTrampoline, cumU', u_g, hx]
            rw [heqOnly, htr]
            exact ⟨v, hev, hvnn, hfl, hsl, hlb⟩
          · intro x hxa hxnot
            refine ⟨?_, ?_⟩
            · simp [applyBreakTrampoline, hxa, hxnot]
            · simp [hxnot]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hcov1 : CoversAll allBound preRev rest := coversAll_guard hcov
          have ih := loweredExecStepAux_agrees_with_design rest allBound preRev cumU' ms
            hwfR hwfPre hcov1 hclU' hsubU' hinv hsync
          rcases ih with ⟨hinvR, hmatchR⟩
          refine ⟨hinvR, ?_⟩
          cases hdr : evalDesignStepAux preRev cumU' rest with
          | broke cumU2 envU2 =>
              rw [hdr] at hmatchR
              rcases hmatchR with ⟨hlr2, hreq2, hskip2⟩
              refine ⟨hlr2, hreq2, ?_⟩
              intro x hxa hxnot2
              have ⟨hfl, hmskip⟩ := hskip2 x hxa hxnot2
              refine ⟨hfl, ?_⟩
              by_cases hxin : x ∈ cumU'
              · simp [cumU', u_g, hxin, hmskip]
              · simp [cumU', u_g, hxin]
          | completed envFull =>
              rw [hdr] at hmatchR
              exact hmatchR

/-- Theorem 2 Corollary (Top-Level Single-Step Agreement): `loweredExecStep` agrees with
    `evalDesignStep` on every well-formed loop step body. -/
theorem loweredExecStep_agrees_with_design (step : List StepItem) (ms : MultiState)
    (hwf : StepWellFormed step) (hinv : ∀ y, StateInv (ms y)) :
    let lr := loweredExecStep ms step
    let dr := evalDesignStep step
    (∀ y, StateInv (lr.1 y)) ∧
    match dr with
    | .broke cumU' envU =>
        lr.2 = some cumU' ∧
        (∀ x, x ∈ cumU' →
          ∃ v, envU x = some v ∧ NonNull v ∧
               (lr.1 x).initFlag = .bound ∧ (lr.1 x).slot = v ∧ (lr.1 x).lastBound = some v) ∧
        (∀ x, x ∈ boundNames step → x ∉ cumU' →
          (lr.1 x).initFlag = .skippedByBreak ∧ staticMaySkip step x = true)
    | .completed envFull =>
        lr.2 = none ∧
        (∀ x, x ∈ boundNames step →
          ∃ v, envFull x = some v ∧ NonNull v ∧
               (lr.1 x).initFlag = .bound ∧ (lr.1 x).slot = v ∧ (lr.1 x).lastBound = some v) :=
  loweredExecStepAux_agrees_with_design step (boundNames step) [] [] ms
    hwf trivial (coversAll_init step) (fun _ h => by cases h) (fun _ h => by cases h)
    hinv (fun _ h => by cases h)

/-- Internal inductive invariant for multi-iteration traces connecting `runLoweredTrace` and
    `runDesignSpec`. -/
theorem runLoweredTrace_agrees_with_design_aux :
    ∀ (steps : List (List StepItem)) (vars : List VarName) (x : VarName)
      (ty : ExposedType) (ms : MultiState) (last : VarEnv) (ran : Bool),
      x ∈ vars →
      (∀ s, s ∈ steps → StepWellFormed s ∧ boundNames s = vars) →
      (∀ s, s ∈ steps → staticMaySkip s x = true → ty.mayBrk = true) →
      (ty.mayZero = false → ran = true ∨ steps ≠ []) →
      (∀ y, StateInv (ms y)) →
      (ran = false → (ms x).initFlag = .uninit) →
      (ran = true → ∃ v, last x = some v ∧ NonNull v ∧ (ms x).initFlag = .bound ∧ (ms x).slot = v) →
      let stF := (runLoweredTrace ms steps).1 x
      wrapExposed ty stF = runDesignSpec last ran steps x ∧
      Inhabits ty (wrapExposed ty stF) ∧
      wrapExposed ty stF ≠ .nullDerefFault
  | [], _, x, ty, ms, last, ran, _, _, _, hzero, _, hfalse, htrue => by
      simp only [runLoweredTrace, runDesignSpec]
      cases ran with
      | false =>
          have hmz : ty.mayZero = true := by
            cases h : ty.mayZero with
            | true => rfl
            | false =>
                have hc := hzero h
                rcases hc with h1 | h2
                · cases h1
                · exact absurd rfl h2
          have hfl : (ms x).initFlag = .uninit := hfalse rfl
          have hw : wrapExposed ty (ms x) = .outOfBounds := wrapExposed_of_uninit ty hfl hmz
          refine ⟨hw, ?_, ?_⟩
          · rw [hw]; exact hmz
          · rw [hw]; intro hc; cases hc
      | true =>
          obtain ⟨v, hlv, hvnn, hfl, hsl⟩ := htrue rfl
          have hw : wrapExposed ty (ms x) = .ok v := wrapExposed_of_bound ty hfl hsl hvnn
          simp only [hlv]
          refine ⟨hw, ?_, ?_⟩
          · rw [hw]; exact hvnn
          · rw [hw]; intro hc; cases hc
  | step :: rest, vars, x, ty, ms, last, ran, hxv, hwfAll, hbrkAll, _, hinv, _, _ => by
      have ⟨hwf, hbvars⟩ := hwfAll step (List.mem_cons_self ..)
      have hwfRest : ∀ s, s ∈ rest → StepWellFormed s ∧ boundNames s = vars :=
        fun s hs => hwfAll s (List.mem_cons_of_mem step hs)
      have hbrkStep : staticMaySkip step x = true → ty.mayBrk = true :=
        hbrkAll step (List.mem_cons_self ..)
      have hbrkRest : ∀ s, s ∈ rest → staticMaySkip s x = true → ty.mayBrk = true :=
        fun s hs => hbrkAll s (List.mem_cons_of_mem step hs)
      have hstep := loweredExecStep_agrees_with_design step ms hwf hinv
      rcases hstep with ⟨hinv1, hmatch⟩
      simp only [runLoweredTrace, runDesignSpec]
      cases hdr : evalDesignStep step with
      | broke cumU' envU =>
          rw [hdr] at hmatch
          rcases hmatch with ⟨hlr2, hreq, hskip⟩
          cases hlr : loweredExecStep ms step with
          | mk ms1 brkOpt =>
              rw [hlr] at hlr2 hinv1 hreq hskip
              dsimp only at hlr2 hinv1 hreq hskip
              rw [hlr2]
              by_cases hxin : x ∈ cumU'
              · obtain ⟨v, hev, hvnn, hfl, hsl, _⟩ := hreq x hxin
                have hw : wrapExposed ty (ms1 x) = .ok v := wrapExposed_of_bound ty hfl hsl hvnn
                simp only [hxin, ↓reduceIte, hev]
                refine ⟨hw, ?_, ?_⟩
                · rw [hw]; exact hvnn
                · rw [hw]; intro hc; cases hc
              · have hxb : x ∈ boundNames step := hbvars ▸ hxv
                obtain ⟨hfl, hmskip⟩ := hskip x hxb hxin
                have hmb : ty.mayBrk = true := hbrkStep hmskip
                have hw : wrapExposed ty (ms1 x) = .skippedByBreak := wrapExposed_of_skipped ty hfl hmb
                simp only [hxin, ↓reduceIte, hxb]
                refine ⟨hw, ?_, ?_⟩
                · rw [hw]; exact hmb
                · rw [hw]; intro hc; cases hc
      | completed envFull =>
          rw [hdr] at hmatch
          rcases hmatch with ⟨hlr2, hcomp⟩
          cases hlr : loweredExecStep ms step with
          | mk ms1 brkOpt =>
              rw [hlr] at hlr2 hinv1 hcomp
              dsimp only at hlr2 hinv1 hcomp
              rw [hlr2]
              have hxb : x ∈ boundNames step := hbvars ▸ hxv
              obtain ⟨v, hev, hvnn, hfl, hsl, _⟩ := hcomp x hxb
              exact runLoweredTrace_agrees_with_design_aux rest vars x ty ms1 envFull true
                hxv hwfRest hbrkRest (fun _ => Or.inl rfl) hinv1
                (fun h => by cases h) (fun _ => ⟨v, hev, hvnn, hfl, hsl⟩)

/-- Theorem 3 (Main Multi-Iteration Lowering == Design-Spec Equivalence & Memory-Safety Theorem):
    For EVERY finite trace of well-formed loop steps binding `vars`, for EVERY exposed variable
    `x ∈ vars`, and for EVERY sound static `ExposedType` (`mayZero` guards empty trace; `mayBrk`
    guards any step where `staticMaySkip s x = true`):
      1. `wrapExposed ty ((runLoweredTrace initMultiState steps).1 x)` equals the exact
         design-spec semantics `runDesignSpec emptyEnv false steps x`;
      2. the readout inhabits `ty`; and
      3. reading `r.x` NEVER dereferences `uninitNull` (`≠ .nullDerefFault`). -/
theorem lowered_matches_design_spec
    (steps : List (List StepItem)) (vars : List VarName) (x : VarName) (ty : ExposedType)
    (hxv : x ∈ vars)
    (hwfAll : ∀ s, s ∈ steps → StepWellFormed s ∧ boundNames s = vars)
    (hbrkAll : ∀ s, s ∈ steps → staticMaySkip s x = true → ty.mayBrk = true)
    (hzero : ty.mayZero = false → steps ≠ []) :
    let stF := (runLoweredTrace initMultiState steps).1 x
    wrapExposed ty stF = runDesignSpec emptyEnv false steps x ∧
    Inhabits ty (wrapExposed ty stF) ∧
    wrapExposed ty stF ≠ .nullDerefFault :=
  runLoweredTrace_agrees_with_design_aux steps vars x ty initMultiState emptyEnv false
    hxv hwfAll hbrkAll (fun h => Or.inr (hzero h)) initMultiState_inv (fun _ => rfl) (fun h => by cases h)

/-- Corollary 4 (0 Iterations -> `#outOfBounds` with Zero Null-Pointer Dereferences):
    After 0 iterations (`steps = []`), `wrapExposed` produces `.outOfBounds` whenever
    `mayZero = true` and never faults with `nullDerefFault`. -/
theorem multi_zero_iter_produces_oob (x : VarName) (ty : ExposedType) (hmz : ty.mayZero = true) :
    wrapExposed ty ((runLoweredTrace initMultiState []).1 x) = .outOfBounds ∧
    wrapExposed ty ((runLoweredTrace initMultiState []).1 x) ≠ .nullDerefFault := by
  simp only [runLoweredTrace]
  have hw := wrapExposed_of_uninit ty (st := initMultiState x) rfl hmz
  refine ⟨hw, ?_⟩
  rw [hw]
  intro hc
  cases hc

/-- Corollary 5 (Unguarded Fast-Path Equivalence When `mayZero = false ∧ mayBrk = false`):
    When static analysis proves the loop executes at least once (`steps ≠ []`) and `x` lies in
    every `break`'s transitive decision closure (`staticMaySkip s x = false` for all steps),
    the unguarded direct read `derefAndBox stF.slot` equals both the fully guarded readout
    and the design-spec reference semantics, returning `.ok v` with zero hidden flag overhead. -/
theorem multi_unguarded_fast_path_sound
    (steps : List (List StepItem)) (vars : List VarName) (x : VarName)
    (hxv : x ∈ vars)
    (hne : steps ≠ [])
    (hwfAll : ∀ s, s ∈ steps → StepWellFormed s ∧ boundNames s = vars)
    (hnoskip : ∀ s, s ∈ steps → staticMaySkip s x = false) :
    let stF := (runLoweredTrace initMultiState steps).1 x
    derefAndBox stF.slot = wrapExposed ⟨true, true⟩ stF ∧
    derefAndBox stF.slot = runDesignSpec emptyEnv false steps x ∧
    ∃ v, NonNull v ∧ derefAndBox stF.slot = .ok v := by
  have hfast := lowered_matches_design_spec steps vars x ⟨false, false⟩ hxv hwfAll
    (fun s hs hsk => by rw [hnoskip s hs] at hsk; cases hsk) (fun _ => hne)
  have hfull := lowered_matches_design_spec steps vars x ⟨true, true⟩ hxv hwfAll
    (fun _ _ _ => rfl) (fun h => by cases h)
  rcases hfast with ⟨hfEq, hfInh, _⟩
  rcases hfull with ⟨hfullEq, _, _⟩
  simp only [wrapExposed, Bool.not_false, Bool.and_self, ↓reduceIte] at hfEq hfInh
  refine ⟨hfEq.trans hfullEq.symm, hfEq, ?_⟩
  cases hres : derefAndBox ((runLoweredTrace initMultiState steps).1 x).slot with
  | ok v =>
      rw [hres] at hfInh
      exact ⟨v, hfInh, rfl⟩
  | outOfBounds => rw [hres] at hfInh; cases hfInh
  | skippedByBreak => rw [hres] at hfInh; cases hfInh
  | nullDerefFault => rw [hres] at hfInh; cases hfInh


/-! ## Section 6: Single-Binding Trace Specialization (Corrected L11 Break Semantics) -/

/-- Observable action of a single loop iteration with respect to exposed binding `.k = e`
    under the corrected design-spec break rule (fixing `5601e0d5` / L11):
    - `breakSkipsBind`: a `break` fires whose decision closure does NOT require `.k`
      (whether `.k = e` was written BEFORE or AFTER the `break`, e.g. `.k = t + 7; if t == n { break; };`).
    - `bindReadByBreak v`: a `break` fires whose transitive decision closure DOES require `.k`
      (e.g. `.k = t + 7; if k == n { break; };` or via `q = k * 2`), so `.k` is evaluated and exposed.
    - `bindContinue v`: no `break` fires; `.k = e` completes and the loop continues. -/
inductive IterStep where
  | breakSkipsBind
  | bindReadByBreak (v : Val)
  | bindContinue (v : Val)
  deriving DecidableEq, Repr

/-- How a single-binding loop trace terminated. -/
inductive ExitKind where
  | whileFalse
  | skippedBreak
  | depBreak
  deriving DecidableEq, Repr

/-- Single-step state transition matching the corrected design-spec break rule. -/
def execStep (st : LoopState) : IterStep → LoopState × Option ExitKind
  | .breakSkipsBind =>
      ({ st with initFlag := .skippedByBreak }, some .skippedBreak)
  | .bindReadByBreak v =>
      ({ slot := v, initFlag := .bound, completed := st.completed + 1, lastBound := some v },
       some .depBreak)
  | .bindContinue v =>
      ({ slot := v, initFlag := .bound, completed := st.completed + 1, lastBound := some v }, none)

/-- Execute a finite single-binding trace while the `while` condition holds. -/
def runTrace (st : LoopState) : List IterStep → LoopState × ExitKind
  | [] => (st, .whileFalse)
  | step :: rest =>
      match execStep st step with
      | (st', none)    => runTrace st' rest
      | (st', some ex) => (st', ex)

/-- Every value produced by `.k = e` along a trace is non-null. -/
def TraceValuesNonNull : List IterStep → Prop
  | []                         => True
  | .breakSkipsBind :: rest    => TraceValuesNonNull rest
  | .bindReadByBreak v :: rest => NonNull v ∧ TraceValuesNonNull rest
  | .bindContinue v :: rest    => NonNull v ∧ TraceValuesNonNull rest

/-- Reference outcome for a single exposed binding under the corrected design-spec break rule. -/
def refOutcome (last : Option Val) : List IterStep → Option Val × ExitKind
  | []                        => (last, .whileFalse)
  | .breakSkipsBind :: _      => (none, .skippedBreak)
  | .bindReadByBreak v :: _   => (some v, .depBreak)
  | .bindContinue v :: rest   => refOutcome (some v) rest

/-- Whether a trace exits via a `break` whose decision closure excludes `.k`. -/
def traceHasSkippingBreak : List IterStep → Bool
  | []                        => false
  | .breakSkipsBind :: _      => true
  | .bindReadByBreak _ :: _   => false
  | .bindContinue _ :: rest   => traceHasSkippingBreak rest

/-- Static analysis soundness for a single-binding trace. -/
structure StaticAnalysisSound (ty : ExposedType) (trace : List IterStep) : Prop where
  zero_guard : ty.mayZero = false → trace ≠ []
  brk_guard  : ty.mayBrk = false → traceHasSkippingBreak trace = false

theorem execStep_preserves_inv {st : LoopState} (step : IterStep)
    (hinv : StateInv st)
    (hval : match step with
            | .breakSkipsBind   => True
            | .bindReadByBreak v => NonNull v
            | .bindContinue v    => NonNull v) :
    StateInv (execStep st step).1 := by
  cases step with
  | breakSkipsBind =>
      refine ⟨?_, ?_, ?_, ?_, hinv.last_nonNull⟩ <;> (intro h; cases h)
  | bindReadByBreak v =>
      refine ⟨fun _ => hval, fun _ => Nat.succ_pos st.completed, fun _ => rfl, ?_, ?_⟩
      · intro h; cases h
      · intro w hw; cases hw; exact hval
  | bindContinue v =>
      refine ⟨fun _ => hval, fun _ => Nat.succ_pos st.completed, fun _ => rfl, ?_, ?_⟩
      · intro h; cases h
      · intro w hw; cases hw; exact hval

theorem runTrace_preserves_inv :
    ∀ (trace : List IterStep) (st : LoopState),
      StateInv st → TraceValuesNonNull trace → StateInv (runTrace st trace).1
  | [], _, hinv, _ => hinv
  | .breakSkipsBind :: _, _, hinv, _ =>
      execStep_preserves_inv .breakSkipsBind hinv trivial
  | .bindReadByBreak v :: _, _, hinv, ⟨hv, _⟩ =>
      execStep_preserves_inv (.bindReadByBreak v) hinv hv
  | .bindContinue v :: rest, st, hinv, ⟨hv, hrest⟩ =>
      runTrace_preserves_inv rest (execStep st (.bindContinue v)).1
        (execStep_preserves_inv (.bindContinue v) hinv hv) hrest

theorem runTrace_refOutcome_correspondence :
    ∀ (trace : List IterStep) (st : LoopState),
      (st.initFlag = .bound ↔ st.lastBound.isSome) →
      (st.initFlag = .bound → st.lastBound = some st.slot) →
      (st.initFlag = .skippedByBreak → False) →
      (runTrace st trace).2 = (refOutcome st.lastBound trace).2 ∧
      (match (runTrace st trace).2 with
       | .skippedBreak =>
           (runTrace st trace).1.initFlag = .skippedByBreak
       | .whileFalse =>
           match (refOutcome st.lastBound trace).1 with
           | none   => (runTrace st trace).1.initFlag = .uninit
           | some v => (runTrace st trace).1.initFlag = .bound ∧ (runTrace st trace).1.slot = v
       | .depBreak =>
           ∃ v, (refOutcome st.lastBound trace).1 = some v ∧
                (runTrace st trace).1.initFlag = .bound ∧ (runTrace st trace).1.slot = v)
  | [], st, hiff, heq, hnoskip => by
      simp only [runTrace, refOutcome, true_and]
      cases hlb : st.lastBound with
      | none =>
          cases hf : st.initFlag with
          | uninit => rfl
          | bound =>
              have hsome : st.lastBound.isSome = true := hiff.mp hf
              rw [hlb] at hsome; cases hsome
          | skippedByBreak => exact absurd hf hnoskip
      | some v =>
          have hb : st.initFlag = .bound := hiff.mpr (by rw [hlb]; rfl)
          have hslot := heq hb
          rw [hlb] at hslot; cases hslot
          exact ⟨hb, rfl⟩
  | .breakSkipsBind :: _, _, _, _, _ => by
      simp [runTrace, execStep, refOutcome]
  | .bindReadByBreak v :: _, _, _, _, _ => by
      simp [runTrace, execStep, refOutcome]
  | .bindContinue v :: rest, _, _, _, _ => by
      simp only [runTrace, execStep, refOutcome]
      exact runTrace_refOutcome_correspondence rest _
        (by simp) (fun _ => rfl) (by intro h; cases h)

theorem exit_skippedBreak_iff_trace :
    ∀ (trace : List IterStep) (st : LoopState),
      (runTrace st trace).2 = .skippedBreak ↔ traceHasSkippingBreak trace = true
  | [], _ => by simp [runTrace, traceHasSkippingBreak]
  | .breakSkipsBind :: _, _ => by simp [runTrace, execStep, traceHasSkippingBreak]
  | .bindReadByBreak _ :: _, _ => by simp [runTrace, execStep, traceHasSkippingBreak]
  | .bindContinue _ :: rest, _ => by
      simp only [runTrace, execStep, traceHasSkippingBreak]
      exact exit_skippedBreak_iff_trace rest _

theorem refOutcome_some_of_nonempty_no_skip :
    ∀ (trace : List IterStep) (last : Option Val),
      trace ≠ [] → traceHasSkippingBreak trace = false → ∃ v, (refOutcome last trace).1 = some v
  | [], _, hne, _ => absurd rfl hne
  | .breakSkipsBind :: _, _, _, hnb => by simp [traceHasSkippingBreak] at hnb
  | .bindReadByBreak v :: _, _, _, _ => ⟨v, rfl⟩
  | .bindContinue v :: rest, _, _, hnb => by
      cases rest with
      | nil => exact ⟨v, rfl⟩
      | cons s rs =>
          simp only [refOutcome]
          exact refOutcome_some_of_nonempty_no_skip (s :: rs) (some v) (by simp) hnb

/-- Theorem 6 (Universal Single-Binding Soundness under Corrected Break Semantics):
    For every trace satisfying `StaticAnalysisSound ty trace` and `TraceValuesNonNull trace`,
    `wrapExposed ty (runTrace initLoopState trace).1` matches `refOutcome`, inhabits `ty`,
    and NEVER dereferences `uninitNull`. -/
theorem wrapExposed_type_and_memory_sound (ty : ExposedType) (trace : List IterStep)
    (hsa : StaticAnalysisSound ty trace) (hnn : TraceValuesNonNull trace) :
    Inhabits ty (wrapExposed ty (runTrace initLoopState trace).1) ∧
    wrapExposed ty (runTrace initLoopState trace).1 ≠ .nullDerefFault := by
  have hinv := runTrace_preserves_inv trace initLoopState initLoopState_inv hnn
  have hcorr := runTrace_refOutcome_correspondence trace initLoopState
    (by simp [initLoopState]) (by intro h; cases h) (by intro h; cases h)
  rcases hcorr with ⟨_, hst⟩
  by_cases hbrk : traceHasSkippingBreak trace = true
  · have hmb : ty.mayBrk = true := by
      cases h : ty.mayBrk with
      | true => rfl
      | false =>
          have hc := hsa.brk_guard h
          rw [hbrk] at hc; cases hc
    have hex : (runTrace initLoopState trace).2 = .skippedBreak :=
      (exit_skippedBreak_iff_trace trace initLoopState).mpr hbrk
    rw [hex] at hst
    have hw := wrapExposed_of_skipped ty hst hmb
    refine ⟨?_, ?_⟩
    · rw [hw]; exact hmb
    · rw [hw]; intro hc; cases hc
  · have hnb : traceHasSkippingBreak trace = false := by
      cases h : traceHasSkippingBreak trace <;> simp_all
    cases trace with
    | nil =>
        have hmz : ty.mayZero = true := by
          cases h : ty.mayZero with
          | true => rfl
          | false => exact absurd rfl (hsa.zero_guard h)
        have hw := wrapExposed_of_uninit ty (st := (runTrace initLoopState []).1) rfl hmz
        refine ⟨?_, ?_⟩
        · rw [hw]; exact hmz
        · rw [hw]; intro hc; cases hc
    | cons s rs =>
        obtain ⟨v, hv⟩ := refOutcome_some_of_nonempty_no_skip (s :: rs) none (by simp) hnb
        cases hex : (runTrace initLoopState (s :: rs)).2 with
        | skippedBreak =>
            have htb := (exit_skippedBreak_iff_trace (s :: rs) initLoopState).mp hex
            rw [hnb] at htb; cases htb
        | whileFalse =>
            rw [hex] at hst
            have hlb : initLoopState.lastBound = none := rfl
            rw [hlb, hv] at hst
            rcases hst with ⟨hfl, hsl⟩
            have hvnn : NonNull v := by rw [← hsl]; exact hinv.bound_nonNull hfl
            have hw := wrapExposed_of_bound ty hfl hsl hvnn
            refine ⟨?_, ?_⟩
            · rw [hw]; exact hvnn
            · rw [hw]; intro hc; cases hc
        | depBreak =>
            rw [hex] at hst
            rcases hst with ⟨w, _, hfl, hsl⟩
            have hwnn : NonNull w := by rw [← hsl]; exact hinv.bound_nonNull hfl
            have hw := wrapExposed_of_bound ty hfl hsl hwnn
            refine ⟨?_, ?_⟩
            · rw [hw]; exact hwnn
            · rw [hw]; intro hc; cases hc


/-! ## Section 7: Concrete Positive Witnesses & Negative-Control Counterexamples (L11 & S79) -/

/-- Helper extracting an `Int` from `VarEnv`. -/
def envInt (env : VarEnv) (x : VarName) : Int :=
  match env x with
  | some (.int n) => n
  | _             => 0

/-- Program 1 (Exact L11 Audit Counterexample):
      `r = loop t { initial .o = 1; while t < m; .k = t + 7; if t == n { break; }; o' = o + 1; };`
    Notice `.k = t + 7` is written BEFORE `if t == n { break; };`, yet the `break` condition
    reads `[]` (no step-local bindings — only `t` and `n`). -/
def progL11Step (t n : Int) : List StepItem :=
  [ .bind ⟨"k", [], fun _ => .int (t + 7)⟩,
    .guard ⟨[], fun _ => t == n⟩ ]

theorem progL11Step_wf (t n : Int) : StepWellFormed (progL11Step t n) := by
  simp [StepWellFormed, StepWellFormedFrom, progL11Step, ReadsOnlyVal, ReadsOnly, NonNull]

/-- Positive Witness 1 (L11 Counterexample — Unrelated Binding BEFORE `break` Yields `#skippedByBreak`):
    - Static analysis marks `staticMaySkip (progL11Step 0 0) "k" = true` (`int | #skippedByBreak`).
    - On iter-0 break (`n = 0`): BOTH lowered IR and design spec yield `#skippedByBreak` (NOT `.ok 7`).
    - On iter-2 break (`n = 2`, after iters 0 and 1 bound `k = 7, 8`): BOTH lowered IR and design
      spec yield `#skippedByBreak` (never leaking stale `8` or pre-break `9`).
    - When `break` never fires (`n = 99`, 3 iters): BOTH yield `.ok (.int 9)`.
    - After 0 iterations (`[]`): BOTH yield `#outOfBounds`. -/
theorem witness_l11_unrelated_bind_before_break_is_skipped :
    let ty := staticExposedType true (progL11Step 0 0) "k"
    let traceIter0 := [progL11Step 0 0]
    let traceIter2 := [progL11Step 0 2, progL11Step 1 2, progL11Step 2 2]
    let traceNoBrk := [progL11Step 0 99, progL11Step 1 99, progL11Step 2 99]
    ty = ⟨true, true⟩ ∧
    wrapExposed ty ((runLoweredTrace initMultiState traceIter0).1 "k") = .skippedByBreak ∧
    runDesignSpec emptyEnv false traceIter0 "k" = .skippedByBreak ∧
    wrapExposed ty ((runLoweredTrace initMultiState traceIter2).1 "k") = .skippedByBreak ∧
    runDesignSpec emptyEnv false traceIter2 "k" = .skippedByBreak ∧
    wrapExposed ty ((runLoweredTrace initMultiState traceNoBrk).1 "k") = .ok (.int 9) ∧
    runDesignSpec emptyEnv false traceNoBrk "k" = .ok (.int 9) ∧
    wrapExposed ty ((runLoweredTrace initMultiState []).1 "k") = .outOfBounds ∧
    runDesignSpec emptyEnv false [] "k" = .outOfBounds := by
  decide

/-- Program 2 (Exact S79 Direct Break-Read Example):
      `r = loop t { initial .o = 1; while t < 5; .k = t + 7; if k == n { break; }; o' = o + 1; };`
    Here `if k == n` directly reads `["k"]`, so `"k"` is NEVER skipped by the break. -/
def progS79DirectStep (t n : Int) : List StepItem :=
  [ .bind ⟨"k", [], fun _ => .int (t + 7)⟩,
    .guard ⟨["k"], fun env => env "k" == some (.int n)⟩ ]

theorem progS79DirectStep_wf (t n : Int) : StepWellFormed (progS79DirectStep t n) := by
  simp [StepWellFormed, StepWellFormedFrom, progS79DirectStep, ReadsOnlyVal, ReadsOnly, NonNull]
  intro e1 e2 h
  simp [h]

/-- Positive Witness 2 (S79 Direct Break-Read — Plain `T` and Exact Breaking-Step Value):
    - `staticMaySkip` is `false` -> when `mayZero = false`, `ty = ⟨false, false⟩` (plain `int`,
      NO `#skippedByBreak` and NO hidden flag!).
    - Breaking at iter 2 (`n = 9`): BOTH lowered IR and design spec return `.ok (.int 9)`
      (the breaking step's value, NOT stale `8`, NOT `#skippedByBreak`).
    - Breaking immediately at iter 0 (`n = 7`): BOTH return `.ok (.int 7)` (NOT `0`/`nullDerefFault`). -/
theorem witness_s79_direct_break_read_exposes_breaking_step :
    let ty := staticExposedType false (progS79DirectStep 0 9) "k"
    let trace2 := [progS79DirectStep 0 9, progS79DirectStep 1 9, progS79DirectStep 2 9]
    let trace0 := [progS79DirectStep 0 7]
    ty = ⟨false, false⟩ ∧
    wrapExposed ty ((runLoweredTrace initMultiState trace2).1 "k") = .ok (.int 9) ∧
    runDesignSpec emptyEnv false trace2 "k" = .ok (.int 9) ∧
    wrapExposed ty ((runLoweredTrace initMultiState trace0).1 "k") = .ok (.int 7) ∧
    runDesignSpec emptyEnv false trace0 "k" = .ok (.int 7) := by
  decide

/-- Program 3 (S79 Transitive Break-Read + Mixed Unrelated Before & After Bindings):
      `.u = t + 100;`               -- unrelated binding BEFORE `break` -> MUST skip!
      `.k = t + 7;`                 -- transitively read by `break` via `q` -> MUST expose!
      `q  = k * 2;`                 -- helper in transitive decision closure of `break`
      `if q == n { break; };`       -- reads `["q"]`, transitive closure = `{"q", "k"}`
      `.c = t + 200;`               -- unrelated binding AFTER `break` -> MUST skip! -/
def progS79MixedStep (t n : Int) : List StepItem :=
  [ .bind ⟨"u", [], fun _ => .int (t + 100)⟩,
    .bind ⟨"k", [], fun _ => .int (t + 7)⟩,
    .bind ⟨"q", ["k"], fun env => .int (envInt env "k" * 2)⟩,
    .guard ⟨["q"], fun env => env "q" == some (.int n)⟩,
    .bind ⟨"c", [], fun _ => .int (t + 200)⟩ ]

theorem progS79MixedStep_wf (t n : Int) : StepWellFormed (progS79MixedStep t n) := by
  simp [StepWellFormed, StepWellFormedFrom, progS79MixedStep, ReadsOnlyVal, ReadsOnly, NonNull]
  exact ⟨fun e1 e2 h => by simp [envInt, h], fun e1 e2 h => by simp [h]⟩

/-- Positive Witness 3 (Transitive Closure & Mixed Before/Required/After Bindings):
    - `staticMaySkip` is `true` for `"u"` (before break, outside closure), `false` for `"k"`
      (transitively read via `"q"`), and `true` for `"c"` (after break).
    - On breaking at iter 2 (`n = 18`, after iters 0 and 1 bound `u, k, q, c`):
      `"u"` yields `#skippedByBreak`, `"k"` yields `.ok (.int 9)`, `"c"` yields `#skippedByBreak`! -/
theorem witness_s79_transitive_and_mixed_before_after :
    let tyU := staticExposedType false (progS79MixedStep 0 18) "u"
    let tyK := staticExposedType false (progS79MixedStep 0 18) "k"
    let tyC := staticExposedType false (progS79MixedStep 0 18) "c"
    let trace := [progS79MixedStep 0 18, progS79MixedStep 1 18, progS79MixedStep 2 18]
    let msF := (runLoweredTrace initMultiState trace).1
    tyU = ⟨false, true⟩ ∧ tyK = ⟨false, false⟩ ∧ tyC = ⟨false, true⟩ ∧
    wrapExposed tyU (msF "u") = .skippedByBreak ∧
    runDesignSpec emptyEnv false trace "u" = .skippedByBreak ∧
    wrapExposed tyK (msF "k") = .ok (.int 9) ∧
    runDesignSpec emptyEnv false trace "k" = .ok (.int 9) ∧
    wrapExposed tyC (msF "c") = .skippedByBreak ∧
    runDesignSpec emptyEnv false trace "c" = .skippedByBreak := by
  decide

/-- Program 4 (Two Breaks: Earlier Unrelated Break + Later Dependent Break):
      `if t == b0 { break; };`
      `.k = t + 7;`
      `if k == b1 { break; };` -/
def progTwoBreaksStep (t b0 b1 : Int) : List StepItem :=
  [ .guard ⟨[], fun _ => t == b0⟩,
    .bind ⟨"k", [], fun _ => .int (t + 7)⟩,
    .guard ⟨["k"], fun env => env "k" == some (.int b1)⟩ ]

/-- Positive Witness 4 (Earlier Unrelated Break + Later Dependent Break):
    - `staticMaySkip "k" = true` because guard 0 can skip `"k"`.
    - When guard 0 fires (`b0 = 0`): `"k"` yields `#skippedByBreak`.
    - When guard 0 does not fire (`b0 = 99`) and guard 1 fires at iter 1 (`b1 = 8`): `"k"` yields `.ok (.int 8)`. -/
theorem witness_two_breaks_earlier_skips_later_exposes :
    let ty := staticExposedType false (progTwoBreaksStep 0 0 8) "k"
    let trSkip := [progTwoBreaksStep 0 0 8]
    let trDep  := [progTwoBreaksStep 0 99 8, progTwoBreaksStep 1 99 8]
    ty = ⟨false, true⟩ ∧
    wrapExposed ty ((runLoweredTrace initMultiState trSkip).1 "k") = .skippedByBreak ∧
    runDesignSpec emptyEnv false trSkip "k" = .skippedByBreak ∧
    wrapExposed ty ((runLoweredTrace initMultiState trDep).1 "k") = .ok (.int 8) ∧
    runDesignSpec emptyEnv false trDep "k" = .ok (.int 8) := by
  decide

/-- Program 5 (Two Dependent Checkpoints, Levels 1 and 2 — Design §4.3):
      `.a = t + 1;`
      `if a == n1 { break; };`   -- Checkpoint 1: `U_1 = {a}`
      `.b = a + 10;`
      `if b == n2 { break; };`   -- Checkpoint 2: `U_2 = {a, b}`
      `.na = b * 2;`             -- Outside `U_2` -/
def progTwoLevelsStep (t n1 n2 : Int) : List StepItem :=
  [ .bind ⟨"a", [], fun _ => .int (t + 1)⟩,
    .guard ⟨["a"], fun env => env "a" == some (.int n1)⟩,
    .bind ⟨"b", ["a"], fun env => .int (envInt env "a" + 10)⟩,
    .guard ⟨["b"], fun env => env "b" == some (.int n2)⟩,
    .bind ⟨"na", ["b"], fun env => .int (envInt env "b" * 2)⟩ ]

/-- Positive Witness 5 (Two-Level Checkpoints):
    - `"a" ∈ U_1 ⊆ U_2` -> `staticMaySkip "a" = false` (plain `int`).
    - `"b" ∉ U_1, "b" ∈ U_2` -> `staticMaySkip "b" = true`; skipped when CP1 fires, exposed when CP2 fires.
    - `"na" ∉ U_2` -> `staticMaySkip "na" = true`; skipped when either checkpoint fires. -/
theorem witness_two_level_checkpoints :
    let tyA  := staticExposedType false (progTwoLevelsStep 0 2 13) "a"
    let tyB  := staticExposedType false (progTwoLevelsStep 0 2 13) "b"
    let tyNa := staticExposedType false (progTwoLevelsStep 0 2 13) "na"
    let trCP1 := [progTwoLevelsStep 0 2 99, progTwoLevelsStep 1 2 99]
    let trCP2 := [progTwoLevelsStep 0 99 13, progTwoLevelsStep 1 99 13, progTwoLevelsStep 2 99 13]
    tyA = ⟨false, false⟩ ∧ tyB = ⟨false, true⟩ ∧ tyNa = ⟨false, true⟩ ∧
    wrapExposed tyA  ((runLoweredTrace initMultiState trCP1).1 "a")  = .ok (.int 2) ∧
    wrapExposed tyB  ((runLoweredTrace initMultiState trCP1).1 "b")  = .skippedByBreak ∧
    wrapExposed tyNa ((runLoweredTrace initMultiState trCP1).1 "na") = .skippedByBreak ∧
    wrapExposed tyA  ((runLoweredTrace initMultiState trCP2).1 "a")  = .ok (.int 3) ∧
    wrapExposed tyB  ((runLoweredTrace initMultiState trCP2).1 "b")  = .ok (.int 13) ∧
    wrapExposed tyNa ((runLoweredTrace initMultiState trCP2).1 "na") = .skippedByBreak := by
  decide

/-- Buggy statement-order trampoline (the exact L11 defect in `5601e0d5` and `02b93f240`):
    marks ONLY bindings textually AFTER the firing `break` as `skippedByBreak`, wrongly
    keeping unrelated bindings written BEFORE the `break`. -/
def buggySkipOnlyAfter (ms : MultiState) : List StepItem → MultiState
  | []               => ms
  | .bind b :: rest  =>
      buggySkipOnlyAfter (setMulti ms b.name { ms b.name with initFlag := .skippedByBreak }) rest
  | .guard _ :: rest =>
      buggySkipOnlyAfter ms rest

def buggyExecSkipOnlyAfter (ms : MultiState) (env : VarEnv) : List StepItem → MultiState
  | [] => ms
  | .bind b :: rest =>
      let v := b.eval env
      let st' : LoopState :=
        { slot := v, initFlag := .bound, completed := (ms b.name).completed + 1, lastBound := some v }
      buggyExecSkipOnlyAfter (setMulti ms b.name st') (updateEnv env b.name v) rest
  | .guard g :: rest =>
      if g.cond env then buggySkipOnlyAfter ms rest else buggyExecSkipOnlyAfter ms env rest

/-- Negative Control 1 (Exact L11 Bug — Statement-Order Skip-Only-After Violates Design Spec):
    On `.k = t + 7; if t == 0 { break; };`, the buggy statement-order model wrongly returns
    `.ok (.int 7)` instead of `.skippedByBreak`, contradicting both design §4.3 and `runDesignSpec`. -/
theorem neg_l11_buggy_skip_only_after_keeps_unrelated_pre_break :
    let step := progL11Step 0 0
    let buggyMs := buggyExecSkipOnlyAfter initMultiState emptyEnv step
    wrapExposed ⟨true, true⟩ (buggyMs "k") = .ok (.int 7) ∧
    wrapExposed ⟨true, true⟩ (buggyMs "k") ≠ runDesignSpec emptyEnv false [step] "k" := by
  decide

/-- Negative Control 2 (Exact S79 Bug in `e05f15d8` — Naive Skip-All Trampoline Breaks `k == n`):
    A buggy break trampoline that marks ALL step bindings as `skippedByBreak` (ignoring `cumU`)
    wrongly returns `#skippedByBreak` on `.k = t + 7; if k == 9 { break; };` instead of `.ok (.int 9)`. -/
theorem neg_s79_buggy_skip_all_hides_break_read_var :
    let trace := [progS79DirectStep 0 9, progS79DirectStep 1 9, progS79DirectStep 2 9]
    let msGood := (runLoweredTrace initMultiState trace).1
    let msBuggy := applyBreakTrampoline msGood ["k"] []
    wrapExposed ⟨true, true⟩ (msBuggy "k") = .skippedByBreak ∧
    wrapExposed ⟨true, true⟩ (msBuggy "k") ≠ runDesignSpec emptyEnv false trace "k" := by
  decide

/-- Negative Control 3 (Buggy Pre-Step Header Carryover on Break-Read — Stale Value / Null Deref):
    Routing a firing `break` directly from pre-step loop-header registers (`hdr_vs`) instead of
    the breaking step's evaluated closure wrongly yields:
    - `nullDerefFault` on iter-0 break (`k == 7`, reading `uninitNull`), and
    - stale `.ok (.int 8)` from iter 1 instead of `.ok (.int 9)` on iter-2 break (`k == 9`). -/
theorem neg_s79_buggy_pre_step_header_carryover :
    let hdrIter0 := initMultiState "k"
    let hdrIter2 := (runLoweredTrace initMultiState
      [progS79DirectStep 0 9, progS79DirectStep 1 9]).1 "k"
    wrapExposed ⟨false, false⟩ hdrIter0 = .nullDerefFault ∧
    wrapExposed ⟨false, false⟩ hdrIter2 = .ok (.int 8) ∧
    wrapExposed ⟨false, false⟩ hdrIter2 ≠
      runDesignSpec emptyEnv false
        [progS79DirectStep 0 9, progS79DirectStep 1 9, progS79DirectStep 2 9] "k" := by
  decide

/-- Negative Control 4 (Missing `mayZero` Guard -> Null-Pointer Dereference):
    Omitting both guards on a 0-iteration loop dereferences `uninitNull` -> `nullDerefFault`. -/
theorem neg_unguarded_zero_iter_null_deref :
    wrapExposed ⟨false, false⟩ ((runLoweredTrace initMultiState []).1 "k") = .nullDerefFault := by
  decide

/-- Negative Control 5 (Missing `mayBrk` Guard on Iter-0 Unrelated Break -> Fault / Wrong Atom):
    - With `⟨false, false⟩`, iter-0 unrelated break faults with `nullDerefFault` when slot wasn't written
      (single-binding `breakSkipsBind`).
    - With `⟨true, false⟩`, iter-0 unrelated break misreports `.outOfBounds` instead of `.skippedByBreak`. -/
theorem neg_missing_mayBrk_fault_and_wrong_atom :
    wrapExposed ⟨false, false⟩ (runTrace initLoopState [.breakSkipsBind]).1 = .nullDerefFault ∧
    wrapExposed ⟨true, false⟩ (runTrace initLoopState [.breakSkipsBind]).1 = .outOfBounds ∧
    wrapExposed ⟨true, false⟩ (runTrace initLoopState [.breakSkipsBind]).1 ≠ .skippedByBreak := by
  decide

/-- Negative Control 6 (Missing `mayZero` When `mayBrk = true` -> Wrong Failure Atom):
    With `mayZero = false, mayBrk = true`, a 0-iteration loop misreports `.skippedByBreak`. -/
theorem neg_missing_mayZero_reports_wrong_atom :
    wrapExposed ⟨false, true⟩ ((runLoweredTrace initMultiState []).1 "k") = .skippedByBreak ∧
    wrapExposed ⟨false, true⟩ ((runLoweredTrace initMultiState []).1 "k") ≠ .outOfBounds := by
  decide

/-- Negative Control 7 (Forged `initFlag = .bound` & Stale Iter-0 Value Override on Break):
    (a) Initializing `initFlag := .bound` causes `nullDerefFault` on 0 iterations even with full guards.
    (b) `breakSkipsBind` on iter 1 after iter 0 bound `.ptr 7` transitions `initFlag` to
        `.skippedByBreak`, returning `.skippedByBreak` rather than stale `.ptr 7`. -/
theorem neg_forged_init_and_stale_override :
    let badInit : LoopState := { initLoopState with initFlag := .bound }
    wrapExposed ⟨true, true⟩ (runTrace badInit []).1 = .nullDerefFault ∧
    wrapExposed ⟨true, true⟩
      (runTrace initLoopState [.bindContinue (.ptr 7), .breakSkipsBind]).1 = .skippedByBreak := by
  decide

end ZedVerify.ClaudeS79LoopExposedStepBindingSound
