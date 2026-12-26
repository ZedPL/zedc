/-
  Wave 58 — CLAUDE Y3/Y5 Typed `GuardFactTable` & `BceFactTable` Scope-Stack Soundness
  (`verify/lean/Stage1TypedGuardBceTablesSound.lean`).
  Zero-trust Lean 4.36 formalization (pure Lean 4 core + Init, zero external imports):
    1. Container targets (`xs`, `s.xs`), runtime values, bounds-checked read/update (`.set`),
       and length-shrinking `pop`.
    2. Separate typed lexical scope stacks (`ScopeStack α`) for Y3 `GuardFactTable` and
       Y5 `BceFactTable` in `Stage1Env`, structurally disjoint from `userVars`.
    3. Exact push/pop restoration on branch exit (single and nested), depth tracking,
       outer-scope visibility, and zero post-exit branch leakage.
    4. Zero key-namespace collision between `userVars`, `GuardFactTable`, and `BceFactTable`,
       contrasted with a legacy flat string-keyed table collision counterexample.
    5. Guard extraction (`i < xs.len`, `i <= xs.len - 1`, `s.xs.len`, `0 <= i`, `x != 0`, `&&`),
       BCE soundness for reads and `.set`, length-invariance of `.set`, and invalidation on
       shadowing / `pop`, plus seven constructive negative-control counterexamples.
-/

namespace ZedVerify.Stage1TypedGuardBceTablesSound

/-! ## 1. Identifiers, Container References, Runtime Values, and State -/

abbrev VarName := String
abbrev FieldName := String

inductive ContainerRef where
  | var (xs : VarName)
  | field (recVar : VarName) (fieldName : FieldName)
  deriving DecidableEq, Repr

def ContainerRef.rootVar : ContainerRef → VarName
  | .var xs => xs | .field s _ => s

inductive TyTag where | tInt | tArr | tRec deriving DecidableEq, Repr

inductive Val where
  | vInt (n : Int)
  | vArr (elems : List Int)
  | vRec (fields : List (FieldName × List Int))
  deriving DecidableEq, Repr

def lookupField (f : FieldName) : List (FieldName × List Int) → Option (List Int)
  | [] => none
  | (k, a) :: rest => if k = f then some a else lookupField f rest

def updateField (f : FieldName) (a' : List Int) :
    List (FieldName × List Int) → Option (List (FieldName × List Int))
  | [] => none
  | (k, a) :: rest =>
      if k = f then some ((k, a') :: rest)
      else (updateField f a' rest).map ((k, a) :: ·)

abbrev RuntimeState := VarName → Option Val
def RuntimeState.empty : RuntimeState := fun _ => none
def RuntimeState.bind (st : RuntimeState) (x : VarName) (v : Val) : RuntimeState :=
  fun y => if y = x then some v else st y

def evalInt (st : RuntimeState) (x : VarName) : Option Int :=
  match st x with | some (.vInt n) => some n | _ => none

def evalArr (st : RuntimeState) : ContainerRef → Option (List Int)
  | .var xs => match st xs with | some (.vArr a) => some a | _ => none
  | .field s f => match st s with | some (.vRec fs) => lookupField f fs | _ => none

def evalLen (st : RuntimeState) (c : ContainerRef) : Option Nat :=
  (evalArr st c).map List.length

def execArrGet (st : RuntimeState) (c : ContainerRef) (idx : Int) : Option Int :=
  match evalArr st c with
  | some a => if 0 ≤ idx ∧ idx.toNat < a.length then a[idx.toNat]? else none
  | none => none

/-- Bounds-checked `.set` (`xs.set(i, v)` or `s.xs.set(i, v)`): preserves length. -/
def execArrSet (st : RuntimeState) (c : ContainerRef) (idx : Int) (v : Int) :
    Option RuntimeState :=
  match c with
  | .var xs =>
      match st xs with
      | some (.vArr a) =>
          if 0 ≤ idx ∧ idx.toNat < a.length then some (st.bind xs (.vArr (a.set idx.toNat v)))
          else none
      | _ => none
  | .field s f =>
      match st s with
      | some (.vRec fs) =>
          match lookupField f fs with
          | some a =>
              if 0 ≤ idx ∧ idx.toNat < a.length then
                (updateField f (a.set idx.toNat v) fs).map (fun fs' => st.bind s (.vRec fs'))
              else none
          | none => none
      | _ => none

/-- Length-shrinking `.pop()` on `xs` or `s.xs`. -/
def execArrPop (st : RuntimeState) (c : ContainerRef) : Option RuntimeState :=
  match c with
  | .var xs => match st xs with | some (.vArr (_ :: rest)) => some (st.bind xs (.vArr rest)) | _ => none
  | .field s f =>
      match st s with
      | some (.vRec fs) =>
          match lookupField f fs with
          | some (_ :: rest) => (updateField f rest fs).map (fun fs' => st.bind s (.vRec fs'))
          | _ => none
      | _ => none

/-! ## 2. Typed Y3 `GuardFact`, Y5 `BceFact`, and `GuardCond` Semantics -/

inductive GuardFact where
  | nonNeg (x : VarName)
  | nonZero (x : VarName)
  | lowerBound (x : VarName) (lo : Int)
  | upperBound (x : VarName) (hi : Int)
  deriving DecidableEq, Repr

inductive BceFact where
  | ltLen (idx : VarName) (arr : ContainerRef)
  | leLenSubOne (idx : VarName) (arr : ContainerRef)
  | nonNegIdx (idx : VarName)
  deriving DecidableEq, Repr

def GuardFact.mentionsVar (x : VarName) : GuardFact → Bool
  | .nonNeg v | .nonZero v | .lowerBound v _ | .upperBound v _ => v == x

def BceFact.mentionsVar (x : VarName) : BceFact → Bool
  | .ltLen i c | .leLenSubOne i c => i == x || c.rootVar == x
  | .nonNegIdx i => i == x

def BceFact.mentionsContainer (c : ContainerRef) : BceFact → Bool
  | .ltLen _ c' | .leLenSubOne _ c' => c' == c
  | .nonNegIdx _ => false

def GuardFact.holds (st : RuntimeState) : GuardFact → Prop
  | .nonNeg x => ∃ z, evalInt st x = some z ∧ 0 ≤ z
  | .nonZero x => ∃ z, evalInt st x = some z ∧ z ≠ 0
  | .lowerBound x lo => ∃ z, evalInt st x = some z ∧ lo ≤ z
  | .upperBound x hi => ∃ z, evalInt st x = some z ∧ z ≤ hi

def BceFact.holds (st : RuntimeState) : BceFact → Prop
  | .ltLen i c => ∃ z len, evalInt st i = some z ∧ evalLen st c = some len ∧ z < (len : Int)
  | .leLenSubOne i c =>
      ∃ z len, evalInt st i = some z ∧ evalLen st c = some len ∧ z ≤ (len : Int) - 1
  | .nonNegIdx i => ∃ z, evalInt st i = some z ∧ 0 ≤ z

inductive GuardCond where
  | idxLtLen (idx : VarName) (arr : ContainerRef)
  | idxLeLenSubOne (idx : VarName) (arr : ContainerRef)
  | varNonNeg (x : VarName)
  | varNonZero (x : VarName)
  | andCond (lhs rhs : GuardCond)
  deriving DecidableEq, Repr

def GuardCond.holds (st : RuntimeState) : GuardCond → Prop
  | .idxLtLen i c => ∃ z len, evalInt st i = some z ∧ evalLen st c = some len ∧ z < (len : Int)
  | .idxLeLenSubOne i c =>
      ∃ z len, evalInt st i = some z ∧ evalLen st c = some len ∧ z ≤ (len : Int) - 1
  | .varNonNeg x => ∃ z, evalInt st x = some z ∧ 0 ≤ z
  | .varNonZero x => ∃ z, evalInt st x = some z ∧ z ≠ 0
  | .andCond a b => GuardCond.holds st a ∧ GuardCond.holds st b

/-! ## 3. Typed Lexical Scope Stack (`ScopeStack α`) and `Stage1Env` -/

structure ScopeStack (α : Type) where
  frames : List (List α)
  deriving DecidableEq, Repr

namespace ScopeStack
def empty {α : Type} : ScopeStack α := ⟨[]⟩
def depth {α : Type} (s : ScopeStack α) : Nat := s.frames.length
def pushScope {α : Type} (s : ScopeStack α) : ScopeStack α := ⟨[] :: s.frames⟩
def popScope {α : Type} (s : ScopeStack α) : ScopeStack α :=
  match s.frames with | [] => ⟨[]⟩ | _ :: rest => ⟨rest⟩
def record {α : Type} (s : ScopeStack α) (f : α) : ScopeStack α :=
  match s.frames with | [] => ⟨[[f]]⟩ | top :: rest => ⟨(f :: top) :: rest⟩
def recordMany {α : Type} (s : ScopeStack α) : List α → ScopeStack α
  | [] => s | f :: fs => recordMany (record s f) fs
def contains {α : Type} [DecidableEq α] (s : ScopeStack α) (f : α) : Bool :=
  s.frames.any (fun fr => fr.any (fun g => g == f))
def filterFacts {α : Type} (keep : α → Bool) (s : ScopeStack α) : ScopeStack α :=
  ⟨s.frames.map (fun fr => fr.filter keep)⟩
def sound {α : Type} (P : α → Prop) (s : ScopeStack α) : Prop :=
  ∀ fr ∈ s.frames, ∀ f ∈ fr, P f
end ScopeStack

abbrev GuardFactTable := ScopeStack GuardFact
abbrev BceFactTable := ScopeStack BceFact

/-- Stage 1 environment with strictly disjoint typed namespaces (`userVars`, Y3 `guardFacts`,
    Y5 `bceFacts`). -/
structure Stage1Env where
  userVars : VarName → Option TyTag
  guardFacts : GuardFactTable
  bceFacts : BceFactTable

namespace Stage1Env
def empty : Stage1Env := ⟨fun _ => none, ScopeStack.empty, ScopeStack.empty⟩
def pushScope (env : Stage1Env) : Stage1Env :=
  { env with guardFacts := env.guardFacts.pushScope, bceFacts := env.bceFacts.pushScope }
def popScope (env : Stage1Env) : Stage1Env :=
  { env with guardFacts := env.guardFacts.popScope, bceFacts := env.bceFacts.popScope }
def recordGuard (env : Stage1Env) (f : GuardFact) : Stage1Env :=
  { env with guardFacts := env.guardFacts.record f }
def recordBce (env : Stage1Env) (f : BceFact) : Stage1Env :=
  { env with bceFacts := env.bceFacts.record f }

def applyGuardCond (env : Stage1Env) : GuardCond → Stage1Env
  | .idxLtLen i c => env.recordBce (.ltLen i c)
  | .idxLeLenSubOne i c => env.recordBce (.leLenSubOne i c)
  | .varNonNeg x => (env.recordGuard (.nonNeg x)).recordBce (.nonNegIdx x)
  | .varNonZero x => env.recordGuard (.nonZero x)
  | .andCond a b => (env.applyGuardCond a).applyGuardCond b

def enterBranch (env : Stage1Env) (cond : GuardCond) : Stage1Env :=
  (env.pushScope).applyGuardCond cond
def exitBranch (env : Stage1Env) : Stage1Env := env.popScope

def bindUserVar (env : Stage1Env) (x : VarName) (ty : TyTag) : Stage1Env :=
  { userVars := fun y => if y = x then some ty else env.userVars y
  , guardFacts := env.guardFacts.filterFacts (fun f => !f.mentionsVar x)
  , bceFacts := env.bceFacts.filterFacts (fun f => !f.mentionsVar x) }

def invalidateContainer (env : Stage1Env) (c : ContainerRef) : Stage1Env :=
  { env with bceFacts := env.bceFacts.filterFacts (fun f => !f.mentionsContainer c) }

def hasNonNeg (env : Stage1Env) (i : VarName) : Bool :=
  env.bceFacts.contains (.nonNegIdx i) || env.guardFacts.contains (.nonNeg i)
def hasUpperBound (env : Stage1Env) (i : VarName) (c : ContainerRef) : Bool :=
  env.bceFacts.contains (.ltLen i c) || env.bceFacts.contains (.leLenSubOne i c)
def canElideBounds (env : Stage1Env) (i : VarName) (c : ContainerRef) : Bool :=
  env.hasNonNeg i && env.hasUpperBound i c
end Stage1Env

def EnvSound (st : RuntimeState) (env : Stage1Env) : Prop :=
  ScopeStack.sound (GuardFact.holds st) env.guardFacts ∧
  ScopeStack.sound (BceFact.holds st) env.bceFacts

private theorem envSound_empty (st : RuntimeState) : EnvSound st Stage1Env.empty :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

/-! ## 4. Helper Lemmas on Record Fields and Scope-Stack Membership -/

private theorem lookupField_updateField_same
    (f : FieldName) (a' : List Int) (fs fs' : List (FieldName × List Int))
    (h : updateField f a' fs = some fs') : lookupField f fs' = some a' := by
  induction fs generalizing fs' with
  | nil => simp [updateField] at h
  | cons hd tl ih =>
      rcases hd with ⟨k, a⟩
      by_cases hkf : k = f
      · subst hkf; simp [updateField] at h; subst h; simp [lookupField]
      · simp [updateField, hkf] at h
        rcases h with ⟨tl', hup, rfl⟩
        simp [lookupField, hkf]; exact ih tl' hup

private theorem lookupField_updateField_other
    (f f' : FieldName) (a' : List Int) (fs fs' : List (FieldName × List Int))
    (hne : f' ≠ f) (h : updateField f a' fs = some fs') :
    lookupField f' fs' = lookupField f' fs := by
  induction fs generalizing fs' with
  | nil => simp [updateField] at h
  | cons hd tl ih =>
      rcases hd with ⟨k, a⟩
      by_cases hkf : k = f
      · subst hkf; simp [updateField] at h; subst h; simp [lookupField, hne.symm]
      · simp [updateField, hkf] at h
        rcases h with ⟨tl', hup, rfl⟩
        by_cases hkf' : k = f'
        · simp [lookupField, hkf']
        · simp [lookupField, hkf']; exact ih tl' hup

private theorem updateField_exists_of_lookupField
    (f : FieldName) (a a' : List Int) (fs : List (FieldName × List Int))
    (h : lookupField f fs = some a) : ∃ fs', updateField f a' fs = some fs' := by
  induction fs with
  | nil => simp [lookupField] at h
  | cons hd tl ih =>
      rcases hd with ⟨k, b⟩
      by_cases hkf : k = f
      · exact ⟨(k, a') :: tl, by simp [updateField, hkf]⟩
      · simp [lookupField, hkf] at h
        rcases ih h with ⟨tl', htl'⟩
        exact ⟨(k, b) :: tl', by simp [updateField, hkf, htl']⟩

private theorem contains_iff_exists {α : Type} [DecidableEq α] (s : ScopeStack α) (f : α) :
    s.contains f = true ↔ ∃ fr ∈ s.frames, f ∈ fr := by
  simp [ScopeStack.contains]

/-! ## 5. Scope-Stack Algebra & Sound Pop Restoration Theorems (Theorems 1–10) -/

/-- Theorem 1: Immediate push-then-pop is an exact identity on any typed `ScopeStack`. -/
theorem scopeStack_pop_push {α : Type} (s : ScopeStack α) : (s.pushScope).popScope = s := rfl

/-- Theorem 2: Recording a fact into a pushed scope and popping restores `s`. -/
theorem scopeStack_pop_record_push {α : Type} (s : ScopeStack α) (f : α) :
    ((s.pushScope).record f).popScope = s := rfl

/-- Theorem 3: Recording any list of facts into a pushed scope and popping restores `s`. -/
theorem scopeStack_pop_recordMany_push {α : Type} (s : ScopeStack α) (fs : List α) :
    ((s.pushScope).recordMany fs).popScope = s := by
  suffices h : ∀ (top xs : List α), (ScopeStack.recordMany ⟨top :: s.frames⟩ xs).popScope = s from h [] fs
  intro top xs; induction xs generalizing top with
  | nil => rfl | cons x rest ih => exact ih (x :: top)

/-- Theorem 4: Nested branch push/record/pop restores intermediate and root scopes. -/
theorem scopeStack_nested_pop_restore {α : Type} (s : ScopeStack α) (fs1 fs2 : List α) :
    let outer := (s.pushScope).recordMany fs1
    let inner := (outer.pushScope).recordMany fs2
    inner.popScope = outer ∧ inner.popScope.popScope = s := by
  constructor
  · exact scopeStack_pop_recordMany_push ((s.pushScope).recordMany fs1) fs2
  · rw [scopeStack_pop_recordMany_push]; exact scopeStack_pop_recordMany_push s fs1

/-- Theorem 5: `pushScope` increments depth by 1 and `popScope` restores the exact depth. -/
theorem scopeStack_depth_push_pop {α : Type} (s : ScopeStack α) :
    (s.pushScope).depth = s.depth + 1 ∧ ((s.pushScope).popScope).depth = s.depth := ⟨rfl, rfl⟩

/-- Theorem 6: `pushScope` preserves `ScopeStack.sound`. -/
theorem scopeStack_sound_push {α : Type} {P : α → Prop} {s : ScopeStack α}
    (hs : ScopeStack.sound P s) : ScopeStack.sound P s.pushScope := by
  intro fr hfr f hf; simp [ScopeStack.pushScope] at hfr
  rcases hfr with rfl | hmem
  · cases hf
  · exact hs fr hmem f hf

/-- Theorem 7: `popScope` preserves `ScopeStack.sound`. -/
theorem scopeStack_sound_pop {α : Type} {P : α → Prop} {s : ScopeStack α}
    (hs : ScopeStack.sound P s) : ScopeStack.sound P s.popScope := by
  cases h : s.frames with
  | nil => intro fr hfr; simp [ScopeStack.popScope, h] at hfr
  | cons top rest =>
      intro fr hfr f hf; simp [ScopeStack.popScope, h] at hfr
      exact hs fr (by simp [h, hfr]) f hf

/-- Theorem 8: Outer-scope facts remain visible after pushing a branch scope. -/
theorem scopeStack_contains_mono_push {α : Type} [DecidableEq α]
    (s : ScopeStack α) (f : α) (h : s.contains f = true) : (s.pushScope).contains f = true := by
  rw [contains_iff_exists] at h ⊢
  rcases h with ⟨fr, hfr, hf⟩; exact ⟨fr, List.mem_cons_of_mem [] hfr, hf⟩

/-- Theorem 9: Inner-scope facts recorded in a pushed branch never leak after `popScope`. -/
theorem scopeStack_no_leak_after_pop {α : Type} [DecidableEq α]
    (s : ScopeStack α) (fs : List α) (f : α) (hnot : s.contains f = false) :
    (((s.pushScope).recordMany fs).popScope).contains f = false := by
  rw [scopeStack_pop_recordMany_push]; exact hnot

/-- Theorem 10: Entering a guarded branch with any `GuardCond` and exiting restores `Stage1Env`. -/
theorem stage1_exitBranch_enterBranch_exact (env : Stage1Env) (cond : GuardCond) :
    (env.enterBranch cond).exitBranch = env := by
  have hpop : ∀ (c : GuardCond) (gtop : List GuardFact) (btop : List BceFact)
      (grest : List (List GuardFact)) (brest : List (List BceFact)),
      ∃ gtop' btop',
        (Stage1Env.mk env.userVars ⟨gtop :: grest⟩ ⟨btop :: brest⟩).applyGuardCond c =
          Stage1Env.mk env.userVars ⟨gtop' :: grest⟩ ⟨btop' :: brest⟩ := by
    intro c; induction c with
    | idxLtLen i arr => intro g b gr br; exact ⟨g, .ltLen i arr :: b, rfl⟩
    | idxLeLenSubOne i arr => intro g b gr br; exact ⟨g, .leLenSubOne i arr :: b, rfl⟩
    | varNonNeg x => intro g b gr br; exact ⟨.nonNeg x :: g, .nonNegIdx x :: b, rfl⟩
    | varNonZero x => intro g b gr br; exact ⟨.nonZero x :: g, b, rfl⟩
    | andCond a b iha ihb =>
        intro g bt gr br
        rcases iha g bt gr br with ⟨g1, b1, h1⟩
        rcases ihb g1 b1 gr br with ⟨g2, b2, h2⟩
        exact ⟨g2, b2, by simp only [Stage1Env.applyGuardCond]; rw [h1, h2]⟩
  rcases hpop cond [] [] env.guardFacts.frames env.bceFacts.frames with ⟨gtop', btop', heq⟩
  simp only [Stage1Env.enterBranch, Stage1Env.exitBranch, Stage1Env.pushScope, ScopeStack.pushScope]
  change (Stage1Env.applyGuardCond
    (Stage1Env.mk env.userVars ⟨[] :: env.guardFacts.frames⟩ ⟨[] :: env.bceFacts.frames⟩)
    cond).popScope = env
  rw [heq]; cases env; rfl

/-! ## 6. Zero Key-Namespace Collision Theorems (Theorems 11–16) -/

/-- Theorem 11: Recording a Y3 `GuardFact` never modifies `userVars` for any variable name. -/
theorem recordGuard_preserves_userVars (env : Stage1Env) (f : GuardFact) (x : VarName) :
    (env.recordGuard f).userVars x = env.userVars x := rfl

/-- Theorem 12: Recording a Y5 `BceFact` never modifies `userVars` for any variable name. -/
theorem recordBce_preserves_userVars (env : Stage1Env) (f : BceFact) (x : VarName) :
    (env.recordBce f).userVars x = env.userVars x := rfl

/-- Theorem 13: Entering any guarded branch never modifies `userVars` for any variable name. -/
theorem enterBranch_preserves_userVars (env : Stage1Env) (cond : GuardCond) (x : VarName) :
    (env.enterBranch cond).userVars x = env.userVars x := by
  have h : ∀ (e : Stage1Env) (c : GuardCond), (e.applyGuardCond c).userVars x = e.userVars x := by
    intro e c; induction c generalizing e with
    | idxLtLen _ _ | idxLeLenSubOne _ _ | varNonNeg _ | varNonZero _ => rfl
    | andCond a b iha ihb => simp only [Stage1Env.applyGuardCond]; rw [ihb, iha]
  exact h env.pushScope cond

/-- Theorem 14: Y3 `GuardFactTable` and Y5 `BceFactTable` are mutually non-interfering. -/
theorem guard_bce_tables_disjoint (env : Stage1Env) (gf : GuardFact) (bf : BceFact) :
    (env.recordGuard gf).bceFacts = env.bceFacts ∧
    (env.recordBce bf).guardFacts = env.guardFacts := ⟨rfl, rfl⟩

/-- Theorem 15: Adversarial user variable names (`"__guard_i"`, `"__bce_i_xs"`, `"s.xs.len"`)
    coexist with typed guard/BCE facts in `Stage1Env` with zero collision. -/
theorem stage1_zero_collision_adversarial_names :
    let e0 := ((Stage1Env.empty.bindUserVar "__guard_i" .tInt).bindUserVar
      "__bce_i_xs" .tArr).bindUserVar "s.xs.len" .tInt
    let e1 := e0.enterBranch (.andCond (.varNonNeg "i") (.idxLtLen "i" (.field "s" "xs")))
    e1.userVars "__guard_i" = some .tInt ∧
    e1.userVars "__bce_i_xs" = some .tArr ∧
    e1.userVars "s.xs.len" = some .tInt ∧
    e1.canElideBounds "i" (.field "s" "xs") = true ∧
    e1.exitBranch.userVars "__guard_i" = some .tInt ∧
    e1.exitBranch.canElideBounds "i" (.field "s" "xs") = false := by decide

/-- Theorem 16: Binding a user variable `x` never alters `userVars` for any `y ≠ x`. -/
theorem bindUserVar_preserves_other_userVar (env : Stage1Env) (x y : VarName) (ty : TyTag)
    (hne : y ≠ x) : (env.bindUserVar x ty).userVars y = env.userVars y := by
  simp [Stage1Env.bindUserVar, hne]

/-! ## 7. Guard Extraction & Bounds-Check Elimination Soundness (Theorems 17–24) -/

private theorem record_sound {α : Type} {P : α → Prop} {s : ScopeStack α} {f : α}
    (hs : ScopeStack.sound P s) (hf : P f) : ScopeStack.sound P (s.record f) := by
  cases h : s.frames with
  | nil =>
      intro fr hfr g hg; simp [ScopeStack.record, h] at hfr; subst hfr
      simp at hg; subst hg; exact hf
  | cons top rest =>
      intro fr hfr g hg; simp [ScopeStack.record, h] at hfr
      rcases hfr with rfl | hmem
      · simp at hg; rcases hg with rfl | hgin
        · exact hf
        · exact hs top (by simp [h]) g hgin
      · exact hs fr (by simp [h, hmem]) g hg

/-- Theorem 17: Extracting facts from any satisfied `GuardCond` preserves `EnvSound`. -/
theorem applyGuardCond_sound (st : RuntimeState) (env : Stage1Env) (cond : GuardCond)
    (hs : EnvSound st env) (hc : GuardCond.holds st cond) :
    EnvSound st (env.applyGuardCond cond) := by
  induction cond generalizing env with
  | idxLtLen _ _ | idxLeLenSubOne _ _ => exact ⟨hs.1, record_sound hs.2 hc⟩
  | varNonNeg _ => exact ⟨record_sound hs.1 hc, record_sound hs.2 hc⟩
  | varNonZero _ => exact ⟨record_sound hs.1 hc, hs.2⟩
  | andCond a b iha ihb => exact ihb (env.applyGuardCond a) (iha env hs hc.1) hc.2

/-- Theorem 18: Entering a guarded branch when `cond` holds preserves `EnvSound`. -/
theorem enterBranch_sound (st : RuntimeState) (env : Stage1Env) (cond : GuardCond)
    (hs : EnvSound st env) (hc : GuardCond.holds st cond) :
    EnvSound st (env.enterBranch cond) :=
  applyGuardCond_sound st env.pushScope cond
    ⟨scopeStack_sound_push hs.1, scopeStack_sound_push hs.2⟩ hc

/-- Theorem 19: `i <= c.len - 1` semantically entails `i < c.len` for `xs` and `s.xs`. -/
theorem leLenSubOne_implies_ltLen (st : RuntimeState) (i : VarName) (c : ContainerRef)
    (h : BceFact.holds st (.leLenSubOne i c)) : BceFact.holds st (.ltLen i c) := by
  rcases h with ⟨z, len, hzi, hlen, hle⟩; exact ⟨z, len, hzi, hlen, by omega⟩

/-- Theorem 20: Full BCE soundness — `canElideBounds i c = true` under `EnvSound` guarantees
    in-bounds indexing (`0 ≤ z ∧ z.toNat < a.length`) and non-trapping `execArrGet`. -/
theorem bce_elision_inBounds_and_get_succeeds
    (st : RuntimeState) (env : Stage1Env) (i : VarName) (c : ContainerRef)
    (hs : EnvSound st env) (helide : env.canElideBounds i c = true) :
    ∃ z a elem, evalInt st i = some z ∧ evalArr st c = some a ∧
      0 ≤ z ∧ z.toNat < a.length ∧ execArrGet st c z = some elem := by
  simp only [Stage1Env.canElideBounds, Bool.and_eq_true] at helide
  rcases helide with ⟨hnn, hub⟩
  have hz_nn : ∃ z, evalInt st i = some z ∧ 0 ≤ z := by
    simp only [Stage1Env.hasNonNeg, Bool.or_eq_true] at hnn
    rcases hnn with hbce | hgrd
    · rcases (contains_iff_exists _ _).mp hbce with ⟨fr, hfr, hm⟩; exact hs.2 fr hfr _ hm
    · rcases (contains_iff_exists _ _).mp hgrd with ⟨fr, hfr, hm⟩; exact hs.1 fr hfr _ hm
  have hz_lt : ∃ z len, evalInt st i = some z ∧ evalLen st c = some len ∧ z < (len : Int) := by
    simp only [Stage1Env.hasUpperBound, Bool.or_eq_true] at hub
    rcases hub with hlt | hle
    · rcases (contains_iff_exists _ _).mp hlt with ⟨fr, hfr, hm⟩; exact hs.2 fr hfr _ hm
    · rcases (contains_iff_exists _ _).mp hle with ⟨fr, hfr, hm⟩
      exact leLenSubOne_implies_ltLen st i c (hs.2 fr hfr _ hm)
  rcases hz_nn with ⟨z, hzi, h0z⟩
  rcases hz_lt with ⟨z', len, hzi', hlen, hlt⟩
  have hzz : z' = z := by rw [hzi] at hzi'; injection hzi' with h; exact h.symm
  subst z'
  simp only [evalLen] at hlen
  cases ha : evalArr st c with
  | none => simp [ha] at hlen
  | some a =>
      simp [ha] at hlen; subst hlen
      have hnat : z.toNat < a.length := by omega
      exact ⟨z, a, a[z.toNat], hzi, rfl, h0z, hnat, by simp [execArrGet, ha, h0z, hnat]⟩

/-- Theorem 21: `0 <= i && i <= s.xs.len - 1` soundly enables BCE on record-field `s.xs`. -/
theorem bce_field_leLenSubOne_branch_sound
    (st : RuntimeState) (env : Stage1Env) (i s : VarName) (f : FieldName)
    (hs : EnvSound st env) (hnn : GuardCond.holds st (.varNonNeg i))
    (hle : GuardCond.holds st (.idxLeLenSubOne i (.field s f))) :
    let env' := env.enterBranch (.andCond (.varNonNeg i) (.idxLeLenSubOne i (.field s f)))
    EnvSound st env' ∧ env'.canElideBounds i (.field s f) = true ∧
    ∃ z a elem, evalInt st i = some z ∧ evalArr st (.field s f) = some a ∧
      0 ≤ z ∧ z.toNat < a.length ∧ execArrGet st (.field s f) z = some elem := by
  have hs' := enterBranch_sound st env (.andCond (.varNonNeg i) (.idxLeLenSubOne i (.field s f)))
    hs ⟨hnn, hle⟩
  have helide :
      (env.enterBranch (.andCond (.varNonNeg i) (.idxLeLenSubOne i (.field s f)))).canElideBounds
        i (.field s f) = true := by
    simp [Stage1Env.enterBranch, Stage1Env.pushScope, Stage1Env.applyGuardCond,
      Stage1Env.recordGuard, Stage1Env.recordBce, Stage1Env.canElideBounds,
      Stage1Env.hasNonNeg, Stage1Env.hasUpperBound, ScopeStack.pushScope,
      ScopeStack.record, ScopeStack.contains]
  exact ⟨hs', helide, bce_elision_inBounds_and_get_succeeds st _ i (.field s f) hs' helide⟩

/-- Theorem 22: `.set` (`xs.set(i, v)` and `s.xs.set(i, v)`) preserves every integer
    variable and every container's length (`evalLen`). -/
theorem execArrSet_preserves_int_and_len
    (st st' : RuntimeState) (c : ContainerRef) (idx v : Int)
    (hset : execArrSet st c idx v = some st') :
    (∀ x, evalInt st' x = evalInt st x) ∧ (∀ c', evalLen st' c' = evalLen st c') := by
  cases c with
  | var xs =>
      simp only [execArrSet] at hset
      cases hxs : st xs with
      | none => simp [hxs] at hset
      | some val =>
          cases val with
          | vInt _ | vRec _ => simp [hxs] at hset
          | vArr a =>
              simp only [hxs] at hset; split at hset
              · injection hset with hst'; subst hst'; constructor
                · intro x; by_cases hx : x = xs
                  · subst hx; simp [evalInt, RuntimeState.bind, hxs]
                  · simp [evalInt, RuntimeState.bind, hx]
                · intro c'; cases c' with
                  | var xs' =>
                      by_cases hx : xs' = xs
                      · subst hx; simp [evalLen, evalArr, RuntimeState.bind, hxs]
                      · simp [evalLen, evalArr, RuntimeState.bind, hx]
                  | field s' f' =>
                      by_cases hx : s' = xs
                      · subst hx; simp [evalLen, evalArr, RuntimeState.bind, hxs]
                      · simp [evalLen, evalArr, RuntimeState.bind, hx]
              · simp at hset
  | field s f =>
      simp only [execArrSet] at hset
      cases hs : st s with
      | none => simp [hs] at hset
      | some val =>
          cases val with
          | vInt _ | vArr _ => simp [hs] at hset
          | vRec fs =>
              simp only [hs] at hset
              cases hlu : lookupField f fs with
              | none => simp [hlu] at hset
              | some a =>
                  simp only [hlu] at hset; split at hset
                  · simp only [Option.map_eq_some_iff] at hset
                    rcases hset with ⟨fs', hup, rfl⟩; constructor
                    · intro x; by_cases hx : x = s
                      · subst hx; simp [evalInt, RuntimeState.bind, hs]
                      · simp [evalInt, RuntimeState.bind, hx]
                    · intro c'; cases c' with
                      | var xs' =>
                          by_cases hx : xs' = s
                          · subst hx; simp [evalLen, evalArr, RuntimeState.bind, hs]
                          · simp [evalLen, evalArr, RuntimeState.bind, hx]
                      | field s' f' =>
                          by_cases hx : s' = s
                          · subst hx
                            by_cases hf' : f' = f
                            · subst hf'
                              have hsame := lookupField_updateField_same f' (a.set idx.toNat v) fs fs' hup
                              simp [evalLen, evalArr, RuntimeState.bind, hs, hlu, hsame]
                            · have hoth := lookupField_updateField_other f f' (a.set idx.toNat v) fs fs' hf' hup
                              simp [evalLen, evalArr, RuntimeState.bind, hs, hoth]
                          · simp [evalLen, evalArr, RuntimeState.bind, hx]
                  · simp at hset

/-- Theorem 23: `.set` (`xs.set(i, v)` or `s.xs.set(i, v)`) preserves `EnvSound` without
    needing to invalidate guard or BCE facts. -/
theorem execArrSet_preserves_envSound
    (st st' : RuntimeState) (env : Stage1Env) (c : ContainerRef) (idx v : Int)
    (hs : EnvSound st env) (hset : execArrSet st c idx v = some st') :
    EnvSound st' env := by
  rcases execArrSet_preserves_int_and_len st st' c idx v hset with ⟨hint, hlen⟩
  constructor
  · intro fr hfr gf hgf; have h := hs.1 fr hfr gf hgf
    cases gf <;> simpa [GuardFact.holds, hint] using h
  · intro fr hfr bf hbf; have h := hs.2 fr hfr bf hbf
    cases bf <;> simpa [BceFact.holds, hint, hlen] using h

/-- Theorem 24: Under `EnvSound` and `canElideBounds i c = true`, `.set` on `xs` or `s.xs`
    never traps and yields a post-state satisfying `EnvSound`. -/
theorem bce_set_succeeds_and_preserves_sound
    (st : RuntimeState) (env : Stage1Env) (i : VarName) (c : ContainerRef) (v : Int)
    (hs : EnvSound st env) (helide : env.canElideBounds i c = true) :
    ∃ z st', evalInt st i = some z ∧ execArrSet st c z v = some st' ∧ EnvSound st' env := by
  rcases bce_elision_inBounds_and_get_succeeds st env i c hs helide with
    ⟨z, a, _, hzi, ha, h0z, hnat, _⟩
  cases c with
  | var xs =>
      simp only [evalArr] at ha; cases hxs : st xs with
      | none => simp [hxs] at ha
      | some val => cases val with
        | vInt _ | vRec _ => simp [hxs] at ha
        | vArr a' =>
            simp [hxs] at ha; subst ha
            have hset : execArrSet st (.var xs) z v = some (st.bind xs (.vArr (a'.set z.toNat v))) := by
              simp [execArrSet, hxs, h0z, hnat]
            exact ⟨z, _, hzi, hset, execArrSet_preserves_envSound st _ env (.var xs) z v hs hset⟩
  | field s f =>
      simp only [evalArr] at ha; cases hst : st s with
      | none => simp [hst] at ha
      | some val => cases val with
        | vInt _ | vArr _ => simp [hst] at ha
        | vRec fs =>
            simp [hst] at ha
            rcases updateField_exists_of_lookupField f a (a.set z.toNat v) fs ha with ⟨fs', hup⟩
            have hset : execArrSet st (.field s f) z v = some (st.bind s (.vRec fs')) := by
              simp [execArrSet, hst, ha, h0z, hnat, hup]
            exact ⟨z, _, hzi, hset, execArrSet_preserves_envSound st _ env (.field s f) z v hs hset⟩

/-! ## 8. Shadowing & Length-Mutation Invalidation Soundness (Theorems 25–27) -/

/-- Theorem 25: Rebinding/shadowing `x` via `env.bindUserVar x ty` preserves `EnvSound`
    for any new runtime value `v`. -/
theorem bindUserVar_preserves_envSound
    (st : RuntimeState) (env : Stage1Env) (x : VarName) (ty : TyTag) (v : Val)
    (hs : EnvSound st env) : EnvSound (st.bind x v) (env.bindUserVar x ty) := by
  constructor
  · intro fr hfr gf hgf
    simp only [Stage1Env.bindUserVar, ScopeStack.filterFacts, List.mem_map] at hfr
    rcases hfr with ⟨fr0, hfr0, rfl⟩
    simp only [List.mem_filter, Bool.not_eq_true'] at hgf
    rcases hgf with ⟨hgf0, hnotm⟩; have h := hs.1 fr0 hfr0 gf hgf0
    cases gf with
    | nonNeg y | nonZero y | lowerBound y _ | upperBound y _ =>
        have hne : y ≠ x := by simpa [GuardFact.mentionsVar] using hnotm
        simpa [GuardFact.holds, evalInt, RuntimeState.bind, hne] using h
  · intro fr hfr bf hbf
    simp only [Stage1Env.bindUserVar, ScopeStack.filterFacts, List.mem_map] at hfr
    rcases hfr with ⟨fr0, hfr0, rfl⟩
    simp only [List.mem_filter, Bool.not_eq_true'] at hbf
    rcases hbf with ⟨hbf0, hnotm⟩; have h := hs.2 fr0 hfr0 bf hbf0
    cases bf with
    | ltLen i c | leLenSubOne i c =>
        simp only [BceFact.mentionsVar, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnotm
        rcases hnotm with ⟨hne_i, hne_c⟩
        cases c with
        | var xs | field s f =>
            simp only [ContainerRef.rootVar] at hne_c
            simpa [BceFact.holds, evalInt, evalLen, evalArr, RuntimeState.bind, hne_i, hne_c] using h
    | nonNegIdx i =>
        have hne_i : i ≠ x := by simpa [BceFact.mentionsVar] using hnotm
        simpa [BceFact.holds, evalInt, RuntimeState.bind, hne_i] using h

/-- Theorem 26: Rebinding an unrelated variable `y` preserves BCE facts for `(i, c)`. -/
theorem bindUserVar_preserves_unrelated_bce
    (env : Stage1Env) (y i : VarName) (c : ContainerRef) (ty : TyTag)
    (hne_i : i ≠ y) (hne_c : c.rootVar ≠ y)
    (h : env.bceFacts.contains (.ltLen i c) = true) :
    (env.bindUserVar y ty).bceFacts.contains (.ltLen i c) = true := by
  rw [contains_iff_exists] at h ⊢; rcases h with ⟨fr, hfr, hmem⟩
  exact ⟨fr.filter (fun f => !f.mentionsVar y), List.mem_map.mpr ⟨fr, hfr, rfl⟩,
    by simp [List.mem_filter, BceFact.mentionsVar, hmem, hne_i, hne_c]⟩

/-- Theorem 27: Length-shrinking `execArrPop` paired with `invalidateContainer c`
    preserves `EnvSound`. -/
theorem execArrPop_invalidate_preserves_envSound
    (st st' : RuntimeState) (env : Stage1Env) (c : ContainerRef)
    (hs : EnvSound st env) (hpop : execArrPop st c = some st') :
    EnvSound st' (env.invalidateContainer c) := by
  have hkeep : (∀ x, evalInt st' x = evalInt st x) ∧
      (∀ c', c' ≠ c → evalLen st' c' = evalLen st c') := by
    cases c with
    | var xs =>
        simp only [execArrPop] at hpop; cases hxs : st xs with
        | none => simp [hxs] at hpop
        | some val => cases val with
          | vInt _ | vRec _ => simp [hxs] at hpop
          | vArr a => cases a with
            | nil => simp [hxs] at hpop
            | cons _ rest =>
                simp [hxs] at hpop; subst hpop; constructor
                · intro x; by_cases hx : x = xs
                  · subst hx; simp [evalInt, RuntimeState.bind, hxs]
                  · simp [evalInt, RuntimeState.bind, hx]
                · intro c' hne; cases c' with
                  | var xs' =>
                      have hx : xs' ≠ xs := fun heq => hne (by rw [heq])
                      simp [evalLen, evalArr, RuntimeState.bind, hx]
                  | field s' f' =>
                      by_cases hx : s' = xs
                      · subst hx; simp [evalLen, evalArr, RuntimeState.bind, hxs]
                      · simp [evalLen, evalArr, RuntimeState.bind, hx]
    | field s f =>
        simp only [execArrPop] at hpop; cases hst : st s with
        | none => simp [hst] at hpop
        | some val => cases val with
          | vInt _ | vArr _ => simp [hst] at hpop
          | vRec fs =>
              simp only [hst] at hpop; cases hlu : lookupField f fs with
              | none => simp [hlu] at hpop
              | some a => cases a with
                | nil => simp [hlu] at hpop
                | cons _ rest =>
                    simp only [hlu, Option.map_eq_some_iff] at hpop
                    rcases hpop with ⟨fs', hup, rfl⟩; constructor
                    · intro x; by_cases hx : x = s
                      · subst hx; simp [evalInt, RuntimeState.bind, hst]
                      · simp [evalInt, RuntimeState.bind, hx]
                    · intro c' hne; cases c' with
                      | var xs' =>
                          by_cases hx : xs' = s
                          · subst hx; simp [evalLen, evalArr, RuntimeState.bind, hst]
                          · simp [evalLen, evalArr, RuntimeState.bind, hx]
                      | field s' f' =>
                          by_cases hx : s' = s
                          · subst hx
                            have hf' : f' ≠ f := fun heq => hne (by rw [heq])
                            have hoth := lookupField_updateField_other f f' rest fs fs' hf' hup
                            simp [evalLen, evalArr, RuntimeState.bind, hst, hoth]
                          · simp [evalLen, evalArr, RuntimeState.bind, hx]
  rcases hkeep with ⟨hint, hlen⟩; constructor
  · intro fr hfr gf hgf; have h := hs.1 fr hfr gf hgf
    cases gf <;> simpa [GuardFact.holds, hint] using h
  · intro fr hfr bf hbf
    simp only [Stage1Env.invalidateContainer, ScopeStack.filterFacts, List.mem_map] at hfr
    rcases hfr with ⟨fr0, hfr0, rfl⟩
    simp only [List.mem_filter, Bool.not_eq_true'] at hbf
    rcases hbf with ⟨hbf0, hnotm⟩; have h := hs.2 fr0 hfr0 bf hbf0
    cases bf with
    | ltLen i c' | leLenSubOne i c' =>
        have hne : c' ≠ c := by simpa [BceFact.mentionsContainer] using hnotm
        simpa [BceFact.holds, hint, hlen c' hne] using h
    | nonNegIdx i => simpa [BceFact.holds, hint] using h

/-! ## 9. Negative Counterexamples & Rejection Theorems (Theorems 28–34) -/

inductive LegacyEntry where | userVar (ty : TyTag) | bceLtLen deriving DecidableEq, Repr
abbrev LegacyFlatEnv := String → Option LegacyEntry
def legacySet (e : LegacyFlatEnv) (k : String) (v : LegacyEntry) : LegacyFlatEnv :=
  fun k' => if k' = k then some v else e k'
def legacyBceKey (idx xs : VarName) : String := "__bce_" ++ idx ++ "_" ++ xs

/-- Theorem 28 (Negative Control 1 — Legacy Namespace Collision): A legacy flat string-keyed
    table clobbers user variable `"__bce_i_xs"`, whereas `Stage1Env` keeps them disjoint. -/
theorem counterexample_legacy_flat_namespace_collision :
    let uName := "__bce_i_xs"
    let leg0 : LegacyFlatEnv := legacySet (fun _ => none) uName (.userVar .tInt)
    let leg1 : LegacyFlatEnv := legacySet leg0 (legacyBceKey "i" "xs") .bceLtLen
    let stg1 := (Stage1Env.empty.bindUserVar uName .tInt).enterBranch (.idxLtLen "i" (.var "xs"))
    leg0 uName = some (.userVar .tInt) ∧ leg1 uName = some .bceLtLen ∧
    leg1 uName ≠ some (.userVar .tInt) ∧
    stg1.userVars uName = some .tInt ∧ stg1.hasUpperBound "i" (.var "xs") = true := by decide

/-- Theorem 29 (Negative Control 2 — Missing Pop Leaks Branch Fact): Omitting `exitBranch`
    leaks `i < xs.len` to a post-branch empty array, breaking `EnvSound` and trapping `.set`. -/
theorem counterexample_missing_pop_leaks_branch_fact :
    let stThen := (RuntimeState.empty.bind "i" (.vInt 0)).bind "xs" (.vArr [10])
    let stAfter := (RuntimeState.empty.bind "i" (.vInt 0)).bind "xs" (.vArr [])
    let envLeaked := Stage1Env.empty.enterBranch (.andCond (.varNonNeg "i") (.idxLtLen "i" (.var "xs")))
    EnvSound stThen envLeaked ∧ envLeaked.canElideBounds "i" (.var "xs") = true ∧
    ¬ EnvSound stAfter envLeaked ∧ execArrSet stAfter (.var "xs") 0 99 = none ∧
    EnvSound stAfter envLeaked.exitBranch ∧
    envLeaked.exitBranch.canElideBounds "i" (.var "xs") = false := by
  refine ⟨?_, by decide, ?_, by simp [execArrSet, RuntimeState.bind], ?_, by decide⟩
  · exact enterBranch_sound _ _ _ (envSound_empty _) ⟨⟨0, rfl, by omega⟩, ⟨0, 1, rfl, rfl, by omega⟩⟩
  · intro hbad
    have hlt := hbad.2 [BceFact.ltLen "i" (.var "xs"), BceFact.nonNegIdx "i"]
      (by simp [Stage1Env.enterBranch, Stage1Env.pushScope, Stage1Env.applyGuardCond,
        Stage1Env.recordGuard, Stage1Env.recordBce, ScopeStack.pushScope, ScopeStack.record])
      (BceFact.ltLen "i" (.var "xs")) (by simp)
    rcases hlt with ⟨z, len, hzi, hlen, hlt⟩
    simp [evalInt, evalLen, evalArr, RuntimeState.bind] at hzi hlen; omega
  · simp [Stage1Env.enterBranch, Stage1Env.exitBranch, Stage1Env.pushScope, Stage1Env.popScope,
      Stage1Env.applyGuardCond, Stage1Env.recordGuard, Stage1Env.recordBce,
      ScopeStack.pushScope, ScopeStack.popScope, ScopeStack.record, EnvSound, ScopeStack.sound,
      Stage1Env.empty, ScopeStack.empty]

/-- Theorem 30 (Negative Control 3 — Missing Non-Negativity Guard): `i < xs.len` alone
    permits `i = -1`, which traps on `.set`; `canElideBounds` correctly returns `false`. -/
theorem counterexample_missing_nonNeg_allows_neg_index :
    let st := (RuntimeState.empty.bind "i" (.vInt (-1))).bind "xs" (.vArr [10])
    let env := Stage1Env.empty.enterBranch (.idxLtLen "i" (.var "xs"))
    EnvSound st env ∧ env.hasUpperBound "i" (.var "xs") = true ∧
    env.canElideBounds "i" (.var "xs") = false ∧ execArrSet st (.var "xs") (-1) 42 = none := by
  refine ⟨enterBranch_sound _ _ _ (envSound_empty _) ⟨-1, 1, rfl, rfl, by omega⟩,
    by decide, by decide, by simp [execArrSet, RuntimeState.bind]⟩

/-- Theorem 31 (Negative Control 4 — Off-by-One `i <= xs.len` Without `- 1`): `i = xs.len`
    satisfies `0 <= i ≤ xs.len` yet violates `leLenSubOne` and traps on `.set`. -/
theorem counterexample_le_len_without_sub1_oob :
    let st := (RuntimeState.empty.bind "i" (.vInt 1)).bind "xs" (.vArr [10])
    (∃ z len, evalInt st "i" = some z ∧ evalLen st (.var "xs") = some len ∧ 0 ≤ z ∧ z ≤ (len : Int)) ∧
    ¬ BceFact.holds st (.leLenSubOne "i" (.var "xs")) ∧
    execArrSet st (.var "xs") 1 7 = none := by
  refine ⟨⟨1, 1, rfl, rfl, by omega, by omega⟩, ?_, by simp [execArrSet, RuntimeState.bind]⟩
  intro h; rcases h with ⟨z, len, hzi, hlen, hle⟩
  simp [evalInt, evalLen, evalArr, RuntimeState.bind] at hzi hlen; omega

/-- Theorem 32 (Negative Control 5 — `pop` Invalidates BCE Unlike `.set`): Shrinking `xs`
    from `[10]` to `[]` falsifies `ltLen "i" (.var "xs")`. -/
theorem counterexample_arrPop_invalidates_bce :
    let st0 := (RuntimeState.empty.bind "i" (.vInt 0)).bind "xs" (.vArr [10])
    let st1 := st0.bind "xs" (.vArr [])
    execArrPop st0 (.var "xs") = some st1 ∧
    BceFact.holds st0 (.ltLen "i" (.var "xs")) ∧ ¬ BceFact.holds st1 (.ltLen "i" (.var "xs")) := by
  refine ⟨by simp [execArrPop, RuntimeState.bind], ⟨0, 1, rfl, rfl, by omega⟩, ?_⟩
  intro h; rcases h with ⟨z, len, hzi, hlen, hlt⟩
  simp [evalInt, evalLen, evalArr, RuntimeState.bind] at hzi hlen; omega

/-- Theorem 33 (Negative Control 6 — Shadowing Index Without Invalidation): Rebinding `i`
    to `5` without invalidation breaks `EnvSound`; `bindUserVar` restores `EnvSound`. -/
theorem counterexample_shadowing_idx_without_invalidation_unsound :
    let st0 := (RuntimeState.empty.bind "i" (.vInt 0)).bind "xs" (.vArr [10])
    let st1 := st0.bind "i" (.vInt 5)
    let env := Stage1Env.empty.enterBranch (.andCond (.varNonNeg "i") (.idxLtLen "i" (.var "xs")))
    EnvSound st0 env ∧ ¬ EnvSound st1 env ∧ EnvSound st1 (env.bindUserVar "i" .tInt) := by
  have h0 : EnvSound ((RuntimeState.empty.bind "i" (.vInt 0)).bind "xs" (.vArr [10]))
      (Stage1Env.empty.enterBranch (.andCond (.varNonNeg "i") (.idxLtLen "i" (.var "xs")))) :=
    enterBranch_sound _ _ _ (envSound_empty _) ⟨⟨0, rfl, by omega⟩, ⟨0, 1, rfl, rfl, by omega⟩⟩
  refine ⟨h0, ?_, bindUserVar_preserves_envSound _ _ _ _ _ h0⟩
  intro hbad
  have hlt := hbad.2 [BceFact.ltLen "i" (.var "xs"), BceFact.nonNegIdx "i"]
    (by simp [Stage1Env.enterBranch, Stage1Env.pushScope, Stage1Env.applyGuardCond,
      Stage1Env.recordGuard, Stage1Env.recordBce, ScopeStack.pushScope, ScopeStack.record])
    (BceFact.ltLen "i" (.var "xs")) (by simp)
  rcases hlt with ⟨z, len, hzi, hlen, hlt⟩
  simp [evalInt, evalLen, evalArr, RuntimeState.bind] at hzi hlen; omega

/-- Theorem 34 (Negative Control 7 — Rebinding Record `s` Invalidates `s.xs.len`): Rebinding
    `s` to an empty-field record falsifies `ltLen "i" (.field "s" "xs")`, whereas
    `bindUserVar "s" .tRec` invalidates it and restores `EnvSound`. -/
theorem counterexample_record_rebind_invalidates_field_bce :
    let st0 := (RuntimeState.empty.bind "i" (.vInt 0)).bind "s" (.vRec [("xs", [10, 20])])
    let st1 := st0.bind "s" (.vRec [("xs", [])])
    let env := Stage1Env.empty.enterBranch (.andCond (.varNonNeg "i") (.idxLtLen "i" (.field "s" "xs")))
    EnvSound st0 env ∧ ¬ EnvSound st1 env ∧
    EnvSound st1 (env.bindUserVar "s" .tRec) ∧
    (env.bindUserVar "s" .tRec).canElideBounds "i" (.field "s" "xs") = false := by
  have h0 : EnvSound ((RuntimeState.empty.bind "i" (.vInt 0)).bind "s" (.vRec [("xs", [10, 20])]))
      (Stage1Env.empty.enterBranch (.andCond (.varNonNeg "i") (.idxLtLen "i" (.field "s" "xs")))) :=
    enterBranch_sound _ _ _ (envSound_empty _) ⟨⟨0, rfl, by omega⟩, ⟨0, 2, rfl, rfl, by omega⟩⟩
  refine ⟨h0, ?_, bindUserVar_preserves_envSound _ _ _ _ _ h0, by decide⟩
  intro hbad
  have hlt := hbad.2 [BceFact.ltLen "i" (.field "s" "xs"), BceFact.nonNegIdx "i"]
    (by simp [Stage1Env.enterBranch, Stage1Env.pushScope, Stage1Env.applyGuardCond,
      Stage1Env.recordGuard, Stage1Env.recordBce, ScopeStack.pushScope, ScopeStack.record])
    (BceFact.ltLen "i" (.field "s" "xs")) (by simp)
  rcases hlt with ⟨z, len, hzi, hlen, hlt⟩
  simp [evalInt, evalLen, evalArr, lookupField, RuntimeState.bind] at hzi hlen; omega

end ZedVerify.Stage1TypedGuardBceTablesSound
