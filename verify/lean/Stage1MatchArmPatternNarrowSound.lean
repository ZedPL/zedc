/-
  CLAUDE S58 Match-Arm Or-Pattern & Guard Narrowing Soundness
  (`verify/lean/Stage1MatchArmPatternNarrowSound.lean`)
  Models Stage 1 pattern matching compilation for nested tagged/as-patterns,
  nested/top-level or-patterns, and guard clauses, proving:
  1. Exact algebraic meet, join, atom-subtraction, and tag-filter narrowing
     over union, tagged-variant, atom, and top/bottom types.
  2. Exact semantic characterization of pattern-matched scrutinee narrowing
     (`hasTy_patMatchedTy_iff`) and per-variable narrowed environments, showing
     every bound variable's narrowed type is a sound subtype of the scrutinee
     (at root position) or projected scrutinee (along any nested tag path).
  3. Guard-clause narrowing soundness and monotonicity, composing with pattern
     narrowing while forbidding unsound residual subtraction on guarded arms.
  4. Or-pattern desugaring and match-arm compilation equivalence, proving every
     compiled execution path preserves runtime typing and subtyping.
  5. Negative counterexample and rejection theorems for malformed or-patterns,
     duplicate as-bindings, guarded-arm over-subtraction, LHS-only or-narrowing,
     contradictory guards, dead tag arms, guard-blocked execution, and
     overlapping guarded or-pattern backtracking divergence.
-/

namespace ZedVerify.Stage1MatchArmPatternNarrowSound

/-! ## 1. Core Types, Values, Semantic Typing, and Subtyping Lattice -/
abbrev TagId := Nat
abbrev VarId := Nat
inductive Ty where
  | tBot | tAtom (a : TagId) | tTag (tag : TagId) (payload : Ty) | tUnion (lhs rhs : Ty) | tAny
  deriving DecidableEq, Repr
inductive Val where
  | vAtom (a : TagId) | vTag (tag : TagId) (payload : Val)
  deriving DecidableEq, Repr
def HasTy : Val → Ty → Prop
  | _, .tBot => False
  | .vAtom a, .tAtom b => a = b
  | .vTag k w, .tTag tag τ => k = tag ∧ HasTy w τ
  | v, .tUnion τ₁ τ₂ => HasTy v τ₁ ∨ HasTy v τ₂
  | _, .tAny => True
  | _, _ => False
def hasTyBool : Val → Ty → Bool
  | _, .tBot => false
  | .vAtom a, .tAtom b => a == b
  | .vTag k w, .tTag tag τ => (k == tag) && hasTyBool w τ
  | v, .tUnion τ₁ τ₂ => hasTyBool v τ₁ || hasTyBool v τ₂
  | _, .tAny => true
  | _, _ => false
theorem hasTyBool_iff (v : Val) (τ : Ty) : hasTyBool v τ = true ↔ HasTy v τ := by
  induction τ generalizing v with
  | tBot | tAny => simp [hasTyBool, HasTy]
  | tAtom _ => cases v <;> simp [hasTyBool, HasTy]
  | tTag _ _ ih => cases v with | vTag _ w => simp [hasTyBool, HasTy, ih w] | _ => simp [hasTyBool, HasTy]
  | tUnion _ _ ih₁ ih₂ => simp [hasTyBool, HasTy, ih₁ v, ih₂ v]
/-- Semantic subtyping: every runtime value inhabiting `sub` inhabits `sup`. -/
def SubTy (sub sup : Ty) : Prop := ∀ v, HasTy v sub → HasTy v sup
theorem subTy_refl (τ : Ty) : SubTy τ τ := fun _ h => h
theorem subTy_trans {a b c : Ty} (h₁ : SubTy a b) (h₂ : SubTy b c) : SubTy a c := fun v hv => h₂ v (h₁ v hv)
theorem subTy_bot (τ : Ty) : SubTy .tBot τ := fun _ hv => False.elim hv
theorem subTy_any (τ : Ty) : SubTy τ .tAny := fun _ _ => trivial
def tyJoin : Ty → Ty → Ty
  | .tBot, b => b
  | a, .tBot => a
  | a, b => .tUnion a b
theorem hasTy_tyJoin_iff (v : Val) (a b : Ty) : HasTy v (tyJoin a b) ↔ HasTy v a ∨ HasTy v b := by
  cases a <;> cases b <;> simp [tyJoin, HasTy]
theorem tyJoin_sub_lub {a b c : Ty} (ha : SubTy a c) (hb : SubTy b c) : SubTy (tyJoin a b) c :=
  fun v hv => ((hasTy_tyJoin_iff v a b).mp hv).elim (ha v) (hb v)
def tyMeet : Ty → Ty → Ty
  | .tBot, _ | _, .tBot => .tBot
  | .tAny, b => b
  | a, .tAny => a
  | .tUnion a₁ a₂, b => tyJoin (tyMeet a₁ b) (tyMeet a₂ b)
  | a, .tUnion b₁ b₂ => tyJoin (tyMeet a b₁) (tyMeet a b₂)
  | .tAtom a₁, .tAtom a₂ => if a₁ == a₂ then .tAtom a₁ else .tBot
  | .tTag k₁ τ₁, .tTag k₂ τ₂ =>
    if k₁ == k₂ then let m := tyMeet τ₁ τ₂; if m == .tBot then .tBot else .tTag k₁ m else .tBot
  | _, _ => .tBot
private theorem or_and_distrib {P Q R : Prop} : (P ∧ R ∨ Q ∧ R) ↔ (P ∨ Q) ∧ R :=
  ⟨fun h => h.elim (fun ⟨p, r⟩ => ⟨Or.inl p, r⟩) (fun ⟨q, r⟩ => ⟨Or.inr q, r⟩),
   fun ⟨pq, r⟩ => pq.elim (fun p => Or.inl ⟨p, r⟩) (fun q => Or.inr ⟨q, r⟩)⟩
private theorem and_or_distrib {P Q R : Prop} : (P ∧ Q ∨ P ∧ R) ↔ P ∧ (Q ∨ R) :=
  ⟨fun h => h.elim (fun ⟨p, q⟩ => ⟨p, Or.inl q⟩) (fun ⟨p, r⟩ => ⟨p, Or.inr r⟩),
   fun ⟨p, qr⟩ => qr.elim (fun q => Or.inl ⟨p, q⟩) (fun r => Or.inr ⟨p, r⟩)⟩
theorem hasTy_tyMeet_iff (v : Val) (a b : Ty) : HasTy v (tyMeet a b) ↔ HasTy v a ∧ HasTy v b := by
  induction a generalizing b v with
  | tBot => simp [tyMeet, HasTy]
  | tAny => cases b <;> simp [tyMeet, HasTy]
  | tUnion _ _ ih₁ ih₂ =>
    cases b with
    | tBot | tAny => simp [tyMeet, HasTy]
    | _ => simp only [tyMeet, hasTy_tyJoin_iff, ih₁, ih₂, HasTy]; exact or_and_distrib
  | tAtom a₁ =>
    induction b with
    | tBot | tAny => simp [tyMeet, HasTy]
    | tUnion _ _ ih₁ ih₂ => simp only [tyMeet, hasTy_tyJoin_iff, ih₁, ih₂, HasTy]; exact and_or_distrib
    | tAtom a₂ =>
      by_cases h : a₁ = a₂
      · subst h; cases v <;> simp [tyMeet, HasTy]
      · cases v <;> simp [tyMeet, HasTy, h]; intro h1 h2; exact h (h1.symm.trans h2)
    | _ => cases v <;> simp [tyMeet, HasTy]
  | tTag k₁ τ₁ ih =>
    induction b with
    | tBot | tAny => simp [tyMeet, HasTy]
    | tUnion _ _ ih₁ ih₂ => simp only [tyMeet, hasTy_tyJoin_iff, ih₁, ih₂, HasTy]; exact and_or_distrib
    | tTag k₂ τ₂ =>
      by_cases hk : k₁ = k₂
      · subst hk; simp only [tyMeet, beq_self_eq_true, ↓reduceIte]
        by_cases hm : tyMeet τ₁ τ₂ = .tBot
        · simp only [hm, beq_self_eq_true, ↓reduceIte, HasTy, false_iff, not_and]
          cases v with
          | vTag _ w => intro ⟨_, hw1⟩ ⟨_, hw2⟩; have hmw := (ih w τ₂).mpr ⟨hw1, hw2⟩; rw [hm] at hmw; exact hmw
          | _ => intro h; simp [HasTy] at h
        · simp only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte]
          cases v with
          | vTag _ w => simp only [HasTy, ih w τ₂]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩, fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ => ⟨h1, h2, h3⟩⟩
          | _ => simp [HasTy]
      · simp only [tyMeet, beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte, HasTy, false_iff, not_and]
        cases v with | vTag _ _ => intro ⟨h1, _⟩ ⟨h2, _⟩; exact hk (h1.symm.trans h2) | _ => intro h; simp [HasTy] at h
    | _ => cases v <;> simp [tyMeet, HasTy]
theorem tyMeet_sub_left (a b : Ty) : SubTy (tyMeet a b) a := fun v hv => ((hasTy_tyMeet_iff v a b).mp hv).1
theorem tyMeet_sub_right (a b : Ty) : SubTy (tyMeet a b) b := fun v hv => ((hasTy_tyMeet_iff v a b).mp hv).2
def tySubtractAtom (τ : Ty) (a : TagId) : Ty :=
  match τ with
  | .tAtom b => if b == a then .tBot else .tAtom b
  | .tUnion l r => tyJoin (tySubtractAtom l a) (tySubtractAtom r a)
  | other => other
theorem hasTy_tySubtractAtom_sound (v : Val) (τ : Ty) (a : TagId)
    (hv : HasTy v τ) (hne : v ≠ .vAtom a) : HasTy v (tySubtractAtom τ a) := by
  induction τ with
  | tAtom _ =>
    cases v with
    | vAtom c => simp only [HasTy] at hv; subst hv; have hne' : c ≠ a := fun h => hne (congrArg Val.vAtom h); simp [tySubtractAtom, hne', HasTy]
    | _ => simp [HasTy] at hv
  | tUnion _ _ ihl ihr => simp only [tySubtractAtom, hasTy_tyJoin_iff]; exact hv.elim (Or.inl ∘ ihl) (Or.inr ∘ ihr)
  | _ => exact hv
theorem tySubtractAtom_sub (τ : Ty) (a : TagId) : SubTy (tySubtractAtom τ a) τ := by
  induction τ with
  | tAtom b =>
    intro v hv; by_cases h : b = a
    · subst h; simp [tySubtractAtom, HasTy] at hv
    · simp [tySubtractAtom, beq_false_of_ne h] at hv; exact hv
  | tUnion _ _ ihl ihr => intro v hv; simp only [tySubtractAtom, hasTy_tyJoin_iff] at hv; exact hv.elim (Or.inl ∘ ihl v) (Or.inr ∘ ihr v)
  | _ => exact subTy_refl _
def extractTagPayload (tag : TagId) : Ty → Ty
  | .tAny => .tAny
  | .tTag k τ => if k == tag then τ else .tBot
  | .tUnion l r => tyJoin (extractTagPayload tag l) (extractTagPayload tag r)
  | _ => .tBot
theorem hasTy_extractTagPayload_sound (tag : TagId) (w : Val) (τ : Ty)
    (hv : HasTy (.vTag tag w) τ) : HasTy w (extractTagPayload tag τ) := by
  induction τ with
  | tAny => trivial
  | tTag _ _ => rcases hv with ⟨hk, hw⟩; subst hk; simpa [extractTagPayload] using hw
  | tUnion _ _ ihl ihr =>
    simp only [extractTagPayload, hasTy_tyJoin_iff]
    exact hv.elim (fun hl => Or.inl (ihl hl)) (fun hr => Or.inr (ihr hr))
  | _ => simp [HasTy] at hv
theorem tag_extractTagPayload_sub (tag : TagId) (τ : Ty) : SubTy (.tTag tag (extractTagPayload tag τ)) τ := by
  induction τ with
  | tAny => exact subTy_any _
  | tTag k _ =>
    intro v hv; cases v with
    | vTag kv _ =>
      rcases hv with ⟨rfl, hw⟩
      by_cases h : k = kv
      · subst h; simp [extractTagPayload] at hw; exact ⟨rfl, hw⟩
      · simp [extractTagPayload, beq_false_of_ne h, HasTy] at hw
    | _ => simp [HasTy] at hv
  | tUnion _ _ ihl ihr =>
    intro v hv; cases v with
    | vTag kv w =>
      rcases hv with ⟨rfl, hw⟩; simp only [extractTagPayload, hasTy_tyJoin_iff] at hw
      exact hw.elim (fun hl => Or.inl (ihl (.vTag kv w) ⟨rfl, hl⟩)) (fun hr => Or.inr (ihr (.vTag kv w) ⟨rfl, hr⟩))
    | _ => simp [HasTy] at hv
  | _ => intro v hv; cases v with | vTag _ _ => exact False.elim hv.2 | _ => simp [HasTy] at hv

/-! ## 2. Nested Patterns, Or-Patterns, Environments, and Narrowing -/
inductive Pat where
  | pWild | pVar (x : VarId) | pAs (x : VarId) (inner : Pat)
  | pAtom (a : TagId) | pTag (tag : TagId) (inner : Pat) | pOr (p₁ p₂ : Pat)
  deriving DecidableEq, Repr
def patVars : Pat → List VarId
  | .pWild | .pAtom _ => []
  | .pVar x => [x]
  | .pAs x inner => x :: patVars inner
  | .pTag _ inner => patVars inner
  | .pOr p₁ _ => patVars p₁
def sameVarSet (xs ys : List VarId) : Prop := ∀ x, x ∈ xs ↔ x ∈ ys
def WfPat : Pat → Prop
  | .pWild | .pVar _ | .pAtom _ => True
  | .pAs x inner => x ∉ patVars inner ∧ WfPat inner
  | .pTag _ inner => WfPat inner
  | .pOr p₁ p₂ => sameVarSet (patVars p₁) (patVars p₂) ∧ WfPat p₁ ∧ WfPat p₂
abbrev ValEnv := VarId → Option Val
abbrev TyEnv := VarId → Option Ty
def emptyValEnv : ValEnv := fun _ => none
def emptyTyEnv : TyEnv := fun _ => none
def singleValEnv (x : VarId) (v : Val) : ValEnv := fun y => if y == x then some v else none
def singleTyEnv (x : VarId) (τ : Ty) : TyEnv := fun y => if y == x then some τ else none
def mergeValEnv (ρ₁ ρ₂ : ValEnv) : ValEnv := fun y => match ρ₁ y with | some v => some v | none => ρ₂ y
def mergeTyEnv (Γ₁ Γ₂ : TyEnv) : TyEnv := fun y => match Γ₁ y with | some τ => some τ | none => Γ₂ y
def unionTyEnv (Γ₁ Γ₂ : TyEnv) : TyEnv :=
  fun y => match Γ₁ y, Γ₂ y with
    | some τ₁, some τ₂ => some (tyJoin τ₁ τ₂)
    | some τ₁, none => some τ₁
    | none, some τ₂ => some τ₂
    | none, none => none
def EnvHasTy (ρ : ValEnv) (Γ : TyEnv) : Prop :=
  ∀ x v, ρ x = some v → ∃ τ, Γ x = some τ ∧ HasTy v τ
def EnvSubTy (Γ₁ Γ₂ : TyEnv) : Prop :=
  ∀ x τ₁, Γ₁ x = some τ₁ → ∃ τ₂, Γ₂ x = some τ₂ ∧ SubTy τ₁ τ₂
theorem envHasTy_mono {ρ : ValEnv} {Γ₁ Γ₂ : TyEnv} (hρ : EnvHasTy ρ Γ₁) (hsub : EnvSubTy Γ₁ Γ₂) :
    EnvHasTy ρ Γ₂ := by
  intro x v hx; rcases hρ x v hx with ⟨τ₁, hΓ₁, hv₁⟩; rcases hsub x τ₁ hΓ₁ with ⟨τ₂, hΓ₂, hst⟩
  exact ⟨τ₂, hΓ₂, hst v hv₁⟩
theorem envSubTy_union_left (Γ₁ Γ₂ : TyEnv) : EnvSubTy Γ₁ (unionTyEnv Γ₁ Γ₂) := by
  intro x τ₁ h₁; unfold unionTyEnv; rw [h₁]
  cases Γ₂ x with
  | none => exact ⟨τ₁, rfl, subTy_refl τ₁⟩
  | some τ₂ => exact ⟨tyJoin τ₁ τ₂, rfl, fun v hv => (hasTy_tyJoin_iff v τ₁ τ₂).mpr (Or.inl hv)⟩
theorem envSubTy_union_right (Γ₁ Γ₂ : TyEnv) : EnvSubTy Γ₂ (unionTyEnv Γ₁ Γ₂) := by
  intro x τ₂ h₂; unfold unionTyEnv; rw [h₂]
  cases Γ₁ x with
  | none => exact ⟨τ₂, rfl, subTy_refl τ₂⟩
  | some τ₁ => exact ⟨tyJoin τ₁ τ₂, rfl, fun v hv => (hasTy_tyJoin_iff v τ₁ τ₂).mpr (Or.inr hv)⟩
def evalPat : Pat → Val → Option ValEnv
  | .pWild, _ => some emptyValEnv
  | .pVar x, v => some (singleValEnv x v)
  | .pAs x inner, v =>
    match evalPat inner v with | some ρ => some (mergeValEnv (singleValEnv x v) ρ) | none => none
  | .pAtom a, .vAtom b => if b == a then some emptyValEnv else none
  | .pAtom _, _ => none
  | .pTag tag inner, .vTag k w => if k == tag then evalPat inner w else none
  | .pTag _ _, _ => none
  | .pOr p₁ p₂, v => match evalPat p₁ v with | some ρ => some ρ | none => evalPat p₂ v
def patMatchedTy : Pat → Ty → Ty
  | .pWild, τ | .pVar _, τ => τ
  | .pAs _ inner, τ => patMatchedTy inner τ
  | .pAtom a, τ => tyMeet τ (.tAtom a)
  | .pTag tag inner, τ =>
    let mp := patMatchedTy inner (extractTagPayload tag τ)
    if mp == .tBot then .tBot else .tTag tag mp
  | .pOr p₁ p₂, τ => tyJoin (patMatchedTy p₁ τ) (patMatchedTy p₂ τ)
def patBindTy : Pat → Ty → TyEnv
  | .pWild, _ | .pAtom _, _ => emptyTyEnv
  | .pVar x, τ => singleTyEnv x τ
  | .pAs x inner, τ => mergeTyEnv (singleTyEnv x (patMatchedTy inner τ)) (patBindTy inner τ)
  | .pTag tag inner, τ => patBindTy inner (extractTagPayload tag τ)
  | .pOr p₁ p₂, τ => unionTyEnv (patBindTy p₁ τ) (patBindTy p₂ τ)
/-- Exact semantic characterization: `v : patMatchedTy p scrutTy ↔ v : scrutTy ∧ p matches v`. -/
theorem hasTy_patMatchedTy_iff (p : Pat) (v : Val) (scrutTy : Ty) :
    HasTy v (patMatchedTy p scrutTy) ↔ HasTy v scrutTy ∧ ∃ ρ, evalPat p v = some ρ := by
  induction p generalizing v scrutTy with
  | pWild => exact ⟨fun h => ⟨h, emptyValEnv, rfl⟩, fun h => h.1⟩
  | pVar x => exact ⟨fun h => ⟨h, singleValEnv x v, rfl⟩, fun h => h.1⟩
  | pAs x inner ih =>
    rw [patMatchedTy, ih v scrutTy]
    constructor
    · rintro ⟨hv, ρ, hρ⟩; exact ⟨hv, mergeValEnv (singleValEnv x v) ρ, by simp [evalPat, hρ]⟩
    · rintro ⟨hv, _, hρ⟩
      simp only [evalPat] at hρ
      cases h : evalPat inner v with | none => simp [h] at hρ | some ρ' => exact ⟨hv, ρ', rfl⟩
  | pAtom a =>
    rw [patMatchedTy, hasTy_tyMeet_iff]
    constructor
    · rintro ⟨hv, ha⟩
      cases v with
      | vAtom _ => simp only [HasTy] at ha; subst ha; exact ⟨hv, emptyValEnv, by simp [evalPat]⟩
      | _ => simp [HasTy] at ha
    · rintro ⟨hv, _, hρ⟩
      cases v with
      | vAtom _ =>
        simp only [evalPat] at hρ
        split at hρ
        · exact ⟨hv, beq_iff_eq.mp ‹_›⟩
        · cases hρ
      | _ => cases hρ
  | pTag tag inner ih =>
    constructor
    · intro hv; simp only [patMatchedTy] at hv
      split at hv
      · cases hv
      · cases v with
        | vTag k w =>
          rcases hv with ⟨hk, hw⟩; subst hk
          rcases (ih w (extractTagPayload k scrutTy)).mp hw with ⟨hpay, ρ, hρ⟩
          exact ⟨tag_extractTagPayload_sub k scrutTy (.vTag k w) ⟨rfl, hpay⟩, ρ, by simp [evalPat, hρ]⟩
        | _ => simp [HasTy] at hv
    · rintro ⟨hv, ρ, hρ⟩
      cases v with
      | vTag k w =>
        simp only [evalPat] at hρ
        split at hρ
        · rename_i hkt; have hk : k = tag := beq_iff_eq.mp hkt; subst hk
          have hm := (ih w (extractTagPayload k scrutTy)).mpr ⟨hasTy_extractTagPayload_sound k w scrutTy hv, ρ, hρ⟩
          simp only [patMatchedTy]
          split
          · rename_i hb; rw [beq_iff_eq.mp hb] at hm; cases hm
          · exact ⟨rfl, hm⟩
        · cases hρ
      | _ => cases hρ
  | pOr p₁ p₂ ih₁ ih₂ =>
    simp only [patMatchedTy, hasTy_tyJoin_iff, ih₁, ih₂]
    constructor
    · rintro (⟨hv, ρ₁, h₁⟩ | ⟨hv, ρ₂, h₂⟩)
      · exact ⟨hv, ρ₁, by simp [evalPat, h₁]⟩
      · cases h₁ : evalPat p₁ v with
        | some ρ₁ => exact ⟨hv, ρ₁, by simp [evalPat, h₁]⟩
        | none => exact ⟨hv, ρ₂, by simp [evalPat, h₁, h₂]⟩
    · rintro ⟨hv, ρ, hρ⟩
      simp only [evalPat] at hρ
      cases h₁ : evalPat p₁ v with
      | some ρ₁ => exact Or.inl ⟨hv, ρ₁, rfl⟩
      | none => rw [h₁] at hρ; exact Or.inr ⟨hv, ρ, hρ⟩
theorem patMatchedTy_sub_scrut (p : Pat) (scrutTy : Ty) : SubTy (patMatchedTy p scrutTy) scrutTy :=
  fun v hv => ((hasTy_patMatchedTy_iff p v scrutTy).mp hv).1
theorem patMatchedTy_mono (p : Pat) {a b : Ty} (h : SubTy a b) : SubTy (patMatchedTy p a) (patMatchedTy p b) :=
  fun v hv => let ⟨ha, hex⟩ := (hasTy_patMatchedTy_iff p v a).mp hv; (hasTy_patMatchedTy_iff p v b).mpr ⟨h v ha, hex⟩
theorem evalPat_matchedTy_sound (p : Pat) (v : Val) (scrutTy : Ty) (ρ : ValEnv)
    (hv : HasTy v scrutTy) (heval : evalPat p v = some ρ) : HasTy v (patMatchedTy p scrutTy) :=
  (hasTy_patMatchedTy_iff p v scrutTy).mpr ⟨hv, ρ, heval⟩
private theorem envHasTy_merge {ρ₁ ρ₂ : ValEnv} {Γ₁ Γ₂ : TyEnv}
    (h₁ : EnvHasTy ρ₁ Γ₁) (h₂ : EnvHasTy ρ₂ Γ₂) (hdom : ∀ x, ρ₁ x = none → Γ₁ x = none) :
    EnvHasTy (mergeValEnv ρ₁ ρ₂) (mergeTyEnv Γ₁ Γ₂) := by
  intro x v hx; unfold mergeValEnv at hx; unfold mergeTyEnv
  cases hρ₁ : ρ₁ x with
  | some v₁ =>
    rw [hρ₁] at hx; injection hx with hv; subst hv
    rcases h₁ x v₁ hρ₁ with ⟨τ₁, hΓ₁, ht₁⟩; rw [hΓ₁]; exact ⟨τ₁, rfl, ht₁⟩
  | none => rw [hρ₁] at hx; rw [hdom x hρ₁]; exact h₂ x v hx
theorem evalPat_bindTy_sound (p : Pat) (v : Val) (scrutTy : Ty) (ρ : ValEnv)
    (hwf : WfPat p) (hv : HasTy v scrutTy) (heval : evalPat p v = some ρ) :
    EnvHasTy ρ (patBindTy p scrutTy) := by
  induction p generalizing v scrutTy ρ with
  | pWild => injection heval with h; subst h; intro _ _ hw; cases hw
  | pVar _ =>
    injection heval with h; subst h; intro x w hw; unfold singleValEnv at hw
    split at hw
    · rename_i hxy; injection hw with hvw; subst hvw; exact ⟨scrutTy, by simp [patBindTy, singleTyEnv, hxy], hv⟩
    · cases hw
  | pAs _ inner ih =>
    simp only [evalPat] at heval
    cases h : evalPat inner v with
    | none => simp [h] at heval
    | some ρ' =>
      rw [h] at heval; injection heval with hρ; subst hρ
      apply envHasTy_merge
      · intro x w hw; unfold singleValEnv at hw
        split at hw
        · rename_i hxy; injection hw with hvw; subst hvw
          exact ⟨patMatchedTy inner scrutTy, by simp [singleTyEnv, hxy], evalPat_matchedTy_sound inner v scrutTy ρ' hv h⟩
        · cases hw
      · exact ih v scrutTy ρ' hwf.2 hv h
      · intro x hx; unfold singleValEnv at hx
        split at hx
        · cases hx
        · rename_i hxy; simp [singleTyEnv, hxy]
  | pAtom _ =>
    cases v with
    | vAtom _ =>
      simp only [evalPat] at heval
      split at heval
      · injection heval with h; subst h; intro _ _ hw; cases hw
      · cases heval
    | _ => cases heval
  | pTag tag _ ih =>
    cases v with
    | vTag k w =>
      simp only [evalPat] at heval
      split at heval
      · rename_i hkt; have hk : k = tag := beq_iff_eq.mp hkt; subst hk
        exact ih w (extractTagPayload k scrutTy) ρ hwf (hasTy_extractTagPayload_sound k w scrutTy hv) heval
      · cases heval
    | _ => cases heval
  | pOr p₁ _ ih₁ ih₂ =>
    simp only [patBindTy]; simp only [evalPat] at heval
    cases h₁ : evalPat p₁ v with
    | some ρ₁ => rw [h₁] at heval; injection heval with hρ; subst hρ; exact envHasTy_mono (ih₁ v scrutTy ρ₁ hwf.2.1 hv h₁) (envSubTy_union_left _ _)
    | none => rw [h₁] at heval; exact envHasTy_mono (ih₂ v scrutTy ρ hwf.2.2 hv heval) (envSubTy_union_right _ _)
/-- Structural tag path projection: `[]` is root scrutinee, `tag :: rest` descends into tag payload. -/
def projTagPath : List TagId → Ty → Ty
  | [], τ => τ
  | tag :: rest, τ => projTagPath rest (extractTagPayload tag τ)
/-- Predicate indicating `x` is bound at structural tag path `π` inside `p` (`[]` = root scrutinee). -/
def BoundAtPath (x : VarId) (π : List TagId) : Pat → Prop
  | .pVar y => π = [] ∧ x = y
  | .pAs y inner => (π = [] ∧ x = y) ∨ (x ≠ y ∧ BoundAtPath x π inner)
  | .pTag k inner => match π with | tag :: rest => k = tag ∧ BoundAtPath x rest inner | [] => False
  | .pOr p₁ p₂ => BoundAtPath x π p₁ ∧ BoundAtPath x π p₂
  | _ => False
theorem patBindTy_path_sub_proj (p : Pat) (π : List TagId) (scrutTy : Ty) (x : VarId) (τ : Ty)
    (hpath : BoundAtPath x π p) (hbind : patBindTy p scrutTy x = some τ) :
    SubTy τ (projTagPath π scrutTy) := by
  induction p generalizing π scrutTy τ with
  | pVar _ =>
    rcases hpath with ⟨rfl, rfl⟩
    simp only [patBindTy, singleTyEnv, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hbind
    subst hbind; exact subTy_refl scrutTy
  | pAs y inner ih =>
    simp only [patBindTy, mergeTyEnv, singleTyEnv] at hbind
    rcases hpath with ⟨rfl, rfl⟩ | ⟨hxy, hinner⟩
    · simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hbind
      subst hbind; exact patMatchedTy_sub_scrut inner scrutTy
    · simp only [beq_false_of_ne hxy, Bool.false_eq_true, ↓reduceIte] at hbind
      exact ih π scrutTy τ hinner hbind
  | pTag k _ ih =>
    cases π with
    | nil => cases hpath
    | cons tag rest => rcases hpath with ⟨rfl, hinner⟩; exact ih rest (extractTagPayload k scrutTy) τ hinner hbind
  | pOr p₁ p₂ ih₁ ih₂ =>
    simp only [patBindTy, unionTyEnv] at hbind
    cases h₁ : patBindTy p₁ scrutTy x with
    | some τ₁ =>
      cases h₂ : patBindTy p₂ scrutTy x with
      | some τ₂ => rw [h₁, h₂] at hbind; injection hbind with hτ; subst hτ; exact tyJoin_sub_lub (ih₁ π scrutTy τ₁ hpath.1 h₁) (ih₂ π scrutTy τ₂ hpath.2 h₂)
      | none => rw [h₁, h₂] at hbind; injection hbind with hτ; subst hτ; exact ih₁ π scrutTy τ₁ hpath.1 h₁
    | none =>
      cases h₂ : patBindTy p₂ scrutTy x with
      | some τ₂ => rw [h₁, h₂] at hbind; injection hbind with hτ; subst hτ; exact ih₂ π scrutTy τ₂ hpath.2 h₂
      | none => rw [h₁, h₂] at hbind; cases hbind
  | _ => cases hpath
/-- Corollary: Every root-bound variable's narrowed type is a sound subtype of `scrutTy`. -/
theorem patBindTy_root_sub_scrut (p : Pat) (scrutTy : Ty) (x : VarId) (τ : Ty) (hroot : BoundAtPath x [] p) (hbind : patBindTy p scrutTy x = some τ) : SubTy τ scrutTy :=
  patBindTy_path_sub_proj p [] scrutTy x τ hroot hbind

/-! ## 3. Guard Clauses and Guard Narrowing Soundness -/
inductive Guard where
  | gTrue | gFalse | gHasTy (x : VarId) (ty : Ty) | gNotAtom (x : VarId) (a : TagId)
  | gAnd (g₁ g₂ : Guard) | gOr (g₁ g₂ : Guard)
  deriving DecidableEq, Repr
def evalGuard : Guard → ValEnv → Bool
  | .gTrue, _ => true
  | .gFalse, _ => false
  | .gHasTy x τ, ρ => match ρ x with | some v => hasTyBool v τ | none => false
  | .gNotAtom x a, ρ => match ρ x with | some (.vAtom b) => b != a | some _ => true | none => false
  | .gAnd g₁ g₂, ρ => evalGuard g₁ ρ && evalGuard g₂ ρ
  | .gOr g₁ g₂, ρ => evalGuard g₁ ρ || evalGuard g₂ ρ
def updateTyEnv (Γ : TyEnv) (x : VarId) (f : Ty → Ty) : TyEnv :=
  fun y => if y == x then (Γ y).map f else Γ y
def botTyEnv (Γ : TyEnv) : TyEnv := fun y => (Γ y).map (fun _ => .tBot)
def narrowByGuard : Guard → TyEnv → TyEnv
  | .gTrue, Γ => Γ
  | .gFalse, Γ => botTyEnv Γ
  | .gHasTy x τ, Γ => updateTyEnv Γ x (fun t => tyMeet t τ)
  | .gNotAtom x a, Γ => updateTyEnv Γ x (fun t => tySubtractAtom t a)
  | .gAnd g₁ g₂, Γ => narrowByGuard g₂ (narrowByGuard g₁ Γ)
  | .gOr g₁ g₂, Γ => unionTyEnv (narrowByGuard g₁ Γ) (narrowByGuard g₂ Γ)
private theorem updateTyEnv_sound {ρ : ValEnv} {Γ : TyEnv} {y : VarId} {f : Ty → Ty}
    (hρ : EnvHasTy ρ Γ) (hf : ∀ v t, ρ y = some v → HasTy v t → HasTy v (f t)) :
    EnvHasTy ρ (updateTyEnv Γ y f) := by
  intro x v hx; unfold updateTyEnv
  by_cases hxy : x = y
  · subst hxy; simp only [beq_self_eq_true, ↓reduceIte]
    rcases hρ x v hx with ⟨t, hΓ, hvt⟩; rw [hΓ]; exact ⟨f t, rfl, hf v t hx hvt⟩
  · simp only [beq_false_of_ne hxy, Bool.false_eq_true, ↓reduceIte]; exact hρ x v hx
private theorem updateTyEnv_sub (Γ : TyEnv) (y : VarId) {f : Ty → Ty} (hf : ∀ t, SubTy (f t) t) :
    EnvSubTy (updateTyEnv Γ y f) Γ := by
  intro x τ hx; unfold updateTyEnv at hx
  by_cases hxy : x = y
  · subst hxy; simp only [beq_self_eq_true, ↓reduceIte] at hx
    cases hΓ : Γ x with
    | none => rw [hΓ] at hx; cases hx
    | some t => rw [hΓ] at hx; injection hx with hτ; subst hτ; exact ⟨t, rfl, hf t⟩
  · simp only [beq_false_of_ne hxy, Bool.false_eq_true, ↓reduceIte] at hx; exact ⟨τ, hx, subTy_refl τ⟩
theorem narrowByGuard_sound (g : Guard) (ρ : ValEnv) (Γ : TyEnv)
    (hρ : EnvHasTy ρ Γ) (hg : evalGuard g ρ = true) : EnvHasTy ρ (narrowByGuard g Γ) := by
  induction g generalizing Γ with
  | gTrue => exact hρ
  | gFalse => simp [evalGuard] at hg
  | gHasTy _ τ =>
    exact updateTyEnv_sound hρ (fun v t hy hvt => by
      simp only [evalGuard, hy] at hg; exact (hasTy_tyMeet_iff v t τ).mpr ⟨hvt, (hasTyBool_iff v τ).mp hg⟩)
  | gNotAtom _ a =>
    exact updateTyEnv_sound hρ (fun v t hy hvt => by
      simp only [evalGuard, hy] at hg
      have hne : v ≠ .vAtom a := by
        cases v with
        | vAtom _ => simp only [bne_iff_ne, ne_eq] at hg; intro heq; injection heq with hba; exact hg hba
        | _ => intro heq; cases heq
      exact hasTy_tySubtractAtom_sound v t a hvt hne)
  | gAnd _ _ ih₁ ih₂ =>
    simp only [evalGuard, Bool.and_eq_true] at hg; exact ih₂ _ (ih₁ Γ hρ hg.1) hg.2
  | gOr _ _ ih₁ ih₂ =>
    simp only [evalGuard, Bool.or_eq_true] at hg
    exact hg.elim (fun h₁ => envHasTy_mono (ih₁ Γ hρ h₁) (envSubTy_union_left _ _))
                  (fun h₂ => envHasTy_mono (ih₂ Γ hρ h₂) (envSubTy_union_right _ _))
theorem narrowByGuard_sub_env (g : Guard) (Γ : TyEnv) : EnvSubTy (narrowByGuard g Γ) Γ := by
  induction g generalizing Γ with
  | gTrue => intro x τ hx; exact ⟨τ, hx, subTy_refl τ⟩
  | gFalse =>
    intro x τ hx; unfold narrowByGuard botTyEnv at hx
    cases hΓ : Γ x with
    | none => rw [hΓ] at hx; cases hx
    | some t => rw [hΓ] at hx; injection hx with hτ; subst hτ; exact ⟨t, rfl, subTy_bot t⟩
  | gHasTy y ty => exact updateTyEnv_sub Γ y (fun t => tyMeet_sub_left t ty)
  | gNotAtom y a => exact updateTyEnv_sub Γ y (fun t => tySubtractAtom_sub t a)
  | gAnd _ _ ih₁ ih₂ =>
    intro x τ₂ hx; rcases ih₂ _ x τ₂ hx with ⟨τ₁, h₁, hs₂⟩; rcases ih₁ Γ x τ₁ h₁ with ⟨τ₀, h₀, hs₁⟩
    exact ⟨τ₀, h₀, subTy_trans hs₂ hs₁⟩
  | gOr g₁ g₂ ih₁ ih₂ =>
    intro x τ hx; unfold narrowByGuard unionTyEnv at hx
    cases h₁ : narrowByGuard g₁ Γ x with
    | some τ₁ =>
      cases h₂ : narrowByGuard g₂ Γ x with
      | some τ₂ =>
        rw [h₁, h₂] at hx; injection hx with hτ; subst hτ
        rcases ih₁ Γ x τ₁ h₁ with ⟨τ₀, hΓ, hs₁⟩; rcases ih₂ Γ x τ₂ h₂ with ⟨τ₀', hΓ', hs₂⟩
        rw [hΓ] at hΓ'; injection hΓ' with heq; subst heq; exact ⟨τ₀, hΓ, tyJoin_sub_lub hs₁ hs₂⟩
      | none => rw [h₁, h₂] at hx; injection hx with hτ; subst hτ; exact ih₁ Γ x τ₁ h₁
    | none =>
      cases h₂ : narrowByGuard g₂ Γ x with
      | some τ₂ => rw [h₁, h₂] at hx; injection hx with hτ; subst hτ; exact ih₂ Γ x τ₂ h₂
      | none => rw [h₁, h₂] at hx; cases hx
theorem pat_and_guard_path_sub_proj (p : Pat) (g : Guard) (π : List TagId) (scrutTy : Ty) (x : VarId) (τ : Ty)
    (hpath : BoundAtPath x π p) (hbind : narrowByGuard g (patBindTy p scrutTy) x = some τ) :
    SubTy τ (projTagPath π scrutTy) :=
  let ⟨τ₀, h₀, hsub⟩ := narrowByGuard_sub_env g (patBindTy p scrutTy) x τ hbind
  subTy_trans hsub (patBindTy_path_sub_proj p π scrutTy x τ₀ hpath h₀)
theorem pat_and_guard_exec_sound (p : Pat) (g : Guard) (v : Val) (scrutTy : Ty) (ρ : ValEnv)
    (hwf : WfPat p) (hv : HasTy v scrutTy) (hpat : evalPat p v = some ρ) (hguard : evalGuard g ρ = true) :
    HasTy v (patMatchedTy p scrutTy) ∧ EnvHasTy ρ (narrowByGuard g (patBindTy p scrutTy)) :=
  ⟨evalPat_matchedTy_sound p v scrutTy ρ hv hpat,
   narrowByGuard_sound g ρ (patBindTy p scrutTy) (evalPat_bindTy_sound p v scrutTy ρ hwf hv hpat) hguard⟩

/-! ## 4. Or-Pattern Desugaring & Match-Arm Compilation Soundness -/
def IsOrFree : Pat → Prop
  | .pWild | .pVar _ | .pAtom _ => True
  | .pAs _ inner | .pTag _ inner => IsOrFree inner
  | .pOr _ _ => False
def compileOrPat : Pat → List Pat
  | .pWild => [.pWild] | .pVar x => [.pVar x] | .pAtom a => [.pAtom a]
  | .pAs x inner => (compileOrPat inner).map (Pat.pAs x)
  | .pTag tag inner => (compileOrPat inner).map (Pat.pTag tag)
  | .pOr p₁ p₂ => compileOrPat p₁ ++ compileOrPat p₂
def evalPatList : List Pat → Val → Option ValEnv
  | [], _ => none
  | q :: qs, v => match evalPat q v with | some ρ => some ρ | none => evalPatList qs v
theorem compileOrPat_orFree (p : Pat) : ∀ q ∈ compileOrPat p, IsOrFree q := by
  induction p with
  | pWild | pVar _ | pAtom _ => intro q hq; simp [compileOrPat] at hq; subst hq; trivial
  | pAs _ _ ih | pTag _ _ ih =>
    intro q hq; simp only [compileOrPat, List.mem_map] at hq; rcases hq with ⟨q', hq', rfl⟩; exact ih q' hq'
  | pOr _ _ ih₁ ih₂ =>
    intro q hq; simp only [compileOrPat, List.mem_append] at hq; exact hq.elim (ih₁ q) (ih₂ q)
theorem compileOrPat_vars_and_wf (p : Pat) (hwf : WfPat p) :
    ∀ q ∈ compileOrPat p, sameVarSet (patVars q) (patVars p) ∧ WfPat q := by
  induction p with
  | pWild | pVar _ | pAtom _ =>
    intro q hq; simp [compileOrPat] at hq; subst hq; exact ⟨fun _ => Iff.rfl, trivial⟩
  | pAs x _ ih =>
    intro q hq; simp only [compileOrPat, List.mem_map] at hq; rcases hq with ⟨q', hq', rfl⟩
    rcases ih hwf.2 q' hq' with ⟨hvs, hwf'⟩
    exact ⟨fun y => by simp only [patVars, List.mem_cons, hvs y], fun hm => hwf.1 ((hvs x).mp hm), hwf'⟩
  | pTag _ _ ih =>
    intro q hq; simp only [compileOrPat, List.mem_map] at hq; rcases hq with ⟨q', hq', rfl⟩; exact ih hwf q' hq'
  | pOr _ _ ih₁ ih₂ =>
    intro q hq; simp only [compileOrPat, List.mem_append] at hq
    rcases hq with h₁ | h₂
    · exact ih₁ hwf.2.1 q h₁
    · rcases ih₂ hwf.2.2 q h₂ with ⟨hv₂, hw₂⟩; exact ⟨fun y => (hv₂ y).trans (hwf.1 y).symm, hw₂⟩
private theorem evalPatList_append (qs₁ qs₂ : List Pat) (v : Val) :
    evalPatList (qs₁ ++ qs₂) v = match evalPatList qs₁ v with | some ρ => some ρ | none => evalPatList qs₂ v := by
  induction qs₁ with
  | nil => rfl
  | cons q _ ih => simp only [List.cons_append, evalPatList]; cases evalPat q v with | some _ => rfl | none => exact ih
private theorem evalPatList_map_as (x : VarId) (qs : List Pat) (v : Val) :
    evalPatList (qs.map (Pat.pAs x)) v =
      match evalPatList qs v with | some ρ => some (mergeValEnv (singleValEnv x v) ρ) | none => none := by
  induction qs with
  | nil => rfl
  | cons q _ ih => simp only [List.map_cons, evalPatList, evalPat]; cases evalPat q v with | some _ => rfl | none => exact ih
private theorem evalPatList_map_tag (tag : TagId) (qs : List Pat) (v : Val) :
    evalPatList (qs.map (Pat.pTag tag)) v =
      match v with | .vTag k w => if k == tag then evalPatList qs w else none | _ => none := by
  induction qs with
  | nil => cases v with | vTag k _ => by_cases h : k == tag <;> simp [evalPatList, h] | _ => rfl
  | cons q _ ih =>
    cases v with
    | vTag k w =>
      simp only [List.map_cons, evalPatList, evalPat]
      by_cases h : k == tag
      · simp only [h, ↓reduceIte]; cases evalPat q w with | some _ => rfl | none => simpa [h] using ih
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; simpa [h] using ih
    | _ => simp [List.map_cons, evalPatList, evalPat, ih]
theorem compileOrPat_eval_eq (p : Pat) (v : Val) : evalPat p v = evalPatList (compileOrPat p) v := by
  induction p generalizing v with
  | pWild | pVar _ => rfl
  | pAs _ _ ih => simp only [compileOrPat, evalPatList_map_as, evalPat, ih v]
  | pAtom _ => cases v <;> simp [compileOrPat, evalPatList, evalPat] <;> split <;> rfl
  | pTag _ _ ih => simp only [compileOrPat, evalPatList_map_tag]; cases v with | vTag _ w => simp only [evalPat, ih w] | _ => rfl
  | pOr _ _ ih₁ ih₂ => simp only [compileOrPat, evalPatList_append, evalPat, ih₁ v, ih₂ v]
private theorem evalPat_of_mem_compileOrPat (p q : Pat) (v : Val) (ρ : ValEnv)
    (hq : q ∈ compileOrPat p) (heval : evalPat q v = some ρ) : ∃ ρ', evalPat p v = some ρ' := by
  have hmem : ∀ qs, q ∈ qs → evalPat q v = some ρ → ∃ ρ', evalPatList qs v = some ρ' := by
    intro qs hmq hqev; induction qs with
    | nil => cases hmq
    | cons r _ ih =>
      simp only [evalPatList]
      cases hr : evalPat r v with
      | some ρr => exact ⟨ρr, rfl⟩
      | none =>
        rcases List.mem_cons.mp hmq with rfl | htail
        · rw [hr] at hqev; cases hqev
        · exact ih htail
  rw [compileOrPat_eval_eq]; exact hmem (compileOrPat p) hq heval
theorem compileOrPat_matchedTy_sub (p : Pat) (scrutTy : Ty) :
    ∀ q ∈ compileOrPat p, SubTy (patMatchedTy q scrutTy) (patMatchedTy p scrutTy) := by
  intro q hq v hv
  rcases (hasTy_patMatchedTy_iff q v scrutTy).mp hv with ⟨hvs, ρ, hρ⟩
  rcases evalPat_of_mem_compileOrPat p q v ρ hq hρ with ⟨ρ', hρ'⟩
  exact (hasTy_patMatchedTy_iff p v scrutTy).mpr ⟨hvs, ρ', hρ'⟩
theorem compileOrPat_bindTy_sub (p : Pat) (scrutTy : Ty) :
    ∀ q ∈ compileOrPat p, EnvSubTy (patBindTy q scrutTy) (patBindTy p scrutTy) := by
  induction p generalizing scrutTy with
  | pWild | pVar _ | pAtom _ => intro q hq; simp [compileOrPat] at hq; subst hq; exact fun _ τ h => ⟨τ, h, subTy_refl τ⟩
  | pAs x inner ih =>
    intro q hq; simp only [compileOrPat, List.mem_map] at hq; rcases hq with ⟨q', hq', rfl⟩
    intro y τ hy; simp only [patBindTy, mergeTyEnv, singleTyEnv] at hy ⊢
    by_cases hyx : y = x
    · subst hyx; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hy ⊢; subst hy
      exact ⟨patMatchedTy inner scrutTy, rfl, compileOrPat_matchedTy_sub inner scrutTy q' hq'⟩
    · simp only [beq_false_of_ne hyx, Bool.false_eq_true, ↓reduceIte] at hy ⊢; exact ih scrutTy q' hq' y τ hy
  | pTag tag _ ih =>
    intro q hq; simp only [compileOrPat, List.mem_map] at hq; rcases hq with ⟨q', hq', rfl⟩; exact ih (extractTagPayload tag scrutTy) q' hq'
  | pOr p₁ p₂ ih₁ ih₂ =>
    intro q hq; simp only [compileOrPat, List.mem_append] at hq
    rcases hq with h₁ | h₂
    · intro x τ hx; rcases ih₁ scrutTy q h₁ x τ hx with ⟨τ₁, hτ₁, hs₁⟩
      rcases envSubTy_union_left (patBindTy p₁ scrutTy) (patBindTy p₂ scrutTy) x τ₁ hτ₁ with ⟨τ₂, hτ₂, hs₂⟩; exact ⟨τ₂, hτ₂, subTy_trans hs₁ hs₂⟩
    · intro x τ hx; rcases ih₂ scrutTy q h₂ x τ hx with ⟨τ₁, hτ₁, hs₁⟩
      rcases envSubTy_union_right (patBindTy p₁ scrutTy) (patBindTy p₂ scrutTy) x τ₁ hτ₁ with ⟨τ₂, hτ₂, hs₂⟩; exact ⟨τ₂, hτ₂, subTy_trans hs₁ hs₂⟩

/-! ## 5. Match-Arm Residual Narrowing & End-to-End Compilation Soundness -/
structure MatchArm where
  armId : Nat
  pat   : Pat
  guard : Guard
  deriving DecidableEq, Repr
structure CompiledArm where
  armId : Nat
  pat   : Pat
  guard : Guard
  deriving DecidableEq, Repr
def compileArm (arm : MatchArm) : List CompiledArm :=
  (compileOrPat arm.pat).map (fun q => { armId := arm.armId, pat := q, guard := arm.guard })
def compileMatch (arms : List MatchArm) : List CompiledArm := arms.flatMap compileArm
def patResidualTy : Pat → Ty → Ty
  | .pWild, _ | .pVar _, _ => .tBot
  | .pAs _ inner, τ => patResidualTy inner τ
  | .pAtom a, τ => tySubtractAtom τ a
  | .pOr p₁ p₂, τ => patResidualTy p₂ (patResidualTy p₁ τ)
  | _, τ => τ
def armResidualTy (arm : MatchArm) (scrutTy : Ty) : Ty :=
  match arm.guard with | .gTrue => patResidualTy arm.pat scrutTy | _ => scrutTy
theorem patResidualTy_sub (p : Pat) (τ : Ty) : SubTy (patResidualTy p τ) τ := by
  induction p generalizing τ with
  | pWild | pVar _ => exact subTy_bot τ
  | pAs _ _ ih => exact ih τ
  | pAtom a => exact tySubtractAtom_sub τ a
  | pOr p₁ _ ih₁ ih₂ => exact subTy_trans (ih₂ (patResidualTy p₁ τ)) (ih₁ τ)
  | _ => exact subTy_refl τ
theorem patResidualTy_sound (p : Pat) (v : Val) (τ : Ty) (hv : HasTy v τ) (hfail : evalPat p v = none) :
    HasTy v (patResidualTy p τ) := by
  induction p generalizing τ with
  | pWild | pVar _ => simp [evalPat] at hfail
  | pAs _ inner ih =>
    simp only [evalPat] at hfail
    cases h : evalPat inner v with | some _ => simp [h] at hfail | none => exact ih τ hv h
  | pAtom a => apply hasTy_tySubtractAtom_sound v τ a hv; intro heq; subst heq; simp [evalPat] at hfail
  | pOr p₁ _ ih₁ ih₂ =>
    simp only [evalPat] at hfail
    cases h₁ : evalPat p₁ v with
    | some _ => simp [h₁] at hfail
    | none => rw [h₁] at hfail; exact ih₂ (patResidualTy p₁ τ) (ih₁ τ hv h₁) hfail
  | _ => exact hv
theorem armResidualTy_sub (arm : MatchArm) (scrutTy : Ty) : SubTy (armResidualTy arm scrutTy) scrutTy := by
  unfold armResidualTy; cases arm.guard with | gTrue => exact patResidualTy_sub arm.pat scrutTy | _ => exact subTy_refl scrutTy
def evalCompiledArms : List CompiledArm → Val → Option (Nat × Pat × Guard × ValEnv)
  | [], _ => none
  | c :: cs, v =>
    match evalPat c.pat v with
    | some ρ => if evalGuard c.guard ρ then some (c.armId, c.pat, c.guard, ρ) else evalCompiledArms cs v
    | none => evalCompiledArms cs v
def evalMatchBT : List MatchArm → Val → Option (Nat × Pat × Guard × ValEnv)
  | [], _ => none
  | arm :: rest, v => match evalCompiledArms (compileArm arm) v with | some res => some res | none => evalMatchBT rest v
/-- Committed first-match-then-guard semantics (contrasted with backtracking compilation in Negative 8). -/
def evalMatchCommitted : List MatchArm → Val → Option (Nat × ValEnv)
  | [], _ => none
  | arm :: rest, v =>
    match evalPat arm.pat v with
    | some ρ => if evalGuard arm.guard ρ then some (arm.armId, ρ) else evalMatchCommitted rest v
    | none => evalMatchCommitted rest v
private theorem evalCompiledArms_append (cs₁ cs₂ : List CompiledArm) (v : Val) :
    evalCompiledArms (cs₁ ++ cs₂) v =
      match evalCompiledArms cs₁ v with | some res => some res | none => evalCompiledArms cs₂ v := by
  induction cs₁ with
  | nil => rfl
  | cons c _ ih =>
    simp only [List.cons_append, evalCompiledArms]
    cases evalPat c.pat v with
    | none => exact ih
    | some ρ => by_cases hg : evalGuard c.guard ρ = true <;> simp [hg, ih]
theorem compileMatch_evalBT_eq (arms : List MatchArm) (v : Val) :
    evalMatchBT arms v = evalCompiledArms (compileMatch arms) v := by
  induction arms with
  | nil => rfl
  | cons _ _ ih => simp only [evalMatchBT, compileMatch, List.flatMap_cons, evalCompiledArms_append, ih]
theorem armResidualTy_sound (arm : MatchArm) (v : Val) (scrutTy : Ty)
    (hv : HasTy v scrutTy) (hfail : evalCompiledArms (compileArm arm) v = none) :
    HasTy v (armResidualTy arm scrutTy) := by
  unfold armResidualTy
  cases hg : arm.guard with
  | gTrue =>
    apply patResidualTy_sound arm.pat v scrutTy hv
    rw [compileOrPat_eval_eq]
    have hnone : ∀ qs,
        evalCompiledArms (qs.map (fun q => { armId := arm.armId, pat := q, guard := .gTrue })) v = none →
        evalPatList qs v = none := by
      intro qs hq; induction qs with
      | nil => rfl
      | cons q _ ih =>
        simp only [List.map_cons, evalCompiledArms, evalGuard, ↓reduceIte] at hq; simp only [evalPatList]
        cases hp : evalPat q v with | some _ => rw [hp] at hq; cases hq | none => rw [hp] at hq; exact ih hq
    unfold compileArm at hfail; rw [hg] at hfail; exact hnone (compileOrPat arm.pat) hfail
  | _ => exact hv
private theorem evalCompiledArm_witness (arm : MatchArm) (v : Val) (aid : Nat) (q : Pat) (g : Guard) (ρ : ValEnv)
    (hres : evalCompiledArms (compileArm arm) v = some (aid, q, g, ρ)) :
    aid = arm.armId ∧ g = arm.guard ∧ q ∈ compileOrPat arm.pat ∧
      evalPat q v = some ρ ∧ evalGuard arm.guard ρ = true := by
  unfold compileArm at hres; generalize hqs : compileOrPat arm.pat = qs at hres ⊢; clear hqs
  induction qs with
  | nil => simp [evalCompiledArms] at hres
  | cons r _ ih =>
    simp only [List.map_cons, evalCompiledArms] at hres
    cases hp : evalPat r v with
    | none => simp only [hp] at hres; rcases ih hres with ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, List.mem_cons_of_mem r h3, h4, h5⟩
    | some ρ' =>
      simp only [hp] at hres
      cases hg : evalGuard arm.guard ρ' with
      | true =>
        simp only [hg, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hres
        rcases hres with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, List.mem_cons_self, hp, hg⟩
      | false =>
        simp only [hg, Bool.false_eq_true, ↓reduceIte] at hres
        rcases ih hres with ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, List.mem_cons_of_mem r h3, h4, h5⟩
/-- End-to-End Compiled Match Path Narrowing Soundness: on every matching execution path of a
    compiled match expression, the matched value and every bound variable inhabit their narrowed
    types, and every root-bound variable's narrowed type is a sound subtype of `scrutTy`. -/
theorem compiledMatch_path_narrow_sound (arms : List MatchArm) (v : Val) (scrutTy : Ty)
    (aid : Nat) (q : Pat) (g : Guard) (ρ : ValEnv)
    (hwf : ∀ arm ∈ arms, WfPat arm.pat) (hv : HasTy v scrutTy)
    (hexec : evalCompiledArms (compileMatch arms) v = some (aid, q, g, ρ)) :
    ∃ effTy, SubTy effTy scrutTy ∧ IsOrFree q ∧ HasTy v (patMatchedTy q effTy) ∧
      SubTy (patMatchedTy q effTy) scrutTy ∧ EnvHasTy ρ (narrowByGuard g (patBindTy q effTy)) ∧
      (∀ x τ, BoundAtPath x [] q → narrowByGuard g (patBindTy q effTy) x = some τ → SubTy τ scrutTy) := by
  rw [← compileMatch_evalBT_eq] at hexec
  induction arms generalizing scrutTy with
  | nil => simp [evalMatchBT] at hexec
  | cons arm rest ih =>
    simp only [evalMatchBT] at hexec
    cases hfirst : evalCompiledArms (compileArm arm) v with
    | some res =>
      rw [hfirst] at hexec; injection hexec with hres; subst hres
      rcases evalCompiledArm_witness arm v aid q g ρ hfirst with ⟨_, rfl, hqmem, hqev, hgev⟩
      have hwf_q := (compileOrPat_vars_and_wf arm.pat (hwf arm List.mem_cons_self) q hqmem).2
      exact ⟨scrutTy, subTy_refl scrutTy, compileOrPat_orFree arm.pat q hqmem,
        evalPat_matchedTy_sound q v scrutTy ρ hv hqev, patMatchedTy_sub_scrut q scrutTy,
        narrowByGuard_sound arm.guard ρ (patBindTy q scrutTy) (evalPat_bindTy_sound q v scrutTy ρ hwf_q hv hqev) hgev,
        fun x τ hroot hbind => pat_and_guard_path_sub_proj q arm.guard [] scrutTy x τ hroot hbind⟩
    | none =>
      rw [hfirst] at hexec
      have hsub_res := armResidualTy_sub arm scrutTy
      rcases ih (armResidualTy arm scrutTy) (fun a ha => hwf a (List.mem_cons_of_mem arm ha))
        (armResidualTy_sound arm v scrutTy hv hfirst) hexec with
        ⟨effTy, hsub_eff, horfree, hmatch, hsub_match, henv, hroot_sub⟩
      exact ⟨effTy, subTy_trans hsub_eff hsub_res, horfree, hmatch, subTy_trans hsub_match hsub_res, henv,
        fun x τ hr hb => subTy_trans (hroot_sub x τ hr hb) hsub_res⟩

/-! ## 6. Negative Counterexamples & Rejection Properties -/
theorem neg_unbalanced_or_pattern_rejected : ¬ WfPat (.pOr (.pVar 0) (.pVar 1)) := by
  intro h; have hmem : (0 : VarId) ∈ patVars (.pVar 1) := (h.1 0).mp (by simp [patVars]); simp [patVars] at hmem
theorem neg_duplicate_as_var_rejected : ¬ WfPat (.pAs 0 (.pVar 0)) :=
  fun h => h.1 (by simp [patVars])
theorem neg_guarded_arm_subtract_unsound :
    let scrutTy := Ty.tUnion (.tAtom 0) (.tAtom 1)
    let arm : MatchArm := { armId := 0, pat := .pAtom 0, guard := .gFalse }
    HasTy (.vAtom 0) scrutTy ∧ evalCompiledArms (compileArm arm) (.vAtom 0) = none ∧
    ¬ HasTy (.vAtom 0) (patResidualTy arm.pat scrutTy) ∧ HasTy (.vAtom 0) (armResidualTy arm scrutTy) := by
  refine ⟨Or.inl rfl, rfl, ?_, Or.inl rfl⟩; simp [patResidualTy, tySubtractAtom, tyJoin, HasTy]
theorem neg_or_pattern_lhs_only_unsound :
    let scrutTy := Ty.tUnion (.tAtom 0) (.tAtom 1)
    let p₁ := Pat.pAs 0 (.pAtom 0)
    let p₂ := Pat.pAs 0 (.pAtom 1)
    ∃ ρ, evalPat (.pOr p₁ p₂) (.vAtom 1) = some ρ ∧
      ¬ EnvHasTy ρ (patBindTy p₁ scrutTy) ∧ EnvHasTy ρ (patBindTy (.pOr p₁ p₂) scrutTy) := by
  refine ⟨mergeValEnv (singleValEnv 0 (.vAtom 1)) emptyValEnv, rfl, ?_, ?_⟩
  · intro hbad; rcases hbad 0 (.vAtom 1) rfl with ⟨τ, hτ, hv⟩
    simp [patBindTy, mergeTyEnv, singleTyEnv, patMatchedTy, tyMeet, tyJoin] at hτ; subst hτ; simp [HasTy] at hv
  · exact evalPat_bindTy_sound (.pOr (.pAs 0 (.pAtom 0)) (.pAs 0 (.pAtom 1))) (.vAtom 1)
      (.tUnion (.tAtom 0) (.tAtom 1)) _
      ⟨fun _ => by simp [patVars], ⟨by simp [patVars], trivial⟩, ⟨by simp [patVars], trivial⟩⟩
      (Or.inr rfl) rfl
theorem neg_contradictory_guard_bot_unsat :
    let g := Guard.gAnd (.gHasTy 0 (.tAtom 0)) (.gHasTy 0 (.tAtom 1))
    narrowByGuard g (singleTyEnv 0 .tAny) 0 = some .tBot ∧ ∀ ρ, evalGuard g ρ = false := by
  refine ⟨by simp [narrowByGuard, updateTyEnv, singleTyEnv, tyMeet], fun ρ => ?_⟩
  simp only [evalGuard]; cases ρ 0 with | none => rfl | some v => cases v with | vAtom a => cases a <;> simp [hasTyBool] | _ => rfl
theorem neg_dead_tag_arm_unreachable :
    patMatchedTy (.pTag 1 (.pVar 0)) (.tTag 2 (.tAtom 0)) = .tBot ∧
    ∀ v, HasTy v (.tTag 2 (.tAtom 0)) → evalPat (.pTag 1 (.pVar 0)) v = none :=
  ⟨rfl, fun v hv => by cases v with | vTag _ _ => rcases hv with ⟨rfl, _⟩; rfl | _ => simp [HasTy] at hv⟩
theorem neg_guard_failure_blocks_arm :
    let arm : MatchArm := { armId := 7, pat := .pVar 0, guard := .gHasTy 0 (.tAtom 1) }
    evalPat arm.pat (.vAtom 0) = some (singleValEnv 0 (.vAtom 0)) ∧
    evalCompiledArms (compileArm arm) (.vAtom 0) = none :=
  ⟨rfl, rfl⟩
/-- Negative 8: Overlapping guarded or-pattern divergence — committed first-match fails on `Tag 1 (:0)`
    whereas backtracking compilation tries the second branch (`Tag 1 (x)`), matching with `x = :0`. -/
theorem neg_overlapping_or_guard_backtrack_diverges :
    let arm : MatchArm :=
      { armId := 1, pat := .pOr (.pVar 0) (.pTag 1 (.pVar 0)), guard := .gHasTy 0 (.tAtom 0) }
    let v := Val.vTag 1 (.vAtom 0)
    evalMatchCommitted [arm] v = none ∧
    evalCompiledArms (compileMatch [arm]) v = some (1, .pTag 1 (.pVar 0), arm.guard, singleValEnv 0 (.vAtom 0)) :=
  ⟨rfl, rfl⟩

end ZedVerify.Stage1MatchArmPatternNarrowSound
