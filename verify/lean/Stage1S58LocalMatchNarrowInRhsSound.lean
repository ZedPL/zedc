/-
  Wave 57b — Stage 1 S58 Local Binding Match-Arm Atom Narrowing &
  Collection-Only `in` / `not in` RHS Soundness
  (`verify/lean/Stage1S58LocalMatchNarrowInRhsSound.lean`).
  Formalizes Stage 1 S58:
  1. Local variable bindings `x : T | F` are refined across `match` arms
     identically to parameters (`BindOrigin.localVar` vs `BindOrigin.param`),
     removing matched failure atoms from subsequent arm bindings and from
     post-match expressions when failure arms diverge.
  2. `in` / `not in` RHS type discipline accepts ONLY `Array`, `Set`, `Map`,
     `Range`, and `IntervalSet`, rejecting all tuples, scalars, and unnarrowed
     union bindings containing residual failure atoms.
  3. End-to-end integration proving that S58 local match-arm and post-match
     narrowing unlocks total, non-stuck `in` / `not in` evaluation, paired with
     negative-control counterexamples for pre-S58 bugs.
-/

namespace ZedVerify.Stage1S58LocalMatchNarrowInRhsSound

/-! ## 1. Core Types, Failure Atoms, Values, and Environments -/
abbrev Var := Nat
abbrev AtomId := Nat
inductive PrimTy where
  | pInt | pBool | pStr | pFloat | pStruct (id : Nat)
  deriving DecidableEq, Repr

/-- Non-failure payload types `T`, cleanly distinguishing collections from tuples/scalars. -/
inductive BaseTy where
  | prim (p : PrimTy)
  | tTuple (fields : List PrimTy)
  | tArray (elem : PrimTy)
  | tSet (elem : PrimTy)
  | tMap (key val : PrimTy)
  | tRange
  | tIntervalSet
  deriving DecidableEq, Repr

/-- Union type `T | F` combining an optional payload type `T` with failure atoms `F`. -/
structure UnionTy where
  payload : Option BaseTy
  atoms   : List AtomId
  deriving DecidableEq, Repr
inductive BindOrigin where | param | localVar deriving DecidableEq, Repr
structure Binding where
  origin : BindOrigin
  ty     : UnionTy
  deriving DecidableEq, Repr
inductive PrimVal where
  | pvInt (z : Int) | pvBool (b : Bool) | pvStr (s : String)
  | pvFloat (bits : UInt64) | pvStruct (id : Nat)
  deriving DecidableEq, Repr
inductive Val where
  | vPrim (p : PrimVal)
  | vTuple (fields : List PrimVal)
  | vArray (elems : List PrimVal)
  | vSet (elems : List PrimVal)
  | vMap (entries : List (PrimVal × PrimVal))
  | vRange (lo hi : Int)
  | vIntervalSet (spans : List (Int × Int))
  | vAtom (a : AtomId)
  deriving DecidableEq, Repr
def hasPrimTy : PrimVal → PrimTy → Bool
  | .pvInt _, .pInt | .pvBool _, .pBool | .pvStr _, .pStr | .pvFloat _, .pFloat => true
  | .pvStruct id₁, .pStruct id₂ => id₁ == id₂
  | _, _ => false
def hasPrimListTy : List PrimVal → List PrimTy → Bool
  | [], [] => true
  | v :: vs, t :: ts => hasPrimTy v t && hasPrimListTy vs ts
  | _, _ => false
def hasBaseTy : Val → BaseTy → Bool
  | .vPrim v, .prim t => hasPrimTy v t
  | .vTuple vs, .tTuple ts => hasPrimListTy vs ts
  | .vArray vs, .tArray t => vs.all (fun v => hasPrimTy v t)
  | .vSet vs, .tSet t => vs.all (fun v => hasPrimTy v t)
  | .vMap kvs, .tMap kt vt => kvs.all (fun kv => hasPrimTy kv.1 kt && hasPrimTy kv.2 vt)
  | .vRange _ _, .tRange => true
  | .vIntervalSet _, .tIntervalSet => true
  | _, _ => false

/-- Semantic typing relation `v : T | F`. -/
def HasUnionTy (v : Val) (u : UnionTy) : Prop :=
  match v with
  | .vAtom a => a ∈ u.atoms
  | _ => ∃ t, u.payload = some t ∧ hasBaseTy v t = true
abbrev RuntimeEnv := Var → Option Val
abbrev TyEnv := Var → Option Binding
def envUpdate {α : Type} (env : Var → Option α) (x : Var) (v : α) : Var → Option α :=
  fun y => if y == x then some v else env y
def EnvSound (renv : RuntimeEnv) (tenv : TyEnv) : Prop :=
  ∀ x b, tenv x = some b → ∃ v, renv x = some v ∧ HasUnionTy v b.ty

/-! ## 2. Union Type Narrowing Algebra -/
def UnionTy.empty : UnionTy := { payload := none, atoms := [] }
def UnionTy.pure (t : BaseTy) : UnionTy := { payload := some t, atoms := [] }
def UnionTy.removeAtom (u : UnionTy) (a : AtomId) : UnionTy :=
  { u with atoms := u.atoms.filter (fun x => x != a) }
def UnionTy.removeAtoms (u : UnionTy) (as : List AtomId) : UnionTy :=
  as.foldl UnionTy.removeAtom u
def UnionTy.removePayload (u : UnionTy) : UnionTy := { u with payload := none }
def UnionTy.join (u₁ u₂ : UnionTy) : UnionTy :=
  { payload := match u₁.payload with | some t => some t | none => u₂.payload
    atoms := u₁.atoms ++ u₂.atoms }
theorem UnionTy.not_mem_removeAtom (u : UnionTy) (a : AtomId) :
    a ∉ (u.removeAtom a).atoms := by
  simp [UnionTy.removeAtom]
theorem UnionTy.removeAtom_preserves_other (u : UnionTy) {a b : AtomId} (h : b ≠ a) :
    b ∈ (u.removeAtom a).atoms ↔ b ∈ u.atoms := by
  simp [UnionTy.removeAtom, h]
theorem UnionTy.removeAtom_preserves_payload (u : UnionTy) (a : AtomId) :
    (u.removeAtom a).payload = u.payload := rfl
theorem UnionTy.removeAtom_idempotent (u : UnionTy) (a : AtomId) :
    (u.removeAtom a).removeAtom a = u.removeAtom a := by
  cases u with | mk p xs =>
    simp only [UnionTy.removeAtom]; congr 1
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      by_cases hx : x = a
      · subst hx; simp [ih]
      · simp [hx, ih]
theorem UnionTy.removeAtom_comm (u : UnionTy) (a b : AtomId) :
    (u.removeAtom a).removeAtom b = (u.removeAtom b).removeAtom a := by
  cases u with | mk p xs =>
    simp only [UnionTy.removeAtom]; congr 1
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      by_cases ha : x = a <;> by_cases hb : x = b
      · subst ha; subst hb; simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      · subst ha
        have hnb : (x != b) = true := bne_iff_ne.mpr hb
        simp only [List.filter_cons, bne_self_eq_false, hnb, Bool.false_eq_true, ↓reduceIte]
        exact ih
      · subst hb
        have hna : (x != a) = true := bne_iff_ne.mpr ha
        simp only [List.filter_cons, bne_self_eq_false, hna, Bool.false_eq_true, ↓reduceIte]
        exact ih
      · have hna : (x != a) = true := bne_iff_ne.mpr ha
        have hnb : (x != b) = true := bne_iff_ne.mpr hb
        simp only [List.filter_cons, hna, hnb, ↓reduceIte]
        exact congrArg (List.cons x) ih
theorem UnionTy.removeAtoms_preserves_payload (u : UnionTy) (as : List AtomId) :
    (u.removeAtoms as).payload = u.payload := by
  induction as generalizing u with
  | nil => rfl
  | cons a rest ih => exact ih (u.removeAtom a)
theorem UnionTy.removeAtoms_mem_iff (u : UnionTy) (as : List AtomId) (b : AtomId) :
    b ∈ (u.removeAtoms as).atoms ↔ b ∈ u.atoms ∧ b ∉ as := by
  induction as generalizing u with
  | nil => simp [UnionTy.removeAtoms]
  | cons a rest ih =>
    simp only [UnionTy.removeAtoms, List.foldl_cons] at *
    rw [ih (u.removeAtom a)]
    by_cases hba : b = a
    · subst hba; simp [UnionTy.removeAtom]
    · simp [UnionTy.removeAtom, hba]
theorem UnionTy.not_mem_removeAtoms_of_mem (u : UnionTy) {as : List AtomId} {a : AtomId}
    (ha : a ∈ as) : a ∉ (u.removeAtoms as).atoms := by
  rw [UnionTy.removeAtoms_mem_iff]; exact fun h => h.2 ha
theorem UnionTy.removeAtoms_subset (u : UnionTy) (as : List AtomId) {b : AtomId}
    (hb : b ∈ (u.removeAtoms as).atoms) : b ∈ u.atoms :=
  ((UnionTy.removeAtoms_mem_iff u as b).mp hb).1

/-! ## 3. Match-Arm and Post-Match Narrowing Semantics -/
inductive MatchPat where | pAtom (a : AtomId) | pPayload | pWild deriving DecidableEq, Repr
structure MatchArm where
  pat      : MatchPat
  diverges : Bool
  deriving DecidableEq, Repr
def patMatchesVal : MatchPat → Val → Bool
  | .pAtom a, .vAtom a' => a == a'
  | .pAtom _, _ => false
  | .pPayload, .vAtom _ => false
  | .pPayload, _ => true
  | .pWild, _ => true
def narrowAfterMiss (u : UnionTy) : MatchPat → UnionTy
  | .pAtom a => u.removeAtom a
  | .pPayload => u.removePayload
  | .pWild => UnionTy.empty
def narrowOnHit (u : UnionTy) : MatchPat → UnionTy
  | .pAtom a => if a ∈ u.atoms then { payload := none, atoms := [a] } else UnionTy.empty
  | .pPayload => { payload := u.payload, atoms := [] }
  | .pWild => u
def narrowAfterMissList (u : UnionTy) (pats : List MatchPat) : UnionTy :=
  pats.foldl narrowAfterMiss u

/-- Post-match scrutinee type after executing `arms` in source order. -/
def postMatchNarrow (u : UnionTy) : List MatchArm → UnionTy
  | [] => u
  | arm :: rest =>
    match arm.pat with
    | .pAtom a =>
      if arm.diverges then postMatchNarrow (u.removeAtom a) rest
      else UnionTy.join (narrowOnHit u (.pAtom a)) (postMatchNarrow (u.removeAtom a) rest)
    | .pPayload =>
      if arm.diverges then postMatchNarrow u.removePayload rest
      else UnionTy.join (narrowOnHit u .pPayload) (postMatchNarrow u.removePayload rest)
    | .pWild => if arm.diverges then UnionTy.empty else u
def reachesPostMatch (v : Val) : List MatchArm → Bool
  | [] => true
  | arm :: rest => if patMatchesVal arm.pat v then !arm.diverges else reachesPostMatch v rest
theorem hasUnionTy_narrowAfterMiss_sound {v : Val} {u : UnionTy} {p : MatchPat}
    (hv : HasUnionTy v u) (hmiss : patMatchesVal p v = false) :
    HasUnionTy v (narrowAfterMiss u p) := by
  cases p with
  | pAtom a =>
    cases v with
    | vAtom a' =>
      simp only [HasUnionTy, narrowAfterMiss, UnionTy.removeAtom] at *
      simp only [patMatchesVal, beq_eq_false_iff_ne] at hmiss
      exact List.mem_filter.mpr ⟨hv, bne_iff_ne.mpr (Ne.symm hmiss)⟩
    | vPrim _ | vTuple _ | vArray _ | vSet _ | vMap _ | vRange _ _ | vIntervalSet _ => exact hv
  | pPayload =>
    cases v with
    | vAtom _ => exact hv
    | vPrim _ | vTuple _ | vArray _ | vSet _ | vMap _ | vRange _ _ | vIntervalSet _ =>
      simp [patMatchesVal] at hmiss
  | pWild => simp [patMatchesVal] at hmiss
theorem hasUnionTy_narrowOnHit_sound {v : Val} {u : UnionTy} {p : MatchPat}
    (hv : HasUnionTy v u) (hhit : patMatchesVal p v = true) :
    HasUnionTy v (narrowOnHit u p) := by
  cases p with
  | pAtom a =>
    cases v with
    | vAtom a' =>
      simp only [patMatchesVal, beq_iff_eq] at hhit; subst hhit
      simp only [HasUnionTy] at hv; simp [HasUnionTy, narrowOnHit, hv]
    | vPrim _ | vTuple _ | vArray _ | vSet _ | vMap _ | vRange _ _ | vIntervalSet _ =>
      simp [patMatchesVal] at hhit
  | pPayload =>
    cases v with
    | vAtom _ => simp [patMatchesVal] at hhit
    | vPrim _ | vTuple _ | vArray _ | vSet _ | vMap _ | vRange _ _ | vIntervalSet _ => exact hv
  | pWild => exact hv
theorem hasUnionTy_narrowAfterMissList_sound {v : Val} {u : UnionTy} {pats : List MatchPat}
    (hv : HasUnionTy v u) (hnone : ∀ p ∈ pats, patMatchesVal p v = false) :
    HasUnionTy v (narrowAfterMissList u pats) := by
  induction pats generalizing u with
  | nil => exact hv
  | cons p rest ih =>
    simp only [narrowAfterMissList, List.foldl_cons]
    exact ih (hasUnionTy_narrowAfterMiss_sound hv (hnone p List.mem_cons_self))
      (fun q hq => hnone q (List.mem_cons_of_mem p hq))
private theorem narrowAfterMiss_preserves_not_mem {u : UnionTy} {a : AtomId}
    (ha : a ∉ u.atoms) (p : MatchPat) : a ∉ (narrowAfterMiss u p).atoms := by
  cases p with
  | pAtom _ => simp only [narrowAfterMiss, UnionTy.removeAtom, List.mem_filter]; exact fun h => ha h.1
  | pPayload => exact ha
  | pWild => simp [narrowAfterMiss, UnionTy.empty]
private theorem narrowAfterMissList_preserves_not_mem {u : UnionTy} {a : AtomId}
    (ha : a ∉ u.atoms) (pats : List MatchPat) : a ∉ (narrowAfterMissList u pats).atoms := by
  induction pats generalizing u with
  | nil => exact ha
  | cons p rest ih => exact ih (narrowAfterMiss_preserves_not_mem ha p)

/-- Any failure atom matched by an earlier `pAtom a` arm is removed from subsequent arms. -/
theorem narrowAfterMissList_removes_matched_atom (u : UnionTy) {pats : List MatchPat} {a : AtomId}
    (hmem : MatchPat.pAtom a ∈ pats) : a ∉ (narrowAfterMissList u pats).atoms := by
  induction pats generalizing u with
  | nil => cases hmem
  | cons p rest ih =>
    simp only [narrowAfterMissList, List.foldl_cons]
    cases List.mem_cons.mp hmem with
    | inl h => subst h; exact narrowAfterMissList_preserves_not_mem (UnionTy.not_mem_removeAtom u a) rest
    | inr h => exact ih (narrowAfterMiss u p) h
private theorem narrowAfterMissList_atoms_subset (u : UnionTy) (pats : List MatchPat) :
    ∀ x ∈ (narrowAfterMissList u pats).atoms, x ∈ u.atoms := by
  induction pats generalizing u with
  | nil => intro x hx; exact hx
  | cons p rest ih =>
    intro x hx
    simp only [narrowAfterMissList, List.foldl_cons] at hx
    have hx' := ih (narrowAfterMiss u p) x hx
    cases p with
    | pAtom _ => exact (List.mem_filter.mp hx').1
    | pPayload => exact hx'
    | pWild => simp [narrowAfterMiss, UnionTy.empty] at hx'

/-- When every failure atom of `u` is matched by an earlier arm, subsequent arms have `atoms = []`. -/
theorem narrowAfterMissList_pure_when_all_atoms_covered (u : UnionTy) (pats : List MatchPat)
    (hcov : ∀ a ∈ u.atoms, MatchPat.pAtom a ∈ pats) :
    (narrowAfterMissList u pats).atoms = [] := by
  cases hlist : (narrowAfterMissList u pats).atoms with
  | nil => rfl
  | cons a rest =>
    have ha_in : a ∈ (narrowAfterMissList u pats).atoms := by simp [hlist]
    have ha_u : a ∈ u.atoms := narrowAfterMissList_atoms_subset u pats a ha_in
    exact False.elim (narrowAfterMissList_removes_matched_atom u (hcov a ha_u) ha_in)
theorem hasUnionTy_join_left {v : Val} {u₁ u₂ : UnionTy} (hv : HasUnionTy v u₁) :
    HasUnionTy v (UnionTy.join u₁ u₂) := by
  cases v with
  | vAtom _ => simp only [HasUnionTy, UnionTy.join, List.mem_append] at *; exact Or.inl hv
  | vPrim _ | vTuple _ | vArray _ | vSet _ | vMap _ | vRange _ _ | vIntervalSet _ =>
    rcases hv with ⟨t, ht, hbt⟩; exact ⟨t, by simp [UnionTy.join, ht], hbt⟩
theorem hasUnionTy_join_right {v : Val} {u₁ u₂ : UnionTy}
    (hcompat : ∀ t₁ t₂, u₁.payload = some t₁ → u₂.payload = some t₂ → t₁ = t₂)
    (hv : HasUnionTy v u₂) : HasUnionTy v (UnionTy.join u₁ u₂) := by
  cases v with
  | vAtom _ => simp only [HasUnionTy, UnionTy.join, List.mem_append] at *; exact Or.inr hv
  | vPrim _ | vTuple _ | vArray _ | vSet _ | vMap _ | vRange _ _ | vIntervalSet _ =>
    rcases hv with ⟨t₂, ht₂, hbt₂⟩
    cases h1 : u₁.payload with
    | none => exact ⟨t₂, by simp [UnionTy.join, h1, ht₂], hbt₂⟩
    | some t₁ =>
      have heq := hcompat t₁ t₂ h1 ht₂; subst heq
      exact ⟨t₁, by simp [UnionTy.join, h1], hbt₂⟩
private theorem postMatchNarrow_payload_sub (u : UnionTy) (arms : List MatchArm) :
    ∀ t, (postMatchNarrow u arms).payload = some t → u.payload = some t := by
  induction arms generalizing u with
  | nil => intro t ht; exact ht
  | cons arm rest ih =>
    cases arm with | mk pat div =>
      cases pat with
      | pAtom a =>
        cases div with
        | true => intro t ht; simpa [UnionTy.removeAtom] using ih (u.removeAtom a) t ht
        | false =>
          intro t ht
          simp only [postMatchNarrow, Bool.false_eq_true, ↓reduceIte, UnionTy.join] at ht
          have hnone : (narrowOnHit u (.pAtom a)).payload = none := by
            by_cases hm : a ∈ u.atoms <;> simp [narrowOnHit, UnionTy.empty, hm]
          rw [hnone] at ht
          simpa [UnionTy.removeAtom] using ih (u.removeAtom a) t ht
      | pPayload =>
        cases div with
        | true => intro t ht; have h := ih u.removePayload t ht; simp [UnionTy.removePayload] at h
        | false =>
          intro t ht
          simp only [postMatchNarrow, Bool.false_eq_true, ↓reduceIte, UnionTy.join, narrowOnHit] at ht
          cases hp : u.payload with
          | none => rw [hp] at ht; have h := ih u.removePayload t ht; simp [UnionTy.removePayload] at h
          | some t' => rw [hp] at ht; exact ht
      | pWild =>
        cases div with
        | true => intro t ht; simp [postMatchNarrow, UnionTy.empty] at ht
        | false => intro t ht; exact ht

/-- Exact post-match narrowing soundness: any value reaching post-match inhabits `postMatchNarrow`. -/
theorem hasUnionTy_postMatchNarrow_sound {v : Val} {u : UnionTy} {arms : List MatchArm}
    (hv : HasUnionTy v u) (hreach : reachesPostMatch v arms = true) :
    HasUnionTy v (postMatchNarrow u arms) := by
  induction arms generalizing u with
  | nil => exact hv
  | cons arm rest ih =>
    cases arm with | mk pat div =>
      simp only [reachesPostMatch] at hreach
      cases hmatch : patMatchesVal pat v with
      | true =>
        rw [hmatch] at hreach; simp only [↓reduceIte, Bool.not_eq_true'] at hreach; subst hreach
        cases pat with
        | pAtom _ | pPayload =>
          simp only [postMatchNarrow, Bool.false_eq_true, ↓reduceIte]
          exact hasUnionTy_join_left (hasUnionTy_narrowOnHit_sound hv hmatch)
        | pWild => simp only [postMatchNarrow, Bool.false_eq_true, ↓reduceIte]; exact hv
      | false =>
        rw [hmatch] at hreach; simp only [Bool.false_eq_true, ↓reduceIte] at hreach
        have hvMiss := hasUnionTy_narrowAfterMiss_sound hv hmatch
        cases pat with
        | pAtom a =>
          cases div with
          | true => simp only [postMatchNarrow, ↓reduceIte]; exact ih hvMiss hreach
          | false =>
            simp only [postMatchNarrow, Bool.false_eq_true, ↓reduceIte]
            apply hasUnionTy_join_right
            · intro _ _ h1 _; by_cases hm : a ∈ u.atoms <;> simp [narrowOnHit, UnionTy.empty, hm] at h1
            · exact ih hvMiss hreach
        | pPayload =>
          cases div with
          | true => simp only [postMatchNarrow, ↓reduceIte]; exact ih hvMiss hreach
          | false =>
            simp only [postMatchNarrow, Bool.false_eq_true, ↓reduceIte]
            apply hasUnionTy_join_right
            · intro _ t₂ _ h2
              have h2' := postMatchNarrow_payload_sub u.removePayload rest t₂ h2
              simp [UnionTy.removePayload] at h2'
            · exact ih hvMiss hreach
        | pWild => simp [patMatchesVal] at hmatch
private theorem postMatchNarrow_atoms_subset (u : UnionTy) (arms : List MatchArm) :
    ∀ a ∈ (postMatchNarrow u arms).atoms, a ∈ u.atoms := by
  induction arms generalizing u with
  | nil => intro a ha; exact ha
  | cons arm rest ih =>
    cases arm with | mk pat div =>
      cases pat with
      | pAtom x =>
        cases div with
        | true => intro a ha; exact (List.mem_filter.mp (ih (u.removeAtom x) a ha)).1
        | false =>
          intro a ha
          simp only [postMatchNarrow, Bool.false_eq_true, ↓reduceIte, UnionTy.join, List.mem_append] at ha
          cases ha with
          | inl hl =>
            by_cases hx : x ∈ u.atoms
            · simp only [narrowOnHit, hx, ↓reduceIte, List.mem_singleton] at hl; subst hl; exact hx
            · simp [narrowOnHit, hx, UnionTy.empty] at hl
          | inr hr => exact (List.mem_filter.mp (ih (u.removeAtom x) a hr)).1
      | pPayload =>
        cases div with
        | true => intro a ha; exact ih u.removePayload a ha
        | false =>
          intro a ha
          simp only [postMatchNarrow, Bool.false_eq_true, ↓reduceIte, UnionTy.join,
            narrowOnHit, List.nil_append] at ha
          exact ih u.removePayload a ha
      | pWild =>
        cases div with
        | true => intro a ha; simp [postMatchNarrow, UnionTy.empty] at ha
        | false => intro a ha; exact ha

/-- A leading diverging `pAtom a` arm guarantees `a` is absent from the post-match type. -/
theorem postMatchNarrow_removes_leading_diverging_atom (u : UnionTy) (a : AtomId)
    (rest : List MatchArm) :
    a ∉ (postMatchNarrow u ({ pat := .pAtom a, diverges := true } :: rest)).atoms :=
  fun ha => UnionTy.not_mem_removeAtom u a (postMatchNarrow_atoms_subset (u.removeAtom a) rest a ha)

/-- All diverging failure arms before a non-diverging wildcard arm are stripped post-match. -/
theorem postMatchNarrow_removes_all_diverging_atoms_before_wild (u : UnionTy)
    (handled : List AtomId) :
    postMatchNarrow u
      (handled.map (fun a => MatchArm.mk (.pAtom a) true) ++ [MatchArm.mk .pWild false]) =
    u.removeAtoms handled := by
  induction handled generalizing u with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.cons_append, postMatchNarrow, ↓reduceIte,
      UnionTy.removeAtoms, List.foldl_cons]
    exact ih (u.removeAtom a)

/-- Handling all failure atoms of `x : T | F` with diverging arms yields a pure `T` post-match. -/
theorem postMatchNarrow_pure_when_all_failures_diverge (t : BaseTy) (fs : List AtomId) :
    postMatchNarrow { payload := some t, atoms := fs }
      (fs.map (fun a => MatchArm.mk (.pAtom a) true) ++ [MatchArm.mk .pWild false]) =
    UnionTy.pure t := by
  rw [postMatchNarrow_removes_all_diverging_atoms_before_wild]
  cases h : ({ payload := some t, atoms := fs } : UnionTy).removeAtoms fs with
  | mk p xs =>
    have hp : p = some t := by
      have h1 := UnionTy.removeAtoms_preserves_payload { payload := some t, atoms := fs } fs
      rw [h] at h1; exact h1
    have hxs : xs = [] := by
      cases xs with
      | nil => rfl
      | cons a rest =>
        have hmem : a ∈ (({ payload := some t, atoms := fs } : UnionTy).removeAtoms fs).atoms := by simp [h]
        have hiff := (UnionTy.removeAtoms_mem_iff { payload := some t, atoms := fs } fs a).mp hmem
        exact False.elim (hiff.2 hiff.1)
    subst hp; subst hxs; rfl

/-- A non-diverging `pAtom a` arm preserves `a` in the post-match type (no unsound removal). -/
theorem postMatchNarrow_preserves_non_diverging_atom (u : UnionTy) (a : AtomId)
    (ha : a ∈ u.atoms) (rest : List MatchArm) :
    a ∈ (postMatchNarrow u ({ pat := .pAtom a, diverges := false } :: rest)).atoms := by
  simp [postMatchNarrow, UnionTy.join, narrowOnHit, ha]

/-! ## 4. Local Binding vs. Parameter Narrowing Parity (S58 Core) -/

/-- S58 environment narrowing after missed arms: refines BOTH `localVar` and `param` identically. -/
def narrowEnvAfterMiss (tenv : TyEnv) (x : Var) (pats : List MatchPat) : TyEnv :=
  match tenv x with
  | some b => envUpdate tenv x { b with ty := narrowAfterMissList b.ty pats }
  | none => tenv

/-- S58 post-match environment narrowing: refines BOTH `localVar` and `param` identically. -/
def narrowEnvPostMatch (tenv : TyEnv) (x : Var) (arms : List MatchArm) : TyEnv :=
  match tenv x with
  | some b => envUpdate tenv x { b with ty := postMatchNarrow b.ty arms }
  | none => tenv

/-- Pre-S58 buggy narrowing that refined ONLY `.param` bindings and skipped `.localVar`. -/
def buggyParamOnlyNarrowEnvAfterMiss (tenv : TyEnv) (x : Var) (pats : List MatchPat) : TyEnv :=
  match tenv x with
  | some b =>
    match b.origin with
    | .param => envUpdate tenv x { b with ty := narrowAfterMissList b.ty pats }
    | .localVar => tenv
  | none => tenv
theorem narrowEnvAfterMiss_preserves_envSound {renv : RuntimeEnv} {tenv : TyEnv}
    {x : Var} {v : Val} {pats : List MatchPat}
    (hsound : EnvSound renv tenv) (hvx : renv x = some v)
    (hnone : ∀ p ∈ pats, patMatchesVal p v = false) :
    EnvSound renv (narrowEnvAfterMiss tenv x pats) := by
  intro y b hy
  cases htx : tenv x with
  | none => simp only [narrowEnvAfterMiss, htx] at hy; exact hsound y b hy
  | some bx =>
    simp only [narrowEnvAfterMiss, htx, envUpdate] at hy
    by_cases hyx : y = x
    · subst hyx; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hy; subst hy
      rcases hsound y bx htx with ⟨vy, hvy, hty⟩; rw [hvx] at hvy; cases hvy
      exact ⟨v, hvx, hasUnionTy_narrowAfterMissList_sound hty hnone⟩
    · have hbeq := beq_false_of_ne hyx
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hy; exact hsound y b hy
theorem narrowEnvPostMatch_preserves_envSound {renv : RuntimeEnv} {tenv : TyEnv}
    {x : Var} {v : Val} {arms : List MatchArm}
    (hsound : EnvSound renv tenv) (hvx : renv x = some v)
    (hreach : reachesPostMatch v arms = true) :
    EnvSound renv (narrowEnvPostMatch tenv x arms) := by
  intro y b hy
  cases htx : tenv x with
  | none => simp only [narrowEnvPostMatch, htx] at hy; exact hsound y b hy
  | some bx =>
    simp only [narrowEnvPostMatch, htx, envUpdate] at hy
    by_cases hyx : y = x
    · subst hyx; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hy; subst hy
      rcases hsound y bx htx with ⟨vy, hvy, hty⟩; rw [hvx] at hvy; cases hvy
      exact ⟨v, hvx, hasUnionTy_postMatchNarrow_sound hty hreach⟩
    · have hbeq := beq_false_of_ne hyx
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hy; exact hsound y b hy

/-- Exact S58 arm-narrowing parity between `.localVar` and `.param` bindings. -/
theorem local_param_narrowAfterMiss_parity (tenvL tenvP : TyEnv) (x : Var) (u : UnionTy)
    (pats : List MatchPat)
    (hL : tenvL x = some { origin := .localVar, ty := u })
    (hP : tenvP x = some { origin := .param, ty := u }) :
    (narrowEnvAfterMiss tenvL x pats x).map Binding.ty =
    (narrowEnvAfterMiss tenvP x pats x).map Binding.ty := by
  simp [narrowEnvAfterMiss, envUpdate, hL, hP]

/-- Exact S58 post-match narrowing parity between `.localVar` and `.param` bindings. -/
theorem local_param_postMatch_parity (tenvL tenvP : TyEnv) (x : Var) (u : UnionTy)
    (arms : List MatchArm)
    (hL : tenvL x = some { origin := .localVar, ty := u })
    (hP : tenvP x = some { origin := .param, ty := u }) :
    (narrowEnvPostMatch tenvL x arms x).map Binding.ty =
    (narrowEnvPostMatch tenvP x arms x).map Binding.ty := by
  simp [narrowEnvPostMatch, envUpdate, hL, hP]

/-- Narrowing variable `x` leaves every distinct variable `y ≠ x` untouched. -/
theorem narrowEnv_frame_other_var (tenv : TyEnv) (x y : Var) (hxy : y ≠ x)
    (pats : List MatchPat) (arms : List MatchArm) :
    narrowEnvAfterMiss tenv x pats y = tenv y ∧
    narrowEnvPostMatch tenv x arms y = tenv y := by
  have hbeq := beq_false_of_ne hxy
  constructor <;> cases htx : tenv x <;>
    simp [narrowEnvAfterMiss, narrowEnvPostMatch, envUpdate, htx, hbeq]

/-- Negative control 1: pre-S58 param-only narrowing leaves a matched failure atom `e`
    in a `.localVar` binding, whereas S58 removes it. -/
theorem neg_control_param_only_narrow_leaves_local_unnarrowed (x : Var) (e : AtomId) (t : BaseTy) :
    let u : UnionTy := { payload := some t, atoms := [e] }
    let tenv : TyEnv := fun y => if y == x then some { origin := .localVar, ty := u } else none
    let pats : List MatchPat := [.pAtom e]
    (∃ b, buggyParamOnlyNarrowEnvAfterMiss tenv x pats x = some b ∧ e ∈ b.ty.atoms) ∧
    (∃ b, narrowEnvAfterMiss tenv x pats x = some b ∧ e ∉ b.ty.atoms) := by
  refine ⟨⟨{ origin := .localVar, ty := { payload := some t, atoms := [e] } }, ?_, ?_⟩,
          ⟨{ origin := .localVar, ty := { payload := some t, atoms := [] } }, ?_, ?_⟩⟩
  · simp [buggyParamOnlyNarrowEnvAfterMiss]
  · simp
  · simp [narrowEnvAfterMiss, envUpdate, narrowAfterMissList, narrowAfterMiss, UnionTy.removeAtom]
  · simp

/-! ## 5. Collection-Only `in` / `not in` RHS Type Discipline -/
inductive MemOp where | opIn | opNotIn deriving DecidableEq, Repr

/-- S58 `in`/`not in` RHS discipline: accepts ONLY `Array`, `Set`, `Map`, `Range`, `IntervalSet`. -/
def isValidInRhsBase : BaseTy → Bool
  | .tArray _ | .tSet _ | .tMap _ _ | .tRange | .tIntervalSet => true
  | .prim _ | .tTuple _ => false

/-- Required LHS primitive element/key type for each valid collection RHS. -/
def expectedInLhsTy : BaseTy → Option PrimTy
  | .tArray elem | .tSet elem => some elem
  | .tMap key _ => some key
  | .tRange | .tIntervalSet => some .pInt
  | .prim _ | .tTuple _ => none

/-- Static typecheck of `lhs in rhs` / `lhs not in rhs` over union types `T | F`. -/
def checkInUnion (lhsTy rhsTy : UnionTy) : Bool :=
  match lhsTy, rhsTy with
  | { payload := some (.prim pLhs), atoms := [] }, { payload := some rBase, atoms := [] } =>
    match expectedInLhsTy rBase with
    | some pReq => pLhs == pReq
    | none => false
  | _, _ => false

/-- Runtime membership evaluation for `in`. Returns `none` on type violation (stuck). -/
def evalInBase : Val → Val → Option Bool
  | .vPrim v, .vArray elems => some (elems.any (fun e => e == v))
  | .vPrim v, .vSet elems => some (elems.any (fun e => e == v))
  | .vPrim k, .vMap entries => some (entries.any (fun kv => kv.1 == k))
  | .vPrim (.pvInt z), .vRange lo hi => some (decide (lo ≤ z ∧ z < hi))
  | .vPrim (.pvInt z), .vIntervalSet spans =>
    some (spans.any (fun sp => decide (sp.1 ≤ z ∧ z ≤ sp.2)))
  | _, _ => none
def evalMemOp (op : MemOp) (lhs rhs : Val) : Option Bool :=
  match op with
  | .opIn => evalInBase lhs rhs
  | .opNotIn => (evalInBase lhs rhs).map (!·)
theorem isValidInRhsBase_iff (ty : BaseTy) :
    isValidInRhsBase ty = true ↔
    (∃ e, ty = .tArray e) ∨ (∃ e, ty = .tSet e) ∨ (∃ k v, ty = .tMap k v) ∨
    ty = .tRange ∨ ty = .tIntervalSet := by
  cases ty <;> simp [isValidInRhsBase]
theorem isValidInRhsBase_iff_expectedLhs_isSome (ty : BaseTy) :
    isValidInRhsBase ty = true ↔ (expectedInLhsTy ty).isSome = true := by
  cases ty <;> simp [isValidInRhsBase, expectedInLhsTy]

/-- All tuple types of any arity are strictly rejected as `in`/`not in` RHS. -/
theorem isValidInRhsBase_rejects_all_tuples (fs : List PrimTy) :
    isValidInRhsBase (.tTuple fs) = false ∧
    ∀ lhsTy, checkInUnion lhsTy (UnionTy.pure (.tTuple fs)) = false := by
  refine ⟨rfl, fun lhsTy => ?_⟩
  cases lhsTy with | mk lp la =>
    cases lp with
    | none => rfl
    | some bt => cases bt <;> cases la <;> rfl

/-- All scalar types (`Int`, `Bool`, `Str`, `Float`, `Struct`) are strictly rejected as RHS. -/
theorem isValidInRhsBase_rejects_all_scalars (p : PrimTy) :
    isValidInRhsBase (.prim p) = false ∧
    ∀ lhsTy, checkInUnion lhsTy (UnionTy.pure (.prim p)) = false := by
  refine ⟨rfl, fun lhsTy => ?_⟩
  cases lhsTy with | mk lp la =>
    cases lp with
    | none => rfl
    | some bt => cases bt <;> cases la <;> rfl

/-- Any unnarrowed union binding with at least one failure atom is rejected as `in`/`not in` RHS. -/
theorem checkInUnion_rejects_unnarrowed_failure_atom (lhsTy : UnionTy) (rhsBase : Option BaseTy)
    (a : AtomId) (rest : List AtomId) :
    checkInUnion lhsTy { payload := rhsBase, atoms := a :: rest } = false := by
  cases lhsTy with | mk lp la =>
    cases lp with
    | none => rfl
    | some bt => cases bt <;> cases la <;> cases rhsBase <;> rfl

/-- Progress / type soundness: every statically accepted `in` or `not in` expression
    evaluates to a Boolean `some b` without getting stuck. -/
theorem checkInUnion_progress_sound {op : MemOp} {lhsTy rhsTy : UnionTy} {vLhs vRhs : Val}
    (hchk : checkInUnion lhsTy rhsTy = true)
    (hLhs : HasUnionTy vLhs lhsTy) (hRhs : HasUnionTy vRhs rhsTy) :
    ∃ b : Bool, evalMemOp op vLhs vRhs = some b := by
  cases lhsTy with | mk lp la =>
  cases rhsTy with | mk rp ra =>
  cases lp with
  | none => simp [checkInUnion] at hchk
  | some lbt =>
    cases lbt with
    | prim pLhs =>
      cases la with
      | cons _ _ => simp [checkInUnion] at hchk
      | nil =>
        cases rp with
        | none => simp [checkInUnion] at hchk
        | some rbt =>
          cases ra with
          | cons _ _ => simp [checkInUnion] at hchk
          | nil =>
            cases vLhs with
            | vAtom _ => simp [HasUnionTy] at hLhs
            | vTuple _ | vArray _ | vSet _ | vMap _ | vRange _ _ | vIntervalSet _ =>
              rcases hLhs with ⟨t, ht, hbt⟩; cases ht; simp [hasBaseTy] at hbt
            | vPrim pvL =>
              rcases hLhs with ⟨tl, htl, hbtL⟩; cases htl; simp only [hasBaseTy] at hbtL
              cases vRhs with
              | vAtom _ => simp [HasUnionTy] at hRhs
              | vPrim _ | vTuple _ =>
                rcases hRhs with ⟨tr, htr, hbtR⟩; cases htr
                cases rbt <;> simp [checkInUnion, expectedInLhsTy] at hchk <;> simp [hasBaseTy] at hbtR
              | vArray _ | vSet _ | vMap _ =>
                rcases hRhs with ⟨tr, htr, hbtR⟩; cases htr
                cases rbt <;> simp [hasBaseTy] at hbtR
                cases op <;> exact ⟨_, rfl⟩
              | vRange _ _ | vIntervalSet _ =>
                rcases hRhs with ⟨tr, htr, hbtR⟩; cases htr
                cases rbt <;> simp [hasBaseTy] at hbtR
                simp only [checkInUnion, expectedInLhsTy, beq_iff_eq] at hchk; subst hchk
                cases pvL <;> simp [hasPrimTy] at hbtL
                cases op <;> exact ⟨_, rfl⟩
    | tTuple _ | tArray _ | tSet _ | tMap _ _ | tRange | tIntervalSet =>
      simp [checkInUnion] at hchk

/-- Exact Boolean complement: `lhs not in rhs` always evaluates to `!b` whenever `lhs in rhs = b`. -/
theorem evalMemOp_notIn_complement (lhs rhs : Val) (b : Bool)
    (hin : evalMemOp .opIn lhs rhs = some b) :
    evalMemOp .opNotIn lhs rhs = some (!b) := by
  simp only [evalMemOp] at hin ⊢; rw [hin]; rfl

/-- Exact membership semantics for `Array`. -/
theorem evalMemOp_array_iff (v : PrimVal) (elems : List PrimVal) :
    evalMemOp .opIn (.vPrim v) (.vArray elems) = some true ↔ v ∈ elems := by
  simp only [evalMemOp, evalInBase, Option.some.injEq, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨e, hm, he⟩ => he ▸ hm, fun hm => ⟨v, hm, rfl⟩⟩

/-- Exact membership semantics for `Set`. -/
theorem evalMemOp_set_iff (v : PrimVal) (elems : List PrimVal) :
    evalMemOp .opIn (.vPrim v) (.vSet elems) = some true ↔ v ∈ elems := by
  simp only [evalMemOp, evalInBase, Option.some.injEq, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨e, hm, he⟩ => he ▸ hm, fun hm => ⟨v, hm, rfl⟩⟩

/-- Exact key-membership semantics for `Map`. -/
theorem evalMemOp_map_iff (k : PrimVal) (entries : List (PrimVal × PrimVal)) :
    evalMemOp .opIn (.vPrim k) (.vMap entries) = some true ↔ ∃ v, (k, v) ∈ entries := by
  simp only [evalMemOp, evalInBase, Option.some.injEq, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨_, v'⟩, hm, hk⟩ => hk ▸ ⟨v', hm⟩, fun ⟨v', hm⟩ => ⟨(k, v'), hm, rfl⟩⟩

/-- Exact half-open interval semantics for `Range`. -/
theorem evalMemOp_range_iff (z lo hi : Int) :
    evalMemOp .opIn (.vPrim (.pvInt z)) (.vRange lo hi) = some true ↔ lo ≤ z ∧ z < hi := by
  simp [evalMemOp, evalInBase]

/-- Exact span-union semantics for `IntervalSet`. -/
theorem evalMemOp_intervalSet_iff (z : Int) (spans : List (Int × Int)) :
    evalMemOp .opIn (.vPrim (.pvInt z)) (.vIntervalSet spans) = some true ↔
    ∃ lo hi, (lo, hi) ∈ spans ∧ lo ≤ z ∧ z ≤ hi := by
  simp only [evalMemOp, evalInBase, Option.some.injEq, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨lo, hi⟩, hm, hle⟩ => ⟨lo, hi, hm, hle⟩, fun ⟨lo, hi, hm, hle⟩ => ⟨(lo, hi), hm, hle⟩⟩

/-- Negative control 2: a buggy checker accepting tuples or scalars as `in` RHS
    passes static checking on well-typed values that get stuck (`none`) at runtime. -/
def buggyIsValidInRhs : BaseTy → Bool
  | .tTuple _ => true
  | .prim .pInt => true
  | ty => isValidInRhsBase ty
theorem neg_control_buggy_tuple_scalar_in_rhs_stuck :
    (buggyIsValidInRhs (.tTuple [.pInt, .pInt]) = true ∧
     evalMemOp .opIn (.vPrim (.pvInt 1)) (.vTuple [.pvInt 1, .pvInt 2]) = none) ∧
    (buggyIsValidInRhs (.prim .pInt) = true ∧
     evalMemOp .opIn (.vPrim (.pvInt 1)) (.vPrim (.pvInt 1)) = none) := by
  decide

/-! ## 6. End-to-End Integration: Local Narrowing Unlocks Collection `in` / `not in` -/

/-- End-to-end 1: narrowing a local variable `x : Array[T] | e₁ | e₂` across earlier
    `match` arms removes both failure atoms and makes `k in x` / `k not in x`
    both statically accepted and dynamically total (never stuck). -/
theorem e2e_local_arm_narrow_enables_in_op
    {renv : RuntimeEnv} {tenv : TyEnv}
    {x k : Var} {elemTy : PrimTy} {e₁ e₂ : AtomId} {vk vx : Val} {op : MemOp}
    (hsound : EnvSound renv tenv)
    (hx : tenv x = some { origin := .localVar, ty := { payload := some (.tArray elemTy), atoms := [e₁, e₂] } })
    (hk : tenv k = some { origin := .localVar, ty := UnionTy.pure (.prim elemTy) })
    (hneq : k ≠ x) (hvx : renv x = some vx) (hvk : renv k = some vk)
    (hmiss1 : patMatchesVal (.pAtom e₁) vx = false)
    (hmiss2 : patMatchesVal (.pAtom e₂) vx = false) :
    let tenv' := narrowEnvAfterMiss tenv x [.pAtom e₁, .pAtom e₂]
    (∃ bx bk, tenv' x = some bx ∧ tenv' k = some bk ∧
      e₁ ∉ bx.ty.atoms ∧ e₂ ∉ bx.ty.atoms ∧ checkInUnion bk.ty bx.ty = true) ∧
    (∃ b : Bool, evalMemOp op vk vx = some b) := by
  let pats : List MatchPat := [.pAtom e₁, .pAtom e₂]
  have hnone : ∀ p ∈ pats, patMatchesVal p vx = false := by
    intro p hp; simp only [pats, List.mem_cons, List.not_mem_nil, or_false] at hp
    cases hp with | inl h => subst h; exact hmiss1 | inr h => subst h; exact hmiss2
  have hsound' := narrowEnvAfterMiss_preserves_envSound hsound hvx hnone
  have htx' : narrowEnvAfterMiss tenv x pats x =
      some { origin := .localVar, ty := UnionTy.pure (.tArray elemTy) } := by
    have hatoms : (narrowAfterMissList { payload := some (.tArray elemTy), atoms := [e₁, e₂] } pats).atoms = [] := by
      apply narrowAfterMissList_pure_when_all_atoms_covered
      intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      cases ha with | inl h => subst h; simp [pats] | inr h => subst h; simp [pats]
    have hpay : (narrowAfterMissList { payload := some (.tArray elemTy), atoms := [e₁, e₂] } pats).payload =
        some (.tArray elemTy) := rfl
    have heq : narrowAfterMissList { payload := some (.tArray elemTy), atoms := [e₁, e₂] } pats =
        UnionTy.pure (.tArray elemTy) := by
      cases h : narrowAfterMissList { payload := some (.tArray elemTy), atoms := [e₁, e₂] } pats
      rw [h] at hpay hatoms; simp only at hpay hatoms; subst hpay; subst hatoms; rfl
    simp [narrowEnvAfterMiss, hx, envUpdate, heq]
  have htk' : narrowEnvAfterMiss tenv x pats k =
      some { origin := .localVar, ty := UnionTy.pure (.prim elemTy) } := by
    rw [(narrowEnv_frame_other_var tenv x k hneq pats []).1]; exact hk
  have hchk : checkInUnion (UnionTy.pure (.prim elemTy)) (UnionTy.pure (.tArray elemTy)) = true := by
    simp [checkInUnion, UnionTy.pure, expectedInLhsTy]
  refine ⟨⟨_, _, htx', htk', by simp [UnionTy.pure], by simp [UnionTy.pure], hchk⟩, ?_⟩
  rcases hsound' x _ htx' with ⟨vx', hvx', htyX⟩
  rcases hsound' k _ htk' with ⟨vk', hvk', htyK⟩
  rw [hvx] at hvx'; cases hvx'; rw [hvk] at hvk'; cases hvk'
  exact checkInUnion_progress_sound hchk htyK htyX

/-- End-to-end 2: post-match narrowing of a local variable `x : Set[T] | e` after a
    diverging failure arm removes `e` post-match and unlocks total `in` / `not in`. -/
theorem e2e_local_postMatch_narrow_enables_in_op
    {renv : RuntimeEnv} {tenv : TyEnv}
    {x k : Var} {elemTy : PrimTy} {e : AtomId} {vk vx : Val} {op : MemOp}
    (hsound : EnvSound renv tenv)
    (hx : tenv x = some { origin := .localVar, ty := { payload := some (.tSet elemTy), atoms := [e] } })
    (hk : tenv k = some { origin := .localVar, ty := UnionTy.pure (.prim elemTy) })
    (hneq : k ≠ x) (hvx : renv x = some vx) (hvk : renv k = some vk)
    (hreach : reachesPostMatch vx [{ pat := .pAtom e, diverges := true }, { pat := .pWild, diverges := false }] = true) :
    let arms : List MatchArm := [{ pat := .pAtom e, diverges := true }, { pat := .pWild, diverges := false }]
    let tenv' := narrowEnvPostMatch tenv x arms
    (∃ bx bk, tenv' x = some bx ∧ tenv' k = some bk ∧
      e ∉ bx.ty.atoms ∧ checkInUnion bk.ty bx.ty = true) ∧
    (∃ b : Bool, evalMemOp op vk vx = some b) := by
  let arms : List MatchArm := [{ pat := .pAtom e, diverges := true }, { pat := .pWild, diverges := false }]
  have hsound' := narrowEnvPostMatch_preserves_envSound hsound hvx hreach
  have htx' : narrowEnvPostMatch tenv x arms x =
      some { origin := .localVar, ty := UnionTy.pure (.tSet elemTy) } := by
    simp [narrowEnvPostMatch, hx, envUpdate, arms, postMatchNarrow, UnionTy.removeAtom, UnionTy.pure]
  have htk' : narrowEnvPostMatch tenv x arms k =
      some { origin := .localVar, ty := UnionTy.pure (.prim elemTy) } := by
    rw [(narrowEnv_frame_other_var tenv x k hneq [] arms).2]; exact hk
  have hchk : checkInUnion (UnionTy.pure (.prim elemTy)) (UnionTy.pure (.tSet elemTy)) = true := by
    simp [checkInUnion, UnionTy.pure, expectedInLhsTy]
  refine ⟨⟨_, _, htx', htk', by simp [UnionTy.pure], hchk⟩, ?_⟩
  rcases hsound' x _ htx' with ⟨vx', hvx', htyX⟩
  rcases hsound' k _ htk' with ⟨vk', hvk', htyK⟩
  rw [hvx] at hvx'; cases hvx'; rw [hvk] at hvk'; cases hvk'
  exact checkInUnion_progress_sound hchk htyK htyX

/-- Master S58 soundness theorem bundling local/param match-arm & post-match atom narrowing,
    collection-only `in`/`not in` RHS discipline, progress, and complement semantics. -/
theorem s58_local_match_narrow_and_in_rhs_sound :
    (∀ (tenvL tenvP : TyEnv) (x : Var) (u : UnionTy) (pats : List MatchPat) (arms : List MatchArm),
      tenvL x = some { origin := .localVar, ty := u } →
      tenvP x = some { origin := .param, ty := u } →
      (narrowEnvAfterMiss tenvL x pats x).map Binding.ty =
        (narrowEnvAfterMiss tenvP x pats x).map Binding.ty ∧
      (narrowEnvPostMatch tenvL x arms x).map Binding.ty =
        (narrowEnvPostMatch tenvP x arms x).map Binding.ty) ∧
    (∀ (u : UnionTy) (pats : List MatchPat) (a : AtomId),
      MatchPat.pAtom a ∈ pats → a ∉ (narrowAfterMissList u pats).atoms) ∧
    (∀ (t : BaseTy) (fs : List AtomId),
      postMatchNarrow { payload := some t, atoms := fs }
        (fs.map (fun a => MatchArm.mk (.pAtom a) true) ++ [MatchArm.mk .pWild false]) =
      UnionTy.pure t) ∧
    (∀ (fs : List PrimTy), isValidInRhsBase (.tTuple fs) = false) ∧
    (∀ (p : PrimTy), isValidInRhsBase (.prim p) = false) ∧
    (∀ (op : MemOp) (lhsTy rhsTy : UnionTy) (vLhs vRhs : Val),
      checkInUnion lhsTy rhsTy = true →
      HasUnionTy vLhs lhsTy → HasUnionTy vRhs rhsTy →
      ∃ b : Bool, evalMemOp op vLhs vRhs = some b) :=
  ⟨fun tenvL tenvP x u pats arms hL hP =>
     ⟨local_param_narrowAfterMiss_parity tenvL tenvP x u pats hL hP,
      local_param_postMatch_parity tenvL tenvP x u arms hL hP⟩,
   fun u _ _ ha => narrowAfterMissList_removes_matched_atom u ha,
   fun t fs => postMatchNarrow_pure_when_all_failures_diverge t fs,
   fun fs => (isValidInRhsBase_rejects_all_tuples fs).1,
   fun p => (isValidInRhsBase_rejects_all_scalars p).1,
   fun _ _ _ _ _ hchk hL hR => checkInUnion_progress_sound hchk hL hR⟩

end ZedVerify.Stage1S58LocalMatchNarrowInRhsSound
