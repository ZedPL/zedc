/-!
# Unhandled Failure-Atom Soundness for Zed's `Val | #err` Type Discipline

Task: `w103_34_lean_unhandled_fail` — Standalone Lean 4 (`Init` only; zero trust, zero warnings).
Verify: `lean --trust=0 -DwarningAsError=true verify/lean/W103_UnhandledFailureSoundness.lean`

Formalizes Zed's `Val | #err` failure-atom union type discipline:
- Failure atoms (`FailAtom`, including `#outOfBounds`, `#divByZero`, `#missingKey`,
  `#parseError`, `#custom n`), finite atom sets (`AtomSet`), and `UnionTy = BaseTy | errs`
  with covariant failure-atom subtyping.
- Expression calculus (`Expr`) with de Bruijn variables, literals, bounds-checked array
  indexing (`indexArr` → `#outOfBounds`), checked integer division (`divInt` → `#divByZero`),
  explicit `raise`, union-preserving `letIn`, `ifElse`, total `else` handler (`tryElse`),
  and per-atom `match` handler (`catchAtom`).
- Computable checker (`inferType`, `FnDef.check`), big-step operational semantics (`eval`,
  `FnDef.eval`), full progress + preservation soundness (`inferType_sound`), main theorem
  (`well_checked_fn_never_outOfBounds`), pure-return totality, and constructive witnesses.
-/

namespace ZedVerify.W103UnhandledFailureSoundness

/-! ## 1. Failure Atoms & Finite Atom Sets -/

inductive FailAtom where
  | outOfBounds | divByZero | missingKey | parseError | custom (id : Nat)
  deriving DecidableEq, Repr

abbrev AtomSet := List FailAtom

namespace AtomSet
def contains (s : AtomSet) (a : FailAtom) : Bool := s.any (fun x => decide (x = a))
def union (s1 s2 : AtomSet) : AtomSet := s1 ++ s2
def remove (s : AtomSet) (a : FailAtom) : AtomSet := s.filter (fun x => decide (x ≠ a))
def subsetb (s1 s2 : AtomSet) : Bool := s1.all (fun x => contains s2 x)
def Subset (s1 s2 : AtomSet) : Prop := ∀ a : FailAtom, a ∈ s1 → a ∈ s2

theorem contains_eq_true_iff (s : AtomSet) (a : FailAtom) : contains s a = true ↔ a ∈ s := by
  induction s with
  | nil => simp [contains]
  | cons x xs ih =>
    simp only [contains, List.any_cons, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.elim (fun hx => Or.inl hx.symm) (fun hxs => Or.inr (ih.mp hxs)),
           fun h => h.elim (fun hx => Or.inl hx.symm) (fun hxs => Or.inr (ih.mpr hxs))⟩

theorem contains_eq_false_iff (s : AtomSet) (a : FailAtom) : contains s a = false ↔ a ∉ s := by
  constructor
  · intro hf hmem; have ht := (contains_eq_true_iff s a).mpr hmem; rw [hf] at ht; cases ht
  · intro hnot; cases hc : contains s a with
    | false => rfl | true => exact False.elim (hnot ((contains_eq_true_iff s a).mp hc))

theorem mem_union_left {s1 s2 : AtomSet} {a : FailAtom} (h : a ∈ s1) : a ∈ union s1 s2 :=
  List.mem_append_left s2 h
theorem mem_union_right {s1 s2 : AtomSet} {a : FailAtom} (h : a ∈ s2) : a ∈ union s1 s2 :=
  List.mem_append_right s1 h
theorem mem_remove_iff (s : AtomSet) (target a : FailAtom) :
    a ∈ remove s target ↔ a ∈ s ∧ a ≠ target := by simp [remove]

theorem subsetb_sound {s1 s2 : AtomSet} (h : subsetb s1 s2 = true) : Subset s1 s2 := by
  intro a ha
  have hall : ∀ x ∈ s1, contains s2 x = true := by simpa [subsetb, List.all_eq_true] using h
  exact (contains_eq_true_iff s2 a).mp (hall a ha)

theorem subset_not_mem {s1 s2 : AtomSet} (hsub : Subset s1 s2) {a : FailAtom}
    (hnot : a ∉ s2) : a ∉ s1 := fun ha => hnot (hsub a ha)
end AtomSet

/-! ## 2. Base Types, `Val | #err` Union Types, & Subtyping -/

inductive BaseTy where | int | bool | arr (elem : BaseTy) deriving DecidableEq, Repr

structure UnionTy where
  base : BaseTy
  errs : AtomSet
  deriving DecidableEq, Repr

namespace UnionTy
def pure (b : BaseTy) : UnionTy := { base := b, errs := [] }
def sub (t1 t2 : UnionTy) : Bool := decide (t1.base = t2.base) && AtomSet.subsetb t1.errs t2.errs
def omits (t : UnionTy) (e : FailAtom) : Prop := e ∉ t.errs
def omitsOutOfBounds (t : UnionTy) : Prop := FailAtom.outOfBounds ∉ t.errs

theorem sub_base {t1 t2 : UnionTy} (h : sub t1 t2 = true) : t1.base = t2.base := by
  simp only [sub, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
theorem sub_errs {t1 t2 : UnionTy} (h : sub t1 t2 = true) : AtomSet.Subset t1.errs t2.errs := by
  simp only [sub, Bool.and_eq_true] at h; exact AtomSet.subsetb_sound h.2
theorem sub_preserves_omits {t1 t2 : UnionTy} {e : FailAtom}
    (hsub : sub t1 t2 = true) (homit : t2.omits e) : t1.omits e :=
  AtomSet.subset_not_mem (sub_errs hsub) homit
end UnionTy

/-! ## 3. Runtime Values & Semantic Typing -/

inductive PureVal where | int (n : Int) | bool (b : Bool) | arr (xs : List PureVal) deriving Repr
inductive RuntimeVal where | ok (v : PureVal) | fail (e : FailAtom) deriving Repr

inductive PureVal.HasBaseTy : PureVal → BaseTy → Prop where
  | int (n : Int) : PureVal.HasBaseTy (.int n) .int
  | bool (b : Bool) : PureVal.HasBaseTy (.bool b) .bool
  | arr {xs : List PureVal} {elem : BaseTy}
      (h : ∀ x ∈ xs, PureVal.HasBaseTy x elem) : PureVal.HasBaseTy (.arr xs) (.arr elem)

inductive RuntimeVal.HasUnionTy : RuntimeVal → UnionTy → Prop where
  | ok {v : PureVal} {t : UnionTy} (hv : PureVal.HasBaseTy v t.base) : RuntimeVal.HasUnionTy (.ok v) t
  | fail {e : FailAtom} {t : UnionTy} (he : e ∈ t.errs) : RuntimeVal.HasUnionTy (.fail e) t

theorem RuntimeVal.HasUnionTy.sub {rv : RuntimeVal} {t1 t2 : UnionTy}
    (hrv : rv.HasUnionTy t1) (hsub : t1.sub t2 = true) : rv.HasUnionTy t2 := by
  cases hrv with
  | ok hv => rw [UnionTy.sub_base hsub] at hv; exact .ok hv
  | fail he => exact .fail (UnionTy.sub_errs hsub _ he)

theorem RuntimeVal.HasUnionTy.ne_fail_of_omits {rv : RuntimeVal} {t : UnionTy} {e : FailAtom}
    (hrv : rv.HasUnionTy t) (homit : t.omits e) : rv ≠ .fail e := by
  intro heq; subst heq; cases hrv with | fail hmem => exact homit hmem

inductive EnvOk : List RuntimeVal → List UnionTy → Prop where
  | nil : EnvOk [] []
  | cons {rv : RuntimeVal} {t : UnionTy} {ρ : List RuntimeVal} {Γ : List UnionTy}
      (hd : rv.HasUnionTy t) (tl : EnvOk ρ Γ) : EnvOk (rv :: ρ) (t :: Γ)

theorem envOk_lookup {ρ : List RuntimeVal} {Γ : List UnionTy} (henv : EnvOk ρ Γ) :
    ∀ {idx : Nat} {t : UnionTy}, Γ[idx]? = some t → ∃ rv, ρ[idx]? = some rv ∧ rv.HasUnionTy t := by
  induction henv with
  | nil => intro _ _ h; simp at h
  | cons hd _ ih =>
    intro idx t h; cases idx with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hd⟩
    | succ n => simp only [List.getElem?_cons_succ] at h ⊢; exact ih h

/-! ## 4. Expression Calculus, Type Checker, & Big-Step Semantics -/

inductive Expr where
  | litInt (n : Int) | litBool (b : Bool) | var (idx : Nat)
  | indexArr (arrExpr idxExpr : Expr) | divInt (lhs rhs : Expr)
  | raise (baseTy : BaseTy) (err : FailAtom) | letIn (bound body : Expr)
  | ifElse (cond tBranch fBranch : Expr) | tryElse (body fallback : Expr)
  | catchAtom (body : Expr) (target : FailAtom) (handler : Expr)
  deriving Repr

def inferType (Γ : List UnionTy) : Expr → Option UnionTy
  | .litInt _ => some (UnionTy.pure .int)
  | .litBool _ => some (UnionTy.pure .bool)
  | .var idx => Γ[idx]?
  | .indexArr arrExpr idxExpr =>
      match inferType Γ arrExpr, inferType Γ idxExpr with
      | some tA, some tI =>
        match tA.base, tI.base with
        | .arr elemTy, .int =>
          some { base := elemTy, errs := .outOfBounds :: AtomSet.union tA.errs tI.errs }
        | _, _ => none
      | _, _ => none
  | .divInt lhs rhs =>
      match inferType Γ lhs, inferType Γ rhs with
      | some tL, some tR =>
        match tL.base, tR.base with
        | .int, .int => some { base := .int, errs := .divByZero :: AtomSet.union tL.errs tR.errs }
        | _, _ => none
      | _, _ => none
  | .raise baseTy err => some { base := baseTy, errs := [err] }
  | .letIn bound body =>
      match inferType Γ bound with | some tB => inferType (tB :: Γ) body | none => none
  | .ifElse cond tBranch fBranch =>
      match inferType Γ cond, inferType Γ tBranch, inferType Γ fBranch with
      | some tC, some tT, some tF =>
        match tC.base with
        | .bool =>
          if tT.base == tF.base then
            some { base := tT.base, errs := AtomSet.union tC.errs (AtomSet.union tT.errs tF.errs) }
          else none
        | _ => none
      | _, _, _ => none
  | .tryElse body fallback =>
      match inferType Γ body, inferType Γ fallback with
      | some tB, some tF =>
        if tB.base == tF.base then some { base := tB.base, errs := tF.errs } else none
      | _, _ => none
  | .catchAtom body target handler =>
      match inferType Γ body, inferType Γ handler with
      | some tB, some tH =>
        if tB.base == tH.base then
          some { base := tB.base, errs := AtomSet.union (AtomSet.remove tB.errs target) tH.errs }
        else none
      | _, _ => none

def lookupArr (xs : List PureVal) (i : Int) : RuntimeVal :=
  if i < 0 then .fail .outOfBounds
  else match xs[i.toNat]? with | some v => .ok v | none => .fail .outOfBounds

def eval (ρ : List RuntimeVal) : Expr → Option RuntimeVal
  | .litInt n => some (.ok (.int n))
  | .litBool b => some (.ok (.bool b))
  | .var idx => ρ[idx]?
  | .indexArr arrExpr idxExpr =>
      match eval ρ arrExpr with
      | some (.fail e) => some (.fail e)
      | some (.ok (.arr xs)) =>
        match eval ρ idxExpr with
        | some (.fail e) => some (.fail e)
        | some (.ok (.int i)) => some (lookupArr xs i)
        | _ => none
      | _ => none
  | .divInt lhs rhs =>
      match eval ρ lhs with
      | some (.fail e) => some (.fail e)
      | some (.ok (.int a)) =>
        match eval ρ rhs with
        | some (.fail e) => some (.fail e)
        | some (.ok (.int b)) =>
          if b == 0 then some (.fail .divByZero) else some (.ok (.int (a / b)))
        | _ => none
      | _ => none
  | .raise _ err => some (.fail err)
  | .letIn bound body =>
      match eval ρ bound with | some rv => eval (rv :: ρ) body | none => none
  | .ifElse cond tBranch fBranch =>
      match eval ρ cond with
      | some (.fail e) => some (.fail e)
      | some (.ok (.bool true)) => eval ρ tBranch
      | some (.ok (.bool false)) => eval ρ fBranch
      | _ => none
  | .tryElse body fallback =>
      match eval ρ body with
      | some (.ok v) => some (.ok v)
      | some (.fail _) => eval ρ fallback
      | none => none
  | .catchAtom body target handler =>
      match eval ρ body with
      | some (.ok v) => some (.ok v)
      | some (.fail e) => if e == target then eval ρ handler else some (.fail e)
      | none => none

/-! ## 5. Soundness (Progress + Type Preservation) -/

theorem lookupArr_hasUnionTy {xs : List PureVal} {elemTy : BaseTy} {errs : AtomSet}
    (hxs : ∀ x ∈ xs, PureVal.HasBaseTy x elemTy) (i : Int) :
    (lookupArr xs i).HasUnionTy { base := elemTy, errs := .outOfBounds :: errs } := by
  unfold lookupArr; split
  · exact .fail (List.mem_cons_self ..)
  · cases hget : xs[i.toNat]? with
    | none => exact .fail (List.mem_cons_self ..)
    | some v => exact .ok (hxs v (List.mem_of_getElem? hget))

theorem inferType_sound :
    ∀ (e : Expr) {Γ : List UnionTy} {ρ : List RuntimeVal} {ty : UnionTy},
      EnvOk ρ Γ → inferType Γ e = some ty → ∃ rv, eval ρ e = some rv ∧ rv.HasUnionTy ty
  | .litInt n, _, _, _, _, hty => by
    simp only [inferType, Option.some.injEq] at hty; subst hty; exact ⟨.ok (.int n), rfl, .ok (.int n)⟩
  | .litBool b, _, _, _, _, hty => by
    simp only [inferType, Option.some.injEq] at hty; subst hty; exact ⟨.ok (.bool b), rfl, .ok (.bool b)⟩
  | .var _, _, _, _, henv, hty => envOk_lookup henv hty
  | .indexArr arrExpr idxExpr, Γ, ρ, ty, henv, hty => by
    simp only [inferType] at hty
    cases hA : inferType Γ arrExpr <;> cases hI : inferType Γ idxExpr <;> simp only [hA, hI] at hty
    all_goals try contradiction
    rename_i tA tI
    cases hAb : tA.base <;> cases hIb : tI.base <;> simp only [hAb, hIb, Option.some.injEq] at hty
    all_goals try contradiction
    subst hty
    obtain ⟨rvA, hEvalA, hTyA⟩ := inferType_sound arrExpr henv hA
    cases hTyA with
    | fail eA =>
      exact ⟨.fail _, by simp [eval, hEvalA], .fail (List.mem_cons_of_mem _ (AtomSet.mem_union_left eA))⟩
    | ok hvA =>
      rw [hAb] at hvA; cases hvA with | arr hxs =>
      obtain ⟨rvI, hEvalI, hTyI⟩ := inferType_sound idxExpr henv hI
      cases hTyI with
      | fail eI =>
        exact ⟨.fail _, by simp [eval, hEvalA, hEvalI],
          .fail (List.mem_cons_of_mem _ (AtomSet.mem_union_right eI))⟩
      | ok hvI =>
        rw [hIb] at hvI; cases hvI with | int i =>
        exact ⟨lookupArr _ i, by simp [eval, hEvalA, hEvalI], lookupArr_hasUnionTy hxs i⟩
  | .divInt lhs rhs, Γ, ρ, ty, henv, hty => by
    simp only [inferType] at hty
    cases hL : inferType Γ lhs <;> cases hR : inferType Γ rhs <;> simp only [hL, hR] at hty
    all_goals try contradiction
    rename_i tL tR
    cases hLb : tL.base <;> cases hRb : tR.base <;> simp only [hLb, hRb, Option.some.injEq] at hty
    all_goals try contradiction
    subst hty
    obtain ⟨rvL, hEvalL, hTyL⟩ := inferType_sound lhs henv hL
    cases hTyL with
    | fail eL =>
      exact ⟨.fail _, by simp [eval, hEvalL], .fail (List.mem_cons_of_mem _ (AtomSet.mem_union_left eL))⟩
    | ok hvL =>
      rw [hLb] at hvL; cases hvL with | int a =>
      obtain ⟨rvR, hEvalR, hTyR⟩ := inferType_sound rhs henv hR
      cases hTyR with
      | fail eR =>
        exact ⟨.fail _, by simp [eval, hEvalL, hEvalR],
          .fail (List.mem_cons_of_mem _ (AtomSet.mem_union_right eR))⟩
      | ok hvR =>
        rw [hRb] at hvR; cases hvR with | int b =>
        by_cases hz : (b == 0) = true
        · exact ⟨.fail .divByZero, by simp [eval, hEvalL, hEvalR, hz], .fail (List.mem_cons_self ..)⟩
        · exact ⟨.ok (.int (a / b)), by simp [eval, hEvalL, hEvalR, hz], .ok (.int _)⟩
  | .raise _ err, _, _, _, _, hty => by
    simp only [inferType, Option.some.injEq] at hty; subst hty
    exact ⟨.fail err, rfl, .fail (List.mem_cons_self ..)⟩
  | .letIn bound body, Γ, ρ, ty, henv, hty => by
    simp only [inferType] at hty
    cases hB : inferType Γ bound with
    | none => simp [hB] at hty
    | some tB =>
      simp only [hB] at hty
      obtain ⟨rvB, hEvalB, hTyB⟩ := inferType_sound bound henv hB
      obtain ⟨rv, hEval, hTy⟩ := inferType_sound body (.cons hTyB henv) hty
      exact ⟨rv, by simp [eval, hEvalB, hEval], hTy⟩
  | .ifElse cond tBranch fBranch, Γ, ρ, ty, henv, hty => by
    simp only [inferType] at hty
    cases hC : inferType Γ cond <;> cases hT : inferType Γ tBranch <;>
      cases hF : inferType Γ fBranch <;> simp only [hC, hT, hF] at hty
    all_goals try contradiction
    rename_i tC tT tF
    cases hCb : tC.base <;> simp only [hCb] at hty
    all_goals try contradiction
    cases hEq : (tT.base == tF.base) with
    | false => simp [hEq] at hty
    | true =>
      simp only [hEq, ite_true, Option.some.injEq] at hty
      have hTF : tT.base = tF.base := eq_of_beq hEq; subst hty
      obtain ⟨rvC, hEvalC, hTyC⟩ := inferType_sound cond henv hC
      cases hTyC with
      | fail eC => exact ⟨.fail _, by simp [eval, hEvalC], .fail (AtomSet.mem_union_left eC)⟩
      | ok hvC =>
        rw [hCb] at hvC; cases hvC with | bool b =>
        cases b with
        | true =>
          obtain ⟨rvT, hEvalT, hTyT⟩ := inferType_sound tBranch henv hT
          refine ⟨rvT, by simp [eval, hEvalC, hEvalT], ?_⟩
          cases hTyT with
          | ok hv => exact .ok hv
          | fail eT => exact .fail (AtomSet.mem_union_right (AtomSet.mem_union_left eT))
        | false =>
          obtain ⟨rvF, hEvalF, hTyF⟩ := inferType_sound fBranch henv hF
          refine ⟨rvF, by simp [eval, hEvalC, hEvalF], ?_⟩
          cases hTyF with
          | ok hv => rw [← hTF] at hv; exact .ok hv
          | fail eF => exact .fail (AtomSet.mem_union_right (AtomSet.mem_union_right eF))
  | .tryElse body fallback, Γ, ρ, ty, henv, hty => by
    simp only [inferType] at hty
    cases hB : inferType Γ body <;> cases hF : inferType Γ fallback <;> simp only [hB, hF] at hty
    all_goals try contradiction
    rename_i tB tF
    cases hEq : (tB.base == tF.base) with
    | false => simp [hEq] at hty
    | true =>
      simp only [hEq, ite_true, Option.some.injEq] at hty
      have hBF : tB.base = tF.base := eq_of_beq hEq; subst hty
      obtain ⟨rvB, hEvalB, hTyB⟩ := inferType_sound body henv hB
      cases hTyB with
      | ok hvB => exact ⟨.ok _, by simp [eval, hEvalB], .ok hvB⟩
      | fail _ =>
        obtain ⟨rvF, hEvalF, hTyF⟩ := inferType_sound fallback henv hF
        refine ⟨rvF, by simp [eval, hEvalB, hEvalF], ?_⟩
        cases hTyF with | ok hvF => rw [← hBF] at hvF; exact .ok hvF | fail eF => exact .fail eF
  | .catchAtom body target handler, Γ, ρ, ty, henv, hty => by
    simp only [inferType] at hty
    cases hB : inferType Γ body <;> cases hH : inferType Γ handler <;> simp only [hB, hH] at hty
    all_goals try contradiction
    rename_i tB tH
    cases hEq : (tB.base == tH.base) with
    | false => simp [hEq] at hty
    | true =>
      simp only [hEq, ite_true, Option.some.injEq] at hty
      have hBH : tB.base = tH.base := eq_of_beq hEq; subst hty
      obtain ⟨rvB, hEvalB, hTyB⟩ := inferType_sound body henv hB
      cases hTyB with
      | ok hvB => exact ⟨.ok _, by simp [eval, hEvalB], .ok hvB⟩
      | fail eB =>
        rename_i err
        by_cases hmatch : (err == target) = true
        · obtain ⟨rvH, hEvalH, hTyH⟩ := inferType_sound handler henv hH
          refine ⟨rvH, by simp [eval, hEvalB, hmatch, hEvalH], ?_⟩
          cases hTyH with
          | ok hvH => rw [← hBH] at hvH; exact .ok hvH
          | fail eH => exact .fail (AtomSet.mem_union_right eH)
        · have hne : err ≠ target := fun heq => hmatch (heq ▸ beq_self_eq_true _)
          have hrem := (AtomSet.mem_remove_iff tB.errs target err).mpr ⟨eB, hne⟩
          exact ⟨.fail err, by simp [eval, hEvalB, hmatch], .fail (AtomSet.mem_union_left hrem)⟩

/-! ## 6. Checked Functions & Main `#outOfBounds` Omission Soundness Theorem -/

structure FnDef where
  paramTys : List UnionTy
  retTy : UnionTy
  body : Expr
  deriving Repr

def FnDef.check (f : FnDef) : Bool :=
  match inferType f.paramTys f.body with | some bodyTy => bodyTy.sub f.retTy | none => false

def FnDef.eval (f : FnDef) (args : List RuntimeVal) : Option RuntimeVal :=
  ZedVerify.W103UnhandledFailureSoundness.eval args f.body

theorem well_checked_fn_sound (f : FnDef) (args : List RuntimeVal)
    (hcheck : f.check = true) (hargs : EnvOk args f.paramTys) :
    ∃ rv, f.eval args = some rv ∧ rv.HasUnionTy f.retTy := by
  unfold FnDef.check at hcheck
  cases hinf : inferType f.paramTys f.body with
  | none => rw [hinf] at hcheck; cases hcheck
  | some bodyTy =>
    rw [hinf] at hcheck
    obtain ⟨rv, heval, hty⟩ := inferType_sound f.body hargs hinf
    exact ⟨rv, heval, hty.sub hcheck⟩

theorem well_checked_fn_omits_atom (f : FnDef) (args : List RuntimeVal) (err : FailAtom)
    (hcheck : f.check = true) (hargs : EnvOk args f.paramTys) (homit : f.retTy.omits err) :
    ∀ rv, f.eval args = some rv → rv ≠ .fail err := by
  intro rv heval
  obtain ⟨rv', heval', hty⟩ := well_checked_fn_sound f args hcheck hargs
  rw [heval] at heval'; cases heval'
  exact hty.ne_fail_of_omits homit

/--
**Main Theorem**: A well-checked Zed function whose return type omits `#outOfBounds`
can never evaluate to `#outOfBounds` on any well-typed arguments.
-/
theorem well_checked_fn_never_outOfBounds (f : FnDef) (args : List RuntimeVal)
    (hcheck : f.check = true) (hargs : EnvOk args f.paramTys) (homit : f.retTy.omitsOutOfBounds) :
    ∀ rv, f.eval args = some rv → rv ≠ .fail .outOfBounds :=
  well_checked_fn_omits_atom f args .outOfBounds hcheck hargs homit

theorem well_checked_fn_never_outOfBounds_bool (f : FnDef) (args : List RuntimeVal)
    (hcheck : f.check = true) (hargs : EnvOk args f.paramTys)
    (homit : AtomSet.contains f.retTy.errs .outOfBounds = false) :
    ∃ rv, f.eval args = some rv ∧ rv ≠ .fail .outOfBounds := by
  obtain ⟨rv, heval, hty⟩ := well_checked_fn_sound f args hcheck hargs
  exact ⟨rv, heval, hty.ne_fail_of_omits ((AtomSet.contains_eq_false_iff _ _).mp homit)⟩

theorem well_checked_pure_fn_always_ok (f : FnDef) (args : List RuntimeVal)
    (hcheck : f.check = true) (hargs : EnvOk args f.paramTys) (hpure : f.retTy.errs = []) :
    ∃ v, f.eval args = some (.ok v) ∧ PureVal.HasBaseTy v f.retTy.base := by
  obtain ⟨rv, heval, hty⟩ := well_checked_fn_sound f args hcheck hargs
  cases hty with | ok hv => exact ⟨_, heval, hv⟩ | fail hmem => rw [hpure] at hmem; cases hmem

/-! ## 7. Constructive Witnesses & Negative Controls -/

def fnRawIndexUnchecked : FnDef :=
  { paramTys := [UnionTy.pure (.arr .int), UnionTy.pure .int], retTy := UnionTy.pure .int
  , body := .indexArr (.var 0) (.var 1) }
theorem raw_index_rejected_for_pure_return : fnRawIndexUnchecked.check = false := by decide

def fnWrongCatch : FnDef :=
  { paramTys := [UnionTy.pure (.arr .int), UnionTy.pure .int]
  , retTy := { base := .int, errs := [.missingKey] }
  , body := .catchAtom (.indexArr (.var 0) (.var 1)) .divByZero (.litInt 0) }
theorem wrong_catch_still_rejected : fnWrongCatch.check = false := by decide

def fnLetLaunder : FnDef :=
  { paramTys := [UnionTy.pure (.arr .int), UnionTy.pure .int], retTy := UnionTy.pure .int
  , body := .letIn (.indexArr (.var 0) (.var 1)) (.var 0) }
theorem let_binding_cannot_launder_outOfBounds : fnLetLaunder.check = false := by decide

def fnSafeGetDefault : FnDef :=
  { paramTys := [UnionTy.pure (.arr .int), UnionTy.pure .int], retTy := UnionTy.pure .int
  , body := .tryElse (.indexArr (.var 0) (.var 1)) (.litInt (-1)) }
theorem safe_get_default_checks : fnSafeGetDefault.check = true := by decide
theorem safe_get_default_never_outOfBounds (args : List RuntimeVal)
    (hargs : EnvOk args fnSafeGetDefault.paramTys) :
    ∀ rv, fnSafeGetDefault.eval args = some rv → rv ≠ .fail .outOfBounds :=
  well_checked_fn_never_outOfBounds fnSafeGetDefault args safe_get_default_checks hargs
    (by simp [fnSafeGetDefault, UnionTy.omitsOutOfBounds, UnionTy.pure])

def fnRemapOutOfBounds : FnDef :=
  { paramTys := [UnionTy.pure (.arr .int), UnionTy.pure .int]
  , retTy := { base := .int, errs := [.divByZero, .missingKey] }
  , body := .catchAtom (.divInt (.indexArr (.var 0) (.var 1)) (.var 1))
      .outOfBounds (.raise .int .missingKey) }
theorem remap_outOfBounds_checks : fnRemapOutOfBounds.check = true := by decide
theorem remap_outOfBounds_never_outOfBounds (args : List RuntimeVal)
    (hargs : EnvOk args fnRemapOutOfBounds.paramTys) :
    ∀ rv, fnRemapOutOfBounds.eval args = some rv → rv ≠ .fail .outOfBounds :=
  well_checked_fn_never_outOfBounds fnRemapOutOfBounds args remap_outOfBounds_checks hargs
    (by simp [fnRemapOutOfBounds, UnionTy.omitsOutOfBounds])

end ZedVerify.W103UnhandledFailureSoundness
