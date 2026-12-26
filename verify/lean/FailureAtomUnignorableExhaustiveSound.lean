/-
  Wave 84 — Unignorable Failure-Atom Union Exhaustiveness & Propagation Soundness
  (`verify/lean/FailureAtomUnignorableExhaustiveSound.lean`).

  Formally proves that in Zed's tagged union type system `T | #e1 | #e2 | ...`,
  a value of union type `T | E` CANNOT coerce to the pure payload type `T` until
  every failure atom in `E` is discharged by `else` or `match`, making unhandled
  failures statically impossible.

  Models:
  1. Unbounded failure-atom alphabet (`AtomId := Nat`), finite failure-atom sets
     (`AtomSet`), recursive payload types (`BaseTy`), and tagged union types
     `UnionTy = T | E` with covariant failure-set coercion `CanCoerce`.
  2. Coercion barrier: `CanCoerce (T | E) (pure T) ↔ ∀ a, a ∉ E`, and discharging
     a proper subset `H` of `E` still blocks coercion to `T`.
  3. Zed expression calculus (`Expr` / `MatchArms`) with local bindings (`letIn`,
     preserving full union types so variables cannot launder failure atoms),
     fallible primitives (`raise`, `div`), failure-propagating operations
     (`propAdd`), pure operations (`addPure`), pure coercion boundaries
     (`coerceToPure`), total/remapping `else` handlers (`handleElse`), and
     per-atom / wildcard `match` handlers (`handleMatch`).
  4. Fault-instrumented big-step operational semantics (`eval` / `evalArms`)
     distinguishing clean runtime values (`Val.ok`, `Val.fail`) from explicit
     `RuntimeFault`s (`unhandledFailureAtPureBoundary`, `unhandledFailureInPureOp`,
     `typeError`, `unboundVar`).
  5. Static typing judgment (`HasType` / `ArmsHasType`) and computable type
     checker (`inferType` / `inferArms`), proving type-checker soundness, type
     preservation, fault-freedom, pure-boundary totality, propagation tracking,
     `else` discharge, exhaustive `match` discharge, wildcard `match` discharge,
     staged `match` + `else` discharge, and constructive negative controls.

  Standalone zero-trust Lean 4.36 proof:
  - Zero external imports
  - Zero `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `partial`, `native_decide`
  - Verified with `lean --trust=0 -DwarningAsError=true`
-/

namespace ZedVerify.FailureAtomUnignorableExhaustiveSound

/-! === PART 1: FAILURE ATOMS, FINITE ATOM SETS, AND TAGGED UNION TYPES `T | E` === -/

/-- Unbounded failure-atom identifier (models interned Zed tags `#e1`, `#e2`, ...). -/
abbrev AtomId := Nat

/-- Named example failure atoms for concrete witnesses and negative controls. -/
def atomDivByZero   : AtomId := 1
def atomOutOfBounds : AtomId := 2
def atomNotFound    : AtomId := 3
def atomParseError  : AtomId := 4

/-- Finite set of failure atoms represented as a list of `AtomId`s. -/
abbrev AtomSet := List AtomId

namespace AtomSet

/-- Semantic subset relation between finite failure-atom sets. -/
def Subset (s1 s2 : AtomSet) : Prop := ∀ a : AtomId, a ∈ s1 → a ∈ s2

/-- Decidable membership via `BEq`. -/
def containsAtom (s : AtomSet) (a : AtomId) : Bool := s.any (fun x => x == a)

/-- Decidable subset test. -/
def subsetBool (s1 s2 : AtomSet) : Bool := s1.all (fun a => containsAtom s2 a)

/-- Union of two failure-atom sets. -/
def union (s1 s2 : AtomSet) : AtomSet := s1 ++ s2

/-- Set difference `s1 \ s2` (discharging atoms in `s2` from `s1`). -/
def diff (s1 s2 : AtomSet) : AtomSet := s1.filter (fun a => !(containsAtom s2 a))

/-- Single-atom removal `s \ {a}`. -/
def remove (s : AtomSet) (a : AtomId) : AtomSet := s.filter (fun x => x != a)

theorem containsAtom_eq_true_iff (s : AtomSet) (a : AtomId) :
    containsAtom s a = true ↔ a ∈ s := by
  induction s with
  | nil => simp [containsAtom]
  | cons x xs ih =>
    simp only [containsAtom, List.any_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · intro h
      rcases h with rfl | hxs
      · exact Or.inl rfl
      · exact Or.inr (ih.mp hxs)
    · intro h
      rcases h with rfl | hxs
      · exact Or.inl rfl
      · exact Or.inr (ih.mpr hxs)

theorem containsAtom_eq_false_iff (s : AtomSet) (a : AtomId) :
    containsAtom s a = false ↔ a ∉ s := by
  rw [← Bool.not_eq_true, containsAtom_eq_true_iff]

theorem subsetBool_eq_true_iff (s1 s2 : AtomSet) :
    subsetBool s1 s2 = true ↔ Subset s1 s2 := by
  simp only [subsetBool, List.all_eq_true, Subset]
  constructor
  · intro h a ha
    exact (containsAtom_eq_true_iff s2 a).mp (h a ha)
  · intro h a ha
    exact (containsAtom_eq_true_iff s2 a).mpr (h a ha)

theorem subset_refl (s : AtomSet) : Subset s s := fun _ h => h

theorem subset_trans {s1 s2 s3 : AtomSet} (h1 : Subset s1 s2) (h2 : Subset s2 s3) :
    Subset s1 s3 := fun a ha => h2 a (h1 a ha)

theorem subset_empty_iff (s : AtomSet) : Subset s [] ↔ ∀ a, a ∉ s := by
  constructor
  · intro h a ha
    have := h a ha
    cases this
  · intro h a ha
    exact False.elim (h a ha)

theorem empty_subset (s : AtomSet) : Subset [] s := by
  intro a ha
  cases ha

theorem mem_union_iff (a : AtomId) (s1 s2 : AtomSet) :
    a ∈ union s1 s2 ↔ a ∈ s1 ∨ a ∈ s2 := by
  simp [union]

theorem subset_union_left (s1 s2 : AtomSet) : Subset s1 (union s1 s2) := by
  intro a ha
  exact (mem_union_iff a s1 s2).mpr (Or.inl ha)

theorem subset_union_right (s1 s2 : AtomSet) : Subset s2 (union s1 s2) := by
  intro a ha
  exact (mem_union_iff a s1 s2).mpr (Or.inr ha)

theorem union_subset_iff {s1 s2 t : AtomSet} :
    Subset (union s1 s2) t ↔ Subset s1 t ∧ Subset s2 t := by
  constructor
  · intro h
    exact ⟨fun a ha => h a ((mem_union_iff a s1 s2).mpr (Or.inl ha)),
           fun a ha => h a ((mem_union_iff a s1 s2).mpr (Or.inr ha))⟩
  · rintro ⟨h1, h2⟩ a ha
    rcases (mem_union_iff a s1 s2).mp ha with ha1 | ha2
    · exact h1 a ha1
    · exact h2 a ha2

theorem union_mono {s1 s2 t1 t2 : AtomSet} (h1 : Subset s1 t1) (h2 : Subset s2 t2) :
    Subset (union s1 s2) (union t1 t2) := by
  intro a ha
  rcases (mem_union_iff a s1 s2).mp ha with ha1 | ha2
  · exact (mem_union_iff a t1 t2).mpr (Or.inl (h1 a ha1))
  · exact (mem_union_iff a t1 t2).mpr (Or.inr (h2 a ha2))

theorem mem_diff_iff (a : AtomId) (s1 s2 : AtomSet) :
    a ∈ diff s1 s2 ↔ a ∈ s1 ∧ a ∉ s2 := by
  simp only [diff, List.mem_filter, Bool.not_eq_true']
  rw [containsAtom_eq_false_iff]

theorem mem_remove_iff (a x : AtomId) (s : AtomSet) :
    a ∈ remove s x ↔ a ∈ s ∧ a ≠ x := by
  simp only [remove, List.mem_filter, bne_iff_ne]

theorem diff_subset_left (s1 s2 : AtomSet) : Subset (diff s1 s2) s1 := by
  intro a ha
  exact ((mem_diff_iff a s1 s2).mp ha).1

theorem diff_empty_iff_subset (s1 s2 : AtomSet) :
    Subset (diff s1 s2) [] ↔ Subset s1 s2 := by
  rw [subset_empty_iff]
  constructor
  · intro h a ha
    by_cases h2 : a ∈ s2
    · exact h2
    · exact False.elim (h a ((mem_diff_iff a s1 s2).mpr ⟨ha, h2⟩))
  · intro h a ha
    rcases (mem_diff_iff a s1 s2).mp ha with ⟨ha1, ha2⟩
    exact ha2 (h a ha1)

theorem eq_nil_iff_subset_nil (s : AtomSet) : s = [] ↔ Subset s [] := by
  constructor
  · rintro rfl; exact empty_subset []
  · intro h
    cases s with
    | nil => rfl
    | cons a rest =>
      have : a ∈ ([] : AtomSet) := h a List.mem_cons_self
      cases this

end AtomSet

/-- Non-failure payload types `T`. -/
inductive BaseTy where
  | int
  | bool
  | str
  | unit
  | pair (t1 t2 : BaseTy)
  deriving DecidableEq, Repr

/-- Zed tagged union type `T | #e1 | #e2 | ...`, represented as `base : BaseTy`
    plus a finite failure-atom set `atoms : AtomSet`. -/
structure UnionTy where
  base  : BaseTy
  atoms : AtomSet
  deriving DecidableEq, Repr

namespace UnionTy

/-- Pure payload type `T` with zero failure atoms (`T | ∅`). -/
def pure (t : BaseTy) : UnionTy := { base := t, atoms := [] }

/-- Adjoin a single failure atom `#e` to produce `u | #e`. -/
def withAtom (u : UnionTy) (a : AtomId) : UnionTy := { u with atoms := a :: u.atoms }

/-- Discharge a set `handled` of failure atoms from `u`. -/
def discharge (u : UnionTy) (handled : AtomSet) : UnionTy :=
  { u with atoms := AtomSet.diff u.atoms handled }

end UnionTy

/-! === PART 2: SUBTYPING & COERCION BARRIER (`CanCoerce`) === -/

/-- Covariant tagged-union coercion: `T | E1` coerces to `T | E2` iff `E1 ⊆ E2`. -/
def CanCoerce (src dst : UnionTy) : Prop :=
  src.base = dst.base ∧ AtomSet.Subset src.atoms dst.atoms

/-- Computable coercion checker. -/
def canCoerceBool (src dst : UnionTy) : Bool :=
  (src.base == dst.base) && AtomSet.subsetBool src.atoms dst.atoms

theorem canCoerceBool_eq_true_iff (src dst : UnionTy) :
    canCoerceBool src dst = true ↔ CanCoerce src dst := by
  simp only [canCoerceBool, Bool.and_eq_true, beq_iff_eq, AtomSet.subsetBool_eq_true_iff, CanCoerce]

theorem CanCoerce.refl (u : UnionTy) : CanCoerce u u :=
  ⟨rfl, AtomSet.subset_refl u.atoms⟩

theorem CanCoerce.trans {u1 u2 u3 : UnionTy}
    (h1 : CanCoerce u1 u2) (h2 : CanCoerce u2 u3) : CanCoerce u1 u3 :=
  ⟨h1.1.trans h2.1, AtomSet.subset_trans h1.2 h2.2⟩

/-- **Core Coercion Barrier**: A tagged union `T | E` coerces to pure `T` if and only if
    every failure atom is absent from `E` (`∀ a, a ∉ E`). -/
theorem coerce_to_pure_iff_no_atoms (t : BaseTy) (E : AtomSet) :
    CanCoerce { base := t, atoms := E } (UnionTy.pure t) ↔ ∀ a : AtomId, a ∉ E := by
  simp only [CanCoerce, UnionTy.pure, true_and, AtomSet.subset_empty_iff]

/-- Equivalent list-emptiness form of the coercion barrier. -/
theorem coerce_to_pure_iff_nil (t : BaseTy) (E : AtomSet) :
    CanCoerce { base := t, atoms := E } (UnionTy.pure t) ↔ E = [] := by
  simp only [CanCoerce, UnionTy.pure, true_and, AtomSet.eq_nil_iff_subset_nil]

/-- **Unignorability of any single atom**: if `#e ∈ E`, `T | E` CANNOT coerce to `T`. -/
theorem no_coerce_to_pure_if_atom_present {t : BaseTy} {E : AtomSet} {e : AtomId}
    (hmem : e ∈ E) : ¬ CanCoerce { base := t, atoms := E } (UnionTy.pure t) := by
  intro h
  exact (coerce_to_pure_iff_no_atoms t E).mp h e hmem

/-- **Partial discharge impossibility**: discharging `H` from `T | E` still blocks
    coercion to `T` whenever some `e ∈ E` is not in `H`. -/
theorem partial_discharge_cannot_coerce_to_pure {t : BaseTy} {E H : AtomSet} {e : AtomId}
    (hmem : e ∈ E) (hnot : e ∉ H) :
    ¬ CanCoerce (({ base := t, atoms := E } : UnionTy).discharge H) (UnionTy.pure t) := by
  apply no_coerce_to_pure_if_atom_present
  exact (AtomSet.mem_diff_iff e E H).mpr ⟨hmem, hnot⟩

/-- **Complete discharge sufficiency**: discharging `H` with `E ⊆ H` allows coercion to `T`. -/
theorem complete_discharge_coerces_to_pure {t : BaseTy} {E H : AtomSet}
    (hsub : AtomSet.Subset E H) :
    CanCoerce (({ base := t, atoms := E } : UnionTy).discharge H) (UnionTy.pure t) := by
  refine ⟨rfl, ?_⟩
  exact (AtomSet.diff_empty_iff_subset E H).mpr hsub

/-- Concrete two-atom union theorem for `T | #e1 | #e2` (`e1 ≠ e2`):
    neither raw `T | #e1 | #e2` nor single-atom discharge can coerce to `T`;
    only discharging both `#e1` and `#e2` enables coercion to `T`. -/
theorem two_atom_union_coercion_barrier (t : BaseTy) (e1 e2 : AtomId) (hne : e1 ≠ e2) :
    let u : UnionTy := { base := t, atoms := [e1, e2] }
    ¬ CanCoerce u (UnionTy.pure t) ∧
    ¬ CanCoerce (u.discharge [e1]) (UnionTy.pure t) ∧
    ¬ CanCoerce (u.discharge [e2]) (UnionTy.pure t) ∧
    CanCoerce (u.discharge [e1, e2]) (UnionTy.pure t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact no_coerce_to_pure_if_atom_present (e := e1) (by simp)
  · apply partial_discharge_cannot_coerce_to_pure (e := e2) (by simp)
    simp [Ne.symm hne]
  · apply partial_discharge_cannot_coerce_to_pure (e := e1) (by simp)
    simp [hne]
  · apply complete_discharge_coerces_to_pure
    intro a ha
    exact ha

/-! === PART 3: ZED EXPRESSION CALCULUS WITH `else`, `match`, PROPAGATION, AND COERCION === -/

mutual
/-- Zed expression language with tagged failure-atom unions, pure coercion boundaries,
    propagating operations, `else` discharge, and `match` arm discharge. -/
inductive Expr where
  | intLit       (n : Int)
  | boolLit      (b : Bool)
  | strLit       (s : String)
  | unitLit
  | var          (x : Nat)
  | pair         (e1 e2 : Expr)
  | fst          (e : Expr)
  | snd          (e : Expr)
  | letIn        (x : Nat) (rhs body : Expr)
  | raise        (a : AtomId) (t : BaseTy)
  | div          (e1 e2 : Expr)
  | ifElse       (cond thn els : Expr)
  | addPure      (e1 e2 : Expr)
  | propAdd      (e1 e2 : Expr)
  | coerceToPure (e : Expr) (t : BaseTy)
  | handleElse   (scrut fallback : Expr)
  | handleMatch  (scrut : Expr) (okVar : Nat) (okBody : Expr) (arms : MatchArms)
  deriving Repr

/-- Sequence of failure-atom `match` arms, optionally terminated by a catch-all wildcard `_ -> body`. -/
inductive MatchArms where
  | nil
  | cons     (tag : AtomId) (body : Expr) (rest : MatchArms)
  | wildcard (body : Expr)
  deriving Repr
end

/-- Explicit failure-atom tags listed in `MatchArms` (before any `wildcard`). -/
def MatchArms.handledTags : MatchArms → AtomSet
  | .nil             => []
  | .cons tag _ rest => tag :: rest.handledTags
  | .wildcard _      => []

/-- Whether `MatchArms` ends with a catch-all wildcard arm `_ -> body`. -/
def MatchArms.hasWildcard : MatchArms → Bool
  | .nil           => false
  | .cons _ _ rest => rest.hasWildcard
  | .wildcard _    => true

/-! === PART 4: FAULT-INSTRUMENTED BIG-STEP OPERATIONAL SEMANTICS === -/

/-- Non-failure runtime values. -/
inductive BaseVal where
  | int  (n : Int)
  | bool (b : Bool)
  | str  (s : String)
  | unit
  | pair (v1 v2 : BaseVal)
  deriving DecidableEq, Repr

/-- Runtime tagged-union value: either a clean payload `ok bv` or a failure atom `fail a`. -/
inductive Val where
  | ok   (v : BaseVal)
  | fail (a : AtomId)
  deriving DecidableEq, Repr

/-- Explicit runtime safety faults that well-typed Zed programs must NEVER trigger. -/
inductive RuntimeFault where
  | unhandledFailureAtPureBoundary (a : AtomId)
  | unhandledFailureInPureOp       (a : AtomId)
  | typeError
  | unboundVar                     (x : Nat)
  deriving DecidableEq, Repr

/-- Outcome of evaluating an expression. -/
inductive EvalResult where
  | val   (v : Val)
  | fault (f : RuntimeFault)
  deriving DecidableEq, Repr

/-- Runtime value environment mapping variable IDs to tagged-union values. -/
abbrev Env := List (Nat × Val)

def Env.lookup (env : Env) (x : Nat) : Option Val :=
  match env with
  | []             => none
  | (y, v) :: rest => if x == y then some v else Env.lookup rest x

mutual
/-- Fault-instrumented big-step evaluator (pure structural recursion, zero `partial`). -/
def eval (env : Env) : Expr → EvalResult
  | .intLit n  => .val (.ok (.int n))
  | .boolLit b => .val (.ok (.bool b))
  | .strLit s  => .val (.ok (.str s))
  | .unitLit   => .val (.ok .unit)
  | .var x     =>
    match Env.lookup env x with
    | some v => .val v
    | none   => .fault (.unboundVar x)
  | .pair e1 e2 =>
    match eval env e1 with
    | .fault f       => .fault f
    | .val (.fail a) => .val (.fail a)
    | .val (.ok v1)  =>
      match eval env e2 with
      | .fault f       => .fault f
      | .val (.fail a) => .val (.fail a)
      | .val (.ok v2)  => .val (.ok (.pair v1 v2))
  | .fst e =>
    match eval env e with
    | .fault f                => .fault f
    | .val (.fail a)          => .val (.fail a)
    | .val (.ok (.pair v1 _)) => .val (.ok v1)
    | .val (.ok _)            => .fault .typeError
  | .snd e =>
    match eval env e with
    | .fault f                => .fault f
    | .val (.fail a)          => .val (.fail a)
    | .val (.ok (.pair _ v2)) => .val (.ok v2)
    | .val (.ok _)            => .fault .typeError
  | .letIn x rhs body =>
    match eval env rhs with
    | .fault f => .fault f
    | .val v   => eval ((x, v) :: env) body
  | .raise a _ => .val (.fail a)
  | .div e1 e2 =>
    match eval env e1 with
    | .fault f       => .fault f
    | .val (.fail a) => .val (.fail a)
    | .val (.ok (.int n1)) =>
      match eval env e2 with
      | .fault f       => .fault f
      | .val (.fail a) => .val (.fail a)
      | .val (.ok (.int n2)) =>
        if n2 == 0 then .val (.fail atomDivByZero)
        else .val (.ok (.int (n1 / n2)))
      | .val (.ok _)   => .fault .typeError
    | .val (.ok _)   => .fault .typeError
  | .ifElse cond thn els =>
    match eval env cond with
    | .fault f              => .fault f
    | .val (.fail a)        => .val (.fail a)
    | .val (.ok (.bool b))  => if b then eval env thn else eval env els
    | .val (.ok _)          => .fault .typeError
  | .addPure e1 e2 =>
    match eval env e1 with
    | .fault f       => .fault f
    | .val (.fail a) => .fault (.unhandledFailureInPureOp a)
    | .val (.ok (.int n1)) =>
      match eval env e2 with
      | .fault f       => .fault f
      | .val (.fail a) => .fault (.unhandledFailureInPureOp a)
      | .val (.ok (.int n2)) => .val (.ok (.int (n1 + n2)))
      | .val (.ok _)   => .fault .typeError
    | .val (.ok _)   => .fault .typeError
  | .propAdd e1 e2 =>
    match eval env e1 with
    | .fault f       => .fault f
    | .val (.fail a) => .val (.fail a)
    | .val (.ok (.int n1)) =>
      match eval env e2 with
      | .fault f       => .fault f
      | .val (.fail a) => .val (.fail a)
      | .val (.ok (.int n2)) => .val (.ok (.int (n1 + n2)))
      | .val (.ok _)   => .fault .typeError
    | .val (.ok _)   => .fault .typeError
  | .coerceToPure e _ =>
    match eval env e with
    | .fault f       => .fault f
    | .val (.fail a) => .fault (.unhandledFailureAtPureBoundary a)
    | .val (.ok bv)  => .val (.ok bv)
  | .handleElse scrut fallback =>
    match eval env scrut with
    | .fault f       => .fault f
    | .val (.ok bv)  => .val (.ok bv)
    | .val (.fail _) => eval env fallback
  | .handleMatch scrut okVar okBody arms =>
    match eval env scrut with
    | .fault f       => .fault f
    | .val (.ok bv)  => eval ((okVar, .ok bv) :: env) okBody
    | .val (.fail a) => evalArms env a arms

/-- Evaluate failure-atom `match` arms in order; unhandled atoms propagate as `.val (.fail a)`. -/
def evalArms (env : Env) (a : AtomId) : MatchArms → EvalResult
  | .nil                  => .val (.fail a)
  | .cons tag body rest   => if tag == a then eval env body else evalArms env a rest
  | .wildcard body        => eval env body
end

/-! === PART 5: VALUE TYPING, STATIC TYPE SYSTEM (`HasType`), AND TYPE CHECKER (`inferType`) === -/

/-- Typing relation for non-failure payload values. -/
inductive BaseValHasTy : BaseVal → BaseTy → Prop where
  | int  (n : Int)    : BaseValHasTy (.int n) .int
  | bool (b : Bool)   : BaseValHasTy (.bool b) .bool
  | str  (s : String) : BaseValHasTy (.str s) .str
  | unit              : BaseValHasTy .unit .unit
  | pair {v1 v2 t1 t2} :
      BaseValHasTy v1 t1 → BaseValHasTy v2 t2 → BaseValHasTy (.pair v1 v2) (.pair t1 t2)

/-- Typing relation for runtime tagged-union values. -/
inductive ValHasTy : Val → UnionTy → Prop where
  | ok   {bv : BaseVal} {u : UnionTy} :
      BaseValHasTy bv u.base → ValHasTy (.ok bv) u
  | fail {a : AtomId} {u : UnionTy} :
      a ∈ u.atoms → ValHasTy (.fail a) u

theorem ValHasTy.weaken {v : Val} {u1 u2 : UnionTy}
    (hv : ValHasTy v u1) (hsub : CanCoerce u1 u2) : ValHasTy v u2 := by
  cases hv with
  | ok hb => exact .ok (hsub.1 ▸ hb)
  | fail hmem => exact .fail (hsub.2 _ hmem)

theorem ValHasTy.pure_is_ok {v : Val} {t : BaseTy} (hv : ValHasTy v (UnionTy.pure t)) :
    ∃ bv : BaseVal, v = .ok bv ∧ BaseValHasTy bv t := by
  cases hv with
  | ok hb => exact ⟨_, rfl, hb⟩
  | fail hmem => cases hmem

/-- Static typing context mapping variable IDs to tagged-union types. -/
abbrev TyCtx := List (Nat × UnionTy)

def TyCtx.lookup (ctx : TyCtx) (x : Nat) : Option UnionTy :=
  match ctx with
  | []             => none
  | (y, u) :: rest => if x == y then some u else TyCtx.lookup rest x

/-- Well-typed runtime environment relative to a static typing context. -/
def EnvWellTyped (env : Env) (ctx : TyCtx) : Prop :=
  ∀ x u, TyCtx.lookup ctx x = some u →
    ∃ v, Env.lookup env x = some v ∧ ValHasTy v u

theorem EnvWellTyped.cons {env : Env} {ctx : TyCtx} {x : Nat} {v : Val} {u : UnionTy}
    (henv : EnvWellTyped env ctx) (hv : ValHasTy v u) :
    EnvWellTyped ((x, v) :: env) ((x, u) :: ctx) := by
  intro y uy hlook
  simp only [TyCtx.lookup] at hlook
  simp only [Env.lookup]
  cases hxy : (y == x)
  · simp [hxy] at hlook ⊢
    exact henv y uy hlook
  · simp [hxy] at hlook ⊢
    subst hlook
    exact hv

mutual
/-- Static typing judgment `HasType ctx e u` for Zed's tagged union type system. -/
inductive HasType : TyCtx → Expr → UnionTy → Prop where
  | intLit (ctx : TyCtx) (n : Int) :
      HasType ctx (.intLit n) (UnionTy.pure .int)
  | boolLit (ctx : TyCtx) (b : Bool) :
      HasType ctx (.boolLit b) (UnionTy.pure .bool)
  | strLit (ctx : TyCtx) (s : String) :
      HasType ctx (.strLit s) (UnionTy.pure .str)
  | unitLit (ctx : TyCtx) :
      HasType ctx .unitLit (UnionTy.pure .unit)
  | var {ctx : TyCtx} {x : Nat} {u : UnionTy} :
      TyCtx.lookup ctx x = some u →
      HasType ctx (.var x) u
  | pair {ctx : TyCtx} {e1 e2 : Expr} {t1 t2 : BaseTy} {E1 E2 : AtomSet} :
      HasType ctx e1 { base := t1, atoms := E1 } →
      HasType ctx e2 { base := t2, atoms := E2 } →
      HasType ctx (.pair e1 e2) { base := .pair t1 t2, atoms := AtomSet.union E1 E2 }
  | fst {ctx : TyCtx} {e : Expr} {t1 t2 : BaseTy} {E : AtomSet} :
      HasType ctx e { base := .pair t1 t2, atoms := E } →
      HasType ctx (.fst e) { base := t1, atoms := E }
  | snd {ctx : TyCtx} {e : Expr} {t1 t2 : BaseTy} {E : AtomSet} :
      HasType ctx e { base := .pair t1 t2, atoms := E } →
      HasType ctx (.snd e) { base := t2, atoms := E }
  | letIn {ctx : TyCtx} {x : Nat} {rhs body : Expr} {u1 u2 : UnionTy} :
      HasType ctx rhs u1 →
      HasType ((x, u1) :: ctx) body u2 →
      HasType ctx (.letIn x rhs body) u2
  | raise (ctx : TyCtx) (a : AtomId) (t : BaseTy) :
      HasType ctx (.raise a t) { base := t, atoms := [a] }
  | div {ctx : TyCtx} {e1 e2 : Expr} {E1 E2 : AtomSet} :
      HasType ctx e1 { base := .int, atoms := E1 } →
      HasType ctx e2 { base := .int, atoms := E2 } →
      HasType ctx (.div e1 e2)
        { base := .int, atoms := AtomSet.union [atomDivByZero] (AtomSet.union E1 E2) }
  | ifElse {ctx : TyCtx} {c t f : Expr} {tb : BaseTy} {Ec Et Ef : AtomSet} :
      HasType ctx c { base := .bool, atoms := Ec } →
      HasType ctx t { base := tb, atoms := Et } →
      HasType ctx f { base := tb, atoms := Ef } →
      HasType ctx (.ifElse c t f)
        { base := tb, atoms := AtomSet.union Ec (AtomSet.union Et Ef) }
  | addPure {ctx : TyCtx} {e1 e2 : Expr} :
      HasType ctx e1 (UnionTy.pure .int) →
      HasType ctx e2 (UnionTy.pure .int) →
      HasType ctx (.addPure e1 e2) (UnionTy.pure .int)
  | propAdd {ctx : TyCtx} {e1 e2 : Expr} {E1 E2 : AtomSet} :
      HasType ctx e1 { base := .int, atoms := E1 } →
      HasType ctx e2 { base := .int, atoms := E2 } →
      HasType ctx (.propAdd e1 e2) { base := .int, atoms := AtomSet.union E1 E2 }
  | coerceToPure {ctx : TyCtx} {e : Expr} {t : BaseTy} :
      HasType ctx e (UnionTy.pure t) →
      HasType ctx (.coerceToPure e t) (UnionTy.pure t)
  | handleElse {ctx : TyCtx} {scrut fallback : Expr} {t : BaseTy} {Es Ef : AtomSet} :
      HasType ctx scrut { base := t, atoms := Es } →
      HasType ctx fallback { base := t, atoms := Ef } →
      HasType ctx (.handleElse scrut fallback) { base := t, atoms := Ef }
  | handleMatch {ctx : TyCtx} {scrut : Expr} {okVar : Nat} {okBody : Expr}
      {arms : MatchArms} {ts tout : BaseTy} {Es Eok Earms : AtomSet} :
      HasType ctx scrut { base := ts, atoms := Es } →
      HasType ((okVar, UnionTy.pure ts) :: ctx) okBody { base := tout, atoms := Eok } →
      ArmsHasType ctx arms Es tout Earms →
      HasType ctx (.handleMatch scrut okVar okBody arms)
        { base := tout, atoms := AtomSet.union Eok Earms }
  | sub {ctx : TyCtx} {e : Expr} {u1 u2 : UnionTy} :
      HasType ctx e u1 →
      CanCoerce u1 u2 →
      HasType ctx e u2

/-- Typing judgment `ArmsHasType ctx arms Es tout Eout` for `match` failure arms:
    given remaining unhandled failure-atom set `Es`, every atom handled by `arms`
    produces `tout | Eout` and any atom left unhandled by `.nil` stays in `Eout`. -/
inductive ArmsHasType : TyCtx → MatchArms → AtomSet → BaseTy → AtomSet → Prop where
  | nil {ctx : TyCtx} {Es : AtomSet} {tout : BaseTy} :
      ArmsHasType ctx .nil Es tout Es
  | cons {ctx : TyCtx} {tag : AtomId} {body : Expr} {rest : MatchArms}
      {Es Ebody Erest : AtomSet} {tout : BaseTy} :
      HasType ctx body { base := tout, atoms := Ebody } →
      ArmsHasType ctx rest (AtomSet.remove Es tag) tout Erest →
      ArmsHasType ctx (.cons tag body rest) Es tout (AtomSet.union Ebody Erest)
  | wildcard {ctx : TyCtx} {body : Expr} {Es Ebody : AtomSet} {tout : BaseTy} :
      HasType ctx body { base := tout, atoms := Ebody } →
      ArmsHasType ctx (.wildcard body) Es tout Ebody
end

mutual
/-- Computable type inference / checker for Zed expressions (pure structural recursion). -/
def inferType (ctx : TyCtx) : Expr → Option UnionTy
  | .intLit _  => some (UnionTy.pure .int)
  | .boolLit _ => some (UnionTy.pure .bool)
  | .strLit _  => some (UnionTy.pure .str)
  | .unitLit   => some (UnionTy.pure .unit)
  | .var x     => TyCtx.lookup ctx x
  | .pair e1 e2 =>
    match inferType ctx e1, inferType ctx e2 with
    | some u1, some u2 =>
      some { base := .pair u1.base u2.base, atoms := AtomSet.union u1.atoms u2.atoms }
    | _, _ => none
  | .fst e =>
    match inferType ctx e with
    | some { base := .pair t1 _, atoms := E } => some { base := t1, atoms := E }
    | _ => none
  | .snd e =>
    match inferType ctx e with
    | some { base := .pair _ t2, atoms := E } => some { base := t2, atoms := E }
    | _ => none
  | .letIn x rhs body =>
    match inferType ctx rhs with
    | some u1 => inferType ((x, u1) :: ctx) body
    | none    => none
  | .raise a t => some { base := t, atoms := [a] }
  | .div e1 e2 =>
    match inferType ctx e1, inferType ctx e2 with
    | some { base := .int, atoms := E1 }, some { base := .int, atoms := E2 } =>
      some { base := .int, atoms := AtomSet.union [atomDivByZero] (AtomSet.union E1 E2) }
    | _, _ => none
  | .ifElse c t f =>
    match inferType ctx c, inferType ctx t, inferType ctx f with
    | some { base := .bool, atoms := Ec },
      some { base := tb1, atoms := Et },
      some { base := tb2, atoms := Ef } =>
      if tb1 == tb2 then
        some { base := tb1, atoms := AtomSet.union Ec (AtomSet.union Et Ef) }
      else none
    | _, _, _ => none
  | .addPure e1 e2 =>
    match inferType ctx e1, inferType ctx e2 with
    | some u1, some u2 =>
      if canCoerceBool u1 (UnionTy.pure .int) && canCoerceBool u2 (UnionTy.pure .int) then
        some (UnionTy.pure .int)
      else none
    | _, _ => none
  | .propAdd e1 e2 =>
    match inferType ctx e1, inferType ctx e2 with
    | some { base := .int, atoms := E1 }, some { base := .int, atoms := E2 } =>
      some { base := .int, atoms := AtomSet.union E1 E2 }
    | _, _ => none
  | .coerceToPure e t =>
    match inferType ctx e with
    | some u =>
      if canCoerceBool u (UnionTy.pure t) then some (UnionTy.pure t) else none
    | none => none
  | .handleElse scrut fallback =>
    match inferType ctx scrut, inferType ctx fallback with
    | some { base := ts, atoms := _ }, some { base := tf, atoms := Ef } =>
      if ts == tf then some { base := ts, atoms := Ef } else none
    | _, _ => none
  | .handleMatch scrut okVar okBody arms =>
    match inferType ctx scrut with
    | none => none
    | some { base := ts, atoms := Es } =>
      match inferType ((okVar, UnionTy.pure ts) :: ctx) okBody with
      | none => none
      | some { base := tout, atoms := Eok } =>
        match inferArms ctx Es tout arms with
        | none       => none
        | some Earms => some { base := tout, atoms := AtomSet.union Eok Earms }

/-- Type-check `MatchArms` against remaining failure set `Es`, discharging each matched tag
    from `Es` (or all remaining atoms on `.wildcard`) and unioning emitted failure atoms. -/
def inferArms (ctx : TyCtx) (Es : AtomSet) (tout : BaseTy) : MatchArms → Option AtomSet
  | .nil => some Es
  | .cons tag body rest =>
    match inferType ctx body, inferArms ctx (AtomSet.remove Es tag) tout rest with
    | some { base := tb, atoms := Eb }, some Erest =>
      if tb == tout then some (AtomSet.union Eb Erest) else none
    | _, _ => none
  | .wildcard body =>
    match inferType ctx body with
    | some { base := tb, atoms := Eb } =>
      if tb == tout then some Eb else none
    | none => none
end

/-! === PART 6: TYPE-CHECKER SOUNDNESS === -/

mutual
/-- Soundness of the computable type checker `inferType` with respect to `HasType`. -/
theorem inferType_sound (ctx : TyCtx) : ∀ (e : Expr) (u : UnionTy),
    inferType ctx e = some u → HasType ctx e u
  | .intLit n, u, h => by
    simp only [inferType, Option.some.injEq] at h; subst h; exact .intLit ctx n
  | .boolLit b, u, h => by
    simp only [inferType, Option.some.injEq] at h; subst h; exact .boolLit ctx b
  | .strLit s, u, h => by
    simp only [inferType, Option.some.injEq] at h; subst h; exact .strLit ctx s
  | .unitLit, u, h => by
    simp only [inferType, Option.some.injEq] at h; subst h; exact .unitLit ctx
  | .var x, u, h => by
    simp only [inferType] at h; exact .var h
  | .pair e1 e2, u, h => by
    simp only [inferType] at h
    cases h1 : inferType ctx e1 with
    | none => simp [h1] at h
    | some u1 =>
      cases h2 : inferType ctx e2 with
      | none => simp [h1, h2] at h
      | some u2 =>
        simp only [h1, h2, Option.some.injEq] at h; subst h
        exact .pair (inferType_sound ctx e1 u1 h1) (inferType_sound ctx e2 u2 h2)
  | .fst e1, u, h => by
    simp only [inferType] at h
    cases h1 : inferType ctx e1 with
    | none => simp [h1] at h
    | some u1 =>
      rcases u1 with ⟨b1, E1⟩
      cases b1 with
      | pair t1 t2 =>
        simp only [h1, Option.some.injEq] at h; subst h
        exact .fst (inferType_sound ctx e1 _ h1)
      | _ => simp [h1] at h
  | .snd e1, u, h => by
    simp only [inferType] at h
    cases h1 : inferType ctx e1 with
    | none => simp [h1] at h
    | some u1 =>
      rcases u1 with ⟨b1, E1⟩
      cases b1 with
      | pair t1 t2 =>
        simp only [h1, Option.some.injEq] at h; subst h
        exact .snd (inferType_sound ctx e1 _ h1)
      | _ => simp [h1] at h
  | .letIn x rhs body, u, h => by
    simp only [inferType] at h
    cases h1 : inferType ctx rhs with
    | none => simp [h1] at h
    | some u1 =>
      simp only [h1] at h
      exact .letIn (inferType_sound ctx rhs u1 h1) (inferType_sound ((x, u1) :: ctx) body u h)
  | .raise a t, u, h => by
    simp only [inferType, Option.some.injEq] at h; subst h; exact .raise ctx a t
  | .div e1 e2, u, h => by
    simp only [inferType] at h
    cases h1 : inferType ctx e1 with
    | none => simp [h1] at h
    | some u1 =>
      rcases u1 with ⟨b1, E1⟩
      cases b1 with
      | int =>
        cases h2 : inferType ctx e2 with
        | none => simp [h1, h2] at h
        | some u2 =>
          rcases u2 with ⟨b2, E2⟩
          cases b2 with
          | int =>
            simp only [h1, h2, Option.some.injEq] at h; subst h
            exact .div (inferType_sound ctx e1 _ h1) (inferType_sound ctx e2 _ h2)
          | _ => simp [h1, h2] at h
      | _ => simp [h1] at h
  | .ifElse c t f, u, h => by
    simp only [inferType] at h
    cases hc : inferType ctx c with
    | none => simp [hc] at h
    | some uc =>
      rcases uc with ⟨bc, Ec⟩
      cases bc with
      | bool =>
        cases ht : inferType ctx t with
        | none => simp [hc, ht] at h
        | some ut =>
          rcases ut with ⟨bt, Et⟩
          cases hf : inferType ctx f with
          | none => simp [hc, ht, hf] at h
          | some uf =>
            rcases uf with ⟨bf, Ef⟩
            simp only [hc, ht, hf] at h
            split at h
            · next heq =>
              have hbf : bt = bf := beq_iff_eq.mp heq
              subst hbf
              cases h
              exact .ifElse (inferType_sound ctx c _ hc)
                            (inferType_sound ctx t _ ht)
                            (inferType_sound ctx f _ hf)
            · cases h
      | _ => simp [hc] at h
  | .addPure e1 e2, u, h => by
    simp only [inferType] at h
    cases h1 : inferType ctx e1 with
    | none => simp [h1] at h
    | some u1 =>
      cases h2 : inferType ctx e2 with
      | none => simp [h1, h2] at h
      | some u2 =>
        simp only [h1, h2] at h
        split at h
        · next hcond =>
          cases h
          simp only [Bool.and_eq_true, canCoerceBool_eq_true_iff] at hcond
          exact .addPure (.sub (inferType_sound ctx e1 u1 h1) hcond.1)
                         (.sub (inferType_sound ctx e2 u2 h2) hcond.2)
        · cases h
  | .propAdd e1 e2, u, h => by
    simp only [inferType] at h
    cases h1 : inferType ctx e1 with
    | none => simp [h1] at h
    | some u1 =>
      rcases u1 with ⟨b1, E1⟩
      cases b1 with
      | int =>
        cases h2 : inferType ctx e2 with
        | none => simp [h1, h2] at h
        | some u2 =>
          rcases u2 with ⟨b2, E2⟩
          cases b2 with
          | int =>
            simp only [h1, h2, Option.some.injEq] at h; subst h
            exact .propAdd (inferType_sound ctx e1 _ h1) (inferType_sound ctx e2 _ h2)
          | _ => simp [h1, h2] at h
      | _ => simp [h1] at h
  | .coerceToPure e1 t, u, h => by
    simp only [inferType] at h
    cases h1 : inferType ctx e1 with
    | none => simp [h1] at h
    | some u1 =>
      simp only [h1] at h
      split at h
      · next hc =>
        cases h
        exact .coerceToPure
          (.sub (inferType_sound ctx e1 u1 h1) ((canCoerceBool_eq_true_iff _ _).mp hc))
      · cases h
  | .handleElse scrut fallback, u, h => by
    simp only [inferType] at h
    cases h1 : inferType ctx scrut with
    | none => simp [h1] at h
    | some u1 =>
      rcases u1 with ⟨ts, Es⟩
      cases h2 : inferType ctx fallback with
      | none => simp [h1, h2] at h
      | some u2 =>
        rcases u2 with ⟨tf, Ef⟩
        simp only [h1, h2] at h
        split at h
        · next heq =>
          have htf : ts = tf := beq_iff_eq.mp heq
          subst htf
          cases h
          exact .handleElse (inferType_sound ctx scrut _ h1) (inferType_sound ctx fallback _ h2)
        · cases h
  | .handleMatch scrut okVar okBody arms, u, h => by
    simp only [inferType] at h
    cases hs : inferType ctx scrut with
    | none => simp [hs] at h
    | some us =>
      rcases us with ⟨ts, Es⟩
      simp only [hs] at h
      cases hok : inferType ((okVar, UnionTy.pure ts) :: ctx) okBody with
      | none => simp [hok] at h
      | some uok =>
        rcases uok with ⟨tout, Eok⟩
        simp only [hok] at h
        cases har : inferArms ctx Es tout arms with
        | none => simp [har] at h
        | some Earms =>
          simp only [har, Option.some.injEq] at h
          subst h
          exact .handleMatch
            (inferType_sound ctx scrut _ hs)
            (inferType_sound ((okVar, UnionTy.pure ts) :: ctx) okBody _ hok)
            (inferArms_sound ctx Es tout arms Earms har)

/-- Soundness of `inferArms` with respect to `ArmsHasType`. -/
theorem inferArms_sound (ctx : TyCtx) (Es : AtomSet) (tout : BaseTy) :
    ∀ (arms : MatchArms) (Eout : AtomSet),
      inferArms ctx Es tout arms = some Eout → ArmsHasType ctx arms Es tout Eout
  | .nil, Eout, h => by
    simp only [inferArms, Option.some.injEq] at h; subst h; exact .nil
  | .cons tag body rest, Eout, h => by
    simp only [inferArms] at h
    cases hbody : inferType ctx body with
    | none => simp [hbody] at h
    | some ub =>
      rcases ub with ⟨tb, Eb⟩
      cases hrest : inferArms ctx (AtomSet.remove Es tag) tout rest with
      | none => simp [hbody, hrest] at h
      | some Erest =>
        simp only [hbody, hrest] at h
        split at h
        · next heq =>
          have htb : tb = tout := beq_iff_eq.mp heq
          rw [htb] at hbody
          cases h
          exact .cons
            (inferType_sound ctx body _ hbody)
            (inferArms_sound ctx (AtomSet.remove Es tag) tout rest Erest hrest)
        · cases h
  | .wildcard body, Eout, h => by
    simp only [inferArms] at h
    cases hbody : inferType ctx body with
    | none => simp [hbody] at h
    | some ub =>
      rcases ub with ⟨tb, Eb⟩
      simp only [hbody] at h
      split at h
      · next heq =>
        have htb : tb = tout := beq_iff_eq.mp heq
        subst htb
        cases h
        exact .wildcard (inferType_sound ctx body _ hbody)
      · cases h
end

/-! === PART 7: TYPE PRESERVATION, FAULT-FREEDOM, AND UNIGNORABILITY === -/

mutual
/-- **Type Preservation & Progress (Fault-Freedom)** for `HasType`:
    Every well-typed Zed expression `HasType ctx e u` in a well-typed environment
    evaluates to a value `Val` of type `u`, and NEVER triggers any `RuntimeFault`. -/
theorem eval_preservation_and_progress {ctx : TyCtx} {e : Expr} {u : UnionTy}
    (hty : HasType ctx e u) {env : Env} (henv : EnvWellTyped env ctx) :
    ∃ v : Val, eval env e = .val v ∧ ValHasTy v u := by
  match hty with
  | .intLit _ n =>
    exact ⟨.ok (.int n), rfl, .ok (.int n)⟩
  | .boolLit _ b =>
    exact ⟨.ok (.bool b), rfl, .ok (.bool b)⟩
  | .strLit _ s =>
    exact ⟨.ok (.str s), rfl, .ok (.str s)⟩
  | .unitLit _ =>
    exact ⟨.ok .unit, rfl, .ok .unit⟩
  | .var hlook =>
    rcases henv _ _ hlook with ⟨v, hval, hvty⟩
    exact ⟨v, by simp [eval, hval], hvty⟩
  | .pair h1 h2 =>
    rcases eval_preservation_and_progress h1 henv with ⟨v1, hev1, hv1⟩
    cases hv1 with
    | @fail a _ hmem1 =>
      refine ⟨.fail a, by simp [eval, hev1], .fail ?_⟩
      exact (AtomSet.mem_union_iff a _ _).mpr (Or.inl hmem1)
    | @ok bv1 _ hb1 =>
      rcases eval_preservation_and_progress h2 henv with ⟨v2, hev2, hv2⟩
      cases hv2 with
      | @fail a _ hmem2 =>
        refine ⟨.fail a, by simp [eval, hev1, hev2], .fail ?_⟩
        exact (AtomSet.mem_union_iff a _ _).mpr (Or.inr hmem2)
      | @ok bv2 _ hb2 =>
        exact ⟨.ok (.pair bv1 bv2), by simp [eval, hev1, hev2], .ok (.pair hb1 hb2)⟩
  | .fst h1 =>
    rcases eval_preservation_and_progress h1 henv with ⟨v1, hev1, hv1⟩
    cases hv1 with
    | @fail a _ hmem => exact ⟨.fail a, by simp [eval, hev1], .fail hmem⟩
    | @ok bv _ hb =>
      cases hb with
      | pair hba _ => exact ⟨.ok _, by simp [eval, hev1], .ok hba⟩
  | .snd h1 =>
    rcases eval_preservation_and_progress h1 henv with ⟨v1, hev1, hv1⟩
    cases hv1 with
    | @fail a _ hmem => exact ⟨.fail a, by simp [eval, hev1], .fail hmem⟩
    | @ok bv _ hb =>
      cases hb with
      | pair _ hbb => exact ⟨.ok _, by simp [eval, hev1], .ok hbb⟩
  | .letIn h1 h2 =>
    rcases eval_preservation_and_progress h1 henv with ⟨v1, hev1, hv1⟩
    rcases eval_preservation_and_progress h2 (henv.cons hv1) with ⟨v2, hev2, hv2⟩
    exact ⟨v2, by simp [eval, hev1, hev2], hv2⟩
  | .raise _ a _ =>
    exact ⟨.fail a, rfl, .fail List.mem_cons_self⟩
  | .div h1 h2 =>
    rcases eval_preservation_and_progress h1 henv with ⟨v1, hev1, hv1⟩
    cases hv1 with
    | @fail a _ hmem1 =>
      refine ⟨.fail a, by simp [eval, hev1], .fail ?_⟩
      exact (AtomSet.mem_union_iff a _ _).mpr
        (Or.inr ((AtomSet.mem_union_iff a _ _).mpr (Or.inl hmem1)))
    | @ok bv1 _ hb1 =>
      cases hb1 with
      | int n1 =>
        rcases eval_preservation_and_progress h2 henv with ⟨v2, hev2, hv2⟩
        cases hv2 with
        | @fail a _ hmem2 =>
          refine ⟨.fail a, by simp [eval, hev1, hev2], .fail ?_⟩
          exact (AtomSet.mem_union_iff a _ _).mpr
            (Or.inr ((AtomSet.mem_union_iff a _ _).mpr (Or.inr hmem2)))
        | @ok bv2 _ hb2 =>
          cases hb2 with
          | int n2 =>
            by_cases hz : n2 == 0
            · refine ⟨.fail atomDivByZero, by simp [eval, hev1, hev2, hz], .fail ?_⟩
              exact (AtomSet.mem_union_iff _ _ _).mpr (Or.inl List.mem_cons_self)
            · exact ⟨.ok (.int (n1 / n2)), by simp [eval, hev1, hev2, hz], .ok (.int _)⟩
  | .ifElse hc ht hf =>
    rcases eval_preservation_and_progress hc henv with ⟨vc, hevc, hvc⟩
    cases hvc with
    | @fail a _ hmemc =>
      refine ⟨.fail a, by simp [eval, hevc], .fail ?_⟩
      exact (AtomSet.mem_union_iff a _ _).mpr (Or.inl hmemc)
    | @ok bvc _ hbc =>
      cases hbc with
      | bool b =>
        cases b with
        | true =>
          rcases eval_preservation_and_progress ht henv with ⟨vt, hevt, hvt⟩
          refine ⟨vt, by simp [eval, hevc, hevt], ValHasTy.weaken hvt ⟨rfl, ?_⟩⟩
          exact AtomSet.subset_trans (AtomSet.subset_union_left _ _)
            (AtomSet.subset_union_right _ _)
        | false =>
          rcases eval_preservation_and_progress hf henv with ⟨vf, hevf, hvf⟩
          refine ⟨vf, by simp [eval, hevc, hevf], ValHasTy.weaken hvf ⟨rfl, ?_⟩⟩
          exact AtomSet.subset_trans (AtomSet.subset_union_right _ _)
            (AtomSet.subset_union_right _ _)
  | .addPure h1 h2 =>
    rcases eval_preservation_and_progress h1 henv with ⟨v1, hev1, hv1⟩
    rcases ValHasTy.pure_is_ok hv1 with ⟨bv1, rfl, hbv1⟩
    cases hbv1 with
    | int n1 =>
      rcases eval_preservation_and_progress h2 henv with ⟨v2, hev2, hv2⟩
      rcases ValHasTy.pure_is_ok hv2 with ⟨bv2, rfl, hbv2⟩
      cases hbv2 with
      | int n2 =>
        exact ⟨.ok (.int (n1 + n2)), by simp [eval, hev1, hev2], .ok (.int _)⟩
  | .propAdd h1 h2 =>
    rcases eval_preservation_and_progress h1 henv with ⟨v1, hev1, hv1⟩
    cases hv1 with
    | @fail a _ hmem1 =>
      refine ⟨.fail a, by simp [eval, hev1], .fail ?_⟩
      exact (AtomSet.mem_union_iff a _ _).mpr (Or.inl hmem1)
    | @ok bv1 _ hb1 =>
      cases hb1 with
      | int n1 =>
        rcases eval_preservation_and_progress h2 henv with ⟨v2, hev2, hv2⟩
        cases hv2 with
        | @fail a _ hmem2 =>
          refine ⟨.fail a, by simp [eval, hev1, hev2], .fail ?_⟩
          exact (AtomSet.mem_union_iff a _ _).mpr (Or.inr hmem2)
        | @ok bv2 _ hb2 =>
          cases hb2 with
          | int n2 =>
            exact ⟨.ok (.int (n1 + n2)), by simp [eval, hev1, hev2], .ok (.int _)⟩
  | .coerceToPure h1 =>
    rcases eval_preservation_and_progress h1 henv with ⟨v1, hev1, hv1⟩
    rcases ValHasTy.pure_is_ok hv1 with ⟨bv1, rfl, hbv1⟩
    exact ⟨.ok bv1, by simp [eval, hev1], .ok hbv1⟩
  | .handleElse hs hf =>
    rcases eval_preservation_and_progress hs henv with ⟨vs, hevs, hvs⟩
    cases hvs with
    | @ok bvs _ hbs =>
      exact ⟨.ok bvs, by simp [eval, hevs], .ok hbs⟩
    | fail _ =>
      rcases eval_preservation_and_progress hf henv with ⟨vf, hevf, hvf⟩
      exact ⟨vf, by simp [eval, hevs, hevf], hvf⟩
  | .handleMatch hs hok harms =>
    rcases eval_preservation_and_progress hs henv with ⟨vs, hevs, hvs⟩
    cases hvs with
    | @ok bvs _ hbs =>
      rcases eval_preservation_and_progress hok (henv.cons (.ok hbs)) with ⟨vok, hevok, hvok⟩
      refine ⟨vok, by simp [eval, hevs, hevok], ValHasTy.weaken hvok ⟨rfl, ?_⟩⟩
      exact AtomSet.subset_union_left _ _
    | @fail a _ hmem =>
      rcases evalArms_preservation_and_progress harms henv hmem with ⟨va, heva, hva⟩
      refine ⟨va, by simp [eval, hevs, heva], ValHasTy.weaken hva ⟨rfl, ?_⟩⟩
      exact AtomSet.subset_union_right _ _
  | .sub h1 hsub =>
    rcases eval_preservation_and_progress h1 henv with ⟨v, hev, hv⟩
    exact ⟨v, hev, ValHasTy.weaken hv hsub⟩

/-- **Type Preservation & Progress** for `MatchArms`:
    matching a failure atom `a ∈ Es` against well-typed `arms` always yields a value
    typed at `tout | Eout` (never a runtime fault). -/
theorem evalArms_preservation_and_progress {ctx : TyCtx} {arms : MatchArms}
    {Es Eout : AtomSet} {tout : BaseTy}
    (harms : ArmsHasType ctx arms Es tout Eout)
    {env : Env} (henv : EnvWellTyped env ctx)
    {a : AtomId} (hmem : a ∈ Es) :
    ∃ v : Val, evalArms env a arms = .val v ∧ ValHasTy v { base := tout, atoms := Eout } := by
  match harms with
  | .nil =>
    exact ⟨.fail a, rfl, .fail hmem⟩
  | .cons hbody hrest =>
    rename_i tag body rest Ebody Erest
    simp only [evalArms]
    cases htag : (tag == a)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hneq : a ≠ tag := fun h => by
        rw [h, beq_self_eq_true] at htag
        cases htag
      have hmemRem : a ∈ AtomSet.remove Es tag :=
        (AtomSet.mem_remove_iff a tag Es).mpr ⟨hmem, hneq⟩
      rcases evalArms_preservation_and_progress hrest henv hmemRem with ⟨v, hev, hv⟩
      exact ⟨v, hev, ValHasTy.weaken hv ⟨rfl, AtomSet.subset_union_right Ebody Erest⟩⟩
    · simp only [↓reduceIte]
      rcases eval_preservation_and_progress hbody henv with ⟨v, hev, hv⟩
      exact ⟨v, hev, ValHasTy.weaken hv ⟨rfl, AtomSet.subset_union_left Ebody Erest⟩⟩
  | .wildcard hbody =>
    exact eval_preservation_and_progress hbody henv
end

/-- **Fault-Freedom**: No well-typed Zed expression can ever evaluate to a `RuntimeFault`. -/
theorem well_typed_never_faults {ctx : TyCtx} {e : Expr} {u : UnionTy} {env : Env}
    (hty : HasType ctx e u) (henv : EnvWellTyped env ctx) (f : RuntimeFault) :
    eval env e ≠ .fault f := by
  rcases eval_preservation_and_progress hty henv with ⟨v, hev, _⟩
  rw [hev]
  intro h
  cases h

/-- **Pure-Boundary Totality (Unhandled Failures Statically Impossible)**:
    Any expression typed at pure `T` (`UnionTy.pure T`) is guaranteed to evaluate
    to a non-failure payload `.val (.ok bv)` of type `T` — never `.val (.fail a)`
    and never a runtime fault. -/
theorem pure_type_never_fails {ctx : TyCtx} {e : Expr} {t : BaseTy} {env : Env}
    (hty : HasType ctx e (UnionTy.pure t)) (henv : EnvWellTyped env ctx) :
    ∃ bv : BaseVal, eval env e = .val (.ok bv) ∧ BaseValHasTy bv t := by
  rcases eval_preservation_and_progress hty henv with ⟨v, hev, hv⟩
  rcases ValHasTy.pure_is_ok hv with ⟨bv, rfl, hbv⟩
  exact ⟨bv, hev, hbv⟩

/-- **Pure-Coercion Boundary Soundness**:
    If `coerceToPure e t` is well-typed, then evaluating it always yields a clean
    payload `bv : t` and never triggers `unhandledFailureAtPureBoundary`. -/
theorem coerceToPure_always_ok {ctx : TyCtx} {e : Expr} {t : BaseTy} {env : Env}
    (hty : HasType ctx (.coerceToPure e t) (UnionTy.pure t)) (henv : EnvWellTyped env ctx) :
    ∃ bv : BaseVal, eval env (.coerceToPure e t) = .val (.ok bv) ∧ BaseValHasTy bv t :=
  pure_type_never_fails hty henv

/-! === PART 8: DISCHARGE SOUNDNESS (`else`, `match`, STAGED DISCHARGE) & MASTER THEOREM === -/

/-- Inductive predicate asserting that every arm body in `MatchArms` is pure `tout`. -/
inductive ArmsAllPure (ctx : TyCtx) (tout : BaseTy) : MatchArms → Prop where
  | nil : ArmsAllPure ctx tout .nil
  | cons {tag : AtomId} {body : Expr} {rest : MatchArms} :
      HasType ctx body (UnionTy.pure tout) →
      ArmsAllPure ctx tout rest →
      ArmsAllPure ctx tout (.cons tag body rest)
  | wildcard {body : Expr} :
      HasType ctx body (UnionTy.pure tout) →
      ArmsAllPure ctx tout (.wildcard body)

theorem arms_all_pure_residual {ctx : TyCtx} {tout : BaseTy}
    {arms : MatchArms} (hpure : ArmsAllPure ctx tout arms) :
    ∀ (Es : AtomSet),
      ∃ Eout, ArmsHasType ctx arms Es tout Eout ∧
        (arms.hasWildcard = true → AtomSet.Subset Eout []) ∧
        (arms.hasWildcard = false → AtomSet.Subset Eout (AtomSet.diff Es arms.handledTags)) := by
  induction hpure with
  | nil =>
    intro Es
    refine ⟨Es, .nil, ?_, ?_⟩
    · intro h; cases h
    · intro _ a ha
      exact (AtomSet.mem_diff_iff a Es []).mpr ⟨ha, by simp⟩
  | @cons tag body rest hbody _ ih =>
    intro Es
    rcases ih (AtomSet.remove Es tag) with ⟨Erest, hrest, hwild, hnowild⟩
    refine ⟨AtomSet.union [] Erest, .cons hbody hrest, ?_, ?_⟩
    · intro hw
      have hw' : rest.hasWildcard = true := hw
      have hsub := hwild hw'
      intro a ha
      exact hsub a ha
    · intro hnw
      have hnw' : rest.hasWildcard = false := hnw
      have hsub := hnowild hnw'
      intro a ha
      have ha' : a ∈ AtomSet.diff (AtomSet.remove Es tag) rest.handledTags := hsub a ha
      rcases (AtomSet.mem_diff_iff a _ _).mp ha' with ⟨hrem, hnotrest⟩
      rcases (AtomSet.mem_remove_iff a tag Es).mp hrem with ⟨haEs, hneq⟩
      refine (AtomSet.mem_diff_iff a Es (tag :: rest.handledTags)).mpr ⟨haEs, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨hneq, hnotrest⟩
  | @wildcard body hbody =>
    intro Es
    refine ⟨[], .wildcard hbody, ?_, ?_⟩
    · intro _; exact AtomSet.empty_subset []
    · intro h; cases h

/-- **`else` Total Discharge Theorem**:
    Given `scrut : T | Es` (with ANY failure-atom set `Es`) and a pure fallback
    `fallback : T`, `handleElse scrut fallback` has pure type `T`, coerces cleanly
    to `T`, and always evaluates to a clean payload `bv : T`. -/
theorem else_discharges_all_atoms {ctx : TyCtx} {scrut fallback : Expr} {t : BaseTy} {Es : AtomSet}
    (hs : HasType ctx scrut { base := t, atoms := Es })
    (hf : HasType ctx fallback (UnionTy.pure t)) :
    HasType ctx (.coerceToPure (.handleElse scrut fallback) t) (UnionTy.pure t) ∧
    ∀ env, EnvWellTyped env ctx →
      ∃ bv : BaseVal, eval env (.coerceToPure (.handleElse scrut fallback) t) = .val (.ok bv) ∧
                      BaseValHasTy bv t := by
  have hdisch : HasType ctx (.handleElse scrut fallback) (UnionTy.pure t) :=
    .handleElse hs hf
  have hcoerce : HasType ctx (.coerceToPure (.handleElse scrut fallback) t) (UnionTy.pure t) :=
    .coerceToPure hdisch
  exact ⟨hcoerce, fun env henv => pure_type_never_fails hcoerce henv⟩

/-- **`match` Exhaustive Discharge Theorem (without or with wildcard)**:
    Given `scrut : Ts | Es`, pure `okBody : Tout`, and pure arms `ArmsAllPure ctx tout arms`,
    if either `arms.hasWildcard = true` OR `Es ⊆ arms.handledTags`, then
    `handleMatch scrut okVar okBody arms` discharges every atom in `Es`, coerces cleanly
    to `Tout`, and always evaluates to a clean payload `bv : Tout`. -/
theorem match_exhaustive_discharges_all_atoms {ctx : TyCtx} {scrut okBody : Expr}
    {okVar : Nat} {arms : MatchArms} {ts tout : BaseTy} {Es : AtomSet}
    (hs : HasType ctx scrut { base := ts, atoms := Es })
    (hok : HasType ((okVar, UnionTy.pure ts) :: ctx) okBody (UnionTy.pure tout))
    (hpure : ArmsAllPure ctx tout arms)
    (hexh : arms.hasWildcard = true ∨ AtomSet.Subset Es arms.handledTags) :
    HasType ctx (.coerceToPure (.handleMatch scrut okVar okBody arms) tout) (UnionTy.pure tout) ∧
    ∀ env, EnvWellTyped env ctx →
      ∃ bv : BaseVal,
        eval env (.coerceToPure (.handleMatch scrut okVar okBody arms) tout) = .val (.ok bv) ∧
        BaseValHasTy bv tout := by
  rcases arms_all_pure_residual hpure Es with ⟨Eout, harms, hwild, hnowild⟩
  have hEoutEmpty : AtomSet.Subset Eout [] := by
    cases hw : arms.hasWildcard with
    | true => exact hwild hw
    | false =>
      rcases hexh with hwt | hsub
      · rw [hw] at hwt; cases hwt
      · exact AtomSet.subset_trans (hnowild hw)
          ((AtomSet.diff_empty_iff_subset Es arms.handledTags).mpr hsub)
  have hmatch : HasType ctx (.handleMatch scrut okVar okBody arms) (UnionTy.pure tout) := by
    have hraw : HasType ctx (.handleMatch scrut okVar okBody arms)
        { base := tout, atoms := AtomSet.union [] Eout } :=
      .handleMatch hs hok harms
    exact .sub hraw ⟨rfl, hEoutEmpty⟩
  have hcoerce : HasType ctx (.coerceToPure (.handleMatch scrut okVar okBody arms) tout)
      (UnionTy.pure tout) := .coerceToPure hmatch
  exact ⟨hcoerce, fun env henv => pure_type_never_fails hcoerce henv⟩

/-- **Staged Discharge Theorem (`match` + `else`)**:
    Partially discharging `arms` via `match` and discharging all remaining failure atoms
    with an outer pure `else` fallback yields pure `Tout` and coerces cleanly. -/
theorem staged_match_then_else_discharges_all {ctx : TyCtx} {scrut okBody fallback : Expr}
    {okVar : Nat} {arms : MatchArms} {ts tout : BaseTy} {Es : AtomSet}
    (hs : HasType ctx scrut { base := ts, atoms := Es })
    (hok : HasType ((okVar, UnionTy.pure ts) :: ctx) okBody (UnionTy.pure tout))
    (hpure : ArmsAllPure ctx tout arms)
    (hfb : HasType ctx fallback (UnionTy.pure tout)) :
    HasType ctx (.coerceToPure (.handleElse (.handleMatch scrut okVar okBody arms) fallback) tout)
      (UnionTy.pure tout) := by
  rcases arms_all_pure_residual hpure Es with ⟨Eout, harms, _, _⟩
  exact .coerceToPure (.handleElse (.handleMatch hs hok harms) hfb)

/-- **Propagation Soundness Theorem**:
    When `e1 : int | E1` and `e2 : int | E2` are combined with `propAdd`, every failure
    atom from either operand is preserved in `E1 ∪ E2`, and if `e1` or `e2` fails with `#a`,
    `propAdd e1 e2` propagates `.val (.fail a)` with `a ∈ E1 ∪ E2`. -/
theorem propAdd_propagates_failure_atoms {ctx : TyCtx} {e1 e2 : Expr} {E1 E2 : AtomSet} {env : Env}
    (h1 : HasType ctx e1 { base := .int, atoms := E1 })
    (h2 : HasType ctx e2 { base := .int, atoms := E2 })
    (henv : EnvWellTyped env ctx) :
    (∀ a, eval env e1 = .val (.fail a) →
      eval env (.propAdd e1 e2) = .val (.fail a) ∧ a ∈ AtomSet.union E1 E2) ∧
    (∀ n1 a, eval env e1 = .val (.ok (.int n1)) → eval env e2 = .val (.fail a) →
      eval env (.propAdd e1 e2) = .val (.fail a) ∧ a ∈ AtomSet.union E1 E2) := by
  constructor
  · intro a hev1
    rcases eval_preservation_and_progress h1 henv with ⟨v1, h1v, hv1⟩
    rw [hev1] at h1v
    cases h1v
    cases hv1 with
    | fail hmem =>
      exact ⟨by simp [eval, hev1], (AtomSet.mem_union_iff _ _ _).mpr (Or.inl hmem)⟩
  · intro n1 a hev1 hev2
    rcases eval_preservation_and_progress h2 henv with ⟨v2, h2v, hv2⟩
    rw [hev2] at h2v
    cases h2v
    cases hv2 with
    | fail hmem =>
      exact ⟨by simp [eval, hev1, hev2], (AtomSet.mem_union_iff _ _ _).mpr (Or.inr hmem)⟩

/-- **Master Soundness Theorem (`failure_atom_unignorable_exhaustive_master_sound`)**:
    Unifies all core guarantees of Zed's unignorable failure-atom tagged union type system:
    1. Coercion barrier: `T | E` coerces to `T` iff `E` has zero failure atoms.
    2. Partial discharge impossibility: any unhandled atom `e ∈ E \ H` blocks coercion to `T`.
    3. Type-checker soundness: `inferType ctx e = some u → HasType ctx e u`.
    4. Type preservation & zero runtime faults: well-typed expressions never fault.
    5. Pure-boundary totality: pure-typed expressions always yield `.val (.ok bv)` (never `.fail`).
    6. `else` total discharge: pure `else` discharges all atoms and enables coercion to `T`.
    7. `match` exhaustive discharge: covering all atoms in `E` (explicitly or via wildcard)
       with pure arms enables coercion to `T`. -/
theorem failure_atom_unignorable_exhaustive_master_sound :
    (∀ (t : BaseTy) (E : AtomSet),
      CanCoerce { base := t, atoms := E } (UnionTy.pure t) ↔ ∀ a : AtomId, a ∉ E) ∧
    (∀ (t : BaseTy) (E H : AtomSet) (e : AtomId),
      e ∈ E → e ∉ H →
      ¬ CanCoerce (({ base := t, atoms := E } : UnionTy).discharge H) (UnionTy.pure t)) ∧
    (∀ (ctx : TyCtx) (e : Expr) (u : UnionTy),
      inferType ctx e = some u → HasType ctx e u) ∧
    (∀ (ctx : TyCtx) (e : Expr) (u : UnionTy) (env : Env),
      HasType ctx e u → EnvWellTyped env ctx →
      (∃ v, eval env e = .val v ∧ ValHasTy v u) ∧ (∀ f, eval env e ≠ .fault f)) ∧
    (∀ (ctx : TyCtx) (e : Expr) (t : BaseTy) (env : Env),
      HasType ctx e (UnionTy.pure t) → EnvWellTyped env ctx →
      ∃ bv, eval env e = .val (.ok bv) ∧ BaseValHasTy bv t) ∧
    (∀ (ctx : TyCtx) (scrut fallback : Expr) (t : BaseTy) (Es : AtomSet),
      HasType ctx scrut { base := t, atoms := Es } →
      HasType ctx fallback (UnionTy.pure t) →
      HasType ctx (.coerceToPure (.handleElse scrut fallback) t) (UnionTy.pure t)) ∧
    (∀ (ctx : TyCtx) (scrut okBody : Expr) (okVar : Nat) (arms : MatchArms)
       (ts tout : BaseTy) (Es : AtomSet),
      HasType ctx scrut { base := ts, atoms := Es } →
      HasType ((okVar, UnionTy.pure ts) :: ctx) okBody (UnionTy.pure tout) →
      ArmsAllPure ctx tout arms →
      (arms.hasWildcard = true ∨ AtomSet.Subset Es arms.handledTags) →
      HasType ctx (.coerceToPure (.handleMatch scrut okVar okBody arms) tout)
        (UnionTy.pure tout)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact coerce_to_pure_iff_no_atoms
  · intro t E H e hmem hnot
    exact partial_discharge_cannot_coerce_to_pure hmem hnot
  · intro ctx e u h
    exact inferType_sound ctx e u h
  · intro ctx e u env hty henv
    exact ⟨eval_preservation_and_progress hty henv, well_typed_never_faults hty henv⟩
  · intro ctx e t env hty henv
    exact pure_type_never_fails hty henv
  · intro ctx scrut fallback t Es hs hf
    exact (else_discharges_all_atoms hs hf).1
  · intro ctx scrut okBody okVar arms ts tout Es hs hok hpure hexh
    exact (match_exhaustive_discharges_all_atoms hs hok hpure hexh).1

/-! === PART 9: CONSTRUCTIVE NEGATIVE CONTROLS & POSITIVE EXECUTABLE WITNESSES === -/

/-- Helper expression of type `int | #divByZero | #outOfBounds` (`T | #e1 | #e2`). -/
def twoAtomExpr (flag : Bool) : Expr :=
  .ifElse (.boolLit flag)
    (.raise atomDivByZero .int)
    (.raise atomOutOfBounds .int)

/-- Negative Control 1: Attempting to coerce `int | #divByZero | #outOfBounds` directly
    to pure `int` is rejected statically (`inferType = none`) and would fault at runtime
    with `unhandledFailureAtPureBoundary`. -/
theorem neg_ctrl_direct_coerce_two_atoms_rejected :
    let bad := Expr.coerceToPure (twoAtomExpr true) .int
    inferType [] bad = none ∧
    eval [] bad = .fault (.unhandledFailureAtPureBoundary atomDivByZero) := by
  constructor <;> decide

/-- Negative Control 2: Discharging ONLY `#divByZero` via `match` on `int | #divByZero | #outOfBounds`
    still leaves `#outOfBounds` undischarged, so coercing to `int` is rejected statically
    (`inferType = none`), and when `#outOfBounds` fires at runtime the unguarded coercion faults! -/
theorem neg_ctrl_partial_match_still_cannot_coerce :
    let partialMatch :=
      Expr.handleMatch (twoAtomExpr false) 0 (.var 0)
        (.cons atomDivByZero (.intLit 0) .nil)
    let bad := Expr.coerceToPure partialMatch .int
    inferType [] partialMatch = some { base := .int, atoms := [atomOutOfBounds] } ∧
    inferType [] bad = none ∧
    eval [] bad = .fault (.unhandledFailureAtPureBoundary atomOutOfBounds) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Negative Control 3: Binding a fallible expression `int | #notFound` in `letIn`
    cannot launder its failure atom; coercing the bound variable to pure `int` is
    rejected statically (`inferType = none`). -/
theorem neg_ctrl_let_binding_cannot_launder_failure :
    let bad := Expr.letIn 0 (.raise atomNotFound .int) (.coerceToPure (.var 0) .int)
    inferType [] bad = none ∧
    eval [] bad = .fault (.unhandledFailureAtPureBoundary atomNotFound) := by
  constructor <;> decide

/-- Negative Control 4: An `else` handler whose fallback raises a NEW failure atom
    `#parseError` discharges `#divByZero` and `#outOfBounds` but still cannot coerce
    to pure `int` (`inferType = none`). -/
theorem neg_ctrl_remapping_else_still_cannot_coerce :
    let remapped := Expr.handleElse (twoAtomExpr true) (.raise atomParseError .int)
    let bad := Expr.coerceToPure remapped .int
    inferType [] remapped = some { base := .int, atoms := [atomParseError] } ∧
    inferType [] bad = none ∧
    eval [] bad = .fault (.unhandledFailureAtPureBoundary atomParseError) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Negative Control 5: Passing a fallible expression directly to a pure scalar operator
    (`addPure`) is rejected statically (`inferType = none`) and faults at runtime with
    `unhandledFailureInPureOp`. -/
theorem neg_ctrl_fallible_in_pure_op_rejected :
    let bad := Expr.addPure (.div (.intLit 10) (.intLit 0)) (.intLit 1)
    inferType [] bad = none ∧
    eval [] bad = .fault (.unhandledFailureInPureOp atomDivByZero) := by
  constructor <;> decide

/-- Positive Control 1: Exhaustive `match` handling both `#divByZero` and `#outOfBounds`
    coerces cleanly to pure `int` and evaluates to `.val (.ok (.int _))` on both branches. -/
theorem pos_ctrl_exhaustive_match_coerces :
    let handled (b : Bool) :=
      Expr.coerceToPure
        (.handleMatch (twoAtomExpr b) 0 (.var 0)
          (.cons atomDivByZero (.intLit (-1))
            (.cons atomOutOfBounds (.intLit (-2)) .nil)))
        .int
    inferType [] (handled true) = some (UnionTy.pure .int) ∧
    eval [] (handled true) = .val (.ok (.int (-1))) ∧
    eval [] (handled false) = .val (.ok (.int (-2))) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Positive Control 2: Pure `else` discharges all failure atoms of `int | #divByZero | #outOfBounds`
    and coerces cleanly to pure `int`. -/
theorem pos_ctrl_else_discharges_and_coerces :
    let handled := Expr.coerceToPure (.handleElse (twoAtomExpr true) (.intLit 42)) .int
    inferType [] handled = some (UnionTy.pure .int) ∧
    eval [] handled = .val (.ok (.int 42)) := by
  constructor <;> decide

/-- Positive Control 3: Staged discharge (`match` for `#divByZero`, then `else` for `#outOfBounds`)
    coerces cleanly to pure `int`. -/
theorem pos_ctrl_staged_match_then_else_coerces :
    let partialMatch (b : Bool) :=
      Expr.handleMatch (twoAtomExpr b) 0 (.var 0)
        (.cons atomDivByZero (.intLit 10) .nil)
    let staged (b : Bool) := Expr.coerceToPure (.handleElse (partialMatch b) (.intLit 20)) .int
    inferType [] (staged true) = some (UnionTy.pure .int) ∧
    eval [] (staged true) = .val (.ok (.int 10)) ∧
    eval [] (staged false) = .val (.ok (.int 20)) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Positive Control 4: Wildcard `match` arm (`_ -> 99`) discharges all remaining failure atoms
    and coerces cleanly to pure `int`. -/
theorem pos_ctrl_wildcard_match_coerces :
    let handled (b : Bool) :=
      Expr.coerceToPure
        (.handleMatch (twoAtomExpr b) 0 (.var 0)
          (.cons atomDivByZero (.intLit 7) (.wildcard (.intLit 99))))
        .int
    inferType [] (handled true) = some (UnionTy.pure .int) ∧
    eval [] (handled true) = .val (.ok (.int 7)) ∧
    eval [] (handled false) = .val (.ok (.int 99)) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end ZedVerify.FailureAtomUnignorableExhaustiveSound

#print axioms ZedVerify.FailureAtomUnignorableExhaustiveSound.failure_atom_unignorable_exhaustive_master_sound
