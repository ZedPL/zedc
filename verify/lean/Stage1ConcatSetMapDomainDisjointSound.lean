/-
  Stage1ConcatSetMapDomainDisjointSound.lean — Zero-trust Lean 4.36.0 soundness proof
  for CLAUDE S56 Concatenation (`++`) vs Set/Map (`.union`) Operator Domain Disjointness.

  Models and proves:
  1. Stage-1 Type System, Diagnostic Codes (`E_INVALID_OPERATOR`), and Operator Domain Disjointness:
     - `typecheckConcat` restricts `++` strictly to matching `[T] ++ [T]` and
       `Utf8String ++ Utf8String`, rejecting `Set`, `Map`, mismatched arrays, cross-type
       array/string operands, and scalars with `E_INVALID_OPERATOR`.
     - `typecheckUnion` restricts `.union` strictly to matching `Set[T].union(Set[T])` and
       `Map[K,V].union(Map[K,V])`, rejecting arrays, strings, Set/Map mixes, mismatched
       collections, and scalars with `E_INVALID_OPERATOR`.
     - Exact biconditional characterizations and universal domain disjointness: no operand
       pair `(lhs, rhs)` is accepted by both `++` and `.union`.
  2. Algebraic Laws for `Set.union` and `Map.union`:
     - `SetVal.union` is associative, commutative, idempotent, has `empty` as two-sided
       identity, and satisfies exact membership disjunction and subset monotonicity.
     - `MapVal.union` is unconditionally associative, idempotent, has `empty` as two-sided
       identity, has unconditionally commutative key-domains, and is commutative on
       compatible (and disjoint-key) maps; an explicit negative counterexample demonstrates
       that conflicting keys break raw overwrite commutativity.
     - `MapVal.unionWith` parameterized by any associative, commutative, idempotent value
       combiner (instantiated with `Nat.max` and `SetVal.union`) is unconditionally
       associative, commutative, and idempotent.
  3. Contrast with `++` Monoid Semantics (Negative Counterexamples):
     - `[T] ++ [T]` and `Utf8String ++ Utf8String` are associative and length-additive,
       but explicitly non-commutative and non-idempotent.
  4. Runtime Operational Semantics, Progress & Preservation, and Negative Controls:
     - End-to-end expression language (`Expr`) with `typecheckExpr` and `evalExpr`.
     - Master Progress & Preservation: well-typed expressions never trigger `typeConfusion`.
     - Negative controls proving that unsound legacy rules admitting `Set ++ Set`,
       `Map ++ Map`, `[T].union([T])`, or `Utf8String.union(Utf8String)` trigger runtime
       `typeConfusion`.

  Standalone zero-trust Lean 4.36.0 proof (Core Init only, zero external imports).
-/

namespace ZedVerify.Stage1ConcatSetMapDomainDisjointSound

/-! === PART 1: STAGE-1 TYPE SYSTEM, `E_INVALID_OPERATOR` & DOMAIN DISJOINTNESS === -/

/-- Stage-1 static types covering scalars, `Utf8String`, `[T]`, `Set[T]`, and `Map[K,V]`. -/
inductive Ty where
  | tInt        : Ty
  | tBool       : Ty
  | tF64        : Ty
  | tUtf8String : Ty
  | tArray      : Ty → Ty
  | tSet        : Ty → Ty
  | tMap        : Ty → Ty → Ty
  deriving DecidableEq, Repr

/-- Stage-1 typechecker diagnostic codes relevant to operator domain checking. -/
inductive DiagCode where
  | E_INVALID_OPERATOR : DiagCode
  deriving DecidableEq, Repr

/-- Static typechecking outcome: either a well-formed result type or a diagnostic error. -/
inductive CheckResult where
  | ok  : Ty → CheckResult
  | err : DiagCode → CheckResult
  deriving DecidableEq, Repr

/-- S56 static typing rule for `++`:
    permits ONLY `[T] ++ [T]` (matching element type) and `Utf8String ++ Utf8String`.
    All other operand pairs (including `Set` and `Map`) are rejected with `E_INVALID_OPERATOR`. -/
def typecheckConcat (lhs rhs : Ty) : CheckResult :=
  match lhs, rhs with
  | .tArray t1, .tArray t2 =>
      if t1 = t2 then .ok (.tArray t1) else .err .E_INVALID_OPERATOR
  | .tUtf8String, .tUtf8String =>
      .ok .tUtf8String
  | _, _ =>
      .err .E_INVALID_OPERATOR

/-- S56 static typing rule for `.union`:
    permits ONLY `Set[T].union(Set[T])` and `Map[K,V].union(Map[K,V])` with matching
    type parameters. All other operand pairs are rejected with `E_INVALID_OPERATOR`. -/
def typecheckUnion (lhs rhs : Ty) : CheckResult :=
  match lhs, rhs with
  | .tSet t1, .tSet t2 =>
      if t1 = t2 then .ok (.tSet t1) else .err .E_INVALID_OPERATOR
  | .tMap k1 v1, .tMap k2 v2 =>
      if k1 = k2 ∧ v1 = v2 then .ok (.tMap k1 v1) else .err .E_INVALID_OPERATOR
  | _, _ =>
      .err .E_INVALID_OPERATOR

/-- Theorem 1: Exact biconditional characterization of S56 `++` static typing. -/
theorem typecheckConcat_ok_iff (lhs rhs res : Ty) :
    typecheckConcat lhs rhs = .ok res ↔
      (∃ t, lhs = .tArray t ∧ rhs = .tArray t ∧ res = .tArray t) ∨
      (lhs = .tUtf8String ∧ rhs = .tUtf8String ∧ res = .tUtf8String) := by
  constructor
  · intro h
    cases lhs <;> cases rhs <;> simp [typecheckConcat] at h
    · exact Or.inr ⟨rfl, rfl, h.symm⟩
    · rename_i t1 t2
      by_cases heq : t1 = t2
      · subst heq
        simp at h
        exact Or.inl ⟨t1, rfl, rfl, h.symm⟩
      · simp [heq] at h
  · intro h
    rcases h with ⟨t, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [typecheckConcat]

/-- Theorem 2: Exact biconditional characterization of `.union` static typing. -/
theorem typecheckUnion_ok_iff (lhs rhs res : Ty) :
    typecheckUnion lhs rhs = .ok res ↔
      (∃ t, lhs = .tSet t ∧ rhs = .tSet t ∧ res = .tSet t) ∨
      (∃ k v, lhs = .tMap k v ∧ rhs = .tMap k v ∧ res = .tMap k v) := by
  constructor
  · intro h
    cases lhs <;> cases rhs <;> simp [typecheckUnion] at h
    · rename_i t1 t2
      by_cases heq : t1 = t2
      · subst heq
        simp at h
        exact Or.inl ⟨t1, rfl, rfl, h.symm⟩
      · simp [heq] at h
    · rename_i k1 v1 k2 v2
      by_cases heq : k1 = k2 ∧ v1 = v2
      · rcases heq with ⟨hk, hv⟩
        subst hk; subst hv
        simp at h
        exact Or.inr ⟨k1, v1, rfl, rfl, h.symm⟩
      · simp [heq] at h
  · intro h
    rcases h with ⟨t, rfl, rfl, rfl⟩ | ⟨k, v, rfl, rfl, rfl⟩ <;> simp [typecheckUnion]

/-- Theorem 3 (Core Domain Disjointness): No pair of operand types `(lhs, rhs)` is accepted
    by both `++` and `.union`. -/
theorem concat_union_domain_disjoint (lhs rhs r1 r2 : Ty) :
    ¬ (typecheckConcat lhs rhs = .ok r1 ∧ typecheckUnion lhs rhs = .ok r2) := by
  rintro ⟨hc, hu⟩
  rw [typecheckConcat_ok_iff] at hc
  rw [typecheckUnion_ok_iff] at hu
  rcases hc with ⟨t, h1, _, _⟩ | ⟨h1, _, _⟩ <;>
    rcases hu with ⟨s, h2, _, _⟩ | ⟨k, v, h2, _, _⟩ <;>
    rw [h1] at h2 <;> cases h2

/-- Theorem 4: `Set[T1] ++ Set[T2]` is rejected with `E_INVALID_OPERATOR` for all element types. -/
theorem typecheckConcat_rejects_set_both (t1 t2 : Ty) :
    typecheckConcat (.tSet t1) (.tSet t2) = .err .E_INVALID_OPERATOR := rfl

/-- Theorem 5: `Map[K1,V1] ++ Map[K2,V2]` is rejected with `E_INVALID_OPERATOR` for all types. -/
theorem typecheckConcat_rejects_map_both (k1 v1 k2 v2 : Ty) :
    typecheckConcat (.tMap k1 v1) (.tMap k2 v2) = .err .E_INVALID_OPERATOR := rfl

/-- Theorem 6: Any `Set[T]` operand on either side of `++` is rejected with `E_INVALID_OPERATOR`. -/
theorem typecheckConcat_rejects_any_set (t other : Ty) :
    typecheckConcat (.tSet t) other = .err .E_INVALID_OPERATOR ∧
    typecheckConcat other (.tSet t) = .err .E_INVALID_OPERATOR :=
  ⟨rfl, by cases other <;> rfl⟩

/-- Theorem 7: Any `Map[K,V]` operand on either side of `++` is rejected with `E_INVALID_OPERATOR`. -/
theorem typecheckConcat_rejects_any_map (k v other : Ty) :
    typecheckConcat (.tMap k v) other = .err .E_INVALID_OPERATOR ∧
    typecheckConcat other (.tMap k v) = .err .E_INVALID_OPERATOR :=
  ⟨rfl, by cases other <;> rfl⟩

/-- Theorem 8: Mismatched array element types `[T1] ++ [T2]` (`T1 ≠ T2`) are rejected with
    `E_INVALID_OPERATOR`. -/
theorem typecheckConcat_rejects_array_mismatch (t1 t2 : Ty) (hne : t1 ≠ t2) :
    typecheckConcat (.tArray t1) (.tArray t2) = .err .E_INVALID_OPERATOR := by
  simp [typecheckConcat, hne]

/-- Theorem 9: Cross-concatenation between `[T]` and `Utf8String` is rejected with
    `E_INVALID_OPERATOR`. -/
theorem typecheckConcat_rejects_array_string_mix (t : Ty) :
    typecheckConcat (.tArray t) .tUtf8String = .err .E_INVALID_OPERATOR ∧
    typecheckConcat .tUtf8String (.tArray t) = .err .E_INVALID_OPERATOR := ⟨rfl, rfl⟩

/-- Theorem 10: Scalar operands (`int`, `bool`, `f64`) on either side of `++` are rejected
    with `E_INVALID_OPERATOR`. -/
theorem typecheckConcat_rejects_scalars (other : Ty) :
    typecheckConcat .tInt other = .err .E_INVALID_OPERATOR ∧
    typecheckConcat other .tInt = .err .E_INVALID_OPERATOR ∧
    typecheckConcat .tBool other = .err .E_INVALID_OPERATOR ∧
    typecheckConcat other .tBool = .err .E_INVALID_OPERATOR ∧
    typecheckConcat .tF64 other = .err .E_INVALID_OPERATOR ∧
    typecheckConcat other .tF64 = .err .E_INVALID_OPERATOR := by
  refine ⟨rfl, ?_, rfl, ?_, rfl, ?_⟩ <;> cases other <;> rfl

/-- Theorem 11: Arrays and `Utf8String` are rejected by `.union` with `E_INVALID_OPERATOR`. -/
theorem typecheckUnion_rejects_array_and_string (t1 t2 : Ty) :
    typecheckUnion (.tArray t1) (.tArray t2) = .err .E_INVALID_OPERATOR ∧
    typecheckUnion .tUtf8String .tUtf8String = .err .E_INVALID_OPERATOR := ⟨rfl, rfl⟩

/-- Theorem 12: Mixing `Set[T]` and `Map[K,V]` in `.union` is rejected with `E_INVALID_OPERATOR`. -/
theorem typecheckUnion_rejects_set_map_mix (t k v : Ty) :
    typecheckUnion (.tSet t) (.tMap k v) = .err .E_INVALID_OPERATOR ∧
    typecheckUnion (.tMap k v) (.tSet t) = .err .E_INVALID_OPERATOR := ⟨rfl, rfl⟩

/-- Theorem 13: Mismatched `Set[T1].union(Set[T2])` or `Map[K1,V1].union(Map[K2,V2])` is
    rejected with `E_INVALID_OPERATOR`. -/
theorem typecheckUnion_rejects_mismatched_collections :
    (∀ t1 t2 : Ty, t1 ≠ t2 →
      typecheckUnion (.tSet t1) (.tSet t2) = .err .E_INVALID_OPERATOR) ∧
    (∀ k1 v1 k2 v2 : Ty, (k1 ≠ k2 ∨ v1 ≠ v2) →
      typecheckUnion (.tMap k1 v1) (.tMap k2 v2) = .err .E_INVALID_OPERATOR) := by
  constructor
  · intro t1 t2 hne
    simp [typecheckUnion, hne]
  · intro k1 v1 k2 v2 hne
    have hnot : ¬ (k1 = k2 ∧ v1 = v2) := by
      intro ⟨hk, hv⟩
      rcases hne with h | h
      · exact h hk
      · exact h hv
    simp [typecheckUnion, hnot]

/-- Theorem 14: Both `++` and `.union` are homogeneous: whenever either succeeds with `.ok res`,
    both operands have type `res`. -/
theorem concat_and_union_homogeneous (lhs rhs res : Ty) :
    (typecheckConcat lhs rhs = .ok res → lhs = res ∧ rhs = res) ∧
    (typecheckUnion lhs rhs = .ok res → lhs = res ∧ rhs = res) := by
  constructor
  · intro h
    rw [typecheckConcat_ok_iff] at h
    rcases h with ⟨t, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · intro h
    rw [typecheckUnion_ok_iff] at h
    rcases h with ⟨t, rfl, rfl, rfl⟩ | ⟨k, v, rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-! === PART 2: EXTENSIONAL `Set.union` AND `Map.union` ALGEBRAIC LAWS === -/

/-- Extensional set representation over key/element type `α`. -/
structure SetVal (α : Type) where
  mem : α → Bool

/-- Extensionality principle for `SetVal`. -/
theorem SetVal.ext {α : Type} {s1 s2 : SetVal α}
    (h : ∀ x, s1.mem x = s2.mem x) : s1 = s2 := by
  cases s1; cases s2
  congr
  exact funext h

/-- Empty set. -/
def SetVal.empty {α : Type} : SetVal α := ⟨fun _ => false⟩

/-- Singleton set. -/
def SetVal.singleton {α : Type} [DecidableEq α] (a : α) : SetVal α :=
  ⟨fun x => decide (x = a)⟩

/-- Set union: `x ∈ s1.union s2 ↔ x ∈ s1 ∨ x ∈ s2`. -/
def SetVal.union {α : Type} (s1 s2 : SetVal α) : SetVal α :=
  ⟨fun x => s1.mem x || s2.mem x⟩

/-- Subset relation on `SetVal`. -/
def SetVal.subset {α : Type} (s1 s2 : SetVal α) : Prop :=
  ∀ x, s1.mem x = true → s2.mem x = true

/-- Theorem 15: Exact membership characterization of `SetVal.union`. -/
theorem set_mem_union_iff {α : Type} (s1 s2 : SetVal α) (x : α) :
    (s1.union s2).mem x = true ↔ s1.mem x = true ∨ s2.mem x = true := by
  simp [SetVal.union, Bool.or_eq_true]

/-- Theorem 16: `Set.union` is associative: `(a ∪ b) ∪ c = a ∪ (b ∪ c)`. -/
theorem set_union_assoc {α : Type} (a b c : SetVal α) :
    (a.union b).union c = a.union (b.union c) := by
  apply SetVal.ext
  intro x
  simp [SetVal.union, Bool.or_assoc]

/-- Theorem 17: `Set.union` is commutative: `a ∪ b = b ∪ a`. -/
theorem set_union_comm {α : Type} (a b : SetVal α) :
    a.union b = b.union a := by
  apply SetVal.ext
  intro x
  simp [SetVal.union, Bool.or_comm]

/-- Theorem 18: `Set.union` is idempotent: `a ∪ a = a`. -/
theorem set_union_idem {α : Type} (a : SetVal α) :
    a.union a = a := by
  apply SetVal.ext
  intro x
  simp [SetVal.union]

/-- Theorem 19: `SetVal.empty` is a two-sided identity for `Set.union`. -/
theorem set_union_empty_identity {α : Type} (a : SetVal α) :
    SetVal.empty.union a = a ∧ a.union SetVal.empty = a := by
  constructor <;> apply SetVal.ext <;> intro x <;> simp [SetVal.union, SetVal.empty]

/-- Theorem 20: `Set.union` is the least upper bound with respect to `SetVal.subset`. -/
theorem set_union_lub {α : Type} (a b c : SetVal α) :
    SetVal.subset (a.union b) c ↔ SetVal.subset a c ∧ SetVal.subset b c := by
  constructor
  · intro h
    constructor
    · intro x ha
      exact h x ((set_mem_union_iff a b x).mpr (Or.inl ha))
    · intro x hb
      exact h x ((set_mem_union_iff a b x).mpr (Or.inr hb))
  · rintro ⟨ha, hb⟩ x hab
    rcases (set_mem_union_iff a b x).mp hab with h1 | h2
    · exact ha x h1
    · exact hb x h2

/-- Extensional partial-function map representation from keys `K` to values `V`. -/
structure MapVal (K V : Type) where
  get : K → Option V

/-- Extensionality principle for `MapVal`. -/
theorem MapVal.ext {K V : Type} {m1 m2 : MapVal K V}
    (h : ∀ k, m1.get k = m2.get k) : m1 = m2 := by
  cases m1; cases m2
  congr
  exact funext h

/-- Empty map. -/
def MapVal.empty {K V : Type} : MapVal K V := ⟨fun _ => none⟩

/-- Singleton map `{k ↦ v}`. -/
def MapVal.singleton {K V : Type} [DecidableEq K] (k : K) (v : V) : MapVal K V :=
  ⟨fun x => if x = k then some v else none⟩

/-- Key domain of a `MapVal` as a `SetVal K`. -/
def MapVal.dom {K V : Type} (m : MapVal K V) : SetVal K :=
  ⟨fun k => (m.get k).isSome⟩

/-- Left-biased map union: retains `m1`'s binding when present, otherwise takes `m2`'s binding. -/
def MapVal.union {K V : Type} (m1 m2 : MapVal K V) : MapVal K V :=
  ⟨fun k => match m1.get k with | some v => some v | none => m2.get k⟩

/-- Value-combining map union: merges shared keys using `combine : V → V → V`. -/
def MapVal.unionWith {K V : Type} (combine : V → V → V) (m1 m2 : MapVal K V) : MapVal K V :=
  ⟨fun k =>
    match m1.get k, m2.get k with
    | some v1, some v2 => some (combine v1 v2)
    | some v1, none    => some v1
    | none,    some v2 => some v2
    | none,    none    => none⟩

/-- Two maps are compatible iff they agree on every shared key. -/
def MapCompatible {K V : Type} (m1 m2 : MapVal K V) : Prop :=
  ∀ k v1 v2, m1.get k = some v1 → m2.get k = some v2 → v1 = v2

/-- Two maps have disjoint key domains iff no key is bound in both. -/
def MapDisjoint {K V : Type} (m1 m2 : MapVal K V) : Prop :=
  ∀ k, m1.get k = none ∨ m2.get k = none

/-- Theorem 21: `Map.union` is unconditionally associative: `(a ∪ b) ∪ c = a ∪ (b ∪ c)`. -/
theorem map_union_assoc {K V : Type} (a b c : MapVal K V) :
    (a.union b).union c = a.union (b.union c) := by
  apply MapVal.ext
  intro k
  simp only [MapVal.union]
  cases a.get k <;> rfl

/-- Theorem 22: `Map.union` is unconditionally idempotent: `a ∪ a = a`. -/
theorem map_union_idem {K V : Type} (a : MapVal K V) :
    a.union a = a := by
  apply MapVal.ext
  intro k
  simp only [MapVal.union]
  cases a.get k <;> rfl

/-- Theorem 23: `MapVal.empty` is a two-sided identity for `Map.union`. -/
theorem map_union_empty_identity {K V : Type} (a : MapVal K V) :
    MapVal.empty.union a = a ∧ a.union MapVal.empty = a := by
  constructor
  · apply MapVal.ext
    intro k
    rfl
  · apply MapVal.ext
    intro k
    simp only [MapVal.union, MapVal.empty]
    cases a.get k <;> rfl

/-- Theorem 24: `Map.union` is commutative on any pair of compatible maps
    (and in particular on all disjoint-key maps). -/
theorem map_union_comm_of_compatible {K V : Type} (a b : MapVal K V)
    (hcomp : MapCompatible a b) :
    a.union b = b.union a := by
  apply MapVal.ext
  intro k
  simp only [MapVal.union]
  cases ha : a.get k with
  | none =>
      cases hb : b.get k <;> rfl
  | some va =>
      cases hb : b.get k with
      | none => rfl
      | some vb =>
          have heq := hcomp k va vb ha hb
          subst heq
          rfl

/-- Theorem 25: Disjoint-key maps are always compatible, hence `Map.union` commutes on them. -/
theorem map_union_comm_of_disjoint {K V : Type} (a b : MapVal K V)
    (hdisj : MapDisjoint a b) :
    a.union b = b.union a := by
  apply map_union_comm_of_compatible
  intro k v1 v2 h1 h2
  rcases hdisj k with ha | hb
  · rw [ha] at h1; cases h1
  · rw [hb] at h2; cases h2

/-- Theorem 26: The key domain of `Map.union` distributes over `Set.union` and is
    unconditionally associative, commutative, and idempotent. -/
theorem map_dom_union_aci {K V : Type} (a b c : MapVal K V) :
    (a.union b).dom = a.dom.union b.dom ∧
    ((a.union b).union c).dom = (a.union (b.union c)).dom ∧
    (a.union b).dom = (b.union a).dom ∧
    (a.union a).dom = a.dom := by
  have hdom : ∀ x y : MapVal K V, (x.union y).dom = x.dom.union y.dom := by
    intro x y
    apply SetVal.ext
    intro k
    simp only [MapVal.dom, MapVal.union, SetVal.union]
    cases x.get k <;> cases y.get k <;> rfl
  refine ⟨hdom a b, ?_, ?_, ?_⟩
  · rw [hdom, hdom, hdom, hdom, set_union_assoc]
  · rw [hdom, hdom, set_union_comm]
  · rw [hdom, set_union_idem]

/-- Theorem 27 (Negative Counterexample): Raw overwrite `Map.union` is NOT commutative when
    two maps bind the same key to distinct values (`{0 ↦ 1}` vs `{0 ↦ 2}`). -/
theorem map_union_not_comm_on_conflict :
    ∃ (a b : MapVal Nat Nat), a.union b ≠ b.union a := by
  refine ⟨MapVal.singleton 0 1, MapVal.singleton 0 2, ?_⟩
  intro h
  have h0 := congrArg (fun m => m.get 0) h
  simp [MapVal.union, MapVal.singleton] at h0

/-- Theorem 28: `MapVal.unionWith combine` is unconditionally associative, commutative, and
    idempotent whenever `combine` is associative, commutative, and idempotent. -/
theorem map_unionWith_aci {K V : Type} (combine : V → V → V)
    (hassoc : ∀ x y z, combine (combine x y) z = combine x (combine y z))
    (hcomm  : ∀ x y, combine x y = combine y x)
    (hidem  : ∀ x, combine x x = x) :
    (∀ a b c : MapVal K V,
      (MapVal.unionWith combine (MapVal.unionWith combine a b) c) =
      (MapVal.unionWith combine a (MapVal.unionWith combine b c))) ∧
    (∀ a b : MapVal K V,
      MapVal.unionWith combine a b = MapVal.unionWith combine b a) ∧
    (∀ a : MapVal K V,
      MapVal.unionWith combine a a = a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    apply MapVal.ext
    intro k
    simp only [MapVal.unionWith]
    cases a.get k <;> cases b.get k <;> cases c.get k <;> simp [hassoc]
  · intro a b
    apply MapVal.ext
    intro k
    simp only [MapVal.unionWith]
    cases a.get k <;> cases b.get k <;> simp [hcomm]
  · intro a
    apply MapVal.ext
    intro k
    simp only [MapVal.unionWith]
    cases a.get k <;> simp [hidem]

/-- Theorem 29: Concrete instantiation of `MapVal.unionWith` with `Nat.max` and `SetVal.union`
    gives unconditionally associative, commutative, and idempotent map union algebras. -/
theorem map_unionWith_concrete_aci {K α : Type} :
    (∀ a b c : MapVal K Nat,
      MapVal.unionWith Nat.max (MapVal.unionWith Nat.max a b) c =
      MapVal.unionWith Nat.max a (MapVal.unionWith Nat.max b c)) ∧
    (∀ a b : MapVal K Nat,
      MapVal.unionWith Nat.max a b = MapVal.unionWith Nat.max b a) ∧
    (∀ a : MapVal K Nat,
      MapVal.unionWith Nat.max a a = a) ∧
    (∀ a b c : MapVal K (SetVal α),
      MapVal.unionWith SetVal.union (MapVal.unionWith SetVal.union a b) c =
      MapVal.unionWith SetVal.union a (MapVal.unionWith SetVal.union b c)) ∧
    (∀ a b : MapVal K (SetVal α),
      MapVal.unionWith SetVal.union a b = MapVal.unionWith SetVal.union b a) ∧
    (∀ a : MapVal K (SetVal α),
      MapVal.unionWith SetVal.union a a = a) := by
  have hmax := map_unionWith_aci (K := K) Nat.max
    (fun x y z => Nat.max_assoc x y z)
    (fun x y => Nat.max_comm x y)
    (fun x => Nat.max_self x)
  have hset := map_unionWith_aci (K := K) (SetVal.union (α := α))
    set_union_assoc set_union_comm set_union_idem
  exact ⟨hmax.1, hmax.2.1, hmax.2.2, hset.1, hset.2.1, hset.2.2⟩

/-! === PART 3: CONCATENATION (`++`) MONOID LAWS & NEGATIVE COUNTEREXAMPLES === -/

/-- Theorem 30: Array concatenation (`++`) is associative, has `[]` as two-sided identity,
    and is strictly length-additive. -/
theorem array_concat_monoid_and_length {α : Type} (a b c : List α) :
    (a ++ b) ++ c = a ++ (b ++ c) ∧
    [] ++ a = a ∧
    a ++ [] = a ∧
    (a ++ b).length = a.length + b.length :=
  ⟨List.append_assoc a b c, List.nil_append a, List.append_nil a, List.length_append⟩

/-- Theorem 31: `Utf8String` concatenation (`++`) is associative, has `""` as two-sided
    identity, and is strictly character-length-additive. -/
theorem string_concat_monoid_and_length (a b c : String) :
    (a ++ b) ++ c = a ++ (b ++ c) ∧
    "" ++ a = a ∧
    a ++ "" = a ∧
    (a ++ b).length = a.length + b.length :=
  ⟨String.append_assoc, String.empty_append, String.append_empty,
   String.length_append a b⟩

/-- Theorem 32 (Negative Counterexamples): Unlike `.union`, array concatenation `++` is
    neither commutative nor idempotent. -/
theorem array_concat_not_comm_and_not_idem :
    (∃ a b : List Nat, a ++ b ≠ b ++ a) ∧
    (∃ a : List Nat, a ++ a ≠ a) := by
  constructor
  · refine ⟨[1], [2], ?_⟩
    decide
  · refine ⟨[1], ?_⟩
    decide

/-- Theorem 33 (Negative Counterexamples): Unlike `.union`, `Utf8String` concatenation `++` is
    neither commutative nor idempotent. -/
theorem string_concat_not_comm_and_not_idem :
    (∃ a b : String, a ++ b ≠ b ++ a) ∧
    (∃ a : String, a ++ a ≠ a) := by
  constructor
  · refine ⟨"a", "b", ?_⟩
    decide
  · refine ⟨"a", ?_⟩
    decide

/-! === PART 4: OPERATIONAL SEMANTICS, PROGRESS & PRESERVATION, AND NEGATIVE CONTROLS === -/

/-- Runtime values for the Stage-1 expression core. -/
inductive S1Val where
  | vInt    : Int → S1Val
  | vBool   : Bool → S1Val
  | vF64    : Nat → S1Val
  | vString : String → S1Val
  | vArray  : Ty → List Int → S1Val
  | vSet    : Ty → SetVal Nat → S1Val
  | vMap    : Ty → Ty → MapVal Nat Nat → S1Val

/-- Runtime value typing judgement. -/
def ValHasType : S1Val → Ty → Prop
  | .vInt _,       .tInt        => True
  | .vBool _,      .tBool       => True
  | .vF64 _,       .tF64        => True
  | .vString _,    .tUtf8String => True
  | .vArray t _,   .tArray t'   => t = t'
  | .vSet t _,     .tSet t'     => t = t'
  | .vMap k v _,   .tMap k' v'  => k = k' ∧ v = v'
  | _,             _            => False

/-- Static type of a runtime value. -/
def valTypeOf : S1Val → Ty
  | .vInt _      => .tInt
  | .vBool _     => .tBool
  | .vF64 _      => .tF64
  | .vString _   => .tUtf8String
  | .vArray t _  => .tArray t
  | .vSet t _    => .tSet t
  | .vMap k v _  => .tMap k v

/-- Runtime evaluation outcome: either a well-formed value or a runtime type-confusion fault. -/
inductive EvalResult where
  | ok            : S1Val → EvalResult
  | typeConfusion : EvalResult

/-- Dynamic semantics of `++`: defined ONLY on matching `[T] ++ [T]` and `Utf8String ++ Utf8String`. -/
def evalConcat (v1 v2 : S1Val) : EvalResult :=
  match v1, v2 with
  | .vArray t1 xs, .vArray t2 ys =>
      if t1 = t2 then .ok (.vArray t1 (xs ++ ys)) else .typeConfusion
  | .vString s1, .vString s2 =>
      .ok (.vString (s1 ++ s2))
  | _, _ =>
      .typeConfusion

/-- Dynamic semantics of `.union`: defined ONLY on matching `Set[T]` and `Map[K,V]`. -/
def evalUnion (v1 v2 : S1Val) : EvalResult :=
  match v1, v2 with
  | .vSet t1 s1, .vSet t2 s2 =>
      if t1 = t2 then .ok (.vSet t1 (s1.union s2)) else .typeConfusion
  | .vMap k1 v1 m1, .vMap k2 v2 m2 =>
      if k1 = k2 ∧ v1 = v2 then .ok (.vMap k1 v1 (m1.union m2)) else .typeConfusion
  | _, _ =>
      .typeConfusion

/-- Stage-1 expression core combining literals, `++`, and `.union`. -/
inductive Expr where
  | eVal    : S1Val → Expr
  | eConcat : Expr → Expr → Expr
  | eUnion  : Expr → Expr → Expr

/-- Static typechecker for `Expr`. -/
def typecheckExpr : Expr → CheckResult
  | .eVal v => .ok (valTypeOf v)
  | .eConcat e1 e2 =>
      match typecheckExpr e1, typecheckExpr e2 with
      | .ok t1, .ok t2 => typecheckConcat t1 t2
      | .err c, _      => .err c
      | _,      .err c => .err c
  | .eUnion e1 e2 =>
      match typecheckExpr e1, typecheckExpr e2 with
      | .ok t1, .ok t2 => typecheckUnion t1 t2
      | .err c, _      => .err c
      | _,      .err c => .err c

/-- Big-step operational semantics for `Expr`. -/
def evalExpr : Expr → EvalResult
  | .eVal v => .ok v
  | .eConcat e1 e2 =>
      match evalExpr e1, evalExpr e2 with
      | .ok v1, .ok v2 => evalConcat v1 v2
      | _,      _      => .typeConfusion
  | .eUnion e1 e2 =>
      match evalExpr e1, evalExpr e2 with
      | .ok v1, .ok v2 => evalUnion v1 v2
      | _,      _      => .typeConfusion

/-- Lemma: Every runtime value satisfies `ValHasType v (valTypeOf v)`. -/
theorem valHasType_valTypeOf (v : S1Val) : ValHasType v (valTypeOf v) := by
  cases v <;> simp [ValHasType, valTypeOf]

/-- Theorem 34 (S56 `++` Progress & Preservation): Well-typed `++` never triggers
    `typeConfusion` and produces a value of the statically inferred type. -/
theorem evalConcat_sound {v1 v2 : S1Val} {t1 t2 res : Ty}
    (hv1 : ValHasType v1 t1) (hv2 : ValHasType v2 t2)
    (htc : typecheckConcat t1 t2 = .ok res) :
    ∃ v, evalConcat v1 v2 = .ok v ∧ ValHasType v res := by
  rw [typecheckConcat_ok_iff] at htc
  rcases htc with ⟨t, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · cases v1 <;> cases v2 <;> simp [ValHasType] at hv1 hv2
    rename_i t1 xs t2 ys
    subst hv1; subst hv2
    exact ⟨.vArray t2 (xs ++ ys), by simp [evalConcat], rfl⟩
  · cases v1 <;> cases v2 <;> simp [ValHasType] at hv1 hv2
    rename_i s1 s2
    exact ⟨.vString (s1 ++ s2), rfl, trivial⟩

/-- Theorem 35 (`.union` Progress & Preservation): Well-typed `.union` never triggers
    `typeConfusion` and produces a value of the statically inferred type. -/
theorem evalUnion_sound {v1 v2 : S1Val} {t1 t2 res : Ty}
    (hv1 : ValHasType v1 t1) (hv2 : ValHasType v2 t2)
    (htc : typecheckUnion t1 t2 = .ok res) :
    ∃ v, evalUnion v1 v2 = .ok v ∧ ValHasType v res := by
  rw [typecheckUnion_ok_iff] at htc
  rcases htc with ⟨t, rfl, rfl, rfl⟩ | ⟨k, v, rfl, rfl, rfl⟩
  · cases v1 <;> cases v2 <;> simp [ValHasType] at hv1 hv2
    rename_i t1 s1 t2 s2
    subst hv1; subst hv2
    exact ⟨.vSet t2 (s1.union s2), by simp [evalUnion], rfl⟩
  · cases v1 <;> cases v2 <;> simp [ValHasType] at hv1 hv2
    rename_i k1 v1' m1 k2 v2' m2
    rcases hv1 with ⟨rfl, rfl⟩
    rcases hv2 with ⟨rfl, rfl⟩
    exact ⟨.vMap k2 v2' (m1.union m2), by simp [evalUnion], ⟨rfl, rfl⟩⟩

/-- Theorem 36 (Master Progress & Preservation): Every well-typed Stage-1 expression
    evaluates without `typeConfusion` to a value matching its static type. -/
theorem evalExpr_sound (e : Expr) (ty : Ty)
    (htc : typecheckExpr e = .ok ty) :
    ∃ v, evalExpr e = .ok v ∧ ValHasType v ty := by
  induction e generalizing ty with
  | eVal v =>
      simp [typecheckExpr] at htc
      subst htc
      exact ⟨v, rfl, valHasType_valTypeOf v⟩
  | eConcat e1 e2 ih1 ih2 =>
      simp only [typecheckExpr] at htc
      cases h1 : typecheckExpr e1 with
      | err c => simp [h1] at htc
      | ok t1 =>
          cases h2 : typecheckExpr e2 with
          | err c => simp [h1, h2] at htc
          | ok t2 =>
              simp [h1, h2] at htc
              rcases ih1 t1 h1 with ⟨v1, he1, hvt1⟩
              rcases ih2 t2 h2 with ⟨v2, he2, hvt2⟩
              rcases evalConcat_sound hvt1 hvt2 htc with ⟨v, hres, hvty⟩
              exact ⟨v, by simp [evalExpr, he1, he2, hres], hvty⟩
  | eUnion e1 e2 ih1 ih2 =>
      simp only [typecheckExpr] at htc
      cases h1 : typecheckExpr e1 with
      | err c => simp [h1] at htc
      | ok t1 =>
          cases h2 : typecheckExpr e2 with
          | err c => simp [h1, h2] at htc
          | ok t2 =>
              simp [h1, h2] at htc
              rcases ih1 t1 h1 with ⟨v1, he1, hvt1⟩
              rcases ih2 t2 h2 with ⟨v2, he2, hvt2⟩
              rcases evalUnion_sound hvt1 hvt2 htc with ⟨v, hres, hvty⟩
              exact ⟨v, by simp [evalExpr, he1, he2, hres], hvty⟩

/-- Unsound legacy `++` typing rule that mistakenly admits `Set ++ Set` and `Map ++ Map`. -/
def legacyUnsoundConcat (lhs rhs : Ty) : CheckResult :=
  match lhs, rhs with
  | .tSet t1, .tSet t2 =>
      if t1 = t2 then .ok (.tSet t1) else .err .E_INVALID_OPERATOR
  | .tMap k1 v1, .tMap k2 v2 =>
      if k1 = k2 ∧ v1 = v2 then .ok (.tMap k1 v1) else .err .E_INVALID_OPERATOR
  | _, _ => typecheckConcat lhs rhs

/-- Theorem 37 (Negative Control — Unsound Legacy `++`): Admitting `Set ++ Set` or
    `Map ++ Map` passes `legacyUnsoundConcat` while S56 rejects both with `E_INVALID_OPERATOR`
    and runtime `evalConcat` faults with `typeConfusion`. -/
theorem legacy_concat_set_map_negative_control (t k v : Ty) :
    (legacyUnsoundConcat (.tSet t) (.tSet t) = .ok (.tSet t) ∧
     typecheckConcat (.tSet t) (.tSet t) = .err .E_INVALID_OPERATOR ∧
     evalConcat (.vSet t SetVal.empty) (.vSet t SetVal.empty) = .typeConfusion) ∧
    (legacyUnsoundConcat (.tMap k v) (.tMap k v) = .ok (.tMap k v) ∧
     typecheckConcat (.tMap k v) (.tMap k v) = .err .E_INVALID_OPERATOR ∧
     evalConcat (.vMap k v MapVal.empty) (.vMap k v MapVal.empty) = .typeConfusion) := by
  refine ⟨⟨?_, rfl, rfl⟩, ⟨?_, rfl, rfl⟩⟩ <;> simp [legacyUnsoundConcat]

/-- Theorem 38 (Negative Control — Invalid `.union` Operands): Applying `.union` to arrays
    or `Utf8String` is statically rejected with `E_INVALID_OPERATOR` and dynamically faults
    with `typeConfusion`. -/
theorem union_array_string_negative_control (t : Ty) :
    (typecheckUnion (.tArray t) (.tArray t) = .err .E_INVALID_OPERATOR ∧
     evalUnion (.vArray t []) (.vArray t []) = .typeConfusion) ∧
    (typecheckUnion .tUtf8String .tUtf8String = .err .E_INVALID_OPERATOR ∧
     evalUnion (.vString "") (.vString "") = .typeConfusion) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

end ZedVerify.Stage1ConcatSetMapDomainDisjointSound
