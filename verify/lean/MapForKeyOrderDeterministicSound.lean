/-
  Wave 87 — Formal Zero-Trust Lean 4.36 Soundness Proof (`w87_lean_01_issue17_map_for`)
  Repository: ZedPL/zedc
  Module: verify/lean/MapForKeyOrderDeterministicSound.lean

  Deterministic Sorted Key-Order Iteration in `for k -> v in map` Preserving
  Exact Key-Value Bijection (Issue #17):
  Formalizes and machine-proves that ZedPL's canonical map iteration construct
  `for k -> v in map` (both unfiltered map comprehensions, filtered `where`
  comprehensions, and non-commutative stateful/stdout folds) is strictly
  deterministic, representation-independent, and preserves an exact bijection
  between the semantic finite map graph `{(k, v) | lookup m k = some v}` and
  the emitted iteration sequence:

    1. Strict Total Order on Keys (`StrictLinearOrder K`) & Concrete Instances:
         - Parametric strict linear order (`lt`, irreflexive, transitive,
           trichotomous, decidable `lt` and `Eq`) covering any ordered ZedPL
           map key type.
         - Concrete verified instances for `Int` (`intStrictLinearOrder`) and
           lexicographic byte sequences `List Nat` (`lexStrictLinearOrder`,
           modeling RFC 8949 / UTF-8 `Utf8String` key order).
    2. Canonical Strictly-Sorted Entry List & Finite Map Operations:
         - `KeyStrictlySorted ord.lt m` (`List.Pairwise ord.lt (m.map Prod.fst)`),
           implying `KeysNodup m` (`List.Nodup (m.map Prod.fst)`).
         - Canonical operations `sortedLookup`, `sortedInsert`, `sortedDelete`,
           and operation-log evaluator `fromOps` vs. pure functional reference
           semantics `evalOpsSem : List (MapOp K V) → K → Option V`.
         - Soundness of `sortedInsert`, `sortedDelete`, and `fromOps`:
           strict key-order preservation and exact get-after-set / get-after-delete
           laws.
    3. Canonical Representation Uniqueness & Determinism:
         - Extensional Uniqueness (`strictlySorted_ext_unique`): any two
           strictly sorted maps with identical pointwise lookup are **equal as
           lists** (`m1 = m2`).
         - Insertion-Order Independence (`fromOps_deterministic_of_ext_eq`):
           any two operation logs yielding the same semantic partial function
           produce the exact same canonical iteration list.
         - Arbitrary Backing-Store Canonicalization (`canonicalizeRaw`):
           canonicalizing any unsorted last-write-wins association list produces
           the unique strictly sorted list with identical lookup semantics, is
           idempotent, and is invariant across extensionally equal raw stores.
    4. Exact Key-Value Bijection & Iteration Preservation (`for k -> v in map`):
         - Entry-Lookup Equivalence (`entry_mem_iff_lookup`):
           `(k, v) ∈ m ↔ sortedLookup ord m k = some v`.
         - Exact Visit-Count-One Theorem (`key_count_eq_one_iff_isSome`):
           every domain key is visited exactly once; absent keys zero times.
         - Index-to-Graph Bijection (`kv_bijection_with_index`):
           strict key monotonicity (`i < j → lt m[i].1 m[j].1`), injectivity,
           soundness (`sortedLookup ord m m[i].1 = some m[i].2`), and unique
           surjectivity (`sortedLookup ord m k = some v → ∃! i, m[i] = (k, v)`).
         - Unfiltered `for k -> v in m { f k v }` (`mapForTransform`):
           preserves exact key sequence, strict sortedness, length, pointwise
           lookup (`(lookup m k).map (f k)`), exact key-value bijection, and
           fusion (`mapForTransform (mapForTransform m f) g = ...`).
         - Filtered `for k -> v in m where p k v { f k v }` (`mapForFilterTransform`):
           preserves strict ascending key order and exact filtered lookup
           semantics.
         - Non-Commutative Fold Determinism (`mapForFold_deterministic`):
           for any (even non-commutative) step function `step : S → K → V → S`,
           extensionally equal maps yield identical fold/stdout results.
    5. Five Concrete Negative-Control Refutation Theorems:
         - Unsorted insertion-order iteration breaks determinism for extensionally
           equal maps and diverges on non-commutative folds.
         - Duplicate/shadowed keys in an un-deduplicated backing store violate
           the key-value bijection (stale value emitted; count ≠ domain size).
         - Sorting keys independently of values satisfies strict key order while
           destroying the key-value pairing bijection.
         - Hash-bucket iteration (`k % cap`) violates sorted key order and
           depends on bucket capacity (`cap = 3` vs `cap = 5`).
         - Append-only overwrite without deduplication causes `mapForTransform`
           to violate `KeysNodup` and emit duplicate keys.

  Zero external imports beyond Lean 4 core `Init`, zero `sorry`, zero `axiom`,
  zero `admit`, zero `unsafe`, zero `implemented_by`.
-/

namespace ZedVerify.MapForKeyOrderDeterministicSound

/-! ============================================================================
    SECTION 1: STRICT TOTAL ORDER ON KEYS & CONCRETE INSTANCES
    ============================================================================ -/

/-- A decidable strict linear (total) order on map keys `K`. -/
structure StrictLinearOrder (K : Type) where
  lt : K → K → Prop
  decLt : DecidableRel lt
  decEq : DecidableEq K
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a

namespace StrictLinearOrder

variable {K : Type} (ord : StrictLinearOrder K)

theorem asymm {a b : K} (h : ord.lt a b) : ¬ ord.lt b a := by
  intro hba
  exact ord.irrefl a (ord.trans h hba)

theorem ne_of_lt {a b : K} (h : ord.lt a b) : a ≠ b := by
  intro heq
  subst heq
  exact ord.irrefl a h

theorem ne_of_gt {a b : K} (h : ord.lt b a) : a ≠ b := by
  intro heq
  subst heq
  exact ord.irrefl a h

/-- Boolean less-than comparison derived from `ord.decLt`. -/
def ltBool (a b : K) : Bool :=
  @decide (ord.lt a b) (ord.decLt a b)

/-- Boolean equality derived from `ord.decEq`. -/
def eqBool (a b : K) : Bool :=
  @decide (a = b) (ord.decEq a b)

theorem ltBool_eq_true {a b : K} : ord.ltBool a b = true ↔ ord.lt a b := by
  unfold ltBool
  exact @decide_eq_true_iff (ord.lt a b) (ord.decLt a b)

theorem eqBool_eq_true {a b : K} : ord.eqBool a b = true ↔ a = b := by
  unfold eqBool
  exact @decide_eq_true_iff (a = b) (ord.decEq a b)

end StrictLinearOrder

/-- Concrete strict linear order instance on `Int` (ZedPL `int` keys). -/
def intStrictLinearOrder : StrictLinearOrder Int where
  lt := (· < ·)
  decLt := inferInstance
  decEq := inferInstance
  irrefl := Int.lt_irrefl
  trans := @Int.lt_trans
  trichotomy := fun a b => by
    by_cases h1 : a < b
    · exact Or.inl h1
    · by_cases h2 : a = b
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (by omega))

/-- Lexicographic strict order on byte sequences `List Nat` (modeling UTF-8 `Utf8String` keys). -/
def lexLt : List Nat → List Nat → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | x :: xs, y :: ys => x < y ∨ (x = y ∧ lexLt xs ys)

instance decLexLt : DecidableRel lexLt
  | [], [] => isFalse (by simp [lexLt])
  | [], _ :: _ => isTrue (by simp [lexLt])
  | _ :: _, [] => isFalse (by simp [lexLt])
  | x :: xs, y :: ys =>
    match decLexLt xs ys with
    | isTrue h =>
      if hlt : x < y then isTrue (Or.inl hlt)
      else if heq : x = y then isTrue (Or.inr ⟨heq, h⟩)
      else isFalse (by intro hc; rcases hc with h1 | ⟨h2, _⟩; exact hlt h1; exact heq h2)
    | isFalse h =>
      if hlt : x < y then isTrue (Or.inl hlt)
      else isFalse (by intro hc; rcases hc with h1 | ⟨_, h2⟩; exact hlt h1; exact h h2)

theorem lexLt_irrefl : ∀ a : List Nat, ¬ lexLt a a
  | [] => by simp [lexLt]
  | x :: xs => by
    intro h
    rcases h with hlt | ⟨_, hrec⟩
    · exact Nat.lt_irrefl x hlt
    · exact lexLt_irrefl xs hrec

theorem lexLt_trans : ∀ {a b c : List Nat}, lexLt a b → lexLt b c → lexLt a c
  | [], [], _, h1, _ => False.elim h1
  | [], _ :: _, [], _, h2 => False.elim h2
  | [], _ :: _, _ :: _, _, _ => trivial
  | _ :: _, [], _, h1, _ => False.elim h1
  | _ :: _, _ :: _, [], _, h2 => False.elim h2
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    rcases h1 with hxy | ⟨rfl, hxs⟩
    · rcases h2 with hyz | ⟨rfl, _⟩
      · exact Or.inl (Nat.lt_trans hxy hyz)
      · exact Or.inl hxy
    · rcases h2 with hyz | ⟨rfl, hys⟩
      · exact Or.inl hyz
      · exact Or.inr ⟨rfl, lexLt_trans hxs hys⟩

theorem lexLt_trichotomy : ∀ a b : List Nat, lexLt a b ∨ a = b ∨ lexLt b a
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl trivial
  | _ :: _, [] => Or.inr (Or.inr trivial)
  | x :: xs, y :: ys => by
    by_cases h1 : x < y
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : x = y
      · subst h2
        rcases lexLt_trichotomy xs ys with hrec | rfl | hrec
        · exact Or.inl (Or.inr ⟨rfl, hrec⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, hrec⟩))
      · exact Or.inr (Or.inr (Or.inl (by omega)))

/-- Concrete strict linear order instance on byte sequences `List Nat`. -/
def lexStrictLinearOrder : StrictLinearOrder (List Nat) where
  lt := lexLt
  decLt := decLexLt
  decEq := inferInstance
  irrefl := lexLt_irrefl
  trans := @lexLt_trans
  trichotomy := lexLt_trichotomy

/-! ============================================================================
    SECTION 2: CANONICAL STRICTLY-SORTED MAP REPRESENTATION & OPERATIONS
    ============================================================================ -/

/-- A key-value entry list has strictly ascending keys under `lt`. -/
def KeyStrictlySorted {K V : Type} (lt : K → K → Prop) (es : List (K × V)) : Prop :=
  List.Pairwise lt (es.map Prod.fst)

/-- A key-value entry list has no duplicate keys. -/
def KeysNodup {K V : Type} (es : List (K × V)) : Prop :=
  List.Nodup (es.map Prod.fst)

/-- Strict ascending key order implies all keys are distinct (`KeysNodup`). -/
theorem keyStrictlySorted_implies_nodup {K V : Type} (ord : StrictLinearOrder K)
    {es : List (K × V)} (h : KeyStrictlySorted ord.lt es) : KeysNodup es := by
  unfold KeyStrictlySorted at h
  unfold KeysNodup
  exact List.Pairwise.imp (fun hlt => ord.ne_of_lt hlt) h

/-- Head key of a strictly sorted list is strictly less than every tail key. -/
theorem keyStrictlySorted_cons_iff {K V : Type} {lt : K → K → Prop}
    {k : K} {v : V} {rest : List (K × V)} :
    KeyStrictlySorted lt ((k, v) :: rest) ↔
      (∀ p ∈ rest, lt k p.1) ∧ KeyStrictlySorted lt rest := by
  unfold KeyStrictlySorted
  simp only [List.map_cons, List.pairwise_cons, List.mem_map]
  constructor
  · rintro ⟨hall, htail⟩
    refine ⟨fun p hp => hall p.1 ⟨p, hp, rfl⟩, htail⟩
  · rintro ⟨hall, htail⟩
    refine ⟨fun k' hk' => ?_, htail⟩
    rcases hk' with ⟨p, hp, rfl⟩
    exact hall p hp

/-- Lookup in a canonical entry list by key equality. -/
def sortedLookup {K V : Type} (ord : StrictLinearOrder K) : List (K × V) → K → Option V
  | [], _ => none
  | (k, v) :: rest, q =>
    if ord.eqBool k q then some v else sortedLookup ord rest q

/-- If `q` is strictly less than every key in `es`, `sortedLookup ord es q = none`. -/
theorem sortedLookup_none_of_lt_all {K V : Type} (ord : StrictLinearOrder K)
    {es : List (K × V)} {q : K} (h : ∀ p ∈ es, ord.lt q p.1) :
    sortedLookup ord es q = none := by
  induction es with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [sortedLookup]
    have hlt : ord.lt q k := h (k, v) (List.mem_cons_self ..)
    have hne : k ≠ q := ord.ne_of_gt hlt
    have heqF : ord.eqBool k q = false := by
      cases hb : ord.eqBool k q with
      | false => rfl
      | true => exact False.elim (hne ((ord.eqBool_eq_true).mp hb))
    rw [heqF]
    exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- If `sortedLookup ord es q = some v`, then `(q, v) ∈ es`. -/
theorem mem_of_sortedLookup_some {K V : Type} (ord : StrictLinearOrder K)
    {es : List (K × V)} {q : K} {v : V} (h : sortedLookup ord es q = some v) :
    (q, v) ∈ es := by
  induction es with
  | nil => simp [sortedLookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, v'⟩
    simp only [sortedLookup] at h
    cases hb : ord.eqBool k q with
    | true =>
      rw [hb] at h
      have hk : k = q := (ord.eqBool_eq_true).mp hb
      injection h with hv
      subst hk
      subst hv
      exact List.mem_cons_self ..
    | false =>
      rw [hb] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Canonical insertion into a strictly sorted entry list (overwrites in place on equal key). -/
def sortedInsert {K V : Type} (ord : StrictLinearOrder K) :
    List (K × V) → K → V → List (K × V)
  | [], q, val => [(q, val)]
  | (k, v) :: rest, q, val =>
    if ord.ltBool q k then
      (q, val) :: (k, v) :: rest
    else if ord.eqBool q k then
      (q, val) :: rest
    else
      (k, v) :: sortedInsert ord rest q val

/-- Membership characterization for `sortedInsert`: every key in `sortedInsert m q val`
    is either `q` or an existing key of `m`. -/
theorem mem_sortedInsert_key {K V : Type} (ord : StrictLinearOrder K)
    {m : List (K × V)} {q : K} {val : V} {p : K × V}
    (hp : p ∈ sortedInsert ord m q val) :
    p.1 = q ∨ ∃ p' ∈ m, p'.1 = p.1 := by
  induction m with
  | nil =>
    simp [sortedInsert] at hp
    subst hp
    exact Or.inl rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [sortedInsert] at hp
    cases hlt : ord.ltBool q k with
    | true =>
      rw [hlt] at hp
      simp only [ite_true] at hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr ⟨p, hmem, rfl⟩
    | false =>
      rw [hlt] at hp
      simp only [Bool.false_eq_true, ite_false] at hp
      cases heq : ord.eqBool q k with
      | true =>
        rw [heq] at hp
        simp only [ite_true] at hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr ⟨p, List.mem_cons_of_mem _ hmem, rfl⟩
      | false =>
        rw [heq] at hp
        simp only [Bool.false_eq_true, ite_false] at hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact Or.inr ⟨(k, v), List.mem_cons_self .., rfl⟩
        · rcases ih hmem with hq | ⟨p', hp', hpeq⟩
          · exact Or.inl hq
          · exact Or.inr ⟨p', List.mem_cons_of_mem _ hp', hpeq⟩

/-- `sortedInsert` preserves `KeyStrictlySorted`. -/
theorem sortedInsert_sorted {K V : Type} (ord : StrictLinearOrder K)
    {m : List (K × V)} (hm : KeyStrictlySorted ord.lt m) (q : K) (val : V) :
    KeyStrictlySorted ord.lt (sortedInsert ord m q val) := by
  induction m with
  | nil =>
    simp [sortedInsert, KeyStrictlySorted]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rw [keyStrictlySorted_cons_iff] at hm
    rcases hm with ⟨hall, htl⟩
    simp only [sortedInsert]
    cases hlt : ord.ltBool q k with
    | true =>
      have hqk : ord.lt q k := (ord.ltBool_eq_true).mp hlt
      simp only [ite_true]
      rw [keyStrictlySorted_cons_iff]
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hmem
        · exact hqk
        · exact ord.trans hqk (hall p hmem)
      · exact (keyStrictlySorted_cons_iff).mpr ⟨hall, htl⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases heq : ord.eqBool q k with
      | true =>
        have hqk : q = k := (ord.eqBool_eq_true).mp heq
        subst hqk
        simp only [ite_true]
        exact (keyStrictlySorted_cons_iff).mpr ⟨hall, htl⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have hnotlt : ¬ ord.lt q k := by
          intro h
          have : ord.ltBool q k = true := (ord.ltBool_eq_true).mpr h
          rw [this] at hlt
          contradiction
        have hnoteq : q ≠ k := by
          intro h
          have : ord.eqBool q k = true := (ord.eqBool_eq_true).mpr h
          rw [this] at heq
          contradiction
        have hkq : ord.lt k q := by
          rcases ord.trichotomy q k with h1 | h2 | h3
          · exact False.elim (hnotlt h1)
          · exact False.elim (hnoteq h2)
          · exact h3
        rw [keyStrictlySorted_cons_iff]
        refine ⟨?_, ih htl⟩
        intro p hp
        rcases mem_sortedInsert_key ord hp with hpq | ⟨p', hp', hpeq⟩
        · rw [hpq]; exact hkq
        · rw [← hpeq]; exact hall p' hp'

/-- `sortedLookup` after `sortedInsert` satisfies the exact map update law. -/
theorem sortedLookup_sortedInsert {K V : Type} (ord : StrictLinearOrder K)
    {m : List (K × V)} (hm : KeyStrictlySorted ord.lt m) (q : K) (val : V) (x : K) :
    sortedLookup ord (sortedInsert ord m q val) x =
      if ord.eqBool q x then some val else sortedLookup ord m x := by
  induction m with
  | nil =>
    simp [sortedInsert, sortedLookup]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rw [keyStrictlySorted_cons_iff] at hm
    rcases hm with ⟨hall, htl⟩
    simp only [sortedInsert]
    cases hlt : ord.ltBool q k with
    | true =>
      simp only [ite_true, sortedLookup]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases heq : ord.eqBool q k with
      | true =>
        have hqk : q = k := (ord.eqBool_eq_true).mp heq
        subst hqk
        simp only [ite_true, sortedLookup]
        cases ord.eqBool q x <;> rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false, sortedLookup]
        cases hkx : ord.eqBool k x with
        | true =>
          have hkeqx : k = x := (ord.eqBool_eq_true).mp hkx
          subst hkeqx
          have hqxF : ord.eqBool q k = false := heq
          simp [hqxF]
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          exact ih htl

/-- Canonical deletion from a strictly sorted entry list. -/
def sortedDelete {K V : Type} (ord : StrictLinearOrder K) :
    List (K × V) → K → List (K × V)
  | [], _ => []
  | (k, v) :: rest, q =>
    if ord.eqBool k q then rest
    else (k, v) :: sortedDelete ord rest q

theorem mem_sortedDelete {K V : Type} (ord : StrictLinearOrder K)
    {m : List (K × V)} {q : K} {p : K × V} (hp : p ∈ sortedDelete ord m q) :
    p ∈ m := by
  induction m with
  | nil => simp [sortedDelete] at hp
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [sortedDelete] at hp
    cases heq : ord.eqBool k q with
    | true =>
      rw [heq] at hp
      simp only [ite_true] at hp
      exact List.mem_cons_of_mem _ hp
    | false =>
      rw [heq] at hp
      simp only [Bool.false_eq_true, ite_false] at hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hmem)

/-- `sortedDelete` preserves `KeyStrictlySorted`. -/
theorem sortedDelete_sorted {K V : Type} (ord : StrictLinearOrder K)
    {m : List (K × V)} (hm : KeyStrictlySorted ord.lt m) (q : K) :
    KeyStrictlySorted ord.lt (sortedDelete ord m q) := by
  induction m with
  | nil => simp [sortedDelete, KeyStrictlySorted]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rw [keyStrictlySorted_cons_iff] at hm
    rcases hm with ⟨hall, htl⟩
    simp only [sortedDelete]
    cases heq : ord.eqBool k q with
    | true =>
      simp only [ite_true]
      exact htl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [keyStrictlySorted_cons_iff]
      exact ⟨fun p hp => hall p (mem_sortedDelete ord hp), ih htl⟩

/-- `sortedLookup` after `sortedDelete` satisfies the exact map deletion law. -/
theorem sortedLookup_sortedDelete {K V : Type} (ord : StrictLinearOrder K)
    {m : List (K × V)} (hm : KeyStrictlySorted ord.lt m) (q : K) (x : K) :
    sortedLookup ord (sortedDelete ord m q) x =
      if ord.eqBool q x then none else sortedLookup ord m x := by
  induction m with
  | nil =>
    simp [sortedDelete, sortedLookup]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rw [keyStrictlySorted_cons_iff] at hm
    rcases hm with ⟨hall, htl⟩
    simp only [sortedDelete]
    cases hkq : ord.eqBool k q with
    | true =>
      have hkeqq : k = q := (ord.eqBool_eq_true).mp hkq
      subst hkeqq
      simp only [ite_true, sortedLookup]
      cases hkx : ord.eqBool k x with
      | true =>
        have hkeqx : k = x := (ord.eqBool_eq_true).mp hkx
        subst hkeqx
        simp only [ite_true]
        exact sortedLookup_none_of_lt_all ord hall
      | false =>
        simp
    | false =>
      have hkne : k ≠ q := by
        intro h
        have : ord.eqBool k q = true := (ord.eqBool_eq_true).mpr h
        rw [this] at hkq
        contradiction
      simp only [Bool.false_eq_true, ite_false, sortedLookup]
      cases hkx : ord.eqBool k x with
      | true =>
        have hkeqx : k = x := (ord.eqBool_eq_true).mp hkx
        subst hkeqx
        have hqkF : ord.eqBool q k = false := by
          cases hb : ord.eqBool q k with
          | false => rfl
          | true => exact False.elim (hkne ((ord.eqBool_eq_true).mp hb).symm)
        simp [hqkF]
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact ih htl

/-- Algebraic map construction operations (`set k v` and `del k`). -/
inductive MapOp (K V : Type) where
  | set (k : K) (v : V) : MapOp K V
  | del (k : K) : MapOp K V

/-- Left-to-right functional reference semantics of a sequence of map operations. -/
def evalOpsSem {K V : Type} (ord : StrictLinearOrder K) (ops : List (MapOp K V)) :
    K → Option V :=
  ops.foldl
    (fun fn op =>
      match op with
      | .set k v => fun x => if ord.eqBool k x then some v else fn x
      | .del k => fun x => if ord.eqBool k x then none else fn x)
    (fun _ => none)

/-- Canonical sorted map builder executing `ops` left-to-right. -/
def fromOps {K V : Type} (ord : StrictLinearOrder K) (ops : List (MapOp K V)) :
    List (K × V) :=
  ops.foldl
    (fun m op =>
      match op with
      | .set k v => sortedInsert ord m k v
      | .del k => sortedDelete ord m k)
    []

private theorem fromOps_foldl_inv {K V : Type} (ord : StrictLinearOrder K)
    (ops : List (MapOp K V)) (m : List (K × V)) (fn : K → Option V)
    (hsort : KeyStrictlySorted ord.lt m)
    (hrel : ∀ x, sortedLookup ord m x = fn x) :
    let m' := ops.foldl
      (fun acc op => match op with
        | .set k v => sortedInsert ord acc k v
        | .del k => sortedDelete ord acc k) m
    let fn' := ops.foldl
      (fun acc op => match op with
        | .set k v => fun x => if ord.eqBool k x then some v else acc x
        | .del k => fun x => if ord.eqBool k x then none else acc x) fn
    KeyStrictlySorted ord.lt m' ∧ ∀ x, sortedLookup ord m' x = fn' x := by
  induction ops generalizing m fn with
  | nil => exact ⟨hsort, hrel⟩
  | cons op rest ih =>
    cases op with
    | set k v =>
      simp only [List.foldl_cons]
      apply ih
      · exact sortedInsert_sorted ord hsort k v
      · intro x
        rw [sortedLookup_sortedInsert ord hsort k v x, hrel x]
    | del k =>
      simp only [List.foldl_cons]
      apply ih
      · exact sortedDelete_sorted ord hsort k
      · intro x
        rw [sortedLookup_sortedDelete ord hsort k x, hrel x]

/-- Every map built by `fromOps` is strictly sorted by key. -/
theorem fromOps_sorted {K V : Type} (ord : StrictLinearOrder K) (ops : List (MapOp K V)) :
    KeyStrictlySorted ord.lt (fromOps ord ops) :=
  (fromOps_foldl_inv ord ops [] (fun _ => none)
    (by simp [KeyStrictlySorted]) (fun _ => rfl)).1

/-- Every map built by `fromOps` matches the pure functional reference semantics pointwise. -/
theorem fromOps_lookup_eq_sem {K V : Type} (ord : StrictLinearOrder K)
    (ops : List (MapOp K V)) (x : K) :
    sortedLookup ord (fromOps ord ops) x = evalOpsSem ord ops x :=
  (fromOps_foldl_inv ord ops [] (fun _ => none)
    (by simp [KeyStrictlySorted]) (fun _ => rfl)).2 x

/-! ============================================================================
    SECTION 3: CANONICAL UNIQUENESS & REPRESENTATION INDEPENDENCE (DETERMINISM)
    ============================================================================ -/

/-- **Extensional Uniqueness Theorem**:
    Any two strictly key-sorted entry lists that agree on every lookup are
    **structurally identical lists** (`m1 = m2`). -/
theorem strictlySorted_ext_unique {K V : Type} (ord : StrictLinearOrder K)
    {m1 m2 : List (K × V)}
    (h1 : KeyStrictlySorted ord.lt m1)
    (h2 : KeyStrictlySorted ord.lt m2)
    (hext : ∀ x, sortedLookup ord m1 x = sortedLookup ord m2 x) :
    m1 = m2 := by
  induction m1 generalizing m2 with
  | nil =>
    cases m2 with
    | nil => rfl
    | cons hd2 tl2 =>
      rcases hd2 with ⟨k2, v2⟩
      have hq := hext k2
      have hkk : ord.eqBool k2 k2 = true := (ord.eqBool_eq_true).mpr rfl
      simp [sortedLookup, hkk] at hq
  | cons hd1 tl1 ih =>
    rcases hd1 with ⟨k1, v1⟩
    cases m2 with
    | nil =>
      have hq := hext k1
      have hkk : ord.eqBool k1 k1 = true := (ord.eqBool_eq_true).mpr rfl
      simp [sortedLookup, hkk] at hq
    | cons hd2 tl2 =>
      rcases hd2 with ⟨k2, v2⟩
      rw [keyStrictlySorted_cons_iff] at h1 h2
      rcases h1 with ⟨hall1, htl1⟩
      rcases h2 with ⟨hall2, htl2⟩
      have hk1k2 : k1 = k2 := by
        rcases ord.trichotomy k1 k2 with hlt | heq | hgt
        · -- If `k1 < k2`, then `k1` is strictly less than all of `(k2, v2) :: tl2`,
          -- contradicting `lookup m1 k1 = some v1`.
          have hq := hext k1
          have hkk : ord.eqBool k1 k1 = true := (ord.eqBool_eq_true).mpr rfl
          have hnone : sortedLookup ord ((k2, v2) :: tl2) k1 = none := by
            apply sortedLookup_none_of_lt_all ord
            intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hmem
            · exact hlt
            · exact ord.trans hlt (hall2 p hmem)
          rw [hnone] at hq
          simp [sortedLookup, hkk] at hq
        · exact heq
        · -- Symmetric case: `k2 < k1` contradicts `lookup m2 k2 = some v2`.
          have hq := hext k2
          have hkk : ord.eqBool k2 k2 = true := (ord.eqBool_eq_true).mpr rfl
          have hnone : sortedLookup ord ((k1, v1) :: tl1) k2 = none := by
            apply sortedLookup_none_of_lt_all ord
            intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hmem
            · exact hgt
            · exact ord.trans hgt (hall1 p hmem)
          rw [hnone] at hq
          simp [sortedLookup, hkk] at hq
      subst hk1k2
      have hv1v2 : v1 = v2 := by
        have hq := hext k1
        have hkk : ord.eqBool k1 k1 = true := (ord.eqBool_eq_true).mpr rfl
        simp [sortedLookup, hkk] at hq
        exact hq
      subst hv1v2
      congr 1
      apply ih htl1 htl2
      intro x
      by_cases hkx : k1 = x
      · subst hkx
        rw [sortedLookup_none_of_lt_all ord hall1, sortedLookup_none_of_lt_all ord hall2]
      · have hq := hext x
        have hkxF : ord.eqBool k1 x = false := by
          cases hb : ord.eqBool k1 x with
          | false => rfl
          | true => exact False.elim (hkx ((ord.eqBool_eq_true).mp hb))
        simp only [sortedLookup, hkxF, Bool.false_eq_true, ite_false] at hq
        exact hq

/-- **Insertion-Order Independence (Determinism)**:
    Any two sequences of map operations `ops1`, `ops2` yielding extensionally
    equal partial functions produce the **exact same canonical sorted entry list**. -/
theorem fromOps_deterministic_of_ext_eq {K V : Type} (ord : StrictLinearOrder K)
    {ops1 ops2 : List (MapOp K V)}
    (hext : ∀ x, evalOpsSem ord ops1 x = evalOpsSem ord ops2 x) :
    fromOps ord ops1 = fromOps ord ops2 := by
  apply strictlySorted_ext_unique ord (fromOps_sorted ord ops1) (fromOps_sorted ord ops2)
  intro x
  rw [fromOps_lookup_eq_sem ord ops1 x, fromOps_lookup_eq_sem ord ops2 x, hext x]

/-- Arbitrary unsorted last-write-wins raw backing store lookup (modeling
    insertion-order or bucket-scanned association lists). -/
def rawLookup {K V : Type} (ord : StrictLinearOrder K) (raw : List (K × V)) (x : K) :
    Option V :=
  raw.foldl (fun acc kv => if ord.eqBool kv.1 x then some kv.2 else acc) none

/-- Canonicalize any arbitrary unsorted raw backing store into the unique
    strictly-sorted entry list. -/
def canonicalizeRaw {K V : Type} (ord : StrictLinearOrder K) (raw : List (K × V)) :
    List (K × V) :=
  raw.foldl (fun acc kv => sortedInsert ord acc kv.1 kv.2) []

private theorem canonicalizeRaw_foldl_inv {K V : Type} (ord : StrictLinearOrder K)
    (raw : List (K × V)) (m : List (K × V)) (fn : K → Option V)
    (hsort : KeyStrictlySorted ord.lt m)
    (hrel : ∀ x, sortedLookup ord m x = fn x) :
    KeyStrictlySorted ord.lt (raw.foldl (fun acc kv => sortedInsert ord acc kv.1 kv.2) m) ∧
    ∀ x, sortedLookup ord (raw.foldl (fun acc kv => sortedInsert ord acc kv.1 kv.2) m) x =
      raw.foldl (fun acc kv => if ord.eqBool kv.1 x then some kv.2 else acc) (fn x) := by
  induction raw generalizing m fn with
  | nil => exact ⟨hsort, hrel⟩
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [List.foldl_cons]
    have hstep := ih (sortedInsert ord m k v) (fun x => if ord.eqBool k x then some v else fn x)
      (sortedInsert_sorted ord hsort k v)
      (fun x => by rw [sortedLookup_sortedInsert ord hsort k v x, hrel x])
    refine ⟨hstep.1, fun x => ?_⟩
    exact hstep.2 x

theorem canonicalizeRaw_sorted {K V : Type} (ord : StrictLinearOrder K) (raw : List (K × V)) :
    KeyStrictlySorted ord.lt (canonicalizeRaw ord raw) :=
  (canonicalizeRaw_foldl_inv ord raw [] (fun _ => none)
    (by simp [KeyStrictlySorted]) (fun _ => rfl)).1

theorem canonicalizeRaw_lookup_eq_rawLookup {K V : Type} (ord : StrictLinearOrder K)
    (raw : List (K × V)) (x : K) :
    sortedLookup ord (canonicalizeRaw ord raw) x = rawLookup ord raw x :=
  (canonicalizeRaw_foldl_inv ord raw [] (fun _ => none)
    (by simp [KeyStrictlySorted]) (fun _ => rfl)).2 x

/-- Canonicalization is invariant across any two extensionally equal raw backing stores. -/
theorem canonicalizeRaw_deterministic {K V : Type} (ord : StrictLinearOrder K)
    {r1 r2 : List (K × V)}
    (hext : ∀ x, rawLookup ord r1 x = rawLookup ord r2 x) :
    canonicalizeRaw ord r1 = canonicalizeRaw ord r2 := by
  apply strictlySorted_ext_unique ord
    (canonicalizeRaw_sorted ord r1) (canonicalizeRaw_sorted ord r2)
  intro x
  rw [canonicalizeRaw_lookup_eq_rawLookup, canonicalizeRaw_lookup_eq_rawLookup, hext x]

/-- For an already-strictly-sorted map `m`, `rawLookup ord m x = sortedLookup ord m x`. -/
theorem rawLookup_eq_sortedLookup_of_sorted {K V : Type} (ord : StrictLinearOrder K)
    {m : List (K × V)} (hm : KeyStrictlySorted ord.lt m) (x : K) :
    rawLookup ord m x = sortedLookup ord m x := by
  have hfold_none : ∀ (l : List (K × V)) (acc : Option V),
      (∀ p ∈ l, p.1 ≠ x) →
      l.foldl (fun a kv => if ord.eqBool kv.1 x then some kv.2 else a) acc = acc := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons kv rest ih =>
      intro acc hne
      simp only [List.foldl_cons]
      have hne0 : kv.1 ≠ x := hne kv (List.mem_cons_self ..)
      have hF : ord.eqBool kv.1 x = false := by
        cases hb : ord.eqBool kv.1 x with
        | false => rfl
        | true => exact False.elim (hne0 ((ord.eqBool_eq_true).mp hb))
      rw [hF]
      simp only [Bool.false_eq_true, ite_false]
      exact ih acc (fun p hp => hne p (List.mem_cons_of_mem _ hp))
  unfold rawLookup
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rw [keyStrictlySorted_cons_iff] at hm
    rcases hm with ⟨hall, htl⟩
    simp only [List.foldl_cons, sortedLookup]
    cases hkx : ord.eqBool k x with
    | true =>
      have hkeqx : k = x := (ord.eqBool_eq_true).mp hkx
      subst hkeqx
      simp only [ite_true]
      exact hfold_none tl (some v) (fun p hp => ord.ne_of_gt (hall p hp))
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact ih htl

/-- Canonicalization is idempotent on all raw backing stores. -/
theorem canonicalizeRaw_idempotent {K V : Type} (ord : StrictLinearOrder K) (raw : List (K × V)) :
    canonicalizeRaw ord (canonicalizeRaw ord raw) = canonicalizeRaw ord raw := by
  have hs := canonicalizeRaw_sorted ord raw
  apply strictlySorted_ext_unique ord (canonicalizeRaw_sorted ord _) hs
  intro x
  rw [canonicalizeRaw_lookup_eq_rawLookup, rawLookup_eq_sortedLookup_of_sorted ord hs]

/-! ============================================================================
    SECTION 4: EXACT KEY-VALUE BIJECTION & `for k -> v in map` SEMANTICS
    ============================================================================ -/

/-- **Entry-Lookup Equivalence**:
    In a strictly sorted map `m`, `(k, v)` is yielded during iteration iff
    `sortedLookup ord m k = some v`. -/
theorem entry_mem_iff_lookup {K V : Type} (ord : StrictLinearOrder K)
    {m : List (K × V)} (hm : KeyStrictlySorted ord.lt m) (k : K) (v : V) :
    (k, v) ∈ m ↔ sortedLookup ord m k = some v := by
  constructor
  · intro hmem
    induction m with
    | nil => simp at hmem
    | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      rw [keyStrictlySorted_cons_iff] at hm
      rcases hm with ⟨hall, htl⟩
      simp only [List.mem_cons] at hmem
      simp only [sortedLookup]
      rcases hmem with heq | htail
      · injection heq with hk hv
        subst hk; subst hv
        have hkk : ord.eqBool k k = true := (ord.eqBool_eq_true).mpr rfl
        simp [hkk]
      · have hlt : ord.lt k' k := hall (k, v) htail
        have hne : k' ≠ k := ord.ne_of_lt hlt
        have hF : ord.eqBool k' k = false := by
          cases hb : ord.eqBool k' k with
          | false => rfl
          | true => exact False.elim (hne ((ord.eqBool_eq_true).mp hb))
        rw [hF]
        simp only [Bool.false_eq_true, ite_false]
        exact ih htl htail
  · exact mem_of_sortedLookup_some ord

/-- **Domain Membership Equivalence**:
    Key `k` appears in the yielded key stream `m.map Prod.fst` iff `k` is in
    the semantic domain of `m`. -/
theorem key_mem_iff_lookup_isSome {K V : Type} (ord : StrictLinearOrder K)
    {m : List (K × V)} (hm : KeyStrictlySorted ord.lt m) (k : K) :
    k ∈ m.map Prod.fst ↔ (sortedLookup ord m k).isSome = true := by
  constructor
  · intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨⟨k', v⟩, hkv, rfl⟩
    have hl := (entry_mem_iff_lookup ord hm k' v).mp hkv
    rw [hl]
    rfl
  · intro hsome
    cases hl : sortedLookup ord m k with
    | none => rw [hl] at hsome; contradiction
    | some v =>
      have hmem := (entry_mem_iff_lookup ord hm k v).mpr hl
      exact List.mem_map.mpr ⟨(k, v), hmem, rfl⟩

/-- **Exact Visit-Count-One Theorem**:
    Every key in the semantic domain of `m` is visited **exactly once** during
    iteration; every key outside the domain is visited **zero times**. -/
theorem key_count_eq_one_iff_isSome {K V : Type} (ord : StrictLinearOrder K)
    {m : List (K × V)} (hm : KeyStrictlySorted ord.lt m) (k : K) :
    (m.map Prod.fst).countP (fun k' => ord.eqBool k' k) =
      if (sortedLookup ord m k).isSome then 1 else 0 := by
  induction m with
  | nil => simp [sortedLookup]
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    rw [keyStrictlySorted_cons_iff] at hm
    rcases hm with ⟨hall, htl⟩
    simp only [List.map_cons, List.countP_cons, sortedLookup]
    by_cases h0 : ord.eqBool k0 k = true
    · have hk0 : k0 = k := (ord.eqBool_eq_true).mp h0
      subst hk0
      simp only [h0, ite_true, Option.isSome_some]
      have hnone : sortedLookup ord tl k0 = none := sortedLookup_none_of_lt_all ord hall
      have htail0 := ih htl
      rw [hnone] at htail0
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at htail0
      omega
    · have h0F : ord.eqBool k0 k = false := Bool.eq_false_iff.mpr h0
      simp only [h0F, Bool.false_eq_true, ite_false, Nat.add_zero]
      exact ih htl

/-- Helper: `List.Pairwise R xs` implies index-wise strict ordering `i < j → R xs[i] xs[j]`. -/
private theorem pairwise_getElem {α : Type} {R : α → α → Prop} {xs : List α}
    (hp : List.Pairwise R xs) :
    ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j → R xs[i] xs[j] := by
  induction xs with
  | nil => intro i _ hi; simp at hi
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hp
    rcases hp with ⟨hall, htl⟩
    intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact hall tl[j'] (List.getElem_mem hj')
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih htl i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)

/-- **Index-to-Graph Bijection Theorem**:
    For any strictly sorted map `m`, indexing `i ↦ m[i]` is a strict
    order-preserving bijection between `Fin m.length` and the semantic map graph
    `{(k, v) | sortedLookup ord m k = some v}`:
      1. Strict monotonicity: `i < j → ord.lt m[i].1 m[j].1`.
      2. Key injectivity: `i ≠ j → m[i].1 ≠ m[j].1`.
      3. Soundness: every yielded pair `(k, v) = m[i]` satisfies `sortedLookup ord m k = some v`.
      4. Unique surjectivity: every `(k, v)` with `sortedLookup ord m k = some v`
         is yielded at a **unique** iteration step `i : Fin m.length`. -/
theorem kv_bijection_with_index {K V : Type} (ord : StrictLinearOrder K)
    {m : List (K × V)} (hm : KeyStrictlySorted ord.lt m) :
    (∀ (i j : Fin m.length), i.val < j.val → ord.lt m[i.val].1 m[j.val].1) ∧
    (∀ (i j : Fin m.length), i ≠ j → m[i.val].1 ≠ m[j.val].1) ∧
    (∀ (i : Fin m.length), sortedLookup ord m m[i.val].1 = some m[i.val].2) ∧
    (∀ (k : K) (v : V), sortedLookup ord m k = some v →
      ∃ (i : Fin m.length), m[i.val] = (k, v) ∧
        ∀ (j : Fin m.length), m[j.val] = (k, v) → j = i) := by
  have hmono : ∀ (i j : Fin m.length), i.val < j.val → ord.lt m[i.val].1 m[j.val].1 := by
    intro i j hij
    have hpw := pairwise_getElem hm i.val j.val
      (by simp [i.isLt]) (by simp [j.isLt]) hij
    simpa using hpw
  have hinj : ∀ (i j : Fin m.length), i ≠ j → m[i.val].1 ≠ m[j.val].1 := by
    intro i j hne
    have hvalne : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
    by_cases hlt : i.val < j.val
    · exact ord.ne_of_lt (hmono i j hlt)
    · have hgt : j.val < i.val := by omega
      exact ord.ne_of_gt (hmono j i hgt)
  refine ⟨hmono, hinj, ?_, ?_⟩
  · intro i
    have hmem : (m[i.val].1, m[i.val].2) ∈ m := List.getElem_mem i.isLt
    exact (entry_mem_iff_lookup ord hm m[i.val].1 m[i.val].2).mp hmem
  · intro k v hl
    have hmem : (k, v) ∈ m := (entry_mem_iff_lookup ord hm k v).mpr hl
    rcases List.getElem_of_mem hmem with ⟨idx, hlt, heq⟩
    refine ⟨⟨idx, hlt⟩, heq, ?_⟩
    intro j hj
    by_cases hjeq : j = ⟨idx, hlt⟩
    · exact hjeq
    · have hkneq := hinj j ⟨idx, hlt⟩ hjeq
      have hkeq : m[j.val].1 = m[idx].1 := by
        rw [hj, heq]
      exact False.elim (hkneq hkeq)

/-- ZedPL `for k -> v in m { f k v }` value-transforming map comprehension. -/
def mapForTransform {K V W : Type} (m : List (K × V)) (f : K → V → W) : List (K × W) :=
  m.map (fun kv => (kv.1, f kv.1 kv.2))

/-- ZedPL `for k -> v in m where p k v { f k v }` filtered map comprehension. -/
def mapForFilterTransform {K V W : Type} (m : List (K × V))
    (p : K → V → Bool) (f : K → V → W) : List (K × W) :=
  m.foldr (fun kv acc => if p kv.1 kv.2 then (kv.1, f kv.1 kv.2) :: acc else acc) []

/-- ZedPL stateful / `stdout` fold over `for k -> v in m`. -/
def mapForFold {K V S : Type} (m : List (K × V)) (init : S) (step : S → K → V → S) : S :=
  m.foldl (fun s kv => step s kv.1 kv.2) init

/-- `mapForTransform` preserves the exact key sequence verbatim. -/
theorem mapForTransform_keys_eq {K V W : Type} (m : List (K × V)) (f : K → V → W) :
    (mapForTransform m f).map Prod.fst = m.map Prod.fst := by
  simp [mapForTransform]

/-- `mapForTransform` preserves `KeyStrictlySorted`. -/
theorem mapForTransform_sorted {K V W : Type} {lt : K → K → Prop}
    {m : List (K × V)} (hm : KeyStrictlySorted lt m) (f : K → V → W) :
    KeyStrictlySorted lt (mapForTransform m f) := by
  unfold KeyStrictlySorted at hm ⊢
  rw [mapForTransform_keys_eq]
  exact hm

/-- `mapForTransform` preserves exact entry count (`length`). -/
theorem mapForTransform_length {K V W : Type} (m : List (K × V)) (f : K → V → W) :
    (mapForTransform m f).length = m.length := by
  simp [mapForTransform]

/-- `mapForTransform` preserves exact pointwise lookup
    (`lookup (for k -> v in m { f k v }) x = (lookup m x).map (f x)`). -/
theorem mapForTransform_lookup {K V W : Type} (ord : StrictLinearOrder K)
    (m : List (K × V)) (f : K → V → W) (x : K) :
    sortedLookup ord (mapForTransform m f) x = (sortedLookup ord m x).map (f x) := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [mapForTransform, List.map_cons, sortedLookup]
    cases hkx : ord.eqBool k x with
    | true =>
      have hk : k = x := (ord.eqBool_eq_true).mp hkx
      subst hk
      simp
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact ih

/-- Fusion law for nested `for k -> v in m` comprehensions. -/
theorem mapForTransform_fusion {K V W U : Type} (m : List (K × V))
    (f : K → V → W) (g : K → W → U) :
    mapForTransform (mapForTransform m f) g = mapForTransform m (fun k v => g k (f k v)) := by
  simp [mapForTransform]

/-- Membership key projection for `mapForFilterTransform`. -/
theorem mem_mapForFilterTransform_key {K V W : Type}
    {m : List (K × V)} {p : K → V → Bool} {f : K → V → W} {q : K × W}
    (hq : q ∈ mapForFilterTransform m p f) :
    ∃ v : V, (q.1, v) ∈ m ∧ p q.1 v = true ∧ q.2 = f q.1 v := by
  induction m with
  | nil => simp [mapForFilterTransform] at hq
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [mapForFilterTransform, List.foldr_cons] at hq
    cases hp : p k v with
    | true =>
      rw [hp] at hq
      simp only [ite_true] at hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact ⟨v, List.mem_cons_self .., hp, rfl⟩
      · rcases ih hmem with ⟨v', hv', hp', hfv'⟩
        exact ⟨v', List.mem_cons_of_mem _ hv', hp', hfv'⟩
    | false =>
      rw [hp] at hq
      simp only [Bool.false_eq_true, ite_false] at hq
      rcases ih hq with ⟨v', hv', hp', hfv'⟩
      exact ⟨v', List.mem_cons_of_mem _ hv', hp', hfv'⟩

/-- `mapForFilterTransform` (`for k -> v in m where p k v { f k v }`) preserves
    `KeyStrictlySorted`. -/
theorem mapForFilterTransform_sorted {K V W : Type} {lt : K → K → Prop}
    {m : List (K × V)} (hm : KeyStrictlySorted lt m)
    (p : K → V → Bool) (f : K → V → W) :
    KeyStrictlySorted lt (mapForFilterTransform m p f) := by
  induction m with
  | nil => simp [mapForFilterTransform, KeyStrictlySorted]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rw [keyStrictlySorted_cons_iff] at hm
    rcases hm with ⟨hall, htl⟩
    simp only [mapForFilterTransform, List.foldr_cons]
    cases hp : p k v with
    | true =>
      simp only [ite_true]
      rw [keyStrictlySorted_cons_iff]
      refine ⟨?_, ih htl⟩
      intro q hq
      rcases mem_mapForFilterTransform_key hq with ⟨v', hv', _, _⟩
      exact hall (q.1, v') hv'
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact ih htl

/-- `mapForFilterTransform` preserves exact filtered lookup semantics. -/
theorem mapForFilterTransform_lookup {K V W : Type} (ord : StrictLinearOrder K)
    {m : List (K × V)} (hm : KeyStrictlySorted ord.lt m)
    (p : K → V → Bool) (f : K → V → W) (x : K) :
    sortedLookup ord (mapForFilterTransform m p f) x =
      match sortedLookup ord m x with
      | none => none
      | some v => if p x v then some (f x v) else none := by
  induction m with
  | nil => simp [mapForFilterTransform, sortedLookup]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rw [keyStrictlySorted_cons_iff] at hm
    rcases hm with ⟨hall, htl⟩
    simp only [mapForFilterTransform, List.foldr_cons, sortedLookup]
    cases hkx : ord.eqBool k x with
    | true =>
      have hk : k = x := (ord.eqBool_eq_true).mp hkx
      subst hk
      simp only [ite_true]
      cases hp : p k v with
      | true =>
        simp [sortedLookup, hkx]
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        apply sortedLookup_none_of_lt_all ord
        intro q hq
        rcases mem_mapForFilterTransform_key hq with ⟨v', hv', _, _⟩
        exact hall (q.1, v') hv'
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases hp : p k v with
      | true =>
        simp only [ite_true, sortedLookup, hkx, Bool.false_eq_true, ite_false]
        exact ih htl
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact ih htl

/-- **Non-Commutative Fold Determinism Theorem**:
    Even for an arbitrary non-commutative fold step `step : S → K → V → S`
    (such as printing `k -> v` to `stdout` or string concatenation), any two
    operation logs yielding extensionally equal maps produce the **exact same
    fold output**. -/
theorem mapForFold_deterministic {K V S : Type} (ord : StrictLinearOrder K)
    {ops1 ops2 : List (MapOp K V)}
    (hext : ∀ x, evalOpsSem ord ops1 x = evalOpsSem ord ops2 x)
    (init : S) (step : S → K → V → S) :
    mapForFold (fromOps ord ops1) init step =
      mapForFold (fromOps ord ops2) init step := by
  rw [fromOps_deterministic_of_ext_eq ord hext]

/-- **Raw Backing-Store Fold Determinism Theorem**:
    Iterating via `canonicalizeRaw` yields identical non-commutative fold
    results for any two extensionally equal raw backing stores. -/
theorem mapForFold_canonicalizeRaw_deterministic {K V S : Type} (ord : StrictLinearOrder K)
    {r1 r2 : List (K × V)}
    (hext : ∀ x, rawLookup ord r1 x = rawLookup ord r2 x)
    (init : S) (step : S → K → V → S) :
    mapForFold (canonicalizeRaw ord r1) init step =
      mapForFold (canonicalizeRaw ord r2) init step := by
  rw [canonicalizeRaw_deterministic ord hext]

/-! ============================================================================
    SECTION 5: FIVE CONCRETE NEGATIVE-CONTROL REFUTATION THEOREMS
    ============================================================================ -/

/-- Buggy insertion-order backing store (appends or updates in insertion order
    instead of maintaining sorted key order). -/
def buggyInsertionOrderSet (m : List (Int × Int)) (q val : Int) : List (Int × Int) :=
  match m with
  | [] => [(q, val)]
  | (k, v) :: rest =>
    if k == q then (q, val) :: rest else (k, v) :: buggyInsertionOrderSet rest q val

/-- Negative Control 1: Unsorted insertion-order iteration breaks determinism.
    Inserting `(2, 20)` then `(1, 10)` vs `(1, 10)` then `(2, 20)` creates
    extensionally equal maps (`∀ x, rawLookup r1 x = rawLookup r2 x`), yet
    non-commutative fold (`acc * 100 + k`) diverges (`201 ≠ 102`), whereas
    canonical sorted `canonicalizeRaw` produces identical output `102 = 102`. -/
theorem neg_ctrl_1_insertion_order_breaks_determinism :
    let r1 := buggyInsertionOrderSet (buggyInsertionOrderSet [] 2 20) 1 10
    let r2 := buggyInsertionOrderSet (buggyInsertionOrderSet [] 1 10) 2 20
    (∀ x : Int, rawLookup intStrictLinearOrder r1 x = rawLookup intStrictLinearOrder r2 x) ∧
    mapForFold r1 (0 : Int) (fun acc k _ => acc * 100 + k) ≠
      mapForFold r2 (0 : Int) (fun acc k _ => acc * 100 + k) ∧
    mapForFold (canonicalizeRaw intStrictLinearOrder r1) (0 : Int) (fun acc k _ => acc * 100 + k) =
      mapForFold (canonicalizeRaw intStrictLinearOrder r2) (0 : Int) (fun acc k _ => acc * 100 + k) := by
  refine ⟨?_, by decide, by decide⟩
  intro x
  change rawLookup intStrictLinearOrder [(2, 20), (1, 10)] x =
    rawLookup intStrictLinearOrder [(1, 10), (2, 20)] x
  unfold rawLookup intStrictLinearOrder StrictLinearOrder.eqBool
  simp only [List.foldl_cons, List.foldl_nil]
  by_cases h1 : (1 : Int) = x
  · subst h1; decide
  · by_cases h2 : (2 : Int) = x
    · subst h2; decide
    · simp only [decide_eq_true_eq, h1, h2, ite_false]

/-- Negative Control 2: Un-deduplicated backing store `[(1, 10), (1, 99)]`
    violates the key-value bijection: iteration visits key `1` twice (violating
    `KeysNodup`), yields the shadowed stale value `(1, 10)` despite
    `rawLookup 1 = some 99`, and disagrees with canonical length `1`. -/
theorem neg_ctrl_2_duplicate_key_breaks_bijection :
    let raw : List (Int × Int) := [(1, 10), (1, 99)]
    ¬ KeysNodup raw ∧
    ((1, 10) ∈ raw ∧ rawLookup intStrictLinearOrder raw 1 = some 99) ∧
    raw.length ≠ (canonicalizeRaw intStrictLinearOrder raw).length := by
  refine ⟨?_, ⟨by decide, by decide⟩, by decide⟩
  unfold KeysNodup
  decide

/-- Buggy "sort keys only" transform: sorts keys while leaving values in
    original insertion order. -/
def buggySortKeysOnly (raw : List (Int × Int)) : List (Int × Int) :=
  let sortedKeys := (canonicalizeRaw intStrictLinearOrder raw).map Prod.fst
  let origVals := raw.map Prod.snd
  sortedKeys.zip origVals

/-- Negative Control 3: Sorting keys independently of values satisfies
    `KeyStrictlySorted`, yet **destroys the key-value bijection** (`(1, 20)` is
    emitted when `rawLookup 1 = some 10`). -/
theorem neg_ctrl_3_sort_keys_only_breaks_kv_pairing :
    let raw : List (Int × Int) := [(2, 20), (1, 10)]
    let broken := buggySortKeysOnly raw
    KeyStrictlySorted intStrictLinearOrder.lt broken ∧
    sortedLookup intStrictLinearOrder broken 1 ≠ rawLookup intStrictLinearOrder raw 1 := by
  refine ⟨?_, by decide⟩
  unfold KeyStrictlySorted buggySortKeysOnly intStrictLinearOrder
  decide

/-- Buggy hash-bucket iteration: orders entries by `(k % cap)` bucket index
    instead of ascending key order. -/
def buggyHashBucketIter (cap : Nat) (entries : List (Nat × Int)) : List (Nat × Int) :=
  (List.range cap).flatMap (fun b => entries.filter (fun kv => kv.1 % cap == b))

/-- Negative Control 4: Hash-bucket iteration violates sorted key order
    (bucket `3 % 3 = 0` precedes `1 % 3 = 1`) and is capacity-dependent
    (`cap = 3` and `cap = 5` yield different iteration orders for the exact
    same map `{(1, 10), (3, 30), (5, 50)}`). -/
theorem neg_ctrl_4_hash_bucket_order_diverges :
    let entries : List (Nat × Int) := [(1, 10), (3, 30), (5, 50)]
    let iter3 := buggyHashBucketIter 3 entries
    let iter5 := buggyHashBucketIter 5 entries
    ¬ List.Pairwise (· < ·) (iter3.map Prod.fst) ∧
    iter3.map Prod.fst ≠ iter5.map Prod.fst := by
  exact ⟨by decide, by decide⟩

/-- Negative Control 5: Append-only overwrite without deduplication causes
    `mapForTransform` (`for k -> v in map { f k v }`) to emit duplicate keys
    and violate exact entry-count preservation relative to the canonical map. -/
theorem neg_ctrl_5_append_overwrite_breaks_transform_bijection :
    let ops : List (MapOp Int Int) := [.set 1 10, .set 2 20, .set 1 99]
    let buggyAppend : List (Int × Int) := [(1, 10), (2, 20), (1, 99)]
    let canon := fromOps intStrictLinearOrder ops
    let f : Int → Int → Int := fun k v => k + v
    ¬ KeysNodup (mapForTransform buggyAppend f) ∧
    KeysNodup (mapForTransform canon f) ∧
    (mapForTransform buggyAppend f).length ≠ (mapForTransform canon f).length := by
  refine ⟨?_, ?_, by decide⟩
  · unfold KeysNodup mapForTransform; decide
  · exact keyStrictlySorted_implies_nodup intStrictLinearOrder
      (mapForTransform_sorted (fromOps_sorted intStrictLinearOrder _) _)

/-! ============================================================================
    SECTION 6: MASTER SOUNDNESS THEOREM & ZERO-TRUST AXIOM AUDIT
    ============================================================================ -/

/-- **Master Theorem (`master_map_for_key_order_deterministic_soundness`)**:
    Unifies all core Issue #17 guarantees for ZedPL's `for k -> v in map`:
      1. Canonical map construction (`fromOps`) preserves strict ascending key
         order and exact reference lookup semantics.
      2. Extensional Uniqueness & Insertion-Order Independence: any two
         operation sequences or raw backing stores with identical lookup
         semantics yield identical canonical sorted entry lists.
      3. Exact Key-Value Bijection: `(k, v) ∈ m ↔ lookup m k = some v`, every
         domain key is visited with count `1` (absent keys `0`), and indexing
         `Fin m.length → K × V` is a strictly order-preserving bijection onto
         the semantic map graph.
      4. `for k -> v in m { f k v }` preserves exact key sequence, strict
         sortedness, length, pointwise lookup, and comprehension fusion.
      5. Filtered `for k -> v in m where p k v { f k v }` preserves strict
         ascending key order and exact filtered lookup semantics.
      6. Non-commutative fold / `stdout` determinism across all extensionally
         equal map constructions. -/
theorem master_map_for_key_order_deterministic_soundness :
    -- 1. Canonical construction soundness
    (∀ {K V : Type} (ord : StrictLinearOrder K) (ops : List (MapOp K V)),
      KeyStrictlySorted ord.lt (fromOps ord ops) ∧
      ∀ x, sortedLookup ord (fromOps ord ops) x = evalOpsSem ord ops x) ∧
    -- 2. Extensional uniqueness & insertion-order / backing-store independence
    (∀ {K V : Type} (ord : StrictLinearOrder K) (ops1 ops2 : List (MapOp K V)),
      (∀ x, evalOpsSem ord ops1 x = evalOpsSem ord ops2 x) →
      fromOps ord ops1 = fromOps ord ops2) ∧
    (∀ {K V : Type} (ord : StrictLinearOrder K) (r1 r2 : List (K × V)),
      (∀ x, rawLookup ord r1 x = rawLookup ord r2 x) →
      canonicalizeRaw ord r1 = canonicalizeRaw ord r2) ∧
    -- 3. Exact key-value bijection & visit-count-1
    (∀ {K V : Type} (ord : StrictLinearOrder K) (m : List (K × V)),
      KeyStrictlySorted ord.lt m →
      (∀ k v, (k, v) ∈ m ↔ sortedLookup ord m k = some v) ∧
      (∀ k, (m.map Prod.fst).countP (fun k' => ord.eqBool k' k) =
        if (sortedLookup ord m k).isSome then 1 else 0) ∧
      (∀ (i j : Fin m.length), i.val < j.val → ord.lt m[i.val].1 m[j.val].1) ∧
      (∀ (k : K) (v : V), sortedLookup ord m k = some v →
        ∃ (i : Fin m.length), m[i.val] = (k, v) ∧
          ∀ (j : Fin m.length), m[j.val] = (k, v) → j = i)) ∧
    -- 4. Unfiltered `for k -> v in m { f k v }` preservation & fusion
    (∀ {K V W U : Type} (ord : StrictLinearOrder K) (m : List (K × V))
      (f : K → V → W) (g : K → W → U),
      KeyStrictlySorted ord.lt m →
      KeyStrictlySorted ord.lt (mapForTransform m f) ∧
      (mapForTransform m f).map Prod.fst = m.map Prod.fst ∧
      (mapForTransform m f).length = m.length ∧
      (∀ x, sortedLookup ord (mapForTransform m f) x = (sortedLookup ord m x).map (f x)) ∧
      mapForTransform (mapForTransform m f) g = mapForTransform m (fun k v => g k (f k v))) ∧
    -- 5. Filtered `for k -> v in m where p k v { f k v }` preservation
    (∀ {K V W : Type} (ord : StrictLinearOrder K) (m : List (K × V))
      (p : K → V → Bool) (f : K → V → W),
      KeyStrictlySorted ord.lt m →
      KeyStrictlySorted ord.lt (mapForFilterTransform m p f) ∧
      ∀ x, sortedLookup ord (mapForFilterTransform m p f) x =
        match sortedLookup ord m x with
        | none => none
        | some v => if p x v then some (f x v) else none) ∧
    -- 6. Non-commutative fold / stdout determinism
    (∀ {K V S : Type} (ord : StrictLinearOrder K) (ops1 ops2 : List (MapOp K V))
      (init : S) (step : S → K → V → S),
      (∀ x, evalOpsSem ord ops1 x = evalOpsSem ord ops2 x) →
      mapForFold (fromOps ord ops1) init step = mapForFold (fromOps ord ops2) init step) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K V ord ops
    exact ⟨fromOps_sorted ord ops, fromOps_lookup_eq_sem ord ops⟩
  · intro K V ord ops1 ops2 hext
    exact fromOps_deterministic_of_ext_eq ord hext
  · intro K V ord r1 r2 hext
    exact canonicalizeRaw_deterministic ord hext
  · intro K V ord m hm
    have hbij := kv_bijection_with_index ord hm
    exact ⟨entry_mem_iff_lookup ord hm,
           key_count_eq_one_iff_isSome ord hm,
           hbij.1,
           hbij.2.2.2⟩
  · intro K V W U ord m f g hm
    exact ⟨mapForTransform_sorted hm f,
           mapForTransform_keys_eq m f,
           mapForTransform_length m f,
           mapForTransform_lookup ord m f,
           mapForTransform_fusion m f g⟩
  · intro K V W ord m p f hm
    exact ⟨mapForFilterTransform_sorted hm p f,
           mapForFilterTransform_lookup ord hm p f⟩
  · intro K V S ord ops1 ops2 init step hext
    exact mapForFold_deterministic ord hext init step

end ZedVerify.MapForKeyOrderDeterministicSound

#print axioms ZedVerify.MapForKeyOrderDeterministicSound.master_map_for_key_order_deterministic_soundness
#print axioms ZedVerify.MapForKeyOrderDeterministicSound.neg_ctrl_1_insertion_order_breaks_determinism
#print axioms ZedVerify.MapForKeyOrderDeterministicSound.neg_ctrl_2_duplicate_key_breaks_bijection
#print axioms ZedVerify.MapForKeyOrderDeterministicSound.neg_ctrl_3_sort_keys_only_breaks_kv_pairing
#print axioms ZedVerify.MapForKeyOrderDeterministicSound.neg_ctrl_4_hash_bucket_order_diverges
#print axioms ZedVerify.MapForKeyOrderDeterministicSound.neg_ctrl_5_append_overwrite_breaks_transform_bijection
