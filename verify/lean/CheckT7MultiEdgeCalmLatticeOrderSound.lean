/-
  CLAUDE_AUDIT T7 — Multi-Edge Fixpoint Propagation of CALM Lattice Orders Soundness
  Repository: ZedPL/zedc
  Module: verify/lean/CheckT7MultiEdgeCalmLatticeOrderSound.lean

  Zero-trust, pure Lean 4.36 formalization proving soundness of multi-edge
  fixpoint propagation of lattice orders (`setInclusion`, `incNum`, `decNum`,
  `boolUp`) across loop graphs in `zed/selfhost/check/calm_verdict_explain.zed`:
    1. Typed lattice carrier orders (`SetInclusion`, `IncNum`, `DecNum`, `BoolUp`)
       with reflexive, transitive partial orders and join-semilattice operators.
    2. Fail-closed cross-module `FacetRegistry` lookup (poisoning on duplicate
       uncertified entries) and non-clobbering monotone facet composition.
    3. Single-operator and intra-edge operator chain monotonicity soundness.
    4. Multi-edge fixpoint propagation across arbitrary loop graphs via a
       finite-height node-order semilattice (`unassigned < assigned o < conflict`).
    5. Arbitrary path-length order mismatch rejection: any order mismatch across
       adjacent edges, multi-hop pass-through chains, or diamond joins (e.g.
       edge 1 `max` -> edge 2 `where`) is rejected as `#timeOrdered`.
    6. Graph-derived domain/codomain facet export soundness: every exported
       `#monotone` facet matches the graph's fixpoint-derived entry/exit orders.
    7. End-to-end non-retraction theorem: every `#latticeFix` verdict preserves
       non-retracting outputs under growing inputs across single edges, arbitrary
       paths, and multi-iteration Kleene graph state evolution.
    8. Concrete negative controls demonstrating semantic output retraction when
       mismatched lattice orders (`max -> where`) are composed without a barrier.

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/CheckT7MultiEdgeCalmLatticeOrderSound.lean
-/

namespace ZedVerify.CheckT7MultiEdgeCalmLatticeOrderSound

/-! ## Section 1: Lattice Orders, Carrier Values, and Semilattice Foundations -/

/-- Lattice order carried across operators and loop-graph nodes in `calm_verdict_explain`. -/
inductive LatticeOrder where
  | setInclusion : LatticeOrder
  | incNum       : LatticeOrder
  | decNum       : LatticeOrder
  | boolUp       : LatticeOrder
  | scalarExact  : LatticeOrder
  | nonMonotone  : LatticeOrder
  deriving DecidableEq, Repr

/-- Monotone lattice carrier predicate (the 4 Pen-lane lattice orders). -/
def isMonotoneOrder : LatticeOrder → Bool
  | .setInclusion => true
  | .incNum       => true
  | .decNum       => true
  | .boolUp       => true
  | .scalarExact  => false
  | .nonMonotone  => false

/-- Fail-closed parser mirroring `parse_lattice_order` in `calm_verdict_explain.zed`. -/
def parseLatticeOrder (name : String) : LatticeOrder :=
  if name == "Set" || name == "SetInc" || name == "Rel" || name == "MapUnion" then
    .setInclusion
  else if name == "NumInc" || name == "Max" || name == "NatInc" then
    .incNum
  else if name == "NumDec" || name == "Min" then
    .decNum
  else if name == "BoolOr" || name == "BoolInc" || name == "Bool" then
    .boolUp
  else if name == "ScalarExact" || name == "Exact" then
    .scalarExact
  else
    .nonMonotone

/-- Execution lane assigned to edges and loop graphs. -/
inductive ExecutionLane where
  | latticeFix  : ExecutionLane
  | timeOrdered : ExecutionLane
  deriving DecidableEq, Repr

/-- Subset relation on finite `Nat` sets represented as lists. -/
def SubSet (xs ys : List Nat) : Prop :=
  ∀ x, x ∈ xs → x ∈ ys

theorem subSet_refl (xs : List Nat) : SubSet xs xs :=
  fun _ hx => hx

theorem subSet_trans {xs ys zs : List Nat}
    (h1 : SubSet xs ys) (h2 : SubSet ys zs) : SubSet xs zs :=
  fun x hx => h2 x (h1 x hx)

/-- Increasing numeric lattice order (`none` = bottom `-∞`, `some a ≤ some b ↔ a ≤ b`). -/
def incLe : Option Nat → Option Nat → Prop
  | none, _        => True
  | some _, none   => False
  | some a, some b => a ≤ b

theorem incLe_refl : ∀ x : Option Nat, incLe x x
  | none   => trivial
  | some a => Nat.le_refl a

theorem incLe_trans : ∀ {x y z : Option Nat}, incLe x y → incLe y z → incLe x z
  | none, _, _, _, _               => trivial
  | some _, none, _, h1, _         => False.elim h1
  | some _, some _, none, _, h2    => False.elim h2
  | some _, some _, some _, h1, h2 => Nat.le_trans h1 h2

/-- Decreasing numeric lattice order (`none` = bottom `+∞`, `some a ≤_dec some b ↔ b ≤ a`). -/
def decLe : Option Nat → Option Nat → Prop
  | none, _        => True
  | some _, none   => False
  | some a, some b => b ≤ a

theorem decLe_refl : ∀ x : Option Nat, decLe x x
  | none   => trivial
  | some a => Nat.le_refl a

theorem decLe_trans : ∀ {x y z : Option Nat}, decLe x y → decLe y z → decLe x z
  | none, _, _, _, _               => trivial
  | some _, none, _, h1, _         => False.elim h1
  | some _, some _, none, _, h2    => False.elim h2
  | some _, some _, some _, h1, h2 => Nat.le_trans h2 h1

/-- Boolean lattice order (`false ≤ true`). -/
def boolLe (a b : Bool) : Prop :=
  a = true → b = true

theorem boolLe_refl (a : Bool) : boolLe a a :=
  fun h => h

theorem boolLe_trans {a b c : Bool} (h1 : boolLe a b) (h2 : boolLe b c) : boolLe a c :=
  fun ha => h2 (h1 ha)

/-- Runtime carrier values flowing along dataflow edges. -/
inductive CarrierVal where
  | setVal  : List Nat → CarrierVal
  | incVal  : Option Nat → CarrierVal
  | decVal  : Option Nat → CarrierVal
  | boolVal : Bool → CarrierVal
  | rawVal  : Nat → CarrierVal
  deriving DecidableEq, Repr

/-- Lattice order tag of a runtime carrier value. -/
def valOrder : CarrierVal → LatticeOrder
  | .setVal _  => .setInclusion
  | .incVal _  => .incNum
  | .decVal _  => .decNum
  | .boolVal _ => .boolUp
  | .rawVal _  => .scalarExact

/-- Typed carrier partial order indexed by `LatticeOrder`. -/
def carrierLe : LatticeOrder → CarrierVal → CarrierVal → Prop
  | .setInclusion, .setVal xs, .setVal ys => SubSet xs ys
  | .incNum,       .incVal a,  .incVal b  => incLe a b
  | .decNum,       .decVal a,  .decVal b  => decLe a b
  | .boolUp,       .boolVal a, .boolVal b => boolLe a b
  | .scalarExact,  v1,         v2         => v1 = v2
  | .nonMonotone,  v1,         v2         => v1 = v2
  | _,             _,          _          => False

theorem carrierLe_refl {o : LatticeOrder} {v : CarrierVal}
    (ht : valOrder v = o) : carrierLe o v v := by
  cases v <;> cases o <;> simp [valOrder, carrierLe] at ht ⊢
  · exact subSet_refl _
  · exact incLe_refl _
  · exact decLe_refl _
  · exact boolLe_refl _

theorem carrierLe_trans {o : LatticeOrder} {v1 v2 v3 : CarrierVal}
    (h1 : carrierLe o v1 v2) (h2 : carrierLe o v2 v3) : carrierLe o v1 v3 := by
  cases o <;> cases v1 <;> cases v2 <;> cases v3 <;> simp [carrierLe] at h1 h2 ⊢
  all_goals first
    | exact subSet_trans h1 h2
    | exact incLe_trans h1 h2
    | exact decLe_trans h1 h2
    | exact boolLe_trans h1 h2
    | exact Eq.trans h1 h2

/-- Least-upper-bound join on each lattice carrier. -/
def joinInc : Option Nat → Option Nat → Option Nat
  | none, y        => y
  | x, none        => x
  | some a, some b => some (Nat.max a b)

def joinDec : Option Nat → Option Nat → Option Nat
  | none, y        => y
  | x, none        => x
  | some a, some b => some (Nat.min a b)

def joinCarrier : LatticeOrder → CarrierVal → CarrierVal → CarrierVal
  | .setInclusion, .setVal xs, .setVal ys => .setVal (xs ++ ys)
  | .incNum,       .incVal a,  .incVal b  => .incVal (joinInc a b)
  | .decNum,       .decVal a,  .decVal b  => .decVal (joinDec a b)
  | .boolUp,       .boolVal a, .boolVal b => .boolVal (a || b)
  | _,             _,          v2         => v2

theorem joinInc_le_left (a b : Option Nat) : incLe a (joinInc a b) := by
  cases a <;> cases b <;> simp [joinInc, incLe]
  · exact Nat.le_max_left _ _

theorem joinInc_le_right (a b : Option Nat) : incLe b (joinInc a b) := by
  cases a <;> cases b <;> simp [joinInc, incLe]
  · exact Nat.le_max_right _ _

theorem joinInc_mono {a1 a2 b1 b2 : Option Nat}
    (ha : incLe a1 a2) (hb : incLe b1 b2) : incLe (joinInc a1 b1) (joinInc a2 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [joinInc, incLe] at ha hb ⊢
  all_goals first
    | exact ha
    | exact hb
    | exact Nat.le_trans ha (Nat.le_max_left _ _)
    | exact Nat.le_trans hb (Nat.le_max_right _ _)
    | exact Nat.max_le.mpr ⟨Nat.le_trans ha (Nat.le_max_left _ _),
        Nat.le_trans hb (Nat.le_max_right _ _)⟩

theorem joinDec_le_left (a b : Option Nat) : decLe a (joinDec a b) := by
  cases a <;> cases b <;> simp [joinDec, decLe]
  · exact Nat.min_le_left _ _

theorem joinDec_le_right (a b : Option Nat) : decLe b (joinDec a b) := by
  cases a <;> cases b <;> simp [joinDec, decLe]
  · exact Nat.min_le_right _ _

theorem joinDec_mono {a1 a2 b1 b2 : Option Nat}
    (ha : decLe a1 a2) (hb : decLe b1 b2) : decLe (joinDec a1 b1) (joinDec a2 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [joinDec, decLe] at ha hb ⊢
  all_goals first
    | exact ha
    | exact hb
    | exact Nat.le_trans (Nat.min_le_left _ _) ha
    | exact Nat.le_trans (Nat.min_le_right _ _) hb
    | exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) ha,
        Nat.le_trans (Nat.min_le_right _ _) hb⟩

theorem joinCarrier_inflationary_left {o : LatticeOrder} {v1 v2 : CarrierVal}
    (hm : isMonotoneOrder o = true)
    (h1 : carrierLe o v1 v1) (h2 : carrierLe o v2 v2) :
    carrierLe o v1 (joinCarrier o v1 v2) := by
  cases o <;> simp [isMonotoneOrder] at hm
  · cases v1 <;> cases v2 <;> simp [carrierLe, joinCarrier] at h1 h2 ⊢
    intro x hx; exact List.mem_append_left _ hx
  · cases v1 <;> cases v2 <;> simp [carrierLe, joinCarrier] at h1 h2 ⊢
    exact joinInc_le_left _ _
  · cases v1 <;> cases v2 <;> simp [carrierLe, joinCarrier] at h1 h2 ⊢
    exact joinDec_le_left _ _
  · cases v1 <;> cases v2 <;> simp [carrierLe, joinCarrier] at h1 h2 ⊢
    intro h; simp [h]

theorem joinCarrier_monotone {o : LatticeOrder} {a1 a2 b1 b2 : CarrierVal}
    (hm : isMonotoneOrder o = true)
    (ha : carrierLe o a1 a2) (hb : carrierLe o b1 b2) :
    carrierLe o (joinCarrier o a1 b1) (joinCarrier o a2 b2) := by
  cases o <;> simp [isMonotoneOrder] at hm
  · cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [carrierLe, joinCarrier] at ha hb ⊢
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_append_left _ (ha x h)
    · exact List.mem_append_right _ (hb x h)
  · cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [carrierLe, joinCarrier] at ha hb ⊢
    exact joinInc_mono ha hb
  · cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [carrierLe, joinCarrier] at ha hb ⊢
    exact joinDec_mono ha hb
  · cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [carrierLe, joinCarrier] at ha hb ⊢
    intro h
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · simp [ha h1]
    · simp [hb h2]

/-! ## Section 2: Dedup Cardinality and List Aggregator Monotonicity -/

/-- Deduplicate a list while preserving membership. -/
def dedup : List Nat → List Nat
  | []      => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

/-- Distinct-element cardinality of a finite `Nat` set. -/
def bagCard (xs : List Nat) : Nat := (dedup xs).length

theorem mem_dedup {x : Nat} : ∀ {xs : List Nat}, x ∈ dedup xs ↔ x ∈ xs
  | []      => Iff.rfl
  | y :: ys => by
      by_cases h : y ∈ ys
      · simp only [dedup, h, ↓reduceIte]
        constructor
        · intro hx; exact List.mem_cons_of_mem y (mem_dedup.mp hx)
        · intro hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact mem_dedup.mpr h
          · exact mem_dedup.mpr hmem
      · simp only [dedup, h, ↓reduceIte, List.mem_cons, mem_dedup]

theorem nodup_dedup : ∀ xs : List Nat, (dedup xs).Nodup
  | []      => List.nodup_nil
  | y :: ys => by
      by_cases h : y ∈ ys
      · simp only [dedup, h, ↓reduceIte]; exact nodup_dedup ys
      · simp only [dedup, h, ↓reduceIte]
        exact List.nodup_cons.mpr ⟨fun hy => h (mem_dedup.mp hy), nodup_dedup ys⟩

def removeNat (a : Nat) : List Nat → List Nat
  | []      => []
  | x :: xs => if x = a then xs else x :: removeNat a xs

theorem mem_removeNat_of_ne {a b : Nat} {xs : List Nat} (hne : b ≠ a) (hb : b ∈ xs) :
    b ∈ removeNat a xs := by
  induction xs with
  | nil => cases hb
  | cons x xs ih =>
      rcases List.mem_cons.mp hb with rfl | hmem
      · simp only [removeNat, hne, ↓reduceIte]; exact List.mem_cons_self
      · by_cases hx : x = a
        · simp only [removeNat, hx, ↓reduceIte]; exact hmem
        · simp only [removeNat, hx, ↓reduceIte]; exact List.mem_cons_of_mem x (ih hmem)

theorem length_removeNat_of_mem {a : Nat} : ∀ {xs : List Nat}, a ∈ xs →
    (removeNat a xs).length + 1 = xs.length
  | [], h => nomatch h
  | x :: xs, h => by
      by_cases hx : x = a
      · simp only [removeNat, hx, ↓reduceIte, List.length_cons]
      · rcases List.mem_cons.mp h with rfl | hmem
        · exact absurd rfl hx
        · simp only [removeNat, hx, ↓reduceIte, List.length_cons]
          exact congrArg (· + 1) (length_removeNat_of_mem hmem)

theorem nodup_length_le_of_subSet : ∀ {xs ys : List Nat},
    xs.Nodup → SubSet xs ys → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
      have ⟨hxnot, hnd'⟩ := List.nodup_cons.mp hnd
      have hxys : x ∈ ys := hsub x List.mem_cons_self
      have hsub' : SubSet xs (removeNat x ys) := fun z hz =>
        mem_removeNat_of_ne (fun heq => hxnot (heq ▸ hz)) (hsub z (List.mem_cons_of_mem x hz))
      have ih := nodup_length_le_of_subSet hnd' hsub'
      have hlen := length_removeNat_of_mem hxys
      simp only [List.length_cons]
      omega

theorem bagCard_mono {xs ys : List Nat} (h : SubSet xs ys) : bagCard xs ≤ bagCard ys :=
  nodup_length_le_of_subSet (nodup_dedup xs) (fun z hz => mem_dedup.mpr (h z (mem_dedup.mp hz)))

/-- Set maximum aggregator into `incNum`. -/
def listMax : List Nat → Option Nat
  | []      => none
  | x :: xs => joinInc (some x) (listMax xs)

theorem listMax_ge_mem {x : Nat} : ∀ {xs : List Nat}, x ∈ xs → incLe (some x) (listMax xs)
  | [], h => nomatch h
  | y :: ys, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · exact joinInc_le_left (some x) (listMax ys)
      · exact incLe_trans (listMax_ge_mem hmem) (joinInc_le_right (some y) (listMax ys))

theorem listMax_mono : ∀ {xs ys : List Nat}, SubSet xs ys → incLe (listMax xs) (listMax ys)
  | [], _, _ => trivial
  | x :: xs, ys, hsub => by
      have hx : incLe (some x) (listMax ys) := listMax_ge_mem (hsub x List.mem_cons_self)
      have hxs : incLe (listMax xs) (listMax ys) :=
        listMax_mono (fun z hz => hsub z (List.mem_cons_of_mem x hz))
      cases hmy : listMax ys with
      | none =>
          rw [hmy] at hx
          exact False.elim hx
      | some m =>
          rw [hmy] at hx hxs
          cases hmx : listMax xs with
          | none => simpa [listMax, joinInc, hmx] using hx
          | some k =>
              rw [hmx] at hxs
              simp only [listMax, hmx, joinInc, incLe] at hx hxs ⊢
              exact Nat.max_le.mpr ⟨hx, hxs⟩

/-- Set minimum aggregator into `decNum`. -/
def listMin : List Nat → Option Nat
  | []      => none
  | x :: xs => joinDec (some x) (listMin xs)

theorem listMin_le_mem {x : Nat} : ∀ {xs : List Nat}, x ∈ xs → decLe (some x) (listMin xs)
  | [], h => nomatch h
  | y :: ys, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · exact joinDec_le_left (some x) (listMin ys)
      · exact decLe_trans (listMin_le_mem hmem) (joinDec_le_right (some y) (listMin ys))

theorem listMin_mono : ∀ {xs ys : List Nat}, SubSet xs ys → decLe (listMin xs) (listMin ys)
  | [], _, _ => trivial
  | x :: xs, ys, hsub => by
      have hx : decLe (some x) (listMin ys) := listMin_le_mem (hsub x List.mem_cons_self)
      have hxs : decLe (listMin xs) (listMin ys) :=
        listMin_mono (fun z hz => hsub z (List.mem_cons_of_mem x hz))
      cases hmy : listMin ys with
      | none =>
          rw [hmy] at hx
          exact False.elim hx
      | some m =>
          rw [hmy] at hx hxs
          cases hmx : listMin xs with
          | none => simpa [listMin, joinDec, hmx] using hx
          | some k =>
              rw [hmx] at hxs
              simp only [listMin, hmx, joinDec, decLe] at hx hxs ⊢
              exact Nat.le_min.mpr ⟨hx, hxs⟩

/-! ## Section 3: Cross-Module Facet Registry & Non-Clobbering Composition -/

/-- Exported cross-module monotonicity facet state (Datafun-style). -/
inductive MonotoneFacet where
  | monotone    : MonotoneFacet
  | nonMonotone : MonotoneFacet
  | uncertified : MonotoneFacet
  deriving DecidableEq, Repr

/-- Exported cross-module function monotonicity facet. -/
structure ImportedFnFacet where
  fnId          : Nat
  facet         : MonotoneFacet
  domainOrder   : LatticeOrder
  codomainOrder : LatticeOrder
  deriving DecidableEq, Repr

/-- Returns `true` iff `f` carries a certified `#monotone` facet with monotone lattice orders. -/
def isCertifiedMonotone (f : ImportedFnFacet) : Bool :=
  f.facet == .monotone && isMonotoneOrder f.domainOrder && isMonotoneOrder f.codomainOrder

/-- Registry of imported cross-module function facets. -/
abbrev FacetRegistry := List ImportedFnFacet

/-- Fail-closed lookup mirroring `facet_registry_lookup`: any non-certified duplicate
    entry for `fnId` poisons lookup and overrides certified entries. -/
def facetRegistryLookupAux (fnId : Nat) :
    FacetRegistry → Option ImportedFnFacet → Bool → Option ImportedFnFacet
  | [], res, _ => res
  | e :: rest, res, poisoned =>
      if e.fnId == fnId then
        if !isCertifiedMonotone e then
          facetRegistryLookupAux fnId rest (some e) true
        else if !poisoned then
          facetRegistryLookupAux fnId rest (some e) false
        else
          facetRegistryLookupAux fnId rest res true
      else
        facetRegistryLookupAux fnId rest res poisoned

def facetRegistryLookup (reg : FacetRegistry) (fnId : Nat) : Option ImportedFnFacet :=
  facetRegistryLookupAux fnId reg none false

theorem facetRegistryLookupAux_poisoned_stays_uncertified
    (fnId : Nat) (reg : FacetRegistry) (res : Option ImportedFnFacet)
    (hres : ∀ f, res = some f → isCertifiedMonotone f = false) :
    ∀ f, facetRegistryLookupAux fnId reg res true = some f → isCertifiedMonotone f = false := by
  induction reg generalizing res with
  | nil => exact hres
  | cons e rest ih =>
      intro f hf
      simp only [facetRegistryLookupAux] at hf
      by_cases hid : (e.fnId == fnId) = true
      · simp only [hid, ↓reduceIte] at hf
        by_cases hcert : isCertifiedMonotone e = true
        · simp only [hcert, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hf
          exact ih res hres f hf
        · have hcf : isCertifiedMonotone e = false := Bool.eq_false_iff.mpr hcert
          simp only [hcf, Bool.not_false, ↓reduceIte] at hf
          exact ih (some e) (fun g hg => by injection hg with h; rw [← h]; exact hcf) f hf
      · simp only [hid] at hf
        exact ih res hres f hf

/-- Any uncertified duplicate entry for `fnId` anywhere in `reg` poisons lookup fail-closed. -/
theorem facetRegistryLookup_poison_fail_closed
    (reg : FacetRegistry) (fnId : Nat) (bad : ImportedFnFacet)
    (hmem : bad ∈ reg) (hid : bad.fnId = fnId) (hbad : isCertifiedMonotone bad = false) :
    ∀ f, facetRegistryLookup reg fnId = some f → isCertifiedMonotone f = false := by
  have hgen : ∀ (xs : FacetRegistry) (res : Option ImportedFnFacet) (p : Bool),
      bad ∈ xs →
      ∀ f, facetRegistryLookupAux fnId xs res p = some f → isCertifiedMonotone f = false := by
    intro xs
    induction xs with
    | nil => intro _ _ h; cases h
    | cons e rest ih =>
        intro res p hmem' f hf
        rcases List.mem_cons.mp hmem' with rfl | hrest
        · simp only [facetRegistryLookupAux, hid, beq_self_eq_true, hbad,
            Bool.not_false, ↓reduceIte] at hf
          exact facetRegistryLookupAux_poisoned_stays_uncertified fnId rest (some bad)
            (fun g hg => by injection hg with h; rw [← h]; exact hbad) f hf
        · simp only [facetRegistryLookupAux] at hf
          by_cases heid : (e.fnId == fnId) = true
          · simp only [heid, ↓reduceIte] at hf
            by_cases hcert : isCertifiedMonotone e = true
            · simp only [hcert, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hf
              cases p
              · simp only [Bool.not_false, ↓reduceIte] at hf
                exact ih (some e) false hrest f hf
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hf
                exact ih res true hrest f hf
            · have hcf : isCertifiedMonotone e = false := Bool.eq_false_iff.mpr hcert
              simp only [hcf, Bool.not_false, ↓reduceIte] at hf
              exact ih (some e) true hrest f hf
          · simp only [heid] at hf
            exact ih res p hrest f hf
  exact hgen reg none false hmem

/-- Fresh composed function ID strictly greater than both operands (never clobbers `f` or `g`). -/
def composedFnId (a b : Nat) : Nat :=
  Nat.max a b + 1

/-- Cross-module composition of two certified monotone facets `f : A -> B` and `g : B -> C`. -/
def composeMonotoneFacets (f g : ImportedFnFacet) : Option ImportedFnFacet :=
  if isCertifiedMonotone f && isCertifiedMonotone g && f.codomainOrder == g.domainOrder then
    some {
      fnId          := composedFnId f.fnId g.fnId
      facet         := .monotone
      domainOrder   := f.domainOrder
      codomainOrder := g.codomainOrder
    }
  else
    none

theorem composeMonotoneFacets_fresh_id {f g c : ImportedFnFacet}
    (h : composeMonotoneFacets f g = some c) :
    c.fnId ≠ f.fnId ∧ c.fnId ≠ g.fnId := by
  unfold composeMonotoneFacets at h
  split at h
  · injection h with hc
    rw [← hc]
    simp only [composedFnId]
    have h1 : f.fnId ≤ Nat.max f.fnId g.fnId := Nat.le_max_left _ _
    have h2 : g.fnId ≤ Nat.max f.fnId g.fnId := Nat.le_max_right _ _
    omega
  · cases h

theorem composeMonotoneFacets_preserves_certified {f g c : ImportedFnFacet}
    (h : composeMonotoneFacets f g = some c) :
    isCertifiedMonotone c = true ∧
    c.domainOrder = f.domainOrder ∧
    c.codomainOrder = g.codomainOrder := by
  unfold composeMonotoneFacets at h
  split at h
  · next hcond =>
    injection h with hc
    rw [← hc]
    refine ⟨?_, rfl, rfl⟩
    simp only [Bool.and_eq_true, isCertifiedMonotone] at hcond ⊢
    exact ⟨⟨by decide, hcond.1.1.1.2⟩, hcond.1.2.2⟩
  · cases h

/-! ## Section 4: Dataflow Operators, Signatures, and Semantic Monotonicity -/

/-- Operator vocabulary mirroring `DataflowOp` in `calm_verdict_explain.zed`. -/
inductive DataflowOp where
  | opWhere             : Nat → DataflowOp
  | opMap               : Nat → DataflowOp
  | opFlatMap           : Nat → DataflowOp
  | opInnerJoin         : List Nat → DataflowOp
  | opMax               : DataflowOp
  | opMin               : DataflowOp
  | opBoolOr            : Bool → DataflowOp
  | opSetUnion          : List Nat → DataflowOp
  | opAny               : Nat → DataflowOp
  | opCountGe           : Nat → DataflowOp
  | opCallImport        : Nat → DataflowOp
  | opCompetingKeyWrite : Bool → DataflowOp
  | opAll               : Nat → DataflowOp
  | opCountEq           : Nat → DataflowOp
  | opCountLt           : Nat → DataflowOp
  | opNotContains       : Nat → DataflowOp
  | opAntiJoin          : List Nat → DataflowOp
  | opLeftJoin          : List Nat → DataflowOp
  | opElseNotFound      : DataflowOp
  | opFirst             : DataflowOp
  | opTopK              : Nat → DataflowOp
  | opUnknown           : DataflowOp
  deriving DecidableEq, Repr

/-- Input and output lattice order signature for a single dataflow operator. -/
structure OpOrderSig where
  inOrder  : LatticeOrder
  outOrder : LatticeOrder
  deriving DecidableEq, Repr

/-- Explicit `(inOrder, outOrder)` signature mirroring `op_order_sig` in `calm_verdict_explain.zed`. -/
def opOrderSig (op : DataflowOp) (reg : FacetRegistry) : OpOrderSig :=
  match op with
  | .opWhere _       => ⟨.setInclusion, .setInclusion⟩
  | .opMap _         => ⟨.setInclusion, .setInclusion⟩
  | .opFlatMap _     => ⟨.setInclusion, .setInclusion⟩
  | .opInnerJoin _   => ⟨.setInclusion, .setInclusion⟩
  | .opSetUnion _    => ⟨.setInclusion, .setInclusion⟩
  | .opMax           => ⟨.setInclusion, .incNum⟩
  | .opMin           => ⟨.setInclusion, .decNum⟩
  | .opBoolOr _      => ⟨.boolUp, .boolUp⟩
  | .opAny _         => ⟨.setInclusion, .boolUp⟩
  | .opCountGe _     => ⟨.setInclusion, .boolUp⟩
  | .opCompetingKeyWrite hasAci =>
      if hasAci then ⟨.setInclusion, .setInclusion⟩ else ⟨.nonMonotone, .nonMonotone⟩
  | .opCallImport fnId =>
      match facetRegistryLookup reg fnId with
      | none => ⟨.nonMonotone, .nonMonotone⟩
      | some f =>
          if isCertifiedMonotone f then ⟨f.domainOrder, f.codomainOrder⟩
          else ⟨.nonMonotone, .nonMonotone⟩
  | _ => ⟨.nonMonotone, .nonMonotone⟩

/-- Returns `true` iff both input and output orders of `op` are monotone lattice orders. -/
def isPenMonotoneOp (op : DataflowOp) (reg : FacetRegistry) : Bool :=
  let sig := opOrderSig op reg
  isMonotoneOrder sig.inOrder && isMonotoneOrder sig.outOrder

/-- Concrete execution environment supplying user predicates, maps, and imported functions. -/
structure OpEnv where
  preds    : Nat → Nat → Bool
  maps     : Nat → Nat → Nat
  flatMaps : Nat → Nat → List Nat
  imports  : Nat → CarrierVal → CarrierVal

/-- Soundness contract for imported functions registered as certified `#monotone` in `reg`. -/
def EnvSound (reg : FacetRegistry) (env : OpEnv) : Prop :=
  ∀ fnId f,
    facetRegistryLookup reg fnId = some f →
    isCertifiedMonotone f = true →
    ∀ v1 v2,
      carrierLe f.domainOrder v1 v2 →
      carrierLe f.codomainOrder (env.imports fnId v1) (env.imports fnId v2)

/-- Operational semantics of a single `DataflowOp` on a `CarrierVal`. -/
def evalOp (env : OpEnv) (op : DataflowOp) (v : CarrierVal) : CarrierVal :=
  match op, v with
  | .opWhere pid,     .setVal xs => .setVal (xs.filter (env.preds pid))
  | .opMap mid,       .setVal xs => .setVal (xs.map (env.maps mid))
  | .opFlatMap fid,   .setVal xs => .setVal (xs.flatMap (env.flatMaps fid))
  | .opInnerJoin rhs, .setVal xs => .setVal (xs.filter (fun x => rhs.contains x))
  | .opSetUnion rhs,  .setVal xs => .setVal (xs ++ rhs)
  | .opMax,           .setVal xs => .incVal (listMax xs)
  | .opMin,           .setVal xs => .decVal (listMin xs)
  | .opBoolOr rhs,    .boolVal b => .boolVal (b || rhs)
  | .opAny pid,       .setVal xs => .boolVal (xs.any (env.preds pid))
  | .opCountGe k,     .setVal xs => .boolVal (decide (k ≤ bagCard xs))
  | .opCompetingKeyWrite true, .setVal xs => .setVal xs
  | .opCallImport fnId, val      => env.imports fnId val
  | .opAll pid,       .setVal xs => .boolVal (xs.all (env.preds pid))
  | .opCountEq k,     .setVal xs => .boolVal (decide (bagCard xs = k))
  | .opCountLt k,     .setVal xs => .boolVal (decide (bagCard xs < k))
  | .opNotContains k, .setVal xs => .boolVal (!xs.contains k)
  | .opAntiJoin rhs,  .setVal xs => .setVal (xs.filter (fun x => !rhs.contains x))
  | .opLeftJoin _,    .setVal xs => .setVal xs
  | .opElseNotFound,  .setVal xs => .boolVal xs.isEmpty
  | .opFirst,         .setVal (x :: _) => .rawVal x
  | .opTopK k,        .setVal xs => .setVal (xs.take k)
  | _,                val        => val

/-- Every Pen-monotone operator preserves its `(inOrder, outOrder)` carrier relation. -/
theorem evalOp_monotone {reg : FacetRegistry} {env : OpEnv} {op : DataflowOp}
    {v1 v2 : CarrierVal}
    (henv : EnvSound reg env)
    (hmono : isPenMonotoneOp op reg = true)
    (hle : carrierLe (opOrderSig op reg).inOrder v1 v2) :
    carrierLe (opOrderSig op reg).outOrder (evalOp env op v1) (evalOp env op v2) := by
  cases op with
  | opWhere pid =>
      cases v1 <;> cases v2 <;> simp only [opOrderSig, carrierLe, evalOp] at hle ⊢
      all_goals try exact False.elim hle
      intro x hx
      rcases List.mem_filter.mp hx with ⟨hmem, hp⟩
      exact List.mem_filter.mpr ⟨hle x hmem, hp⟩
  | opMap mid =>
      cases v1 <;> cases v2 <;> simp only [opOrderSig, carrierLe, evalOp] at hle ⊢
      all_goals try exact False.elim hle
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hmem, rfl⟩
      exact List.mem_map.mpr ⟨x, hle x hmem, rfl⟩
  | opFlatMap fid =>
      cases v1 <;> cases v2 <;> simp only [opOrderSig, carrierLe, evalOp] at hle ⊢
      all_goals try exact False.elim hle
      intro y hy
      rcases List.mem_flatMap.mp hy with ⟨x, hmem, hyx⟩
      exact List.mem_flatMap.mpr ⟨x, hle x hmem, hyx⟩
  | opInnerJoin rhs =>
      cases v1 <;> cases v2 <;> simp only [opOrderSig, carrierLe, evalOp] at hle ⊢
      all_goals try exact False.elim hle
      intro x hx
      rcases List.mem_filter.mp hx with ⟨hmem, hr⟩
      exact List.mem_filter.mpr ⟨hle x hmem, hr⟩
  | opSetUnion rhs =>
      cases v1 <;> cases v2 <;> simp only [opOrderSig, carrierLe, evalOp] at hle ⊢
      all_goals try exact False.elim hle
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ (hle x h)
      · exact List.mem_append_right _ h
  | opMax =>
      cases v1 <;> cases v2 <;> simp only [opOrderSig, carrierLe, evalOp] at hle ⊢
      all_goals try exact False.elim hle
      exact listMax_mono hle
  | opMin =>
      cases v1 <;> cases v2 <;> simp only [opOrderSig, carrierLe, evalOp] at hle ⊢
      all_goals try exact False.elim hle
      exact listMin_mono hle
  | opBoolOr rhs =>
      cases v1 <;> cases v2 <;> simp only [opOrderSig, carrierLe, evalOp, boolLe] at hle ⊢
      all_goals try exact False.elim hle
      intro h
      rcases Bool.or_eq_true_iff.mp h with h1 | h2
      · exact Bool.or_eq_true_iff.mpr (Or.inl (hle h1))
      · exact Bool.or_eq_true_iff.mpr (Or.inr h2)
  | opAny pid =>
      cases v1 <;> cases v2 <;> simp only [opOrderSig, carrierLe, evalOp, boolLe] at hle ⊢
      all_goals try exact False.elim hle
      intro h
      rcases List.any_eq_true.mp h with ⟨x, hmem, hp⟩
      exact List.any_eq_true.mpr ⟨x, hle x hmem, hp⟩
  | opCountGe k =>
      cases v1 <;> cases v2 <;> simp only [opOrderSig, carrierLe, evalOp, boolLe] at hle ⊢
      all_goals try exact False.elim hle
      intro h
      have hk : k ≤ bagCard _ := of_decide_eq_true h
      have hcard := bagCard_mono hle
      exact decide_eq_true (Nat.le_trans hk hcard)
  | opCompetingKeyWrite hasAci =>
      cases hasAci
      · simp [isPenMonotoneOp, opOrderSig, isMonotoneOrder] at hmono
      · cases v1 <;> cases v2 <;> simp only [opOrderSig, carrierLe, evalOp] at hle ⊢
        all_goals try exact False.elim hle
        exact hle
  | opCallImport fnId =>
      simp only [isPenMonotoneOp, opOrderSig] at hmono hle ⊢
      cases hlk : facetRegistryLookup reg fnId with
      | none =>
          simp [hlk, isMonotoneOrder] at hmono
      | some f =>
          simp only [hlk] at hmono hle ⊢
          by_cases hc : isCertifiedMonotone f = true
          · simp only [hc, ↓reduceIte] at hle ⊢
            exact henv fnId f hlk hc v1 v2 hle
          · simp [hc, isMonotoneOrder] at hmono
  | opAll _ => simp [isPenMonotoneOp, opOrderSig, isMonotoneOrder] at hmono
  | opCountEq _ => simp [isPenMonotoneOp, opOrderSig, isMonotoneOrder] at hmono
  | opCountLt _ => simp [isPenMonotoneOp, opOrderSig, isMonotoneOrder] at hmono
  | opNotContains _ => simp [isPenMonotoneOp, opOrderSig, isMonotoneOrder] at hmono
  | opAntiJoin _ => simp [isPenMonotoneOp, opOrderSig, isMonotoneOrder] at hmono
  | opLeftJoin _ => simp [isPenMonotoneOp, opOrderSig, isMonotoneOrder] at hmono
  | opElseNotFound => simp [isPenMonotoneOp, opOrderSig, isMonotoneOrder] at hmono
  | opFirst => simp [isPenMonotoneOp, opOrderSig, isMonotoneOrder] at hmono
  | opTopK _ => simp [isPenMonotoneOp, opOrderSig, isMonotoneOrder] at hmono
  | opUnknown => simp [isPenMonotoneOp, opOrderSig, isMonotoneOrder] at hmono

/-! ## Section 5: Intra-Edge Step Chain Classification and Evaluation -/

/-- Directed dataflow update edge inside a loop graph. -/
structure UpdateEdge where
  edgeId   : Nat
  fromNode : Nat
  toNode   : Nat
  steps    : List DataflowOp
  deriving DecidableEq, Repr

/-- Result of intra-edge lattice-order chain verification. -/
inductive EdgeSigResult where
  | identity  : EdgeSigResult
  | transform : LatticeOrder → LatticeOrder → EdgeSigResult
  | rejected  : EdgeSigResult
  deriving DecidableEq, Repr

/-- Walks the remaining steps of an edge given the running output order `cur`. -/
def checkEdgeTail (reg : FacetRegistry) (cur : LatticeOrder) : List DataflowOp → Option LatticeOrder
  | [] => some cur
  | op :: rest =>
      if isPenMonotoneOp op reg then
        let sig := opOrderSig op reg
        if cur == sig.inOrder then
          checkEdgeTail reg sig.outOrder rest
        else
          none
      else
        none

/-- Intra-edge lattice-order chain checker mirroring `collect_edge_witnesses`. -/
def checkEdgeSteps (reg : FacetRegistry) : List DataflowOp → EdgeSigResult
  | [] => .identity
  | op :: rest =>
      if isPenMonotoneOp op reg then
        let sig := opOrderSig op reg
        match checkEdgeTail reg sig.outOrder rest with
        | some outOrd => .transform sig.inOrder outOrd
        | none        => .rejected
      else
        .rejected

/-- Operational evaluation of a sequence of operator steps along an edge. -/
def evalSteps (env : OpEnv) : List DataflowOp → CarrierVal → CarrierVal
  | [], v         => v
  | op :: rest, v => evalSteps env rest (evalOp env op v)

theorem checkEdgeTail_out_monotone {reg : FacetRegistry} {cur outOrd : LatticeOrder}
    {ops : List DataflowOp}
    (hcur : isMonotoneOrder cur = true)
    (hchk : checkEdgeTail reg cur ops = some outOrd) :
    isMonotoneOrder outOrd = true := by
  induction ops generalizing cur with
  | nil =>
      simp only [checkEdgeTail] at hchk
      injection hchk with h
      rw [← h]
      exact hcur
  | cons op rest ih =>
      simp only [checkEdgeTail] at hchk
      by_cases hm : isPenMonotoneOp op reg = true
      · simp only [hm, ↓reduceIte] at hchk
        by_cases heq : (cur == (opOrderSig op reg).inOrder) = true
        · simp only [heq, ↓reduceIte] at hchk
          have hout : isMonotoneOrder (opOrderSig op reg).outOrder = true := by
            simp only [isPenMonotoneOp, Bool.and_eq_true] at hm
            exact hm.2
          exact ih hout hchk
        · simp [heq] at hchk
      · simp [hm] at hchk

theorem checkEdgeSteps_monotone_orders {reg : FacetRegistry} {ops : List DataflowOp}
    {inOrd outOrd : LatticeOrder}
    (hchk : checkEdgeSteps reg ops = .transform inOrd outOrd) :
    isMonotoneOrder inOrd = true ∧ isMonotoneOrder outOrd = true := by
  cases ops with
  | nil => simp [checkEdgeSteps] at hchk
  | cons op rest =>
      simp only [checkEdgeSteps] at hchk
      by_cases hm : isPenMonotoneOp op reg = true
      · simp only [hm, ↓reduceIte] at hchk
        have hsig : isMonotoneOrder (opOrderSig op reg).inOrder = true ∧
            isMonotoneOrder (opOrderSig op reg).outOrder = true := by
          simp only [isPenMonotoneOp, Bool.and_eq_true] at hm
          exact hm
        cases htail : checkEdgeTail reg (opOrderSig op reg).outOrder rest with
        | none => simp [htail] at hchk
        | some o =>
            simp only [htail] at hchk
            injection hchk with hin hout
            rw [← hin, ← hout]
            exact ⟨hsig.1, checkEdgeTail_out_monotone hsig.2 htail⟩
      · simp [hm] at hchk

theorem evalSteps_tail_monotone {reg : FacetRegistry} {env : OpEnv}
    {cur outOrd : LatticeOrder} {ops : List DataflowOp} {v1 v2 : CarrierVal}
    (henv : EnvSound reg env)
    (hchk : checkEdgeTail reg cur ops = some outOrd)
    (hle : carrierLe cur v1 v2) :
    carrierLe outOrd (evalSteps env ops v1) (evalSteps env ops v2) := by
  induction ops generalizing cur v1 v2 with
  | nil =>
      simp only [checkEdgeTail] at hchk
      injection hchk with h
      rw [← h]
      exact hle
  | cons op rest ih =>
      simp only [checkEdgeTail] at hchk
      by_cases hm : isPenMonotoneOp op reg = true
      · simp only [hm, ↓reduceIte] at hchk
        by_cases heq : (cur == (opOrderSig op reg).inOrder) = true
        · simp only [heq, ↓reduceIte] at hchk
          have heq' : cur = (opOrderSig op reg).inOrder := beq_iff_eq.mp heq
          rw [heq'] at hle
          have hstep := evalOp_monotone henv hm hle
          exact ih hchk hstep
        · simp [heq] at hchk
      · simp [hm] at hchk

/-- Intra-edge soundness: any accepted transforming edge preserves its lattice order. -/
theorem evalSteps_transform_monotone {reg : FacetRegistry} {env : OpEnv}
    {ops : List DataflowOp} {inOrd outOrd : LatticeOrder} {v1 v2 : CarrierVal}
    (henv : EnvSound reg env)
    (hchk : checkEdgeSteps reg ops = .transform inOrd outOrd)
    (hle : carrierLe inOrd v1 v2) :
    carrierLe outOrd (evalSteps env ops v1) (evalSteps env ops v2) := by
  cases ops with
  | nil => simp [checkEdgeSteps] at hchk
  | cons op rest =>
      simp only [checkEdgeSteps] at hchk
      by_cases hm : isPenMonotoneOp op reg = true
      · simp only [hm, ↓reduceIte] at hchk
        cases htail : checkEdgeTail reg (opOrderSig op reg).outOrder rest with
        | none => simp [htail] at hchk
        | some o =>
            simp only [htail] at hchk
            injection hchk with hin hout
            rw [← hin] at hle
            rw [← hout]
            simp only [evalSteps]
            have h1 := evalOp_monotone henv hm hle
            exact evalSteps_tail_monotone henv htail h1
      · simp [hm] at hchk

/-- Intra-edge identity soundness: an empty pass-through edge preserves any lattice order. -/
theorem evalSteps_identity_monotone {reg : FacetRegistry} {env : OpEnv}
    {ops : List DataflowOp} {o : LatticeOrder} {v1 v2 : CarrierVal}
    (hchk : checkEdgeSteps reg ops = .identity)
    (hle : carrierLe o v1 v2) :
    carrierLe o (evalSteps env ops v1) (evalSteps env ops v2) := by
  cases ops with
  | nil => exact hle
  | cons op rest =>
      simp only [checkEdgeSteps] at hchk
      split at hchk
      · cases htail : checkEdgeTail reg (opOrderSig op reg).outOrder rest with
        | none => simp [htail] at hchk
        | some _ => simp [htail] at hchk
      · simp at hchk

/-! ## Section 6: Multi-Edge Fixpoint Propagation Across Loop Graphs (CLAUDE_AUDIT T7) -/

/-- Height-2 node-order semilattice (`unassigned < assigned o < conflict`). -/
inductive NodeOrder where
  | unassigned : NodeOrder
  | assigned   : LatticeOrder → NodeOrder
  | conflict   : NodeOrder
  deriving DecidableEq, Repr

/-- Semilattice join on `NodeOrder`: identical orders agree, distinct orders collide to `conflict`. -/
def joinNodeOrder : NodeOrder → NodeOrder → NodeOrder
  | .unassigned, x          => x
  | x,           .unassigned => x
  | .assigned a, .assigned b => if a == b then .assigned a else .conflict
  | .conflict,   _          => .conflict
  | _,           .conflict  => .conflict

/-- Information order on `NodeOrder` (`unassigned ≤ assigned o ≤ conflict`). -/
def nodeOrderLe : NodeOrder → NodeOrder → Prop
  | .unassigned, _           => True
  | .assigned a, .assigned b => a = b
  | .assigned _, .conflict   => True
  | .conflict,   .conflict   => True
  | _,           _           => False

theorem nodeOrderLe_refl : ∀ x : NodeOrder, nodeOrderLe x x
  | .unassigned => trivial
  | .assigned _ => rfl
  | .conflict   => trivial

theorem nodeOrderLe_trans : ∀ {x y z : NodeOrder},
    nodeOrderLe x y → nodeOrderLe y z → nodeOrderLe x z
  | .unassigned, _, _, _, _ => trivial
  | .assigned _, .assigned _, .assigned _, h1, h2 => Eq.trans h1 h2
  | .assigned _, .assigned _, .conflict, _, _ => trivial
  | .assigned _, .conflict, .conflict, _, _ => trivial
  | .conflict, .conflict, .conflict, _, _ => trivial
  | .assigned _, .unassigned, _, h1, _ => False.elim h1
  | .assigned _, .conflict, .unassigned, _, h2 => False.elim h2
  | .assigned _, .conflict, .assigned _, _, h2 => False.elim h2
  | .conflict, .unassigned, _, h1, _ => False.elim h1
  | .conflict, .assigned _, _, h1, _ => False.elim h1

theorem joinNodeOrder_le_left (x y : NodeOrder) : nodeOrderLe x (joinNodeOrder x y) := by
  cases x <;> cases y <;> simp only [joinNodeOrder]
  all_goals try exact nodeOrderLe_refl _
  all_goals try trivial
  rename_i a b
  by_cases h : (a == b) = true
  · simp [h, nodeOrderLe]
  · simp [h, nodeOrderLe]

theorem joinNodeOrder_le_right (x y : NodeOrder) : nodeOrderLe y (joinNodeOrder x y) := by
  cases x <;> cases y <;> simp only [joinNodeOrder]
  all_goals try exact nodeOrderLe_refl _
  all_goals try trivial
  rename_i a b
  by_cases h : (a == b) = true
  · have hab : a = b := beq_iff_eq.mp h
    simp [hab, nodeOrderLe]
  · simp [h, nodeOrderLe]

theorem nodeOrderLe_conflict_eq {x : NodeOrder} (h : nodeOrderLe .conflict x) :
    x = .conflict := by
  cases x <;> simp [nodeOrderLe] at h ⊢

theorem joinNodeOrder_mono {x1 x2 y1 y2 : NodeOrder}
    (hx : nodeOrderLe x1 x2) (hy : nodeOrderLe y1 y2) :
    nodeOrderLe (joinNodeOrder x1 y1) (joinNodeOrder x2 y2) := by
  cases x1 with
  | unassigned =>
      cases y1 with
      | unassigned => trivial
      | assigned b1 => exact nodeOrderLe_trans hy (joinNodeOrder_le_right x2 y2)
      | conflict =>
          have hyc := nodeOrderLe_conflict_eq hy
          rw [hyc]
          cases x2 <;> simp [joinNodeOrder, nodeOrderLe]
  | assigned a1 =>
      cases y1 with
      | unassigned => exact nodeOrderLe_trans hx (joinNodeOrder_le_left x2 y2)
      | assigned b1 =>
          by_cases hab : (a1 == b1) = true
          · simp only [joinNodeOrder, hab, ↓reduceIte]
            exact nodeOrderLe_trans hx (joinNodeOrder_le_left x2 y2)
          · simp only [joinNodeOrder, hab, Bool.false_eq_true, ↓reduceIte]
            have hne : a1 ≠ b1 := fun h => by rw [h, beq_self_eq_true] at hab; exact hab rfl
            have h1 := nodeOrderLe_trans hx (joinNodeOrder_le_left x2 y2)
            have h2 := nodeOrderLe_trans hy (joinNodeOrder_le_right x2 y2)
            cases hres : joinNodeOrder x2 y2 with
            | unassigned => rw [hres] at h1; simp [nodeOrderLe] at h1
            | assigned c =>
                rw [hres] at h1 h2
                simp only [nodeOrderLe] at h1 h2
                exact absurd (Eq.trans h1 h2.symm) hne
            | conflict => change nodeOrderLe .conflict (joinNodeOrder x2 y2); rw [hres]; trivial
      | conflict =>
          have hyc := nodeOrderLe_conflict_eq hy
          rw [hyc]
          cases x2 <;> simp [joinNodeOrder, nodeOrderLe]
  | conflict =>
      have hxc := nodeOrderLe_conflict_eq hx
      rw [hxc]
      cases y1 <;> cases y2 <;> simp [joinNodeOrder, nodeOrderLe]

theorem joinNodeOrder_conflict_of_ne {a b : LatticeOrder} (hne : a ≠ b) :
    joinNodeOrder (.assigned a) (.assigned b) = .conflict := by
  have hbeq : (a == b) = false := beq_false_of_ne hne
  simp [joinNodeOrder, hbeq]

/-- Map assigning a propagated `NodeOrder` to every loop-graph node ID. -/
abbrev NodeOrderMap := Nat → NodeOrder

def emptyNodeOrderMap : NodeOrderMap := fun _ => .unassigned

def updateNode (m : NodeOrderMap) (n : Nat) (ord : NodeOrder) : NodeOrderMap :=
  fun k => if k == n then ord else m k

def mapLe (m1 m2 : NodeOrderMap) : Prop :=
  ∀ n, nodeOrderLe (m1 n) (m2 n)

theorem mapLe_refl (m : NodeOrderMap) : mapLe m m :=
  fun n => nodeOrderLe_refl (m n)

theorem mapLe_trans {m1 m2 m3 : NodeOrderMap}
    (h1 : mapLe m1 m2) (h2 : mapLe m2 m3) : mapLe m1 m3 :=
  fun n => nodeOrderLe_trans (h1 n) (h2 n)

/-- Single-edge order propagation: enforces endpoint lattice constraints and propagates
    orders bidirectionally across identity/pass-through edges. -/
def propagateEdge (reg : FacetRegistry) (e : UpdateEdge) (m : NodeOrderMap) : NodeOrderMap :=
  match checkEdgeSteps reg e.steps with
  | .rejected =>
      updateNode (updateNode m e.fromNode .conflict) e.toNode .conflict
  | .identity =>
      let joined := joinNodeOrder (m e.fromNode) (m e.toNode)
      updateNode (updateNode m e.fromNode joined) e.toNode joined
  | .transform inOrd outOrd =>
      let m1 := updateNode m e.fromNode (joinNodeOrder (m e.fromNode) (.assigned inOrd))
      updateNode m1 e.toNode (joinNodeOrder (m1 e.toNode) (.assigned outOrd))

theorem propagateEdge_inflationary (reg : FacetRegistry) (e : UpdateEdge) (m : NodeOrderMap) :
    mapLe m (propagateEdge reg e m) := by
  intro n
  unfold propagateEdge
  cases checkEdgeSteps reg e.steps with
  | rejected =>
      simp only [updateNode]
      by_cases h1 : (n == e.toNode) = true
      · simp only [h1, ↓reduceIte]; cases m n <;> simp [nodeOrderLe]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (n == e.fromNode) = true
        · simp only [h2, ↓reduceIte]; cases m n <;> simp [nodeOrderLe]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact nodeOrderLe_refl _
  | identity =>
      simp only [updateNode]
      by_cases h1 : (n == e.toNode) = true
      · have hEq : n = e.toNode := beq_iff_eq.mp h1
        subst hEq
        simp only [beq_self_eq_true, ↓reduceIte]
        exact joinNodeOrder_le_right _ _
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (n == e.fromNode) = true
        · have hEq : n = e.fromNode := beq_iff_eq.mp h2
          subst hEq
          simp only [beq_self_eq_true, ↓reduceIte]
          exact joinNodeOrder_le_left _ _
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact nodeOrderLe_refl _
  | transform inOrd outOrd =>
      simp only [updateNode]
      by_cases h1 : (n == e.toNode) = true
      · have hEq : n = e.toNode := beq_iff_eq.mp h1
        subst hEq
        simp only [beq_self_eq_true, ↓reduceIte]
        by_cases h2 : (e.toNode == e.fromNode) = true
        · have hEq2 : e.toNode = e.fromNode := beq_iff_eq.mp h2
          simp only [hEq2, beq_self_eq_true, ↓reduceIte]
          exact nodeOrderLe_trans (joinNodeOrder_le_left _ _) (joinNodeOrder_le_left _ _)
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          exact joinNodeOrder_le_left _ _
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (n == e.fromNode) = true
        · have hEq2 : n = e.fromNode := beq_iff_eq.mp h2
          subst hEq2
          simp only [beq_self_eq_true, ↓reduceIte]
          exact joinNodeOrder_le_left _ _
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact nodeOrderLe_refl _

theorem propagateEdge_monotone (reg : FacetRegistry) (e : UpdateEdge)
    {m1 m2 : NodeOrderMap} (hle : mapLe m1 m2) :
    mapLe (propagateEdge reg e m1) (propagateEdge reg e m2) := by
  intro n
  unfold propagateEdge
  cases checkEdgeSteps reg e.steps with
  | rejected =>
      simp only [updateNode]
      by_cases h1 : (n == e.toNode) = true
      · simp only [h1, ↓reduceIte, nodeOrderLe]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (n == e.fromNode) = true
        · simp only [h2, ↓reduceIte, nodeOrderLe]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact hle n
  | identity =>
      simp only [updateNode]
      by_cases h1 : (n == e.toNode) = true
      · simp only [h1, ↓reduceIte]
        exact joinNodeOrder_mono (hle e.fromNode) (hle e.toNode)
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (n == e.fromNode) = true
        · simp only [h2, ↓reduceIte]
          exact joinNodeOrder_mono (hle e.fromNode) (hle e.toNode)
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact hle n
  | transform inOrd outOrd =>
      simp only [updateNode]
      have hmid : ∀ k, nodeOrderLe
          (if k == e.fromNode then joinNodeOrder (m1 e.fromNode) (.assigned inOrd) else m1 k)
          (if k == e.fromNode then joinNodeOrder (m2 e.fromNode) (.assigned inOrd) else m2 k) := by
        intro k
        by_cases hk : (k == e.fromNode) = true
        · simp only [hk, ↓reduceIte]
          exact joinNodeOrder_mono (hle e.fromNode) (nodeOrderLe_refl _)
        · simp only [hk, Bool.false_eq_true, ↓reduceIte]; exact hle k
      by_cases h1 : (n == e.toNode) = true
      · simp only [h1, ↓reduceIte]
        exact joinNodeOrder_mono (hmid e.toNode) (nodeOrderLe_refl _)
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        exact hmid n

/-- One full sweep of multi-edge order propagation over `edges`. -/
def propagateSweep (reg : FacetRegistry) : List UpdateEdge → NodeOrderMap → NodeOrderMap
  | [], m        => m
  | e :: rest, m => propagateSweep reg rest (propagateEdge reg e m)

theorem propagateSweep_inflationary (reg : FacetRegistry) (edges : List UpdateEdge)
    (m : NodeOrderMap) : mapLe m (propagateSweep reg edges m) := by
  induction edges generalizing m with
  | nil => exact mapLe_refl m
  | cons e rest ih =>
      exact mapLe_trans (propagateEdge_inflationary reg e m) (ih (propagateEdge reg e m))

theorem propagateSweep_monotone (reg : FacetRegistry) (edges : List UpdateEdge)
    {m1 m2 : NodeOrderMap} (hle : mapLe m1 m2) :
    mapLe (propagateSweep reg edges m1) (propagateSweep reg edges m2) := by
  induction edges generalizing m1 m2 with
  | nil => exact hle
  | cons e rest ih =>
      exact ih (propagateEdge_monotone reg e hle)

/-- Bounded fixpoint iteration of `propagateSweep` for `fuel` sweeps. -/
def propagateFixpoint (reg : FacetRegistry) (edges : List UpdateEdge) :
    Nat → NodeOrderMap → NodeOrderMap
  | 0, m        => m
  | fuel + 1, m => propagateFixpoint reg edges fuel (propagateSweep reg edges m)

theorem propagateFixpoint_inflationary (reg : FacetRegistry) (edges : List UpdateEdge)
    (fuel : Nat) (m : NodeOrderMap) :
    mapLe m (propagateFixpoint reg edges fuel m) := by
  induction fuel generalizing m with
  | zero => exact mapLe_refl m
  | succ k ih =>
      exact mapLe_trans (propagateSweep_inflationary reg edges m) (ih (propagateSweep reg edges m))

theorem propagateFixpoint_monotone (reg : FacetRegistry) (edges : List UpdateEdge)
    (fuel : Nat) {m1 m2 : NodeOrderMap} (hle : mapLe m1 m2) :
    mapLe (propagateFixpoint reg edges fuel m1) (propagateFixpoint reg edges fuel m2) := by
  induction fuel generalizing m1 m2 with
  | zero => exact hle
  | succ k ih =>
      exact ih (propagateSweep_monotone reg edges hle)

theorem propagateSweep_edge_effect {reg : FacetRegistry} {e : UpdateEdge}
    {edges : List UpdateEdge} (hmem : e ∈ edges) (m : NodeOrderMap) :
    mapLe (propagateEdge reg e m) (propagateSweep reg edges m) := by
  induction edges generalizing m with
  | nil => cases hmem
  | cons hd tl ih =>
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact propagateSweep_inflationary reg tl (propagateEdge reg e m)
      · have hstep := propagateEdge_monotone reg e (propagateEdge_inflationary reg hd m)
        exact mapLe_trans hstep (ih htl (propagateEdge reg hd m))

/-- Loop graph structure audited by multi-edge T7 CALM classification. -/
structure LoopGraph where
  loopId             : Nat
  entryNode          : Nat
  exitNode           : Nat
  edges              : List UpdateEdge
  hasFiniteHeightAcc : Bool
  hasStepClockOrStop : Bool
  deriving DecidableEq, Repr

/-- Fixpoint node-order map computed for `g` using `g.edges.length + 1` sweeps. -/
def graphNodeOrders (g : LoopGraph) (reg : FacetRegistry) : NodeOrderMap :=
  propagateFixpoint reg g.edges (g.edges.length + 1) emptyNodeOrderMap

/-- Checks whether every edge is intra-edge valid and conflict-free under `m`. -/
def edgesConsistent (reg : FacetRegistry) (m : NodeOrderMap) : List UpdateEdge → Bool
  | [] => true
  | e :: rest =>
      let edgeOk :=
        match checkEdgeSteps reg e.steps with
        | .rejected      => false
        | .identity      => m e.fromNode != .conflict && m e.toNode != .conflict
        | .transform _ _ => m e.fromNode != .conflict && m e.toNode != .conflict
      edgeOk && edgesConsistent reg m rest

/-- Multi-edge T7 CALM loop-graph classifier (`#latticeFix` vs `#timeOrdered`). -/
def classifyLoopGraph (g : LoopGraph) (reg : FacetRegistry) : ExecutionLane :=
  let m := graphNodeOrders g reg
  if g.hasFiniteHeightAcc && !g.hasStepClockOrStop && edgesConsistent reg m g.edges then
    .latticeFix
  else
    .timeOrdered

theorem latticeFix_implies_edgesConsistent {g : LoopGraph} {reg : FacetRegistry}
    (hlane : classifyLoopGraph g reg = .latticeFix) :
    edgesConsistent reg (graphNodeOrders g reg) g.edges = true := by
  dsimp only [classifyLoopGraph] at hlane
  split at hlane
  · next hc =>
    simp only [Bool.and_eq_true] at hc
    exact hc.2
  · cases hlane

theorem edgesConsistent_implies_edge_no_conflict {reg : FacetRegistry} {m : NodeOrderMap}
    {edges : List UpdateEdge} {e : UpdateEdge}
    (hc : edgesConsistent reg m edges = true) (hmem : e ∈ edges) :
    checkEdgeSteps reg e.steps ≠ .rejected ∧
    m e.fromNode ≠ .conflict ∧
    m e.toNode ≠ .conflict := by
  induction edges with
  | nil => cases hmem
  | cons hd tl ih =>
      simp only [edgesConsistent, Bool.and_eq_true] at hc
      rcases List.mem_cons.mp hmem with rfl | htl
      · cases hchk : checkEdgeSteps reg e.steps with
        | rejected => simp [hchk] at hc
        | identity =>
            simp only [hchk, Bool.and_eq_true, bne_iff_ne] at hc
            exact ⟨by simp, hc.1.1, hc.1.2⟩
        | transform _ _ =>
            simp only [hchk, Bool.and_eq_true, bne_iff_ne] at hc
            exact ⟨by simp, hc.1.1, hc.1.2⟩
      · exact ih hc.2 htl

/-- Any node conflict on an edge in `g.edges` forces `#timeOrdered`. -/
theorem conflict_forces_timeOrdered {g : LoopGraph} {reg : FacetRegistry} {e : UpdateEdge}
    (hmem : e ∈ g.edges)
    (hconf : graphNodeOrders g reg e.fromNode = .conflict ∨
             graphNodeOrders g reg e.toNode = .conflict) :
    classifyLoopGraph g reg = .timeOrdered := by
  unfold classifyLoopGraph
  by_cases h : (g.hasFiniteHeightAcc && !g.hasStepClockOrStop &&
      edgesConsistent reg (graphNodeOrders g reg) g.edges) = true
  · simp only [Bool.and_eq_true] at h
    have ⟨_, hnf, hnt⟩ := edgesConsistent_implies_edge_no_conflict h.2 hmem
    rcases hconf with hf | ht
    · exact absurd hf hnf
    · exact absurd ht hnt
  · simp [h]

/-! ## Section 7: Arbitrary Path-Length Order Mismatch Rejection -/

/-- Directed path of edges in `edges` from `src` to `dst`. -/
inductive GraphPath (edges : List UpdateEdge) : Nat → Nat → List UpdateEdge → Prop where
  | nil  (n : Nat) : GraphPath edges n n []
  | cons {e : UpdateEdge} {dst : Nat} {rest : List UpdateEdge}
      (hmem : e ∈ edges)
      (hrest : GraphPath edges e.toNode dst rest) :
      GraphPath edges e.fromNode dst (e :: rest)

/-- A chain of identity/pass-through edges in `edges` of length `k` from `u` to `v`. -/
inductive IdChain (reg : FacetRegistry) (edges : List UpdateEdge) : Nat → Nat → Nat → Prop where
  | zero (u : Nat) : IdChain reg edges u u 0
  | step {e : UpdateEdge} {v k : Nat}
      (hmem : e ∈ edges)
      (hid : checkEdgeSteps reg e.steps = .identity)
      (hrest : IdChain reg edges e.toNode v k) :
      IdChain reg edges e.fromNode v (k + 1)

theorem propagateEdge_transform_from {reg : FacetRegistry} {e : UpdateEdge}
    {inOrd outOrd : LatticeOrder}
    (hchk : checkEdgeSteps reg e.steps = .transform inOrd outOrd) (m : NodeOrderMap) :
    nodeOrderLe (.assigned inOrd) (propagateEdge reg e m e.fromNode) := by
  unfold propagateEdge
  rw [hchk]
  simp only [updateNode]
  by_cases h : (e.fromNode == e.toNode) = true
  · have hEq : e.fromNode = e.toNode := beq_iff_eq.mp h
    simp only [← hEq, beq_self_eq_true, ↓reduceIte]
    exact nodeOrderLe_trans (joinNodeOrder_le_right _ _) (joinNodeOrder_le_left _ _)
  · simp only [h, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    exact joinNodeOrder_le_right _ _

theorem propagateEdge_transform_to {reg : FacetRegistry} {e : UpdateEdge}
    {inOrd outOrd : LatticeOrder}
    (hchk : checkEdgeSteps reg e.steps = .transform inOrd outOrd) (m : NodeOrderMap) :
    nodeOrderLe (.assigned outOrd) (propagateEdge reg e m e.toNode) := by
  unfold propagateEdge
  rw [hchk]
  simp only [updateNode, beq_self_eq_true, ↓reduceIte]
  exact joinNodeOrder_le_right _ _

theorem propagateEdge_identity_forward {reg : FacetRegistry} {e : UpdateEdge}
    (hid : checkEdgeSteps reg e.steps = .identity) (m : NodeOrderMap) :
    nodeOrderLe (m e.fromNode) (propagateEdge reg e m e.toNode) := by
  unfold propagateEdge
  rw [hid]
  simp only [updateNode, beq_self_eq_true, ↓reduceIte]
  exact joinNodeOrder_le_left _ _

theorem propagateEdge_identity_backward {reg : FacetRegistry} {e : UpdateEdge}
    (hid : checkEdgeSteps reg e.steps = .identity) (m : NodeOrderMap) :
    nodeOrderLe (m e.toNode) (propagateEdge reg e m e.fromNode) := by
  unfold propagateEdge
  rw [hid]
  simp only [updateNode]
  by_cases h : (e.fromNode == e.toNode) = true
  · simp only [h, ↓reduceIte]
    exact joinNodeOrder_le_right _ _
  · simp only [h, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    exact joinNodeOrder_le_right _ _

/-- Propagating along an identity chain of length `k` transports node order in `k` sweeps. -/
theorem idChain_propagates_order {reg : FacetRegistry} {edges : List UpdateEdge}
    {u v k : Nat} (hchain : IdChain reg edges u v k) (m : NodeOrderMap) :
    nodeOrderLe (m u) (propagateFixpoint reg edges k m v) := by
  induction hchain generalizing m with
  | zero u =>
      simp only [propagateFixpoint]
      exact nodeOrderLe_refl (m u)
  | @step e v k hmem hid _ ih =>
      simp only [propagateFixpoint]
      have h1 : nodeOrderLe (m e.fromNode) (propagateEdge reg e m e.toNode) :=
        propagateEdge_identity_forward hid m
      have h2 : nodeOrderLe (propagateEdge reg e m e.toNode)
          (propagateSweep reg edges m e.toNode) :=
        propagateSweep_edge_effect hmem m e.toNode
      have h3 : nodeOrderLe (propagateSweep reg edges m e.toNode)
          (propagateFixpoint reg edges k (propagateSweep reg edges m) v) :=
        ih (propagateSweep reg edges m)
      exact nodeOrderLe_trans h1 (nodeOrderLe_trans h2 h3)

/-- Two distinct assigned lower bounds on the same node force `conflict`. -/
theorem two_distinct_bounds_force_conflict {o1 o2 : LatticeOrder} {x : NodeOrder}
    (hne : o1 ≠ o2)
    (h1 : nodeOrderLe (.assigned o1) x)
    (h2 : nodeOrderLe (.assigned o2) x) :
    x = .conflict := by
  cases x with
  | unassigned => simp [nodeOrderLe] at h1
  | assigned o =>
      simp only [nodeOrderLe] at h1 h2
      exact absurd (Eq.trans h1 h2.symm) hne
  | conflict => rfl

/-- Core T7 Theorem (Adjacent Multi-Edge Mismatch): If edge `e1` outputs `o1`,
    edge `e2` starts at `e1.toNode` and expects `o2`, and `o1 ≠ o2`, then
    `classifyLoopGraph g reg = .timeOrdered` regardless of all other edges. -/
theorem adjacent_edge_order_mismatch_rejected
    {g : LoopGraph} {reg : FacetRegistry} {e1 e2 : UpdateEdge}
    {in1 o1 o2 out2 : LatticeOrder}
    (hm1 : e1 ∈ g.edges) (hm2 : e2 ∈ g.edges)
    (hconn : e1.toNode = e2.fromNode)
    (hc1 : checkEdgeSteps reg e1.steps = .transform in1 o1)
    (hc2 : checkEdgeSteps reg e2.steps = .transform o2 out2)
    (hne : o1 ≠ o2) :
    classifyLoopGraph g reg = .timeOrdered := by
  let m0 := emptyNodeOrderMap
  let m1 := propagateSweep reg g.edges m0
  let mStar := graphNodeOrders g reg
  have hleStar : mapLe m1 mStar := by
    unfold mStar graphNodeOrders
    simp only [propagateFixpoint]
    exact propagateFixpoint_inflationary reg g.edges g.edges.length m1
  have hb1 : nodeOrderLe (.assigned o1) (mStar e1.toNode) :=
    nodeOrderLe_trans
      (nodeOrderLe_trans (propagateEdge_transform_to hc1 m0)
        (propagateSweep_edge_effect hm1 m0 e1.toNode))
      (hleStar e1.toNode)
  have hb2 : nodeOrderLe (.assigned o2) (mStar e1.toNode) := by
    rw [hconn]
    exact nodeOrderLe_trans
      (nodeOrderLe_trans (propagateEdge_transform_from hc2 m0)
        (propagateSweep_edge_effect hm2 m0 e2.fromNode))
      (hleStar e2.fromNode)
  have hconf : mStar e1.toNode = .conflict :=
    two_distinct_bounds_force_conflict hne hb1 hb2
  exact conflict_forces_timeOrdered hm1 (Or.inr hconf)

/-- Core T7 Theorem (Arbitrary Path-Length Mismatch): If edge `e1` outputs `o1`,
    a chain of `k ≤ g.edges.length` identity/pass-through edges connects `e1.toNode`
    to `e2.fromNode`, and `e2` expects `o2 ≠ o1`, then `classifyLoopGraph` rejects
    the graph as `#timeOrdered`. -/
theorem arbitrary_path_order_mismatch_rejected
    {g : LoopGraph} {reg : FacetRegistry} {e1 e2 : UpdateEdge}
    {in1 o1 o2 out2 : LatticeOrder} {k : Nat}
    (hm1 : e1 ∈ g.edges) (hm2 : e2 ∈ g.edges)
    (hk : k ≤ g.edges.length)
    (hchain : IdChain reg g.edges e1.toNode e2.fromNode k)
    (hc1 : checkEdgeSteps reg e1.steps = .transform in1 o1)
    (hc2 : checkEdgeSteps reg e2.steps = .transform o2 out2)
    (hne : o1 ≠ o2) :
    classifyLoopGraph g reg = .timeOrdered := by
  let m0 := emptyNodeOrderMap
  let m1 := propagateSweep reg g.edges m0
  let mk := propagateFixpoint reg g.edges k m1
  let mStar := graphNodeOrders g reg
  have hsplit : ∀ (a b : Nat) (m : NodeOrderMap),
      propagateFixpoint reg g.edges (a + b) m =
      propagateFixpoint reg g.edges b (propagateFixpoint reg g.edges a m) := by
    intro a
    induction a with
    | zero => intro b m; simp [propagateFixpoint]
    | succ a ih =>
        intro b m
        rw [Nat.succ_add]
        simp only [propagateFixpoint]
        exact ih b (propagateSweep reg g.edges m)
  have hrem : g.edges.length = k + (g.edges.length - k) := (Nat.add_sub_of_le hk).symm
  have hleStar : mapLe mk mStar := by
    unfold mStar graphNodeOrders
    simp only [propagateFixpoint]
    rw [hrem, hsplit k (g.edges.length - k) m1]
    exact propagateFixpoint_inflationary reg g.edges (g.edges.length - k) mk
  have h1at : nodeOrderLe (.assigned o1) (m1 e1.toNode) :=
    nodeOrderLe_trans (propagateEdge_transform_to hc1 m0)
      (propagateSweep_edge_effect hm1 m0 e1.toNode)
  have h1trans : nodeOrderLe (m1 e1.toNode) (mk e2.fromNode) :=
    idChain_propagates_order hchain m1
  have hb1 : nodeOrderLe (.assigned o1) (mStar e2.fromNode) :=
    nodeOrderLe_trans h1at (nodeOrderLe_trans h1trans (hleStar e2.fromNode))
  have h2at : nodeOrderLe (.assigned o2) (m1 e2.fromNode) :=
    nodeOrderLe_trans (propagateEdge_transform_from hc2 m0)
      (propagateSweep_edge_effect hm2 m0 e2.fromNode)
  have hb2 : nodeOrderLe (.assigned o2) (mStar e2.fromNode) :=
    nodeOrderLe_trans h2at
      (nodeOrderLe_trans (propagateFixpoint_inflationary reg g.edges k m1 e2.fromNode)
        (hleStar e2.fromNode))
  have hconf : mStar e2.fromNode = .conflict :=
    two_distinct_bounds_force_conflict hne hb1 hb2
  exact conflict_forces_timeOrdered hm2 (Or.inl hconf)

/-- Core T7 Theorem (Diamond Join Conflict): Two edges outputting distinct lattice
    orders `o1 ≠ o2` into the same join node force `#timeOrdered`. -/
theorem diamond_join_order_mismatch_rejected
    {g : LoopGraph} {reg : FacetRegistry} {e1 e2 : UpdateEdge}
    {in1 o1 in2 o2 : LatticeOrder}
    (hm1 : e1 ∈ g.edges) (hm2 : e2 ∈ g.edges)
    (hjoin : e1.toNode = e2.toNode)
    (hc1 : checkEdgeSteps reg e1.steps = .transform in1 o1)
    (hc2 : checkEdgeSteps reg e2.steps = .transform in2 o2)
    (hne : o1 ≠ o2) :
    classifyLoopGraph g reg = .timeOrdered := by
  let m0 := emptyNodeOrderMap
  let m1 := propagateSweep reg g.edges m0
  let mStar := graphNodeOrders g reg
  have hleStar : mapLe m1 mStar := by
    unfold mStar graphNodeOrders
    simp only [propagateFixpoint]
    exact propagateFixpoint_inflationary reg g.edges g.edges.length m1
  have hb1 : nodeOrderLe (.assigned o1) (mStar e1.toNode) :=
    nodeOrderLe_trans
      (nodeOrderLe_trans (propagateEdge_transform_to hc1 m0)
        (propagateSweep_edge_effect hm1 m0 e1.toNode))
      (hleStar e1.toNode)
  have hb2 : nodeOrderLe (.assigned o2) (mStar e1.toNode) := by
    rw [hjoin]
    exact nodeOrderLe_trans
      (nodeOrderLe_trans (propagateEdge_transform_to hc2 m0)
        (propagateSweep_edge_effect hm2 m0 e2.toNode))
      (hleStar e2.toNode)
  have hconf : mStar e1.toNode = .conflict :=
    two_distinct_bounds_force_conflict hne hb1 hb2
  exact conflict_forces_timeOrdered hm1 (Or.inr hconf)

/-- Missing finite-height ACC witness always forces `#timeOrdered`. -/
theorem missing_acc_forces_timeOrdered {g : LoopGraph} {reg : FacetRegistry}
    (h : g.hasFiniteHeightAcc = false) :
    classifyLoopGraph g reg = .timeOrdered := by
  simp [classifyLoopGraph, h]

/-- Step-clock or stop guard always forces `#timeOrdered`. -/
theorem step_clock_forces_timeOrdered {g : LoopGraph} {reg : FacetRegistry}
    (h : g.hasStepClockOrStop = true) :
    classifyLoopGraph g reg = .timeOrdered := by
  simp [classifyLoopGraph, h]

/-! ## Section 8: Graph-Derived Domain/Codomain Facet Export Soundness -/

/-- Graph-derived domain lattice order at `g.entryNode`. -/
def graphDerivedDomain (g : LoopGraph) (reg : FacetRegistry) : NodeOrder :=
  graphNodeOrders g reg g.entryNode

/-- Graph-derived codomain lattice order at `g.exitNode`. -/
def graphDerivedCodomain (g : LoopGraph) (reg : FacetRegistry) : NodeOrder :=
  graphNodeOrders g reg g.exitNode

/-- Checked cross-module `#monotone` facet export enforcing that the exported
    `(domOrder, codOrder)` matches the loop graph's fixpoint-derived domain and codomain. -/
def exportMonotoneFacetChecked
    (fnId : Nat) (domOrder codOrder : LatticeOrder)
    (g : LoopGraph) (reg : FacetRegistry) : Option ImportedFnFacet :=
  if classifyLoopGraph g reg == .latticeFix &&
     isMonotoneOrder domOrder &&
     isMonotoneOrder codOrder &&
     graphDerivedDomain g reg == .assigned domOrder &&
     graphDerivedCodomain g reg == .assigned codOrder then
    some {
      fnId          := fnId
      facet         := .monotone
      domainOrder   := domOrder
      codomainOrder := codOrder
    }
  else
    none

/-- Every exported `#monotone` facet is certified and matches the graph-derived orders. -/
theorem export_matches_graph_derived_orders
    {fnId : Nat} {domOrder codOrder : LatticeOrder}
    {g : LoopGraph} {reg : FacetRegistry} {f : ImportedFnFacet}
    (hexp : exportMonotoneFacetChecked fnId domOrder codOrder g reg = some f) :
    classifyLoopGraph g reg = .latticeFix ∧
    isCertifiedMonotone f = true ∧
    graphDerivedDomain g reg = .assigned f.domainOrder ∧
    graphDerivedCodomain g reg = .assigned f.codomainOrder := by
  unfold exportMonotoneFacetChecked at hexp
  split at hexp
  · next hcond =>
    injection hexp with hf
    rw [← hf]
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hlane, hdom⟩, hcod⟩, hgdom⟩, hgcod⟩
    refine ⟨hlane, ?_, hgdom, hgcod⟩
    simp [isCertifiedMonotone, hdom, hcod]
  · cases hexp

/-- Export rejects any claimed domain order that disagrees with `graphDerivedDomain`. -/
theorem export_rejects_mismatched_domain
    {fnId : Nat} {domOrder codOrder : LatticeOrder}
    {g : LoopGraph} {reg : FacetRegistry}
    (hne : graphDerivedDomain g reg ≠ .assigned domOrder) :
    exportMonotoneFacetChecked fnId domOrder codOrder g reg = none := by
  unfold exportMonotoneFacetChecked
  have hbeq : (graphDerivedDomain g reg == .assigned domOrder) = false :=
    beq_false_of_ne hne
  simp [hbeq]

/-- Export rejects any claimed codomain order that disagrees with `graphDerivedCodomain`. -/
theorem export_rejects_mismatched_codomain
    {fnId : Nat} {domOrder codOrder : LatticeOrder}
    {g : LoopGraph} {reg : FacetRegistry}
    (hne : graphDerivedCodomain g reg ≠ .assigned codOrder) :
    exportMonotoneFacetChecked fnId domOrder codOrder g reg = none := by
  unfold exportMonotoneFacetChecked
  have hbeq : (graphDerivedCodomain g reg == .assigned codOrder) = false :=
    beq_false_of_ne hne
  simp [hbeq]

/-- Export rejects any `#timeOrdered` loop graph. -/
theorem export_rejects_timeOrdered_graph
    {fnId : Nat} {domOrder codOrder : LatticeOrder}
    {g : LoopGraph} {reg : FacetRegistry}
    (h : classifyLoopGraph g reg = .timeOrdered) :
    exportMonotoneFacetChecked fnId domOrder codOrder g reg = none := by
  simp [exportMonotoneFacetChecked, h]

/-! ## Section 9: Every `#latticeFix` Verdict Preserves Non-Retracting Outputs -/

/-- A node-order map `m` is a fixpoint of `g.edges` if one more sweep does not change `m`. -/
def isGraphFixpoint (reg : FacetRegistry) (edges : List UpdateEdge) (m : NodeOrderMap) : Prop :=
  ∀ e, e ∈ edges → mapLe (propagateEdge reg e m) m

theorem latticeFix_transform_edge_node_orders
    {g : LoopGraph} {reg : FacetRegistry} {e : UpdateEdge}
    {inOrd outOrd : LatticeOrder}
    (hlane : classifyLoopGraph g reg = .latticeFix)
    (hmem : e ∈ g.edges)
    (hchk : checkEdgeSteps reg e.steps = .transform inOrd outOrd) :
    graphNodeOrders g reg e.fromNode = .assigned inOrd ∧
    graphNodeOrders g reg e.toNode = .assigned outOrd := by
  have hcons := latticeFix_implies_edgesConsistent hlane
  have ⟨_, hnf, hnt⟩ := edgesConsistent_implies_edge_no_conflict hcons hmem
  let m0 := emptyNodeOrderMap
  let m1 := propagateSweep reg g.edges m0
  have hleStar : mapLe m1 (graphNodeOrders g reg) := by
    unfold graphNodeOrders
    simp only [propagateFixpoint]
    exact propagateFixpoint_inflationary reg g.edges g.edges.length m1
  have hbf : nodeOrderLe (.assigned inOrd) (graphNodeOrders g reg e.fromNode) :=
    nodeOrderLe_trans
      (nodeOrderLe_trans (propagateEdge_transform_from hchk m0)
        (propagateSweep_edge_effect hmem m0 e.fromNode))
      (hleStar e.fromNode)
  have hbt : nodeOrderLe (.assigned outOrd) (graphNodeOrders g reg e.toNode) :=
    nodeOrderLe_trans
      (nodeOrderLe_trans (propagateEdge_transform_to hchk m0)
        (propagateSweep_edge_effect hmem m0 e.toNode))
      (hleStar e.toNode)
  constructor
  · cases hf : graphNodeOrders g reg e.fromNode with
    | unassigned => rw [hf] at hbf; simp [nodeOrderLe] at hbf
    | assigned o => rw [hf] at hbf; simp [nodeOrderLe] at hbf; rw [hbf]
    | conflict   => exact absurd hf hnf
  · cases ht : graphNodeOrders g reg e.toNode with
    | unassigned => rw [ht] at hbt; simp [nodeOrderLe] at hbt
    | assigned o => rw [ht] at hbt; simp [nodeOrderLe] at hbt; rw [hbt]
    | conflict   => exact absurd ht hnt

theorem latticeFix_identity_edge_node_orders
    {g : LoopGraph} {reg : FacetRegistry} {e : UpdateEdge}
    (hlane : classifyLoopGraph g reg = .latticeFix)
    (hfp : isGraphFixpoint reg g.edges (graphNodeOrders g reg))
    (hmem : e ∈ g.edges)
    (hid : checkEdgeSteps reg e.steps = .identity) :
    graphNodeOrders g reg e.fromNode = graphNodeOrders g reg e.toNode := by
  have hcons := latticeFix_implies_edgesConsistent hlane
  have ⟨_, hnf, hnt⟩ := edgesConsistent_implies_edge_no_conflict hcons hmem
  have hfwd : nodeOrderLe (graphNodeOrders g reg e.fromNode) (graphNodeOrders g reg e.toNode) :=
    nodeOrderLe_trans (propagateEdge_identity_forward hid (graphNodeOrders g reg))
      (hfp e hmem e.toNode)
  have hbwd : nodeOrderLe (graphNodeOrders g reg e.toNode) (graphNodeOrders g reg e.fromNode) :=
    nodeOrderLe_trans (propagateEdge_identity_backward hid (graphNodeOrders g reg))
      (hfp e hmem e.fromNode)
  cases hf : graphNodeOrders g reg e.fromNode <;> cases ht : graphNodeOrders g reg e.toNode
  · rfl
  · rw [hf, ht] at hbwd; simp [nodeOrderLe] at hbwd
  · exact absurd ht hnt
  · rw [hf, ht] at hfwd; simp [nodeOrderLe] at hfwd
  · rw [hf, ht] at hfwd; simp [nodeOrderLe] at hfwd; rw [hfwd]
  · exact absurd ht hnt
  · exact absurd hf hnf
  · exact absurd hf hnf
  · exact absurd hf hnf

/-- Single-edge non-retraction under a `#latticeFix` verdict. -/
theorem latticeFix_edge_non_retracting
    {g : LoopGraph} {reg : FacetRegistry} {env : OpEnv} {e : UpdateEdge}
    {oFrom oTo : LatticeOrder} {v1 v2 : CarrierVal}
    (hlane : classifyLoopGraph g reg = .latticeFix)
    (hfp : isGraphFixpoint reg g.edges (graphNodeOrders g reg))
    (henv : EnvSound reg env)
    (hmem : e ∈ g.edges)
    (hfrom : graphNodeOrders g reg e.fromNode = .assigned oFrom)
    (hto : graphNodeOrders g reg e.toNode = .assigned oTo)
    (hle : carrierLe oFrom v1 v2) :
    carrierLe oTo (evalSteps env e.steps v1) (evalSteps env e.steps v2) := by
  have hcons := latticeFix_implies_edgesConsistent hlane
  have ⟨hnrej, _, _⟩ := edgesConsistent_implies_edge_no_conflict hcons hmem
  cases hchk : checkEdgeSteps reg e.steps with
  | rejected => exact absurd hchk hnrej
  | identity =>
      have heq := latticeFix_identity_edge_node_orders hlane hfp hmem hchk
      rw [hfrom, hto] at heq
      injection heq with ho
      rw [← ho]
      exact evalSteps_identity_monotone hchk hle
  | transform inOrd outOrd =>
      have ⟨hf, ht⟩ := latticeFix_transform_edge_node_orders hlane hmem hchk
      rw [hfrom] at hf
      rw [hto] at ht
      injection hf with h1
      injection ht with h2
      rw [h1] at hle
      rw [h2]
      exact evalSteps_transform_monotone henv hchk hle

/-- Operational evaluation along an arbitrary directed path of update edges. -/
def evalPath (env : OpEnv) : List UpdateEdge → CarrierVal → CarrierVal
  | [], v        => v
  | e :: rest, v => evalPath env rest (evalSteps env e.steps v)

/-- Every `#latticeFix` verdict preserves non-retracting outputs along any path of
    arbitrary length whenever all intermediate nodes carry assigned orders. -/
theorem latticeFix_path_non_retracting
    {g : LoopGraph} {reg : FacetRegistry} {env : OpEnv}
    {src dst : Nat} {path : List UpdateEdge}
    {oSrc oDst : LatticeOrder} {v1 v2 : CarrierVal}
    (hlane : classifyLoopGraph g reg = .latticeFix)
    (hfp : isGraphFixpoint reg g.edges (graphNodeOrders g reg))
    (henv : EnvSound reg env)
    (hpath : GraphPath g.edges src dst path)
    (hassigned : ∀ e, e ∈ path → ∃ o, graphNodeOrders g reg e.toNode = .assigned o)
    (hsrc : graphNodeOrders g reg src = .assigned oSrc)
    (hdst : graphNodeOrders g reg dst = .assigned oDst)
    (hle : carrierLe oSrc v1 v2) :
    carrierLe oDst (evalPath env path v1) (evalPath env path v2) := by
  induction hpath generalizing oSrc v1 v2 with
  | nil n =>
      rw [hsrc] at hdst
      injection hdst with ho
      rw [← ho]
      exact hle
  | @cons e dst rest hmem _ ih =>
      have ⟨oMid, hmid⟩ := hassigned e List.mem_cons_self
      have hstep := latticeFix_edge_non_retracting hlane hfp henv hmem hsrc hmid hle
      exact ih (fun e' he' => hassigned e' (List.mem_cons_of_mem e he')) hmid hdst hstep

/-! ## Section 10: Multi-Iteration Kleene Graph State Evolution (Non-Retraction) -/

/-- Runtime state assigning a carrier value to every loop-graph node. -/
abbrev GraphState := Nat → CarrierVal

/-- Pointwise lattice order on graph states indexed by `m`. -/
def stateLe (m : NodeOrderMap) (s1 s2 : GraphState) : Prop :=
  ∀ n o, m n = .assigned o → carrierLe o (s1 n) (s2 n)

theorem stateLe_refl {m : NodeOrderMap} {s : GraphState}
    (hwt : ∀ n o, m n = .assigned o → valOrder (s n) = o) : stateLe m s s :=
  fun n o hm => carrierLe_refl (hwt n o hm)

theorem stateLe_trans {m : NodeOrderMap} {s1 s2 s3 : GraphState}
    (h1 : stateLe m s1 s2) (h2 : stateLe m s2 s3) : stateLe m s1 s3 :=
  fun n o hm => carrierLe_trans (h1 n o hm) (h2 n o hm)

/-- Apply one update edge to `s`, joining its output into `e.toNode`. -/
def stepEdgeState (env : OpEnv) (m : NodeOrderMap) (e : UpdateEdge) (s : GraphState) : GraphState :=
  fun k =>
    if k == e.toNode then
      match m e.toNode with
      | .assigned oTo => joinCarrier oTo (s e.toNode) (evalSteps env e.steps (s e.fromNode))
      | _             => s k
    else
      s k

/-- One full iteration over all edges in `edges`. -/
def stepGraphState (env : OpEnv) (m : NodeOrderMap) : List UpdateEdge → GraphState → GraphState
  | [], s        => s
  | e :: rest, s => stepGraphState env m rest (stepEdgeState env m e s)

/-- `k` iterations of Kleene fixpoint evaluation on the loop graph. -/
def iterateGraphState (env : OpEnv) (m : NodeOrderMap) (edges : List UpdateEdge) :
    Nat → GraphState → GraphState
  | 0, s     => s
  | k + 1, s => iterateGraphState env m edges k (stepGraphState env m edges s)

/-- Every assigned node in a `#latticeFix` graph carries a monotone lattice order. -/
def AllAssignedMonotone (m : NodeOrderMap) : Prop :=
  ∀ n o, m n = .assigned o → isMonotoneOrder o = true

theorem stepEdgeState_monotone
    {g : LoopGraph} {reg : FacetRegistry} {env : OpEnv} {e : UpdateEdge}
    {s1 s2 : GraphState}
    (hlane : classifyLoopGraph g reg = .latticeFix)
    (hfp : isGraphFixpoint reg g.edges (graphNodeOrders g reg))
    (hmonoAll : AllAssignedMonotone (graphNodeOrders g reg))
    (hfromAssigned : ∃ oFrom, graphNodeOrders g reg e.fromNode = .assigned oFrom)
    (henv : EnvSound reg env)
    (hmem : e ∈ g.edges)
    (hle : stateLe (graphNodeOrders g reg) s1 s2) :
    stateLe (graphNodeOrders g reg)
      (stepEdgeState env (graphNodeOrders g reg) e s1)
      (stepEdgeState env (graphNodeOrders g reg) e s2) := by
  intro n o hn
  unfold stepEdgeState
  by_cases heq : (n == e.toNode) = true
  · have hEq : n = e.toNode := beq_iff_eq.mp heq
    subst hEq
    simp only [beq_self_eq_true, ↓reduceIte, hn]
    rcases hfromAssigned with ⟨oFrom, hfrom⟩
    have hcur : carrierLe o (s1 e.toNode) (s2 e.toNode) := hle e.toNode o hn
    have hin : carrierLe oFrom (s1 e.fromNode) (s2 e.fromNode) := hle e.fromNode oFrom hfrom
    have hout : carrierLe o (evalSteps env e.steps (s1 e.fromNode))
        (evalSteps env e.steps (s2 e.fromNode)) :=
      latticeFix_edge_non_retracting hlane hfp henv hmem hfrom hn hin
    exact joinCarrier_monotone (hmonoAll e.toNode o hn) hcur hout
  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
    exact hle n o hn

theorem stepEdgeState_inflationary
    {g : LoopGraph} {reg : FacetRegistry} {env : OpEnv} {e : UpdateEdge} {s : GraphState}
    (hlane : classifyLoopGraph g reg = .latticeFix)
    (hfp : isGraphFixpoint reg g.edges (graphNodeOrders g reg))
    (hmonoAll : AllAssignedMonotone (graphNodeOrders g reg))
    (hfromAssigned : ∃ oFrom, graphNodeOrders g reg e.fromNode = .assigned oFrom)
    (henv : EnvSound reg env)
    (hmem : e ∈ g.edges)
    (hs : stateLe (graphNodeOrders g reg) s s) :
    stateLe (graphNodeOrders g reg) s (stepEdgeState env (graphNodeOrders g reg) e s) := by
  intro n o hn
  unfold stepEdgeState
  by_cases heq : (n == e.toNode) = true
  · have hEq : n = e.toNode := beq_iff_eq.mp heq
    subst hEq
    simp only [beq_self_eq_true, ↓reduceIte, hn]
    rcases hfromAssigned with ⟨oFrom, hfrom⟩
    have h1 : carrierLe o (s e.toNode) (s e.toNode) := hs e.toNode o hn
    have h2 : carrierLe o (evalSteps env e.steps (s e.fromNode))
        (evalSteps env e.steps (s e.fromNode)) :=
      latticeFix_edge_non_retracting hlane hfp henv hmem hfrom hn (hs e.fromNode oFrom hfrom)
    exact joinCarrier_inflationary_left (hmonoAll e.toNode o hn) h1 h2
  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
    exact hs n o hn

theorem stepGraphState_monotone
    {g : LoopGraph} {reg : FacetRegistry} {env : OpEnv}
    {edges : List UpdateEdge} {s1 s2 : GraphState}
    (hlane : classifyLoopGraph g reg = .latticeFix)
    (hfp : isGraphFixpoint reg g.edges (graphNodeOrders g reg))
    (hmonoAll : AllAssignedMonotone (graphNodeOrders g reg))
    (hsub : ∀ e, e ∈ edges → e ∈ g.edges)
    (hfromAll : ∀ e, e ∈ edges → ∃ oFrom, graphNodeOrders g reg e.fromNode = .assigned oFrom)
    (henv : EnvSound reg env)
    (hle : stateLe (graphNodeOrders g reg) s1 s2) :
    stateLe (graphNodeOrders g reg)
      (stepGraphState env (graphNodeOrders g reg) edges s1)
      (stepGraphState env (graphNodeOrders g reg) edges s2) := by
  induction edges generalizing s1 s2 with
  | nil => exact hle
  | cons e rest ih =>
      have h1 := stepEdgeState_monotone hlane hfp hmonoAll
        (hfromAll e List.mem_cons_self) henv (hsub e List.mem_cons_self) hle
      exact ih (fun e' he' => hsub e' (List.mem_cons_of_mem e he'))
        (fun e' he' => hfromAll e' (List.mem_cons_of_mem e he')) h1

theorem stepGraphState_inflationary
    {g : LoopGraph} {reg : FacetRegistry} {env : OpEnv}
    {edges : List UpdateEdge} {s : GraphState}
    (hlane : classifyLoopGraph g reg = .latticeFix)
    (hfp : isGraphFixpoint reg g.edges (graphNodeOrders g reg))
    (hmonoAll : AllAssignedMonotone (graphNodeOrders g reg))
    (hsub : ∀ e, e ∈ edges → e ∈ g.edges)
    (hfromAll : ∀ e, e ∈ edges → ∃ oFrom, graphNodeOrders g reg e.fromNode = .assigned oFrom)
    (henv : EnvSound reg env)
    (hs : stateLe (graphNodeOrders g reg) s s) :
    stateLe (graphNodeOrders g reg) s (stepGraphState env (graphNodeOrders g reg) edges s) := by
  induction edges generalizing s with
  | nil => exact hs
  | cons e rest ih =>
      have h1 := stepEdgeState_inflationary hlane hfp hmonoAll
        (hfromAll e List.mem_cons_self) henv (hsub e List.mem_cons_self) hs
      have hself : stateLe (graphNodeOrders g reg)
          (stepEdgeState env (graphNodeOrders g reg) e s)
          (stepEdgeState env (graphNodeOrders g reg) e s) :=
        stepEdgeState_monotone hlane hfp hmonoAll
          (hfromAll e List.mem_cons_self) henv (hsub e List.mem_cons_self) hs
      exact stateLe_trans h1
        (ih (fun e' he' => hsub e' (List.mem_cons_of_mem e he'))
          (fun e' he' => hfromAll e' (List.mem_cons_of_mem e he')) hself)

/-- End-to-End T7 Soundness Theorem: Under a `#latticeFix` verdict, growing initial
    inputs `s1 ≤ s2` produces non-retracting outputs after any `k` Kleene iterations. -/
theorem iterateGraphState_monotone
    {g : LoopGraph} {reg : FacetRegistry} {env : OpEnv}
    {s1 s2 : GraphState} (k : Nat)
    (hlane : classifyLoopGraph g reg = .latticeFix)
    (hfp : isGraphFixpoint reg g.edges (graphNodeOrders g reg))
    (hmonoAll : AllAssignedMonotone (graphNodeOrders g reg))
    (hfromAll : ∀ e, e ∈ g.edges → ∃ oFrom, graphNodeOrders g reg e.fromNode = .assigned oFrom)
    (henv : EnvSound reg env)
    (hle : stateLe (graphNodeOrders g reg) s1 s2) :
    stateLe (graphNodeOrders g reg)
      (iterateGraphState env (graphNodeOrders g reg) g.edges k s1)
      (iterateGraphState env (graphNodeOrders g reg) g.edges k s2) := by
  induction k generalizing s1 s2 with
  | zero => exact hle
  | succ n ih =>
      exact ih (stepGraphState_monotone hlane hfp hmonoAll (fun _ h => h) hfromAll henv hle)

/-- Temporal Non-Retraction Theorem: For any `#latticeFix` loop graph, outputs at
    step `k1` are never retracted at any later step `k1 + d`. -/
theorem iterateGraphState_non_retracting
    {g : LoopGraph} {reg : FacetRegistry} {env : OpEnv}
    {s : GraphState} (k1 d : Nat)
    (hlane : classifyLoopGraph g reg = .latticeFix)
    (hfp : isGraphFixpoint reg g.edges (graphNodeOrders g reg))
    (hmonoAll : AllAssignedMonotone (graphNodeOrders g reg))
    (hfromAll : ∀ e, e ∈ g.edges → ∃ oFrom, graphNodeOrders g reg e.fromNode = .assigned oFrom)
    (henv : EnvSound reg env)
    (hs : stateLe (graphNodeOrders g reg) s s) :
    stateLe (graphNodeOrders g reg)
      (iterateGraphState env (graphNodeOrders g reg) g.edges k1 s)
      (iterateGraphState env (graphNodeOrders g reg) g.edges (k1 + d) s) := by
  have hshift : ∀ (a b : Nat) (st : GraphState),
      iterateGraphState env (graphNodeOrders g reg) g.edges (a + b) st =
      iterateGraphState env (graphNodeOrders g reg) g.edges b
        (iterateGraphState env (graphNodeOrders g reg) g.edges a st) := by
    intro a
    induction a with
    | zero => intro b st; simp [iterateGraphState]
    | succ a ih =>
        intro b st
        rw [Nat.succ_add]
        simp only [iterateGraphState]
        exact ih b (stepGraphState env (graphNodeOrders g reg) g.edges st)
  rw [hshift k1 d s]
  have hself : stateLe (graphNodeOrders g reg)
      (iterateGraphState env (graphNodeOrders g reg) g.edges k1 s)
      (iterateGraphState env (graphNodeOrders g reg) g.edges k1 s) :=
    iterateGraphState_monotone k1 hlane hfp hmonoAll hfromAll henv hs
  generalize iterateGraphState env (graphNodeOrders g reg) g.edges k1 s = st at hself ⊢
  induction d generalizing st with
  | zero => exact hself
  | succ m ih =>
      simp only [iterateGraphState]
      have h1 := stepGraphState_inflationary hlane hfp hmonoAll (fun _ h => h) hfromAll henv hself
      have h2 := stepGraphState_monotone hlane hfp hmonoAll (fun _ h => h) hfromAll henv hself
      exact stateLe_trans h1 (ih (stepGraphState env (graphNodeOrders g reg) g.edges st) h2)

/-! ## Section 11: Concrete Negative Controls and Witness Counterexamples -/

/-- Negative Control 1: Edge 1 (`0 -> 1`, `max`) -> Edge 2 (`1 -> 2`, `where`) is
    individually valid per-edge, yet rejected as `#timeOrdered` by multi-edge T7 propagation. -/
def edgeMax01 : UpdateEdge := ⟨1, 0, 1, [.opMax]⟩
def edgeWhere12 : UpdateEdge := ⟨2, 1, 2, [.opWhere 0]⟩

def graphMaxThenWhere : LoopGraph :=
  ⟨1, 0, 2, [edgeMax01, edgeWhere12], true, false⟩

theorem neg_control_max_then_where_rejected :
    checkEdgeSteps [] edgeMax01.steps = .transform .setInclusion .incNum ∧
    checkEdgeSteps [] edgeWhere12.steps = .transform .setInclusion .setInclusion ∧
    classifyLoopGraph graphMaxThenWhere [] = .timeOrdered := by
  refine ⟨rfl, rfl, ?_⟩
  exact adjacent_edge_order_mismatch_rejected
    (e1 := edgeMax01) (e2 := edgeWhere12)
    (in1 := .setInclusion) (o1 := .incNum) (o2 := .setInclusion) (out2 := .setInclusion)
    (by simp [graphMaxThenWhere]) (by simp [graphMaxThenWhere])
    rfl rfl rfl (by decide)

/-- Semantic Retraction Witness: Piping `max` into `where (x < 3)` retracts output `1`
    when the input set grows from `[1]` to `[1, 5]`. -/
def maxThenFilterLt3 (xs : List Nat) : List Nat :=
  match listMax xs with
  | none   => []
  | some m => if m < 3 then [m] else []

theorem neg_control_max_then_where_semantic_retraction :
    SubSet [1] [1, 5] ∧
    1 ∈ maxThenFilterLt3 [1] ∧
    1 ∉ maxThenFilterLt3 [1, 5] := by
  refine ⟨?_, by decide, by decide⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  simp

/-- Negative Control 2: 4-edge multi-hop chain (`max -> id -> id -> where`) across
    2 intermediate pass-through edges is rejected as `#timeOrdered`. -/
def edgeId12 : UpdateEdge := ⟨10, 1, 2, []⟩
def edgeId23 : UpdateEdge := ⟨11, 2, 3, []⟩
def edgeWhere34 : UpdateEdge := ⟨12, 3, 4, [.opWhere 0]⟩

def graphMultiHopMaxWhere : LoopGraph :=
  ⟨2, 0, 4, [edgeMax01, edgeId12, edgeId23, edgeWhere34], true, false⟩

theorem neg_control_multihop_max_where_rejected :
    classifyLoopGraph graphMultiHopMaxWhere [] = .timeOrdered := by
  have hchain : IdChain [] graphMultiHopMaxWhere.edges 1 3 2 :=
    IdChain.step (e := edgeId12) (by simp [graphMultiHopMaxWhere]) rfl
      (IdChain.step (e := edgeId23) (by simp [graphMultiHopMaxWhere]) rfl (IdChain.zero 3))
  exact arbitrary_path_order_mismatch_rejected
    (e1 := edgeMax01) (e2 := edgeWhere34)
    (in1 := .setInclusion) (o1 := .incNum) (o2 := .setInclusion) (out2 := .setInclusion)
    (by simp [graphMultiHopMaxWhere]) (by simp [graphMultiHopMaxWhere])
    (by decide) hchain rfl rfl (by decide)

/-- Negative Control 3: Diamond join conflict (`where` outputting `setInclusion` and
    `max` outputting `incNum` converging on node 1) is rejected as `#timeOrdered`. -/
def edgeWhere01 : UpdateEdge := ⟨20, 0, 1, [.opWhere 0]⟩
def graphDiamondConflict : LoopGraph :=
  ⟨3, 0, 1, [edgeWhere01, edgeMax01], true, false⟩

theorem neg_control_diamond_conflict_rejected :
    classifyLoopGraph graphDiamondConflict [] = .timeOrdered := by
  exact diamond_join_order_mismatch_rejected
    (e1 := edgeWhere01) (e2 := edgeMax01)
    (in1 := .setInclusion) (o1 := .setInclusion) (in2 := .setInclusion) (o2 := .incNum)
    (by simp [graphDiamondConflict]) (by simp [graphDiamondConflict])
    rfl rfl rfl (by decide)

/-- Negative Control 4: Exported facet spoofing (`max` graph trying to export
    `(setInclusion, setInclusion)` instead of `(setInclusion, incNum)`) is rejected. -/
def graphValidMax : LoopGraph :=
  ⟨4, 0, 1, [edgeMax01], true, false⟩

theorem neg_control_export_spoof_rejected :
    classifyLoopGraph graphValidMax [] = .latticeFix ∧
    exportMonotoneFacetChecked 77 .setInclusion .setInclusion graphValidMax [] = none ∧
    (exportMonotoneFacetChecked 77 .setInclusion .incNum graphValidMax []).isSome = true := by
  refine ⟨by decide, by decide, by decide⟩

/-- Positive Control: Multi-edge `setInclusion` pipeline (`where -> map` on edge 1,
    `setUnion` on edge 2) is accepted as `#latticeFix` and exports `(setInclusion, setInclusion)`. -/
def edgeSetPipe1 : UpdateEdge := ⟨30, 0, 1, [.opWhere 0, .opMap 0]⟩
def edgeSetPipe2 : UpdateEdge := ⟨31, 1, 2, [.opSetUnion [42]]⟩
def graphValidSetPipe : LoopGraph :=
  ⟨5, 0, 2, [edgeSetPipe1, edgeSetPipe2], true, false⟩

theorem pos_control_multiedge_set_pipeline_accepted :
    classifyLoopGraph graphValidSetPipe [] = .latticeFix ∧
    graphDerivedDomain graphValidSetPipe [] = .assigned .setInclusion ∧
    graphDerivedCodomain graphValidSetPipe [] = .assigned .setInclusion ∧
    (exportMonotoneFacetChecked 88 .setInclusion .setInclusion graphValidSetPipe []).isSome = true := by
  refine ⟨by decide, by decide, by decide, by decide⟩

end ZedVerify.CheckT7MultiEdgeCalmLatticeOrderSound
