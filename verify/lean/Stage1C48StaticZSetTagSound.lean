/-
  Wave 60 — Stage 1 C48/S62 Static `#zset` Type Tag Distinction, Zero-Sniffing
  Dispatch, and Exact ZSet Weight & Equality Soundness
  (`verify/lean/Stage1C48StaticZSetTagSound.lean`).

  NOTE ON SCOPE:
  This file is a formal soundness proof about a self-contained Lean 4 model of
  the Zed compiler invariant/pass (`CLAUDE_AUDIT C48/S62`: static `#zset` type
  distinction from plain `#map` and `#int`, eliminating runtime pointer-sniffing
  `s1_zset_is_tracked` / `g_zset_tab` while preserving exact ZSet weight
  semantics, Abelian group laws, canonical equality, and Perceus RC balance).

  Architecture of the formal model (pure Lean 4 `Init`, zero Mathlib, zero axioms):
  1. Static `S1Type` system with dedicated `#zset(K)` tag disjoint from `#map(K, V)`,
     `#set(K)`, `#iset`, and `#int`, plus constructive decidable equality and
     assignability non-confusion theorems.
  2. Canonical sorted-key, non-zero-weight ZSet representation (`CanonicalZSet`)
     with constructive linear-time operations (`zsetInsert`, `zsetNeg`, `zsetAdd`,
     `zsetSub`, `zsetScale`, `zsetDistinct`, `zsetFilter`, `zsetCount`) and exact
     pointwise weight specifications.
  3. Canonical uniqueness (`CanonicalZSet a → CanonicalZSet b → WeightEq a b → a = b`),
     decidable equality soundness & completeness (`zsetEqBool a b = true ↔ WeightEq a b`),
     and full Abelian group & Z-module laws proved as exact structural equalities.
  4. Plain `#map(K, #int)` model without zero-weight pruning, proving fundamental
     equality divergence between `#zset(K)` and `#map(K, #int)` on zero-weight and
     canceling updates.
  5. Runtime heap & Perceus RC model comparing legacy `s1_zset_is_tracked` pointer-
     sniffing (`LegacyRt`) against C48/S62 static-tag dispatch (`StaticRt`):
     proves zero-lookup `#int` RC no-ops, balanced ZSet RC across `zsetSub`, and
     a constructive integer/heap-pointer collision counterexample where `LegacyRt`
     aborts and corrupts RC while `StaticRt` succeeds cleanly.
  6. Source expression AST (`Expr`), static typechecker (`inferType`), static-tag
     lowering (`lowerStatic`) with `sniffCount = 0`, type soundness, denotational
     weight preservation, static/legacy bisimulation on well-typed programs, and
     unified `c48_s62_master_soundness` theorem.
-/

namespace ZedVerify.Stage1C48StaticZSetTagSound

-- ============================================================================
-- Section 1: Static S1Type System & `#zset` vs `#map` / `#int` Disjointness
-- ============================================================================

/-- Stage 1 static type universe modeling `zed/selfhost/stage1_driver/s1_types.zed`
    extended with C48/S62 dedicated `#zset(K)` distinct from `#map(K, V)`. -/
inductive S1Type where
  | tInt
  | tBool
  | tStr
  | tISet
  | tArr  : S1Type → S1Type
  | tSet  : S1Type → S1Type
  | tMap  : S1Type → S1Type → S1Type
  | tZSet : S1Type → S1Type
  | tPair : S1Type → S1Type → S1Type
  deriving Repr, DecidableEq

/-- Explicit structural Boolean equality on `S1Type` (kernel-transparent). -/
def S1Type.beq : S1Type → S1Type → Bool
  | .tInt, .tInt => true
  | .tBool, .tBool => true
  | .tStr, .tStr => true
  | .tISet, .tISet => true
  | .tArr a, .tArr b => a.beq b
  | .tSet a, .tSet b => a.beq b
  | .tMap k1 v1, .tMap k2 v2 => k1.beq k2 && v1.beq v2
  | .tZSet k1, .tZSet k2 => k1.beq k2
  | .tPair a1 b1, .tPair a2 b2 => a1.beq a2 && b1.beq b2
  | _, _ => false

theorem S1Type.beq_refl (t : S1Type) : t.beq t = true := by
  induction t with
  | tInt | tBool | tStr | tISet => rfl
  | tArr _ ih => exact ih
  | tSet _ ih => exact ih
  | tMap _ _ ihk ihv => simp [S1Type.beq, ihk, ihv]
  | tZSet _ ih => exact ih
  | tPair _ _ iha ihb => simp [S1Type.beq, iha, ihb]

theorem S1Type.eq_of_beq_true : ∀ {t1 t2 : S1Type}, t1.beq t2 = true → t1 = t2
  | .tInt, .tInt, _ => rfl
  | .tBool, .tBool, _ => rfl
  | .tStr, .tStr, _ => rfl
  | .tISet, .tISet, _ => rfl
  | .tArr a, .tArr b, h => by
      have ha : a = b := S1Type.eq_of_beq_true h
      rw [ha]
  | .tSet a, .tSet b, h => by
      have ha : a = b := S1Type.eq_of_beq_true h
      rw [ha]
  | .tMap k1 v1, .tMap k2 v2, h => by
      simp [S1Type.beq] at h
      have hk : k1 = k2 := S1Type.eq_of_beq_true h.1
      have hv : v1 = v2 := S1Type.eq_of_beq_true h.2
      rw [hk, hv]
  | .tZSet k1, .tZSet k2, h => by
      have hk : k1 = k2 := S1Type.eq_of_beq_true h
      rw [hk]
  | .tPair a1 b1, .tPair a2 b2, h => by
      simp [S1Type.beq] at h
      have ha : a1 = a2 := S1Type.eq_of_beq_true h.1
      have hb : b1 = b2 := S1Type.eq_of_beq_true h.2
      rw [ha, hb]

theorem S1Type.beq_iff_eq (t1 t2 : S1Type) : t1.beq t2 = true ↔ t1 = t2 :=
  ⟨S1Type.eq_of_beq_true, fun h => by subst h; exact S1Type.beq_refl t1⟩

theorem S1Type.beq_symm (t1 t2 : S1Type) : t1.beq t2 = t2.beq t1 := by
  cases h1 : t1.beq t2 with
  | true =>
      have heq := S1Type.eq_of_beq_true h1
      subst heq
      exact (S1Type.beq_refl t1).symm
  | false =>
      cases h2 : t2.beq t1 with
      | false => rfl
      | true =>
          have heq := S1Type.eq_of_beq_true h2
          subst heq
          rw [S1Type.beq_refl] at h1
          cases h1

/-- Static classification predicates for Stage 1 type tags. -/
def isZSetType : S1Type → Bool
  | .tZSet _ => true
  | _ => false

def isMapType : S1Type → Bool
  | .tMap _ _ => true
  | _ => false

def isIntType : S1Type → Bool
  | .tInt => true
  | _ => false

/-- Strict C48/S62 static assignability: no implicit coercion between `#zset(K)`
    and `#map(K, #int)` or `#int`. -/
def typeAssignable (src dst : S1Type) : Bool := src.beq dst

theorem zset_ne_map (k k' v : S1Type) : S1Type.tZSet k ≠ S1Type.tMap k' v := by
  intro h; cases h

theorem zset_ne_int (k : S1Type) : S1Type.tZSet k ≠ S1Type.tInt := by
  intro h; cases h

theorem zset_ne_set (k k' : S1Type) : S1Type.tZSet k ≠ S1Type.tSet k' := by
  intro h; cases h

theorem zset_ne_iset (k : S1Type) : S1Type.tZSet k ≠ S1Type.tISet := by
  intro h; cases h

theorem zset_not_assignable_to_map (k k' v : S1Type) :
    typeAssignable (.tZSet k) (.tMap k' v) = false := rfl

theorem map_not_assignable_to_zset (k k' v : S1Type) :
    typeAssignable (.tMap k' v) (.tZSet k) = false := rfl

theorem zset_not_assignable_to_int (k : S1Type) :
    typeAssignable (.tZSet k) .tInt = false := rfl

theorem int_not_assignable_to_zset (k : S1Type) :
    typeAssignable .tInt (.tZSet k) = false := rfl

theorem zset_type_injective {k1 k2 : S1Type}
    (h : S1Type.tZSet k1 = S1Type.tZSet k2) : k1 = k2 := by
  cases h; rfl

theorem zset_map_predicates_disjoint (t : S1Type) :
    ¬ (isZSetType t = true ∧ isMapType t = true) := by
  cases t <;> simp [isZSetType, isMapType]

theorem zset_int_predicates_disjoint (t : S1Type) :
    ¬ (isZSetType t = true ∧ isIntType t = true) := by
  cases t <;> simp [isZSetType, isIntType]

-- ============================================================================
-- Section 2: Canonical Sorted ZSet Representation & Exact Weight Semantics
-- ============================================================================

abbrev ZEntry := Nat × Int
abbrev ZSet := List ZEntry

/-- Strictly ascending key order with lower bound `lo` (all keys `> lo`). -/
def StrictlyAbove (lo : Nat) : ZSet → Prop
  | [] => True
  | (k, _) :: rest => lo < k ∧ StrictlyAbove k rest

/-- Strictly ascending key invariant for a ZSet association list. -/
def SortedKeys : ZSet → Prop
  | [] => True
  | (k, _) :: rest => StrictlyAbove k rest

/-- Non-zero weight invariant: zero-weight entries are always pruned. -/
def AllNonZero : ZSet → Prop
  | [] => True
  | (_, w) :: rest => w ≠ 0 ∧ AllNonZero rest

/-- Canonical ZSet invariant: strictly sorted keys and all weights non-zero. -/
def CanonicalZSet (z : ZSet) : Prop :=
  SortedKeys z ∧ AllNonZero z

theorem strictlyAbove_weaken {lo1 lo2 : Nat} {z : ZSet}
    (hle : lo1 < lo2) (h : StrictlyAbove lo2 z) : StrictlyAbove lo1 z := by
  cases z with
  | nil => trivial
  | cons hd tl =>
      rcases hd with ⟨k, w⟩
      exact ⟨Nat.lt_trans hle h.1, h.2⟩

theorem sortedKeys_of_strictlyAbove {lo : Nat} {z : ZSet}
    (h : StrictlyAbove lo z) : SortedKeys z := by
  cases z with
  | nil => trivial
  | cons hd tl => exact h.2

theorem canonical_tail {e : ZEntry} {tl : ZSet}
    (h : CanonicalZSet (e :: tl)) : CanonicalZSet tl :=
  ⟨sortedKeys_of_strictlyAbove h.1, h.2.2⟩

/-- Pointwise ZSet weight lookup: missing keys have weight `0`. -/
def zsetWeight : ZSet → Nat → Int
  | [], _ => 0
  | (k', w) :: rest, k => if k == k' then w else zsetWeight rest k

theorem zsetWeight_eq_zero_of_strictlyAbove {lo k : Nat} {z : ZSet}
    (h : StrictlyAbove lo z) (hle : k ≤ lo) : zsetWeight z k = 0 := by
  induction z generalizing lo with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k', w⟩
      have hlt : k < k' := Nat.lt_of_le_of_lt hle h.1
      have hne : (k == k') = false := by
        cases hcmp : (k == k') with
        | false => rfl
        | true =>
            have heq : k = k' := eq_of_beq hcmp
            omega
      simp [zsetWeight, hne]
      exact ih h.2 (Nat.le_of_lt hlt)

/-- Empty ZSet (`0` in the ZSet Abelian group). -/
def zsetEmpty : ZSet := []

theorem zsetEmpty_canonical : CanonicalZSet zsetEmpty := ⟨trivial, trivial⟩

theorem zsetWeight_empty (k : Nat) : zsetWeight zsetEmpty k = 0 := rfl

/-- Sorted insertion of `(k, w)` into a ZSet, adding to existing weight and
    pruning the entry whenever the resulting weight is `0`. -/
def zsetInsert : ZSet → Nat → Int → ZSet
  | [], k, w => if w == 0 then [] else [(k, w)]
  | (k', w') :: rest, k, w =>
      if k < k' then
        if w == 0 then (k', w') :: rest else (k, w) :: (k', w') :: rest
      else if k == k' then
        if w' + w == 0 then rest else (k', w' + w) :: rest
      else
        (k', w') :: zsetInsert rest k w

theorem zsetInsert_strictlyAbove (lo : Nat) (z : ZSet) (k : Nat) (w : Int)
    (hz : StrictlyAbove lo z) (hlk : lo < k) :
    StrictlyAbove lo (zsetInsert z k w) := by
  induction z generalizing lo with
  | nil =>
      simp only [zsetInsert]
      split
      · trivial
      · exact ⟨hlk, trivial⟩
  | cons hd tl ih =>
      rcases hd with ⟨k', w'⟩
      simp only [zsetInsert]
      split
      · rename_i hlt
        split
        · exact hz
        · exact ⟨hlk, hlt, hz.2⟩
      · split
        · split
          · exact strictlyAbove_weaken hz.1 hz.2
          · exact hz
        · rename_i hnotlt hnoteq
          have hk'lt : k' < k := by
            have hne : k ≠ k' := fun h => hnoteq (by simp [h])
            omega
          exact ⟨hz.1, ih k' hz.2 hk'lt⟩

theorem zsetInsert_sorted (z : ZSet) (k : Nat) (w : Int)
    (hz : SortedKeys z) : SortedKeys (zsetInsert z k w) := by
  cases z with
  | nil =>
      simp only [zsetInsert]
      split
      · trivial
      · trivial
  | cons hd tl =>
      rcases hd with ⟨k', w'⟩
      simp only [zsetInsert]
      split
      · rename_i hlt
        split
        · exact hz
        · exact ⟨hlt, hz⟩
      · split
        · split
          · exact sortedKeys_of_strictlyAbove hz
          · exact hz
        · rename_i hnotlt hnoteq
          have hk'lt : k' < k := by
            have hne : k ≠ k' := fun h => hnoteq (by simp [h])
            omega
          exact zsetInsert_strictlyAbove k' tl k w hz hk'lt

theorem zsetInsert_allNonZero (z : ZSet) (k : Nat) (w : Int)
    (hz : AllNonZero z) : AllNonZero (zsetInsert z k w) := by
  induction z with
  | nil =>
      simp only [zsetInsert]
      split
      · trivial
      · rename_i hne
        exact ⟨fun h => hne (by simp [h]), trivial⟩
  | cons hd tl ih =>
      rcases hd with ⟨k', w'⟩
      simp only [zsetInsert]
      split
      · split
        · exact hz
        · rename_i hne
          exact ⟨fun h => hne (by simp [h]), hz⟩
      · split
        · split
          · exact hz.2
          · rename_i hne
            exact ⟨fun h => hne (by simp [h]), hz.2⟩
        · exact ⟨hz.1, ih hz.2⟩

theorem zsetInsert_canonical (z : ZSet) (k : Nat) (w : Int)
    (hz : CanonicalZSet z) : CanonicalZSet (zsetInsert z k w) :=
  ⟨zsetInsert_sorted z k w hz.1, zsetInsert_allNonZero z k w hz.2⟩

theorem zsetWeight_insert (z : ZSet) (k : Nat) (w : Int) (q : Nat)
    (hz : SortedKeys z) :
    zsetWeight (zsetInsert z k w) q =
      if q == k then zsetWeight z k + w else zsetWeight z q := by
  induction z with
  | nil =>
      simp only [zsetInsert, zsetWeight]
      by_cases hqk : (q == k) = true
      · have heq : q = k := eq_of_beq hqk
        subst heq
        by_cases hw : (w == 0) = true
        · have hw0 : w = 0 := eq_of_beq hw
          subst hw0
          simp [zsetWeight]
        · simp [hw, zsetWeight]
      · have hne : (q == k) = false := by
          cases h : (q == k) with
          | false => rfl
          | true => exact absurd h hqk
        by_cases hw : (w == 0) = true
        · simp [hw, hne, zsetWeight]
        · simp [hw, hne, zsetWeight]
  | cons hd tl ih =>
      rcases hd with ⟨k', w'⟩
      simp only [zsetInsert]
      split
      · rename_i hlt
        have hk_ne_k' : (k == k') = false := by
          cases h : (k == k') with
          | false => rfl
          | true => have := eq_of_beq h; omega
        have hwk_tl : zsetWeight tl k = 0 :=
          zsetWeight_eq_zero_of_strictlyAbove hz (Nat.le_of_lt hlt)
        by_cases hw : (w == 0) = true
        · have hw0 : w = 0 := eq_of_beq hw
          subst hw0
          simp only [beq_self_eq_true, ↓reduceIte]
          by_cases hqk : (q == k) = true
          · have heq : q = k := eq_of_beq hqk
            subst heq
            simp [zsetWeight, hk_ne_k', hwk_tl]
          · have hqkf : (q == k) = false := by
              cases h : (q == k) with
              | false => rfl
              | true => exact absurd h hqk
            simp [hqkf]
        · simp only [hw, Bool.false_eq_true, ↓reduceIte]
          by_cases hqk : (q == k) = true
          · have heq : q = k := eq_of_beq hqk
            subst heq
            simp [zsetWeight, hk_ne_k', hwk_tl]
          · have hqkf : (q == k) = false := by
              cases h : (q == k) with
              | false => rfl
              | true => exact absurd h hqk
            simp [zsetWeight, hqkf]
      · split
        · rename_i hnotlt heq_b
          have heq : k = k' := eq_of_beq heq_b
          subst heq
          have hwk_tl : zsetWeight tl k = 0 :=
            zsetWeight_eq_zero_of_strictlyAbove hz (Nat.le_refl k)
          by_cases hnw : (w' + w == 0) = true
          · have hnw0 : w' + w = 0 := eq_of_beq hnw
            simp only [hnw, ↓reduceIte]
            by_cases hqk : (q == k) = true
            · have hqeq : q = k := eq_of_beq hqk
              subst hqeq
              simp [zsetWeight, hwk_tl, hnw0]
            · have hqkf : (q == k) = false := by
                cases h : (q == k) with
                | false => rfl
                | true => exact absurd h hqk
              simp [zsetWeight, hqkf]
          · simp only [hnw, Bool.false_eq_true, ↓reduceIte]
            by_cases hqk : (q == k) = true
            · have hqeq : q = k := eq_of_beq hqk
              subst hqeq
              simp [zsetWeight]
            · have hqkf : (q == k) = false := by
                cases h : (q == k) with
                | false => rfl
                | true => exact absurd h hqk
              simp [zsetWeight, hqkf]
        · rename_i hnotlt hnoteq
          have hk_ne_k' : (k == k') = false := by
            cases h : (k == k') with
            | false => rfl
            | true => exact absurd h hnoteq
          by_cases hqk' : (q == k') = true
          · have hqeq : q = k' := eq_of_beq hqk'
            subst hqeq
            have hq_ne_k : q ≠ k := fun h => hnoteq (by simp [h])
            simp [zsetWeight, hq_ne_k]
          · have hqk'f : (q == k') = false := by
              cases h : (q == k') with
              | false => rfl
              | true => exact absurd h hqk'
            simp only [zsetWeight, hqk'f, Bool.false_eq_true, ↓reduceIte, hk_ne_k']
            exact ih (sortedKeys_of_strictlyAbove hz)

/-- Pointwise negation of a ZSet (`-z`). -/
def zsetNeg : ZSet → ZSet
  | [] => []
  | (k, w) :: rest => (k, -w) :: zsetNeg rest

theorem zsetNeg_strictlyAbove {lo : Nat} {z : ZSet}
    (h : StrictlyAbove lo z) : StrictlyAbove lo (zsetNeg z) := by
  induction z generalizing lo with
  | nil => trivial
  | cons hd tl ih =>
      rcases hd with ⟨k, w⟩
      exact ⟨h.1, ih h.2⟩

theorem zsetNeg_sorted {z : ZSet} (h : SortedKeys z) : SortedKeys (zsetNeg z) := by
  cases z with
  | nil => trivial
  | cons hd tl => exact zsetNeg_strictlyAbove h

theorem zsetNeg_allNonZero {z : ZSet} (h : AllNonZero z) : AllNonZero (zsetNeg z) := by
  induction z with
  | nil => trivial
  | cons hd tl ih =>
      rcases hd with ⟨k, w⟩
      exact ⟨by intro hneg; apply h.1; omega, ih h.2⟩

theorem zsetNeg_canonical {z : ZSet} (h : CanonicalZSet z) :
    CanonicalZSet (zsetNeg z) :=
  ⟨zsetNeg_sorted h.1, zsetNeg_allNonZero h.2⟩

theorem zsetWeight_neg (z : ZSet) (k : Nat) :
    zsetWeight (zsetNeg z) k = -(zsetWeight z k) := by
  induction z with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k', w⟩
      simp only [zsetNeg, zsetWeight]
      split
      · rfl
      · exact ih

/-- Linear-time sorted merge addition of two ZSets with zero-weight pruning. -/
def zsetAdd : ZSet → ZSet → ZSet
  | [], b => b
  | (k1, w1) :: r1, [] => (k1, w1) :: r1
  | (k1, w1) :: r1, (k2, w2) :: r2 =>
      if k1 < k2 then
        (k1, w1) :: zsetAdd r1 ((k2, w2) :: r2)
      else if k2 < k1 then
        (k2, w2) :: zsetAdd ((k1, w1) :: r1) r2
      else
        if w1 + w2 == 0 then zsetAdd r1 r2 else (k1, w1 + w2) :: zsetAdd r1 r2

theorem zsetAdd_strictlyAbove : ∀ (lo : Nat) (a b : ZSet),
    StrictlyAbove lo a → StrictlyAbove lo b → StrictlyAbove lo (zsetAdd a b)
  | _, [], _, _, hb => by simp [zsetAdd]; exact hb
  | _, (_, _) :: _, [], ha, _ => by simp [zsetAdd]; exact ha
  | lo, (k1, w1) :: r1, (k2, w2) :: r2, ha, hb => by
      simp only [zsetAdd]
      split
      · rename_i hlt
        exact ⟨ha.1, zsetAdd_strictlyAbove k1 r1 ((k2, w2) :: r2) ha.2 ⟨hlt, hb.2⟩⟩
      · split
        · rename_i hnotlt hgt
          exact ⟨hb.1, zsetAdd_strictlyAbove k2 ((k1, w1) :: r1) r2 ⟨hgt, ha.2⟩ hb.2⟩
        · rename_i h1 h2
          have heq : k1 = k2 := by omega
          subst heq
          split
          · exact strictlyAbove_weaken ha.1 (zsetAdd_strictlyAbove k1 r1 r2 ha.2 hb.2)
          · exact ⟨ha.1, zsetAdd_strictlyAbove k1 r1 r2 ha.2 hb.2⟩

theorem zsetAdd_sorted : ∀ (a b : ZSet),
    SortedKeys a → SortedKeys b → SortedKeys (zsetAdd a b)
  | [], _, _, hb => by simp [zsetAdd]; exact hb
  | (_, _) :: _, [], ha, _ => by simp [zsetAdd]; exact ha
  | (k1, w1) :: r1, (k2, w2) :: r2, ha, hb => by
      simp only [zsetAdd]
      split
      · rename_i hlt
        exact zsetAdd_strictlyAbove k1 r1 ((k2, w2) :: r2) ha ⟨hlt, hb⟩
      · split
        · rename_i hnotlt hgt
          exact zsetAdd_strictlyAbove k2 ((k1, w1) :: r1) r2 ⟨hgt, ha⟩ hb
        · rename_i h1 h2
          have heq : k1 = k2 := by omega
          subst heq
          split
          · exact sortedKeys_of_strictlyAbove (zsetAdd_strictlyAbove k1 r1 r2 ha hb)
          · exact zsetAdd_strictlyAbove k1 r1 r2 ha hb

theorem zsetAdd_allNonZero : ∀ (a b : ZSet),
    AllNonZero a → AllNonZero b → AllNonZero (zsetAdd a b)
  | [], _, _, hb => by simp [zsetAdd]; exact hb
  | (_, _) :: _, [], ha, _ => by simp [zsetAdd]; exact ha
  | (k1, w1) :: r1, (k2, w2) :: r2, ha, hb => by
      simp only [zsetAdd]
      split
      · exact ⟨ha.1, zsetAdd_allNonZero r1 ((k2, w2) :: r2) ha.2 hb⟩
      · split
        · exact ⟨hb.1, zsetAdd_allNonZero ((k1, w1) :: r1) r2 ha hb.2⟩
        · split
          · exact zsetAdd_allNonZero r1 r2 ha.2 hb.2
          · rename_i hne
            exact ⟨fun h => hne (by simp [h]), zsetAdd_allNonZero r1 r2 ha.2 hb.2⟩

theorem zsetAdd_canonical {a b : ZSet}
    (ha : CanonicalZSet a) (hb : CanonicalZSet b) :
    CanonicalZSet (zsetAdd a b) :=
  ⟨zsetAdd_sorted a b ha.1 hb.1, zsetAdd_allNonZero a b ha.2 hb.2⟩

theorem zsetWeight_add : ∀ (a b : ZSet) (q : Nat),
    SortedKeys a → SortedKeys b →
    zsetWeight (zsetAdd a b) q = zsetWeight a q + zsetWeight b q
  | [], b, q, _, _ => by simp [zsetAdd, zsetWeight]
  | (_, _) :: _, [], q, _, _ => by simp [zsetAdd, zsetWeight]
  | (k1, w1) :: r1, (k2, w2) :: r2, q, ha, hb => by
      simp only [zsetAdd]
      split
      · rename_i hlt
        by_cases hq1 : (q == k1) = true
        · have heq : q = k1 := eq_of_beq hq1
          subst heq
          have hq2 : q ≠ k2 := by omega
          have hbr2 : zsetWeight r2 q = 0 :=
            zsetWeight_eq_zero_of_strictlyAbove hb (Nat.le_of_lt hlt)
          simp [zsetWeight, hq2, hbr2]
        · have hq1f : (q == k1) = false := by
            cases h : (q == k1) with
            | false => rfl
            | true => exact absurd h hq1
          simp only [zsetWeight, hq1f, Bool.false_eq_true, ↓reduceIte]
          exact zsetWeight_add r1 ((k2, w2) :: r2) q (sortedKeys_of_strictlyAbove ha) hb
      · split
        · rename_i hnotlt hgt
          by_cases hq2 : (q == k2) = true
          · have heq : q = k2 := eq_of_beq hq2
            subst heq
            have hq1 : q ≠ k1 := by omega
            have har1 : zsetWeight r1 q = 0 :=
              zsetWeight_eq_zero_of_strictlyAbove ha (Nat.le_of_lt hgt)
            simp [zsetWeight, hq1, har1]
          · have hq2f : (q == k2) = false := by
              cases h : (q == k2) with
              | false => rfl
              | true => exact absurd h hq2
            simp only [zsetWeight, hq2f, Bool.false_eq_true, ↓reduceIte]
            exact zsetWeight_add ((k1, w1) :: r1) r2 q ha (sortedKeys_of_strictlyAbove hb)
        · rename_i h1 h2
          have heq : k1 = k2 := by omega
          subst heq
          by_cases hq1 : (q == k1) = true
          · have hqeq : q = k1 := eq_of_beq hq1
            subst hqeq
            have har1 : zsetWeight r1 q = 0 :=
              zsetWeight_eq_zero_of_strictlyAbove ha (Nat.le_refl q)
            have hbr2 : zsetWeight r2 q = 0 :=
              zsetWeight_eq_zero_of_strictlyAbove hb (Nat.le_refl q)
            by_cases hnw : (w1 + w2 == 0) = true
            · have hnw0 : w1 + w2 = 0 := eq_of_beq hnw
              simp only [hnw, ↓reduceIte]
              rw [zsetWeight_add r1 r2 q (sortedKeys_of_strictlyAbove ha)
                    (sortedKeys_of_strictlyAbove hb)]
              simp [zsetWeight, har1, hbr2, hnw0]
            · simp [hnw, zsetWeight]
          · have hq1f : (q == k1) = false := by
              cases h : (q == k1) with
              | false => rfl
              | true => exact absurd h hq1
            by_cases hnw : (w1 + w2 == 0) = true
            · simp only [hnw, ↓reduceIte, zsetWeight, hq1f, Bool.false_eq_true]
              exact zsetWeight_add r1 r2 q (sortedKeys_of_strictlyAbove ha)
                (sortedKeys_of_strictlyAbove hb)
            · simp only [hnw, Bool.false_eq_true, ↓reduceIte, zsetWeight, hq1f]
              exact zsetWeight_add r1 r2 q (sortedKeys_of_strictlyAbove ha)
                (sortedKeys_of_strictlyAbove hb)

/-- ZSet subtraction (`a - b = a + (-b)`). -/
def zsetSub (a b : ZSet) : ZSet := zsetAdd a (zsetNeg b)

theorem zsetSub_canonical {a b : ZSet}
    (ha : CanonicalZSet a) (hb : CanonicalZSet b) :
    CanonicalZSet (zsetSub a b) :=
  zsetAdd_canonical ha (zsetNeg_canonical hb)

theorem zsetWeight_sub {a b : ZSet} (ha : SortedKeys a) (hb : SortedKeys b) (q : Nat) :
    zsetWeight (zsetSub a b) q = zsetWeight a q - zsetWeight b q := by
  unfold zsetSub
  rw [zsetWeight_add a (zsetNeg b) q ha (zsetNeg_sorted hb), zsetWeight_neg]
  omega

/-- Z-module scalar multiplication (`c * z`). -/
def zsetScaleAux (c : Int) : ZSet → ZSet
  | [] => []
  | (k, w) :: rest => (k, c * w) :: zsetScaleAux c rest

def zsetScale (c : Int) (z : ZSet) : ZSet :=
  if c == 0 then [] else zsetScaleAux c z

theorem zsetScaleAux_strictlyAbove {lo : Nat} (c : Int) {z : ZSet}
    (h : StrictlyAbove lo z) : StrictlyAbove lo (zsetScaleAux c z) := by
  induction z generalizing lo with
  | nil => trivial
  | cons hd tl ih =>
      rcases hd with ⟨k, w⟩
      exact ⟨h.1, ih h.2⟩

theorem zsetScaleAux_sorted (c : Int) {z : ZSet} (h : SortedKeys z) :
    SortedKeys (zsetScaleAux c z) := by
  cases z with
  | nil => trivial
  | cons hd tl => exact zsetScaleAux_strictlyAbove c h

theorem int_mul_ne_zero {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases Int.mul_eq_zero.mp h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem zsetScaleAux_allNonZero {c : Int} (hc : c ≠ 0) {z : ZSet}
    (hz : AllNonZero z) : AllNonZero (zsetScaleAux c z) := by
  induction z with
  | nil => trivial
  | cons hd tl ih =>
      rcases hd with ⟨k, w⟩
      exact ⟨int_mul_ne_zero hc hz.1, ih hz.2⟩

theorem zsetScale_canonical (c : Int) {z : ZSet} (hz : CanonicalZSet z) :
    CanonicalZSet (zsetScale c z) := by
  unfold zsetScale
  split
  · exact zsetEmpty_canonical
  · rename_i hc
    have hcne : c ≠ 0 := fun h => hc (by simp [h])
    exact ⟨zsetScaleAux_sorted c hz.1, zsetScaleAux_allNonZero hcne hz.2⟩

theorem zsetWeight_scaleAux (c : Int) (z : ZSet) (q : Nat) :
    zsetWeight (zsetScaleAux c z) q = c * zsetWeight z q := by
  induction z with
  | nil => simp [zsetScaleAux, zsetWeight]
  | cons hd tl ih =>
      rcases hd with ⟨k, w⟩
      simp only [zsetScaleAux, zsetWeight]
      split
      · rfl
      · exact ih

theorem zsetWeight_scale (c : Int) (z : ZSet) (q : Nat) :
    zsetWeight (zsetScale c z) q = c * zsetWeight z q := by
  unfold zsetScale
  split
  · rename_i hc
    have hc0 : c = 0 := eq_of_beq hc
    subst hc0
    simp [zsetWeight]
  · exact zsetWeight_scaleAux c z q

/-- DBSP ZSet `distinct`: keeps positive-weight keys at weight `1`, drops `≤ 0`. -/
def zsetDistinct : ZSet → ZSet
  | [] => []
  | (k, w) :: rest =>
      if 0 < w then (k, 1) :: zsetDistinct rest else zsetDistinct rest

theorem zsetDistinct_strictlyAbove {lo : Nat} {z : ZSet}
    (h : StrictlyAbove lo z) : StrictlyAbove lo (zsetDistinct z) := by
  induction z generalizing lo with
  | nil => trivial
  | cons hd tl ih =>
      rcases hd with ⟨k, w⟩
      simp only [zsetDistinct]
      split
      · exact ⟨h.1, ih h.2⟩
      · exact strictlyAbove_weaken h.1 (ih h.2)

theorem zsetDistinct_sorted {z : ZSet} (h : SortedKeys z) :
    SortedKeys (zsetDistinct z) := by
  cases z with
  | nil => trivial
  | cons hd tl =>
      rcases hd with ⟨k, w⟩
      simp only [zsetDistinct]
      split
      · exact zsetDistinct_strictlyAbove h
      · exact sortedKeys_of_strictlyAbove (zsetDistinct_strictlyAbove h)

theorem zsetDistinct_allNonZero (z : ZSet) : AllNonZero (zsetDistinct z) := by
  induction z with
  | nil => trivial
  | cons hd tl ih =>
      rcases hd with ⟨k, w⟩
      simp only [zsetDistinct]
      split
      · exact ⟨by decide, ih⟩
      · exact ih

theorem zsetDistinct_canonical {z : ZSet} (h : CanonicalZSet z) :
    CanonicalZSet (zsetDistinct z) :=
  ⟨zsetDistinct_sorted h.1, zsetDistinct_allNonZero z⟩

theorem zsetWeight_distinct {z : ZSet} (h : SortedKeys z) (q : Nat) :
    zsetWeight (zsetDistinct z) q = if 0 < zsetWeight z q then 1 else 0 := by
  induction z with
  | nil => simp [zsetDistinct, zsetWeight]
  | cons hd tl ih =>
      rcases hd with ⟨k, w⟩
      simp only [zsetDistinct]
      by_cases hqk : (q == k) = true
      · have heq : q = k := eq_of_beq hqk
        subst heq
        have hdtl0 : zsetWeight (zsetDistinct tl) q = 0 :=
          zsetWeight_eq_zero_of_strictlyAbove (zsetDistinct_strictlyAbove h) (Nat.le_refl q)
        split
        · rename_i hwpos
          simp [zsetWeight, hwpos]
        · rename_i hwnotpos
          simp [zsetWeight, hdtl0, hwnotpos]
      · have hqkf : (q == k) = false := by
          cases hcmp : (q == k) with
          | false => rfl
          | true => exact absurd hcmp hqk
        split
        · simp only [zsetWeight, hqkf, Bool.false_eq_true, ↓reduceIte]
          exact ih (sortedKeys_of_strictlyAbove h)
        · simp only [zsetWeight, hqkf, Bool.false_eq_true, ↓reduceIte]
          exact ih (sortedKeys_of_strictlyAbove h)

/-- ZSet key-predicate filter (`zset_filter`). -/
def zsetFilter (p : Nat → Bool) : ZSet → ZSet
  | [] => []
  | (k, w) :: rest =>
      if p k then (k, w) :: zsetFilter p rest else zsetFilter p rest

theorem zsetFilter_strictlyAbove (p : Nat → Bool) {lo : Nat} {z : ZSet}
    (h : StrictlyAbove lo z) : StrictlyAbove lo (zsetFilter p z) := by
  induction z generalizing lo with
  | nil => trivial
  | cons hd tl ih =>
      rcases hd with ⟨k, w⟩
      simp only [zsetFilter]
      split
      · exact ⟨h.1, ih h.2⟩
      · exact strictlyAbove_weaken h.1 (ih h.2)

theorem zsetFilter_sorted (p : Nat → Bool) {z : ZSet} (h : SortedKeys z) :
    SortedKeys (zsetFilter p z) := by
  cases z with
  | nil => trivial
  | cons hd tl =>
      rcases hd with ⟨k, w⟩
      simp only [zsetFilter]
      split
      · exact zsetFilter_strictlyAbove p h
      · exact sortedKeys_of_strictlyAbove (zsetFilter_strictlyAbove p h)

theorem zsetFilter_allNonZero (p : Nat → Bool) {z : ZSet} (h : AllNonZero z) :
    AllNonZero (zsetFilter p z) := by
  induction z with
  | nil => trivial
  | cons hd tl ih =>
      rcases hd with ⟨k, w⟩
      simp only [zsetFilter]
      split
      · exact ⟨h.1, ih h.2⟩
      · exact ih h.2

theorem zsetFilter_canonical (p : Nat → Bool) {z : ZSet} (h : CanonicalZSet z) :
    CanonicalZSet (zsetFilter p z) :=
  ⟨zsetFilter_sorted p h.1, zsetFilter_allNonZero p h.2⟩

theorem zsetWeight_filter (p : Nat → Bool) {z : ZSet} (h : SortedKeys z) (q : Nat) :
    zsetWeight (zsetFilter p z) q = if p q then zsetWeight z q else 0 := by
  induction z with
  | nil => simp [zsetFilter, zsetWeight]
  | cons hd tl ih =>
      rcases hd with ⟨k, w⟩
      simp only [zsetFilter]
      by_cases hqk : (q == k) = true
      · have heq : q = k := eq_of_beq hqk
        subst heq
        have hftl0 : zsetWeight (zsetFilter p tl) q = 0 :=
          zsetWeight_eq_zero_of_strictlyAbove (zsetFilter_strictlyAbove p h) (Nat.le_refl q)
        cases hpk : p q with
        | true => simp [zsetWeight]
        | false => simp [hftl0]
      · have hqkf : (q == k) = false := by
          cases hcmp : (q == k) with
          | false => rfl
          | true => exact absurd hcmp hqk
        split
        · simp only [zsetWeight, hqkf, Bool.false_eq_true, ↓reduceIte]
          exact ih (sortedKeys_of_strictlyAbove h)
        · simp only [zsetWeight, hqkf, Bool.false_eq_true, ↓reduceIte]
          exact ih (sortedKeys_of_strictlyAbove h)

/-- Total signed weight (`zset_count`). -/
def zsetCount : ZSet → Int
  | [] => 0
  | (_, w) :: rest => w + zsetCount rest

theorem zsetCount_empty : zsetCount zsetEmpty = 0 := rfl

theorem zsetCount_neg (z : ZSet) : zsetCount (zsetNeg z) = -(zsetCount z) := by
  induction z with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, w⟩
      simp only [zsetNeg, zsetCount, ih]
      omega

theorem zsetCount_add : ∀ (a b : ZSet),
    zsetCount (zsetAdd a b) = zsetCount a + zsetCount b
  | [], b => by simp [zsetAdd, zsetCount]
  | (_, _) :: _, [] => by simp [zsetAdd, zsetCount]
  | (k1, w1) :: r1, (k2, w2) :: r2 => by
      simp only [zsetAdd]
      split
      · simp only [zsetCount, zsetCount_add r1 ((k2, w2) :: r2)]
        omega
      · split
        · simp only [zsetCount, zsetCount_add ((k1, w1) :: r1) r2]
          omega
        · split
          · rename_i hzero
            have hz : w1 + w2 = 0 := eq_of_beq hzero
            simp only [zsetCount, zsetCount_add r1 r2]
            omega
          · simp only [zsetCount, zsetCount_add r1 r2]
            omega

theorem zsetCount_sub (a b : ZSet) :
    zsetCount (zsetSub a b) = zsetCount a - zsetCount b := by
  unfold zsetSub
  rw [zsetCount_add, zsetCount_neg]
  omega

-- ============================================================================
-- Section 3: Canonical Uniqueness, Decidable Equality & Abelian Group Laws
-- ============================================================================

/-- Extensional ZSet equality: identical integer weight at every key. -/
def ZSetWeightEq (a b : ZSet) : Prop :=
  ∀ k : Nat, zsetWeight a k = zsetWeight b k

/-- Structural decidable Boolean equality on canonical ZSets. -/
def zsetEqBool : ZSet → ZSet → Bool
  | [], [] => true
  | (k1, w1) :: r1, (k2, w2) :: r2 =>
      (k1 == k2) && (w1 == w2) && zsetEqBool r1 r2
  | _, _ => false

theorem zsetEqBool_refl (z : ZSet) : zsetEqBool z z = true := by
  induction z with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, w⟩
      simp [zsetEqBool, ih]

theorem eq_of_zsetEqBool_true : ∀ {a b : ZSet}, zsetEqBool a b = true → a = b
  | [], [], _ => rfl
  | (k1, w1) :: r1, (k2, w2) :: r2, h => by
      simp [zsetEqBool] at h
      have hr : r1 = r2 := eq_of_zsetEqBool_true h.2
      rw [h.1.1, h.1.2, hr]

theorem zsetEqBool_iff_eq (a b : ZSet) : zsetEqBool a b = true ↔ a = b :=
  ⟨eq_of_zsetEqBool_true, fun h => by subst h; exact zsetEqBool_refl a⟩

/-- Fundamental Canonical Uniqueness Theorem: two canonical ZSets with the same
    weight function are structurally identical (`a = b`). -/
theorem canonical_eq_of_weightEq : ∀ {a b : ZSet},
    CanonicalZSet a → CanonicalZSet b → ZSetWeightEq a b → a = b
  | [], [], _, _, _ => rfl
  | [], (k2, w2) :: _, _, hb, hweq => by
      have h0 := hweq k2
      simp [zsetWeight] at h0
      exact absurd h0.symm hb.2.1
  | (k1, w1) :: _, [], ha, _, hweq => by
      have h0 := hweq k1
      simp [zsetWeight] at h0
      exact absurd h0 ha.2.1
  | (k1, w1) :: r1, (k2, w2) :: r2, ha, hb, hweq => by
      by_cases hlt : k1 < k2
      · have h1 := hweq k1
        have hne : k1 ≠ k2 := by omega
        have hr20 : zsetWeight r2 k1 = 0 :=
          zsetWeight_eq_zero_of_strictlyAbove hb.1 (Nat.le_of_lt hlt)
        simp [zsetWeight, hne, hr20] at h1
        exact absurd h1 ha.2.1
      · by_cases hgt : k2 < k1
        · have h2 := hweq k2
          have hne : k2 ≠ k1 := by omega
          have hr10 : zsetWeight r1 k2 = 0 :=
            zsetWeight_eq_zero_of_strictlyAbove ha.1 (Nat.le_of_lt hgt)
          simp [zsetWeight, hne, hr10] at h2
          exact absurd h2.symm hb.2.1
        · have hk : k1 = k2 := by omega
          subst hk
          have hw : w1 = w2 := by
            have h1 := hweq k1
            simp [zsetWeight] at h1
            exact h1
          subst hw
          have htail : ZSetWeightEq r1 r2 := by
            intro q
            by_cases hqk : q = k1
            · subst hqk
              rw [zsetWeight_eq_zero_of_strictlyAbove ha.1 (Nat.le_refl q),
                  zsetWeight_eq_zero_of_strictlyAbove hb.1 (Nat.le_refl q)]
            · have hq := hweq q
              simp [zsetWeight, hqk] at hq
              exact hq
          have hr : r1 = r2 :=
            canonical_eq_of_weightEq (canonical_tail ha) (canonical_tail hb) htail
          rw [hr]

/-- Decidable equality on canonical ZSets is sound and complete wrt weight semantics. -/
theorem zsetEqBool_iff_weightEq {a b : ZSet}
    (ha : CanonicalZSet a) (hb : CanonicalZSet b) :
    zsetEqBool a b = true ↔ ZSetWeightEq a b := by
  constructor
  · intro h k
    have heq := eq_of_zsetEqBool_true h
    rw [heq]
  · intro hweq
    have heq := canonical_eq_of_weightEq ha hb hweq
    subst heq
    exact zsetEqBool_refl a

-- Full Abelian Group & Z-Module Theorems on Canonical ZSets --

theorem zsetAdd_comm {a b : ZSet} (ha : CanonicalZSet a) (hb : CanonicalZSet b) :
    zsetAdd a b = zsetAdd b a := by
  apply canonical_eq_of_weightEq (zsetAdd_canonical ha hb) (zsetAdd_canonical hb ha)
  intro k
  rw [zsetWeight_add a b k ha.1 hb.1, zsetWeight_add b a k hb.1 ha.1]
  omega

theorem zsetAdd_assoc {a b c : ZSet}
    (ha : CanonicalZSet a) (hb : CanonicalZSet b) (hc : CanonicalZSet c) :
    zsetAdd (zsetAdd a b) c = zsetAdd a (zsetAdd b c) := by
  apply canonical_eq_of_weightEq
    (zsetAdd_canonical (zsetAdd_canonical ha hb) hc)
    (zsetAdd_canonical ha (zsetAdd_canonical hb hc))
  intro k
  rw [zsetWeight_add (zsetAdd a b) c k (zsetAdd_sorted a b ha.1 hb.1) hc.1,
      zsetWeight_add a b k ha.1 hb.1,
      zsetWeight_add a (zsetAdd b c) k ha.1 (zsetAdd_sorted b c hb.1 hc.1),
      zsetWeight_add b c k hb.1 hc.1]
  omega

theorem zsetAdd_empty_left (a : ZSet) : zsetAdd zsetEmpty a = a := by
  simp [zsetEmpty, zsetAdd]

theorem zsetAdd_empty_right (a : ZSet) : zsetAdd a zsetEmpty = a := by
  cases a with
  | nil => simp [zsetEmpty, zsetAdd]
  | cons hd tl => rcases hd with ⟨k, w⟩; simp [zsetEmpty, zsetAdd]

theorem zsetAdd_neg_right {a : ZSet} (ha : CanonicalZSet a) :
    zsetAdd a (zsetNeg a) = zsetEmpty := by
  apply canonical_eq_of_weightEq
    (zsetAdd_canonical ha (zsetNeg_canonical ha)) zsetEmpty_canonical
  intro k
  rw [zsetWeight_add a (zsetNeg a) k ha.1 (zsetNeg_sorted ha.1),
      zsetWeight_neg, zsetWeight_empty]
  omega

theorem zsetAdd_neg_left {a : ZSet} (ha : CanonicalZSet a) :
    zsetAdd (zsetNeg a) a = zsetEmpty := by
  rw [zsetAdd_comm (zsetNeg_canonical ha) ha]
  exact zsetAdd_neg_right ha

theorem zsetNeg_neg {a : ZSet} (ha : CanonicalZSet a) :
    zsetNeg (zsetNeg a) = a := by
  apply canonical_eq_of_weightEq (zsetNeg_canonical (zsetNeg_canonical ha)) ha
  intro k
  rw [zsetWeight_neg, zsetWeight_neg]
  omega

theorem zsetNeg_add {a b : ZSet} (ha : CanonicalZSet a) (hb : CanonicalZSet b) :
    zsetNeg (zsetAdd a b) = zsetAdd (zsetNeg a) (zsetNeg b) := by
  apply canonical_eq_of_weightEq
    (zsetNeg_canonical (zsetAdd_canonical ha hb))
    (zsetAdd_canonical (zsetNeg_canonical ha) (zsetNeg_canonical hb))
  intro k
  rw [zsetWeight_neg, zsetWeight_add a b k ha.1 hb.1,
      zsetWeight_add (zsetNeg a) (zsetNeg b) k (zsetNeg_sorted ha.1) (zsetNeg_sorted hb.1),
      zsetWeight_neg, zsetWeight_neg]
  omega

theorem zsetSub_self {a : ZSet} (ha : CanonicalZSet a) :
    zsetSub a a = zsetEmpty :=
  zsetAdd_neg_right ha

theorem zsetSub_add_cancel {a b : ZSet} (ha : CanonicalZSet a) (hb : CanonicalZSet b) :
    zsetAdd (zsetSub a b) b = a := by
  apply canonical_eq_of_weightEq
    (zsetAdd_canonical (zsetSub_canonical ha hb) hb) ha
  intro k
  rw [zsetWeight_add (zsetSub a b) b k (zsetSub_canonical ha hb).1 hb.1,
      zsetWeight_sub ha.1 hb.1 k]
  omega

theorem zsetScale_zero (z : ZSet) : zsetScale 0 z = zsetEmpty := rfl

theorem zsetScale_one {z : ZSet} (hz : CanonicalZSet z) : zsetScale 1 z = z := by
  apply canonical_eq_of_weightEq (zsetScale_canonical 1 hz) hz
  intro k
  rw [zsetWeight_scale]
  omega

theorem zsetScale_add (c : Int) {a b : ZSet}
    (ha : CanonicalZSet a) (hb : CanonicalZSet b) :
    zsetScale c (zsetAdd a b) = zsetAdd (zsetScale c a) (zsetScale c b) := by
  apply canonical_eq_of_weightEq
    (zsetScale_canonical c (zsetAdd_canonical ha hb))
    (zsetAdd_canonical (zsetScale_canonical c ha) (zsetScale_canonical c hb))
  intro k
  rw [zsetWeight_scale, zsetWeight_add a b k ha.1 hb.1,
      zsetWeight_add (zsetScale c a) (zsetScale c b) k
        (zsetScale_canonical c ha).1 (zsetScale_canonical c hb).1,
      zsetWeight_scale, zsetWeight_scale, Int.mul_add]

theorem zsetScale_mul (c1 c2 : Int) {z : ZSet} (hz : CanonicalZSet z) :
    zsetScale (c1 * c2) z = zsetScale c1 (zsetScale c2 z) := by
  apply canonical_eq_of_weightEq
    (zsetScale_canonical (c1 * c2) hz)
    (zsetScale_canonical c1 (zsetScale_canonical c2 hz))
  intro k
  rw [zsetWeight_scale, zsetWeight_scale, zsetWeight_scale, Int.mul_assoc]

theorem zsetDistinct_idempotent {z : ZSet} (hz : CanonicalZSet z) :
    zsetDistinct (zsetDistinct z) = zsetDistinct z := by
  apply canonical_eq_of_weightEq
    (zsetDistinct_canonical (zsetDistinct_canonical hz))
    (zsetDistinct_canonical hz)
  intro k
  rw [zsetWeight_distinct (zsetDistinct_sorted hz.1) k,
      zsetWeight_distinct hz.1 k]
  split <;> decide

theorem zsetFilter_idempotent (p : Nat → Bool) {z : ZSet} (hz : CanonicalZSet z) :
    zsetFilter p (zsetFilter p z) = zsetFilter p z := by
  apply canonical_eq_of_weightEq
    (zsetFilter_canonical p (zsetFilter_canonical p hz))
    (zsetFilter_canonical p hz)
  intro k
  rw [zsetWeight_filter p (zsetFilter_sorted p hz.1) k,
      zsetWeight_filter p hz.1 k]
  cases p k <;> rfl

-- ============================================================================
-- Section 4: Plain `#map(K, #int)` Model & Semantic Separation from `#zset(K)`
-- ============================================================================

/-- Plain `#map(Nat, #int)` retains keys mapped to `0` (no zero-weight pruning). -/
abbrev PMap := List (Nat × Int)

def pmapEmpty : PMap := []

def pmapLookup : PMap → Nat → Option Int
  | [], _ => none
  | (k', v) :: rest, k => if k == k' then some v else pmapLookup rest k

def pmapSet : PMap → Nat → Int → PMap
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v =>
      if k < k' then (k, v) :: (k', v') :: rest
      else if k == k' then (k', v) :: rest
      else (k', v') :: pmapSet rest k v

def pmapEqBool : PMap → PMap → Bool
  | [], [] => true
  | (k1, v1) :: r1, (k2, v2) :: r2 =>
      (k1 == k2) && (v1 == v2) && pmapEqBool r1 r2
  | _, _ => false

theorem pmapSet_strictlyAbove (lo : Nat) (m : PMap) (k : Nat) (v : Int)
    (hm : StrictlyAbove lo m) (hlk : lo < k) :
    StrictlyAbove lo (pmapSet m k v) := by
  induction m generalizing lo with
  | nil => exact ⟨hlk, trivial⟩
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      simp only [pmapSet]
      split
      · rename_i hlt; exact ⟨hlk, hlt, hm.2⟩
      · split
        · exact hm
        · rename_i hnotlt hnoteq
          have hk'lt : k' < k := by
            have hne : k ≠ k' := fun h => hnoteq (by simp [h])
            omega
          exact ⟨hm.1, ih k' hm.2 hk'lt⟩

theorem pmapSet_sorted (m : PMap) (k : Nat) (v : Int) (hm : SortedKeys m) :
    SortedKeys (pmapSet m k v) := by
  cases m with
  | nil => trivial
  | cons hd tl =>
      rcases hd with ⟨k', v'⟩
      simp only [pmapSet]
      split
      · rename_i hlt; exact ⟨hlt, hm⟩
      · split
        · exact hm
        · rename_i hnotlt hnoteq
          have hk'lt : k' < k := by
            have hne : k ≠ k' := fun h => hnoteq (by simp [h])
            omega
          exact pmapSet_strictlyAbove k' tl k v hm hk'lt

theorem zset_zero_insert_eq_empty (k : Nat) :
    zsetInsert zsetEmpty k 0 = zsetEmpty := rfl

theorem pmap_zero_set_ne_empty (k : Nat) :
    pmapSet pmapEmpty k 0 ≠ pmapEmpty := by
  intro h; cases h

theorem zset_cancel_eq_empty (k : Nat) :
    zsetAdd (zsetInsert zsetEmpty k 1) (zsetInsert zsetEmpty k (-1)) = zsetEmpty := by
  simp [zsetInsert, zsetEmpty, zsetAdd]

/-- Semantic Separation Theorem: inserting `(k, 0)` into an empty ZSet equals
    `zsetEmpty` under `zsetEqBool`, whereas setting `(k, 0)` in an empty plain
    `#map` is NOT equal to `pmapEmpty` under `pmapEqBool`. Therefore `#zset(K)`
    and `#map(K, #int)` have incompatible equality semantics and MUST remain
    distinct static types. -/
theorem zset_vs_map_eq_divergence (k : Nat) :
    zsetEqBool (zsetInsert zsetEmpty k 0) zsetEmpty = true ∧
    pmapEqBool (pmapSet pmapEmpty k 0) pmapEmpty = false := by
  exact ⟨rfl, rfl⟩

-- ============================================================================
-- Section 5: Runtime Heap, Perceus RC & Elimination of `s1_zset_is_tracked`
-- ============================================================================

/-- Heap-allocated objects tracked by Perceus RC. -/
inductive HeapObj where
  | objZSet (z : ZSet) (rc : Nat)
  | objMap  (m : PMap) (rc : Nat)
  deriving Repr, DecidableEq

/-- Functional heap mapping addresses to `HeapObj`, plus fresh allocation counter. -/
structure Heap where
  nextAddr : Nat
  store    : Nat → Option HeapObj

def emptyHeap : Heap := ⟨4096, fun _ => none⟩

def heapUpdate (h : Heap) (a : Nat) (o : Option HeapObj) : Heap :=
  ⟨h.nextAddr, fun x => if x == a then o else h.store x⟩

def heapAllocZSet (h : Heap) (z : ZSet) : Nat × Heap :=
  let a := h.nextAddr
  (a, ⟨a + 8, fun x => if x == a then some (.objZSet z 1) else h.store x⟩)

def heapAllocMap (h : Heap) (m : PMap) : Nat × Heap :=
  let a := h.nextAddr
  (a, ⟨a + 8, fun x => if x == a then some (.objMap m 1) else h.store x⟩)

def heapRcDup (h : Heap) (a : Nat) : Heap :=
  match h.store a with
  | some (.objZSet z rc) => heapUpdate h a (some (.objZSet z (rc + 1)))
  | some (.objMap m rc)  => heapUpdate h a (some (.objMap m (rc + 1)))
  | none => h

def heapRcDrop (h : Heap) (a : Nat) : Heap :=
  match h.store a with
  | some (.objZSet z rc) =>
      if rc ≤ 1 then heapUpdate h a none
      else heapUpdate h a (some (.objZSet z (rc - 1)))
  | some (.objMap m rc) =>
      if rc ≤ 1 then heapUpdate h a none
      else heapUpdate h a (some (.objMap m (rc - 1)))
  | none => h

def heapRcOf (h : Heap) (a : Nat) : Option Nat :=
  match h.store a with
  | some (.objZSet _ rc) => some rc
  | some (.objMap _ rc)  => some rc
  | none => none

/-- Legacy pointer-sniffing table `g_zset_tab` and `s1_zset_is_tracked(int64_t p)`
    matching `zed/selfhost/stage1_driver/rt_shim.c:1016`. -/
def s1ZSetIsTracked (tab : List Nat) (w : Int) : Bool :=
  match w with
  | Int.ofNat n => tab.any (fun a => a == n)
  | Int.negSucc _ => false

/-- Legacy `s1_int_add_bi_slow` (`rt_shim.c:9109`): sniffs both operands in
    `g_zset_tab`; aborts (`none`) if exactly one is tracked and the other is `≠ 0`. -/
def legacyIntAdd (h : Heap) (tab : List Nat) (a b : Int) : Option (Int × Heap × List Nat) :=
  let az := s1ZSetIsTracked tab a
  let bz := s1ZSetIsTracked tab b
  if az || bz then
    if (az || a == 0) && (bz || b == 0) then
      let za := match a with
        | Int.ofNat pa => match h.store pa with
            | some (.objZSet z _) => z
            | _ => zsetEmpty
        | Int.negSucc _ => zsetEmpty
      let zb := match b with
        | Int.ofNat pb => match h.store pb with
            | some (.objZSet z _) => z
            | _ => zsetEmpty
        | Int.negSucc _ => zsetEmpty
      let (outAddr, h') := heapAllocZSet h (zsetAdd za zb)
      some (Int.ofNat outAddr, h', outAddr :: tab)
    else
      none  -- abort: "zed-s1-rt: invalid `+` between ZSet and non-ZSet"
  else
    some (a + b, h, tab)

/-- Legacy `s1_int_dup_slow` (`rt_shim.c:8644`): sniffs `v` in `g_zset_tab` and
    increments heap RC on a false-positive integer/address collision! -/
def legacyIntDup (h : Heap) (tab : List Nat) (v : Int) : Heap :=
  if s1ZSetIsTracked tab v then
    match v with
    | Int.ofNat a => heapRcDup h a
    | Int.negSucc _ => h
  else
    h

/-- C48/S62 static-tag RC operations: completely eliminate `s1_zset_is_tracked`. -/
def staticRcDup (ty : S1Type) (w : Int) (h : Heap) : Heap :=
  match ty with
  | .tZSet _ | .tMap _ _ =>
      match w with
      | Int.ofNat a => heapRcDup h a
      | Int.negSucc _ => h
  | _ => h

def staticRcDrop (ty : S1Type) (w : Int) (h : Heap) : Heap :=
  match ty with
  | .tZSet _ | .tMap _ _ =>
      match w with
      | Int.ofNat a => heapRcDrop h a
      | Int.negSucc _ => h
  | _ => h

/-- C48/S62 static-tag `zsetSub` with Perceus temporary drop (`rt_shim.c:9151`):
    allocates `nb = negate b`, computes `out = add a nb`, drops `nb`, returns `out`. -/
def staticZSetSub (h : Heap) (pa pb : Nat) : Option (Nat × Heap) :=
  match h.store pa, h.store pb with
  | some (.objZSet za _), some (.objZSet zb _) =>
      let (pnb, h1) := heapAllocZSet h (zsetNeg zb)
      let (pout, h2) := heapAllocZSet h1 (zsetAdd za (zsetNeg zb))
      let h3 := staticRcDrop (.tZSet .tInt) (Int.ofNat pnb) h2
      some (pout, h3)
  | _, _ => none

theorem static_int_dup_noop (w : Int) (h : Heap) :
    staticRcDup .tInt w h = h := rfl

theorem static_int_drop_noop (w : Int) (h : Heap) :
    staticRcDrop .tInt w h = h := rfl

theorem static_zset_dup_inc (k : S1Type) (a : Nat) (z : ZSet) (rc : Nat) (h : Heap)
    (hs : h.store a = some (.objZSet z rc)) :
    heapRcOf (staticRcDup (.tZSet k) (Int.ofNat a) h) a = some (rc + 1) := by
  simp [staticRcDup, heapRcDup, hs, heapRcOf, heapUpdate]

theorem static_zset_drop_dec (k : S1Type) (a : Nat) (z : ZSet) (rc : Nat) (h : Heap)
    (hs : h.store a = some (.objZSet z (rc + 2))) :
    heapRcOf (staticRcDrop (.tZSet k) (Int.ofNat a) h) a = some (rc + 1) := by
  simp [staticRcDrop, heapRcDrop, hs, heapRcOf, heapUpdate]

theorem static_zset_drop_free (k : S1Type) (a : Nat) (z : ZSet) (h : Heap)
    (hs : h.store a = some (.objZSet z 1)) :
    (staticRcDrop (.tZSet k) (Int.ofNat a) h).store a = none := by
  simp [staticRcDrop, heapRcDrop, hs, heapUpdate]

/-- RC Balance Theorem for `staticZSetSub`: the temporary negated ZSet is freed
    and every pre-existing live address `< h.nextAddr` keeps its exact object & RC. -/
theorem static_zset_sub_preserves_existing_rc
    (h : Heap) (pa pb x : Nat) (za zb : ZSet) (rca rcb : Nat)
    (hpa : h.store pa = some (.objZSet za rca))
    (hpb : h.store pb = some (.objZSet zb rcb))
    (hx : x < h.nextAddr) :
    ∃ pout h', staticZSetSub h pa pb = some (pout, h') ∧
      h'.store x = h.store x ∧
      h'.store pout = some (.objZSet (zsetSub za zb) 1) := by
  refine ⟨h.nextAddr + 8,
    staticRcDrop (.tZSet .tInt) (Int.ofNat h.nextAddr)
      (heapAllocZSet (heapAllocZSet h (zsetNeg zb)).2 (zsetAdd za (zsetNeg zb))).2,
    ?_, ?_, ?_⟩
  · simp [staticZSetSub, hpa, hpb, heapAllocZSet]
  · have hne1 : x ≠ h.nextAddr := by omega
    have hne2 : x ≠ h.nextAddr + 8 := by omega
    simp [staticRcDrop, heapRcDrop, heapAllocZSet, heapUpdate, hne1, hne2]
  · simp [staticRcDrop, heapRcDrop, heapAllocZSet, heapUpdate, zsetSub]

/-- Constructive Counterexample (`legacy_int_ptr_collision_bug`):
    When a live ZSet resides at heap address `4096` and user code computes
    plain integer addition `4096 + 5` or duplicates plain integer `4096`:
    - `s1ZSetIsTracked [4096] 4096 = true` (false positive!),
    - `legacyIntAdd` aborts (`none`),
    - `legacyIntDup` corrupts the live ZSet's RC from `1` to `2` (memory leak!),
    - whereas C48/S62 static-tag dispatch computes `4096 + 5 = 4101` and leaves
      the ZSet's RC completely untouched at `1`. -/
theorem legacy_int_ptr_collision_bug :
    let (zAddr, h1) := heapAllocZSet emptyHeap (zsetInsert zsetEmpty 1 3)
    let tab := [zAddr]
    s1ZSetIsTracked tab (Int.ofNat zAddr) = true ∧
    legacyIntAdd h1 tab (Int.ofNat zAddr) 5 = none ∧
    heapRcOf (legacyIntDup h1 tab (Int.ofNat zAddr)) zAddr = some 2 ∧
    (Int.ofNat zAddr + 5 : Int) = 4101 ∧
    heapRcOf (staticRcDup .tInt (Int.ofNat zAddr) h1) zAddr = some 1 := by
  decide

-- ============================================================================
-- Section 6: Source AST, Static Typechecker, Lowering & End-to-End Soundness
-- ============================================================================

/-- Stage 1 expression AST covering `#int`, `#bool`, `#zset`, and `#map`. -/
inductive Expr where
  | eInt          (n : Int)
  | eBool         (b : Bool)
  | eZSetEmpty
  | eZSetInsert   (e : Expr) (k : Nat) (w : Int)
  | eZSetDistinct (e : Expr)
  | eZSetCount    (e : Expr)
  | eMapEmpty
  | eMapSet       (e : Expr) (k : Nat) (v : Int)
  | eAdd          (a b : Expr)
  | eSub          (a b : Expr)
  | eNeg          (a : Expr)
  | eMul          (a b : Expr)
  | eEq           (a b : Expr)
  | eLt           (a b : Expr)
  deriving Repr, DecidableEq

/-- C48/S62 static typechecker: enforces `#zset(#int)` distinct from `#map(#int, #int)`
    and `#int`, statically rejecting cross-type arithmetic/equality and invalid ZSet ops. -/
def inferType : Expr → Option S1Type
  | .eInt _ => some .tInt
  | .eBool _ => some .tBool
  | .eZSetEmpty => some (.tZSet .tInt)
  | .eZSetInsert e _ _ =>
      match inferType e with
      | some (.tZSet k) => some (.tZSet k)
      | _ => none
  | .eZSetDistinct e =>
      match inferType e with
      | some (.tZSet k) => some (.tZSet k)
      | _ => none
  | .eZSetCount e =>
      match inferType e with
      | some (.tZSet _) => some .tInt
      | _ => none
  | .eMapEmpty => some (.tMap .tInt .tInt)
  | .eMapSet e _ _ =>
      match inferType e with
      | some (.tMap k v) => some (.tMap k v)
      | _ => none
  | .eAdd a b =>
      match inferType a, inferType b with
      | some .tInt, some .tInt => some .tInt
      | some (.tZSet k1), some (.tZSet k2) =>
          if k1.beq k2 then some (.tZSet k1) else none
      | _, _ => none
  | .eSub a b =>
      match inferType a, inferType b with
      | some .tInt, some .tInt => some .tInt
      | some (.tZSet k1), some (.tZSet k2) =>
          if k1.beq k2 then some (.tZSet k1) else none
      | _, _ => none
  | .eNeg a =>
      match inferType a with
      | some .tInt => some .tInt
      | some (.tZSet k) => some (.tZSet k)
      | _ => none
  | .eMul a b =>
      match inferType a, inferType b with
      | some .tInt, some .tInt => some .tInt
      | _, _ => none
  | .eEq a b =>
      match inferType a, inferType b with
      | some .tInt, some .tInt => some .tBool
      | some .tBool, some .tBool => some .tBool
      | some (.tZSet k1), some (.tZSet k2) =>
          if k1.beq k2 then some .tBool else none
      | some (.tMap k1 v1), some (.tMap k2 v2) =>
          if k1.beq k2 && v1.beq v2 then some .tBool else none
      | _, _ => none
  | .eLt a b =>
      match inferType a, inferType b with
      | some .tInt, some .tInt => some .tBool
      | _, _ => none

/-- Runtime value domain for denotational & operational evaluation. -/
inductive Val where
  | vInt  (n : Int)
  | vBool (b : Bool)
  | vZSet (z : ZSet)
  | vMap  (m : PMap)
  deriving Repr, DecidableEq

/-- Value-type relation enforcing `CanonicalZSet` on every `#zset` value and
    `SortedKeys` on every `#map` value. -/
def HasTypeVal : Val → S1Type → Prop
  | .vInt _, .tInt => True
  | .vBool _, .tBool => True
  | .vZSet z, .tZSet _ => CanonicalZSet z
  | .vMap m, .tMap _ _ => SortedKeys m
  | _, _ => False

/-- Lowered IR with explicit static-tag opcodes (`irIntAdd`, `irZSetAdd`, ...)
    versus legacy pointer-sniffing opcodes (`irSniffAdd`, `irSniffSub`, ...). -/
inductive LowerIr where
  | irInt          (n : Int)
  | irBool         (b : Bool)
  | irZSetEmpty
  | irZSetInsert   (e : LowerIr) (k : Nat) (w : Int)
  | irZSetDistinct (e : LowerIr)
  | irZSetCount    (e : LowerIr)
  | irMapEmpty
  | irMapSet       (e : LowerIr) (k : Nat) (v : Int)
  -- C48/S62 static-tag dispatched ops (zero `s1_zset_is_tracked` calls)
  | irIntAdd       (a b : LowerIr)
  | irZSetAdd      (a b : LowerIr)
  | irIntSub       (a b : LowerIr)
  | irZSetSub      (a b : LowerIr)
  | irIntNeg       (a : LowerIr)
  | irZSetNeg      (a : LowerIr)
  | irIntMul       (a b : LowerIr)
  | irIntEq        (a b : LowerIr)
  | irBoolEq       (a b : LowerIr)
  | irZSetEq       (a b : LowerIr)
  | irMapEq        (a b : LowerIr)
  | irIntLt        (a b : LowerIr)
  -- Legacy pointer-sniffing ops (representing pre-C48 `s1_int_*_bi_slow`)
  | irSniffAdd     (a b : LowerIr)
  | irSniffSub     (a b : LowerIr)
  | irSniffNeg     (a : LowerIr)
  | irSniffEq      (a b : LowerIr)
  deriving Repr, DecidableEq

/-- Counts how many runtime `s1_zset_is_tracked` pointer-sniffing ops appear in an IR tree. -/
def sniffCount : LowerIr → Nat
  | .irInt _ | .irBool _ | .irZSetEmpty | .irMapEmpty => 0
  | .irZSetInsert e _ _ | .irZSetDistinct e | .irZSetCount e
  | .irMapSet e _ _ | .irIntNeg e | .irZSetNeg e => sniffCount e
  | .irIntAdd a b | .irZSetAdd a b | .irIntSub a b | .irZSetSub a b
  | .irIntMul a b | .irIntEq a b | .irBoolEq a b | .irZSetEq a b
  | .irMapEq a b | .irIntLt a b => sniffCount a + sniffCount b
  | .irSniffAdd a b | .irSniffSub a b | .irSniffEq a b => 1 + sniffCount a + sniffCount b
  | .irSniffNeg a => 1 + sniffCount a

/-- C48/S62 type-directed static lowering: emits only static-tag ops, never `irSniff*`. -/
def lowerStatic : Expr → Option (S1Type × LowerIr)
  | .eInt n => some (.tInt, .irInt n)
  | .eBool b => some (.tBool, .irBool b)
  | .eZSetEmpty => some (.tZSet .tInt, .irZSetEmpty)
  | .eZSetInsert e k w =>
      match lowerStatic e with
      | some (.tZSet kt, ie) => some (.tZSet kt, .irZSetInsert ie k w)
      | _ => none
  | .eZSetDistinct e =>
      match lowerStatic e with
      | some (.tZSet kt, ie) => some (.tZSet kt, .irZSetDistinct ie)
      | _ => none
  | .eZSetCount e =>
      match lowerStatic e with
      | some (.tZSet _, ie) => some (.tInt, .irZSetCount ie)
      | _ => none
  | .eMapEmpty => some (.tMap .tInt .tInt, .irMapEmpty)
  | .eMapSet e k v =>
      match lowerStatic e with
      | some (.tMap kt vt, ie) => some (.tMap kt vt, .irMapSet ie k v)
      | _ => none
  | .eAdd a b =>
      match lowerStatic a, lowerStatic b with
      | some (.tInt, ia), some (.tInt, ib) => some (.tInt, .irIntAdd ia ib)
      | some (.tZSet k1, ia), some (.tZSet k2, ib) =>
          if k1.beq k2 then some (.tZSet k1, .irZSetAdd ia ib) else none
      | _, _ => none
  | .eSub a b =>
      match lowerStatic a, lowerStatic b with
      | some (.tInt, ia), some (.tInt, ib) => some (.tInt, .irIntSub ia ib)
      | some (.tZSet k1, ia), some (.tZSet k2, ib) =>
          if k1.beq k2 then some (.tZSet k1, .irZSetSub ia ib) else none
      | _, _ => none
  | .eNeg a =>
      match lowerStatic a with
      | some (.tInt, ia) => some (.tInt, .irIntNeg ia)
      | some (.tZSet k, ia) => some (.tZSet k, .irZSetNeg ia)
      | _ => none
  | .eMul a b =>
      match lowerStatic a, lowerStatic b with
      | some (.tInt, ia), some (.tInt, ib) => some (.tInt, .irIntMul ia ib)
      | _, _ => none
  | .eEq a b =>
      match lowerStatic a, lowerStatic b with
      | some (.tInt, ia), some (.tInt, ib) => some (.tBool, .irIntEq ia ib)
      | some (.tBool, ia), some (.tBool, ib) => some (.tBool, .irBoolEq ia ib)
      | some (.tZSet k1, ia), some (.tZSet k2, ib) =>
          if k1.beq k2 then some (.tBool, .irZSetEq ia ib) else none
      | some (.tMap k1 v1, ia), some (.tMap k2 v2, ib) =>
          if k1.beq k2 && v1.beq v2 then some (.tBool, .irMapEq ia ib) else none
      | _, _ => none
  | .eLt a b =>
      match lowerStatic a, lowerStatic b with
      | some (.tInt, ia), some (.tInt, ib) => some (.tBool, .irIntLt ia ib)
      | _, _ => none

/-- Legacy lowering (pre-C48): lowers `+`, `-`, unary `-`, `==` to runtime sniffers. -/
def lowerLegacy : Expr → LowerIr
  | .eInt n => .irInt n
  | .eBool b => .irBool b
  | .eZSetEmpty => .irZSetEmpty
  | .eZSetInsert e k w => .irZSetInsert (lowerLegacy e) k w
  | .eZSetDistinct e => .irZSetDistinct (lowerLegacy e)
  | .eZSetCount e => .irZSetCount (lowerLegacy e)
  | .eMapEmpty => .irMapEmpty
  | .eMapSet e k v => .irMapSet (lowerLegacy e) k v
  | .eAdd a b => .irSniffAdd (lowerLegacy a) (lowerLegacy b)
  | .eSub a b => .irSniffSub (lowerLegacy a) (lowerLegacy b)
  | .eNeg a => .irSniffNeg (lowerLegacy a)
  | .eMul a b => .irIntMul (lowerLegacy a) (lowerLegacy b)
  | .eEq a b => .irSniffEq (lowerLegacy a) (lowerLegacy b)
  | .eLt a b => .irIntLt (lowerLegacy a) (lowerLegacy b)

/-- Operational evaluator for `LowerIr` (covers both static-tag and legacy sniff ops). -/
def evalIr : LowerIr → Option Val
  | .irInt n => some (.vInt n)
  | .irBool b => some (.vBool b)
  | .irZSetEmpty => some (.vZSet zsetEmpty)
  | .irZSetInsert e k w =>
      match evalIr e with
      | some (.vZSet z) => some (.vZSet (zsetInsert z k w))
      | _ => none
  | .irZSetDistinct e =>
      match evalIr e with
      | some (.vZSet z) => some (.vZSet (zsetDistinct z))
      | _ => none
  | .irZSetCount e =>
      match evalIr e with
      | some (.vZSet z) => some (.vInt (zsetCount z))
      | _ => none
  | .irMapEmpty => some (.vMap pmapEmpty)
  | .irMapSet e k v =>
      match evalIr e with
      | some (.vMap m) => some (.vMap (pmapSet m k v))
      | _ => none
  | .irIntAdd a b =>
      match evalIr a, evalIr b with
      | some (.vInt x), some (.vInt y) => some (.vInt (x + y))
      | _, _ => none
  | .irZSetAdd a b =>
      match evalIr a, evalIr b with
      | some (.vZSet x), some (.vZSet y) => some (.vZSet (zsetAdd x y))
      | _, _ => none
  | .irIntSub a b =>
      match evalIr a, evalIr b with
      | some (.vInt x), some (.vInt y) => some (.vInt (x - y))
      | _, _ => none
  | .irZSetSub a b =>
      match evalIr a, evalIr b with
      | some (.vZSet x), some (.vZSet y) => some (.vZSet (zsetSub x y))
      | _, _ => none
  | .irIntNeg a =>
      match evalIr a with
      | some (.vInt x) => some (.vInt (-x))
      | _ => none
  | .irZSetNeg a =>
      match evalIr a with
      | some (.vZSet x) => some (.vZSet (zsetNeg x))
      | _ => none
  | .irIntMul a b =>
      match evalIr a, evalIr b with
      | some (.vInt x), some (.vInt y) => some (.vInt (x * y))
      | _, _ => none
  | .irIntEq a b =>
      match evalIr a, evalIr b with
      | some (.vInt x), some (.vInt y) => some (.vBool (x == y))
      | _, _ => none
  | .irBoolEq a b =>
      match evalIr a, evalIr b with
      | some (.vBool x), some (.vBool y) => some (.vBool (x == y))
      | _, _ => none
  | .irZSetEq a b =>
      match evalIr a, evalIr b with
      | some (.vZSet x), some (.vZSet y) => some (.vBool (zsetEqBool x y))
      | _, _ => none
  | .irMapEq a b =>
      match evalIr a, evalIr b with
      | some (.vMap x), some (.vMap y) => some (.vBool (pmapEqBool x y))
      | _, _ => none
  | .irIntLt a b =>
      match evalIr a, evalIr b with
      | some (.vInt x), some (.vInt y) => some (.vBool (decide (x < y)))
      | _, _ => none
  | .irSniffAdd a b =>
      match evalIr a, evalIr b with
      | some (.vInt x), some (.vInt y) => some (.vInt (x + y))
      | some (.vZSet x), some (.vZSet y) => some (.vZSet (zsetAdd x y))
      | _, _ => none
  | .irSniffSub a b =>
      match evalIr a, evalIr b with
      | some (.vInt x), some (.vInt y) => some (.vInt (x - y))
      | some (.vZSet x), some (.vZSet y) => some (.vZSet (zsetSub x y))
      | _, _ => none
  | .irSniffNeg a =>
      match evalIr a with
      | some (.vInt x) => some (.vInt (-x))
      | some (.vZSet x) => some (.vZSet (zsetNeg x))
      | _ => none
  | .irSniffEq a b =>
      match evalIr a, evalIr b with
      | some (.vInt x), some (.vInt y) => some (.vBool (x == y))
      | some (.vBool x), some (.vBool y) => some (.vBool (x == y))
      | some (.vZSet x), some (.vZSet y) => some (.vBool (zsetEqBool x y))
      | some (.vMap x), some (.vMap y) => some (.vBool (pmapEqBool x y))
      | _, _ => none

/-- Theorem: `lowerStatic` succeeds on `e` with type `ty` iff `inferType e = some ty`. -/
theorem lowerStatic_type_agree (e : Expr) :
    (lowerStatic e).map Prod.fst = inferType e := by
  induction e with
  | eInt _ | eBool _ | eZSetEmpty | eMapEmpty => rfl
  | eZSetInsert e k w ih =>
      simp only [lowerStatic, inferType]
      cases h : lowerStatic e with
      | none => rw [h] at ih; simp at ih; rw [← ih]; rfl
      | some p =>
          rcases p with ⟨ty, ie⟩
          rw [h] at ih; simp at ih; rw [← ih]
          cases ty <;> rfl
  | eZSetDistinct e ih =>
      simp only [lowerStatic, inferType]
      cases h : lowerStatic e with
      | none => rw [h] at ih; simp at ih; rw [← ih]; rfl
      | some p =>
          rcases p with ⟨ty, ie⟩
          rw [h] at ih; simp at ih; rw [← ih]
          cases ty <;> rfl
  | eZSetCount e ih =>
      simp only [lowerStatic, inferType]
      cases h : lowerStatic e with
      | none => rw [h] at ih; simp at ih; rw [← ih]; rfl
      | some p =>
          rcases p with ⟨ty, ie⟩
          rw [h] at ih; simp at ih; rw [← ih]
          cases ty <;> rfl
  | eMapSet e k v ih =>
      simp only [lowerStatic, inferType]
      cases h : lowerStatic e with
      | none => rw [h] at ih; simp at ih; rw [← ih]; rfl
      | some p =>
          rcases p with ⟨ty, ie⟩
          rw [h] at ih; simp at ih; rw [← ih]
          cases ty <;> rfl
  | eAdd a b iha ihb =>
      simp only [lowerStatic, inferType]
      cases ha : lowerStatic a with
      | none => rw [ha] at iha; simp at iha; rw [← iha]; rfl
      | some pa =>
          rcases pa with ⟨ta, ia⟩
          rw [ha] at iha; simp at iha; rw [← iha]
          cases hb : lowerStatic b with
          | none =>
              rw [hb] at ihb; simp at ihb; rw [← ihb]
              cases ta <;> rfl
          | some pb =>
              rcases pb with ⟨tb, ib⟩
              rw [hb] at ihb; simp at ihb; rw [← ihb]
              cases ta <;> cases tb <;> simp
  | eSub a b iha ihb =>
      simp only [lowerStatic, inferType]
      cases ha : lowerStatic a with
      | none => rw [ha] at iha; simp at iha; rw [← iha]; rfl
      | some pa =>
          rcases pa with ⟨ta, ia⟩
          rw [ha] at iha; simp at iha; rw [← iha]
          cases hb : lowerStatic b with
          | none =>
              rw [hb] at ihb; simp at ihb; rw [← ihb]
              cases ta <;> rfl
          | some pb =>
              rcases pb with ⟨tb, ib⟩
              rw [hb] at ihb; simp at ihb; rw [← ihb]
              cases ta <;> cases tb <;> simp
  | eNeg a iha =>
      simp only [lowerStatic, inferType]
      cases ha : lowerStatic a with
      | none => rw [ha] at iha; simp at iha; rw [← iha]; rfl
      | some pa =>
          rcases pa with ⟨ta, ia⟩
          rw [ha] at iha; simp at iha; rw [← iha]
          cases ta <;> rfl
  | eMul a b iha ihb =>
      simp only [lowerStatic, inferType]
      cases ha : lowerStatic a with
      | none => rw [ha] at iha; simp at iha; rw [← iha]; rfl
      | some pa =>
          rcases pa with ⟨ta, ia⟩
          rw [ha] at iha; simp at iha; rw [← iha]
          cases hb : lowerStatic b with
          | none =>
              rw [hb] at ihb; simp at ihb; rw [← ihb]
              cases ta <;> rfl
          | some pb =>
              rcases pb with ⟨tb, ib⟩
              rw [hb] at ihb; simp at ihb; rw [← ihb]
              cases ta <;> cases tb <;> rfl
  | eEq a b iha ihb =>
      simp only [lowerStatic, inferType]
      cases ha : lowerStatic a with
      | none => rw [ha] at iha; simp at iha; rw [← iha]; rfl
      | some pa =>
          rcases pa with ⟨ta, ia⟩
          rw [ha] at iha; simp at iha; rw [← iha]
          cases hb : lowerStatic b with
          | none =>
              rw [hb] at ihb; simp at ihb; rw [← ihb]
              cases ta <;> rfl
          | some pb =>
              rcases pb with ⟨tb, ib⟩
              rw [hb] at ihb; simp at ihb; rw [← ihb]
              cases ta <;> cases tb <;> simp
  | eLt a b iha ihb =>
      simp only [lowerStatic, inferType]
      cases ha : lowerStatic a with
      | none => rw [ha] at iha; simp at iha; rw [← iha]; rfl
      | some pa =>
          rcases pa with ⟨ta, ia⟩
          rw [ha] at iha; simp at iha; rw [← iha]
          cases hb : lowerStatic b with
          | none =>
              rw [hb] at ihb; simp at ihb; rw [← ihb]
              cases ta <;> rfl
          | some pb =>
              rcases pb with ⟨tb, ib⟩
              rw [hb] at ihb; simp at ihb; rw [← ihb]
              cases ta <;> cases tb <;> rfl

/-- Zero-Sniffing Theorem: EVERY statically lowered IR program contains ZERO
    `s1_zset_is_tracked` pointer-sniffing operations (`sniffCount ir = 0`). -/
theorem lowerStatic_zero_sniff : ∀ (e : Expr) (ty : S1Type) (ir : LowerIr),
    lowerStatic e = some (ty, ir) → sniffCount ir = 0
  | .eInt _, _, _, h => by cases h; rfl
  | .eBool _, _, _, h => by cases h; rfl
  | .eZSetEmpty, _, _, h => by cases h; rfl
  | .eMapEmpty, _, _, h => by cases h; rfl
  | .eZSetInsert e k w, ty, ir, h => by
      simp only [lowerStatic] at h
      cases he : lowerStatic e with
      | none => rw [he] at h; cases h
      | some p =>
          rcases p with ⟨te, ie⟩
          rw [he] at h
          cases te <;> simp at h
          rcases h with ⟨_, rfl⟩
          exact lowerStatic_zero_sniff e _ ie he
  | .eZSetDistinct e, ty, ir, h => by
      simp only [lowerStatic] at h
      cases he : lowerStatic e with
      | none => rw [he] at h; cases h
      | some p =>
          rcases p with ⟨te, ie⟩
          rw [he] at h
          cases te <;> simp at h
          rcases h with ⟨_, rfl⟩
          exact lowerStatic_zero_sniff e _ ie he
  | .eZSetCount e, ty, ir, h => by
      simp only [lowerStatic] at h
      cases he : lowerStatic e with
      | none => rw [he] at h; cases h
      | some p =>
          rcases p with ⟨te, ie⟩
          rw [he] at h
          cases te <;> simp at h
          rcases h with ⟨_, rfl⟩
          exact lowerStatic_zero_sniff e _ ie he
  | .eMapSet e k v, ty, ir, h => by
      simp only [lowerStatic] at h
      cases he : lowerStatic e with
      | none => rw [he] at h; cases h
      | some p =>
          rcases p with ⟨te, ie⟩
          rw [he] at h
          cases te <;> simp at h
          rcases h with ⟨_, rfl⟩
          exact lowerStatic_zero_sniff e _ ie he
  | .eAdd a b, ty, ir, h => by
      simp only [lowerStatic] at h
      cases ha : lowerStatic a with
      | none => rw [ha] at h; cases h
      | some pa =>
          rcases pa with ⟨ta, ia⟩
          rw [ha] at h
          cases hb : lowerStatic b with
          | none => rw [hb] at h; cases ta <;> cases h
          | some pb =>
              rcases pb with ⟨tb, ib⟩
              rw [hb] at h
              have hsa := lowerStatic_zero_sniff a ta ia ha
              have hsb := lowerStatic_zero_sniff b tb ib hb
              cases ta <;> cases tb <;> simp at h
              · rcases h with ⟨_, rfl⟩; simp [sniffCount, hsa, hsb]
              · rcases h with ⟨_, _, rfl⟩; simp [sniffCount, hsa, hsb]
  | .eSub a b, ty, ir, h => by
      simp only [lowerStatic] at h
      cases ha : lowerStatic a with
      | none => rw [ha] at h; cases h
      | some pa =>
          rcases pa with ⟨ta, ia⟩
          rw [ha] at h
          cases hb : lowerStatic b with
          | none => rw [hb] at h; cases ta <;> cases h
          | some pb =>
              rcases pb with ⟨tb, ib⟩
              rw [hb] at h
              have hsa := lowerStatic_zero_sniff a ta ia ha
              have hsb := lowerStatic_zero_sniff b tb ib hb
              cases ta <;> cases tb <;> simp at h
              · rcases h with ⟨_, rfl⟩; simp [sniffCount, hsa, hsb]
              · rcases h with ⟨_, _, rfl⟩; simp [sniffCount, hsa, hsb]
  | .eNeg a, ty, ir, h => by
      simp only [lowerStatic] at h
      cases ha : lowerStatic a with
      | none => rw [ha] at h; cases h
      | some pa =>
          rcases pa with ⟨ta, ia⟩
          rw [ha] at h
          have hsa := lowerStatic_zero_sniff a ta ia ha
          cases ta <;> simp at h
          · rcases h with ⟨_, rfl⟩; exact hsa
          · rcases h with ⟨_, rfl⟩; exact hsa
  | .eMul a b, ty, ir, h => by
      simp only [lowerStatic] at h
      cases ha : lowerStatic a with
      | none => rw [ha] at h; cases h
      | some pa =>
          rcases pa with ⟨ta, ia⟩
          rw [ha] at h
          cases hb : lowerStatic b with
          | none => rw [hb] at h; cases ta <;> cases h
          | some pb =>
              rcases pb with ⟨tb, ib⟩
              rw [hb] at h
              have hsa := lowerStatic_zero_sniff a ta ia ha
              have hsb := lowerStatic_zero_sniff b tb ib hb
              cases ta <;> cases tb <;> simp at h
              rcases h with ⟨_, rfl⟩; simp [sniffCount, hsa, hsb]
  | .eEq a b, ty, ir, h => by
      simp only [lowerStatic] at h
      cases ha : lowerStatic a with
      | none => rw [ha] at h; cases h
      | some pa =>
          rcases pa with ⟨ta, ia⟩
          rw [ha] at h
          cases hb : lowerStatic b with
          | none => rw [hb] at h; cases ta <;> cases h
          | some pb =>
              rcases pb with ⟨tb, ib⟩
              rw [hb] at h
              have hsa := lowerStatic_zero_sniff a ta ia ha
              have hsb := lowerStatic_zero_sniff b tb ib hb
              cases ta <;> cases tb <;> simp at h
              · rcases h with ⟨_, rfl⟩; simp [sniffCount, hsa, hsb]
              · rcases h with ⟨_, rfl⟩; simp [sniffCount, hsa, hsb]
              · rcases h with ⟨_, _, rfl⟩; simp [sniffCount, hsa, hsb]
              · rcases h with ⟨_, _, rfl⟩; simp [sniffCount, hsa, hsb]
  | .eLt a b, ty, ir, h => by
      simp only [lowerStatic] at h
      cases ha : lowerStatic a with
      | none => rw [ha] at h; cases h
      | some pa =>
          rcases pa with ⟨ta, ia⟩
          rw [ha] at h
          cases hb : lowerStatic b with
          | none => rw [hb] at h; cases ta <;> cases h
          | some pb =>
              rcases pb with ⟨tb, ib⟩
              rw [hb] at h
              have hsa := lowerStatic_zero_sniff a ta ia ha
              have hsb := lowerStatic_zero_sniff b tb ib hb
              cases ta <;> cases tb <;> simp at h
              rcases h with ⟨_, rfl⟩; simp [sniffCount, hsa, hsb]

/-- Type Soundness & Static/Legacy Bisimulation Theorem:
    For every expression `e` accepted by `lowerStatic` with `(ty, ir)`:
    1. `evalIr ir` succeeds (never traps/aborts) with a value `v` satisfying `HasTypeVal v ty`
       (in particular every ZSet value is strictly `CanonicalZSet`).
    2. `evalIr (lowerLegacy e) = some v`, proving exact semantic preservation when
       replacing `s1_zset_is_tracked` sniffing with static `#zset` type-tag dispatch! -/
theorem static_type_sound_and_legacy_bisim : ∀ (e : Expr) (ty : S1Type) (ir : LowerIr),
    lowerStatic e = some (ty, ir) →
    ∃ v : Val, evalIr ir = some v ∧ evalIr (lowerLegacy e) = some v ∧ HasTypeVal v ty
  | .eInt n, _, _, h => by
      cases h; exact ⟨.vInt n, rfl, rfl, trivial⟩
  | .eBool b, _, _, h => by
      cases h; exact ⟨.vBool b, rfl, rfl, trivial⟩
  | .eZSetEmpty, _, _, h => by
      cases h; exact ⟨.vZSet zsetEmpty, rfl, rfl, zsetEmpty_canonical⟩
  | .eMapEmpty, _, _, h => by
      cases h; exact ⟨.vMap pmapEmpty, rfl, rfl, trivial⟩
  | .eZSetInsert e k w, ty, ir, h => by
      simp only [lowerStatic] at h
      cases he : lowerStatic e with
      | none => rw [he] at h; cases h
      | some p =>
          rcases p with ⟨te, ie⟩
          rw [he] at h
          cases te <;> simp at h
          rcases h with ⟨rfl, rfl⟩
          rcases static_type_sound_and_legacy_bisim e _ ie he with ⟨ve, hve, hleg, hty⟩
          cases ve with
          | vZSet z =>
              exact ⟨.vZSet (zsetInsert z k w), by simp [evalIr, hve],
                by simp [lowerLegacy, evalIr, hleg], zsetInsert_canonical z k w hty⟩
          | _ => cases hty
  | .eZSetDistinct e, ty, ir, h => by
      simp only [lowerStatic] at h
      cases he : lowerStatic e with
      | none => rw [he] at h; cases h
      | some p =>
          rcases p with ⟨te, ie⟩
          rw [he] at h
          cases te <;> simp at h
          rcases h with ⟨rfl, rfl⟩
          rcases static_type_sound_and_legacy_bisim e _ ie he with ⟨ve, hve, hleg, hty⟩
          cases ve with
          | vZSet z =>
              exact ⟨.vZSet (zsetDistinct z), by simp [evalIr, hve],
                by simp [lowerLegacy, evalIr, hleg], zsetDistinct_canonical hty⟩
          | _ => cases hty
  | .eZSetCount e, ty, ir, h => by
      simp only [lowerStatic] at h
      cases he : lowerStatic e with
      | none => rw [he] at h; cases h
      | some p =>
          rcases p with ⟨te, ie⟩
          rw [he] at h
          cases te <;> simp at h
          rcases h with ⟨rfl, rfl⟩
          rcases static_type_sound_and_legacy_bisim e _ ie he with ⟨ve, hve, hleg, hty⟩
          cases ve with
          | vZSet z =>
              exact ⟨.vInt (zsetCount z), by simp [evalIr, hve],
                by simp [lowerLegacy, evalIr, hleg], trivial⟩
          | _ => cases hty
  | .eMapSet e k v, ty, ir, h => by
      simp only [lowerStatic] at h
      cases he : lowerStatic e with
      | none => rw [he] at h; cases h
      | some p =>
          rcases p with ⟨te, ie⟩
          rw [he] at h
          cases te <;> simp at h
          rcases h with ⟨rfl, rfl⟩
          rcases static_type_sound_and_legacy_bisim e _ ie he with ⟨ve, hve, hleg, hty⟩
          cases ve with
          | vMap m =>
              exact ⟨.vMap (pmapSet m k v), by simp [evalIr, hve],
                by simp [lowerLegacy, evalIr, hleg], pmapSet_sorted m k v hty⟩
          | _ => cases hty
  | .eAdd a b, ty, ir, h => by
      simp only [lowerStatic] at h
      cases ha : lowerStatic a with
      | none => rw [ha] at h; cases h
      | some pa =>
          rcases pa with ⟨ta, ia⟩
          rw [ha] at h
          cases hb : lowerStatic b with
          | none => rw [hb] at h; cases ta <;> cases h
          | some pb =>
              rcases pb with ⟨tb, ib⟩
              rw [hb] at h
              rcases static_type_sound_and_legacy_bisim a ta ia ha with ⟨va, hva, hlega, htya⟩
              rcases static_type_sound_and_legacy_bisim b tb ib hb with ⟨vb, hvb, hlegb, htyb⟩
              cases ta <;> cases tb <;> simp at h
              · rcases h with ⟨rfl, rfl⟩
                cases va with
                | vInt na =>
                    cases vb with
                    | vInt nb =>
                        exact ⟨.vInt (na + nb), by simp [evalIr, hva, hvb],
                          by simp [lowerLegacy, evalIr, hlega, hlegb], trivial⟩
                    | _ => cases htyb
                | _ => cases htya
              · rcases h with ⟨_, rfl, rfl⟩
                cases va with
                | vZSet za =>
                    cases vb with
                    | vZSet zb =>
                        exact ⟨.vZSet (zsetAdd za zb), by simp [evalIr, hva, hvb],
                          by simp [lowerLegacy, evalIr, hlega, hlegb], zsetAdd_canonical htya htyb⟩
                    | _ => cases htyb
                | _ => cases htya
  | .eSub a b, ty, ir, h => by
      simp only [lowerStatic] at h
      cases ha : lowerStatic a with
      | none => rw [ha] at h; cases h
      | some pa =>
          rcases pa with ⟨ta, ia⟩
          rw [ha] at h
          cases hb : lowerStatic b with
          | none => rw [hb] at h; cases ta <;> cases h
          | some pb =>
              rcases pb with ⟨tb, ib⟩
              rw [hb] at h
              rcases static_type_sound_and_legacy_bisim a ta ia ha with ⟨va, hva, hlega, htya⟩
              rcases static_type_sound_and_legacy_bisim b tb ib hb with ⟨vb, hvb, hlegb, htyb⟩
              cases ta <;> cases tb <;> simp at h
              · rcases h with ⟨rfl, rfl⟩
                cases va with
                | vInt na =>
                    cases vb with
                    | vInt nb =>
                        exact ⟨.vInt (na - nb), by simp [evalIr, hva, hvb],
                          by simp [lowerLegacy, evalIr, hlega, hlegb], trivial⟩
                    | _ => cases htyb
                | _ => cases htya
              · rcases h with ⟨_, rfl, rfl⟩
                cases va with
                | vZSet za =>
                    cases vb with
                    | vZSet zb =>
                        exact ⟨.vZSet (zsetSub za zb), by simp [evalIr, hva, hvb],
                          by simp [lowerLegacy, evalIr, hlega, hlegb], zsetSub_canonical htya htyb⟩
                    | _ => cases htyb
                | _ => cases htya
  | .eNeg a, ty, ir, h => by
      simp only [lowerStatic] at h
      cases ha : lowerStatic a with
      | none => rw [ha] at h; cases h
      | some pa =>
          rcases pa with ⟨ta, ia⟩
          rw [ha] at h
          rcases static_type_sound_and_legacy_bisim a ta ia ha with ⟨va, hva, hlega, htya⟩
          cases ta <;> simp at h
          · rcases h with ⟨rfl, rfl⟩
            cases va with
            | vInt na =>
                exact ⟨.vInt (-na), by simp [evalIr, hva],
                  by simp [lowerLegacy, evalIr, hlega], trivial⟩
            | _ => cases htya
          · rcases h with ⟨rfl, rfl⟩
            cases va with
            | vZSet za =>
                exact ⟨.vZSet (zsetNeg za), by simp [evalIr, hva],
                  by simp [lowerLegacy, evalIr, hlega], zsetNeg_canonical htya⟩
            | _ => cases htya
  | .eMul a b, ty, ir, h => by
      simp only [lowerStatic] at h
      cases ha : lowerStatic a with
      | none => rw [ha] at h; cases h
      | some pa =>
          rcases pa with ⟨ta, ia⟩
          rw [ha] at h
          cases hb : lowerStatic b with
          | none => rw [hb] at h; cases ta <;> cases h
          | some pb =>
              rcases pb with ⟨tb, ib⟩
              rw [hb] at h
              rcases static_type_sound_and_legacy_bisim a ta ia ha with ⟨va, hva, hlega, htya⟩
              rcases static_type_sound_and_legacy_bisim b tb ib hb with ⟨vb, hvb, hlegb, htyb⟩
              cases ta <;> cases tb <;> simp at h
              rcases h with ⟨rfl, rfl⟩
              cases va with
              | vInt na =>
                  cases vb with
                  | vInt nb =>
                      exact ⟨.vInt (na * nb), by simp [evalIr, hva, hvb],
                        by simp [lowerLegacy, evalIr, hlega, hlegb], trivial⟩
                  | _ => cases htyb
              | _ => cases htya
  | .eEq a b, ty, ir, h => by
      simp only [lowerStatic] at h
      cases ha : lowerStatic a with
      | none => rw [ha] at h; cases h
      | some pa =>
          rcases pa with ⟨ta, ia⟩
          rw [ha] at h
          cases hb : lowerStatic b with
          | none => rw [hb] at h; cases ta <;> cases h
          | some pb =>
              rcases pb with ⟨tb, ib⟩
              rw [hb] at h
              rcases static_type_sound_and_legacy_bisim a ta ia ha with ⟨va, hva, hlega, htya⟩
              rcases static_type_sound_and_legacy_bisim b tb ib hb with ⟨vb, hvb, hlegb, htyb⟩
              cases ta <;> cases tb <;> simp at h
              · rcases h with ⟨rfl, rfl⟩
                cases va with
                | vInt na =>
                    cases vb with
                    | vInt nb =>
                        exact ⟨.vBool (na == nb), by simp [evalIr, hva, hvb],
                          by simp [lowerLegacy, evalIr, hlega, hlegb], trivial⟩
                    | _ => cases htyb
                | _ => cases htya
              · rcases h with ⟨rfl, rfl⟩
                cases va with
                | vBool ba =>
                    cases vb with
                    | vBool bb =>
                        exact ⟨.vBool (ba == bb), by simp [evalIr, hva, hvb],
                          by simp [lowerLegacy, evalIr, hlega, hlegb], trivial⟩
                    | _ => cases htyb
                | _ => cases htya
              · rcases h with ⟨_, rfl, rfl⟩
                cases va with
                | vMap ma =>
                    cases vb with
                    | vMap mb =>
                        exact ⟨.vBool (pmapEqBool ma mb), by simp [evalIr, hva, hvb],
                          by simp [lowerLegacy, evalIr, hlega, hlegb], trivial⟩
                    | _ => cases htyb
                | _ => cases htya
              · rcases h with ⟨_, rfl, rfl⟩
                cases va with
                | vZSet za =>
                    cases vb with
                    | vZSet zb =>
                        exact ⟨.vBool (zsetEqBool za zb), by simp [evalIr, hva, hvb],
                          by simp [lowerLegacy, evalIr, hlega, hlegb], trivial⟩
                    | _ => cases htyb
                | _ => cases htya
  | .eLt a b, ty, ir, h => by
      simp only [lowerStatic] at h
      cases ha : lowerStatic a with
      | none => rw [ha] at h; cases h
      | some pa =>
          rcases pa with ⟨ta, ia⟩
          rw [ha] at h
          cases hb : lowerStatic b with
          | none => rw [hb] at h; cases ta <;> cases h
          | some pb =>
              rcases pb with ⟨tb, ib⟩
              rw [hb] at h
              rcases static_type_sound_and_legacy_bisim a ta ia ha with ⟨va, hva, hlega, htya⟩
              rcases static_type_sound_and_legacy_bisim b tb ib hb with ⟨vb, hvb, hlegb, htyb⟩
              cases ta <;> cases tb <;> simp at h
              rcases h with ⟨rfl, rfl⟩
              cases va with
              | vInt na =>
                  cases vb with
                  | vInt nb =>
                      exact ⟨.vBool (decide (na < nb)), by simp [evalIr, hva, hvb],
                        by simp [lowerLegacy, evalIr, hlega, hlegb], trivial⟩
                  | _ => cases htyb
              | _ => cases htya

-- ============================================================================
-- Section 7: Static Rejection Witnesses & Master C48/S62 Soundness Theorem
-- ============================================================================

/-- Static rejection of all ill-typed ZSet / Map / Int combinations that
    previously relied on runtime `s1_zset_is_tracked` aborts in `rt_shim.c`. -/
theorem static_rejects_ill_typed_zset_ops :
    inferType (.eAdd .eZSetEmpty (.eInt 1)) = none ∧
    inferType (.eSub (.eInt 0) .eZSetEmpty) = none ∧
    inferType (.eMul .eZSetEmpty .eZSetEmpty) = none ∧
    inferType (.eLt .eZSetEmpty .eZSetEmpty) = none ∧
    inferType (.eEq .eZSetEmpty .eMapEmpty) = none ∧
    inferType (.eAdd .eMapEmpty .eMapEmpty) = none ∧
    inferType (.eZSetDistinct .eMapEmpty) = none ∧
    inferType (.eZSetCount .eMapEmpty) = none := by
  decide

/-- Positive executable witness: ZSet arithmetic, cancellation, distinct, count,
    and equality lower with `sniffCount = 0` and evaluate to exact canonical results. -/
theorem static_positive_zset_witness :
    let z1 := Expr.eZSetInsert (.eZSetInsert .eZSetEmpty 10 2) 20 (-1)
    let z2 := Expr.eZSetInsert (.eZSetInsert .eZSetEmpty 10 (-2)) 20 3
    let eqExpr := Expr.eEq (.eAdd z1 z2) (.eZSetInsert .eZSetEmpty 20 2)
    let cntExpr := Expr.eZSetCount (.eZSetDistinct (.eAdd z1 z2))
    (∃ ir1, lowerStatic eqExpr = some (.tBool, ir1) ∧
            sniffCount ir1 = 0 ∧
            evalIr ir1 = some (.vBool true)) ∧
    (∃ ir2, lowerStatic cntExpr = some (.tInt, ir2) ∧
            sniffCount ir2 = 0 ∧
            evalIr ir2 = some (.vInt 1)) := by
  constructor
  · refine ⟨_, rfl, rfl, ?_⟩
    simp [evalIr, zsetInsert, zsetEmpty, zsetAdd, zsetEqBool]
  · refine ⟨_, rfl, rfl, ?_⟩
    simp [evalIr, zsetInsert, zsetEmpty, zsetAdd, zsetDistinct, zsetCount]

/-- Master C48/S62 Soundness Theorem packaging:
    1. Static `#zset` vs `#map` and `#int` type disjointness & non-assignability.
    2. Canonical ZSet equality equivalence with extensional weight semantics.
    3. Semantic equality separation between `#zset` and `#map` on zero weights.
    4. Complete elimination of `s1_zset_is_tracked` (`sniffCount = 0`) for every
       statically lowered program.
    5. Type soundness and exact static/legacy operational bisimulation on all
       well-typed programs.
    6. Immunity to integer/heap-pointer collisions that broke legacy `rt_shim.c`. -/
theorem c48_s62_master_soundness :
    (∀ k k' v, typeAssignable (.tZSet k) (.tMap k' v) = false ∧
               typeAssignable (.tMap k' v) (.tZSet k) = false ∧
               typeAssignable (.tZSet k) .tInt = false) ∧
    (∀ a b, CanonicalZSet a → CanonicalZSet b →
            (zsetEqBool a b = true ↔ ZSetWeightEq a b)) ∧
    (∀ k, zsetEqBool (zsetInsert zsetEmpty k 0) zsetEmpty = true ∧
          pmapEqBool (pmapSet pmapEmpty k 0) pmapEmpty = false) ∧
    (∀ e ty ir, lowerStatic e = some (ty, ir) →
                sniffCount ir = 0 ∧
                ∃ v, evalIr ir = some v ∧
                     evalIr (lowerLegacy e) = some v ∧
                     HasTypeVal v ty) ∧
    (∀ w h, staticRcDup .tInt w h = h ∧ staticRcDrop .tInt w h = h) := by
  refine ⟨fun k k' v => ⟨rfl, rfl, rfl⟩,
          fun a b ha hb => zsetEqBool_iff_weightEq ha hb,
          fun k => zset_vs_map_eq_divergence k,
          fun e ty ir h => ⟨lowerStatic_zero_sniff e ty ir h,
                            static_type_sound_and_legacy_bisim e ty ir h⟩,
          fun _ _ => ⟨rfl, rfl⟩⟩

end ZedVerify.Stage1C48StaticZSetTagSound
