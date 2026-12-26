/-!
# CLAUDE C48/S62 Static `#zset` Typing & Value-Equality Dispatch Soundness

Formalizes Stage 1 static `#zset(K)` typing distinct from `#any`, compile-time
value-equality (`==`, `!=`) and operator dispatch, canonical Z-set structural
equality (finite maps from keys to nonzero integer weights), and runtime
evaluation soundness.

Key properties proved:
1. `#zset(K)` is statically distinct from `#any` (and from `#int`, `#bool`, `#str`,
   `#arr`, `#map`) and never requires runtime sniffer tables for equality or Z-set
   operator dispatch.
2. Runtime sniffer tables are reachable in equality dispatch if and only if at least
   one operand has dynamic type `#any`.
3. Structural Z-set equality (`zsetBeq`) reflects pointwise integer-weight equality
   across all keys, forms a full `Equivalence` relation (reflexive, symmetric,
   transitive), and coincides with exact canonical list equality after sorting and
   zero-weight pruning.
4. Structural Z-set equality is a congruence for Z-set addition, negation, and
   scalar multiplication, and static `#zset` equality evaluation is completely
   immune to runtime sniffer-table corruption.
5. Negative counterexamples and rejections: mismatched key types, cross-type
   operations, raw list equality failures on reordered or zero-padded entries,
   unweighted-support and weight-sum collisions, and `#any` sniffer-table failures.

Pure Lean 4 core + `Init` only; standalone zero-trust kernel proof.
-/

namespace ZedVerify.Stage1StaticZsetTypingEqSound

-- ============================================================================
-- Section 1: Stage 1 Static Types (`S1Ty`), `#zset` vs `#any` & Sniffer Free
-- ============================================================================

/-- Stage 1 static types with `#zset(K)` distinct from `#any` and containers. -/
inductive S1Ty where
  | tAny
  | tInt
  | tBool
  | tStr
  | tArr  : S1Ty → S1Ty
  | tMap  : S1Ty → S1Ty → S1Ty
  | tZSet : S1Ty → S1Ty
  deriving Repr, DecidableEq

/-- Explicit structural Boolean equality on `S1Ty`. -/
def S1Ty.beq : S1Ty → S1Ty → Bool
  | .tAny, .tAny | .tInt, .tInt | .tBool, .tBool | .tStr, .tStr => true
  | .tArr a, .tArr b => a.beq b
  | .tMap k1 v1, .tMap k2 v2 => k1.beq k2 && v1.beq v2
  | .tZSet k1, .tZSet k2 => k1.beq k2
  | _, _ => false

/-- Whether a top-level value of type `t` requires runtime sniffer-table lookup. -/
def S1Ty.needsTopSniffer : S1Ty → Bool
  | .tAny => true
  | _ => false

/-- Whether `#any` appears anywhere inside `t` (deep sniffer requirement). -/
def S1Ty.containsAny : S1Ty → Bool
  | .tAny => true
  | .tInt | .tBool | .tStr => false
  | .tArr e => e.containsAny
  | .tMap k v => k.containsAny || v.containsAny
  | .tZSet k => k.containsAny

/-- Theorem 1: `S1Ty.beq` is reflexive. -/
theorem S1Ty.beq_refl (t : S1Ty) : t.beq t = true := by
  induction t with
  | tAny | tInt | tBool | tStr => rfl
  | tArr _ ih => exact ih
  | tMap _ _ ihk ihv => simp [S1Ty.beq, ihk, ihv]
  | tZSet _ ih => exact ih

/-- Theorem 2: `S1Ty.beq` reflects propositional equality on `S1Ty`. -/
theorem S1Ty.beq_eq_true_iff (t1 t2 : S1Ty) : t1.beq t2 = true ↔ t1 = t2 := by
  constructor
  · induction t1 generalizing t2 with
    | tAny | tInt | tBool | tStr => cases t2 <;> simp [S1Ty.beq]
    | tArr _ iha =>
      cases t2 with
      | tArr b => exact fun h => congrArg S1Ty.tArr (iha b h)
      | _ => simp [S1Ty.beq]
    | tMap _ _ ihk ihv =>
      cases t2 with
      | tMap k2 v2 =>
        simp only [S1Ty.beq, Bool.and_eq_true]
        intro ⟨hk, hv⟩
        rw [ihk k2 hk, ihv v2 hv]
      | _ => simp [S1Ty.beq]
    | tZSet _ ihk =>
      cases t2 with
      | tZSet k2 => exact fun h => congrArg S1Ty.tZSet (ihk k2 h)
      | _ => simp [S1Ty.beq]
  · intro h
    subst h
    exact S1Ty.beq_refl t1

/-- Theorem 3: `#zset(K)` is disjoint from `#any`, `#int`, `#bool`, `#str`, `#arr`, and `#map`. -/
theorem zset_distinct_from_any_and_others (k e mk mv : S1Ty) :
    S1Ty.tZSet k ≠ .tAny ∧ S1Ty.tZSet k ≠ .tInt ∧ S1Ty.tZSet k ≠ .tBool ∧
    S1Ty.tZSet k ≠ .tStr ∧ S1Ty.tZSet k ≠ .tArr e ∧ S1Ty.tZSet k ≠ .tMap mk mv := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

/-- Theorem 4: `#zset(K)` never requires a top-level runtime sniffer table, unlike `#any`. -/
theorem zset_never_needs_top_sniffer (k : S1Ty) :
    (S1Ty.tZSet k).needsTopSniffer = false ∧ S1Ty.tAny.needsTopSniffer = true :=
  ⟨rfl, rfl⟩

/-- Theorem 5: A `#zset(K)` with an `#any`-free key type contains no `#any` anywhere. -/
theorem zset_static_key_containsAny_false (k : S1Ty) (hk : k.containsAny = false) :
    (S1Ty.tZSet k).containsAny = false := hk

-- ============================================================================
-- Section 2: Compile-Time Equality & Operator Dispatch (C48 / S62)
-- ============================================================================

/-- Value-equality dispatch targets resolved at compile time. -/
inductive EqDispatch where
  | eqInt
  | eqBool
  | eqStr
  | eqZSet (keyTy : S1Ty)
  | eqDynSniffer
  deriving Repr, DecidableEq

/-- Whether an equality dispatch target consults a runtime sniffer table. -/
def EqDispatch.usesSnifferTable : EqDispatch → Bool
  | .eqDynSniffer => true
  | _ => false

/-- Compile-time equality dispatch (`==` / `!=`). Static `#zset(K)` resolves
    directly to `.eqZSet K`; only `#any` falls back to `.eqDynSniffer`. -/
def dispatchEq (t1 t2 : S1Ty) : Option EqDispatch :=
  match t1, t2 with
  | .tAny, _ => some .eqDynSniffer
  | _, .tAny => some .eqDynSniffer
  | .tInt, .tInt => some .eqInt
  | .tBool, .tBool => some .eqBool
  | .tStr, .tStr => some .eqStr
  | .tZSet k1, .tZSet k2 => if k1.beq k2 then some (.eqZSet k1) else none
  | _, _ => none

/-- Stage 1 binary operators relevant to `#zset` typing and value equality. -/
inductive BinOp where
  | add | sub | mul | eq | neq | lt
  deriving Repr, DecidableEq

/-- Compile-time binary operator dispatch targets. -/
inductive OpDispatch where
  | intAdd | intSub | intMul | intLt
  | zsetAdd | zsetSub | zsetScaleL | zsetScaleR
  | eqDisp (d : EqDispatch)
  | neqDisp (d : EqDispatch)
  deriving Repr, DecidableEq

/-- Whether a binary operator dispatch target consults a runtime sniffer table. -/
def OpDispatch.usesSnifferTable : OpDispatch → Bool
  | .eqDisp d => d.usesSnifferTable
  | .neqDisp d => d.usesSnifferTable
  | _ => false

/-- Compile-time binary operator dispatch table. -/
def dispatchBinOp (op : BinOp) (t1 t2 : S1Ty) : Option (OpDispatch × S1Ty) :=
  match op with
  | .eq => (dispatchEq t1 t2).map (fun d => (.eqDisp d, .tBool))
  | .neq => (dispatchEq t1 t2).map (fun d => (.neqDisp d, .tBool))
  | .add =>
    match t1, t2 with
    | .tInt, .tInt => some (.intAdd, .tInt)
    | .tZSet k1, .tZSet k2 => if k1.beq k2 then some (.zsetAdd, .tZSet k1) else none
    | _, _ => none
  | .sub =>
    match t1, t2 with
    | .tInt, .tInt => some (.intSub, .tInt)
    | .tZSet k1, .tZSet k2 => if k1.beq k2 then some (.zsetSub, .tZSet k1) else none
    | _, _ => none
  | .mul =>
    match t1, t2 with
    | .tInt, .tInt => some (.intMul, .tInt)
    | .tInt, .tZSet k => some (.zsetScaleL, .tZSet k)
    | .tZSet k, .tInt => some (.zsetScaleR, .tZSet k)
    | _, _ => none
  | .lt =>
    match t1, t2 with
    | .tInt, .tInt => some (.intLt, .tBool)
    | _, _ => none

/-- Theorem 6: Matching `#zset(K) == #zset(K)` dispatches statically to `.eqZSet K`. -/
theorem dispatchEq_zset_same_key (k : S1Ty) :
    dispatchEq (.tZSet k) (.tZSet k) = some (.eqZSet k) := by
  simp [dispatchEq, S1Ty.beq_refl]

/-- Theorem 7: Equality dispatch on any two `#zset` types never uses a runtime sniffer table. -/
theorem dispatchEq_zset_never_uses_sniffer (k1 k2 : S1Ty) (d : EqDispatch)
    (h : dispatchEq (.tZSet k1) (.tZSet k2) = some d) :
    d.usesSnifferTable = false := by
  simp only [dispatchEq] at h
  split at h
  · injection h with hd
    subst hd
    rfl
  · cases h

/-- Theorem 8: Runtime sniffer dispatch is selected if and only if an operand is `#any`. -/
theorem dispatchEq_sniffer_iff_any (t1 t2 : S1Ty) :
    dispatchEq t1 t2 = some .eqDynSniffer ↔ (t1 = .tAny ∨ t2 = .tAny) := by
  constructor
  · intro h
    cases t1 <;> cases t2 <;> simp [dispatchEq] at h
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | (split at h <;> cases h)
  · intro h
    rcases h with rfl | rfl
    · simp [dispatchEq]
    · cases t1 <;> simp [dispatchEq]

/-- Theorem 9 (Rejection): `#zset(K1) == #zset(K2)` with `K1 ≠ K2` is rejected at compile time. -/
theorem dispatchEq_reject_zset_key_mismatch (k1 k2 : S1Ty) (hne : k1 ≠ k2) :
    dispatchEq (.tZSet k1) (.tZSet k2) = none := by
  have hbf : k1.beq k2 = false := by
    cases h : k1.beq k2 with
    | false => rfl
    | true => exact absurd ((S1Ty.beq_eq_true_iff k1 k2).mp h) hne
  simp [dispatchEq, hbf]

/-- Theorem 10 (Rejection): `#zset(K)` equality against non-`#any` non-`#zset` types is rejected. -/
theorem dispatchEq_reject_zset_non_any_mismatch (k e mk mv : S1Ty) :
    dispatchEq (.tZSet k) .tInt = none ∧
    dispatchEq (.tZSet k) .tBool = none ∧
    dispatchEq (.tZSet k) .tStr = none ∧
    dispatchEq (.tZSet k) (.tArr e) = none ∧
    dispatchEq (.tZSet k) (.tMap mk mv) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 11: Every accepted binary operator on `#zset` operands never uses a runtime sniffer. -/
theorem dispatchBinOp_zset_never_uses_sniffer (op : BinOp) (k1 k2 ret : S1Ty) (d : OpDispatch)
    (h : dispatchBinOp op (.tZSet k1) (.tZSet k2) = some (d, ret)) :
    d.usesSnifferTable = false := by
  cases op with
  | eq =>
    simp only [dispatchBinOp, Option.map_eq_some_iff] at h
    rcases h with ⟨ed, hed, hpair⟩
    injection hpair with hd _
    subst hd
    exact dispatchEq_zset_never_uses_sniffer k1 k2 ed hed
  | neq =>
    simp only [dispatchBinOp, Option.map_eq_some_iff] at h
    rcases h with ⟨ed, hed, hpair⟩
    injection hpair with hd _
    subst hd
    exact dispatchEq_zset_never_uses_sniffer k1 k2 ed hed
  | add =>
    simp only [dispatchBinOp] at h
    split at h
    · injection h with hpair
      injection hpair with hd _
      subst hd
      rfl
    · cases h
  | sub =>
    simp only [dispatchBinOp] at h
    split at h
    · injection h with hpair
      injection hpair with hd _
      subst hd
      rfl
    · cases h
  | mul => cases h
  | lt => cases h

/-- Theorem 12 (Rejection): Illegal `#zset` binary operations (`<`, `+ #int`, `* #zset`) are rejected. -/
theorem dispatchBinOp_reject_zset_illegal_ops (k1 k2 : S1Ty) :
    dispatchBinOp .lt (.tZSet k1) (.tZSet k2) = none ∧
    dispatchBinOp .add (.tZSet k1) .tInt = none ∧
    dispatchBinOp .add .tInt (.tZSet k1) = none ∧
    dispatchBinOp .mul (.tZSet k1) (.tZSet k2) = none :=
  ⟨rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- Section 3: Z-Set Structural Equality (Maps from Keys to Nonzero Int Weights)
-- ============================================================================

/-- Finite association-list representation of a Z-set mapping `Nat` keys to `Int` weights. -/
abbrev ZSet := List (Nat × Int)

/-- Semantic weight of key `k` in Z-set `z` (sum of all weights for `k`, defaulting to `0`). -/
def weightOf : ZSet → Nat → Int
  | [], _ => 0
  | (k', w) :: rest, k => if k' = k then w + weightOf rest k else weightOf rest k

/-- Structural Boolean equality on Z-sets: all keys appearing in either map have equal weights. -/
def allKeysAgree (keys : List Nat) (z1 z2 : ZSet) : Bool :=
  keys.all (fun k => decide (weightOf z1 k = weightOf z2 k))

/-- Executable structural `==` for Z-sets. -/
def zsetBeq (z1 z2 : ZSet) : Bool :=
  allKeysAgree (z1.map Prod.fst) z1 z2 && allKeysAgree (z2.map Prod.fst) z1 z2

/-- Executable structural `!=` for Z-sets. -/
def zsetBne (z1 z2 : ZSet) : Bool :=
  !(zsetBeq z1 z2)

/-- Propositional structural equality induced by `zsetBeq`. -/
def ZSetEq (z1 z2 : ZSet) : Prop :=
  zsetBeq z1 z2 = true

/-- Theorem 13: Any key absent from `z.map Prod.fst` has semantic weight `0`. -/
theorem weightOf_eq_zero_of_not_mem_keys :
    ∀ (z : ZSet) (k : Nat), k ∉ z.map Prod.fst → weightOf z k = 0
  | [], _, _ => rfl
  | (k', w) :: rest, k, hnot => by
    have hne : k' ≠ k := fun heq => hnot (by simp [heq])
    have hrest : k ∉ rest.map Prod.fst := fun hmem => hnot (by simp [hmem])
    simp [weightOf, hne, weightOf_eq_zero_of_not_mem_keys rest k hrest]

private theorem allKeysAgree_iff (keys : List Nat) (z1 z2 : ZSet) :
    allKeysAgree keys z1 z2 = true ↔ ∀ k ∈ keys, weightOf z1 k = weightOf z2 k := by
  simp [allKeysAgree, List.all_eq_true]

/-- Theorem 14: `zsetBeq z1 z2 = true` if and only if `z1` and `z2` assign equal integer
    weights to every key `k : Nat`. -/
theorem zsetBeq_eq_true_iff_pointwise (z1 z2 : ZSet) :
    zsetBeq z1 z2 = true ↔ ∀ k : Nat, weightOf z1 k = weightOf z2 k := by
  simp only [zsetBeq, Bool.and_eq_true, allKeysAgree_iff]
  constructor
  · intro ⟨h1, h2⟩ k
    by_cases hk1 : k ∈ z1.map Prod.fst
    · exact h1 k hk1
    · by_cases hk2 : k ∈ z2.map Prod.fst
      · exact h2 k hk2
      · rw [weightOf_eq_zero_of_not_mem_keys z1 k hk1,
            weightOf_eq_zero_of_not_mem_keys z2 k hk2]
  · intro hall
    exact ⟨fun k _ => hall k, fun k _ => hall k⟩

/-- Theorem 15: Z-set structural `==` is reflexive. -/
theorem zsetBeq_refl (z : ZSet) : zsetBeq z z = true :=
  (zsetBeq_eq_true_iff_pointwise z z).mpr (fun _ => rfl)

/-- Theorem 16: Z-set structural `==` is symmetric. -/
theorem zsetBeq_symm (z1 z2 : ZSet) : zsetBeq z1 z2 = zsetBeq z2 z1 := by
  cases h : zsetBeq z1 z2 with
  | true =>
    have hp := (zsetBeq_eq_true_iff_pointwise z1 z2).mp h
    symm
    exact (zsetBeq_eq_true_iff_pointwise z2 z1).mpr (fun k => (hp k).symm)
  | false =>
    cases h2 : zsetBeq z2 z1 with
    | false => rfl
    | true =>
      have hp := (zsetBeq_eq_true_iff_pointwise z2 z1).mp h2
      have h1 := (zsetBeq_eq_true_iff_pointwise z1 z2).mpr (fun k => (hp k).symm)
      rw [h1] at h
      cases h

/-- Theorem 17: Z-set structural `==` is transitive. -/
theorem zsetBeq_trans (z1 z2 z3 : ZSet)
    (h12 : zsetBeq z1 z2 = true) (h23 : zsetBeq z2 z3 = true) :
    zsetBeq z1 z3 = true := by
  have p12 := (zsetBeq_eq_true_iff_pointwise z1 z2).mp h12
  have p23 := (zsetBeq_eq_true_iff_pointwise z2 z3).mp h23
  exact (zsetBeq_eq_true_iff_pointwise z1 z3).mpr (fun k => (p12 k).trans (p23 k))

/-- Theorem 18: Structural Z-set equality `ZSetEq` is a mathematical `Equivalence` relation. -/
theorem zsetEq_equivalence : Equivalence ZSetEq where
  refl := zsetBeq_refl
  symm := fun {x y} h => by rw [ZSetEq, ← zsetBeq_symm]; exact h
  trans := fun {x y z} hxy hyz => zsetBeq_trans x y z hxy hyz

/-- Theorem 19: Structural `!=` (`zsetBne`) is irreflexive, symmetric, and exact negation of `==`. -/
theorem zsetBne_properties (z1 z2 : ZSet) :
    zsetBne z1 z1 = false ∧
    zsetBne z1 z2 = zsetBne z2 z1 ∧
    (zsetBne z1 z2 = true ↔ zsetBeq z1 z2 = false) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [zsetBne, zsetBeq_refl]
  · simp [zsetBne, zsetBeq_symm]
  · simp [zsetBne]

-- ============================================================================
-- Section 4: Canonical Nonzero-Weight Representation & Uniqueness
-- ============================================================================

/-- All keys in `z` are strictly greater than `bound`. -/
def AllKeysGt (bound : Nat) : ZSet → Prop
  | [] => True
  | (k, _) :: rest => bound < k ∧ AllKeysGt bound rest

/-- Keys in `z` are strictly ascending (no duplicate keys, canonical order). -/
def StrictlySorted : ZSet → Prop
  | [] => True
  | (k, _) :: rest => AllKeysGt k rest ∧ StrictlySorted rest

/-- Every entry in `z` carries a nonzero integer weight. -/
def AllNonZero : ZSet → Prop
  | [] => True
  | (_, w) :: rest => w ≠ 0 ∧ AllNonZero rest

/-- Canonical Z-set invariant: strictly sorted keys and strictly nonzero integer weights. -/
def Canonical (z : ZSet) : Prop :=
  StrictlySorted z ∧ AllNonZero z

/-- Insert `(k, w)` into a canonical Z-set, summing weights and pruning zero results. -/
def insertCanon (k : Nat) (w : Int) : ZSet → ZSet
  | [] => if w = 0 then [] else [(k, w)]
  | (k', w') :: rest =>
    if k < k' then
      if w = 0 then (k', w') :: rest else (k, w) :: (k', w') :: rest
    else if k = k' then
      let s := w + w'
      if s = 0 then rest else (k', s) :: rest
    else
      (k', w') :: insertCanon k w rest

/-- Normalize any raw Z-set into canonical sorted nonzero-weight form. -/
def normalize : ZSet → ZSet
  | [] => []
  | (k, w) :: rest => insertCanon k w (normalize rest)

private theorem allKeysGt_mono {a b : Nat} (hab : a < b) :
    ∀ {z : ZSet}, AllKeysGt b z → AllKeysGt a z
  | [], _ => trivial
  | (_, _) :: _, ⟨hbk, hrest⟩ => ⟨Nat.lt_trans hab hbk, allKeysGt_mono hab hrest⟩

private theorem weightOf_eq_zero_of_allKeysGt {bound k : Nat} (hle : k ≤ bound) :
    ∀ {z : ZSet}, AllKeysGt bound z → weightOf z k = 0
  | [], _ => rfl
  | (k', _) :: rest, ⟨hgt, hrest⟩ => by
    have hne : k' ≠ k := Nat.ne_of_gt (Nat.lt_of_le_of_lt hle hgt)
    simp [weightOf, hne, weightOf_eq_zero_of_allKeysGt hle hrest]

private theorem allKeysGt_insertCanon (bound k : Nat) (w : Int) (hbk : bound < k) :
    ∀ {z : ZSet}, AllKeysGt bound z → AllKeysGt bound (insertCanon k w z)
  | [], _ => by
    simp only [insertCanon]
    split
    · trivial
    · exact ⟨hbk, trivial⟩
  | (k', w') :: rest, ⟨hbk', hrest⟩ => by
    simp only [insertCanon]
    split
    · split
      · exact ⟨hbk', hrest⟩
      · exact ⟨hbk, hbk', hrest⟩
    · split
      · split
        · exact hrest
        · exact ⟨hbk', hrest⟩
      · exact ⟨hbk', allKeysGt_insertCanon bound k w hbk hrest⟩

/-- Theorem 20: `insertCanon` preserves exact pointwise semantics `weightOf`. -/
theorem weightOf_insertCanon (k : Nat) (w : Int) (z : ZSet) (q : Nat) :
    weightOf (insertCanon k w z) q = (if k = q then w else 0) + weightOf z q := by
  induction z with
  | nil =>
    simp only [insertCanon]
    split
    · next hw =>
      subst hw
      simp [weightOf]
    · simp [weightOf]
  | cons hd rest ih =>
    rcases hd with ⟨k', w'⟩
    simp only [insertCanon]
    split
    · next hlt =>
      split
      · next hw =>
        subst hw
        simp [weightOf]
      · simp only [weightOf]
        split <;> split <;> omega
    · next hnlt =>
      split
      · next heq =>
        subst heq
        split
        · next hs =>
          simp only [weightOf]
          split <;> omega
        · simp only [weightOf]
          split <;> omega
      · next hne =>
        simp only [weightOf, ih]
        split <;> split <;> omega

/-- Theorem 21: `insertCanon` preserves the `Canonical` invariant (sorted keys + nonzero weights). -/
theorem insertCanon_canonical (k : Nat) (w : Int) :
    ∀ {z : ZSet}, Canonical z → Canonical (insertCanon k w z)
  | [], _ => by
    simp only [insertCanon, Canonical]
    split
    · exact ⟨trivial, trivial⟩
    · next hw => exact ⟨⟨trivial, trivial⟩, ⟨hw, trivial⟩⟩
  | (k', w') :: rest, ⟨⟨hgt, hsort⟩, ⟨hw', hnz⟩⟩ => by
    simp only [insertCanon]
    split
    · next hlt =>
      split
      · exact ⟨⟨hgt, hsort⟩, ⟨hw', hnz⟩⟩
      · next hw =>
        refine ⟨⟨⟨hlt, allKeysGt_mono hlt hgt⟩, ⟨hgt, hsort⟩⟩, ⟨hw, hw', hnz⟩⟩
    · next hnlt =>
      split
      · next heq =>
        split
        · exact ⟨hsort, hnz⟩
        · next hs => exact ⟨⟨hgt, hsort⟩, ⟨hs, hnz⟩⟩
      · next hne =>
        have hgt' : k' < k := by omega
        have ⟨hsort_ins, hnz_ins⟩ := insertCanon_canonical k w ⟨hsort, hnz⟩
        exact ⟨⟨allKeysGt_insertCanon k' k w hgt' hgt, hsort_ins⟩, ⟨hw', hnz_ins⟩⟩

/-- Theorem 22: `normalize` preserves every key's semantic weight. -/
theorem normalize_weightOf (z : ZSet) (q : Nat) :
    weightOf (normalize z) q = weightOf z q := by
  induction z with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k, w⟩
    simp only [normalize, weightOf_insertCanon, ih, weightOf]
    split <;> omega

/-- Theorem 23: `normalize` always produces a `Canonical` nonzero-weight map. -/
theorem normalize_canonical (z : ZSet) : Canonical (normalize z) := by
  induction z with
  | nil => exact ⟨trivial, trivial⟩
  | cons hd rest ih =>
    rcases hd with ⟨k, w⟩
    exact insertCanon_canonical k w ih

/-- Theorem 24: Canonical uniqueness — two `Canonical` Z-sets with equal pointwise weights
    are literally identical lists. -/
theorem canonical_eq_of_pointwise :
    ∀ {z1 z2 : ZSet}, Canonical z1 → Canonical z2 →
      (∀ k, weightOf z1 k = weightOf z2 k) → z1 = z2
  | [], [], _, _, _ => rfl
  | [], (k2, w2) :: r2, _, ⟨⟨hgt2, _⟩, ⟨hw2, _⟩⟩, hpt => by
    have h0 := hpt k2
    have hr2 : weightOf r2 k2 = 0 := weightOf_eq_zero_of_allKeysGt (Nat.le_refl k2) hgt2
    simp [weightOf, hr2] at h0
    exact absurd h0.symm hw2
  | (k1, w1) :: r1, [], ⟨⟨hgt1, _⟩, ⟨hw1, _⟩⟩, _, hpt => by
    have h0 := hpt k1
    have hr1 : weightOf r1 k1 = 0 := weightOf_eq_zero_of_allKeysGt (Nat.le_refl k1) hgt1
    simp [weightOf, hr1] at h0
    exact absurd h0 hw1
  | (k1, w1) :: r1, (k2, w2) :: r2,
    ⟨⟨hgt1, hs1⟩, ⟨hw1, hnz1⟩⟩, ⟨⟨hgt2, hs2⟩, ⟨hw2, hnz2⟩⟩, hpt => by
    by_cases hlt1 : k1 < k2
    · have h0 := hpt k1
      have hr1 : weightOf r1 k1 = 0 := weightOf_eq_zero_of_allKeysGt (Nat.le_refl k1) hgt1
      have hr2 : weightOf r2 k1 = 0 := weightOf_eq_zero_of_allKeysGt (Nat.le_of_lt hlt1) hgt2
      have hne : k2 ≠ k1 := Nat.ne_of_gt hlt1
      simp [weightOf, hr1, hr2, hne] at h0
      exact absurd h0 hw1
    · by_cases hlt2 : k2 < k1
      · have h0 := hpt k2
        have hr1 : weightOf r1 k2 = 0 := weightOf_eq_zero_of_allKeysGt (Nat.le_of_lt hlt2) hgt1
        have hr2 : weightOf r2 k2 = 0 := weightOf_eq_zero_of_allKeysGt (Nat.le_refl k2) hgt2
        have hne : k1 ≠ k2 := Nat.ne_of_gt hlt2
        simp [weightOf, hr1, hr2, hne] at h0
        exact absurd h0.symm hw2
      · have hk : k1 = k2 := by omega
        subst hk
        have h0 := hpt k1
        have hr1 : weightOf r1 k1 = 0 := weightOf_eq_zero_of_allKeysGt (Nat.le_refl k1) hgt1
        have hr2 : weightOf r2 k1 = 0 := weightOf_eq_zero_of_allKeysGt (Nat.le_refl k1) hgt2
        simp [weightOf, hr1, hr2] at h0
        subst h0
        have hrest : ∀ k, weightOf r1 k = weightOf r2 k := by
          intro k
          by_cases heq : k1 = k
          · subst heq; rw [hr1, hr2]
          · have hk' := hpt k
            simp [weightOf, heq] at hk'
            exact hk'
        rw [canonical_eq_of_pointwise ⟨hs1, hnz1⟩ ⟨hs2, hnz2⟩ hrest]

/-- Theorem 25: `zsetBeq z1 z2 = true` if and only if their canonical normalizations are equal. -/
theorem zsetBeq_iff_normalize_eq (z1 z2 : ZSet) :
    zsetBeq z1 z2 = true ↔ normalize z1 = normalize z2 := by
  rw [zsetBeq_eq_true_iff_pointwise]
  constructor
  · intro hpt
    apply canonical_eq_of_pointwise (normalize_canonical z1) (normalize_canonical z2)
    intro k
    rw [normalize_weightOf, normalize_weightOf]
    exact hpt k
  · intro heq k
    rw [← normalize_weightOf z1 k, ← normalize_weightOf z2 k, heq]

-- ============================================================================
-- Section 5: Z-Set Algebraic Operations & Congruence with `zsetBeq`
-- ============================================================================

/-- Canonical Z-set addition (`a + b`). -/
def zsetAdd (a b : ZSet) : ZSet := normalize (a ++ b)

/-- Canonical Z-set negation (`-a`). -/
def zsetNeg (a : ZSet) : ZSet := normalize (a.map (fun (k, w) => (k, -w)))

/-- Canonical Z-set scalar multiplication (`c * a`). -/
def zsetScale (c : Int) (a : ZSet) : ZSet := normalize (a.map (fun (k, w) => (k, c * w)))

private theorem weightOf_append (a b : ZSet) (k : Nat) :
    weightOf (a ++ b) k = weightOf a k + weightOf b k := by
  induction a with
  | nil => simp [weightOf]
  | cons hd rest ih =>
    rcases hd with ⟨k', w⟩
    simp only [List.cons_append, weightOf, ih]
    split <;> omega

private theorem weightOf_map_neg (a : ZSet) (k : Nat) :
    weightOf (a.map (fun (k', w) => (k', -w))) k = -weightOf a k := by
  induction a with
  | nil => simp [weightOf]
  | cons hd rest ih =>
    rcases hd with ⟨k', w⟩
    simp only [List.map_cons, weightOf, ih]
    split <;> omega

private theorem weightOf_map_scale (c : Int) (a : ZSet) (k : Nat) :
    weightOf (a.map (fun (k', w) => (k', c * w))) k = c * weightOf a k := by
  induction a with
  | nil => simp [weightOf]
  | cons hd rest ih =>
    rcases hd with ⟨k', w⟩
    simp only [List.map_cons, weightOf, ih]
    split
    · rw [Int.mul_add]
    · rfl

/-- Theorem 26: `zsetBeq` is a congruence for Z-set addition, negation, and scalar multiplication. -/
theorem zsetBeq_algebra_congruence (a1 a2 b1 b2 : ZSet) (c : Int)
    (ha : zsetBeq a1 a2 = true) (hb : zsetBeq b1 b2 = true) :
    zsetBeq (zsetAdd a1 b1) (zsetAdd a2 b2) = true ∧
    zsetBeq (zsetNeg a1) (zsetNeg a2) = true ∧
    zsetBeq (zsetScale c a1) (zsetScale c a2) = true := by
  have pa := (zsetBeq_eq_true_iff_pointwise a1 a2).mp ha
  have pb := (zsetBeq_eq_true_iff_pointwise b1 b2).mp hb
  refine ⟨?_, ?_, ?_⟩
  · apply (zsetBeq_eq_true_iff_pointwise _ _).mpr
    intro k
    simp [zsetAdd, normalize_weightOf, weightOf_append, pa k, pb k]
  · apply (zsetBeq_eq_true_iff_pointwise _ _).mpr
    intro k
    simp [zsetNeg, normalize_weightOf, weightOf_map_neg, pa k]
  · apply (zsetBeq_eq_true_iff_pointwise _ _).mpr
    intro k
    simp [zsetScale, normalize_weightOf, weightOf_map_scale, pa k]

/-- Theorem 27: Z-set addition is commutative and inverse-cancelling under `zsetBeq`,
    with `zsetAdd a (zsetNeg a)` normalizing literally to `[]`. -/
theorem zset_add_comm_and_exact_cancel (a b : ZSet) :
    zsetBeq (zsetAdd a b) (zsetAdd b a) = true ∧
    zsetAdd a (zsetNeg a) = [] := by
  refine ⟨?_, ?_⟩
  · apply (zsetBeq_eq_true_iff_pointwise _ _).mpr
    intro k
    simp only [zsetAdd, normalize_weightOf, weightOf_append]
    omega
  · apply canonical_eq_of_pointwise (z2 := []) (normalize_canonical _) ⟨trivial, trivial⟩
    intro k
    simp only [zsetNeg, normalize_weightOf, weightOf_append, weightOf_map_neg, weightOf]
    omega

-- ============================================================================
-- Section 6: Runtime Values, Static-vs-Sniffer Execution Soundness (S62)
-- ============================================================================

/-- Stage 1 runtime values. -/
inductive S1Val where
  | vInt  : Int → S1Val
  | vBool : Bool → S1Val
  | vStr  : String → S1Val
  | vArr  : List S1Val → S1Val
  | vZSet : ZSet → S1Val

/-- Value-level typing judgment `HasTy v t`. Static `#zset(#int)` enforces `Canonical`. -/
inductive HasTy : S1Val → S1Ty → Prop where
  | any  (v : S1Val) : HasTy v .tAny
  | int  (n : Int) : HasTy (.vInt n) .tInt
  | bool (b : Bool) : HasTy (.vBool b) .tBool
  | str  (s : String) : HasTy (.vStr s) .tStr
  | zset (z : ZSet) (hcan : Canonical z) : HasTy (.vZSet z) (.tZSet .tInt)

/-- Abstract runtime sniffer table used exclusively by `#any` dynamic equality dispatch. -/
structure SnifferTable where
  dynEq : S1Val → S1Val → Bool

/-- Static equality evaluator: takes NO sniffer table when `d.usesSnifferTable = false`. -/
def evalStaticEq (d : EqDispatch) (v1 v2 : S1Val) : Option Bool :=
  match d, v1, v2 with
  | .eqInt, .vInt a, .vInt b => some (decide (a = b))
  | .eqBool, .vBool a, .vBool b => some (decide (a = b))
  | .eqStr, .vStr a, .vStr b => some (decide (a = b))
  | .eqZSet _, .vZSet z1, .vZSet z2 => some (zsetBeq z1 z2)
  | _, _, _ => none

/-- Full equality evaluator parameterized by a runtime sniffer table for `#any`. -/
def evalEqWithSniffer (tbl : SnifferTable) (d : EqDispatch) (v1 v2 : S1Val) : Option Bool :=
  match d with
  | .eqDynSniffer => some (tbl.dynEq v1 v2)
  | _ => evalStaticEq d v1 v2

/-- Theorem 28: Well-typed `#zset(#int)` equality dispatches statically without sniffer tables,
    never gets stuck, and computes exact canonical structural equality `z1 = z2`. -/
theorem staticEq_zset_progress_and_sound {v1 v2 : S1Val}
    (h1 : HasTy v1 (.tZSet .tInt)) (h2 : HasTy v2 (.tZSet .tInt)) :
    ∃ d, dispatchEq (.tZSet .tInt) (.tZSet .tInt) = some d ∧
      d.usesSnifferTable = false ∧
      ∃ z1 z2, v1 = .vZSet z1 ∧ v2 = .vZSet z2 ∧
        evalStaticEq d v1 v2 = some (zsetBeq z1 z2) ∧
        (evalStaticEq d v1 v2 = some true ↔ z1 = z2) := by
  cases h1 with
  | zset z1 hcan1 =>
    cases h2 with
    | zset z2 hcan2 =>
      refine ⟨.eqZSet .tInt, rfl, rfl, z1, z2, rfl, rfl, rfl, ?_⟩
      simp only [evalStaticEq, Option.some.injEq]
      rw [zsetBeq_eq_true_iff_pointwise]
      exact ⟨fun hpt => canonical_eq_of_pointwise hcan1 hcan2 hpt,
             fun heq => by subst heq; intro _; rfl⟩

/-- Theorem 29: Static `#zset` equality evaluation is completely invariant under arbitrary
    replacement or corruption of the runtime sniffer table. -/
theorem staticEq_zset_immune_to_sniffer_table (tbl1 tbl2 : SnifferTable) (k : S1Ty) (v1 v2 : S1Val) :
    evalEqWithSniffer tbl1 (.eqZSet k) v1 v2 = evalEqWithSniffer tbl2 (.eqZSet k) v1 v2 := rfl

-- ============================================================================
-- Section 7: Negative Counterexamples (Naive Equality & Sniffer Corruption)
-- ============================================================================

/-- Naive unweighted support equality (ignores integer weights). -/
def naiveSupportEq (z1 z2 : ZSet) : Bool :=
  (z1.map Prod.fst).all (fun k => (z2.map Prod.fst).contains k) &&
  (z2.map Prod.fst).all (fun k => (z1.map Prod.fst).contains k)

/-- Naive total-weight-sum equality (ignores per-key distribution). -/
def naiveWeightSum : ZSet → Int
  | [] => 0
  | (_, w) :: rest => w + naiveWeightSum rest

/-- Theorem 30 (Counterexample): Raw list equality rejects reordered and zero-padded
    Z-sets that `zsetBeq` rightly equates, and zero-padded Z-sets violate `Canonical`. -/
theorem counterexample_raw_list_order_and_zero_weight :
    let zOrderA : ZSet := [(1, 2), (2, -1)]
    let zOrderB : ZSet := [(2, -1), (1, 2)]
    let zZeroPad : ZSet := [(1, 2), (3, 0)]
    let zClean   : ZSet := [(1, 2)]
    zOrderA ≠ zOrderB ∧ zsetBeq zOrderA zOrderB = true ∧
    zZeroPad ≠ zClean ∧ zsetBeq zZeroPad zClean = true ∧
    ¬ Canonical zZeroPad := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · intro ⟨_, ⟨_, h0, _⟩⟩
    exact h0 rfl

/-- Theorem 31 (Counterexample): Unweighted support equality and total-weight-sum equality
    both conflate distinct Z-sets that structural `zsetBeq` properly separates. -/
theorem counterexample_unweighted_support_and_weight_sum :
    let zPos1 : ZSet := [(1, 1)]
    let zPos2 : ZSet := [(1, 2)]
    let zBal  : ZSet := [(1, 1), (2, -1)]
    let zEmp  : ZSet := []
    naiveSupportEq zPos1 zPos2 = true ∧ zsetBeq zPos1 zPos2 = false ∧
    naiveWeightSum zBal = naiveWeightSum zEmp ∧ zsetBeq zBal zEmp = false := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Theorem 32 (Counterexample): A corrupted sniffer table breaks reflexivity for `#any`
    dynamic dispatch on identical Z-sets, while static `#zset` dispatch remains sound. -/
theorem counterexample_corrupted_sniffer_breaks_any_not_zset :
    let brokenSniffer : SnifferTable := { dynEq := fun _ _ => false }
    let v : S1Val := .vZSet [(7, 3)]
    dispatchEq .tAny .tAny = some .eqDynSniffer ∧
    evalEqWithSniffer brokenSniffer .eqDynSniffer v v = some false ∧
    dispatchEq (.tZSet .tInt) (.tZSet .tInt) = some (.eqZSet .tInt) ∧
    evalEqWithSniffer brokenSniffer (.eqZSet .tInt) v v = some true := by
  refine ⟨rfl, rfl, rfl, rfl⟩

end ZedVerify.Stage1StaticZsetTypingEqSound
