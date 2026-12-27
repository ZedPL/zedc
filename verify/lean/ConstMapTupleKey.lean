/-
  Constant-Map Lowering, Tuple-Key Bailout, `MapSet` Overwrite,
  Power-of-Two `Mul -> Shl` & Remap Pruning Soundness
  Zero-trust Lean 4 proofs for ZedPL/zedc Wave 5D-20.
  Mechanizes `zed/selfhost/opt/const_map_lower_key.zed`, `zed/selfhost/opt/const_map_lower.zed`,
  `zed/selfhost/opt/const_map_lower_emit.zed`, and `zed/selfhost/opt/bv_peephole.zed` (former MulPow2Shl rule removed/refactored).
-/
namespace ZedVerify.ConstMapTupleKey

/-! ### 1. Core Models: Keys, Constant Maps, `ElseHandle`, Lowering & Remaps -/

inductive ConstKey where
  | kInt (n : Int) | kBool (b : Bool) | kAtom (sym : Nat) | kStr (s : String) | kPair (a b : ConstKey)
deriving DecidableEq, Repr

def ConstKey.isTuple : ConstKey → Bool
  | .kPair _ _ => true
  | _ => false

abbrev ConstMap := List (ConstKey × Int)
abbrev IntMap := List (Int × Int)

def mapGet : ConstMap → ConstKey → Option Int
  | [], _ => none
  | (k0, v0) :: rest, k => if k0 == k then some v0 else mapGet rest k

def mapSet : ConstMap → ConstKey → Int → ConstMap
  | [], k, v => [(k, v)]
  | (k0, v0) :: rest, k, v => if k0 == k then (k0, v) :: rest else (k0, v0) :: mapSet rest k v

def mapMake (pairs : List (ConstKey × Int)) : ConstMap :=
  pairs.foldl (fun acc p => mapSet acc p.1 p.2) []

def mapMakeFirstWins : List (ConstKey × Int) → ConstMap
  | [] => []
  | (k, v) :: rest => (k, v) :: mapMakeFirstWins rest

def keysNodup (m : ConstMap) : Prop := (m.map Prod.fst).Nodup
def hasTupleKey (m : ConstMap) : Bool := m.any (fun e => e.1.isTuple)

def intMapGet : IntMap → Int → Option Int
  | [], _ => none
  | (k0, v0) :: rest, k => if k0 == k then some v0 else intMapGet rest k

def intMapContains (m : IntMap) (k : Int) : Bool := (intMapGet m k).isSome
def invPairs (m : IntMap) : IntMap := m.map (fun p => (p.2, p.1))
def intKeysNodup (m : IntMap) : Prop := (m.map Prod.fst).Nodup
def intValsNodup (m : IntMap) : Prop := (m.map Prod.snd).Nodup

def valsNodupB : List Int → Bool
  | [] => true
  | v :: vs => !(vs.contains v) && valsNodupB vs

inductive EvalOutcome (α : Type) where
  | ok (v : α) | fail (atom : Nat)
deriving DecidableEq, Repr

def elseHandle {α : Type} (body : EvalOutcome α) (handler : Nat → α) : α :=
  match body with | .ok v => v | .fail a => handler a

def checkedInvert (m : IntMap) : EvalOutcome IntMap :=
  if valsNodupB (m.map Prod.snd) then .ok (invPairs m) else .fail 1

def scalarPred (target key : ConstKey) : Bool :=
  match target with | .kPair _ _ => false | _ => target == key

def gammaChainGet : ConstMap → Option Int → ConstKey → Option Int
  | [], dflt, _ => dflt
  | (tk, tv) :: rest, dflt, k => if scalarPred tk k then some tv else gammaChainGet rest dflt k

def lowerMapGet (crypto : Bool) (m : ConstMap) (k : ConstKey) : Option (Option Int) :=
  if crypto || hasTupleKey m then none else some (gammaChainGet m none k)

def execLoweredGet (crypto : Bool) (m : ConstMap) (k : ConstKey) : Option Int :=
  match lowerMapGet crypto m k with | some r => r | none => mapGet m k

def isAffineMap (m : IntMap) (delta : Int) : Prop := ∀ p ∈ m, p.1 + delta = p.2

def rangeMap (lo : Int) : Nat → IntMap
  | 0 => []
  | n + 1 => (lo, lo) :: rangeMap (lo + 1) n

inductive PrimKind where
  | mapMake | mapInverse | mapSet | mapGet | mapContains
deriving DecidableEq, Repr

inductive NodeKind where
  | constNode | prim (op : PrimKind) | gammaNode
deriving DecidableEq, Repr

structure RemapInfo where
  node : Nat
  expected : PrimKind
deriving DecidableEq, Repr

abbrev NodeTable := Nat → Option NodeKind

def remapValid (nodes : NodeTable) (r : RemapInfo) : Bool := nodes r.node == some (.prim r.expected)
def pruneRemaps (nodes : NodeTable) (remaps : List RemapInfo) : List RemapInfo := remaps.filter (remapValid nodes)
def replaceWithConst (nodes : NodeTable) (nid : Nat) : NodeTable :=
  fun n => if n == nid then some .constNode else nodes n

/-! ### 2. `MapSet` Last-Write-Wins Overwrite & `MapMake` Deduplication -/

/-- Theorem 1: `mapSet m k v` always reads back `some v` at key `k`. -/
theorem mapSet_get_same (m : ConstMap) (k : ConstKey) (v : Int) :
    mapGet (mapSet m k v) k = some v := by
  induction m with
  | nil => simp [mapSet, mapGet]
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    by_cases h : k0 = k
    · subst h; simp [mapSet, mapGet]
    · have hf : (k0 == k) = false := beq_eq_false_iff_ne.mpr h
      simp [mapSet, mapGet, hf, ih]

/-- Theorem 2: `mapSet m k v` preserves lookups at every distinct key `k' ≠ k`. -/
theorem mapSet_get_other (m : ConstMap) (k k' : ConstKey) (v : Int) (hne : k ≠ k') :
    mapGet (mapSet m k v) k' = mapGet m k' := by
  induction m with
  | nil =>
    have hf : (k == k') = false := beq_eq_false_iff_ne.mpr hne
    simp [mapSet, mapGet, hf]
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    by_cases h0 : k0 = k
    · subst h0
      have hf : (k0 == k') = false := beq_eq_false_iff_ne.mpr hne
      simp [mapSet, mapGet, hf]
    · have hf0 : (k0 == k) = false := beq_eq_false_iff_ne.mpr h0
      by_cases h1 : k0 = k'
      · subst h1; simp [mapSet, mapGet, hf0]
      · have hf1 : (k0 == k') = false := beq_eq_false_iff_ne.mpr h1
        simp [mapSet, mapGet, hf0, hf1, ih]

/-- Theorem 3: `mapSet` keys membership is exactly `{k} ∪ keys(m)`. -/
theorem mem_keys_mapSet (m : ConstMap) (k q : ConstKey) (v : Int) :
    q ∈ (mapSet m k v).map Prod.fst ↔ q = k ∨ q ∈ m.map Prod.fst := by
  induction m with
  | nil => simp [mapSet]
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    by_cases h0 : k0 = k
    · subst h0
      simp only [mapSet, beq_self_eq_true, ↓reduceIte, List.map_cons, List.mem_cons]
      constructor
      · intro h; exact h.elim Or.inl (fun hm => Or.inr (Or.inr hm))
      · intro h; rcases h with rfl | (rfl | hm)
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr hm
    · have hf0 : (k0 == k) = false := beq_eq_false_iff_ne.mpr h0
      simp only [mapSet, hf0, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons, ih]
      constructor
      · intro h; rcases h with rfl | (rfl | hm)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hm)
      · intro h; rcases h with rfl | (rfl | hm)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hm)

/-- Theorem 4: `mapSet` preserves key uniqueness (`keysNodup`). -/
theorem mapSet_preserves_nodup (m : ConstMap) (k : ConstKey) (v : Int) (hnd : keysNodup m) :
    keysNodup (mapSet m k v) := by
  induction m with
  | nil => simp [keysNodup, mapSet]
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    simp only [keysNodup, List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hnotin, htl⟩
    by_cases h0 : k0 = k
    · subst h0; simpa [keysNodup, mapSet] using And.intro hnotin htl
    · have hf0 : (k0 == k) = false := beq_eq_false_iff_ne.mpr h0
      simp only [keysNodup, mapSet, hf0, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih htl⟩
      intro hmem; rw [mem_keys_mapSet] at hmem
      rcases hmem with rfl | htlmem
      · exact h0 rfl
      · exact hnotin htlmem

/-- Theorem 5: Successive `MapSet` overwrites obey last-write-wins for every query key. -/
theorem mapSet_overwrite_last_wins (m : ConstMap) (k q : ConstKey) (v1 v2 : Int) :
    mapGet (mapSet (mapSet m k v1) k v2) q = mapGet (mapSet m k v2) q := by
  by_cases h : k = q
  · subst h; rw [mapSet_get_same, mapSet_get_same]
  · rw [mapSet_get_other _ k q v2 h, mapSet_get_other _ k q v1 h, mapSet_get_other _ k q v2 h]

/-- Theorem 6: `mapMake` preserves last-write-wins at the final pair. -/
theorem mapMake_snoc_last_wins (pairs : List (ConstKey × Int)) (k : ConstKey) (v : Int) :
    mapGet (mapMake (pairs ++ [(k, v)])) k = some v := by
  simp [mapMake, List.foldl_append, mapSet_get_same]

/-- Theorem 7: `mapMake` always produces a key-unique `ConstMap`. -/
theorem mapMake_preserves_nodup (pairs : List (ConstKey × Int)) :
    keysNodup (mapMake pairs) := by
  suffices h : ∀ (acc : ConstMap), keysNodup acc →
      keysNodup (pairs.foldl (fun a p => mapSet a p.1 p.2) acc) by
    exact h [] (by simp [keysNodup])
  induction pairs with
  | nil => intro acc hacc; exact hacc
  | cons p ps ih => intro acc hacc; exact ih (mapSet acc p.1 p.2) (mapSet_preserves_nodup acc p.1 p.2 hacc)

/-! ### 3. Constant-Map `ElseHandle` Inverse Lookup Table Soundness -/

/-- Theorem 8: Pure collision-free `ElseHandle` over `MapInverse` unwraps identically to `invPairs`. -/
theorem elseHandle_pure_invert_unwrap (m : IntMap) (handler : Nat → IntMap)
    (hnocol : valsNodupB (m.map Prod.snd) = true) :
    elseHandle (checkedInvert m) handler = invPairs m := by
  simp [elseHandle, checkedInvert, hnocol]

/-- Theorem 9: `invPairs` is an exact involution (`m.inv.inv = m`). -/
theorem invPairs_involution (m : IntMap) :
    invPairs (invPairs m) = m := by
  induction m with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨k, v⟩; simp [invPairs] at ih ⊢; exact ih

/-- Theorem 10: For any `(k, v) ∈ m` with distinct values, `invPairs m` maps `v` back to `some k`. -/
theorem invPairs_get_of_mem (m : IntMap) (k v : Int)
    (hnd : intValsNodup m) (hmem : (k, v) ∈ m) :
    intMapGet (invPairs m) v = some k := by
  induction m with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    simp only [intValsNodup, List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hnotin, htl⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with heq | hmemtl
    · injection heq with hk hv; subst hk; subst hv; simp [invPairs, intMapGet]
    · have hne : v0 ≠ v := by
        intro hv; subst hv; exact hnotin (List.mem_map.mpr ⟨(k, v0), hmemtl, rfl⟩)
      have hf : (v0 == v) = false := beq_eq_false_iff_ne.mpr hne
      simp [invPairs, intMapGet, hf]; exact ih htl hmemtl

/-- Theorem 11: Successful `intMapGet m k = some v` witnesses membership `(k, v) ∈ m`. -/
theorem intMapGet_mem (m : IntMap) (k v : Int) (h : intMapGet m k = some v) :
    (k, v) ∈ m := by
  induction m with
  | nil => simp [intMapGet] at h
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    simp only [intMapGet] at h
    by_cases heq : k0 = k
    · subst heq; simp at h; subst h; exact List.mem_cons_self
    · have hf : (k0 == k) = false := beq_eq_false_iff_ne.mpr heq
      simp [hf] at h; exact List.mem_cons_of_mem _ (ih h)

/-- Theorem 12: Bijective forward-to-inverse lookup roundtrip (`m.inv[m[k]] = some k`). -/
theorem invPairs_roundtrip_fwd_inv (m : IntMap) (k v : Int)
    (hnd : intValsNodup m) (hget : intMapGet m k = some v) :
    intMapGet (invPairs m) v = some k :=
  invPairs_get_of_mem m k v hnd (intMapGet_mem m k v hget)

/-- Theorem 13: Bijective inverse-to-forward lookup roundtrip (`m[m.inv[v]] = some v`). -/
theorem invPairs_roundtrip_inv_fwd (m : IntMap) (k v : Int)
    (hnd : intKeysNodup m) (hget : intMapGet (invPairs m) v = some k) :
    intMapGet m k = some v := by
  have hval : intValsNodup (invPairs m) := by
    unfold intValsNodup
    have hswap : (invPairs m).map Prod.snd = m.map Prod.fst := by
      induction m with | nil => rfl | cons p _ _ => rcases p with ⟨a, b⟩; simp [invPairs]
    rw [hswap]; exact hnd
  have hback := invPairs_roundtrip_fwd_inv (invPairs m) v k hval hget
  rw [invPairs_involution] at hback; exact hback

/-! ### 4. Tuple-Key Bailout, `@cryptosafe` Guard, Affine & Range Lowering -/

/-- Theorem 14: Scalar `Gamma` chain lowering is exact whenever `hasTupleKey m = false`. -/
theorem gammaChain_sound_scalar (m : ConstMap) (k : ConstKey) (hnotup : hasTupleKey m = false) :
    gammaChainGet m none k = mapGet m k := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    simp only [hasTupleKey, List.any_cons, Bool.or_eq_false_iff] at hnotup
    rcases hnotup with ⟨hk0, htl⟩
    have hpred : scalarPred k0 k = (k0 == k) := by
      cases k0 with
      | kPair _ _ => simp [ConstKey.isTuple] at hk0
      | kInt _ => rfl | kBool _ => rfl | kAtom _ => rfl | kStr _ => rfl
    simp [gammaChainGet, mapGet, hpred, ih htl]

/-- Theorem 15: Fail-closed `execLoweredGet` preserves exact `mapGet` for ALL maps & keys. -/
theorem execLoweredGet_fail_closed_sound (crypto : Bool) (m : ConstMap) (k : ConstKey) :
    execLoweredGet crypto m k = mapGet m k := by
  unfold execLoweredGet lowerMapGet
  by_cases h : (crypto || hasTupleKey m) = true
  · simp [h]
  · have hfalse : (crypto || hasTupleKey m) = false := Bool.eq_false_iff.mpr h
    have hnotup : hasTupleKey m = false := (Bool.or_eq_false_iff.mp hfalse).2
    simp [hfalse, gammaChain_sound_scalar m k hnotup]

/-- Theorem 16: Any map containing a tuple key forces fail-closed bailout (`none`). -/
theorem tuple_key_forces_bailout (crypto : Bool) (m : ConstMap) (k : ConstKey)
    (htup : hasTupleKey m = true) : lowerMapGet crypto m k = none := by
  simp [lowerMapGet, htup]

/-- Theorem 17: `@cryptosafe` regions always force fail-closed bailout (`none`). -/
theorem cryptosafe_forces_bailout (m : ConstMap) (k : ConstKey) :
    lowerMapGet true m k = none := by
  simp [lowerMapGet]

/-- Theorem 18: Affine `Int -> Int` lowering `k + delta` matches `intMapGet` on every key in `m`. -/
theorem affine_int_get_sound (m : IntMap) (delta k v : Int)
    (haff : isAffineMap m delta) (hget : intMapGet m k = some v) : k + delta = v :=
  haff (k, v) (intMapGet_mem m k v hget)

/-- Theorem 19: Contiguous integer range `rangeMap lo n` membership equals `lo ≤ k && k < lo + n`. -/
theorem contiguous_range_contains_sound (lo : Int) (n : Nat) (k : Int) :
    intMapContains (rangeMap lo n) k = (decide (lo ≤ k) && decide (k < lo + n)) := by
  induction n generalizing lo with
  | zero =>
    simp only [rangeMap, intMapContains, intMapGet, Option.isSome_none, Int.ofNat_zero, Int.add_zero]
    by_cases h : lo ≤ k
    · have hlt : ¬ (k < lo) := by omega
      simp [h, hlt]
    · simp [h]
  | succ m ih =>
    simp only [rangeMap, intMapContains, intMapGet]
    by_cases heq : lo = k
    · subst heq; simp; omega
    · have hf : (lo == k) = false := beq_eq_false_iff_ne.mpr heq
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih (lo + 1); simp only [intMapContains] at hrec; rw [hrec]
      by_cases hlo : lo ≤ k
      · have hlo1 : lo + 1 ≤ k := by omega
        have hsum : (lo + 1 + (m : Int)) = lo + ((m + 1 : Nat) : Int) := by omega
        rw [hsum]; simp [hlo, hlo1]
      · have hlo1 : ¬ (lo + 1 ≤ k) := by omega
        simp [hlo, hlo1]

/-! ### 5. Power-of-Two `Mul -> Shl` Equivalence (`BitVec 64`, `UInt64`, `Int64`) -/

/-- Theorem 20: Bit-vector `Mul -> Shl` equivalence: `x * (1#64 <<< k) = x <<< k`. -/
theorem bv64_mul_pow2_eq_shl (x : BitVec 64) (k : Nat) : x * (1#64 <<< k) = x <<< k := by
  have h1 : (1#64 : BitVec 64) <<< k = BitVec.twoPow 64 k := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.one_mul]
  rw [h1, BitVec.mul_twoPow_eq_shiftLeft]

/-- Theorem 21: Unsigned 64-bit `Mul -> Shl` equivalence (`zed/selfhost/opt/bv_peephole.zed`). -/
theorem uint64_mul_pow2_eq_shl (x : UInt64) (k : Nat) :
    x * ((1 : UInt64) <<< UInt64.ofNat k) = x <<< UInt64.ofNat k := by
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_mul, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftLeft]
  exact bv64_mul_pow2_eq_shl x.toBitVec _

/-- Theorem 22: Signed 64-bit two's-complement `Mul -> Shl` equivalence (`zed/selfhost/opt/bv_peephole.zed`). -/
theorem int64_mul_pow2_eq_shl (x : Int64) (k : Nat) :
    x * ((1 : Int64) <<< Int64.ofNat k) = x <<< Int64.ofNat k := by
  apply Int64.toBitVec_inj.mp
  rw [Int64.toBitVec_mul, Int64.toBitVec_shiftLeft, Int64.toBitVec_shiftLeft]
  exact bv64_mul_pow2_eq_shl x.toBitVec _

/-! ### 6. Remap Pruning Exactness (`module.remaps.retain`) -/

/-- Theorem 23: Every surviving remap entry references a live node with matching `PrimKind`. -/
theorem prune_remaps_sound (nodes : NodeTable) (remaps : List RemapInfo) (r : RemapInfo)
    (h : r ∈ pruneRemaps nodes remaps) : nodes r.node = some (.prim r.expected) := by
  simp only [pruneRemaps, List.mem_filter, remapValid, beq_iff_eq] at h; exact h.2

/-- Theorem 24: Every valid remap entry in `remaps` is preserved by `pruneRemaps`. -/
theorem prune_remaps_complete (nodes : NodeTable) (remaps : List RemapInfo) (r : RemapInfo)
    (hmem : r ∈ remaps) (hkind : nodes r.node = some (.prim r.expected)) :
    r ∈ pruneRemaps nodes remaps := by
  simp only [pruneRemaps, List.mem_filter, remapValid, beq_iff_eq]; exact ⟨hmem, hkind⟩

/-- Theorem 25: Replacing node `nid` with `constNode` evicts all remap entries targeting `nid`. -/
theorem prune_remaps_evicts_folded (nodes : NodeTable) (remaps : List RemapInfo)
    (nid : Nat) (r : RemapInfo) (h : r ∈ pruneRemaps (replaceWithConst nodes nid) remaps) :
    r.node ≠ nid := by
  have hk := prune_remaps_sound (replaceWithConst nodes nid) remaps r h
  intro heq; subst heq; simp [replaceWithConst] at hk

/-- Theorem 26: `pruneRemaps` is idempotent. -/
theorem prune_remaps_idempotent (nodes : NodeTable) (remaps : List RemapInfo) :
    pruneRemaps nodes (pruneRemaps nodes remaps) = pruneRemaps nodes remaps := by
  induction remaps with
  | nil => rfl
  | cons r rs ih =>
    simp only [pruneRemaps] at ih ⊢
    cases hv : remapValid nodes r <;> simp [hv, ih]

/-! ### 7. Negative Controls (Counterexamples When Preconditions Are Dropped) -/

/-- Negative Control 1: Dropping last-write-wins duplicate-key precedence returns stale value `10 ≠ 20`. -/
theorem neg_drop_dup_key_precedence :
    let ps : List (ConstKey × Int) := [(.kInt 1, 10), (.kInt 1, 20)]
    mapGet (mapMake ps) (.kInt 1) = some 20 ∧ mapGet (mapMakeFirstWins ps) (.kInt 1) ≠ some 20 := by
  decide

/-- Negative Control 2: Dropping tuple-key bailout breaks lookup (`gammaChainGet` returns `none ≠ some 42`). -/
theorem neg_drop_tuple_key_bailout :
    let tk : ConstKey := .kPair (.kInt 1) (.kInt 2)
    let m : ConstMap := [(tk, 42)]
    mapGet m tk = some 42 ∧ gammaChainGet m none tk ≠ some 42 := by
  decide

/-- Negative Control 3: Dropping `valsNodup` collision guard breaks `ElseHandle` unwrap vs `#collision`. -/
theorem neg_drop_collision_guard_elsehandle :
    let m : IntMap := [(1, 10), (2, 10)]
    elseHandle (checkedInvert m) (fun _ => []) = [] ∧ invPairs m ≠ [] := by
  decide

/-- Negative Control 4: Dropping the `k < 64` shift-width bound breaks `UInt64` shift vs exact `BitVec 64`. -/
theorem neg_drop_shl_width_bound :
    ((1 : UInt64) <<< UInt64.ofNat 64).toBitVec ≠ ((1#64 : BitVec 64) <<< 64) := by
  intro h
  have h1 : (((1 : UInt64) <<< UInt64.ofNat 64).toBitVec).toNat = 1 := by
    rw [UInt64.toBitVec_shiftLeft]; simp
  have h2 : (((1#64 : BitVec 64) <<< 64)).toNat = 0 := by
    rw [BitVec.toNat_shiftLeft]; simp
  rw [h] at h1; omega

/-- Negative Control 5: Dropping `pruneRemaps` after folding node `7` leaves a stale remap. -/
theorem neg_drop_remap_pruning :
    let nodes : NodeTable := fun n => if n == 7 then some (.prim .mapInverse) else none
    let folded := replaceWithConst nodes 7
    let r : RemapInfo := { node := 7, expected := .mapInverse }
    remapValid nodes r = true ∧ remapValid folded r = false := by
  decide

/-! ### 8. Zero-Trust Axiom Audit Guards (Every Theorem) -/

#print axioms ZedVerify.ConstMapTupleKey.mapSet_get_same
#print axioms ZedVerify.ConstMapTupleKey.mapSet_get_other
#print axioms ZedVerify.ConstMapTupleKey.mem_keys_mapSet
#print axioms ZedVerify.ConstMapTupleKey.mapSet_preserves_nodup
#print axioms ZedVerify.ConstMapTupleKey.mapSet_overwrite_last_wins
#print axioms ZedVerify.ConstMapTupleKey.mapMake_snoc_last_wins
#print axioms ZedVerify.ConstMapTupleKey.mapMake_preserves_nodup
#print axioms ZedVerify.ConstMapTupleKey.elseHandle_pure_invert_unwrap
#print axioms ZedVerify.ConstMapTupleKey.invPairs_involution
#print axioms ZedVerify.ConstMapTupleKey.invPairs_get_of_mem
#print axioms ZedVerify.ConstMapTupleKey.intMapGet_mem
#print axioms ZedVerify.ConstMapTupleKey.invPairs_roundtrip_fwd_inv
#print axioms ZedVerify.ConstMapTupleKey.invPairs_roundtrip_inv_fwd
#print axioms ZedVerify.ConstMapTupleKey.gammaChain_sound_scalar
#print axioms ZedVerify.ConstMapTupleKey.execLoweredGet_fail_closed_sound
#print axioms ZedVerify.ConstMapTupleKey.tuple_key_forces_bailout
#print axioms ZedVerify.ConstMapTupleKey.cryptosafe_forces_bailout
#print axioms ZedVerify.ConstMapTupleKey.affine_int_get_sound
#print axioms ZedVerify.ConstMapTupleKey.contiguous_range_contains_sound
#print axioms ZedVerify.ConstMapTupleKey.bv64_mul_pow2_eq_shl
#print axioms ZedVerify.ConstMapTupleKey.uint64_mul_pow2_eq_shl
#print axioms ZedVerify.ConstMapTupleKey.int64_mul_pow2_eq_shl
#print axioms ZedVerify.ConstMapTupleKey.prune_remaps_sound
#print axioms ZedVerify.ConstMapTupleKey.prune_remaps_complete
#print axioms ZedVerify.ConstMapTupleKey.prune_remaps_evicts_folded
#print axioms ZedVerify.ConstMapTupleKey.prune_remaps_idempotent
#print axioms ZedVerify.ConstMapTupleKey.neg_drop_dup_key_precedence
#print axioms ZedVerify.ConstMapTupleKey.neg_drop_tuple_key_bailout
#print axioms ZedVerify.ConstMapTupleKey.neg_drop_collision_guard_elsehandle
#print axioms ZedVerify.ConstMapTupleKey.neg_drop_shl_width_bound
#print axioms ZedVerify.ConstMapTupleKey.neg_drop_remap_pruning

end ZedVerify.ConstMapTupleKey
