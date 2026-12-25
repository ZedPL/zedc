/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof:
  CLAUDE_AUDIT C47 — Dedicated `#iset` S1Type, Value-Based Structural Equality/Hashing for
  `IntervalSet` and `ZSet` in `Map`/`Set`, Perceus Zero-Leak Overwrite Invariant, and
  Static Rejection of Mixed `IntervalSet`/`Set` Unions.

  Mirrors:
    - `zed/selfhost/stage1_driver/s1_types.zed` (`S1Type` with dedicated `#iset`)
    - `zed/selfhost/stage1_driver/lower_builtins_ext.zed` (`lower_set_alg_checked`)
    - `zed/selfhost/stage1_driver/rt_shim.c` (`S1_AUX_ISET`, `s1_val_eq`, `s1_map_set_rc`)
    - `zed/selfhost/stage1_driver/tests/audit_rt_shim_c1_c11_c12_c13_c33_c37_rtg_tests.zed`
    - `zed/selfhost/stage1_driver/tests/audit_c32_c36_c41_c42_c45_s10_rtg_tests.zed`

  Zero external imports, zero `sorry`, zero custom axioms, `--trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.Stage1C47IntervalSetDistinctTypeSound

/-! ## 1. Dedicated `#iset` Static Type and Mixed `IntervalSet`/`Set` Rejection -/

inductive S1Type where
  | tInt
  | tStr
  | tBool
  | tISet
  | tSet (elem : S1Type)
  | tZSet (k v : S1Type)
  | tMap (k v : S1Type)
  | tAny
  deriving DecidableEq, Repr

inductive SetAlgOp where
  | union
  | intersect
  | diff
  deriving DecidableEq, Repr

inductive CheckErr where
  | invalidMixedSetOp
  | typeMismatch
  deriving DecidableEq, Repr

inductive RtTag where
  | tagInt
  | tagISet    -- S1_KIND_STR with S1_AUX_ISET = 2
  | tagMapNode -- S1_KIND_MAP_NODE (ordinary Set / Map)
  | tagZSet    -- S1_KIND_MAP_NODE tracked in g_zset_tab
  deriving DecidableEq, Repr

def valHasType : RtTag → S1Type → Prop
  | .tagInt, .tInt => True
  | .tagISet, .tISet => True
  | .tagMapNode, .tSet _ => True
  | .tagMapNode, .tMap _ _ => True
  | .tagZSet, .tZSet _ _ => True
  | _, _ => False

/-- Static type checker for `union` / `intersect` / `diff` with dedicated `#iset`. -/
def checkSetAlg (lhs rhs : S1Type) (_op : SetAlgOp) : Except CheckErr S1Type :=
  match lhs, rhs with
  | .tISet, .tISet => .ok .tISet
  | .tSet a, .tSet b => if a = b then .ok (.tSet a) else .error .typeMismatch
  | .tISet, .tSet _ => .error .invalidMixedSetOp
  | .tSet _, .tISet => .error .invalidMixedSetOp
  | _, _ => .error .typeMismatch

/-- Pre-C47 buggy typing where `IntervalSet` was aliased to `#set(#int)`. -/
def buggyISetTy : S1Type := .tSet .tInt

theorem checkSetAlg_rejects_mixed_iset_set (e : S1Type) (op : SetAlgOp) :
    checkSetAlg .tISet (.tSet e) op = .error .invalidMixedSetOp ∧
    checkSetAlg (.tSet e) .tISet op = .error .invalidMixedSetOp := by
  exact ⟨rfl, rfl⟩

theorem checkSetAlg_sound_preservation {lhs rhs out : S1Type} {op : SetAlgOp}
    {tagL tagR : RtTag}
    (hchk : checkSetAlg lhs rhs op = .ok out)
    (hL : valHasType tagL lhs)
    (hR : valHasType tagR rhs) :
    tagL = tagR ∧ valHasType tagL out := by
  cases lhs <;> cases rhs <;> simp [checkSetAlg] at hchk
  · subst hchk
    cases tagL <;> cases tagR <;> simp [valHasType] at hL hR ⊢
  · rename_i a b
    split at hchk
    · injection hchk with hout
      subst hout
      cases tagL <;> cases tagR <;> simp [valHasType] at hL hR ⊢
    · cases hchk

/-- Negative control 1: aliasing `IntervalSet` to `#set(#int)` lets mixed `IntervalSet`/`Set`
    unions pass static checking despite incompatible runtime tags (`tagISet ≠ tagMapNode`). -/
theorem neg_control_buggy_set_int_allows_mixed_union :
    checkSetAlg buggyISetTy (.tSet .tInt) .union = .ok (.tSet .tInt) ∧
    RtTag.tagISet ≠ RtTag.tagMapNode := by
  refine ⟨rfl, ?_⟩
  intro h
  cases h

/-! ## 2. Canonical `IntervalSet` & `ZSet` Normalization, Equality, and Hashing -/

structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Inserts closed interval `[lo, hi]` into a sorted, disjoint, non-adjacent list, coalescing
    overlapping or adjacent intervals (`hi₁ + 1 ≥ lo₂`). Empty ranges (`lo > hi`) are ignored. -/
def insertInterval (iv : Interval) : List Interval → List Interval
  | [] => if iv.lo ≤ iv.hi then [iv] else []
  | h :: t =>
    if iv.lo > iv.hi then
      h :: t
    else if iv.hi + 1 < h.lo then
      iv :: h :: t
    else if h.hi + 1 < iv.lo then
      h :: insertInterval iv t
    else
      insertInterval ⟨min iv.lo h.lo, max iv.hi h.hi⟩ t

def normISet (raw : List Interval) : List Interval :=
  raw.foldl (fun acc iv => insertInterval iv acc) []

/-- Inserts `(k, w)` into a canonical Z-set (sorted by `k`, zero weights pruned). -/
def zsetInsert (k w : Int) : List (Int × Int) → List (Int × Int)
  | [] => if w = 0 then [] else [(k, w)]
  | (k0, w0) :: t =>
    if k < k0 then
      if w = 0 then (k0, w0) :: t else (k, w) :: (k0, w0) :: t
    else if k0 < k then
      (k0, w0) :: zsetInsert k w t
    else
      let w' := w0 + w
      if w' = 0 then t else (k0, w') :: t

def normZSet (raw : List (Int × Int)) : List (Int × Int) :=
  raw.foldl (fun acc p => zsetInsert p.1 p.2 acc) []

/-- Heap-allocated key value carrying its physical pointer `addr` alongside canonical content. -/
inductive KeyVal where
  | kInt (n : Int)
  | kISet (addr : Nat) (segs : List Interval)
  | kZSet (addr : Nat) (entries : List (Int × Int))
  deriving DecidableEq, Repr

/-- Value-based structural equality ignoring heap pointer identity (`s1_val_eq` C47). -/
def valEq : KeyVal → KeyVal → Bool
  | .kInt a, .kInt b => decide (a = b)
  | .kISet _ sa, .kISet _ sb => decide (sa = sb)
  | .kZSet _ za, .kZSet _ zb => decide (za = zb)
  | _, _ => false

/-- Pre-C47 buggy pointer-identity equality for heap-allocated `IntervalSet`/`ZSet` keys. -/
def buggyPtrEq : KeyVal → KeyVal → Bool
  | .kInt a, .kInt b => decide (a = b)
  | .kISet pa _, .kISet pb _ => decide (pa = pb)
  | .kZSet pa _, .kZSet pb _ => decide (pa = pb)
  | _, _ => false

def intTagNat : Int → Nat
  | Int.ofNat n => 2 * n
  | Int.negSucc n => 2 * n + 1

def hashStep (h x : Nat) : Nat :=
  (h * 16777619 + x + 1) % 2147483647

def hashIntervals (segs : List Interval) : Nat :=
  segs.foldl (fun h iv => hashStep (hashStep h (intTagNat iv.lo)) (intTagNat iv.hi)) 2166136261

def hashZEntries (entries : List (Int × Int)) : Nat :=
  entries.foldl (fun h p => hashStep (hashStep h (intTagNat p.1)) (intTagNat p.2)) 2166136261

/-- Value-based structural hash over canonical content, independent of heap pointer `addr`. -/
def valHash : KeyVal → Nat
  | .kInt n => hashStep 11 (intTagNat n)
  | .kISet _ segs => hashStep 23 (hashIntervals segs)
  | .kZSet _ entries => hashStep 37 (hashZEntries entries)

theorem valEq_refl (k : KeyVal) : valEq k k = true := by
  cases k <;> simp [valEq]

theorem valEq_symm {a b : KeyVal} (h : valEq a b = true) : valEq b a = true := by
  cases a <;> cases b <;> simp [valEq] at h ⊢ <;> exact h.symm

theorem valEq_trans {a b c : KeyVal} (hab : valEq a b = true) (hbc : valEq b c = true) :
    valEq a c = true := by
  cases a <;> cases b <;> cases c <;> simp [valEq] at hab hbc ⊢ <;> exact hab.trans hbc

/-- Fundamental hash-table contract: structurally equal keys always produce equal hashes,
    even when allocated at distinct heap addresses. -/
theorem valEq_sound_hash_congruence {a b : KeyVal} (h : valEq a b = true) :
    valHash a = valHash b := by
  cases a <;> cases b <;> simp [valEq] at h <;> subst h <;> rfl

/-! ## 3. Map / Set Deduplication of Equal `IntervalSet` and `ZSet` Keys -/

def mapInsert (eq : KeyVal → KeyVal → Bool) (m : List (KeyVal × Nat)) (k : KeyVal) (v : Nat) :
    List (KeyVal × Nat) :=
  match m with
  | [] => [(k, v)]
  | (k0, v0) :: t =>
    if eq k0 k then (k0, v) :: t else (k0, v0) :: mapInsert eq t k v

def mapGet (eq : KeyVal → KeyVal → Bool) (m : List (KeyVal × Nat)) (k : KeyVal) : Option Nat :=
  match m with
  | [] => none
  | (k0, v0) :: t => if eq k0 k then some v0 else mapGet eq t k

def NoDupKeys (eq : KeyVal → KeyVal → Bool) (m : List (KeyVal × Nat)) : Prop :=
  m.Pairwise (fun a b => eq a.1 b.1 = false)

theorem mapInsert_mem_key_of_mem {m : List (KeyVal × Nat)} {k : KeyVal} {v : Nat}
    {p : KeyVal × Nat} (hp : p ∈ mapInsert valEq m k v) :
    p.1 = k ∨ ∃ q ∈ m, q.1 = p.1 := by
  induction m with
  | nil =>
    simp [mapInsert] at hp
    left; exact congrArg Prod.fst hp
  | cons hd tl ih =>
    simp only [mapInsert] at hp
    split at hp
    · simp at hp
      rcases hp with rfl | htl
      · right; exact ⟨hd, by simp, rfl⟩
      · right; exact ⟨p, by simp [htl], rfl⟩
    · simp at hp
      rcases hp with rfl | htl
      · right; exact ⟨hd, by simp, rfl⟩
      · rcases ih htl with hpk | ⟨q, hq, hqp⟩
        · left; exact hpk
        · right; exact ⟨q, by simp [hq], hqp⟩

theorem mapInsert_preserves_noDupKeys {m : List (KeyVal × Nat)} {k : KeyVal} {v : Nat}
    (hnd : NoDupKeys valEq m) :
    NoDupKeys valEq (mapInsert valEq m k v) := by
  induction m with
  | nil =>
    simp [NoDupKeys, mapInsert]
  | cons hd tl ih =>
    simp only [NoDupKeys, List.pairwise_cons] at hnd
    rcases hnd with ⟨hhd, htl⟩
    simp only [mapInsert]
    split
    · simp only [NoDupKeys, List.pairwise_cons]
      exact ⟨hhd, htl⟩
    · rename_i hne
      simp only [NoDupKeys, List.pairwise_cons]
      refine ⟨?_, ih htl⟩
      intro p hp
      rcases mapInsert_mem_key_of_mem hp with hpk | ⟨q, hq, hqp⟩
      · rw [hpk]
        cases h : valEq hd.1 k
        · rfl
        · exact absurd h hne
      · rw [← hqp]
        exact hhd q hq

theorem mapInsert_dedup_equal_keys {k1 k2 : KeyVal} {v1 v2 : Nat}
    (heq : valEq k1 k2 = true) :
    (mapInsert valEq (mapInsert valEq [] k1 v1) k2 v2).length = 1 ∧
    mapGet valEq (mapInsert valEq (mapInsert valEq [] k1 v1) k2 v2) k1 = some v2 ∧
    mapGet valEq (mapInsert valEq (mapInsert valEq [] k1 v1) k2 v2) k2 = some v2 := by
  simp [mapInsert, mapGet, heq, valEq_refl]

/-- Concrete C47 deduplication: `IntervalSet([0..=5, 6..=10])` (addr 100) and
    `IntervalSet([0..=10])` (addr 200) coalesce identically and deduplicate in `Map`. -/
theorem iset_coalesced_map_dedup :
    let is1 := KeyVal.kISet 100 (normISet [⟨0, 5⟩, ⟨6, 10⟩])
    let is2 := KeyVal.kISet 200 (normISet [⟨0, 10⟩])
    let m := mapInsert valEq (mapInsert valEq [] is1 1) is2 2
    valEq is1 is2 = true ∧ valHash is1 = valHash is2 ∧ m.length = 1 ∧ mapGet valEq m is2 = some 2 := by
  decide

/-- Concrete C47 deduplication: `ZSet` built from `[(1, 10), (2, 20)]` (addr 300) and
    `[(2, 20), (1, 10)]` (addr 400) normalize identically and deduplicate in `Map`. -/
theorem zset_reordered_map_dedup :
    let z1 := KeyVal.kZSet 300 (normZSet [(1, 10), (2, 20)])
    let z2 := KeyVal.kZSet 400 (normZSet [(2, 20), (1, 10)])
    let m := mapInsert valEq (mapInsert valEq [] z1 1) z2 2
    valEq z1 z2 = true ∧ valHash z1 = valHash z2 ∧ m.length = 1 ∧ mapGet valEq m z2 = some 2 := by
  decide

/-- Negative control 2: pre-C47 pointer-identity equality (`buggyPtrEq`) fails to deduplicate
    equal `IntervalSet` and `ZSet` values allocated at distinct heap addresses. -/
theorem neg_control_ptr_eq_duplicates_equal_isets_and_zsets :
    let is1 := KeyVal.kISet 100 (normISet [⟨0, 5⟩, ⟨6, 10⟩])
    let is2 := KeyVal.kISet 200 (normISet [⟨0, 10⟩])
    let z1 := KeyVal.kZSet 300 (normZSet [(1, 10), (2, 20)])
    let z2 := KeyVal.kZSet 400 (normZSet [(2, 20), (1, 10)])
    (mapInsert buggyPtrEq (mapInsert buggyPtrEq [] is1 1) is2 2).length = 2 ∧
    (mapInsert buggyPtrEq (mapInsert buggyPtrEq [] z1 1) z2 2).length = 2 := by
  decide

/-! ## 4. Perceus Zero-Leak Overwrite Invariant -/

/-- Perceus RC heap + owning Map table storing `(keyAddr, valAddr)` heap-pointer pairs. -/
structure RcMapState where
  entries : List (Nat × Nat)
  heapRc : Nat → Nat

def incRc (rc : Nat → Nat) (a : Nat) : Nat → Nat :=
  fun x => if x = a then rc x + 1 else rc x

def decRc (rc : Nat → Nat) (a : Nat) : Nat → Nat :=
  fun x => if x = a then rc x - 1 else rc x

/-- Exact count of owning references to heap address `a` held inside `entries`. -/
def refCountInMap (a : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (k, v) :: t => (if a = k then 1 else 0) + (if a = v then 1 else 0) + refCountInMap a t

/-- Perceus zero-leak invariant: every heap address's refcount equals the exact number of
    owning slots referencing it (no leaks and no premature drops). -/
def ZeroLeakInvariant (st : RcMapState) : Prop :=
  ∀ a, st.heapRc a = refCountInMap a st.entries

/-- Perceus-sound `s1_map_set_rc` update:
    - On structural key match `(oldK, oldV)`: retain `newV`, drop `oldV`, keep `oldK`.
    - On miss: retain `newK` and `newV`, insert `(newK, newV)`. -/
def perceusMapSetAux (kEq : Nat → Nat → Bool) (newK newV : Nat) :
    List (Nat × Nat) → (Nat → Nat) → RcMapState
  | [], rc =>
    ⟨[(newK, newV)], incRc (incRc rc newK) newV⟩
  | (oldK, oldV) :: t, rc =>
    if kEq oldK newK then
      ⟨(oldK, newV) :: t, decRc (incRc rc newV) oldV⟩
    else
      let res := perceusMapSetAux kEq newK newV t rc
      ⟨(oldK, oldV) :: res.entries, res.heapRc⟩

def perceusMapSet (st : RcMapState) (kEq : Nat → Nat → Bool) (newK newV : Nat) : RcMapState :=
  perceusMapSetAux kEq newK newV st.entries st.heapRc

/-- Buggy overwrite that retains `newV` and overwrites the slot without dropping `oldV`. -/
def buggyOverwriteNoDrop (st : RcMapState) (kEq : Nat → Nat → Bool) (newK newV : Nat) : RcMapState :=
  match st.entries with
  | [] => ⟨[(newK, newV)], incRc (incRc st.heapRc newK) newV⟩
  | (oldK, oldV) :: t =>
    if kEq oldK newK then
      ⟨(oldK, newV) :: t, incRc st.heapRc newV⟩
    else
      ⟨(oldK, oldV) :: t, st.heapRc⟩

private theorem perceusMapSetAux_preserves_offset (kEq : Nat → Nat → Bool) (newK newV : Nat)
    (es : List (Nat × Nat)) (rc off : Nat → Nat)
    (hinv : ∀ x, rc x = refCountInMap x es + off x) :
    ∀ x, (perceusMapSetAux kEq newK newV es rc).heapRc x =
         refCountInMap x (perceusMapSetAux kEq newK newV es rc).entries + off x := by
  induction es generalizing rc off with
  | nil =>
    intro x
    simp only [perceusMapSetAux, incRc, refCountInMap]
    have hx := hinv x
    simp only [refCountInMap] at hx
    rw [hx]
    by_cases h1 : x = newK <;> by_cases h2 : x = newV <;> simp_all <;> omega
  | cons hd tl ih =>
    rcases hd with ⟨oldK, oldV⟩
    intro x
    simp only [perceusMapSetAux]
    split
    · simp only [decRc, incRc, refCountInMap]
      have hx := hinv x
      simp only [refCountInMap] at hx
      rw [hx]
      by_cases h1 : x = oldV <;> by_cases h2 : x = newV <;>
        by_cases h3 : x = oldK <;> simp_all <;> omega
    · have hrec := ih rc
        (fun y => (if y = oldK then 1 else 0) + (if y = oldV then 1 else 0) + off y)
        (fun y => by
          have hy := hinv y
          simp only [refCountInMap] at hy
          omega) x
      simp only [refCountInMap]
      omega

/-- Perceus zero-leak overwrite theorem: `perceusMapSet` preserves exact RC accounting on
    both fresh inserts and structural-equality overwrites of `IntervalSet`/`ZSet` keys. -/
theorem perceusMapSet_preserves_zeroLeak (st : RcMapState) (kEq : Nat → Nat → Bool)
    (newK newV : Nat) (hinv : ZeroLeakInvariant st) :
    ZeroLeakInvariant (perceusMapSet st kEq newK newV) := by
  intro x
  have h := perceusMapSetAux_preserves_offset kEq newK newV st.entries st.heapRc (fun _ => 0)
    (fun y => by simp [hinv y]) x
  simpa [perceusMapSet] using h

/-- Negative control 3: overwriting a matched `IntervalSet` key without dropping `oldV`
    breaks `ZeroLeakInvariant` by leaking `+1` RC on `oldV = 500`. -/
theorem neg_control_buggy_overwrite_leaks_rc :
    let init : RcMapState := ⟨[(100, 500)], fun a => if a = 100 then 1 else if a = 500 then 1 else 0⟩
    let kEq : Nat → Nat → Bool := fun a b => decide (a = 100 ∧ b = 200)
    let after := buggyOverwriteNoDrop init kEq 200 600
    ZeroLeakInvariant init ∧
    ¬ ZeroLeakInvariant after ∧
    after.heapRc 500 = 1 ∧
    refCountInMap 500 after.entries = 0 := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro a
    simp only [refCountInMap]
    by_cases h1 : a = 100 <;> by_cases h2 : a = 500 <;> simp [h1, h2]
  · intro hbad
    have h500 := hbad 500
    simp [buggyOverwriteNoDrop, incRc, refCountInMap] at h500

/-! ## 5. Master C47 Soundness Theorem -/

theorem c47_intervalset_distinct_type_and_map_sound :
    (∀ e op, checkSetAlg .tISet (.tSet e) op = .error .invalidMixedSetOp ∧
             checkSetAlg (.tSet e) .tISet op = .error .invalidMixedSetOp) ∧
    (∀ a b, valEq a b = true → valHash a = valHash b) ∧
    (∀ m k v, NoDupKeys valEq m → NoDupKeys valEq (mapInsert valEq m k v)) ∧
    (∀ st kEq newK newV, ZeroLeakInvariant st →
      ZeroLeakInvariant (perceusMapSet st kEq newK newV)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e op; exact checkSetAlg_rejects_mixed_iset_set e op
  · intro a b h; exact valEq_sound_hash_congruence h
  · intro m k v h; exact mapInsert_preserves_noDupKeys h
  · intro st kEq newK newV h; exact perceusMapSet_preserves_zeroLeak st kEq newK newV h

end ZedVerify.Stage1C47IntervalSetDistinctTypeSound

#print axioms ZedVerify.Stage1C47IntervalSetDistinctTypeSound.checkSetAlg_rejects_mixed_iset_set
#print axioms ZedVerify.Stage1C47IntervalSetDistinctTypeSound.checkSetAlg_sound_preservation
#print axioms ZedVerify.Stage1C47IntervalSetDistinctTypeSound.neg_control_buggy_set_int_allows_mixed_union
#print axioms ZedVerify.Stage1C47IntervalSetDistinctTypeSound.valEq_sound_hash_congruence
#print axioms ZedVerify.Stage1C47IntervalSetDistinctTypeSound.mapInsert_preserves_noDupKeys
#print axioms ZedVerify.Stage1C47IntervalSetDistinctTypeSound.mapInsert_dedup_equal_keys
#print axioms ZedVerify.Stage1C47IntervalSetDistinctTypeSound.iset_coalesced_map_dedup
#print axioms ZedVerify.Stage1C47IntervalSetDistinctTypeSound.zset_reordered_map_dedup
#print axioms ZedVerify.Stage1C47IntervalSetDistinctTypeSound.neg_control_ptr_eq_duplicates_equal_isets_and_zsets
#print axioms ZedVerify.Stage1C47IntervalSetDistinctTypeSound.perceusMapSet_preserves_zeroLeak
#print axioms ZedVerify.Stage1C47IntervalSetDistinctTypeSound.neg_control_buggy_overwrite_leaks_rc
#print axioms ZedVerify.Stage1C47IntervalSetDistinctTypeSound.c47_intervalset_distinct_type_and_map_sound
