/-
  Wave O21 — Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Cross-Branch Dead-Drop to Same-Size Allocation FIP Reuse & Field Stealing
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CrossBranchFipStealSound.lean

  Mirrors:
    - zed/selfhost/stage1_driver/ir_opt_fip_reuse.zed
      (`check_fip_inplace_contract`, `match_perceus_reuse_pairs`,
       `drop_compat`, `pair_drops_allocs`, `optimize_fip_reuse_fn`)
    - zed/selfhost/stage1_driver/ir_opt_fip_ext.zed
      (`hoist_drop_before_alloc`, `find_inline_fip_in_blk`, `fip_reuse_inline_fn`)
    - zed/selfhost/stage1_driver/ir_opt_fip_splice.zed
      (`scan_stolen_mask`, `fip_slot_masks`, `emit_fip_fast_body`,
       `emit_fip_hdr_and_paths`)
    - zed/selfhost/stage1_driver/ir_opt_field_steal.zed
      (`optimize_field_steal_fn`, `steal_inline_with_summary`)
    - zed/selfhost/stage1_driver/ir_opt_field_steal_helpers.zed
      (`fs_can_steal`, `scan_range_steal`, `has_live_undup_earlier`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:
    1. Perceus Heap Model, Header Metadata Encoding, Stolen-Slot Bitmask & Exact RC Conservation
    2. Primitive Runtime Operations: `rcDup`, Iterative `rcDrop`, `fieldSteal`, `fipInlineReuse`
    3. Multi-Branch CFG Semantics, Dominance, Mutual Exclusion (`drop_compat`) & Exit-Avoidance
    4. Cross-Branch Dead-Drop to Same-Size Allocation FIP Reuse & Field Stealing Soundness
       (Zero Use-After-Free, Exact Refcount Conservation, Zero-Alloc on `rc == 1`, Progress)
    5. Negative-Control Counterexample Theorems (`¬ ...`) for Every Guard & Side-Condition
    6. Kernel-Checked Executable Positive Witnesses (`decide`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/CrossBranchFipStealSound.lean
-/

namespace ZedVerify.CrossBranchFipStealSound

/-! ============================================================================
    Part 1: Perceus Heap, Header Metadata, Stolen-Slot Bitmask & RC Conservation
    ============================================================================ -/

/-- Heap object address (0-indexed into the Perceus heap store). -/
abbrev Addr := Nat

/-- Virtual register identifier (0-indexed into a finite register file). -/
abbrev Reg := Nat

/-- Basic block identifier (0-indexed into a CFG function's block table). -/
abbrev BlockId := Nat

/-- Box container kind tag mirrored from `rt_shim.c` and `ir_opt_fip_splice.zed`. -/
inductive BoxKind where
  | kindBox  -- `S1_KIND_BOX = 5`
  | kindPair -- `S1_KIND_PAIR = 6`
  deriving DecidableEq, Repr

/-- Encodes `BoxKind` into its 3-bit low header tag (`< 8`). -/
def BoxKind.toNat : BoxKind → Nat
  | .kindBox  => 5
  | .kindPair => 6

theorem BoxKind.toNat_lt_eight (k : BoxKind) : k.toNat < 8 := by
  cases k <;> decide

theorem BoxKind.toNat_injective {k1 k2 : BoxKind} (h : k1.toNat = k2.toNat) : k1 = k2 := by
  cases k1 <;> cases k2 <;> simp [BoxKind.toNat] at h ⊢

/-- Packed header metadata word `want_m = (nwords <<< 3) ||| kind` mirroring `ir_opt_fip_splice.zed`. -/
def packMeta (nwords : Nat) (k : BoxKind) : Nat :=
  nwords * 8 + k.toNat

theorem packMeta_eq_iff (n1 n2 : Nat) (k1 k2 : BoxKind) :
    packMeta n1 k1 = packMeta n2 k2 ↔ n1 = n2 ∧ k1 = k2 := by
  constructor
  · intro h
    unfold packMeta at h
    have hk1 : k1.toNat < 8 := k1.toNat_lt_eight
    have hk2 : k2.toNat < 8 := k2.toNat_lt_eight
    have hn : n1 = n2 := by omega
    have hk : k1.toNat = k2.toNat := by omega
    exact ⟨hn, BoxKind.toNat_injective hk⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Fused inline header guard `((rc ^^^ 1) ||| (meta ^^^ want_m)) == 0` from `emit_fip_hdr_and_paths`. -/
def fusedHeaderGuard (rc metaWord wantNwords : Nat) (wantKind : BoxKind) : Bool :=
  (((rc ^^^ 1) ||| (metaWord ^^^ packMeta wantNwords wantKind)) == 0)

theorem nat_xor_eq_zero_iff (a b : Nat) : (a ^^^ b = 0) ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have hi : (a ^^^ b).testBit i = (0 : Nat).testBit i := congrArg (fun x => x.testBit i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at hi
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
  · rintro rfl
    exact Nat.xor_self a

theorem nat_or_eq_zero_iff (a b : Nat) : (a ||| b = 0) ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    constructor
    · apply Nat.eq_of_testBit_eq
      intro i
      have hi : (a ||| b).testBit i = (0 : Nat).testBit i := congrArg (fun x => x.testBit i) h
      simp only [Nat.testBit_or, Nat.zero_testBit] at hi
      cases ha : a.testBit i <;> simp_all
    · apply Nat.eq_of_testBit_eq
      intro i
      have hi : (a ||| b).testBit i = (0 : Nat).testBit i := congrArg (fun x => x.testBit i) h
      simp only [Nat.testBit_or, Nat.zero_testBit] at hi
      cases hb : b.testBit i <;> simp_all
  · rintro ⟨rfl, rfl⟩
    simp

/-- Exact soundness of the fused bitwise `rc == 1 ∧ meta == want_m` header guard. -/
theorem fusedHeaderGuard_iff (rc actualNw wantNw : Nat) (actualK wantK : BoxKind) :
    fusedHeaderGuard rc (packMeta actualNw actualK) wantNw wantK = true ↔
      rc = 1 ∧ actualNw = wantNw ∧ actualK = wantK := by
  unfold fusedHeaderGuard
  simp only [beq_iff_eq, nat_or_eq_zero_iff, nat_xor_eq_zero_iff, packMeta_eq_iff]

/-- Runtime values: unboxed integers, null/cleared sentinel (`0`), or heap pointers. -/
inductive Val where
  | vInt (n : Int)
  | vNull
  | vPtr (a : Addr)
  deriving DecidableEq, Repr

/-- Extracts the heap address when a value is a pointer. -/
def Val.asPtr? : Val → Option Addr
  | .vPtr a => some a
  | _ => none

/-- Finite register file represented as a list of values (defaulting to `.vNull`). -/
abbrev RegFile := List Val

/-- Reads register `r` from `rf`, returning `.vNull` when out of bounds. -/
def RegFile.get (rf : RegFile) (r : Reg) : Val :=
  rf.getD r .vNull

/-- Writes `v` to register `r`, extending with `.vNull` if `r ≥ rf.length`. -/
def RegFile.set (rf : RegFile) (r : Reg) (v : Val) : RegFile :=
  if r < rf.length then
    List.set rf r v
  else
    rf ++ List.replicate (r - rf.length) .vNull ++ [v]

theorem RegFile.get_eq_getElem?_getD (rf : RegFile) (r : Reg) :
    RegFile.get rf r = (rf[r]?).getD .vNull := by
  simp [RegFile.get, List.getD_eq_getElem?_getD]

theorem RegFile.get_set_same (rf : RegFile) (r : Reg) (v : Val) :
    RegFile.get (RegFile.set rf r v) r = v := by
  unfold RegFile.set
  split
  · rename_i hlt
    simp [RegFile.get, List.getD_eq_getElem?_getD, hlt]
  · rename_i hge
    have hle : rf.length ≤ r := Nat.le_of_not_lt hge
    simp only [RegFile.get, List.getD_eq_getElem?_getD]
    have hlen : (rf ++ List.replicate (r - rf.length) Val.vNull).length = r := by
      simp [List.length_append, List.length_replicate]
      omega
    rw [List.getElem?_append_right (by omega)]
    rw [hlen]
    simp

theorem RegFile.get_set_ne (rf : RegFile) {r1 r2 : Reg} (hne : r1 ≠ r2) (v : Val) :
    RegFile.get (RegFile.set rf r1 v) r2 = RegFile.get rf r2 := by
  unfold RegFile.set
  split
  · rename_i hlt
    simp [RegFile.get, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
  · rename_i hge
    have hle : rf.length ≤ r1 := Nat.le_of_not_lt hge
    simp only [RegFile.get, List.getD_eq_getElem?_getD]
    by_cases hlt2 : r2 < rf.length
    · rw [List.append_assoc, List.getElem?_append_left hlt2]
    · have hge2 : rf.length ≤ r2 := Nat.le_of_not_lt hlt2
      have hnone : rf[r2]? = none := List.getElem?_eq_none hge2
      rw [hnone]
      have hlen1 : (rf ++ List.replicate (r1 - rf.length) Val.vNull).length = r1 := by
        simp [List.length_append, List.length_replicate]
        omega
      by_cases hlt_r1 : r2 < r1
      · have hlt_app : r2 < (rf ++ List.replicate (r1 - rf.length) Val.vNull).length :=
          hlen1.symm ▸ hlt_r1
        rw [List.getElem?_append_left hlt_app]
        rw [List.getElem?_append_right hge2]
        have hlt_rep : r2 - rf.length < r1 - rf.length := Nat.sub_lt_sub_right hge2 hlt_r1
        simp [hlt_rep]
      · have hgt : r1 < r2 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt_r1) hne
        have hle_app : (rf ++ List.replicate (r1 - rf.length) Val.vNull).length ≤ r2 :=
          hlen1.symm ▸ Nat.le_of_lt hgt
        rw [List.getElem?_append_right hle_app]
        rw [hlen1]
        have hgt1 : ([v] : List Val).length ≤ r2 - r1 := by
          simp only [List.length_singleton]
          exact Nat.le_sub_of_add_le' hgt
        rw [List.getElem?_eq_none hgt1]

/-- Bit test helper for slot masks (`bitAnd (shr mask slot) 1 != 0`). -/
def maskHasBit (mask slot : Nat) : Bool :=
  mask.testBit slot

/-- Sets bit `slot` in `mask`. -/
def maskSetBit (mask slot : Nat) : Nat :=
  mask ||| (1 <<< slot)

theorem maskHasBit_setBit_same (mask slot : Nat) :
    maskHasBit (maskSetBit mask slot) slot = true := by
  unfold maskHasBit maskSetBit
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  simp

theorem maskHasBit_setBit_ne (mask : Nat) {s1 s2 : Nat} (hne : s1 ≠ s2) :
    maskHasBit (maskSetBit mask s1) s2 = maskHasBit mask s2 := by
  unfold maskHasBit maskSetBit
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hle : s1 ≤ s2
  · have hpos : s2 - s1 ≠ 0 := by omega
    have h1 : (1 : Nat).testBit (s2 - s1) = false := by
      cases ht : (1 : Nat).testBit (s2 - s1) with
      | false => rfl
      | true => exact absurd (Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht) hpos
    simp [hle, h1]
  · simp [hle]

/-- Perceus heap cell representing a boxed container object. -/
structure HeapCell where
  rc         : Nat
  nwords     : Nat
  kind       : BoxKind
  fields     : List Val
  live       : Bool
  rank       : Nat
  stolenMask : Nat
  deriving DecidableEq, Repr

/-- Perceus heap store: finite array of cells indexed by `Addr`. -/
abbrev Heap := List HeapCell

/-- Reads cell at address `a` if in bounds. -/
def Heap.get? (H : Heap) (a : Addr) : Option HeapCell :=
  H[a]?

/-- Updates cell at address `a` in place (no-op if out of bounds). -/
def Heap.set (H : Heap) (a : Addr) (c : HeapCell) : Heap :=
  List.set H a c

theorem Heap.length_set (H : Heap) (a : Addr) (c : HeapCell) :
    (Heap.set H a c).length = H.length := by
  simp [Heap.set]

theorem Heap.get?_set_same (H : Heap) {a : Addr} (ha : a < H.length) (c : HeapCell) :
    (Heap.set H a c)[a]? = some c := by
  simp [Heap.set, ha]

theorem Heap.get?_set_ne (H : Heap) {a b : Addr} (hne : a ≠ b) (c : HeapCell) :
    (Heap.set H a c)[b]? = H[b]? := by
  simp [Heap.set, List.getElem?_set_ne hne]

/-! ### Exact Reference-Count Accounting Algebra -/

/-- Counts whether value `v` is a pointer to address `a` (`1` or `0`). -/
def countPtrVal (a : Addr) : Val → Nat
  | .vPtr b => if b == a then 1 else 0
  | _ => 0

theorem countPtrVal_vPtr_same (a : Addr) : countPtrVal a (.vPtr a) = 1 := by
  simp [countPtrVal]

theorem countPtrVal_vPtr_ne {a b : Addr} (hne : b ≠ a) : countPtrVal a (.vPtr b) = 0 := by
  simp [countPtrVal, hne]

theorem countPtrVal_vNull (a : Addr) : countPtrVal a .vNull = 0 := rfl

theorem countPtrVal_vInt (a : Addr) (n : Int) : countPtrVal a (.vInt n) = 0 := rfl

theorem countPtrVal_eq_one_iff (a : Addr) (v : Val) :
    countPtrVal a v = 1 ↔ v = .vPtr a := by
  cases v with
  | vInt n => simp [countPtrVal]
  | vNull => simp [countPtrVal]
  | vPtr b =>
    by_cases h : b = a
    · subst h; simp [countPtrVal]
    · simp [countPtrVal, h]

theorem countPtrVal_eq_zero_iff (a : Addr) (v : Val) :
    countPtrVal a v = 0 ↔ v ≠ .vPtr a := by
  cases v with
  | vInt n => simp [countPtrVal]
  | vNull => simp [countPtrVal]
  | vPtr b =>
    by_cases h : b = a
    · subst h; simp [countPtrVal]
    · simp [countPtrVal, h]

/-- Counts occurrences of `.vPtr a` in a list of values. -/
def countPtrList (a : Addr) : List Val → Nat
  | [] => 0
  | v :: vs => countPtrVal a v + countPtrList a vs

theorem countPtrList_nil (a : Addr) : countPtrList a [] = 0 := rfl

theorem countPtrList_cons (a : Addr) (v : Val) (vs : List Val) :
    countPtrList a (v :: vs) = countPtrVal a v + countPtrList a vs := rfl

theorem countPtrList_append (a : Addr) (xs ys : List Val) :
    countPtrList a (xs ++ ys) = countPtrList a xs + countPtrList a ys := by
  induction xs with
  | nil => simp [countPtrList]
  | cons x xs ih =>
    simp [countPtrList, ih, Nat.add_assoc]

theorem countPtrList_replicate_vNull (a : Addr) (n : Nat) :
    countPtrList a (List.replicate n .vNull) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ, countPtrList, countPtrVal, ih]

theorem countPtrList_elem_le (a : Addr) (vs : List Val) {i : Nat} {v : Val}
    (hi : vs[i]? = some v) :
    countPtrVal a v ≤ countPtrList a vs := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp at hi
      subst hi
      simp [countPtrList]
    | succ k =>
      simp at hi
      have h := ih hi
      simp [countPtrList]
      omega

theorem countPtrList_eq_zero_iff (a : Addr) (vs : List Val) :
    countPtrList a vs = 0 ↔ ∀ (i : Nat) (v : Val), vs[i]? = some v → v ≠ Val.vPtr a := by
  induction vs with
  | nil =>
    simp [countPtrList]
  | cons x xs ih =>
    constructor
    · intro h i v hi
      simp only [countPtrList, Nat.add_eq_zero_iff] at h
      cases i with
      | zero =>
        simp at hi; subst hi
        exact (countPtrVal_eq_zero_iff a x).mp h.1
      | succ k =>
        simp at hi
        exact (ih.mp h.2) k v hi
    · intro h
      simp only [countPtrList, Nat.add_eq_zero_iff]
      constructor
      · exact (countPtrVal_eq_zero_iff a x).mpr (h 0 x (by simp))
      · exact ih.mpr (fun k v hk => h (k + 1) v (by simpa using hk))

theorem countPtrList_set (a : Addr) (vs : List Val) {i : Nat} {oldV : Val} (newV : Val)
    (hi : vs[i]? = some oldV) :
    countPtrList a (List.set vs i newV) + countPtrVal a oldV =
      countPtrList a vs + countPtrVal a newV := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp at hi
      subst hi
      simp [List.set, countPtrList]
      omega
    | succ k =>
      simp at hi
      have h := ih hi
      simp [List.set, countPtrList]
      omega

theorem countPtrList_regSet (a : Addr) (rf : RegFile) (r : Reg) (newV : Val) :
    countPtrList a (RegFile.set rf r newV) + countPtrVal a (RegFile.get rf r) =
      countPtrList a rf + countPtrVal a newV := by
  unfold RegFile.set
  split
  · rename_i hlt
    have hget : rf[r]? = some (RegFile.get rf r) := by
      rw [RegFile.get_eq_getElem?_getD]
      simp [hlt]
    exact countPtrList_set a rf newV hget
  · rename_i hge
    have hle : rf.length ≤ r := Nat.le_of_not_lt hge
    have hnone : rf[r]? = none := List.getElem?_eq_none hle
    have hget : RegFile.get rf r = .vNull := by
      rw [RegFile.get_eq_getElem?_getD, hnone]
      rfl
    rw [hget, countPtrVal_vNull, Nat.add_zero]
    rw [countPtrList_append, countPtrList_append, countPtrList_replicate_vNull]
    simp [countPtrList]

theorem countPtrList_unique_other_ne (a : Addr) (vs : List Val) {i : Nat}
    (hcnt : countPtrList a vs = 1) (hi : vs[i]? = some (Val.vPtr a)) :
    ∀ (j : Nat) (v : Val), j ≠ i → vs[j]? = some v → v ≠ Val.vPtr a := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp at hi; subst hi
      simp only [countPtrList, countPtrVal_vPtr_same] at hcnt
      have hxs : countPtrList a xs = 0 := by omega
      intro j v hne hj
      cases j with
      | zero => exact absurd rfl hne
      | succ k =>
        simp at hj
        exact (countPtrList_eq_zero_iff a xs).mp hxs k v hj
    | succ k =>
      simp at hi
      have hle : 1 ≤ countPtrList a xs := by
        have := countPtrList_elem_le a xs hi
        rw [countPtrVal_vPtr_same] at this
        exact this
      simp only [countPtrList] at hcnt
      have hx0 : countPtrVal a x = 0 := by omega
      have hxs1 : countPtrList a xs = 1 := by omega
      intro j v hne hj
      cases j with
      | zero =>
        simp at hj; subst hj
        exact (countPtrVal_eq_zero_iff a x).mp hx0
      | succ m =>
        simp at hj
        exact ih hxs1 hi m v (fun h => hne (congrArg Nat.succ h)) hj

/-- Counts references to `a` held inside a single heap cell (0 if the cell is dead). -/
def countCellRefs (a : Addr) (c : HeapCell) : Nat :=
  if c.live then countPtrList a c.fields else 0

/-- Counts all references to `a` held inside live cells of heap `H`. -/
def countHeapRefs (a : Addr) : Heap → Nat
  | [] => 0
  | c :: cs => countCellRefs a c + countHeapRefs a cs

theorem countHeapRefs_nil (a : Addr) : countHeapRefs a [] = 0 := rfl

theorem countHeapRefs_cons (a : Addr) (c : HeapCell) (cs : Heap) :
    countHeapRefs a (c :: cs) = countCellRefs a c + countHeapRefs a cs := rfl

theorem countHeapRefs_append (a : Addr) (H1 H2 : Heap) :
    countHeapRefs a (H1 ++ H2) = countHeapRefs a H1 + countHeapRefs a H2 := by
  induction H1 with
  | nil => simp [countHeapRefs]
  | cons c cs ih =>
    simp [countHeapRefs, ih, Nat.add_assoc]

theorem countHeapRefs_set (a : Addr) (H : Heap) {p : Addr} {oldC : HeapCell} (newC : HeapCell)
    (hp : H[p]? = some oldC) :
    countHeapRefs a (Heap.set H p newC) + countCellRefs a oldC =
      countHeapRefs a H + countCellRefs a newC := by
  unfold Heap.set
  induction H generalizing p with
  | nil => simp at hp
  | cons c cs ih =>
    cases p with
    | zero =>
      simp at hp; subst hp
      simp [List.set, countHeapRefs]
      omega
    | succ k =>
      simp at hp
      have h := ih hp
      simp [List.set, countHeapRefs]
      omega

theorem countHeapRefs_elem_le (a : Addr) (H : Heap) {p : Addr} {c : HeapCell}
    (hp : H[p]? = some c) :
    countCellRefs a c ≤ countHeapRefs a H := by
  induction H generalizing p with
  | nil => simp at hp
  | cons x xs ih =>
    cases p with
    | zero =>
      simp at hp; subst hp
      simp [countHeapRefs]
    | succ k =>
      simp at hp
      have h := ih hp
      simp [countHeapRefs]
      omega

theorem countHeapRefs_eq_zero_iff (a : Addr) (H : Heap) :
    countHeapRefs a H = 0 ↔
      ∀ (p : Addr) (c : HeapCell), H[p]? = some c → c.live = true →
        ∀ (i : Nat) (v : Val), c.fields[i]? = some v → v ≠ Val.vPtr a := by
  induction H with
  | nil => simp [countHeapRefs]
  | cons x xs ih =>
    constructor
    · intro h p c hp hlive i v hi
      simp only [countHeapRefs, Nat.add_eq_zero_iff] at h
      cases p with
      | zero =>
        simp at hp; subst hp
        unfold countCellRefs at h
        rw [hlive] at h
        simp only [ite_true] at h
        exact (countPtrList_eq_zero_iff a x.fields).mp h.1 i v hi
      | succ k =>
        simp at hp
        exact (ih.mp h.2) k c hp hlive i v hi
    · intro h
      simp only [countHeapRefs, Nat.add_eq_zero_iff]
      constructor
      · unfold countCellRefs
        split
        · rename_i hlive
          exact (countPtrList_eq_zero_iff a x.fields).mpr (h 0 x (by simp) hlive)
        · rfl
      · exact ih.mpr (fun k c hk hlive i v hi => h (k + 1) c (by simpa using hk) hlive i v hi)

/-- Total live references to address `a` across register file `rf` and heap `H`. -/
def totalRefs (a : Addr) (rf : RegFile) (H : Heap) : Nat :=
  countPtrList a rf + countHeapRefs a H

/-- Maximum rank across all cells in `H` (used to assign strictly higher rank to fresh/reused boxes). -/
def maxRank : Heap → Nat
  | [] => 0
  | c :: cs => max c.rank (maxRank cs)

theorem rank_le_maxRank {H : Heap} {p : Addr} {c : HeapCell} (hp : H[p]? = some c) :
    c.rank ≤ maxRank H := by
  induction H generalizing p with
  | nil => simp at hp
  | cons x xs ih =>
    cases p with
    | zero =>
      simp at hp; subst hp
      exact Nat.le_max_left _ _
    | succ k =>
      simp at hp
      exact Nat.le_trans (ih hp) (Nat.le_max_right _ _)

/-! ### Heap Well-Formedness Invariants -/

/-- No pointer in `rf` or any live heap cell is dangling (points to an in-bounds live cell with `rc > 0`). -/
def NoDangling (rf : RegFile) (H : Heap) : Prop :=
  (∀ (r : Reg) (a : Addr), rf[r]? = some (Val.vPtr a) →
      ∃ (c : HeapCell), H[a]? = some c ∧ c.live = true ∧ c.rc > 0) ∧
  (∀ (p : Addr) (c : HeapCell), H[p]? = some c → c.live = true →
      ∀ (i : Nat) (a : Addr), c.fields[i]? = some (Val.vPtr a) →
        ∃ (d : HeapCell), H[a]? = some d ∧ d.live = true ∧ d.rc > 0)

/-- Exact Perceus reference-count conservation: live cells match `totalRefs`; dead cells have `0`. -/
def RcExact (rf : RegFile) (H : Heap) : Prop :=
  ∀ (a : Addr) (c : HeapCell), H[a]? = some c →
    (c.live = true → c.rc = totalRefs a rf H) ∧
    (c.live = false → c.rc = 0 ∧ totalRefs a rf H = 0)

/-- Every live cell has `fields.length = nwords` and `nwords ≥ 1`. -/
def SizeConsistent (H : Heap) : Prop :=
  ∀ (a : Addr) (c : HeapCell), H[a]? = some c → c.live = true → c.fields.length = c.nwords ∧ c.nwords ≥ 1

/-- Perceus DAG / Acyclicity: every child pointer in a live cell has strictly smaller topological rank. -/
def AcyclicHeap (H : Heap) : Prop :=
  ∀ (p : Addr) (c : HeapCell), H[p]? = some c → c.live = true →
    ∀ (i : Nat) (a : Addr), c.fields[i]? = some (Val.vPtr a) →
      ∀ (d : HeapCell), H[a]? = some d → d.rank < c.rank

/-- Every slot marked in `stolenMask` of a live cell has already been nulled (`.vNull`). -/
def StolenMaskSound (H : Heap) : Prop :=
  ∀ (a : Addr) (c : HeapCell), H[a]? = some c → c.live = true →
    ∀ (i : Nat), i < c.nwords → maskHasBit c.stolenMask i = true → c.fields[i]? = some Val.vNull

/-- Master Perceus heap well-formedness invariant. -/
structure WellFormed (rf : RegFile) (H : Heap) : Prop where
  noDangling     : NoDangling rf H
  rcExact        : RcExact rf H
  sizeConsistent : SizeConsistent H
  acyclic        : AcyclicHeap H
  stolenSound    : StolenMaskSound H

/-! ### Fundamental Uniqueness (`rc == 1`) & Zero-Use-After-Free Theorems -/

/-- No live cell can point to itself under `AcyclicHeap`. -/
theorem wellFormed_no_self_edge {rf : RegFile} {H : Heap} (hwf : WellFormed rf H)
    {p : Addr} {c : HeapCell} (hp : H[p]? = some c) (hlive : c.live = true)
    {i : Nat} (hi : c.fields[i]? = some (Val.vPtr p)) : False := by
  have hlt := hwf.acyclic p c hp hlive i p hi c hp
  omega

/--
  Core Uniqueness Precondition Theorem:
  If `WellFormed rf H`, register `r` holds `.vPtr a`, and `H[a].rc = 1`, then:
    1. No other register `r' ≠ r` holds `.vPtr a`, AND
    2. No live heap cell anywhere in `H` holds `.vPtr a` (`countHeapRefs a H = 0`).
-/
theorem rc_one_unique_root_owner {rf : RegFile} {H : Heap} (hwf : WellFormed rf H)
    {r : Reg} {a : Addr} {c : HeapCell}
    (hr : rf[r]? = some (Val.vPtr a))
    (ha : H[a]? = some c) (hlive : c.live = true) (hrc : c.rc = 1) :
    (∀ (r' : Reg) (v : Val), r' ≠ r → rf[r']? = some v → v ≠ Val.vPtr a) ∧
    (countHeapRefs a H = 0) := by
  have htot : totalRefs a rf H = 1 := by
    have := (hwf.rcExact a c ha).1 hlive
    omega
  unfold totalRefs at htot
  have hle : 1 ≤ countPtrList a rf := by
    have := countPtrList_elem_le a rf hr
    rw [countPtrVal_vPtr_same] at this
    exact this
  have hrf1 : countPtrList a rf = 1 := by omega
  have hheap0 : countHeapRefs a H = 0 := by omega
  exact ⟨countPtrList_unique_other_ne a rf hrf1 hr, hheap0⟩

/--
  Zero-Use-After-Free Theorem for Unique Owner Reclamation:
  Under `rc == 1` owned by register `r`, after clearing register `r` to `.vNull`,
  `totalRefs a (RegFile.set rf r .vNull) H = 0` — zero live references to `a` exist anywhere.
-/
theorem rc_one_clear_root_zero_refs {rf : RegFile} {H : Heap} (hwf : WellFormed rf H)
    {r : Reg} {a : Addr} {c : HeapCell}
    (hr : rf[r]? = some (Val.vPtr a))
    (ha : H[a]? = some c) (hlive : c.live = true) (hrc : c.rc = 1) :
    totalRefs a (RegFile.set rf r .vNull) H = 0 := by
  have htot : totalRefs a rf H = 1 := by
    have := (hwf.rcExact a c ha).1 hlive
    omega
  have hget : RegFile.get rf r = .vPtr a := by
    rw [RegFile.get_eq_getElem?_getD, hr]; rfl
  have hset := countPtrList_regSet a rf r .vNull
  rw [hget, countPtrVal_vPtr_same, countPtrVal_vNull] at hset
  unfold totalRefs at htot ⊢
  omega

/--
  Contrapositive: when `H[a].rc > 1` and register `r` holds `.vPtr a`, there is strictly
  at least one remaining live reference to `a` after clearing `r` (`totalRefs > 0`).
-/
theorem rc_gt_one_has_live_alias {rf : RegFile} {H : Heap} (hwf : WellFormed rf H)
    {r : Reg} {a : Addr} {c : HeapCell}
    (hr : rf[r]? = some (Val.vPtr a))
    (ha : H[a]? = some c) (hlive : c.live = true) (hrc : c.rc > 1) :
    totalRefs a (RegFile.set rf r .vNull) H ≥ 1 := by
  have htot : totalRefs a rf H = c.rc := by
    have := (hwf.rcExact a c ha).1 hlive
    omega
  have hget : RegFile.get rf r = .vPtr a := by
    rw [RegFile.get_eq_getElem?_getD, hr]; rfl
  have hset := countPtrList_regSet a rf r .vNull
  rw [hget, countPtrVal_vPtr_same, countPtrVal_vNull] at hset
  unfold totalRefs at htot ⊢
  omega

/-- Helper: `RegFile.get rf r = .vPtr a` implies `rf[r]? = some (.vPtr a)`. -/
theorem regGet_eq_vPtr_iff (rf : RegFile) (r : Reg) (a : Addr) :
    RegFile.get rf r = .vPtr a ↔ rf[r]? = some (.vPtr a) := by
  rw [RegFile.get_eq_getElem?_getD]
  cases h : rf[r]? with
  | none => simp
  | some v => simp

/-- Helper: `RegFile.set` only introduces `newV` or `.vNull` at non-existing indices. -/
theorem regSet_getElem?_cases (rf : RegFile) (r : Reg) (newV : Val) (k : Reg) (v : Val)
    (hk : (RegFile.set rf r newV)[k]? = some v) :
    (k = r ∧ v = newV) ∨ (k ≠ r ∧ (rf[k]? = some v ∨ v = .vNull)) := by
  by_cases hkr : k = r
  · subst hkr
    left
    have hget := RegFile.get_set_same rf k newV
    rw [RegFile.get_eq_getElem?_getD, hk] at hget
    exact ⟨rfl, by simpa using hget⟩
  · right
    refine ⟨hkr, ?_⟩
    have hget := RegFile.get_set_ne rf (fun h => hkr h.symm) newV
    rw [RegFile.get_eq_getElem?_getD, RegFile.get_eq_getElem?_getD, hk] at hget
    cases hrf : rf[k]? with
    | none =>
      simp [hrf] at hget
      exact Or.inr hget
    | some v0 =>
      simp [hrf] at hget
      exact Or.inl (by rw [hget])

/-! ============================================================================
    Part 2: Primitive Runtime Operations (`rcDup`, `rcDrop`, `fieldSteal`, `fipInlineReuse`)
    ============================================================================ -/

/-- Increments refcount of pointer `a` in heap `H` by `1` (no-op if dead or OOB). -/
def heapIncRc (H : Heap) (a : Addr) : Heap :=
  match H[a]? with
  | some c => if c.live then Heap.set H a { c with rc := c.rc + 1 } else H
  | none   => H

theorem heapIncRc_length (H : Heap) (a : Addr) : (heapIncRc H a).length = H.length := by
  unfold heapIncRc
  cases H[a]? with
  | none => rfl
  | some c =>
    dsimp only
    split
    · exact Heap.length_set H a _
    · rfl

theorem countHeapRefs_heapIncRc (x a : Addr) (H : Heap) :
    countHeapRefs x (heapIncRc H a) = countHeapRefs x H := by
  unfold heapIncRc
  cases h : H[a]? with
  | none => rfl
  | some c =>
    simp only
    split
    · have hset := countHeapRefs_set x H { c with rc := c.rc + 1 } h
      have hsame : countCellRefs x { c with rc := c.rc + 1 } = countCellRefs x c := by
        simp [countCellRefs]
      rw [hsame] at hset
      omega
    · rfl

/--
  `s1_rc_dup` operational step: copies `v = rf[src]` into `dst`, incrementing `rc` if `v = .vPtr a`,
  requiring `dst` currently holds a non-pointer (fresh SSA register or `.vNull`).
-/
def execRcDupVal (v : Val) (dst : Reg) (rf : RegFile) (H : Heap) : RegFile × Heap :=
  let rf' := RegFile.set rf dst v
  match v with
  | .vPtr a => (rf', heapIncRc H a)
  | _       => (rf', H)

/-- Preservation of `WellFormed` under `execRcDupVal` when `dst` is fresh/non-pointer and `v` is live. -/
theorem execRcDupVal_preserves_wellFormed {rf : RegFile} {H : Heap} (hwf : WellFormed rf H)
    {v : Val} {dst : Reg}
    (hdst : ∀ b, RegFile.get rf dst ≠ Val.vPtr b)
    (hv : ∀ a, v = Val.vPtr a → ∃ c, H[a]? = some c ∧ c.live = true ∧ c.rc > 0) :
    WellFormed (execRcDupVal v dst rf H).1 (execRcDupVal v dst rf H).2 := by
  have hdst0 : ∀ x, countPtrVal x (RegFile.get rf dst) = 0 := by
    intro x
    exact (countPtrVal_eq_zero_iff x _).mpr (hdst x)
  cases v with
  | vInt n =>
    simp only [execRcDupVal]
    refine ⟨?_, ?_, hwf.sizeConsistent, hwf.acyclic, hwf.stolenSound⟩
    · refine ⟨?_, hwf.noDangling.2⟩
      intro r a hr
      rcases regSet_getElem?_cases rf dst (.vInt n) r (.vPtr a) hr with ⟨_, h⟩ | ⟨_, h | h⟩
      · cases h
      · exact hwf.noDangling.1 r a h
      · cases h
    · intro a c ha
      have hcnt := countPtrList_regSet a rf dst (.vInt n)
      rw [hdst0 a, countPtrVal_vInt] at hcnt
      have htot : totalRefs a (RegFile.set rf dst (.vInt n)) H = totalRefs a rf H := by
        unfold totalRefs; omega
      rw [htot]
      exact hwf.rcExact a c ha
  | vNull =>
    simp only [execRcDupVal]
    refine ⟨?_, ?_, hwf.sizeConsistent, hwf.acyclic, hwf.stolenSound⟩
    · refine ⟨?_, hwf.noDangling.2⟩
      intro r a hr
      rcases regSet_getElem?_cases rf dst .vNull r (.vPtr a) hr with ⟨_, h⟩ | ⟨_, h | h⟩
      · cases h
      · exact hwf.noDangling.1 r a h
      · cases h
    · intro a c ha
      have hcnt := countPtrList_regSet a rf dst .vNull
      rw [hdst0 a, countPtrVal_vNull] at hcnt
      have htot : totalRefs a (RegFile.set rf dst .vNull) H = totalRefs a rf H := by
        unfold totalRefs; omega
      rw [htot]
      exact hwf.rcExact a c ha
  | vPtr tgt =>
    simp only [execRcDupVal]
    rcases hv tgt rfl with ⟨ct, hct, htlive, htrc⟩
    have htlt : tgt < H.length := (List.getElem?_eq_some_iff.mp hct).1
    have hinc : heapIncRc H tgt = Heap.set H tgt { ct with rc := ct.rc + 1 } := by
      simp [heapIncRc, hct, htlive]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro r a hr
        rcases regSet_getElem?_cases rf dst (.vPtr tgt) r (.vPtr a) hr with ⟨_, h⟩ | ⟨_, h | h⟩
        · cases h
          rw [hinc]
          exact ⟨{ ct with rc := ct.rc + 1 }, Heap.get?_set_same H htlt _, htlive, Nat.succ_pos _⟩
        · rcases hwf.noDangling.1 r a h with ⟨c, hc, hcl, hcr⟩
          rw [hinc]
          by_cases hta : tgt = a
          · subst hta
            rw [hct] at hc; cases hc
            exact ⟨{ ct with rc := ct.rc + 1 }, Heap.get?_set_same H htlt _, htlive, Nat.succ_pos _⟩
          · exact ⟨c, by rw [Heap.get?_set_ne H hta]; exact hc, hcl, hcr⟩
        · cases h
      · intro p c hp hpl i a hi
        rw [hinc] at hp ⊢
        have horig : ∃ c0, H[p]? = some c0 ∧ c0.live = true ∧ c0.fields = c.fields := by
          by_cases htp : tgt = p
          · subst htp
            rw [Heap.get?_set_same H htlt] at hp; cases hp
            exact ⟨ct, hct, htlive, rfl⟩
          · rw [Heap.get?_set_ne H htp] at hp
            exact ⟨c, hp, hpl, rfl⟩
        rcases horig with ⟨c0, hc0, hc0l, hcf⟩
        rw [← hcf] at hi
        rcases hwf.noDangling.2 p c0 hc0 hc0l i a hi with ⟨d, hd, hdl, hdr⟩
        by_cases hta : tgt = a
        · subst hta
          rw [hct] at hd; cases hd
          exact ⟨{ ct with rc := ct.rc + 1 }, Heap.get?_set_same H htlt _, htlive, Nat.succ_pos _⟩
        · exact ⟨d, by rw [Heap.get?_set_ne H hta]; exact hd, hdl, hdr⟩
    · intro a c ha
      have hcnt := countPtrList_regSet a rf dst (.vPtr tgt)
      rw [hdst0 a] at hcnt
      have hhref := countHeapRefs_heapIncRc a tgt H
      rw [hinc] at ha
      by_cases hta : tgt = a
      · subst hta
        rw [Heap.get?_set_same H htlt] at ha; cases ha
        have horig := (hwf.rcExact tgt ct hct).1 htlive
        rw [countPtrVal_vPtr_same] at hcnt
        constructor
        · intro _
          dsimp only
          unfold totalRefs at horig ⊢
          rw [hhref]
          omega
        · intro hfalse; rw [htlive] at hfalse; cases hfalse
      · rw [Heap.get?_set_ne H hta] at ha
        rw [countPtrVal_vPtr_ne hta] at hcnt
        have htot : totalRefs a (RegFile.set rf dst (.vPtr tgt)) (heapIncRc H tgt) =
            totalRefs a rf H := by
          unfold totalRefs
          rw [hhref]
          omega
        rw [htot]
        exact hwf.rcExact a c ha
    · intro a c ha hal
      rw [hinc] at ha
      by_cases hta : tgt = a
      · subst hta
        rw [Heap.get?_set_same H htlt] at ha; cases ha
        exact hwf.sizeConsistent tgt ct hct htlive
      · rw [Heap.get?_set_ne H hta] at ha
        exact hwf.sizeConsistent a c ha hal
    · intro p c hp hpl i a hi d hd
      rw [hinc] at hp hd
      have hp0 : ∃ c0, H[p]? = some c0 ∧ c0.live = true ∧ c0.fields = c.fields ∧ c0.rank = c.rank := by
        by_cases htp : tgt = p
        · subst htp
          rw [Heap.get?_set_same H htlt] at hp; cases hp
          exact ⟨ct, hct, htlive, rfl, rfl⟩
        · rw [Heap.get?_set_ne H htp] at hp
          exact ⟨c, hp, hpl, rfl, rfl⟩
      have hd0 : ∃ d0, H[a]? = some d0 ∧ d0.rank = d.rank := by
        by_cases hta : tgt = a
        · subst hta
          rw [Heap.get?_set_same H htlt] at hd; cases hd
          exact ⟨ct, hct, rfl⟩
        · rw [Heap.get?_set_ne H hta] at hd
          exact ⟨d, hd, rfl⟩
      rcases hp0 with ⟨c0, hc0, hc0l, hcf, hcr⟩
      rcases hd0 with ⟨d0, hd0', hdr⟩
      rw [← hcf] at hi
      have := hwf.acyclic p c0 hc0 hc0l i a hi d0 hd0'
      omega
    · intro a c ha hal i hi hbit
      rw [hinc] at ha
      by_cases hta : tgt = a
      · subst hta
        rw [Heap.get?_set_same H htlt] at ha; cases ha
        exact hwf.stolenSound tgt ct hct htlive i hi hbit
      · rw [Heap.get?_set_ne H hta] at ha
        exact hwf.stolenSound a c ha hal i hi hbit

/-! ### Iterative Worklist `s1_rc_drop` with Exact RC Conservation -/

/-- Counts occurrences of address `a` in a pending drop worklist `wl`. -/
def countWl (a : Addr) : List Addr → Nat
  | [] => 0
  | x :: xs => (if x == a then 1 else 0) + countWl a xs

theorem countWl_append (a : Addr) (w1 w2 : List Addr) :
    countWl a (w1 ++ w2) = countWl a w1 + countWl a w2 := by
  induction w1 with
  | nil => simp [countWl]
  | cons x xs ih =>
    simp [countWl, ih, Nat.add_assoc]

/-- Extracts all `.vPtr` addresses from a list of field values. -/
def extractPtrs : List Val → List Addr
  | [] => []
  | .vPtr a :: vs => a :: extractPtrs vs
  | _ :: vs => extractPtrs vs

theorem countWl_extractPtrs (a : Addr) (vs : List Val) :
    countWl a (extractPtrs vs) = countPtrList a vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases v with
    | vInt n => simp [extractPtrs, countPtrList, countPtrVal, ih]
    | vNull => simp [extractPtrs, countPtrList, countPtrVal, ih]
    | vPtr b =>
      simp [extractPtrs, countWl, countPtrList, countPtrVal, ih]

theorem mem_extractPtrs_iff (a : Addr) (vs : List Val) :
    a ∈ extractPtrs vs ↔ ∃ (i : Nat), vs[i]? = some (Val.vPtr a) := by
  induction vs with
  | nil => simp [extractPtrs]
  | cons v vs ih =>
    cases v with
    | vInt n =>
      simp only [extractPtrs, ih]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i + 1, by simpa using hi⟩
      · rintro ⟨i, hi⟩
        cases i with
        | zero => simp at hi
        | succ k => exact ⟨k, by simpa using hi⟩
    | vNull =>
      simp only [extractPtrs, ih]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i + 1, by simpa using hi⟩
      · rintro ⟨i, hi⟩
        cases i with
        | zero => simp at hi
        | succ k => exact ⟨k, by simpa using hi⟩
    | vPtr b =>
      simp only [extractPtrs, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, hi⟩)
        · exact ⟨0, by simp⟩
        · exact ⟨i + 1, by simpa using hi⟩
      · rintro ⟨i, hi⟩
        cases i with
        | zero => simp at hi; exact Or.inl hi.symm
        | succ k => exact Or.inr ⟨k, by simpa using hi⟩

theorem countWl_pos_of_mem {a : Addr} {wl : List Addr} (h : a ∈ wl) : 0 < countWl a wl := by
  induction wl with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hxs
    · simp only [countWl, beq_self_eq_true, ite_true]; omega
    · have := ih hxs
      simp only [countWl]
      omega

theorem countWl_eq_zero_of_not_mem {a : Addr} {wl : List Addr} (h : a ∉ wl) : countWl a wl = 0 := by
  induction wl with
  | nil => rfl
  | cons x xs ih =>
    have hne : x ≠ a := fun hx => h (by rw [hx]; exact List.mem_cons_self)
    have hnot : a ∉ xs := fun hx => h (List.mem_cons_of_mem x hx)
    simp [countWl, hne, ih hnot]

/-- Well-formedness generalized with an active drop worklist `wl` of pending decrements. -/
structure WellFormedWl (rf : RegFile) (H : Heap) (wl : List Addr) : Prop where
  noDangling : NoDangling rf H
  wlLive : ∀ (a : Addr), a ∈ wl → ∃ (c : HeapCell), H[a]? = some c ∧ c.live = true ∧ c.rc > 0
  rcExact : ∀ (a : Addr) (c : HeapCell), H[a]? = some c →
    (c.live = true → c.rc = totalRefs a rf H + countWl a wl) ∧
    (c.live = false → c.rc = 0 ∧ totalRefs a rf H + countWl a wl = 0)
  sizeConsistent : SizeConsistent H
  acyclic : AcyclicHeap H
  stolenSound : StolenMaskSound H

theorem wellFormed_iff_wl_nil (rf : RegFile) (H : Heap) :
    WellFormed rf H ↔ WellFormedWl rf H [] := by
  constructor
  · intro h
    refine ⟨h.noDangling, ?_, ?_, h.sizeConsistent, h.acyclic, h.stolenSound⟩
    · intro a ha; cases ha
    · intro a c ha
      simpa [countWl] using h.rcExact a c ha
  · intro h
    refine ⟨h.noDangling, ?_, h.sizeConsistent, h.acyclic, h.stolenSound⟩
    intro a c ha
    simpa [countWl] using h.rcExact a c ha

/-- Single step of iterative `s1_rc_drop` worklist: pops `a`, decrements `rc`, frees and enqueues children if `rc == 1`. -/
def dropWorklistStep (H : Heap) (a : Addr) (rest : List Addr) : Heap × List Addr :=
  match H[a]? with
  | some c =>
    if c.live then
      if c.rc ≤ 1 then
        let deadCell : HeapCell := { c with rc := 0, fields := [], live := false, stolenMask := 0 }
        (Heap.set H a deadCell, extractPtrs c.fields ++ rest)
      else
        (Heap.set H a { c with rc := c.rc - 1 }, rest)
    else
      (H, rest)
  | none => (H, rest)

/-- Fuel-bounded iterative `s1_rc_drop` worklist execution. -/
def dropWorklist : Nat → Heap → List Addr → Heap × List Addr
  | 0, H, wl => (H, wl)
  | _ + 1, H, [] => (H, [])
  | fuel + 1, H, a :: rest =>
    let (H1, wl1) := dropWorklistStep H a rest
    dropWorklist fuel H1 wl1

theorem dropWorklistStep_preserves_length (H : Heap) (a : Addr) (rest : List Addr) :
    (dropWorklistStep H a rest).1.length = H.length := by
  unfold dropWorklistStep
  cases H[a]? with
  | none => rfl
  | some c =>
    dsimp only
    split
    · split
      · exact Heap.length_set H a _
      · exact Heap.length_set H a _
    · rfl

theorem dropWorklist_preserves_length (fuel : Nat) (H : Heap) (wl : List Addr) :
    (dropWorklist fuel H wl).1.length = H.length := by
  induction fuel generalizing H wl with
  | zero => rfl
  | succ k ih =>
    cases wl with
    | nil => rfl
    | cons a rest =>
      simp only [dropWorklist]
      rw [ih, dropWorklistStep_preserves_length]

/-- Every single step of `dropWorklistStep` preserves `WellFormedWl`! -/
theorem dropWorklistStep_preserves_wellFormedWl {rf : RegFile} {H : Heap} {a : Addr} {rest : List Addr}
    (hwf : WellFormedWl rf H (a :: rest)) :
    WellFormedWl rf (dropWorklistStep H a rest).1 (dropWorklistStep H a rest).2 := by
  rcases hwf.wlLive a List.mem_cons_self with ⟨ca, hca, hcalive, hcarc⟩
  have halt : a < H.length := (List.getElem?_eq_some_iff.mp hca).1
  have hrc_eq : ca.rc = totalRefs a rf H + countWl a (a :: rest) :=
    (hwf.rcExact a ca hca).1 hcalive
  have hwl_a : countWl a (a :: rest) = 1 + countWl a rest := by
    simp [countWl]
  simp only [dropWorklistStep, hca, hcalive, ite_true]
  by_cases hrc1 : ca.rc ≤ 1
  · -- Branch 1: `ca.rc = 1` -> free cell `a`, enqueue children `extractPtrs ca.fields`
    have hca1 : ca.rc = 1 := by omega
    have htot0 : totalRefs a rf H = 0 := by omega
    have hrest0 : countWl a rest = 0 := by omega
    have hrf0 : countPtrList a rf = 0 := by unfold totalRefs at htot0; omega
    have hheap0 : countHeapRefs a H = 0 := by unfold totalRefs at htot0; omega
    have hnot_rest : a ∉ rest := by
      intro hmem
      have := countWl_pos_of_mem hmem
      omega
    have hnot_ch : a ∉ extractPtrs ca.fields := by
      intro hmem
      rcases (mem_extractPtrs_iff a ca.fields).mp hmem with ⟨i, hi⟩
      have := hwf.acyclic a ca hca hcalive i a hi ca hca
      omega
    let deadC : HeapCell := { ca with rc := 0, fields := [], live := false, stolenMask := 0 }
    simp only [hrc1, ite_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- NoDangling
      constructor
      · intro r x hr
        have hxne : x ≠ a := fun h => by
          subst h
          exact (countPtrList_eq_zero_iff x rf).mp hrf0 r (.vPtr x) hr rfl
        rcases hwf.noDangling.1 r x hr with ⟨d, hd, hdl, hdr⟩
        exact ⟨d, by rw [Heap.get?_set_ne H (fun h => hxne h.symm)]; exact hd, hdl, hdr⟩
      · intro p c hp hpl i x hi
        have hpne : p ≠ a := by
          intro h; subst h
          rw [Heap.get?_set_same H halt] at hp; cases hp
          simp at hpl
        rw [Heap.get?_set_ne H (fun h => hpne h.symm)] at hp
        have hxne : x ≠ a := fun h => by
          subst h
          exact (countHeapRefs_eq_zero_iff x H).mp hheap0 p c hp hpl i (.vPtr x) hi rfl
        rcases hwf.noDangling.2 p c hp hpl i x hi with ⟨d, hd, hdl, hdr⟩
        exact ⟨d, by rw [Heap.get?_set_ne H (fun h => hxne h.symm)]; exact hd, hdl, hdr⟩
    · -- wlLive
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hch | hre
      · have hxne : x ≠ a := fun h => hnot_ch (h ▸ hch)
        rcases (mem_extractPtrs_iff x ca.fields).mp hch with ⟨i, hi⟩
        rcases hwf.noDangling.2 a ca hca hcalive i x hi with ⟨d, hd, hdl, hdr⟩
        exact ⟨d, by rw [Heap.get?_set_ne H (fun h => hxne h.symm)]; exact hd, hdl, hdr⟩
      · have hxne : x ≠ a := fun h => hnot_rest (h ▸ hre)
        rcases hwf.wlLive x (List.mem_cons_of_mem a hre) with ⟨d, hd, hdl, hdr⟩
        exact ⟨d, by rw [Heap.get?_set_ne H (fun h => hxne h.symm)]; exact hd, hdl, hdr⟩
    · -- rcExact
      intro x c hx
      have hhref := countHeapRefs_set x H deadC hca
      have hdead_refs : countCellRefs x deadC = 0 := by simp [countCellRefs, deadC]
      have hca_refs : countCellRefs x ca = countPtrList x ca.fields := by
        simp [countCellRefs, hcalive]
      rw [hdead_refs, hca_refs, Nat.add_zero] at hhref
      have hwl_new : countWl x (extractPtrs ca.fields ++ rest) =
          countPtrList x ca.fields + countWl x rest := by
        rw [countWl_append, countWl_extractPtrs]
      by_cases hax : a = x
      · subst hax
        rw [Heap.get?_set_same H halt] at hx; cases hx
        constructor
        · intro h; simp at h
        · intro _
          refine ⟨rfl, ?_⟩
          have hch0 : countPtrList a ca.fields = 0 := by
            rw [← countWl_extractPtrs]
            exact countWl_eq_zero_of_not_mem hnot_ch
          unfold totalRefs
          rw [hwl_new, hch0, hrest0, hrf0]
          have hhref' : countHeapRefs a (Heap.set H a deadC) = 0 := by omega
          simpa [deadC] using hhref'
      · rw [Heap.get?_set_ne H hax] at hx
        have hwl_old : countWl x (a :: rest) = countWl x rest := by
          simp [countWl, hax]
        have hsum : totalRefs x rf (Heap.set H a deadC) + countWl x (extractPtrs ca.fields ++ rest) =
            totalRefs x rf H + countWl x (a :: rest) := by
          unfold totalRefs
          rw [hwl_new, hwl_old]
          omega
        rw [hsum]
        exact hwf.rcExact x c hx
    · -- sizeConsistent
      intro x c hx hxl
      by_cases hax : a = x
      · subst hax
        rw [Heap.get?_set_same H halt] at hx; cases hx
        simp at hxl
      · rw [Heap.get?_set_ne H hax] at hx
        exact hwf.sizeConsistent x c hx hxl
    · -- acyclic
      intro p c hp hpl i x hi d hd
      have hpne : p ≠ a := by
        intro h; subst h
        rw [Heap.get?_set_same H halt] at hp; cases hp
        simp at hpl
      rw [Heap.get?_set_ne H (fun h => hpne h.symm)] at hp
      have hxne : x ≠ a := fun h => by
        subst h
        exact (countHeapRefs_eq_zero_iff x H).mp hheap0 p c hp hpl i (.vPtr x) hi rfl
      rw [Heap.get?_set_ne H (fun h => hxne h.symm)] at hd
      exact hwf.acyclic p c hp hpl i x hi d hd
    · -- stolenSound
      intro x c hx hxl i hi hbit
      by_cases hax : a = x
      · subst hax
        rw [Heap.get?_set_same H halt] at hx; cases hx
        simp at hxl
      · rw [Heap.get?_set_ne H hax] at hx
        exact hwf.stolenSound x c hx hxl i hi hbit
  · -- Branch 2: `ca.rc > 1` -> decrement `rc` by 1
    have hgt1 : ca.rc > 1 := by omega
    let decC : HeapCell := { ca with rc := ca.rc - 1, live := true }
    simp only [hrc1, ite_false]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- NoDangling
      constructor
      · intro r x hr
        rcases hwf.noDangling.1 r x hr with ⟨d, hd, hdl, hdr⟩
        by_cases hax : a = x
        · subst hax
          rw [hca] at hd; cases hd
          exact ⟨decC, Heap.get?_set_same H halt _, rfl, by simp [decC]; omega⟩
        · exact ⟨d, by rw [Heap.get?_set_ne H hax]; exact hd, hdl, hdr⟩
      · intro p c hp hpl i x hi
        have hp0 : ∃ c0, H[p]? = some c0 ∧ c0.live = true ∧ c0.fields = c.fields := by
          by_cases hap : a = p
          · subst hap
            rw [Heap.get?_set_same H halt] at hp; cases hp
            exact ⟨ca, hca, hcalive, rfl⟩
          · rw [Heap.get?_set_ne H hap] at hp
            exact ⟨c, hp, hpl, rfl⟩
        rcases hp0 with ⟨c0, hc0, hc0l, hcf⟩
        rw [← hcf] at hi
        rcases hwf.noDangling.2 p c0 hc0 hc0l i x hi with ⟨d, hd, hdl, hdr⟩
        by_cases hax : a = x
        · subst hax
          rw [hca] at hd; cases hd
          exact ⟨decC, Heap.get?_set_same H halt _, rfl, by simp [decC]; omega⟩
        · exact ⟨d, by rw [Heap.get?_set_ne H hax]; exact hd, hdl, hdr⟩
    · -- wlLive
      intro x hx
      rcases hwf.wlLive x (List.mem_cons_of_mem a hx) with ⟨d, hd, hdl, hdr⟩
      by_cases hax : a = x
      · subst hax
        rw [hca] at hd; cases hd
        exact ⟨decC, Heap.get?_set_same H halt _, rfl, by simp [decC]; omega⟩
      · exact ⟨d, by rw [Heap.get?_set_ne H hax]; exact hd, hdl, hdr⟩
    · -- rcExact
      intro x c hx
      have hhref := countHeapRefs_set x H decC hca
      have hsame : countCellRefs x decC = countCellRefs x ca := by
        simp [countCellRefs, decC, hcalive]
      rw [hsame] at hhref
      have hhref_eq : countHeapRefs x (Heap.set H a decC) = countHeapRefs x H := by omega
      by_cases hax : a = x
      · subst hax
        rw [Heap.get?_set_same H halt] at hx; cases hx
        constructor
        · intro _
          unfold totalRefs at hrc_eq ⊢
          rw [hhref_eq]
          dsimp only
          omega
        · intro hfalse; simp at hfalse
      · rw [Heap.get?_set_ne H hax] at hx
        have hwl_old : countWl x (a :: rest) = countWl x rest := by
          simp [countWl, hax]
        have htot : totalRefs x rf (Heap.set H a decC) + countWl x rest =
            totalRefs x rf H + countWl x (a :: rest) := by
          unfold totalRefs
          rw [hhref_eq, hwl_old]
        rw [htot]
        exact hwf.rcExact x c hx
    · -- sizeConsistent
      intro x c hx hxl
      by_cases hax : a = x
      · subst hax
        rw [Heap.get?_set_same H halt] at hx; cases hx
        exact hwf.sizeConsistent a ca hca hcalive
      · rw [Heap.get?_set_ne H hax] at hx
        exact hwf.sizeConsistent x c hx hxl
    · -- acyclic
      intro p c hp hpl i x hi d hd
      have hp0 : ∃ c0, H[p]? = some c0 ∧ c0.live = true ∧ c0.fields = c.fields ∧ c0.rank = c.rank := by
        by_cases hap : a = p
        · subst hap
          rw [Heap.get?_set_same H halt] at hp; cases hp
          exact ⟨ca, hca, hcalive, rfl, rfl⟩
        · rw [Heap.get?_set_ne H hap] at hp
          exact ⟨c, hp, hpl, rfl, rfl⟩
      have hd0 : ∃ d0, H[x]? = some d0 ∧ d0.rank = d.rank := by
        by_cases hax : a = x
        · subst hax
          rw [Heap.get?_set_same H halt] at hd; cases hd
          exact ⟨ca, hca, rfl⟩
        · rw [Heap.get?_set_ne H hax] at hd
          exact ⟨d, hd, rfl⟩
      rcases hp0 with ⟨c0, hc0, hc0l, hcf, hcr⟩
      rcases hd0 with ⟨d0, hd0', hdr⟩
      rw [← hcf] at hi
      have := hwf.acyclic p c0 hc0 hc0l i x hi d0 hd0'
      omega
    · -- stolenSound
      intro x c hx hxl i hi hbit
      by_cases hax : a = x
      · subst hax
        rw [Heap.get?_set_same H halt] at hx; cases hx
        exact hwf.stolenSound a ca hca hcalive i hi hbit
      · rw [Heap.get?_set_ne H hax] at hx
        exact hwf.stolenSound x c hx hxl i hi hbit

/-- Multi-step preservation of `WellFormedWl` across arbitrary fuel. -/
theorem dropWorklist_preserves_wellFormedWl (fuel : Nat) {rf : RegFile} {H : Heap} {wl : List Addr}
    (hwf : WellFormedWl rf H wl) :
    WellFormedWl rf (dropWorklist fuel H wl).1 (dropWorklist fuel H wl).2 := by
  induction fuel generalizing H wl with
  | zero => exact hwf
  | succ k ih =>
    cases wl with
    | nil => exact hwf
    | cons a rest =>
      simp only [dropWorklist]
      exact ih (dropWorklistStep_preserves_wellFormedWl hwf)

/--
  Clearing register `r` (which holds `.vPtr a`) and enqueueing `a` into the drop worklist
  preserves `WellFormedWl`.
-/
theorem clearReg_enqueue_wellFormedWl {rf : RegFile} {H : Heap} (hwf : WellFormed rf H)
    {r : Reg} {a : Addr} (hr : rf[r]? = some (Val.vPtr a)) :
    WellFormedWl (RegFile.set rf r .vNull) H [a] := by
  rcases hwf.noDangling.1 r a hr with ⟨ca, hca, hcalive, hcarc⟩
  have hget : RegFile.get rf r = .vPtr a := by
    rw [RegFile.get_eq_getElem?_getD, hr]; rfl
  refine ⟨?_, ?_, ?_, hwf.sizeConsistent, hwf.acyclic, hwf.stolenSound⟩
  · constructor
    · intro r' x hr'
      rcases regSet_getElem?_cases rf r .vNull r' (.vPtr x) hr' with ⟨_, h⟩ | ⟨_, h | h⟩
      · cases h
      · exact hwf.noDangling.1 r' x h
      · cases h
    · exact hwf.noDangling.2
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact ⟨ca, hca, hcalive, hcarc⟩
  · intro x c hx
    have hset := countPtrList_regSet x rf r .vNull
    rw [hget, countPtrVal_vNull, Nat.add_zero] at hset
    have hsum : totalRefs x (RegFile.set rf r .vNull) H + countWl x [a] = totalRefs x rf H := by
      unfold totalRefs
      by_cases hax : a = x
      · subst hax
        simp only [countWl, beq_self_eq_true, ite_true, Nat.add_zero]
        rw [countPtrVal_vPtr_same] at hset
        omega
      · simp only [countWl, beq_iff_eq, hax, ite_false, Nat.add_zero]
        rw [countPtrVal_vPtr_ne hax] at hset
        omega
    rw [hsum]
    exact hwf.rcExact x c hx

/-- Complete `s1_rc_drop` on register `r` (clears `r` to `.vNull` and drains the worklist). -/
def execRcDrop (fuel : Nat) (r : Reg) (rf : RegFile) (H : Heap) : RegFile × Heap × List Addr :=
  match RegFile.get rf r with
  | .vPtr a =>
    let rf' := RegFile.set rf r .vNull
    let (H', wl') := dropWorklist fuel H [a]
    (rf', H', wl')
  | _ => (RegFile.set rf r .vNull, H, [])

/-- When `execRcDrop` drains its worklist (`wl' = []`), full `WellFormed` is preserved! -/
theorem execRcDrop_preserves_wellFormed (fuel : Nat) {rf : RegFile} {H : Heap} (hwf : WellFormed rf H)
    {r : Reg}
    (hdrain : (execRcDrop fuel r rf H).2.2 = []) :
    WellFormed (execRcDrop fuel r rf H).1 (execRcDrop fuel r rf H).2.1 := by
  unfold execRcDrop at hdrain ⊢
  cases hget : RegFile.get rf r with
  | vInt n =>
    have hnd : ∀ b, RegFile.get rf r ≠ Val.vPtr b := by rw [hget]; intro b h; cases h
    exact execRcDupVal_preserves_wellFormed (v := Val.vNull) hwf hnd (by intro a h; cases h)
  | vNull =>
    have hnd : ∀ b, RegFile.get rf r ≠ Val.vPtr b := by rw [hget]; intro b h; cases h
    exact execRcDupVal_preserves_wellFormed (v := Val.vNull) hwf hnd (by intro a h; cases h)
  | vPtr a =>
    simp only [hget] at hdrain ⊢
    have hr : rf[r]? = some (.vPtr a) := (regGet_eq_vPtr_iff rf r a).mp hget
    have hwl0 := clearReg_enqueue_wellFormedWl hwf hr
    have hwl1 := dropWorklist_preserves_wellFormedWl fuel hwl0
    rw [hdrain] at hwl1
    exact (wellFormed_iff_wl_nil _ _).mpr hwl1

/-! ### Owned Field Stealing (`s1_box_take_field` / `fs_steal_at_dup` / `fs_steal_direct_unique`) -/

/--
  Operational semantics of `fieldSteal baseReg slot dstReg rf H`:
  Mirrors `s1_box_take_field` and inline `fs_steal_at_dup` in `ir_opt_field_steal.zed`:
    - When `base` is a live box with `rc == 1` (unique owner):
      steals `v = fields[slot]` directly into `dstReg` with **zero `s1_rc_dup`**,
      writes `.vNull` into `fields[slot]`, and sets bit `slot` in `stolenMask`.
    - When `base` is a live box with `rc > 1` (shared):
      reads `v = fields[slot]` and performs `execRcDupVal v dstReg rf H`,
      leaving the box cell and all its fields untouched for other aliases.
-/
def execFieldSteal (baseReg : Reg) (slot : Nat) (dstReg : Reg) (rf : RegFile) (H : Heap) :
    RegFile × Heap :=
  match RegFile.get rf baseReg with
  | .vPtr a =>
    match H[a]? with
    | some c =>
      if c.live then
        match c.fields[slot]? with
        | some v =>
          if c.rc == 1 then
            let newFields := List.set c.fields slot .vNull
            let newCell : HeapCell :=
              { c with fields := newFields, live := true, stolenMask := maskSetBit c.stolenMask slot }
            (RegFile.set rf dstReg v, Heap.set H a newCell)
          else
            execRcDupVal v dstReg rf H
        | none => (rf, H)
      else (rf, H)
    | none => (rf, H)
  | _ => (rf, H)

theorem execFieldSteal_preserves_length (baseReg : Reg) (slot : Nat) (dstReg : Reg)
    (rf : RegFile) (H : Heap) :
    (execFieldSteal baseReg slot dstReg rf H).2.length = H.length := by
  unfold execFieldSteal
  cases RegFile.get rf baseReg with
  | vInt _ => rfl
  | vNull => rfl
  | vPtr a =>
    dsimp only
    cases H[a]? with
    | none => rfl
    | some c =>
      dsimp only
      split
      · cases c.fields[slot]? with
        | none => rfl
        | some v =>
          dsimp only
          split
          · exact Heap.length_set H a _
          · unfold execRcDupVal
            cases v with
            | vInt _ => rfl
            | vNull => rfl
            | vPtr tgt => exact heapIncRc_length H tgt
      · rfl

/--
  Field Stealing Preservation Theorem:
  For any well-formed state `(rf, H)` and fresh/non-pointer `dstReg`, `execFieldSteal`
  preserves full `WellFormed` (zero dangling pointers, exact RC conservation, size
  consistency, acyclicity, and stolen-mask soundness) on BOTH the `rc == 1` fast steal
  path and the `rc > 1` shared fallback path.
-/
theorem execFieldSteal_preserves_wellFormed {rf : RegFile} {H : Heap} (hwf : WellFormed rf H)
    {baseReg dstReg : Reg} {slot : Nat}
    (hdst : ∀ b, RegFile.get rf dstReg ≠ Val.vPtr b) :
    WellFormed (execFieldSteal baseReg slot dstReg rf H).1
               (execFieldSteal baseReg slot dstReg rf H).2 := by
  have hdst0 : ∀ x, countPtrVal x (RegFile.get rf dstReg) = 0 := by
    intro x; exact (countPtrVal_eq_zero_iff x _).mpr (hdst x)
  unfold execFieldSteal
  cases hbase : RegFile.get rf baseReg with
  | vInt _ => exact hwf
  | vNull => exact hwf
  | vPtr a =>
    dsimp only
    cases ha : H[a]? with
    | none => exact hwf
    | some c =>
      dsimp only
      by_cases hlive : c.live = true
      · simp only [hlive, ite_true]
        cases hslot : c.fields[slot]? with
        | none => exact hwf
        | some v =>
          dsimp only
          by_cases hrc1 : c.rc = 1
          · -- Fast steal path (`rc == 1`): ownership transfer from `c.fields[slot]` to `dstReg`
            have hbeq : (c.rc == 1) = true := beq_iff_eq.mpr hrc1
            simp only [hbeq, ite_true]
            have halt : a < H.length := (List.getElem?_eq_some_iff.mp ha).1
            have hslt : slot < c.fields.length := (List.getElem?_eq_some_iff.mp hslot).1
            let newFields := List.set c.fields slot Val.vNull
            let newCell : HeapCell :=
              { c with fields := newFields, live := true, stolenMask := maskSetBit c.stolenMask slot }
            have hne_dst_a : ∀ b, v = Val.vPtr b → b ≠ a := by
              intro b hb
              subst hb
              intro heq; subst heq
              exact wellFormed_no_self_edge hwf ha hlive hslot
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · -- NoDangling
              constructor
              · intro r x hr
                rcases regSet_getElem?_cases rf dstReg v r (.vPtr x) hr with ⟨_, hvx⟩ | ⟨_, hrf | hnull⟩
                · subst hvx
                  rcases hwf.noDangling.2 a c ha hlive slot x hslot with ⟨d, hd, hdl, hdr⟩
                  have hxa : x ≠ a := hne_dst_a x rfl
                  exact ⟨d, by rw [Heap.get?_set_ne H (fun h => hxa h.symm)]; exact hd, hdl, hdr⟩
                · rcases hwf.noDangling.1 r x hrf with ⟨d, hd, hdl, hdr⟩
                  by_cases hax : a = x
                  · subst hax
                    rw [ha] at hd; cases hd
                    exact ⟨newCell, Heap.get?_set_same H halt newCell, rfl, by simp [newCell, hrc1]⟩
                  · exact ⟨d, by rw [Heap.get?_set_ne H hax]; exact hd, hdl, hdr⟩
                · cases hnull
              · intro p cell hp hpl i x hi
                by_cases hap : a = p
                · subst hap
                  rw [Heap.get?_set_same H halt] at hp; cases hp
                  by_cases his : i = slot
                  · subst his
                    simp only [List.getElem?_set_self hslt] at hi
                    cases hi
                  · simp only [List.getElem?_set_ne (fun h => his h.symm)] at hi
                    rcases hwf.noDangling.2 a c ha hlive i x hi with ⟨d, hd, hdl, hdr⟩
                    have hxa : x ≠ a := by
                      intro heq; subst heq
                      exact wellFormed_no_self_edge hwf ha hlive hi
                    exact ⟨d, by rw [Heap.get?_set_ne H (fun h => hxa h.symm)]; exact hd, hdl, hdr⟩
                · rw [Heap.get?_set_ne H hap] at hp
                  rcases hwf.noDangling.2 p cell hp hpl i x hi with ⟨d, hd, hdl, hdr⟩
                  by_cases hax : a = x
                  · subst hax
                    rw [ha] at hd; cases hd
                    exact ⟨newCell, Heap.get?_set_same H halt newCell, rfl, by simp [newCell, hrc1]⟩
                  · exact ⟨d, by rw [Heap.get?_set_ne H hax]; exact hd, hdl, hdr⟩
            · -- RcExact: exact conservation! Register gains `countPtrVal x v`, cell `a` loses `countPtrVal x v`!
              intro x cell hx
              have hreg := countPtrList_regSet x rf dstReg v
              rw [hdst0 x, Nat.add_zero] at hreg
              have hfset := countPtrList_set x c.fields Val.vNull hslot
              rw [countPtrVal_vNull, Nat.add_zero] at hfset
              have hhref := countHeapRefs_set x H newCell ha
              have hcell_old : countCellRefs x c = countPtrList x c.fields := by
                simp [countCellRefs, hlive]
              have hcell_new : countCellRefs x newCell = countPtrList x newFields := by
                simp [countCellRefs, newCell]
              rw [hcell_old, hcell_new] at hhref
              have htot_eq : totalRefs x (RegFile.set rf dstReg v) (Heap.set H a newCell) =
                  totalRefs x rf H := by
                unfold totalRefs
                dsimp only [newFields] at hhref
                omega
              rw [htot_eq]
              by_cases hax : a = x
              · subst hax
                rw [Heap.get?_set_same H halt] at hx; cases hx
                exact ⟨fun _ => (hwf.rcExact a c ha).1 hlive, fun h => by simp at h⟩
              · rw [Heap.get?_set_ne H hax] at hx
                exact hwf.rcExact x cell hx
            · -- SizeConsistent
              intro x cell hx hxl
              by_cases hax : a = x
              · subst hax
                rw [Heap.get?_set_same H halt] at hx; cases hx
                have hsc := hwf.sizeConsistent a c ha hlive
                simp [hsc]
              · rw [Heap.get?_set_ne H hax] at hx
                exact hwf.sizeConsistent x cell hx hxl
            · -- AcyclicHeap
              intro p cell hp hpl i x hi d hd
              have hp0 : ∃ c0, H[p]? = some c0 ∧ c0.live = true ∧ c0.fields[i]? = some (.vPtr x) ∧ c0.rank = cell.rank := by
                by_cases hap : a = p
                · subst hap
                  rw [Heap.get?_set_same H halt] at hp; cases hp
                  by_cases his : i = slot
                  · subst his
                    simp only [List.getElem?_set_self hslt] at hi
                    cases hi
                  · simp only [List.getElem?_set_ne (fun h => his h.symm)] at hi
                    exact ⟨c, ha, hlive, hi, rfl⟩
                · rw [Heap.get?_set_ne H hap] at hp
                  exact ⟨cell, hp, hpl, hi, rfl⟩
              have hd0 : ∃ d0, H[x]? = some d0 ∧ d0.rank = d.rank := by
                by_cases hax : a = x
                · subst hax
                  rw [Heap.get?_set_same H halt] at hd; cases hd
                  exact ⟨c, ha, rfl⟩
                · rw [Heap.get?_set_ne H hax] at hd
                  exact ⟨d, hd, rfl⟩
              rcases hp0 with ⟨c0, hc0, hc0l, hci, hcr⟩
              rcases hd0 with ⟨d0, hd0', hdr⟩
              have := hwf.acyclic p c0 hc0 hc0l i x hci d0 hd0'
              omega
            · -- StolenMaskSound
              intro x cell hx hxl i hi hbit
              by_cases hax : a = x
              · subst hax
                rw [Heap.get?_set_same H halt] at hx; cases hx
                by_cases his : i = slot
                · subst his
                  simp [hslt]
                · simp only at hbit
                  rw [maskHasBit_setBit_ne c.stolenMask (fun h => his h.symm)] at hbit
                  have hold := hwf.stolenSound a c ha hlive i hi hbit
                  simp only [List.getElem?_set_ne (fun h => his h.symm)]
                  exact hold
              · rw [Heap.get?_set_ne H hax] at hx
                exact hwf.stolenSound x cell hx hxl i hi hbit
          · -- Shared fallback path (`rc ≠ 1`): delegates to `execRcDupVal`
            have hbeq : (c.rc == 1) = false := beq_false_of_ne hrc1
            simp only [hbeq, Bool.false_eq_true, ite_false]
            exact execRcDupVal_preserves_wellFormed hwf hdst (fun b hb => by
              subst hb
              exact hwf.noDangling.2 a c ha hlive slot b hslot)
      · simp only [hlive]
        exact hwf

/-- On the unique (`rc == 1`) path, `execFieldSteal` performs zero child RC bump and sets bit `slot` in `stolenMask`. -/
theorem execFieldSteal_unique_zero_dup {rf : RegFile} {H : Heap} (hwf : WellFormed rf H)
    {baseReg dstReg : Reg} {a child : Addr} {c : HeapCell} {slot : Nat}
    (hbase : RegFile.get rf baseReg = .vPtr a)
    (ha : H[a]? = some c) (hlive : c.live = true) (hrc1 : c.rc = 1)
    (hslot : c.fields[slot]? = some (.vPtr child)) :
    let (rf', H') := execFieldSteal baseReg slot dstReg rf H
    RegFile.get rf' dstReg = .vPtr child ∧
    H'[child]? = H[child]? ∧
    (∃ c', H'[a]? = some c' ∧ c'.fields[slot]? = some .vNull ∧ maskHasBit c'.stolenMask slot = true) := by
  have halt : a < H.length := (List.getElem?_eq_some_iff.mp ha).1
  have hslt : slot < c.fields.length := (List.getElem?_eq_some_iff.mp hslot).1
  have hne : a ≠ child := fun heq => by
    subst heq
    exact wellFormed_no_self_edge hwf ha hlive hslot
  have hbeq : (c.rc == 1) = true := beq_iff_eq.mpr hrc1
  simp only [execFieldSteal, hbase, ha, hlive, ite_true, hslot, hbeq]
  refine ⟨RegFile.get_set_same rf dstReg (.vPtr child), Heap.get?_set_ne H hne _, ?_⟩
  refine ⟨{ c with fields := List.set c.fields slot .vNull, live := true, stolenMask := maskSetBit c.stolenMask slot },
    Heap.get?_set_same H halt _, ?_, maskHasBit_setBit_same c.stolenMask slot⟩
  simp [hslt]

/-- On the shared (`rc > 1`) path, `execFieldSteal` leaves the container cell `a` completely untouched. -/
theorem execFieldSteal_shared_preserves_container {rf : RegFile} {H : Heap} (hwf : WellFormed rf H)
    {baseReg dstReg : Reg} {a : Addr} {c : HeapCell} {slot : Nat} {v : Val}
    (hbase : RegFile.get rf baseReg = .vPtr a)
    (ha : H[a]? = some c) (hlive : c.live = true) (hrc : c.rc > 1)
    (hslot : c.fields[slot]? = some v) :
    let (rf', H') := execFieldSteal baseReg slot dstReg rf H
    RegFile.get rf' dstReg = v ∧ H'[a]? = some c := by
  have hne1 : c.rc ≠ 1 := by omega
  have hbeq : (c.rc == 1) = false := beq_false_of_ne hne1
  simp only [execFieldSteal, hbase, ha, hlive, ite_true, hslot, hbeq, Bool.false_eq_true, ite_false]
  unfold execRcDupVal
  cases v with
  | vInt n =>
    exact ⟨RegFile.get_set_same rf dstReg (.vInt n), ha⟩
  | vNull =>
    exact ⟨RegFile.get_set_same rf dstReg .vNull, ha⟩
  | vPtr child =>
    have hne : child ≠ a := fun heq => by
      subst heq
      exact wellFormed_no_self_edge hwf ha hlive hslot
    refine ⟨RegFile.get_set_same rf dstReg (.vPtr child), ?_⟩
    dsimp only
    unfold heapIncRc
    cases H[child]? with
    | none => exact ha
    | some dc =>
      dsimp only
      split
      · rw [Heap.get?_set_ne H hne]; exact ha
      · exact ha

/-! ### Detached Reuse Token (`s1_try_reuse` / `s1_box_alloc_reuse`) & Inline FIP Reuse -/

/-- Reuse token carried across CFG edges from a dominating `s1_try_reuse` to branch `s1_box_alloc_reuse`. -/
inductive ReuseToken where
  | tokNull
  | tokCell (a : Addr) (nwords : Nat)
  deriving DecidableEq, Repr

/-- Well-formedness extended with a detached reuse token `tok` (the cell is exclusively owned by the token). -/
structure WellFormedTok (rf : RegFile) (H : Heap) (tok : ReuseToken) : Prop where
  wf : WellFormed rf H
  tokValid : ∀ a nw, tok = .tokCell a nw →
    ∃ c, H[a]? = some c ∧ c.live = false ∧ c.nwords = nw ∧ nw ≥ 1 ∧ c.rc = 0 ∧ totalRefs a rf H = 0

theorem wellFormed_to_tokNull {rf : RegFile} {H : Heap} (hwf : WellFormed rf H) :
    WellFormedTok rf H .tokNull :=
  ⟨hwf, fun _ _ h => by cases h⟩

/--
  Allocates a fresh box of size `nwords` (`nwords ≥ 1`) with initial fields `initFields`
  (every pointer in `initFields` is already owned or will be transferred from `rf` — here
  we model `allocFreshNull` which allocates a zero-initialized `nwords`-word box with `rc = 1`,
  exactly matching `s1_box_alloc(nwords)` before subsequent field stores).
-/
def execAllocFreshBox (nwords : Nat) (k : BoxKind) (dst : Reg) (rf : RegFile) (H : Heap) :
    RegFile × Heap :=
  let newAddr : Addr := H.length
  let newCell : HeapCell :=
    { rc := 1
    , nwords := nwords
    , kind := k
    , fields := List.replicate nwords .vNull
    , live := true
    , rank := maxRank H + 1
    , stolenMask := 0 }
  (RegFile.set rf dst (.vPtr newAddr), H ++ [newCell])

theorem execAllocFreshBox_preserves_wellFormed {rf : RegFile} {H : Heap} (hwf : WellFormed rf H)
    {nwords : Nat} {k : BoxKind} {dst : Reg}
    (hnw : nwords ≥ 1)
    (hdst : ∀ b, RegFile.get rf dst ≠ Val.vPtr b) :
    WellFormed (execAllocFreshBox nwords k dst rf H).1
               (execAllocFreshBox nwords k dst rf H).2 := by
  have hdst0 : ∀ x, countPtrVal x (RegFile.get rf dst) = 0 := by
    intro x; exact (countPtrVal_eq_zero_iff x _).mpr (hdst x)
  unfold execAllocFreshBox
  let newAddr : Addr := H.length
  let newCell : HeapCell :=
    { rc := 1, nwords := nwords, kind := k, fields := List.replicate nwords .vNull
    , live := true, rank := maxRank H + 1, stolenMask := 0 }
  have hrf_no_new : countPtrList newAddr rf = 0 := by
    rw [countPtrList_eq_zero_iff]
    intro i v hi heq
    subst heq
    rcases hwf.noDangling.1 i newAddr hi with ⟨c, hc, _, _⟩
    have hlt := (List.getElem?_eq_some_iff.mp hc).1
    omega
  have hheap_no_new : countHeapRefs newAddr H = 0 := by
    rw [countHeapRefs_eq_zero_iff]
    intro p c hp hpl i v hi heq
    subst heq
    rcases hwf.noDangling.2 p c hp hpl i newAddr hi with ⟨d, hd, _, _⟩
    have hlt := (List.getElem?_eq_some_iff.mp hd).1
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- NoDangling
    constructor
    · intro r a hr
      rcases regSet_getElem?_cases rf dst (.vPtr newAddr) r (.vPtr a) hr with ⟨_, heq⟩ | ⟨_, hrf | hnull⟩
      · cases heq
        refine ⟨newCell, ?_, rfl, Nat.zero_lt_one⟩
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp [newCell]
      · rcases hwf.noDangling.1 r a hrf with ⟨c, hc, hcl, hcr⟩
        have halt := (List.getElem?_eq_some_iff.mp hc).1
        exact ⟨c, by rw [List.getElem?_append_left halt]; exact hc, hcl, hcr⟩
      · cases hnull
    · intro p c hp hpl i a hi
      by_cases hplt : p < H.length
      · rw [List.getElem?_append_left hplt] at hp
        rcases hwf.noDangling.2 p c hp hpl i a hi with ⟨d, hd, hdl, hdr⟩
        have halt := (List.getElem?_eq_some_iff.mp hd).1
        exact ⟨d, by rw [List.getElem?_append_left halt]; exact hd, hdl, hdr⟩
      · have hple : H.length ≤ p := Nat.le_of_not_lt hplt
        rw [List.getElem?_append_right hple] at hp
        have hp0 : p - H.length = 0 := by
          have hlt1 := (List.getElem?_eq_some_iff.mp hp).1
          simp at hlt1; omega
        rw [hp0] at hp; simp at hp; subst hp
        simp only at hi
        have hnil := List.mem_of_getElem? hi
        rw [List.mem_replicate] at hnil
        cases hnil.2
  · -- RcExact
    intro a c ha
    have hreg := countPtrList_regSet a rf dst (.vPtr newAddr)
    rw [hdst0 a, Nat.add_zero] at hreg
    have hnew_refs : countCellRefs a newCell = 0 := by
      simp [countCellRefs, newCell, countPtrList_replicate_vNull]
    have hhref_app : countHeapRefs a (H ++ [newCell]) = countHeapRefs a H := by
      rw [countHeapRefs_append, countHeapRefs_cons, countHeapRefs_nil, hnew_refs]
      omega
    by_cases halt : a < H.length
    · rw [List.getElem?_append_left halt] at ha
      have hne : newAddr ≠ a := Nat.ne_of_gt halt
      rw [countPtrVal_vPtr_ne hne, Nat.add_zero] at hreg
      have htot : totalRefs a (RegFile.set rf dst (.vPtr newAddr)) (H ++ [newCell]) = totalRefs a rf H := by
        unfold totalRefs; rw [hhref_app, hreg]
      rw [htot]
      exact hwf.rcExact a c ha
    · have hale : H.length ≤ a := Nat.le_of_not_lt halt
      rw [List.getElem?_append_right hale] at ha
      have ha0 : a - H.length = 0 := by
        have hlt1 := (List.getElem?_eq_some_iff.mp ha).1
        simp at hlt1; omega
      have haeq : a = newAddr := by
        have : a - H.length = 0 := ha0
        exact Nat.le_antisymm (Nat.le_of_sub_eq_zero this) hale
      subst haeq
      rw [ha0] at ha; simp at ha; subst ha
      rw [countPtrVal_vPtr_same] at hreg
      constructor
      · intro _
        unfold totalRefs
        rw [hhref_app, hreg, hrf_no_new, hheap_no_new]
      · intro hfalse; simp at hfalse
  · -- SizeConsistent
    intro a c ha hal
    by_cases halt : a < H.length
    · rw [List.getElem?_append_left halt] at ha
      exact hwf.sizeConsistent a c ha hal
    · have hale : H.length ≤ a := Nat.le_of_not_lt halt
      rw [List.getElem?_append_right hale] at ha
      have ha0 : a - H.length = 0 := by
        have hlt1 := (List.getElem?_eq_some_iff.mp ha).1
        simp at hlt1; omega
      rw [ha0] at ha; simp at ha; subst ha
      simp [hnw]
  · -- AcyclicHeap
    intro p c hp hpl i a hi d hd
    by_cases hplt : p < H.length
    · rw [List.getElem?_append_left hplt] at hp
      rcases hwf.noDangling.2 p c hp hpl i a hi with ⟨d0, hd0, _, _⟩
      have halt := (List.getElem?_eq_some_iff.mp hd0).1
      rw [List.getElem?_append_left halt] at hd
      exact hwf.acyclic p c hp hpl i a hi d hd
    · have hple : H.length ≤ p := Nat.le_of_not_lt hplt
      rw [List.getElem?_append_right hple] at hp
      have hp0 : p - H.length = 0 := by
        have hlt1 := (List.getElem?_eq_some_iff.mp hp).1
        simp at hlt1; omega
      rw [hp0] at hp; simp at hp; subst hp
      simp only at hi
      have hnil := List.mem_of_getElem? hi
      rw [List.mem_replicate] at hnil
      cases hnil.2
  · -- StolenMaskSound
    intro a c ha hal i hi hbit
    by_cases halt : a < H.length
    · rw [List.getElem?_append_left halt] at ha
      exact hwf.stolenSound a c ha hal i hi hbit
    · have hale : H.length ≤ a := Nat.le_of_not_lt halt
      rw [List.getElem?_append_right hale] at ha
      have ha0 : a - H.length = 0 := by
        have hlt1 := (List.getElem?_eq_some_iff.mp ha).1
        simp at hlt1; omega
      rw [ha0] at ha; simp at ha; subst ha
      simp [maskHasBit] at hbit

/--
  Operational semantics of `s1_try_reuse(baseReg, wantNwords, wantKind)`:
  Mirrors `ir_opt_fip_reuse.zed` / `ir_opt_fip_ext.zed`:
    - Clears `baseReg` to `.vNull` (dead-owner drop).
    - If `base` is a live box with `fusedHeaderGuard c.rc (packMeta c.nwords c.kind) wantNwords wantKind`:
      reclaims `a` by running `execRcDrop` (which frees `a` and drops all un-stolen children),
      returning `.tokCell a wantNwords`!
    - Otherwise (`rc > 1` or size/kind mismatch): runs `execRcDrop` and returns `.tokNull`.
-/
def execTryReuse (fuel : Nat) (baseReg : Reg) (wantNwords : Nat) (wantKind : BoxKind)
    (rf : RegFile) (H : Heap) : RegFile × Heap × ReuseToken × List Addr :=
  match RegFile.get rf baseReg with
  | .vPtr a =>
    let tok : ReuseToken :=
      match H[a]? with
      | some c =>
        if c.live && fusedHeaderGuard c.rc (packMeta c.nwords c.kind) wantNwords wantKind then
          .tokCell a wantNwords
        else
          .tokNull
      | none => .tokNull
    let (rf', H', wl') := execRcDrop fuel baseReg rf H
    (rf', H', tok, wl')
  | _ => (RegFile.set rf baseReg .vNull, H, .tokNull, [])

/-- Helper: once a cell is dead (`live = false`), `dropWorklistStep` never resurrects it or changes its `nwords`. -/
theorem dropWorklistStep_preserves_dead {rf : RegFile} {H : Heap} {x a : Addr} {rest : List Addr}
    {c : HeapCell} (hwf : WellFormedWl rf H (x :: rest))
    (ha : H[a]? = some c) (hdead : c.live = false) :
    (dropWorklistStep H x rest).1[a]? = some c := by
  have hne : x ≠ a := by
    intro heq; subst heq
    rcases hwf.wlLive x List.mem_cons_self with ⟨cx, hcx, hcxl, _⟩
    rw [ha] at hcx; cases hcx
    rw [hdead] at hcxl; cases hcxl
  unfold dropWorklistStep
  cases H[x]? with
  | none => exact ha
  | some cx =>
    dsimp only
    split
    · split
      · rw [Heap.get?_set_ne H hne]; exact ha
      · rw [Heap.get?_set_ne H hne]; exact ha
    · exact ha

theorem dropWorklist_preserves_dead (fuel : Nat) {rf : RegFile} {H : Heap} {a : Addr} {wl : List Addr}
    {c : HeapCell} (hwf : WellFormedWl rf H wl)
    (ha : H[a]? = some c) (hdead : c.live = false) :
    (dropWorklist fuel H wl).1[a]? = some c := by
  induction fuel generalizing H wl with
  | zero => exact ha
  | succ k ih =>
    cases wl with
    | nil => exact ha
    | cons x rest =>
      simp only [dropWorklist]
      exact ih (dropWorklistStep_preserves_wellFormedWl hwf)
        (dropWorklistStep_preserves_dead hwf ha hdead)

/--
  `execTryReuse` Preservation Theorem:
  When the drop worklist drains (`wl' = []`) with `fuel ≥ 1`, `execTryReuse` produces a
  valid `WellFormedTok rf' H' tok`!
  In particular, when `fusedHeaderGuard` fires (`rc == 1 ∧ nwords == wantNwords ∧ kind == wantKind`),
  the returned token `.tokCell a wantNwords` points to a dead cell with `rc = 0`, `totalRefs = 0`,
  and exact capacity `nwords = wantNwords` — proving zero use-after-free!
-/
theorem execTryReuse_preserves_wellFormedTok (fuel : Nat) {rf : RegFile} {H : Heap}
    (hwf : WellFormed rf H) {baseReg : Reg} {wantNwords : Nat} {wantKind : BoxKind}
    (hfuel : fuel ≥ 1)
    (hdrain : (execTryReuse fuel baseReg wantNwords wantKind rf H).2.2.2 = []) :
    let res := execTryReuse fuel baseReg wantNwords wantKind rf H
    WellFormedTok res.1 res.2.1 res.2.2.1 := by
  unfold execTryReuse at hdrain ⊢
  cases hbase : RegFile.get rf baseReg with
  | vInt _ =>
    have hnd : ∀ b, RegFile.get rf baseReg ≠ Val.vPtr b := by rw [hbase]; intro b h; cases h
    exact wellFormed_to_tokNull (execRcDupVal_preserves_wellFormed (v := Val.vNull) hwf hnd (by intro a h; cases h))
  | vNull =>
    have hnd : ∀ b, RegFile.get rf baseReg ≠ Val.vPtr b := by rw [hbase]; intro b h; cases h
    exact wellFormed_to_tokNull (execRcDupVal_preserves_wellFormed (v := Val.vNull) hwf hnd (by intro a h; cases h))
  | vPtr a =>
    simp only [hbase] at hdrain ⊢
    have hwf' : WellFormed (execRcDrop fuel baseReg rf H).1 (execRcDrop fuel baseReg rf H).2.1 :=
      execRcDrop_preserves_wellFormed fuel hwf hdrain
    refine ⟨hwf', ?_⟩
    intro a' nw htok
    cases ha : H[a]? with
    | none => simp [ha] at htok
    | some c =>
      simp only [ha] at htok
      by_cases hcond : (c.live && fusedHeaderGuard c.rc (packMeta c.nwords c.kind) wantNwords wantKind) = true
      · simp only [hcond, ite_true] at htok
        cases htok
        have hlive : c.live = true := (Bool.and_eq_true _ _).mp hcond |>.1
        have hguard : fusedHeaderGuard c.rc (packMeta c.nwords c.kind) wantNwords wantKind = true :=
          (Bool.and_eq_true _ _).mp hcond |>.2
        rcases (fusedHeaderGuard_iff c.rc c.nwords wantNwords c.kind wantKind).mp hguard with ⟨hrc1, hnw_eq, _⟩
        have hsc := hwf.sizeConsistent a c ha hlive
        have hr : rf[baseReg]? = some (.vPtr a) := (regGet_eq_vPtr_iff rf baseReg a).mp hbase
        have hwl0 := clearReg_enqueue_wellFormedWl hwf hr
        obtain ⟨fuel', rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
        have hstep : dropWorklistStep H a [] =
            (Heap.set H a { c with rc := 0, fields := [], live := false, stolenMask := 0 }, extractPtrs c.fields) := by
          simp [dropWorklistStep, ha, hlive, hrc1]
        have halt : a < H.length := (List.getElem?_eq_some_iff.mp ha).1
        have hwl1 := dropWorklistStep_preserves_wellFormedWl hwl0
        rw [hstep] at hwl1
        let deadC : HeapCell := { c with rc := 0, fields := [], live := false, stolenMask := 0 }
        have hdead_at : (Heap.set H a deadC)[a]? = some deadC := Heap.get?_set_same H halt deadC
        have hdead_after := dropWorklist_preserves_dead fuel' hwl1 hdead_at rfl
        have hdrop_eq : (execRcDrop (fuel' + 1) baseReg rf H).2.1 =
            (dropWorklist fuel' (Heap.set H a deadC) (extractPtrs c.fields)).1 := by
          simp [execRcDrop, hbase, dropWorklist, hstep, deadC]
        rw [hdrop_eq]
        have hdead_rc := (hwf'.rcExact a deadC (by rw [← hdrop_eq] at hdead_after; exact hdead_after)).2 rfl
        rw [hdrop_eq] at hdead_rc
        exact ⟨deadC, hdead_after, rfl, hnw_eq, by omega, rfl, hdead_rc.2⟩
      · simp only [hcond] at htok
        cases htok

/--
  Operational semantics of `s1_box_alloc_reuse(tok, nwords, k, dst)`:
    - If `tok = .tokCell a tokNw` and `tokNw == nwords`:
      reuses cell `a` **in-place** (`H'.length = H.length`, zero heap allocation!) with
      `rc = 1`, `kind = k`, `fields = replicate nwords .vNull`, `live = true`,
      `rank = maxRank H + 1`, `stolenMask = 0`, and writes `.vPtr a` to `dst`.
    - Otherwise (`.tokNull` or size mismatch): falls back to `execAllocFreshBox nwords k dst rf H`.
-/
def execAllocReuse (tok : ReuseToken) (nwords : Nat) (k : BoxKind) (dst : Reg)
    (rf : RegFile) (H : Heap) : RegFile × Heap :=
  match tok with
  | .tokCell a tokNw =>
    if tokNw == nwords then
      let reusedCell : HeapCell :=
        { rc := 1
        , nwords := nwords
        , kind := k
        , fields := List.replicate nwords .vNull
        , live := true
        , rank := maxRank H + 1
        , stolenMask := 0 }
      (RegFile.set rf dst (.vPtr a), Heap.set H a reusedCell)
    else
      execAllocFreshBox nwords k dst rf H
  | .tokNull => execAllocFreshBox nwords k dst rf H

/--
  `execAllocReuse` Preservation Theorem:
  Consuming a valid `WellFormedTok rf H tok` via `execAllocReuse` restores full `WellFormed rf' H'`
  with zero use-after-free and exact refcount conservation.
-/
theorem execAllocReuse_preserves_wellFormed {rf : RegFile} {H : Heap} {tok : ReuseToken}
    (htok : WellFormedTok rf H tok) {nwords : Nat} {k : BoxKind} {dst : Reg}
    (hnw : nwords ≥ 1)
    (hdst : ∀ b, RegFile.get rf dst ≠ Val.vPtr b) :
    WellFormed (execAllocReuse tok nwords k dst rf H).1
               (execAllocReuse tok nwords k dst rf H).2 := by
  have hdst0 : ∀ x, countPtrVal x (RegFile.get rf dst) = 0 := by
    intro x; exact (countPtrVal_eq_zero_iff x _).mpr (hdst x)
  unfold execAllocReuse
  cases tok with
  | tokNull =>
    exact execAllocFreshBox_preserves_wellFormed htok.wf hnw hdst
  | tokCell a tokNw =>
    dsimp only
    by_cases hsz : tokNw = nwords
    · have hbeq : (tokNw == nwords) = true := beq_iff_eq.mpr hsz
      simp only [hbeq, ite_true]
      rcases htok.tokValid a tokNw rfl with ⟨oldC, hold, hdead, _, _, _, htot0⟩
      have halt : a < H.length := (List.getElem?_eq_some_iff.mp hold).1
      have hrf0 : countPtrList a rf = 0 := by unfold totalRefs at htot0; omega
      have hheap0 : countHeapRefs a H = 0 := by unfold totalRefs at htot0; omega
      let reusedCell : HeapCell :=
        { rc := 1, nwords := nwords, kind := k, fields := List.replicate nwords .vNull
        , live := true, rank := maxRank H + 1, stolenMask := 0 }
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · -- NoDangling
        constructor
        · intro r x hr
          rcases regSet_getElem?_cases rf dst (.vPtr a) r (.vPtr x) hr with ⟨_, heq⟩ | ⟨_, hrf | hnull⟩
          · cases heq
            exact ⟨reusedCell, Heap.get?_set_same H halt reusedCell, rfl, Nat.zero_lt_one⟩
          · have hxa : x ≠ a := fun h => by
              subst h
              exact (countPtrList_eq_zero_iff x rf).mp hrf0 r (.vPtr x) hrf rfl
            rcases htok.wf.noDangling.1 r x hrf with ⟨d, hd, hdl, hdr⟩
            exact ⟨d, by rw [Heap.get?_set_ne H (fun h => hxa h.symm)]; exact hd, hdl, hdr⟩
          · cases hnull
        · intro p c hp hpl i x hi
          by_cases hap : a = p
          · subst hap
            rw [Heap.get?_set_same H halt] at hp; cases hp
            simp only at hi
            have hmem := List.mem_of_getElem? hi
            rw [List.mem_replicate] at hmem
            cases hmem.2
          · rw [Heap.get?_set_ne H hap] at hp
            have hxa : x ≠ a := fun h => by
              subst h
              exact (countHeapRefs_eq_zero_iff x H).mp hheap0 p c hp hpl i (.vPtr x) hi rfl
            rcases htok.wf.noDangling.2 p c hp hpl i x hi with ⟨d, hd, hdl, hdr⟩
            exact ⟨d, by rw [Heap.get?_set_ne H (fun h => hxa h.symm)]; exact hd, hdl, hdr⟩
      · -- RcExact
        intro x c hx
        have hreg := countPtrList_regSet x rf dst (.vPtr a)
        rw [hdst0 x, Nat.add_zero] at hreg
        have hhref := countHeapRefs_set x H reusedCell hold
        have hold_refs : countCellRefs x oldC = 0 := by simp [countCellRefs, hdead]
        have hnew_refs : countCellRefs x reusedCell = 0 := by
          simp [countCellRefs, reusedCell, countPtrList_replicate_vNull]
        rw [hold_refs, hnew_refs, Nat.add_zero, Nat.add_zero] at hhref
        by_cases hax : a = x
        · subst hax
          rw [Heap.get?_set_same H halt] at hx; cases hx
          rw [countPtrVal_vPtr_same] at hreg
          constructor
          · intro _
            unfold totalRefs
            rw [hhref, hreg, hrf0, hheap0]
          · intro hfalse; simp at hfalse
        · rw [Heap.get?_set_ne H hax] at hx
          rw [countPtrVal_vPtr_ne hax, Nat.add_zero] at hreg
          have htot : totalRefs x (RegFile.set rf dst (.vPtr a)) (Heap.set H a reusedCell) =
              totalRefs x rf H := by
            unfold totalRefs; rw [hhref, hreg]
          rw [htot]
          exact htok.wf.rcExact x c hx
      · -- SizeConsistent
        intro x c hx hxl
        by_cases hax : a = x
        · subst hax
          rw [Heap.get?_set_same H halt] at hx; cases hx
          simp [hnw]
        · rw [Heap.get?_set_ne H hax] at hx
          exact htok.wf.sizeConsistent x c hx hxl
      · -- AcyclicHeap
        intro p c hp hpl i x hi d hd
        by_cases hap : a = p
        · subst hap
          rw [Heap.get?_set_same H halt] at hp; cases hp
          simp only at hi
          have hmem := List.mem_of_getElem? hi
          rw [List.mem_replicate] at hmem
          cases hmem.2
        · rw [Heap.get?_set_ne H hap] at hp
          have hxa : x ≠ a := fun h => by
            subst h
            exact (countHeapRefs_eq_zero_iff x H).mp hheap0 p c hp hpl i (.vPtr x) hi rfl
          rw [Heap.get?_set_ne H (fun h => hxa h.symm)] at hd
          exact htok.wf.acyclic p c hp hpl i x hi d hd
      · -- StolenMaskSound
        intro x c hx hxl i hi hbit
        by_cases hax : a = x
        · subst hax
          rw [Heap.get?_set_same H halt] at hx; cases hx
          simp [maskHasBit] at hbit
        · rw [Heap.get?_set_ne H hax] at hx
          exact htok.wf.stolenSound x c hx hxl i hi hbit
    · have hbeq : (tokNw == nwords) = false := beq_false_of_ne hsz
      simp only [hbeq, Bool.false_eq_true, ite_false]
      exact execAllocFreshBox_preserves_wellFormed htok.wf hnw hdst

/-- Zero-allocation theorem: consuming a matching `.tokCell a nwords` produces ZERO heap growth (`H'.length = H.length`) and reuses address `a`! -/
theorem execAllocReuse_zero_alloc_on_token (a nwords : Nat) (k : BoxKind) (dst : Reg)
    (rf : RegFile) (H : Heap) :
    let (rf', H') := execAllocReuse (.tokCell a nwords) nwords k dst rf H
    H'.length = H.length ∧ RegFile.get rf' dst = .vPtr a := by
  simp [execAllocReuse, Heap.length_set, RegFile.get_set_same]

/--
  Combined inline FIP reuse (`execInlineFipReuse`):
  Mirrors `emit_fip_hdr_and_paths` + `emit_fip_fast_body` in `ir_opt_fip_splice.zed`:
  combines `execTryReuse` and `execAllocReuse` into a single fused operation.
-/
def execInlineFipReuse (fuel : Nat) (baseReg : Reg) (nwords : Nat) (wantKind newKind : BoxKind)
    (dst : Reg) (rf : RegFile) (H : Heap) : RegFile × Heap × List Addr :=
  let (rf1, H1, tok, wl1) := execTryReuse fuel baseReg nwords wantKind rf H
  let (rf2, H2) := execAllocReuse tok nwords newKind dst rf1 H1
  (rf2, H2, wl1)

theorem execInlineFipReuse_preserves_wellFormed (fuel : Nat) {rf : RegFile} {H : Heap}
    (hwf : WellFormed rf H) {baseReg dst : Reg} {nwords : Nat} {wantKind newKind : BoxKind}
    (hfuel : fuel ≥ 1) (hnw : nwords ≥ 1)
    (hdst : dst ≠ baseReg → ∀ b, RegFile.get rf dst ≠ Val.vPtr b)
    (hdrain : (execInlineFipReuse fuel baseReg nwords wantKind newKind dst rf H).2.2 = []) :
    WellFormed (execInlineFipReuse fuel baseReg nwords wantKind newKind dst rf H).1
               (execInlineFipReuse fuel baseReg nwords wantKind newKind dst rf H).2.1 := by
  unfold execInlineFipReuse at hdrain ⊢
  have htok := execTryReuse_preserves_wellFormedTok fuel hwf hfuel hdrain
  have hdst1 : ∀ b, RegFile.get (execTryReuse fuel baseReg nwords wantKind rf H).1 dst ≠ Val.vPtr b := by
    intro b
    have hrf1 : (execTryReuse fuel baseReg nwords wantKind rf H).1 = RegFile.set rf baseReg .vNull := by
      unfold execTryReuse
      cases hget : RegFile.get rf baseReg <;> simp [execRcDrop, hget]
    rw [hrf1]
    by_cases hdb : dst = baseReg
    · subst hdb
      rw [RegFile.get_set_same]
      intro h; cases h
    · rw [RegFile.get_set_ne rf (fun h => hdb h.symm)]
      exact hdst hdb b
  exact execAllocReuse_preserves_wellFormed htok hnw hdst1

/-- When `base` has `rc == 1` and matching `(nwords, wantKind)`, `execInlineFipReuse` performs ZERO heap allocation! -/
theorem execInlineFipReuse_unique_zero_alloc (fuel : Nat) {rf : RegFile} {H : Heap}
    {baseReg dst : Reg} {a nwords : Nat} {c : HeapCell} {wantKind newKind : BoxKind}
    (hbase : RegFile.get rf baseReg = .vPtr a)
    (ha : H[a]? = some c) (hlive : c.live = true) (hrc1 : c.rc = 1)
    (hnw : c.nwords = nwords) (hk : c.kind = wantKind) :
    let res := execInlineFipReuse fuel baseReg nwords wantKind newKind dst rf H
    res.2.1.length = H.length ∧ RegFile.get res.1 dst = .vPtr a := by
  have hguard : fusedHeaderGuard c.rc (packMeta c.nwords c.kind) nwords wantKind = true :=
    (fusedHeaderGuard_iff c.rc c.nwords nwords c.kind wantKind).mpr ⟨hrc1, hnw, hk⟩
  simp only [execInlineFipReuse, execTryReuse, hbase, ha, hlive, hguard, Bool.and_self, ite_true,
    execAllocReuse, beq_self_eq_true, execRcDrop]
  exact ⟨by rw [Heap.length_set, dropWorklist_preserves_length], RegFile.get_set_same _ _ _⟩


/-! ### Field Store Ownership Transfer (`execStoreFieldMove`) -/

/-- Clears bit `slot` in a `Nat` bitmask without requiring signed/fixed-width complement. -/
def maskClearBit (mask slot : Nat) : Nat :=
  if mask.testBit slot then mask ^^^ (1 <<< slot) else mask

theorem maskHasBit_clearBit_same (mask slot : Nat) :
    maskHasBit (maskClearBit mask slot) slot = false := by
  unfold maskHasBit maskClearBit
  cases ht : mask.testBit slot with
  | false => simp [ht]
  | true =>
    simp only [ht, ite_true, Nat.testBit_xor, Nat.testBit_shiftLeft]
    simp

theorem maskHasBit_clearBit_ne (mask : Nat) {s1 s2 : Nat} (hne : s1 ≠ s2) :
    maskHasBit (maskClearBit mask s1) s2 = maskHasBit mask s2 := by
  unfold maskHasBit maskClearBit
  cases ht : mask.testBit s1 with
  | false => simp
  | true =>
    simp only [ite_true, Nat.testBit_xor, Nat.testBit_shiftLeft]
    by_cases hle : s1 ≤ s2
    · have hpos : s2 - s1 ≠ 0 := by omega
      have h1 : (1 : Nat).testBit (s2 - s1) = false := by
        cases htb : (1 : Nat).testBit (s2 - s1) with
        | false => rfl
        | true => exact absurd (Nat.testBit_one_eq_true_iff_self_eq_zero.mp htb) hpos
      simp [hle, h1]
    · simp [hle]

/--
  Moves an owned value from register `valReg` into empty (`.vNull`) field `slot` of box `boxReg`,
  clearing `valReg` to `.vNull` (Perceus linear ownership transfer into a freshly allocated or
  reused box cell).
-/
def execStoreFieldMove (boxReg : Reg) (slot : Nat) (valReg : Reg) (rf : RegFile) (H : Heap) :
    RegFile × Heap :=
  if boxReg == valReg then
    (rf, H)
  else
    match RegFile.get rf boxReg with
    | .vPtr a =>
      match H[a]? with
      | some c =>
        if c.live then
          match c.fields[slot]? with
          | some .vNull =>
            let v := RegFile.get rf valReg
            let okRank : Bool :=
              match v with
              | .vPtr b =>
                match H[b]? with
                | some d => d.rank < c.rank
                | none => false
              | _ => true
            if okRank then
              let newFields := List.set c.fields slot v
              let newCell : HeapCell :=
                { c with fields := newFields, stolenMask := maskClearBit c.stolenMask slot }
              (RegFile.set rf valReg .vNull, Heap.set H a newCell)
            else
              (rf, H)
          | _ => (rf, H)
        else (rf, H)
      | none => (rf, H)
    | _ => (rf, H)

theorem execStoreFieldMove_preserves_length (boxReg : Reg) (slot : Nat) (valReg : Reg)
    (rf : RegFile) (H : Heap) :
    (execStoreFieldMove boxReg slot valReg rf H).2.length = H.length := by
  unfold execStoreFieldMove
  split
  · rfl
  · cases RegFile.get rf boxReg with
    | vInt _ => rfl
    | vNull => rfl
    | vPtr a =>
      dsimp only
      cases H[a]? with
      | none => rfl
      | some c =>
        dsimp only
        split
        · cases c.fields[slot]? with
          | none => rfl
          | some fv =>
            cases fv with
            | vInt _ => rfl
            | vPtr _ => rfl
            | vNull =>
              dsimp only
              by_cases hok : (match RegFile.get rf valReg with
                | Val.vPtr b => match H[b]? with | some d => decide (d.rank < c.rank) | none => false
                | _ => true) = true
              · simp only [hok, ite_true]
                exact Heap.length_set H a _
              · simp only [hok]
                rfl
        · rfl

/-- `execStoreFieldMove` preserves full `WellFormed` (exact linear ownership transfer). -/
theorem execStoreFieldMove_preserves_wellFormed {rf : RegFile} {H : Heap} (hwf : WellFormed rf H)
    {boxReg valReg : Reg} {slot : Nat} :
    WellFormed (execStoreFieldMove boxReg slot valReg rf H).1
               (execStoreFieldMove boxReg slot valReg rf H).2 := by
  unfold execStoreFieldMove
  split
  · exact hwf
  · cases hbox : RegFile.get rf boxReg with
    | vInt _ => exact hwf
    | vNull => exact hwf
    | vPtr a =>
      dsimp only
      cases ha : H[a]? with
      | none => exact hwf
      | some c =>
        dsimp only
        by_cases hlive : c.live = true
        · simp only [hlive, ite_true]
          cases hslot : c.fields[slot]? with
          | none => exact hwf
          | some fv =>
            cases fv with
            | vInt _ => exact hwf
            | vPtr _ => exact hwf
            | vNull =>
              dsimp only
              by_cases hok : (match RegFile.get rf valReg with
                | .vPtr b => match H[b]? with | some d => decide (d.rank < c.rank) | none => false
                | _ => true) = true
              · simp only [hok, ite_true]
                let v := RegFile.get rf valReg
                have halt : a < H.length := (List.getElem?_eq_some_iff.mp ha).1
                have hslt : slot < c.fields.length := (List.getElem?_eq_some_iff.mp hslot).1
                let newFields := List.set c.fields slot v
                let newCell : HeapCell :=
                  { c with fields := newFields, live := true, stolenMask := maskClearBit c.stolenMask slot }
                have hbox_live : c.rc > 0 := by
                  have hbr : rf[boxReg]? = some (.vPtr a) := (regGet_eq_vPtr_iff rf boxReg a).mp hbox
                  rcases hwf.noDangling.1 boxReg a hbr with ⟨c', hc', _, hrc⟩
                  rw [ha] at hc'; cases hc'; exact hrc
                have hv_rank : ∀ b d, v = Val.vPtr b → H[b]? = some d → d.rank < c.rank := by
                  intro b d hvb hdb
                  dsimp only [v] at hvb
                  rw [hvb] at hok
                  simp only [hdb, decide_eq_true_eq] at hok
                  exact hok
                have hv_live : ∀ b, v = Val.vPtr b → ∃ d, H[b]? = some d ∧ d.live = true ∧ d.rc > 0 := by
                  intro b hvb
                  have hvr : rf[valReg]? = some (.vPtr b) := (regGet_eq_vPtr_iff rf valReg b).mp hvb
                  exact hwf.noDangling.1 valReg b hvr
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · -- NoDangling
                  constructor
                  · intro r x hr
                    rcases regSet_getElem?_cases rf valReg .vNull r (.vPtr x) hr with ⟨_, h⟩ | ⟨_, hrf | hnull⟩
                    · cases h
                    · rcases hwf.noDangling.1 r x hrf with ⟨d, hd, hdl, hdr⟩
                      by_cases hax : a = x
                      · subst hax
                        rw [ha] at hd; cases hd
                        exact ⟨newCell, Heap.get?_set_same H halt newCell, rfl, hbox_live⟩
                      · exact ⟨d, by rw [Heap.get?_set_ne H hax]; exact hd, hdl, hdr⟩
                    · cases hnull
                  · intro p cell hp hpl i x hi
                    by_cases hap : a = p
                    · subst hap
                      rw [Heap.get?_set_same H halt] at hp; cases hp
                      by_cases his : i = slot
                      · subst his
                        simp only [List.getElem?_set_self hslt] at hi
                        have hvx : v = Val.vPtr x := Option.some.inj hi
                        rcases hv_live x hvx with ⟨d, hd, hdl, hdr⟩
                        have hlt := hv_rank x d hvx hd
                        have hne : a ≠ x := by
                          intro heq; subst heq
                          rw [ha] at hd; cases hd; omega
                        exact ⟨d, by rw [Heap.get?_set_ne H hne]; exact hd, hdl, hdr⟩
                      · simp only [List.getElem?_set_ne (fun h => his h.symm)] at hi
                        rcases hwf.noDangling.2 a c ha hlive i x hi with ⟨d, hd, hdl, hdr⟩
                        have hne : a ≠ x := fun heq => by
                          subst heq; exact wellFormed_no_self_edge hwf ha hlive hi
                        exact ⟨d, by rw [Heap.get?_set_ne H hne]; exact hd, hdl, hdr⟩
                    · rw [Heap.get?_set_ne H hap] at hp
                      rcases hwf.noDangling.2 p cell hp hpl i x hi with ⟨d, hd, hdl, hdr⟩
                      by_cases hax : a = x
                      · subst hax
                        rw [ha] at hd; cases hd
                        exact ⟨newCell, Heap.get?_set_same H halt newCell, rfl, hbox_live⟩
                      · exact ⟨d, by rw [Heap.get?_set_ne H hax]; exact hd, hdl, hdr⟩
                · -- RcExact
                  intro x cell hx
                  have hreg := countPtrList_regSet x rf valReg .vNull
                  rw [countPtrVal_vNull, Nat.add_zero] at hreg
                  have hfset := countPtrList_set x c.fields v hslot
                  rw [countPtrVal_vNull, Nat.add_zero] at hfset
                  have hhref := countHeapRefs_set x H newCell ha
                  have hcell_old : countCellRefs x c = countPtrList x c.fields := by
                    simp [countCellRefs, hlive]
                  have hcell_new : countCellRefs x newCell = countPtrList x newFields := by
                    simp [countCellRefs, newCell]
                  rw [hcell_old, hcell_new] at hhref
                  have htot : totalRefs x (RegFile.set rf valReg .vNull) (Heap.set H a newCell) =
                      totalRefs x rf H := by
                    unfold totalRefs
                    dsimp only [newFields, v] at hhref hfset
                    omega
                  rw [htot]
                  by_cases hax : a = x
                  · subst hax
                    rw [Heap.get?_set_same H halt] at hx; cases hx
                    exact ⟨fun _ => (hwf.rcExact a c ha).1 hlive, fun h => by simp at h⟩
                  · rw [Heap.get?_set_ne H hax] at hx
                    exact hwf.rcExact x cell hx
                · -- SizeConsistent
                  intro x cell hx hxl
                  by_cases hax : a = x
                  · subst hax
                    rw [Heap.get?_set_same H halt] at hx; cases hx
                    have hsc := hwf.sizeConsistent a c ha hlive
                    simp [hsc]
                  · rw [Heap.get?_set_ne H hax] at hx
                    exact hwf.sizeConsistent x cell hx hxl
                · -- AcyclicHeap
                  intro p cell hp hpl i x hi d hd
                  have hd0 : ∃ d0, H[x]? = some d0 ∧ d0.rank = d.rank := by
                    by_cases hax : a = x
                    · subst hax
                      rw [Heap.get?_set_same H halt] at hd; cases hd
                      exact ⟨c, ha, rfl⟩
                    · rw [Heap.get?_set_ne H hax] at hd
                      exact ⟨d, hd, rfl⟩
                  rcases hd0 with ⟨d0, hd0', hdr⟩
                  by_cases hap : a = p
                  · subst hap
                    rw [Heap.get?_set_same H halt] at hp; cases hp
                    by_cases his : i = slot
                    · subst his
                      simp only [List.getElem?_set_self hslt] at hi
                      have hvx : v = Val.vPtr x := Option.some.inj hi
                      have := hv_rank x d0 hvx hd0'
                      dsimp only
                      omega
                    · simp only [List.getElem?_set_ne (fun h => his h.symm)] at hi
                      have := hwf.acyclic a c ha hlive i x hi d0 hd0'
                      dsimp only
                      omega
                  · rw [Heap.get?_set_ne H hap] at hp
                    have := hwf.acyclic p cell hp hpl i x hi d0 hd0'
                    omega
                · -- StolenMaskSound
                  intro x cell hx hxl i hi hbit
                  by_cases hax : a = x
                  · subst hax
                    rw [Heap.get?_set_same H halt] at hx; cases hx
                    by_cases his : i = slot
                    · subst his
                      simp only at hbit
                      rw [maskHasBit_clearBit_same] at hbit
                      cases hbit
                    · simp only at hbit
                      rw [maskHasBit_clearBit_ne c.stolenMask (fun h => his h.symm)] at hbit
                      have hold := hwf.stolenSound a c ha hlive i hi hbit
                      simp only [List.getElem?_set_ne (fun h => his h.symm)]
                      exact hold
                  · rw [Heap.get?_set_ne H hax] at hx
                    exact hwf.stolenSound x cell hx hxl i hi hbit
              · simp only [hok]
                exact hwf
        · simp only [hlive]
          exact hwf

/-! ============================================================================
    Part 3: Multi-Branch CFG IR, Dominance, Mutual Exclusion & Exit-Avoidance
    ============================================================================ -/

/-- CFG instructions covering unoptimized RC ops, field stealing, and cross-branch FIP reuse. -/
inductive CfgInstr where
  | iNop
  | iLoadDup     (baseReg : Reg) (slot : Nat) (dstReg : Reg)
  | iFieldSteal  (baseReg : Reg) (slot : Nat) (dstReg : Reg)
  | iRcDrop      (r : Reg)
  | iTryReuse    (baseReg : Reg) (wantNwords : Nat) (wantKind : BoxKind)
  | iAllocBox    (nwords : Nat) (k : BoxKind) (dstReg : Reg)
  | iAllocReuse  (nwords : Nat) (k : BoxKind) (dstReg : Reg)
  | iStoreMove   (boxReg : Reg) (slot : Nat) (valReg : Reg)
  deriving DecidableEq, Repr

/-- Basic block terminator. -/
inductive CfgTerm where
  | tJmp  (target : BlockId)
  | tBrIf (cond : Bool) (thenBlk : BlockId) (elseBlk : BlockId)
  | tRet  (retReg : Reg)
  deriving DecidableEq, Repr

/-- Basic block consisting of a linear instruction sequence and a terminator. -/
structure CfgBlock where
  instrs : List CfgInstr
  term   : CfgTerm
  deriving DecidableEq, Repr

/-- Multi-branch CFG function with `@cryptosafe` gate flag. -/
structure CfgFunc where
  blocks     : List CfgBlock
  cryptosafe : Bool
  deriving DecidableEq, Repr

/-- Direct CFG successor blocks of block `b`. -/
def CfgFunc.succs (f : CfgFunc) (b : BlockId) : List BlockId :=
  match f.blocks[b]? with
  | none => []
  | some blk =>
    match blk.term with
    | .tJmp t => [t]
    | .tBrIf _ t e => [t, e]
    | .tRet _ => []

/-- Predicate: block `b` is an exit (`tRet`) block. -/
def CfgFunc.isExit (f : CfgFunc) (b : BlockId) : Bool :=
  match f.blocks[b]? with
  | some blk => match blk.term with | .tRet _ => true | _ => false
  | none => false

/-- Valid CFG path from `src` to `dst` in `f` avoiding all blocks in `blocked`. -/
inductive CfgPathAvoid (f : CfgFunc) (blocked : List BlockId) : BlockId → BlockId → Prop where
  | refl (b : BlockId) (hnb : b ∉ blocked) : CfgPathAvoid f blocked b b
  | step {u v w : BlockId} (hnb : u ∉ blocked) (hedge : v ∈ f.succs u)
      (hrest : CfgPathAvoid f blocked v w) : CfgPathAvoid f blocked u w

/-- Strict dominance: every path from entry `0` to `b` passes through `domBlk` (no path avoiding `domBlk`). -/
def Dominates (f : CfgFunc) (domBlk b : BlockId) : Prop :=
  ¬ CfgPathAvoid f [domBlk] 0 b

/-- Mutual exclusion (`drop_compat` in `ir_opt_fip_reuse.zed`): `a1` and `a2` cannot reach each other without re-passing `dropBlk`. -/
def MutuallyExclusive (f : CfgFunc) (dropBlk a1 a2 : BlockId) : Prop :=
  a1 ≠ a2 ∧
  ¬ CfgPathAvoid f [dropBlk] a1 a2 ∧
  ¬ CfgPathAvoid f [dropBlk] a2 a1

/-- No loop backedge (`!can_reach(f, ab, ab, db)`): once `ab` executes, it cannot re-reach `ab` without re-passing `dropBlk`. -/
def NoAllocBackedge (f : CfgFunc) (dropBlk ab : BlockId) : Prop :=
  ∀ s, s ∈ f.succs ab → ¬ CfgPathAvoid f [dropBlk] s ab

/-- Post-dominance / exit-avoidance (`!fs_can_reach_exit_avoid(f, db, allocBlks)`): every path from `dropBlk` to an exit passes through one of `allocBlks`. -/
def PostDomExitAvoid (f : CfgFunc) (dropBlk : BlockId) (allocBlks : List BlockId) : Prop :=
  ∀ exitBlk, f.isExit exitBlk = true → ¬ CfgPathAvoid f allocBlks dropBlk exitBlk

/-- Static fail-closed cross-branch FIP reuse contract mirroring `optimize_fip_reuse_fn`. -/
structure CrossBranchFipContract (f : CfgFunc) (dropBlk thenAllocBlk elseAllocBlk : BlockId)
    (dropWords allocWords : Nat) : Prop where
  notCryptosafe   : f.cryptosafe = false
  sameSize        : dropWords = allocWords ∧ allocWords ≥ 1
  domThen         : Dominates f dropBlk thenAllocBlk
  domElse         : Dominates f dropBlk elseAllocBlk
  mutExcl         : MutuallyExclusive f dropBlk thenAllocBlk elseAllocBlk
  noLoopThen      : NoAllocBackedge f dropBlk thenAllocBlk
  noLoopElse      : NoAllocBackedge f dropBlk elseAllocBlk
  exitAvoid       : PostDomExitAvoid f dropBlk [thenAllocBlk, elseAllocBlk]

/-! ### Dynamic Execution State & Operational Semantics for Multi-Branch CFG -/

/-- Dynamic CFG execution state `(rf, H, tok, pendingDropWl)`. -/
structure ExecState where
  rf  : RegFile
  H   : Heap
  tok : ReuseToken
  wl  : List Addr
  deriving DecidableEq, Repr

/-- Single instruction execution step. -/
def stepInstr (dropFuel : Nat) (ins : CfgInstr) (st : ExecState) : ExecState :=
  match ins with
  | .iNop => st
  | .iLoadDup baseReg slot dstReg =>
    match RegFile.get st.rf baseReg with
    | .vPtr a =>
      match st.H[a]? with
      | some c =>
        if c.live then
          match c.fields[slot]? with
          | some v =>
            let (rf', H') := execRcDupVal v dstReg st.rf st.H
            { st with rf := rf', H := H' }
          | none => st
        else st
      | none => st
    | _ => st
  | .iFieldSteal baseReg slot dstReg =>
    let (rf', H') := execFieldSteal baseReg slot dstReg st.rf st.H
    { st with rf := rf', H := H' }
  | .iRcDrop r =>
    let (rf', H', wl') := execRcDrop dropFuel r st.rf st.H
    { st with rf := rf', H := H', wl := wl' ++ st.wl }
  | .iTryReuse baseReg nw k =>
    let (rf', H', tok', wl') := execTryReuse dropFuel baseReg nw k st.rf st.H
    { rf := rf', H := H', tok := tok', wl := wl' ++ st.wl }
  | .iAllocBox nw k dstReg =>
    let (rf', H') := execAllocFreshBox nw k dstReg st.rf st.H
    { st with rf := rf', H := H' }
  | .iAllocReuse nw k dstReg =>
    let (rf', H') := execAllocReuse st.tok nw k dstReg st.rf st.H
    { st with rf := rf', H := H', tok := .tokNull }
  | .iStoreMove boxReg slot valReg =>
    let (rf', H') := execStoreFieldMove boxReg slot valReg st.rf st.H
    { st with rf := rf', H := H' }

/-- Executes a list of instructions sequentially. -/
def execInstrs (dropFuel : Nat) : List CfgInstr → ExecState → ExecState
  | [], st => st
  | i :: is, st => execInstrs dropFuel is (stepInstr dropFuel i st)

/-- Executes a CFG function starting at block `curBlk` with block-step budget `blkFuel`. -/
def execCfg (dropFuel : Nat) : Nat → CfgFunc → BlockId → ExecState → Option (Val × ExecState)
  | 0, _, _, _ => none
  | blkFuel + 1, f, curBlk, st =>
    match f.blocks[curBlk]? with
    | none => none
    | some blk =>
      let st1 := execInstrs dropFuel blk.instrs st
      match blk.term with
      | .tJmp tgt => execCfg dropFuel blkFuel f tgt st1
      | .tBrIf cond tBlk eBlk =>
        execCfg dropFuel blkFuel f (if cond then tBlk else eBlk) st1
      | .tRet r => some (RegFile.get st1.rf r, st1)

/-! ============================================================================
    Part 4: Cross-Branch Dead-Drop to Same-Size Allocation FIP Reuse &
            Field Stealing Soundness, Equivalence, Zero-Alloc & Progress
    ============================================================================ -/

/--
  Canonical Cross-Branch Diamond Program Specification:
    - Block 0 (entry / dominating block):
        Steals field `stealSlot` of container `baseReg` into `stolenDstReg` (zero `s1_rc_dup` on `rc == 1`),
        drops/reclaims `baseReg` via `iTryReuse baseReg nw wantKind`,
        and branches via `tBrIf cond 1 2`.
    - Block 1 (`then` branch):
        Reuses token via `iAllocReuse nw thenKind outReg`, moves `stolenDstReg` into slot `thenSlot`,
        jumps to Block 3 (join).
    - Block 2 (`else` branch):
        Reuses token via `iAllocReuse nw elseKind outReg`, moves `stolenDstReg` into slot `elseSlot`,
        jumps to Block 3 (join).
    - Block 3 (join / exit):
        Returns `outReg`.
-/
structure CrossBranchDiamondSpec where
  baseReg      : Reg
  stolenDstReg : Reg
  outReg       : Reg
  stealSlot    : Nat
  thenSlot     : Nat
  elseSlot     : Nat
  nwords       : Nat
  wantKind     : BoxKind
  thenKind     : BoxKind
  elseKind     : BoxKind
  cond         : Bool
  cryptosafe   : Bool
  deriving DecidableEq, Repr

/-- Builds the unoptimized reference CFG (`iLoadDup` + `iRcDrop` + fresh `iAllocBox` in both branches). -/
def buildUnoptCrossBranchCfg (spec : CrossBranchDiamondSpec) : CfgFunc :=
  { blocks :=
      [ { instrs := [ .iLoadDup spec.baseReg spec.stealSlot spec.stolenDstReg
                    , .iRcDrop spec.baseReg ]
        , term := .tBrIf spec.cond 1 2 }
      , { instrs := [ .iAllocBox spec.nwords spec.thenKind spec.outReg
                    , .iStoreMove spec.outReg spec.thenSlot spec.stolenDstReg ]
        , term := .tJmp 3 }
      , { instrs := [ .iAllocBox spec.nwords spec.elseKind spec.outReg
                    , .iStoreMove spec.outReg spec.elseSlot spec.stolenDstReg ]
        , term := .tJmp 3 }
      , { instrs := []
        , term := .tRet spec.outReg } ]
  , cryptosafe := spec.cryptosafe }

/-- Builds the optimized cross-branch steal + FIP reuse CFG (`iFieldSteal` + `iTryReuse` + `iAllocReuse`). -/
def buildOptCrossBranchCfg (spec : CrossBranchDiamondSpec) : CfgFunc :=
  if spec.cryptosafe then
    buildUnoptCrossBranchCfg spec
  else
    { blocks :=
        [ { instrs := [ .iFieldSteal spec.baseReg spec.stealSlot spec.stolenDstReg
                      , .iTryReuse spec.baseReg spec.nwords spec.wantKind ]
          , term := .tBrIf spec.cond 1 2 }
        , { instrs := [ .iAllocReuse spec.nwords spec.thenKind spec.outReg
                      , .iStoreMove spec.outReg spec.thenSlot spec.stolenDstReg ]
          , term := .tJmp 3 }
        , { instrs := [ .iAllocReuse spec.nwords spec.elseKind spec.outReg
                      , .iStoreMove spec.outReg spec.elseSlot spec.stolenDstReg ]
          , term := .tJmp 3 }
        , { instrs := []
          , term := .tRet spec.outReg } ]
    , cryptosafe := false }

/-- Cryptosafe Isolation Theorem: when `cryptosafe = true`, the pass is the exact identity. -/
theorem crossBranch_cryptosafe_noop (spec : CrossBranchDiamondSpec) (hcs : spec.cryptosafe = true) :
    buildOptCrossBranchCfg spec = buildUnoptCrossBranchCfg spec := by
  simp [buildOptCrossBranchCfg, hcs]

/-- Static CFG Contract Satisfaction Theorem: the diamond CFG satisfies every structural gate (`Dominates`, `MutuallyExclusive`, `NoAllocBackedge`, `PostDomExitAvoid`). -/
theorem crossBranch_diamond_satisfies_contract (spec : CrossBranchDiamondSpec)
    (hcs : spec.cryptosafe = false) (hnw : spec.nwords ≥ 1) :
    CrossBranchFipContract (buildOptCrossBranchCfg spec) 0 1 2 spec.nwords spec.nwords := by
  have hcfg : buildOptCrossBranchCfg spec =
      { blocks :=
          [ { instrs := [ .iFieldSteal spec.baseReg spec.stealSlot spec.stolenDstReg
                        , .iTryReuse spec.baseReg spec.nwords spec.wantKind ]
            , term := .tBrIf spec.cond 1 2 }
          , { instrs := [ .iAllocReuse spec.nwords spec.thenKind spec.outReg
                        , .iStoreMove spec.outReg spec.thenSlot spec.stolenDstReg ]
            , term := .tJmp 3 }
          , { instrs := [ .iAllocReuse spec.nwords spec.elseKind spec.outReg
                        , .iStoreMove spec.outReg spec.elseSlot spec.stolenDstReg ]
            , term := .tJmp 3 }
          , { instrs := []
            , term := .tRet spec.outReg } ]
      , cryptosafe := false } := by
    simp [buildOptCrossBranchCfg, hcs]
  refine ⟨by rw [hcfg], ⟨rfl, hnw⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Dominates 0 1
    intro hp
    cases hp with
    | step hnb _ _ => exact hnb List.mem_cons_self
  · -- Dominates 0 2
    intro hp
    cases hp with
    | step hnb _ _ => exact hnb List.mem_cons_self
  · -- MutuallyExclusive 0 1 2
    refine ⟨by decide, ?_, ?_⟩
    · intro hp
      cases hp with
      | step _ hedge hrest =>
        rw [hcfg] at hedge
        simp [CfgFunc.succs] at hedge
        subst hedge
        cases hrest with
        | step _ hedge2 _ =>
          rw [hcfg] at hedge2
          simp [CfgFunc.succs] at hedge2
    · intro hp
      cases hp with
      | step _ hedge hrest =>
        rw [hcfg] at hedge
        simp [CfgFunc.succs] at hedge
        subst hedge
        cases hrest with
        | step _ hedge2 _ =>
          rw [hcfg] at hedge2
          simp [CfgFunc.succs] at hedge2
  · -- NoAllocBackedge 0 1
    intro s hs hp
    rw [hcfg] at hs
    simp [CfgFunc.succs] at hs
    subst hs
    cases hp with
    | step _ hedge _ =>
      rw [hcfg] at hedge
      simp [CfgFunc.succs] at hedge
  · -- NoAllocBackedge 0 2
    intro s hs hp
    rw [hcfg] at hs
    simp [CfgFunc.succs] at hs
    subst hs
    cases hp with
    | step _ hedge _ =>
      rw [hcfg] at hedge
      simp [CfgFunc.succs] at hedge
  · -- PostDomExitAvoid 0 [1, 2]
    intro exitBlk hexit hp
    rw [hcfg] at hexit
    have hex3 : exitBlk = 3 := by
      cases exitBlk with
      | zero => simp [CfgFunc.isExit] at hexit
      | succ n =>
        cases n with
        | zero => simp [CfgFunc.isExit] at hexit
        | succ m =>
          cases m with
          | zero => simp [CfgFunc.isExit] at hexit
          | succ k =>
            cases k with
            | zero => rfl
            | succ _ => simp [CfgFunc.isExit] at hexit
    subst hex3
    cases hp with
    | step _ hedge hrest =>
      rw [hcfg] at hedge
      simp [CfgFunc.succs] at hedge
      rcases hedge with rfl | rfl
      · cases hrest with
        | step hnb _ _ => exact hnb (by simp)
      · cases hrest with
        | step hnb _ _ => exact hnb (by simp)

/--
  Master Cross-Branch Soundness & Progress Theorem:
  Executing the optimized cross-branch field-stealing + FIP reuse CFG from ANY well-formed
  initial state `(rf, H)` (whether `base` is unique `rc == 1`, shared `rc > 1`, or even
  size-mismatched, and for EITHER branch `spec.cond = true` or `spec.cond = false`):
    1. Progresses cleanly to completion (`execCfg = some (retVal, finSt)`),
    2. Consumes the detached reuse token cleanly (`finSt.tok = .tokNull`),
    3. Preserves full `WellFormed finSt.rf finSt.H` (hence **zero use-after-free** `NoDangling`,
       **exact refcount conservation** `RcExact`, `SizeConsistent`, `AcyclicHeap`, `StolenMaskSound`).
-/
theorem crossBranch_fip_steal_sound_and_progress
    (spec : CrossBranchDiamondSpec) (dropFuel blkFuel : Nat)
    {rf : RegFile} {H : Heap} (hwf : WellFormed rf H)
    (hcs : spec.cryptosafe = false)
    (hbf : blkFuel ≥ 3)
    (hdf : dropFuel ≥ 1)
    (hnw : spec.nwords ≥ 1)
    (hdisj_stolen : ∀ b, RegFile.get rf spec.stolenDstReg ≠ Val.vPtr b)
    (hdisj_out : spec.outReg ≠ spec.baseReg → spec.outReg ≠ spec.stolenDstReg →
      ∀ b, RegFile.get rf spec.outReg ≠ Val.vPtr b)
    (hne_out_stolen : spec.outReg ≠ spec.stolenDstReg)
    (hdrain :
      let (rf1, H1) := execFieldSteal spec.baseReg spec.stealSlot spec.stolenDstReg rf H
      (execTryReuse dropFuel spec.baseReg spec.nwords spec.wantKind rf1 H1).2.2.2 = []) :
    ∃ (retVal : Val) (finSt : ExecState),
      execCfg dropFuel blkFuel (buildOptCrossBranchCfg spec) 0 ⟨rf, H, .tokNull, []⟩ =
        some (retVal, finSt) ∧
      finSt.tok = .tokNull ∧
      finSt.wl = [] ∧
      WellFormed finSt.rf finSt.H := by
  obtain ⟨k, rfl⟩ : ∃ k, blkFuel = k + 3 := ⟨blkFuel - 3, by omega⟩
  have hwf1 : WellFormed (execFieldSteal spec.baseReg spec.stealSlot spec.stolenDstReg rf H).1
                         (execFieldSteal spec.baseReg spec.stealSlot spec.stolenDstReg rf H).2 :=
    execFieldSteal_preserves_wellFormed hwf hdisj_stolen
  let rf1 := (execFieldSteal spec.baseReg spec.stealSlot spec.stolenDstReg rf H).1
  let H1 := (execFieldSteal spec.baseReg spec.stealSlot spec.stolenDstReg rf H).2
  have htok : WellFormedTok (execTryReuse dropFuel spec.baseReg spec.nwords spec.wantKind rf1 H1).1
                            (execTryReuse dropFuel spec.baseReg spec.nwords spec.wantKind rf1 H1).2.1
                            (execTryReuse dropFuel spec.baseReg spec.nwords spec.wantKind rf1 H1).2.2.1 :=
    execTryReuse_preserves_wellFormedTok dropFuel hwf1 hdf hdrain
  let rf2 := (execTryReuse dropFuel spec.baseReg spec.nwords spec.wantKind rf1 H1).1
  let H2 := (execTryReuse dropFuel spec.baseReg spec.nwords spec.wantKind rf1 H1).2.1
  let tok2 := (execTryReuse dropFuel spec.baseReg spec.nwords spec.wantKind rf1 H1).2.2.1
  have hrf2_eq : rf2 = RegFile.set rf1 spec.baseReg .vNull := by
    dsimp only [rf2]
    unfold execTryReuse
    cases hget : RegFile.get rf1 spec.baseReg <;> simp [execRcDrop, hget]
  have hrf1_out : spec.outReg ≠ spec.baseReg → ∀ b, RegFile.get rf1 spec.outReg ≠ Val.vPtr b := by
    intro hne_ob b
    have hrf1_val : RegFile.get rf1 spec.outReg = RegFile.get rf spec.outReg := by
      dsimp only [rf1]
      unfold execFieldSteal
      cases RegFile.get rf spec.baseReg with
      | vInt _ => rfl
      | vNull => rfl
      | vPtr a =>
        dsimp only
        cases H[a]? with
        | none => rfl
        | some c =>
          dsimp only
          split
          · cases c.fields[spec.stealSlot]? with
            | none => rfl
            | some v =>
              dsimp only
              split
              · exact RegFile.get_set_ne rf (fun h => hne_out_stolen h.symm) v
              · unfold execRcDupVal
                cases v <;> exact RegFile.get_set_ne rf (fun h => hne_out_stolen h.symm) _
          · rfl
    rw [hrf1_val]
    exact hdisj_out hne_ob hne_out_stolen b
  have hout_free : ∀ b, RegFile.get rf2 spec.outReg ≠ Val.vPtr b := by
    intro b
    rw [hrf2_eq]
    by_cases hob : spec.outReg = spec.baseReg
    · rw [hob, RegFile.get_set_same]
      intro h; cases h
    · rw [RegFile.get_set_ne rf1 (fun h => hob h.symm)]
      exact hrf1_out hob b
  cases hcond : spec.cond with
  | true =>
    have hwf3 := execAllocReuse_preserves_wellFormed htok hnw hout_free (k := spec.thenKind)
    have hwf4 := execStoreFieldMove_preserves_wellFormed hwf3
      (boxReg := spec.outReg) (slot := spec.thenSlot) (valReg := spec.stolenDstReg)
    let res3 := execAllocReuse tok2 spec.nwords spec.thenKind spec.outReg rf2 H2
    let res4 := execStoreFieldMove spec.outReg spec.thenSlot spec.stolenDstReg res3.1 res3.2
    refine ⟨RegFile.get res4.1 spec.outReg, ⟨res4.1, res4.2, .tokNull, []⟩, ?_, rfl, rfl, hwf4⟩
    simp [buildOptCrossBranchCfg, hcs, hcond, execCfg, execInstrs, stepInstr,
      rf1, H1, rf2, H2, tok2, res3, res4, hdrain]
  | false =>
    have hwf3 := execAllocReuse_preserves_wellFormed htok hnw hout_free (k := spec.elseKind)
    have hwf4 := execStoreFieldMove_preserves_wellFormed hwf3
      (boxReg := spec.outReg) (slot := spec.elseSlot) (valReg := spec.stolenDstReg)
    let res3 := execAllocReuse tok2 spec.nwords spec.elseKind spec.outReg rf2 H2
    let res4 := execStoreFieldMove spec.outReg spec.elseSlot spec.stolenDstReg res3.1 res3.2
    refine ⟨RegFile.get res4.1 spec.outReg, ⟨res4.1, res4.2, .tokNull, []⟩, ?_, rfl, rfl, hwf4⟩
    simp [buildOptCrossBranchCfg, hcs, hcond, execCfg, execInstrs, stepInstr,
      rf1, H1, rf2, H2, tok2, res3, res4, hdrain]

/--
  Cross-Branch Zero-Allocation Theorem under `rc == 1`:
  When the input box `baseReg` has `rc == 1` and matching `(nwords, wantKind)`, executing
  the optimized cross-branch diamond CFG achieves **ZERO net heap growth** (`finSt.H.length = H.length`)
  on BOTH the `then` (`cond = true`) and `else` (`cond = false`) branches, reusing the exact
  original address `a`!
-/
theorem crossBranch_fip_steal_zero_alloc_on_unique
    (spec : CrossBranchDiamondSpec) (dropFuel blkFuel : Nat)
    {rf : RegFile} {H : Heap}
    {a : Addr} {c : HeapCell} {v : Val}
    (hcs : spec.cryptosafe = false)
    (hbf : blkFuel ≥ 3)
    (hne_base_stolen : spec.baseReg ≠ spec.stolenDstReg)
    (hbase : RegFile.get rf spec.baseReg = .vPtr a)
    (ha : H[a]? = some c) (hlive : c.live = true) (hrc1 : c.rc = 1)
    (hnw : c.nwords = spec.nwords) (hk : c.kind = spec.wantKind)
    (hslot : c.fields[spec.stealSlot]? = some v) :
    ∃ (retVal : Val) (finSt : ExecState),
      execCfg dropFuel blkFuel (buildOptCrossBranchCfg spec) 0 ⟨rf, H, .tokNull, []⟩ =
        some (retVal, finSt) ∧
      finSt.H.length = H.length := by
  obtain ⟨k, rfl⟩ : ∃ k, blkFuel = k + 3 := ⟨blkFuel - 3, by omega⟩
  have halt : a < H.length := (List.getElem?_eq_some_iff.mp ha).1
  have hbeq1 : (c.rc == 1) = true := beq_iff_eq.mpr hrc1
  let newFields := List.set c.fields spec.stealSlot Val.vNull
  let newCell : HeapCell :=
    { c with fields := newFields, live := true, stolenMask := maskSetBit c.stolenMask spec.stealSlot }
  have hsteal : execFieldSteal spec.baseReg spec.stealSlot spec.stolenDstReg rf H =
      (RegFile.set rf spec.stolenDstReg v, Heap.set H a newCell) := by
    simp [execFieldSteal, hbase, ha, hlive, hslot, hbeq1, newCell, newFields]
  have hbase1 : RegFile.get (RegFile.set rf spec.stolenDstReg v) spec.baseReg = .vPtr a := by
    rw [RegFile.get_set_ne rf (fun h => hne_base_stolen h.symm), hbase]
  have hguard : fusedHeaderGuard newCell.rc (packMeta newCell.nwords newCell.kind) spec.nwords spec.wantKind = true :=
    (fusedHeaderGuard_iff newCell.rc newCell.nwords spec.nwords newCell.kind spec.wantKind).mpr ⟨hrc1, hnw, hk⟩
  have htry_tok : (execTryReuse dropFuel spec.baseReg spec.nwords spec.wantKind
      (RegFile.set rf spec.stolenDstReg v) (Heap.set H a newCell)).2.2.1 =
      .tokCell a spec.nwords := by
    simp [execTryReuse, hbase1, Heap.get?_set_same H halt newCell, newCell, hguard]
  have htry_len : (execTryReuse dropFuel spec.baseReg spec.nwords spec.wantKind
      (RegFile.set rf spec.stolenDstReg v) (Heap.set H a newCell)).2.1.length = H.length := by
    simp [execTryReuse, hbase1, execRcDrop, dropWorklist_preserves_length, Heap.length_set]
  let tryRes := execTryReuse dropFuel spec.baseReg spec.nwords spec.wantKind
      (RegFile.set rf spec.stolenDstReg v) (Heap.set H a newCell)
  cases hcond : spec.cond with
  | true =>
    let allocRes := execAllocReuse tryRes.2.2.1 spec.nwords spec.thenKind spec.outReg tryRes.1 tryRes.2.1
    let storeRes := execStoreFieldMove spec.outReg spec.thenSlot spec.stolenDstReg allocRes.1 allocRes.2
    refine ⟨RegFile.get storeRes.1 spec.outReg, ⟨storeRes.1, storeRes.2, .tokNull, tryRes.2.2.2⟩, ?_, ?_⟩
    · simp [buildOptCrossBranchCfg, hcs, hcond, execCfg, execInstrs, stepInstr,
        hsteal, tryRes, allocRes, storeRes]
    · dsimp only [storeRes, allocRes]
      rw [execStoreFieldMove_preserves_length, htry_tok]
      simp [execAllocReuse, Heap.length_set]
      exact htry_len
  | false =>
    let allocRes := execAllocReuse tryRes.2.2.1 spec.nwords spec.elseKind spec.outReg tryRes.1 tryRes.2.1
    let storeRes := execStoreFieldMove spec.outReg spec.elseSlot spec.stolenDstReg allocRes.1 allocRes.2
    refine ⟨RegFile.get storeRes.1 spec.outReg, ⟨storeRes.1, storeRes.2, .tokNull, tryRes.2.2.2⟩, ?_, ?_⟩
    · simp [buildOptCrossBranchCfg, hcs, hcond, execCfg, execInstrs, stepInstr,
        hsteal, tryRes, allocRes, storeRes]
    · dsimp only [storeRes, allocRes]
      rw [execStoreFieldMove_preserves_length, htry_tok]
      simp [execAllocReuse, Heap.length_set]
      exact htry_len

/--
  Zero-Use-After-Free & Exact Refcount Conservation Corollary:
  For any valid execution of the cross-branch diamond CFG, `NoDangling` and `RcExact` hold
  at the exit state on every branch.
-/
theorem crossBranch_fip_steal_zero_uaf_and_rc_exact
    (spec : CrossBranchDiamondSpec) (dropFuel blkFuel : Nat)
    {rf : RegFile} {H : Heap} (hwf : WellFormed rf H)
    (hcs : spec.cryptosafe = false) (hbf : blkFuel ≥ 3) (hdf : dropFuel ≥ 1) (hnw : spec.nwords ≥ 1)
    (hdisj_stolen : ∀ b, RegFile.get rf spec.stolenDstReg ≠ Val.vPtr b)
    (hdisj_out : spec.outReg ≠ spec.baseReg → spec.outReg ≠ spec.stolenDstReg →
      ∀ b, RegFile.get rf spec.outReg ≠ Val.vPtr b)
    (hne_out_stolen : spec.outReg ≠ spec.stolenDstReg)
    (hdrain :
      let (rf1, H1) := execFieldSteal spec.baseReg spec.stealSlot spec.stolenDstReg rf H
      (execTryReuse dropFuel spec.baseReg spec.nwords spec.wantKind rf1 H1).2.2.2 = []) :
    ∃ (retVal : Val) (finSt : ExecState),
      execCfg dropFuel blkFuel (buildOptCrossBranchCfg spec) 0 ⟨rf, H, .tokNull, []⟩ =
        some (retVal, finSt) ∧
      NoDangling finSt.rf finSt.H ∧
      RcExact finSt.rf finSt.H := by
  rcases crossBranch_fip_steal_sound_and_progress spec dropFuel blkFuel hwf hcs hbf hdf hnw
      hdisj_stolen hdisj_out hne_out_stolen hdrain with ⟨rv, st, hexec, _, _, hwf'⟩
  exact ⟨rv, st, hexec, hwf'.noDangling, hwf'.rcExact⟩

/-! ============================================================================
    Part 5: Negative-Control Counterexample Theorems (`¬ ...`)
    Proving Strict Necessity of Every Guard & Side-Condition
    ============================================================================ -/

/--
  Negative Control 1 (Missing `rc == 1` guard on field stealing):
  If we steal (null out `fields[0]`) on a SHARED box (`rc = 2`) owned by both `r0` and `r1`,
  the live alias `r1` observes `.vNull` instead of the original child value `.vInt 42`!
-/
def unguardedStealNoRcCheck (baseReg : Reg) (slot : Nat) (dstReg : Reg) (rf : RegFile) (H : Heap) :
    RegFile × Heap :=
  match RegFile.get rf baseReg with
  | .vPtr a =>
    match H[a]? with
    | some c =>
      match c.fields[slot]? with
      | some v =>
        let newCell : HeapCell :=
          { c with fields := List.set c.fields slot .vNull, stolenMask := maskSetBit c.stolenMask slot }
        (RegFile.set rf dstReg v, Heap.set H a newCell)
      | none => (rf, H)
    | none => (rf, H)
  | _ => (rf, H)

theorem neg_ctrl_1_steal_without_rc1_corrupts_shared_alias :
    ¬ (∀ (rf : RegFile) (H : Heap),
        WellFormed rf H →
        RegFile.get rf 0 = .vPtr 0 →
        RegFile.get rf 1 = .vPtr 0 →
        (∃ c, H[0]? = some c ∧ c.fields[0]? = some (.vInt 42)) →
        let (_, H') := unguardedStealNoRcCheck 0 0 2 rf H
        ∃ c', H'[0]? = some c' ∧ c'.fields[0]? = some (.vInt 42)) := by
  intro hall
  let c0 : HeapCell :=
    { rc := 2, nwords := 1, kind := .kindBox, fields := [.vInt 42], live := true, rank := 1, stolenMask := 0 }
  let rf0 : RegFile := [.vPtr 0, .vPtr 0, .vNull]
  let H0 : Heap := [c0]
  have hwf0 : WellFormed rf0 H0 := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro r a hr
      cases r with
      | zero => simp [rf0] at hr; subst hr; exact ⟨c0, rfl, rfl, by decide⟩
      | succ r' =>
        cases r' with
        | zero => simp [rf0] at hr; subst hr; exact ⟨c0, rfl, rfl, by decide⟩
        | succ r'' =>
          cases r'' with
          | zero => simp [rf0] at hr
          | succ _ => simp [rf0] at hr
    · intro p c hp _ i a hi
      cases p with
      | zero =>
        simp [H0] at hp; subst hp
        cases i with
        | zero => simp [c0] at hi
        | succ _ => simp [c0] at hi
      | succ _ => simp [H0] at hp
    · intro a c ha
      cases a with
      | zero =>
        simp [H0] at ha; subst ha
        exact ⟨fun _ => by decide, fun h => by simp [c0] at h⟩
      | succ _ => simp [H0] at ha
    · intro a c ha _
      cases a with
      | zero => simp [H0] at ha; subst ha; decide
      | succ _ => simp [H0] at ha
    · intro p c hp _ i a hi _ _
      cases p with
      | zero =>
        simp [H0] at hp; subst hp
        cases i with
        | zero => simp [c0] at hi
        | succ _ => simp [c0] at hi
      | succ _ => simp [H0] at hp
    · intro a c ha _ i _ hbit
      cases a with
      | zero => simp [H0] at ha; subst ha; simp [c0, maskHasBit] at hbit
      | succ _ => simp [H0] at ha
  have hbad := hall rf0 H0 hwf0 rfl rfl ⟨c0, rfl, rfl⟩
  rcases hbad with ⟨c', hc', hf'⟩
  simp [H0, c0, Heap.set] at hc'
  subst hc'
  simp at hf'

/--
  Negative Control 2 (Missing `rc == 1` guard on FIP reuse):
  Reusing cell `0` in-place when `rc = 2` overwrites a live aliased object, breaking `RcExact`
  (since the reused cell sets `rc := 1` while `totalRefs = 2`, or clobbers the alias's payload)!
-/
def unguardedReuseNoRcCheck (baseReg : Reg) (nw : Nat) (k : BoxKind) (dst : Reg)
    (rf : RegFile) (H : Heap) : RegFile × Heap :=
  match RegFile.get rf baseReg with
  | .vPtr a =>
    let reusedCell : HeapCell :=
      { rc := 1, nwords := nw, kind := k, fields := List.replicate nw .vNull
      , live := true, rank := maxRank H + 1, stolenMask := 0 }
    (RegFile.set (RegFile.set rf baseReg .vNull) dst (.vPtr a), Heap.set H a reusedCell)
  | _ => (rf, H)

theorem neg_ctrl_2_fip_reuse_without_rc1_breaks_rc_exact :
    ¬ (∀ (rf : RegFile) (H : Heap),
        WellFormed rf H →
        RegFile.get rf 0 = .vPtr 0 →
        let (rf', H') := unguardedReuseNoRcCheck 0 1 .kindBox 2 rf H
        WellFormed rf' H') := by
  intro hall
  let c0 : HeapCell :=
    { rc := 2, nwords := 1, kind := .kindBox, fields := [.vInt 7], live := true, rank := 1, stolenMask := 0 }
  let rf0 : RegFile := [.vPtr 0, .vPtr 0, .vNull]
  let H0 : Heap := [c0]
  have hwf0 : WellFormed rf0 H0 := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro r a hr
      cases r with
      | zero => simp [rf0] at hr; subst hr; exact ⟨c0, rfl, rfl, by decide⟩
      | succ r' =>
        cases r' with
        | zero => simp [rf0] at hr; subst hr; exact ⟨c0, rfl, rfl, by decide⟩
        | succ r'' =>
          cases r'' with
          | zero => simp [rf0] at hr
          | succ _ => simp [rf0] at hr
    · intro p c hp _ i a hi
      cases p with
      | zero =>
        simp [H0] at hp; subst hp
        cases i with
        | zero => simp [c0] at hi
        | succ _ => simp [c0] at hi
      | succ _ => simp [H0] at hp
    · intro a c ha
      cases a with
      | zero =>
        simp [H0] at ha; subst ha
        exact ⟨fun _ => by decide, fun h => by simp [c0] at h⟩
      | succ _ => simp [H0] at ha
    · intro a c ha _
      cases a with
      | zero => simp [H0] at ha; subst ha; decide
      | succ _ => simp [H0] at ha
    · intro p c hp _ i a hi _ _
      cases p with
      | zero =>
        simp [H0] at hp; subst hp
        cases i with
        | zero => simp [c0] at hi
        | succ _ => simp [c0] at hi
      | succ _ => simp [H0] at hp
    · intro a c ha _ i _ hbit
      cases a with
      | zero => simp [H0] at ha; subst ha; simp [c0, maskHasBit] at hbit
      | succ _ => simp [H0] at ha
  have hbad := hall rf0 H0 hwf0 rfl
  have hrc := (hbad.rcExact 0
    { rc := 1, nwords := 1, kind := .kindBox, fields := [.vNull], live := true, rank := 2, stolenMask := 0 }
    (by decide)).1 rfl
  exact absurd hrc (by decide)

/--
  Negative Control 3 (Missing same-size `nwords == aw` guard on FIP reuse):
  Reusing a 1-word box cell for a 2-word allocation without checking `tokNw == nwords`
  violates `SizeConsistent` (backing allocation has capacity 1 while header claims 2 words).
-/
def unguardedAllocReuseNoSizeCheck (tok : ReuseToken) (reqWords : Nat) (k : BoxKind) (dst : Reg)
    (rf : RegFile) (H : Heap) : RegFile × Heap :=
  match tok with
  | .tokCell a tokNw =>
    -- Backing buffer still only holds `tokNw` slots, while header claims `reqWords`!
    let badCell : HeapCell :=
      { rc := 1, nwords := reqWords, kind := k, fields := List.replicate tokNw .vNull
      , live := true, rank := maxRank H + 1, stolenMask := 0 }
    (RegFile.set rf dst (.vPtr a), Heap.set H a badCell)
  | .tokNull => execAllocFreshBox reqWords k dst rf H

theorem neg_ctrl_3_size_mismatch_violates_size_consistent :
    ¬ (∀ (rf : RegFile) (H : Heap) (tok : ReuseToken),
        WellFormedTok rf H tok →
        let (_, H') := unguardedAllocReuseNoSizeCheck tok 2 .kindBox 0 rf H
        SizeConsistent H') := by
  intro hall
  let dead0 : HeapCell :=
    { rc := 0, nwords := 1, kind := .kindBox, fields := [], live := false, rank := 1, stolenMask := 0 }
  let rf0 : RegFile := [.vNull]
  let H0 : Heap := [dead0]
  have htok0 : WellFormedTok rf0 H0 (.tokCell 0 1) := by
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro r a hr
      cases r with
      | zero => simp [rf0] at hr
      | succ _ => simp [rf0] at hr
    · intro p c hp hpl
      cases p with
      | zero => simp [H0] at hp; subst hp; simp [dead0] at hpl
      | succ _ => simp [H0] at hp
    · intro a c ha
      cases a with
      | zero =>
        simp [H0] at ha; subst ha
        exact ⟨fun h => by simp [dead0] at h, fun _ => by decide⟩
      | succ _ => simp [H0] at ha
    · intro a c ha hal
      cases a with
      | zero => simp [H0] at ha; subst ha; simp [dead0] at hal
      | succ _ => simp [H0] at ha
    · intro p c hp hpl
      cases p with
      | zero => simp [H0] at hp; subst hp; simp [dead0] at hpl
      | succ _ => simp [H0] at hp
    · intro a c ha hal
      cases a with
      | zero => simp [H0] at ha; subst ha; simp [dead0] at hal
      | succ _ => simp [H0] at ha
    · intro a nw heq
      cases heq
      exact ⟨dead0, rfl, rfl, rfl, by decide, rfl, by decide⟩
  have hsc := hall rf0 H0 (.tokCell 0 1) htok0
  have hbad := hsc 0
    { rc := 1, nwords := 2, kind := .kindBox, fields := [.vNull], live := true, rank := 2, stolenMask := 0 }
    (by decide) rfl
  simp at hbad

/--
  Negative Control 4 (Missing `MutuallyExclusiveBranches` / `drop_compat` guard):
  Consuming the SAME reuse token TWICE on the same execution path (two `iAllocReuse` sites
  paired with one `iTryReuse` without mutual exclusion) causes double-reuse aliasing and
  breaks `RcExact` (`rc = 1` while two live registers hold `.vPtr 0`)!
-/
theorem neg_ctrl_4_double_consume_same_branch_breaks_rc_exact :
    ¬ (∀ (rf : RegFile) (H : Heap) (tok : ReuseToken),
        WellFormedTok rf H tok →
        let (rf1, H1) := execAllocReuse tok 1 .kindBox 0 rf H
        let (rf2, H2) := execAllocReuse tok 1 .kindBox 1 rf1 H1
        WellFormed rf2 H2) := by
  intro hall
  let dead0 : HeapCell :=
    { rc := 0, nwords := 1, kind := .kindBox, fields := [], live := false, rank := 1, stolenMask := 0 }
  let rf0 : RegFile := [.vNull, .vNull]
  let H0 : Heap := [dead0]
  have htok0 : WellFormedTok rf0 H0 (.tokCell 0 1) := by
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro r a hr
      cases r with
      | zero => simp [rf0] at hr
      | succ r' =>
        cases r' with
        | zero => simp [rf0] at hr
        | succ _ => simp [rf0] at hr
    · intro p c hp hpl
      cases p with
      | zero => simp [H0] at hp; subst hp; simp [dead0] at hpl
      | succ _ => simp [H0] at hp
    · intro a c ha
      cases a with
      | zero =>
        simp [H0] at ha; subst ha
        exact ⟨fun h => by simp [dead0] at h, fun _ => by decide⟩
      | succ _ => simp [H0] at ha
    · intro a c ha hal
      cases a with
      | zero => simp [H0] at ha; subst ha; simp [dead0] at hal
      | succ _ => simp [H0] at ha
    · intro p c hp hpl
      cases p with
      | zero => simp [H0] at hp; subst hp; simp [dead0] at hpl
      | succ _ => simp [H0] at hp
    · intro a c ha hal
      cases a with
      | zero => simp [H0] at ha; subst ha; simp [dead0] at hal
      | succ _ => simp [H0] at ha
    · intro a nw heq
      cases heq
      exact ⟨dead0, rfl, rfl, rfl, by decide, rfl, by decide⟩
  have hwf2 := hall rf0 H0 (.tokCell 0 1) htok0
  have hrc := (hwf2.rcExact 0
    { rc := 1, nwords := 1, kind := .kindBox, fields := [.vNull], live := true, rank := 3, stolenMask := 0 }
    (by decide)).1 rfl
  exact absurd hrc (by decide)

/--
  Negative Control 5 (Missing `PostDomExitAvoid` guard — leaked reuse token on unmatched exit branch):
  If the `else` branch returns WITHOUT calling `iAllocReuse`, the detached reuse token `.tokCell 0 1`
  is leaked (`finSt.tok ≠ .tokNull`) at function exit!
-/
theorem neg_ctrl_5_unmatched_exit_leaks_reuse_token :
    ∃ (cfg : CfgFunc) (rf : RegFile) (H : Heap) (rv : Val) (finSt : ExecState),
      execCfg 4 4 cfg 0 ⟨rf, H, .tokNull, []⟩ = some (rv, finSt) ∧
      finSt.tok ≠ .tokNull := by
  let cfg : CfgFunc :=
    { blocks :=
        [ { instrs := [.iTryReuse 0 1 .kindBox]
          , term := .tBrIf false 1 2 }
        , { instrs := [.iAllocReuse 1 .kindBox 1]
          , term := .tRet 1 }
        , { instrs := [] -- Missing `iAllocReuse` on `else` branch!
          , term := .tRet 1 } ]
    , cryptosafe := false }
  let c0 : HeapCell :=
    { rc := 1, nwords := 1, kind := .kindBox, fields := [.vInt 9], live := true, rank := 1, stolenMask := 0 }
  let rf0 : RegFile := [.vPtr 0, .vInt 0]
  let H0 : Heap := [c0]
  refine ⟨cfg, rf0, H0, .vInt 0,
    ⟨[.vNull, .vInt 0], [{ c0 with rc := 0, fields := [], live := false, stolenMask := 0 }], .tokCell 0 1, []⟩,
    ?_, by decide⟩
  decide

/--
  Negative Control 6 (Missing distinct-offset / `has_live_undup_earlier` guard on double steal):
  Stealing the SAME field slot `0` twice from a unique (`rc = 1`) box yields `.vNull` on the
  second steal instead of the original child value `.vInt 99`!
-/
theorem neg_ctrl_6_double_steal_same_slot_nulls_second_read :
    ∃ (rf : RegFile) (H : Heap),
      let (rf1, H1) := execFieldSteal 0 0 1 rf H
      let (rf2, _)  := execFieldSteal 0 0 2 rf1 H1
      RegFile.get rf1 1 = .vInt 99 ∧
      RegFile.get rf2 2 = .vNull := by
  let c0 : HeapCell :=
    { rc := 1, nwords := 1, kind := .kindBox, fields := [.vInt 99], live := true, rank := 1, stolenMask := 0 }
  refine ⟨[.vPtr 0, .vNull, .vNull], [c0], by decide, by decide⟩

/--
  Negative Control 7 (Skipping `s1_int_drop` on an un-stolen pointer slot during FIP fast-path reuse):
  If fast-path FIP reuse overwrites a box's fields without dropping an un-stolen child pointer
  (cell `0`), cell `0` is leaked with `rc = 1` and `totalRefs = 0`, violating `RcExact`!
-/
theorem neg_ctrl_7_skipping_unstolen_child_drop_leaks_child :
    ¬ (∀ (rf : RegFile) (H : Heap),
        WellFormed rf H →
        RegFile.get rf 0 = .vPtr 1 →
        let (rf', H') := unguardedReuseNoRcCheck 0 1 .kindBox 1 rf H
        WellFormed rf' H') := by
  intro hall
  let child : HeapCell :=
    { rc := 1, nwords := 1, kind := .kindBox, fields := [.vInt 5], live := true, rank := 1, stolenMask := 0 }
  let parent : HeapCell :=
    { rc := 1, nwords := 1, kind := .kindBox, fields := [.vPtr 0], live := true, rank := 2, stolenMask := 0 }
  let rf0 : RegFile := [.vPtr 1, .vNull]
  let H0 : Heap := [child, parent]
  have hwf0 : WellFormed rf0 H0 := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro r a hr
      cases r with
      | zero => simp [rf0] at hr; subst hr; exact ⟨parent, rfl, rfl, by decide⟩
      | succ r' =>
        cases r' with
        | zero => simp [rf0] at hr
        | succ _ => simp [rf0] at hr
    · intro p c hp _ i a hi
      cases p with
      | zero =>
        simp [H0] at hp; subst hp
        cases i with
        | zero => simp [child] at hi
        | succ _ => simp [child] at hi
      | succ p' =>
        cases p' with
        | zero =>
          simp [H0] at hp; subst hp
          cases i with
          | zero => simp [parent] at hi; subst hi; exact ⟨child, rfl, rfl, by decide⟩
          | succ _ => simp [parent] at hi
        | succ _ => simp [H0] at hp
    · intro a c ha
      cases a with
      | zero =>
        simp [H0] at ha; subst ha
        exact ⟨fun _ => by decide, fun h => by simp [child] at h⟩
      | succ a' =>
        cases a' with
        | zero =>
          simp [H0] at ha; subst ha
          exact ⟨fun _ => by decide, fun h => by simp [parent] at h⟩
        | succ _ => simp [H0] at ha
    · intro a c ha _
      cases a with
      | zero => simp [H0] at ha; subst ha; decide
      | succ a' =>
        cases a' with
        | zero => simp [H0] at ha; subst ha; decide
        | succ _ => simp [H0] at ha
    · intro p c hp _ i a hi d hd
      cases p with
      | zero =>
        simp [H0] at hp; subst hp
        cases i with
        | zero => simp [child] at hi
        | succ _ => simp [child] at hi
      | succ p' =>
        cases p' with
        | zero =>
          simp [H0] at hp; subst hp
          cases i with
          | zero =>
            simp [parent] at hi; subst hi
            simp [H0] at hd; subst hd
            decide
          | succ _ => simp [parent] at hi
        | succ _ => simp [H0] at hp
    · intro a c ha _ i _ hbit
      cases a with
      | zero => simp [H0] at ha; subst ha; simp [child, maskHasBit] at hbit
      | succ a' =>
        cases a' with
        | zero => simp [H0] at ha; subst ha; simp [parent, maskHasBit] at hbit
        | succ _ => simp [H0] at ha
  have hbad := hall rf0 H0 hwf0 rfl
  have hrc := (hbad.rcExact 0 child (by decide)).1 rfl
  exact absurd hrc (by decide)

/--
  Negative Control 8 (Missing `DeadAfterDrop` / `¬ isShared` guard — use-after-drop):
  Reclaiming cell `0` while register `1` still holds a live uncounted alias to `0` (without
  having incremented `rc`) immediately creates a dangling pointer (`¬ NoDangling`)!
-/
theorem neg_ctrl_8_use_after_drop_creates_dangling_ptr :
    ∃ (rf : RegFile) (H : Heap),
      let res := execRcDrop 4 0 rf H
      ¬ NoDangling res.1 res.2.1 := by
  -- Uncounted alias: both r0 and r1 hold `.vPtr 0` while `rc = 1` (violating `rc_has_uncounted_alias = false`)
  let c0 : HeapCell :=
    { rc := 1, nwords := 1, kind := .kindBox, fields := [.vInt 11], live := true, rank := 1, stolenMask := 0 }
  let rf0 : RegFile := [.vPtr 0, .vPtr 0]
  let H0 : Heap := [c0]
  refine ⟨rf0, H0, ?_⟩
  dsimp only
  intro hnd
  have hr1 : (execRcDrop 4 0 rf0 H0).1[1]? = some (.vPtr 0) := by decide
  rcases hnd.1 1 0 hr1 with ⟨c, hc, hcl, _⟩
  have hdead : (execRcDrop 4 0 rf0 H0).2.1[0]? =
      some { c0 with rc := 0, fields := [], live := false, stolenMask := 0 } := by decide
  rw [hdead] at hc; cases hc
  simp at hcl

/--
  Negative Control 9 (Missing `BoxKind` match in fused header guard):
  `fusedHeaderGuard` strictly rejects `kindPair` when expecting `kindBox` even if `rc == 1` and `nwords == 2`.
-/
theorem neg_ctrl_9_header_guard_rejects_kind_mismatch :
    fusedHeaderGuard 1 (packMeta 2 .kindPair) 2 .kindBox = false := by
  decide

/--
  Negative Control 10 (`@cryptosafe` isolation guard):
  When `spec.cryptosafe = true`, `buildOptCrossBranchCfg` MUST NOT emit any `iFieldSteal` or `iTryReuse`
  or `iAllocReuse` instruction (zero secret-dependent pointer/RC branching).
-/
theorem neg_ctrl_10_cryptosafe_forbids_steal_and_reuse (spec : CrossBranchDiamondSpec)
    (hcs : spec.cryptosafe = true) :
    (buildOptCrossBranchCfg spec).blocks = (buildUnoptCrossBranchCfg spec).blocks := by
  rw [crossBranch_cryptosafe_noop spec hcs]

/-! ============================================================================
    Part 6: Kernel-Checked Executable Positive Witnesses (`decide`)
    ============================================================================ -/

/-- Sample cross-branch diamond spec (2-word box, steal slot 0, branch on `cond`). -/
def sampleSpec (cond : Bool) : CrossBranchDiamondSpec :=
  { baseReg := 0
  , stolenDstReg := 1
  , outReg := 2
  , stealSlot := 0
  , thenSlot := 0
  , elseSlot := 1
  , nwords := 2
  , wantKind := .kindBox
  , thenKind := .kindBox
  , elseKind := .kindPair
  , cond := cond
  , cryptosafe := false }

/-- Initial unique (`rc = 1`) 2-word parent box at addr `1` holding child box `0` in slot 0 and `77` in slot 1. -/
def sampleUniqueHeap : Heap :=
  [ { rc := 1, nwords := 1, kind := .kindBox, fields := [.vInt 55], live := true, rank := 1, stolenMask := 0 }
  , { rc := 1, nwords := 2, kind := .kindBox, fields := [.vPtr 0, .vInt 77], live := true, rank := 2, stolenMask := 0 } ]

def sampleUniqueRf : RegFile := [.vPtr 1, .vNull, .vNull]

/-- Witness 1 (`then` branch, `rc == 1`): zero heap growth (`H'.length = 2`), reuses addr `1`, child `0` moved to slot 0 with `rc = 1`! -/
theorem witness_1_crossbranch_then_unique_zero_alloc :
    (match execCfg 8 8 (buildOptCrossBranchCfg (sampleSpec true)) 0 ⟨sampleUniqueRf, sampleUniqueHeap, .tokNull, []⟩ with
     | some (retVal, finSt) =>
       (retVal == .vPtr 1) &&
       (finSt.H.length == 2) &&
       (finSt.tok == .tokNull) &&
       (finSt.wl == []) &&
       (match finSt.H[0]?, finSt.H[1]? with
        | some ch, some bx =>
          ch.live && (ch.rc == 1) && bx.live && (bx.rc == 1) && (bx.fields == [.vPtr 0, .vNull])
        | _, _ => false)
     | none => false) = true := by
  decide

/-- Witness 2 (`else` branch, `rc == 1`): zero heap growth (`H'.length = 2`), reuses addr `1` as `kindPair`, child `0` moved to slot 1 with `rc = 1`! -/
theorem witness_2_crossbranch_else_unique_zero_alloc :
    (match execCfg 8 8 (buildOptCrossBranchCfg (sampleSpec false)) 0 ⟨sampleUniqueRf, sampleUniqueHeap, .tokNull, []⟩ with
     | some (retVal, finSt) =>
       (retVal == .vPtr 1) &&
       (finSt.H.length == 2) &&
       (finSt.tok == .tokNull) &&
       (finSt.wl == []) &&
       (match finSt.H[0]?, finSt.H[1]? with
        | some ch, some bx =>
          ch.live && (ch.rc == 1) && bx.live && (bx.rc == 1) && (bx.kind == .kindPair) && (bx.fields == [.vNull, .vPtr 0])
        | _, _ => false)
     | none => false) = true := by
  decide

/-- Initial shared (`rc = 2`) 2-word parent box at addr `1`, aliased by `r0` and `r3`. -/
def sampleSharedHeap : Heap :=
  [ { rc := 1, nwords := 1, kind := .kindBox, fields := [.vInt 55], live := true, rank := 1, stolenMask := 0 }
  , { rc := 2, nwords := 2, kind := .kindBox, fields := [.vPtr 0, .vInt 77], live := true, rank := 2, stolenMask := 0 } ]

def sampleSharedRf : RegFile := [.vPtr 1, .vNull, .vNull, .vPtr 1]

/-- Witness 3 (`then` branch, `rc == 2` shared fallback): preserves original box `1` (`rc = 1`, fields intact), dups child `0` (`rc = 2`), allocates fresh box `2`! -/
theorem witness_3_crossbranch_then_shared_fallback :
    (match execCfg 8 8 (buildOptCrossBranchCfg (sampleSpec true)) 0 ⟨sampleSharedRf, sampleSharedHeap, .tokNull, []⟩ with
     | some (retVal, finSt) =>
       (retVal == .vPtr 2) &&
       (finSt.H.length == 3) &&
       (finSt.tok == .tokNull) &&
       (finSt.wl == []) &&
       (match finSt.H[0]?, finSt.H[1]?, finSt.H[2]? with
        | some ch, some orig, some fresh =>
          (ch.rc == 2) && orig.live && (orig.rc == 1) && (orig.fields == [.vPtr 0, .vInt 77]) &&
          fresh.live && (fresh.rc == 1) && (fresh.fields == [.vPtr 0, .vNull])
        | _, _, _ => false)
     | none => false) = true := by
  decide

/-- Witness 4 (`else` branch, `rc == 2` shared fallback): preserves original box `1`, allocates fresh `kindPair` at addr `2` with child `0` in slot 1! -/
theorem witness_4_crossbranch_else_shared_fallback :
    (match execCfg 8 8 (buildOptCrossBranchCfg (sampleSpec false)) 0 ⟨sampleSharedRf, sampleSharedHeap, .tokNull, []⟩ with
     | some (retVal, finSt) =>
       (retVal == .vPtr 2) &&
       (finSt.H.length == 3) &&
       (finSt.tok == .tokNull) &&
       (finSt.wl == []) &&
       (match finSt.H[0]?, finSt.H[1]?, finSt.H[2]? with
        | some ch, some orig, some fresh =>
          (ch.rc == 2) && orig.live && (orig.rc == 1) && (orig.fields == [.vPtr 0, .vInt 77]) &&
          fresh.live && (fresh.rc == 1) && (fresh.kind == .kindPair) && (fresh.fields == [.vNull, .vPtr 0])
        | _, _, _ => false)
     | none => false) = true := by
  decide

/-- Witness 5: Fused header guard positive and negative bit-level checks. -/
theorem witness_5_fused_header_guard_bits :
    fusedHeaderGuard 1 (packMeta 2 .kindBox) 2 .kindBox = true ∧
    fusedHeaderGuard 2 (packMeta 2 .kindBox) 2 .kindBox = false ∧
    fusedHeaderGuard 1 (packMeta 3 .kindBox) 2 .kindBox = false ∧
    fusedHeaderGuard 1 (packMeta 2 .kindPair) 2 .kindBox = false := by
  decide


end ZedVerify.CrossBranchFipStealSound
