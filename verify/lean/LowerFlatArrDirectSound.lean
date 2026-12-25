/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Direct AST-to-Low-ZIR Flat-Array Load/Store Lowering and
  Loop-Preheader `arr->len`/`arr->data` Hoisting for Counted `for`/`loop` Constructs (`agy6c`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/LowerFlatArrDirectSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/lower_arr_fast.zed
        (`FLAT_ARR_ABI`, `emit_flat_arr_header_checks`, `emit_fast_flat_arr_get_checked`,
         `emit_fast_flat_arr_get_or_default`, `emit_fast_flat_arr_set`,
         `emit_fast_arr_get_scalar`, `emit_fast_arr_set_unique_scalar`)
    - zed/selfhost/stage1_driver/lower_loop_arr_helpers.zed
        (`LOOP_GUARD_K`, `emit_counted_bound_guard_mode`, `try_hoist_counted_while_ext`,
         `for_iter_elem_is_flat_fast`, `emit_for_iter_flat_preheader`,
         `emit_for_iter_flat_elem`)
    - zed/selfhost/stage1_driver/lower_for.zed
        (`step_for_iter_val` preheader `arr->len`/`is_flat`/`arr->data` hoisting)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Flat-Array ABI Constants, Runtime Heap Model (`S1Arr` Flat vs. 8-Way Trie),
             Metadata Bitmask Algebra & Perceus RC Conservation
      - Exact `FLAT_ARR_ABI` / `LOOP_GUARD_K` constants (`16384`, `8`, `16392`, `1 << 40`)
      - `RcState` (`.live n` vs `.immortal`), `ArrRepr` (`.flat` vs `.trie`), `ArrObj`, `Heap`
      - `HeapWF` (non-nullness, metadata-representation coherence, `BufDisjoint`)
      - `listGet` / `listSet` algebra and Perceus `RcBalanced` unique-owner non-aliasing

    Part 2 — Direct AST-to-Low-ZIR Flat-Array Load Lowering Soundness
      - `lowerGetChecked` (`emit_fast_flat_arr_get_checked`) with null/flat/bounds guards,
        guarded `s1_int_dup` for `#int`, `arr_ptr & 0` liveness anchor, and `@cryptosafe` gate
      - `lowerGetOrDefault` (`emit_fast_flat_arr_get_or_default`) fused 1-word lowering
      - Exact equivalence `lowerGetChecked_sound`, `lowerGetOrDefault_sound`,
        `lowerGetChecked_preserves_wf`, `lowerGetChecked_int_rc_conservation`

    Part 3 — Direct AST-to-Low-ZIR Flat-Array Store Lowering & Perceus RC Conservation
      - `lowerFlatArrSet` (`emit_fast_flat_arr_set`) with `own_p != 0`, `flat && !elem_rc`,
        `rc == 1`, `idx <u len`, in-place store + guarded `s1_int_drop(old_w)`, and COW fallback
      - Exact equivalence `lowerFlatArrSet_sound`, `lowerFlatArrSet_preserves_wf`,
        `lowerFlatArrSet_preserves_other_arr`, `lowerFlatArrSet_unique_inplace_no_alloc`,
        `lowerFlatArrSet_int_rc_balance`, `lowerFlatArrSet_shared_preserves_alias`

    Part 4 — Counted-Loop Preheader Bound Guard & `while`-Conjunct Hoisting
      - `evalBoundGuard` (`emit_counted_bound_guard_mode`) with `1 << 40` cap & inclusive `+1`
      - `hoistConjuncts` (`try_hoist_counted_while_ext`) min-bound & guard folding
      - `boundGuard_in_range`, `boundGuard_equiv_below_cap`, `hoistConjuncts_trip_equiv`

    Part 5 — Loop-Preheader `arr->len`/`arr->data` Hoisting & End-to-End Inductive Simulation
      - `hoistForPreheader` (`emit_for_iter_flat_preheader`) & `lowerForIterElem`
        (`emit_for_iter_flat_elem`)
      - `LoopPreservesArr` invariant & `preheader_hoist_invariant` across `k` iterations
      - `for_iter_hoisted_direct_sound` (flat & trie equivalence across arbitrary trip counts)
      - Master theorem `counted_map_loop_direct_hoist_sound` combining preheader
        `arr->len`/`arr->data` hoisting with direct unique flat-array stores

    Part 6 — Executable Decidable Negative-Control Counterexample Theorems (`¬ ...`, `by decide`)
      - 8 concrete counterexamples proving that omitting any single guard breaks soundness
        or Perceus RC conservation

    Part 7 — Executable Kernel-Checked Positive Witnesses (`by decide`) & Zero-Trust Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/LowerFlatArrDirectSound.lean
-/

namespace ZedVerify.LowerFlatArrDirectSound

/-! ============================================================================
    Part 1: Flat-Array ABI Constants, Runtime Heap Model & Perceus RC Conservation
    ============================================================================ -/

/-- `FLAT_ARR_ABI[#flatMetaBit]` (`S1_ARR_AUX_FLAT = 1 << 14 = 16384`). -/
def FLAT_META_BIT : Nat := 16384

/-- `FLAT_ARR_ABI[#elemRcMetaBit]` (`S1_ARR_AUX_ELEM_RC = 1 << 3 = 8`). -/
def ELEM_RC_META_BIT : Nat := 8

/-- `FLAT_ARR_ABI[#flatNonRcMask]` (`16384 | 8 = 16392`). -/
def FLAT_NON_RC_MASK : Nat := 16392

/-- `FLAT_ARR_ABI[#elemShift]` (`8`-byte element stride: `idx << 3`). -/
def ELEM_SHIFT : Nat := 3

/-- `FLAT_ARR_ABI[#uniqueRc]` (unique Perceus owner refcount `1`). -/
def UNIQUE_RC : Nat := 1

/-- `LOOP_GUARD_K[#maxBound]` (`1 << 40 = 1099511627776`). -/
def MAX_COUNTED_BOUND : Nat := 1099511627776

/-- `LOOP_GUARD_K[#maxBoundMask]` (`(1 << 40) - 1 = 1099511627775`). -/
def MAX_COUNTED_MASK : Nat := 1099511627775

/-- Runtime metadata predicate: flat contiguous `S1Arr` (`(meta & 16384) != 0`). -/
def metaIsFlat (m : Nat) : Bool :=
  (m &&& FLAT_META_BIT) != 0

/-- Runtime metadata predicate: array elements are RC pointers (`(meta & 8) != 0`). -/
def metaIsElemRc (m : Nat) : Bool :=
  (m &&& ELEM_RC_META_BIT) != 0

/-- Combined flat non-RC check used by `emit_fast_flat_arr_set`:
    `(meta & 16392) == 16384`. -/
def metaIsFlatNonRc (m : Nat) : Bool :=
  (m &&& FLAT_NON_RC_MASK) == FLAT_META_BIT

theorem flatNonRcMask_eq_or :
    FLAT_NON_RC_MASK = (FLAT_META_BIT ||| ELEM_RC_META_BIT) := by
  decide

theorem flat_bit_disjoint_elem_rc :
    (FLAT_META_BIT &&& ELEM_RC_META_BIT) = 0 := by
  decide

theorem flat_meta_bit_pow2 : FLAT_META_BIT = 2 ^ 14 := by decide

theorem elem_rc_bit_pow2 : ELEM_RC_META_BIT = 2 ^ 3 := by decide

theorem max_counted_bound_pow2 : MAX_COUNTED_BOUND = 2 ^ 40 := by decide

theorem max_counted_mask_succ : MAX_COUNTED_MASK + 1 = MAX_COUNTED_BOUND := by decide

/-- Bitwise equivalence: `(m &&& 16392) == 16384` holds iff `m` has bit 14 set
    (`metaIsFlat m = true`) and bit 3 clear (`metaIsElemRc m = false`). -/
theorem metaIsFlatNonRc_iff (m : Nat) :
    metaIsFlatNonRc m = true ↔ metaIsFlat m = true ∧ metaIsElemRc m = false := by
  unfold metaIsFlatNonRc metaIsFlat metaIsElemRc
  simp only [FLAT_NON_RC_MASK, FLAT_META_BIT, ELEM_RC_META_BIT, beq_iff_eq, bne_iff_ne,
    ne_eq]
  have h14 : ∀ x : Nat, (x &&& 16384) = if x.testBit 14 then 16384 else 0 := by
    intro x
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i = 14
    · subst hi; cases hx : x.testBit 14 <;> decide
    · cases hx : x.testBit 14
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
        have : (16384 : Nat).testBit i = false := by
          have h14' : (16384 : Nat) = 2 ^ 14 := by decide
          rw [h14', Nat.testBit_two_pow]
          simp [Ne.symm hi]
        rw [this, Bool.and_false]
      · simp only [↓reduceIte]
        have : (16384 : Nat).testBit i = false := by
          have h14' : (16384 : Nat) = 2 ^ 14 := by decide
          rw [h14', Nat.testBit_two_pow]
          simp [Ne.symm hi]
        rw [this, Bool.and_false]
  have h3 : ∀ x : Nat, (x &&& 8) = if x.testBit 3 then 8 else 0 := by
    intro x
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i = 3
    · subst hi; cases hx : x.testBit 3 <;> decide
    · cases hx : x.testBit 3
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
        have : (8 : Nat).testBit i = false := by
          have h3' : (8 : Nat) = 2 ^ 3 := by decide
          rw [h3', Nat.testBit_two_pow]
          simp [Ne.symm hi]
        rw [this, Bool.and_false]
      · simp only [↓reduceIte]
        have : (8 : Nat).testBit i = false := by
          have h3' : (8 : Nat) = 2 ^ 3 := by decide
          rw [h3', Nat.testBit_two_pow]
          simp [Ne.symm hi]
        rw [this, Bool.and_false]
  have hmask : (m &&& 16392) = (m &&& 16384) + (m &&& 8) := by
    have hsplit : (16392 : Nat) = 16384 ||| 8 := by decide
    rw [hsplit, Nat.and_or_distrib_left, h14 m, h3 m]
    cases m.testBit 14 <;> cases m.testBit 3 <;> decide
  rw [hmask, h14 m, h3 m]
  cases m.testBit 14 <;> cases m.testBit 3 <;> decide

/-- Heap address of an `S1Arr` object (`0` represents the null pointer). -/
abbrev Addr := Nat

/-- Heap address of a contiguous flat backing buffer (`0` represents null). -/
abbrev DataPtr := Nat

/-- Virtual register / variable identifier. -/
abbrev VarId := Nat

/-- Stage-1 element type (`S1Type` subset relevant to flat-array lowering). -/
inductive ElemTy where
  | tInt : ElemTy
  | tF64 : ElemTy
  | tBool : ElemTy
  | tPtr : ElemTy
  deriving DecidableEq, Repr

/-- Mirrors `arr_elem_is_fast_scalar` in `lower_arr_fast.zed`: `#int` or `#f64`. -/
def ElemTy.isFastScalar : ElemTy → Bool
  | .tInt => true
  | .tF64 => true
  | _ => false

/-- Mirrors `for_iter_elem_is_flat_fast` in `lower_loop_arr_helpers.zed`:
    `#int`, `#f64`, or `#bool`. -/
def ElemTy.isForFlatFast : ElemTy → Bool
  | .tInt => true
  | .tF64 => true
  | .tBool => true
  | .tPtr => false

theorem ElemTy.fastScalar_implies_forFlatFast (ety : ElemTy) :
    ety.isFastScalar = true → ety.isForFlatFast = true := by
  cases ety <;> simp [ElemTy.isFastScalar, ElemTy.isForFlatFast]

/-- Perceus reference count state (`S1RcHdr.rc`), with `.immortal` for `S1_RC_IMMORTAL`. -/
inductive RcState where
  | live (n : Nat) : RcState
  | immortal : RcState
  deriving DecidableEq, Repr

def RcState.inc : RcState → RcState
  | .live n => .live (n + 1)
  | .immortal => .immortal

def RcState.dec : RcState → RcState
  | .live (n + 1) => .live n
  | .live 0 => .live 0
  | .immortal => .immortal

def RcState.isAlive : RcState → Bool
  | .live n => n > 0
  | .immortal => true

def RcState.isUnique : RcState → Bool
  | .live 1 => true
  | _ => false

theorem RcState.isUnique_iff (r : RcState) : r.isUnique = true ↔ r = .live 1 := by
  cases r with
  | live n =>
    cases n with
    | zero => simp [RcState.isUnique]
    | succ k =>
      cases k with
      | zero => simp [RcState.isUnique]
      | succ m => simp [RcState.isUnique]
  | immortal => simp [RcState.isUnique]

theorem RcState.isUnique_implies_alive (r : RcState) (h : r.isUnique = true) :
    r.isAlive = true := by
  rw [RcState.isUnique_iff] at h
  subst h
  rfl

/-- Runtime representation of an `S1Arr`: either a flat contiguous buffer (`.flat`)
    or a legacy 8-way `PVecRoot` trie (`.trie`). -/
inductive ArrRepr where
  | flat (dataPtr : DataPtr) (elems : List Int) : ArrRepr
  | trie (elems : List Int) : ArrRepr
  deriving DecidableEq, Repr

def ArrRepr.elems : ArrRepr → List Int
  | .flat _ xs => xs
  | .trie xs => xs

def ArrRepr.isFlat : ArrRepr → Bool
  | .flat _ _ => true
  | .trie _ => false

/-- Runtime `S1Arr` object header and representation. -/
structure ArrObj where
  rc : RcState
  metaFlags : Nat
  len : Nat
  cap : Nat
  repr : ArrRepr
  deriving DecidableEq, Repr

/-- BigInt boxed-word predicate: models tagged BigInt pointers that require
    `s1_int_dup`/`s1_int_drop` when `bigintActive = true`.
    We represent boxed BigInt handles as negative words `< -1000000` (arbitrary
    disjoint tag space) with handle id `(-w).toNat`. -/
def isBigIntWord (w : Int) : Bool :=
  w < -1000000

def bigIntId (w : Int) : Nat :=
  (-w).toNat

/-- Functional map update used for total heap and environment tables. -/
def mapUpdate {K V : Type} [DecidableEq K] (m : K → V) (k : K) (v : V) : K → V :=
  fun k' => if k' = k then v else m k'

theorem mapUpdate_same {K V : Type} [DecidableEq K] (m : K → V) (k : K) (v : V) :
    mapUpdate m k v k = v := by
  simp [mapUpdate]

theorem mapUpdate_other {K V : Type} [DecidableEq K] (m : K → V) (k k' : K) (v : V)
    (hne : k' ≠ k) :
    mapUpdate m k v k' = m k' := by
  simp [mapUpdate, hne]

/-- Total safe list element lookup. -/
def listGet : List Int → Nat → Option Int
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet xs n

/-- Total pure list element update. -/
def listSet : List Int → Nat → Int → List Int
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: listSet xs n v

theorem listSet_length (xs : List Int) (i : Nat) (v : Int) :
    (listSet xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => simp [listSet]
  | cons x xs ih =>
    cases i with
    | zero => simp [listSet]
    | succ k => simp [listSet, ih]

theorem listGet_some_of_lt (xs : List Int) (i : Nat) (h : i < xs.length) :
    ∃ v, listGet xs i = some v := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨x, rfl⟩
    | succ k =>
      have hk : k < xs.length := Nat.lt_of_succ_lt_succ h
      exact ih k hk

theorem listGet_none_of_ge (xs : List Int) (i : Nat) (h : xs.length ≤ i) :
    listGet xs i = none := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => simp at h
    | succ k =>
      have hk : xs.length ≤ k := Nat.le_of_succ_le_succ h
      exact ih k hk

theorem listGet_listSet_same (xs : List Int) (i : Nat) (v : Int) (h : i < xs.length) :
    listGet (listSet xs i v) i = some v := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      have hk : k < xs.length := Nat.lt_of_succ_lt_succ h
      exact ih k hk

theorem listGet_listSet_other (xs : List Int) (i j : Nat) (v : Int) (hne : j ≠ i) :
    listGet (listSet xs i v) j = listGet xs j := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ k => rfl
    | succ m =>
      cases j with
      | zero => rfl
      | succ k =>
        have hne' : k ≠ m := fun h => hne (congrArg Nat.succ h)
        exact ih m k hne'

/-- Concrete runtime heap modeling `S1Arr` objects, contiguous flat data buffers,
    and the BigInt Perceus RC table (`g_s1_bigint_active`). -/
structure Heap where
  arrs : Addr → Option ArrObj
  bufs : DataPtr → Option (List Int)
  intRc : Nat → Nat
  nextArr : Addr
  nextBuf : DataPtr
  bigintActive : Bool

/-- Backing-buffer disjointness: distinct flat `S1Arr` headers never alias the same
    contiguous `DataPtr`. -/
def BufDisjoint (H : Heap) : Prop :=
  ∀ a1 a2 obj1 obj2 dp1 dp2 xs1 xs2,
    H.arrs a1 = some obj1 →
    H.arrs a2 = some obj2 →
    obj1.repr = .flat dp1 xs1 →
    obj2.repr = .flat dp2 xs2 →
    a1 ≠ a2 →
    dp1 ≠ dp2

/-- Global heap well-formedness invariant for `S1Arr` flat/trie representation coherence,
    non-nullness of allocated objects, and backing-buffer disjointness. -/
structure HeapWF (H : Heap) : Prop where
  null_arr_none : H.arrs 0 = none
  null_buf_none : H.bufs 0 = none
  nextArr_pos : 0 < H.nextArr
  nextBuf_pos : 0 < H.nextBuf
  arr_fresh : ∀ a, H.nextArr ≤ a → H.arrs a = none
  buf_fresh : ∀ d, H.nextBuf ≤ d → H.bufs d = none
  repr_coherent : ∀ a obj, H.arrs a = some obj →
    obj.repr.elems.length = obj.len ∧
    obj.len ≤ obj.cap ∧
    (metaIsFlat obj.metaFlags = true ↔ obj.repr.isFlat = true) ∧
    (∀ dp xs, obj.repr = .flat dp xs →
      0 < dp ∧ dp < H.nextBuf ∧ H.bufs dp = some xs)
  buf_disjoint : BufDisjoint H

/-- Guarded BigInt `s1_int_dup` (no-op unless `bigintActive ∧ isBigIntWord w`). -/
def heapIntDup (H : Heap) (w : Int) : Heap :=
  if H.bigintActive && isBigIntWord w then
    let id := bigIntId w
    { H with intRc := mapUpdate H.intRc id (H.intRc id + 1) }
  else H

/-- Guarded BigInt `s1_int_drop` (no-op unless `bigintActive ∧ isBigIntWord w`). -/
def heapIntDrop (H : Heap) (w : Int) : Heap :=
  if H.bigintActive && isBigIntWord w then
    let id := bigIntId w
    { H with intRc := mapUpdate H.intRc id (H.intRc id - 1) }
  else H

theorem heapIntDup_preserves_arrs (H : Heap) (w : Int) :
    (heapIntDup H w).arrs = H.arrs := by
  unfold heapIntDup
  split <;> rfl

theorem heapIntDup_preserves_bufs (H : Heap) (w : Int) :
    (heapIntDup H w).bufs = H.bufs := by
  unfold heapIntDup
  split <;> rfl

theorem heapIntDrop_preserves_arrs (H : Heap) (w : Int) :
    (heapIntDrop H w).arrs = H.arrs := by
  unfold heapIntDrop
  split <;> rfl

theorem heapIntDrop_preserves_bufs (H : Heap) (w : Int) :
    (heapIntDrop H w).bufs = H.bufs := by
  unfold heapIntDrop
  split <;> rfl

theorem heapIntDup_preserves_wf (H : Heap) (w : Int) (hwf : HeapWF H) :
    HeapWF (heapIntDup H w) := by
  unfold heapIntDup
  split
  · exact {
      null_arr_none := hwf.null_arr_none
      null_buf_none := hwf.null_buf_none
      nextArr_pos := hwf.nextArr_pos
      nextBuf_pos := hwf.nextBuf_pos
      arr_fresh := hwf.arr_fresh
      buf_fresh := hwf.buf_fresh
      repr_coherent := hwf.repr_coherent
      buf_disjoint := hwf.buf_disjoint
    }
  · exact hwf

theorem heapIntDrop_preserves_wf (H : Heap) (w : Int) (hwf : HeapWF H) :
    HeapWF (heapIntDrop H w) := by
  unfold heapIntDrop
  split
  · exact {
      null_arr_none := hwf.null_arr_none
      null_buf_none := hwf.null_buf_none
      nextArr_pos := hwf.nextArr_pos
      nextBuf_pos := hwf.nextBuf_pos
      arr_fresh := hwf.arr_fresh
      buf_fresh := hwf.buf_fresh
      repr_coherent := hwf.repr_coherent
      buf_disjoint := hwf.buf_disjoint
    }
  · exact hwf

/-- Perceus live-reference counter over a finite list of active variable bindings. -/
def liveRefCount (refs : List Addr) (a : Addr) : Nat :=
  (refs.filter (fun x => x == a)).length

/-- Perceus RC-balance invariant: for every live non-immortal `S1Arr`, its header `rc`
    equals the exact number of active references holding `a`. -/
def RcBalanced (H : Heap) (refs : List Addr) : Prop :=
  ∀ a obj n, H.arrs a = some obj → obj.rc = .live n → liveRefCount refs a = n

theorem liveRefCount_cons_same (refs : List Addr) (a : Addr) :
    liveRefCount (a :: refs) a = liveRefCount refs a + 1 := by
  simp [liveRefCount]

theorem liveRefCount_cons_other (refs : List Addr) (a b : Addr) (hne : b ≠ a) :
    liveRefCount (b :: refs) a = liveRefCount refs a := by
  have hb : (b == a) = false := beq_false_of_ne hne
  simp [liveRefCount, hb]

theorem liveRefCount_pos_of_getElem (xs : List Addr) (k : Nat) (hk : k < xs.length)
    (hmem : xs[k] = a) : 0 < liveRefCount xs a := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons y ys ih =>
    cases k with
    | zero =>
      have hy : y = a := hmem
      subst hy
      rw [liveRefCount_cons_same]
      exact Nat.succ_pos _
    | succ r =>
      have hr : r < ys.length := Nat.lt_of_succ_lt_succ hk
      have hpos' := ih r hr hmem
      by_cases hya : y = a
      · subst hya; rw [liveRefCount_cons_same]; exact Nat.succ_pos _
      · rw [liveRefCount_cons_other ys a y hya]; exact hpos'

/-- RC-balance conservation lemma: if `a` has `rc = .live 1` under `RcBalanced`,
    then no two distinct slots in `refs` can both hold `a` (unique ownership). -/
theorem rcBalanced_unique_no_alias (H : Heap) (refs : List Addr) (a : Addr) (obj : ArrObj)
    (hbal : RcBalanced H refs) (ha : H.arrs a = some obj) (huniq : obj.rc = .live 1)
    (i j : Nat) (hi : i < refs.length) (hj : j < refs.length)
    (hri : refs[i] = a) (hrj : refs[j] = a) :
    i = j := by
  have hcnt : liveRefCount refs a = 1 := hbal a obj 1 ha huniq
  have aux : ∀ (l : List Addr) (p q : Nat) (hp : p < l.length) (hq : q < l.length),
      liveRefCount l a ≤ 1 → l[p] = a → l[q] = a → p = q := by
    intro l
    induction l with
    | nil => intro p _ hp; simp at hp
    | cons x xs ih =>
      intro p q hp hq hle hlp hlq
      cases p with
      | zero =>
        cases q with
        | zero => rfl
        | succ q' =>
          have hx : x = a := hlp
          subst hx
          rw [liveRefCount_cons_same] at hle
          have h0 : liveRefCount xs x = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hle)
          have hq' : q' < xs.length := Nat.lt_of_succ_lt_succ hq
          have hmem : xs[q'] = x := hlq
          have hpos : 0 < liveRefCount xs x := liveRefCount_pos_of_getElem xs q' hq' hmem
          omega
      | succ p' =>
        cases q with
        | zero =>
          have hx : x = a := hlq
          subst hx
          rw [liveRefCount_cons_same] at hle
          have h0 : liveRefCount xs x = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hle)
          have hp' : p' < xs.length := Nat.lt_of_succ_lt_succ hp
          have hmem : xs[p'] = x := hlp
          have hpos : 0 < liveRefCount xs x := liveRefCount_pos_of_getElem xs p' hp' hmem
          omega
        | succ q' =>
          have hp' : p' < xs.length := Nat.lt_of_succ_lt_succ hp
          have hq' : q' < xs.length := Nat.lt_of_succ_lt_succ hq
          have hle' : liveRefCount xs a ≤ 1 := by
            by_cases hxa : x = a
            · subst hxa; rw [liveRefCount_cons_same] at hle; omega
            · rw [liveRefCount_cons_other xs a x hxa] at hle; exact hle
          exact congrArg Nat.succ (ih p' q' hp' hq' hle' hlp hlq)
  exact aux refs i j hi hj (by omega) hri hrj

/-! ============================================================================
    Part 2: Direct AST-to-Low-ZIR Flat-Array Load Lowering Soundness
    ============================================================================ -/

/-- Tagged `S1Word` result of a checked array load (`s1_arr_get_checked`). -/
inductive GetRes where
  | ok (val : Int) : GetRes
  | oob (tag : Int) : GetRes
  deriving DecidableEq, Repr

/-- Unsigned bounds check `0 ≤ idx < len` (mirrors `IR[#cmp] CC[#b]` on i64). -/
def inBoundsInt (idx : Int) (len : Nat) : Bool :=
  (0 ≤ idx) && (idx.toNat < len)

theorem inBoundsInt_iff (idx : Int) (len : Nat) :
    inBoundsInt idx len = true ↔ 0 ≤ idx ∧ idx.toNat < len := by
  unfold inBoundsInt
  simp

/-- Reference runtime semantics of `s1_arr_get_checked(arr_ptr, idx, t_oob)`.
    Works uniformly for both flat `S1Arr` and legacy 8-way `PVecRoot` tries,
    returning `.oob t_oob` on null or OOB, and calling guarded `s1_int_dup` for `#int`. -/
def rtArrGetChecked (H : Heap) (ety : ElemTy) (ptr : Addr) (idx : Int) (tOob : Int) :
    Heap × GetRes :=
  match H.arrs ptr with
  | none => (H, .oob tOob)
  | some obj =>
    if inBoundsInt idx obj.len then
      match listGet obj.repr.elems idx.toNat with
      | some v =>
        let H1 := if ety == .tInt then heapIntDup H v else H
        (H1, .ok v)
      | none => (H, .oob tOob)
    else
      (H, .oob tOob)

/-- Reference runtime semantics of `s1_arr_get_unchecked(arr_ptr, idx)` (used when
    `0 ≤ idx < len` is already proven by the loop header). -/
def rtArrGetUnchecked (H : Heap) (ety : ElemTy) (ptr : Addr) (idx : Nat) :
    Heap × Option Int :=
  match H.arrs ptr with
  | none => (H, none)
  | some obj =>
    match listGet obj.repr.elems idx with
    | none => (H, none)
    | some v =>
      let H1 := if ety == .tInt then heapIntDup H v else H
      (H1, some v)

/-- Direct AST-to-Low-ZIR lowering of `emit_fast_flat_arr_get_checked`:
    - Fails closed to `rtArrGetChecked` inside `@cryptosafe` or for non-fast-scalar `ety`.
    - Otherwise executes the 3-check header guard chain:
      1. `ptr != 0`
      2. `(meta &&& 16384) != 0` (`metaIsFlat`)
      3. `0 ≤ idx < len` (`inBoundsInt`)
    - On the fast path, loads directly from `H.bufs dataPtr` at `idx.toNat`,
      calls guarded `s1_int_dup` for `.tInt`, and keeps `ptr` live past the load.
    - On any guard failure, falls back to `rtArrGetChecked`. -/
def lowerGetChecked (cryptosafe : Bool) (H : Heap) (ety : ElemTy)
    (ptr : Addr) (idx : Int) (tOob : Int) : Heap × GetRes :=
  if cryptosafe || !ety.isFastScalar then
    rtArrGetChecked H ety ptr idx tOob
  else if ptr == 0 then
    rtArrGetChecked H ety ptr idx tOob
  else
    match H.arrs ptr with
    | none => rtArrGetChecked H ety ptr idx tOob
    | some obj =>
      if metaIsFlat obj.metaFlags && inBoundsInt idx obj.len then
        match obj.repr with
        | .flat dp _ =>
          match H.bufs dp with
          | some buf =>
            match listGet buf idx.toNat with
            | some v =>
              let H1 := if ety == .tInt then heapIntDup H v else H
              (H1, .ok v)
            | none => rtArrGetChecked H ety ptr idx tOob
          | none => rtArrGetChecked H ety ptr idx tOob
        | .trie _ => rtArrGetChecked H ety ptr idx tOob
      else
        rtArrGetChecked H ety ptr idx tOob

/-- Soundness of `emit_fast_flat_arr_get_checked`: for every well-formed heap `H`,
    direct flat-array checked load lowering produces the exact same `(Heap, GetRes)`
    as `s1_arr_get_checked`, including BigInt RC updates and OOB tags. -/
theorem lowerGetChecked_sound (cryptosafe : Bool) (H : Heap) (ety : ElemTy)
    (ptr : Addr) (idx : Int) (tOob : Int) (hwf : HeapWF H) :
    lowerGetChecked cryptosafe H ety ptr idx tOob = rtArrGetChecked H ety ptr idx tOob := by
  unfold lowerGetChecked
  by_cases hgate : cryptosafe || !ety.isFastScalar
  · simp [hgate]
  · simp only [hgate, Bool.false_eq_true, ↓reduceIte]
    by_cases hptr : ptr = 0
    · simp [hptr]
    · have hptrb : (ptr == 0) = false := beq_false_of_ne hptr
      simp only [hptrb, Bool.false_eq_true, ↓reduceIte]
      cases harr : H.arrs ptr with
      | none => rfl
      | some obj =>
        simp only []
        by_cases hguard : metaIsFlat obj.metaFlags && inBoundsInt idx obj.len
        · simp only [hguard, ↓reduceIte]
          have hflat : metaIsFlat obj.metaFlags = true := (Bool.and_eq_true _ _).mp hguard |>.1
          have hbnd : inBoundsInt idx obj.len = true := (Bool.and_eq_true _ _).mp hguard |>.2
          have hcoh := hwf.repr_coherent ptr obj harr
          have hreprFlat : obj.repr.isFlat = true := hcoh.2.2.1.mp hflat
          cases hrepr : obj.repr with
          | trie xs =>
            simp [hrepr, ArrRepr.isFlat] at hreprFlat
          | flat dp xs =>
            have hbuf : H.bufs dp = some xs := (hcoh.2.2.2 dp xs hrepr).2.2
            have hlen : xs.length = obj.len := by
              have := hcoh.1
              rw [hrepr] at this
              exact this
            have hlt : idx.toNat < xs.length := by
              rw [hlen]
              exact (inBoundsInt_iff idx obj.len).mp hbnd |>.2
            obtain ⟨v, hv⟩ := listGet_some_of_lt xs idx.toNat hlt
            simp only [hbuf, hv]
            unfold rtArrGetChecked
            simp [harr, hbnd, hrepr, ArrRepr.elems, hv]
        · simp only [hguard, Bool.false_eq_true, ↓reduceIte]

theorem lowerGetChecked_preserves_wf (cryptosafe : Bool) (H : Heap) (ety : ElemTy)
    (ptr : Addr) (idx : Int) (tOob : Int) (hwf : HeapWF H) :
    HeapWF (lowerGetChecked cryptosafe H ety ptr idx tOob).1 := by
  rw [lowerGetChecked_sound cryptosafe H ety ptr idx tOob hwf]
  unfold rtArrGetChecked
  cases H.arrs ptr with
  | none => exact hwf
  | some obj =>
    simp only []
    split
    · cases listGet obj.repr.elems idx.toNat with
      | none => exact hwf
      | some v =>
        simp only []
        split
        · exact heapIntDup_preserves_wf H v hwf
        · exact hwf
    · exact hwf

theorem lowerGetChecked_preserves_arrs (cryptosafe : Bool) (H : Heap) (ety : ElemTy)
    (ptr : Addr) (idx : Int) (tOob : Int) (hwf : HeapWF H) :
    (lowerGetChecked cryptosafe H ety ptr idx tOob).1.arrs = H.arrs := by
  rw [lowerGetChecked_sound cryptosafe H ety ptr idx tOob hwf]
  unfold rtArrGetChecked
  cases H.arrs ptr with
  | none => rfl
  | some obj =>
    simp only []
    split
    · cases listGet obj.repr.elems idx.toNat with
      | none => rfl
      | some v =>
        simp only []
        split
        · exact heapIntDup_preserves_arrs H v
        · rfl
    · rfl

/-- Exact Perceus BigInt RC conservation for `lowerGetChecked`:
    on a successful `#int` load of a boxed BigInt `v` when `bigintActive = true`,
    `intRc (bigIntId v)` increments by exactly `1` and all other IDs are untouched;
    on OOB, `.tF64`, or small unboxed ints, `intRc` is completely unchanged. -/
theorem lowerGetChecked_int_rc_conservation (cryptosafe : Bool) (H : Heap) (ety : ElemTy)
    (ptr : Addr) (idx : Int) (tOob : Int) (hwf : HeapWF H) :
    let res := lowerGetChecked cryptosafe H ety ptr idx tOob
    match res.2 with
    | .oob _ => res.1.intRc = H.intRc
    | .ok v =>
      if ety == .tInt && H.bigintActive && isBigIntWord v then
        res.1.intRc (bigIntId v) = H.intRc (bigIntId v) + 1 ∧
        ∀ id, id ≠ bigIntId v → res.1.intRc id = H.intRc id
      else
        res.1.intRc = H.intRc := by
  dsimp only
  rw [lowerGetChecked_sound cryptosafe H ety ptr idx tOob hwf]
  unfold rtArrGetChecked
  cases H.arrs ptr with
  | none => rfl
  | some obj =>
    by_cases hbnd : inBoundsInt idx obj.len = true
    · simp only [hbnd, ↓reduceIte]
      cases listGet obj.repr.elems idx.toNat with
      | none => rfl
      | some v =>
        by_cases hty : ety = .tInt
        · subst hty
          simp only [beq_self_eq_true, ↓reduceIte, Bool.true_and]
          unfold heapIntDup
          by_cases hbi : (H.bigintActive && isBigIntWord v) = true
          · simp only [hbi, ↓reduceIte]
            exact ⟨mapUpdate_same _ _ _, fun id hne => mapUpdate_other _ _ _ _ hne⟩
          · simp only [hbi, Bool.false_eq_true, ↓reduceIte]
        · have htyb : (ety == .tInt) = false := beq_false_of_ne hty
          simp only [htyb, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    · simp only [hbnd, Bool.false_eq_true, ↓reduceIte]

/-- Reference AST semantics of `arr[idx] else #outOfBounds -> defaultVal`. -/
def evalAstGetOrDefault (H : Heap) (ety : ElemTy) (ptr : Addr) (idx : Int)
    (defaultVal : Int) (tOob : Int) : Heap × Int :=
  let (H1, r) := rtArrGetChecked H ety ptr idx tOob
  match r with
  | .ok v => (H1, v)
  | .oob _ => (H1, defaultVal)

/-- Direct fused 1-word lowering mirroring `emit_fast_flat_arr_get_or_default`:
    - Inside `@cryptosafe` or non-fast-scalar: branchless select over `rtArrGetChecked`.
    - Outside `@cryptosafe` for flat arrays: direct load when `inBoundsInt idx len`,
      or direct jump to `defaultVal` without calling `s1_arr_get_checked` when OOB!
    - For null or legacy 8-way trie: falls back to `rtArrGetChecked` + tag check. -/
def lowerGetOrDefault (cryptosafe : Bool) (H : Heap) (ety : ElemTy)
    (ptr : Addr) (idx : Int) (defaultVal : Int) (tOob : Int) : Heap × Int :=
  if cryptosafe || !ety.isFastScalar then
    evalAstGetOrDefault H ety ptr idx defaultVal tOob
  else if ptr == 0 then
    evalAstGetOrDefault H ety ptr idx defaultVal tOob
  else
    match H.arrs ptr with
    | none => evalAstGetOrDefault H ety ptr idx defaultVal tOob
    | some obj =>
      if metaIsFlat obj.metaFlags then
        if inBoundsInt idx obj.len then
          match obj.repr with
          | .flat dp _ =>
            match H.bufs dp with
            | some buf =>
              match listGet buf idx.toNat with
              | some v =>
                let H1 := if ety == .tInt then heapIntDup H v else H
                (H1, v)
              | none => evalAstGetOrDefault H ety ptr idx defaultVal tOob
            | none => evalAstGetOrDefault H ety ptr idx defaultVal tOob
          | .trie _ => evalAstGetOrDefault H ety ptr idx defaultVal tOob
        else
          -- Direct OOB jump to `defaultVal` without calling `s1_arr_get_checked`!
          (H, defaultVal)
      else
        evalAstGetOrDefault H ety ptr idx defaultVal tOob

/-- Soundness of `emit_fast_flat_arr_get_or_default`: exact state and value equivalence
    with `evalAstGetOrDefault` across flat in-bounds, flat direct-OOB, trie, null,
    and `@cryptosafe` paths. -/
theorem lowerGetOrDefault_sound (cryptosafe : Bool) (H : Heap) (ety : ElemTy)
    (ptr : Addr) (idx : Int) (defaultVal : Int) (tOob : Int) (hwf : HeapWF H) :
    lowerGetOrDefault cryptosafe H ety ptr idx defaultVal tOob =
      evalAstGetOrDefault H ety ptr idx defaultVal tOob := by
  unfold lowerGetOrDefault
  by_cases hgate : cryptosafe || !ety.isFastScalar
  · simp [hgate]
  · simp only [hgate, Bool.false_eq_true, ↓reduceIte]
    by_cases hptr : ptr = 0
    · simp [hptr]
    · have hptrb : (ptr == 0) = false := beq_false_of_ne hptr
      simp only [hptrb, Bool.false_eq_true, ↓reduceIte]
      cases harr : H.arrs ptr with
      | none => rfl
      | some obj =>
        simp only []
        by_cases hflat : metaIsFlat obj.metaFlags
        · simp only [hflat, ↓reduceIte]
          by_cases hbnd : inBoundsInt idx obj.len
          · simp only [hbnd, ↓reduceIte]
            have hcoh := hwf.repr_coherent ptr obj harr
            have hreprFlat : obj.repr.isFlat = true := hcoh.2.2.1.mp hflat
            cases hrepr : obj.repr with
            | trie xs =>
              simp [hrepr, ArrRepr.isFlat] at hreprFlat
            | flat dp xs =>
              have hbuf : H.bufs dp = some xs := (hcoh.2.2.2 dp xs hrepr).2.2
              have hlen : xs.length = obj.len := by
                have := hcoh.1
                rw [hrepr] at this
                exact this
              have hlt : idx.toNat < xs.length := by
                rw [hlen]
                exact (inBoundsInt_iff idx obj.len).mp hbnd |>.2
              obtain ⟨v, hv⟩ := listGet_some_of_lt xs idx.toNat hlt
              simp only [hbuf, hv]
              unfold evalAstGetOrDefault rtArrGetChecked
              simp [harr, hbnd, hrepr, ArrRepr.elems, hv]
          · simp only [hbnd, Bool.false_eq_true, ↓reduceIte]
            unfold evalAstGetOrDefault rtArrGetChecked
            simp [harr, hbnd]
        · simp [hflat]

/-- `@cryptosafe` fail-closed theorem: when `cryptosafe = true`, both checked and
    fused-default flat-array loads bypass all data-dependent fast branches. -/
theorem cryptosafe_get_fail_closed (H : Heap) (ety : ElemTy) (ptr : Addr)
    (idx : Int) (defaultVal : Int) (tOob : Int) :
    lowerGetChecked true H ety ptr idx tOob = rtArrGetChecked H ety ptr idx tOob ∧
    lowerGetOrDefault true H ety ptr idx defaultVal tOob =
      evalAstGetOrDefault H ety ptr idx defaultVal tOob := by
  constructor <;> simp [lowerGetChecked, lowerGetOrDefault]

/-! ============================================================================
    Part 3: Direct AST-to-Low-ZIR Flat-Array Store Lowering & Perceus RC Conservation
    ============================================================================ -/

/-- Tagged `S1Word` result of a checked array store (`s1_arr_set_checked_rc`). -/
inductive SetRes where
  | ok (arrPtr : Addr) : SetRes
  | oob (tag : Int) : SetRes
  deriving DecidableEq, Repr

/-- Reference runtime semantics of `s1_arr_set_checked_rc(own_p, idx, val_w, t_oob, 0)`.
    - Returns `.oob tOob` on null or out-of-bounds index.
    - When flat, non-elem-RC, and `rc == 1`: updates backing buffer in place;
      for `.tInt`, drops `old_w` (since `val_w` ownership is transferred via `rc_pass_live`).
    - Otherwise (shared `rc ≥ 2`, immortal, trie, or `elemRc`): allocates a fresh
      unique COW clone at `H.nextArr` (preserving the original object & buffer for aliases). -/
def rtArrSetCheckedRc (H : Heap) (ety : ElemTy) (ownP : Addr) (idx : Int)
    (valW : Int) (tOob : Int) : Heap × SetRes :=
  match H.arrs ownP with
  | none => (H, .oob tOob)
  | some obj =>
    if inBoundsInt idx obj.len then
      if metaIsFlatNonRc obj.metaFlags && obj.rc.isUnique then
        match obj.repr with
        | .flat dp xs =>
          let oldOpt := listGet xs idx.toNat
          let xs' := listSet xs idx.toNat valW
          let obj' := { obj with repr := .flat dp xs' }
          let H1 : Heap := {
            H with
            arrs := mapUpdate H.arrs ownP (some obj')
            bufs := mapUpdate H.bufs dp (some xs')
          }
          let H2 := match oldOpt with
            | some oldW => if ety == .tInt then heapIntDrop H1 oldW else H1
            | none => H1
          (H2, .ok ownP)
        | .trie xs =>
          -- Impossible under HeapWF since `metaIsFlatNonRc` implies flat repr.
          let xs' := listSet xs idx.toNat valW
          let newAddr := H.nextArr
          let newObj : ArrObj := { obj with rc := .live 1, repr := .trie xs' }
          let H1 : Heap := {
            H with
            arrs := mapUpdate H.arrs newAddr (some newObj)
            nextArr := H.nextArr + 1
          }
          (H1, .ok newAddr)
      else
        -- Slow COW clone path: allocate fresh flat or trie clone, decrement old rc if live.
        let xs' := listSet obj.repr.elems idx.toNat valW
        let oldObj' := { obj with rc := obj.rc.dec }
        let newAddr := H.nextArr
        match obj.repr with
        | .flat _ _ =>
          let newDp := H.nextBuf
          let newObj : ArrObj := {
            rc := .live 1
            metaFlags := obj.metaFlags
            len := obj.len
            cap := obj.cap
            repr := .flat newDp xs'
          }
          let H1 : Heap := {
            H with
            arrs := mapUpdate (mapUpdate H.arrs ownP (some oldObj')) newAddr (some newObj)
            bufs := mapUpdate H.bufs newDp (some xs')
            nextArr := H.nextArr + 1
            nextBuf := H.nextBuf + 1
          }
          (H1, .ok newAddr)
        | .trie _ =>
          let newObj : ArrObj := {
            rc := .live 1
            metaFlags := obj.metaFlags
            len := obj.len
            cap := obj.cap
            repr := .trie xs'
          }
          let H1 : Heap := {
            H with
            arrs := mapUpdate (mapUpdate H.arrs ownP (some oldObj')) newAddr (some newObj)
            nextArr := H.nextArr + 1
          }
          (H1, .ok newAddr)
    else
      (H, .oob tOob)

/-- Direct AST-to-Low-ZIR lowering mirroring `emit_fast_flat_arr_set`:
    - Fails closed to `rtArrSetCheckedRc` inside `@cryptosafe` or for non-fast-scalar `ety`.
    - Executes the 4-check guard chain:
      1. `ownP != 0`
      2. `(meta &&& 16392) == 16384` (`metaIsFlatNonRc`: `flat && !elem_rc`)
      3. `rc == 1` (`RcState.isUnique`)
      4. `0 ≤ idx < len` (`inBoundsInt`)
    - On the fast path: loads `data_p`, writes `valW` directly into `H.bufs data_p` at `idx.toNat`,
      and for `.tInt` loads `old_w` first and calls guarded `s1_int_drop(old_w)` (zero extra dup
      on `valW` because `valW` is already owned via `rc_pass_live`).
    - On any guard failure: falls back to `rtArrSetCheckedRc`. -/
def lowerFlatArrSet (cryptosafe : Bool) (H : Heap) (ety : ElemTy)
    (ownP : Addr) (idx : Int) (valW : Int) (tOob : Int) : Heap × SetRes :=
  if cryptosafe || !ety.isFastScalar then
    rtArrSetCheckedRc H ety ownP idx valW tOob
  else if ownP == 0 then
    rtArrSetCheckedRc H ety ownP idx valW tOob
  else
    match H.arrs ownP with
    | none => rtArrSetCheckedRc H ety ownP idx valW tOob
    | some obj =>
      if metaIsFlatNonRc obj.metaFlags && obj.rc.isUnique && inBoundsInt idx obj.len then
        match obj.repr with
        | .flat dp _ =>
          match H.bufs dp with
          | some buf =>
            let oldOpt := listGet buf idx.toNat
            let buf' := listSet buf idx.toNat valW
            let obj' := { obj with repr := .flat dp buf' }
            let H1 : Heap := {
              H with
              arrs := mapUpdate H.arrs ownP (some obj')
              bufs := mapUpdate H.bufs dp (some buf')
            }
            let H2 := match oldOpt with
              | some oldW => if ety == .tInt then heapIntDrop H1 oldW else H1
              | none => H1
            (H2, .ok ownP)
          | none => rtArrSetCheckedRc H ety ownP idx valW tOob
        | .trie _ => rtArrSetCheckedRc H ety ownP idx valW tOob
      else
        rtArrSetCheckedRc H ety ownP idx valW tOob

/-- Soundness of `emit_fast_flat_arr_set`: exact state-for-state equivalence between
    direct flat-array store lowering and `s1_arr_set_checked_rc` for every well-formed heap. -/
theorem lowerFlatArrSet_sound (cryptosafe : Bool) (H : Heap) (ety : ElemTy)
    (ownP : Addr) (idx : Int) (valW : Int) (tOob : Int) (hwf : HeapWF H) :
    lowerFlatArrSet cryptosafe H ety ownP idx valW tOob =
      rtArrSetCheckedRc H ety ownP idx valW tOob := by
  unfold lowerFlatArrSet
  by_cases hgate : cryptosafe || !ety.isFastScalar
  · simp [hgate]
  · simp only [hgate, Bool.false_eq_true, ↓reduceIte]
    by_cases hptr : ownP = 0
    · simp [hptr]
    · have hptrb : (ownP == 0) = false := beq_false_of_ne hptr
      simp only [hptrb, Bool.false_eq_true, ↓reduceIte]
      cases harr : H.arrs ownP with
      | none => rfl
      | some obj =>
        simp only []
        by_cases hguard : metaIsFlatNonRc obj.metaFlags && obj.rc.isUnique && inBoundsInt idx obj.len
        · simp only [hguard, ↓reduceIte]
          have h12 : (metaIsFlatNonRc obj.metaFlags && obj.rc.isUnique) = true :=
            (Bool.and_eq_true _ _).mp hguard |>.1
          have hbnd : inBoundsInt idx obj.len = true :=
            (Bool.and_eq_true _ _).mp hguard |>.2
          have hfnr : metaIsFlatNonRc obj.metaFlags = true := (Bool.and_eq_true _ _).mp h12 |>.1
          have hflat : metaIsFlat obj.metaFlags = true := (metaIsFlatNonRc_iff obj.metaFlags).mp hfnr |>.1
          have hcoh := hwf.repr_coherent ownP obj harr
          have hreprFlat : obj.repr.isFlat = true := hcoh.2.2.1.mp hflat
          cases hrepr : obj.repr with
          | trie xs =>
            simp [hrepr, ArrRepr.isFlat] at hreprFlat
          | flat dp xs =>
            have hbuf : H.bufs dp = some xs := (hcoh.2.2.2 dp xs hrepr).2.2
            simp only [hbuf]
            unfold rtArrSetCheckedRc
            simp [harr, hbnd, h12, hrepr]
        · simp only [hguard, Bool.false_eq_true, ↓reduceIte]

/-- `rtArrSetCheckedRc` preserves `HeapWF` (non-nullness, freshness, representation
    coherence, and backing-buffer disjointness). -/
theorem rtArrSetCheckedRc_preserves_wf (H : Heap) (ety : ElemTy) (ownP : Addr)
    (idx : Int) (valW : Int) (tOob : Int) (hwf : HeapWF H) :
    HeapWF (rtArrSetCheckedRc H ety ownP idx valW tOob).1 := by
  unfold rtArrSetCheckedRc
  cases harr : H.arrs ownP with
  | none => exact hwf
  | some obj =>
    have hownPos : ownP ≠ 0 := by
      intro h0; subst h0; rw [hwf.null_arr_none] at harr; cases harr
    have hownLt : ownP < H.nextArr := by
      by_cases hlt : ownP < H.nextArr
      · exact hlt
      · have hnone := hwf.arr_fresh ownP (Nat.le_of_not_lt hlt)
        rw [hnone] at harr; cases harr
    have hcoh := hwf.repr_coherent ownP obj harr
    by_cases hbnd : inBoundsInt idx obj.len = true
    · simp only [hbnd, ↓reduceIte]
      by_cases hfast : (metaIsFlatNonRc obj.metaFlags && obj.rc.isUnique) = true
      · simp only [hfast, ↓reduceIte]
        have hfnr : metaIsFlatNonRc obj.metaFlags = true := (Bool.and_eq_true _ _).mp hfast |>.1
        have hflat : metaIsFlat obj.metaFlags = true := (metaIsFlatNonRc_iff obj.metaFlags).mp hfnr |>.1
        have hreprFlat : obj.repr.isFlat = true := hcoh.2.2.1.mp hflat
        cases hrepr : obj.repr with
        | trie xs =>
          simp [hrepr, ArrRepr.isFlat] at hreprFlat
        | flat dp xs =>
          dsimp only
          have hdpProps := hcoh.2.2.2 dp xs hrepr
          have hdpPos : dp ≠ 0 := Nat.ne_of_gt hdpProps.1
          have hdpLt : dp < H.nextBuf := hdpProps.2.1
          let H1 : Heap := {
            H with
            arrs := mapUpdate H.arrs ownP (some { obj with repr := .flat dp (listSet xs idx.toNat valW) })
            bufs := mapUpdate H.bufs dp (some (listSet xs idx.toNat valW))
          }
          have hbaseWF : HeapWF H1 := {
            null_arr_none := by
              change mapUpdate H.arrs ownP _ 0 = none
              rw [mapUpdate_other _ _ _ _ (Ne.symm hownPos)]
              exact hwf.null_arr_none
            null_buf_none := by
              change mapUpdate H.bufs dp _ 0 = none
              rw [mapUpdate_other _ _ _ _ (Ne.symm hdpPos)]
              exact hwf.null_buf_none
            nextArr_pos := hwf.nextArr_pos
            nextBuf_pos := hwf.nextBuf_pos
            arr_fresh := by
              intro a ha
              change H.nextArr ≤ a at ha
              change mapUpdate H.arrs ownP _ a = none
              have hne : a ≠ ownP := Nat.ne_of_gt (Nat.lt_of_lt_of_le hownLt ha)
              rw [mapUpdate_other _ _ _ _ hne]
              exact hwf.arr_fresh a ha
            buf_fresh := by
              intro d hd
              change H.nextBuf ≤ d at hd
              change mapUpdate H.bufs dp _ d = none
              have hne : d ≠ dp := Nat.ne_of_gt (Nat.lt_of_lt_of_le hdpLt hd)
              rw [mapUpdate_other _ _ _ _ hne]
              exact hwf.buf_fresh d hd
            repr_coherent := by
              intro a o ha
              change mapUpdate H.arrs ownP _ a = some o at ha
              by_cases hao : a = ownP
              · subst hao
                rw [mapUpdate_same] at ha
                injection ha with ho
                subst ho
                refine ⟨?_, hcoh.2.1, ?_, ?_⟩
                · simp only [ArrRepr.elems, listSet_length]
                  have := hcoh.1; rw [hrepr] at this; exact this
                · simp [ArrRepr.isFlat, hflat]
                · intro dp' xs' hEq
                  injection hEq with hdp' hxs'
                  subst hdp'; subst hxs'
                  exact ⟨hdpProps.1, hdpProps.2.1, mapUpdate_same _ _ _⟩
              · rw [mapUpdate_other _ _ _ _ hao] at ha
                have hcoha := hwf.repr_coherent a o ha
                refine ⟨hcoha.1, hcoha.2.1, hcoha.2.2.1, ?_⟩
                intro dp' xs' hrepa
                have hdp' := hcoha.2.2.2 dp' xs' hrepa
                have hdpNe : dp' ≠ dp :=
                  hwf.buf_disjoint a ownP o obj dp' dp xs' xs ha harr hrepa hrepr hao
                exact ⟨hdp'.1, hdp'.2.1, by
                  change mapUpdate H.bufs dp _ dp' = some xs'
                  rw [mapUpdate_other _ _ _ _ hdpNe]; exact hdp'.2.2⟩
            buf_disjoint := by
              intro a1 a2 o1 o2 dp1 dp2 xs1 xs2 h1 h2 hr1 hr2 hne
              change mapUpdate H.arrs ownP _ a1 = some o1 at h1
              change mapUpdate H.arrs ownP _ a2 = some o2 at h2
              by_cases ha1 : a1 = ownP
              · subst ha1
                rw [mapUpdate_same] at h1
                injection h1 with ho1; subst ho1
                injection hr1 with hdp1 _; subst hdp1
                rw [mapUpdate_other _ _ _ _ (Ne.symm hne)] at h2
                exact hwf.buf_disjoint a1 a2 obj o2 dp dp2 xs xs2 harr h2 hrepr hr2 hne
              · rw [mapUpdate_other _ _ _ _ ha1] at h1
                by_cases ha2 : a2 = ownP
                · subst ha2
                  rw [mapUpdate_same] at h2
                  injection h2 with ho2; subst ho2
                  injection hr2 with hdp2 _; subst hdp2
                  exact hwf.buf_disjoint a1 a2 o1 obj dp1 dp xs1 xs h1 harr hr1 hrepr hne
                · rw [mapUpdate_other _ _ _ _ ha2] at h2
                  exact hwf.buf_disjoint a1 a2 o1 o2 dp1 dp2 xs1 xs2 h1 h2 hr1 hr2 hne
          }
          cases listGet xs idx.toNat with
          | none => exact hbaseWF
          | some oldW =>
            dsimp only
            split
            · exact heapIntDrop_preserves_wf H1 oldW hbaseWF
            · exact hbaseWF
      · simp only [hfast, Bool.false_eq_true, ↓reduceIte]
        have hnewArrPos : H.nextArr ≠ 0 := Nat.ne_of_gt hwf.nextArr_pos
        have hnewBufPos : H.nextBuf ≠ 0 := Nat.ne_of_gt hwf.nextBuf_pos
        cases hrepr : obj.repr with
        | flat dp xs =>
          dsimp only
          exact {
            null_arr_none := by
              change mapUpdate (mapUpdate H.arrs ownP _) H.nextArr _ 0 = none
              rw [mapUpdate_other _ _ _ _ (Ne.symm hnewArrPos)]
              rw [mapUpdate_other _ _ _ _ (Ne.symm hownPos)]
              exact hwf.null_arr_none
            null_buf_none := by
              change mapUpdate H.bufs H.nextBuf _ 0 = none
              rw [mapUpdate_other _ _ _ _ (Ne.symm hnewBufPos)]
              exact hwf.null_buf_none
            nextArr_pos := Nat.succ_pos _
            nextBuf_pos := Nat.succ_pos _
            arr_fresh := by
              intro a ha
              change H.nextArr + 1 ≤ a at ha
              change mapUpdate (mapUpdate H.arrs ownP _) H.nextArr _ a = none
              have hne1 : a ≠ H.nextArr := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ha)
              have hne2 : a ≠ ownP := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_trans hownLt (Nat.lt_succ_self _)) ha)
              rw [mapUpdate_other _ _ _ _ hne1, mapUpdate_other _ _ _ _ hne2]
              exact hwf.arr_fresh a (Nat.le_of_succ_le ha)
            buf_fresh := by
              intro d hd
              change H.nextBuf + 1 ≤ d at hd
              change mapUpdate H.bufs H.nextBuf _ d = none
              have hne : d ≠ H.nextBuf := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hd)
              rw [mapUpdate_other _ _ _ _ hne]
              exact hwf.buf_fresh d (Nat.le_of_succ_le hd)
            repr_coherent := by
              intro a o ha
              change mapUpdate (mapUpdate H.arrs ownP _) H.nextArr _ a = some o at ha
              by_cases han : a = H.nextArr
              · subst han
                rw [mapUpdate_same] at ha
                injection ha with ho; subst ho
                refine ⟨?_, hcoh.2.1, ?_, ?_⟩
                · simp only [ArrRepr.elems, listSet_length]
                  have := hcoh.1; rw [hrepr] at this; exact this
                · have hfl : metaIsFlat obj.metaFlags = true :=
                    hcoh.2.2.1.mpr (by rw [hrepr]; rfl)
                  simp [ArrRepr.isFlat, hfl]
                · intro dp' xs' hEq
                  injection hEq with hdp' hxs'
                  subst hdp'; subst hxs'
                  exact ⟨hwf.nextBuf_pos, Nat.lt_succ_self _, mapUpdate_same _ _ _⟩
              · rw [mapUpdate_other _ _ _ _ han] at ha
                by_cases hao : a = ownP
                · subst hao
                  rw [mapUpdate_same] at ha
                  injection ha with ho; subst ho
                  refine ⟨by simpa [hrepr] using hcoh.1, hcoh.2.1, by simpa [hrepr] using hcoh.2.2.1, ?_⟩
                  intro dp' xs' hrepa
                  have hdp' := hcoh.2.2.2 dp' xs' (by simpa [hrepr] using hrepa)
                  have hneBuf : dp' ≠ H.nextBuf := Nat.ne_of_lt hdp'.2.1
                  exact ⟨hdp'.1, Nat.lt_succ_of_lt hdp'.2.1, by
                    change mapUpdate H.bufs H.nextBuf _ dp' = some xs'
                    rw [mapUpdate_other _ _ _ _ hneBuf]; exact hdp'.2.2⟩
                · rw [mapUpdate_other _ _ _ _ hao] at ha
                  have hcoha := hwf.repr_coherent a o ha
                  refine ⟨hcoha.1, hcoha.2.1, hcoha.2.2.1, ?_⟩
                  intro dp' xs' hrepa
                  have hdp' := hcoha.2.2.2 dp' xs' hrepa
                  have hneBuf : dp' ≠ H.nextBuf := Nat.ne_of_lt hdp'.2.1
                  exact ⟨hdp'.1, Nat.lt_succ_of_lt hdp'.2.1, by
                    change mapUpdate H.bufs H.nextBuf _ dp' = some xs'
                    rw [mapUpdate_other _ _ _ _ hneBuf]; exact hdp'.2.2⟩
            buf_disjoint := by
              intro a1 a2 o1 o2 dp1 dp2 xs1 xs2 h1 h2 hr1 hr2 hne
              change mapUpdate (mapUpdate H.arrs ownP _) H.nextArr _ a1 = some o1 at h1
              change mapUpdate (mapUpdate H.arrs ownP _) H.nextArr _ a2 = some o2 at h2
              by_cases ha1 : a1 = H.nextArr
              · subst ha1
                rw [mapUpdate_same] at h1
                injection h1 with ho1; subst ho1
                injection hr1 with hdp1 _; subst hdp1
                rw [mapUpdate_other _ _ _ _ (Ne.symm hne)] at h2
                by_cases ha2 : a2 = ownP
                · subst ha2
                  rw [mapUpdate_same] at h2
                  injection h2 with ho2; subst ho2
                  have hlt := (hcoh.2.2.2 dp2 xs2 (by simpa [hrepr] using hr2)).2.1
                  exact Nat.ne_of_gt hlt
                · rw [mapUpdate_other _ _ _ _ ha2] at h2
                  have hlt := ((hwf.repr_coherent a2 o2 h2).2.2.2 dp2 xs2 hr2).2.1
                  exact Nat.ne_of_gt hlt
              · rw [mapUpdate_other _ _ _ _ ha1] at h1
                by_cases ha2 : a2 = H.nextArr
                · subst ha2
                  rw [mapUpdate_same] at h2
                  injection h2 with ho2; subst ho2
                  injection hr2 with hdp2 _; subst hdp2
                  by_cases ha1o : a1 = ownP
                  · subst ha1o
                    rw [mapUpdate_same] at h1
                    injection h1 with ho1; subst ho1
                    have hlt := (hcoh.2.2.2 dp1 xs1 (by simpa [hrepr] using hr1)).2.1
                    exact Nat.ne_of_lt hlt
                  · rw [mapUpdate_other _ _ _ _ ha1o] at h1
                    have hlt := ((hwf.repr_coherent a1 o1 h1).2.2.2 dp1 xs1 hr1).2.1
                    exact Nat.ne_of_lt hlt
                · rw [mapUpdate_other _ _ _ _ ha2] at h2
                  by_cases ha1o : a1 = ownP
                  · subst ha1o
                    rw [mapUpdate_same] at h1
                    injection h1 with ho1; subst ho1
                    rw [mapUpdate_other _ _ _ _ (Ne.symm hne)] at h2
                    exact hwf.buf_disjoint a1 a2 obj o2 dp1 dp2 xs1 xs2 harr h2 (by simpa [hrepr] using hr1) hr2 hne
                  · rw [mapUpdate_other _ _ _ _ ha1o] at h1
                    by_cases ha2o : a2 = ownP
                    · subst ha2o
                      rw [mapUpdate_same] at h2
                      injection h2 with ho2; subst ho2
                      exact hwf.buf_disjoint a1 a2 o1 obj dp1 dp2 xs1 xs2 h1 harr hr1 (by simpa [hrepr] using hr2) hne
                    · rw [mapUpdate_other _ _ _ _ ha2o] at h2
                      exact hwf.buf_disjoint a1 a2 o1 o2 dp1 dp2 xs1 xs2 h1 h2 hr1 hr2 hne
          }
        | trie xs =>
          dsimp only
          exact {
            null_arr_none := by
              change mapUpdate (mapUpdate H.arrs ownP _) H.nextArr _ 0 = none
              rw [mapUpdate_other _ _ _ _ (Ne.symm hnewArrPos)]
              rw [mapUpdate_other _ _ _ _ (Ne.symm hownPos)]
              exact hwf.null_arr_none
            null_buf_none := hwf.null_buf_none
            nextArr_pos := Nat.succ_pos _
            nextBuf_pos := hwf.nextBuf_pos
            arr_fresh := by
              intro a ha
              change H.nextArr + 1 ≤ a at ha
              change mapUpdate (mapUpdate H.arrs ownP _) H.nextArr _ a = none
              have hne1 : a ≠ H.nextArr := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ha)
              have hne2 : a ≠ ownP := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_trans hownLt (Nat.lt_succ_self _)) ha)
              rw [mapUpdate_other _ _ _ _ hne1, mapUpdate_other _ _ _ _ hne2]
              exact hwf.arr_fresh a (Nat.le_of_succ_le ha)
            buf_fresh := hwf.buf_fresh
            repr_coherent := by
              intro a o ha
              change mapUpdate (mapUpdate H.arrs ownP _) H.nextArr _ a = some o at ha
              by_cases han : a = H.nextArr
              · subst han
                rw [mapUpdate_same] at ha
                injection ha with ho; subst ho
                refine ⟨?_, hcoh.2.1, ?_, ?_⟩
                · simp only [ArrRepr.elems, listSet_length]
                  have := hcoh.1; rw [hrepr] at this; exact this
                · have hnf : metaIsFlat obj.metaFlags = false := by
                    cases hmf : metaIsFlat obj.metaFlags
                    · rfl
                    · have := hcoh.2.2.1.mp hmf; rw [hrepr] at this; simp [ArrRepr.isFlat] at this
                  simp [ArrRepr.isFlat, hnf]
                · intro dp' xs' hEq; cases hEq
              · rw [mapUpdate_other _ _ _ _ han] at ha
                by_cases hao : a = ownP
                · subst hao
                  rw [mapUpdate_same] at ha
                  injection ha with ho; subst ho
                  refine ⟨by simpa [hrepr] using hcoh.1, hcoh.2.1, by simpa [hrepr] using hcoh.2.2.1, ?_⟩
                  intro dp' xs' hrepa
                  simp at hrepa
                · rw [mapUpdate_other _ _ _ _ hao] at ha
                  exact hwf.repr_coherent a o ha
            buf_disjoint := by
              intro a1 a2 o1 o2 dp1 dp2 xs1 xs2 h1 h2 hr1 hr2 hne
              change mapUpdate (mapUpdate H.arrs ownP _) H.nextArr _ a1 = some o1 at h1
              change mapUpdate (mapUpdate H.arrs ownP _) H.nextArr _ a2 = some o2 at h2
              by_cases ha1 : a1 = H.nextArr
              · subst ha1; rw [mapUpdate_same] at h1; injection h1 with ho1; subst ho1; cases hr1
              · rw [mapUpdate_other _ _ _ _ ha1] at h1
                by_cases ha2 : a2 = H.nextArr
                · subst ha2; rw [mapUpdate_same] at h2; injection h2 with ho2; subst ho2; cases hr2
                · rw [mapUpdate_other _ _ _ _ ha2] at h2
                  by_cases ha1o : a1 = ownP
                  · subst ha1o
                    rw [mapUpdate_same] at h1
                    injection h1 with ho1; subst ho1
                    rw [mapUpdate_other _ _ _ _ (Ne.symm hne)] at h2
                    simp at hr1
                  · rw [mapUpdate_other _ _ _ _ ha1o] at h1
                    by_cases ha2o : a2 = ownP
                    · subst ha2o
                      rw [mapUpdate_same] at h2
                      injection h2 with ho2; subst ho2
                      simp at hr2
                    · rw [mapUpdate_other _ _ _ _ ha2o] at h2
                      exact hwf.buf_disjoint a1 a2 o1 o2 dp1 dp2 xs1 xs2 h1 h2 hr1 hr2 hne
          }
    · simp only [hbnd, Bool.false_eq_true, ↓reduceIte]
      exact hwf

theorem lowerFlatArrSet_preserves_wf (cryptosafe : Bool) (H : Heap) (ety : ElemTy)
    (ownP : Addr) (idx : Int) (valW : Int) (tOob : Int) (hwf : HeapWF H) :
    HeapWF (lowerFlatArrSet cryptosafe H ety ownP idx valW tOob).1 := by
  rw [lowerFlatArrSet_sound cryptosafe H ety ownP idx valW tOob hwf]
  exact rtArrSetCheckedRc_preserves_wf H ety ownP idx valW tOob hwf

/-- Frame theorem: mutating `ownP` via `lowerFlatArrSet` leaves every other live array
    `otherP ≠ ownP` (with `otherP < H.nextArr`) completely untouched in both header and
    backing data buffer. -/
theorem lowerFlatArrSet_preserves_other_arr (cryptosafe : Bool) (H : Heap) (ety : ElemTy)
    (ownP otherP : Addr) (idx : Int) (valW : Int) (tOob : Int) (hwf : HeapWF H)
    (hne : otherP ≠ ownP) (hlt : otherP < H.nextArr) :
    let H' := (lowerFlatArrSet cryptosafe H ety ownP idx valW tOob).1
    H'.arrs otherP = H.arrs otherP ∧
    (∀ obj dp xs, H.arrs otherP = some obj → obj.repr = .flat dp xs →
      H'.bufs dp = H.bufs dp) := by
  dsimp only
  rw [lowerFlatArrSet_sound cryptosafe H ety ownP idx valW tOob hwf]
  unfold rtArrSetCheckedRc
  cases harr : H.arrs ownP with
  | none => exact ⟨rfl, fun _ _ _ _ _ => rfl⟩
  | some obj =>
    by_cases hbnd : inBoundsInt idx obj.len = true
    · simp only [hbnd, ↓reduceIte]
      by_cases hfast : (metaIsFlatNonRc obj.metaFlags && obj.rc.isUnique) = true
      · simp only [hfast, ↓reduceIte]
        have hfnr : metaIsFlatNonRc obj.metaFlags = true := (Bool.and_eq_true _ _).mp hfast |>.1
        have hflat : metaIsFlat obj.metaFlags = true := (metaIsFlatNonRc_iff obj.metaFlags).mp hfnr |>.1
        have hcoh := hwf.repr_coherent ownP obj harr
        have hreprFlat : obj.repr.isFlat = true := hcoh.2.2.1.mp hflat
        cases hrepr : obj.repr with
        | trie xs => simp [hrepr, ArrRepr.isFlat] at hreprFlat
        | flat dp xs =>
          dsimp only
          constructor
          · cases listGet xs idx.toNat with
            | none => exact mapUpdate_other _ _ _ _ hne
            | some oldW =>
              dsimp only
              split
              · rw [heapIntDrop_preserves_arrs]; exact mapUpdate_other _ _ _ _ hne
              · exact mapUpdate_other _ _ _ _ hne
          · intro o2 dp2 xs2 ho2 hr2
            have hdpNe : dp2 ≠ dp :=
              hwf.buf_disjoint otherP ownP o2 obj dp2 dp xs2 xs ho2 harr hr2 hrepr hne
            cases listGet xs idx.toNat with
            | none => exact mapUpdate_other _ _ _ _ hdpNe
            | some oldW =>
              dsimp only
              split
              · rw [heapIntDrop_preserves_bufs]; exact mapUpdate_other _ _ _ _ hdpNe
              · exact mapUpdate_other _ _ _ _ hdpNe
      · simp only [hfast, Bool.false_eq_true, ↓reduceIte]
        have hneNew : otherP ≠ H.nextArr := Nat.ne_of_lt hlt
        cases hrepr : obj.repr with
        | flat dp xs =>
          dsimp only
          refine ⟨by rw [mapUpdate_other _ _ _ _ hneNew, mapUpdate_other _ _ _ _ hne], ?_⟩
          intro o2 dp2 xs2 ho2 hr2
          have hdpLt : dp2 < H.nextBuf := ((hwf.repr_coherent otherP o2 ho2).2.2.2 dp2 xs2 hr2).2.1
          exact mapUpdate_other _ _ _ _ (Nat.ne_of_lt hdpLt)
        | trie xs =>
          dsimp only
          exact ⟨by rw [mapUpdate_other _ _ _ _ hneNew, mapUpdate_other _ _ _ _ hne],
                 fun _ _ _ _ _ => rfl⟩
    · simp only [hbnd, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, fun _ _ _ _ _ => trivial⟩

/-- Zero-allocation theorem: when `ownP` satisfies all 4 fast-path guards
    (`flat && !elem_rc`, `rc == 1`, `inBounds`), `lowerFlatArrSet` updates `ownP`
    strictly in place with zero heap or buffer allocation and returns `.ok ownP`. -/
theorem lowerFlatArrSet_unique_inplace_no_alloc (cryptosafe : Bool) (H : Heap) (ety : ElemTy)
    (ownP : Addr) (obj : ArrObj) (idx : Int) (valW : Int) (tOob : Int) (hwf : HeapWF H)
    (harr : H.arrs ownP = some obj)
    (hfnr : metaIsFlatNonRc obj.metaFlags = true)
    (huniq : obj.rc = .live 1)
    (hbnd : inBoundsInt idx obj.len = true) :
    let res := lowerFlatArrSet cryptosafe H ety ownP idx valW tOob
    res.2 = .ok ownP ∧ res.1.nextArr = H.nextArr ∧ res.1.nextBuf = H.nextBuf := by
  dsimp only
  rw [lowerFlatArrSet_sound cryptosafe H ety ownP idx valW tOob hwf]
  unfold rtArrSetCheckedRc
  have hflat : metaIsFlat obj.metaFlags = true := (metaIsFlatNonRc_iff obj.metaFlags).mp hfnr |>.1
  have hcoh := hwf.repr_coherent ownP obj harr
  have hreprFlat : obj.repr.isFlat = true := hcoh.2.2.1.mp hflat
  have hu : obj.rc.isUnique = true := (RcState.isUnique_iff _).mpr huniq
  cases hrepr : obj.repr with
  | trie xs => simp [hrepr, ArrRepr.isFlat] at hreprFlat
  | flat dp xs =>
    simp only [harr, hbnd, hfnr, hu, Bool.and_self, ↓reduceIte, hrepr]
    refine ⟨trivial, ?_, ?_⟩
    · cases listGet xs idx.toNat with
      | none => rfl
      | some oldW =>
        dsimp only
        by_cases hty : (ety == .tInt) = true
        · simp only [hty, ↓reduceIte]; unfold heapIntDrop; split <;> rfl
        · simp only [hty, Bool.false_eq_true, ↓reduceIte]
    · cases listGet xs idx.toNat with
      | none => rfl
      | some oldW =>
        dsimp only
        by_cases hty : (ety == .tInt) = true
        · simp only [hty, ↓reduceIte]; unfold heapIntDrop; split <;> rfl
        · simp only [hty, Bool.false_eq_true, ↓reduceIte]

/-- Shared-alias preservation theorem: when `rc = .live (n + 2)` (`rc ≥ 2`),
    `lowerFlatArrSet` takes the COW slow path, returns a fresh address `H.nextArr ≠ ownP`,
    and preserves the original buffer contents of `ownP` verbatim for all aliases. -/
theorem lowerFlatArrSet_shared_preserves_alias (cryptosafe : Bool) (H : Heap) (ety : ElemTy)
    (ownP : Addr) (obj : ArrObj) (dp : DataPtr) (xs : List Int) (n : Nat)
    (idx : Int) (valW : Int) (tOob : Int) (hwf : HeapWF H)
    (harr : H.arrs ownP = some obj)
    (hrc : obj.rc = .live (n + 2))
    (hrepr : obj.repr = .flat dp xs)
    (hbnd : inBoundsInt idx obj.len = true) :
    let res := lowerFlatArrSet cryptosafe H ety ownP idx valW tOob
    res.2 = .ok H.nextArr ∧ res.1.bufs dp = some xs := by
  dsimp only
  rw [lowerFlatArrSet_sound cryptosafe H ety ownP idx valW tOob hwf]
  unfold rtArrSetCheckedRc
  have hnotu : obj.rc.isUnique = false := by rw [hrc]; rfl
  have hdpProps := (hwf.repr_coherent ownP obj harr).2.2.2 dp xs hrepr
  have hneBuf : dp ≠ H.nextBuf := Nat.ne_of_lt hdpProps.2.1
  simp only [harr, hbnd, hnotu, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hrepr]
  exact ⟨trivial, by rw [mapUpdate_other _ _ _ _ hneBuf]; exact hdpProps.2.2⟩

/-- Exact Perceus BigInt RC balance on direct unique flat-array store:
    for `.tInt` overwriting a boxed BigInt `oldW` with `bigintActive = true`,
    `intRc (bigIntId oldW)` decrements by `1` (exact drop of overwritten slot;
    `valW` ownership is transferred without an extra dup). -/
theorem lowerFlatArrSet_int_rc_balance (cryptosafe : Bool) (H : Heap) (ownP : Addr)
    (obj : ArrObj) (dp : DataPtr) (xs : List Int) (idx : Int) (oldW valW tOob : Int)
    (hwf : HeapWF H)
    (harr : H.arrs ownP = some obj)
    (hfnr : metaIsFlatNonRc obj.metaFlags = true)
    (huniq : obj.rc = .live 1)
    (hrepr : obj.repr = .flat dp xs)
    (hbnd : inBoundsInt idx obj.len = true)
    (hold : listGet xs idx.toNat = some oldW)
    (hact : H.bigintActive = true)
    (hbi : isBigIntWord oldW = true) :
    let H' := (lowerFlatArrSet cryptosafe H .tInt ownP idx valW tOob).1
    H'.intRc (bigIntId oldW) = H.intRc (bigIntId oldW) - 1 ∧
    ∀ id, id ≠ bigIntId oldW → H'.intRc id = H.intRc id := by
  dsimp only
  rw [lowerFlatArrSet_sound cryptosafe H .tInt ownP idx valW tOob hwf]
  unfold rtArrSetCheckedRc
  have hu : obj.rc.isUnique = true := (RcState.isUnique_iff _).mpr huniq
  simp only [harr, hbnd, hfnr, hu, Bool.and_self, ↓reduceIte, hrepr, hold, beq_self_eq_true]
  unfold heapIntDrop
  simp only [hact, hbi, Bool.and_self, ↓reduceIte]
  exact ⟨mapUpdate_same _ _ _, fun id hne => mapUpdate_other _ _ _ _ hne⟩


/-! ============================================================================
    Part 4: Counted-Loop Preheader Bound Guard & `while`-Conjunct Hoisting
    ============================================================================ -/

/-- Specification of a counted-loop preheader bound guard mirroring
    `emit_counted_bound_guard_mode` in `lower_loop_arr_helpers.zed`. -/
structure CountedBoundSpec where
  lo : Nat
  hi : Int
  isInc : Bool
  isBigInt : Bool
  deriving DecidableEq, Repr

/-- Evaluates the guarded effective exclusive upper bound emitted by
    `emit_counted_bound_guard_mode(v_lo, v_bound, trusted=false, is_inc)` for
    non-negative `lo`:
    - Fast path (`!isBigInt ∧ 0 ≤ hi ∧ hi < lim` where `lim = MAX_COUNTED_MASK` if `isInc`
      else `MAX_COUNTED_BOUND`): returns `hi + 1` (inclusive) or `hi` (exclusive).
    - Slow path: returns `MAX_COUNTED_BOUND` if `lo < hi` (or `lo ≤ hi` if `isInc`),
      otherwise `lo` (zero-trip exit). -/
def evalBoundGuard (spec : CountedBoundSpec) : Nat :=
  let lim : Nat := if spec.isInc then MAX_COUNTED_MASK else MAX_COUNTED_BOUND
  if !spec.isBigInt && (0 ≤ spec.hi) && (spec.hi.toNat < lim) then
    if spec.isInc then spec.hi.toNat + 1 else spec.hi.toNat
  else
    let hasIt : Bool :=
      if spec.isInc then (spec.lo : Int) ≤ spec.hi else (spec.lo : Int) < spec.hi
    if hasIt then MAX_COUNTED_BOUND else spec.lo

/-- Range-cap invariant: for any `lo ≤ MAX_COUNTED_BOUND`, the guarded preheader
    bound is always `≤ MAX_COUNTED_BOUND` (`1 << 40`), enabling downstream
    `ir_opt_int_range` proofs without 64-bit overflow. -/
theorem evalBoundGuard_le_max (spec : CountedBoundSpec)
    (hlo : spec.lo ≤ MAX_COUNTED_BOUND) :
    evalBoundGuard spec ≤ MAX_COUNTED_BOUND := by
  unfold evalBoundGuard
  dsimp only
  by_cases hfast : (!spec.isBigInt && decide (0 ≤ spec.hi) &&
      decide (spec.hi.toNat < if spec.isInc then MAX_COUNTED_MASK else MAX_COUNTED_BOUND)) = true
  · rw [hfast]; simp only [↓reduceIte]
    have hlt : spec.hi.toNat < (if spec.isInc then MAX_COUNTED_MASK else MAX_COUNTED_BOUND) :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp hfast |>.2)
    cases hinc : spec.isInc
    · simp only [hinc, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      exact Nat.le_of_lt hlt
    · simp only [hinc, ↓reduceIte] at hlt ⊢
      have hsucc : MAX_COUNTED_MASK + 1 = MAX_COUNTED_BOUND := max_counted_mask_succ
      omega
  · simp only [hfast, Bool.false_eq_true, ↓reduceIte]
    by_cases hit : (if spec.isInc then decide ((spec.lo : Int) ≤ spec.hi) else decide ((spec.lo : Int) < spec.hi)) = true
    · simp only [hit, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hit, Bool.false_eq_true, ↓reduceIte]; exact hlo

/-- Exact trip-condition equivalence below the `1 << 40` cap: when `hi` is a
    non-BigInt non-negative scalar below the guard limit, `i < evalBoundGuard spec`
    holds iff the original AST comparison (`i ≤ hi` for inclusive, `i < hi` for
    exclusive) holds. -/
theorem evalBoundGuard_exact_equiv (spec : CountedBoundSpec) (i : Nat)
    (hnb : spec.isBigInt = false)
    (hnn : 0 ≤ spec.hi)
    (hlt : spec.hi.toNat < (if spec.isInc then MAX_COUNTED_MASK else MAX_COUNTED_BOUND)) :
    i < evalBoundGuard spec ↔
      (if spec.isInc then (i : Int) ≤ spec.hi else (i : Int) < spec.hi) := by
  unfold evalBoundGuard
  have hcond : (!spec.isBigInt && decide (0 ≤ spec.hi) && decide (spec.hi.toNat < (if spec.isInc then MAX_COUNTED_MASK else MAX_COUNTED_BOUND))) = true := by
    simp [hnb, hnn, hlt]
  dsimp only
  rw [hcond]
  simp only [↓reduceIte]
  cases spec.isInc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- AST `while`-condition conjuncts recognized by `classify_while_conjunct` in
    `lower_loop_arr_helpers.zed`. -/
inductive WhileConjunct where
  | stepLt (hi : Nat) : WhileConjunct
  | stepLe (hi : Nat) : WhileConjunct
  | stepOffLt (off hi : Nat) : WhileConjunct
  | stepGeZero : WhileConjunct
  | invGuard (b : Bool) : WhileConjunct
  deriving DecidableEq, Repr

/-- Exact source AST semantics of a single `while` conjunct at induction index `i`. -/
def evalConjunct (c : WhileConjunct) (i : Nat) : Bool :=
  match c with
  | .stepLt hi => decide (i < hi)
  | .stepLe hi => decide (i ≤ hi)
  | .stepOffLt off hi => decide (i + off < hi)
  | .stepGeZero => true
  | .invGuard b => b

/-- Exact source AST semantics of a conjunction of `while` clauses at index `i`. -/
def evalConjuncts : List WhileConjunct → Nat → Bool
  | [], _ => true
  | c :: cs, i => evalConjunct c i && evalConjuncts cs i

/-- Accumulator state of `try_hoist_counted_while_ext` while folding conjuncts. -/
structure HoistAcc where
  hasBound : Bool
  bnd : Nat
  grd : Bool
  deriving DecidableEq, Repr

/-- Single fold step mirroring `try_hoist_counted_while_ext`:
    - `stepLt hi` → min-fold `hi`
    - `stepLe hi` → min-fold `hi + 1`
    - `stepOffLt off hi` → min-fold `hi - off` (saturating at `0`)
    - `stepGeZero` → tautology (unchanged)
    - `invGuard b` → AND-fold `b` -/
def hoistStep (acc : HoistAcc) (c : WhileConjunct) : HoistAcc :=
  match c with
  | .stepLt hi =>
    { acc with hasBound := true, bnd := if acc.hasBound then min acc.bnd hi else hi }
  | .stepLe hi =>
    let b := hi + 1
    { acc with hasBound := true, bnd := if acc.hasBound then min acc.bnd b else b }
  | .stepOffLt off hi =>
    let b := hi - off
    { acc with hasBound := true, bnd := if acc.hasBound then min acc.bnd b else b }
  | .stepGeZero => acc
  | .invGuard b => { acc with grd := acc.grd && b }

/-- Hoists a list of `while` conjuncts into one canonical exclusive preheader bound,
    gated off inside `@cryptosafe`. -/
def hoistConjuncts (cryptosafe : Bool) (cs : List WhileConjunct) : Option Nat :=
  if cryptosafe then none
  else
    let init : HoistAcc := { hasBound := false, bnd := 0, grd := true }
    let res := cs.foldl hoistStep init
    if !res.hasBound then none
    else some (if res.grd then res.bnd else 0)

/-- Semantics of a `HoistAcc` evaluated at index `i`. -/
def evalHoistAcc (acc : HoistAcc) (i : Nat) : Bool :=
  acc.grd && (if acc.hasBound then decide (i < acc.bnd) else true)

theorem hoistStep_equiv (acc : HoistAcc) (c : WhileConjunct) (i : Nat) :
    evalHoistAcc (hoistStep acc c) i = (evalHoistAcc acc i && evalConjunct c i) := by
  unfold evalHoistAcc hoistStep evalConjunct
  cases c with
  | stepLt hi =>
    cases acc.hasBound <;> cases acc.grd <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
    · by_cases h1 : i < acc.bnd <;> by_cases h2 : i < hi <;> simp [h1, h2] <;> omega
  | stepLe hi =>
    cases acc.hasBound <;> cases acc.grd <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
    · by_cases h1 : i < hi + 1 <;> by_cases h2 : i ≤ hi <;> simp [h1, h2] <;> omega
    · by_cases h1 : i < acc.bnd <;> by_cases h2 : i ≤ hi <;> simp [h1, h2] <;> omega
  | stepOffLt off hi =>
    cases acc.hasBound <;> cases acc.grd <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
    · by_cases h1 : i < hi - off <;> by_cases h2 : i + off < hi <;> simp [h1, h2] <;> omega
    · by_cases h1 : i < acc.bnd <;> by_cases h2 : i + off < hi <;> simp [h1, h2] <;> omega
  | stepGeZero =>
    simp [Bool.and_true]
  | invGuard b =>
    cases acc.grd <;> cases b <;> cases acc.hasBound <;> simp

theorem hoistFoldl_equiv (cs : List WhileConjunct) (acc : HoistAcc) (i : Nat) :
    evalHoistAcc (cs.foldl hoistStep acc) i = (evalHoistAcc acc i && evalConjuncts cs i) := by
  induction cs generalizing acc with
  | nil => simp [evalConjuncts]
  | cons c cs ih =>
    simp only [List.foldl_cons, evalConjuncts]
    rw [ih (hoistStep acc c), hoistStep_equiv acc c i, Bool.and_assoc]

/-- Master soundness theorem for `try_hoist_counted_while_ext`: whenever a conjunction
    of `while` clauses hoists to a single canonical preheader bound `effBnd`, the
    single comparison `i < effBnd` is logically equivalent to evaluating the entire
    conjunction at every index `i : Nat`. -/
theorem hoistConjuncts_sound (cs : List WhileConjunct) (effBnd : Nat)
    (h : hoistConjuncts false cs = some effBnd) (i : Nat) :
    decide (i < effBnd) = evalConjuncts cs i := by
  unfold hoistConjuncts at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  generalize hres : cs.foldl hoistStep { hasBound := false, bnd := 0, grd := true } = res at h
  cases hhb : res.hasBound
  · simp [hhb] at h
  · simp only [hhb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    have heq := hoistFoldl_equiv cs { hasBound := false, bnd := 0, grd := true } i
    rw [hres] at heq
    unfold evalHoistAcc at heq
    simp only [hhb, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at heq
    rw [← heq, ← h]
    cases res.grd <;> simp

theorem hoistConjuncts_cryptosafe_none (cs : List WhileConjunct) :
    hoistConjuncts true cs = none := by
  simp [hoistConjuncts]

/-! ============================================================================
    Part 5: Loop-Preheader `arr->len`/`arr->data` Hoisting & Inductive Simulation
    ============================================================================ -/

/-- Preheader snapshot hoisted once before a `for x in arr` / counted `loop` begins
    (mirrors `step_for_iter_val` + `emit_for_iter_flat_preheader` in `lower_for.zed`
    and `lower_loop_arr_helpers.zed`). -/
structure ForPreheader where
  lenV : Nat
  isFlat : Bool
  dataP : DataPtr
  deriving DecidableEq, Repr

/-- Computes the loop-preheader `arr->len`, `is_flat`, and `arr->data` snapshot once
    before entering the loop header. -/
def hoistForPreheader (cryptosafe : Bool) (H : Heap) (ety : ElemTy) (ptr : Addr) :
    Option ForPreheader :=
  match H.arrs ptr with
  | none => none
  | some obj =>
    let useFlat := !cryptosafe && ety.isForFlatFast
    let isFlat := useFlat && metaIsFlat obj.metaFlags
    let dataP :=
      if isFlat then
        match obj.repr with
        | .flat dp _ => dp
        | .trie _ => 0
      else 0
    some { lenV := obj.len, isFlat := isFlat, dataP := dataP }

/-- Direct per-iteration element load using the preheader-hoisted `(isFlat, dataP)`
    (mirrors `emit_for_iter_flat_elem`):
    - If `ph.isFlat`: loads directly from `H.bufs ph.dataP` at `curI` + guarded
      `s1_int_dup` for `.tInt` (keeping `ptr` live past the load).
    - Otherwise (legacy 8-way `PVecRoot` trie or `@cryptosafe`): calls `rtArrGetUnchecked`. -/
def lowerForIterElem (H : Heap) (ety : ElemTy) (ptr : Addr) (curI : Nat)
    (ph : ForPreheader) : Heap × Option Int :=
  if ph.isFlat then
    match H.bufs ph.dataP with
    | some buf =>
      match listGet buf curI with
      | some v =>
        let H1 := if ety == .tInt then heapIntDup H v else H
        (H1, some v)
      | none => (H, none)
    | none => (H, none)
  else
    rtArrGetUnchecked H ety ptr curI

/-- Loop-invariance predicate for an array `ptr`: its `ArrObj` header and (if flat)
    contiguous backing buffer remain identical to the preheader snapshot `H0`. -/
def ArrSnapshotUnchanged (H0 H : Heap) (ptr : Addr) : Prop :=
  H.arrs ptr = H0.arrs ptr ∧
  ∀ obj dp xs, H0.arrs ptr = some obj → obj.repr = .flat dp xs → H.bufs dp = some xs

theorem arrSnapshotUnchanged_refl (H : Heap) (ptr : Addr) (hwf : HeapWF H) :
    ArrSnapshotUnchanged H H ptr := by
  refine ⟨rfl, ?_⟩
  intro obj dp xs harr hrepr
  exact (hwf.repr_coherent ptr obj harr).2.2.2 dp xs hrepr |>.2.2

theorem arrSnapshotUnchanged_trans (H0 H1 H2 : Heap) (ptr : Addr)
    (h01 : ArrSnapshotUnchanged H0 H1 ptr)
    (h12 : ArrSnapshotUnchanged H1 H2 ptr) :
    ArrSnapshotUnchanged H0 H2 ptr := by
  refine ⟨h12.1.trans h01.1, ?_⟩
  intro obj dp xs harr0 hrepr
  have harr1 : H1.arrs ptr = some obj := h01.1.trans harr0
  exact h12.2 obj dp xs harr1 hrepr

theorem arrSnapshotUnchanged_heapIntDup (H0 H : Heap) (ptr : Addr) (w : Int)
    (h : ArrSnapshotUnchanged H0 H ptr) :
    ArrSnapshotUnchanged H0 (heapIntDup H w) ptr := by
  refine ⟨by rw [heapIntDup_preserves_arrs]; exact h.1, ?_⟩
  intro obj dp xs harr0 hrepr
  rw [heapIntDup_preserves_bufs]
  exact h.2 obj dp xs harr0 hrepr

/-- Single-iteration element-load soundness: whenever `ptr` is loop-invariant relative
    to the preheader snapshot `H0`, `lowerForIterElem` produces the exact same
    `(Heap, Option Int)` as `s1_arr_get_unchecked(ptr, curI)` for both flat `S1Arr`
    and legacy 8-way `PVecRoot` tries! -/
theorem lowerForIterElem_sound (cryptosafe : Bool) (H0 H : Heap) (ety : ElemTy)
    (ptr : Addr) (curI : Nat) (ph : ForPreheader)
    (hwf0 : HeapWF H0)
    (hph : hoistForPreheader cryptosafe H0 ety ptr = some ph)
    (hinv : ArrSnapshotUnchanged H0 H ptr) :
    lowerForIterElem H ety ptr curI ph = rtArrGetUnchecked H ety ptr curI := by
  unfold hoistForPreheader at hph
  cases harr0 : H0.arrs ptr with
  | none => simp [harr0] at hph
  | some obj =>
    simp only [harr0, Option.some.injEq] at hph
    subst hph
    unfold lowerForIterElem
    dsimp only
    by_cases hfl : ((!cryptosafe && ety.isForFlatFast) && metaIsFlat obj.metaFlags) = true
    · simp only [hfl, ↓reduceIte]
      have hmf : metaIsFlat obj.metaFlags = true := (Bool.and_eq_true _ _).mp hfl |>.2
      have hcoh0 := hwf0.repr_coherent ptr obj harr0
      have hrf : obj.repr.isFlat = true := hcoh0.2.2.1.mp hmf
      cases hrepr : obj.repr with
      | trie xs => simp [hrepr, ArrRepr.isFlat] at hrf
      | flat dp xs =>
        have hbuf : H.bufs dp = some xs := hinv.2 obj dp xs harr0 hrepr
        have harr : H.arrs ptr = some obj := hinv.1.trans harr0
        simp only [hbuf]
        unfold rtArrGetUnchecked
        simp only [harr, hrepr, ArrRepr.elems]
        cases listGet xs curI <;> rfl
    · simp only [hfl, Bool.false_eq_true, ↓reduceIte]

theorem rtArrGetUnchecked_preserves_wf (H : Heap) (ety : ElemTy) (ptr : Addr) (curI : Nat)
    (hwf : HeapWF H) : HeapWF (rtArrGetUnchecked H ety ptr curI).1 := by
  unfold rtArrGetUnchecked
  cases H.arrs ptr with
  | none => exact hwf
  | some obj =>
    dsimp only
    cases listGet obj.repr.elems curI with
    | none => exact hwf
    | some v =>
      dsimp only
      by_cases hty : (ety == .tInt) = true
      · simp only [hty, ↓reduceIte]; exact heapIntDup_preserves_wf H v hwf
      · simp only [hty, Bool.false_eq_true, ↓reduceIte]; exact hwf

theorem rtArrGetUnchecked_preserves_snapshot (H0 H : Heap) (ety : ElemTy) (ptr : Addr) (curI : Nat)
    (hinv : ArrSnapshotUnchanged H0 H ptr) :
    ArrSnapshotUnchanged H0 (rtArrGetUnchecked H ety ptr curI).1 ptr := by
  unfold rtArrGetUnchecked
  cases H.arrs ptr with
  | none => exact hinv
  | some obj =>
    dsimp only
    cases listGet obj.repr.elems curI with
    | none => exact hinv
    | some v =>
      dsimp only
      by_cases hty : (ety == .tInt) = true
      · simp only [hty, ↓reduceIte]; exact arrSnapshotUnchanged_heapIntDup H0 H ptr v hinv
      · simp only [hty, Bool.false_eq_true, ↓reduceIte]; exact hinv

theorem rtArrGetUnchecked_preserves_nextArr (H : Heap) (ety : ElemTy) (ptr : Addr) (curI : Nat) :
    (rtArrGetUnchecked H ety ptr curI).1.nextArr = H.nextArr := by
  unfold rtArrGetUnchecked
  cases H.arrs ptr with
  | none => rfl
  | some obj =>
    dsimp only
    cases listGet obj.repr.elems curI with
    | none => rfl
    | some v =>
      dsimp only
      by_cases hty : (ety == .tInt) = true
      · simp only [hty, ↓reduceIte]; unfold heapIntDup; split <;> rfl
      · simp only [hty, Bool.false_eq_true, ↓reduceIte]

/-- Abstract loop-body step function taking `(H, curI, elem, acc)` and returning `(H', acc')`. -/
abbrev LoopBodyFn := Heap → Nat → Int → Int → Heap × Int

/-- A loop body preserves source array `ptr` if it preserves `HeapWF` and never
    modifies `ptr`'s header or backing data buffer. -/
def BodyPreservesSrc (ptr : Addr) (body : LoopBodyFn) : Prop :=
  ∀ H curI elem acc, HeapWF H →
    let res := body H curI elem acc
    HeapWF res.1 ∧ ArrSnapshotUnchanged H res.1 ptr

/-- Unoptimized baseline `for x in arr` loop execution for `rem` remaining iterations
    starting at index `curI`: reloads `arr->len` and invokes `s1_arr_get_unchecked`
    on every iteration. -/
def runForUnoptimized (ety : ElemTy) (ptr : Addr) (body : LoopBodyFn) :
    Nat → Nat → Heap → Int → Heap × Int
  | 0, _, H, acc => (H, acc)
  | rem + 1, curI, H, acc =>
    match H.arrs ptr with
    | none => (H, acc)
    | some obj =>
      if curI < obj.len then
        match rtArrGetUnchecked H ety ptr curI with
        | (H1, some v) =>
          let (H2, acc2) := body H1 curI v acc
          runForUnoptimized ety ptr body rem (curI + 1) H2 acc2
        | (H1, none) => (H1, acc)
      else
        (H, acc)

/-- Preheader-hoisted direct `for x in arr` loop execution for `rem` remaining
    iterations starting at `curI`, using the preheader snapshot `ph` (`lenV`,
    `isFlat`, `dataP`) and `lowerForIterElem`. -/
def runForHoistedDirect (ety : ElemTy) (ptr : Addr) (ph : ForPreheader)
    (body : LoopBodyFn) : Nat → Nat → Heap → Int → Heap × Int
  | 0, _, H, acc => (H, acc)
  | rem + 1, curI, H, acc =>
    if curI < ph.lenV then
      match lowerForIterElem H ety ptr curI ph with
      | (H1, some v) =>
        let (H2, acc2) := body H1 curI v acc
        runForHoistedDirect ety ptr ph body rem (curI + 1) H2 acc2
      | (H1, none) => (H1, acc)
    else
      (H, acc)

/-- Inductive multi-iteration soundness of `emit_for_iter_flat_preheader` +
    `emit_for_iter_flat_elem`: across ANY trip count `rem : Nat`, the preheader-hoisted
    direct loop produces the exact same `(Heap, Int)` as the unoptimized per-iteration
    runtime loop and preserves `HeapWF` and `ArrSnapshotUnchanged`. -/
theorem for_iter_hoisted_direct_sound (cryptosafe : Bool) (ety : ElemTy) (ptr : Addr)
    (ph : ForPreheader) (body : LoopBodyFn) (H0 : Heap)
    (hwf0 : HeapWF H0)
    (hph : hoistForPreheader cryptosafe H0 ety ptr = some ph)
    (hbody : BodyPreservesSrc ptr body) :
    ∀ rem curI H acc,
      HeapWF H →
      ArrSnapshotUnchanged H0 H ptr →
      let rOpt := runForHoistedDirect ety ptr ph body rem curI H acc
      let rBase := runForUnoptimized ety ptr body rem curI H acc
      rOpt = rBase ∧ HeapWF rOpt.1 ∧ ArrSnapshotUnchanged H0 rOpt.1 ptr := by
  intro rem
  induction rem with
  | zero =>
    intro curI H acc hwf hinv
    exact ⟨rfl, hwf, hinv⟩
  | succ rem ih =>
    intro curI H acc hwf hinv
    have hphObj : ∃ obj, H0.arrs ptr = some obj ∧ ph.lenV = obj.len := by
      unfold hoistForPreheader at hph
      cases harr0 : H0.arrs ptr with
      | none => simp [harr0] at hph
      | some obj =>
        simp only [harr0, Option.some.injEq] at hph
        exact ⟨obj, rfl, by rw [← hph]⟩
    obtain ⟨obj, harr0, hlen⟩ := hphObj
    have harrH : H.arrs ptr = some obj := hinv.1.trans harr0
    unfold runForHoistedDirect runForUnoptimized
    rw [harrH, hlen]
    by_cases hlt : curI < obj.len
    · simp only [hlt, ↓reduceIte]
      rw [lowerForIterElem_sound cryptosafe H0 H ety ptr curI ph hwf0 hph hinv]
      have hgetWF := rtArrGetUnchecked_preserves_wf H ety ptr curI hwf
      have hgetInv := rtArrGetUnchecked_preserves_snapshot H0 H ety ptr curI hinv
      cases hget : rtArrGetUnchecked H ety ptr curI with
      | mk H1 ov =>
        rw [hget] at hgetWF hgetInv
        cases ov with
        | none => exact ⟨rfl, hgetWF, hgetInv⟩
        | some v =>
          dsimp only
          have hb := hbody H1 curI v acc hgetWF
          have hinv2 : ArrSnapshotUnchanged H0 (body H1 curI v acc).1 ptr :=
            arrSnapshotUnchanged_trans H0 H1 (body H1 curI v acc).1 ptr hgetInv hb.2
          exact ih (curI + 1) (body H1 curI v acc).1 (body H1 curI v acc).2 hb.1 hinv2
    · simp only [hlt, ↓reduceIte]
      exact ⟨trivial, hwf, hinv⟩

/-- End-to-end counted map loop combining preheader `src->len`/`src->data` hoisting
    with direct `lowerFlatArrSet` into a disjoint destination array `dst ≠ src`. -/
def mapStoreBody (cryptosafe : Bool) (ety : ElemTy) (dst : Addr) (f : Int → Int)
    (tOob : Int) : LoopBodyFn :=
  fun H curI elem acc =>
    let v' := f elem
    let (H', _) := lowerFlatArrSet cryptosafe H ety dst (Int.ofNat curI) v' tOob
    (H', acc + v')

/-- Baseline unoptimized map loop body using `rtArrSetCheckedRc`. -/
def mapStoreBodyBaseline (ety : ElemTy) (dst : Addr) (f : Int → Int)
    (tOob : Int) : LoopBodyFn :=
  fun H curI elem acc =>
    let v' := f elem
    let (H', _) := rtArrSetCheckedRc H ety dst (Int.ofNat curI) v' tOob
    (H', acc + v')

theorem mapStoreBody_eq_baseline (cryptosafe : Bool) (ety : ElemTy) (dst : Addr)
    (f : Int → Int) (tOob : Int) (H : Heap) (curI : Nat) (elem acc : Int)
    (hwf : HeapWF H) :
    mapStoreBody cryptosafe ety dst f tOob H curI elem acc =
      mapStoreBodyBaseline ety dst f tOob H curI elem acc := by
  unfold mapStoreBody mapStoreBodyBaseline
  dsimp only
  rw [lowerFlatArrSet_sound cryptosafe H ety dst (Int.ofNat curI) (f elem) tOob hwf]

/-- Non-aliasing frame preservation: writing to `dst ≠ src` (with `src < H.nextArr`)
    preserves `src`'s header and backing buffer verbatim, discharging `BodyPreservesSrc`
    for `for_iter_hoisted_direct_sound`! -/
theorem mapStoreBody_preserves_src (cryptosafe : Bool) (ety : ElemTy) (src dst : Addr)
    (f : Int → Int) (tOob : Int) (hne : src ≠ dst)
    (H : Heap) (curI : Nat) (elem acc : Int) (hwf : HeapWF H)
    (hsrcLt : src < H.nextArr) :
    let res := mapStoreBody cryptosafe ety dst f tOob H curI elem acc
    HeapWF res.1 ∧ ArrSnapshotUnchanged H res.1 src ∧ H.nextArr ≤ res.1.nextArr := by
  unfold mapStoreBody
  dsimp only
  have hwf' := lowerFlatArrSet_preserves_wf cryptosafe H ety dst (Int.ofNat curI) (f elem) tOob hwf
  have hframe := lowerFlatArrSet_preserves_other_arr cryptosafe H ety dst src
    (Int.ofNat curI) (f elem) tOob hwf hne hsrcLt
  have hinv : ArrSnapshotUnchanged H (lowerFlatArrSet cryptosafe H ety dst (Int.ofNat curI) (f elem) tOob).1 src := by
    refine ⟨hframe.1, ?_⟩
    intro obj dp xs harr hrepr
    have hbuf0 : H.bufs dp = some xs := (hwf.repr_coherent src obj harr).2.2.2 dp xs hrepr |>.2.2
    rw [hframe.2 obj dp xs harr hrepr, hbuf0]
  have hmono : H.nextArr ≤ (lowerFlatArrSet cryptosafe H ety dst (Int.ofNat curI) (f elem) tOob).1.nextArr := by
    rw [lowerFlatArrSet_sound cryptosafe H ety dst (Int.ofNat curI) (f elem) tOob hwf]
    unfold rtArrSetCheckedRc
    cases H.arrs dst with
    | none => exact Nat.le_refl _
    | some obj =>
      by_cases hbnd : inBoundsInt (Int.ofNat curI) obj.len = true
      · simp only [hbnd, ↓reduceIte]
        by_cases hfast : (metaIsFlatNonRc obj.metaFlags && obj.rc.isUnique) = true
        · simp only [hfast, ↓reduceIte]
          cases obj.repr with
          | trie xs => exact Nat.le_succ _
          | flat dp xs =>
            dsimp only
            cases listGet xs (Int.ofNat curI).toNat with
            | none => exact Nat.le_refl _
            | some oldW =>
              by_cases hty : (ety == .tInt) = true
              · simp only [hty, ↓reduceIte]; unfold heapIntDrop; split <;> exact Nat.le_refl _
              · simp only [hty, Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _
        · simp only [hfast, Bool.false_eq_true, ↓reduceIte]
          cases obj.repr <;> exact Nat.le_succ _
      · simp only [hbnd, Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _
  exact ⟨hwf', hinv, hmono⟩

/-- End-to-End Master Theorem (`agy6c`):
    Combining loop-preheader `src->len`/`src->data` hoisting (`emit_for_iter_flat_preheader`
    + `emit_for_iter_flat_elem`) with direct flat-array unique stores (`emit_fast_flat_arr_set`)
    into a disjoint destination array `dst ≠ src` produces the **exact same** final
    `(Heap, Int)` as the unoptimized baseline (`s1_arr_get_unchecked` + `s1_arr_set_checked_rc`),
    preserves `HeapWF`, and leaves `src`'s header and backing buffer untouched across
    arbitrary trip counts `rem : Nat`! -/
theorem counted_map_loop_direct_hoist_sound (cryptosafe : Bool) (ety : ElemTy)
    (src dst : Addr) (f : Int → Int) (tOob : Int) (ph : ForPreheader) (H0 : Heap)
    (hwf0 : HeapWF H0)
    (hne : src ≠ dst)
    (hph : hoistForPreheader cryptosafe H0 ety src = some ph) :
    ∀ rem curI H acc,
      HeapWF H →
      ArrSnapshotUnchanged H0 H src →
      src < H.nextArr →
      let rOpt := runForHoistedDirect ety src ph (mapStoreBody cryptosafe ety dst f tOob) rem curI H acc
      let rBase := runForUnoptimized ety src (mapStoreBodyBaseline ety dst f tOob) rem curI H acc
      rOpt = rBase ∧ HeapWF rOpt.1 ∧ ArrSnapshotUnchanged H0 rOpt.1 src := by
  intro rem
  induction rem with
  | zero =>
    intro curI H acc hwf hinv _
    exact ⟨rfl, hwf, hinv⟩
  | succ rem ih =>
    intro curI H acc hwf hinv hsrcLt
    have hphObj : ∃ obj, H0.arrs src = some obj ∧ ph.lenV = obj.len := by
      unfold hoistForPreheader at hph
      cases harr0 : H0.arrs src with
      | none => simp [harr0] at hph
      | some obj =>
        simp only [harr0, Option.some.injEq] at hph
        exact ⟨obj, rfl, by rw [← hph]⟩
    obtain ⟨obj, harr0, hlen⟩ := hphObj
    have harrH : H.arrs src = some obj := hinv.1.trans harr0
    unfold runForHoistedDirect runForUnoptimized
    rw [harrH, hlen]
    by_cases hlt : curI < obj.len
    · simp only [hlt, ↓reduceIte]
      rw [lowerForIterElem_sound cryptosafe H0 H ety src curI ph hwf0 hph hinv]
      have hgetWF := rtArrGetUnchecked_preserves_wf H ety src curI hwf
      have hgetInv := rtArrGetUnchecked_preserves_snapshot H0 H ety src curI hinv
      have hgetNext := rtArrGetUnchecked_preserves_nextArr H ety src curI
      cases hget : rtArrGetUnchecked H ety src curI with
      | mk H1 ov =>
        rw [hget] at hgetWF hgetInv hgetNext
        cases ov with
        | none => exact ⟨rfl, hgetWF, hgetInv⟩
        | some v =>
          dsimp only
          have hsrcLt1 : src < H1.nextArr := by rw [hgetNext]; exact hsrcLt
          have hstep := mapStoreBody_preserves_src cryptosafe ety src dst f tOob hne
            H1 curI v acc hgetWF hsrcLt1
          have hinv2 := arrSnapshotUnchanged_trans H0 H1
            (mapStoreBody cryptosafe ety dst f tOob H1 curI v acc).1 src hgetInv hstep.2.1
          have hsrcLt2 : src < (mapStoreBody cryptosafe ety dst f tOob H1 curI v acc).1.nextArr :=
            Nat.lt_of_lt_of_le hsrcLt1 hstep.2.2
          have hbodyEq := mapStoreBody_eq_baseline cryptosafe ety dst f tOob H1 curI v acc hgetWF
          rw [← hbodyEq]
          exact ih (curI + 1)
            (mapStoreBody cryptosafe ety dst f tOob H1 curI v acc).1
            (mapStoreBody cryptosafe ety dst f tOob H1 curI v acc).2
            hstep.1 hinv2 hsrcLt2
    · simp only [hlt, ↓reduceIte]
      exact ⟨trivial, hwf, hinv⟩

/-! ============================================================================
    Part 6: Executable Decidable Negative-Control Counterexample Theorems
    ============================================================================ -/

/-- Helper to construct a concrete test heap with two arrays (addr 1 and addr 2). -/
def mkTestHeap (a1 : Option ArrObj) (a2 : Option ArrObj)
    (b1 : Option (List Int)) (b2 : Option (List Int))
    (intRc0 : Nat → Nat) (biActive : Bool) : Heap :=
  { arrs := mapUpdate (mapUpdate (fun _ => none) 1 a1) 2 a2
    bufs := mapUpdate (mapUpdate (fun _ => none) 1 b1) 2 b2
    intRc := intRc0
    nextArr := 3
    nextBuf := 3
    bigintActive := biActive }

/-- Unsound flat-load variant that SKIPS the `metaIsFlat` check and tries to read
    buffer `0` directly on a legacy 8-way `PVecRoot` trie. -/
def buggyGetSkipFlatCheck (H : Heap) (ptr : Addr) (idx : Int) (tOob : Int) : GetRes :=
  match H.arrs ptr with
  | none => .oob tOob
  | some obj =>
    if inBoundsInt idx obj.len then
      let dp := match obj.repr with | .flat d _ => d | .trie _ => 0
      match H.bufs dp with
      | some buf =>
        match listGet buf idx.toNat with
        | some v => .ok v
        | none => .oob tOob
      | none => .oob tOob
    else .oob tOob

/-- Negative Control 1: Omitting the `meta & 16384 != 0` flat check on a legacy 8-way
    `PVecRoot` trie returns `.oob` instead of the trie's valid element `42`. -/
theorem neg_ctrl_skip_flat_check_on_trie :
    let trieObj : ArrObj :=
      { rc := .live 1, metaFlags := 0, len := 2, cap := 2, repr := .trie [42, 99] }
    let H := mkTestHeap (some trieObj) none none none (fun _ => 0) false
    ¬ (buggyGetSkipFlatCheck H 1 0 (-1) = (rtArrGetChecked H .tInt 1 0 (-1)).2) := by
  decide

/-- Unsound flat-load variant that SKIPS the unsigned `idx <u len` bounds check and
    reads past logical `len` into slack capacity. -/
def buggyGetSkipBoundsCheck (H : Heap) (ptr : Addr) (idx : Int) (tOob : Int) : GetRes :=
  match H.arrs ptr with
  | none => .oob tOob
  | some obj =>
    match obj.repr with
    | .flat dp _ =>
      match H.bufs dp with
      | some buf =>
        match listGet buf idx.toNat with
        | some v => .ok v
        | none => .oob tOob
      | none => .oob tOob
    | .trie _ => .oob tOob

/-- Negative Control 2: Omitting the unsigned bounds check `idx <u len` reads slack
    memory element `999` at `idx = 2` (for `len = 2`, backing buffer has slack)
    instead of returning `.oob (-1)`. -/
theorem neg_ctrl_skip_bounds_check_oob :
    let flatObj : ArrObj :=
      { rc := .live 1, metaFlags := FLAT_META_BIT, len := 2, cap := 4,
        repr := .flat 1 [10, 20] }
    -- Backing memory physically holds slack element `999` at offset 2
    let H := mkTestHeap (some flatObj) none (some [10, 20, 999]) none (fun _ => 0) false
    ¬ (buggyGetSkipBoundsCheck H 1 2 (-1) = (rtArrGetChecked H .tInt 1 2 (-1)).2) := by
  decide

/-- Unsound flat-store variant that SKIPS the `rc == 1` uniqueness check and mutates
    the shared backing buffer in place. -/
def buggySetSkipRcUnique (H : Heap) (ownP : Addr) (idx : Int) (valW : Int) : Heap :=
  match H.arrs ownP with
  | none => H
  | some obj =>
    match obj.repr with
    | .flat dp xs =>
      let xs' := listSet xs idx.toNat valW
      { H with
        arrs := mapUpdate H.arrs ownP (some { obj with repr := .flat dp xs' })
        bufs := mapUpdate H.bufs dp (some xs') }
    | .trie _ => H

/-- Negative Control 3: Omitting `rc == 1` on a shared array (`rc = 2`) corrupts
    the shared backing buffer (`buf[0]` becomes `777` instead of preserving `10`
    for the aliased reference, violating COW semantics). -/
theorem neg_ctrl_skip_rc_unique_check_corrupts_alias :
    let sharedObj : ArrObj :=
      { rc := .live 2, metaFlags := FLAT_META_BIT, len := 2, cap := 2,
        repr := .flat 1 [10, 20] }
    let H := mkTestHeap (some sharedObj) none (some [10, 20]) none (fun _ => 0) false
    let Hbug := buggySetSkipRcUnique H 1 0 777
    let Href := (rtArrSetCheckedRc H .tInt 1 0 777 (-1)).1
    ¬ (Hbug.bufs 1 = Href.bufs 1) := by
  decide

/-- Negative Control 4: Omitting the `!elem_rc` bit in `FLAT_NON_RC_MASK` (`16392`)
    allows an array with `ELEM_RC_META_BIT` (`8`) set to pass `metaIsFlat`, whereas
    `metaIsFlatNonRc` strictly rejects it. -/
theorem neg_ctrl_skip_elem_rc_check_violates_non_rc_gate :
    let metaWithElemRc : Nat := FLAT_META_BIT ||| ELEM_RC_META_BIT
    ¬ (metaIsFlat metaWithElemRc = metaIsFlatNonRc metaWithElemRc) := by
  decide

/-- Negative Control 5: Omitting guarded `s1_int_dup` on a `.tInt` flat-array load
    of a boxed BigInt (`-2000001`) causes Perceus RC undercount (`1` instead of `2`),
    creating a use-after-free hazard when the caller later drops the loaded value. -/
theorem neg_ctrl_skip_int_dup_on_get_rc_drift :
    let bigVal : Int := -2000001
    let flatObj : ArrObj :=
      { rc := .live 1, metaFlags := FLAT_META_BIT, len := 1, cap := 1,
        repr := .flat 1 [bigVal] }
    let rcInit : Nat → Nat := mapUpdate (fun _ => 0) (bigIntId bigVal) 1
    let H := mkTestHeap (some flatObj) none (some [bigVal]) none rcInit true
    let Href := (rtArrGetChecked H .tInt 1 0 (-1)).1
    -- Buggy load leaves `H.intRc` unchanged instead of incrementing to 2
    ¬ (H.intRc (bigIntId bigVal) = Href.intRc (bigIntId bigVal)) := by
  decide

/-- Negative Control 6: Omitting guarded `s1_int_drop(old_w)` on a `.tInt` flat-array
    store overwriting a boxed BigInt (`-2000005`) leaks the old BigInt (`rc` stays `1`
    instead of dropping to `0`). -/
theorem neg_ctrl_skip_int_drop_on_set_rc_leak :
    let oldBig : Int := -2000005
    let flatObj : ArrObj :=
      { rc := .live 1, metaFlags := FLAT_META_BIT, len := 1, cap := 1,
        repr := .flat 1 [oldBig] }
    let rcInit : Nat → Nat := mapUpdate (fun _ => 0) (bigIntId oldBig) 1
    let H := mkTestHeap (some flatObj) none (some [oldBig]) none rcInit true
    let Hbug := buggySetSkipRcUnique H 1 0 7
    let Href := (rtArrSetCheckedRc H .tInt 1 0 7 (-1)).1
    ¬ (Hbug.intRc (bigIntId oldBig) = Href.intRc (bigIntId oldBig)) := by
  decide

/-- Negative Control 7: Hoisting `arr->len`/`arr->data` into the loop preheader when
    the loop body reallocates the SAME array to a new buffer (`dataPtr` moves `1 -> 2`
    with new element `99`) reads stale data `10` from buffer `1` instead of `99`! -/
theorem neg_ctrl_hoist_arr_data_across_realloc_stale :
    let ph : ForPreheader := { lenV := 2, isFlat := true, dataP := 1 }
    -- Loop body reallocates addr 1 to fresh buffer 2 with updated contents `[99, 88, 77]`
    let obj1 : ArrObj :=
      { rc := .live 1, metaFlags := FLAT_META_BIT, len := 3, cap := 4,
        repr := .flat 2 [99, 88, 77] }
    let H1 := mkTestHeap (some obj1) none (some [10, 20]) (some [99, 88, 77]) (fun _ => 0) false
    ¬ ((lowerForIterElem H1 .tInt 1 0 ph).2 = (rtArrGetUnchecked H1 .tInt 1 0).2) := by
  decide

/-- Negative Control 8: Dropping `arr_ptr` before executing `[data_p + (idx << 3)]`
    (omitting the `arr_ptr & 0` liveness anchor) frees `bufs[1]` when `rc` hits `0`,
    causing a use-after-free (`none` instead of `some 42`). -/
theorem neg_ctrl_liveness_drop_before_load_uaf :
    let obj0 : ArrObj :=
      { rc := .live 1, metaFlags := FLAT_META_BIT, len := 1, cap := 1,
        repr := .flat 1 [42] }
    let H0 := mkTestHeap (some obj0) none (some [42]) none (fun _ => 0) false
    -- Premature Perceus drop frees `arrs[1]` and `bufs[1]` before the load fires
    let Hfreed := mkTestHeap none none none none (fun _ => 0) false
    let ph : ForPreheader := { lenV := 1, isFlat := true, dataP := 1 }
    ¬ ((lowerForIterElem Hfreed .tInt 1 0 ph).2 = (rtArrGetUnchecked H0 .tInt 1 0).2) := by
  decide

/-! ============================================================================
    Part 7: Executable Kernel-Checked Positive Witnesses & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Positive Witness 1: Direct flat-array checked load (`#int` with BigInt RC dup,
    in-bounds, OOB, and legacy 8-way trie fallback) matches `rtArrGetChecked`. -/
theorem witness_direct_flat_get_checked :
    let bigVal : Int := -2000042
    let flatObj : ArrObj :=
      { rc := .live 1, metaFlags := FLAT_META_BIT, len := 2, cap := 2,
        repr := .flat 1 [bigVal, 7] }
    let trieObj : ArrObj :=
      { rc := .live 1, metaFlags := 0, len := 2, cap := 2,
        repr := .trie [100, 200] }
    let rcInit : Nat → Nat := mapUpdate (fun _ => 0) (bigIntId bigVal) 1
    let H := mkTestHeap (some flatObj) (some trieObj) (some [bigVal, 7]) none rcInit true
    let rFlat := lowerGetChecked false H .tInt 1 0 (-9)
    let rOob  := lowerGetChecked false H .tInt 1 5 (-9)
    let rTrie := lowerGetChecked false H .tInt 2 1 (-9)
    rFlat.2 = .ok bigVal ∧
    rFlat.1.intRc (bigIntId bigVal) = 2 ∧
    rOob.2 = .oob (-9) ∧
    rTrie.2 = .ok 200 := by
  decide

/-- Positive Witness 2: Fused 1-word `lowerGetOrDefault` (in-bounds, direct flat OOB
    default jump, and `@cryptosafe` fail-closed mode) matches `evalAstGetOrDefault`. -/
theorem witness_direct_flat_get_or_default :
    let flatObj : ArrObj :=
      { rc := .live 1, metaFlags := FLAT_META_BIT, len := 2, cap := 2,
        repr := .flat 1 [11, 22] }
    let H := mkTestHeap (some flatObj) none (some [11, 22]) none (fun _ => 0) false
    (lowerGetOrDefault false H .tF64 1 1 999 (-1)).2 = 22 ∧
    (lowerGetOrDefault false H .tF64 1 5 999 (-1)).2 = 999 ∧
    (lowerGetOrDefault true  H .tF64 1 5 999 (-1)).2 = 999 := by
  decide

/-- Positive Witness 3: Direct unique flat-array store (`rc = 1` in-place with
    BigInt `s1_int_drop`, zero alloc) vs shared (`rc = 2` COW clone preserving alias). -/
theorem witness_direct_flat_set_unique_and_cow :
    let oldBig : Int := -2000099
    let uniqObj : ArrObj :=
      { rc := .live 1, metaFlags := FLAT_META_BIT, len := 2, cap := 2,
        repr := .flat 1 [oldBig, 5] }
    let sharedObj : ArrObj :=
      { rc := .live 2, metaFlags := FLAT_META_BIT, len := 2, cap := 2,
        repr := .flat 2 [10, 20] }
    let rcInit : Nat → Nat := mapUpdate (fun _ => 0) (bigIntId oldBig) 1
    let H := mkTestHeap (some uniqObj) (some sharedObj) (some [oldBig, 5]) (some [10, 20]) rcInit true
    let rUniq := lowerFlatArrSet false H .tInt 1 0 42 (-1)
    let rCow  := lowerFlatArrSet false H .tInt 2 0 77 (-1)
    rUniq.2 = .ok 1 ∧
    rUniq.1.nextArr = 3 ∧
    rUniq.1.intRc (bigIntId oldBig) = 0 ∧
    rUniq.1.bufs 1 = some [42, 5] ∧
    rCow.2 = .ok 3 ∧
    rCow.1.bufs 2 = some [10, 20] ∧
    rCow.1.bufs 3 = some [77, 20] := by
  decide

/-- Positive Witness 4: End-to-end counted `for`/map loop with preheader
    `src->len`/`src->data` hoisting + direct unique flat-array store into `dst`,
    matching the unoptimized baseline with zero reallocation on `dst`. -/
theorem witness_counted_map_loop_direct_hoist :
    let srcObj : ArrObj :=
      { rc := .immortal, metaFlags := FLAT_META_BIT, len := 4, cap := 4,
        repr := .flat 1 [1, 2, 3, 4] }
    let dstObj : ArrObj :=
      { rc := .live 1, metaFlags := FLAT_META_BIT, len := 4, cap := 4,
        repr := .flat 2 [0, 0, 0, 0] }
    let H0 := mkTestHeap (some srcObj) (some dstObj)
                (some [1, 2, 3, 4]) (some [0, 0, 0, 0]) (fun _ => 0) false
    let f : Int → Int := fun x => x * 3 + 1
    let ph : ForPreheader := { lenV := 4, isFlat := true, dataP := 1 }
    let rOpt  := runForHoistedDirect .tInt 1 ph (mapStoreBody false .tInt 2 f (-1)) 4 0 H0 0
    let rBase := runForUnoptimized .tInt 1 (mapStoreBodyBaseline .tInt 2 f (-1)) 4 0 H0 0
    rOpt.2 = 34 ∧
    rOpt.2 = rBase.2 ∧
    rOpt.1.bufs 2 = some [4, 7, 10, 13] ∧
    rOpt.1.bufs 2 = rBase.1.bufs 2 ∧
    rOpt.1.nextArr = 3 ∧
    rOpt.1.nextBuf = 3 := by
  decide

/-- Positive Witness 5: `hoistConjuncts` folds `i < 10 && i <= 7 && i + 2 < 8 && i >= 0 && true`
    into canonical exclusive bound `6` (`min(10, 8, 6) = 6`), matching the full conjunction. -/
theorem witness_hoist_while_conjuncts :
    let cs : List WhileConjunct :=
      [.stepLt 10, .stepLe 7, .stepOffLt 2 8, .stepGeZero, .invGuard true]
    hoistConjuncts false cs = some 6 ∧
    hoistConjuncts true  cs = none ∧
    evalConjuncts cs 5 = true ∧
    evalConjuncts cs 6 = false := by
  decide

end ZedVerify.LowerFlatArrDirectSound

/-! Zero-Trust Axiom Audit: every major theorem must depend ONLY on Lean core axioms
    (zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms). -/

/--
info: 'ZedVerify.LowerFlatArrDirectSound.metaIsFlatNonRc_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LowerFlatArrDirectSound.metaIsFlatNonRc_iff

/--
info: 'ZedVerify.LowerFlatArrDirectSound.rcBalanced_unique_no_alias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LowerFlatArrDirectSound.rcBalanced_unique_no_alias

/--
info: 'ZedVerify.LowerFlatArrDirectSound.lowerGetChecked_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LowerFlatArrDirectSound.lowerGetChecked_sound

/--
info: 'ZedVerify.LowerFlatArrDirectSound.lowerGetOrDefault_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LowerFlatArrDirectSound.lowerGetOrDefault_sound

/--
info: 'ZedVerify.LowerFlatArrDirectSound.lowerFlatArrSet_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LowerFlatArrDirectSound.lowerFlatArrSet_sound

/--
info: 'ZedVerify.LowerFlatArrDirectSound.lowerFlatArrSet_preserves_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LowerFlatArrDirectSound.lowerFlatArrSet_preserves_wf

/--
info: 'ZedVerify.LowerFlatArrDirectSound.lowerFlatArrSet_int_rc_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LowerFlatArrDirectSound.lowerFlatArrSet_int_rc_balance

/--
info: 'ZedVerify.LowerFlatArrDirectSound.evalBoundGuard_exact_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LowerFlatArrDirectSound.evalBoundGuard_exact_equiv

/--
info: 'ZedVerify.LowerFlatArrDirectSound.hoistConjuncts_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LowerFlatArrDirectSound.hoistConjuncts_sound

/--
info: 'ZedVerify.LowerFlatArrDirectSound.for_iter_hoisted_direct_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LowerFlatArrDirectSound.for_iter_hoisted_direct_sound

/--
info: 'ZedVerify.LowerFlatArrDirectSound.counted_map_loop_direct_hoist_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LowerFlatArrDirectSound.counted_map_loop_direct_hoist_sound

/--
info: 'ZedVerify.LowerFlatArrDirectSound.neg_ctrl_skip_flat_check_on_trie' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.LowerFlatArrDirectSound.neg_ctrl_skip_flat_check_on_trie

/--
info: 'ZedVerify.LowerFlatArrDirectSound.neg_ctrl_hoist_arr_data_across_realloc_stale' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.LowerFlatArrDirectSound.neg_ctrl_hoist_arr_data_across_realloc_stale
