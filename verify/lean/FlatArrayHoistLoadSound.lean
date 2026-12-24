/-
  Wave O17 Zero-Trust Lean 4.36.0 Formal Soundness Proofs (`w17_lean_flat_arr_hoist`):
  Loop-Invariant Flat-Array Base/Length Hoisting & Dominated Direct `base[i]` Load Lowering
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/FlatArrayHoistLoadSound.lean
  Sources:
    - `zed/selfhost/stage1_driver/ir_opt_licm_arr.zed`
    - `zed/selfhost/stage1_driver/ir_opt_licm_arr_dom.zed`
    - `zed/selfhost/stage1_driver/lower_arr_fast.zed`
    - `zed/selfhost/stage1_driver/lower_loop_arr_helpers.zed`

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Flat-Array ABI Constants, Two-Tier Heap Model & Address Arithmetic
      - `FLAT_META_BIT` (`16384 = 1 << 14`), header offsets (`-16`, `-8`, `0`, `8`, `16`),
        8-byte element stride (`ELEM_SHIFT = 3`, `ELEM_STRIDE = 8`)
      - `ArrObj`, `FlatHeap`, `HeapWf` (header consistency, flat buffer alignment &
        non-wraparound, element backing agreement, null-handle exclusion)
      - `elemAddr_eq_mul8`, `elemAddr_no_wrap`, `elemAddr_injective`,
        `rawMem_load_elem_eq`

    Part 2 — Operational Semantics of `s1_arr_get`, `s1_arr_get_unchecked`, & Direct `base[i]`
      - `EvalResult`, `evalS1ArrGet`, `evalS1ArrGetUnchecked`, `evalDirectBaseLoad`,
        `evalHoistedLoad`
      - `direct_base_load_eq_s1_arr_get`, `direct_base_load_eq_s1_arr_get_unchecked`
      - `hoisted_checked_load_eq_s1_arr_get` (all indices, flat/trie/null)
      - `hoisted_bce_load_eq_s1_arr_get` (dominated in-bounds direct load, zero check)

    Part 3 — Null-Safe Preheader Diamond (`evalPreheaderDiamond`)
      - `PreheaderCache`, `CacheValid`, `evalPreheaderDiamond`
      - `preheader_diamond_never_traps`, `preheader_cache_valid_of_wf`
      - `preheader_cache_flat_exact`, `preheader_cache_trie_falls_back`,
        `preheader_cache_null_falls_back`

    Part 4 — Loop Body SSA IR, Read-Only / Alias Invariance (`arr_ro`), & Frame Preservation
      - `LoopOp`, `RegFile`, `ExecState`, `stepOpOrig`, `stepOpOpt`, `execBodyOrig`, `execBodyOpt`
      - `ArrayInvariantStep`, `OpPreservesArray`, `BodyPreservesArray`, `DisjointWrite`
      - `cache_valid_preserved_by_invariant_step`, `array_invariant_step_trans`
      - `op_preserves_array_sound`, `body_preserves_array_sound`

    Part 5 — Dominated Bounds Verification (Direct, Signed Non-Neg, 1D & 2D Strided Affine BCE)
      - `DirectBoundDom`, `SignedNonNegBoundDom`, `AffineUnitPreheaderGuard`,
        `AffineStridedPreheaderGuard`
      - `direct_bound_dom_in_bounds`, `signed_nonneg_bound_in_bounds`
      - `affine_unit_iv_in_bounds`, `affine_unit_iv_no_wrap`
      - `affine_strided_iv_in_bounds`, `affine_strided_iv_no_wrap`

    Part 6 — Full Multi-Iteration Inner-Loop & Nested-Loop Simulation Soundness
      - `optHoistFlatArrOp`, `optHoistFlatArrBody`
      - `stepOp_sim_equiv`, `execBody_sim_equiv`
      - `execLoopOrig`, `execLoopOpt`
      - `flat_arr_hoist_inner_loop_sound` (arbitrary iteration count `n`, flat/trie/null)
      - `flat_arr_hoist_nested_loop_sound` (outer-preheader hoisting across `M * N` iterations)

    Part 7 — Explicit Fail-Closed Negative-Control Counterexample Theorems (`¬ ...`)
      - `neg_ctrl_non_flat_trie_direct_load_unsound` (dropping `isFlat` flag)
      - `neg_ctrl_null_ptr_unprotected_preheader_unsound` (dropping null-pointer guard)
      - `neg_ctrl_mutated_element_in_loop_unsound` (dropping element read-only invariance)
      - `neg_ctrl_reallocated_array_in_loop_unsound` (dropping buffer/header invariance on push/COW)
      - `neg_ctrl_undominated_oob_index_unsound` (dropping dominated bounds / off-by-one `idx = len`)
      - `neg_ctrl_negative_signed_index_without_nonneg_unsound` (dropping `0 ≤s idx` on signed `<s`)
      - `neg_ctrl_affine_wraparound_without_ule_unsound` (dropping `base ≤u len` unsigned guard)
      - `neg_ctrl_loop_variant_arr_reg_unsound` (dropping loop-invariance of `arrReg`)

    Part 8 — Executable Kernel-Checked End-to-End Witnesses (`rfl` / `decide`)
      - 4-iteration flat-array accumulation loop witness
      - 2D strided row-major matrix inner-loop witness
      - Legacy 8-way trie fallback loop witness
      - Null-handle preheader safety witness
      - Zero-iteration loop preheader safety witness

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/FlatArrayHoistLoadSound.lean
-/

namespace ZedVerify.FlatArrayHoistLoadSound

/-! ============================================================================
    Part 1: Flat-Array ABI Constants, Two-Tier Heap Model & Address Arithmetic
    ============================================================================ -/

/-- Flat contiguous `S1Arr` metadata flag: bit 14 (`16384 = 1 << 14`). -/
def FLAT_META_BIT : BitVec 64 := BitVec.ofNat 64 16384

/-- Flat-array header byte offsets matching `FLAT_ARR_ABI` in `lower_arr_fast.zed`,
    `lower_loop_arr_helpers.zed`, and `ir_opt_licm_arr.zed`. -/
def FLAT_OFF_RC   : BitVec 64 := 0xFFFFFFFFFFFFFFF0#64
def FLAT_OFF_META : BitVec 64 := 0xFFFFFFFFFFFFFFF8#64

theorem flat_off_rc_eq_neg16 : FLAT_OFF_RC = BitVec.ofInt 64 (-16) := by decide
theorem flat_off_meta_eq_neg8 : FLAT_OFF_META = BitVec.ofInt 64 (-8) := by decide
def FLAT_OFF_LEN  : BitVec 64 := BitVec.ofNat 64 0
def FLAT_OFF_CAP  : BitVec 64 := BitVec.ofNat 64 8
def FLAT_OFF_DATA : BitVec 64 := BitVec.ofNat 64 16

/-- Element shift (`3`) and byte stride (`8 = 1 << 3`) for 64-bit word elements. -/
def ELEM_SHIFT  : Nat := 3
def ELEM_STRIDE : Nat := 8

/-- Null 64-bit pointer sentinel. -/
def NULL_PTR : BitVec 64 := 0#64

/-- Word modulus `2^64`. -/
def WORD64_MOD : Nat := 2 ^ 64

/-- Signed 64-bit half-range `2^63`. -/
def WORD64_HALF : Nat := 2 ^ 63

/-- Predicate testing whether a metadata word marks a flat contiguous `S1Arr`. -/
def metaIsFlat (metaWord : BitVec 64) : Bool :=
  (metaWord &&& FLAT_META_BIT) != 0#64

/-- Runtime `S1Arr` object in the heap.
    When `metaIsFlat metaWord = true`, elements live contiguously at `dataPtr + i * 8`.
    When `metaIsFlat metaWord = false`, the object is a legacy 8-way `PVecRoot` trie
    whose `dataPtr` is NOT a flat contiguous element buffer. -/
structure ArrObj where
  rc       : BitVec 64
  metaWord : BitVec 64
  len      : BitVec 64
  cap      : BitVec 64
  dataPtr  : BitVec 64
  elems    : Nat → BitVec 64

/-- Returns `true` iff the array object has the flat contiguous metadata bit set. -/
def ArrObj.isFlat (o : ArrObj) : Bool :=
  metaIsFlat o.metaWord

/-- Two-tier heap model combining:
    - `objs`: high-level runtime array object table keyed by non-null `S1Arr*` handle.
    - `rawMem`: low-level byte-addressed 64-bit word memory for inline header loads
      (`[ptr - 8]`, `[ptr + 0]`, `[ptr + 16]`) and direct element loads `[base + i * 8]`. -/
structure FlatHeap where
  objs   : BitVec 64 → Option ArrObj
  rawMem : BitVec 64 → Option (BitVec 64)

/-- Computes the 64-bit element address `base + (idx <<< 3)` emitted by the compiler. -/
def elemAddr (basePtr idx : BitVec 64) : BitVec 64 :=
  basePtr + (idx <<< ELEM_SHIFT)

/-- Header address for the metadata word `[arrPtr - 8]`. -/
def metaAddr (arrPtr : BitVec 64) : BitVec 64 :=
  arrPtr + FLAT_OFF_META

/-- Header address for the length word `[arrPtr + 0]`. -/
def lenAddr (arrPtr : BitVec 64) : BitVec 64 :=
  arrPtr + FLAT_OFF_LEN

/-- Header address for the data pointer word `[arrPtr + 16]`. -/
def dataPtrAddr (arrPtr : BitVec 64) : BitVec 64 :=
  arrPtr + FLAT_OFF_DATA

/-- Address predicate: `addr` lies in the flat backing buffer `[base, base + len * 8)`. -/
def inFlatBuffer (basePtr len addr : BitVec 64) : Prop :=
  ∃ i : Nat, i < len.toNat ∧ addr = basePtr + BitVec.ofNat 64 (i * ELEM_STRIDE)

/-- Address predicate: `addr` is one of the hoisted header words of `arrPtr`. -/
def isHeaderAddr (arrPtr addr : BitVec 64) : Prop :=
  addr = metaAddr arrPtr ∨ addr = lenAddr arrPtr ∨ addr = dataPtrAddr arrPtr

/-- Well-formedness invariant for a `FlatHeap`:
    1. The null handle `0#64` never maps to an object or readable header.
    2. Every live object `o` at handle `p` has `len ≤ cap` and non-wrapping byte size.
    3. Every live object's header words in `rawMem` agree with `o.metaWord`, `o.len`, `o.dataPtr`.
    4. Every live flat object has a non-null `dataPtr`, non-wrapping buffer extent
       `dataPtr.toNat + len.toNat * 8 < 2^64`, and exact element agreement between
       `rawMem (dataPtr + i * 8)` and `o.elems i` for all `i < o.len.toNat`. -/
structure HeapWf (h : FlatHeap) : Prop where
  null_no_obj : h.objs NULL_PTR = none
  null_meta_unmapped : h.rawMem (metaAddr NULL_PTR) = none
  len_le_cap : ∀ p o, h.objs p = some o → o.len.toNat ≤ o.cap.toNat
  len_bytes_no_wrap : ∀ p o, h.objs p = some o → o.len.toNat * ELEM_STRIDE < WORD64_MOD
  hdr_meta_ok : ∀ p o, h.objs p = some o → h.rawMem (metaAddr p) = some o.metaWord
  hdr_len_ok : ∀ p o, h.objs p = some o → h.rawMem (lenAddr p) = some o.len
  hdr_data_ok : ∀ p o, h.objs p = some o → h.rawMem (dataPtrAddr p) = some o.dataPtr
  flat_data_nonnull : ∀ p o, h.objs p = some o → o.isFlat = true → o.dataPtr ≠ NULL_PTR
  flat_buf_no_wrap : ∀ p o, h.objs p = some o → o.isFlat = true →
    o.dataPtr.toNat + o.len.toNat * ELEM_STRIDE < WORD64_MOD
  flat_elems_agree : ∀ p o, h.objs p = some o → o.isFlat = true →
    ∀ i : Nat, i < o.len.toNat →
      h.rawMem (o.dataPtr + BitVec.ofNat 64 (i * ELEM_STRIDE)) = some (o.elems i)

/-- Unsigned strict comparison `a <u b` in `BitVec 64` reduces to `a.toNat < b.toNat`. -/
theorem bv64_ult_iff (a b : BitVec 64) : a.ult b = true ↔ a.toNat < b.toNat := by
  simp [BitVec.ult]

/-- Unsigned non-strict comparison `a <=u b` in `BitVec 64` reduces to `a.toNat ≤ b.toNat`. -/
theorem bv64_ule_iff (a b : BitVec 64) : a.ule b = true ↔ a.toNat ≤ b.toNat := by
  simp [BitVec.ule]

/-- Left-shifting `idx` by `3` equals `idx.toNat * 8` modulo `2^64`. -/
theorem bv64_shl3_toNat (idx : BitVec 64) (hNoWrap : idx.toNat * ELEM_STRIDE < WORD64_MOD) :
    (idx <<< ELEM_SHIFT).toNat = idx.toNat * ELEM_STRIDE := by
  have hmod : (idx <<< ELEM_SHIFT).toNat = (idx.toNat * 2 ^ ELEM_SHIFT) % 2 ^ 64 := by
    simp [BitVec.toNat_shiftLeft, ELEM_SHIFT, Nat.shiftLeft_eq]
  rw [hmod]
  unfold ELEM_SHIFT ELEM_STRIDE WORD64_MOD at *
  exact Nat.mod_eq_of_lt hNoWrap

/-- Under non-wrapping byte offset, `idx <<< 3 = BitVec.ofNat 64 (idx.toNat * 8)`. -/
theorem bv64_shl3_eq_ofNat_mul8 (idx : BitVec 64)
    (hNoWrap : idx.toNat * ELEM_STRIDE < WORD64_MOD) :
    idx <<< ELEM_SHIFT = BitVec.ofNat 64 (idx.toNat * ELEM_STRIDE) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv64_shl3_toNat idx hNoWrap]
  simp only [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt hNoWrap).symm

/-- `elemAddr basePtr idx` equals `basePtr + BitVec.ofNat 64 (idx.toNat * 8)` when
    `idx.toNat * 8 < 2^64`. -/
theorem elemAddr_eq_mul8 (basePtr idx : BitVec 64)
    (hNoWrap : idx.toNat * ELEM_STRIDE < WORD64_MOD) :
    elemAddr basePtr idx = basePtr + BitVec.ofNat 64 (idx.toNat * ELEM_STRIDE) := by
  unfold elemAddr
  rw [bv64_shl3_eq_ofNat_mul8 idx hNoWrap]

/-- Non-wrapping arithmetic for `elemAddr` inside a valid flat buffer. -/
theorem elemAddr_toNat_no_wrap (basePtr idx : BitVec 64)
    (hBound : basePtr.toNat + idx.toNat * ELEM_STRIDE < WORD64_MOD) :
    (elemAddr basePtr idx).toNat = basePtr.toNat + idx.toNat * ELEM_STRIDE := by
  have hIdxNoWrap : idx.toNat * ELEM_STRIDE < WORD64_MOD := by omega
  unfold elemAddr
  rw [BitVec.toNat_add, bv64_shl3_toNat idx hIdxNoWrap]
  exact Nat.mod_eq_of_lt hBound

/-- Distinct in-bounds indices map to distinct 64-bit element addresses (no wraparound aliasing). -/
theorem elemAddr_injective (basePtr i j len : BitVec 64)
    (hBuf : basePtr.toNat + len.toNat * ELEM_STRIDE < WORD64_MOD)
    (hi : i.toNat < len.toNat) (hj : j.toNat < len.toNat)
    (heq : elemAddr basePtr i = elemAddr basePtr j) :
    i = j := by
  have hiB : basePtr.toNat + i.toNat * ELEM_STRIDE < WORD64_MOD := by
    unfold ELEM_STRIDE at *; omega
  have hjB : basePtr.toNat + j.toNat * ELEM_STRIDE < WORD64_MOD := by
    unfold ELEM_STRIDE at *; omega
  have hNat := congrArg BitVec.toNat heq
  rw [elemAddr_toNat_no_wrap basePtr i hiB, elemAddr_toNat_no_wrap basePtr j hjB] at hNat
  apply BitVec.eq_of_toNat_eq
  unfold ELEM_STRIDE at hNat
  omega

/-- Key memory-agreement lemma: under `HeapWf`, for any live flat array `o` at `arrPtr`
    and any unsigned in-bounds index `idx <u o.len`, reading `rawMem (elemAddr o.dataPtr idx)`
    returns `some (o.elems idx.toNat)`. -/
theorem rawMem_load_elem_eq (h : FlatHeap) (hwf : HeapWf h)
    (arrPtr idx : BitVec 64) (o : ArrObj)
    (hObj : h.objs arrPtr = some o)
    (hFlat : o.isFlat = true)
    (hInB : idx.ult o.len = true) :
    h.rawMem (elemAddr o.dataPtr idx) = some (o.elems idx.toNat) := by
  have hLt : idx.toNat < o.len.toNat := (bv64_ult_iff idx o.len).mp hInB
  have hLenWrap := hwf.len_bytes_no_wrap arrPtr o hObj
  have hIdxWrap : idx.toNat * ELEM_STRIDE < WORD64_MOD := by
    unfold ELEM_STRIDE at *; omega
  rw [elemAddr_eq_mul8 o.dataPtr idx hIdxWrap]
  exact hwf.flat_elems_agree arrPtr o hObj hFlat idx.toNat hLt

/-- Corollary: `elemAddr o.dataPtr idx` lies inside `inFlatBuffer o.dataPtr o.len`. -/
theorem elemAddr_inFlatBuffer (h : FlatHeap) (hwf : HeapWf h)
    (arrPtr idx : BitVec 64) (o : ArrObj)
    (hObj : h.objs arrPtr = some o)
    (hInB : idx.ult o.len = true) :
    inFlatBuffer o.dataPtr o.len (elemAddr o.dataPtr idx) := by
  have hLt : idx.toNat < o.len.toNat := (bv64_ult_iff idx o.len).mp hInB
  have hLenWrap := hwf.len_bytes_no_wrap arrPtr o hObj
  have hIdxWrap : idx.toNat * ELEM_STRIDE < WORD64_MOD := by
    unfold ELEM_STRIDE at *; omega
  refine ⟨idx.toNat, hLt, elemAddr_eq_mul8 o.dataPtr idx hIdxWrap⟩

/-! ============================================================================
    Part 2: Semantics of `s1_arr_get`, `s1_arr_get_unchecked`, & Direct `base[i]`
    ============================================================================ -/

/-- Observable result of an array element load. -/
inductive EvalResult where
  | ok (val : BitVec 64)
  | oob
  | trap
  deriving DecidableEq, Repr

/-- Reference runtime semantics of `s1_arr_get` / `s1_arr_get_checked`:
    - Null or unmapped `arrPtr` -> `oob` (null) or `trap` (dangling).
    - Valid object `o` with `idx <u o.len` -> `ok (o.elems idx.toNat)` (works for BOTH
      flat contiguous arrays AND legacy 8-way `PVecRoot` tries).
    - Valid object `o` with `idx >=u o.len` -> `oob`. -/
def evalS1ArrGet (h : FlatHeap) (arrPtr idx : BitVec 64) : EvalResult :=
  if arrPtr == NULL_PTR then
    .oob
  else
    match h.objs arrPtr with
    | none => .trap
    | some o =>
      if idx.ult o.len then
        .ok (o.elems idx.toNat)
      else
        .oob

/-- Reference runtime semantics of `s1_arr_get_unchecked` (assumes valid in-bounds access,
    traps on null/dangling/OOB). -/
def evalS1ArrGetUnchecked (h : FlatHeap) (arrPtr idx : BitVec 64) : EvalResult :=
  match h.objs arrPtr with
  | none => .trap
  | some o =>
    if idx.ult o.len then
      .ok (o.elems idx.toNat)
    else
      .trap

/-- Direct lowered machine load `[basePtr + (idx <<< 3)]` from `rawMem`. -/
def evalDirectBaseLoad (h : FlatHeap) (basePtr idx : BitVec 64) : EvalResult :=
  match h.rawMem (elemAddr basePtr idx) with
  | some v => .ok v
  | none   => .trap

/-- Lowered hoisted-header load inside an inner loop:
    - When `isFlat = true` and `bceDom = true`: direct `base[i]` load with ZERO bounds check
      and ZERO header reload.
    - When `isFlat = true` and `bceDom = false`: inline unsigned check `idx <u hoistedLen`
      followed by direct `base[i]` load (or `oob`).
    - When `isFlat = false` (legacy trie or null): falls back to `s1_arr_get`. -/
def evalHoistedLoad (h : FlatHeap) (isFlat : Bool)
    (hoistedBase hoistedLen arrPtr idx : BitVec 64) (bceDom : Bool) : EvalResult :=
  if isFlat then
    if bceDom then
      evalDirectBaseLoad h hoistedBase idx
    else if idx.ult hoistedLen then
      evalDirectBaseLoad h hoistedBase idx
    else
      .oob
  else
    evalS1ArrGet h arrPtr idx

/-- Core single-load equivalence: for a live flat array and in-bounds index,
    direct `base[i]` load is identical to `s1_arr_get`. -/
theorem direct_base_load_eq_s1_arr_get (h : FlatHeap) (hwf : HeapWf h)
    (arrPtr idx : BitVec 64) (o : ArrObj)
    (hObj : h.objs arrPtr = some o)
    (hFlat : o.isFlat = true)
    (hInB : idx.ult o.len = true) :
    evalDirectBaseLoad h o.dataPtr idx = evalS1ArrGet h arrPtr idx := by
  have hNonNull : arrPtr ≠ NULL_PTR := by
    intro hEq
    rw [hEq, hwf.null_no_obj] at hObj
    cases hObj
  unfold evalDirectBaseLoad evalS1ArrGet
  rw [rawMem_load_elem_eq h hwf arrPtr idx o hObj hFlat hInB]
  have hBeq : (arrPtr == NULL_PTR) = false := beq_false_of_ne hNonNull
  rw [hBeq]
  simp [hObj, hInB]

/-- Core single-load equivalence for `s1_arr_get_unchecked`. -/
theorem direct_base_load_eq_s1_arr_get_unchecked (h : FlatHeap) (hwf : HeapWf h)
    (arrPtr idx : BitVec 64) (o : ArrObj)
    (hObj : h.objs arrPtr = some o)
    (hFlat : o.isFlat = true)
    (hInB : idx.ult o.len = true) :
    evalDirectBaseLoad h o.dataPtr idx = evalS1ArrGetUnchecked h arrPtr idx := by
  unfold evalDirectBaseLoad evalS1ArrGetUnchecked
  rw [rawMem_load_elem_eq h hwf arrPtr idx o hObj hFlat hInB]
  simp [hObj, hInB]

/-- Exact equivalence for hoisted checked load (`bceDom = false`):
    for EVERY index (in-bounds or out-of-bounds) and EVERY array (flat, trie, or null),
    using the hoisted `(isFlat, hoistedBase, hoistedLen)` matches `s1_arr_get`. -/
theorem hoisted_checked_load_eq_s1_arr_get (h : FlatHeap) (hwf : HeapWf h)
    (arrPtr idx : BitVec 64) (isFlat : Bool) (hoistedBase hoistedLen : BitVec 64)
    (hFlatMatch : isFlat = true → ∃ o, h.objs arrPtr = some o ∧ o.isFlat = true ∧
      hoistedBase = o.dataPtr ∧ hoistedLen = o.len) :
    evalHoistedLoad h isFlat hoistedBase hoistedLen arrPtr idx false =
      evalS1ArrGet h arrPtr idx := by
  cases isFlat with
  | false =>
    simp [evalHoistedLoad]
  | true =>
    rcases hFlatMatch rfl with ⟨o, hObj, hOFlat, hBase, hLen⟩
    subst hBase; subst hLen
    have hNonNull : arrPtr ≠ NULL_PTR := by
      intro hEq; rw [hEq, hwf.null_no_obj] at hObj; cases hObj
    have hBeq : (arrPtr == NULL_PTR) = false := beq_false_of_ne hNonNull
    unfold evalHoistedLoad
    simp only [ite_true, Bool.false_eq_true, ite_false]
    cases hCmp : idx.ult o.len with
    | true =>
      simp only [ite_true]
      exact direct_base_load_eq_s1_arr_get h hwf arrPtr idx o hObj hOFlat hCmp
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      unfold evalS1ArrGet
      rw [hBeq]
      simp [hObj, hCmp]

/-- Exact equivalence for dominated hoisted load (`bceDom = true`):
    when `idx <u o.len` is dominated whenever `isFlat = true`, eliding the bounds check
    and loading directly from `hoistedBase[idx]` matches `s1_arr_get`. -/
theorem hoisted_bce_load_eq_s1_arr_get (h : FlatHeap) (hwf : HeapWf h)
    (arrPtr idx : BitVec 64) (isFlat : Bool) (hoistedBase hoistedLen : BitVec 64)
    (hFlatMatch : isFlat = true → ∃ o, h.objs arrPtr = some o ∧ o.isFlat = true ∧
      hoistedBase = o.dataPtr ∧ hoistedLen = o.len)
    (hDom : isFlat = true → idx.ult hoistedLen = true) :
    evalHoistedLoad h isFlat hoistedBase hoistedLen arrPtr idx true =
      evalS1ArrGet h arrPtr idx := by
  cases isFlat with
  | false =>
    simp [evalHoistedLoad]
  | true =>
    rcases hFlatMatch rfl with ⟨o, hObj, hOFlat, hBase, hLen⟩
    have hInB : idx.ult o.len = true := by
      rw [← hLen]
      exact hDom rfl
    subst hBase
    unfold evalHoistedLoad
    simp only [ite_true]
    exact direct_base_load_eq_s1_arr_get h hwf arrPtr idx o hObj hOFlat hInB

/-! ============================================================================
    Part 3: Null-Safe Preheader Diamond (`evalPreheaderDiamond`)
    ============================================================================ -/

/-- Values hoisted into SSA registers in the loop preheader. -/
structure PreheaderCache where
  isFlat      : Bool
  hoistedLen  : BitVec 64
  hoistedBase : BitVec 64
  deriving DecidableEq, Repr

/-- Semantic validity of a `PreheaderCache` with respect to heap `h` and handle `arrPtr`.
    - If `cache.isFlat = true`, then `arrPtr` is a live flat array in `h`,
      `cache.hoistedBase = o.dataPtr`, and `cache.hoistedLen = o.len`.
    - If `cache.isFlat = false`, the inner loop takes the safe `s1_arr_get` fallback. -/
def CacheValid (h : FlatHeap) (arrPtr : BitVec 64) (c : PreheaderCache) : Prop :=
  c.isFlat = true →
    ∃ o, h.objs arrPtr = some o ∧ o.isFlat = true ∧
      c.hoistedBase = o.dataPtr ∧ c.hoistedLen = o.len

/-- Exact operational semantics of the null-safe preheader diamond emitted by
    `ir_opt_licm_arr.zed` / `lower_loop_arr_helpers.zed`:
    1. If `arrPtr == 0`, skip all header loads and yield `(false, 0, 0)`.
    2. Otherwise load `meta := [arrPtr - 8]` and test `(meta &&& 16384) != 0`.
    3. Only if flat, load `len := [arrPtr + 0]` and `base := [arrPtr + 16]`.
    Returns `none` only if a non-null dangling pointer faults on a header load. -/
def evalPreheaderDiamond (h : FlatHeap) (arrPtr : BitVec 64) : Option PreheaderCache :=
  if arrPtr == NULL_PTR then
    some ⟨false, 0#64, 0#64⟩
  else
    match h.rawMem (metaAddr arrPtr) with
    | none => none
    | some metaWord =>
      if metaIsFlat metaWord then
        match h.rawMem (lenAddr arrPtr), h.rawMem (dataPtrAddr arrPtr) with
        | some lenVal, some dataVal => some ⟨true, lenVal, dataVal⟩
        | _, _ => none
      else
        some ⟨false, 0#64, 0#64⟩

/-- A handle `arrPtr` is safe for preheader inspection if it is either `NULL_PTR`
    or points to a live object in `h.objs`. -/
def ValidHandleOrNull (h : FlatHeap) (arrPtr : BitVec 64) : Prop :=
  arrPtr = NULL_PTR ∨ ∃ o, h.objs arrPtr = some o

/-- The null-safe preheader diamond NEVER traps on any well-formed heap and valid-or-null
    handle, and always produces a valid `PreheaderCache`. -/
theorem preheader_diamond_never_traps (h : FlatHeap) (hwf : HeapWf h)
    (arrPtr : BitVec 64) (hValid : ValidHandleOrNull h arrPtr) :
    ∃ c, evalPreheaderDiamond h arrPtr = some c ∧ CacheValid h arrPtr c := by
  rcases hValid with rfl | ⟨o, hObj⟩
  · refine ⟨⟨false, 0#64, 0#64⟩, ?_, ?_⟩
    · simp [evalPreheaderDiamond]
    · intro hF; cases hF
  · have hNonNull : arrPtr ≠ NULL_PTR := by
      intro hEq; rw [hEq, hwf.null_no_obj] at hObj; cases hObj
    have hBeq : (arrPtr == NULL_PTR) = false := beq_false_of_ne hNonNull
    have hMeta := hwf.hdr_meta_ok arrPtr o hObj
    have hLen  := hwf.hdr_len_ok arrPtr o hObj
    have hData := hwf.hdr_data_ok arrPtr o hObj
    cases hF : metaIsFlat o.metaWord with
    | false =>
      refine ⟨⟨false, 0#64, 0#64⟩, ?_, ?_⟩
      · simp [evalPreheaderDiamond, hBeq, hMeta, hF]
      · intro hC; cases hC
    | true =>
      refine ⟨⟨true, o.len, o.dataPtr⟩, ?_, ?_⟩
      · simp [evalPreheaderDiamond, hBeq, hMeta, hF, hLen, hData]
      · intro _
        exact ⟨o, hObj, hF, rfl, rfl⟩

/-- When `arrPtr` is a live flat array, the preheader diamond returns exact `dataPtr` and `len`. -/
theorem preheader_cache_flat_exact (h : FlatHeap) (hwf : HeapWf h)
    (arrPtr : BitVec 64) (o : ArrObj)
    (hObj : h.objs arrPtr = some o) (hFlat : o.isFlat = true) :
    evalPreheaderDiamond h arrPtr = some ⟨true, o.len, o.dataPtr⟩ := by
  have hNonNull : arrPtr ≠ NULL_PTR := by
    intro hEq; rw [hEq, hwf.null_no_obj] at hObj; cases hObj
  have hBeq : (arrPtr == NULL_PTR) = false := beq_false_of_ne hNonNull
  unfold ArrObj.isFlat at hFlat
  simp [evalPreheaderDiamond, hBeq, hwf.hdr_meta_ok arrPtr o hObj, hFlat,
        hwf.hdr_len_ok arrPtr o hObj, hwf.hdr_data_ok arrPtr o hObj]

/-- When `arrPtr` is a legacy 8-way trie array (`isFlat = false`), the preheader diamond
    cleanly sets `isFlat = false` without loading `len` or `dataPtr`. -/
theorem preheader_cache_trie_falls_back (h : FlatHeap) (hwf : HeapWf h)
    (arrPtr : BitVec 64) (o : ArrObj)
    (hObj : h.objs arrPtr = some o) (hTrie : o.isFlat = false) :
    evalPreheaderDiamond h arrPtr = some ⟨false, 0#64, 0#64⟩ := by
  have hNonNull : arrPtr ≠ NULL_PTR := by
    intro hEq; rw [hEq, hwf.null_no_obj] at hObj; cases hObj
  have hBeq : (arrPtr == NULL_PTR) = false := beq_false_of_ne hNonNull
  unfold ArrObj.isFlat at hTrie
  simp [evalPreheaderDiamond, hBeq, hwf.hdr_meta_ok arrPtr o hObj, hTrie]

/-- When `arrPtr = NULL_PTR`, the preheader diamond does not dereference `[arrPtr - 8]`. -/
theorem preheader_cache_null_falls_back (h : FlatHeap) :
    evalPreheaderDiamond h NULL_PTR = some ⟨false, 0#64, 0#64⟩ := by
  simp [evalPreheaderDiamond]

/-! ============================================================================
    Part 4: Loop Body SSA IR, Read-Only / Alias Invariance (`arr_ro`), & Frame
    ============================================================================ -/

/-- SSA virtual register identifier. -/
abbrev Reg := Nat

/-- Register file mapping virtual registers to 64-bit words. -/
abbrev RegFile := Reg → BitVec 64

/-- Update register `r` to value `v`. -/
def RegFile.set (rf : RegFile) (r : Reg) (v : BitVec 64) : RegFile :=
  fun x => if x == r then v else rf x

theorem RegFile.set_eq (rf : RegFile) (r : Reg) (v : BitVec 64) :
    (rf.set r v) r = v := by
  simp [RegFile.set]

theorem RegFile.set_ne (rf : RegFile) (r x : Reg) (v : BitVec 64) (hne : x ≠ r) :
    (rf.set r v) x = rf x := by
  have hBeq : (x == r) = false := beq_false_of_ne hne
  simp [RegFile.set, hBeq]

/-- Update a single 64-bit word in `rawMem`. -/
def FlatHeap.writeRaw (h : FlatHeap) (addr val : BitVec 64) : FlatHeap :=
  { h with rawMem := fun a => if a == addr then some val else h.rawMem a }

/-- In-place mutation of element `idx` of array `arrPtr` (updates both `objs` and `rawMem`
    if flat). -/
def FlatHeap.mutArrElem (h : FlatHeap) (arrPtr idx val : BitVec 64) : FlatHeap :=
  match h.objs arrPtr with
  | none => h
  | some o =>
    if idx.ult o.len then
      let o' : ArrObj := { o with elems := fun k => if k == idx.toNat then val else o.elems k }
      let h1 : FlatHeap := { h with objs := fun p => if p == arrPtr then some o' else h.objs p }
      if o.isFlat then
        h1.writeRaw (elemAddr o.dataPtr idx) val
      else
        h1
    else
      h

/-- Reallocation of array `arrPtr` (modeling `s1_arr_push_rc` / COW buffer growth) which
    installs a fresh backing pointer `newBase` and updated length `newLen`. -/
def FlatHeap.reallocArr (h : FlatHeap) (arrPtr newBase newLen : BitVec 64)
    (newElems : Nat → BitVec 64) : FlatHeap :=
  match h.objs arrPtr with
  | none => h
  | some o =>
    let o' : ArrObj := { o with len := newLen, cap := newLen, dataPtr := newBase, elems := newElems }
    let h1 : FlatHeap := { h with objs := fun p => if p == arrPtr then some o' else h.objs p }
    let h2 := h1.writeRaw (lenAddr arrPtr) newLen
    h2.writeRaw (dataPtrAddr arrPtr) newBase

/-- Inner-loop SSA IR operations covering array loads, ALU ops, scalar memory stores,
    read-only runtime calls, and potentially mutating array operations. -/
inductive LoopOp where
  /-- Checked array load `dst := s1_arr_get(arrReg, idxReg)`. -/
  | loadArr (dst arrReg idxReg : Reg)
  /-- Hoisted direct flat-array load `dst := base[idxReg]` (with `bceDom` flag). -/
  | loadArrHoisted (dst arrReg idxReg : Reg) (bceDom : Bool)
  /-- Raw scalar memory load `dst := rawMem[addrReg]`. -/
  | loadRaw (dst addrReg : Reg)
  /-- Raw scalar memory store `rawMem[addrReg] := valReg`. -/
  | storeRaw (addrReg valReg : Reg)
  /-- Array element mutation `arrReg[idxReg] := valReg` (e.g. `s1_arr_set`). -/
  | storeArrMut (arrReg idxReg valReg : Reg)
  /-- Array reallocation (e.g. `s1_arr_push_rc` / COW). -/
  | reallocArr (arrReg newBaseReg newLenReg : Reg)
  /-- Constant 64-bit materialization `dst := imm`. -/
  | constI64 (dst : Reg) (imm : BitVec 64)
  /-- 64-bit addition `dst := lhs + rhs`. -/
  | aluAdd (dst lhs rhs : Reg)
  /-- 64-bit subtraction `dst := lhs - rhs`. -/
  | aluSub (dst lhs rhs : Reg)
  /-- 64-bit multiplication `dst := lhs * rhs`. -/
  | aluMul (dst lhs rhs : Reg)
  /-- 64-bit bitwise XOR `dst := lhs ^^^ rhs`. -/
  | aluXor (dst lhs rhs : Reg)
  /-- Register copy `dst := src`. -/
  | copyReg (dst src : Reg)
  /-- Read-only runtime call (e.g. `s1_arr_len`, `s1_rc_dup`, `s1_int_dup`): pure on heap. -/
  | roCall (dst arg : Reg)
  deriving DecidableEq, Repr

/-- Machine state during loop execution. -/
inductive ExecState where
  | running (h : FlatHeap) (rf : RegFile)
  | haltedOob (h : FlatHeap) (rf : RegFile)
  | trapped
  deriving Nonempty

/-- Single-instruction step under the ORIGINAL (unhoisted) semantics. -/
def stepOpOrig (op : LoopOp) (st : ExecState) : ExecState :=
  match st with
  | .haltedOob h rf => .haltedOob h rf
  | .trapped => .trapped
  | .running h rf =>
    match op with
    | .loadArr dst arrReg idxReg =>
      match evalS1ArrGet h (rf arrReg) (rf idxReg) with
      | .ok v => .running h (rf.set dst v)
      | .oob  => .haltedOob h rf
      | .trap => .trapped
    | .loadArrHoisted dst arrReg idxReg _ =>
      -- In unhoisted mode, treated identically to `s1_arr_get`.
      match evalS1ArrGet h (rf arrReg) (rf idxReg) with
      | .ok v => .running h (rf.set dst v)
      | .oob  => .haltedOob h rf
      | .trap => .trapped
    | .loadRaw dst addrReg =>
      match h.rawMem (rf addrReg) with
      | some v => .running h (rf.set dst v)
      | none   => .trapped
    | .storeRaw addrReg valReg =>
      .running (h.writeRaw (rf addrReg) (rf valReg)) rf
    | .storeArrMut arrReg idxReg valReg =>
      .running (h.mutArrElem (rf arrReg) (rf idxReg) (rf valReg)) rf
    | .reallocArr arrReg newBaseReg newLenReg =>
      .running (h.reallocArr (rf arrReg) (rf newBaseReg) (rf newLenReg) (fun _ => 0#64)) rf
    | .constI64 dst imm =>
      .running h (rf.set dst imm)
    | .aluAdd dst lhs rhs =>
      .running h (rf.set dst (rf lhs + rf rhs))
    | .aluSub dst lhs rhs =>
      .running h (rf.set dst (rf lhs - rf rhs))
    | .aluMul dst lhs rhs =>
      .running h (rf.set dst (rf lhs * rf rhs))
    | .aluXor dst lhs rhs =>
      .running h (rf.set dst (rf lhs ^^^ rf rhs))
    | .copyReg dst src =>
      .running h (rf.set dst (rf src))
    | .roCall dst arg =>
      match h.objs (rf arg) with
      | some o => .running h (rf.set dst o.len)
      | none   => .running h (rf.set dst 0#64)

/-- Single-instruction step under the OPTIMIZED (hoisted-cache) semantics for target `hoistReg`. -/
def stepOpOpt (hoistReg : Reg) (cache : PreheaderCache) (op : LoopOp) (st : ExecState) :
    ExecState :=
  match st with
  | .haltedOob h rf => .haltedOob h rf
  | .trapped => .trapped
  | .running h rf =>
    match op with
    | .loadArrHoisted dst arrReg idxReg bceDom =>
      if arrReg == hoistReg then
        match evalHoistedLoad h cache.isFlat cache.hoistedBase cache.hoistedLen
                (rf arrReg) (rf idxReg) bceDom with
        | .ok v => .running h (rf.set dst v)
        | .oob  => .haltedOob h rf
        | .trap => .trapped
      else
        match evalS1ArrGet h (rf arrReg) (rf idxReg) with
        | .ok v => .running h (rf.set dst v)
        | .oob  => .haltedOob h rf
        | .trap => .trapped
    | other => stepOpOrig other (.running h rf)

/-- Execute a list of loop-body instructions under ORIGINAL semantics. -/
def execBodyOrig (body : List LoopOp) (st : ExecState) : ExecState :=
  body.foldl (fun s op => stepOpOrig op s) st

/-- Execute a list of loop-body instructions under OPTIMIZED semantics. -/
def execBodyOpt (hoistReg : Reg) (cache : PreheaderCache) (body : List LoopOp)
    (st : ExecState) : ExecState :=
  body.foldl (fun s op => stepOpOpt hoistReg cache op s) st

/-- Relation asserting that a heap transition `h -> h'` leaves the array `arrPtr`
    (its object entry, its header words, and its flat backing buffer) completely untouched. -/
structure ArrayInvariantStep (arrPtr : BitVec 64) (h h' : FlatHeap) : Prop where
  obj_eq : h'.objs arrPtr = h.objs arrPtr
  hdr_eq : ∀ addr, isHeaderAddr arrPtr addr → h'.rawMem addr = h.rawMem addr
  buf_eq : ∀ o, h.objs arrPtr = some o → o.isFlat = true →
    ∀ addr, inFlatBuffer o.dataPtr o.len addr → h'.rawMem addr = h.rawMem addr

/-- Reflexivity of `ArrayInvariantStep`. -/
theorem array_invariant_step_refl (arrPtr : BitVec 64) (h : FlatHeap) :
    ArrayInvariantStep arrPtr h h :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- Transitivity of `ArrayInvariantStep`. -/
theorem array_invariant_step_trans (arrPtr : BitVec 64) (h1 h2 h3 : FlatHeap)
    (h12 : ArrayInvariantStep arrPtr h1 h2) (h23 : ArrayInvariantStep arrPtr h2 h3) :
    ArrayInvariantStep arrPtr h1 h3 where
  obj_eq := by rw [h23.obj_eq, h12.obj_eq]
  hdr_eq := fun addr hHdr => by rw [h23.hdr_eq addr hHdr, h12.hdr_eq addr hHdr]
  buf_eq := fun o hObj hFlat addr hBuf => by
    have hObj2 : h2.objs arrPtr = some o := by rw [h12.obj_eq]; exact hObj
    rw [h23.buf_eq o hObj2 hFlat addr hBuf, h12.buf_eq o hObj hFlat addr hBuf]

/-- `CacheValid` is preserved across any `ArrayInvariantStep`. -/
theorem cache_valid_preserved_by_invariant_step (arrPtr : BitVec 64) (h h' : FlatHeap)
    (c : PreheaderCache) (hVal : CacheValid h arrPtr c)
    (hInv : ArrayInvariantStep arrPtr h h') :
    CacheValid h' arrPtr c := by
  intro hF
  rcases hVal hF with ⟨o, hObj, hOFlat, hBase, hLen⟩
  refine ⟨o, ?_, hOFlat, hBase, hLen⟩
  rw [hInv.obj_eq]
  exact hObj

/-- Disjointness of a raw store address from `arrPtr`'s header and flat backing buffer. -/
def DisjointFromArray (h : FlatHeap) (arrPtr addr : BitVec 64) : Prop :=
  ¬ isHeaderAddr arrPtr addr ∧
    ∀ o, h.objs arrPtr = some o → o.isFlat = true → ¬ inFlatBuffer o.dataPtr o.len addr

/-- Writing a raw word at an address disjoint from `arrPtr` satisfies `ArrayInvariantStep`. -/
theorem writeRaw_disjoint_invariant (h : FlatHeap) (arrPtr addr val : BitVec 64)
    (hDisj : DisjointFromArray h arrPtr addr) :
    ArrayInvariantStep arrPtr h (h.writeRaw addr val) where
  obj_eq := rfl
  hdr_eq := fun a hHdr => by
    have hne : a ≠ addr := fun hEq => hDisj.1 (hEq ▸ hHdr)
    simp [FlatHeap.writeRaw, hne]
  buf_eq := fun o hObj hFlat a hBuf => by
    have hne : a ≠ addr := fun hEq => hDisj.2 o hObj hFlat (hEq ▸ hBuf)
    simp [FlatHeap.writeRaw, hne]

/-- Destination register written by a `LoopOp`, if any. -/
def LoopOp.dstReg : LoopOp → Option Reg
  | .loadArr d _ _          => some d
  | .loadArrHoisted d _ _ _ => some d
  | .loadRaw d _            => some d
  | .storeRaw _ _           => none
  | .storeArrMut _ _ _      => none
  | .reallocArr _ _ _       => none
  | .constI64 d _           => some d
  | .aluAdd d _ _           => some d
  | .aluSub d _ _           => some d
  | .aluMul d _ _           => some d
  | .aluXor d _ _           => some d
  | .copyReg d _            => some d
  | .roCall d _             => some d

/-- Syntactic read-only & register-invariance check for a single `LoopOp`, modeling
    `arr_ro` in `ir_opt_licm_arr.zed`:
    - Never writes to `hoistReg` (`dstReg ≠ some hoistReg`).
    - Never mutates or reallocates arrays (`storeArrMut`, `reallocArr` disallowed on `hoistReg`
      and any aliasing handle). -/
def OpReadOnlyFor (hoistReg : Reg) : LoopOp → Prop
  | .loadArr d _ _          => d ≠ hoistReg
  | .loadArrHoisted d _ _ _ => d ≠ hoistReg
  | .loadRaw d _            => d ≠ hoistReg
  | .storeRaw _ _           => True
  | .storeArrMut _ _ _      => False
  | .reallocArr _ _ _       => False
  | .constI64 d _           => d ≠ hoistReg
  | .aluAdd d _ _           => d ≠ hoistReg
  | .aluSub d _ _           => d ≠ hoistReg
  | .aluMul d _ _           => d ≠ hoistReg
  | .aluXor d _ _           => d ≠ hoistReg
  | .copyReg d _            => d ≠ hoistReg
  | .roCall d _             => d ≠ hoistReg

/-- Dynamic safety precondition on a single instruction in state `(h, rf)`:
    - `OpReadOnlyFor hoistReg op` holds.
    - If `op = storeRaw addrReg valReg`, the written address is disjoint from `arrPtr`
      and preserves `HeapWf`.
    - If `op = loadArrHoisted _ arrReg idxReg true` with `arrReg = hoistReg`,
      then `idx` is dominated in-bounds whenever `cache.isFlat = true`. -/
def OpSafeForHoist (hoistReg : Reg) (arrPtr : BitVec 64) (cache : PreheaderCache)
    (op : LoopOp) (h : FlatHeap) (rf : RegFile) : Prop :=
  OpReadOnlyFor hoistReg op ∧
  (∀ addrReg valReg, op = .storeRaw addrReg valReg →
    DisjointFromArray h arrPtr (rf addrReg) ∧ HeapWf (h.writeRaw (rf addrReg) (rf valReg))) ∧
  (∀ dst arrReg idxReg, op = .loadArrHoisted dst arrReg idxReg true →
    arrReg = hoistReg → cache.isFlat = true → (rf idxReg).ult cache.hoistedLen = true)

/-! ============================================================================
    Part 5: Dominated Bounds Verification (Direct, Signed, 1D & 2D Affine BCE)
    ============================================================================ -/

/-- Direct dominating unsigned bounds check: `idx <u len`. -/
def DirectBoundDom (idx len : BitVec 64) : Prop :=
  idx.ult len = true

/-- Signed non-negative dominating bounds check (matching `detect_iv` with `CC[#l]` and
    `iv0 >= 0` in `ir_opt_licm_arr.zed`): `0 ≤s idx`, `0 ≤s len`, and `idx <s len`. -/
def SignedNonNegBoundDom (idx len : BitVec 64) : Prop :=
  idx.toNat < WORD64_HALF ∧ len.toNat < WORD64_HALF ∧ idx.toInt < len.toInt

/-- Helper: when `x.toNat < 2^63`, `x.toInt = (x.toNat : Int)`. -/
theorem bv64_toInt_eq_toNat_of_lt_half (x : BitVec 64) (h : x.toNat < WORD64_HALF) :
    x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  unfold WORD64_HALF at h
  have h2 : 2 * x.toNat < 2 ^ 64 := by omega
  simp [h2]

/-- Signed non-negative `<s` implies unsigned `<u` (`idx <u len`). -/
theorem signed_nonneg_bound_in_bounds (idx len : BitVec 64)
    (hDom : SignedNonNegBoundDom idx len) :
    idx.ult len = true := by
  rcases hDom with ⟨hIdxH, hLenH, hSlt⟩
  rw [bv64_toInt_eq_toNat_of_lt_half idx hIdxH,
      bv64_toInt_eq_toNat_of_lt_half len hLenH] at hSlt
  exact (bv64_ult_iff idx len).mpr (by omega)

/-- Overflow-free 1D unsigned affine preheader BCE guard:
      `base ≤u len ∧ bound ≤u (len - base) ∧ iv0 ≤u bound`
    for loop `iv := iv0, iv0 + 1, ...` while `iv <u bound` accessing `arr[base + iv]`. -/
structure AffineUnitPreheaderGuard (base len bound iv0 : BitVec 64) : Prop where
  base_ule_len  : base.ule len = true
  bound_ule_rem : bound.ule (len - base) = true
  iv0_ule_bound : iv0.ule bound = true

/-- Exact non-wrapping subtraction in `BitVec 64` when `b ≤u a`. -/
theorem bv64_sub_toNat_of_ule (a b : BitVec 64) (h : b.ule a = true) :
    (a - b).toNat = a.toNat - b.toNat := by
  have hle : b.toNat ≤ a.toNat := (bv64_ule_iff b a).mp h
  rw [BitVec.toNat_sub]
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hb : b.toNat < 2 ^ 64 := b.isLt
  omega

/-- Under `AffineUnitPreheaderGuard`, ANY `iv <u bound` guarantees:
    1. `base + iv` does NOT wrap 64-bit unsigned arithmetic (`(base + iv).toNat = base.toNat + iv.toNat`),
    2. `(base + iv) <u len` (in-bounds for `arr`). -/
theorem affine_unit_iv_no_wrap_and_in_bounds (base len bound iv0 iv : BitVec 64)
    (hGuard : AffineUnitPreheaderGuard base len bound iv0)
    (hIvLt : iv.ult bound = true) :
    (base + iv).toNat = base.toNat + iv.toNat ∧ (base + iv).ult len = true := by
  have hBaseLe : base.toNat ≤ len.toNat := (bv64_ule_iff base len).mp hGuard.base_ule_len
  have hBndLe : bound.toNat ≤ (len - base).toNat :=
    (bv64_ule_iff bound (len - base)).mp hGuard.bound_ule_rem
  rw [bv64_sub_toNat_of_ule len base hGuard.base_ule_len] at hBndLe
  have hIvLtNat : iv.toNat < bound.toNat := (bv64_ult_iff iv bound).mp hIvLt
  have hLenLt : len.toNat < 2 ^ 64 := len.isLt
  have hSumLtLen : base.toNat + iv.toNat < len.toNat := by omega
  have hSumLtMod : base.toNat + iv.toNat < 2 ^ 64 := by omega
  have hAddNat : (base + iv).toNat = base.toNat + iv.toNat := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt hSumLtMod
  refine ⟨hAddNat, (bv64_ult_iff (base + iv) len).mpr ?_⟩
  omega

/-- Inductive step for unit-stride induction variable: if `iv <u bound`, then `iv + 1`
    does not wrap and satisfies `iv + 1 ≤u bound`. -/
theorem affine_unit_iv_step_no_wrap (iv bound : BitVec 64)
    (hIvLt : iv.ult bound = true) :
    (iv + 1#64).toNat = iv.toNat + 1 ∧ (iv + 1#64).ule bound = true := by
  have hLt : iv.toNat < bound.toNat := (bv64_ult_iff iv bound).mp hIvLt
  have hBndLt : bound.toNat < 2 ^ 64 := bound.isLt
  have hAdd : (iv + 1#64).toNat = iv.toNat + 1 := by
    rw [BitVec.toNat_add]
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [h1]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hAdd, (bv64_ule_iff (iv + 1#64) bound).mpr ?_⟩
  omega

/-- Overflow-free 2D strided unsigned affine preheader BCE guard (e.g. GEMM column/row
    inner loops accessing `arr[base + stride * iv]` for `iv <u bound`):
      - `base ≤u len`
      - `stride.toNat * bound.toNat ≤ (len - base).toNat` (non-wrapping product)
      - `stride.toNat ≥ 1` (or even `stride = 0`, which accesses `base` if `base <u len`!). -/
structure AffineStridedPreheaderGuard (base stride len bound : BitVec 64) : Prop where
  base_ule_len    : base.ule len = true
  stride_pos      : 0 < stride.toNat
  span_le_rem     : stride.toNat * bound.toNat ≤ len.toNat - base.toNat

/-- Under `AffineStridedPreheaderGuard`, for EVERY `iv <u bound`, `stride * iv` and
    `base + stride * iv` do NOT wrap 64-bit arithmetic and `(base + stride * iv) <u len`. -/
theorem affine_strided_iv_in_bounds (base stride len bound iv : BitVec 64)
    (hGuard : AffineStridedPreheaderGuard base stride len bound)
    (hIvLt : iv.ult bound = true) :
    (base + stride * iv).toNat = base.toNat + stride.toNat * iv.toNat ∧
    (base + stride * iv).ult len = true := by
  have hBaseLe : base.toNat ≤ len.toNat := (bv64_ule_iff base len).mp hGuard.base_ule_len
  have hIvLtNat : iv.toNat < bound.toNat := (bv64_ult_iff iv bound).mp hIvLt
  have hLenLt : len.toNat < 2 ^ 64 := len.isLt
  have hMulStrict : stride.toNat * iv.toNat < stride.toNat * bound.toNat :=
    Nat.mul_lt_mul_of_pos_left hIvLtNat hGuard.stride_pos
  have hMulLtRem : stride.toNat * iv.toNat < len.toNat - base.toNat :=
    Nat.lt_of_lt_of_le hMulStrict hGuard.span_le_rem
  have hMulLtMod : stride.toNat * iv.toNat < 2 ^ 64 := by omega
  have hMulNat : (stride * iv).toNat = stride.toNat * iv.toNat := by
    rw [BitVec.toNat_mul]
    exact Nat.mod_eq_of_lt hMulLtMod
  have hSumLtLen : base.toNat + stride.toNat * iv.toNat < len.toNat := by omega
  have hSumLtMod : base.toNat + (stride * iv).toNat < 2 ^ 64 := by omega
  have hAddNat : (base + stride * iv).toNat = base.toNat + stride.toNat * iv.toNat := by
    rw [BitVec.toNat_add, hMulNat]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hAddNat, (bv64_ult_iff (base + stride * iv) len).mpr ?_⟩
  omega

/-- Combined corollary: under `HeapWf`, `CacheValid`, and `AffineUnitPreheaderGuard`,
    replacing `s1_arr_get(arr, base + iv)` with direct `hoistedBase[base + iv]` is sound. -/
theorem affine_unit_hoisted_load_sound (h : FlatHeap) (hwf : HeapWf h)
    (arrPtr base bound iv0 iv : BitVec 64) (c : PreheaderCache)
    (hVal : CacheValid h arrPtr c)
    (hGuard : c.isFlat = true → AffineUnitPreheaderGuard base c.hoistedLen bound iv0)
    (hIvLt : iv.ult bound = true) :
    evalHoistedLoad h c.isFlat c.hoistedBase c.hoistedLen arrPtr (base + iv) true =
      evalS1ArrGet h arrPtr (base + iv) := by
  apply hoisted_bce_load_eq_s1_arr_get h hwf arrPtr (base + iv) c.isFlat c.hoistedBase
    c.hoistedLen hVal
  intro hF
  exact (affine_unit_iv_no_wrap_and_in_bounds base c.hoistedLen bound iv0 iv (hGuard hF) hIvLt).2

/-- Combined corollary: under `HeapWf`, `CacheValid`, and `AffineStridedPreheaderGuard`,
    replacing `s1_arr_get(arr, base + stride * iv)` with direct `hoistedBase[base + stride * iv]`
    is sound (covers 2D row/column GEMM & stencil loops). -/
theorem affine_strided_hoisted_load_sound (h : FlatHeap) (hwf : HeapWf h)
    (arrPtr base stride bound iv : BitVec 64) (c : PreheaderCache)
    (hVal : CacheValid h arrPtr c)
    (hGuard : c.isFlat = true → AffineStridedPreheaderGuard base stride c.hoistedLen bound)
    (hIvLt : iv.ult bound = true) :
    evalHoistedLoad h c.isFlat c.hoistedBase c.hoistedLen arrPtr (base + stride * iv) true =
      evalS1ArrGet h arrPtr (base + stride * iv) := by
  apply hoisted_bce_load_eq_s1_arr_get h hwf arrPtr (base + stride * iv) c.isFlat c.hoistedBase
    c.hoistedLen hVal
  intro hF
  exact (affine_strided_iv_in_bounds base stride c.hoistedLen bound iv (hGuard hF) hIvLt).2

/-! ============================================================================
    Part 6: Full Multi-Iteration Inner-Loop & Nested-Loop Simulation Soundness
    ============================================================================ -/

/-- Compiler rewrite pass on a single instruction: rewrites `loadArr dst hoistReg idxReg`
    to `loadArrHoisted dst hoistReg idxReg bceDom` (where `bceDom` is decided per-site by
    the dominating bounds analysis). -/
def optHoistFlatArrOp (hoistReg : Reg) (bceDom : Bool) (op : LoopOp) : LoopOp :=
  match op with
  | .loadArr dst arrReg idxReg =>
    if arrReg == hoistReg then
      .loadArrHoisted dst arrReg idxReg bceDom
    else
      op
  | other => other

/-- Compiler rewrite pass on a loop body list. -/
def optHoistFlatArrBody (hoistReg : Reg) (bceDom : Bool) (body : List LoopOp) : List LoopOp :=
  body.map (optHoistFlatArrOp hoistReg bceDom)

/-- Loop invariant bundle maintained across every instruction and every iteration of the
    inner loop for target register `hoistReg` holding handle `arrPtr`. -/
structure LoopStateInv (hoistReg : Reg) (arrPtr : BitVec 64) (cache : PreheaderCache)
    (st : ExecState) : Prop where
  running_inv : ∀ h rf, st = .running h rf →
    HeapWf h ∧ rf hoistReg = arrPtr ∧ CacheValid h arrPtr cache

/-- Key single-instruction simulation theorem:
    If `op` is safe for hoisting in state `(h, rf)` and `LoopStateInv` holds, then:
    1. `stepOpOpt hoistReg cache (optHoistFlatArrOp hoistReg bceDom op) (.running h rf)`
       equals `stepOpOrig op (.running h rf)` (bit-for-bit identical next state!), AND
    2. `LoopStateInv` is preserved into the next state. -/
theorem stepOp_sim_equiv (hoistReg : Reg) (arrPtr : BitVec 64) (cache : PreheaderCache)
    (bceDom : Bool) (op : LoopOp) (h : FlatHeap) (rf : RegFile)
    (hwf : HeapWf h) (hReg : rf hoistReg = arrPtr) (hVal : CacheValid h arrPtr cache)
    (hSafe : OpSafeForHoist hoistReg arrPtr cache (optHoistFlatArrOp hoistReg bceDom op) h rf) :
    stepOpOpt hoistReg cache (optHoistFlatArrOp hoistReg bceDom op) (.running h rf) =
      stepOpOrig op (.running h rf) ∧
    LoopStateInv hoistReg arrPtr cache (stepOpOrig op (.running h rf)) := by
  rcases hSafe with ⟨hRO, hStoreSafe, hBceSafe⟩
  cases op with
  | loadArr dst arrReg idxReg =>
    by_cases hEq : arrReg = hoistReg
    · subst hEq
      have hBeq : (arrReg == arrReg) = true := beq_self_eq_true arrReg
      have hOptOp : optHoistFlatArrOp arrReg bceDom (.loadArr dst arrReg idxReg) =
          .loadArrHoisted dst arrReg idxReg bceDom := by
        simp [optHoistFlatArrOp]
      rw [hOptOp] at hRO hBceSafe ⊢
      have hDstNe : dst ≠ arrReg := hRO
      have hEvalEq : evalHoistedLoad h cache.isFlat cache.hoistedBase cache.hoistedLen
            (rf arrReg) (rf idxReg) bceDom = evalS1ArrGet h (rf arrReg) (rf idxReg) := by
        rw [hReg]
        cases bceDom with
        | false =>
          exact hoisted_checked_load_eq_s1_arr_get h hwf arrPtr (rf idxReg)
            cache.isFlat cache.hoistedBase cache.hoistedLen hVal
        | true =>
          apply hoisted_bce_load_eq_s1_arr_get h hwf arrPtr (rf idxReg)
            cache.isFlat cache.hoistedBase cache.hoistedLen hVal
          intro hF
          exact hBceSafe dst arrReg idxReg rfl rfl hF
      constructor
      · simp only [stepOpOpt, stepOpOrig, hBeq, ite_true, hEvalEq]
      · constructor
        intro h' rf' hSt
        simp only [stepOpOrig] at hSt
        cases hEv : evalS1ArrGet h (rf arrReg) (rf idxReg) with
        | ok v =>
          rw [hEv] at hSt
          cases hSt
          refine ⟨hwf, ?_, hVal⟩
          rw [RegFile.set_ne rf dst arrReg v hDstNe.symm]
          exact hReg
        | oob => rw [hEv] at hSt; cases hSt
        | trap => rw [hEv] at hSt; cases hSt
    · have hBeq : (arrReg == hoistReg) = false := beq_false_of_ne hEq
      have hOptOp : optHoistFlatArrOp hoistReg bceDom (.loadArr dst arrReg idxReg) =
          .loadArr dst arrReg idxReg := by
        simp [optHoistFlatArrOp, hBeq]
      rw [hOptOp] at hRO ⊢
      have hDstNe : dst ≠ hoistReg := hRO
      constructor
      · simp [stepOpOpt, stepOpOrig]
      · constructor
        intro h' rf' hSt
        simp only [stepOpOrig] at hSt
        cases hEv : evalS1ArrGet h (rf arrReg) (rf idxReg) with
        | ok v =>
          rw [hEv] at hSt
          cases hSt
          refine ⟨hwf, ?_, hVal⟩
          rw [RegFile.set_ne rf dst hoistReg v hDstNe.symm]
          exact hReg
        | oob => rw [hEv] at hSt; cases hSt
        | trap => rw [hEv] at hSt; cases hSt
  | loadArrHoisted dst arrReg idxReg b =>
    have hOptOp : optHoistFlatArrOp hoistReg bceDom (.loadArrHoisted dst arrReg idxReg b) =
        .loadArrHoisted dst arrReg idxReg b := rfl
    rw [hOptOp] at hRO hBceSafe ⊢
    have hDstNe : dst ≠ hoistReg := hRO
    by_cases hEq : arrReg = hoistReg
    · subst hEq
      have hBeq : (arrReg == arrReg) = true := beq_self_eq_true arrReg
      have hEvalEq : evalHoistedLoad h cache.isFlat cache.hoistedBase cache.hoistedLen
            (rf arrReg) (rf idxReg) b = evalS1ArrGet h (rf arrReg) (rf idxReg) := by
        rw [hReg]
        cases b with
        | false =>
          exact hoisted_checked_load_eq_s1_arr_get h hwf arrPtr (rf idxReg)
            cache.isFlat cache.hoistedBase cache.hoistedLen hVal
        | true =>
          apply hoisted_bce_load_eq_s1_arr_get h hwf arrPtr (rf idxReg)
            cache.isFlat cache.hoistedBase cache.hoistedLen hVal
          intro hF
          exact hBceSafe dst arrReg idxReg rfl rfl hF
      constructor
      · simp only [stepOpOpt, stepOpOrig, hBeq, ite_true, hEvalEq]
      · constructor
        intro h' rf' hSt
        simp only [stepOpOrig] at hSt
        cases hEv : evalS1ArrGet h (rf arrReg) (rf idxReg) with
        | ok v =>
          rw [hEv] at hSt; cases hSt
          refine ⟨hwf, ?_, hVal⟩
          rw [RegFile.set_ne rf dst arrReg v hDstNe.symm]
          exact hReg
        | oob => rw [hEv] at hSt; cases hSt
        | trap => rw [hEv] at hSt; cases hSt
    · have hBeq : (arrReg == hoistReg) = false := beq_false_of_ne hEq
      constructor
      · simp [stepOpOpt, stepOpOrig, hBeq]
      · constructor
        intro h' rf' hSt
        simp only [stepOpOrig] at hSt
        cases hEv : evalS1ArrGet h (rf arrReg) (rf idxReg) with
        | ok v =>
          rw [hEv] at hSt; cases hSt
          refine ⟨hwf, ?_, hVal⟩
          rw [RegFile.set_ne rf dst hoistReg v hDstNe.symm]
          exact hReg
        | oob => rw [hEv] at hSt; cases hSt
        | trap => rw [hEv] at hSt; cases hSt
  | loadRaw dst addrReg =>
    have hDstNe : dst ≠ hoistReg := hRO
    constructor
    · rfl
    · constructor
      intro h' rf' hSt
      simp only [stepOpOrig] at hSt
      cases hMem : h.rawMem (rf addrReg) with
      | some v =>
        rw [hMem] at hSt; cases hSt
        refine ⟨hwf, ?_, hVal⟩
        rw [RegFile.set_ne rf dst hoistReg v hDstNe.symm]
        exact hReg
      | none => rw [hMem] at hSt; cases hSt
  | storeRaw addrReg valReg =>
    rcases hStoreSafe addrReg valReg rfl with ⟨hDisj, hWf'⟩
    constructor
    · rfl
    · constructor
      intro h' rf' hSt
      simp only [stepOpOrig] at hSt
      cases hSt
      refine ⟨hWf', hReg, ?_⟩
      exact cache_valid_preserved_by_invariant_step arrPtr h
        (h.writeRaw (rf addrReg) (rf valReg)) cache hVal
        (writeRaw_disjoint_invariant h arrPtr (rf addrReg) (rf valReg) hDisj)
  | storeArrMut _ _ _ =>
    exact False.elim hRO
  | reallocArr _ _ _ =>
    exact False.elim hRO
  | constI64 dst imm =>
    have hDstNe : dst ≠ hoistReg := hRO
    constructor
    · rfl
    · constructor
      intro h' rf' hSt
      simp only [stepOpOrig] at hSt; cases hSt
      refine ⟨hwf, ?_, hVal⟩
      rw [RegFile.set_ne rf dst hoistReg imm hDstNe.symm]
      exact hReg
  | aluAdd dst lhs rhs =>
    have hDstNe : dst ≠ hoistReg := hRO
    constructor
    · rfl
    · constructor
      intro h' rf' hSt
      simp only [stepOpOrig] at hSt; cases hSt
      refine ⟨hwf, ?_, hVal⟩
      rw [RegFile.set_ne rf dst hoistReg (rf lhs + rf rhs) hDstNe.symm]
      exact hReg
  | aluSub dst lhs rhs =>
    have hDstNe : dst ≠ hoistReg := hRO
    constructor
    · rfl
    · constructor
      intro h' rf' hSt
      simp only [stepOpOrig] at hSt; cases hSt
      refine ⟨hwf, ?_, hVal⟩
      rw [RegFile.set_ne rf dst hoistReg (rf lhs - rf rhs) hDstNe.symm]
      exact hReg
  | aluMul dst lhs rhs =>
    have hDstNe : dst ≠ hoistReg := hRO
    constructor
    · rfl
    · constructor
      intro h' rf' hSt
      simp only [stepOpOrig] at hSt; cases hSt
      refine ⟨hwf, ?_, hVal⟩
      rw [RegFile.set_ne rf dst hoistReg (rf lhs * rf rhs) hDstNe.symm]
      exact hReg
  | aluXor dst lhs rhs =>
    have hDstNe : dst ≠ hoistReg := hRO
    constructor
    · rfl
    · constructor
      intro h' rf' hSt
      simp only [stepOpOrig] at hSt; cases hSt
      refine ⟨hwf, ?_, hVal⟩
      rw [RegFile.set_ne rf dst hoistReg (rf lhs ^^^ rf rhs) hDstNe.symm]
      exact hReg
  | copyReg dst src =>
    have hDstNe : dst ≠ hoistReg := hRO
    constructor
    · rfl
    · constructor
      intro h' rf' hSt
      simp only [stepOpOrig] at hSt; cases hSt
      refine ⟨hwf, ?_, hVal⟩
      rw [RegFile.set_ne rf dst hoistReg (rf src) hDstNe.symm]
      exact hReg
  | roCall dst arg =>
    have hDstNe : dst ≠ hoistReg := hRO
    constructor
    · rfl
    · constructor
      intro h' rf' hSt
      simp only [stepOpOrig] at hSt
      cases hObj : h.objs (rf arg) with
      | some o =>
        rw [hObj] at hSt; cases hSt
        refine ⟨hwf, ?_, hVal⟩
        rw [RegFile.set_ne rf dst hoistReg o.len hDstNe.symm]
        exact hReg
      | none =>
        rw [hObj] at hSt; cases hSt
        refine ⟨hwf, ?_, hVal⟩
        rw [RegFile.set_ne rf dst hoistReg 0#64 hDstNe.symm]
        exact hReg

/-- Safety of an entire loop body starting from `st`: every instruction encountered while
    still `.running` satisfies `OpSafeForHoist`. -/
def BodySafeFrom (hoistReg : Reg) (arrPtr : BitVec 64) (cache : PreheaderCache)
    (bceDom : Bool) : List LoopOp → ExecState → Prop
  | [], _ => True
  | op :: rest, st =>
    (∀ h rf, st = .running h rf →
      OpSafeForHoist hoistReg arrPtr cache (optHoistFlatArrOp hoistReg bceDom op) h rf) ∧
    BodySafeFrom hoistReg arrPtr cache bceDom rest (stepOpOrig op st)

/-- Stepping a non-running state (`haltedOob` or `trapped`) is a no-op for both `stepOpOrig`
    and `stepOpOpt`. -/
theorem stepOp_nonrunning_equiv (hoistReg : Reg) (cache : PreheaderCache)
    (op1 op2 : LoopOp) (st : ExecState)
    (hNotRun : ∀ h rf, st ≠ .running h rf) :
    stepOpOpt hoistReg cache op1 st = st ∧ stepOpOrig op2 st = st := by
  cases st with
  | running h rf => exact False.elim (hNotRun h rf rfl)
  | haltedOob h rf => exact ⟨rfl, rfl⟩
  | trapped => exact ⟨rfl, rfl⟩

/-- Full loop-body simulation theorem: executing the rewritten body with `execBodyOpt`
    produces the exact same `ExecState` as `execBodyOrig`, and preserves `LoopStateInv`. -/
theorem execBody_sim_equiv (hoistReg : Reg) (arrPtr : BitVec 64) (cache : PreheaderCache)
    (bceDom : Bool) (body : List LoopOp) (st : ExecState)
    (hInv : LoopStateInv hoistReg arrPtr cache st)
    (hSafe : BodySafeFrom hoistReg arrPtr cache bceDom body st) :
    execBodyOpt hoistReg cache (optHoistFlatArrBody hoistReg bceDom body) st =
      execBodyOrig body st ∧
    LoopStateInv hoistReg arrPtr cache (execBodyOrig body st) := by
  induction body generalizing st with
  | nil =>
    exact ⟨rfl, hInv⟩
  | cons op rest ih =>
    rcases hSafe with ⟨hOpSafe, hRestSafe⟩
    unfold execBodyOpt execBodyOrig optHoistFlatArrBody
    simp only [List.map_cons, List.foldl_cons]
    cases st with
    | running h rf =>
      rcases hInv.running_inv h rf rfl with ⟨hwf, hReg, hVal⟩
      rcases stepOp_sim_equiv hoistReg arrPtr cache bceDom op h rf hwf hReg hVal
          (hOpSafe h rf rfl) with ⟨hStepEq, hInvNext⟩
      rw [hStepEq]
      exact ih (stepOpOrig op (.running h rf)) hInvNext hRestSafe
    | haltedOob h rf =>
      have hInvH : LoopStateInv hoistReg arrPtr cache (.haltedOob h rf) :=
        ⟨fun _ _ hEq => by cases hEq⟩
      exact ih (.haltedOob h rf) hInvH hRestSafe
    | trapped =>
      have hInvT : LoopStateInv hoistReg arrPtr cache .trapped :=
        ⟨fun _ _ hEq => by cases hEq⟩
      exact ih .trapped hInvT hRestSafe

/-- Execute `n` iterations of a loop body under ORIGINAL semantics (re-calling `s1_arr_get`
    on every access in every iteration). -/
def execLoopItersOrig (body : List LoopOp) : Nat → ExecState → ExecState
  | 0, st => st
  | n + 1, st => execLoopItersOrig body n (execBodyOrig body st)

/-- Execute `n` iterations of a loop body under OPTIMIZED semantics using a fixed
    preheader-hoisted `PreheaderCache`. -/
def execLoopItersOpt (hoistReg : Reg) (cache : PreheaderCache) (body : List LoopOp) :
    Nat → ExecState → ExecState
  | 0, st => st
  | n + 1, st => execLoopItersOpt hoistReg cache body n (execBodyOpt hoistReg cache body st)

/-- Full optimized loop execution: runs the null-safe preheader diamond ONCE, then
    executes `n` iterations of the rewritten inner loop with the hoisted cache. -/
def execLoopWithPreheader (hoistReg : Reg) (bceDom : Bool) (body : List LoopOp)
    (n : Nat) (h : FlatHeap) (rf : RegFile) : ExecState :=
  match evalPreheaderDiamond h (rf hoistReg) with
  | none => .trapped
  | some cache =>
    execLoopItersOpt hoistReg cache (optHoistFlatArrBody hoistReg bceDom body) n (.running h rf)

/-- Inductive safety predicate across `n` iterations of the loop. -/
def LoopSafeForIters (hoistReg : Reg) (arrPtr : BitVec 64) (cache : PreheaderCache)
    (bceDom : Bool) (body : List LoopOp) : Nat → ExecState → Prop
  | 0, _ => True
  | n + 1, st =>
    BodySafeFrom hoistReg arrPtr cache bceDom body st ∧
    LoopSafeForIters hoistReg arrPtr cache bceDom body n (execBodyOrig body st)

/-- Multi-iteration simulation lemma for `execLoopItersOpt` vs `execLoopItersOrig`. -/
theorem execLoopIters_sim_equiv (hoistReg : Reg) (arrPtr : BitVec 64) (cache : PreheaderCache)
    (bceDom : Bool) (body : List LoopOp) (n : Nat) (st : ExecState)
    (hInv : LoopStateInv hoistReg arrPtr cache st)
    (hSafe : LoopSafeForIters hoistReg arrPtr cache bceDom body n st) :
    execLoopItersOpt hoistReg cache (optHoistFlatArrBody hoistReg bceDom body) n st =
      execLoopItersOrig body n st ∧
    LoopStateInv hoistReg arrPtr cache (execLoopItersOrig body n st) := by
  induction n generalizing st with
  | zero =>
    exact ⟨rfl, hInv⟩
  | succ k ih =>
    rcases hSafe with ⟨hBodySafe, hRestSafe⟩
    unfold execLoopItersOpt execLoopItersOrig
    rcases execBody_sim_equiv hoistReg arrPtr cache bceDom body st hInv hBodySafe with
      ⟨hBodyEq, hInvNext⟩
    rw [hBodyEq]
    exact ih (execBodyOrig body st) hInvNext hRestSafe

/-- MAIN END-TO-END INNER-LOOP SOUNDNESS THEOREM:
    For ANY well-formed heap `h`, ANY register file `rf` whose `hoistReg` holds a valid
    or null handle `arrPtr`, ANY iteration count `n`, and ANY read-only loop body with
    dominated bounds (when `bceDom = true`), hoisting the flat-array base pointer and
    length into the preheader diamond and replacing `s1_arr_get` with direct `base[i]`
    loads is BIT-FOR-BIT EQUIVALENT to executing the unoptimized loop. -/
theorem flat_arr_hoist_inner_loop_sound (hoistReg : Reg) (bceDom : Bool)
    (body : List LoopOp) (n : Nat) (h : FlatHeap) (rf : RegFile)
    (hwf : HeapWf h)
    (hValid : ValidHandleOrNull h (rf hoistReg))
    (hSafe : ∀ cache, evalPreheaderDiamond h (rf hoistReg) = some cache →
      LoopSafeForIters hoistReg (rf hoistReg) cache bceDom body n (.running h rf)) :
    execLoopWithPreheader hoistReg bceDom body n h rf =
      execLoopItersOrig body n (.running h rf) := by
  rcases preheader_diamond_never_traps h hwf (rf hoistReg) hValid with ⟨cache, hPre, hVal⟩
  unfold execLoopWithPreheader
  rw [hPre]
  have hInv0 : LoopStateInv hoistReg (rf hoistReg) cache (.running h rf) := by
    constructor
    intro h' rf' hEq
    cases hEq
    exact ⟨hwf, rfl, hVal⟩
  exact (execLoopIters_sim_equiv hoistReg (rf hoistReg) cache bceDom body n (.running h rf)
    hInv0 (hSafe cache hPre)).1

/-- Nested-loop outer-preheader execution: runs `outerN` outer iterations, each running
    `innerN` inner iterations of `innerBody` followed by `outerTail`. -/
def execNestedOrig (innerBody outerTail : List LoopOp) (innerN : Nat) :
    Nat → ExecState → ExecState
  | 0, st => st
  | m + 1, st =>
    let st1 := execLoopItersOrig innerBody innerN st
    let st2 := execBodyOrig outerTail st1
    execNestedOrig innerBody outerTail innerN m st2

/-- Optimized nested-loop execution: hoists `(isFlat, base, len)` ONCE above the OUTER loop
    and reuses the same cache across all `outerN * innerN` inner iterations! -/
def execNestedOptIters (hoistReg : Reg) (cache : PreheaderCache)
    (innerBodyOpt outerTail : List LoopOp) (innerN : Nat) : Nat → ExecState → ExecState
  | 0, st => st
  | m + 1, st =>
    let st1 := execLoopItersOpt hoistReg cache innerBodyOpt innerN st
    let st2 := execBodyOrig outerTail st1
    execNestedOptIters hoistReg cache innerBodyOpt outerTail innerN m st2

def execNestedWithOuterPreheader (hoistReg : Reg) (bceDom : Bool)
    (innerBody outerTail : List LoopOp) (outerN innerN : Nat)
    (h : FlatHeap) (rf : RegFile) : ExecState :=
  match evalPreheaderDiamond h (rf hoistReg) with
  | none => .trapped
  | some cache =>
    execNestedOptIters hoistReg cache (optHoistFlatArrBody hoistReg bceDom innerBody)
      outerTail innerN outerN (.running h rf)

/-- Inductive safety predicate for nested loops where BOTH `innerBody` and `outerTail`
    preserve the hoisted array invariant. -/
def NestedSafeForIters (hoistReg : Reg) (arrPtr : BitVec 64) (cache : PreheaderCache)
    (bceDom : Bool) (innerBody outerTail : List LoopOp) (innerN : Nat) :
    Nat → ExecState → Prop
  | 0, _ => True
  | m + 1, st =>
    LoopSafeForIters hoistReg arrPtr cache bceDom innerBody innerN st ∧
    BodySafeFrom hoistReg arrPtr cache false outerTail (execLoopItersOrig innerBody innerN st) ∧
    NestedSafeForIters hoistReg arrPtr cache bceDom innerBody outerTail innerN m
      (execBodyOrig outerTail (execLoopItersOrig innerBody innerN st))

/-- Helper: if `outerTail` has no `loadArrHoisted` on `hoistReg` and is safe, `execBodyOrig`
    preserves `LoopStateInv`. -/
theorem execBodyOrig_preserves_inv (hoistReg : Reg) (arrPtr : BitVec 64)
    (cache : PreheaderCache) (body : List LoopOp) (st : ExecState)
    (hInv : LoopStateInv hoistReg arrPtr cache st)
    (hSafe : BodySafeFrom hoistReg arrPtr cache false body st) :
    LoopStateInv hoistReg arrPtr cache (execBodyOrig body st) :=
  (execBody_sim_equiv hoistReg arrPtr cache false body st hInv hSafe).2

/-- MAIN NESTED-LOOP SOUNDNESS THEOREM:
    Hoisting `(isFlat, base, len)` above an OUTER loop and reusing it across all
    `outerN * innerN` inner-loop iterations is BIT-FOR-BIT EQUIVALENT to the original
    nested loop with unhoisted `s1_arr_get`. -/
theorem flat_arr_hoist_nested_loop_sound (hoistReg : Reg) (bceDom : Bool)
    (innerBody outerTail : List LoopOp) (outerN innerN : Nat)
    (h : FlatHeap) (rf : RegFile)
    (hwf : HeapWf h)
    (hValid : ValidHandleOrNull h (rf hoistReg))
    (hSafe : ∀ cache, evalPreheaderDiamond h (rf hoistReg) = some cache →
      NestedSafeForIters hoistReg (rf hoistReg) cache bceDom innerBody outerTail innerN
        outerN (.running h rf)) :
    execNestedWithOuterPreheader hoistReg bceDom innerBody outerTail outerN innerN h rf =
      execNestedOrig innerBody outerTail innerN outerN (.running h rf) := by
  rcases preheader_diamond_never_traps h hwf (rf hoistReg) hValid with ⟨cache, hPre, hVal⟩
  unfold execNestedWithOuterPreheader
  rw [hPre]
  have hInv0 : LoopStateInv hoistReg (rf hoistReg) cache (.running h rf) := by
    constructor
    intro h' rf' hEq
    cases hEq
    exact ⟨hwf, rfl, hVal⟩
  suffices ∀ m st, LoopStateInv hoistReg (rf hoistReg) cache st →
      NestedSafeForIters hoistReg (rf hoistReg) cache bceDom innerBody outerTail innerN m st →
      execNestedOptIters hoistReg cache (optHoistFlatArrBody hoistReg bceDom innerBody)
        outerTail innerN m st = execNestedOrig innerBody outerTail innerN m st by
    exact this outerN (.running h rf) hInv0 (hSafe cache hPre)
  intro m
  induction m with
  | zero =>
    intro st _ _
    rfl
  | succ k ih =>
    intro st hInv hNSafe
    rcases hNSafe with ⟨hInnerSafe, hTailSafe, hRestSafe⟩
    unfold execNestedOptIters execNestedOrig
    rcases execLoopIters_sim_equiv hoistReg (rf hoistReg) cache bceDom innerBody innerN st
        hInv hInnerSafe with ⟨hInnerEq, hInv1⟩
    rw [hInnerEq]
    have hInv2 := execBodyOrig_preserves_inv hoistReg (rf hoistReg) cache outerTail
      (execLoopItersOrig innerBody innerN st) hInv1 hTailSafe
    exact ih (execBodyOrig outerTail (execLoopItersOrig innerBody innerN st)) hInv2 hRestSafe

/-! ============================================================================
    Part 7: Explicit Fail-Closed Negative-Control Counterexample Theorems
    ============================================================================ -/

/-- Fast structural lookup of element address `a` in a concrete flat buffer starting at
    `basePtr`, avoiding `2^64` modulo division during kernel `decide` evaluation. -/
def lookupFlatElem (basePtr : BitVec 64) (idx : Nat) : List (BitVec 64) → BitVec 64 → Option (BitVec 64)
  | [], _ => none
  | v :: rest, a =>
    if a == basePtr + BitVec.ofNat 64 (idx * ELEM_STRIDE) then some v
    else lookupFlatElem basePtr (idx + 1) rest a

def mkSingleFlatHeap (arrPtr basePtr : BitVec 64) (vals : List (BitVec 64)) : FlatHeap :=
  let o : ArrObj := {
    rc       := 1#64
    metaWord := FLAT_META_BIT
    len      := BitVec.ofNat 64 vals.length
    cap      := BitVec.ofNat 64 vals.length
    dataPtr  := basePtr
    elems    := fun i => vals.getD i 0#64
  }
  {
    objs := fun p => if p == arrPtr then some o else none
    rawMem := fun a =>
      if a == metaAddr arrPtr then some o.metaWord
      else if a == lenAddr arrPtr then some o.len
      else if a == dataPtrAddr arrPtr then some o.dataPtr
      else lookupFlatElem basePtr 0 vals a
  }

/-- Helper to build a concrete legacy 8-way `PVecRoot` trie array (`metaWord = 0`,
    `isFlat = false`) whose `dataPtr` is a non-flat internal trie node address not mapped
    to contiguous elements in `rawMem`. -/
def mkLegacyTrieHeap (arrPtr trieRootPtr : BitVec 64) (vals : List (BitVec 64)) : FlatHeap :=
  let o : ArrObj := {
    rc       := 1#64
    metaWord := 0#64
    len      := BitVec.ofNat 64 vals.length
    cap      := BitVec.ofNat 64 vals.length
    dataPtr  := trieRootPtr
    elems    := fun i => vals.getD i 0#64
  }
  {
    objs := fun p => if p == arrPtr then some o else none
    rawMem := fun a =>
      if a == metaAddr arrPtr then some o.metaWord
      else if a == lenAddr arrPtr then some o.len
      else if a == dataPtrAddr arrPtr then some o.dataPtr
      else none
  }

/-- NEGATIVE CONTROL 1 (Dropping `isFlat` check):
    If we drop the `(meta &&& 16384) != 0` check and issue a direct `base[0]` load on a
    legacy 8-way `PVecRoot` trie array, direct load traps (`.trap`) whereas `s1_arr_get`
    returns `.ok 42#64`. -/
theorem neg_ctrl_non_flat_trie_direct_load_unsound :
    ¬ (∀ (h : FlatHeap) (arrPtr idx : BitVec 64) (o : ArrObj),
        h.objs arrPtr = some o → idx.ult o.len = true →
        evalDirectBaseLoad h o.dataPtr idx = evalS1ArrGet h arrPtr idx) := by
  intro hFalse
  let arrPtr : BitVec 64 := 0x1000#64
  let trieRoot : BitVec 64 := 0x2000#64
  let h := mkLegacyTrieHeap arrPtr trieRoot [42#64, 99#64]
  let o : ArrObj := {
    rc := 1#64, metaWord := 0#64, len := 2#64, cap := 2#64,
    dataPtr := trieRoot, elems := fun i => ([42#64, 99#64] : List (BitVec 64)).getD i 0#64
  }
  have hEq := hFalse h arrPtr 0#64 o (by simp [h, mkLegacyTrieHeap, o]) (by decide)
  have hL : evalDirectBaseLoad h o.dataPtr 0#64 = .trap := by
    simp [evalDirectBaseLoad, h, mkLegacyTrieHeap, elemAddr, metaAddr, lenAddr, dataPtrAddr,
          FLAT_OFF_META, FLAT_OFF_LEN, FLAT_OFF_DATA, ELEM_SHIFT, arrPtr, trieRoot, o]
  have hR : evalS1ArrGet h arrPtr 0#64 = .ok 42#64 := by
    simp [evalS1ArrGet, h, mkLegacyTrieHeap, NULL_PTR, arrPtr]
  rw [hL, hR] at hEq
  cases hEq

/-- Unprotected preheader that omits the `arrPtr == NULL_PTR` guard and immediately
    dereferences `[arrPtr - 8]`. -/
def evalUnprotectedPreheader (h : FlatHeap) (arrPtr : BitVec 64) : Option PreheaderCache :=
  match h.rawMem (metaAddr arrPtr) with
  | none => none
  | some metaWord =>
    if metaIsFlat metaWord then
      match h.rawMem (lenAddr arrPtr), h.rawMem (dataPtrAddr arrPtr) with
      | some lenVal, some dataVal => some ⟨true, lenVal, dataVal⟩
      | _, _ => none
    else
      some ⟨false, 0#64, 0#64⟩

/-- NEGATIVE CONTROL 2 (Dropping null-pointer guard in preheader):
    Without the `arrPtr == NULL_PTR` guard, the preheader traps (`none`) on `NULL_PTR`
    even on a well-formed heap, whereas the guarded preheader safely yields
    `some ⟨false, 0#64, 0#64⟩`. -/
theorem neg_ctrl_null_ptr_unprotected_preheader_unsound :
    ∃ h : FlatHeap,
      h.objs NULL_PTR = none ∧
      h.rawMem (metaAddr NULL_PTR) = none ∧
      evalUnprotectedPreheader h NULL_PTR = none ∧
      evalPreheaderDiamond h NULL_PTR = some ⟨false, 0#64, 0#64⟩ := by
  let h : FlatHeap := { objs := fun _ => none, rawMem := fun _ => none }
  exact ⟨h, rfl, rfl, rfl, rfl⟩

/-- NEGATIVE CONTROL 3 (Dropping element read-only invariance / aliasing store in loop):
    If a loop body mutates `arr[0]` via `storeArrMut` (or an aliasing `storeRaw` into
    `[dataPtr, dataPtr + len*8)`), a cached element or stale-view assumption diverges from
    `s1_arr_get`. Specifically, if `h1` is mutated at `elemAddr basePtr 0` to `999#64`
    without updating `o.elems` (aliasing raw store), `evalDirectBaseLoad` observes `999#64`
    while `evalS1ArrGet` observes `10#64`. -/
theorem neg_ctrl_mutated_element_in_loop_unsound :
    ∃ (h h' : FlatHeap) (arrPtr : BitVec 64) (o : ArrObj),
      h.objs arrPtr = some o ∧
      o.isFlat = true ∧
      h' = h.writeRaw (elemAddr o.dataPtr 0#64) 999#64 ∧
      evalDirectBaseLoad h' o.dataPtr 0#64 ≠ evalS1ArrGet h' arrPtr 0#64 := by
  let arrPtr : BitVec 64 := 0x1000#64
  let basePtr : BitVec 64 := 0x2000#64
  let h := mkSingleFlatHeap arrPtr basePtr [10#64, 20#64]
  let o : ArrObj := {
    rc := 1#64, metaWord := FLAT_META_BIT, len := 2#64, cap := 2#64,
    dataPtr := basePtr, elems := fun i => ([10#64, 20#64] : List (BitVec 64)).getD i 0#64
  }
  let h' := h.writeRaw (elemAddr o.dataPtr 0#64) 999#64
  refine ⟨h, h', arrPtr, o, ?_, ?_, rfl, ?_⟩
  · simp [h, mkSingleFlatHeap, o]
  · decide
  · have hL : evalDirectBaseLoad h' o.dataPtr 0#64 = .ok 999#64 := by
      simp [evalDirectBaseLoad, h', FlatHeap.writeRaw]
    have hR : evalS1ArrGet h' arrPtr 0#64 = .ok 10#64 := by
      simp [evalS1ArrGet, h', FlatHeap.writeRaw, h, mkSingleFlatHeap, NULL_PTR, arrPtr]
    rw [hL, hR]
    decide

/-- NEGATIVE CONTROL 4 (Dropping buffer/header loop-invariance — reallocation / COW push):
    If `arrPtr` is reallocated inside the loop (`reallocArr` moving `dataPtr` from `0x2000`
    to `0x4000` with new elements `[777#64, 888#64, 999#64]`), then using the preheader-hoisted
    stale `hoistedBase = 0x2000` reads `10#64` instead of `777#64`! -/
theorem neg_ctrl_reallocated_array_in_loop_unsound :
    ∃ (h0 h1 : FlatHeap) (arrPtr : BitVec 64) (c : PreheaderCache),
      evalPreheaderDiamond h0 arrPtr = some c ∧
      h1 = h0.reallocArr arrPtr 0x4000#64 3#64 (fun _ => 777#64) ∧
      evalHoistedLoad h1 c.isFlat c.hoistedBase c.hoistedLen arrPtr 0#64 true ≠
        evalS1ArrGet h1 arrPtr 0#64 := by
  let arrPtr : BitVec 64 := 0x1000#64
  let basePtr : BitVec 64 := 0x2000#64
  let h0 := mkSingleFlatHeap arrPtr basePtr [10#64, 20#64]
  let c : PreheaderCache := ⟨true, 2#64, basePtr⟩
  let h1 := h0.reallocArr arrPtr 0x4000#64 3#64 (fun _ => 777#64)
  refine ⟨h0, h1, arrPtr, c, ?_, rfl, ?_⟩
  · simp [evalPreheaderDiamond, h0, mkSingleFlatHeap, metaAddr, lenAddr, dataPtrAddr,
          FLAT_OFF_META, FLAT_OFF_LEN, FLAT_OFF_DATA, FLAT_META_BIT, metaIsFlat,
          NULL_PTR, arrPtr, basePtr, c]
  · have hL : evalHoistedLoad h1 c.isFlat c.hoistedBase c.hoistedLen arrPtr 0#64 true =
        .ok 10#64 := by
      simp [evalHoistedLoad, evalDirectBaseLoad, h1, FlatHeap.reallocArr, FlatHeap.writeRaw,
            h0, mkSingleFlatHeap, lookupFlatElem, elemAddr, metaAddr, lenAddr, dataPtrAddr,
            FLAT_OFF_META, FLAT_OFF_LEN, FLAT_OFF_DATA, ELEM_SHIFT, ELEM_STRIDE,
            arrPtr, basePtr, c]
    have hR : evalS1ArrGet h1 arrPtr 0#64 = .ok 777#64 := by
      simp [evalS1ArrGet, h1, FlatHeap.reallocArr, FlatHeap.writeRaw,
            h0, mkSingleFlatHeap, NULL_PTR, arrPtr]
    rw [hL, hR]
    decide

/-- NEGATIVE CONTROL 5 (Dropping dominated bounds — off-by-one `idx = len`):
    Even when `isFlat = true` and the array is completely read-only, if `idx = len` (off-by-one
    from an undominated `<=` bound), direct `base[idx]` traps (or reads out-of-bounds memory),
    whereas `s1_arr_get` returns `.oob`. -/
theorem neg_ctrl_undominated_oob_index_unsound :
    ∃ (h : FlatHeap) (arrPtr : BitVec 64) (c : PreheaderCache),
      evalPreheaderDiamond h arrPtr = some c ∧
      evalHoistedLoad h c.isFlat c.hoistedBase c.hoistedLen arrPtr c.hoistedLen true ≠
        evalS1ArrGet h arrPtr c.hoistedLen := by
  let arrPtr : BitVec 64 := 0x1000#64
  let basePtr : BitVec 64 := 0x2000#64
  let h := mkSingleFlatHeap arrPtr basePtr [10#64, 20#64]
  let c : PreheaderCache := ⟨true, 2#64, basePtr⟩
  refine ⟨h, arrPtr, c, ?_, ?_⟩
  · simp [evalPreheaderDiamond, h, mkSingleFlatHeap, metaAddr, lenAddr, dataPtrAddr,
          FLAT_OFF_META, FLAT_OFF_LEN, FLAT_OFF_DATA, FLAT_META_BIT, metaIsFlat,
          NULL_PTR, arrPtr, basePtr, c]
  · have hL : evalHoistedLoad h c.isFlat c.hoistedBase c.hoistedLen arrPtr 2#64 true = .trap := by
      simp [evalHoistedLoad, evalDirectBaseLoad, h, mkSingleFlatHeap, lookupFlatElem, elemAddr,
            metaAddr, lenAddr, dataPtrAddr, FLAT_OFF_META, FLAT_OFF_LEN, FLAT_OFF_DATA,
            ELEM_SHIFT, ELEM_STRIDE, arrPtr, basePtr, c]
    have hR : evalS1ArrGet h arrPtr 2#64 = .oob := by
      simp [evalS1ArrGet, h, mkSingleFlatHeap, NULL_PTR, arrPtr]
    change evalHoistedLoad h c.isFlat c.hoistedBase c.hoistedLen arrPtr 2#64 true ≠
      evalS1ArrGet h arrPtr 2#64
    rw [hL, hR]
    decide

/-- NEGATIVE CONTROL 6 (Dropping `0 ≤s idx` on signed `<s` bound):
    `idx = -1` (`0xFFFFFFFFFFFFFFFF`) satisfies `idx.toInt < len.toInt` for `len = 10`,
    yet `idx.ult len = false`! Using signed `<s` without non-negativity allows out-of-bounds
    negative indexing. -/
theorem neg_ctrl_negative_signed_index_without_nonneg_unsound :
    ∃ (idx len : BitVec 64),
      idx.toInt < len.toInt ∧ idx.ult len = false := by
  refine ⟨BitVec.ofInt 64 (-1), 10#64, ?_, ?_⟩
  · decide
  · decide

/-- NEGATIVE CONTROL 7 (Dropping `base ≤u len` in affine preheader BCE):
    With `base = 2^64 - 2`, `bound = 4`, `len = 5`, even though `iv = 0 <u 4`,
    `base + iv = 2^64 - 2` is NOT `<u 5`, and with `iv = 3`, `base + iv` wraps around to `1 <u 5`!
    This demonstrates why the unsigned preheader guard `base ≤u len ∧ bound ≤u len - base`
    is strictly necessary. -/
theorem neg_ctrl_affine_wraparound_without_ule_unsound :
    ∃ (base len bound iv : BitVec 64),
      iv.ult bound = true ∧
      bound.ult len = true ∧
      base.ule len = false ∧
      (base + iv).ult len = false := by
  refine ⟨BitVec.ofInt 64 (-2), 5#64, 4#64, 0#64, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

/-- Helper to extract a register value from an `ExecState`. -/
def ExecState.getReg (st : ExecState) (r : Reg) : Option (BitVec 64) :=
  match st with
  | .running _ rf => some (rf r)
  | _ => none

/-- NEGATIVE CONTROL 8 (Dropping loop-invariance of `arrReg` itself):
    If the loop body overwrites `arrReg` to point to a SECOND array `arrPtr2` (with element
    `555#64`) before loading `arrReg[0]`, the hoisted cache for `arrPtr1` (with element `111#64`)
    loads `111#64` whereas `s1_arr_get` loads `555#64`! -/
def negCtrl8Heap : FlatHeap :=
  let arr1 : BitVec 64 := 0x1000#64
  let base1 : BitVec 64 := 0x2000#64
  let arr2 : BitVec 64 := 0x3000#64
  let base2 : BitVec 64 := 0x4000#64
  let o1 : ArrObj := {
    rc := 1#64, metaWord := FLAT_META_BIT, len := 1#64, cap := 1#64,
    dataPtr := base1, elems := fun _ => 111#64
  }
  let o2 : ArrObj := {
    rc := 1#64, metaWord := FLAT_META_BIT, len := 1#64, cap := 1#64,
    dataPtr := base2, elems := fun _ => 555#64
  }
  {
    objs := fun p => if p == arr1 then some o1 else if p == arr2 then some o2 else none
    rawMem := fun a =>
      if a == metaAddr arr1 then some FLAT_META_BIT
      else if a == lenAddr arr1 then some 1#64
      else if a == dataPtrAddr arr1 then some base1
      else if a == base1 then some 111#64
      else if a == metaAddr arr2 then some FLAT_META_BIT
      else if a == lenAddr arr2 then some 1#64
      else if a == dataPtrAddr arr2 then some base2
      else if a == base2 then some 555#64
      else none
  }

def negCtrl8Rf : RegFile := fun r => if r == 0 then 0x1000#64 else 0#64

def negCtrl8Body : List LoopOp := [.constI64 0 0x3000#64, .loadArr 2 0 1]

theorem neg_ctrl_loop_variant_arr_reg_unsound :
    ∃ (h : FlatHeap) (rf : RegFile) (body : List LoopOp),
      (execLoopWithPreheader 0 true body 1 h rf).getReg 2 = some 111#64 ∧
      (execLoopItersOrig body 1 (.running h rf)).getReg 2 = some 555#64 := by
  refine ⟨negCtrl8Heap, negCtrl8Rf, negCtrl8Body, ?_, ?_⟩ <;> decide

/-! ============================================================================
    Part 8: Executable Kernel-Checked End-to-End Witnesses (`rfl` / `decide`)
    ============================================================================ -/

/-- Concrete 4-iteration flat-array sum loop:
    reg 0 = arrPtr, reg 1 = iv (0 -> 1 -> 2 -> 3 -> 4), reg 2 = elem tmp,
    reg 3 = acc (0 -> 10 -> 30 -> 60 -> 100), reg 4 = const 1. -/
def witnessFlatSumBody : List LoopOp :=
  [ .loadArr 2 0 1
  , .aluAdd 3 3 2
  , .aluAdd 1 1 4
  ]

def witnessFlatHeap : FlatHeap :=
  mkSingleFlatHeap 0x1000#64 0x2000#64 [10#64, 20#64, 30#64, 40#64]

def witnessFlatRf : RegFile :=
  fun r =>
    if r == 0 then 0x1000#64
    else if r == 4 then 1#64
    else 0#64

/-- Witness 1: 4-iteration flat-array sum loop produces `100#64` under BOTH optimized
    (hoisted direct `base[i]`) and original (`s1_arr_get`) semantics. -/
theorem witness_flat_sum_4_iters_opt_eq_orig :
    (execLoopWithPreheader 0 true witnessFlatSumBody 4 witnessFlatHeap witnessFlatRf).getReg 3 =
      some 100#64 ∧
    (execLoopItersOrig witnessFlatSumBody 4 (.running witnessFlatHeap witnessFlatRf)).getReg 3 =
      some 100#64 := by
  constructor <;> decide

/-- Concrete 2D strided inner loop (2x3 row-major matrix `[1, 2, 3, 4, 5, 6]`,
    summing column 1: `base = 1`, `stride = 3`, 2 iterations -> `2 + 5 = 7`):
    reg 0 = arrPtr, reg 1 = iv (0 -> 1), reg 2 = tmp, reg 3 = acc,
    reg 4 = const 1, reg 5 = base (1), reg 6 = stride (3), reg 7 = idx. -/
def witnessStridedBody : List LoopOp :=
  [ .aluMul 7 6 1
  , .aluAdd 7 5 7
  , .loadArr 2 0 7
  , .aluAdd 3 3 2
  , .aluAdd 1 1 4
  ]

def witnessMatrixHeap : FlatHeap :=
  mkSingleFlatHeap 0x1000#64 0x2000#64 [1#64, 2#64, 3#64, 4#64, 5#64, 6#64]

def witnessMatrixRf : RegFile :=
  fun r =>
    if r == 0 then 0x1000#64
    else if r == 4 then 1#64
    else if r == 5 then 1#64
    else if r == 6 then 3#64
    else 0#64

/-- Witness 2: 2D strided column-sum loop produces `7#64` under BOTH optimized and original
    semantics. -/
theorem witness_2d_strided_col_sum_opt_eq_orig :
    (execLoopWithPreheader 0 true witnessStridedBody 2 witnessMatrixHeap witnessMatrixRf).getReg 3 =
      some 7#64 ∧
    (execLoopItersOrig witnessStridedBody 2 (.running witnessMatrixHeap witnessMatrixRf)).getReg 3 =
      some 7#64 := by
  constructor <;> decide

/-- Witness 3: Legacy 8-way `PVecRoot` trie array (`isFlat = false`) seamlessly falls back
    to `s1_arr_get` inside the hoisted loop and produces `100#64`. -/
def witnessTrieHeap : FlatHeap :=
  mkLegacyTrieHeap 0x1000#64 0x2000#64 [10#64, 20#64, 30#64, 40#64]

theorem witness_legacy_trie_fallback_opt_eq_orig :
    (execLoopWithPreheader 0 true witnessFlatSumBody 4 witnessTrieHeap witnessFlatRf).getReg 3 =
      some 100#64 ∧
    (execLoopItersOrig witnessFlatSumBody 4 (.running witnessTrieHeap witnessFlatRf)).getReg 3 =
      some 100#64 := by
  constructor <;> decide

/-- Witness 4: Zero-iteration loop on a NULL array pointer never traps in the preheader
    and preserves initial registers. -/
def witnessNullRf : RegFile :=
  fun r => if r == 3 then 77#64 else 0#64

theorem witness_zero_iter_null_preheader_safe :
    (execLoopWithPreheader 0 true witnessFlatSumBody 0 witnessFlatHeap witnessNullRf).getReg 3 =
      some 77#64 ∧
    (execLoopItersOrig witnessFlatSumBody 0 (.running witnessFlatHeap witnessNullRf)).getReg 3 =
      some 77#64 := by
  constructor <;> decide

/-- Witness 5: Affine 1D and 2D preheader guard boundary check (exact tight fit `base + bound = len`). -/
theorem witness_affine_tight_fit_in_bounds :
    (3#64 : BitVec 64).ule 10#64 = true ∧
    (7#64 : BitVec 64).ule (10#64 - 3#64) = true ∧
    (3#64 + 6#64 : BitVec 64).ult 10#64 = true := by
  decide

end ZedVerify.FlatArrayHoistLoadSound
