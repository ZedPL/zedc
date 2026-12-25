/-
  Wave O27b Zero-Trust Lean 4.36.0 Formal Soundness Proofs
  (`w27b_lean_zeroaliasflatarrrawptrsound`):
  Zero-Aliasing Flat-Array `(data_ptr, len)` Preheader Hoisting,
  Affine Bounds-Check Elimination (BCE), and Interior-Pointer Owner-Liveness
  Dominance Proving Zero Use-After-Free (UAF) and Exact Load/Store Equivalence

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ZeroAliasFlatArrRawPtrSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — Flat-Array ABI Constants, Byte-Addressable Memory & Two-Tier Ownership Heap
      - `FLAT_META_BIT` (`16384 = 1 << 14`), header offsets (`-16`, `-8`, `0`, `8`, `16`),
        8-byte word stride (`ELEM_SHIFT = 3`, `ELEM_STRIDE = 8`), `NULL_PTR = 0#64`
      - `ArrObj` with explicit Perceus `rc : Nat` and `freed : Bool` liveness state
      - `OwnedHeap` with handle map `objs`, raw byte-addressed word memory `rawMem`,
        owning-handle provenance map `bufOwner`, and allocator liveness `allocLive`
      - `HeapWf` enforcing live/RC bi-implication (`freed = false ↔ rc > 0`), header
        consistency, non-wrapping flat buffer extent, element backing agreement, and
        pairwise flat-buffer disjointness across distinct live handles
      - Address & disjointness lemmas: `bv64_shl3_toNat`, `elemAddr_eq_nat`,
        `elemAddrNat_toNat`, `elemAddrNat_injective`,
        `distinct_live_flat_buffers_disjoint`, `rawMem_load_elem_eq`,
        `bufOwner_elem_eq`, `flat_elem_ne_header`

    Part 2 — Perceus RC Operations, Unique In-Place vs. COW Store & Raw-Pointer Semantics
      - `EvalRes` with explicit `.uaf`, `.oob`, `.nullDeref`, `.notFlat` fault states
      - Reference operations: `evalArrGet`, `evalArrSetInPlace`, `evalArrSetCow`,
        `evalRcDup`, `evalRcDrop`
      - Hoisted raw-pointer operations: `RawPtrCache`, `evalRawPtrLoad`, `evalRawPtrStore`
      - Preservation lemmas: `updateFlatElemHeap_preserves_wf`,
        `evalRcDup_preserves_wf`, `evalRcDrop_preserves_wf`,
        `evalRcDrop_other_preserves_obj`, `updateFlatElemHeap_other_preserves_obj`

    Part 3 — Null-Safe Preheader `(data_ptr, len)` Hoisting Diamond & Zero-Alias Invariance
      - `SlotMode` (`.readOnly`, `.readWriteUnique`), `CacheValid`, `evalPreheaderHoist`
      - `preheaderHoist_valid_of_wf`, `preheaderHoist_null_fallback`,
        `preheaderHoist_trie_fallback`, `preheaderHoist_shared_write_fallback`
      - `evalRawPtrLoad_eq_evalArrGet`, `evalRawPtrStore_eq_evalArrSetInPlace`
      - `cacheValid_preserved_by_updateFlatElem`, `cacheValid_preserved_by_other_rcDrop`,
        `cacheValid_preserved_by_rcDup_readOnly`

    Part 4 — Interior-Pointer Owner-Liveness Dominance & Zero-UAF Guarantees
      - Explicit structured CFG (`LoopCfg`, `CfgPath`, `Dom`, `NoDropOnPath`,
        `OwnerLivenessDominated`)
      - `dom_refl`, `dom_trans`, `dom_entry_all`, `owner_live_along_trace_no_drop`
      - Trace-level liveness model (`TraceAction`, `execTrace`, `TracePreservesOwner`)
      - `owner_liveness_dominance_zero_uaf_load`
      - `owner_liveness_dominance_zero_uaf_store`
      - `post_loop_drop_safe_after_interior_uses`

    Part 5 — Affine Bounds-Check Elimination (1D Unit, 1D Strided, Stencil Window, 2D, Signed)
      - `Affine1DPreheaderGuard`, `Affine1DWindowGuard`, `Affine2DPreheaderGuard`,
        `SignedNonNegGuard`, `checkAffine1DMachine`
      - `affine1d_in_bounds`, `affine1d_no_wrap`, `affine1d_unit_in_bounds`,
        `affine1d_window_in_bounds`, `affine2d_in_bounds`, `affine2d_no_wrap`,
        `machine_guard_1d_sound`, `signed_nonneg_implies_unsigned_lt`

    Part 6 — Loop SSA IR, Exact Load/Store Simulation & End-to-End Multi-Iteration Soundness
      - `IdxExpr`, `LoopStmt`, `SlotSpec`, `ZeroAliasLoopPlan`, `PlanSound`
      - `execStmtOrig` vs. `execStmtOpt`, `execBodyOrig` vs. `execBodyOpt`,
        `execLoopOrig` vs. `execLoopOpt`, `execNestedLoopOrig` vs. `execNestedLoopOpt`
      - `execStmt_sim_exact_zero_uaf`
      - `execBody_sim_exact_zero_uaf`
      - `zero_alias_flat_arr_loop_sound` (arbitrary iteration count `n`, zero UAF, exact state)
      - `zero_alias_flat_arr_nested_loop_sound` (2D outer-preheader hoisting over `rows * cols`)
      - `zero_alias_saxpy_load_store_equiv` (disjoint read-only `x` + unique write `y`)

    Part 7 — Fail-Closed Negative-Control Counterexample Theorems (`¬ ...`)
      - `neg_ctrl_owner_dropped_before_use_uaf` (dropping owner-liveness dominance)
      - `neg_ctrl_aliased_write_corrupts_ro_cache` (dropping zero-aliasing `hRead ≠ hWrite`)
      - `neg_ctrl_shared_rc2_inplace_store_unsound` (dropping `rc = 1` uniqueness for store)
      - `neg_ctrl_reallocated_buffer_stale_data_ptr` (dropping buffer non-reallocation)
      - `neg_ctrl_non_flat_trie_raw_ptr_unsound` (dropping `isFlat` flag check)
      - `neg_ctrl_affine_oob_off_by_one_unsound` (dropping affine BCE off-by-one guard)
      - `neg_ctrl_affine_wraparound_64bit_unsound` (dropping 64-bit non-wraparound guard)
      - `neg_ctrl_negative_signed_index_unsound` (dropping `0 ≤s idx` non-negativity guard)

    Part 8 — Kernel-Checked Executable End-to-End Witnesses (`decide` / `rfl`)
      - Witness 1: 4-iteration SAXPY read+write flat-array loop exact equivalence
      - Witness 2: 2D `3 × 4` row-major affine BCE loop exact equivalence
      - Witness 3: Loop with interleaved unrelated `dropOther` preserving owner liveness
      - Witness 4: Preheader fallback on null, legacy trie, and shared (`rc = 2`) write handles

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ZeroAliasFlatArrRawPtrSound.lean
-/

namespace ZedVerify.ZeroAliasFlatArrRawPtrSound

/-! ============================================================================
    Part 1: Flat-Array ABI Constants, Byte-Addressable Memory & Ownership Heap
    ============================================================================ -/

/-- Flat contiguous `S1Arr` metadata flag: bit 14 (`16384 = 1 << 14`). -/
def FLAT_META_BIT : BitVec 64 := BitVec.ofNat 64 16384

/-- Flat-array header byte offsets matching `ZedPL/zedc` `S1Arr` ABI. -/
def FLAT_OFF_RC   : BitVec 64 := 0xFFFFFFFFFFFFFFF0#64
def FLAT_OFF_META : BitVec 64 := 0xFFFFFFFFFFFFFFF8#64
def FLAT_OFF_LEN  : BitVec 64 := 0#64
def FLAT_OFF_CAP  : BitVec 64 := 8#64
def FLAT_OFF_DATA : BitVec 64 := 16#64

theorem flat_off_rc_eq_neg16 : FLAT_OFF_RC = BitVec.ofInt 64 (-16) := by decide
theorem flat_off_meta_eq_neg8 : FLAT_OFF_META = BitVec.ofInt 64 (-8) := by decide

/-- Element shift (`3`) and byte stride (`8 = 1 << 3`) for 64-bit word elements. -/
def ELEM_SHIFT  : Nat := 3
def ELEM_STRIDE : Nat := 8

/-- Null 64-bit pointer sentinel. -/
def NULL_PTR : BitVec 64 := 0#64

/-- Word modulus `2^64` and signed half-range `2^63`. -/
def WORD64_MOD  : Nat := 2 ^ 64
def WORD64_HALF : Nat := 2 ^ 63

/-- Predicate testing whether a metadata word marks a flat contiguous `S1Arr`. -/
def metaIsFlat (metaWord : BitVec 64) : Bool :=
  (metaWord &&& FLAT_META_BIT) != 0#64

/-- Runtime `S1Arr` object with explicit Perceus reference count `rc` and
    deallocation flag `freed`. When `metaIsFlat metaWord = true`, elements are
    stored contiguously at `dataPtr + i * 8`. When `false`, the object is a
    legacy 8-way `PVecRoot` trie. -/
structure ArrObj where
  rc       : Nat
  metaWord : BitVec 64
  len      : BitVec 64
  cap      : BitVec 64
  dataPtr  : BitVec 64
  elems    : Nat → BitVec 64
  freed    : Bool

/-- Returns `true` iff the array object has the flat contiguous metadata bit set. -/
def ArrObj.isFlat (o : ArrObj) : Bool :=
  metaIsFlat o.metaWord

/-- Two-tier Perceus ownership heap:
    - `objs`: high-level `S1Arr` object table keyed by non-null handle.
    - `rawMem`: low-level byte-addressed 64-bit word memory for headers and flat buffers.
    - `bufOwner`: provenance mapping each allocated flat element word address back to its
      owning `S1Arr` handle (guarantees pairwise disjointness of live flat buffers).
    - `allocLive`: allocator liveness table (`true` iff the handle's backing buffer is live). -/
structure OwnedHeap where
  objs      : BitVec 64 → Option ArrObj
  rawMem    : BitVec 64 → Option (BitVec 64)
  bufOwner  : BitVec 64 → Option (BitVec 64)
  allocLive : BitVec 64 → Bool

/-- Computes the 64-bit element address `basePtr + (idx <<< 3)`. -/
def elemAddr (basePtr idx : BitVec 64) : BitVec 64 :=
  basePtr + (idx <<< ELEM_SHIFT)

/-- Computes the 64-bit element address from a natural index `i`. -/
def elemAddrNat (basePtr : BitVec 64) (i : Nat) : BitVec 64 :=
  basePtr + BitVec.ofNat 64 (i * ELEM_STRIDE)

/-- Header word addresses for an `S1Arr` handle. -/
def rcAddr      (h : BitVec 64) : BitVec 64 := h + FLAT_OFF_RC
def metaAddr    (h : BitVec 64) : BitVec 64 := h + FLAT_OFF_META
def lenAddr     (h : BitVec 64) : BitVec 64 := h + FLAT_OFF_LEN
def capAddr     (h : BitVec 64) : BitVec 64 := h + FLAT_OFF_CAP
def dataPtrAddr (h : BitVec 64) : BitVec 64 := h + FLAT_OFF_DATA

/-- Well-formedness invariant for an `OwnedHeap`:
    1. `NULL_PTR` never maps to an object, live allocation, or header.
    2. For every handle `h` with `objs h = some o`:
       - Liveness matches positive RC: `o.freed = false ↔ o.rc > 0`,
         and `allocLive h = !o.freed`.
       - When live (`o.freed = false`), `len ≤ cap`, `len * 8 < 2^64`, and
         header words in `rawMem` match `o.metaWord`, `o.len`, `o.cap`, `o.dataPtr`.
       - When live and flat (`o.isFlat = true`), `dataPtr ≠ NULL_PTR`,
         `dataPtr + len * 8 < 2^64`, `rawMem (elemAddrNat o.dataPtr i) = some (o.elems i)`,
         and `bufOwner (elemAddrNat o.dataPtr i) = some h` for all `i < o.len.toNat`.
       - Header addresses of live objects never alias flat data buffers. -/
structure HeapWf (H : OwnedHeap) : Prop where
  null_no_obj : H.objs NULL_PTR = none
  null_not_live : H.allocLive NULL_PTR = false
  null_meta_unmapped : H.rawMem (metaAddr NULL_PTR) = none
  live_iff_rc_pos : ∀ h o, H.objs h = some o → (o.freed = false ↔ o.rc > 0)
  allocLive_eq : ∀ h o, H.objs h = some o → H.allocLive h = !o.freed
  unmapped_not_live : ∀ h, H.objs h = none → H.allocLive h = false
  len_le_cap : ∀ h o, H.objs h = some o → o.freed = false → o.len.toNat ≤ o.cap.toNat
  len_bytes_no_wrap : ∀ h o, H.objs h = some o → o.freed = false →
    o.len.toNat * ELEM_STRIDE < WORD64_MOD
  hdr_meta_ok : ∀ h o, H.objs h = some o → o.freed = false →
    H.rawMem (metaAddr h) = some o.metaWord
  hdr_len_ok : ∀ h o, H.objs h = some o → o.freed = false →
    H.rawMem (lenAddr h) = some o.len
  hdr_cap_ok : ∀ h o, H.objs h = some o → o.freed = false →
    H.rawMem (capAddr h) = some o.cap
  hdr_data_ok : ∀ h o, H.objs h = some o → o.freed = false →
    H.rawMem (dataPtrAddr h) = some o.dataPtr
  hdr_meta_not_buf : ∀ h o, H.objs h = some o → o.freed = false →
    H.bufOwner (metaAddr h) = none
  hdr_len_not_buf : ∀ h o, H.objs h = some o → o.freed = false →
    H.bufOwner (lenAddr h) = none
  hdr_cap_not_buf : ∀ h o, H.objs h = some o → o.freed = false →
    H.bufOwner (capAddr h) = none
  hdr_data_not_buf : ∀ h o, H.objs h = some o → o.freed = false →
    H.bufOwner (dataPtrAddr h) = none
  flat_data_nonnull : ∀ h o, H.objs h = some o → o.freed = false → o.isFlat = true →
    o.dataPtr ≠ NULL_PTR
  flat_buf_no_wrap : ∀ h o, H.objs h = some o → o.freed = false → o.isFlat = true →
    o.dataPtr.toNat + o.len.toNat * ELEM_STRIDE < WORD64_MOD
  flat_elems_agree : ∀ h o, H.objs h = some o → o.freed = false → o.isFlat = true →
    ∀ i : Nat, i < o.len.toNat →
      H.rawMem (elemAddrNat o.dataPtr i) = some (o.elems i)
  flat_bufOwner_agree : ∀ h o, H.objs h = some o → o.freed = false → o.isFlat = true →
    ∀ i : Nat, i < o.len.toNat →
      H.bufOwner (elemAddrNat o.dataPtr i) = some h

/-- Unsigned strict comparison `a <u b` in `BitVec 64` reduces to `a.toNat < b.toNat`. -/
theorem bv64_ult_iff (a b : BitVec 64) : a.ult b = true ↔ a.toNat < b.toNat := by
  simp [BitVec.ult]

/-- Unsigned non-strict comparison `a <=u b` in `BitVec 64` reduces to `a.toNat ≤ b.toNat`. -/
theorem bv64_ule_iff (a b : BitVec 64) : a.ule b = true ↔ a.toNat ≤ b.toNat := by
  simp [BitVec.ule]

/-- Left-shifting `idx` by `3` equals `idx.toNat * 8` when `idx.toNat * 8 < 2^64`. -/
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

/-- `elemAddr base idx` equals `elemAddrNat base idx.toNat` under non-wraparound. -/
theorem elemAddr_eq_nat (basePtr idx : BitVec 64)
    (hNoWrap : idx.toNat * ELEM_STRIDE < WORD64_MOD) :
    elemAddr basePtr idx = elemAddrNat basePtr idx.toNat := by
  unfold elemAddr elemAddrNat
  rw [bv64_shl3_eq_ofNat_mul8 idx hNoWrap]

/-- Non-wrapping `toNat` value of `elemAddrNat basePtr i`. -/
theorem elemAddrNat_toNat (basePtr : BitVec 64) (i : Nat)
    (hNoWrap : basePtr.toNat + i * ELEM_STRIDE < WORD64_MOD) :
    (elemAddrNat basePtr i).toNat = basePtr.toNat + i * ELEM_STRIDE := by
  unfold elemAddrNat WORD64_MOD at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : i * ELEM_STRIDE < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h1]
  exact Nat.mod_eq_of_lt hNoWrap

/-- `elemAddrNat` is injective on in-bounds non-wrapping indices. -/
theorem elemAddrNat_injective (basePtr : BitVec 64) (i j : Nat)
    (hI : basePtr.toNat + i * ELEM_STRIDE < WORD64_MOD)
    (hJ : basePtr.toNat + j * ELEM_STRIDE < WORD64_MOD)
    (hEq : elemAddrNat basePtr i = elemAddrNat basePtr j) :
    i = j := by
  have hNat : (elemAddrNat basePtr i).toNat = (elemAddrNat basePtr j).toNat := by
    rw [hEq]
  rw [elemAddrNat_toNat basePtr i hI, elemAddrNat_toNat basePtr j hJ] at hNat
  unfold ELEM_STRIDE at hNat
  omega

/-- Distinct live flat array handles have completely disjoint element word addresses. -/
theorem distinct_live_flat_buffers_disjoint {H : OwnedHeap} (hWf : HeapWf H)
    {h₁ h₂ : BitVec 64} {o₁ o₂ : ArrObj}
    (hNe : h₁ ≠ h₂)
    (hObj₁ : H.objs h₁ = some o₁) (hLive₁ : o₁.freed = false) (hFlat₁ : o₁.isFlat = true)
    (hObj₂ : H.objs h₂ = some o₂) (hLive₂ : o₂.freed = false) (hFlat₂ : o₂.isFlat = true)
    {i j : Nat} (hi : i < o₁.len.toNat) (hj : j < o₂.len.toNat) :
    elemAddrNat o₁.dataPtr i ≠ elemAddrNat o₂.dataPtr j := by
  intro hEq
  have h1 := hWf.flat_bufOwner_agree h₁ o₁ hObj₁ hLive₁ hFlat₁ i hi
  have h2 := hWf.flat_bufOwner_agree h₂ o₂ hObj₂ hLive₂ hFlat₂ j hj
  rw [hEq] at h1
  rw [h1] at h2
  injection h2 with hSame
  exact hNe hSame

/-- Reading `rawMem` at `elemAddr o.dataPtr idx` returns `some (o.elems idx.toNat)`
    for any in-bounds index on a live flat array. -/
theorem rawMem_load_elem_eq {H : OwnedHeap} (hWf : HeapWf H)
    {h : BitVec 64} {o : ArrObj}
    (hObj : H.objs h = some o) (hLive : o.freed = false) (hFlat : o.isFlat = true)
    {idx : BitVec 64} (hLt : idx.toNat < o.len.toNat) :
    H.rawMem (elemAddr o.dataPtr idx) = some (o.elems idx.toNat) := by
  have hLenNW := hWf.len_bytes_no_wrap h o hObj hLive
  have hIdxNW : idx.toNat * ELEM_STRIDE < WORD64_MOD := by
    have hMul : idx.toNat * ELEM_STRIDE ≤ o.len.toNat * ELEM_STRIDE :=
      Nat.mul_le_mul_right ELEM_STRIDE (Nat.le_of_lt hLt)
    omega
  rw [elemAddr_eq_nat o.dataPtr idx hIdxNW]
  exact hWf.flat_elems_agree h o hObj hLive hFlat idx.toNat hLt

/-- `bufOwner` at `elemAddr o.dataPtr idx` returns `some h` for any in-bounds index
    on a live flat array. -/
theorem bufOwner_elem_eq {H : OwnedHeap} (hWf : HeapWf H)
    {h : BitVec 64} {o : ArrObj}
    (hObj : H.objs h = some o) (hLive : o.freed = false) (hFlat : o.isFlat = true)
    {idx : BitVec 64} (hLt : idx.toNat < o.len.toNat) :
    H.bufOwner (elemAddr o.dataPtr idx) = some h := by
  have hLenNW := hWf.len_bytes_no_wrap h o hObj hLive
  have hIdxNW : idx.toNat * ELEM_STRIDE < WORD64_MOD := by
    have hMul : idx.toNat * ELEM_STRIDE ≤ o.len.toNat * ELEM_STRIDE :=
      Nat.mul_le_mul_right ELEM_STRIDE (Nat.le_of_lt hLt)
    omega
  rw [elemAddr_eq_nat o.dataPtr idx hIdxNW]
  exact hWf.flat_bufOwner_agree h o hObj hLive hFlat idx.toNat hLt

/-- Any live object's flat element address never aliases any live object's header address. -/
theorem flat_elem_ne_header {H : OwnedHeap} (hWf : HeapWf H)
    {h₁ h₂ : BitVec 64} {o₁ o₂ : ArrObj}
    (hObj₁ : H.objs h₁ = some o₁) (hLive₁ : o₁.freed = false) (hFlat₁ : o₁.isFlat = true)
    (hObj₂ : H.objs h₂ = some o₂) (hLive₂ : o₂.freed = false)
    {i : Nat} (hi : i < o₁.len.toNat) :
    elemAddrNat o₁.dataPtr i ≠ metaAddr h₂ ∧
    elemAddrNat o₁.dataPtr i ≠ lenAddr h₂ ∧
    elemAddrNat o₁.dataPtr i ≠ capAddr h₂ ∧
    elemAddrNat o₁.dataPtr i ≠ dataPtrAddr h₂ := by
  have hOwn := hWf.flat_bufOwner_agree h₁ o₁ hObj₁ hLive₁ hFlat₁ i hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq; rw [heq, hWf.hdr_meta_not_buf h₂ o₂ hObj₂ hLive₂] at hOwn; cases hOwn
  · intro heq; rw [heq, hWf.hdr_len_not_buf h₂ o₂ hObj₂ hLive₂] at hOwn; cases hOwn
  · intro heq; rw [heq, hWf.hdr_cap_not_buf h₂ o₂ hObj₂ hLive₂] at hOwn; cases hOwn
  · intro heq; rw [heq, hWf.hdr_data_not_buf h₂ o₂ hObj₂ hLive₂] at hOwn; cases hOwn

/-! ============================================================================
    Part 2: Perceus RC Operations, In-Place vs. COW Store & Raw-Pointer Semantics
    ============================================================================ -/

/-- Evaluation result with explicit Use-After-Free (`.uaf`), Out-of-Bounds (`.oob`),
    Null Dereference (`.nullDeref`), and Non-Flat (`.notFlat`) fault outcomes. -/
inductive EvalRes (α : Type) where
  | ok        (val : α) (heap : OwnedHeap) : EvalRes α
  | oob       : EvalRes α
  | uaf       : EvalRes α
  | nullDeref : EvalRes α
  | notFlat   : EvalRes α

/-- Predicate stating that an evaluation result did NOT trap with Use-After-Free. -/
def EvalRes.noUaf {α : Type} : EvalRes α → Prop
  | .uaf => False
  | _    => True

/-- Predicate stating that an evaluation result succeeded cleanly with no fault. -/
def EvalRes.isOk {α : Type} : EvalRes α → Prop
  | .ok _ _ => True
  | _       => False

/-- Reference checked `s1_arr_get(h, idx)` semantics. -/
def evalArrGet (H : OwnedHeap) (h idx : BitVec 64) : EvalRes (BitVec 64) :=
  if h == NULL_PTR then
    .nullDeref
  else
    match H.objs h with
    | none => .uaf
    | some o =>
      if o.freed then
        .uaf
      else if idx.ult o.len then
        .ok (o.elems idx.toNat) H
      else
        .oob

/-- Functional helper updating a single element of an `ArrObj` in place. -/
def ArrObj.setElem (o : ArrObj) (i : Nat) (v : BitVec 64) : ArrObj :=
  { o with elems := fun k => if k == i then v else o.elems k }

/-- Updates a flat array element in place in both `objs` and `rawMem`. -/
def updateFlatElemHeap (H : OwnedHeap) (h : BitVec 64) (o : ArrObj)
    (idx val : BitVec 64) : OwnedHeap :=
  let addr := elemAddr o.dataPtr idx
  let o' := o.setElem idx.toNat val
  { H with
    objs := fun k => if k == h then some o' else H.objs k
    rawMem := fun a => if a == addr then some val else H.rawMem a }

/-- Reference unique in-place `s1_arr_set_unique(h, idx, val)` semantics:
    requires live flat object with `rc = 1` (unique ownership) and `idx <u len`. -/
def evalArrSetInPlace (H : OwnedHeap) (h idx val : BitVec 64) : EvalRes Unit :=
  if h == NULL_PTR then
    .nullDeref
  else
    match H.objs h with
    | none => .uaf
    | some o =>
      if o.freed then
        .uaf
      else if !o.isFlat then
        .notFlat
      else if !(idx.ult o.len) then
        .oob
      else if o.rc != 1 then
        .notFlat
      else
        .ok () (updateFlatElemHeap H h o idx val)

/-- Reference Copy-On-Write (COW) `s1_arr_set_cow(h, idx, val, freshHandle, freshBuf)`
    semantics: when `rc = 1`, mutates `h` in place and returns `h`; when `rc > 1`,
    clones into `freshHandle` at `freshBuf`, decrements `h.rc`, and leaves `h.elems`
    unchanged. -/
def evalArrSetCow (H : OwnedHeap) (h idx val freshH freshBuf : BitVec 64) :
    EvalRes (BitVec 64) :=
  if h == NULL_PTR then
    .nullDeref
  else
    match H.objs h with
    | none => .uaf
    | some o =>
      if o.freed then
        .uaf
      else if !(idx.ult o.len) then
        .oob
      else if o.rc == 1 then
        .ok h (updateFlatElemHeap H h o idx val)
      else
        let oOld := { o with rc := o.rc - 1 }
        let oNew : ArrObj :=
          { o with
            rc := 1
            dataPtr := freshBuf
            elems := fun k => if k == idx.toNat then val else o.elems k
            freed := false }
        let H' : OwnedHeap :=
          { H with
            objs := fun k =>
              if k == freshH then some oNew
              else if k == h then some oOld
              else H.objs k
            allocLive := fun k =>
              if k == freshH then true else H.allocLive k }
        .ok freshH H'

/-- Perceus `s1_rc_dup(h)`: increments `rc` by 1 on a live handle. -/
def evalRcDup (H : OwnedHeap) (h : BitVec 64) : OwnedHeap :=
  match H.objs h with
  | none => H
  | some o =>
    if o.freed then H
    else
      { H with
        objs := fun k => if k == h then some { o with rc := o.rc + 1 } else H.objs k }

/-- Perceus `s1_rc_drop(h)`: decrements `rc` by 1; if `rc` reaches `0`, marks `o.freed := true`
    and `allocLive h := false` (freeing the backing buffer so any subsequent interior-pointer
    dereference traps with `.uaf`). -/
def evalRcDrop (H : OwnedHeap) (h : BitVec 64) : OwnedHeap :=
  match H.objs h with
  | none => H
  | some o =>
    if o.freed then H
    else if o.rc ≤ 1 then
      { H with
        objs := fun k => if k == h then some { o with rc := 0, freed := true } else H.objs k
        allocLive := fun k => if k == h then false else H.allocLive k }
    else
      { H with
        objs := fun k => if k == h then some { o with rc := o.rc - 1 } else H.objs k }

/-- Preheader-hoisted raw-pointer cache `(ownerHandle, dataPtr, len, isFlat, writableUnique)`. -/
structure RawPtrCache where
  ownerHandle    : BitVec 64
  dataPtr        : BitVec 64
  len            : BitVec 64
  isFlat         : Bool
  writableUnique : Bool
  deriving DecidableEq, Repr

/-- Optimized raw-pointer element load `[dataPtr + idx * 8]` (no handle deref, no bounds check).
    Checks backing-buffer liveness via `bufOwner` and `allocLive` so any UAF is explicitly
    detected as `.uaf`. -/
def evalRawPtrLoad (H : OwnedHeap) (c : RawPtrCache) (idx : BitVec 64) :
    EvalRes (BitVec 64) :=
  let addr := elemAddr c.dataPtr idx
  match H.bufOwner addr with
  | none => .uaf
  | some hOwner =>
    if !H.allocLive hOwner then
      .uaf
    else
      match H.rawMem addr with
      | none => .uaf
      | some v => .ok v H

/-- Optimized raw-pointer element store `[dataPtr + idx * 8] := val` (no handle deref,
    no bounds check, no COW branch). Checks backing-buffer liveness via `bufOwner` and
    `allocLive` so any UAF is explicitly detected as `.uaf`. -/
def evalRawPtrStore (H : OwnedHeap) (c : RawPtrCache) (idx val : BitVec 64) :
    EvalRes Unit :=
  let addr := elemAddr c.dataPtr idx
  match H.bufOwner addr with
  | none => .uaf
  | some hOwner =>
    if !H.allocLive hOwner then
      .uaf
    else
      match H.objs hOwner with
      | none => .uaf
      | some o =>
        if o.freed then .uaf
        else .ok () (updateFlatElemHeap H hOwner o idx val)

/-- `updateFlatElemHeap` preserves `HeapWf` on a live flat array and in-bounds index. -/
theorem updateFlatElemHeap_preserves_wf {H : OwnedHeap} (hWf : HeapWf H)
    {h : BitVec 64} {o : ArrObj}
    (hObj : H.objs h = some o) (hLive : o.freed = false) (hFlat : o.isFlat = true)
    {idx val : BitVec 64} (hLt : idx.toNat < o.len.toNat) :
    HeapWf (updateFlatElemHeap H h o idx val) := by
  have hNeNull : h ≠ NULL_PTR := by
    intro heq; subst heq; rw [hWf.null_no_obj] at hObj; cases hObj
  have hLenNW := hWf.len_bytes_no_wrap h o hObj hLive
  have hIdxNW : idx.toNat * ELEM_STRIDE < WORD64_MOD := by
    have hMul : idx.toNat * ELEM_STRIDE ≤ o.len.toNat * ELEM_STRIDE :=
      Nat.mul_le_mul_right ELEM_STRIDE (Nat.le_of_lt hLt)
    omega
  have hAddrEq : elemAddr o.dataPtr idx = elemAddrNat o.dataPtr idx.toNat :=
    elemAddr_eq_nat o.dataPtr idx hIdxNW
  have hBufNW := hWf.flat_buf_no_wrap h o hObj hLive hFlat
  have hIdxBufNW : o.dataPtr.toNat + idx.toNat * ELEM_STRIDE < WORD64_MOD := by
    have hMul : idx.toNat * ELEM_STRIDE ≤ o.len.toNat * ELEM_STRIDE :=
      Nat.mul_le_mul_right ELEM_STRIDE (Nat.le_of_lt hLt)
    omega
  constructor
  · simp [updateFlatElemHeap, hNeNull.symm, hWf.null_no_obj]
  · exact hWf.null_not_live
  · simp only [updateFlatElemHeap]
    have hNe : metaAddr NULL_PTR ≠ elemAddr o.dataPtr idx := by
      intro heq
      have hRaw := hWf.flat_elems_agree h o hObj hLive hFlat idx.toNat hLt
      rw [← hAddrEq, ← heq, hWf.null_meta_unmapped] at hRaw
      cases hRaw
    simp [hNe, hWf.null_meta_unmapped]
  · intro h' o' hObj'
    simp only [updateFlatElemHeap] at hObj'
    by_cases hEq : h' = h
    · subst hEq; simp at hObj'; subst hObj'; exact hWf.live_iff_rc_pos h' o hObj
    · simp [hEq] at hObj'; exact hWf.live_iff_rc_pos h' o' hObj'
  · intro h' o' hObj'
    simp only [updateFlatElemHeap] at hObj' ⊢
    by_cases hEq : h' = h
    · subst hEq; simp at hObj'; subst hObj'; exact hWf.allocLive_eq h' o hObj
    · simp [hEq] at hObj'; exact hWf.allocLive_eq h' o' hObj'
  · intro h' hNone
    simp only [updateFlatElemHeap] at hNone ⊢
    by_cases hEq : h' = h
    · subst hEq; simp at hNone
    · simp [hEq] at hNone; exact hWf.unmapped_not_live h' hNone
  · intro h' o' hObj' hLive'
    simp only [updateFlatElemHeap] at hObj'
    by_cases hEq : h' = h
    · subst hEq; simp at hObj'; subst hObj'; exact hWf.len_le_cap h' o hObj hLive
    · simp [hEq] at hObj'; exact hWf.len_le_cap h' o' hObj' hLive'
  · intro h' o' hObj' hLive'
    simp only [updateFlatElemHeap] at hObj'
    by_cases hEq : h' = h
    · subst hEq; simp at hObj'; subst hObj'; exact hWf.len_bytes_no_wrap h' o hObj hLive
    · simp [hEq] at hObj'; exact hWf.len_bytes_no_wrap h' o' hObj' hLive'
  · intro h' o' hObj' hLive'
    simp only [updateFlatElemHeap] at hObj' ⊢
    by_cases hEq : h' = h
    · subst hEq; simp at hObj'; subst hObj'
      have hHdr := (flat_elem_ne_header hWf hObj hLive hFlat hObj hLive hLt).1
      rw [← hAddrEq] at hHdr
      simp [hHdr.symm, ArrObj.setElem, hWf.hdr_meta_ok h' o hObj hLive]
    · simp [hEq] at hObj'
      have hHdr := (flat_elem_ne_header hWf hObj hLive hFlat hObj' hLive' hLt).1
      rw [← hAddrEq] at hHdr
      simp [hHdr.symm, hWf.hdr_meta_ok h' o' hObj' hLive']
  · intro h' o' hObj' hLive'
    simp only [updateFlatElemHeap] at hObj' ⊢
    by_cases hEq : h' = h
    · subst hEq; simp at hObj'; subst hObj'
      have hHdr := (flat_elem_ne_header hWf hObj hLive hFlat hObj hLive hLt).2.1
      rw [← hAddrEq] at hHdr
      simp [hHdr.symm, ArrObj.setElem, hWf.hdr_len_ok h' o hObj hLive]
    · simp [hEq] at hObj'
      have hHdr := (flat_elem_ne_header hWf hObj hLive hFlat hObj' hLive' hLt).2.1
      rw [← hAddrEq] at hHdr
      simp [hHdr.symm, hWf.hdr_len_ok h' o' hObj' hLive']
  · intro h' o' hObj' hLive'
    simp only [updateFlatElemHeap] at hObj' ⊢
    by_cases hEq : h' = h
    · subst hEq; simp at hObj'; subst hObj'
      have hHdr := (flat_elem_ne_header hWf hObj hLive hFlat hObj hLive hLt).2.2.1
      rw [← hAddrEq] at hHdr
      simp [hHdr.symm, ArrObj.setElem, hWf.hdr_cap_ok h' o hObj hLive]
    · simp [hEq] at hObj'
      have hHdr := (flat_elem_ne_header hWf hObj hLive hFlat hObj' hLive' hLt).2.2.1
      rw [← hAddrEq] at hHdr
      simp [hHdr.symm, hWf.hdr_cap_ok h' o' hObj' hLive']
  · intro h' o' hObj' hLive'
    simp only [updateFlatElemHeap] at hObj' ⊢
    by_cases hEq : h' = h
    · subst hEq; simp at hObj'; subst hObj'
      have hHdr := (flat_elem_ne_header hWf hObj hLive hFlat hObj hLive hLt).2.2.2
      rw [← hAddrEq] at hHdr
      simp [hHdr.symm, ArrObj.setElem, hWf.hdr_data_ok h' o hObj hLive]
    · simp [hEq] at hObj'
      have hHdr := (flat_elem_ne_header hWf hObj hLive hFlat hObj' hLive' hLt).2.2.2
      rw [← hAddrEq] at hHdr
      simp [hHdr.symm, hWf.hdr_data_ok h' o' hObj' hLive']
  · intro h' o' hObj' hLive'
    simp only [updateFlatElemHeap] at hObj' ⊢
    by_cases hEq : h' = h
    · subst hEq; simp at hObj'; subst hObj'; exact hWf.hdr_meta_not_buf h' o hObj hLive
    · simp [hEq] at hObj'; exact hWf.hdr_meta_not_buf h' o' hObj' hLive'
  · intro h' o' hObj' hLive'
    simp only [updateFlatElemHeap] at hObj' ⊢
    by_cases hEq : h' = h
    · subst hEq; simp at hObj'; subst hObj'; exact hWf.hdr_len_not_buf h' o hObj hLive
    · simp [hEq] at hObj'; exact hWf.hdr_len_not_buf h' o' hObj' hLive'
  · intro h' o' hObj' hLive'
    simp only [updateFlatElemHeap] at hObj' ⊢
    by_cases hEq : h' = h
    · subst hEq; simp at hObj'; subst hObj'; exact hWf.hdr_cap_not_buf h' o hObj hLive
    · simp [hEq] at hObj'; exact hWf.hdr_cap_not_buf h' o' hObj' hLive'
  · intro h' o' hObj' hLive'
    simp only [updateFlatElemHeap] at hObj' ⊢
    by_cases hEq : h' = h
    · subst hEq; simp at hObj'; subst hObj'; exact hWf.hdr_data_not_buf h' o hObj hLive
    · simp [hEq] at hObj'; exact hWf.hdr_data_not_buf h' o' hObj' hLive'
  · intro h' o' hObj' hLive' hFlat'
    simp only [updateFlatElemHeap] at hObj'
    by_cases hEq : h' = h
    · subst hEq; simp at hObj'; subst hObj'; exact hWf.flat_data_nonnull h' o hObj hLive hFlat
    · simp [hEq] at hObj'; exact hWf.flat_data_nonnull h' o' hObj' hLive' hFlat'
  · intro h' o' hObj' hLive' hFlat'
    simp only [updateFlatElemHeap] at hObj'
    by_cases hEq : h' = h
    · subst hEq; simp at hObj'; subst hObj'; exact hWf.flat_buf_no_wrap h' o hObj hLive hFlat
    · simp [hEq] at hObj'; exact hWf.flat_buf_no_wrap h' o' hObj' hLive' hFlat'
  · intro h' o' hObj' hLive' hFlat' i hi
    simp only [updateFlatElemHeap] at hObj' ⊢
    by_cases hEq : h' = h
    · subst hEq; simp at hObj'; subst hObj'
      simp only [ArrObj.setElem] at hi ⊢
      by_cases hiEq : i = idx.toNat
      · subst hiEq; simp [hAddrEq]
      · have hIBufNW : o.dataPtr.toNat + i * ELEM_STRIDE < WORD64_MOD := by
          have hMul : i * ELEM_STRIDE ≤ o.len.toNat * ELEM_STRIDE :=
            Nat.mul_le_mul_right ELEM_STRIDE (Nat.le_of_lt hi)
          omega
        have hAddrNe : elemAddrNat o.dataPtr i ≠ elemAddr o.dataPtr idx := by
          rw [hAddrEq]
          intro he
          exact hiEq (elemAddrNat_injective o.dataPtr i idx.toNat hIBufNW hIdxBufNW he)
        simp [hAddrNe, hiEq, hWf.flat_elems_agree h' o hObj hLive hFlat i hi]
    · simp [hEq] at hObj'
      have hDisj := distinct_live_flat_buffers_disjoint hWf hEq hObj' hLive' hFlat' hObj hLive hFlat hi hLt
      rw [← hAddrEq] at hDisj
      simp [hDisj, hWf.flat_elems_agree h' o' hObj' hLive' hFlat' i hi]
  · intro h' o' hObj' hLive' hFlat' i hi
    simp only [updateFlatElemHeap] at hObj' ⊢
    by_cases hEq : h' = h
    · subst hEq; simp at hObj'; subst hObj'; exact hWf.flat_bufOwner_agree h' o hObj hLive hFlat i hi
    · simp [hEq] at hObj'; exact hWf.flat_bufOwner_agree h' o' hObj' hLive' hFlat' i hi

/-- `updateFlatElemHeap` on handle `hW` leaves every other handle `hOther ≠ hW` completely
    unchanged in `objs` and `allocLive`. -/
theorem updateFlatElemHeap_other_preserves_obj (H : OwnedHeap)
    {hW hOther : BitVec 64} {oW : ArrObj} {idx val : BitVec 64}
    (hNe : hOther ≠ hW) :
    (updateFlatElemHeap H hW oW idx val).objs hOther = H.objs hOther ∧
    (updateFlatElemHeap H hW oW idx val).allocLive hOther = H.allocLive hOther := by
  simp [updateFlatElemHeap, hNe]

/-- `evalRcDup` preserves `HeapWf`. -/
theorem evalRcDup_preserves_wf {H : OwnedHeap} (hWf : HeapWf H) (h : BitVec 64) :
    HeapWf (evalRcDup H h) := by
  unfold evalRcDup
  cases hObj : H.objs h with
  | none => exact hWf
  | some o =>
    by_cases hFr : o.freed = true
    · simp [hFr, hWf]
    · have hLive : o.freed = false := Bool.eq_false_iff.mpr hFr
      simp only [hLive, Bool.false_eq_true, ↓reduceIte]
      have hNeNull : h ≠ NULL_PTR := by
        intro heq; subst heq; rw [hWf.null_no_obj] at hObj; cases hObj
      constructor
      · simp [hNeNull.symm, hWf.null_no_obj]
      · exact hWf.null_not_live
      · exact hWf.null_meta_unmapped
      · intro h' o' hObj'; dsimp only at hObj'
        by_cases hEq : h' = h
        · subst hEq; simp at hObj'; subst hObj'; simp
        · simp [hEq] at hObj'; exact hWf.live_iff_rc_pos h' o' hObj'
      · intro h' o' hObj'; dsimp only at hObj' ⊢
        by_cases hEq : h' = h
        · subst hEq; simp at hObj'; subst hObj'; simpa [hLive] using hWf.allocLive_eq h' o hObj
        · simp [hEq] at hObj'; exact hWf.allocLive_eq h' o' hObj'
      · intro h' hNone; dsimp only at hNone ⊢
        by_cases hEq : h' = h
        · subst hEq; simp at hNone
        · simp [hEq] at hNone; exact hWf.unmapped_not_live h' hNone
      · intro h' o' hObj' hL'; dsimp only at hObj'
        by_cases hEq : h' = h
        · subst hEq; simp at hObj'; subst hObj'; exact hWf.len_le_cap h' o hObj hLive
        · simp [hEq] at hObj'; exact hWf.len_le_cap h' o' hObj' hL'
      · intro h' o' hObj' hL'; dsimp only at hObj'
        by_cases hEq : h' = h
        · subst hEq; simp at hObj'; subst hObj'; exact hWf.len_bytes_no_wrap h' o hObj hLive
        · simp [hEq] at hObj'; exact hWf.len_bytes_no_wrap h' o' hObj' hL'
      · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
        by_cases hEq : h' = h
        · subst hEq; simp at hObj'; subst hObj'; exact hWf.hdr_meta_ok h' o hObj hLive
        · simp [hEq] at hObj'; exact hWf.hdr_meta_ok h' o' hObj' hL'
      · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
        by_cases hEq : h' = h
        · subst hEq; simp at hObj'; subst hObj'; exact hWf.hdr_len_ok h' o hObj hLive
        · simp [hEq] at hObj'; exact hWf.hdr_len_ok h' o' hObj' hL'
      · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
        by_cases hEq : h' = h
        · subst hEq; simp at hObj'; subst hObj'; exact hWf.hdr_cap_ok h' o hObj hLive
        · simp [hEq] at hObj'; exact hWf.hdr_cap_ok h' o' hObj' hL'
      · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
        by_cases hEq : h' = h
        · subst hEq; simp at hObj'; subst hObj'; exact hWf.hdr_data_ok h' o hObj hLive
        · simp [hEq] at hObj'; exact hWf.hdr_data_ok h' o' hObj' hL'
      · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
        by_cases hEq : h' = h
        · subst hEq; simp at hObj'; subst hObj'; exact hWf.hdr_meta_not_buf h' o hObj hLive
        · simp [hEq] at hObj'; exact hWf.hdr_meta_not_buf h' o' hObj' hL'
      · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
        by_cases hEq : h' = h
        · subst hEq; simp at hObj'; subst hObj'; exact hWf.hdr_len_not_buf h' o hObj hLive
        · simp [hEq] at hObj'; exact hWf.hdr_len_not_buf h' o' hObj' hL'
      · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
        by_cases hEq : h' = h
        · subst hEq; simp at hObj'; subst hObj'; exact hWf.hdr_cap_not_buf h' o hObj hLive
        · simp [hEq] at hObj'; exact hWf.hdr_cap_not_buf h' o' hObj' hL'
      · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
        by_cases hEq : h' = h
        · subst hEq; simp at hObj'; subst hObj'; exact hWf.hdr_data_not_buf h' o hObj hLive
        · simp [hEq] at hObj'; exact hWf.hdr_data_not_buf h' o' hObj' hL'
      · intro h' o' hObj' hL' hF'; dsimp only at hObj'
        by_cases hEq : h' = h
        · subst hEq; simp at hObj'; subst hObj'; exact hWf.flat_data_nonnull h' o hObj hLive hF'
        · simp [hEq] at hObj'; exact hWf.flat_data_nonnull h' o' hObj' hL' hF'
      · intro h' o' hObj' hL' hF'; dsimp only at hObj'
        by_cases hEq : h' = h
        · subst hEq; simp at hObj'; subst hObj'; exact hWf.flat_buf_no_wrap h' o hObj hLive hF'
        · simp [hEq] at hObj'; exact hWf.flat_buf_no_wrap h' o' hObj' hL' hF'
      · intro h' o' hObj' hL' hF' i hi; dsimp only at hObj' ⊢
        by_cases hEq : h' = h
        · subst hEq; simp at hObj'; subst hObj'; exact hWf.flat_elems_agree h' o hObj hLive hF' i hi
        · simp [hEq] at hObj'; exact hWf.flat_elems_agree h' o' hObj' hL' hF' i hi
      · intro h' o' hObj' hL' hF' i hi; dsimp only at hObj' ⊢
        by_cases hEq : h' = h
        · subst hEq; simp at hObj'; subst hObj'; exact hWf.flat_bufOwner_agree h' o hObj hLive hF' i hi
        · simp [hEq] at hObj'; exact hWf.flat_bufOwner_agree h' o' hObj' hL' hF' i hi

/-- `evalRcDrop` preserves `HeapWf`. -/
theorem evalRcDrop_preserves_wf {H : OwnedHeap} (hWf : HeapWf H) (h : BitVec 64) :
    HeapWf (evalRcDrop H h) := by
  unfold evalRcDrop
  cases hObj : H.objs h with
  | none => exact hWf
  | some o =>
    by_cases hFr : o.freed = true
    · simp [hFr, hWf]
    · have hLive : o.freed = false := Bool.eq_false_iff.mpr hFr
      have hNeNull : h ≠ NULL_PTR := by
        intro heq; subst heq; rw [hWf.null_no_obj] at hObj; cases hObj
      simp only [hLive, Bool.false_eq_true, ↓reduceIte]
      by_cases hRc1 : o.rc ≤ 1
      · simp only [hRc1, ↓reduceIte]
        constructor
        · simp [hNeNull.symm, hWf.null_no_obj]
        · simp [hNeNull.symm, hWf.null_not_live]
        · exact hWf.null_meta_unmapped
        · intro h' o' hObj'; dsimp only at hObj'
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; simp
          · simp [hEq] at hObj'; exact hWf.live_iff_rc_pos h' o' hObj'
        · intro h' o' hObj'; dsimp only at hObj' ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hObj' ⊢; subst hObj'; rfl
          · simp [hEq] at hObj' ⊢; exact hWf.allocLive_eq h' o' hObj'
        · intro h' hNone; dsimp only at hNone ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hNone
          · simp [hEq] at hNone ⊢; exact hWf.unmapped_not_live h' hNone
        · intro h' o' hObj' hL'; dsimp only at hObj'
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; cases hL'
          · simp [hEq] at hObj'; exact hWf.len_le_cap h' o' hObj' hL'
        · intro h' o' hObj' hL'; dsimp only at hObj'
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; cases hL'
          · simp [hEq] at hObj'; exact hWf.len_bytes_no_wrap h' o' hObj' hL'
        · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; cases hL'
          · simp [hEq] at hObj'; exact hWf.hdr_meta_ok h' o' hObj' hL'
        · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; cases hL'
          · simp [hEq] at hObj'; exact hWf.hdr_len_ok h' o' hObj' hL'
        · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; cases hL'
          · simp [hEq] at hObj'; exact hWf.hdr_cap_ok h' o' hObj' hL'
        · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; cases hL'
          · simp [hEq] at hObj'; exact hWf.hdr_data_ok h' o' hObj' hL'
        · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; cases hL'
          · simp [hEq] at hObj'; exact hWf.hdr_meta_not_buf h' o' hObj' hL'
        · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; cases hL'
          · simp [hEq] at hObj'; exact hWf.hdr_len_not_buf h' o' hObj' hL'
        · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; cases hL'
          · simp [hEq] at hObj'; exact hWf.hdr_cap_not_buf h' o' hObj' hL'
        · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; cases hL'
          · simp [hEq] at hObj'; exact hWf.hdr_data_not_buf h' o' hObj' hL'
        · intro h' o' hObj' hL' hF'; dsimp only at hObj'
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; cases hL'
          · simp [hEq] at hObj'; exact hWf.flat_data_nonnull h' o' hObj' hL' hF'
        · intro h' o' hObj' hL' hF'; dsimp only at hObj'
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; cases hL'
          · simp [hEq] at hObj'; exact hWf.flat_buf_no_wrap h' o' hObj' hL' hF'
        · intro h' o' hObj' hL' hF' i hi; dsimp only at hObj' ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; cases hL'
          · simp [hEq] at hObj'; exact hWf.flat_elems_agree h' o' hObj' hL' hF' i hi
        · intro h' o' hObj' hL' hF' i hi; dsimp only at hObj' ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; cases hL'
          · simp [hEq] at hObj'; exact hWf.flat_bufOwner_agree h' o' hObj' hL' hF' i hi
      · simp only [hRc1, ↓reduceIte]
        have hRcGt1 : o.rc > 1 := by omega
        constructor
        · simp [hNeNull.symm, hWf.null_no_obj]
        · exact hWf.null_not_live
        · exact hWf.null_meta_unmapped
        · intro h' o' hObj'; dsimp only at hObj'
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; simp; omega
          · simp [hEq] at hObj'; exact hWf.live_iff_rc_pos h' o' hObj'
        · intro h' o' hObj'; dsimp only at hObj' ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; simpa [hLive] using hWf.allocLive_eq h' o hObj
          · simp [hEq] at hObj'; exact hWf.allocLive_eq h' o' hObj'
        · intro h' hNone; dsimp only at hNone ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hNone
          · simp [hEq] at hNone; exact hWf.unmapped_not_live h' hNone
        · intro h' o' hObj' hL'; dsimp only at hObj'
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; exact hWf.len_le_cap h' o hObj hLive
          · simp [hEq] at hObj'; exact hWf.len_le_cap h' o' hObj' hL'
        · intro h' o' hObj' hL'; dsimp only at hObj'
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; exact hWf.len_bytes_no_wrap h' o hObj hLive
          · simp [hEq] at hObj'; exact hWf.len_bytes_no_wrap h' o' hObj' hL'
        · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; exact hWf.hdr_meta_ok h' o hObj hLive
          · simp [hEq] at hObj'; exact hWf.hdr_meta_ok h' o' hObj' hL'
        · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; exact hWf.hdr_len_ok h' o hObj hLive
          · simp [hEq] at hObj'; exact hWf.hdr_len_ok h' o' hObj' hL'
        · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; exact hWf.hdr_cap_ok h' o hObj hLive
          · simp [hEq] at hObj'; exact hWf.hdr_cap_ok h' o' hObj' hL'
        · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; exact hWf.hdr_data_ok h' o hObj hLive
          · simp [hEq] at hObj'; exact hWf.hdr_data_ok h' o' hObj' hL'
        · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; exact hWf.hdr_meta_not_buf h' o hObj hLive
          · simp [hEq] at hObj'; exact hWf.hdr_meta_not_buf h' o' hObj' hL'
        · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; exact hWf.hdr_len_not_buf h' o hObj hLive
          · simp [hEq] at hObj'; exact hWf.hdr_len_not_buf h' o' hObj' hL'
        · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; exact hWf.hdr_cap_not_buf h' o hObj hLive
          · simp [hEq] at hObj'; exact hWf.hdr_cap_not_buf h' o' hObj' hL'
        · intro h' o' hObj' hL'; dsimp only at hObj' ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; exact hWf.hdr_data_not_buf h' o hObj hLive
          · simp [hEq] at hObj'; exact hWf.hdr_data_not_buf h' o' hObj' hL'
        · intro h' o' hObj' hL' hF'; dsimp only at hObj'
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; exact hWf.flat_data_nonnull h' o hObj hLive hF'
          · simp [hEq] at hObj'; exact hWf.flat_data_nonnull h' o' hObj' hL' hF'
        · intro h' o' hObj' hL' hF'; dsimp only at hObj'
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; exact hWf.flat_buf_no_wrap h' o hObj hLive hF'
          · simp [hEq] at hObj'; exact hWf.flat_buf_no_wrap h' o' hObj' hL' hF'
        · intro h' o' hObj' hL' hF' i hi; dsimp only at hObj' ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; exact hWf.flat_elems_agree h' o hObj hLive hF' i hi
          · simp [hEq] at hObj'; exact hWf.flat_elems_agree h' o' hObj' hL' hF' i hi
        · intro h' o' hObj' hL' hF' i hi; dsimp only at hObj' ⊢
          by_cases hEq : h' = h
          · subst hEq; simp at hObj'; subst hObj'; exact hWf.flat_bufOwner_agree h' o hObj hLive hF' i hi
          · simp [hEq] at hObj'; exact hWf.flat_bufOwner_agree h' o' hObj' hL' hF' i hi

/-- Dropping an unrelated handle `hOther ≠ h` leaves `objs h`, `allocLive h`, `rawMem`,
    and `bufOwner` unchanged. -/
theorem evalRcDrop_other_preserves_obj (H : OwnedHeap) {h hOther : BitVec 64}
    (hNe : h ≠ hOther) :
    (evalRcDrop H hOther).objs h = H.objs h ∧
    (evalRcDrop H hOther).allocLive h = H.allocLive h ∧
    (evalRcDrop H hOther).rawMem = H.rawMem ∧
    (evalRcDrop H hOther).bufOwner = H.bufOwner := by
  unfold evalRcDrop
  cases hObj : H.objs hOther with
  | none => exact ⟨rfl, rfl, rfl, rfl⟩
  | some o =>
    by_cases hFr : o.freed = true
    · simp [hFr]
    · by_cases hRc1 : o.rc ≤ 1
      · simp [hFr, hRc1, hNe]
      · simp [hFr, hRc1, hNe]

/-! ============================================================================
    Part 3: Preheader `(data_ptr, len)` Hoisting Diamond & Zero-Alias Invariance
    ============================================================================ -/

/-- Access mode for a preheader-hoisted array slot. -/
inductive SlotMode where
  | readOnly        : SlotMode
  | readWriteUnique : SlotMode
  deriving DecidableEq, Repr

/-- Validity invariant connecting a preheader-hoisted `RawPtrCache` to the live heap `H`. -/
def CacheValid (H : OwnedHeap) (c : RawPtrCache) : Prop :=
  c.isFlat = true →
    ∃ o : ArrObj,
      H.objs c.ownerHandle = some o ∧
      o.freed = false ∧
      o.rc > 0 ∧
      H.allocLive c.ownerHandle = true ∧
      o.isFlat = true ∧
      o.dataPtr = c.dataPtr ∧
      o.len = c.len ∧
      (c.writableUnique = true → o.rc = 1)

/-- Null-safe preheader diamond hoisting `(dataPtr, len)` for handle `h`.
    If `h` is null, freed, non-flat, or `mode = .readWriteUnique` with `rc ≠ 1`,
    falls back with `isFlat := false`. -/
def evalPreheaderHoist (H : OwnedHeap) (h : BitVec 64) (mode : SlotMode) : RawPtrCache :=
  if h == NULL_PTR then
    { ownerHandle := h, dataPtr := NULL_PTR, len := 0#64, isFlat := false, writableUnique := false }
  else
    match H.objs h with
    | none =>
      { ownerHandle := h, dataPtr := NULL_PTR, len := 0#64, isFlat := false, writableUnique := false }
    | some o =>
      if o.freed || !o.isFlat then
        { ownerHandle := h, dataPtr := NULL_PTR, len := 0#64, isFlat := false, writableUnique := false }
      else
        match mode with
        | .readOnly =>
          { ownerHandle := h, dataPtr := o.dataPtr, len := o.len,
            isFlat := true, writableUnique := (o.rc == 1) }
        | .readWriteUnique =>
          if o.rc == 1 then
            { ownerHandle := h, dataPtr := o.dataPtr, len := o.len,
              isFlat := true, writableUnique := true }
          else
            { ownerHandle := h, dataPtr := NULL_PTR, len := 0#64,
              isFlat := false, writableUnique := false }

/-- The preheader hoisting diamond always produces a `CacheValid` result on a well-formed heap. -/
theorem preheaderHoist_valid_of_wf {H : OwnedHeap} (hWf : HeapWf H)
    (h : BitVec 64) (mode : SlotMode) :
    CacheValid H (evalPreheaderHoist H h mode) := by
  unfold evalPreheaderHoist CacheValid
  by_cases hNull : h == NULL_PTR
  · simp [hNull]
  · simp only [hNull, Bool.false_eq_true, ↓reduceIte]
    cases hObj : H.objs h with
    | none => simp
    | some o =>
      by_cases hBad : (o.freed || !o.isFlat) = true
      · simp [hBad]
      · have hLive : o.freed = false := by
          cases hF : o.freed <;> simp [hF] at hBad ⊢
        have hFlat : o.isFlat = true := by
          cases hFl : o.isFlat <;> simp [hLive, hFl] at hBad ⊢
        have hRcPos : o.rc > 0 := (hWf.live_iff_rc_pos h o hObj).mp hLive
        have hAllocLive : H.allocLive h = true := by
          rw [hWf.allocLive_eq h o hObj, hLive]; rfl
        simp only [hBad, Bool.false_eq_true, ↓reduceIte]
        cases mode with
        | readOnly =>
          intro _
          refine ⟨o, hObj, hLive, hRcPos, hAllocLive, hFlat, rfl, rfl, ?_⟩
          intro hW
          exact eq_of_beq hW
        | readWriteUnique =>
          by_cases hRc1 : o.rc == 1
          · simp only [hRc1, ↓reduceIte]
            intro _
            exact ⟨o, hObj, hLive, hRcPos, hAllocLive, hFlat, rfl, rfl, fun _ => eq_of_beq hRc1⟩
          · simp [hRc1]

/-- Null handle always falls back cleanly in the preheader diamond. -/
theorem preheaderHoist_null_fallback (H : OwnedHeap) (mode : SlotMode) :
    (evalPreheaderHoist H NULL_PTR mode).isFlat = false := by
  simp [evalPreheaderHoist]

/-- Legacy non-flat trie always falls back cleanly in the preheader diamond. -/
theorem preheaderHoist_trie_fallback (H : OwnedHeap) {h : BitVec 64} {o : ArrObj}
    (hObj : H.objs h = some o) (hNotFlat : o.isFlat = false) (mode : SlotMode) :
    (evalPreheaderHoist H h mode).isFlat = false := by
  unfold evalPreheaderHoist
  by_cases hNull : h == NULL_PTR
  · simp [hNull]
  · simp [hNull, hObj, hNotFlat]

/-- Shared (`rc ≠ 1`) array always falls back when hoisted in `readWriteUnique` mode. -/
theorem preheaderHoist_shared_write_fallback (H : OwnedHeap) {h : BitVec 64} {o : ArrObj}
    (hObj : H.objs h = some o) (hShared : o.rc ≠ 1) :
    (evalPreheaderHoist H h .readWriteUnique).isFlat = false := by
  unfold evalPreheaderHoist
  by_cases hNull : h == NULL_PTR
  · simp [hNull]
  · simp only [hNull, Bool.false_eq_true, ↓reduceIte, hObj]
    by_cases hBad : (o.freed || !o.isFlat) = true
    · simp [hBad]
    · simp [hBad, beq_false_of_ne hShared]

/-- Exact equivalence and zero-UAF of `evalRawPtrLoad` vs. `evalArrGet` under `CacheValid`
    and in-bounds index `idx.toNat < c.len.toNat`. -/
theorem evalRawPtrLoad_eq_evalArrGet {H : OwnedHeap} (hWf : HeapWf H)
    {c : RawPtrCache} (hVal : CacheValid H c) (hFlat : c.isFlat = true)
    {idx : BitVec 64} (hLt : idx.toNat < c.len.toNat) :
    evalRawPtrLoad H c idx = evalArrGet H c.ownerHandle idx ∧
    (evalRawPtrLoad H c idx).noUaf ∧
    (evalRawPtrLoad H c idx).isOk := by
  obtain ⟨o, hObj, hLive, _, hAllocLive, hOFlat, hDP, hLen, _⟩ := hVal hFlat
  have hNeNull : c.ownerHandle ≠ NULL_PTR := by
    intro heq; rw [heq, hWf.null_no_obj] at hObj; cases hObj
  have hLtO : idx.toNat < o.len.toNat := by rw [hLen]; exact hLt
  have hUlt : idx.ult o.len = true := (bv64_ult_iff idx o.len).mpr hLtO
  have hOwn := bufOwner_elem_eq hWf hObj hLive hOFlat hLtO
  have hRaw := rawMem_load_elem_eq hWf hObj hLive hOFlat hLtO
  rw [hDP] at hOwn hRaw
  have hLoad : evalRawPtrLoad H c idx = .ok (o.elems idx.toNat) H := by
    simp [evalRawPtrLoad, hOwn, hAllocLive, hRaw]
  have hGet : evalArrGet H c.ownerHandle idx = .ok (o.elems idx.toNat) H := by
    unfold evalArrGet
    simp [beq_false_of_ne hNeNull, hObj, hLive, hUlt]
  rw [hLoad, hGet]
  exact ⟨rfl, trivial, trivial⟩

/-- Exact equivalence and zero-UAF of `evalRawPtrStore` vs. `evalArrSetInPlace` under
    `CacheValid`, `writableUnique = true`, and in-bounds index `idx.toNat < c.len.toNat`. -/
theorem evalRawPtrStore_eq_evalArrSetInPlace {H : OwnedHeap} (hWf : HeapWf H)
    {c : RawPtrCache} (hVal : CacheValid H c) (hFlat : c.isFlat = true)
    (hWritable : c.writableUnique = true)
    {idx val : BitVec 64} (hLt : idx.toNat < c.len.toNat) :
    evalRawPtrStore H c idx val = evalArrSetInPlace H c.ownerHandle idx val ∧
    (evalRawPtrStore H c idx val).noUaf ∧
    (evalRawPtrStore H c idx val).isOk := by
  obtain ⟨o, hObj, hLive, _, hAllocLive, hOFlat, hDP, hLen, hUniq⟩ := hVal hFlat
  have hRc1 : o.rc = 1 := hUniq hWritable
  have hNeNull : c.ownerHandle ≠ NULL_PTR := by
    intro heq; rw [heq, hWf.null_no_obj] at hObj; cases hObj
  have hLtO : idx.toNat < o.len.toNat := by rw [hLen]; exact hLt
  have hUlt : idx.ult o.len = true := (bv64_ult_iff idx o.len).mpr hLtO
  have hOwn := bufOwner_elem_eq hWf hObj hLive hOFlat hLtO
  rw [hDP] at hOwn
  have hStore : evalRawPtrStore H c idx val = .ok () (updateFlatElemHeap H c.ownerHandle o idx val) := by
    simp [evalRawPtrStore, hOwn, hAllocLive, hObj, hLive]
  have hSet : evalArrSetInPlace H c.ownerHandle idx val = .ok () (updateFlatElemHeap H c.ownerHandle o idx val) := by
    unfold evalArrSetInPlace
    simp [beq_false_of_ne hNeNull, hObj, hLive, hOFlat, hUlt, hRc1]
  rw [hStore, hSet]
  exact ⟨rfl, trivial, trivial⟩

/-- Frame preservation: an in-place flat store to handle `hW` (with `H.objs hW = some oW`)
    preserves `CacheValid` for any cache `c` (same handle or disjoint handle). -/
theorem cacheValid_preserved_by_updateFlatElem {H : OwnedHeap}
    {hW : BitVec 64} {oW : ArrObj} (hObjW : H.objs hW = some oW)
    {idx val : BitVec 64} {c : RawPtrCache} (hVal : CacheValid H c) :
    CacheValid (updateFlatElemHeap H hW oW idx val) c := by
  intro hFlat
  obtain ⟨o, hObj, hLive, hRcPos, hAllocLive, hOFlat, hDP, hLen, hUniq⟩ := hVal hFlat
  simp only [updateFlatElemHeap]
  by_cases heq : c.ownerHandle == hW
  · have hEq : c.ownerHandle = hW := eq_of_beq heq
    subst hEq
    rw [hObjW] at hObj
    injection hObj with hSameO
    subst hSameO
    refine ⟨oW.setElem idx.toNat val, ?_, hLive, hRcPos, hAllocLive, hOFlat, hDP, hLen, hUniq⟩
    simp
  · refine ⟨o, ?_, hLive, hRcPos, hAllocLive, hOFlat, hDP, hLen, hUniq⟩
    simp [heq, hObj]

/-- Frame preservation: dropping an unrelated handle `hOther ≠ c.ownerHandle` preserves
    `CacheValid H c`. -/
theorem cacheValid_preserved_by_other_rcDrop {H : OwnedHeap}
    {c : RawPtrCache} {hOther : BitVec 64}
    (hNe : c.ownerHandle ≠ hOther) (hVal : CacheValid H c) :
    CacheValid (evalRcDrop H hOther) c := by
  intro hFlat
  obtain ⟨o, hObj, hLive, hRcPos, hAllocLive, hOFlat, hDP, hLen, hUniq⟩ := hVal hFlat
  have hPres := evalRcDrop_other_preserves_obj H hNe
  refine ⟨o, ?_, hLive, hRcPos, ?_, hOFlat, hDP, hLen, hUniq⟩
  · rw [hPres.1]; exact hObj
  · rw [hPres.2.1]; exact hAllocLive

/-- `evalRcDup` on any handle preserves `CacheValid` for read-only (`writableUnique = false`)
    caches, and for any cache whose owner is distinct from the dupped handle. -/
theorem cacheValid_preserved_by_rcDup_readOnly {H : OwnedHeap}
    {c : RawPtrCache} {hDup : BitVec 64}
    (hRo : c.writableUnique = false) (hVal : CacheValid H c) :
    CacheValid (evalRcDup H hDup) c := by
  intro hFlat
  obtain ⟨o, hObj, hLive, hRcPos, hAllocLive, hOFlat, hDP, hLen, _⟩ := hVal hFlat
  unfold evalRcDup
  cases hObjD : H.objs hDup with
  | none =>
    refine ⟨o, hObj, hLive, hRcPos, hAllocLive, hOFlat, hDP, hLen, ?_⟩
    intro hW; rw [hRo] at hW; cases hW
  | some oD =>
    by_cases hFr : oD.freed = true
    · simp only [hFr, ↓reduceIte]
      refine ⟨o, hObj, hLive, hRcPos, hAllocLive, hOFlat, hDP, hLen, ?_⟩
      intro hW; rw [hRo] at hW; cases hW
    · have hLiveD : oD.freed = false := Bool.eq_false_iff.mpr hFr
      simp only [hLiveD, Bool.false_eq_true, ↓reduceIte]
      by_cases hEq : c.ownerHandle = hDup
      · subst hEq
        rw [hObjD] at hObj; injection hObj with hSameO; subst hSameO
        refine ⟨{ oD with rc := oD.rc + 1 }, ?_, hLiveD, Nat.succ_pos oD.rc, hAllocLive, hOFlat, hDP, hLen, ?_⟩
        · simp [hLiveD]
        · intro hW; rw [hRo] at hW; cases hW
      · refine ⟨o, ?_, hLive, hRcPos, hAllocLive, hOFlat, hDP, hLen, ?_⟩
        · simp [hEq, hObj]
        · intro hW; rw [hRo] at hW; cases hW

/-! ============================================================================
    Part 4: Interior-Pointer Owner-Liveness Dominance & Zero-UAF Guarantees
    ============================================================================ -/

/-- CFG basic block identifier. -/
abbrev BlockId := Nat

/-- Structured CFG with designated entry block and successor relation. -/
structure LoopCfg where
  entry : BlockId
  succs : BlockId → List BlockId

/-- Valid execution path in `cfg` from `start` to `finish`. -/
inductive CfgPath (cfg : LoopCfg) : BlockId → BlockId → List BlockId → Prop where
  | refl (b : BlockId) : CfgPath cfg b b [b]
  | step {a b c : BlockId} {rest : List BlockId} :
      b ∈ cfg.succs a → CfgPath cfg b c rest → CfgPath cfg a c (a :: rest)

/-- Block `d` dominates block `b` in `cfg` iff every path from `cfg.entry` to `b`
    passes through `d`. -/
def Dom (cfg : LoopCfg) (d b : BlockId) : Prop :=
  ∀ p : List BlockId, CfgPath cfg cfg.entry b p → d ∈ p

/-- Every path starts with its source node. -/
theorem cfgPath_head_mem {cfg : LoopCfg} {a b : BlockId} {p : List BlockId}
    (hp : CfgPath cfg a b p) : a ∈ p := by
  cases hp with
  | refl => exact List.Mem.head _
  | step _ _ => exact List.Mem.head _

/-- Every path ends at its destination node, so `b ∈ p`. -/
theorem cfgPath_end_mem {cfg : LoopCfg} {a b : BlockId} {p : List BlockId}
    (hp : CfgPath cfg a b p) : b ∈ p := by
  induction hp with
  | refl => exact List.Mem.head _
  | step _ _ ih => exact List.Mem.tail _ ih

/-- Dominance is reflexive: every block dominates itself. -/
theorem dom_refl (cfg : LoopCfg) (b : BlockId) : Dom cfg b b := by
  intro p hp
  exact cfgPath_end_mem hp

/-- Entry block dominates every reachable block. -/
theorem dom_entry_all (cfg : LoopCfg) (b : BlockId) : Dom cfg cfg.entry b := by
  intro p hp
  exact cfgPath_head_mem hp

/-- Splitting a path at an intermediate member `m ∈ p` yields a prefix path from `a` to `m`. -/
theorem cfgPath_prefix {cfg : LoopCfg} {a b m : BlockId} {p : List BlockId}
    (hp : CfgPath cfg a b p) (hm : m ∈ p) :
    ∃ p₁ : List BlockId, CfgPath cfg a m p₁ ∧ ∀ x, x ∈ p₁ → x ∈ p := by
  induction hp with
  | refl =>
    cases hm with
    | head => exact ⟨[_], CfgPath.refl _, fun _ hx => hx⟩
    | tail _ h => cases h
  | step hEdge hRest ih =>
    cases hm with
    | head =>
      refine ⟨[_], CfgPath.refl _, fun x hx => ?_⟩
      cases hx with
      | head => exact List.Mem.head _
      | tail _ h => cases h
    | tail _ hInRest =>
      obtain ⟨p₁, hp₁, hSub⟩ := ih hInRest
      refine ⟨_ :: p₁, CfgPath.step hEdge hp₁, fun x hx => ?_⟩
      cases hx with
      | head => exact List.Mem.head _
      | tail _ hInP1 => exact List.Mem.tail _ (hSub x hInP1)

/-- Dominance is transitive: if `a` dominates `b` and `b` dominates `c`, then `a` dominates `c`. -/
theorem dom_trans {cfg : LoopCfg} {a b c : BlockId}
    (hab : Dom cfg a b) (hbc : Dom cfg b c) : Dom cfg a c := by
  intro p hpc
  have hbInP : b ∈ p := hbc p hpc
  obtain ⟨p₁, hp₁, hSub⟩ := cfgPath_prefix hpc hbInP
  exact hSub a (hab p₁ hp₁)

/-- Owner-liveness dominance predicate on CFG blocks:
    - `preheader` dominates the interior-pointer `useBlock`, and
    - No path from `preheader` to `useBlock` visits any block in `dropBlocks`
      (every drop of the owner handle is strictly post-loop / unreachable from `useBlock`
      along paths starting at `preheader`). -/
structure OwnerLivenessDominated (cfg : LoopCfg) (preheader useBlock : BlockId)
    (dropBlocks : List BlockId) : Prop where
  preheader_dom_use : Dom cfg preheader useBlock
  no_drop_between : ∀ p, CfgPath cfg preheader useBlock p →
    ∀ d, d ∈ dropBlocks → d ∉ p

/-- Trace-level heap actions modeling interior-pointer execution between preheader
    and loop body uses. -/
inductive TraceAction where
  | storeUnique (h : BitVec 64) (idx val : BitVec 64) : TraceAction
  | rcDup       (h : BitVec 64) : TraceAction
  | rcDrop      (h : BitVec 64) : TraceAction

/-- Executes a single `TraceAction` on an `OwnedHeap`. -/
def execTraceAction (H : OwnedHeap) : TraceAction → OwnedHeap
  | .storeUnique h idx val =>
    match H.objs h with
    | none => H
    | some o =>
      if !o.freed && o.isFlat && idx.ult o.len && (o.rc == 1) then
        updateFlatElemHeap H h o idx val
      else H
  | .rcDup h  => evalRcDup H h
  | .rcDrop h => evalRcDrop H h

/-- Executes a finite trace of `TraceAction`s left-to-right. -/
def execTrace (H : OwnedHeap) : List TraceAction → OwnedHeap
  | [] => H
  | a :: rest => execTrace (execTraceAction H a) rest

/-- Every `TraceAction` preserves `HeapWf`. -/
theorem execTraceAction_preserves_wf {H : OwnedHeap} (hWf : HeapWf H) (a : TraceAction) :
    HeapWf (execTraceAction H a) := by
  cases a with
  | storeUnique h idx val =>
    simp only [execTraceAction]
    cases hObj : H.objs h with
    | none => exact hWf
    | some o =>
      by_cases hCond : (!o.freed && o.isFlat && idx.ult o.len && (o.rc == 1)) = true
      · simp only [hCond, ↓reduceIte]
        have hLive : o.freed = false := by
          cases hf : o.freed <;> simp [hf] at hCond ⊢
        have hFlat : o.isFlat = true := by
          cases hfl : o.isFlat <;> simp [hLive, hfl] at hCond ⊢
        have hUlt : idx.ult o.len = true := by
          cases hu : idx.ult o.len <;> simp [hLive, hFlat, hu] at hCond ⊢
        have hLt : idx.toNat < o.len.toNat := (bv64_ult_iff idx o.len).mp hUlt
        exact updateFlatElemHeap_preserves_wf hWf hObj hLive hFlat hLt
      · simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        exact hWf
  | rcDup h => exact evalRcDup_preserves_wf hWf h
  | rcDrop h => exact evalRcDrop_preserves_wf hWf h

/-- Executing any `TraceAction` list preserves `HeapWf`. -/
theorem execTrace_preserves_wf {H : OwnedHeap} (hWf : HeapWf H) (tr : List TraceAction) :
    HeapWf (execTrace H tr) := by
  induction tr generalizing H with
  | nil => exact hWf
  | cons a rest ih => exact ih (execTraceAction_preserves_wf hWf a)

/-- Side condition that a trace never drops the owner handle `ownerH` (and if `requireUnique`,
    never dups `ownerH` either). -/
def TracePreservesOwner (ownerH : BitVec 64) (requireUnique : Bool) : List TraceAction → Prop
  | [] => True
  | a :: rest =>
    (match a with
     | .rcDrop h => h ≠ ownerH
     | .rcDup h  => requireUnique = true → h ≠ ownerH
     | .storeUnique _ _ _ => True) ∧
    TracePreservesOwner ownerH requireUnique rest

/-- A single owner-preserving `TraceAction` preserves `CacheValid H c`. -/
theorem execTraceAction_preserves_cacheValid {H : OwnedHeap}
    {c : RawPtrCache} (hVal : CacheValid H c) (a : TraceAction)
    (hOk : match a with
           | .rcDrop h => h ≠ c.ownerHandle
           | .rcDup h  => c.writableUnique = true → h ≠ c.ownerHandle
           | .storeUnique _ _ _ => True) :
    CacheValid (execTraceAction H a) c := by
  cases a with
  | storeUnique h idx val =>
    simp only [execTraceAction]
    cases hObj : H.objs h with
    | none => exact hVal
    | some o =>
      by_cases hCond : (!o.freed && o.isFlat && idx.ult o.len && (o.rc == 1)) = true
      · simp only [hCond, ↓reduceIte]
        exact cacheValid_preserved_by_updateFlatElem hObj hVal
      · simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        exact hVal
  | rcDup h =>
    by_cases hW : c.writableUnique = true
    · have hNe : h ≠ c.ownerHandle := hOk hW
      intro hFlat
      obtain ⟨o, hObj, hLive, hRcPos, hAllocLive, hOFlat, hDP, hLen, hUniq⟩ := hVal hFlat
      simp only [execTraceAction, evalRcDup]
      cases hObjD : H.objs h with
      | none => exact ⟨o, hObj, hLive, hRcPos, hAllocLive, hOFlat, hDP, hLen, hUniq⟩
      | some oD =>
        by_cases hFr : oD.freed = true
        · simp only [hFr, ↓reduceIte]
          exact ⟨o, hObj, hLive, hRcPos, hAllocLive, hOFlat, hDP, hLen, hUniq⟩
        · have hLiveD : oD.freed = false := Bool.eq_false_iff.mpr hFr
          simp only [hLiveD, Bool.false_eq_true, ↓reduceIte]
          refine ⟨o, ?_, hLive, hRcPos, hAllocLive, hOFlat, hDP, hLen, hUniq⟩
          simp [hNe.symm, hObj]
    · have hRo : c.writableUnique = false := Bool.eq_false_iff.mpr hW
      exact cacheValid_preserved_by_rcDup_readOnly hRo hVal
  | rcDrop h =>
    exact cacheValid_preserved_by_other_rcDrop hOk.symm hVal

/-- Along any owner-preserving trace from preheader to interior-pointer use, `CacheValid`
    (and hence `o.freed = false ∧ o.rc > 0 ∧ allocLive ownerHandle = true`) is preserved. -/
theorem owner_live_along_trace_no_drop {H : OwnedHeap}
    {c : RawPtrCache} (hVal : CacheValid H c)
    (tr : List TraceAction) (hPres : TracePreservesOwner c.ownerHandle c.writableUnique tr) :
    CacheValid (execTrace H tr) c := by
  induction tr generalizing H with
  | nil => exact hVal
  | cons a rest ih =>
    obtain ⟨hA, hRest⟩ := hPres
    exact ih (execTraceAction_preserves_cacheValid hVal a hA) hRest

/-- **Zero-UAF Load Theorem under Owner-Liveness Dominance**:
    If `c` was hoisted in the preheader on well-formed `H`, and every step along the trace
    from preheader to the interior-pointer load preserves the owner handle (no intervening
    drop of `c.ownerHandle`), then `evalRawPtrLoad` NEVER traps with `.uaf` and equals
    `evalArrGet` exactly for every in-bounds index `idx < c.len`. -/
theorem owner_liveness_dominance_zero_uaf_load {H : OwnedHeap} (hWf : HeapWf H)
    {c : RawPtrCache} (hVal : CacheValid H c) (hFlat : c.isFlat = true)
    (tr : List TraceAction) (hPres : TracePreservesOwner c.ownerHandle c.writableUnique tr)
    {idx : BitVec 64} (hLt : idx.toNat < c.len.toNat) :
    let H' := execTrace H tr
    evalRawPtrLoad H' c idx = evalArrGet H' c.ownerHandle idx ∧
    (evalRawPtrLoad H' c idx).noUaf ∧
    (evalRawPtrLoad H' c idx).isOk := by
  have hWf' := execTrace_preserves_wf hWf tr
  have hVal' := owner_live_along_trace_no_drop hVal tr hPres
  exact evalRawPtrLoad_eq_evalArrGet hWf' hVal' hFlat hLt

/-- **Zero-UAF Store Theorem under Owner-Liveness Dominance**:
    If `c` was hoisted in `readWriteUnique` mode (`writableUnique = true`) on well-formed `H`,
    and the trace preserves `c.ownerHandle` (no drop and no dup), then `evalRawPtrStore`
    NEVER traps with `.uaf` and equals `evalArrSetInPlace` exactly for every in-bounds index. -/
theorem owner_liveness_dominance_zero_uaf_store {H : OwnedHeap} (hWf : HeapWf H)
    {c : RawPtrCache} (hVal : CacheValid H c) (hFlat : c.isFlat = true)
    (hWritable : c.writableUnique = true)
    (tr : List TraceAction) (hPres : TracePreservesOwner c.ownerHandle true tr)
    {idx val : BitVec 64} (hLt : idx.toNat < c.len.toNat) :
    let H' := execTrace H tr
    evalRawPtrStore H' c idx val = evalArrSetInPlace H' c.ownerHandle idx val ∧
    (evalRawPtrStore H' c idx val).noUaf ∧
    (evalRawPtrStore H' c idx val).isOk := by
  have hWf' := execTrace_preserves_wf hWf tr
  have hPres' : TracePreservesOwner c.ownerHandle c.writableUnique tr := by
    rw [hWritable]; exact hPres
  have hVal' := owner_live_along_trace_no_drop hVal tr hPres'
  exact evalRawPtrStore_eq_evalArrSetInPlace hWf' hVal' hFlat hWritable hLt

/-- **Post-Loop Drop Safety**:
    Dropping `c.ownerHandle` strictly AFTER the loop finishes (after all interior-pointer
    uses have completed) preserves `HeapWf` and cleanly frees the unique handle (`rc = 1 → 0`,
    `allocLive = false`). -/
theorem post_loop_drop_safe_after_interior_uses {H : OwnedHeap} (hWf : HeapWf H)
    {c : RawPtrCache} (hVal : CacheValid H c) (hFlat : c.isFlat = true)
    (hUniq : c.writableUnique = true) :
    let HAfter := evalRcDrop H c.ownerHandle
    HeapWf HAfter ∧ HAfter.allocLive c.ownerHandle = false := by
  refine ⟨evalRcDrop_preserves_wf hWf c.ownerHandle, ?_⟩
  obtain ⟨o, hObj, hLive, _, _, _, _, _, hRc1Fn⟩ := hVal hFlat
  have hRc1 : o.rc = 1 := hRc1Fn hUniq
  unfold evalRcDrop
  simp [hObj, hLive, hRc1]

/-! ============================================================================
    Part 5: Affine Bounds-Check Elimination (1D Unit, Strided, Window, 2D, Signed)
    ============================================================================ -/

/-- 1D strided affine preheader guard:
    either `trip = 0`, or the maximum accessed index `base + (trip - 1) * stride`
    fits strictly below `len` without 64-bit unsigned wraparound. -/
def Affine1DPreheaderGuard (base stride trip len : BitVec 64) : Prop :=
  trip.toNat = 0 ∨
    (base.toNat + (trip.toNat - 1) * stride.toNat < len.toNat ∧
     len.toNat < WORD64_MOD)

/-- 1D strided affine index expression `base + k * stride` in 64-bit unsigned arithmetic. -/
def affine1DIdx (base stride : BitVec 64) (k : Nat) : BitVec 64 :=
  base + BitVec.ofNat 64 (k * stride.toNat)

/-- Under `Affine1DPreheaderGuard`, every iteration `k < trip.toNat` computes an index
    strictly below `len.toNat` with zero 64-bit wraparound. -/
theorem affine1d_in_bounds {base stride trip len : BitVec 64}
    (hGuard : Affine1DPreheaderGuard base stride trip len)
    {k : Nat} (hk : k < trip.toNat) :
    (affine1DIdx base stride k).toNat = base.toNat + k * stride.toNat ∧
    (affine1DIdx base stride k).toNat < len.toNat := by
  rcases hGuard with hZero | ⟨hMax, hLenMod⟩
  · omega
  · have hkLe : k ≤ trip.toNat - 1 := by omega
    have hMulLe : k * stride.toNat ≤ (trip.toNat - 1) * stride.toNat :=
      Nat.mul_le_mul_right stride.toNat hkLe
    have hSumLtLen : base.toNat + k * stride.toNat < len.toNat := by omega
    have hSumMod : base.toNat + k * stride.toNat < WORD64_MOD := by omega
    have hMulMod : k * stride.toNat < WORD64_MOD := by omega
    have hEq : (affine1DIdx base stride k).toNat = base.toNat + k * stride.toNat := by
      unfold affine1DIdx WORD64_MOD at *
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMulMod, Nat.mod_eq_of_lt hSumMod]
    exact ⟨hEq, by rw [hEq]; exact hSumLtLen⟩

/-- Unit-stride specialization (`stride = 1`): `base + trip ≤ len` suffices for all `k < trip`. -/
theorem affine1d_unit_in_bounds {base trip len : BitVec 64}
    (hLe : base.toNat + trip.toNat ≤ len.toNat)
    {k : Nat} (hk : k < trip.toNat) :
    (affine1DIdx base 1#64 k).toNat = base.toNat + k ∧
    (affine1DIdx base 1#64 k).toNat < len.toNat := by
  have hGuard : Affine1DPreheaderGuard base 1#64 trip len := by
    by_cases hZ : trip.toNat = 0
    · exact Or.inl hZ
    · right
      refine ⟨?_, len.isLt⟩
      simp only [BitVec.toNat_ofNat]
      omega
  have hRes := affine1d_in_bounds hGuard hk
  simpa using hRes

/-- 1D stencil/window affine guard covering `base + k * stride + off` for all `off ≤ maxOff`. -/
def Affine1DWindowGuard (base stride trip maxOff len : BitVec 64) : Prop :=
  trip.toNat = 0 ∨
    base.toNat + (trip.toNat - 1) * stride.toNat + maxOff.toNat < len.toNat

/-- Under `Affine1DWindowGuard`, any stencil access `base + k * stride + off` (`off ≤ maxOff`)
    is strictly in bounds `< len` with zero 64-bit wraparound. -/
theorem affine1d_window_in_bounds {base stride trip maxOff len : BitVec 64}
    (hGuard : Affine1DWindowGuard base stride trip maxOff len)
    {k : Nat} (hk : k < trip.toNat) {off : Nat} (hOff : off ≤ maxOff.toNat) :
    (base + BitVec.ofNat 64 (k * stride.toNat + off)).toNat = base.toNat + k * stride.toNat + off ∧
    (base + BitVec.ofNat 64 (k * stride.toNat + off)).toNat < len.toNat := by
  rcases hGuard with hZero | hMax
  · omega
  · have hkLe : k ≤ trip.toNat - 1 := by omega
    have hMulLe : k * stride.toNat ≤ (trip.toNat - 1) * stride.toNat :=
      Nat.mul_le_mul_right stride.toNat hkLe
    have hSumLtLen : base.toNat + k * stride.toNat + off < len.toNat := by omega
    have hLenMod : len.toNat < 2 ^ 64 := len.isLt
    have hSumMod : base.toNat + (k * stride.toNat + off) < 2 ^ 64 := by omega
    have hOffMod : k * stride.toNat + off < 2 ^ 64 := by omega
    have hEq : (base + BitVec.ofNat 64 (k * stride.toNat + off)).toNat =
        base.toNat + k * stride.toNat + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOffMod,
          Nat.mod_eq_of_lt hSumMod]
      omega
    exact ⟨hEq, by rw [hEq]; exact hSumLtLen⟩

/-- 2D row-major affine preheader guard for nested loops `0 ≤ r < rows`, `0 ≤ c < cols`. -/
def Affine2DPreheaderGuard (base rowStride colStride rows cols len : BitVec 64) : Prop :=
  (rows.toNat = 0 ∨ cols.toNat = 0) ∨
    base.toNat + (rows.toNat - 1) * rowStride.toNat + (cols.toNat - 1) * colStride.toNat < len.toNat

/-- 2D affine index expression `base + r * rowStride + c * colStride`. -/
def affine2DIdx (base rowStride colStride : BitVec 64) (r c : Nat) : BitVec 64 :=
  base + BitVec.ofNat 64 (r * rowStride.toNat + c * colStride.toNat)

/-- Under `Affine2DPreheaderGuard`, every 2D pair `(r, c)` with `r < rows` and `c < cols`
    yields an in-bounds index strictly below `len` with zero 64-bit wraparound. -/
theorem affine2d_in_bounds {base rowStride colStride rows cols len : BitVec 64}
    (hGuard : Affine2DPreheaderGuard base rowStride colStride rows cols len)
    {r c : Nat} (hr : r < rows.toNat) (hc : c < cols.toNat) :
    (affine2DIdx base rowStride colStride r c).toNat =
      base.toNat + r * rowStride.toNat + c * colStride.toNat ∧
    (affine2DIdx base rowStride colStride r c).toNat < len.toNat := by
  rcases hGuard with (hR0 | hC0) | hMax
  · omega
  · omega
  · have hrLe : r ≤ rows.toNat - 1 := by omega
    have hcLe : c ≤ cols.toNat - 1 := by omega
    have hRMul : r * rowStride.toNat ≤ (rows.toNat - 1) * rowStride.toNat :=
      Nat.mul_le_mul_right rowStride.toNat hrLe
    have hCMul : c * colStride.toNat ≤ (cols.toNat - 1) * colStride.toNat :=
      Nat.mul_le_mul_right colStride.toNat hcLe
    have hSumLtLen : base.toNat + r * rowStride.toNat + c * colStride.toNat < len.toNat := by omega
    have hLenMod : len.toNat < 2 ^ 64 := len.isLt
    have hOffMod : r * rowStride.toNat + c * colStride.toNat < 2 ^ 64 := by omega
    have hSumMod : base.toNat + (r * rowStride.toNat + c * colStride.toNat) < 2 ^ 64 := by omega
    have hEq : (affine2DIdx base rowStride colStride r c).toNat =
        base.toNat + r * rowStride.toNat + c * colStride.toNat := by
      unfold affine2DIdx
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOffMod,
          Nat.mod_eq_of_lt hSumMod]
      omega
    exact ⟨hEq, by rw [hEq]; exact hSumLtLen⟩

/-- Computable machine-level preheader check for 1D affine BCE (uses overflow-safe
    `Nat` / widening product check matching 128-bit `mul` / overflow-flag preheader codegen). -/
def checkAffine1DMachine (base stride trip len : BitVec 64) : Bool :=
  if trip == 0#64 then
    true
  else
    let span := (trip.toNat - 1) * stride.toNat
    decide (base.toNat + span < len.toNat)

/-- Soundness of the computable machine preheader check: `checkAffine1DMachine = true`
    implies `Affine1DPreheaderGuard`. -/
theorem machine_guard_1d_sound {base stride trip len : BitVec 64}
    (hChk : checkAffine1DMachine base stride trip len = true) :
    Affine1DPreheaderGuard base stride trip len := by
  unfold checkAffine1DMachine at hChk
  by_cases hZ : trip == 0#64
  · have hEq : trip = 0#64 := eq_of_beq hZ
    subst hEq
    exact Or.inl rfl
  · simp only [hZ, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hChk
    exact Or.inr ⟨hChk, len.isLt⟩

/-- Signed 64-bit comparison `<s` combined with non-negativity (`0 ≤s idx`) implies
    unsigned `<u` (`idx.toNat < len.toNat`). -/
theorem signed_nonneg_implies_unsigned_lt {idx len : BitVec 64}
    (hIdxNonNeg : idx.toNat < WORD64_HALF)
    (hLenNonNeg : len.toNat < WORD64_HALF)
    (hSlt : idx.slt len = true) :
    idx.toNat < len.toNat := by
  have h1 : idx.toInt = (idx.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    unfold WORD64_HALF at hIdxNonNeg
    have : 2 * idx.toNat < 2 ^ 64 := by omega
    simp [this]
  have h2 : len.toInt = (len.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    unfold WORD64_HALF at hLenNonNeg
    have : 2 * len.toNat < 2 ^ 64 := by omega
    simp [this]
  have hInt : idx.toInt < len.toInt := by
    simpa [BitVec.slt] using hSlt
  rw [h1, h2] at hInt
  omega

/-! ============================================================================
    Part 6: Loop SSA IR, Exact Load/Store Simulation & End-to-End Soundness
    ============================================================================ -/

/-- SSA virtual register index. -/
abbrev Reg := Nat

/-- Hoisted array slot index. -/
abbrev Slot := Nat

/-- Register file mapping virtual registers to 64-bit words. -/
abbrev RegFile := Reg → BitVec 64

/-- Updates register `r` to value `v`. -/
def RegFile.set (rf : RegFile) (r : Reg) (v : BitVec 64) : RegFile :=
  fun k => if k == r then v else rf k

/-- Affine index expressions supported inside a loop body. -/
inductive IdxExpr where
  | affine1D (base stride : BitVec 64) : IdxExpr
  | affine1DOff (base stride : BitVec 64) (off : Nat) : IdxExpr
  | affine2D (base rowStride colStride : BitVec 64) : IdxExpr
  deriving DecidableEq, Repr

/-- Evaluates an `IdxExpr` at loop induction coordinates `(k, c)`. -/
def evalIdxExpr (k c : Nat) : IdxExpr → BitVec 64
  | .affine1D base stride => affine1DIdx base stride k
  | .affine1DOff base stride off => base + BitVec.ofNat 64 (k * stride.toNat + off)
  | .affine2D base rowStride colStride => affine2DIdx base rowStride colStride k c

/-- Loop-body SSA IR statements covering flat-array loads, unique in-place stores,
    pure ALU ops, and unrelated `rcDrop`s. -/
inductive LoopStmt where
  | loadArr   (dst : Reg) (slot : Slot) (idx : IdxExpr) : LoopStmt
  | storeArr  (slot : Slot) (idx : IdxExpr) (valReg : Reg) : LoopStmt
  | aluAdd    (dst r1 r2 : Reg) : LoopStmt
  | aluMul    (dst r1 r2 : Reg) : LoopStmt
  | loadConst (dst : Reg) (v : BitVec 64) : LoopStmt
  | dropOther (h : BitVec 64) : LoopStmt
  deriving DecidableEq, Repr

/-- Specification of a single preheader-hoisted array slot. -/
structure SlotSpec where
  handle : BitVec 64
  mode   : SlotMode
  deriving DecidableEq, Repr

/-- Loop-level execution state pairing registers and heap. -/
structure LoopState where
  rf   : RegFile
  heap : OwnedHeap

/-- Outcome of executing a statement, body, or loop. -/
inductive ExecOutcome where
  | ok        (st : LoopState) : ExecOutcome
  | oob       : ExecOutcome
  | uaf       : ExecOutcome
  | nullDeref : ExecOutcome
  | notFlat   : ExecOutcome

def ExecOutcome.noUaf : ExecOutcome → Prop
  | .uaf => False
  | _    => True

def ExecOutcome.isOk : ExecOutcome → Prop
  | .ok _ => True
  | _     => False

/-- Reference (unoptimized) single-statement execution using checked `evalArrGet` and
    `evalArrSetInPlace` through the slot's handle. -/
def execStmtOrig (slots : Slot → SlotSpec) (k c : Nat) (st : LoopState) :
    LoopStmt → ExecOutcome
  | .loadArr dst s idx =>
    match evalArrGet st.heap (slots s).handle (evalIdxExpr k c idx) with
    | .ok v H'   => .ok { rf := st.rf.set dst v, heap := H' }
    | .oob       => .oob
    | .uaf       => .uaf
    | .nullDeref => .nullDeref
    | .notFlat   => .notFlat
  | .storeArr s idx valReg =>
    match evalArrSetInPlace st.heap (slots s).handle (evalIdxExpr k c idx) (st.rf valReg) with
    | .ok _ H'   => .ok { st with heap := H' }
    | .oob       => .oob
    | .uaf       => .uaf
    | .nullDeref => .nullDeref
    | .notFlat   => .notFlat
  | .aluAdd dst r1 r2 => .ok { st with rf := st.rf.set dst (st.rf r1 + st.rf r2) }
  | .aluMul dst r1 r2 => .ok { st with rf := st.rf.set dst (st.rf r1 * st.rf r2) }
  | .loadConst dst v  => .ok { st with rf := st.rf.set dst v }
  | .dropOther h      => .ok { st with heap := evalRcDrop st.heap h }

/-- Optimized single-statement execution using preheader-hoisted `RawPtrCache`s
    (`evalRawPtrLoad` and `evalRawPtrStore`, zero bounds check, zero handle indirection). -/
def execStmtOpt (caches : Slot → RawPtrCache) (k c : Nat) (st : LoopState) :
    LoopStmt → ExecOutcome
  | .loadArr dst s idx =>
    match evalRawPtrLoad st.heap (caches s) (evalIdxExpr k c idx) with
    | .ok v H'   => .ok { rf := st.rf.set dst v, heap := H' }
    | .oob       => .oob
    | .uaf       => .uaf
    | .nullDeref => .nullDeref
    | .notFlat   => .notFlat
  | .storeArr s idx valReg =>
    match evalRawPtrStore st.heap (caches s) (evalIdxExpr k c idx) (st.rf valReg) with
    | .ok _ H'   => .ok { st with heap := H' }
    | .oob       => .oob
    | .uaf       => .uaf
    | .nullDeref => .nullDeref
    | .notFlat   => .notFlat
  | .aluAdd dst r1 r2 => .ok { st with rf := st.rf.set dst (st.rf r1 + st.rf r2) }
  | .aluMul dst r1 r2 => .ok { st with rf := st.rf.set dst (st.rf r1 * st.rf r2) }
  | .loadConst dst v  => .ok { st with rf := st.rf.set dst v }
  | .dropOther h      => .ok { st with heap := evalRcDrop st.heap h }

/-- Executes a list of statements (one loop body) under reference semantics. -/
def execBodyOrig (slots : Slot → SlotSpec) (k c : Nat) (st : LoopState) :
    List LoopStmt → ExecOutcome
  | [] => .ok st
  | stmt :: rest =>
    match execStmtOrig slots k c st stmt with
    | .ok st' => execBodyOrig slots k c st' rest
    | err     => err

/-- Executes a list of statements (one loop body) under hoisted raw-pointer semantics. -/
def execBodyOpt (caches : Slot → RawPtrCache) (k c : Nat) (st : LoopState) :
    List LoopStmt → ExecOutcome
  | [] => .ok st
  | stmt :: rest =>
    match execStmtOpt caches k c st stmt with
    | .ok st' => execBodyOpt caches k c st' rest
    | err     => err

/-- Executes `n` iterations `k = start, start+1, ..., start+n-1` under reference semantics. -/
def execLoopOrig (slots : Slot → SlotSpec) (body : List LoopStmt)
    (start : Nat) : Nat → LoopState → ExecOutcome
  | 0, st => .ok st
  | n + 1, st =>
    match execBodyOrig slots start 0 st body with
    | .ok st' => execLoopOrig slots body (start + 1) n st'
    | err     => err

/-- Executes `n` iterations `k = start, start+1, ..., start+n-1` under hoisted raw-pointer semantics. -/
def execLoopOpt (caches : Slot → RawPtrCache) (body : List LoopStmt)
    (start : Nat) : Nat → LoopState → ExecOutcome
  | 0, st => .ok st
  | n + 1, st =>
    match execBodyOpt caches start 0 st body with
    | .ok st' => execLoopOpt caches body (start + 1) n st'
    | err     => err

/-- Inner loop execution over `cols` columns for fixed row `r` (reference). -/
def execInnerOrig (slots : Slot → SlotSpec) (body : List LoopStmt)
    (r cStart : Nat) : Nat → LoopState → ExecOutcome
  | 0, st => .ok st
  | n + 1, st =>
    match execBodyOrig slots r cStart st body with
    | .ok st' => execInnerOrig slots body r (cStart + 1) n st'
    | err     => err

/-- Inner loop execution over `cols` columns for fixed row `r` (optimized). -/
def execInnerOpt (caches : Slot → RawPtrCache) (body : List LoopStmt)
    (r cStart : Nat) : Nat → LoopState → ExecOutcome
  | 0, st => .ok st
  | n + 1, st =>
    match execBodyOpt caches r cStart st body with
    | .ok st' => execInnerOpt caches body r (cStart + 1) n st'
    | err     => err

/-- 2D nested loop execution over `rows × cols` (reference). -/
def execNestedLoopOrig (slots : Slot → SlotSpec) (body : List LoopStmt)
    (rStart cols : Nat) : Nat → LoopState → ExecOutcome
  | 0, st => .ok st
  | rows + 1, st =>
    match execInnerOrig slots body rStart 0 cols st with
    | .ok st' => execNestedLoopOrig slots body (rStart + 1) cols rows st'
    | err     => err

/-- 2D nested loop execution over `rows × cols` (optimized). -/
def execNestedLoopOpt (caches : Slot → RawPtrCache) (body : List LoopStmt)
    (rStart cols : Nat) : Nat → LoopState → ExecOutcome
  | 0, st => .ok st
  | rows + 1, st =>
    match execInnerOpt caches body rStart 0 cols st with
    | .ok st' => execNestedLoopOpt caches body (rStart + 1) cols rows st'
    | err     => err

/-- Statement-level side conditions linking a `LoopStmt` to the preheader caches and
    current loop coordinates `(k, c)`. -/
def StmtSafe (slots : Slot → SlotSpec) (caches : Slot → RawPtrCache)
    (k c : Nat) : LoopStmt → Prop
  | .loadArr _ s idx =>
    (caches s).ownerHandle = (slots s).handle ∧
    (caches s).isFlat = true ∧
    (evalIdxExpr k c idx).toNat < (caches s).len.toNat
  | .storeArr s idx _ =>
    (caches s).ownerHandle = (slots s).handle ∧
    (caches s).isFlat = true ∧
    (caches s).writableUnique = true ∧
    (evalIdxExpr k c idx).toNat < (caches s).len.toNat
  | .dropOther h =>
    ∀ s : Slot, h ≠ (caches s).ownerHandle
  | _ => True

/-- Body-level side condition: every statement in `body` satisfies `StmtSafe`. -/
def BodySafe (slots : Slot → SlotSpec) (caches : Slot → RawPtrCache)
    (k c : Nat) (body : List LoopStmt) : Prop :=
  ∀ stmt, stmt ∈ body → StmtSafe slots caches k c stmt

/-- **Single-Statement Exact Simulation & Zero-UAF Theorem**:
    Under `HeapWf`, universal `CacheValid`, and `StmtSafe`, `execStmtOpt` and `execStmtOrig`
    both succeed cleanly (zero UAF, zero OOB), return the exact same `LoopState`, and
    preserve both `HeapWf` and universal `CacheValid`. -/
theorem execStmt_sim_exact_zero_uaf
    {slots : Slot → SlotSpec} {caches : Slot → RawPtrCache}
    {k c : Nat} {st : LoopState} {stmt : LoopStmt}
    (hWf : HeapWf st.heap)
    (hAllVal : ∀ s, CacheValid st.heap (caches s))
    (hSafe : StmtSafe slots caches k c stmt) :
    ∃ st' : LoopState,
      execStmtOpt caches k c st stmt = .ok st' ∧
      execStmtOrig slots k c st stmt = .ok st' ∧
      HeapWf st'.heap ∧
      (∀ s, CacheValid st'.heap (caches s)) := by
  cases stmt with
  | loadArr dst s idx =>
    obtain ⟨hOwnEq, hFlat, hLt⟩ := hSafe
    have hEq := evalRawPtrLoad_eq_evalArrGet hWf (hAllVal s) hFlat hLt
    obtain ⟨o, hObj, hLive, _, hAllocLive, hOFlat, hDP, hLen, _⟩ := (hAllVal s) hFlat
    have hLtO : (evalIdxExpr k c idx).toNat < o.len.toNat := by rw [hLen]; exact hLt
    have hOwn := bufOwner_elem_eq hWf hObj hLive hOFlat hLtO
    have hRaw := rawMem_load_elem_eq hWf hObj hLive hOFlat hLtO
    rw [hDP] at hOwn hRaw
    have hLoadVal : evalRawPtrLoad st.heap (caches s) (evalIdxExpr k c idx) =
        .ok (o.elems (evalIdxExpr k c idx).toNat) st.heap := by
      simp [evalRawPtrLoad, hOwn, hAllocLive, hRaw]
    have hGetVal : evalArrGet st.heap (slots s).handle (evalIdxExpr k c idx) =
        .ok (o.elems (evalIdxExpr k c idx).toNat) st.heap := by
      rw [← hOwnEq, ← hEq.1, hLoadVal]
    refine ⟨{ rf := st.rf.set dst (o.elems (evalIdxExpr k c idx).toNat), heap := st.heap },
      ?_, ?_, hWf, hAllVal⟩
    · simp [execStmtOpt, hLoadVal]
    · simp [execStmtOrig, hGetVal]
  | storeArr s idx valReg =>
    obtain ⟨hOwnEq, hFlat, hWrit, hLt⟩ := hSafe
    have hEq := evalRawPtrStore_eq_evalArrSetInPlace (val := st.rf valReg) hWf (hAllVal s) hFlat hWrit hLt
    obtain ⟨o, hObj, hLive, _, hAllocLive, hOFlat, hDP, hLen, _⟩ := (hAllVal s) hFlat
    have hLtO : (evalIdxExpr k c idx).toNat < o.len.toNat := by rw [hLen]; exact hLt
    have hOwn := bufOwner_elem_eq hWf hObj hLive hOFlat hLtO
    rw [hDP] at hOwn
    let H' := updateFlatElemHeap st.heap (caches s).ownerHandle o (evalIdxExpr k c idx) (st.rf valReg)
    have hStoreVal : evalRawPtrStore st.heap (caches s) (evalIdxExpr k c idx) (st.rf valReg) =
        .ok () H' := by
      simp [evalRawPtrStore, hOwn, hAllocLive, hObj, hLive, H']
    have hSetVal : evalArrSetInPlace st.heap (slots s).handle (evalIdxExpr k c idx) (st.rf valReg) =
        .ok () H' := by
      rw [← hOwnEq, ← hEq.1, hStoreVal]
    have hWf' : HeapWf H' := updateFlatElemHeap_preserves_wf hWf hObj hLive hOFlat hLtO
    have hAllVal' : ∀ s', CacheValid H' (caches s') := fun s' =>
      cacheValid_preserved_by_updateFlatElem hObj (hAllVal s')
    refine ⟨{ st with heap := H' }, ?_, ?_, hWf', hAllVal'⟩
    · simp [execStmtOpt, hStoreVal]
    · simp [execStmtOrig, hSetVal]
  | aluAdd dst r1 r2 =>
    exact ⟨{ st with rf := st.rf.set dst (st.rf r1 + st.rf r2) }, rfl, rfl, hWf, hAllVal⟩
  | aluMul dst r1 r2 =>
    exact ⟨{ st with rf := st.rf.set dst (st.rf r1 * st.rf r2) }, rfl, rfl, hWf, hAllVal⟩
  | loadConst dst v =>
    exact ⟨{ st with rf := st.rf.set dst v }, rfl, rfl, hWf, hAllVal⟩
  | dropOther h =>
    have hWf' := evalRcDrop_preserves_wf hWf h
    have hAllVal' : ∀ s', CacheValid (evalRcDrop st.heap h) (caches s') := fun s' =>
      cacheValid_preserved_by_other_rcDrop (hSafe s').symm (hAllVal s')
    exact ⟨{ st with heap := evalRcDrop st.heap h }, rfl, rfl, hWf', hAllVal'⟩

/-- **Loop-Body Exact Simulation & Zero-UAF Theorem**:
    Executes an arbitrary list of `LoopStmt`s with exact register + heap equality, zero UAF,
    and full preservation of `HeapWf` and all `CacheValid` invariants. -/
theorem execBody_sim_exact_zero_uaf
    {slots : Slot → SlotSpec} {caches : Slot → RawPtrCache}
    {k c : Nat} {st : LoopState} {body : List LoopStmt}
    (hWf : HeapWf st.heap)
    (hAllVal : ∀ s, CacheValid st.heap (caches s))
    (hBodySafe : BodySafe slots caches k c body) :
    ∃ st' : LoopState,
      execBodyOpt caches k c st body = .ok st' ∧
      execBodyOrig slots k c st body = .ok st' ∧
      HeapWf st'.heap ∧
      (∀ s, CacheValid st'.heap (caches s)) := by
  induction body generalizing st with
  | nil => exact ⟨st, rfl, rfl, hWf, hAllVal⟩
  | cons stmt rest ih =>
    have hStmtSafe : StmtSafe slots caches k c stmt := hBodySafe stmt (List.Mem.head _)
    have hRestSafe : BodySafe slots caches k c rest := fun x hx =>
      hBodySafe x (List.Mem.tail _ hx)
    obtain ⟨st1, hOpt1, hOrig1, hWf1, hVal1⟩ :=
      execStmt_sim_exact_zero_uaf hWf hAllVal hStmtSafe
    obtain ⟨st2, hOpt2, hOrig2, hWf2, hVal2⟩ := ih hWf1 hVal1 hRestSafe
    refine ⟨st2, ?_, ?_, hWf2, hVal2⟩
    · simp [execBodyOpt, hOpt1, hOpt2]
    · simp [execBodyOrig, hOrig1, hOrig2]

/-- **Main Theorem 1 — End-to-End 1D Multi-Iteration Zero-Aliasing Flat-Array Soundness**:
    For ANY trip count `n : Nat`, hoisting `(data_ptr, len)` in the loop preheader via
    `evalPreheaderHoist` + affine BCE + owner-liveness dominance yields:
    1. Exact final register file and exact final heap equality (`execLoopOpt = execLoopOrig`),
    2. Zero Use-After-Free (`.noUaf`) and zero Out-of-Bounds traps (`.isOk`),
    3. Preservation of `HeapWf` and all `CacheValid` invariants across all `n` iterations. -/
theorem zero_alias_flat_arr_loop_sound
    {slots : Slot → SlotSpec} {caches : Slot → RawPtrCache}
    {body : List LoopStmt} {start n : Nat} {st : LoopState}
    (hWf : HeapWf st.heap)
    (hAllVal : ∀ s, CacheValid st.heap (caches s))
    (hIterSafe : ∀ k, start ≤ k → k < start + n → BodySafe slots caches k 0 body) :
    ∃ st' : LoopState,
      execLoopOpt caches body start n st = .ok st' ∧
      execLoopOrig slots body start n st = .ok st' ∧
      (execLoopOpt caches body start n st).noUaf ∧
      HeapWf st'.heap ∧
      (∀ s, CacheValid st'.heap (caches s)) := by
  induction n generalizing start st with
  | zero => exact ⟨st, rfl, rfl, trivial, hWf, hAllVal⟩
  | succ m ih =>
    have hCurSafe : BodySafe slots caches start 0 body :=
      hIterSafe start (Nat.le_refl _) (by omega)
    obtain ⟨st1, hOpt1, hOrig1, hWf1, hVal1⟩ :=
      execBody_sim_exact_zero_uaf hWf hAllVal hCurSafe
    have hNextSafe : ∀ k, start + 1 ≤ k → k < (start + 1) + m → BodySafe slots caches k 0 body := by
      intro k hk1 hk2
      exact hIterSafe k (by omega) (by omega)
    obtain ⟨st2, hOpt2, hOrig2, _, hWf2, hVal2⟩ := ih hWf1 hVal1 hNextSafe
    refine ⟨st2, ?_, ?_, ?_, hWf2, hVal2⟩
    · simp [execLoopOpt, hOpt1, hOpt2]
    · simp [execLoopOrig, hOrig1, hOrig2]
    · simp [execLoopOpt, hOpt1, hOpt2, ExecOutcome.noUaf]

/-- Helper lemma for the inner loop of a 2D nested loop nest. -/
theorem zero_alias_flat_arr_inner_loop_sound
    {slots : Slot → SlotSpec} {caches : Slot → RawPtrCache}
    {body : List LoopStmt} {r cStart cols : Nat} {st : LoopState}
    (hWf : HeapWf st.heap)
    (hAllVal : ∀ s, CacheValid st.heap (caches s))
    (hInnerSafe : ∀ c, cStart ≤ c → c < cStart + cols → BodySafe slots caches r c body) :
    ∃ st' : LoopState,
      execInnerOpt caches body r cStart cols st = .ok st' ∧
      execInnerOrig slots body r cStart cols st = .ok st' ∧
      HeapWf st'.heap ∧
      (∀ s, CacheValid st'.heap (caches s)) := by
  induction cols generalizing cStart st with
  | zero => exact ⟨st, rfl, rfl, hWf, hAllVal⟩
  | succ m ih =>
    have hCur : BodySafe slots caches r cStart body :=
      hInnerSafe cStart (Nat.le_refl _) (by omega)
    obtain ⟨st1, hOpt1, hOrig1, hWf1, hVal1⟩ :=
      execBody_sim_exact_zero_uaf hWf hAllVal hCur
    have hNext : ∀ c, cStart + 1 ≤ c → c < (cStart + 1) + m → BodySafe slots caches r c body := by
      intro c hc1 hc2
      exact hInnerSafe c (by omega) (by omega)
    obtain ⟨st2, hOpt2, hOrig2, hWf2, hVal2⟩ := ih hWf1 hVal1 hNext
    refine ⟨st2, ?_, ?_, hWf2, hVal2⟩
    · simp [execInnerOpt, hOpt1, hOpt2]
    · simp [execInnerOrig, hOrig1, hOrig2]

/-- **Main Theorem 2 — End-to-End 2D Nested-Loop Outer-Preheader Hoisting Soundness**:
    Hoisting `(data_ptr, len)` once into the outer preheader across `rows * cols` iterations
    with 2D affine BCE and owner-liveness dominance produces bit-identical final state and
    zero UAF. -/
theorem zero_alias_flat_arr_nested_loop_sound
    {slots : Slot → SlotSpec} {caches : Slot → RawPtrCache}
    {body : List LoopStmt} {rStart rows cols : Nat} {st : LoopState}
    (hWf : HeapWf st.heap)
    (hAllVal : ∀ s, CacheValid st.heap (caches s))
    (hGridSafe : ∀ r c, rStart ≤ r → r < rStart + rows → c < cols →
      BodySafe slots caches r c body) :
    ∃ st' : LoopState,
      execNestedLoopOpt caches body rStart cols rows st = .ok st' ∧
      execNestedLoopOrig slots body rStart cols rows st = .ok st' ∧
      (execNestedLoopOpt caches body rStart cols rows st).noUaf ∧
      HeapWf st'.heap ∧
      (∀ s, CacheValid st'.heap (caches s)) := by
  induction rows generalizing rStart st with
  | zero => exact ⟨st, rfl, rfl, trivial, hWf, hAllVal⟩
  | succ rm ih =>
    have hRowSafe : ∀ c, 0 ≤ c → c < 0 + cols → BodySafe slots caches rStart c body := by
      intro c _ hc
      exact hGridSafe rStart c (Nat.le_refl _) (by omega) (by omega)
    obtain ⟨st1, hOpt1, hOrig1, hWf1, hVal1⟩ :=
      zero_alias_flat_arr_inner_loop_sound hWf hAllVal hRowSafe
    have hRestSafe : ∀ r c, rStart + 1 ≤ r → r < (rStart + 1) + rm → c < cols →
        BodySafe slots caches r c body := by
      intro r c hr1 hr2 hc
      exact hGridSafe r c (by omega) (by omega) hc
    obtain ⟨st2, hOpt2, hOrig2, _, hWf2, hVal2⟩ := ih hWf1 hVal1 hRestSafe
    refine ⟨st2, ?_, ?_, ?_, hWf2, hVal2⟩
    · simp [execNestedLoopOpt, hOpt1, hOpt2]
    · simp [execNestedLoopOrig, hOrig1, hOrig2]
    · simp [execNestedLoopOpt, hOpt1, hOpt2, ExecOutcome.noUaf]

/-- **Main Theorem 3 — Two-Array SAXPY (`y[k] := a * x[k] + y[k]`) Zero-Aliasing Soundness**:
    Demonstrates composing `evalPreheaderHoist`, `affine1d_unit_in_bounds`, and
    `zero_alias_flat_arr_loop_sound` on a read-only array `x` (`rc ≥ 1`) and a unique
    writable array `y` (`rc = 1`, `hX ≠ hY`). -/
theorem zero_alias_saxpy_load_store_equiv
    {H : OwnedHeap} (hWf : HeapWf H)
    {hX hY : BitVec 64} {oX oY : ArrObj}
    (hObjX : H.objs hX = some oX) (hLiveX : oX.freed = false) (hFlatX : oX.isFlat = true)
    (hObjY : H.objs hY = some oY) (hLiveY : oY.freed = false) (hFlatY : oY.isFlat = true)
    (hUniqY : oY.rc = 1)
    {trip : BitVec 64}
    (hBoundX : trip.toNat ≤ oX.len.toNat)
    (hBoundY : trip.toNat ≤ oY.len.toNat)
    (rf : RegFile) :
    let slots : Slot → SlotSpec := fun s =>
      if s == 0 then { handle := hX, mode := .readOnly }
      else { handle := hY, mode := .readWriteUnique }
    let caches : Slot → RawPtrCache := fun s =>
      evalPreheaderHoist H (slots s).handle (slots s).mode
    let body : List LoopStmt :=
      [ .loadArr 1 0 (.affine1D 0#64 1#64)
      , .loadArr 2 1 (.affine1D 0#64 1#64)
      , .aluMul  3 0 1
      , .aluAdd  4 3 2
      , .storeArr 1 (.affine1D 0#64 1#64) 4 ]
    ∃ st' : LoopState,
      execLoopOpt caches body 0 trip.toNat { rf := rf, heap := H } = .ok st' ∧
      execLoopOrig slots body 0 trip.toNat { rf := rf, heap := H } = .ok st' ∧
      (execLoopOpt caches body 0 trip.toNat { rf := rf, heap := H }).noUaf := by
  intro slots caches body
  have hNeNullX : hX ≠ NULL_PTR := by
    intro heq; subst heq; rw [hWf.null_no_obj] at hObjX; cases hObjX
  have hNeNullY : hY ≠ NULL_PTR := by
    intro heq; subst heq; rw [hWf.null_no_obj] at hObjY; cases hObjY
  have hAllVal : ∀ s, CacheValid H (caches s) := fun s =>
    preheaderHoist_valid_of_wf hWf (slots s).handle (slots s).mode
  have hCache0 : caches 0 =
      { ownerHandle := hX, dataPtr := oX.dataPtr, len := oX.len,
        isFlat := true, writableUnique := (oX.rc == 1) } := by
    simp [caches, slots, evalPreheaderHoist, hNeNullX, hObjX, hLiveX, hFlatX]
  have hCache1 : caches 1 =
      { ownerHandle := hY, dataPtr := oY.dataPtr, len := oY.len,
        isFlat := true, writableUnique := true } := by
    simp [caches, slots, evalPreheaderHoist, hNeNullY, hObjY, hLiveY, hFlatY, hUniqY]
  have hIterSafe : ∀ k, 0 ≤ k → k < 0 + trip.toNat → BodySafe slots caches k 0 body := by
    intro k _ hk stmt hMem
    have hkT : k < trip.toNat := by omega
    have hIdxX := affine1d_unit_in_bounds (base := 0#64) (trip := trip) (len := oX.len)
      (by simpa using hBoundX) hkT
    have hIdxY := affine1d_unit_in_bounds (base := 0#64) (trip := trip) (len := oY.len)
      (by simpa using hBoundY) hkT
    simp only [body, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    · dsimp only [StmtSafe, evalIdxExpr]; rw [hCache0]; exact ⟨rfl, rfl, hIdxX.2⟩
    · dsimp only [StmtSafe, evalIdxExpr]; rw [hCache1]; exact ⟨rfl, rfl, hIdxY.2⟩
    · trivial
    · trivial
    · dsimp only [StmtSafe, evalIdxExpr]; rw [hCache1]; exact ⟨rfl, rfl, rfl, hIdxY.2⟩
  obtain ⟨st', hOpt, hOrig, hNoUaf, _, _⟩ :=
    zero_alias_flat_arr_loop_sound (st := { rf := rf, heap := H }) hWf hAllVal hIterSafe
  exact ⟨st', hOpt, hOrig, hNoUaf⟩

/-! ============================================================================
    Part 7: Fail-Closed Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Concrete flat metadata word (`FLAT_META_BIT = 16384`). -/
def SAMPLE_FLAT_META : BitVec 64 := FLAT_META_BIT

/-- Concrete legacy trie metadata word (`0`, flat bit unset). -/
def SAMPLE_TRIE_META : BitVec 64 := 0#64

/-- Helper building a concrete 1-object heap for negative controls. -/
def mkSingleArrHeap (h dataPtr metaWord len : BitVec 64) (rc : Nat)
    (elems : Nat → BitVec 64) : OwnedHeap :=
  let o : ArrObj :=
    { rc := rc, metaWord := metaWord, len := len, cap := len,
      dataPtr := dataPtr, elems := elems, freed := false }
  { objs := fun k => if k == h then some o else none
    rawMem := fun a =>
      if a == metaAddr h then some metaWord
      else if a == lenAddr h then some len
      else if a == capAddr h then some len
      else if a == dataPtrAddr h then some dataPtr
      else if a == elemAddrNat dataPtr 0 then some (elems 0)
      else if a == elemAddrNat dataPtr 1 then some (elems 1)
      else if a == elemAddrNat dataPtr 2 then some (elems 2)
      else if a == elemAddrNat dataPtr 3 then some (elems 3)
      else none
    bufOwner := fun a =>
      if a == elemAddrNat dataPtr 0 || a == elemAddrNat dataPtr 1 ||
         a == elemAddrNat dataPtr 2 || a == elemAddrNat dataPtr 3 then some h
      else none
    allocLive := fun k => k == h }

/-- **Negative Control 1 (Owner-Liveness Dominance Necessary)**:
    Dropping the owner handle (`evalRcDrop H h` when `rc = 1`) before an interior-pointer
    load through a preheader-hoisted `RawPtrCache` causes `evalRawPtrLoad` to trap with `.uaf`. -/
theorem neg_ctrl_owner_dropped_before_use_uaf :
    let h : BitVec 64 := 0x1000#64
    let dp : BitVec 64 := 0x2000#64
    let H := mkSingleArrHeap h dp SAMPLE_FLAT_META 4#64 1 (fun i => BitVec.ofNat 64 (i + 10))
    let c := evalPreheaderHoist H h .readOnly
    let HAfterDrop := evalRcDrop H h
    c.isFlat = true ∧ ¬ (evalRawPtrLoad HAfterDrop c 0#64).noUaf := by
  refine ⟨by decide, ?_⟩
  intro hNoUaf
  have hUaf : evalRawPtrLoad
      (evalRcDrop (mkSingleArrHeap 0x1000#64 0x2000#64 SAMPLE_FLAT_META 4#64 1
        (fun i => BitVec.ofNat 64 (i + 10))) 0x1000#64)
      (evalPreheaderHoist (mkSingleArrHeap 0x1000#64 0x2000#64 SAMPLE_FLAT_META 4#64 1
        (fun i => BitVec.ofNat 64 (i + 10))) 0x1000#64 .readOnly)
      0#64 = .uaf := by
    simp [mkSingleArrHeap, evalPreheaderHoist, evalRcDrop, evalRawPtrLoad,
      elemAddr, elemAddrNat, SAMPLE_FLAT_META, FLAT_META_BIT, metaIsFlat, ArrObj.isFlat,
      NULL_PTR, ELEM_SHIFT, ELEM_STRIDE]
  rw [hUaf] at hNoUaf
  exact hNoUaf

/-- **Negative Control 2 (Zero-Aliasing `hRead ≠ hWrite` Necessary)**:
    If a read-only hoisted cache aliases a mutated handle (`hRead = hWrite`), storing `999`
    at index `0` mutates the backing buffer so reading through `cRead` returns `999`,
    diverging from the pre-loop read-only snapshot `10`. -/
theorem neg_ctrl_aliased_write_corrupts_ro_cache :
    let h : BitVec 64 := 0x1000#64
    let dp : BitVec 64 := 0x2000#64
    let H := mkSingleArrHeap h dp SAMPLE_FLAT_META 4#64 1 (fun i => BitVec.ofNat 64 (i + 10))
    let cRead := evalPreheaderHoist H h .readOnly
    let cWrite := evalPreheaderHoist H h .readWriteUnique
    ¬ (match evalRawPtrStore H cWrite 0#64 999#64 with
       | .ok _ H' =>
         match evalRawPtrLoad H' cRead 0#64 with
         | .ok v _ => v = 10#64
         | _ => False
       | _ => False) := by
  dsimp only
  intro hEq
  have h999 :
      (match evalRawPtrStore
          (mkSingleArrHeap 0x1000#64 0x2000#64 SAMPLE_FLAT_META 4#64 1
            (fun i => BitVec.ofNat 64 (i + 10)))
          (evalPreheaderHoist
            (mkSingleArrHeap 0x1000#64 0x2000#64 SAMPLE_FLAT_META 4#64 1
              (fun i => BitVec.ofNat 64 (i + 10))) 0x1000#64 .readWriteUnique)
          0#64 999#64 with
       | .ok _ H' =>
         match evalRawPtrLoad H'
           (evalPreheaderHoist
             (mkSingleArrHeap 0x1000#64 0x2000#64 SAMPLE_FLAT_META 4#64 1
               (fun i => BitVec.ofNat 64 (i + 10))) 0x1000#64 .readOnly)
           0#64 with
         | .ok v _ => v = 10#64
         | _ => False
       | _ => False) = (999#64 = 10#64) := by
    simp [mkSingleArrHeap, evalPreheaderHoist, evalRawPtrStore, evalRawPtrLoad,
      updateFlatElemHeap, elemAddr, elemAddrNat, SAMPLE_FLAT_META, FLAT_META_BIT,
      metaIsFlat, ArrObj.isFlat, NULL_PTR, ELEM_SHIFT, ELEM_STRIDE,
      metaAddr, lenAddr, capAddr, dataPtrAddr, FLAT_OFF_META, FLAT_OFF_LEN,
      FLAT_OFF_CAP, FLAT_OFF_DATA]
  rw [h999] at hEq
  exact absurd hEq (by decide)

/-- **Negative Control 3 (Unique `rc = 1` Necessary for In-Place Raw-Ptr Store)**:
    When `rc = 2` (shared handle), COW semantics (`evalArrSetCow`) clones into a fresh
    handle and preserves `H_cow.objs h`'s element `0` as `10`, whereas an unguarded in-place
    raw-pointer store overwrites `h`'s element `0` with `777` (corrupting the shared alias). -/
theorem neg_ctrl_shared_rc2_inplace_store_unsound :
    let h : BitVec 64 := 0x1000#64
    let dp : BitVec 64 := 0x2000#64
    let H := mkSingleArrHeap h dp SAMPLE_FLAT_META 4#64 2 (fun i => BitVec.ofNat 64 (i + 10))
    let cBad : RawPtrCache :=
      { ownerHandle := h, dataPtr := dp, len := 4#64, isFlat := true, writableUnique := true }
    ¬ (match evalRawPtrStore H cBad 0#64 777#64, evalArrSetCow H h 0#64 777#64 0x3000#64 0x4000#64 with
       | .ok _ HOpt, .ok _ HCow =>
         match evalArrGet HOpt h 0#64, evalArrGet HCow h 0#64 with
         | .ok vOpt _, .ok vCow _ => vOpt = vCow
         | _, _ => False
       | _, _ => False) := by
  dsimp only
  intro hEq
  have hDiv :
      (match evalRawPtrStore
          (mkSingleArrHeap 0x1000#64 0x2000#64 SAMPLE_FLAT_META 4#64 2
            (fun i => BitVec.ofNat 64 (i + 10)))
          { ownerHandle := 0x1000#64, dataPtr := 0x2000#64, len := 4#64,
            isFlat := true, writableUnique := true }
          0#64 777#64,
        evalArrSetCow
          (mkSingleArrHeap 0x1000#64 0x2000#64 SAMPLE_FLAT_META 4#64 2
            (fun i => BitVec.ofNat 64 (i + 10)))
          0x1000#64 0#64 777#64 0x3000#64 0x4000#64 with
       | .ok _ HOpt, .ok _ HCow =>
         match evalArrGet HOpt 0x1000#64 0#64, evalArrGet HCow 0x1000#64 0#64 with
         | .ok vOpt _, .ok vCow _ => vOpt = vCow
         | _, _ => False
       | _, _ => False) = (777#64 = 10#64) := by
    simp [mkSingleArrHeap, evalRawPtrStore, evalArrSetCow, evalArrGet,
      updateFlatElemHeap, ArrObj.setElem, elemAddr, elemAddrNat,
      SAMPLE_FLAT_META, NULL_PTR, ELEM_SHIFT, ELEM_STRIDE, BitVec.ult]
  rw [hDiv] at hEq
  exact absurd hEq (by decide)

/-- **Negative Control 4 (Buffer Non-Reallocation Necessary)**:
    If the array reallocates its backing buffer from `0x2000` to `0x5000` inside the loop
    and unmaps the old buffer (`bufOwner` cleared for `0x2000`), a stale preheader `dataPtr`
    traps with `.uaf` while `evalArrGet` succeeds on the new buffer. -/
theorem neg_ctrl_reallocated_buffer_stale_data_ptr :
    let h : BitVec 64 := 0x1000#64
    let oldDp : BitVec 64 := 0x2000#64
    let newDp : BitVec 64 := 0x5000#64
    let H0 := mkSingleArrHeap h oldDp SAMPLE_FLAT_META 4#64 1 (fun i => BitVec.ofNat 64 (i + 10))
    let cStale := evalPreheaderHoist H0 h .readOnly
    let HRealloc := mkSingleArrHeap h newDp SAMPLE_FLAT_META 8#64 1 (fun i => BitVec.ofNat 64 (i + 10))
    ¬ (evalRawPtrLoad HRealloc cStale 0#64).noUaf ∧ (evalArrGet HRealloc h 0#64).isOk := by
  refine ⟨?_, ?_⟩
  · intro hNoUaf
    have hUaf : evalRawPtrLoad
        (mkSingleArrHeap 0x1000#64 0x5000#64 SAMPLE_FLAT_META 8#64 1
          (fun i => BitVec.ofNat 64 (i + 10)))
        (evalPreheaderHoist
          (mkSingleArrHeap 0x1000#64 0x2000#64 SAMPLE_FLAT_META 4#64 1
            (fun i => BitVec.ofNat 64 (i + 10))) 0x1000#64 .readOnly)
        0#64 = .uaf := by
      simp [mkSingleArrHeap, evalPreheaderHoist, evalRawPtrLoad,
        elemAddr, elemAddrNat, SAMPLE_FLAT_META, FLAT_META_BIT,
        metaIsFlat, ArrObj.isFlat, NULL_PTR, ELEM_SHIFT, ELEM_STRIDE]
    rw [hUaf] at hNoUaf
    exact hNoUaf
  · simp [mkSingleArrHeap, evalArrGet, NULL_PTR, BitVec.ult, EvalRes.isOk]

/-- **Negative Control 5 (Flat Metadata Bit `isFlat` Necessary)**:
    On a legacy 8-way trie (`metaWord = 0`), `rawMem (dataPtr + 0)` holds trie-node metadata
    (`0xDEAD`) rather than logical element `0` (`42`), so an unguarded raw-pointer load
    diverges from `evalArrGet`. -/
theorem neg_ctrl_non_flat_trie_raw_ptr_unsound :
    let h : BitVec 64 := 0x1000#64
    let dp : BitVec 64 := 0x2000#64
    let H0 := mkSingleArrHeap h dp SAMPLE_TRIE_META 4#64 1 (fun _ => 42#64)
    let HTrie : OwnedHeap :=
      { H0 with rawMem := fun a => if a == elemAddrNat dp 0 then some 0xDEAD#64 else H0.rawMem a }
    let cUnguarded : RawPtrCache :=
      { ownerHandle := h, dataPtr := dp, len := 4#64, isFlat := true, writableUnique := false }
    ¬ (match evalRawPtrLoad HTrie cUnguarded 0#64, evalArrGet HTrie h 0#64 with
       | .ok vRaw _, .ok vTrie _ => vRaw = vTrie
       | _, _ => False) := by
  dsimp only
  intro hEq
  have hDiv :
      (match evalRawPtrLoad
          { mkSingleArrHeap 0x1000#64 0x2000#64 SAMPLE_TRIE_META 4#64 1 (fun _ => 42#64) with
            rawMem := fun a =>
              if a == elemAddrNat 0x2000#64 0 then some 0xDEAD#64
              else (mkSingleArrHeap 0x1000#64 0x2000#64 SAMPLE_TRIE_META 4#64 1
                (fun _ => 42#64)).rawMem a }
          { ownerHandle := 0x1000#64, dataPtr := 0x2000#64, len := 4#64,
            isFlat := true, writableUnique := false }
          0#64,
        evalArrGet
          { mkSingleArrHeap 0x1000#64 0x2000#64 SAMPLE_TRIE_META 4#64 1 (fun _ => 42#64) with
            rawMem := fun a =>
              if a == elemAddrNat 0x2000#64 0 then some 0xDEAD#64
              else (mkSingleArrHeap 0x1000#64 0x2000#64 SAMPLE_TRIE_META 4#64 1
                (fun _ => 42#64)).rawMem a }
          0x1000#64 0#64 with
       | .ok vRaw _, .ok vTrie _ => vRaw = vTrie
       | _, _ => False) = (0xDEAD#64 = 42#64) := by
    simp [mkSingleArrHeap, evalRawPtrLoad, evalArrGet, elemAddr, elemAddrNat,
      NULL_PTR, ELEM_SHIFT, ELEM_STRIDE, BitVec.ult]
  rw [hDiv] at hEq
  exact absurd hEq (by decide)

/-- **Negative Control 6 (Affine Preheader BCE Off-by-One Necessary)**:
    With `len = 4`, `base = 0`, `stride = 1`, `trip = 5`, iteration `k = 4` hits `idx = 4 = len`,
    so `evalArrGet` traps with `.oob` while `Affine1DPreheaderGuard` is provably false. -/
theorem neg_ctrl_affine_oob_off_by_one_unsound :
    let h : BitVec 64 := 0x1000#64
    let dp : BitVec 64 := 0x2000#64
    let H := mkSingleArrHeap h dp SAMPLE_FLAT_META 4#64 1 (fun i => BitVec.ofNat 64 i)
    ¬ Affine1DPreheaderGuard 0#64 1#64 5#64 4#64 ∧
    ¬ (evalArrGet H h (affine1DIdx 0#64 1#64 4)).isOk := by
  refine ⟨?_, ?_⟩
  · intro hG
    unfold Affine1DPreheaderGuard at hG
    simp at hG
  · simp [mkSingleArrHeap, evalArrGet, affine1DIdx, NULL_PTR, BitVec.ult, EvalRes.isOk]

/-- **Negative Control 7 (64-Bit Non-Wraparound Guard Necessary)**:
    If `base = 2^64 - 2`, `stride = 1`, `trip = 4`, `len = 10`, the wrapped 64-bit endpoint
    `(base + 3) = 1 < 10`, yet `base.toNat = 2^64 - 2 ≥ 10` is wildly out-of-bounds at `k = 0`! -/
theorem neg_ctrl_affine_wraparound_64bit_unsound :
    let base : BitVec 64 := 0xFFFFFFFFFFFFFFFE#64
    let len  : BitVec 64 := 10#64
    (base + 3#64).ult len = true ∧ ¬ ((affine1DIdx base 1#64 0).ult len = true) := by
  constructor <;> decide

/-- **Negative Control 8 (Signed Non-Negativity Guard `0 ≤s idx` Necessary)**:
    For `idx = -1 = 0xFFFFFFFFFFFFFFFF#64` and `len = 4#64`, signed comparison `idx <s len`
    is `true`, yet unsigned `idx <u len` is `false` (out of bounds). -/
theorem neg_ctrl_negative_signed_index_unsound :
    let idx : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64
    let len : BitVec 64 := 4#64
    idx.slt len = true ∧ idx.ult len = false := by
  constructor <;> decide

/-! ============================================================================
    Part 8: Kernel-Checked Executable End-to-End Witnesses (`decide` / `rfl`)
    ============================================================================ -/

/-- Helper building a concrete 2-array disjoint heap for executable SAXPY & 2D witnesses. -/
def mkTwoArrHeap (hX dpX lenX : BitVec 64) (rcX : Nat) (elemsX : Nat → BitVec 64)
    (hY dpY lenY : BitVec 64) (rcY : Nat) (elemsY : Nat → BitVec 64) : OwnedHeap :=
  let oX : ArrObj :=
    { rc := rcX, metaWord := SAMPLE_FLAT_META, len := lenX, cap := lenX,
      dataPtr := dpX, elems := elemsX, freed := false }
  let oY : ArrObj :=
    { rc := rcY, metaWord := SAMPLE_FLAT_META, len := lenY, cap := lenY,
      dataPtr := dpY, elems := elemsY, freed := false }
  { objs := fun k =>
      if k == hX then some oX
      else if k == hY then some oY
      else none
    rawMem := fun a =>
      if a == metaAddr hX then some SAMPLE_FLAT_META
      else if a == lenAddr hX then some lenX
      else if a == capAddr hX then some lenX
      else if a == dataPtrAddr hX then some dpX
      else if a == metaAddr hY then some SAMPLE_FLAT_META
      else if a == lenAddr hY then some lenY
      else if a == capAddr hY then some lenY
      else if a == dataPtrAddr hY then some dpY
      else if (dpX.toNat ≤ a.toNat) && (a.toNat < dpX.toNat + lenX.toNat * 8) &&
              ((a.toNat - dpX.toNat) % 8 == 0) then
        some (elemsX ((a.toNat - dpX.toNat) / 8))
      else if (dpY.toNat ≤ a.toNat) && (a.toNat < dpY.toNat + lenY.toNat * 8) &&
              ((a.toNat - dpY.toNat) % 8 == 0) then
        some (elemsY ((a.toNat - dpY.toNat) / 8))
      else none
    bufOwner := fun a =>
      if (dpX.toNat ≤ a.toNat) && (a.toNat < dpX.toNat + lenX.toNat * 8) &&
         ((a.toNat - dpX.toNat) % 8 == 0) then some hX
      else if (dpY.toNat ≤ a.toNat) && (a.toNat < dpY.toNat + lenY.toNat * 8) &&
              ((a.toNat - dpY.toNat) % 8 == 0) then some hY
      else none
    allocLive := fun k => (k == hX) || (k == hY) }

/-- Extracts final `y[0..3]` values from an `ExecOutcome` for kernel-checked comparison. -/
def readFourElems (h : BitVec 64) : ExecOutcome → Option (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
  | .ok st =>
    match evalArrGet st.heap h 0#64, evalArrGet st.heap h 1#64,
          evalArrGet st.heap h 2#64, evalArrGet st.heap h 3#64 with
    | .ok v0 _, .ok v1 _, .ok v2 _, .ok v3 _ => some (v0, v1, v2, v3)
    | _, _, _, _ => none
  | _ => none

/-- **Witness 1**: 4-iteration SAXPY (`y[k] := 3 * x[k] + y[k]`) with shared `x` (`rc = 2`)
    and unique `y` (`rc = 1`): hoisted raw-pointer loop equals reference loop and computes
    exact expected elements `(13, 26, 39, 52)`. -/
theorem witness_saxpy_4iter_exact :
    let hX : BitVec 64 := 0x1000#64
    let hY : BitVec 64 := 0x2000#64
    let H := mkTwoArrHeap hX 0x10000#64 4#64 2 (fun i => BitVec.ofNat 64 (i + 1))
                          hY 0x20000#64 4#64 1 (fun i => BitVec.ofNat 64 ((i + 1) * 10))
    let slots : Slot → SlotSpec := fun s =>
      if s == 0 then { handle := hX, mode := .readOnly }
      else { handle := hY, mode := .readWriteUnique }
    let caches : Slot → RawPtrCache := fun s =>
      evalPreheaderHoist H (slots s).handle (slots s).mode
    let body : List LoopStmt :=
      [ .loadArr 1 0 (.affine1D 0#64 1#64)
      , .loadArr 2 1 (.affine1D 0#64 1#64)
      , .aluMul  3 0 1
      , .aluAdd  4 3 2
      , .storeArr 1 (.affine1D 0#64 1#64) 4 ]
    let st0 : LoopState := { rf := fun r => if r == 0 then 3#64 else 0#64, heap := H }
    readFourElems hY (execLoopOpt caches body 0 4 st0) = some (13#64, 26#64, 39#64, 52#64) ∧
    readFourElems hY (execLoopOpt caches body 0 4 st0) =
      readFourElems hY (execLoopOrig slots body 0 4 st0) := by
  constructor <;> decide

/-- Extracts register `0` accumulator from an `ExecOutcome`. -/
def readReg0 : ExecOutcome → Option (BitVec 64)
  | .ok st => some (st.rf 0)
  | _      => none

/-- **Witness 2**: 2D `3 × 4` row-major affine BCE accumulation loop (`sum += a[r*4 + c]`):
    outer-preheader hoisted raw-pointer loop equals reference loop and computes `0+1+...+11 = 66`. -/
theorem witness_2d_3x4_rowmajor_exact :
    let hA : BitVec 64 := 0x1000#64
    let hDummy : BitVec 64 := 0x2000#64
    let H := mkTwoArrHeap hA 0x10000#64 12#64 1 (fun i => BitVec.ofNat 64 i)
                          hDummy 0x20000#64 1#64 1 (fun _ => 0#64)
    let slots : Slot → SlotSpec := fun _ => { handle := hA, mode := .readOnly }
    let caches : Slot → RawPtrCache := fun s =>
      evalPreheaderHoist H (slots s).handle (slots s).mode
    let body : List LoopStmt :=
      [ .loadArr 1 0 (.affine2D 0#64 4#64 1#64)
      , .aluAdd  0 0 1 ]
    let st0 : LoopState := { rf := fun _ => 0#64, heap := H }
    readReg0 (execNestedLoopOpt caches body 0 4 3 st0) = some 66#64 ∧
    readReg0 (execNestedLoopOpt caches body 0 4 3 st0) =
      readReg0 (execNestedLoopOrig slots body 0 4 3 st0) := by
  constructor <;> decide

/-- **Witness 3**: Interleaved `dropOther` on an unrelated handle (`hOther = 0x2000`) inside
    the loop body preserves owner liveness for `hA = 0x1000`, producing zero UAF and exact
    sum `0 + 1 + 2 + 3 = 6`. -/
theorem witness_interleaved_unrelated_drop_zero_uaf :
    let hA : BitVec 64 := 0x1000#64
    let hOther : BitVec 64 := 0x2000#64
    let H := mkTwoArrHeap hA 0x10000#64 4#64 1 (fun i => BitVec.ofNat 64 i)
                          hOther 0x20000#64 4#64 1 (fun _ => 99#64)
    let slots : Slot → SlotSpec := fun _ => { handle := hA, mode := .readOnly }
    let caches : Slot → RawPtrCache := fun s =>
      evalPreheaderHoist H (slots s).handle (slots s).mode
    let body : List LoopStmt :=
      [ .dropOther hOther
      , .loadArr 1 0 (.affine1D 0#64 1#64)
      , .aluAdd  0 0 1 ]
    let st0 : LoopState := { rf := fun _ => 0#64, heap := H }
    readReg0 (execLoopOpt caches body 0 4 st0) = some 6#64 ∧
    readReg0 (execLoopOpt caches body 0 4 st0) =
      readReg0 (execLoopOrig slots body 0 4 st0) := by
  constructor <;> decide

/-- **Witness 4**: Preheader diamond fail-closed fallback on null, legacy trie, and shared
    (`rc = 2`) write handles, plus computable `checkAffine1DMachine` validation. -/
theorem witness_preheader_fallbacks_and_machine_guard :
    let HNull := mkSingleArrHeap 0x1000#64 0x2000#64 SAMPLE_FLAT_META 4#64 1 (fun _ => 0#64)
    let HTrie := mkSingleArrHeap 0x1000#64 0x2000#64 SAMPLE_TRIE_META 4#64 1 (fun _ => 0#64)
    let HShared := mkSingleArrHeap 0x1000#64 0x2000#64 SAMPLE_FLAT_META 4#64 2 (fun _ => 0#64)
    (evalPreheaderHoist HNull NULL_PTR .readOnly).isFlat = false ∧
    (evalPreheaderHoist HTrie 0x1000#64 .readOnly).isFlat = false ∧
    (evalPreheaderHoist HShared 0x1000#64 .readWriteUnique).isFlat = false ∧
    (evalPreheaderHoist HShared 0x1000#64 .readOnly).isFlat = true ∧
    checkAffine1DMachine 0#64 2#64 4#64 7#64 = true ∧
    checkAffine1DMachine 0#64 2#64 4#64 6#64 = false := by
  decide

end ZedVerify.ZeroAliasFlatArrRawPtrSound
