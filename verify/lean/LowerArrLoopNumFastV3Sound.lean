/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Runtime-Verified Flat `S1Arr` (`meta & 16384`) Fast Indexing,
  Fused `arr[i] else #outOfBounds -> d`, and
  Unique-Owner (`rc == 1`) In-Place Flat-Array Mutation with COW Fallback

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module:     verify/lean/LowerArrLoopNumFastV3Sound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/lower_arr_fast.zed
        (`FAST_ARR_ABI`, `FLAT_ARR_ABI`, `ArrIdxProof`, `arr_idx_is_proved`,
         `arr_elem_is_fast_scalar`, `fast_arr_allowed`, `emit_elem_base`,
         `emit_flat_arr_header_checks`, `emit_fast_arr_get_scalar`,
         `emit_inline_checked_arr_get_scalar`, `emit_fast_arr_set_unique_scalar`,
         `emit_fast_flat_arr_get_checked`, `emit_fast_flat_arr_get_or_default`,
         `emit_fast_flat_arr_set`)
    - zed/selfhost/stage1_driver/lower_fast_v2_ext.zed
        (`peel_f64_bits_src`)
    - zed/selfhost/stage1_driver/lower_loop_fast.zed
        (counted induction loops with unboxed `#int`/`#f64` accumulators)
    - zed/selfhost/stage1_driver/rt_shim.c
        (`S1Arr`, `S1_KIND_ARR`, `S1_ARR_AUX_FLAT`, `S1_ARR_META_FLAT = 16384`,
         `S1_ARR_AUX_SHARED_COW`, `s1_arr_get_checked`, `s1_arr_set_checked_rc`)

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formalization covering:
    Part 1 — `S1Arr` ABI Constants, Metadata Bitmask Algebra, & Runtime Heap Model
    Part 2 — Guarded BigInt RC (`s1_int_dup` / `s1_int_drop`) & `peel_f64_bits_src`
    Part 3 — Runtime-Verified Flat `S1Arr` Fast Checked Indexing (`emit_fast_flat_arr_get_checked`)
    Part 4 — Fused 1-Word `arr[i] else #outOfBounds -> d` (`emit_fast_flat_arr_get_or_default`)
    Part 5 — Unique-Owner (`rc == 1`) In-Place Flat-Array Mutation & COW Fallback (`emit_fast_flat_arr_set`)
    Part 6 — Counted Numeric Loop Simulation, `ArrIdxProof`, & Amortized Single-COW Bound
    Part 7 — `@cryptosafe` Constant-Time Non-Interference & Leakage Trace Equivalence
    Part 8 — Negative-Control Counterexample Witnesses (Why Every Guard Is Necessary)
    Part 9 — Executable Kernel-Checked Positive & Negative Witnesses (`by decide` / `by rfl`)

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/LowerArrLoopNumFastV3Sound.lean
-/

namespace ZedVerify.LowerArrLoopNumFastV3Sound

/-! ============================================================================
    Part 1: `S1Arr` ABI Constants, Metadata Bitmask Algebra, & Runtime Heap Model
    ============================================================================ -/

/-- `FLAT_ARR_ABI[#rcOff]` (`-16` bytes before `S1Arr*` payload pointer). -/
def FLAT_RC_OFF : Int := -16

/-- `FLAT_ARR_ABI[#metaOff]` (`-8` bytes before `S1Arr*` payload pointer). -/
def FLAT_META_OFF : Int := -8

/-- `FLAT_ARR_ABI[#lenOff]` (`0` bytes from `S1Arr*` payload pointer). -/
def FLAT_LEN_OFF : Int := 0

/-- `FLAT_ARR_ABI[#capOff]` (`8` bytes from `S1Arr*` payload pointer). -/
def FLAT_CAP_OFF : Int := 8

/-- `FLAT_ARR_ABI[#dataPtrOff]` (`16` bytes from `S1Arr*` payload pointer). -/
def FLAT_DATA_PTR_OFF : Int := 16

/-- `FLAT_ARR_ABI[#flatMetaBit]` (`S1_ARR_AUX_FLAT << 3 = 0x800 << 3 = 16384 = 0x4000`). -/
def FLAT_META_BIT : Nat := 16384

/-- `FLAT_ARR_ABI[#elemRcMetaBit]` (`aux bit 0 << 3 = 1 << 3 = 8 = 0x8`). -/
def ELEM_RC_META_BIT : Nat := 8

/-- `FLAT_ARR_ABI[#flatNonRcMask]` (`16384 | 8 = 16392 = 0x4008`). -/
def FLAT_NON_RC_MASK : Nat := 16392

/-- `S1_ARR_AUX_SHARED_COW << 3 = 0x400 << 3 = 8192 = 0x2000`. -/
def SHARED_COW_META_BIT : Nat := 8192

/-- `S1_KIND_ARR = 1`. -/
def KIND_ARR : Nat := 1

/-- Exact `meta` word for a pre-paired flat scalar `S1Arr` (`0x4001 = 16385`). -/
def FLAT_SCALAR_EXACT_META : Nat := 16385

/-- `FAST_ARR_ABI[#rcOff]` for inline-header flat arrays (`0`). -/
def FAST_RC_OFF : Int := 0

/-- `FAST_ARR_ABI[#lenOff]` for inline-header flat arrays (`8`). -/
def FAST_LEN_OFF : Int := 8

/-- `FAST_ARR_ABI[#dataOff]` for inline-header flat arrays (`24`). -/
def FAST_DATA_OFF : Int := 24

/-- `FLAT_ARR_ABI[#elemShift]` / `FAST_ARR_ABI[#elemShift]` (`3`, i.e. 8-byte elements). -/
def ELEM_SHIFT : Nat := 3

/-- `FLAT_ARR_ABI[#uniqueRc]` / `FAST_ARR_ABI[#uniqueRc]` (`1`). -/
def UNIQUE_RC : Nat := 1

/-- Constant index folding threshold in `emit_elem_base` (`134217728 = 2^27`). -/
def CONST_IDX_FOLD_LIMIT : Int := 134217728

/-- Bitmask predicate mirroring `([ptr - 8] & 16384) != 0` in `emit_flat_arr_header_checks`. -/
def hasFlatMetaBit (metaWord : Nat) : Bool :=
  (metaWord &&& FLAT_META_BIT) != 0

/-- Bitmask predicate mirroring `([ptr - 8] & 8) != 0` (`elem_rc` bit). -/
def hasElemRcMetaBit (metaWord : Nat) : Bool :=
  (metaWord &&& ELEM_RC_META_BIT) != 0

/-- Bitmask predicate mirroring `([ptr - 8] & 16392) == 16384` in `emit_fast_flat_arr_set`. -/
def isFlatNonRcMeta (metaWord : Nat) : Bool :=
  (metaWord &&& FLAT_NON_RC_MASK) == FLAT_META_BIT

/-- `FLAT_NON_RC_MASK` is the exact bitwise OR of `FLAT_META_BIT` and `ELEM_RC_META_BIT`. -/
theorem flatNonRcMask_eq_or :
    FLAT_NON_RC_MASK = (FLAT_META_BIT ||| ELEM_RC_META_BIT) := by
  decide

/-- `FLAT_META_BIT` and `ELEM_RC_META_BIT` are disjoint bit positions. -/
theorem flatMetaBit_disjoint_elemRcBit :
    (FLAT_META_BIT &&& ELEM_RC_META_BIT) = 0 := by
  decide

/-- `SHARED_COW_META_BIT` is disjoint from `FLAT_NON_RC_MASK`. -/
theorem sharedCowBit_disjoint_flatNonRcMask :
    (SHARED_COW_META_BIT &&& FLAT_NON_RC_MASK) = 0 := by
  decide

/-- Exact scalar flat-array metadata (`0x4001`) satisfies `hasFlatMetaBit`. -/
theorem flatScalarExactMeta_hasFlat :
    hasFlatMetaBit FLAT_SCALAR_EXACT_META = true := by
  decide

/-- Exact scalar flat-array metadata (`0x4001`) satisfies `!hasElemRcMetaBit`. -/
theorem flatScalarExactMeta_noElemRc :
    hasElemRcMetaBit FLAT_SCALAR_EXACT_META = false := by
  decide

/-- Exact scalar flat-array metadata (`0x4001`) satisfies `isFlatNonRcMeta`. -/
theorem flatScalarExactMeta_isFlatNonRc :
    isFlatNonRcMeta FLAT_SCALAR_EXACT_META = true := by
  decide

/-- Setting the `SHARED_COW` bit (`8192`) on `FLAT_SCALAR_EXACT_META` still passes `isFlatNonRcMeta`. -/
theorem flatScalarWithSharedCow_isFlatNonRc :
    isFlatNonRcMeta (FLAT_SCALAR_EXACT_META ||| SHARED_COW_META_BIT) = true := by
  decide

/-- Setting `ELEM_RC_META_BIT` (`8`) on `FLAT_SCALAR_EXACT_META` rejects `isFlatNonRcMeta`. -/
theorem flatScalarWithElemRc_not_flatNonRc :
    isFlatNonRcMeta (FLAT_SCALAR_EXACT_META ||| ELEM_RC_META_BIT) = false := by
  decide

/-- A legacy 8-way trie array (`meta = KIND_ARR = 1`) rejects both `hasFlatMetaBit` and `isFlatNonRcMeta`. -/
theorem trieMeta_not_flat :
    hasFlatMetaBit KIND_ARR = false ∧ isFlatNonRcMeta KIND_ARR = false := by
  decide

private theorem testBit_one_of_ne_zero {k : Nat} (hk : k ≠ 0) : Nat.testBit 1 k = false := by
  cases k with
  | zero => exact absurd rfl hk
  | succ m =>
    have hdiv : 1 / 2 ^ (m + 1) = 0 := by
      apply Nat.div_eq_of_lt
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      rw [Nat.pow_succ]
      omega
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

/-- Key bitmask characterization: `isFlatNonRcMeta m = true` iff `hasFlatMetaBit m = true`
    and `hasElemRcMetaBit m = false`. -/
theorem isFlatNonRcMeta_iff (m : Nat) :
    isFlatNonRcMeta m = true ↔ (hasFlatMetaBit m = true ∧ hasElemRcMetaBit m = false) := by
  unfold isFlatNonRcMeta hasFlatMetaBit hasElemRcMetaBit
  unfold FLAT_NON_RC_MASK FLAT_META_BIT ELEM_RC_META_BIT
  constructor
  · intro h
    have hEq : (m &&& 16392) = 16384 := by simpa using h
    have hFlat : (m &&& 16384) = 16384 := by
      have h1 : (m &&& 16392) &&& 16384 = 16384 &&& 16384 := congrArg (· &&& 16384) hEq
      have h2 : (16392 &&& 16384) = 16384 := by decide
      have h3 : (16384 &&& 16384) = 16384 := by decide
      rw [Nat.and_assoc, h2, h3] at h1
      exact h1
    have hRc : (m &&& 8) = 0 := by
      have h1 : (m &&& 16392) &&& 8 = 16384 &&& 8 := congrArg (· &&& 8) hEq
      have h2 : (16392 &&& 8) = 8 := by decide
      have h3 : (16384 &&& 8) = 0 := by decide
      rw [Nat.and_assoc, h2, h3] at h1
      exact h1
    constructor
    · simp [hFlat]
    · simp [hRc]
  · rintro ⟨hFlat, hRc⟩
    have hFne : (m &&& 16384) ≠ 0 := by simpa using hFlat
    have hReq : (m &&& 8) = 0 := by simpa using hRc
    have hFbit : m.testBit 14 = true := by
      cases htb : m.testBit 14 with
      | true => rfl
      | false =>
        exfalso
        apply hFne
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_cases hi : i = 14
        · subst hi; simp [htb]
        · have h16 : (16384 : Nat).testBit i = false := by
            have : (16384 : Nat) = 1 <<< 14 := by decide
            rw [this, Nat.testBit_shiftLeft]
            by_cases hge : i ≥ 14
            · have hne : i - 14 ≠ 0 := by omega
              simp [hge, testBit_one_of_ne_zero hne]
            · simp [hge]
          simp [h16]
    have hRbit : m.testBit 3 = false := by
      have h3 : (m &&& 8).testBit 3 = (0 : Nat).testBit 3 := congrArg (·.testBit 3) hReq
      have h8 : (8 : Nat).testBit 3 = true := by decide
      rw [Nat.testBit_and, h8, Nat.zero_testBit] at h3
      simpa using h3
    have hEq : (m &&& 16392) = 16384 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      by_cases h14 : i = 14
      · subst h14
        have a1 : (16392 : Nat).testBit 14 = true := by decide
        have a2 : (16384 : Nat).testBit 14 = true := by decide
        simp [hFbit, a1, a2]
      · by_cases h3 : i = 3
        · subst h3
          have a1 : (16392 : Nat).testBit 3 = true := by decide
          have a2 : (16384 : Nat).testBit 3 = false := by decide
          simp [hRbit, a1, a2]
        · have h16392 : (16392 : Nat).testBit i = false := by
            have : (16392 : Nat) = (1 <<< 14) ||| (1 <<< 3) := by decide
            rw [this, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
            have c1 : (decide (14 ≤ i) && (1 : Nat).testBit (i - 14)) = false := by
              by_cases hge : 14 ≤ i
              · have hne : i - 14 ≠ 0 := by omega
                simp [hge, testBit_one_of_ne_zero hne]
              · simp [hge]
            have c2 : (decide (3 ≤ i) && (1 : Nat).testBit (i - 3)) = false := by
              by_cases hge : 3 ≤ i
              · have hne : i - 3 ≠ 0 := by omega
                simp [hge, testBit_one_of_ne_zero hne]
              · simp [hge]
            simp [c1, c2]
          have h16384 : (16384 : Nat).testBit i = false := by
            have : (16384 : Nat) = 1 <<< 14 := by decide
            rw [this, Nat.testBit_shiftLeft]
            by_cases hge : 14 ≤ i
            · have hne : i - 14 ≠ 0 := by omega
              simp [hge, testBit_one_of_ne_zero hne]
            · simp [hge]
          simp [h16392, h16384]
    simp [hEq]

/-- Corollary: `isFlatNonRcMeta m = true` implies `hasFlatMetaBit m = true`. -/
theorem isFlatNonRcMeta_implies_hasFlat (m : Nat) (h : isFlatNonRcMeta m = true) :
    hasFlatMetaBit m = true :=
  ((isFlatNonRcMeta_iff m).mp h).1

/-- Corollary: `isFlatNonRcMeta m = true` implies `hasElemRcMetaBit m = false`. -/
theorem isFlatNonRcMeta_implies_noElemRc (m : Nat) (h : isFlatNonRcMeta m = true) :
    hasElemRcMetaBit m = false :=
  ((isFlatNonRcMeta_iff m).mp h).2

/-- Element types relevant to `lower_arr_fast.zed` (`#int`, `#f64`, or boxed/other). -/
inductive S1ElemTy where
  | tInt
  | tF64
  | tBoxed
  deriving DecidableEq, Repr

/-- Mirrors `arr_elem_is_fast_scalar` in `lower_arr_fast.zed`. -/
def elemIsFastScalar : S1ElemTy → Bool
  | .tInt => true
  | .tF64 => true
  | .tBoxed => false

/-- Mirrors `fast_arr_allowed(b, arr_ty)` in `lower_arr_fast.zed`. -/
def fastArrAllowed (cryptosafe : Bool) (ety : S1ElemTy) : Bool :=
  !cryptosafe && elemIsFastScalar ety

/-- Array reference-count state: either a live positive RC or an immortal/static object. -/
inductive RcState where
  | live (n : Nat)
  | immortal
  deriving DecidableEq, Repr

/-- Runtime RC word read from `[ptr - 16]` (`0` for immortal sentinel or live `n`). -/
def rcWord : RcState → Nat
  | .live n => n
  | .immortal => 0

/-- Mirrors `rc == 1` check on `[ptr - 16]` in `emit_fast_flat_arr_set`. -/
def isUniqueRc (r : RcState) : Bool :=
  rcWord r == UNIQUE_RC

theorem isUniqueRc_iff_live_one (r : RcState) :
    isUniqueRc r = true ↔ r = .live 1 := by
  cases r with
  | live n =>
    simp [isUniqueRc, rcWord, UNIQUE_RC]
  | immortal =>
    simp [isUniqueRc, rcWord, UNIQUE_RC]

/-- Underlying storage layout of an `S1Arr` object: contiguous flat buffer vs legacy 8-way trie. -/
inductive ArrRepr where
  | flat (dataPtr : Nat) (cap : Nat)
  | trie (depth : Nat)
  deriving DecidableEq, Repr

def ArrRepr.isFlat : ArrRepr → Bool
  | .flat _ _ => true
  | .trie _ => false

/-- Runtime `S1Arr` heap object with header metadata, RC, length, layout, and logical elements. -/
structure ArrObj where
  metaWord : Nat
  rc : RcState
  len : Nat
  repr : ArrRepr
  elems : List Int
  deriving DecidableEq, Repr

/-- Safe list indexing helper returning `Option Int`. -/
def listGet : List Int → Nat → Option Int
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet xs n

/-- Safe functional list update helper. -/
def listSet : List Int → Nat → Int → List Int
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: listSet xs n v

theorem listGet_some_iff (xs : List Int) (i : Nat) :
    (∃ v, listGet xs i = some v) ↔ i < xs.length := by
  induction xs generalizing i with
  | nil => simp [listGet]
  | cons x xs ih =>
    cases i with
    | zero => simp [listGet]
    | succ k =>
      simp [listGet, ih]

theorem listGet_none_of_ge (xs : List Int) (i : Nat) (h : xs.length ≤ i) :
    listGet xs i = none := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => simp at h
    | succ k =>
      simp only [listGet]
      exact ih k (by simp at h; omega)

theorem listSet_length (xs : List Int) (i : Nat) (v : Int) :
    (listSet xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k => simp [listSet, ih]

theorem listGet_listSet_eq (xs : List Int) (i : Nat) (v : Int) (h : i < xs.length) :
    listGet (listSet xs i v) i = some v := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [listSet, listGet]
      exact ih k (by simp at h; omega)

theorem listGet_listSet_ne (xs : List Int) (i j : Nat) (v : Int) (hne : j ≠ i) :
    listGet (listSet xs i v) j = listGet xs j := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ l => rfl
    | succ k =>
      cases j with
      | zero => rfl
      | succ l =>
        simp only [listSet, listGet]
        exact ih k l (by omega)

/-- Association-list lookup for finite maps (fully executable and kernel-decidable). -/
def mapLookup {K V : Type} [DecidableEq K] : List (K × V) → K → Option V
  | [], _ => none
  | (k', v) :: rest, k => if k' = k then some v else mapLookup rest k

/-- Association-list insertion/update (replaces existing key or prepends). -/
def mapInsert {K V : Type} [DecidableEq K] : List (K × V) → K → V → List (K × V)
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v =>
      if k' = k then (k, v) :: rest else (k', v') :: mapInsert rest k v

theorem mapLookup_insert_eq {K V : Type} [DecidableEq K] (m : List (K × V)) (k : K) (v : V) :
    mapLookup (mapInsert m k v) k = some v := by
  induction m with
  | nil => simp [mapInsert, mapLookup]
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    by_cases h : k' = k
    · subst h; simp [mapInsert, mapLookup]
    · simp [mapInsert, mapLookup, h, ih]

theorem mapLookup_insert_ne {K V : Type} [DecidableEq K]
    (m : List (K × V)) (k1 k2 : K) (v : V) (hne : k2 ≠ k1) :
    mapLookup (mapInsert m k1 v) k2 = mapLookup m k2 := by
  induction m with
  | nil => simp [mapInsert, mapLookup, Ne.symm hne]
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    by_cases h1 : k' = k1
    · subst h1
      have hne' : k' ≠ k2 := Ne.symm hne
      simp [mapInsert, mapLookup, hne']
    · by_cases h2 : k' = k2
      · subst h2; simp [mapInsert, mapLookup, h1]
      · simp [mapInsert, mapLookup, h1, h2, ih]

/-- Signed-to-unsigned bounds comparison mirroring `IR[#cmp] ... CC[#b]` (`idx <u len`).
    For `len : Nat` (non-negative 64-bit length), `idx : Int` satisfies `idx <u len`
    iff `0 ≤ idx ∧ idx.toNat < len`. Negative signed indices wrap above `2^63` in unsigned
    arithmetic and therefore fail `idx <u len`! -/
def unsignedIdxInBounds (idx : Int) (len : Nat) : Bool :=
  decide (0 ≤ idx) && decide (idx.toNat < len)

theorem unsignedIdxInBounds_iff (idx : Int) (len : Nat) :
    unsignedIdxInBounds idx len = true ↔ (0 ≤ idx ∧ idx.toNat < len) := by
  simp [unsignedIdxInBounds]

theorem unsignedIdxInBounds_neg_false (idx : Int) (len : Nat) (hneg : idx < 0) :
    unsignedIdxInBounds idx len = false := by
  unfold unsignedIdxInBounds
  have h1 : ¬ (0 ≤ idx) := by omega
  simp [h1]

theorem unsignedIdxInBounds_ge_false (idx : Int) (len : Nat) (hge : (len : Int) ≤ idx) :
    unsignedIdxInBounds idx len = false := by
  unfold unsignedIdxInBounds
  by_cases h0 : 0 ≤ idx
  · have h2 : ¬ (idx.toNat < len) := by omega
    simp [h0, h2]
  · simp [h0]

/-- Address arithmetic for `emit_elem_base` in `lower_arr_fast.zed` (lines 124–135).
    Computes `basePtr + idx * 8`, with special-cased folding for `idx = 0` and
    `0 < idx < 134217728`, and shift `idx << 3` otherwise. -/
def emitElemBaseAddr (basePtr : Nat) (idx : Nat) : Nat :=
  if idx == 0 then
    basePtr
  else if idx > 0 && (idx : Int) < CONST_IDX_FOLD_LIMIT then
    basePtr + idx * 8
  else
    basePtr + (idx <<< ELEM_SHIFT)

/-- Exact equivalence of all 3 branches of `emit_elem_base` to `basePtr + idx * 8`. -/
theorem emitElemBaseAddr_eq (basePtr idx : Nat) :
    emitElemBaseAddr basePtr idx = basePtr + idx * 8 := by
  unfold emitElemBaseAddr ELEM_SHIFT
  by_cases h0 : idx = 0
  · subst h0; simp
  · by_cases h1 : idx > 0 ∧ (idx : Int) < CONST_IDX_FOLD_LIMIT
    · simp [h0, h1.1, h1.2]
    · have hShift : idx <<< 3 = idx * 8 := by
        rw [Nat.shiftLeft_eq]
      have hCond : (decide (idx > 0) && decide ((idx : Int) < CONST_IDX_FOLD_LIMIT)) = false := by
        cases hlt : decide ((idx : Int) < CONST_IDX_FOLD_LIMIT)
        · simp
        · exfalso
          apply h1
          exact ⟨Nat.pos_of_ne_zero h0, of_decide_eq_true hlt⟩
      simp [h0, hCond, hShift]

/-- Runtime heap modeling `S1Arr` headers, contiguous flat data buffers, and BigInt RC table. -/
structure Heap where
  arrs : List (Nat × ArrObj)
  flatBufs : List (Nat × List Int)
  bigintRc : List (Int × Nat)
  bigintActive : Bool
  nextArrAddr : Nat
  nextBufAddr : Nat
  deriving DecidableEq, Repr

def Heap.getArr (h : Heap) (addr : Nat) : Option ArrObj :=
  mapLookup h.arrs addr

def Heap.setArr (h : Heap) (addr : Nat) (obj : ArrObj) : Heap :=
  { h with arrs := mapInsert h.arrs addr obj }

def Heap.getBuf (h : Heap) (bp : Nat) : Option (List Int) :=
  mapLookup h.flatBufs bp

def Heap.setBuf (h : Heap) (bp : Nat) (xs : List Int) : Heap :=
  { h with flatBufs := mapInsert h.flatBufs bp xs }

def Heap.getBigIntRc (h : Heap) (w : Int) : Nat :=
  match mapLookup h.bigintRc w with
  | some n => n
  | none => 0

def Heap.setBigIntRc (h : Heap) (w : Int) (n : Nat) : Heap :=
  { h with bigintRc := mapInsert h.bigintRc w n }

/-- Buffer disjointness: distinct flat `S1Arr` objects never share the same flat data buffer pointer. -/
def BufDisjoint (h : Heap) : Prop :=
  ∀ a1 a2 o1 o2 bp1 bp2 c1 c2,
    h.getArr a1 = some o1 →
    h.getArr a2 = some o2 →
    o1.repr = .flat bp1 c1 →
    o2.repr = .flat bp2 c2 →
    bp1 = bp2 →
    a1 = a2

/-- Heap well-formedness invariant capturing all `rt_shim.c` / `FLAT_ARR_ABI` invariants. -/
structure HeapWF (h : Heap) : Prop where
  /-- Null address `0` is never a live `S1Arr`. -/
  null_unmapped : h.getArr 0 = none
  /-- Fresh array allocator is strictly positive and unused. -/
  nextArr_pos : 0 < h.nextArrAddr
  nextArr_fresh : ∀ a, h.nextArrAddr ≤ a → h.getArr a = none
  /-- Fresh buffer allocator is strictly positive and unused. -/
  nextBuf_pos : 0 < h.nextBufAddr
  nextBuf_fresh : ∀ bp, h.nextBufAddr ≤ bp → h.getBuf bp = none
  /-- Every allocated `S1Arr` has coherent metadata, length, RC, and flat buffer backing. -/
  obj_coherent : ∀ a o, h.getArr a = some o →
    a < h.nextArrAddr ∧
    o.elems.length = o.len ∧
    (hasFlatMetaBit o.metaWord = o.repr.isFlat) ∧
    (match o.rc with | .live n => 0 < n | .immortal => True) ∧
    (match o.repr with
     | .flat bp cap =>
         0 < bp ∧ bp < h.nextBufAddr ∧ o.len ≤ cap ∧ h.getBuf bp = some o.elems
     | .trie _ => True)
  /-- Distinct flat arrays own disjoint flat data buffers. -/
  buf_disjoint : BufDisjoint h

theorem HeapWF.flat_buf_matches {h : Heap} (hwf : HeapWF h)
    {a : Nat} {o : ArrObj} {bp cap : Nat}
    (ha : h.getArr a = some o) (hrepr : o.repr = .flat bp cap) :
    h.getBuf bp = some o.elems ∧ o.len ≤ cap ∧ 0 < bp ∧ bp < h.nextBufAddr := by
  have hc := hwf.obj_coherent a o ha
  rw [hrepr] at hc
  exact ⟨hc.2.2.2.2.2.2.2, hc.2.2.2.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩

theorem HeapWF.flat_meta_implies_flat_repr {h : Heap} (hwf : HeapWF h)
    {a : Nat} {o : ArrObj}
    (ha : h.getArr a = some o) (hmeta : hasFlatMetaBit o.metaWord = true) :
    ∃ bp cap, o.repr = .flat bp cap := by
  have hc := hwf.obj_coherent a o ha
  have hflat : o.repr.isFlat = true := by rw [← hc.2.2.1, hmeta]
  cases hr : o.repr with
  | flat bp cap => exact ⟨bp, cap, rfl⟩
  | trie d => simp [hr, ArrRepr.isFlat] at hflat

/-! ============================================================================
    Part 2: Guarded BigInt RC (`s1_int_dup` / `s1_int_drop`) & `peel_f64_bits_src`
    ============================================================================ -/

/-- Guarded cold-stub `s1_int_dup(w)` (`IR_INT_RC_GUARD` in `lower_arr_fast.zed` lines 108–113):
    a 2-instruction no-op whenever `g_s1_bigint_active == 0`, otherwise increments BigInt RC of `w`. -/
def intDupGuard (h : Heap) (w : Int) : Heap :=
  if h.bigintActive then
    h.setBigIntRc w (h.getBigIntRc w + 1)
  else
    h

/-- Guarded cold-stub `s1_int_drop(w)`: no-op when `!bigintActive`, otherwise decrements BigInt RC. -/
def intDropGuard (h : Heap) (w : Int) : Heap :=
  if h.bigintActive then
    h.setBigIntRc w (h.getBigIntRc w - 1)
  else
    h

theorem intDupGuard_inactive_noop (h : Heap) (w : Int) (hOff : h.bigintActive = false) :
    intDupGuard h w = h := by
  simp [intDupGuard, hOff]

theorem intDropGuard_inactive_noop (h : Heap) (w : Int) (hOff : h.bigintActive = false) :
    intDropGuard h w = h := by
  simp [intDropGuard, hOff]

theorem intDupGuard_preserves_arrs (h : Heap) (w : Int) (a : Nat) :
    (intDupGuard h w).getArr a = h.getArr a := by
  unfold intDupGuard Heap.setBigIntRc Heap.getArr
  split <;> rfl

theorem intDupGuard_preserves_bufs (h : Heap) (w : Int) (bp : Nat) :
    (intDupGuard h w).getBuf bp = h.getBuf bp := by
  unfold intDupGuard Heap.setBigIntRc Heap.getBuf
  split <;> rfl

theorem intDropGuard_preserves_arrs (h : Heap) (w : Int) (a : Nat) :
    (intDropGuard h w).getArr a = h.getArr a := by
  unfold intDropGuard Heap.setBigIntRc Heap.getArr
  split <;> rfl

theorem intDropGuard_preserves_bufs (h : Heap) (w : Int) (bp : Nat) :
    (intDropGuard h w).getBuf bp = h.getBuf bp := by
  unfold intDropGuard Heap.setBigIntRc Heap.getBuf
  split <;> rfl

theorem intDupGuard_preserves_wf {h : Heap} (hwf : HeapWF h) (w : Int) :
    HeapWF (intDupGuard h w) := by
  unfold intDupGuard
  split
  · exact {
      null_unmapped := hwf.null_unmapped
      nextArr_pos := hwf.nextArr_pos
      nextArr_fresh := hwf.nextArr_fresh
      nextBuf_pos := hwf.nextBuf_pos
      nextBuf_fresh := hwf.nextBuf_fresh
      obj_coherent := hwf.obj_coherent
      buf_disjoint := hwf.buf_disjoint
    }
  · exact hwf

theorem intDropGuard_preserves_wf {h : Heap} (hwf : HeapWF h) (w : Int) :
    HeapWF (intDropGuard h w) := by
  unfold intDropGuard
  split
  · exact {
      null_unmapped := hwf.null_unmapped
      nextArr_pos := hwf.nextArr_pos
      nextArr_fresh := hwf.nextArr_fresh
      nextBuf_pos := hwf.nextBuf_pos
      nextBuf_fresh := hwf.nextBuf_fresh
      obj_coherent := hwf.obj_coherent
      buf_disjoint := hwf.buf_disjoint
    }
  · exact hwf

theorem intDupGuard_rc_eq (h : Heap) (w : Int) :
    (intDupGuard h w).getBigIntRc w =
      if h.bigintActive then h.getBigIntRc w + 1 else h.getBigIntRc w := by
  unfold intDupGuard
  cases hact : h.bigintActive with
  | false => simp
  | true =>
    simp only [ite_true, Heap.getBigIntRc, Heap.setBigIntRc, mapLookup_insert_eq]

theorem intDupGuard_rc_ne (h : Heap) (w1 w2 : Int) (hne : w2 ≠ w1) :
    (intDupGuard h w1).getBigIntRc w2 = h.getBigIntRc w2 := by
  unfold intDupGuard
  cases hact : h.bigintActive with
  | false => simp
  | true =>
    simp only [ite_true, Heap.getBigIntRc, Heap.setBigIntRc, mapLookup_insert_ne _ _ _ _ hne]

theorem intDropGuard_rc_eq (h : Heap) (w : Int) :
    (intDropGuard h w).getBigIntRc w =
      if h.bigintActive then h.getBigIntRc w - 1 else h.getBigIntRc w := by
  unfold intDropGuard
  cases hact : h.bigintActive with
  | false => simp
  | true =>
    simp only [ite_true, Heap.getBigIntRc, Heap.setBigIntRc, mapLookup_insert_eq]

theorem intDropGuard_rc_ne (h : Heap) (w1 w2 : Int) (hne : w2 ≠ w1) :
    (intDropGuard h w1).getBigIntRc w2 = h.getBigIntRc w2 := by
  unfold intDropGuard
  cases hact : h.bigintActive with
  | false => simp
  | true =>
    simp only [ite_true, Heap.getBigIntRc, Heap.setBigIntRc, mapLookup_insert_ne _ _ _ _ hne]

/-- Exact RC cancellation: `intDropGuard (intDupGuard h w) w` restores the BigInt RC of `w`. -/
theorem intDrop_after_intDup_rc (h : Heap) (w : Int) :
    (intDropGuard (intDupGuard h w) w).getBigIntRc w = h.getBigIntRc w := by
  have hAct : (intDupGuard h w).bigintActive = h.bigintActive := by
    unfold intDupGuard; split <;> rfl
  rw [intDropGuard_rc_eq, hAct, intDupGuard_rc_eq]
  cases h.bigintActive <;> simp

/-- Exact IEEE-754 64-bit bit-pattern carrier for `#f64` values, modeling `IR_F64_FROM_BITS` / `IR_F64_TO_BITS`. -/
structure F64Bits where
  bits : Int
  deriving DecidableEq, Repr

def f64FromBits (w : Int) : F64Bits := ⟨w⟩
def f64ToBits (f : F64Bits) : Int := f.bits

theorem f64ToBits_fromBits (w : Int) : f64ToBits (f64FromBits w) = w := rfl
theorem f64FromBits_toBits (f : F64Bits) : f64FromBits (f64ToBits f) = f := rfl

/-- Provenance of a store word `val_w` for `peel_f64_bits_src` (`lower_fast_v2_ext.zed` lines 40–55). -/
inductive StoreWordSrc where
  | rawWord (w : Int)
  | fromF64Op (fv : F64Bits)       -- `IR_F64_TO_BITS(fv)`
  | fromF64Call (fv : F64Bits)     -- `IR_CALL "s1_f64_to_bits"(fv)`
  deriving DecidableEq, Repr

/-- Evaluates a `StoreWordSrc` to its 64-bit integer word representation. -/
def evalStoreWord : StoreWordSrc → Int
  | .rawWord w => w
  | .fromF64Op fv => f64ToBits fv
  | .fromF64Call fv => f64ToBits fv

/-- Mirrors `peel_f64_bits_src(em, val_w)` in `lower_fast_v2_ext.zed`.
    Gated off inside `@cryptosafe`. -/
def peelF64BitsSrc (cryptosafe : Bool) (src : StoreWordSrc) : Option F64Bits :=
  if cryptosafe then none
  else
    match src with
    | .fromF64Op fv => some fv
    | .fromF64Call fv => some fv
    | .rawWord _ => none

/-- Soundness of `peel_f64_bits_src`: whenever peeling succeeds with `some fv`,
    `f64ToBits fv` is bit-identical to `evalStoreWord src`. -/
theorem peelF64BitsSrc_sound (cryptosafe : Bool) (src : StoreWordSrc) (fv : F64Bits)
    (h : peelF64BitsSrc cryptosafe src = some fv) :
    f64ToBits fv = evalStoreWord src := by
  unfold peelF64BitsSrc at h
  cases cryptosafe with
  | true => simp at h
  | false =>
    cases src with
    | rawWord w => simp at h
    | fromF64Op f => simp at h; subst h; rfl
    | fromF64Call f => simp at h; subst h; rfl

/-- In `@cryptosafe`, `peel_f64_bits_src` always fails closed to `none`. -/
theorem peelF64BitsSrc_cryptosafe_none (src : StoreWordSrc) :
    peelF64BitsSrc true src = none := rfl

/-! ============================================================================
    Part 3: Runtime-Verified Flat `S1Arr` Fast Checked Indexing
            (`emit_fast_flat_arr_get_checked`)
    ============================================================================ -/

/-- Outcome of a checked array load (`S1Word = (tag, val)`), plus updated heap and telemetry counters. -/
structure CheckedGetRes where
  tag : Int
  val : Int
  heap : Heap
  rtCalls : Nat
  usedFastPath : Bool
  deriving DecidableEq, Repr

/-- Reference runtime semantics of `s1_arr_get_checked(arrPtr, idx, tOob)` for element type `ety`.
    - Null pointer or out-of-bounds index (`!(0 ≤ idx ∧ idx < len)`): returns `(tOob, 0)` with unchanged heap.
    - In-bounds: returns `(0, elems[idx])`, and runs guarded `s1_int_dup` when `ety = .tInt`. -/
def specArrGetChecked (h : Heap) (arrPtr : Nat) (ety : S1ElemTy) (idx : Int) (tOob : Int) :
    Int × Int × Heap :=
  if arrPtr == 0 then
    (tOob, 0, h)
  else
    match h.getArr arrPtr with
    | none => (tOob, 0, h)
    | some obj =>
      if unsignedIdxInBounds idx obj.len then
        match listGet obj.elems idx.toNat with
        | some v =>
          let h' := match ety with | .tInt => intDupGuard h v | _ => h
          (0, v, h')
        | none => (tOob, 0, h)
      else
        (tOob, 0, h)

/-- Lowered operational semantics of `emit_fast_flat_arr_get_checked`
    (`lower_arr_fast.zed` lines 305–347).
    - Inside `@cryptosafe` or non-scalar `ety`: directly calls `s1_arr_get_checked`.
    - Otherwise runs `emit_flat_arr_header_checks`:
        1. `arrPtr != 0`
        2. `([arrPtr - 8] & 16384) != 0` (`hasFlatMetaBit`)
        3. `idx <u [arrPtr + 0]` (`unsignedIdxInBounds`)
      On fast hit: loads `dataPtr = [arrPtr + 16]`, computes `elem_addr = emitElemBaseAddr dataPtr idx`,
      loads `fastVal` directly from flat buffer, runs guarded `s1_int_dup` if `ety = .tInt`,
      anchors `arrPtr` liveness via `fastTag = arrPtr & 0 = 0`, with `rtCalls = 0`.
      On any guard failure: jumps to `slow_blk` calling `s1_arr_get_checked` (`rtCalls = 1`). -/
def lowerFastFlatArrGetChecked (cryptosafe : Bool) (h : Heap) (arrPtr : Nat)
    (ety : S1ElemTy) (idx : Int) (tOob : Int) : CheckedGetRes :=
  if cryptosafe || !elemIsFastScalar ety then
    let (t, v, h') := specArrGetChecked h arrPtr ety idx tOob
    ⟨t, v, h', 1, false⟩
  else
    -- Guard 1: `arrPtr != 0`
    if arrPtr == 0 then
      let (t, v, h') := specArrGetChecked h arrPtr ety idx tOob
      ⟨t, v, h', 1, false⟩
    else
      match h.getArr arrPtr with
      | none =>
        let (t, v, h') := specArrGetChecked h arrPtr ety idx tOob
        ⟨t, v, h', 1, false⟩
      | some obj =>
        -- Guard 2: `([arrPtr - 8] & 16384) != 0`
        if !hasFlatMetaBit obj.metaWord then
          let (t, v, h') := specArrGetChecked h arrPtr ety idx tOob
          ⟨t, v, h', 1, false⟩
        else
          -- Guard 3: `idx <u [arrPtr + 0]`
          if !unsignedIdxInBounds idx obj.len then
            let (t, v, h') := specArrGetChecked h arrPtr ety idx tOob
            ⟨t, v, h', 1, false⟩
          else
            -- Fast path: direct load from `dataPtr` buffer
            match obj.repr with
            | .flat bp _ =>
              match h.getBuf bp with
              | some buf =>
                match listGet buf idx.toNat with
                | some fastVal =>
                  let h' := match ety with | .tInt => intDupGuard h fastVal | _ => h
                  let fastTag : Int := Int.ofNat (arrPtr &&& 0)
                  ⟨fastTag, fastVal, h', 0, true⟩
                | none =>
                  let (t, v, h') := specArrGetChecked h arrPtr ety idx tOob
                  ⟨t, v, h', 1, false⟩
              | none =>
                let (t, v, h') := specArrGetChecked h arrPtr ety idx tOob
                ⟨t, v, h', 1, false⟩
            | .trie _ =>
              let (t, v, h') := specArrGetChecked h arrPtr ety idx tOob
              ⟨t, v, h', 1, false⟩

/-- The `arrPtr & 0` liveness anchor in `emit_fast_flat_arr_get_checked` (line 324) always produces `0`. -/
theorem liveness_anchor_and_zero (arrPtr : Nat) :
    Int.ofNat (arrPtr &&& 0) = 0 := by
  simp

/-- Main soundness theorem for `emit_fast_flat_arr_get_checked`:
    under `HeapWF h`, the lowered fast+slow sequence produces the exact same `(tag, val, heap)`
    as `specArrGetChecked` for ALL pointers, layouts (flat or trie), indices (including negative),
    element types, and `@cryptosafe` settings. -/
theorem lowerFastFlatArrGetChecked_sound (cryptosafe : Bool) {h : Heap} (hwf : HeapWF h)
    (arrPtr : Nat) (ety : S1ElemTy) (idx : Int) (tOob : Int) :
    let r := lowerFastFlatArrGetChecked cryptosafe h arrPtr ety idx tOob
    (r.tag, r.val, r.heap) = specArrGetChecked h arrPtr ety idx tOob := by
  dsimp only [lowerFastFlatArrGetChecked]
  by_cases hGate : (cryptosafe || !elemIsFastScalar ety) = true
  · simp [hGate]
  · simp only [hGate, Bool.false_eq_true, ↓reduceIte]
    by_cases hZero : (arrPtr == 0) = true
    · simp [hZero]
    · simp only [hZero, Bool.false_eq_true, ↓reduceIte]
      cases hArr : h.getArr arrPtr with
      | none => simp
      | some obj =>
        simp only
        by_cases hFlat : hasFlatMetaBit obj.metaWord = true
        · simp only [hFlat, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hBnd : unsignedIdxInBounds idx obj.len = true
          · simp only [hBnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨bp, cap, hRepr⟩ := hwf.flat_meta_implies_flat_repr hArr hFlat
            have ⟨hBuf, _, _, _⟩ := hwf.flat_buf_matches hArr hRepr
            have hLen : obj.elems.length = obj.len := (hwf.obj_coherent arrPtr obj hArr).2.1
            have hLt : idx.toNat < obj.elems.length := by
              rw [hLen]; exact ((unsignedIdxInBounds_iff idx obj.len).mp hBnd).2
            obtain ⟨v, hv⟩ := (listGet_some_iff obj.elems idx.toNat).mpr hLt
            simp [hRepr, hBuf, hv, specArrGetChecked, hZero, hArr, hBnd]
          · have hBndF : unsignedIdxInBounds idx obj.len = false := by
              cases hb : unsignedIdxInBounds idx obj.len <;> simp_all
            simp [hBndF]
        · have hFlatF : hasFlatMetaBit obj.metaWord = false := by
            cases hf : hasFlatMetaBit obj.metaWord <;> simp_all
          simp [hFlatF]

/-- `specArrGetChecked` preserves `HeapWF`. -/
theorem specArrGetChecked_preserves_wf {h : Heap} (hwf : HeapWF h)
    (arrPtr : Nat) (ety : S1ElemTy) (idx tOob : Int) :
    HeapWF (specArrGetChecked h arrPtr ety idx tOob).2.2 := by
  unfold specArrGetChecked
  split
  · exact hwf
  · cases h.getArr arrPtr with
    | none => exact hwf
    | some obj =>
      dsimp only
      split
      · cases listGet obj.elems idx.toNat with
        | none => exact hwf
        | some v =>
          cases ety with
          | tInt => exact intDupGuard_preserves_wf hwf v
          | tF64 => exact hwf
          | tBoxed => exact hwf
      · exact hwf

/-- `lowerFastFlatArrGetChecked` preserves `HeapWF`. -/
theorem lowerFastFlatArrGetChecked_preserves_wf (cryptosafe : Bool) {h : Heap} (hwf : HeapWF h)
    (arrPtr : Nat) (ety : S1ElemTy) (idx tOob : Int) :
    HeapWF (lowerFastFlatArrGetChecked cryptosafe h arrPtr ety idx tOob).heap := by
  have hEq := lowerFastFlatArrGetChecked_sound cryptosafe hwf arrPtr ety idx tOob
  have hHeap : (lowerFastFlatArrGetChecked cryptosafe h arrPtr ety idx tOob).heap =
      (specArrGetChecked h arrPtr ety idx tOob).2.2 := by
    exact congrArg (fun p => p.2.2) hEq
  rw [hHeap]
  exact specArrGetChecked_preserves_wf hwf arrPtr ety idx tOob

/-- Fast-path hit guarantee: outside `@cryptosafe`, for scalar `ety`, non-null flat `S1Arr`,
    and in-bounds index, `lowerFastFlatArrGetChecked` executes with `rtCalls = 0` and `usedFastPath = true`. -/
theorem lowerFastFlatArrGetChecked_fast_hit {h : Heap} (hwf : HeapWF h)
    {arrPtr : Nat} {obj : ArrObj} {ety : S1ElemTy} {idx tOob : Int}
    (hScalar : elemIsFastScalar ety = true)
    (hArr : h.getArr arrPtr = some obj)
    (hFlat : hasFlatMetaBit obj.metaWord = true)
    (hBnd : unsignedIdxInBounds idx obj.len = true) :
    let r := lowerFastFlatArrGetChecked false h arrPtr ety idx tOob
    r.rtCalls = 0 ∧ r.usedFastPath = true ∧ r.tag = 0 := by
  have hNz : arrPtr ≠ 0 := by
    intro h0; subst h0; rw [hwf.null_unmapped] at hArr; cases hArr
  have hZeroF : (arrPtr == 0) = false := by simp [hNz]
  obtain ⟨bp, cap, hRepr⟩ := hwf.flat_meta_implies_flat_repr hArr hFlat
  have ⟨hBuf, _, _, _⟩ := hwf.flat_buf_matches hArr hRepr
  have hLen : obj.elems.length = obj.len := (hwf.obj_coherent arrPtr obj hArr).2.1
  have hLt : idx.toNat < obj.elems.length := by
    rw [hLen]; exact ((unsignedIdxInBounds_iff idx obj.len).mp hBnd).2
  obtain ⟨v, hv⟩ := (listGet_some_iff obj.elems idx.toNat).mpr hLt
  simp [lowerFastFlatArrGetChecked, hScalar, hZeroF, hArr, hFlat, hBnd, hRepr, hBuf, hv]

/-- Negative signed indices always fail the unsigned `<u` check and return `(tOob, 0, h)` unchanged. -/
theorem lowerFastFlatArrGetChecked_neg_idx_oob (cryptosafe : Bool) {h : Heap} (hwf : HeapWF h)
    (arrPtr : Nat) (ety : S1ElemTy) (idx tOob : Int) (hNeg : idx < 0) :
    let r := lowerFastFlatArrGetChecked cryptosafe h arrPtr ety idx tOob
    (r.tag, r.val, r.heap) = (tOob, 0, h) := by
  dsimp only
  rw [lowerFastFlatArrGetChecked_sound cryptosafe hwf]
  unfold specArrGetChecked
  split
  · rfl
  · cases h.getArr arrPtr with
    | none => rfl
    | some obj =>
      simp [unsignedIdxInBounds_neg_false idx obj.len hNeg]

/-- `lowerFastFlatArrGetChecked` never modifies any `S1Arr` header or flat buffer in the heap. -/
theorem lowerFastFlatArrGetChecked_preserves_arrs (cryptosafe : Bool) {h : Heap} (hwf : HeapWF h)
    (arrPtr : Nat) (ety : S1ElemTy) (idx tOob : Int) (a : Nat) :
    (lowerFastFlatArrGetChecked cryptosafe h arrPtr ety idx tOob).heap.getArr a = h.getArr a := by
  have hHeap : (lowerFastFlatArrGetChecked cryptosafe h arrPtr ety idx tOob).heap =
      (specArrGetChecked h arrPtr ety idx tOob).2.2 :=
    congrArg (fun p => p.2.2) (lowerFastFlatArrGetChecked_sound cryptosafe hwf arrPtr ety idx tOob)
  rw [hHeap]
  unfold specArrGetChecked
  split
  · rfl
  · cases h.getArr arrPtr with
    | none => rfl
    | some obj =>
      dsimp only
      split
      · cases listGet obj.elems idx.toNat with
        | none => rfl
        | some v =>
          cases ety with
          | tInt => exact intDupGuard_preserves_arrs h v a
          | tF64 => rfl
          | tBoxed => rfl
      · rfl

/-- Exact BigInt RC accounting on `#int` checked load: when in-bounds on a live array,
    the loaded element's BigInt RC increases by 1 iff `h.bigintActive = true`. -/
theorem lowerFastFlatArrGetChecked_int_rc_delta (cryptosafe : Bool) {h : Heap} (hwf : HeapWF h)
    {arrPtr : Nat} {obj : ArrObj} {idx tOob v : Int}
    (hArr : h.getArr arrPtr = some obj)
    (hBnd : unsignedIdxInBounds idx obj.len = true)
    (hElem : listGet obj.elems idx.toNat = some v) :
    let r := lowerFastFlatArrGetChecked cryptosafe h arrPtr .tInt idx tOob
    r.val = v ∧
    r.heap.getBigIntRc v = (if h.bigintActive then h.getBigIntRc v + 1 else h.getBigIntRc v) := by
  have hEq := lowerFastFlatArrGetChecked_sound cryptosafe hwf arrPtr .tInt idx tOob
  have hNz : (arrPtr == 0) = false := by
    have hne : arrPtr ≠ 0 := by intro h0; subst h0; rw [hwf.null_unmapped] at hArr; cases hArr
    simp [hne]
  have hSpec : specArrGetChecked h arrPtr .tInt idx tOob = (0, v, intDupGuard h v) := by
    simp [specArrGetChecked, hNz, hArr, hBnd, hElem]
  rw [hSpec] at hEq
  have hVal : (lowerFastFlatArrGetChecked cryptosafe h arrPtr .tInt idx tOob).val = v := by
    exact congrArg (fun p => p.2.1) hEq
  have hHeap : (lowerFastFlatArrGetChecked cryptosafe h arrPtr .tInt idx tOob).heap = intDupGuard h v := by
    exact congrArg (fun p => p.2.2) hEq
  exact ⟨hVal, by rw [hHeap, intDupGuard_rc_eq]⟩

/-! ============================================================================
    Part 4: Fused 1-Word `arr[i] else #outOfBounds -> d` Lowering
            (`emit_fast_flat_arr_get_or_default`)
    ============================================================================ -/

/-- Outcome of fused `arr[idx] else #outOfBounds -> defaultVal` lowering. -/
structure GetOrDefaultRes where
  val : Int
  heap : Heap
  rtCalls : Nat
  directFastHit : Bool
  directOobHit : Bool
  usedBranchlessSelect : Bool
  deriving DecidableEq, Repr

/-- Branchless `IR[#select]` semantics (`cond ? a : b`). -/
def irSelect (cond : Bool) (thenVal elseVal : Int) : Int :=
  if cond then thenVal else elseVal

/-- Reference semantics of `arr[idx] else #outOfBounds -> defaultVal`:
    runs `specArrGetChecked`; if `tag == tOob` returns `defaultVal`, else returns `val`
    (with `f64_from_bits` round-trip for `#f64`). -/
def specArrGetOrDefault (h : Heap) (arrPtr : Nat) (ety : S1ElemTy)
    (idx defaultVal tOob : Int) : Int × Heap :=
  let (st, sv, h') := specArrGetChecked h arrPtr ety idx tOob
  if st == tOob then
    (defaultVal, h')
  else
    match ety with
    | .tF64 => (f64ToBits (f64FromBits sv), h')
    | _ => (sv, h')

/-- Lowered operational semantics of `emit_fast_flat_arr_get_or_default`
    (`lower_arr_fast.zed` lines 353–420):
    - Inside `@cryptosafe` or non-scalar `ety`:
      calls `s1_arr_get_checked`, computes `is_oob = (st == tOob)`, and executes branchless
      `IR[#select](is_oob, defaultVal, sv)` (with `f64_to_bits`/`f64_from_bits` for `#f64`).
    - Outside `@cryptosafe` for `#int`/`#f64`:
      1. `arrPtr != 0` (else `slow_blk`)
      2. `([arrPtr - 8] & 16384) != 0` (else `slow_blk`)
      3. `idx <u [arrPtr + 0]` (else `oob_blk` -> returns `defaultVal` DIRECTLY with `rtCalls = 0`!)
      Fast hit: direct `IR[#load_f64]` for `#f64` or `IR[#load_i64]` + guarded `s1_int_dup` for `#int`,
      zero tag word, zero join tag-compare, `rtCalls = 0`. -/
def lowerFastFlatArrGetOrDefault (cryptosafe : Bool) (h : Heap) (arrPtr : Nat)
    (ety : S1ElemTy) (idx defaultVal tOob : Int) : GetOrDefaultRes :=
  if cryptosafe || !elemIsFastScalar ety then
    let (st, sv, h') := specArrGetChecked h arrPtr ety idx tOob
    let isOob := st == tOob
    let outV := match ety with
      | .tF64 =>
        let dw := f64ToBits (f64FromBits defaultVal)
        let sw := irSelect isOob dw sv
        f64ToBits (f64FromBits sw)
      | _ => irSelect isOob defaultVal sv
    ⟨outV, h', 1, false, false, true⟩
  else
    if arrPtr == 0 then
      let (st, sv, h') := specArrGetChecked h arrPtr ety idx tOob
      let outV := if st == tOob then defaultVal else
        match ety with | .tF64 => f64ToBits (f64FromBits sv) | _ => sv
      ⟨outV, h', 1, false, false, false⟩
    else
      match h.getArr arrPtr with
      | none =>
        let (st, sv, h') := specArrGetChecked h arrPtr ety idx tOob
        let outV := if st == tOob then defaultVal else
          match ety with | .tF64 => f64ToBits (f64FromBits sv) | _ => sv
        ⟨outV, h', 1, false, false, false⟩
      | some obj =>
        if !hasFlatMetaBit obj.metaWord then
          let (st, sv, h') := specArrGetChecked h arrPtr ety idx tOob
          let outV := if st == tOob then defaultVal else
            match ety with | .tF64 => f64ToBits (f64FromBits sv) | _ => sv
          ⟨outV, h', 1, false, false, false⟩
        else
          -- Flat array verified! Now check `idx <u len`:
          if !unsignedIdxInBounds idx obj.len then
            -- Direct OOB jump to `oob_blk` -> returns `defaultVal`, ZERO runtime call!
            ⟨defaultVal, h, 0, false, true, false⟩
          else
            match obj.repr with
            | .flat bp _ =>
              match h.getBuf bp with
              | some buf =>
                match listGet buf idx.toNat with
                | some rawVal =>
                  let (outV, h') := match ety with
                    | .tF64 => (f64ToBits (f64FromBits rawVal), h)
                    | .tInt => (rawVal, intDupGuard h rawVal)
                    | .tBoxed => (rawVal, h)
                  ⟨outV, h', 0, true, false, false⟩
                | none => ⟨defaultVal, h, 0, false, true, false⟩
              | none => ⟨defaultVal, h, 0, false, true, false⟩
            | .trie _ => ⟨defaultVal, h, 0, false, true, false⟩

/-- Main soundness theorem for fused `arr[idx] else #outOfBounds -> defaultVal`
    (`emit_fast_flat_arr_get_or_default`):
    assuming the `#outOfBounds` error tag is nonzero (`tOob ≠ 0`) and `HeapWF h`,
    the lowered fused 1-word code produces the exact same `(val, heap)` as `specArrGetOrDefault`. -/
theorem lowerFastFlatArrGetOrDefault_sound (cryptosafe : Bool) {h : Heap} (hwf : HeapWF h)
    (arrPtr : Nat) (ety : S1ElemTy) (idx defaultVal tOob : Int) (hTag : tOob ≠ 0) :
    let r := lowerFastFlatArrGetOrDefault cryptosafe h arrPtr ety idx defaultVal tOob
    (r.val, r.heap) = specArrGetOrDefault h arrPtr ety idx defaultVal tOob := by
  dsimp only [lowerFastFlatArrGetOrDefault, specArrGetOrDefault]
  by_cases hGate : (cryptosafe || !elemIsFastScalar ety) = true
  · simp only [hGate, ↓reduceIte]
    cases ety <;> simp [irSelect, f64ToBits, f64FromBits] <;> split <;> rfl
  · simp only [hGate, Bool.false_eq_true, ↓reduceIte]
    by_cases hZero : (arrPtr == 0) = true
    · simp only [hZero, ↓reduceIte]
      cases ety <;> simp [f64ToBits, f64FromBits] <;> split <;> rfl
    · simp only [hZero, Bool.false_eq_true, ↓reduceIte]
      cases hArr : h.getArr arrPtr with
      | none =>
        cases ety <;> simp [f64ToBits, f64FromBits] <;> split <;> rfl <;> split <;> rfl
      | some obj =>
        simp only
        by_cases hFlat : hasFlatMetaBit obj.metaWord = true
        · simp only [hFlat, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hBnd : unsignedIdxInBounds idx obj.len = true
          · simp only [hBnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨bp, cap, hRepr⟩ := hwf.flat_meta_implies_flat_repr hArr hFlat
            have ⟨hBuf, _, _, _⟩ := hwf.flat_buf_matches hArr hRepr
            have hLen : obj.elems.length = obj.len := (hwf.obj_coherent arrPtr obj hArr).2.1
            have hLt : idx.toNat < obj.elems.length := by
              rw [hLen]; exact ((unsignedIdxInBounds_iff idx obj.len).mp hBnd).2
            obtain ⟨v, hv⟩ := (listGet_some_iff obj.elems idx.toNat).mpr hLt
            have hTagF : ((0 : Int) == tOob) = false := by
              simp [Ne.symm hTag]
            cases ety with
            | tInt =>
              simp [hRepr, hBuf, hv, specArrGetChecked, hZero, hArr, hBnd, hTagF]
            | tF64 =>
              simp [hRepr, hBuf, hv, specArrGetChecked, hZero, hArr, hBnd, hTagF,
                    f64ToBits, f64FromBits]
            | tBoxed =>
              simp [hRepr, hBuf, hv, specArrGetChecked, hZero, hArr, hBnd, hTagF]
          · have hBndF : unsignedIdxInBounds idx obj.len = false := by
              cases hb : unsignedIdxInBounds idx obj.len <;> simp_all
            simp [hBndF, specArrGetChecked, hZero, hArr]
        · have hFlatF : hasFlatMetaBit obj.metaWord = false := by
            cases hf : hasFlatMetaBit obj.metaWord <;> simp_all
          simp only [hFlatF, Bool.not_false, ↓reduceIte]
          cases ety <;> simp [f64ToBits, f64FromBits] <;> split <;> rfl <;> split <;> rfl <;> split <;> rfl

/-- Flat OOB direct-jump guarantee: for a flat array with an out-of-bounds index outside `@cryptosafe`,
    `lowerFastFlatArrGetOrDefault` returns `defaultVal` with `rtCalls = 0`, `directOobHit = true`,
    and zero heap modification! -/
theorem lowerFastFlatArrGetOrDefault_flat_oob_zero_rt_calls {h : Heap} (hwf : HeapWF h)
    {arrPtr : Nat} {obj : ArrObj} {ety : S1ElemTy} {idx defaultVal tOob : Int}
    (hScalar : elemIsFastScalar ety = true)
    (hArr : h.getArr arrPtr = some obj)
    (hFlat : hasFlatMetaBit obj.metaWord = true)
    (hOob : unsignedIdxInBounds idx obj.len = false) :
    let r := lowerFastFlatArrGetOrDefault false h arrPtr ety idx defaultVal tOob
    r.val = defaultVal ∧ r.heap = h ∧ r.rtCalls = 0 ∧ r.directOobHit = true := by
  have hNz : (arrPtr == 0) = false := by
    have hne : arrPtr ≠ 0 := by intro h0; subst h0; rw [hwf.null_unmapped] at hArr; cases hArr
    simp [hne]
  simp [lowerFastFlatArrGetOrDefault, hScalar, hNz, hArr, hFlat, hOob]

/-- Flat in-bounds direct-hit guarantee: returns the element directly with `rtCalls = 0`
    and `directFastHit = true` (no tag word, no join tag comparison). -/
theorem lowerFastFlatArrGetOrDefault_flat_inbounds_zero_rt_calls {h : Heap} (hwf : HeapWF h)
    {arrPtr : Nat} {obj : ArrObj} {ety : S1ElemTy} {idx defaultVal tOob v : Int}
    (hScalar : elemIsFastScalar ety = true)
    (hArr : h.getArr arrPtr = some obj)
    (hFlat : hasFlatMetaBit obj.metaWord = true)
    (hBnd : unsignedIdxInBounds idx obj.len = true)
    (hElem : listGet obj.elems idx.toNat = some v) :
    let r := lowerFastFlatArrGetOrDefault false h arrPtr ety idx defaultVal tOob
    r.val = v ∧ r.rtCalls = 0 ∧ r.directFastHit = true := by
  have hNz : (arrPtr == 0) = false := by
    have hne : arrPtr ≠ 0 := by intro h0; subst h0; rw [hwf.null_unmapped] at hArr; cases hArr
    simp [hne]
  obtain ⟨bp, cap, hRepr⟩ := hwf.flat_meta_implies_flat_repr hArr hFlat
  have ⟨hBuf, _, _, _⟩ := hwf.flat_buf_matches hArr hRepr
  cases ety with
  | tInt =>
    simp [lowerFastFlatArrGetOrDefault, hScalar, hNz, hArr, hFlat, hBnd, hRepr, hBuf, hElem]
  | tF64 =>
    simp [lowerFastFlatArrGetOrDefault, hScalar, hNz, hArr, hFlat, hBnd, hRepr, hBuf, hElem,
          f64ToBits, f64FromBits]
  | tBoxed =>
    simp [elemIsFastScalar] at hScalar

/-- `lowerFastFlatArrGetOrDefault` preserves `HeapWF`. -/
theorem lowerFastFlatArrGetOrDefault_preserves_wf (cryptosafe : Bool) {h : Heap} (hwf : HeapWF h)
    (arrPtr : Nat) (ety : S1ElemTy) (idx defaultVal tOob : Int) (hTag : tOob ≠ 0) :
    HeapWF (lowerFastFlatArrGetOrDefault cryptosafe h arrPtr ety idx defaultVal tOob).heap := by
  have hEq := lowerFastFlatArrGetOrDefault_sound cryptosafe hwf arrPtr ety idx defaultVal tOob hTag
  have hHeap : (lowerFastFlatArrGetOrDefault cryptosafe h arrPtr ety idx defaultVal tOob).heap =
      (specArrGetOrDefault h arrPtr ety idx defaultVal tOob).2 :=
    congrArg Prod.snd hEq
  rw [hHeap]
  unfold specArrGetOrDefault
  dsimp only
  split
  · exact specArrGetChecked_preserves_wf hwf arrPtr ety idx tOob
  · cases ety <;> exact specArrGetChecked_preserves_wf hwf arrPtr _ idx tOob


/-! ============================================================================
    Part 5: Unique-Owner (`rc == 1`) In-Place Flat-Array Mutation & COW Fallback
            (`emit_fast_flat_arr_set`)
    ============================================================================ -/

/-- Outcome of flat-array checked store (`emit_fast_flat_arr_set`), including telemetry counters. -/
structure FlatSetRes where
  tag : Int
  outPtr : Nat
  heap : Heap
  rtCalls : Nat
  allocs : Nat
  usedFastPath : Bool
  usedPeeledStoreF64 : Bool
  deriving DecidableEq, Repr

/-- Decrements a shared live reference count on COW detachment; leaves `.immortal` unchanged. -/
def decRcState : RcState → RcState
  | .live n => .live (n - 1)
  | .immortal => .immortal

/-- Copy-on-write allocation of a fresh flat non-RC `S1Arr` copy at `h.nextArrAddr` / `h.nextBufAddr`,
    writing `valW` at `idx` while leaving the original `arrPtr` object's elements untouched for aliases
    and decrementing its RC. -/
def cowAllocFlat (h : Heap) (arrPtr : Nat) (obj : ArrObj) (idx : Nat) (valW : Int) :
    Nat × Heap :=
  let newAddr := h.nextArrAddr
  let newBuf := h.nextBufAddr
  let elems' := listSet obj.elems idx valW
  let origObj' : ArrObj := { obj with rc := decRcState obj.rc }
  let newObj : ArrObj := {
    metaWord := FLAT_SCALAR_EXACT_META
    rc := .live 1
    len := obj.len
    repr := .flat newBuf obj.len
    elems := elems'
  }
  let h1 := h.setArr arrPtr origObj'
  let h2 := h1.setArr newAddr newObj
  let h3 := h2.setBuf newBuf elems'
  (newAddr, { h3 with nextArrAddr := newAddr + 1, nextBufAddr := newBuf + 1 })

/-- In-place mutation of a unique (`rc == 1`) flat `S1Arr` at `arrPtr` with flat buffer `bp`.
    Reads `oldW`, overwrites `elems[idx] := valW` in both header and flat buffer, and runs
    guarded `s1_int_drop(oldW)` when `ety = .tInt`. -/
def inPlaceFlatWrite (h : Heap) (arrPtr : Nat) (obj : ArrObj) (bp : Nat)
    (idx : Nat) (ety : S1ElemTy) (valW : Int) : Heap :=
  let oldW := (listGet obj.elems idx).getD 0
  let elems' := listSet obj.elems idx valW
  let h1 := h.setArr arrPtr { obj with elems := elems' }
  let h2 := h1.setBuf bp elems'
  match ety with
  | .tInt => intDropGuard h2 oldW
  | _ => h2

/-- In-place mutation of a unique (`rc == 1`) legacy 8-way trie `S1Arr` at `arrPtr`. -/
def inPlaceTrieWrite (h : Heap) (arrPtr : Nat) (obj : ArrObj)
    (idx : Nat) (ety : S1ElemTy) (valW : Int) : Heap :=
  let oldW := (listGet obj.elems idx).getD 0
  let elems' := listSet obj.elems idx valW
  let h1 := h.setArr arrPtr { obj with elems := elems' }
  match ety with
  | .tInt => intDropGuard h1 oldW
  | _ => h1

/-- Reference runtime semantics of `s1_arr_set_checked_rc(arrPtr, idx, valW, tOob, 0)`:
    - Null / unmapped / OOB (`!(idx <u len)`): returns `(tOob, 0, h)` unchanged.
    - In-bounds & unique (`rc == 1`): mutates in-place (flat buffer or trie), running guarded
      `s1_int_drop(oldW)` for `#int`, returning `(0, arrPtr, h')`.
    - In-bounds & shared (`rc ≥ 2` or `.immortal`): performs COW allocation via `cowAllocFlat`,
      preserving the original `arrPtr` for aliases, returning `(0, newAddr, h')`. -/
def specArrSetChecked (h : Heap) (arrPtr : Nat) (ety : S1ElemTy)
    (idx valW tOob : Int) : Int × Nat × Heap :=
  if arrPtr == 0 then
    (tOob, 0, h)
  else
    match h.getArr arrPtr with
    | none => (tOob, 0, h)
    | some obj =>
      if unsignedIdxInBounds idx obj.len then
        if isUniqueRc obj.rc then
          match obj.repr with
          | .flat bp _ => (0, arrPtr, inPlaceFlatWrite h arrPtr obj bp idx.toNat ety valW)
          | .trie _ => (0, arrPtr, inPlaceTrieWrite h arrPtr obj idx.toNat ety valW)
        else
          let (newAddr, h') := cowAllocFlat h arrPtr obj idx.toNat valW
          (0, newAddr, h')
      else
        (tOob, 0, h)

/-- Lowered operational semantics of `emit_fast_flat_arr_set` (`lower_arr_fast.zed` lines 424–497):
    - Inside `@cryptosafe` or non-scalar `ety`: directly calls `s1_arr_set_checked_rc`.
    - Otherwise establishes Perceus-safe `own_p := arrPtr` phi and checks:
        1. `own_p != 0`
        2. `([own_p - 8] & 16392) == 16384` (`isFlatNonRcMeta`: BOTH flat AND `!elem_rc`)
        3. `[own_p - 16] == 1` (`isUniqueRc`: `rc == 1`, rejecting shared `rc ≥ 2` & `.immortal`)
        4. `idx <u [own_p + 0]` (`unsignedIdxInBounds`)
      Fast path: writes in-place to `dataPtr[idx]` (using peeled `IR[#store_f64]` if `#f64` peeled,
      or `IR[#load_i64]` + `IR[#store_i64]` + guarded `s1_int_drop(oldW)` for `#int`),
      returns `(0, own_p)` with `rtCalls = 0`, `allocs = 0`.
      Slow path: re-wraps peeled `#f64` via `f64_to_bits`, calls `s1_arr_set_checked_rc`. -/
def lowerFastFlatArrSet (cryptosafe : Bool) (h : Heap) (arrPtr : Nat)
    (ety : S1ElemTy) (idx : Int) (valSrc : StoreWordSrc) (tOob : Int) : FlatSetRes :=
  let valW := evalStoreWord valSrc
  if cryptosafe || !elemIsFastScalar ety then
    let (st, sv, h') := specArrSetChecked h arrPtr ety idx valW tOob
    let allocs := if sv == arrPtr || sv == 0 then 0 else 1
    ⟨st, sv, h', 1, allocs, false, false⟩
  else
    let ownP := arrPtr
    if ownP == 0 then
      let (st, sv, h') := specArrSetChecked h ownP ety idx valW tOob
      ⟨st, sv, h', 1, 0, false, false⟩
    else
      match h.getArr ownP with
      | none =>
        let (st, sv, h') := specArrSetChecked h ownP ety idx valW tOob
        ⟨st, sv, h', 1, 0, false, false⟩
      | some obj =>
        if !isFlatNonRcMeta obj.metaWord then
          let (st, sv, h') := specArrSetChecked h ownP ety idx valW tOob
          let allocs := if sv == ownP || sv == 0 then 0 else 1
          ⟨st, sv, h', 1, allocs, false, false⟩
        else if !isUniqueRc obj.rc then
          let (st, sv, h') := specArrSetChecked h ownP ety idx valW tOob
          let allocs := if sv == ownP || sv == 0 then 0 else 1
          ⟨st, sv, h', 1, allocs, false, false⟩
        else if !unsignedIdxInBounds idx obj.len then
          let (st, sv, h') := specArrSetChecked h ownP ety idx valW tOob
          ⟨st, sv, h', 1, 0, false, false⟩
        else
          match obj.repr with
          | .flat bp _ =>
            let peeled := match ety with
              | .tF64 => peelF64BitsSrc false valSrc
              | _ => none
            let storeWord := match peeled with
              | some fv => f64ToBits fv
              | none => valW
            let h' := inPlaceFlatWrite h ownP obj bp idx.toNat ety storeWord
            ⟨0, ownP, h', 0, 0, true, peeled.isSome⟩
          | .trie _ =>
            let (st, sv, h') := specArrSetChecked h ownP ety idx valW tOob
            let allocs := if sv == ownP || sv == 0 then 0 else 1
            ⟨st, sv, h', 1, allocs, false, false⟩

/-- Helper: `cowAllocFlat` preserves `HeapWF` (including `BufDisjoint`, `len ≤ cap`, non-nullness). -/
theorem cowAllocFlat_preserves_wf {h : Heap} (hwf : HeapWF h)
    {arrPtr : Nat} {obj : ArrObj} {idx : Nat} {valW : Int}
    (hArr : h.getArr arrPtr = some obj)
    (hShared : isUniqueRc obj.rc = false) :
    HeapWF (cowAllocFlat h arrPtr obj idx valW).2 := by
  have hOrigCo := hwf.obj_coherent arrPtr obj hArr
  have hArrLt : arrPtr < h.nextArrAddr := hOrigCo.1
  have hArrNeNew : arrPtr ≠ h.nextArrAddr := Nat.ne_of_lt hArrLt
  have hNewNeZero : h.nextArrAddr ≠ 0 := Nat.ne_of_gt hwf.nextArr_pos
  have hArrNeZero : arrPtr ≠ 0 := by
    intro h0; subst h0; rw [hwf.null_unmapped] at hArr; cases hArr
  have hDecPos : match decRcState obj.rc with | .live n => 0 < n | .immortal => True := by
    cases hrc : obj.rc with
    | immortal => trivial
    | live n =>
      have hpos : 0 < n := by
        have hc := hOrigCo.2.2.2.1
        rw [hrc] at hc; exact hc
      have hne1 : n ≠ 1 := by
        intro h1; subst h1
        simp [isUniqueRc, rcWord, UNIQUE_RC, hrc] at hShared
      simp [decRcState]
      omega
  refine {
    null_unmapped := ?_
    nextArr_pos := Nat.succ_pos _
    nextArr_fresh := ?_
    nextBuf_pos := Nat.succ_pos _
    nextBuf_fresh := ?_
    obj_coherent := ?_
    buf_disjoint := ?_
  }
  · simp only [cowAllocFlat, Heap.getArr, Heap.setArr, Heap.setBuf]
    rw [mapLookup_insert_ne _ _ _ _ (Ne.symm hNewNeZero)]
    rw [mapLookup_insert_ne _ _ _ _ (Ne.symm hArrNeZero)]
    exact hwf.null_unmapped
  · intro a ha
    simp only [cowAllocFlat] at ha
    have hgt1 : a ≠ h.nextArrAddr := by omega
    have hgt2 : a ≠ arrPtr := by omega
    simp only [cowAllocFlat, Heap.getArr, Heap.setArr, Heap.setBuf]
    rw [mapLookup_insert_ne _ _ _ _ hgt1]
    rw [mapLookup_insert_ne _ _ _ _ hgt2]
    exact hwf.nextArr_fresh a (by omega)
  · intro bp hbp
    simp only [cowAllocFlat] at hbp
    have hne : bp ≠ h.nextBufAddr := by omega
    simp only [cowAllocFlat, Heap.getBuf, Heap.setArr, Heap.setBuf]
    rw [mapLookup_insert_ne _ _ _ _ hne]
    exact hwf.nextBuf_fresh bp (by omega)
  · intro a o hao
    simp only [cowAllocFlat, Heap.getArr, Heap.setArr, Heap.setBuf] at hao
    by_cases hNew : a = h.nextArrAddr
    · subst hNew
      rw [mapLookup_insert_eq] at hao
      cases hao
      refine ⟨Nat.lt_succ_self _, ?_, ?_, ?_, ?_⟩
      · rw [listSet_length]; exact hOrigCo.2.1
      · exact flatScalarExactMeta_hasFlat
      · exact Nat.zero_lt_one
      · refine ⟨hwf.nextBuf_pos, Nat.lt_succ_self _, Nat.le_refl _, ?_⟩
        simp only [cowAllocFlat, Heap.getBuf, Heap.setArr, Heap.setBuf, mapLookup_insert_eq]
    · rw [mapLookup_insert_ne _ _ _ _ hNew] at hao
      by_cases hOrig : a = arrPtr
      · subst hOrig
        rw [mapLookup_insert_eq] at hao
        cases hao
        refine ⟨Nat.lt_trans hArrLt (Nat.lt_succ_self _), hOrigCo.2.1, hOrigCo.2.2.1, hDecPos, ?_⟩
        cases hrepr : obj.repr with
        | trie d => trivial
        | flat bp cap =>
          have ⟨hBuf, hCap, hBpPos, hBpLt⟩ := hwf.flat_buf_matches hArr hrepr
          refine ⟨hBpPos, Nat.lt_trans hBpLt (Nat.lt_succ_self _), hCap, ?_⟩
          have hBpNe : bp ≠ h.nextBufAddr := Nat.ne_of_lt hBpLt
          simp only [cowAllocFlat, Heap.getBuf, Heap.setArr, Heap.setBuf]
          rw [mapLookup_insert_ne _ _ _ _ hBpNe]
          exact hBuf
      · rw [mapLookup_insert_ne _ _ _ _ hOrig] at hao
        have hc := hwf.obj_coherent a o hao
        refine ⟨Nat.lt_trans hc.1 (Nat.lt_succ_self _), hc.2.1, hc.2.2.1, hc.2.2.2.1, ?_⟩
        cases hrepr : o.repr with
        | trie d => trivial
        | flat bp cap =>
          have ⟨hBuf, hCap, hBpPos, hBpLt⟩ := hwf.flat_buf_matches hao hrepr
          refine ⟨hBpPos, Nat.lt_trans hBpLt (Nat.lt_succ_self _), hCap, ?_⟩
          have hBpNe : bp ≠ h.nextBufAddr := Nat.ne_of_lt hBpLt
          simp only [cowAllocFlat, Heap.getBuf, Heap.setArr, Heap.setBuf]
          rw [mapLookup_insert_ne _ _ _ _ hBpNe]
          exact hBuf
  · intro a1 a2 o1 o2 bp1 bp2 c1 c2 h1 h2 hr1 hr2 hbp
    simp only [cowAllocFlat, Heap.getArr, Heap.setArr, Heap.setBuf] at h1 h2
    by_cases ha1 : a1 = h.nextArrAddr
    · subst ha1
      rw [mapLookup_insert_eq] at h1; cases h1
      simp only at hr1; cases hr1
      by_cases ha2 : a2 = h.nextArrAddr
      · exact ha2.symm
      · rw [mapLookup_insert_ne _ _ _ _ ha2] at h2
        by_cases ha2o : a2 = arrPtr
        · subst ha2o
          rw [mapLookup_insert_eq] at h2; cases h2
          have ⟨_, _, _, hlt⟩ := hwf.flat_buf_matches hArr hr2
          omega
        · rw [mapLookup_insert_ne _ _ _ _ ha2o] at h2
          have ⟨_, _, _, hlt⟩ := hwf.flat_buf_matches h2 hr2
          omega
    · rw [mapLookup_insert_ne _ _ _ _ ha1] at h1
      by_cases ha2 : a2 = h.nextArrAddr
      · subst ha2
        rw [mapLookup_insert_eq] at h2; cases h2
        simp only at hr2; cases hr2
        by_cases ha1o : a1 = arrPtr
        · subst ha1o
          rw [mapLookup_insert_eq] at h1; cases h1
          have ⟨_, _, _, hlt⟩ := hwf.flat_buf_matches hArr hr1
          omega
        · rw [mapLookup_insert_ne _ _ _ _ ha1o] at h1
          have ⟨_, _, _, hlt⟩ := hwf.flat_buf_matches h1 hr1
          omega
      · rw [mapLookup_insert_ne _ _ _ _ ha2] at h2
        by_cases ha1o : a1 = arrPtr
        · subst ha1o
          rw [mapLookup_insert_eq] at h1; cases h1
          by_cases ha2o : a2 = a1
          · exact ha2o.symm
          · rw [mapLookup_insert_ne _ _ _ _ ha2o] at h2
            exact hwf.buf_disjoint a1 a2 obj o2 bp1 bp2 c1 c2 hArr h2 hr1 hr2 hbp
        · rw [mapLookup_insert_ne _ _ _ _ ha1o] at h1
          by_cases ha2o : a2 = arrPtr
          · subst ha2o
            rw [mapLookup_insert_eq] at h2; cases h2
            exact hwf.buf_disjoint a1 a2 o1 obj bp1 bp2 c1 c2 h1 hArr hr1 hr2 hbp
          · rw [mapLookup_insert_ne _ _ _ _ ha2o] at h2
            exact hwf.buf_disjoint a1 a2 o1 o2 bp1 bp2 c1 c2 h1 h2 hr1 hr2 hbp

/-- Helper: `inPlaceFlatWrite` preserves `HeapWF` (relies critically on `BufDisjoint`!). -/
theorem inPlaceFlatWrite_preserves_wf {h : Heap} (hwf : HeapWF h)
    {arrPtr : Nat} {obj : ArrObj} {bp cap idx : Nat} {ety : S1ElemTy} {valW : Int}
    (hArr : h.getArr arrPtr = some obj)
    (hRepr : obj.repr = .flat bp cap) :
    HeapWF (inPlaceFlatWrite h arrPtr obj bp idx ety valW) := by
  have hBaseWF : HeapWF ((h.setArr arrPtr { obj with elems := listSet obj.elems idx valW }).setBuf
      bp (listSet obj.elems idx valW)) := by
    have hOrigCo := hwf.obj_coherent arrPtr obj hArr
    have ⟨_, hCap, hBpPos, hBpLt⟩ := hwf.flat_buf_matches hArr hRepr
    have hArrNeZero : arrPtr ≠ 0 := by
      intro h0; subst h0; rw [hwf.null_unmapped] at hArr; cases hArr
    refine {
      null_unmapped := ?_
      nextArr_pos := hwf.nextArr_pos
      nextArr_fresh := ?_
      nextBuf_pos := hwf.nextBuf_pos
      nextBuf_fresh := ?_
      obj_coherent := ?_
      buf_disjoint := ?_
    }
    · simp only [Heap.getArr, Heap.setArr, Heap.setBuf]
      rw [mapLookup_insert_ne _ _ _ _ (Ne.symm hArrNeZero)]
      exact hwf.null_unmapped
    · intro a ha
      simp only [Heap.setArr, Heap.setBuf] at ha
      have hne : a ≠ arrPtr := by have := hOrigCo.1; omega
      simp only [Heap.getArr, Heap.setArr, Heap.setBuf]
      rw [mapLookup_insert_ne _ _ _ _ hne]
      exact hwf.nextArr_fresh a ha
    · intro bp' hbp'
      simp only [Heap.setArr, Heap.setBuf] at hbp'
      have hne : bp' ≠ bp := by omega
      simp only [Heap.getBuf, Heap.setArr, Heap.setBuf]
      rw [mapLookup_insert_ne _ _ _ _ hne]
      exact hwf.nextBuf_fresh bp' hbp'
    · intro a o hao
      simp only [Heap.getArr, Heap.setArr, Heap.setBuf] at hao
      by_cases ha : a = arrPtr
      · subst ha
        rw [mapLookup_insert_eq] at hao; cases hao
        refine ⟨hOrigCo.1, by rw [listSet_length]; exact hOrigCo.2.1, hOrigCo.2.2.1, hOrigCo.2.2.2.1, ?_⟩
        rw [hRepr]
        refine ⟨hBpPos, hBpLt, hCap, ?_⟩
        simp only [Heap.getBuf, Heap.setBuf, mapLookup_insert_eq]
      · rw [mapLookup_insert_ne _ _ _ _ ha] at hao
        have hc := hwf.obj_coherent a o hao
        refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, ?_⟩
        cases hro : o.repr with
        | trie d => trivial
        | flat bp' cap' =>
          have ⟨hBuf', hCap', hPos', hLt'⟩ := hwf.flat_buf_matches hao hro
          have hBpNe : bp' ≠ bp := by
            intro heq
            exact ha (hwf.buf_disjoint a arrPtr o obj bp' bp cap' cap hao hArr hro hRepr heq)
          refine ⟨hPos', hLt', hCap', ?_⟩
          simp only [Heap.getBuf, Heap.setBuf]
          rw [mapLookup_insert_ne _ _ _ _ hBpNe]
          exact hBuf'
    · intro a1 a2 o1 o2 bp1 bp2 c1 c2 h1 h2 hr1 hr2 hbp
      simp only [Heap.getArr, Heap.setArr, Heap.setBuf] at h1 h2
      by_cases ha1 : a1 = arrPtr
      · subst ha1
        rw [mapLookup_insert_eq] at h1; cases h1
        by_cases ha2 : a2 = a1
        · exact ha2.symm
        · rw [mapLookup_insert_ne _ _ _ _ ha2] at h2
          exact hwf.buf_disjoint a1 a2 obj o2 bp1 bp2 c1 c2 hArr h2 hr1 hr2 hbp
      · rw [mapLookup_insert_ne _ _ _ _ ha1] at h1
        by_cases ha2 : a2 = arrPtr
        · subst ha2
          rw [mapLookup_insert_eq] at h2; cases h2
          exact hwf.buf_disjoint a1 a2 o1 obj bp1 bp2 c1 c2 h1 hArr hr1 hr2 hbp
        · rw [mapLookup_insert_ne _ _ _ _ ha2] at h2
          exact hwf.buf_disjoint a1 a2 o1 o2 bp1 bp2 c1 c2 h1 h2 hr1 hr2 hbp
  unfold inPlaceFlatWrite
  dsimp only
  cases ety with
  | tInt => exact intDropGuard_preserves_wf hBaseWF _
  | tF64 => exact hBaseWF
  | tBoxed => exact hBaseWF

/-- Helper: `inPlaceTrieWrite` preserves `HeapWF`. -/
theorem inPlaceTrieWrite_preserves_wf {h : Heap} (hwf : HeapWF h)
    {arrPtr : Nat} {obj : ArrObj} {d idx : Nat} {ety : S1ElemTy} {valW : Int}
    (hArr : h.getArr arrPtr = some obj)
    (hRepr : obj.repr = .trie d) :
    HeapWF (inPlaceTrieWrite h arrPtr obj idx ety valW) := by
  have hBaseWF : HeapWF (h.setArr arrPtr { obj with elems := listSet obj.elems idx valW }) := by
    have hOrigCo := hwf.obj_coherent arrPtr obj hArr
    have hArrNeZero : arrPtr ≠ 0 := by
      intro h0; subst h0; rw [hwf.null_unmapped] at hArr; cases hArr
    refine {
      null_unmapped := ?_
      nextArr_pos := hwf.nextArr_pos
      nextArr_fresh := ?_
      nextBuf_pos := hwf.nextBuf_pos
      nextBuf_fresh := hwf.nextBuf_fresh
      obj_coherent := ?_
      buf_disjoint := ?_
    }
    · simp only [Heap.getArr, Heap.setArr]
      rw [mapLookup_insert_ne _ _ _ _ (Ne.symm hArrNeZero)]
      exact hwf.null_unmapped
    · intro a ha
      simp only [Heap.setArr] at ha
      have hne : a ≠ arrPtr := by have := hOrigCo.1; omega
      simp only [Heap.getArr, Heap.setArr]
      rw [mapLookup_insert_ne _ _ _ _ hne]
      exact hwf.nextArr_fresh a ha
    · intro a o hao
      simp only [Heap.getArr, Heap.setArr] at hao
      by_cases ha : a = arrPtr
      · subst ha
        rw [mapLookup_insert_eq] at hao; cases hao
        refine ⟨hOrigCo.1, by rw [listSet_length]; exact hOrigCo.2.1, hOrigCo.2.2.1, hOrigCo.2.2.2.1, ?_⟩
        rw [hRepr]; trivial
      · rw [mapLookup_insert_ne _ _ _ _ ha] at hao
        exact hwf.obj_coherent a o hao
    · intro a1 a2 o1 o2 bp1 bp2 c1 c2 h1 h2 hr1 hr2 hbp
      simp only [Heap.getArr, Heap.setArr] at h1 h2
      by_cases ha1 : a1 = arrPtr
      · subst ha1
        rw [mapLookup_insert_eq] at h1; cases h1
        rw [hRepr] at hr1; cases hr1
      · rw [mapLookup_insert_ne _ _ _ _ ha1] at h1
        by_cases ha2 : a2 = arrPtr
        · subst ha2
          rw [mapLookup_insert_eq] at h2; cases h2
          rw [hRepr] at hr2; cases hr2
        · rw [mapLookup_insert_ne _ _ _ _ ha2] at h2
          exact hwf.buf_disjoint a1 a2 o1 o2 bp1 bp2 c1 c2 h1 h2 hr1 hr2 hbp
  unfold inPlaceTrieWrite
  dsimp only
  cases ety with
  | tInt => exact intDropGuard_preserves_wf hBaseWF _
  | tF64 => exact hBaseWF
  | tBoxed => exact hBaseWF

/-- `specArrSetChecked` preserves `HeapWF`. -/
theorem specArrSetChecked_preserves_wf {h : Heap} (hwf : HeapWF h)
    (arrPtr : Nat) (ety : S1ElemTy) (idx valW tOob : Int) :
    HeapWF (specArrSetChecked h arrPtr ety idx valW tOob).2.2 := by
  unfold specArrSetChecked
  split
  · exact hwf
  · cases hArr : h.getArr arrPtr with
    | none => exact hwf
    | some obj =>
      dsimp only
      split
      · cases hUniq : isUniqueRc obj.rc with
        | true =>
          simp only [↓reduceIte]
          cases hRepr : obj.repr with
          | flat bp cap => exact inPlaceFlatWrite_preserves_wf hwf hArr hRepr
          | trie d => exact inPlaceTrieWrite_preserves_wf hwf hArr hRepr
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact cowAllocFlat_preserves_wf hwf hArr hUniq
      · exact hwf

/-- Main soundness theorem for `emit_fast_flat_arr_set`:
    under `HeapWF h`, the lowered unique-owner fast-path + COW slow-path sequence produces
    the exact same `(tag, outPtr, heap)` as `specArrSetChecked` for ALL inputs! -/
theorem lowerFastFlatArrSet_sound (cryptosafe : Bool) {h : Heap} (hwf : HeapWF h)
    (arrPtr : Nat) (ety : S1ElemTy) (idx : Int) (valSrc : StoreWordSrc) (tOob : Int) :
    let r := lowerFastFlatArrSet cryptosafe h arrPtr ety idx valSrc tOob
    (r.tag, r.outPtr, r.heap) = specArrSetChecked h arrPtr ety idx (evalStoreWord valSrc) tOob := by
  dsimp only [lowerFastFlatArrSet]
  by_cases hGate : (cryptosafe || !elemIsFastScalar ety) = true
  · simp [hGate]
  · simp only [hGate, Bool.false_eq_true, ↓reduceIte]
    by_cases hZero : (arrPtr == 0) = true
    · simp [hZero]
    · simp only [hZero, Bool.false_eq_true, ↓reduceIte]
      cases hArr : h.getArr arrPtr with
      | none => simp
      | some obj =>
        simp only
        by_cases hFlatNoRc : isFlatNonRcMeta obj.metaWord = true
        · simp only [hFlatNoRc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hUniq : isUniqueRc obj.rc = true
          · simp only [hUniq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases hBnd : unsignedIdxInBounds idx obj.len = true
            · simp only [hBnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hFlat := isFlatNonRcMeta_implies_hasFlat obj.metaWord hFlatNoRc
              obtain ⟨bp, cap, hRepr⟩ := hwf.flat_meta_implies_flat_repr hArr hFlat
              simp only [hRepr, specArrSetChecked, hZero, hArr, hBnd, hUniq, Bool.false_eq_true, ↓reduceIte]
              cases hPeel : (match ety with | .tF64 => peelF64BitsSrc false valSrc | _ => none) with
              | none => rfl
              | some fv =>
                cases ety with
                | tF64 =>
                  have hEq : f64ToBits fv = evalStoreWord valSrc := peelF64BitsSrc_sound false valSrc fv hPeel
                  simp [hEq]
                | tInt => simp at hPeel
                | tBoxed => simp at hPeel
            · have hBndF : unsignedIdxInBounds idx obj.len = false := by
                cases hb : unsignedIdxInBounds idx obj.len <;> simp_all
              simp [hBndF]
          · have hUniqF : isUniqueRc obj.rc = false := by
              cases hu : isUniqueRc obj.rc <;> simp_all
            simp [hUniqF]
        · have hFlatF : isFlatNonRcMeta obj.metaWord = false := by
            cases hf : isFlatNonRcMeta obj.metaWord <;> simp_all
          simp [hFlatF]

/-- `lowerFastFlatArrSet` preserves `HeapWF`. -/
theorem lowerFastFlatArrSet_preserves_wf (cryptosafe : Bool) {h : Heap} (hwf : HeapWF h)
    (arrPtr : Nat) (ety : S1ElemTy) (idx : Int) (valSrc : StoreWordSrc) (tOob : Int) :
    HeapWF (lowerFastFlatArrSet cryptosafe h arrPtr ety idx valSrc tOob).heap := by
  have hEq := lowerFastFlatArrSet_sound cryptosafe hwf arrPtr ety idx valSrc tOob
  have hHeap : (lowerFastFlatArrSet cryptosafe h arrPtr ety idx valSrc tOob).heap =
      (specArrSetChecked h arrPtr ety idx (evalStoreWord valSrc) tOob).2.2 :=
    congrArg (fun p => p.2.2) hEq
  rw [hHeap]
  exact specArrSetChecked_preserves_wf hwf arrPtr ety idx (evalStoreWord valSrc) tOob

/-- Unique-owner in-place zero-allocation guarantee:
    outside `@cryptosafe`, for scalar `ety`, non-null flat non-RC array with `rc == 1`,
    and in-bounds index, `lowerFastFlatArrSet` mutates in-place with `rtCalls = 0`,
    `allocs = 0`, `outPtr = arrPtr`, `usedFastPath = true`, and writes `evalStoreWord valSrc`. -/
theorem lowerFastFlatArrSet_unique_inplace_zero_alloc {h : Heap} (hwf : HeapWF h)
    {arrPtr : Nat} {obj : ArrObj} {ety : S1ElemTy} {idx tOob : Int} {valSrc : StoreWordSrc}
    (hScalar : elemIsFastScalar ety = true)
    (hArr : h.getArr arrPtr = some obj)
    (hFlatNoRc : isFlatNonRcMeta obj.metaWord = true)
    (hUniq : obj.rc = .live 1)
    (hBnd : unsignedIdxInBounds idx obj.len = true) :
    let r := lowerFastFlatArrSet false h arrPtr ety idx valSrc tOob
    r.tag = 0 ∧ r.outPtr = arrPtr ∧ r.rtCalls = 0 ∧ r.allocs = 0 ∧ r.usedFastPath = true ∧
    (∃ obj', r.heap.getArr arrPtr = some obj' ∧
      listGet obj'.elems idx.toNat = some (evalStoreWord valSrc)) := by
  have hNz : (arrPtr == 0) = false := by
    have hne : arrPtr ≠ 0 := by intro h0; subst h0; rw [hwf.null_unmapped] at hArr; cases hArr
    simp [hne]
  have hUniqB : isUniqueRc obj.rc = true := (isUniqueRc_iff_live_one obj.rc).mpr hUniq
  have hFlat := isFlatNonRcMeta_implies_hasFlat obj.metaWord hFlatNoRc
  obtain ⟨bp, cap, hRepr⟩ := hwf.flat_meta_implies_flat_repr hArr hFlat
  have hLen : obj.elems.length = obj.len := (hwf.obj_coherent arrPtr obj hArr).2.1
  have hLt : idx.toNat < obj.elems.length := by
    rw [hLen]; exact ((unsignedIdxInBounds_iff idx obj.len).mp hBnd).2
  have hStoreEq :
      (match (match ety with | .tF64 => peelF64BitsSrc false valSrc | _ => none) with
       | some fv => f64ToBits fv
       | none => evalStoreWord valSrc) = evalStoreWord valSrc := by
    cases hPeel : (match ety with | .tF64 => peelF64BitsSrc false valSrc | _ => none) with
    | none => rfl
    | some fv =>
      cases ety with
      | tF64 => exact peelF64BitsSrc_sound false valSrc fv hPeel
      | tInt => simp at hPeel
      | tBoxed => simp at hPeel
  dsimp only [lowerFastFlatArrSet]
  simp only [Bool.false_or, hScalar, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
             hNz, hArr, hFlatNoRc, hUniqB, hBnd, hRepr, hStoreEq]
  refine ⟨trivial, trivial, trivial, trivial, trivial, ⟨{ obj with elems := listSet obj.elems idx.toNat (evalStoreWord valSrc) }, ?_, ?_⟩⟩
  · unfold inPlaceFlatWrite
    cases ety with
    | tInt =>
      rw [intDropGuard_preserves_arrs]
      simp [Heap.getArr, Heap.setArr, Heap.setBuf, mapLookup_insert_eq]
    | tF64 =>
      simp [Heap.getArr, Heap.setArr, Heap.setBuf, mapLookup_insert_eq]
    | tBoxed =>
      simp [Heap.getArr, Heap.setArr, Heap.setBuf, mapLookup_insert_eq]
  · exact listGet_listSet_eq obj.elems idx.toNat (evalStoreWord valSrc) hLt

/-- Shared COW alias preservation guarantee:
    when `obj.rc` is shared (`rc ≠ .live 1`, i.e., `rc ≥ 2` or `.immortal`) and `idx` is in-bounds:
    1. `outPtr ≠ arrPtr` (fresh allocation)
    2. Original `arrPtr` keeps its exact original `elems` (zero aliasing corruption!)
    3. New `outPtr` has `rc = .live 1`, `isFlatNonRcMeta = true`, updated `elems[idx] = valW`,
       and unchanged `elems[j]` for all `j ≠ idx`. -/
theorem lowerFastFlatArrSet_shared_cow_preserves_alias (cryptosafe : Bool) {h : Heap} (hwf : HeapWF h)
    {arrPtr : Nat} {obj : ArrObj} {ety : S1ElemTy} {idx tOob : Int} {valSrc : StoreWordSrc}
    (hArr : h.getArr arrPtr = some obj)
    (hShared : isUniqueRc obj.rc = false)
    (hBnd : unsignedIdxInBounds idx obj.len = true) :
    let r := lowerFastFlatArrSet cryptosafe h arrPtr ety idx valSrc tOob
    r.tag = 0 ∧ r.outPtr ≠ arrPtr ∧
    (∃ origObj', r.heap.getArr arrPtr = some origObj' ∧ origObj'.elems = obj.elems) ∧
    (∃ newObj, r.heap.getArr r.outPtr = some newObj ∧
      newObj.rc = .live 1 ∧
      isFlatNonRcMeta newObj.metaWord = true ∧
      newObj.len = obj.len ∧
      listGet newObj.elems idx.toNat = some (evalStoreWord valSrc) ∧
      ∀ j, j ≠ idx.toNat → listGet newObj.elems j = listGet obj.elems j) := by
  have hEq := lowerFastFlatArrSet_sound cryptosafe hwf arrPtr ety idx valSrc tOob
  have hNz : (arrPtr == 0) = false := by
    have hne : arrPtr ≠ 0 := by intro h0; subst h0; rw [hwf.null_unmapped] at hArr; cases hArr
    simp [hne]
  have hSpec : specArrSetChecked h arrPtr ety idx (evalStoreWord valSrc) tOob =
      (0, (cowAllocFlat h arrPtr obj idx.toNat (evalStoreWord valSrc)).1,
          (cowAllocFlat h arrPtr obj idx.toNat (evalStoreWord valSrc)).2) := by
    simp [specArrSetChecked, hNz, hArr, hBnd, hShared]
  rw [hSpec] at hEq
  have hTag : (lowerFastFlatArrSet cryptosafe h arrPtr ety idx valSrc tOob).tag = 0 :=
    congrArg Prod.fst hEq
  have hOut : (lowerFastFlatArrSet cryptosafe h arrPtr ety idx valSrc tOob).outPtr = h.nextArrAddr :=
    congrArg (fun p => p.2.1) hEq
  have hHeap : (lowerFastFlatArrSet cryptosafe h arrPtr ety idx valSrc tOob).heap =
      (cowAllocFlat h arrPtr obj idx.toNat (evalStoreWord valSrc)).2 :=
    congrArg (fun p => p.2.2) hEq
  have hArrLt : arrPtr < h.nextArrAddr := (hwf.obj_coherent arrPtr obj hArr).1
  have hNe : h.nextArrAddr ≠ arrPtr := Nat.ne_of_gt hArrLt
  have hLen : obj.elems.length = obj.len := (hwf.obj_coherent arrPtr obj hArr).2.1
  have hLt : idx.toNat < obj.elems.length := by
    rw [hLen]; exact ((unsignedIdxInBounds_iff idx obj.len).mp hBnd).2
  refine ⟨hTag, by rw [hOut]; exact hNe, ?_, ?_⟩
  · refine ⟨{ obj with rc := decRcState obj.rc }, ?_, rfl⟩
    rw [hHeap]
    simp only [cowAllocFlat, Heap.getArr, Heap.setArr, Heap.setBuf]
    rw [mapLookup_insert_ne _ _ _ _ (Ne.symm hNe), mapLookup_insert_eq]
  · refine ⟨{ metaWord := FLAT_SCALAR_EXACT_META, rc := .live 1, len := obj.len,
              repr := .flat h.nextBufAddr obj.len,
              elems := listSet obj.elems idx.toNat (evalStoreWord valSrc) }, ?_, rfl,
            flatScalarExactMeta_isFlatNonRc, rfl,
            listGet_listSet_eq obj.elems idx.toNat (evalStoreWord valSrc) hLt,
            fun j hj => listGet_listSet_ne obj.elems idx.toNat j (evalStoreWord valSrc) hj⟩
    rw [hHeap, hOut]
    simp only [cowAllocFlat, Heap.getArr, Heap.setArr, Heap.setBuf, mapLookup_insert_eq]

/-- `elem_rc` bit protection: if `hasElemRcMetaBit obj.metaWord = true`, `lowerFastFlatArrSet`
    ALWAYS takes the slow runtime path (`usedFastPath = false`, `rtCalls = 1`), even when the
    array is flat and uniquely owned (`rc == 1`). -/
theorem lowerFastFlatArrSet_elem_rc_forces_slow (cryptosafe : Bool) {h : Heap} (hwf : HeapWF h)
    {arrPtr : Nat} {obj : ArrObj} {ety : S1ElemTy} {idx tOob : Int} {valSrc : StoreWordSrc}
    (hArr : h.getArr arrPtr = some obj)
    (hElemRc : hasElemRcMetaBit obj.metaWord = true) :
    let r := lowerFastFlatArrSet cryptosafe h arrPtr ety idx valSrc tOob
    r.usedFastPath = false ∧ r.rtCalls = 1 := by
  have hNotFlatNoRc : isFlatNonRcMeta obj.metaWord = false := by
    cases hfn : isFlatNonRcMeta obj.metaWord with
    | false => rfl
    | true =>
      have hNoRc := isFlatNonRcMeta_implies_noElemRc obj.metaWord hfn
      rw [hElemRc] at hNoRc; cases hNoRc
  have hNz : (arrPtr == 0) = false := by
    have hne : arrPtr ≠ 0 := by intro h0; subst h0; rw [hwf.null_unmapped] at hArr; cases hArr
    simp [hne]
  dsimp only [lowerFastFlatArrSet]
  by_cases hGate : (cryptosafe || !elemIsFastScalar ety) = true
  · simp [hGate]
  · simp [hGate, hNz, hArr, hNotFlatNoRc]

/-- Frame preservation: mutating `arrPtr` via `lowerFastFlatArrSet` NEVER alters any other
    existing array `other ≠ arrPtr` (`other < h.nextArrAddr`) in the heap! -/
theorem lowerFastFlatArrSet_frame_other_arr (cryptosafe : Bool) {h : Heap} (hwf : HeapWF h)
    (arrPtr other : Nat) (ety : S1ElemTy) (idx : Int) (valSrc : StoreWordSrc) (tOob : Int)
    (hNe : other ≠ arrPtr) (hLt : other < h.nextArrAddr) :
    (lowerFastFlatArrSet cryptosafe h arrPtr ety idx valSrc tOob).heap.getArr other =
      h.getArr other := by
  have hHeap : (lowerFastFlatArrSet cryptosafe h arrPtr ety idx valSrc tOob).heap =
      (specArrSetChecked h arrPtr ety idx (evalStoreWord valSrc) tOob).2.2 :=
    congrArg (fun p => p.2.2) (lowerFastFlatArrSet_sound cryptosafe hwf arrPtr ety idx valSrc tOob)
  rw [hHeap]
  unfold specArrSetChecked
  split
  · rfl
  · cases hArr : h.getArr arrPtr with
    | none => rfl
    | some obj =>
      dsimp only
      split
      · cases hUniq : isUniqueRc obj.rc with
        | true =>
          simp only [↓reduceIte]
          cases obj.repr with
          | flat bp cap =>
            unfold inPlaceFlatWrite
            cases ety with
            | tInt =>
              rw [intDropGuard_preserves_arrs]
              simp only [Heap.getArr, Heap.setArr, Heap.setBuf]
              exact mapLookup_insert_ne _ _ _ _ hNe
            | tF64 =>
              simp only [Heap.getArr, Heap.setArr, Heap.setBuf]
              exact mapLookup_insert_ne _ _ _ _ hNe
            | tBoxed =>
              simp only [Heap.getArr, Heap.setArr, Heap.setBuf]
              exact mapLookup_insert_ne _ _ _ _ hNe
          | trie d =>
            unfold inPlaceTrieWrite
            cases ety with
            | tInt =>
              rw [intDropGuard_preserves_arrs]
              simp only [Heap.getArr, Heap.setArr]
              exact mapLookup_insert_ne _ _ _ _ hNe
            | tF64 =>
              simp only [Heap.getArr, Heap.setArr]
              exact mapLookup_insert_ne _ _ _ _ hNe
            | tBoxed =>
              simp only [Heap.getArr, Heap.setArr]
              exact mapLookup_insert_ne _ _ _ _ hNe
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, cowAllocFlat, Heap.getArr, Heap.setArr, Heap.setBuf]
          have hNeNew : other ≠ h.nextArrAddr := Nat.ne_of_lt hLt
          rw [mapLookup_insert_ne _ _ _ _ hNeNew]
          exact mapLookup_insert_ne _ _ _ _ hNe
      · rfl

/-- Exact BigInt RC drop accounting on unique in-place `#int` overwrite:
    `oldW`'s BigInt RC decreases by 1 iff `h.bigintActive = true`. -/
theorem lowerFastFlatArrSet_int_rc_drop_on_inplace (cryptosafe : Bool) {h : Heap} (hwf : HeapWF h)
    {arrPtr : Nat} {obj : ArrObj} {idx tOob oldW : Int} {valSrc : StoreWordSrc}
    (hArr : h.getArr arrPtr = some obj)
    (hUniq : obj.rc = .live 1)
    (hBnd : unsignedIdxInBounds idx obj.len = true)
    (hOld : listGet obj.elems idx.toNat = some oldW) :
    (lowerFastFlatArrSet cryptosafe h arrPtr .tInt idx valSrc tOob).heap.getBigIntRc oldW =
      if h.bigintActive then h.getBigIntRc oldW - 1 else h.getBigIntRc oldW := by
  have hHeap : (lowerFastFlatArrSet cryptosafe h arrPtr .tInt idx valSrc tOob).heap =
      (specArrSetChecked h arrPtr .tInt idx (evalStoreWord valSrc) tOob).2.2 :=
    congrArg (fun p => p.2.2) (lowerFastFlatArrSet_sound cryptosafe hwf arrPtr .tInt idx valSrc tOob)
  have hNz : (arrPtr == 0) = false := by
    have hne : arrPtr ≠ 0 := by intro h0; subst h0; rw [hwf.null_unmapped] at hArr; cases hArr
    simp [hne]
  have hUniqB : isUniqueRc obj.rc = true := (isUniqueRc_iff_live_one obj.rc).mpr hUniq
  rw [hHeap]
  simp only [specArrSetChecked, hNz, hArr, hBnd, hUniqB, Bool.false_eq_true, ↓reduceIte]
  cases obj.repr with
  | flat bp cap =>
    unfold inPlaceFlatWrite
    simp only [hOld, Option.getD_some]
    exact intDropGuard_rc_eq _ oldW
  | trie d =>
    unfold inPlaceTrieWrite
    simp only [hOld, Option.getD_some]
    exact intDropGuard_rc_eq _ oldW

/-- Bit-exactness of `peel_f64_bits_src` on `#f64` stores:
    storing `.fromF64Op fv` or `.fromF64Call fv` produces the exact same `(tag, outPtr, heap)`
    as storing `.rawWord (f64ToBits fv)`. -/
theorem lowerFastFlatArrSet_peeled_f64_bit_exact (cryptosafe : Bool) {h : Heap} (hwf : HeapWF h)
    (arrPtr : Nat) (idx tOob : Int) (fv : F64Bits) :
    let rOp := lowerFastFlatArrSet cryptosafe h arrPtr .tF64 idx (.fromF64Op fv) tOob
    let rCall := lowerFastFlatArrSet cryptosafe h arrPtr .tF64 idx (.fromF64Call fv) tOob
    let rRaw := lowerFastFlatArrSet cryptosafe h arrPtr .tF64 idx (.rawWord (f64ToBits fv)) tOob
    (rOp.tag, rOp.outPtr, rOp.heap) = (rRaw.tag, rRaw.outPtr, rRaw.heap) ∧
    (rCall.tag, rCall.outPtr, rCall.heap) = (rRaw.tag, rRaw.outPtr, rRaw.heap) := by
  constructor
  · rw [lowerFastFlatArrSet_sound cryptosafe hwf, lowerFastFlatArrSet_sound cryptosafe hwf]
    rfl
  · rw [lowerFastFlatArrSet_sound cryptosafe hwf, lowerFastFlatArrSet_sound cryptosafe hwf]
    rfl

/-! ============================================================================
    Part 6: Counted Numeric Loop Simulation, `ArrIdxProof`, & Amortized Single-COW Bound
    ============================================================================ -/

/-- Mirrors `struct ArrIdxProof` in `lower_arr_fast.zed` (lines 52–58). -/
structure ArrIdxProof where
  provedInBounds : Bool
  arrVreg : Int
  idxVreg : Int
  stepIsOne : Bool
  upperIsLen : Bool
  deriving DecidableEq, Repr

/-- Mirrors `arr_idx_is_proved` in `lower_arr_fast.zed` (lines 75–81). -/
def arrIdxIsProved (pf : ArrIdxProof) (arrVreg idxVreg : Int) : Bool :=
  pf.provedInBounds && pf.stepIsOne && pf.upperIsLen &&
  decide (0 ≤ arrVreg) && decide (0 ≤ idxVreg) &&
  (pf.arrVreg == arrVreg) && (pf.idxVreg == idxVreg)

/-- Mirrors `arr_idx_proof_proved` in `lower_arr_fast.zed` (line 69). -/
def mkArrIdxProofProved (arrVreg idxVreg : Int) : ArrIdxProof :=
  ⟨true, arrVreg, idxVreg, true, true⟩

/-- Mirrors `arr_idx_proof_dynamic` in `lower_arr_fast.zed` (line 72). -/
def mkArrIdxProofDynamic (arrVreg idxVreg : Int) : ArrIdxProof :=
  ⟨false, arrVreg, idxVreg, false, false⟩

theorem arrIdxIsProved_dynamic_false (a i a' i' : Int) :
    arrIdxIsProved (mkArrIdxProofDynamic a i) a' i' = false := by
  simp [arrIdxIsProved, mkArrIdxProofDynamic]

theorem arrIdxIsProved_proved_iff (a i : Int) :
    arrIdxIsProved (mkArrIdxProofProved a i) a i = true ↔ (0 ≤ a ∧ 0 ≤ i) := by
  simp [arrIdxIsProved, mkArrIdxProofProved]

/-- Soundness invariant linking a static `ArrIdxProof` to the runtime heap:
    whenever `arrIdxIsProved pf arrVreg idxVreg = true`, `arrPtr` points to a live flat
    array and `idx` is strictly in-bounds (`0 ≤ idx ∧ idx.toNat < obj.len`). -/
def ArrIdxProofValid (h : Heap) (pf : ArrIdxProof) (arrVreg idxVreg : Int)
    (arrPtr : Nat) (idx : Int) : Prop :=
  arrIdxIsProved pf arrVreg idxVreg = true →
    ∃ obj bp cap, h.getArr arrPtr = some obj ∧
      obj.repr = .flat bp cap ∧
      unsignedIdxInBounds idx obj.len = true

/-- Lowered `emit_fast_arr_get_scalar` (`lower_arr_fast.zed` lines 164–186):
    direct unboxed load when `fastArrAllowed` and `arrIdxIsProved`, else guarded `s1_arr_get`. -/
def lowerFastArrGetScalar (cryptosafe : Bool) (h : Heap) (arrPtr : Nat)
    (ety : S1ElemTy) (idx : Int) (pf : ArrIdxProof) (arrVreg idxVreg tOob : Int) : Int × Heap :=
  if fastArrAllowed cryptosafe ety && arrIdxIsProved pf arrVreg idxVreg then
    match h.getArr arrPtr with
    | some obj =>
      match obj.repr with
      | .flat bp _ =>
        match h.getBuf bp with
        | some buf =>
          match listGet buf idx.toNat with
          | some v =>
            match ety with
            | .tF64 => (f64ToBits (f64FromBits v), h)
            | .tInt => (v, intDupGuard h v)
            | .tBoxed => (v, h)
          | none =>
            let (_, v, h') := specArrGetChecked h arrPtr ety idx tOob
            (v, h')
        | none =>
          let (_, v, h') := specArrGetChecked h arrPtr ety idx tOob
          (v, h')
      | .trie _ =>
        let (_, v, h') := specArrGetChecked h arrPtr ety idx tOob
        (v, h')
    | none =>
      let (_, v, h') := specArrGetChecked h arrPtr ety idx tOob
      (v, h')
  else
    let (_, v, h') := specArrGetChecked h arrPtr ety idx tOob
    (v, h')

/-- Soundness of `emit_fast_arr_get_scalar`: matches `specArrGetChecked` value and heap
    whenever `ArrIdxProofValid` holds and `HeapWF h`. -/
theorem lowerFastArrGetScalar_sound (cryptosafe : Bool) {h : Heap} (hwf : HeapWF h)
    (arrPtr : Nat) (ety : S1ElemTy) (idx : Int) (pf : ArrIdxProof) (arrVreg idxVreg tOob : Int)
    (hPf : ArrIdxProofValid h pf arrVreg idxVreg arrPtr idx) :
    lowerFastArrGetScalar cryptosafe h arrPtr ety idx pf arrVreg idxVreg tOob =
      let (_, v, h') := specArrGetChecked h arrPtr ety idx tOob
      (v, h') := by
  unfold lowerFastArrGetScalar
  by_cases hCond : (fastArrAllowed cryptosafe ety && arrIdxIsProved pf arrVreg idxVreg) = true
  · simp only [hCond, ↓reduceIte]
    have hPfTrue : arrIdxIsProved pf arrVreg idxVreg = true := (Bool.and_eq_true _ _).mp hCond |>.2
    obtain ⟨obj, bp, cap, hArr, hRepr, hBnd⟩ := hPf hPfTrue
    have ⟨hBuf, _, _, _⟩ := hwf.flat_buf_matches hArr hRepr
    have hNz : (arrPtr == 0) = false := by
      have hne : arrPtr ≠ 0 := by intro h0; subst h0; rw [hwf.null_unmapped] at hArr; cases hArr
      simp [hne]
    have hLen : obj.elems.length = obj.len := (hwf.obj_coherent arrPtr obj hArr).2.1
    have hLt : idx.toNat < obj.elems.length := by
      rw [hLen]; exact ((unsignedIdxInBounds_iff idx obj.len).mp hBnd).2
    obtain ⟨v, hv⟩ := (listGet_some_iff obj.elems idx.toNat).mpr hLt
    cases ety with
    | tInt => simp [hArr, hRepr, hBuf, hv, specArrGetChecked, hNz, hBnd]
    | tF64 => simp [hArr, hRepr, hBuf, hv, specArrGetChecked, hNz, hBnd, f64ToBits, f64FromBits]
    | tBoxed => simp [hArr, hRepr, hBuf, hv, specArrGetChecked, hNz, hBnd]
  · simp [hCond]

/-- Counted numeric read-fold loop (spec): for `steps` iterations starting at index `start`,
    accumulates `acc := acc + (src[start + i] else #outOfBounds -> defaultVal)`. -/
def runReadFoldSpec (h : Heap) (srcPtr : Nat) (ety : S1ElemTy)
    (start : Int) (steps : Nat) (acc defaultVal tOob : Int) : Int × Heap :=
  match steps with
  | 0 => (acc, h)
  | k + 1 =>
    let (v, h1) := specArrGetOrDefault h srcPtr ety start defaultVal tOob
    runReadFoldSpec h1 srcPtr ety (start + 1) k (acc + v) defaultVal tOob

/-- Counted numeric read-fold loop (lowered): uses `lowerFastFlatArrGetOrDefault` on every step. -/
def runReadFoldLowered (cryptosafe : Bool) (h : Heap) (srcPtr : Nat) (ety : S1ElemTy)
    (start : Int) (steps : Nat) (acc defaultVal tOob : Int) : Int × Heap × Nat :=
  match steps with
  | 0 => (acc, h, 0)
  | k + 1 =>
    let r := lowerFastFlatArrGetOrDefault cryptosafe h srcPtr ety start defaultVal tOob
    let (acc', h', calls) := runReadFoldLowered cryptosafe r.heap srcPtr ety (start + 1) k
      (acc + r.val) defaultVal tOob
    (acc', h', r.rtCalls + calls)

/-- Inductive multi-step simulation theorem for counted numeric read-fold loops:
    across arbitrary `steps`, `runReadFoldLowered` produces the exact same `(acc, heap)`
    as `runReadFoldSpec` and preserves `HeapWF`. -/
theorem runReadFoldLowered_sound (cryptosafe : Bool) (steps : Nat) :
    ∀ {h : Heap}, HeapWF h →
    ∀ (srcPtr : Nat) (ety : S1ElemTy) (start acc defaultVal tOob : Int),
    tOob ≠ 0 →
    let r := runReadFoldLowered cryptosafe h srcPtr ety start steps acc defaultVal tOob
    (r.1, r.2.1) = runReadFoldSpec h srcPtr ety start steps acc defaultVal tOob ∧
    HeapWF r.2.1 := by
  induction steps with
  | zero =>
    intro h hwf srcPtr ety start acc defaultVal tOob _
    exact ⟨rfl, hwf⟩
  | succ k ih =>
    intro h hwf srcPtr ety start acc defaultVal tOob hTag
    dsimp only [runReadFoldLowered, runReadFoldSpec]
    have hStep := lowerFastFlatArrGetOrDefault_sound cryptosafe hwf srcPtr ety start defaultVal tOob hTag
    have hWf1 := lowerFastFlatArrGetOrDefault_preserves_wf cryptosafe hwf srcPtr ety start defaultVal tOob hTag
    have hVal : (lowerFastFlatArrGetOrDefault cryptosafe h srcPtr ety start defaultVal tOob).val =
        (specArrGetOrDefault h srcPtr ety start defaultVal tOob).1 := congrArg Prod.fst hStep
    have hHeap1 : (lowerFastFlatArrGetOrDefault cryptosafe h srcPtr ety start defaultVal tOob).heap =
        (specArrGetOrDefault h srcPtr ety start defaultVal tOob).2 := congrArg Prod.snd hStep
    rw [hVal, hHeap1]
    have hWf1' : HeapWF (specArrGetOrDefault h srcPtr ety start defaultVal tOob).2 := by
      rw [← hHeap1]; exact hWf1
    exact ih hWf1' srcPtr ety (start + 1) (acc + (specArrGetOrDefault h srcPtr ety start defaultVal tOob).1)
      defaultVal tOob hTag

/-- Zero-runtime-call guarantee for flat read-fold loops outside `@cryptosafe`:
    even when `start + steps` extends PAST `src.len` (OOB tail), a flat scalar array
    completes ALL `steps` iterations with `totalRtCalls = 0`! -/
theorem runReadFoldLowered_flat_zero_rt_calls (steps : Nat) :
    ∀ {h : Heap}, HeapWF h →
    ∀ {srcPtr : Nat} {obj : ArrObj} {ety : S1ElemTy} (start acc defaultVal tOob : Int),
    elemIsFastScalar ety = true →
    h.getArr srcPtr = some obj →
    hasFlatMetaBit obj.metaWord = true →
    tOob ≠ 0 →
    (runReadFoldLowered false h srcPtr ety start steps acc defaultVal tOob).2.2 = 0 := by
  induction steps with
  | zero =>
    intro h _ srcPtr obj ety start acc defaultVal tOob _ _ _ _
    rfl
  | succ k ih =>
    intro h hwf srcPtr obj ety start acc defaultVal tOob hScalar hArr hFlat hTag
    dsimp only [runReadFoldLowered]
    have hWf1 := lowerFastFlatArrGetOrDefault_preserves_wf false hwf srcPtr ety start defaultVal tOob hTag
    have hStepEq := lowerFastFlatArrGetOrDefault_sound false hwf srcPtr ety start defaultVal tOob hTag
    have hArrPres :
        (lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob).heap.getArr srcPtr =
          some obj := by
      have hHeap1 : (lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob).heap =
          (specArrGetOrDefault h srcPtr ety start defaultVal tOob).2 := congrArg Prod.snd hStepEq
      rw [hHeap1]
      unfold specArrGetOrDefault
      dsimp only
      have hPresChecked : (specArrGetChecked h srcPtr ety start tOob).2.2.getArr srcPtr = some obj := by
        have hEqC := lowerFastFlatArrGetChecked_sound false hwf srcPtr ety start tOob
        have hPresC := lowerFastFlatArrGetChecked_preserves_arrs false hwf srcPtr ety start tOob srcPtr
        have hHC : (lowerFastFlatArrGetChecked false h srcPtr ety start tOob).heap =
            (specArrGetChecked h srcPtr ety start tOob).2.2 := congrArg (fun p => p.2.2) hEqC
        rw [← hHC, hPresC, hArr]
      split
      · exact hPresChecked
      · cases ety <;> exact hPresChecked
    have hStepCalls : (lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob).rtCalls = 0 := by
      cases hBnd : unsignedIdxInBounds start obj.len with
      | false =>
        exact (lowerFastFlatArrGetOrDefault_flat_oob_zero_rt_calls hwf hScalar hArr hFlat hBnd).2.2.1
      | true =>
        have hLen : obj.elems.length = obj.len := (hwf.obj_coherent srcPtr obj hArr).2.1
        have hLt : start.toNat < obj.elems.length := by
          rw [hLen]; exact ((unsignedIdxInBounds_iff start obj.len).mp hBnd).2
        obtain ⟨v, hv⟩ := (listGet_some_iff obj.elems start.toNat).mpr hLt
        exact (lowerFastFlatArrGetOrDefault_flat_inbounds_zero_rt_calls hwf hScalar hArr hFlat hBnd hv).2.1
    have hTailCalls := ih hWf1 (start + 1)
      (acc + (lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob).val)
      defaultVal tOob hScalar hArrPres hFlat hTag
    show (lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob).rtCalls +
      (runReadFoldLowered false (lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob).heap
        srcPtr ety (start + 1) k
        (acc + (lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob).val)
        defaultVal tOob).2.2 = 0
    rw [hStepCalls, hTailCalls]

/-- Counted numeric read-modify-write map loop (spec):
    for `steps` iterations at `i = start, ..., start + steps - 1`, reads
    `v := src[i] else #outOfBounds -> defaultVal` and updates `dst := set(dst, i, fn v)`. -/
def runMapLoopSpec (h : Heap) (srcPtr dstPtr : Nat) (ety : S1ElemTy)
    (fn : Int → Int) (start : Int) (steps : Nat) (defaultVal tOob : Int) : Nat × Heap :=
  match steps with
  | 0 => (dstPtr, h)
  | k + 1 =>
    let (v, h1) := specArrGetOrDefault h srcPtr ety start defaultVal tOob
    let (_, dst1, h2) := specArrSetChecked h1 dstPtr ety start (fn v) tOob
    runMapLoopSpec h2 srcPtr dst1 ety fn (start + 1) k defaultVal tOob

/-- Counted numeric read-modify-write map loop (lowered):
    combines `lowerFastFlatArrGetOrDefault` and `lowerFastFlatArrSet` across `steps`,
    tracking total COW allocations `totalAllocs`. -/
def runMapLoopLowered (cryptosafe : Bool) (h : Heap) (srcPtr dstPtr : Nat) (ety : S1ElemTy)
    (fn : Int → Int) (start : Int) (steps : Nat) (defaultVal tOob : Int) : Nat × Heap × Nat :=
  match steps with
  | 0 => (dstPtr, h, 0)
  | k + 1 =>
    let rg := lowerFastFlatArrGetOrDefault cryptosafe h srcPtr ety start defaultVal tOob
    let rs := lowerFastFlatArrSet cryptosafe rg.heap dstPtr ety start (.rawWord (fn rg.val)) tOob
    let (dst', h', restAllocs) :=
      runMapLoopLowered cryptosafe rs.heap srcPtr rs.outPtr ety fn (start + 1) k defaultVal tOob
    (dst', h', rs.allocs + restAllocs)

/-- Inductive multi-step simulation theorem for counted read-modify-write map loops:
    for ANY `steps`, `runMapLoopLowered` produces the exact same `(dstPtr, heap)` as
    `runMapLoopSpec` and preserves `HeapWF`. -/
theorem runMapLoopLowered_sound (cryptosafe : Bool) (steps : Nat) :
    ∀ {h : Heap}, HeapWF h →
    ∀ (srcPtr dstPtr : Nat) (ety : S1ElemTy) (fn : Int → Int) (start defaultVal tOob : Int),
    tOob ≠ 0 →
    let r := runMapLoopLowered cryptosafe h srcPtr dstPtr ety fn start steps defaultVal tOob
    (r.1, r.2.1) = runMapLoopSpec h srcPtr dstPtr ety fn start steps defaultVal tOob ∧
    HeapWF r.2.1 := by
  induction steps with
  | zero =>
    intro h hwf srcPtr dstPtr ety fn start defaultVal tOob _
    exact ⟨rfl, hwf⟩
  | succ k ih =>
    intro h hwf srcPtr dstPtr ety fn start defaultVal tOob hTag
    dsimp only [runMapLoopLowered, runMapLoopSpec]
    have hGet := lowerFastFlatArrGetOrDefault_sound cryptosafe hwf srcPtr ety start defaultVal tOob hTag
    have hWf1 := lowerFastFlatArrGetOrDefault_preserves_wf cryptosafe hwf srcPtr ety start defaultVal tOob hTag
    have hSet := lowerFastFlatArrSet_sound cryptosafe hWf1 dstPtr ety start
      (.rawWord (fn (lowerFastFlatArrGetOrDefault cryptosafe h srcPtr ety start defaultVal tOob).val)) tOob
    have hWf2 := lowerFastFlatArrSet_preserves_wf cryptosafe hWf1 dstPtr ety start
      (.rawWord (fn (lowerFastFlatArrGetOrDefault cryptosafe h srcPtr ety start defaultVal tOob).val)) tOob
    have hVal : (lowerFastFlatArrGetOrDefault cryptosafe h srcPtr ety start defaultVal tOob).val =
        (specArrGetOrDefault h srcPtr ety start defaultVal tOob).1 := congrArg Prod.fst hGet
    have hHeap1 : (lowerFastFlatArrGetOrDefault cryptosafe h srcPtr ety start defaultVal tOob).heap =
        (specArrGetOrDefault h srcPtr ety start defaultVal tOob).2 := congrArg Prod.snd hGet
    have hOut : (lowerFastFlatArrSet cryptosafe
        (lowerFastFlatArrGetOrDefault cryptosafe h srcPtr ety start defaultVal tOob).heap
        dstPtr ety start
        (.rawWord (fn (lowerFastFlatArrGetOrDefault cryptosafe h srcPtr ety start defaultVal tOob).val))
        tOob).outPtr =
        (specArrSetChecked (specArrGetOrDefault h srcPtr ety start defaultVal tOob).2
          dstPtr ety start (fn (specArrGetOrDefault h srcPtr ety start defaultVal tOob).1) tOob).2.1 := by
      have h1 := congrArg (fun p => p.2.1) hSet
      simpa [evalStoreWord, hVal, hHeap1] using h1
    have hHeap2 : (lowerFastFlatArrSet cryptosafe
        (lowerFastFlatArrGetOrDefault cryptosafe h srcPtr ety start defaultVal tOob).heap
        dstPtr ety start
        (.rawWord (fn (lowerFastFlatArrGetOrDefault cryptosafe h srcPtr ety start defaultVal tOob).val))
        tOob).heap =
        (specArrSetChecked (specArrGetOrDefault h srcPtr ety start defaultVal tOob).2
          dstPtr ety start (fn (specArrGetOrDefault h srcPtr ety start defaultVal tOob).1) tOob).2.2 := by
      have h2 := congrArg (fun p => p.2.2) hSet
      simpa [evalStoreWord, hVal, hHeap1] using h2
    rw [hOut, hHeap2]
    have hWf2' : HeapWF (specArrSetChecked (specArrGetOrDefault h srcPtr ety start defaultVal tOob).2
        dstPtr ety start (fn (specArrGetOrDefault h srcPtr ety start defaultVal tOob).1) tOob).2.2 := by
      rw [← hHeap2]; exact hWf2
    exact ih hWf2' srcPtr _ ety fn (start + 1) defaultVal tOob hTag

/-- Helper: `lowerFastFlatArrGetOrDefault` preserves any array lookup `h.getArr a`. -/
theorem lowerFastFlatArrGetOrDefault_preserves_arr (cryptosafe : Bool) {h : Heap} (hwf : HeapWF h)
    (srcPtr a : Nat) (ety : S1ElemTy) (idx defaultVal tOob : Int) (hTag : tOob ≠ 0) :
    (lowerFastFlatArrGetOrDefault cryptosafe h srcPtr ety idx defaultVal tOob).heap.getArr a =
      h.getArr a := by
  have hStep := lowerFastFlatArrGetOrDefault_sound cryptosafe hwf srcPtr ety idx defaultVal tOob hTag
  have hHeap1 : (lowerFastFlatArrGetOrDefault cryptosafe h srcPtr ety idx defaultVal tOob).heap =
      (specArrGetOrDefault h srcPtr ety idx defaultVal tOob).2 := congrArg Prod.snd hStep
  rw [hHeap1]
  unfold specArrGetOrDefault
  dsimp only
  have hPresChecked : (specArrGetChecked h srcPtr ety idx tOob).2.2.getArr a = h.getArr a := by
    have hEqC := lowerFastFlatArrGetChecked_sound cryptosafe hwf srcPtr ety idx tOob
    have hPresC := lowerFastFlatArrGetChecked_preserves_arrs cryptosafe hwf srcPtr ety idx tOob a
    have hHC : (lowerFastFlatArrGetChecked cryptosafe h srcPtr ety idx tOob).heap =
        (specArrGetChecked h srcPtr ety idx tOob).2.2 := congrArg (fun p => p.2.2) hEqC
    rw [← hHC, hPresC]
  split
  · exact hPresChecked
  · cases ety <;> exact hPresChecked

/-- Zero-allocation steady-state theorem:
    if `dstPtr` is a uniquely owned (`rc = .live 1`) flat non-RC array and all `steps` indices
    `start, ..., start + steps - 1` are in-bounds (`0 ≤ start ∧ start.toNat + steps ≤ dstObj.len`),
    then `runMapLoopLowered false` performs **ZERO** allocations (`totalAllocs = 0`) and keeps
    `dstPtr` unchanged across all `steps` iterations! -/
theorem runMapLoopLowered_unique_zero_alloc (steps : Nat) :
    ∀ {h : Heap}, HeapWF h →
    ∀ (srcPtr dstPtr : Nat) {dstObj : ArrObj} (ety : S1ElemTy) (fn : Int → Int)
      (start defaultVal tOob : Int),
    elemIsFastScalar ety = true →
    tOob ≠ 0 →
    h.getArr dstPtr = some dstObj →
    isFlatNonRcMeta dstObj.metaWord = true →
    dstObj.rc = .live 1 →
    0 ≤ start →
    start.toNat + steps ≤ dstObj.len →
    let r := runMapLoopLowered false h srcPtr dstPtr ety fn start steps defaultVal tOob
    r.1 = dstPtr ∧ r.2.2 = 0 := by
  induction steps with
  | zero =>
    intro h _ srcPtr dstPtr dstObj ety fn start defaultVal tOob _ _ _ _ _ _ _
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro h hwf srcPtr dstPtr dstObj ety fn start defaultVal tOob
      hScalar hTag hDst hFlatNoRc hUniq hStart0 hBound
    dsimp only [runMapLoopLowered]
    have hWf1 := lowerFastFlatArrGetOrDefault_preserves_wf false hwf srcPtr ety start defaultVal tOob hTag
    have hDst1 : (lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob).heap.getArr dstPtr =
        some dstObj := by
      rw [lowerFastFlatArrGetOrDefault_preserves_arr false hwf srcPtr dstPtr ety start defaultVal tOob hTag]
      exact hDst
    have hBnd0 : unsignedIdxInBounds start dstObj.len = true := by
      rw [unsignedIdxInBounds_iff]
      exact ⟨hStart0, by omega⟩
    have hSetRes := lowerFastFlatArrSet_unique_inplace_zero_alloc hWf1
      (valSrc := .rawWord (fn (lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob).val))
      (tOob := tOob) hScalar hDst1 hFlatNoRc hUniq hBnd0
    have hOutPtr : (lowerFastFlatArrSet false
        (lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob).heap
        dstPtr ety start
        (.rawWord (fn (lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob).val))
        tOob).outPtr = dstPtr := hSetRes.2.1
    have hAllocs0 : (lowerFastFlatArrSet false
        (lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob).heap
        dstPtr ety start
        (.rawWord (fn (lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob).val))
        tOob).allocs = 0 := hSetRes.2.2.2.1
    have hWf2 := lowerFastFlatArrSet_preserves_wf false hWf1 dstPtr ety start
      (.rawWord (fn (lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob).val)) tOob
    have hSetSound := lowerFastFlatArrSet_sound false hWf1 dstPtr ety start
      (.rawWord (fn (lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob).val)) tOob
    have hHeap2 : (lowerFastFlatArrSet false
        (lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob).heap
        dstPtr ety start
        (.rawWord (fn (lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob).val))
        tOob).heap =
        (specArrSetChecked
          (lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob).heap
          dstPtr ety start
          (fn (lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob).val) tOob).2.2 :=
      congrArg (fun p => p.2.2) hSetSound
    have hDst2Obj : ∃ dstObj',
        (lowerFastFlatArrSet false
          (lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob).heap
          dstPtr ety start
          (.rawWord (fn (lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob).val))
          tOob).heap.getArr dstPtr = some dstObj' ∧
        isFlatNonRcMeta dstObj'.metaWord = true ∧
        dstObj'.rc = .live 1 ∧
        dstObj'.len = dstObj.len := by
      have hNz : (dstPtr == 0) = false := by
        have hne : dstPtr ≠ 0 := by intro h0; subst h0; rw [hwf.null_unmapped] at hDst; cases hDst
        simp [hne]
      have hUniqB : isUniqueRc dstObj.rc = true := (isUniqueRc_iff_live_one dstObj.rc).mpr hUniq
      have hFlat := isFlatNonRcMeta_implies_hasFlat dstObj.metaWord hFlatNoRc
      obtain ⟨bp, cap, hRepr⟩ := hWf1.flat_meta_implies_flat_repr hDst1 hFlat
      refine ⟨{ dstObj with elems := listSet dstObj.elems start.toNat (fn (lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob).val) },
              ?_, hFlatNoRc, hUniq, rfl⟩
      rw [hHeap2]
      simp only [specArrSetChecked, hNz, hDst1, hBnd0, hUniqB, hRepr, Bool.false_eq_true, ↓reduceIte]
      unfold inPlaceFlatWrite
      cases ety with
      | tInt =>
        rw [intDropGuard_preserves_arrs]
        simp [Heap.getArr, Heap.setArr, Heap.setBuf, mapLookup_insert_eq, hRepr]
      | tF64 =>
        simp [Heap.getArr, Heap.setArr, Heap.setBuf, mapLookup_insert_eq, hRepr]
      | tBoxed =>
        simp [Heap.getArr, Heap.setArr, Heap.setBuf, mapLookup_insert_eq, hRepr]
    obtain ⟨dstObj', hDst2, hFlat2, hUniq2, hLen2⟩ := hDst2Obj
    have hStart1 : 0 ≤ start + 1 := by omega
    have hBound1 : (start + 1).toNat + k ≤ dstObj'.len := by rw [hLen2]; omega
    rw [hOutPtr, hAllocs0]
    have hRest := ih hWf2 srcPtr dstPtr ety fn (start + 1) defaultVal tOob
      hScalar hTag hDst2 hFlat2 hUniq2 hStart1 hBound1
    exact ⟨hRest.1, by simp [hRest.2]⟩

/-- Every single `lowerFastFlatArrSet` step performs at most 1 heap allocation. -/
theorem lowerFastFlatArrSet_allocs_le_one (cryptosafe : Bool) (h : Heap) (arrPtr : Nat)
    (ety : S1ElemTy) (idx : Int) (valSrc : StoreWordSrc) (tOob : Int) :
    (lowerFastFlatArrSet cryptosafe h arrPtr ety idx valSrc tOob).allocs ≤ 1 := by
  unfold lowerFastFlatArrSet
  dsimp only
  split
  · dsimp only; split <;> omega
  · split
    · exact Nat.zero_le 1
    · cases h.getArr arrPtr with
      | none => exact Nat.zero_le 1
      | some obj =>
        dsimp only
        split
        · dsimp only; split <;> omega
        · split
          · dsimp only; split <;> omega
          · split
            · exact Nat.zero_le 1
            · cases obj.repr with
              | flat bp cap => exact Nat.zero_le 1
              | trie d => dsimp only; split <;> omega

/-- Amortized single-COW theorem:
    starting from ANY shared array (`rc ≥ 2` or `.immortal` — even a legacy trie!)
    with `steps` in-bounds iterations (`0 ≤ start ∧ start.toNat + steps ≤ dstObj.len`),
    `runMapLoopLowered false` performs **at most 1** COW allocation total across ALL `steps` iterations:
    iteration 0 performs 1 COW producing a unique flat non-RC array (`rc = .live 1`), and all
    remaining `steps - 1` iterations mutate in-place with ZERO allocations! -/
theorem runMapLoopLowered_cow_amortized_at_most_one_alloc
    {h : Heap} (hwf : HeapWF h)
    (srcPtr dstPtr : Nat) {dstObj : ArrObj} (ety : S1ElemTy) (fn : Int → Int)
    (start defaultVal tOob : Int) (steps : Nat)
    (hScalar : elemIsFastScalar ety = true)
    (hTag : tOob ≠ 0)
    (hDst : h.getArr dstPtr = some dstObj)
    (hShared : isUniqueRc dstObj.rc = false)
    (hStart0 : 0 ≤ start)
    (hBound : start.toNat + steps ≤ dstObj.len) :
    (runMapLoopLowered false h srcPtr dstPtr ety fn start steps defaultVal tOob).2.2 ≤ 1 := by
  cases steps with
  | zero =>
    simp [runMapLoopLowered]
  | succ k =>
    dsimp only [runMapLoopLowered]
    have hWf1 := lowerFastFlatArrGetOrDefault_preserves_wf false hwf srcPtr ety start defaultVal tOob hTag
    have hDst1 : (lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob).heap.getArr dstPtr =
        some dstObj := by
      rw [lowerFastFlatArrGetOrDefault_preserves_arr false hwf srcPtr dstPtr ety start defaultVal tOob hTag]
      exact hDst
    have hBnd0 : unsignedIdxInBounds start dstObj.len = true := by
      rw [unsignedIdxInBounds_iff]
      exact ⟨hStart0, by omega⟩
    let rg := lowerFastFlatArrGetOrDefault false h srcPtr ety start defaultVal tOob
    let rs := lowerFastFlatArrSet false rg.heap dstPtr ety start (.rawWord (fn rg.val)) tOob
    have hAllocsLe1 : rs.allocs ≤ 1 := lowerFastFlatArrSet_allocs_le_one false rg.heap dstPtr ety start (.rawWord (fn rg.val)) tOob
    have hCow := lowerFastFlatArrSet_shared_cow_preserves_alias false hWf1 hDst1 hShared hBnd0
      (ety := ety) (valSrc := .rawWord (fn rg.val)) (tOob := tOob)
    obtain ⟨newObj, hNewArr, hNewRc, hNewFlatNoRc, hNewLen, _, _⟩ := hCow.2.2.2
    have hWf2 := lowerFastFlatArrSet_preserves_wf false hWf1 dstPtr ety start (.rawWord (fn rg.val)) tOob
    have hStart1 : 0 ≤ start + 1 := by omega
    have hBound1 : (start + 1).toNat + k ≤ newObj.len := by rw [hNewLen]; omega
    have hTail := runMapLoopLowered_unique_zero_alloc k hWf2 srcPtr rs.outPtr ety fn (start + 1)
      defaultVal tOob hScalar hTag hNewArr hNewFlatNoRc hNewRc hStart1 hBound1
    have hTailZero : (runMapLoopLowered false rs.heap srcPtr rs.outPtr ety fn (start + 1) k
        defaultVal tOob).2.2 = 0 := hTail.2
    show rs.allocs + (runMapLoopLowered false rs.heap srcPtr rs.outPtr ety fn (start + 1) k
        defaultVal tOob).2.2 ≤ 1
    omega

/-! ============================================================================
    Part 7: `@cryptosafe` Constant-Time Non-Interference & Leakage Trace Equivalence
    ============================================================================ -/

/-- Microarchitectural leakage events observable by a timing/branch/cache side-channel attacker. -/
inductive LeakEvent where
  | evBranchOnNull (isNonNull : Bool)
  | evBranchOnFlat (isFlat : Bool)
  | evBranchOnFlatNonRc (isFlatNonRc : Bool)
  | evBranchOnUniqueRc (isUnique : Bool)
  | evBranchOnBounds (inBounds : Bool)
  | evBranchOnOobTag (isOob : Bool)
  | evDirectLoad (addr : Nat)
  | evDirectStore (addr : Nat)
  | evBranchlessSelect
  | evRtCall (sym : String) (arrPtr : Nat) (idx : Int)
  deriving DecidableEq, Repr

/-- Observable microarchitectural leakage trace (list of events). -/
abbrev LeakTrace := List LeakEvent

/-- Leakage trace emitted by `emit_fast_flat_arr_get_checked`. -/
def traceGetChecked (cryptosafe : Bool) (h : Heap) (arrPtr : Nat)
    (ety : S1ElemTy) (idx : Int) : LeakTrace :=
  if cryptosafe || !elemIsFastScalar ety then
    [.evRtCall "s1_arr_get_checked" arrPtr idx]
  else if arrPtr == 0 then
    [.evBranchOnNull false, .evRtCall "s1_arr_get_checked" arrPtr idx]
  else
    match h.getArr arrPtr with
    | none => [.evBranchOnNull true, .evRtCall "s1_arr_get_checked" arrPtr idx]
    | some obj =>
      if !hasFlatMetaBit obj.metaWord then
        [.evBranchOnNull true, .evBranchOnFlat false, .evRtCall "s1_arr_get_checked" arrPtr idx]
      else if !unsignedIdxInBounds idx obj.len then
        [.evBranchOnNull true, .evBranchOnFlat true, .evBranchOnBounds false,
         .evRtCall "s1_arr_get_checked" arrPtr idx]
      else
        match obj.repr with
        | .flat bp _ =>
          [.evBranchOnNull true, .evBranchOnFlat true, .evBranchOnBounds true,
           .evDirectLoad (emitElemBaseAddr bp idx.toNat)]
        | .trie _ =>
          [.evBranchOnNull true, .evBranchOnFlat true, .evBranchOnBounds true,
           .evRtCall "s1_arr_get_checked" arrPtr idx]

/-- Leakage trace emitted by `emit_fast_flat_arr_get_or_default`.
    Crucially, inside `@cryptosafe = true`, it emits ONLY `.evRtCall "s1_arr_get_checked"` followed
    by `.evBranchlessSelect`, with ZERO secret- or bounds-dependent branches! -/
def traceGetOrDefault (cryptosafe : Bool) (h : Heap) (arrPtr : Nat)
    (ety : S1ElemTy) (idx : Int) : LeakTrace :=
  if cryptosafe || !elemIsFastScalar ety then
    [.evRtCall "s1_arr_get_checked" arrPtr idx, .evBranchlessSelect]
  else if arrPtr == 0 then
    [.evBranchOnNull false, .evRtCall "s1_arr_get_checked" arrPtr idx, .evBranchOnOobTag true]
  else
    match h.getArr arrPtr with
    | none =>
      [.evBranchOnNull true, .evRtCall "s1_arr_get_checked" arrPtr idx, .evBranchOnOobTag true]
    | some obj =>
      if !hasFlatMetaBit obj.metaWord then
        let isOob := !unsignedIdxInBounds idx obj.len
        [.evBranchOnNull true, .evBranchOnFlat false,
         .evRtCall "s1_arr_get_checked" arrPtr idx, .evBranchOnOobTag isOob]
      else if !unsignedIdxInBounds idx obj.len then
        [.evBranchOnNull true, .evBranchOnFlat true, .evBranchOnBounds false]
      else
        match obj.repr with
        | .flat bp _ =>
          [.evBranchOnNull true, .evBranchOnFlat true, .evBranchOnBounds true,
           .evDirectLoad (emitElemBaseAddr bp idx.toNat)]
        | .trie _ =>
          [.evBranchOnNull true, .evBranchOnFlat true, .evBranchOnBounds true]

/-- Leakage trace emitted by `emit_fast_flat_arr_set`.
    Inside `@cryptosafe = true`, it emits ONLY `.evRtCall "s1_arr_set_checked_rc"`,
    never branching on `rc == 1`, `meta & 16392`, or bounds! -/
def traceFlatArrSet (cryptosafe : Bool) (h : Heap) (arrPtr : Nat)
    (ety : S1ElemTy) (idx : Int) : LeakTrace :=
  if cryptosafe || !elemIsFastScalar ety then
    [.evRtCall "s1_arr_set_checked_rc" arrPtr idx]
  else if arrPtr == 0 then
    [.evBranchOnNull false, .evRtCall "s1_arr_set_checked_rc" arrPtr idx]
  else
    match h.getArr arrPtr with
    | none => [.evBranchOnNull true, .evRtCall "s1_arr_set_checked_rc" arrPtr idx]
    | some obj =>
      if !isFlatNonRcMeta obj.metaWord then
        [.evBranchOnNull true, .evBranchOnFlatNonRc false,
         .evRtCall "s1_arr_set_checked_rc" arrPtr idx]
      else if !isUniqueRc obj.rc then
        [.evBranchOnNull true, .evBranchOnFlatNonRc true, .evBranchOnUniqueRc false,
         .evRtCall "s1_arr_set_checked_rc" arrPtr idx]
      else if !unsignedIdxInBounds idx obj.len then
        [.evBranchOnNull true, .evBranchOnFlatNonRc true, .evBranchOnUniqueRc true,
         .evBranchOnBounds false, .evRtCall "s1_arr_set_checked_rc" arrPtr idx]
      else
        match obj.repr with
        | .flat bp _ =>
          [.evBranchOnNull true, .evBranchOnFlatNonRc true, .evBranchOnUniqueRc true,
           .evBranchOnBounds true, .evDirectStore (emitElemBaseAddr bp idx.toNat)]
        | .trie _ =>
          [.evBranchOnNull true, .evBranchOnFlatNonRc true, .evBranchOnUniqueRc true,
           .evBranchOnBounds true, .evRtCall "s1_arr_set_checked_rc" arrPtr idx]

/-- Multi-step leakage trace for a counted read-fold loop of `steps` iterations. -/
def traceReadFoldLoop (cryptosafe : Bool) (h : Heap) (srcPtr : Nat) (ety : S1ElemTy)
    (start : Int) (steps : Nat) (defaultVal tOob : Int) : LeakTrace :=
  match steps with
  | 0 => []
  | k + 1 =>
    let tr := traceGetOrDefault cryptosafe h srcPtr ety start
    let r := lowerFastFlatArrGetOrDefault cryptosafe h srcPtr ety start defaultVal tOob
    tr ++ traceReadFoldLoop cryptosafe r.heap srcPtr ety (start + 1) k defaultVal tOob

/-- `@cryptosafe` constant-time non-interference for `emit_fast_flat_arr_get_checked`:
    for ANY two heaps `h1, h2` (differing arbitrarily in `metaWord`, `len`, `repr`, `elems`, `rc`),
    the leakage trace is identical and contains ZERO fast-path branches! -/
theorem cryptosafe_getChecked_trace_noninterference (h1 h2 : Heap)
    (arrPtr : Nat) (ety : S1ElemTy) (idx : Int) :
    traceGetChecked true h1 arrPtr ety idx = traceGetChecked true h2 arrPtr ety idx := by
  simp [traceGetChecked]

/-- `@cryptosafe` constant-time non-interference for fused `emit_fast_flat_arr_get_or_default`:
    for ANY two heaps `h1, h2` (including in-bounds vs out-of-bounds lengths and flat vs trie),
    the leakage trace is identical (uniform `s1_arr_get_checked` + branchless `IR[#select]`). -/
theorem cryptosafe_getOrDefault_trace_noninterference (h1 h2 : Heap)
    (arrPtr : Nat) (ety : S1ElemTy) (idx : Int) :
    traceGetOrDefault true h1 arrPtr ety idx = traceGetOrDefault true h2 arrPtr ety idx := by
  simp [traceGetOrDefault]

/-- `@cryptosafe` constant-time non-interference for `emit_fast_flat_arr_set`:
    for ANY two heaps `h1, h2` (including unique `rc == 1` vs shared `rc ≥ 2` vs `.immortal`,
    flat vs trie, in-bounds vs OOB), the leakage trace is identical! -/
theorem cryptosafe_set_trace_noninterference (h1 h2 : Heap)
    (arrPtr : Nat) (ety : S1ElemTy) (idx : Int) :
    traceFlatArrSet true h1 arrPtr ety idx = traceFlatArrSet true h2 arrPtr ety idx := by
  simp [traceFlatArrSet]

/-- `@cryptosafe` constant-time non-interference for `lowerFastFlatArrGetOrDefault` always sets
    `usedBranchlessSelect = true` and `directFastHit = false` and `directOobHit = false`. -/
theorem cryptosafe_getOrDefault_flags (h : Heap) (arrPtr : Nat) (ety : S1ElemTy)
    (idx defaultVal tOob : Int) :
    let r := lowerFastFlatArrGetOrDefault true h arrPtr ety idx defaultVal tOob
    r.usedBranchlessSelect = true ∧ r.directFastHit = false ∧ r.directOobHit = false := by
  simp [lowerFastFlatArrGetOrDefault]

/-- `@cryptosafe` constant-time non-interference for `lowerFastFlatArrSet` always sets
    `usedFastPath = false` and `usedPeeledStoreF64 = false`. -/
theorem cryptosafe_set_flags (h : Heap) (arrPtr : Nat) (ety : S1ElemTy)
    (idx : Int) (valSrc : StoreWordSrc) (tOob : Int) :
    let r := lowerFastFlatArrSet true h arrPtr ety idx valSrc tOob
    r.usedFastPath = false ∧ r.usedPeeledStoreF64 = false ∧ r.rtCalls = 1 := by
  simp [lowerFastFlatArrSet]

/-- Inductive `@cryptosafe` non-interference across `steps` loop iterations:
    two heaps `h1, h2` differing arbitrarily in secret array contents, lengths, metadata,
    and defaults `d1, d2` produce the EXACT SAME leakage trace across all `steps` iterations! -/
theorem cryptosafe_loop_trace_noninterference (steps : Nat) :
    ∀ (h1 h2 : Heap) (srcPtr : Nat) (ety : S1ElemTy) (start d1 d2 tOob : Int),
    traceReadFoldLoop true h1 srcPtr ety start steps d1 tOob =
      traceReadFoldLoop true h2 srcPtr ety start steps d2 tOob := by
  induction steps with
  | zero =>
    intro h1 h2 srcPtr ety start d1 d2 tOob
    rfl
  | succ k ih =>
    intro h1 h2 srcPtr ety start d1 d2 tOob
    dsimp only [traceReadFoldLoop]
    rw [cryptosafe_getOrDefault_trace_noninterference h1 h2 srcPtr ety start]
    rw [ih _ _ srcPtr ety (start + 1) d1 d2 tOob]

/-! ============================================================================
    Part 8: Negative-Control Counterexample Theorems
            (Proving Why Omitting Any Single Guard Breaks Soundness)
    ============================================================================ -/

/-- A buggy load that skips the `meta & 16384` flat-bit check and assumes `[arrPtr + 16]`
    is always a flat data pointer (reading stale/bogus buffer `0` on a legacy 8-way trie). -/
def buggyGetSkipFlatCheck (h : Heap) (arrPtr : Nat) (idx : Int) : Int :=
  match h.getArr arrPtr with
  | some obj =>
    match obj.repr with
    | .flat bp _ => ((h.getBuf bp).bind (fun buf => listGet buf idx.toNat)).getD (-999)
    | .trie _ => -999 -- dereferencing `u.t.tail` as flat `int64_t*` yields garbage
  | none => -999

/-- Negative Control 1: Omitting `meta & 16384` on a legacy 8-way trie array reads corrupt data
    (`-999`) instead of the true element (`42`). -/
theorem neg_ctrl_skip_flat_bit_on_trie :
    ∃ (h : Heap) (arrPtr : Nat) (idx tOob : Int),
      HeapWF h ∧
      buggyGetSkipFlatCheck h arrPtr idx ≠ (specArrGetChecked h arrPtr .tInt idx tOob).2.1 := by
  let trieObj : ArrObj := {
    metaWord := KIND_ARR
    rc := .live 1
    len := 2
    repr := .trie 1
    elems := [42, 99]
  }
  let h : Heap := {
    arrs := [(1, trieObj)]
    flatBufs := []
    bigintRc := []
    bigintActive := false
    nextArrAddr := 2
    nextBufAddr := 1
  }
  refine ⟨h, 1, 0, 7, ?_, by decide⟩
  refine {
    null_unmapped := by decide
    nextArr_pos := by decide
    nextArr_fresh := fun a ha => by
      dsimp only [h] at ha
      simp [h, Heap.getArr, mapLookup]
      omega
    nextBuf_pos := by decide
    nextBuf_fresh := fun bp _ => rfl
    obj_coherent := fun a o hao => by
      simp [h, Heap.getArr, mapLookup] at hao
      rcases hao with ⟨rfl, rfl⟩
      exact ⟨by decide, by decide, by decide, by decide, trivial⟩
    buf_disjoint := fun a1 a2 o1 o2 bp1 bp2 c1 c2 h1 _ hr1 _ _ => by
      simp [h, Heap.getArr, mapLookup] at h1
      rcases h1 with ⟨rfl, rfl⟩
      cases hr1
  }

/-- A buggy load that skips the `arrPtr != 0` null check (dereferencing address 0). -/
def buggyGetSkipNullCheck (arrPtr : Nat) : Bool :=
  arrPtr == 0 -- true means null dereference fault!

/-- Negative Control 2: Omitting `arrPtr != 0` faults on null pointer `0`, whereas
    `lowerFastFlatArrGetChecked` safely returns `(tOob, 0, h)`. -/
theorem neg_ctrl_skip_null_check :
    ∃ (h : Heap) (tOob : Int),
      HeapWF h ∧
      buggyGetSkipNullCheck 0 = true ∧
      (lowerFastFlatArrGetChecked false h 0 .tInt 0 tOob).tag = tOob := by
  let h : Heap := {
    arrs := []
    flatBufs := []
    bigintRc := []
    bigintActive := false
    nextArrAddr := 1
    nextBufAddr := 1
  }
  refine ⟨h, 7, ?_, rfl, by decide⟩
  exact {
    null_unmapped := rfl
    nextArr_pos := by decide
    nextArr_fresh := fun _ _ => rfl
    nextBuf_pos := by decide
    nextBuf_fresh := fun _ _ => rfl
    obj_coherent := fun _ _ h0 => by cases h0
    buf_disjoint := fun _ _ _ _ _ _ _ _ h1 => by cases h1
  }

/-- A buggy signed bounds check `idx < len` (forgetting `0 ≤ idx`, i.e., signed `CC_L` instead
    of unsigned `CC_B`). -/
def buggySignedBoundsCheck (idx : Int) (len : Nat) : Bool :=
  decide (idx < (len : Int))

/-- Negative Control 3: Using signed `idx < len` instead of unsigned `idx <u len` (`CC[#b]`)
    erroneously accepts negative index `-1` on a non-empty array of length `4`! -/
theorem neg_ctrl_signed_lt_allows_negative_idx :
    ∃ (idx : Int) (len : Nat),
      buggySignedBoundsCheck idx len = true ∧
      unsignedIdxInBounds idx len = false :=
  ⟨-1, 4, by decide, by decide⟩

/-- A buggy flat store that omits the `rc == 1` uniqueness check and always writes in-place. -/
def buggyFlatSetSkipRcCheck (h : Heap) (arrPtr : Nat) (idx : Nat) (valW : Int) : Heap :=
  match h.getArr arrPtr with
  | some obj =>
    match obj.repr with
    | .flat bp _ => inPlaceFlatWrite h arrPtr obj bp idx .tInt valW
    | .trie _ => h
  | none => h

/-- Negative Control 4: Omitting `rc == 1` on a shared (`rc = 2`) flat array overwrites the
    original `arrPtr` in-place, corrupting aliases (original element `10` becomes `777`!),
    whereas `lowerFastFlatArrSet` preserves `10` at `arrPtr` via COW! -/
theorem neg_ctrl_skip_rc_unique_corrupts_shared_alias :
    ∃ (h : Heap) (arrPtr : Nat) (idx valW tOob : Int),
      HeapWF h ∧
      (let hBug := buggyFlatSetSkipRcCheck h arrPtr idx.toNat valW
       let rSafe := lowerFastFlatArrSet false h arrPtr .tInt idx (.rawWord valW) tOob
       (hBug.getArr arrPtr).bind (fun o => listGet o.elems idx.toNat) = some 777 ∧
       (rSafe.heap.getArr arrPtr).bind (fun o => listGet o.elems idx.toNat) = some 10) := by
  let sharedObj : ArrObj := {
    metaWord := FLAT_SCALAR_EXACT_META
    rc := .live 2
    len := 3
    repr := .flat 1 3
    elems := [10, 20, 30]
  }
  let h : Heap := {
    arrs := [(1, sharedObj)]
    flatBufs := [(1, [10, 20, 30])]
    bigintRc := []
    bigintActive := false
    nextArrAddr := 2
    nextBufAddr := 2
  }
  refine ⟨h, 1, 0, 777, 7, ?_, by decide⟩
  refine {
    null_unmapped := by decide
    nextArr_pos := by decide
    nextArr_fresh := fun a ha => by dsimp only [h] at ha; simp [h, Heap.getArr, mapLookup]; omega
    nextBuf_pos := by decide
    nextBuf_fresh := fun bp hbp => by dsimp only [h] at hbp; simp [h, Heap.getBuf, mapLookup]; omega
    obj_coherent := fun a o hao => by
      simp [h, Heap.getArr, mapLookup] at hao
      rcases hao with ⟨rfl, rfl⟩
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    buf_disjoint := fun a1 a2 o1 o2 _ _ _ _ h1 h2 _ _ _ => by
      simp [h, Heap.getArr, mapLookup] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; rfl
  }

/-- Negative Control 5: Treating `.immortal` (`rcWord = 0`) as unique mutates a static constant
    array in-place; `isUniqueRc .immortal = false` forces COW preservation! -/
theorem neg_ctrl_immortal_is_not_unique :
    isUniqueRc .immortal = false ∧
    (let immObj : ArrObj := {
       metaWord := FLAT_SCALAR_EXACT_META, rc := .immortal, len := 2,
       repr := .flat 1 2, elems := [5, 6]
     }
     let h : Heap := {
       arrs := [(1, immObj)], flatBufs := [(1, [5, 6])],
       bigintRc := [], bigintActive := false, nextArrAddr := 2, nextBufAddr := 2
     }
     let r := lowerFastFlatArrSet false h 1 .tInt 0 (.rawWord 99) 7
     r.outPtr ≠ 1 ∧ (r.heap.getArr 1).bind (fun o => listGet o.elems 0) = some 5) := by
  decide

/-- Negative Control 6: Masking `meta` with `16384` (`hasFlatMetaBit`) instead of `16392`
    (`isFlatNonRcMeta`) on flat store mistakenly accepts an `elem_rc`-tagged array (`16393`),
    which would overwrite RC-managed elements without dropping their refcounts! -/
theorem neg_ctrl_mask_16384_instead_of_16392_accepts_elem_rc :
    let elemRcFlatMeta : Nat := FLAT_SCALAR_EXACT_META ||| ELEM_RC_META_BIT
    hasFlatMetaBit elemRcFlatMeta = true ∧
    isFlatNonRcMeta elemRcFlatMeta = false := by
  decide

/-- Negative Control 7: Omitting guarded `s1_int_dup` on `#int` fast load when `bigintActive = true`
    fails to increment the BigInt refcount (`1` instead of `2`), causing UAF on drop! -/
theorem neg_ctrl_skip_int_dup_underflows_bigint_rc :
    let flatObj : ArrObj := {
      metaWord := FLAT_SCALAR_EXACT_META, rc := .live 1, len := 2,
      repr := .flat 1 2, elems := [999999999999, 7]
    }
    let h : Heap := {
      arrs := [(1, flatObj)], flatBufs := [(1, [999999999999, 7])],
      bigintRc := [(999999999999, 1)], bigintActive := true,
      nextArrAddr := 2, nextBufAddr := 2
    }
    let rCorrect := lowerFastFlatArrGetChecked false h 1 .tInt 0 7
    rCorrect.heap.getBigIntRc 999999999999 = 2 ∧
    h.getBigIntRc 999999999999 = 1 := by
  decide

/-- Negative Control 8: Omitting guarded `s1_int_drop(oldW)` on unique `#int` in-place store when
    `bigintActive = true` leaks the overwritten BigInt (`rc` stays `2` instead of `1`)! -/
theorem neg_ctrl_skip_int_drop_leaks_bigint_rc :
    let flatObj : ArrObj := {
      metaWord := FLAT_SCALAR_EXACT_META, rc := .live 1, len := 2,
      repr := .flat 1 2, elems := [888888888888, 7]
    }
    let h : Heap := {
      arrs := [(1, flatObj)], flatBufs := [(1, [888888888888, 7])],
      bigintRc := [(888888888888, 2)], bigintActive := true,
      nextArrAddr := 2, nextBufAddr := 2
    }
    let rCorrect := lowerFastFlatArrSet false h 1 .tInt 0 (.rawWord 123) 7
    rCorrect.heap.getBigIntRc 888888888888 = 1 ∧
    h.getBigIntRc 888888888888 = 2 := by
  decide

/-- Negative Control 9: Dropping the `@cryptosafe` gate on `emit_fast_flat_arr_get_or_default`
    produces DIFFERENT leakage traces for in-bounds vs out-of-bounds indices, leaking secret
    array lengths/bounds over timing/branch side channels! -/
theorem neg_ctrl_skip_cryptosafe_gate_leaks_oob_branch :
    let objIn : ArrObj := {
      metaWord := FLAT_SCALAR_EXACT_META, rc := .live 1, len := 2,
      repr := .flat 1 2, elems := [10, 20]
    }
    let objOob : ArrObj := {
      metaWord := FLAT_SCALAR_EXACT_META, rc := .live 1, len := 1,
      repr := .flat 1 1, elems := [10]
    }
    let hIn : Heap := {
      arrs := [(1, objIn)], flatBufs := [(1, [10, 20])],
      bigintRc := [], bigintActive := false, nextArrAddr := 2, nextBufAddr := 2
    }
    let hOob : Heap := {
      arrs := [(1, objOob)], flatBufs := [(1, [10])],
      bigintRc := [], bigintActive := false, nextArrAddr := 2, nextBufAddr := 2
    }
    traceGetOrDefault false hIn 1 .tInt 1 ≠ traceGetOrDefault false hOob 1 .tInt 1 ∧
    traceGetOrDefault true hIn 1 .tInt 1 = traceGetOrDefault true hOob 1 .tInt 1 := by
  decide

/-- Negative Control 10: Violating the nonzero error-tag precondition (`tOob = 0`) conflates
    a valid fast-path `tag = 0` with `#outOfBounds`, breaking `specArrGetOrDefault` equivalence! -/
theorem neg_ctrl_zero_oob_tag_conflates_valid_and_oob :
    let flatObj : ArrObj := {
      metaWord := FLAT_SCALAR_EXACT_META, rc := .live 1, len := 2,
      repr := .flat 1 2, elems := [42, 99]
    }
    let h : Heap := {
      arrs := [(1, flatObj)], flatBufs := [(1, [42, 99])],
      bigintRc := [], bigintActive := false, nextArrAddr := 2, nextBufAddr := 2
    }
    let rLower := lowerFastFlatArrGetOrDefault false h 1 .tInt 0 (-1) 0
    let rSpec := specArrGetOrDefault h 1 .tInt 0 (-1) 0
    rLower.val = 42 ∧ rSpec.1 = -1 ∧ rLower.val ≠ rSpec.1 := by
  decide

/-! ============================================================================
    Part 9: Executable Kernel-Checked Positive & Negative Witnesses (`by decide`)
    ============================================================================ -/

/-- Sample heap with 4 arrays:
    - addr 1: unique flat `#int` array `[10, 20, 30, 40]` (`rc = 1`, `meta = 0x4001`)
    - addr 2: shared flat `#int` array `[100, 200, 300, 400]` (`rc = 3`, `meta = 0x4001`)
    - addr 3: legacy 8-way trie array `[5, 6, 7]` (`rc = 1`, `meta = 1`)
    - addr 4: unique flat array with `elem_rc` bit set `[11, 22]` (`rc = 1`, `meta = 0x4009`) -/
def sampleHeap : Heap := {
  arrs := [
    (1, { metaWord := FLAT_SCALAR_EXACT_META, rc := .live 1, len := 4,
          repr := .flat 1 4, elems := [10, 20, 30, 40] }),
    (2, { metaWord := FLAT_SCALAR_EXACT_META, rc := .live 3, len := 4,
          repr := .flat 2 4, elems := [100, 200, 300, 400] }),
    (3, { metaWord := KIND_ARR, rc := .live 1, len := 3,
          repr := .trie 1, elems := [5, 6, 7] }),
    (4, { metaWord := FLAT_SCALAR_EXACT_META ||| ELEM_RC_META_BIT, rc := .live 1, len := 2,
          repr := .flat 3 2, elems := [11, 22] })
  ]
  flatBufs := [
    (1, [10, 20, 30, 40]),
    (2, [100, 200, 300, 400]),
    (3, [11, 22])
  ]
  bigintRc := []
  bigintActive := false
  nextArrAddr := 5
  nextBufAddr := 4
}

/-- Witness 1: Flat checked load hits fast path (`rtCalls = 0`, `tag = 0`, `val = 30`). -/
theorem witness_flat_checked_get_fast_hit :
    let r := lowerFastFlatArrGetChecked false sampleHeap 1 .tInt 2 99
    r.tag = 0 ∧ r.val = 30 ∧ r.rtCalls = 0 ∧ r.usedFastPath = true := by
  decide

/-- Witness 2: Trie checked load falls back cleanly (`rtCalls = 1`, `tag = 0`, `val = 6`). -/
theorem witness_trie_checked_get_fallback :
    let r := lowerFastFlatArrGetChecked false sampleHeap 3 .tInt 1 99
    r.tag = 0 ∧ r.val = 6 ∧ r.rtCalls = 1 ∧ r.usedFastPath = false := by
  decide

/-- Witness 3: Negative index `-2` on flat array safely returns `#outOfBounds` (`tag = 99`). -/
theorem witness_flat_checked_get_neg_oob :
    let r := lowerFastFlatArrGetChecked false sampleHeap 1 .tInt (-2) 99
    r.tag = 99 ∧ r.val = 0 ∧ r.rtCalls = 1 ∧ r.usedFastPath = false := by
  decide

/-- Witness 4: Fused `arr[i] else #outOfBounds -> d` on flat OOB returns `d = -7` with `rtCalls = 0`! -/
theorem witness_fused_get_or_default_flat_oob_direct :
    let r := lowerFastFlatArrGetOrDefault false sampleHeap 1 .tInt 10 (-7) 99
    r.val = -7 ∧ r.rtCalls = 0 ∧ r.directOobHit = true ∧ r.directFastHit = false := by
  decide

/-- Witness 5: Fused `arr[i] else #outOfBounds -> d` on flat in-bounds `#f64` returns bits with `rtCalls = 0`. -/
theorem witness_fused_get_or_default_flat_f64_fast :
    let r := lowerFastFlatArrGetOrDefault false sampleHeap 1 .tF64 3 (-1) 99
    r.val = 40 ∧ r.rtCalls = 0 ∧ r.directFastHit = true ∧ r.directOobHit = false := by
  decide

/-- Witness 6: Fused `arr[i] else #outOfBounds -> d` inside `@cryptosafe` uses branchless `IR[#select]`. -/
theorem witness_fused_get_or_default_cryptosafe :
    let rIn := lowerFastFlatArrGetOrDefault true sampleHeap 1 .tInt 3 (-7) 99
    let rOut := lowerFastFlatArrGetOrDefault true sampleHeap 3 .tInt 3 (-7) 99
    let hShort : Heap := { sampleHeap with
      arrs := mapInsert sampleHeap.arrs 1 {
        metaWord := FLAT_SCALAR_EXACT_META, rc := .live 1, len := 1,
        repr := .flat 1 1, elems := [10]
      }
    }
    rIn.val = 40 ∧ rIn.usedBranchlessSelect = true ∧
    rOut.val = -7 ∧ rOut.usedBranchlessSelect = true ∧
    traceGetOrDefault true sampleHeap 1 .tInt 3 = traceGetOrDefault true hShort 1 .tInt 3 := by
  decide

/-- Witness 7: Unique (`rc = 1`) flat store mutates in-place with `rtCalls = 0`, `allocs = 0`, `outPtr = 1`. -/
theorem witness_unique_flat_set_inplace :
    let r := lowerFastFlatArrSet false sampleHeap 1 .tInt 2 (.rawWord 333) 99
    r.tag = 0 ∧ r.outPtr = 1 ∧ r.rtCalls = 0 ∧ r.allocs = 0 ∧ r.usedFastPath = true ∧
    (r.heap.getArr 1).bind (fun o => listGet o.elems 2) = some 333 ∧
    (r.heap.getBuf 1).bind (fun b => listGet b 2) = some 333 := by
  decide

/-- Witness 8: Peeled `#f64` store (`IR_F64_TO_BITS(fv)`) uses `IR[#store_f64]` fast path and writes exact bits. -/
theorem witness_unique_flat_set_peeled_f64 :
    let r := lowerFastFlatArrSet false sampleHeap 1 .tF64 1 (.fromF64Op ⟨4611686018427387904⟩) 99
    r.tag = 0 ∧ r.outPtr = 1 ∧ r.rtCalls = 0 ∧ r.allocs = 0 ∧
    r.usedFastPath = true ∧ r.usedPeeledStoreF64 = true ∧
    (r.heap.getBuf 1).bind (fun b => listGet b 1) = some 4611686018427387904 := by
  decide

/-- Witness 9: Shared (`rc = 3`) flat store triggers COW (`outPtr = 5`, `allocs = 1`),
    decrements original `rc` to `2`, and preserves original `[100, 200, 300, 400]` for aliases! -/
theorem witness_shared_flat_set_cow_alias_safe :
    let r := lowerFastFlatArrSet false sampleHeap 2 .tInt 1 (.rawWord 999) 99
    r.tag = 0 ∧ r.outPtr = 5 ∧ r.allocs = 1 ∧ r.usedFastPath = false ∧
    (r.heap.getArr 2).map (fun o => (o.rc, o.elems)) = some (.live 2, [100, 200, 300, 400]) ∧
    (r.heap.getArr 5).map (fun o => (o.rc, o.elems)) = some (.live 1, [100, 999, 300, 400]) := by
  decide

/-- Witness 10: `elem_rc`-tagged unique flat array (addr 4) forces slow path (`usedFastPath = false`). -/
theorem witness_elem_rc_flat_set_slow :
    let r := lowerFastFlatArrSet false sampleHeap 4 .tInt 0 (.rawWord 55) 99
    r.tag = 0 ∧ r.usedFastPath = false ∧ r.rtCalls = 1 := by
  decide

/-- Witness 11: 6-step read-fold loop over flat array of length 4 (including 2 OOB tail steps
    returning `defaultVal = 1`) computes `10 + 20 + 30 + 40 + 1 + 1 = 102` with `totalRtCalls = 0`! -/
theorem witness_read_fold_loop_flat_with_oob_tail :
    let r := runReadFoldLowered false sampleHeap 1 .tInt 0 6 0 1 99
    r.1 = 102 ∧ r.2.2 = 0 ∧
    (r.1, r.2.1) = runReadFoldSpec sampleHeap 1 .tInt 0 6 0 1 99 := by
  decide

/-- Witness 12: 4-step read-modify-write map loop (`dst[i] := src[i] + 5`) starting from SHARED
    array (addr 2, `rc = 3`) performs **EXACTLY 1** COW allocation total across all 4 iterations,
    preserves original addr 2 untouched, and writes `[15, 25, 35, 45]` to the new unique array! -/
theorem witness_map_loop_shared_cow_amortized_single_alloc :
    let r := runMapLoopLowered false sampleHeap 1 2 .tInt (fun x => x + 5) 0 4 0 99
    r.1 = 5 ∧ r.2.2 = 1 ∧
    (r.2.1.getArr 2).map (fun o => o.elems) = some [100, 200, 300, 400] ∧
    (r.2.1.getArr 5).map (fun o => o.elems) = some [15, 25, 35, 45] := by
  decide

/-- Witness 13: 4-step read-modify-write map loop starting from UNIQUE array (addr 1, `rc = 1`)
    performs **ZERO** allocations (`totalAllocs = 0`) and updates addr 1 in-place! -/
theorem witness_map_loop_unique_zero_alloc :
    let r := runMapLoopLowered false sampleHeap 2 1 .tInt (fun x => x * 2) 0 4 0 99
    r.1 = 1 ∧ r.2.2 = 0 ∧
    (r.2.1.getArr 1).map (fun o => o.elems) = some [200, 400, 600, 800] := by
  decide

end ZedVerify.LowerArrLoopNumFastV3Sound
