/-
  Wave O27c Zero-Trust Lean 4.36.0 Formal Soundness Proofs (`w27c_lean_hashprobemaskhoistsound`):
  Power-of-2 Linear-Probe Hash-Table `(h + 1) & mask` & Key/Value Flat-Array Pointer Hoisting Soundness

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module:     verify/lean/HashProbeMaskHoistSound.lean

  Complete zero-import (`Init` only, zero Mathlib), zero-trust
  (`lean --trust=0 -DwarningAsError=true`), kernel-checked formal proofs
  (zero `sorry`, zero `axiom`, zero `admit`, zero `native_decide`, zero `unsafe`,
  zero `implemented_by`, zero `extern`, zero `partial`, zero warnings) covering:

    Part 1 — Power-of-2 Capacity, Bitmask Arithmetic & Linear-Probe Trajectory Algebra
      - `pow2Cap`, `pow2Mask`, `probeStepMask`, `probeStepMod`, `probeAtMask`, `probeAtMod`
      - `and_pow2_sub_one_eq_mod`, `probeStepMask_eq_probeStepMod`, `probeStepMask_lt_cap`
      - `u64_probeStepMask_eq_mod` (exact 64-bit unsigned wraparound preservation for `k < 64`)
      - `probeAtMask_eq_mod`, `probeAtMask_lt_cap`, `probeAtMask_periodic`
      - `probeAtMask_injective_within_cap`, `probeAtMask_surjective_within_cap`

    Part 2 — Flat-Array Heap Model, Disjoint Key/Value Buffers & Well-Formedness
      - `ELEM_STRIDE`, `elemAddr`, `ArrObj`, `FlatHeap`, `HeapWf`, `DisjointRanges`
      - `TableWf` (power-of-2 capacity `2^k`, flat `keysArr` and `valsArr` of equal length `2^k`,
        non-null, non-wraparound, disjoint key/value backing buffers)
      - `elemAddr_injective`, `flat_rawMem_eq_elem`, `disjointRanges_no_overlap`

    Part 3 — Operational Semantics: Unhoisted Checked Probe vs. Hoisted Direct-Pointer Probe
      - `ArrLoadRes`, `evalArrGet`, `ProbeRes`
      - `probeCheckedLoop`, `probeChecked` (per-iteration null/flat/bounds checks + `% cap`)
      - `PreheaderHoist`, `tryHoistTable` (one-time preheader validation of `keysArr`, `valsArr`, `2^k`)
      - `probeHoistedFastLoop`, `probeHoistedFast` (zero-check raw memory loads + `(h + 1) &&& mask`)
      - `probeHoisted` (preheader guard + fast path with sound fallback to `probeChecked`)

    Part 4 — Main Soundness Theorems (Lookup Equivalence, Termination & Batch Hoisted Aggregation)
      - `hoisted_key_load_eq_checked`, `hoisted_val_load_eq_checked`
      - `probeHoistedFastLoop_eq_probeCheckedLoop`, `probeHoistedFast_eq_probeChecked`
      - `probeHoisted_eq_probeChecked` (unconditional equivalence for all heaps, handles, and inputs)
      - `probeHoistedFast_terminates_of_hasEmpty` (guaranteed `< 2^k` termination when load factor < 1)
      - `rawMemWrite`, `heapUpdateValInPlace`, `tableWf_preserved_by_val_update`
      - `AggEvent`, `stepAggChecked`, `stepAggHoistedFast`, `execBatchAggChecked`, `execBatchAggHoisted`
      - `batch_agg_hoisted_eq_checked` (outer-loop pointer/mask hoisting across arbitrary `N` updates)

    Part 5 — Negative Counterexample & Boundary Necessity Theorems (`¬ ...`)
      - `neg_ctrl_non_pow2_mask_step_unsound` (`cap = 3`, `mask = 2` diverges at `h = 0`)
      - `neg_ctrl_non_pow2_mask_misses_slot_unsound` (`cap = 3`, `mask = 2` never visits slot `1`)
      - `neg_ctrl_zero_cap_unsound` (`cap = 0` violates `idx < cap` bounds invariant)
      - `neg_ctrl_u64_wrap_non_pow2_unsound` (`UInt64` wraparound at `2^64 - 1` breaks `% 3`)
      - `neg_ctrl_mismatched_kv_len_unsound` (`keys.len = 4`, `vals.len = 2` causes OOB value load)
      - `neg_ctrl_non_flat_trie_hoist_unsound` (dropping `isFlat` reads stale raw memory)
      - `neg_ctrl_aliased_kv_buffers_unsound` (aliasing `keysBase = valsBase` corrupts keys on update)
      - `neg_ctrl_reallocated_keys_breaks_hoist_unsound` (mid-loop reallocation invalidates hoisted base/mask)
      - `neg_ctrl_full_table_no_empty_exhausts` (load factor = 1.0 without target key exhausts fuel)

    Part 6 — Executable Kernel-Checked Positive Witnesses (`decide`)
      - Wraparound hit, empty-slot miss, `UInt64` max wraparound, and multi-event batch aggregation

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/HashProbeMaskHoistSound.lean
-/

namespace ZedVerify.HashProbeMaskHoistSound

/-! ============================================================================
    Part 1: Power-of-2 Capacity, Bitmask Arithmetic & Linear-Probe Algebra
    ============================================================================ -/

/-- Power-of-2 table capacity `2^k`. -/
def pow2Cap (k : Nat) : Nat := 2 ^ k

/-- Bitmask `2^k - 1` for a power-of-2 table of capacity `2^k`. -/
def pow2Mask (k : Nat) : Nat := 2 ^ k - 1

/-- Predicate stating that `cap` is an exact power of two (`∃ k, cap = 2^k`). -/
def IsPow2 (cap : Nat) : Prop := ∃ k : Nat, cap = 2 ^ k

/-- Single linear-probe step using bitwise AND with `mask`: `(h + 1) & mask`. -/
def probeStepMask (h mask : Nat) : Nat := (h + 1) &&& mask

/-- Single linear-probe step using Euclidean modulo `cap`: `(h + 1) % cap`. -/
def probeStepMod (h cap : Nat) : Nat := (h + 1) % cap

/-- Iterated linear-probe index after `step` advances from `start &&& mask` using `probeStepMask`. -/
def probeAtMask (start step mask : Nat) : Nat :=
  match step with
  | 0 => start &&& mask
  | s + 1 => probeStepMask (probeAtMask start s mask) mask

/-- Reference linear-probe index after `step` advances from `start` modulo `cap`. -/
def probeAtMod (start step cap : Nat) : Nat :=
  (start + step) % cap

/-- Every power of two `2^k` is strictly positive. -/
theorem pow2Cap_pos (k : Nat) : 0 < pow2Cap k := by
  unfold pow2Cap
  exact Nat.two_pow_pos k

/-- Fundamental bitmask-to-modulo identity: `x &&& (2^k - 1) = x % 2^k`. -/
theorem and_pow2_sub_one_eq_mod (x k : Nat) :
    x &&& pow2Mask k = x % pow2Cap k := by
  unfold pow2Mask pow2Cap
  exact Nat.and_two_pow_sub_one_eq_mod x k

/-- Masking any index by `2^k - 1` produces a strictly in-bounds slot `< 2^k`. -/
theorem and_pow2Mask_lt_cap (x k : Nat) :
    x &&& pow2Mask k < pow2Cap k := by
  rw [and_pow2_sub_one_eq_mod]
  exact Nat.mod_lt x (pow2Cap_pos k)

/-- Single-step equivalence: `(h + 1) &&& (2^k - 1) = (h + 1) % 2^k`. -/
theorem probeStepMask_eq_probeStepMod (h k : Nat) :
    probeStepMask h (pow2Mask k) = probeStepMod h (pow2Cap k) := by
  unfold probeStepMask probeStepMod
  exact and_pow2_sub_one_eq_mod (h + 1) k

/-- Single masked probe step is always strictly in bounds (`< 2^k`). -/
theorem probeStepMask_lt_cap (h k : Nat) :
    probeStepMask h (pow2Mask k) < pow2Cap k := by
  rw [probeStepMask_eq_probeStepMod]
  unfold probeStepMod
  exact Nat.mod_lt (h + 1) (pow2Cap_pos k)

/-- Machine-word (`UInt64`) single-step equivalence:
    For any `k < 64`, 64-bit unsigned `(h + 1) &&& (2^k - 1)` equals `(h.toNat + 1) % 2^k`,
    even when `h = 2^64 - 1` wraps around to `0` in `UInt64`, because `2^k ∣ 2^64`. -/
theorem u64_probeStepMask_eq_mod (h : UInt64) (k : Nat) (hk : k < 64) :
    ((h + 1) &&& UInt64.ofNat (pow2Mask k)).toNat = (h.toNat + 1) % pow2Cap k := by
  have hmask_lt : pow2Mask k < 2 ^ 64 := by
    unfold pow2Mask
    have hpow : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  have hof : (UInt64.ofNat (pow2Mask k)).toNat = pow2Mask k := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt hmask_lt
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.toNat_and, UInt64.toNat_add, h1, hof, and_pow2_sub_one_eq_mod]
  unfold pow2Cap
  have hdvd : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  exact Nat.mod_mod_of_dvd (h.toNat + 1) hdvd

/-- Multi-step trajectory equivalence: `step` masked advances from `start &&& mask`
    land on the exact same slot as `(start + step) % 2^k`. -/
theorem probeAtMask_eq_mod (start step k : Nat) :
    probeAtMask start step (pow2Mask k) = probeAtMod start step (pow2Cap k) := by
  induction step with
  | zero =>
    simp [probeAtMask, probeAtMod, and_pow2_sub_one_eq_mod]
  | succ s ih =>
    simp only [probeAtMask]
    rw [ih, probeStepMask_eq_probeStepMod]
    unfold probeStepMod probeAtMod
    rw [Nat.mod_add_mod, Nat.add_assoc]

/-- Every slot along the masked linear-probe trajectory is strictly in bounds (`< 2^k`). -/
theorem probeAtMask_lt_cap (start step k : Nat) :
    probeAtMask start step (pow2Mask k) < pow2Cap k := by
  rw [probeAtMask_eq_mod]
  unfold probeAtMod
  exact Nat.mod_lt (start + step) (pow2Cap_pos k)

/-- Periodicity: advancing by `2^k` steps returns to the exact same slot. -/
theorem probeAtMask_periodic (start step k : Nat) :
    probeAtMask start (step + pow2Cap k) (pow2Mask k) =
      probeAtMask start step (pow2Mask k) := by
  rw [probeAtMask_eq_mod, probeAtMask_eq_mod]
  unfold probeAtMod
  rw [← Nat.add_assoc, Nat.add_mod_right]

/-- Injectivity within one full cycle (`s₁, s₂ < 2^k`): no slot is visited twice
    before all `2^k` slots have been visited. -/
theorem probeAtMask_injective_within_cap (start s₁ s₂ k : Nat)
    (h1 : s₁ < pow2Cap k) (h2 : s₂ < pow2Cap k)
    (heq : probeAtMask start s₁ (pow2Mask k) = probeAtMask start s₂ (pow2Mask k)) :
    s₁ = s₂ := by
  rw [probeAtMask_eq_mod, probeAtMask_eq_mod] at heq
  unfold probeAtMod at heq
  have hcap := pow2Cap_pos k
  have hmod1 : (start % pow2Cap k + s₁) % pow2Cap k = (start % pow2Cap k + s₂) % pow2Cap k := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    exact heq
  have hr : start % pow2Cap k < pow2Cap k := Nat.mod_lt start hcap
  by_cases hc1 : start % pow2Cap k + s₁ < pow2Cap k <;>
  by_cases hc2 : start % pow2Cap k + s₂ < pow2Cap k
  · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hmod1
    omega
  · have hsub2 : (start % pow2Cap k + s₂) % pow2Cap k = start % pow2Cap k + s₂ - pow2Cap k := by
      have hge : pow2Cap k ≤ start % pow2Cap k + s₂ := by omega
      have hlt : start % pow2Cap k + s₂ - pow2Cap k < pow2Cap k := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
    rw [Nat.mod_eq_of_lt hc1, hsub2] at hmod1
    omega
  · have hsub1 : (start % pow2Cap k + s₁) % pow2Cap k = start % pow2Cap k + s₁ - pow2Cap k := by
      have hge : pow2Cap k ≤ start % pow2Cap k + s₁ := by omega
      have hlt : start % pow2Cap k + s₁ - pow2Cap k < pow2Cap k := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
    rw [hsub1, Nat.mod_eq_of_lt hc2] at hmod1
    omega
  · have hsub1 : (start % pow2Cap k + s₁) % pow2Cap k = start % pow2Cap k + s₁ - pow2Cap k := by
      have hge : pow2Cap k ≤ start % pow2Cap k + s₁ := by omega
      have hlt : start % pow2Cap k + s₁ - pow2Cap k < pow2Cap k := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
    have hsub2 : (start % pow2Cap k + s₂) % pow2Cap k = start % pow2Cap k + s₂ - pow2Cap k := by
      have hge : pow2Cap k ≤ start % pow2Cap k + s₂ := by omega
      have hlt : start % pow2Cap k + s₂ - pow2Cap k < pow2Cap k := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
    rw [hsub1, hsub2] at hmod1
    omega

/-- Surjectivity within one full cycle: every slot `j < 2^k` is reached by
    masked linear probing in strictly fewer than `2^k` steps. -/
theorem probeAtMask_surjective_within_cap (start j k : Nat) (hj : j < pow2Cap k) :
    ∃ s : Nat, s < pow2Cap k ∧ probeAtMask start s (pow2Mask k) = j := by
  have hcap := pow2Cap_pos k
  let r := start % pow2Cap k
  have hr : r < pow2Cap k := Nat.mod_lt start hcap
  let s := (j + pow2Cap k - r) % pow2Cap k
  refine ⟨s, Nat.mod_lt _ hcap, ?_⟩
  rw [probeAtMask_eq_mod]
  unfold probeAtMod
  have hadd : (start + s) % pow2Cap k = (r + (j + pow2Cap k - r)) % pow2Cap k := by
    calc (start + s) % pow2Cap k
        = (start % pow2Cap k + s % pow2Cap k) % pow2Cap k := Nat.add_mod start s (pow2Cap k)
      _ = (r + (j + pow2Cap k - r) % pow2Cap k) % pow2Cap k := by
          simp only [r, s, Nat.mod_mod]
      _ = (r + (j + pow2Cap k - r)) % pow2Cap k := by
          rw [Nat.add_mod_mod]
  rw [hadd]
  have hcancel : r + (j + pow2Cap k - r) = j + pow2Cap k := by omega
  rw [hcancel, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-! ============================================================================
    Part 2: Flat-Array Heap Model, Disjoint Key/Value Buffers & Well-Formedness
    ============================================================================ -/

/-- Element byte stride in `zedc` flat arrays (`8` bytes per 64-bit slot). -/
def ELEM_STRIDE : Nat := 8

/-- Byte address of element `i` in a flat array starting at `baseAddr`. -/
def elemAddr (baseAddr i : Nat) : Nat := baseAddr + i * ELEM_STRIDE

/-- Runtime array object descriptor (flat contiguous buffer or legacy trie). -/
structure ArrObj where
  isFlat   : Bool
  baseAddr : Nat
  len      : Nat
  elems    : List Int
  rc       : Nat
  deriving DecidableEq, Repr

/-- Raw byte-addressed memory map (stores 64-bit integer values at element addresses). -/
abbrev RawMem := Nat → Int

/-- Runtime array handle (`0` denotes null). -/
abbrev ArrHandle := Nat

/-- Two-tier runtime heap: object table + flat raw memory. -/
structure FlatHeap where
  objs   : ArrHandle → Option ArrObj
  rawMem : RawMem

/-- Disjointness of two contiguous flat-array byte address ranges. -/
def DisjointRanges (base₁ len₁ base₂ len₂ : Nat) : Prop :=
  base₁ + len₁ * ELEM_STRIDE ≤ base₂ ∨ base₂ + len₂ * ELEM_STRIDE ≤ base₁

/-- Structural well-formedness of a `FlatHeap`:
    - Handle `0` is always null.
    - Every array object has `elems.length = len`.
    - Every flat array has non-null `baseAddr`, no 64-bit address wraparound,
      and exact agreement between `rawMem (elemAddr baseAddr i)` and `elems[i]!`. -/
structure HeapWf (h : FlatHeap) : Prop where
  null_unmapped : h.objs 0 = none
  len_exact : ∀ (ptr : ArrHandle) (obj : ArrObj),
    h.objs ptr = some obj → obj.elems.length = obj.len
  flat_base_nonzero : ∀ (ptr : ArrHandle) (obj : ArrObj),
    h.objs ptr = some obj → obj.isFlat = true → obj.baseAddr > 0
  flat_no_wrap : ∀ (ptr : ArrHandle) (obj : ArrObj),
    h.objs ptr = some obj → obj.isFlat = true →
      obj.baseAddr + obj.len * ELEM_STRIDE < UInt64.size
  flat_mem_agrees : ∀ (ptr : ArrHandle) (obj : ArrObj),
    h.objs ptr = some obj → obj.isFlat = true →
      ∀ i : Nat, i < obj.len →
        h.rawMem (elemAddr obj.baseAddr i) = obj.elems[i]!

/-- Well-formedness of a power-of-2 linear-probe hash table backed by parallel flat
    `keysArr` (`kObj`) and `valsArr` (`vObj`) buffers of identical length `2^k`. -/
structure TableWf (h : FlatHeap) (keysH valsH : ArrHandle)
    (kObj vObj : ArrObj) (k : Nat) : Prop where
  heap_wf     : HeapWf h
  k_lt_64     : k < 64
  keys_some   : h.objs keysH = some kObj
  vals_some   : h.objs valsH = some vObj
  keys_flat   : kObj.isFlat = true
  vals_flat   : vObj.isFlat = true
  keys_len    : kObj.len = pow2Cap k
  vals_len    : vObj.len = pow2Cap k
  handles_ne  : keysH ≠ valsH
  disjoint_kv : DisjointRanges kObj.baseAddr kObj.len vObj.baseAddr vObj.len

/-- Element address calculation is injective in the index `i`. -/
theorem elemAddr_injective (base i j : Nat) (h : elemAddr base i = elemAddr base j) :
    i = j := by
  unfold elemAddr ELEM_STRIDE at h
  omega

/-- Disjoint ranges never share an element address for any in-bounds indices. -/
theorem disjointRanges_no_overlap (b₁ l₁ b₂ l₂ i j : Nat)
    (hdisj : DisjointRanges b₁ l₁ b₂ l₂)
    (hi : i < l₁) (hj : j < l₂) :
    elemAddr b₁ i ≠ elemAddr b₂ j := by
  unfold DisjointRanges elemAddr ELEM_STRIDE at *
  rcases hdisj with hle | hle <;> omega

/-- For a well-formed flat array, raw memory at `elemAddr baseAddr i` equals `elems[i]!`. -/
theorem flat_rawMem_eq_elem (h : FlatHeap) (hwf : HeapWf h)
    (ptr : ArrHandle) (obj : ArrObj)
    (hobj : h.objs ptr = some obj) (hflat : obj.isFlat = true)
    (i : Nat) (hi : i < obj.len) :
    h.rawMem (elemAddr obj.baseAddr i) = obj.elems[i]! :=
  hwf.flat_mem_agrees ptr obj hobj hflat i hi

/-! ============================================================================
    Part 3: Operational Semantics — Checked Probe vs. Hoisted Direct-Pointer Probe
    ============================================================================ -/

/-- Result of a checked array element load (`s1_arr_get`). -/
inductive ArrLoadRes where
  | ok (val : Int)
  | nullErr
  | oob
  deriving DecidableEq, Repr

/-- Checked array load semantics: verifies non-null handle and `idx < obj.len`. -/
def evalArrGet (h : FlatHeap) (ptr : ArrHandle) (idx : Nat) : ArrLoadRes :=
  if ptr == 0 then .nullErr
  else
    match h.objs ptr with
    | none => .nullErr
    | some obj =>
      if idx < obj.len then .ok obj.elems[idx]!
      else .oob

/-- Result of linear-probe hash-table lookup. -/
inductive ProbeRes where
  | found (slot : Nat) (val : Int)
  | notFound (emptySlot : Nat)
  | exhausted
  | fault
  deriving DecidableEq, Repr

/-- Unhoisted checked linear-probe loop:
    Performs full `evalArrGet` (null + tag + bounds check) on `keysH` and `valsH`
    and uses Euclidean modulo `(idx + 1) % cap` on every probe step. -/
def probeCheckedLoop (h : FlatHeap) (keysH valsH : ArrHandle)
    (cap : Nat) (emptyKey targetKey : Int) (idx : Nat) : Nat → ProbeRes
  | 0 => .exhausted
  | fuel + 1 =>
    match evalArrGet h keysH idx with
    | .ok slotKey =>
      if slotKey == targetKey then
        match evalArrGet h valsH idx with
        | .ok v => .found idx v
        | _ => .fault
      else if slotKey == emptyKey then
        .notFound idx
      else
        probeCheckedLoop h keysH valsH cap emptyKey targetKey
          (probeStepMod idx cap) fuel
    | _ => .fault

/-- Top-level unhoisted checked probe entry point starting from `startHash % cap`. -/
def probeChecked (h : FlatHeap) (keysH valsH : ArrHandle)
    (cap : Nat) (emptyKey targetKey : Int) (startHash fuel : Nat) : ProbeRes :=
  if cap == 0 then .fault
  else probeCheckedLoop h keysH valsH cap emptyKey targetKey (startHash % cap) fuel

/-- Preheader-hoisted flat-array pointers and power-of-2 bitmask. -/
structure PreheaderHoist where
  keysBase : Nat
  valsBase : Nat
  mask     : Nat
  deriving DecidableEq, Repr

/-- Decidable check verifying that `cap = 2^k` for a given exponent `k` with `k < 64`. -/
def isValidPow2Exp (cap k : Nat) : Bool :=
  decide (k < 64) && decide (cap = pow2Cap k)

/-- Preheader validation & pointer/mask hoisting guard:
    Validates once before the loop that `keysH` and `valsH` are non-null flat arrays
    of length `cap = 2^k` (`k < 64`), returning hoisted `(keysBase, valsBase, 2^k - 1)`. -/
def tryHoistTable (h : FlatHeap) (keysH valsH : ArrHandle) (cap k : Nat) :
    Option PreheaderHoist :=
  if !isValidPow2Exp cap k || keysH == 0 || valsH == 0 then none
  else
    match h.objs keysH, h.objs valsH with
    | some kObj, some vObj =>
      if kObj.isFlat && vObj.isFlat && kObj.len == cap && vObj.len == cap then
        some { keysBase := kObj.baseAddr, valsBase := vObj.baseAddr, mask := pow2Mask k }
      else
        none
    | _, _ => none

/-- Hoisted fast-path linear-probe loop:
    Uses direct raw memory loads `h.rawMem (keysBase + idx * 8)` and
    `h.rawMem (valsBase + idx * 8)` with ZERO per-iteration null/flat/bounds checks
    and bitwise-AND step `(idx + 1) &&& mask`. -/
def probeHoistedFastLoop (raw : RawMem) (hoist : PreheaderHoist)
    (emptyKey targetKey : Int) (idx : Nat) : Nat → ProbeRes
  | 0 => .exhausted
  | fuel + 1 =>
    let slotKey := raw (elemAddr hoist.keysBase idx)
    if slotKey == targetKey then
      .found idx (raw (elemAddr hoist.valsBase idx))
    else if slotKey == emptyKey then
      .notFound idx
    else
      probeHoistedFastLoop raw hoist emptyKey targetKey
        (probeStepMask idx hoist.mask) fuel

/-- Top-level hoisted fast-path entry point starting at `startHash &&& hoist.mask`. -/
def probeHoistedFast (raw : RawMem) (hoist : PreheaderHoist)
    (emptyKey targetKey : Int) (startHash fuel : Nat) : ProbeRes :=
  probeHoistedFastLoop raw hoist emptyKey targetKey (startHash &&& hoist.mask) fuel

/-- Complete hoisted probe lowering: runs the one-time preheader guard `tryHoistTable`;
    executes `probeHoistedFast` on success and falls back to `probeChecked` otherwise. -/
def probeHoisted (h : FlatHeap) (keysH valsH : ArrHandle)
    (cap k : Nat) (emptyKey targetKey : Int) (startHash fuel : Nat) : ProbeRes :=
  match tryHoistTable h keysH valsH cap k with
  | some hoist => probeHoistedFast h.rawMem hoist emptyKey targetKey startHash fuel
  | none => probeChecked h keysH valsH cap emptyKey targetKey startHash fuel

/-! ============================================================================
    Part 4: Main Soundness Theorems (Lookup, Termination & Batch Hoisted Updates)
    ============================================================================ -/

/-- Checked load on a well-formed non-null flat array at an in-bounds index
    equals the direct raw memory load at `elemAddr baseAddr idx`. -/
theorem evalArrGet_eq_rawMem (h : FlatHeap) (hwf : HeapWf h)
    (ptr : ArrHandle) (obj : ArrObj)
    (hptr : ptr ≠ 0) (hobj : h.objs ptr = some obj)
    (hflat : obj.isFlat = true) (idx : Nat) (hidx : idx < obj.len) :
    evalArrGet h ptr idx = .ok (h.rawMem (elemAddr obj.baseAddr idx)) := by
  unfold evalArrGet
  have hbeq : (ptr == 0) = false := beq_false_of_ne hptr
  rw [hbeq]
  simp only [Bool.false_eq_true, ↓reduceIte, hobj, hidx]
  rw [flat_rawMem_eq_elem h hwf ptr obj hobj hflat idx hidx]

/-- Preheader hoist succeeds with exact `(keysBase, valsBase, pow2Mask k)`
    whenever `TableWf h keysH valsH kObj vObj k` holds. -/
theorem tryHoistTable_of_tableWf (h : FlatHeap) (keysH valsH : ArrHandle)
    (kObj vObj : ArrObj) (k : Nat)
    (twf : TableWf h keysH valsH kObj vObj k) :
    tryHoistTable h keysH valsH (pow2Cap k) k =
      some { keysBase := kObj.baseAddr
           , valsBase := vObj.baseAddr
           , mask := pow2Mask k } := by
  have hk_ne : keysH ≠ 0 := by
    intro h0
    have hks := twf.keys_some
    rw [h0, twf.heap_wf.null_unmapped] at hks
    cases hks
  have hv_ne : valsH ≠ 0 := by
    intro h0
    have hvs := twf.vals_some
    rw [h0, twf.heap_wf.null_unmapped] at hvs
    cases hvs
  unfold tryHoistTable isValidPow2Exp
  have h1 : decide (k < 64) = true := decide_eq_true twf.k_lt_64
  have h3 : (keysH == 0) = false := beq_false_of_ne hk_ne
  have h4 : (valsH == 0) = false := beq_false_of_ne hv_ne
  simp [h1, h3, h4, twf.keys_some, twf.vals_some, twf.keys_flat, twf.vals_flat,
    twf.keys_len, twf.vals_len]

/-- Per-step direct key load soundness: raw memory load at `keysBase + idx * 8`
    equals `evalArrGet h keysH idx` for any `idx < 2^k`. -/
theorem hoisted_key_load_eq_checked (h : FlatHeap) (keysH valsH : ArrHandle)
    (kObj vObj : ArrObj) (k : Nat)
    (twf : TableWf h keysH valsH kObj vObj k) (idx : Nat) (hidx : idx < pow2Cap k) :
    evalArrGet h keysH idx = .ok (h.rawMem (elemAddr kObj.baseAddr idx)) := by
  have hk_ne : keysH ≠ 0 := by
    intro h0
    have hks := twf.keys_some
    rw [h0, twf.heap_wf.null_unmapped] at hks
    cases hks
  have hidx' : idx < kObj.len := by rw [twf.keys_len]; exact hidx
  exact evalArrGet_eq_rawMem h twf.heap_wf keysH kObj hk_ne twf.keys_some twf.keys_flat idx hidx'

/-- Per-step direct value load soundness: raw memory load at `valsBase + idx * 8`
    equals `evalArrGet h valsH idx` for any `idx < 2^k`. -/
theorem hoisted_val_load_eq_checked (h : FlatHeap) (keysH valsH : ArrHandle)
    (kObj vObj : ArrObj) (k : Nat)
    (twf : TableWf h keysH valsH kObj vObj k) (idx : Nat) (hidx : idx < pow2Cap k) :
    evalArrGet h valsH idx = .ok (h.rawMem (elemAddr vObj.baseAddr idx)) := by
  have hv_ne : valsH ≠ 0 := by
    intro h0
    have hvs := twf.vals_some
    rw [h0, twf.heap_wf.null_unmapped] at hvs
    cases hvs
  have hidx' : idx < vObj.len := by rw [twf.vals_len]; exact hidx
  exact evalArrGet_eq_rawMem h twf.heap_wf valsH vObj hv_ne twf.vals_some twf.vals_flat idx hidx'

/-- Core inductive loop simulation: starting from any in-bounds `idx < 2^k`,
    `probeHoistedFastLoop` with `(idx + 1) &&& (2^k - 1)` and direct raw loads
    is observationally identical to `probeCheckedLoop` for any fuel budget. -/
theorem probeHoistedFastLoop_eq_probeCheckedLoop
    (h : FlatHeap) (hwf : HeapWf h) (keysH valsH : ArrHandle)
    (kObj vObj : ArrObj) (k : Nat)
    (hk_ne : keysH ≠ 0) (hv_ne : valsH ≠ 0)
    (hk_some : h.objs keysH = some kObj) (hv_some : h.objs valsH = some vObj)
    (hk_flat : kObj.isFlat = true) (hv_flat : vObj.isFlat = true)
    (hk_len : kObj.len = pow2Cap k) (hv_len : vObj.len = pow2Cap k)
    (emptyKey targetKey : Int) (fuel : Nat) :
    ∀ idx : Nat, idx < pow2Cap k →
      probeHoistedFastLoop h.rawMem
        { keysBase := kObj.baseAddr, valsBase := vObj.baseAddr, mask := pow2Mask k }
        emptyKey targetKey idx fuel =
      probeCheckedLoop h keysH valsH (pow2Cap k) emptyKey targetKey idx fuel := by
  induction fuel with
  | zero =>
    intro idx _
    rfl
  | succ f ih =>
    intro idx hidx
    unfold probeHoistedFastLoop probeCheckedLoop
    have hk_load : evalArrGet h keysH idx = .ok (h.rawMem (elemAddr kObj.baseAddr idx)) := by
      have hidx' : idx < kObj.len := by rw [hk_len]; exact hidx
      exact evalArrGet_eq_rawMem h hwf keysH kObj hk_ne hk_some hk_flat idx hidx'
    have hv_load : evalArrGet h valsH idx = .ok (h.rawMem (elemAddr vObj.baseAddr idx)) := by
      have hidx' : idx < vObj.len := by rw [hv_len]; exact hidx
      exact evalArrGet_eq_rawMem h hwf valsH vObj hv_ne hv_some hv_flat idx hidx'
    rw [hk_load]
    dsimp only
    by_cases hhit : (h.rawMem (elemAddr kObj.baseAddr idx) == targetKey) = true
    · simp only [hhit, ↓reduceIte, hv_load]
    · simp only [hhit, Bool.false_eq_true, ↓reduceIte]
      by_cases hemp : (h.rawMem (elemAddr kObj.baseAddr idx) == emptyKey) = true
      · simp only [hemp, ↓reduceIte]
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
        rw [probeStepMask_eq_probeStepMod]
        have hnext_lt : probeStepMod idx (pow2Cap k) < pow2Cap k := by
          unfold probeStepMod
          exact Nat.mod_lt (idx + 1) (pow2Cap_pos k)
        exact ih (probeStepMod idx (pow2Cap k)) hnext_lt

/-- Fast-path exactness theorem: under `TableWf`, `probeHoistedFast` matches `probeChecked`
    for every starting hash, target key, and fuel budget. -/
theorem probeHoistedFast_eq_probeChecked
    (h : FlatHeap) (keysH valsH : ArrHandle) (kObj vObj : ArrObj) (k : Nat)
    (twf : TableWf h keysH valsH kObj vObj k)
    (emptyKey targetKey : Int) (startHash fuel : Nat) :
    probeHoistedFast h.rawMem
      { keysBase := kObj.baseAddr
      , valsBase := vObj.baseAddr
      , mask := pow2Mask k }
      emptyKey targetKey startHash fuel =
    probeChecked h keysH valsH (pow2Cap k) emptyKey targetKey startHash fuel := by
  have hk_ne : keysH ≠ 0 := by
    intro h0
    have hks := twf.keys_some
    rw [h0, twf.heap_wf.null_unmapped] at hks
    cases hks
  have hv_ne : valsH ≠ 0 := by
    intro h0
    have hvs := twf.vals_some
    rw [h0, twf.heap_wf.null_unmapped] at hvs
    cases hvs
  unfold probeHoistedFast probeChecked
  have hcap_ne : (pow2Cap k == 0) = false :=
    beq_false_of_ne (Nat.ne_of_gt (pow2Cap_pos k))
  rw [hcap_ne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [and_pow2_sub_one_eq_mod]
  exact probeHoistedFastLoop_eq_probeCheckedLoop h twf.heap_wf keysH valsH
    kObj vObj k hk_ne hv_ne twf.keys_some twf.vals_some
    twf.keys_flat twf.vals_flat twf.keys_len twf.vals_len
    emptyKey targetKey fuel (startHash % pow2Cap k) (Nat.mod_lt startHash (pow2Cap_pos k))

/-- MAIN SOUNDNESS THEOREM:
    For ANY well-formed heap `h`, ANY handles `keysH`, `valsH` (flat, trie, null, or
    mismatched length), ANY `cap`, `k`, `emptyKey`, `targetKey`, `startHash`, and `fuel`,
    the hoisted probe lowering `probeHoisted` is 100% observationally equivalent to
    the unhoisted checked probe `probeChecked`. -/
theorem probeHoisted_eq_probeChecked
    (h : FlatHeap) (hwf : HeapWf h) (keysH valsH : ArrHandle)
    (cap k : Nat) (emptyKey targetKey : Int) (startHash fuel : Nat) :
    probeHoisted h keysH valsH cap k emptyKey targetKey startHash fuel =
    probeChecked h keysH valsH cap emptyKey targetKey startHash fuel := by
  unfold probeHoisted
  cases htry : tryHoistTable h keysH valsH cap k with
  | none =>
    rfl
  | some hoist =>
    unfold tryHoistTable isValidPow2Exp at htry
    by_cases hguard : (!(decide (k < 64) && decide (cap = pow2Cap k)) || keysH == 0 || valsH == 0) = true
    · rw [hguard] at htry
      simp at htry
    · rw [Bool.not_eq_true] at hguard
      simp only [hguard, Bool.false_eq_true, ↓reduceIte] at htry
      have hguard_parts :
          (decide (k < 64) && decide (cap = pow2Cap k)) = true ∧
          (keysH == 0) = false ∧ (valsH == 0) = false := by
        cases h0 : (decide (k < 64) && decide (cap = pow2Cap k)) <;>
        cases h1 : (keysH == 0) <;>
        cases h2 : (valsH == 0) <;>
        simp_all
      have hcap_eq : cap = pow2Cap k := by
        have hdec : decide (cap = pow2Cap k) = true := (Bool.and_eq_true _ _).mp hguard_parts.1 |>.2
        exact of_decide_eq_true hdec
      have hk_ne : keysH ≠ 0 := by
        intro h0; rw [h0] at hguard_parts; simp at hguard_parts
      have hv_ne : valsH ≠ 0 := by
        intro h0; rw [h0] at hguard_parts; simp at hguard_parts
      cases hk_obj : h.objs keysH with
      | none => simp [hk_obj] at htry
      | some kObj =>
        cases hv_obj : h.objs valsH with
        | none => simp [hk_obj, hv_obj] at htry
        | some vObj =>
          simp only [hk_obj, hv_obj] at htry
          by_cases hcond : (kObj.isFlat && vObj.isFlat && (kObj.len == cap) && (vObj.len == cap)) = true
          · simp only [hcond, ↓reduceIte, Option.some.injEq] at htry
            subst htry
            subst hcap_eq
            have hparts : ((kObj.isFlat = true ∧ vObj.isFlat = true) ∧
                kObj.len = pow2Cap k) ∧ vObj.len = pow2Cap k := by
              simpa [Bool.and_eq_true, beq_iff_eq] using hcond
            unfold probeHoistedFast probeChecked
            have hcap_ne : (pow2Cap k == 0) = false :=
              beq_false_of_ne (Nat.ne_of_gt (pow2Cap_pos k))
            rw [hcap_ne]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [and_pow2_sub_one_eq_mod]
            exact probeHoistedFastLoop_eq_probeCheckedLoop h hwf keysH valsH
              kObj vObj k hk_ne hv_ne hk_obj hv_obj
              hparts.1.1.1 hparts.1.1.2 hparts.1.2 hparts.2
              emptyKey targetKey fuel (startHash % pow2Cap k) (Nat.mod_lt startHash (pow2Cap_pos k))
          · simp [hcond] at htry

/-- Helper lemma: if `probeHoistedFastLoop` stops at an empty slot within `s` steps,
    it never returns `.exhausted` when given fuel `> s`. -/
theorem probeHoistedFastLoop_not_exhausted_of_empty_within
    (raw : RawMem) (hoist : PreheaderHoist) (emptyKey targetKey : Int)
    (k : Nat) (hmask : hoist.mask = pow2Mask k) :
    ∀ (fuel s start : Nat), s < fuel →
      raw (elemAddr hoist.keysBase (probeAtMask start s (pow2Mask k))) = emptyKey →
      probeHoistedFastLoop raw hoist emptyKey targetKey
        (start &&& pow2Mask k) fuel ≠ .exhausted := by
  intro fuel
  induction fuel with
  | zero =>
    intro s _ hs
    omega
  | succ f ih =>
    intro s start hs hemp
    unfold probeHoistedFastLoop
    by_cases hhit : (raw (elemAddr hoist.keysBase (start &&& pow2Mask k)) == targetKey) = true
    · simp [hhit]
    · simp only [hhit, Bool.false_eq_true, ↓reduceIte]
      by_cases his_emp : (raw (elemAddr hoist.keysBase (start &&& pow2Mask k)) == emptyKey) = true
      · simp [his_emp]
      · simp only [his_emp, Bool.false_eq_true, ↓reduceIte]
        cases s with
        | zero =>
          simp only [probeAtMask] at hemp
          rw [hemp] at his_emp
          simp at his_emp
        | succ s' =>
          rw [hmask]
          have hstep_eq : probeStepMask (start &&& pow2Mask k) (pow2Mask k) =
              (start + 1) &&& pow2Mask k := by
            rw [probeStepMask_eq_probeStepMod, and_pow2_sub_one_eq_mod, and_pow2_sub_one_eq_mod]
            unfold probeStepMod
            exact Nat.mod_add_mod start (pow2Cap k) 1
          rw [hstep_eq]
          have hemp' : raw (elemAddr hoist.keysBase (probeAtMask (start + 1) s' (pow2Mask k))) = emptyKey := by
            have hidx_eq : probeAtMask (start + 1) s' (pow2Mask k) =
                probeAtMask start (s' + 1) (pow2Mask k) := by
              rw [probeAtMask_eq_mod, probeAtMask_eq_mod]
              unfold probeAtMod
              congr 1
              omega
            rw [hidx_eq]
            exact hemp
          exact ih s' (start + 1) (by omega) hemp'

/-- GUARANTEED TERMINATION THEOREM (Load Factor < 1):
    If a well-formed power-of-2 table has at least one empty slot (`∃ j < 2^k`),
    then `probeHoistedFast` with fuel `2^k` NEVER exhausts — it always terminates
    with `.found` or `.notFound`. -/
theorem probeHoistedFast_terminates_of_hasEmpty
    (h : FlatHeap) (keysH valsH : ArrHandle) (kObj vObj : ArrObj) (k : Nat)
    (twf : TableWf h keysH valsH kObj vObj k)
    (emptyKey targetKey : Int) (startHash : Nat)
    (hEmpty : ∃ j : Nat, j < pow2Cap k ∧ kObj.elems[j]! = emptyKey) :
    probeHoistedFast h.rawMem
      { keysBase := kObj.baseAddr
      , valsBase := vObj.baseAddr
      , mask := pow2Mask k }
      emptyKey targetKey startHash (pow2Cap k) ≠ .exhausted := by
  rcases hEmpty with ⟨j, hj_lt, hj_emp⟩
  rcases probeAtMask_surjective_within_cap startHash j k hj_lt with ⟨s, hs_lt, hs_eq⟩
  unfold probeHoistedFast
  apply probeHoistedFastLoop_not_exhausted_of_empty_within
    h.rawMem
    { keysBase := kObj.baseAddr
    , valsBase := vObj.baseAddr
    , mask := pow2Mask k }
    emptyKey targetKey k rfl (pow2Cap k) s startHash hs_lt
  rw [hs_eq]
  have hj_len : j < kObj.len := by rw [twf.keys_len]; exact hj_lt
  change h.rawMem (elemAddr kObj.baseAddr j) = emptyKey
  rw [flat_rawMem_eq_elem h twf.heap_wf keysH kObj twf.keys_some twf.keys_flat j hj_len]
  exact hj_emp

/-! ============================================================================
    Part 4b: Disjoint-Buffer In-Place Value Updates & Outer-Loop Batch Hoisting
    ============================================================================ -/

/-- Pointwise write to raw memory at byte address `addr`. -/
def rawMemWrite (raw : RawMem) (addr : Nat) (v : Int) : RawMem :=
  fun a => if a == addr then v else raw a

/-- In-place update of `valsH[idx] := newVal` in `FlatHeap` (unique `rc = 1` flat array,
    no reallocation, `baseAddr` and `len` unchanged). -/
def heapUpdateValInPlace (h : FlatHeap) (valsH : ArrHandle) (idx : Nat) (newVal : Int) :
    FlatHeap :=
  match h.objs valsH with
  | none => h
  | some vObj =>
    if vObj.isFlat && idx < vObj.len then
      let vObj' : ArrObj := { vObj with elems := vObj.elems.set idx newVal }
      { objs := fun p => if p == valsH then some vObj' else h.objs p
      , rawMem := rawMemWrite h.rawMem (elemAddr vObj.baseAddr idx) newVal }
    else h

/-- Helper: `List.getElem!` after `List.set` at index `idx` within bounds. -/
theorem list_getElem!_set_eq (xs : List Int) (idx : Nat) (v : Int) (hidx : idx < xs.length) :
    (xs.set idx v)[idx]! = v := by
  have hlt : idx < (xs.set idx v).length := by simp [hidx]
  simp [getElem!_pos (xs.set idx v) idx hlt]

/-- Helper: `List.getElem!` after `List.set` at a distinct index `i ≠ idx`. -/
theorem list_getElem!_set_ne (xs : List Int) (idx i : Nat) (v : Int)
    (hi : i < xs.length) (hne : i ≠ idx) :
    (xs.set idx v)[i]! = xs[i]! := by
  have hlt : i < (xs.set idx v).length := by simp [hi]
  rw [getElem!_pos (xs.set idx v) i hlt, getElem!_pos xs i hi]
  exact List.getElem_set_ne (Ne.symm hne) hlt

/-- Disjointness of a flat array's backing buffer from all other flat objects in the heap
    (standard no-alias invariant for distinct heap allocations). -/
def HeapNoAlias (h : FlatHeap) (targetH : ArrHandle) (targetObj : ArrObj) : Prop :=
  ∀ (p : ArrHandle) (obj : ArrObj),
    p ≠ targetH → h.objs p = some obj → obj.isFlat = true →
      DisjointRanges targetObj.baseAddr targetObj.len obj.baseAddr obj.len

/-- FRAME PRESERVATION THEOREM:
    Updating `valsArr[idx]` in place (with disjoint backing buffers) preserves `TableWf`,
    keeps `keysBase`, `valsBase`, and `mask` completely invariant, and leaves every
    `keysArr` element untouched. -/
theorem tableWf_preserved_by_val_update
    (h : FlatHeap) (keysH valsH : ArrHandle) (kObj vObj : ArrObj) (k : Nat)
    (twf : TableWf h keysH valsH kObj vObj k)
    (hnoalias : HeapNoAlias h valsH vObj)
    (idx : Nat) (hidx : idx < pow2Cap k) (newVal : Int) :
    TableWf (heapUpdateValInPlace h valsH idx newVal) keysH valsH
      kObj { vObj with elems := vObj.elems.set idx newVal } k := by
  have hidx_v : idx < vObj.len := by rw [twf.vals_len]; exact hidx
  have hv_ne0 : valsH ≠ 0 := by
    intro h0; have hvs := twf.vals_some; rw [h0, twf.heap_wf.null_unmapped] at hvs; cases hvs
  let vObj' : ArrObj := { vObj with elems := vObj.elems.set idx newVal }
  have hupdate_eq : heapUpdateValInPlace h valsH idx newVal =
      { objs := fun p => if p == valsH then some vObj' else h.objs p
      , rawMem := rawMemWrite h.rawMem (elemAddr vObj.baseAddr idx) newVal } := by
    unfold heapUpdateValInPlace
    simp [twf.vals_some, twf.vals_flat, hidx_v, vObj']
  have hwf' : HeapWf (heapUpdateValInPlace h valsH idx newVal) := by
    rw [hupdate_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h0ne : (0 == valsH) = false := beq_false_of_ne (Ne.symm hv_ne0)
      simp [h0ne, twf.heap_wf.null_unmapped]
    · intro p obj hpo
      by_cases hp : p = valsH
      · subst p
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hpo
        subst hpo
        have hlen := twf.heap_wf.len_exact valsH vObj twf.vals_some
        simp [vObj', hlen]
      · have hne : (p == valsH) = false := beq_false_of_ne hp
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hpo
        exact twf.heap_wf.len_exact p obj hpo
    · intro p obj hpo hfl
      by_cases hp : p = valsH
      · subst p
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hpo
        subst hpo
        exact twf.heap_wf.flat_base_nonzero valsH vObj twf.vals_some twf.vals_flat
      · have hne : (p == valsH) = false := beq_false_of_ne hp
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hpo
        exact twf.heap_wf.flat_base_nonzero p obj hpo hfl
    · intro p obj hpo hfl
      by_cases hp : p = valsH
      · subst p
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hpo
        subst hpo
        exact twf.heap_wf.flat_no_wrap valsH vObj twf.vals_some twf.vals_flat
      · have hne : (p == valsH) = false := beq_false_of_ne hp
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hpo
        exact twf.heap_wf.flat_no_wrap p obj hpo hfl
    · intro p obj hpo hfl i hi
      by_cases hp : p = valsH
      · subst p
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hpo
        subst hpo
        have hlen := twf.heap_wf.len_exact valsH vObj twf.vals_some
        unfold rawMemWrite
        by_cases hieq : i = idx
        · subst hieq
          simp only [vObj', beq_self_eq_true, ↓reduceIte]
          rw [list_getElem!_set_eq vObj.elems i newVal (by rw [hlen]; exact hidx_v)]
        · have haddr_ne : elemAddr vObj.baseAddr i ≠ elemAddr vObj.baseAddr idx :=
            fun heq => hieq (elemAddr_injective vObj.baseAddr i idx heq)
          have hbeq : (elemAddr vObj.baseAddr i == elemAddr vObj.baseAddr idx) = false :=
            beq_false_of_ne haddr_ne
          simp only [vObj', hbeq, Bool.false_eq_true, ↓reduceIte]
          rw [list_getElem!_set_ne vObj.elems idx i newVal (by rw [hlen]; exact hi) hieq]
          exact twf.heap_wf.flat_mem_agrees valsH vObj twf.vals_some twf.vals_flat i hi
      · have hne : (p == valsH) = false := beq_false_of_ne hp
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hpo
        have hdisj := hnoalias p obj hp hpo hfl
        have haddr_ne : elemAddr obj.baseAddr i ≠ elemAddr vObj.baseAddr idx :=
          Ne.symm (disjointRanges_no_overlap vObj.baseAddr vObj.len
            obj.baseAddr obj.len idx i hdisj hidx_v hi)
        unfold rawMemWrite
        have hbeq : (elemAddr obj.baseAddr i == elemAddr vObj.baseAddr idx) = false :=
          beq_false_of_ne haddr_ne
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        exact twf.heap_wf.flat_mem_agrees p obj hpo hfl i hi
  have hkeys_same : (heapUpdateValInPlace h valsH idx newVal).objs keysH = some kObj := by
    rw [hupdate_eq]
    have hne : (keysH == valsH) = false := beq_false_of_ne twf.handles_ne
    simp [hne, twf.keys_some]
  have hvals_same : (heapUpdateValInPlace h valsH idx newVal).objs valsH = some vObj' := by
    rw [hupdate_eq]
    simp
  exact
    { heap_wf := hwf'
    , k_lt_64 := twf.k_lt_64
    , keys_some := hkeys_same
    , vals_some := hvals_same
    , keys_flat := twf.keys_flat
    , vals_flat := twf.vals_flat
    , keys_len := twf.keys_len
    , vals_len := twf.vals_len
    , handles_ne := twf.handles_ne
    , disjoint_kv := twf.disjoint_kv }

/-- A hash-aggregation event: probe for `key` starting at `hash`, and if found,
    add `delta` to `valsArr[slot]` in place. -/
structure AggEvent where
  hash  : Nat
  key   : Int
  delta : Int
  deriving DecidableEq, Repr

/-- Single aggregation step using unhoisted checked probing. -/
def stepAggChecked (h : FlatHeap) (keysH valsH : ArrHandle) (cap : Nat)
    (emptyKey : Int) (ev : AggEvent) : FlatHeap :=
  match probeChecked h keysH valsH cap emptyKey ev.key ev.hash cap with
  | .found slot oldVal => heapUpdateValInPlace h valsH slot (oldVal + ev.delta)
  | _ => h

/-- Single aggregation step using preheader-hoisted `(keysBase, valsBase, mask)`. -/
def stepAggHoistedFast (h : FlatHeap) (valsH : ArrHandle) (cap : Nat)
    (hoist : PreheaderHoist) (emptyKey : Int) (ev : AggEvent) : FlatHeap :=
  match probeHoistedFast h.rawMem hoist emptyKey ev.key ev.hash cap with
  | .found slot oldVal => heapUpdateValInPlace h valsH slot (oldVal + ev.delta)
  | _ => h

/-- Batch aggregation over a list of events using unhoisted checked probes. -/
def execBatchAggChecked (h : FlatHeap) (keysH valsH : ArrHandle) (cap : Nat)
    (emptyKey : Int) : List AggEvent → FlatHeap
  | [] => h
  | ev :: rest =>
    execBatchAggChecked (stepAggChecked h keysH valsH cap emptyKey ev)
      keysH valsH cap emptyKey rest

/-- Batch aggregation hoisting `(keysBase, valsBase, mask)` ONCE before the outer loop. -/
def execBatchAggHoistedLoop (h : FlatHeap) (valsH : ArrHandle) (cap : Nat)
    (hoist : PreheaderHoist) (emptyKey : Int) : List AggEvent → FlatHeap
  | [] => h
  | ev :: rest =>
    execBatchAggHoistedLoop (stepAggHoistedFast h valsH cap hoist emptyKey ev)
      valsH cap hoist emptyKey rest

/-- Top-level outer-hoisted batch aggregation entry point with sound fallback. -/
def execBatchAggHoisted (h : FlatHeap) (keysH valsH : ArrHandle) (cap k : Nat)
    (emptyKey : Int) (evs : List AggEvent) : FlatHeap :=
  match tryHoistTable h keysH valsH cap k with
  | some hoist => execBatchAggHoistedLoop h valsH cap hoist emptyKey evs
  | none => execBatchAggChecked h keysH valsH cap emptyKey evs

/-- Helper: `probeHoistedFastLoop` only ever returns `.found slot v` with `slot < 2^k`. -/
theorem probeHoistedFastLoop_found_lt_cap
    (raw : RawMem) (hoist : PreheaderHoist) (emptyKey targetKey : Int)
    (k : Nat) (hmask : hoist.mask = pow2Mask k) (fuel : Nat) :
    ∀ (idx slot : Nat) (v : Int), idx < pow2Cap k →
      probeHoistedFastLoop raw hoist emptyKey targetKey idx fuel = .found slot v →
      slot < pow2Cap k := by
  induction fuel with
  | zero =>
    intro idx slot v _ hres
    cases hres
  | succ f ih =>
    intro idx slot v hidx hres
    unfold probeHoistedFastLoop at hres
    by_cases hhit : (raw (elemAddr hoist.keysBase idx) == targetKey) = true
    · simp only [hhit, ↓reduceIte, ProbeRes.found.injEq] at hres
      rw [← hres.1]
      exact hidx
    · simp only [hhit, Bool.false_eq_true, ↓reduceIte] at hres
      by_cases hemp : (raw (elemAddr hoist.keysBase idx) == emptyKey) = true
      · simp [hemp] at hres
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hres
        rw [hmask] at hres
        exact ih (probeStepMask idx (pow2Mask k)) slot v (probeStepMask_lt_cap idx k) hres

/-- Helper: `HeapNoAlias` is preserved when updating `valsH` in place (since `baseAddr` and `len`
    do not change for any object in the heap). -/
theorem heapNoAlias_preserved_by_val_update
    (h : FlatHeap) (valsH : ArrHandle) (vObj : ArrObj)
    (hv_some : h.objs valsH = some vObj) (hv_flat : vObj.isFlat = true)
    (hnoalias : HeapNoAlias h valsH vObj)
    (idx : Nat) (hidx : idx < vObj.len) (newVal : Int) :
    HeapNoAlias (heapUpdateValInPlace h valsH idx newVal) valsH
      { vObj with elems := vObj.elems.set idx newVal } := by
  intro p obj hp hpo hfl
  unfold heapUpdateValInPlace at hpo
  simp [hv_some, hv_flat, hidx, hp] at hpo
  exact hnoalias p obj hp hpo hfl

/-- OUTER-LOOP BATCH AGGREGATION HOISTING SOUNDNESS:
    Hoisting `(keysBase, valsBase, mask)` ONCE before an outer loop over an arbitrary
    sequence of `N` aggregation events produces the exact same final heap as running
    unhoisted checked probes on every single event. -/
theorem execBatchAggHoistedLoop_eq_checked
    (keysH valsH : ArrHandle) (k : Nat) (emptyKey : Int) (evs : List AggEvent) :
    ∀ (h : FlatHeap) (kObj vObj : ArrObj),
      TableWf h keysH valsH kObj vObj k →
      HeapNoAlias h valsH vObj →
      execBatchAggHoistedLoop h valsH (pow2Cap k)
        { keysBase := kObj.baseAddr
        , valsBase := vObj.baseAddr
        , mask := pow2Mask k }
        emptyKey evs =
      execBatchAggChecked h keysH valsH (pow2Cap k) emptyKey evs := by
  induction evs with
  | nil =>
    intro h _ _ _ _
    rfl
  | cons ev rest ih =>
    intro h kObj vObj twf hnoalias
    unfold execBatchAggHoistedLoop execBatchAggChecked
    unfold stepAggHoistedFast stepAggChecked
    have hprobe := probeHoistedFast_eq_probeChecked h keysH valsH kObj vObj k twf
      emptyKey ev.key ev.hash (pow2Cap k)
    rw [hprobe]
    cases hres : probeChecked h keysH valsH (pow2Cap k) emptyKey ev.key ev.hash (pow2Cap k) with
    | found slot oldVal =>
      have hslot_lt : slot < pow2Cap k := by
        rw [← hprobe] at hres
        exact probeHoistedFastLoop_found_lt_cap h.rawMem
          { keysBase := kObj.baseAddr
          , valsBase := vObj.baseAddr
          , mask := pow2Mask k }
          emptyKey ev.key k rfl (pow2Cap k)
          (ev.hash &&& pow2Mask k) slot oldVal (and_pow2Mask_lt_cap ev.hash k) hres
      have hslot_v : slot < vObj.len := by rw [twf.vals_len]; exact hslot_lt
      let vObj' : ArrObj := { vObj with elems := vObj.elems.set slot (oldVal + ev.delta) }
      have htwf' : TableWf (heapUpdateValInPlace h valsH slot (oldVal + ev.delta))
          keysH valsH kObj vObj' k :=
        tableWf_preserved_by_val_update h keysH valsH kObj vObj k twf hnoalias
          slot hslot_lt (oldVal + ev.delta)
      have hnoalias' : HeapNoAlias (heapUpdateValInPlace h valsH slot (oldVal + ev.delta))
          valsH vObj' :=
        heapNoAlias_preserved_by_val_update h valsH vObj
          twf.vals_some twf.vals_flat hnoalias slot hslot_v (oldVal + ev.delta)
      exact ih (heapUpdateValInPlace h valsH slot (oldVal + ev.delta)) kObj vObj' htwf' hnoalias'
    | notFound _ =>
      exact ih h kObj vObj twf hnoalias
    | exhausted =>
      exact ih h kObj vObj twf hnoalias
    | fault =>
      exact ih h kObj vObj twf hnoalias

/-- Top-level batch aggregation soundness theorem (including preheader validation). -/
theorem batch_agg_hoisted_eq_checked
    (h : FlatHeap) (keysH valsH : ArrHandle) (kObj vObj : ArrObj) (k : Nat)
    (twf : TableWf h keysH valsH kObj vObj k)
    (hnoalias : HeapNoAlias h valsH vObj)
    (emptyKey : Int) (evs : List AggEvent) :
    execBatchAggHoisted h keysH valsH (pow2Cap k) k emptyKey evs =
    execBatchAggChecked h keysH valsH (pow2Cap k) emptyKey evs := by
  unfold execBatchAggHoisted
  rw [tryHoistTable_of_tableWf h keysH valsH kObj vObj k twf]
  exact execBatchAggHoistedLoop_eq_checked keysH valsH k emptyKey evs h kObj vObj twf hnoalias

/-! ============================================================================
    Part 5: Negative Counterexample & Boundary Necessity Theorems (`¬ ...`)
    ============================================================================ -/

/-- Counterexample 1: Dropping `IsPow2 cap` is UNSOUND.
    For `cap = 3`, `mask = cap - 1 = 2`, `(0 + 1) &&& 2 = 0 ≠ 1 = (0 + 1) % 3`. -/
theorem neg_ctrl_non_pow2_mask_step_unsound :
    ¬ (∀ (cap h : Nat), cap > 0 → probeStepMask h (cap - 1) = probeStepMod h cap) := by
  intro hall
  have hbad := hall 3 0 (by omega)
  simp [probeStepMask, probeStepMod] at hbad

/-- Counterexample 2: For non-power-of-2 `cap = 3`, `mask = 2`, masked linear probing
    NEVER visits slot `1` (breaks full-table coverage / completeness). -/
theorem neg_ctrl_non_pow2_mask_misses_slot_unsound :
    ¬ (∃ s : Nat, probeAtMask 0 s 2 = 1) := by
  rintro ⟨s, hs⟩
  have hne : ∀ n : Nat, probeAtMask 0 n 2 ≠ 1 := by
    intro n
    induction n with
    | zero => decide
    | succ m _ =>
      unfold probeAtMask probeStepMask
      have hmod : (((probeAtMask 0 m 2 + 1) &&& 2) &&& 1) = 0 := by
        have h21 : 2 &&& 1 = 0 := rfl
        rw [Nat.and_assoc, h21, Nat.and_zero]
      rw [Nat.and_one_is_mod] at hmod
      omega
  exact hne s hs

/-- Counterexample 3: Zero capacity `cap = 0` violates the in-bounds guarantee
    (`0 &&& 0 = 0`, which is NOT `< 0`). -/
theorem neg_ctrl_zero_cap_unsound :
    ¬ (∀ (cap h : Nat), probeStepMask h (cap - 1) < cap) := by
  intro hall
  have hbad := hall 0 0
  omega

/-- Counterexample 4: In `UInt64` arithmetic, wrapping at `h = 2^64 - 1` breaks
    `((h + 1) : UInt64).toNat % cap = (h.toNat + 1) % cap` when `cap = 3` (not dividing `2^64`). -/
theorem neg_ctrl_u64_wrap_non_pow2_unsound :
    let hMax : UInt64 := UInt64.ofNat (UInt64.size - 1)
    ((hMax + 1).toNat % 3) ≠ ((hMax.toNat + 1) % 3) := by
  decide

/-- Counterexample 5: Dropping the equal-length guard (`valsObj.len = keysObj.len = 2^k`)
    is UNSOUND — `keysArr` has length `4 = 2^2` (`mask = 3`), `valsArr` has length `2`;
    probing slot `3` hits in `keysArr` and reads `valsBase[3]` in the unchecked fast path,
    whereas `probeChecked` faults on `valsArr` out-of-bounds. -/
theorem neg_ctrl_mismatched_kv_len_unsound :
    ∃ (h : FlatHeap) (keysH valsH : ArrHandle) (kObj vObj : ArrObj),
      HeapWf h ∧
      h.objs keysH = some kObj ∧ h.objs valsH = some vObj ∧
      kObj.isFlat = true ∧ vObj.isFlat = true ∧
      kObj.len = pow2Cap 2 ∧ vObj.len = 2 ∧
      probeHoistedFast h.rawMem
        { keysBase := kObj.baseAddr, valsBase := vObj.baseAddr, mask := pow2Mask 2 }
        0 99 3 4 ≠
      probeChecked h keysH valsH (pow2Cap 2) 0 99 3 4 := by
  let kObj : ArrObj := { isFlat := true, baseAddr := 1024, len := 4, elems := [10, 20, 30, 99], rc := 1 }
  let vObj : ArrObj := { isFlat := true, baseAddr := 2048, len := 2, elems := [1, 2], rc := 1 }
  let raw : RawMem := fun a =>
    if a == 1024 then 10 else if a == 1032 then 20 else if a == 1040 then 30 else if a == 1048 then 99
    else if a == 2048 then 1 else if a == 2056 then 2 else 777
  let h : FlatHeap :=
    { objs := fun p => if p == 1 then some kObj else if p == 2 then some vObj else none
    , rawMem := raw }
  refine ⟨h, 1, 2, kObj, vObj, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro p obj hpo
      by_cases h1 : p = 1
      · subst h1; simp [h] at hpo; subst hpo; rfl
      · by_cases h2 : p = 2
        · subst h2; simp [h] at hpo; subst hpo; rfl
        · have b1 : (p == 1) = false := beq_false_of_ne h1
          have b2 : (p == 2) = false := beq_false_of_ne h2
          simp [h, b1, b2] at hpo
    · intro p obj hpo _
      by_cases h1 : p = 1
      · subst h1; simp [h] at hpo; subst hpo; decide
      · by_cases h2 : p = 2
        · subst h2; simp [h] at hpo; subst hpo; decide
        · have b1 : (p == 1) = false := beq_false_of_ne h1
          have b2 : (p == 2) = false := beq_false_of_ne h2
          simp [h, b1, b2] at hpo
    · intro p obj hpo _
      by_cases h1 : p = 1
      · subst h1; simp [h] at hpo; subst hpo; decide
      · by_cases h2 : p = 2
        · subst h2; simp [h] at hpo; subst hpo; decide
        · have b1 : (p == 1) = false := beq_false_of_ne h1
          have b2 : (p == 2) = false := beq_false_of_ne h2
          simp [h, b1, b2] at hpo
    · intro p obj hpo _ i hi
      by_cases h1 : p = 1
      · subst h1; simp [h] at hpo; subst hpo
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [kObj] at hi; omega
        rcases this with rfl | rfl | rfl | rfl <;> rfl
      · by_cases h2 : p = 2
        · subst h2; simp [h] at hpo; subst hpo
          have : i = 0 ∨ i = 1 := by simp [vObj] at hi; omega
          rcases this with rfl | rfl <;> rfl
        · have b1 : (p == 1) = false := beq_false_of_ne h1
          have b2 : (p == 2) = false := beq_false_of_ne h2
          simp [h, b1, b2] at hpo
  · decide

/-- Counterexample 6: Dropping `isFlat = true` is UNSOUND — a non-flat trie array's
    logical elements need not live at `rawMem (baseAddr + i * 8)`. -/
theorem neg_ctrl_non_flat_trie_hoist_unsound :
    ∃ (h : FlatHeap) (keysH valsH : ArrHandle) (kObj vObj : ArrObj),
      HeapWf h ∧
      h.objs keysH = some kObj ∧ h.objs valsH = some vObj ∧
      kObj.isFlat = false ∧ vObj.isFlat = true ∧
      kObj.len = pow2Cap 1 ∧ vObj.len = pow2Cap 1 ∧
      probeHoistedFast h.rawMem
        { keysBase := kObj.baseAddr, valsBase := vObj.baseAddr, mask := pow2Mask 1 }
        0 42 0 2 ≠
      probeChecked h keysH valsH (pow2Cap 1) 0 42 0 2 := by
  let kObj : ArrObj := { isFlat := false, baseAddr := 1024, len := 2, elems := [42, 0], rc := 1 }
  let vObj : ArrObj := { isFlat := true, baseAddr := 2048, len := 2, elems := [99, 0], rc := 1 }
  let raw : RawMem := fun a =>
    if a == 2048 then 99 else 0
  let h : FlatHeap :=
    { objs := fun p => if p == 1 then some kObj else if p == 2 then some vObj else none
    , rawMem := raw }
  refine ⟨h, 1, 2, kObj, vObj, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro p obj hpo
      by_cases h1 : p = 1
      · subst h1; simp [h] at hpo; subst hpo; rfl
      · by_cases h2 : p = 2
        · subst h2; simp [h] at hpo; subst hpo; rfl
        · have b1 : (p == 1) = false := beq_false_of_ne h1
          have b2 : (p == 2) = false := beq_false_of_ne h2
          simp [h, b1, b2] at hpo
    · intro p obj hpo hfl
      by_cases h1 : p = 1
      · subst h1; simp [h] at hpo; subst hpo; cases hfl
      · by_cases h2 : p = 2
        · subst h2; simp [h] at hpo; subst hpo; decide
        · have b1 : (p == 1) = false := beq_false_of_ne h1
          have b2 : (p == 2) = false := beq_false_of_ne h2
          simp [h, b1, b2] at hpo
    · intro p obj hpo hfl
      by_cases h1 : p = 1
      · subst h1; simp [h] at hpo; subst hpo; cases hfl
      · by_cases h2 : p = 2
        · subst h2; simp [h] at hpo; subst hpo; decide
        · have b1 : (p == 1) = false := beq_false_of_ne h1
          have b2 : (p == 2) = false := beq_false_of_ne h2
          simp [h, b1, b2] at hpo
    · intro p obj hpo hfl i hi
      by_cases h1 : p = 1
      · subst h1; simp [h] at hpo; subst hpo; cases hfl
      · by_cases h2 : p = 2
        · subst h2; simp [h] at hpo; subst hpo
          have : i = 0 ∨ i = 1 := by simp [vObj] at hi; omega
          rcases this with rfl | rfl <;> rfl
        · have b1 : (p == 1) = false := beq_false_of_ne h1
          have b2 : (p == 2) = false := beq_false_of_ne h2
          simp [h, b1, b2] at hpo
  · decide

/-- Counterexample 7: Dropping key/value buffer disjointness (`DisjointRanges`) is UNSOUND
    under in-place value updates — when `keysBase = valsBase`, updating `vals[0]` to `0`
    clobbers `keys[0]` in raw memory, causing subsequent probes for the original key to miss! -/
theorem neg_ctrl_aliased_kv_buffers_unsound :
    let raw0 : RawMem := fun a => if a == 1024 then 42 else 0
    let hoist : PreheaderHoist := { keysBase := 1024, valsBase := 1024, mask := pow2Mask 1 }
    let raw1 := rawMemWrite raw0 (elemAddr hoist.valsBase 0) 0
    probeHoistedFast raw0 hoist 0 42 0 2 = .found 0 42 ∧
    probeHoistedFast raw1 hoist 0 42 0 2 = .notFound 0 := by
  decide

/-- Counterexample 8: Mid-loop reallocation of `keysArr` (to a new `baseAddr'` and larger
    capacity `2^(k+1)`) invalidates a stale preheader-hoisted `(keysBase, mask)`. -/
theorem neg_ctrl_reallocated_keys_breaks_hoist_unsound :
    let oldHoist : PreheaderHoist := { keysBase := 1024, valsBase := 2048, mask := pow2Mask 1 }
    let kObjNew : ArrObj :=
      { isFlat := true, baseAddr := 4096, len := 4, elems := [0, 0, 77, 0], rc := 1 }
    let vObjNew : ArrObj :=
      { isFlat := true, baseAddr := 8192, len := 4, elems := [0, 0, 555, 0], rc := 1 }
    let raw : RawMem := fun a =>
      if a == 4112 then 77 else if a == 8208 then 555 else 0
    let hNew : FlatHeap :=
      { objs := fun p => if p == 1 then some kObjNew else if p == 2 then some vObjNew else none
      , rawMem := raw }
    probeHoistedFast hNew.rawMem oldHoist 0 77 2 4 ≠
    probeChecked hNew 1 2 4 0 77 2 4 := by
  decide

/-- Counterexample 9: Dropping the `hasEmpty` (load factor < 1) precondition is UNSOUND
    for termination — a completely full 4-slot table without `targetKey` exhausts fuel. -/
theorem neg_ctrl_full_table_no_empty_exhausts :
    let raw : RawMem := fun a =>
      if a == 1024 then 10 else if a == 1032 then 20
      else if a == 1040 then 30 else if a == 1048 then 40 else 0
    let hoist : PreheaderHoist := { keysBase := 1024, valsBase := 2048, mask := pow2Mask 2 }
    probeHoistedFast raw hoist 0 99 1 4 = .exhausted := by
  decide

/-! ============================================================================
    Part 6: Executable Kernel-Checked Positive Witnesses (`decide`)
    ============================================================================ -/

/-- Witness 1: 4-slot (`k = 2`, `mask = 3`) linear-probe wraparound hit (slot 3 -> 0 -> 1)
    where `probeHoisted` and `probeChecked` return identical `.found 1 200`. -/
theorem witness1_wraparound_hit_parity :
    let kObj : ArrObj := { isFlat := true, baseAddr := 1024, len := 4, elems := [10, 20, 0, 30], rc := 1 }
    let vObj : ArrObj := { isFlat := true, baseAddr := 2048, len := 4, elems := [100, 200, 0, 300], rc := 1 }
    let raw : RawMem := fun a =>
      if a == 1024 then 10 else if a == 1032 then 20 else if a == 1048 then 30
      else if a == 2048 then 100 else if a == 2056 then 200 else if a == 2072 then 300 else 0
    let h : FlatHeap :=
      { objs := fun p => if p == 1 then some kObj else if p == 2 then some vObj else none
      , rawMem := raw }
    probeHoisted h 1 2 4 2 0 20 3 4 = .found 1 200 ∧
    probeHoisted h 1 2 4 2 0 20 3 4 = probeChecked h 1 2 4 0 20 3 4 := by
  decide

/-- Witness 2: 4-slot miss wrapping from slot 3 -> 0 -> 1 -> 2 returns exact empty insertion slot `2`. -/
theorem witness2_wraparound_miss_empty_slot :
    let kObj : ArrObj := { isFlat := true, baseAddr := 1024, len := 4, elems := [10, 20, 0, 30], rc := 1 }
    let vObj : ArrObj := { isFlat := true, baseAddr := 2048, len := 4, elems := [100, 200, 0, 300], rc := 1 }
    let raw : RawMem := fun a =>
      if a == 1024 then 10 else if a == 1032 then 20 else if a == 1048 then 30
      else if a == 2048 then 100 else if a == 2056 then 200 else if a == 2072 then 300 else 0
    let h : FlatHeap :=
      { objs := fun p => if p == 1 then some kObj else if p == 2 then some vObj else none
      , rawMem := raw }
    probeHoisted h 1 2 4 2 0 99 3 4 = .notFound 2 ∧
    probeHoisted h 1 2 4 2 0 99 3 4 = probeChecked h 1 2 4 0 99 3 4 := by
  decide

/-- Witness 3: `UInt64` max-value wraparound (`0xFFFFFFFFFFFFFFFF + 1`) masked by `7` (`2^3 - 1`)
    lands cleanly on slot `0`, matching `(2^64) % 8`. -/
theorem witness3_u64_max_wraparound_mask :
    let hMax : UInt64 := UInt64.ofNat (UInt64.size - 1)
    ((hMax + 1) &&& UInt64.ofNat (pow2Mask 3)).toNat = 0 ∧
    ((hMax + 1) &&& UInt64.ofNat (pow2Mask 3)).toNat = (hMax.toNat + 1) % pow2Cap 3 := by
  decide

/-- Witness 4: Multi-event outer-hoisted batch hash aggregation over 4 events
    matches unhoisted checked aggregation on every final slot value. -/
theorem witness4_batch_agg_hoisted_parity :
    let kObj : ArrObj := { isFlat := true, baseAddr := 1024, len := 4, elems := [10, 20, 0, 30], rc := 1 }
    let vObj : ArrObj := { isFlat := true, baseAddr := 2048, len := 4, elems := [1, 2, 0, 3], rc := 1 }
    let raw : RawMem := fun a =>
      if a == 1024 then 10 else if a == 1032 then 20 else if a == 1048 then 30
      else if a == 2048 then 1 else if a == 2056 then 2 else if a == 2072 then 3 else 0
    let h0 : FlatHeap :=
      { objs := fun p => if p == 1 then some kObj else if p == 2 then some vObj else none
      , rawMem := raw }
    let evs : List AggEvent :=
      [ { hash := 3, key := 20, delta := 10 }
      , { hash := 0, key := 10, delta := 5 }
      , { hash := 3, key := 30, delta := 7 }
      , { hash := 1, key := 99, delta := 100 } ]
    let hHoist := execBatchAggHoisted h0 1 2 4 2 0 evs
    let hCheck := execBatchAggChecked h0 1 2 4 0 evs
    evalArrGet hHoist 2 0 = .ok 6 ∧
    evalArrGet hHoist 2 1 = .ok 12 ∧
    evalArrGet hHoist 2 3 = .ok 10 ∧
    evalArrGet hHoist 2 0 = evalArrGet hCheck 2 0 ∧
    evalArrGet hHoist 2 1 = evalArrGet hCheck 2 1 ∧
    evalArrGet hHoist 2 3 = evalArrGet hCheck 2 3 := by
  decide

end ZedVerify.HashProbeMaskHoistSound
