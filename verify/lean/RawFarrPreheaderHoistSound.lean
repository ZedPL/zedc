/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs (`w33_lean_raw_farr_hoist_sound`):
  Preheader Hoisting of Immutable Flat-Array `(trie = none, len, data_ptr)` Header
  & Unchecked Direct `data_ptr[i]` Load Lowering with Exact Fallback Semantics

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/RawFarrPreheaderHoistSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `opaque`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Raw Memory, Immutable Flat vs. COW-Trie Array Header & Well-Formedness
      - `ELEM_STRIDE = 8`, `RawMem`, `CowTrie`, `ArrHeader (trie, len, dataPtr)`, `ArrObj`
      - `ArrWf`: length agreement, flat buffer backing agreement, COW-trie backing agreement
      - `slotAddr` injectivity and 64-bit `BitVec 64` non-wraparound address arithmetic

    Part 2 — Operational Semantics of `arrGet` vs. Direct Unchecked `directLoad`
      - `GetResult`, `arrGet` (bounds check + trie-null dispatch), `directLoad` (zero checks)
      - `in_bounds_of_interval`: `0 <= lo /\ hi <= len /\ lo <= i /\ i < hi -> 0 <= i /\ i < len`
      - `directLoad_eq_arrGet`: exact equality `arrGet mem arr i = .ok (directLoad mem arr.hdr.dataPtr i)`
      - `arrGet_oob_of_lt_zero`, `arrGet_oob_of_ge_len`, `arrGet_cow_trie_eq_elems`

    Part 3 — Preheader Guard Partition (`preheaderFastCond` / `preheaderFastCheck`)
      - `preheaderFastCheck_eq_true_iff`: `0 <= lo /\ hi <= len /\ trie = none`
      - `preheaderFastCheck_eq_false_iff`: `lo < 0 \/ hi > len \/ trie != none`
      - Exact fallback routing for `trie != none \/ hi > len`

    Part 4 — Counted Loop Semantics & Header/Backing-Data Invariance
      - `LoopResult`, `FlatDataInvariant`, `execOrigLoop`, `execFastSteps`, `execHoistedLoop`
      - Preservation of `ArrWf` across invariant loop steps

    Part 5 — Main Soundness Theorems (Fast Path, Fallback Path, Master Bisimulation)
      - `fast_loop_every_iter_in_bounds_and_eq_arrGet`
      - `execFastSteps_never_traps`
      - `fast_path_hoist_eq_orig`
      - `fallback_branch_preserves_exact_semantics` (exact semantics on every `trie != none \/ hi > len \/ lo < 0`)
      - `fallback_cow_trie_exact`, `fallback_oob_hi_exact`, `fallback_oob_traps_at_exact_len`
      - `empty_range_hoist_eq_orig`
      - `raw_farr_preheader_hoist_sound` (unconditional bisimulation for all inputs)

    Part 6 — Strided Loop & Dual-Array Preheader Hoisting Extensions
      - `strided_iter_in_bounds_and_eq_arrGet`
      - `dual_array_preheader_hoist_sound`

    Part 7 — Fail-Closed Negative-Control Counterexample Theorems (`¬ ...`)
      - `neg_ctrl_drop_trie_check_unsound` (omitting `trie = none`)
      - `neg_ctrl_drop_hi_bound_unsound` (omitting `hi <= len`)
      - `neg_ctrl_drop_lo_nonneg_unsound` (omitting `0 <= lo`)
      - `neg_ctrl_clobber_breaks_invariance` (mutating flat buffer mid-loop)

    Part 8 — Executable Kernel-Checked Witnesses (`decide`)
      - Flat fast-path sum, COW-trie fallback sum, OOB trap exact preservation, empty-range safety

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/RawFarrPreheaderHoistSound.lean
-/

namespace ZedVerify.RawFarrPreheaderHoistSound

/-! ============================================================================
    Part 1: Raw Memory, Array Header Model, Address Arithmetic & Well-Formedness
    ============================================================================ -/

/-- Element stride in bytes for 64-bit Zed flat arrays (`sizeof(int64_t) = 8`). -/
def ELEM_STRIDE : Nat := 8

/-- Raw linear byte-addressed memory returning 64-bit integer words. -/
abbrev RawMem := Nat → Int

/-- Persistent copy-on-write (COW) vector trie backing representation. -/
structure CowTrie where
  lookup : Nat → Option Int

/-- Runtime array header `(trie, len, dataPtr)` matching flat-vs-trie dispatch. -/
structure ArrHeader where
  trie    : Option CowTrie
  len     : Int
  dataPtr : Nat

/-- Complete array object pairing its runtime header with its canonical logical elements. -/
structure ArrObj where
  hdr   : ArrHeader
  elems : List Int

/-- Byte address of element `k` inside a flat buffer rooted at `dataPtr`. -/
def slotAddr (dataPtr : Nat) (k : Nat) : Nat :=
  dataPtr + k * ELEM_STRIDE

/-- Well-formedness of an array object with respect to raw memory `mem`:
    1. `hdr.len` matches the exact number of logical elements (`(elems.length : Int)`).
    2. When `hdr.trie = none` (flat array), `hdr.dataPtr ≠ 0` and every in-bounds slot
       `dataPtr + k * 8` in `mem` holds `elems[k]`.
    3. When `hdr.trie = some t` (COW trie array), `t.lookup k` agrees with `elems[k]?`
       for all `k : Nat`. -/
structure ArrWf (mem : RawMem) (arr : ArrObj) : Prop where
  len_eq : arr.hdr.len = (arr.elems.length : Int)
  flat_mem_ok :
    arr.hdr.trie = none →
      arr.hdr.dataPtr ≠ 0 ∧
      ∀ (k : Nat) (hk : k < arr.elems.length),
        mem (slotAddr arr.hdr.dataPtr k) = arr.elems[k]
  trie_ok :
    ∀ t : CowTrie, arr.hdr.trie = some t →
      ∀ k : Nat, t.lookup k = arr.elems[k]?

theorem arrWf_len_nonneg {mem : RawMem} {arr : ArrObj} (hwf : ArrWf mem arr) :
    0 ≤ arr.hdr.len := by
  rw [hwf.len_eq]
  exact Int.natCast_nonneg arr.elems.length

theorem slotAddr_injective (dataPtr : Nat) {k1 k2 : Nat}
    (h : slotAddr dataPtr k1 = slotAddr dataPtr k2) : k1 = k2 := by
  unfold slotAddr ELEM_STRIDE at h
  omega

/-- 64-bit machine-word slot address (`dataPtr + (k <<< 3)`) without wraparound. -/
def slotAddr64 (dataPtr : BitVec 64) (k : Nat) : BitVec 64 :=
  dataPtr + BitVec.ofNat 64 (k * ELEM_STRIDE)

theorem slotAddr64_toNat_no_wrap (dataPtr : BitVec 64) (len k : Nat)
    (hk : k < len) (hfit : dataPtr.toNat + len * ELEM_STRIDE < 2 ^ 64) :
    (slotAddr64 dataPtr k).toNat = slotAddr dataPtr.toNat k := by
  unfold slotAddr64 slotAddr ELEM_STRIDE at *
  have hk_lt : k * 8 < len * 8 := Nat.mul_lt_mul_of_pos_right hk (by decide)
  have hsum : dataPtr.toNat + k * 8 < 2 ^ 64 := by omega
  have hmul : k * 8 < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hmul]
  exact Nat.mod_eq_of_lt hsum

theorem slotAddr64_injective (dataPtr : BitVec 64) (len k1 k2 : Nat)
    (hk1 : k1 < len) (hk2 : k2 < len)
    (hfit : dataPtr.toNat + len * ELEM_STRIDE < 2 ^ 64)
    (heq : slotAddr64 dataPtr k1 = slotAddr64 dataPtr k2) : k1 = k2 := by
  have h1 := slotAddr64_toNat_no_wrap dataPtr len k1 hk1 hfit
  have h2 := slotAddr64_toNat_no_wrap dataPtr len k2 hk2 hfit
  have htoNat : (slotAddr64 dataPtr k1).toNat = (slotAddr64 dataPtr k2).toNat :=
    congrArg BitVec.toNat heq
  rw [h1, h2] at htoNat
  exact slotAddr_injective dataPtr.toNat htoNat

/-! ============================================================================
    Part 2: Operational Semantics of `arrGet` vs. Unchecked Direct `directLoad`
    ============================================================================ -/

/-- Result of a checked array element read `arr_get(arr, i)`. -/
inductive GetResult where
  | ok (v : Int)
  | oob
deriving DecidableEq, Repr

/-- Checked runtime `arr_get(arr, i)`:
    1. Checks `0 <= i /\ i < arr.hdr.len` (returning `.oob` if violated).
    2. Dispatches on `arr.hdr.trie`:
       - `some t`: queries the persistent COW trie `t.lookup i.toNat`.
       - `none`: reads flat backing buffer `mem (slotAddr arr.hdr.dataPtr i.toNat)`. -/
def arrGet (mem : RawMem) (arr : ArrObj) (i : Int) : GetResult :=
  if 0 ≤ i ∧ i < arr.hdr.len then
    match arr.hdr.trie with
    | some t =>
      match t.lookup i.toNat with
      | some v => .ok v
      | none   => .oob
    | none =>
      .ok (mem (slotAddr arr.hdr.dataPtr i.toNat))
  else
    .oob

/-- Unchecked hoisted direct memory load `data_ptr[i]` with ZERO bounds check
    and ZERO trie-null check. -/
def directLoad (mem : RawMem) (dataPtr : Nat) (i : Int) : Int :=
  mem (slotAddr dataPtr i.toNat)

/-- Any index `i ∈ [lo, hi)` is strictly in-bounds `0 ≤ i ∧ i < len` whenever
    `0 ≤ lo ∧ hi ≤ len`. -/
theorem in_bounds_of_interval {lo hi len i : Int}
    (hlo : 0 ≤ lo) (hhi : hi ≤ len) (hge : lo ≤ i) (hlt : i < hi) :
    0 ≤ i ∧ i < len := by
  omega

/-- Conversion helper: if `0 ≤ i` and `i < (n : Int)`, then `i.toNat < n`. -/
theorem toNat_lt_of_int_lt {i : Int} {n : Nat} (h0 : 0 ≤ i) (hlt : i < (n : Int)) :
    i.toNat < n := by
  omega

/-- Single-element flat-array equivalence: when `trie = none` and `0 ≤ i < arr.hdr.len`,
    `arrGet mem arr i` succeeds and equals `directLoad mem arr.hdr.dataPtr i`
    without performing any per-iteration bounds or trie-null check. -/
theorem directLoad_eq_arrGet {mem : RawMem} {arr : ArrObj} {i : Int}
    (htrie : arr.hdr.trie = none) (h0 : 0 ≤ i) (hlt : i < arr.hdr.len) :
    arrGet mem arr i = .ok (directLoad mem arr.hdr.dataPtr i) := by
  unfold arrGet directLoad
  simp [h0, hlt, htrie]

/-- Well-formed direct load returns the exact canonical element `arr.elems[i.toNat]`. -/
theorem directLoad_eq_elem {mem : RawMem} {arr : ArrObj} {i : Int}
    (hwf : ArrWf mem arr) (htrie : arr.hdr.trie = none)
    (h0 : 0 ≤ i) (hlt : i < arr.hdr.len) :
    directLoad mem arr.hdr.dataPtr i =
      arr.elems[i.toNat]'(by have := hwf.len_eq; omega) := by
  have hflat := (hwf.flat_mem_ok htrie).2
  have hk : i.toNat < arr.elems.length := by have := hwf.len_eq; omega
  exact hflat i.toNat hk

/-- Exact `.oob` semantics when `i < 0`. -/
theorem arrGet_oob_of_lt_zero (mem : RawMem) (arr : ArrObj) {i : Int} (h : i < 0) :
    arrGet mem arr i = .oob := by
  unfold arrGet
  have hneg : ¬ (0 ≤ i ∧ i < arr.hdr.len) := by omega
  simp [hneg]

/-- Exact `.oob` semantics when `i ≥ arr.hdr.len`. -/
theorem arrGet_oob_of_ge_len (mem : RawMem) (arr : ArrObj) {i : Int} (h : arr.hdr.len ≤ i) :
    arrGet mem arr i = .oob := by
  unfold arrGet
  have hneg : ¬ (0 ≤ i ∧ i < arr.hdr.len) := by omega
  simp [hneg]

/-- Exact COW-trie semantics: when `arr.hdr.trie = some t` and `0 ≤ i < arr.hdr.len`,
    `arrGet mem arr i` returns `.ok arr.elems[i.toNat]`. -/
theorem arrGet_cow_trie_eq_elem {mem : RawMem} {arr : ArrObj} {t : CowTrie} {i : Int}
    (hwf : ArrWf mem arr) (htrie : arr.hdr.trie = some t)
    (h0 : 0 ≤ i) (hlt : i < arr.hdr.len) :
    arrGet mem arr i = .ok (arr.elems[i.toNat]'(by have := hwf.len_eq; omega)) := by
  unfold arrGet
  have hk : i.toNat < arr.elems.length := by have := hwf.len_eq; omega
  have hlook := hwf.trie_ok t htrie i.toNat
  simp [h0, hlt, htrie, hlook, List.getElem?_eq_getElem hk]

/-! ============================================================================
    Part 3: Preheader Guard Partition (`preheaderFastCond` & Fallback Routing)
    ============================================================================ -/

/-- Logical preheader fast-path condition:
    `0 <= lo /\ hi <= arr.hdr.len /\ arr.hdr.trie = none`. -/
def preheaderFastCond (arr : ArrObj) (lo hi : Int) : Prop :=
  0 ≤ lo ∧ hi ≤ arr.hdr.len ∧ arr.hdr.trie = none

/-- Executable boolean preheader check emitted once before the counted loop. -/
def preheaderFastCheck (arr : ArrObj) (lo hi : Int) : Bool :=
  decide (0 ≤ lo) && decide (hi ≤ arr.hdr.len) && arr.hdr.trie.isNone

theorem preheaderFastCheck_eq_true_iff (arr : ArrObj) (lo hi : Int) :
    preheaderFastCheck arr lo hi = true ↔ preheaderFastCond arr lo hi := by
  unfold preheaderFastCheck preheaderFastCond
  cases h : arr.hdr.trie with
  | none =>
    simp [Bool.and_eq_true]
  | some t =>
    simp

theorem preheaderFastCheck_eq_false_iff (arr : ArrObj) (lo hi : Int) :
    preheaderFastCheck arr lo hi = false ↔
      (lo < 0 ∨ hi > arr.hdr.len ∨ arr.hdr.trie ≠ none) := by
  constructor
  · intro hf
    have hnot : ¬ preheaderFastCond arr lo hi := by
      intro hc
      have ht := (preheaderFastCheck_eq_true_iff arr lo hi).2 hc
      rw [hf] at ht
      cases ht
    unfold preheaderFastCond at hnot
    by_cases hlo : 0 ≤ lo
    · by_cases hhi : hi ≤ arr.hdr.len
      · right; right
        intro htr
        exact hnot ⟨hlo, hhi, htr⟩
      · right; left; omega
    · left; omega
  · intro hor
    cases hchk : preheaderFastCheck arr lo hi with
    | false => rfl
    | true =>
      have hc := (preheaderFastCheck_eq_true_iff arr lo hi).1 hchk
      unfold preheaderFastCond at hc
      rcases hor with hlo | hhi | htr
      · omega
      · omega
      · exact False.elim (htr hc.2.2)

/-- Whenever `trie ≠ none ∨ hi > len`, the preheader guard deterministically routes
    execution to the fallback branch (`preheaderFastCheck = false`). -/
theorem preheaderFastCheck_false_of_trie_or_oob (arr : ArrObj) (lo hi : Int)
    (h : arr.hdr.trie ≠ none ∨ hi > arr.hdr.len) :
    preheaderFastCheck arr lo hi = false := by
  rw [preheaderFastCheck_eq_false_iff]
  rcases h with htr | hhi
  · exact Or.inr (Or.inr htr)
  · exact Or.inr (Or.inl hhi)

/-! ============================================================================
    Part 4: Counted Loop Semantics & Header / Flat-Buffer Invariance
    ============================================================================ -/

/-- Outcome of executing a counted loop `[lo, hi)` over state `S`. -/
inductive LoopResult (S : Type) where
  | ok (mem : RawMem) (state : S)
  | trappedOob (mem : RawMem) (state : S) (badIdx : Int)

/-- A loop body kernel takes `(mem, state, i, loadedVal)` and produces `(mem', state')`. -/
abbrev BodyStep (S : Type) := RawMem → S → Int → Int → RawMem × S

/-- Header and flat-buffer invariance: the loop body never modifies the immutable
    flat-array backing memory slots `[dataPtr, dataPtr + len * 8)`.
    (Because `arr : ArrObj` is immutable across the loop, `(trie, len, dataPtr)`
    is structurally invariant, and this predicate ensures raw memory writes inside
    the loop body are disjoint from `arr`'s flat data buffer.) -/
def FlatDataInvariant {S : Type} (body : BodyStep S) (arr : ArrObj) : Prop :=
  ∀ (mem : RawMem) (st : S) (i v : Int),
    let mem' := (body mem st i v).1
    ∀ (k : Nat), k < arr.elems.length →
      mem' (slotAddr arr.hdr.dataPtr k) = mem (slotAddr arr.hdr.dataPtr k)

/-- Any `FlatDataInvariant` loop body step preserves `ArrWf mem arr`. -/
theorem arrWf_preserved_by_body {S : Type} {body : BodyStep S} {arr : ArrObj}
    (hinv : FlatDataInvariant body arr) {mem : RawMem} (hwf : ArrWf mem arr)
    (st : S) (i v : Int) :
    ArrWf (body mem st i v).1 arr where
  len_eq := hwf.len_eq
  flat_mem_ok := by
    intro htr
    have ⟨hptr, hflat⟩ := hwf.flat_mem_ok htr
    refine ⟨hptr, fun k hk => ?_⟩
    rw [hinv mem st i v k hk]
    exact hflat k hk
  trie_ok := hwf.trie_ok

/-- Trip count of counted loop `i in [lo, hi)`: `0` if `hi ≤ lo`, else `(hi - lo).toNat`. -/
def tripCount (lo hi : Int) : Nat :=
  if lo < hi then (hi - lo).toNat else 0

theorem tripCount_add_lo {lo hi : Int} (h : lo ≤ hi) :
    lo + (tripCount lo hi : Int) = hi := by
  unfold tripCount
  split <;> omega

/-- Original unoptimized counted loop: executes `arrGet mem arr i` (per-iteration
    bounds check + trie-null check) on every iteration `i = cur, cur+1, ..., cur+n-1`. -/
def execOrigSteps {S : Type} (body : BodyStep S) (arr : ArrObj) :
    Nat → Int → RawMem → S → LoopResult S
  | 0, _, mem, st => .ok mem st
  | n + 1, cur, mem, st =>
    match arrGet mem arr cur with
    | .oob => .trappedOob mem st cur
    | .ok v =>
      let res := body mem st cur v
      execOrigSteps body arr n (cur + 1) res.1 res.2

/-- Hoisted fast-path counted loop: uses preheader-hoisted `dataPtr` directly via
    `directLoad mem dataPtr cur` on every iteration — ZERO bounds check, ZERO trie check. -/
def execFastSteps {S : Type} (body : BodyStep S) (dataPtr : Nat) :
    Nat → Int → RawMem → S → LoopResult S
  | 0, _, mem, st => .ok mem st
  | n + 1, cur, mem, st =>
    let v := directLoad mem dataPtr cur
    let res := body mem st cur v
    execFastSteps body dataPtr n (cur + 1) res.1 res.2

/-- Full original loop over `[lo, hi)`. -/
def execOrigLoop {S : Type} (body : BodyStep S) (arr : ArrObj)
    (lo hi : Int) (mem : RawMem) (st : S) : LoopResult S :=
  execOrigSteps body arr (tripCount lo hi) lo mem st

/-- Full transformed loop with preheader hoist + fallback branch:
    - Evaluates `preheaderFastCheck arr lo hi` (`0 <= lo /\ hi <= len /\ trie = none`) ONCE.
    - Fast path: hoists `dataPtr := arr.hdr.dataPtr` and executes `execFastSteps`
      (no per-iteration bounds or trie-null checks).
    - Fallback branch (`trie != none \/ hi > len \/ lo < 0`): executes `execOrigSteps`. -/
def execHoistedLoop {S : Type} (body : BodyStep S) (arr : ArrObj)
    (lo hi : Int) (mem : RawMem) (st : S) : LoopResult S :=
  if preheaderFastCheck arr lo hi then
    let dataPtr := arr.hdr.dataPtr
    execFastSteps body dataPtr (tripCount lo hi) lo mem st
  else
    execOrigSteps body arr (tripCount lo hi) lo mem st

/-! ============================================================================
    Part 5: Main Soundness Theorems (Fast Path, Fallback Path, Master Bisimulation)
    ============================================================================ -/

/-- Requirement 1 (Per-Iteration In-Bounds & Value Equivalence):
    Under the preheader check `0 <= lo /\ hi <= len /\ trie = none`, for every
    iteration `k < tripCount lo hi`, the induction variable `i = lo + k` is
    strictly in-bounds (`0 <= i /\ i < arr.hdr.len`), and `directLoad mem dataPtr i`
    equals `arrGet mem arr i` (as well as `arr.elems[i.toNat]`) without any
    per-iteration bounds or trie-null checks. -/
theorem fast_loop_every_iter_in_bounds_and_eq_arrGet
    {mem : RawMem} {arr : ArrObj} {lo hi : Int}
    (hwf : ArrWf mem arr)
    (hpre : preheaderFastCond arr lo hi)
    (k : Nat) (hk : k < tripCount lo hi) :
    let i := lo + (k : Int)
    (0 ≤ i ∧ i < arr.hdr.len) ∧
    arrGet mem arr i = .ok (directLoad mem arr.hdr.dataPtr i) ∧
    directLoad mem arr.hdr.dataPtr i =
      arr.elems[i.toNat]'(by
        have h1 : 0 ≤ lo := hpre.1
        have h2 : hi ≤ arr.hdr.len := hpre.2.1
        have hlen := hwf.len_eq
        unfold tripCount at hk
        split at hk <;> omega) := by
  have ⟨hlo, hhi, htr⟩ := hpre
  have hlt_hi : lo + (k : Int) < hi := by
    unfold tripCount at hk
    split at hk <;> omega
  have hib : 0 ≤ lo + (k : Int) ∧ lo + (k : Int) < arr.hdr.len :=
    in_bounds_of_interval hlo hhi (by omega) hlt_hi
  refine ⟨hib, directLoad_eq_arrGet htr hib.1 hib.2, ?_⟩
  exact directLoad_eq_elem hwf htr hib.1 hib.2

/-- Core inductive lemma: `execFastSteps` never traps for any step count `n`. -/
theorem execFastSteps_never_traps {S : Type} (body : BodyStep S) (dataPtr : Nat) :
    ∀ (n : Nat) (cur : Int) (mem : RawMem) (st : S),
      ∃ mem' st', execFastSteps body dataPtr n cur mem st = .ok mem' st'
  | 0, _, mem, st => ⟨mem, st, rfl⟩
  | n + 1, cur, mem, st => by
    unfold execFastSteps
    exact execFastSteps_never_traps body dataPtr n (cur + 1) _ _

/-- Core inductive bisimulation for the hoisted fast path:
    starting at any `cur` with `0 ≤ cur` and `cur + n ≤ arr.hdr.len` and `trie = none`,
    `execFastSteps` produces the EXACT same result as `execOrigSteps`. -/
theorem execFastSteps_eq_execOrigSteps {S : Type} (body : BodyStep S) (arr : ArrObj)
    (hinv : FlatDataInvariant body arr) (htr : arr.hdr.trie = none) :
    ∀ (n : Nat) (cur : Int) (mem : RawMem) (st : S),
      ArrWf mem arr →
      0 ≤ cur →
      cur + (n : Int) ≤ arr.hdr.len →
      execFastSteps body arr.hdr.dataPtr n cur mem st =
        execOrigSteps body arr n cur mem st
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, cur, mem, st, hwf, hcur0, hbound => by
    have hcur_lt : cur < arr.hdr.len := by omega
    have hget : arrGet mem arr cur = .ok (directLoad mem arr.hdr.dataPtr cur) :=
      directLoad_eq_arrGet htr hcur0 hcur_lt
    unfold execFastSteps execOrigSteps
    rw [hget]
    dsimp only
    have hwf' : ArrWf (body mem st cur (directLoad mem arr.hdr.dataPtr cur)).1 arr :=
      arrWf_preserved_by_body hinv hwf st cur (directLoad mem arr.hdr.dataPtr cur)
    have hcur1_0 : 0 ≤ cur + 1 := by omega
    have hbound1 : (cur + 1) + (n : Int) ≤ arr.hdr.len := by omega
    exact execFastSteps_eq_execOrigSteps body arr hinv htr n (cur + 1)
      (body mem st cur (directLoad mem arr.hdr.dataPtr cur)).1
      (body mem st cur (directLoad mem arr.hdr.dataPtr cur)).2
      hwf' hcur1_0 hbound1

/-- Requirement 1 (Full Fast-Path Loop Equivalence & Trap-Freedom):
    When `0 <= lo /\ hi <= arr.hdr.len /\ arr.hdr.trie = none`, the hoisted loop
    takes the fast path, never traps, and equals `execOrigLoop` identically. -/
theorem fast_path_hoist_eq_orig {S : Type} (body : BodyStep S) (arr : ArrObj)
    (lo hi : Int) (mem : RawMem) (st : S)
    (hwf : ArrWf mem arr)
    (hinv : FlatDataInvariant body arr)
    (hpre : preheaderFastCond arr lo hi) :
    execHoistedLoop body arr lo hi mem st = execOrigLoop body arr lo hi mem st ∧
    ∃ mem' st', execHoistedLoop body arr lo hi mem st = .ok mem' st' := by
  have hchk : preheaderFastCheck arr lo hi = true :=
    (preheaderFastCheck_eq_true_iff arr lo hi).2 hpre
  have heq : execHoistedLoop body arr lo hi mem st = execOrigLoop body arr lo hi mem st := by
    unfold execHoistedLoop execOrigLoop
    simp only [hchk, ↓reduceIte]
    by_cases hlt : lo < hi
    · have hbound : lo + (tripCount lo hi : Int) ≤ arr.hdr.len := by
        have hhi := hpre.2.1
        unfold tripCount
        simp only [hlt, ↓reduceIte]
        omega
      exact execFastSteps_eq_execOrigSteps body arr hinv hpre.2.2
        (tripCount lo hi) lo mem st hwf hpre.1 hbound
    · have htc : tripCount lo hi = 0 := by
        unfold tripCount
        simp only [hlt, ↓reduceIte]
      rw [htc]
      rfl
  refine ⟨heq, ?_⟩
  unfold execHoistedLoop
  simp only [hchk, ↓reduceIte]
  exact execFastSteps_never_traps body arr.hdr.dataPtr (tripCount lo hi) lo mem st

/-- Requirement 2 (Fallback Branch Exact Preservation):
    Whenever `trie != none \/ hi > len` (or `lo < 0`), the preheader guard routes to
    the fallback branch, which preserves EXACT semantics on every out-of-bounds or
    COW-trie array (exact final memory, exact accumulator state, exact trap index). -/
theorem fallback_branch_preserves_exact_semantics {S : Type} (body : BodyStep S) (arr : ArrObj)
    (lo hi : Int) (mem : RawMem) (st : S)
    (hfb : arr.hdr.trie ≠ none ∨ hi > arr.hdr.len ∨ lo < 0) :
    preheaderFastCheck arr lo hi = false ∧
    execHoistedLoop body arr lo hi mem st = execOrigLoop body arr lo hi mem st := by
  have hchk : preheaderFastCheck arr lo hi = false := by
    rw [preheaderFastCheck_eq_false_iff]
    rcases hfb with htr | hhi | hlo
    · exact Or.inr (Or.inr htr)
    · exact Or.inr (Or.inl hhi)
    · exact Or.inl hlo
  refine ⟨hchk, ?_⟩
  unfold execHoistedLoop execOrigLoop
  rw [hchk]
  rfl

/-- Dedicated Corollary 2a: On every COW-trie array (`arr.hdr.trie = some t`),
    `execHoistedLoop` takes the fallback branch and matches `execOrigLoop` identically. -/
theorem fallback_cow_trie_exact {S : Type} (body : BodyStep S) (arr : ArrObj)
    (t : CowTrie) (lo hi : Int) (mem : RawMem) (st : S)
    (htr : arr.hdr.trie = some t) :
    preheaderFastCheck arr lo hi = false ∧
    execHoistedLoop body arr lo hi mem st = execOrigLoop body arr lo hi mem st := by
  apply fallback_branch_preserves_exact_semantics
  left
  rw [htr]
  intro h
  cases h

/-- Dedicated Corollary 2b: On every out-of-bounds upper limit (`hi > arr.hdr.len`),
    `execHoistedLoop` takes the fallback branch and matches `execOrigLoop` identically. -/
theorem fallback_oob_hi_exact {S : Type} (body : BodyStep S) (arr : ArrObj)
    (lo hi : Int) (mem : RawMem) (st : S)
    (hoob : hi > arr.hdr.len) :
    preheaderFastCheck arr lo hi = false ∧
    execHoistedLoop body arr lo hi mem st = execOrigLoop body arr lo hi mem st := by
  apply fallback_branch_preserves_exact_semantics
  exact Or.inr (Or.inl hoob)

/-- Dedicated Corollary 2c: On any out-of-bounds loop with `0 ≤ lo ≤ arr.hdr.len < hi`,
    BOTH `execHoistedLoop` and `execOrigLoop` trap at the exact boundary index `arr.hdr.len`
    after executing the exact prefix `[lo, arr.hdr.len)`. -/
theorem execOrigSteps_traps_at_len {S : Type} (body : BodyStep S) (arr : ArrObj)
    (hinv : FlatDataInvariant body arr) :
    ∀ (k : Nat) (rem : Nat) (cur : Int) (mem : RawMem) (st : S),
      ArrWf mem arr →
      0 ≤ cur →
      cur + (k : Int) = arr.hdr.len →
      ∃ mem' st',
        execOrigSteps body arr (k + (rem + 1)) cur mem st =
          .trappedOob mem' st' arr.hdr.len
  | 0, rem, cur, mem, st, _, _, heq => by
    have hcur : cur = arr.hdr.len := by omega
    subst hcur
    unfold execOrigSteps
    rw [arrGet_oob_of_ge_len mem arr (Int.le_refl _)]
    exact ⟨mem, st, rfl⟩
  | k + 1, rem, cur, mem, st, hwf, hcur0, heq => by
    have hcur_lt : cur < arr.hdr.len := by omega
    have hget_ok : ∃ v, arrGet mem arr cur = .ok v := by
      cases htr : arr.hdr.trie with
      | none =>
        exact ⟨directLoad mem arr.hdr.dataPtr cur, directLoad_eq_arrGet htr hcur0 hcur_lt⟩
      | some t =>
        exact ⟨arr.elems[cur.toNat]'(by have := hwf.len_eq; omega),
               arrGet_cow_trie_eq_elem hwf htr hcur0 hcur_lt⟩
    rcases hget_ok with ⟨v, hv⟩
    have hstep : k + 1 + (rem + 1) = (k + (rem + 1)) + 1 := by omega
    rw [hstep]
    unfold execOrigSteps
    rw [hv]
    dsimp only
    have hwf' := arrWf_preserved_by_body hinv hwf st cur v
    exact execOrigSteps_traps_at_len body arr hinv k rem (cur + 1)
      (body mem st cur v).1 (body mem st cur v).2 hwf' (by omega) (by omega)

theorem fallback_oob_traps_at_exact_len {S : Type} (body : BodyStep S) (arr : ArrObj)
    (lo hi : Int) (mem : RawMem) (st : S)
    (hwf : ArrWf mem arr) (hinv : FlatDataInvariant body arr)
    (hlo0 : 0 ≤ lo) (hlolen : lo ≤ arr.hdr.len) (hhi : arr.hdr.len < hi) :
    ∃ mem' st',
      execHoistedLoop body arr lo hi mem st = .trappedOob mem' st' arr.hdr.len ∧
      execOrigLoop body arr lo hi mem st = .trappedOob mem' st' arr.hdr.len := by
  have ⟨_, heq⟩ := fallback_oob_hi_exact body arr lo hi mem st hhi
  let k : Nat := (arr.hdr.len - lo).toNat
  let rem : Nat := (hi - arr.hdr.len - 1).toNat
  have htc : tripCount lo hi = k + (rem + 1) := by
    unfold tripCount
    have hlt : lo < hi := by omega
    simp only [hlt, ↓reduceIte]
    omega
  have hk_eq : lo + (k : Int) = arr.hdr.len := by omega
  have ⟨mem', st', htrap⟩ :=
    execOrigSteps_traps_at_len body arr hinv k rem lo mem st hwf hlo0 hk_eq
  refine ⟨mem', st', ?_, ?_⟩
  · rw [heq]
    unfold execOrigLoop
    rw [htc]
    exact htrap
  · unfold execOrigLoop
    rw [htc]
    exact htrap

/-- Empty range (`hi ≤ lo`): both `execHoistedLoop` and `execOrigLoop` execute 0 iterations
    and return `.ok mem st` regardless of `trie` or out-of-bounds `lo`/`hi`. -/
theorem empty_range_hoist_eq_orig {S : Type} (body : BodyStep S) (arr : ArrObj)
    (lo hi : Int) (mem : RawMem) (st : S) (hempty : hi ≤ lo) :
    execHoistedLoop body arr lo hi mem st = .ok mem st ∧
    execOrigLoop body arr lo hi mem st = .ok mem st := by
  have htc : tripCount lo hi = 0 := by
    unfold tripCount
    have hnot : ¬ (lo < hi) := by omega
    simp only [hnot, ↓reduceIte]
  constructor
  · unfold execHoistedLoop
    rw [htc]
    split <;> rfl
  · unfold execOrigLoop
    rw [htc]
    rfl

/-- Master Unconditional Bisimulation Theorem:
    For EVERY well-formed array `arr` (flat OR COW-trie), EVERY loop bounds `[lo, hi)`
    (in-bounds, out-of-bounds, negative, or empty), EVERY flat-data-invariant loop body,
    and EVERY initial memory/state, `execHoistedLoop` is observationally identical to
    `execOrigLoop`. -/
theorem raw_farr_preheader_hoist_sound {S : Type} (body : BodyStep S) (arr : ArrObj)
    (lo hi : Int) (mem : RawMem) (st : S)
    (hwf : ArrWf mem arr) (hinv : FlatDataInvariant body arr) :
    execHoistedLoop body arr lo hi mem st = execOrigLoop body arr lo hi mem st := by
  cases hchk : preheaderFastCheck arr lo hi with
  | true =>
    have hpre := (preheaderFastCheck_eq_true_iff arr lo hi).1 hchk
    exact (fast_path_hoist_eq_orig body arr lo hi mem st hwf hinv hpre).1
  | false =>
    unfold execHoistedLoop execOrigLoop
    rw [hchk]
    rfl

/-! ============================================================================
    Part 6: Strided Loop & Dual-Array Preheader Hoisting Extensions
    ============================================================================ -/

/-- Strided counted loop preheader check (`i = lo + k * stride`, `k ∈ [0, n)`, `stride > 0`):
    if `0 ≤ lo`, `stride > 0`, `lo + (n - 1) * stride < len`, and `trie = none`,
    every accessed index `lo + k * stride` is strictly in-bounds and equals `arrGet`. -/
theorem strided_iter_in_bounds_and_eq_arrGet
    {mem : RawMem} {arr : ArrObj} {lo stride : Int} {n k : Nat}
    (htr : arr.hdr.trie = none)
    (hlo : 0 ≤ lo) (hstride : 0 < stride)
    (hlast : lo + ((n - 1 : Nat) : Int) * stride < arr.hdr.len)
    (hk : k < n) :
    let i := lo + (k : Int) * stride
    (0 ≤ i ∧ i < arr.hdr.len) ∧
    arrGet mem arr i = .ok (directLoad mem arr.hdr.dataPtr i) := by
  have hk_le : (k : Int) ≤ ((n - 1 : Nat) : Int) := by omega
  have hmul_le : (k : Int) * stride ≤ ((n - 1 : Nat) : Int) * stride :=
    Int.mul_le_mul_of_nonneg_right hk_le (by omega)
  have hmul_nonneg : 0 ≤ (k : Int) * stride :=
    Int.mul_nonneg (Int.natCast_nonneg k) (by omega)
  have h0 : 0 ≤ lo + (k : Int) * stride := by omega
  have hlt : lo + (k : Int) * stride < arr.hdr.len := by omega
  exact ⟨⟨h0, hlt⟩, directLoad_eq_arrGet htr h0 hlt⟩

/-- Dual-array loop body (e.g., dot product or vector addition reading `arrA[i]` and `arrB[i]`). -/
abbrev DualBodyStep (S : Type) := RawMem → S → Int → Int → Int → RawMem × S

def DualFlatDataInvariant {S : Type} (body : DualBodyStep S) (arrA arrB : ArrObj) : Prop :=
  ∀ (mem : RawMem) (st : S) (i vA vB : Int),
    let mem' := (body mem st i vA vB).1
    (∀ k < arrA.elems.length, mem' (slotAddr arrA.hdr.dataPtr k) = mem (slotAddr arrA.hdr.dataPtr k)) ∧
    (∀ k < arrB.elems.length, mem' (slotAddr arrB.hdr.dataPtr k) = mem (slotAddr arrB.hdr.dataPtr k))

def execDualOrigSteps {S : Type} (body : DualBodyStep S) (arrA arrB : ArrObj) :
    Nat → Int → RawMem → S → LoopResult S
  | 0, _, mem, st => .ok mem st
  | n + 1, cur, mem, st =>
    match arrGet mem arrA cur with
    | .oob => .trappedOob mem st cur
    | .ok vA =>
      match arrGet mem arrB cur with
      | .oob => .trappedOob mem st cur
      | .ok vB =>
        let res := body mem st cur vA vB
        execDualOrigSteps body arrA arrB n (cur + 1) res.1 res.2

def execDualFastSteps {S : Type} (body : DualBodyStep S) (ptrA ptrB : Nat) :
    Nat → Int → RawMem → S → LoopResult S
  | 0, _, mem, st => .ok mem st
  | n + 1, cur, mem, st =>
    let vA := directLoad mem ptrA cur
    let vB := directLoad mem ptrB cur
    let res := body mem st cur vA vB
    execDualFastSteps body ptrA ptrB n (cur + 1) res.1 res.2

def execDualHoistedLoop {S : Type} (body : DualBodyStep S) (arrA arrB : ArrObj)
    (lo hi : Int) (mem : RawMem) (st : S) : LoopResult S :=
  if preheaderFastCheck arrA lo hi && preheaderFastCheck arrB lo hi then
    execDualFastSteps body arrA.hdr.dataPtr arrB.hdr.dataPtr (tripCount lo hi) lo mem st
  else
    execDualOrigSteps body arrA arrB (tripCount lo hi) lo mem st

theorem execDualFastSteps_eq_execDualOrigSteps {S : Type} (body : DualBodyStep S)
    (arrA arrB : ArrObj) (hinv : DualFlatDataInvariant body arrA arrB)
    (htrA : arrA.hdr.trie = none) (htrB : arrB.hdr.trie = none) :
    ∀ (n : Nat) (cur : Int) (mem : RawMem) (st : S),
      ArrWf mem arrA → ArrWf mem arrB →
      0 ≤ cur →
      cur + (n : Int) ≤ arrA.hdr.len →
      cur + (n : Int) ≤ arrB.hdr.len →
      execDualFastSteps body arrA.hdr.dataPtr arrB.hdr.dataPtr n cur mem st =
        execDualOrigSteps body arrA arrB n cur mem st
  | 0, _, _, _, _, _, _, _, _ => rfl
  | n + 1, cur, mem, st, hwfA, hwfB, hcur0, hbdA, hbdB => by
    have hgetA := directLoad_eq_arrGet (mem := mem) htrA hcur0 (by omega)
    have hgetB := directLoad_eq_arrGet (mem := mem) htrB hcur0 (by omega)
    unfold execDualFastSteps execDualOrigSteps
    rw [hgetA, hgetB]
    dsimp only
    let vA := directLoad mem arrA.hdr.dataPtr cur
    let vB := directLoad mem arrB.hdr.dataPtr cur
    have hwfA' : ArrWf (body mem st cur vA vB).1 arrA := {
      len_eq := hwfA.len_eq
      flat_mem_ok := fun ht => by
        have ⟨hp, hf⟩ := hwfA.flat_mem_ok ht
        refine ⟨hp, fun k hk => ?_⟩
        rw [(hinv mem st cur vA vB).1 k hk]
        exact hf k hk
      trie_ok := hwfA.trie_ok
    }
    have hwfB' : ArrWf (body mem st cur vA vB).1 arrB := {
      len_eq := hwfB.len_eq
      flat_mem_ok := fun ht => by
        have ⟨hp, hf⟩ := hwfB.flat_mem_ok ht
        refine ⟨hp, fun k hk => ?_⟩
        rw [(hinv mem st cur vA vB).2 k hk]
        exact hf k hk
      trie_ok := hwfB.trie_ok
    }
    exact execDualFastSteps_eq_execDualOrigSteps body arrA arrB hinv htrA htrB
      n (cur + 1) (body mem st cur vA vB).1 (body mem st cur vA vB).2
      hwfA' hwfB' (by omega) (by omega) (by omega)

theorem dual_array_preheader_hoist_sound {S : Type} (body : DualBodyStep S)
    (arrA arrB : ArrObj) (lo hi : Int) (mem : RawMem) (st : S)
    (hwfA : ArrWf mem arrA) (hwfB : ArrWf mem arrB)
    (hinv : DualFlatDataInvariant body arrA arrB) :
    execDualHoistedLoop body arrA arrB lo hi mem st =
      execDualOrigSteps body arrA arrB (tripCount lo hi) lo mem st := by
  unfold execDualHoistedLoop
  cases hA : preheaderFastCheck arrA lo hi with
  | false => rfl
  | true =>
    cases hB : preheaderFastCheck arrB lo hi with
    | false => rfl
    | true =>
      simp only [Bool.and_true, ↓reduceIte]
      have hpreA := (preheaderFastCheck_eq_true_iff arrA lo hi).1 hA
      have hpreB := (preheaderFastCheck_eq_true_iff arrB lo hi).1 hB
      by_cases hlt : lo < hi
      · have hbdA : lo + (tripCount lo hi : Int) ≤ arrA.hdr.len := by
          have := hpreA.2.1; unfold tripCount; simp only [hlt, ↓reduceIte]; omega
        have hbdB : lo + (tripCount lo hi : Int) ≤ arrB.hdr.len := by
          have := hpreB.2.1; unfold tripCount; simp only [hlt, ↓reduceIte]; omega
        exact execDualFastSteps_eq_execDualOrigSteps body arrA arrB hinv hpreA.2.2 hpreB.2.2
          (tripCount lo hi) lo mem st hwfA hwfB hpreA.1 hbdA hbdB
      · have htc : tripCount lo hi = 0 := by
          unfold tripCount; simp only [hlt, ↓reduceIte]
        rw [htc]
        rfl

/-! ============================================================================
    Part 7: Fail-Closed Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Helper to extract the final accumulator from a `LoopResult Int`. -/
def resultAcc : LoopResult Int → Option Int
  | .ok _ acc => some acc
  | .trappedOob _ _ _ => none

/-- Helper to extract `(acc, badIdx)` from a trapped `LoopResult Int`. -/
def resultTrap : LoopResult Int → Option (Int × Int)
  | .ok _ _ => none
  | .trappedOob _ acc badIdx => some (acc, badIdx)

/-- Simple read-only sum loop body: `acc := acc + v`, memory untouched. -/
def sumBody : BodyStep Int :=
  fun mem acc _i v => (mem, acc + v)

theorem sumBody_invariant (arr : ArrObj) : FlatDataInvariant sumBody arr := by
  intro _ _ _ _ _ _ _
  rfl

/-- Helper to build a well-formed flat array in raw memory at base `basePtr`. -/
def mkFlatMem (basePtr : Nat) (elems : List Int) (oobFill : Int) : RawMem :=
  fun addr =>
    if addr ≥ basePtr ∧ (addr - basePtr) % ELEM_STRIDE = 0 then
      match elems[(addr - basePtr) / ELEM_STRIDE]? with
      | some v => v
      | none   => oobFill
    else
      oobFill

def mkFlatArr (basePtr : Nat) (elems : List Int) : ArrObj :=
  { hdr := { trie := none, len := (elems.length : Int), dataPtr := basePtr }
  , elems := elems }

theorem mkFlatArr_wf (basePtr : Nat) (elems : List Int) (oobFill : Int) (hptr : basePtr ≠ 0) :
    ArrWf (mkFlatMem basePtr elems oobFill) (mkFlatArr basePtr elems) where
  len_eq := rfl
  flat_mem_ok := fun _ => ⟨hptr, fun k hk => by
    unfold mkFlatArr mkFlatMem slotAddr ELEM_STRIDE
    have hge : basePtr + k * 8 ≥ basePtr := by omega
    have hsub : basePtr + k * 8 - basePtr = k * 8 := by omega
    dsimp only
    rw [hsub]
    have hmod : k * 8 % 8 = 0 := Nat.mul_mod_left k 8
    have hdiv : k * 8 / 8 = k := Nat.mul_div_cancel k (by decide)
    simp [hge, hmod, hdiv]
    have hk' : k < elems.length := hk
    rw [List.getElem?_eq_getElem hk']
    rfl⟩
  trie_ok := fun _ h => by cases h

/-- Helper to build a well-formed COW-trie array whose raw memory holds stale data. -/
def mkCowTrieArr (stalePtr : Nat) (elems : List Int) : ArrObj :=
  { hdr := { trie := some { lookup := fun k => elems[k]? }
           , len := (elems.length : Int)
           , dataPtr := stalePtr }
  , elems := elems }

theorem mkCowTrieArr_wf (mem : RawMem) (stalePtr : Nat) (elems : List Int) :
    ArrWf mem (mkCowTrieArr stalePtr elems) where
  len_eq := rfl
  flat_mem_ok := fun h => by cases h
  trie_ok := fun t ht k => by
    unfold mkCowTrieArr at ht
    injection ht with ht'
    rw [← ht']
    rfl

/-- Negative Control 1: Omitting `trie = none` from the preheader guard is UNSOUND.
    A well-formed COW-trie array with `elems = [42]` and stale raw buffer `999`
    produces `.ok _ 42` under `execOrigLoop`, whereas `execFastSteps` reads `999`. -/
theorem neg_ctrl_drop_trie_check_unsound :
    ¬ (∀ (mem : RawMem) (arr : ArrObj) (lo hi : Int),
        ArrWf mem arr → 0 ≤ lo → hi ≤ arr.hdr.len →
        execFastSteps sumBody arr.hdr.dataPtr (tripCount lo hi) lo mem 0 =
          execOrigLoop sumBody arr lo hi mem 0) := by
  intro hall
  let mem : RawMem := fun _ => 999
  let arr : ArrObj := mkCowTrieArr 0x1000 [42]
  have h := congrArg resultAcc
    (hall mem arr 0 1 (mkCowTrieArr_wf mem 0x1000 [42]) (by omega) (by decide))
  have hfast : resultAcc (execFastSteps sumBody arr.hdr.dataPtr (tripCount 0 1) 0 mem 0) =
      some 999 := by decide
  have horig : resultAcc (execOrigLoop sumBody arr 0 1 mem 0) = some 42 := by decide
  rw [hfast, horig] at h
  cases h

/-- Negative Control 2: Omitting `hi ≤ len` from the preheader guard is UNSOUND.
    A well-formed flat array of length 3 looped over `[0, 4)` traps `.trappedOob` at `i = 3`
    under `execOrigLoop`, whereas `execFastSteps` silently reads OOB memory and returns `.ok`. -/
theorem neg_ctrl_drop_hi_bound_unsound :
    ¬ (∀ (mem : RawMem) (arr : ArrObj) (lo hi : Int),
        ArrWf mem arr → 0 ≤ lo → arr.hdr.trie = none →
        execFastSteps sumBody arr.hdr.dataPtr (tripCount lo hi) lo mem 0 =
          execOrigLoop sumBody arr lo hi mem 0) := by
  intro hall
  let mem : RawMem := mkFlatMem 0x1000 [10, 20, 30] 777
  let arr : ArrObj := mkFlatArr 0x1000 [10, 20, 30]
  have h := congrArg resultAcc
    (hall mem arr 0 4 (mkFlatArr_wf 0x1000 [10, 20, 30] 777 (by decide)) (by omega) rfl)
  have hfast : resultAcc (execFastSteps sumBody arr.hdr.dataPtr (tripCount 0 4) 0 mem 0) =
      some 837 := by decide
  have horig : resultAcc (execOrigLoop sumBody arr 0 4 mem 0) = none := by decide
  rw [hfast, horig] at h
  cases h

/-- Negative Control 3: Omitting `0 ≤ lo` from the preheader guard is UNSOUND.
    A well-formed flat array looped over `[-1, 2)` traps `.trappedOob` at `i = -1`
    under `execOrigLoop`, whereas `execFastSteps` silently reads `(-1).toNat = 0`. -/
theorem neg_ctrl_drop_lo_nonneg_unsound :
    ¬ (∀ (mem : RawMem) (arr : ArrObj) (lo hi : Int),
        ArrWf mem arr → hi ≤ arr.hdr.len → arr.hdr.trie = none →
        execFastSteps sumBody arr.hdr.dataPtr (tripCount lo hi) lo mem 0 =
          execOrigLoop sumBody arr lo hi mem 0) := by
  intro hall
  let mem : RawMem := mkFlatMem 0x1000 [10, 20, 30] 0
  let arr : ArrObj := mkFlatArr 0x1000 [10, 20, 30]
  have h := congrArg resultAcc
    (hall mem arr (-1) 2 (mkFlatArr_wf 0x1000 [10, 20, 30] 0 (by decide)) (by decide) rfl)
  have hfast : resultAcc (execFastSteps sumBody arr.hdr.dataPtr (tripCount (-1) 2) (-1) mem 0) =
      some 40 := by decide
  have horig : resultAcc (execOrigLoop sumBody arr (-1) 2 mem 0) = none := by decide
  rw [hfast, horig] at h
  cases h

/-- Negative Control 4: Dropping backing-buffer invariance (`FlatDataInvariant`) breaks
    `ArrWf` preservation when a loop body overwrites `arr`'s flat buffer with a different value. -/
def clobberBody (targetAddr : Nat) (newVal : Int) : BodyStep Int :=
  fun mem acc _i v => (fun a => if a == targetAddr then newVal else mem a, acc + v)

theorem neg_ctrl_clobber_breaks_invariance :
    ¬ FlatDataInvariant (clobberBody (slotAddr 16 1) 999) (mkFlatArr 16 [10, 20]) := by
  intro hinv
  let mem : RawMem := mkFlatMem 16 [10, 20] 0
  have h := hinv mem 0 0 10 1 (by decide)
  have hL : (clobberBody (slotAddr 16 1) 999 mem 0 0 10).1 (slotAddr 16 1) = 999 := by decide
  have hR : mem (slotAddr 16 1) = 20 := by decide
  change (clobberBody (slotAddr 16 1) 999 mem 0 0 10).1 (slotAddr 16 1) = mem (slotAddr 16 1) at h
  rw [hL, hR] at h
  omega

/-! ============================================================================
    Part 8: Executable Kernel-Checked Witnesses
    ============================================================================ -/

/-- Witness 1: Flat array `[10, 20, 30, 40, 50]` summed over `[1, 4)` takes the hoisted
    fast path (`preheaderFastCheck = true`) and yields `90` under BOTH hoisted and original. -/
theorem witness_flat_fast_path_sum :
    let mem := mkFlatMem 0x1000 [10, 20, 30, 40, 50] 0
    let arr := mkFlatArr 0x1000 [10, 20, 30, 40, 50]
    preheaderFastCheck arr 1 4 = true ∧
    resultAcc (execHoistedLoop sumBody arr 1 4 mem 0) = some 90 ∧
    resultAcc (execOrigLoop sumBody arr 1 4 mem 0) = some 90 := by
  decide

/-- Witness 2: COW-trie array `[7, 8, 9]` with stale raw memory (`999`) summed over `[0, 3)`
    takes the fallback branch (`preheaderFastCheck = false`) and yields `24` under BOTH. -/
theorem witness_cow_trie_fallback_sum :
    let mem : RawMem := fun _ => 999
    let arr := mkCowTrieArr 0x1000 [7, 8, 9]
    preheaderFastCheck arr 0 3 = false ∧
    resultAcc (execHoistedLoop sumBody arr 0 3 mem 0) = some 24 ∧
    resultAcc (execOrigLoop sumBody arr 0 3 mem 0) = some 24 := by
  decide

/-- Witness 3: Out-of-bounds flat array `[10, 20, 30]` looped over `[0, 5)` takes the fallback
    branch (`preheaderFastCheck = false`) and traps at exact index `3` with partial sum `60`
    under BOTH hoisted and original. -/
theorem witness_oob_fallback_trap :
    let mem := mkFlatMem 0x1000 [10, 20, 30] 777
    let arr := mkFlatArr 0x1000 [10, 20, 30]
    preheaderFastCheck arr 0 5 = false ∧
    resultTrap (execHoistedLoop sumBody arr 0 5 mem 0) = some (60, 3) ∧
    resultTrap (execOrigLoop sumBody arr 0 5 mem 0) = some (60, 3) := by
  decide

/-- Witness 4: Empty loop `[5, 2)` on an OOB COW-trie array performs 0 iterations and preserves
    initial accumulator `77` without trapping under BOTH hoisted and original. -/
theorem witness_empty_range_safe :
    let mem : RawMem := fun _ => 0
    let arr := mkCowTrieArr 0x1000 [1, 2]
    resultAcc (execHoistedLoop sumBody arr 5 2 mem 77) = some 77 ∧
    resultAcc (execOrigLoop sumBody arr 5 2 mem 77) = some 77 := by
  decide

end ZedVerify.RawFarrPreheaderHoistSound
