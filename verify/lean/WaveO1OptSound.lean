/-
  Wave O1-B — Formal Zero-Trust Lean 4 Soundness Proofs
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/WaveO1OptSound.lean

  Complete zero-trust formal proofs covering all 6 Wave O1
  optimization & runtime passes plus 6 fail-closed negative-control theorems:
    1. Hybrid Flat Contiguous CoW `S1Arr` <-> Immutable Functional Array Bisimulation
       (`flat_arr_cow_bisim`)
    2. `rc == 1` Linear Box Field Extraction
       (`linear_box_take_sound`)
    3. Non-Clobbering Fixed-Frame Cold Stub Preservation
       (`cold_stub_frame_preserve_sound`)
    4. Static `int64` Interval & Induction-Variable Unchecking
       (`int_range_uncheck_sound`)
    5. Exact Euclidean Power-of-2 `div`/`mod` == `SAR`/`AND`
       (`euc_pow2_sar_and_sound`)
    6. 4-Wide AVX2 Strict-IEEE Loop Vectorization Under Zero-Aliasing
       (`avx2_strict_ieee_vec_sound`)
    7. Six Fail-Closed Negative-Control Theorems:
       - `neg_flat_inplace_when_shared_corrupts_alias`
       - `neg_box_take_when_shared_causes_uaf`
       - `neg_unpreserved_cold_call_clobbers_live_xmm`
       - `neg_uncheck_overflow_diverges_from_bigint`
       - `neg_trunc_div_differs_on_negative_odd`
       - `neg_aliased_overlap_breaks_vectorization`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/WaveO1OptSound.lean
-/

namespace ZedVerify.WaveO1OptSound

/-! ## Section 1: Hybrid Flat Contiguous CoW `S1Arr` <-> Immutable Functional Array Bisimulation
    (`flat_arr_cow_bisim`) -/

/-- Threshold above which a flat contiguous `S1Arr` promotes to an adaptive persistent trie. -/
def FLAT_MAX_LEN : Nat := 512

/-- Hybrid flat-contiguous / adaptive-trie array cell (`S1Arr`) with explicit RC header,
    length, capacity, backing-mode flags (`isFlat`, `sharedCow`), and element storage. -/
structure S1Arr (α : Type) where
  rc        : Nat
  len       : Nat
  cap       : Nat
  isFlat    : Bool
  sharedCow : Bool
  data      : Array α
  deriving DecidableEq, Repr

/-- Well-formedness invariant for a single live `S1Arr` cell. -/
def S1ArrWF {α : Type} (a : S1Arr α) : Prop :=
  a.rc ≥ 1 ∧
  a.len = a.data.size ∧
  a.len ≤ a.cap ∧
  a.isFlat = decide (a.len ≤ FLAT_MAX_LEN) ∧
  a.sharedCow = decide (a.rc > 1)

/-- Outcome of reading an `S1Arr` handle from the runtime heap. -/
inductive ArrReadOutcome (α : Type) where
  | ok (val : α)
  | oob
  | uaf
  deriving DecidableEq, Repr

/-- Heap of `S1Arr` cells with monotonic allocator (`nextId`) and live-object counter. -/
structure FlatArrHeap (α : Type) where
  cells       : Nat → Option (S1Arr α)
  nextId      : Nat
  liveObjects : Nat

/-- Exact count of live `S1Arr` objects (`rc ≥ 1`) in `[0, bound)`. -/
def countLiveArr {α : Type} (cells : Nat → Option (S1Arr α)) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      countLiveArr cells n +
      match cells n with
      | some a => if a.rc ≥ 1 then 1 else 0
      | none   => 0

/-- Heap well-formedness invariant: every allocated cell is valid (`S1ArrWF`),
    all ids `≥ nextId` are unallocated, and `liveObjects` equals the exact live count. -/
def FlatArrHeapWF {α : Type} (h : FlatArrHeap α) : Prop :=
  (∀ k a, h.cells k = some a → k < h.nextId ∧ S1ArrWF a) ∧
  (∀ k, h.nextId ≤ k → h.cells k = none) ∧
  h.liveObjects = countLiveArr h.cells h.nextId

/-- Reference immutable functional array specification (`get`, `set`, `push`, `len`). -/
def specGet {α : Type} (xs : Array α) (idx : Nat) : ArrReadOutcome α :=
  match xs[idx]? with
  | some v => .ok v
  | none   => .oob

def specSet {α : Type} (xs : Array α) (idx : Nat) (v : α) : Array α :=
  xs.setIfInBounds idx v

def specPush {α : Type} (xs : Array α) (v : α) : Array α :=
  xs.push v

/-- Runtime `S1Arr` read: checks liveness (`rc ≥ 1`) and bounds (`idx < len`). -/
def s1ArrGet {α : Type} (h : FlatArrHeap α) (id idx : Nat) : ArrReadOutcome α :=
  match h.cells id with
  | none => .uaf
  | some a =>
      if a.rc ≥ 1 then
        match a.data[idx]? with
        | some v => .ok v
        | none   => .oob
      else
        .uaf

/-- Runtime `S1Arr` `set`: mutates in-place when `rc == 1`, or performs CoW clone
    into a fresh unique handle when `rc > 1` (preserving all surviving aliases). -/
def s1ArrSet {α : Type} (h : FlatArrHeap α) (id idx : Nat) (val : α) :
    FlatArrHeap α × Nat :=
  match h.cells id with
  | none => (h, id)
  | some a =>
      let newData := a.data.setIfInBounds idx val
      if a.rc == 1 then
        let a' : S1Arr α := {
          rc        := 1
          len       := a.len
          cap       := a.cap
          isFlat    := decide (a.len ≤ FLAT_MAX_LEN)
          sharedCow := false
          data      := newData
        }
        ({ h with cells := fun k => if k = id then some a' else h.cells k }, id)
      else
        let newId := h.nextId
        let oldA' : S1Arr α := {
          a with
          rc        := a.rc - 1
          sharedCow := decide (a.rc - 1 > 1)
        }
        let freshA : S1Arr α := {
          rc        := 1
          len       := a.len
          cap       := a.cap
          isFlat    := decide (a.len ≤ FLAT_MAX_LEN)
          sharedCow := false
          data      := newData
        }
        let cells' := fun k =>
          if k = newId then some freshA
          else if k = id then some oldA'
          else h.cells k
        ({ cells := cells', nextId := newId + 1, liveObjects := h.liveObjects + 1 }, newId)

/-- Runtime `S1Arr` `push`: appends in-place when `rc == 1`, or CoW-clones when `rc > 1`,
    promoting `isFlat` to `false` (adaptive persistent trie) once `len + 1 > 512`. -/
def s1ArrPush {α : Type} (h : FlatArrHeap α) (id : Nat) (val : α) :
    FlatArrHeap α × Nat :=
  match h.cells id with
  | none => (h, id)
  | some a =>
      let newLen := a.len + 1
      let newCap := if newLen ≤ a.cap then a.cap else max newLen (a.cap * 2)
      let newFlat := decide (newLen ≤ FLAT_MAX_LEN)
      let newData := a.data.push val
      if a.rc == 1 then
        let a' : S1Arr α := {
          rc        := 1
          len       := newLen
          cap       := newCap
          isFlat    := newFlat
          sharedCow := false
          data      := newData
        }
        ({ h with cells := fun k => if k = id then some a' else h.cells k }, id)
      else
        let newId := h.nextId
        let oldA' : S1Arr α := {
          a with
          rc        := a.rc - 1
          sharedCow := decide (a.rc - 1 > 1)
        }
        let freshA : S1Arr α := {
          rc        := 1
          len       := newLen
          cap       := newCap
          isFlat    := newFlat
          sharedCow := false
          data      := newData
        }
        let cells' := fun k =>
          if k = newId then some freshA
          else if k = id then some oldA'
          else h.cells k
        ({ cells := cells', nextId := newId + 1, liveObjects := h.liveObjects + 1 }, newId)

/-- Runtime `S1Arr` `drop`: frees cell and decrements `liveObjects` when `rc == 1`,
    or decrements `rc` when `rc > 1`. -/
def s1ArrDrop {α : Type} (h : FlatArrHeap α) (id : Nat) : FlatArrHeap α :=
  match h.cells id with
  | none => h
  | some a =>
      if a.rc ≤ 1 then
        { h with
          cells       := fun k => if k = id then none else h.cells k
          liveObjects := h.liveObjects - 1 }
      else
        let a' : S1Arr α := {
          a with
          rc        := a.rc - 1
          sharedCow := decide (a.rc - 1 > 1)
        }
        { h with cells := fun k => if k = id then some a' else h.cells k }

/-- Buggy unchecked in-place `set` (omits the `rc == 1` guard) for Negative Control 1. -/
def buggyFlatSetInPlace {α : Type} (h : FlatArrHeap α) (id idx : Nat) (val : α) :
    FlatArrHeap α :=
  match h.cells id with
  | none => h
  | some a =>
      let a' : S1Arr α := { a with data := a.data.setIfInBounds idx val }
      { h with cells := fun k => if k = id then some a' else h.cells k }

private theorem countLiveArr_update_live {α : Type}
    (cells : Nat → Option (S1Arr α)) (id : Nat) (a a' : S1Arr α)
    (hget : cells id = some a) (hrc : a.rc ≥ 1) (hrc' : a'.rc ≥ 1) :
    ∀ n, countLiveArr (fun k => if k = id then some a' else cells k) n =
         countLiveArr cells n := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [countLiveArr, ih]
      by_cases h : m = id
      · subst h
        simp [hget, hrc, hrc']
      · simp [h]

private theorem countLiveArr_eq_of_lt {α : Type}
    (c1 c2 : Nat → Option (S1Arr α)) :
    ∀ n, (∀ k < n, c1 k = c2 k) → countLiveArr c1 n = countLiveArr c2 n := by
  intro n h
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [countLiveArr]
      have hm : c1 m = c2 m := h m (Nat.lt_succ_self m)
      rw [hm, ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]

private theorem countLiveArr_drop_live {α : Type}
    (cells : Nat → Option (S1Arr α)) (id : Nat) (a : S1Arr α)
    (hget : cells id = some a) (hrc : a.rc ≥ 1) :
    ∀ n, id < n →
      countLiveArr (fun k => if k = id then none else cells k) n + 1 =
      countLiveArr cells n := by
  intro n hlt
  induction n with
  | zero => omega
  | succ m ih =>
      simp only [countLiveArr]
      by_cases h : m = id
      · subst h
        have hrest : countLiveArr (fun k => if k = m then none else cells k) m =
                     countLiveArr cells m :=
          countLiveArr_eq_of_lt _ _ m (fun k hk => by
            have hne : k ≠ m := Nat.ne_of_lt hk
            simp [hne])
        simp [hrest, hget, hrc]
      · have hlt' : id < m := by omega
        have hm := ih hlt'
        simp only [h, ↓reduceIte]
        omega

/-- Lemma (`get_after_set`): `s1ArrGet` after `s1ArrSet` matches functional `specGet (specSet ...)`. -/
theorem get_after_set {α : Type} (h : FlatArrHeap α) (id idx j : Nat) (val : α) (a : S1Arr α)
    (hcell : h.cells id = some a) :
    let (h', id') := s1ArrSet h id idx val
    s1ArrGet h' id' j = specGet (specSet a.data idx val) j := by
  by_cases huniq : a.rc == 1
  · simp [s1ArrSet, hcell, huniq, s1ArrGet, specGet, specSet]
  · simp [s1ArrSet, hcell, huniq, s1ArrGet, specGet, specSet]

/-- Lemma (`get_after_push`): `s1ArrGet` after `s1ArrPush` matches functional `specGet (specPush ...)`. -/
theorem get_after_push {α : Type} (h : FlatArrHeap α) (id j : Nat) (val : α) (a : S1Arr α)
    (hcell : h.cells id = some a) :
    let (h', id') := s1ArrPush h id val
    s1ArrGet h' id' j = specGet (specPush a.data val) j := by
  by_cases huniq : a.rc == 1
  · simp [s1ArrPush, hcell, huniq, s1ArrGet, specGet, specPush]
  · simp [s1ArrPush, hcell, huniq, s1ArrGet, specGet, specPush]

/-- Lemma (`len_preserved`): `s1ArrSet` preserves `len` and `s1ArrPush` increments `len` by 1
    (with adaptive trie promotion `isFlat = false` whenever `a.len + 1 > FLAT_MAX_LEN`). -/
theorem len_preserved {α : Type} (h : FlatArrHeap α) (id idx : Nat) (val : α) (a : S1Arr α)
    (hcell : h.cells id = some a) :
    (let (h', id') := s1ArrSet h id idx val
     ∃ a', h'.cells id' = some a' ∧ a'.len = a.len ∧ a'.data = specSet a.data idx val) ∧
    (let (h', id') := s1ArrPush h id val
     ∃ a', h'.cells id' = some a' ∧ a'.len = a.len + 1 ∧
           a'.data = specPush a.data val ∧
           a'.isFlat = decide (a.len + 1 ≤ FLAT_MAX_LEN)) := by
  constructor
  · by_cases huniq : a.rc == 1
    · simp only [s1ArrSet, hcell, huniq, ↓reduceIte]
      exact ⟨_, rfl, rfl, rfl⟩
    · simp only [s1ArrSet, hcell, huniq, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, rfl, rfl⟩
  · by_cases huniq : a.rc == 1
    · simp only [s1ArrPush, hcell, huniq, ↓reduceIte]
      exact ⟨_, rfl, rfl, rfl, rfl⟩
    · simp only [s1ArrPush, hcell, huniq, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- Positive Soundness Theorem 1 (`flat_arr_cow_bisim`):
    Hybrid flat-contiguous / adaptive-trie CoW `S1Arr` operations (`set`, `push`, `drop`)
    form an exact bisimulation with immutable functional arrays:
      (1) `s1ArrSet` preserves `FlatArrHeapWF` (zero UAF, `liveObjects` conserved when `rc = 1`
          and `+1` when CoW-cloned for `rc > 1`), exact `get_after_set`, `len_preserved`,
          and leaves any surviving alias (`rc > 1`) completely untouched.
      (2) `s1ArrPush` preserves `FlatArrHeapWF`, exact `get_after_push`, `len = a.len + 1`,
          adaptive trie promotion (`isFlat = false` when `a.len + 1 > 512`), and alias isolation.
      (3) `s1ArrDrop` preserves `FlatArrHeapWF`, decrementing `liveObjects` by 1 when `rc = 1`
          (zero leaks) and preserving liveness when `rc > 1` (zero UAF). -/
theorem flat_arr_cow_bisim {α : Type} (h : FlatArrHeap α) (id idx : Nat) (val : α) (a : S1Arr α)
    (hwf : FlatArrHeapWF h) (hcell : h.cells id = some a) :
    -- (1) Set bisimulation, heap WF, liveObjects conservation, and alias isolation
    (let (h', id') := s1ArrSet h id idx val
     FlatArrHeapWF h' ∧
     (∀ j, s1ArrGet h' id' j = specGet (specSet a.data idx val) j) ∧
     (a.rc = 1 → id' = id ∧ h'.liveObjects = h.liveObjects) ∧
     (a.rc > 1 → id' ≠ id ∧ h'.liveObjects = h.liveObjects + 1 ∧
                 ∀ j, s1ArrGet h' id j = specGet a.data j)) ∧
    -- (2) Push bisimulation, adaptive trie promotion (> 512), heap WF, and alias isolation
    (let (h', id') := s1ArrPush h id val
     FlatArrHeapWF h' ∧
     (∀ j, s1ArrGet h' id' j = specGet (specPush a.data val) j) ∧
     (a.len + 1 > FLAT_MAX_LEN → ∃ a', h'.cells id' = some a' ∧ a'.isFlat = false) ∧
     (a.rc = 1 → id' = id ∧ h'.liveObjects = h.liveObjects) ∧
     (a.rc > 1 → id' ≠ id ∧ h'.liveObjects = h.liveObjects + 1 ∧
                 ∀ j, s1ArrGet h' id j = specGet a.data j)) ∧
    -- (3) Drop preserves heap WF with zero leaks and zero UAF
    (let h' := s1ArrDrop h id
     FlatArrHeapWF h' ∧
     (a.rc = 1 → h'.liveObjects + 1 = h.liveObjects ∧ h'.cells id = none) ∧
     (a.rc > 1 → h'.liveObjects = h.liveObjects ∧
                 ∀ j, s1ArrGet h' id j = specGet a.data j)) := by
  have ⟨hdom, hfresh, hlive⟩ := hwf
  have ⟨hid_lt, hrc, hlen, hcap, hflat, _hcow⟩ := hdom id a hcell
  refine ⟨?_, ?_, ?_⟩
  · -- (1) s1ArrSet
    by_cases huniq : a.rc == 1
    · have hrc1 : a.rc = 1 := by simpa using huniq
      simp only [s1ArrSet, hcell, huniq, ↓reduceIte]
      refine ⟨?_, ?_, fun _ => ⟨trivial, trivial⟩, fun hgt => by omega⟩
      · refine ⟨?_, ?_, ?_⟩
        · intro k b hk
          dsimp only at hk ⊢
          by_cases hki : k = id
          · subst hki
            simp only [↓reduceIte, Option.some.injEq] at hk
            subst hk
            refine ⟨hid_lt, Nat.le_refl 1, ?_, hcap, rfl, rfl⟩
            simp [hlen]
          · simp only [hki, ↓reduceIte] at hk
            exact hdom k b hk
        · intro k hk
          dsimp only at hk ⊢
          have hne : k ≠ id := by omega
          simp [hne, hfresh k hk]
        · dsimp only
          rw [hlive, countLiveArr_update_live h.cells id a _ hcell hrc (Nat.le_refl 1)]
      · intro j
        simp [s1ArrGet, specGet, specSet]
    · have hrcgt : a.rc > 1 := by
        have hne : a.rc ≠ 1 := by simpa using huniq
        omega
      simp only [s1ArrSet, hcell, huniq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, fun h1 => by omega, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · intro k b hk
          dsimp only at hk ⊢
          by_cases hkn : k = h.nextId
          · subst hkn
            simp only [↓reduceIte, Option.some.injEq] at hk
            subst hk
            refine ⟨Nat.lt_succ_self _, Nat.le_refl 1, ?_, hcap, rfl, rfl⟩
            simp [hlen]
          · simp only [hkn, ↓reduceIte] at hk
            by_cases hki : k = id
            · subst hki
              simp only [↓reduceIte, Option.some.injEq] at hk
              subst hk
              refine ⟨Nat.lt_succ_of_lt hid_lt, ?_, hlen, hcap, hflat, rfl⟩
              dsimp only; omega
            · simp only [hki, ↓reduceIte] at hk
              have ⟨hklt, hkwf⟩ := hdom k b hk
              exact ⟨Nat.lt_succ_of_lt hklt, hkwf⟩
        · intro k hk
          dsimp only at hk ⊢
          have hkn : k ≠ h.nextId := by omega
          have hki : k ≠ id := by omega
          simp [hkn, hki, hfresh k (by omega)]
        · dsimp only
          simp only [countLiveArr, ↓reduceIte, Nat.le_refl]
          have hprefix : ∀ (fresh : S1Arr α),
              countLiveArr
                (fun k =>
                  if k = h.nextId then some fresh
                  else if k = id then some { a with rc := a.rc - 1, sharedCow := decide (a.rc - 1 > 1) }
                  else h.cells k) h.nextId =
              countLiveArr
                (fun k =>
                  if k = id then some { a with rc := a.rc - 1, sharedCow := decide (a.rc - 1 > 1) }
                  else h.cells k) h.nextId := by
            intro fresh
            apply countLiveArr_eq_of_lt
            intro k hk
            have hne : k ≠ h.nextId := Nat.ne_of_lt hk
            simp [hne]
          rw [hprefix _, countLiveArr_update_live h.cells id a _ hcell hrc (by dsimp only; omega), hlive]
      · intro j
        simp [s1ArrGet, specGet, specSet]
      · intro _
        refine ⟨by omega, trivial, fun j => ?_⟩
        have hne : id ≠ h.nextId := Nat.ne_of_lt hid_lt
        have hge1 : a.rc - 1 ≥ 1 := by omega
        simp [s1ArrGet, hne, hge1, specGet]
  · -- (2) s1ArrPush
    by_cases huniq : a.rc == 1
    · have hrc1 : a.rc = 1 := by simpa using huniq
      simp only [s1ArrPush, hcell, huniq, ↓reduceIte]
      refine ⟨?_, ?_, ?_, fun _ => ⟨trivial, trivial⟩, fun hgt => by omega⟩
      · refine ⟨?_, ?_, ?_⟩
        · intro k b hk
          dsimp only at hk ⊢
          by_cases hki : k = id
          · subst hki
            simp only [↓reduceIte, Option.some.injEq] at hk
            subst hk
            refine ⟨hid_lt, Nat.le_refl 1, ?_, ?_, rfl, rfl⟩
            · simp [hlen]
            · dsimp only; split <;> omega
          · simp only [hki, ↓reduceIte] at hk
            exact hdom k b hk
        · intro k hk
          dsimp only at hk ⊢
          have hne : k ≠ id := by omega
          simp [hne, hfresh k hk]
        · dsimp only
          rw [hlive, countLiveArr_update_live h.cells id a _ hcell hrc (Nat.le_refl 1)]
      · intro j
        simp [s1ArrGet, specGet, specPush]
      · intro hgt512
        refine ⟨_, rfl, ?_⟩
        simp only [FLAT_MAX_LEN] at hgt512 ⊢
        simp [show ¬ (a.len + 1 ≤ 512) by omega]
    · have hrcgt : a.rc > 1 := by
        have hne : a.rc ≠ 1 := by simpa using huniq
        omega
      simp only [s1ArrPush, hcell, huniq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_, fun h1 => by omega, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · intro k b hk
          dsimp only at hk ⊢
          by_cases hkn : k = h.nextId
          · subst hkn
            simp only [↓reduceIte, Option.some.injEq] at hk
            subst hk
            refine ⟨Nat.lt_succ_self _, Nat.le_refl 1, ?_, ?_, rfl, rfl⟩
            · simp [hlen]
            · dsimp only; split <;> omega
          · simp only [hkn, ↓reduceIte] at hk
            by_cases hki : k = id
            · subst hki
              simp only [↓reduceIte, Option.some.injEq] at hk
              subst hk
              refine ⟨Nat.lt_succ_of_lt hid_lt, ?_, hlen, hcap, hflat, rfl⟩
              dsimp only; omega
            · simp only [hki, ↓reduceIte] at hk
              have ⟨hklt, hkwf⟩ := hdom k b hk
              exact ⟨Nat.lt_succ_of_lt hklt, hkwf⟩
        · intro k hk
          dsimp only at hk ⊢
          have hkn : k ≠ h.nextId := by omega
          have hki : k ≠ id := by omega
          simp [hkn, hki, hfresh k (by omega)]
        · dsimp only
          simp only [countLiveArr, ↓reduceIte, Nat.le_refl]
          have hprefix : ∀ (fresh : S1Arr α),
              countLiveArr
                (fun k =>
                  if k = h.nextId then some fresh
                  else if k = id then some { a with rc := a.rc - 1, sharedCow := decide (a.rc - 1 > 1) }
                  else h.cells k) h.nextId =
              countLiveArr
                (fun k =>
                  if k = id then some { a with rc := a.rc - 1, sharedCow := decide (a.rc - 1 > 1) }
                  else h.cells k) h.nextId := by
            intro fresh
            apply countLiveArr_eq_of_lt
            intro k hk
            have hne : k ≠ h.nextId := Nat.ne_of_lt hk
            simp [hne]
          rw [hprefix _, countLiveArr_update_live h.cells id a _ hcell hrc (by dsimp only; omega), hlive]
      · intro j
        simp [s1ArrGet, specGet, specPush]
      · intro hgt512
        refine ⟨_, rfl, ?_⟩
        simp only [FLAT_MAX_LEN] at hgt512 ⊢
        simp [show ¬ (a.len + 1 ≤ 512) by omega]
      · intro _
        refine ⟨by omega, trivial, fun j => ?_⟩
        have hne : id ≠ h.nextId := Nat.ne_of_lt hid_lt
        have hge1 : a.rc - 1 ≥ 1 := by omega
        simp [s1ArrGet, hne, hge1, specGet]
  · -- (3) s1ArrDrop
    by_cases hle1 : a.rc ≤ 1
    · have hrc1 : a.rc = 1 := by omega
      have hcnt := countLiveArr_drop_live h.cells id a hcell hrc h.nextId hid_lt
      simp only [s1ArrDrop, hcell, hle1, ↓reduceIte]
      refine ⟨?_, fun _ => ⟨by omega, by simp⟩, fun hgt => by omega⟩
      refine ⟨?_, ?_, ?_⟩
      · intro k b hk
        dsimp only at hk ⊢
        by_cases hki : k = id
        · simp [hki] at hk
        · simp only [hki, ↓reduceIte] at hk
          exact hdom k b hk
      · intro k hk
        dsimp only at hk ⊢
        have hne : k ≠ id := by omega
        simp [hne, hfresh k hk]
      · dsimp only; omega
    · have hrcgt : a.rc > 1 := by omega
      simp only [s1ArrDrop, hcell, hle1, ↓reduceIte]
      refine ⟨?_, fun h1 => by omega, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · intro k b hk
          dsimp only at hk ⊢
          by_cases hki : k = id
          · subst hki
            simp only [↓reduceIte, Option.some.injEq] at hk
            subst hk
            refine ⟨hid_lt, ?_, hlen, hcap, hflat, rfl⟩
            dsimp only; omega
          · simp only [hki, ↓reduceIte] at hk
            exact hdom k b hk
        · intro k hk
          dsimp only at hk ⊢
          have hne : k ≠ id := by omega
          simp [hne, hfresh k hk]
        · dsimp only
          rw [hlive, countLiveArr_update_live h.cells id a _ hcell hrc (by dsimp only; omega)]
      · intro _
        refine ⟨trivial, fun j => ?_⟩
        have hge1 : a.rc - 1 ≥ 1 := by omega
        simp [s1ArrGet, hge1, specGet]

/--
info: 'ZedVerify.WaveO1OptSound.flat_arr_cow_bisim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO1OptSound.flat_arr_cow_bisim


/-! ## Section 2: `rc == 1` Linear Box Field Extraction (`linear_box_take_sound`) -/

/-- Heap cell for an owned RC field object stored inside a box shell. -/
structure FieldCell where
  rc      : Nat
  payload : Nat
  freed   : Bool
  deriving DecidableEq, Repr

/-- Heap cell for a boxed container shell whose field slot `ws[fpos]` holds `Option Nat`
    (`some fid` when populated, `none` when zeroed to `0`). -/
structure BoxCell where
  rc       : Nat
  fieldPtr : Option Nat
  freed    : Bool
  deriving DecidableEq, Repr

/-- Outcome of reading a field pointer. -/
inductive FieldReadOutcome where
  | ok (payload : Nat)
  | uaf
  deriving DecidableEq, Repr

/-- Combined box/field runtime state tracking double-frees and use-after-frees. -/
structure BoxHeap where
  box         : BoxCell
  field       : FieldCell
  doubleFrees : Nat
  uafs        : Nat
  deriving DecidableEq, Repr

/-- Drop one reference to the field cell, recording a double-free if already freed or `rc == 0`. -/
def dropField (st : BoxHeap) : BoxHeap :=
  if st.field.freed || st.field.rc == 0 then
    { st with doubleFrees := st.doubleFrees + 1 }
  else if st.field.rc == 1 then
    { st with field := { st.field with rc := 0, freed := true } }
  else
    { st with field := { st.field with rc := st.field.rc - 1 } }

/-- Drop one reference to the box shell: when `box.rc == 1`, frees the shell and
    drops its `fieldPtr` iff `ws[fpos] ≠ 0` (`fieldPtr = some _`). -/
def dropBoxShell (st : BoxHeap) : BoxHeap :=
  if st.box.freed || st.box.rc == 0 then
    { st with doubleFrees := st.doubleFrees + 1 }
  else if st.box.rc == 1 then
    let st1 := { st with box := { st.box with rc := 0, freed := true } }
    match st.box.fieldPtr with
    | none   => st1
    | some _ => dropField st1
  else
    { st with box := { st.box with rc := st.box.rc - 1 } }

/-- Read the field payload from a live handle, returning `.uaf` if freed or `rc == 0`. -/
def readField (st : BoxHeap) : FieldReadOutcome :=
  if st.field.freed || st.field.rc == 0 then .uaf else .ok st.field.payload

/-- Reference unoptimized extraction: `rc_inc` the field (`rc: 1 -> 2`), return handle,
    leaving `ws[fpos]` intact so `dropBoxShell` later decrements it back to `1`. -/
def refBoxGetField (st : BoxHeap) : BoxHeap × Option Nat :=
  match st.box.fieldPtr with
  | none     => ({ st with uafs := st.uafs + 1 }, none)
  | some fid => ({ st with field := { st.field with rc := st.field.rc + 1 } }, some fid)

/-- Optimized `s1_box_take_field`: when `rc(box) == 1`, moves `ws[fpos] -> val` and
    zeroes `ws[fpos] := 0` (`none`) WITHOUT incrementing `field.rc`, so the field arrives
    at the downstream mutator with `rc == 1` instead of `rc == 2`. Falls back to
    `refBoxGetField` when `rc(box) > 1`. -/
def s1BoxTakeField (st : BoxHeap) : BoxHeap × Option Nat :=
  if st.box.rc == 1 then
    match st.box.fieldPtr with
    | none     => ({ st with uafs := st.uafs + 1 }, none)
    | some fid =>
        ({ st with box := { st.box with fieldPtr := none } }, some fid)
  else
    refBoxGetField st

/-- Buggy unchecked `s1_box_take_field` (omits the `rc(box) == 1` check) for Negative Control 2. -/
def buggyBoxTakeUnchecked (st : BoxHeap) : BoxHeap × Option Nat :=
  match st.box.fieldPtr with
  | none     => ({ st with uafs := st.uafs + 1 }, none)
  | some fid => ({ st with box := { st.box with fieldPtr := none } }, some fid)

/-- Positive Soundness Theorem 2 (`linear_box_take_sound`):
    When `box.rc = 1` and `field.rc = 1` (live, unfreed, `fieldPtr = some fid`):
      (1) Immediately after `s1BoxTakeField`, the extracted field arrives with `field.rc = 1`
          (whereas `refBoxGetField` spikes `field.rc` to `2`), and `ws[fpos]` is zeroed (`none`).
      (2) After `dropBoxShell` runs on the emptied shell, the optimized state matches the
          reference `refBoxGetField → dropBoxShell` state on `field`, `box.rc`, `box.freed`,
          `doubleFrees = 0`, `uafs = 0`, and `readField = .ok payload` (zero UAF, zero double-free).
      (3) Subsequent `dropField` cleanly frees the field (`rc = 0`, `freed = true`,
          `doubleFrees = 0`, `uafs = 0`) — exact RC conservation. -/
theorem linear_box_take_sound (fid payload : Nat) :
    let st0 : BoxHeap := {
      box         := { rc := 1, fieldPtr := some fid, freed := false }
      field       := { rc := 1, payload := payload, freed := false }
      doubleFrees := 0
      uafs        := 0
    }
    let (optTaken, optFid) := s1BoxTakeField st0
    let (refTaken, refFid) := refBoxGetField st0
    let optAfterShellDrop  := dropBoxShell optTaken
    let refAfterShellDrop  := dropBoxShell refTaken
    let optFinal           := dropField optAfterShellDrop
    let refFinal           := dropField refAfterShellDrop
    -- (1) Field arrives at mutator with rc == 1 instead of rc == 2, slot zeroed
    optFid = some fid ∧
    refFid = some fid ∧
    optTaken.field.rc = 1 ∧
    refTaken.field.rc = 2 ∧
    optTaken.box.fieldPtr = none ∧
    -- (2) After shell drop: exact RC conservation, zero double-free, zero UAF
    optAfterShellDrop.field = refAfterShellDrop.field ∧
    optAfterShellDrop.field.rc = 1 ∧
    optAfterShellDrop.box.freed = true ∧
    optAfterShellDrop.doubleFrees = 0 ∧
    optAfterShellDrop.uafs = 0 ∧
    readField optAfterShellDrop = .ok payload ∧
    -- (3) After final field drop: clean zero-RC deallocation, zero double-free
    optFinal.field = refFinal.field ∧
    optFinal.field.rc = 0 ∧
    optFinal.field.freed = true ∧
    optFinal.doubleFrees = 0 ∧
    optFinal.uafs = 0 := by
  simp [s1BoxTakeField, refBoxGetField, dropBoxShell, dropField, readField]

/--
info: 'ZedVerify.WaveO1OptSound.linear_box_take_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO1OptSound.linear_box_take_sound


/-! ## Section 3: Non-Clobbering Fixed-Frame Cold Stub Preservation
    (`cold_stub_frame_preserve_sound`) -/

/-- Abstract x86-64 machine state `(gprs, xmms, rsp, rbp, mem)`. -/
structure MachineState where
  gprs : Fin 16 → BitVec 64
  xmms : Fin 16 → BitVec 128
  rsp  : BitVec 64
  rbp  : BitVec 64
  mem  : BitVec 64 → BitVec 128

/-- System V AMD64 caller-saved GPR indices (RAX=0, RCX=1, RDX=2, RSI=6, RDI=7, R8..R11). -/
def callerSavedGprs : List (Fin 16) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩,
   ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩]

/-- All 16 XMM registers (XMM0..XMM15), caller-saved under System V AMD64. -/
def callerSavedXmms : List (Fin 16) :=
  List.finRange 16

/-- Fixed `[rbp - off]` save slot for GPR `r` (offsets `16, 32, ..., 256`). -/
def gprSlot (rbp : BitVec 64) (r : Fin 16) : BitVec 64 :=
  rbp - BitVec.ofNat 64 (16 * (r.val + 1))

/-- Fixed `[rbp - off]` save slot for XMM `x` (offsets `272, 288, ..., 512`). -/
def xmmSlot (rbp : BitVec 64) (x : Fin 16) : BitVec 64 :=
  rbp - BitVec.ofNat 64 (256 + 16 * (x.val + 1))

/-- Predicate identifying the 32 reserved `[rbp - off]` cold-stub save slots. -/
def isReservedSlot (rbp addr : BitVec 64) : Prop :=
  (∃ r : Fin 16, addr = gprSlot rbp r) ∨ (∃ x : Fin 16, addr = xmmSlot rbp x)

private theorem bv64_sub_cancel_left (rbp a b : BitVec 64) (h : rbp - a = rbp - b) : a = b := by
  bv_omega

private theorem gprSlot_inj (rbp : BitVec 64) (r1 r2 : Fin 16)
    (h : gprSlot rbp r1 = gprSlot rbp r2) : r1 = r2 := by
  unfold gprSlot at h
  have h1 := bv64_sub_cancel_left rbp _ _ h
  have h2 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat] at h2
  have hr1 : r1.val < 16 := r1.isLt
  have hr2 : r2.val < 16 := r2.isLt
  exact Fin.ext (by omega)

private theorem xmmSlot_inj (rbp : BitVec 64) (x1 x2 : Fin 16)
    (h : xmmSlot rbp x1 = xmmSlot rbp x2) : x1 = x2 := by
  unfold xmmSlot at h
  have h1 := bv64_sub_cancel_left rbp _ _ h
  have h2 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat] at h2
  have hx1 : x1.val < 16 := x1.isLt
  have hx2 : x2.val < 16 := x2.isLt
  exact Fin.ext (by omega)

private theorem gprSlot_ne_xmmSlot (rbp : BitVec 64) (r x : Fin 16) :
    gprSlot rbp r ≠ xmmSlot rbp x := by
  intro h
  unfold gprSlot xmmSlot at h
  have h1 := bv64_sub_cancel_left rbp _ _ h
  have h2 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat] at h2
  have hr : r.val < 16 := r.isLt
  have hx : x.val < 16 := x.isLt
  omega

/-- Save all 16 GPRs and 16 XMMs into fixed `[rbp - off]` frame slots without modifying `rsp`. -/
def saveFixedFrame (st : MachineState) : MachineState :=
  { st with
    mem := fun addr =>
      match (List.finRange 16).find? (fun r => decide (addr = gprSlot st.rbp r)) with
      | some r => BitVec.zeroExtend 128 (st.gprs r)
      | none =>
          match (List.finRange 16).find? (fun x => decide (addr = xmmSlot st.rbp x)) with
          | some x => st.xmms x
          | none   => st.mem addr }

/-- Restore all 16 GPRs and 16 XMMs from fixed `[rbp - off]` frame slots without modifying `rsp`. -/
def restoreFixedFrame (st : MachineState) : MachineState :=
  { st with
    gprs := fun r => BitVec.truncate 64 (st.mem (gprSlot st.rbp r))
    xmms := fun x => st.mem (xmmSlot st.rbp x) }

private theorem find_gprSlot (rbp : BitVec 64) (r : Fin 16) :
    (List.finRange 16).find? (fun r' => decide (gprSlot rbp r = gprSlot rbp r')) = some r := by
  have hmem : r ∈ List.finRange 16 := List.mem_finRange r
  cases hfind : (List.finRange 16).find? (fun r' => decide (gprSlot rbp r = gprSlot rbp r')) with
  | none =>
      have hfalse := List.find?_eq_none.mp hfind r hmem
      simp at hfalse
  | some r' =>
      have hpred := List.find?_some hfind
      simp only [decide_eq_true_eq] at hpred
      have heq : r = r' := gprSlot_inj rbp r r' hpred
      rw [heq]

private theorem find_gprSlot_at_xmmSlot (rbp : BitVec 64) (x : Fin 16) :
    (List.finRange 16).find? (fun r' => decide (xmmSlot rbp x = gprSlot rbp r')) = none := by
  apply List.find?_eq_none.mpr
  intro r' _
  simp only [decide_eq_true_eq]
  exact Ne.symm (gprSlot_ne_xmmSlot rbp r' x)

private theorem find_xmmSlot (rbp : BitVec 64) (x : Fin 16) :
    (List.finRange 16).find? (fun x' => decide (xmmSlot rbp x = xmmSlot rbp x')) = some x := by
  have hmem : x ∈ List.finRange 16 := List.mem_finRange x
  cases hfind : (List.finRange 16).find? (fun x' => decide (xmmSlot rbp x = xmmSlot rbp x')) with
  | none =>
      have hfalse := List.find?_eq_none.mp hfind x hmem
      simp at hfalse
  | some x' =>
      have hpred := List.find?_some hfind
      simp only [decide_eq_true_eq] at hpred
      have heq : x = x' := xmmSlot_inj rbp x x' hpred
      rw [heq]

private theorem saveFixedFrame_reads_gpr (st : MachineState) (r : Fin 16) :
    (saveFixedFrame st).mem (gprSlot st.rbp r) = BitVec.zeroExtend 128 (st.gprs r) := by
  simp [saveFixedFrame, find_gprSlot]

private theorem saveFixedFrame_reads_xmm (st : MachineState) (x : Fin 16) :
    (saveFixedFrame st).mem (xmmSlot st.rbp x) = st.xmms x := by
  simp [saveFixedFrame, find_gprSlot_at_xmmSlot, find_xmmSlot]

/-- Contract on a cold slow-path body: it may arbitrarily clobber GPRs, XMMs, and non-frame
    memory, provided it preserves `rsp`, `rbp`, and the reserved `[rbp - off]` save slots. -/
def ColdBodyRespectsFrame (coldBody : MachineState → MachineState) : Prop :=
  ∀ st,
    (coldBody st).rsp = st.rsp ∧
    (coldBody st).rbp = st.rbp ∧
    (∀ addr, isReservedSlot st.rbp addr → (coldBody st).mem addr = st.mem addr)

/-- `Meets` invariant: post-state preserves fixed `rsp`, `rbp`, all live caller-saved GPRs,
    and all live caller-saved XMMs. -/
def FixedFrameMeets (st0 st1 : MachineState)
    (liveGprs : List (Fin 16)) (liveXmms : List (Fin 16)) : Prop :=
  st1.rsp = st0.rsp ∧
  st1.rbp = st0.rbp ∧
  (∀ r ∈ liveGprs, st1.gprs r = st0.gprs r) ∧
  (∀ x ∈ liveXmms, st1.xmms x = st0.xmms x)

/-- Execute either the inline hot path (`takeCold = false`) or the fixed-frame wrapped
    cold slow-path stub (`takeCold = true`). -/
def execFastOrCold (takeCold : Bool)
    (hotStep coldBody : MachineState → MachineState) (st : MachineState) : MachineState :=
  if takeCold then
    restoreFixedFrame (coldBody (saveFixedFrame st))
  else
    hotStep st

/-- Buggy unpreserved cold call (omits fixed-frame save/restore) for Negative Control 3. -/
def buggyUnpreservedColdCall (coldBody : MachineState → MachineState) (st : MachineState) :
    MachineState :=
  coldBody st

/-- Positive Soundness Theorem 3 (`cold_stub_frame_preserve_sound`):
    (1) Hot-path equivalence: when `takeCold = false`, `execFastOrCold` is identical to `hotStep`.
    (2) Cold-path `Meets` preservation: for ANY `coldBody` satisfying `ColdBodyRespectsFrame`
        (even one that arbitrarily clobbers every GPR and XMM!), executing the fixed-frame
        cold stub preserves `rsp`, `rbp`, EVERY live caller-saved GPR, and EVERY live XMM. -/
theorem cold_stub_frame_preserve_sound
    (hotStep coldBody : MachineState → MachineState)
    (hcb : ColdBodyRespectsFrame coldBody)
    (st : MachineState) :
    execFastOrCold false hotStep coldBody st = hotStep st ∧
    FixedFrameMeets st (execFastOrCold true hotStep coldBody st)
      callerSavedGprs callerSavedXmms := by
  constructor
  · rfl
  · have hsave_rsp : (saveFixedFrame st).rsp = st.rsp := rfl
    have hsave_rbp : (saveFixedFrame st).rbp = st.rbp := rfl
    have ⟨hrsp, hrbp, hmem⟩ := hcb (saveFixedFrame st)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [execFastOrCold, ↓reduceIte, restoreFixedFrame]
      exact hrsp.trans hsave_rsp
    · simp only [execFastOrCold, ↓reduceIte, restoreFixedFrame]
      exact hrbp.trans hsave_rbp
    · intro r _
      simp only [execFastOrCold, ↓reduceIte, restoreFixedFrame]
      rw [hrbp, hsave_rbp]
      have hres : isReservedSlot (saveFixedFrame st).rbp (gprSlot st.rbp r) :=
        Or.inl ⟨r, rfl⟩
      rw [hmem (gprSlot st.rbp r) hres, saveFixedFrame_reads_gpr]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate, BitVec.zeroExtend]
    · intro x _
      simp only [execFastOrCold, ↓reduceIte, restoreFixedFrame]
      rw [hrbp, hsave_rbp]
      have hres : isReservedSlot (saveFixedFrame st).rbp (xmmSlot st.rbp x) :=
        Or.inr ⟨x, rfl⟩
      rw [hmem (xmmSlot st.rbp x) hres, saveFixedFrame_reads_xmm]

/--
info: 'ZedVerify.WaveO1OptSound.cold_stub_frame_preserve_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO1OptSound.cold_stub_frame_preserve_sound


/-! ## Section 4: Static `int64` Interval & Induction-Variable Unchecking
    (`int_range_uncheck_sound`) -/

/-- Maximum safe unboxed signed integer magnitude: `SAFE_MAX = 2^62 - 1`. -/
def SAFE_MAX : Int := (2 ^ 62 : Int) - 1

/-- Closed integer interval `[lo, hi]`. -/
structure IntInterval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def inInterval (x : Int) (iv : IntInterval) : Prop :=
  iv.lo ≤ x ∧ x ≤ iv.hi

def inSafeRange (x : Int) : Prop :=
  -SAFE_MAX ≤ x ∧ x ≤ SAFE_MAX

def ivInSafeRange (iv : IntInterval) : Prop :=
  -SAFE_MAX ≤ iv.lo ∧ iv.hi ≤ SAFE_MAX

/-- Abstract interval transfer functions. -/
def ivAdd (a b : IntInterval) : IntInterval :=
  { lo := a.lo + b.lo, hi := a.hi + b.hi }

def ivSub (a b : IntInterval) : IntInterval :=
  { lo := a.lo - b.hi, hi := a.hi - b.lo }

def ivNeg (a : IntInterval) : IntInterval :=
  { lo := -a.hi, hi := -a.lo }

def ivMul (a b : IntInterval) : IntInterval :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  { lo := min (min p1 p2) (min p3 p4)
    hi := max (max p1 p2) (max p3 p4) }

/-- Tagged Zed runtime integer: unboxed 64-bit `small` inside `[-SAFE_MAX, SAFE_MAX]`,
    or arbitrary-precision boxed `big` on overflow. -/
inductive ZedInt where
  | small (v : BitVec 64)
  | big   (v : Int)
  deriving DecidableEq, Repr

/-- Checked BigInt normalization: boxes to `.big` whenever `x ∉ [-SAFE_MAX, SAFE_MAX]`. -/
def checkedBox (x : Int) : ZedInt :=
  if -SAFE_MAX ≤ x ∧ x ≤ SAFE_MAX then
    .small (BitVec.ofInt 64 x)
  else
    .big x

def evalCheckedAdd (x y : Int) : ZedInt := checkedBox (x + y)
def evalCheckedSub (x y : Int) : ZedInt := checkedBox (x - y)
def evalCheckedMul (x y : Int) : ZedInt := checkedBox (x * y)
def evalCheckedNeg (x : Int)   : ZedInt := checkedBox (-x)

/-- Unchecked hardware 64-bit two's-complement operations. -/
def hwAdd (a b : BitVec 64) : BitVec 64 := a + b
def hwSub (a b : BitVec 64) : BitVec 64 := a - b
def hwMul (a b : BitVec 64) : BitVec 64 := a * b
def hwNeg (a : BitVec 64)   : BitVec 64 := -a
def hwSlt (a b : BitVec 64) : Bool      := BitVec.slt a b
def hwSle (a b : BitVec 64) : Bool      := BitVec.sle a b

private theorem bmod_eq_self_of_safe (x : Int) (hs : inSafeRange x) :
    x.bmod (2 ^ 64) = x := by
  unfold inSafeRange SAFE_MAX at hs
  unfold Int.bmod
  dsimp only
  omega

private theorem toInt_ofInt_safe (x : Int) (hs : inSafeRange x) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  exact bmod_eq_self_of_safe x hs

private theorem inInterval_mul (x y : Int) (a b : IntInterval)
    (hx : inInterval x a) (hy : inInterval y b) :
    inInterval (x * y) (ivMul a b) := by
  rcases hx with ⟨hax, hxb⟩
  rcases hy with ⟨hby, hyb⟩
  unfold inInterval ivMul
  have hlo : min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) ≤ x * y := by
    by_cases hy0 : 0 ≤ y
    · have h1 : a.lo * y ≤ x * y := Int.mul_le_mul_of_nonneg_right hax hy0
      by_cases ha0 : 0 ≤ a.lo
      · have h2 : a.lo * b.lo ≤ a.lo * y := Int.mul_le_mul_of_nonneg_left hby ha0
        omega
      · have h2 : a.lo * b.hi ≤ a.lo * y :=
          Int.mul_le_mul_of_nonpos_left (by omega) hyb
        omega
    · have h1 : a.hi * y ≤ x * y := Int.mul_le_mul_of_nonpos_right hxb (by omega)
      by_cases ha0 : 0 ≤ a.hi
      · have h2 : a.hi * b.lo ≤ a.hi * y := Int.mul_le_mul_of_nonneg_left hby ha0
        omega
      · have h2 : a.hi * b.hi ≤ a.hi * y :=
          Int.mul_le_mul_of_nonpos_left (by omega) hyb
        omega
  have hhi : x * y ≤ max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) := by
    by_cases hy0 : 0 ≤ y
    · have h1 : x * y ≤ a.hi * y := Int.mul_le_mul_of_nonneg_right hxb hy0
      by_cases ha0 : 0 ≤ a.hi
      · have h2 : a.hi * y ≤ a.hi * b.hi := Int.mul_le_mul_of_nonneg_left hyb ha0
        omega
      · have h2 : a.hi * y ≤ a.hi * b.lo :=
          Int.mul_le_mul_of_nonpos_left (by omega) hby
        omega
    · have h1 : x * y ≤ a.lo * y := Int.mul_le_mul_of_nonpos_right hax (by omega)
      by_cases ha0 : 0 ≤ a.lo
      · have h2 : a.lo * y ≤ a.lo * b.hi := Int.mul_le_mul_of_nonneg_left hyb ha0
        omega
      · have h2 : a.lo * y ≤ a.lo * b.lo :=
          Int.mul_le_mul_of_nonpos_left (by omega) hby
        omega
  exact ⟨hlo, hhi⟩

/-- Induction-variable stepper using unchecked hardware addition. -/
def runIvUnchecked (init step : BitVec 64) : Nat → BitVec 64
  | 0     => init
  | k + 1 => hwAdd (runIvUnchecked init step k) step

/-- Positive Soundness Theorem 4 (`int_range_uncheck_sound`):
    Whenever operands lie inside closed safe intervals `iv1, iv2 ⊆ [-SAFE_MAX, SAFE_MAX]`
    (`SAFE_MAX = 2^62 - 1`) and the interval transfer result fits in `[-SAFE_MAX, SAFE_MAX]`:
      (1) Unchecked hardware `add`, `sub`, `mul`, `neg` are bit-identical to arbitrary-precision
          checked BigInt arithmetic (never overflow, never produce `.big`).
      (2) Unchecked hardware signed comparisons (`slt`, `sle`, `=`) match exact `Int` comparisons.
      (3) For any induction variable `init + k * step` (`k ≤ tripCount`) whose endpoints
          `init` and `init + tripCount * step` lie in `[-SAFE_MAX, SAFE_MAX]` (with `step`
          also in `[-SAFE_MAX, SAFE_MAX]`), unchecked `runIvUnchecked` equals `init + k * step`
          at every iteration `k ≤ tripCount`. -/
theorem int_range_uncheck_sound
    (x y : Int) (iv1 iv2 : IntInterval)
    (hx : inInterval x iv1) (hy : inInterval y iv2)
    (hs1 : ivInSafeRange iv1) (hs2 : ivInSafeRange iv2) :
    let bx := BitVec.ofInt 64 x
    let by_ := BitVec.ofInt 64 y
    (ivInSafeRange (ivAdd iv1 iv2) →
      evalCheckedAdd x y = .small (hwAdd bx by_) ∧ (hwAdd bx by_).toInt = x + y) ∧
    (ivInSafeRange (ivSub iv1 iv2) →
      evalCheckedSub x y = .small (hwSub bx by_) ∧ (hwSub bx by_).toInt = x - y) ∧
    (ivInSafeRange (ivMul iv1 iv2) →
      evalCheckedMul x y = .small (hwMul bx by_) ∧ (hwMul bx by_).toInt = x * y) ∧
    (ivInSafeRange (ivNeg iv1) →
      evalCheckedNeg x = .small (hwNeg bx) ∧ (hwNeg bx).toInt = -x) ∧
    (hwSlt bx by_ = decide (x < y) ∧
     hwSle bx by_ = decide (x ≤ y) ∧
     decide (bx = by_) = decide (x = y)) ∧
    (∀ (init step : Int) (tripCount k : Nat),
      k ≤ tripCount →
      inSafeRange init →
      inSafeRange step →
      inSafeRange (init + (tripCount : Int) * step) →
      (runIvUnchecked (BitVec.ofInt 64 init) (BitVec.ofInt 64 step) k).toInt =
        init + (k : Int) * step) := by
  have hxs : inSafeRange x := by
    unfold inInterval ivInSafeRange inSafeRange at *; omega
  have hys : inSafeRange y := by
    unfold inInterval ivInSafeRange inSafeRange at *; omega
  have hbx : (BitVec.ofInt 64 x).toInt = x := toInt_ofInt_safe x hxs
  have hby : (BitVec.ofInt 64 y).toInt = y := toInt_ofInt_safe y hys
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- add
    intro hadd
    have hsum_safe : inSafeRange (x + y) := by
      unfold inInterval ivInSafeRange ivAdd inSafeRange at *
      dsimp only at hadd
      omega
    have htoInt : (hwAdd (BitVec.ofInt 64 x) (BitVec.ofInt 64 y)).toInt = x + y := by
      unfold hwAdd
      rw [BitVec.toInt_add, hbx, hby]
      exact bmod_eq_self_of_safe (x + y) hsum_safe
    refine ⟨?_, htoInt⟩
    unfold evalCheckedAdd checkedBox
    simp only [hsum_safe.1, hsum_safe.2, and_self, ↓reduceIte, ZedInt.small.injEq]
    rw [← htoInt, BitVec.ofInt_toInt]
  · -- sub
    intro hsub
    have hdiff_safe : inSafeRange (x - y) := by
      unfold inInterval ivInSafeRange ivSub inSafeRange at *
      dsimp only at hsub
      omega
    have htoInt : (hwSub (BitVec.ofInt 64 x) (BitVec.ofInt 64 y)).toInt = x - y := by
      unfold hwSub
      rw [BitVec.toInt_sub, hbx, hby]
      exact bmod_eq_self_of_safe (x - y) hdiff_safe
    refine ⟨?_, htoInt⟩
    unfold evalCheckedSub checkedBox
    simp only [hdiff_safe.1, hdiff_safe.2, and_self, ↓reduceIte, ZedInt.small.injEq]
    rw [← htoInt, BitVec.ofInt_toInt]
  · -- mul
    intro hmul
    have hprod_iv := inInterval_mul x y iv1 iv2 hx hy
    have hprod_safe : inSafeRange (x * y) := by
      unfold inInterval ivInSafeRange inSafeRange at *; omega
    have htoInt : (hwMul (BitVec.ofInt 64 x) (BitVec.ofInt 64 y)).toInt = x * y := by
      unfold hwMul
      rw [BitVec.toInt_mul, hbx, hby]
      exact bmod_eq_self_of_safe (x * y) hprod_safe
    refine ⟨?_, htoInt⟩
    unfold evalCheckedMul checkedBox
    simp only [hprod_safe.1, hprod_safe.2, and_self, ↓reduceIte, ZedInt.small.injEq]
    rw [← htoInt, BitVec.ofInt_toInt]
  · -- neg
    intro hneg
    have hneg_safe : inSafeRange (-x) := by
      unfold inInterval ivInSafeRange ivNeg inSafeRange at *
      dsimp only at hneg
      omega
    have htoInt : (hwNeg (BitVec.ofInt 64 x)).toInt = -x := by
      unfold hwNeg
      rw [BitVec.toInt_neg, hbx]
      exact bmod_eq_self_of_safe (-x) hneg_safe
    refine ⟨?_, htoInt⟩
    unfold evalCheckedNeg checkedBox
    simp only [hneg_safe.1, hneg_safe.2, and_self, ↓reduceIte, ZedInt.small.injEq]
    rw [← htoInt, BitVec.ofInt_toInt]
  · -- cmp
    refine ⟨?_, ?_, ?_⟩
    · unfold hwSlt
      apply Bool.eq_iff_iff.mpr
      rw [BitVec.slt_iff_toInt_lt, hbx, hby, decide_eq_true_iff]
    · unfold hwSle
      apply Bool.eq_iff_iff.mpr
      rw [BitVec.sle_iff_toInt_le, hbx, hby, decide_eq_true_iff]
    · apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_iff]
      constructor
      · intro heq
        have := congrArg BitVec.toInt heq
        rwa [hbx, hby] at this
      · intro heq; rw [heq]
  · -- induction variable
    intro init step tripCount k hk hinit hstep hend
    induction k with
    | zero =>
        simp [runIvUnchecked, toInt_ofInt_safe init hinit]
    | succ m ih =>
        have hm_le : m ≤ tripCount := by omega
        have ihm := ih hm_le
        have hstep_bv : (BitVec.ofInt 64 step).toInt = step := toInt_ofInt_safe step hstep
        have hcur_safe : inSafeRange (init + ((m + 1 : Nat) : Int) * step) := by
          unfold inSafeRange SAFE_MAX at hinit hend ⊢
          have h1 : (0 : Int) ≤ (m + 1 : Int) := by omega
          have h2 : (m + 1 : Int) ≤ (tripCount : Int) := by omega
          by_cases hst : 0 ≤ step
          · have ha : 0 ≤ (m + 1 : Int) * step := Int.mul_nonneg h1 hst
            have hb : (m + 1 : Int) * step ≤ (tripCount : Int) * step :=
              Int.mul_le_mul_of_nonneg_right h2 hst
            push_cast; omega
          · have ha : (m + 1 : Int) * step ≤ 0 :=
              Int.mul_nonpos_of_nonneg_of_nonpos h1 (by omega)
            have hb : (tripCount : Int) * step ≤ (m + 1 : Int) * step :=
              Int.mul_le_mul_of_nonpos_right h2 (by omega)
            push_cast; omega
        simp only [runIvUnchecked, hwAdd]
        rw [BitVec.toInt_add, ihm, hstep_bv]
        have heq : init + (m : Int) * step + step = init + ((m + 1 : Nat) : Int) * step := by
          push_cast; rw [Int.add_mul, Int.one_mul, Int.add_assoc]
        rw [heq]
        exact bmod_eq_self_of_safe _ hcur_safe

/--
info: 'ZedVerify.WaveO1OptSound.int_range_uncheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO1OptSound.int_range_uncheck_sound


/-! ## Section 5: Exact Euclidean Power-of-2 `div`/`mod` == `SAR`/`AND`
    (`euc_pow2_sar_and_sound`) -/

/-- Hardware arithmetic shift right (`SAR`) on a signed 64-bit `BitVec`. -/
def hwSar64 (x : BitVec 64) (k : Nat) : BitVec 64 :=
  BitVec.sshiftRight x k

/-- Hardware bitwise mask `x &&& (2^k - 1)` on a 64-bit `BitVec`. -/
def hwMaskPow2_64 (x : BitVec 64) (k : Nat) : BitVec 64 :=
  x &&& BitVec.ofNat 64 (2 ^ k - 1)

private theorem pow2_lt_2p63 (k : Nat) (hk : k ≤ 62) : 2 ^ k < 2 ^ 63 := by
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)

private theorem pow2_dvd_2p64 (k : Nat) (hk : k ≤ 62) : (2 ^ k : Nat) ∣ 2 ^ 64 := by
  exact Nat.pow_dvd_pow 2 (by omega)

/-- Positive Soundness Theorem 5 (`euc_pow2_sar_and_sound`):
    For ALL signed 64-bit integers `x : BitVec 64` (BOTH positive AND negative!) and
    ALL shift amounts `1 ≤ k ≤ 62`:
      (1) Exact Euclidean quotient `x.toInt.ediv (2^k)` equals `(hwSar64 x k).toInt` (`SAR`).
      (2) Exact Euclidean remainder `x.toInt.emod (2^k)` equals `(hwMaskPow2_64 x k).toInt` (`AND`).
      (3) Reconstitution identity: `x.toInt = (2^k) * (hwSar64 x k).toInt + (hwMaskPow2_64 x k).toInt`
          and `0 ≤ (hwMaskPow2_64 x k).toInt < 2^k`. -/
theorem euc_pow2_sar_and_sound (x : BitVec 64) (k : Nat) (_hk1 : 1 ≤ k) (hk62 : k ≤ 62) :
    (hwSar64 x k).toInt = x.toInt.ediv ((2 : Int) ^ k) ∧
    (hwMaskPow2_64 x k).toInt = x.toInt.emod ((2 : Int) ^ k) ∧
    x.toInt = ((2 : Int) ^ k) * (hwSar64 x k).toInt + (hwMaskPow2_64 x k).toInt ∧
    0 ≤ (hwMaskPow2_64 x k).toInt ∧
    (hwMaskPow2_64 x k).toInt < ((2 : Int) ^ k) := by
  have hpow_lt63 : 2 ^ k < 2 ^ 63 := pow2_lt_2p63 k hk62
  have hpow_lt64 : 2 ^ k < 2 ^ 64 := by omega
  have hpow_pos  : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow_int_pos : (0 : Int) < (2 : Int) ^ k :=
    Int.pow_pos (by omega : (0 : Int) < 2)
  have hpow_int_ne : ((2 : Int) ^ k) ≠ 0 := by omega
  have hsar : (hwSar64 x k).toInt = x.toInt.ediv ((2 : Int) ^ k) := by
    unfold hwSar64
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    rfl
  have hand : (hwMaskPow2_64 x k).toInt = x.toInt.emod ((2 : Int) ^ k) := by
    unfold hwMaskPow2_64
    rw [BitVec.toInt_and]
    have hmask_nat : (BitVec.ofNat 64 (2 ^ k - 1)).toNat = 2 ^ k - 1 := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmask_nat, Nat.and_two_pow_sub_one_eq_mod]
    have hmod_lt : x.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpow_pos
    have hbmod : ((x.toNat % 2 ^ k : Nat) : Int).bmod (2 ^ 64) = ((x.toNat % 2 ^ k : Nat) : Int) := by
      unfold Int.bmod
      dsimp only
      omega
    rw [hbmod]
    have hdvd : ((2 : Int) ^ k) ∣ (2 ^ 64 : Int) := by
      have ⟨q, hq⟩ := pow2_dvd_2p64 k hk62
      refine ⟨(q : Int), ?_⟩
      have hq' : ((2 ^ 64 : Nat) : Int) = ((2 ^ k * q : Nat) : Int) := congrArg Nat.cast hq
      simpa [Int.natCast_mul, Int.natCast_pow] using hq'
    rw [BitVec.toInt_eq_toNat_cond]
    by_cases hsign : 2 * x.toNat < 2 ^ 64
    · simp only [hsign, ↓reduceIte]
      change ((x.toNat % 2 ^ k : Nat) : Int) = ((x.toNat : Int) % ((2 : Int) ^ k))
      rw [Int.natCast_emod, Int.natCast_pow]
      rfl
    · simp only [hsign, ↓reduceIte]
      change ((x.toNat % 2 ^ k : Nat) : Int) = (((x.toNat : Int) - (2 ^ 64 : Int)) % ((2 : Int) ^ k))
      rcases hdvd with ⟨q, hq⟩
      rw [hq, Int.sub_mul_emod_self_left, Int.natCast_emod, Int.natCast_pow]
      rfl
  refine ⟨hsar, hand, ?_, ?_, ?_⟩
  · rw [hsar, hand]
    exact (Int.mul_ediv_add_emod x.toInt ((2 : Int) ^ k)).symm
  · rw [hand]
    exact Int.emod_nonneg x.toInt hpow_int_ne
  · rw [hand]
    exact Int.emod_lt_of_pos x.toInt hpow_int_pos

/--
info: 'ZedVerify.WaveO1OptSound.euc_pow2_sar_and_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO1OptSound.euc_pow2_sar_and_sound


/-! ## Section 6: 4-Wide AVX2 Strict-IEEE Loop Vectorization Under Zero-Aliasing
    (`avx2_strict_ieee_vec_sound`) -/

/-- Strict-IEEE floating-point algebra: completely opaque carrier `F` with binary `fadd`,
    `fmul` and **zero** associativity or commutativity axioms. -/
structure StrictIeeeOps (F : Type) where
  fadd : F → F → F
  fmul : F → F → F
  zero : F

/-- Scalar map loop (`out[i] = f(xs[i])` for `i ∈ [0, n)`). -/
def scalarMap {F : Type} (f : F → F) (xs : List F) : List F :=
  xs.map f

/-- 4-wide AVX2 map loop + scalar tail for `n % 4`. -/
def avx2Map {F : Type} (f : F → F) : List F → List F
  | x0 :: x1 :: x2 :: x3 :: rest =>
      f x0 :: f x1 :: f x2 :: f x3 :: avx2Map f rest
  | tail => tail.map f

/-- Scalar AXPY loop (`out[i] = fadd (fmul a xs[i]) ys[i]`). -/
def scalarAxpy {F : Type} (ops : StrictIeeeOps F) (a : F) : List F → List F → List F
  | x :: xs, y :: ys => ops.fadd (ops.fmul a x) y :: scalarAxpy ops a xs ys
  | _, _             => []

/-- 4-wide AVX2 AXPY loop (4 lanes in parallel) + scalar tail for `n % 4`. -/
def avx2Axpy {F : Type} (ops : StrictIeeeOps F) (a : F) : List F → List F → List F
  | x0 :: x1 :: x2 :: x3 :: xs, y0 :: y1 :: y2 :: y3 :: ys =>
      ops.fadd (ops.fmul a x0) y0 ::
      ops.fadd (ops.fmul a x1) y1 ::
      ops.fadd (ops.fmul a x2) y2 ::
      ops.fadd (ops.fmul a x3) y3 ::
      avx2Axpy ops a xs ys
  | xs, ys => scalarAxpy ops a xs ys

/-- Scalar strict-IEEE dot product (left-to-right accumulation from `acc`). -/
def scalarDot {F : Type} (ops : StrictIeeeOps F) : F → List F → List F → F
  | acc, x :: xs, y :: ys => scalarDot ops (ops.fadd acc (ops.fmul x y)) xs ys
  | acc, _, _             => acc

/-- 4-wide AVX2 strict-IEEE dot product: computes 4 lane products (`vmulpd`) in parallel
    and folds lanes in exact left-to-right order `0 → 1 → 2 → 3` (no reassociation!),
    followed by scalar tail for `n % 4`. -/
def avx2StrictDot {F : Type} (ops : StrictIeeeOps F) : F → List F → List F → F
  | acc, x0 :: x1 :: x2 :: x3 :: xs, y0 :: y1 :: y2 :: y3 :: ys =>
      let p0 := ops.fmul x0 y0
      let p1 := ops.fmul x1 y1
      let p2 := ops.fmul x2 y2
      let p3 := ops.fmul x3 y3
      let acc' := ops.fadd (ops.fadd (ops.fadd (ops.fadd acc p0) p1) p2) p3
      avx2StrictDot ops acc' xs ys
  | acc, xs, ys => scalarDot ops acc xs ys

/-- Disjointness / zero-aliasing buffer model: distinct value identities `srcId ≠ dstId`
    guarantee reads from `srcId` never observe writes to `dstId`. -/
structure BufferStore (F : Type) where
  bufs : Nat → List F

def runScalarMapDisjoint {F : Type} (st : BufferStore F) (srcId dstId : Nat) (f : F → F) :
    BufferStore F :=
  { bufs := fun id => if id = dstId then scalarMap f (st.bufs srcId) else st.bufs id }

def runAvx2MapDisjoint {F : Type} (st : BufferStore F) (srcId dstId : Nat) (f : F → F) :
    BufferStore F :=
  { bufs := fun id => if id = dstId then avx2Map f (st.bufs srcId) else st.bufs id }

private theorem avx2Map_eq_scalarMap {F : Type} (f : F → F) (xs : List F) :
    avx2Map f xs = scalarMap f xs := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | x0 :: x1 :: x2 :: x3 :: rest =>
      simp only [avx2Map, scalarMap, List.map_cons]
      rw [avx2Map_eq_scalarMap f rest]
      rfl

private theorem avx2Axpy_eq_scalarAxpy {F : Type} (ops : StrictIeeeOps F) (a : F)
    (xs ys : List F) :
    avx2Axpy ops a xs ys = scalarAxpy ops a xs ys := by
  match xs, ys with
  | x0 :: x1 :: x2 :: x3 :: xrest, y0 :: y1 :: y2 :: y3 :: yrest =>
      simp only [avx2Axpy, scalarAxpy]
      rw [avx2Axpy_eq_scalarAxpy ops a xrest yrest]
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl
  | _ :: _ :: _ :: _ :: _, [] => rfl
  | _ :: _ :: _ :: _ :: _, [_] => rfl
  | _ :: _ :: _ :: _ :: _, [_, _] => rfl
  | _ :: _ :: _ :: _ :: _, [_, _, _] => rfl

private theorem avx2StrictDot_eq_scalarDot {F : Type} (ops : StrictIeeeOps F)
    (acc : F) (xs ys : List F) :
    avx2StrictDot ops acc xs ys = scalarDot ops acc xs ys := by
  match xs, ys with
  | x0 :: x1 :: x2 :: x3 :: xrest, y0 :: y1 :: y2 :: y3 :: yrest =>
      simp only [avx2StrictDot, scalarDot]
      exact avx2StrictDot_eq_scalarDot ops _ xrest yrest
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl
  | _ :: _ :: _ :: _ :: _, [] => rfl
  | _ :: _ :: _ :: _ :: _, [_] => rfl
  | _ :: _ :: _ :: _ :: _, [_, _] => rfl
  | _ :: _ :: _ :: _ :: _, [_, _, _] => rfl

/-- Positive Soundness Theorem 6 (`avx2_strict_ieee_vec_sound`):
    Under Zed's zero-aliasing guarantee (`srcId ≠ dstId`, disjoint value identities) and
    strict-IEEE floating-point operations (NO associativity/commutativity assumed!):
      (1) 4-wide AVX2 map + `n % 4` scalar tail equals scalar map, preserving `srcId`.
      (2) 4-wide AVX2 AXPY + `n % 4` scalar tail equals scalar AXPY.
      (3) 4-wide AVX2 strict-IEEE dot product + `n % 4` scalar tail equals scalar dot product. -/
theorem avx2_strict_ieee_vec_sound {F : Type}
    (ops : StrictIeeeOps F) (f : F → F) (a acc : F)
    (st : BufferStore F) (srcId dstId : Nat) (hdisj : srcId ≠ dstId)
    (xs ys : List F) :
    (runAvx2MapDisjoint st srcId dstId f).bufs dstId =
      (runScalarMapDisjoint st srcId dstId f).bufs dstId ∧
    (runAvx2MapDisjoint st srcId dstId f).bufs srcId = st.bufs srcId ∧
    avx2Axpy ops a xs ys = scalarAxpy ops a xs ys ∧
    avx2StrictDot ops acc xs ys = scalarDot ops acc xs ys := by
  refine ⟨?_, ?_, avx2Axpy_eq_scalarAxpy ops a xs ys, avx2StrictDot_eq_scalarDot ops acc xs ys⟩
  · simp [runAvx2MapDisjoint, runScalarMapDisjoint, avx2Map_eq_scalarMap]
  · simp [runAvx2MapDisjoint, hdisj]

/--
info: 'ZedVerify.WaveO1OptSound.avx2_strict_ieee_vec_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO1OptSound.avx2_strict_ieee_vec_sound


/-! ## Section 7: Six Fail-Closed Negative-Control Theorems -/

/-- Negative Control 1 (`neg_flat_inplace_when_shared_corrupts_alias`):
    Mutating a shared flat `S1Arr` (`rc = 2`, `sharedCow = true`) in-place without checking
    `rc == 1` corrupts the surviving alias's element 0 (`999` instead of `10`). -/
theorem neg_flat_inplace_when_shared_corrupts_alias :
    let arr0 : S1Arr Nat := {
      rc        := 2
      len       := 3
      cap       := 4
      isFlat    := true
      sharedCow := true
      data      := #[10, 20, 30]
    }
    let h0 : FlatArrHeap Nat := {
      cells       := fun k => if k = 0 then some arr0 else none
      nextId      := 1
      liveObjects := 1
    }
    let bad := buggyFlatSetInPlace h0 0 0 999
    s1ArrGet bad 0 0 = .ok 999 ∧ s1ArrGet bad 0 0 ≠ .ok 10 := by
  decide

/--
info: 'ZedVerify.WaveO1OptSound.neg_flat_inplace_when_shared_corrupts_alias' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO1OptSound.neg_flat_inplace_when_shared_corrupts_alias

/-- Negative Control 2 (`neg_box_take_when_shared_causes_uaf`):
    Running `buggyBoxTakeUnchecked` on a shared box shell (`box.rc = 2`) moves the unique
    field (`field.rc = 1`) out and zeroes `ws[fpos]`. When the first consumer drops the
    field, it is freed while the second alias still expects it: both `readField` returns
    `.uaf` and the second alias's `refBoxGetField` increments `uafs` (`uafs = 1 > 0`). -/
theorem neg_box_take_when_shared_causes_uaf :
    let st0 : BoxHeap := {
      box         := { rc := 2, fieldPtr := some 42, freed := false }
      field       := { rc := 1, payload := 777, freed := false }
      doubleFrees := 0
      uafs        := 0
    }
    let (afterTake, _) := buggyBoxTakeUnchecked st0
    let afterConsumerDrop := dropField afterTake
    let (afterAliasRead, aliasFid) := refBoxGetField afterConsumerDrop
    readField afterConsumerDrop = .uaf ∧
    aliasFid = none ∧
    afterAliasRead.uafs = 1 := by
  decide

/--
info: 'ZedVerify.WaveO1OptSound.neg_box_take_when_shared_causes_uaf' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO1OptSound.neg_box_take_when_shared_causes_uaf

/-- Negative Control 3 (`neg_unpreserved_cold_call_clobbers_live_xmm`):
    Invoking a cold slow-path stub that zeroes `xmm0` without the fixed-frame save/restore
    wrapper clobbers a live caller-saved XMM register (`0#128 ≠ 0x3FF0000000000000#128`),
    violating `FixedFrameMeets`. -/
theorem neg_unpreserved_cold_call_clobbers_live_xmm :
    let liveVal : BitVec 128 := 0x3FF0000000000000#128
    let st0 : MachineState := {
      gprs := fun _ => 0#64
      xmms := fun x => if x = ⟨0, by decide⟩ then liveVal else 0#128
      rsp  := 0x7FFF00001000#64
      rbp  := 0x7FFF00001200#64
      mem  := fun _ => 0#128
    }
    let clobberXmm0 : MachineState → MachineState :=
      fun s => { s with xmms := fun _ => 0#128 }
    let bad := buggyUnpreservedColdCall clobberXmm0 st0
    bad.xmms ⟨0, by decide⟩ = 0#128 ∧
    bad.xmms ⟨0, by decide⟩ ≠ st0.xmms ⟨0, by decide⟩ ∧
    ¬ FixedFrameMeets st0 bad callerSavedGprs callerSavedXmms := by
  refine ⟨rfl, by decide, ?_⟩
  intro hmeets
  have h0 := hmeets.2.2.2 ⟨0, by decide⟩ (List.mem_finRange ⟨0, by decide⟩)
  simp [buggyUnpreservedColdCall] at h0

/--
info: 'ZedVerify.WaveO1OptSound.neg_unpreserved_cold_call_clobbers_live_xmm' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO1OptSound.neg_unpreserved_cold_call_clobbers_live_xmm

/-- Negative Control 4 (`neg_uncheck_overflow_diverges_from_bigint`):
    When operand sums exceed `SAFE_MAX = 2^62 - 1`:
      (a) `SAFE_MAX + SAFE_MAX` promotes to `.big` in checked BigInt semantics (never `.small`).
      (b) `2^62 + 2^62` wraps to `-2^63` under unchecked hardware `hwAdd`, diverging from
          exact BigInt sum `+2^63`. -/
theorem neg_uncheck_overflow_diverges_from_bigint :
    evalCheckedAdd SAFE_MAX SAFE_MAX = .big (SAFE_MAX + SAFE_MAX) ∧
    (hwAdd (BitVec.ofInt 64 (2 ^ 62 : Int)) (BitVec.ofInt 64 (2 ^ 62 : Int))).toInt =
      -(2 ^ 63 : Int) ∧
    (hwAdd (BitVec.ofInt 64 (2 ^ 62 : Int)) (BitVec.ofInt 64 (2 ^ 62 : Int))).toInt ≠
      ((2 ^ 62 : Int) + (2 ^ 62 : Int)) := by
  decide

/--
info: 'ZedVerify.WaveO1OptSound.neg_uncheck_overflow_diverges_from_bigint' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO1OptSound.neg_uncheck_overflow_diverges_from_bigint

/-- Negative Control 5 (`neg_trunc_div_differs_on_negative_odd`):
    On negative odd dividend `x = -5` and `k = 1` (`d = 2`), truncating division (`tdiv`/`tmod`)
    produces `(-2, -1)`, which disagrees with both `SAR`/`AND` and Euclidean `ediv`/`emod`
    `(-3, 1)`. -/
theorem neg_trunc_div_differs_on_negative_odd :
    let x : BitVec 64 := BitVec.ofInt 64 (-5)
    (-5 : Int).tdiv 2 = -2 ∧
    (hwSar64 x 1).toInt = -3 ∧
    (-5 : Int).tdiv 2 ≠ (hwSar64 x 1).toInt ∧
    (-5 : Int).tmod 2 = -1 ∧
    (hwMaskPow2_64 x 1).toInt = 1 ∧
    (-5 : Int).tmod 2 ≠ (hwMaskPow2_64 x 1).toInt := by
  decide

/--
info: 'ZedVerify.WaveO1OptSound.neg_trunc_div_differs_on_negative_odd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO1OptSound.neg_trunc_div_differs_on_negative_odd

/-- Sequential loop with loop-carried aliasing (`buf[i + 1] := buf[i] + 1` for `i = 0..3`). -/
def aliasedScalarLoop (buf : Array Nat) : Array Nat :=
  let b1 := buf.setIfInBounds 1 (buf.getD 0 0 + 1)
  let b2 := b1.setIfInBounds  2 (b1.getD 1 0 + 1)
  let b3 := b2.setIfInBounds  3 (b2.getD 2 0 + 1)
  b3.setIfInBounds            4 (b3.getD 3 0 + 1)

/-- Naive 4-wide SIMD loop that loads `[buf[0], buf[1], buf[2], buf[3]]` simultaneously
    before writing `[buf[1], buf[2], buf[3], buf[4]]`, ignoring the loop-carried alias. -/
def buggyAliasedAvx2Loop (buf : Array Nat) : Array Nat :=
  let v0 := buf.getD 0 0 + 1
  let v1 := buf.getD 1 0 + 1
  let v2 := buf.getD 2 0 + 1
  let v3 := buf.getD 3 0 + 1
  (((buf.setIfInBounds 1 v0).setIfInBounds 2 v1).setIfInBounds 3 v2).setIfInBounds 4 v3

/-- Negative Control 6 (`neg_aliased_overlap_breaks_vectorization`):
    When output overlaps input (`dst = src + 1`), naive 4-wide vectorization computes
    `#[10, 11, 1, 1, 1]` instead of the true scalar result `#[10, 11, 12, 13, 14]`. -/
theorem neg_aliased_overlap_breaks_vectorization :
    let init : Array Nat := #[10, 0, 0, 0, 0]
    aliasedScalarLoop init = #[10, 11, 12, 13, 14] ∧
    buggyAliasedAvx2Loop init = #[10, 11, 1, 1, 1] ∧
    buggyAliasedAvx2Loop init ≠ aliasedScalarLoop init := by
  decide

/--
info: 'ZedVerify.WaveO1OptSound.neg_aliased_overlap_breaks_vectorization' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO1OptSound.neg_aliased_overlap_breaks_vectorization

end ZedVerify.WaveO1OptSound
