/-
  Zero-Trust Lean 4 Formal Soundness Proof:
  Open-Addressing Linear-Probing Map Lookup, Insertion, & Tombstone Deletion
  over Dense Consecutive Integer Keys (CLAUDE_AUDIT S87)
  (`verify/lean/W105MapProbingConsecutiveKeysSound.lean`)

  Proves that:
  1. Linear probing `probeIdx cap h k step = (h k + step) % cap` is always
     strictly in-bounds (`< cap`), injective on `0 .. cap - 1`, and surjective
     onto `[0, cap)`, so bounded probing terminates in `≤ cap` steps and never
     crashes or loops.
  2. Lookup soundness holds unconditionally: `lookup t k = .found v` implies
     an exact matching slot `.occupied k v` exists in `[0, cap)`. Consequently,
     looking up ANY missing key ALWAYS returns `#notFound` (`.notFound`) and
     never aliases a neighbor key or crashes.
  3. Under `WFTable` (`NoDupKeys ∧ ProbeChainIntact`), lookup is both sound and
     complete: `lookup t k = .notFound ↔ ¬ keyInTable t k`.
  4. Tombstone deletion (`delete`) and tombstone-reusing insertion (`insert`)
     preserve `WFTable` and satisfy the exact map axioms:
     - `lookup (delete t k) k = .notFound`
     - `k' ≠ k → lookup (delete t k) k' = lookup t k'`
     - `(hasFreeSlot t ∨ keyInTable t k) → lookup (insert t k v) k = .found v`
     - `k' ≠ k → lookup (insert t k v) k' = lookup t k'`
  5. Over dense consecutive integer keys `[base, base + n)` (including under
     maximal hash collisions and interior tombstone deletions), every present
     key resolves to its exact value, every deleted key returns `#notFound`,
     every surviving neighbor remains intact, and every out-of-range key
     (including `base - 1` and `base + n`) ALWAYS returns `#notFound`.
  6. Negative controls (counterexamples) prove that naive `.empty` deletion,
     boundary-clamped dense indexing, and unchecked modular wrap-around all
     violate these soundness guarantees.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/W105MapProbingConsecutiveKeysSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/W105MapProbingConsecutiveKeysSound.lean
-/

namespace ZedVerify.W105MapProbingConsecutiveKeysSound

/-! ## Part 1: Slot States, Tagged `#notFound` Result, & Probe Table Geometry -/

/-- State of a single bucket in an open-addressing linear-probing hash table. -/
inductive Slot (V : Type) where
  | empty
  | tombstone
  | occupied (key : Int) (val : V)
  deriving DecidableEq

/-- Lookup outcome modeling Zed's `#notFound` sentinel versus a found value. -/
inductive LookupResult (V : Type) where
  | found (val : V)
  | notFound
  deriving DecidableEq

/-- Open-addressing hash table with positive capacity `cap`, slot array `slots`,
    and deterministic key hash function `hash : Int → Nat`. -/
structure ProbeTable (V : Type) where
  cap : Nat
  cap_pos : 0 < cap
  hash : Int → Nat
  slots : Nat → Slot V

/-- Home bucket index for key `k`. -/
def homeSlot (cap : Nat) (h : Int → Nat) (k : Int) : Nat :=
  h k % cap

/-- Linear-probing slot index at probe offset `step`. -/
def probeIdx (cap : Nat) (h : Int → Nat) (k : Int) (step : Nat) : Nat :=
  (h k + step) % cap

/-- Bounds safety: every probe index is strictly within `[0, cap)` (never crashes OOB). -/
theorem probeIdx_lt_cap {cap : Nat} (hpos : 0 < cap) (h : Int → Nat) (k : Int) (step : Nat) :
    probeIdx cap h k step < cap :=
  Nat.mod_lt _ hpos

theorem probeIdx_zero (cap : Nat) (h : Int → Nat) (k : Int) :
    probeIdx cap h k 0 = homeSlot cap h k := by
  simp [probeIdx, homeSlot]

/-- Modular injectivity: within `cap` linear-probing steps, distinct offsets hit distinct slots. -/
theorem probeIdx_injective_lt_cap {cap : Nat} (hpos : 0 < cap) (h : Int → Nat) (k : Int)
    {s1 s2 : Nat} (hs1 : s1 < cap) (hs2 : s2 < cap)
    (heq : probeIdx cap h k s1 = probeIdx cap h k s2) : s1 = s2 := by
  unfold probeIdx at heq
  have h1 : (h k % cap + s1) % cap = (h k % cap + s2) % cap := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_mod (h k % cap) s2, Nat.mod_mod, ← Nat.add_mod]
    exact heq
  have hm : h k % cap < cap := Nat.mod_lt _ hpos
  by_cases hc1 : h k % cap + s1 < cap
  · by_cases hc2 : h k % cap + s2 < cap
    · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at h1
      omega
    · have hge2 : h k % cap + s2 ≥ cap := by omega
      have hlt2 : h k % cap + s2 - cap < cap := by omega
      have hmod2 : (h k % cap + s2) % cap = h k % cap + s2 - cap := by
        rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hlt2]
      rw [Nat.mod_eq_of_lt hc1, hmod2] at h1
      omega
  · by_cases hc2 : h k % cap + s2 < cap
    · have hge1 : h k % cap + s1 ≥ cap := by omega
      have hlt1 : h k % cap + s1 - cap < cap := by omega
      have hmod1 : (h k % cap + s1) % cap = h k % cap + s1 - cap := by
        rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hlt1]
      rw [hmod1, Nat.mod_eq_of_lt hc2] at h1
      omega
    · have hge1 : h k % cap + s1 ≥ cap := by omega
      have hlt1 : h k % cap + s1 - cap < cap := by omega
      have hmod1 : (h k % cap + s1) % cap = h k % cap + s1 - cap := by
        rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hlt1]
      have hge2 : h k % cap + s2 ≥ cap := by omega
      have hlt2 : h k % cap + s2 - cap < cap := by omega
      have hmod2 : (h k % cap + s2) % cap = h k % cap + s2 - cap := by
        rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hlt2]
      rw [hmod1, hmod2] at h1
      omega

/-- Exact probe step offset from `homeSlot cap h k` to any bucket `idx < cap`. -/
def stepOfIdx (cap : Nat) (h : Int → Nat) (k : Int) (idx : Nat) : Nat :=
  (idx + cap - h k % cap) % cap

theorem stepOfIdx_lt_cap {cap : Nat} (hpos : 0 < cap) (h : Int → Nat) (k : Int) (idx : Nat) :
    stepOfIdx cap h k idx < cap :=
  Nat.mod_lt _ hpos

/-- Surjectivity: every bucket `idx < cap` is reached at `stepOfIdx cap h k idx < cap`. -/
theorem probeIdx_stepOfIdx {cap : Nat} (hpos : 0 < cap) (h : Int → Nat) (k : Int)
    {idx : Nat} (hidx : idx < cap) :
    probeIdx cap h k (stepOfIdx cap h k idx) = idx := by
  unfold probeIdx stepOfIdx
  have hm : h k % cap < cap := Nat.mod_lt _ hpos
  rw [Nat.add_mod, Nat.mod_mod]
  by_cases hle : h k % cap ≤ idx
  · have hsub : idx + cap - h k % cap = (idx - h k % cap) + cap := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : idx - h k % cap < cap)]
    have hsum : h k % cap + (idx - h k % cap) = idx := by omega
    rw [hsum, Nat.mod_eq_of_lt hidx]
  · have hlt : idx + cap - h k % cap < cap := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsum : h k % cap + (idx + cap - h k % cap) = idx + cap := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hidx]

theorem probeIdx_surjective {cap : Nat} (hpos : 0 < cap) (h : Int → Nat) (k : Int)
    {idx : Nat} (hidx : idx < cap) :
    ∃ step, step < cap ∧ probeIdx cap h k step = idx :=
  ⟨stepOfIdx cap h k idx, stepOfIdx_lt_cap hpos h k idx, probeIdx_stepOfIdx hpos h k hidx⟩

/-! ## Part 2: Total Linear-Probing Lookup, Tombstone Delete, & Insert -/

/-- Bounded linear-probing lookup loop.
    Stops immediately on `.empty` (returns `.notFound`) or matching `.occupied k v`
    (returns `.found v`); continues past `.tombstone` and non-matching `.occupied k' _`. -/
def probeLookupAux {V : Type} (t : ProbeTable V) (k : Int) (step : Nat) : Nat → LookupResult V
  | 0 => .notFound
  | fuel + 1 =>
    match t.slots (probeIdx t.cap t.hash k step) with
    | .empty => .notFound
    | .tombstone => probeLookupAux t k (step + 1) fuel
    | .occupied k' v =>
      if k' = k then .found v
      else probeLookupAux t k (step + 1) fuel

/-- Total linear-probing `Map` lookup (`≤ cap` probes, always terminates). -/
def lookup {V : Type} (t : ProbeTable V) (k : Int) : LookupResult V :=
  probeLookupAux t k 0 t.cap

/-- Locate the slot index of `k` along its probe chain for tombstone deletion. -/
def probeDeleteIdx {V : Type} (t : ProbeTable V) (k : Int) (step : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    let idx := probeIdx t.cap t.hash k step
    match t.slots idx with
    | .empty => none
    | .tombstone => probeDeleteIdx t k (step + 1) fuel
    | .occupied k' _ =>
      if k' = k then some idx
      else probeDeleteIdx t k (step + 1) fuel

/-- Tombstone deletion: replaces `k`'s slot with `.tombstone` (never `.empty`)
    so colliding probe chains passing through that slot remain unbroken. -/
def delete {V : Type} (t : ProbeTable V) (k : Int) : ProbeTable V :=
  match probeDeleteIdx t k 0 t.cap with
  | none => t
  | some idx =>
    { t with slots := fun i => if i = idx then .tombstone else t.slots i }

theorem delete_cap {V : Type} (t : ProbeTable V) (k : Int) :
    (delete t k).cap = t.cap := by
  unfold delete
  cases probeDeleteIdx t k 0 t.cap <;> rfl

/-- Locate the insertion slot for `k`:
    - If `k` is already present in the probe chain, returns its existing slot (update in place).
    - Otherwise, upon hitting `.empty` or exhausting `cap` probes, returns the first
      encountered `.tombstone` (if any) or the `.empty` slot. -/
def probeInsertIdx {V : Type} (t : ProbeTable V) (k : Int) (step : Nat)
    (firstTomb : Option Nat) : Nat → Option Nat
  | 0 => firstTomb
  | fuel + 1 =>
    let idx := probeIdx t.cap t.hash k step
    match t.slots idx with
    | .empty =>
      match firstTomb with
      | some tidx => some tidx
      | none => some idx
    | .tombstone =>
      let nextTomb := match firstTomb with
        | some tidx => some tidx
        | none => some idx
      probeInsertIdx t k (step + 1) nextTomb fuel
    | .occupied k' _ =>
      if k' = k then some idx
      else probeInsertIdx t k (step + 1) firstTomb fuel

/-- Total open-addressing insertion with in-place update and tombstone reuse. -/
def insert {V : Type} (t : ProbeTable V) (k : Int) (v : V) : ProbeTable V :=
  match probeInsertIdx t k 0 none t.cap with
  | none => t
  | some idx =>
    { t with slots := fun i => if i = idx then .occupied k v else t.slots i }

theorem insert_cap {V : Type} (t : ProbeTable V) (k : Int) (v : V) :
    (insert t k v).cap = t.cap := by
  unfold insert
  cases probeInsertIdx t k 0 none t.cap <;> rfl

/-! ## Part 3: Semantic Model & Well-Formedness Invariants (`WFTable`) -/

/-- Exact binding relation: slot `i < cap` holds `.occupied k v`. -/
def hasBinding {V : Type} (t : ProbeTable V) (k : Int) (v : V) : Prop :=
  ∃ i, i < t.cap ∧ t.slots i = .occupied k v

/-- Key membership predicate. -/
def keyInTable {V : Type} (t : ProbeTable V) (k : Int) : Prop :=
  ∃ v, hasBinding t k v

/-- A table has a free slot if some bucket `< cap` is `.empty` or `.tombstone`. -/
def hasFreeSlot {V : Type} (t : ProbeTable V) : Prop :=
  ∃ i, i < t.cap ∧ (t.slots i = .empty ∨ t.slots i = .tombstone)

/-- Invariant 1: Every live key occupies at most one slot in `[0, cap)`. -/
def NoDupKeys {V : Type} (t : ProbeTable V) : Prop :=
  ∀ i j, i < t.cap → j < t.cap →
    ∀ k v1 v2, t.slots i = .occupied k v1 → t.slots j = .occupied k v2 → i = j

/-- Invariant 2: No `.empty` slot precedes a live entry `.occupied k v` along `k`'s
    linear-probing chain (tombstones and other keys are permitted). -/
def ProbeChainIntact {V : Type} (t : ProbeTable V) : Prop :=
  ∀ k v step, step < t.cap →
    t.slots (probeIdx t.cap t.hash k step) = .occupied k v →
    ∀ j, j < step → t.slots (probeIdx t.cap t.hash k j) ≠ .empty

/-- Full well-formedness invariant for an open-addressing linear-probing table. -/
def WFTable {V : Type} (t : ProbeTable V) : Prop :=
  NoDupKeys t ∧ ProbeChainIntact t

/-- Fresh empty table of positive capacity `cap`. -/
def emptyTable {V : Type} (cap : Nat) (hpos : 0 < cap) (h : Int → Nat) : ProbeTable V where
  cap := cap
  cap_pos := hpos
  hash := h
  slots := fun _ => .empty

theorem emptyTable_WF {V : Type} (cap : Nat) (hpos : 0 < cap) (h : Int → Nat) :
    WFTable (emptyTable (V := V) cap hpos h) := by
  constructor
  · intro i j _ _ k v1 v2 h1 _
    simp [emptyTable] at h1
  · intro k v step _ hslot
    simp [emptyTable] at hslot

theorem emptyTable_not_keyInTable {V : Type} (cap : Nat) (hpos : 0 < cap) (h : Int → Nat)
    (k : Int) : ¬ keyInTable (emptyTable (V := V) cap hpos h) k := by
  intro ⟨v, i, _, hslot⟩
  simp [emptyTable] at hslot

/-! ## Part 4: Lookup Soundness, Completeness, & Missing-Key `#notFound` Theorems -/

private theorem probeLookupAux_found_implies_exists {V : Type} (t : ProbeTable V)
    (k : Int) (v : V) :
    ∀ fuel step, probeLookupAux t k step fuel = .found v →
      ∃ s, step ≤ s ∧ s < step + fuel ∧
        t.slots (probeIdx t.cap t.hash k s) = .occupied k v := by
  intro fuel
  induction fuel with
  | zero =>
    intro step h
    simp [probeLookupAux] at h
  | succ fuel ih =>
    intro step h
    unfold probeLookupAux at h
    cases hslot : t.slots (probeIdx t.cap t.hash k step) with
    | empty =>
      rw [hslot] at h
      cases h
    | tombstone =>
      rw [hslot] at h
      obtain ⟨s, hs1, hs2, hocc⟩ := ih (step + 1) h
      exact ⟨s, by omega, by omega, hocc⟩
    | occupied k' v' =>
      rw [hslot] at h
      by_cases hk : k' = k
      · simp [hk] at h
        subst hk
        subst h
        exact ⟨step, by omega, by omega, hslot⟩
      · simp [hk] at h
        obtain ⟨s, hs1, hs2, hocc⟩ := ih (step + 1) h
        exact ⟨s, by omega, by omega, hocc⟩

/-- Unconditional lookup soundness: if `lookup t k` returns `.found v`, then `t`
    genuinely contains `.occupied k v` at an in-bounds bucket `< cap`. -/
theorem lookup_found_implies_hasBinding {V : Type} (t : ProbeTable V) (k : Int) (v : V)
    (h : lookup t k = .found v) :
    hasBinding t k v := by
  obtain ⟨s, _, _, hocc⟩ := probeLookupAux_found_implies_exists t k v t.cap 0 h
  exact ⟨probeIdx t.cap t.hash k s, probeIdx_lt_cap t.cap_pos t.hash k s, hocc⟩

/-- Core S87 Missing-Key Safety Theorem (Unconditional):
    Looking up ANY key `k` not present in `t` ALWAYS returns `#notFound` (`.notFound`)
    and NEVER aliases a neighbor key or crashes. -/
theorem lookup_missing_always_notFound {V : Type} (t : ProbeTable V) (k : Int)
    (hmiss : ¬ keyInTable t k) :
    lookup t k = .notFound := by
  cases hres : lookup t k with
  | notFound => rfl
  | found v =>
    exfalso
    exact hmiss ⟨v, lookup_found_implies_hasBinding t k v hres⟩

/-- Helper: if `step` is reachable within `fuel` and no slot in `[start, step)` is `.empty`
    or `.occupied k _`, then `probeLookupAux` reaches `step` and returns `.found v`. -/
private theorem probeLookupAux_reaches_target {V : Type} (t : ProbeTable V) (k : Int) (v : V) :
    ∀ fuel start target,
      start ≤ target →
      target < start + fuel →
      t.slots (probeIdx t.cap t.hash k target) = .occupied k v →
      (∀ j, start ≤ j → j < target → t.slots (probeIdx t.cap t.hash k j) ≠ .empty) →
      (∀ j, start ≤ j → j < target → ∀ v', t.slots (probeIdx t.cap t.hash k j) ≠ .occupied k v') →
      probeLookupAux t k start fuel = .found v := by
  intro fuel
  induction fuel with
  | zero =>
    intro start target hle hlt _ _ _
    omega
  | succ fuel ih =>
    intro start target hle hlt htarget hnoEmpty hnoKey
    unfold probeLookupAux
    by_cases heq : start = target
    · subst heq
      rw [htarget]
      simp
    · have hlt_st : start < target := by omega
      cases hslot : t.slots (probeIdx t.cap t.hash k start) with
      | empty =>
        exfalso
        exact hnoEmpty start (by omega) hlt_st hslot
      | tombstone =>
        exact ih (start + 1) target (by omega) (by omega) htarget
          (fun j hj1 hj2 => hnoEmpty j (by omega) hj2)
          (fun j hj1 hj2 => hnoKey j (by omega) hj2)
      | occupied k' v' =>
        have hne : k' ≠ k := by
          intro hkk
          subst hkk
          exact hnoKey start (by omega) hlt_st v' hslot
        simp [hne]
        exact ih (start + 1) target (by omega) (by omega) htarget
          (fun j hj1 hj2 => hnoEmpty j (by omega) hj2)
          (fun j hj1 hj2 => hnoKey j (by omega) hj2)

/-- Completeness under `WFTable`: every present binding `(k, v)` is found by `lookup`. -/
theorem lookup_found_of_hasBinding {V : Type} (t : ProbeTable V) (hwf : WFTable t)
    (k : Int) (v : V) (hb : hasBinding t k v) :
    lookup t k = .found v := by
  obtain ⟨i, hi, hslot⟩ := hb
  obtain ⟨target, htarget_lt, htarget_eq⟩ := probeIdx_surjective t.cap_pos t.hash k hi
  have htarget_slot : t.slots (probeIdx t.cap t.hash k target) = .occupied k v := by
    rw [htarget_eq]; exact hslot
  apply probeLookupAux_reaches_target t k v t.cap 0 target (by omega) (by omega) htarget_slot
  · intro j _ hj
    exact hwf.2 k v target htarget_lt htarget_slot j hj
  · intro j _ hj v' hj_slot
    have hidx_eq : probeIdx t.cap t.hash k j = probeIdx t.cap t.hash k target :=
      hwf.1 _ _ (probeIdx_lt_cap t.cap_pos t.hash k j)
        (probeIdx_lt_cap t.cap_pos t.hash k target) k v' v hj_slot htarget_slot
    have hjt : j = target :=
      probeIdx_injective_lt_cap t.cap_pos t.hash k (by omega) htarget_lt hidx_eq
    omega

/-- Exact biconditional characterization of `#notFound` for well-formed tables. -/
theorem lookup_eq_notFound_iff_not_keyInTable {V : Type} (t : ProbeTable V) (hwf : WFTable t)
    (k : Int) :
    lookup t k = .notFound ↔ ¬ keyInTable t k := by
  constructor
  · intro hnf ⟨v, hb⟩
    have hf := lookup_found_of_hasBinding t hwf k v hb
    rw [hnf] at hf
    cases hf
  · exact lookup_missing_always_notFound t k

/-- Value uniqueness under `WFTable`: if `lookup t k = .found v`, then `v` is the unique
    value bound to `k` in `t`. -/
theorem lookup_unique_value {V : Type} (t : ProbeTable V) (hwf : WFTable t)
    (k : Int) (v1 v2 : V) (h1 : hasBinding t k v1) (h2 : hasBinding t k v2) :
    v1 = v2 := by
  obtain ⟨i1, hi1, hs1⟩ := h1
  obtain ⟨i2, hi2, hs2⟩ := h2
  have heq := hwf.1 i1 i2 hi1 hi2 k v1 v2 hs1 hs2
  subst heq
  rw [hs1] at hs2
  cases hs2
  rfl

/-! ## Part 5: Tombstone Deletion Soundness & Invariant Preservation -/

private theorem probeDeleteIdx_some_spec {V : Type} (t : ProbeTable V) (k : Int) :
    ∀ fuel step idx, probeDeleteIdx t k step fuel = some idx →
      idx < t.cap ∧ ∃ v, t.slots idx = .occupied k v := by
  intro fuel
  induction fuel with
  | zero =>
    intro step idx h
    simp [probeDeleteIdx] at h
  | succ fuel ih =>
    intro step idx h
    unfold probeDeleteIdx at h
    dsimp only at h
    cases hslot : t.slots (probeIdx t.cap t.hash k step) with
    | empty =>
      rw [hslot] at h
      cases h
    | tombstone =>
      rw [hslot] at h
      exact ih (step + 1) idx h
    | occupied k' v' =>
      rw [hslot] at h
      by_cases hk : k' = k
      · simp [hk] at h
        subst h
        refine ⟨probeIdx_lt_cap t.cap_pos t.hash k step, v', ?_⟩
        rw [hslot, hk]
      · simp [hk] at h
        exact ih (step + 1) idx h

private theorem probeDeleteIdx_reaches_target {V : Type} (t : ProbeTable V) (k : Int) (v : V) :
    ∀ fuel start target,
      start ≤ target →
      target < start + fuel →
      t.slots (probeIdx t.cap t.hash k target) = .occupied k v →
      (∀ j, start ≤ j → j < target → t.slots (probeIdx t.cap t.hash k j) ≠ .empty) →
      (∀ j, start ≤ j → j < target → ∀ v', t.slots (probeIdx t.cap t.hash k j) ≠ .occupied k v') →
      probeDeleteIdx t k start fuel = some (probeIdx t.cap t.hash k target) := by
  intro fuel
  induction fuel with
  | zero =>
    intro start target hle hlt _ _ _
    omega
  | succ fuel ih =>
    intro start target hle hlt htarget hnoEmpty hnoKey
    unfold probeDeleteIdx
    dsimp only
    by_cases heq : start = target
    · subst heq
      rw [htarget]
      simp
    · have hlt_st : start < target := by omega
      cases hslot : t.slots (probeIdx t.cap t.hash k start) with
      | empty =>
        exfalso
        exact hnoEmpty start (by omega) hlt_st hslot
      | tombstone =>
        exact ih (start + 1) target (by omega) (by omega) htarget
          (fun j hj1 hj2 => hnoEmpty j (by omega) hj2)
          (fun j hj1 hj2 => hnoKey j (by omega) hj2)
      | occupied k' v' =>
        have hne : k' ≠ k := by
          intro hkk
          subst hkk
          exact hnoKey start (by omega) hlt_st v' hslot
        simp [hne]
        exact ih (start + 1) target (by omega) (by omega) htarget
          (fun j hj1 hj2 => hnoEmpty j (by omega) hj2)
          (fun j hj1 hj2 => hnoKey j (by omega) hj2)

/-- Under `WFTable`, if `k` is present in `t`, `probeDeleteIdx` always finds its slot. -/
private theorem probeDeleteIdx_some_of_keyInTable {V : Type} (t : ProbeTable V) (hwf : WFTable t)
    (k : Int) (hin : keyInTable t k) :
    ∃ idx, probeDeleteIdx t k 0 t.cap = some idx := by
  obtain ⟨v, i, hi, hslot⟩ := hin
  obtain ⟨target, htarget_lt, htarget_eq⟩ := probeIdx_surjective t.cap_pos t.hash k hi
  have htarget_slot : t.slots (probeIdx t.cap t.hash k target) = .occupied k v := by
    rw [htarget_eq]; exact hslot
  refine ⟨probeIdx t.cap t.hash k target, ?_⟩
  exact probeDeleteIdx_reaches_target t k v t.cap 0 target (by omega) (by omega) htarget_slot
    (fun j _ hj => hwf.2 k v target htarget_lt htarget_slot j hj)
    (fun j _ hj v' hj_slot => by
      have hidx_eq := hwf.1 _ _ (probeIdx_lt_cap t.cap_pos t.hash k j)
        (probeIdx_lt_cap t.cap_pos t.hash k target) k v' v hj_slot htarget_slot
      have hjt := probeIdx_injective_lt_cap t.cap_pos t.hash k (by omega) htarget_lt hidx_eq
      omega)

/-- Tombstone deletion ALWAYS preserves `WFTable`:
    - Replacing an occupied slot with `.tombstone` never creates duplicate keys.
    - Replacing an occupied slot with `.tombstone` never introduces `.empty`,
      so every other key's probe chain remains strictly intact. -/
theorem delete_preserves_WFTable {V : Type} (t : ProbeTable V) (hwf : WFTable t) (k : Int) :
    WFTable (delete t k) := by
  unfold delete
  cases hdel : probeDeleteIdx t k 0 t.cap with
  | none => exact hwf
  | some idx =>
    constructor
    · intro i j hi hj k' v1 v2 h1 h2
      dsimp only at h1 h2
      by_cases hi_eq : i = idx
      · simp [hi_eq] at h1
      · simp [hi_eq] at h1
        by_cases hj_eq : j = idx
        · simp [hj_eq] at h2
        · simp [hj_eq] at h2
          exact hwf.1 i j hi hj k' v1 v2 h1 h2
    · intro k' v' step hstep hslot j hj
      dsimp only at hslot ⊢
      by_cases hs_eq : probeIdx t.cap t.hash k' step = idx
      · simp [hs_eq] at hslot
      · simp [hs_eq] at hslot
        by_cases hj_eq : probeIdx t.cap t.hash k' j = idx
        · simp [hj_eq]
        · simp [hj_eq]
          exact hwf.2 k' v' step hstep hslot j hj

/-- Deleting key `k` removes `k` from the table (`¬ keyInTable (delete t k) k`). -/
theorem delete_not_keyInTable_self {V : Type} (t : ProbeTable V) (hwf : WFTable t) (k : Int) :
    ¬ keyInTable (delete t k) k := by
  intro ⟨v, i, hi, hslot⟩
  rw [delete_cap] at hi
  unfold delete at hslot
  cases hdel : probeDeleteIdx t k 0 t.cap with
  | none =>
    rw [hdel] at hslot
    obtain ⟨idx, hfound⟩ := probeDeleteIdx_some_of_keyInTable t hwf k ⟨v, i, hi, hslot⟩
    rw [hdel] at hfound
    cases hfound
  | some idx =>
    rw [hdel] at hslot
    dsimp only at hslot
    by_cases hi_eq : i = idx
    · simp [hi_eq] at hslot
    · simp [hi_eq] at hslot
      obtain ⟨hidx_lt, v0, hidx_slot⟩ := probeDeleteIdx_some_spec t k t.cap 0 idx hdel
      have heq := hwf.1 i idx hi hidx_lt k v v0 hslot hidx_slot
      exact hi_eq heq

/-- Deleting a present key leaves at least one free slot (its newly written `.tombstone`). -/
theorem hasFreeSlot_delete_of_keyInTable {V : Type} (t : ProbeTable V) (hwf : WFTable t)
    (k : Int) (hin : keyInTable t k) :
    hasFreeSlot (delete t k) := by
  obtain ⟨idx, hdel⟩ := probeDeleteIdx_some_of_keyInTable t hwf k hin
  obtain ⟨hidx_lt, _, _⟩ := probeDeleteIdx_some_spec t k t.cap 0 idx hdel
  refine ⟨idx, by rw [delete_cap]; exact hidx_lt, Or.inr ?_⟩
  unfold delete
  rw [hdel]
  simp

/-- After deleting `k`, looking up `k` ALWAYS returns `#notFound`. -/
theorem lookup_delete_self {V : Type} (t : ProbeTable V) (hwf : WFTable t) (k : Int) :
    lookup (delete t k) k = .notFound :=
  lookup_missing_always_notFound (delete t k) k (delete_not_keyInTable_self t hwf k)

/-- Deleting `k` preserves exact bindings for every other key `k' ≠ k`. -/
theorem hasBinding_delete_other_iff {V : Type} (t : ProbeTable V) (k k' : Int) (v' : V)
    (hne : k' ≠ k) :
    hasBinding (delete t k) k' v' ↔ hasBinding t k' v' := by
  unfold delete
  cases hdel : probeDeleteIdx t k 0 t.cap with
  | none => exact Iff.rfl
  | some idx =>
    obtain ⟨_, v0, hidx_slot⟩ := probeDeleteIdx_some_spec t k t.cap 0 idx hdel
    constructor
    · intro ⟨i, hi, hslot⟩
      dsimp only at hslot
      by_cases hi_eq : i = idx
      · simp [hi_eq] at hslot
      · simp [hi_eq] at hslot
        exact ⟨i, hi, hslot⟩
    · intro ⟨i, hi, hslot⟩
      refine ⟨i, hi, ?_⟩
      dsimp only
      by_cases hi_eq : i = idx
      · subst hi_eq
        rw [hidx_slot] at hslot
        cases hslot
        exact absurd rfl hne
      · simp [hi_eq, hslot]

/-- Deleting `k` NEVER disrupts lookup of any other key `k' ≠ k` (even colliding neighbors!). -/
theorem lookup_delete_other {V : Type} (t : ProbeTable V) (hwf : WFTable t)
    (k k' : Int) (hne : k' ≠ k) :
    lookup (delete t k) k' = lookup t k' := by
  have hwf' := delete_preserves_WFTable t hwf k
  cases hres : lookup t k' with
  | found v' =>
    have hb := lookup_found_implies_hasBinding t k' v' hres
    have hb' := (hasBinding_delete_other_iff t k k' v' hne).mpr hb
    exact lookup_found_of_hasBinding (delete t k) hwf' k' v' hb'
  | notFound =>
    have hmiss := (lookup_eq_notFound_iff_not_keyInTable t hwf k').mp hres
    apply lookup_missing_always_notFound
    intro ⟨v', hb'⟩
    exact hmiss ⟨v', (hasBinding_delete_other_iff t k k' v' hne).mp hb'⟩

/-- Deleting a key that is already absent is an exact no-op. -/
theorem delete_missing_noop {V : Type} (t : ProbeTable V) (k : Int) (hmiss : ¬ keyInTable t k) :
    delete t k = t := by
  unfold delete
  cases hdel : probeDeleteIdx t k 0 t.cap with
  | none => rfl
  | some idx =>
    exfalso
    obtain ⟨hidx_lt, v0, hidx_slot⟩ := probeDeleteIdx_some_spec t k t.cap 0 idx hdel
    exact hmiss ⟨v0, idx, hidx_lt, hidx_slot⟩

/-! ## Part 6: Insertion Soundness, Tombstone Reuse, & Invariant Preservation -/

/-- Specification of `probeInsertIdx`: whenever it returns `some idx`, `idx < t.cap`,
    every slot strictly before `idx` along `k`'s probe chain is non-`.empty`, and
    either `t.slots idx = .occupied k _` (in-place update) or `t.slots idx` is
    `.empty` / `.tombstone` and `k` does not appear anywhere in `[0, start + fuel)`. -/
private theorem probeInsertIdx_spec {V : Type} (t : ProbeTable V) (hwf : WFTable t) (k : Int) :
    ∀ fuel start (firstTomb : Option Nat) idx,
      start + fuel ≤ t.cap →
      (∀ j, j < start → t.slots (probeIdx t.cap t.hash k j) ≠ .empty) →
      (∀ j, j < start → ∀ v', t.slots (probeIdx t.cap t.hash k j) ≠ .occupied k v') →
      (∀ tidx, firstTomb = some tidx →
        ∃ tstep, tstep < start ∧ probeIdx t.cap t.hash k tstep = tidx ∧
          t.slots tidx = .tombstone) →
      probeInsertIdx t k start firstTomb fuel = some idx →
      idx < t.cap ∧
      (∃ step, step < t.cap ∧ probeIdx t.cap t.hash k step = idx ∧
        ∀ j, j < step → t.slots (probeIdx t.cap t.hash k j) ≠ .empty) ∧
      ((∃ v0, t.slots idx = .occupied k v0) ∨
        ((t.slots idx = .empty ∨ t.slots idx = .tombstone) ∧
          ∀ s, s < start + fuel → ∀ v', t.slots (probeIdx t.cap t.hash k s) ≠ .occupied k v')) := by
  intro fuel
  induction fuel with
  | zero =>
    intro start firstTomb idx hle hnoEmpty hnoKey htomb hres
    unfold probeInsertIdx at hres
    obtain ⟨tstep, htstep_lt, htstep_eq, htstep_slot⟩ := htomb idx hres
    refine ⟨by rw [← htstep_eq]; exact probeIdx_lt_cap t.cap_pos t.hash k tstep,
      ⟨tstep, by omega, htstep_eq, fun j hj => hnoEmpty j (by omega)⟩,
      Or.inr ⟨Or.inr htstep_slot, fun s hs v' => hnoKey s (by omega) v'⟩⟩
  | succ fuel ih =>
    intro start firstTomb idx hle hnoEmpty hnoKey htomb hres
    unfold probeInsertIdx at hres
    dsimp only at hres
    cases hslot : t.slots (probeIdx t.cap t.hash k start) with
    | empty =>
      rw [hslot] at hres
      have hnot_in : ¬ keyInTable t k := by
        intro ⟨v', i, hi, hi_slot⟩
        obtain ⟨s, hs_lt, hs_eq⟩ := probeIdx_surjective t.cap_pos t.hash k hi
        have hs_slot : t.slots (probeIdx t.cap t.hash k s) = .occupied k v' := by
          rw [hs_eq]; exact hi_slot
        by_cases hlt : s < start
        · exact hnoKey s hlt v' hs_slot
        · by_cases heq : s = start
          · subst heq; rw [hslot] at hs_slot; cases hs_slot
          · exact hwf.2 k v' s hs_lt hs_slot start (by omega) hslot
      have hno_occ_any : ∀ s, s < start + (fuel + 1) → ∀ v',
          t.slots (probeIdx t.cap t.hash k s) ≠ .occupied k v' := by
        intro s _ v' hocc
        exact hnot_in ⟨v', probeIdx t.cap t.hash k s, probeIdx_lt_cap t.cap_pos t.hash k s, hocc⟩
      cases hft : firstTomb with
      | none =>
        rw [hft] at hres
        cases hres
        exact ⟨probeIdx_lt_cap t.cap_pos t.hash k start,
          ⟨start, by omega, rfl, hnoEmpty⟩,
          Or.inr ⟨Or.inl hslot, hno_occ_any⟩⟩
      | some t0 =>
        rw [hft] at hres
        obtain ⟨tstep, htstep_lt, htstep_eq, htstep_slot⟩ := htomb t0 hft
        cases hres
        exact ⟨by rw [← htstep_eq]; exact probeIdx_lt_cap t.cap_pos t.hash k tstep,
          ⟨tstep, by omega, htstep_eq, fun j hj => hnoEmpty j (by omega)⟩,
          Or.inr ⟨Or.inr htstep_slot, hno_occ_any⟩⟩
    | tombstone =>
      rw [hslot] at hres
      have hnoEmpty' : ∀ j, j < start + 1 → t.slots (probeIdx t.cap t.hash k j) ≠ .empty := by
        intro j hj
        by_cases hje : j = start
        · subst hje; rw [hslot]; intro hc; cases hc
        · exact hnoEmpty j (by omega)
      have hnoKey' : ∀ j, j < start + 1 → ∀ v', t.slots (probeIdx t.cap t.hash k j) ≠ .occupied k v' := by
        intro j hj v'
        by_cases hje : j = start
        · subst hje; rw [hslot]; intro hc; cases hc
        · exact hnoKey j (by omega) v'
      have htomb' : ∀ tidx, (match firstTomb with | some t0 => some t0 | none => some (probeIdx t.cap t.hash k start)) = some tidx →
          ∃ tstep, tstep < start + 1 ∧ probeIdx t.cap t.hash k tstep = tidx ∧ t.slots tidx = .tombstone := by
        intro tidx hmt
        cases hft : firstTomb with
        | some t0 =>
          rw [hft] at hmt
          obtain ⟨tstep, h1, h2, h3⟩ := htomb t0 hft
          cases hmt
          exact ⟨tstep, by omega, h2, h3⟩
        | none =>
          rw [hft] at hmt
          cases hmt
          exact ⟨start, by omega, rfl, hslot⟩
      have hrec := ih (start + 1) _ idx (by omega) hnoEmpty' hnoKey' htomb' hres
      rcases hrec with ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      rcases h3 with h3a | ⟨h3b, h3c⟩
      · exact Or.inl h3a
      · exact Or.inr ⟨h3b, fun s hs v' => h3c s (by omega) v'⟩
    | occupied k' v' =>
      rw [hslot] at hres
      by_cases hk : k' = k
      · simp [hk] at hres
        subst hres
        exact ⟨probeIdx_lt_cap t.cap_pos t.hash k start,
          ⟨start, by omega, rfl, hnoEmpty⟩,
          Or.inl ⟨v', by rw [hslot, hk]⟩⟩
      · simp [hk] at hres
        have hnoEmpty' : ∀ j, j < start + 1 → t.slots (probeIdx t.cap t.hash k j) ≠ .empty := by
          intro j hj
          by_cases hje : j = start
          · subst hje; rw [hslot]; intro hc; cases hc
          · exact hnoEmpty j (by omega)
        have hnoKey' : ∀ j, j < start + 1 → ∀ v'', t.slots (probeIdx t.cap t.hash k j) ≠ .occupied k v'' := by
          intro j hj v''
          by_cases hje : j = start
          · subst hje; rw [hslot]; intro hc; cases hc; exact hk rfl
          · exact hnoKey j (by omega) v''
        have htomb' : ∀ tidx, firstTomb = some tidx →
            ∃ tstep, tstep < start + 1 ∧ probeIdx t.cap t.hash k tstep = tidx ∧ t.slots tidx = .tombstone := by
          intro tidx hft
          obtain ⟨tstep, h1, h2, h3⟩ := htomb tidx hft
          exact ⟨tstep, by omega, h2, h3⟩
        have hrec := ih (start + 1) firstTomb idx (by omega) hnoEmpty' hnoKey' htomb' hres
        rcases hrec with ⟨h1, h2, h3⟩
        refine ⟨h1, h2, ?_⟩
        rcases h3 with h3a | ⟨h3b, h3c⟩
        · exact Or.inl h3a
        · exact Or.inr ⟨h3b, fun s hs v'' => h3c s (by omega) v''⟩

/-- Clean top-level specification of `probeInsertIdx t k 0 none t.cap = some idx`. -/
private theorem probeInsertIdx_top_spec {V : Type} (t : ProbeTable V) (hwf : WFTable t)
    (k : Int) (idx : Nat) (hres : probeInsertIdx t k 0 none t.cap = some idx) :
    idx < t.cap ∧
    (∃ step, step < t.cap ∧ probeIdx t.cap t.hash k step = idx ∧
      ∀ j, j < step → t.slots (probeIdx t.cap t.hash k j) ≠ .empty) ∧
    ((∃ v0, t.slots idx = .occupied k v0) ∨
      ((t.slots idx = .empty ∨ t.slots idx = .tombstone) ∧ ¬ keyInTable t k)) := by
  have h := probeInsertIdx_spec t hwf k t.cap 0 none idx (by omega)
    (fun j hj => by omega) (fun j hj => by omega) (fun _ hc => by cases hc) hres
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨h1, h2, ?_⟩
  rcases h3 with h3a | ⟨h3b, h3c⟩
  · exact Or.inl h3a
  · refine Or.inr ⟨h3b, ?_⟩
    intro ⟨v', i, hi, hi_slot⟩
    obtain ⟨s, hs_lt, hs_eq⟩ := probeIdx_surjective t.cap_pos t.hash k hi
    have hs_slot : t.slots (probeIdx t.cap t.hash k s) = .occupied k v' := by
      rw [hs_eq]; exact hi_slot
    exact h3c s (by omega) v' hs_slot

/-- Insertion ALWAYS preserves `WFTable` (both `NoDupKeys` and `ProbeChainIntact`). -/
theorem insert_preserves_WFTable {V : Type} (t : ProbeTable V) (hwf : WFTable t)
    (k : Int) (v : V) :
    WFTable (insert t k v) := by
  unfold insert
  cases hins : probeInsertIdx t k 0 none t.cap with
  | none => exact hwf
  | some idx =>
    obtain ⟨hidx_lt, ⟨step0, hstep0_lt, hstep0_eq, hstep0_chain⟩, hcase⟩ :=
      probeInsertIdx_top_spec t hwf k idx hins
    constructor
    · -- NoDupKeys
      intro i j hi hj k' v1 v2 h1 h2
      dsimp only at h1 h2
      by_cases hi_eq : i = idx
      · simp [hi_eq] at h1
        rcases h1 with ⟨hk_eq, _⟩
        subst hk_eq
        by_cases hj_eq : j = idx
        · omega
        · simp [hj_eq] at h2
          rcases hcase with ⟨v0, hidx_occ⟩ | ⟨_, hnot_in⟩
          · exact absurd (hwf.1 j idx hj hidx_lt k v2 v0 h2 hidx_occ) hj_eq
          · exact absurd ⟨v2, j, hj, h2⟩ hnot_in
      · simp [hi_eq] at h1
        by_cases hj_eq : j = idx
        · simp [hj_eq] at h2
          rcases h2 with ⟨hk_eq, _⟩
          subst hk_eq
          rcases hcase with ⟨v0, hidx_occ⟩ | ⟨_, hnot_in⟩
          · exact absurd (hwf.1 i idx hi hidx_lt k v1 v0 h1 hidx_occ) hi_eq
          · exact absurd ⟨v1, i, hi, h1⟩ hnot_in
        · simp [hj_eq] at h2
          exact hwf.1 i j hi hj k' v1 v2 h1 h2
    · -- ProbeChainIntact
      intro k' v' step hstep hslot j hj
      dsimp only at hslot ⊢
      by_cases hj_eq : probeIdx t.cap t.hash k' j = idx
      · simp [hj_eq]
      · simp [hj_eq]
        by_cases hs_eq : probeIdx t.cap t.hash k' step = idx
        · simp [hs_eq] at hslot
          rcases hslot with ⟨hk_eq, _⟩
          subst hk_eq
          have hstep_eq : step = step0 :=
            probeIdx_injective_lt_cap t.cap_pos t.hash k hstep hstep0_lt (hs_eq.trans hstep0_eq.symm)
          subst hstep_eq
          exact hstep0_chain j hj
        · simp [hs_eq] at hslot
          exact hwf.2 k' v' step hstep hslot j hj

/-- Helper: if `probeInsertIdx` returns `none`, then `firstTomb = none` and every slot
    in `[start, start + fuel)` is occupied by a key `≠ k`. -/
private theorem probeInsertIdx_none_implies_all_occupied {V : Type} (t : ProbeTable V) (k : Int) :
    ∀ fuel start (firstTomb : Option Nat),
      probeInsertIdx t k start firstTomb fuel = none →
      firstTomb = none ∧
      ∀ s, start ≤ s → s < start + fuel →
        ∃ k' v', k' ≠ k ∧ t.slots (probeIdx t.cap t.hash k s) = .occupied k' v' := by
  intro fuel
  induction fuel with
  | zero =>
    intro start firstTomb h
    unfold probeInsertIdx at h
    exact ⟨h, fun s hs1 hs2 => by omega⟩
  | succ fuel ih =>
    intro start firstTomb h
    unfold probeInsertIdx at h
    dsimp only at h
    cases hslot : t.slots (probeIdx t.cap t.hash k start) with
    | empty =>
      rw [hslot] at h
      cases firstTomb <;> cases h
    | tombstone =>
      rw [hslot] at h
      have hrec := ih (start + 1) _ h
      cases firstTomb <;> cases hrec.1
    | occupied k' v' =>
      rw [hslot] at h
      by_cases hk : k' = k
      · simp [hk] at h
      · simp [hk] at h
        obtain ⟨hft, hall⟩ := ih (start + 1) firstTomb h
        refine ⟨hft, fun s hs1 hs2 => ?_⟩
        by_cases hse : s = start
        · subst hse
          exact ⟨k', v', hk, hslot⟩
        · exact hall s (by omega) (by omega)

/-- Whenever `t` has a free slot (`.empty` or `.tombstone`) OR `k` is already in `t`,
    `probeInsertIdx` is guaranteed to succeed (`∃ idx, probeInsertIdx ... = some idx`). -/
theorem probeInsertIdx_some_of_capacity_or_present {V : Type} (t : ProbeTable V) (k : Int)
    (hcap : hasFreeSlot t ∨ keyInTable t k) :
    ∃ idx, probeInsertIdx t k 0 none t.cap = some idx := by
  cases hins : probeInsertIdx t k 0 none t.cap with
  | some idx => exact ⟨idx, rfl⟩
  | none =>
    exfalso
    have ⟨_, hall⟩ := probeInsertIdx_none_implies_all_occupied t k t.cap 0 none hins
    rcases hcap with ⟨i, hi, hfree⟩ | ⟨v, i, hi, hocc⟩
    · obtain ⟨s, hs_lt, hs_eq⟩ := probeIdx_surjective t.cap_pos t.hash k hi
      obtain ⟨k', v', _, hslot⟩ := hall s (by omega) (by omega)
      rw [hs_eq] at hslot
      rcases hfree with he | ht
      · rw [he] at hslot; cases hslot
      · rw [ht] at hslot; cases hslot
    · obtain ⟨s, hs_lt, hs_eq⟩ := probeIdx_surjective t.cap_pos t.hash k hi
      obtain ⟨k', v', hne, hslot⟩ := hall s (by omega) (by omega)
      rw [hs_eq, hocc] at hslot
      cases hslot
      exact hne rfl

/-- After inserting `(k, v)` into a well-formed table with capacity (or existing `k`),
    looking up `k` ALWAYS returns `.found v`. -/
theorem lookup_insert_self {V : Type} (t : ProbeTable V) (hwf : WFTable t)
    (k : Int) (v : V) (hcap : hasFreeSlot t ∨ keyInTable t k) :
    lookup (insert t k v) k = .found v := by
  have hwf' := insert_preserves_WFTable t hwf k v
  obtain ⟨idx, hins⟩ := probeInsertIdx_some_of_capacity_or_present t k hcap
  obtain ⟨hidx_lt, _, _⟩ := probeInsertIdx_top_spec t hwf k idx hins
  apply lookup_found_of_hasBinding (insert t k v) hwf' k v
  unfold insert
  rw [hins]
  exact ⟨idx, hidx_lt, by simp⟩

/-- Inserting `(k, v)` preserves exact bindings for every other key `k' ≠ k`. -/
theorem hasBinding_insert_other_iff {V : Type} (t : ProbeTable V) (hwf : WFTable t)
    (k k' : Int) (v v' : V) (hne : k' ≠ k) :
    hasBinding (insert t k v) k' v' ↔ hasBinding t k' v' := by
  unfold insert
  cases hins : probeInsertIdx t k 0 none t.cap with
  | none => exact Iff.rfl
  | some idx =>
    obtain ⟨_, _, hcase⟩ := probeInsertIdx_top_spec t hwf k idx hins
    constructor
    · intro ⟨i, hi, hslot⟩
      dsimp only at hslot
      by_cases hi_eq : i = idx
      · simp [hi_eq] at hslot
        exact absurd hslot.1.symm hne
      · simp [hi_eq] at hslot
        exact ⟨i, hi, hslot⟩
    · intro ⟨i, hi, hslot⟩
      refine ⟨i, hi, ?_⟩
      dsimp only
      by_cases hi_eq : i = idx
      · subst hi_eq
        rcases hcase with ⟨v0, hidx_occ⟩ | ⟨hfree, _⟩
        · rw [hidx_occ] at hslot
          cases hslot
          exact absurd rfl hne
        · rcases hfree with he | ht
          · rw [he] at hslot; cases hslot
          · rw [ht] at hslot; cases hslot
      · simp [hi_eq, hslot]

/-- Inserting `(k, v)` NEVER alters lookup results for any other key `k' ≠ k`. -/
theorem lookup_insert_other {V : Type} (t : ProbeTable V) (hwf : WFTable t)
    (k k' : Int) (v : V) (hne : k' ≠ k) :
    lookup (insert t k v) k' = lookup t k' := by
  have hwf' := insert_preserves_WFTable t hwf k v
  cases hres : lookup t k' with
  | found v' =>
    have hb := lookup_found_implies_hasBinding t k' v' hres
    have hb' := (hasBinding_insert_other_iff t hwf k k' v v' hne).mpr hb
    exact lookup_found_of_hasBinding (insert t k v) hwf' k' v' hb'
  | notFound =>
    have hmiss := (lookup_eq_notFound_iff_not_keyInTable t hwf k').mp hres
    apply lookup_missing_always_notFound
    intro ⟨v', hb'⟩
    exact hmiss ⟨v', (hasBinding_insert_other_iff t hwf k k' v v' hne).mp hb'⟩

/-! ## Part 7: Occupancy Counting & Dense Consecutive Integer Keys (CLAUDE_AUDIT S87) -/

/-- Count of `.occupied` slots in `[0, m)`. -/
def occupiedCountAux {V : Type} (slots : Nat → Slot V) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    occupiedCountAux slots m +
      match slots m with
      | .occupied _ _ => 1
      | _ => 0

/-- Total number of live `.occupied` entries in `t`. -/
def occupiedCount {V : Type} (t : ProbeTable V) : Nat :=
  occupiedCountAux t.slots t.cap

private theorem occupiedCountAux_empty {V : Type} :
    ∀ m, occupiedCountAux (fun _ => (Slot.empty : Slot V)) m = 0 := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => simp [occupiedCountAux, ih]

theorem occupiedCount_emptyTable {V : Type} (cap : Nat) (hpos : 0 < cap) (h : Int → Nat) :
    occupiedCount (emptyTable (V := V) cap hpos h) = 0 :=
  occupiedCountAux_empty cap

/-- Pigeonhole principle: if `occupiedCountAux slots m < m`, then some index `i < m`
    is either `.empty` or `.tombstone`. -/
private theorem exists_free_of_occupiedCountAux_lt {V : Type} (slots : Nat → Slot V) :
    ∀ m, occupiedCountAux slots m < m →
      ∃ i, i < m ∧ (slots i = .empty ∨ slots i = .tombstone) := by
  intro m
  induction m with
  | zero =>
    intro h; omega
  | succ m ih =>
    intro h
    unfold occupiedCountAux at h
    cases hslot : slots m with
    | empty =>
      exact ⟨m, by omega, Or.inl hslot⟩
    | tombstone =>
      exact ⟨m, by omega, Or.inr hslot⟩
    | occupied _ _ =>
      simp [hslot] at h
      obtain ⟨i, hi, hfree⟩ := ih h
      exact ⟨i, by omega, hfree⟩

/-- Whenever `occupiedCount t < t.cap`, `t` is guaranteed to have a free slot. -/
theorem hasFreeSlot_of_occupiedCount_lt {V : Type} (t : ProbeTable V)
    (hlt : occupiedCount t < t.cap) :
    hasFreeSlot t :=
  exists_free_of_occupiedCountAux_lt t.slots t.cap hlt

private theorem occupiedCountAux_update_le {V : Type} (slots : Nat → Slot V)
    (idx : Nat) (k : Int) (v : V) :
    ∀ m, occupiedCountAux (fun i => if i = idx then .occupied k v else slots i) m ≤
      occupiedCountAux slots m + 1 := by
  intro m
  induction m with
  | zero =>
    simp [occupiedCountAux]
  | succ m ih =>
    unfold occupiedCountAux
    by_cases hm : m = idx
    · subst hm
      have hsame : occupiedCountAux (fun i => if i = m then .occupied k v else slots i) m =
          occupiedCountAux slots m := by
        clear ih
        have aux : ∀ r, r ≤ m →
            occupiedCountAux (fun i => if i = m then .occupied k v else slots i) r =
            occupiedCountAux slots r := by
          intro r hr
          induction r with
          | zero => rfl
          | succ r ihr =>
            unfold occupiedCountAux
            have hne : r ≠ m := by omega
            simp [hne, ihr (by omega)]
        exact aux m (by omega)
      rw [hsame]
      cases slots m <;> simp
    · simp [hm]
      cases slots m <;> omega

/-- Inserting a single entry increases `occupiedCount` by at most 1. -/
theorem occupiedCount_insert_le {V : Type} (t : ProbeTable V) (k : Int) (v : V) :
    occupiedCount (insert t k v) ≤ occupiedCount t + 1 := by
  unfold insert occupiedCount
  cases probeInsertIdx t k 0 none t.cap with
  | none =>
    dsimp only
    omega
  | some idx =>
    dsimp only
    exact occupiedCountAux_update_le t.slots idx k v t.cap

/-- Populate a table with dense consecutive integer keys `base, base + 1, ..., base + n - 1`. -/
def insertConsecutive {V : Type} (t : ProbeTable V) (base : Int) (f : Int → V) :
    Nat → ProbeTable V
  | 0 => t
  | n + 1 =>
    let t' := insertConsecutive t base f n
    insert t' (base + (n : Int)) (f (base + (n : Int)))

theorem insertConsecutive_cap {V : Type} (t : ProbeTable V) (base : Int) (f : Int → V) (n : Nat) :
    (insertConsecutive t base f n).cap = t.cap := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold insertConsecutive
    dsimp only
    rw [insert_cap]
    exact ih

theorem insertConsecutive_preserves_WF {V : Type} (t : ProbeTable V) (hwf : WFTable t)
    (base : Int) (f : Int → V) (n : Nat) :
    WFTable (insertConsecutive t base f n) := by
  induction n with
  | zero => exact hwf
  | succ n ih =>
    exact insert_preserves_WFTable _ ih (base + (n : Int)) (f (base + (n : Int)))

theorem occupiedCount_insertConsecutive_le {V : Type} (t : ProbeTable V)
    (base : Int) (f : Int → V) (n : Nat) :
    occupiedCount (insertConsecutive t base f n) ≤ occupiedCount t + n := by
  induction n with
  | zero => simp [insertConsecutive]
  | succ n ih =>
    unfold insertConsecutive
    dsimp only
    have hstep := occupiedCount_insert_le (insertConsecutive t base f n)
      (base + (n : Int)) (f (base + (n : Int)))
    omega

/-- Dense consecutive-key map built from `emptyTable` with keys `[base, base + n)`. -/
def denseConsecutiveMap {V : Type} (cap : Nat) (hpos : 0 < cap) (h : Int → Nat)
    (base : Int) (f : Int → V) (n : Nat) : ProbeTable V :=
  insertConsecutive (emptyTable cap hpos h) base f n

theorem denseConsecutiveMap_WF {V : Type} (cap : Nat) (hpos : 0 < cap) (h : Int → Nat)
    (base : Int) (f : Int → V) (n : Nat) :
    WFTable (denseConsecutiveMap cap hpos h base f n) :=
  insertConsecutive_preserves_WF _ (emptyTable_WF cap hpos h) base f n

/-- Dense Consecutive-Key Completeness:
    When `n ≤ cap`, every integer key `k ∈ [base, base + n)` resolves to `.found (f k)`. -/
theorem dense_consecutive_in_range_found {V : Type} (cap : Nat) (hpos : 0 < cap) (h : Int → Nat)
    (base : Int) (f : Int → V) (n : Nat) (hn : n ≤ cap)
    (k : Int) (hlo : base ≤ k) (hhi : k < base + (n : Int)) :
    lookup (denseConsecutiveMap cap hpos h base f n) k = .found (f k) := by
  unfold denseConsecutiveMap
  induction n with
  | zero => omega
  | succ n ih =>
    unfold insertConsecutive
    dsimp only
    have hwf_n := insertConsecutive_preserves_WF (emptyTable (V := V) cap hpos h)
      (emptyTable_WF cap hpos h) base f n
    by_cases hlast : k = base + (n : Int)
    · subst hlast
      have hocc_le := occupiedCount_insertConsecutive_le (emptyTable (V := V) cap hpos h) base f n
      rw [occupiedCount_emptyTable] at hocc_le
      have hcap_eq := insertConsecutive_cap (emptyTable (V := V) cap hpos h) base f n
      have hcap_empty : (emptyTable (V := V) cap hpos h).cap = cap := rfl
      have hlt_cap : occupiedCount (insertConsecutive (emptyTable (V := V) cap hpos h) base f n) <
          (insertConsecutive (emptyTable (V := V) cap hpos h) base f n).cap := by
        rw [hcap_eq, hcap_empty]
        omega
      exact lookup_insert_self _ hwf_n _ _ (Or.inl (hasFreeSlot_of_occupiedCount_lt _ hlt_cap))
    · have hne : k ≠ base + (n : Int) := hlast
      rw [lookup_insert_other _ hwf_n (base + (n : Int)) k _ hne]
      exact ih (by omega) (by omega)

/-- Dense Consecutive-Key Missing-Key S87 Soundness:
    For ANY integer key `k` outside `[base, base + n)` (including immediate boundary
    neighbors `base - 1` and `base + n`), `lookup` ALWAYS returns `#notFound` and
    never aliases a neighbor key. -/
theorem dense_consecutive_out_of_range_notFound {V : Type} (cap : Nat) (hpos : 0 < cap)
    (h : Int → Nat) (base : Int) (f : Int → V) (n : Nat)
    (k : Int) (hout : k < base ∨ base + (n : Int) ≤ k) :
    lookup (denseConsecutiveMap cap hpos h base f n) k = .notFound := by
  unfold denseConsecutiveMap
  induction n with
  | zero =>
    apply lookup_missing_always_notFound
    exact emptyTable_not_keyInTable cap hpos h k
  | succ n ih =>
    unfold insertConsecutive
    dsimp only
    have hwf_n := insertConsecutive_preserves_WF (emptyTable (V := V) cap hpos h)
      (emptyTable_WF cap hpos h) base f n
    have hne : k ≠ base + (n : Int) := by omega
    rw [lookup_insert_other _ hwf_n (base + (n : Int)) k _ hne]
    exact ih (by omega)

/-- Immediate boundary neighbor safety: `base - 1` and `base + n` ALWAYS return `#notFound`. -/
theorem dense_consecutive_boundary_neighbors_notFound {V : Type} (cap : Nat) (hpos : 0 < cap)
    (h : Int → Nat) (base : Int) (f : Int → V) (n : Nat) :
    lookup (denseConsecutiveMap cap hpos h base f n) (base - 1) = .notFound ∧
    lookup (denseConsecutiveMap cap hpos h base f n) (base + (n : Int)) = .notFound :=
  ⟨dense_consecutive_out_of_range_notFound cap hpos h base f n (base - 1) (Or.inl (by omega)),
   dense_consecutive_out_of_range_notFound cap hpos h base f n (base + (n : Int)) (Or.inr (by omega))⟩

/-- Interior Tombstone Deletion over Dense Consecutive Keys:
    Deleting an interior key `d ∈ [base, base + n)` makes `lookup` of `d` return `#notFound`,
    while EVERY surviving key `k ∈ [base, base + n) \ {d}` (including immediate neighbors
    `d - 1` and `d + 1`) still returns `.found (f k)`, and every out-of-range key still
    returns `#notFound`. -/
theorem dense_consecutive_after_tombstone_delete {V : Type} (cap : Nat) (hpos : 0 < cap)
    (h : Int → Nat) (base : Int) (f : Int → V) (n : Nat) (hn : n ≤ cap) (d : Int) :
    let m := delete (denseConsecutiveMap cap hpos h base f n) d
    WFTable m ∧
    lookup m d = .notFound ∧
    (∀ k, base ≤ k → k < base + (n : Int) → k ≠ d → lookup m k = .found (f k)) ∧
    (∀ k, k < base ∨ base + (n : Int) ≤ k → lookup m k = .notFound) := by
  have hwf := denseConsecutiveMap_WF (V := V) cap hpos h base f n
  refine ⟨delete_preserves_WFTable _ hwf d, lookup_delete_self _ hwf d, ?_, ?_⟩
  · intro k hlo hhi hne
    rw [lookup_delete_other _ hwf d k hne]
    exact dense_consecutive_in_range_found cap hpos h base f n hn k hlo hhi
  · intro k hout
    by_cases hkd : k = d
    · subst hkd
      exact lookup_delete_self _ hwf k
    · rw [lookup_delete_other _ hwf d k hkd]
      exact dense_consecutive_out_of_range_notFound cap hpos h base f n k hout

/-- Re-inserting a tombstone-deleted key restores its lookup value while preserving all
    other consecutive keys and keeping missing keys `#notFound`. -/
theorem dense_consecutive_delete_then_reinsert {V : Type} (cap : Nat) (hpos : 0 < cap)
    (h : Int → Nat) (base : Int) (f : Int → V) (n : Nat) (hn : n ≤ cap)
    (d : Int) (hd_lo : base ≤ d) (hd_hi : d < base + (n : Int)) (vNew : V) :
    let m0 := denseConsecutiveMap cap hpos h base f n
    let m1 := delete m0 d
    let m2 := insert m1 d vNew
    WFTable m2 ∧
    lookup m2 d = .found vNew ∧
    (∀ k, base ≤ k → k < base + (n : Int) → k ≠ d → lookup m2 k = .found (f k)) ∧
    (∀ k, k < base ∨ base + (n : Int) ≤ k → lookup m2 k = .notFound) := by
  have hwf0 := denseConsecutiveMap_WF (V := V) cap hpos h base f n
  have hwf1 := delete_preserves_WFTable _ hwf0 d
  have hwf2 := insert_preserves_WFTable _ hwf1 d vNew
  have hd_found := dense_consecutive_in_range_found cap hpos h base f n hn d hd_lo hd_hi
  have hd_in : keyInTable (denseConsecutiveMap cap hpos h base f n) d :=
    ⟨f d, lookup_found_implies_hasBinding _ d (f d) hd_found⟩
  have hfree1 : hasFreeSlot (delete (denseConsecutiveMap cap hpos h base f n) d) :=
    hasFreeSlot_delete_of_keyInTable _ hwf0 d hd_in
  refine ⟨hwf2, lookup_insert_self _ hwf1 d vNew (Or.inl hfree1), ?_, ?_⟩
  · intro k hlo hhi hne
    rw [lookup_insert_other _ hwf1 d k vNew hne, lookup_delete_other _ hwf0 d k hne]
    exact dense_consecutive_in_range_found cap hpos h base f n hn k hlo hhi
  · intro k hout
    have hne : k ≠ d := by omega
    rw [lookup_insert_other _ hwf1 d k vNew hne, lookup_delete_other _ hwf0 d k hne]
    exact dense_consecutive_out_of_range_notFound cap hpos h base f n k hout

/-! ## Part 8: Concrete Hash Instantiations & Negative Controls (Counterexamples) -/

/-- Worst-case maximally colliding hash: all consecutive keys map to bucket 0. -/
def constHash (_ : Int) : Nat := 0

/-- Direct consecutive integer hash: `k.natAbs`. -/
def directIntHash (k : Int) : Nat := k.natAbs

/-- Worst-case collision cluster theorem: even when ALL keys `0 .. n - 1` collide at bucket 0
    and an interior key `d` is tombstoned, missing keys (`-1`, `d`, `n`) return `#notFound`
    and all surviving keys remain intact. -/
theorem max_collision_consecutive_cluster_sound {V : Type} (cap : Nat) (hpos : 0 < cap)
    (f : Int → V) (n : Nat) (hn : n ≤ cap) (d : Int) :
    let m := delete (denseConsecutiveMap cap hpos constHash 0 f n) d
    lookup m (-1) = .notFound ∧
    lookup m d = .notFound ∧
    lookup m (n : Int) = .notFound ∧
    (∀ k, 0 ≤ k → k < (n : Int) → k ≠ d → lookup m k = .found (f k)) := by
  have h := dense_consecutive_after_tombstone_delete cap hpos constHash 0 f n hn d
  exact ⟨h.2.2.2 (-1) (Or.inl (by omega)), h.2.1, h.2.2.2 (n : Int) (Or.inr (by omega)),
    fun k hlo hhi hne => h.2.2.1 k hlo (by omega) hne⟩

/-- Buggy deletion that writes `.empty` instead of `.tombstone`. -/
def buggyEmptyDelete {V : Type} (t : ProbeTable V) (k : Int) : ProbeTable V :=
  match probeDeleteIdx t k 0 t.cap with
  | none => t
  | some idx =>
    { t with slots := fun i => if i = idx then .empty else t.slots i }

/-- CE1 (Naive Empty-Slot Deletion Breaks Probe Chains):
    With two colliding consecutive keys `0` and `1` under `constHash`, deleting `0`
    by writing `.empty` severs the probe chain for `1`, falsely returning `#notFound`
    for the still-present key `1`! -/
theorem ce1_empty_delete_severs_probe_chain :
    let t0 : ProbeTable Nat := emptyTable 4 (by omega) constHash
    let t1 := insert (insert t0 0 100) 1 200
    let tBad := buggyEmptyDelete t1 0
    hasBinding tBad 1 200 ∧ lookup tBad 1 = .notFound := by
  constructor
  · exact ⟨1, by decide, by decide⟩
  · decide

/-- Buggy dense-array lookup that clamps out-of-range keys to `[0, n - 1]`. -/
def buggyClampedDenseLookup (arr : Nat → Nat) (n : Nat) (k : Int) : LookupResult Nat :=
  if n = 0 then .notFound
  else if k < 0 then .found (arr 0)
  else if (n : Int) ≤ k then .found (arr (n - 1))
  else .found (arr k.natAbs)

/-- CE2 (Boundary-Clamped Lookup Aliases Neighbors):
    Clamping missing key `3` on dense range `[0, 3)` falsely returns neighbor `2`'s value
    instead of `#notFound`, violating S87. -/
theorem ce2_clamped_lookup_aliases_neighbor :
    buggyClampedDenseLookup (fun i => i * 10 + 1) 3 3 = .found 21 ∧
    buggyClampedDenseLookup (fun i => i * 10 + 1) 3 (-1) = .found 1 := by
  constructor <;> rfl

/-- Buggy modular wrap-around lookup that omits key equality verification. -/
def buggyUncheckedModLookup (arr : Nat → Nat) (n : Nat) (k : Int) : LookupResult Nat :=
  if n = 0 then .notFound
  else .found (arr (k.natAbs % n))

/-- CE3 (Unchecked Modular Wrap-Around Aliases Entry):
    Indexing `arr[k % n]` without checking stored key equality aliases missing key `4`
    to present key `0` on dense range `[0, 4)`, violating S87. -/
theorem ce3_unchecked_mod_aliases_entry :
    buggyUncheckedModLookup (fun i => i + 42) 4 4 = .found 42 := rfl

/-! ## Part 9: Master W105 Map Probing & Consecutive Keys Soundness Theorem -/

/-- Master W105 Soundness Theorem (CLAUDE_AUDIT S87):
    Combines bounds safety, unconditional missing-key `#notFound` guarantee,
    exact `WFTable` biconditional completeness, tombstone deletion & insertion
    preservation, and dense consecutive-key cluster safety under arbitrary hashes. -/
theorem master_w105_map_probing_consecutive_keys_sound
    {V : Type} (cap : Nat) (hpos : 0 < cap) (h : Int → Nat)
    (base : Int) (f : Int → V) (n : Nat) (hn : n ≤ cap) (d : Int) :
    let m := denseConsecutiveMap cap hpos h base f n
    let mDel := delete m d
    -- 1. Every probe step is strictly in-bounds (zero OOB crashes)
    (∀ k step, probeIdx cap h k step < cap) ∧
    -- 2. Both the dense consecutive map and its tombstone-deleted version are well-formed
    WFTable m ∧ WFTable mDel ∧
    -- 3. Exact `#notFound` biconditional on both tables
    (∀ k, lookup m k = .notFound ↔ ¬ keyInTable m k) ∧
    (∀ k, lookup mDel k = .notFound ↔ ¬ keyInTable mDel k) ∧
    -- 4. Deleted key returns `#notFound`
    lookup mDel d = .notFound ∧
    -- 5. All surviving consecutive keys in `[base, base + n) \ {d}` return exact values
    (∀ k, base ≤ k → k < base + (n : Int) → k ≠ d → lookup mDel k = .found (f k)) ∧
    -- 6. All out-of-range keys (including `base - 1` and `base + n`) return `#notFound`
    (∀ k, k < base ∨ base + (n : Int) ≤ k → lookup mDel k = .notFound) := by
  have hwf := denseConsecutiveMap_WF (V := V) cap hpos h base f n
  have hdel := dense_consecutive_after_tombstone_delete cap hpos h base f n hn d
  refine ⟨fun k step => probeIdx_lt_cap hpos h k step,
    hwf, hdel.1,
    fun k => lookup_eq_notFound_iff_not_keyInTable _ hwf k,
    fun k => lookup_eq_notFound_iff_not_keyInTable _ hdel.1 k,
    hdel.2.1, hdel.2.2.1, hdel.2.2.2⟩

end ZedVerify.W105MapProbingConsecutiveKeysSound
