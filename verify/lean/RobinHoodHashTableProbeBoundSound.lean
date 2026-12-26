/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Robin Hood Open-Addressing Hash Map: Lookup/Insert/Delete Invariants,
  Probe-Sequence-Length Bounds & Backward-Shift Deletion Soundness
  Repository: ZedPL/zedc
  Module: verify/lean/RobinHoodHashTableProbeBoundSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`)
  formal verification covering:
    Part 1 — Circular Slot Arithmetic & Probe-Sequence-Length (PSL) Geometry
    Part 2 — Robin Hood Hash Table State, Local Adjacent-PSL Invariant (`AdjPslBound`)
             & Derived Global Contiguity + Robin Hood Ordering Invariants
    Part 3 — Early-Exit Robin Hood Lookup Soundness & Uniform Probe-Count Bound
    Part 4 — Robin Hood Swap-Insert Algorithm, Loop Invariant & Functional Soundness
    Part 5 — Tombstone-Free Backward-Shift Deletion, Invariant Preservation,
             Functional Soundness & PSL Non-Increase
    Part 6 — Constructive Negative-Control Counterexamples (4 guards proven necessary)
    Part 7 — Executable Kernel-Checked Witnesses & Master Soundness Theorem

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/RobinHoodHashTableProbeBoundSound.lean
-/

namespace ZedVerify.RobinHoodHashTableProbeBoundSound

-- ============================================================================
-- Part 1: Circular Slot Arithmetic & Probe-Sequence-Length (PSL) Geometry
-- ============================================================================

abbrev Key := Nat
abbrev Val := Nat
abbrev HashFn := Key → Nat

/-- A key-value entry stored in an open-addressing hash table slot. -/
structure Entry where
  key : Key
  val : Val
  deriving DecidableEq, Repr

/-- Home bucket index for key `k` in a table of capacity `cap`. -/
def home (h : HashFn) (cap : Nat) (k : Key) : Nat :=
  h k % cap

/-- Slot reached by probing `step` positions forward from `base` modulo `cap`. -/
def slotAt (cap base step : Nat) : Nat :=
  (base + step) % cap

/-- Probe-Sequence Length (PSL / displacement) of slot `idx` from `homeIdx`. -/
def psl (cap homeIdx idx : Nat) : Nat :=
  (idx + cap - homeIdx) % cap

/-- Immediate successor slot modulo `cap`. -/
def nextSlot (cap idx : Nat) : Nat :=
  (idx + 1) % cap

/-- Immediate predecessor slot modulo `cap`. -/
def prevSlot (cap idx : Nat) : Nat :=
  (idx + cap - 1) % cap

theorem home_lt (h : HashFn) (cap : Nat) (k : Key) (hcap : 0 < cap) :
    home h cap k < cap :=
  Nat.mod_lt _ hcap

theorem slotAt_lt (cap base step : Nat) (hcap : 0 < cap) :
    slotAt cap base step < cap :=
  Nat.mod_lt _ hcap

theorem psl_lt (cap homeIdx idx : Nat) (hcap : 0 < cap) :
    psl cap homeIdx idx < cap :=
  Nat.mod_lt _ hcap

theorem nextSlot_lt (cap idx : Nat) (hcap : 0 < cap) :
    nextSlot cap idx < cap :=
  Nat.mod_lt _ hcap

theorem prevSlot_lt (cap idx : Nat) (hcap : 0 < cap) :
    prevSlot cap idx < cap :=
  Nat.mod_lt _ hcap

theorem slotAt_zero (cap base : Nat) (hb : base < cap) :
    slotAt cap base 0 = base := by
  unfold slotAt
  simp [Nat.mod_eq_of_lt hb]

theorem slotAt_add (cap base a b : Nat) :
    slotAt cap (slotAt cap base a) b = slotAt cap base (a + b) := by
  unfold slotAt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

theorem nextSlot_eq_slotAt_one (cap idx : Nat) :
    nextSlot cap idx = slotAt cap idx 1 := rfl

theorem slotAt_succ (cap base step : Nat) :
    slotAt cap base (step + 1) = nextSlot cap (slotAt cap base step) := by
  rw [nextSlot_eq_slotAt_one, slotAt_add]

theorem prevSlot_nextSlot (cap idx : Nat) (hidx : idx < cap) :
    prevSlot cap (nextSlot cap idx) = idx := by
  unfold prevSlot nextSlot
  by_cases h : idx + 1 < cap
  · rw [Nat.mod_eq_of_lt h]
    have h1 : idx + 1 + cap - 1 = idx + cap := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
  · have heq : idx + 1 = cap := by omega
    rw [heq, Nat.mod_self]
    have h1 : 0 + cap - 1 = idx := by omega
    rw [h1, Nat.mod_eq_of_lt hidx]

theorem nextSlot_prevSlot (cap idx : Nat) (hidx : idx < cap) :
    nextSlot cap (prevSlot cap idx) = idx := by
  unfold nextSlot prevSlot
  by_cases h : idx = 0
  · subst h
    have h1 : 0 + cap - 1 = cap - 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega : cap - 1 < cap)]
    have h2 : cap - 1 + 1 = cap := by omega
    rw [h2, Nat.mod_self]
  · have h1 : idx + cap - 1 = (idx - 1) + cap := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : idx - 1 < cap)]
    have h2 : idx - 1 + 1 = idx := by omega
    rw [h2, Nat.mod_eq_of_lt hidx]

theorem prevSlot_slotAt_succ (cap base step : Nat) (hcap : 0 < cap) :
    prevSlot cap (slotAt cap base (step + 1)) = slotAt cap base step := by
  rw [slotAt_succ, prevSlot_nextSlot cap _ (slotAt_lt cap base step hcap)]

theorem psl_self (cap homeIdx : Nat) (hh : homeIdx < cap) :
    psl cap homeIdx homeIdx = 0 := by
  unfold psl
  have h1 : homeIdx + cap - homeIdx = cap := by omega
  rw [h1, Nat.mod_self]

theorem psl_no_wrap (cap homeIdx idx : Nat) (hle : homeIdx ≤ idx) (hidx : idx < cap) :
    psl cap homeIdx idx = idx - homeIdx := by
  unfold psl
  have h1 : idx + cap - homeIdx = (idx - homeIdx) + cap := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem psl_wrap (cap homeIdx idx : Nat) (hlt : idx < homeIdx) (hh : homeIdx < cap) :
    psl cap homeIdx idx = idx + cap - homeIdx := by
  unfold psl
  exact Nat.mod_eq_of_lt (by omega)

theorem psl_eq_zero_iff (cap homeIdx idx : Nat) (hh : homeIdx < cap) (hidx : idx < cap) :
    psl cap homeIdx idx = 0 ↔ idx = homeIdx := by
  constructor
  · intro hp
    by_cases hle : homeIdx ≤ idx
    · rw [psl_no_wrap cap homeIdx idx hle hidx] at hp; omega
    · rw [psl_wrap cap homeIdx idx (by omega) hh] at hp; omega
  · intro heq; subst heq; exact psl_self cap idx hidx

theorem psl_slotAt (cap homeIdx step : Nat) (hh : homeIdx < cap) (hs : step < cap) :
    psl cap homeIdx (slotAt cap homeIdx step) = step := by
  unfold slotAt
  by_cases h : homeIdx + step < cap
  · rw [Nat.mod_eq_of_lt h, psl_no_wrap cap homeIdx (homeIdx + step) (by omega) h]
    omega
  · have hlt : homeIdx + step - cap < homeIdx := by omega
    have hmod : (homeIdx + step) % cap = homeIdx + step - cap := by
      have h1 : homeIdx + step = (homeIdx + step - cap) + cap := by omega
      conv => lhs; rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, psl_wrap cap homeIdx (homeIdx + step - cap) hlt hh]
    omega

theorem slotAt_psl (cap homeIdx idx : Nat) (hh : homeIdx < cap) (hidx : idx < cap) :
    slotAt cap homeIdx (psl cap homeIdx idx) = idx := by
  unfold slotAt
  by_cases hle : homeIdx ≤ idx
  · rw [psl_no_wrap cap homeIdx idx hle hidx]
    have h1 : homeIdx + (idx - homeIdx) = idx := by omega
    rw [h1, Nat.mod_eq_of_lt hidx]
  · rw [psl_wrap cap homeIdx idx (by omega) hh]
    have h1 : homeIdx + (idx + cap - homeIdx) = idx + cap := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hidx]

theorem slotAt_inj (cap base a b : Nat) (hb : base < cap) (ha : a < cap) (hb' : b < cap)
    (heq : slotAt cap base a = slotAt cap base b) : a = b := by
  have h1 := psl_slotAt cap base a hb ha
  have h2 := psl_slotAt cap base b hb hb'
  rw [heq] at h1
  omega

theorem psl_nextSlot (cap homeIdx idx : Nat) (hh : homeIdx < cap) (hidx : idx < cap)
    (hstep : psl cap homeIdx idx + 1 < cap) :
    psl cap homeIdx (nextSlot cap idx) = psl cap homeIdx idx + 1 := by
  have h1 : idx = slotAt cap homeIdx (psl cap homeIdx idx) :=
    (slotAt_psl cap homeIdx idx hh hidx).symm
  conv => lhs; rw [h1, ← slotAt_succ]
  exact psl_slotAt cap homeIdx (psl cap homeIdx idx + 1) hh hstep

theorem psl_prevSlot (cap homeIdx idx : Nat) (hh : homeIdx < cap) (hidx : idx < cap)
    (hpos : 0 < psl cap homeIdx idx) :
    psl cap homeIdx (prevSlot cap idx) = psl cap homeIdx idx - 1 := by
  have hcap : 0 < cap := by omega
  have hlt : psl cap homeIdx idx < cap := psl_lt cap homeIdx idx hcap
  have h1 : idx = slotAt cap homeIdx ((psl cap homeIdx idx - 1) + 1) := by
    have hsub : (psl cap homeIdx idx - 1) + 1 = psl cap homeIdx idx := by omega
    rw [hsub]
    exact (slotAt_psl cap homeIdx idx hh hidx).symm
  conv => lhs; rw [h1, prevSlot_slotAt_succ cap homeIdx (psl cap homeIdx idx - 1) hcap]
  exact psl_slotAt cap homeIdx (psl cap homeIdx idx - 1) hh (by omega)

theorem psl_from_nextSlot (cap idx target : Nat) (hidx : idx < cap) (ht : target < cap)
    (hne : target ≠ idx) :
    psl cap (nextSlot cap idx) target = psl cap idx target - 1 := by
  have hcap : 0 < cap := by omega
  have hpos : 0 < psl cap idx target := by
    by_cases h0 : psl cap idx target = 0
    · exact absurd ((psl_eq_zero_iff cap idx target hidx ht).mp h0) hne
    · omega
  have hlt : psl cap idx target < cap := psl_lt cap idx target hcap
  have h1 : target = slotAt cap idx (1 + (psl cap idx target - 1)) := by
    have heq : 1 + (psl cap idx target - 1) = psl cap idx target := by omega
    rw [heq]
    exact (slotAt_psl cap idx target hidx ht).symm
  have h2 : target = slotAt cap (nextSlot cap idx) (psl cap idx target - 1) := by
    rw [nextSlot_eq_slotAt_one, slotAt_add]
    exact h1
  conv => lhs; rw [h2]
  exact psl_slotAt cap (nextSlot cap idx) (psl cap idx target - 1)
    (nextSlot_lt cap idx hcap) (by omega)

theorem nextSlot_inj (cap i j : Nat) (hi : i < cap) (hj : j < cap)
    (heq : nextSlot cap i = nextSlot cap j) : i = j := by
  have h1 := prevSlot_nextSlot cap i hi
  have h2 := prevSlot_nextSlot cap j hj
  rw [heq] at h1
  omega

theorem prevSlot_inj (cap i j : Nat) (hi : i < cap) (hj : j < cap)
    (heq : prevSlot cap i = prevSlot cap j) : i = j := by
  have h1 := nextSlot_prevSlot cap i hi
  have h2 := nextSlot_prevSlot cap j hj
  rw [heq] at h1
  omega

theorem nextSlot_ne_self (cap idx : Nat) (hcap : 1 < cap) (hidx : idx < cap) :
    nextSlot cap idx ≠ idx := by
  unfold nextSlot
  by_cases h : idx + 1 < cap
  · rw [Nat.mod_eq_of_lt h]; omega
  · have heq : idx + 1 = cap := by omega
    rw [heq, Nat.mod_self]; omega

theorem prevSlot_ne_self (cap idx : Nat) (hcap : 1 < cap) (hidx : idx < cap) :
    prevSlot cap idx ≠ idx := by
  intro heq
  have h1 := nextSlot_prevSlot cap idx hidx
  rw [heq] at h1
  exact nextSlot_ne_self cap idx hcap hidx h1

theorem prevSlot_ne_nextSlot (cap idx : Nat) (hcap : 2 < cap) (hidx : idx < cap) :
    prevSlot cap idx ≠ nextSlot cap idx := by
  intro heq
  have h1 : slotAt cap (prevSlot cap idx) 2 = nextSlot cap idx := by
    rw [show (2 : Nat) = 1 + 1 from rfl, ← slotAt_add, ← nextSlot_eq_slotAt_one,
        ← nextSlot_eq_slotAt_one, nextSlot_prevSlot cap idx hidx]
  have h2 : slotAt cap (prevSlot cap idx) 0 = prevSlot cap idx :=
    slotAt_zero cap _ (prevSlot_lt cap idx (by omega))
  have h3 : slotAt cap (prevSlot cap idx) 0 = slotAt cap (prevSlot cap idx) 2 := by
    rw [h2, h1, heq]
  have h02 : (0 : Nat) = 2 :=
    slotAt_inj cap (prevSlot cap idx) 0 2 (prevSlot_lt cap idx (by omega)) (by omega) hcap h3
  omega

-- ============================================================================
-- Part 2: Robin Hood Hash Table State, Local & Global Invariants
-- ============================================================================

/-- Open-addressing hash table of capacity `cap` with slot function `slots`. -/
structure RHTable where
  cap   : Nat
  slots : Nat → Option Entry

/-- Empty hash table of capacity `cap`. -/
def RHTable.empty (cap : Nat) : RHTable :=
  { cap := cap, slots := fun _ => none }

/-- Update a single slot `idx` in `t`. -/
def RHTable.setSlot (t : RHTable) (idx : Nat) (v : Option Entry) : RHTable :=
  { t with slots := fun j => if j = idx then v else t.slots j }

@[simp]
theorem RHTable.setSlot_cap (t : RHTable) (idx : Nat) (v : Option Entry) :
    (t.setSlot idx v).cap = t.cap := rfl

@[simp]
theorem RHTable.setSlot_eq (t : RHTable) (idx : Nat) (v : Option Entry) :
    (t.setSlot idx v).slots idx = v := by
  simp [RHTable.setSlot]

theorem RHTable.setSlot_ne (t : RHTable) (idx j : Nat) (v : Option Entry) (hne : j ≠ idx) :
    (t.setSlot idx v).slots j = t.slots j := by
  simp [RHTable.setSlot, hne]

/-- Entry-level PSL of `e` stored at slot `idx`. -/
def entryPsl (h : HashFn) (cap : Nat) (e : Entry) (idx : Nat) : Nat :=
  psl cap (home h cap e.key) idx

/-- Predicate: key `k` is stored with value `v` in some valid slot of `t`. -/
def Contains (t : RHTable) (k : Key) (v : Val) : Prop :=
  ∃ i < t.cap, t.slots i = some ⟨k, v⟩

/-- Predicate: key `k` is present in some valid slot of `t`. -/
def KeyPresent (t : RHTable) (k : Key) : Prop :=
  ∃ i < t.cap, ∃ e, t.slots i = some e ∧ e.key = k

/-- Predicate: key `k` is absent from all valid slots of `t`. -/
def KeyAbsent (t : RHTable) (k : Key) : Prop :=
  ∀ i < t.cap, ∀ e, t.slots i = some e → e.key ≠ k

/-- Predicate: the table has at least one empty slot (load factor < 1). -/
def HasEmpty (t : RHTable) : Prop :=
  ∃ i < t.cap, t.slots i = none

/-- Key uniqueness across all valid slots. -/
def NoDupKeys (t : RHTable) : Prop :=
  ∀ i < t.cap, ∀ j < t.cap, ∀ e1 e2,
    t.slots i = some e1 → t.slots j = some e2 → e1.key = e2.key → i = j

/-- Local adjacent-slot Robin Hood invariant at a single slot `i`:
    if slot `i` holds an entry `e` displaced from its home (`psl > 0`),
    then `prevSlot i` must be occupied by some `ePrev` whose PSL is at least `psl(e, i) - 1`. -/
def AdjPslAt (h : HashFn) (t : RHTable) (i : Nat) : Prop :=
  ∀ e, t.slots i = some e →
    0 < entryPsl h t.cap e i →
    ∃ ePrev, t.slots (prevSlot t.cap i) = some ePrev ∧
      entryPsl h t.cap e i ≤ entryPsl h t.cap ePrev (prevSlot t.cap i) + 1

/-- Global adjacent-slot Robin Hood invariant across all slots. -/
def AdjPslBound (h : HashFn) (t : RHTable) : Prop :=
  ∀ i < t.cap, AdjPslAt h t i

/-- Full Robin Hood hash table invariant. -/
structure RHInv (h : HashFn) (t : RHTable) : Prop where
  capPos  : 0 < t.cap
  noDup   : NoDupKeys t
  adjPsl  : AdjPslBound h t

/-- Empty table with `0 < cap` satisfies `RHInv`. -/
theorem empty_rhInv (h : HashFn) (cap : Nat) (hcap : 0 < cap) :
    RHInv h (RHTable.empty cap) where
  capPos := hcap
  noDup := by
    intro i _ j _ e1 _ h1
    simp [RHTable.empty] at h1
  adjPsl := by
    intro i _ e h1
    simp [RHTable.empty] at h1

theorem empty_hasEmpty (cap : Nat) (hcap : 0 < cap) :
    HasEmpty (RHTable.empty cap) :=
  ⟨0, hcap, rfl⟩

/-- Key structural theorem: `AdjPslBound` implies that along the entire probe chain
    from `home(e.key)` to `i`, every intermediate slot at step `s ≤ psl(e, i)` is occupied
    by an entry `e'` whose PSL is at least `s`. -/
theorem adjPslBound_chain_backward (h : HashFn) (t : RHTable)
    (hcap : 0 < t.cap) (hadj : AdjPslBound h t)
    (i : Nat) (hi : i < t.cap) (e : Entry) (hslot : t.slots i = some e) :
    ∀ k ≤ entryPsl h t.cap e i,
      ∃ e', t.slots (slotAt t.cap (home h t.cap e.key) (entryPsl h t.cap e i - k)) = some e' ∧
        entryPsl h t.cap e i - k ≤
          entryPsl h t.cap e' (slotAt t.cap (home h t.cap e.key) (entryPsl h t.cap e i - k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    have hhh : home h t.cap e.key < t.cap := home_lt h t.cap e.key hcap
    have hpos : slotAt t.cap (home h t.cap e.key) (entryPsl h t.cap e i - 0) = i := by
      simp only [Nat.sub_zero]
      exact slotAt_psl t.cap (home h t.cap e.key) i hhh hi
    rw [hpos]
    exact ⟨e, hslot, Nat.le_refl _⟩
  | succ k ih =>
    intro hle
    rcases ih (by omega) with ⟨eCur, hCurSlot, hCurPsl⟩
    have hj_lt : slotAt t.cap (home h t.cap e.key) (entryPsl h t.cap e i - k) < t.cap :=
      slotAt_lt t.cap (home h t.cap e.key) _ hcap
    have heCur_pos : 0 < entryPsl h t.cap eCur
        (slotAt t.cap (home h t.cap e.key) (entryPsl h t.cap e i - k)) := by omega
    rcases hadj _ hj_lt eCur hCurSlot heCur_pos with ⟨ePrev, hPrevSlot, hPrevPsl⟩
    have hsub : entryPsl h t.cap e i - (k + 1) + 1 = entryPsl h t.cap e i - k := by omega
    have hprev_eq : prevSlot t.cap (slotAt t.cap (home h t.cap e.key) (entryPsl h t.cap e i - k)) =
        slotAt t.cap (home h t.cap e.key) (entryPsl h t.cap e i - (k + 1)) := by
      rw [← hsub, prevSlot_slotAt_succ t.cap (home h t.cap e.key) _ hcap]
    rw [hprev_eq] at hPrevSlot hPrevPsl
    exact ⟨ePrev, hPrevSlot, by omega⟩

/-- Corollary 1 (Robin Hood Ordering & Contiguity):
    For any entry `e` at slot `i` and any step `s ≤ entryPsl h t.cap e i`,
    the slot `slotAt t.cap (home h t.cap e.key) s` is occupied by an entry `e'`
    with `entryPsl h t.cap e' slot ≥ s`. -/
theorem rhInv_probe_chain_invariant (h : HashFn) (t : RHTable) (hinv : RHInv h t)
    (i : Nat) (hi : i < t.cap) (e : Entry) (hslot : t.slots i = some e)
    (s : Nat) (hs : s ≤ entryPsl h t.cap e i) :
    ∃ e', t.slots (slotAt t.cap (home h t.cap e.key) s) = some e' ∧
      s ≤ entryPsl h t.cap e' (slotAt t.cap (home h t.cap e.key) s) := by
  have hback := adjPslBound_chain_backward h t hinv.capPos hinv.adjPsl i hi e hslot
    (entryPsl h t.cap e i - s) (by omega)
  have heq : entryPsl h t.cap e i - (entryPsl h t.cap e i - s) = s := by omega
  rw [heq] at hback
  exact hback

/-- Corollary 2 (No Empty Slot in Probe Chain):
    No entry ever has an empty slot strictly between its home bucket and its actual slot. -/
theorem rhInv_no_empty_in_chain (h : HashFn) (t : RHTable) (hinv : RHInv h t)
    (i : Nat) (hi : i < t.cap) (e : Entry) (hslot : t.slots i = some e)
    (s : Nat) (hs : s ≤ entryPsl h t.cap e i) :
    t.slots (slotAt t.cap (home h t.cap e.key) s) ≠ none := by
  rcases rhInv_probe_chain_invariant h t hinv i hi e hslot s hs with ⟨e', h', _⟩
  rw [h']
  intro hnone
  cases hnone

/-- Corollary 3 (Strict PSL Capacity Bound under Load Factor < 1):
    If `RHInv h t` and `HasEmpty t`, then every occupied entry has `entryPsl + 1 < t.cap`. -/
theorem rhInv_hasEmpty_psl_succ_lt (h : HashFn) (t : RHTable) (hinv : RHInv h t)
    (hemp : HasEmpty t) (i : Nat) (hi : i < t.cap) (e : Entry) (hslot : t.slots i = some e) :
    entryPsl h t.cap e i + 1 < t.cap := by
  have hlt : entryPsl h t.cap e i < t.cap := psl_lt t.cap _ _ hinv.capPos
  rcases hemp with ⟨emp, hemp_lt, hemp_none⟩
  by_cases hfull : entryPsl h t.cap e i + 1 < t.cap
  · exact hfull
  · exfalso
    have heq : entryPsl h t.cap e i = t.cap - 1 := by omega
    have hhh : home h t.cap e.key < t.cap := home_lt h t.cap e.key hinv.capPos
    let s := psl t.cap (home h t.cap e.key) emp
    have hs_lt : s < t.cap := psl_lt t.cap _ _ hinv.capPos
    have hne := rhInv_no_empty_in_chain h t hinv i hi e hslot s (by omega)
    have hpos : slotAt t.cap (home h t.cap e.key) s = emp :=
      slotAt_psl t.cap (home h t.cap e.key) emp hhh hemp_lt
    rw [hpos] at hne
    exact hne hemp_none

/-- Corollary 4: If a table has both an occupied slot and an empty slot, `1 < t.cap`. -/
theorem hasEmpty_and_occupied_cap_gt_one (t : RHTable) (hemp : HasEmpty t)
    (i : Nat) (hi : i < t.cap) (e : Entry) (hslot : t.slots i = some e) :
    1 < t.cap := by
  rcases hemp with ⟨emp, hemp_lt, hemp_none⟩
  by_cases heq : emp = i
  · subst heq; rw [hslot] at hemp_none; cases hemp_none
  · omega

-- ============================================================================
-- Part 3: Early-Exit Robin Hood Lookup Soundness & Uniform Probe-Count Bound
-- ============================================================================

/-- Robin Hood lookup loop with early termination when encountering `none`
    or a resident whose PSL is strictly less than the current probe distance `step`. -/
def lookupAux (h : HashFn) (t : RHTable) (k : Key) (step : Nat) : Nat → Option Val
  | 0 => none
  | fuel + 1 =>
    let idx := slotAt t.cap (home h t.cap k) step
    match t.slots idx with
    | none => none
    | some e =>
      if e.key == k then some e.val
      else if entryPsl h t.cap e idx < step then none
      else lookupAux h t k (step + 1) fuel

/-- Top-level Robin Hood lookup. -/
def lookup (h : HashFn) (t : RHTable) (k : Key) : Option Val :=
  lookupAux h t k 0 t.cap

/-- Number of slot probes performed by `lookupAux`. -/
def lookupProbesAux (h : HashFn) (t : RHTable) (k : Key) (step : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
    let idx := slotAt t.cap (home h t.cap k) step
    match t.slots idx with
    | none => 1
    | some e =>
      if e.key == k then 1
      else if entryPsl h t.cap e idx < step then 1
      else 1 + lookupProbesAux h t k (step + 1) fuel

/-- Total number of slot probes performed by `lookup`. -/
def lookupProbes (h : HashFn) (t : RHTable) (k : Key) : Nat :=
  lookupProbesAux h t k 0 t.cap

/-- Uniform upper bound `B` on the PSL of every occupied slot in `t`. -/
def PslBoundedBy (h : HashFn) (t : RHTable) (B : Nat) : Prop :=
  ∀ i < t.cap, ∀ e, t.slots i = some e → entryPsl h t.cap e i ≤ B

/-- Soundness direction 1: if `lookupAux` returns `some v`, then `Contains t k v`. -/
theorem lookupAux_some_implies_contains (h : HashFn) (t : RHTable) (hcap : 0 < t.cap)
    (k : Key) (v : Val) :
    ∀ fuel step, lookupAux h t k step fuel = some v → Contains t k v := by
  intro fuel
  induction fuel with
  | zero =>
    intro step hres
    simp [lookupAux] at hres
  | succ fuel ih =>
    intro step hres
    unfold lookupAux at hres
    dsimp only at hres
    cases hslot : t.slots (slotAt t.cap (home h t.cap k) step) with
    | none =>
      rw [hslot] at hres
      cases hres
    | some e =>
      rw [hslot] at hres
      dsimp only at hres
      by_cases hkeq : (e.key == k) = true
      · simp only [hkeq, ↓reduceIte] at hres
        injection hres with hv
        have hk : e.key = k := eq_of_beq hkeq
        cases e with
        | mk ek ev =>
          simp only at hk hv
          subst hk; subst hv
          exact ⟨slotAt t.cap (home h t.cap ek) step, slotAt_lt t.cap _ _ hcap, hslot⟩
      · simp only [hkeq, Bool.false_eq_true, ↓reduceIte] at hres
        by_cases hlt : entryPsl h t.cap e (slotAt t.cap (home h t.cap k) step) < step
        · simp only [hlt, ↓reduceIte] at hres
          cases hres
        · simp only [hlt, ↓reduceIte] at hres
          exact ih (step + 1) hres

/-- Completeness direction: if `t.slots i = some ⟨k, v⟩` and `RHInv h t` holds,
    then `lookupAux` starting at any `step ≤ entryPsl h t.cap ⟨k, v⟩ i` with enough fuel
    returns `some v`. -/
theorem lookupAux_finds_present (h : HashFn) (t : RHTable) (hinv : RHInv h t)
    (i : Nat) (hi : i < t.cap) (k : Key) (v : Val) (hslot : t.slots i = some ⟨k, v⟩) :
    ∀ fuel step,
      step ≤ entryPsl h t.cap ⟨k, v⟩ i →
      entryPsl h t.cap ⟨k, v⟩ i < step + fuel →
      lookupAux h t k step fuel = some v := by
  intro fuel
  induction fuel with
  | zero =>
    intro step _ hlt
    omega
  | succ fuel ih =>
    intro step hle hlt
    unfold lookupAux
    dsimp only
    by_cases heq : step = entryPsl h t.cap ⟨k, v⟩ i
    · have hhh : home h t.cap k < t.cap := home_lt h t.cap k hinv.capPos
      have hidx : slotAt t.cap (home h t.cap k) step = i := by
        rw [heq]
        exact slotAt_psl t.cap (home h t.cap k) i hhh hi
      rw [hidx, hslot]
      simp
    · have hlt_step : step < entryPsl h t.cap ⟨k, v⟩ i := by omega
      rcases rhInv_probe_chain_invariant h t hinv i hi ⟨k, v⟩ hslot step (by omega) with
        ⟨e', he'slot, he'psl⟩
      dsimp only at he'slot he'psl
      rw [he'slot]
      dsimp only
      have hne_key : e'.key ≠ k := by
        intro hkeq
        have hj_lt : slotAt t.cap (home h t.cap k) step < t.cap :=
          slotAt_lt t.cap _ _ hinv.capPos
        have hij : slotAt t.cap (home h t.cap k) step = i :=
          hinv.noDup _ hj_lt i hi e' ⟨k, v⟩ he'slot hslot hkeq
        have hhh : home h t.cap k < t.cap := home_lt h t.cap k hinv.capPos
        have hpsl_lt : entryPsl h t.cap ⟨k, v⟩ i < t.cap := psl_lt t.cap _ _ hinv.capPos
        have hpsl_eq : psl t.cap (home h t.cap k) (slotAt t.cap (home h t.cap k) step) = step :=
          psl_slotAt t.cap (home h t.cap k) step hhh (by omega)
        rw [hij] at hpsl_eq
        have hdef : entryPsl h t.cap ⟨k, v⟩ i = psl t.cap (home h t.cap k) i := rfl
        omega
      have hbeq_false : (e'.key == k) = false := beq_false_of_ne hne_key
      have hnot_lt : ¬ entryPsl h t.cap e' (slotAt t.cap (home h t.cap k) step) < step := by
        omega
      simp only [hbeq_false, hnot_lt, ↓reduceIte, Bool.false_eq_true]
      exact ih (step + 1) (by omega) (by omega)

/-- Master Lookup Soundness Theorem (iff characterization):
    Under `RHInv h t`, `lookup h t k = some v` if and only if `Contains t k v`. -/
theorem lookup_some_iff_contains (h : HashFn) (t : RHTable) (hinv : RHInv h t)
    (k : Key) (v : Val) :
    lookup h t k = some v ↔ Contains t k v := by
  constructor
  · exact lookupAux_some_implies_contains h t hinv.capPos k v t.cap 0
  · rintro ⟨i, hi, hslot⟩
    unfold lookup
    have hpsl_lt : entryPsl h t.cap ⟨k, v⟩ i < t.cap := psl_lt t.cap _ _ hinv.capPos
    exact lookupAux_finds_present h t hinv i hi k v hslot t.cap 0 (Nat.zero_le _) (by omega)

/-- Master Lookup Absence Theorem:
    Under `RHInv h t`, `lookup h t k = none` if and only if `KeyAbsent t k`. -/
theorem lookup_none_iff_absent (h : HashFn) (t : RHTable) (hinv : RHInv h t) (k : Key) :
    lookup h t k = none ↔ KeyAbsent t k := by
  constructor
  · intro hnone i hi e hslot hkeq
    cases e with
    | mk ek ev =>
      simp only at hkeq
      subst hkeq
      have hsome : lookup h t ek = some ev :=
        (lookup_some_iff_contains h t hinv ek ev).mpr ⟨i, hi, hslot⟩
      rw [hnone] at hsome
      cases hsome
  · intro habs
    cases hres : lookup h t k with
    | none => rfl
    | some v =>
      rcases (lookup_some_iff_contains h t hinv k v).mp hres with ⟨i, hi, hslot⟩
      exact absurd rfl (habs i hi ⟨k, v⟩ hslot)

/-- Probe-count bound helper: if every occupied slot has `entryPsl ≤ B`,
    then `lookupProbesAux` starting at `step ≤ B + 1` terminates in at most
    `B + 2 - step` probes. -/
theorem lookupProbesAux_le_bound (h : HashFn) (t : RHTable) (B : Nat)
    (hcap : 0 < t.cap) (hb : PslBoundedBy h t B) (k : Key) :
    ∀ fuel step, step ≤ B + 1 → lookupProbesAux h t k step fuel ≤ B + 2 - step := by
  intro fuel
  induction fuel with
  | zero =>
    intro step _
    simp [lookupProbesAux]
  | succ fuel ih =>
    intro step hle
    unfold lookupProbesAux
    dsimp only
    cases hslot : t.slots (slotAt t.cap (home h t.cap k) step) with
    | none =>
      dsimp only
      omega
    | some e =>
      dsimp only
      by_cases hkeq : (e.key == k) = true
      · simp only [hkeq, ↓reduceIte]; omega
      · simp only [hkeq, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : entryPsl h t.cap e (slotAt t.cap (home h t.cap k) step) < step
        · simp only [hlt, ↓reduceIte]; omega
        · simp only [hlt, ↓reduceIte]
          have hpsl_le : entryPsl h t.cap e (slotAt t.cap (home h t.cap k) step) ≤ B :=
            hb _ (slotAt_lt t.cap _ _ hcap) e hslot
          have hstep_le_B : step ≤ B := by omega
          have hrec := ih (step + 1) (by omega)
          omega

/-- Uniform Robin Hood Probe-Bound Theorem:
    If every entry in `t` has PSL at most `B`, then EVERY lookup (hit OR miss!)
    examines at most `B + 2` slots (`0` through `B + 1`), independent of table capacity `t.cap`. -/
theorem lookup_probes_le_psl_bound (h : HashFn) (t : RHTable) (B : Nat)
    (hcap : 0 < t.cap) (hb : PslBoundedBy h t B) (k : Key) :
    lookupProbes h t k ≤ B + 2 := by
  unfold lookupProbes
  exact lookupProbesAux_le_bound h t B hcap hb k t.cap 0 (Nat.zero_le _)

-- ============================================================================
-- Part 4: Robin Hood Swap-Insert Algorithm, Loop Invariant & Functional Soundness
-- ============================================================================

/-- Robin Hood swap-insert loop: carries entry `cur` at `idx` with `dCur = entryPsl cur idx`.
    - `none` → store `cur` at `idx`.
    - `some e` with `e.key == cur.key` → update value in place at `idx`.
    - `some e` with `dCur > entryPsl e idx` → Robin Hood swap (`cur` takes `idx`, `e` continues).
    - `some e` with `dCur ≤ entryPsl e idx` → advance to `nextSlot idx`. -/
def insertAux (h : HashFn) (t : RHTable) (idx : Nat) (cur : Entry) (dCur : Nat) : Nat → RHTable
  | 0 => t
  | fuel + 1 =>
    match t.slots idx with
    | none => t.setSlot idx (some cur)
    | some e =>
      if e.key == cur.key then
        t.setSlot idx (some cur)
      else
        let dRes := entryPsl h t.cap e idx
        if dCur > dRes then
          insertAux h (t.setSlot idx (some cur)) (nextSlot t.cap idx) e (dRes + 1) fuel
        else
          insertAux h t (nextSlot t.cap idx) cur (dCur + 1) fuel

/-- Top-level Robin Hood insert. -/
def insert (h : HashFn) (t : RHTable) (k : Key) (v : Val) : RHTable :=
  insertAux h t (home h t.cap k) ⟨k, v⟩ 0 t.cap

/-- Helper: updating an existing key in place at `idx` preserves `RHInv`. -/
theorem setSlot_update_preserves_rhInv (h : HashFn) (t : RHTable) (hinv : RHInv h t)
    (idx : Nat) (hidx : idx < t.cap) (oldE newE : Entry)
    (hslot : t.slots idx = some oldE) (hkey : oldE.key = newE.key) :
    RHInv h (t.setSlot idx (some newE)) where
  capPos := hinv.capPos
  noDup := by
    intro i hi j hj e1 e2 h1 h2 hk
    simp only [RHTable.setSlot_cap] at hi hj
    by_cases hi' : i = idx <;> by_cases hj' : j = idx
    · omega
    · subst i
      rw [RHTable.setSlot_eq] at h1
      rw [RHTable.setSlot_ne t idx j _ hj'] at h2
      injection h1 with h1'; subst h1'
      exact hinv.noDup idx hidx j hj oldE e2 hslot h2 (hkey.trans hk)
    · subst j
      rw [RHTable.setSlot_ne t idx i _ hi'] at h1
      rw [RHTable.setSlot_eq] at h2
      injection h2 with h2'; subst h2'
      exact hinv.noDup i hi idx hidx e1 oldE h1 hslot (hk.trans hkey.symm)
    · rw [RHTable.setSlot_ne t idx i _ hi'] at h1
      rw [RHTable.setSlot_ne t idx j _ hj'] at h2
      exact hinv.noDup i hi j hj e1 e2 h1 h2 hk
  adjPsl := by
    intro i hi e he hpos
    simp only [RHTable.setSlot_cap] at hi hpos ⊢
    have hpsl_eq : ∀ p, entryPsl h t.cap newE p = entryPsl h t.cap oldE p := by
      intro p; unfold entryPsl; rw [hkey]
    by_cases hi' : i = idx
    · subst i
      rw [RHTable.setSlot_eq] at he
      injection he with he'; subst he'
      have hpos' : 0 < entryPsl h t.cap oldE idx := by rw [← hpsl_eq idx]; exact hpos
      rcases hinv.adjPsl idx hidx oldE hslot hpos' with ⟨ePrev, hPrevSlot, hPrevPsl⟩
      by_cases hprev_eq : prevSlot t.cap idx = idx
      · refine ⟨newE, ?_, ?_⟩
        · rw [hprev_eq, RHTable.setSlot_eq]
        · rw [hprev_eq, hpsl_eq]; omega
      · refine ⟨ePrev, ?_, ?_⟩
        · rw [RHTable.setSlot_ne t idx _ _ hprev_eq]; exact hPrevSlot
        · rw [hpsl_eq]; exact hPrevPsl
    · rw [RHTable.setSlot_ne t idx i _ hi'] at he
      rcases hinv.adjPsl i hi e he hpos with ⟨ePrev, hPrevSlot, hPrevPsl⟩
      by_cases hprev_eq : prevSlot t.cap i = idx
      · rw [hprev_eq] at hPrevSlot hPrevPsl
        rw [hslot] at hPrevSlot
        injection hPrevSlot with heq; subst heq
        refine ⟨newE, ?_, ?_⟩
        · rw [hprev_eq, RHTable.setSlot_eq]
        · rw [hprev_eq, hpsl_eq]; exact hPrevPsl
      · refine ⟨ePrev, ?_, hPrevPsl⟩
        rw [RHTable.setSlot_ne t idx _ _ hprev_eq]; exact hPrevSlot

/-- Case 1 of `insert`: when key `k` is ALREADY present at `target`, `insertAux` walks
    without swapping until it reaches `target` and updates `target` in place. -/
theorem insertAux_update_existing (h : HashFn) (t : RHTable) (hinv : RHInv h t)
    (target : Nat) (htarget : target < t.cap) (k : Key) (oldV newV : Val)
    (hslot : t.slots target = some ⟨k, oldV⟩) :
    ∀ fuel step,
      step ≤ entryPsl h t.cap ⟨k, oldV⟩ target →
      entryPsl h t.cap ⟨k, oldV⟩ target < step + fuel →
      insertAux h t (slotAt t.cap (home h t.cap k) step) ⟨k, newV⟩ step fuel =
        t.setSlot target (some ⟨k, newV⟩) := by
  intro fuel
  induction fuel with
  | zero =>
    intro step _ hlt; omega
  | succ fuel ih =>
    intro step hle hlt
    unfold insertAux
    by_cases heq : step = entryPsl h t.cap ⟨k, oldV⟩ target
    · have hhh : home h t.cap k < t.cap := home_lt h t.cap k hinv.capPos
      have hidx : slotAt t.cap (home h t.cap k) step = target := by
        rw [heq]; exact slotAt_psl t.cap (home h t.cap k) target hhh htarget
      rw [hidx, hslot]
      simp
    · have hlt_step : step < entryPsl h t.cap ⟨k, oldV⟩ target := by omega
      rcases rhInv_probe_chain_invariant h t hinv target htarget ⟨k, oldV⟩ hslot step (by omega) with
        ⟨e', he'slot, he'psl⟩
      dsimp only at he'slot he'psl
      rw [he'slot]
      dsimp only
      have hne_key : e'.key ≠ k := by
        intro hkeq
        have hj_lt : slotAt t.cap (home h t.cap k) step < t.cap :=
          slotAt_lt t.cap _ _ hinv.capPos
        have hij : slotAt t.cap (home h t.cap k) step = target :=
          hinv.noDup _ hj_lt target htarget e' ⟨k, oldV⟩ he'slot hslot hkeq
        have hhh : home h t.cap k < t.cap := home_lt h t.cap k hinv.capPos
        have hpsl_lt : entryPsl h t.cap ⟨k, oldV⟩ target < t.cap := psl_lt t.cap _ _ hinv.capPos
        have hpsl_eq : psl t.cap (home h t.cap k) (slotAt t.cap (home h t.cap k) step) = step :=
          psl_slotAt t.cap (home h t.cap k) step hhh (by omega)
        rw [hij] at hpsl_eq
        have hdef : entryPsl h t.cap ⟨k, oldV⟩ target = psl t.cap (home h t.cap k) target := rfl
        omega
      have hbeq_false : (e'.key == k) = false := beq_false_of_ne hne_key
      have hnot_gt : ¬ step > entryPsl h t.cap e' (slotAt t.cap (home h t.cap k) step) := by omega
      simp only [hbeq_false, hnot_gt, ↓reduceIte, Bool.false_eq_true]
      rw [← slotAt_succ]
      exact ih (step + 1) (by omega) (by omega)

/-- Helper: placing a fresh entry `cur` into an empty slot `idx` preserves `RHInv`. -/
theorem setSlot_empty_preserves_rhInv (h : HashFn) (t : RHTable) (hinv : RHInv h t)
    (idx : Nat) (_hidx : idx < t.cap) (cur : Entry)
    (hempty : t.slots idx = none)
    (habs : KeyAbsent t cur.key)
    (hprev : 0 < entryPsl h t.cap cur idx →
      ∃ ePrev, t.slots (prevSlot t.cap idx) = some ePrev ∧
        entryPsl h t.cap cur idx ≤ entryPsl h t.cap ePrev (prevSlot t.cap idx) + 1) :
    RHInv h (t.setSlot idx (some cur)) where
  capPos := hinv.capPos
  noDup := by
    intro i hi j hj e1 e2 h1 h2 hk
    simp only [RHTable.setSlot_cap] at hi hj
    by_cases hi' : i = idx <;> by_cases hj' : j = idx
    · omega
    · subst i
      rw [RHTable.setSlot_eq] at h1
      rw [RHTable.setSlot_ne t idx j _ hj'] at h2
      injection h1 with h1'; subst h1'
      exact absurd hk.symm (habs j hj e2 h2)
    · subst j
      rw [RHTable.setSlot_ne t idx i _ hi'] at h1
      rw [RHTable.setSlot_eq] at h2
      injection h2 with h2'; subst h2'
      exact absurd hk (habs i hi e1 h1)
    · rw [RHTable.setSlot_ne t idx i _ hi'] at h1
      rw [RHTable.setSlot_ne t idx j _ hj'] at h2
      exact hinv.noDup i hi j hj e1 e2 h1 h2 hk
  adjPsl := by
    intro i hi e he hpos
    simp only [RHTable.setSlot_cap] at hi hpos ⊢
    by_cases hi' : i = idx
    · subst i
      rw [RHTable.setSlot_eq] at he
      injection he with he'; subst he'
      rcases hprev hpos with ⟨ePrev, hPrevSlot, hPrevPsl⟩
      have hne_prev : prevSlot t.cap idx ≠ idx := by
        intro heq
        rw [heq, hempty] at hPrevSlot
        cases hPrevSlot
      refine ⟨ePrev, ?_, hPrevPsl⟩
      rw [RHTable.setSlot_ne t idx _ _ hne_prev]
      exact hPrevSlot
    · rw [RHTable.setSlot_ne t idx i _ hi'] at he
      rcases hinv.adjPsl i hi e he hpos with ⟨ePrev, hPrevSlot, hPrevPsl⟩
      have hne_prev : prevSlot t.cap i ≠ idx := by
        intro heq
        rw [heq, hempty] at hPrevSlot
        cases hPrevSlot
      refine ⟨ePrev, ?_, hPrevPsl⟩
      rw [RHTable.setSlot_ne t idx _ _ hne_prev]
      exact hPrevSlot

/-- Helper: Robin Hood swap at occupied slot `idx` (where `entryPsl cur idx > entryPsl e idx`)
    preserves `RHInv`. -/
theorem setSlot_swap_preserves_rhInv (h : HashFn) (t : RHTable) (hinv : RHInv h t)
    (hemp : HasEmpty t) (idx : Nat) (hidx : idx < t.cap) (cur e : Entry)
    (hslot : t.slots idx = some e)
    (habs : KeyAbsent t cur.key)
    (hgt : entryPsl h t.cap cur idx > entryPsl h t.cap e idx)
    (hprev : 0 < entryPsl h t.cap cur idx →
      ∃ ePrev, t.slots (prevSlot t.cap idx) = some ePrev ∧
        entryPsl h t.cap cur idx ≤ entryPsl h t.cap ePrev (prevSlot t.cap idx) + 1) :
    RHInv h (t.setSlot idx (some cur)) where
  capPos := hinv.capPos
  noDup := by
    intro i hi j hj e1 e2 h1 h2 hk
    simp only [RHTable.setSlot_cap] at hi hj
    by_cases hi' : i = idx <;> by_cases hj' : j = idx
    · omega
    · subst i
      rw [RHTable.setSlot_eq] at h1
      rw [RHTable.setSlot_ne t idx j _ hj'] at h2
      injection h1 with h1'; subst h1'
      exact absurd hk.symm (habs j hj e2 h2)
    · subst j
      rw [RHTable.setSlot_ne t idx i _ hi'] at h1
      rw [RHTable.setSlot_eq] at h2
      injection h2 with h2'; subst h2'
      exact absurd hk (habs i hi e1 h1)
    · rw [RHTable.setSlot_ne t idx i _ hi'] at h1
      rw [RHTable.setSlot_ne t idx j _ hj'] at h2
      exact hinv.noDup i hi j hj e1 e2 h1 h2 hk
  adjPsl := by
    have hcap2 : 1 < t.cap := hasEmpty_and_occupied_cap_gt_one t hemp idx hidx e hslot
    intro i hi e' he' hpos
    simp only [RHTable.setSlot_cap] at hi hpos ⊢
    by_cases hi' : i = idx
    · subst i
      rw [RHTable.setSlot_eq] at he'
      injection he' with he''; subst he''
      rcases hprev hpos with ⟨ePrev, hPrevSlot, hPrevPsl⟩
      have hne_prev : prevSlot t.cap idx ≠ idx := prevSlot_ne_self t.cap idx hcap2 hidx
      refine ⟨ePrev, ?_, hPrevPsl⟩
      rw [RHTable.setSlot_ne t idx _ _ hne_prev]
      exact hPrevSlot
    · rw [RHTable.setSlot_ne t idx i _ hi'] at he'
      rcases hinv.adjPsl i hi e' he' hpos with ⟨ePrev, hPrevSlot, hPrevPsl⟩
      by_cases hprev_eq : prevSlot t.cap i = idx
      · rw [hprev_eq] at hPrevSlot hPrevPsl
        rw [hslot] at hPrevSlot
        injection hPrevSlot with heq; subst heq
        refine ⟨cur, ?_, ?_⟩
        · rw [hprev_eq, RHTable.setSlot_eq]
        · rw [hprev_eq]; omega
      · refine ⟨ePrev, ?_, hPrevPsl⟩
        rw [RHTable.setSlot_ne t idx _ _ hprev_eq]
        exact hPrevSlot

/-- Loop invariant for Robin Hood fresh-key insertion (`insertAux` when `KeyAbsent t cur.key`). -/
structure InsertLoopInv (h : HashFn) (t : RHTable) (idx : Nat) (cur : Entry)
    (dCur fuel : Nat) : Prop where
  rhInv   : RHInv h t
  idxLt   : idx < t.cap
  dCurEq  : dCur = entryPsl h t.cap cur idx
  absent  : KeyAbsent t cur.key
  prevOk  : 0 < dCur →
    ∃ ePrev, t.slots (prevSlot t.cap idx) = some ePrev ∧
      dCur ≤ entryPsl h t.cap ePrev (prevSlot t.cap idx) + 1
  hasEmp  : ∃ emp < t.cap, t.slots emp = none ∧ psl t.cap idx emp < fuel

/-- Core inductive theorem for fresh-key Robin Hood insertion:
    preserves `RHInv`, inserts `(cur.key, cur.val)`, and preserves all other key-value pairs. -/
theorem insertAux_fresh_sound (h : HashFn) :
    ∀ fuel t idx cur dCur,
      InsertLoopInv h t idx cur dCur fuel →
      let t' := insertAux h t idx cur dCur fuel
      RHInv h t' ∧
      Contains t' cur.key cur.val ∧
      (∀ k v, k ≠ cur.key → (Contains t' k v ↔ Contains t k v)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t idx cur dCur hloop
    rcases hloop.hasEmp with ⟨emp, _, _, hlt⟩
    omega
  | succ fuel ih =>
    intro t idx cur dCur hloop
    unfold insertAux
    have hemp : HasEmpty t := by
      rcases hloop.hasEmp with ⟨emp, hemp_lt, hemp_none, _⟩
      exact ⟨emp, hemp_lt, hemp_none⟩
    cases hslot : t.slots idx with
    | none =>
      dsimp only
      have hinv' : RHInv h (t.setSlot idx (some cur)) :=
        setSlot_empty_preserves_rhInv h t hloop.rhInv idx hloop.idxLt cur hslot hloop.absent
          (by rw [← hloop.dCurEq]; exact hloop.prevOk)
      refine ⟨hinv', ?_, ?_⟩
      · exact ⟨idx, hloop.idxLt, RHTable.setSlot_eq t idx (some cur)⟩
      · intro k v hne
        constructor
        · rintro ⟨j, hj, hjs⟩
          simp only [RHTable.setSlot_cap] at hj
          by_cases hji : j = idx
          · subst j
            rw [RHTable.setSlot_eq] at hjs
            injection hjs with hcur
            have hk : cur.key = k := by cases cur; injection hcur
            exact absurd hk.symm hne
          · rw [RHTable.setSlot_ne t idx j _ hji] at hjs
            exact ⟨j, hj, hjs⟩
        · rintro ⟨j, hj, hjs⟩
          have hji : j ≠ idx := by
            intro heq; subst j; rw [hslot] at hjs; cases hjs
          exact ⟨j, hj, by rw [RHTable.setSlot_ne t idx j _ hji]; exact hjs⟩
    | some e =>
      dsimp only
      have hne_key : e.key ≠ cur.key := hloop.absent idx hloop.idxLt e hslot
      have hbeq_false : (e.key == cur.key) = false := beq_false_of_ne hne_key
      simp only [hbeq_false, ↓reduceIte, Bool.false_eq_true]
      have hdRes_lt : entryPsl h t.cap e idx + 1 < t.cap :=
        rhInv_hasEmpty_psl_succ_lt h t hloop.rhInv hemp idx hloop.idxLt e hslot
      rcases hloop.hasEmp with ⟨emp, hemp_lt, hemp_none, hemp_dist⟩
      have hemp_ne : emp ≠ idx := by
        intro heq; subst heq; rw [hslot] at hemp_none; cases hemp_none
      have hemp_next_dist : psl t.cap (nextSlot t.cap idx) emp < fuel := by
        rw [psl_from_nextSlot t.cap idx emp hloop.idxLt hemp_lt hemp_ne]
        have hpos : 0 < psl t.cap idx emp := by
          by_cases h0 : psl t.cap idx emp = 0
          · exact absurd ((psl_eq_zero_iff t.cap idx emp hloop.idxLt hemp_lt).mp h0) hemp_ne
          · omega
        omega
      by_cases hgt : dCur > entryPsl h t.cap e idx
      · -- Robin Hood swap branch
        simp only [hgt, ↓reduceIte]
        let t1 := t.setSlot idx (some cur)
        have hinv1 : RHInv h t1 :=
          setSlot_swap_preserves_rhInv h t hloop.rhInv hemp idx hloop.idxLt cur e hslot
            hloop.absent (by rw [← hloop.dCurEq]; exact hgt)
            (by rw [← hloop.dCurEq]; exact hloop.prevOk)
        have habs1 : KeyAbsent t1 e.key := by
          intro j hj e' he' hkeq
          simp only [t1, RHTable.setSlot_cap] at hj
          by_cases hji : j = idx
          · subst j
            simp only [t1, RHTable.setSlot_eq] at he'
            injection he' with hcur'; subst hcur'
            exact hne_key hkeq.symm
          · simp only [t1] at he'
            rw [RHTable.setSlot_ne t idx j _ hji] at he'
            exact hji (hloop.rhInv.noDup j hj idx hloop.idxLt e' e he' hslot hkeq)
        have hloop1 : InsertLoopInv h t1 (nextSlot t.cap idx) e (entryPsl h t.cap e idx + 1) fuel := {
          rhInv := hinv1
          idxLt := nextSlot_lt t.cap idx hloop.rhInv.capPos
          dCurEq := by
            simp only [t1, RHTable.setSlot_cap]
            unfold entryPsl
            exact (psl_nextSlot t.cap (home h t.cap e.key) idx
              (home_lt h t.cap e.key hloop.rhInv.capPos) hloop.idxLt hdRes_lt).symm
          absent := habs1
          prevOk := by
            intro _
            simp only [t1, RHTable.setSlot_cap]
            rw [prevSlot_nextSlot t.cap idx hloop.idxLt]
            refine ⟨cur, RHTable.setSlot_eq t idx (some cur), ?_⟩
            rw [← hloop.dCurEq]; omega
          hasEmp := ⟨emp, hemp_lt, by simp only [t1]; rw [RHTable.setSlot_ne t idx emp _ hemp_ne]; exact hemp_none,
                     hemp_next_dist⟩
        }
        rcases ih t1 (nextSlot t.cap idx) e (entryPsl h t.cap e idx + 1) hloop1 with
          ⟨hinv', he_in, hother⟩
        refine ⟨hinv', ?_, ?_⟩
        · exact (hother cur.key cur.val (Ne.symm hne_key)).mpr
            ⟨idx, hloop.idxLt, RHTable.setSlot_eq t idx (some cur)⟩
        · intro k v hne_cur
          by_cases hk_e : k = e.key
          · subst hk_e
            constructor
            · rintro ⟨j, hj, hjs⟩
              rcases he_in with ⟨j2, hj2, hjs2⟩
              have hjj : j = j2 := hinv'.noDup j hj j2 hj2 ⟨e.key, v⟩ ⟨e.key, e.val⟩ hjs hjs2 rfl
              subst j
              rw [hjs2] at hjs
              injection hjs with heq
              cases e with
              | mk ek ev =>
                simp only at heq
                injection heq with _ hv
                subst hv
                exact ⟨idx, hloop.idxLt, hslot⟩
            · rintro ⟨j, hj, hjs⟩
              have hji : j = idx := hloop.rhInv.noDup j hj idx hloop.idxLt ⟨e.key, v⟩ e hjs hslot rfl
              subst j
              rw [hslot] at hjs
              injection hjs with heq
              cases e with
              | mk ek ev =>
                simp only at heq
                injection heq with _ hv
                subst hv
                exact he_in
          · rw [hother k v hk_e]
            constructor
            · rintro ⟨j, hj, hjs⟩
              simp only [t1, RHTable.setSlot_cap] at hj
              by_cases hji : j = idx
              · subst j
                simp only [t1, RHTable.setSlot_eq] at hjs
                injection hjs with hcur
                have hk : cur.key = k := by cases cur; injection hcur
                exact absurd hk.symm hne_cur
              · simp only [t1] at hjs
                rw [RHTable.setSlot_ne t idx j _ hji] at hjs
                exact ⟨j, hj, hjs⟩
            · rintro ⟨j, hj, hjs⟩
              have hji : j ≠ idx := by
                intro heq; subst j
                rw [hslot] at hjs
                injection hjs with heq'
                have hk : e.key = k := by cases e; injection heq'
                exact hk_e hk.symm
              exact ⟨j, hj, by simp only [t1]; rw [RHTable.setSlot_ne t idx j _ hji]; exact hjs⟩
      · -- No-swap probe branch
        simp only [hgt, ↓reduceIte]
        have hdCurEq := hloop.dCurEq
        have hdCur_lt : entryPsl h t.cap cur idx + 1 < t.cap := by omega
        have hloop1 : InsertLoopInv h t (nextSlot t.cap idx) cur (dCur + 1) fuel := {
          rhInv := hloop.rhInv
          idxLt := nextSlot_lt t.cap idx hloop.rhInv.capPos
          dCurEq := by
            rw [hdCurEq]
            unfold entryPsl
            exact (psl_nextSlot t.cap (home h t.cap cur.key) idx
              (home_lt h t.cap cur.key hloop.rhInv.capPos) hloop.idxLt hdCur_lt).symm
          absent := hloop.absent
          prevOk := by
            intro _
            rw [prevSlot_nextSlot t.cap idx hloop.idxLt]
            exact ⟨e, hslot, by omega⟩
          hasEmp := ⟨emp, hemp_lt, hemp_none, hemp_next_dist⟩
        }
        exact ih t (nextSlot t.cap idx) cur (dCur + 1) hloop1

/-- Master Robin Hood Insert Soundness Theorem:
    Under `RHInv h t` and (`HasEmpty t ∨ KeyPresent t k`):
    1. `RHInv h (insert h t k v)` is preserved,
    2. `lookup h (insert h t k v) k = some v`,
    3. For every `k' ≠ k`, `lookup h (insert h t k v) k' = lookup h t k'`. -/
theorem insert_sound (h : HashFn) (t : RHTable) (hinv : RHInv h t)
    (k : Key) (v : Val) (hcap_ok : HasEmpty t ∨ KeyPresent t k) :
    RHInv h (insert h t k v) ∧
    lookup h (insert h t k v) k = some v ∧
    (∀ k', k' ≠ k → lookup h (insert h t k v) k' = lookup h t k') := by
  by_cases hpres : KeyPresent t k
  · rcases hpres with ⟨target, htarget, ⟨ek, oldV⟩, hslot, hkeq⟩
    simp only at hkeq; subst hkeq
    have hhh : home h t.cap ek < t.cap := home_lt h t.cap ek hinv.capPos
    have hpsl_lt : entryPsl h t.cap ⟨ek, oldV⟩ target < t.cap := psl_lt t.cap _ _ hinv.capPos
    have hins_eq : insert h t ek v = t.setSlot target (some ⟨ek, v⟩) := by
      unfold insert
      have h0 : home h t.cap ek = slotAt t.cap (home h t.cap ek) 0 :=
        (slotAt_zero t.cap _ hhh).symm
      rw [h0]
      exact insertAux_update_existing h t hinv target htarget ek oldV v hslot t.cap 0
        (Nat.zero_le _) (by omega)
    rw [hins_eq]
    have hinv' : RHInv h (t.setSlot target (some ⟨ek, v⟩)) :=
      setSlot_update_preserves_rhInv h t hinv target htarget ⟨ek, oldV⟩ ⟨ek, v⟩ hslot rfl
    refine ⟨hinv', ?_, ?_⟩
    · exact (lookup_some_iff_contains h _ hinv' ek v).mpr
        ⟨target, htarget, RHTable.setSlot_eq t target (some ⟨ek, v⟩)⟩
    · intro k' hne
      cases hres : lookup h t k' with
      | some v' =>
        rcases (lookup_some_iff_contains h t hinv k' v').mp hres with ⟨j, hj, hjs⟩
        have hjt : j ≠ target := by
          intro heq; subst j; rw [hslot] at hjs
          injection hjs with h1; injection h1 with hk1 _; exact hne hk1.symm
        exact (lookup_some_iff_contains h _ hinv' k' v').mpr
          ⟨j, hj, by rw [RHTable.setSlot_ne t target j _ hjt]; exact hjs⟩
      | none =>
        have habs := (lookup_none_iff_absent h t hinv k').mp hres
        refine (lookup_none_iff_absent h _ hinv' k').mpr ?_
        intro j hj e' he' hk'
        simp only [RHTable.setSlot_cap] at hj
        by_cases hjt : j = target
        · subst j; rw [RHTable.setSlot_eq] at he'
          injection he' with h1; subst h1; exact hne hk'.symm
        · rw [RHTable.setSlot_ne t target j _ hjt] at he'
          exact habs j hj e' he' hk'
  · have hemp : HasEmpty t := by
      rcases hcap_ok with he | hp
      · exact he
      · exact absurd hp hpres
    have habs : KeyAbsent t k := by
      intro i hi e hslot hkeq
      exact hpres ⟨i, hi, e, hslot, hkeq⟩
    rcases hemp with ⟨emp, hemp_lt, hemp_none⟩
    have hhh : home h t.cap k < t.cap := home_lt h t.cap k hinv.capPos
    have hloop : InsertLoopInv h t (home h t.cap k) ⟨k, v⟩ 0 t.cap := {
      rhInv := hinv
      idxLt := hhh
      dCurEq := (psl_self t.cap (home h t.cap k) hhh).symm
      absent := habs
      prevOk := by intro h0; omega
      hasEmp := ⟨emp, hemp_lt, hemp_none, psl_lt t.cap _ _ hinv.capPos⟩
    }
    rcases insertAux_fresh_sound h t.cap t (home h t.cap k) ⟨k, v⟩ 0 hloop with
      ⟨hinv', hself, hother⟩
    refine ⟨hinv', ?_, ?_⟩
    · exact (lookup_some_iff_contains h _ hinv' k v).mpr hself
    · intro k' hne
      cases hres : lookup h t k' with
      | some v' =>
        have hc := (lookup_some_iff_contains h t hinv k' v').mp hres
        exact (lookup_some_iff_contains h _ hinv' k' v').mpr ((hother k' v' hne).mpr hc)
      | none =>
        have habs' := (lookup_none_iff_absent h t hinv k').mp hres
        refine (lookup_none_iff_absent h _ hinv' k').mpr ?_
        intro j hj e' he' hk'
        cases e' with
        | mk ek' ev' =>
          simp only at hk'; subst hk'
          have hc : Contains t ek' ev' := (hother ek' ev' hne).mp ⟨j, hj, he'⟩
          rcases hc with ⟨j0, hj0, hjs0⟩
          exact habs' j0 hj0 ⟨ek', ev'⟩ hjs0 rfl

-- ============================================================================
-- Part 5: Tombstone-Free Backward-Shift Deletion & PSL Non-Increase
-- ============================================================================

/-- Robin Hood slot finder (returns the slot index of `k` if present, using early exit). -/
def findSlotAux (h : HashFn) (t : RHTable) (k : Key) (step : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    let idx := slotAt t.cap (home h t.cap k) step
    match t.slots idx with
    | none => none
    | some e =>
      if e.key == k then some idx
      else if entryPsl h t.cap e idx < step then none
      else findSlotAux h t k (step + 1) fuel

/-- Top-level slot finder. -/
def findSlot (h : HashFn) (t : RHTable) (k : Key) : Option Nat :=
  findSlotAux h t k 0 t.cap

/-- Tombstone-free backward-shift loop: fills `hole` by shifting `nextSlot hole`
    backward whenever `nextSlot hole` is occupied with `entryPsl > 0`. -/
def backwardShift (h : HashFn) (t : RHTable) (hole : Nat) : Nat → RHTable
  | 0 => t
  | fuel + 1 =>
    let nxt := nextSlot t.cap hole
    match t.slots nxt with
    | none => t
    | some e =>
      if entryPsl h t.cap e nxt == 0 then
        t
      else
        let t' := (t.setSlot hole (some e)).setSlot nxt none
        backwardShift h t' nxt fuel

/-- Top-level tombstone-free Robin Hood deletion. -/
def delete (h : HashFn) (t : RHTable) (k : Key) : RHTable :=
  match findSlot h t k with
  | none => t
  | some delIdx => backwardShift h (t.setSlot delIdx none) delIdx t.cap

theorem findSlotAux_some_implies (h : HashFn) (t : RHTable) (hcap : 0 < t.cap) (k : Key) :
    ∀ fuel step i,
      findSlotAux h t k step fuel = some i →
      i < t.cap ∧ ∃ v, t.slots i = some ⟨k, v⟩ := by
  intro fuel
  induction fuel with
  | zero =>
    intro step i hres; simp [findSlotAux] at hres
  | succ fuel ih =>
    intro step i hres
    unfold findSlotAux at hres
    dsimp only at hres
    cases hslot : t.slots (slotAt t.cap (home h t.cap k) step) with
    | none =>
      rw [hslot] at hres; cases hres
    | some e =>
      rw [hslot] at hres; dsimp only at hres
      by_cases hkeq : (e.key == k) = true
      · simp only [hkeq, ↓reduceIte] at hres
        injection hres with hi; subst hi
        have hk : e.key = k := eq_of_beq hkeq
        cases e with
        | mk ek ev =>
          simp only at hk; subst hk
          exact ⟨slotAt_lt t.cap _ _ hcap, ev, hslot⟩
      · simp only [hkeq, Bool.false_eq_true, ↓reduceIte] at hres
        by_cases hlt : entryPsl h t.cap e (slotAt t.cap (home h t.cap k) step) < step
        · simp only [hlt, ↓reduceIte] at hres; cases hres
        · simp only [hlt, ↓reduceIte] at hres
          exact ih (step + 1) i hres

theorem findSlotAux_finds_present (h : HashFn) (t : RHTable) (hinv : RHInv h t)
    (i : Nat) (hi : i < t.cap) (k : Key) (v : Val) (hslot : t.slots i = some ⟨k, v⟩) :
    ∀ fuel step,
      step ≤ entryPsl h t.cap ⟨k, v⟩ i →
      entryPsl h t.cap ⟨k, v⟩ i < step + fuel →
      findSlotAux h t k step fuel = some i := by
  intro fuel
  induction fuel with
  | zero =>
    intro step _ hlt; omega
  | succ fuel ih =>
    intro step hle hlt
    unfold findSlotAux
    dsimp only
    by_cases heq : step = entryPsl h t.cap ⟨k, v⟩ i
    · have hhh : home h t.cap k < t.cap := home_lt h t.cap k hinv.capPos
      have hidx : slotAt t.cap (home h t.cap k) step = i := by
        rw [heq]; exact slotAt_psl t.cap (home h t.cap k) i hhh hi
      rw [hidx, hslot]
      simp
    · have hlt_step : step < entryPsl h t.cap ⟨k, v⟩ i := by omega
      rcases rhInv_probe_chain_invariant h t hinv i hi ⟨k, v⟩ hslot step (by omega) with
        ⟨e', he'slot, he'psl⟩
      dsimp only at he'slot he'psl
      rw [he'slot]
      dsimp only
      have hne_key : e'.key ≠ k := by
        intro hkeq
        have hj_lt : slotAt t.cap (home h t.cap k) step < t.cap :=
          slotAt_lt t.cap _ _ hinv.capPos
        have hij : slotAt t.cap (home h t.cap k) step = i :=
          hinv.noDup _ hj_lt i hi e' ⟨k, v⟩ he'slot hslot hkeq
        have hhh : home h t.cap k < t.cap := home_lt h t.cap k hinv.capPos
        have hpsl_lt : entryPsl h t.cap ⟨k, v⟩ i < t.cap := psl_lt t.cap _ _ hinv.capPos
        have hpsl_eq : psl t.cap (home h t.cap k) (slotAt t.cap (home h t.cap k) step) = step :=
          psl_slotAt t.cap (home h t.cap k) step hhh (by omega)
        rw [hij] at hpsl_eq
        have hdef : entryPsl h t.cap ⟨k, v⟩ i = psl t.cap (home h t.cap k) i := rfl
        omega
      have hbeq_false : (e'.key == k) = false := beq_false_of_ne hne_key
      have hnot_lt : ¬ entryPsl h t.cap e' (slotAt t.cap (home h t.cap k) step) < step := by omega
      simp only [hbeq_false, hnot_lt, ↓reduceIte, Bool.false_eq_true]
      exact ih (step + 1) (by omega) (by omega)

theorem findSlot_some_iff (h : HashFn) (t : RHTable) (hinv : RHInv h t) (k : Key) (i : Nat) :
    findSlot h t k = some i ↔ i < t.cap ∧ ∃ v, t.slots i = some ⟨k, v⟩ := by
  constructor
  · exact findSlotAux_some_implies h t hinv.capPos k t.cap 0 i
  · rintro ⟨hi, v, hslot⟩
    unfold findSlot
    have hpsl_lt : entryPsl h t.cap ⟨k, v⟩ i < t.cap := psl_lt t.cap _ _ hinv.capPos
    exact findSlotAux_finds_present h t hinv i hi k v hslot t.cap 0 (Nat.zero_le _) (by omega)

theorem findSlot_none_iff_absent (h : HashFn) (t : RHTable) (hinv : RHInv h t) (k : Key) :
    findSlot h t k = none ↔ KeyAbsent t k := by
  constructor
  · intro hnone i hi e hslot hkeq
    cases e with
    | mk ek ev =>
      simp only at hkeq; subst hkeq
      have hsome : findSlot h t ek = some i :=
        (findSlot_some_iff h t hinv ek i).mpr ⟨hi, ev, hslot⟩
      rw [hnone] at hsome; cases hsome
  · intro habs
    cases hres : findSlot h t k with
    | none => rfl
    | some i =>
      rcases (findSlot_some_iff h t hinv k i).mp hres with ⟨hi, v, hslot⟩
      exact absurd rfl (habs i hi ⟨k, v⟩ hslot)

/-- Loop invariant for tombstone-free backward-shift deletion. -/
structure BackwardShiftInv (h : HashFn) (t : RHTable) (hole fuel : Nat) : Prop where
  capPos    : 0 < t.cap
  holeLt    : hole < t.cap
  holeNone  : t.slots hole = none
  noDup     : NoDupKeys t
  adjOthers : ∀ i < t.cap, i ≠ nextSlot t.cap hole → AdjPslAt h t i
  nextPrev  : ∀ e, t.slots (nextSlot t.cap hole) = some e →
    1 < entryPsl h t.cap e (nextSlot t.cap hole) →
    ∃ ePrev, t.slots (prevSlot t.cap hole) = some ePrev ∧
      entryPsl h t.cap e (nextSlot t.cap hole) - 1 ≤
        entryPsl h t.cap ePrev (prevSlot t.cap hole) + 1
  otherEmp  : ∃ emp < t.cap, emp ≠ hole ∧ t.slots emp = none ∧ psl t.cap hole emp ≤ fuel

/-- Core inductive soundness theorem for `backwardShift`:
    restores full `RHInv`, preserves `HasEmpty`, preserves all remaining key-value pairs,
    and never increases any entry's PSL beyond an existing uniform bound `B`. -/
theorem backwardShift_sound (h : HashFn) :
    ∀ fuel t hole,
      BackwardShiftInv h t hole fuel →
      let t' := backwardShift h t hole fuel
      RHInv h t' ∧
      HasEmpty t' ∧
      (∀ k v, Contains t' k v ↔ Contains t k v) ∧
      (∀ B, PslBoundedBy h t B → PslBoundedBy h t' B) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t hole hinv
    rcases hinv.otherEmp with ⟨emp, hemp_lt, hemp_ne, _, hle⟩
    have h0 : psl t.cap hole emp = 0 := by omega
    exact absurd ((psl_eq_zero_iff t.cap hole emp hinv.holeLt hemp_lt).mp h0) hemp_ne
  | succ fuel ih =>
    intro t hole hinv
    unfold backwardShift
    dsimp only
    let nxt := nextSlot t.cap hole
    have hnxt_lt : nxt < t.cap := nextSlot_lt t.cap hole hinv.capPos
    cases hslot : t.slots nxt with
    | none =>
      dsimp only
      have hrh : RHInv h t := {
        capPos := hinv.capPos
        noDup := hinv.noDup
        adjPsl := by
          intro i hi
          by_cases hin : i = nxt
          · subst i
            intro e he _
            rw [hslot] at he; cases he
          · exact hinv.adjOthers i hi hin
      }
      exact ⟨hrh, ⟨hole, hinv.holeLt, hinv.holeNone⟩, fun _ _ => Iff.rfl, fun _ hb => hb⟩
    | some e =>
      dsimp only
      by_cases hpsl0 : (entryPsl h t.cap e nxt == 0) = true
      · have hcond : (entryPsl h t.cap e (nextSlot t.cap hole) == 0) = true := hpsl0
        simp only [hcond, ↓reduceIte]
        have he0 : entryPsl h t.cap e nxt = 0 := eq_of_beq hpsl0
        have hrh : RHInv h t := {
          capPos := hinv.capPos
          noDup := hinv.noDup
          adjPsl := by
            intro i hi
            by_cases hin : i = nxt
            · subst i
              intro e' he' hpos
              rw [hslot] at he'
              injection he' with heq; subst heq
              omega
            · exact hinv.adjOthers i hi hin
        }
        exact ⟨hrh, ⟨hole, hinv.holeLt, hinv.holeNone⟩, fun _ _ => trivial, fun _ hb => hb⟩
      · have hcond : (entryPsl h t.cap e (nextSlot t.cap hole) == 0) = false := by
          cases hb : (entryPsl h t.cap e nxt == 0) with
          | true => exact absurd hb hpsl0
          | false => rfl
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hpsl_pos : 0 < entryPsl h t.cap e nxt := by
          by_cases h0 : entryPsl h t.cap e nxt = 0
          · have : (entryPsl h t.cap e nxt == 0) = true := by rw [h0]; rfl
            exact absurd this hpsl0
          · omega
        have hne_hn : hole ≠ nxt := by
          intro heq
          rw [← heq, hinv.holeNone] at hslot
          cases hslot
        have hprev_nxt : prevSlot t.cap nxt = hole := prevSlot_nextSlot t.cap hole hinv.holeLt
        have he_hole_psl : entryPsl h t.cap e hole = entryPsl h t.cap e nxt - 1 := by
          rw [← hprev_nxt]
          exact psl_prevSlot t.cap (home h t.cap e.key) nxt
            (home_lt h t.cap e.key hinv.capPos) hnxt_lt hpsl_pos
        let t1 := (t.setSlot hole (some e)).setSlot nxt none
        have ht1_cap : t1.cap = t.cap := rfl
        have ht1_hole : t1.slots hole = some e := by
          simp only [t1]
          rw [RHTable.setSlot_ne _ nxt hole _ hne_hn, RHTable.setSlot_eq]
        have ht1_nxt : t1.slots nxt = none := by
          simp only [t1, RHTable.setSlot_eq]
        have ht1_other : ∀ j, j ≠ hole → j ≠ nxt → t1.slots j = t.slots j := by
          intro j hjh hjn
          simp only [t1]
          rw [RHTable.setSlot_ne _ nxt j _ hjn, RHTable.setSlot_ne _ hole j _ hjh]
        have hnoDup1 : NoDupKeys t1 := by
          intro i hi j hj e1 e2 h1 h2 hk
          rw [ht1_cap] at hi hj
          have hin : i ≠ nxt := by intro heq; subst i; rw [ht1_nxt] at h1; cases h1
          have hjn : j ≠ nxt := by intro heq; subst j; rw [ht1_nxt] at h2; cases h2
          by_cases hih : i = hole <;> by_cases hjh : j = hole
          · omega
          · subst i
            rw [ht1_hole] at h1; injection h1 with h1'; subst h1'
            rw [ht1_other j hjh hjn] at h2
            exact absurd (hinv.noDup nxt hnxt_lt j hj e e2 hslot h2 hk) (Ne.symm hjn)
          · subst j
            rw [ht1_hole] at h2; injection h2 with h2'; subst h2'
            rw [ht1_other i hih hin] at h1
            exact absurd (hinv.noDup i hi nxt hnxt_lt e1 e h1 hslot hk) hin
          · rw [ht1_other i hih hin] at h1
            rw [ht1_other j hjh hjn] at h2
            exact hinv.noDup i hi j hj e1 e2 h1 h2 hk
        have hadj1 : ∀ i < t1.cap, i ≠ nextSlot t1.cap nxt → AdjPslAt h t1 i := by
          intro i hi hine e' he' hpos
          rw [ht1_cap] at hi hine hpos ⊢
          by_cases hin : i = nxt
          · subst i; rw [ht1_nxt] at he'; cases he'
          · by_cases hih : i = hole
            · subst i
              rw [ht1_hole] at he'; injection he' with he''; subst he''
              have hgt1 : 1 < entryPsl h t.cap e nxt := by omega
              have hcap3 : 2 < t.cap := by
                have hlt := psl_lt t.cap (home h t.cap e.key) nxt hinv.capPos
                unfold entryPsl at hgt1; omega
              rcases hinv.nextPrev e hslot hgt1 with ⟨ePrev, hPrevSlot, hPrevPsl⟩
              have hp_ne_h : prevSlot t.cap hole ≠ hole :=
                prevSlot_ne_self t.cap hole (by omega) hinv.holeLt
              have hp_ne_n : prevSlot t.cap hole ≠ nxt :=
                prevSlot_ne_nextSlot t.cap hole hcap3 hinv.holeLt
              have hpsl_nxt_eq : entryPsl h t.cap e nxt = entryPsl h t.cap e (nextSlot t.cap hole) := rfl
              refine ⟨ePrev, ?_, by omega⟩
              rw [ht1_other _ hp_ne_h hp_ne_n]
              exact hPrevSlot
            · rw [ht1_other i hih hin] at he'
              rcases hinv.adjOthers i hi hin e' he' hpos with ⟨ePrev, hPrevSlot, hPrevPsl⟩
              have hp_ne_h : prevSlot t.cap i ≠ hole := by
                intro heq
                have h1 := nextSlot_prevSlot t.cap i hi
                rw [heq] at h1
                exact hin h1.symm
              have hp_ne_n : prevSlot t.cap i ≠ nxt := by
                intro heq
                have h1 := nextSlot_prevSlot t.cap i hi
                rw [heq] at h1
                exact hine h1.symm
              refine ⟨ePrev, ?_, hPrevPsl⟩
              rw [ht1_other _ hp_ne_h hp_ne_n]
              exact hPrevSlot
        have hnextPrev1 : ∀ e2, t1.slots (nextSlot t1.cap nxt) = some e2 →
            1 < entryPsl h t1.cap e2 (nextSlot t1.cap nxt) →
            ∃ ePrev, t1.slots (prevSlot t1.cap nxt) = some ePrev ∧
              entryPsl h t1.cap e2 (nextSlot t1.cap nxt) - 1 ≤
                entryPsl h t1.cap ePrev (prevSlot t1.cap nxt) + 1 := by
          intro e2 he2 hgt1
          rw [ht1_cap] at he2 hgt1 ⊢
          have hcap3 : 2 < t.cap := by
            have hlt := psl_lt t.cap (home h t.cap e2.key) (nextSlot t.cap nxt) hinv.capPos
            unfold entryPsl at hgt1; omega
          have hnn_lt : nextSlot t.cap nxt < t.cap := nextSlot_lt t.cap nxt hinv.capPos
          have hnn_ne_n : nextSlot t.cap nxt ≠ nxt :=
            nextSlot_ne_self t.cap nxt (by omega) hnxt_lt
          have hnn_ne_h : nextSlot t.cap nxt ≠ hole := by
            rw [← hprev_nxt]
            exact (prevSlot_ne_nextSlot t.cap nxt hcap3 hnxt_lt).symm
          rw [ht1_other _ hnn_ne_h hnn_ne_n] at he2
          rcases hinv.adjOthers _ hnn_lt hnn_ne_n e2 he2 (by omega) with
            ⟨ePrev, hPrevSlot, hPrevPsl⟩
          rw [prevSlot_nextSlot t.cap nxt hnxt_lt] at hPrevSlot hPrevPsl
          rw [hslot] at hPrevSlot
          injection hPrevSlot with heq; subst heq
          rw [hprev_nxt]
          exact ⟨e, ht1_hole, by omega⟩
        rcases hinv.otherEmp with ⟨emp, hemp_lt, hemp_ne_h, hemp_none, hemp_dist⟩
        have hemp_ne_n : emp ≠ nxt := by
          intro heq; subst heq; rw [hslot] at hemp_none; cases hemp_none
        have hemp_dist1 : psl t.cap nxt emp ≤ fuel := by
          rw [psl_from_nextSlot t.cap hole emp hinv.holeLt hemp_lt hemp_ne_h]
          omega
        have hinv1 : BackwardShiftInv h t1 nxt fuel := {
          capPos := hinv.capPos
          holeLt := hnxt_lt
          holeNone := ht1_nxt
          noDup := hnoDup1
          adjOthers := hadj1
          nextPrev := hnextPrev1
          otherEmp := ⟨emp, hemp_lt, hemp_ne_n,
                       by rw [ht1_other emp hemp_ne_h hemp_ne_n]; exact hemp_none,
                       hemp_dist1⟩
        }
        rcases ih t1 nxt hinv1 with ⟨hrh', hemp', hcont', hpsl'⟩
        refine ⟨hrh', hemp', ?_, ?_⟩
        · intro k v
          rw [hcont' k v]
          constructor
          · rintro ⟨j, hj, hjs⟩
            rw [ht1_cap] at hj
            have hjn : j ≠ nxt := by intro heq; subst j; rw [ht1_nxt] at hjs; cases hjs
            by_cases hjh : j = hole
            · subst j; rw [ht1_hole] at hjs; injection hjs with heq; subst heq
              exact ⟨nxt, hnxt_lt, hslot⟩
            · rw [ht1_other j hjh hjn] at hjs
              exact ⟨j, hj, hjs⟩
          · rintro ⟨j, hj, hjs⟩
            have hjh : j ≠ hole := by intro heq; subst j; rw [hinv.holeNone] at hjs; cases hjs
            by_cases hjn : j = nxt
            · subst j; rw [hslot] at hjs; injection hjs with heq; subst heq
              exact ⟨hole, hinv.holeLt, ht1_hole⟩
            · exact ⟨j, hj, by rw [ht1_other j hjh hjn]; exact hjs⟩
        · intro B hb
          apply hpsl' B
          intro j hj e' he'
          rw [ht1_cap] at hj ⊢
          have hjn : j ≠ nxt := by intro heq; subst j; rw [ht1_nxt] at he'; cases he'
          by_cases hjh : j = hole
          · subst j; rw [ht1_hole] at he'; injection he' with heq; subst heq
            have hle := hb nxt hnxt_lt e hslot
            omega
          · rw [ht1_other j hjh hjn] at he'
            exact hb j hj e' he'

/-- Master Tombstone-Free Backward-Shift Deletion Soundness Theorem:
    Under `RHInv h t` and `HasEmpty t` (load factor < 1):
    1. `RHInv h (delete h t k)` is preserved,
    2. `HasEmpty (delete h t k)` is preserved,
    3. `lookup h (delete h t k) k = none`,
    4. For every `k' ≠ k`, `lookup h (delete h t k) k' = lookup h t k'`,
    5. Uniform PSL bound is non-increasing: `PslBoundedBy h t B → PslBoundedBy h (delete h t k) B`. -/
theorem delete_sound (h : HashFn) (t : RHTable) (hinv : RHInv h t)
    (hemp : HasEmpty t) (k : Key) :
    RHInv h (delete h t k) ∧
    HasEmpty (delete h t k) ∧
    lookup h (delete h t k) k = none ∧
    (∀ k', k' ≠ k → lookup h (delete h t k) k' = lookup h t k') ∧
    (∀ B, PslBoundedBy h t B → PslBoundedBy h (delete h t k) B) := by
  unfold delete
  cases hfind : findSlot h t k with
  | none =>
    dsimp only
    have habs : KeyAbsent t k := (findSlot_none_iff_absent h t hinv k).mp hfind
    exact ⟨hinv, hemp, (lookup_none_iff_absent h t hinv k).mpr habs,
           fun _ _ => rfl, fun _ hb => hb⟩
  | some delIdx =>
    dsimp only
    rcases (findSlot_some_iff h t hinv k delIdx).mp hfind with ⟨hdel_lt, oldV, hdel_slot⟩
    let t0 := t.setSlot delIdx none
    rcases hemp with ⟨emp, hemp_lt, hemp_none⟩
    have hemp_ne : emp ≠ delIdx := by
      intro heq; subst heq; rw [hdel_slot] at hemp_none; cases hemp_none
    have hbs_inv : BackwardShiftInv h t0 delIdx t.cap := {
      capPos := hinv.capPos
      holeLt := hdel_lt
      holeNone := RHTable.setSlot_eq t delIdx none
      noDup := by
        intro i hi j hj e1 e2 h1 h2 hk
        simp only [t0, RHTable.setSlot_cap] at hi hj
        have hid : i ≠ delIdx := by intro heq; subst i; simp only [t0, RHTable.setSlot_eq] at h1; cases h1
        have hjd : j ≠ delIdx := by intro heq; subst j; simp only [t0, RHTable.setSlot_eq] at h2; cases h2
        simp only [t0] at h1 h2
        rw [RHTable.setSlot_ne t delIdx i _ hid] at h1
        rw [RHTable.setSlot_ne t delIdx j _ hjd] at h2
        exact hinv.noDup i hi j hj e1 e2 h1 h2 hk
      adjOthers := by
        intro i hi hine e he hpos
        simp only [t0, RHTable.setSlot_cap] at hi hine hpos ⊢
        by_cases hid : i = delIdx
        · subst i; simp only [t0, RHTable.setSlot_eq] at he; cases he
        · simp only [t0] at he
          rw [RHTable.setSlot_ne t delIdx i _ hid] at he
          rcases hinv.adjPsl i hi e he hpos with ⟨ePrev, hPrevSlot, hPrevPsl⟩
          have hp_ne : prevSlot t.cap i ≠ delIdx := by
            intro heq
            have h1 := nextSlot_prevSlot t.cap i hi
            rw [heq] at h1
            exact hine h1.symm
          refine ⟨ePrev, ?_, hPrevPsl⟩
          rw [RHTable.setSlot_ne t delIdx _ _ hp_ne]
          exact hPrevSlot
      nextPrev := by
        intro e he hgt1
        simp only [t0, RHTable.setSlot_cap] at he hgt1 ⊢
        have hcap3 : 2 < t.cap := by
          have hlt := psl_lt t.cap (home h t.cap e.key) (nextSlot t.cap delIdx) hinv.capPos
          unfold entryPsl at hgt1; omega
        have hn_lt : nextSlot t.cap delIdx < t.cap := nextSlot_lt t.cap delIdx hinv.capPos
        have hn_ne : nextSlot t.cap delIdx ≠ delIdx :=
          nextSlot_ne_self t.cap delIdx (by omega) hdel_lt
        rw [RHTable.setSlot_ne t delIdx _ _ hn_ne] at he
        rcases hinv.adjPsl _ hn_lt e he (by omega) with ⟨ePrev, hPrevSlot, hPrevPsl⟩
        rw [prevSlot_nextSlot t.cap delIdx hdel_lt] at hPrevSlot hPrevPsl
        rw [hdel_slot] at hPrevSlot
        injection hPrevSlot with heq; subst heq
        have hdel_pos : 0 < entryPsl h t.cap ⟨k, oldV⟩ delIdx := by omega
        rcases hinv.adjPsl delIdx hdel_lt ⟨k, oldV⟩ hdel_slot hdel_pos with
          ⟨ePrev2, hPrevSlot2, hPrevPsl2⟩
        have hp_ne : prevSlot t.cap delIdx ≠ delIdx :=
          prevSlot_ne_self t.cap delIdx (by omega) hdel_lt
        refine ⟨ePrev2, ?_, by omega⟩
        rw [RHTable.setSlot_ne t delIdx _ _ hp_ne]
        exact hPrevSlot2
      otherEmp := ⟨emp, hemp_lt, hemp_ne,
                   by simp only [t0]; rw [RHTable.setSlot_ne t delIdx emp _ hemp_ne]; exact hemp_none,
                   Nat.le_of_lt (psl_lt t.cap delIdx emp hinv.capPos)⟩
    }
    rcases backwardShift_sound h t.cap t0 delIdx hbs_inv with ⟨hrh', hemp', hcont', hpsl'⟩
    refine ⟨hrh', hemp', ?_, ?_, ?_⟩
    · refine (lookup_none_iff_absent h _ hrh' k).mpr ?_
      intro j hj e' he' hkeq
      cases e' with
      | mk ek' ev' =>
        simp only at hkeq; subst hkeq
        rcases (hcont' ek' ev').mp ⟨j, hj, he'⟩ with ⟨j0, hj0, hjs0⟩
        simp only [t0, RHTable.setSlot_cap] at hj0
        have hjd : j0 ≠ delIdx := by
          intro heq; subst j0; simp only [t0, RHTable.setSlot_eq] at hjs0; cases hjs0
        simp only [t0] at hjs0
        rw [RHTable.setSlot_ne t delIdx j0 _ hjd] at hjs0
        exact hjd (hinv.noDup j0 hj0 delIdx hdel_lt ⟨ek', ev'⟩ ⟨ek', oldV⟩ hjs0 hdel_slot rfl)
    · intro k' hne
      cases hres : lookup h t k' with
      | some v' =>
        rcases (lookup_some_iff_contains h t hinv k' v').mp hres with ⟨j, hj, hjs⟩
        have hjd : j ≠ delIdx := by
          intro heq; subst j; rw [hdel_slot] at hjs
          injection hjs with h1; injection h1 with hk1 _; exact hne hk1.symm
        have hc0 : Contains t0 k' v' :=
          ⟨j, hj, by simp only [t0]; rw [RHTable.setSlot_ne t delIdx j _ hjd]; exact hjs⟩
        exact (lookup_some_iff_contains h _ hrh' k' v').mpr ((hcont' k' v').mpr hc0)
      | none =>
        have habs := (lookup_none_iff_absent h t hinv k').mp hres
        refine (lookup_none_iff_absent h _ hrh' k').mpr ?_
        intro j hj e' he' hk'
        cases e' with
        | mk ek' ev' =>
          simp only at hk'; subst hk'
          rcases (hcont' ek' ev').mp ⟨j, hj, he'⟩ with ⟨j0, hj0, hjs0⟩
          simp only [t0, RHTable.setSlot_cap] at hj0
          have hjd : j0 ≠ delIdx := by
            intro heq; subst j0; simp only [t0, RHTable.setSlot_eq] at hjs0; cases hjs0
          change (t.setSlot delIdx none).slots j0 = some ⟨ek', ev'⟩ at hjs0
          rw [RHTable.setSlot_ne t delIdx j0 _ hjd] at hjs0
          exact habs j0 hj0 ⟨ek', ev'⟩ hjs0 rfl
    · intro B hb
      apply hpsl' B
      intro j hj e' he'
      simp only [t0, RHTable.setSlot_cap] at hj ⊢
      have hjd : j ≠ delIdx := by
        intro heq; subst j; simp only [t0, RHTable.setSlot_eq] at he'; cases he'
      change (t.setSlot delIdx none).slots j = some e' at he'
      rw [RHTable.setSlot_ne t delIdx j _ hjd] at he'
      exact hb j hj e' he'

-- ============================================================================
-- Part 6: Constructive Negative-Control Counterexamples (4 Guards Necessary)
-- ============================================================================

/-- Identity hash function for concrete negative-control tests (`home k = k % cap`). -/
def idHash : HashFn := fun k => k

/-- Buggy deletion 1: naive tombstone-free clear without backward shifting. -/
def buggyNaiveDelete (h : HashFn) (t : RHTable) (k : Key) : RHTable :=
  match findSlot h t k with
  | none => t
  | some delIdx => t.setSlot delIdx none

/-- Negative Control 1: Clearing a slot without backward shifting breaks lookup
    for a surviving colliding key AND violates `AdjPslBound`.
    Meanwhile, verified `delete` with backward shift preserves both. -/
theorem neg_ctrl_1_naive_delete_without_backward_shift_loses_key :
    let t0 := RHTable.empty 4
    let t1 := insert idHash t0 0 100
    let t2 := insert idHash t1 4 200
    let tBuggy := buggyNaiveDelete idHash t2 0
    let tFixed := delete idHash t2 0
    -- Key 4 is still physically stored in slot 1 of `tBuggy`...
    tBuggy.slots 1 = some ⟨4, 200⟩ ∧
    -- ...yet `lookup` silently returns `none` (broken probe chain)!
    lookup idHash tBuggy 4 = none ∧
    -- And `AdjPslBound` is violated on `tBuggy`.
    ¬ AdjPslBound idHash tBuggy ∧
    -- Verified `delete` shifts key 4 to slot 0 and lookup succeeds.
    tFixed.slots 0 = some ⟨4, 200⟩ ∧
    lookup idHash tFixed 4 = some 200 := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  intro hadj
  have hslot : (buggyNaiveDelete idHash (insert idHash (insert idHash (RHTable.empty 4) 0 100) 4 200) 0).slots 1 =
      some ⟨4, 200⟩ := by decide
  have hpos : 0 < entryPsl idHash 4 ⟨4, 200⟩ 1 := by decide
  rcases hadj 1 (by decide) ⟨4, 200⟩ hslot hpos with ⟨ePrev, hPrevSlot, _⟩
  have hnone : (buggyNaiveDelete idHash (insert idHash (insert idHash (RHTable.empty 4) 0 100) 4 200) 0).slots 0 =
      none := by decide
  change (buggyNaiveDelete idHash (insert idHash (insert idHash (RHTable.empty 4) 0 100) 4 200) 0).slots 0 =
      some ePrev at hPrevSlot
  rw [hnone] at hPrevSlot
  cases hPrevSlot

/-- Buggy deletion 2: backward-shifting even when `entryPsl == 0` (shifts an entry past its home!). -/
def buggyShiftPastHome (t : RHTable) (hole : Nat) : Nat → RHTable
  | 0 => t
  | fuel + 1 =>
    let nxt := nextSlot t.cap hole
    match t.slots nxt with
    | none => t
    | some e =>
      -- BUG: missing `if entryPsl h t.cap e nxt == 0 then t` guard!
      let t' := (t.setSlot hole (some e)).setSlot nxt none
      buggyShiftPastHome t' nxt fuel

def buggyDeletePastHome (h : HashFn) (t : RHTable) (k : Key) : RHTable :=
  match findSlot h t k with
  | none => t
  | some delIdx => buggyShiftPastHome (t.setSlot delIdx none) delIdx t.cap

/-- Negative Control 2: Over-shifting a `psl = 0` entry past its home bucket breaks
    lookup for that entry (`lookup` starts at home 1, hits `none`, and misses key 1
    even though key 1 was shifted backward into slot 0). -/
theorem neg_ctrl_2_over_shifting_psl_zero_breaks_lookup :
    let t0 := RHTable.empty 4
    let t1 := insert idHash t0 0 10
    let t2 := insert idHash t1 1 20
    let tBuggy := buggyDeletePastHome idHash t2 0
    let tFixed := delete idHash t2 0
    -- Key 1 was wrongly shifted into slot 0 (wrapped PSL = 3!) and lookup loses it:
    tBuggy.slots 0 = some ⟨1, 20⟩ ∧
    lookup idHash tBuggy 1 = none ∧
    ¬ AdjPslBound idHash tBuggy ∧
    -- Verified `delete` stops at `psl = 0`, leaving key 1 at slot 1:
    tFixed.slots 1 = some ⟨1, 20⟩ ∧
    lookup idHash tFixed 1 = some 20 := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  intro hadj
  have hslot : (buggyDeletePastHome idHash (insert idHash (insert idHash (RHTable.empty 4) 0 10) 1 20) 0).slots 0 =
      some ⟨1, 20⟩ := by decide
  have hpos : 0 < entryPsl idHash 4 ⟨1, 20⟩ 0 := by decide
  rcases hadj 0 (by decide) ⟨1, 20⟩ hslot hpos with ⟨ePrev, hPrevSlot, _⟩
  have hnone : (buggyDeletePastHome idHash (insert idHash (insert idHash (RHTable.empty 4) 0 10) 1 20) 0).slots 3 =
      none := by decide
  change (buggyDeletePastHome idHash (insert idHash (insert idHash (RHTable.empty 4) 0 10) 1 20) 0).slots 3 =
      some ePrev at hPrevSlot
  rw [hnone] at hPrevSlot
  cases hPrevSlot

/-- Unordered linear-probing table (no Robin Hood swap):
    slot 0 = (0, 10) [psl 0], slot 1 = (1, 20) [psl 0], slot 2 = (4, 30) [psl 2]. -/
def nonRobinHoodTable : RHTable :=
  (((RHTable.empty 4).setSlot 0 (some ⟨0, 10⟩)).setSlot 1 (some ⟨1, 20⟩)).setSlot 2 (some ⟨4, 30⟩)

/-- Negative Control 3: Without Robin Hood swapping, a valid linear-probing table
    violates `AdjPslBound` at slot 2 (`psl 2 > psl 0 + 1`), causing early-exit Robin Hood
    `lookup` for key 4 to abort at slot 1 and return `none` even though key 4 is at slot 2!
    Meanwhile, verified Robin Hood `insert` swaps key 4 into slot 1 and key 1 into slot 2,
    so `lookup` finds all three keys. -/
theorem neg_ctrl_3_missing_robin_hood_swap_breaks_early_exit_lookup :
    let tRH := insert idHash (insert idHash (insert idHash (RHTable.empty 4) 0 10) 1 20) 4 30
    nonRobinHoodTable.slots 2 = some ⟨4, 30⟩ ∧
    lookup idHash nonRobinHoodTable 4 = none ∧
    ¬ AdjPslBound idHash nonRobinHoodTable ∧
    tRH.slots 1 = some ⟨4, 30⟩ ∧
    tRH.slots 2 = some ⟨1, 20⟩ ∧
    lookup idHash tRH 0 = some 10 ∧
    lookup idHash tRH 1 = some 20 ∧
    lookup idHash tRH 4 = some 30 := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide, by decide⟩
  intro hadj
  have hslot : nonRobinHoodTable.slots 2 = some ⟨4, 30⟩ := by decide
  have hpos : 0 < entryPsl idHash 4 ⟨4, 30⟩ 2 := by decide
  rcases hadj 2 (by decide) ⟨4, 30⟩ hslot hpos with ⟨ePrev, hPrevSlot, hPrevPsl⟩
  have h1 : nonRobinHoodTable.slots 1 = some ⟨1, 20⟩ := by decide
  change nonRobinHoodTable.slots 1 = some ePrev at hPrevSlot
  rw [h1] at hPrevSlot
  injection hPrevSlot with heq; subst heq
  have h2 : entryPsl idHash 4 ⟨4, 30⟩ 2 = 2 := by decide
  have h3 : entryPsl idHash 4 ⟨1, 20⟩ 1 = 0 := by decide
  change entryPsl idHash 4 ⟨4, 30⟩ 2 ≤ entryPsl idHash 4 ⟨1, 20⟩ 1 + 1 at hPrevPsl
  omega

/-- Negative Control 4 (Pigeonhole Refutation for Full Table `¬ HasEmpty t`):
    No table of capacity 2 can simultaneously contain 3 distinct keys (0, 1, 2),
    proving the `HasEmpty t ∨ KeyPresent t k` load-factor precondition of `insert_sound`
    is mathematically necessary. -/
theorem neg_ctrl_4_full_table_pigeonhole_refutation :
    (∀ t : RHTable, t.cap = 2 →
      ¬ (Contains t 0 10 ∧ Contains t 1 20 ∧ Contains t 2 30)) ∧
    (let tFull := insert idHash (insert idHash (RHTable.empty 2) 0 10) 1 20
     ¬ HasEmpty tFull ∧
     lookup idHash tFull 1 = some 20 ∧
     lookup idHash (insert idHash tFull 2 30) 1 = none) := by
  constructor
  · intro t hcap ⟨⟨i0, hi0, hs0⟩, ⟨i1, hi1, hs1⟩, ⟨i2, hi2, hs2⟩⟩
    rw [hcap] at hi0 hi1 hi2
    have h01 : i0 ≠ i1 := by
      intro heq; subst heq; rw [hs0] at hs1; cases hs1
    have h02 : i0 ≠ i2 := by
      intro heq; subst heq; rw [hs0] at hs2; cases hs2
    have h12 : i1 ≠ i2 := by
      intro heq; subst heq; rw [hs1] at hs2; cases hs2
    omega
  · refine ⟨?_, by decide, by decide⟩
    rintro ⟨i, hi, hnone⟩
    have hi2 : i < 2 := hi
    have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with rfl | rfl
    · have h0 : (insert idHash (insert idHash (RHTable.empty 2) 0 10) 1 20).slots 0 =
          some ⟨0, 10⟩ := by decide
      rw [h0] at hnone; cases hnone
    · have h1 : (insert idHash (insert idHash (RHTable.empty 2) 0 10) 1 20).slots 1 =
          some ⟨1, 20⟩ := by decide
      rw [h1] at hnone; cases hnone

-- ============================================================================
-- Part 7: Executable Kernel-Checked Witnesses & Master Soundness Theorem
-- ============================================================================

/-- Executable end-to-end witness: colliding inserts, Robin Hood swaps, update in place,
    backward-shift delete, and probe-count bound verification on a capacity-8 table. -/
theorem executable_end_to_end_witness :
    let t0 := RHTable.empty 8
    let t1 := insert idHash t0 0 10
    let t2 := insert idHash t1 8 20
    let t3 := insert idHash t2 1 30
    let t4 := insert idHash t3 16 40
    let t5 := insert idHash t4 8 25
    let t6 := delete idHash t5 0
    -- All keys present after colliding inserts + update
    lookup idHash t5 0 = some 10 ∧
    lookup idHash t5 8 = some 25 ∧
    lookup idHash t5 1 = some 30 ∧
    lookup idHash t5 16 = some 40 ∧
    -- After deleting key 0, backward shift preserves 8, 1, 16 and removes 0
    lookup idHash t6 0 = none ∧
    lookup idHash t6 8 = some 25 ∧
    lookup idHash t6 1 = some 30 ∧
    lookup idHash t6 16 = some 40 ∧
    -- Early-exit probe count on absent key 24 (home 0) is strictly bounded (≤ 4)
    lookupProbes idHash t6 24 ≤ 4 := by
  decide

/-- Master Soundness Theorem combining:
    (1) Local `AdjPslBound` → Global Robin Hood probe-chain contiguity & PSL ordering,
    (2) Early-exit Robin Hood lookup soundness (`lookup = some v ↔ Contains` and `none ↔ KeyAbsent`),
    (3) Uniform Robin Hood probe-count bound (`PslBoundedBy B → lookupProbes ≤ B + 2`),
    (4) Robin Hood swap-insert invariant preservation & functional soundness,
    (5) Tombstone-free backward-shift deletion invariant preservation, `HasEmpty` preservation,
        functional soundness, and uniform PSL bound non-increase,
    (6) All 4 constructive negative-control counterexamples & executable end-to-end witness. -/
theorem robin_hood_hash_table_probe_bound_master_sound :
    -- (1) Global probe-chain invariant & contiguity from local `AdjPslBound`
    (∀ h t, RHInv h t → ∀ i < t.cap, ∀ e, t.slots i = some e →
      ∀ s ≤ entryPsl h t.cap e i,
        ∃ e', t.slots (slotAt t.cap (home h t.cap e.key) s) = some e' ∧
          s ≤ entryPsl h t.cap e' (slotAt t.cap (home h t.cap e.key) s)) ∧
    -- (2) Early-exit lookup soundness (hit & miss iff characterizations)
    (∀ h t, RHInv h t →
      (∀ k v, lookup h t k = some v ↔ Contains t k v) ∧
      (∀ k, lookup h t k = none ↔ KeyAbsent t k)) ∧
    -- (3) Uniform Robin Hood probe-count bound independent of table capacity
    (∀ h t B, 0 < t.cap → PslBoundedBy h t B → ∀ k, lookupProbes h t k ≤ B + 2) ∧
    -- (4) Robin Hood swap-insert soundness
    (∀ h t, RHInv h t → ∀ k v, (HasEmpty t ∨ KeyPresent t k) →
      RHInv h (insert h t k v) ∧
      lookup h (insert h t k v) k = some v ∧
      (∀ k', k' ≠ k → lookup h (insert h t k v) k' = lookup h t k')) ∧
    -- (5) Tombstone-free backward-shift deletion soundness & PSL non-increase
    (∀ h t, RHInv h t → HasEmpty t → ∀ k,
      RHInv h (delete h t k) ∧
      HasEmpty (delete h t k) ∧
      lookup h (delete h t k) k = none ∧
      (∀ k', k' ≠ k → lookup h (delete h t k) k' = lookup h t k') ∧
      (∀ B, PslBoundedBy h t B → PslBoundedBy h (delete h t k) B)) ∧
    -- (6) Four constructive negative-control counterexamples & executable witness
    ((let t2 := insert idHash (insert idHash (RHTable.empty 4) 0 100) 4 200
      lookup idHash (buggyNaiveDelete idHash t2 0) 4 = none ∧
      lookup idHash (delete idHash t2 0) 4 = some 200) ∧
     (let t2 := insert idHash (insert idHash (RHTable.empty 4) 0 10) 1 20
      lookup idHash (buggyDeletePastHome idHash t2 0) 1 = none ∧
      lookup idHash (delete idHash t2 0) 1 = some 20) ∧
     (lookup idHash nonRobinHoodTable 4 = none ∧
      ¬ AdjPslBound idHash nonRobinHoodTable) ∧
     (∀ t : RHTable, t.cap = 2 →
      ¬ (Contains t 0 10 ∧ Contains t 1 20 ∧ Contains t 2 30)) ∧
     (let t6 := delete idHash
        (insert idHash (insert idHash (insert idHash (insert idHash (insert idHash (RHTable.empty 8)
          0 10) 8 20) 1 30) 16 40) 8 25) 0
      lookup idHash t6 0 = none ∧
      lookup idHash t6 8 = some 25 ∧
      lookup idHash t6 16 = some 40 ∧
      lookupProbes idHash t6 24 ≤ 4)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h t hinv i hi e hslot s hs =>
      rhInv_probe_chain_invariant h t hinv i hi e hslot s hs
  · exact fun h t hinv =>
      ⟨lookup_some_iff_contains h t hinv, lookup_none_iff_absent h t hinv⟩
  · exact lookup_probes_le_psl_bound
  · exact insert_sound
  · exact delete_sound
  · refine ⟨⟨neg_ctrl_1_naive_delete_without_backward_shift_loses_key.2.1,
             neg_ctrl_1_naive_delete_without_backward_shift_loses_key.2.2.2.2⟩,
            ⟨neg_ctrl_2_over_shifting_psl_zero_breaks_lookup.2.1,
             neg_ctrl_2_over_shifting_psl_zero_breaks_lookup.2.2.2.2⟩,
            ⟨neg_ctrl_3_missing_robin_hood_swap_breaks_early_exit_lookup.2.1,
             neg_ctrl_3_missing_robin_hood_swap_breaks_early_exit_lookup.2.2.1⟩,
            neg_ctrl_4_full_table_pigeonhole_refutation.1,
            ⟨executable_end_to_end_witness.2.2.2.2.1,
             executable_end_to_end_witness.2.2.2.2.2.1,
             executable_end_to_end_witness.2.2.2.2.2.2.2.1,
             executable_end_to_end_witness.2.2.2.2.2.2.2.2⟩⟩

end ZedVerify.RobinHoodHashTableProbeBoundSound

#print axioms ZedVerify.RobinHoodHashTableProbeBoundSound.robin_hood_hash_table_probe_bound_master_sound
