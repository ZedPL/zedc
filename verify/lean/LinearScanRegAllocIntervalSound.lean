/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Linear-Scan Register Allocation: Live-Interval Splitting, Spill-Slot
  Disjointness & Caller/Callee-Save Preservation
  Repository: ZedPL/zedc
  Module: verify/lean/LinearScanRegAllocIntervalSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`)
  formal verification covering:
    Part 1 — Program Points, Live Intervals, Overlap & Call-Crossing Semantics
    Part 2 — Live-Interval Splitting (2-Way Split & 3-Way Call-Boundary Split)
    Part 3 — Spill-Slot Recycling Allocator & Pairwise Spill-Slot Disjointness
    Part 4 — Linear-Scan Register Allocator (`lsraStep`, `runLsra`) & Global Invariants
    Part 5 — Machine Operational Semantics, Call Clobbering, Co-Live Non-Interference
             & Callee-Save Prologue/Epilogue Frame Preservation
    Part 6 — Constructive Negative-Control Counterexamples (5 guards proven necessary)
    Part 7 — Executable Kernel-Checked Witnesses & Master Soundness Theorem

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/LinearScanRegAllocIntervalSound.lean
-/

namespace ZedVerify.LinearScanRegAllocIntervalSound

-- ============================================================================
-- Part 1: Program Points, Live Intervals, Overlap & Call-Crossing Semantics
-- ============================================================================

abbrev VReg := Nat
abbrev PReg := Nat
abbrev SpillSlot := Nat
abbrev ProgPt := Nat
abbrev Val := Int

/-- ABI calling-convention register class. -/
inductive RegClass where
  | callerSaved
  | calleeSaved
  deriving DecidableEq, Repr

/-- Target ABI specification for linear-scan allocation. -/
structure AbiSpec where
  allocRegs : List PReg
  regClass  : PReg → RegClass

def AbiSpec.isCalleeSaved (abi : AbiSpec) (r : PReg) : Bool :=
  abi.regClass r == .calleeSaved

def AbiSpec.isCallerSaved (abi : AbiSpec) (r : PReg) : Bool :=
  abi.regClass r == .callerSaved

/-- Allocated storage location for a live interval: physical register or spill slot. -/
inductive Loc where
  | reg (r : PReg)
  | spill (s : SpillSlot)
  deriving DecidableEq, Repr

/-- Closed live interval `[startPt, endPt]` for virtual register `vreg`. -/
structure LiveInterval where
  vreg    : VReg
  startPt : ProgPt
  endPt   : ProgPt
  deriving DecidableEq, Repr

/-- A live interval is well-formed when `startPt ≤ endPt`. -/
def LiveInterval.WellFormed (iv : LiveInterval) : Prop :=
  iv.startPt ≤ iv.endPt

/-- Program point `p` lies inside the closed interval `[startPt, endPt]`. -/
def LiveInterval.covers (iv : LiveInterval) (p : ProgPt) : Prop :=
  iv.startPt ≤ p ∧ p ≤ iv.endPt

/-- Decidable point-coverage check. -/
def LiveInterval.coversB (iv : LiveInterval) (p : ProgPt) : Bool :=
  decide (iv.startPt ≤ p) && decide (p ≤ iv.endPt)

/-- Two closed intervals overlap iff their endpoints intersect. -/
def LiveInterval.overlaps (a b : LiveInterval) : Prop :=
  a.startPt ≤ b.endPt ∧ b.startPt ≤ a.endPt

/-- Decidable interval-overlap check. -/
def LiveInterval.overlapsB (a b : LiveInterval) : Bool :=
  decide (a.startPt ≤ b.endPt) && decide (b.startPt ≤ a.endPt)

/-- An interval strictly crosses a call site `c` when it is live both before and after `c`. -/
def LiveInterval.crossesCall (iv : LiveInterval) (c : ProgPt) : Prop :=
  iv.startPt < c ∧ c < iv.endPt

/-- Decidable single call-crossing check. -/
def LiveInterval.crossesCallB (iv : LiveInterval) (c : ProgPt) : Bool :=
  decide (iv.startPt < c) && decide (c < iv.endPt)

/-- Interval crosses at least one call site in `calls`. -/
def LiveInterval.crossesAnyCall (calls : List ProgPt) (iv : LiveInterval) : Prop :=
  ∃ c ∈ calls, iv.crossesCall c

/-- Decidable check for crossing any call in `calls`. -/
def LiveInterval.crossesAnyCallB (calls : List ProgPt) (iv : LiveInterval) : Bool :=
  calls.any (fun c => iv.crossesCallB c)

theorem coversB_eq_true (iv : LiveInterval) (p : ProgPt) :
    iv.coversB p = true ↔ iv.covers p := by
  simp [LiveInterval.coversB, LiveInterval.covers]

theorem overlapsB_eq_true (a b : LiveInterval) :
    a.overlapsB b = true ↔ a.overlaps b := by
  simp [LiveInterval.overlapsB, LiveInterval.overlaps]

theorem overlapsB_eq_false (a b : LiveInterval) :
    a.overlapsB b = false ↔ ¬ a.overlaps b := by
  constructor
  · intro h hov
    have ht : a.overlapsB b = true := (overlapsB_eq_true a b).2 hov
    rw [h] at ht
    cases ht
  · intro hnot
    cases hb : a.overlapsB b with
    | false => rfl
    | true => exact False.elim (hnot ((overlapsB_eq_true a b).1 hb))

theorem crossesCallB_eq_true (iv : LiveInterval) (c : ProgPt) :
    iv.crossesCallB c = true ↔ iv.crossesCall c := by
  simp [LiveInterval.crossesCallB, LiveInterval.crossesCall]

theorem crossesAnyCallB_eq_true (calls : List ProgPt) (iv : LiveInterval) :
    iv.crossesAnyCallB calls = true ↔ iv.crossesAnyCall calls := by
  simp [LiveInterval.crossesAnyCallB, LiveInterval.crossesAnyCall, crossesCallB_eq_true]

theorem crossesAnyCallB_eq_false (calls : List ProgPt) (iv : LiveInterval) :
    iv.crossesAnyCallB calls = false ↔ ¬ iv.crossesAnyCall calls := by
  constructor
  · intro h hc
    have ht : iv.crossesAnyCallB calls = true := (crossesAnyCallB_eq_true calls iv).2 hc
    rw [h] at ht
    cases ht
  · intro hnot
    cases hb : iv.crossesAnyCallB calls with
    | false => rfl
    | true => exact False.elim (hnot ((crossesAnyCallB_eq_true calls iv).1 hb))

theorem overlaps_symm {a b : LiveInterval} (h : a.overlaps b) : b.overlaps a :=
  ⟨h.2, h.1⟩

theorem not_overlaps_symm {a b : LiveInterval} (h : ¬ a.overlaps b) : ¬ b.overlaps a :=
  fun hba => h (overlaps_symm hba)

theorem not_overlaps_of_end_lt_start {a b : LiveInterval} (h : a.endPt < b.startPt) :
    ¬ a.overlaps b := by
  intro hov
  exact Nat.not_le_of_gt h hov.2

/-- Fundamental characterization: well-formed intervals overlap iff they share a program point. -/
theorem overlaps_iff_exists_point {a b : LiveInterval}
    (ha : a.WellFormed) (hb : b.WellFormed) :
    a.overlaps b ↔ ∃ p, a.covers p ∧ b.covers p := by
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨max a.startPt b.startPt, ?_, ?_⟩
    · refine ⟨Nat.le_max_left _ _, ?_⟩
      exact Nat.max_le.2 ⟨ha, h2⟩
    · refine ⟨Nat.le_max_right _ _, ?_⟩
      exact Nat.max_le.2 ⟨h1, hb⟩
  · intro ⟨p, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
    exact ⟨Nat.le_trans ha1 hb2, Nat.le_trans hb1 ha2⟩

-- ============================================================================
-- Part 2: Live-Interval Splitting (2-Way Split & 3-Way Call-Boundary Split)
-- ============================================================================

/-- Result of a 2-way live-interval split at cut point `k`: `[start, k]` and `[k+1, end]`. -/
structure SplitPair where
  left  : LiveInterval
  right : LiveInterval
  deriving DecidableEq, Repr

/-- Split `iv` into `[iv.startPt, k]` and `[k + 1, iv.endPt]`. -/
def splitAt (iv : LiveInterval) (k : ProgPt) : SplitPair :=
  { left  := { vreg := iv.vreg, startPt := iv.startPt, endPt := k }
    right := { vreg := iv.vreg, startPt := k + 1, endPt := iv.endPt } }

theorem splitAt_wellFormed (iv : LiveInterval) (k : ProgPt)
    (h1 : iv.startPt ≤ k) (h2 : k < iv.endPt) :
    (splitAt iv k).left.WellFormed ∧ (splitAt iv k).right.WellFormed := by
  exact ⟨h1, h2⟩

theorem splitAt_disjoint (iv : LiveInterval) (k : ProgPt) :
    ¬ (splitAt iv k).left.overlaps (splitAt iv k).right := by
  exact not_overlaps_of_end_lt_start (Nat.lt_succ_self k)

theorem splitAt_covers_partition (iv : LiveInterval) (k : ProgPt)
    (h1 : iv.startPt ≤ k) (h2 : k < iv.endPt) (p : ProgPt) :
    iv.covers p ↔ (splitAt iv k).left.covers p ∨ (splitAt iv k).right.covers p := by
  simp only [splitAt, LiveInterval.covers]
  constructor
  · intro ⟨hs, he⟩
    by_cases hpk : p ≤ k
    · exact Or.inl ⟨hs, hpk⟩
    · exact Or.inr ⟨Nat.lt_of_not_ge hpk, he⟩
  · intro h
    cases h with
    | inl hl => exact ⟨hl.1, Nat.le_trans hl.2 (Nat.le_of_lt h2)⟩
    | inr hr => exact ⟨Nat.le_trans h1 (Nat.le_trans (Nat.le_succ k) hr.1), hr.2⟩

theorem splitAt_no_new_overlap (iv other : LiveInterval) (k : ProgPt)
    (h1 : iv.startPt ≤ k) (h2 : k < iv.endPt) :
    ((splitAt iv k).left.overlaps other ∨ (splitAt iv k).right.overlaps other) →
    iv.overlaps other := by
  intro h
  cases h with
  | inl hl =>
      exact ⟨hl.1, Nat.le_trans hl.2 (Nat.le_of_lt h2)⟩
  | inr hr =>
      exact ⟨Nat.le_trans h1 (Nat.le_trans (Nat.le_succ k) hr.1), hr.2⟩

/-- Result of a 3-way call-boundary split around call site `c`:
    - `pre`    = `[start, c - 1]` (caller-saved eligible before call)
    - `bridge` = `[c, c]` (held in spill slot or callee-saved reg across call)
    - `post`   = `[c + 1, end]` (caller-saved eligible after call) -/
structure CallSplitTriple where
  pre    : LiveInterval
  bridge : LiveInterval
  post   : LiveInterval
  deriving DecidableEq, Repr

def splitAroundCall (iv : LiveInterval) (c : ProgPt) : CallSplitTriple :=
  { pre    := { vreg := iv.vreg, startPt := iv.startPt, endPt := c - 1 }
    bridge := { vreg := iv.vreg, startPt := c, endPt := c }
    post   := { vreg := iv.vreg, startPt := c + 1, endPt := iv.endPt } }

theorem splitAroundCall_wellFormed (iv : LiveInterval) (c : ProgPt)
    (hc : iv.crossesCall c) :
    let sp := splitAroundCall iv c
    sp.pre.WellFormed ∧ sp.bridge.WellFormed ∧ sp.post.WellFormed := by
  rcases hc with ⟨h1, h2⟩
  refine ⟨?_, Nat.le_refl c, h2⟩
  exact Nat.le_sub_one_of_lt h1

theorem splitAroundCall_pairwise_disjoint (iv : LiveInterval) (c : ProgPt)
    (hc : iv.crossesCall c) :
    let sp := splitAroundCall iv c
    ¬ sp.pre.overlaps sp.bridge ∧
    ¬ sp.bridge.overlaps sp.post ∧
    ¬ sp.pre.overlaps sp.post := by
  have hcpos : 0 < c := Nat.lt_of_le_of_lt (Nat.zero_le _) hc.1
  have hcm1 : c - 1 < c := Nat.sub_lt hcpos (by decide)
  refine ⟨?_, ?_, ?_⟩
  · exact not_overlaps_of_end_lt_start hcm1
  · exact not_overlaps_of_end_lt_start (Nat.lt_succ_self c)
  · exact not_overlaps_of_end_lt_start (Nat.lt_trans hcm1 (Nat.lt_succ_self c))

theorem splitAroundCall_covers_partition (iv : LiveInterval) (c : ProgPt)
    (hc : iv.crossesCall c) (p : ProgPt) :
    let sp := splitAroundCall iv c
    iv.covers p ↔ sp.pre.covers p ∨ sp.bridge.covers p ∨ sp.post.covers p := by
  rcases hc with ⟨h1, h2⟩
  have h1le : iv.startPt ≤ c - 1 := Nat.le_sub_one_of_lt h1
  have hcle : c - 1 ≤ iv.endPt := Nat.le_trans (Nat.sub_le c 1) (Nat.le_of_lt h2)
  simp only [splitAroundCall, LiveInterval.covers]
  constructor
  · intro ⟨hs, he⟩
    by_cases hlt : p < c
    · exact Or.inl ⟨hs, Nat.le_sub_one_of_lt hlt⟩
    · by_cases heq : p = c
      · subst heq
        exact Or.inr (Or.inl ⟨Nat.le_refl p, Nat.le_refl p⟩)
      · have hgt : c < p := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
        exact Or.inr (Or.inr ⟨hgt, he⟩)
  · intro h
    cases h with
    | inl hpre => exact ⟨hpre.1, Nat.le_trans hpre.2 hcle⟩
    | inr hrest =>
      cases hrest with
      | inl hbr =>
          exact ⟨Nat.le_trans (Nat.le_of_lt h1) hbr.1, Nat.le_trans hbr.2 (Nat.le_of_lt h2)⟩
      | inr hpost =>
          exact ⟨Nat.le_trans (Nat.le_of_lt h1) (Nat.le_trans (Nat.le_succ c) hpost.1), hpost.2⟩

/-- Splitting around call `c` eliminates call-crossing of `c` from all three fragments. -/
theorem splitAroundCall_no_fragment_crosses_c (iv : LiveInterval) (c : ProgPt) :
    let sp := splitAroundCall iv c
    ¬ sp.pre.crossesCall c ∧ ¬ sp.bridge.crossesCall c ∧ ¬ sp.post.crossesCall c := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨_, h2⟩
    exact Nat.not_lt_of_ge (Nat.sub_le c 1) h2
  · intro ⟨h1, _⟩
    exact Nat.lt_irrefl c h1
  · intro ⟨h1, _⟩
    exact Nat.not_lt_of_ge (Nat.le_succ c) h1

/-- The point-bridge `[c, c]` never crosses any call site at all. -/
theorem splitAroundCall_bridge_crosses_no_call (iv : LiveInterval) (c c' : ProgPt) :
    ¬ (splitAroundCall iv c).bridge.crossesCall c' := by
  intro ⟨h1, h2⟩
  exact Nat.lt_irrefl c (Nat.lt_trans h1 h2)

-- ============================================================================
-- Part 3: Spill-Slot Recycling Allocator & Pairwise Spill-Slot Disjointness
-- ============================================================================

/-- Record of a spilled interval and its assigned stack spill slot. -/
structure SpillEntry where
  iv   : LiveInterval
  slot : SpillSlot
  deriving DecidableEq, Repr

/-- Pairwise disjointness invariant on a list of spill entries:
    any two distinct entries sharing a spill slot have non-overlapping live intervals. -/
def SpillDisjoint (spills : List SpillEntry) : Prop :=
  ∀ (i j : Nat) (hi : i < spills.length) (hj : j < spills.length),
    i ≠ j → (spills[i]'hi).slot = (spills[j]'hj).slot →
    ¬ (spills[i]'hi).iv.overlaps (spills[j]'hj).iv

/-- All spill slots in `spills` are strictly below `nextSpill`. -/
def SpillBounds (spills : List SpillEntry) (nextSpill : SpillSlot) : Prop :=
  ∀ e ∈ spills, e.slot < nextSpill

/-- Check whether slot `s` is free (non-overlapping with all existing entries using `s`). -/
def spillSlotFreeB (spills : List SpillEntry) (iv : LiveInterval) (s : SpillSlot) : Bool :=
  spills.all (fun e => (e.slot != s) || !(e.iv.overlapsB iv))

theorem spillSlotFreeB_sound (spills : List SpillEntry) (iv : LiveInterval) (s : SpillSlot)
    (h : spillSlotFreeB spills iv s = true) :
    ∀ e ∈ spills, e.slot = s → ¬ e.iv.overlaps iv := by
  intro e hmem hslot
  unfold spillSlotFreeB at h
  have hall := List.all_eq_true.1 h e hmem
  simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true'] at hall
  cases hall with
  | inl hne => exact False.elim (hne hslot)
  | inr hnov => exact (overlapsB_eq_false e.iv iv).1 hnov

/-- Scan existing slots `0 .. nextSpill - 1` for a recyclable non-overlapping slot. -/
def findFreeSpillSlot (spills : List SpillEntry) (nextSpill : SpillSlot)
    (iv : LiveInterval) : Option SpillSlot :=
  (List.range nextSpill).find? (fun s => spillSlotFreeB spills iv s)

theorem findFreeSpillSlot_some (spills : List SpillEntry) (nextSpill : SpillSlot)
    (iv : LiveInterval) (s : SpillSlot)
    (h : findFreeSpillSlot spills nextSpill iv = some s) :
    s < nextSpill ∧ (∀ e ∈ spills, e.slot = s → ¬ e.iv.overlaps iv) := by
  unfold findFreeSpillSlot at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  refine ⟨List.mem_range.1 hmem, spillSlotFreeB_sound spills iv s hpred⟩

/-- Allocate a spill slot for `iv`, reusing a disjoint existing slot if available
    or allocating fresh `nextSpill`. -/
def allocSpillSlot (spills : List SpillEntry) (nextSpill : SpillSlot)
    (iv : LiveInterval) : SpillSlot × List SpillEntry × SpillSlot :=
  match findFreeSpillSlot spills nextSpill iv with
  | some s => (s, { iv := iv, slot := s } :: spills, nextSpill)
  | none   => (nextSpill, { iv := iv, slot := nextSpill } :: spills, nextSpill + 1)

theorem spillDisjoint_cons {e : SpillEntry} {spills : List SpillEntry}
    (hdisj : SpillDisjoint spills)
    (hnew : ∀ e' ∈ spills, e'.slot = e.slot → ¬ e'.iv.overlaps e.iv) :
    SpillDisjoint (e :: spills) := by
  intro i j hi hj hne hslot
  cases i with
  | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ j' =>
          have hj' : j' < spills.length := Nat.lt_of_succ_lt_succ hj
          have hmem : spills[j']'hj' ∈ spills := List.getElem_mem hj'
          have hslot' : (spills[j']'hj').slot = e.slot := hslot.symm
          exact not_overlaps_symm (hnew _ hmem hslot')
  | succ i' =>
      cases j with
      | zero =>
          have hi' : i' < spills.length := Nat.lt_of_succ_lt_succ hi
          have hmem : spills[i']'hi' ∈ spills := List.getElem_mem hi'
          have hslot' : (spills[i']'hi').slot = e.slot := hslot
          exact hnew _ hmem hslot'
      | succ j' =>
          have hi' : i' < spills.length := Nat.lt_of_succ_lt_succ hi
          have hj' : j' < spills.length := Nat.lt_of_succ_lt_succ hj
          have hne' : i' ≠ j' := fun heq => hne (congrArg Nat.succ heq)
          exact hdisj i' j' hi' hj' hne' hslot

/-- Soundness of spill-slot recycling: preserves `SpillDisjoint` and `SpillBounds`. -/
theorem allocSpillSlot_preserves_invariants
    (spills : List SpillEntry) (nextSpill : SpillSlot) (iv : LiveInterval)
    (hdisj : SpillDisjoint spills) (hbounds : SpillBounds spills nextSpill) :
    let res := allocSpillSlot spills nextSpill iv
    SpillDisjoint res.2.1 ∧ SpillBounds res.2.1 res.2.2 ∧
    res.1 < res.2.2 ∧
    (∀ e ∈ spills, e.slot = res.1 → ¬ e.iv.overlaps iv) := by
  unfold allocSpillSlot
  cases hfind : findFreeSpillSlot spills nextSpill iv with
  | some s =>
      rcases findFreeSpillSlot_some spills nextSpill iv s hfind with ⟨hlt, hfree⟩
      refine ⟨spillDisjoint_cons hdisj hfree, ?_, hlt, hfree⟩
      intro e hmem
      rcases List.mem_cons.1 hmem with rfl | htail
      · exact hlt
      · exact hbounds e htail
  | none =>
      have hfree : ∀ e ∈ spills, e.slot = nextSpill → ¬ e.iv.overlaps iv := by
        intro e hmem hslot
        have hlt := hbounds e hmem
        rw [hslot] at hlt
        exact False.elim (Nat.lt_irrefl nextSpill hlt)
      refine ⟨spillDisjoint_cons hdisj hfree, ?_, Nat.lt_succ_self nextSpill, hfree⟩
      intro e hmem
      rcases List.mem_cons.1 hmem with rfl | htail
      · exact Nat.lt_succ_self nextSpill
      · exact Nat.lt_trans (hbounds e htail) (Nat.lt_succ_self nextSpill)

-- ============================================================================
-- Part 4: Linear-Scan Register Allocator (`lsraStep`, `runLsra`) & Soundness
-- ============================================================================

/-- An interval currently occupying a physical register in the active set. -/
structure ActiveEntry where
  iv  : LiveInterval
  reg : PReg
  deriving DecidableEq, Repr

/-- Final allocation binding a live interval to either a register or a spill slot. -/
structure AllocEntry where
  iv  : LiveInterval
  loc : Loc
  deriving DecidableEq, Repr

/-- State threaded through linear-scan allocation. -/
structure LsraState where
  active    : List ActiveEntry
  spills    : List SpillEntry
  nextSpill : SpillSlot
  assigned  : List AllocEntry
  deriving DecidableEq, Repr

def LsraState.empty : LsraState :=
  { active := [], spills := [], nextSpill := 0, assigned := [] }

/-- Expire active intervals that ended strictly before `curStart`. -/
def expireOld (curStart : ProgPt) (active : List ActiveEntry) : List ActiveEntry :=
  active.filter (fun e => decide (curStart ≤ e.iv.endPt))

/-- A register `r` is ABI-eligible for `iv` iff `r` is callee-saved or `iv` crosses no call. -/
def regEligible (abi : AbiSpec) (calls : List ProgPt) (iv : LiveInterval) (r : PReg) : Bool :=
  abi.isCalleeSaved r || !(iv.crossesAnyCallB calls)

/-- Select the first ABI-eligible register from `abi.allocRegs` not currently occupied in `active`. -/
def pickFreeReg (abi : AbiSpec) (calls : List ProgPt)
    (active : List ActiveEntry) (iv : LiveInterval) : Option PReg :=
  abi.allocRegs.find? (fun r => regEligible abi calls iv r && active.all (fun e => e.reg != r))

theorem pickFreeReg_some (abi : AbiSpec) (calls : List ProgPt)
    (active : List ActiveEntry) (iv : LiveInterval) (r : PReg)
    (h : pickFreeReg abi calls active iv = some r) :
    r ∈ abi.allocRegs ∧
    (iv.crossesAnyCall calls → abi.regClass r = .calleeSaved) ∧
    (∀ e ∈ active, e.reg ≠ r) := by
  unfold pickFreeReg at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [Bool.and_eq_true] at hpred
  rcases hpred with ⟨helig, hfree⟩
  refine ⟨hmem, ?_, ?_⟩
  · intro hcross
    unfold regEligible at helig
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at helig
    cases helig with
    | inl hcal =>
        unfold AbiSpec.isCalleeSaved at hcal
        exact beq_iff_eq.1 hcal
    | inr hnocross =>
        exact False.elim (((crossesAnyCallB_eq_false calls iv).1 hnocross) hcross)
  · intro e he
    have hne := List.all_eq_true.1 hfree e he
    exact bne_iff_ne.1 hne

/-- Single linear-scan allocation step for interval `iv`. -/
def lsraStep (abi : AbiSpec) (calls : List ProgPt)
    (st : LsraState) (iv : LiveInterval) : LsraState :=
  let active' := expireOld iv.startPt st.active
  match pickFreeReg abi calls active' iv with
  | some r =>
      { active    := { iv := iv, reg := r } :: active'
        spills    := st.spills
        nextSpill := st.nextSpill
        assigned  := { iv := iv, loc := .reg r } :: st.assigned }
  | none =>
      let (s, spills', nextSpill') := allocSpillSlot st.spills st.nextSpill iv
      { active    := active'
        spills    := spills'
        nextSpill := nextSpill'
        assigned  := { iv := iv, loc := .spill s } :: st.assigned }

/-- Execute linear-scan allocation over a sequence of intervals. -/
def runLsra (abi : AbiSpec) (calls : List ProgPt) (ivs : List LiveInterval) : LsraState :=
  ivs.foldl (lsraStep abi calls) LsraState.empty

/-- Pairwise unified location disjointness across all assigned intervals:
    any two distinct assigned intervals sharing either a physical register OR
    a spill slot have non-overlapping live intervals. -/
def AllocDisjoint (assigned : List AllocEntry) : Prop :=
  ∀ (i j : Nat) (hi : i < assigned.length) (hj : j < assigned.length),
    i ≠ j → (assigned[i]'hi).loc = (assigned[j]'hj).loc →
    ¬ (assigned[i]'hi).iv.overlaps (assigned[j]'hj).iv

/-- Call-crossing ABI safety: no interval live across a call is assigned a caller-saved register. -/
def CallAbiSafe (abi : AbiSpec) (calls : List ProgPt) (assigned : List AllocEntry) : Prop :=
  ∀ a ∈ assigned, ∀ r, a.loc = .reg r → a.iv.crossesAnyCall calls →
    abi.regClass r = .calleeSaved

/-- Full inductive invariant maintained by `lsraStep`. -/
structure LsraInv (abi : AbiSpec) (calls : List ProgPt)
    (curStart : ProgPt) (st : LsraState) : Prop where
  allocDisj     : AllocDisjoint st.assigned
  callSafe      : CallAbiSafe abi calls st.assigned
  spillDisj     : SpillDisjoint st.spills
  spillBounds   : SpillBounds st.spills st.nextSpill
  assignedBound : ∀ a ∈ st.assigned, a.iv.startPt ≤ curStart
  activeCover   : ∀ a ∈ st.assigned, ∀ r, a.loc = .reg r → curStart ≤ a.iv.endPt →
                    ∃ e ∈ st.active, e.reg = r ∧ e.iv.endPt = a.iv.endPt
  spillSync     : ∀ a ∈ st.assigned, ∀ s, a.loc = .spill s →
                    ∃ e ∈ st.spills, e.slot = s ∧ e.iv = a.iv
  allWf         : ∀ a ∈ st.assigned, a.iv.WellFormed

theorem allocDisjoint_cons {a : AllocEntry} {assigned : List AllocEntry}
    (hdisj : AllocDisjoint assigned)
    (hnew : ∀ b ∈ assigned, b.loc = a.loc → ¬ b.iv.overlaps a.iv) :
    AllocDisjoint (a :: assigned) := by
  intro i j hi hj hne hloc
  cases i with
  | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ j' =>
          have hj' : j' < assigned.length := Nat.lt_of_succ_lt_succ hj
          have hmem : assigned[j']'hj' ∈ assigned := List.getElem_mem hj'
          exact not_overlaps_symm (hnew _ hmem hloc.symm)
  | succ i' =>
      cases j with
      | zero =>
          have hi' : i' < assigned.length := Nat.lt_of_succ_lt_succ hi
          have hmem : assigned[i']'hi' ∈ assigned := List.getElem_mem hi'
          exact hnew _ hmem hloc
      | succ j' =>
          have hi' : i' < assigned.length := Nat.lt_of_succ_lt_succ hi
          have hj' : j' < assigned.length := Nat.lt_of_succ_lt_succ hj
          have hne' : i' ≠ j' := fun heq => hne (congrArg Nat.succ heq)
          exact hdisj i' j' hi' hj' hne' hloc

theorem lsraInv_empty (abi : AbiSpec) (calls : List ProgPt) :
    LsraInv abi calls 0 LsraState.empty := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _ hi; cases hi
  · intro a ha; cases ha
  · intro i _ hi; cases hi
  · intro e he; cases he
  · intro a ha; cases ha
  · intro a ha; cases ha
  · intro a ha; cases ha
  · intro a ha; cases ha

/-- Core preservation theorem: `lsraStep` preserves all linear-scan invariants
    whenever `curStart ≤ iv.startPt` and `iv.WellFormed`. -/
theorem lsraStep_preserves_inv (abi : AbiSpec) (calls : List ProgPt)
    (curStart : ProgPt) (st : LsraState) (iv : LiveInterval)
    (hinv : LsraInv abi calls curStart st)
    (hmono : curStart ≤ iv.startPt)
    (hwf : iv.WellFormed) :
    LsraInv abi calls iv.startPt (lsraStep abi calls st iv) := by
  unfold lsraStep
  dsimp only
  cases hpick : pickFreeReg abi calls (expireOld iv.startPt st.active) iv with
  | some r =>
      rcases pickFreeReg_some abi calls (expireOld iv.startPt st.active) iv r hpick
        with ⟨_, hcal, hfree⟩
      refine ⟨?_, ?_, hinv.spillDisj, hinv.spillBounds, ?_, ?_, ?_, ?_⟩
      · refine allocDisjoint_cons hinv.allocDisj ?_
        intro b hb hloc
        by_cases hlt : b.iv.endPt < iv.startPt
        · exact not_overlaps_of_end_lt_start hlt
        · have hge : iv.startPt ≤ b.iv.endPt := Nat.le_of_not_lt hlt
          have hgeCur : curStart ≤ b.iv.endPt := Nat.le_trans hmono hge
          rcases hinv.activeCover b hb r hloc hgeCur with ⟨e, heAct, heReg, heEnd⟩
          have heExp : e ∈ expireOld iv.startPt st.active := by
            unfold expireOld
            refine List.mem_filter.2 ⟨heAct, ?_⟩
            rw [heEnd]
            exact decide_eq_true hge
          exact False.elim (hfree e heExp heReg)
      · intro a ha r' hloc hcross
        rcases List.mem_cons.1 ha with rfl | htail
        · cases hloc
          exact hcal hcross
        · exact hinv.callSafe a htail r' hloc hcross
      · intro a ha
        rcases List.mem_cons.1 ha with rfl | htail
        · exact Nat.le_refl iv.startPt
        · exact Nat.le_trans (hinv.assignedBound a htail) hmono
      · intro a ha r' hloc hge
        rcases List.mem_cons.1 ha with rfl | htail
        · cases hloc
          exact ⟨{ iv := iv, reg := r }, List.mem_cons_self, rfl, rfl⟩
        · have hgeCur : curStart ≤ a.iv.endPt := Nat.le_trans hmono hge
          rcases hinv.activeCover a htail r' hloc hgeCur with ⟨e, heAct, heReg, heEnd⟩
          have heExp : e ∈ expireOld iv.startPt st.active := by
            unfold expireOld
            refine List.mem_filter.2 ⟨heAct, ?_⟩
            rw [heEnd]
            exact decide_eq_true hge
          exact ⟨e, List.mem_cons_of_mem _ heExp, heReg, heEnd⟩
      · intro a ha s hloc
        rcases List.mem_cons.1 ha with rfl | htail
        · cases hloc
        · exact hinv.spillSync a htail s hloc
      · intro a ha
        rcases List.mem_cons.1 ha with rfl | htail
        · exact hwf
        · exact hinv.allWf a htail
  | none =>
      have hsp := allocSpillSlot_preserves_invariants st.spills st.nextSpill iv
        hinv.spillDisj hinv.spillBounds
      dsimp only at hsp
      rcases hsp with ⟨hSpDisj, hSpBounds, _, hSpFree⟩
      refine ⟨?_, ?_, hSpDisj, hSpBounds, ?_, ?_, ?_, ?_⟩
      · refine allocDisjoint_cons hinv.allocDisj ?_
        intro b hb hloc
        rcases hinv.spillSync b hb (allocSpillSlot st.spills st.nextSpill iv).1 hloc
          with ⟨e, heSp, heSlot, heIv⟩
        rw [← heIv]
        exact hSpFree e heSp heSlot
      · intro a ha r' hloc hcross
        rcases List.mem_cons.1 ha with rfl | htail
        · cases hloc
        · exact hinv.callSafe a htail r' hloc hcross
      · intro a ha
        rcases List.mem_cons.1 ha with rfl | htail
        · exact Nat.le_refl iv.startPt
        · exact Nat.le_trans (hinv.assignedBound a htail) hmono
      · intro a ha r' hloc hge
        rcases List.mem_cons.1 ha with rfl | htail
        · cases hloc
        · have hgeCur : curStart ≤ a.iv.endPt := Nat.le_trans hmono hge
          rcases hinv.activeCover a htail r' hloc hgeCur with ⟨e, heAct, heReg, heEnd⟩
          have heExp : e ∈ expireOld iv.startPt st.active := by
            unfold expireOld
            refine List.mem_filter.2 ⟨heAct, ?_⟩
            rw [heEnd]
            exact decide_eq_true hge
          exact ⟨e, heExp, heReg, heEnd⟩
      · intro a ha s hloc
        rcases List.mem_cons.1 ha with rfl | htail
        · cases hloc
          unfold allocSpillSlot
          cases findFreeSpillSlot st.spills st.nextSpill iv with
          | some s' =>
              exact ⟨{ iv := iv, slot := s' }, List.mem_cons_self, rfl, rfl⟩
          | none =>
              exact ⟨{ iv := iv, slot := st.nextSpill }, List.mem_cons_self, rfl, rfl⟩
        · rcases hinv.spillSync a htail s hloc with ⟨e, heSp, heSlot, heIv⟩
          unfold allocSpillSlot
          cases findFreeSpillSlot st.spills st.nextSpill iv with
          | some s' =>
              exact ⟨e, List.mem_cons_of_mem _ heSp, heSlot, heIv⟩
          | none =>
              exact ⟨e, List.mem_cons_of_mem _ heSp, heSlot, heIv⟩
      · intro a ha
        rcases List.mem_cons.1 ha with rfl | htail
        · exact hwf
        · exact hinv.allWf a htail

/-- Predicate: intervals are well-formed and sorted in non-decreasing order of `startPt`
    starting at or above `lb`. -/
def SortedWfFrom (lb : ProgPt) : List LiveInterval → Prop
  | [] => True
  | iv :: rest => lb ≤ iv.startPt ∧ iv.WellFormed ∧ SortedWfFrom iv.startPt rest

theorem lsra_foldl_preserves_inv (abi : AbiSpec) (calls : List ProgPt)
    (ivs : List LiveInterval) (curStart : ProgPt) (st : LsraState)
    (hinv : LsraInv abi calls curStart st)
    (hsorted : SortedWfFrom curStart ivs) :
    ∃ finalStart,
      LsraInv abi calls finalStart (ivs.foldl (lsraStep abi calls) st) ∧
      (ivs.foldl (lsraStep abi calls) st).assigned.length = st.assigned.length + ivs.length := by
  induction ivs generalizing curStart st with
  | nil =>
      exact ⟨curStart, hinv, by simp⟩
  | cons iv rest ih =>
      rcases hsorted with ⟨hmono, hwf, hrest⟩
      have hinv' := lsraStep_preserves_inv abi calls curStart st iv hinv hmono hwf
      have hlenStep : (lsraStep abi calls st iv).assigned.length = st.assigned.length + 1 := by
        unfold lsraStep
        dsimp only
        cases pickFreeReg abi calls (expireOld iv.startPt st.active) iv <;> simp
      rcases ih iv.startPt (lsraStep abi calls st iv) hinv' hrest with ⟨fs, hfin, hlen⟩
      refine ⟨fs, hfin, ?_⟩
      simp only [List.foldl_cons, List.length_cons]
      rw [hlen, hlenStep]
      omega

/-- Global Linear-Scan Register Allocation Soundness Theorem:
    For any sorted list of well-formed live intervals, `runLsra` produces an allocation
    satisfying unified register+spill disjointness, spill-slot disjointness,
    call-crossing ABI safety, and exact cardinality preservation. -/
theorem runLsra_sound (abi : AbiSpec) (calls : List ProgPt) (ivs : List LiveInterval)
    (hsorted : SortedWfFrom 0 ivs) :
    let st := runLsra abi calls ivs
    AllocDisjoint st.assigned ∧
    CallAbiSafe abi calls st.assigned ∧
    SpillDisjoint st.spills ∧
    SpillBounds st.spills st.nextSpill ∧
    st.assigned.length = ivs.length := by
  rcases lsra_foldl_preserves_inv abi calls ivs 0 LsraState.empty
    (lsraInv_empty abi calls) hsorted with ⟨_, hfin, hlen⟩
  refine ⟨hfin.allocDisj, hfin.callSafe, hfin.spillDisj, hfin.spillBounds, ?_⟩
  simpa [runLsra, LsraState.empty] using hlen

-- ============================================================================
-- Part 5: Machine Operational Semantics, Call Clobbering, Co-Live
--         Non-Interference & Callee-Save Prologue/Epilogue Preservation
-- ============================================================================

/-- Concrete machine register + spill-frame + callee-save-frame state. -/
structure MachState where
  regs           : PReg → Val
  spills         : SpillSlot → Val
  calleeSaveArea : PReg → Val

def readLoc (m : MachState) : Loc → Val
  | .reg r   => m.regs r
  | .spill s => m.spills s

def writeLoc (m : MachState) (loc : Loc) (v : Val) : MachState :=
  match loc with
  | .reg r =>
      { m with regs := fun r' => if r' == r then v else m.regs r' }
  | .spill s =>
      { m with spills := fun s' => if s' == s then v else m.spills s' }

theorem readLoc_writeLoc_same (m : MachState) (loc : Loc) (v : Val) :
    readLoc (writeLoc m loc v) loc = v := by
  cases loc <;> simp [readLoc, writeLoc]

theorem readLoc_writeLoc_diff (m : MachState) {l1 l2 : Loc} (hne : l1 ≠ l2) (v : Val) :
    readLoc (writeLoc m l1 v) l2 = readLoc m l2 := by
  cases l1 with
  | reg r1 =>
      cases l2 with
      | reg r2 =>
          have hr : r2 ≠ r1 := fun heq => hne (by subst heq; rfl)
          simp [readLoc, writeLoc, hr]
      | spill s2 => simp [readLoc, writeLoc]
  | spill s1 =>
      cases l2 with
      | reg r2 => simp [readLoc, writeLoc]
      | spill s2 =>
          have hs : s2 ≠ s1 := fun heq => hne (by subst heq; rfl)
          simp [readLoc, writeLoc, hs]

/-- Operational semantics of a function call: arbitrarily clobbers every caller-saved
    register according to `clobber`, while preserving callee-saved registers, spill slots,
    and the callee-save area. -/
def execCall (abi : AbiSpec) (clobber : PReg → Val) (m : MachState) : MachState :=
  { m with
    regs := fun r =>
      match abi.regClass r with
      | .callerSaved => clobber r
      | .calleeSaved => m.regs r }

/-- Theorem: Any interval live across a call site `c ∈ calls` under a `CallAbiSafe`
    allocation has its value preserved identically across arbitrary caller-saved clobbering. -/
theorem call_preserves_live_across (abi : AbiSpec) (calls : List ProgPt)
    (assigned : List AllocEntry) (hsafe : CallAbiSafe abi calls assigned)
    (a : AllocEntry) (ha : a ∈ assigned)
    (c : ProgPt) (hc : c ∈ calls) (hcross : a.iv.crossesCall c)
    (clobber : PReg → Val) (m : MachState) :
    readLoc (execCall abi clobber m) a.loc = readLoc m a.loc := by
  cases hloc : a.loc with
  | spill s =>
      simp [readLoc, execCall]
  | reg r =>
      have hcal := hsafe a ha r hloc ⟨c, hc, hcross⟩
      simp [readLoc, execCall, hcal]

/-- Theorem: Co-live non-interference. Under `AllocDisjoint`, if two distinct assigned
    intervals are both live at program point `p`, writing to one never corrupts the other. -/
theorem colive_write_noninterference (assigned : List AllocEntry)
    (hdisj : AllocDisjoint assigned)
    (i j : Nat) (hi : i < assigned.length) (hj : j < assigned.length)
    (hne : i ≠ j) (p : ProgPt)
    (hpi : (assigned[i]'hi).iv.covers p)
    (hpj : (assigned[j]'hj).iv.covers p)
    (m : MachState) (v : Val) :
    readLoc (writeLoc m (assigned[i]'hi).loc v) (assigned[j]'hj).loc =
    readLoc m (assigned[j]'hj).loc := by
  have hov : (assigned[i]'hi).iv.overlaps (assigned[j]'hj).iv :=
    ⟨Nat.le_trans hpi.1 hpj.2, Nat.le_trans hpj.1 hpi.2⟩
  have hlocNe : (assigned[i]'hi).loc ≠ (assigned[j]'hj).loc := by
    intro hlocEq
    exact hdisj i j hi hj hne hlocEq hov
  exact readLoc_writeLoc_diff m hlocNe v

/-- Theorem: Split-around-call save/call/reload sequence preserves the exact value
    from pre-call caller-saved register `rPre` through spill slot `s` into post-call
    register `rPost`, under arbitrary caller-saved clobbering. -/
theorem split_around_call_save_reload_sound (abi : AbiSpec)
    (rPre rPost : PReg) (s : SpillSlot) (clobber : PReg → Val) (m : MachState) :
    let mSaved    := writeLoc m (.spill s) (readLoc m (.reg rPre))
    let mAfterCall := execCall abi clobber mSaved
    let mReloaded := writeLoc mAfterCall (.reg rPost) (readLoc mAfterCall (.spill s))
    readLoc mReloaded (.reg rPost) = readLoc m (.reg rPre) := by
  simp [readLoc, writeLoc, execCall]

/-- Callee prologue: save each register in `saved` into `calleeSaveArea`. -/
def execPrologue (saved : List PReg) (m : MachState) : MachState :=
  { m with
    calleeSaveArea := fun r =>
      if saved.contains r then m.regs r else m.calleeSaveArea r }

/-- Callee epilogue: restore each register in `saved` from `calleeSaveArea`. -/
def execEpilogue (saved : List PReg) (m : MachState) : MachState :=
  { m with
    regs := fun r =>
      if saved.contains r then m.calleeSaveArea r else m.regs r }

/-- Contract on the function body between prologue and epilogue:
    (1) the callee-save frame area is not corrupted by the body, and
    (2) any callee-saved register modified by the body belongs to `saved`. -/
def BodyRespectsSaved (abi : AbiSpec) (saved : List PReg)
    (mAfterPrologue mAfterBody : MachState) : Prop :=
  mAfterBody.calleeSaveArea = mAfterPrologue.calleeSaveArea ∧
  ∀ r, abi.regClass r = .calleeSaved → saved.contains r = false →
    mAfterBody.regs r = mAfterPrologue.regs r

/-- Theorem: Callee-save prologue/epilogue preservation.
    Every callee-saved register holds its exact caller entry value upon function return. -/
theorem prologue_body_epilogue_preserves_callee_saved (abi : AbiSpec)
    (saved : List PReg) (m0 mAfterBody : MachState)
    (hbody : BodyRespectsSaved abi saved (execPrologue saved m0) mAfterBody)
    (r : PReg) (hcal : abi.regClass r = .calleeSaved) :
    (execEpilogue saved mAfterBody).regs r = m0.regs r := by
  rcases hbody with ⟨harea, hunmod⟩
  unfold execEpilogue
  dsimp only
  cases hmem : saved.contains r with
  | true =>
      simp only [ite_true]
      rw [harea]
      unfold execPrologue
      dsimp only
      rw [hmem]
      rfl
  | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [hunmod r hcal hmem]
      rfl

-- ============================================================================
-- Part 6: Constructive Negative-Control Counterexamples
-- ============================================================================

/-- Concrete 4-register ABI:
    `0, 1` are caller-saved (`rdi, rsi`-like); `2, 3` are callee-saved (`rbx, r12`-like). -/
def sampleAbi : AbiSpec :=
  { allocRegs := [0, 1, 2, 3]
    regClass  := fun r => if r < 2 then .callerSaved else .calleeSaved }

/-- Concrete initial machine state with distinct sentinel values in registers and spill slots. -/
def sampleMach : MachState :=
  { regs           := fun r => Int.ofNat (100 + r)
    spills         := fun s => Int.ofNat (200 + s)
    calleeSaveArea := fun _ => 0 }

/-- Negative Control 1: Assigning a caller-saved register (`r = 0`) to an interval `[1, 5]`
    crossing call `c = 3` loses its value (`100 ≠ 999`) under `execCall`, whereas `runLsra`
    assigns a callee-saved register (`r = 2`) that survives `execCall`. -/
theorem neg_ctrl_1_caller_saved_across_call_clobbered :
    let iv : LiveInterval := { vreg := 0, startPt := 1, endPt := 5 }
    let calls : List ProgPt := [3]
    let clobber : PReg → Val := fun _ => 999
    let st := runLsra sampleAbi calls [iv]
    readLoc (execCall sampleAbi clobber sampleMach) (.reg 0) ≠ readLoc sampleMach (.reg 0) ∧
    st.assigned = [{ iv := iv, loc := .reg 2 }] ∧
    readLoc (execCall sampleAbi clobber sampleMach) (.reg 2) = readLoc sampleMach (.reg 2) := by
  decide

/-- Negative Control 2: Reusing spill slot `0` for two overlapping intervals `[1, 6]` and `[4, 8]`
    causes a write at `p = 5` to clobber the co-live interval (`777 ≠ 200`), whereas
    `allocSpillSlot` assigns distinct spill slots `0` and `1`. -/
theorem neg_ctrl_2_overlapping_spill_slot_clobber :
    let iv1 : LiveInterval := { vreg := 0, startPt := 1, endPt := 6 }
    let iv2 : LiveInterval := { vreg := 1, startPt := 4, endPt := 8 }
    let (s1, sp1, n1) := allocSpillSlot [] 0 iv1
    let (s2, _, _) := allocSpillSlot sp1 n1 iv2
    iv1.overlapsB iv2 = true ∧
    readLoc (writeLoc sampleMach (.spill 0) 777) (.spill 0) ≠ readLoc sampleMach (.spill 0) ∧
    s1 = 0 ∧ s2 = 1 ∧ s1 ≠ s2 := by
  decide

/-- Buggy expiration using `curStart < e.iv.endPt` (strict `<` instead of `≤`),
    which prematurely expires an interval ending right at `curStart`. -/
def buggyExpireOld (curStart : ProgPt) (active : List ActiveEntry) : List ActiveEntry :=
  active.filter (fun e => decide (curStart < e.iv.endPt))

/-- Negative Control 3: Premature boundary expiration (`endPt ≤ startPt` instead of `endPt < startPt`)
    causes two intervals `[1, 4]` and `[4, 7]` sharing point `p = 4` to collide on register `0`,
    whereas `expireOld` keeps `[1, 4]` active at `p = 4` and assigns distinct registers `0` and `1`. -/
theorem neg_ctrl_3_premature_expiration_register_conflict :
    let iv1 : LiveInterval := { vreg := 0, startPt := 1, endPt := 4 }
    let iv2 : LiveInterval := { vreg := 1, startPt := 4, endPt := 7 }
    let buggyAct := buggyExpireOld iv2.startPt [{ iv := iv1, reg := 0 }]
    let buggyPick := pickFreeReg sampleAbi [] buggyAct iv2
    let st := runLsra sampleAbi [] [iv1, iv2]
    iv1.overlapsB iv2 = true ∧
    buggyPick = some 0 ∧
    st.assigned = [{ iv := iv2, loc := .reg 1 }, { iv := iv1, loc := .reg 0 }] := by
  decide

/-- Negative Control 4: Omitting a modified callee-saved register (`r = 2`) from `saved`
    breaks caller preservation (`888 ≠ 102`), whereas saving `r = 2` in prologue/epilogue
    restores `102`. -/
theorem neg_ctrl_4_missing_callee_save_epilogue_clobbers_caller :
    let mProNone := execPrologue [] sampleMach
    let mBodyNone := writeLoc mProNone (.reg 2) 888
    let mEpiNone := execEpilogue [] mBodyNone
    let mProGood := execPrologue [2] sampleMach
    let mBodyGood := writeLoc mProGood (.reg 2) 888
    let mEpiGood := execEpilogue [2] mBodyGood
    sampleAbi.regClass 2 = .calleeSaved ∧
    mEpiNone.regs 2 ≠ sampleMach.regs 2 ∧
    mEpiGood.regs 2 = sampleMach.regs 2 := by
  decide

/-- Negative Control 5: Unsorted input intervals break single-pass linear-scan disjointness!
    With a 1-register caller-saved ABI (`allocRegs = [0]`) and call site `c = 6`,
    feeding unsorted `[1, 4], [5, 7], [2, 3]` expires `[1, 4]` at `5`, spills `[5, 7]`
    (because it crosses `6`), and then assigns `reg 0` to `[2, 3]` — colliding with `[1, 4]`! -/
theorem neg_ctrl_5_unsorted_intervals_break_linear_scan :
    let oneRegAbi : AbiSpec := { allocRegs := [0], regClass := fun _ => .callerSaved }
    let calls : List ProgPt := [6]
    let iv1 : LiveInterval := { vreg := 0, startPt := 1, endPt := 4 }
    let iv2 : LiveInterval := { vreg := 1, startPt := 5, endPt := 7 }
    let iv3 : LiveInterval := { vreg := 2, startPt := 2, endPt := 3 }
    let st := runLsra oneRegAbi calls [iv1, iv2, iv3]
    iv1.overlapsB iv3 = true ∧
    st.assigned = [
      { iv := iv3, loc := .reg 0 },
      { iv := iv2, loc := .spill 0 },
      { iv := iv1, loc := .reg 0 }
    ] := by
  decide

-- ============================================================================
-- Part 7: Executable Kernel-Checked Witnesses & Master Soundness Theorem
-- ============================================================================

/-- Witness 1: Non-overlapping spilled intervals `[1, 3]` and `[5, 8]` recycle spill slot `0`. -/
theorem witness_spill_slot_recycling :
    let iv1 : LiveInterval := { vreg := 0, startPt := 1, endPt := 3 }
    let iv2 : LiveInterval := { vreg := 1, startPt := 5, endPt := 8 }
    let (s1, sp1, n1) := allocSpillSlot [] 0 iv1
    let (s2, _, n2) := allocSpillSlot sp1 n1 iv2
    s1 = 0 ∧ s2 = 0 ∧ n2 = 1 := by
  decide

/-- Witness 2: Full LSRA run with 5 overlapping intervals on 4-register ABI spills the 5th
    to slot `0`, and a 6th non-overlapping interval `[10, 12]` reuses register `0`. -/
theorem witness_lsra_full_allocation_and_reuse :
    let iv0 : LiveInterval := { vreg := 0, startPt := 1, endPt := 6 }
    let iv1 : LiveInterval := { vreg := 1, startPt := 1, endPt := 6 }
    let iv2 : LiveInterval := { vreg := 2, startPt := 2, endPt := 7 }
    let iv3 : LiveInterval := { vreg := 3, startPt := 2, endPt := 7 }
    let iv4 : LiveInterval := { vreg := 4, startPt := 3, endPt := 8 }
    let iv5 : LiveInterval := { vreg := 5, startPt := 10, endPt := 12 }
    let st := runLsra sampleAbi [] [iv0, iv1, iv2, iv3, iv4, iv5]
    st.assigned = [
      { iv := iv5, loc := .reg 0 },
      { iv := iv4, loc := .spill 0 },
      { iv := iv3, loc := .reg 3 },
      { iv := iv2, loc := .reg 2 },
      { iv := iv1, loc := .reg 1 },
      { iv := iv0, loc := .reg 0 }
    ] ∧ st.nextSpill = 1 := by
  decide

/-- Witness 3: Call-boundary 3-way split of `[1, 9]` around call `c = 5` yields
    `pre = [1, 4]`, `bridge = [5, 5]`, `post = [6, 9]`, none crossing `5`. -/
theorem witness_call_boundary_split :
    let iv : LiveInterval := { vreg := 7, startPt := 1, endPt := 9 }
    let sp := splitAroundCall iv 5
    sp.pre = { vreg := 7, startPt := 1, endPt := 4 } ∧
    sp.bridge = { vreg := 7, startPt := 5, endPt := 5 } ∧
    sp.post = { vreg := 7, startPt := 6, endPt := 9 } ∧
    sp.pre.crossesCallB 5 = false ∧
    sp.bridge.crossesCallB 5 = false ∧
    sp.post.crossesCallB 5 = false := by
  decide

/-- Master End-to-End Soundness Theorem for Linear-Scan Register Allocation:
    Bundles live-interval 2-way & call-boundary splitting, spill-slot recycling
    disjointness, full `runLsra` register/spill disjointness & call-crossing ABI safety,
    operational call preservation & co-live non-interference, callee-save prologue/epilogue
    preservation, and all 5 constructive negative-control refutations. -/
theorem linear_scan_regalloc_interval_master_sound :
    -- (1) 2-way live-interval split exact partition and disjointness
    (∀ iv k, iv.startPt ≤ k → k < iv.endPt →
      (splitAt iv k).left.WellFormed ∧ (splitAt iv k).right.WellFormed ∧
      ¬ (splitAt iv k).left.overlaps (splitAt iv k).right ∧
      (∀ p, iv.covers p ↔ (splitAt iv k).left.covers p ∨ (splitAt iv k).right.covers p)) ∧
    -- (2) 3-way call-boundary split exact partition, pairwise disjointness, and call-freedom
    (∀ iv c, iv.crossesCall c →
      let sp := splitAroundCall iv c
      sp.pre.WellFormed ∧ sp.bridge.WellFormed ∧ sp.post.WellFormed ∧
      ¬ sp.pre.overlaps sp.bridge ∧ ¬ sp.bridge.overlaps sp.post ∧ ¬ sp.pre.overlaps sp.post ∧
      ¬ sp.pre.crossesCall c ∧ ¬ sp.bridge.crossesCall c ∧ ¬ sp.post.crossesCall c ∧
      (∀ p, iv.covers p ↔ sp.pre.covers p ∨ sp.bridge.covers p ∨ sp.post.covers p)) ∧
    -- (3) Global LSRA soundness: unified location disjointness, spill disjointness, ABI safety
    (∀ abi calls ivs, SortedWfFrom 0 ivs →
      let st := runLsra abi calls ivs
      AllocDisjoint st.assigned ∧ CallAbiSafe abi calls st.assigned ∧
      SpillDisjoint st.spills ∧ SpillBounds st.spills st.nextSpill ∧
      st.assigned.length = ivs.length) ∧
    -- (4) Operational call preservation for all intervals live across a call
    (∀ abi calls assigned, CallAbiSafe abi calls assigned →
      ∀ a ∈ assigned, ∀ c ∈ calls, a.iv.crossesCall c →
      ∀ clobber m, readLoc (execCall abi clobber m) a.loc = readLoc m a.loc) ∧
    -- (5) Co-live write non-interference under AllocDisjoint
    (∀ assigned, AllocDisjoint assigned →
      ∀ i j (hi : i < assigned.length) (hj : j < assigned.length),
      i ≠ j → ∀ p, (assigned[i]'hi).iv.covers p → (assigned[j]'hj).iv.covers p →
      ∀ m v, readLoc (writeLoc m (assigned[i]'hi).loc v) (assigned[j]'hj).loc =
             readLoc m (assigned[j]'hj).loc) ∧
    -- (6) Split-around-call save/call/reload value preservation
    (∀ abi rPre rPost s clobber m,
      let mSaved := writeLoc m (.spill s) (readLoc m (.reg rPre))
      let mAfterCall := execCall abi clobber mSaved
      let mReloaded := writeLoc mAfterCall (.reg rPost) (readLoc mAfterCall (.spill s))
      readLoc mReloaded (.reg rPost) = readLoc m (.reg rPre)) ∧
    -- (7) Callee-save prologue/epilogue preservation
    (∀ abi saved m0 mBody,
      BodyRespectsSaved abi saved (execPrologue saved m0) mBody →
      ∀ r, abi.regClass r = .calleeSaved →
      (execEpilogue saved mBody).regs r = m0.regs r) ∧
    -- (8) Five constructive negative-control counterexamples
    ((let iv : LiveInterval := { vreg := 0, startPt := 1, endPt := 5 }
      let clobber : PReg → Val := fun _ => 999
      readLoc (execCall sampleAbi clobber sampleMach) (.reg 0) ≠ readLoc sampleMach (.reg 0) ∧
      (runLsra sampleAbi [3] [iv]).assigned = [{ iv := iv, loc := .reg 2 }]) ∧
     (let iv1 : LiveInterval := { vreg := 0, startPt := 1, endPt := 6 }
      let iv2 : LiveInterval := { vreg := 1, startPt := 4, endPt := 8 }
      let (s1, sp1, n1) := allocSpillSlot [] 0 iv1
      let (s2, _, _) := allocSpillSlot sp1 n1 iv2
      s1 = 0 ∧ s2 = 1 ∧ s1 ≠ s2) ∧
     (let iv1 : LiveInterval := { vreg := 0, startPt := 1, endPt := 4 }
      let iv2 : LiveInterval := { vreg := 1, startPt := 4, endPt := 7 }
      pickFreeReg sampleAbi [] (buggyExpireOld iv2.startPt [{ iv := iv1, reg := 0 }]) iv2 = some 0 ∧
      (runLsra sampleAbi [] [iv1, iv2]).assigned =
        [{ iv := iv2, loc := .reg 1 }, { iv := iv1, loc := .reg 0 }]) ∧
     ((execEpilogue [] (writeLoc (execPrologue [] sampleMach) (.reg 2) 888)).regs 2 ≠
        sampleMach.regs 2 ∧
      (execEpilogue [2] (writeLoc (execPrologue [2] sampleMach) (.reg 2) 888)).regs 2 =
        sampleMach.regs 2) ∧
     (let oneRegAbi : AbiSpec := { allocRegs := [0], regClass := fun _ => .callerSaved }
      let iv1 : LiveInterval := { vreg := 0, startPt := 1, endPt := 4 }
      let iv2 : LiveInterval := { vreg := 1, startPt := 5, endPt := 7 }
      let iv3 : LiveInterval := { vreg := 2, startPt := 2, endPt := 3 }
      iv1.overlapsB iv3 = true ∧
      (runLsra oneRegAbi [6] [iv1, iv2, iv3]).assigned =
        [{ iv := iv3, loc := .reg 0 }, { iv := iv2, loc := .spill 0 }, { iv := iv1, loc := .reg 0 }])) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro iv k h1 h2
    rcases splitAt_wellFormed iv k h1 h2 with ⟨hw1, hw2⟩
    exact ⟨hw1, hw2, splitAt_disjoint iv k, splitAt_covers_partition iv k h1 h2⟩
  · intro iv c hc
    rcases splitAroundCall_wellFormed iv c hc with ⟨hw1, hw2, hw3⟩
    rcases splitAroundCall_pairwise_disjoint iv c hc with ⟨hd1, hd2, hd3⟩
    rcases splitAroundCall_no_fragment_crosses_c iv c with ⟨hc1, hc2, hc3⟩
    exact ⟨hw1, hw2, hw3, hd1, hd2, hd3, hc1, hc2, hc3, splitAroundCall_covers_partition iv c hc⟩
  · exact runLsra_sound
  · exact fun abi calls assigned hsafe a ha c hc hcross clobber m =>
      call_preserves_live_across abi calls assigned hsafe a ha c hc hcross clobber m
  · exact fun assigned hdisj i j hi hj hne p hpi hpj m v =>
      colive_write_noninterference assigned hdisj i j hi hj hne p hpi hpj m v
  · exact split_around_call_save_reload_sound
  · exact prologue_body_epilogue_preserves_callee_saved
  · exact ⟨⟨neg_ctrl_1_caller_saved_across_call_clobbered.1,
            neg_ctrl_1_caller_saved_across_call_clobbered.2.1⟩,
           ⟨neg_ctrl_2_overlapping_spill_slot_clobber.2.2.1,
            neg_ctrl_2_overlapping_spill_slot_clobber.2.2.2.1,
            neg_ctrl_2_overlapping_spill_slot_clobber.2.2.2.2⟩,
           ⟨neg_ctrl_3_premature_expiration_register_conflict.2.1,
            neg_ctrl_3_premature_expiration_register_conflict.2.2⟩,
           ⟨neg_ctrl_4_missing_callee_save_epilogue_clobbers_caller.2.1,
            neg_ctrl_4_missing_callee_save_epilogue_clobbers_caller.2.2⟩,
           neg_ctrl_5_unsorted_intervals_break_linear_scan⟩

end ZedVerify.LinearScanRegAllocIntervalSound

#print axioms ZedVerify.LinearScanRegAllocIntervalSound.linear_scan_regalloc_interval_master_sound
