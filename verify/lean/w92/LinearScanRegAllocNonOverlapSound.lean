/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Linear-Scan Register Allocation — Non-Overlap Soundness, Furthest-Endpoint
  Spill Eviction & Operational Register-File Non-Interference
  Repository: ZedPL/zedc
  Module: verify/lean/w92/LinearScanRegAllocNonOverlapSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`)
  formal verification covering:
    Part 1 — Program Points, Closed Live Intervals, Overlap & Sortedness Algebra
    Part 2 — Linear-Scan Register Allocator (Poletto-Sarkar) with Active-Set
             Expiration and Furthest-Endpoint Spill Eviction
    Part 3 — Complete Inductive Invariants, Conservation, Coverage & Master
             Non-Overlap Soundness Theorems
    Part 4 — Operational Register-File & Spill-Slot Non-Interference Semantics
    Part 5 — Constructive Negative-Control Counterexample Theorems (4 Guards)
    Part 6 — Executable Kernel-Checked Witnesses (`rfl` / `decide`) & Master Bundle

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/w92/LinearScanRegAllocNonOverlapSound.lean
-/

namespace ZedVerify.LinearScanRegAllocNonOverlapSound

-- ============================================================================
-- Part 1: Program Points, Closed Live Intervals, Overlap & Sortedness Algebra
-- ============================================================================

abbrev VReg := Nat
abbrev PReg := Nat
abbrev SpillSlot := Nat
abbrev ProgPt := Nat
abbrev Val := Int

/-- Closed live interval `[startPt, endPt]` for virtual register `vreg`. -/
structure Interval where
  vreg    : VReg
  startPt : ProgPt
  endPt   : ProgPt
  deriving DecidableEq, Repr

/-- An interval is well-formed when its start point does not exceed its end point. -/
def WellFormedInterval (iv : Interval) : Prop :=
  iv.startPt ≤ iv.endPt

instance (iv : Interval) : Decidable (WellFormedInterval iv) :=
  inferInstanceAs (Decidable (iv.startPt ≤ iv.endPt))

/-- Program point `p` lies inside closed live interval `iv`. -/
def LiveAt (iv : Interval) (p : ProgPt) : Prop :=
  iv.startPt ≤ p ∧ p ≤ iv.endPt

instance (iv : Interval) (p : ProgPt) : Decidable (LiveAt iv p) :=
  inferInstanceAs (Decidable (iv.startPt ≤ p ∧ p ≤ iv.endPt))

/-- Two closed intervals overlap iff their ranges intersect. -/
def Overlaps (a b : Interval) : Prop :=
  a.startPt ≤ b.endPt ∧ b.startPt ≤ a.endPt

instance (a b : Interval) : Decidable (Overlaps a b) :=
  inferInstanceAs (Decidable (a.startPt ≤ b.endPt ∧ b.startPt ≤ a.endPt))

theorem overlaps_symm {a b : Interval} (h : Overlaps a b) : Overlaps b a :=
  ⟨h.2, h.1⟩

theorem overlaps_refl {a : Interval} (hwf : WellFormedInterval a) : Overlaps a a :=
  ⟨hwf, hwf⟩

theorem not_overlaps_of_end_lt_start {a b : Interval} (h : a.endPt < b.startPt) :
    ¬ Overlaps a b :=
  fun ho => Nat.not_le_of_gt h ho.2

theorem not_overlaps_of_start_gt_end {a b : Interval} (h : b.endPt < a.startPt) :
    ¬ Overlaps a b :=
  fun ho => Nat.not_le_of_gt h ho.1

theorem overlaps_of_live_at {a b : Interval} {p : ProgPt}
    (ha : LiveAt a p) (hb : LiveAt b p) : Overlaps a b := by
  constructor
  · exact Nat.le_trans ha.1 hb.2
  · exact Nat.le_trans hb.1 ha.2

theorem overlaps_iff_common_point {a b : Interval}
    (ha : WellFormedInterval a) (hb : WellFormedInterval b) :
    Overlaps a b ↔ ∃ p, LiveAt a p ∧ LiveAt b p := by
  constructor
  · intro ho
    refine ⟨max a.startPt b.startPt, ?_, ?_⟩
    · constructor
      · exact Nat.le_max_left _ _
      · exact Nat.max_le.mpr ⟨ha, ho.2⟩
    · constructor
      · exact Nat.le_max_right _ _
      · exact Nat.max_le.mpr ⟨ho.1, hb⟩
  · rintro ⟨p, hpa, hpb⟩
    exact overlaps_of_live_at hpa hpb

/-- Every interval in `xs` is well-formed. -/
def AllWellFormed (xs : List Interval) : Prop :=
  ∀ iv ∈ xs, WellFormedInterval iv

/-- Intervals are sorted in non-decreasing order of `startPt` with a lower bound `lo`. -/
def SortedFrom (lo : ProgPt) : List Interval → Prop
  | []      => True
  | x :: xs => lo ≤ x.startPt ∧ SortedFrom x.startPt xs

/-- Intervals are sorted in non-decreasing order of `startPt`. -/
def SortedByStart : List Interval → Prop
  | []      => True
  | x :: xs => SortedFrom x.startPt xs

theorem sortedFrom_mono {lo1 lo2 : ProgPt} {xs : List Interval}
    (hle : lo1 ≤ lo2) (hs : SortedFrom lo2 xs) : SortedFrom lo1 xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    exact ⟨Nat.le_trans hle hs.1, hs.2⟩

theorem sortedFrom_of_sortedByStart {xs : List Interval} (hs : SortedByStart xs) :
    SortedFrom 0 xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    exact ⟨Nat.zero_le _, hs⟩

/-- Virtual register IDs in `xs` are pairwise distinct. -/
def DistinctVRegs (xs : List Interval) : Prop :=
  (xs.map Interval.vreg).Nodup

instance (xs : List Interval) : Decidable (DistinctVRegs xs) :=
  inferInstanceAs (Decidable (xs.map Interval.vreg).Nodup)

-- ============================================================================
-- Part 2: Linear-Scan Register Allocator (Poletto-Sarkar)
-- ============================================================================

/-- Allocation result for a virtual register's live interval. -/
inductive Loc where
  | reg (r : PReg)
  | spill (s : SpillSlot)
  deriving DecidableEq, Repr

/-- An active live interval currently occupying a physical register. -/
structure ActiveEntry where
  iv   : Interval
  preg : PReg
  deriving DecidableEq, Repr

/-- A committed allocation record for a processed live interval. -/
structure AllocEntry where
  iv  : Interval
  loc : Loc
  deriving DecidableEq, Repr

/-- Internal state of the linear-scan register allocator. -/
structure LsraState where
  active    : List ActiveEntry
  freeRegs  : List PReg
  allocs    : List AllocEntry
  nextSpill : SpillSlot
  cursor    : ProgPt
  deriving DecidableEq, Repr

/-- Initial allocator state given a pool of physical registers. -/
def LsraState.init (pool : List PReg) : LsraState :=
  { active    := []
    freeRegs  := pool
    allocs    := []
    nextSpill := 0
    cursor    := 0 }

/-- Partition `active` into intervals that have strictly ended before `curStart`
    and intervals that remain live at or after `curStart`. -/
def partitionExpired (curStart : ProgPt) :
    List ActiveEntry → List ActiveEntry × List ActiveEntry
  | [] => ([], [])
  | a :: rest =>
    let (exp, kept) := partitionExpired curStart rest
    if a.iv.endPt < curStart then
      (a :: exp, kept)
    else
      (exp, a :: kept)

/-- Expire all active intervals with `endPt < curStart`, returning their registers
    to `freeRegs` and advancing `cursor` to `curStart`. -/
def expireOldIntervals (curStart : ProgPt) (st : LsraState) : LsraState :=
  let (exp, kept) := partitionExpired curStart st.active
  { st with
    active   := kept
    freeRegs := exp.map ActiveEntry.preg ++ st.freeRegs
    cursor   := curStart }

/-- Select the active entry with the largest `endPt` (furthest endpoint),
    returning `(victim, remainingActive)`. -/
def extractMaxEnd : List ActiveEntry → Option (ActiveEntry × List ActiveEntry)
  | [] => none
  | a :: rest =>
    match extractMaxEnd rest with
    | none => some (a, [])
    | some (best, rem) =>
      if best.iv.endPt < a.iv.endPt then
        some (a, best :: rem)
      else
        some (best, a :: rem)

/-- Rewrite the committed allocation of virtual register `v` to `Loc.spill s`. -/
def spillVRegInAllocs (v : VReg) (s : SpillSlot) : List AllocEntry → List AllocEntry
  | [] => []
  | e :: rest =>
    if e.iv.vreg == v then
      { e with loc := .spill s } :: spillVRegInAllocs v s rest
    else
      e :: spillVRegInAllocs v s rest

/-- Single linear-scan step for incoming interval `cur`:
    1. Expire active intervals ending strictly before `cur.startPt`.
    2. If a free physical register exists, assign it to `cur`.
    3. Otherwise, run the furthest-endpoint spill heuristic:
       - If the furthest-ending active interval `victim` ends strictly after `cur`,
         evict `victim` to a fresh spill slot and give `victim.preg` to `cur`.
       - Otherwise, spill `cur` to a fresh spill slot. -/
def lsraStep (st : LsraState) (cur : Interval) : LsraState :=
  let st1 := expireOldIntervals cur.startPt st
  match st1.freeRegs with
  | r :: restFree =>
    { st1 with
      active   := { iv := cur, preg := r } :: st1.active
      freeRegs := restFree
      allocs   := { iv := cur, loc := .reg r } :: st1.allocs }
  | [] =>
    match extractMaxEnd st1.active with
    | some (victim, remActive) =>
      if cur.endPt < victim.iv.endPt then
        let s := st1.nextSpill
        let allocsSpilled := spillVRegInAllocs victim.iv.vreg s st1.allocs
        { st1 with
          active    := { iv := cur, preg := victim.preg } :: remActive
          freeRegs  := []
          allocs    := { iv := cur, loc := .reg victim.preg } :: allocsSpilled
          nextSpill := s + 1 }
      else
        let s := st1.nextSpill
        { st1 with
          allocs    := { iv := cur, loc := .spill s } :: st1.allocs
          nextSpill := s + 1 }
    | none =>
      let s := st1.nextSpill
      { st1 with
        allocs    := { iv := cur, loc := .spill s } :: st1.allocs
        nextSpill := s + 1 }

/-- Run linear-scan register allocation over a list of intervals. -/
def runLsraFrom (st : LsraState) : List Interval → LsraState
  | []        => st
  | iv :: ivs => runLsraFrom (lsraStep st iv) ivs

/-- Top-level linear-scan register allocator starting from register pool `pool`. -/
def runLsra (pool : List PReg) (ivs : List Interval) : LsraState :=
  runLsraFrom (LsraState.init pool) ivs

-- ============================================================================
-- Part 3: Core Properties, Helper Lemmas & Inductive Invariants
-- ============================================================================

/-- Primary safety property: no two distinct allocated intervals that share a
    physical register overlap. -/
def NoOverlapSameReg (allocs : List AllocEntry) : Prop :=
  ∀ e1 ∈ allocs, ∀ e2 ∈ allocs, ∀ r : PReg,
    e1.iv.vreg ≠ e2.iv.vreg →
    e1.loc = .reg r →
    e2.loc = .reg r →
    ¬ Overlaps e1.iv e2.iv

/-- Decidable check for `NoOverlapSameReg` used in executable kernel witnesses. -/
def noOverlapSameRegBool (allocs : List AllocEntry) : Bool :=
  allocs.all fun e1 =>
    allocs.all fun e2 =>
      match e1.loc, e2.loc with
      | .reg r1, .reg r2 =>
        if e1.iv.vreg != e2.iv.vreg && r1 == r2 then
          !(decide (Overlaps e1.iv e2.iv))
        else
          true
      | _, _ => true

theorem noOverlapSameReg_of_bool {allocs : List AllocEntry}
    (h : noOverlapSameRegBool allocs = true) : NoOverlapSameReg allocs := by
  intro e1 he1 e2 he2 r hne h1 h2
  unfold noOverlapSameRegBool at h
  have h1' := (List.all_eq_true.mp h) e1 he1
  have h2' := (List.all_eq_true.mp h1') e2 he2
  rw [h1, h2] at h2'
  have hneB : (e1.iv.vreg != e2.iv.vreg) = true := by
    simp [hne]
  simp [hneB] at h2'
  exact h2'

/-- Secondary safety property: no two distinct spilled intervals collide on the
    same spill slot. -/
def SpillSlotsUnique (allocs : List AllocEntry) : Prop :=
  ∀ e1 ∈ allocs, ∀ e2 ∈ allocs, ∀ s : SpillSlot,
    e1.iv.vreg ≠ e2.iv.vreg →
    e1.loc = .spill s →
    e2.loc = .spill s →
    False

/-- Every physical register assigned in `allocs` comes from `pool`. -/
def AllRegsInPool (pool : List PReg) (allocs : List AllocEntry) : Prop :=
  ∀ e ∈ allocs, ∀ r : PReg, e.loc = .reg r → r ∈ pool

/-- Pointwise formulation: at any program point `p`, at most one live interval
    occupies physical register `r`. -/
def AtMostOneLivePerPReg (allocs : List AllocEntry) : Prop :=
  ∀ p : ProgPt, ∀ r : PReg, ∀ e1 ∈ allocs, ∀ e2 ∈ allocs,
    LiveAt e1.iv p → LiveAt e2.iv p →
    e1.loc = .reg r → e2.loc = .reg r →
    e1.iv.vreg = e2.iv.vreg

theorem atMostOneLivePerPReg_of_noOverlap {allocs : List AllocEntry}
    (h : NoOverlapSameReg allocs) : AtMostOneLivePerPReg allocs := by
  intro p r e1 he1 e2 he2 hl1 hl2 hr1 hr2
  by_cases hEq : e1.iv.vreg = e2.iv.vreg
  · exact hEq
  · exfalso
    exact h e1 he1 e2 he2 r hEq hr1 hr2 (overlaps_of_live_at hl1 hl2)

/-- Complete inductive invariant maintained across every `lsraStep`. -/
structure LsraInv (pool : List PReg) (st : LsraState) : Prop where
  activeWf          : ∀ a ∈ st.active, WellFormedInterval a.iv
  allocsWf          : ∀ e ∈ st.allocs, WellFormedInterval e.iv
  activeRegsNodup   : (st.active.map ActiveEntry.preg).Nodup
  freeRegsNodup     : st.freeRegs.Nodup
  activeFreeDisj    : ∀ a ∈ st.active, a.preg ∉ st.freeRegs
  activeInPool      : ∀ a ∈ st.active, a.preg ∈ pool
  freeInPool        : ∀ r ∈ st.freeRegs, r ∈ pool
  allocsRegInPool   : AllRegsInPool pool st.allocs
  allocsVRegsNodup  : (st.allocs.map (fun e => e.iv.vreg)).Nodup
  activeInAllocs    : ∀ a ∈ st.active, AllocEntry.mk a.iv (.reg a.preg) ∈ st.allocs
  regActiveOrExp    : ∀ e ∈ st.allocs, ∀ r : PReg, e.loc = .reg r →
                        (∃ a ∈ st.active, a.iv = e.iv ∧ a.preg = r) ∨ e.iv.endPt < st.cursor
  noOverlap         : NoOverlapSameReg st.allocs
  spillBound        : ∀ e ∈ st.allocs, ∀ s : SpillSlot, e.loc = .spill s → s < st.nextSpill
  spillUnique       : SpillSlotsUnique st.allocs
  regConservation   : st.active.length + st.freeRegs.length = pool.length

-- ----------------------------------------------------------------------------
-- Helper Lemmas for `partitionExpired`
-- ----------------------------------------------------------------------------

theorem partitionExpired_mem_exp {curStart : ProgPt} {xs : List ActiveEntry}
    {a : ActiveEntry} :
    a ∈ (partitionExpired curStart xs).1 ↔ a ∈ xs ∧ a.iv.endPt < curStart := by
  induction xs with
  | nil => simp [partitionExpired]
  | cons x rest ih =>
    simp only [partitionExpired]
    split
    · next hlt =>
      simp only [List.mem_cons]
      constructor
      · intro h
        rcases h with rfl | hmem
        · exact ⟨Or.inl rfl, hlt⟩
        · have ⟨h1, h2⟩ := ih.mp hmem
          exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | hmem, h2⟩
        · exact Or.inl rfl
        · exact Or.inr (ih.mpr ⟨hmem, h2⟩)
    · next hge =>
      simp only [List.mem_cons]
      constructor
      · intro h
        have ⟨h1, h2⟩ := ih.mp h
        exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | hmem, h2⟩
        · exact absurd h2 hge
        · exact ih.mpr ⟨hmem, h2⟩

theorem partitionExpired_mem_kept {curStart : ProgPt} {xs : List ActiveEntry}
    {a : ActiveEntry} :
    a ∈ (partitionExpired curStart xs).2 ↔ a ∈ xs ∧ ¬ (a.iv.endPt < curStart) := by
  induction xs with
  | nil => simp [partitionExpired]
  | cons x rest ih =>
    simp only [partitionExpired]
    split
    · next hlt =>
      simp only [List.mem_cons]
      constructor
      · intro h
        have ⟨h1, h2⟩ := ih.mp h
        exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | hmem, h2⟩
        · exact absurd hlt h2
        · exact ih.mpr ⟨hmem, h2⟩
    · next hge =>
      simp only [List.mem_cons]
      constructor
      · intro h
        rcases h with rfl | hmem
        · exact ⟨Or.inl rfl, hge⟩
        · have ⟨h1, h2⟩ := ih.mp hmem
          exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | hmem, h2⟩
        · exact Or.inl rfl
        · exact Or.inr (ih.mpr ⟨hmem, h2⟩)

theorem partitionExpired_length {curStart : ProgPt} (xs : List ActiveEntry) :
    (partitionExpired curStart xs).1.length + (partitionExpired curStart xs).2.length = xs.length := by
  induction xs with
  | nil => simp [partitionExpired]
  | cons x rest ih =>
    simp only [partitionExpired]
    split <;> simp only [List.length_cons] <;> omega

theorem partitionExpired_nodup_and_disj {curStart : ProgPt} {xs : List ActiveEntry}
    (hnd : (xs.map ActiveEntry.preg).Nodup) :
    ((partitionExpired curStart xs).1.map ActiveEntry.preg).Nodup ∧
    ((partitionExpired curStart xs).2.map ActiveEntry.preg).Nodup ∧
    (∀ r, r ∈ (partitionExpired curStart xs).1.map ActiveEntry.preg →
          r ∉ (partitionExpired curStart xs).2.map ActiveEntry.preg) := by
  induction xs with
  | nil =>
    simp [partitionExpired]
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ⟨hnotmem, hndRest⟩ := hnd
    have ⟨hndExp, hndKept, hdisj⟩ := ih hndRest
    simp only [partitionExpired]
    split
    · next hlt =>
      refine ⟨?_, hndKept, ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hndExp⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨a, ha, hEq⟩
        have hax := (partitionExpired_mem_exp.mp ha).1
        exact hnotmem (List.mem_map.mpr ⟨a, hax, hEq⟩)
      · intro r hr hkept
        simp only [List.map_cons, List.mem_cons] at hr
        rcases hr with rfl | hrRest
        · rcases List.mem_map.mp hkept with ⟨a, ha, hEq⟩
          have hax := (partitionExpired_mem_kept.mp ha).1
          exact hnotmem (List.mem_map.mpr ⟨a, hax, hEq⟩)
        · exact hdisj r hrRest hkept
    · next hge =>
      refine ⟨hndExp, ?_, ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hndKept⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨a, ha, hEq⟩
        have hax := (partitionExpired_mem_kept.mp ha).1
        exact hnotmem (List.mem_map.mpr ⟨a, hax, hEq⟩)
      · intro r hr hkept
        simp only [List.map_cons, List.mem_cons] at hkept
        rcases hkept with rfl | hkRest
        · rcases List.mem_map.mp hr with ⟨a, ha, hEq⟩
          have hax := (partitionExpired_mem_exp.mp ha).1
          exact hnotmem (List.mem_map.mpr ⟨a, hax, hEq⟩)
        · exact hdisj r hr hkRest

-- ----------------------------------------------------------------------------
-- Helper Lemmas for `extractMaxEnd`
-- ----------------------------------------------------------------------------

theorem extractMaxEnd_none_iff {xs : List ActiveEntry} :
    extractMaxEnd xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [extractMaxEnd]
  | cons a rest =>
    simp only [extractMaxEnd]
    cases h : extractMaxEnd rest with
    | none => simp
    | some p =>
      simp only []
      split <;> simp

theorem extractMaxEnd_mem {xs : List ActiveEntry} {v : ActiveEntry} {rem : List ActiveEntry}
    (h : extractMaxEnd xs = some (v, rem)) :
    v ∈ xs ∧ (∀ a, a ∈ rem → a ∈ xs) := by
  induction xs generalizing v rem with
  | nil => simp [extractMaxEnd] at h
  | cons a rest ih =>
    simp only [extractMaxEnd] at h
    cases hrest : extractMaxEnd rest with
    | none =>
      rw [hrest] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨List.mem_cons_self, by intro x hx; cases hx⟩
    | some p =>
      rcases p with ⟨best, r2⟩
      rw [hrest] at h
      dsimp only at h
      have ⟨hbestMem, hr2Mem⟩ := ih hrest
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨List.mem_cons_self, ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact List.mem_cons_of_mem _ hbestMem
        · exact List.mem_cons_of_mem _ (hr2Mem x hx')
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨List.mem_cons_of_mem _ hbestMem, ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hr2Mem x hx')

theorem extractMaxEnd_length {xs : List ActiveEntry} {v : ActiveEntry} {rem : List ActiveEntry}
    (h : extractMaxEnd xs = some (v, rem)) :
    rem.length + 1 = xs.length := by
  induction xs generalizing v rem with
  | nil => simp [extractMaxEnd] at h
  | cons a rest ih =>
    simp only [extractMaxEnd] at h
    cases hrest : extractMaxEnd rest with
    | none =>
      rw [hrest] at h
      have hnil := extractMaxEnd_none_iff.mp hrest
      subst hnil
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    | some p =>
      rcases p with ⟨best, r2⟩
      rw [hrest] at h
      dsimp only at h
      have hlen := ih hrest
      split at h <;>
        (simp only [Option.some.injEq, Prod.mk.injEq] at h;
         rcases h with ⟨rfl, rfl⟩;
         simp only [List.length_cons]; omega)

theorem extractMaxEnd_mem_or_eq {xs : List ActiveEntry} {v : ActiveEntry} {rem : List ActiveEntry}
    (h : extractMaxEnd xs = some (v, rem)) :
    ∀ a ∈ xs, a = v ∨ a ∈ rem := by
  induction xs generalizing v rem with
  | nil => simp [extractMaxEnd] at h
  | cons x rest ih =>
    simp only [extractMaxEnd] at h
    cases hrest : extractMaxEnd rest with
    | none =>
      rw [hrest] at h
      have hnil := extractMaxEnd_none_iff.mp hrest
      subst hnil
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      intro a ha
      simp only [List.mem_singleton] at ha
      exact Or.inl ha
    | some p =>
      rcases p with ⟨best, r2⟩
      rw [hrest] at h
      dsimp only at h
      have ih' := ih hrest
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | harest
        · exact Or.inl rfl
        · rcases ih' a harest with rfl | har2
          · exact Or.inr List.mem_cons_self
          · exact Or.inr (List.mem_cons_of_mem _ har2)
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | harest
        · exact Or.inr List.mem_cons_self
        · rcases ih' a harest with rfl | har2
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ har2)

theorem extractMaxEnd_nodup_and_not_mem {xs : List ActiveEntry} {v : ActiveEntry}
    {rem : List ActiveEntry}
    (hnd : (xs.map ActiveEntry.preg).Nodup)
    (h : extractMaxEnd xs = some (v, rem)) :
    (rem.map ActiveEntry.preg).Nodup ∧ v.preg ∉ rem.map ActiveEntry.preg := by
  induction xs generalizing v rem with
  | nil => simp [extractMaxEnd] at h
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ⟨hxNotMem, hndRest⟩ := hnd
    simp only [extractMaxEnd] at h
    cases hrest : extractMaxEnd rest with
    | none =>
      rw [hrest] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp
    | some p =>
      rcases p with ⟨best, r2⟩
      rw [hrest] at h
      dsimp only at h
      have ⟨hndR2, hbestNotR2⟩ := ih hndRest hrest
      have ⟨hbestMem, hr2Mem⟩ := extractMaxEnd_mem hrest
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        constructor
        · simp only [List.map_cons, List.nodup_cons]
          exact ⟨hbestNotR2, hndR2⟩
        · simp only [List.map_cons, List.mem_cons]
          rintro (hEq | hInR2)
          · exact hxNotMem (List.mem_map.mpr ⟨best, hbestMem, hEq.symm⟩)
          · rcases List.mem_map.mp hInR2 with ⟨a, ha, hEq⟩
            exact hxNotMem (List.mem_map.mpr ⟨a, hr2Mem a ha, hEq⟩)
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        constructor
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, hndR2⟩
          intro hInR2
          rcases List.mem_map.mp hInR2 with ⟨a, ha, hEq⟩
          exact hxNotMem (List.mem_map.mpr ⟨a, hr2Mem a ha, hEq⟩)
        · simp only [List.map_cons, List.mem_cons]
          rintro (hEq | hInR2)
          · exact hxNotMem (List.mem_map.mpr ⟨best, hbestMem, hEq⟩)
          · exact hbestNotR2 hInR2

theorem extractMaxEnd_is_max {xs : List ActiveEntry} {v : ActiveEntry} {rem : List ActiveEntry}
    (h : extractMaxEnd xs = some (v, rem)) :
    ∀ a ∈ xs, a.iv.endPt ≤ v.iv.endPt := by
  induction xs generalizing v rem with
  | nil => simp [extractMaxEnd] at h
  | cons x rest ih =>
    simp only [extractMaxEnd] at h
    cases hrest : extractMaxEnd rest with
    | none =>
      rw [hrest] at h
      have hnil := extractMaxEnd_none_iff.mp hrest
      subst hnil
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      exact Nat.le_refl _
    | some p =>
      rcases p with ⟨best, r2⟩
      rw [hrest] at h
      dsimp only at h
      have ih' := ih hrest
      split at h
      · next hlt =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | harest
        · exact Nat.le_refl _
        · exact Nat.le_trans (ih' a harest) (Nat.le_of_lt hlt)
      · next hge =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | harest
        · exact Nat.le_of_not_lt hge
        · exact ih' a harest

-- ----------------------------------------------------------------------------
-- Helper Lemmas for `spillVRegInAllocs`
-- ----------------------------------------------------------------------------

theorem spillVRegInAllocs_map_iv (v : VReg) (s : SpillSlot) (xs : List AllocEntry) :
    (spillVRegInAllocs v s xs).map AllocEntry.iv = xs.map AllocEntry.iv := by
  induction xs with
  | nil => rfl
  | cons e rest ih =>
    simp only [spillVRegInAllocs]
    split <;> simp [ih]

theorem spillVRegInAllocs_map_vreg (v : VReg) (s : SpillSlot) (xs : List AllocEntry) :
    (spillVRegInAllocs v s xs).map (fun e => e.iv.vreg) = xs.map (fun e => e.iv.vreg) := by
  induction xs with
  | nil => rfl
  | cons e rest ih =>
    simp only [spillVRegInAllocs]
    split <;> simp [ih]

theorem spillVRegInAllocs_length (v : VReg) (s : SpillSlot) (xs : List AllocEntry) :
    (spillVRegInAllocs v s xs).length = xs.length := by
  have h := congrArg List.length (spillVRegInAllocs_map_iv v s xs)
  simpa using h

theorem spillVRegInAllocs_mem {v : VReg} {s : SpillSlot} {xs : List AllocEntry} {e : AllocEntry}
    (h : e ∈ spillVRegInAllocs v s xs) :
    (e ∈ xs ∧ e.iv.vreg ≠ v) ∨
    (∃ e0 ∈ xs, e0.iv = e.iv ∧ e0.iv.vreg = v ∧ e.loc = .spill s) := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    simp only [spillVRegInAllocs] at h
    split at h
    · next hEq =>
      have hv : x.iv.vreg = v := beq_iff_eq.mp hEq
      simp only [List.mem_cons] at h
      rcases h with rfl | hrest
      · exact Or.inr ⟨x, List.mem_cons_self, rfl, hv, rfl⟩
      · rcases ih hrest with ⟨h1, h2⟩ | ⟨e0, h1, h2, h3, h4⟩
        · exact Or.inl ⟨List.mem_cons_of_mem _ h1, h2⟩
        · exact Or.inr ⟨e0, List.mem_cons_of_mem _ h1, h2, h3, h4⟩
    · next hNe =>
      have hv : x.iv.vreg ≠ v := fun hEq => hNe (beq_iff_eq.mpr hEq)
      simp only [List.mem_cons] at h
      rcases h with rfl | hrest
      · exact Or.inl ⟨List.mem_cons_self, hv⟩
      · rcases ih hrest with ⟨h1, h2⟩ | ⟨e0, h1, h2, h3, h4⟩
        · exact Or.inl ⟨List.mem_cons_of_mem _ h1, h2⟩
        · exact Or.inr ⟨e0, List.mem_cons_of_mem _ h1, h2, h3, h4⟩

theorem spillVRegInAllocs_mem_of_ne {v : VReg} {s : SpillSlot} {xs : List AllocEntry}
    {e : AllocEntry} (he : e ∈ xs) (hne : e.iv.vreg ≠ v) :
    e ∈ spillVRegInAllocs v s xs := by
  induction xs with
  | nil => cases he
  | cons x rest ih =>
    simp only [spillVRegInAllocs]
    simp only [List.mem_cons] at he
    rcases he with rfl | hrest
    · have hbeq : (e.iv.vreg == v) = false := beq_false_of_ne hne
      simp [hbeq]
    · split
      · exact List.mem_cons_of_mem _ (ih hrest)
      · exact List.mem_cons_of_mem _ (ih hrest)

-- ----------------------------------------------------------------------------
-- Helper Lemma: `Nodup` of `append`
-- ----------------------------------------------------------------------------

theorem nodup_append_of_disj {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hdisj : ∀ x ∈ l1, x ∉ l2) :
    (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => simpa using h2
  | cons a rest ih =>
    simp only [List.nodup_cons] at h1
    simp only [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih h1.2 (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))⟩
    intro hmem
    rcases List.mem_append.mp hmem with hInRest | hInL2
    · exact h1.1 hInRest
    · exact hdisj a List.mem_cons_self hInL2

-- ----------------------------------------------------------------------------
-- Invariant Initialization & Preservation
-- ----------------------------------------------------------------------------

theorem lsraInv_init {pool : List PReg} (hnd : pool.Nodup) :
    LsraInv pool (LsraState.init pool) := by
  refine
    { activeWf         := by intro a ha; cases ha
      allocsWf         := by intro e he; cases he
      activeRegsNodup  := List.nodup_nil
      freeRegsNodup    := hnd
      activeFreeDisj   := by intro a ha; cases ha
      activeInPool     := by intro a ha; cases ha
      freeInPool       := by intro r hr; exact hr
      allocsRegInPool  := by intro e he; cases he
      allocsVRegsNodup := List.nodup_nil
      activeInAllocs   := by intro a ha; cases ha
      regActiveOrExp   := by intro e he; cases he
      noOverlap        := by intro e1 he1; cases he1
      spillBound       := by intro e he; cases he
      spillUnique      := by intro e1 he1; cases he1
      regConservation  := by simp [LsraState.init] }

theorem lsraInv_expireOldIntervals {pool : List PReg} {st : LsraState} {curStart : ProgPt}
    (hinv : LsraInv pool st) (hcur : st.cursor ≤ curStart) :
    LsraInv pool (expireOldIntervals curStart st) := by
  unfold expireOldIntervals
  have hpart := partitionExpired_nodup_and_disj (curStart := curStart) hinv.activeRegsNodup
  have hndExp := hpart.1
  have hndKept := hpart.2.1
  have hdisjExpKept := hpart.2.2
  have hexpDisjFree :
      ∀ r ∈ (partitionExpired curStart st.active).1.map ActiveEntry.preg, r ∉ st.freeRegs := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨a, ha, rfl⟩
    have haAct := (partitionExpired_mem_exp.mp ha).1
    exact hinv.activeFreeDisj a haAct
  refine
    { activeWf := by
        intro a ha
        exact hinv.activeWf a (partitionExpired_mem_kept.mp ha).1
      allocsWf := hinv.allocsWf
      activeRegsNodup := hndKept
      freeRegsNodup := nodup_append_of_disj hndExp hinv.freeRegsNodup hexpDisjFree
      activeFreeDisj := by
        intro a ha hmem
        rcases List.mem_append.mp hmem with hInExp | hInFree
        · exact hdisjExpKept a.preg hInExp (List.mem_map.mpr ⟨a, ha, rfl⟩)
        · exact hinv.activeFreeDisj a (partitionExpired_mem_kept.mp ha).1 hInFree
      activeInPool := by
        intro a ha
        exact hinv.activeInPool a (partitionExpired_mem_kept.mp ha).1
      freeInPool := by
        intro r hr
        rcases List.mem_append.mp hr with hInExp | hInFree
        · rcases List.mem_map.mp hInExp with ⟨a, ha, rfl⟩
          exact hinv.activeInPool a (partitionExpired_mem_exp.mp ha).1
        · exact hinv.freeInPool r hInFree
      allocsRegInPool := hinv.allocsRegInPool
      allocsVRegsNodup := hinv.allocsVRegsNodup
      activeInAllocs := by
        intro a ha
        exact hinv.activeInAllocs a (partitionExpired_mem_kept.mp ha).1
      regActiveOrExp := by
        intro e he r hloc
        rcases hinv.regActiveOrExp e he r hloc with ⟨a, ha, hivEq, hpregEq⟩ | hexp
        · by_cases hlt : a.iv.endPt < curStart
          · exact Or.inr (hivEq ▸ hlt)
          · exact Or.inl ⟨a, partitionExpired_mem_kept.mpr ⟨ha, hlt⟩, hivEq, hpregEq⟩
        · exact Or.inr (Nat.lt_of_lt_of_le hexp hcur)
      noOverlap := hinv.noOverlap
      spillBound := hinv.spillBound
      spillUnique := hinv.spillUnique
      regConservation := by
        simp only [List.length_append, List.length_map]
        have hlen := partitionExpired_length (curStart := curStart) st.active
        have hcons := hinv.regConservation
        omega }

/-- Helper: if `v` is not in `allocs.map vreg`, then no element of `allocs` has `iv.vreg = v`. -/
theorem vreg_ne_of_not_mem {allocs : List AllocEntry} {v : VReg}
    (hnot : v ∉ allocs.map (fun e => e.iv.vreg)) :
    ∀ e ∈ allocs, e.iv.vreg ≠ v := by
  intro e he hEq
  exact hnot (List.mem_map.mpr ⟨e, he, hEq⟩)

/-- Helper: in `LsraInv`, if `a1, a2 ∈ active` have the same `vreg`, then `a1 = a2`. -/
theorem active_eq_of_vreg_eq {pool : List PReg} {st : LsraState}
    (hinv : LsraInv pool st) {a1 a2 : ActiveEntry}
    (h1 : a1 ∈ st.active) (h2 : a2 ∈ st.active) (hv : a1.iv.vreg = a2.iv.vreg) :
    a1 = a2 := by
  have hm1 := hinv.activeInAllocs a1 h1
  have hm2 := hinv.activeInAllocs a2 h2
  have hnd := hinv.allocsVRegsNodup
  have aux : ∀ (l : List AllocEntry), (l.map (fun e => e.iv.vreg)).Nodup →
      ∀ x ∈ l, ∀ y ∈ l, x.iv.vreg = y.iv.vreg → x = y := by
    intro l
    induction l with
    | nil => intro _ x hx; cases hx
    | cons z rest ih =>
      intro hndL x hx y hy hxy
      simp only [List.map_cons, List.nodup_cons] at hndL
      simp only [List.mem_cons] at hx hy
      rcases hx with rfl | hx'
      · rcases hy with rfl | hy'
        · rfl
        · exfalso
          exact hndL.1 (List.mem_map.mpr ⟨y, hy', hxy.symm⟩)
      · rcases hy with rfl | hy'
        · exfalso
          exact hndL.1 (List.mem_map.mpr ⟨x, hx', hxy⟩)
        · exact ih hndL.2 x hx' y hy' hxy
  have hEntryEq := aux st.allocs hnd ⟨a1.iv, .reg a1.preg⟩ hm1 ⟨a2.iv, .reg a2.preg⟩ hm2 hv
  cases a1; cases a2
  simp only [AllocEntry.mk.injEq, Loc.reg.injEq] at hEntryEq
  rcases hEntryEq with ⟨rfl, rfl⟩
  rfl

/-- Main step preservation theorem: `lsraStep` preserves all 15 clauses of `LsraInv`. -/
theorem lsraInv_step {pool : List PReg} {st : LsraState} {cur : Interval}
    (hinv : LsraInv pool st)
    (hwf : WellFormedInterval cur)
    (hcur : st.cursor ≤ cur.startPt)
    (hfresh : cur.vreg ∉ st.allocs.map (fun e => e.iv.vreg)) :
    LsraInv pool (lsraStep st cur) := by
  have h1 : LsraInv pool (expireOldIntervals cur.startPt st) :=
    lsraInv_expireOldIntervals hinv hcur
  let st1 : LsraState := expireOldIntervals cur.startPt st
  have hst1Cursor : st1.cursor = cur.startPt := rfl
  have hst1Allocs : st1.allocs = st.allocs := rfl
  have hfresh1 : cur.vreg ∉ st1.allocs.map (fun e => e.iv.vreg) := by
    simpa [hst1Allocs] using hfresh
  change LsraInv pool (
    match st1.freeRegs with
    | r :: restFree =>
      { st1 with
        active   := { iv := cur, preg := r } :: st1.active
        freeRegs := restFree
        allocs   := { iv := cur, loc := .reg r } :: st1.allocs }
    | [] =>
      match extractMaxEnd st1.active with
      | some (victim, remActive) =>
        if cur.endPt < victim.iv.endPt then
          let s := st1.nextSpill
          let allocsSpilled := spillVRegInAllocs victim.iv.vreg s st1.allocs
          { st1 with
            active    := { iv := cur, preg := victim.preg } :: remActive
            freeRegs  := []
            allocs    := { iv := cur, loc := .reg victim.preg } :: allocsSpilled
            nextSpill := s + 1 }
        else
          let s := st1.nextSpill
          { st1 with
            allocs    := { iv := cur, loc := .spill s } :: st1.allocs
            nextSpill := s + 1 }
      | none =>
        let s := st1.nextSpill
        { st1 with
          allocs    := { iv := cur, loc := .spill s } :: st1.allocs
          nextSpill := s + 1 })
  cases hfree : st1.freeRegs with
  | cons r restFree =>
    have hrInFree : r ∈ st1.freeRegs := by rw [hfree]; exact List.mem_cons_self
    have hndFree := h1.freeRegsNodup
    rw [hfree, List.nodup_cons] at hndFree
    have hrNotInRest : r ∉ restFree := hndFree.1
    have hndRest : restFree.Nodup := hndFree.2
    have hrNotActive : r ∉ st1.active.map ActiveEntry.preg := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨a, ha, hEq⟩
      exact h1.activeFreeDisj a ha (hEq ▸ hrInFree)
    have hNoOverlapCur : ∀ e ∈ st1.allocs, e.loc = .reg r → ¬ Overlaps e.iv cur := by
      intro e he hloc
      rcases h1.regActiveOrExp e he r hloc with ⟨a, ha, _, hpregEq⟩ | hexp
      · exfalso
        exact hrNotActive (List.mem_map.mpr ⟨a, ha, hpregEq⟩)
      · rw [hst1Cursor] at hexp
        exact not_overlaps_of_end_lt_start hexp
    refine
      { activeWf := by
          intro a ha
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha'
          · exact hwf
          · exact h1.activeWf a ha'
        allocsWf := by
          intro e he
          simp only [List.mem_cons] at he
          rcases he with rfl | he'
          · exact hwf
          · exact h1.allocsWf e he'
        activeRegsNodup := by
          simp only [List.map_cons, List.nodup_cons]
          exact ⟨hrNotActive, h1.activeRegsNodup⟩
        freeRegsNodup := hndRest
        activeFreeDisj := by
          intro a ha hmem
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha'
          · exact hrNotInRest hmem
          · exact h1.activeFreeDisj a ha' (by rw [hfree]; exact List.mem_cons_of_mem _ hmem)
        activeInPool := by
          intro a ha
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha'
          · exact h1.freeInPool r hrInFree
          · exact h1.activeInPool a ha'
        freeInPool := by
          intro r' hr'
          exact h1.freeInPool r' (by rw [hfree]; exact List.mem_cons_of_mem _ hr')
        allocsRegInPool := by
          intro e he r' hloc
          simp only [List.mem_cons] at he
          rcases he with rfl | he'
          · cases hloc
            exact h1.freeInPool r hrInFree
          · exact h1.allocsRegInPool e he' r' hloc
        allocsVRegsNodup := by
          simp only [List.map_cons, List.nodup_cons]
          exact ⟨hfresh1, h1.allocsVRegsNodup⟩
        activeInAllocs := by
          intro a ha
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (h1.activeInAllocs a ha')
        regActiveOrExp := by
          intro e he r' hloc
          simp only [List.mem_cons] at he
          rcases he with rfl | he'
          · cases hloc
            exact Or.inl ⟨⟨cur, r⟩, List.mem_cons_self, rfl, rfl⟩
          · rcases h1.regActiveOrExp e he' r' hloc with ⟨a, ha, hivEq, hpregEq⟩ | hexp
            · exact Or.inl ⟨a, List.mem_cons_of_mem _ ha, hivEq, hpregEq⟩
            · exact Or.inr hexp
        noOverlap := by
          intro e1 he1 e2 he2 r' hne hloc1 hloc2
          simp only [List.mem_cons] at he1 he2
          rcases he1 with rfl | he1' <;> rcases he2 with rfl | he2'
          · exact absurd rfl hne
          · cases hloc1
            exact fun ho => hNoOverlapCur e2 he2' hloc2 (overlaps_symm ho)
          · cases hloc2
            exact hNoOverlapCur e1 he1' hloc1
          · exact h1.noOverlap e1 he1' e2 he2' r' hne hloc1 hloc2
        spillBound := by
          intro e he s hloc
          simp only [List.mem_cons] at he
          rcases he with rfl | he'
          · cases hloc
          · exact h1.spillBound e he' s hloc
        spillUnique := by
          intro e1 he1 e2 he2 s hne hloc1 hloc2
          simp only [List.mem_cons] at he1 he2
          rcases he1 with rfl | he1' <;> rcases he2 with rfl | he2'
          · cases hloc1
          · cases hloc1
          · cases hloc2
          · exact h1.spillUnique e1 he1' e2 he2' s hne hloc1 hloc2
        regConservation := by
          have hcons : st1.active.length + st1.freeRegs.length = pool.length := h1.regConservation
          rw [hfree, List.length_cons] at hcons
          simp only [List.length_cons]
          omega }
  | nil =>
    cases hmax : extractMaxEnd st1.active with
    | none =>
      refine
        { activeWf := h1.activeWf
          allocsWf := by
            intro e he
            simp only [List.mem_cons] at he
            rcases he with rfl | he'
            · exact hwf
            · exact h1.allocsWf e he'
          activeRegsNodup := h1.activeRegsNodup
          freeRegsNodup := List.nodup_nil
          activeFreeDisj := by intro a _ hmem; cases hmem
          activeInPool := h1.activeInPool
          freeInPool := by intro r hr; cases hr
          allocsRegInPool := by
            intro e he r' hloc
            simp only [List.mem_cons] at he
            rcases he with rfl | he'
            · cases hloc
            · exact h1.allocsRegInPool e he' r' hloc
          allocsVRegsNodup := by
            simp only [List.map_cons, List.nodup_cons]
            exact ⟨hfresh1, h1.allocsVRegsNodup⟩
          activeInAllocs := by
            intro a ha
            exact List.mem_cons_of_mem _ (h1.activeInAllocs a ha)
          regActiveOrExp := by
            intro e he r' hloc
            simp only [List.mem_cons] at he
            rcases he with rfl | he'
            · cases hloc
            · exact h1.regActiveOrExp e he' r' hloc
          noOverlap := by
            intro e1 he1 e2 he2 r' hne hloc1 hloc2
            simp only [List.mem_cons] at he1 he2
            rcases he1 with rfl | he1' <;> rcases he2 with rfl | he2'
            · cases hloc1
            · cases hloc1
            · cases hloc2
            · exact h1.noOverlap e1 he1' e2 he2' r' hne hloc1 hloc2
          spillBound := by
            intro e he s hloc
            simp only [List.mem_cons] at he
            rcases he with rfl | he'
            · cases hloc
              exact Nat.lt_succ_self _
            · exact Nat.lt_trans (h1.spillBound e he' s hloc) (Nat.lt_succ_self _)
          spillUnique := by
            intro e1 he1 e2 he2 s hne hloc1 hloc2
            simp only [List.mem_cons] at he1 he2
            rcases he1 with rfl | he1' <;> rcases he2 with rfl | he2'
            · exact absurd rfl hne
            · cases hloc1
              have hlt := h1.spillBound e2 he2' st1.nextSpill hloc2
              exact Nat.lt_irrefl _ hlt
            · cases hloc2
              have hlt := h1.spillBound e1 he1' st1.nextSpill hloc1
              exact Nat.lt_irrefl _ hlt
            · exact h1.spillUnique e1 he1' e2 he2' s hne hloc1 hloc2
          regConservation := by
            have hcons : st1.active.length + st1.freeRegs.length = pool.length := h1.regConservation
            rw [hfree] at hcons
            simpa using hcons }
    | some p =>
      rcases p with ⟨victim, remActive⟩
      by_cases hevict : cur.endPt < victim.iv.endPt
      · simp only [hevict, ↓reduceIte]
        have ⟨hvicMem, hremSub⟩ := extractMaxEnd_mem hmax
        have ⟨hndRem, hvicNotRem⟩ := extractMaxEnd_nodup_and_not_mem h1.activeRegsNodup hmax
        have hlenMax := extractMaxEnd_length hmax
        have hmemOrEq := extractMaxEnd_mem_or_eq hmax
        have hNoOverlapCur :
            ∀ e ∈ spillVRegInAllocs victim.iv.vreg st1.nextSpill st1.allocs,
              e.loc = .reg victim.preg → ¬ Overlaps e.iv cur := by
          intro e he hloc
          rcases spillVRegInAllocs_mem he with ⟨heOld, hneVic⟩ | ⟨_, _, _, _, hsp⟩
          · rcases h1.regActiveOrExp e heOld victim.preg hloc with ⟨a, ha, hivEq, hpregEq⟩ | hexp
            · rcases hmemOrEq a ha with rfl | haRem
              · exfalso
                exact hneVic (by rw [← hivEq])
              · exfalso
                exact hvicNotRem (List.mem_map.mpr ⟨a, haRem, hpregEq⟩)
            · rw [hst1Cursor] at hexp
              exact not_overlaps_of_end_lt_start hexp
          · rw [hsp] at hloc
            cases hloc
        refine
          { activeWf := by
              intro a ha
              simp only [List.mem_cons] at ha
              rcases ha with rfl | ha'
              · exact hwf
              · exact h1.activeWf a (hremSub a ha')
            allocsWf := by
              intro e he
              simp only [List.mem_cons] at he
              rcases he with rfl | he'
              · exact hwf
              · rcases spillVRegInAllocs_mem he' with ⟨heOld, _⟩ | ⟨e0, he0, hivEq, _, _⟩
                · exact h1.allocsWf e heOld
                · rw [← hivEq]
                  exact h1.allocsWf e0 he0
            activeRegsNodup := by
              simp only [List.map_cons, List.nodup_cons]
              exact ⟨hvicNotRem, hndRem⟩
            freeRegsNodup := List.nodup_nil
            activeFreeDisj := by
              intro a _ hmem
              cases hmem
            activeInPool := by
              intro a ha
              simp only [List.mem_cons] at ha
              rcases ha with rfl | ha'
              · exact h1.activeInPool victim hvicMem
              · exact h1.activeInPool a (hremSub a ha')
            freeInPool := by
              intro r hr
              cases hr
            allocsRegInPool := by
              intro e he r' hloc
              simp only [List.mem_cons] at he
              rcases he with rfl | he'
              · cases hloc
                exact h1.activeInPool victim hvicMem
              · rcases spillVRegInAllocs_mem he' with ⟨heOld, _⟩ | ⟨_, _, _, _, hsp⟩
                · exact h1.allocsRegInPool e heOld r' hloc
                · rw [hsp] at hloc; cases hloc
            allocsVRegsNodup := by
              simp only [List.map_cons, List.nodup_cons, spillVRegInAllocs_map_vreg]
              exact ⟨hfresh1, h1.allocsVRegsNodup⟩
            activeInAllocs := by
              intro a ha
              simp only [List.mem_cons] at ha
              rcases ha with rfl | ha'
              · exact List.mem_cons_self
              · apply List.mem_cons_of_mem
                apply spillVRegInAllocs_mem_of_ne (h1.activeInAllocs a (hremSub a ha'))
                intro hvEq
                have haEqVic := active_eq_of_vreg_eq h1 (hremSub a ha') hvicMem hvEq
                subst haEqVic
                exact hvicNotRem (List.mem_map.mpr ⟨a, ha', rfl⟩)
            regActiveOrExp := by
              intro e he r' hloc
              simp only [List.mem_cons] at he
              rcases he with rfl | he'
              · cases hloc
                exact Or.inl ⟨⟨cur, victim.preg⟩, List.mem_cons_self, rfl, rfl⟩
              · rcases spillVRegInAllocs_mem he' with ⟨heOld, hneVic⟩ | ⟨_, _, _, _, hsp⟩
                · rcases h1.regActiveOrExp e heOld r' hloc with ⟨a, ha, hivEq, hpregEq⟩ | hexp
                  · rcases hmemOrEq a ha with rfl | haRem
                    · exfalso
                      exact hneVic (by rw [← hivEq])
                    · exact Or.inl ⟨a, List.mem_cons_of_mem _ haRem, hivEq, hpregEq⟩
                  · exact Or.inr hexp
                · rw [hsp] at hloc; cases hloc
            noOverlap := by
              intro e1 he1 e2 he2 r' hne hloc1 hloc2
              simp only [List.mem_cons] at he1 he2
              rcases he1 with rfl | he1' <;> rcases he2 with rfl | he2'
              · exact absurd rfl hne
              · cases hloc1
                exact fun ho => hNoOverlapCur e2 he2' hloc2 (overlaps_symm ho)
              · cases hloc2
                exact hNoOverlapCur e1 he1' hloc1
              · rcases spillVRegInAllocs_mem he1' with ⟨he1Old, _⟩ | ⟨_, _, _, _, hsp⟩
                · rcases spillVRegInAllocs_mem he2' with ⟨he2Old, _⟩ | ⟨_, _, _, _, hsp2⟩
                  · exact h1.noOverlap e1 he1Old e2 he2Old r' hne hloc1 hloc2
                  · rw [hsp2] at hloc2; cases hloc2
                · rw [hsp] at hloc1; cases hloc1
            spillBound := by
              intro e he s hloc
              simp only [List.mem_cons] at he
              rcases he with rfl | he'
              · cases hloc
              · rcases spillVRegInAllocs_mem he' with ⟨heOld, _⟩ | ⟨_, _, _, _, hsp⟩
                · exact Nat.lt_trans (h1.spillBound e heOld s hloc) (Nat.lt_succ_self _)
                · rw [hsp] at hloc
                  cases hloc
                  exact Nat.lt_succ_self _
            spillUnique := by
              intro e1 he1 e2 he2 s hne hloc1 hloc2
              simp only [List.mem_cons] at he1 he2
              rcases he1 with rfl | he1' <;> rcases he2 with rfl | he2'
              · cases hloc1
              · cases hloc1
              · cases hloc2
              · rcases spillVRegInAllocs_mem he1' with ⟨he1Old, _⟩ | ⟨e01, _, hiv1, hv1, hsp1⟩
                · rcases spillVRegInAllocs_mem he2' with ⟨he2Old, _⟩ | ⟨_, _, _, _, hsp2⟩
                  · exact h1.spillUnique e1 he1Old e2 he2Old s hne hloc1 hloc2
                  · rw [hsp2] at hloc2; cases hloc2
                    have hlt := h1.spillBound e1 he1Old st1.nextSpill hloc1
                    exact Nat.lt_irrefl _ hlt
                · rcases spillVRegInAllocs_mem he2' with ⟨he2Old, _⟩ | ⟨e02, _, hiv2, hv2, _⟩
                  · rw [hsp1] at hloc1; cases hloc1
                    have hlt := h1.spillBound e2 he2Old st1.nextSpill hloc2
                    exact Nat.lt_irrefl _ hlt
                  · have h1v : e1.iv.vreg = victim.iv.vreg := by rw [← hiv1]; exact hv1
                    have h2v : e2.iv.vreg = victim.iv.vreg := by rw [← hiv2]; exact hv2
                    exact hne (h1v.trans h2v.symm)
            regConservation := by
              have hcons : st1.active.length + st1.freeRegs.length = pool.length := h1.regConservation
              rw [hfree] at hcons
              simp only [List.length_cons, List.length_nil] at hcons ⊢
              omega }
      · simp only [hevict, ↓reduceIte]
        refine
          { activeWf := h1.activeWf
            allocsWf := by
              intro e he
              simp only [List.mem_cons] at he
              rcases he with rfl | he'
              · exact hwf
              · exact h1.allocsWf e he'
            activeRegsNodup := h1.activeRegsNodup
            freeRegsNodup := List.nodup_nil
            activeFreeDisj := by intro a _ hmem; cases hmem
            activeInPool := h1.activeInPool
            freeInPool := by intro r hr; cases hr
            allocsRegInPool := by
              intro e he r' hloc
              simp only [List.mem_cons] at he
              rcases he with rfl | he'
              · cases hloc
              · exact h1.allocsRegInPool e he' r' hloc
            allocsVRegsNodup := by
              simp only [List.map_cons, List.nodup_cons]
              exact ⟨hfresh1, h1.allocsVRegsNodup⟩
            activeInAllocs := by
              intro a ha
              exact List.mem_cons_of_mem _ (h1.activeInAllocs a ha)
            regActiveOrExp := by
              intro e he r' hloc
              simp only [List.mem_cons] at he
              rcases he with rfl | he'
              · cases hloc
              · exact h1.regActiveOrExp e he' r' hloc
            noOverlap := by
              intro e1 he1 e2 he2 r' hne hloc1 hloc2
              simp only [List.mem_cons] at he1 he2
              rcases he1 with rfl | he1' <;> rcases he2 with rfl | he2'
              · cases hloc1
              · cases hloc1
              · cases hloc2
              · exact h1.noOverlap e1 he1' e2 he2' r' hne hloc1 hloc2
            spillBound := by
              intro e he s hloc
              simp only [List.mem_cons] at he
              rcases he with rfl | he'
              · cases hloc
                exact Nat.lt_succ_self _
              · exact Nat.lt_trans (h1.spillBound e he' s hloc) (Nat.lt_succ_self _)
            spillUnique := by
              intro e1 he1 e2 he2 s hne hloc1 hloc2
              simp only [List.mem_cons] at he1 he2
              rcases he1 with rfl | he1' <;> rcases he2 with rfl | he2'
              · exact absurd rfl hne
              · cases hloc1
                have hlt := h1.spillBound e2 he2' st1.nextSpill hloc2
                exact Nat.lt_irrefl _ hlt
              · cases hloc2
                have hlt := h1.spillBound e1 he1' st1.nextSpill hloc1
                exact Nat.lt_irrefl _ hlt
              · exact h1.spillUnique e1 he1' e2 he2' s hne hloc1 hloc2
            regConservation := by
              have hcons : st1.active.length + st1.freeRegs.length = pool.length := h1.regConservation
              rw [hfree] at hcons
              simpa using hcons }

-- ----------------------------------------------------------------------------
-- Coverage & Multi-Step Induction
-- ----------------------------------------------------------------------------

theorem lsraStep_cursor (st : LsraState) (cur : Interval) :
    (lsraStep st cur).cursor = cur.startPt := by
  unfold lsraStep
  dsimp only
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem lsraStep_allocs_map_iv (st : LsraState) (cur : Interval) :
    (lsraStep st cur).allocs.map AllocEntry.iv = cur :: st.allocs.map AllocEntry.iv := by
  unfold lsraStep
  dsimp only
  split
  · rfl
  · split
    · split
      · simp [spillVRegInAllocs_map_iv, expireOldIntervals]
      · rfl
    · rfl

theorem lsraStep_allocs_map_vreg (st : LsraState) (cur : Interval) :
    (lsraStep st cur).allocs.map (fun e => e.iv.vreg) =
      cur.vreg :: st.allocs.map (fun e => e.iv.vreg) := by
  have h := congrArg (List.map Interval.vreg) (lsraStep_allocs_map_iv st cur)
  simp only [List.map_map, List.map_cons] at h
  exact h

theorem runLsraFrom_allocs_map_iv (st : LsraState) (ivs : List Interval) :
    (runLsraFrom st ivs).allocs.map AllocEntry.iv =
      ivs.reverse ++ st.allocs.map AllocEntry.iv := by
  induction ivs generalizing st with
  | nil => simp [runLsraFrom]
  | cons iv rest ih =>
    simp only [runLsraFrom, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [ih (lsraStep st iv), lsraStep_allocs_map_iv]

theorem runLsra_allocs_map_iv (pool : List PReg) (ivs : List Interval) :
    (runLsra pool ivs).allocs.map AllocEntry.iv = ivs.reverse := by
  simpa [runLsra, LsraState.init] using runLsraFrom_allocs_map_iv (LsraState.init pool) ivs

/-- Every input interval is allocated in the final `allocs` list. -/
theorem runLsra_complete (pool : List PReg) (ivs : List Interval) :
    ∀ iv ∈ ivs, ∃ loc : Loc, AllocEntry.mk iv loc ∈ (runLsra pool ivs).allocs := by
  intro iv hiv
  have hrev : iv ∈ (runLsra pool ivs).allocs.map AllocEntry.iv := by
    rw [runLsra_allocs_map_iv]
    exact List.mem_reverse.mpr hiv
  rcases List.mem_map.mp hrev with ⟨e, he, rfl⟩
  exact ⟨e.loc, he⟩

/-- Exact cardinality preservation: output allocation count equals input interval count. -/
theorem runLsra_allocs_length (pool : List PReg) (ivs : List Interval) :
    (runLsra pool ivs).allocs.length = ivs.length := by
  have h := congrArg List.length (runLsra_allocs_map_iv pool ivs)
  simpa using h

/-- Multi-step invariant preservation over any sorted, well-formed, distinct-vreg list. -/
theorem lsraInv_runLsraFrom {pool : List PReg} {st : LsraState} {ivs : List Interval}
    (hinv : LsraInv pool st)
    (hwf : AllWellFormed ivs)
    (hsort : SortedFrom st.cursor ivs)
    (hdist : DistinctVRegs ivs)
    (hdisj : ∀ iv ∈ ivs, iv.vreg ∉ st.allocs.map (fun e => e.iv.vreg)) :
    LsraInv pool (runLsraFrom st ivs) := by
  induction ivs generalizing st with
  | nil => exact hinv
  | cons iv rest ih =>
    have hwfIv : WellFormedInterval iv := hwf iv List.mem_cons_self
    have hwfRest : AllWellFormed rest := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have hle : st.cursor ≤ iv.startPt := hsort.1
    have hsortRest : SortedFrom iv.startPt rest := hsort.2
    simp only [DistinctVRegs, List.map_cons, List.nodup_cons] at hdist
    have hivNotInRest : iv.vreg ∉ rest.map Interval.vreg := hdist.1
    have hdistRest : DistinctVRegs rest := hdist.2
    have hfreshIv : iv.vreg ∉ st.allocs.map (fun e => e.iv.vreg) := hdisj iv List.mem_cons_self
    have hinv' := lsraInv_step hinv hwfIv hle hfreshIv
    apply ih hinv' hwfRest (by rw [lsraStep_cursor]; exact hsortRest) hdistRest
    intro x hx hmem
    rw [lsraStep_allocs_map_vreg] at hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with hEq | hInOld
    · exact hivNotInRest (List.mem_map.mpr ⟨x, hx, hEq⟩)
    · exact hdisj x (List.mem_cons_of_mem _ hx) hInOld

/-- Top-level inductive invariant theorem for `runLsra`. -/
theorem lsraInv_runLsra {pool : List PReg} {ivs : List Interval}
    (hpool : pool.Nodup)
    (hwf : AllWellFormed ivs)
    (hsort : SortedByStart ivs)
    (hdist : DistinctVRegs ivs) :
    LsraInv pool (runLsra pool ivs) := by
  apply lsraInv_runLsraFrom (lsraInv_init hpool) hwf
  · exact sortedFrom_of_sortedByStart hsort
  · exact hdist
  · intro iv _ hmem
    cases hmem

/-- **Main Theorem (Non-Overlap Soundness)**:
    Linear-scan register allocation never assigns the same physical register
    to two distinct overlapping live intervals. -/
theorem lsra_no_overlap_sound {pool : List PReg} {ivs : List Interval}
    (hpool : pool.Nodup)
    (hwf : AllWellFormed ivs)
    (hsort : SortedByStart ivs)
    (hdist : DistinctVRegs ivs) :
    NoOverlapSameReg (runLsra pool ivs).allocs :=
  (lsraInv_runLsra hpool hwf hsort hdist).noOverlap

/-- **Pointwise Uniqueness Corollary**:
    At every program point `p` and physical register `r`, at most one live
    interval is assigned to `r`. -/
theorem lsra_at_most_one_live_per_preg {pool : List PReg} {ivs : List Interval}
    (hpool : pool.Nodup)
    (hwf : AllWellFormed ivs)
    (hsort : SortedByStart ivs)
    (hdist : DistinctVRegs ivs) :
    AtMostOneLivePerPReg (runLsra pool ivs).allocs :=
  atMostOneLivePerPReg_of_noOverlap (lsra_no_overlap_sound hpool hwf hsort hdist)

/-- **Interval-Graph Proper Coloring Corollary**:
    Any two overlapping distinct intervals that both receive physical registers
    receive distinct physical registers from `pool`. -/
theorem lsra_proper_interval_coloring {pool : List PReg} {ivs : List Interval}
    (hpool : pool.Nodup)
    (hwf : AllWellFormed ivs)
    (hsort : SortedByStart ivs)
    (hdist : DistinctVRegs ivs)
    {e1 e2 : AllocEntry} {r1 r2 : PReg}
    (h1 : e1 ∈ (runLsra pool ivs).allocs)
    (h2 : e2 ∈ (runLsra pool ivs).allocs)
    (hne : e1.iv.vreg ≠ e2.iv.vreg)
    (hov : Overlaps e1.iv e2.iv)
    (hl1 : e1.loc = .reg r1)
    (hl2 : e2.loc = .reg r2) :
    r1 ≠ r2 ∧ r1 ∈ pool ∧ r2 ∈ pool := by
  have hinv := lsraInv_runLsra hpool hwf hsort hdist
  refine ⟨?_, hinv.allocsRegInPool e1 h1 r1 hl1, hinv.allocsRegInPool e2 h2 r2 hl2⟩
  intro hEq
  subst hEq
  exact hinv.noOverlap e1 h1 e2 h2 r1 hne hl1 hl2 hov

/-- **Active Capacity Bound**:
    The number of simultaneously active register-resident intervals never exceeds `pool.length`. -/
theorem lsra_active_le_pool {pool : List PReg} {ivs : List Interval}
    (hpool : pool.Nodup)
    (hwf : AllWellFormed ivs)
    (hsort : SortedByStart ivs)
    (hdist : DistinctVRegs ivs) :
    (runLsra pool ivs).active.length ≤ pool.length := by
  have hcons := (lsraInv_runLsra hpool hwf hsort hdist).regConservation
  omega

-- ============================================================================
-- Part 4: Operational Register-File & Spill-Slot Non-Interference Semantics
-- ============================================================================

/-- Abstract machine state holding physical registers, spill slots, and ideal
    virtual-register reference values. -/
structure MachState where
  regFile   : PReg → Val
  spillFile : SpillSlot → Val
  vregEnv   : VReg → Val

/-- Read the value stored at allocated location `loc`. -/
def MachState.readLoc (ms : MachState) : Loc → Val
  | .reg r   => ms.regFile r
  | .spill s => ms.spillFile s

/-- Write `val` to allocated location `loc` and simultaneously update the ideal
    reference environment for virtual register `v`. -/
def MachState.writeVReg (ms : MachState) (v : VReg) (loc : Loc) (val : Val) : MachState :=
  match loc with
  | .reg r =>
    { ms with
      regFile := fun r' => if r' = r then val else ms.regFile r'
      vregEnv := fun v' => if v' = v then val else ms.vregEnv v' }
  | .spill s =>
    { ms with
      spillFile := fun s' => if s' = s then val else ms.spillFile s'
      vregEnv   := fun v' => if v' = v then val else ms.vregEnv v' }

/-- Simulation invariant at program point `p`: every allocated interval live at `p`
    has its physical storage (`regFile` or `spillFile`) equal to `vregEnv`. -/
def StateSimulates (allocs : List AllocEntry) (p : ProgPt) (ms : MachState) : Prop :=
  ∀ e ∈ allocs, LiveAt e.iv p → ms.readLoc e.loc = ms.vregEnv e.iv.vreg

/-- **Operational Non-Interference Theorem**:
    Writing a new value to a live interval `e` at program point `p` preserves
    the exact simulation invariant for EVERY live interval `e' ∈ allocs` at `p`. -/
theorem lsra_write_preserves_simulation {pool : List PReg} {ivs : List Interval}
    (hpool : pool.Nodup)
    (hwf : AllWellFormed ivs)
    (hsort : SortedByStart ivs)
    (hdist : DistinctVRegs ivs)
    {p : ProgPt} {ms : MachState} {e : AllocEntry} {val : Val}
    (hsim : StateSimulates (runLsra pool ivs).allocs p ms)
    (he : e ∈ (runLsra pool ivs).allocs)
    (hlive : LiveAt e.iv p) :
    StateSimulates (runLsra pool ivs).allocs p (ms.writeVReg e.iv.vreg e.loc val) := by
  have hinv := lsraInv_runLsra hpool hwf hsort hdist
  intro e' he' hlive'
  by_cases hveq : e'.iv.vreg = e.iv.vreg
  · have hSame : e' = e := by
      have aux : ∀ (l : List AllocEntry), (l.map (fun x => x.iv.vreg)).Nodup →
          ∀ x ∈ l, ∀ y ∈ l, x.iv.vreg = y.iv.vreg → x = y := by
        intro l
        induction l with
        | nil => intro _ x hx; cases hx
        | cons z rest ih =>
          intro hndL x hx y hy hxy
          simp only [List.map_cons, List.nodup_cons] at hndL
          simp only [List.mem_cons] at hx hy
          rcases hx with rfl | hx'
          · rcases hy with rfl | hy'
            · rfl
            · exfalso; exact hndL.1 (List.mem_map.mpr ⟨y, hy', hxy.symm⟩)
          · rcases hy with rfl | hy'
            · exfalso; exact hndL.1 (List.mem_map.mpr ⟨x, hx', hxy⟩)
            · exact ih hndL.2 x hx' y hy' hxy
      exact aux _ hinv.allocsVRegsNodup e' he' e he hveq
    subst hSame
    cases hloc : e'.loc with
    | reg r => simp [MachState.writeVReg, MachState.readLoc]
    | spill s => simp [MachState.writeVReg, MachState.readLoc]
  · have hprev := hsim e' he' hlive'
    cases hlocE : e.loc with
    | reg r =>
      cases hlocE' : e'.loc with
      | reg r' =>
        have hrne : r' ≠ r := by
          intro hEq
          subst hEq
          exact hinv.noOverlap e' he' e he r' hveq hlocE' hlocE (overlaps_of_live_at hlive' hlive)
        simpa [MachState.writeVReg, MachState.readLoc, hlocE, hlocE', hrne, hveq] using hprev
      | spill s' =>
        simpa [MachState.writeVReg, MachState.readLoc, hlocE, hlocE', hveq] using hprev
    | spill s =>
      cases hlocE' : e'.loc with
      | reg r' =>
        simpa [MachState.writeVReg, MachState.readLoc, hlocE, hlocE', hveq] using hprev
      | spill s' =>
        have hsne : s' ≠ s := by
          intro hEq
          subst hEq
          exact hinv.spillUnique e' he' e he s' hveq hlocE' hlocE
        simpa [MachState.writeVReg, MachState.readLoc, hlocE, hlocE', hsne, hveq] using hprev

-- ============================================================================
-- Part 5: Constructive Negative-Control Counterexample Theorems (4 Guards)
-- ============================================================================

/-- **Negative Control 1 (Unsorted Input Breaks LSRA)**:
    Without `SortedByStart`, `runLsra` can assign the same physical register to
    two overlapping live intervals. -/
theorem neg_control_unsorted_breaks_no_overlap :
    ∃ (pool : List PReg) (ivs : List Interval),
      pool.Nodup ∧ AllWellFormed ivs ∧ DistinctVRegs ivs ∧
      ¬ SortedByStart ivs ∧ ¬ NoOverlapSameReg (runLsra pool ivs).allocs := by
  let pool : List PReg := [0]
  let iv0 : Interval := ⟨0, 5, 8⟩
  let iv1 : Interval := ⟨1, 10, 12⟩
  let iv2 : Interval := ⟨2, 6, 11⟩
  let ivs : List Interval := [iv0, iv1, iv2]
  refine ⟨pool, ivs, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · intro iv hiv
    simp only [ivs, List.mem_cons, List.not_mem_nil, or_false] at hiv
    rcases hiv with rfl | rfl | rfl <;> decide
  · decide
  · intro hs
    simp only [ivs, SortedByStart, SortedFrom, iv0, iv1, iv2] at hs
    exact Nat.not_le_of_gt (by decide : 6 < 10) hs.2.1
  · intro hno
    have hm0 : AllocEntry.mk iv0 (.reg 0) ∈ (runLsra pool ivs).allocs := by decide
    have hm2 : AllocEntry.mk iv2 (.reg 0) ∈ (runLsra pool ivs).allocs := by decide
    have hov : Overlaps iv0 iv2 := by decide
    exact hno ⟨iv0, .reg 0⟩ hm0 ⟨iv2, .reg 0⟩ hm2 0 (by decide) rfl rfl hov

/-- Buggy expiration using `≤` instead of `<` (off-by-one boundary bug). -/
def buggyPartitionExpiredLe (curStart : ProgPt) :
    List ActiveEntry → List ActiveEntry × List ActiveEntry
  | [] => ([], [])
  | a :: rest =>
    let (exp, kept) := buggyPartitionExpiredLe curStart rest
    if a.iv.endPt ≤ curStart then (a :: exp, kept) else (exp, a :: kept)

def buggyLsraStepExpireLe (st : LsraState) (cur : Interval) : LsraState :=
  let (exp, kept) := buggyPartitionExpiredLe cur.startPt st.active
  let st1 : LsraState :=
    { st with
      active   := kept
      freeRegs := exp.map ActiveEntry.preg ++ st.freeRegs
      cursor   := cur.startPt }
  match st1.freeRegs with
  | r :: restFree =>
    { st1 with
      active   := { iv := cur, preg := r } :: st1.active
      freeRegs := restFree
      allocs   := { iv := cur, loc := .reg r } :: st1.allocs }
  | [] =>
    { st1 with
      allocs    := { iv := cur, loc := .spill st1.nextSpill } :: st1.allocs
      nextSpill := st1.nextSpill + 1 }

def runBuggyExpireLe (pool : List PReg) (ivs : List Interval) : LsraState :=
  ivs.foldl buggyLsraStepExpireLe (LsraState.init pool)

/-- **Negative Control 2 (Off-by-One Expiration Guard `≤` vs `<`)**:
    Expiring intervals with `endPt ≤ cur.startPt` causes touching closed intervals
    `[0, 5]` and `[5, 10]` to collide on register `0` at point `5`. -/
theorem neg_control_off_by_one_expire_breaks_no_overlap :
    ∃ (pool : List PReg) (ivs : List Interval),
      pool.Nodup ∧ AllWellFormed ivs ∧ SortedByStart ivs ∧ DistinctVRegs ivs ∧
      ¬ NoOverlapSameReg (runBuggyExpireLe pool ivs).allocs := by
  let pool : List PReg := [0]
  let iv0 : Interval := ⟨0, 0, 5⟩
  let iv1 : Interval := ⟨1, 5, 10⟩
  let ivs : List Interval := [iv0, iv1]
  refine ⟨pool, ivs, by decide, ?_, ?_, by decide, ?_⟩
  · intro iv hiv
    simp only [ivs, List.mem_cons, List.not_mem_nil, or_false] at hiv
    rcases hiv with rfl | rfl <;> decide
  · simp [ivs, SortedByStart, SortedFrom, iv0, iv1]
  · intro hno
    have hm0 : AllocEntry.mk iv0 (.reg 0) ∈ (runBuggyExpireLe pool ivs).allocs := by decide
    have hm1 : AllocEntry.mk iv1 (.reg 0) ∈ (runBuggyExpireLe pool ivs).allocs := by decide
    have hov : Overlaps iv0 iv1 := by decide
    exact hno ⟨iv0, .reg 0⟩ hm0 ⟨iv1, .reg 0⟩ hm1 0 (by decide) rfl rfl hov

/-- Buggy eviction that removes `victim` from `active` without rewriting `victim`'s
    committed entry in `allocs` to `.spill`. -/
def buggyLsraStepNoRewrite (st : LsraState) (cur : Interval) : LsraState :=
  let st1 := expireOldIntervals cur.startPt st
  match st1.freeRegs with
  | r :: restFree =>
    { st1 with
      active   := { iv := cur, preg := r } :: st1.active
      freeRegs := restFree
      allocs   := { iv := cur, loc := .reg r } :: st1.allocs }
  | [] =>
    match extractMaxEnd st1.active with
    | some (victim, remActive) =>
      if cur.endPt < victim.iv.endPt then
        { st1 with
          active    := { iv := cur, preg := victim.preg } :: remActive
          freeRegs  := []
          allocs    := { iv := cur, loc := .reg victim.preg } :: st1.allocs
          nextSpill := st1.nextSpill + 1 }
      else
        { st1 with
          allocs    := { iv := cur, loc := .spill st1.nextSpill } :: st1.allocs
          nextSpill := st1.nextSpill + 1 }
    | none =>
      { st1 with
        allocs    := { iv := cur, loc := .spill st1.nextSpill } :: st1.allocs
        nextSpill := st1.nextSpill + 1 }

def runBuggyNoRewrite (pool : List PReg) (ivs : List Interval) : LsraState :=
  ivs.foldl buggyLsraStepNoRewrite (LsraState.init pool)

/-- **Negative Control 3 (Missing Commit Rewrite on Eviction)**:
    Evicting `victim` from `active` without updating `victim`'s entry in `allocs`
    leaves both `victim` and `cur` assigned to `victim.preg` while overlapping. -/
theorem neg_control_evict_without_rewrite_breaks_no_overlap :
    ∃ (pool : List PReg) (ivs : List Interval),
      pool.Nodup ∧ AllWellFormed ivs ∧ SortedByStart ivs ∧ DistinctVRegs ivs ∧
      ¬ NoOverlapSameReg (runBuggyNoRewrite pool ivs).allocs := by
  let pool : List PReg := [0]
  let iv0 : Interval := ⟨0, 0, 10⟩
  let iv1 : Interval := ⟨1, 2, 5⟩
  let ivs : List Interval := [iv0, iv1]
  refine ⟨pool, ivs, by decide, ?_, ?_, by decide, ?_⟩
  · intro iv hiv
    simp only [ivs, List.mem_cons, List.not_mem_nil, or_false] at hiv
    rcases hiv with rfl | rfl <;> decide
  · simp [ivs, SortedByStart, SortedFrom, iv0, iv1]
  · intro hno
    have hm0 : AllocEntry.mk iv0 (.reg 0) ∈ (runBuggyNoRewrite pool ivs).allocs := by decide
    have hm1 : AllocEntry.mk iv1 (.reg 0) ∈ (runBuggyNoRewrite pool ivs).allocs := by decide
    have hov : Overlaps iv0 iv1 := by decide
    exact hno ⟨iv0, .reg 0⟩ hm0 ⟨iv1, .reg 0⟩ hm1 0 (by decide) rfl rfl hov

/-- **Negative Control 4 (Duplicate Physical Register in Pool)**:
    Without `pool.Nodup`, `runLsra` hands the same physical register to two
    concurrently active overlapping intervals. -/
theorem neg_control_dup_pool_breaks_no_overlap :
    ∃ (pool : List PReg) (ivs : List Interval),
      ¬ pool.Nodup ∧ AllWellFormed ivs ∧ SortedByStart ivs ∧ DistinctVRegs ivs ∧
      ¬ NoOverlapSameReg (runLsra pool ivs).allocs := by
  let pool : List PReg := [0, 0]
  let iv0 : Interval := ⟨0, 0, 10⟩
  let iv1 : Interval := ⟨1, 2, 8⟩
  let ivs : List Interval := [iv0, iv1]
  refine ⟨pool, ivs, by decide, ?_, ?_, by decide, ?_⟩
  · intro iv hiv
    simp only [ivs, List.mem_cons, List.not_mem_nil, or_false] at hiv
    rcases hiv with rfl | rfl <;> decide
  · simp [ivs, SortedByStart, SortedFrom, iv0, iv1]
  · intro hno
    have hm0 : AllocEntry.mk iv0 (.reg 0) ∈ (runLsra pool ivs).allocs := by decide
    have hm1 : AllocEntry.mk iv1 (.reg 0) ∈ (runLsra pool ivs).allocs := by decide
    have hov : Overlaps iv0 iv1 := by decide
    exact hno ⟨iv0, .reg 0⟩ hm0 ⟨iv1, .reg 0⟩ hm1 0 (by decide) rfl rfl hov

-- ============================================================================
-- Part 6: Executable Kernel-Checked Witnesses (`rfl` / `decide`) & Master Bundle
-- ============================================================================

/-- Witness 1: Four intervals on 2 registers with expiration and clean register reuse
    (zero spills). -/
def witnessReuseAllocs : List AllocEntry :=
  (runLsra [0, 1] [⟨0, 0, 3⟩, ⟨1, 1, 5⟩, ⟨2, 4, 8⟩, ⟨3, 6, 10⟩]).allocs

theorem witness_reuse_exact :
    witnessReuseAllocs =
      [ ⟨⟨3, 6, 10⟩, .reg 1⟩,
        ⟨⟨2, 4, 8⟩,  .reg 0⟩,
        ⟨⟨1, 1, 5⟩,  .reg 1⟩,
        ⟨⟨0, 0, 3⟩,  .reg 0⟩ ] := rfl

theorem witness_reuse_no_overlap :
    NoOverlapSameReg witnessReuseAllocs :=
  noOverlapSameReg_of_bool (by decide)

/-- Witness 2: Furthest-endpoint spill eviction — long interval `v0 [0, 20]` is
    evicted to spill slot `0` so shorter `v2 [2, 6]` takes register `0`. -/
def witnessEvictAllocs : List AllocEntry :=
  (runLsra [0, 1] [⟨0, 0, 20⟩, ⟨1, 1, 10⟩, ⟨2, 2, 6⟩]).allocs

theorem witness_evict_exact :
    witnessEvictAllocs =
      [ ⟨⟨2, 2, 6⟩,  .reg 0⟩,
        ⟨⟨1, 1, 10⟩, .reg 1⟩,
        ⟨⟨0, 0, 20⟩, .spill 0⟩ ] := rfl

theorem witness_evict_no_overlap :
    NoOverlapSameReg witnessEvictAllocs :=
  noOverlapSameReg_of_bool (by decide)

/-- Witness 3: Incoming-interval spill — incoming `v2 [2, 25]` ends later than
    both active intervals, so `v2` itself is spilled to slot `0`. -/
def witnessSpillCurAllocs : List AllocEntry :=
  (runLsra [0, 1] [⟨0, 0, 8⟩, ⟨1, 1, 10⟩, ⟨2, 2, 25⟩]).allocs

theorem witness_spill_cur_exact :
    witnessSpillCurAllocs =
      [ ⟨⟨2, 2, 25⟩, .spill 0⟩,
        ⟨⟨1, 1, 10⟩, .reg 1⟩,
        ⟨⟨0, 0, 8⟩,  .reg 0⟩ ] := rfl

theorem witness_spill_cur_no_overlap :
    NoOverlapSameReg witnessSpillCurAllocs :=
  noOverlapSameReg_of_bool (by decide)

/-- Witness 4: Boundary precision — touching closed intervals `[0, 5]` and `[5, 10]`
    overlap at point `5` and must NOT share register `0`, whereas `[0, 4]` and `[5, 10]`
    do not overlap and safely reuse register `0`. -/
theorem witness_touching_spills :
    (runLsra [0] [⟨0, 0, 5⟩, ⟨1, 5, 10⟩]).allocs =
      [ ⟨⟨1, 5, 10⟩, .spill 0⟩,
        ⟨⟨0, 0, 5⟩,  .reg 0⟩ ] := rfl

theorem witness_adjacent_reuses :
    (runLsra [0] [⟨0, 0, 4⟩, ⟨1, 5, 10⟩]).allocs =
      [ ⟨⟨1, 5, 10⟩, .reg 0⟩,
        ⟨⟨0, 0, 4⟩,  .reg 0⟩ ] := rfl

/-- Witness 5: Six-interval stress workload exercising expiration, eviction,
    direct spilling, and subsequent reuse on 2 physical registers. -/
def witnessStressAllocs : List AllocEntry :=
  (runLsra [0, 1]
    [ ⟨0, 0, 12⟩,
      ⟨1, 1, 4⟩,
      ⟨2, 2, 6⟩,
      ⟨3, 5, 9⟩,
      ⟨4, 7, 15⟩,
      ⟨5, 10, 14⟩ ]).allocs

theorem witness_stress_no_overlap :
    NoOverlapSameReg witnessStressAllocs :=
  noOverlapSameReg_of_bool (by decide)

theorem witness_stress_length :
    witnessStressAllocs.length = 6 := rfl

/-- **Master Soundness Bundle Theorem**:
    Combines non-overlap soundness, pointwise register uniqueness, spill-slot
    disjointness, register-pool validity, register conservation, exact input
    coverage, and operational register-file write non-interference. -/
theorem lsra_master_soundness {pool : List PReg} {ivs : List Interval}
    (hpool : pool.Nodup)
    (hwf : AllWellFormed ivs)
    (hsort : SortedByStart ivs)
    (hdist : DistinctVRegs ivs) :
    let res := runLsra pool ivs
    NoOverlapSameReg res.allocs ∧
    AtMostOneLivePerPReg res.allocs ∧
    SpillSlotsUnique res.allocs ∧
    AllRegsInPool pool res.allocs ∧
    res.active.length + res.freeRegs.length = pool.length ∧
    res.allocs.length = ivs.length ∧
    (∀ iv ∈ ivs, ∃ loc : Loc, AllocEntry.mk iv loc ∈ res.allocs) ∧
    (∀ p ms e val,
      StateSimulates res.allocs p ms →
      e ∈ res.allocs →
      LiveAt e.iv p →
      StateSimulates res.allocs p (ms.writeVReg e.iv.vreg e.loc val)) := by
  have hinv := lsraInv_runLsra hpool hwf hsort hdist
  refine
    ⟨ hinv.noOverlap,
      atMostOneLivePerPReg_of_noOverlap hinv.noOverlap,
      hinv.spillUnique,
      hinv.allocsRegInPool,
      hinv.regConservation,
      runLsra_allocs_length pool ivs,
      runLsra_complete pool ivs,
      ?_ ⟩
  intro p ms e val hsim he hlive
  exact lsra_write_preserves_simulation hpool hwf hsort hdist hsim he hlive

end ZedVerify.LinearScanRegAllocNonOverlapSound
