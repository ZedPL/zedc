/-
  Wave 69 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/BackendGpuPtxSpirvBarrierSound.lean

  GPU Workgroup Barrier Placement & Shared-Memory Non-Aliasing Visibility Soundness
  (PTX `bar.sync` & SPIR-V `OpControlBarrier` Lowering):
    1. Shared-memory region layout, computable pairwise non-aliasing checker
       (`checkLayoutNonAliasing`), and address disjointness across regions & owners.
    2. GPU kernel barrier IR (`wgBarrier`) and dual PTX (`bar.sync`) / SPIR-V
       (`OpControlBarrier`) lowering with exact workgroup-visibility equivalence.
    3. Monotone barrier-epoch happens-before relation and shared-memory data-race
       semantics (`HasDataRace`).
    4. Executable workgroup shared-memory machine with per-epoch buffered writes,
       order-independent barrier flush (`flushPending_lookup_of_distinct`,
       `flushPending_order_independent`), and post-barrier cross-thread visibility.
    5. Master data-race freedom theorem (`monotone_barrier_drf`) and concrete
       two-phase tiled stencil soundness theorem (`tiled_stencil_two_phase_drf`).
    6. Five negative-control counterexample theorems (CE1–CE5) proving every
       precondition (barrier presence, region non-aliasing, SPIR-V scope/semantics,
       PTX full-CTA count, and intra-epoch write disjointness) is strictly necessary.

  Pure Lean 4.36 core (`Init` only), zero external imports, constructive.
  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/BackendGpuPtxSpirvBarrierSound.lean
-/

namespace ZedVerify.BackendGpuPtxSpirvBarrierSound

/-! ## Section 1: Shared-Memory Regions, Layout Non-Aliasing & Address Disjointness -/

abbrev ThreadId := Nat
abbrev RegionId := Nat
abbrev Offset   := Nat
abbrev Addr     := Nat
abbrev Epoch    := Nat

/-- A contiguous shared-memory allocation region (`__shared__` / `Workgroup` storage). -/
structure SharedRegion where
  id   : RegionId
  base : Addr
  size : Nat
  deriving DecidableEq, Repr

/-- Byte/slot address of `off` within region `r`. -/
def elemAddr (r : SharedRegion) (off : Offset) : Addr :=
  r.base + off

/-- Offset `off` lies strictly inside region `r`. -/
def SharedRegion.inBounds (r : SharedRegion) (off : Offset) : Prop :=
  off < r.size

/-- Two shared-memory regions occupy non-overlapping address ranges. -/
def SharedRegion.disjoint (r1 r2 : SharedRegion) : Prop :=
  r1.base + r1.size ≤ r2.base ∨ r2.base + r2.size ≤ r1.base

/-- Decidable Boolean check for region disjointness. -/
def SharedRegion.disjointBool (r1 r2 : SharedRegion) : Bool :=
  decide (r1.base + r1.size ≤ r2.base) || decide (r2.base + r2.size ≤ r1.base)

theorem SharedRegion.disjointBool_eq_true_iff (r1 r2 : SharedRegion) :
    r1.disjointBool r2 = true ↔ r1.disjoint r2 := by
  simp [SharedRegion.disjointBool, SharedRegion.disjoint]

/-- Disjoint regions with in-bounds offsets never alias to the same address. -/
theorem nonAliasing_distinct_regions_addr {r1 r2 : SharedRegion} {o1 o2 : Offset}
    (hdisj : r1.disjoint r2) (h1 : r1.inBounds o1) (h2 : r2.inBounds o2) :
    elemAddr r1 o1 ≠ elemAddr r2 o2 := by
  dsimp only [elemAddr, SharedRegion.disjoint, SharedRegion.inBounds] at *
  intro heq
  rcases hdisj with hle | hle
  · have hlt : r1.base + o1 < r2.base + o2 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 r1.base) (Nat.le_trans hle (Nat.le_add_right r2.base o2))
    rw [heq] at hlt
    exact Nat.lt_irrefl _ hlt
  · have hlt : r2.base + o2 < r1.base + o1 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2 r2.base) (Nat.le_trans hle (Nat.le_add_right r1.base o1))
    rw [← heq] at hlt
    exact Nat.lt_irrefl _ hlt

/-- Within a single region, distinct offsets never alias. -/
theorem same_region_distinct_offsets_addr (r : SharedRegion) {o1 o2 : Offset}
    (hne : o1 ≠ o2) : elemAddr r o1 ≠ elemAddr r o2 := by
  intro heq
  exact hne (Nat.add_left_cancel heq)

/-- An injective owner-to-offset map prevents intra-region address aliasing across threads. -/
theorem owner_partition_nonAliasing (r : SharedRegion) (idx : ThreadId → Offset)
    (hinj : ∀ t1 t2, idx t1 = idx t2 → t1 = t2) {t1 t2 : ThreadId} (hne : t1 ≠ t2) :
    elemAddr r (idx t1) ≠ elemAddr r (idx t2) := by
  intro heq
  exact hne (hinj t1 t2 (Nat.add_left_cancel heq))

/-- Pairwise non-aliasing proposition for a layout of shared-memory regions. -/
def LayoutNonAliasing : List SharedRegion → Prop
  | []      => True
  | r :: rs => (∀ r' ∈ rs, r.id ≠ r'.id ∧ r.disjoint r') ∧ LayoutNonAliasing rs

/-- Executable fail-closed layout verifier checking unique IDs and disjoint ranges. -/
def checkLayoutNonAliasing : List SharedRegion → Bool
  | []      => true
  | r :: rs =>
      rs.all (fun r' => decide (r.id ≠ r'.id) && r.disjointBool r') &&
      checkLayoutNonAliasing rs

theorem checkLayoutNonAliasing_sound :
    ∀ (lay : List SharedRegion), checkLayoutNonAliasing lay = true → LayoutNonAliasing lay
  | [], _ => trivial
  | r :: rs, h => by
      simp only [checkLayoutNonAliasing, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at h
      refine ⟨?_, checkLayoutNonAliasing_sound rs h.2⟩
      intro r' hr'
      have hpair := h.1 r' hr'
      exact ⟨hpair.1, (SharedRegion.disjointBool_eq_true_iff r r').mp hpair.2⟩

/-- Any two distinct-ID regions in a non-aliasing layout are disjoint. -/
theorem layout_distinct_id_disjoint :
    ∀ {lay : List SharedRegion} {r1 r2 : SharedRegion},
      LayoutNonAliasing lay → r1 ∈ lay → r2 ∈ lay → r1.id ≠ r2.id → r1.disjoint r2
  | [], _, _, _, h1, _, _ => nomatch h1
  | r :: rs, r1, r2, ⟨hall, hrest⟩, h1, h2, hne => by
      cases h1 with
      | head =>
        cases h2 with
        | head => exact absurd rfl hne
        | tail _ hm2 => exact (hall r2 hm2).2
      | tail _ hm1 =>
        cases h2 with
        | head =>
          rcases (hall r1 hm1).2 with hle | hle
          · exact Or.inr hle
          · exact Or.inl hle
        | tail _ hm2 =>
          exact layout_distinct_id_disjoint hrest hm1 hm2 hne

/-- In a non-aliasing layout, region IDs uniquely identify regions. -/
theorem layout_id_unique :
    ∀ {lay : List SharedRegion} {r1 r2 : SharedRegion},
      LayoutNonAliasing lay → r1 ∈ lay → r2 ∈ lay → r1.id = r2.id → r1 = r2
  | [], _, _, _, h1, _, _ => nomatch h1
  | _ :: _, _, _, ⟨hall, hrest⟩, h1, h2, hid => by
      cases h1 with
      | head =>
        cases h2 with
        | head => rfl
        | tail _ hm2 => exact absurd hid (hall _ hm2).1
      | tail _ hm1 =>
        cases h2 with
        | head => exact absurd hid.symm (hall _ hm1).1
        | tail _ hm2 => exact layout_id_unique hrest hm1 hm2 hid

/-! ## Section 2: GPU Barrier IR & PTX / SPIR-V Lowering (`bar.sync` / `OpControlBarrier`) -/

inductive BarrierScope where
  | subgroup
  | workgroup
  | device
  deriving DecidableEq, Repr

inductive MemSemantics where
  | none
  | acquireReleaseWorkgroup
  | seqCstWorkgroup
  deriving DecidableEq, Repr

/-- Lowered target barrier instruction for CUDA PTX or Vulkan SPIR-V. -/
inductive LowBarrier where
  /-- PTX `bar.sync barId, threadCount` (`threadCount = 0` denotes full CTA). -/
  | ptxBarSync (barId : Nat) (threadCount : Nat)
  /-- SPIR-V `OpControlBarrier execScope, memScope, memSem`. -/
  | spirvControlBarrier (execScope memScope : BarrierScope) (sem : MemSemantics)
  deriving DecidableEq, Repr

/-- Checks whether a lowered barrier provides full workgroup execution & shared-memory visibility. -/
def LowBarrier.isWorkgroupVisBarrier (wgSize : Nat) : LowBarrier → Bool
  | .ptxBarSync _ tc =>
      decide (tc = 0 ∨ tc = wgSize)
  | .spirvControlBarrier execScope memScope sem =>
      decide (execScope = .workgroup) &&
      decide (memScope = .workgroup ∨ memScope = .device) &&
      decide (sem = .acquireReleaseWorkgroup ∨ sem = .seqCstWorkgroup)

/-- High-level GPU shared-memory and barrier IR instruction. -/
inductive GpuOp where
  | shStore (reg : RegionId) (off : Offset) (val : Int)
  | shLoad  (reg : RegionId) (off : Offset)
  | wgBarrier (siteId : Nat)
  | nop
  deriving DecidableEq, Repr

/-- Target-lowered GPU instruction carrying concrete PTX or SPIR-V barrier ops. -/
inductive LoweredOp where
  | shStore (reg : RegionId) (off : Offset) (val : Int)
  | shLoad  (reg : RegionId) (off : Offset)
  | barrier (bar : LowBarrier)
  | nop
  deriving DecidableEq, Repr

/-- PTX lowering: `wgBarrier` lowers to full-CTA `bar.sync 0, 0`. -/
def lowerToPtx : GpuOp → LoweredOp
  | .shStore r o v => .shStore r o v
  | .shLoad r o    => .shLoad r o
  | .wgBarrier _   => .barrier (.ptxBarSync 0 0)
  | .nop           => .nop

/-- SPIR-V lowering: `wgBarrier` lowers to `OpControlBarrier Workgroup Workgroup AcqRel`. -/
def lowerToSpirv : GpuOp → LoweredOp
  | .shStore r o v => .shStore r o v
  | .shLoad r o    => .shLoad r o
  | .wgBarrier _   => .barrier (.spirvControlBarrier .workgroup .workgroup .acquireReleaseWorkgroup)
  | .nop           => .nop

theorem lowerToPtx_barrier_vis (siteId wgSize : Nat) :
    match lowerToPtx (.wgBarrier siteId) with
    | .barrier b => b.isWorkgroupVisBarrier wgSize = true
    | _          => False := by
  simp [lowerToPtx, LowBarrier.isWorkgroupVisBarrier]

theorem lowerToSpirv_barrier_vis (siteId wgSize : Nat) :
    match lowerToSpirv (.wgBarrier siteId) with
    | .barrier b => b.isWorkgroupVisBarrier wgSize = true
    | _          => False := by
  simp [lowerToSpirv, LowBarrier.isWorkgroupVisBarrier]

/-- Shared-memory access footprint of a lowered op (independent of PTX vs SPIR-V). -/
def LoweredOp.memAccess : LoweredOp → Option (RegionId × Offset × Bool)
  | .shStore r o _ => some (r, o, true)
  | .shLoad r o    => some (r, o, false)
  | .barrier _     => none
  | .nop           => none

/-- PTX and SPIR-V lowering preserve identical shared-memory footprints for all ops. -/
theorem ptx_spirv_footprint_equiv (op : GpuOp) :
    (lowerToPtx op).memAccess = (lowerToSpirv op).memAccess := by
  cases op <;> rfl

/-! ## Section 3: Monotone Barrier-Epoch Happens-Before & Data-Race Freedom -/

inductive AccessKind where
  | read
  | write
  deriving DecidableEq, Repr

/-- A concrete shared-memory access event recorded by a thread in a barrier epoch. -/
structure AccessEvent where
  tid   : ThreadId
  epoch : Epoch
  reg   : RegionId
  off   : Offset
  addr  : Addr
  kind  : AccessKind
  val   : Int
  deriving DecidableEq, Repr

/-- Every barrier separating epoch `ep1` from `ep2` (`ep1 ≤ k < ep2`) is workgroup-visible. -/
def AllBarriersVisBetween (bars : Epoch → LowBarrier) (wgSize : Nat) (ep1 ep2 : Epoch) : Prop :=
  ∀ k, ep1 ≤ k → k < ep2 → (bars k).isWorkgroupVisBarrier wgSize = true

/-- Workgroup happens-before relation induced by program order and valid workgroup barriers. -/
def HappensBefore (bars : Epoch → LowBarrier) (wgSize : Nat) (e1 e2 : AccessEvent) : Prop :=
  (e1.tid = e2.tid ∧ e1.epoch ≤ e2.epoch) ∨
  (e1.epoch < e2.epoch ∧ AllBarriersVisBetween bars wgSize e1.epoch e2.epoch)

/-- Two accesses conflict if they hit the same address on distinct threads with ≥ 1 write. -/
def Conflicts (e1 e2 : AccessEvent) : Prop :=
  e1.tid ≠ e2.tid ∧ e1.addr = e2.addr ∧ (e1.kind = .write ∨ e2.kind = .write)

/-- A shared-memory data race is an unordered pair of conflicting accesses. -/
def HasDataRace (bars : Epoch → LowBarrier) (wgSize : Nat) (e1 e2 : AccessEvent) : Prop :=
  Conflicts e1 e2 ∧ ¬ HappensBefore bars wgSize e1 e2 ∧ ¬ HappensBefore bars wgSize e2 e1

/-- Valid barrier separation between distinct epochs eliminates any data race. -/
theorem barrier_separated_no_race {bars : Epoch → LowBarrier} {wgSize : Nat}
    {e1 e2 : AccessEvent}
    (hvis : ∀ ep, (bars ep).isWorkgroupVisBarrier wgSize = true)
    (hne : e1.epoch ≠ e2.epoch) :
    ¬ HasDataRace bars wgSize e1 e2 := by
  intro ⟨_, hnot12, hnot21⟩
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hnot12 (Or.inr ⟨hlt, fun k _ _ => hvis k⟩)
  · exact hnot21 (Or.inr ⟨hgt, fun k _ _ => hvis k⟩)

/-- An event is layout-valid if its region exists in `lay`, `off` is in-bounds, and `addr` matches. -/
def EventLayoutValid (lay : List SharedRegion) (e : AccessEvent) : Prop :=
  ∃ r ∈ lay, r.id = e.reg ∧ r.inBounds e.off ∧ e.addr = elemAddr r e.off

/-- Monotone barrier-phase invariant:
    (1) Non-aliasing shared-memory layout;
    (2) Every event is layout-valid;
    (3) Every epoch barrier is a valid workgroup-visibility barrier;
    (4) Within the same epoch, distinct threads targeting the same region with ≥ 1 write
        access distinct offsets (owner-partitioned or read-only). -/
structure MonotoneBarrierInvariant (lay : List SharedRegion) (bars : Epoch → LowBarrier)
    (wgSize : Nat) (trace : List AccessEvent) : Prop where
  layoutNonAlias : LayoutNonAliasing lay
  allEventsValid : ∀ e ∈ trace, EventLayoutValid lay e
  allBarriersVis : ∀ ep, (bars ep).isWorkgroupVisBarrier wgSize = true
  sameEpochDisjoint : ∀ e1 ∈ trace, ∀ e2 ∈ trace,
    e1.epoch = e2.epoch → e1.tid ≠ e2.tid → e1.reg = e2.reg →
    (e1.kind = .write ∨ e2.kind = .write) → e1.off ≠ e2.off

/-- Cross-region accesses in a non-aliasing layout never race, even within the same epoch. -/
theorem cross_region_no_race_same_epoch {lay : List SharedRegion} {bars : Epoch → LowBarrier}
    {wgSize : Nat} {e1 e2 : AccessEvent}
    (hlay : LayoutNonAliasing lay)
    (hv1 : EventLayoutValid lay e1) (hv2 : EventLayoutValid lay e2)
    (hreg : e1.reg ≠ e2.reg) :
    ¬ HasDataRace bars wgSize e1 e2 := by
  intro ⟨⟨_, haddr, _⟩, _, _⟩
  rcases hv1 with ⟨r1, hm1, hid1, hb1, ha1⟩
  rcases hv2 with ⟨r2, hm2, hid2, hb2, ha2⟩
  have hneId : r1.id ≠ r2.id := by rw [hid1, hid2]; exact hreg
  have hdisj : r1.disjoint r2 := layout_distinct_id_disjoint hlay hm1 hm2 hneId
  have hneAddr : elemAddr r1 e1.off ≠ elemAddr r2 e2.off :=
    nonAliasing_distinct_regions_addr hdisj hb1 hb2
  rw [ha1, ha2] at haddr
  exact hneAddr haddr

/-- Master Data-Race Freedom Theorem:
    Any workgroup execution satisfying `MonotoneBarrierInvariant` is completely data-race-free. -/
theorem monotone_barrier_drf {lay : List SharedRegion} {bars : Epoch → LowBarrier}
    {wgSize : Nat} {trace : List AccessEvent}
    (hinv : MonotoneBarrierInvariant lay bars wgSize trace) :
    ∀ e1 ∈ trace, ∀ e2 ∈ trace, ¬ HasDataRace bars wgSize e1 e2 := by
  intro e1 hm1 e2 hm2
  by_cases hep : e1.epoch = e2.epoch
  · by_cases hreg : e1.reg = e2.reg
    · intro ⟨⟨htid, haddr, hwr⟩, _, _⟩
      have hoff : e1.off ≠ e2.off :=
        hinv.sameEpochDisjoint e1 hm1 e2 hm2 hep htid hreg hwr
      rcases hinv.allEventsValid e1 hm1 with ⟨r1, hr1, hid1, _, ha1⟩
      rcases hinv.allEventsValid e2 hm2 with ⟨r2, hr2, hid2, _, ha2⟩
      have hsameId : r1.id = r2.id := by rw [hid1, hid2, hreg]
      have hrEq : r1 = r2 := layout_id_unique hinv.layoutNonAlias hr1 hr2 hsameId
      subst hrEq
      rw [ha1, ha2] at haddr
      exact same_region_distinct_offsets_addr r1 hoff haddr
    · exact cross_region_no_race_same_epoch hinv.layoutNonAlias
        (hinv.allEventsValid e1 hm1) (hinv.allEventsValid e2 hm2) hreg
  · exact barrier_separated_no_race hinv.allBarriersVis hep

/-! ## Section 4: Executable Workgroup Shared-Memory Machine & Barrier Visibility -/

abbrev SharedMem := Addr → Int

def writeShared (mem : SharedMem) (a : Addr) (v : Int) : SharedMem :=
  fun x => if x = a then v else mem x

/-- A buffered per-epoch write issued by a thread before the next workgroup barrier. -/
structure PendingWrite where
  tid  : ThreadId
  addr : Addr
  val  : Int
  deriving DecidableEq, Repr

/-- Workgroup operational state: globally visible shared memory, epoch counter, and pending writes. -/
structure WgState where
  shared  : SharedMem
  epoch   : Epoch
  pending : List PendingWrite

/-- Record a thread's shared-memory write into the current epoch's pending buffer. -/
def execWrite (st : WgState) (tid : ThreadId) (a : Addr) (v : Int) : WgState :=
  { st with pending := st.pending ++ [⟨tid, a, v⟩] }

/-- Commit a list of pending writes to workgroup-visible shared memory. -/
def flushPending : SharedMem → List PendingWrite → SharedMem
  | mem, []      => mem
  | mem, w :: ws => flushPending (writeShared mem w.addr w.val) ws

/-- Execute a lowered barrier (`bar.sync` / `OpControlBarrier`):
    valid workgroup-visibility barriers flush all pending writes and advance the epoch;
    invalid/underscoped barriers advance the epoch without publishing pending writes. -/
def execBarrier (st : WgState) (b : LowBarrier) (wgSize : Nat) : WgState :=
  if b.isWorkgroupVisBarrier wgSize then
    { shared := flushPending st.shared st.pending, epoch := st.epoch + 1, pending := [] }
  else
    { st with epoch := st.epoch + 1 }

/-- All pending writes target pairwise-distinct shared-memory addresses. -/
def PendingDistinctAddrs : List PendingWrite → Prop
  | []      => True
  | w :: ws => (∀ w' ∈ ws, w.addr ≠ w'.addr) ∧ PendingDistinctAddrs ws

/-- Flushing pending writes leaves any untouched address unchanged. -/
theorem flushPending_untouched (mem : SharedMem) (ws : List PendingWrite) (a : Addr)
    (hnot : ∀ w ∈ ws, w.addr ≠ a) :
    flushPending mem ws a = mem a := by
  induction ws generalizing mem with
  | nil => rfl
  | cons w rest ih =>
    simp only [flushPending]
    have hw : w.addr ≠ a := hnot w (List.Mem.head rest)
    have hrest : ∀ w' ∈ rest, w'.addr ≠ a := fun w' hm => hnot w' (List.Mem.tail w hm)
    rw [ih (writeShared mem w.addr w.val) hrest]
    simp [writeShared, Ne.symm hw]

/-- Under pairwise-distinct pending write addresses, every pending write `(t, a, v)`
    is visible at address `a` after `flushPending` regardless of list position. -/
theorem flushPending_lookup_of_distinct (mem : SharedMem) (ws : List PendingWrite)
    (hdist : PendingDistinctAddrs ws) {w : PendingWrite} (hmem : w ∈ ws) :
    flushPending mem ws w.addr = w.val := by
  induction ws generalizing mem with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hdist with ⟨hhead, htail⟩
    cases hmem with
    | head =>
      simp only [flushPending]
      have hnot : ∀ w' ∈ tl, w'.addr ≠ w.addr :=
        fun w' hm => Ne.symm (hhead w' hm)
      rw [flushPending_untouched (writeShared mem w.addr w.val) tl w.addr hnot]
      simp [writeShared]
    | tail _ htl =>
      simp only [flushPending]
      exact ih (writeShared mem hd.addr hd.val) htail htl

/-- Order-independence: any two permutations of pairwise-distinct pending writes
    produce extensionally identical shared memory after barrier flush. -/
theorem flushPending_order_independent (mem : SharedMem) (ws1 ws2 : List PendingWrite)
    (hd1 : PendingDistinctAddrs ws1) (hd2 : PendingDistinctAddrs ws2)
    (hperm : ∀ w, w ∈ ws1 ↔ w ∈ ws2) (a : Addr) :
    flushPending mem ws1 a = flushPending mem ws2 a := by
  by_cases hex : ∃ w ∈ ws1, w.addr = a
  · rcases hex with ⟨w, hm1, rfl⟩
    have hm2 : w ∈ ws2 := (hperm w).mp hm1
    rw [flushPending_lookup_of_distinct mem ws1 hd1 hm1,
        flushPending_lookup_of_distinct mem ws2 hd2 hm2]
  · have hnot1 : ∀ w ∈ ws1, w.addr ≠ a := fun w hm heq => hex ⟨w, hm, heq⟩
    have hnot2 : ∀ w ∈ ws2, w.addr ≠ a := fun w hm heq => hex ⟨w, (hperm w).mpr hm, heq⟩
    rw [flushPending_untouched mem ws1 a hnot1, flushPending_untouched mem ws2 a hnot2]

/-- Post-barrier visibility soundness: after executing a valid workgroup-visibility barrier
    (`bar.sync` or `OpControlBarrier`), every pending write from epoch `ep` is visible to
    all threads in epoch `ep + 1`. -/
theorem barrier_visibility_sound (st : WgState) (b : LowBarrier) (wgSize : Nat)
    (hvis : b.isWorkgroupVisBarrier wgSize = true)
    (hdist : PendingDistinctAddrs st.pending) {w : PendingWrite} (hmem : w ∈ st.pending) :
    (execBarrier st b wgSize).shared w.addr = w.val ∧
    (execBarrier st b wgSize).epoch = st.epoch + 1 ∧
    (execBarrier st b wgSize).pending = [] := by
  simp [execBarrier, hvis, flushPending_lookup_of_distinct st.shared st.pending hdist hmem]

/-- PTX `bar.sync 0, 0` and SPIR-V `OpControlBarrier Workgroup Workgroup AcqRel`
    produce identical post-barrier shared memory, epoch, and pending buffers. -/
theorem ptx_spirv_barrier_state_equiv (st : WgState) (wgSize : Nat) :
    execBarrier st (.ptxBarSync 0 0) wgSize =
    execBarrier st (.spirvControlBarrier .workgroup .workgroup .acquireReleaseWorkgroup) wgSize := by
  simp [execBarrier, LowBarrier.isWorkgroupVisBarrier]

/-! ## Section 5: Positive Witness — Two-Phase Tiled Shared-Memory Stencil -/

def stencilRegA : SharedRegion := ⟨0, 0, 4⟩
def stencilRegB : SharedRegion := ⟨1, 4, 4⟩
def stencilLayout : List SharedRegion := [stencilRegA, stencilRegB]

theorem stencilLayout_verified : checkLayoutNonAliasing stencilLayout = true := by
  decide

/-- Two-phase workgroup execution for 2 threads:
    Epoch 0: thread `t` writes `v_t` to `regA[t]`.
    Barrier: PTX `bar.sync 0, 0` (or equivalent SPIR-V `OpControlBarrier`).
    Epoch 1: thread `t` reads neighbor `regA[1 - t]` and writes `regB[t]`. -/
def stencilTrace : List AccessEvent :=
  [ ⟨0, 0, 0, 0, 0, .write, 100⟩,
    ⟨1, 0, 0, 1, 1, .write, 200⟩,
    ⟨0, 1, 0, 1, 1, .read,  200⟩,
    ⟨1, 1, 0, 0, 0, .read,  100⟩,
    ⟨0, 1, 1, 0, 4, .write, 201⟩,
    ⟨1, 1, 1, 1, 5, .write, 101⟩ ]

def ptxBarrierSched : Epoch → LowBarrier := fun _ => .ptxBarSync 0 0
def spirvBarrierSched : Epoch → LowBarrier :=
  fun _ => .spirvControlBarrier .workgroup .workgroup .acquireReleaseWorkgroup

theorem stencil_monotone_invariant_ptx :
    MonotoneBarrierInvariant stencilLayout ptxBarrierSched 2 stencilTrace := by
  refine ⟨checkLayoutNonAliasing_sound stencilLayout stencilLayout_verified, ?_, ?_, ?_⟩
  · intro e hm
    simp only [stencilTrace, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨stencilRegA, by simp [stencilLayout], rfl, by unfold SharedRegion.inBounds; decide, rfl⟩
    · exact ⟨stencilRegA, by simp [stencilLayout], rfl, by unfold SharedRegion.inBounds; decide, rfl⟩
    · exact ⟨stencilRegA, by simp [stencilLayout], rfl, by unfold SharedRegion.inBounds; decide, rfl⟩
    · exact ⟨stencilRegA, by simp [stencilLayout], rfl, by unfold SharedRegion.inBounds; decide, rfl⟩
    · exact ⟨stencilRegB, by simp [stencilLayout], rfl, by unfold SharedRegion.inBounds; decide, rfl⟩
    · exact ⟨stencilRegB, by simp [stencilLayout], rfl, by unfold SharedRegion.inBounds; decide, rfl⟩
  · intro _; simp [ptxBarrierSched, LowBarrier.isWorkgroupVisBarrier]
  · intro e1 hm1 e2 hm2 hep htid hreg hwr
    simp only [stencilTrace, List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
    rcases hm1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hm2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all

/-- End-to-end positive soundness: the two-phase stencil trace is data-race-free under PTX,
    and after the barrier thread 0 observes thread 1's write `200` at `addr = 1`. -/
theorem tiled_stencil_two_phase_drf (initMem : SharedMem) :
    (∀ e1 ∈ stencilTrace, ∀ e2 ∈ stencilTrace, ¬ HasDataRace ptxBarrierSched 2 e1 e2) ∧
    let st0 : WgState := ⟨initMem, 0, []⟩
    let st1 := execWrite (execWrite st0 0 0 100) 1 1 200
    let st2 := execBarrier st1 (.ptxBarSync 0 0) 2
    st2.shared 0 = 100 ∧ st2.shared 1 = 200 ∧
    st2 = execBarrier st1 (.spirvControlBarrier .workgroup .workgroup .acquireReleaseWorkgroup) 2 := by
  refine ⟨monotone_barrier_drf stencil_monotone_invariant_ptx, ?_⟩
  simp [execWrite, execBarrier, LowBarrier.isWorkgroupVisBarrier, flushPending, writeShared]

/-! ## Section 6: Negative-Control Counterexamples (Preconditions Are Necessary) -/

/-- CE1: Missing barrier — without an epoch-advancing barrier, thread 0 writing `addr = 0`
    and thread 1 reading `addr = 0` in epoch 0 form an immediate data race. -/
theorem ce1_missing_barrier_causes_race :
    ∃ e1 e2 : AccessEvent, HasDataRace ptxBarrierSched 2 e1 e2 := by
  refine ⟨⟨0, 0, 0, 0, 0, .write, 42⟩, ⟨1, 0, 0, 0, 0, .read, 42⟩, ?_⟩
  refine ⟨⟨by decide, rfl, Or.inl rfl⟩, ?_, ?_⟩ <;>
  · intro h
    rcases h with ⟨ht, _⟩ | ⟨hl, _⟩
    · exact absurd ht (by decide)
    · exact Nat.lt_irrefl 0 hl

/-- CE2: Aliasing shared-memory regions — overlapping regions `[0, 16)` and `[8, 24)` fail
    `checkLayoutNonAliasing` and collide at `addr = 8` across distinct regions `0 ≠ 1`. -/
theorem ce2_aliasing_regions_collide_and_race :
    let r0 : SharedRegion := ⟨0, 0, 16⟩
    let r1 : SharedRegion := ⟨1, 8, 16⟩
    checkLayoutNonAliasing [r0, r1] = false ∧
    elemAddr r0 8 = elemAddr r1 0 ∧
    HasDataRace ptxBarrierSched 2
      ⟨0, 0, 0, 8, elemAddr r0 8, .write, 7⟩
      ⟨1, 0, 1, 0, elemAddr r1 0, .write, 9⟩ := by
  refine ⟨by decide, rfl, ⟨⟨by decide, rfl, Or.inl rfl⟩, ?_, ?_⟩⟩ <;>
  · intro h
    rcases h with ⟨ht, _⟩ | ⟨hl, _⟩
    · exact absurd ht (by decide)
    · exact Nat.lt_irrefl 0 hl

/-- CE3: Underscoped SPIR-V barrier (`subgroup` execution scope) fails `isWorkgroupVisBarrier`,
    leaves thread 0's write invisible across the barrier, and allows a cross-epoch data race. -/
theorem ce3_underscoped_spirv_barrier_breaks_visibility_and_drf :
    let badBar := LowBarrier.spirvControlBarrier .subgroup .workgroup .acquireReleaseWorkgroup
    let badSched : Epoch → LowBarrier := fun _ => badBar
    let st0 : WgState := ⟨fun _ => 0, 0, []⟩
    let st1 := execWrite st0 0 4 99
    let st2 := execBarrier st1 badBar 32
    badBar.isWorkgroupVisBarrier 32 = false ∧
    st2.shared 4 = 0 ∧
    HasDataRace badSched 32 ⟨0, 0, 0, 4, 4, .write, 99⟩ ⟨1, 1, 0, 4, 4, .read, 0⟩ := by
  refine ⟨by decide, ?_, ?_⟩
  · simp [execWrite, execBarrier, LowBarrier.isWorkgroupVisBarrier]
  · refine ⟨⟨by decide, rfl, Or.inl rfl⟩, ?_, ?_⟩
    · intro h
      rcases h with ⟨ht, _⟩ | ⟨_, hvis⟩
      · exact absurd ht (by decide)
      · have hbad := hvis 0 (Nat.le_refl 0) (by decide)
        simp [LowBarrier.isWorkgroupVisBarrier] at hbad
    · intro h
      rcases h with ⟨ht, _⟩ | ⟨hl, _⟩
      · exact absurd ht (by decide)
      · exact Nat.not_lt_zero 1 hl

/-- CE4: Partial PTX `bar.sync 0, 16` in a 32-thread workgroup fails `isWorkgroupVisBarrier`
    and fails to publish buffered writes to workgroup shared memory. -/
theorem ce4_partial_ptx_bar_sync_fails_visibility :
    let partialBar := LowBarrier.ptxBarSync 0 16
    let st0 : WgState := ⟨fun _ => 0, 0, []⟩
    let st1 := execWrite st0 0 8 777
    partialBar.isWorkgroupVisBarrier 32 = false ∧
    (execBarrier st1 partialBar 32).shared 8 = 0 := by
  refine ⟨by decide, ?_⟩
  simp [execWrite, execBarrier, LowBarrier.isWorkgroupVisBarrier]

/-- CE5: Intra-epoch write-write collision violates order-independence: reversing the
    scheduling order of two conflicting writes in the same epoch produces different
    post-barrier shared-memory values (`20 ≠ 10`) and constitutes a data race. -/
theorem ce5_intra_epoch_write_collision_non_deterministic :
    let mem0 : SharedMem := fun _ => 0
    let w0 : PendingWrite := ⟨0, 4, 10⟩
    let w1 : PendingWrite := ⟨1, 4, 20⟩
    flushPending mem0 [w0, w1] 4 ≠ flushPending mem0 [w1, w0] 4 ∧
    HasDataRace ptxBarrierSched 2
      ⟨0, 0, 0, 4, 4, .write, 10⟩ ⟨1, 0, 0, 4, 4, .write, 20⟩ := by
  refine ⟨?_, ⟨⟨by decide, rfl, Or.inl rfl⟩, ?_, ?_⟩⟩
  · simp [flushPending, writeShared]
  · intro h; rcases h with ⟨ht, _⟩ | ⟨hl, _⟩
    · exact absurd ht (by decide)
    · exact Nat.lt_irrefl 0 hl
  · intro h; rcases h with ⟨ht, _⟩ | ⟨hl, _⟩
    · exact absurd ht (by decide)
    · exact Nat.lt_irrefl 0 hl

end ZedVerify.BackendGpuPtxSpirvBarrierSound
