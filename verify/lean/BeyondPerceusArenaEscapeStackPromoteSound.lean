/-
  Beyond-Perceus Wave 42 — Formal Zero-Trust Lean 4.36 Soundness Proofs
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BeyondPerceusArenaEscapeStackPromoteSound.lean

  Formalizes Zed's zero-aliasing escape analysis and stack/bump-arena promotion:
    - Allocation kinds: records, tuples, fixed-bound arrays, and dynamic arrays.
    - Fail-closed escape lattice and promotion gate (`canPromote`, `choosePromoTarget`).
    - Dual-world operational semantics:
        1. Reference Perceus RC Heap Machine (`PerceusState`)
        2. Stack / Mark-Reset Bump-Arena Machine (`ArenaState`)
    - Full step-by-step and multi-step bisimulation (`HeapArenaRel`) proving:
        * Identical observable semantics (`execProg_identical_observable_semantics`)
        * O(1) bulk reclamation independent of allocation count
        * Zero RC header traffic and zero heap allocations for promoted objects
        * Loop-frame O(1) bounded peak watermark across arbitrary N iterations
        * Scrubbed reset memory zeroing for secret payloads
    - Eight negative-control / impossibility theorems proving each guard is mandatory.

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/BeyondPerceusArenaEscapeStackPromoteSound.lean
-/

namespace ZedVerify.BeyondPerceusArenaEscapeStackPromoteSound

/-! ## Section 1: Allocation Kinds, Escape Lattice & Fail-Closed Promotion Gate -/

/-- Aggregate allocation kinds tracked by Zed's Beyond-Perceus escape analysis. -/
inductive AllocKind where
  | record (numFields : Nat)
  | tuple (arity : Nat)
  | fixedArr (len : Nat)
  | dynArr (len : Nat)
  deriving DecidableEq, Repr

/-- Number of 64-bit machine words required for an allocation's payload. -/
def AllocKind.wordSize : AllocKind → Nat
  | .record n   => n
  | .tuple n    => n
  | .fixedArr n => n
  | .dynArr n   => n

/-- True iff the allocation has a statically fixed, compile-time-known bound. -/
def AllocKind.isStaticBounded : AllocKind → Bool
  | .record _   => true
  | .tuple _    => true
  | .fixedArr _ => true
  | .dynArr _   => false

/-- Escape classification produced by Zed's fail-closed zero-aliasing escape analyzer. -/
inductive EscapeClass where
  | noEscape
  | frameLocal
  | loopLocal
  | escapingReturn
  | escapingStore
  | escapingCallOrPort
  | escapingGlobal
  | aliasedPhi
  deriving DecidableEq, Repr

/-- True iff the allocation does not escape its enclosing function or loop frame. -/
def EscapeClass.isNonEscaping : EscapeClass → Bool
  | .noEscape   => true
  | .frameLocal => true
  | .loopLocal  => true
  | _           => false

/-- Lowering target selected by the Beyond-Perceus promotion pass. -/
inductive PromoTarget where
  | heapPerceus
  | stackSlot
  | bumpArena
  deriving DecidableEq, Repr

/-- Function-level policy constraints governing stack/bump-arena promotion. -/
structure PromoPolicy where
  cryptosafe       : Bool
  irValid          : Bool
  maxStackWords    : Nat
  frameBudgetWords : Nat
  deriving DecidableEq, Repr

/-- Static summary of a single allocation site in Low-ZIR. -/
structure AllocSite where
  kind             : AllocKind
  escape           : EscapeClass
  zeroAlias        : Bool
  dominatedByFrame : Bool
  inLoop           : Bool
  deriving DecidableEq, Repr

/-- Fail-closed eligibility predicate for stack/bump-arena promotion. -/
def canPromote (pol : PromoPolicy) (site : AllocSite) : Bool :=
  !pol.cryptosafe &&
  pol.irValid &&
  site.kind.isStaticBounded &&
  decide (site.kind.wordSize ≤ pol.frameBudgetWords) &&
  site.escape.isNonEscaping &&
  site.zeroAlias &&
  site.dominatedByFrame

/-- Selects `.stackSlot`, `.bumpArena`, or fail-closed `.heapPerceus`. -/
def choosePromoTarget (pol : PromoPolicy) (site : AllocSite) : PromoTarget :=
  if canPromote pol site then
    if !site.inLoop && decide (site.kind.wordSize ≤ pol.maxStackWords) then
      .stackSlot
    else
      .bumpArena
  else
    .heapPerceus

/-- Theorem 1: `@cryptosafe` functions are never promoted (fail-closed to Perceus heap). -/
theorem choosePromoTarget_heap_of_cryptosafe
    (pol : PromoPolicy) (site : AllocSite) (h : pol.cryptosafe = true) :
    choosePromoTarget pol site = .heapPerceus := by
  simp [choosePromoTarget, canPromote, h]

/-- Theorem 2: Invalid IR is never promoted (fail-closed to Perceus heap). -/
theorem choosePromoTarget_heap_of_invalid_ir
    (pol : PromoPolicy) (site : AllocSite) (h : pol.irValid = false) :
    choosePromoTarget pol site = .heapPerceus := by
  simp [choosePromoTarget, canPromote, h]

/-- Theorem 3: Dynamic (non-fixed-bound) arrays are never stack/arena-promoted. -/
theorem choosePromoTarget_heap_of_dynArr
    (pol : PromoPolicy) (site : AllocSite) (n : Nat) (h : site.kind = .dynArr n) :
    choosePromoTarget pol site = .heapPerceus := by
  simp [choosePromoTarget, canPromote, h, AllocKind.isStaticBounded]

/-- Theorem 4: Any escaping allocation class is rejected fail-closed. -/
theorem choosePromoTarget_heap_of_escaping
    (pol : PromoPolicy) (site : AllocSite) (h : site.escape.isNonEscaping = false) :
    choosePromoTarget pol site = .heapPerceus := by
  simp [choosePromoTarget, canPromote, h]

/-- Theorem 5: Aliased allocations (`zeroAlias = false`) are rejected fail-closed. -/
theorem choosePromoTarget_heap_of_aliased
    (pol : PromoPolicy) (site : AllocSite) (h : site.zeroAlias = false) :
    choosePromoTarget pol site = .heapPerceus := by
  simp [choosePromoTarget, canPromote, h]

/-- Theorem 6: Allocations exceeding the frame budget are rejected fail-closed. -/
theorem choosePromoTarget_heap_of_over_budget
    (pol : PromoPolicy) (site : AllocSite) (h : pol.frameBudgetWords < site.kind.wordSize) :
    choosePromoTarget pol site = .heapPerceus := by
  have hnot : ¬ (site.kind.wordSize ≤ pol.frameBudgetWords) := Nat.not_le.mpr h
  simp [choosePromoTarget, canPromote, hnot]

/-- Theorem 7: Exact characterization of promotion eligibility. -/
theorem choosePromoTarget_promoted_iff_canPromote
    (pol : PromoPolicy) (site : AllocSite) :
    choosePromoTarget pol site ≠ .heapPerceus ↔ canPromote pol site = true := by
  unfold choosePromoTarget
  cases h : canPromote pol site with
  | false => simp
  | true =>
    simp only [ite_true]
    split <;> simp

/-- Theorem 8: Non-escaping, zero-aliasing records, tuples, and fixed-bound arrays within budget
    are always promoted to `.stackSlot` or `.bumpArena`. -/
theorem record_tuple_fixedArr_promotable
    (pol : PromoPolicy) (site : AllocSite)
    (hcs : pol.cryptosafe = false)
    (hir : pol.irValid = true)
    (hkind : site.kind.isStaticBounded = true)
    (hbud : site.kind.wordSize ≤ pol.frameBudgetWords)
    (hesc : site.escape.isNonEscaping = true)
    (hza : site.zeroAlias = true)
    (hdom : site.dominatedByFrame = true) :
    choosePromoTarget pol site = .stackSlot ∨ choosePromoTarget pol site = .bumpArena := by
  have hcan : canPromote pol site = true := by
    simp [canPromote, hcs, hir, hkind, hbud, hesc, hza, hdom]
  unfold choosePromoTarget
  rw [hcan]
  simp only [ite_true]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ## Section 2: Reference Perceus Heap Machine vs. Stack/Bump-Arena Machine -/

/-- Observable execution events (reads, writes, faults, and scalar returns). -/
inductive ObsEvent where
  | readOk (val : Int)
  | writeOk
  | faultOob
  | faultUaf
  | retScalar (val : Int)
  deriving DecidableEq, Repr

/-- Perceus reference-counted heap object with explicit RC header (`rc`). -/
structure HeapObj where
  kind  : AllocKind
  frame : Nat
  rc    : Nat
  words : Nat → Int
  alive : Bool

/-- Reference Perceus execution state (all objects live on the RC heap). -/
structure PerceusState where
  objs       : Nat → Option HeapObj
  nextHandle : Nat
  depth      : Nat
  rcOps      : Nat
  freeOps    : Nat
  heapAllocs : Nat
  obs        : List ObsEvent

/-- Metadata for a stack/bump-arena promoted object occupying `[base, base + size)`. -/
structure ArenaSlot where
  kind  : AllocKind
  frame : Nat
  base  : Nat
  size  : Nat
  deriving DecidableEq, Repr

/-- Promoted execution state with a bump arena (`arenaMem`, `top`, `marks`) and fallback RC heap. -/
structure ArenaState where
  heap       : Nat → Option HeapObj
  slots      : Nat → Option ArenaSlot
  arenaMem   : Nat → Int
  top        : Nat
  marks      : List Nat
  nextHandle : Nat
  depth      : Nat
  peakTop    : Nat
  rcOps      : Nat
  resetOps   : Nat
  freeOps    : Nat
  heapAllocs : Nat
  obs        : List ObsEvent

/-- Core IR instruction stream for frame/loop allocation, field/element access, and bulk reset. -/
inductive Inst where
  | alloc (kind : AllocKind) (initVal : Int) (promoted : Bool)
  | read (h : Nat) (idx : Nat)
  | write (h : Nat) (idx : Nat) (val : Int)
  | enterFrame
  | exitFrame (reclaimHandles : List Nat) (scrub : Bool)
  | emitReturn (val : Int)
  deriving DecidableEq, Repr

/-- Initial empty Perceus heap state. -/
def PerceusState.init : PerceusState where
  objs       := fun _ => none
  nextHandle := 0
  depth      := 0
  rcOps      := 0
  freeOps    := 0
  heapAllocs := 0
  obs        := []

/-- Initial empty stack/bump-arena state. -/
def ArenaState.init : ArenaState where
  heap       := fun _ => none
  slots      := fun _ => none
  arenaMem   := fun _ => 0
  top        := 0
  marks      := []
  nextHandle := 0
  depth      := 0
  peakTop    := 0
  rcOps      := 0
  resetOps   := 0
  freeOps    := 0
  heapAllocs := 0
  obs        := []

/-- Write a constant word value across `[base, base + sz)` in linear memory. -/
def fillRange (mem : Nat → Int) (base sz : Nat) (v : Int) : Nat → Int :=
  fun addr => if base ≤ addr ∧ addr < base + sz then v else mem addr

/-- Zero out `[mark, oldTop)` in arena memory (used when scrubbing on reset). -/
def scrubRange (mem : Nat → Int) (mark oldTop : Nat) : Nat → Int :=
  fun addr => if mark ≤ addr ∧ addr < oldTop then 0 else mem addr

/-- Update a single word in a map. -/
def writeWord (mem : Nat → Int) (idx : Nat) (v : Int) : Nat → Int :=
  fun i => if i = idx then v else mem i

/-- Drop (free) a single handle in the Perceus reference heap. -/
def dropHandlePerceus (objs : Nat → Option HeapObj) (h : Nat) : Nat → Option HeapObj :=
  fun k =>
    if k = h then
      match objs h with
      | some o => some { o with rc := 0, alive := false }
      | none   => none
    else
      objs k

/-- Drop a list of handles one by one in the Perceus reference heap. -/
def dropHandlesPerceus (objs : Nat → Option HeapObj) : List Nat → Nat → Option HeapObj
  | []      => objs
  | h :: hs => dropHandlesPerceus (dropHandlePerceus objs h) hs

/-- Bulk-clear all arena slots belonging to `exitingDepth`. -/
def clearFrameSlots (slots : Nat → Option ArenaSlot) (exitingDepth : Nat) : Nat → Option ArenaSlot :=
  fun h =>
    match slots h with
    | some sl => if sl.frame = exitingDepth then none else some sl
    | none    => none

/-- Single-step reference Perceus execution. -/
def stepPerceus (st : PerceusState) (inst : Inst) : PerceusState :=
  match inst with
  | .alloc kind initVal _ =>
      let h := st.nextHandle
      let obj : HeapObj := {
        kind  := kind
        frame := st.depth
        rc    := 1
        words := fun _ => initVal
        alive := true
      }
      { st with
        objs       := fun k => if k = h then some obj else st.objs k
        nextHandle := h + 1
        rcOps      := st.rcOps + 1
        heapAllocs := st.heapAllocs + 1 }
  | .read h idx =>
      let ev :=
        match st.objs h with
        | some o =>
            if o.alive then
              if idx < o.kind.wordSize then .readOk (o.words idx) else .faultOob
            else
              .faultUaf
        | none => .faultUaf
      { st with obs := st.obs ++ [ev] }
  | .write h idx val =>
      match st.objs h with
      | some o =>
          if o.alive then
            if idx < o.kind.wordSize then
              let o' := { o with words := writeWord o.words idx val }
              { st with
                objs  := fun k => if k = h then some o' else st.objs k
                rcOps := st.rcOps + 1
                obs   := st.obs ++ [.writeOk] }
            else
              { st with obs := st.obs ++ [.faultOob] }
          else
            { st with obs := st.obs ++ [.faultUaf] }
      | none =>
          { st with obs := st.obs ++ [.faultUaf] }
  | .enterFrame =>
      { st with depth := st.depth + 1 }
  | .exitFrame reclaimHandles _ =>
      { st with
        objs    := dropHandlesPerceus st.objs reclaimHandles
        depth   := st.depth - 1
        rcOps   := st.rcOps + reclaimHandles.length
        freeOps := st.freeOps + reclaimHandles.length }
  | .emitReturn val =>
      { st with obs := st.obs ++ [.retScalar val] }

/-- Single-step promoted stack/bump-arena execution. -/
def stepArena (st : ArenaState) (inst : Inst) : ArenaState :=
  match inst with
  | .alloc kind initVal promoted =>
      let h := st.nextHandle
      if promoted then
        let sz := kind.wordSize
        let base := st.top
        let newTop := base + sz
        let sl : ArenaSlot := { kind := kind, frame := st.depth, base := base, size := sz }
        { st with
          slots      := fun k => if k = h then some sl else st.slots k
          arenaMem   := fillRange st.arenaMem base sz initVal
          top        := newTop
          peakTop    := Nat.max st.peakTop newTop
          nextHandle := h + 1 }
      else
        let obj : HeapObj := {
          kind  := kind
          frame := st.depth
          rc    := 1
          words := fun _ => initVal
          alive := true
        }
        { st with
          heap       := fun k => if k = h then some obj else st.heap k
          nextHandle := h + 1
          rcOps      := st.rcOps + 1
          heapAllocs := st.heapAllocs + 1 }
  | .read h idx =>
      let ev :=
        match st.slots h with
        | some sl =>
            if sl.base + sl.size ≤ st.top then
              if idx < sl.size then .readOk (st.arenaMem (sl.base + idx)) else .faultOob
            else
              .faultUaf
        | none =>
            match st.heap h with
            | some o =>
                if o.alive then
                  if idx < o.kind.wordSize then .readOk (o.words idx) else .faultOob
                else
                  .faultUaf
            | none => .faultUaf
      { st with obs := st.obs ++ [ev] }
  | .write h idx val =>
      match st.slots h with
      | some sl =>
          if sl.base + sl.size ≤ st.top then
            if idx < sl.size then
              { st with
                arenaMem := writeWord st.arenaMem (sl.base + idx) val
                obs      := st.obs ++ [.writeOk] }
            else
              { st with obs := st.obs ++ [.faultOob] }
          else
            { st with obs := st.obs ++ [.faultUaf] }
      | none =>
          match st.heap h with
          | some o =>
              if o.alive then
                if idx < o.kind.wordSize then
                  let o' := { o with words := writeWord o.words idx val }
                  { st with
                    heap  := fun k => if k = h then some o' else st.heap k
                    rcOps := st.rcOps + 1
                    obs   := st.obs ++ [.writeOk] }
                else
                  { st with obs := st.obs ++ [.faultOob] }
              else
                { st with obs := st.obs ++ [.faultUaf] }
          | none =>
              { st with obs := st.obs ++ [.faultUaf] }
  | .enterFrame =>
      { st with
        depth := st.depth + 1
        marks := st.top :: st.marks }
  | .exitFrame _ scrub =>
      match st.marks with
      | m :: rest =>
          { st with
            slots    := clearFrameSlots st.slots st.depth
            arenaMem := if scrub then scrubRange st.arenaMem m st.top else st.arenaMem
            top      := m
            marks    := rest
            depth    := st.depth - 1
            resetOps := st.resetOps + 1 }
      | [] =>
          { st with depth := st.depth - 1 }
  | .emitReturn val =>
      { st with obs := st.obs ++ [.retScalar val] }

/-- Execute a program on the reference Perceus heap machine. -/
def execPerceus (st : PerceusState) : List Inst → PerceusState
  | []        => st
  | i :: rest => execPerceus (stepPerceus st i) rest

/-- Execute a program on the promoted stack/bump-arena machine. -/
def execArena (st : ArenaState) : List Inst → ArenaState
  | []        => st
  | i :: rest => execArena (stepArena st i) rest

/-! ## Section 3: Bump-Arena Geometry, Scrubbing & Disjointness Invariants -/

/-- Nested bump-arena marks are monotonically non-decreasing up to `top`. -/
def MarksMonotone : Nat → List Nat → Prop
  | _, []        => True
  | top, m :: ms => m ≤ top ∧ MarksMonotone m ms

/-- Frame-mark containment: every slot in frame `f` lies below all marks for outer frames
    and below `top`. -/
def SlotInMarks : List Nat → Nat → ArenaSlot → Prop
  | [], top, sl =>
      sl.frame = 0 ∧ sl.base + sl.size ≤ top
  | m :: rest, top, sl =>
      sl.base + sl.size ≤ top ∧
      (sl.frame = rest.length + 1 ∨ (sl.base + sl.size ≤ m ∧ SlotInMarks rest m sl))

/-- Pairwise disjointness of all live promoted slots in the bump arena. -/
def SlotsDisjoint (slots : Nat → Option ArenaSlot) : Prop :=
  ∀ h₁ h₂ sl₁ sl₂, h₁ ≠ h₂ → slots h₁ = some sl₁ → slots h₂ = some sl₂ →
    sl₁.base + sl₁.size ≤ sl₂.base ∨ sl₂.base + sl₂.size ≤ sl₁.base

/-- Theorem 9: Raising `top` preserves mark monotonicity. -/
theorem marksMonotone_mono_top {t₁ t₂ : Nat} {ms : List Nat}
    (hle : t₁ ≤ t₂) (hm : MarksMonotone t₁ ms) : MarksMonotone t₂ ms := by
  cases ms with
  | nil => trivial
  | cons m rest => exact ⟨Nat.le_trans hm.1 hle, hm.2⟩

/-- Theorem 10: Raising `top` preserves `SlotInMarks`. -/
theorem slotInMarks_mono_top {t₁ t₂ : Nat} {ms : List Nat} {sl : ArenaSlot}
    (hle : t₁ ≤ t₂) (hs : SlotInMarks ms t₁ sl) : SlotInMarks ms t₂ sl := by
  cases ms with
  | nil => exact ⟨hs.1, Nat.le_trans hs.2 hle⟩
  | cons m rest => exact ⟨Nat.le_trans hs.1 hle, hs.2⟩

/-- Helper: `SlotInMarks` always implies `sl.base + sl.size ≤ top`. -/
theorem slotInMarks_le_top {ms : List Nat} {top : Nat} {sl : ArenaSlot}
    (hs : SlotInMarks ms top sl) : sl.base + sl.size ≤ top := by
  cases ms with
  | nil => exact hs.2
  | cons _ _ => exact hs.1

/-- Theorem 11: `SlotInMarks` implies the slot's frame depth never exceeds `ms.length`. -/
theorem slotInMarks_frame_le {ms : List Nat} {top : Nat} {sl : ArenaSlot}
    (hs : SlotInMarks ms top sl) : sl.frame ≤ ms.length := by
  induction ms generalizing top with
  | nil =>
      rw [hs.1]
      exact Nat.le_refl 0
  | cons m rest ih =>
      rcases hs.2 with hEq | ⟨_, hRest⟩
      · rw [hEq]
        exact Nat.le_refl (rest.length + 1)
      · exact Nat.le_trans (ih hRest) (Nat.le_succ rest.length)

/-- Theorem 12: Scrubbing `[mark, oldTop)` preserves all memory below `mark`. -/
theorem scrub_preserves_below_mark (mem : Nat → Int) (mark oldTop addr : Nat)
    (hlt : addr < mark) :
    scrubRange mem mark oldTop addr = mem addr := by
  have hnot : ¬ (mark ≤ addr ∧ addr < oldTop) := fun h => Nat.not_le_of_gt hlt h.1
  simp [scrubRange, hnot]

/-- Theorem 13: Scrubbing `[mark, oldTop)` zeroes every reclaimed address in `[mark, oldTop)`. -/
theorem scrub_zeroes_reclaimed_region (mem : Nat → Int) (mark oldTop addr : Nat)
    (hge : mark ≤ addr) (hlt : addr < oldTop) :
    scrubRange mem mark oldTop addr = 0 := by
  simp [scrubRange, hge, hlt]

/-! ## Section 4: Dual-World Bisimulation Invariant & Step Preservation -/

/-- Exact handle correspondence between `PerceusState` and `ArenaState`. -/
def HandleRel (p : PerceusState) (a : ArenaState) (h : Nat) : Prop :=
  match a.slots h with
  | none =>
      a.heap h = p.objs h ∨
      (a.heap h = none ∧ ∃ o, p.objs h = some o ∧ o.alive = false)
  | some sl =>
      a.heap h = none ∧
      ∃ o, p.objs h = some o ∧
        o.alive = true ∧
        sl.kind = o.kind ∧
        sl.size = o.kind.wordSize ∧
        sl.frame = o.frame ∧
        SlotInMarks a.marks a.top sl ∧
        (∀ i, i < sl.size → a.arenaMem (sl.base + i) = o.words i)

/-- Full bisimulation invariant relating reference Perceus execution and stack/bump-arena execution. -/
structure HeapArenaRel (p : PerceusState) (a : ArenaState) : Prop where
  nextEq    : p.nextHandle = a.nextHandle
  depthEq   : p.depth = a.depth
  obsEq     : p.obs = a.obs
  marksLen  : a.marks.length = a.depth
  marksMono : MarksMonotone a.top a.marks
  topLePeak : a.top ≤ a.peakTop
  disjoint  : SlotsDisjoint a.slots
  handles   : ∀ h, HandleRel p a h
  fresh     : ∀ h, p.nextHandle ≤ h → p.objs h = none ∧ a.slots h = none ∧ a.heap h = none

/-- Well-formedness side condition for a single instruction step:
    `exitFrame` must execute inside an active frame (`depth > 0`) and `reclaimHandles` must match
    the exact set of promoted handles allocated in the exiting frame. -/
def StepWf (a : ArenaState) : Inst → Prop
  | .exitFrame reclaimHandles _ =>
      0 < a.depth ∧
      (∀ h, h ∈ reclaimHandles ↔ ∃ sl, a.slots h = some sl ∧ sl.frame = a.depth)
  | _ => True

/-- Well-formedness of an entire instruction list relative to the arena state. -/
def ProgWf (a : ArenaState) : List Inst → Prop
  | []        => True
  | i :: rest => StepWf a i ∧ ProgWf (stepArena a i) rest

/-- Helper: `dropHandlesPerceus` only modifies handles in the list `hs`. -/
theorem dropHandlesPerceus_of_not_mem (objs : Nat → Option HeapObj) (hs : List Nat) (k : Nat)
    (hnot : k ∉ hs) :
    dropHandlesPerceus objs hs k = objs k := by
  induction hs generalizing objs with
  | nil => rfl
  | cons h rest ih =>
      have hne : k ≠ h := fun heq => hnot (by simp [heq])
      have hnotRest : k ∉ rest := fun hmem => hnot (by simp [hmem])
      simp only [dropHandlesPerceus]
      rw [ih (dropHandlePerceus objs h) hnotRest]
      simp [dropHandlePerceus, hne]

/-- Helper: `dropHandlesPerceus` marks any live handle in `hs` as `alive = false`. -/
theorem dropHandlesPerceus_of_mem_some (objs : Nat → Option HeapObj) (hs : List Nat) (k : Nat)
    (o : HeapObj) (hmem : k ∈ hs) (hobj : objs k = some o) :
    ∃ o', dropHandlesPerceus objs hs k = some o' ∧ o'.alive = false := by
  induction hs generalizing objs o with
  | nil => cases hmem
  | cons h rest ih =>
      simp only [dropHandlesPerceus]
      by_cases hkh : k = h
      · subst hkh
        have hdrop : dropHandlePerceus objs k k = some { o with rc := 0, alive := false } := by
          simp [dropHandlePerceus, hobj]
        by_cases hInRest : k ∈ rest
        · exact ih (dropHandlePerceus objs k) { o with rc := 0, alive := false } hInRest hdrop
        · refine ⟨{ o with rc := 0, alive := false }, ?_, rfl⟩
          rw [dropHandlesPerceus_of_not_mem _ _ _ hInRest, hdrop]
      · have hInRest : k ∈ rest := by
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact absurd rfl hkh
          · exact hrest
        have hdrop : dropHandlePerceus objs h k = some o := by
          simp [dropHandlePerceus, hkh, hobj]
        exact ih (dropHandlePerceus objs h) o hInRest hdrop

/-- Helper: `dropHandlesPerceus` preserves `none`. -/
theorem dropHandlesPerceus_of_none (objs : Nat → Option HeapObj) (hs : List Nat) (k : Nat)
    (hnone : objs k = none) :
    dropHandlesPerceus objs hs k = none := by
  induction hs generalizing objs with
  | nil => exact hnone
  | cons h rest ih =>
      simp only [dropHandlesPerceus]
      apply ih
      by_cases hkh : k = h
      · subst hkh; simp [dropHandlePerceus, hnone]
      · simp [dropHandlePerceus, hkh, hnone]

/-- Theorem 14: Initial empty Perceus and Arena states satisfy `HeapArenaRel`. -/
theorem init_states_rel : HeapArenaRel PerceusState.init ArenaState.init where
  nextEq    := rfl
  depthEq   := rfl
  obsEq     := rfl
  marksLen  := rfl
  marksMono := trivial
  topLePeak := Nat.le_refl 0
  disjoint  := fun _ _ _ _ _ h₁ _ => by simp [ArenaState.init] at h₁
  handles   := fun _ => Or.inl rfl
  fresh     := fun _ _ => ⟨rfl, rfl, rfl⟩

/-- Theorem 15: Promoted allocation (record, tuple, or fixed-bound array) preserves `HeapArenaRel`
    while incurring 0 RC ops and 0 heap allocations. -/
theorem step_alloc_promoted_preserves_rel
    {p : PerceusState} {a : ArenaState}
    (hrel : HeapArenaRel p a) (kind : AllocKind) (initVal : Int) :
    HeapArenaRel (stepPerceus p (.alloc kind initVal true))
                 (stepArena a (.alloc kind initVal true)) ∧
    (stepArena a (.alloc kind initVal true)).rcOps = a.rcOps ∧
    (stepArena a (.alloc kind initVal true)).heapAllocs = a.heapAllocs := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · simp [stepPerceus, stepArena, hrel.nextEq]
    · simp [stepPerceus, stepArena, hrel.depthEq]
    · simp [stepPerceus, stepArena, hrel.obsEq]
    · simp [stepArena, hrel.marksLen]
    · simp only [stepArena, ite_true]
      exact marksMonotone_mono_top (Nat.le_add_right a.top kind.wordSize) hrel.marksMono
    · simp only [stepArena, ite_true]
      exact Nat.le_max_right a.peakTop (a.top + kind.wordSize)
    · intro h₁ h₂ sl₁ sl₂ hne hs₁ hs₂
      simp only [stepArena, ite_true] at hs₁ hs₂
      by_cases e₁ : h₁ = a.nextHandle
      · by_cases e₂ : h₂ = a.nextHandle
        · exact absurd (e₁.trans e₂.symm) hne
        · simp only [e₁, ite_true, Option.some.injEq] at hs₁
          simp only [e₂, ite_false] at hs₂
          subst hs₁
          have hrel₂ := hrel.handles h₂
          unfold HandleRel at hrel₂
          rw [hs₂] at hrel₂
          rcases hrel₂ with ⟨_, _, _, _, _, _, _, hIn, _⟩
          exact Or.inr (slotInMarks_le_top hIn)
      · by_cases e₂ : h₂ = a.nextHandle
        · simp only [e₁, ite_false] at hs₁
          simp only [e₂, ite_true, Option.some.injEq] at hs₂
          subst hs₂
          have hrel₁ := hrel.handles h₁
          unfold HandleRel at hrel₁
          rw [hs₁] at hrel₁
          rcases hrel₁ with ⟨_, _, _, _, _, _, _, hIn, _⟩
          exact Or.inl (slotInMarks_le_top hIn)
        · simp only [e₁, ite_false] at hs₁
          simp only [e₂, ite_false] at hs₂
          exact hrel.disjoint h₁ h₂ sl₁ sl₂ hne hs₁ hs₂
    · intro h
      unfold HandleRel
      simp only [stepPerceus, stepArena, ite_true]
      by_cases heq : h = a.nextHandle
      · subst heq
        have hpEq : a.nextHandle = p.nextHandle := hrel.nextEq.symm
        simp only [ite_true]
        have hfr := hrel.fresh p.nextHandle (Nat.le_refl _)
        rw [← hpEq] at hfr
        refine ⟨hfr.2.2, ?_⟩
        refine ⟨⟨kind, p.depth, 1, fun _ => initVal, true⟩, by simp [hpEq], rfl, rfl, rfl,
                hrel.depthEq.symm, ?_, ?_⟩
        · cases hm : a.marks with
          | nil =>
              have hd0 : a.depth = 0 := by rw [← hrel.marksLen, hm]; rfl
              exact ⟨hd0, Nat.le_refl _⟩
          | cons m rest =>
              have hd : a.depth = rest.length + 1 := by
                rw [← hrel.marksLen, hm]; rfl
              exact ⟨Nat.le_refl _, Or.inl hd⟩
        · intro i hi
          have hge : a.top ≤ a.top + i := Nat.le_add_right a.top i
          have hlt : a.top + i < a.top + kind.wordSize := Nat.add_lt_add_left hi a.top
          simp [fillRange, hge, hlt]
      · have hpNe : h ≠ p.nextHandle := fun hc => heq (hc.trans hrel.nextEq)
        simp only [heq, hpNe, ite_false]
        have hold := hrel.handles h
        unfold HandleRel at hold
        cases hsl : a.slots h with
        | none =>
            rw [hsl] at hold
            exact hold
        | some sl =>
            rw [hsl] at hold
            rcases hold with ⟨hheap, o, hobj, halive, hkind, hsize, hframe, hIn, hwords⟩
            refine ⟨hheap, o, hobj, halive, hkind, hsize, hframe,
                    slotInMarks_mono_top (Nat.le_add_right a.top kind.wordSize) hIn, ?_⟩
            intro i hi
            have hlt : sl.base + i < a.top :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi sl.base) (slotInMarks_le_top hIn)
            have hnot : ¬ (a.top ≤ sl.base + i ∧ sl.base + i < a.top + kind.wordSize) :=
              fun hc => Nat.not_le_of_gt hlt hc.1
            simp only [fillRange, hnot, ite_false]
            exact hwords i hi
    · intro h hge
      simp only [stepPerceus, stepArena, ite_true] at hge ⊢
      have hneP : h ≠ p.nextHandle := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hge)
      have hneA : h ≠ a.nextHandle := by rw [← hrel.nextEq]; exact hneP
      have hfr := hrel.fresh h (Nat.le_trans (Nat.le_succ _) hge)
      simp [hneP, hneA, hfr.1, hfr.2.1, hfr.2.2]
  · simp [stepArena]
  · simp [stepArena]

/-- Theorem 16: Non-promoted (heap Perceus) allocation preserves `HeapArenaRel`. -/
theorem step_alloc_heap_preserves_rel
    {p : PerceusState} {a : ArenaState}
    (hrel : HeapArenaRel p a) (kind : AllocKind) (initVal : Int) :
    HeapArenaRel (stepPerceus p (.alloc kind initVal false))
                 (stepArena a (.alloc kind initVal false)) := by
  constructor
  · simp [stepPerceus, stepArena, hrel.nextEq]
  · simp [stepPerceus, stepArena, hrel.depthEq]
  · simp [stepPerceus, stepArena, hrel.obsEq]
  · simp [stepArena, hrel.marksLen]
  · exact hrel.marksMono
  · exact hrel.topLePeak
  · exact hrel.disjoint
  · intro h
    unfold HandleRel
    simp only [stepPerceus, stepArena, Bool.false_eq_true, ite_false]
    by_cases heq : h = a.nextHandle
    · subst heq
      have hpEq : a.nextHandle = p.nextHandle := hrel.nextEq.symm
      have hfr := hrel.fresh p.nextHandle (Nat.le_refl _)
      rw [← hpEq] at hfr
      rw [hfr.2.1]
      left
      simp [hpEq, hrel.depthEq]
    · have hpNe : h ≠ p.nextHandle := fun hc => heq (hc.trans hrel.nextEq)
      have hold := hrel.handles h
      unfold HandleRel at hold
      cases hsl : a.slots h with
      | none =>
          rw [hsl] at hold
          simp only [heq, hpNe, ite_false]
          exact hold
      | some sl =>
          rw [hsl] at hold
          simp only [heq, hpNe, ite_false]
          exact hold
  · intro h hge
    simp only [stepPerceus, stepArena, Bool.false_eq_true, ite_false] at hge ⊢
    have hneP : h ≠ p.nextHandle := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hge)
    have hneA : h ≠ a.nextHandle := by rw [← hrel.nextEq]; exact hneP
    have hfr := hrel.fresh h (Nat.le_trans (Nat.le_succ _) hge)
    simp [hneP, hneA, hfr.1, hfr.2.1, hfr.2.2]

/-- Theorem 17: Reading any handle (promoted record/tuple/fixed-array, heap object, OOB, or UAF)
    produces the exact same observable event and preserves `HeapArenaRel`. -/
theorem step_read_preserves_rel
    {p : PerceusState} {a : ArenaState}
    (hrel : HeapArenaRel p a) (h idx : Nat) :
    HeapArenaRel (stepPerceus p (.read h idx)) (stepArena a (.read h idx)) := by
  have hEv :
      (stepPerceus p (.read h idx)).obs = (stepArena a (.read h idx)).obs := by
    simp only [stepPerceus, stepArena, hrel.obsEq]
    congr 1
    have hh := hrel.handles h
    unfold HandleRel at hh
    cases hsl : a.slots h with
    | none =>
        rw [hsl] at hh
        rcases hh with hEq | ⟨hNone, o, hObj, hDead⟩
        · rw [hEq]
        · simp [hNone, hObj, hDead]
    | some sl =>
        rw [hsl] at hh
        rcases hh with ⟨_, o, hObj, hAlive, _, hSize, _, hIn, hWords⟩
        have hLe : sl.base + sl.size ≤ a.top := slotInMarks_le_top hIn
        simp only [hObj, hAlive, ← hSize, hLe, ite_true]
        by_cases hlt : idx < sl.size
        · simp [hlt, hWords idx hlt]
        · simp [hlt]
  exact {
    nextEq    := hrel.nextEq
    depthEq   := hrel.depthEq
    obsEq     := hEv
    marksLen  := hrel.marksLen
    marksMono := hrel.marksMono
    topLePeak := hrel.topLePeak
    disjoint  := hrel.disjoint
    handles   := hrel.handles
    fresh     := hrel.fresh
  }

/-- Theorem 18: Writing any handle (promoted or heap, in-bounds, OOB, or UAF) preserves
    `HeapArenaRel` and yields identical observable semantics. -/
theorem step_write_preserves_rel
    {p : PerceusState} {a : ArenaState}
    (hrel : HeapArenaRel p a) (h idx : Nat) (val : Int) :
    HeapArenaRel (stepPerceus p (.write h idx val)) (stepArena a (.write h idx val)) := by
  have hh := hrel.handles h
  unfold HandleRel at hh
  cases hsl : a.slots h with
  | none =>
      rw [hsl] at hh
      rcases hh with hEq | ⟨hNone, o, hObj, hDead⟩
      · simp only [stepPerceus, stepArena, hsl, hEq]
        cases hobj : p.objs h with
        | none =>
            exact {
              nextEq    := hrel.nextEq
              depthEq   := hrel.depthEq
              obsEq     := by simp [hrel.obsEq]
              marksLen  := hrel.marksLen
              marksMono := hrel.marksMono
              topLePeak := hrel.topLePeak
              disjoint  := hrel.disjoint
              handles   := hrel.handles
              fresh     := hrel.fresh
            }
        | some o =>
            by_cases halive : o.alive = true
            · simp only [halive, ite_true]
              by_cases hlt : idx < o.kind.wordSize
              · simp only [hlt, ite_true]
                constructor
                · exact hrel.nextEq
                · exact hrel.depthEq
                · simp [hrel.obsEq]
                · exact hrel.marksLen
                · exact hrel.marksMono
                · exact hrel.topLePeak
                · exact hrel.disjoint
                · intro k
                  unfold HandleRel
                  by_cases hkh : k = h
                  · subst hkh
                    rw [hsl]
                    left
                    simp
                  · have hk := hrel.handles k
                    unfold HandleRel at hk
                    cases hslk : a.slots k with
                    | none =>
                        rw [hslk] at hk
                        simp only [hkh, ite_false]
                        exact hk
                    | some slk =>
                        rw [hslk] at hk
                        simp only [hkh, ite_false]
                        exact hk
                · intro k hge
                  have hfr := hrel.fresh k hge
                  have hkh : k ≠ h := by
                    intro hc; subst hc; rw [hfr.1] at hobj; cases hobj
                  simp [hkh, hfr.1, hfr.2.1, hfr.2.2]
              · simp only [hlt, ite_false]
                exact {
                  nextEq    := hrel.nextEq
                  depthEq   := hrel.depthEq
                  obsEq     := by simp [hrel.obsEq]
                  marksLen  := hrel.marksLen
                  marksMono := hrel.marksMono
                  topLePeak := hrel.topLePeak
                  disjoint  := hrel.disjoint
                  handles   := hrel.handles
                  fresh     := hrel.fresh
                }
            · simp only [halive]
              exact {
                nextEq    := hrel.nextEq
                depthEq   := hrel.depthEq
                obsEq     := by simp [hrel.obsEq]
                marksLen  := hrel.marksLen
                marksMono := hrel.marksMono
                topLePeak := hrel.topLePeak
                disjoint  := hrel.disjoint
                handles   := hrel.handles
                fresh     := hrel.fresh
              }
      · simp only [stepPerceus, stepArena, hsl, hNone, hObj, hDead, Bool.false_eq_true, ite_false]
        exact {
          nextEq    := hrel.nextEq
          depthEq   := hrel.depthEq
          obsEq     := by simp [hrel.obsEq]
          marksLen  := hrel.marksLen
          marksMono := hrel.marksMono
          topLePeak := hrel.topLePeak
          disjoint  := hrel.disjoint
          handles   := hrel.handles
          fresh     := hrel.fresh
        }
  | some sl =>
      rw [hsl] at hh
      rcases hh with ⟨hHeapNone, o, hObj, hAlive, hKind, hSize, hFrame, hIn, hWords⟩
      have hLe : sl.base + sl.size ≤ a.top := slotInMarks_le_top hIn
      simp only [stepPerceus, stepArena, hsl, hObj, hAlive, hLe, ← hSize, ite_true]
      by_cases hlt : idx < sl.size
      · simp only [hlt, ite_true]
        constructor
        · exact hrel.nextEq
        · exact hrel.depthEq
        · simp [hrel.obsEq]
        · exact hrel.marksLen
        · exact hrel.marksMono
        · exact hrel.topLePeak
        · exact hrel.disjoint
        · intro k
          unfold HandleRel
          by_cases hkh : k = h
          · subst hkh
            rw [hsl]
            refine ⟨hHeapNone, { o with words := writeWord o.words idx val }, ?_, hAlive,
                    hKind, hSize, hFrame, hIn, ?_⟩
            · simp [hAlive]
            · intro i hi
              by_cases hii : i = idx
              · subst hii; simp [writeWord]
              · have hne : sl.base + i ≠ sl.base + idx := fun hc => hii (Nat.add_left_cancel hc)
                simp only [writeWord, hne, hii, ite_false]
                exact hWords i hi
          · have hk := hrel.handles k
            unfold HandleRel at hk
            cases hslk : a.slots k with
            | none =>
                rw [hslk] at hk
                simp only [hkh, ite_false]
                exact hk
            | some slk =>
                rw [hslk] at hk
                rcases hk with ⟨hkHeap, ok, hkObj, hkAlive, hkKind, hkSize, hkFrame, hkIn, hkWords⟩
                refine ⟨hkHeap, ok, ?_, hkAlive, hkKind, hkSize, hkFrame, hkIn, ?_⟩
                · simp [hkh, hkObj]
                · intro i hi
                  have hdisj := hrel.disjoint k h slk sl hkh hslk hsl
                  have hneAddr : slk.base + i ≠ sl.base + idx := by
                    rcases hdisj with hLeft | hRight
                    · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi slk.base)
                        (Nat.le_trans hLeft (Nat.le_add_right sl.base idx)))
                    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt sl.base)
                        (Nat.le_trans hRight (Nat.le_add_right slk.base i)))
                  simp only [writeWord, hneAddr, ite_false]
                  exact hkWords i hi
        · intro k hge
          have hfr := hrel.fresh k hge
          have hkh : k ≠ h := by
            intro hc; subst hc; rw [hfr.1] at hObj; cases hObj
          simp [hkh, hfr.1, hfr.2.1, hfr.2.2]
      · simp only [hlt, ite_false]
        exact {
          nextEq    := hrel.nextEq
          depthEq   := hrel.depthEq
          obsEq     := by simp [hrel.obsEq]
          marksLen  := hrel.marksLen
          marksMono := hrel.marksMono
          topLePeak := hrel.topLePeak
          disjoint  := hrel.disjoint
          handles   := hrel.handles
          fresh     := hrel.fresh
        }

/-- Theorem 19: Entering a function or loop frame saves the bump mark in O(1) and preserves
    `HeapArenaRel`. -/
theorem step_enterFrame_preserves_rel
    {p : PerceusState} {a : ArenaState}
    (hrel : HeapArenaRel p a) :
    HeapArenaRel (stepPerceus p .enterFrame) (stepArena a .enterFrame) := by
  constructor
  · exact hrel.nextEq
  · simp [stepPerceus, stepArena, hrel.depthEq]
  · exact hrel.obsEq
  · simp [stepArena, hrel.marksLen]
  · exact ⟨Nat.le_refl a.top, hrel.marksMono⟩
  · exact hrel.topLePeak
  · exact hrel.disjoint
  · intro h
    unfold HandleRel
    have hh := hrel.handles h
    unfold HandleRel at hh
    simp only [stepPerceus, stepArena]
    cases hsl : a.slots h with
    | none => rw [hsl] at hh; exact hh
    | some sl =>
        rw [hsl] at hh
        rcases hh with ⟨hHeap, o, hObj, hAlive, hKind, hSize, hFrame, hIn, hWords⟩
        have hLe := slotInMarks_le_top hIn
        exact ⟨hHeap, o, hObj, hAlive, hKind, hSize, hFrame,
               ⟨hLe, Or.inr ⟨hLe, hIn⟩⟩, hWords⟩
  · exact hrel.fresh

/-- Theorem 20: Exiting a frame performs O(1) bulk reclamation of all frame-local promoted
    records, tuples, and fixed-bound arrays (with optional scrubbing) and preserves `HeapArenaRel`. -/
theorem step_exitFrame_preserves_rel
    {p : PerceusState} {a : ArenaState}
    (hrel : HeapArenaRel p a) (reclaimHandles : List Nat) (scrub : Bool)
    (hwf : StepWf a (.exitFrame reclaimHandles scrub)) :
    HeapArenaRel (stepPerceus p (.exitFrame reclaimHandles scrub))
                 (stepArena a (.exitFrame reclaimHandles scrub)) := by
  rcases hwf with ⟨hDepthPos, hReclaim⟩
  cases hm : a.marks with
  | nil =>
      have hd0 : a.depth = 0 := by rw [← hrel.marksLen, hm]; rfl
      rw [hd0] at hDepthPos
      exact absurd hDepthPos (Nat.lt_irrefl 0)
  | cons m rest =>
      have hDepthEqRest : a.depth = rest.length + 1 := by
        rw [← hrel.marksLen, hm]; rfl
      have hmMono : m ≤ a.top ∧ MarksMonotone m rest := by
        have h := hrel.marksMono; rw [hm] at h; exact h
      constructor
      · simp [stepPerceus, stepArena, hm, hrel.nextEq]
      · simp [stepPerceus, stepArena, hm, hrel.depthEq]
      · simp [stepPerceus, stepArena, hm, hrel.obsEq]
      · simp [stepArena, hm, hDepthEqRest]
      · simp [stepArena, hm]; exact hmMono.2
      · simp [stepArena, hm]; exact Nat.le_trans hmMono.1 hrel.topLePeak
      · intro h₁ h₂ sl₁ sl₂ hne hs₁ hs₂
        simp only [stepArena, hm, clearFrameSlots] at hs₁ hs₂
        cases h₁old : a.slots h₁ with
        | none => rw [h₁old] at hs₁; cases hs₁
        | some s₁ =>
            rw [h₁old] at hs₁
            by_cases hf₁ : s₁.frame = a.depth
            · simp [hf₁] at hs₁
            · simp only [hf₁, ite_false, Option.some.injEq] at hs₁
              subst hs₁
              cases h₂old : a.slots h₂ with
              | none => rw [h₂old] at hs₂; cases hs₂
              | some s₂ =>
                  rw [h₂old] at hs₂
                  by_cases hf₂ : s₂.frame = a.depth
                  · simp [hf₂] at hs₂
                  · simp only [hf₂, ite_false, Option.some.injEq] at hs₂
                    subst hs₂
                    exact hrel.disjoint h₁ h₂ s₁ s₂ hne h₁old h₂old
      · intro h
        unfold HandleRel
        simp only [stepPerceus, stepArena, hm, clearFrameSlots]
        have hh := hrel.handles h
        unfold HandleRel at hh
        cases hsl : a.slots h with
        | none =>
            rw [hsl] at hh
            have hNotMem : h ∉ reclaimHandles := by
              intro hmem
              rcases (hReclaim h).mp hmem with ⟨sl, hsl', _⟩
              rw [hsl] at hsl'; cases hsl'
            rw [dropHandlesPerceus_of_not_mem _ _ _ hNotMem]
            exact hh
        | some sl =>
            rw [hsl] at hh
            rcases hh with ⟨hHeap, o, hObj, hAlive, hKind, hSize, hFrame, hIn, hWords⟩
            by_cases hf : sl.frame = a.depth
            · simp only [hf, ite_true]
              right
              have hMem : h ∈ reclaimHandles := (hReclaim h).mpr ⟨sl, hsl, hf⟩
              exact ⟨hHeap, dropHandlesPerceus_of_mem_some p.objs reclaimHandles h o hMem hObj⟩
            · simp only [hf, ite_false]
              have hNotMem : h ∉ reclaimHandles := by
                intro hmem
                rcases (hReclaim h).mp hmem with ⟨sl', hsl', hf'⟩
                rw [hsl] at hsl'
                cases hsl'
                exact hf hf'
              rw [hm] at hIn
              have hneRest : sl.frame ≠ rest.length + 1 := by
                rw [← hDepthEqRest]; exact hf
              rcases hIn.2 with hEqRest | ⟨hLeM, hInRest⟩
              · exact absurd hEqRest hneRest
              · refine ⟨hHeap, o, ?_, hAlive, hKind, hSize, hFrame, hInRest, ?_⟩
                · rw [dropHandlesPerceus_of_not_mem _ _ _ hNotMem]; exact hObj
                · intro i hi
                  cases scrub with
                  | false => exact hWords i hi
                  | true =>
                      simp only [ite_true]
                      have hltM : sl.base + i < m :=
                        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi sl.base) hLeM
                      rw [scrub_preserves_below_mark a.arenaMem m a.top (sl.base + i) hltM]
                      exact hWords i hi
      · intro h hge
        have hfr := hrel.fresh h hge
        simp only [stepPerceus, stepArena, hm, clearFrameSlots]
        refine ⟨dropHandlesPerceus_of_none _ _ _ hfr.1, ?_, hfr.2.2⟩
        rw [hfr.2.1]

/-- Theorem 21: Emitting a scalar return value preserves `HeapArenaRel`. -/
theorem step_emitReturn_preserves_rel
    {p : PerceusState} {a : ArenaState}
    (hrel : HeapArenaRel p a) (val : Int) :
    HeapArenaRel (stepPerceus p (.emitReturn val)) (stepArena a (.emitReturn val)) where
  nextEq    := hrel.nextEq
  depthEq   := hrel.depthEq
  obsEq     := by simp [stepPerceus, stepArena, hrel.obsEq]
  marksLen  := hrel.marksLen
  marksMono := hrel.marksMono
  topLePeak := hrel.topLePeak
  disjoint  := hrel.disjoint
  handles   := hrel.handles
  fresh     := hrel.fresh

/-- Theorem 22: Unified single-step bisimulation preservation for any well-formed instruction. -/
theorem step_preserves_rel
    {p : PerceusState} {a : ArenaState} {inst : Inst}
    (hrel : HeapArenaRel p a) (hwf : StepWf a inst) :
    HeapArenaRel (stepPerceus p inst) (stepArena a inst) := by
  cases inst with
  | alloc kind initVal promoted =>
      cases promoted with
      | true  => exact (step_alloc_promoted_preserves_rel hrel kind initVal).1
      | false => exact step_alloc_heap_preserves_rel hrel kind initVal
  | read h idx => exact step_read_preserves_rel hrel h idx
  | write h idx val => exact step_write_preserves_rel hrel h idx val
  | enterFrame => exact step_enterFrame_preserves_rel hrel
  | exitFrame reclaimHandles scrub =>
      exact step_exitFrame_preserves_rel hrel reclaimHandles scrub hwf
  | emitReturn val => exact step_emitReturn_preserves_rel hrel val

/-! ## Section 5: Multi-Step Observable Equivalence, O(1) Bulk Reset & Zero-RC Traffic -/

/-- Theorem 23: Multi-step bisimulation preservation for any well-formed program. -/
theorem execProg_preserves_rel
    {p : PerceusState} {a : ArenaState} {prog : List Inst}
    (hrel : HeapArenaRel p a) (hwf : ProgWf a prog) :
    HeapArenaRel (execPerceus p prog) (execArena a prog) := by
  induction prog generalizing p a with
  | nil => exact hrel
  | cons inst rest ih =>
      exact ih (step_preserves_rel hrel hwf.1) hwf.2

/-- Theorem 24 (Main Semantic Equivalence): Any well-formed program with promoted records,
    tuples, and fixed-bound arrays produces the exact same observable trace as the reference
    Perceus RC heap machine. -/
theorem execProg_identical_observable_semantics
    {p : PerceusState} {a : ArenaState} {prog : List Inst}
    (hrel : HeapArenaRel p a) (hwf : ProgWf a prog) :
    (execPerceus p prog).obs = (execArena a prog).obs :=
  (execProg_preserves_rel hrel hwf).obsEq

/-- Theorem 25 (O(1) Bulk Reclamation): Reclaiming `k` promoted allocations at frame exit
    costs exactly 1 bump-pointer reset in `ArenaState`, independent of `k`, whereas
    reference Perceus executes `k` RC drop ops and `k` individual free ops. -/
theorem bulk_reset_is_O1_vs_perceus_linear_drops
    (p : PerceusState) (a : ArenaState) (m : Nat) (rest : List Nat)
    (reclaimHandles : List Nat) (scrub : Bool)
    (hmarks : a.marks = m :: rest) :
    (stepArena a (.exitFrame reclaimHandles scrub)).resetOps = a.resetOps + 1 ∧
    (stepArena a (.exitFrame reclaimHandles scrub)).freeOps = a.freeOps ∧
    (stepArena a (.exitFrame reclaimHandles scrub)).rcOps = a.rcOps ∧
    (stepPerceus p (.exitFrame reclaimHandles scrub)).rcOps = p.rcOps + reclaimHandles.length ∧
    (stepPerceus p (.exitFrame reclaimHandles scrub)).freeOps = p.freeOps + reclaimHandles.length := by
  simp [stepArena, stepPerceus, hmarks]

/-- Theorem 26 (Zero RC & Zero Heap Traffic): Allocating any sequence of promoted records,
    tuples, and fixed-bound arrays incurs 0 RC ops and 0 heap allocations in `ArenaState`,
    versus `ks.length` RC ops and `ks.length` heap allocations in `PerceusState`. -/
theorem promoted_alloc_sequence_zero_rc_zero_heap
    (p : PerceusState) (a : ArenaState) (ks : List (AllocKind × Int)) :
    let prog := ks.map (fun kv => Inst.alloc kv.1 kv.2 true)
    (execArena a prog).rcOps = a.rcOps ∧
    (execArena a prog).heapAllocs = a.heapAllocs ∧
    (execPerceus p prog).rcOps = p.rcOps + ks.length ∧
    (execPerceus p prog).heapAllocs = p.heapAllocs + ks.length := by
  induction ks generalizing p a with
  | nil => simp [execArena, execPerceus]
  | cons kv rest ih =>
      simp only [List.map_cons, execArena, execPerceus, List.length_cons]
      have h := ih (stepPerceus p (.alloc kv.1 kv.2 true)) (stepArena a (.alloc kv.1 kv.2 true))
      simp only [stepArena, stepPerceus, ite_true] at h ⊢
      omega

/-- Theorem 27 (Zero-RC In-Place Write): Writing a field/element of a promoted record, tuple,
    or fixed-bound array incurs 0 RC uniqueness checks vs 1 in Perceus. -/
theorem promoted_write_zero_rc_vs_perceus_cow_check
    {p : PerceusState} {a : ArenaState} (hrel : HeapArenaRel p a)
    (h idx : Nat) (val : Int) (sl : ArenaSlot)
    (hsl : a.slots h = some sl) (hlt : idx < sl.size) :
    (stepArena a (.write h idx val)).rcOps = a.rcOps ∧
    (stepPerceus p (.write h idx val)).rcOps = p.rcOps + 1 := by
  have hh := hrel.handles h
  unfold HandleRel at hh
  rw [hsl] at hh
  rcases hh with ⟨_, o, hObj, hAlive, _, hSize, _, hIn, _⟩
  have hLe := slotInMarks_le_top hIn
  simp [stepArena, stepPerceus, hsl, hObj, hAlive, hLe, ← hSize, hlt]

/-! ## Section 6: Loop-Frame Multi-Iteration Soundness & O(1) Peak Watermark -/

/-- One canonical loop iteration that enters a frame, allocates a promoted record (`rWords`),
    a promoted tuple (`tWords`), and a promoted fixed-bound array (`aWords`), performs a write
    and reads across all three, and bulk-reclaims all three in O(1) on frame exit. -/
def loopIterProg (baseHandle : Nat) (rWords tWords aWords : Nat) (iterVal : Int) (scrub : Bool) :
    List Inst :=
  [ .enterFrame
  , .alloc (.record rWords) iterVal true
  , .alloc (.tuple tWords) (iterVal + 1) true
  , .alloc (.fixedArr aWords) (iterVal + 2) true
  , .write (baseHandle + 2) 0 (iterVal + 10)
  , .read baseHandle 0
  , .read (baseHandle + 1) 0
  , .read (baseHandle + 2) 0
  , .exitFrame [baseHandle, baseHandle + 1, baseHandle + 2] scrub
  ]

/-- Total arena words needed by a single loop iteration. -/
def loopIterWords (rWords tWords aWords : Nat) : Nat :=
  rWords + tWords + aWords

/-- Execute `n` sequential iterations of `loopIterProg` on `ArenaState`. -/
def runLoopArena (rWords tWords aWords : Nat) (scrub : Bool) : Nat → ArenaState → ArenaState
  | 0, a     => a
  | n + 1, a =>
      let a1 := execArena a (loopIterProg a.nextHandle rWords tWords aWords (Int.ofNat n) scrub)
      runLoopArena rWords tWords aWords scrub n a1

/-- Execute `n` sequential iterations of `loopIterProg` on `PerceusState`. -/
def runLoopPerceus (rWords tWords aWords : Nat) (scrub : Bool) : Nat → PerceusState → PerceusState
  | 0, p     => p
  | n + 1, p =>
      let p1 := execPerceus p (loopIterProg p.nextHandle rWords tWords aWords (Int.ofNat n) scrub)
      runLoopPerceus rWords tWords aWords scrub n p1

/-- Helper: `loopIterProg` is well-formed on any `ArenaState` whose `nextHandle` and above are
    fresh and whose existing slots all live at depth `≤ a.depth`. -/
theorem loopIterProg_wf
    {p : PerceusState} {a : ArenaState} (hrel : HeapArenaRel p a)
    (rWords tWords aWords : Nat) (iterVal : Int) (scrub : Bool) :
    ProgWf a (loopIterProg a.nextHandle rWords tWords aWords iterVal scrub) := by
  have hOldDepth : ∀ h sl, a.slots h = some sl → sl.frame ≤ a.depth := by
    intro h sl hsl
    have hh := hrel.handles h
    unfold HandleRel at hh
    rw [hsl] at hh
    rcases hh with ⟨_, _, _, _, _, _, _, hIn, _⟩
    rw [← hrel.marksLen]
    exact slotInMarks_frame_le hIn
  simp only [loopIterProg, ProgWf, StepWf]
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_, trivial⟩
  have hPostDepth :
      (stepArena (stepArena (stepArena (stepArena (stepArena (stepArena (stepArena
        (stepArena a .enterFrame)
        (.alloc (.record rWords) iterVal true))
        (.alloc (.tuple tWords) (iterVal + 1) true))
        (.alloc (.fixedArr aWords) (iterVal + 2) true))
        (.write (a.nextHandle + 2) 0 (iterVal + 10)))
        (.read a.nextHandle 0))
        (.read (a.nextHandle + 1) 0))
        (.read (a.nextHandle + 2) 0)).depth = a.depth + 1 := by
    simp only [stepArena, AllocKind.wordSize, ite_true]
    by_cases h0 : 0 < aWords <;> simp [h0]
  have hPostSlots :
      (stepArena (stepArena (stepArena (stepArena (stepArena (stepArena (stepArena
        (stepArena a .enterFrame)
        (.alloc (.record rWords) iterVal true))
        (.alloc (.tuple tWords) (iterVal + 1) true))
        (.alloc (.fixedArr aWords) (iterVal + 2) true))
        (.write (a.nextHandle + 2) 0 (iterVal + 10)))
        (.read a.nextHandle 0))
        (.read (a.nextHandle + 1) 0))
        (.read (a.nextHandle + 2) 0)).slots =
      (fun k =>
        if k = a.nextHandle + 2 then
          some ⟨.fixedArr aWords, a.depth + 1, a.top + rWords + tWords, aWords⟩
        else if k = a.nextHandle + 1 then
          some ⟨.tuple tWords, a.depth + 1, a.top + rWords, tWords⟩
        else if k = a.nextHandle then
          some ⟨.record rWords, a.depth + 1, a.top, rWords⟩
        else a.slots k) := by
    funext k
    simp only [stepArena, AllocKind.wordSize, ite_true]
    by_cases h0 : 0 < aWords <;> by_cases e2 : k = a.nextHandle + 2 <;> by_cases e1 : k = a.nextHandle + 1 <;> by_cases e0 : k = a.nextHandle <;> simp [h0, e2, e1, e0, Nat.add_assoc]
  rw [hPostDepth, hPostSlots]
  refine ⟨Nat.succ_pos a.depth, ?_⟩
  intro h
  constructor
  · intro hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ⟨⟨.record rWords, a.depth + 1, a.top, rWords⟩, by simp, rfl⟩
    · exact ⟨⟨.tuple tWords, a.depth + 1, a.top + rWords, tWords⟩, by simp, rfl⟩
    · exact ⟨⟨.fixedArr aWords, a.depth + 1, a.top + rWords + tWords, aWords⟩, by simp, rfl⟩
  · rintro ⟨sl, hsl, hfr⟩
    by_cases e2 : h = a.nextHandle + 2
    · simp [e2]
    · by_cases e1 : h = a.nextHandle + 1
      · simp [e1]
      · by_cases e0 : h = a.nextHandle
        · simp [e0]
        · simp only [e2, e1, e0, ite_false] at hsl
          have hle := hOldDepth h sl hsl
          omega

/-- Theorem 28 (Single Loop Iteration Top Restoration & Peak Bound):
    One loop iteration restores `top` to `a.top`, preserves `marks` and `depth`,
    advances `resetOps` by 1, and bounds `peakTop` by `max a.peakTop (a.top + rWords + tWords + aWords)`. -/
theorem loop_iter_restores_arena_top
    (a : ArenaState) (rWords tWords aWords : Nat) (iterVal : Int) (scrub : Bool) :
    let a' := execArena a (loopIterProg a.nextHandle rWords tWords aWords iterVal scrub)
    a'.top = a.top ∧
    a'.marks = a.marks ∧
    a'.depth = a.depth ∧
    a'.resetOps = a.resetOps + 1 ∧
    a'.peakTop ≤ Nat.max a.peakTop (a.top + loopIterWords rWords tWords aWords) := by
  dsimp only [loopIterProg, execArena, loopIterWords]
  simp only [stepArena, AllocKind.wordSize, ite_true]
  by_cases h0 : 0 < aWords <;> simp [h0, Nat.add_assoc]

/-- Theorem 29 (Arbitrary N-Iteration Zero-Leak Top Restoration & O(1) Bounded Watermark):
    Across ANY `n : Nat` loop iterations allocating non-escaping records, tuples, and
    fixed-bound arrays, `top` always returns to `a.top` (zero leak), `resetOps = a.resetOps + n`,
    and `peakTop` is strictly bounded by `max a.peakTop (a.top + rWords + tWords + aWords)` —
    completely independent of `n`! -/
theorem loop_n_iters_bounded_watermark
    (rWords tWords aWords : Nat) (scrub : Bool) (n : Nat) (a : ArenaState) :
    let aN := runLoopArena rWords tWords aWords scrub n a
    aN.top = a.top ∧
    aN.marks = a.marks ∧
    aN.depth = a.depth ∧
    aN.resetOps = a.resetOps + n ∧
    aN.peakTop ≤ Nat.max a.peakTop (a.top + loopIterWords rWords tWords aWords) := by
  induction n generalizing a with
  | zero =>
      simp [runLoopArena]
      exact Nat.le_max_left _ _
  | succ k ih =>
      dsimp only [runLoopArena]
      have h1 := loop_iter_restores_arena_top a rWords tWords aWords (Int.ofNat k) scrub
      let a1 := execArena a (loopIterProg a.nextHandle rWords tWords aWords (Int.ofNat k) scrub)
      have hrest := ih a1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hrest.1, h1.1]
      · rw [hrest.2.1, h1.2.1]
      · rw [hrest.2.2.1, h1.2.2.1]
      · rw [hrest.2.2.2.1, h1.2.2.2.1]; omega
      · have hpeak : a1.peakTop ≤ Nat.max a.peakTop (a.top + loopIterWords rWords tWords aWords) :=
          h1.2.2.2.2
        have htop : a1.top = a.top := h1.1
        have hbound := hrest.2.2.2.2
        rw [htop] at hbound
        exact Nat.le_trans hbound (Nat.max_le.mpr ⟨hpeak, Nat.le_max_right _ _⟩)

/-- Theorem 30 (Arbitrary N-Iteration Bisimulation & Identical Observable Semantics):
    Across ANY `n : Nat` loop iterations, the Perceus heap machine and the stack/bump-arena
    machine remain bisimilar and produce identical observable traces. -/
theorem loop_n_iters_identical_observable_semantics
    (rWords tWords aWords : Nat) (scrub : Bool) (n : Nat)
    {p : PerceusState} {a : ArenaState} (hrel : HeapArenaRel p a) :
    HeapArenaRel (runLoopPerceus rWords tWords aWords scrub n p)
                 (runLoopArena rWords tWords aWords scrub n a) ∧
    (runLoopPerceus rWords tWords aWords scrub n p).obs =
    (runLoopArena rWords tWords aWords scrub n a).obs := by
  induction n generalizing p a with
  | zero =>
      exact ⟨hrel, hrel.obsEq⟩
  | succ k ih =>
      dsimp only [runLoopPerceus, runLoopArena]
      rw [hrel.nextEq]
      have hwf := loopIterProg_wf hrel rWords tWords aWords (Int.ofNat k) scrub
      have hrel1 := execProg_preserves_rel hrel hwf
      exact ih hrel1

/-! ## Section 7: Negative-Control & Impossibility Theorems -/

/-- Negative Control 1 (`neg_escaping_return_dangles_after_reset`):
    If a promoted record escapes via return past `exitFrame`, reading it in the bump arena
    yields `.faultUaf`, whereas a heap-allocated Perceus record (not reclaimed at frame exit)
    remains live and returns `.readOk 42`. Proves the `#escapingReturn` guard is mandatory. -/
theorem neg_escaping_return_dangles_after_reset :
    let progArena : List Inst :=
      [ .enterFrame
      , .alloc (.record 2) 42 true
      , .exitFrame [] false
      , .read 0 0 ]
    let progPerceus : List Inst :=
      [ .enterFrame
      , .alloc (.record 2) 42 false
      , .exitFrame [] false
      , .read 0 0 ]
    (execArena ArenaState.init progArena).obs = [.faultUaf] ∧
    (execPerceus PerceusState.init progPerceus).obs = [.readOk 42] := by
  decide

/-- Negative Control 2 (`neg_escaping_store_into_heap_dangles_after_reset`):
    If a promoted fixed-bound array handle (`h = 1`) is stored into a surviving outer heap
    record (`h = 0`) and dereferenced after `exitFrame`, the bump arena returns `.faultUaf`
    while Perceus keeps it alive (`.readOk 99`). Proves `#escapingStore` must block promotion. -/
theorem neg_escaping_store_into_heap_dangles_after_reset :
    let progArena : List Inst :=
      [ .alloc (.record 1) 0 false
      , .enterFrame
      , .alloc (.fixedArr 3) 99 true
      , .write 0 0 1
      , .exitFrame [] false
      , .read 1 0 ]
    let progPerceus : List Inst :=
      [ .alloc (.record 1) 0 false
      , .enterFrame
      , .alloc (.fixedArr 3) 99 false
      , .write 0 0 1
      , .exitFrame [] false
      , .read 1 0 ]
    (execArena ArenaState.init progArena).obs = [.writeOk, .faultUaf] ∧
    (execPerceus PerceusState.init progPerceus).obs = [.writeOk, .readOk 99] := by
  decide

/-- Negative Control 3 (`neg_aliased_handle_overwritten_next_loop_iter`):
    If an alias to a bump-arena address (`base = 0`) survives across a loop iteration's
    `exitFrame`, the next iteration's bump allocation reuses offset `0` and silently overwrites
    the payload (`111` → `222`). Proves zero-aliasing and frame-dominance are mandatory. -/
theorem neg_aliased_handle_overwritten_next_loop_iter :
    let a1 := execArena ArenaState.init
      [ .enterFrame
      , .alloc (.tuple 2) 111 true
      , .exitFrame [0] false ]
    let a2 := execArena a1
      [ .enterFrame
      , .alloc (.tuple 2) 222 true ]
    a1.arenaMem 0 = 111 ∧
    a2.arenaMem 0 = 222 ∧
    a1.arenaMem 0 ≠ a2.arenaMem 0 := by
  decide

/-- Negative Control 4 (`neg_unbounded_dynArr_rejected_fail_closed`):
    Even when all other conditions hold (`cryptosafe = false`, `irValid = true`, `noEscape`,
    `zeroAlias = true`, `dominatedByFrame = true`), a dynamic array is rejected fail-closed. -/
theorem neg_unbounded_dynArr_rejected_fail_closed (n budget maxS : Nat) :
    let pol : PromoPolicy := ⟨false, true, maxS, budget⟩
    let site : AllocSite := ⟨.dynArr n, .noEscape, true, true, false⟩
    canPromote pol site = false ∧
    choosePromoTarget pol site = .heapPerceus := by
  simp [canPromote, choosePromoTarget, AllocKind.isStaticBounded]

/-- Negative Control 5 (`neg_over_budget_fixedArr_rejected_fail_closed`):
    A fixed-bound array whose size exceeds `frameBudgetWords` (e.g. 512 > 64) is rejected
    fail-closed to prevent stack/arena frame overflow. -/
theorem neg_over_budget_fixedArr_rejected_fail_closed :
    let pol : PromoPolicy := ⟨false, true, 16, 64⟩
    let site : AllocSite := ⟨.fixedArr 512, .loopLocal, true, true, true⟩
    canPromote pol site = false ∧
    choosePromoTarget pol site = .heapPerceus := by
  decide

/-- Negative Control 6 (`neg_cryptosafe_unscrubbed_reset_leaks_secret`):
    Resetting a bump arena without scrubbing (`scrub = false`) leaves a secret payload word
    (`0x5EC4E7`) readable at arena offset `0`, whereas `scrub = true` zeroes offset `0`, and
    the `@cryptosafe` policy rejects promotion altogether. -/
theorem neg_cryptosafe_unscrubbed_reset_leaks_secret :
    let secret : Int := 0x5EC4E7
    let aUnscrubbed := execArena ArenaState.init
      [ .enterFrame
      , .alloc (.record 2) secret true
      , .exitFrame [0] false ]
    let aScrubbed := execArena ArenaState.init
      [ .enterFrame
      , .alloc (.record 2) secret true
      , .exitFrame [0] true ]
    let csPol : PromoPolicy := ⟨true, true, 16, 64⟩
    let site : AllocSite := ⟨.record 2, .frameLocal, true, true, false⟩
    aUnscrubbed.arenaMem 0 = secret ∧
    aUnscrubbed.arenaMem 0 ≠ 0 ∧
    aScrubbed.arenaMem 0 = 0 ∧
    choosePromoTarget csPol site = .heapPerceus := by
  decide

/-- Negative Control 7 (`neg_oob_fixedArr_write_corrupts_adjacent_slot`):
    An unchecked out-of-bounds write at index `2` on a 2-word fixed-bound array (`base = 0`)
    corrupts the adjacent promoted tuple's field `0` (`base = 2`), whereas checked `stepArena`
    rejects the write with `.faultOob` and leaves the adjacent tuple intact. -/
theorem neg_oob_fixedArr_write_corrupts_adjacent_slot :
    let aBase := execArena ArenaState.init
      [ .enterFrame
      , .alloc (.fixedArr 2) 10 true
      , .alloc (.tuple 2) 77 true ]
    let uncheckedMem := writeWord aBase.arenaMem (0 + 2) 999
    let checkedState := stepArena aBase (.write 0 2 999)
    uncheckedMem 2 = 999 ∧
    uncheckedMem 2 ≠ 77 ∧
    checkedState.arenaMem 2 = 77 ∧
    checkedState.obs = [.faultOob] := by
  decide

/-- Negative Control 8 (`neg_impure_call_and_global_escape_rejected`):
    Allocations escaping to an impure/external call/port or global are rejected fail-closed. -/
theorem neg_impure_call_and_global_escape_rejected (pol : PromoPolicy) (k : AllocKind) :
    choosePromoTarget pol ⟨k, .escapingCallOrPort, true, true, false⟩ = .heapPerceus ∧
    choosePromoTarget pol ⟨k, .escapingGlobal, true, true, false⟩ = .heapPerceus ∧
    choosePromoTarget pol ⟨k, .aliasedPhi, true, true, false⟩ = .heapPerceus := by
  refine ⟨?_, ?_, ?_⟩
  · exact choosePromoTarget_heap_of_escaping pol _ rfl
  · exact choosePromoTarget_heap_of_escaping pol _ rfl
  · exact choosePromoTarget_heap_of_escaping pol _ rfl

/-! ## Section 8: Standard-Library Verification Checks (`#print axioms`) -/

#print axioms ZedVerify.BeyondPerceusArenaEscapeStackPromoteSound.choosePromoTarget_promoted_iff_canPromote
#print axioms ZedVerify.BeyondPerceusArenaEscapeStackPromoteSound.record_tuple_fixedArr_promotable
#print axioms ZedVerify.BeyondPerceusArenaEscapeStackPromoteSound.execProg_identical_observable_semantics
#print axioms ZedVerify.BeyondPerceusArenaEscapeStackPromoteSound.bulk_reset_is_O1_vs_perceus_linear_drops
#print axioms ZedVerify.BeyondPerceusArenaEscapeStackPromoteSound.promoted_alloc_sequence_zero_rc_zero_heap
#print axioms ZedVerify.BeyondPerceusArenaEscapeStackPromoteSound.loop_n_iters_bounded_watermark
#print axioms ZedVerify.BeyondPerceusArenaEscapeStackPromoteSound.loop_n_iters_identical_observable_semantics
#print axioms ZedVerify.BeyondPerceusArenaEscapeStackPromoteSound.neg_escaping_return_dangles_after_reset
#print axioms ZedVerify.BeyondPerceusArenaEscapeStackPromoteSound.neg_aliased_handle_overwritten_next_loop_iter
#print axioms ZedVerify.BeyondPerceusArenaEscapeStackPromoteSound.neg_cryptosafe_unscrubbed_reset_leaks_secret
#print axioms ZedVerify.BeyondPerceusArenaEscapeStackPromoteSound.neg_oob_fixedArr_write_corrupts_adjacent_slot

end ZedVerify.BeyondPerceusArenaEscapeStackPromoteSound
