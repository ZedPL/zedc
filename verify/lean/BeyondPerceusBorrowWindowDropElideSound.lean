/-
  Beyond-Perceus Wave 42 — Zero-Trust Lean 4.36 Formal Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/BeyondPerceusBorrowWindowDropElideSound.lean

  Formalizes Zed's zero-aliasing static borrow windows:
  Proves that read-only, non-escaping borrows confined strictly within a
  dominating owner's lexical/CFG lifetime require ZERO `s1_rc_dup` and ZERO
  `s1_rc_drop` instructions while preserving:
    - Exact read-value bisimulation (identical observable read traces),
    - Zero use-after-free (UAF) and zero double-free faults,
    - Exact Perceus reference-count conservation (`rc + drops = 1 + dups`),
    - Exact Perceus live-object count (`liveObjects = 0` upon owner release),
    - Unique owner refcount (`rc = 1`) after borrow-window exit,
    - Multi-object framing and arbitrary nesting / CFG diamond composition,
    - Fail-closed negative-control theorems proving each dropped precondition
      causes a concrete UAF, double-free, read-stability violation, or leak.

  Verify standalone with:
    lean --trust=0 -DwarningAsError=true verify/lean/BeyondPerceusBorrowWindowDropElideSound.lean
-/

namespace ZedVerify.BeyondPerceusBorrowWindowDropElideSound

/-! ## Section 1: Core Heap & Perceus Runtime Model -/

/-- Heap object identifier. -/
abbrev ObjId := Nat

/-- Abstract scalar payload stored in a heap cell. -/
abbrev Val := Nat

/-- Outcome of reading a heap cell (explicitly models use-after-free). -/
inductive ReadOutcome where
  | ok (v : Val)
  | uaf
  deriving DecidableEq, Repr

/-- Per-object heap cell tracking payload, Perceus refcount, liveness, and RC counters. -/
structure HeapCell where
  val   : Val
  rc    : Nat
  live  : Bool
  dups  : Nat
  drops : Nat
  freed : Bool
  deriving DecidableEq, Repr

/-- Functional heap mapping object IDs to optional heap cells. -/
abbrev Heap := ObjId → Option HeapCell

/-- Empty initial heap. -/
def emptyHeap : Heap := fun _ => none

/-- Pointwise heap update. -/
def setCell (h : Heap) (id : ObjId) (c : Option HeapCell) : Heap :=
  fun k => if k == id then c else h k

/-- Perceus runtime execution state. -/
structure PerceusState where
  heap             : Heap
  liveObjects      : Nat
  dupOps           : Nat
  dropOps          : Nat
  uafFaults        : Nat
  doubleFreeFaults : Nat
  reads            : List ReadOutcome

/-- Empty initial Perceus state. -/
def initState : PerceusState :=
  { heap := emptyHeap
    liveObjects := 0
    dupOps := 0
    dropOps := 0
    uafFaults := 0
    doubleFreeFaults := 0
    reads := [] }

/-- Per-cell Perceus reference-count conservation invariant:
    `rc + drops = 1 + dups`, `live = true ↔ rc > 0`, and `freed = true ↔ rc = 0`. -/
def CellWF (c : HeapCell) : Prop :=
  c.rc + c.drops = 1 + c.dups ∧
  (c.live = true ↔ c.rc > 0) ∧
  (c.freed = true ↔ c.rc = 0)

/-- Allocate a fresh object `id` with initial payload `v` and `rc = 1`.
    If `id` is already absent, increments `liveObjects` by 1. -/
def allocObj (st : PerceusState) (id : ObjId) (v : Val) : PerceusState :=
  let cell : HeapCell :=
    { val := v, rc := 1, live := true, dups := 0, drops := 0, freed := false }
  match st.heap id with
  | none =>
      { st with
        heap := setCell st.heap id (some cell)
        liveObjects := st.liveObjects + 1 }
  | some _ =>
      { st with
        heap := setCell st.heap id (some cell) }

/-- Execute `s1_rc_dup` on `id`.
    If `id` is live (`rc > 0`), increments `rc`, `dups`, and `dupOps`.
    Otherwise records a UAF fault. -/
def s1RcDup (st : PerceusState) (id : ObjId) : PerceusState :=
  match st.heap id with
  | none =>
      { st with uafFaults := st.uafFaults + 1 }
  | some c =>
      if c.live && decide (c.rc > 0) then
        let c' : HeapCell := { c with rc := c.rc + 1, dups := c.dups + 1 }
        { st with
          heap := setCell st.heap id (some c')
          dupOps := st.dupOps + 1 }
      else
        { st with uafFaults := st.uafFaults + 1 }

/-- Execute `s1_rc_drop` on `id`.
    If `id` is live (`rc > 0`), decrements `rc`, increments `drops` and `dropOps`,
    and if `rc` reaches `0`, marks `live := false`, `freed := true`, and decrements `liveObjects`.
    Dropping an already-freed cell records a double-free fault; dropping an unallocated ID records UAF. -/
def s1RcDrop (st : PerceusState) (id : ObjId) : PerceusState :=
  match st.heap id with
  | none =>
      { st with uafFaults := st.uafFaults + 1 }
  | some c =>
      if c.live && decide (c.rc > 0) then
        let newRc := c.rc - 1
        let stillLive := decide (newRc > 0)
        let c' : HeapCell :=
          { c with
            rc := newRc
            live := stillLive
            drops := c.drops + 1
            freed := !stillLive }
        { st with
          heap := setCell st.heap id (some c')
          liveObjects := if stillLive then st.liveObjects else st.liveObjects - 1
          dropOps := st.dropOps + 1 }
      else if c.freed then
        { st with doubleFreeFaults := st.doubleFreeFaults + 1 }
      else
        { st with uafFaults := st.uafFaults + 1 }

/-- Read the payload of object `id`. Appends `.ok v` if live, otherwise `.uaf` and increments `uafFaults`. -/
def readObj (st : PerceusState) (id : ObjId) : PerceusState :=
  match st.heap id with
  | some c =>
      if c.live && decide (c.rc > 0) then
        { st with reads := st.reads ++ [.ok c.val] }
      else
        { st with uafFaults := st.uafFaults + 1, reads := st.reads ++ [.uaf] }
  | none =>
      { st with uafFaults := st.uafFaults + 1, reads := st.reads ++ [.uaf] }

/-- Mutate the payload of object `id` to `v`. If dead/missing, records a UAF fault. -/
def writeObj (st : PerceusState) (id : ObjId) (v : Val) : PerceusState :=
  match st.heap id with
  | some c =>
      if c.live && decide (c.rc > 0) then
        let c' : HeapCell := { c with val := v }
        { st with heap := setCell st.heap id (some c') }
      else
        { st with uafFaults := st.uafFaults + 1 }
  | none =>
      { st with uafFaults := st.uafFaults + 1 }

/-! ### Basic Heap Lemmas -/

theorem setCell_eq (h : Heap) (id : ObjId) (c : Option HeapCell) :
    setCell h id c id = c := by
  simp [setCell]

theorem setCell_ne (h : Heap) (id k : ObjId) (c : Option HeapCell) (hne : k ≠ id) :
    setCell h id c k = h k := by
  simp [setCell, hne]

/-! ## Section 2: Perceus Conservation Laws -/

/-- Theorem 1: Fresh allocation establishes `CellWF` and increments `liveObjects` by 1. -/
theorem perceus_conservation_alloc (st : PerceusState) (id : ObjId) (v : Val)
    (hNone : st.heap id = none) :
    ∃ c, (allocObj st id v).heap id = some c ∧
      CellWF c ∧
      c.rc = 1 ∧
      (allocObj st id v).liveObjects = st.liveObjects + 1 := by
  refine ⟨{ val := v, rc := 1, live := true, dups := 0, drops := 0, freed := false }, ?_, ?_, rfl, ?_⟩
  · simp [allocObj, hNone, setCell]
  · refine ⟨rfl, ?_, ?_⟩
    · simp
    · simp
  · simp [allocObj, hNone]

/-- Theorem 2: Live `s1_rc_dup` preserves `CellWF`, increments `rc` by 1, and preserves `liveObjects`. -/
theorem perceus_conservation_dup (st : PerceusState) (id : ObjId) (c : HeapCell)
    (hGet : st.heap id = some c) (hWF : CellWF c) (hLive : c.live = true) :
    ∃ c', (s1RcDup st id).heap id = some c' ∧
      CellWF c' ∧
      c'.rc = c.rc + 1 ∧
      c'.live = true ∧
      (s1RcDup st id).liveObjects = st.liveObjects ∧
      (s1RcDup st id).dupOps = st.dupOps + 1 := by
  rcases hWF with ⟨hCons, hLiveIff, hFreedIff⟩
  have hRcPos : c.rc > 0 := hLiveIff.mp hLive
  have hCond : (c.live && decide (c.rc > 0)) = true := by
    simp [hLive, hRcPos]
  refine ⟨{ c with rc := c.rc + 1, dups := c.dups + 1 }, ?_, ?_, rfl, hLive, ?_, ?_⟩
  · simp [s1RcDup, hGet, hCond, setCell]
  · refine ⟨by dsimp only; omega, ?_, ?_⟩
    · constructor
      · intro _; dsimp only; omega
      · intro _; exact hLive
    · constructor
      · intro hF
        have h0 : c.rc = 0 := hFreedIff.mp hF
        omega
      · intro h0; dsimp only at h0; omega
  · simp [s1RcDup, hGet, hCond]
  · simp [s1RcDup, hGet, hCond]

/-- Theorem 3: Live `s1_rc_drop` with `rc ≥ 2` preserves `CellWF`, decrements `rc` by 1,
    keeps the cell live, and preserves `liveObjects`. -/
theorem perceus_conservation_drop_stay_live (st : PerceusState) (id : ObjId) (c : HeapCell)
    (hGet : st.heap id = some c) (hWF : CellWF c) (hLive : c.live = true) (hGe2 : c.rc ≥ 2) :
    ∃ c', (s1RcDrop st id).heap id = some c' ∧
      CellWF c' ∧
      c'.rc = c.rc - 1 ∧
      c'.live = true ∧
      c'.freed = false ∧
      (s1RcDrop st id).liveObjects = st.liveObjects ∧
      (s1RcDrop st id).dropOps = st.dropOps + 1 := by
  rcases hWF with ⟨hCons, _, _⟩
  have hRcPos : c.rc > 0 := by omega
  have hCond : (c.live && decide (c.rc > 0)) = true := by simp [hLive, hRcPos]
  have hStill : decide (c.rc - 1 > 0) = true := by simp; omega
  refine ⟨{ c with rc := c.rc - 1, live := true, drops := c.drops + 1, freed := false },
    ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · simp [s1RcDrop, hGet, hCond, hStill, setCell]
  · refine ⟨by dsimp only; omega, ?_, ?_⟩
    · constructor
      · intro _; dsimp only; omega
      · intro _; rfl
    · constructor
      · intro h; cases h
      · intro h; dsimp only at h; omega
  · simp [s1RcDrop, hGet, hCond, hStill]
  · simp [s1RcDrop, hGet, hCond, hStill]

/-- Theorem 4: Live `s1_rc_drop` with `rc = 1` preserves `CellWF`, frees the cell (`rc = 0`,
    `live = false`, `freed = true`), and decrements `liveObjects` by 1. -/
theorem perceus_conservation_drop_free (st : PerceusState) (id : ObjId) (c : HeapCell)
    (hGet : st.heap id = some c) (hWF : CellWF c) (hLive : c.live = true) (hEq1 : c.rc = 1) :
    ∃ c', (s1RcDrop st id).heap id = some c' ∧
      CellWF c' ∧
      c'.rc = 0 ∧
      c'.live = false ∧
      c'.freed = true ∧
      (s1RcDrop st id).liveObjects = st.liveObjects - 1 ∧
      (s1RcDrop st id).dropOps = st.dropOps + 1 := by
  rcases hWF with ⟨hCons, _, _⟩
  refine ⟨{ c with rc := 0, live := false, drops := c.drops + 1, freed := true },
    ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · simp [s1RcDrop, hGet, hLive, hEq1, setCell]
  · refine ⟨by dsimp only; omega, ?_, ?_⟩
    · constructor
      · intro h; cases h
      · intro h; dsimp only at h; omega
    · simp
  · simp [s1RcDrop, hGet, hLive, hEq1]
  · simp [s1RcDrop, hGet, hLive, hEq1]

/-! ## Section 3: Structured Borrow-Window IR & Static Confinedness Checker -/

/-- Structured IR instructions supporting lexically scoped borrow windows,
    structured CFG branches, reads, writes, owner drops, and escaping stores. -/
inductive WindowInstr where
  | read (id : ObjId)
  | write (id : ObjId) (v : Val)
  | ownerDrop (id : ObjId)
  | escapeStore (id : ObjId)
  | borrowWindow (id : ObjId) (body : List WindowInstr)
  | branch (cond : Bool) (thenBr : List WindowInstr) (elseBr : List WindowInstr)
  deriving Repr

/- Count how many `borrowWindow` scopes target `target` (including nested and active branch arms). -/
mutual
  def countBorrowWindowsInstr (target : ObjId) : WindowInstr → Nat
    | .read _ => 0
    | .write _ _ => 0
    | .ownerDrop _ => 0
    | .escapeStore _ => 0
    | .borrowWindow id body =>
        (if id == target then 1 else 0) + countBorrowWindowsList target body
    | .branch cond thenBr elseBr =>
        if cond then countBorrowWindowsList target thenBr
        else countBorrowWindowsList target elseBr

  def countBorrowWindowsList (target : ObjId) : List WindowInstr → Nat
    | [] => 0
    | i :: rest => countBorrowWindowsInstr target i + countBorrowWindowsList target rest
end

/- Static read-only, non-escaping, non-dropping check on `body` with respect to `target`.
   Returns `true` iff `body` never mutates `target`, never drops `target`, and never
   escapes `target` (across all nested borrow windows and both arms of any branch). -/
mutual
  def isReadOnlyNonEscapingInstr (target : ObjId) : WindowInstr → Bool
    | .read _ => true
    | .write id _ => id != target
    | .ownerDrop id => id != target
    | .escapeStore id => id != target
    | .borrowWindow _ body => isReadOnlyNonEscaping target body
    | .branch _ thenBr elseBr =>
        isReadOnlyNonEscaping target thenBr && isReadOnlyNonEscaping target elseBr

  def isReadOnlyNonEscaping (target : ObjId) : List WindowInstr → Bool
    | [] => true
    | i :: rest => isReadOnlyNonEscapingInstr target i && isReadOnlyNonEscaping target rest
end

/- Static borrow-window confinement check: every `borrowWindow` targeting `target`
   has a read-only, non-escaping, non-dropping body. -/
mutual
  def isStrictlyConfinedInstr (target : ObjId) : WindowInstr → Bool
    | .read _ => true
    | .write _ _ => true
    | .ownerDrop _ => true
    | .escapeStore _ => true
    | .borrowWindow id body =>
        if id == target then
          isReadOnlyNonEscaping target body && isStrictlyConfined target body
        else
          isStrictlyConfined target body
    | .branch _ thenBr elseBr =>
        isStrictlyConfined target thenBr && isStrictlyConfined target elseBr

  def isStrictlyConfined (target : ObjId) : List WindowInstr → Bool
    | [] => true
    | i :: rest => isStrictlyConfinedInstr target i && isStrictlyConfined target rest
end

/- Baseline Perceus execution: every `borrowWindow id body` emits `s1_rc_dup id` on entry
   and `s1_rc_drop id` on exit. -/
mutual
  def execBaselineInstr (st : PerceusState) : WindowInstr → PerceusState
    | .read id => readObj st id
    | .write id v => writeObj st id v
    | .ownerDrop id => s1RcDrop st id
    | .escapeStore id => s1RcDup st id
    | .borrowWindow id body =>
        let st1 := s1RcDup st id
        let st2 := execBaseline st1 body
        s1RcDrop st2 id
    | .branch cond thenBr elseBr =>
        if cond then execBaseline st thenBr else execBaseline st elseBr

  def execBaseline (st : PerceusState) : List WindowInstr → PerceusState
    | [] => st
    | i :: rest => execBaseline (execBaselineInstr st i) rest
end

/- Beyond-Perceus borrow-window elided execution for `target`:
   every `borrowWindow target body` elides BOTH `s1_rc_dup target` and `s1_rc_drop target`
   (emitting 0 RC instructions for `target`'s borrow windows), while non-target windows
   continue to execute baseline Perceus RC ops. -/
mutual
  def execElidedInstr (target : ObjId) (st : PerceusState) : WindowInstr → PerceusState
    | .read id => readObj st id
    | .write id v => writeObj st id v
    | .ownerDrop id => s1RcDrop st id
    | .escapeStore id => s1RcDup st id
    | .borrowWindow id body =>
        if id == target then
          execElided target st body
        else
          let st1 := s1RcDup st id
          let st2 := execElided target st1 body
          s1RcDrop st2 id
    | .branch cond thenBr elseBr =>
        if cond then execElided target st thenBr else execElided target st elseBr

  def execElided (target : ObjId) (st : PerceusState) : List WindowInstr → PerceusState
    | [] => st
    | i :: rest => execElided target (execElidedInstr target st i) rest
end

/-- Helper: `execBaseline` distributes over list append. -/
theorem execBaseline_append (st : PerceusState) (p1 p2 : List WindowInstr) :
    execBaseline st (p1 ++ p2) = execBaseline (execBaseline st p1) p2 := by
  induction p1 generalizing st with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.cons_append, execBaseline]
      exact ih (execBaselineInstr st i)

/-- Helper: `execElided` distributes over list append. -/
theorem execElided_append (target : ObjId) (st : PerceusState) (p1 p2 : List WindowInstr) :
    execElided target st (p1 ++ p2) = execElided target (execElided target st p1) p2 := by
  induction p1 generalizing st with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.cons_append, execElided]
      exact ih (execElidedInstr target st i)

/-- Helper: `countBorrowWindowsList` distributes over list append. -/
theorem countBorrowWindowsList_append (target : ObjId) (p1 p2 : List WindowInstr) :
    countBorrowWindowsList target (p1 ++ p2) =
      countBorrowWindowsList target p1 + countBorrowWindowsList target p2 := by
  induction p1 with
  | nil => simp [countBorrowWindowsList]
  | cons i rest ih =>
      simp only [List.cons_append, countBorrowWindowsList, ih]
      omega

/-- Helper: `isReadOnlyNonEscaping` distributes over list append. -/
theorem isReadOnlyNonEscaping_append (target : ObjId) (p1 p2 : List WindowInstr) :
    isReadOnlyNonEscaping target (p1 ++ p2) =
      (isReadOnlyNonEscaping target p1 && isReadOnlyNonEscaping target p2) := by
  induction p1 with
  | nil => simp [isReadOnlyNonEscaping]
  | cons i rest ih =>
      simp only [List.cons_append, isReadOnlyNonEscaping, ih, Bool.and_assoc]

/-! ## Section 4: Simulation Relation & Core Soundness Theorems -/

/-- Exact simulation relation parameterized by active borrow nesting `depth` for `target`.
    - `target` is live in both states with identical payload `val` and `rc_base = rc_elided + depth`.
    - Every other object `k ≠ target` has an identical heap cell in both states.
    - Observable traces (`reads`), `liveObjects`, `uafFaults`, and `doubleFreeFaults` are identical.
    - `dupOps` and `dropOps` in elided execution are bounded by baseline. -/
structure SimRel (target : ObjId) (depth : Nat) (sB sE : PerceusState) : Prop where
  targetLive : ∃ cB cE,
    sB.heap target = some cB ∧
    sE.heap target = some cE ∧
    cB.val = cE.val ∧
    cB.rc = cE.rc + depth ∧
    cE.rc ≥ 1 ∧
    cB.live = true ∧
    cE.live = true ∧
    cB.freed = false ∧
    cE.freed = false
  otherEq    : ∀ k, k ≠ target → sB.heap k = sE.heap k
  liveEq     : sB.liveObjects = sE.liveObjects
  readsEq    : sB.reads = sE.reads
  uafEq      : sB.uafFaults = sE.uafFaults
  dfEq       : sB.doubleFreeFaults = sE.doubleFreeFaults
  dupLe      : sE.dupOps ≤ sB.dupOps
  dropLe     : sE.dropOps ≤ sB.dropOps

/-- Exact RC-op delta tracking: `sB.dupOps - sE.dupOps` and `sB.dropOps - sE.dropOps`
    grow by exactly the number of elided borrow windows. -/
structure SimRelExact (target : ObjId) (depth : Nat) (savedDups savedDrops : Nat)
    (sB sE : PerceusState) : Prop where
  sim        : SimRel target depth sB sE
  dupExact   : sB.dupOps = sE.dupOps + savedDups
  dropExact  : sB.dropOps = sE.dropOps + savedDrops

/-- Reflexivity of `SimRel` at `depth = 0` for any state where `target` is live. -/
theorem simRel_refl (target : ObjId) (st : PerceusState) (c : HeapCell)
    (hGet : st.heap target = some c) (hRc : c.rc ≥ 1) (hLive : c.live = true)
    (hFreed : c.freed = false) :
    SimRel target 0 st st := by
  refine ⟨⟨c, c, hGet, hGet, rfl, by omega, hRc, hLive, hLive, hFreed, hFreed⟩,
    fun _ _ => rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩

/-- Theorem 5: Entering a borrow window on `target` (`s1_rc_dup` in baseline, no-op in elided)
    advances `SimRelExact` from `depth` to `depth + 1` and increases `savedDups` by 1. -/
theorem simRel_borrow_enter (target : ObjId) (depth sd sr : Nat) (sB sE : PerceusState)
    (hSim : SimRelExact target depth sd sr sB sE) :
    SimRelExact target (depth + 1) (sd + 1) sr (s1RcDup sB target) sE := by
  rcases hSim with ⟨⟨⟨cB, cE, hGB, hGE, hVal, hRc, hRcE, hLB, hLE, hFB, hFE⟩,
    hOther, hLive, hReads, hUaf, hDf, hDupLe, hDropLe⟩, hDupEx, hDropEx⟩
  have hRcBPos : cB.rc > 0 := by omega
  have hCond : (cB.live && decide (cB.rc > 0)) = true := by simp [hLB, hRcBPos]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨{ cB with rc := cB.rc + 1, dups := cB.dups + 1 }, cE, ?_, hGE,
      hVal, by dsimp only; omega, hRcE, hLB, hLE, hFB, hFE⟩
    simp [s1RcDup, hGB, hCond, setCell]
  · intro k hne
    simp [s1RcDup, hGB, hCond, setCell, hne, hOther k hne]
  · simp [s1RcDup, hGB, hCond, hLive]
  · simp [s1RcDup, hGB, hCond, hReads]
  · simp [s1RcDup, hGB, hCond, hUaf]
  · simp [s1RcDup, hGB, hCond, hDf]
  · simp [s1RcDup, hGB, hCond]; omega
  · simp [s1RcDup, hGB, hCond]; omega
  · simp [s1RcDup, hGB, hCond]; omega
  · simp [s1RcDup, hGB, hCond]; omega

/-- Theorem 6: Exiting a borrow window on `target` (`s1_rc_drop` in baseline, no-op in elided)
    steps `SimRelExact` from `depth + 1` back to `depth` and increases `savedDrops` by 1,
    without freeing `target` because `cB.rc = cE.rc + (depth + 1) ≥ 2`. -/
theorem simRel_borrow_exit (target : ObjId) (depth sd sr : Nat) (sB sE : PerceusState)
    (hSim : SimRelExact target (depth + 1) sd sr sB sE) :
    SimRelExact target depth sd (sr + 1) (s1RcDrop sB target) sE := by
  rcases hSim with ⟨⟨⟨cB, cE, hGB, hGE, hVal, hRc, hRcE, hLB, hLE, hFB, hFE⟩,
    hOther, hLive, hReads, hUaf, hDf, hDupLe, hDropLe⟩, hDupEx, hDropEx⟩
  have hRcBPos : cB.rc > 0 := by omega
  have hCond : (cB.live && decide (cB.rc > 0)) = true := by simp [hLB, hRcBPos]
  have hStill : decide (cB.rc - 1 > 0) = true := by simp; omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨{ cB with rc := cB.rc - 1, live := true, drops := cB.drops + 1, freed := false }, cE,
      ?_, hGE, hVal, by dsimp only; omega, hRcE, rfl, hLE, rfl, hFE⟩
    simp [s1RcDrop, hGB, hCond, hStill, setCell]
  · intro k hne
    simp [s1RcDrop, hGB, hCond, hStill, setCell, hne, hOther k hne]
  · simp [s1RcDrop, hGB, hCond, hStill, hLive]
  · simp [s1RcDrop, hGB, hCond, hStill, hReads]
  · simp [s1RcDrop, hGB, hCond, hStill, hUaf]
  · simp [s1RcDrop, hGB, hCond, hStill, hDf]
  · simp [s1RcDrop, hGB, hCond, hStill]; omega
  · simp [s1RcDrop, hGB, hCond, hStill]; omega
  · simp [s1RcDrop, hGB, hCond, hStill]; omega
  · simp [s1RcDrop, hGB, hCond, hStill]; omega

/-- Theorem 7: `readObj` on any object `id` (whether `id = target` or `id ≠ target`)
    preserves `SimRelExact` and appends the exact same `ReadOutcome` in both states. -/
theorem simRel_read (target id : ObjId) (depth sd sr : Nat) (sB sE : PerceusState)
    (hSim : SimRelExact target depth sd sr sB sE) :
    SimRelExact target depth sd sr (readObj sB id) (readObj sE id) := by
  rcases hSim with ⟨⟨⟨cB, cE, hGB, hGE, hVal, hRc, hRcE, hLB, hLE, hFB, hFE⟩,
    hOther, hLive, hReads, hUaf, hDf, hDupLe, hDropLe⟩, hDupEx, hDropEx⟩
  by_cases hid : id = target
  · subst hid
    have hCondB : (cB.live && decide (cB.rc > 0)) = true := by simp [hLB]; omega
    have hCondE : (cE.live && decide (cE.rc > 0)) = true := by simp [hLE]; omega
    refine ⟨⟨⟨cB, cE, ?_, ?_, hVal, hRc, hRcE, hLB, hLE, hFB, hFE⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simp [readObj, hGB, hCondB]
    · simp [readObj, hGE, hCondE]
    · intro k hne; simp [readObj, hGB, hGE, hCondB, hCondE, hOther k hne]
    · simp [readObj, hGB, hGE, hCondB, hCondE, hLive]
    · simp [readObj, hGB, hGE, hCondB, hCondE, hVal, hReads]
    · simp [readObj, hGB, hGE, hCondB, hCondE, hUaf]
    · simp [readObj, hGB, hGE, hCondB, hCondE, hDf]
    · simp [readObj, hGB, hGE, hCondB, hCondE, hDupLe]
    · simp [readObj, hGB, hGE, hCondB, hCondE, hDropLe]
    · simp [readObj, hGB, hGE, hCondB, hCondE, hDupEx]
    · simp [readObj, hGB, hGE, hCondB, hCondE, hDropEx]
  · have hEqId : sB.heap id = sE.heap id := hOther id hid
    cases hCell : sE.heap id with
    | none =>
        have hCellB : sB.heap id = none := by rw [hEqId, hCell]
        refine ⟨⟨⟨cB, cE, ?_, ?_, hVal, hRc, hRcE, hLB, hLE, hFB, hFE⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · simp [readObj, hCellB, hGB]
        · simp [readObj, hCell, hGE]
        · intro k hne; simp [readObj, hCellB, hCell, hOther k hne]
        · simp [readObj, hCellB, hCell, hLive]
        · simp [readObj, hCellB, hCell, hReads]
        · simp [readObj, hCellB, hCell, hUaf]
        · simp [readObj, hCellB, hCell, hDf]
        · simp [readObj, hCellB, hCell, hDupLe]
        · simp [readObj, hCellB, hCell, hDropLe]
        · simp [readObj, hCellB, hCell, hDupEx]
        · simp [readObj, hCellB, hCell, hDropEx]
    | some co =>
        have hCellB : sB.heap id = some co := by rw [hEqId, hCell]
        by_cases hCond : (co.live && decide (co.rc > 0)) = true
        · refine ⟨⟨⟨cB, cE, ?_, ?_, hVal, hRc, hRcE, hLB, hLE, hFB, hFE⟩,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
          · simp [readObj, hCellB, hCond, hGB]
          · simp [readObj, hCell, hCond, hGE]
          · intro k hne; simp [readObj, hCellB, hCell, hCond, hOther k hne]
          · simp [readObj, hCellB, hCell, hCond, hLive]
          · simp [readObj, hCellB, hCell, hCond, hReads]
          · simp [readObj, hCellB, hCell, hCond, hUaf]
          · simp [readObj, hCellB, hCell, hCond, hDf]
          · simp [readObj, hCellB, hCell, hCond, hDupLe]
          · simp [readObj, hCellB, hCell, hCond, hDropLe]
          · simp [readObj, hCellB, hCell, hCond, hDupEx]
          · simp [readObj, hCellB, hCell, hCond, hDropEx]
        · have hCondF : (co.live && decide (co.rc > 0)) = false := by
            cases h : (co.live && decide (co.rc > 0)) <;> simp_all
          refine ⟨⟨⟨cB, cE, ?_, ?_, hVal, hRc, hRcE, hLB, hLE, hFB, hFE⟩,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
          · simp [readObj, hCellB, hCondF, hGB]
          · simp [readObj, hCell, hCondF, hGE]
          · intro k hne; simp [readObj, hCellB, hCell, hCondF, hOther k hne]
          · simp [readObj, hCellB, hCell, hCondF, hLive]
          · simp [readObj, hCellB, hCell, hCondF, hReads]
          · simp [readObj, hCellB, hCell, hCondF, hUaf]
          · simp [readObj, hCellB, hCell, hCondF, hDf]
          · simp [readObj, hCellB, hCell, hCondF, hDupLe]
          · simp [readObj, hCellB, hCell, hCondF, hDropLe]
          · simp [readObj, hCellB, hCell, hCondF, hDupEx]
          · simp [readObj, hCellB, hCell, hCondF, hDropEx]

/-- Theorem 8: `writeObj` on a distinct object `id ≠ target` preserves `SimRelExact`. -/
theorem simRel_write_other (target id : ObjId) (v : Val) (depth sd sr : Nat)
    (sB sE : PerceusState) (hne : id ≠ target)
    (hSim : SimRelExact target depth sd sr sB sE) :
    SimRelExact target depth sd sr (writeObj sB id v) (writeObj sE id v) := by
  rcases hSim with ⟨⟨⟨cB, cE, hGB, hGE, hVal, hRc, hRcE, hLB, hLE, hFB, hFE⟩,
    hOther, hLive, hReads, hUaf, hDf, hDupLe, hDropLe⟩, hDupEx, hDropEx⟩
  have hEqId : sB.heap id = sE.heap id := hOther id hne
  have hNeSym : target ≠ id := Ne.symm hne
  cases hCell : sE.heap id with
  | none =>
      have hCellB : sB.heap id = none := by rw [hEqId, hCell]
      refine ⟨⟨⟨cB, cE, ?_, ?_, hVal, hRc, hRcE, hLB, hLE, hFB, hFE⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · simp [writeObj, hCellB, hGB]
      · simp [writeObj, hCell, hGE]
      · intro k hk; simp [writeObj, hCellB, hCell, hOther k hk]
      · simp [writeObj, hCellB, hCell, hLive]
      · simp [writeObj, hCellB, hCell, hReads]
      · simp [writeObj, hCellB, hCell, hUaf]
      · simp [writeObj, hCellB, hCell, hDf]
      · simp [writeObj, hCellB, hCell, hDupLe]
      · simp [writeObj, hCellB, hCell, hDropLe]
      · simp [writeObj, hCellB, hCell, hDupEx]
      · simp [writeObj, hCellB, hCell, hDropEx]
  | some co =>
      have hCellB : sB.heap id = some co := by rw [hEqId, hCell]
      by_cases hCond : (co.live && decide (co.rc > 0)) = true
      · refine ⟨⟨⟨cB, cE, ?_, ?_, hVal, hRc, hRcE, hLB, hLE, hFB, hFE⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · simp [writeObj, hCellB, hCond, setCell, hNeSym, hGB]
        · simp [writeObj, hCell, hCond, setCell, hNeSym, hGE]
        · intro k hk
          simp only [writeObj, hCellB, hCell, hCond, ite_true, setCell]
          by_cases hkid : k = id
          · simp [hkid]
          · simp [hkid, hOther k hk]
        · simp [writeObj, hCellB, hCell, hCond, hLive]
        · simp [writeObj, hCellB, hCell, hCond, hReads]
        · simp [writeObj, hCellB, hCell, hCond, hUaf]
        · simp [writeObj, hCellB, hCell, hCond, hDf]
        · simp [writeObj, hCellB, hCell, hCond, hDupLe]
        · simp [writeObj, hCellB, hCell, hCond, hDropLe]
        · simp [writeObj, hCellB, hCell, hCond, hDupEx]
        · simp [writeObj, hCellB, hCell, hCond, hDropEx]
      · have hCondF : (co.live && decide (co.rc > 0)) = false := by
          cases h : (co.live && decide (co.rc > 0)) <;> simp_all
        refine ⟨⟨⟨cB, cE, ?_, ?_, hVal, hRc, hRcE, hLB, hLE, hFB, hFE⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · simp [writeObj, hCellB, hCondF, hGB]
        · simp [writeObj, hCell, hCondF, hGE]
        · intro k hk; simp [writeObj, hCellB, hCell, hCondF, hOther k hk]
        · simp [writeObj, hCellB, hCell, hCondF, hLive]
        · simp [writeObj, hCellB, hCell, hCondF, hReads]
        · simp [writeObj, hCellB, hCell, hCondF, hUaf]
        · simp [writeObj, hCellB, hCell, hCondF, hDf]
        · simp [writeObj, hCellB, hCell, hCondF, hDupLe]
        · simp [writeObj, hCellB, hCell, hCondF, hDropLe]
        · simp [writeObj, hCellB, hCell, hCondF, hDupEx]
        · simp [writeObj, hCellB, hCell, hCondF, hDropEx]

/-- Theorem 9: `s1RcDup` on a distinct object `id ≠ target` preserves `SimRelExact`. -/
theorem simRel_dup_other (target id : ObjId) (depth sd sr : Nat)
    (sB sE : PerceusState) (hne : id ≠ target)
    (hSim : SimRelExact target depth sd sr sB sE) :
    SimRelExact target depth sd sr (s1RcDup sB id) (s1RcDup sE id) := by
  rcases hSim with ⟨⟨⟨cB, cE, hGB, hGE, hVal, hRc, hRcE, hLB, hLE, hFB, hFE⟩,
    hOther, hLive, hReads, hUaf, hDf, hDupLe, hDropLe⟩, hDupEx, hDropEx⟩
  have hEqId : sB.heap id = sE.heap id := hOther id hne
  have hNeSym : target ≠ id := Ne.symm hne
  cases hCell : sE.heap id with
  | none =>
      have hCellB : sB.heap id = none := by rw [hEqId, hCell]
      refine ⟨⟨⟨cB, cE, ?_, ?_, hVal, hRc, hRcE, hLB, hLE, hFB, hFE⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · simp [s1RcDup, hCellB, hGB]
      · simp [s1RcDup, hCell, hGE]
      · intro k hk; simp [s1RcDup, hCellB, hCell, hOther k hk]
      · simp [s1RcDup, hCellB, hCell, hLive]
      · simp [s1RcDup, hCellB, hCell, hReads]
      · simp [s1RcDup, hCellB, hCell, hUaf]
      · simp [s1RcDup, hCellB, hCell, hDf]
      · simp [s1RcDup, hCellB, hCell, hDupLe]
      · simp [s1RcDup, hCellB, hCell, hDropLe]
      · simp [s1RcDup, hCellB, hCell, hDupEx]
      · simp [s1RcDup, hCellB, hCell, hDropEx]
  | some co =>
      have hCellB : sB.heap id = some co := by rw [hEqId, hCell]
      by_cases hCond : (co.live && decide (co.rc > 0)) = true
      · refine ⟨⟨⟨cB, cE, ?_, ?_, hVal, hRc, hRcE, hLB, hLE, hFB, hFE⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · simp [s1RcDup, hCellB, hCond, setCell, hNeSym, hGB]
        · simp [s1RcDup, hCell, hCond, setCell, hNeSym, hGE]
        · intro k hk
          simp only [s1RcDup, hCellB, hCell, hCond, ite_true, setCell]
          by_cases hkid : k = id
          · simp [hkid]
          · simp [hkid, hOther k hk]
        · simp [s1RcDup, hCellB, hCell, hCond, hLive]
        · simp [s1RcDup, hCellB, hCell, hCond, hReads]
        · simp [s1RcDup, hCellB, hCell, hCond, hUaf]
        · simp [s1RcDup, hCellB, hCell, hCond, hDf]
        · simp [s1RcDup, hCellB, hCell, hCond]; omega
        · simp [s1RcDup, hCellB, hCell, hCond]; omega
        · simp [s1RcDup, hCellB, hCell, hCond]; omega
        · simp [s1RcDup, hCellB, hCell, hCond]; omega
      · have hCondF : (co.live && decide (co.rc > 0)) = false := by
          cases h : (co.live && decide (co.rc > 0)) <;> simp_all
        refine ⟨⟨⟨cB, cE, ?_, ?_, hVal, hRc, hRcE, hLB, hLE, hFB, hFE⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · simp [s1RcDup, hCellB, hCondF, hGB]
        · simp [s1RcDup, hCell, hCondF, hGE]
        · intro k hk; simp [s1RcDup, hCellB, hCell, hCondF, hOther k hk]
        · simp [s1RcDup, hCellB, hCell, hCondF, hLive]
        · simp [s1RcDup, hCellB, hCell, hCondF, hReads]
        · simp [s1RcDup, hCellB, hCell, hCondF, hUaf]
        · simp [s1RcDup, hCellB, hCell, hCondF, hDf]
        · simp [s1RcDup, hCellB, hCell, hCondF, hDupLe]
        · simp [s1RcDup, hCellB, hCell, hCondF, hDropLe]
        · simp [s1RcDup, hCellB, hCell, hCondF, hDupEx]
        · simp [s1RcDup, hCellB, hCell, hCondF, hDropEx]

/-- Theorem 10: `s1RcDrop` on a distinct object `id ≠ target` preserves `SimRelExact`. -/
theorem simRel_drop_other (target id : ObjId) (depth sd sr : Nat)
    (sB sE : PerceusState) (hne : id ≠ target)
    (hSim : SimRelExact target depth sd sr sB sE) :
    SimRelExact target depth sd sr (s1RcDrop sB id) (s1RcDrop sE id) := by
  rcases hSim with ⟨⟨⟨cB, cE, hGB, hGE, hVal, hRc, hRcE, hLB, hLE, hFB, hFE⟩,
    hOther, hLive, hReads, hUaf, hDf, hDupLe, hDropLe⟩, hDupEx, hDropEx⟩
  have hEqId : sB.heap id = sE.heap id := hOther id hne
  have hNeSym : target ≠ id := Ne.symm hne
  cases hCell : sE.heap id with
  | none =>
      have hCellB : sB.heap id = none := by rw [hEqId, hCell]
      refine ⟨⟨⟨cB, cE, ?_, ?_, hVal, hRc, hRcE, hLB, hLE, hFB, hFE⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · simp [s1RcDrop, hCellB, hGB]
      · simp [s1RcDrop, hCell, hGE]
      · intro k hk; simp [s1RcDrop, hCellB, hCell, hOther k hk]
      · simp [s1RcDrop, hCellB, hCell, hLive]
      · simp [s1RcDrop, hCellB, hCell, hReads]
      · simp [s1RcDrop, hCellB, hCell, hUaf]
      · simp [s1RcDrop, hCellB, hCell, hDf]
      · simp [s1RcDrop, hCellB, hCell, hDupLe]
      · simp [s1RcDrop, hCellB, hCell, hDropLe]
      · simp [s1RcDrop, hCellB, hCell, hDupEx]
      · simp [s1RcDrop, hCellB, hCell, hDropEx]
  | some co =>
      have hCellB : sB.heap id = some co := by rw [hEqId, hCell]
      by_cases hCond : (co.live && decide (co.rc > 0)) = true
      · refine ⟨⟨⟨cB, cE, ?_, ?_, hVal, hRc, hRcE, hLB, hLE, hFB, hFE⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · simp [s1RcDrop, hCellB, hCond, setCell, hNeSym, hGB]
        · simp [s1RcDrop, hCell, hCond, setCell, hNeSym, hGE]
        · intro k hk
          simp only [s1RcDrop, hCellB, hCell, hCond, ite_true, setCell]
          by_cases hkid : k = id
          · simp [hkid]
          · simp [hkid, hOther k hk]
        · simp [s1RcDrop, hCellB, hCell, hCond, hLive]
        · simp [s1RcDrop, hCellB, hCell, hCond, hReads]
        · simp [s1RcDrop, hCellB, hCell, hCond, hUaf]
        · simp [s1RcDrop, hCellB, hCell, hCond, hDf]
        · simp [s1RcDrop, hCellB, hCell, hCond]; omega
        · simp [s1RcDrop, hCellB, hCell, hCond]; omega
        · simp [s1RcDrop, hCellB, hCell, hCond]; omega
        · simp [s1RcDrop, hCellB, hCell, hCond]; omega
      · have hCondF : (co.live && decide (co.rc > 0)) = false := by
          cases h : (co.live && decide (co.rc > 0)) <;> simp_all
        by_cases hFr : co.freed = true
        · refine ⟨⟨⟨cB, cE, ?_, ?_, hVal, hRc, hRcE, hLB, hLE, hFB, hFE⟩,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
          · simp [s1RcDrop, hCellB, hCondF, hFr, hGB]
          · simp [s1RcDrop, hCell, hCondF, hFr, hGE]
          · intro k hk; simp [s1RcDrop, hCellB, hCell, hCondF, hFr, hOther k hk]
          · simp [s1RcDrop, hCellB, hCell, hCondF, hFr, hLive]
          · simp [s1RcDrop, hCellB, hCell, hCondF, hFr, hReads]
          · simp [s1RcDrop, hCellB, hCell, hCondF, hFr, hUaf]
          · simp [s1RcDrop, hCellB, hCell, hCondF, hFr, hDf]
          · simp [s1RcDrop, hCellB, hCell, hCondF, hFr, hDupLe]
          · simp [s1RcDrop, hCellB, hCell, hCondF, hFr, hDropLe]
          · simp [s1RcDrop, hCellB, hCell, hCondF, hFr, hDupEx]
          · simp [s1RcDrop, hCellB, hCell, hCondF, hFr, hDropEx]
        · have hFrF : co.freed = false := by cases h : co.freed <;> simp_all
          refine ⟨⟨⟨cB, cE, ?_, ?_, hVal, hRc, hRcE, hLB, hLE, hFB, hFE⟩,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
          · simp [s1RcDrop, hCellB, hCondF, hFrF, hGB]
          · simp [s1RcDrop, hCell, hCondF, hFrF, hGE]
          · intro k hk; simp [s1RcDrop, hCellB, hCell, hCondF, hFrF, hOther k hk]
          · simp [s1RcDrop, hCellB, hCell, hCondF, hFrF, hLive]
          · simp [s1RcDrop, hCellB, hCell, hCondF, hFrF, hReads]
          · simp [s1RcDrop, hCellB, hCell, hCondF, hFrF, hUaf]
          · simp [s1RcDrop, hCellB, hCell, hCondF, hFrF, hDf]
          · simp [s1RcDrop, hCellB, hCell, hCondF, hFrF, hDupLe]
          · simp [s1RcDrop, hCellB, hCell, hCondF, hFrF, hDropLe]
          · simp [s1RcDrop, hCellB, hCell, hCondF, hFrF, hDupEx]
          · simp [s1RcDrop, hCellB, hCell, hCondF, hFrF, hDropEx]

/- Theorem 11 (Main Structural Bisimulation):
   For any instruction or instruction list that is read-only and non-escaping with respect to
   `target`, eliding ALL `s1_rc_dup` and `s1_rc_drop` instructions on `target`'s borrow windows
   (including arbitrarily nested borrow windows and CFG diamond branches) preserves `SimRelExact`,
   saving exactly `k = countBorrowWindows target prog` `s1_rc_dup`s and `k` `s1_rc_drop`s. -/
mutual
  theorem borrowWindow_elision_bisim_instr (target : ObjId) :
      ∀ (i : WindowInstr) (depth sd sr : Nat) (sB sE : PerceusState),
        isReadOnlyNonEscapingInstr target i = true →
        SimRelExact target depth sd sr sB sE →
        SimRelExact target depth
          (sd + countBorrowWindowsInstr target i)
          (sr + countBorrowWindowsInstr target i)
          (execBaselineInstr sB i) (execElidedInstr target sE i)
    | .read id, depth, sd, sr, sB, sE, _, hSim => by
        simp only [countBorrowWindowsInstr, Nat.add_zero, execBaselineInstr, execElidedInstr]
        exact simRel_read target id depth sd sr sB sE hSim
    | .write id v, depth, sd, sr, sB, sE, hRO, hSim => by
        have hne : id ≠ target := by
          simp [isReadOnlyNonEscapingInstr] at hRO
          exact hRO
        simp only [countBorrowWindowsInstr, Nat.add_zero, execBaselineInstr, execElidedInstr]
        exact simRel_write_other target id v depth sd sr sB sE hne hSim
    | .ownerDrop id, depth, sd, sr, sB, sE, hRO, hSim => by
        have hne : id ≠ target := by
          simp [isReadOnlyNonEscapingInstr] at hRO
          exact hRO
        simp only [countBorrowWindowsInstr, Nat.add_zero, execBaselineInstr, execElidedInstr]
        exact simRel_drop_other target id depth sd sr sB sE hne hSim
    | .escapeStore id, depth, sd, sr, sB, sE, hRO, hSim => by
        have hne : id ≠ target := by
          simp [isReadOnlyNonEscapingInstr] at hRO
          exact hRO
        simp only [countBorrowWindowsInstr, Nat.add_zero, execBaselineInstr, execElidedInstr]
        exact simRel_dup_other target id depth sd sr sB sE hne hSim
    | .borrowWindow id body, depth, sd, sr, sB, sE, hRO, hSim => by
        simp only [isReadOnlyNonEscapingInstr] at hRO
        by_cases hid : id = target
        · subst hid
          simp only [countBorrowWindowsInstr, beq_self_eq_true, ite_true,
            execBaselineInstr, execElidedInstr]
          have h1 := simRel_borrow_enter id depth sd sr sB sE hSim
          have h2 := borrowWindow_elision_bisim_list id body (depth + 1) (sd + 1) sr
            (s1RcDup sB id) sE hRO h1
          have h3 := simRel_borrow_exit id depth
            (sd + 1 + countBorrowWindowsList id body)
            (sr + countBorrowWindowsList id body)
            (execBaseline (s1RcDup sB id) body) (execElided id sE body) h2
          have hEq1 : sd + 1 + countBorrowWindowsList id body =
              sd + (1 + countBorrowWindowsList id body) := by omega
          have hEq2 : sr + countBorrowWindowsList id body + 1 =
              sr + (1 + countBorrowWindowsList id body) := by omega
          rw [hEq1, hEq2] at h3
          exact h3
        · have hBeqF : (id == target) = false := beq_false_of_ne hid
          simp only [countBorrowWindowsInstr, hBeqF, Bool.false_eq_true, ite_false, Nat.zero_add,
            execBaselineInstr, execElidedInstr]
          have h1 := simRel_dup_other target id depth sd sr sB sE hid hSim
          have h2 := borrowWindow_elision_bisim_list target body depth sd sr
            (s1RcDup sB id) (s1RcDup sE id) hRO h1
          exact simRel_drop_other target id depth
            (sd + countBorrowWindowsList target body)
            (sr + countBorrowWindowsList target body)
            (execBaseline (s1RcDup sB id) body)
            (execElided target (s1RcDup sE id) body) hid h2
    | .branch cond thenBr elseBr, depth, sd, sr, sB, sE, hRO, hSim => by
        simp only [isReadOnlyNonEscapingInstr, Bool.and_eq_true] at hRO
        rcases hRO with ⟨hThen, hElse⟩
        cases cond
        · simp only [countBorrowWindowsInstr, Bool.false_eq_true, ite_false,
            execBaselineInstr, execElidedInstr]
          exact borrowWindow_elision_bisim_list target elseBr depth sd sr sB sE hElse hSim
        · simp only [countBorrowWindowsInstr, ite_true,
            execBaselineInstr, execElidedInstr]
          exact borrowWindow_elision_bisim_list target thenBr depth sd sr sB sE hThen hSim

  theorem borrowWindow_elision_bisim_list (target : ObjId) :
      ∀ (prog : List WindowInstr) (depth sd sr : Nat) (sB sE : PerceusState),
        isReadOnlyNonEscaping target prog = true →
        SimRelExact target depth sd sr sB sE →
        SimRelExact target depth
          (sd + countBorrowWindowsList target prog)
          (sr + countBorrowWindowsList target prog)
          (execBaseline sB prog) (execElided target sE prog)
    | [], depth, sd, sr, sB, sE, _, hSim => by
        simp only [countBorrowWindowsList, Nat.add_zero, execBaseline, execElided]
        exact hSim
    | i :: rest, depth, sd, sr, sB, sE, hRO, hSim => by
        simp only [isReadOnlyNonEscaping, Bool.and_eq_true] at hRO
        rcases hRO with ⟨hI, hR⟩
        simp only [countBorrowWindowsList, execBaseline, execElided]
        have h1 := borrowWindow_elision_bisim_instr target i depth sd sr sB sE hI hSim
        have h2 := borrowWindow_elision_bisim_list target rest depth
          (sd + countBorrowWindowsInstr target i)
          (sr + countBorrowWindowsInstr target i)
          (execBaselineInstr sB i) (execElidedInstr target sE i) hR h1
        have hEq1 : sd + countBorrowWindowsInstr target i + countBorrowWindowsList target rest =
            sd + (countBorrowWindowsInstr target i + countBorrowWindowsList target rest) := by omega
        have hEq2 : sr + countBorrowWindowsInstr target i + countBorrowWindowsList target rest =
            sr + (countBorrowWindowsInstr target i + countBorrowWindowsList target rest) := by omega
        rw [hEq1, hEq2] at h2
        exact h2
end

/- Helper: A program containing only `read`, `borrowWindow target`, and `branch`
   emits ZERO `s1_rc_dup` and ZERO `s1_rc_drop` instructions under `execElided target`,
   and preserves `target`'s heap cell verbatim. -/
mutual
  def isPureTargetBorrowInstr (target : ObjId) : WindowInstr → Bool
    | .read _ => true
    | .write _ _ => false
    | .ownerDrop _ => false
    | .escapeStore _ => false
    | .borrowWindow id body => (id == target) && isPureTargetBorrow target body
    | .branch _ thenBr elseBr =>
        isPureTargetBorrow target thenBr && isPureTargetBorrow target elseBr

  def isPureTargetBorrow (target : ObjId) : List WindowInstr → Bool
    | [] => true
    | i :: rest => isPureTargetBorrowInstr target i && isPureTargetBorrow target rest
end

/- Theorem 12: Every pure target borrow program satisfies `isReadOnlyNonEscaping`. -/
mutual
  theorem pureTargetBorrow_implies_readOnly_instr (target : ObjId) :
      ∀ (i : WindowInstr),
        isPureTargetBorrowInstr target i = true →
        isReadOnlyNonEscapingInstr target i = true
    | .read _, _ => rfl
    | .write _ _, h => by cases h
    | .ownerDrop _, h => by cases h
    | .escapeStore _, h => by cases h
    | .borrowWindow id body, h => by
        simp only [isPureTargetBorrowInstr, Bool.and_eq_true] at h
        simp only [isReadOnlyNonEscapingInstr]
        exact pureTargetBorrow_implies_readOnly target body h.2
    | .branch _ t e, h => by
        simp only [isPureTargetBorrowInstr, Bool.and_eq_true] at h
        simp only [isReadOnlyNonEscapingInstr, Bool.and_eq_true]
        exact ⟨pureTargetBorrow_implies_readOnly target t h.1,
               pureTargetBorrow_implies_readOnly target e h.2⟩

  theorem pureTargetBorrow_implies_readOnly (target : ObjId) :
      ∀ (prog : List WindowInstr),
        isPureTargetBorrow target prog = true →
        isReadOnlyNonEscaping target prog = true
    | [], _ => rfl
    | i :: rest, h => by
        simp only [isPureTargetBorrow, Bool.and_eq_true] at h
        simp only [isReadOnlyNonEscaping, Bool.and_eq_true]
        exact ⟨pureTargetBorrow_implies_readOnly_instr target i h.1,
               pureTargetBorrow_implies_readOnly target rest h.2⟩
end

/- Theorem 13 (ZERO `s1_rc_dup` & ZERO `s1_rc_drop` for Static Borrow Windows):
   Executing any pure target borrow program under `execElided target` leaves `dupOps`, `dropOps`,
   `heap`, `liveObjects`, and `doubleFreeFaults` completely unchanged (0 dups, 0 drops emitted). -/
mutual
  theorem elided_pure_borrow_zero_rc_ops_instr (target : ObjId) :
      ∀ (i : WindowInstr) (st : PerceusState),
        isPureTargetBorrowInstr target i = true →
        (execElidedInstr target st i).dupOps = st.dupOps ∧
        (execElidedInstr target st i).dropOps = st.dropOps ∧
        (execElidedInstr target st i).heap = st.heap ∧
        (execElidedInstr target st i).liveObjects = st.liveObjects ∧
        (execElidedInstr target st i).doubleFreeFaults = st.doubleFreeFaults
    | .read id, st, _ => by
        simp only [execElidedInstr, readObj]
        cases h : st.heap id with
        | none => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        | some c =>
            by_cases hc : (c.live && decide (c.rc > 0)) = true <;>
            simp [hc]
    | .write _ _, _, h => by cases h
    | .ownerDrop _, _, h => by cases h
    | .escapeStore _, _, h => by cases h
    | .borrowWindow id body, st, h => by
        simp only [isPureTargetBorrowInstr, Bool.and_eq_true] at h
        simp only [execElidedInstr, h.1, ite_true]
        exact elided_pure_borrow_zero_rc_ops target body st h.2
    | .branch cond t e, st, h => by
        simp only [isPureTargetBorrowInstr, Bool.and_eq_true] at h
        cases cond
        · simp only [execElidedInstr, Bool.false_eq_true, ite_false]
          exact elided_pure_borrow_zero_rc_ops target e st h.2
        · simp only [execElidedInstr, ite_true]
          exact elided_pure_borrow_zero_rc_ops target t st h.1

  theorem elided_pure_borrow_zero_rc_ops (target : ObjId) :
      ∀ (prog : List WindowInstr) (st : PerceusState),
        isPureTargetBorrow target prog = true →
        (execElided target st prog).dupOps = st.dupOps ∧
        (execElided target st prog).dropOps = st.dropOps ∧
        (execElided target st prog).heap = st.heap ∧
        (execElided target st prog).liveObjects = st.liveObjects ∧
        (execElided target st prog).doubleFreeFaults = st.doubleFreeFaults
    | [], st, _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
    | i :: rest, st, h => by
        simp only [isPureTargetBorrow, Bool.and_eq_true] at h
        simp only [execElided]
        have h1 := elided_pure_borrow_zero_rc_ops_instr target i st h.1
        have h2 := elided_pure_borrow_zero_rc_ops target rest (execElidedInstr target st i) h.2
        exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
               h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.trans h1.2.2.2.2⟩
end

/-- Theorem 14 (Exact RC Savings & Identical Observables):
    Starting from a shared live state, eliding borrow windows on `target` produces identical
    `reads`, `liveObjects`, `uafFaults`, and `doubleFreeFaults`, while baseline performs
    `k` additional `s1_rc_dup` and `k` additional `s1_rc_drop` operations where
    `k = countBorrowWindowsList target prog`. -/
theorem borrowWindow_exact_rc_savings (target : ObjId) (st : PerceusState) (c : HeapCell)
    (prog : List WindowInstr)
    (hGet : st.heap target = some c) (hRc : c.rc ≥ 1) (hLive : c.live = true)
    (hFreed : c.freed = false) (hRO : isReadOnlyNonEscaping target prog = true) :
    let sB := execBaseline st prog
    let sE := execElided target st prog
    let k  := countBorrowWindowsList target prog
    sE.reads = sB.reads ∧
    sE.liveObjects = sB.liveObjects ∧
    sE.uafFaults = sB.uafFaults ∧
    sE.doubleFreeFaults = sB.doubleFreeFaults ∧
    sB.dupOps = sE.dupOps + k ∧
    sB.dropOps = sE.dropOps + k := by
  have hInit : SimRelExact target 0 0 0 st st :=
    ⟨simRel_refl target st c hGet hRc hLive hFreed, rfl, rfl⟩
  have hFinal := borrowWindow_elision_bisim_list target prog 0 0 0 st st hRO hInit
  simp only [Nat.zero_add] at hFinal
  exact ⟨hFinal.sim.readsEq.symm, hFinal.sim.liveEq.symm, hFinal.sim.uafEq.symm,
         hFinal.sim.dfEq.symm, hFinal.dupExact, hFinal.dropExact⟩

/-- Theorem 15 (Full Owner Lifecycle — Exact Perceus `liveObjects = 0` with 0 `s1_rc_dup`):
    Allocating `target` on `initState`, executing any pure target borrow program `prog`
    with arbitrarily nested/branching borrow windows, and then executing the single
    dominating `ownerDrop target` yields:
    - `liveObjects = 0` (exact Perceus zero-leak invariant),
    - `dupOps = 0` (zero `s1_rc_dup` across the entire lifecycle),
    - `dropOps = 1` (only the owner's single `s1_rc_drop`, zero borrow drops),
    - `doubleFreeFaults = 0`,
    - exact read equivalence with baseline Perceus. -/
theorem owner_lifecycle_exact_zero_live (target : ObjId) (v : Val) (prog : List WindowInstr)
    (hPure : isPureTargetBorrow target prog = true) :
    let st0 := allocObj initState target v
    let sB  := s1RcDrop (execBaseline st0 prog) target
    let sE  := s1RcDrop (execElided target st0 prog) target
    sE.liveObjects = 0 ∧
    sB.liveObjects = 0 ∧
    sE.dupOps = 0 ∧
    sE.dropOps = 1 ∧
    sE.doubleFreeFaults = 0 ∧
    sE.reads = sB.reads := by
  have hRO : isReadOnlyNonEscaping target prog = true :=
    pureTargetBorrow_implies_readOnly target prog hPure
  have hZero := elided_pure_borrow_zero_rc_ops target prog (allocObj initState target v) hPure
  have hAllocCell : (allocObj initState target v).heap target =
      some { val := v, rc := 1, live := true, dups := 0, drops := 0, freed := false } := by
    simp [allocObj, initState, emptyHeap, setCell]
  have hAllocLive : (allocObj initState target v).liveObjects = 1 := by
    simp [allocObj, initState, emptyHeap]
  have hAllocDups : (allocObj initState target v).dupOps = 0 := by
    simp [allocObj, initState, emptyHeap]
  have hAllocDrops : (allocObj initState target v).dropOps = 0 := by
    simp [allocObj, initState, emptyHeap]
  have hAllocDf : (allocObj initState target v).doubleFreeFaults = 0 := by
    simp [allocObj, initState, emptyHeap]
  have hInitSim : SimRelExact target 0 0 0 (allocObj initState target v) (allocObj initState target v) :=
    ⟨simRel_refl target (allocObj initState target v)
      { val := v, rc := 1, live := true, dups := 0, drops := 0, freed := false }
      hAllocCell (by dsimp only; omega) rfl rfl, rfl, rfl⟩
  have hAfterProg := borrowWindow_elision_bisim_list target prog 0 0 0
    (allocObj initState target v) (allocObj initState target v) hRO hInitSim
  rcases hAfterProg.sim.targetLive with ⟨cB, cE, hGB, hGE, _, hRcEq, _, hLB, _, _, _⟩
  have hHeapE : (execElided target (allocObj initState target v) prog).heap target =
      some { val := v, rc := 1, live := true, dups := 0, drops := 0, freed := false } := by
    rw [hZero.2.2.1, hAllocCell]
  have hCE : cE = { val := v, rc := 1, live := true, dups := 0, drops := 0, freed := false } := by
    rw [hHeapE] at hGE
    exact Option.some.inj hGE.symm
  have hRcB1 : cB.rc = 1 := by rw [hCE] at hRcEq; simp at hRcEq; exact hRcEq
  have hLiveE1 : (execElided target (allocObj initState target v) prog).liveObjects = 1 := by
    rw [hZero.2.2.2.1, hAllocLive]
  have hLiveB1 : (execBaseline (allocObj initState target v) prog).liveObjects = 1 := by
    rw [hAfterProg.sim.liveEq, hLiveE1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s1RcDrop, hHeapE, hLiveE1]
  · simp [s1RcDrop, hGB, hLB, hRcB1, hLiveB1]
  · simp [s1RcDrop, hHeapE, hZero.1, hAllocDups]
  · simp [s1RcDrop, hHeapE, hZero.2.1, hAllocDrops]
  · simp [s1RcDrop, hHeapE, hZero.2.2.2.2, hAllocDf]
  · simp [s1RcDrop, hHeapE, hGB, hLB, hRcB1, hAfterProg.sim.readsEq]

/-- Theorem 16 (Owner Uniqueness Preservation):
    After any pure borrow program on `target` finishes under elided execution, the owner's
    refcount is STILL uniquely `rc = 1` (never bumped), enabling immediate in-place reuse
    or zero-check deallocation upon exit. -/
theorem owner_rc_uniqueness_preserved (target : ObjId) (st : PerceusState) (c : HeapCell)
    (prog : List WindowInstr)
    (hGet : st.heap target = some c) (hUniq : c.rc = 1)
    (hPure : isPureTargetBorrow target prog = true) :
    ∃ c', (execElided target st prog).heap target = some c' ∧ c'.rc = 1 := by
  have hZero := elided_pure_borrow_zero_rc_ops target prog st hPure
  refine ⟨c, ?_, hUniq⟩
  rw [hZero.2.2.1, hGet]

/-- Theorem 17 (Sequential Borrow-Window Composition):
    Two sequential read-only, non-escaping borrow windows `w1` followed by `w2` compose
    soundly with additive RC savings `k1 + k2` and identical observables. -/
theorem sequential_borrow_windows_sound (target : ObjId) (st : PerceusState) (c : HeapCell)
    (w1 w2 : List WindowInstr)
    (hGet : st.heap target = some c) (hRc : c.rc ≥ 1) (hLive : c.live = true)
    (hFreed : c.freed = false)
    (hRO1 : isReadOnlyNonEscaping target w1 = true)
    (hRO2 : isReadOnlyNonEscaping target w2 = true) :
    let prog := w1 ++ w2
    let sB := execBaseline st prog
    let sE := execElided target st prog
    sE.reads = sB.reads ∧
    sE.liveObjects = sB.liveObjects ∧
    sB.dupOps = sE.dupOps + (countBorrowWindowsList target w1 + countBorrowWindowsList target w2) ∧
    sB.dropOps = sE.dropOps + (countBorrowWindowsList target w1 + countBorrowWindowsList target w2) := by
  have hRO : isReadOnlyNonEscaping target (w1 ++ w2) = true := by
    rw [isReadOnlyNonEscaping_append, hRO1, hRO2]; rfl
  have hSav := borrowWindow_exact_rc_savings target st c (w1 ++ w2) hGet hRc hLive hFreed hRO
  rw [countBorrowWindowsList_append] at hSav
  exact ⟨hSav.1, hSav.2.1, hSav.2.2.2.2.1, hSav.2.2.2.2.2⟩

/-- Helper: wrap a program in `n` nested `borrowWindow target` scopes. -/
def nestBorrowWindows (target : ObjId) (body : List WindowInstr) : Nat → List WindowInstr
  | 0 => body
  | n + 1 => [.borrowWindow target (nestBorrowWindows target body n)]

theorem nestBorrowWindows_readOnly (target : ObjId) (body : List WindowInstr) (n : Nat)
    (hRO : isReadOnlyNonEscaping target body = true) :
    isReadOnlyNonEscaping target (nestBorrowWindows target body n) = true := by
  induction n with
  | zero => exact hRO
  | succ n ih =>
      simp [nestBorrowWindows, isReadOnlyNonEscaping, isReadOnlyNonEscapingInstr, ih]

theorem nestBorrowWindows_count (target : ObjId) (body : List WindowInstr) (n : Nat) :
    countBorrowWindowsList target (nestBorrowWindows target body n) =
      n + countBorrowWindowsList target body := by
  induction n with
  | zero => simp [nestBorrowWindows]
  | succ n ih =>
      simp only [nestBorrowWindows, countBorrowWindowsList, countBorrowWindowsInstr,
        beq_self_eq_true, ite_true, Nat.add_zero, ih]
      omega

/-- Theorem 18 (Arbitrarily Nested Borrow Windows):
    Wrapping a read-only, non-escaping body in `n` nested `borrowWindow target` scopes
    emits 0 RC ops under elision while baseline emits `n` dups and `n` drops (plus inner windows). -/
theorem nested_borrow_windows_sound (target : ObjId) (st : PerceusState) (c : HeapCell)
    (body : List WindowInstr) (n : Nat)
    (hGet : st.heap target = some c) (hRc : c.rc ≥ 1) (hLive : c.live = true)
    (hFreed : c.freed = false) (hRO : isReadOnlyNonEscaping target body = true) :
    let prog := nestBorrowWindows target body n
    let sB := execBaseline st prog
    let sE := execElided target st prog
    sE.reads = sB.reads ∧
    sE.liveObjects = sB.liveObjects ∧
    sB.dupOps = sE.dupOps + (n + countBorrowWindowsList target body) ∧
    sB.dropOps = sE.dropOps + (n + countBorrowWindowsList target body) := by
  have hROn := nestBorrowWindows_readOnly target body n hRO
  have hSav := borrowWindow_exact_rc_savings target st c (nestBorrowWindows target body n)
    hGet hRc hLive hFreed hROn
  rw [nestBorrowWindows_count] at hSav
  exact ⟨hSav.1, hSav.2.1, hSav.2.2.2.2.1, hSav.2.2.2.2.2⟩

/-- Theorem 19 (Frame Independence on Distinct Heap Objects):
    Eliding borrow windows for `target` leaves every other heap object `other ≠ target`
    bit-for-bit identical between baseline and elided execution. -/
theorem frame_independence_other_objs (target other : ObjId) (st : PerceusState) (c : HeapCell)
    (prog : List WindowInstr) (hne : other ≠ target)
    (hGet : st.heap target = some c) (hRc : c.rc ≥ 1) (hLive : c.live = true)
    (hFreed : c.freed = false) (hRO : isReadOnlyNonEscaping target prog = true) :
    (execBaseline st prog).heap other = (execElided target st prog).heap other := by
  have hInit : SimRelExact target 0 0 0 st st :=
    ⟨simRel_refl target st c hGet hRc hLive hFreed, rfl, rfl⟩
  have hFinal := borrowWindow_elision_bisim_list target prog 0 0 0 st st hRO hInit
  exact hFinal.sim.otherEq other hne

/-! ## Section 5: Lexical / CFG Dominance-Interval Formalization -/

/-- A dominating owner's lexical/CFG lifetime interval `[domEntry, domExit]` where
    `domEntry` is allocation/acquisition and `domExit` is the unique post-dominating drop. -/
structure OwnerLifetime where
  domEntry : Nat
  domExit  : Nat
  valid    : domEntry < domExit
  deriving DecidableEq, Repr

/-- A static borrow window span `[bStart, bEnd]`. -/
structure BorrowSpan where
  bStart : Nat
  bEnd   : Nat
  valid  : bStart ≤ bEnd
  deriving DecidableEq, Repr

/-- Strict lexical/CFG confinement: the borrow window starts at or after owner entry
    and ends strictly before owner exit (`domEntry ≤ bStart ≤ bEnd < domExit`). -/
def StrictlyInside (w : BorrowSpan) (l : OwnerLifetime) : Prop :=
  l.domEntry ≤ w.bStart ∧ w.bEnd < l.domExit

/-- Containment between two borrow spans (`inner ⊆ outer`). -/
def SpanContained (inner outer : BorrowSpan) : Prop :=
  outer.bStart ≤ inner.bStart ∧ inner.bEnd ≤ outer.bEnd

/-- Theorem 20: Every program point `p` inside a strictly confined borrow window lies
    strictly within the dominating owner's live range `[domEntry, domExit)`. -/
theorem strict_interval_containment_implies_owner_live (w : BorrowSpan) (l : OwnerLifetime) (p : Nat)
    (hIn : StrictlyInside w l) (hp : w.bStart ≤ p ∧ p ≤ w.bEnd) :
    l.domEntry ≤ p ∧ p < l.domExit := by
  rcases hIn with ⟨h1, h2⟩
  exact ⟨Nat.le_trans h1 hp.1, Nat.lt_of_le_of_lt hp.2 h2⟩

/-- Theorem 21: Nested borrow-window confinement is transitive (`inner ⊆ outer ⊆ owner → inner ⊆ owner`). -/
theorem nested_span_transitivity (inner outer : BorrowSpan) (l : OwnerLifetime)
    (hSub : SpanContained inner outer) (hOut : StrictlyInside outer l) :
    StrictlyInside inner l := by
  rcases hSub with ⟨h1, h2⟩
  rcases hOut with ⟨h3, h4⟩
  exact ⟨Nat.le_trans h3 h1, Nat.lt_of_le_of_lt h2 h4⟩

/-- CFG execution trace event for a single dominating owner `id`. -/
inductive CfgEvent where
  | evAlloc (pos : Nat) (v : Val)
  | evBorrowRead (pos : Nat)
  | evBorrowEnter (pos : Nat)
  | evBorrowExit (pos : Nat)
  | evOwnerDrop (pos : Nat)
  deriving DecidableEq, Repr

/-- Extract program position of a CFG event. -/
def CfgEvent.pos : CfgEvent → Nat
  | .evAlloc p _ => p
  | .evBorrowRead p => p
  | .evBorrowEnter p => p
  | .evBorrowExit p => p
  | .evOwnerDrop p => p

/-- Execute a single CFG event under elided borrow semantics (borrow enter/exit are no-ops). -/
def stepCfgElided (id : ObjId) (st : PerceusState) : CfgEvent → PerceusState
  | .evAlloc _ v => allocObj st id v
  | .evBorrowRead _ => readObj st id
  | .evBorrowEnter _ => st
  | .evBorrowExit _ => st
  | .evOwnerDrop _ => s1RcDrop st id

/-- Execute a CFG trace under elided borrow semantics. -/
def execCfgElided (id : ObjId) (st : PerceusState) : List CfgEvent → PerceusState
  | [] => st
  | ev :: rest => execCfgElided id (stepCfgElided id st ev) rest

/-- Predicate: every event in `evs` is a borrow-window event strictly inside `l` (never `evAlloc` or `evOwnerDrop`). -/
def AllConfinedBorrowEvents (l : OwnerLifetime) (evs : List CfgEvent) : Prop :=
  ∀ ev, ev ∈ evs →
    l.domEntry ≤ ev.pos ∧ ev.pos < l.domExit ∧
    (∀ p v, ev ≠ .evAlloc p v) ∧
    (∀ p, ev ≠ .evOwnerDrop p)

/-- Theorem 22: Executing any sequence of strictly confined borrow events along a dominated CFG
    path preserves the owner's live cell (`rc = 1`, `live = true`), emits 0 `s1_rc_dup` and
    0 `s1_rc_drop`, and records 0 UAF faults. -/
theorem cfg_dominated_path_owner_live (id : ObjId) (l : OwnerLifetime)
    (evs : List CfgEvent) (st : PerceusState) (c : HeapCell)
    (hConf : AllConfinedBorrowEvents l evs)
    (hGet : st.heap id = some c) (hRc : c.rc = 1) (hLive : c.live = true) :
    let st' := execCfgElided id st evs
    st'.heap id = some c ∧
    st'.liveObjects = st.liveObjects ∧
    st'.dupOps = st.dupOps ∧
    st'.dropOps = st.dropOps ∧
    st'.uafFaults = st.uafFaults ∧
    st'.doubleFreeFaults = st.doubleFreeFaults := by
  induction evs generalizing st with
  | nil =>
      exact ⟨hGet, rfl, rfl, rfl, rfl, rfl⟩
  | cons ev rest ih =>
      have hEv := hConf ev (by simp)
      have hRest : AllConfinedBorrowEvents l rest := fun e he => hConf e (by simp [he])
      cases ev with
      | evAlloc p v =>
          exact absurd rfl (hEv.2.2.1 p v)
      | evOwnerDrop p =>
          exact absurd rfl (hEv.2.2.2 p)
      | evBorrowEnter p =>
          exact ih st hRest hGet
      | evBorrowExit p =>
          exact ih st hRest hGet
      | evBorrowRead p =>
          have hCond : (c.live && decide (c.rc > 0)) = true := by simp [hLive, hRc]
          have hStep : stepCfgElided id st (.evBorrowRead p) =
              { st with reads := st.reads ++ [.ok c.val] } := by
            simp [stepCfgElided, readObj, hGet, hCond]
          simp only [execCfgElided, hStep]
          exact ih { st with reads := st.reads ++ [.ok c.val] } hRest hGet

/-- Theorem 23 (End-to-End Dominated CFG Trace Exact Zero-Live):
    A full dominated CFG trace `[evAlloc] ++ body ++ [evOwnerDrop]` where `body` contains
    only confined borrow events terminates with `liveObjects = 0`, `dupOps = 0`, `dropOps = 1`,
    `uafFaults = 0`, and `doubleFreeFaults = 0`. -/
theorem cfg_trace_elision_exact_zero_live (id : ObjId) (l : OwnerLifetime) (v : Val)
    (body : List CfgEvent) (hConf : AllConfinedBorrowEvents l body) :
    let trace := [.evAlloc l.domEntry v] ++ body ++ [.evOwnerDrop l.domExit]
    let stEnd := execCfgElided id initState trace
    stEnd.liveObjects = 0 ∧
    stEnd.dupOps = 0 ∧
    stEnd.dropOps = 1 ∧
    stEnd.uafFaults = 0 ∧
    stEnd.doubleFreeFaults = 0 := by
  have hAppend : ∀ (s : PerceusState) (a b : List CfgEvent),
      execCfgElided id s (a ++ b) = execCfgElided id (execCfgElided id s a) b := by
    intro s a b
    induction a generalizing s with
    | nil => rfl
    | cons x xs ih => simp only [List.cons_append, execCfgElided]; exact ih _
  simp only [List.append_assoc, hAppend, execCfgElided, stepCfgElided]
  have hGet0 : (allocObj initState id v).heap id =
      some { val := v, rc := 1, live := true, dups := 0, drops := 0, freed := false } := by
    simp [allocObj, initState, emptyHeap, setCell]
  rcases cfg_dominated_path_owner_live id l body (allocObj initState id v)
    { val := v, rc := 1, live := true, dups := 0, drops := 0, freed := false }
    hConf hGet0 rfl rfl with ⟨hH, hL, hDu, hDr, hU, hD⟩
  have hLive0 : (allocObj initState id v).liveObjects = 1 := by simp [allocObj, initState, emptyHeap]
  have hDup0 : (allocObj initState id v).dupOps = 0 := by simp [allocObj, initState, emptyHeap]
  have hDrop0 : (allocObj initState id v).dropOps = 0 := by simp [allocObj, initState, emptyHeap]
  have hUaf0 : (allocObj initState id v).uafFaults = 0 := by simp [allocObj, initState, emptyHeap]
  have hDf0 : (allocObj initState id v).doubleFreeFaults = 0 := by simp [allocObj, initState, emptyHeap]
  simp [s1RcDrop, hH, hL, hLive0, hDu, hDup0, hDr, hDrop0, hU, hUaf0, hD, hDf0]

/-! ## Section 6: Negative-Control Counterexample & Impossibility Theorems -/

/-- Theorem 24 (Negative Control 1 — Borrow Outlives Owner → UAF):
    If a borrow read occurs AFTER `ownerDrop` (violating `bEnd < domExit`), eliding the
    borrow's `s1_rc_dup` causes a Use-After-Free (`uafFaults = 1`, reads `[.uaf]`),
    whereas baseline Perceus keeps the object alive (`rc = 1`, reads `[.ok 42]`, `uafFaults = 0`). -/
theorem neg_borrow_outlives_owner_causes_uaf :
    let st0 := allocObj initState 0 42
    -- Baseline: dup at borrow start, owner drops, borrow reads, borrow drops
    let sB := s1RcDrop (readObj (s1RcDrop (s1RcDup st0 0) 0) 0) 0
    -- Elided (buggy when borrow outlives owner): no dup/drop for borrow, owner drops, then borrow reads
    let sE := readObj (s1RcDrop st0 0) 0
    sB.reads = [.ok 42] ∧ sB.uafFaults = 0 ∧ sB.liveObjects = 0 ∧
    sE.reads = [.uaf] ∧ sE.uafFaults = 1 ∧ sE.reads ≠ sB.reads := by
  decide

/-- Theorem 25 (Negative Control 2 — Owner Drop Inside Borrow Window → UAF):
    If `ownerDrop 0` executes inside `borrowWindow 0`, eliding `s1_rc_dup` frees object `0`
    before the subsequent borrow read, causing UAF (`uafFaults = 1`, `[.uaf]`) while baseline
    succeeds with `[.ok 77]` and `uafFaults = 0`. -/
theorem neg_owner_drop_inside_window_causes_uaf :
    let st0 := allocObj initState 0 77
    let badProg : List WindowInstr := [.borrowWindow 0 [.ownerDrop 0, .read 0]]
    let sB := execBaseline st0 badProg
    let sE := execElided 0 st0 badProg
    sB.reads = [.ok 77] ∧ sB.uafFaults = 0 ∧
    sE.reads = [.uaf] ∧ sE.uafFaults = 1 ∧
    isReadOnlyNonEscaping 0 [.ownerDrop 0, .read 0] = false := by
  decide

/-- Theorem 26 (Negative Control 3 — Aliasing Write Inside Borrow Window Breaks Read Stability):
    A mutating write to `0` inside a read-only borrow window changes the observed value from
    `10` to `99`, violating zero-aliasing immutability, and is rejected by `isReadOnlyNonEscaping`. -/
theorem neg_aliasing_write_breaks_read_stability :
    let st0 := allocObj initState 0 10
    let mutProg : List WindowInstr := [.borrowWindow 0 [.read 0, .write 0 99, .read 0]]
    let sE := execElided 0 st0 mutProg
    sE.reads = [.ok 10, .ok 99] ∧
    sE.reads ≠ [.ok 10, .ok 10] ∧
    isReadOnlyNonEscaping 0 [.read 0, .write 0 99, .read 0] = false := by
  decide

/-- Theorem 27 (Negative Control 4 — Escaping Borrow Without `s1_rc_dup` → UAF):
    If a borrow escapes into a persistent reference read after `ownerDrop`, eliding `s1_rc_dup`
    causes UAF on the escaped read (`[.uaf]`, `uafFaults = 1`), while baseline `escapeStore`
    keeps the object alive (`[.ok 55]`, `uafFaults = 0`) and `isReadOnlyNonEscaping` rejects it. -/
theorem neg_escaping_borrow_without_dup_causes_uaf :
    let st0 := allocObj initState 0 55
    let sB := readObj (s1RcDrop (execBaseline st0 [.borrowWindow 0 [.escapeStore 0]]) 0) 0
    let sE := readObj (s1RcDrop (execElided 0 st0 [.borrowWindow 0 []]) 0) 0
    sB.reads = [.ok 55] ∧ sB.uafFaults = 0 ∧
    sE.reads = [.uaf] ∧ sE.uafFaults = 1 ∧
    isReadOnlyNonEscaping 0 [.escapeStore 0] = false := by
  decide

/-- Theorem 28 (Negative Control 5 — Asymmetric Drop-Only Elision Leaks Memory):
    Eliding `s1_rc_drop` at borrow exit WITHOUT eliding `s1_rc_dup` at borrow entry leaves
    `rc = 1` and `liveObjects = 1 ≠ 0` after the owner drops — violating exact Perceus `liveObjects = 0`. -/
theorem neg_asymmetric_drop_elide_only_leaks :
    let st0 := allocObj initState 0 123
    -- Emit dup on borrow entry, read, elide borrow drop, then owner drops
    let sLeak := s1RcDrop (readObj (s1RcDup st0 0) 0) 0
    sLeak.liveObjects = 1 ∧ sLeak.liveObjects ≠ 0 ∧ sLeak.dupOps = 1 ∧ sLeak.dropOps = 1 := by
  decide

/-- Theorem 29 (Negative Control 6 — Asymmetric Dup-Only Elision Causes UAF & Double-Free):
    Eliding `s1_rc_dup` at borrow entry WITHOUT eliding `s1_rc_drop` at borrow exit causes the
    borrow's drop to prematurely free the owner's object, triggering UAF on the owner's read
    and a double-free fault (`doubleFreeFaults = 1`) at `ownerDrop`. -/
theorem neg_asymmetric_dup_elide_only_double_free :
    let st0 := allocObj initState 0 321
    -- Elide borrow dup, read, emit borrow drop (premature free!), owner reads (UAF!), owner drops (double-free!)
    let sDF := s1RcDrop (readObj (s1RcDrop (readObj st0 0) 0) 0) 0
    sDF.reads = [.ok 321, .uaf] ∧ sDF.uafFaults = 1 ∧ sDF.doubleFreeFaults = 1 := by
  decide

/-- Theorem 30 (Negative Control 7 — Undominated CFG Path Causes UAF):
    On a CFG branch where the `false` arm drops the owner before the join point while the `true`
    arm keeps it live, entering an elided borrow window after the join causes UAF on the
    undominated `false` path. -/
theorem neg_cfg_undominated_path_causes_uaf :
    let st0 := allocObj initState 0 88
    let undomProg (c : Bool) : List WindowInstr :=
      [.branch c [.read 0] [.ownerDrop 0], .borrowWindow 0 [.read 0]]
    let sTrue  := execElided 0 st0 (undomProg true)
    let sFalse := execElided 0 st0 (undomProg false)
    sTrue.reads = [.ok 88, .ok 88] ∧ sTrue.uafFaults = 0 ∧
    sFalse.reads = [.uaf] ∧ sFalse.uafFaults = 1 := by
  decide

/-- Theorem 31 (Static Gate Fail-Closed Impossibility):
    The decidable static checker `isStrictlyConfined` rejects all three hazardous borrow-window
    patterns (owner drop inside window, aliasing write inside window, escaping store inside window). -/
theorem static_checker_rejects_all_invalid_patterns :
    isStrictlyConfined 0 [.borrowWindow 0 [.ownerDrop 0, .read 0]] = false ∧
    isStrictlyConfined 0 [.borrowWindow 0 [.read 0, .write 0 99]] = false ∧
    isStrictlyConfined 0 [.borrowWindow 0 [.escapeStore 0]] = false := by
  decide

/-! ## Section 7: Multi-Owner & Concrete Executable Witnesses -/

/-- Theorem 32 (Multi-Owner Disjoint Borrow Windows — Exact `liveObjects = 0`):
    Two distinct owners `0` and `1` with interleaved nested borrow windows elide all borrow
    `s1_rc_dup`/`s1_rc_drop` ops and terminate at `liveObjects = 0`, `uafFaults = 0`,
    `doubleFreeFaults = 0`, with identical read traces to baseline Perceus. -/
theorem witness_multi_owner_disjoint_windows_sound :
    let st0 := allocObj (allocObj initState 0 11) 1 22
    let prog : List WindowInstr :=
      [ .borrowWindow 0 [.read 0, .borrowWindow 1 [.read 1, .read 0]],
        .branch true [.borrowWindow 0 [.read 0]] [.borrowWindow 1 [.read 1]],
        .ownerDrop 0,
        .ownerDrop 1 ]
    let sB := execBaseline st0 prog
    -- Elide borrows on owner 0 first, then verify owner 1's windows are untouched and liveObjects = 0
    let sE0 := execElided 0 st0 prog
    sE0.reads = sB.reads ∧
    sE0.reads = [.ok 11, .ok 22, .ok 11, .ok 11] ∧
    sE0.liveObjects = 0 ∧
    sB.liveObjects = 0 ∧
    sE0.uafFaults = 0 ∧
    sE0.doubleFreeFaults = 0 ∧
    sB.dupOps = sE0.dupOps + 2 ∧
    sB.dropOps = sE0.dropOps + 2 := by
  decide

/-- Theorem 33 (Concrete Deeply-Nested + Branching Single-Owner Lifecycle Witness):
    A single owner with 3 nested/sequential borrow windows across a CFG branch achieves
    `dupOps = 0`, `dropOps = 1`, `liveObjects = 0`, `uafFaults = 0`, `doubleFreeFaults = 0`,
    saving 3 `s1_rc_dup` and 3 `s1_rc_drop` instructions vs baseline Perceus. -/
theorem witness_nested_branch_lifecycle_zero_dup_drop :
    let st0 := allocObj initState 0 9001
    let body : List WindowInstr :=
      [ .borrowWindow 0 [.read 0, .borrowWindow 0 [.read 0]],
        .branch false [.read 0] [.borrowWindow 0 [.read 0]] ]
    let sB := s1RcDrop (execBaseline st0 body) 0
    let sE := s1RcDrop (execElided 0 st0 body) 0
    sE.reads = [.ok 9001, .ok 9001, .ok 9001] ∧
    sE.reads = sB.reads ∧
    sE.liveObjects = 0 ∧
    sB.liveObjects = 0 ∧
    sE.dupOps = 0 ∧
    sE.dropOps = 1 ∧
    sB.dupOps = 3 ∧
    sB.dropOps = 4 ∧
    sE.uafFaults = 0 ∧
    sE.doubleFreeFaults = 0 := by
  decide

end ZedVerify.BeyondPerceusBorrowWindowDropElideSound
