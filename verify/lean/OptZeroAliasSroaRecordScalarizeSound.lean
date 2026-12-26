/-
  Wave 75 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/OptZeroAliasSroaRecordScalarizeSound.lean

  Zero-Alias SROA Record & Loop-PHI Scalarization Soundness in Zed's Pure Immutable IR:
  Proves that splitting a non-escaping, zero-alias N-field scalar record allocation,
  its field projections, diamond join PHIs, and loop-carried record PHIs into N
  independent scalar SSA virtual registers preserves exact field values and scalar
  register state across arbitrary field arity N and arbitrary loop trip counts, while
  eliminating 100% of heap allocations and Perceus reference-counting operations
  (allocs = 0, dups = 0, drops = 0, frees = 0).

  Contents:
    Section 1 — Pure Immutable N-Field Scalar Records, Perceus RC Heap & Telemetry
    Section 2 — Core Heap & RC Operational Algebra
    Section 3 — Pure Immutable SSA Record & Loop-PHI IR (Boxed vs. Scalarized Semantics)
    Section 4 — Fail-Closed Static Eligibility Gate & Compiler Dispatch
    Section 5 — Universal Soundness Theorems (Arbitrary Arity N & Trip Count k)
    Section 6 — Multi-Block Diamond Record-PHI Scalarization Soundness
    Section 7 — Negative-Control Counterexample Theorems (Necessity of Every Guard)
    Section 8 — Kernel-Checked Executable Positive Witnesses (decide)

  Pure Lean 4.36 core (`Init` only — zero external imports).
  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/OptZeroAliasSroaRecordScalarizeSound.lean
-/

namespace ZedVerify.OptZeroAliasSroaRecordScalarizeSound

/-! ## Section 1: Pure Immutable N-Field Scalar Records, Perceus RC Heap & Telemetry -/

/-- Heap object address (0-based index into `Heap.cells`). -/
abbrev Addr := Nat

/-- Scalar SSA virtual register identifier. -/
abbrev Reg := Nat

/-- Zero-based field index inside an N-field immutable scalar record. -/
abbrev FieldIdx := Nat

/-- Unboxed scalar values permitted as fields of a scalarizable record in Zed IR. -/
inductive ScalarVal where
  | i64   (v : Int)
  | u64   (v : UInt64)
  | boolV (b : Bool)
  deriving DecidableEq, Repr

/-- Default scalar zero value for uninitialized scalar registers. -/
def ScalarVal.zero : ScalarVal := .i64 0

/-- Extract integer payload (0 for non-i64). -/
def ScalarVal.asInt : ScalarVal → Int
  | .i64 v   => v
  | .u64 v   => Int.ofNat v.toNat
  | .boolV b => if b then 1 else 0

/-- Extract boolean truthiness. -/
def ScalarVal.asBool : ScalarVal → Bool
  | .i64 v   => v != 0
  | .u64 v   => v != 0
  | .boolV b => b

/-- A heap-allocated immutable N-field scalar record cell with Perceus reference count.
    `rc = 0` denotes a freed slot; `rc ≥ 1` denotes a live immutable record. -/
structure RecordCell where
  rc     : Nat
  fields : List ScalarVal
  deriving DecidableEq, Repr

/-- Cumulative heap allocation and Perceus RC telemetry counters. -/
structure HeapStats where
  allocs : Nat := 0
  dups   : Nat := 0
  drops  : Nat := 0
  frees  : Nat := 0
  deriving DecidableEq, Repr

/-- Total heap allocation + RC operations executed. -/
def HeapStats.totalOps (s : HeapStats) : Nat :=
  s.allocs + s.dups + s.drops + s.frees

/-- Zero-cost telemetry record. -/
def HeapStats.zero : HeapStats :=
  { allocs := 0, dups := 0, drops := 0, frees := 0 }

theorem HeapStats.totalOps_zero : HeapStats.zero.totalOps = 0 := rfl

/-- Concrete finite Perceus heap for pure immutable scalar records.
    `escapedRoots` tracks record addresses stored into external/escaping roots.
    `fault = true` models a memory-safety trap (use-after-free, double-free, or OOB load). -/
structure Heap where
  cells        : List RecordCell := []
  escapedRoots : List Addr := []
  stats        : HeapStats := {}
  fault        : Bool := false
  deriving DecidableEq, Repr

/-- Initial empty heap. -/
def Heap.empty : Heap := {}

/-- Look up a record cell by address. -/
def Heap.getCell (h : Heap) (a : Addr) : Option RecordCell :=
  h.cells[a]?

/-- Check whether address `a` refers to a live record (`rc > 0`). -/
def Heap.isLive (h : Heap) (a : Addr) : Bool :=
  match h.getCell a with
  | some c => c.rc > 0
  | none   => false

/-- Read the reference count of address `a` (0 if absent or freed). -/
def Heap.rcOf (h : Heap) (a : Addr) : Nat :=
  match h.getCell a with
  | some c => c.rc
  | none   => 0

/-- Count how many cells on the heap are currently live (`rc > 0`). -/
def Heap.liveCount (h : Heap) : Nat :=
  (h.cells.filter (fun c => c.rc > 0)).length

/-- Predicate asserting every cell in the heap has been deallocated (`rc = 0`). -/
def Heap.allDead (h : Heap) : Prop :=
  ∀ c ∈ h.cells, c.rc = 0

/-- Allocate a fresh immutable N-field scalar record with `rc = 1`.
    Returns `(newHeap, freshAddr)`. -/
def Heap.allocRecord (h : Heap) (fs : List ScalarVal) : Heap × Addr :=
  if h.fault then
    (h, 0)
  else
    let a := h.cells.length
    let cell : RecordCell := { rc := 1, fields := fs }
    ({ h with
        cells := h.cells ++ [cell]
        stats := { h.stats with allocs := h.stats.allocs + 1 } }, a)

/-- Project field `idx` from live record `a`.
    Faults if `a` is dead/missing or `idx ≥ fields.length`. -/
def Heap.projectField (h : Heap) (a : Addr) (idx : FieldIdx) : Heap × ScalarVal :=
  if h.fault then
    (h, .zero)
  else
    match h.getCell a with
    | some c =>
      if c.rc > 0 then
        match c.fields[idx]? with
        | some v => (h, v)
        | none   => ({ h with fault := true }, .zero)
      else
        ({ h with fault := true }, .zero)
    | none =>
      ({ h with fault := true }, .zero)

/-- Perceus `rc_dup(a)`: increments `rc` of a live record and bumps `stats.dups`.
    Faults (use-after-free) if `a` is dead or missing. -/
def Heap.rcDup (h : Heap) (a : Addr) : Heap :=
  if h.fault then h
  else
    match h.getCell a with
    | some c =>
      if c.rc > 0 then
        { h with
          cells := h.cells.set a { c with rc := c.rc + 1 }
          stats := { h.stats with dups := h.stats.dups + 1 } }
      else
        { h with fault := true }
    | none =>
      { h with fault := true }

/-- Perceus `rc_drop(a)`: decrements `rc` of a live record, bumps `stats.drops`,
    and bumps `stats.frees` when `rc` transitions `1 → 0`.
    Faults (double-free) if `a` is already dead or missing. -/
def Heap.rcDrop (h : Heap) (a : Addr) : Heap :=
  if h.fault then h
  else
    match h.getCell a with
    | some c =>
      if c.rc > 0 then
        let newRc := c.rc - 1
        let freed := if newRc == 0 then 1 else 0
        { h with
          cells := h.cells.set a { c with rc := newRc }
          stats := { h.stats with
            drops := h.stats.drops + 1
            frees := h.stats.frees + freed } }
      else
        { h with fault := true }
    | none =>
      { h with fault := true }

/-- Escape a record pointer into an external root (`escapedRoots`).
    Increments `rc` to represent external ownership retention. -/
def Heap.escapeStore (h : Heap) (a : Addr) : Heap :=
  if h.fault then h
  else
    match h.getCell a with
    | some c =>
      if c.rc > 0 then
        { h with
          cells := h.cells.set a { c with rc := c.rc + 1 }
          escapedRoots := a :: h.escapedRoots
          stats := { h.stats with dups := h.stats.dups + 1 } }
      else
        { h with fault := true }
    | none =>
      { h with fault := true }

/-! ## Section 2: Core Heap & RC Operational Algebra -/

theorem List.getElem?_append_self_length {α : Type} (xs : List α) (x : α) :
    (xs ++ [x])[xs.length]? = some x := by
  simp

theorem List.getElem?_set_eq {α : Type} (xs : List α) (i : Nat) (x : α) (hi : i < xs.length) :
    (xs.set i x)[i]? = some x := by
  simp [hi]

theorem List.getElem?_set_ne {α : Type} (xs : List α) (i j : Nat) (x : α) (hne : i ≠ j) :
    (xs.set i x)[j]? = xs[j]? := by
  simp [hne]

theorem getCell_lt_length {h : Heap} {a : Addr} {c : RecordCell}
    (hget : h.getCell a = some c) : a < h.cells.length := by
  unfold Heap.getCell at hget
  cases Nat.lt_or_ge a h.cells.length with
  | inl hlt => exact hlt
  | inr hge =>
    rw [List.getElem?_eq_none hge] at hget
    cases hget

theorem allocRecord_ok (h : Heap) (fs : List ScalarVal) (hf : h.fault = false) :
    let res := h.allocRecord fs
    res.2 = h.cells.length ∧
    res.1.fault = false ∧
    res.1.getCell res.2 = some { rc := 1, fields := fs } ∧
    res.1.escapedRoots = h.escapedRoots ∧
    res.1.stats = { h.stats with allocs := h.stats.allocs + 1 } := by
  simp [Heap.allocRecord, Heap.getCell, hf]

theorem projectField_live_ok (h : Heap) (a : Addr) (idx : FieldIdx) (c : RecordCell)
    (hf : h.fault = false) (hget : h.getCell a = some c) (hrc : c.rc > 0)
    (hi : idx < c.fields.length) :
    h.projectField a idx = (h, c.fields[idx]) := by
  simp [Heap.projectField, hf, hget, hrc, hi]

theorem rcDup_live_ok (h : Heap) (a : Addr) (c : RecordCell)
    (hf : h.fault = false) (hget : h.getCell a = some c) (hrc : c.rc > 0) :
    let h' := h.rcDup a
    h'.fault = false ∧
    h'.getCell a = some { c with rc := c.rc + 1 } ∧
    h'.escapedRoots = h.escapedRoots ∧
    h'.stats = { h.stats with dups := h.stats.dups + 1 } := by
  have hlt := getCell_lt_length hget
  have hdup : h.rcDup a =
      { h with
        cells := h.cells.set a { c with rc := c.rc + 1 }
        stats := { h.stats with dups := h.stats.dups + 1 } } := by
    simp [Heap.rcDup, hf, hget, hrc]
  rw [hdup]
  simp [Heap.getCell, hlt, hf]

theorem rcDrop_live_gt1_ok (h : Heap) (a : Addr) (c : RecordCell)
    (hf : h.fault = false) (hget : h.getCell a = some c) (hrc : c.rc > 1) :
    let h' := h.rcDrop a
    h'.fault = false ∧
    h'.getCell a = some { c with rc := c.rc - 1 } ∧
    h'.escapedRoots = h.escapedRoots ∧
    h'.stats = { h.stats with drops := h.stats.drops + 1 } := by
  have hlt := getCell_lt_length hget
  have hpos : c.rc > 0 := by omega
  have hne0 : (c.rc - 1 == 0) = false := by
    have : c.rc - 1 ≠ 0 := by omega
    simp [this]
  have hdrop : h.rcDrop a =
      { h with
        cells := h.cells.set a { c with rc := c.rc - 1 }
        stats := { h.stats with drops := h.stats.drops + 1 } } := by
    simp [Heap.rcDrop, hf, hget, hpos, hne0]
  rw [hdrop]
  simp [Heap.getCell, hlt, hf]

theorem rcDrop_live_eq1_ok (h : Heap) (a : Addr) (c : RecordCell)
    (hf : h.fault = false) (hget : h.getCell a = some c) (hrc : c.rc = 1) :
    let h' := h.rcDrop a
    h'.fault = false ∧
    h'.getCell a = some { c with rc := 0 } ∧
    h'.escapedRoots = h.escapedRoots ∧
    h'.stats = { h.stats with drops := h.stats.drops + 1, frees := h.stats.frees + 1 } := by
  have hlt := getCell_lt_length hget
  have hdrop : h.rcDrop a =
      { h with
        cells := h.cells.set a { c with rc := 0 }
        stats := { h.stats with drops := h.stats.drops + 1, frees := h.stats.frees + 1 } } := by
    simp [Heap.rcDrop, hf, hget, hrc]
  rw [hdrop]
  simp [Heap.getCell, hlt, hf]

theorem rcDrop_preserves_other_cell (h : Heap) (a b : Addr) (c : RecordCell)
    (hf : h.fault = false) (hget : h.getCell a = some c) (hrc : c.rc > 0) (hne : a ≠ b) :
    (h.rcDrop a).getCell b = h.getCell b := by
  have hdrop : (h.rcDrop a).cells = h.cells.set a { c with rc := c.rc - 1 } := by
    simp [Heap.rcDrop, hf, hget, hrc]
  unfold Heap.getCell
  rw [hdrop, List.getElem?_set_ne h.cells a b _ hne]

theorem rcDup_preserves_other_cell (h : Heap) (a b : Addr) (c : RecordCell)
    (hf : h.fault = false) (hget : h.getCell a = some c) (hrc : c.rc > 0) (hne : a ≠ b) :
    (h.rcDup a).getCell b = h.getCell b := by
  have hdup : (h.rcDup a).cells = h.cells.set a { c with rc := c.rc + 1 } := by
    simp [Heap.rcDup, hf, hget, hrc]
  unfold Heap.getCell
  rw [hdup, List.getElem?_set_ne h.cells a b _ hne]

theorem allDead_set_zero {cells : List RecordCell} {a : Addr} {c : RecordCell}
    (hother : ∀ i, i ≠ a → ∀ x, cells[i]? = some x → x.rc = 0) :
    ∀ x ∈ cells.set a { c with rc := 0 }, x.rc = 0 := by
  intro x hx
  rw [List.mem_iff_getElem?] at hx
  rcases hx with ⟨i, hi⟩
  by_cases hia : i = a
  · subst hia
    by_cases hlt : i < cells.length
    · rw [List.getElem?_set_eq cells i { c with rc := 0 } hlt] at hi
      cases hi
      rfl
    · rw [List.getElem?_eq_none (by simp; omega)] at hi
      cases hi
  · rw [List.getElem?_set_ne cells a i { c with rc := 0 } (Ne.symm hia)] at hi
    exact hother i hia x hi

/-- All cells except address `a` are dead (`rc = 0`). -/
def Heap.allOthersDead (h : Heap) (a : Addr) : Prop :=
  ∀ i, i ≠ a → ∀ x, h.cells[i]? = some x → x.rc = 0

theorem allocRecord_allOthersDead (h : Heap) (fs : List ScalarVal)
    (hf : h.fault = false) (hdead : h.allDead) :
    (h.allocRecord fs).1.allOthersDead (h.allocRecord fs).2 := by
  intro i hne x hx
  have hcells : (h.allocRecord fs).1.cells = h.cells ++ [{ rc := 1, fields := fs }] := by
    simp [Heap.allocRecord, hf]
  have haddr : (h.allocRecord fs).2 = h.cells.length := by
    simp [Heap.allocRecord, hf]
  rw [hcells] at hx
  rw [haddr] at hne
  by_cases hlt : i < h.cells.length
  · rw [List.getElem?_append_left hlt] at hx
    exact hdead x (List.mem_of_getElem? hx)
  · have hge : h.cells.length ≤ i := Nat.le_of_not_lt hlt
    have hlen : (h.cells ++ [({ rc := 1, fields := fs } : RecordCell)]).length ≤ i := by
      simp only [List.length_append, List.length_singleton]
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hge (Ne.symm hne))
    rw [List.getElem?_eq_none hlen] at hx
    cases hx

theorem rcDup_preserves_allOthersDead (h : Heap) (a : Addr) (c : RecordCell)
    (hf : h.fault = false) (hget : h.getCell a = some c) (hrc : c.rc > 0)
    (hothers : h.allOthersDead a) :
    (h.rcDup a).allOthersDead a := by
  intro i hne x hx
  have hcells : (h.rcDup a).cells = h.cells.set a { c with rc := c.rc + 1 } := by
    simp [Heap.rcDup, hf, hget, hrc]
  rw [hcells, List.getElem?_set_ne h.cells a i _ (Ne.symm hne)] at hx
  exact hothers i hne x hx

theorem rcDrop_preserves_allOthersDead (h : Heap) (a : Addr) (c : RecordCell)
    (hf : h.fault = false) (hget : h.getCell a = some c) (hrc : c.rc > 0)
    (hothers : h.allOthersDead a) :
    (h.rcDrop a).allOthersDead a := by
  intro i hne x hx
  have hcells : (h.rcDrop a).cells = h.cells.set a { c with rc := c.rc - 1 } := by
    simp [Heap.rcDrop, hf, hget, hrc]
  rw [hcells, List.getElem?_set_ne h.cells a i _ (Ne.symm hne)] at hx
  exact hothers i hne x hx

theorem rcDrop_eq1_makes_allDead (h : Heap) (a : Addr) (c : RecordCell)
    (hf : h.fault = false) (hget : h.getCell a = some c) (hrc : c.rc = 1)
    (hothers : h.allOthersDead a) :
    (h.rcDrop a).allDead := by
  intro x hx
  have hcells : (h.rcDrop a).cells = h.cells.set a { c with rc := 0 } := by
    simp [Heap.rcDrop, hf, hget, hrc]
  rw [hcells] at hx
  exact allDead_set_zero hothers x hx

/-! ## Section 3: Pure Immutable SSA Record & Loop-PHI IR (Boxed vs. Scalarized) -/

/-- Scalar SSA register file mapping `Reg → ScalarVal`. -/
abbrev RegFile := List (Reg × ScalarVal)

/-- Read scalar register `r` (defaulting to `.zero`). -/
def RegFile.get (rf : RegFile) (r : Reg) : ScalarVal :=
  match rf with
  | [] => .zero
  | (k, v) :: rest => if k == r then v else RegFile.get rest r

/-- Write scalar register `r := v`. -/
def RegFile.set (rf : RegFile) (r : Reg) (v : ScalarVal) : RegFile :=
  (r, v) :: rf

/-- Pure scalar SSA expressions over scalar registers. -/
inductive ScalarExpr where
  | constI64  (n : Int)
  | constU64  (n : UInt64)
  | constBool (b : Bool)
  | reg       (r : Reg)
  | addI64    (e1 e2 : ScalarExpr)
  | subI64    (e1 e2 : ScalarExpr)
  | mulI64    (e1 e2 : ScalarExpr)
  | ltI64     (e1 e2 : ScalarExpr)
  | select    (cond tVal fVal : ScalarExpr)
  deriving DecidableEq, Repr

/-- Evaluate a pure scalar SSA expression against a register file. -/
def evalScalarExpr (rf : RegFile) : ScalarExpr → ScalarVal
  | .constI64 n  => .i64 n
  | .constU64 n  => .u64 n
  | .constBool b => .boolV b
  | .reg r       => rf.get r
  | .addI64 a b  => .i64 ((evalScalarExpr rf a).asInt + (evalScalarExpr rf b).asInt)
  | .subI64 a b  => .i64 ((evalScalarExpr rf a).asInt - (evalScalarExpr rf b).asInt)
  | .mulI64 a b  => .i64 ((evalScalarExpr rf a).asInt * (evalScalarExpr rf b).asInt)
  | .ltI64 a b   => .boolV ((evalScalarExpr rf a).asInt < (evalScalarExpr rf b).asInt)
  | .select c t f =>
    if (evalScalarExpr rf c).asBool then evalScalarExpr rf t else evalScalarExpr rf f

/-- Operations permitted inside a loop body acting on the loop-carried N-field record PHI. -/
inductive BodyOp where
  | project       (dst : Reg) (idx : FieldIdx)
  | scalarCompute (dst : Reg) (expr : ScalarExpr)
  | rcDupRec
  | rcDropRec
  | escapeRec
  | aliasRec
  deriving DecidableEq, Repr

/-- A single-latch loop program operating on a loop-carried N-field scalar record PHI.
    - `arity`: number of scalar fields `N` in the record.
    - `initFields`: initial N scalar values allocated before entering the loop.
    - `bodyOps`: loop body operations (field projections, scalar computations, RC ops, etc.).
    - `nextFields`: N scalar expressions computing the next iteration's N-field record. -/
structure SroaLoopProg where
  arity      : Nat
  initFields : List ScalarVal
  bodyOps    : List BodyOp
  nextFields : List ScalarExpr
  deriving DecidableEq, Repr

/-- Observable result of executing a loop program. -/
structure ExecOutcome where
  finalFields : List ScalarVal
  regs        : RegFile
  stats       : HeapStats
  escapedCnt  : Nat
  fault       : Bool
  deriving DecidableEq, Repr

/-- Boxed execution state during a loop body. -/
structure BoxedState where
  heap : Heap
  regs : RegFile
  recA : Addr
  deriving DecidableEq, Repr

/-- Execute one `BodyOp` under baseline boxed-record Perceus semantics. -/
def execBoxedOp (st : BoxedState) : BodyOp → BoxedState
  | .project dst idx =>
    let (h', v) := st.heap.projectField st.recA idx
    { st with heap := h', regs := st.regs.set dst v }
  | .scalarCompute dst expr =>
    let v := evalScalarExpr st.regs expr
    { st with regs := st.regs.set dst v }
  | .rcDupRec =>
    { st with heap := st.heap.rcDup st.recA }
  | .rcDropRec =>
    { st with heap := st.heap.rcDrop st.recA }
  | .escapeRec =>
    { st with heap := st.heap.escapeStore st.recA }
  | .aliasRec =>
    -- External alias takes a shared reference (`rcDup`), increasing RC by 1.
    { st with heap := st.heap.rcDup st.recA }

/-- Execute a list of `BodyOp`s under baseline boxed-record semantics. -/
def execBoxedOps (st : BoxedState) (ops : List BodyOp) : BoxedState :=
  ops.foldl execBoxedOp st

theorem execBoxedOps_nil (st : BoxedState) : execBoxedOps st [] = st := rfl

theorem execBoxedOps_cons (st : BoxedState) (op : BodyOp) (rest : List BodyOp) :
    execBoxedOps st (op :: rest) = execBoxedOps (execBoxedOp st op) rest := rfl

/-- Execute one boxed loop iteration:
    1. Run `bodyOps` on current record `st.recA`.
    2. Compute N next scalar field values from `nextFields`.
    3. Allocate the next iteration's immutable N-field record (`allocRecord`).
    4. Drop the previous iteration's record (`rcDrop`).
    5. Advance the loop-carried record PHI to the new address. -/
def execBoxedIter (prog : SroaLoopProg) (st : BoxedState) : BoxedState :=
  let st1 := execBoxedOps st prog.bodyOps
  let nextVals := prog.nextFields.map (evalScalarExpr st1.regs)
  let (h2, nextAddr) := st1.heap.allocRecord nextVals
  let h3 := h2.rcDrop st1.recA
  { heap := h3, regs := st1.regs, recA := nextAddr }

/-- Execute `iters` boxed iterations. -/
def execBoxedIters (prog : SroaLoopProg) : Nat → BoxedState → BoxedState
  | 0, st     => st
  | k + 1, st => execBoxedIters prog k (execBoxedIter prog st)

/-- Project all `arity` fields `[0, 1, ..., arity - 1]` from record `a`. -/
def projectAllFieldsAux (h : Heap) (a : Addr) : Nat → Nat → Heap × List ScalarVal
  | 0, _ => (h, [])
  | rem + 1, idx =>
    let (h1, v) := h.projectField a idx
    let (h2, vs) := projectAllFieldsAux h1 a rem (idx + 1)
    (h2, v :: vs)

def projectAllFields (h : Heap) (a : Addr) (arity : Nat) : Heap × List ScalarVal :=
  projectAllFieldsAux h a arity 0

/-- Full baseline boxed execution of `prog` for `iters` iterations, starting from an empty heap. -/
def execBoxedLoop (prog : SroaLoopProg) (iters : Nat) : ExecOutcome :=
  let (h0, a0) := Heap.empty.allocRecord prog.initFields
  let stEnd := execBoxedIters prog iters { heap := h0, regs := [], recA := a0 }
  let (hProj, finalFs) := projectAllFields stEnd.heap stEnd.recA prog.arity
  let hFinal := hProj.rcDrop stEnd.recA
  { finalFields := finalFs
    regs        := stEnd.regs
    stats       := hFinal.stats
    escapedCnt  := hFinal.escapedRoots.length
    fault       := hFinal.fault }

/-- Scalarized execution state: N independent scalar SSA vregs (`vregs`) + scalar `regs`.
    Zero heap cells, zero addresses, zero RC counters. -/
structure ScalarState where
  vregs : List ScalarVal
  regs  : RegFile
  fault : Bool := false
  deriving DecidableEq, Repr

/-- Execute one `BodyOp` under zero-alias SROA scalarized semantics.
    - `project dst idx` reads directly from `vregs[idx]?` (zero heap access).
    - `scalarCompute` is unchanged.
    - `rcDupRec` / `rcDropRec` are completely eliminated (no-op).
    - `escapeRec` / `aliasRec` are unreachable for eligible programs (no-op if reached). -/
def execScalarOp (st : ScalarState) : BodyOp → ScalarState
  | .project dst idx =>
    if st.fault then
      { st with regs := st.regs.set dst .zero }
    else
      match st.vregs[idx]? with
      | some v => { st with regs := st.regs.set dst v }
      | none   => { st with regs := st.regs.set dst .zero, fault := true }
  | .scalarCompute dst expr =>
    let v := evalScalarExpr st.regs expr
    { st with regs := st.regs.set dst v }
  | .rcDupRec  => st
  | .rcDropRec => st
  | .escapeRec => st
  | .aliasRec  => st

/-- Execute a list of `BodyOp`s under scalarized semantics. -/
def execScalarOps (st : ScalarState) (ops : List BodyOp) : ScalarState :=
  ops.foldl execScalarOp st

theorem execScalarOps_nil (st : ScalarState) : execScalarOps st [] = st := rfl

theorem execScalarOps_cons (st : ScalarState) (op : BodyOp) (rest : List BodyOp) :
    execScalarOps st (op :: rest) = execScalarOps (execScalarOp st op) rest := rfl

/-- Execute one scalarized loop iteration: N independent scalar PHIs updated in-place. -/
def execScalarIter (prog : SroaLoopProg) (st : ScalarState) : ScalarState :=
  let st1 := execScalarOps st prog.bodyOps
  let nextVals := prog.nextFields.map (evalScalarExpr st1.regs)
  { vregs := nextVals, regs := st1.regs, fault := st1.fault }

/-- Execute `iters` scalarized iterations. -/
def execScalarIters (prog : SroaLoopProg) : Nat → ScalarState → ScalarState
  | 0, st     => st
  | k + 1, st => execScalarIters prog k (execScalarIter prog st)

/-- Full scalarized execution of `prog` for `iters` iterations.
    Performs ZERO heap allocations and ZERO RC operations. -/
def execScalarizedLoop (prog : SroaLoopProg) (iters : Nat) : ExecOutcome :=
  let stEnd := execScalarIters prog iters { vregs := prog.initFields, regs := [], fault := false }
  { finalFields := stEnd.vregs
    regs        := stEnd.regs
    stats       := HeapStats.zero
    escapedCnt  := 0
    fault       := stEnd.fault }

/-! ## Section 4: Fail-Closed Static Eligibility Gate & Compiler Dispatch -/

/-- Diagnostic reasons why SROA record & PHI scalarization must fail closed. -/
inductive RejectReason where
  | zeroArity
  | initArityMismatch
  | nextArityMismatch
  | oobFieldProjection
  | recordEscapes
  | recordAliased
  | unbalancedBodyRc
  deriving DecidableEq, Repr

/-- Decidable result of the static eligibility check. -/
inductive EligibilityResult where
  | eligible
  | rejected (reason : RejectReason)
  deriving DecidableEq, Repr

/-- Check that every `project` op accesses a field index `< arity`. -/
def allProjectsInBounds (arity : Nat) : List BodyOp → Bool
  | [] => true
  | .project _ idx :: rest => decide (idx < arity) && allProjectsInBounds arity rest
  | _ :: rest => allProjectsInBounds arity rest

/-- Check that no `escapeRec` op appears in the body. -/
def hasNoEscape : List BodyOp → Bool
  | [] => true
  | .escapeRec :: _ => false
  | _ :: rest => hasNoEscape rest

/-- Check that no `aliasRec` op appears in the body. -/
def hasNoAlias : List BodyOp → Bool
  | [] => true
  | .aliasRec :: _ => false
  | _ :: rest => hasNoAlias rest

/-- Track simulated reference count `rc` across `bodyOps` starting from `rc` (typically `1`).
    Returns `some finalRc` iff `rc` stays strictly positive (`≥ 1`) after every op;
    returns `none` if any `rcDropRec` would drop `rc` to `0` (premature free / UAF). -/
def simBodyRc : Nat → List BodyOp → Option Nat
  | rc, [] => some rc
  | rc, .rcDupRec :: rest => simBodyRc (rc + 1) rest
  | rc, .rcDropRec :: rest =>
    if rc > 1 then simBodyRc (rc - 1) rest else none
  | rc, _ :: rest => simBodyRc rc rest

/-- Body RC is balanced and safe iff starting at `rc = 1`, `rc` stays `≥ 1` throughout
    and finishes at exactly `1`. -/
def bodyRcBalanced (ops : List BodyOp) : Bool :=
  simBodyRc 1 ops == some 1

/-- Fail-closed static eligibility verifier for Zero-Alias SROA Record & PHI Scalarization. -/
def checkSroaEligible (prog : SroaLoopProg) : EligibilityResult :=
  if prog.arity == 0 then
    .rejected .zeroArity
  else if prog.initFields.length != prog.arity then
    .rejected .initArityMismatch
  else if prog.nextFields.length != prog.arity then
    .rejected .nextArityMismatch
  else if !allProjectsInBounds prog.arity prog.bodyOps then
    .rejected .oobFieldProjection
  else if !hasNoEscape prog.bodyOps then
    .rejected .recordEscapes
  else if !hasNoAlias prog.bodyOps then
    .rejected .recordAliased
  else if !bodyRcBalanced prog.bodyOps then
    .rejected .unbalancedBodyRc
  else
    .eligible

/-- Fail-closed compiler dispatch: scalarizes iff `checkSroaEligible` accepts;
    otherwise retains exact baseline boxed Perceus execution. -/
def compileAndExec (prog : SroaLoopProg) (iters : Nat) : ExecOutcome :=
  match checkSroaEligible prog with
  | .eligible   => execScalarizedLoop prog iters
  | .rejected _ => execBoxedLoop prog iters

/-! ## Section 5: Universal Soundness Theorems (Arbitrary Arity N & Trip Count k) -/

/-- Structural decomposition of `checkSroaEligible prog = .eligible`. -/
structure EligibleInv (prog : SroaLoopProg) : Prop where
  arityPos   : prog.arity > 0
  initLen    : prog.initFields.length = prog.arity
  nextLen    : prog.nextFields.length = prog.arity
  inBounds   : allProjectsInBounds prog.arity prog.bodyOps = true
  noEscape   : hasNoEscape prog.bodyOps = true
  noAlias    : hasNoAlias prog.bodyOps = true
  rcBalanced : simBodyRc 1 prog.bodyOps = some 1

theorem eligible_implies_inv (prog : SroaLoopProg)
    (he : checkSroaEligible prog = .eligible) : EligibleInv prog := by
  unfold checkSroaEligible at he
  split at he
  · cases he
  · rename_i h0
    split at he
    · cases he
    · rename_i h1
      split at he
      · cases he
      · rename_i h2
        split at he
        · cases he
        · rename_i h3
          split at he
          · cases he
          · rename_i h4
            split at he
            · cases he
            · rename_i h5
              split at he
              · cases he
              · rename_i h6
                have hpos : prog.arity > 0 := by
                  have hne : prog.arity ≠ 0 := by
                    intro hz
                    simp [hz] at h0
                  omega
                have hinit : prog.initFields.length = prog.arity := by
                  simpa using h1
                have hnext : prog.nextFields.length = prog.arity := by
                  simpa using h2
                have hib : allProjectsInBounds prog.arity prog.bodyOps = true := by
                  simpa using h3
                have hne : hasNoEscape prog.bodyOps = true := by
                  simpa using h4
                have hna : hasNoAlias prog.bodyOps = true := by
                  simpa using h5
                have hrc : simBodyRc 1 prog.bodyOps = some 1 := by
                  unfold bodyRcBalanced at h6
                  simpa using h6
                exact ⟨hpos, hinit, hnext, hib, hne, hna, hrc⟩

/-- Body-level bisimulation invariant between boxed and scalarized states at any
    reference count `rc ≥ 1` on the active record `bst.recA`. -/
theorem execOps_bisim (ops : List BodyOp) (arity : Nat) (rcStart rcEnd : Nat)
    (bst : BoxedState) (sst : ScalarState)
    (hrcPos : rcStart > 0)
    (hbf : bst.heap.fault = false)
    (hsf : sst.fault = false)
    (hregs : bst.regs = sst.regs)
    (hcell : bst.heap.getCell bst.recA = some { rc := rcStart, fields := sst.vregs })
    (hothers : bst.heap.allOthersDead bst.recA)
    (hesc : bst.heap.escapedRoots = [])
    (hlen : sst.vregs.length = arity)
    (hib : allProjectsInBounds arity ops = true)
    (hne : hasNoEscape ops = true)
    (hna : hasNoAlias ops = true)
    (hrcSim : simBodyRc rcStart ops = some rcEnd) :
    let bst' := execBoxedOps bst ops
    let sst' := execScalarOps sst ops
    bst'.heap.fault = false ∧
    sst'.fault = false ∧
    bst'.regs = sst'.regs ∧
    bst'.recA = bst.recA ∧
    sst'.vregs = sst.vregs ∧
    bst'.heap.getCell bst'.recA = some { rc := rcEnd, fields := sst'.vregs } ∧
    bst'.heap.allOthersDead bst'.recA ∧
    bst'.heap.escapedRoots = [] ∧
    bst'.heap.stats.allocs = bst.heap.stats.allocs ∧
    bst'.heap.stats.frees = bst.heap.stats.frees ∧
    bst'.heap.stats.drops ≥ bst.heap.stats.drops := by
  induction ops generalizing rcStart bst sst with
  | nil =>
    simp only [simBodyRc, Option.some.injEq] at hrcSim
    subst hrcSim
    simp [execBoxedOps_nil, execScalarOps_nil, hbf, hsf, hregs, hcell, hothers, hesc]
  | cons op rest ih =>
    cases op with
    | project dst idx =>
      simp only [allProjectsInBounds, Bool.and_eq_true, decide_eq_true_eq] at hib
      rcases hib with ⟨hidx, hibRest⟩
      simp only [hasNoEscape] at hne
      simp only [hasNoAlias] at hna
      simp only [simBodyRc] at hrcSim
      have hidxV : idx < sst.vregs.length := by rw [hlen]; exact hidx
      have hproj : bst.heap.projectField bst.recA idx = (bst.heap, sst.vregs[idx]) :=
        projectField_live_ok bst.heap bst.recA idx { rc := rcStart, fields := sst.vregs }
          hbf hcell hrcPos hidxV
      have hboxStep : execBoxedOp bst (.project dst idx) =
          { bst with regs := bst.regs.set dst sst.vregs[idx] } := by
        simp [execBoxedOp, hproj]
      have hscStep : execScalarOp sst (.project dst idx) =
          { sst with regs := sst.regs.set dst sst.vregs[idx] } := by
        simp [execScalarOp, hsf, hidxV]
      rw [execBoxedOps_cons, execScalarOps_cons, hboxStep, hscStep]
      exact ih rcStart
        { bst with regs := bst.regs.set dst sst.vregs[idx] }
        { sst with regs := sst.regs.set dst sst.vregs[idx] }
        hrcPos hbf hsf (by rw [hregs]) hcell hothers hesc hlen hibRest hne hna hrcSim
    | scalarCompute dst expr =>
      simp only [allProjectsInBounds] at hib
      simp only [hasNoEscape] at hne
      simp only [hasNoAlias] at hna
      simp only [simBodyRc] at hrcSim
      rw [execBoxedOps_cons, execScalarOps_cons]
      exact ih rcStart
        { bst with regs := bst.regs.set dst (evalScalarExpr bst.regs expr) }
        { sst with regs := sst.regs.set dst (evalScalarExpr sst.regs expr) }
        hrcPos hbf hsf (by rw [hregs]) hcell hothers hesc hlen hib hne hna hrcSim
    | rcDupRec =>
      simp only [allProjectsInBounds] at hib
      simp only [hasNoEscape] at hne
      simp only [hasNoAlias] at hna
      simp only [simBodyRc] at hrcSim
      have hdup := rcDup_live_ok bst.heap bst.recA { rc := rcStart, fields := sst.vregs }
        hbf hcell hrcPos
      rcases hdup with ⟨hbf1, hcell1, hesc1, hstats1⟩
      have hothers1 := rcDup_preserves_allOthersDead bst.heap bst.recA
        { rc := rcStart, fields := sst.vregs } hbf hcell hrcPos hothers
      rw [execBoxedOps_cons, execScalarOps_cons]
      simp only [execBoxedOp, execScalarOp]
      have hres := ih (rcStart + 1)
        { bst with heap := bst.heap.rcDup bst.recA }
        sst
        (by omega) hbf1 hsf hregs hcell1 hothers1 (by rw [hesc1, hesc])
        hlen hib hne hna hrcSim
      rcases hres with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩
      refine ⟨r1, r2, r3, r4, r5, r6, r7, r8, ?_, ?_, ?_⟩
      · simpa [hstats1] using r9
      · simpa [hstats1] using r10
      · simpa [hstats1] using r11
    | rcDropRec =>
      simp only [allProjectsInBounds] at hib
      simp only [hasNoEscape] at hne
      simp only [hasNoAlias] at hna
      simp only [simBodyRc] at hrcSim
      split at hrcSim
      · rename_i hgt1
        have hdrop := rcDrop_live_gt1_ok bst.heap bst.recA { rc := rcStart, fields := sst.vregs }
          hbf hcell hgt1
        rcases hdrop with ⟨hbf1, hcell1, hesc1, hstats1⟩
        have hothers1 := rcDrop_preserves_allOthersDead bst.heap bst.recA
          { rc := rcStart, fields := sst.vregs } hbf hcell hrcPos hothers
        rw [execBoxedOps_cons, execScalarOps_cons]
        simp only [execBoxedOp, execScalarOp]
        have hres := ih (rcStart - 1)
          { bst with heap := bst.heap.rcDrop bst.recA }
          sst
          (by omega) hbf1 hsf hregs hcell1 hothers1 (by rw [hesc1, hesc])
          hlen hib hne hna hrcSim
        rcases hres with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩
        refine ⟨r1, r2, r3, r4, r5, r6, r7, r8, ?_, ?_, ?_⟩
        · simpa [hstats1] using r9
        · simpa [hstats1] using r10
        · change (execBoxedOps { bst with heap := bst.heap.rcDrop bst.recA } rest).heap.stats.drops ≥
            bst.heap.stats.drops
          rw [hstats1] at r11
          dsimp at r11
          omega
      · cases hrcSim
    | escapeRec =>
      simp [hasNoEscape] at hne
    | aliasRec =>
      simp [hasNoAlias] at hna

/-- Single-iteration loop bisimulation invariant for an eligible N-field SROA program. -/
theorem execIter_bisim (prog : SroaLoopProg) (hinv : EligibleInv prog)
    (bst : BoxedState) (sst : ScalarState)
    (hbf : bst.heap.fault = false)
    (hsf : sst.fault = false)
    (hregs : bst.regs = sst.regs)
    (hcell : bst.heap.getCell bst.recA = some { rc := 1, fields := sst.vregs })
    (hothers : bst.heap.allOthersDead bst.recA)
    (hesc : bst.heap.escapedRoots = [])
    (hlen : sst.vregs.length = prog.arity) :
    let bst' := execBoxedIter prog bst
    let sst' := execScalarIter prog sst
    bst'.heap.fault = false ∧
    sst'.fault = false ∧
    bst'.regs = sst'.regs ∧
    sst'.vregs.length = prog.arity ∧
    bst'.heap.getCell bst'.recA = some { rc := 1, fields := sst'.vregs } ∧
    bst'.heap.allOthersDead bst'.recA ∧
    bst'.heap.escapedRoots = [] ∧
    bst'.heap.stats.allocs = bst.heap.stats.allocs + 1 ∧
    bst'.heap.stats.frees = bst.heap.stats.frees + 1 ∧
    bst'.heap.stats.drops ≥ bst.heap.stats.drops + 1 := by
  have hops := execOps_bisim prog.bodyOps prog.arity 1 1 bst sst
    (by decide) hbf hsf hregs hcell hothers hesc hlen
    hinv.inBounds hinv.noEscape hinv.noAlias hinv.rcBalanced
  rcases hops with ⟨hbf1, hsf1, hregs1, _, _, hcell1, hothers1, hesc1,
    halloc1, hfree1, hdrop1⟩
  let bst1 := execBoxedOps bst prog.bodyOps
  let sst1 := execScalarOps sst prog.bodyOps
  let nextVals := prog.nextFields.map (evalScalarExpr sst1.regs)
  have hnextEq : prog.nextFields.map (evalScalarExpr bst1.regs) = nextVals := by
    show prog.nextFields.map (evalScalarExpr (execBoxedOps bst prog.bodyOps).regs) =
      prog.nextFields.map (evalScalarExpr (execScalarOps sst prog.bodyOps).regs)
    rw [hregs1]
  have hnextLen : nextVals.length = prog.arity := by
    simp [nextVals, hinv.nextLen]
  have halloc := allocRecord_ok bst1.heap nextVals hbf1
  rcases halloc with ⟨haddr2, hbf2, hcell2, hesc2, hstats2⟩
  let h2 := (bst1.heap.allocRecord nextVals).1
  let nextAddr := (bst1.heap.allocRecord nextVals).2
  have hltRec : bst1.recA < bst1.heap.cells.length := getCell_lt_length hcell1
  have hneAddr : bst1.recA ≠ nextAddr := by
    change bst1.recA ≠ (bst1.heap.allocRecord nextVals).2
    rw [haddr2]
    exact Nat.ne_of_lt hltRec
  have h2cells : h2.cells = bst1.heap.cells ++ [{ rc := 1, fields := nextVals }] := by
    have hbf1' : bst1.heap.fault = false := hbf1
    change (bst1.heap.allocRecord nextVals).1.cells = _
    simp [Heap.allocRecord, hbf1']
  have hcell1_in_h2 : h2.getCell bst1.recA = some { rc := 1, fields := sst1.vregs } := by
    unfold Heap.getCell
    rw [h2cells, List.getElem?_append_left hltRec]
    exact hcell1
  have hdrop := rcDrop_live_eq1_ok h2 bst1.recA { rc := 1, fields := sst1.vregs }
    hbf2 hcell1_in_h2 rfl
  rcases hdrop with ⟨hbf3, _, hesc3, hstats3⟩
  have hcellNew3 : (h2.rcDrop bst1.recA).getCell nextAddr = some { rc := 1, fields := nextVals } := by
    rw [rcDrop_preserves_other_cell h2 bst1.recA nextAddr { rc := 1, fields := sst1.vregs }
          hbf2 hcell1_in_h2 Nat.zero_lt_one hneAddr]
    exact hcell2
  have hothers3 : (h2.rcDrop bst1.recA).allOthersDead nextAddr := by
    intro i hne x hx
    have hbf2' : h2.fault = false := hbf2
    have hdropCells : (h2.rcDrop bst1.recA).cells =
        h2.cells.set bst1.recA { rc := 0, fields := sst1.vregs } := by
      simp [Heap.rcDrop, hbf2', hcell1_in_h2]
    rw [hdropCells] at hx
    by_cases hir : i = bst1.recA
    · rw [hir] at hx
      have hlt2 : bst1.recA < h2.cells.length := by
        rw [h2cells, List.length_append, List.length_singleton]
        exact Nat.lt_succ_of_lt hltRec
      rw [List.getElem?_set_eq h2.cells bst1.recA _ hlt2] at hx
      cases hx
      rfl
    · rw [List.getElem?_set_ne h2.cells bst1.recA i _ (Ne.symm hir)] at hx
      rw [h2cells] at hx
      by_cases hilt : i < bst1.heap.cells.length
      · rw [List.getElem?_append_left hilt] at hx
        exact hothers1 i hir x hx
      · have hge : bst1.heap.cells.length ≤ i := Nat.le_of_not_lt hilt
        have hneLen : i ≠ bst1.heap.cells.length := by
          intro heq
          exact hne (by rw [heq]; exact haddr2.symm)
        have hlen2 : (bst1.heap.cells ++ [({ rc := 1, fields := nextVals } : RecordCell)]).length ≤ i := by
          simp only [List.length_append, List.length_singleton]
          exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hge (Ne.symm hneLen))
        rw [List.getElem?_eq_none hlen2] at hx
        cases hx
  simp only [execBoxedIter, execScalarIter]
  have hRewriteNext : prog.nextFields.map (evalScalarExpr (execBoxedOps bst prog.bodyOps).regs) = nextVals :=
    hnextEq
  rw [hRewriteNext]
  refine ⟨hbf3, hsf1, hregs1, hnextLen, hcellNew3, hothers3, ?_, ?_, ?_, ?_⟩
  · rw [hesc3, hesc2, hesc1]
  · rw [hstats3, hstats2]
    dsimp [bst1]
    omega
  · rw [hstats3, hstats2]
    dsimp [bst1]
    omega
  · rw [hstats3, hstats2]
    dsimp [bst1]
    omega

/-- Arbitrary `iters`-iteration inductive bisimulation theorem. -/
theorem execIters_bisim (prog : SroaLoopProg) (hinv : EligibleInv prog) :
    ∀ (iters : Nat) (bst : BoxedState) (sst : ScalarState),
      bst.heap.fault = false →
      sst.fault = false →
      bst.regs = sst.regs →
      bst.heap.getCell bst.recA = some { rc := 1, fields := sst.vregs } →
      bst.heap.allOthersDead bst.recA →
      bst.heap.escapedRoots = [] →
      sst.vregs.length = prog.arity →
      let bst' := execBoxedIters prog iters bst
      let sst' := execScalarIters prog iters sst
      bst'.heap.fault = false ∧
      sst'.fault = false ∧
      bst'.regs = sst'.regs ∧
      sst'.vregs.length = prog.arity ∧
      bst'.heap.getCell bst'.recA = some { rc := 1, fields := sst'.vregs } ∧
      bst'.heap.allOthersDead bst'.recA ∧
      bst'.heap.escapedRoots = [] ∧
      bst'.heap.stats.allocs = bst.heap.stats.allocs + iters ∧
      bst'.heap.stats.frees = bst.heap.stats.frees + iters ∧
      bst'.heap.stats.drops ≥ bst.heap.stats.drops + iters := by
  intro iters
  induction iters with
  | zero =>
    intro bst sst hbf hsf hregs hcell hothers hesc hlen
    simp [execBoxedIters, execScalarIters, hbf, hsf, hregs, hcell, hothers, hesc, hlen]
  | succ k ih =>
    intro bst sst hbf hsf hregs hcell hothers hesc hlen
    have hstep := execIter_bisim prog hinv bst sst hbf hsf hregs hcell hothers hesc hlen
    rcases hstep with ⟨hbf1, hsf1, hregs1, hlen1, hcell1, hothers1, hesc1,
      halloc1, hfree1, hdrop1⟩
    have hrest := ih (execBoxedIter prog bst) (execScalarIter prog sst)
      hbf1 hsf1 hregs1 hcell1 hothers1 hesc1 hlen1
    rcases hrest with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩
    simp only [execBoxedIters, execScalarIters]
    refine ⟨r1, r2, r3, r4, r5, r6, r7, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega

/-- Helper lemma: `projectAllFieldsAux` on a live record returns the exact suffix of `fields`
    without modifying the heap. -/
theorem projectAllFieldsAux_ok (h : Heap) (a : Addr) (c : RecordCell)
    (hf : h.fault = false) (hget : h.getCell a = some c) (hrc : c.rc > 0) :
    ∀ (rem idx : Nat), idx + rem = c.fields.length →
      projectAllFieldsAux h a rem idx = (h, c.fields.drop idx) := by
  intro rem
  induction rem with
  | zero =>
    intro idx hsum
    have hlen : c.fields.length ≤ idx := by omega
    simp [projectAllFieldsAux, List.drop_eq_nil_of_le hlen]
  | succ r ih =>
    intro idx hsum
    have hlt : idx < c.fields.length := by omega
    have hproj := projectField_live_ok h a idx c hf hget hrc hlt
    have hih := ih (idx + 1) (by omega)
    simp only [projectAllFieldsAux, hproj, hih]
    have hdrop : c.fields.drop idx = c.fields[idx] :: c.fields.drop (idx + 1) := by
      rw [List.drop_eq_getElem_cons hlt]
    rw [hdrop]

theorem projectAllFields_ok (h : Heap) (a : Addr) (c : RecordCell) (arity : Nat)
    (hf : h.fault = false) (hget : h.getCell a = some c) (hrc : c.rc > 0)
    (hlen : c.fields.length = arity) :
    projectAllFields h a arity = (h, c.fields) := by
  unfold projectAllFields
  have haux := projectAllFieldsAux_ok h a c hf hget hrc arity 0 (by omega)
  simpa using haux

/-- MAIN THEOREM 1 (Exact Field-Value & Register Preservation + 100% Heap/RC Elimination):
    For ANY eligible N-field record & loop-PHI program `prog` and ANY trip count `iters`:
      1. Every projected field at loop exit matches the N scalarized SSA vregs identically.
      2. Scalar register environments match identically.
      3. Neither boxed nor scalarized execution faults.
      4. Scalarized execution performs ZERO heap allocations, ZERO dups, ZERO drops,
         ZERO frees (`totalOps = 0`), eliminating 100% of the baseline's `≥ 3 * (iters + 1)`
         heap/RC operations (`allocs = iters + 1`, `frees = iters + 1`, `drops ≥ iters + 1`). -/
theorem sroa_record_phi_scalarize_sound (prog : SroaLoopProg) (iters : Nat)
    (he : checkSroaEligible prog = .eligible) :
    let boxed := execBoxedLoop prog iters
    let scalar := execScalarizedLoop prog iters
    boxed.finalFields = scalar.finalFields ∧
    boxed.regs = scalar.regs ∧
    boxed.fault = false ∧
    scalar.fault = false ∧
    boxed.escapedCnt = 0 ∧
    scalar.escapedCnt = 0 ∧
    scalar.stats = HeapStats.zero ∧
    scalar.stats.totalOps = 0 ∧
    boxed.stats.allocs = iters + 1 ∧
    boxed.stats.frees = iters + 1 ∧
    boxed.stats.drops ≥ iters + 1 ∧
    boxed.stats.totalOps ≥ 3 * (iters + 1) := by
  have hinv := eligible_implies_inv prog he
  have hdead0 : Heap.empty.allDead := by
    intro c hc
    cases hc
  have halloc0 := allocRecord_ok Heap.empty prog.initFields rfl
  rcases halloc0 with ⟨_, hbf0, hcell0, hesc0, hstats0⟩
  have hothers0 := allocRecord_allOthersDead Heap.empty prog.initFields rfl hdead0
  let initRes := Heap.empty.allocRecord prog.initFields
  have hloop := execIters_bisim prog hinv iters
    { heap := initRes.1, regs := [], recA := initRes.2 }
    { vregs := prog.initFields, regs := [], fault := false }
    hbf0 rfl rfl hcell0 hothers0 hesc0 hinv.initLen
  rcases hloop with ⟨hbfE, hsfE, hregsE, hlenE, hcellE, _, hescE,
    hallocE, hfreeE, hdropE⟩
  let stEnd := execBoxedIters prog iters { heap := initRes.1, regs := [], recA := initRes.2 }
  let scEnd := execScalarIters prog iters { vregs := prog.initFields, regs := [], fault := false }
  have hprojAll := projectAllFields_ok stEnd.heap stEnd.recA
    { rc := 1, fields := scEnd.vregs } prog.arity hbfE hcellE Nat.zero_lt_one hlenE
  have hdropF := rcDrop_live_eq1_ok stEnd.heap stEnd.recA
    { rc := 1, fields := scEnd.vregs } hbfE hcellE rfl
  rcases hdropF with ⟨hbfF, _, hescF, hstatsF⟩
  dsimp only [execBoxedLoop, execScalarizedLoop]
  change (projectAllFields stEnd.heap stEnd.recA prog.arity).2 = scEnd.vregs ∧
         stEnd.regs = scEnd.regs ∧
         ((projectAllFields stEnd.heap stEnd.recA prog.arity).1.rcDrop stEnd.recA).fault = false ∧
         scEnd.fault = false ∧
         ((projectAllFields stEnd.heap stEnd.recA prog.arity).1.rcDrop stEnd.recA).escapedRoots.length = 0 ∧
         0 = 0 ∧
         HeapStats.zero = HeapStats.zero ∧
         HeapStats.zero.totalOps = 0 ∧
         ((projectAllFields stEnd.heap stEnd.recA prog.arity).1.rcDrop stEnd.recA).stats.allocs = iters + 1 ∧
         ((projectAllFields stEnd.heap stEnd.recA prog.arity).1.rcDrop stEnd.recA).stats.frees = iters + 1 ∧
         ((projectAllFields stEnd.heap stEnd.recA prog.arity).1.rcDrop stEnd.recA).stats.drops ≥ iters + 1 ∧
         ((projectAllFields stEnd.heap stEnd.recA prog.arity).1.rcDrop stEnd.recA).stats.totalOps ≥ 3 * (iters + 1)
  rw [hprojAll]
  refine ⟨rfl, hregsE, hbfF, hsfE, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hescF, hescE]
    rfl
  · rw [hstatsF]
    dsimp
    rw [hallocE, hstats0]
    dsimp [Heap.empty]
    omega
  · rw [hstatsF]
    dsimp
    rw [hfreeE, hstats0]
    dsimp [Heap.empty]
    omega
  · rw [hstatsF]
    dsimp [stEnd]
    rw [hstats0] at hdropE
    dsimp [Heap.empty] at hdropE
    omega
  · unfold HeapStats.totalOps
    rw [hstatsF]
    dsimp [stEnd]
    rw [hallocE, hfreeE, hstats0]
    rw [hstats0] at hdropE
    dsimp [Heap.empty] at hdropE ⊢
    omega

/-- MAIN THEOREM 2 (Per-Field Pointwise Equivalence):
    For every valid field index `i < prog.arity`, the `i`-th field of the boxed record
    output equals the `i`-th scalarized SSA vreg identically. -/
theorem sroa_field_pointwise_eq (prog : SroaLoopProg) (iters : Nat) (i : FieldIdx)
    (he : checkSroaEligible prog = .eligible) :
    (execBoxedLoop prog iters).finalFields[i]? = (execScalarizedLoop prog iters).finalFields[i]? := by
  have h := (sroa_record_phi_scalarize_sound prog iters he).1
  rw [h]

/-- MAIN THEOREM 3 (Baseline Post-Exit Zero-Leak Conservation):
    After the final exit `rcDrop`, every record allocated during the boxed loop has `rc = 0`. -/
theorem boxed_loop_zero_leak (prog : SroaLoopProg) (iters : Nat)
    (he : checkSroaEligible prog = .eligible) :
    let initRes := Heap.empty.allocRecord prog.initFields
    let stEnd := execBoxedIters prog iters { heap := initRes.1, regs := [], recA := initRes.2 }
    let hProj := (projectAllFields stEnd.heap stEnd.recA prog.arity).1
    (hProj.rcDrop stEnd.recA).allDead := by
  have hinv := eligible_implies_inv prog he
  have hdead0 : Heap.empty.allDead := by
    intro c hc
    cases hc
  have halloc0 := allocRecord_ok Heap.empty prog.initFields rfl
  rcases halloc0 with ⟨_, hbf0, hcell0, hesc0, _⟩
  have hothers0 := allocRecord_allOthersDead Heap.empty prog.initFields rfl hdead0
  let initRes := Heap.empty.allocRecord prog.initFields
  have hloop := execIters_bisim prog hinv iters
    { heap := initRes.1, regs := [], recA := initRes.2 }
    { vregs := prog.initFields, regs := [], fault := false }
    hbf0 rfl rfl hcell0 hothers0 hesc0 hinv.initLen
  rcases hloop with ⟨hbfE, _, _, hlenE, hcellE, hothersE, _, _, _, _⟩
  let stEnd := execBoxedIters prog iters { heap := initRes.1, regs := [], recA := initRes.2 }
  let scEnd := execScalarIters prog iters { vregs := prog.initFields, regs := [], fault := false }
  have hprojAll := projectAllFields_ok stEnd.heap stEnd.recA
    { rc := 1, fields := scEnd.vregs } prog.arity hbfE hcellE Nat.zero_lt_one hlenE
  change ((projectAllFields stEnd.heap stEnd.recA prog.arity).1.rcDrop stEnd.recA).allDead
  rw [hprojAll]
  exact rcDrop_eq1_makes_allDead stEnd.heap stEnd.recA { rc := 1, fields := scEnd.vregs }
    hbfE hcellE rfl hothersE

/-- MAIN THEOREM 4 (Fail-Closed Compiler Dispatch Soundness):
    For EVERY program `prog` (whether eligible or rejected), `compileAndExec` preserves
    exact final fields, scalar registers, escaped-root count, and fault status. -/
theorem compileAndExec_sound (prog : SroaLoopProg) (iters : Nat) :
    let compiled := compileAndExec prog iters
    let boxed    := execBoxedLoop prog iters
    compiled.finalFields = boxed.finalFields ∧
    compiled.regs = boxed.regs ∧
    compiled.escapedCnt = boxed.escapedCnt ∧
    compiled.fault = boxed.fault := by
  unfold compileAndExec
  cases he : checkSroaEligible prog with
  | eligible =>
    have h := sroa_record_phi_scalarize_sound prog iters he
    rcases h with ⟨hf, hr, hbf, hsf, hbe, hse, _, _, _, _, _, _⟩
    exact ⟨hf.symm, hr.symm, by rw [hse, hbe], by rw [hsf, hbf]⟩
  | rejected _ =>
    exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Section 6: Multi-Block Diamond Record-PHI Scalarization Soundness -/

/-- A multi-block diamond CFG choosing between two N-field scalar record allocations
    (`thenFields` vs `elseFields`), merging at a record PHI, and projecting all N fields. -/
structure DiamondSroaProg where
  arity      : Nat
  thenFields : List ScalarVal
  elseFields : List ScalarVal
  joinOps    : List BodyOp
  deriving DecidableEq, Repr

/-- Boxed execution of a diamond record-PHI CFG. -/
def execBoxedDiamond (prog : DiamondSroaProg) (cond : Bool) : ExecOutcome :=
  let chosen := if cond then prog.thenFields else prog.elseFields
  let (h0, a0) := Heap.empty.allocRecord chosen
  let st1 := execBoxedOps { heap := h0, regs := [], recA := a0 } prog.joinOps
  let (hProj, finalFs) := projectAllFields st1.heap st1.recA prog.arity
  let hFinal := hProj.rcDrop st1.recA
  { finalFields := finalFs
    regs        := st1.regs
    stats       := hFinal.stats
    escapedCnt  := hFinal.escapedRoots.length
    fault       := hFinal.fault }

/-- Scalarized execution of a diamond record-PHI CFG: N independent scalar join PHIs
    selecting `thenFields[i]` vs `elseFields[i]` with zero heap allocations/RC ops. -/
def execScalarizedDiamond (prog : DiamondSroaProg) (cond : Bool) : ExecOutcome :=
  let chosen := if cond then prog.thenFields else prog.elseFields
  let st1 := execScalarOps { vregs := chosen, regs := [], fault := false } prog.joinOps
  { finalFields := st1.vregs
    regs        := st1.regs
    stats       := HeapStats.zero
    escapedCnt  := 0
    fault       := st1.fault }

/-- Eligibility check for diamond record-PHI scalarization. -/
def checkDiamondEligible (prog : DiamondSroaProg) : Bool :=
  prog.arity > 0 &&
  prog.thenFields.length == prog.arity &&
  prog.elseFields.length == prog.arity &&
  allProjectsInBounds prog.arity prog.joinOps &&
  hasNoEscape prog.joinOps &&
  hasNoAlias prog.joinOps &&
  bodyRcBalanced prog.joinOps

/-- MAIN THEOREM 5 (Diamond Multi-Block N-Field Record-PHI Scalarization Soundness):
    For any eligible N-field diamond CFG and any branch condition `cond : Bool`,
    splitting the join record PHI into N scalar PHIs preserves exact field values and
    register state while eliminating 100% of heap allocations and RC ops. -/
theorem diamond_phi_sroa_sound (prog : DiamondSroaProg) (cond : Bool)
    (he : checkDiamondEligible prog = true) :
    let boxed  := execBoxedDiamond prog cond
    let scalar := execScalarizedDiamond prog cond
    boxed.finalFields = scalar.finalFields ∧
    boxed.regs = scalar.regs ∧
    boxed.fault = false ∧
    scalar.fault = false ∧
    scalar.stats = HeapStats.zero ∧
    scalar.stats.totalOps = 0 ∧
    boxed.stats.allocs = 1 ∧
    boxed.stats.frees = 1 ∧
    boxed.stats.totalOps ≥ 3 := by
  unfold checkDiamondEligible at he
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
  rcases he with ⟨⟨⟨⟨⟨⟨_, hthenLen⟩, helseLen⟩, hib⟩, hne⟩, hna⟩, hrc⟩
  unfold bodyRcBalanced at hrc
  simp only [beq_iff_eq] at hrc
  let chosen := if cond then prog.thenFields else prog.elseFields
  have hchosenLen : chosen.length = prog.arity := by
    cases cond <;> simpa [chosen]
  have hdead0 : Heap.empty.allDead := by
    intro c hc
    cases hc
  have halloc0 := allocRecord_ok Heap.empty chosen rfl
  rcases halloc0 with ⟨_, hbf0, hcell0, hesc0, hstats0⟩
  have hothers0 := allocRecord_allOthersDead Heap.empty chosen rfl hdead0
  let initRes := Heap.empty.allocRecord chosen
  have hops := execOps_bisim prog.joinOps prog.arity 1 1
    { heap := initRes.1, regs := [], recA := initRes.2 }
    { vregs := chosen, regs := [], fault := false }
    (by decide) hbf0 rfl rfl hcell0 hothers0 hesc0 hchosenLen hib hne hna hrc
  rcases hops with ⟨hbf1, hsf1, hregs1, _, hvregs1, hcell1, _, _, halloc1, hfree1, hdrop1⟩
  let st1 := execBoxedOps { heap := initRes.1, regs := [], recA := initRes.2 } prog.joinOps
  let sc1 := execScalarOps { vregs := chosen, regs := [], fault := false } prog.joinOps
  have hlen1 : sc1.vregs.length = prog.arity := by
    rw [hvregs1]
    exact hchosenLen
  have hprojAll := projectAllFields_ok st1.heap st1.recA
    { rc := 1, fields := sc1.vregs } prog.arity hbf1 hcell1 Nat.zero_lt_one hlen1
  have hdropF := rcDrop_live_eq1_ok st1.heap st1.recA
    { rc := 1, fields := sc1.vregs } hbf1 hcell1 rfl
  rcases hdropF with ⟨hbfF, _, _, hstatsF⟩
  dsimp only [execBoxedDiamond, execScalarizedDiamond]
  change (projectAllFields st1.heap st1.recA prog.arity).2 = sc1.vregs ∧
         st1.regs = sc1.regs ∧
         ((projectAllFields st1.heap st1.recA prog.arity).1.rcDrop st1.recA).fault = false ∧
         sc1.fault = false ∧
         HeapStats.zero = HeapStats.zero ∧
         HeapStats.zero.totalOps = 0 ∧
         ((projectAllFields st1.heap st1.recA prog.arity).1.rcDrop st1.recA).stats.allocs = 1 ∧
         ((projectAllFields st1.heap st1.recA prog.arity).1.rcDrop st1.recA).stats.frees = 1 ∧
         ((projectAllFields st1.heap st1.recA prog.arity).1.rcDrop st1.recA).stats.totalOps ≥ 3
  rw [hprojAll]
  refine ⟨rfl, hregs1, hbfF, hsf1, rfl, rfl, ?_, ?_, ?_⟩
  · rw [hstatsF]
    dsimp
    rw [halloc1, hstats0]
    rfl
  · rw [hstatsF]
    dsimp
    rw [hfree1, hstats0]
    rfl
  · unfold HeapStats.totalOps
    rw [hstatsF]
    dsimp
    rw [halloc1, hfree1, hstats0]
    rw [hstats0] at hdrop1
    dsimp [Heap.empty] at hdrop1 ⊢
    omega

/-! ## Section 7: Negative-Control Counterexample Theorems (Necessity of Every Guard) -/

/-- Counterexample 1: Escaping record (`escapeRec`).
    If the `nonEscaping` guard is dropped, boxed execution records an escaped heap root
    (`escapedCnt = 1`, `frees = 0`, cell stays live for external reader), whereas blind
    scalarization produces `escapedCnt = 0` — observable semantic divergence.
    `checkSroaEligible` rejects with `.recordEscapes`, and `compileAndExec` fails closed. -/
def negEscapeProg : SroaLoopProg :=
  { arity      := 2
    initFields := [.i64 10, .i64 20]
    bodyOps    := [.project 0 0, .escapeRec]
    nextFields := [.reg 0, .constI64 20] }

theorem neg_control_escape_rejected :
    checkSroaEligible negEscapeProg = .rejected .recordEscapes := by
  decide

theorem neg_control_escape_breaks_soundness :
    (execBoxedLoop negEscapeProg 1).escapedCnt ≠ (execScalarizedLoop negEscapeProg 1).escapedCnt ∧
    (execBoxedLoop negEscapeProg 1).escapedCnt = 1 ∧
    (execScalarizedLoop negEscapeProg 1).escapedCnt = 0 := by
  decide

/-- Counterexample 2: Aliased record (`aliasRec`).
    If the `zeroAlias` guard is dropped, an external alias holds `rc = 2` on the record,
    so the loop's drop does not free it (`frees = 1` instead of `2` across 1 iteration,
    leaving a live aliased cell on the heap). `checkSroaEligible` rejects with `.recordAliased`. -/
def negAliasProg : SroaLoopProg :=
  { arity      := 2
    initFields := [.i64 7, .i64 9]
    bodyOps    := [.project 0 0, .aliasRec]
    nextFields := [.addI64 (.reg 0) (.constI64 1), .constI64 9] }

theorem neg_control_alias_rejected :
    checkSroaEligible negAliasProg = .rejected .recordAliased := by
  decide

theorem neg_control_alias_breaks_unique_free :
    (execBoxedLoop negAliasProg 1).stats.allocs = 2 ∧
    (execBoxedLoop negAliasProg 1).stats.frees = 1 ∧
    (execBoxedLoop negAliasProg 1).stats.allocs ≠ (execBoxedLoop negAliasProg 1).stats.frees := by
  decide

/-- Counterexample 3: Out-of-bounds field projection (`idx = 3` on a 2-field record).
    `checkSroaEligible` rejects with `.oobFieldProjection`, and both boxed and
    `compileAndExec` faithfully report `fault = true`. -/
def negOobProg : SroaLoopProg :=
  { arity      := 2
    initFields := [.i64 1, .i64 2]
    bodyOps    := [.project 0 3]
    nextFields := [.reg 0, .constI64 2] }

theorem neg_control_oob_rejected :
    checkSroaEligible negOobProg = .rejected .oobFieldProjection := by
  decide

theorem neg_control_oob_faults_and_fails_closed :
    (execBoxedLoop negOobProg 1).fault = true ∧
    (compileAndExec negOobProg 1).fault = true := by
  decide

/-- Counterexample 4: Latch arity mismatch (`nextFields.length = 1` on a 2-field record).
    If `nextArityMismatch` is dropped, iteration 1 allocates a 1-field record; exit
    projection of field 1 faults in boxed execution (`fault = true`), whereas blind
    scalarization returns a 1-element list with `fault = false` — direct soundness failure! -/
def negNextArityProg : SroaLoopProg :=
  { arity      := 2
    initFields := [.i64 5, .i64 6]
    bodyOps    := [.project 0 0]
    nextFields := [.addI64 (.reg 0) (.constI64 1)] }

theorem neg_control_next_arity_rejected :
    checkSroaEligible negNextArityProg = .rejected .nextArityMismatch := by
  decide

theorem neg_control_next_arity_breaks_soundness :
    (execBoxedLoop negNextArityProg 1).fault = true ∧
    (execScalarizedLoop negNextArityProg 1).fault = false ∧
    (execBoxedLoop negNextArityProg 1).fault ≠ (execScalarizedLoop negNextArityProg 1).fault := by
  decide

/-- Counterexample 5: Unbalanced body RC (premature `rcDropRec` on a unique `rc = 1` record).
    If `bodyRcBalanced` is dropped, boxed execution faults (use-after-free on subsequent
    projection / latch drop), whereas blind scalarization silently erases `rcDropRec` and
    succeeds with `fault = false` — direct soundness failure! -/
def negUnbalancedRcProg : SroaLoopProg :=
  { arity      := 2
    initFields := [.i64 3, .i64 4]
    bodyOps    := [.rcDropRec, .project 0 0]
    nextFields := [.reg 0, .constI64 4] }

theorem neg_control_unbalanced_rc_rejected :
    checkSroaEligible negUnbalancedRcProg = .rejected .unbalancedBodyRc := by
  decide

theorem neg_control_unbalanced_rc_breaks_soundness :
    (execBoxedLoop negUnbalancedRcProg 1).fault = true ∧
    (execScalarizedLoop negUnbalancedRcProg 1).fault = false ∧
    (execBoxedLoop negUnbalancedRcProg 1).fault ≠ (execScalarizedLoop negUnbalancedRcProg 1).fault := by
  decide

/-! ## Section 8: Kernel-Checked Executable Positive Witnesses (`by decide`) -/

/-- Positive Witness 1 (N = 2): Fibonacci-pair 2-field scalar record loop `(a, b) ↦ (b, a + b)`. -/
def fibPairProg : SroaLoopProg :=
  { arity      := 2
    initFields := [.i64 0, .i64 1]
    bodyOps    := [.project 0 0, .project 1 1, .rcDupRec, .rcDropRec]
    nextFields := [.reg 1, .addI64 (.reg 0) (.reg 1)] }

theorem witness_fibPair_eligible :
    checkSroaEligible fibPairProg = .eligible := by
  decide

theorem witness_fibPair_6_exact_and_zero_rc :
    let boxed  := execBoxedLoop fibPairProg 6
    let scalar := execScalarizedLoop fibPairProg 6
    boxed.finalFields = [.i64 8, .i64 13] ∧
    scalar.finalFields = [.i64 8, .i64 13] ∧
    boxed.fault = false ∧
    scalar.fault = false ∧
    boxed.stats = { allocs := 7, dups := 6, drops := 13, frees := 7 } ∧
    boxed.stats.totalOps = 33 ∧
    scalar.stats = HeapStats.zero ∧
    scalar.stats.totalOps = 0 := by
  decide

/-- Positive Witness 2 (N = 3): 3-field affine state `(x, y, acc) ↦ (x + 1, y + 2, acc + x * y)`. -/
def affine3Prog : SroaLoopProg :=
  { arity      := 3
    initFields := [.i64 1, .i64 2, .i64 0]
    bodyOps    :=
      [ .project 0 0
      , .project 1 1
      , .project 2 2
      , .scalarCompute 3 (.mulI64 (.reg 0) (.reg 1)) ]
    nextFields :=
      [ .addI64 (.reg 0) (.constI64 1)
      , .addI64 (.reg 1) (.constI64 2)
      , .addI64 (.reg 2) (.reg 3) ] }

theorem witness_affine3_eligible :
    checkSroaEligible affine3Prog = .eligible := by
  decide

theorem witness_affine3_4_exact_and_zero_rc :
    let boxed  := execBoxedLoop affine3Prog 4
    let scalar := execScalarizedLoop affine3Prog 4
    boxed.finalFields = [.i64 5, .i64 10, .i64 60] ∧
    scalar.finalFields = [.i64 5, .i64 10, .i64 60] ∧
    boxed.stats = { allocs := 5, dups := 0, drops := 5, frees := 5 } ∧
    boxed.stats.totalOps = 15 ∧
    scalar.stats = HeapStats.zero ∧
    scalar.stats.totalOps = 0 := by
  decide

/-- Positive Witness 3 (N = 5): 5-field mixed-scalar record `(px, vx, py, vy, active)`. -/
def particle5Prog : SroaLoopProg :=
  { arity      := 5
    initFields := [.i64 0, .i64 3, .i64 10, .i64 (-2), .boolV true]
    bodyOps    :=
      [ .project 0 0
      , .project 1 1
      , .project 2 2
      , .project 3 3
      , .project 4 4 ]
    nextFields :=
      [ .addI64 (.reg 0) (.reg 1)
      , .reg 1
      , .addI64 (.reg 2) (.reg 3)
      , .reg 3
      , .ltI64 (.constI64 0) (.addI64 (.reg 2) (.reg 3)) ] }

theorem witness_particle5_eligible :
    checkSroaEligible particle5Prog = .eligible := by
  decide

theorem witness_particle5_3_exact_and_zero_rc :
    let boxed  := execBoxedLoop particle5Prog 3
    let scalar := execScalarizedLoop particle5Prog 3
    boxed.finalFields = [.i64 9, .i64 3, .i64 4, .i64 (-2), .boolV true] ∧
    scalar.finalFields = [.i64 9, .i64 3, .i64 4, .i64 (-2), .boolV true] ∧
    boxed.stats.allocs = 4 ∧
    boxed.stats.frees = 4 ∧
    scalar.stats.totalOps = 0 := by
  decide

/-- Positive Witness 4 (N = 4): Diamond multi-block 4-field record-PHI scalarization. -/
def diamond4Prog : DiamondSroaProg :=
  { arity      := 4
    thenFields := [.i64 100, .i64 200, .u64 3, .boolV true]
    elseFields := [.i64 10, .i64 20, .u64 9, .boolV false]
    joinOps    := [.project 0 0, .project 1 1, .scalarCompute 2 (.addI64 (.reg 0) (.reg 1))] }

theorem witness_diamond4_both_branches :
    checkDiamondEligible diamond4Prog = true ∧
    (execBoxedDiamond diamond4Prog true).finalFields =
      (execScalarizedDiamond diamond4Prog true).finalFields ∧
    (execBoxedDiamond diamond4Prog true).regs =
      (execScalarizedDiamond diamond4Prog true).regs ∧
    (execScalarizedDiamond diamond4Prog true).stats.totalOps = 0 ∧
    (execBoxedDiamond diamond4Prog false).finalFields =
      (execScalarizedDiamond diamond4Prog false).finalFields ∧
    (execBoxedDiamond diamond4Prog false).regs =
      (execScalarizedDiamond diamond4Prog false).regs ∧
    (execScalarizedDiamond diamond4Prog false).stats.totalOps = 0 := by
  decide

end ZedVerify.OptZeroAliasSroaRecordScalarizeSound
