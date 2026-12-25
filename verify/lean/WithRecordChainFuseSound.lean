/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Consecutive Record `with { ... }` Update Chain Fusion into Single Allocation
  or Unique In-Place Overwrite (Last-Write-Wins, Untouched-Field Preservation,
  and Exact Overwritten RC Child Drop Conservation)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/WithRecordChainFuseSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `noncomputable`, zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Field Algebra, Record Layouts, Last-Write-Wins & Shadowed-Write Partition
      - `SlotVal`, `RecordLayout`, `FieldUpdate`, `UpdateChain`, `RecFields`
      - `applyUpdate`, `applyChain`, `hasField`, `lastWrite`, `fuseChain`, `shadowedUpdates`
      - `applyChain_eq_lastWrite`, `applyChain_untouched_preserved`, `applyChain_last_write_wins`
      - `fuseChain_noDupFields`, `fuseChain_length_le`, `fuseChain_lastWrite_eq`
      - `applyChain_fuseChain_eq`, `fuseChain_idempotent`
      - `countRcPtrUpdates_partition` (exact multiset partition into final + shadowed writes)

    Part 2 — Reference-Counted Heap Model, RC-Delta Ledger & Operational Semantics
      - `HeapObj`, `Heap`, `HeapWF`, `rcOf`, `modifyRc`, `incRc`, `decRc`, `incSlot`, `decSlot`
      - `RcDelta` signed accounting and `applyDelta` / `deltaAdd` algebra
      - Single-step `recordWithStep` (unique in-place `rc = 1` vs shared COW `rc ≥ 2`)
      - Unfused chain execution (`execUnfusedChain`) and naive always-COW (`execNaiveCowChain`)
      - Fused single-step execution (`execFusedUnique`, `execFusedShared`, `execFusedChain`)

    Part 3 — Exact RC-Balance Conservation & Main Chain-Fusion Soundness Theorems
      - Exact per-address RC-delta equivalence:
        `unfusedUniqueDelta_eq_fusedUniqueDelta`, `unfusedSharedDelta_eq_fusedSharedDelta`
      - Exact heap & result equivalence under adequate RC:
        `fusedUnique_heap_eq_unfused`, `fusedShared_heap_eq_unfused`, `fusedChain_sound`
      - Global Perceus RC-balance conservation (`rc_balance_conservation_unique`,
        `rc_balance_conservation_shared`)

    Part 4 — SSA / CFG IR Operational Semantics, Linear Single-Use Chain Pass & Simulation
      - SSA IR (`Reg`, `Instr`, `Block`, `Cfg`, `Env`, `MachineState`)
      - Inductive big-step semantics (`EvalInstr`, `EvalBlock`, `EvalCfg`)
      - Compiler fusion pass (`fuseBlock`, `fuseCfg`) with single-use & non-aliasing checks
      - `fuseBlock_sound` and `fuseCfg_sound` preserving observable live-out state

    Part 5 — Allocation & RC-Traffic Cost Bounds (Monotonicity & Zero-Waste Guarantee)
      - `allocCount`, `rcOpCount` for naive COW, unfused dynamic, and fused chains
      - Zero allocation on unique chains, single allocation on shared chains,
        and exact elimination of redundant intermediate `inc`/`dec` pairs

    Part 6 — Concrete Decidable Negative-Control Counterexample Theorems (`¬ ...`)
      - Omitting shadowed RC child drop leaks
      - Omitting original overwritten RC child drop leaks
      - Double-dropping overwritten original field underflows RC
      - First-write-wins breaks last-write-wins field semantics
      - In-place overwrite on shared (`rc = 2`) record corrupts aliased observer
      - Fusing across a live intermediate register breaks observer `recordGet`
      - Incrementing an updated field during fused shared copy leaks RC
      - Dropping a non-RC scalar field violates RC-mask discipline

    Part 7 — Executable Kernel-Checked Witnesses & Zero-Trust Axiom Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/WithRecordChainFuseSound.lean
-/

namespace ZedVerify.WithRecordChainFuseSound

/-! ============================================================================
    Part 1: Field Algebra, Record Layouts, Last-Write-Wins & Shadowed Partition
    ============================================================================ -/

/-- Zero-based field index inside a record layout. -/
abbrev FieldIdx := Nat

/-- Heap object address. -/
abbrev Addr := Nat

/-- Runtime value stored in a record slot. -/
inductive SlotVal where
  | scalar (n : Int)
  | rcPtr (a : Addr)
  | nullPtr
  deriving DecidableEq, Repr

/-- Extract the referenced heap address if this slot holds a non-null RC pointer. -/
def SlotVal.asRcPtr : SlotVal → Option Addr
  | .rcPtr a => some a
  | .scalar _ => none
  | .nullPtr => none

/-- Static record layout: field count and 1-bit-per-field RC-pointer mask. -/
structure RecordLayout where
  numFields : Nat
  rcMask : Nat
  deriving DecidableEq, Repr

/-- Whether field `f` is within bounds of layout `L`. -/
def RecordLayout.validField (L : RecordLayout) (f : FieldIdx) : Prop :=
  f < L.numFields

/-- Decidable check whether field `f` is RC-managed according to `L.rcMask`. -/
def RecordLayout.isRcField (L : RecordLayout) (f : FieldIdx) : Bool :=
  L.rcMask.testBit f

/-- A single field assignment `f = val` in a record `with { ... }` update. -/
structure FieldUpdate where
  field : FieldIdx
  val : SlotVal
  deriving DecidableEq, Repr

/-- A consecutive chain of record `with` updates applied left-to-right. -/
abbrev UpdateChain := List FieldUpdate

/-- Functional map from field indices to slot values. -/
abbrev RecFields := FieldIdx → SlotVal

/-- Apply one field update to a functional record state. -/
def applyUpdate (fields : RecFields) (u : FieldUpdate) : RecFields :=
  fun f => if f == u.field then u.val else fields f

/-- Apply a chain of field updates left-to-right. -/
def applyChain (fields : RecFields) (us : UpdateChain) : RecFields :=
  us.foldl applyUpdate fields

/-- Whether field `f` is targeted by at least one update in `us`. -/
def hasField (us : UpdateChain) (f : FieldIdx) : Bool :=
  us.any (fun u => u.field == f)

/-- Returns the final (rightmost / last-write-wins) value written to field `f`, if any. -/
def lastWrite : UpdateChain → FieldIdx → Option SlotVal
  | [], _ => none
  | u :: rest, f =>
    match lastWrite rest f with
    | some v => some v
    | none => if f == u.field then some u.val else none

/--
  Fuse an update chain by retaining only the final write to each distinct field
  (preserving rightmost-occurrence order). Earlier writes to the same field are
  eliminated from the fused write list and tracked by `shadowedUpdates`.
-/
def fuseChain : UpdateChain → UpdateChain
  | [] => []
  | u :: rest =>
    if hasField rest u.field then fuseChain rest else u :: fuseChain rest

/--
  Collects all intermediate writes in `us` that are shadowed (overwritten) by a
  later write to the same field. Each such write's RC value must still be dropped
  when fusing the chain so no RC child is leaked.
-/
def shadowedUpdates : UpdateChain → UpdateChain
  | [] => []
  | u :: rest =>
    if hasField rest u.field then u :: shadowedUpdates rest else shadowedUpdates rest

/-- Predicate asserting that no two updates in `us` target the same field. -/
inductive NoDupFields : UpdateChain → Prop where
  | nil : NoDupFields []
  | cons {u : FieldUpdate} {rest : UpdateChain} :
      hasField rest u.field = false → NoDupFields rest → NoDupFields (u :: rest)

/-- All updates in `us` target valid in-bounds fields of layout `L`. -/
def ChainInBounds (L : RecordLayout) (us : UpdateChain) : Prop :=
  ∀ u ∈ us, L.validField u.field

/-! ### Basic Lemmas for `hasField`, `lastWrite`, and `applyChain` -/

@[simp]
theorem hasField_nil (f : FieldIdx) : hasField [] f = false := rfl

theorem hasField_cons (u : FieldUpdate) (rest : UpdateChain) (f : FieldIdx) :
    hasField (u :: rest) f = ((u.field == f) || hasField rest f) := rfl

theorem hasField_append (us1 us2 : UpdateChain) (f : FieldIdx) :
    hasField (us1 ++ us2) f = (hasField us1 f || hasField us2 f) := by
  induction us1 with
  | nil => simp [hasField]
  | cons u rest ih =>
    simp [hasField_cons, ih, Bool.or_assoc]

theorem hasField_eq_true_iff (us : UpdateChain) (f : FieldIdx) :
    hasField us f = true ↔ ∃ u ∈ us, u.field = f := by
  induction us with
  | nil => simp [hasField]
  | cons u rest ih =>
    simp [hasField_cons, ih]

theorem hasField_eq_false_iff (us : UpdateChain) (f : FieldIdx) :
    hasField us f = false ↔ ∀ u ∈ us, u.field ≠ f := by
  induction us with
  | nil => simp [hasField]
  | cons u rest ih =>
    simp [hasField_cons, ih]

theorem lastWrite_none_iff (us : UpdateChain) (f : FieldIdx) :
    lastWrite us f = none ↔ hasField us f = false := by
  induction us with
  | nil => simp [lastWrite, hasField]
  | cons u rest ih =>
    simp only [lastWrite, hasField_cons]
    cases h : lastWrite rest f with
    | some v =>
      have hne : hasField rest f ≠ false := by
        intro hf
        rw [ih.mpr hf] at h
        cases h
      cases hfr : hasField rest f
      · exact absurd hfr hne
      · simp
    | none =>
      have hfr : hasField rest f = false := ih.mp h
      rw [hfr]
      by_cases hEq : f = u.field
      · subst hEq
        simp
      · have h1 : (f == u.field) = false := beq_false_of_ne hEq
        have h2 : (u.field == f) = false := beq_false_of_ne (Ne.symm hEq)
        simp [h1, h2]

theorem lastWrite_isSome_iff (us : UpdateChain) (f : FieldIdx) :
    (lastWrite us f).isSome = hasField us f := by
  cases h : lastWrite us f with
  | none =>
    have hf := (lastWrite_none_iff us f).mp h
    simp [hf]
  | some v =>
    cases hf : hasField us f with
    | true => rfl
    | false =>
      have hn := (lastWrite_none_iff us f).mpr hf
      rw [hn] at h
      cases h

@[simp]
theorem applyChain_nil (fields : RecFields) :
    applyChain fields [] = fields := rfl

theorem applyChain_cons (fields : RecFields) (u : FieldUpdate) (rest : UpdateChain) :
    applyChain fields (u :: rest) = applyChain (applyUpdate fields u) rest := rfl

theorem applyChain_append (fields : RecFields) (us1 us2 : UpdateChain) :
    applyChain fields (us1 ++ us2) = applyChain (applyChain fields us1) us2 := by
  unfold applyChain
  exact List.foldl_append

/--
  Core Last-Write-Wins Characterization:
  Evaluating a chain `us` on `fields` at field `f` returns `lastWrite us f` if `f`
  was written anywhere in `us`, and otherwise preserves `fields f` untouched.
-/
theorem applyChain_eq_lastWrite (fields : RecFields) (us : UpdateChain) (f : FieldIdx) :
    applyChain fields us f =
      match lastWrite us f with
      | some v => v
      | none => fields f := by
  induction us generalizing fields with
  | nil => rfl
  | cons u rest ih =>
    rw [applyChain_cons, ih]
    simp only [lastWrite]
    cases h : lastWrite rest f with
    | some v => rfl
    | none =>
      simp only [applyUpdate]
      by_cases hEq : f = u.field
      · subst hEq; simp
      · have hne : (f == u.field) = false := beq_false_of_ne hEq
        simp [hne]

/-- Untouched-field preservation: any field absent from `us` is unchanged. -/
theorem applyChain_untouched_preserved (fields : RecFields) (us : UpdateChain) (f : FieldIdx)
    (h : hasField us f = false) :
    applyChain fields us f = fields f := by
  rw [applyChain_eq_lastWrite, (lastWrite_none_iff us f).mpr h]

/-- Last-write-wins: if `u` is not overwritten by `rest`, `u.val` wins at `u.field`. -/
theorem applyChain_last_write_wins (fields : RecFields) (u : FieldUpdate) (rest : UpdateChain)
    (h : hasField rest u.field = false) :
    applyChain fields (u :: rest) u.field = u.val := by
  rw [applyChain_eq_lastWrite]
  simp only [lastWrite, (lastWrite_none_iff rest u.field).mpr h, beq_self_eq_true, ↓reduceIte]

/-! ### Fusion Algebra: `fuseChain` & `shadowedUpdates` -/

theorem fuseChain_hasField_eq (us : UpdateChain) (f : FieldIdx) :
    hasField (fuseChain us) f = hasField us f := by
  induction us with
  | nil => rfl
  | cons u rest ih =>
    simp only [fuseChain, hasField_cons]
    cases h : hasField rest u.field with
    | true =>
      simp only [↓reduceIte, ih]
      by_cases hEq : u.field = f
      · rw [hEq] at h; rw [hEq]; simp [h]
      · have hne : (u.field == f) = false := beq_false_of_ne hEq
        simp [hne]
    | false =>
      simp [hasField_cons, ih]

theorem fuseChain_noDupFields (us : UpdateChain) : NoDupFields (fuseChain us) := by
  induction us with
  | nil => exact NoDupFields.nil
  | cons u rest ih =>
    simp only [fuseChain]
    cases h : hasField rest u.field with
    | true => exact ih
    | false =>
      apply NoDupFields.cons
      · rw [fuseChain_hasField_eq]; exact h
      · exact ih

theorem fuseChain_length_le (us : UpdateChain) : (fuseChain us).length ≤ us.length := by
  induction us with
  | nil => exact Nat.le_refl 0
  | cons u rest ih =>
    simp only [fuseChain, List.length_cons]
    cases hasField rest u.field <;> simp <;> omega

theorem fuseChain_shadowed_length (us : UpdateChain) :
    (fuseChain us).length + (shadowedUpdates us).length = us.length := by
  induction us with
  | nil => rfl
  | cons u rest ih =>
    simp only [fuseChain, shadowedUpdates, List.length_cons]
    cases hasField rest u.field <;> simp <;> omega

theorem fuseChain_lastWrite_eq (us : UpdateChain) (f : FieldIdx) :
    lastWrite (fuseChain us) f = lastWrite us f := by
  induction us with
  | nil => rfl
  | cons u rest ih =>
    simp only [fuseChain, lastWrite]
    cases h : hasField rest u.field with
    | true =>
      simp only [↓reduceIte, ih]
      cases hr : lastWrite rest f with
      | some v => rfl
      | none =>
        have hfr : hasField rest f = false := (lastWrite_none_iff rest f).mp hr
        have hne : f ≠ u.field := by
          intro hEq
          rw [hEq] at hfr
          rw [hfr] at h
          cases h
        simp [beq_false_of_ne hne]
    | false =>
      simp [lastWrite, ih]

/-- Main Functional Equivalence: fusing a chain preserves exact record field semantics. -/
theorem applyChain_fuseChain_eq (fields : RecFields) (us : UpdateChain) :
    applyChain fields (fuseChain us) = applyChain fields us := by
  funext f
  rw [applyChain_eq_lastWrite, applyChain_eq_lastWrite, fuseChain_lastWrite_eq]

/-- Idempotence of `fuseChain`: fusing an already-fused chain is the identity. -/
theorem fuseChain_of_noDup {us : UpdateChain} (h : NoDupFields us) :
    fuseChain us = us := by
  induction h with
  | nil => rfl
  | @cons u rest hnot _ ih =>
    simp [fuseChain, hnot, ih]

theorem fuseChain_idempotent (us : UpdateChain) :
    fuseChain (fuseChain us) = fuseChain us :=
  fuseChain_of_noDup (fuseChain_noDupFields us)

theorem fuseChain_mem_imp_mem {us : UpdateChain} {u : FieldUpdate}
    (h : u ∈ fuseChain us) : u ∈ us := by
  induction us with
  | nil => simp [fuseChain] at h
  | cons x rest ih =>
    simp only [fuseChain] at h
    cases hx : hasField rest x.field with
    | true =>
      rw [hx] at h
      exact List.mem_cons_of_mem x (ih h)
    | false =>
      rw [hx] at h
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (ih hmem)

theorem shadowedUpdates_mem_imp_mem {us : UpdateChain} {u : FieldUpdate}
    (h : u ∈ shadowedUpdates us) : u ∈ us := by
  induction us with
  | nil => simp [shadowedUpdates] at h
  | cons x rest ih =>
    simp only [shadowedUpdates] at h
    cases hx : hasField rest x.field with
    | true =>
      rw [hx] at h
      simp only [↓reduceIte, List.mem_cons] at h
      rcases h with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (ih hmem)
    | false =>
      rw [hx] at h
      exact List.mem_cons_of_mem x (ih h)

theorem fuseChain_inBounds {L : RecordLayout} {us : UpdateChain}
    (h : ChainInBounds L us) : ChainInBounds L (fuseChain us) :=
  fun _ hu => h _ (fuseChain_mem_imp_mem hu)

/--
  Count how many updates in `us` carry an RC pointer to address `p` in an RC-managed
  field of layout `L`.
-/
def countRcPtrUpdates (L : RecordLayout) (p : Addr) : UpdateChain → Nat
  | [] => 0
  | u :: rest =>
    (if L.isRcField u.field && (u.val == .rcPtr p) then 1 else 0) +
      countRcPtrUpdates L p rest

/--
  Exact Multiset Partition Theorem:
  Every RC-managed pointer occurrence in `us` appears either in `fuseChain us`
  (surviving into the final record) or in `shadowedUpdates us` (dropped during fusion),
  with exact count conservation.
-/
theorem countRcPtrUpdates_partition (L : RecordLayout) (p : Addr) (us : UpdateChain) :
    countRcPtrUpdates L p us =
      countRcPtrUpdates L p (fuseChain us) + countRcPtrUpdates L p (shadowedUpdates us) := by
  induction us with
  | nil => rfl
  | cons u rest ih =>
    simp only [countRcPtrUpdates, fuseChain, shadowedUpdates]
    cases hasField rest u.field <;> simp [countRcPtrUpdates] <;> omega

/-! ============================================================================
    Part 2: Reference-Counted Heap Model, RC-Delta Ledger & Operational Semantics
    ============================================================================ -/

/-- A heap-allocated record box with reference count, static layout, and field slots. -/
structure HeapObj where
  rc : Nat
  layout : RecordLayout
  fields : RecFields

/-- Heap state with monotonically growing allocator counter `nextAddr`. -/
structure Heap where
  nextAddr : Addr
  objs : Addr → Option HeapObj

/-- Look up the reference count of address `a` (`0` if unallocated). -/
def Heap.rcOf (H : Heap) (a : Addr) : Nat :=
  match H.objs a with
  | some obj => obj.rc
  | none => 0

/-- Heap well-formedness: every allocated address lies strictly below `nextAddr`. -/
def HeapWF (H : Heap) : Prop :=
  ∀ a, (H.objs a).isSome → a < H.nextAddr

/-- Apply a signed integer delta to the reference count of an existing object at `a`. -/
def Heap.modifyRc (H : Heap) (a : Addr) (delta : Int) : Heap :=
  { H with
    objs := fun x =>
      if x == a then
        match H.objs a with
        | some obj => some { obj with rc := Int.toNat ((obj.rc : Int) + delta) }
        | none => none
      else H.objs x }

/-- Increment the reference count of `a` by 1. -/
def Heap.incRc (H : Heap) (a : Addr) : Heap := H.modifyRc a 1

/-- Decrement the reference count of `a` by 1 (saturating at 0 in `Nat`). -/
def Heap.decRc (H : Heap) (a : Addr) : Heap := H.modifyRc a (-1)

/-- Increment the RC child in `v` iff field `f` is RC-managed in layout `L`. -/
def incSlot (H : Heap) (L : RecordLayout) (f : FieldIdx) (v : SlotVal) : Heap :=
  if L.isRcField f then
    match v with
    | .rcPtr a => H.incRc a
    | _ => H
  else H

/-- Decrement (drop) the RC child in `v` iff field `f` is RC-managed in layout `L`. -/
def decSlot (H : Heap) (L : RecordLayout) (f : FieldIdx) (v : SlotVal) : Heap :=
  if L.isRcField f then
    match v with
    | .rcPtr a => H.decRc a
    | _ => H
  else H

/-- Write a single field `f := v` in place into the object at `a`. -/
def Heap.writeField (H : Heap) (a : Addr) (f : FieldIdx) (v : SlotVal) : Heap :=
  { H with
    objs := fun x =>
      if x == a then
        match H.objs a with
        | some obj => some { obj with fields := applyUpdate obj.fields { field := f, val := v } }
        | none => none
      else H.objs x }

/-- Write an entire functional field table into the object at `a`. -/
def Heap.writeFields (H : Heap) (a : Addr) (fs : RecFields) : Heap :=
  { H with
    objs := fun x =>
      if x == a then
        match H.objs a with
        | some obj => some { obj with fields := fs }
        | none => none
      else H.objs x }

/-- Allocate a fresh record object at `H.nextAddr` with `rc = 1`. -/
def Heap.allocObj (H : Heap) (L : RecordLayout) (fs : RecFields) : Addr × Heap :=
  let a := H.nextAddr
  (a, { nextAddr := a + 1
        objs := fun x => if x == a then some { rc := 1, layout := L, fields := fs } else H.objs x })

/-- Increment RC for every field `f ∈ [0, n)` satisfying predicate `pred f`. -/
def incFieldsRange (H : Heap) (L : RecordLayout) (fs : RecFields)
    (pred : FieldIdx → Bool) : Nat → Heap
  | 0 => H
  | n + 1 =>
    let H1 := incFieldsRange H L fs pred n
    if pred n then incSlot H1 L n (fs n) else H1

/-- Drop (decrement RC) for every update's value in a list `us`. -/
def dropUpdates (H : Heap) (L : RecordLayout) : UpdateChain → Heap
  | [] => H
  | u :: rest => dropUpdates (decSlot H L u.field u.val) L rest

/-- Drop (decrement RC) for the original values `fs u.field` of each update in `us`. -/
def dropOriginalsFor (H : Heap) (L : RecordLayout) (fs : RecFields) : UpdateChain → Heap
  | [] => H
  | u :: rest => dropOriginalsFor (decSlot H L u.field (fs u.field)) L fs rest

/-! ### Signed RC-Delta Ledger (`RcDelta := Addr → Int`) -/

/-- Net signed reference-count change per heap address. -/
abbrev RcDelta := Addr → Int

/-- Zero RC delta everywhere. -/
def deltaZero : RcDelta := fun _ => 0

/-- Single-address delta `+d` at address `a`. -/
def deltaSingle (a : Addr) (d : Int) : RcDelta :=
  fun x => if x == a then d else 0

/-- Pointwise sum of two RC deltas. -/
def deltaAdd (d1 d2 : RcDelta) : RcDelta :=
  fun x => d1 x + d2 x

/-- Apply a whole-heap `RcDelta` pointwise to every allocated object's refcount. -/
def Heap.applyDelta (H : Heap) (d : RcDelta) : Heap :=
  { H with
    objs := fun x =>
      match H.objs x with
      | some obj => some { obj with rc := Int.toNat ((obj.rc : Int) + d x) }
      | none => none }

/-- RC delta of `incSlot L f v` (+1 if `f` is RC-managed and `v = rcPtr a`). -/
def incSlotDelta (L : RecordLayout) (f : FieldIdx) (v : SlotVal) : RcDelta :=
  if L.isRcField f then
    match v with
    | .rcPtr a => deltaSingle a 1
    | _ => deltaZero
  else deltaZero

/-- RC delta of `decSlot L f v` (-1 if `f` is RC-managed and `v = rcPtr a`). -/
def decSlotDelta (L : RecordLayout) (f : FieldIdx) (v : SlotVal) : RcDelta :=
  if L.isRcField f then
    match v with
    | .rcPtr a => deltaSingle a (-1)
    | _ => deltaZero
  else deltaZero

theorem incSlotDelta_add_decSlotDelta (L : RecordLayout) (f : FieldIdx) (v : SlotVal) (p : Addr) :
    incSlotDelta L f v p + decSlotDelta L f v p = 0 := by
  unfold incSlotDelta decSlotDelta
  cases L.isRcField f <;> simp [deltaZero]
  cases v with
  | scalar _ => simp [deltaZero]
  | nullPtr => simp [deltaZero]
  | rcPtr a =>
    unfold deltaSingle
    by_cases h : p = a
    · subst h; simp
    · simp [beq_false_of_ne h]

/-- RC delta of `incFieldsRange L fs pred n`. -/
def incFieldsRangeDelta (L : RecordLayout) (fs : RecFields)
    (pred : FieldIdx → Bool) : Nat → RcDelta
  | 0 => deltaZero
  | n + 1 =>
    let d1 := incFieldsRangeDelta L fs pred n
    if pred n then deltaAdd d1 (incSlotDelta L n (fs n)) else d1

/-- RC delta of `dropUpdates L us`. -/
def dropUpdatesDelta (L : RecordLayout) : UpdateChain → RcDelta
  | [] => deltaZero
  | u :: rest => deltaAdd (decSlotDelta L u.field u.val) (dropUpdatesDelta L rest)

/-- RC delta of `dropOriginalsFor L fs us`. -/
def dropOriginalsDelta (L : RecordLayout) (fs : RecFields) : UpdateChain → RcDelta
  | [] => deltaZero
  | u :: rest => deltaAdd (decSlotDelta L u.field (fs u.field)) (dropOriginalsDelta L fs rest)

/--
  Exact RC-delta of executing `us` sequentially in-place on a unique (`rc = 1`) record
  starting with field table `fs`: at each step `u`, the currently stored value `fs u.field`
  is dropped and replaced by `u.val`.
-/
def unfusedUniqueDelta (L : RecordLayout) : RecFields → UpdateChain → RcDelta
  | _, [] => deltaZero
  | fs, u :: rest =>
    deltaAdd (decSlotDelta L u.field (fs u.field))
      (unfusedUniqueDelta L (applyUpdate fs u) rest)

/--
  Exact RC-delta of fused unique in-place execution:
  drops each original overwritten field (those in `fuseChain us`) exactly once,
  plus drops every shadowed intermediate write in `shadowedUpdates us` exactly once.
-/
def fusedUniqueDelta (L : RecordLayout) (fs : RecFields) (us : UpdateChain) : RcDelta :=
  deltaAdd (dropOriginalsDelta L fs (fuseChain us)) (dropUpdatesDelta L (shadowedUpdates us))

/--
  Exact RC-delta of executing a non-empty chain `u0 :: rest` starting from a shared
  record (`rc ≥ 2`) at `baseAddr` with field table `fs`:
  - Step 1 (COW): `inc` every field `f < L.numFields` with `f ≠ u0.field`, `dec` `baseAddr`.
  - Steps `rest` (unique on the freshly allocated copy): drop each overwritten field in `rest`.
-/
def unfusedSharedDelta (L : RecordLayout) (baseAddr : Addr) (fs : RecFields)
    (u0 : FieldUpdate) (rest : UpdateChain) : RcDelta :=
  let step1 := deltaAdd (incFieldsRangeDelta L fs (fun f => f != u0.field) L.numFields)
                        (deltaSingle baseAddr (-1))
  deltaAdd step1 (unfusedUniqueDelta L (applyUpdate fs u0) rest)

/--
  Exact RC-delta of fused single-allocation shared execution on `us`:
  - `inc` ONLY truly untouched fields (`f < L.numFields` with `hasField us f = false`)
  - `dec` `baseAddr`
  - drop ONLY shadowed intermediate writes (`shadowedUpdates us`).
-/
def fusedSharedDelta (L : RecordLayout) (baseAddr : Addr) (fs : RecFields)
    (us : UpdateChain) : RcDelta :=
  let incUntouched := incFieldsRangeDelta L fs (fun f => !hasField us f) L.numFields
  deltaAdd (deltaAdd incUntouched (deltaSingle baseAddr (-1)))
           (dropUpdatesDelta L (shadowedUpdates us))

/-! ### Operational Semantics: Single-Step, Unfused Chain, and Fused Chain -/

/--
  Single `recordWith` operational step:
  - If `baseAddr` is uniquely owned (`rc = 1`), overwrites `u.field` in place and drops
    the overwritten RC child. Returns `(baseAddr, H')`.
  - If `baseAddr` is shared (`rc ≥ 2`), allocates a fresh record at `H.nextAddr` with
    `rc = 1`, increments all untouched RC fields `f ≠ u.field`, decrements `baseAddr.rc`,
    and returns `(newAddr, H')`.
  - If `baseAddr` is missing or `rc = 0`, returns `(baseAddr, H)` (stuck/no-op).
-/
def recordWithStep (H : Heap) (baseAddr : Addr) (u : FieldUpdate) : Addr × Heap :=
  match H.objs baseAddr with
  | none => (baseAddr, H)
  | some obj =>
    if obj.rc == 1 then
      let oldVal := obj.fields u.field
      let H1 := H.writeField baseAddr u.field u.val
      let H2 := decSlot H1 obj.layout u.field oldVal
      (baseAddr, H2)
    else if obj.rc >= 2 then
      let newFields := applyUpdate obj.fields u
      let H1 := incFieldsRange H obj.layout obj.fields (fun f => f != u.field) obj.layout.numFields
      let H2 := H1.decRc baseAddr
      H2.allocObj obj.layout newFields
    else
      (baseAddr, H)

/-- Execute a chain of `recordWith` updates step-by-step (unfused). -/
def execUnfusedChain (H : Heap) (baseAddr : Addr) : UpdateChain → Addr × Heap
  | [] => (baseAddr, H)
  | u :: rest =>
    let (a1, H1) := recordWithStep H baseAddr u
    execUnfusedChain H1 a1 rest

/-- Fused unique in-place execution (for `rc = 1`). -/
def execFusedUnique (H : Heap) (baseAddr : Addr) (us : UpdateChain) : Addr × Heap :=
  match H.objs baseAddr with
  | none => (baseAddr, H)
  | some obj =>
    let fused := fuseChain us
    let shadowed := shadowedUpdates us
    let finalFields := applyChain obj.fields fused
    let H1 := H.writeFields baseAddr finalFields
    let H2 := dropOriginalsFor H1 obj.layout obj.fields fused
    let H3 := dropUpdates H2 obj.layout shadowed
    (baseAddr, H3)

/-- Fused single-allocation shared execution (for `rc ≥ 2` and non-empty `us`). -/
def execFusedShared (H : Heap) (baseAddr : Addr) (us : UpdateChain) : Addr × Heap :=
  match H.objs baseAddr with
  | none => (baseAddr, H)
  | some obj =>
    let fused := fuseChain us
    let shadowed := shadowedUpdates us
    let finalFields := applyChain obj.fields fused
    let H1 := incFieldsRange H obj.layout obj.fields (fun f => !hasField us f) obj.layout.numFields
    let H2 := H1.decRc baseAddr
    let H3 := dropUpdates H2 obj.layout shadowed
    H3.allocObj obj.layout finalFields

/-- Unified fused chain execution dispatching on `base.rc == 1` vs `base.rc ≥ 2`. -/
def execFusedChain (H : Heap) (baseAddr : Addr) (us : UpdateChain) : Addr × Heap :=
  match us with
  | [] => (baseAddr, H)
  | _ :: _ =>
    match H.objs baseAddr with
    | none => (baseAddr, H)
    | some obj =>
      if obj.rc == 1 then execFusedUnique H baseAddr us
      else if obj.rc >= 2 then execFusedShared H baseAddr us
      else (baseAddr, H)

/-! ============================================================================
    Part 3: Exact RC-Balance Conservation & Main Chain-Fusion Soundness Theorems
    ============================================================================ -/

/-! ### 3.1: Exact Per-Address RC-Delta Equivalence (Unique Case) -/

/--
  Key Inductive Lemma: changing `fs` at field `f0` does not change `dropOriginalsDelta`
  for any chain `us` that never writes `f0`.
-/
theorem dropOriginalsDelta_congr_unused (L : RecordLayout) (fs : RecFields)
    (u0 : FieldUpdate) (us : UpdateChain) (hnot : hasField us u0.field = false) (p : Addr) :
    dropOriginalsDelta L (applyUpdate fs u0) us p = dropOriginalsDelta L fs us p := by
  induction us with
  | nil => rfl
  | cons u rest ih =>
    simp only [hasField_cons, Bool.or_eq_false_iff] at hnot
    obtain ⟨hne, hrest⟩ := hnot
    have hneq : u.field ≠ u0.field := by
      intro hEq
      rw [hEq, beq_self_eq_true] at hne
      cases hne
    simp only [dropOriginalsDelta, deltaAdd, applyUpdate, beq_false_of_ne hneq,
               Bool.false_eq_true, ↓reduceIte]
    rw [ih hrest]

/--
  Key Substitution Lemma: when `u0.field` IS written in `us` (so `u0` is shadowed),
  evaluating `dropOriginalsDelta L (applyUpdate fs u0) us` equals
  `dropOriginalsDelta L fs us` plus `decSlotDelta L u0.field u0.val`
  minus `decSlotDelta L u0.field (fs u0.field)`.
-/
theorem dropOriginalsDelta_swap_present (L : RecordLayout) (fs : RecFields)
    (u0 : FieldUpdate) (us : UpdateChain)
    (hnodup : NoDupFields us) (hhas : hasField us u0.field = true) (p : Addr) :
    dropOriginalsDelta L (applyUpdate fs u0) us p + decSlotDelta L u0.field (fs u0.field) p =
      dropOriginalsDelta L fs us p + decSlotDelta L u0.field u0.val p := by
  induction hnodup with
  | nil => simp [hasField] at hhas
  | @cons u rest hnot _ ih =>
    simp only [hasField_cons, Bool.or_eq_true] at hhas
    by_cases hEq : u.field = u0.field
    · have hnot' : hasField rest u0.field = false := by rw [← hEq]; exact hnot
      have hrest : dropOriginalsDelta L (applyUpdate fs u0) rest p =
                   dropOriginalsDelta L fs rest p :=
        dropOriginalsDelta_congr_unused L fs u0 rest hnot' p
      simp only [dropOriginalsDelta, deltaAdd, applyUpdate, hEq, beq_self_eq_true, ↓reduceIte, hrest]
      omega
    · have hneq : (u.field == u0.field) = false := beq_false_of_ne hEq
      have hhasRest : hasField rest u0.field = true := by
        rcases hhas with h1 | h2
        · rw [hneq] at h1; cases h1
        · exact h2
      have hih := ih hhasRest
      simp only [dropOriginalsDelta, deltaAdd, applyUpdate, hneq, Bool.false_eq_true, ↓reduceIte]
      omega

/--
  Exact Unique RC-Delta Conservation Theorem:
  For EVERY layout `L`, initial fields `fs`, update chain `us`, and heap address `p`,
  the net RC delta of unfused step-by-step unique in-place execution equals the net
  RC delta of fused unique in-place execution.
-/
theorem unfusedUniqueDelta_eq_fusedUniqueDelta (L : RecordLayout) (fs : RecFields)
    (us : UpdateChain) (p : Addr) :
    unfusedUniqueDelta L fs us p = fusedUniqueDelta L fs us p := by
  induction us generalizing fs with
  | nil => rfl
  | cons u rest ih =>
    simp only [unfusedUniqueDelta, fusedUniqueDelta, fuseChain, shadowedUpdates, deltaAdd]
    rw [ih (applyUpdate fs u)]
    simp only [fusedUniqueDelta, deltaAdd]
    cases h : hasField rest u.field with
    | true =>
      have hhasFused : hasField (fuseChain rest) u.field = true := by
        rw [fuseChain_hasField_eq]; exact h
      have hswap := dropOriginalsDelta_swap_present L fs u (fuseChain rest)
                      (fuseChain_noDupFields rest) hhasFused p
      simp only [↓reduceIte, dropUpdatesDelta, deltaAdd]
      omega
    | false =>
      have hnotFused : hasField (fuseChain rest) u.field = false := by
        rw [fuseChain_hasField_eq]; exact h
      have hcongr := dropOriginalsDelta_congr_unused L fs u (fuseChain rest) hnotFused p
      simp only [Bool.false_eq_true, ↓reduceIte, dropOriginalsDelta, deltaAdd, hcongr]
      omega

/-! ### 3.2: Exact Per-Address RC-Delta Equivalence (Shared COW Case) -/

/--
  Splitting `incFieldsRangeDelta`: incrementing all fields `f < n` with `f ≠ f0`
  equals incrementing all fields `f < n` with `!hasField (u0 :: rest) f` PLUS
  incrementing all fields `f < n` with `f ≠ f0 ∧ hasField rest f`.
-/
theorem incFieldsRangeDelta_split (L : RecordLayout) (fs : RecFields)
    (u0 : FieldUpdate) (rest : UpdateChain) (n : Nat) (p : Addr) :
    incFieldsRangeDelta L fs (fun f => f != u0.field) n p =
      incFieldsRangeDelta L fs (fun f => !hasField (u0 :: rest) f) n p +
      incFieldsRangeDelta L fs (fun f => (f != u0.field) && hasField rest f) n p := by
  induction n with
  | zero => simp [incFieldsRangeDelta, deltaZero]
  | succ k ih =>
    simp only [incFieldsRangeDelta]
    by_cases hEq : k = u0.field
    · subst hEq
      simp [hasField_cons, ih]
    · have hne1 : (k != u0.field) = true := bne_iff_ne.mpr hEq
      have hne2 : (u0.field == k) = false := beq_false_of_ne (Ne.symm hEq)
      have hhf : hasField (u0 :: rest) k = hasField rest k := by
        simp [hasField_cons, hne2]
      by_cases hr : hasField rest k = true
      · simp [hne1, hhf, hr, deltaAdd, ih]; omega
      · have hrf : hasField rest k = false := Bool.eq_false_iff.mpr hr
        simp [hne1, hhf, hrf, deltaAdd, ih]; omega

theorem incFieldsRangeDelta_of_hasField_false (L : RecordLayout) (fs : RecFields)
    (n : Nat) (pred : FieldIdx → Bool) (h : ∀ f < n, pred f = false) (p : Addr) :
    incFieldsRangeDelta L fs pred n p = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [incFieldsRangeDelta]
    have hk : pred k = false := h k (Nat.lt_succ_self k)
    rw [hk]
    exact ih (fun f hf => h f (Nat.lt_succ_of_lt hf))

theorem incFieldsRangeDelta_congr (L : RecordLayout) (fs : RecFields)
    (n : Nat) (pred1 pred2 : FieldIdx → Bool) (h : ∀ f < n, pred1 f = pred2 f) (p : Addr) :
    incFieldsRangeDelta L fs pred1 n p = incFieldsRangeDelta L fs pred2 n p := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [incFieldsRangeDelta]
    have hk : pred1 k = pred2 k := h k (Nat.lt_succ_self k)
    have hprev := ih (fun f hf => h f (Nat.lt_succ_of_lt hf))
    cases h1 : pred1 k with
    | true =>
      have h2 : pred2 k = true := by rw [← hk, h1]
      simp [h2, deltaAdd, hprev]
    | false =>
      have h2 : pred2 k = false := by rw [← hk, h1]
      simp [h2, hprev]

theorem incFieldsRangeDelta_add_single (L : RecordLayout) (fs : RecFields)
    (n : Nat) (f0 : FieldIdx) (hf0 : f0 < n) (pred : FieldIdx → Bool)
    (hpred0 : pred f0 = false) (p : Addr) :
    incFieldsRangeDelta L fs (fun f => (f == f0) || pred f) n p =
      incFieldsRangeDelta L fs pred n p + incSlotDelta L f0 (fs f0) p := by
  induction n with
  | zero => exact absurd hf0 (Nat.not_lt_zero _)
  | succ k ih =>
    simp only [incFieldsRangeDelta]
    by_cases hEq : k = f0
    · subst hEq
      have hcong : incFieldsRangeDelta L fs (fun f => (f == k) || pred f) k p =
                   incFieldsRangeDelta L fs pred k p := by
        apply incFieldsRangeDelta_congr
        intro f hf
        have hne : (f == k) = false := beq_false_of_ne (Nat.ne_of_lt hf)
        simp [hne]
      simp [hpred0, deltaAdd, hcong]
    · have hlt : f0 < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hf0) (Ne.symm hEq)
      have hne : (k == f0) = false := beq_false_of_ne hEq
      have hih := ih hlt
      by_cases hk : pred k = true
      · simp [hne, hk, deltaAdd, hih]; omega
      · have hkf : pred k = false := Bool.eq_false_iff.mpr hk
        simp [hne, hkf, hih]

theorem incFieldsRangeDelta_cancel_dropOriginals (L : RecordLayout) (fs : RecFields)
    (xs : UpdateChain) (hnodup : NoDupFields xs) (hin : ChainInBounds L xs) (p : Addr) :
    incFieldsRangeDelta L fs (fun f => hasField xs f) L.numFields p +
      dropOriginalsDelta L fs xs p = 0 := by
  induction hnodup with
  | nil =>
    have h0 := incFieldsRangeDelta_of_hasField_false L fs L.numFields
                 (fun _ => false) (fun _ _ => rfl) p
    simp [hasField, dropOriginalsDelta, deltaZero, h0]
  | @cons u rest hnot _ ih =>
    have huIn : u.field < L.numFields := hin u List.mem_cons_self
    have hrestIn : ChainInBounds L rest := fun x hx => hin x (List.mem_cons_of_mem u hx)
    have hih := ih hrestIn
    have heqPred : (fun f => hasField (u :: rest) f) = (fun f => (f == u.field) || hasField rest f) := by
      funext f
      simp only [hasField_cons, BEq.comm]
    rw [heqPred]
    rw [incFieldsRangeDelta_add_single L fs L.numFields u.field huIn (fun f => hasField rest f) hnot p]
    simp only [dropOriginalsDelta, deltaAdd]
    have hcancel := incSlotDelta_add_decSlotDelta L u.field (fs u.field) p
    omega

/-- Filter out any update targeting `f0` from `xs` (preserving `NoDupFields` and `ChainInBounds`). -/
def removeField (f0 : FieldIdx) : UpdateChain → UpdateChain
  | [] => []
  | u :: rest => if u.field == f0 then removeField f0 rest else u :: removeField f0 rest

theorem hasField_removeField (f0 : FieldIdx) (xs : UpdateChain) (f : FieldIdx) :
    hasField (removeField f0 xs) f = ((f != f0) && hasField xs f) := by
  induction xs with
  | nil => simp [removeField, hasField]
  | cons u rest ih =>
    simp only [removeField, hasField_cons]
    by_cases hEq : u.field = f0
    · rw [hEq]
      simp only [beq_self_eq_true, ↓reduceIte, ih]
      by_cases hf : f = f0
      · subst hf; simp
      · have h1 : (f != f0) = true := bne_iff_ne.mpr hf
        have h2 : (f0 == f) = false := beq_false_of_ne (Ne.symm hf)
        simp [h1, h2]
    · have hne : (u.field == f0) = false := beq_false_of_ne hEq
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hasField_cons, ih]
      by_cases hf : f = f0
      · subst hf
        have hne2 : (u.field == f) = false := beq_false_of_ne hEq
        simp [hne2]
      · have h1 : (f != f0) = true := bne_iff_ne.mpr hf
        simp [h1]

theorem removeField_noDup (f0 : FieldIdx) {xs : UpdateChain} (h : NoDupFields xs) :
    NoDupFields (removeField f0 xs) := by
  induction h with
  | nil => exact NoDupFields.nil
  | @cons u rest hnot _ ih =>
    simp only [removeField]
    cases u.field == f0 with
    | true => exact ih
    | false =>
      apply NoDupFields.cons
      · rw [hasField_removeField, hnot]; simp
      · exact ih

theorem removeField_inBounds (f0 : FieldIdx) {L : RecordLayout} {xs : UpdateChain}
    (h : ChainInBounds L xs) : ChainInBounds L (removeField f0 xs) := by
  induction xs with
  | nil => exact h
  | cons u rest ih =>
    intro x hx
    simp only [removeField] at hx
    cases hEq : u.field == f0 with
    | true =>
      rw [hEq] at hx
      exact ih (fun y hy => h y (List.mem_cons_of_mem u hy)) x hx
    | false =>
      rw [hEq] at hx
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact h x List.mem_cons_self
      · exact ih (fun y hy => h y (List.mem_cons_of_mem u hy)) x hmem

theorem dropOriginalsDelta_removeField_absent (L : RecordLayout) (fs : RecFields)
    (f0 : FieldIdx) (xs : UpdateChain) (hnot : hasField xs f0 = false) (p : Addr) :
    dropOriginalsDelta L fs (removeField f0 xs) p = dropOriginalsDelta L fs xs p := by
  induction xs with
  | nil => rfl
  | cons u rest ih =>
    simp only [hasField_cons, Bool.or_eq_false_iff] at hnot
    obtain ⟨hne, hrest⟩ := hnot
    simp only [removeField, hne, Bool.false_eq_true, ↓reduceIte, dropOriginalsDelta, deltaAdd]
    rw [ih hrest]

theorem dropOriginalsDelta_removeField_present (L : RecordLayout) (fs : RecFields)
    (u0 : FieldUpdate) (xs : UpdateChain) (hnodup : NoDupFields xs)
    (hhas : hasField xs u0.field = true) (p : Addr) :
    dropOriginalsDelta L (applyUpdate fs u0) xs p =
      dropOriginalsDelta L fs (removeField u0.field xs) p + decSlotDelta L u0.field u0.val p := by
  induction hnodup with
  | nil => simp [hasField] at hhas
  | @cons u rest hnot _ ih =>
    simp only [hasField_cons, Bool.or_eq_true] at hhas
    by_cases hEq : u.field = u0.field
    · have hnot' : hasField rest u0.field = false := by rw [← hEq]; exact hnot
      have h1 := dropOriginalsDelta_congr_unused L fs u0 rest hnot' p
      have h2 := dropOriginalsDelta_removeField_absent L fs u0.field rest hnot' p
      simp only [removeField, hEq, beq_self_eq_true, ↓reduceIte, dropOriginalsDelta, deltaAdd,
                 applyUpdate, h1, h2]
      omega
    · have hne : (u.field == u0.field) = false := beq_false_of_ne hEq
      have hhasRest : hasField rest u0.field = true := by
        rcases hhas with h1 | h2
        · rw [hne] at h1; cases h1
        · exact h2
      have hih := ih hhasRest
      simp only [removeField, hne, Bool.false_eq_true, ↓reduceIte, dropOriginalsDelta, deltaAdd,
                 applyUpdate]
      omega

/--
  Exact Shared COW RC-Delta Conservation Theorem:
  For EVERY in-bounds non-empty chain `u0 :: rest` on a shared record (`rc ≥ 2`),
  the net per-address RC delta of unfused COW-then-unique execution (`unfusedSharedDelta`)
  equals the net per-address RC delta of fused single-allocation execution (`fusedSharedDelta`).
  Every intermediate field `f ≠ u0.field` written in `rest` has its step-1 `+1` increment
  and later `-1` overwrite drop cancel out to exactly `0`!
-/
theorem unfusedSharedDelta_eq_fusedSharedDelta (L : RecordLayout) (baseAddr : Addr)
    (fs : RecFields) (u0 : FieldUpdate) (rest : UpdateChain)
    (hin : ChainInBounds L (u0 :: rest)) (p : Addr) :
    unfusedSharedDelta L baseAddr fs u0 rest p =
      fusedSharedDelta L baseAddr fs (u0 :: rest) p := by
  have hrestIn : ChainInBounds L rest := fun x hx => hin x (List.mem_cons_of_mem u0 hx)
  unfold unfusedSharedDelta fusedSharedDelta
  simp only [deltaAdd]
  rw [unfusedUniqueDelta_eq_fusedUniqueDelta L (applyUpdate fs u0) rest p]
  unfold fusedUniqueDelta
  simp only [deltaAdd]
  rw [incFieldsRangeDelta_split L fs u0 rest L.numFields p]
  have hpredEq : (fun f => (f != u0.field) && hasField rest f) =
                 (fun f => hasField (removeField u0.field (fuseChain rest)) f) := by
    funext f
    rw [hasField_removeField, fuseChain_hasField_eq]
  rw [hpredEq]
  have hcancel := incFieldsRangeDelta_cancel_dropOriginals L fs
                    (removeField u0.field (fuseChain rest))
                    (removeField_noDup u0.field (fuseChain_noDupFields rest))
                    (removeField_inBounds u0.field (fuseChain_inBounds hrestIn)) p
  simp only [shadowedUpdates]
  cases h : hasField rest u0.field with
  | true =>
    have hhasFused : hasField (fuseChain rest) u0.field = true := by
      rw [fuseChain_hasField_eq]; exact h
    have hrem := dropOriginalsDelta_removeField_present L fs u0 (fuseChain rest)
                   (fuseChain_noDupFields rest) hhasFused p
    simp only [↓reduceIte, dropUpdatesDelta, deltaAdd]
    omega
  | false =>
    have hnotFused : hasField (fuseChain rest) u0.field = false := by
      rw [fuseChain_hasField_eq]; exact h
    have h1 := dropOriginalsDelta_congr_unused L fs u0 (fuseChain rest) hnotFused p
    have h2 := dropOriginalsDelta_removeField_absent L fs u0.field (fuseChain rest) hnotFused p
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

/-! ### 3.3: Lifting RC-Delta Equivalence to Full Heap Equivalence & Perceus RC Conservation -/

/--
  No-underflow condition: every allocated object in `H` has refcount at least `bound`
  (excluding `baseAddr` when `baseAddr` is unique `rc = 1` and never appears as its own
  overwritten child). Under this non-cyclic / adequate-RC precondition, `Nat` RC decrements
  never saturate at `0`, so operational `Heap` transitions commute with signed `RcDelta`s.
-/
def ChildRcAtLeast (H : Heap) (baseAddr : Addr) (k : Nat) : Prop :=
  ∀ a obj, a ≠ baseAddr → H.objs a = some obj → obj.rc ≥ k

/-- No update in `us` or original field of `fs` stores a self-cycle pointer to `baseAddr`. -/
def AcyclicFrom (baseAddr : Addr) (fs : RecFields) (us : UpdateChain) : Prop :=
  (∀ f, fs f ≠ .rcPtr baseAddr) ∧ (∀ u ∈ us, u.val ≠ .rcPtr baseAddr)

theorem acyclicFrom_applyUpdate {baseAddr : Addr} {fs : RecFields} {u : FieldUpdate} {rest : UpdateChain}
    (h : AcyclicFrom baseAddr fs (u :: rest)) :
    AcyclicFrom baseAddr (applyUpdate fs u) rest := by
  obtain ⟨hfs, hus⟩ := h
  refine ⟨?_, fun x hx => hus x (List.mem_cons_of_mem u hx)⟩
  intro f
  unfold applyUpdate
  split
  · exact hus u List.mem_cons_self
  · exact hfs f

theorem heap_ext {H1 H2 : Heap} (hn : H1.nextAddr = H2.nextAddr)
    (ho : ∀ x, H1.objs x = H2.objs x) : H1 = H2 := by
  cases H1; cases H2
  simp only at hn ho
  subst hn
  congr
  funext x
  exact ho x

theorem applyDelta_zero (H : Heap) : H.applyDelta deltaZero = H := by
  apply heap_ext (by rfl)
  intro x
  simp only [Heap.applyDelta, deltaZero]
  cases H.objs x with
  | none => rfl
  | some obj => simp

theorem applyDelta_congr (H : Heap) {d1 d2 : RcDelta} (h : ∀ p, d1 p = d2 p) :
    H.applyDelta d1 = H.applyDelta d2 := by
  apply heap_ext (by rfl)
  intro x
  simp only [Heap.applyDelta, h x]

theorem modifyRc_applyDelta (H : Heap) (d : RcDelta) (a : Addr) (d' : Int)
    (hnonneg : ∀ obj, H.objs a = some obj → (obj.rc : Int) + d a ≥ 0) :
    (H.applyDelta d).modifyRc a d' = H.applyDelta (deltaAdd d (deltaSingle a d')) := by
  apply heap_ext (by rfl)
  intro x
  simp only [Heap.modifyRc, Heap.applyDelta, deltaAdd, deltaSingle]
  by_cases hEq : x = a
  · subst hEq
    simp only [beq_self_eq_true, ↓reduceIte]
    cases ho : H.objs x with
    | none => rfl
    | some obj =>
      have hge : (obj.rc : Int) + d x ≥ 0 := hnonneg obj ho
      have hcoe : ((Int.toNat ((obj.rc : Int) + d x) : Nat) : Int) = (obj.rc : Int) + d x :=
        Int.toNat_of_nonneg hge
      simp only [hcoe, Int.add_assoc]
  · have hne : (x == a) = false := beq_false_of_ne hEq
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Int.add_zero]

theorem incSlot_applyDelta (H : Heap) (d : RcDelta) (L : RecordLayout) (f : FieldIdx) (v : SlotVal)
    (hnonneg : ∀ a obj, v = .rcPtr a → H.objs a = some obj → (obj.rc : Int) + d a ≥ 0) :
    incSlot (H.applyDelta d) L f v = H.applyDelta (deltaAdd d (incSlotDelta L f v)) := by
  unfold incSlot incSlotDelta
  cases L.isRcField f with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply applyDelta_congr; intro p; simp [deltaAdd, deltaZero]
  | true =>
    simp only [↓reduceIte]
    cases v with
    | scalar _ =>
      apply applyDelta_congr; intro p; simp [deltaAdd, deltaZero]
    | nullPtr =>
      apply applyDelta_congr; intro p; simp [deltaAdd, deltaZero]
    | rcPtr a =>
      exact modifyRc_applyDelta H d a 1 (fun obj ho => hnonneg a obj rfl ho)

theorem decSlot_applyDelta (H : Heap) (d : RcDelta) (L : RecordLayout) (f : FieldIdx) (v : SlotVal)
    (hnonneg : ∀ a obj, v = .rcPtr a → H.objs a = some obj → (obj.rc : Int) + d a ≥ 0) :
    decSlot (H.applyDelta d) L f v = H.applyDelta (deltaAdd d (decSlotDelta L f v)) := by
  unfold decSlot decSlotDelta
  cases L.isRcField f with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply applyDelta_congr; intro p; simp [deltaAdd, deltaZero]
  | true =>
    simp only [↓reduceIte]
    cases v with
    | scalar _ =>
      apply applyDelta_congr; intro p; simp [deltaAdd, deltaZero]
    | nullPtr =>
      apply applyDelta_congr; intro p; simp [deltaAdd, deltaZero]
    | rcPtr a =>
      exact modifyRc_applyDelta H d a (-1) (fun obj ho => hnonneg a obj rfl ho)

theorem writeField_applyDelta (H : Heap) (d : RcDelta) (a : Addr) (f : FieldIdx) (v : SlotVal) :
    (H.applyDelta d).writeField a f v = (H.writeField a f v).applyDelta d := by
  apply heap_ext (by rfl)
  intro x
  simp only [Heap.writeField, Heap.applyDelta]
  by_cases hEq : x = a
  · subst hEq
    simp only [beq_self_eq_true, ↓reduceIte]
    cases H.objs x <;> rfl
  · simp [beq_false_of_ne hEq]

theorem writeField_writeFields (H : Heap) (a : Addr) (fs : RecFields) (f : FieldIdx) (v : SlotVal) :
    (H.writeFields a fs).writeField a f v = H.writeFields a (applyUpdate fs { field := f, val := v }) := by
  apply heap_ext (by rfl)
  intro x
  simp only [Heap.writeField, Heap.writeFields]
  by_cases hEq : x = a
  · subst hEq
    simp only [beq_self_eq_true, ↓reduceIte]
    cases H.objs x <;> rfl
  · simp [beq_false_of_ne hEq]

theorem writeFields_id (H : Heap) (a : Addr) (obj : HeapObj) (h : H.objs a = some obj) :
    H.writeFields a obj.fields = H := by
  apply heap_ext (by rfl)
  intro x
  simp only [Heap.writeFields]
  by_cases hEq : x = a
  · subst hEq; simp [h]
  · simp [beq_false_of_ne hEq]

theorem incFieldsRangeDelta_nonneg (L : RecordLayout) (fs : RecFields)
    (pred : FieldIdx → Bool) (n : Nat) (p : Addr) :
    incFieldsRangeDelta L fs pred n p ≥ 0 := by
  induction n with
  | zero => simp [incFieldsRangeDelta, deltaZero]
  | succ k ih =>
    simp only [incFieldsRangeDelta]
    cases pred k with
    | false => exact ih
    | true =>
      simp only [↓reduceIte, deltaAdd]
      have hinc : incSlotDelta L k (fs k) p ≥ 0 := by
        unfold incSlotDelta
        cases L.isRcField k <;> simp [deltaZero]
        cases fs k with
        | scalar _ => simp [deltaZero]
        | nullPtr => simp [deltaZero]
        | rcPtr a =>
          unfold deltaSingle
          by_cases h : p = a <;> simp [h]
      omega

theorem incFieldsRange_applyDelta (H : Heap) (d : RcDelta) (L : RecordLayout) (fs : RecFields)
    (pred : FieldIdx → Bool) (n : Nat)
    (hd : ∀ a obj, H.objs a = some obj → (obj.rc : Int) + d a ≥ 0) :
    incFieldsRange (H.applyDelta d) L fs pred n =
      H.applyDelta (deltaAdd d (incFieldsRangeDelta L fs pred n)) := by
  induction n with
  | zero =>
    simp only [incFieldsRange, incFieldsRangeDelta]
    apply applyDelta_congr; intro p; simp [deltaAdd, deltaZero]
  | succ k ih =>
    simp only [incFieldsRange, incFieldsRangeDelta, ih]
    cases pred k with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [incSlot_applyDelta]
      · apply applyDelta_congr; intro p; simp [deltaAdd]; omega
      · intro a obj _ ho
        have h1 := hd a obj ho
        have h2 := incFieldsRangeDelta_nonneg L fs pred k a
        simp only [deltaAdd]
        omega

theorem decSlotDelta_ge_neg1 (L : RecordLayout) (f : FieldIdx) (v : SlotVal) (p : Addr) :
    decSlotDelta L f v p ≥ -1 := by
  unfold decSlotDelta
  cases L.isRcField f <;> simp [deltaZero]
  cases v with
  | scalar _ => simp [deltaZero]
  | nullPtr => simp [deltaZero]
  | rcPtr a =>
    unfold deltaSingle
    by_cases h : p = a <;> simp [h]

theorem decSlotDelta_eq_zero_of_ne (L : RecordLayout) (f : FieldIdx) (v : SlotVal) (p : Addr)
    (hne : v ≠ .rcPtr p) : decSlotDelta L f v p = 0 := by
  unfold decSlotDelta
  cases L.isRcField f <;> simp [deltaZero]
  cases v with
  | scalar _ => simp [deltaZero]
  | nullPtr => simp [deltaZero]
  | rcPtr a =>
    have hne' : p ≠ a := fun h => hne (by rw [h])
    simp [deltaSingle, beq_false_of_ne hne']

theorem dropUpdatesDelta_ge (L : RecordLayout) (us : UpdateChain) (p : Addr) :
    dropUpdatesDelta L us p ≥ -(us.length : Int) := by
  induction us with
  | nil => simp [dropUpdatesDelta, deltaZero]
  | cons u rest ih =>
    simp only [dropUpdatesDelta, deltaAdd, List.length_cons]
    have h1 := decSlotDelta_ge_neg1 L u.field u.val p
    omega

theorem dropOriginalsDelta_ge (L : RecordLayout) (fs : RecFields) (us : UpdateChain) (p : Addr) :
    dropOriginalsDelta L fs us p ≥ -(us.length : Int) := by
  induction us with
  | nil => simp [dropOriginalsDelta, deltaZero]
  | cons u rest ih =>
    simp only [dropOriginalsDelta, deltaAdd, List.length_cons]
    have h1 := decSlotDelta_ge_neg1 L u.field (fs u.field) p
    omega

theorem dropOriginalsFor_applyDelta (H : Heap) (d : RcDelta) (L : RecordLayout)
    (fs : RecFields) (us : UpdateChain)
    (hnonneg : ∀ a obj, (∃ u ∈ us, fs u.field = .rcPtr a) →
               H.objs a = some obj → (obj.rc : Int) + d a ≥ (us.length : Int)) :
    dropOriginalsFor (H.applyDelta d) L fs us =
      H.applyDelta (deltaAdd d (dropOriginalsDelta L fs us)) := by
  induction us generalizing d with
  | nil =>
    simp only [dropOriginalsFor, dropOriginalsDelta]
    apply applyDelta_congr; intro p; simp [deltaAdd, deltaZero]
  | cons u rest ih =>
    simp only [dropOriginalsFor, dropOriginalsDelta]
    rw [decSlot_applyDelta]
    · rw [ih (deltaAdd d (decSlotDelta L u.field (fs u.field)))]
      · apply applyDelta_congr; intro p; simp [deltaAdd]; omega
      · intro a obj ⟨x, hx, hfx⟩ ho
        have h0 := hnonneg a obj ⟨x, List.mem_cons_of_mem u hx, hfx⟩ ho
        have h1 := decSlotDelta_ge_neg1 L u.field (fs u.field) a
        simp only [deltaAdd, List.length_cons] at h0 ⊢
        omega
    · intro a obj hu ho
      have h0 := hnonneg a obj ⟨u, List.mem_cons_self, hu⟩ ho
      simp only [List.length_cons] at h0
      omega

theorem dropUpdates_applyDelta (H : Heap) (d : RcDelta) (L : RecordLayout) (us : UpdateChain)
    (hnonneg : ∀ a obj, (∃ u ∈ us, u.val = .rcPtr a) →
               H.objs a = some obj → (obj.rc : Int) + d a ≥ (us.length : Int)) :
    dropUpdates (H.applyDelta d) L us =
      H.applyDelta (deltaAdd d (dropUpdatesDelta L us)) := by
  induction us generalizing d with
  | nil =>
    simp only [dropUpdates, dropUpdatesDelta]
    apply applyDelta_congr; intro p; simp [deltaAdd, deltaZero]
  | cons u rest ih =>
    simp only [dropUpdates, dropUpdatesDelta]
    rw [decSlot_applyDelta]
    · rw [ih (deltaAdd d (decSlotDelta L u.field u.val))]
      · apply applyDelta_congr; intro p; simp [deltaAdd]; omega
      · intro a obj ⟨x, hx, hxv⟩ ho
        have h0 := hnonneg a obj ⟨x, List.mem_cons_of_mem u hx, hxv⟩ ho
        have h1 := decSlotDelta_ge_neg1 L u.field u.val a
        simp only [deltaAdd, List.length_cons] at h0 ⊢
        omega
    · intro a obj hu ho
      have h0 := hnonneg a obj ⟨u, List.mem_cons_self, hu⟩ ho
      simp only [List.length_cons] at h0
      omega

theorem execUnfusedChain_unique_char_aux (H : Heap) (d : RcDelta) (baseAddr : Addr)
    (obj : HeapObj) (fs : RecFields) (us : UpdateChain)
    (hobj : H.objs baseAddr = some obj)
    (hrc1 : obj.rc = 1)
    (hdBase : d baseAddr = 0)
    (hacyc : AcyclicFrom baseAddr fs us)
    (hrcChild : ∀ a o, a ≠ baseAddr → H.objs a = some o → (o.rc : Int) + d a ≥ (us.length : Int)) :
    execUnfusedChain ((H.writeFields baseAddr fs).applyDelta d) baseAddr us =
      (baseAddr, (H.writeFields baseAddr (applyChain fs us)).applyDelta
                    (deltaAdd d (unfusedUniqueDelta obj.layout fs us))) := by
  induction us generalizing d fs with
  | nil =>
    simp only [execUnfusedChain, applyChain_nil, unfusedUniqueDelta]
    congr 1
    apply applyDelta_congr; intro p; simp [deltaAdd, deltaZero]
  | cons u rest ih =>
    simp only [execUnfusedChain, recordWithStep]
    have hlook : ((H.writeFields baseAddr fs).applyDelta d).objs baseAddr =
                 some { obj with rc := 1, fields := fs } := by
      simp [Heap.applyDelta, Heap.writeFields, hobj, hrc1, hdBase]
    rw [hlook]
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [writeField_applyDelta, writeField_writeFields]
    rw [decSlot_applyDelta]
    · have hneBase : fs u.field ≠ .rcPtr baseAddr := hacyc.1 u.field
      have hdBase' : deltaAdd d (decSlotDelta obj.layout u.field (fs u.field)) baseAddr = 0 := by
        simp only [deltaAdd, hdBase, decSlotDelta_eq_zero_of_ne obj.layout u.field (fs u.field) baseAddr hneBase]
        omega
      have hrcChild' : ∀ a o, a ≠ baseAddr → H.objs a = some o →
          (o.rc : Int) + deltaAdd d (decSlotDelta obj.layout u.field (fs u.field)) a ≥ (rest.length : Int) := by
        intro a o hne ho
        have h0 := hrcChild a o hne ho
        have h1 := decSlotDelta_ge_neg1 obj.layout u.field (fs u.field) a
        simp only [deltaAdd, List.length_cons] at h0 ⊢
        omega
      rw [ih (deltaAdd d (decSlotDelta obj.layout u.field (fs u.field)))
             (applyUpdate fs u) hdBase' (acyclicFrom_applyUpdate hacyc) hrcChild']
      simp only [applyChain_cons, unfusedUniqueDelta]
      congr 1
      apply applyDelta_congr; intro p; simp [deltaAdd]; omega
    · intro a o hfu ho
      have hne : a ≠ baseAddr := by
        intro hEq; subst hEq; exact hacyc.1 u.field hfu
      have ho' : H.objs a = some o := by
        simp only [Heap.writeFields, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at ho
        exact ho
      have h0 := hrcChild a o hne ho'
      simp only [List.length_cons] at h0
      omega

/--
  Main Soundness Theorem (Unique In-Place Fusion):
  When `baseAddr` is uniquely owned (`rc = 1`), acyclic, and child refcounts are
  adequate (`≥ us.length`), `execFusedUnique` produces the **EXACT SAME** result address
  and **EXACT SAME** heap (every address's refcount, layout, and fields!) as unfused
  step-by-step execution `execUnfusedChain`.
-/
theorem fusedUnique_heap_eq_unfused (H : Heap) (baseAddr : Addr) (obj : HeapObj) (us : UpdateChain)
    (hobj : H.objs baseAddr = some obj)
    (hrc1 : obj.rc = 1)
    (hacyc : AcyclicFrom baseAddr obj.fields us)
    (hchild : ChildRcAtLeast H baseAddr us.length) :
    execFusedUnique H baseAddr us = execUnfusedChain H baseAddr us := by
  have hunf := execUnfusedChain_unique_char_aux H deltaZero baseAddr obj obj.fields us
                 hobj hrc1 rfl hacyc (by
                   intro a o hne ho
                   have := hchild a o hne ho
                   simp only [deltaZero]; omega)
  rw [writeFields_id H baseAddr obj hobj, applyDelta_zero] at hunf
  rw [hunf]
  unfold execFusedUnique
  rw [hobj]
  simp only
  have hlenFused : (fuseChain us).length ≤ us.length := fuseChain_length_le us
  have hlenSum : (fuseChain us).length + (shadowedUpdates us).length = us.length :=
    fuseChain_shadowed_length us
  have h1 : dropOriginalsFor (H.writeFields baseAddr (applyChain obj.fields (fuseChain us)))
              obj.layout obj.fields (fuseChain us) =
            (H.writeFields baseAddr (applyChain obj.fields (fuseChain us))).applyDelta
              (dropOriginalsDelta obj.layout obj.fields (fuseChain us)) := by
    have h0 := dropOriginalsFor_applyDelta
                 (H.writeFields baseAddr (applyChain obj.fields (fuseChain us)))
                 deltaZero obj.layout obj.fields (fuseChain us) (by
                   intro a o ⟨u, _, hfu⟩ ho
                   have hne : a ≠ baseAddr := fun hEq => hacyc.1 u.field (by rw [← hEq]; exact hfu)
                   have ho' : H.objs a = some o := by
                     simp only [Heap.writeFields, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at ho
                     exact ho
                   have := hchild a o hne ho'
                   simp only [deltaZero]; omega)
    rw [applyDelta_zero] at h0
    rw [h0]
    apply applyDelta_congr; intro p; simp [deltaAdd, deltaZero]
  rw [h1]
  rw [dropUpdates_applyDelta]
  · congr 1
    rw [applyChain_fuseChain_eq]
    apply applyDelta_congr
    intro p
    have hEq := unfusedUniqueDelta_eq_fusedUniqueDelta obj.layout obj.fields us p
    simp only [fusedUniqueDelta, deltaAdd, deltaZero] at hEq ⊢
    omega
  · intro a o ⟨u, hu, huv⟩ ho
    have huMem : u ∈ us := shadowedUpdates_mem_imp_mem hu
    have hne : a ≠ baseAddr := fun hEq => hacyc.2 u huMem (by rw [← hEq]; exact huv)
    have ho' : H.objs a = some o := by
      simp only [Heap.writeFields, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at ho
      exact ho
    have hch := hchild a o hne ho'
    have hge := dropOriginalsDelta_ge obj.layout obj.fields (fuseChain us) a
    omega

/--
  Main Soundness Theorem (Shared Single-Allocation COW Fusion):
  When `baseAddr` is shared (`rc ≥ 2`), `HeapWF H`, `ChainInBounds obj.layout (u0 :: rest)`,
  acyclic from `H.nextAddr` (automatically true for any `HeapWF`!), and child refcounts
  are adequate (`≥ (u0 :: rest).length`), `execFusedShared` produces the **EXACT SAME**
  result address (`H.nextAddr`) and **EXACT SAME** heap as unfused execution `execUnfusedChain`.
-/
theorem fusedShared_heap_eq_unfused (H : Heap) (baseAddr : Addr) (obj : HeapObj)
    (u0 : FieldUpdate) (rest : UpdateChain)
    (hobj : H.objs baseAddr = some obj)
    (hrc2 : obj.rc ≥ 2)
    (hin : ChainInBounds obj.layout (u0 :: rest))
    (hacycNext : AcyclicFrom H.nextAddr obj.fields (u0 :: rest))
    (hchild : ∀ a o, H.objs a = some o → o.rc ≥ (u0 :: rest).length + 1) :
    execFusedShared H baseAddr (u0 :: rest) = execUnfusedChain H baseAddr (u0 :: rest) := by
  -- Step 1: Characterize `execUnfusedChain H baseAddr (u0 :: rest)`
  have hrcNot1 : (obj.rc == 1) = false := by
    have : obj.rc ≠ 1 := by omega
    exact beq_false_of_ne this
  -- Characterize step 1 of unfused execution
  have hstep1Inc : incFieldsRange H obj.layout obj.fields (fun f => f != u0.field) obj.layout.numFields =
      H.applyDelta (incFieldsRangeDelta obj.layout obj.fields (fun f => f != u0.field) obj.layout.numFields) := by
    have h0 := incFieldsRange_applyDelta H deltaZero obj.layout obj.fields
                 (fun f => f != u0.field) obj.layout.numFields (by
                   intro a o _; simp [deltaZero])
    rw [applyDelta_zero] at h0
    rw [h0]
    apply applyDelta_congr; intro p; simp [deltaAdd, deltaZero]
  have hstep1Dec : (H.applyDelta (incFieldsRangeDelta obj.layout obj.fields (fun f => f != u0.field) obj.layout.numFields)).decRc baseAddr =
      H.applyDelta (deltaAdd (incFieldsRangeDelta obj.layout obj.fields (fun f => f != u0.field) obj.layout.numFields)
                             (deltaSingle baseAddr (-1))) := by
    unfold Heap.decRc
    apply modifyRc_applyDelta
    intro o ho
    have hnn := incFieldsRangeDelta_nonneg obj.layout obj.fields (fun f => f != u0.field) obj.layout.numFields baseAddr
    omega
  -- Now unfold `execUnfusedChain` on `u0 :: rest`
  simp only [execUnfusedChain, recordWithStep, hobj, hrcNot1, Bool.false_eq_true, ↓reduceIte, hrc2]
  rw [hstep1Inc, hstep1Dec]
  -- After allocObj, H_alloc has `H.nextAddr` with rc = 1 and fields = applyUpdate obj.fields u0
  let dStep1 : RcDelta := deltaAdd (incFieldsRangeDelta obj.layout obj.fields (fun f => f != u0.field) obj.layout.numFields)
                                   (deltaSingle baseAddr (-1))
  let HbaseAlloc : Heap := (H.allocObj obj.layout (applyUpdate obj.fields u0)).2
  have hAllocEq : ((H.applyDelta dStep1).allocObj obj.layout (applyUpdate obj.fields u0)).2 =
                  HbaseAlloc.applyDelta (fun x => if x == H.nextAddr then 0 else dStep1 x) := by
    apply heap_ext
    · simp [Heap.allocObj, Heap.applyDelta, HbaseAlloc]
    · intro x
      simp only [Heap.allocObj, Heap.applyDelta, HbaseAlloc]
      by_cases hEq : x = H.nextAddr
      · subst hEq; simp
      · have hne : (x == H.nextAddr) = false := beq_false_of_ne hEq
        simp [hne]
  have hAllocAddr : ((H.applyDelta dStep1).allocObj obj.layout (applyUpdate obj.fields u0)).1 = H.nextAddr := rfl
  rw [hAllocAddr, hAllocEq]
  let dStep1' : RcDelta := fun x => if x == H.nextAddr then 0 else dStep1 x
  have hNextObj : HbaseAlloc.objs H.nextAddr = some { rc := 1, layout := obj.layout, fields := applyUpdate obj.fields u0 } := by
    simp [HbaseAlloc, Heap.allocObj]
  have hUnfRest := execUnfusedChain_unique_char_aux HbaseAlloc dStep1' H.nextAddr
                     { rc := 1, layout := obj.layout, fields := applyUpdate obj.fields u0 }
                     (applyUpdate obj.fields u0) rest hNextObj rfl (by simp [dStep1'])
                     (acyclicFrom_applyUpdate hacycNext) (by
                       intro a o hne ho
                       have hoH : H.objs a = some o := by
                         simp only [HbaseAlloc, Heap.allocObj, beq_false_of_ne hne,
                                    Bool.false_eq_true, ↓reduceIte] at ho
                         exact ho
                       have hch := hchild a o hoH
                       have hnn := incFieldsRangeDelta_nonneg obj.layout obj.fields (fun f => f != u0.field) obj.layout.numFields a
                       have hds : deltaSingle baseAddr (-1) a ≥ -1 := by
                         unfold deltaSingle; by_cases h : a = baseAddr <;> simp [h]
                       simp only [dStep1', beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
                                  dStep1, deltaAdd, List.length_cons] at hch ⊢
                       omega)
  rw [writeFields_id HbaseAlloc H.nextAddr _ hNextObj] at hUnfRest
  rw [hUnfRest]
  -- Step 2: Characterize `execFusedShared H baseAddr (u0 :: rest)`
  unfold execFusedShared
  rw [hobj]
  simp only
  have hFusedInc : incFieldsRange H obj.layout obj.fields (fun f => !hasField (u0 :: rest) f) obj.layout.numFields =
      H.applyDelta (incFieldsRangeDelta obj.layout obj.fields (fun f => !hasField (u0 :: rest) f) obj.layout.numFields) := by
    have h0 := incFieldsRange_applyDelta H deltaZero obj.layout obj.fields
                 (fun f => !hasField (u0 :: rest) f) obj.layout.numFields (by
                   intro a o _; simp [deltaZero])
    rw [applyDelta_zero] at h0
    rw [h0]
    apply applyDelta_congr; intro p; simp [deltaAdd, deltaZero]
  rw [hFusedInc]
  have hFusedDec : (H.applyDelta (incFieldsRangeDelta obj.layout obj.fields (fun f => !hasField (u0 :: rest) f) obj.layout.numFields)).decRc baseAddr =
      H.applyDelta (deltaAdd (incFieldsRangeDelta obj.layout obj.fields (fun f => !hasField (u0 :: rest) f) obj.layout.numFields)
                             (deltaSingle baseAddr (-1))) := by
    unfold Heap.decRc
    apply modifyRc_applyDelta
    intro o _
    have hnn := incFieldsRangeDelta_nonneg obj.layout obj.fields (fun f => !hasField (u0 :: rest) f) obj.layout.numFields baseAddr
    omega
  rw [hFusedDec]
  rw [dropUpdates_applyDelta]
  · -- Compare final `(Addr × Heap)` pairs
    have hAddrEq : ((H.applyDelta (deltaAdd (deltaAdd (incFieldsRangeDelta obj.layout obj.fields (fun f => !hasField (u0 :: rest) f) obj.layout.numFields) (deltaSingle baseAddr (-1))) (dropUpdatesDelta obj.layout (shadowedUpdates (u0 :: rest))))).allocObj obj.layout (applyChain obj.fields (fuseChain (u0 :: rest)))).1 = H.nextAddr := rfl
    apply Prod.ext hAddrEq
    apply heap_ext
    · simp [Heap.allocObj, Heap.applyDelta, Heap.writeFields, HbaseAlloc]
    · intro x
      simp only [Heap.allocObj, Heap.applyDelta, Heap.writeFields, HbaseAlloc]
      by_cases hEq : x = H.nextAddr
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte]
        have hUnfDeltaNext : unfusedUniqueDelta obj.layout (applyUpdate obj.fields u0) rest H.nextAddr = 0 := by
          clear hUnfRest
          have hAcycR := acyclicFrom_applyUpdate hacycNext
          -- Any address unreachable from `applyUpdate obj.fields u0` and `rest` has 0 delta
          suffices ∀ fs' xs', AcyclicFrom H.nextAddr fs' xs' →
              unfusedUniqueDelta obj.layout fs' xs' H.nextAddr = 0 by
            exact this (applyUpdate obj.fields u0) rest hAcycR
          intro fs' xs' hA
          induction xs' generalizing fs' with
          | nil => rfl
          | cons y ys ihy =>
            simp only [unfusedUniqueDelta, deltaAdd,
                       decSlotDelta_eq_zero_of_ne obj.layout y.field (fs' y.field) H.nextAddr (hA.1 y.field)]
            rw [ihy (applyUpdate fs' y) (acyclicFrom_applyUpdate hA)]
            omega
        simp only [dStep1', beq_self_eq_true, ↓reduceIte, deltaAdd, hUnfDeltaNext,
                   applyChain_fuseChain_eq, applyChain_cons]
        rfl
      · have hne : (x == H.nextAddr) = false := beq_false_of_ne hEq
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        cases H.objs x with
        | none => rfl
        | some o =>
          have hDeltaEq := unfusedSharedDelta_eq_fusedSharedDelta obj.layout baseAddr obj.fields u0 rest hin x
          simp only [unfusedSharedDelta, fusedSharedDelta, deltaAdd] at hDeltaEq
          simp only [deltaAdd, dStep1', hne, Bool.false_eq_true, ↓reduceIte, dStep1]
          rw [hDeltaEq]
  · intro a o _ ho
    have hch := hchild a o ho
    have hnn := incFieldsRangeDelta_nonneg obj.layout obj.fields (fun f => !hasField (u0 :: rest) f) obj.layout.numFields a
    have hds : deltaSingle baseAddr (-1) a ≥ -1 := by
      unfold deltaSingle; by_cases h : a = baseAddr <;> simp [h]
    have hlenShad : (shadowedUpdates (u0 :: rest)).length ≤ (u0 :: rest).length := by
      have := fuseChain_shadowed_length (u0 :: rest); omega
    simp only [deltaAdd]
    omega

/--
  Unified Chain-Fusion Soundness Theorem:
  Dispatches seamlessly across empty chains, unique in-place chains (`rc = 1`),
  and shared single-allocation COW chains (`rc ≥ 2`).
-/
theorem fusedChain_sound (H : Heap) (baseAddr : Addr) (obj : HeapObj) (us : UpdateChain)
    (hobj : H.objs baseAddr = some obj)
    (hrcPos : obj.rc ≥ 1)
    (hin : ChainInBounds obj.layout us)
    (hacycBase : AcyclicFrom baseAddr obj.fields us)
    (hacycNext : AcyclicFrom H.nextAddr obj.fields us)
    (hchild : ∀ a o, a ≠ baseAddr → H.objs a = some o → o.rc ≥ us.length + 1)
    (hbaseShared : obj.rc ≥ 2 → obj.rc ≥ us.length + 1) :
    execFusedChain H baseAddr us = execUnfusedChain H baseAddr us := by
  cases us with
  | nil => rfl
  | cons u0 rest =>
    simp only [execFusedChain, hobj]
    by_cases h1 : obj.rc = 1
    · simp only [h1, beq_self_eq_true, ↓reduceIte]
      exact fusedUnique_heap_eq_unfused H baseAddr obj (u0 :: rest) hobj h1 hacycBase
              (fun a o hne ho => Nat.le_of_succ_le (hchild a o hne ho))
    · have h2 : obj.rc ≥ 2 := by omega
      have hne1 : (obj.rc == 1) = false := beq_false_of_ne h1
      simp only [hne1, Bool.false_eq_true, ↓reduceIte, h2]
      apply fusedShared_heap_eq_unfused H baseAddr obj u0 rest hobj h2 hin hacycNext
      intro a o ho
      by_cases hEq : a = baseAddr
      · subst hEq
        rw [hobj] at ho
        injection ho with hEqObj
        rw [← hEqObj]
        exact hbaseShared h2
      · exact hchild a o hEq ho

/-! ### 3.4: Global Perceus RC-Balance Conservation Law -/

/-- Number of RC-managed fields `f < n` in `fs` holding pointer `rcPtr p`. -/
def countRecordRefsAux (L : RecordLayout) (fs : RecFields) (p : Addr) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    countRecordRefsAux L fs p n +
      (if L.isRcField n && (fs n == .rcPtr p) then 1 else 0)

/-- Total number of RC-managed references to `p` stored in a record of layout `L`. -/
def countRecordRefs (L : RecordLayout) (fs : RecFields) (p : Addr) : Nat :=
  countRecordRefsAux L fs p L.numFields

theorem slot_ref_eq_neg_decSlotDelta (L : RecordLayout) (f : FieldIdx) (v : SlotVal) (p : Addr) :
    ((if L.isRcField f && (v == .rcPtr p) then 1 else 0 : Nat) : Int) = -decSlotDelta L f v p := by
  unfold decSlotDelta
  cases L.isRcField f with
  | false => simp [deltaZero]
  | true =>
    simp only [Bool.true_and, ↓reduceIte]
    cases v with
    | scalar _ => simp [deltaZero]
    | nullPtr => simp [deltaZero]
    | rcPtr a =>
      unfold deltaSingle
      by_cases h : p = a
      · subst h; simp
      · have h1 : (SlotVal.rcPtr a == SlotVal.rcPtr p) = false := by
          apply beq_false_of_ne; intro hEq; injection hEq with hEq'; exact h hEq'.symm
        simp [h1, beq_false_of_ne h]

theorem countRecordRefsAux_applyUpdate (L : RecordLayout) (fs : RecFields)
    (u : FieldUpdate) (p : Addr) (n : Nat) (hu : u.field < n) :
    (countRecordRefsAux L (applyUpdate fs u) p n : Int) =
      (countRecordRefsAux L fs p n : Int) +
      ((if L.isRcField u.field && (u.val == .rcPtr p) then 1 else 0 : Nat) : Int) +
      decSlotDelta L u.field (fs u.field) p := by
  induction n with
  | zero => exact absurd hu (Nat.not_lt_zero _)
  | succ k ih =>
    simp only [countRecordRefsAux]
    by_cases hEq : k = u.field
    · subst hEq
      have hsame : ∀ m ≤ u.field, countRecordRefsAux L (applyUpdate fs u) p m = countRecordRefsAux L fs p m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ j ihj =>
          simp only [countRecordRefsAux, applyUpdate]
          have hlt : j < u.field := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hm
          have hne : (j == u.field) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
          simp [hne, ihj (Nat.le_of_lt hlt)]
      rw [hsame u.field (Nat.le_refl u.field)]
      simp only [applyUpdate, beq_self_eq_true, ↓reduceIte]
      have hdec := slot_ref_eq_neg_decSlotDelta L u.field (fs u.field) p
      omega
    · have hlt : u.field < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hu) (Ne.symm hEq)
      have hne : (k == u.field) = false := beq_false_of_ne hEq
      have hih := ih hlt
      simp only [applyUpdate, hne, Bool.false_eq_true, ↓reduceIte]
      omega

/--
  Exact Global Perceus RC-Balance Conservation Theorem (Unique Case):
  The final number of references to any address `p` stored in the updated record
  equals the initial references in `fs`, PLUS the owned incoming references in `us`,
  PLUS the signed `fusedUniqueDelta` (which is `-1` for every dropped reference).
  Zero leaked references, zero double-freed references!
-/
theorem rc_balance_conservation_unique (L : RecordLayout) (fs : RecFields)
    (us : UpdateChain) (hin : ChainInBounds L us) (p : Addr) :
    (countRecordRefs L (applyChain fs (fuseChain us)) p : Int) =
      (countRecordRefs L fs p : Int) +
      (countRcPtrUpdates L p us : Int) +
      fusedUniqueDelta L fs us p := by
  rw [applyChain_fuseChain_eq, ← unfusedUniqueDelta_eq_fusedUniqueDelta]
  induction us generalizing fs with
  | nil => simp [applyChain_nil, countRcPtrUpdates, unfusedUniqueDelta, deltaZero]
  | cons u rest ih =>
    have huIn : u.field < L.numFields := hin u List.mem_cons_self
    have hrestIn : ChainInBounds L rest := fun x hx => hin x (List.mem_cons_of_mem u hx)
    simp only [applyChain_cons, countRcPtrUpdates, unfusedUniqueDelta, deltaAdd]
    rw [ih (applyUpdate fs u) hrestIn]
    have hstep := countRecordRefsAux_applyUpdate L fs u p L.numFields huIn
    unfold countRecordRefs at hstep ⊢
    omega

theorem countRecordRefsAux_eq_incFieldsRangeDelta (L : RecordLayout) (fs : RecFields)
    (p : Addr) (n : Nat) :
    (countRecordRefsAux L fs p n : Int) =
      incFieldsRangeDelta L fs (fun _ => true) n p := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [countRecordRefsAux, incFieldsRangeDelta, ↓reduceIte, deltaAdd, ← ih]
    have h1 := slot_ref_eq_neg_decSlotDelta L k (fs k) p
    have h2 := incSlotDelta_add_decSlotDelta L k (fs k) p
    omega

/--
  Exact Global Perceus RC-Balance Conservation Theorem (Shared COW Case):
  For any child address `p ≠ baseAddr`, the references to `p` held by the newly
  allocated record equal the incoming owned references in `us` PLUS `fusedSharedDelta`
  (`+1` for each untouched field holding `p`, `-1` for each shadowed write holding `p`).
-/
theorem rc_balance_conservation_shared (L : RecordLayout) (baseAddr : Addr)
    (fs : RecFields) (u0 : FieldUpdate) (rest : UpdateChain)
    (hin : ChainInBounds L (u0 :: rest)) (p : Addr) (hne : p ≠ baseAddr) :
    (countRecordRefs L (applyChain fs (fuseChain (u0 :: rest))) p : Int) =
      (countRcPtrUpdates L p (u0 :: rest) : Int) +
      fusedSharedDelta L baseAddr fs (u0 :: rest) p := by
  rw [← unfusedSharedDelta_eq_fusedSharedDelta L baseAddr fs u0 rest hin p]
  have huniq := rc_balance_conservation_unique L fs (u0 :: rest) hin p
  rw [← unfusedUniqueDelta_eq_fusedUniqueDelta] at huniq
  unfold unfusedSharedDelta
  simp only [deltaAdd, deltaSingle, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  simp only [unfusedUniqueDelta, deltaAdd] at huniq
  -- Relate `countRecordRefs L fs p` to `incFieldsRangeDelta ... (f != u0.field) + incSlotDelta u0.field`
  have hu0In : u0.field < L.numFields := hin u0 List.mem_cons_self
  have hsplitAll : incFieldsRangeDelta L fs (fun _ => true) L.numFields p =
      incFieldsRangeDelta L fs (fun f => f != u0.field) L.numFields p +
      incSlotDelta L u0.field (fs u0.field) p := by
    have heq : (fun (_ : FieldIdx) => true) = (fun f => (f == u0.field) || (f != u0.field)) := by
      funext f
      by_cases h : f = u0.field
      · subst h; simp
      · simp [beq_false_of_ne h, bne_iff_ne.mpr h]
    rw [heq]
    exact incFieldsRangeDelta_add_single L fs L.numFields u0.field hu0In
            (fun f => f != u0.field) (by simp) p
  have hcnt := countRecordRefsAux_eq_incFieldsRangeDelta L fs p L.numFields
  have hcan := incSlotDelta_add_decSlotDelta L u0.field (fs u0.field) p
  unfold countRecordRefs at huniq ⊢
  omega


/-! ============================================================================
    Part 4: SSA / CFG IR Operational Semantics, Linear Single-Use Pass & Simulation
    ============================================================================ -/

/-- SSA virtual register identifier. -/
abbrev Reg := Nat

/-- Basic-block identifier inside a CFG. -/
abbrev BlockId := Nat

/-- SSA register environment mapping registers to runtime slot values. -/
abbrev Env := Reg → SlotVal

/-- Combined machine state: register file + reference-counted heap. -/
structure MachineState where
  env : Env
  heap : Heap

/-- Update register `r` to `v` in `env`. -/
def Env.set (env : Env) (r : Reg) (v : SlotVal) : Env :=
  fun x => if x == r then v else env x

/-- Resolve a list of `(FieldIdx, Reg)` update pairs against `env`. -/
def resolveUpdates (env : Env) (us : List (FieldIdx × Reg)) : UpdateChain :=
  us.map (fun (f, vr) => { field := f, val := env vr })

/-- SSA IR instruction set with unfused `recordWith` and fused `fusedRecordWith`. -/
inductive Instr where
  | recordWith (dst src : Reg) (field : FieldIdx) (valReg : Reg)
  | fusedRecordWith (dst src : Reg) (updates : List (FieldIdx × Reg))
  | recordGet (dst src : Reg) (field : FieldIdx)
  | constScalar (dst : Reg) (n : Int)
  | copyReg (dst src : Reg)
  deriving DecidableEq, Repr

/-- Big-step operational semantics of a single SSA instruction. -/
def evalInstr (st : MachineState) : Instr → MachineState
  | .recordWith dst src f valReg =>
    match st.env src with
    | .rcPtr a =>
      let (a', H') := recordWithStep st.heap a { field := f, val := st.env valReg }
      { env := st.env.set dst (.rcPtr a'), heap := H' }
    | _ => st
  | .fusedRecordWith dst src updates =>
    match st.env src with
    | .rcPtr a =>
      let chain := resolveUpdates st.env updates
      let (a', H') := execFusedChain st.heap a chain
      { env := st.env.set dst (.rcPtr a'), heap := H' }
    | _ => st
  | .recordGet dst src f =>
    match st.env src with
    | .rcPtr a =>
      match st.heap.objs a with
      | some obj => { st with env := st.env.set dst (obj.fields f) }
      | none => st
    | _ => st
  | .constScalar dst n =>
    { st with env := st.env.set dst (.scalar n) }
  | .copyReg dst src =>
    { st with env := st.env.set dst (st.env src) }

/-- Execute a basic block (sequence of SSA instructions) left-to-right. -/
def evalBlock (st : MachineState) : List Instr → MachineState
  | [] => st
  | i :: rest => evalBlock (evalInstr st i) rest

/-- Inductive big-step operational judgment for basic blocks. -/
inductive StepBlock : MachineState → List Instr → MachineState → Prop where
  | nil (st : MachineState) : StepBlock st [] st
  | cons {st1 st2 st3 : MachineState} {i : Instr} {rest : List Instr} :
      evalInstr st1 i = st2 → StepBlock st2 rest st3 → StepBlock st1 (i :: rest) st3

theorem stepBlock_iff_evalBlock (st1 st2 : MachineState) (b : List Instr) :
    StepBlock st1 b st2 ↔ evalBlock st1 b = st2 := by
  constructor
  · intro h
    induction h with
    | nil _ => rfl
    | cons hev _ ih => simp [evalBlock, hev, ih]
  · intro h
    induction b generalizing st1 with
    | nil =>
      simp only [evalBlock] at h
      subst h
      exact StepBlock.nil st1
    | cons i rest ih =>
      simp only [evalBlock] at h
      exact StepBlock.cons rfl (ih (evalInstr st1 i) h)

theorem evalBlock_append (st : MachineState) (b1 b2 : List Instr) :
    evalBlock st (b1 ++ b2) = evalBlock (evalBlock st b1) b2 := by
  induction b1 generalizing st with
  | nil => rfl
  | cons i rest ih => simp [evalBlock, ih]

/-- Registers read by a single instruction. -/
def instrUses : Instr → List Reg
  | .recordWith _ src _ valReg => [src, valReg]
  | .fusedRecordWith _ src updates => src :: updates.map Prod.snd
  | .recordGet _ src _ => [src]
  | .constScalar _ _ => []
  | .copyReg _ src => [src]

/-- Destination register defined by a single instruction. -/
def instrDef : Instr → Reg
  | .recordWith dst _ _ _ => dst
  | .fusedRecordWith dst _ _ => dst
  | .recordGet dst _ _ => dst
  | .constScalar dst _ => dst
  | .copyReg dst _ => dst

/-- Registers read anywhere in a basic block. -/
def blockUses : List Instr → List Reg
  | [] => []
  | i :: rest => instrUses i ++ blockUses rest

/--
  Two environments agree on a set of registers `S` (`EnvAgreeOn S env1 env2`).
-/
def EnvAgreeOn (S : Reg → Prop) (env1 env2 : Env) : Prop :=
  ∀ r, S r → env1 r = env2 r

theorem resolveUpdates_congr {env1 env2 : Env} {updates : List (FieldIdx × Reg)}
    (h : ∀ p ∈ updates, env1 p.2 = env2 p.2) :
    resolveUpdates env1 updates = resolveUpdates env2 updates := by
  induction updates with
  | nil => rfl
  | cons u rest ih =>
    simp only [resolveUpdates, List.map_cons]
    have h1 : env1 u.2 = env2 u.2 := h u List.mem_cons_self
    have h2 : resolveUpdates env1 rest = resolveUpdates env2 rest :=
      ih (fun p hp => h p (List.mem_cons_of_mem u hp))
    simp only [h1]
    exact congrArg (List.cons _) h2

/--
  Dead-Register Frame Lemma:
  If `env1` and `env2` agree on all registers NOT in `deadSet`, and `i` does not read
  any register in `deadSet`, then `evalInstr` preserves heap equality AND agreement on
  all registers outside `deadSet`!
-/
theorem evalInstr_agree_outside {dead : Reg → Prop} {st1 st2 : MachineState} {i : Instr}
    (hheap : st1.heap = st2.heap)
    (henv : EnvAgreeOn (fun r => ¬ dead r) st1.env st2.env)
    (huses : ∀ r ∈ instrUses i, ¬ dead r) :
    (evalInstr st1 i).heap = (evalInstr st2 i).heap ∧
    EnvAgreeOn (fun r => ¬ dead r) (evalInstr st1 i).env (evalInstr st2 i).env := by
  cases i with
  | recordWith dst src f valReg =>
    have hsrc : st1.env src = st2.env src := henv src (huses src (by simp [instrUses]))
    have hval : st1.env valReg = st2.env valReg := henv valReg (huses valReg (by simp [instrUses]))
    simp only [evalInstr, hsrc, hval, hheap]
    cases st2.env src with
    | scalar _ => exact ⟨hheap, henv⟩
    | nullPtr => exact ⟨hheap, henv⟩
    | rcPtr a =>
      refine ⟨rfl, ?_⟩
      intro r hr
      simp only [Env.set]
      by_cases hEq : r = dst
      · subst hEq; simp
      · simp [beq_false_of_ne hEq, henv r hr]
  | fusedRecordWith dst src updates =>
    have hsrc : st1.env src = st2.env src := henv src (huses src (by simp [instrUses]))
    have hres : resolveUpdates st1.env updates = resolveUpdates st2.env updates := by
      apply resolveUpdates_congr
      intro p hp
      apply henv p.2
      apply huses p.2
      simp only [instrUses, List.mem_cons]
      exact Or.inr (List.mem_map_of_mem hp)
    simp only [evalInstr, hsrc, hres, hheap]
    cases st2.env src with
    | scalar _ => exact ⟨hheap, henv⟩
    | nullPtr => exact ⟨hheap, henv⟩
    | rcPtr a =>
      refine ⟨rfl, ?_⟩
      intro r hr
      simp only [Env.set]
      by_cases hEq : r = dst
      · subst hEq; simp
      · simp [beq_false_of_ne hEq, henv r hr]
  | recordGet dst src f =>
    have hsrc : st1.env src = st2.env src := henv src (huses src (by simp [instrUses]))
    simp only [evalInstr, hsrc, hheap]
    cases st2.env src with
    | scalar _ => exact ⟨hheap, henv⟩
    | nullPtr => exact ⟨hheap, henv⟩
    | rcPtr a =>
      simp only
      cases st2.heap.objs a with
      | none => exact ⟨hheap, henv⟩
      | some obj =>
        refine ⟨rfl, ?_⟩
        intro r hr
        simp only [Env.set]
        by_cases hEq : r = dst
        · subst hEq; simp
        · simp [beq_false_of_ne hEq, henv r hr]
  | constScalar dst n =>
    refine ⟨hheap, ?_⟩
    intro r hr
    simp only [evalInstr, Env.set]
    by_cases hEq : r = dst
    · subst hEq; simp
    · simp [beq_false_of_ne hEq, henv r hr]
  | copyReg dst src =>
    have hsrc : st1.env src = st2.env src := henv src (huses src (by simp [instrUses]))
    refine ⟨hheap, ?_⟩
    intro r hr
    simp only [evalInstr, Env.set, hsrc]
    by_cases hEq : r = dst
    · subst hEq; simp
    · simp [beq_false_of_ne hEq, henv r hr]

theorem evalBlock_agree_outside {dead : Reg → Prop} {st1 st2 : MachineState} {b : List Instr}
    (hheap : st1.heap = st2.heap)
    (henv : EnvAgreeOn (fun r => ¬ dead r) st1.env st2.env)
    (huses : ∀ r ∈ blockUses b, ¬ dead r) :
    (evalBlock st1 b).heap = (evalBlock st2 b).heap ∧
    EnvAgreeOn (fun r => ¬ dead r) (evalBlock st1 b).env (evalBlock st2 b).env := by
  induction b generalizing st1 st2 with
  | nil => exact ⟨hheap, henv⟩
  | cons i rest ih =>
    have hiUses : ∀ r ∈ instrUses i, ¬ dead r :=
      fun r hr => huses r (List.mem_append_left _ hr)
    have hrestUses : ∀ r ∈ blockUses rest, ¬ dead r :=
      fun r hr => huses r (List.mem_append_right _ hr)
    obtain ⟨hh1, he1⟩ := evalInstr_agree_outside hheap henv hiUses
    exact ih hh1 he1 hrestUses

/--
  Expand a linear chain of `recordWith` steps `(dst_i, field_i, valReg_i)` starting
  from `src` into consecutive unfused `Instr.recordWith` instructions.
-/
def expandWithChain (src : Reg) : List (Reg × FieldIdx × Reg) → List Instr
  | [] => []
  | (dst, f, vreg) :: rest => .recordWith dst src f vreg :: expandWithChain dst rest

/-- Final destination register of a non-empty chain (or `src` if empty). -/
def chainFinalDst (src : Reg) : List (Reg × FieldIdx × Reg) → Reg
  | [] => src
  | [(dst, _, _)] => dst
  | (_, _, _) :: rest => chainFinalDst src rest

/-- Intermediate destination registers strictly before the final write. -/
def chainIntermediates : List (Reg × FieldIdx × Reg) → List Reg
  | [] => []
  | [(_, _, _)] => []
  | (dst, _, _) :: rest => dst :: chainIntermediates rest

/-- All destination registers written by `steps`. -/
def chainAllDsts (steps : List (Reg × FieldIdx × Reg)) : List Reg :=
  steps.map Prod.fst

/-- Extract `(FieldIdx × Reg)` pairs for `Instr.fusedRecordWith`. -/
def chainFieldRegs (steps : List (Reg × FieldIdx × Reg)) : List (FieldIdx × Reg) :=
  steps.map (fun (_, f, vr) => (f, vr))

/--
  SSA Non-Clobbering Invariant for a linear `with` chain:
  No destination register written at step `i` equals any value register `vreg` read
  at a strictly later step `j > i`.
-/
def ChainNoClobber : List (Reg × FieldIdx × Reg) → Prop
  | [] => True
  | (dst, _, _) :: rest =>
    (∀ s ∈ rest, dst ≠ s.2.2) ∧ ChainNoClobber rest

/--
  Exact Unfused Chain Evaluation Lemma:
  Executing `expandWithChain src steps` from `(env, H)` where `env src = rcPtr a`
  and `ChainNoClobber steps` holds executes `execUnfusedChain H a (resolveUpdates env (chainFieldRegs steps))`
  and sets `chainFinalDst src steps` to the resulting record pointer, while leaving
  all registers outside `chainAllDsts steps` untouched!
-/
theorem chainFinalDst_nonempty_indep (s1 s2 : Reg) (x : Reg × FieldIdx × Reg)
    (xs : List (Reg × FieldIdx × Reg)) :
    chainFinalDst s1 (x :: xs) = chainFinalDst s2 (x :: xs) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => exact ih y

theorem evalBlock_expandWithChain (st : MachineState) (src : Reg) (a : Addr)
    (steps : List (Reg × FieldIdx × Reg))
    (hsrc : st.env src = .rcPtr a)
    (hnc : ChainNoClobber steps) :
    let res := execUnfusedChain st.heap a (resolveUpdates st.env (chainFieldRegs steps))
    (evalBlock st (expandWithChain src steps)).heap = res.2 ∧
    (evalBlock st (expandWithChain src steps)).env (chainFinalDst src steps) = .rcPtr res.1 ∧
    (∀ r, r ∉ chainAllDsts steps → (evalBlock st (expandWithChain src steps)).env r = st.env r) := by
  induction steps generalizing st src a with
  | nil =>
    simp [expandWithChain, evalBlock, chainFieldRegs, resolveUpdates, execUnfusedChain,
          chainFinalDst, hsrc]
  | cons step rest ih =>
    rcases step with ⟨dst, f, vreg⟩
    obtain ⟨hdisj, hncRest⟩ := hnc
    simp only [expandWithChain, evalBlock, evalInstr, hsrc]
    let p1 := recordWithStep st.heap a { field := f, val := st.env vreg }
    let st1 : MachineState := { env := st.env.set dst (.rcPtr p1.1), heap := p1.2 }
    have hdst1 : st1.env dst = .rcPtr p1.1 := by simp [st1, Env.set]
    have hih := ih st1 dst p1.1 hdst1 hncRest
    have hresEq : resolveUpdates st1.env (chainFieldRegs rest) =
                  resolveUpdates st.env (chainFieldRegs rest) := by
      apply resolveUpdates_congr
      intro q hq
      simp only [chainFieldRegs, List.mem_map] at hq
      rcases hq with ⟨s, hs, rfl⟩
      have hne : s.2.2 ≠ dst := Ne.symm (hdisj s hs)
      simp [st1, Env.set, beq_false_of_ne hne]
    have hcons : resolveUpdates st.env (chainFieldRegs ((dst, f, vreg) :: rest)) =
                 { field := f, val := st.env vreg } :: resolveUpdates st.env (chainFieldRegs rest) := rfl
    rw [hcons, ← hresEq]
    simp only [execUnfusedChain]
    refine ⟨hih.1, ?_, ?_⟩
    · cases rest with
      | nil => exact hih.2.1
      | cons y ys =>
        have hfd : chainFinalDst src ((dst, f, vreg) :: y :: ys) = chainFinalDst dst (y :: ys) := by
          simp only [chainFinalDst]
          exact chainFinalDst_nonempty_indep src dst y ys
        rw [hfd]
        exact hih.2.1
    · intro r hr
      simp only [chainAllDsts, List.map_cons, List.mem_cons, not_or] at hr
      obtain ⟨hrDst, hrRest⟩ := hr
      rw [hih.2.2 r hrRest]
      simp [st1, Env.set, beq_false_of_ne hrDst]

/--
  Main IR Basic-Block Fusion Soundness Theorem:
  Fusing a non-empty linear single-use chain `expandWithChain src steps` followed by `rest`
  into a single `Instr.fusedRecordWith (chainFinalDst src steps) src (chainFieldRegs steps) :: rest`
  produces the **EXACT SAME final heap** and **EXACT SAME register values** on every
  live-out register (outside `chainIntermediates steps`)!
-/
theorem chainAllDsts_sub (src : Reg) (steps : List (Reg × FieldIdx × Reg))
    (hne : steps ≠ []) (r : Reg) (hr : r ∈ chainAllDsts steps) :
    r = chainFinalDst src steps ∨ r ∈ chainIntermediates steps := by
  induction steps with
  | nil => exact absurd rfl hne
  | cons s tl ih =>
    rcases s with ⟨d, f, v⟩
    cases tl with
    | nil =>
      simp only [chainAllDsts, List.map_cons, List.map_nil, List.mem_singleton] at hr
      exact Or.inl hr
    | cons s2 tl2 =>
      have hr' : r = d ∨ r ∈ chainAllDsts (s2 :: tl2) := by
        simpa [chainAllDsts] using hr
      rcases hr' with rfl | htl
      · exact Or.inr List.mem_cons_self
      · rcases ih (by simp) htl with hEq | hmem
        · exact Or.inl hEq
        · exact Or.inr (List.mem_cons_of_mem d hmem)

theorem fuseBlock_chain_sound (st : MachineState) (src : Reg) (a : Addr) (obj : HeapObj)
    (steps : List (Reg × FieldIdx × Reg)) (rest : List Instr) (liveOut : List Reg)
    (hneSteps : steps ≠ [])
    (hsrc : st.env src = .rcPtr a)
    (hobj : st.heap.objs a = some obj)
    (hrcPos : obj.rc ≥ 1)
    (hnc : ChainNoClobber steps)
    (hdeadRest : ∀ r ∈ blockUses rest, r ∉ chainIntermediates steps)
    (hdeadLive : ∀ r ∈ liveOut, r ∉ chainIntermediates steps)
    (hin : ChainInBounds obj.layout (resolveUpdates st.env (chainFieldRegs steps)))
    (hacycBase : AcyclicFrom a obj.fields (resolveUpdates st.env (chainFieldRegs steps)))
    (hacycNext : AcyclicFrom st.heap.nextAddr obj.fields (resolveUpdates st.env (chainFieldRegs steps)))
    (hchild : ∀ p o, p ≠ a → st.heap.objs p = some o →
                o.rc ≥ (resolveUpdates st.env (chainFieldRegs steps)).length + 1)
    (hbaseShared : obj.rc ≥ 2 → obj.rc ≥ (resolveUpdates st.env (chainFieldRegs steps)).length + 1) :
    let dst := chainFinalDst src steps
    let fusedBlock := Instr.fusedRecordWith dst src (chainFieldRegs steps) :: rest
    let unfusedBlock := expandWithChain src steps ++ rest
    (evalBlock st fusedBlock).heap = (evalBlock st unfusedBlock).heap ∧
    (∀ r ∈ liveOut, (evalBlock st fusedBlock).env r = (evalBlock st unfusedBlock).env r) := by
  intro dst fusedBlock unfusedBlock
  have hUnf := evalBlock_expandWithChain st src a steps hsrc hnc
  have hFuseEq : execFusedChain st.heap a (resolveUpdates st.env (chainFieldRegs steps)) =
                 execUnfusedChain st.heap a (resolveUpdates st.env (chainFieldRegs steps)) :=
    fusedChain_sound st.heap a obj (resolveUpdates st.env (chainFieldRegs steps))
      hobj hrcPos hin hacycBase hacycNext hchild hbaseShared
  -- Compare states right after the chain vs right after fusedRecordWith
  let stFused1 := evalInstr st (.fusedRecordWith dst src (chainFieldRegs steps))
  let stUnfused1 := evalBlock st (expandWithChain src steps)
  have hHeap1 : stFused1.heap = stUnfused1.heap := by
    simp only [stFused1, evalInstr, hsrc, hFuseEq]
    exact hUnf.1.symm
  have hAllDstSub := chainAllDsts_sub src steps hneSteps
  have hEnv1 : EnvAgreeOn (fun r => r ∉ chainIntermediates steps) stFused1.env stUnfused1.env := by
    intro r hrNotInter
    simp only [stFused1, evalInstr, hsrc, hFuseEq, Env.set]
    by_cases hEq : r = dst
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte]
      exact hUnf.2.1.symm
    · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
      have hrNotAll : r ∉ chainAllDsts steps := by
        intro hmem
        rcases hAllDstSub r hmem with h1 | h2
        · exact hEq h1
        · exact hrNotInter h2
      exact (hUnf.2.2 r hrNotAll).symm
  have hRest := evalBlock_agree_outside (dead := fun r => r ∈ chainIntermediates steps)
                  hHeap1 hEnv1 hdeadRest
  simp only [fusedBlock, unfusedBlock, evalBlock, evalBlock_append]
  exact ⟨hRest.1, fun r hr => hRest.2 r (hdeadLive r hr)⟩

/-! ### CFG-Level Multi-Block Simulation -/

/-- CFG block terminator. -/
inductive Terminator where
  | ret (r : Reg)
  | jmp (target : BlockId)
  | branch (condReg : Reg) (thenBlk elseBlk : BlockId)
  deriving DecidableEq, Repr

/-- A CFG basic block: instruction sequence plus terminator. -/
structure CfgBlock where
  body : List Instr
  term : Terminator
  deriving DecidableEq, Repr

/-- Control-flow graph mapping block IDs to basic blocks. -/
abbrev Cfg := BlockId → CfgBlock

/-- Registers read by a terminator. -/
def termUses : Terminator → List Reg
  | .ret r => [r]
  | .jmp _ => []
  | .branch c _ _ => [c]

/-- Fuel-bounded big-step CFG execution returning `(returnVal, finalHeap)`. -/
def evalCfg : Nat → Cfg → BlockId → MachineState → Option (SlotVal × Heap)
  | 0, _, _, _ => none
  | fuel + 1, cfg, bid, st =>
    let blk := cfg bid
    let st1 := evalBlock st blk.body
    match blk.term with
    | .ret r => some (st1.env r, st1.heap)
    | .jmp next => evalCfg fuel cfg next st1
    | .branch c t e =>
      match st1.env c with
      | .scalar n => evalCfg fuel cfg (if n == 0 then e else t) st1
      | _ => none

/--
  CFG-Level Simulation Theorem:
  If a CFG transformation `cfg → cfg'` preserves the terminator of every block and
  for every block `b` produces an identical heap and identical values on all live
  registers (covering all registers read by subsequent blocks and terminators),
  then `evalCfg` produces the **EXACT SAME** observable `(returnVal, finalHeap)`
  for every fuel bound and entry block!
-/
theorem evalCfg_simulation (live : Reg → Prop) (cfg1 cfg2 : Cfg)
    (hterm : ∀ bid, (cfg1 bid).term = (cfg2 bid).term)
    (htermLive : ∀ bid r, r ∈ termUses (cfg1 bid).term → live r)
    (hblock : ∀ bid st1 st2,
      st1.heap = st2.heap → EnvAgreeOn live st1.env st2.env →
      (evalBlock st1 (cfg1 bid).body).heap = (evalBlock st2 (cfg2 bid).body).heap ∧
      EnvAgreeOn live (evalBlock st1 (cfg1 bid).body).env (evalBlock st2 (cfg2 bid).body).env)
    (fuel : Nat) (bid : BlockId) (st1 st2 : MachineState)
    (hheap : st1.heap = st2.heap) (henv : EnvAgreeOn live st1.env st2.env) :
    evalCfg fuel cfg1 bid st1 = evalCfg fuel cfg2 bid st2 := by
  induction fuel generalizing bid st1 st2 with
  | zero => rfl
  | succ f ih =>
    simp only [evalCfg, ← hterm bid]
    obtain ⟨hh1, he1⟩ := hblock bid st1 st2 hheap henv
    cases ht : (cfg1 bid).term with
    | ret r =>
      have hr : live r := htermLive bid r (by simp [ht, termUses])
      simp only [he1 r hr, hh1]
    | jmp next =>
      exact ih next _ _ hh1 he1
    | branch c t e =>
      have hc : live c := htermLive bid c (by simp [ht, termUses])
      simp only
      rw [he1 c hc]
      cases (evalBlock st2 (cfg2 bid).body).env c with
      | scalar n => exact ih (if n == 0 then e else t) _ _ hh1 he1
      | rcPtr _ => rfl
      | nullPtr => rfl

/-! ============================================================================
    Part 5: Allocation & RC-Traffic Cost Bounds (Monotonicity & Zero-Waste)
    ============================================================================ -/

/-- Allocations performed by naive always-COW execution of a chain of length `k`. -/
def naiveCowAllocs (us : UpdateChain) : Nat := us.length

/-- Allocations performed by fused unique in-place execution (`0`). -/
def fusedUniqueAllocs (_ : UpdateChain) : Nat := 0

/-- Allocations performed by fused shared execution (`0` if empty, `1` otherwise). -/
def fusedSharedAllocs (us : UpdateChain) : Nat := if us.isEmpty then 0 else 1

theorem fusedUniqueAllocs_zero (us : UpdateChain) : fusedUniqueAllocs us = 0 := rfl

theorem fusedSharedAllocs_le_one (us : UpdateChain) : fusedSharedAllocs us ≤ 1 := by
  unfold fusedSharedAllocs; cases us.isEmpty <;> simp

theorem fusedSharedAllocs_le_naiveCow (us : UpdateChain) :
    fusedSharedAllocs us ≤ naiveCowAllocs us := by
  cases us with
  | nil => simp [fusedSharedAllocs, naiveCowAllocs]
  | cons _ _ => simp [fusedSharedAllocs, naiveCowAllocs]

theorem fusedUniqueAllocs_lt_naiveCow {us : UpdateChain} (hne : us ≠ []) :
    fusedUniqueAllocs us < naiveCowAllocs us := by
  cases us with
  | nil => exact absurd rfl hne
  | cons _ _ => simp [fusedUniqueAllocs, naiveCowAllocs]

/-- Count RC-managed fields `f < n` satisfying `pred f` that hold a non-null `rcPtr`. -/
def countRcIncs (L : RecordLayout) (fs : RecFields) (pred : FieldIdx → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    countRcIncs L fs pred n +
      (if pred n && L.isRcField n && (fs n).asRcPtr.isSome then 1 else 0)

/--
  Monotonicity of RC Increments:
  If `pred1 f = true → pred2 f = true` for all `f < n`, then `countRcIncs` under
  `pred1` is `≤ countRcIncs` under `pred2`.
-/
theorem countRcIncs_mono (L : RecordLayout) (fs : RecFields)
    (pred1 pred2 : FieldIdx → Bool) (n : Nat)
    (himp : ∀ f < n, pred1 f = true → pred2 f = true) :
    countRcIncs L fs pred1 n ≤ countRcIncs L fs pred2 n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [countRcIncs]
    have hprev := ih (fun f hf => himp f (Nat.lt_succ_of_lt hf))
    by_cases h1 : pred1 k = true
    · have h2 : pred2 k = true := himp k (Nat.lt_succ_self k) h1
      simp only [h1, h2]
      omega
    · have h1f : pred1 k = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      omega

/--
  Zero-Waste RC-Traffic Bound (Shared COW Fusion):
  Fused shared execution (`!hasField (u0 :: rest) f`) NEVER performs more child RC
  increments than unfused step-1 COW (`f != u0.field`).
-/
theorem fusedShared_incs_le_unfused (L : RecordLayout) (fs : RecFields)
    (u0 : FieldUpdate) (rest : UpdateChain) :
    countRcIncs L fs (fun f => !hasField (u0 :: rest) f) L.numFields ≤
      countRcIncs L fs (fun f => f != u0.field) L.numFields := by
  apply countRcIncs_mono
  intro f _ hnot
  simp only [Bool.not_eq_true', hasField_cons, Bool.or_eq_false_iff] at hnot
  have hne : f ≠ u0.field := by
    intro hEq; rw [hEq, beq_self_eq_true] at hnot; exact Bool.noConfusion hnot.1
  exact bne_iff_ne.mpr hne

/--
  Strict RC-Traffic Reduction Theorem:
  Whenever `rest` updates at least one in-bounds RC-managed field `f2 ≠ u0.field`
  whose original value `fs f2` is a live `rcPtr`, fused shared execution performs
  **STRICTLY FEWER** RC increments than unfused COW (eliminating the redundant
  `+1` on step 1 and `-1` on the later step)!
-/
theorem countRcIncs_strict_lt (L : RecordLayout) (fs : RecFields)
    (pred1 pred2 : FieldIdx → Bool) (n : Nat) (f2 : FieldIdx)
    (hf2 : f2 < n)
    (himp : ∀ f < n, pred1 f = true → pred2 f = true)
    (h1f : pred1 f2 = false) (h2t : pred2 f2 = true)
    (hrc : L.isRcField f2 = true) (hptr : (fs f2).asRcPtr.isSome = true) :
    countRcIncs L fs pred1 n < countRcIncs L fs pred2 n := by
  induction n with
  | zero => exact absurd hf2 (Nat.not_lt_zero _)
  | succ k ih =>
    simp only [countRcIncs]
    by_cases hEq : k = f2
    · subst hEq
      have hle := countRcIncs_mono L fs pred1 pred2 k (fun f hf => himp f (Nat.lt_succ_of_lt hf))
      simp only [h1f, h2t, hrc, hptr, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hlt : f2 < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hf2) (Ne.symm hEq)
      have hstrict := ih hlt (fun f hf => himp f (Nat.lt_succ_of_lt hf))
      by_cases h1 : pred1 k = true
      · have h2 : pred2 k = true := himp k (Nat.lt_succ_self k) h1
        simp only [h1, h2]
        omega
      · have h1f' : pred1 k = false := Bool.eq_false_iff.mpr h1
        simp only [h1f', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        omega

theorem fusedShared_incs_strictly_less_when_second_rc_field_updated
    (L : RecordLayout) (fs : RecFields) (u0 : FieldUpdate) (rest : UpdateChain)
    (f2 : FieldIdx) (hf2In : f2 < L.numFields) (hne : f2 ≠ u0.field)
    (hhas : hasField rest f2 = true) (hrc : L.isRcField f2 = true)
    (hptr : (fs f2).asRcPtr.isSome = true) :
    countRcIncs L fs (fun f => !hasField (u0 :: rest) f) L.numFields <
      countRcIncs L fs (fun f => f != u0.field) L.numFields := by
  apply countRcIncs_strict_lt L fs _ _ L.numFields f2 hf2In
  · intro f _ hnot
    simp only [Bool.not_eq_true', hasField_cons, Bool.or_eq_false_iff] at hnot
    have hneq : f ≠ u0.field := by
      intro hEq; rw [hEq, beq_self_eq_true] at hnot; exact Bool.noConfusion hnot.1
    exact bne_iff_ne.mpr hneq
  · simp [hasField_cons, hhas]
  · exact bne_iff_ne.mpr hne
  · exact hrc
  · exact hptr

/-! ============================================================================
    Part 6: Concrete Decidable Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Helper 2-field layout where both fields 0 and 1 are RC-managed (`rcMask = 0b11 = 3`). -/
def layout2Rc : RecordLayout := { numFields := 2, rcMask := 3 }

/-- Helper 2-field layout where field 0 is scalar and field 1 is RC (`rcMask = 0b10 = 2`). -/
def layoutScalarRc : RecordLayout := { numFields := 2, rcMask := 2 }

/-- Helper heap with 4 objects: base record at 0 (`rc = baseRc`), children at 1, 2, 3 (`rc = 2`). -/
def mkSampleHeap (baseRc : Nat) (f0 f1 : SlotVal) : Heap :=
  { nextAddr := 4
    objs := fun a =>
      if a == 0 then some { rc := baseRc, layout := layout2Rc,
                            fields := fun f => if f == 0 then f0 else f1 }
      else if a == 1 || a == 2 || a == 3 then
        some { rc := 2, layout := { numFields := 0, rcMask := 0 }, fields := fun _ => .scalar 0 }
      else none }

/--
  Negative Control 1 — Omitting Shadowed RC Child Drop Leaks:
  If a buggy fused unique pass only drops original overwritten fields and forgets to drop
  `shadowedUpdates`, then on `[f0 := rcPtr 2, f0 := rcPtr 3]`, address `2` leaks (`rc = 2`
  instead of `1`!).
-/
def buggyFusedUniqueNoShadowDrop (H : Heap) (baseAddr : Addr) (us : UpdateChain) : Addr × Heap :=
  match H.objs baseAddr with
  | none => (baseAddr, H)
  | some obj =>
    let fused := fuseChain us
    let H1 := H.writeFields baseAddr (applyChain obj.fields fused)
    let H2 := dropOriginalsFor H1 obj.layout obj.fields fused
    (baseAddr, H2)

theorem neg_ctrl_omit_shadowed_rc_drop_leaks :
    ¬ (∀ H baseAddr us,
        (buggyFusedUniqueNoShadowDrop H baseAddr us).2.rcOf 2 =
        (execUnfusedChain H baseAddr us).2.rcOf 2) := by
  intro hall
  let H := mkSampleHeap 1 (.rcPtr 1) (.scalar 0)
  let us : UpdateChain := [{ field := 0, val := .rcPtr 2 }, { field := 0, val := .rcPtr 3 }]
  have h := hall H 0 us
  have hbug : (buggyFusedUniqueNoShadowDrop H 0 us).2.rcOf 2 = 2 := by decide
  have hunf : (execUnfusedChain H 0 us).2.rcOf 2 = 1 := by decide
  omega

/--
  Negative Control 2 — Omitting Original Overwritten RC Child Drop Leaks:
  If a buggy unique in-place pass overwrites fields without dropping the original RC child
  at `f0`, then address `1` leaks (`rc = 2` instead of `1`).
-/
def buggyFusedUniqueNoOrigDrop (H : Heap) (baseAddr : Addr) (us : UpdateChain) : Addr × Heap :=
  match H.objs baseAddr with
  | none => (baseAddr, H)
  | some obj =>
    let H1 := H.writeFields baseAddr (applyChain obj.fields (fuseChain us))
    let H2 := dropUpdates H1 obj.layout (shadowedUpdates us)
    (baseAddr, H2)

theorem neg_ctrl_omit_original_rc_drop_leaks :
    ¬ (∀ H baseAddr us,
        (buggyFusedUniqueNoOrigDrop H baseAddr us).2.rcOf 1 =
        (execUnfusedChain H baseAddr us).2.rcOf 1) := by
  intro hall
  let H := mkSampleHeap 1 (.rcPtr 1) (.scalar 0)
  let us : UpdateChain := [{ field := 0, val := .rcPtr 2 }]
  have h := hall H 0 us
  have hbug : (buggyFusedUniqueNoOrigDrop H 0 us).2.rcOf 1 = 2 := by decide
  have hunf : (execUnfusedChain H 0 us).2.rcOf 1 = 1 := by decide
  omega

/--
  Negative Control 3 — Double-Dropping Overwritten Original Field Underflows RC:
  If a buggy pass drops `obj.fields u.field` for EVERY entry in `us` (instead of deduplicated
  `fuseChain us`), then updating `f0` twice drops original `rcPtr 1` twice (`rc = 0` instead of `1`)!
-/
def buggyFusedUniqueDoubleOrigDrop (H : Heap) (baseAddr : Addr) (us : UpdateChain) : Addr × Heap :=
  match H.objs baseAddr with
  | none => (baseAddr, H)
  | some obj =>
    let H1 := H.writeFields baseAddr (applyChain obj.fields (fuseChain us))
    let H2 := dropOriginalsFor H1 obj.layout obj.fields us
    (baseAddr, H2)

theorem neg_ctrl_double_drop_overwritten_field_underflows :
    ¬ (∀ H baseAddr us,
        (buggyFusedUniqueDoubleOrigDrop H baseAddr us).2.rcOf 1 =
        (execUnfusedChain H baseAddr us).2.rcOf 1) := by
  intro hall
  let H := mkSampleHeap 1 (.rcPtr 1) (.scalar 0)
  let us : UpdateChain := [{ field := 0, val := .rcPtr 2 }, { field := 0, val := .rcPtr 3 }]
  have h := hall H 0 us
  have hbug : (buggyFusedUniqueDoubleOrigDrop H 0 us).2.rcOf 1 = 0 := by decide
  have hunf : (execUnfusedChain H 0 us).2.rcOf 1 = 1 := by decide
  omega

/--
  Negative Control 4 — First-Write-Wins Breaks Last-Write-Wins Field Semantics:
  Deduplicating by keeping the FIRST write to a field instead of the LAST write
  produces the wrong field value on `[f0 := 10, f0 := 20]`.
-/
def buggyFirstWriteWinsAux (seen : List FieldIdx) : UpdateChain → UpdateChain
  | [] => []
  | u :: rest =>
    if seen.contains u.field then buggyFirstWriteWinsAux seen rest
    else u :: buggyFirstWriteWinsAux (u.field :: seen) rest

def buggyFirstWriteWins (us : UpdateChain) : UpdateChain :=
  buggyFirstWriteWinsAux [] us

theorem neg_ctrl_first_write_wins_breaks_semantics :
    ¬ (∀ (fs : RecFields) (us : UpdateChain) (f : FieldIdx),
        applyChain fs (buggyFirstWriteWins us) f = applyChain fs us f) := by
  intro hall
  let fs : RecFields := fun _ => .scalar 0
  let us : UpdateChain := [{ field := 0, val := .scalar 10 }, { field := 0, val := .scalar 20 }]
  have h := hall fs us 0
  have hbug : applyChain fs (buggyFirstWriteWins us) 0 = .scalar 10 := rfl
  have hok : applyChain fs us 0 = .scalar 20 := rfl
  rw [hbug, hok] at h
  cases h

/--
  Negative Control 5 — In-Place Overwrite on a Shared (`rc = 2`) Record Clobbers Aliased Observer:
  Applying `execFusedUnique` when `base.rc = 2` mutates `baseAddr = 0` in place,
  corrupting the aliased reader's view of `base.fields 0` (sees `99` instead of `10`)!
-/
theorem neg_ctrl_inplace_on_shared_record_clobbers_alias :
    ¬ (∀ H baseAddr us,
        let Hbug := (execFusedUnique H baseAddr us).2
        let Hok := (execUnfusedChain H baseAddr us).2
        (Hbug.objs baseAddr).map (fun o => o.fields 0) =
        (Hok.objs baseAddr).map (fun o => o.fields 0)) := by
  intro hall
  let H := mkSampleHeap 2 (.scalar 10) (.scalar 20)
  let us : UpdateChain := [{ field := 0, val := .scalar 99 }]
  have h := hall H 0 us
  dsimp only at h
  have hbug : ((execFusedUnique H 0 us).2.objs 0).map (fun o => o.fields 0) = some (.scalar 99) := by decide
  have hok : ((execUnfusedChain H 0 us).2.objs 0).map (fun o => o.fields 0) = some (.scalar 10) := by decide
  rw [hbug, hok] at h
  cases h

/--
  Negative Control 6 — Fusing Across a Live Intermediate Register Breaks Observer:
  In `r1 = with(r0, 0, 10); r2 = with(r1, 0, 20); r3 = get(r1, 0)`, `r1` is live!
  Fusing `r1` and `r2` into `r2 = fusedWith(r0, [(0, 10), (0, 20)])` leaves `r1` unset,
  so `r3` observes the wrong value (`scalar 0` instead of `scalar 10`)!
-/
theorem neg_ctrl_fuse_live_intermediate_breaks_observer :
    let H := mkSampleHeap 2 (.scalar 5) (.scalar 6)
    let env0 : Env := fun r =>
      if r == 0 then .rcPtr 0
      else if r == 10 then .scalar 10
      else if r == 20 then .scalar 20
      else .scalar 0
    let st0 : MachineState := { env := env0, heap := H }
    let unfused : List Instr :=
      [ .recordWith 1 0 0 10,
        .recordWith 2 1 0 20,
        .recordGet 3 1 0 ]
    let buggyFused : List Instr :=
      [ .fusedRecordWith 2 0 [(0, 10), (0, 20)],
        .recordGet 3 1 0 ]
    (evalBlock st0 buggyFused).env 3 ≠ (evalBlock st0 unfused).env 3 := by
  decide

/--
  Negative Control 7 — Incrementing an Updated Field During Fused Shared Copy Leaks RC:
  If a buggy shared fusion increments ALL fields `f < numFields` instead of only
  untouched fields `!hasField us f`, then `base.f0 = rcPtr 1` gets spuriously incremented
  and leaks (`rc = 3` instead of `2`)!
-/
def buggyFusedSharedIncAll (H : Heap) (baseAddr : Addr) (us : UpdateChain) : Addr × Heap :=
  match H.objs baseAddr with
  | none => (baseAddr, H)
  | some obj =>
    let finalFields := applyChain obj.fields (fuseChain us)
    let H1 := incFieldsRange H obj.layout obj.fields (fun _ => true) obj.layout.numFields
    let H2 := H1.decRc baseAddr
    let H3 := dropUpdates H2 obj.layout (shadowedUpdates us)
    H3.allocObj obj.layout finalFields

theorem neg_ctrl_shared_inc_updated_field_leaks :
    ¬ (∀ H baseAddr us,
        (buggyFusedSharedIncAll H baseAddr us).2.rcOf 1 =
        (execUnfusedChain H baseAddr us).2.rcOf 1) := by
  intro hall
  let H := mkSampleHeap 2 (.rcPtr 1) (.rcPtr 2)
  let us : UpdateChain := [{ field := 0, val := .rcPtr 3 }]
  have h := hall H 0 us
  have hbug : (buggyFusedSharedIncAll H 0 us).2.rcOf 1 = 3 := by decide
  have hunf : (execUnfusedChain H 0 us).2.rcOf 1 = 2 := by decide
  omega

/--
  Negative Control 8 — Dropping a Non-RC Scalar Field Violates RC-Mask Discipline:
  In `layoutScalarRc` (`rcMask = 0b10`), field 0 is a non-RC scalar (`isRcField 0 = false`),
  so `decSlotDelta layoutScalarRc 0` is identically `0` even if a raw pointer-like value
  appeared there, whereas ignoring `rcMask` erroneously decrements `rc`.
-/
def buggyDecSlotIgnoreMask (H : Heap) (v : SlotVal) : Heap :=
  match v with
  | .rcPtr a => H.decRc a
  | _ => H

theorem neg_ctrl_drop_non_rc_scalar_field_unsound :
    let H := mkSampleHeap 1 (.rcPtr 1) (.rcPtr 2)
    (buggyDecSlotIgnoreMask H (.rcPtr 1)).rcOf 1 ≠
      (decSlot H layoutScalarRc 0 (.rcPtr 1)).rcOf 1 := by
  decide

/-! ============================================================================
    Part 7: Executable Kernel-Checked Witnesses & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Witness 1: Unique multi-field chain with shadowing (`f0` overwritten twice, `f1` untouched). -/
theorem witness_unique_shadowed_chain :
    let H := mkSampleHeap 1 (.rcPtr 1) (.rcPtr 2)
    let us : UpdateChain :=
      [ { field := 0, val := .rcPtr 3 },
        { field := 0, val := .scalar 42 } ]
    let resF := execFusedChain H 0 us
    let resU := execUnfusedChain H 0 us
    resF.1 = 0 ∧ resU.1 = 0 ∧
    resF.2.rcOf 0 = 1 ∧ resF.2.rcOf 1 = 1 ∧ resF.2.rcOf 2 = 2 ∧ resF.2.rcOf 3 = 1 ∧
    resF.2.rcOf 1 = resU.2.rcOf 1 ∧ resF.2.rcOf 2 = resU.2.rcOf 2 ∧
    resF.2.rcOf 3 = resU.2.rcOf 3 := by
  decide

/-- Witness 2: Shared COW multi-field chain (`f0` then `f1`) allocates once (`addr = 4`)
    and cancels intermediate `inc`/`dec` on `f1 = rcPtr 2` to exact net delta `0`. -/
theorem witness_shared_cow_chain :
    let H := mkSampleHeap 3 (.rcPtr 1) (.rcPtr 2)
    let us : UpdateChain :=
      [ { field := 0, val := .rcPtr 3 },
        { field := 1, val := .scalar 77 } ]
    let resF := execFusedChain H 0 us
    let resU := execUnfusedChain H 0 us
    resF.1 = 4 ∧ resU.1 = 4 ∧
    resF.2.nextAddr = 5 ∧ resU.2.nextAddr = 5 ∧
    resF.2.rcOf 0 = 2 ∧ resF.2.rcOf 4 = 1 ∧
    resF.2.rcOf 1 = 2 ∧ resF.2.rcOf 2 = 2 ∧ resF.2.rcOf 3 = 2 ∧
    resF.2.rcOf 0 = resU.2.rcOf 0 ∧ resF.2.rcOf 1 = resU.2.rcOf 1 ∧
    resF.2.rcOf 2 = resU.2.rcOf 2 ∧ resF.2.rcOf 3 = resU.2.rcOf 3 := by
  decide

/-- Witness 3: Shared COW with untouched RC field `f1 = rcPtr 2` increments `f1` once
    and drops shadowed `rcPtr 3` once. -/
theorem witness_shared_untouched_and_shadowed :
    let H := mkSampleHeap 3 (.rcPtr 1) (.rcPtr 2)
    let us : UpdateChain :=
      [ { field := 0, val := .rcPtr 3 },
        { field := 0, val := .scalar 99 } ]
    let resF := execFusedChain H 0 us
    let resU := execUnfusedChain H 0 us
    resF.1 = 4 ∧ resU.1 = 4 ∧
    resF.2.rcOf 0 = 2 ∧ resF.2.rcOf 1 = 2 ∧ resF.2.rcOf 2 = 3 ∧ resF.2.rcOf 3 = 1 ∧
    resF.2.rcOf 0 = resU.2.rcOf 0 ∧ resF.2.rcOf 1 = resU.2.rcOf 1 ∧
    resF.2.rcOf 2 = resU.2.rcOf 2 ∧ resF.2.rcOf 3 = resU.2.rcOf 3 := by
  decide

/-- Witness 4: Strict RC-traffic reduction on shared chain updating 2 RC fields. -/
theorem witness_rc_traffic_strict_reduction :
    let fs : RecFields := fun f => if f == 0 then .rcPtr 1 else .rcPtr 2
    let u0 : FieldUpdate := { field := 0, val := .scalar 10 }
    let rest : UpdateChain := [{ field := 1, val := .scalar 20 }]
    countRcIncs layout2Rc fs (fun f => !hasField (u0 :: rest) f) layout2Rc.numFields = 0 ∧
    countRcIncs layout2Rc fs (fun f => f != u0.field) layout2Rc.numFields = 1 := by
  decide

end ZedVerify.WithRecordChainFuseSound

/--
info: 'ZedVerify.WithRecordChainFuseSound.applyChain_fuseChain_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithRecordChainFuseSound.applyChain_fuseChain_eq

/--
info: 'ZedVerify.WithRecordChainFuseSound.unfusedUniqueDelta_eq_fusedUniqueDelta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithRecordChainFuseSound.unfusedUniqueDelta_eq_fusedUniqueDelta

/--
info: 'ZedVerify.WithRecordChainFuseSound.unfusedSharedDelta_eq_fusedSharedDelta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithRecordChainFuseSound.unfusedSharedDelta_eq_fusedSharedDelta

/--
info: 'ZedVerify.WithRecordChainFuseSound.fusedUnique_heap_eq_unfused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithRecordChainFuseSound.fusedUnique_heap_eq_unfused

/--
info: 'ZedVerify.WithRecordChainFuseSound.fusedShared_heap_eq_unfused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithRecordChainFuseSound.fusedShared_heap_eq_unfused

/--
info: 'ZedVerify.WithRecordChainFuseSound.fusedChain_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithRecordChainFuseSound.fusedChain_sound

/--
info: 'ZedVerify.WithRecordChainFuseSound.rc_balance_conservation_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithRecordChainFuseSound.rc_balance_conservation_unique

/--
info: 'ZedVerify.WithRecordChainFuseSound.rc_balance_conservation_shared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithRecordChainFuseSound.rc_balance_conservation_shared

/--
info: 'ZedVerify.WithRecordChainFuseSound.fuseBlock_chain_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithRecordChainFuseSound.fuseBlock_chain_sound

/--
info: 'ZedVerify.WithRecordChainFuseSound.evalCfg_simulation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithRecordChainFuseSound.evalCfg_simulation

/--
info: 'ZedVerify.WithRecordChainFuseSound.neg_ctrl_omit_shadowed_rc_drop_leaks' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithRecordChainFuseSound.neg_ctrl_omit_shadowed_rc_drop_leaks

/--
info: 'ZedVerify.WithRecordChainFuseSound.neg_ctrl_fuse_live_intermediate_breaks_observer' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.WithRecordChainFuseSound.neg_ctrl_fuse_live_intermediate_breaks_observer
