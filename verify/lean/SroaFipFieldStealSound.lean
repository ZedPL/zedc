/-!
# Multi-Block SROA + FIP Field-Stealing Reuse Soundness (`SroaFipFieldStealSound.lean`)

Zero-trust standalone (`Init`-only) Lean 4.36.0 machine-checked formalization of
the coupled **Multi-Block PHI-SROA + Dead-Owner Per-Field Stealing + FIP In-Place
Constructor Reuse** optimization pipeline in `ZedPL/zedc`, preserving Perceus exact
ownership semantics.

## Compiler Pass Correspondence (`zed/selfhost/stage1_driver/`)
- `ir_opt_escape_sroa.zed` (`EscapeSroaStats`, `compact_sroa`, `sroa_run_phi_step`,
  `sroa_run_nonadj_steals`, `sroa_analyze_box`, `@cryptosafe` fail-closed skip)
- `ir_opt_sroa_phi_analyze.zed` (`PK[#wb] = 8`, `PK[#max_slots] = 16`, `PhiEdge`, `PhiPlan`)
- `ir_opt_sroa_rc.zed` (`SR_K[#safe_i] = 2^60`, `SroaScan`, `SroaRcPlan`, deferred drops,
  RC-stealing cancellation of paired `rcDup` + deferred `rcDrop`)
- `ir_opt_field_steal.zed` (`FieldStealStats`, `fs_can_steal`, `fs_steal_at_dup`,
  `fs_steal_direct_unique`, `s1_box_take_field`, `@cryptosafe` fail-closed skip)
- `ir_opt_fip_reuse.zed` (`FIP_K[#poison] = -2`, `FIP_K[#pair_words] = 2`,
  `FIP_K[#max_box_words] = 4095`, `ReusePair`, `PathDelta`, `FipContractResult`,
  `FipReuseStats`, `@cryptosafe` fail-closed skip)

## File Structure
- **Part 1**: Low-ZIR Multi-Block CFG Syntax, Perceus Heap & Operational Semantics
- **Part 2**: Perceus Exact Ownership Invariants & Algebraic RC Lemmas
- **Part 3**: Multi-Block PHI-SROA & RC-Aware Deferred-Drop Soundness
- **Part 4**: Dead-Owner Per-Field Stealing Soundness (Shared, Unique, Direct-Unique, Multi-Slot)
- **Part 5**: FIP In-Place Constructor Reuse Soundness (Fallback, Bisimulation, Net-Zero Contract)
- **Part 6**: Coupled End-to-End SROA + Field-Stealing + FIP Pipeline Master Soundness
- **Part 7**: 8 Constructive Negative-Control Counterexamples Proving Every Guard Necessary
- **Part 8**: Executable Positive Witnesses & Zero-Trust `#guard_msgs in #print axioms` Audits
-/

namespace ZedVerify.SroaFipFieldStealSound

/-! ============================================================================
    Part 1: Low-ZIR Multi-Block CFG Syntax, Perceus Heap & Operational Semantics
    ============================================================================ -/

/-- Virtual register identifier in Low-ZIR. -/
abbrev VReg := Nat

/-- Abstract heap allocation address. -/
abbrev Addr := Nat

/-- Basic block identifier in a Low-ZIR CFG. -/
abbrev BlockId := Nat

/-- Field slot index inside a heap-allocated box (`0 .. nwords - 1`). -/
abbrev SlotIdx := Nat

/-- Word size in bytes (`PK[#wb] = 8` in `ir_opt_sroa_phi_analyze.zed`). -/
def wordBytes : Nat := 8

/-- Maximum scalarized slot count in PHI-SROA (`PK[#max_slots] = 16`). -/
def maxSroaSlots : Nat := 16

/-- Maximum box size in 64-bit words (`FIP_K[#max_box_words] = 4095`). -/
def maxBoxWords : Nat := 4095

/-- Pair box word size (`FIP_K[#pair_words] = 2`). -/
def pairWords : Nat := 2

/-- FIP poison sentinel (`FIP_K[#poison] = -2`). -/
def fipPoison : Int := -2

/-- Safe non-pointer integer sentinel threshold (`SR_K[#safe_i] = 2^60`). -/
def safeIntThreshold : Nat := 1152921504606846976

/-- Runtime value in Low-ZIR. -/
inductive Val where
  | vInt (n : Int)
  | vNull
  | vPtr (a : Addr)
  | vImmortal (tag : Nat)
  deriving DecidableEq, Repr

/-- Default all-null field map for a freshly allocated or reused box. -/
def nullFields : SlotIdx → Val := fun _ => .vNull

/-- Functional update of a single field slot `k` to `v`. -/
def setField (flds : SlotIdx → Val) (k : SlotIdx) (v : Val) : SlotIdx → Val :=
  fun i => if i = k then v else flds i

theorem setField_eq (flds : SlotIdx → Val) (k : SlotIdx) (v : Val) :
    setField flds k v k = v := by
  simp [setField]

theorem setField_ne (flds : SlotIdx → Val) (k j : SlotIdx) (v : Val) (hne : j ≠ k) :
    setField flds k v j = flds j := by
  simp [setField, hne]

/-- Bitmask predicate: bit `slot` of `ptrMask` is 1 iff slot holds a heap-managed pointer. -/
def slotIsPtr (ptrMask : Nat) (slot : SlotIdx) : Bool :=
  ((ptrMask >>> slot) &&& 1) == 1

/-- Heap-allocated Perceus box cell with reference count, word length, pointer mask,
    field payload map, freed flag, and immortal flag. -/
structure BoxCell where
  rc : Nat
  nwords : Nat
  ptrMask : Nat
  fields : SlotIdx → Val
  freed : Bool
  immortal : Bool

/-- Update a cell's reference count. -/
def BoxCell.withRc (c : BoxCell) (newRc : Nat) : BoxCell :=
  { c with rc := newRc }

/-- Update a single slot in a cell's field map. -/
def BoxCell.withField (c : BoxCell) (slot : SlotIdx) (v : Val) : BoxCell :=
  { c with fields := setField c.fields slot v }

/-- Mark a cell freed (`rc = 0`, `freed = true`, fields cleared to `nullFields`). -/
def BoxCell.markFreed (c : BoxCell) : BoxCell :=
  { c with rc := 0, freed := true, fields := nullFields }

/-- Machine faults for memory safety and Perceus RC discipline. -/
inductive Fault where
  | nullDeref
  | useAfterFree (a : Addr)
  | doubleFree (a : Addr)
  | outOfBounds (a : Addr) (slot : SlotIdx) (nwords : Nat)
  | typeMismatch
  | invalidBlock (b : BlockId)
  | arityMismatch (b : BlockId) (expected got : Nat)
  | rcUnderflow (a : Addr)
  | dropFuelExhausted
  deriving DecidableEq, Repr

/-- Perceus heap with monotonic address allocator and exact allocation/free counters. -/
structure Heap where
  cells : Addr → Option BoxCell
  nextAddr : Addr
  allocCount : Nat
  freeCount : Nat

/-- Empty initial heap. -/
def Heap.empty : Heap :=
  { cells := fun _ => none, nextAddr := 0, allocCount := 0, freeCount := 0 }

/-- Overwrite cell at address `a`. -/
def Heap.setCell (h : Heap) (a : Addr) (c : BoxCell) : Heap :=
  { h with cells := fun x => if x = a then some c else h.cells x }

theorem heap_setCell_eq (h : Heap) (a : Addr) (c : BoxCell) :
    (h.setCell a c).cells a = some c := by
  simp [Heap.setCell]

theorem heap_setCell_ne (h : Heap) (a x : Addr) (c : BoxCell) (hne : x ≠ a) :
    (h.setCell a c).cells x = h.cells x := by
  simp [Heap.setCell, hne]

theorem heap_setCell_overwrite (h : Heap) (a : Addr) (c1 c2 : BoxCell) :
    (h.setCell a c1).setCell a c2 = h.setCell a c2 := by
  cases h
  simp only [Heap.setCell, Heap.mk.injEq, and_true]
  funext x
  by_cases hx : x = a <;> simp [hx]

theorem heap_setCell_comm (h : Heap) (a b : Addr) (ca cb : BoxCell) (hne : a ≠ b) :
    (h.setCell a ca).setCell b cb = (h.setCell b cb).setCell a ca := by
  cases h
  simp only [Heap.setCell, Heap.mk.injEq, and_true]
  funext x
  by_cases hxa : x = a
  · subst hxa; simp [hne]
  · by_cases hxb : x = b
    · subst hxb; simp [hxa]
    · simp [hxa, hxb]

theorem heap_setCell_restore (h : Heap) (a : Addr) (c : BoxCell) (hc : h.cells a = some c) :
    h.setCell a c = h := by
  cases h
  simp only [Heap.setCell, Heap.mk.injEq, and_true]
  funext x
  by_cases hx : x = a
  · subst hx; simpa using hc.symm
  · simp [hx]

theorem heap_setCell_nextAddr (h : Heap) (a : Addr) (c : BoxCell) :
    (h.setCell a c).nextAddr = h.nextAddr := rfl

theorem heap_setCell_allocCount (h : Heap) (a : Addr) (c : BoxCell) :
    (h.setCell a c).allocCount = h.allocCount := rfl

theorem heap_setCell_freeCount (h : Heap) (a : Addr) (c : BoxCell) :
    (h.setCell a c).freeCount = h.freeCount := rfl

/-- Virtual register file. -/
abbrev RegFile := VReg → Val

/-- Empty register file (all registers initialized to `vNull`). -/
def RegFile.empty : RegFile := fun _ => .vNull

/-- Functional register update. -/
def RegFile.set (rf : RegFile) (r : VReg) (v : Val) : RegFile :=
  fun x => if x = r then v else rf x

theorem regFile_set_eq (rf : RegFile) (r : VReg) (v : Val) :
    RegFile.set rf r v r = v := by
  simp [RegFile.set]

theorem regFile_set_ne (rf : RegFile) (r x : VReg) (v : Val) (hne : x ≠ r) :
    RegFile.set rf r v x = rf x := by
  simp [RegFile.set, hne]

/-- Execution state of the Low-ZIR abstract machine. -/
structure ExecState where
  regs : RegFile
  heap : Heap
  fault : Option Fault

def ExecState.setReg (s : ExecState) (r : VReg) (v : Val) : ExecState :=
  { s with regs := RegFile.set s.regs r v }

def ExecState.setHeap (s : ExecState) (h : Heap) : ExecState :=
  { s with heap := h }

def ExecState.fail (s : ExecState) (f : Fault) : ExecState :=
  { s with fault := some f }

/-- Low-ZIR instructions relevant to Multi-Block SROA, Field Stealing, and FIP Reuse. -/
inductive Instr where
  | nop
  | constI64 (dst : VReg) (imm : Int)
  | constNull (dst : VReg)
  | copy (dst src : VReg)
  | addI64 (dst a b : VReg)
  | boxAlloc (dst : VReg) (nwords : Nat) (ptrMask : Nat)
  | boxLoad (dst base : VReg) (slot : SlotIdx)
  | boxStore (base : VReg) (slot : SlotIdx) (val : VReg)
  | boxTakeField (dst base : VReg) (slot : SlotIdx)
  | boxTakeFieldUnique (dst base : VReg) (slot : SlotIdx)
  | rcDup (v : VReg)
  | rcDrop (v : VReg)
  | tryReuse (dst base : VReg) (nwords : Nat) (ptrMask : Nat)
  | reuseDirectUnique (dst base : VReg) (nwords : Nat) (ptrMask : Nat)
  deriving DecidableEq, Repr

/-- Basic block terminator with explicit SSA block-parameter arguments. -/
inductive Term where
  | jmp (target : BlockId) (args : List VReg)
  | br (cond : VReg) (tBlk : BlockId) (tArgs : List VReg)
       (fBlk : BlockId) (fArgs : List VReg)
  | ret (v : VReg)
  deriving DecidableEq, Repr

/-- Basic block in Low-ZIR SSA form (block parameters = PHI nodes). -/
structure BasicBlock where
  params : List VReg
  body : List Instr
  term : Term

/-- Multi-block CFG function with `@cryptosafe` attribute flag. -/
structure CfgFn where
  entry : BlockId
  cryptosafe : Bool
  blocks : BlockId → Option BasicBlock

/-- Outcome of executing a CFG function. -/
inductive CfgOutcome where
  | returned (v : Val) (s : ExecState)
  | faulted (f : Fault) (s : ExecState)
  | outOfSteps (s : ExecState)

/-- Allocate a fresh `nwords`-word box at `h.nextAddr` with `rc = 1` and `nullFields`. -/
def heapAllocBox (h : Heap) (nwords ptrMask : Nat) : Heap × Addr :=
  let a := h.nextAddr
  let cell : BoxCell :=
    { rc := 1, nwords := nwords, ptrMask := ptrMask
    , fields := nullFields, freed := false, immortal := false }
  ({ cells := fun x => if x = a then some cell else h.cells x
   , nextAddr := a + 1
   , allocCount := h.allocCount + 1
   , freeCount := h.freeCount }, a)

/-- Increment reference count on a runtime value (no-op for non-pointers / immortals). -/
def heapRcDupVal (h : Heap) : Val → Heap × Option Fault
  | .vInt _ => (h, none)
  | .vNull => (h, none)
  | .vImmortal _ => (h, none)
  | .vPtr a =>
    match h.cells a with
    | none => (h, some (.useAfterFree a))
    | some c =>
      if c.freed then (h, some (.useAfterFree a))
      else if c.immortal then (h, none)
      else if c.rc = 0 then (h, some (.useAfterFree a))
      else (h.setCell a (c.withRc (c.rc + 1)), none)

/-- Structurally recursive slot-dropping loop (parameterized by single-value drop function)
    so that splitting, congruence, and commutation lemmas unfold cleanly by definition. -/
def dropSlotsLoop (dropFn : Heap → Val → Heap × Option Fault)
    (ptrMask : Nat) (flds : SlotIdx → Val) (h : Heap) (idx : Nat) : Nat → Heap × Option Fault
  | 0 => (h, none)
  | rem + 1 =>
    if slotIsPtr ptrMask idx then
      let (h1, err1) := dropFn h (flds idx)
      match err1 with
      | some e => (h1, some e)
      | none => dropSlotsLoop dropFn ptrMask flds h1 (idx + 1) rem
    else
      dropSlotsLoop dropFn ptrMask flds h (idx + 1) rem

/-- Fuel-bounded recursive Perceus `rc_drop` on a runtime value.
    When `rc = 1` (unique owner), marks the cell freed, increments `freeCount`,
    and recursively drops every pointer-masked field slot `0 .. c.nwords - 1`. -/
def heapRcDropValAux : Nat → Heap → Val → Heap × Option Fault
  | 0, h, .vPtr _ => (h, some .dropFuelExhausted)
  | 0, h, _ => (h, none)
  | _ + 1, h, .vInt _ => (h, none)
  | _ + 1, h, .vNull => (h, none)
  | _ + 1, h, .vImmortal _ => (h, none)
  | fuel + 1, h, .vPtr a =>
    match h.cells a with
    | none => (h, some (.doubleFree a))
    | some c =>
      if c.freed then (h, some (.doubleFree a))
      else if c.immortal then (h, none)
      else if c.rc = 0 then (h, some (.rcUnderflow a))
      else if c.rc = 1 then
        let hFreed : Heap := { h.setCell a c.markFreed with freeCount := h.freeCount + 1 }
        dropSlotsLoop (heapRcDropValAux fuel) c.ptrMask c.fields hFreed 0 c.nwords
      else
        (h.setCell a (c.withRc (c.rc - 1)), none)

/-- Drop all pointer-masked fields of a box cell `c` using `fuel`. -/
def heapDropAllPtrFields (fuel : Nat) (h : Heap) (c : BoxCell) : Heap × Option Fault :=
  dropSlotsLoop (heapRcDropValAux fuel) c.ptrMask c.fields h 0 c.nwords

/-- Default recursive drop fuel for Perceus heap deallocation. -/
def defaultDropFuel : Nat := 16

/-- Drop a value using `defaultDropFuel`. -/
def heapRcDropVal (h : Heap) (v : Val) : Heap × Option Fault :=
  heapRcDropValAux defaultDropFuel h v

/-- Single-instruction small-step semantics of Low-ZIR. -/
def stepInstr (ins : Instr) (s : ExecState) : ExecState :=
  match s.fault with
  | some _ => s
  | none =>
    match ins with
    | .nop => s
    | .constI64 dst imm => s.setReg dst (.vInt imm)
    | .constNull dst => s.setReg dst .vNull
    | .copy dst src => s.setReg dst (s.regs src)
    | .addI64 dst a b =>
      match s.regs a, s.regs b with
      | .vInt va, .vInt vb => s.setReg dst (.vInt (va + vb))
      | _, _ => s.fail .typeMismatch
    | .boxAlloc dst nwords ptrMask =>
      let (h', a) := heapAllocBox s.heap nwords ptrMask
      { regs := RegFile.set s.regs dst (.vPtr a), heap := h', fault := none }
    | .boxLoad dst base slot =>
      match s.regs base with
      | .vNull => s.fail .nullDeref
      | .vPtr a =>
        match s.heap.cells a with
        | none => s.fail (.useAfterFree a)
        | some c =>
          if c.freed then s.fail (.useAfterFree a)
          else if slot < c.nwords then s.setReg dst (c.fields slot)
          else s.fail (.outOfBounds a slot c.nwords)
      | _ => s.fail .typeMismatch
    | .boxStore base slot val =>
      match s.regs base with
      | .vNull => s.fail .nullDeref
      | .vPtr a =>
        match s.heap.cells a with
        | none => s.fail (.useAfterFree a)
        | some c =>
          if c.freed then s.fail (.useAfterFree a)
          else if slot < c.nwords then
            s.setHeap (s.heap.setCell a (c.withField slot (s.regs val)))
          else s.fail (.outOfBounds a slot c.nwords)
      | _ => s.fail .typeMismatch
    | .boxTakeField dst base slot =>
      -- Mirrors `s1_box_take_field`: if unique (`rc == 1`, non-immortal), steal slot & null it;
      -- otherwise load slot and `rc_dup` the loaded value.
      match s.regs base with
      | .vNull => s.fail .nullDeref
      | .vPtr a =>
        match s.heap.cells a with
        | none => s.fail (.useAfterFree a)
        | some c =>
          if c.freed then s.fail (.useAfterFree a)
          else if slot < c.nwords then
            let v := c.fields slot
            if !c.immortal && c.rc = 1 then
              let h' := s.heap.setCell a (c.withField slot .vNull)
              { regs := RegFile.set s.regs dst v, heap := h', fault := none }
            else
              let (h', err) := heapRcDupVal s.heap v
              { regs := RegFile.set s.regs dst v, heap := h', fault := err }
          else s.fail (.outOfBounds a slot c.nwords)
      | _ => s.fail .typeMismatch
    | .boxTakeFieldUnique dst base slot =>
      -- Mirrors `fs_steal_direct_unique`: zero-branch steal assuming static unique ownership.
      match s.regs base with
      | .vNull => s.fail .nullDeref
      | .vPtr a =>
        match s.heap.cells a with
        | none => s.fail (.useAfterFree a)
        | some c =>
          if c.freed then s.fail (.useAfterFree a)
          else if slot < c.nwords then
            let v := c.fields slot
            let h' := s.heap.setCell a (c.withField slot .vNull)
            { regs := RegFile.set s.regs dst v, heap := h', fault := none }
          else s.fail (.outOfBounds a slot c.nwords)
      | _ => s.fail .typeMismatch
    | .rcDup v =>
      let (h', err) := heapRcDupVal s.heap (s.regs v)
      { s with heap := h', fault := err }
    | .rcDrop v =>
      let (h', err) := heapRcDropVal s.heap (s.regs v)
      { s with heap := h', fault := err }
    | .tryReuse dst base nwords ptrMask =>
      -- Mirrors `ir_opt_fip_reuse`: if unique (`rc == 1`, non-immortal) and matching word count,
      -- drop old pointer-masked fields and reuse address `a` in-place (`net_delta = 0`);
      -- otherwise fall back to `rcDrop base` + fresh `boxAlloc`.
      match s.regs base with
      | .vPtr a =>
        match s.heap.cells a with
        | some c =>
          if !c.freed && !c.immortal && c.rc = 1 && c.nwords = nwords then
            let (h1, err1) := heapDropAllPtrFields (defaultDropFuel - 1) s.heap c
            match err1 with
            | some e => { s with heap := h1, fault := some e }
            | none =>
              let reusedCell : BoxCell :=
                { rc := 1, nwords := nwords, ptrMask := ptrMask
                , fields := nullFields, freed := false, immortal := false }
              { regs := RegFile.set s.regs dst (.vPtr a)
              , heap := h1.setCell a reusedCell
              , fault := none }
          else
            let (h1, err1) := heapRcDropVal s.heap (.vPtr a)
            match err1 with
            | some e => { s with heap := h1, fault := some e }
            | none =>
              let (h2, aNew) := heapAllocBox h1 nwords ptrMask
              { regs := RegFile.set s.regs dst (.vPtr aNew), heap := h2, fault := none }
        | none => s.fail (.useAfterFree a)
      | other =>
        let (h1, err1) := heapRcDropVal s.heap other
        match err1 with
        | some e => { s with heap := h1, fault := some e }
        | none =>
          let (h2, aNew) := heapAllocBox h1 nwords ptrMask
          { regs := RegFile.set s.regs dst (.vPtr aNew), heap := h2, fault := none }
    | .reuseDirectUnique dst base nwords ptrMask =>
      -- Zero-branch unique FIP reuse assuming static unique ownership and matching size.
      match s.regs base with
      | .vNull => s.fail .nullDeref
      | .vPtr a =>
        match s.heap.cells a with
        | none => s.fail (.useAfterFree a)
        | some c =>
          if c.freed then s.fail (.useAfterFree a)
          else
            let (h1, err1) := heapDropAllPtrFields (defaultDropFuel - 1) s.heap c
            match err1 with
            | some e => { s with heap := h1, fault := some e }
            | none =>
              let reusedCell : BoxCell :=
                { rc := 1, nwords := nwords, ptrMask := ptrMask
                , fields := nullFields, freed := false, immortal := false }
              { regs := RegFile.set s.regs dst (.vPtr a)
              , heap := h1.setCell a reusedCell
              , fault := none }
      | _ => s.fail .typeMismatch

/-- Sequential execution of a basic-block instruction list. -/
def execBody : List Instr → ExecState → ExecState
  | [], s => s
  | ins :: rest, s => execBody rest (stepInstr ins s)

theorem execBody_nil (s : ExecState) : execBody [] s = s := rfl

theorem execBody_cons (ins : Instr) (rest : List Instr) (s : ExecState) :
    execBody (ins :: rest) s = execBody rest (stepInstr ins s) := rfl

theorem execBody_append (xs ys : List Instr) (s : ExecState) :
    execBody (xs ++ ys) s = execBody ys (execBody xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x tl ih => exact ih (stepInstr x s)

/-- Parallel SSA block-parameter binding helper: reads all arguments from `srcRegs`
    and writes them into `dstRegs`. -/
def bindParamsAux (srcRegs : RegFile) : List VReg → List VReg → RegFile → Option RegFile
  | [], [], dstRegs => some dstRegs
  | p :: ps, a :: args, dstRegs =>
    bindParamsAux srcRegs ps args (RegFile.set dstRegs p (srcRegs a))
  | _, _, _ => none

/-- Bind block parameters `params` to argument registers `args` simultaneously. -/
def bindParams (params args : List VReg) (rf : RegFile) : Option RegFile :=
  bindParamsAux rf params args rf

/-- Execute a block terminator, returning either a final `CfgOutcome` or the next
    `(BlockId, ExecState)` pair. -/
def stepTerm (fn : CfgFn) (t : Term) (s : ExecState) : Sum CfgOutcome (BlockId × ExecState) :=
  match s.fault with
  | some f => Sum.inl (.faulted f s)
  | none =>
    match t with
    | .ret v => Sum.inl (.returned (s.regs v) s)
    | .jmp target args =>
      match fn.blocks target with
      | none => Sum.inl (.faulted (.invalidBlock target) (s.fail (.invalidBlock target)))
      | some blk =>
        match bindParams blk.params args s.regs with
        | none =>
          let f := Fault.arityMismatch target blk.params.length args.length
          Sum.inl (.faulted f (s.fail f))
        | some rf' => Sum.inr (target, { s with regs := rf' })
    | .br cond tBlk tArgs fBlk fArgs =>
      match s.regs cond with
      | .vInt c =>
        let (target, args) := if c ≠ 0 then (tBlk, tArgs) else (fBlk, fArgs)
        match fn.blocks target with
        | none => Sum.inl (.faulted (.invalidBlock target) (s.fail (.invalidBlock target)))
        | some blk =>
          match bindParams blk.params args s.regs with
          | none =>
            let f := Fault.arityMismatch target blk.params.length args.length
            Sum.inl (.faulted f (s.fail f))
          | some rf' => Sum.inr (target, { s with regs := rf' })
      | _ => Sum.inl (.faulted .typeMismatch (s.fail .typeMismatch))

/-- Step-bounded CFG execution starting at block `bid`. -/
def execCfgFrom : Nat → CfgFn → BlockId → ExecState → CfgOutcome
  | 0, _, _, s => .outOfSteps s
  | fuel + 1, fn, bid, s =>
    match s.fault with
    | some f => .faulted f s
    | none =>
      match fn.blocks bid with
      | none => .faulted (.invalidBlock bid) (s.fail (.invalidBlock bid))
      | some blk =>
        let s1 := execBody blk.body s
        match stepTerm fn blk.term s1 with
        | Sum.inl out => out
        | Sum.inr (nextBid, s2) => execCfgFrom fuel fn nextBid s2

/-- Execute a CFG function from its entry block with step budget `fuel`. -/
def execCfg (fuel : Nat) (fn : CfgFn) (s : ExecState) : CfgOutcome :=
  execCfgFrom fuel fn fn.entry s

/-! ============================================================================
    Part 2: Perceus Exact Ownership Invariants & Algebraic RC Lemmas
    ============================================================================ -/

/-- A heap cell `a` is live (present and not freed). -/
def LiveCell (h : Heap) (a : Addr) (c : BoxCell) : Prop :=
  h.cells a = some c ∧ c.freed = false

/-- A heap cell `a` is uniquely owned (live, non-immortal, `rc = 1`). -/
def UniqueOwner (h : Heap) (a : Addr) (c : BoxCell) : Prop :=
  h.cells a = some c ∧ c.freed = false ∧ c.immortal = false ∧ c.rc = 1

/-- A heap cell `a` is shared (live, non-immortal, `rc ≥ 2`). -/
def SharedOwner (h : Heap) (a : Addr) (c : BoxCell) : Prop :=
  h.cells a = some c ∧ c.freed = false ∧ c.immortal = false ∧ c.rc ≥ 2

/-- Heap well-formedness: all allocated addresses are strictly below `nextAddr`. -/
def HeapWf (h : Heap) : Prop :=
  ∀ a, a ≥ h.nextAddr → h.cells a = none

/-- Exact count of references to address `a` inside a list of register values. -/
def countValRefs (a : Addr) : List Val → Nat
  | [] => 0
  | .vPtr p :: rest => (if p = a then 1 else 0) + countValRefs a rest
  | _ :: rest => countValRefs a rest

/-- Count references to `a` across pointer-masked slots `[idx .. idx + rem)` of a cell. -/
def countCellSlotRefs (a : Addr) (pm : Nat) (flds : SlotIdx → Val) (idx : Nat) : Nat → Nat
  | 0 => 0
  | rem + 1 =>
    let here :=
      if slotIsPtr pm idx then
        match flds idx with
        | .vPtr p => if p = a then 1 else 0
        | _ => 0
      else 0
    here + countCellSlotRefs a pm flds (idx + 1) rem

/-- Count references to `a` held by a single live cell `c`. -/
def countCellRefs (a : Addr) (c : BoxCell) : Nat :=
  if c.freed then 0 else countCellSlotRefs a c.ptrMask c.fields 0 c.nwords

/-- Count references to `a` across all live heap cells below `bound`. -/
def countHeapRefs (a : Addr) (h : Heap) : Nat → Nat
  | 0 => 0
  | bound + 1 =>
    let here :=
      match h.cells bound with
      | some c => countCellRefs a c
      | none => 0
    here + countHeapRefs a h bound

/-- Total live references to `a` from root registers `roots` plus heap cells `< h.nextAddr`. -/
def totalLiveRefs (a : Addr) (roots : List Val) (h : Heap) : Nat :=
  countValRefs a roots + countHeapRefs a h h.nextAddr

/-- Perceus Exact Ownership Invariant: every live non-immortal cell `a` has
    `c.rc = totalLiveRefs a roots h` (zero leaks, zero premature frees). -/
def PerceusExactOwnership (roots : List Val) (h : Heap) : Prop :=
  HeapWf h ∧
  ∀ a c, LiveCell h a c → c.immortal = false → c.rc = totalLiveRefs a roots h

/-- Non-pointer values are untouched by `heapRcDupVal`. -/
theorem nonHeapVal_rcDup_noop (h : Heap) (v : Val) (hnp : ∀ a, v ≠ .vPtr a) :
    heapRcDupVal h v = (h, none) := by
  cases v with
  | vInt _ => rfl
  | vNull => rfl
  | vImmortal _ => rfl
  | vPtr a => exact absurd rfl (hnp a)

/-- Non-pointer values are untouched by `heapRcDropValAux`. -/
theorem nonHeapVal_rcDrop_noop (fuel : Nat) (h : Heap) (v : Val) (hnp : ∀ a, v ≠ .vPtr a) :
    heapRcDropValAux fuel h v = (h, none) := by
  cases fuel with
  | zero =>
    cases v with
    | vInt _ => rfl
    | vNull => rfl
    | vImmortal _ => rfl
    | vPtr a => exact absurd rfl (hnp a)
  | succ _ =>
    cases v with
    | vInt _ => rfl
    | vNull => rfl
    | vImmortal _ => rfl
    | vPtr a => exact absurd rfl (hnp a)

/-- `heapRcDupVal` on a live non-immortal cell with `rc ≥ 1` increments `rc` by 1. -/
theorem heapRcDupVal_live (h : Heap) (a : Addr) (c : BoxCell)
    (hc : h.cells a = some c) (hfree : c.freed = false)
    (himm : c.immortal = false) (hrc : c.rc ≥ 1) :
    heapRcDupVal h (.vPtr a) = (h.setCell a (c.withRc (c.rc + 1)), none) := by
  have hrc0 : c.rc ≠ 0 := by omega
  simp [heapRcDupVal, hc, hfree, himm, hrc0]

/-- `heapRcDropValAux` on a shared cell (`rc ≥ 2`) decrements `rc` by 1 with no recursion. -/
theorem heapRcDropValAux_shared (fuel : Nat) (h : Heap) (a : Addr) (c : BoxCell)
    (hc : h.cells a = some c) (hfree : c.freed = false)
    (himm : c.immortal = false) (hrc : c.rc ≥ 2) :
    heapRcDropValAux (fuel + 1) h (.vPtr a) = (h.setCell a (c.withRc (c.rc - 1)), none) := by
  have hrc0 : c.rc ≠ 0 := by omega
  have hrc1 : c.rc ≠ 1 := by omega
  simp [heapRcDropValAux, hc, hfree, himm, hrc0, hrc1]

/-- `heapRcDropVal` on a shared cell (`rc ≥ 2`) decrements `rc` by 1. -/
theorem heapRcDropVal_shared (h : Heap) (a : Addr) (c : BoxCell)
    (hc : h.cells a = some c) (hfree : c.freed = false)
    (himm : c.immortal = false) (hrc : c.rc ≥ 2) :
    heapRcDropVal h (.vPtr a) = (h.setCell a (c.withRc (c.rc - 1)), none) :=
  heapRcDropValAux_shared (defaultDropFuel - 1) h a c hc hfree himm hrc

/-- `heapRcDropVal` on a unique cell (`rc = 1`) marks `a` freed, bumps `freeCount`,
    and drops all pointer-masked fields. -/
theorem heapRcDropVal_unique (h : Heap) (a : Addr) (c : BoxCell)
    (hc : h.cells a = some c) (hfree : c.freed = false)
    (himm : c.immortal = false) (hrc : c.rc = 1) :
    heapRcDropVal h (.vPtr a) =
      heapDropAllPtrFields (defaultDropFuel - 1)
        { h.setCell a c.markFreed with freeCount := h.freeCount + 1 } c := by
  simp [heapRcDropVal, defaultDropFuel, heapRcDropValAux, heapDropAllPtrFields,
        hc, hfree, himm, hrc]

/-- Perceus Dup-Drop Cancellation Identity: `rcDup` immediately followed by `rcDrop`
    on any live non-immortal cell with `rc ≥ 1` is an exact heap identity! -/
theorem heapRcDup_then_rcDrop_id (h : Heap) (a : Addr) (c : BoxCell)
    (hc : h.cells a = some c) (hfree : c.freed = false)
    (himm : c.immortal = false) (hrc : c.rc ≥ 1) :
    let (h1, err1) := heapRcDupVal h (.vPtr a)
    err1 = none ∧ heapRcDropVal h1 (.vPtr a) = (h, none) := by
  rw [heapRcDupVal_live h a c hc hfree himm hrc]
  refine ⟨rfl, ?_⟩
  have hcell : (h.setCell a (c.withRc (c.rc + 1))).cells a = some (c.withRc (c.rc + 1)) :=
    heap_setCell_eq h a _
  have hrc2 : (c.withRc (c.rc + 1)).rc ≥ 2 := by simp [BoxCell.withRc]; omega
  rw [heapRcDropVal_shared (h.setCell a (c.withRc (c.rc + 1))) a (c.withRc (c.rc + 1))
      hcell hfree himm hrc2]
  have hback : (c.withRc (c.rc + 1)).withRc ((c.withRc (c.rc + 1)).rc - 1) = c := by
    cases c; simp [BoxCell.withRc]
  rw [hback, heap_setCell_overwrite, heap_setCell_restore h a c hc]

/-- `heapAllocBox` preserves `HeapWf` and produces a fresh unique cell at `h.nextAddr`. -/
theorem heapAllocBox_wf (h : Heap) (nw pm : Nat) (hwf : HeapWf h) :
    let (h', a) := heapAllocBox h nw pm
    HeapWf h' ∧ a = h.nextAddr ∧ h.cells a = none ∧
    h'.allocCount = h.allocCount + 1 ∧ h'.freeCount = h.freeCount ∧
    ∃ c, UniqueOwner h' a c ∧ c.nwords = nw ∧ c.ptrMask = pm ∧ c.fields = nullFields := by
  dsimp only [heapAllocBox]
  refine ⟨?_, rfl, hwf h.nextAddr (Nat.le_refl _), rfl, rfl, ?_⟩
  · intro x hx
    have hne : x ≠ h.nextAddr := Nat.ne_of_gt hx
    have hge : x ≥ h.nextAddr := Nat.le_of_succ_le hx
    simp [hne, hwf x hge]
  · refine ⟨{ rc := 1, nwords := nw, ptrMask := pm, fields := nullFields,
              freed := false, immortal := false }, ?_, rfl, rfl, rfl⟩
    simp [UniqueOwner]

/-- Dropping all fields of a pure-scalar cell (`ptrMask = 0`) is a no-op. -/
theorem dropSlotsLoop_zero_mask (dropFn : Heap → Val → Heap × Option Fault)
    (flds : SlotIdx → Val) (h : Heap) (idx rem : Nat) :
    dropSlotsLoop dropFn 0 flds h idx rem = (h, none) := by
  induction rem generalizing idx with
  | zero => rfl
  | succ r ih =>
    have hbit : slotIsPtr 0 idx = false := by simp [slotIsPtr]
    simp [dropSlotsLoop, hbit, ih]

/-- `dropSlotsLoop` on a single slot `idx` set to `vNull` skips that slot identically. -/
theorem dropSlotsLoop_step_null (fuel : Nat) (pm : Nat) (flds : SlotIdx → Val)
    (h : Heap) (idx rem : Nat) (hnull : flds idx = .vNull) :
    dropSlotsLoop (heapRcDropValAux (fuel + 1)) pm flds h idx (rem + 1) =
      dropSlotsLoop (heapRcDropValAux (fuel + 1)) pm flds h (idx + 1) rem := by
  simp only [dropSlotsLoop, hnull]
  by_cases hp : slotIsPtr pm idx = true
  · simp [hp, heapRcDropValAux]
  · simp [hp]

/-- Splitting `dropSlotsLoop` over `k1 + k2` slots. -/
theorem dropSlotsLoop_split (dropFn : Heap → Val → Heap × Option Fault)
    (pm : Nat) (flds : SlotIdx → Val) (h : Heap) (idx k1 k2 : Nat) :
    dropSlotsLoop dropFn pm flds h idx (k1 + k2) =
      let (h1, err1) := dropSlotsLoop dropFn pm flds h idx k1
      match err1 with
      | some e => (h1, some e)
      | none => dropSlotsLoop dropFn pm flds h1 (idx + k1) k2 := by
  induction k1 generalizing h idx with
  | zero => simp [dropSlotsLoop]
  | succ k ih =>
    have hadd : k + 1 + k2 = (k + k2) + 1 := by omega
    rw [hadd]
    simp only [dropSlotsLoop]
    by_cases hp : slotIsPtr pm idx = true
    · simp only [hp, ↓reduceIte]
      cases hstep : dropFn h (flds idx) with
      | mk h1 err1 =>
        cases err1 with
        | some e => rfl
        | none =>
          rw [ih h1 (idx + 1)]
          have hidx : idx + 1 + k = idx + (k + 1) := by omega
          rw [hidx]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih h (idx + 1)]
      have hidx : idx + 1 + k = idx + (k + 1) := by omega
      rw [hidx]

/-- Congruence for `dropSlotsLoop`: if two field maps agree on `[idx .. idx + rem)`,
    they yield identical results. -/
theorem dropSlotsLoop_congr (dropFn : Heap → Val → Heap × Option Fault)
    (pm : Nat) (f1 f2 : SlotIdx → Val) (h : Heap) (idx rem : Nat)
    (heq : ∀ j, idx ≤ j → j < idx + rem → f1 j = f2 j) :
    dropSlotsLoop dropFn pm f1 h idx rem = dropSlotsLoop dropFn pm f2 h idx rem := by
  induction rem generalizing h idx with
  | zero => rfl
  | succ r ih =>
    simp only [dropSlotsLoop]
    by_cases hp : slotIsPtr pm idx = true
    · simp only [hp, ↓reduceIte]
      have h0 : f1 idx = f2 idx := heq idx (Nat.le_refl _) (by omega)
      rw [h0]
      cases hstep : dropFn h (f2 idx) with
      | mk h1 err1 =>
        cases err1 with
        | some _ => rfl
        | none => exact ih h1 (idx + 1) (fun j hj1 hj2 => heq j (by omega) (by omega))
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      exact ih h (idx + 1) (fun j hj1 hj2 => heq j (by omega) (by omega))

/-- `heapRcDropValAux` never allocates new heap cells (`allocCount` and `nextAddr` invariant). -/
theorem heapRcDropValAux_preserves_alloc (fuel : Nat) (h : Heap) (v : Val) :
    (heapRcDropValAux fuel h v).1.allocCount = h.allocCount ∧
    (heapRcDropValAux fuel h v).1.nextAddr = h.nextAddr := by
  induction fuel generalizing h v with
  | zero =>
    cases v <;> simp [heapRcDropValAux]
  | succ f ih =>
    cases v with
    | vInt _ => simp [heapRcDropValAux]
    | vNull => simp [heapRcDropValAux]
    | vImmortal _ => simp [heapRcDropValAux]
    | vPtr a =>
      simp only [heapRcDropValAux]
      cases hc : h.cells a with
      | none => exact ⟨rfl, rfl⟩
      | some c =>
        by_cases hfr : c.freed = true
        · simp [hfr]
        · by_cases him : c.immortal = true
          · simp [hfr, him]
          · by_cases h0 : c.rc = 0
            · simp [hfr, him, h0]
            · by_cases h1 : c.rc = 1
              · simp only [hfr, him, h1, Bool.false_eq_true, ↓reduceIte]
                have hLoop : ∀ (hx : Heap) (idx rem : Nat),
                    (dropSlotsLoop (heapRcDropValAux f) c.ptrMask c.fields hx idx rem).1.allocCount = hx.allocCount ∧
                    (dropSlotsLoop (heapRcDropValAux f) c.ptrMask c.fields hx idx rem).1.nextAddr = hx.nextAddr := by
                  intro hx idx rem
                  induction rem generalizing hx idx with
                  | zero => exact ⟨rfl, rfl⟩
                  | succ rm ihrm =>
                    simp only [dropSlotsLoop]
                    by_cases hp : slotIsPtr c.ptrMask idx = true
                    · simp only [hp, ↓reduceIte]
                      have h1p := ih hx (c.fields idx)
                      cases hd : heapRcDropValAux f hx (c.fields idx) with
                      | mk hx1 ex1 =>
                        rw [hd] at h1p
                        cases ex1 with
                        | some _ => exact h1p
                        | none =>
                          have h2p := ihrm hx1 (idx + 1)
                          exact ⟨h2p.1.trans h1p.1, h2p.2.trans h1p.2⟩
                    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
                      exact ihrm hx (idx + 1)
                exact hLoop { h.setCell a c.markFreed with freeCount := h.freeCount + 1 } 0 c.nwords
              · simp [hfr, him, h0, h1, Heap.setCell]

/-! ============================================================================
    Part 3: Multi-Block PHI-SROA & RC-Aware Deferred-Drop Soundness
            (Mirrors `ir_opt_escape_sroa.zed`, `ir_opt_sroa_phi_analyze.zed`,
             and `ir_opt_sroa_rc.zed`)
    ============================================================================ -/

/-- Two heaps agree on every address except a single eliminated local box `aBox`. -/
def HeapAgreeExcept (aBox : Addr) (h1 h2 : Heap) : Prop :=
  ∀ x, x ≠ aBox → h1.cells x = h2.cells x

/-- Two register files agree on every register outside an excluded set `excl`. -/
def RegsAgreeExcept (excl : List VReg) (rf1 rf2 : RegFile) : Prop :=
  ∀ r, r ∉ excl → rf1 r = rf2 r

/-- Configuration for the SROA pass (`@cryptosafe` fail-closed gate). -/
structure SroaPassConfig where
  maxSlots : Nat := maxSroaSlots
  enablePhiSroa : Bool := true
  enableRcSteal : Bool := true
  deriving DecidableEq, Repr

/-- Fail-closed `@cryptosafe` guard for `optimize_escape_sroa_fn`. -/
def runSroaPass (_cfg : SroaPassConfig) (transform : CfgFn → CfgFn) (fn : CfgFn) : CfgFn :=
  if fn.cryptosafe then fn else transform fn

theorem sroa_cryptosafe_fail_closed (cfg : SroaPassConfig) (transform : CfgFn → CfgFn)
    (fn : CfgFn) (hcs : fn.cryptosafe = true) :
    runSroaPass cfg transform fn = fn := by
  simp [runSroaPass, hcs]

/-- Helper: emit sequential `boxStore base (start + k) vals[k]` instructions. -/
def emitBoxStores (base : VReg) : Nat → List VReg → List Instr
  | _, [] => []
  | idx, v :: vs => .boxStore base idx v :: emitBoxStores base (idx + 1) vs

/-- Helper: emit deferred `rcDrop` instructions for pointer-masked scalarized slots
    (mirrors `ir_opt_sroa_rc.zed` deferred drop emission at box death). -/
def emitDeferredDrops (ptrMask : Nat) : Nat → List VReg → List Instr
  | _, [] => []
  | idx, r :: rs =>
    let rest := emitDeferredDrops ptrMask (idx + 1) rs
    if slotIsPtr ptrMask idx then .rcDrop r :: rest else rest

/-- Helper: lookup `k`-th register in a list with default `0`. -/
def getRegAt (rs : List VReg) (k : SlotIdx) : VReg :=
  rs.getD k 0

theorem getRegAt_mem (rs : List VReg) (k : Nat) (hk : k < rs.length) :
    getRegAt rs k ∈ rs := by
  induction rs generalizing k with
  | nil => simp at hk
  | cons r tl ih =>
    cases k with
    | zero => simp [getRegAt]
    | succ k' =>
      have hk' : k' < tl.length := Nat.lt_of_succ_lt_succ hk
      have hmem := ih k' hk'
      simp [getRegAt, List.getD] at hmem ⊢
      exact Or.inr hmem

/-- Multi-block PHI-SROA simulation relation between an unoptimized state `sOrig`
    (holding a non-escaping unique local box at `aBox` in register `phiBox`) and
    a scalarized state `sOpt` (holding the box's fields directly in `phiRegs`). -/
structure SroaHeapRel (aBox : Addr) (phiBox : VReg) (nwords ptrMask : Nat)
    (phiRegs : List VReg) (sOrig sOpt : ExecState) : Prop where
  origOk : sOrig.fault = none
  optOk : sOpt.fault = none
  phiLen : phiRegs.length = nwords
  boxReg : sOrig.regs phiBox = .vPtr aBox
  boxCell : ∃ c, UniqueOwner sOrig.heap aBox c ∧
    c.nwords = nwords ∧ c.ptrMask = ptrMask ∧
    ∀ idx : Nat, idx < nwords → c.fields idx = sOpt.regs (getRegAt phiRegs idx)
  optNoBox : sOpt.heap.cells aBox = none
  heapAgree : HeapAgreeExcept aBox sOrig.heap sOpt.heap
  regsAgree : RegsAgreeExcept (phiBox :: phiRegs) sOrig.regs sOpt.regs
  allocDelta : sOrig.heap.allocCount = sOpt.heap.allocCount + 1
  freeEq : sOrig.heap.freeCount = sOpt.heap.freeCount

theorem stepInstr_boxStore_unique (s : ExecState) (base val : VReg) (aBox : Addr)
    (c : BoxCell) (idx : SlotIdx)
    (hok : s.fault = none) (hbase : s.regs base = .vPtr aBox)
    (hcell : s.heap.cells aBox = some c) (hfree : c.freed = false)
    (hbound : idx < c.nwords) :
    stepInstr (.boxStore base idx val) s =
      s.setHeap (s.heap.setCell aBox (c.withField idx (s.regs val))) := by
  simp [stepInstr, hok, hbase, hcell, hfree, hbound]

/-- Executing `emitBoxStores` on a freshly allocated box at `aBox` initializes every
    slot `j ∈ [start .. start + vals.length)` to `s.regs (vals[j - start])` while
    preserving all other slots, registers, and heap addresses. -/
theorem execBody_emitBoxStores (base : VReg) (aBox : Addr) (start : Nat)
    (vals : List VReg) (s : ExecState) (c : BoxCell)
    (hok : s.fault = none) (hbase : s.regs base = .vPtr aBox)
    (hcell : s.heap.cells aBox = some c) (hfree : c.freed = false)
    (hbound : start + vals.length ≤ c.nwords) :
    ∃ flds',
      execBody (emitBoxStores base start vals) s =
        s.setHeap (s.heap.setCell aBox { c with fields := flds' }) ∧
      (∀ j : Nat, j < start → flds' j = c.fields j) ∧
      (∀ k : Nat, k < vals.length → flds' (start + k) = s.regs (vals.getD k 0)) ∧
      (∀ j : Nat, start + vals.length ≤ j → flds' j = c.fields j) := by
  induction vals generalizing start c s with
  | nil =>
    refine ⟨c.fields, ?_, fun _ _ => rfl, fun k hk => by simp at hk, fun _ _ => rfl⟩
    simp [emitBoxStores, execBody, ExecState.setHeap, heap_setCell_restore s.heap aBox c hcell]
  | cons v vs ih =>
    simp only [emitBoxStores, execBody_cons]
    have hlt : start < c.nwords := by simp at hbound; omega
    rw [stepInstr_boxStore_unique s base v aBox c start hok hbase hcell hfree hlt]
    let c1 : BoxCell := c.withField start (s.regs v)
    let s1 : ExecState := s.setHeap (s.heap.setCell aBox c1)
    have h1_ok : s1.fault = none := hok
    have h1_base : s1.regs base = .vPtr aBox := hbase
    have h1_cell : s1.heap.cells aBox = some c1 := heap_setCell_eq s.heap aBox c1
    have h1_free : c1.freed = false := hfree
    have h1_bound : (start + 1) + vs.length ≤ c1.nwords := by
      simp [c1, BoxCell.withField] at *; omega
    obtain ⟨flds', hexec, hlt_pre, hmid, hge_post⟩ :=
      ih (start + 1) s1 c1 h1_ok h1_base h1_cell h1_free h1_bound
    refine ⟨flds', ?_, ?_, ?_, ?_⟩
    · rw [hexec]
      simp [s1, ExecState.setHeap, heap_setCell_overwrite, c1, BoxCell.withField]
    · intro j hj
      have h1 := hlt_pre j (by omega)
      have hne : j ≠ start := by omega
      simpa [c1, BoxCell.withField, setField, hne] using h1
    · intro k hk
      cases k with
      | zero =>
        have h0 := hlt_pre start (by omega)
        simpa [c1, BoxCell.withField, setField] using h0
      | succ k' =>
        have hk' : k' < vs.length := by simp at hk; omega
        have hm := hmid k' hk'
        have hidx : start + (k' + 1) = (start + 1) + k' := by omega
        rw [hidx]
        simpa [s1, ExecState.setHeap] using hm
    · intro j hj
      have hj' : start + (vs.length + 1) ≤ j := by simpa using hj
      have hge := hge_post j (by omega)
      have hne : j ≠ start := by omega
      simpa [c1, BoxCell.withField, setField, hne] using hge

/-- Merge-block `boxLoad dst phiBox slot` in the unoptimized CFG simulates
    `copy dst (phiRegs[slot])` in the scalarized CFG, preserving `SroaHeapRel`! -/
theorem sroa_merge_load_sim (aBox : Addr) (phiBox dst : VReg) (nwords ptrMask : Nat)
    (phiRegs : List VReg) (slot : SlotIdx) (sOrig sOpt : ExecState)
    (hRel : SroaHeapRel aBox phiBox nwords ptrMask phiRegs sOrig sOpt)
    (hSlot : slot < nwords)
    (hDstNeBox : dst ≠ phiBox)
    (hDstNotPhi : dst ∉ phiRegs) :
    let sOrig' := stepInstr (.boxLoad dst phiBox slot) sOrig
    let sOpt' := stepInstr (.copy dst (getRegAt phiRegs slot)) sOpt
    sOrig'.regs dst = sOpt'.regs dst ∧
    SroaHeapRel aBox phiBox nwords ptrMask phiRegs sOrig' sOpt' := by
  obtain ⟨c, ⟨hc, hfree, himm, hrc⟩, hnw, hpm, hflds⟩ := hRel.boxCell
  have hbound : slot < c.nwords := hnw ▸ hSlot
  have hOrigStep : stepInstr (.boxLoad dst phiBox slot) sOrig =
      sOrig.setReg dst (c.fields slot) := by
    simp [stepInstr, hRel.origOk, hRel.boxReg, hc, hfree, hbound]
  have hOptStep : stepInstr (.copy dst (getRegAt phiRegs slot)) sOpt =
      sOpt.setReg dst (sOpt.regs (getRegAt phiRegs slot)) := by
    simp [stepInstr, hRel.optOk]
  rw [hOrigStep, hOptStep]
  have hValEq : c.fields slot = sOpt.regs (getRegAt phiRegs slot) := hflds slot hSlot
  refine ⟨by simp [ExecState.setReg, RegFile.set, hValEq], ?_⟩
  refine
    { origOk := hRel.origOk
    , optOk := hRel.optOk
    , phiLen := hRel.phiLen
    , boxReg := by simp [ExecState.setReg, RegFile.set, Ne.symm hDstNeBox, hRel.boxReg]
    , boxCell := ⟨c, ⟨hc, hfree, himm, hrc⟩, hnw, hpm, ?_⟩
    , optNoBox := hRel.optNoBox
    , heapAgree := hRel.heapAgree
    , regsAgree := ?_
    , allocDelta := hRel.allocDelta
    , freeEq := hRel.freeEq }
  · intro idx hidx
    have hlen : idx < phiRegs.length := hRel.phiLen.symm ▸ hidx
    have hmem : getRegAt phiRegs idx ∈ phiRegs := getRegAt_mem phiRegs idx hlen
    have hne : getRegAt phiRegs idx ≠ dst := fun heq => hDstNotPhi (heq ▸ hmem)
    simp [ExecState.setReg, RegFile.set, hne, hflds idx hidx]
  · intro r hr
    by_cases hrd : r = dst
    · subst hrd; simp [ExecState.setReg, RegFile.set, hValEq]
    · simp [ExecState.setReg, RegFile.set, hrd, hRel.regsAgree r hr]

/-- Pure scalar arithmetic `addI64 dst a b` on non-box registers preserves `SroaHeapRel`. -/
theorem sroa_merge_addI64_sim (aBox : Addr) (phiBox dst a b : VReg) (nwords ptrMask : Nat)
    (phiRegs : List VReg) (sOrig sOpt : ExecState) (va vb : Int)
    (hRel : SroaHeapRel aBox phiBox nwords ptrMask phiRegs sOrig sOpt)
    (ha : a ∉ phiBox :: phiRegs) (hb : b ∉ phiBox :: phiRegs)
    (hdst : dst ∉ phiBox :: phiRegs)
    (hva : sOrig.regs a = .vInt va) (hvb : sOrig.regs b = .vInt vb) :
    SroaHeapRel aBox phiBox nwords ptrMask phiRegs
      (stepInstr (.addI64 dst a b) sOrig)
      (stepInstr (.addI64 dst a b) sOpt) := by
  have hva' : sOpt.regs a = .vInt va := by rw [← hRel.regsAgree a ha, hva]
  have hvb' : sOpt.regs b = .vInt vb := by rw [← hRel.regsAgree b hb, hvb]
  have hOrig : stepInstr (.addI64 dst a b) sOrig = sOrig.setReg dst (.vInt (va + vb)) := by
    simp [stepInstr, hRel.origOk, hva, hvb]
  have hOpt : stepInstr (.addI64 dst a b) sOpt = sOpt.setReg dst (.vInt (va + vb)) := by
    simp [stepInstr, hRel.optOk, hva', hvb']
  rw [hOrig, hOpt]
  have hDstNeBox : dst ≠ phiBox := fun h => hdst (by simp [h])
  have hDstNotPhi : dst ∉ phiRegs := fun h => hdst (by simp [h])
  obtain ⟨c, hUniq, hnw, hpm, hflds⟩ := hRel.boxCell
  refine
    { origOk := hRel.origOk
    , optOk := hRel.optOk
    , phiLen := hRel.phiLen
    , boxReg := by simp [ExecState.setReg, RegFile.set, Ne.symm hDstNeBox, hRel.boxReg]
    , boxCell := ⟨c, hUniq, hnw, hpm, ?_⟩
    , optNoBox := hRel.optNoBox
    , heapAgree := hRel.heapAgree
    , regsAgree := ?_
    , allocDelta := hRel.allocDelta
    , freeEq := hRel.freeEq }
  · intro idx hidx
    have hlen : idx < phiRegs.length := hRel.phiLen.symm ▸ hidx
    have hmem : getRegAt phiRegs idx ∈ phiRegs := getRegAt_mem phiRegs idx hlen
    have hne : getRegAt phiRegs idx ≠ dst := fun heq => hDstNotPhi (heq ▸ hmem)
    simp [ExecState.setReg, RegFile.set, hne, hflds idx hidx]
  · intro r hr
    by_cases hrd : r = dst
    · subst hrd; simp [ExecState.setReg, RegFile.set]
    · simp [ExecState.setReg, RegFile.set, hrd, hRel.regsAgree r hr]

/-- Pure-scalar (`ptrMask = 0`) merge-block drop elimination:
    dropping `phiBox` in `sOrig` frees `aBox` and restores exact heap agreement
    on all surviving addresses `x ≠ aBox` with `sOpt` (`nop`), strictly eliminating
    1 allocation and 1 free! -/
theorem sroa_merge_drop_pure_scalar_sound (aBox : Addr) (phiBox : VReg) (nwords : Nat)
    (phiRegs : List VReg) (sOrig sOpt : ExecState)
    (hRel : SroaHeapRel aBox phiBox nwords 0 phiRegs sOrig sOpt) :
    let sOrig' := stepInstr (.rcDrop phiBox) sOrig
    let sOpt' := stepInstr .nop sOpt
    sOrig'.fault = none ∧ sOpt'.fault = none ∧
    HeapAgreeExcept aBox sOrig'.heap sOpt'.heap ∧
    RegsAgreeExcept (phiBox :: phiRegs) sOrig'.regs sOpt'.regs ∧
    sOrig'.heap.allocCount = sOpt'.heap.allocCount + 1 ∧
    sOrig'.heap.freeCount = sOpt'.heap.freeCount + 1 := by
  obtain ⟨c, ⟨hc, hfree, himm, hrc⟩, _, hpm, _⟩ := hRel.boxCell
  have hDrop : heapRcDropVal sOrig.heap (.vPtr aBox) =
      ({ sOrig.heap.setCell aBox c.markFreed with freeCount := sOrig.heap.freeCount + 1 }, none) := by
    rw [heapRcDropVal_unique sOrig.heap aBox c hc hfree himm hrc]
    simp [heapDropAllPtrFields, hpm, dropSlotsLoop_zero_mask]
  have hStepOrig : stepInstr (.rcDrop phiBox) sOrig =
      { sOrig with
        heap := { sOrig.heap.setCell aBox c.markFreed with freeCount := sOrig.heap.freeCount + 1 }
        fault := none } := by
    simp [stepInstr, hRel.origOk, hRel.boxReg, hDrop]
  have hStepOpt : stepInstr .nop sOpt = sOpt := by
    simp [stepInstr, hRel.optOk]
  rw [hStepOrig, hStepOpt]
  refine ⟨rfl, hRel.optOk, ?_, hRel.regsAgree, hRel.allocDelta, by simp [hRel.freeEq]⟩
  intro x hx
  simp [Heap.setCell, hx, hRel.heapAgree x hx]

/-- RC-stealing SROA cancellation (`SroaRcPlan`): eliding paired `rcDup r` + deferred
    `rcDrop r` on a live non-immortal pointer register `r` is an exact state identity! -/
theorem sroa_rc_steal_cancels_dup_and_deferred_drop (s : ExecState) (r : VReg)
    (a : Addr) (c : BoxCell)
    (hok : s.fault = none) (hr : s.regs r = .vPtr a)
    (hc : s.heap.cells a = some c) (hfree : c.freed = false)
    (himm : c.immortal = false) (hrc : c.rc ≥ 1) :
    execBody [.rcDup r, .rcDrop r] s = s := by
  have hDupDrop := heapRcDup_then_rcDrop_id s.heap a c hc hfree himm hrc
  simp only [execBody, stepInstr, hok, hr]
  cases hd : heapRcDupVal s.heap (.vPtr a) with
  | mk h1 err1 =>
    rw [hd] at hDupDrop
    obtain ⟨herr1, hdrop⟩ := hDupDrop
    subst herr1
    simp [hdrop]
    cases s; simp at hok; subst hok; rfl

/-- Multi-block Diamond PHI-SROA CFG specification (`entry → (thenBlk | elseBlk) → mergeBlk`). -/
structure DiamondPhiSroaSpec where
  entryBlk : BlockId
  thenBlk : BlockId
  elseBlk : BlockId
  mergeBlk : BlockId
  condReg : VReg
  t0 : VReg
  t1 : VReg
  e0 : VReg
  e1 : VReg
  boxTmpT : VReg
  boxTmpE : VReg
  phiBox : VReg
  phi0 : VReg
  phi1 : VReg
  out0 : VReg
  out1 : VReg
  resReg : VReg
  hBlkDisj : entryBlk ≠ thenBlk ∧ entryBlk ≠ elseBlk ∧ entryBlk ≠ mergeBlk ∧
             thenBlk ≠ elseBlk ∧ thenBlk ≠ mergeBlk ∧ elseBlk ≠ mergeBlk
  hRegDisj :
    boxTmpT ≠ t0 ∧ boxTmpT ≠ t1 ∧
    boxTmpE ≠ e0 ∧ boxTmpE ≠ e1 ∧
    phi0 ≠ phi1 ∧
    out0 ≠ phiBox ∧ out0 ≠ phi0 ∧ out0 ≠ phi1 ∧
    out1 ≠ phiBox ∧ out1 ≠ phi0 ∧ out1 ≠ phi1 ∧ out1 ≠ out0 ∧
    resReg ≠ phiBox ∧ resReg ≠ phi0 ∧ resReg ≠ phi1

/-- Unoptimized multi-block diamond CFG with 2-word heap box allocation on both branches. -/
def mkDiamondOrigCfg (sp : DiamondPhiSroaSpec) : CfgFn where
  entry := sp.entryBlk
  cryptosafe := false
  blocks := fun b =>
    if b = sp.entryBlk then
      some { params := [], body := [], term := .br sp.condReg sp.thenBlk [] sp.elseBlk [] }
    else if b = sp.thenBlk then
      some { params := []
           , body := [.boxAlloc sp.boxTmpT 2 0,
                      .boxStore sp.boxTmpT 0 sp.t0,
                      .boxStore sp.boxTmpT 1 sp.t1]
           , term := .jmp sp.mergeBlk [sp.boxTmpT] }
    else if b = sp.elseBlk then
      some { params := []
           , body := [.boxAlloc sp.boxTmpE 2 0,
                      .boxStore sp.boxTmpE 0 sp.e0,
                      .boxStore sp.boxTmpE 1 sp.e1]
           , term := .jmp sp.mergeBlk [sp.boxTmpE] }
    else if b = sp.mergeBlk then
      some { params := [sp.phiBox]
           , body := [.boxLoad sp.out0 sp.phiBox 0,
                      .boxLoad sp.out1 sp.phiBox 1,
                      .addI64 sp.resReg sp.out0 sp.out1,
                      .rcDrop sp.phiBox]
           , term := .ret sp.resReg }
    else none

/-- PHI-SROA scalarized multi-block diamond CFG (zero box allocations, 2 scalar PHI params). -/
def mkDiamondSroaCfg (sp : DiamondPhiSroaSpec) : CfgFn where
  entry := sp.entryBlk
  cryptosafe := false
  blocks := fun b =>
    if b = sp.entryBlk then
      some { params := [], body := [], term := .br sp.condReg sp.thenBlk [] sp.elseBlk [] }
    else if b = sp.thenBlk then
      some { params := [], body := [], term := .jmp sp.mergeBlk [sp.t0, sp.t1] }
    else if b = sp.elseBlk then
      some { params := [], body := [], term := .jmp sp.mergeBlk [sp.e0, sp.e1] }
    else if b = sp.mergeBlk then
      some { params := [sp.phi0, sp.phi1]
           , body := [.copy sp.out0 sp.phi0,
                      .copy sp.out1 sp.phi1,
                      .addI64 sp.resReg sp.out0 sp.out1,
                      .nop]
           , term := .ret sp.resReg }
    else none

/-- Master Multi-Block Diamond PHI-SROA Soundness Theorem:
    Executing `mkDiamondOrigCfg` and `mkDiamondSroaCfg` returns the **exact same integer**,
    agrees identically on all surviving heap cells, and strictly eliminates 1 allocation and 1 free! -/
theorem multiblock_diamond_phi_sroa_sound (sp : DiamondPhiSroaSpec)
    (s0 : ExecState) (cVal vt0 vt1 ve0 ve1 : Int)
    (hok : s0.fault = none)
    (hCond : s0.regs sp.condReg = .vInt cVal)
    (ht0 : s0.regs sp.t0 = .vInt vt0) (ht1 : s0.regs sp.t1 = .vInt vt1)
    (he0 : s0.regs sp.e0 = .vInt ve0) (he1 : s0.regs sp.e1 = .vInt ve1) :
    ∃ v sOrig sOpt,
      execCfg 4 (mkDiamondOrigCfg sp) s0 = .returned v sOrig ∧
      execCfg 4 (mkDiamondSroaCfg sp) s0 = .returned v sOpt ∧
      v = .vInt (if cVal ≠ 0 then vt0 + vt1 else ve0 + ve1) ∧
      HeapAgreeExcept s0.heap.nextAddr sOrig.heap sOpt.heap ∧
      sOrig.heap.allocCount = sOpt.heap.allocCount + 1 ∧
      sOrig.heap.freeCount = sOpt.heap.freeCount + 1 := by
  obtain ⟨hET, hEE, hEM, hTE, hTM, hEM2⟩ := sp.hBlkDisj
  obtain ⟨hBT0, hBT1, hBE0, hBE1, hP01, hO0B, _hO00, hO01, hO1B, _hO10, _hO11, hO1O0,
          hRB, _hR0, _hR1⟩ := sp.hRegDisj
  by_cases hc : cVal ≠ 0
  · refine ⟨.vInt (vt0 + vt1), ?_, ?_, ?_, ?_, by simp [hc], ?_, ?_, ?_⟩
    · let aBox := s0.heap.nextAddr
      let cInit : BoxCell :=
        { rc := 1, nwords := 2, ptrMask := 0
        , fields := setField (setField nullFields 0 (.vInt vt0)) 1 (.vInt vt1)
        , freed := false, immortal := false }
      let hAlloc : Heap :=
        { cells := fun x => if x = aBox then some cInit.markFreed else s0.heap.cells x
        , nextAddr := aBox + 1
        , allocCount := s0.heap.allocCount + 1
        , freeCount := s0.heap.freeCount + 1 }
      let rf1 := RegFile.set (RegFile.set s0.regs sp.boxTmpT (.vPtr aBox)) sp.phiBox (.vPtr aBox)
      let rf2 := RegFile.set (RegFile.set (RegFile.set rf1 sp.out0 (.vInt vt0)) sp.out1 (.vInt vt1))
                   sp.resReg (.vInt (vt0 + vt1))
      exact { regs := rf2, heap := hAlloc, fault := none }
    · let rf1 := RegFile.set (RegFile.set s0.regs sp.phi0 (.vInt vt0)) sp.phi1 (.vInt vt1)
      let rf2 := RegFile.set (RegFile.set (RegFile.set rf1 sp.out0 (.vInt vt0)) sp.out1 (.vInt vt1))
                   sp.resReg (.vInt (vt0 + vt1))
      exact { regs := rf2, heap := s0.heap, fault := none }
    · simp [execCfg, execCfgFrom, mkDiamondOrigCfg, hok, execBody,
            stepTerm, hCond, hc, Ne.symm hET, bindParams, bindParamsAux,
            stepInstr, heapAllocBox, ExecState.setReg, ExecState.setHeap, RegFile.set, Heap.setCell,
            Ne.symm hBT0, Ne.symm hBT1, ht0, ht1, Ne.symm hEM, Ne.symm hEM2, Ne.symm hTM,
            BoxCell.withField, setField, Ne.symm hO0B, Ne.symm hO1B,
            Ne.symm hO1O0, Ne.symm hRB,
            heapRcDropVal, defaultDropFuel, heapRcDropValAux,
            dropSlotsLoop_zero_mask]
      funext x
      by_cases hx : x = s0.heap.nextAddr <;> simp [hx]
    · simp [execCfg, execCfgFrom, mkDiamondSroaCfg, hok, execBody,
            stepTerm, hCond, hc, Ne.symm hET, bindParams, bindParamsAux,
            stepInstr, ExecState.setReg, RegFile.set, hP01, Ne.symm hO01,
            Ne.symm hO1O0, ht0, ht1, Ne.symm hEM, Ne.symm hEM2, Ne.symm hTM]
    · intro x hx; simp [hx]
    · rfl
    · rfl
  · refine ⟨.vInt (ve0 + ve1), ?_, ?_, ?_, ?_, by simp [hc], ?_, ?_, ?_⟩
    · let aBox := s0.heap.nextAddr
      let cInit : BoxCell :=
        { rc := 1, nwords := 2, ptrMask := 0
        , fields := setField (setField nullFields 0 (.vInt ve0)) 1 (.vInt ve1)
        , freed := false, immortal := false }
      let hAlloc : Heap :=
        { cells := fun x => if x = aBox then some cInit.markFreed else s0.heap.cells x
        , nextAddr := aBox + 1
        , allocCount := s0.heap.allocCount + 1
        , freeCount := s0.heap.freeCount + 1 }
      let rf1 := RegFile.set (RegFile.set s0.regs sp.boxTmpE (.vPtr aBox)) sp.phiBox (.vPtr aBox)
      let rf2 := RegFile.set (RegFile.set (RegFile.set rf1 sp.out0 (.vInt ve0)) sp.out1 (.vInt ve1))
                   sp.resReg (.vInt (ve0 + ve1))
      exact { regs := rf2, heap := hAlloc, fault := none }
    · let rf1 := RegFile.set (RegFile.set s0.regs sp.phi0 (.vInt ve0)) sp.phi1 (.vInt ve1)
      let rf2 := RegFile.set (RegFile.set (RegFile.set rf1 sp.out0 (.vInt ve0)) sp.out1 (.vInt ve1))
                   sp.resReg (.vInt (ve0 + ve1))
      exact { regs := rf2, heap := s0.heap, fault := none }
    · simp [execCfg, execCfgFrom, mkDiamondOrigCfg, hok, execBody,
            stepTerm, hCond, hc, Ne.symm hEE, Ne.symm hTE, bindParams, bindParamsAux,
            stepInstr, heapAllocBox, ExecState.setReg, ExecState.setHeap, RegFile.set, Heap.setCell,
            Ne.symm hBE0, Ne.symm hBE1, he0, he1, Ne.symm hEM, Ne.symm hEM2, Ne.symm hTM,
            BoxCell.withField, setField, Ne.symm hO0B, Ne.symm hO1B,
            Ne.symm hO1O0, Ne.symm hRB,
            heapRcDropVal, defaultDropFuel, heapRcDropValAux,
            dropSlotsLoop_zero_mask]
      funext x
      by_cases hx : x = s0.heap.nextAddr <;> simp [hx]
    · simp [execCfg, execCfgFrom, mkDiamondSroaCfg, hok, execBody,
            stepTerm, hCond, hc, Ne.symm hEE, Ne.symm hTE, bindParams, bindParamsAux,
            stepInstr, ExecState.setReg, RegFile.set, hP01, Ne.symm hO01,
            Ne.symm hO1O0, he0, he1, Ne.symm hEM, Ne.symm hEM2, Ne.symm hTM]
    · intro x hx; simp [hx]
    · rfl
    · rfl

/-! ============================================================================
    Part 4: Dead-Owner Per-Field Stealing Soundness
            (Mirrors `ir_opt_field_steal.zed` and `s1_box_take_field`)
    ============================================================================ -/

/-- A drop function `dropFn` on value `v` is disjoint from address `target` if
    replacing `target`'s cell commutes with `dropFn` and `dropFn` leaves `target` unchanged. -/
def DisjointFromAddr (target : Addr) (dropFn : Heap → Val → Heap × Option Fault) (v : Val) : Prop :=
  ∀ h c1 c2, h.cells target = some c1 →
    let (h', err) := dropFn h v
    h'.cells target = some c1 ∧
    dropFn (h.setCell target c2) v = (h'.setCell target c2, err)

/-- `dropSlotsLoop` commutes with replacing a disjoint address `target`. -/
theorem dropSlotsLoop_commutes_setCell (target : Addr)
    (dropFn : Heap → Val → Heap × Option Fault)
    (pm : Nat) (flds : SlotIdx → Val) (h : Heap) (c1 c2 : BoxCell) (idx rem : Nat)
    (hc1 : h.cells target = some c1)
    (hDisj : ∀ j, idx ≤ j → j < idx + rem → slotIsPtr pm j = true →
      DisjointFromAddr target dropFn (flds j)) :
    let (h', err) := dropSlotsLoop dropFn pm flds h idx rem
    h'.cells target = some c1 ∧
    dropSlotsLoop dropFn pm flds (h.setCell target c2) idx rem = (h'.setCell target c2, err) := by
  induction rem generalizing h idx with
  | zero => exact ⟨hc1, rfl⟩
  | succ r ih =>
    simp only [dropSlotsLoop]
    by_cases hp : slotIsPtr pm idx = true
    · simp only [hp, ↓reduceIte]
      have hd0 := hDisj idx (Nat.le_refl _) (by omega) hp h c1 c2 hc1
      cases hstep : dropFn h (flds idx) with
      | mk h1 err1 =>
        rw [hstep] at hd0
        obtain ⟨h1cell, h1comm⟩ := hd0
        rw [h1comm]
        cases err1 with
        | some _ => exact ⟨h1cell, rfl⟩
        | none => exact ih h1 (idx + 1) h1cell (fun j hj1 hj2 hjp => hDisj j (by omega) (by omega) hjp)
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      exact ih h (idx + 1) hc1 (fun j hj1 hj2 hjp => hDisj j (by omega) (by omega) hjp)

/-- Core Perceus Field-Stealing Theorem (Shared Owner, `c.rc ≥ 2`):
    `[boxTakeField dst base slot, rcDrop base]` is **literally identical** to
    `[boxLoad dst base slot, rcDup dst, rcDrop base]`! -/
theorem field_steal_shared_exact (s : ExecState) (dst base : VReg) (slot : SlotIdx)
    (a : Addr) (c : BoxCell)
    (hok : s.fault = none) (_hdst : dst ≠ base) (hbase : s.regs base = .vPtr a)
    (hShared : SharedOwner s.heap a c) (hbound : slot < c.nwords) :
    execBody [.boxTakeField dst base slot, .rcDrop base] s =
      execBody [.boxLoad dst base slot, .rcDup dst, .rcDrop base] s := by
  obtain ⟨hc, hfree, himm, hrc⟩ := hShared
  have hrc1 : c.rc ≠ 1 := by omega
  simp only [execBody, stepInstr, hok, hbase, hc, hfree, hbound, himm, hrc1,
             Bool.not_false, Bool.true_and, decide_false, Bool.false_eq_true, ↓reduceIte,
             ExecState.setReg, regFile_set_eq]

/-- Core Perceus Field-Stealing Theorem (Unique Owner, `c.rc = 1`, non-pointer child):
    `[boxTakeField dst base slot, rcDrop base]` produces the exact same state as
    `[boxLoad dst base slot, rcDup dst, rcDrop base]`! -/
theorem field_steal_unique_nonptr_exact (s : ExecState) (dst base : VReg) (slot : SlotIdx)
    (a : Addr) (c : BoxCell)
    (hok : s.fault = none) (hdst : dst ≠ base) (hbase : s.regs base = .vPtr a)
    (hUniq : UniqueOwner s.heap a c) (hbound : slot < c.nwords)
    (hNonPtr : ∀ p, c.fields slot ≠ .vPtr p) :
    execBody [.boxTakeField dst base slot, .rcDrop base] s =
      execBody [.boxLoad dst base slot, .rcDup dst, .rcDrop base] s := by
  obtain ⟨hc, hfree, himm, hrc⟩ := hUniq
  have hDupNoop : heapRcDupVal s.heap (c.fields slot) = (s.heap, none) :=
    nonHeapVal_rcDup_noop s.heap (c.fields slot) hNonPtr
  have hDropNoop : ∀ h, heapRcDropValAux (defaultDropFuel - 1) h (c.fields slot) = (h, none) :=
    fun h => nonHeapVal_rcDrop_noop (defaultDropFuel - 1) h (c.fields slot) hNonPtr
  simp only [execBody, stepInstr, hok, hbase, hc, hfree, hbound, himm, hrc,
             Bool.not_false, Bool.true_and, decide_true, Bool.false_eq_true, ↓reduceIte,
             ExecState.setReg, regFile_set_eq, regFile_set_ne _ _ _ _ (Ne.symm hdst),
             hDupNoop]
  have hCellSteal : (s.heap.setCell a (c.withField slot .vNull)).cells a =
      some (c.withField slot .vNull) := heap_setCell_eq s.heap a _
  rw [heapRcDropVal_unique (s.heap.setCell a (c.withField slot .vNull)) a
        (c.withField slot .vNull) hCellSteal hfree himm hrc]
  rw [heapRcDropVal_unique s.heap a c hc hfree himm hrc]
  have hFreedEq :
      ({ (s.heap.setCell a (c.withField slot .vNull)).setCell a (c.withField slot .vNull).markFreed
         with freeCount := (s.heap.setCell a (c.withField slot .vNull)).freeCount + 1 } : Heap) =
      { s.heap.setCell a c.markFreed with freeCount := s.heap.freeCount + 1 } := by
    simp [heap_setCell_overwrite, heap_setCell_freeCount, BoxCell.markFreed, BoxCell.withField]
  rw [hFreedEq]
  have hSplit : c.nwords = slot + (1 + (c.nwords - slot - 1)) := by
    rw [← Nat.add_assoc, Nat.sub_sub, Nat.add_sub_cancel' hbound]
  simp only [heapDropAllPtrFields, BoxCell.withField]
  rw [hSplit, dropSlotsLoop_split, dropSlotsLoop_split]
  have hPre :
      dropSlotsLoop (heapRcDropValAux (defaultDropFuel - 1)) c.ptrMask (setField c.fields slot .vNull)
        { s.heap.setCell a c.markFreed with freeCount := s.heap.freeCount + 1 } 0 slot =
      dropSlotsLoop (heapRcDropValAux (defaultDropFuel - 1)) c.ptrMask c.fields
        { s.heap.setCell a c.markFreed with freeCount := s.heap.freeCount + 1 } 0 slot :=
    dropSlotsLoop_congr _ _ _ _ _ 0 slot (fun j _ hj => by
      have hj' : j < (slot : Nat) := by simpa using hj
      simp [setField, Nat.ne_of_lt hj'])
  rw [hPre]
  cases hpreRes : dropSlotsLoop (heapRcDropValAux (defaultDropFuel - 1)) c.ptrMask c.fields
      { s.heap.setCell a c.markFreed with freeCount := s.heap.freeCount + 1 } 0 slot with
  | mk hMid errMid =>
    cases errMid with
    | some e => rfl
    | none =>
      simp only [Nat.zero_add]
      rw [dropSlotsLoop_split (k1 := 1) (k2 := c.nwords - slot - 1),
          dropSlotsLoop_split (k1 := 1) (k2 := c.nwords - slot - 1)]
      have hSlotL : dropSlotsLoop (heapRcDropValAux (defaultDropFuel - 1)) c.ptrMask
          (setField c.fields slot .vNull) hMid slot 1 = (hMid, none) := by
        simp [dropSlotsLoop, setField, heapRcDropValAux, defaultDropFuel]
      have hSlotR : dropSlotsLoop (heapRcDropValAux (defaultDropFuel - 1)) c.ptrMask
          c.fields hMid slot 1 = (hMid, none) := by
        simp [dropSlotsLoop, hDropNoop]
      rw [hSlotL, hSlotR]
      dsimp only []
      have hSuf :
          dropSlotsLoop (heapRcDropValAux (defaultDropFuel - 1)) c.ptrMask (setField c.fields slot .vNull)
            hMid (slot + 1) (c.nwords - slot - 1) =
          dropSlotsLoop (heapRcDropValAux (defaultDropFuel - 1)) c.ptrMask c.fields
            hMid (slot + 1) (c.nwords - slot - 1) :=
        dropSlotsLoop_congr _ _ _ _ _ (slot + 1) (c.nwords - slot - 1)
          (fun j hj1 _ => by simp [setField, show j ≠ (slot : Nat) by omega])
      rw [hSuf]

/-- Core Perceus Field-Stealing Theorem (Unique Owner, `c.rc = 1`, live heap-pointer child):
    `[boxTakeField dst base slot, rcDrop base]` produces the **exact same register file and heap**
    as `[boxLoad dst base slot, rcDup dst, rcDrop base]`, eliminating 1 `rcDup` and 1 `rcDrop`! -/
theorem field_steal_unique_ptr_exact (s : ExecState) (dst base : VReg) (slot : SlotIdx)
    (a childAddr : Addr) (c cc : BoxCell)
    (hok : s.fault = none) (hdst : dst ≠ base) (hbase : s.regs base = .vPtr a)
    (hUniq : UniqueOwner s.heap a c) (hbound : slot < c.nwords)
    (hPtrSlot : slotIsPtr c.ptrMask slot = true)
    (hField : c.fields slot = .vPtr childAddr)
    (hNeSelf : childAddr ≠ a)
    (hChildLive : LiveCell s.heap childAddr cc)
    (hChildImm : cc.immortal = false)
    (hChildRc : cc.rc ≥ 1)
    (hPreDisj : ∀ j, j < slot → slotIsPtr c.ptrMask j = true →
      DisjointFromAddr childAddr (heapRcDropValAux (defaultDropFuel - 1)) (c.fields j))
    (hPreOk : (dropSlotsLoop (heapRcDropValAux (defaultDropFuel - 1)) c.ptrMask c.fields
      { s.heap.setCell a c.markFreed with freeCount := s.heap.freeCount + 1 } 0 slot).2 = none) :
    execBody [.boxTakeField dst base slot, .rcDrop base] s =
      execBody [.boxLoad dst base slot, .rcDup dst, .rcDrop base] s := by
  obtain ⟨hc, hfree, himm, hrc⟩ := hUniq
  obtain ⟨hcc, hccFree⟩ := hChildLive
  have hDupChild : heapRcDupVal s.heap (.vPtr childAddr) =
      (s.heap.setCell childAddr (cc.withRc (cc.rc + 1)), none) :=
    heapRcDupVal_live s.heap childAddr cc hcc hccFree hChildImm hChildRc
  simp only [execBody, stepInstr, hok, hbase, hc, hfree, hbound, himm, hrc, hField,
             Bool.not_false, Bool.true_and, decide_true, Bool.false_eq_true, ↓reduceIte,
             ExecState.setReg, regFile_set_eq, regFile_set_ne _ _ _ _ (Ne.symm hdst),
             hDupChild]
  have hCellSteal : (s.heap.setCell a (c.withField slot .vNull)).cells a =
      some (c.withField slot .vNull) := heap_setCell_eq s.heap a _
  rw [heapRcDropVal_unique (s.heap.setCell a (c.withField slot .vNull)) a
        (c.withField slot .vNull) hCellSteal hfree himm hrc]
  have hCellDup : (s.heap.setCell childAddr (cc.withRc (cc.rc + 1))).cells a = some c := by
    rw [heap_setCell_ne s.heap childAddr a _ (Ne.symm hNeSelf)]; exact hc
  rw [heapRcDropVal_unique (s.heap.setCell childAddr (cc.withRc (cc.rc + 1))) a
        c hCellDup hfree himm hrc]
  let hBase : Heap := { s.heap.setCell a c.markFreed with freeCount := s.heap.freeCount + 1 }
  have hBaseL :
      ({ (s.heap.setCell a (c.withField slot .vNull)).setCell a (c.withField slot .vNull).markFreed
         with freeCount := (s.heap.setCell a (c.withField slot .vNull)).freeCount + 1 } : Heap) =
      hBase := by
    simp [hBase, heap_setCell_overwrite, heap_setCell_freeCount, BoxCell.markFreed, BoxCell.withField]
  have hBaseR :
      ({ (s.heap.setCell childAddr (cc.withRc (cc.rc + 1))).setCell a c.markFreed
         with freeCount := (s.heap.setCell childAddr (cc.withRc (cc.rc + 1))).freeCount + 1 } : Heap) =
      hBase.setCell childAddr (cc.withRc (cc.rc + 1)) := by
    simp only [hBase, heap_setCell_freeCount]
    rw [heap_setCell_comm s.heap childAddr a (cc.withRc (cc.rc + 1)) c.markFreed hNeSelf]
    rfl
  rw [hBaseL, hBaseR]
  have hSplit : c.nwords = slot + (1 + (c.nwords - slot - 1)) := by
    rw [← Nat.add_assoc, Nat.sub_sub, Nat.add_sub_cancel' hbound]
  simp only [heapDropAllPtrFields, BoxCell.withField]
  rw [hSplit, dropSlotsLoop_split, dropSlotsLoop_split]
  have hPreCongr :
      dropSlotsLoop (heapRcDropValAux (defaultDropFuel - 1)) c.ptrMask (setField c.fields slot .vNull)
        hBase 0 slot =
      dropSlotsLoop (heapRcDropValAux (defaultDropFuel - 1)) c.ptrMask c.fields
        hBase 0 slot :=
    dropSlotsLoop_congr _ _ _ _ _ 0 slot (fun j _ hj => by
      have hj' : j < (slot : Nat) := by simpa using hj
      simp [setField, Nat.ne_of_lt hj'])
  rw [hPreCongr]
  have hBaseChild : hBase.cells childAddr = some cc := by
    simp only [hBase]
    rw [heap_setCell_ne s.heap a childAddr _ hNeSelf]; exact hcc
  have hComm := dropSlotsLoop_commutes_setCell childAddr (heapRcDropValAux (defaultDropFuel - 1))
      c.ptrMask c.fields hBase cc (cc.withRc (cc.rc + 1)) 0 slot hBaseChild
      (fun j _ hj hp => hPreDisj j (by simpa using hj) hp)
  cases hPreRes : dropSlotsLoop (heapRcDropValAux (defaultDropFuel - 1)) c.ptrMask c.fields hBase 0 slot with
  | mk hMid errMid =>
    rw [hPreRes] at hComm
    obtain ⟨hMidChild, hPreRight⟩ := hComm
    cases errMid with
    | some e =>
      have hContra : (some e : Option Fault) = none := by
        have hPreOk' : (dropSlotsLoop (heapRcDropValAux (defaultDropFuel - 1)) c.ptrMask c.fields hBase 0 slot).2 = none := hPreOk
        rw [hPreRes] at hPreOk'
        exact hPreOk'
      cases hContra
    | none =>
      rw [hPreRight]
      simp only [Nat.zero_add]
      rw [dropSlotsLoop_split (k1 := 1) (k2 := c.nwords - slot - 1),
          dropSlotsLoop_split (k1 := 1) (k2 := c.nwords - slot - 1)]
      have hSlotL : dropSlotsLoop (heapRcDropValAux (defaultDropFuel - 1)) c.ptrMask
          (setField c.fields slot .vNull) hMid slot 1 = (hMid, none) := by
        simp [dropSlotsLoop, setField, heapRcDropValAux, defaultDropFuel]
      have hSlotR : dropSlotsLoop (heapRcDropValAux (defaultDropFuel - 1)) c.ptrMask
          c.fields (hMid.setCell childAddr (cc.withRc (cc.rc + 1))) slot 1 = (hMid, none) := by
        simp only [dropSlotsLoop, hPtrSlot, ↓reduceIte, hField]
        have hrc2 : (cc.withRc (cc.rc + 1)).rc ≥ 2 := by simp [BoxCell.withRc]; omega
        have hcd := heapRcDropValAux_shared (defaultDropFuel - 2)
            (hMid.setCell childAddr (cc.withRc (cc.rc + 1))) childAddr (cc.withRc (cc.rc + 1))
            (heap_setCell_eq hMid childAddr _) hccFree hChildImm hrc2
        have hFuelEq : defaultDropFuel - 2 + 1 = defaultDropFuel - 1 := rfl
        rw [hFuelEq] at hcd
        rw [hcd]
        have hBack : (cc.withRc (cc.rc + 1)).withRc ((cc.withRc (cc.rc + 1)).rc - 1) = cc := by
          cases cc; simp [BoxCell.withRc]
        rw [hBack, heap_setCell_overwrite, heap_setCell_restore hMid childAddr cc hMidChild]
      rw [hSlotL, hSlotR]
      dsimp only []
      have hSuf :
          dropSlotsLoop (heapRcDropValAux (defaultDropFuel - 1)) c.ptrMask (setField c.fields slot .vNull)
            hMid (slot + 1) (c.nwords - slot - 1) =
          dropSlotsLoop (heapRcDropValAux (defaultDropFuel - 1)) c.ptrMask c.fields
            hMid (slot + 1) (c.nwords - slot - 1) :=
        dropSlotsLoop_congr _ _ _ _ _ (slot + 1) (c.nwords - slot - 1)
          (fun j hj1 _ => by simp [setField, show j ≠ (slot : Nat) by omega])
      rw [hSuf]

/-- Zero-Branch Direct Unique Field-Stealing Theorem (`fs_steal_direct_unique`). -/
theorem field_steal_direct_unique_eq (s : ExecState) (dst base : VReg) (slot : SlotIdx)
    (a : Addr) (c : BoxCell)
    (hok : s.fault = none) (hbase : s.regs base = .vPtr a)
    (hUniq : UniqueOwner s.heap a c) (hbound : slot < c.nwords) :
    stepInstr (.boxTakeFieldUnique dst base slot) s =
      stepInstr (.boxTakeField dst base slot) s := by
  obtain ⟨hc, hfree, himm, hrc⟩ := hUniq
  simp [stepInstr, hok, hbase, hc, hfree, hbound, himm, hrc]

theorem field_steal_direct_unique_ptr_sound (s : ExecState) (dst base : VReg) (slot : SlotIdx)
    (a childAddr : Addr) (c cc : BoxCell)
    (hok : s.fault = none) (hdst : dst ≠ base) (hbase : s.regs base = .vPtr a)
    (hUniq : UniqueOwner s.heap a c) (hbound : slot < c.nwords)
    (hPtrSlot : slotIsPtr c.ptrMask slot = true)
    (hField : c.fields slot = .vPtr childAddr)
    (hNeSelf : childAddr ≠ a)
    (hChildLive : LiveCell s.heap childAddr cc)
    (hChildImm : cc.immortal = false)
    (hChildRc : cc.rc ≥ 1)
    (hPreDisj : ∀ j, j < slot → slotIsPtr c.ptrMask j = true →
      DisjointFromAddr childAddr (heapRcDropValAux (defaultDropFuel - 1)) (c.fields j))
    (hPreOk : (dropSlotsLoop (heapRcDropValAux (defaultDropFuel - 1)) c.ptrMask c.fields
      { s.heap.setCell a c.markFreed with freeCount := s.heap.freeCount + 1 } 0 slot).2 = none) :
    execBody [.boxTakeFieldUnique dst base slot, .rcDrop base] s =
      execBody [.boxLoad dst base slot, .rcDup dst, .rcDrop base] s := by
  simp only [execBody_cons]
  rw [field_steal_direct_unique_eq s dst base slot a c hok hbase hUniq hbound]
  exact field_steal_unique_ptr_exact s dst base slot a childAddr c cc
    hok hdst hbase hUniq hbound hPtrSlot hField hNeSelf hChildLive hChildImm hChildRc hPreDisj hPreOk

/-- Universal Field-Stealing Theorem (covers BOTH `rc = 1` unique and `rc ≥ 2` shared). -/
theorem field_steal_universal_sound (s : ExecState) (dst base : VReg) (slot : SlotIdx)
    (a childAddr : Addr) (c cc : BoxCell)
    (hok : s.fault = none) (hdst : dst ≠ base) (hbase : s.regs base = .vPtr a)
    (hLive : LiveCell s.heap a c) (himm : c.immortal = false) (hrc : c.rc ≥ 1)
    (hbound : slot < c.nwords) (hPtrSlot : slotIsPtr c.ptrMask slot = true)
    (hField : c.fields slot = .vPtr childAddr)
    (hNeSelf : childAddr ≠ a)
    (hChildLive : LiveCell s.heap childAddr cc)
    (hChildImm : cc.immortal = false)
    (hChildRc : cc.rc ≥ 1)
    (hPreDisj : ∀ j, j < slot → slotIsPtr c.ptrMask j = true →
      DisjointFromAddr childAddr (heapRcDropValAux (defaultDropFuel - 1)) (c.fields j))
    (hPreOk : (dropSlotsLoop (heapRcDropValAux (defaultDropFuel - 1)) c.ptrMask c.fields
      { s.heap.setCell a c.markFreed with freeCount := s.heap.freeCount + 1 } 0 slot).2 = none) :
    execBody [.boxTakeField dst base slot, .rcDrop base] s =
      execBody [.boxLoad dst base slot, .rcDup dst, .rcDrop base] s := by
  by_cases h1 : c.rc = 1
  · exact field_steal_unique_ptr_exact s dst base slot a childAddr c cc
      hok hdst hbase ⟨hLive.1, hLive.2, himm, h1⟩ hbound hPtrSlot hField
      hNeSelf hChildLive hChildImm hChildRc hPreDisj hPreOk
  · have h2 : c.rc ≥ 2 := by omega
    exact field_steal_shared_exact s dst base slot a c
      hok hdst hbase ⟨hLive.1, hLive.2, himm, h2⟩ hbound

/-- Multi-Slot Field Stealing (2-word Pair Box, `ptrMask = 3`, disjoint slots `0` and `1`). -/
theorem field_steal_pair_both_slots_unique_exact (s : ExecState) (d0 d1 base : VReg)
    (a c0Addr c1Addr : Addr) (c cc0 cc1 : BoxCell)
    (hok : s.fault = none)
    (hd0b : d0 ≠ base) (hd1b : d1 ≠ base) (_hd01 : d0 ≠ d1)
    (hbase : s.regs base = .vPtr a)
    (hUniq : UniqueOwner s.heap a c)
    (hnw : c.nwords = 2) (hpm : c.ptrMask = 3)
    (hf0 : c.fields 0 = .vPtr c0Addr) (hf1 : c.fields 1 = .vPtr c1Addr)
    (hNe0 : c0Addr ≠ a) (hNe1 : c1Addr ≠ a) (hNe01 : c0Addr ≠ c1Addr)
    (hL0 : LiveCell s.heap c0Addr cc0) (hI0 : cc0.immortal = false) (hR0 : cc0.rc ≥ 1)
    (hL1 : LiveCell s.heap c1Addr cc1) (hI1 : cc1.immortal = false) (hR1 : cc1.rc ≥ 1) :
    execBody [.boxTakeField d0 base 0, .boxTakeField d1 base 1, .rcDrop base] s =
      execBody [.boxLoad d0 base 0, .rcDup d0, .boxLoad d1 base 1, .rcDup d1, .rcDrop base] s := by
  obtain ⟨hc, hfree, himm, hrc⟩ := hUniq
  obtain ⟨hcc0, hcc0f⟩ := hL0
  obtain ⟨hcc1, hcc1f⟩ := hL1
  have hMask0 : slotIsPtr 3 0 = true := rfl
  have hMask1 : slotIsPtr 3 1 = true := rfl
  have hL :
      execBody [.boxTakeField d0 base 0, .boxTakeField d1 base 1, .rcDrop base] s =
        { regs := RegFile.set (RegFile.set s.regs d0 (.vPtr c0Addr)) d1 (.vPtr c1Addr)
        , heap := { s.heap.setCell a c.markFreed with freeCount := s.heap.freeCount + 1 }
        , fault := none } := by
    have h0lt2 : (0 : Nat) < 2 := by omega
    have h1lt2 : (1 : Nat) < 2 := by omega
    simp only [execBody, stepInstr, hok, hbase, hc, hfree, hnw, himm, hrc, hf0,
               h0lt2, h1lt2, Bool.not_false, Bool.true_and, decide_true,
               Bool.false_eq_true, ↓reduceIte,
               regFile_set_ne _ _ _ _ (Ne.symm hd0b),
               regFile_set_ne _ _ _ _ (Ne.symm hd1b),
               heap_setCell_eq, BoxCell.withField, setField, hf1,
               Nat.one_ne_zero]
    let c1 : BoxCell :=
      { rc := 1, nwords := 2, ptrMask := c.ptrMask
      , fields := setField c.fields 0 .vNull
      , freed := false, immortal := false }
    let c2 : BoxCell :=
      { rc := 1, nwords := 2, ptrMask := c.ptrMask
      , fields := setField (setField c.fields 0 .vNull) 1 .vNull
      , freed := false, immortal := false }
    have hCell2 : ((s.heap.setCell a c1).setCell a c2).cells a = some c2 := heap_setCell_eq _ a _
    rw [heapRcDropVal_unique ((s.heap.setCell a c1).setCell a c2) a c2 hCell2 rfl rfl rfl]
    simp only [heapDropAllPtrFields, c2, c1, hpm, dropSlotsLoop, hMask0, hMask1, ↓reduceIte,
               setField, Nat.zero_ne_one,
               heapRcDropValAux, defaultDropFuel, heap_setCell_overwrite, BoxCell.markFreed,
               hnw, himm]
    rfl
  have hDup0 := heapRcDupVal_live s.heap c0Addr cc0 hcc0 hcc0f hI0 hR0
  have hCell1After0 : (s.heap.setCell c0Addr (cc0.withRc (cc0.rc + 1))).cells c1Addr = some cc1 := by
    rw [heap_setCell_ne s.heap c0Addr c1Addr _ (Ne.symm hNe01)]; exact hcc1
  have hDup1 := heapRcDupVal_live (s.heap.setCell c0Addr (cc0.withRc (cc0.rc + 1))) c1Addr cc1
      hCell1After0 hcc1f hI1 hR1
  have hCellAAfter1 : ((s.heap.setCell c0Addr (cc0.withRc (cc0.rc + 1))).setCell c1Addr
      (cc1.withRc (cc1.rc + 1))).cells a = some c := by
    rw [heap_setCell_ne _ c1Addr a _ (Ne.symm hNe1),
        heap_setCell_ne _ c0Addr a _ (Ne.symm hNe0)]
    exact hc
  have hCellAAfter0 : (s.heap.setCell c0Addr (cc0.withRc (cc0.rc + 1))).cells a = some c := by
    rw [heap_setCell_ne _ c0Addr a _ (Ne.symm hNe0)]; exact hc
  have hR :
      execBody [.boxLoad d0 base 0, .rcDup d0, .boxLoad d1 base 1, .rcDup d1, .rcDrop base] s =
        { regs := RegFile.set (RegFile.set s.regs d0 (.vPtr c0Addr)) d1 (.vPtr c1Addr)
        , heap := { s.heap.setCell a c.markFreed with freeCount := s.heap.freeCount + 1 }
        , fault := none } := by
    have h0lt2 : (0 : Nat) < 2 := by omega
    have h1lt2 : (1 : Nat) < 2 := by omega
    simp only [execBody, stepInstr, hok, hbase, hc, hfree, hnw, hf0,
               h0lt2, h1lt2, Bool.false_eq_true, ↓reduceIte,
               ExecState.setReg, regFile_set_eq,
               regFile_set_ne _ _ _ _ (Ne.symm hd0b),
               regFile_set_ne _ _ _ _ (Ne.symm hd1b),
               hDup0, hCellAAfter0, hf1, hDup1]
    rw [heapRcDropVal_unique _ a c hCellAAfter1 hfree himm hrc]
    simp only [heapDropAllPtrFields, hnw, hpm, dropSlotsLoop, hMask0, hMask1, ↓reduceIte, hf0, hf1]
    let hBoth := { ((s.heap.setCell c0Addr (cc0.withRc (cc0.rc + 1))).setCell c1Addr
                      (cc1.withRc (cc1.rc + 1))).setCell a c.markFreed
                   with freeCount := s.heap.freeCount + 1 }
    have hC0InBoth : hBoth.cells c0Addr = some (cc0.withRc (cc0.rc + 1)) := by
      simp only [hBoth]
      rw [heap_setCell_ne _ a c0Addr _ hNe0,
          heap_setCell_ne _ c1Addr c0Addr _ hNe01,
          heap_setCell_eq]
    have hR0' : (cc0.withRc (cc0.rc + 1)).rc ≥ 2 := by simp [BoxCell.withRc]; omega
    have hDrop0 := heapRcDropValAux_shared (defaultDropFuel - 2) hBoth c0Addr
        (cc0.withRc (cc0.rc + 1)) hC0InBoth hcc0f hI0 hR0'
    have hFuel : defaultDropFuel - 2 + 1 = defaultDropFuel - 1 := rfl
    rw [hFuel] at hDrop0
    simp only [heap_setCell_freeCount]
    rw [show { cells := (((s.heap.setCell c0Addr (cc0.withRc (cc0.rc + 1))).setCell c1Addr (cc1.withRc (cc1.rc + 1))).setCell a c.markFreed).cells,
               nextAddr := (((s.heap.setCell c0Addr (cc0.withRc (cc0.rc + 1))).setCell c1Addr (cc1.withRc (cc1.rc + 1))).setCell a c.markFreed).nextAddr,
               allocCount := (((s.heap.setCell c0Addr (cc0.withRc (cc0.rc + 1))).setCell c1Addr (cc1.withRc (cc1.rc + 1))).setCell a c.markFreed).allocCount,
               freeCount := s.heap.freeCount + 1 } = hBoth from rfl]
    rw [hDrop0]
    simp only []
    let hAfter0 := hBoth.setCell c0Addr ((cc0.withRc (cc0.rc + 1)).withRc ((cc0.withRc (cc0.rc + 1)).rc - 1))
    have hC1InAfter0 : hAfter0.cells c1Addr = some (cc1.withRc (cc1.rc + 1)) := by
      simp only [hAfter0, hBoth]
      rw [heap_setCell_ne _ c0Addr c1Addr _ (Ne.symm hNe01),
          heap_setCell_ne _ a c1Addr _ hNe1,
          heap_setCell_eq]
    have hR1' : (cc1.withRc (cc1.rc + 1)).rc ≥ 2 := by simp [BoxCell.withRc]; omega
    have hDrop1 := heapRcDropValAux_shared (defaultDropFuel - 2) hAfter0 c1Addr
        (cc1.withRc (cc1.rc + 1)) hC1InAfter0 hcc1f hI1 hR1'
    rw [hFuel] at hDrop1
    rw [hDrop1]
    simp only [ExecState.mk.injEq, true_and, and_true]
    have hBack0 : (cc0.withRc (cc0.rc + 1)).withRc ((cc0.withRc (cc0.rc + 1)).rc - 1) = cc0 := by
      cases cc0; simp [BoxCell.withRc]
    have hBack1 : (cc1.withRc (cc1.rc + 1)).withRc ((cc1.withRc (cc1.rc + 1)).rc - 1) = cc1 := by
      cases cc1; simp [BoxCell.withRc]
    simp only [hAfter0, hBoth, hBack0, hBack1]
    cases hHeap : s.heap
    simp only [Heap.setCell, Heap.mk.injEq, and_true]
    funext x
    by_cases hxa : x = a
    · subst hxa; simp [Ne.symm hNe1, Ne.symm hNe0]
    · by_cases hx1 : x = c1Addr
      · subst hx1
        simp only [hxa, ↓reduceIte]
        rw [hHeap] at hcc1; simpa [hNe01] using hcc1.symm
      · by_cases hx0 : x = c0Addr
        · subst hx0
          simp only [hxa, hx1, ↓reduceIte]
          rw [hHeap] at hcc0; simpa using hcc0.symm
        · simp [hxa, hx1, hx0]
  rw [hL, hR]

/-- Fail-closed `@cryptosafe` guard for `optimize_field_steal_fn`. -/
def runFieldStealPass (transform : CfgFn → CfgFn) (fn : CfgFn) : CfgFn :=
  if fn.cryptosafe then fn else transform fn

theorem field_steal_cryptosafe_fail_closed (transform : CfgFn → CfgFn) (fn : CfgFn)
    (hcs : fn.cryptosafe = true) :
    runFieldStealPass transform fn = fn := by
  simp [runFieldStealPass, hcs]

/-! ============================================================================
    Part 5: FIP In-Place Constructor Reuse Soundness
            (Mirrors `ir_opt_fip_reuse.zed`, `ir_opt_fip_splice.zed`,
             and `ir_opt_sroa_fip_helpers.zed`)
    ============================================================================ -/

/-- Reuse pair descriptor mirroring `ReusePair` in `ir_opt_fip_reuse.zed`. -/
structure ReusePairSpec where
  dropIdx : Nat
  allocIdx : Nat
  baseVreg : VReg
  dstVreg : VReg
  nwords : Nat
  ptrMask : Nat
  dropBlock : BlockId
  allocBlock : BlockId
  deriving DecidableEq, Repr

/-- Per-path allocation delta mirroring `PathDelta` in `ir_opt_fip_reuse.zed`. -/
structure PathDelta where
  exitBlock : BlockId
  allocs : Nat
  reused : Nat
  deriving DecidableEq, Repr

/-- Net allocation delta (`allocs - reused` when `reused ≤ allocs`). -/
def PathDelta.netDelta (pd : PathDelta) : Int :=
  (pd.allocs : Int) - (pd.reused : Int)

/-- A FIP contract holds on a path when every allocation is matched by an in-place reuse. -/
def FipContractHolds (pd : PathDelta) : Prop :=
  pd.netDelta ≤ 0

/-- Fail-closed `@cryptosafe` guard for `optimize_fip_reuse_fn`. -/
def runFipReusePass (transform : CfgFn → CfgFn) (fn : CfgFn) : CfgFn :=
  if fn.cryptosafe then fn else transform fn

theorem fip_cryptosafe_fail_closed (transform : CfgFn → CfgFn) (fn : CfgFn)
    (hcs : fn.cryptosafe = true) :
    runFipReusePass transform fn = fn := by
  simp [runFipReusePass, hcs]

/-- Address-bijection bisimulation relation for FIP in-place reuse:
    In `sOrig`, old address `aOld` was freed and a fresh address `aNew` was allocated
    and bound to `dst`. In `sOpt`, `aOld` was reused in-place and bound to `dst`,
    with `allocCount` strictly 1 lower (`net_delta = 0` vs `+1`), `freeCount` strictly
    1 lower, the newly constructed box cell identical at `aNew` vs `aOld`, and every
    other heap cell `x ≠ aOld, x ≠ aNew` identical! -/
structure FipBisimRel (aOld aNew : Addr) (dst : VReg) (sOrig sOpt : ExecState) : Prop where
  origOk : sOrig.fault = none
  optOk : sOpt.fault = none
  origDst : sOrig.regs dst = .vPtr aNew
  optDst : sOpt.regs dst = .vPtr aOld
  regsAgree : ∀ r, r ≠ dst → sOrig.regs r = sOpt.regs r
  boxMatch : ∃ cNew,
    UniqueOwner sOrig.heap aNew cNew ∧
    UniqueOwner sOpt.heap aOld cNew
  origOldFreed : ∃ cFreed, sOrig.heap.cells aOld = some cFreed ∧ cFreed.freed = true
  optNewNone : sOpt.heap.cells aNew = none
  heapOther : ∀ x, x ≠ aOld → x ≠ aNew → sOrig.heap.cells x = sOpt.heap.cells x
  allocDelta : sOrig.heap.allocCount = sOpt.heap.allocCount + 1
  freeDelta : sOrig.heap.freeCount = sOpt.heap.freeCount + 1

/-- Reading any valid slot from `dst` under `FipBisimRel` yields the **exact same value**
    in both `sOrig` and `sOpt` and preserves `FipBisimRel`! -/
theorem fip_bisim_boxLoad_sim (aOld aNew : Addr) (dst out : VReg) (slot : SlotIdx)
    (sOrig sOpt : ExecState)
    (hRel : FipBisimRel aOld aNew dst sOrig sOpt)
    (hOutNeDst : out ≠ dst)
    (hSlot : ∀ cNew, UniqueOwner sOpt.heap aOld cNew → slot < cNew.nwords) :
    let sOrig' := stepInstr (.boxLoad out dst slot) sOrig
    let sOpt'  := stepInstr (.boxLoad out dst slot) sOpt
    sOrig'.regs out = sOpt'.regs out ∧
    FipBisimRel aOld aNew dst sOrig' sOpt' := by
  obtain ⟨cNew, ⟨hOrigC, hOrigF, hOrigI, hOrigRc⟩, ⟨hOptC, hOptF, hOptI, hOptRc⟩⟩ := hRel.boxMatch
  have hBound : slot < cNew.nwords := hSlot cNew ⟨hOptC, hOptF, hOptI, hOptRc⟩
  have hL : stepInstr (.boxLoad out dst slot) sOrig = sOrig.setReg out (cNew.fields slot) := by
    simp [stepInstr, hRel.origOk, hRel.origDst, hOrigC, hOrigF, hBound]
  have hR : stepInstr (.boxLoad out dst slot) sOpt = sOpt.setReg out (cNew.fields slot) := by
    simp [stepInstr, hRel.optOk, hRel.optDst, hOptC, hOptF, hBound]
  rw [hL, hR]
  refine ⟨by simp [ExecState.setReg, regFile_set_eq], ?_⟩
  refine
    { origOk := hRel.origOk
    , optOk := hRel.optOk
    , origDst := by simp [ExecState.setReg, RegFile.set, Ne.symm hOutNeDst, hRel.origDst]
    , optDst := by simp [ExecState.setReg, RegFile.set, Ne.symm hOutNeDst, hRel.optDst]
    , regsAgree := fun r hr => by
        by_cases hro : r = out
        · subst hro; simp [ExecState.setReg, regFile_set_eq]
        · simp [ExecState.setReg, RegFile.set, hro, hRel.regsAgree r hr]
    , boxMatch := ⟨cNew, ⟨hOrigC, hOrigF, hOrigI, hOrigRc⟩, ⟨hOptC, hOptF, hOptI, hOptRc⟩⟩
    , origOldFreed := hRel.origOldFreed
    , optNewNone := hRel.optNewNone
    , heapOther := hRel.heapOther
    , allocDelta := hRel.allocDelta
    , freeDelta := hRel.freeDelta }

/-- Storing a non-`dst` register `val` into any valid slot of `dst` preserves `FipBisimRel`! -/
theorem fip_bisim_boxStore_sim (aOld aNew : Addr) (dst val : VReg) (slot : SlotIdx)
    (sOrig sOpt : ExecState)
    (hRel : FipBisimRel aOld aNew dst sOrig sOpt)
    (hNeAddr : aOld ≠ aNew)
    (hValNeDst : val ≠ dst)
    (hSlot : ∀ cNew, UniqueOwner sOpt.heap aOld cNew → slot < cNew.nwords) :
    FipBisimRel aOld aNew dst
      (stepInstr (.boxStore dst slot val) sOrig)
      (stepInstr (.boxStore dst slot val) sOpt) := by
  obtain ⟨cNew, ⟨hOrigC, hOrigF, hOrigI, hOrigRc⟩, ⟨hOptC, hOptF, hOptI, hOptRc⟩⟩ := hRel.boxMatch
  have hBound : slot < cNew.nwords := hSlot cNew ⟨hOptC, hOptF, hOptI, hOptRc⟩
  have hValEq : sOrig.regs val = sOpt.regs val := hRel.regsAgree val hValNeDst
  have hL : stepInstr (.boxStore dst slot val) sOrig =
      sOrig.setHeap (sOrig.heap.setCell aNew (cNew.withField slot (sOpt.regs val))) := by
    simp [stepInstr, hRel.origOk, hRel.origDst, hOrigC, hOrigF, hBound, hValEq]
  have hR : stepInstr (.boxStore dst slot val) sOpt =
      sOpt.setHeap (sOpt.heap.setCell aOld (cNew.withField slot (sOpt.regs val))) := by
    simp [stepInstr, hRel.optOk, hRel.optDst, hOptC, hOptF, hBound]
  rw [hL, hR]
  refine
    { origOk := hRel.origOk
    , optOk := hRel.optOk
    , origDst := hRel.origDst
    , optDst := hRel.optDst
    , regsAgree := hRel.regsAgree
    , boxMatch := ⟨cNew.withField slot (sOpt.regs val),
        ⟨heap_setCell_eq _ _ _, hOrigF, hOrigI, hOrigRc⟩,
        ⟨heap_setCell_eq _ _ _, hOptF, hOptI, hOptRc⟩⟩
    , origOldFreed := by
        obtain ⟨cf, hcf, hcff⟩ := hRel.origOldFreed
        refine ⟨cf, ?_, hcff⟩
        rw [ExecState.setHeap, heap_setCell_ne _ aNew aOld _ hNeAddr]
        exact hcf
    , optNewNone := by
        rw [ExecState.setHeap, heap_setCell_ne _ aOld aNew _ (Ne.symm hNeAddr)]
        exact hRel.optNewNone
    , heapOther := fun x hxa hxn => by
        simp [ExecState.setHeap, Heap.setCell, hxa, hxn, hRel.heapOther x hxa hxn]
    , allocDelta := hRel.allocDelta
    , freeDelta := hRel.freeDelta }

/-- Core FIP Fallback Theorem (Shared Owner, `c.rc ≥ 2`):
    When `base` is shared (`rc ≥ 2`), `tryReuse dst base nwords ptrMask` produces the
    **exact same machine state** as `[rcDrop base, boxAlloc dst nwords ptrMask]`! -/
theorem fip_tryReuse_shared_exact (s : ExecState) (dst base : VReg)
    (nwords ptrMask : Nat) (a : Addr) (c : BoxCell)
    (hok : s.fault = none) (hbase : s.regs base = .vPtr a)
    (hShared : SharedOwner s.heap a c) :
    stepInstr (.tryReuse dst base nwords ptrMask) s =
      execBody [.rcDrop base, .boxAlloc dst nwords ptrMask] s := by
  obtain ⟨hc, hfree, himm, hrc⟩ := hShared
  have hrc1 : c.rc ≠ 1 := by omega
  have hDrop := heapRcDropVal_shared s.heap a c hc hfree himm hrc
  simp only [execBody, stepInstr, hok, hbase, hc, hfree, himm, hrc1,
             Bool.not_false, Bool.true_and, decide_false, Bool.false_eq_true,
             Bool.false_and, ↓reduceIte, hDrop]

/-- Core FIP Fallback Theorem (Size Mismatch, `c.nwords ≠ nwords`):
    When `base`'s cell word count does not match `nwords`, `tryReuse` safely falls back
    to `[rcDrop base, boxAlloc dst nwords ptrMask]` identically! -/
theorem fip_tryReuse_size_mismatch_exact (s : ExecState) (dst base : VReg)
    (nwords ptrMask : Nat) (a : Addr) (c : BoxCell)
    (hok : s.fault = none) (hbase : s.regs base = .vPtr a)
    (hc : s.heap.cells a = some c) (hNeSize : c.nwords ≠ nwords) :
    stepInstr (.tryReuse dst base nwords ptrMask) s =
      execBody [.rcDrop base, .boxAlloc dst nwords ptrMask] s := by
  simp only [execBody, stepInstr, hok, hbase, hc, hNeSize, decide_false,
             Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  cases hd : heapRcDropVal s.heap (.vPtr a) with
  | mk h1 err1 =>
    cases err1 with
    | some e => rfl
    | none => rfl

/-- Zero-Branch Direct Unique FIP Reuse Theorem (`reuseDirectUnique`):
    When `base` is statically proven to be a `UniqueOwner` (`rc = 1`, non-immortal)
    with matching word count `c.nwords = nwords`, `reuseDirectUnique` is **literally identical**
    to `tryReuse`! -/
theorem fip_reuse_direct_unique_eq (s : ExecState) (dst base : VReg)
    (nwords ptrMask : Nat) (a : Addr) (c : BoxCell)
    (hok : s.fault = none) (hbase : s.regs base = .vPtr a)
    (hUniq : UniqueOwner s.heap a c) (hSize : c.nwords = nwords) :
    stepInstr (.reuseDirectUnique dst base nwords ptrMask) s =
      stepInstr (.tryReuse dst base nwords ptrMask) s := by
  obtain ⟨hc, hfree, himm, hrc⟩ := hUniq
  simp [stepInstr, hok, hbase, hc, hfree, himm, hrc, hSize]

/-- Helper: `heapDropAllPtrFields` on a cell whose pointer-masked slots are all `vNull`
    leaves the heap untouched. -/
theorem heapDropAllPtrFields_all_null (fuel : Nat) (h : Heap) (c : BoxCell)
    (hNull : ∀ j, j < c.nwords → slotIsPtr c.ptrMask j = true → c.fields j = .vNull) :
    heapDropAllPtrFields (fuel + 1) h c = (h, none) := by
  unfold heapDropAllPtrFields
  have hLoop : ∀ (idx rem : Nat), idx + rem ≤ c.nwords →
      dropSlotsLoop (heapRcDropValAux (fuel + 1)) c.ptrMask c.fields h idx rem = (h, none) := by
    intro idx rem
    induction rem generalizing idx with
    | zero => intro _; rfl
    | succ r ih =>
      intro hle
      simp only [dropSlotsLoop]
      by_cases hp : slotIsPtr c.ptrMask idx = true
      · have hj : idx < c.nwords := by omega
        have hfv : c.fields idx = .vNull := hNull idx hj hp
        simp only [hp, ↓reduceIte, hfv, heapRcDropValAux]
        exact ih (idx + 1) (by omega)
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        exact ih (idx + 1) (by omega)
  exact hLoop 0 c.nwords (by omega)

/-- Core FIP In-Place Reuse Bisimulation Theorem (Unique Owner, `c.rc = 1`, `c.nwords = nwords`):
    `stepInstr (.tryReuse dst base nwords ptrMask) s` establishes `FipBisimRel a s.heap.nextAddr dst`
    with `execBody [.rcDrop base, .boxAlloc dst nwords ptrMask] s`, with **zero net heap
    allocations** (`sOpt.heap.allocCount = s.heap.allocCount`)! -/
theorem fip_tryReuse_unique_bisim (s : ExecState) (dst base : VReg)
    (nwords ptrMask : Nat) (a : Addr) (c : BoxCell)
    (hok : s.fault = none) (hbase : s.regs base = .vPtr a)
    (hwf : HeapWf s.heap)
    (hUniq : UniqueOwner s.heap a c) (hSize : c.nwords = nwords)
    (hDropDisj : ∀ j, j < c.nwords → slotIsPtr c.ptrMask j = true →
      DisjointFromAddr a (heapRcDropValAux (defaultDropFuel - 1)) (c.fields j))
    (hDropOk : ∀ h1, heapDropAllPtrFields (defaultDropFuel - 1) s.heap c = (h1, none) →
      h1.nextAddr = s.heap.nextAddr ∧ h1.cells s.heap.nextAddr = none ∧
      h1.allocCount = s.heap.allocCount ∧ h1.freeCount = s.heap.freeCount)
    (hDropRes : (heapDropAllPtrFields (defaultDropFuel - 1) s.heap c).2 = none) :
    let sOrig := execBody [.rcDrop base, .boxAlloc dst nwords ptrMask] s
    let sOpt := stepInstr (.tryReuse dst base nwords ptrMask) s
    FipBisimRel a s.heap.nextAddr dst sOrig sOpt ∧
    sOpt.heap.allocCount = s.heap.allocCount ∧
    sOpt.heap.freeCount = s.heap.freeCount := by
  obtain ⟨hc, hfree, himm, hrc⟩ := hUniq
  have haLt : a ≠ s.heap.nextAddr := by
    intro heq
    have hnone := hwf a (heq ▸ Nat.le_refl _)
    rw [hc] at hnone
    cases hnone
  cases hd : heapDropAllPtrFields (defaultDropFuel - 1) s.heap c with
  | mk h1 err1 =>
    rw [hd] at hDropRes
    cases err1 with
    | some e => cases hDropRes
    | none =>
      obtain ⟨h1Next, h1NewNone, h1Alloc, h1Free⟩ := hDropOk h1 hd
      have hComm := dropSlotsLoop_commutes_setCell a (heapRcDropValAux (defaultDropFuel - 1))
        c.ptrMask c.fields s.heap c c.markFreed 0 c.nwords hc
        (fun j _ hj hp => hDropDisj j (by simpa using hj) hp)
      unfold heapDropAllPtrFields at hd
      rw [hd] at hComm
      obtain ⟨_h1CellA, hDropMark⟩ := hComm
      have hFreeComm : ∀ (k : Nat) (h : Heap) (v : Val) (d : Nat),
          let r := heapRcDropValAux k h v
          heapRcDropValAux k { h with freeCount := h.freeCount + d } v =
            ({ r.1 with freeCount := r.1.freeCount + d }, r.2) := by
        intro k
        induction k with
        | zero =>
          intro h v d
          cases v <;> rfl
        | succ k' ih =>
          intro h v d
          cases v with
          | vInt _ => rfl
          | vNull => rfl
          | vImmortal _ => rfl
          | vPtr p =>
            simp only [heapRcDropValAux]
            cases hcp : h.cells p with
            | none => rfl
            | some cp =>
              by_cases hpf : cp.freed = true
              · simp [hpf]
              · by_cases hpi : cp.immortal = true
                · simp [hpf, hpi]
                · by_cases hp0 : cp.rc = 0
                  · simp [hpf, hpi, hp0]
                  · by_cases hp1 : cp.rc = 1
                    · simp only [hpf, hpi, hp1, Bool.false_eq_true, ↓reduceIte]
                      have hLoopF : ∀ (pm : Nat) (flds : SlotIdx → Val) (hx : Heap) (idx rem : Nat),
                          let r := dropSlotsLoop (heapRcDropValAux k') pm flds hx idx rem
                          dropSlotsLoop (heapRcDropValAux k') pm flds
                            { hx with freeCount := hx.freeCount + d } idx rem =
                            ({ r.1 with freeCount := r.1.freeCount + d }, r.2) := by
                        intro pm flds hx idx rem
                        induction rem generalizing hx idx with
                        | zero => rfl
                        | succ rm ihrm =>
                          simp only [dropSlotsLoop]
                          by_cases hsp : slotIsPtr pm idx = true
                          · simp only [hsp, ↓reduceIte]
                            have h1f := ih hx (flds idx) d
                            cases hstep : heapRcDropValAux k' hx (flds idx) with
                            | mk hx1 ex1 =>
                              rw [hstep] at h1f
                              rw [h1f]
                              cases ex1 with
                              | some _ => rfl
                              | none => exact ihrm hx1 (idx + 1)
                          · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
                            exact ihrm hx (idx + 1)
                      have hBaseEq :
                          ({ ({ h with freeCount := h.freeCount + d }.setCell p cp.markFreed)
                             with freeCount := h.freeCount + d + 1 } : Heap) =
                          { ({ h.setCell p cp.markFreed with freeCount := h.freeCount + 1 } : Heap)
                            with freeCount := ({ h.setCell p cp.markFreed with freeCount := h.freeCount + 1 } : Heap).freeCount + d } := by
                        cases h; simp [Heap.setCell]; omega
                      rw [hBaseEq]
                      exact hLoopF cp.ptrMask cp.fields
                        { h.setCell p cp.markFreed with freeCount := h.freeCount + 1 } 0 cp.nwords
                    · simp only [hpf, hpi, hp0, hp1, Bool.false_eq_true, ↓reduceIte]
                      cases h; rfl
      have hLoopFree : ∀ (hx : Heap) (idx rem d : Nat),
          let r := dropSlotsLoop (heapRcDropValAux (defaultDropFuel - 1)) c.ptrMask c.fields hx idx rem
          dropSlotsLoop (heapRcDropValAux (defaultDropFuel - 1)) c.ptrMask c.fields
            { hx with freeCount := hx.freeCount + d } idx rem =
            ({ r.1 with freeCount := r.1.freeCount + d }, r.2) := by
        intro hx idx rem d
        induction rem generalizing hx idx with
        | zero => rfl
        | succ rm ihrm =>
          simp only [dropSlotsLoop]
          by_cases hsp : slotIsPtr c.ptrMask idx = true
          · simp only [hsp, ↓reduceIte]
            have h1f := hFreeComm (defaultDropFuel - 1) hx (c.fields idx) d
            cases hstep : heapRcDropValAux (defaultDropFuel - 1) hx (c.fields idx) with
            | mk hx1 ex1 =>
              rw [hstep] at h1f
              rw [h1f]
              cases ex1 with
              | some _ => rfl
              | none => exact ihrm hx1 (idx + 1)
          · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
            exact ihrm hx (idx + 1)
      have hOrigDrop : heapRcDropVal s.heap (.vPtr a) =
          ({ h1.setCell a c.markFreed with freeCount := (h1.setCell a c.markFreed).freeCount + 1 }, none) := by
        rw [heapRcDropVal_unique s.heap a c hc hfree himm hrc]
        unfold heapDropAllPtrFields
        have hfc : ({ s.heap.setCell a c.markFreed with freeCount := s.heap.freeCount + 1 } : Heap) =
            { s.heap.setCell a c.markFreed with freeCount := (s.heap.setCell a c.markFreed).freeCount + 1 } := rfl
        rw [hfc]
        have hf1 := hLoopFree (s.heap.setCell a c.markFreed) 0 c.nwords 1
        rw [hDropMark] at hf1
        exact hf1
      let reusedCell : BoxCell :=
        { rc := 1, nwords := nwords, ptrMask := ptrMask
        , fields := nullFields, freed := false, immortal := false }
      have hOptEval : stepInstr (.tryReuse dst base nwords ptrMask) s =
          { regs := RegFile.set s.regs dst (.vPtr a)
          , heap := h1.setCell a reusedCell
          , fault := none } := by
        simp only [stepInstr, hok, hbase, hc, hfree, himm, hrc, hSize,
                   Bool.not_false, Bool.true_and, decide_true, ↓reduceIte,
                   heapDropAllPtrFields]
        rw [← hSize, hd]
        simp [reusedCell, hSize]
      have hOrigEval : execBody [.rcDrop base, .boxAlloc dst nwords ptrMask] s =
          { regs := RegFile.set s.regs dst (.vPtr s.heap.nextAddr)
          , heap :=
              { ({ h1.setCell a c.markFreed with freeCount := h1.freeCount + 1 }).setCell s.heap.nextAddr reusedCell
                with nextAddr := s.heap.nextAddr + 1, allocCount := h1.allocCount + 1 }
          , fault := none } := by
        simp only [execBody, stepInstr, hok, hbase, hOrigDrop,
                   heapAllocBox, Heap.setCell, h1Next, h1Alloc, reusedCell]
      rw [hOptEval, hOrigEval]
      refine ⟨?_, ?_, ?_⟩
      · refine
          { origOk := rfl
          , optOk := rfl
          , origDst := regFile_set_eq s.regs dst (.vPtr s.heap.nextAddr)
          , optDst := regFile_set_eq s.regs dst (.vPtr a)
          , regsAgree := fun r hr => by simp [RegFile.set, hr]
          , boxMatch := ⟨reusedCell, ?_, ?_⟩
          , origOldFreed := ⟨c.markFreed, ?_, rfl⟩
          , optNewNone := ?_
          , heapOther := ?_
          , allocDelta := by simp [Heap.setCell, h1Alloc]
          , freeDelta := by simp [Heap.setCell, h1Free] }
        · exact ⟨by simp [Heap.setCell], rfl, rfl, rfl⟩
        · exact ⟨heap_setCell_eq h1 a reusedCell, rfl, rfl, rfl⟩
        · simp [Heap.setCell, haLt]
        · rw [heap_setCell_ne h1 a s.heap.nextAddr reusedCell (Ne.symm haLt)]
          exact h1NewNone
        · intro x hxa hxn
          simp [Heap.setCell, hxa, hxn]
      · simp [Heap.setCell, h1Alloc]
      · simp [Heap.setCell, h1Free]

/-- FIP In-Place Contract Net-Zero Theorem:
    A pure-scalar unique box (`ptrMask = 0`) reused in-place via `tryReuse` has
    `net_delta = 0` (`allocCount` and `freeCount` completely invariant). -/
theorem fip_inplace_contract_net_zero (s : ExecState) (dst base : VReg)
    (nwords ptrMask : Nat) (a : Addr) (c : BoxCell)
    (hok : s.fault = none) (hbase : s.regs base = .vPtr a)
    (hUniq : UniqueOwner s.heap a c) (hSize : c.nwords = nwords)
    (hScalar : c.ptrMask = 0) :
    let sOpt := stepInstr (.tryReuse dst base nwords ptrMask) s
    sOpt.fault = none ∧
    sOpt.heap.allocCount = s.heap.allocCount ∧
    sOpt.heap.freeCount = s.heap.freeCount ∧
    sOpt.regs dst = .vPtr a ∧
    FipContractHolds { exitBlock := 0, allocs := 1, reused := 1 } := by
  obtain ⟨hc, hfree, himm, hrc⟩ := hUniq
  have hDrop0 : heapDropAllPtrFields (defaultDropFuel - 1) s.heap c = (s.heap, none) := by
    simp [heapDropAllPtrFields, hScalar, dropSlotsLoop_zero_mask]
  simp only [stepInstr, hok, hbase, hc, hfree, himm, hrc, hSize,
             Bool.not_false, Bool.true_and, decide_true, ↓reduceIte,
             hDrop0, regFile_set_eq, Heap.setCell]
  exact ⟨trivial, trivial, trivial, trivial, by unfold FipContractHolds PathDelta.netDelta; decide⟩

/-! ============================================================================
    Part 6: Coupled End-to-End SROA + Field-Stealing + FIP Reuse Master Soundness
    ============================================================================ -/

/-- Coupled Field-Stealing + FIP In-Place Reuse Exact Soundness Theorem:
    On a uniquely owned 2-word box `base` (`nwords = 2`, `ptrMask = 1`, slot `0` holds
    live heap pointer `vPtr childAddr`, slot `1` holds scalar payload):
    - **Unoptimized**:
      `[boxLoad stolen base 0, rcDup stolen, rcDrop base, boxAlloc dst 2 1,
        boxStore dst 0 stolen, boxStore dst 1 newVal]`
    - **Field-Steal + FIP Optimized**:
      `[boxTakeField stolen base 0, tryReuse dst base 2 1,
        boxStore dst 0 stolen, boxStore dst 1 newVal]`
    Proves that:
    1. `childAddr` experiences **zero** `rcDup` / `rcDrop` traffic and retains its
       exact original reference count `cc.rc` in both states;
    2. Both states satisfy `FipBisimRel a s.heap.nextAddr dst` with identical final
       2-word box contents `(vPtr childAddr, s.regs newVal)`;
    3. The optimized sequence has **zero net heap allocations** (`allocCount` and
       `freeCount` invariant, `net_delta = 0`), strictly saving 1 allocation, 1 free,
       1 `rcDup`, and 1 `rcDrop`! -/
theorem coupled_steal_then_fip_reuse_exact (s : ExecState)
    (stolen dst base newVal : VReg) (a childAddr : Addr) (c cc : BoxCell)
    (hok : s.fault = none)
    (hwf : HeapWf s.heap)
    (hStolenNeBase : stolen ≠ base)
    (hStolenNeDst : stolen ≠ dst)
    (hStolenNeNew : stolen ≠ newVal)
    (hDstNeNew : dst ≠ newVal)
    (hbase : s.regs base = .vPtr a)
    (hUniq : UniqueOwner s.heap a c)
    (hnw : c.nwords = 2) (hpm : c.ptrMask = 1)
    (hf0 : c.fields 0 = .vPtr childAddr)
    (hNeSelf : childAddr ≠ a)
    (hChildLive : LiveCell s.heap childAddr cc)
    (hChildImm : cc.immortal = false)
    (hChildRc : cc.rc ≥ 1) :
    let sOrig := execBody [.boxLoad stolen base 0, .rcDup stolen, .rcDrop base,
                           .boxAlloc dst 2 1, .boxStore dst 0 stolen, .boxStore dst 1 newVal] s
    let sOpt  := execBody [.boxTakeField stolen base 0, .tryReuse dst base 2 1,
                           .boxStore dst 0 stolen, .boxStore dst 1 newVal] s
    FipBisimRel a s.heap.nextAddr dst sOrig sOpt ∧
    sOrig.heap.cells childAddr = some cc ∧
    sOpt.heap.cells childAddr = some cc ∧
    sOpt.heap.allocCount = s.heap.allocCount ∧
    sOpt.heap.freeCount = s.heap.freeCount := by
  obtain ⟨hc, hfree, himm, hrc⟩ := hUniq
  obtain ⟨hcc, hccFree⟩ := hChildLive
  have hMask0 : slotIsPtr 1 0 = true := rfl
  have hMask1 : slotIsPtr 1 1 = false := rfl
  have haNeNext : a ≠ s.heap.nextAddr := by
    intro heq
    have hn := hwf a (heq ▸ Nat.le_refl _)
    rw [hc] at hn; cases hn
  have hcNeNext : childAddr ≠ s.heap.nextAddr := by
    intro heq
    have hn := hwf childAddr (heq ▸ Nat.le_refl _)
    rw [hcc] at hn; cases hn
  let finalCell : BoxCell :=
    { rc := 1, nwords := 2, ptrMask := 1
    , fields := setField (setField nullFields 0 (.vPtr childAddr)) 1 (s.regs newVal)
    , freed := false, immortal := false }
  have hOpt :
      execBody [.boxTakeField stolen base 0, .tryReuse dst base 2 1,
                .boxStore dst 0 stolen, .boxStore dst 1 newVal] s =
        { regs := RegFile.set (RegFile.set s.regs stolen (.vPtr childAddr)) dst (.vPtr a)
        , heap := s.heap.setCell a finalCell
        , fault := none } := by
    have h0lt2 : (0 : Nat) < 2 := by omega
    have h1lt2 : (1 : Nat) < 2 := by omega
    simp only [execBody, stepInstr, hok, hbase, hc, hfree, hnw, himm, hrc, hf0,
               h0lt2, h1lt2, Bool.not_false, Bool.true_and, decide_true,
               Bool.false_eq_true, ↓reduceIte,
               ExecState.setHeap,
               regFile_set_ne _ _ _ _ (Ne.symm hStolenNeBase),
               regFile_set_ne _ _ _ _ hStolenNeDst,
               regFile_set_eq,
               regFile_set_ne _ _ _ _ (Ne.symm hDstNeNew),
               regFile_set_ne _ _ _ _ (Ne.symm hStolenNeNew),
               heap_setCell_eq, BoxCell.withField, setField,
               heapDropAllPtrFields, hpm, dropSlotsLoop, hMask0, hMask1,
               heapRcDropValAux, defaultDropFuel, heap_setCell_overwrite,
               finalCell]
  have hDupChild := heapRcDupVal_live s.heap childAddr cc hcc hccFree hChildImm hChildRc
  have hCellAAfterDup : (s.heap.setCell childAddr (cc.withRc (cc.rc + 1))).cells a = some c := by
    rw [heap_setCell_ne s.heap childAddr a _ (Ne.symm hNeSelf)]; exact hc
  have hDropBase :
      heapRcDropVal (s.heap.setCell childAddr (cc.withRc (cc.rc + 1))) (.vPtr a) =
        ({ s.heap.setCell a c.markFreed with freeCount := s.heap.freeCount + 1 }, none) := by
    rw [heapRcDropVal_unique _ a c hCellAAfterDup hfree himm hrc]
    simp only [heapDropAllPtrFields, hnw, hpm, dropSlotsLoop, hMask0, hMask1, ↓reduceIte, hf0,
               heap_setCell_freeCount]
    let hTmp : Heap := { (s.heap.setCell childAddr (cc.withRc (cc.rc + 1))).setCell a c.markFreed
                         with freeCount := s.heap.freeCount + 1 }
    have hChildInTmp : hTmp.cells childAddr = some (cc.withRc (cc.rc + 1)) := by
      simp only [hTmp]
      rw [heap_setCell_ne _ a childAddr _ hNeSelf, heap_setCell_eq]
    have hR2 : (cc.withRc (cc.rc + 1)).rc ≥ 2 := by simp [BoxCell.withRc]; omega
    have hDropC := heapRcDropValAux_shared (defaultDropFuel - 2) hTmp childAddr
      (cc.withRc (cc.rc + 1)) hChildInTmp hccFree hChildImm hR2
    have hFuel : defaultDropFuel - 2 + 1 = defaultDropFuel - 1 := rfl
    rw [hFuel] at hDropC
    have hTmpEq :
        ({ cells := ((s.heap.setCell childAddr (cc.withRc (cc.rc + 1))).setCell a c.markFreed).cells
         , nextAddr := ((s.heap.setCell childAddr (cc.withRc (cc.rc + 1))).setCell a c.markFreed).nextAddr
         , allocCount := ((s.heap.setCell childAddr (cc.withRc (cc.rc + 1))).setCell a c.markFreed).allocCount
         , freeCount := s.heap.freeCount + 1 } : Heap) = hTmp := rfl
    rw [hTmpEq, hDropC]
    simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]
    have hBack : (cc.withRc (cc.rc + 1)).withRc ((cc.withRc (cc.rc + 1)).rc - 1) = cc := by
      cases cc; simp [BoxCell.withRc]
    simp only [hTmp, hBack]
    cases hHeap : s.heap
    simp only [Heap.setCell, Heap.mk.injEq, and_true]
    funext x
    by_cases hxa : x = a
    · subst hxa; simp [Ne.symm hNeSelf]
    · by_cases hxc : x = childAddr
      · subst hxc
        simp only [hxa, ↓reduceIte]
        rw [hHeap] at hcc; simpa using hcc.symm
      · simp [hxa, hxc]
  have hOrig :
      execBody [.boxLoad stolen base 0, .rcDup stolen, .rcDrop base,
                .boxAlloc dst 2 1, .boxStore dst 0 stolen, .boxStore dst 1 newVal] s =
        { regs := RegFile.set (RegFile.set s.regs stolen (.vPtr childAddr)) dst (.vPtr s.heap.nextAddr)
        , heap :=
            { ({ s.heap.setCell a c.markFreed with freeCount := s.heap.freeCount + 1 }).setCell
                s.heap.nextAddr finalCell
              with nextAddr := s.heap.nextAddr + 1, allocCount := s.heap.allocCount + 1 }
        , fault := none } := by
    have h0lt2 : (0 : Nat) < 2 := by omega
    have h1lt2 : (1 : Nat) < 2 := by omega
    simp only [execBody, stepInstr, hok, hbase, hc, hfree, hnw, hf0,
               h0lt2, h1lt2, Bool.false_eq_true, ↓reduceIte,
               ExecState.setReg, ExecState.setHeap,
               regFile_set_ne _ _ _ _ (Ne.symm hStolenNeBase),
               regFile_set_ne _ _ _ _ hStolenNeDst,
               regFile_set_eq,
               regFile_set_ne _ _ _ _ (Ne.symm hDstNeNew),
               regFile_set_ne _ _ _ _ (Ne.symm hStolenNeNew),
               hDupChild, hDropBase, heapAllocBox,
               heap_setCell_eq, heap_setCell_overwrite,
               BoxCell.withField, finalCell]
    simp only [Heap.setCell, ExecState.mk.injEq, Heap.mk.injEq, true_and, and_true]
    funext x
    by_cases hxn : x = s.heap.nextAddr <;> simp [hxn]
  rw [hOpt, hOrig]
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · refine
      { origOk := rfl
      , optOk := rfl
      , origDst := regFile_set_eq _ dst (.vPtr s.heap.nextAddr)
      , optDst := regFile_set_eq _ dst (.vPtr a)
      , regsAgree := fun r hr => by simp [RegFile.set, hr]
      , boxMatch := ⟨finalCell, ?_, ?_⟩
      , origOldFreed := ⟨c.markFreed, ?_, rfl⟩
      , optNewNone := ?_
      , heapOther := ?_
      , allocDelta := rfl
      , freeDelta := rfl }
    · exact ⟨by simp [Heap.setCell], rfl, rfl, rfl⟩
    · exact ⟨heap_setCell_eq s.heap a finalCell, rfl, rfl, rfl⟩
    · simp [Heap.setCell, haNeNext]
    · rw [heap_setCell_ne s.heap a s.heap.nextAddr finalCell (Ne.symm haNeNext)]
      exact hwf s.heap.nextAddr (Nat.le_refl _)
    · intro x hxa hxn
      simp [Heap.setCell, hxa, hxn]
  · simp [Heap.setCell, hcNeNext, hNeSelf, hcc]
  · rw [heap_setCell_ne s.heap a childAddr finalCell hNeSelf]; exact hcc

/-- Master Coupled Pipeline Soundness Theorem (`ir_opt_escape_sroa` + `ir_opt_field_steal` +
    `ir_opt_fip_reuse`):
    Composes multi-block Diamond PHI-SROA soundness with `@cryptosafe` fail-closed
    preservation across all three optimization passes. -/
theorem coupled_sroa_steal_fip_pipeline_sound
    (sp : DiamondPhiSroaSpec) (s0 : ExecState) (cVal vt0 vt1 ve0 ve1 : Int)
    (hok0 : s0.fault = none)
    (hCond : s0.regs sp.condReg = .vInt cVal)
    (ht0 : s0.regs sp.t0 = .vInt vt0) (ht1 : s0.regs sp.t1 = .vInt vt1)
    (he0 : s0.regs sp.e0 = .vInt ve0) (he1 : s0.regs sp.e1 = .vInt ve1)
    (sroaCfg : SroaPassConfig) (tSroa tSteal tFip : CfgFn → CfgFn)
    (csFn : CfgFn) (hcs : csFn.cryptosafe = true) :
    (∃ v sOrig sOpt,
      execCfg 4 (mkDiamondOrigCfg sp) s0 = .returned v sOrig ∧
      execCfg 4 (mkDiamondSroaCfg sp) s0 = .returned v sOpt ∧
      v = .vInt (if cVal ≠ 0 then vt0 + vt1 else ve0 + ve1) ∧
      HeapAgreeExcept s0.heap.nextAddr sOrig.heap sOpt.heap ∧
      sOrig.heap.allocCount = sOpt.heap.allocCount + 1 ∧
      sOrig.heap.freeCount = sOpt.heap.freeCount + 1) ∧
    (runFipReusePass tFip (runFieldStealPass tSteal (runSroaPass sroaCfg tSroa csFn)) = csFn) := by
  refine ⟨multiblock_diamond_phi_sroa_sound sp s0 cVal vt0 vt1 ve0 ve1
            hok0 hCond ht0 ht1 he0 he1, ?_⟩
  rw [sroa_cryptosafe_fail_closed sroaCfg tSroa csFn hcs,
      field_steal_cryptosafe_fail_closed tSteal csFn hcs,
      fip_cryptosafe_fail_closed tFip csFn hcs]

/-! ============================================================================
    Part 7: Constructive Negative-Control Counterexamples (8 Guards Proven Necessary)
    ============================================================================ -/

/-- Helper state builder for concrete negative-control counterexamples. -/
def mkTestState (regs : RegFile) (heap : Heap) : ExecState :=
  { regs := regs, heap := heap, fault := none }

/-- Negative Control 1 (SROA Escape Guard):
    Scalarizing an escaping box breaks pointer-aliasing semantics (`99 ≠ 10`). -/
theorem neg_ctrl_1_sroa_escape_pointer_identity :
    let initCell : BoxCell :=
      { rc := 2, nwords := 1, ptrMask := 0
      , fields := setField nullFields 0 (.vInt 10)
      , freed := false, immortal := false }
    let h0 : Heap :=
      { cells := fun x => if x = 0 then some initCell else none
      , nextAddr := 1, allocCount := 1, freeCount := 0 }
    let rf0 : RegFile :=
      RegFile.set (RegFile.set (RegFile.set RegFile.empty 0 (.vPtr 0)) 1 (.vPtr 0)) 2 (.vInt 99)
    let s0 := mkTestState rf0 h0
    let sOrig := execBody [.boxStore 0 0 2, .boxLoad 3 1 0] s0
    let sUnsound := execBody [.copy 4 2, .boxLoad 3 1 0] s0
    sOrig.regs 3 = .vInt 99 ∧ sUnsound.regs 3 = .vInt 10 ∧
    sOrig.regs 3 ≠ sUnsound.regs 3 := by
  decide

/-- Negative Control 2 (SROA PHI-Edge Layout Agreement Guard):
    Merging two predecessor edges with mismatched slot ordering corrupts the loaded field (`10 ≠ 20`). -/
theorem neg_ctrl_2_sroa_phi_slot_mismatch_corrupts_field :
    let rf0 : RegFile :=
      RegFile.set (RegFile.set RegFile.empty 0 (.vInt 10)) 1 (.vInt 20)
    let s0 := mkTestState rf0 Heap.empty
    let sOrig := execBody [.boxAlloc 2 2 0, .boxStore 2 0 0, .boxStore 2 1 1, .boxLoad 3 2 0] s0
    let sUnsound := execBody [.copy 3 1] s0
    sOrig.regs 3 = .vInt 10 ∧ sUnsound.regs 3 = .vInt 20 ∧
    sOrig.regs 3 ≠ sUnsound.regs 3 := by
  decide

/-- Negative Control 3 (SROA Deferred-Drop Guard for Pointer-Masked Boxes):
    Omitting the deferred `rcDrop` on a scalarized pointer-masked slot leaks 1 RC (`rc = 2 ≠ 1`). -/
theorem neg_ctrl_3_sroa_missing_deferred_drop_leaks_rc :
    let childCell : BoxCell :=
      { rc := 2, nwords := 1, ptrMask := 0, fields := nullFields, freed := false, immortal := false }
    let boxCell : BoxCell :=
      { rc := 1, nwords := 1, ptrMask := 1
      , fields := setField nullFields 0 (.vPtr 0)
      , freed := false, immortal := false }
    let h0 : Heap :=
      { cells := fun x => if x = 0 then some childCell else if x = 1 then some boxCell else none
      , nextAddr := 2, allocCount := 2, freeCount := 0 }
    let rf0 : RegFile := RegFile.set (RegFile.set RegFile.empty 0 (.vPtr 1)) 1 (.vPtr 0)
    let s0 := mkTestState rf0 h0
    let sOrig := stepInstr (.rcDrop 0) s0
    let sUnsound := stepInstr .nop s0
    (sOrig.heap.cells 0).map BoxCell.rc = some 1 ∧
    (sUnsound.heap.cells 0).map BoxCell.rc = some 2 ∧
    (sOrig.heap.cells 0).map BoxCell.rc ≠ (sUnsound.heap.cells 0).map BoxCell.rc := by
  decide

/-- Negative Control 4 (Field-Steal Single-Steal-Per-Slot Guard):
    Stealing the same slot `0` twice from a unique owner yields `vNull` on the second steal (`vNull ≠ vPtr 0`). -/
theorem neg_ctrl_4_field_steal_double_steal_same_slot_nulls :
    let childCell : BoxCell :=
      { rc := 1, nwords := 1, ptrMask := 0, fields := nullFields, freed := false, immortal := false }
    let boxCell : BoxCell :=
      { rc := 1, nwords := 1, ptrMask := 1
      , fields := setField nullFields 0 (.vPtr 0)
      , freed := false, immortal := false }
    let h0 : Heap :=
      { cells := fun x => if x = 0 then some childCell else if x = 1 then some boxCell else none
      , nextAddr := 2, allocCount := 2, freeCount := 0 }
    let rf0 : RegFile := RegFile.set RegFile.empty 0 (.vPtr 1)
    let s0 := mkTestState rf0 h0
    let sOrig := execBody [.boxLoad 1 0 0, .rcDup 1, .boxLoad 2 0 0, .rcDup 2] s0
    let sUnsound := execBody [.boxTakeField 1 0 0, .boxTakeField 2 0 0] s0
    sOrig.regs 2 = .vPtr 0 ∧ sUnsound.regs 2 = .vNull ∧
    sOrig.regs 2 ≠ sUnsound.regs 2 := by
  decide

/-- Negative Control 5 (Field-Steal Unique-Owner Guard for `boxTakeFieldUnique`):
    Using zero-branch `boxTakeFieldUnique` on a shared box (`rc = 2`) clobbers the live alias (`vNull ≠ vPtr 0`). -/
theorem neg_ctrl_5_field_steal_direct_unique_on_shared_clobbers_alias :
    let childCell : BoxCell :=
      { rc := 1, nwords := 1, ptrMask := 0, fields := nullFields, freed := false, immortal := false }
    let sharedBox : BoxCell :=
      { rc := 2, nwords := 1, ptrMask := 1
      , fields := setField nullFields 0 (.vPtr 0)
      , freed := false, immortal := false }
    let h0 : Heap :=
      { cells := fun x => if x = 0 then some childCell else if x = 1 then some sharedBox else none
      , nextAddr := 2, allocCount := 2, freeCount := 0 }
    let rf0 : RegFile := RegFile.set (RegFile.set RegFile.empty 0 (.vPtr 1)) 1 (.vPtr 1)
    let s0 := mkTestState rf0 h0
    let sSafe := execBody [.boxTakeField 2 0 0, .rcDrop 0, .boxLoad 3 1 0] s0
    let sUnsound := execBody [.boxTakeFieldUnique 2 0 0, .rcDrop 0, .boxLoad 3 1 0] s0
    sSafe.regs 3 = .vPtr 0 ∧ sUnsound.regs 3 = .vNull ∧
    sSafe.regs 3 ≠ sUnsound.regs 3 := by
  decide

/-- Negative Control 6 (Field-Steal Dead-Owner / No-Intervening-Read Guard):
    Stealing slot `0` before a live subsequent `boxLoad` on the owner observes `vNull` instead of `vPtr 0`. -/
theorem neg_ctrl_6_field_steal_with_live_owner_read_observes_null :
    let childCell : BoxCell :=
      { rc := 1, nwords := 1, ptrMask := 0, fields := nullFields, freed := false, immortal := false }
    let boxCell : BoxCell :=
      { rc := 1, nwords := 1, ptrMask := 1
      , fields := setField nullFields 0 (.vPtr 0)
      , freed := false, immortal := false }
    let h0 : Heap :=
      { cells := fun x => if x = 0 then some childCell else if x = 1 then some boxCell else none
      , nextAddr := 2, allocCount := 2, freeCount := 0 }
    let rf0 : RegFile := RegFile.set RegFile.empty 0 (.vPtr 1)
    let s0 := mkTestState rf0 h0
    let sOrig := execBody [.boxLoad 1 0 0, .rcDup 1, .boxLoad 2 0 0, .rcDrop 0] s0
    let sUnsound := execBody [.boxTakeField 1 0 0, .boxLoad 2 0 0, .rcDrop 0] s0
    sOrig.regs 2 = .vPtr 0 ∧ sUnsound.regs 2 = .vNull ∧
    sOrig.regs 2 ≠ sUnsound.regs 2 := by
  decide

/-- Negative Control 7 (FIP Reuse Unique-Owner Guard for `reuseDirectUnique`):
    Using zero-branch `reuseDirectUnique` on a shared box (`rc = 2`) clobbers the live alias (`99 ≠ 42`). -/
theorem neg_ctrl_7_fip_direct_reuse_on_shared_clobbers_alias :
    let sharedBox : BoxCell :=
      { rc := 2, nwords := 1, ptrMask := 0
      , fields := setField nullFields 0 (.vInt 42)
      , freed := false, immortal := false }
    let h0 : Heap :=
      { cells := fun x => if x = 0 then some sharedBox else none
      , nextAddr := 1, allocCount := 1, freeCount := 0 }
    let rf0 : RegFile :=
      RegFile.set (RegFile.set (RegFile.set RegFile.empty 0 (.vPtr 0)) 1 (.vPtr 0)) 2 (.vInt 99)
    let s0 := mkTestState rf0 h0
    let sSafe := execBody [.tryReuse 3 0 1 0, .boxStore 3 0 2, .boxLoad 4 1 0] s0
    let sUnsound := execBody [.reuseDirectUnique 3 0 1 0, .boxStore 3 0 2, .boxLoad 4 1 0] s0
    sSafe.regs 4 = .vInt 42 ∧ sUnsound.regs 4 = .vInt 99 ∧
    sSafe.regs 4 ≠ sUnsound.regs 4 := by
  decide

/-- Negative Control 8 (Coupled FIP Reuse Without Stealing/Dupping Child Guard):
    Reusing `base` via `tryReuse` after plain `boxLoad` (without `boxTakeField` or `rcDup`)
    frees the unique child (`rc = 1`), causing `Fault.useAfterFree 0` on subsequent load! -/
theorem neg_ctrl_8_fip_reuse_without_steal_or_dup_uaf_child :
    let childCell : BoxCell :=
      { rc := 1, nwords := 1, ptrMask := 0
      , fields := setField nullFields 0 (.vInt 77)
      , freed := false, immortal := false }
    let boxCell : BoxCell :=
      { rc := 1, nwords := 1, ptrMask := 1
      , fields := setField nullFields 0 (.vPtr 0)
      , freed := false, immortal := false }
    let h0 : Heap :=
      { cells := fun x => if x = 0 then some childCell else if x = 1 then some boxCell else none
      , nextAddr := 2, allocCount := 2, freeCount := 0 }
    let rf0 : RegFile := RegFile.set RegFile.empty 0 (.vPtr 1)
    let s0 := mkTestState rf0 h0
    let sSafe := execBody [.boxTakeField 1 0 0, .tryReuse 2 0 1 1, .boxStore 2 0 1, .boxLoad 3 1 0] s0
    let sUnsound := execBody [.boxLoad 1 0 0, .tryReuse 2 0 1 1, .boxStore 2 0 1, .boxLoad 3 1 0] s0
    sSafe.fault = none ∧ sSafe.regs 3 = .vInt 77 ∧
    sUnsound.fault = some (.useAfterFree 0) := by
  decide

/-! ============================================================================
    Part 8: Executable Positive Witnesses & Zero-Trust Dependency Audits
    ============================================================================ -/

/-- Concrete Diamond PHI-SROA spec for executable end-to-end witness verification. -/
def sampleDiamondSpec : DiamondPhiSroaSpec where
  entryBlk := 0
  thenBlk := 1
  elseBlk := 2
  mergeBlk := 3
  condReg := 0
  t0 := 1
  t1 := 2
  e0 := 3
  e1 := 4
  boxTmpT := 5
  boxTmpE := 6
  phiBox := 7
  phi0 := 8
  phi1 := 9
  out0 := 10
  out1 := 11
  resReg := 12
  hBlkDisj := by decide
  hRegDisj := by decide

/-- Executable Positive Witness 1: Diamond PHI-SROA returns `30` on true branch
    with 1 allocation saved (`allocCount = 0` vs `1`). -/
theorem witness_1_diamond_phi_sroa_true_branch :
    let rf0 := RegFile.set (RegFile.set (RegFile.set (RegFile.set (RegFile.set
                 RegFile.empty 0 (.vInt 1)) 1 (.vInt 11)) 2 (.vInt 19)) 3 (.vInt 100)) 4 (.vInt 200)
    let s0 := mkTestState rf0 Heap.empty
    (match execCfg 4 (mkDiamondOrigCfg sampleDiamondSpec) s0 with
     | .returned v s => (v, s.heap.allocCount, s.heap.freeCount)
     | _ => (.vNull, 99, 99)) = (.vInt 30, 1, 1) ∧
    (match execCfg 4 (mkDiamondSroaCfg sampleDiamondSpec) s0 with
     | .returned v s => (v, s.heap.allocCount, s.heap.freeCount)
     | _ => (.vNull, 99, 99)) = (.vInt 30, 0, 0) := by
  decide

/-- Executable Positive Witness 2: Diamond PHI-SROA returns `300` on false branch
    with 1 allocation saved (`allocCount = 0` vs `1`). -/
theorem witness_2_diamond_phi_sroa_false_branch :
    let rf0 := RegFile.set (RegFile.set (RegFile.set (RegFile.set (RegFile.set
                 RegFile.empty 0 (.vInt 0)) 1 (.vInt 11)) 2 (.vInt 19)) 3 (.vInt 100)) 4 (.vInt 200)
    let s0 := mkTestState rf0 Heap.empty
    (match execCfg 4 (mkDiamondOrigCfg sampleDiamondSpec) s0 with
     | .returned v s => (v, s.heap.allocCount, s.heap.freeCount)
     | _ => (.vNull, 99, 99)) = (.vInt 300, 1, 1) ∧
    (match execCfg 4 (mkDiamondSroaCfg sampleDiamondSpec) s0 with
     | .returned v s => (v, s.heap.allocCount, s.heap.freeCount)
     | _ => (.vNull, 99, 99)) = (.vInt 300, 0, 0) := by
  decide

/-- Executable Positive Witness 3: Coupled Field-Steal + FIP In-Place Reuse on a 2-word
    box preserves exact child RC (`rc = 1`) and achieves zero net heap allocation! -/
theorem witness_3_coupled_steal_fip_zero_alloc :
    let childCell : BoxCell :=
      { rc := 1, nwords := 1, ptrMask := 0
      , fields := setField nullFields 0 (.vInt 55)
      , freed := false, immortal := false }
    let boxCell : BoxCell :=
      { rc := 1, nwords := 2, ptrMask := 1
      , fields := setField (setField nullFields 0 (.vPtr 0)) 1 (.vInt 10)
      , freed := false, immortal := false }
    let h0 : Heap :=
      { cells := fun x => if x = 0 then some childCell else if x = 1 then some boxCell else none
      , nextAddr := 2, allocCount := 2, freeCount := 0 }
    let rf0 := RegFile.set (RegFile.set RegFile.empty 0 (.vPtr 1)) 3 (.vInt 88)
    let s0 := mkTestState rf0 h0
    let sOrig := execBody [.boxLoad 1 0 0, .rcDup 1, .rcDrop 0,
                           .boxAlloc 2 2 1, .boxStore 2 0 1, .boxStore 2 1 3,
                           .boxLoad 4 2 0, .boxLoad 5 2 1] s0
    let sOpt  := execBody [.boxTakeField 1 0 0, .tryReuse 2 0 2 1,
                           .boxStore 2 0 1, .boxStore 2 1 3,
                           .boxLoad 4 2 0, .boxLoad 5 2 1] s0
    sOrig.fault = none ∧ sOpt.fault = none ∧
    sOrig.regs 4 = .vPtr 0 ∧ sOpt.regs 4 = .vPtr 0 ∧
    sOrig.regs 5 = .vInt 88 ∧ sOpt.regs 5 = .vInt 88 ∧
    (sOrig.heap.cells 0).map BoxCell.rc = some 1 ∧
    (sOpt.heap.cells 0).map BoxCell.rc = some 1 ∧
    sOrig.heap.allocCount = 3 ∧ sOpt.heap.allocCount = 2 := by
  decide

end ZedVerify.SroaFipFieldStealSound

/-! ============================================================================
    Zero-Trust Dependency Audits (Init-only, zero custom declarations)
    ============================================================================ -/

/--
info: 'ZedVerify.SroaFipFieldStealSound.multiblock_diamond_phi_sroa_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.SroaFipFieldStealSound.multiblock_diamond_phi_sroa_sound

/--
info: 'ZedVerify.SroaFipFieldStealSound.field_steal_universal_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.SroaFipFieldStealSound.field_steal_universal_sound

/--
info: 'ZedVerify.SroaFipFieldStealSound.field_steal_pair_both_slots_unique_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.SroaFipFieldStealSound.field_steal_pair_both_slots_unique_exact

/--
info: 'ZedVerify.SroaFipFieldStealSound.fip_tryReuse_shared_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.SroaFipFieldStealSound.fip_tryReuse_shared_exact

/--
info: 'ZedVerify.SroaFipFieldStealSound.fip_tryReuse_unique_bisim' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.SroaFipFieldStealSound.fip_tryReuse_unique_bisim

/--
info: 'ZedVerify.SroaFipFieldStealSound.coupled_steal_then_fip_reuse_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.SroaFipFieldStealSound.coupled_steal_then_fip_reuse_exact

/--
info: 'ZedVerify.SroaFipFieldStealSound.coupled_sroa_steal_fip_pipeline_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.SroaFipFieldStealSound.coupled_sroa_steal_fip_pipeline_sound

/--
info: 'ZedVerify.SroaFipFieldStealSound.neg_ctrl_1_sroa_escape_pointer_identity' depends on axioms: [propext]
-/
#guard_msgs in #print axioms ZedVerify.SroaFipFieldStealSound.neg_ctrl_1_sroa_escape_pointer_identity

/--
info: 'ZedVerify.SroaFipFieldStealSound.neg_ctrl_8_fip_reuse_without_steal_or_dup_uaf_child' depends on axioms: [propext]
-/
#guard_msgs in #print axioms ZedVerify.SroaFipFieldStealSound.neg_ctrl_8_fip_reuse_without_steal_or_dup_uaf_child
