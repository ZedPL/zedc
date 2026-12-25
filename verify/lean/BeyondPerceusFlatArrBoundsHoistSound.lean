/-
  Beyond-Perceus Wave 43 — Formal Zero-Trust Lean 4.36 Soundness Proofs
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BeyondPerceusFlatArrBoundsHoistSound.lean

  Formalizes loop-invariant flat-array pointer & length hoisting with static
  bounds-check elimination (`0 <= i < n` -> unchecked `[ptr + i*8]` load/store):
    - Flat-array heap header layout (`dataPtr`, `len`, `cap`, `refCount`) and
      8-byte aligned byte-addressed payload memory (`elemAddr ptr i = ptr + i * 8`).
    - Loop IR with induction-variable index expressions (`iv`, `iv + k`, `const`),
      loads, stores, scalar ALU operations, resizes, alias-sharing, and external calls.
    - Fail-closed static hoisting gate (`canHoist`):
        * Strictly positive stride (`step > 0`)
        * Header invariance (`isHeaderInvariant`: no resize, shareAlias, or external call)
        * Beyond-Perceus uniqueness or read-only access (`isUniqueOrReadOnly`: `rc = 1` or no stores)
        * Static induction-variable range bounds (`allTargetAccessesInBounds`)
    - Dual operational semantics:
        1. Checked Reference Machine (per-access header fetch, COW check, bounds check)
        2. Hoisted Unchecked Machine (single preheader hoist & guard, zero per-iteration
           header/bounds/COW overhead, direct `[ptr + i * 8]` raw memory ops)
    - Full step-by-step and N-iteration simulation proofs establishing:
        * Zero out-of-bounds accesses (`fault = none`)
        * Exact observable, memory, accumulator, and header equivalence
        * Exact O(1) vs O(N * k) header-load, bounds-check, and COW-check elimination
        * Generalization to stencils (`i + k`) and arbitrary positive strides (`step > 0`)
    - Eight negative-control / counterexample theorems proving every guard is mandatory.

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/BeyondPerceusFlatArrBoundsHoistSound.lean
-/

namespace ZedVerify.BeyondPerceusFlatArrBoundsHoistSound

/-! ## Section 1: Flat-Array Header Layout, Byte Addressing & Payload Disjointness -/

/-- Flat-array object identifier in the runtime header table. -/
abbrev ArrId := Nat

/-- Byte address in flat linear memory. -/
abbrev ByteAddr := Nat

/-- Byte-addressed word memory mapping 8-byte-aligned addresses to 64-bit signed values. -/
abbrev Memory := ByteAddr → Int

/-- Update memory at a single byte address. -/
def writeMem (m : Memory) (addr : ByteAddr) (v : Int) : Memory :=
  fun a => if a = addr then v else m a

/-- Runtime header for a Zed flat array (`[ptr, len, cap, rc]`). -/
structure FlatArrHeader where
  dataPtr  : ByteAddr
  len      : Nat
  cap      : Nat
  refCount : Nat
  deriving DecidableEq, Repr

/-- Well-formedness invariant for a flat-array header. -/
def FlatArrHeader.wf (h : FlatArrHeader) : Prop :=
  h.len ≤ h.cap ∧ h.dataPtr % 8 = 0 ∧ h.dataPtr ≥ 32

/-- Compute byte address of element `idx` in a flat array starting at `ptr` (`ptr + idx * 8`). -/
def elemAddr (ptr : ByteAddr) (idx : Nat) : ByteAddr :=
  ptr + idx * 8

/-- Two payload byte ranges `[p1, p1 + n1*8)` and `[p2, p2 + n2*8)` are disjoint. -/
def PayloadsDisjoint (p1 n1 p2 n2 : Nat) : Prop :=
  p1 + n1 * 8 ≤ p2 ∨ p2 + n2 * 8 ≤ p1

/-- Theorem 1 (`elemAddr_aligned`):
    If the array base pointer is 8-byte aligned, every indexed element address `[ptr + i*8]`
    is 8-byte aligned. -/
theorem elemAddr_aligned (ptr idx : Nat) (hAlign : ptr % 8 = 0) :
    elemAddr ptr idx % 8 = 0 := by
  dsimp only [elemAddr]
  rw [Nat.add_mod, Nat.mul_mod_left, hAlign]

/-- Theorem 2 (`elemAddr_injective`):
    Distinct element indices within the same flat array map to distinct byte addresses. -/
theorem elemAddr_injective (ptr i j : Nat) :
    elemAddr ptr i = elemAddr ptr j ↔ i = j := by
  dsimp only [elemAddr]
  constructor
  · intro h
    have h1 : i * 8 = j * 8 := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 8) h1
  · intro h; rw [h]

/-- Theorem 3 (`elemAddr_within_payload_bounds`):
    Every valid index `i < len` maps to an 8-byte word strictly inside `[ptr, ptr + len*8)`. -/
theorem elemAddr_within_payload_bounds (ptr len i : Nat) (hLt : i < len) :
    ptr ≤ elemAddr ptr i ∧ elemAddr ptr i + 8 ≤ ptr + len * 8 := by
  dsimp only [elemAddr]
  constructor
  · exact Nat.le_add_right ptr (i * 8)
  · have h1 : (i + 1) * 8 ≤ len * 8 := Nat.mul_le_mul_right 8 hLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left h1 ptr

/-- Theorem 4 (`disjoint_arrays_disjoint_elemAddr`):
    Valid element addresses from two disjoint flat-array payloads never alias. -/
theorem disjoint_arrays_disjoint_elemAddr
    (p1 n1 p2 n2 i j : Nat)
    (hDisj : PayloadsDisjoint p1 n1 p2 n2)
    (hi : i < n1) (hj : j < n2) :
    elemAddr p1 i ≠ elemAddr p2 j := by
  have ⟨hb1l, hb1r⟩ := elemAddr_within_payload_bounds p1 n1 i hi
  have ⟨hb2l, hb2r⟩ := elemAddr_within_payload_bounds p2 n2 j hj
  intro hEq
  rcases hDisj with h12 | h21
  · have hlt : elemAddr p1 i < elemAddr p2 j :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8)) hb1r)
        (Nat.le_trans h12 hb2l)
    exact Nat.ne_of_lt hlt hEq
  · have hlt : elemAddr p2 j < elemAddr p1 i :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8)) hb2r)
        (Nat.le_trans h21 hb1l)
    exact Nat.ne_of_gt hlt hEq

/-! ## Section 2: Loop IR, Index Expressions & Fail-Closed Hoisting Gate -/

/-- Index expression evaluated relative to the loop induction variable `i : Int`. -/
inductive IdxExpr where
  | iv
  | ivPlus (offset : Int)
  | constIdx (c : Int)
  deriving DecidableEq, Repr

/-- Evaluate an index expression at induction variable value `i`. -/
def evalIdx (i : Int) : IdxExpr → Int
  | .iv         => i
  | .ivPlus k   => i + k
  | .constIdx c => c

/-- Loop-body instructions over flat arrays and a scalar accumulator. -/
inductive BodyInstr where
  | load (arr : ArrId) (idx : IdxExpr)
  | store (arr : ArrId) (idx : IdxExpr) (delta : Int)
  | addConst (c : Int)
  | resize (arr : ArrId) (newLen : Nat)
  | shareAlias (arr : ArrId)
  | externalCall
  deriving DecidableEq, Repr

/-- Loop specification with induction bounds, stride, target array, and body. -/
structure LoopSpec where
  startIdx  : Int
  boundIdx  : Int
  step      : Int
  targetArr : ArrId
  body      : List BodyInstr
  deriving DecidableEq, Repr

/-- True iff an instruction does not invalidate the header (`dataPtr`, `len`, `refCount`)
    of `arr`. -/
def instrHeaderInvariant (arr : ArrId) : BodyInstr → Bool
  | .load _ _      => true
  | .store _ _ _   => true
  | .addConst _    => true
  | .resize a _    => a != arr
  | .shareAlias a  => a != arr
  | .externalCall  => false

/-- True iff the entire loop body preserves the header metadata of `arr` (no resize,
    no alias-sharing of `arr`, and no external call). -/
def isHeaderInvariant (arr : ArrId) : List BodyInstr → Bool
  | []      => true
  | i :: is => instrHeaderInvariant arr i && isHeaderInvariant arr is

/-- True iff a single instruction is a store to `arr`. -/
def isTargetStore (arr : ArrId) : BodyInstr → Bool
  | .store a _ _ => a == arr
  | _            => false

/-- True iff the loop body performs any store to `arr`. -/
def hasTargetStore (arr : ArrId) : List BodyInstr → Bool
  | []      => false
  | i :: is => isTargetStore arr i || hasTargetStore arr is

/-- Beyond-Perceus uniqueness / read-only gate:
    Either `arr` is uniquely owned (`refCount == 1`, guaranteeing no COW reallocation on store)
    or the loop body never stores to `arr`. -/
def isUniqueOrReadOnly (arr : ArrId) (rc : Nat) (body : List BodyInstr) : Bool :=
  (rc == 1) || !(hasTargetStore arr body)

/-- Single-instruction uniqueness/read-only predicate. -/
def instrUniqueOrReadOnly (arr : ArrId) (rc : Nat) (instr : BodyInstr) : Bool :=
  (rc == 1) || !(isTargetStore arr instr)

/-- Static bounds check for an index expression over `[startIdx, boundIdx)` against `arrLen`.
    For any `i` with `startIdx ≤ i < boundIdx`, guarantees `0 ≤ evalIdx i e < (arrLen : Int)`. -/
def idxStaticallyInBounds (startIdx boundIdx : Int) (arrLen : Nat) : IdxExpr → Bool
  | .iv         => decide (0 ≤ startIdx ∧ boundIdx ≤ (arrLen : Int))
  | .ivPlus k   => decide (0 ≤ startIdx + k ∧ boundIdx + k ≤ (arrLen : Int))
  | .constIdx c => decide (0 ≤ c ∧ c < (arrLen : Int))

/-- True iff a single instruction's access to `arr` (if any) is statically in bounds. -/
def instrTargetInBounds (arr : ArrId) (startIdx boundIdx : Int) (arrLen : Nat) : BodyInstr → Bool
  | .load a e    => if a == arr then idxStaticallyInBounds startIdx boundIdx arrLen e else true
  | .store a e _ => if a == arr then idxStaticallyInBounds startIdx boundIdx arrLen e else true
  | _            => true

/-- True iff every access to `arr` in `body` is statically in bounds. -/
def allTargetAccessesInBounds (arr : ArrId) (startIdx boundIdx : Int) (arrLen : Nat) :
    List BodyInstr → Bool
  | []      => true
  | i :: is =>
    instrTargetInBounds arr startIdx boundIdx arrLen i &&
    allTargetAccessesInBounds arr startIdx boundIdx arrLen is

/-- Fail-closed static hoisting & bounds-check elimination gate. -/
def canHoist (spec : LoopSpec) (hdr : FlatArrHeader) : Bool :=
  decide (spec.step > 0) &&
  isHeaderInvariant spec.targetArr spec.body &&
  isUniqueOrReadOnly spec.targetArr hdr.refCount spec.body &&
  allTargetAccessesInBounds spec.targetArr spec.startIdx spec.boundIdx hdr.len spec.body

/-- True iff a loop body contains only accesses to `arr` and pure scalar ALU instructions. -/
def isTargetOnlyInstr (arr : ArrId) : BodyInstr → Bool
  | .load a _    => a == arr
  | .store a _ _ => a == arr
  | .addConst _  => true
  | _            => false

/-- True iff every instruction in `body` is a target-array access or pure scalar ALU op. -/
def isTargetOnlyBody (arr : ArrId) : List BodyInstr → Bool
  | []      => true
  | i :: is => isTargetOnlyInstr arr i && isTargetOnlyBody arr is

/-- Count of memory accesses (`load` or `store`) to `arr` in `body`. -/
def countTargetAccesses (arr : ArrId) : List BodyInstr → Nat
  | []      => 0
  | i :: is =>
    let here := match i with
      | .load a _    => if a == arr then 1 else 0
      | .store a _ _ => if a == arr then 1 else 0
      | _            => 0
    here + countTargetAccesses arr is

/-- Count of `store` instructions to `arr` in `body`. -/
def countTargetStores (arr : ArrId) : List BodyInstr → Nat
  | []      => 0
  | i :: is =>
    let here := if isTargetStore arr i then 1 else 0
    here + countTargetStores arr is

/-! ## Section 3: Dual Operational Semantics (Checked Reference vs. Hoisted Unchecked) -/

/-- Runtime fault tags. -/
inductive Fault where
  | oobAccess
  | missingHeader
  | externalAbort
  deriving DecidableEq, Repr

/-- Per-execution cost accounting for header fetches, bounds checks, COW checks, and raw memory ops. -/
structure CostMetrics where
  headerLoads  : Nat := 0
  boundsChecks : Nat := 0
  cowChecks    : Nat := 0
  rawMemOps    : Nat := 0
  deriving DecidableEq, Repr

/-- Observable event recorded on each executed load/store. -/
inductive ObsEvent where
  | evLoad (addr : ByteAddr) (val : Int)
  | evStore (addr : ByteAddr) (val : Int)
  deriving DecidableEq, Repr

/-- Runtime machine state shared by both Checked and Hoisted semantics. -/
structure MachineState where
  headers    : ArrId → Option FlatArrHeader
  mem        : Memory
  acc        : Int
  nextFree   : ByteAddr
  fault      : Option Fault
  cost       : CostMetrics
  trace      : List ObsEvent

/-- Update header table at a single `ArrId`. -/
def updateHeader (hs : ArrId → Option FlatArrHeader) (a : ArrId) (h : FlatArrHeader) :
    ArrId → Option FlatArrHeader :=
  fun k => if k = a then some h else hs k

/-- Copy `n` words from `srcPtr` to `dstPtr` in byte-addressed memory (used for COW / resize). -/
def copyWords (m : Memory) (srcPtr dstPtr : ByteAddr) : Nat → Memory
  | 0     => m
  | k + 1 =>
    let m' := copyWords m srcPtr dstPtr k
    writeMem m' (elemAddr dstPtr k) (m (elemAddr srcPtr k))

/-- Hoisted loop-invariant register pair `(ptr, len)` held in machine registers. -/
structure HoistedReg where
  arr : ArrId
  ptr : ByteAddr
  len : Nat
  deriving DecidableEq, Repr

/-- Checked reference semantics for a single body instruction at induction variable `i`. -/
def stepCheckedInstr (i : Int) (st : MachineState) (instr : BodyInstr) : MachineState :=
  match st.fault with
  | some _ => st
  | none =>
    match instr with
    | .addConst c =>
      { st with acc := st.acc + c }
    | .load a idxExpr =>
      let c1 := { st.cost with headerLoads := st.cost.headerLoads + 1 }
      match st.headers a with
      | none =>
        { st with fault := some .missingHeader, cost := c1 }
      | some h =>
        let c2 := { c1 with boundsChecks := c1.boundsChecks + 1 }
        let idx := evalIdx i idxExpr
        if 0 ≤ idx ∧ idx < (h.len : Int) then
          let addr := elemAddr h.dataPtr idx.toNat
          let v := st.mem addr
          let c3 := { c2 with rawMemOps := c2.rawMemOps + 1 }
          { st with
            acc := v
            cost := c3
            trace := st.trace ++ [.evLoad addr v] }
        else
          { st with fault := some .oobAccess, cost := c2 }
    | .store a idxExpr delta =>
      let c1 := { st.cost with headerLoads := st.cost.headerLoads + 1 }
      match st.headers a with
      | none =>
        { st with fault := some .missingHeader, cost := c1 }
      | some h =>
        let c2 := { c1 with cowChecks := c1.cowChecks + 1 }
        let c3 := { c2 with boundsChecks := c2.boundsChecks + 1 }
        let idx := evalIdx i idxExpr
        if h.refCount = 1 then
          if 0 ≤ idx ∧ idx < (h.len : Int) then
            let addr := elemAddr h.dataPtr idx.toNat
            let v := st.acc + delta
            let c4 := { c3 with rawMemOps := c3.rawMemOps + 1 }
            { st with
              mem := writeMem st.mem addr v
              cost := c4
              trace := st.trace ++ [.evStore addr v] }
          else
            { st with fault := some .oobAccess, cost := c3 }
        else
          -- Beyond-Perceus COW: shared array (rc != 1) reallocates to a fresh unique buffer
          let freshPtr := st.nextFree
          let memCopied := copyWords st.mem h.dataPtr freshPtr h.len
          let hFresh : FlatArrHeader := ⟨freshPtr, h.len, h.cap, 1⟩
          let headersEff := updateHeader st.headers a hFresh
          let nextEff := freshPtr + h.cap * 8 + 64
          if 0 ≤ idx ∧ idx < (h.len : Int) then
            let addr := elemAddr freshPtr idx.toNat
            let v := st.acc + delta
            let c4 := { c3 with rawMemOps := c3.rawMemOps + 1 }
            { st with
              headers := headersEff
              mem := writeMem memCopied addr v
              nextFree := nextEff
              cost := c4
              trace := st.trace ++ [.evStore addr v] }
          else
            { st with
              headers := headersEff
              mem := memCopied
              nextFree := nextEff
              fault := some .oobAccess
              cost := c3 }
    | .resize a newLen =>
      match st.headers a with
      | none => { st with fault := some .missingHeader }
      | some h =>
        let freshPtr := st.nextFree
        let copyCount := if newLen < h.len then newLen else h.len
        let memCopied := copyWords st.mem h.dataPtr freshPtr copyCount
        let newCap := if newLen > h.cap then newLen else h.cap
        let hNew : FlatArrHeader := ⟨freshPtr, newLen, newCap, h.refCount⟩
        { st with
          headers := updateHeader st.headers a hNew
          mem := memCopied
          nextFree := freshPtr + newCap * 8 + 64 }
    | .shareAlias a =>
      match st.headers a with
      | none => { st with fault := some .missingHeader }
      | some h =>
        let hShared : FlatArrHeader := { h with refCount := h.refCount + 1 }
        { st with headers := updateHeader st.headers a hShared }
    | .externalCall =>
      { st with fault := some .externalAbort }

/-- Execute a list of loop-body instructions under checked semantics. -/
def execCheckedBody (i : Int) (st : MachineState) : List BodyInstr → MachineState
  | []      => st
  | x :: xs => execCheckedBody i (stepCheckedInstr i st x) xs

/-- Execute `fuel` iterations of the checked loop starting at induction variable `i`. -/
def execCheckedLoop (spec : LoopSpec) : Nat → Int → MachineState → MachineState
  | 0, _, st => st
  | k + 1, i, st =>
    if i < spec.boundIdx then
      let st1 := execCheckedBody i st spec.body
      execCheckedLoop spec k (i + spec.step) st1
    else
      st

/-- Hoisted unchecked semantics for a single body instruction using hoisted register `reg`.
    For `reg.arr`: ZERO header loads, ZERO bounds checks, ZERO COW checks — direct `[ptr + i*8]`.
    For any other array `a ≠ reg.arr`: delegates to checked execution. -/
def stepHoistedInstr (reg : HoistedReg) (i : Int) (st : MachineState) (instr : BodyInstr) :
    MachineState :=
  match st.fault with
  | some _ => st
  | none =>
    match instr with
    | .load a idxExpr =>
      if a == reg.arr then
        let idx := evalIdx i idxExpr
        let addr := elemAddr reg.ptr idx.toNat
        let v := st.mem addr
        let c1 := { st.cost with rawMemOps := st.cost.rawMemOps + 1 }
        { st with
          acc := v
          cost := c1
          trace := st.trace ++ [.evLoad addr v] }
      else
        stepCheckedInstr i st instr
    | .store a idxExpr delta =>
      if a == reg.arr then
        let idx := evalIdx i idxExpr
        let addr := elemAddr reg.ptr idx.toNat
        let v := st.acc + delta
        let c1 := { st.cost with rawMemOps := st.cost.rawMemOps + 1 }
        { st with
          mem := writeMem st.mem addr v
          cost := c1
          trace := st.trace ++ [.evStore addr v] }
      else
        stepCheckedInstr i st instr
    | _ =>
      stepCheckedInstr i st instr

/-- Execute a list of loop-body instructions under hoisted semantics. -/
def execHoistedBody (reg : HoistedReg) (i : Int) (st : MachineState) :
    List BodyInstr → MachineState
  | []      => st
  | x :: xs => execHoistedBody reg i (stepHoistedInstr reg i st x) xs

/-- Execute `fuel` iterations of the hoisted loop body (after preheader hoisting). -/
def execHoistedLoopBody (reg : HoistedReg) (spec : LoopSpec) :
    Nat → Int → MachineState → MachineState
  | 0, _, st => st
  | k + 1, i, st =>
    if i < spec.boundIdx then
      let st1 := execHoistedBody reg i st spec.body
      execHoistedLoopBody reg spec k (i + spec.step) st1
    else
      st

/-- Full hoisted loop execution including O(1) preheader header load and guard check. -/
def execHoistedLoop (spec : LoopSpec) (fuel : Nat) (st : MachineState) : MachineState :=
  match st.fault with
  | some _ => st
  | none =>
    let cPre := { st.cost with
      headerLoads  := st.cost.headerLoads + 1
      boundsChecks := st.cost.boundsChecks + 1
      cowChecks    := st.cost.cowChecks + (if hasTargetStore spec.targetArr spec.body then 1 else 0) }
    match st.headers spec.targetArr with
    | none => { st with fault := some .missingHeader, cost := cPre }
    | some h =>
      let reg : HoistedReg := ⟨spec.targetArr, h.dataPtr, h.len⟩
      execHoistedLoopBody reg spec fuel spec.startIdx { st with cost := cPre }

/-! ## Section 4: Static Range Soundness & Bounds-Check Elimination -/

/-- Theorem 5 (`idxStaticallyInBounds_implies_runtime_in_bounds`):
    If `startIdx ≤ i < boundIdx` and `idxStaticallyInBounds` holds for `e`,
    then at runtime `0 ≤ evalIdx i e < (arrLen : Int)`. -/
theorem idxStaticallyInBounds_implies_runtime_in_bounds
    (startIdx boundIdx i : Int) (arrLen : Nat) (e : IdxExpr)
    (hLo : startIdx ≤ i) (hHi : i < boundIdx)
    (hStatic : idxStaticallyInBounds startIdx boundIdx arrLen e = true) :
    0 ≤ evalIdx i e ∧ evalIdx i e < (arrLen : Int) := by
  cases e with
  | iv =>
    simp only [idxStaticallyInBounds, decide_eq_true_eq] at hStatic
    simp only [evalIdx]
    omega
  | ivPlus k =>
    simp only [idxStaticallyInBounds, decide_eq_true_eq] at hStatic
    simp only [evalIdx]
    omega
  | constIdx c =>
    simp only [idxStaticallyInBounds, decide_eq_true_eq] at hStatic
    simp only [evalIdx]
    omega

/-- Theorem 6 (`idx_nonneg_toNat_exact`):
    For any in-bounds signed index `0 ≤ x < arrLen`, `x.toNat` is strictly less than `arrLen`
    and round-trips to `x` without truncation or sign wraparound. -/
theorem idx_nonneg_toNat_exact (x : Int) (arrLen : Nat)
    (hIn : 0 ≤ x ∧ x < (arrLen : Int)) :
    x.toNat < arrLen ∧ (x.toNat : Int) = x := by
  omega

/-- Theorem 7 (`hoist_zero_oob_single_instr`):
    Under static bounds eligibility and `startIdx ≤ i < boundIdx`, a checked `load` or `store`
    on `targetArr` (whose header is present) never produces an `.oobAccess` fault. -/
theorem hoist_zero_oob_single_instr
    (st : MachineState) (arr : ArrId) (h : FlatArrHeader)
    (startIdx boundIdx i : Int) (instr : BodyInstr)
    (hNoFault : st.fault = none)
    (hHdr : st.headers arr = some h)
    (hLo : startIdx ≤ i) (hHi : i < boundIdx)
    (hBnd : instrTargetInBounds arr startIdx boundIdx h.len instr = true)
    (hTarget : isTargetOnlyInstr arr instr = true) :
    (stepCheckedInstr i st instr).fault = none := by
  cases instr with
  | load a e =>
    simp only [isTargetOnlyInstr, beq_iff_eq] at hTarget
    subst hTarget
    simp only [instrTargetInBounds, beq_self_eq_true, ↓reduceIte] at hBnd
    have hRun := idxStaticallyInBounds_implies_runtime_in_bounds startIdx boundIdx i h.len e hLo hHi hBnd
    simp [stepCheckedInstr, hNoFault, hHdr, hRun]
  | store a e d =>
    simp only [isTargetOnlyInstr, beq_iff_eq] at hTarget
    subst hTarget
    simp only [instrTargetInBounds, beq_self_eq_true, ↓reduceIte] at hBnd
    have hRun := idxStaticallyInBounds_implies_runtime_in_bounds startIdx boundIdx i h.len e hLo hHi hBnd
    by_cases hRc : h.refCount = 1
    · simp [stepCheckedInstr, hNoFault, hHdr, hRc, hRun]
    · simp [stepCheckedInstr, hNoFault, hHdr, hRc, hRun]
  | addConst c =>
    simp [stepCheckedInstr, hNoFault]
  | resize _ _ => simp [isTargetOnlyInstr] at hTarget
  | shareAlias _ => simp [isTargetOnlyInstr] at hTarget
  | externalCall => simp [isTargetOnlyInstr] at hTarget

/-! ## Section 5: Header Preservation & Step/Body/Loop Bisimulation -/

/-- Observable & semantic equivalence between two machine states (ignoring `cost`,
    which the hoisted machine strictly improves). -/
structure StateEquiv (s1 s2 : MachineState) : Prop where
  headers_eq  : s1.headers = s2.headers
  mem_eq      : s1.mem = s2.mem
  acc_eq      : s1.acc = s2.acc
  nextFree_eq : s1.nextFree = s2.nextFree
  fault_eq    : s1.fault = s2.fault
  trace_eq    : s1.trace = s2.trace

/-- Theorem 8 (`stateEquiv_refl`):
    `StateEquiv` is reflexive. -/
theorem stateEquiv_refl (s : MachineState) : StateEquiv s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Helper: `isUniqueOrReadOnly` decomposes cleanly across `x :: xs`. -/
private theorem isUniqueOrReadOnly_cons (arr : ArrId) (rc : Nat) (x : BodyInstr) (xs : List BodyInstr)
    (hU : isUniqueOrReadOnly arr rc (x :: xs) = true) :
    instrUniqueOrReadOnly arr rc x = true ∧ isUniqueOrReadOnly arr rc xs = true := by
  simp only [isUniqueOrReadOnly, instrUniqueOrReadOnly, hasTargetStore] at hU ⊢
  cases hRc : (rc == 1) <;> cases hX : isTargetStore arr x <;> cases hXs : hasTargetStore arr xs <;>
    simp_all

/-- Helper: `stepCheckedInstr` preserves `StateEquiv` when both sides execute checked semantics. -/
theorem stepCheckedInstr_congr (i : Int) (s1 s2 : MachineState) (instr : BodyInstr)
    (hEq : StateEquiv s1 s2) :
    StateEquiv (stepCheckedInstr i s1 instr) (stepCheckedInstr i s2 instr) := by
  rcases hEq with ⟨hH, hM, hA, hN, hF, hT⟩
  cases s1 with | mk hs1 m1 a1 nf1 f1 c1 t1 =>
  cases s2 with | mk hs2 m2 a2 nf2 f2 c2 t2 =>
  simp only at hH hM hA hN hF hT
  subst hH; subst hM; subst hA; subst hN; subst hF; subst hT
  cases f1 with
  | some f => simp only [stepCheckedInstr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | none =>
    cases instr with
    | addConst c => simp only [stepCheckedInstr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | load a e =>
      simp only [stepCheckedInstr]
      cases hs1 a with
      | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | some h =>
        by_cases hIn : 0 ≤ evalIdx i e ∧ evalIdx i e < (h.len : Int)
        · simp only [hIn, and_self, ↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · simp only [hIn, ↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | store a e d =>
      simp only [stepCheckedInstr]
      cases hs1 a with
      | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | some h =>
        by_cases hRc : h.refCount = 1
        · by_cases hIn : 0 ≤ evalIdx i e ∧ evalIdx i e < (h.len : Int)
          · simp only [hRc, ↓reduceIte, hIn, and_self]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          · simp only [hRc, ↓reduceIte, hIn]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · by_cases hIn : 0 ≤ evalIdx i e ∧ evalIdx i e < (h.len : Int)
          · simp only [hRc, ↓reduceIte, hIn, and_self]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          · simp only [hRc, ↓reduceIte, hIn]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | resize a nl =>
      simp only [stepCheckedInstr]
      cases hs1 a with
      | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | some h => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | shareAlias a =>
      simp only [stepCheckedInstr]
      cases hs1 a with
      | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | some h => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | externalCall =>
      simp only [stepCheckedInstr]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 9 (`stepCheckedInstr_preserves_target_header`):
    A single header-invariant instruction that satisfies `instrUniqueOrReadOnly` preserves
    `st.headers arr = some h` verbatim. -/
theorem stepCheckedInstr_preserves_target_header
    (i : Int) (st : MachineState) (arr : ArrId) (h : FlatArrHeader) (instr : BodyInstr)
    (hHdr : st.headers arr = some h)
    (hInv : instrHeaderInvariant arr instr = true)
    (hUniq : instrUniqueOrReadOnly arr h.refCount instr = true) :
    (stepCheckedInstr i st instr).headers arr = some h := by
  cases hF : st.fault with
  | some f => simp [stepCheckedInstr, hF, hHdr]
  | none =>
    cases instr with
    | addConst _ => simp [stepCheckedInstr, hF, hHdr]
    | load a e =>
      simp only [stepCheckedInstr, hF]
      cases hA : st.headers a with
      | none => exact hHdr
      | some ha =>
        by_cases hIn : 0 ≤ evalIdx i e ∧ evalIdx i e < (ha.len : Int)
        · simp [hIn, hHdr]
        · simp [hIn, hHdr]
    | store a e d =>
      simp only [stepCheckedInstr, hF]
      cases hA : st.headers a with
      | none => exact hHdr
      | some ha =>
        by_cases hSame : a = arr
        · subst hSame
          rw [hHdr] at hA
          injection hA with hEq
          subst hEq
          have hRc : h.refCount = 1 := by
            simp [instrUniqueOrReadOnly, isTargetStore] at hUniq
            exact hUniq
          by_cases hIn : 0 ≤ evalIdx i e ∧ evalIdx i e < (h.len : Int)
          · simp [hRc, hIn, hHdr]
          · simp [hRc, hIn, hHdr]
        · by_cases hRc : ha.refCount = 1
          · by_cases hIn : 0 ≤ evalIdx i e ∧ evalIdx i e < (ha.len : Int)
            · simp [hRc, hIn, hHdr]
            · simp [hRc, hIn, hHdr]
          · by_cases hIn : 0 ≤ evalIdx i e ∧ evalIdx i e < (ha.len : Int)
            · simp [hRc, hIn, updateHeader, Ne.symm hSame, hHdr]
            · simp [hRc, hIn, updateHeader, Ne.symm hSame, hHdr]
    | resize a nl =>
      simp only [instrHeaderInvariant, bne_iff_ne] at hInv
      simp only [stepCheckedInstr, hF]
      cases hA : st.headers a with
      | none => exact hHdr
      | some ha => simp [updateHeader, Ne.symm hInv, hHdr]
    | shareAlias a =>
      simp only [instrHeaderInvariant, bne_iff_ne] at hInv
      simp only [stepCheckedInstr, hF]
      cases hA : st.headers a with
      | none => exact hHdr
      | some ha => simp [updateHeader, Ne.symm hInv, hHdr]
    | externalCall =>
      simp [instrHeaderInvariant] at hInv

/-- Theorem 10 (`hoist_header_preserved_body`):
    Executing an entire header-invariant, unique-or-read-only loop body preserves
    `st.headers arr = some h` verbatim across all instructions. -/
theorem hoist_header_preserved_body
    (i : Int) (st : MachineState) (arr : ArrId) (h : FlatArrHeader) (body : List BodyInstr)
    (hHdr : st.headers arr = some h)
    (hInv : isHeaderInvariant arr body = true)
    (hUniq : isUniqueOrReadOnly arr h.refCount body = true) :
    (execCheckedBody i st body).headers arr = some h := by
  induction body generalizing st with
  | nil => exact hHdr
  | cons x xs ih =>
    simp only [isHeaderInvariant, Bool.and_eq_true] at hInv
    have ⟨hUniqX, hUniqXs⟩ := isUniqueOrReadOnly_cons arr h.refCount x xs hUniq
    have hHdr' := stepCheckedInstr_preserves_target_header i st arr h x hHdr hInv.1 hUniqX
    exact ih (stepCheckedInstr i st x) hHdr' hInv.2 hUniqXs

/-- Theorem 11 (`hoist_header_preserved_loop`):
    By induction on iteration count `fuel`, `execCheckedLoop` preserves `headers targetArr = some h`
    across arbitrary `N` iterations whenever `canHoist spec h = true`. -/
theorem hoist_header_preserved_loop
    (spec : LoopSpec) (h : FlatArrHeader) (fuel : Nat) (i : Int) (st : MachineState)
    (hHdr : st.headers spec.targetArr = some h)
    (hCan : canHoist spec h = true) :
    (execCheckedLoop spec fuel i st).headers spec.targetArr = some h := by
  unfold canHoist at hCan
  simp only [Bool.and_eq_true] at hCan
  rcases hCan with ⟨⟨⟨_, hInv⟩, hUniq⟩, _⟩
  induction fuel generalizing i st with
  | zero => exact hHdr
  | succ k ih =>
    unfold execCheckedLoop
    by_cases hLt : i < spec.boundIdx
    · simp only [hLt, ↓reduceIte]
      have hHdr1 := hoist_header_preserved_body i st spec.targetArr h spec.body hHdr hInv hUniq
      exact ih (i + spec.step) (execCheckedBody i st spec.body) hHdr1
    · simp only [hLt, ↓reduceIte]
      exact hHdr

/-- Theorem 12 (`step_checked_eq_hoisted_load`):
    For a `load` on `targetArr` with hoisted register `reg = ⟨arr, h.dataPtr, h.len⟩` and
    statically in-bounds index, one checked step and one hoisted unchecked step preserve `StateEquiv`. -/
theorem step_checked_eq_hoisted_load
    (s1 s2 : MachineState) (arr : ArrId) (h : FlatArrHeader)
    (startIdx boundIdx i : Int) (e : IdxExpr)
    (hEq : StateEquiv s1 s2)
    (hHdr : s1.headers arr = some h)
    (hLo : startIdx ≤ i) (hHi : i < boundIdx)
    (hStatic : idxStaticallyInBounds startIdx boundIdx h.len e = true) :
    StateEquiv
      (stepCheckedInstr i s1 (.load arr e))
      (stepHoistedInstr ⟨arr, h.dataPtr, h.len⟩ i s2 (.load arr e)) := by
  have hRun := idxStaticallyInBounds_implies_runtime_in_bounds startIdx boundIdx i h.len e hLo hHi hStatic
  rcases hEq with ⟨hH, hM, hA, hN, hF, hT⟩
  cases hF1 : s1.fault with
  | some f =>
    have hF2 : s2.fault = some f := hF.symm.trans hF1
    simp only [stepCheckedInstr, stepHoistedInstr, hF1, hF2]
    exact ⟨hH, hM, hA, hN, hF, hT⟩
  | none =>
    have hF2 : s2.fault = none := hF.symm.trans hF1
    simp only [stepCheckedInstr, stepHoistedInstr, hF1, hF2, hHdr, hRun, and_self, ↓reduceIte,
      beq_self_eq_true]
    exact ⟨hH, hM, congrFun hM _, hN, rfl, by rw [hT, hM]⟩

/-- Theorem 13 (`step_checked_eq_hoisted_store`):
    For a `store` on uniquely-owned `targetArr` (`h.refCount = 1`) with hoisted register
    `reg = ⟨arr, h.dataPtr, h.len⟩` and statically in-bounds index, one checked step and one
    hoisted unchecked step preserve `StateEquiv`. -/
theorem step_checked_eq_hoisted_store
    (s1 s2 : MachineState) (arr : ArrId) (h : FlatArrHeader)
    (startIdx boundIdx i delta : Int) (e : IdxExpr)
    (hEq : StateEquiv s1 s2)
    (hHdr : s1.headers arr = some h)
    (hRc : h.refCount = 1)
    (hLo : startIdx ≤ i) (hHi : i < boundIdx)
    (hStatic : idxStaticallyInBounds startIdx boundIdx h.len e = true) :
    StateEquiv
      (stepCheckedInstr i s1 (.store arr e delta))
      (stepHoistedInstr ⟨arr, h.dataPtr, h.len⟩ i s2 (.store arr e delta)) := by
  have hRun := idxStaticallyInBounds_implies_runtime_in_bounds startIdx boundIdx i h.len e hLo hHi hStatic
  rcases hEq with ⟨hH, hM, hA, hN, hF, hT⟩
  cases hF1 : s1.fault with
  | some f =>
    have hF2 : s2.fault = some f := hF.symm.trans hF1
    simp only [stepCheckedInstr, stepHoistedInstr, hF1, hF2]
    exact ⟨hH, hM, hA, hN, hF, hT⟩
  | none =>
    have hF2 : s2.fault = none := hF.symm.trans hF1
    simp only [stepCheckedInstr, stepHoistedInstr, hF1, hF2, hHdr, hRc, ↓reduceIte, hRun, and_self,
      beq_self_eq_true]
    refine ⟨hH, ?_, hA, hN, rfl, ?_⟩
    · rw [hM, hA]
    · rw [hT, hA]

/-- Theorem 14 (`step_checked_eq_hoisted_instr`):
    General single-instruction simulation theorem covering target loads, target stores,
    non-target array accesses, and scalar ALU ops. -/
theorem step_checked_eq_hoisted_instr
    (s1 s2 : MachineState) (arr : ArrId) (h : FlatArrHeader)
    (startIdx boundIdx i : Int) (instr : BodyInstr)
    (hEq : StateEquiv s1 s2)
    (hHdr : s1.headers arr = some h)
    (hLo : startIdx ≤ i) (hHi : i < boundIdx)
    (hBnd : instrTargetInBounds arr startIdx boundIdx h.len instr = true)
    (hUniq : instrUniqueOrReadOnly arr h.refCount instr = true) :
    StateEquiv
      (stepCheckedInstr i s1 instr)
      (stepHoistedInstr ⟨arr, h.dataPtr, h.len⟩ i s2 instr) := by
  cases instr with
  | load a e =>
    by_cases hSame : a = arr
    · subst hSame
      simp only [instrTargetInBounds, beq_self_eq_true, ↓reduceIte] at hBnd
      exact step_checked_eq_hoisted_load s1 s2 a h startIdx boundIdx i e hEq hHdr hLo hHi hBnd
    · unfold stepHoistedInstr
      have hNeB : (a == arr) = false := beq_false_of_ne hSame
      cases hF2 : s2.fault with
      | some f =>
        have hF1 : s1.fault = some f := hEq.fault_eq.trans hF2
        simp only [stepCheckedInstr, hF1]
        exact hEq
      | none =>
        simp only [hNeB, Bool.false_eq_true, ↓reduceIte]
        exact stepCheckedInstr_congr i s1 s2 (.load a e) hEq
  | store a e d =>
    by_cases hSame : a = arr
    · subst hSame
      simp only [instrTargetInBounds, beq_self_eq_true, ↓reduceIte] at hBnd
      have hRc : h.refCount = 1 := by
        simp [instrUniqueOrReadOnly, isTargetStore] at hUniq
        exact hUniq
      exact step_checked_eq_hoisted_store s1 s2 a h startIdx boundIdx i d e hEq hHdr hRc hLo hHi hBnd
    · unfold stepHoistedInstr
      have hNeB : (a == arr) = false := beq_false_of_ne hSame
      cases hF2 : s2.fault with
      | some f =>
        have hF1 : s1.fault = some f := hEq.fault_eq.trans hF2
        simp only [stepCheckedInstr, hF1]
        exact hEq
      | none =>
        simp only [hNeB, Bool.false_eq_true, ↓reduceIte]
        exact stepCheckedInstr_congr i s1 s2 (.store a e d) hEq
  | addConst c =>
    unfold stepHoistedInstr
    cases hF2 : s2.fault with
    | some f =>
      have hF1 : s1.fault = some f := hEq.fault_eq.trans hF2
      simp only [stepCheckedInstr, hF1]; exact hEq
    | none =>
      exact stepCheckedInstr_congr i s1 s2 (.addConst c) hEq
  | resize a nl =>
    unfold stepHoistedInstr
    cases hF2 : s2.fault with
    | some f =>
      have hF1 : s1.fault = some f := hEq.fault_eq.trans hF2
      simp only [stepCheckedInstr, hF1]; exact hEq
    | none =>
      exact stepCheckedInstr_congr i s1 s2 (.resize a nl) hEq
  | shareAlias a =>
    unfold stepHoistedInstr
    cases hF2 : s2.fault with
    | some f =>
      have hF1 : s1.fault = some f := hEq.fault_eq.trans hF2
      simp only [stepCheckedInstr, hF1]; exact hEq
    | none =>
      exact stepCheckedInstr_congr i s1 s2 (.shareAlias a) hEq
  | externalCall =>
    unfold stepHoistedInstr
    cases hF2 : s2.fault with
    | some f =>
      have hF1 : s1.fault = some f := hEq.fault_eq.trans hF2
      simp only [stepCheckedInstr, hF1]; exact hEq
    | none =>
      exact stepCheckedInstr_congr i s1 s2 .externalCall hEq

/-- Theorem 15 (`execBody_checked_eq_hoisted`):
    Full single-iteration body simulation: executing `body` under checked semantics and under
    hoisted unchecked semantics preserves `StateEquiv` and `headers arr = some h`. -/
theorem execBody_checked_eq_hoisted
    (s1 s2 : MachineState) (arr : ArrId) (h : FlatArrHeader)
    (startIdx boundIdx i : Int) (body : List BodyInstr)
    (hEq : StateEquiv s1 s2)
    (hHdr : s1.headers arr = some h)
    (hLo : startIdx ≤ i) (hHi : i < boundIdx)
    (hInv : isHeaderInvariant arr body = true)
    (hUniq : isUniqueOrReadOnly arr h.refCount body = true)
    (hBnd : allTargetAccessesInBounds arr startIdx boundIdx h.len body = true) :
    StateEquiv
      (execCheckedBody i s1 body)
      (execHoistedBody ⟨arr, h.dataPtr, h.len⟩ i s2 body) := by
  induction body generalizing s1 s2 with
  | nil => exact hEq
  | cons x xs ih =>
    simp only [isHeaderInvariant, Bool.and_eq_true] at hInv
    simp only [allTargetAccessesInBounds, Bool.and_eq_true] at hBnd
    have ⟨hUniqX, hUniqXs⟩ := isUniqueOrReadOnly_cons arr h.refCount x xs hUniq
    have hEq' := step_checked_eq_hoisted_instr s1 s2 arr h startIdx boundIdx i x
      hEq hHdr hLo hHi hBnd.1 hUniqX
    have hHdr' := stepCheckedInstr_preserves_target_header i s1 arr h x hHdr hInv.1 hUniqX
    exact ih (stepCheckedInstr i s1 x) (stepHoistedInstr ⟨arr, h.dataPtr, h.len⟩ i s2 x)
      hEq' hHdr' hInv.2 hUniqXs hBnd.2

/-- Helper for multi-iteration loop body simulation with `startIdx ≤ i`. -/
theorem execLoopBody_checked_eq_hoisted
    (spec : LoopSpec) (h : FlatArrHeader) (fuel : Nat) (i : Int)
    (s1 s2 : MachineState)
    (hEq : StateEquiv s1 s2)
    (hHdr : s1.headers spec.targetArr = some h)
    (hLo : spec.startIdx ≤ i)
    (hCan : canHoist spec h = true) :
    StateEquiv
      (execCheckedLoop spec fuel i s1)
      (execHoistedLoopBody ⟨spec.targetArr, h.dataPtr, h.len⟩ spec fuel i s2) := by
  unfold canHoist at hCan
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCan
  rcases hCan with ⟨⟨⟨hStep, hInv⟩, hUniq⟩, hBnd⟩
  induction fuel generalizing i s1 s2 with
  | zero => exact hEq
  | succ k ih =>
    unfold execCheckedLoop execHoistedLoopBody
    by_cases hLt : i < spec.boundIdx
    · simp only [hLt, ↓reduceIte]
      have hEq1 := execBody_checked_eq_hoisted s1 s2 spec.targetArr h spec.startIdx spec.boundIdx i
        spec.body hEq hHdr hLo hLt hInv hUniq hBnd
      have hHdr1 := hoist_header_preserved_body i s1 spec.targetArr h spec.body hHdr hInv hUniq
      have hLo' : spec.startIdx ≤ i + spec.step := by omega
      exact ih (i + spec.step) (execCheckedBody i s1 spec.body)
        (execHoistedBody ⟨spec.targetArr, h.dataPtr, h.len⟩ i s2 spec.body)
        hEq1 hHdr1 hLo'
    · simp only [hLt, ↓reduceIte]
      exact hEq

/-- Theorem 16 (`execLoop_checked_eq_hoisted`):
    Main end-to-end soundness theorem: whenever `canHoist spec h = true` and `st.headers spec.targetArr = some h`,
    the hoisted unchecked loop (`execHoistedLoop`) is semantically identical (`StateEquiv`: exact same
    headers, memory, accumulator, fault status, and observable trace) to the checked reference loop
    (`execCheckedLoop`) for any iteration budget `fuel : Nat`. -/
theorem execLoop_checked_eq_hoisted
    (spec : LoopSpec) (h : FlatArrHeader) (fuel : Nat) (st : MachineState)
    (hNoFault : st.fault = none)
    (hHdr : st.headers spec.targetArr = some h)
    (hCan : canHoist spec h = true) :
    StateEquiv
      (execCheckedLoop spec fuel spec.startIdx st)
      (execHoistedLoop spec fuel st) := by
  simp only [execHoistedLoop, hNoFault, hHdr]
  have hInitEq : StateEquiv st
      { headers := st.headers, mem := st.mem, acc := st.acc, nextFree := st.nextFree,
        fault := st.fault,
        cost := { st.cost with
          headerLoads := st.cost.headerLoads + 1
          boundsChecks := st.cost.boundsChecks + 1
          cowChecks := st.cost.cowChecks + (if hasTargetStore spec.targetArr spec.body then 1 else 0) },
        trace := st.trace } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hNoFault] at hInitEq
  exact execLoopBody_checked_eq_hoisted spec h fuel spec.startIdx st _ hInitEq hHdr (Int.le_refl _) hCan

/-- Theorem 17 (`hoisted_loop_exact_final_memory`):
    Direct corollary: for every byte address `addr`, the hoisted loop produces the exact same
    final memory word, accumulator, and observable load/store trace as the checked loop. -/
theorem hoisted_loop_exact_final_memory
    (spec : LoopSpec) (h : FlatArrHeader) (fuel : Nat) (st : MachineState)
    (hNoFault : st.fault = none)
    (hHdr : st.headers spec.targetArr = some h)
    (hCan : canHoist spec h = true) :
    let sC := execCheckedLoop spec fuel spec.startIdx st
    let sH := execHoistedLoop spec fuel st
    (∀ addr, sC.mem addr = sH.mem addr) ∧ sC.acc = sH.acc ∧ sC.trace = sH.trace ∧ sC.fault = sH.fault := by
  have hEq := execLoop_checked_eq_hoisted spec h fuel st hNoFault hHdr hCan
  exact ⟨fun addr => congrFun hEq.mem_eq addr, hEq.acc_eq, hEq.trace_eq, hEq.fault_eq⟩

/-- Helper: target-only body never faults under checked semantics when `canHoist` holds. -/
theorem execCheckedBody_targetOnly_no_fault
    (i : Int) (st : MachineState) (arr : ArrId) (h : FlatArrHeader)
    (startIdx boundIdx : Int) (body : List BodyInstr)
    (hNoFault : st.fault = none)
    (hHdr : st.headers arr = some h)
    (hLo : startIdx ≤ i) (hHi : i < boundIdx)
    (hInv : isHeaderInvariant arr body = true)
    (hUniq : isUniqueOrReadOnly arr h.refCount body = true)
    (hBnd : allTargetAccessesInBounds arr startIdx boundIdx h.len body = true)
    (hOnly : isTargetOnlyBody arr body = true) :
    (execCheckedBody i st body).fault = none := by
  induction body generalizing st with
  | nil => exact hNoFault
  | cons x xs ih =>
    simp only [isHeaderInvariant, Bool.and_eq_true] at hInv
    simp only [allTargetAccessesInBounds, Bool.and_eq_true] at hBnd
    simp only [isTargetOnlyBody, Bool.and_eq_true] at hOnly
    have ⟨hUniqX, hUniqXs⟩ := isUniqueOrReadOnly_cons arr h.refCount x xs hUniq
    have hNF' := hoist_zero_oob_single_instr st arr h startIdx boundIdx i x
      hNoFault hHdr hLo hHi hBnd.1 hOnly.1
    have hHdr' := stepCheckedInstr_preserves_target_header i st arr h x hHdr hInv.1 hUniqX
    exact ih (stepCheckedInstr i st x) hNF' hHdr' hInv.2 hUniqXs hBnd.2 hOnly.2

/-- Theorem 18 (`hoisted_loop_never_faults_oob`):
    For any target-only loop satisfying `canHoist`, BOTH the checked reference loop AND the
    hoisted unchecked loop execute across arbitrary `fuel` iterations with zero faults (`fault = none`). -/
theorem hoisted_loop_never_faults_oob
    (spec : LoopSpec) (h : FlatArrHeader) (fuel : Nat) (st : MachineState)
    (hNoFault : st.fault = none)
    (hHdr : st.headers spec.targetArr = some h)
    (hCan : canHoist spec h = true)
    (hOnly : isTargetOnlyBody spec.targetArr spec.body = true) :
    (execCheckedLoop spec fuel spec.startIdx st).fault = none ∧
    (execHoistedLoop spec fuel st).fault = none := by
  have hEq := execLoop_checked_eq_hoisted spec h fuel st hNoFault hHdr hCan
  have hCheckedNone : (execCheckedLoop spec fuel spec.startIdx st).fault = none := by
    unfold canHoist at hCan
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCan
    rcases hCan with ⟨⟨⟨hStep, hInv⟩, hUniq⟩, hBnd⟩
    have hGen : ∀ (f : Nat) (i : Int) (s : MachineState),
        s.fault = none →
        s.headers spec.targetArr = some h →
        spec.startIdx ≤ i →
        (execCheckedLoop spec f i s).fault = none := by
      intro f
      induction f with
      | zero => intro i s hNF _ _; exact hNF
      | succ k ih =>
        intro i s hNF hH hLo
        unfold execCheckedLoop
        by_cases hLt : i < spec.boundIdx
        · simp only [hLt, ↓reduceIte]
          have hNF1 := execCheckedBody_targetOnly_no_fault i s spec.targetArr h
            spec.startIdx spec.boundIdx spec.body hNF hH hLo hLt hInv hUniq hBnd hOnly
          have hH1 := hoist_header_preserved_body i s spec.targetArr h spec.body hH hInv hUniq
          have hLo1 : spec.startIdx ≤ i + spec.step := by omega
          exact ih (i + spec.step) (execCheckedBody i s spec.body) hNF1 hH1 hLo1
        · simp only [hLt, ↓reduceIte]; exact hNF
    exact hGen fuel spec.startIdx st hNoFault hHdr (Int.le_refl _)
  exact ⟨hCheckedNone, hEq.fault_eq.symm.trans hCheckedNone⟩

/-! ## Section 6: Exact Overhead Elimination (`O(1)` vs `O(N * k)`) -/

/-- Theorem 19 (`hoisted_body_zero_per_iter_overhead`):
    For a target-only loop body, executing one hoisted iteration adds ZERO header loads,
    ZERO bounds checks, and ZERO COW checks, while executing exactly `countTargetAccesses`
    raw memory operations. -/
theorem hoisted_body_zero_per_iter_overhead
    (reg : HoistedReg) (i : Int) (st : MachineState) (body : List BodyInstr)
    (hNoFault : st.fault = none)
    (hOnly : isTargetOnlyBody reg.arr body = true) :
    let st' := execHoistedBody reg i st body
    st'.fault = none ∧
    st'.cost.headerLoads = st.cost.headerLoads ∧
    st'.cost.boundsChecks = st.cost.boundsChecks ∧
    st'.cost.cowChecks = st.cost.cowChecks ∧
    st'.cost.rawMemOps = st.cost.rawMemOps + countTargetAccesses reg.arr body := by
  induction body generalizing st with
  | nil =>
    simp [execHoistedBody, countTargetAccesses, hNoFault]
  | cons x xs ih =>
    simp only [isTargetOnlyBody, Bool.and_eq_true] at hOnly
    cases x with
    | load a e =>
      simp only [isTargetOnlyInstr, beq_iff_eq] at hOnly
      rcases hOnly with ⟨hEqA, hOnlyXs⟩
      subst hEqA
      simp only [execHoistedBody, stepHoistedInstr, hNoFault, beq_self_eq_true, ↓reduceIte,
        countTargetAccesses]
      have hRec := ih { st with
        acc := st.mem (elemAddr reg.ptr (evalIdx i e).toNat)
        cost := { st.cost with rawMemOps := st.cost.rawMemOps + 1 }
        trace := st.trace ++ [.evLoad (elemAddr reg.ptr (evalIdx i e).toNat) (st.mem (elemAddr reg.ptr (evalIdx i e).toNat))] }
        hNoFault hOnlyXs
      simp only [hNoFault] at hRec
      exact ⟨hRec.1, hRec.2.1, hRec.2.2.1, hRec.2.2.2.1, by omega⟩
    | store a e d =>
      simp only [isTargetOnlyInstr, beq_iff_eq] at hOnly
      rcases hOnly with ⟨hEqA, hOnlyXs⟩
      subst hEqA
      simp only [execHoistedBody, stepHoistedInstr, hNoFault, beq_self_eq_true, ↓reduceIte,
        countTargetAccesses]
      have hRec := ih { st with
        mem := writeMem st.mem (elemAddr reg.ptr (evalIdx i e).toNat) (st.acc + d)
        cost := { st.cost with rawMemOps := st.cost.rawMemOps + 1 }
        trace := st.trace ++ [.evStore (elemAddr reg.ptr (evalIdx i e).toNat) (st.acc + d)] }
        hNoFault hOnlyXs
      simp only [hNoFault] at hRec
      exact ⟨hRec.1, hRec.2.1, hRec.2.2.1, hRec.2.2.2.1, by omega⟩
    | addConst c =>
      simp only [execHoistedBody, stepHoistedInstr, stepCheckedInstr, hNoFault, countTargetAccesses]
      have hRec := ih { st with acc := st.acc + c } hNoFault hOnly.2
      simp only [hNoFault] at hRec
      exact ⟨hRec.1, hRec.2.1, hRec.2.2.1, hRec.2.2.2.1, by omega⟩
    | resize _ _ => simp [isTargetOnlyInstr] at hOnly
    | shareAlias _ => simp [isTargetOnlyInstr] at hOnly
    | externalCall => simp [isTargetOnlyInstr] at hOnly

/-- Helper: exact per-iteration cost of a checked target-only body when in-bounds. -/
theorem checked_body_linear_per_iter_overhead
    (i : Int) (st : MachineState) (arr : ArrId) (h : FlatArrHeader)
    (startIdx boundIdx : Int) (body : List BodyInstr)
    (hNoFault : st.fault = none)
    (hHdr : st.headers arr = some h)
    (hLo : startIdx ≤ i) (hHi : i < boundIdx)
    (hInv : isHeaderInvariant arr body = true)
    (hUniq : isUniqueOrReadOnly arr h.refCount body = true)
    (hBnd : allTargetAccessesInBounds arr startIdx boundIdx h.len body = true)
    (hOnly : isTargetOnlyBody arr body = true) :
    let st' := execCheckedBody i st body
    st'.fault = none ∧
    st'.headers arr = some h ∧
    st'.cost.headerLoads = st.cost.headerLoads + countTargetAccesses arr body ∧
    st'.cost.boundsChecks = st.cost.boundsChecks + countTargetAccesses arr body ∧
    st'.cost.cowChecks = st.cost.cowChecks + countTargetStores arr body ∧
    st'.cost.rawMemOps = st.cost.rawMemOps + countTargetAccesses arr body := by
  induction body generalizing st with
  | nil =>
    simp [execCheckedBody, countTargetAccesses, countTargetStores, hNoFault, hHdr]
  | cons x xs ih =>
    simp only [isHeaderInvariant, Bool.and_eq_true] at hInv
    simp only [allTargetAccessesInBounds, Bool.and_eq_true] at hBnd
    simp only [isTargetOnlyBody, Bool.and_eq_true] at hOnly
    have ⟨hUniqX, hUniqXs⟩ := isUniqueOrReadOnly_cons arr h.refCount x xs hUniq
    cases x with
    | load a e =>
      simp only [isTargetOnlyInstr, beq_iff_eq] at hOnly
      rcases hOnly with ⟨hEqA, hOnlyXs⟩
      subst hEqA
      simp only [instrTargetInBounds, beq_self_eq_true, ↓reduceIte] at hBnd
      have hRun := idxStaticallyInBounds_implies_runtime_in_bounds startIdx boundIdx i h.len e hLo hHi hBnd.1
      simp only [execCheckedBody, stepCheckedInstr, hNoFault, hHdr, hRun, and_self, ↓reduceIte,
        countTargetAccesses, countTargetStores, isTargetStore, beq_self_eq_true, Bool.false_eq_true]
      have hRec := ih { st with
        acc := st.mem (elemAddr h.dataPtr (evalIdx i e).toNat)
        cost := { st.cost with
          headerLoads := st.cost.headerLoads + 1
          boundsChecks := st.cost.boundsChecks + 1
          rawMemOps := st.cost.rawMemOps + 1 }
        trace := st.trace ++ [.evLoad (elemAddr h.dataPtr (evalIdx i e).toNat) (st.mem (elemAddr h.dataPtr (evalIdx i e).toNat))] }
        hNoFault hHdr hInv.2 hUniqXs hBnd.2 hOnlyXs
      simp only [hNoFault] at hRec
      exact ⟨hRec.1, hRec.2.1, by omega, by omega, by omega, by omega⟩
    | store a e d =>
      simp only [isTargetOnlyInstr, beq_iff_eq] at hOnly
      rcases hOnly with ⟨hEqA, hOnlyXs⟩
      subst hEqA
      simp only [instrTargetInBounds, beq_self_eq_true, ↓reduceIte] at hBnd
      have hRun := idxStaticallyInBounds_implies_runtime_in_bounds startIdx boundIdx i h.len e hLo hHi hBnd.1
      have hRc : h.refCount = 1 := by
        simp [instrUniqueOrReadOnly, isTargetStore] at hUniqX
        exact hUniqX
      simp only [execCheckedBody, stepCheckedInstr, hNoFault, hHdr, hRc, ↓reduceIte, hRun, and_self,
        countTargetAccesses, countTargetStores, isTargetStore, beq_self_eq_true]
      have hRec := ih { st with
        mem := writeMem st.mem (elemAddr h.dataPtr (evalIdx i e).toNat) (st.acc + d)
        cost := { st.cost with
          headerLoads := st.cost.headerLoads + 1
          cowChecks := st.cost.cowChecks + 1
          boundsChecks := st.cost.boundsChecks + 1
          rawMemOps := st.cost.rawMemOps + 1 }
        trace := st.trace ++ [.evStore (elemAddr h.dataPtr (evalIdx i e).toNat) (st.acc + d)] }
        hNoFault hHdr hInv.2 hUniqXs hBnd.2 hOnlyXs
      simp only [hNoFault] at hRec
      exact ⟨hRec.1, hRec.2.1, by omega, by omega, by omega, by omega⟩
    | addConst c =>
      simp only [execCheckedBody, stepCheckedInstr, hNoFault, countTargetAccesses, countTargetStores,
        isTargetStore, Bool.false_eq_true, ↓reduceIte]
      have hRec := ih { st with acc := st.acc + c } hNoFault hHdr hInv.2 hUniqXs hBnd.2 hOnly.2
      simp only [hNoFault] at hRec
      exact ⟨hRec.1, hRec.2.1, by omega, by omega, by omega, by omega⟩
    | resize _ _ => simp [isTargetOnlyInstr] at hOnly
    | shareAlias _ => simp [isTargetOnlyInstr] at hOnly
    | externalCall => simp [isTargetOnlyInstr] at hOnly

/-- Theorem 20 (`hoisted_loop_O1_header_and_bounds_cost`):
    Across arbitrary `fuel` iterations of a target-only loop, the hoisted loop incurs
    EXACTLY `1` header load and `1` bounds check total (O(1) preheader cost), regardless of `fuel`. -/
theorem hoisted_loop_O1_header_and_bounds_cost
    (spec : LoopSpec) (h : FlatArrHeader) (fuel : Nat) (st : MachineState)
    (hNoFault : st.fault = none)
    (hHdr : st.headers spec.targetArr = some h)
    (hOnly : isTargetOnlyBody spec.targetArr spec.body = true) :
    let sH := execHoistedLoop spec fuel st
    sH.cost.headerLoads = st.cost.headerLoads + 1 ∧
    sH.cost.boundsChecks = st.cost.boundsChecks + 1 := by
  simp only [execHoistedLoop, hNoFault, hHdr]
  have hLoop : ∀ (f : Nat) (i : Int) (s : MachineState),
      s.fault = none →
      (execHoistedLoopBody ⟨spec.targetArr, h.dataPtr, h.len⟩ spec f i s).cost.headerLoads = s.cost.headerLoads ∧
      (execHoistedLoopBody ⟨spec.targetArr, h.dataPtr, h.len⟩ spec f i s).cost.boundsChecks = s.cost.boundsChecks := by
    intro f
    induction f with
    | zero => intro i s _; exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro i s hNF
      unfold execHoistedLoopBody
      by_cases hLt : i < spec.boundIdx
      · simp only [hLt, ↓reduceIte]
        have hB := hoisted_body_zero_per_iter_overhead ⟨spec.targetArr, h.dataPtr, h.len⟩ i s spec.body hNF hOnly
        have hRec := ih (i + spec.step) (execHoistedBody ⟨spec.targetArr, h.dataPtr, h.len⟩ i s spec.body) hB.1
        exact ⟨hRec.1.trans hB.2.1, hRec.2.trans hB.2.2.1⟩
      · simp [hLt]
  exact hLoop fuel spec.startIdx _ rfl

/-- Theorem 21 (`checked_vs_hoisted_exact_N_iters_cost_gap`):
    For a unit-stride loop running `N` iterations (`startIdx = 0`, `boundIdx = N`, `step = 1`)
    with `k = countTargetAccesses` accesses per iteration:
      - Checked loop performs `N * k` header loads and `N * k` bounds checks.
      - Hoisted loop performs `1` header load and `1` bounds check.
      - Both perform the exact same `N * k` raw memory operations. -/
theorem checked_vs_hoisted_exact_N_iters_cost_gap
    (spec : LoopSpec) (h : FlatArrHeader) (N : Nat) (st : MachineState)
    (hStart : spec.startIdx = 0)
    (hBound : spec.boundIdx = (N : Int))
    (hStep : spec.step = 1)
    (hNoFault : st.fault = none)
    (hHdr : st.headers spec.targetArr = some h)
    (hCan : canHoist spec h = true)
    (hOnly : isTargetOnlyBody spec.targetArr spec.body = true) :
    let k := countTargetAccesses spec.targetArr spec.body
    let sC := execCheckedLoop spec N spec.startIdx st
    let sH := execHoistedLoop spec N st
    sC.cost.headerLoads = st.cost.headerLoads + N * k ∧
    sC.cost.boundsChecks = st.cost.boundsChecks + N * k ∧
    sH.cost.headerLoads = st.cost.headerLoads + 1 ∧
    sH.cost.boundsChecks = st.cost.boundsChecks + 1 ∧
    sC.cost.rawMemOps = sH.cost.rawMemOps := by
  have hO1 := hoisted_loop_O1_header_and_bounds_cost spec h N st hNoFault hHdr hOnly
  unfold canHoist at hCan
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCan
  rcases hCan with ⟨⟨⟨_, hInv⟩, hUniq⟩, hBnd⟩
  have hCheckedGen : ∀ (m : Nat) (s : MachineState),
      m ≤ N →
      s.fault = none →
      s.headers spec.targetArr = some h →
      let s' := execCheckedLoop spec m ((N - m : Nat) : Int) s
      s'.cost.headerLoads = s.cost.headerLoads + m * countTargetAccesses spec.targetArr spec.body ∧
      s'.cost.boundsChecks = s.cost.boundsChecks + m * countTargetAccesses spec.targetArr spec.body ∧
      s'.cost.rawMemOps = s.cost.rawMemOps + m * countTargetAccesses spec.targetArr spec.body := by
    intro m
    induction m with
    | zero =>
      intro s _ _ _
      simp [execCheckedLoop]
    | succ r ih =>
      intro s hLe hNF hH
      unfold execCheckedLoop
      have hLt : ((N - (r + 1) : Nat) : Int) < spec.boundIdx := by omega
      simp only [hLt, ↓reduceIte]
      have hLo : spec.startIdx ≤ ((N - (r + 1) : Nat) : Int) := by omega
      have hBody := checked_body_linear_per_iter_overhead ((N - (r + 1) : Nat) : Int) s
        spec.targetArr h spec.startIdx spec.boundIdx spec.body hNF hH hLo hLt hInv hUniq hBnd hOnly
      have hNextIdx : ((N - (r + 1) : Nat) : Int) + spec.step = ((N - r : Nat) : Int) := by omega
      rw [hNextIdx]
      have hRec := ih (execCheckedBody ((N - (r + 1) : Nat) : Int) s spec.body) (by omega) hBody.1 hBody.2.1
      refine ⟨?_, ?_, ?_⟩
      · rw [hRec.1, hBody.2.2.1, Nat.succ_mul]; omega
      · rw [hRec.2.1, hBody.2.2.2.1, Nat.succ_mul]; omega
      · rw [hRec.2.2, hBody.2.2.2.2.2, Nat.succ_mul]; omega
  have hHoistedRawGen : ∀ (m : Nat) (s : MachineState),
      m ≤ N →
      s.fault = none →
      (execHoistedLoopBody ⟨spec.targetArr, h.dataPtr, h.len⟩ spec m ((N - m : Nat) : Int) s).cost.rawMemOps =
        s.cost.rawMemOps + m * countTargetAccesses spec.targetArr spec.body := by
    intro m
    induction m with
    | zero => intro s _ _; simp [execHoistedLoopBody]
    | succ r ih =>
      intro s hLe hNF
      unfold execHoistedLoopBody
      have hLt : ((N - (r + 1) : Nat) : Int) < spec.boundIdx := by omega
      simp only [hLt, ↓reduceIte]
      have hB := hoisted_body_zero_per_iter_overhead ⟨spec.targetArr, h.dataPtr, h.len⟩
        ((N - (r + 1) : Nat) : Int) s spec.body hNF hOnly
      have hNextIdx : ((N - (r + 1) : Nat) : Int) + spec.step = ((N - r : Nat) : Int) := by omega
      rw [hNextIdx]
      simp only at hB
      have hRec := ih _ (by omega) hB.1
      rw [hRec, hB.2.2.2.2, Nat.succ_mul]; omega
  have hC := hCheckedGen N st (Nat.le_refl N) hNoFault hHdr
  have hN0 : ((N - N : Nat) : Int) = spec.startIdx := by omega
  rw [hN0] at hC
  have hHRaw : (execHoistedLoop spec N st).cost.rawMemOps =
      st.cost.rawMemOps + N * countTargetAccesses spec.targetArr spec.body := by
    simp only [execHoistedLoop, hNoFault, hHdr]
    have hRaw0 := hHoistedRawGen N
      { headers := st.headers, mem := st.mem, acc := st.acc, nextFree := st.nextFree,
        fault := none,
        cost := { st.cost with
          headerLoads := st.cost.headerLoads + 1
          boundsChecks := st.cost.boundsChecks + 1
          cowChecks := st.cost.cowChecks + (if hasTargetStore spec.targetArr spec.body then 1 else 0) },
        trace := st.trace }
      (Nat.le_refl N) rfl
    rw [hN0] at hRaw0
    exact hRaw0
  refine ⟨hC.1, hC.2.1, hO1.1, hO1.2, hC.2.2.trans hHRaw.symm⟩

/-! ## Section 7: Stencil & Arbitrary Positive Stride Generalization Theorems -/

/-- Theorem 22 (`stencil_ivPlus_hoist_sound`):
    A 2-point stencil loop accessing `a[i]` and `a[i + 1]` over `0 ≤ i < n - 1` (for `n ≥ 2`)
    with unique ownership (`rc = 1`) passes `canHoist`, never faults, and executes identically
    under hoisted unchecked semantics. -/
theorem stencil_ivPlus_hoist_sound
    (arr : ArrId) (h : FlatArrHeader) (st : MachineState) (fuel : Nat)
    (hLen : h.len ≥ 2) (hRc : h.refCount = 1)
    (hNoFault : st.fault = none) (hHdr : st.headers arr = some h) :
    let spec : LoopSpec :=
      { startIdx  := 0
        boundIdx  := ((h.len - 1 : Nat) : Int)
        step      := 1
        targetArr := arr
        body      := [.load arr .iv, .load arr (.ivPlus 1), .store arr .iv 1] }
    canHoist spec h = true ∧
    StateEquiv (execCheckedLoop spec fuel 0 st) (execHoistedLoop spec fuel st) ∧
    (execHoistedLoop spec fuel st).fault = none := by
  intro spec
  have hCan : canHoist spec h = true := by
    simp [spec, canHoist, isHeaderInvariant, instrHeaderInvariant,
      isUniqueOrReadOnly, hRc, allTargetAccessesInBounds, instrTargetInBounds,
      idxStaticallyInBounds]
    omega
  have hOnly : isTargetOnlyBody spec.targetArr spec.body = true := by
    simp [spec, isTargetOnlyBody, isTargetOnlyInstr]
  have hEq := execLoop_checked_eq_hoisted spec h fuel st hNoFault hHdr hCan
  have hNF := hoisted_loop_never_faults_oob spec h fuel st hNoFault hHdr hCan hOnly
  exact ⟨hCan, hEq, hNF.2⟩

/-- Theorem 23 (`strided_loop_hoist_sound`):
    For any positive stride `s ≥ 1` (including non-unit strides `s = 2, 4, 8`) with `0 ≤ lo`
    and `hi ≤ h.len`, hoisting a read-only loop (even when `refCount > 1`!) passes `canHoist`
    and preserves exact equivalence with zero faults. -/
theorem strided_loop_hoist_sound
    (arr : ArrId) (h : FlatArrHeader) (st : MachineState)
    (lo hi s : Int) (fuel : Nat)
    (hLo : 0 ≤ lo) (hHi : hi ≤ (h.len : Int)) (hStep : s > 0)
    (hNoFault : st.fault = none) (hHdr : st.headers arr = some h) :
    let spec : LoopSpec :=
      { startIdx  := lo
        boundIdx  := hi
        step      := s
        targetArr := arr
        body      := [.load arr .iv, .addConst 1] }
    canHoist spec h = true ∧
    StateEquiv (execCheckedLoop spec fuel lo st) (execHoistedLoop spec fuel st) ∧
    (execHoistedLoop spec fuel st).fault = none := by
  intro spec
  have hCan : canHoist spec h = true := by
    simp [spec, canHoist, isHeaderInvariant, instrHeaderInvariant,
      isUniqueOrReadOnly, hasTargetStore, isTargetStore, allTargetAccessesInBounds,
      instrTargetInBounds, idxStaticallyInBounds, hStep, hLo, hHi]
  have hOnly : isTargetOnlyBody spec.targetArr spec.body = true := by
    simp [spec, isTargetOnlyBody, isTargetOnlyInstr]
  have hEq := execLoop_checked_eq_hoisted spec h fuel st hNoFault hHdr hCan
  have hNF := hoisted_loop_never_faults_oob spec h fuel st hNoFault hHdr hCan hOnly
  exact ⟨hCan, hEq, hNF.2⟩

/-! ## Section 8: Negative-Control / Counterexample & Impossibility Theorems -/

/-- Base concrete memory helper for negative-control counterexamples. -/
def testMem : Memory :=
  writeMem (writeMem (writeMem (fun _ => 0) 64 111) 72 222) 80 777

/-- Base concrete state with two adjacent flat arrays:
    - Array 0: `dataPtr = 64`, `len = 2`, `cap = 2`, `rc = 1` (bytes `[64, 80)`, values `[111, 222]`)
    - Array 1: `dataPtr = 80`, `len = 2`, `cap = 2`, `rc = 1` (bytes `[80, 96)`, values `[777, 0]`) -/
def twoArrState (rc0 : Nat := 1) : MachineState :=
  { headers := fun a =>
      if a = 0 then some ⟨64, 2, 2, rc0⟩
      else if a = 1 then some ⟨80, 2, 2, 1⟩
      else none
    mem := testMem
    acc := 0
    nextFree := 256
    fault := none
    cost := {}
    trace := [] }

/-- Negative Control 1 (`neg_negative_start_index_causes_oob`):
    When `startIdx = -1` (violating `0 ≤ startIdx`), `canHoist` rejects the loop.
    Checked execution traps with `.oobAccess`, whereas an unguarded hoisted load silently
    wraps `(-1 : Int).toNat = 0` and reads `mem 64 = 111` with `fault = none`! -/
theorem neg_negative_start_index_causes_oob :
    let h0 : FlatArrHeader := ⟨64, 2, 2, 1⟩
    let spec : LoopSpec := ⟨-1, 2, 1, 0, [.load 0 .iv]⟩
    let st := twoArrState 1
    let sC := execCheckedLoop spec 1 (-1) st
    let sH := execHoistedLoop spec 1 st
    canHoist spec h0 = false ∧
    sC.fault = some .oobAccess ∧
    sH.fault = none ∧
    sH.acc = 111 := by
  decide

/-- Negative Control 2 (`neg_bound_exceeds_len_corrupts_adjacent_array`):
    An off-by-one upper bound (`boundIdx = 3` on a length-2 array) is rejected by `canHoist`.
    Checked execution traps with `.oobAccess` leaving adjacent Array 1's element 0 (`mem 80 = 777`)
    intact, whereas an unguarded hoisted store silently overwrites `mem 80` with `999`! -/
theorem neg_bound_exceeds_len_corrupts_adjacent_array :
    let h0 : FlatArrHeader := ⟨64, 2, 2, 1⟩
    let spec : LoopSpec := ⟨0, 3, 1, 0, [.store 0 .iv 999]⟩
    let st := twoArrState 1
    let sC := execCheckedLoop spec 3 0 st
    let sH := execHoistedLoop spec 3 st
    canHoist spec h0 = false ∧
    sC.fault = some .oobAccess ∧
    sC.mem 80 = 777 ∧
    sH.fault = none ∧
    sH.mem 80 = 999 := by
  decide

/-- Negative Control 3 (`neg_resize_in_loop_invalidates_hoisted_ptr`):
    If the loop body resizes `targetArr`, `canHoist` rejects it (`isHeaderInvariant = false`).
    Checked execution updates `mem 256` (the newly allocated resized buffer), whereas an unguarded
    hoisted store writes to the stale buffer at `mem 64`, leaving the resized buffer `mem 256 = 111`! -/
theorem neg_resize_in_loop_invalidates_hoisted_ptr :
    let h0 : FlatArrHeader := ⟨64, 2, 2, 1⟩
    let spec : LoopSpec := ⟨0, 1, 1, 0, [.resize 0 4, .store 0 .iv 555]⟩
    let st := twoArrState 1
    let sC := execCheckedLoop spec 1 0 st
    let sH := execHoistedLoop spec 1 st
    canHoist spec h0 = false ∧
    sC.mem 256 = 555 ∧
    sH.mem 256 = 111 ∧
    sH.mem 64 = 555 := by
  decide

/-- Negative Control 4 (`neg_shared_rc_cow_invalidates_hoisted_ptr`):
    When `targetArr` is aliased (`refCount = 2`) and the loop stores to it, `canHoist` rejects it
    (`isUniqueOrReadOnly = false`). Checked execution performs COW reallocation to `256` leaving
    the shared buffer `mem 64 = 111` untouched, whereas an unguarded hoisted store mutates the
    shared buffer `mem 64` in-place to `888`! -/
theorem neg_shared_rc_cow_invalidates_hoisted_ptr :
    let h0 : FlatArrHeader := ⟨64, 2, 2, 2⟩
    let spec : LoopSpec := ⟨0, 1, 1, 0, [.store 0 .iv 888]⟩
    let st := twoArrState 2
    let sC := execCheckedLoop spec 1 0 st
    let sH := execHoistedLoop spec 1 st
    canHoist spec h0 = false ∧
    sC.mem 64 = 111 ∧
    sC.mem 256 = 888 ∧
    sH.mem 64 = 888 ∧
    sH.mem 256 = 0 := by
  decide

/-- Negative Control 5 (`neg_nonpositive_step_rejected`):
    A non-positive stride (`step = 0` or `step = -1`) is rejected by `canHoist`.
    With `step = -1` starting from `0`, iteration 2 reaches `i = -1`, causing checked `.oobAccess`
    while unguarded hoisting silently reads `mem 64` again. -/
theorem neg_nonpositive_step_rejected :
    let h0 : FlatArrHeader := ⟨64, 2, 2, 1⟩
    let specZero : LoopSpec := ⟨0, 2, 0, 0, [.load 0 .iv]⟩
    let specNeg  : LoopSpec := ⟨0, 2, -1, 0, [.load 0 .iv]⟩
    let st := twoArrState 1
    let sC := execCheckedLoop specNeg 2 0 st
    let sH := execHoistedLoop specNeg 2 st
    canHoist specZero h0 = false ∧
    canHoist specNeg h0 = false ∧
    sC.fault = some .oobAccess ∧
    sH.fault = none := by
  decide

/-- Negative Control 6 (`neg_external_call_rejected`):
    Any loop body containing an `externalCall` is rejected fail-closed by `canHoist` for all
    loop parameters and headers. -/
theorem neg_external_call_rejected
    (startIdx boundIdx step : Int) (arr : ArrId) (h : FlatArrHeader)
    (pre post : List BodyInstr) :
    canHoist ⟨startIdx, boundIdx, step, arr, pre ++ (.externalCall :: post)⟩ h = false := by
  have hNotInv : isHeaderInvariant arr (pre ++ (.externalCall :: post)) = false := by
    induction pre with
    | nil => simp [isHeaderInvariant, instrHeaderInvariant]
    | cons x xs ih => simp [isHeaderInvariant, ih]
  simp [canHoist, hNotInv]

/-- Negative Control 7 (`neg_stencil_oob_at_last_index_rejected`):
    A stencil accessing `a[i + 1]` over `0 ≤ i < len` (forgetting `- 1`) is rejected by `canHoist`.
    At `i = 1`, checked execution traps with `.oobAccess`, whereas unguarded hoisting silently
    reads adjacent Array 1's element `mem 80 = 777`! -/
theorem neg_stencil_oob_at_last_index_rejected :
    let h0 : FlatArrHeader := ⟨64, 2, 2, 1⟩
    let spec : LoopSpec := ⟨0, 2, 1, 0, [.load 0 (.ivPlus 1)]⟩
    let st := twoArrState 1
    let sC := execCheckedLoop spec 2 0 st
    let sH := execHoistedLoop spec 2 st
    canHoist spec h0 = false ∧
    sC.fault = some .oobAccess ∧
    sH.fault = none ∧
    sH.acc = 777 := by
  decide

/-- Negative Control 8 (`neg_shareAlias_in_loop_rejected`):
    If the loop body shares an alias (`shareAlias 0`) before storing to Array 0, `canHoist`
    rejects it (`isHeaderInvariant = false`). Checked execution triggers COW on the store leaving
    `mem 64 = 111` intact, while unguarded hoisting mutates `mem 64` in-place to `444`! -/
theorem neg_shareAlias_in_loop_rejected :
    let h0 : FlatArrHeader := ⟨64, 2, 2, 1⟩
    let spec : LoopSpec := ⟨0, 1, 1, 0, [.shareAlias 0, .store 0 .iv 444]⟩
    let st := twoArrState 1
    let sC := execCheckedLoop spec 1 0 st
    let sH := execHoistedLoop spec 1 st
    canHoist spec h0 = false ∧
    sC.mem 64 = 111 ∧
    sC.mem 256 = 444 ∧
    sH.mem 64 = 444 ∧
    sH.mem 256 = 0 := by
  decide

/-! ## Section 9: Standard-Library Verification Checks (`#print axioms`) -/

#print axioms ZedVerify.BeyondPerceusFlatArrBoundsHoistSound.elemAddr_aligned
#print axioms ZedVerify.BeyondPerceusFlatArrBoundsHoistSound.elemAddr_injective
#print axioms ZedVerify.BeyondPerceusFlatArrBoundsHoistSound.elemAddr_within_payload_bounds
#print axioms ZedVerify.BeyondPerceusFlatArrBoundsHoistSound.disjoint_arrays_disjoint_elemAddr
#print axioms ZedVerify.BeyondPerceusFlatArrBoundsHoistSound.idxStaticallyInBounds_implies_runtime_in_bounds
#print axioms ZedVerify.BeyondPerceusFlatArrBoundsHoistSound.hoist_zero_oob_single_instr
#print axioms ZedVerify.BeyondPerceusFlatArrBoundsHoistSound.hoist_header_preserved_loop
#print axioms ZedVerify.BeyondPerceusFlatArrBoundsHoistSound.execLoop_checked_eq_hoisted
#print axioms ZedVerify.BeyondPerceusFlatArrBoundsHoistSound.hoisted_loop_exact_final_memory
#print axioms ZedVerify.BeyondPerceusFlatArrBoundsHoistSound.hoisted_loop_never_faults_oob
#print axioms ZedVerify.BeyondPerceusFlatArrBoundsHoistSound.hoisted_body_zero_per_iter_overhead
#print axioms ZedVerify.BeyondPerceusFlatArrBoundsHoistSound.hoisted_loop_O1_header_and_bounds_cost
#print axioms ZedVerify.BeyondPerceusFlatArrBoundsHoistSound.checked_vs_hoisted_exact_N_iters_cost_gap
#print axioms ZedVerify.BeyondPerceusFlatArrBoundsHoistSound.stencil_ivPlus_hoist_sound
#print axioms ZedVerify.BeyondPerceusFlatArrBoundsHoistSound.strided_loop_hoist_sound
#print axioms ZedVerify.BeyondPerceusFlatArrBoundsHoistSound.neg_negative_start_index_causes_oob
#print axioms ZedVerify.BeyondPerceusFlatArrBoundsHoistSound.neg_bound_exceeds_len_corrupts_adjacent_array
#print axioms ZedVerify.BeyondPerceusFlatArrBoundsHoistSound.neg_resize_in_loop_invalidates_hoisted_ptr
#print axioms ZedVerify.BeyondPerceusFlatArrBoundsHoistSound.neg_shared_rc_cow_invalidates_hoisted_ptr
#print axioms ZedVerify.BeyondPerceusFlatArrBoundsHoistSound.neg_nonpositive_step_rejected
#print axioms ZedVerify.BeyondPerceusFlatArrBoundsHoistSound.neg_external_call_rejected
#print axioms ZedVerify.BeyondPerceusFlatArrBoundsHoistSound.neg_stencil_oob_at_last_index_rejected
#print axioms ZedVerify.BeyondPerceusFlatArrBoundsHoistSound.neg_shareAlias_in_loop_rejected

end ZedVerify.BeyondPerceusFlatArrBoundsHoistSound
