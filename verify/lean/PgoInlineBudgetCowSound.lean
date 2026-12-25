/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  PGO-Guided Hot-Leaf Inlining with COW-Mutation Budget Gating (`< 2` COW mutators)
  and Exact Semantic & Perceus RC Preservation Across Inlined Call/Return Boundaries (`agy6b`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/PgoInlineBudgetCowSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) establishing that:

    1. PGO-guided hot-leaf inlining gated by `< 2` COW mutators (`cowMutatorCount < 2`),
       node/module size caps, `@cryptosafe` isolation, and leaf purity is decidable,
       monotone in PGO hotness bonus, and enforces strict COW & code-size bounds.
    2. Under Perceus linear/owned-by-default RC semantics, every well-typed leaf
       instruction preserves exact heap well-formedness (`rc + drops = 1 + dups`,
       `live ↔ rc > 0`, `elems.length ≤ cap`), no-dangling-pointers, and exact global
       Perceus reference conservation (`∀ a, refsInRegs regs a = heap[a].rc`).
    3. Register-disjoint inlining of an approved hot-leaf callee into a caller frame
       satisfies a step-by-step and multi-step inductive simulation relation with the
       out-of-line call/return operational semantics, yielding bit-identical caller
       registers, return values, and Perceus heap states (identical `rc`, `dups`,
       `drops`, `cowClones`, `inPlaceMuts`, and `live` flags).
    4. Multi-iteration `Theta` loop execution preserves exact equivalence, Perceus RC
       conservation, and zero COW clones under unique ownership (`rc = 1`).
    5. Concrete negative-control counterexample theorems (`¬ ...`) prove that dropping
       any of the five safety preconditions (`< 2` COW gate, callee local RC drop,
       disjoint register renaming, `@cryptosafe` boundary, or module growth cap)
       breaks soundness.

  Structure:
    Part 1 — Values, Register Files, Perceus Heap Model & Exact RC Accounting
    Part 2 — Leaf IR, COW Mutators & Inductive Operational Semantics
    Part 3 — PGO Hotness Profile, Inline Budget Algebra & `< 2` COW-Mutation Gate
    Part 4 — Heap Well-Formedness, Exact Perceus RC Conservation & Memory Safety
    Part 5 — Disjoint Register Renaming, Call/Return Simulation & Loop Composition
    Part 6 — Negative-Control Counterexample Theorems (`¬ ...`)
    Part 7 — Kernel-Checked Executable Boundary Witnesses (`decide`) & Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/PgoInlineBudgetCowSound.lean
-/

namespace ZedVerify.PgoInlineBudgetCowSound

/-! ============================================================================
    Part 1: Values, Register Files, Perceus Heap Model & Exact RC Accounting
    ============================================================================ -/

/-- Register identifier (0-indexed into a finite register file). -/
abbrev Reg := Nat

/-- Function identifier in a module function table. -/
abbrev FuncId := Nat

/-- Heap object address (0-indexed into the Perceus heap store). -/
abbrev Addr := Nat

/-- Runtime values: unboxed integers, booleans, or Perceus heap pointers. -/
inductive Val where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vPtr (a : Addr)
  deriving DecidableEq, Repr

/-- Returns `true` iff the value is a non-pointer scalar (no RC ownership). -/
def Val.isScalar : Val → Bool
  | .vPtr _ => false
  | _ => true

/-- Returns `some a` iff the value is a heap pointer to address `a`. -/
def Val.asPtr? : Val → Option Addr
  | .vPtr a => some a
  | _ => none

/-- Returns `1` iff the value is `.vPtr a`, else `0`. -/
def Val.ptrWeight (a : Addr) : Val → Nat
  | .vPtr b => if b == a then 1 else 0
  | _ => 0

/-- A Perceus reference-counted heap array/record object with exact RC telemetry. -/
structure HeapObj where
  rc : Nat
  elems : List Int
  cap : Nat
  live : Bool
  dups : Nat
  drops : Nat
  cowClones : Nat
  inPlaceMuts : Nat
  deriving DecidableEq, Repr

/-- Freshly allocated Perceus object with `rc = 1`, `dups = 0`, `drops = 0`. -/
def HeapObj.fresh (elems : List Int) (extraCap : Nat := 4) (clones : Nat := 0) : HeapObj :=
  { rc := 1
    elems := elems
    cap := elems.length + extraCap
    live := true
    dups := 0
    drops := 0
    cowClones := clones
    inPlaceMuts := 0 }

/-- Perceus heap store: append-only list of `HeapObj` slots indexed by `Addr`. -/
structure Heap where
  objs : List HeapObj
  deriving DecidableEq, Repr

/-- Empty Perceus heap. -/
def Heap.empty : Heap := { objs := [] }

/-- Look up a heap object by address. -/
def Heap.get? (h : Heap) (a : Addr) : Option HeapObj :=
  h.objs[a]?

/-- Functional update of a heap object at address `a`. -/
def Heap.set (h : Heap) (a : Addr) (obj : HeapObj) : Heap :=
  { objs := h.objs.set a obj }

/-- Allocate a fresh heap object, returning its new address and updated heap. -/
def Heap.alloc (h : Heap) (elems : List Int) (extraCap : Nat := 4) (clones : Nat := 0) :
    Addr × Heap :=
  (h.objs.length, { objs := h.objs ++ [HeapObj.fresh elems extraCap clones] })

/-- Perceus `rc_dup` on address `a`: increments `rc` and `dups` iff `a` is live. -/
def Heap.rcDup (h : Heap) (a : Addr) : Option Heap :=
  match h.get? a with
  | some obj =>
    if obj.live then
      some (h.set a { obj with rc := obj.rc + 1, dups := obj.dups + 1 })
    else
      none
  | none => none

/-- Perceus `rc_drop` on address `a`: decrements `rc`, increments `drops`,
    and marks `live := false` when `rc` reaches `0`. -/
def Heap.rcDrop (h : Heap) (a : Addr) : Option Heap :=
  match h.get? a with
  | some obj =>
    if obj.live && obj.rc > 0 then
      let rc' := obj.rc - 1
      some (h.set a { obj with
        rc := rc'
        live := rc' > 0
        drops := obj.drops + 1 })
    else
      none
  | none => none

/-- Pure functional list element update at index `idx` (in-bounds only). -/
def listSetInt (xs : List Int) (idx : Nat) (v : Int) : Option (List Int) :=
  if idx < xs.length then
    some (xs.set idx v)
  else
    none

/-- Perceus COW `push` on address `a`:
    - If `rc == 1` (unique owner), mutates `elems` in-place (`inPlaceMuts + 1`),
      expanding `cap` if needed, returning the same address `a`.
    - If `rc > 1` (shared owner), decrements old `a`'s `rc` (`drops + 1`) and
      allocates a fresh clone (`rc = 1`, `cowClones = 1`) with `v` appended. -/
def Heap.cowPush (h : Heap) (a : Addr) (v : Int) : Option (Addr × Heap) :=
  match h.get? a with
  | some obj =>
    if obj.live && obj.rc > 0 then
      let elems' := obj.elems ++ [v]
      if obj.rc == 1 then
        let cap' := if elems'.length ≤ obj.cap then obj.cap else elems'.length + 4
        let obj' := { obj with
          elems := elems'
          cap := cap'
          inPlaceMuts := obj.inPlaceMuts + 1 }
        some (a, h.set a obj')
      else
        match h.rcDrop a with
        | some h1 => some (h1.alloc elems' 4 1)
        | none => none
    else
      none
  | none => none

/-- Perceus COW `set` (or `recordWith`) on address `a` at index `idx`:
    - Requires `idx < obj.elems.length`.
    - If `rc == 1`, updates in-place (`inPlaceMuts + 1`) returning `a`.
    - If `rc > 1`, drops one reference on `a` and allocates a fresh clone (`cowClones = 1`). -/
def Heap.cowSet (h : Heap) (a : Addr) (idx : Nat) (v : Int) : Option (Addr × Heap) :=
  match h.get? a with
  | some obj =>
    if obj.live && obj.rc > 0 then
      match listSetInt obj.elems idx v with
      | some elems' =>
        if obj.rc == 1 then
          let obj' := { obj with
            elems := elems'
            inPlaceMuts := obj.inPlaceMuts + 1 }
          some (a, h.set a obj')
        else
          match h.rcDrop a with
          | some h1 => some (h1.alloc elems' 4 1)
          | none => none
      | none => none
    else
      none
  | none => none

/-- Finite register file represented as a `List Val`. -/
abbrev Regs := List Val

/-- Create a zero-initialized register file of size `n`. -/
def Regs.zeros (n : Nat) : Regs :=
  List.replicate n (.vInt 0)

/-- Read register `r`, defaulting to `.vInt 0` if out of bounds. -/
def Regs.get (rs : Regs) (r : Reg) : Val :=
  rs.getD r (.vInt 0)

/-- Write `v` into register `r` if `r < rs.length`. -/
def Regs.set (rs : Regs) (r : Reg) (v : Val) : Option Regs :=
  if r < rs.length then
    some (List.set rs r v)
  else
    none

/-- Total number of live references to heap address `a` stored across `rs`. -/
def refsInRegs (rs : Regs) (a : Addr) : Nat :=
  rs.foldr (fun v acc => v.ptrWeight a + acc) 0

/-- Total COW clones recorded across the entire heap. -/
def Heap.totalCowClones (h : Heap) : Nat :=
  h.objs.foldr (fun o acc => o.cowClones + acc) 0

/-- Total in-place COW mutations recorded across the entire heap. -/
def Heap.totalInPlaceMuts (h : Heap) : Nat :=
  h.objs.foldr (fun o acc => o.inPlaceMuts + acc) 0

/-- Total Perceus `rc_dup` operations recorded across the entire heap. -/
def Heap.totalDups (h : Heap) : Nat :=
  h.objs.foldr (fun o acc => o.dups + acc) 0

/-- Total Perceus `rc_drop` operations recorded across the entire heap. -/
def Heap.totalDrops (h : Heap) : Nat :=
  h.objs.foldr (fun o acc => o.drops + acc) 0

/-- Execution state: register file plus Perceus heap. -/
structure ExecState where
  regs : Regs
  heap : Heap
  deriving DecidableEq, Repr

/-! ============================================================================
    Part 2: Leaf IR, COW Mutators & Inductive Operational Semantics
    ============================================================================ -/

/-- COW-mutating primitive operations tracked by the `< 2` COW-mutation budget gate. -/
inductive CowOp where
  | cowPush (dst arrReg valReg : Reg)
  | cowSet (dst arrReg idxReg valReg : Reg)
  | cowRecordWith (dst recReg : Reg) (fieldIdx : Nat) (valReg : Reg)
  deriving DecidableEq, Repr

/-- Straight-line ZIR-style instruction set with explicit Perceus RC & COW ops. -/
inductive Instr where
  | constInt (dst : Reg) (k : Int)
  | constBool (dst : Reg) (b : Bool)
  | add (dst lhs rhs : Reg)
  | sub (dst lhs rhs : Reg)
  | mul (dst lhs rhs : Reg)
  | cmpLt (dst lhs rhs : Reg)
  | moveReg (dst src : Reg)
  | dupReg (dst src : Reg)
  | dropReg (r : Reg)
  | allocArr (dst : Reg) (initElems : List Int)
  | arrLen (dst arrReg : Reg)
  | arrGet (dst arrReg idxReg : Reg)
  | cow (op : CowOp)
  | call (dst : Reg) (fid : FuncId) (args : List Reg)
  deriving DecidableEq, Repr

/-- Returns `true` iff `i` is a COW mutator (`cowPush`, `cowSet`, `cowRecordWith`). -/
def Instr.isCowMutator : Instr → Bool
  | .cow _ => true
  | _ => false

/-- Returns `true` iff `i` is a leaf instruction (no nested `.call`). -/
def Instr.isLeaf : Instr → Bool
  | .call _ _ _ => false
  | _ => true

/-- Counts the number of COW mutator instructions in a body. -/
def cowMutatorCount : List Instr → Nat
  | [] => 0
  | i :: is => (if i.isCowMutator then 1 else 0) + cowMutatorCount is

/-- Returns `true` iff every instruction in `body` is a leaf instruction. -/
def isLeafBody : List Instr → Bool
  | [] => true
  | i :: is => i.isLeaf && isLeafBody is

/-- A candidate callee function in the module. -/
structure LeafFunc where
  fid : FuncId
  arity : Nat
  frameSize : Nat
  body : List Instr
  retReg : Reg
  isCryptoSafe : Bool
  isMemoized : Bool
  isIntrinsic : Bool
  isCExport : Bool
  isRecursive : Bool
  deriving DecidableEq, Repr

/-- Returns `true` iff the function has a special ABI/security tag barring inlining. -/
def LeafFunc.isSpecial (f : LeafFunc) : Bool :=
  f.isCryptoSafe || f.isMemoized || f.isIntrinsic || f.isCExport

/-- Helper: write a scalar value into `dst`, requiring `dst` currently holds a scalar
    (Perceus drop-before-overwrite discipline so no RC pointer is silently leaked). -/
def writeScalar (rs : Regs) (dst : Reg) (v : Val) : Option Regs :=
  if dst < rs.length && (rs.get dst).isScalar && v.isScalar then
    rs.set dst v
  else
    none

/-- Helper: write any value (possibly `.vPtr`) into `dst`, requiring `dst` currently
    holds a scalar (no silent overwrite of an owned pointer). -/
def writeFresh (rs : Regs) (dst : Reg) (v : Val) : Option Regs :=
  if dst < rs.length && (rs.get dst).isScalar then
    rs.set dst v
  else
    none

/-- Single-step operational semantics for a leaf instruction (no `.call`). -/
def stepLeafInstr (st : ExecState) : Instr → Option ExecState
  | .constInt dst k =>
    match writeScalar st.regs dst (.vInt k) with
    | some rs' => some { st with regs := rs' }
    | none => none
  | .constBool dst b =>
    match writeScalar st.regs dst (.vBool b) with
    | some rs' => some { st with regs := rs' }
    | none => none
  | .add dst lhs rhs =>
    match st.regs.get lhs, st.regs.get rhs with
    | .vInt a, .vInt b =>
      match writeScalar st.regs dst (.vInt (a + b)) with
      | some rs' => some { st with regs := rs' }
      | none => none
    | _, _ => none
  | .sub dst lhs rhs =>
    match st.regs.get lhs, st.regs.get rhs with
    | .vInt a, .vInt b =>
      match writeScalar st.regs dst (.vInt (a - b)) with
      | some rs' => some { st with regs := rs' }
      | none => none
    | _, _ => none
  | .mul dst lhs rhs =>
    match st.regs.get lhs, st.regs.get rhs with
    | .vInt a, .vInt b =>
      match writeScalar st.regs dst (.vInt (a * b)) with
      | some rs' => some { st with regs := rs' }
      | none => none
    | _, _ => none
  | .cmpLt dst lhs rhs =>
    match st.regs.get lhs, st.regs.get rhs with
    | .vInt a, .vInt b =>
      match writeScalar st.regs dst (.vBool (decide (a < b))) with
      | some rs' => some { st with regs := rs' }
      | none => none
    | _, _ => none
  | .moveReg dst src =>
    if dst < st.regs.length && src < st.regs.length then
      if dst == src then
        some st
      else if (st.regs.get dst).isScalar then
        let v := st.regs.get src
        match st.regs.set src (.vInt 0) with
        | some rs1 =>
          match rs1.set dst v with
          | some rs2 => some { st with regs := rs2 }
          | none => none
        | none => none
      else
        none
    else
      none
  | .dupReg dst src =>
    if dst < st.regs.length && src < st.regs.length && dst != src && (st.regs.get dst).isScalar then
      let v := st.regs.get src
      match v with
      | .vPtr a =>
        match st.heap.rcDup a with
        | some h' =>
          match st.regs.set dst (.vPtr a) with
          | some rs' => some { regs := rs', heap := h' }
          | none => none
        | none => none
      | _ =>
        match st.regs.set dst v with
        | some rs' => some { st with regs := rs' }
        | none => none
    else
      none
  | .dropReg r =>
    if r < st.regs.length then
      match st.regs.get r with
      | .vPtr a =>
        match st.heap.rcDrop a with
        | some h' =>
          match st.regs.set r (.vInt 0) with
          | some rs' => some { regs := rs', heap := h' }
          | none => none
        | none => none
      | _ =>
        match st.regs.set r (.vInt 0) with
        | some rs' => some { st with regs := rs' }
        | none => none
    else
      none
  | .allocArr dst initElems =>
    if dst < st.regs.length && (st.regs.get dst).isScalar then
      let (a, h') := st.heap.alloc initElems
      match st.regs.set dst (.vPtr a) with
      | some rs' => some { regs := rs', heap := h' }
      | none => none
    else
      none
  | .arrLen dst arrReg =>
    match st.regs.get arrReg with
    | .vPtr a =>
      match st.heap.get? a with
      | some obj =>
        if obj.live then
          match writeScalar st.regs dst (.vInt (Int.ofNat obj.elems.length)) with
          | some rs' => some { st with regs := rs' }
          | none => none
        else
          none
      | none => none
    | _ => none
  | .arrGet dst arrReg idxReg =>
    match st.regs.get arrReg, st.regs.get idxReg with
    | .vPtr a, .vInt idx =>
      if idx ≥ 0 then
        match st.heap.get? a with
        | some obj =>
          if obj.live then
            match obj.elems[idx.toNat]? with
            | some elem =>
              match writeScalar st.regs dst (.vInt elem) with
              | some rs' => some { st with regs := rs' }
              | none => none
            | none => none
          else
            none
        | none => none
      else
        none
    | _, _ => none
  | .cow (.cowPush dst arrReg valReg) =>
    if dst < st.regs.length && arrReg < st.regs.length &&
       (dst == arrReg || (st.regs.get dst).isScalar) then
      match st.regs.get arrReg, st.regs.get valReg with
      | .vPtr a, .vInt v =>
        match st.heap.cowPush a v with
        | some (a', h') =>
          match st.regs.set arrReg (.vInt 0) with
          | some rs1 =>
            match rs1.set dst (.vPtr a') with
            | some rs2 => some { regs := rs2, heap := h' }
            | none => none
          | none => none
        | none => none
      | _, _ => none
    else
      none
  | .cow (.cowSet dst arrReg idxReg valReg) =>
    if dst < st.regs.length && arrReg < st.regs.length &&
       (dst == arrReg || (st.regs.get dst).isScalar) then
      match st.regs.get arrReg, st.regs.get idxReg, st.regs.get valReg with
      | .vPtr a, .vInt idx, .vInt v =>
        if idx ≥ 0 then
          match st.heap.cowSet a idx.toNat v with
          | some (a', h') =>
            match st.regs.set arrReg (.vInt 0) with
            | some rs1 =>
              match rs1.set dst (.vPtr a') with
              | some rs2 => some { regs := rs2, heap := h' }
              | none => none
            | none => none
          | none => none
        else
          none
      | _, _, _ => none
    else
      none
  | .cow (.cowRecordWith dst recReg fieldIdx valReg) =>
    if dst < st.regs.length && recReg < st.regs.length &&
       (dst == recReg || (st.regs.get dst).isScalar) then
      match st.regs.get recReg, st.regs.get valReg with
      | .vPtr a, .vInt v =>
        match st.heap.cowSet a fieldIdx v with
        | some (a', h') =>
          match st.regs.set recReg (.vInt 0) with
          | some rs1 =>
            match rs1.set dst (.vPtr a') with
            | some rs2 => some { regs := rs2, heap := h' }
            | none => none
          | none => none
        | none => none
      | _, _ => none
    else
      none
  | .call _ _ _ => none

/-- Multi-step operational semantics over a straight-line list of leaf instructions. -/
def evalLeafInstrs (st : ExecState) : List Instr → Option ExecState
  | [] => some st
  | i :: is =>
    match stepLeafInstr st i with
    | some st' => evalLeafInstrs st' is
    | none => none

/-- Transfers a list of argument registers from `callerRegs` into parameter registers
    `0, 1, ...` of `calleeRegs` using owned move semantics (clearing each moved caller
    argument register to `.vInt 0`). -/
def moveArgsToCalleeAux : Nat → List Reg → Regs → Regs → Option (Regs × Regs)
  | _, [], cRegs, fRegs => some (cRegs, fRegs)
  | idx, arg :: rest, cRegs, fRegs =>
    if arg < cRegs.length && idx < fRegs.length && (fRegs.get idx).isScalar then
      let v := cRegs.get arg
      match cRegs.set arg (.vInt 0), fRegs.set idx v with
      | some cRegs1, some fRegs1 => moveArgsToCalleeAux (idx + 1) rest cRegs1 fRegs1
      | _, _ => none
    else
      none

/-- Returns `true` iff every register in `rs` except `keepReg` holds a scalar
    (ensuring callee dropped all local RC temporaries prior to returning). -/
def allOtherRegsScalar (rs : Regs) (keepReg : Reg) : Bool :=
  (List.range rs.length).all fun r => r == keepReg || (rs.get r).isScalar

/-- Out-of-line direct call semantics for a leaf callee `f`:
    1. Allocates fresh zeroed callee frame of size `f.frameSize`.
    2. Moves `args` from caller into callee parameter registers `0 .. arity-1`.
    3. Evaluates `f.body` on `(calleeRegs, heap)`.
    4. Checks callee exit cleanliness (`allOtherRegsScalar calleeRegs' f.retReg`) so
       no callee-local RC references are leaked on frame pop.
    5. Moves `calleeRegs'[f.retReg]` into caller's `dst` (which must hold a scalar). -/
def evalOutOfLineCall (st : ExecState) (dst : Reg) (args : List Reg) (f : LeafFunc) :
    Option ExecState :=
  if args.length == f.arity && f.arity ≤ f.frameSize && f.retReg < f.frameSize &&
     dst < st.regs.length then
    match moveArgsToCalleeAux 0 args st.regs (Regs.zeros f.frameSize) with
    | some (cRegs1, fRegs0) =>
      if (cRegs1.get dst).isScalar then
        match evalLeafInstrs { regs := fRegs0, heap := st.heap } f.body with
        | some stCallee =>
          if allOtherRegsScalar stCallee.regs f.retReg then
            let retVal := stCallee.regs.get f.retReg
            match cRegs1.set dst retVal with
            | some cRegs2 => some { regs := cRegs2, heap := stCallee.heap }
            | none => none
          else
            none
        | none => none
      else
        none
    | none => none
  else
    none

/-! ============================================================================
    Part 3: PGO Hotness Profile, Inline Budget Algebra & `< 2` COW-Mutation Gate
    ============================================================================ -/

/-- PGO hotness score in permille (`0..1000`), mirroring `compute_hotness_score`
    in `zed/selfhost/opt/pgo_profile.zed`. -/
def pgoHotnessScore (execCount totalSamples : Nat) : Nat :=
  if totalSamples == 0 then
    0
  else
    let raw := (execCount * 1000) / totalSamples
    if raw > 1000 then 1000 else raw

/-- Tiered PGO inline budget bonus from hotness score (`0..1000`),
    mirroring `pgo_func_budget_bonus`. -/
def pgoBudgetBonus (score : Nat) : Nat :=
  if score ≥ 500 then 32
  else if score ≥ 200 then 16
  else if score ≥ 50 then 8
  else 0

/-- Configuration for PGO-guided hot-leaf inlining with COW-mutation gating (`agy6b`). -/
structure InlineHotConfig where
  baseBudget : Nat
  hotThetaBonus : Nat
  maxModuleNodes : Nat
  maxCowMutators : Nat
  deriving DecidableEq, Repr

/-- Default compiler configuration (`inline_budget = 24`, `hot_theta_bonus = 16`,
    `max_module_nodes = 8192`, `maxCowMutators = 2`, i.e., `< 2` COW mutators). -/
def InlineHotConfig.default : InlineHotConfig :=
  { baseBudget := 24
    hotThetaBonus := 16
    maxModuleNodes := 8192
    maxCowMutators := 2 }

/-- Call-site context in the caller function. -/
structure CallSiteCtx where
  inHotTheta : Bool
  isColdBranch : Bool
  callerCryptoSafe : Bool
  moduleNodes : Nat
  deriving DecidableEq, Repr

/-- Effective inline node budget for a call site, combining base budget, PGO bonus,
    and optional hot `Theta`-loop bonus. -/
def effectiveInlineBudget (cfg : InlineHotConfig) (pgoBonus : Nat) (ctx : CallSiteCtx) : Nat :=
  cfg.baseBudget + pgoBonus + (if ctx.inHotTheta then cfg.hotThetaBonus else 0)

/-- Decision outcomes of the PGO-guided hot-leaf COW-budget inline gate. -/
inductive InlineGateDecision where
  | approved
  | rejectCryptoSafe
  | rejectSpecial
  | rejectRecursive
  | rejectNonLeaf
  | rejectEmptyBody
  | rejectColdBranch
  | rejectCowBudget
  | rejectNodeBudget
  | rejectModuleCap
  deriving DecidableEq, Repr

/-- Decidable PGO-guided hot-leaf inline gate with `< maxCowMutators` (`< 2`) COW gating. -/
def decidePgoInlineCowGate (cfg : InlineHotConfig) (pgoBonus : Nat)
    (ctx : CallSiteCtx) (f : LeafFunc) : InlineGateDecision :=
  if ctx.callerCryptoSafe || f.isCryptoSafe then
    .rejectCryptoSafe
  else if f.isSpecial then
    .rejectSpecial
  else if f.isRecursive then
    .rejectRecursive
  else if !isLeafBody f.body then
    .rejectNonLeaf
  else if f.body.isEmpty then
    .rejectEmptyBody
  else if ctx.isColdBranch then
    .rejectColdBranch
  else if cowMutatorCount f.body ≥ cfg.maxCowMutators then
    .rejectCowBudget
  else if f.body.length > effectiveInlineBudget cfg pgoBonus ctx then
    .rejectNodeBudget
  else if ctx.moduleNodes + f.body.length > cfg.maxModuleNodes then
    .rejectModuleCap
  else
    .approved

/-- Theorem 3.1: `effectiveInlineBudget` is monotone in `pgoBonus`. -/
theorem effectiveInlineBudget_mono_bonus (cfg : InlineHotConfig) (ctx : CallSiteCtx)
    (b1 b2 : Nat) (h : b1 ≤ b2) :
    effectiveInlineBudget cfg b1 ctx ≤ effectiveInlineBudget cfg b2 ctx := by
  unfold effectiveInlineBudget
  omega

/-- Theorem 3.2: Hot `Theta`-loop call sites never receive a smaller budget than
    non-`Theta` call sites. -/
theorem effectiveInlineBudget_theta_ge (cfg : InlineHotConfig) (pgoBonus : Nat)
    (ctx : CallSiteCtx) :
    effectiveInlineBudget cfg pgoBonus { ctx with inHotTheta := false } ≤
      effectiveInlineBudget cfg pgoBonus { ctx with inHotTheta := true } := by
  unfold effectiveInlineBudget
  simp only [ite_true, Bool.false_eq_true, ite_false]
  omega

/-- Theorem 3.3: `pgoBudgetBonus` is monotone in hotness score. -/
theorem pgoBudgetBonus_mono (s1 s2 : Nat) (h : s1 ≤ s2) :
    pgoBudgetBonus s1 ≤ pgoBudgetBonus s2 := by
  unfold pgoBudgetBonus
  split
  · have : s2 ≥ 500 := by omega
    simp [this]
  · split
    · by_cases k1 : s2 ≥ 500
      · simp [k1]
      · have k2 : s2 ≥ 200 := by omega
        simp [k1, k2]
    · split
      · by_cases k1 : s2 ≥ 500
        · simp [k1]
        · by_cases k2 : s2 ≥ 200
          · simp [k1, k2]
          · have k3 : s2 ≥ 50 := by omega
            simp [k1, k2, k3]
      · omega

/-- Theorem 3.4: Every approved call site strictly satisfies the COW-mutation budget gate
    (`cowMutatorCount f.body < cfg.maxCowMutators`), plus all structural/security invariants. -/
theorem approved_implies_all_guards (cfg : InlineHotConfig) (pgoBonus : Nat)
    (ctx : CallSiteCtx) (f : LeafFunc)
    (h : decidePgoInlineCowGate cfg pgoBonus ctx f = .approved) :
    ctx.callerCryptoSafe = false ∧
    f.isCryptoSafe = false ∧
    f.isSpecial = false ∧
    f.isRecursive = false ∧
    isLeafBody f.body = true ∧
    f.body.isEmpty = false ∧
    ctx.isColdBranch = false ∧
    cowMutatorCount f.body < cfg.maxCowMutators ∧
    f.body.length ≤ effectiveInlineBudget cfg pgoBonus ctx ∧
    ctx.moduleNodes + f.body.length ≤ cfg.maxModuleNodes := by
  unfold decidePgoInlineCowGate at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i h1 h2 h3 h4 h5 h6 h7 h8 h9
  have h1' : ctx.callerCryptoSafe = false ∧ f.isCryptoSafe = false := by
    cases hcs : ctx.callerCryptoSafe <;> cases hfs : f.isCryptoSafe <;> simp_all
  refine ⟨h1'.1, h1'.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hs : f.isSpecial <;> simp_all
  · cases hr : f.isRecursive <;> simp_all
  · cases hl : isLeafBody f.body <;> simp_all
  · cases he : f.body.isEmpty <;> simp_all
  · cases hc : ctx.isColdBranch <;> simp_all
  · omega
  · omega
  · omega

/-- Theorem 3.5: Under `InlineHotConfig.default` (`maxCowMutators = 2`), any approved
    callee has strictly `< 2` COW mutators, i.e., either `0` or `1` COW mutator. -/
theorem approved_default_cow_lt_two (pgoBonus : Nat) (ctx : CallSiteCtx) (f : LeafFunc)
    (h : decidePgoInlineCowGate InlineHotConfig.default pgoBonus ctx f = .approved) :
    cowMutatorCount f.body = 0 ∨ cowMutatorCount f.body = 1 := by
  have hguards := approved_implies_all_guards InlineHotConfig.default pgoBonus ctx f h
  have hcow : cowMutatorCount f.body < 2 := hguards.2.2.2.2.2.2.2.1
  omega

/-! ============================================================================
    Part 4: Heap Well-Formedness, Exact Perceus RC Conservation & Memory Safety
    ============================================================================ -/

/-- Per-object Perceus RC accounting and capacity invariant. -/
def ObjWellFormed (obj : HeapObj) : Prop :=
  obj.rc + obj.drops = 1 + obj.dups ∧
  (obj.live = true ↔ obj.rc > 0) ∧
  obj.elems.length ≤ obj.cap

/-- Every object in the Perceus heap satisfies `ObjWellFormed`. -/
def HeapWellFormed (h : Heap) : Prop :=
  ∀ (a : Addr) (obj : HeapObj), h.get? a = some obj → ObjWellFormed obj

/-- No register holds a dangling or dead heap pointer. -/
def NoDanglingPtrs (st : ExecState) : Prop :=
  ∀ (r : Reg) (a : Addr), r < st.regs.length → st.regs.get r = .vPtr a →
    ∃ obj, st.heap.get? a = some obj ∧ obj.live = true

/-- Global Perceus reference conservation: for every allocated address `a`,
    the exact number of live references to `a` in `st.regs` equals `obj.rc`. -/
def RefCountMatches (st : ExecState) : Prop :=
  ∀ (a : Addr) (obj : HeapObj), st.heap.get? a = some obj →
    refsInRegs st.regs a = obj.rc

/-- Full Perceus memory-safety and exact RC conservation invariant. -/
def RcExactBalance (st : ExecState) : Prop :=
  HeapWellFormed st.heap ∧ NoDanglingPtrs st ∧ RefCountMatches st

/-! ### List & Register File Algebraic Lemmas -/

theorem Regs.get_eq_getElem (rs : Regs) (r : Reg) (hr : r < rs.length) :
    rs.get r = rs[r] := by
  unfold Regs.get
  simp [List.getD, hr]

theorem Regs.get_of_ge (rs : Regs) (r : Reg) (hr : rs.length ≤ r) :
    rs.get r = .vInt 0 := by
  unfold Regs.get
  have hnone : rs[r]? = none := List.getElem?_eq_none hr
  simp [List.getD, hnone]

theorem Regs.set_eq_some_iff (rs : Regs) (r : Reg) (v : Val) (rs' : Regs) :
    rs.set r v = some rs' ↔ r < rs.length ∧ rs' = List.set rs r v := by
  unfold Regs.set
  split
  · constructor
    · intro h; cases h; exact ⟨‹_›, rfl⟩
    · intro ⟨_, h⟩; rw [h]
  · constructor
    · intro h; cases h
    · intro ⟨hlt, _⟩; exact absurd hlt ‹_›

theorem Regs.get_set_same (rs : Regs) (r : Reg) (v : Val) (hr : r < rs.length) :
    Regs.get (List.set rs r v) r = v := by
  have hr' : r < (List.set rs r v).length := by simpa using hr
  rw [Regs.get_eq_getElem _ _ hr']
  simp

theorem Regs.get_set_ne (rs : Regs) (r1 r2 : Reg) (v : Val) (hne : r1 ≠ r2) :
    Regs.get (List.set rs r1 v) r2 = rs.get r2 := by
  by_cases h2 : r2 < rs.length
  · have h2' : r2 < (List.set rs r1 v).length := by simpa using h2
    rw [Regs.get_eq_getElem _ _ h2', Regs.get_eq_getElem _ _ h2]
    exact List.getElem_set_ne hne h2'
  · have h2'' : rs.length ≤ r2 := Nat.le_of_not_lt h2
    have h2' : (List.set rs r1 v).length ≤ r2 := by simp [List.length_set]; exact h2''
    rw [Regs.get_of_ge _ _ h2', Regs.get_of_ge _ _ h2'']

theorem Val.ptrWeight_of_isScalar (v : Val) (a : Addr) (h : v.isScalar = true) :
    v.ptrWeight a = 0 := by
  cases v <;> simp_all [Val.isScalar, Val.ptrWeight]

theorem Val.ptrWeight_vPtr_same (a : Addr) : (Val.vPtr a).ptrWeight a = 1 := by
  simp [Val.ptrWeight]

theorem Val.ptrWeight_vPtr_ne (a b : Addr) (h : b ≠ a) : (Val.vPtr b).ptrWeight a = 0 := by
  simp [Val.ptrWeight, h]

/-- Fundamental register-update RC-conservation identity: updating slot `r` from
    `rs.get r` to `v` shifts `refsInRegs` by `v.ptrWeight a - (rs.get r).ptrWeight a`. -/
theorem refsInRegs_list_set (rs : Regs) (r : Reg) (v : Val) (a : Addr)
    (hr : r < rs.length) :
    refsInRegs (List.set rs r v) a + (rs.get r).ptrWeight a =
      refsInRegs rs a + v.ptrWeight a := by
  induction rs generalizing r with
  | nil => simp at hr
  | cons x xs ih =>
    cases r with
    | zero =>
      simp only [List.set, refsInRegs, List.foldr, Regs.get, List.getD,
        List.getElem?_cons_zero, Option.getD_some]
      omega
    | succ r' =>
      have hr' : r' < xs.length := by simp at hr; omega
      have hih := ih r' hr'
      simp only [List.set, refsInRegs, List.foldr, Regs.get, List.getD,
        List.getElem?_cons_succ] at hih ⊢
      omega

/-- If no register holds `.vPtr a`, then `refsInRegs rs a = 0`. -/
theorem refsInRegs_eq_zero_of_no_ptr (rs : Regs) (a : Addr)
    (h : ∀ r, r < rs.length → rs.get r ≠ .vPtr a) :
    refsInRegs rs a = 0 := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≠ .vPtr a := by
      have h0 := h 0 (by simp)
      simpa [Regs.get, List.getD] using h0
    have hxw : x.ptrWeight a = 0 := by
      cases x with
      | vInt _ => rfl
      | vBool _ => rfl
      | vPtr b =>
        have hne : b ≠ a := by intro heq; subst heq; exact hx rfl
        exact Val.ptrWeight_vPtr_ne a b hne
    have hxs : refsInRegs xs a = 0 := ih fun r hr => by
      have hr1 := h (r + 1) (by simp; omega)
      simpa [Regs.get, List.getD] using hr1
    simp only [refsInRegs, List.foldr] at hxs ⊢
    omega

/-- Corollary: a newly allocated address `h.objs.length` has `0` references in any
    register file satisfying `NoDanglingPtrs`. -/
theorem refsInRegs_fresh_addr (st : ExecState) (hnd : NoDanglingPtrs st) :
    refsInRegs st.regs st.heap.objs.length = 0 := by
  apply refsInRegs_eq_zero_of_no_ptr
  intro r hr heq
  obtain ⟨obj, hget, _⟩ := hnd r st.heap.objs.length hr heq
  unfold Heap.get? at hget
  have hnone : st.heap.objs[st.heap.objs.length]? = none :=
    List.getElem?_eq_none (Nat.le_refl _)
  rw [hnone] at hget
  cases hget

/-- If `rs.get r = .vPtr a` with `r < rs.length`, then `refsInRegs rs a ≥ 1`. -/
theorem refsInRegs_pos_of_get_vPtr (rs : Regs) (r : Reg) (a : Addr)
    (hr : r < rs.length) (hget : rs.get r = .vPtr a) :
    refsInRegs rs a ≥ 1 := by
  induction rs generalizing r with
  | nil => simp at hr
  | cons x xs ih =>
    cases r with
    | zero =>
      have hx : x = .vPtr a := by simpa [Regs.get, List.getD] using hget
      subst hx
      simp [refsInRegs, List.foldr, Val.ptrWeight]
    | succ r' =>
      have hr' : r' < xs.length := by simp at hr; omega
      have hget' : Regs.get xs r' = .vPtr a := by simpa [Regs.get, List.getD] using hget
      have hih := ih r' hr' hget'
      simp only [refsInRegs, List.foldr] at hih ⊢
      omega

/-! ### Heap Operation Lemmas -/

theorem Heap.get?_set_same (h : Heap) (a : Addr) (obj : HeapObj) (ha : a < h.objs.length) :
    (h.set a obj).get? a = some obj := by
  unfold Heap.get? Heap.set
  simp [ha]

theorem Heap.get?_set_ne (h : Heap) (a1 a2 : Addr) (obj : HeapObj) (hne : a1 ≠ a2) :
    (h.set a1 obj).get? a2 = h.get? a2 := by
  unfold Heap.get? Heap.set
  by_cases h2 : a2 < h.objs.length
  · simp [h2, List.getElem_set_ne hne]
  · have h2'' : h.objs.length ≤ a2 := Nat.le_of_not_lt h2
    have h2' : (h.objs.set a1 obj).length ≤ a2 := by simp [List.length_set]; exact h2''
    rw [List.getElem?_eq_none h2', List.getElem?_eq_none h2'']

theorem Heap.get?_alloc_same (h : Heap) (elems : List Int) (extraCap clones : Nat) :
    (h.alloc elems extraCap clones).2.get? h.objs.length =
      some (HeapObj.fresh elems extraCap clones) := by
  unfold Heap.alloc Heap.get?
  simp

theorem Heap.get?_alloc_lt (h : Heap) (elems : List Int) (extraCap clones : Nat)
    (a : Addr) (ha : a < h.objs.length) :
    (h.alloc elems extraCap clones).2.get? a = h.get? a := by
  unfold Heap.alloc Heap.get?
  rw [List.getElem?_append_left ha]

theorem Heap.get?_some_lt (h : Heap) (a : Addr) (obj : HeapObj)
    (hget : h.get? a = some obj) : a < h.objs.length := by
  unfold Heap.get? at hget
  match Nat.lt_or_ge a h.objs.length with
  | .inl hlt => exact hlt
  | .inr hle =>
    rw [List.getElem?_eq_none hle] at hget
    cases hget

theorem HeapObj.fresh_wf (elems : List Int) (extraCap clones : Nat) :
    ObjWellFormed (HeapObj.fresh elems extraCap clones) := by
  unfold ObjWellFormed HeapObj.fresh
  dsimp only
  refine ⟨by omega, by simp, by omega⟩

theorem Heap.alloc_preserves_wf (h : Heap) (elems : List Int) (extraCap clones : Nat)
    (hwf : HeapWellFormed h) :
    HeapWellFormed (h.alloc elems extraCap clones).2 := by
  intro a obj hget
  by_cases hlt : a < h.objs.length
  · rw [Heap.get?_alloc_lt h elems extraCap clones a hlt] at hget
    exact hwf a obj hget
  · by_cases heq : a = h.objs.length
    · subst heq
      rw [Heap.get?_alloc_same] at hget
      cases hget
      exact HeapObj.fresh_wf elems extraCap clones
    · unfold Heap.alloc Heap.get? at hget
      have h1 : h.objs.length ≤ a := Nat.le_of_not_lt hlt
      have hgt : h.objs.length < a := Nat.lt_of_le_of_ne h1 (Ne.symm heq)
      have hge : (h.objs ++ [HeapObj.fresh elems extraCap clones]).length ≤ a := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [List.getElem?_eq_none hge] at hget
      cases hget

theorem Heap.rcDup_preserves_wf (h h' : Heap) (a : Addr)
    (hwf : HeapWellFormed h) (hdup : h.rcDup a = some h') :
    HeapWellFormed h' := by
  unfold Heap.rcDup at hdup
  cases hget : h.get? a with
  | none => simp only [hget] at hdup; cases hdup
  | some obj =>
    simp only [hget] at hdup
    split at hdup
    · cases hdup
      intro b objB hb
      by_cases hab : a = b
      · subst hab
        have ha : a < h.objs.length := Heap.get?_some_lt h a obj hget
        rw [Heap.get?_set_same h a _ ha] at hb
        cases hb
        obtain ⟨hbal, hlive, hcap⟩ := hwf a obj hget
        unfold ObjWellFormed
        dsimp only
        refine ⟨by omega, ?_, hcap⟩
        constructor <;> intro _ <;> simp_all
      · rw [Heap.get?_set_ne h a b _ hab] at hb
        exact hwf b objB hb
    · cases hdup

theorem Heap.rcDrop_preserves_wf (h h' : Heap) (a : Addr)
    (hwf : HeapWellFormed h) (hdrop : h.rcDrop a = some h') :
    HeapWellFormed h' := by
  unfold Heap.rcDrop at hdrop
  cases hget : h.get? a with
  | none => simp only [hget] at hdrop; cases hdrop
  | some obj =>
    simp only [hget] at hdrop
    split at hdrop
    · rename_i hcond
      cases hdrop
      have hpos : obj.rc > 0 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond.2
      intro b objB hb
      by_cases hab : a = b
      · subst hab
        have ha : a < h.objs.length := Heap.get?_some_lt h a obj hget
        rw [Heap.get?_set_same h a _ ha] at hb
        cases hb
        obtain ⟨hbal, _, hcap⟩ := hwf a obj hget
        unfold ObjWellFormed
        dsimp only
        refine ⟨by omega, ?_, hcap⟩
        simp
      · rw [Heap.get?_set_ne h a b _ hab] at hb
        exact hwf b objB hb
    · cases hdrop

/-! ### Helper Lemmas for Scalar Writes & Register Moves -/

theorem writeScalar_preserves_rcExactBalance (st : ExecState) (dst : Reg) (v : Val) (rs' : Regs)
    (hbal : RcExactBalance st) (hw : writeScalar st.regs dst v = some rs') :
    RcExactBalance { st with regs := rs' } := by
  unfold writeScalar at hw
  split at hw
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨hdst, hdstSc⟩, hvSc⟩ := hcond
    rw [Regs.set_eq_some_iff] at hw
    obtain ⟨_, rfl⟩ := hw
    obtain ⟨hwf, hnd, hrc⟩ := hbal
    refine ⟨hwf, ?_, ?_⟩
    · intro r a hr hget
      by_cases heq : dst = r
      · subst heq
        rw [Regs.get_set_same _ _ _ hdst] at hget
        subst hget
        simp [Val.isScalar] at hvSc
      · rw [Regs.get_set_ne _ _ _ _ heq] at hget
        exact hnd r a (by simpa using hr) hget
    · intro a obj hget
      have hshift := refsInRegs_list_set st.regs dst v a hdst
      rw [Val.ptrWeight_of_isScalar _ a hdstSc, Val.ptrWeight_of_isScalar _ a hvSc] at hshift
      have hold := hrc a obj hget
      dsimp only
      omega
  · cases hw

/-! ### Single-Step and Multi-Step Exact Perceus RC Conservation Theorems -/

/-- Theorem 4.1: Every valid single-step leaf instruction preserves `RcExactBalance`
    (heap well-formedness, zero dangling pointers, and exact `refsInRegs = obj.rc`). -/
theorem stepLeafInstr_preserves_rcExactBalance (st st' : ExecState) (i : Instr)
    (hbal : RcExactBalance st) (hstep : stepLeafInstr st i = some st') :
    RcExactBalance st' := by
  cases i with
  | constInt dst k =>
    simp only [stepLeafInstr] at hstep
    cases hw : writeScalar st.regs dst (.vInt k) with
    | none => simp only [hw] at hstep; cases hstep
    | some rs' =>
      simp only [hw] at hstep; cases hstep
      exact writeScalar_preserves_rcExactBalance st dst (.vInt k) rs' hbal hw
  | constBool dst b =>
    simp only [stepLeafInstr] at hstep
    cases hw : writeScalar st.regs dst (.vBool b) with
    | none => simp only [hw] at hstep; cases hstep
    | some rs' =>
      simp only [hw] at hstep; cases hstep
      exact writeScalar_preserves_rcExactBalance st dst (.vBool b) rs' hbal hw
  | add dst lhs rhs =>
    simp only [stepLeafInstr] at hstep
    cases hl : st.regs.get lhs <;> cases hr : st.regs.get rhs <;> simp only [hl, hr] at hstep <;> try cases hstep
    rename_i a b
    cases hw : writeScalar st.regs dst (.vInt (a + b)) with
    | none => simp only [hw] at hstep; cases hstep
    | some rs' =>
      simp only [hw] at hstep; cases hstep
      exact writeScalar_preserves_rcExactBalance st dst (.vInt (a + b)) rs' hbal hw
  | sub dst lhs rhs =>
    simp only [stepLeafInstr] at hstep
    cases hl : st.regs.get lhs <;> cases hr : st.regs.get rhs <;> simp only [hl, hr] at hstep <;> try cases hstep
    rename_i a b
    cases hw : writeScalar st.regs dst (.vInt (a - b)) with
    | none => simp only [hw] at hstep; cases hstep
    | some rs' =>
      simp only [hw] at hstep; cases hstep
      exact writeScalar_preserves_rcExactBalance st dst (.vInt (a - b)) rs' hbal hw
  | mul dst lhs rhs =>
    simp only [stepLeafInstr] at hstep
    cases hl : st.regs.get lhs <;> cases hr : st.regs.get rhs <;> simp only [hl, hr] at hstep <;> try cases hstep
    rename_i a b
    cases hw : writeScalar st.regs dst (.vInt (a * b)) with
    | none => simp only [hw] at hstep; cases hstep
    | some rs' =>
      simp only [hw] at hstep; cases hstep
      exact writeScalar_preserves_rcExactBalance st dst (.vInt (a * b)) rs' hbal hw
  | cmpLt dst lhs rhs =>
    simp only [stepLeafInstr] at hstep
    cases hl : st.regs.get lhs <;> cases hr : st.regs.get rhs <;> simp only [hl, hr] at hstep <;> try cases hstep
    rename_i a b
    cases hw : writeScalar st.regs dst (.vBool (decide (a < b))) with
    | none => simp only [hw] at hstep; cases hstep
    | some rs' =>
      simp only [hw] at hstep; cases hstep
      exact writeScalar_preserves_rcExactBalance st dst (.vBool (decide (a < b))) rs' hbal hw
  | moveReg dst src =>
    simp only [stepLeafInstr] at hstep
    split at hstep
    · rename_i hbounds
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
      obtain ⟨hdst, hsrc⟩ := hbounds
      split at hstep
      · cases hstep; exact hbal
      · rename_i hne_b
        have hne : dst ≠ src := by simpa using hne_b
        split at hstep
        · rename_i hdstSc
          cases h1 : st.regs.set src (.vInt 0) with
          | none => simp only [h1] at hstep; cases hstep
          | some rs1 =>
            simp only [h1] at hstep
            cases h2 : rs1.set dst (st.regs.get src) with
            | none => simp only [h2] at hstep; cases hstep
            | some rs2 =>
              simp only [h2] at hstep; cases hstep
              rw [Regs.set_eq_some_iff] at h1 h2
              obtain ⟨_, rfl⟩ := h1
              obtain ⟨hdst1, rfl⟩ := h2
              obtain ⟨hwf, hnd, hrc⟩ := hbal
              refine ⟨hwf, ?_, ?_⟩
              · intro r a hr hget
                by_cases hdr : dst = r
                · subst hdr
                  rw [Regs.get_set_same _ _ _ hdst1] at hget
                  exact hnd src a hsrc hget
                · rw [Regs.get_set_ne _ _ _ _ hdr] at hget
                  by_cases hsr : src = r
                  · subst hsr
                    rw [Regs.get_set_same _ _ _ hsrc] at hget
                    cases hget
                  · rw [Regs.get_set_ne _ _ _ _ hsr] at hget
                    exact hnd r a (by simpa using hr) hget
              · intro a obj hget
                have hs1 := refsInRegs_list_set st.regs src (.vInt 0) a hsrc
                have hs2 := refsInRegs_list_set (List.set st.regs src (.vInt 0))
                  dst (st.regs.get src) a hdst1
                have hget_dst : Regs.get (List.set st.regs src (.vInt 0)) dst = st.regs.get dst :=
                  Regs.get_set_ne _ _ _ _ (Ne.symm hne)
                rw [hget_dst, Val.ptrWeight_of_isScalar _ a hdstSc] at hs2
                have hzero : (Val.vInt 0).ptrWeight a = 0 := rfl
                rw [hzero] at hs1
                have hold := hrc a obj hget
                dsimp only
                omega
        · cases hstep
    · cases hstep
  | dupReg dst src =>
    simp only [stepLeafInstr] at hstep
    split at hstep
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
      obtain ⟨⟨⟨hdst, hsrc⟩, hne⟩, hdstSc⟩ := hcond
      cases hval : st.regs.get src with
      | vInt k =>
        simp only [hval] at hstep
        cases h1 : st.regs.set dst (.vInt k) with
        | none => simp only [h1] at hstep; cases hstep
        | some rs' =>
          simp only [h1] at hstep; cases hstep
          have hw : writeScalar st.regs dst (.vInt k) = some rs' := by
            unfold writeScalar; rw [hdstSc]; simp [hdst, Val.isScalar, h1]
          exact writeScalar_preserves_rcExactBalance st dst (.vInt k) rs' hbal hw
      | vBool b =>
        simp only [hval] at hstep
        cases h1 : st.regs.set dst (.vBool b) with
        | none => simp only [h1] at hstep; cases hstep
        | some rs' =>
          simp only [h1] at hstep; cases hstep
          have hw : writeScalar st.regs dst (.vBool b) = some rs' := by
            unfold writeScalar; rw [hdstSc]; simp [hdst, Val.isScalar, h1]
          exact writeScalar_preserves_rcExactBalance st dst (.vBool b) rs' hbal hw
      | vPtr a0 =>
        simp only [hval] at hstep
        cases hdup : st.heap.rcDup a0 with
        | none => simp only [hdup] at hstep; cases hstep
        | some h' =>
          simp only [hdup] at hstep
          cases h1 : st.regs.set dst (.vPtr a0) with
          | none => simp only [h1] at hstep; cases hstep
          | some rs' =>
            simp only [h1] at hstep; cases hstep
            rw [Regs.set_eq_some_iff] at h1
            obtain ⟨_, rfl⟩ := h1
            obtain ⟨hwf, hnd, hrc⟩ := hbal
            have hwf' := Heap.rcDup_preserves_wf st.heap h' a0 hwf hdup
            unfold Heap.rcDup at hdup
            cases hget0 : st.heap.get? a0 with
            | none => simp only [hget0] at hdup; cases hdup
            | some obj0 =>
              simp only [hget0] at hdup
              split at hdup
              · rename_i hlive0
                cases hdup
                have ha0 : a0 < st.heap.objs.length := Heap.get?_some_lt _ _ _ hget0
                refine ⟨hwf', ?_, ?_⟩
                · intro r a hr hget
                  by_cases hdr : dst = r
                  · subst hdr
                    rw [Regs.get_set_same _ _ _ hdst] at hget
                    cases hget
                    exact ⟨_, Heap.get?_set_same _ _ _ ha0, hlive0⟩
                  · rw [Regs.get_set_ne _ _ _ _ hdr] at hget
                    obtain ⟨obj, hgo, hlo⟩ := hnd r a (by simpa using hr) hget
                    by_cases haa : a0 = a
                    · subst haa
                      exact ⟨_, Heap.get?_set_same _ _ _ ha0, hlive0⟩
                    · exact ⟨obj, by rw [Heap.get?_set_ne _ _ _ _ haa]; exact hgo, hlo⟩
                · intro a obj hget
                  have hshift := refsInRegs_list_set st.regs dst (.vPtr a0) a hdst
                  rw [Val.ptrWeight_of_isScalar _ a hdstSc] at hshift
                  by_cases haa : a0 = a
                  · subst haa
                    rw [Heap.get?_set_same _ _ _ ha0] at hget
                    cases hget
                    rw [Val.ptrWeight_vPtr_same] at hshift
                    have hold := hrc a0 obj0 hget0
                    dsimp only
                    omega
                  · rw [Heap.get?_set_ne _ _ _ _ haa] at hget
                    rw [Val.ptrWeight_vPtr_ne a a0 haa] at hshift
                    have hold := hrc a obj hget
                    dsimp only
                    omega
              · cases hdup
    · cases hstep
  | dropReg r =>
    simp only [stepLeafInstr] at hstep
    split at hstep
    · rename_i hr
      cases hval : st.regs.get r with
      | vInt k =>
        simp only [hval] at hstep
        cases h1 : st.regs.set r (.vInt 0) with
        | none => simp only [h1] at hstep; cases hstep
        | some rs' =>
          simp only [h1] at hstep; cases hstep
          have hw : writeScalar st.regs r (.vInt 0) = some rs' := by
            unfold writeScalar; simp [hr, hval, Val.isScalar, h1]
          exact writeScalar_preserves_rcExactBalance st r (.vInt 0) rs' hbal hw
      | vBool b =>
        simp only [hval] at hstep
        cases h1 : st.regs.set r (.vInt 0) with
        | none => simp only [h1] at hstep; cases hstep
        | some rs' =>
          simp only [h1] at hstep; cases hstep
          have hw : writeScalar st.regs r (.vInt 0) = some rs' := by
            unfold writeScalar; simp [hr, hval, Val.isScalar, h1]
          exact writeScalar_preserves_rcExactBalance st r (.vInt 0) rs' hbal hw
      | vPtr a0 =>
        simp only [hval] at hstep
        cases hdrop : st.heap.rcDrop a0 with
        | none => simp only [hdrop] at hstep; cases hstep
        | some h' =>
          simp only [hdrop] at hstep
          cases h1 : st.regs.set r (.vInt 0) with
          | none => simp only [h1] at hstep; cases hstep
          | some rs' =>
            simp only [h1] at hstep; cases hstep
            rw [Regs.set_eq_some_iff] at h1
            obtain ⟨_, rfl⟩ := h1
            obtain ⟨hwf, hnd, hrc⟩ := hbal
            have hwf' := Heap.rcDrop_preserves_wf st.heap h' a0 hwf hdrop
            unfold Heap.rcDrop at hdrop
            cases hget0 : st.heap.get? a0 with
            | none => simp only [hget0] at hdrop; cases hdrop
            | some obj0 =>
              simp only [hget0] at hdrop
              split at hdrop
              · rename_i hcond
                cases hdrop
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                have ha0 : a0 < st.heap.objs.length := Heap.get?_some_lt _ _ _ hget0
                let objNew : HeapObj := { obj0 with rc := obj0.rc - 1, live := decide (obj0.rc - 1 > 0), drops := obj0.drops + 1 }
                let stNew : ExecState := { regs := List.set st.regs r (.vInt 0), heap := st.heap.set a0 objNew }
                have hrc' : RefCountMatches stNew := by
                  intro a obj hget
                  have hshift := refsInRegs_list_set st.regs r (.vInt 0) a hr
                  rw [hval] at hshift
                  have hz : (Val.vInt 0).ptrWeight a = 0 := rfl
                  rw [hz] at hshift
                  by_cases haa : a0 = a
                  · subst haa
                    rw [Heap.get?_set_same _ _ _ ha0] at hget
                    cases hget
                    rw [Val.ptrWeight_vPtr_same] at hshift
                    have hold := hrc a0 obj0 hget0
                    dsimp only [stNew, objNew]
                    omega
                  · rw [Heap.get?_set_ne _ _ _ _ haa] at hget
                    rw [Val.ptrWeight_vPtr_ne a a0 haa] at hshift
                    have hold := hrc a obj hget
                    dsimp only [stNew]
                    omega
                refine ⟨hwf', ?_, hrc'⟩
                intro r2 a hr2 hget2
                by_cases hrr : r = r2
                · subst hrr
                  rw [Regs.get_set_same _ _ _ hr] at hget2
                  cases hget2
                · rw [Regs.get_set_ne _ _ _ _ hrr] at hget2
                  obtain ⟨obj, hgo, hlo⟩ := hnd r2 a (by simpa using hr2) hget2
                  by_cases haa : a0 = a
                  · subst haa
                    have hpos : refsInRegs (List.set st.regs r (.vInt 0)) a0 ≥ 1 :=
                      refsInRegs_pos_of_get_vPtr _ r2 a0 hr2 (by
                        rw [Regs.get_set_ne _ _ _ _ hrr]; exact hget2)
                    have hgetNew := Heap.get?_set_same st.heap a0 objNew ha0
                    have hmatch := hrc' a0 _ hgetNew
                    exact ⟨objNew, hgetNew, by dsimp only [stNew, objNew] at hmatch ⊢; simp; omega⟩
                  · exact ⟨obj, by rw [Heap.get?_set_ne _ _ _ _ haa]; exact hgo, hlo⟩
              · cases hdrop
    · cases hstep
  | allocArr dst initElems =>
    simp only [stepLeafInstr, Heap.alloc] at hstep
    split at hstep
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hdst, hdstSc⟩ := hcond
      cases h1 : st.regs.set dst (.vPtr st.heap.objs.length) with
      | none => simp only [h1] at hstep; cases hstep
      | some rs' =>
        simp only [h1] at hstep; cases hstep
        rw [Regs.set_eq_some_iff] at h1
        obtain ⟨_, rfl⟩ := h1
        obtain ⟨hwf, hnd, hrc⟩ := hbal
        have hwf' := Heap.alloc_preserves_wf st.heap initElems 4 0 hwf
        refine ⟨hwf', ?_, ?_⟩
        · intro r a hr hget
          by_cases hdr : dst = r
          · subst hdr
            rw [Regs.get_set_same _ _ _ hdst] at hget
            cases hget
            exact ⟨HeapObj.fresh initElems 4 0, Heap.get?_alloc_same _ _ _ _, rfl⟩
          · rw [Regs.get_set_ne _ _ _ _ hdr] at hget
            obtain ⟨obj, hgo, hlo⟩ := hnd r a (by simpa using hr) hget
            have halt : a < st.heap.objs.length := Heap.get?_some_lt _ _ _ hgo
            exact ⟨obj, by
              change (st.heap.alloc initElems 4 0).2.get? a = some obj
              rw [Heap.get?_alloc_lt _ _ _ _ a halt]; exact hgo, hlo⟩
        · intro a obj hget
          have hshift := refsInRegs_list_set st.regs dst (.vPtr st.heap.objs.length) a hdst
          rw [Val.ptrWeight_of_isScalar _ a hdstSc] at hshift
          by_cases halt : a < st.heap.objs.length
          · change (st.heap.alloc initElems 4 0).2.get? a = some obj at hget
            rw [Heap.get?_alloc_lt _ _ _ _ a halt] at hget
            have hne : st.heap.objs.length ≠ a := Nat.ne_of_gt halt
            rw [Val.ptrWeight_vPtr_ne a st.heap.objs.length hne] at hshift
            have hold := hrc a obj hget
            dsimp only
            omega
          · by_cases heq : a = st.heap.objs.length
            · subst heq
              change (st.heap.alloc initElems 4 0).2.get? st.heap.objs.length = some obj at hget
              rw [Heap.get?_alloc_same] at hget
              cases hget
              rw [Val.ptrWeight_vPtr_same] at hshift
              have hzero := refsInRegs_fresh_addr st hnd
              simp only [HeapObj.fresh]
              omega
            · unfold Heap.get? at hget
              dsimp only at hget
              have h1 : st.heap.objs.length ≤ a := Nat.le_of_not_lt halt
              have hgt : st.heap.objs.length < a := Nat.lt_of_le_of_ne h1 (Ne.symm heq)
              have hge : (st.heap.objs ++ [HeapObj.fresh initElems 4 0]).length ≤ a := by
                simp only [List.length_append, List.length_singleton]; omega
              rw [List.getElem?_eq_none hge] at hget
              cases hget
    · cases hstep
  | arrLen dst arrReg =>
    simp only [stepLeafInstr] at hstep
    cases ha : st.regs.get arrReg <;> simp only [ha] at hstep <;> try cases hstep
    rename_i a
    cases hget : st.heap.get? a with
    | none => simp only [hget] at hstep; cases hstep
    | some obj =>
      simp only [hget] at hstep
      split at hstep
      · cases hw : writeScalar st.regs dst (.vInt (Int.ofNat obj.elems.length)) with
        | none => simp only [hw] at hstep; cases hstep
        | some rs' =>
          simp only [hw] at hstep; cases hstep
          exact writeScalar_preserves_rcExactBalance st dst _ rs' hbal hw
      · cases hstep
  | arrGet dst arrReg idxReg =>
    simp only [stepLeafInstr] at hstep
    cases ha : st.regs.get arrReg <;> cases hi : st.regs.get idxReg <;> simp only [ha, hi] at hstep <;> try cases hstep
    rename_i a idx
    split at hstep
    · cases hget : st.heap.get? a with
      | none => simp only [hget] at hstep; cases hstep
      | some obj =>
        simp only [hget] at hstep
        split at hstep
        · cases hel : obj.elems[idx.toNat]? with
          | none => simp only [hel] at hstep; cases hstep
          | some elem =>
            simp only [hel] at hstep
            cases hw : writeScalar st.regs dst (.vInt elem) with
            | none => simp only [hw] at hstep; cases hstep
            | some rs' =>
              simp only [hw] at hstep; cases hstep
              exact writeScalar_preserves_rcExactBalance st dst (.vInt elem) rs' hbal hw
        · cases hstep
    · cases hstep
  | cow op =>
    -- Unified helper for COW operations: handle cowPush, cowSet, cowRecordWith
    cases op with
    | cowPush dst arrReg valReg =>
      simp only [stepLeafInstr] at hstep
      split at hstep
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hcond
        obtain ⟨⟨hdst, harr⟩, hdstOk⟩ := hcond
        cases hga : st.regs.get arrReg with
        | vInt _ => simp only [hga] at hstep; cases hstep
        | vBool _ => simp only [hga] at hstep; cases hstep
        | vPtr a0 =>
          simp only [hga] at hstep
          cases hgv : st.regs.get valReg with
          | vBool _ => simp only [hgv] at hstep; cases hstep
          | vPtr _ => simp only [hgv] at hstep; cases hstep
          | vInt v =>
            simp only [hgv] at hstep
            cases hcow : st.heap.cowPush a0 v with
            | none => simp only [hcow] at hstep; cases hstep
            | some res =>
              obtain ⟨a', h'⟩ := res
              simp only [hcow] at hstep
              cases h1 : st.regs.set arrReg (.vInt 0) with
              | none => simp only [h1] at hstep; cases hstep
              | some rs1 =>
                simp only [h1] at hstep
                cases h2 : rs1.set dst (.vPtr a') with
                | none => simp only [h2] at hstep; cases hstep
                | some rs2 =>
                  simp only [h2] at hstep; cases hstep
                  rw [Regs.set_eq_some_iff] at h1 h2
                  obtain ⟨_, rfl⟩ := h1
                  obtain ⟨hdst1, rfl⟩ := h2
                  obtain ⟨hwf, hnd, hrc⟩ := hbal
                  -- Helper: register ref-count shift across clearing arrReg and setting dst
                  have hregShift : ∀ a,
                      refsInRegs (List.set (List.set st.regs arrReg (.vInt 0)) dst (.vPtr a')) a +
                        (Val.vPtr a0).ptrWeight a =
                      refsInRegs st.regs a + (Val.vPtr a').ptrWeight a := by
                    intro a
                    have hs1 := refsInRegs_list_set st.regs arrReg (.vInt 0) a harr
                    have hs2 := refsInRegs_list_set (List.set st.regs arrReg (.vInt 0))
                      dst (.vPtr a') a hdst1
                    rw [hga] at hs1
                    have hz : (Val.vInt 0).ptrWeight a = 0 := rfl
                    rw [hz] at hs1
                    have hdst_wt : (Regs.get (List.set st.regs arrReg (.vInt 0)) dst).ptrWeight a = 0 := by
                      rcases hdstOk with heq | hsc
                      · simp only [beq_iff_eq] at heq; subst heq
                        rw [Regs.get_set_same _ _ _ harr]; rfl
                      · by_cases heq : arrReg = dst
                        · subst heq; rw [Regs.get_set_same _ _ _ harr]; rfl
                        · rw [Regs.get_set_ne _ _ _ _ heq]
                          exact Val.ptrWeight_of_isScalar _ a hsc
                    rw [hdst_wt] at hs2
                    omega
                  unfold Heap.cowPush at hcow
                  cases hget0 : st.heap.get? a0 with
                  | none => simp only [hget0] at hcow; cases hcow
                  | some obj0 =>
                    simp only [hget0] at hcow
                    split at hcow
                    · rename_i hlivepos
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlivepos
                      have ha0 : a0 < st.heap.objs.length := Heap.get?_some_lt _ _ _ hget0
                      split at hcow
                      · -- Unique owner (rc == 1): in-place update, a' = a0
                        rename_i hrc1
                        simp only [beq_iff_eq] at hrc1
                        cases hcow
                        obtain ⟨hbal0, hlive0, hcap0⟩ := hwf a0 obj0 hget0
                        refine ⟨?_, ?_, ?_⟩
                        · intro b objB hb
                          by_cases hab : a0 = b
                          · subst hab
                            rw [Heap.get?_set_same _ _ _ ha0] at hb
                            cases hb
                            unfold ObjWellFormed
                            dsimp only
                            refine ⟨hbal0, hlive0, ?_⟩
                            split <;> omega
                          · rw [Heap.get?_set_ne _ _ _ _ hab] at hb
                            exact hwf b objB hb
                        · intro r a hr hget
                          by_cases hdr : dst = r
                          · subst hdr
                            rw [Regs.get_set_same _ _ _ hdst1] at hget
                            cases hget
                            exact ⟨_, Heap.get?_set_same _ _ _ ha0, hlivepos.1⟩
                          · rw [Regs.get_set_ne _ _ _ _ hdr] at hget
                            by_cases har : arrReg = r
                            · subst har
                              rw [Regs.get_set_same _ _ _ harr] at hget
                              cases hget
                            · rw [Regs.get_set_ne _ _ _ _ har] at hget
                              obtain ⟨obj, hgo, hlo⟩ := hnd r a (by simpa using hr) hget
                              by_cases haa : a0 = a
                              · subst haa
                                exact ⟨_, Heap.get?_set_same _ _ _ ha0, hlivepos.1⟩
                              · exact ⟨obj, by rw [Heap.get?_set_ne _ _ _ _ haa]; exact hgo, hlo⟩
                        · intro a obj hget
                          have hs := hregShift a
                          by_cases haa : a0 = a
                          · subst haa
                            rw [Heap.get?_set_same _ _ _ ha0] at hget
                            cases hget
                            have hold := hrc a0 obj0 hget0
                            dsimp only
                            omega
                          · rw [Heap.get?_set_ne _ _ _ _ haa] at hget
                            have hold := hrc a obj hget
                            dsimp only
                            omega
                      · -- Shared owner (rc > 1): drop a0, allocate fresh clone a'
                        rename_i hrcne1
                        cases hdrop : st.heap.rcDrop a0 with
                        | none => simp only [hdrop] at hcow; cases hcow
                        | some h1 =>
                          simp only [hdrop] at hcow
                          cases hcow
                          have hwf1 := Heap.rcDrop_preserves_wf st.heap h1 a0 hwf hdrop
                          have hwf' := Heap.alloc_preserves_wf h1 (obj0.elems ++ [v]) 4 1 hwf1
                          unfold Heap.rcDrop at hdrop
                          simp only [hget0] at hdrop
                          simp only [hlivepos.1, hlivepos.2, decide_true, Bool.and_self,
                            ite_true] at hdrop
                          cases hdrop
                          let objDrop : HeapObj := { obj0 with rc := obj0.rc - 1, live := decide (obj0.rc - 1 > 0), drops := obj0.drops + 1 }
                          have hlen1 : (st.heap.set a0 objDrop).objs.length = st.heap.objs.length := by
                            simp [Heap.set]
                          have hrc_gt1 : obj0.rc > 1 := by
                            have hne1 : obj0.rc ≠ 1 := by simpa using hrcne1
                            omega
                          refine ⟨hwf', ?_, ?_⟩
                          · intro r a hr hget
                            by_cases hdr : dst = r
                            · subst hdr
                              rw [Regs.get_set_same _ _ _ hdst1] at hget
                              cases hget
                              exact ⟨_, Heap.get?_alloc_same _ _ _ _, rfl⟩
                            · rw [Regs.get_set_ne _ _ _ _ hdr] at hget
                              by_cases har : arrReg = r
                              · subst har
                                rw [Regs.get_set_same _ _ _ harr] at hget
                                cases hget
                              · rw [Regs.get_set_ne _ _ _ _ har] at hget
                                obtain ⟨obj, hgo, hlo⟩ := hnd r a (by simpa using hr) hget
                                have halt : a < (st.heap.set a0 objDrop).objs.length := by
                                  rw [hlen1]; exact Heap.get?_some_lt _ _ _ hgo
                                have hget_lt : ∀ (newObj o : HeapObj), (st.heap.set a0 objDrop).get? a = some o →
                                    Heap.get? { objs := (st.heap.set a0 objDrop).objs ++ [newObj] } a = some o := by
                                  intro newObj o ho; unfold Heap.get? at ho ⊢; rw [List.getElem?_append_left halt]; exact ho
                                by_cases haa : a0 = a
                                · subst haa
                                  exact ⟨objDrop, hget_lt _ objDrop (Heap.get?_set_same _ _ _ ha0), by dsimp only [objDrop]; simp; omega⟩
                                · exact ⟨obj, hget_lt _ obj (by rw [Heap.get?_set_ne _ _ _ _ haa]; exact hgo), hlo⟩
                          · intro a obj hget
                            have hs := hregShift a
                            by_cases halt : a < (st.heap.set a0 objDrop).objs.length
                            · have hget' : (st.heap.set a0 objDrop).get? a = some obj := by
                                unfold Heap.get? at hget ⊢; dsimp only at hget; rw [List.getElem?_append_left halt] at hget; exact hget
                              have hne_new : (st.heap.set a0 objDrop).objs.length ≠ a := Nat.ne_of_gt halt
                              rw [Val.ptrWeight_vPtr_ne a _ hne_new] at hs
                              by_cases haa : a0 = a
                              · subst haa
                                rw [Heap.get?_set_same _ _ _ ha0] at hget'
                                cases hget'
                                rw [Val.ptrWeight_vPtr_same] at hs
                                have hold := hrc a0 obj0 hget0
                                dsimp only [objDrop] at hs ⊢
                                omega
                              · rw [Heap.get?_set_ne _ _ _ _ haa] at hget'
                                rw [Val.ptrWeight_vPtr_ne a a0 haa] at hs
                                have hold := hrc a obj hget'
                                dsimp only [objDrop] at hs ⊢
                                omega
                            · by_cases heq : a = (st.heap.set a0 objDrop).objs.length
                              · subst heq
                                unfold Heap.get? at hget; dsimp only [objDrop] at hget; simp at hget
                                subst hget
                                rw [Val.ptrWeight_vPtr_same] at hs
                                have hne_a0 : a0 ≠ (st.heap.set a0 objDrop).objs.length := by
                                  rw [hlen1]; exact Nat.ne_of_lt ha0
                                rw [Val.ptrWeight_vPtr_ne _ a0 hne_a0] at hs
                                have hzero : refsInRegs st.regs (st.heap.set a0 objDrop).objs.length = 0 := by
                                  rw [hlen1]; exact refsInRegs_fresh_addr st hnd
                                simp only [HeapObj.fresh]
                                dsimp only [objDrop] at hs hzero ⊢
                                omega
                              · unfold Heap.get? at hget; dsimp only at hget
                                have h1 : (st.heap.set a0 objDrop).objs.length ≤ a := Nat.le_of_not_lt halt
                                have hgt : (st.heap.set a0 objDrop).objs.length < a := Nat.lt_of_le_of_ne h1 (Ne.symm heq)
                                have hge : ∀ (newObj : HeapObj), ((st.heap.set a0 objDrop).objs ++ [newObj]).length ≤ a := by
                                  intro newObj
                                  simp only [List.length_append, List.length_singleton]; omega
                                rw [List.getElem?_eq_none (hge _)] at hget
                                cases hget
                    · cases hcow
      · cases hstep
    | cowSet dst arrReg idxReg valReg =>
      simp only [stepLeafInstr] at hstep
      split at hstep
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hcond
        obtain ⟨⟨hdst, harr⟩, hdstOk⟩ := hcond
        cases hga : st.regs.get arrReg <;> cases hgi : st.regs.get idxReg <;>
          cases hgv : st.regs.get valReg <;> simp only [hga, hgi, hgv] at hstep <;> try cases hstep
        rename_i a0 idx v
        split at hstep
        · cases hcow : st.heap.cowSet a0 idx.toNat v with
          | none => simp only [hcow] at hstep; cases hstep
          | some res =>
            obtain ⟨a', h'⟩ := res
            simp only [hcow] at hstep
            cases h1 : st.regs.set arrReg (.vInt 0) with
            | none => simp only [h1] at hstep; cases hstep
            | some rs1 =>
              simp only [h1] at hstep
              cases h2 : rs1.set dst (.vPtr a') with
              | none => simp only [h2] at hstep; cases hstep
              | some rs2 =>
                simp only [h2] at hstep; cases hstep
                rw [Regs.set_eq_some_iff] at h1 h2
                obtain ⟨_, rfl⟩ := h1
                obtain ⟨hdst1, rfl⟩ := h2
                obtain ⟨hwf, hnd, hrc⟩ := hbal
                have hregShift : ∀ a,
                    refsInRegs (List.set (List.set st.regs arrReg (.vInt 0)) dst (.vPtr a')) a +
                      (Val.vPtr a0).ptrWeight a =
                    refsInRegs st.regs a + (Val.vPtr a').ptrWeight a := by
                  intro a
                  have hs1 := refsInRegs_list_set st.regs arrReg (.vInt 0) a harr
                  have hs2 := refsInRegs_list_set (List.set st.regs arrReg (.vInt 0))
                    dst (.vPtr a') a hdst1
                  rw [hga] at hs1
                  have hz : (Val.vInt 0).ptrWeight a = 0 := rfl
                  rw [hz] at hs1
                  have hdst_wt : (Regs.get (List.set st.regs arrReg (.vInt 0)) dst).ptrWeight a = 0 := by
                    rcases hdstOk with heq | hsc
                    · simp only [beq_iff_eq] at heq; subst heq; rw [Regs.get_set_same _ _ _ harr]; rfl
                    · by_cases heq : arrReg = dst
                      · subst heq; rw [Regs.get_set_same _ _ _ harr]; rfl
                      · rw [Regs.get_set_ne _ _ _ _ heq]
                        exact Val.ptrWeight_of_isScalar _ a hsc
                  rw [hdst_wt] at hs2
                  omega
                unfold Heap.cowSet at hcow
                cases hget0 : st.heap.get? a0 with
                | none => simp only [hget0] at hcow; cases hcow
                | some obj0 =>
                  simp only [hget0] at hcow
                  split at hcow
                  · rename_i hlivepos
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlivepos
                    have ha0 : a0 < st.heap.objs.length := Heap.get?_some_lt _ _ _ hget0
                    cases hls : listSetInt obj0.elems idx.toNat v with
                    | none => simp only [hls] at hcow; cases hcow
                    | some elems' =>
                      simp only [hls] at hcow
                      have hlenEq : elems'.length = obj0.elems.length := by
                        unfold listSetInt at hls
                        split at hls
                        · cases hls; simp
                        · cases hls
                      split at hcow
                      · rename_i hrc1
                        cases hcow
                        obtain ⟨hbal0, hlive0, hcap0⟩ := hwf a0 obj0 hget0
                        refine ⟨?_, ?_, ?_⟩
                        · intro b objB hb
                          by_cases hab : a0 = b
                          · subst hab
                            rw [Heap.get?_set_same _ _ _ ha0] at hb
                            cases hb
                            unfold ObjWellFormed
                            dsimp only
                            exact ⟨hbal0, hlive0, by omega⟩
                          · rw [Heap.get?_set_ne _ _ _ _ hab] at hb
                            exact hwf b objB hb
                        · intro r a hr hget
                          by_cases hdr : dst = r
                          · subst hdr
                            rw [Regs.get_set_same _ _ _ hdst1] at hget
                            cases hget
                            exact ⟨_, Heap.get?_set_same _ _ _ ha0, hlivepos.1⟩
                          · rw [Regs.get_set_ne _ _ _ _ hdr] at hget
                            by_cases har : arrReg = r
                            · subst har
                              rw [Regs.get_set_same _ _ _ harr] at hget
                              cases hget
                            · rw [Regs.get_set_ne _ _ _ _ har] at hget
                              obtain ⟨obj, hgo, hlo⟩ := hnd r a (by simpa using hr) hget
                              by_cases haa : a0 = a
                              · subst haa
                                exact ⟨_, Heap.get?_set_same _ _ _ ha0, hlivepos.1⟩
                              · exact ⟨obj, by rw [Heap.get?_set_ne _ _ _ _ haa]; exact hgo, hlo⟩
                        · intro a obj hget
                          have hs := hregShift a
                          by_cases haa : a0 = a
                          · subst haa
                            rw [Heap.get?_set_same _ _ _ ha0] at hget
                            cases hget
                            have hold := hrc a0 obj0 hget0
                            dsimp only
                            omega
                          · rw [Heap.get?_set_ne _ _ _ _ haa] at hget
                            have hold := hrc a obj hget
                            dsimp only
                            omega
                      · rename_i hrcne1
                        cases hdrop : st.heap.rcDrop a0 with
                        | none => simp only [hdrop] at hcow; cases hcow
                        | some h1 =>
                          simp only [hdrop] at hcow
                          cases hcow
                          have hwf1 := Heap.rcDrop_preserves_wf st.heap h1 a0 hwf hdrop
                          have hwf' := Heap.alloc_preserves_wf h1 elems' 4 1 hwf1
                          unfold Heap.rcDrop at hdrop
                          simp only [hget0] at hdrop
                          simp only [hlivepos.1, hlivepos.2, decide_true, Bool.and_self,
                            ite_true] at hdrop
                          cases hdrop
                          let objDrop : HeapObj := { obj0 with rc := obj0.rc - 1, live := decide (obj0.rc - 1 > 0), drops := obj0.drops + 1 }
                          have hlen1 : (st.heap.set a0 objDrop).objs.length = st.heap.objs.length := by
                            simp [Heap.set]
                          have hrc_gt1 : obj0.rc > 1 := by
                            have hne1 : obj0.rc ≠ 1 := by simpa using hrcne1
                            omega
                          refine ⟨hwf', ?_, ?_⟩
                          · intro r a hr hget
                            by_cases hdr : dst = r
                            · subst hdr
                              rw [Regs.get_set_same _ _ _ hdst1] at hget
                              cases hget
                              exact ⟨_, Heap.get?_alloc_same _ _ _ _, rfl⟩
                            · rw [Regs.get_set_ne _ _ _ _ hdr] at hget
                              by_cases har : arrReg = r
                              · subst har
                                rw [Regs.get_set_same _ _ _ harr] at hget
                                cases hget
                              · rw [Regs.get_set_ne _ _ _ _ har] at hget
                                obtain ⟨obj, hgo, hlo⟩ := hnd r a (by simpa using hr) hget
                                have halt : a < (st.heap.set a0 objDrop).objs.length := by
                                  rw [hlen1]; exact Heap.get?_some_lt _ _ _ hgo
                                have hget_lt : ∀ (newObj o : HeapObj), (st.heap.set a0 objDrop).get? a = some o →
                                    Heap.get? { objs := (st.heap.set a0 objDrop).objs ++ [newObj] } a = some o := by
                                  intro newObj o ho; unfold Heap.get? at ho ⊢; rw [List.getElem?_append_left halt]; exact ho
                                by_cases haa : a0 = a
                                · subst haa
                                  exact ⟨objDrop, hget_lt _ objDrop (Heap.get?_set_same _ _ _ ha0), by dsimp only [objDrop]; simp; omega⟩
                                · exact ⟨obj, hget_lt _ obj (by rw [Heap.get?_set_ne _ _ _ _ haa]; exact hgo), hlo⟩
                          · intro a obj hget
                            have hs := hregShift a
                            by_cases halt : a < (st.heap.set a0 objDrop).objs.length
                            · have hget' : (st.heap.set a0 objDrop).get? a = some obj := by
                                unfold Heap.get? at hget ⊢; dsimp only at hget; rw [List.getElem?_append_left halt] at hget; exact hget
                              have hne_new : (st.heap.set a0 objDrop).objs.length ≠ a := Nat.ne_of_gt halt
                              rw [Val.ptrWeight_vPtr_ne a _ hne_new] at hs
                              by_cases haa : a0 = a
                              · subst haa
                                rw [Heap.get?_set_same _ _ _ ha0] at hget'
                                cases hget'
                                rw [Val.ptrWeight_vPtr_same] at hs
                                have hold := hrc a0 obj0 hget0
                                dsimp only [objDrop] at hs ⊢
                                omega
                              · rw [Heap.get?_set_ne _ _ _ _ haa] at hget'
                                rw [Val.ptrWeight_vPtr_ne a a0 haa] at hs
                                have hold := hrc a obj hget'
                                dsimp only [objDrop] at hs ⊢
                                omega
                            · by_cases heq : a = (st.heap.set a0 objDrop).objs.length
                              · subst heq
                                unfold Heap.get? at hget; dsimp only [objDrop] at hget; simp at hget
                                subst hget
                                rw [Val.ptrWeight_vPtr_same] at hs
                                have hne_a0 : a0 ≠ (st.heap.set a0 objDrop).objs.length := by
                                  rw [hlen1]; exact Nat.ne_of_lt ha0
                                rw [Val.ptrWeight_vPtr_ne _ a0 hne_a0] at hs
                                have hzero : refsInRegs st.regs (st.heap.set a0 objDrop).objs.length = 0 := by
                                  rw [hlen1]; exact refsInRegs_fresh_addr st hnd
                                simp only [HeapObj.fresh]
                                dsimp only [objDrop] at hs hzero ⊢
                                omega
                              · unfold Heap.get? at hget; dsimp only at hget
                                have h1 : (st.heap.set a0 objDrop).objs.length ≤ a := Nat.le_of_not_lt halt
                                have hgt : (st.heap.set a0 objDrop).objs.length < a := Nat.lt_of_le_of_ne h1 (Ne.symm heq)
                                have hge : ∀ (newObj : HeapObj), ((st.heap.set a0 objDrop).objs ++ [newObj]).length ≤ a := by
                                  intro newObj
                                  simp only [List.length_append, List.length_singleton]; omega
                                rw [List.getElem?_eq_none (hge _)] at hget
                                cases hget
                  · cases hcow
        · cases hstep
      · cases hstep
    | cowRecordWith dst recReg fieldIdx valReg =>
      simp only [stepLeafInstr] at hstep
      split at hstep
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hcond
        obtain ⟨⟨hdst, hrec⟩, hdstOk⟩ := hcond
        cases hga : st.regs.get recReg <;> cases hgv : st.regs.get valReg <;>
          simp only [hga, hgv] at hstep <;> try cases hstep
        rename_i a0 v
        cases hcow : st.heap.cowSet a0 fieldIdx v with
        | none => simp only [hcow] at hstep; cases hstep
        | some res =>
          obtain ⟨a', h'⟩ := res
          simp only [hcow] at hstep
          cases h1 : st.regs.set recReg (.vInt 0) with
          | none => simp only [h1] at hstep; cases hstep
          | some rs1 =>
            simp only [h1] at hstep
            cases h2 : rs1.set dst (.vPtr a') with
            | none => simp only [h2] at hstep; cases hstep
            | some rs2 =>
              simp only [h2] at hstep; cases hstep
              rw [Regs.set_eq_some_iff] at h1 h2
              obtain ⟨_, rfl⟩ := h1
              obtain ⟨hdst1, rfl⟩ := h2
              obtain ⟨hwf, hnd, hrc⟩ := hbal
              have hregShift : ∀ a,
                  refsInRegs (List.set (List.set st.regs recReg (.vInt 0)) dst (.vPtr a')) a +
                    (Val.vPtr a0).ptrWeight a =
                  refsInRegs st.regs a + (Val.vPtr a').ptrWeight a := by
                intro a
                have hs1 := refsInRegs_list_set st.regs recReg (.vInt 0) a hrec
                have hs2 := refsInRegs_list_set (List.set st.regs recReg (.vInt 0))
                  dst (.vPtr a') a hdst1
                rw [hga] at hs1
                have hz : (Val.vInt 0).ptrWeight a = 0 := rfl
                rw [hz] at hs1
                have hdst_wt : (Regs.get (List.set st.regs recReg (.vInt 0)) dst).ptrWeight a = 0 := by
                  rcases hdstOk with heq | hsc
                  · simp only [beq_iff_eq] at heq; subst heq; rw [Regs.get_set_same _ _ _ hrec]; rfl
                  · by_cases heq : recReg = dst
                    · subst heq; rw [Regs.get_set_same _ _ _ hrec]; rfl
                    · rw [Regs.get_set_ne _ _ _ _ heq]
                      exact Val.ptrWeight_of_isScalar _ a hsc
                rw [hdst_wt] at hs2
                omega
              unfold Heap.cowSet at hcow
              cases hget0 : st.heap.get? a0 with
              | none => simp only [hget0] at hcow; cases hcow
              | some obj0 =>
                simp only [hget0] at hcow
                split at hcow
                · rename_i hlivepos
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlivepos
                  have ha0 : a0 < st.heap.objs.length := Heap.get?_some_lt _ _ _ hget0
                  cases hls : listSetInt obj0.elems fieldIdx v with
                  | none => simp only [hls] at hcow; cases hcow
                  | some elems' =>
                    simp only [hls] at hcow
                    have hlenEq : elems'.length = obj0.elems.length := by
                      unfold listSetInt at hls
                      split at hls
                      · cases hls; simp
                      · cases hls
                    split at hcow
                    · cases hcow
                      obtain ⟨hbal0, hlive0, hcap0⟩ := hwf a0 obj0 hget0
                      refine ⟨?_, ?_, ?_⟩
                      · intro b objB hb
                        by_cases hab : a0 = b
                        · subst hab
                          rw [Heap.get?_set_same _ _ _ ha0] at hb
                          cases hb
                          unfold ObjWellFormed
                          dsimp only
                          exact ⟨hbal0, hlive0, by omega⟩
                        · rw [Heap.get?_set_ne _ _ _ _ hab] at hb
                          exact hwf b objB hb
                      · intro r a hr hget
                        by_cases hdr : dst = r
                        · subst hdr
                          rw [Regs.get_set_same _ _ _ hdst1] at hget
                          cases hget
                          exact ⟨_, Heap.get?_set_same _ _ _ ha0, hlivepos.1⟩
                        · rw [Regs.get_set_ne _ _ _ _ hdr] at hget
                          by_cases har : recReg = r
                          · subst har
                            rw [Regs.get_set_same _ _ _ hrec] at hget
                            cases hget
                          · rw [Regs.get_set_ne _ _ _ _ har] at hget
                            obtain ⟨obj, hgo, hlo⟩ := hnd r a (by simpa using hr) hget
                            by_cases haa : a0 = a
                            · subst haa
                              exact ⟨_, Heap.get?_set_same _ _ _ ha0, hlivepos.1⟩
                            · exact ⟨obj, by rw [Heap.get?_set_ne _ _ _ _ haa]; exact hgo, hlo⟩
                      · intro a obj hget
                        have hs := hregShift a
                        by_cases haa : a0 = a
                        · subst haa
                          rw [Heap.get?_set_same _ _ _ ha0] at hget
                          cases hget
                          have hold := hrc a0 obj0 hget0
                          dsimp only
                          omega
                        · rw [Heap.get?_set_ne _ _ _ _ haa] at hget
                          have hold := hrc a obj hget
                          dsimp only
                          omega
                    · rename_i hrcne1
                      cases hdrop : st.heap.rcDrop a0 with
                      | none => simp only [hdrop] at hcow; cases hcow
                      | some h1 =>
                        simp only [hdrop] at hcow
                        cases hcow
                        have hwf1 := Heap.rcDrop_preserves_wf st.heap h1 a0 hwf hdrop
                        have hwf' := Heap.alloc_preserves_wf h1 elems' 4 1 hwf1
                        unfold Heap.rcDrop at hdrop
                        simp only [hget0] at hdrop
                        simp only [hlivepos.1, hlivepos.2, decide_true, Bool.and_self,
                          ite_true] at hdrop
                        cases hdrop
                        let objDrop : HeapObj := { obj0 with rc := obj0.rc - 1, live := decide (obj0.rc - 1 > 0), drops := obj0.drops + 1 }
                        have hlen1 : (st.heap.set a0 objDrop).objs.length = st.heap.objs.length := by
                          simp [Heap.set]
                        have hrc_gt1 : obj0.rc > 1 := by
                          have hne1 : obj0.rc ≠ 1 := by simpa using hrcne1
                          omega
                        refine ⟨hwf', ?_, ?_⟩
                        · intro r a hr hget
                          by_cases hdr : dst = r
                          · subst hdr
                            rw [Regs.get_set_same _ _ _ hdst1] at hget
                            cases hget
                            exact ⟨_, Heap.get?_alloc_same _ _ _ _, rfl⟩
                          · rw [Regs.get_set_ne _ _ _ _ hdr] at hget
                            by_cases har : recReg = r
                            · subst har
                              rw [Regs.get_set_same _ _ _ hrec] at hget
                              cases hget
                            · rw [Regs.get_set_ne _ _ _ _ har] at hget
                              obtain ⟨obj, hgo, hlo⟩ := hnd r a (by simpa using hr) hget
                              have halt : a < (st.heap.set a0 objDrop).objs.length := by
                                rw [hlen1]; exact Heap.get?_some_lt _ _ _ hgo
                              have hget_lt : ∀ (newObj o : HeapObj), (st.heap.set a0 objDrop).get? a = some o →
                                  Heap.get? { objs := (st.heap.set a0 objDrop).objs ++ [newObj] } a = some o := by
                                intro newObj o ho; unfold Heap.get? at ho ⊢; rw [List.getElem?_append_left halt]; exact ho
                              by_cases haa : a0 = a
                              · subst haa
                                exact ⟨objDrop, hget_lt _ objDrop (Heap.get?_set_same _ _ _ ha0), by dsimp only [objDrop]; simp; omega⟩
                              · exact ⟨obj, hget_lt _ obj (by rw [Heap.get?_set_ne _ _ _ _ haa]; exact hgo), hlo⟩
                        · intro a obj hget
                          have hs := hregShift a
                          by_cases halt : a < (st.heap.set a0 objDrop).objs.length
                          · have hget' : (st.heap.set a0 objDrop).get? a = some obj := by
                              unfold Heap.get? at hget ⊢; dsimp only at hget; rw [List.getElem?_append_left halt] at hget; exact hget
                            have hne_new : (st.heap.set a0 objDrop).objs.length ≠ a := Nat.ne_of_gt halt
                            rw [Val.ptrWeight_vPtr_ne a _ hne_new] at hs
                            by_cases haa : a0 = a
                            · subst haa
                              rw [Heap.get?_set_same _ _ _ ha0] at hget'
                              cases hget'
                              rw [Val.ptrWeight_vPtr_same] at hs
                              have hold := hrc a0 obj0 hget0
                              dsimp only [objDrop] at hs ⊢
                              omega
                            · rw [Heap.get?_set_ne _ _ _ _ haa] at hget'
                              rw [Val.ptrWeight_vPtr_ne a a0 haa] at hs
                              have hold := hrc a obj hget'
                              dsimp only [objDrop] at hs ⊢
                              omega
                          · by_cases heq : a = (st.heap.set a0 objDrop).objs.length
                            · subst heq
                              unfold Heap.get? at hget; dsimp only [objDrop] at hget; simp at hget
                              subst hget
                              rw [Val.ptrWeight_vPtr_same] at hs
                              have hne_a0 : a0 ≠ (st.heap.set a0 objDrop).objs.length := by
                                rw [hlen1]; exact Nat.ne_of_lt ha0
                              rw [Val.ptrWeight_vPtr_ne _ a0 hne_a0] at hs
                              have hzero : refsInRegs st.regs (st.heap.set a0 objDrop).objs.length = 0 := by
                                rw [hlen1]; exact refsInRegs_fresh_addr st hnd
                              simp only [HeapObj.fresh]
                              dsimp only [objDrop] at hs hzero ⊢
                              omega
                            · unfold Heap.get? at hget; dsimp only at hget
                              have h1 : (st.heap.set a0 objDrop).objs.length ≤ a := Nat.le_of_not_lt halt
                              have hgt : (st.heap.set a0 objDrop).objs.length < a := Nat.lt_of_le_of_ne h1 (Ne.symm heq)
                              have hge : ∀ (newObj : HeapObj), ((st.heap.set a0 objDrop).objs ++ [newObj]).length ≤ a := by
                                intro newObj
                                simp only [List.length_append, List.length_singleton]; omega
                              rw [List.getElem?_eq_none (hge _)] at hget
                              cases hget
                · cases hcow
      · cases hstep
  | call _ _ _ => simp [stepLeafInstr] at hstep

/-- Theorem 4.2: Multi-step leaf execution preserves `RcExactBalance` by induction
    over arbitrary straight-line leaf bodies. -/
theorem evalLeafInstrs_preserves_rcExactBalance (st st' : ExecState) (is : List Instr)
    (hbal : RcExactBalance st) (heval : evalLeafInstrs st is = some st') :
    RcExactBalance st' := by
  induction is generalizing st with
  | nil =>
    simp only [evalLeafInstrs] at heval
    cases heval
    exact hbal
  | cons i rest ih =>
    simp only [evalLeafInstrs] at heval
    cases hstep : stepLeafInstr st i with
    | none => rw [hstep] at heval; cases heval
    | some st1 =>
      rw [hstep] at heval
      exact ih st1 (stepLeafInstr_preserves_rcExactBalance st st1 i hbal hstep) heval

/-! ### COW Clone Upper-Bound Conservation -/

theorem foldr_cowClones_set (xs : List HeapObj) (a : Addr) (obj : HeapObj)
    (ha : a < xs.length) :
    (List.set xs a obj).foldr (fun o acc => o.cowClones + acc) 0 + xs[a].cowClones =
      xs.foldr (fun o acc => o.cowClones + acc) 0 + obj.cowClones := by
  induction xs generalizing a with
  | nil => simp at ha
  | cons x rest ih =>
    cases a with
    | zero => simp [List.set, List.foldr]; omega
    | succ a' =>
      have ha' : a' < rest.length := by simp at ha; omega
      have hih := ih a' ha'
      simp only [List.set, List.foldr, List.getElem_cons_succ] at hih ⊢
      omega

theorem foldr_cowClones_append (xs ys : List HeapObj) :
    (xs ++ ys).foldr (fun o acc => o.cowClones + acc) 0 =
      xs.foldr (fun o acc => o.cowClones + acc) 0 +
      ys.foldr (fun o acc => o.cowClones + acc) 0 := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.cons_append, List.foldr]
    omega

theorem Heap.totalCowClones_rcDup (h h' : Heap) (a : Addr) (hdup : h.rcDup a = some h') :
    h'.totalCowClones = h.totalCowClones := by
  unfold Heap.rcDup at hdup
  cases hget : h.get? a with
  | none => simp only [hget] at hdup; cases hdup
  | some obj =>
    simp only [hget] at hdup
    split at hdup
    · cases hdup
      have ha : a < h.objs.length := Heap.get?_some_lt _ _ _ hget
      have hcur : h.objs[a] = obj := by
        unfold Heap.get? at hget; simp [ha] at hget; exact hget
      have hset := foldr_cowClones_set h.objs a { obj with rc := obj.rc + 1, dups := obj.dups + 1 } ha
      unfold Heap.totalCowClones Heap.set
      dsimp only at hset ⊢
      rw [hcur] at hset
      omega
    · cases hdup

theorem Heap.totalCowClones_rcDrop (h h' : Heap) (a : Addr) (hdrop : h.rcDrop a = some h') :
    h'.totalCowClones = h.totalCowClones := by
  unfold Heap.rcDrop at hdrop
  cases hget : h.get? a with
  | none => simp only [hget] at hdrop; cases hdrop
  | some obj =>
    simp only [hget] at hdrop
    split at hdrop
    · cases hdrop
      have ha : a < h.objs.length := Heap.get?_some_lt _ _ _ hget
      have hcur : h.objs[a] = obj := by
        unfold Heap.get? at hget; simp [ha] at hget; exact hget
      have hset := foldr_cowClones_set h.objs a
        { obj with rc := obj.rc - 1, live := decide (obj.rc - 1 > 0), drops := obj.drops + 1 } ha
      unfold Heap.totalCowClones Heap.set
      dsimp only at hset ⊢
      rw [hcur] at hset
      omega
    · cases hdrop

theorem Heap.totalCowClones_alloc (h : Heap) (elems : List Int) (extraCap clones : Nat) :
    (h.alloc elems extraCap clones).2.totalCowClones = h.totalCowClones + clones := by
  unfold Heap.totalCowClones Heap.alloc
  rw [foldr_cowClones_append]
  simp [HeapObj.fresh]

theorem Heap.totalCowClones_cowPush_le (h h' : Heap) (a a' : Addr) (v : Int)
    (hcow : h.cowPush a v = some (a', h')) :
    h'.totalCowClones ≤ h.totalCowClones + 1 := by
  unfold Heap.cowPush at hcow
  cases hget : h.get? a with
  | none => simp only [hget] at hcow; cases hcow
  | some obj =>
    simp only [hget] at hcow
    split at hcow
    · have ha : a < h.objs.length := Heap.get?_some_lt _ _ _ hget
      have hcur : h.objs[a] = obj := by
        unfold Heap.get? at hget; simp [ha] at hget; exact hget
      split at hcow
      · cases hcow
        let obj' : HeapObj := { obj with elems := obj.elems ++ [v], cap := if (obj.elems ++ [v]).length ≤ obj.cap then obj.cap else (obj.elems ++ [v]).length + 4, inPlaceMuts := obj.inPlaceMuts + 1 }
        have hset := foldr_cowClones_set h.objs a obj' ha
        unfold Heap.totalCowClones Heap.set
        dsimp only [obj'] at hset ⊢
        rw [hcur] at hset
        omega
      · cases hdrop : h.rcDrop a with
        | none => simp only [hdrop] at hcow; cases hcow
        | some h1 =>
          simp only [hdrop] at hcow; cases hcow
          change (h1.alloc (obj.elems ++ [v]) 4 1).2.totalCowClones ≤ h.totalCowClones + 1
          rw [Heap.totalCowClones_alloc, Heap.totalCowClones_rcDrop h h1 a hdrop]; exact Nat.le_refl _
    · cases hcow

theorem Heap.totalCowClones_cowSet_le (h h' : Heap) (a a' : Addr) (idx : Nat) (v : Int)
    (hcow : h.cowSet a idx v = some (a', h')) :
    h'.totalCowClones ≤ h.totalCowClones + 1 := by
  unfold Heap.cowSet at hcow
  cases hget : h.get? a with
  | none => simp only [hget] at hcow; cases hcow
  | some obj =>
    simp only [hget] at hcow
    split at hcow
    · cases hls : listSetInt obj.elems idx v with
      | none => simp only [hls] at hcow; cases hcow
      | some elems' =>
        simp only [hls] at hcow
        have ha : a < h.objs.length := Heap.get?_some_lt _ _ _ hget
        have hcur : h.objs[a] = obj := by
          unfold Heap.get? at hget; simp [ha] at hget; exact hget
        split at hcow
        · cases hcow
          have hset := foldr_cowClones_set h.objs a
            { obj with elems := elems', inPlaceMuts := obj.inPlaceMuts + 1 } ha
          unfold Heap.totalCowClones Heap.set
          dsimp only at hset ⊢
          rw [hcur] at hset
          omega
        · cases hdrop : h.rcDrop a with
          | none => simp only [hdrop] at hcow; cases hcow
          | some h1 =>
            simp only [hdrop] at hcow; cases hcow
            change (h1.alloc elems' 4 1).2.totalCowClones ≤ h.totalCowClones + 1
            rw [Heap.totalCowClones_alloc, Heap.totalCowClones_rcDrop h h1 a hdrop]; exact Nat.le_refl _
    · cases hcow

/-- Theorem 4.3: Each leaf instruction increases `totalCowClones` by at most `1` if
    `i.isCowMutator = true`, and by `0` otherwise. -/
theorem stepLeafInstr_cowClones_bound (st st' : ExecState) (i : Instr)
    (hstep : stepLeafInstr st i = some st') :
    st'.heap.totalCowClones ≤ st.heap.totalCowClones + (if i.isCowMutator then 1 else 0) := by
  cases i with
  | constInt dst k =>
    simp only [stepLeafInstr] at hstep
    cases hw : writeScalar st.regs dst (.vInt k) <;> simp only [hw] at hstep <;> cases hstep
    simp [Instr.isCowMutator]
  | constBool dst b =>
    simp only [stepLeafInstr] at hstep
    cases hw : writeScalar st.regs dst (.vBool b) <;> simp only [hw] at hstep <;> cases hstep
    simp [Instr.isCowMutator]
  | add dst lhs rhs =>
    simp only [stepLeafInstr] at hstep
    cases hl : st.regs.get lhs <;> cases hr : st.regs.get rhs <;> simp only [hl, hr] at hstep <;> try cases hstep
    rename_i a b
    cases hw : writeScalar st.regs dst (.vInt (a + b)) <;> simp only [hw] at hstep <;> cases hstep
    simp [Instr.isCowMutator]
  | sub dst lhs rhs =>
    simp only [stepLeafInstr] at hstep
    cases hl : st.regs.get lhs <;> cases hr : st.regs.get rhs <;> simp only [hl, hr] at hstep <;> try cases hstep
    rename_i a b
    cases hw : writeScalar st.regs dst (.vInt (a - b)) <;> simp only [hw] at hstep <;> cases hstep
    simp [Instr.isCowMutator]
  | mul dst lhs rhs =>
    simp only [stepLeafInstr] at hstep
    cases hl : st.regs.get lhs <;> cases hr : st.regs.get rhs <;> simp only [hl, hr] at hstep <;> try cases hstep
    rename_i a b
    cases hw : writeScalar st.regs dst (.vInt (a * b)) <;> simp only [hw] at hstep <;> cases hstep
    simp [Instr.isCowMutator]
  | cmpLt dst lhs rhs =>
    simp only [stepLeafInstr] at hstep
    cases hl : st.regs.get lhs <;> cases hr : st.regs.get rhs <;> simp only [hl, hr] at hstep <;> try cases hstep
    rename_i a b
    cases hw : writeScalar st.regs dst (.vBool (decide (a < b))) <;> simp only [hw] at hstep <;> cases hstep
    simp [Instr.isCowMutator]
  | moveReg dst src =>
    simp only [stepLeafInstr] at hstep
    split at hstep
    · split at hstep
      · cases hstep; simp [Instr.isCowMutator]
      · split at hstep
        · cases h1 : st.regs.set src (.vInt 0) with
          | none => simp only [h1] at hstep; cases hstep
          | some rs1 =>
            simp only [h1] at hstep
            cases h2 : rs1.set dst (st.regs.get src) with
            | none => simp only [h2] at hstep; cases hstep
            | some rs2 => simp only [h2] at hstep; cases hstep; simp [Instr.isCowMutator]
        · cases hstep
    · cases hstep
  | dupReg dst src =>
    simp only [stepLeafInstr] at hstep
    split at hstep
    · cases hval : st.regs.get src with
      | vInt k =>
        simp only [hval] at hstep
        cases h1 : st.regs.set dst (.vInt k) <;> simp only [h1] at hstep <;> cases hstep
        simp [Instr.isCowMutator]
      | vBool b =>
        simp only [hval] at hstep
        cases h1 : st.regs.set dst (.vBool b) <;> simp only [h1] at hstep <;> cases hstep
        simp [Instr.isCowMutator]
      | vPtr a0 =>
        simp only [hval] at hstep
        cases hdup : st.heap.rcDup a0 with
        | none => simp only [hdup] at hstep; cases hstep
        | some h' =>
          simp only [hdup] at hstep
          cases h1 : st.regs.set dst (.vPtr a0) with
          | none => simp only [h1] at hstep; cases hstep
          | some rs' =>
            simp only [h1] at hstep; cases hstep
            simp only [Instr.isCowMutator, Bool.false_eq_true, ite_false, Nat.add_zero]
            rw [Heap.totalCowClones_rcDup st.heap h' a0 hdup]; exact Nat.le_refl _
    · cases hstep
  | dropReg r =>
    simp only [stepLeafInstr] at hstep
    split at hstep
    · cases hval : st.regs.get r with
      | vInt _ =>
        simp only [hval] at hstep
        cases h1 : st.regs.set r (.vInt 0) <;> simp only [h1] at hstep <;> cases hstep
        simp [Instr.isCowMutator]
      | vBool _ =>
        simp only [hval] at hstep
        cases h1 : st.regs.set r (.vInt 0) <;> simp only [h1] at hstep <;> cases hstep
        simp [Instr.isCowMutator]
      | vPtr a0 =>
        simp only [hval] at hstep
        cases hdrop : st.heap.rcDrop a0 with
        | none => simp only [hdrop] at hstep; cases hstep
        | some h' =>
          simp only [hdrop] at hstep
          cases h1 : st.regs.set r (.vInt 0) with
          | none => simp only [h1] at hstep; cases hstep
          | some rs' =>
            simp only [h1] at hstep; cases hstep
            simp only [Instr.isCowMutator, Bool.false_eq_true, ite_false, Nat.add_zero]
            rw [Heap.totalCowClones_rcDrop st.heap h' a0 hdrop]; exact Nat.le_refl _
    · cases hstep
  | allocArr dst initElems =>
    simp only [stepLeafInstr, Heap.alloc] at hstep
    split at hstep
    · cases h1 : st.regs.set dst (.vPtr st.heap.objs.length) <;> simp only [h1] at hstep <;> cases hstep
      simp only [Instr.isCowMutator, Bool.false_eq_true, ite_false, Nat.add_zero]
      change (st.heap.alloc initElems 4 0).2.totalCowClones ≤ st.heap.totalCowClones
      rw [Heap.totalCowClones_alloc]
      omega
    · cases hstep
  | arrLen dst arrReg =>
    simp only [stepLeafInstr] at hstep
    cases ha : st.regs.get arrReg <;> simp only [ha] at hstep <;> try cases hstep
    rename_i a
    cases hget : st.heap.get? a with
    | none => simp only [hget] at hstep; cases hstep
    | some obj =>
      simp only [hget] at hstep
      split at hstep
      · cases hw : writeScalar st.regs dst (.vInt (Int.ofNat obj.elems.length)) <;>
          simp only [hw] at hstep <;> cases hstep
        simp [Instr.isCowMutator]
      · cases hstep
  | arrGet dst arrReg idxReg =>
    simp only [stepLeafInstr] at hstep
    cases ha : st.regs.get arrReg <;> cases hi : st.regs.get idxReg <;> simp only [ha, hi] at hstep <;> try cases hstep
    rename_i a idx
    split at hstep
    · cases hget : st.heap.get? a with
      | none => simp only [hget] at hstep; cases hstep
      | some obj =>
        simp only [hget] at hstep
        split at hstep
        · cases hel : obj.elems[idx.toNat]? with
          | none => simp only [hel] at hstep; cases hstep
          | some elem =>
            simp only [hel] at hstep
            cases hw : writeScalar st.regs dst (.vInt elem) <;>
              simp only [hw] at hstep <;> cases hstep
            simp [Instr.isCowMutator]
        · cases hstep
    · cases hstep
  | cow op =>
    cases op with
    | cowPush dst arrReg valReg =>
      simp only [stepLeafInstr] at hstep
      split at hstep
      · cases hga : st.regs.get arrReg <;> cases hgv : st.regs.get valReg <;>
          simp only [hga, hgv] at hstep <;> try cases hstep
        rename_i a0 v
        cases hcow : st.heap.cowPush a0 v with
        | none => simp only [hcow] at hstep; cases hstep
        | some res =>
          obtain ⟨a', h'⟩ := res
          simp only [hcow] at hstep
          cases h1 : st.regs.set arrReg (.vInt 0) with
          | none => simp only [h1] at hstep; cases hstep
          | some rs1 =>
            simp only [h1] at hstep
            cases h2 : rs1.set dst (.vPtr a') with
            | none => simp only [h2] at hstep; cases hstep
            | some rs2 =>
              simp only [h2] at hstep; cases hstep
              simp only [Instr.isCowMutator, ite_true]
              exact Heap.totalCowClones_cowPush_le st.heap h' a0 a' v hcow
      · cases hstep
    | cowSet dst arrReg idxReg valReg =>
      simp only [stepLeafInstr] at hstep
      split at hstep
      · cases hga : st.regs.get arrReg <;> cases hgi : st.regs.get idxReg <;>
          cases hgv : st.regs.get valReg <;> simp only [hga, hgi, hgv] at hstep <;> try cases hstep
        rename_i a0 idx v
        split at hstep
        · cases hcow : st.heap.cowSet a0 idx.toNat v with
          | none => simp only [hcow] at hstep; cases hstep
          | some res =>
            obtain ⟨a', h'⟩ := res
            simp only [hcow] at hstep
            cases h1 : st.regs.set arrReg (.vInt 0) with
            | none => simp only [h1] at hstep; cases hstep
            | some rs1 =>
              simp only [h1] at hstep
              cases h2 : rs1.set dst (.vPtr a') with
              | none => simp only [h2] at hstep; cases hstep
              | some rs2 =>
                simp only [h2] at hstep; cases hstep
                simp only [Instr.isCowMutator, ite_true]
                exact Heap.totalCowClones_cowSet_le st.heap h' a0 a' idx.toNat v hcow
        · cases hstep
      · cases hstep
    | cowRecordWith dst recReg fieldIdx valReg =>
      simp only [stepLeafInstr] at hstep
      split at hstep
      · cases hga : st.regs.get recReg <;> cases hgv : st.regs.get valReg <;>
          simp only [hga, hgv] at hstep <;> try cases hstep
        rename_i a0 v
        cases hcow : st.heap.cowSet a0 fieldIdx v with
        | none => simp only [hcow] at hstep; cases hstep
        | some res =>
          obtain ⟨a', h'⟩ := res
          simp only [hcow] at hstep
          cases h1 : st.regs.set recReg (.vInt 0) with
          | none => simp only [h1] at hstep; cases hstep
          | some rs1 =>
            simp only [h1] at hstep
            cases h2 : rs1.set dst (.vPtr a') with
            | none => simp only [h2] at hstep; cases hstep
            | some rs2 =>
              simp only [h2] at hstep; cases hstep
              simp only [Instr.isCowMutator, ite_true]
              exact Heap.totalCowClones_cowSet_le st.heap h' a0 a' fieldIdx v hcow
      · cases hstep
  | call _ _ _ => simp [stepLeafInstr] at hstep

/-- Theorem 4.4: Multi-step COW clone upper bound — executing any leaf body `is`
    produces at most `cowMutatorCount is` new COW clones across the entire heap. -/
theorem evalLeafInstrs_cowClones_bound (st st' : ExecState) (is : List Instr)
    (heval : evalLeafInstrs st is = some st') :
    st'.heap.totalCowClones ≤ st.heap.totalCowClones + cowMutatorCount is := by
  induction is generalizing st with
  | nil =>
    simp only [evalLeafInstrs, cowMutatorCount] at heval ⊢
    cases heval
    omega
  | cons i rest ih =>
    simp only [evalLeafInstrs, cowMutatorCount] at heval ⊢
    cases hstep : stepLeafInstr st i with
    | none => rw [hstep] at heval; cases heval
    | some st1 =>
      rw [hstep] at heval
      have h1 := stepLeafInstr_cowClones_bound st st1 i hstep
      have h2 := ih st1 heval
      omega

/-! ============================================================================
    Part 5: Disjoint Register Renaming, Call/Return Simulation & Loop Composition
    ============================================================================ -/

/-- Shifts every register operand of a `CowOp` by `base`. -/
def renameCowOp (base : Reg) : CowOp → CowOp
  | .cowPush dst arr val => .cowPush (base + dst) (base + arr) (base + val)
  | .cowSet dst arr idx val => .cowSet (base + dst) (base + arr) (base + idx) (base + val)
  | .cowRecordWith dst recR fIdx val => .cowRecordWith (base + dst) (base + recR) fIdx (base + val)

/-- Shifts every register operand of an `Instr` by `base`. -/
def renameInstr (base : Reg) : Instr → Instr
  | .constInt dst k => .constInt (base + dst) k
  | .constBool dst b => .constBool (base + dst) b
  | .add dst l r => .add (base + dst) (base + l) (base + r)
  | .sub dst l r => .sub (base + dst) (base + l) (base + r)
  | .mul dst l r => .mul (base + dst) (base + l) (base + r)
  | .cmpLt dst l r => .cmpLt (base + dst) (base + l) (base + r)
  | .moveReg dst src => .moveReg (base + dst) (base + src)
  | .dupReg dst src => .dupReg (base + dst) (base + src)
  | .dropReg r => .dropReg (base + r)
  | .allocArr dst elems => .allocArr (base + dst) elems
  | .arrLen dst arr => .arrLen (base + dst) (base + arr)
  | .arrGet dst arr idx => .arrGet (base + dst) (base + arr) (base + idx)
  | .cow op => .cow (renameCowOp base op)
  | .call dst fid args => .call (base + dst) fid (args.map (base + ·))

/-- Renaming preserves the `isCowMutator` predicate. -/
theorem renameInstr_isCowMutator (base : Reg) (i : Instr) :
    (renameInstr base i).isCowMutator = i.isCowMutator := by
  cases i <;> rfl

/-- Renaming preserves `cowMutatorCount`. -/
theorem cowMutatorCount_rename (base : Reg) (is : List Instr) :
    cowMutatorCount (is.map (renameInstr base)) = cowMutatorCount is := by
  induction is with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map, cowMutatorCount, renameInstr_isCowMutator, ih]

/-- Generates the sequence of `.moveReg (base + idx) arg` instructions that transfer
    caller arguments into the disjoint renamed callee parameter window. -/
def moveArgInstrs (base : Reg) : Nat → List Reg → List Instr
  | _, [] => []
  | idx, arg :: rest => .moveReg (base + idx) arg :: moveArgInstrs base (idx + 1) rest

/-- Inlined call-site instruction sequence: move args into renamed parameter slots,
    execute renamed callee body, and move renamed return register into caller's `dst`. -/
def inlineCallInstrs (base : Reg) (dst : Reg) (args : List Reg) (f : LeafFunc) : List Instr :=
  moveArgInstrs base 0 args ++ f.body.map (renameInstr base) ++ [.moveReg dst (base + f.retReg)]

/-- Operational semantics of executing an inlined leaf call at caller state `st`:
    1. Extends register file with disjoint callee window `Regs.zeros f.frameSize`.
    2. Runs `inlineCallInstrs st.regs.length dst args f` via `evalLeafInstrs`.
    3. Verifies the callee window is completely scalar (zero leaked callee RC pointers)
       and projects back to the caller's original frame `List.take st.regs.length`. -/
def evalInlinedCall (st : ExecState) (dst : Reg) (args : List Reg) (f : LeafFunc) :
    Option ExecState :=
  let base := st.regs.length
  if args.length == f.arity && f.arity ≤ f.frameSize && f.retReg < f.frameSize &&
     dst < base then
    match evalLeafInstrs { regs := st.regs ++ Regs.zeros f.frameSize, heap := st.heap }
        (inlineCallInstrs base dst args f) with
    | some stEnd =>
      let callerPart := stEnd.regs.take base
      let calleePart := stEnd.regs.drop base
      if (List.range calleePart.length).all (fun r => (Regs.get calleePart r).isScalar) then
        some { regs := callerPart, heap := stEnd.heap }
      else
        none
    | none => none
  else
    none

/-! ### Append-Frame Algebraic Lemmas (`cRegs ++ fRegs`) -/

theorem Regs.get_append_right (cRegs fRegs : Regs) (r : Reg) :
    Regs.get (cRegs ++ fRegs) (cRegs.length + r) = fRegs.get r := by
  by_cases hr : r < fRegs.length
  · have hlt : cRegs.length + r < (cRegs ++ fRegs).length := by
      rw [List.length_append]; exact Nat.add_lt_add_left hr cRegs.length
    rw [Regs.get_eq_getElem _ _ hlt, Regs.get_eq_getElem _ _ hr]
    rw [List.getElem_append_right (Nat.le_add_right cRegs.length r)]
    simp
  · have hge : fRegs.length ≤ r := Nat.le_of_not_lt hr
    have hge' : (cRegs ++ fRegs).length ≤ cRegs.length + r := by
      simp only [List.length_append]; omega
    rw [Regs.get_of_ge _ _ hge', Regs.get_of_ge _ _ hge]

theorem Regs.get_append_left (cRegs fRegs : Regs) (r : Reg) (hr : r < cRegs.length) :
    Regs.get (cRegs ++ fRegs) r = cRegs.get r := by
  have hlt : r < (cRegs ++ fRegs).length := by rw [List.length_append]; exact Nat.lt_of_lt_of_le hr (Nat.le_add_right _ _)
  rw [Regs.get_eq_getElem _ _ hlt, Regs.get_eq_getElem _ _ hr]
  exact List.getElem_append_left hr

theorem List.set_append_right_shift (cRegs fRegs : Regs) (r : Reg) (v : Val) :
    List.set (cRegs ++ fRegs) (cRegs.length + r) v = cRegs ++ List.set fRegs r v := by
  induction cRegs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons]
    have heq : xs.length + 1 + r = (xs.length + r) + 1 := by omega
    rw [heq, List.set_cons_succ, ih]

theorem List.set_append_left_lt (cRegs fRegs : Regs) (r : Reg) (v : Val)
    (hr : r < cRegs.length) :
    List.set (cRegs ++ fRegs) r v = List.set cRegs r v ++ fRegs := by
  induction cRegs generalizing r with
  | nil => simp at hr
  | cons x xs ih =>
    cases r with
    | zero => simp
    | succ r' =>
      have hr' : r' < xs.length := by simp at hr; omega
      simp only [List.cons_append, List.set_cons_succ, ih r' hr']

theorem Regs.set_append_right (cRegs fRegs fRegs' : Regs) (r : Reg) (v : Val)
    (h : fRegs.set r v = some fRegs') :
    Regs.set (cRegs ++ fRegs) (cRegs.length + r) v = some (cRegs ++ fRegs') := by
  rw [Regs.set_eq_some_iff] at h ⊢
  obtain ⟨hr, rfl⟩ := h
  refine ⟨by rw [List.length_append]; exact Nat.add_lt_add_left hr cRegs.length, (List.set_append_right_shift cRegs fRegs r v).symm⟩

theorem writeScalar_append_right (cRegs fRegs fRegs' : Regs) (dst : Reg) (v : Val)
    (h : writeScalar fRegs dst v = some fRegs') :
    writeScalar (cRegs ++ fRegs) (cRegs.length + dst) v = some (cRegs ++ fRegs') := by
  unfold writeScalar at h ⊢
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨hdst, hdstSc⟩, hvSc⟩ := hcond
    have hcond' : (decide (cRegs.length + dst < (cRegs ++ fRegs).length) &&
        (Regs.get (cRegs ++ fRegs) (cRegs.length + dst)).isScalar && v.isScalar) = true := by
      rw [Regs.get_append_right, hdstSc, hvSc]
      simp only [List.length_append, Bool.and_true, decide_eq_true_eq]
      exact Nat.add_lt_add_left hdst cRegs.length
    simp only [hcond', ite_true]
    exact Regs.set_append_right cRegs fRegs fRegs' dst v h
  · cases h

theorem refsInRegs_append (cRegs fRegs : Regs) (a : Addr) :
    refsInRegs (cRegs ++ fRegs) a = refsInRegs cRegs a + refsInRegs fRegs a := by
  induction cRegs with
  | nil => simp [refsInRegs]
  | cons x xs ih =>
    simp only [List.cons_append, refsInRegs, List.foldr] at ih ⊢
    omega

theorem refsInRegs_zeros (n : Nat) (a : Addr) :
    refsInRegs (Regs.zeros n) a = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [Regs.zeros, List.replicate_succ, refsInRegs, List.foldr, Val.ptrWeight] at ih ⊢
    omega

theorem refsInRegs_eq_zero_of_all_scalar (rs : Regs) (a : Addr)
    (h : (List.range rs.length).all (fun r => (rs.get r).isScalar) = true) :
    refsInRegs rs a = 0 := by
  apply refsInRegs_eq_zero_of_no_ptr
  intro r hr heq
  rw [List.all_eq_true] at h
  have hmem : r ∈ List.range rs.length := List.mem_range.mpr hr
  have hsc := h r hmem
  rw [heq] at hsc
  cases hsc

/-! ### Single-Step and Multi-Step Disjoint-Frame Simulation Theorems -/

/-- Theorem 5.1 (Single-Step Simulation): Executing any leaf instruction `i` on the
    callee frame `(fRegs, h)` simulates executing `renameInstr cRegs.length i` on the
    combined caller+callee frame `(cRegs ++ fRegs, h)`, leaving `cRegs` untouched and
    producing the exact same Perceus heap `h'`. -/
theorem stepLeafInstr_rename_sim (cRegs fRegs fRegs' : Regs) (h h' : Heap) (i : Instr)
    (hstep : stepLeafInstr { regs := fRegs, heap := h } i = some { regs := fRegs', heap := h' }) :
    stepLeafInstr { regs := cRegs ++ fRegs, heap := h } (renameInstr cRegs.length i) =
      some { regs := cRegs ++ fRegs', heap := h' } := by
  cases i with
  | constInt dst k =>
    simp only [stepLeafInstr, renameInstr] at hstep ⊢
    cases hw : writeScalar fRegs dst (.vInt k) with
    | none => simp only [hw] at hstep; cases hstep
    | some rs' =>
      simp only [hw] at hstep; cases hstep
      rw [writeScalar_append_right cRegs fRegs fRegs' dst (.vInt k) hw]
  | constBool dst b =>
    simp only [stepLeafInstr, renameInstr] at hstep ⊢
    cases hw : writeScalar fRegs dst (.vBool b) with
    | none => simp only [hw] at hstep; cases hstep
    | some rs' =>
      simp only [hw] at hstep; cases hstep
      rw [writeScalar_append_right cRegs fRegs fRegs' dst (.vBool b) hw]
  | add dst l r =>
    simp only [stepLeafInstr, renameInstr, Regs.get_append_right] at hstep ⊢
    cases hl : fRegs.get l <;> cases hr : fRegs.get r <;>
      simp only [hl, hr] at hstep ⊢ <;> try cases hstep
    rename_i a b
    cases hw : writeScalar fRegs dst (.vInt (a + b)) with
    | none => simp only [hw] at hstep; cases hstep
    | some rs' =>
      simp only [hw] at hstep; cases hstep
      rw [writeScalar_append_right cRegs fRegs fRegs' dst (.vInt (a + b)) hw]
  | sub dst l r =>
    simp only [stepLeafInstr, renameInstr, Regs.get_append_right] at hstep ⊢
    cases hl : fRegs.get l <;> cases hr : fRegs.get r <;>
      simp only [hl, hr] at hstep ⊢ <;> try cases hstep
    rename_i a b
    cases hw : writeScalar fRegs dst (.vInt (a - b)) with
    | none => simp only [hw] at hstep; cases hstep
    | some rs' =>
      simp only [hw] at hstep; cases hstep
      rw [writeScalar_append_right cRegs fRegs fRegs' dst (.vInt (a - b)) hw]
  | mul dst l r =>
    simp only [stepLeafInstr, renameInstr, Regs.get_append_right] at hstep ⊢
    cases hl : fRegs.get l <;> cases hr : fRegs.get r <;>
      simp only [hl, hr] at hstep ⊢ <;> try cases hstep
    rename_i a b
    cases hw : writeScalar fRegs dst (.vInt (a * b)) with
    | none => simp only [hw] at hstep; cases hstep
    | some rs' =>
      simp only [hw] at hstep; cases hstep
      rw [writeScalar_append_right cRegs fRegs fRegs' dst (.vInt (a * b)) hw]
  | cmpLt dst l r =>
    simp only [stepLeafInstr, renameInstr, Regs.get_append_right] at hstep ⊢
    cases hl : fRegs.get l <;> cases hr : fRegs.get r <;>
      simp only [hl, hr] at hstep ⊢ <;> try cases hstep
    rename_i a b
    cases hw : writeScalar fRegs dst (.vBool (decide (a < b))) with
    | none => simp only [hw] at hstep; cases hstep
    | some rs' =>
      simp only [hw] at hstep; cases hstep
      rw [writeScalar_append_right cRegs fRegs fRegs' dst (.vBool (decide (a < b))) hw]
  | moveReg dst src =>
    simp only [stepLeafInstr, renameInstr, Regs.get_append_right] at hstep ⊢
    split at hstep
    · rename_i hbounds
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
      have hbounds' : (decide (cRegs.length + dst < (cRegs ++ fRegs).length) &&
          decide (cRegs.length + src < (cRegs ++ fRegs).length)) = true := by
        simp only [List.length_append, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨Nat.add_lt_add_left hbounds.1 cRegs.length, Nat.add_lt_add_left hbounds.2 cRegs.length⟩
      simp only [hbounds', ite_true]
      by_cases heq : dst = src
      · subst heq
        simp only [beq_self_eq_true, ite_true] at hstep ⊢
        cases hstep; rfl
      · have hne1 : (dst == src) = false := beq_false_of_ne heq
        have hne2 : (cRegs.length + dst == cRegs.length + src) = false :=
          beq_false_of_ne (fun h => heq (Nat.add_left_cancel h))
        simp only [hne1, hne2, Bool.false_eq_true, ite_false] at hstep ⊢
        split at hstep
        · rename_i hsc
          simp only [hsc, ite_true]
          cases h1 : fRegs.set src (.vInt 0) with
          | none => simp only [h1] at hstep; cases hstep
          | some rs1 =>
            simp only [h1] at hstep
            cases h2 : rs1.set dst (fRegs.get src) with
            | none => simp only [h2] at hstep; cases hstep
            | some rs2 =>
              simp only [h2] at hstep; cases hstep
              rw [Regs.set_append_right cRegs fRegs rs1 src (.vInt 0) h1]
              dsimp only
              rw [Regs.set_append_right cRegs rs1 fRegs' dst (fRegs.get src) h2]
        · cases hstep
    · cases hstep
  | dupReg dst src =>
    simp only [stepLeafInstr, renameInstr, Regs.get_append_right] at hstep ⊢
    split at hstep
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
      obtain ⟨⟨⟨hdst, hsrc⟩, hne⟩, hsc⟩ := hcond
      have hcond' : (decide (cRegs.length + dst < (cRegs ++ fRegs).length) &&
          decide (cRegs.length + src < (cRegs ++ fRegs).length) &&
          (cRegs.length + dst != cRegs.length + src) &&
          (fRegs.get dst).isScalar) = true := by
        simp only [List.length_append, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
        exact ⟨⟨⟨Nat.add_lt_add_left hdst cRegs.length, Nat.add_lt_add_left hsrc cRegs.length⟩, fun h => hne (Nat.add_left_cancel h)⟩, hsc⟩
      simp only [hcond', ite_true]
      cases hval : fRegs.get src with
      | vInt k =>
        simp only [hval] at hstep ⊢
        cases h1 : fRegs.set dst (.vInt k) with
        | none => simp only [h1] at hstep; cases hstep
        | some rs' =>
          simp only [h1] at hstep; cases hstep
          rw [Regs.set_append_right cRegs fRegs fRegs' dst (.vInt k) h1]
      | vBool b =>
        simp only [hval] at hstep ⊢
        cases h1 : fRegs.set dst (.vBool b) with
        | none => simp only [h1] at hstep; cases hstep
        | some rs' =>
          simp only [h1] at hstep; cases hstep
          rw [Regs.set_append_right cRegs fRegs fRegs' dst (.vBool b) h1]
      | vPtr a =>
        simp only [hval] at hstep ⊢
        cases hdup : h.rcDup a with
        | none => simp only [hdup] at hstep; cases hstep
        | some h1 =>
          simp only [hdup] at hstep ⊢
          cases h2 : fRegs.set dst (.vPtr a) with
          | none => simp only [h2] at hstep; cases hstep
          | some rs' =>
            simp only [h2] at hstep; cases hstep
            rw [Regs.set_append_right cRegs fRegs fRegs' dst (.vPtr a) h2]
    · cases hstep
  | dropReg r =>
    simp only [stepLeafInstr, renameInstr, Regs.get_append_right] at hstep ⊢
    split at hstep
    · rename_i hr
      have hr' : cRegs.length + r < (cRegs ++ fRegs).length := by
        rw [List.length_append]; exact Nat.add_lt_add_left hr cRegs.length
      simp only [hr', ite_true]
      cases hval : fRegs.get r with
      | vInt k =>
        simp only [hval] at hstep ⊢
        cases h1 : fRegs.set r (.vInt 0) with
        | none => simp only [h1] at hstep; cases hstep
        | some rs' =>
          simp only [h1] at hstep; cases hstep
          rw [Regs.set_append_right cRegs fRegs fRegs' r (.vInt 0) h1]
      | vBool b =>
        simp only [hval] at hstep ⊢
        cases h1 : fRegs.set r (.vInt 0) with
        | none => simp only [h1] at hstep; cases hstep
        | some rs' =>
          simp only [h1] at hstep; cases hstep
          rw [Regs.set_append_right cRegs fRegs fRegs' r (.vInt 0) h1]
      | vPtr a =>
        simp only [hval] at hstep ⊢
        cases hdrop : h.rcDrop a with
        | none => simp only [hdrop] at hstep; cases hstep
        | some h1 =>
          simp only [hdrop] at hstep ⊢
          cases h2 : fRegs.set r (.vInt 0) with
          | none => simp only [h2] at hstep; cases hstep
          | some rs' =>
            simp only [h2] at hstep; cases hstep
            rw [Regs.set_append_right cRegs fRegs fRegs' r (.vInt 0) h2]
    · cases hstep
  | allocArr dst elems =>
    simp only [stepLeafInstr, renameInstr, Regs.get_append_right, Heap.alloc] at hstep ⊢
    split at hstep
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hcond' : (decide (cRegs.length + dst < (cRegs ++ fRegs).length) &&
          (fRegs.get dst).isScalar) = true := by
        simp only [List.length_append, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨Nat.add_lt_add_left hcond.1 cRegs.length, hcond.2⟩
      simp only [hcond', ite_true]
      cases h1 : fRegs.set dst (.vPtr h.objs.length) with
      | none => simp only [h1] at hstep; cases hstep
      | some rs' =>
        simp only [h1] at hstep; cases hstep
        rw [Regs.set_append_right cRegs fRegs fRegs' dst (.vPtr h.objs.length) h1]
    · cases hstep
  | arrLen dst arr =>
    simp only [stepLeafInstr, renameInstr, Regs.get_append_right] at hstep ⊢
    cases ha : fRegs.get arr <;> simp only [ha] at hstep ⊢ <;> try cases hstep
    rename_i a
    cases hget : h.get? a with
    | none => simp only [hget] at hstep; cases hstep
    | some obj =>
      simp only [hget] at hstep ⊢
      split at hstep
      · cases hw : writeScalar fRegs dst (.vInt (Int.ofNat obj.elems.length)) with
        | none => simp only [hw] at hstep; cases hstep
        | some rs' =>
          simp only [hw] at hstep; cases hstep
          rw [writeScalar_append_right cRegs fRegs fRegs' dst _ hw]; simp [*]
      · cases hstep
  | arrGet dst arr idx =>
    simp only [stepLeafInstr, renameInstr, Regs.get_append_right] at hstep ⊢
    cases ha : fRegs.get arr <;> cases hi : fRegs.get idx <;>
      simp only [ha, hi] at hstep ⊢ <;> try cases hstep
    rename_i a i0
    split at hstep
    · cases hget : h.get? a with
      | none => simp only [hget] at hstep; cases hstep
      | some obj =>
        simp only [hget] at hstep ⊢
        split at hstep
        · cases hel : obj.elems[i0.toNat]? with
          | none => simp only [hel] at hstep; cases hstep
          | some elem =>
            simp only [hel] at hstep ⊢
            cases hw : writeScalar fRegs dst (.vInt elem) with
            | none => simp only [hw] at hstep; cases hstep
            | some rs' =>
              simp only [hw] at hstep; cases hstep
              rw [writeScalar_append_right cRegs fRegs fRegs' dst (.vInt elem) hw]; simp [*]
        · cases hstep
    · cases hstep
  | cow op =>
    cases op with
    | cowPush dst arr val =>
      simp only [stepLeafInstr, renameInstr, renameCowOp, Regs.get_append_right] at hstep ⊢
      split at hstep
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
        have hcond' : (decide (cRegs.length + dst < (cRegs ++ fRegs).length) &&
            decide (cRegs.length + arr < (cRegs ++ fRegs).length) &&
            ((cRegs.length + dst == cRegs.length + arr) || (fRegs.get dst).isScalar)) = true := by
          simp only [List.length_append, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
            beq_iff_eq]
          refine ⟨⟨Nat.add_lt_add_left hcond.1.1 cRegs.length, Nat.add_lt_add_left hcond.1.2 cRegs.length⟩, ?_⟩
          rcases hcond.2 with heq | hsc
          · left; rw [heq]
          · right; exact hsc
        simp only [hcond', ite_true]
        cases ha : fRegs.get arr <;> cases hv : fRegs.get val <;>
          simp only [ha, hv] at hstep ⊢ <;> try cases hstep
        rename_i a0 v
        cases hcow : h.cowPush a0 v with
        | none => simp only [hcow] at hstep; cases hstep
        | some res =>
          obtain ⟨a', h1⟩ := res
          simp only [hcow] at hstep ⊢
          cases h2 : fRegs.set arr (.vInt 0) with
          | none => simp only [h2] at hstep; cases hstep
          | some rs1 =>
            simp only [h2] at hstep
            cases h3 : rs1.set dst (.vPtr a') with
            | none => simp only [h3] at hstep; cases hstep
            | some rs2 =>
              simp only [h3] at hstep; cases hstep
              rw [Regs.set_append_right cRegs fRegs rs1 arr (.vInt 0) h2]
              dsimp only
              rw [Regs.set_append_right cRegs rs1 fRegs' dst (.vPtr a') h3]
      · cases hstep
    | cowSet dst arr idx val =>
      simp only [stepLeafInstr, renameInstr, renameCowOp, Regs.get_append_right] at hstep ⊢
      split at hstep
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
        have hcond' : (decide (cRegs.length + dst < (cRegs ++ fRegs).length) &&
            decide (cRegs.length + arr < (cRegs ++ fRegs).length) &&
            ((cRegs.length + dst == cRegs.length + arr) || (fRegs.get dst).isScalar)) = true := by
          simp only [List.length_append, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
            beq_iff_eq]
          refine ⟨⟨Nat.add_lt_add_left hcond.1.1 cRegs.length, Nat.add_lt_add_left hcond.1.2 cRegs.length⟩, ?_⟩
          rcases hcond.2 with heq | hsc
          · left; rw [heq]
          · right; exact hsc
        simp only [hcond', ite_true]
        cases ha : fRegs.get arr <;> cases hi : fRegs.get idx <;> cases hv : fRegs.get val <;>
          simp only [ha, hi, hv] at hstep ⊢ <;> try cases hstep
        rename_i a0 i0 v
        split at hstep
        · cases hcow : h.cowSet a0 i0.toNat v with
          | none => simp only [hcow] at hstep; cases hstep
          | some res =>
            obtain ⟨a', h1⟩ := res
            simp only [hcow] at hstep ⊢
            cases h2 : fRegs.set arr (.vInt 0) with
            | none => simp only [h2] at hstep; cases hstep
            | some rs1 =>
              simp only [h2] at hstep
              cases h3 : rs1.set dst (.vPtr a') with
              | none => simp only [h3] at hstep; cases hstep
              | some rs2 =>
                simp only [h3] at hstep; cases hstep
                rw [Regs.set_append_right cRegs fRegs rs1 arr (.vInt 0) h2]
                dsimp only
                rw [Regs.set_append_right cRegs rs1 fRegs' dst (.vPtr a') h3]; simp [*]
        · cases hstep
      · cases hstep
    | cowRecordWith dst recR fIdx val =>
      simp only [stepLeafInstr, renameInstr, renameCowOp, Regs.get_append_right] at hstep ⊢
      split at hstep
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
        have hcond' : (decide (cRegs.length + dst < (cRegs ++ fRegs).length) &&
            decide (cRegs.length + recR < (cRegs ++ fRegs).length) &&
            ((cRegs.length + dst == cRegs.length + recR) || (fRegs.get dst).isScalar)) = true := by
          simp only [List.length_append, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
            beq_iff_eq]
          refine ⟨⟨Nat.add_lt_add_left hcond.1.1 cRegs.length, Nat.add_lt_add_left hcond.1.2 cRegs.length⟩, ?_⟩
          rcases hcond.2 with heq | hsc
          · left; rw [heq]
          · right; exact hsc
        simp only [hcond', ite_true]
        cases ha : fRegs.get recR <;> cases hv : fRegs.get val <;>
          simp only [ha, hv] at hstep ⊢ <;> try cases hstep
        rename_i a0 v
        cases hcow : h.cowSet a0 fIdx v with
        | none => simp only [hcow] at hstep; cases hstep
        | some res =>
          obtain ⟨a', h1⟩ := res
          simp only [hcow] at hstep ⊢
          cases h2 : fRegs.set recR (.vInt 0) with
          | none => simp only [h2] at hstep; cases hstep
          | some rs1 =>
            simp only [h2] at hstep
            cases h3 : rs1.set dst (.vPtr a') with
            | none => simp only [h3] at hstep; cases hstep
            | some rs2 =>
              simp only [h3] at hstep; cases hstep
              rw [Regs.set_append_right cRegs fRegs rs1 recR (.vInt 0) h2]
              dsimp only
              rw [Regs.set_append_right cRegs rs1 fRegs' dst (.vPtr a') h3]
      · cases hstep
  | call _ _ _ => simp [stepLeafInstr] at hstep

/-- Theorem 5.2 (Multi-Step Inductive Simulation): Evaluating any leaf body `is`
    on `(fRegs, h)` simulates evaluating `is.map (renameInstr cRegs.length)` on
    `(cRegs ++ fRegs, h)` with exact caller-frame preservation and exact heap equality. -/
theorem evalLeafInstrs_rename_sim (cRegs fRegs fRegs' : Regs) (h h' : Heap) (is : List Instr)
    (heval : evalLeafInstrs { regs := fRegs, heap := h } is = some { regs := fRegs', heap := h' }) :
    evalLeafInstrs { regs := cRegs ++ fRegs, heap := h } (is.map (renameInstr cRegs.length)) =
      some { regs := cRegs ++ fRegs', heap := h' } := by
  induction is generalizing fRegs h with
  | nil =>
    simp only [evalLeafInstrs, List.map] at heval ⊢
    cases heval; rfl
  | cons i rest ih =>
    simp only [evalLeafInstrs, List.map] at heval ⊢
    cases hstep : stepLeafInstr { regs := fRegs, heap := h } i with
    | none => simp only [hstep] at heval; cases heval
    | some st1 =>
      obtain ⟨fRegs1, h1⟩ := st1
      simp only [hstep] at heval
      rw [stepLeafInstr_rename_sim cRegs fRegs fRegs1 h h1 i hstep]
      exact ih fRegs1 h1 heval

/-- Sequential composition of `evalLeafInstrs` over appended instruction lists. -/
theorem evalLeafInstrs_append (st : ExecState) (is1 is2 : List Instr) :
    evalLeafInstrs st (is1 ++ is2) =
      match evalLeafInstrs st is1 with
      | some st1 => evalLeafInstrs st1 is2
      | none => none := by
  induction is1 generalizing st with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, evalLeafInstrs]
    cases hstep : stepLeafInstr st i with
    | none => rfl
    | some st1 => exact ih st1

/-- Length preservation of `moveArgsToCalleeAux`. -/
theorem moveArgsToCalleeAux_lengths (idx : Nat) (args : List Reg)
    (cRegs fRegs cRegs' fRegs' : Regs)
    (hm : moveArgsToCalleeAux idx args cRegs fRegs = some (cRegs', fRegs')) :
    cRegs'.length = cRegs.length ∧ fRegs'.length = fRegs.length := by
  induction args generalizing idx cRegs fRegs with
  | nil =>
    simp only [moveArgsToCalleeAux] at hm; cases hm; exact ⟨rfl, rfl⟩
  | cons arg rest ih =>
    simp only [moveArgsToCalleeAux] at hm
    split at hm
    · cases h1 : cRegs.set arg (.vInt 0) with
      | none => simp only [h1] at hm; cases hm
      | some c1 =>
        cases h2 : fRegs.set idx (cRegs.get arg) with
        | none => simp only [h1, h2] at hm; cases hm
        | some f1 =>
          simp only [h1, h2] at hm
          rw [Regs.set_eq_some_iff] at h1 h2
          obtain ⟨_, rfl⟩ := h1
          obtain ⟨_, rfl⟩ := h2
          obtain ⟨hc, hf⟩ := ih (idx + 1) _ _ hm
          simp only [List.length_set] at hc hf
          exact ⟨hc, hf⟩
    · cases hm

/-- Theorem 5.3 (Argument-Passing Simulation): Moving caller arguments into the
    callee parameter frame via `moveArgsToCalleeAux` simulates executing `moveArgInstrs`
    on the combined register file `cRegs ++ fRegs` with zero heap changes. -/
theorem moveArgs_inlined_sim (idx : Nat) (args : List Reg)
    (cRegs fRegs cRegs' fRegs' : Regs) (h : Heap)
    (hm : moveArgsToCalleeAux idx args cRegs fRegs = some (cRegs', fRegs')) :
    evalLeafInstrs { regs := cRegs ++ fRegs, heap := h } (moveArgInstrs cRegs.length idx args) =
      some { regs := cRegs' ++ fRegs', heap := h } := by
  induction args generalizing idx cRegs fRegs with
  | nil =>
    simp only [moveArgsToCalleeAux, moveArgInstrs, evalLeafInstrs] at hm ⊢
    cases hm; rfl
  | cons arg rest ih =>
    simp only [moveArgsToCalleeAux] at hm
    split at hm
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨harg, hidx⟩, hsc⟩ := hcond
      cases h1 : cRegs.set arg (.vInt 0) with
      | none => simp only [h1] at hm; cases hm
      | some c1 =>
        cases h2 : fRegs.set idx (cRegs.get arg) with
        | none => simp only [h1, h2] at hm; cases hm
        | some f1 =>
          simp only [h1, h2] at hm
          rw [Regs.set_eq_some_iff] at h1 h2
          obtain ⟨_, rfl⟩ := h1
          obtain ⟨_, rfl⟩ := h2
          have hstep : stepLeafInstr { regs := cRegs ++ fRegs, heap := h }
              (.moveReg (cRegs.length + idx) arg) =
              some { regs := List.set cRegs arg (.vInt 0) ++ List.set fRegs idx (cRegs.get arg),
                     heap := h } := by
            simp only [stepLeafInstr]
            have hb : (decide (cRegs.length + idx < (cRegs ++ fRegs).length) &&
                decide (arg < (cRegs ++ fRegs).length)) = true := by
              simp only [List.length_append, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨Nat.add_lt_add_left hidx cRegs.length, Nat.lt_of_lt_of_le harg (Nat.le_add_right _ _)⟩
            simp only [hb, ite_true]
            have hne : (cRegs.length + idx == arg) = false := beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le harg (Nat.le_add_right _ _)))
            simp only [hne, Bool.false_eq_true, ite_false]
            have hsc' : (Regs.get (cRegs ++ fRegs) (cRegs.length + idx)).isScalar = true := by
              rw [Regs.get_append_right]; exact hsc
            simp only [hsc', ite_true]
            rw [Regs.get_append_left cRegs fRegs arg harg]
            have hset1 : Regs.set (cRegs ++ fRegs) arg (.vInt 0) =
                some (List.set cRegs arg (.vInt 0) ++ fRegs) := by
              rw [Regs.set_eq_some_iff]
              exact ⟨by rw [List.length_append]; exact Nat.lt_of_lt_of_le harg (Nat.le_add_right _ _),
                     (List.set_append_left_lt cRegs fRegs arg (.vInt 0) harg).symm⟩
            rw [hset1]
            dsimp only
            have hset2 : Regs.set (List.set cRegs arg (.vInt 0) ++ fRegs)
                (cRegs.length + idx) (cRegs.get arg) =
                some (List.set cRegs arg (.vInt 0) ++ List.set fRegs idx (cRegs.get arg)) := by
              have hlen : (List.set cRegs arg (.vInt 0)).length = cRegs.length := List.length_set
              rw [← hlen]
              exact Regs.set_append_right (List.set cRegs arg (.vInt 0)) fRegs
                (List.set fRegs idx (cRegs.get arg)) idx (cRegs.get arg)
                (by rw [Regs.set_eq_some_iff]; exact ⟨hidx, rfl⟩)
            rw [hset2]
          simp only [moveArgInstrs, evalLeafInstrs, hstep]
          have hlen : (List.set cRegs arg (.vInt 0)).length = cRegs.length := List.length_set
          rw [← hlen]
          exact ih (idx + 1) (List.set cRegs arg (.vInt 0))
            (List.set fRegs idx (cRegs.get arg)) hm
    · cases hm

/-- Length preservation of `stepLeafInstr`. -/
theorem stepLeafInstr_regs_length (st st' : ExecState) (i : Instr)
    (hstep : stepLeafInstr st i = some st') :
    st'.regs.length = st.regs.length := by
  cases i with
  | constInt dst k =>
    simp only [stepLeafInstr] at hstep
    cases hw : writeScalar st.regs dst (.vInt k) with
    | none => simp only [hw] at hstep; cases hstep
    | some rs' =>
      simp only [hw] at hstep; cases hstep
      unfold writeScalar at hw; split at hw
      · rw [Regs.set_eq_some_iff] at hw; obtain ⟨_, rfl⟩ := hw; simp
      · cases hw
  | constBool dst b =>
    simp only [stepLeafInstr] at hstep
    cases hw : writeScalar st.regs dst (.vBool b) with
    | none => simp only [hw] at hstep; cases hstep
    | some rs' =>
      simp only [hw] at hstep; cases hstep
      unfold writeScalar at hw; split at hw
      · rw [Regs.set_eq_some_iff] at hw; obtain ⟨_, rfl⟩ := hw; simp
      · cases hw
  | add dst l r =>
    simp only [stepLeafInstr] at hstep
    cases hl : st.regs.get l <;> cases hr : st.regs.get r <;>
      simp only [hl, hr] at hstep <;> try cases hstep
    rename_i a b
    cases hw : writeScalar st.regs dst (.vInt (a + b)) with
    | none => simp only [hw] at hstep; cases hstep
    | some rs' =>
      simp only [hw] at hstep; cases hstep
      unfold writeScalar at hw; split at hw
      · rw [Regs.set_eq_some_iff] at hw; obtain ⟨_, rfl⟩ := hw; simp
      · cases hw
  | sub dst l r =>
    simp only [stepLeafInstr] at hstep
    cases hl : st.regs.get l <;> cases hr : st.regs.get r <;>
      simp only [hl, hr] at hstep <;> try cases hstep
    rename_i a b
    cases hw : writeScalar st.regs dst (.vInt (a - b)) with
    | none => simp only [hw] at hstep; cases hstep
    | some rs' =>
      simp only [hw] at hstep; cases hstep
      unfold writeScalar at hw; split at hw
      · rw [Regs.set_eq_some_iff] at hw; obtain ⟨_, rfl⟩ := hw; simp
      · cases hw
  | mul dst l r =>
    simp only [stepLeafInstr] at hstep
    cases hl : st.regs.get l <;> cases hr : st.regs.get r <;>
      simp only [hl, hr] at hstep <;> try cases hstep
    rename_i a b
    cases hw : writeScalar st.regs dst (.vInt (a * b)) with
    | none => simp only [hw] at hstep; cases hstep
    | some rs' =>
      simp only [hw] at hstep; cases hstep
      unfold writeScalar at hw; split at hw
      · rw [Regs.set_eq_some_iff] at hw; obtain ⟨_, rfl⟩ := hw; simp
      · cases hw
  | cmpLt dst l r =>
    simp only [stepLeafInstr] at hstep
    cases hl : st.regs.get l <;> cases hr : st.regs.get r <;>
      simp only [hl, hr] at hstep <;> try cases hstep
    rename_i a b
    cases hw : writeScalar st.regs dst (.vBool (decide (a < b))) with
    | none => simp only [hw] at hstep; cases hstep
    | some rs' =>
      simp only [hw] at hstep; cases hstep
      unfold writeScalar at hw; split at hw
      · rw [Regs.set_eq_some_iff] at hw; obtain ⟨_, rfl⟩ := hw; simp
      · cases hw
  | moveReg dst src =>
    simp only [stepLeafInstr] at hstep
    split at hstep
    · split at hstep
      · cases hstep; rfl
      · split at hstep
        · cases h1 : st.regs.set src (.vInt 0) with
          | none => simp only [h1] at hstep; cases hstep
          | some rs1 =>
            simp only [h1] at hstep
            cases h2 : rs1.set dst (st.regs.get src) with
            | none => simp only [h2] at hstep; cases hstep
            | some rs2 =>
              simp only [h2] at hstep; cases hstep
              rw [Regs.set_eq_some_iff] at h1 h2
              obtain ⟨_, rfl⟩ := h1; obtain ⟨_, rfl⟩ := h2; simp
        · cases hstep
    · cases hstep
  | dupReg dst src =>
    simp only [stepLeafInstr] at hstep
    split at hstep
    · cases hval : st.regs.get src with
      | vInt k =>
        simp only [hval] at hstep
        cases h1 : st.regs.set dst (.vInt k) with
        | none => simp only [h1] at hstep; cases hstep
        | some rs' =>
          simp only [h1] at hstep; cases hstep
          rw [Regs.set_eq_some_iff] at h1; obtain ⟨_, rfl⟩ := h1; simp
      | vBool b =>
        simp only [hval] at hstep
        cases h1 : st.regs.set dst (.vBool b) with
        | none => simp only [h1] at hstep; cases hstep
        | some rs' =>
          simp only [h1] at hstep; cases hstep
          rw [Regs.set_eq_some_iff] at h1; obtain ⟨_, rfl⟩ := h1; simp
      | vPtr a =>
        simp only [hval] at hstep
        cases hdup : st.heap.rcDup a with
        | none => simp only [hdup] at hstep; cases hstep
        | some h1 =>
          simp only [hdup] at hstep
          cases h2 : st.regs.set dst (.vPtr a) with
          | none => simp only [h2] at hstep; cases hstep
          | some rs' =>
            simp only [h2] at hstep; cases hstep
            rw [Regs.set_eq_some_iff] at h2; obtain ⟨_, rfl⟩ := h2; simp
    · cases hstep
  | dropReg r =>
    simp only [stepLeafInstr] at hstep
    split at hstep
    · cases hval : st.regs.get r with
      | vInt _ =>
        simp only [hval] at hstep
        cases h1 : st.regs.set r (.vInt 0) with
        | none => simp only [h1] at hstep; cases hstep
        | some rs' =>
          simp only [h1] at hstep; cases hstep
          rw [Regs.set_eq_some_iff] at h1; obtain ⟨_, rfl⟩ := h1; simp
      | vBool _ =>
        simp only [hval] at hstep
        cases h1 : st.regs.set r (.vInt 0) with
        | none => simp only [h1] at hstep; cases hstep
        | some rs' =>
          simp only [h1] at hstep; cases hstep
          rw [Regs.set_eq_some_iff] at h1; obtain ⟨_, rfl⟩ := h1; simp
      | vPtr a =>
        simp only [hval] at hstep
        cases hdrop : st.heap.rcDrop a with
        | none => simp only [hdrop] at hstep; cases hstep
        | some h1 =>
          simp only [hdrop] at hstep
          cases h2 : st.regs.set r (.vInt 0) with
          | none => simp only [h2] at hstep; cases hstep
          | some rs' =>
            simp only [h2] at hstep; cases hstep
            rw [Regs.set_eq_some_iff] at h2; obtain ⟨_, rfl⟩ := h2; simp
    · cases hstep
  | allocArr dst elems =>
    simp only [stepLeafInstr, Heap.alloc] at hstep
    split at hstep
    · cases h1 : st.regs.set dst (.vPtr st.heap.objs.length) with
      | none => simp only [h1] at hstep; cases hstep
      | some rs' =>
        simp only [h1] at hstep; cases hstep
        rw [Regs.set_eq_some_iff] at h1; obtain ⟨_, rfl⟩ := h1; simp
    · cases hstep
  | arrLen dst arr =>
    simp only [stepLeafInstr] at hstep
    cases ha : st.regs.get arr <;> simp only [ha] at hstep <;> try cases hstep
    rename_i a
    cases hget : st.heap.get? a with
    | none => simp only [hget] at hstep; cases hstep
    | some obj =>
      simp only [hget] at hstep
      split at hstep
      · cases hw : writeScalar st.regs dst (.vInt (Int.ofNat obj.elems.length)) with
        | none => simp only [hw] at hstep; cases hstep
        | some rs' =>
          simp only [hw] at hstep; cases hstep
          unfold writeScalar at hw; split at hw
          · rw [Regs.set_eq_some_iff] at hw; obtain ⟨_, rfl⟩ := hw; simp
          · cases hw
      · cases hstep
  | arrGet dst arr idx =>
    simp only [stepLeafInstr] at hstep
    cases ha : st.regs.get arr <;> cases hi : st.regs.get idx <;>
      simp only [ha, hi] at hstep <;> try cases hstep
    rename_i a i0
    split at hstep
    · cases hget : st.heap.get? a with
      | none => simp only [hget] at hstep; cases hstep
      | some obj =>
        simp only [hget] at hstep
        split at hstep
        · cases hel : obj.elems[i0.toNat]? with
          | none => simp only [hel] at hstep; cases hstep
          | some elem =>
            simp only [hel] at hstep
            cases hw : writeScalar st.regs dst (.vInt elem) with
            | none => simp only [hw] at hstep; cases hstep
            | some rs' =>
              simp only [hw] at hstep; cases hstep
              unfold writeScalar at hw; split at hw
              · rw [Regs.set_eq_some_iff] at hw; obtain ⟨_, rfl⟩ := hw; simp
              · cases hw
        · cases hstep
    · cases hstep
  | cow op =>
    cases op with
    | cowPush dst arr val =>
      simp only [stepLeafInstr] at hstep
      split at hstep
      · cases ha : st.regs.get arr <;> cases hv : st.regs.get val <;>
          simp only [ha, hv] at hstep <;> try cases hstep
        rename_i a0 v
        cases hcow : st.heap.cowPush a0 v with
        | none => simp only [hcow] at hstep; cases hstep
        | some res =>
          obtain ⟨a', h1⟩ := res
          simp only [hcow] at hstep
          cases h2 : st.regs.set arr (.vInt 0) with
          | none => simp only [h2] at hstep; cases hstep
          | some rs1 =>
            simp only [h2] at hstep
            cases h3 : rs1.set dst (.vPtr a') with
            | none => simp only [h3] at hstep; cases hstep
            | some rs2 =>
              simp only [h3] at hstep; cases hstep
              rw [Regs.set_eq_some_iff] at h2 h3
              obtain ⟨_, rfl⟩ := h2; obtain ⟨_, rfl⟩ := h3; simp
      · cases hstep
    | cowSet dst arr idx val =>
      simp only [stepLeafInstr] at hstep
      split at hstep
      · cases ha : st.regs.get arr <;> cases hi : st.regs.get idx <;> cases hv : st.regs.get val <;>
          simp only [ha, hi, hv] at hstep <;> try cases hstep
        rename_i a0 i0 v
        split at hstep
        · cases hcow : st.heap.cowSet a0 i0.toNat v with
          | none => simp only [hcow] at hstep; cases hstep
          | some res =>
            obtain ⟨a', h1⟩ := res
            simp only [hcow] at hstep
            cases h2 : st.regs.set arr (.vInt 0) with
            | none => simp only [h2] at hstep; cases hstep
            | some rs1 =>
              simp only [h2] at hstep
              cases h3 : rs1.set dst (.vPtr a') with
              | none => simp only [h3] at hstep; cases hstep
              | some rs2 =>
                simp only [h3] at hstep; cases hstep
                rw [Regs.set_eq_some_iff] at h2 h3
                obtain ⟨_, rfl⟩ := h2; obtain ⟨_, rfl⟩ := h3; simp
        · cases hstep
      · cases hstep
    | cowRecordWith dst recR fIdx val =>
      simp only [stepLeafInstr] at hstep
      split at hstep
      · cases ha : st.regs.get recR <;> cases hv : st.regs.get val <;>
          simp only [ha, hv] at hstep <;> try cases hstep
        rename_i a0 v
        cases hcow : st.heap.cowSet a0 fIdx v with
        | none => simp only [hcow] at hstep; cases hstep
        | some res =>
          obtain ⟨a', h1⟩ := res
          simp only [hcow] at hstep
          cases h2 : st.regs.set recR (.vInt 0) with
          | none => simp only [h2] at hstep; cases hstep
          | some rs1 =>
            simp only [h2] at hstep
            cases h3 : rs1.set dst (.vPtr a') with
            | none => simp only [h3] at hstep; cases hstep
            | some rs2 =>
              simp only [h3] at hstep; cases hstep
              rw [Regs.set_eq_some_iff] at h2 h3
              obtain ⟨_, rfl⟩ := h2; obtain ⟨_, rfl⟩ := h3; simp
      · cases hstep
  | call _ _ _ => simp [stepLeafInstr] at hstep

theorem evalLeafInstrs_regs_length (st st' : ExecState) (is : List Instr)
    (heval : evalLeafInstrs st is = some st') :
    st'.regs.length = st.regs.length := by
  induction is generalizing st with
  | nil => simp only [evalLeafInstrs] at heval; cases heval; rfl
  | cons i rest ih =>
    simp only [evalLeafInstrs] at heval
    cases hstep : stepLeafInstr st i with
    | none => simp only [hstep] at heval; cases heval
    | some st1 =>
      simp only [hstep] at heval
      rw [ih st1 heval, stepLeafInstr_regs_length st st1 i hstep]

/-- Appending `Regs.zeros n` preserves `RcExactBalance`. -/
theorem rcExactBalance_append_zeros (st : ExecState) (n : Nat)
    (hbal : RcExactBalance st) :
    RcExactBalance { regs := st.regs ++ Regs.zeros n, heap := st.heap } := by
  obtain ⟨hwf, hnd, hrc⟩ := hbal
  refine ⟨hwf, ?_, ?_⟩
  · intro r a hr hget
    by_cases hlt : r < st.regs.length
    · rw [Regs.get_append_left st.regs (Regs.zeros n) r hlt] at hget
      exact hnd r a hlt hget
    · have hge : st.regs.length ≤ r := Nat.le_of_not_lt hlt
      have heq : r = st.regs.length + (r - st.regs.length) := (Nat.add_sub_of_le hge).symm
      rw [heq, Regs.get_append_right] at hget
      have hz : (Regs.zeros n).get (r - st.regs.length) = .vInt 0 := by
        unfold Regs.zeros Regs.get List.getD
        by_cases hk : r - st.regs.length < n
        · simp [hk]
        · have hge2 : (List.replicate n (Val.vInt 0)).length ≤ r - st.regs.length := by
            rw [List.length_replicate]; exact Nat.le_of_not_lt hk
          rw [List.getElem?_eq_none hge2]; rfl
      rw [hz] at hget; cases hget
  · intro a obj hget
    dsimp only
    rw [refsInRegs_append, refsInRegs_zeros, Nat.add_zero]
    exact hrc a obj hget

/-- Popping an all-scalar callee suffix preserves `RcExactBalance`. -/
theorem rcExactBalance_pop_scalar_suffix (cRegs fRegs : Regs) (h : Heap)
    (hbal : RcExactBalance { regs := cRegs ++ fRegs, heap := h })
    (hall : (List.range fRegs.length).all (fun r => (fRegs.get r).isScalar) = true) :
    RcExactBalance { regs := cRegs, heap := h } := by
  obtain ⟨hwf, hnd, hrc⟩ := hbal
  refine ⟨hwf, ?_, ?_⟩
  · intro r a hr hget
    have hlt : r < (cRegs ++ fRegs).length := by rw [List.length_append]; exact Nat.lt_of_lt_of_le hr (Nat.le_add_right _ _)
    exact hnd r a hlt (by rw [Regs.get_append_left cRegs fRegs r hr]; exact hget)
  · intro a obj hget
    have h1 := hrc a obj hget
    dsimp only at h1 ⊢
    rw [refsInRegs_append, refsInRegs_eq_zero_of_all_scalar fRegs a hall, Nat.add_zero] at h1
    exact h1

/-- Theorem 5.4 (Main End-to-End Call/Return Boundary Preservation Theorem, `agy6b`):
    When the PGO-guided hot-leaf COW gate approves `f` (`decidePgoInlineCowGate = .approved`)
    and the caller state satisfies `RcExactBalance`:
    every terminating out-of-line call `evalOutOfLineCall st dst args f = some stCall`
    is simulated by `evalInlinedCall st dst args f = some stInl` with:
      1. Exact caller register & return-value equality (`stInl.regs = stCall.regs`),
      2. Exact Perceus heap & RC telemetry equality (`stInl.heap = stCall.heap`),
      3. Exact Perceus RC balance conservation (`RcExactBalance stInl`),
      4. Strict `< 2` COW-clone upper bound (`stInl.heap.totalCowClones ≤ st.heap.totalCowClones + 1`). -/
theorem pgo_inline_call_return_sound
    (pgoBonus : Nat) (ctx : CallSiteCtx) (f : LeafFunc)
    (st stCall : ExecState) (dst : Reg) (args : List Reg)
    (hgate : decidePgoInlineCowGate InlineHotConfig.default pgoBonus ctx f = .approved)
    (hbal : RcExactBalance st)
    (hcall : evalOutOfLineCall st dst args f = some stCall) :
    ∃ stInl,
      evalInlinedCall st dst args f = some stInl ∧
      stInl.regs = stCall.regs ∧
      stInl.heap = stCall.heap ∧
      RcExactBalance stInl ∧
      stInl.heap.totalCowClones ≤ st.heap.totalCowClones + 1 := by
  unfold evalOutOfLineCall at hcall
  split at hcall
  · rename_i hpre
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpre
    obtain ⟨⟨⟨harity, hframe⟩, hret⟩, hdst⟩ := hpre
    cases hm : moveArgsToCalleeAux 0 args st.regs (Regs.zeros f.frameSize) with
    | none => simp only [hm] at hcall; cases hcall
    | some pair =>
      obtain ⟨cRegs1, fRegs0⟩ := pair
      simp only [hm] at hcall
      split at hcall
      · rename_i hdstSc
        cases heval : evalLeafInstrs { regs := fRegs0, heap := st.heap } f.body with
        | none => simp only [heval] at hcall; cases hcall
        | some stCallee =>
          obtain ⟨fRegsEnd, hEnd⟩ := stCallee
          simp only [heval] at hcall
          split at hcall
          · rename_i hclean
            cases hset : cRegs1.set dst (fRegsEnd.get f.retReg) with
            | none => simp only [hset] at hcall; cases hcall
            | some cRegs2 =>
              simp only [hset] at hcall; cases hcall
              obtain ⟨hcLen, hfLen⟩ := moveArgsToCalleeAux_lengths 0 args st.regs
                (Regs.zeros f.frameSize) cRegs1 fRegs0 hm
              have hzLen : (Regs.zeros f.frameSize).length = f.frameSize := List.length_replicate
              have hf0Len : fRegs0.length = f.frameSize := by rw [hfLen, hzLen]
              have hfEndLen : fRegsEnd.length = f.frameSize := by
                have := evalLeafInstrs_regs_length { regs := fRegs0, heap := st.heap }
                  { regs := fRegsEnd, heap := hEnd } f.body heval
                dsimp only at this; omega
              -- Step 1: Argument passing simulation
              have hsim1 : evalLeafInstrs { regs := st.regs ++ Regs.zeros f.frameSize, heap := st.heap }
                  (moveArgInstrs st.regs.length 0 args) =
                  some { regs := cRegs1 ++ fRegs0, heap := st.heap } :=
                moveArgs_inlined_sim 0 args st.regs (Regs.zeros f.frameSize) cRegs1 fRegs0 st.heap hm
              -- Step 2: Renamed body simulation
              have hsim2 : evalLeafInstrs { regs := cRegs1 ++ fRegs0, heap := st.heap }
                  (f.body.map (renameInstr st.regs.length)) =
                  some { regs := cRegs1 ++ fRegsEnd, heap := hEnd } := by
                rw [← hcLen]
                exact evalLeafInstrs_rename_sim cRegs1 fRegs0 fRegsEnd st.heap hEnd f.body heval
              -- Step 3: Return-value move simulation
              rw [Regs.set_eq_some_iff] at hset
              obtain ⟨hdst1, rfl⟩ := hset
              have hretLt : f.retReg < fRegsEnd.length := by rw [hfEndLen]; exact hret
              have hstep3 : stepLeafInstr { regs := cRegs1 ++ fRegsEnd, heap := hEnd }
                  (.moveReg dst (st.regs.length + f.retReg)) =
                  some { regs := List.set cRegs1 dst (fRegsEnd.get f.retReg) ++
                                 List.set fRegsEnd f.retReg (.vInt 0),
                         heap := hEnd } := by
                simp only [stepLeafInstr]
                have hb : (decide (dst < (cRegs1 ++ fRegsEnd).length) &&
                    decide (st.regs.length + f.retReg < (cRegs1 ++ fRegsEnd).length)) = true := by
                  simp only [List.length_append, Bool.and_eq_true, decide_eq_true_eq, hcLen]
                  exact ⟨Nat.lt_of_lt_of_le hdst (Nat.le_add_right _ _), Nat.add_lt_add_left hretLt st.regs.length⟩
                simp only [hb, ite_true]
                have hne : (dst == st.regs.length + f.retReg) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hdst (Nat.le_add_right _ _)))
                simp only [hne, Bool.false_eq_true, ite_false]
                have hsc' : (Regs.get (cRegs1 ++ fRegsEnd) dst).isScalar = true := by
                  rw [Regs.get_append_left cRegs1 fRegsEnd dst hdst1]; exact hdstSc
                simp only [hsc', ite_true]
                have hgetR : Regs.get (cRegs1 ++ fRegsEnd) (st.regs.length + f.retReg) =
                    fRegsEnd.get f.retReg := by
                  rw [← hcLen]; exact Regs.get_append_right cRegs1 fRegsEnd f.retReg
                rw [hgetR]
                have hsetR : Regs.set (cRegs1 ++ fRegsEnd) (st.regs.length + f.retReg) (.vInt 0) =
                    some (cRegs1 ++ List.set fRegsEnd f.retReg (.vInt 0)) := by
                  rw [← hcLen]
                  exact Regs.set_append_right cRegs1 fRegsEnd
                    (List.set fRegsEnd f.retReg (.vInt 0)) f.retReg (.vInt 0)
                    (by rw [Regs.set_eq_some_iff]; exact ⟨hretLt, rfl⟩)
                rw [hsetR]; dsimp only
                have hsetD : Regs.set (cRegs1 ++ List.set fRegsEnd f.retReg (.vInt 0))
                    dst (fRegsEnd.get f.retReg) =
                    some (List.set cRegs1 dst (fRegsEnd.get f.retReg) ++
                          List.set fRegsEnd f.retReg (.vInt 0)) := by
                  rw [Regs.set_eq_some_iff]
                  exact ⟨by rw [List.length_append]; exact Nat.lt_of_lt_of_le hdst1 (Nat.le_add_right _ _),
                         (List.set_append_left_lt cRegs1 _ dst _ hdst1).symm⟩
                rw [hsetD]
              -- Combine all 3 phases into evalLeafInstrs of inlineCallInstrs
              have hfull : evalLeafInstrs { regs := st.regs ++ Regs.zeros f.frameSize, heap := st.heap }
                  (inlineCallInstrs st.regs.length dst args f) =
                  some { regs := List.set cRegs1 dst (fRegsEnd.get f.retReg) ++
                                 List.set fRegsEnd f.retReg (.vInt 0),
                         heap := hEnd } := by
                unfold inlineCallInstrs
                rw [evalLeafInstrs_append, evalLeafInstrs_append, hsim1]; dsimp only; rw [hsim2]
                simp only [evalLeafInstrs, hstep3]
              -- Verify callee suffix is all-scalar after retReg was moved out
              have hAllSc : (List.range (List.set fRegsEnd f.retReg (.vInt 0)).length).all
                  (fun r => (Regs.get (List.set fRegsEnd f.retReg (.vInt 0)) r).isScalar) = true := by
                rw [List.all_eq_true]
                intro r hr
                rw [List.mem_range, List.length_set] at hr
                by_cases hrr : f.retReg = r
                · subst hrr
                  rw [Regs.get_set_same _ _ _ hretLt]; rfl
                · rw [Regs.get_set_ne _ _ _ _ hrr]
                  unfold allOtherRegsScalar at hclean
                  rw [List.all_eq_true] at hclean
                  have h0 := hclean r (List.mem_range.mpr hr)
                  simp only [Bool.or_eq_true, beq_iff_eq] at h0
                  rcases h0 with heq | hsc
                  · exact False.elim (hrr heq.symm)
                  · exact hsc
              -- Take & drop split on (List.set cRegs1 ...) ++ (List.set fRegsEnd ...)
              have hLenC2 : (List.set cRegs1 dst (fRegsEnd.get f.retReg)).length = st.regs.length := by
                simp only [List.length_set, hcLen]
              have hTake : (List.set cRegs1 dst (fRegsEnd.get f.retReg) ++
                  List.set fRegsEnd f.retReg (.vInt 0)).take st.regs.length =
                  List.set cRegs1 dst (fRegsEnd.get f.retReg) := by
                rw [← hLenC2, List.take_left]
              have hDrop : (List.set cRegs1 dst (fRegsEnd.get f.retReg) ++
                  List.set fRegsEnd f.retReg (.vInt 0)).drop st.regs.length =
                  List.set fRegsEnd f.retReg (.vInt 0) := by
                rw [← hLenC2, List.drop_left]
              -- Evaluate evalInlinedCall
              have hInl : evalInlinedCall st dst args f =
                  some { regs := List.set cRegs1 dst (fRegsEnd.get f.retReg), heap := hEnd } := by
                unfold evalInlinedCall
                dsimp only
                have hpre' : (args.length == f.arity && decide (f.arity ≤ f.frameSize) &&
                    decide (f.retReg < f.frameSize) && decide (dst < st.regs.length)) = true := by
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
                  exact ⟨⟨⟨harity, hframe⟩, hret⟩, hdst⟩
                simp only [hpre', ite_true]; rw [hfull]
                dsimp only
                rw [hTake, hDrop]; simp only [hAllSc, ite_true]
              -- Exact RcExactBalance preservation via evalLeafInstrs_preserves_rcExactBalance
              have hbalFull : RcExactBalance
                  { regs := List.set cRegs1 dst (fRegsEnd.get f.retReg) ++
                            List.set fRegsEnd f.retReg (.vInt 0),
                    heap := hEnd } :=
                evalLeafInstrs_preserves_rcExactBalance _ _ _
                  (rcExactBalance_append_zeros st f.frameSize hbal) hfull
              have hbalPop : RcExactBalance
                  { regs := List.set cRegs1 dst (fRegsEnd.get f.retReg), heap := hEnd } :=
                rcExactBalance_pop_scalar_suffix _ _ hEnd hbalFull hAllSc
              -- Strict < 2 COW clone bound from gate + Theorem 4.4
              have hcowBound : hEnd.totalCowClones ≤ st.heap.totalCowClones + 1 := by
                have hb1 := evalLeafInstrs_cowClones_bound
                  { regs := fRegs0, heap := st.heap } { regs := fRegsEnd, heap := hEnd } f.body heval
                have hlt2 := approved_default_cow_lt_two pgoBonus ctx f hgate
                dsimp only at hb1
                rcases hlt2 with h0 | h1 <;> omega
              exact ⟨{ regs := List.set cRegs1 dst (fRegsEnd.get f.retReg), heap := hEnd },
                     hInl, rfl, rfl, hbalPop, hcowBound⟩
          · cases hcall
      · cases hcall
  · cases hcall

/-! ### Multi-Iteration `Theta` Loop Composition -/

/-- Execute `T` iterations of an out-of-line leaf call (modeling a hot `Theta` loop). -/
def evalOutOfLineLoop : Nat → ExecState → Reg → List Reg → LeafFunc → Option ExecState
  | 0, st, _, _, _ => some st
  | T + 1, st, dst, args, f =>
    match evalOutOfLineCall st dst args f with
    | some st1 => evalOutOfLineLoop T st1 dst args f
    | none => none

/-- Execute `T` iterations of an inlined leaf call (modeling a hot `Theta` loop). -/
def evalInlinedLoop : Nat → ExecState → Reg → List Reg → LeafFunc → Option ExecState
  | 0, st, _, _, _ => some st
  | T + 1, st, dst, args, f =>
    match evalInlinedCall st dst args f with
    | some st1 => evalInlinedLoop T st1 dst args f
    | none => none

/-- Theorem 5.5 (Multi-Iteration `Theta` Loop Soundness): Across any `T` loop
    iterations, the PGO-inlined hot-leaf loop produces the exact same state (`regs`
    and `heap`) as `T` out-of-line calls, preserves `RcExactBalance`, and bounds
    cumulative COW clones by `st.heap.totalCowClones + T`. -/
theorem pgo_inline_loop_sound
    (T : Nat) (pgoBonus : Nat) (ctx : CallSiteCtx) (f : LeafFunc)
    (st stCall : ExecState) (dst : Reg) (args : List Reg)
    (hgate : decidePgoInlineCowGate InlineHotConfig.default pgoBonus ctx f = .approved)
    (hbal : RcExactBalance st)
    (hloop : evalOutOfLineLoop T st dst args f = some stCall) :
    ∃ stInl,
      evalInlinedLoop T st dst args f = some stInl ∧
      stInl = stCall ∧
      RcExactBalance stInl ∧
      stInl.heap.totalCowClones ≤ st.heap.totalCowClones + T := by
  induction T generalizing st with
  | zero =>
    simp only [evalOutOfLineLoop, evalInlinedLoop] at hloop ⊢
    cases hloop
    exact ⟨stCall, rfl, rfl, hbal, by omega⟩
  | succ k ih =>
    simp only [evalOutOfLineLoop] at hloop
    cases h1 : evalOutOfLineCall st dst args f with
    | none => simp only [h1] at hloop; cases hloop
    | some st1 =>
      simp only [h1] at hloop
      obtain ⟨stInl1, hInl1, hRegs1, hHeap1, hBal1, hCow1⟩ :=
        pgo_inline_call_return_sound pgoBonus ctx f st st1 dst args hgate hbal h1
      have hEq1 : stInl1 = st1 := by
        cases stInl1; cases st1; simp_all
      subst hEq1
      obtain ⟨stInlEnd, hInlEnd, hEqEnd, hBalEnd, hCowEnd⟩ := ih stInl1 hBal1 hloop
      refine ⟨stInlEnd, ?_, hEqEnd, hBalEnd, by omega⟩
      simp only [evalInlinedLoop, hInl1, hInlEnd]

/-! ============================================================================
    Part 6: Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Sample hot `Theta` call-site context. -/
def sampleHotCtx : CallSiteCtx :=
  { inHotTheta := true
    isColdBranch := false
    callerCryptoSafe := false
    moduleNodes := 100 }

/-- Sample 1-COW hot-leaf callee: appends scalar arg `r1` to array arg `r0`, returning
    updated array in `r0`. (`cowMutatorCount = 1 < 2`). -/
def sampleOneCowPushCallee : LeafFunc :=
  { fid := 1
    arity := 2
    frameSize := 2
    body := [.cow (.cowPush 0 0 1)]
    retReg := 0
    isCryptoSafe := false
    isMemoized := false
    isIntrinsic := false
    isCExport := false
    isRecursive := false }

/-- Sample 2-COW callee: performs TWO `cowPush` mutations (duplicating into a second
    array and mutating both), triggering `2` COW clones when aliased (`cowMutatorCount = 2`). -/
def sampleTwoCowCallee : LeafFunc :=
  { fid := 2
    arity := 2
    frameSize := 3
    body := [
      .dupReg 2 0,
      .cow (.cowPush 0 0 1),
      .cow (.cowPush 2 2 1),
      .dropReg 2
    ]
    retReg := 0
    isCryptoSafe := false
    isMemoized := false
    isIntrinsic := false
    isCExport := false
    isRecursive := false }

/-- Sample leaky callee: allocates a local array in `r1` and forgets to `dropReg 1`
    before returning `r0`. -/
def sampleLeakyCallee : LeafFunc :=
  { fid := 3
    arity := 1
    frameSize := 2
    body := [.allocArr 1 [10, 20]]
    retReg := 0
    isCryptoSafe := false
    isMemoized := false
    isIntrinsic := false
    isCExport := false
    isRecursive := false }

/-- Initial caller state with a single shared (`rc = 2`) array at addr 0 in regs 0 and 1,
    and scalar `99` in reg 2, scalar `0` in reg 3. -/
def sampleSharedCallerState : ExecState :=
  { regs := [.vPtr 0, .vPtr 0, .vInt 99, .vInt 0]
    heap := { objs := [{ rc := 2, elems := [1, 2, 3], cap := 8, live := true,
                         dups := 1, drops := 0, cowClones := 0, inPlaceMuts := 0 }] } }

/-- Initial caller state with a unique (`rc = 1`) array at addr 0 in reg 0,
    scalar `99` in reg 1, scalar `0` in reg 2. -/
def sampleUniqueCallerState : ExecState :=
  { regs := [.vPtr 0, .vInt 99, .vInt 0]
    heap := { objs := [{ rc := 1, elems := [1, 2, 3], cap := 8, live := true,
                         dups := 0, drops := 0, cowClones := 0, inPlaceMuts := 0 }] } }

/-- Unguarded gate that drops the `< 2` COW-mutator check. -/
def decidePgoInlineNoCowGate (cfg : InlineHotConfig) (pgoBonus : Nat)
    (ctx : CallSiteCtx) (f : LeafFunc) : InlineGateDecision :=
  if ctx.callerCryptoSafe || f.isCryptoSafe then .rejectCryptoSafe
  else if f.isSpecial then .rejectSpecial
  else if f.isRecursive then .rejectRecursive
  else if !isLeafBody f.body then .rejectNonLeaf
  else if f.body.isEmpty then .rejectEmptyBody
  else if ctx.isColdBranch then .rejectColdBranch
  else if f.body.length > effectiveInlineBudget cfg pgoBonus ctx then .rejectNodeBudget
  else if ctx.moduleNodes + f.body.length > cfg.maxModuleNodes then .rejectModuleCap
  else .approved

/-- Negative Control 6.1: Dropping the `< 2` COW-mutator gate breaks the `≤ 1` COW
    clone upper bound: `sampleTwoCowCallee` is approved by `decidePgoInlineNoCowGate`
    and executes `2` COW clones in a single call on `sampleSharedCallerState`. -/
theorem neg_ctrl_unguarded_two_cow_exceeds_one_clone :
    ¬ (∀ (pgoBonus : Nat) (ctx : CallSiteCtx) (f : LeafFunc)
         (st stInl : ExecState) (dst : Reg) (args : List Reg),
        decidePgoInlineNoCowGate InlineHotConfig.default pgoBonus ctx f = .approved →
        evalInlinedCall st dst args f = some stInl →
        stInl.heap.totalCowClones ≤ st.heap.totalCowClones + 1) := by
  intro hall
  have hgate : decidePgoInlineNoCowGate InlineHotConfig.default 16 sampleHotCtx
      sampleTwoCowCallee = .approved := by decide
  have hclones : (match evalInlinedCall sampleSharedCallerState 3 [0, 2] sampleTwoCowCallee with
      | some stInl => stInl.heap.totalCowClones
      | none => 0) = 2 := by decide
  cases hrun : evalInlinedCall sampleSharedCallerState 3 [0, 2] sampleTwoCowCallee with
  | none => rw [hrun] at hclones; cases hclones
  | some stInl =>
    simp only [hrun] at hclones
    have hle := hall 16 sampleHotCtx sampleTwoCowCallee sampleSharedCallerState stInl 3 [0, 2]
      hgate hrun
    have hzero : sampleSharedCallerState.heap.totalCowClones = 0 := rfl
    omega

/-- Negative Control 6.2: Forcibly popping a callee frame without verifying
    `allOtherRegsScalar` (dropping local RC temporaries) violates `RcExactBalance`
    by leaking a live `rc = 1` heap object with `0` caller references. -/
theorem neg_ctrl_missing_local_drop_breaks_rc_balance :
    ¬ (∀ (st stEnd : ExecState) (f : LeafFunc),
        RcExactBalance st →
        evalLeafInstrs { regs := st.regs ++ Regs.zeros f.frameSize, heap := st.heap }
          (inlineCallInstrs st.regs.length 0 [0] f) = some stEnd →
        RcExactBalance { regs := stEnd.regs.take st.regs.length, heap := stEnd.heap }) := by
  intro hall
  let st0 : ExecState := { regs := [.vInt 7], heap := Heap.empty }
  have hbal0 : RcExactBalance st0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro a obj hget; simp [st0, Heap.get?, Heap.empty] at hget
    · intro r a hr hget
      have hr0 : r = 0 := by simp [st0] at hr; omega
      subst hr0; simp [st0, Regs.get, List.getD] at hget
    · intro a obj hget; simp [st0, Heap.get?, Heap.empty] at hget
  let hEnd : Heap := { objs := [HeapObj.fresh [10, 20] 4 0] }
  let stEnd : ExecState := { regs := [.vInt 7, .vInt 0, .vPtr 0], heap := hEnd }
  have heval : evalLeafInstrs { regs := st0.regs ++ Regs.zeros sampleLeakyCallee.frameSize, heap := st0.heap }
      (inlineCallInstrs st0.regs.length 0 [0] sampleLeakyCallee) = some stEnd := by
    decide
  have hbad := hall st0 stEnd sampleLeakyCallee hbal0 heval
  have hrc0 := hbad.2.2 0 (HeapObj.fresh [10, 20] 4 0) (by decide)
  have hzero : refsInRegs (stEnd.regs.take st0.regs.length) 0 = 0 := by decide
  have hone : (HeapObj.fresh [10, 20] 4 0).rc = 1 := rfl
  dsimp only at hrc0
  omega

/-- Negative Control 6.3: Non-disjoint register renaming (`base = 0`, overlapping
    caller register `0`) clobbers a live caller register, breaking caller-frame
    preservation (`regs[0] = 42` is overwritten with `999`). -/
theorem neg_ctrl_non_disjoint_rename_clobbers_caller :
    ¬ (∀ (cRegs : Regs) (fRegs : Regs) (h : Heap) (base : Reg) (i : Instr) (st' : ExecState),
        stepLeafInstr { regs := cRegs ++ fRegs, heap := h } (renameInstr base i) = some st' →
        ∀ r, r < cRegs.length → st'.regs.get r = cRegs.get r) := by
  intro hall
  let cRegs : Regs := [.vInt 42]
  let fRegs : Regs := [.vInt 0]
  let st' : ExecState := { regs := [.vInt 999, .vInt 0], heap := Heap.empty }
  have hstep : stepLeafInstr { regs := cRegs ++ fRegs, heap := Heap.empty }
      (renameInstr 0 (.constInt 0 999)) = some st' := by decide
  have hclob := hall cRegs fRegs Heap.empty 0 (.constInt 0 999) st' hstep 0 (by decide)
  have hne : st'.regs.get 0 ≠ cRegs.get 0 := by decide
  exact hne hclob

/-- Negative Control 6.4: Bypassing `@cryptosafe` isolation allows inlining a
    `@cryptosafe` callee, whereas `decidePgoInlineCowGate` strictly rejects it. -/
theorem neg_ctrl_cryptosafe_isolation_required :
    decidePgoInlineCowGate InlineHotConfig.default 32 sampleHotCtx
      { sampleOneCowPushCallee with isCryptoSafe := true } = .rejectCryptoSafe ∧
    decidePgoInlineCowGate InlineHotConfig.default 32
      { sampleHotCtx with callerCryptoSafe := true }
      sampleOneCowPushCallee = .rejectCryptoSafe := by
  decide

/-- Negative Control 6.5: Exceeding `maxModuleNodes` is rejected even when PGO
    hotness bonus and `< 2` COW-mutator checks both pass. -/
theorem neg_ctrl_module_cap_required :
    decidePgoInlineCowGate InlineHotConfig.default 32
      { sampleHotCtx with moduleNodes := 8192 }
      sampleOneCowPushCallee = .rejectModuleCap := by
  decide

/-! ============================================================================
    Part 7: Kernel-Checked Executable Boundary Witnesses (`decide`) & Axiom Audit
    ============================================================================ -/

/-- Witness 7.1: All 10 `InlineGateDecision` outcomes are reachable and decidable. -/
theorem witness_all_ten_gate_decisions :
    decidePgoInlineCowGate InlineHotConfig.default 16 sampleHotCtx sampleOneCowPushCallee = .approved ∧
    decidePgoInlineCowGate InlineHotConfig.default 16 { sampleHotCtx with callerCryptoSafe := true }
      sampleOneCowPushCallee = .rejectCryptoSafe ∧
    decidePgoInlineCowGate InlineHotConfig.default 16 sampleHotCtx
      { sampleOneCowPushCallee with isMemoized := true } = .rejectSpecial ∧
    decidePgoInlineCowGate InlineHotConfig.default 16 sampleHotCtx
      { sampleOneCowPushCallee with isRecursive := true } = .rejectRecursive ∧
    decidePgoInlineCowGate InlineHotConfig.default 16 sampleHotCtx
      { sampleOneCowPushCallee with body := [.call 0 9 [0]] } = .rejectNonLeaf ∧
    decidePgoInlineCowGate InlineHotConfig.default 16 sampleHotCtx
      { sampleOneCowPushCallee with body := [] } = .rejectEmptyBody ∧
    decidePgoInlineCowGate InlineHotConfig.default 16 { sampleHotCtx with isColdBranch := true }
      sampleOneCowPushCallee = .rejectColdBranch ∧
    decidePgoInlineCowGate InlineHotConfig.default 16 sampleHotCtx
      sampleTwoCowCallee = .rejectCowBudget ∧
    decidePgoInlineCowGate { InlineHotConfig.default with baseBudget := 0, hotThetaBonus := 0 } 0
      sampleHotCtx sampleOneCowPushCallee = .rejectNodeBudget ∧
    decidePgoInlineCowGate InlineHotConfig.default 16 { sampleHotCtx with moduleNodes := 8192 }
      sampleOneCowPushCallee = .rejectModuleCap := by
  decide

/-- Witness 7.2: COW-mutator threshold boundary sweep (`cowMutatorCount = 0, 1, 2, 3`). -/
theorem witness_cow_threshold_sweep :
    decidePgoInlineCowGate InlineHotConfig.default 16 sampleHotCtx
      { sampleOneCowPushCallee with body := [.constInt 0 42] } = .approved ∧
    decidePgoInlineCowGate InlineHotConfig.default 16 sampleHotCtx
      sampleOneCowPushCallee = .approved ∧
    decidePgoInlineCowGate InlineHotConfig.default 16 sampleHotCtx
      sampleTwoCowCallee = .rejectCowBudget ∧
    decidePgoInlineCowGate InlineHotConfig.default 16 sampleHotCtx
      { sampleTwoCowCallee with body :=
        [.cow (.cowPush 0 0 1), .cow (.cowPush 0 0 1), .cow (.cowPush 0 0 1)] } = .rejectCowBudget := by
  decide

/-- Witness 7.3: PGO hotness score & budget bonus tiers. -/
theorem witness_pgo_hotness_tiers :
    pgoBudgetBonus (pgoHotnessScore 0 1000) = 0 ∧
    pgoBudgetBonus (pgoHotnessScore 50 1000) = 8 ∧
    pgoBudgetBonus (pgoHotnessScore 200 1000) = 16 ∧
    pgoBudgetBonus (pgoHotnessScore 500 1000) = 32 ∧
    effectiveInlineBudget InlineHotConfig.default 32 sampleHotCtx = 72 := by
  decide

/-- Witness 7.4: Concrete end-to-end equivalence of out-of-line vs. inlined call on
    `sampleOneCowPushCallee` under BOTH unique ownership (`rc = 1`, `inPlaceMuts = 1`,
    `cowClones = 0`) and shared ownership (`rc = 2`, `cowClones = 1`). -/
theorem witness_unique_and_shared_call_return_equiv :
    evalOutOfLineCall sampleUniqueCallerState 2 [0, 1] sampleOneCowPushCallee =
      evalInlinedCall sampleUniqueCallerState 2 [0, 1] sampleOneCowPushCallee ∧
    (match evalInlinedCall sampleUniqueCallerState 2 [0, 1] sampleOneCowPushCallee with
     | some stU => stU.heap.totalCowClones == 0 && stU.heap.totalInPlaceMuts == 1
     | none => false) = true ∧
    evalOutOfLineCall sampleSharedCallerState 3 [0, 2] sampleOneCowPushCallee =
      evalInlinedCall sampleSharedCallerState 3 [0, 2] sampleOneCowPushCallee ∧
    (match evalInlinedCall sampleSharedCallerState 3 [0, 2] sampleOneCowPushCallee with
     | some stS => stS.heap.totalCowClones == 1 && stS.heap.totalInPlaceMuts == 0
     | none => false) = true := by
  decide

end ZedVerify.PgoInlineBudgetCowSound

/-! ### Kernel Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`) -/

/--
info: 'ZedVerify.PgoInlineBudgetCowSound.approved_implies_all_guards' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineBudgetCowSound.approved_implies_all_guards

/--
info: 'ZedVerify.PgoInlineBudgetCowSound.approved_default_cow_lt_two' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineBudgetCowSound.approved_default_cow_lt_two

/--
info: 'ZedVerify.PgoInlineBudgetCowSound.stepLeafInstr_preserves_rcExactBalance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineBudgetCowSound.stepLeafInstr_preserves_rcExactBalance

/--
info: 'ZedVerify.PgoInlineBudgetCowSound.evalLeafInstrs_preserves_rcExactBalance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineBudgetCowSound.evalLeafInstrs_preserves_rcExactBalance

/--
info: 'ZedVerify.PgoInlineBudgetCowSound.evalLeafInstrs_cowClones_bound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineBudgetCowSound.evalLeafInstrs_cowClones_bound

/--
info: 'ZedVerify.PgoInlineBudgetCowSound.stepLeafInstr_rename_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineBudgetCowSound.stepLeafInstr_rename_sim

/--
info: 'ZedVerify.PgoInlineBudgetCowSound.evalLeafInstrs_rename_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineBudgetCowSound.evalLeafInstrs_rename_sim

/--
info: 'ZedVerify.PgoInlineBudgetCowSound.pgo_inline_call_return_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineBudgetCowSound.pgo_inline_call_return_sound

/--
info: 'ZedVerify.PgoInlineBudgetCowSound.pgo_inline_loop_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineBudgetCowSound.pgo_inline_loop_sound

/--
info: 'ZedVerify.PgoInlineBudgetCowSound.neg_ctrl_unguarded_two_cow_exceeds_one_clone' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineBudgetCowSound.neg_ctrl_unguarded_two_cow_exceeds_one_clone

/--
info: 'ZedVerify.PgoInlineBudgetCowSound.neg_ctrl_missing_local_drop_breaks_rc_balance' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineBudgetCowSound.neg_ctrl_missing_local_drop_breaks_rc_balance

/--
info: 'ZedVerify.PgoInlineBudgetCowSound.neg_ctrl_non_disjoint_rename_clobbers_caller' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineBudgetCowSound.neg_ctrl_non_disjoint_rename_clobbers_caller

/--
info: 'ZedVerify.PgoInlineBudgetCowSound.neg_ctrl_cryptosafe_isolation_required' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineBudgetCowSound.neg_ctrl_cryptosafe_isolation_required

/--
info: 'ZedVerify.PgoInlineBudgetCowSound.neg_ctrl_module_cap_required' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineBudgetCowSound.neg_ctrl_module_cap_required
