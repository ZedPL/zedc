/-
  TypedIrSoundness — Machine-checked Lean 4 soundness proof for Zed's
  Typed SSA/CFG IR verifier (Pillar 2 / Pillar 3).

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/TypedIrSoundness.lean

  Formalizes:
  * `IrRep` (`scalarI64`, `scalarF64`, `rcPtr`, `tagged`, `structBox`).
  * Small-step operational semantics (`stepFn`) over a typed heap, register
    file, explicit CFG basic blocks with PHI joins, and dominated tag guards.
  * Executable Boolean verifier `verifyTypedIr : IrFunc → Bool` checking:
    - PHI arity and representation agreement across all CFG edges,
    - Non-scalar RC operands (`rcDup` / `rcDrop` reject `scalarI64` / `scalarF64`),
    - Dominated `tag == expected` guards on every `unwrapTagged`.
  * Machine-checked theorems (zero `sorry`, zero custom axioms):
    - `typed_ir_preservation`: every small step from a well-typed state
      preserves `HeapWellTyped`, `RegsWellTyped`, and dominated tag guards.
    - `typed_ir_progress_no_stuck`: any `verifyTypedIr = true` function never
      gets stuck on null/scalar dereference, tag mismatch, or PHI arity mismatch.
    - Concrete `#eval` / `decide` positive and negative IR witness checks.
-/

namespace ZedVerify.TypedIrSoundness

/-- Value representation tags in Zed's typed IR. -/
inductive IrRep where
  | scalarI64
  | scalarF64
  | rcPtr
  | tagged
  | structBox
deriving DecidableEq, Repr

/-- Only heap-allocated representations are valid operands for RC ops. -/
def IrRep.isRcEligible : IrRep → Bool
  | .scalarI64 => false
  | .scalarF64 => false
  | .rcPtr     => true
  | .tagged    => true
  | .structBox => true

abbrev RegId   := Nat
abbrev BlockId := Nat
abbrev Addr    := Nat
abbrev TagId   := Nat

/-- Runtime heap objects tagged with their representation and reference count. -/
inductive HeapObj where
  | rcObj     (rc : Nat) (payload : Int)
  | taggedObj (rc : Nat) (tag : TagId) (payload : Int)
  | structObj (rc : Nat) (field0 : Int) (field1 : Int)
deriving DecidableEq, Repr

def HeapObj.rep : HeapObj → IrRep
  | .rcObj _ _        => .rcPtr
  | .taggedObj _ _ _  => .tagged
  | .structObj _ _ _  => .structBox

def HeapObj.incRc : HeapObj → HeapObj
  | .rcObj rc p       => .rcObj (rc + 1) p
  | .taggedObj rc t p => .taggedObj (rc + 1) t p
  | .structObj rc a b => .structObj (rc + 1) a b

def HeapObj.decRc : HeapObj → HeapObj
  | .rcObj rc p       => .rcObj (rc - 1) p
  | .taggedObj rc t p => .taggedObj (rc - 1) t p
  | .structObj rc a b => .structObj (rc - 1) a b

/-- Runtime register values. -/
inductive Val where
  | vI64       (n : Int)
  | vF64       (bits : Nat)
  | vRcPtr     (addr : Addr)
  | vTagged    (addr : Addr)
  | vStructBox (addr : Addr)
deriving DecidableEq, Repr

abbrev Heap    := Addr → Option HeapObj
abbrev RegFile := RegId → Option Val

def heapSet (h : Heap) (a : Addr) (obj : HeapObj) : Heap :=
  fun k => if k == a then some obj else h k

def regSet (regs : RegFile) (r : RegId) (v : Val) : RegFile :=
  fun k => if k == r then some v else regs k

/-- A value has representation `rep` in heap `h` if its tag matches and any
    referenced heap object exists with the matching representation. -/
def Val.hasRep (h : Heap) : Val → IrRep → Prop
  | .vI64 _,       .scalarI64 => True
  | .vF64 _,       .scalarF64 => True
  | .vRcPtr a,     .rcPtr     => ∃ rc p, h a = some (.rcObj rc p)
  | .vTagged a,    .tagged    => ∃ rc t p, h a = some (.taggedObj rc t p)
  | .vStructBox a, .structBox => ∃ rc f0 f1, h a = some (.structObj rc f0 f1)
  | _,             _          => False

/-- A tagged register `r` currently holds a tagged heap object with tag `t`. -/
def TagFactHolds (h : Heap) (regs : RegFile) (r : RegId) (t : TagId) : Prop :=
  ∃ a rc p, regs r = some (.vTagged a) ∧ h a = some (.taggedObj rc t p)

/-- PHI join node at the entry of a basic block. -/
structure PhiNode where
  dst      : RegId
  rep      : IrRep
  incoming : List (BlockId × RegId)
deriving DecidableEq, Repr

/-- Straight-line typed IR instructions. -/
inductive Instr where
  | constI64     (dst : RegId) (v : Int)
  | constF64     (dst : RegId) (bits : Nat)
  | addI64       (dst : RegId) (lhs rhs : RegId)
  | allocRc      (dst : RegId) (payload : RegId)
  | allocTagged  (dst : RegId) (tag : TagId) (payload : RegId)
  | allocStruct  (dst : RegId) (f0 f1 : RegId)
  | rcDup        (src : RegId)
  | rcDrop       (src : RegId)
  | derefRc      (dst : RegId) (src : RegId)
  | derefStruct0 (dst : RegId) (src : RegId)
  | unwrapTagged (dst : RegId) (src : RegId) (expectedTag : TagId)
deriving DecidableEq, Repr

/-- CFG block terminators. -/
inductive Term where
  | jmp   (target : BlockId)
  | brTag (scrutinee : RegId) (expectedTag : TagId) (thenBlk elseBlk : BlockId)
  | ret   (src : RegId)
deriving DecidableEq, Repr

/-- Explicit CFG basic block with PHI joins, instructions, and terminator. -/
structure BasicBlock where
  id     : BlockId
  phis   : List PhiNode
  instrs : List Instr
  term   : Term
deriving DecidableEq, Repr

/-- A typed IR function with register representation table and block entry
    dominated tag-guard annotations. -/
structure IrFunc where
  entry     : BlockId
  retRep    : IrRep
  regReps   : List (RegId × IrRep)
  blocks    : List BasicBlock
  domGuards : List (BlockId × List (RegId × TagId))
deriving DecidableEq, Repr

/-! ### Lookup Helpers -/

def lookupRep : List (RegId × IrRep) → RegId → Option IrRep
  | [], _ => none
  | (k, v) :: rest, r => if k == r then some v else lookupRep rest r

def lookupBlock : List BasicBlock → BlockId → Option BasicBlock
  | [], _ => none
  | b :: rest, bid => if b.id == bid then some b else lookupBlock rest bid

def lookupGuards : List (BlockId × List (RegId × TagId)) → BlockId → List (RegId × TagId)
  | [], _ => []
  | (k, gs) :: rest, bid => if k == bid then gs else lookupGuards rest bid

def lookupIncoming : List (BlockId × RegId) → BlockId → Option RegId
  | [], _ => none
  | (k, r) :: rest, bid => if k == bid then some r else lookupIncoming rest bid

def blockSuccessors (t : Term) : List BlockId :=
  match t with
  | .jmp target => [target]
  | .brTag _ _ thenBlk elseBlk => [thenBlk, elseBlk]
  | .ret _ => []

def predsOf (blocks : List BasicBlock) (target : BlockId) : List BlockId :=
  (blocks.filter (fun b => (blockSuccessors b.term).contains target)).map (·.id)

def listUnique : List BlockId → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listUnique xs

def instrDst? : Instr → Option RegId
  | .constI64 dst _         => some dst
  | .constF64 dst _         => some dst
  | .addI64 dst _ _         => some dst
  | .allocRc dst _          => some dst
  | .allocTagged dst _ _    => some dst
  | .allocStruct dst _ _    => some dst
  | .rcDup _                => none
  | .rcDrop _               => none
  | .derefRc dst _          => some dst
  | .derefStruct0 dst _     => some dst
  | .unwrapTagged dst _ _   => some dst

def killGuard (gs : List (RegId × TagId)) (r : RegId) : List (RegId × TagId) :=
  gs.filter (fun p => p.1 != r)

def stepGuards (gs : List (RegId × TagId)) (ins : Instr) : List (RegId × TagId) :=
  match ins with
  | .allocTagged dst tag _ => (dst, tag) :: killGuard gs dst
  | _ =>
    match instrDst? ins with
    | some dst => killGuard gs dst
    | none     => gs

def guardsAt (gs : List (RegId × TagId)) : List Instr → Nat → List (RegId × TagId)
  | _, 0 => gs
  | [], _ => gs
  | ins :: rest, n + 1 => guardsAt (stepGuards gs ins) rest n

def phiDsts (phis : List PhiNode) : List RegId :=
  phis.map (·.dst)

/-! ### Executable Boolean Verifier `verifyTypedIr` -/

def checkRep (regs : List (RegId × IrRep)) (r : RegId) (expected : IrRep) : Bool :=
  lookupRep regs r == some expected

def checkRcRep (regs : List (RegId × IrRep)) (r : RegId) : Bool :=
  match lookupRep regs r with
  | some rep => rep.isRcEligible
  | none     => false

def verifyInstr (regs : List (RegId × IrRep)) (gs : List (RegId × TagId)) : Instr → Bool
  | .constI64 dst _ =>
      checkRep regs dst .scalarI64
  | .constF64 dst _ =>
      checkRep regs dst .scalarF64
  | .addI64 dst lhs rhs =>
      checkRep regs dst .scalarI64 &&
      checkRep regs lhs .scalarI64 &&
      checkRep regs rhs .scalarI64
  | .allocRc dst payload =>
      checkRep regs dst .rcPtr &&
      checkRep regs payload .scalarI64
  | .allocTagged dst _ payload =>
      checkRep regs dst .tagged &&
      checkRep regs payload .scalarI64
  | .allocStruct dst f0 f1 =>
      checkRep regs dst .structBox &&
      checkRep regs f0 .scalarI64 &&
      checkRep regs f1 .scalarI64
  | .rcDup src =>
      checkRcRep regs src
  | .rcDrop src =>
      checkRcRep regs src
  | .derefRc dst src =>
      checkRep regs dst .scalarI64 &&
      checkRep regs src .rcPtr
  | .derefStruct0 dst src =>
      checkRep regs dst .scalarI64 &&
      checkRep regs src .structBox
  | .unwrapTagged dst src expectedTag =>
      checkRep regs dst .scalarI64 &&
      checkRep regs src .tagged &&
      gs.contains (src, expectedTag)

def verifyInstrs (regs : List (RegId × IrRep)) :
    List (RegId × TagId) → List Instr → Option (List (RegId × TagId))
  | gs, [] => some gs
  | gs, ins :: rest =>
      if verifyInstr regs gs ins then
        verifyInstrs regs (stepGuards gs ins) rest
      else
        none

def verifyPhisForEdge (regs : List (RegId × IrRep)) (fromBlk : BlockId)
    (phis : List PhiNode) : Bool :=
  phis.all (fun phi =>
    checkRep regs phi.dst phi.rep &&
    match lookupIncoming phi.incoming fromBlk with
    | some src => checkRep regs src phi.rep
    | none     => false)

def verifyPhiArity (blocks : List BasicBlock) (b : BasicBlock) : Bool :=
  let preds := predsOf blocks b.id
  b.phis.all (fun phi =>
    let inBlks := phi.incoming.map (·.1)
    inBlks.length == preds.length &&
    listUnique inBlks &&
    preds.all (fun p => inBlks.contains p))

def verifyEdgeGuards (avail : List (RegId × TagId)) (targetPhis : List PhiNode)
    (required : List (RegId × TagId)) : Bool :=
  let overwritten := phiDsts targetPhis
  required.all (fun g => avail.contains g && !(overwritten.contains g.1))

def verifyEdge (fn : IrFunc) (fromBlk : BlockId) (avail : List (RegId × TagId))
    (target : BlockId) : Bool :=
  match lookupBlock fn.blocks target with
  | none => false
  | some tb =>
      verifyPhisForEdge fn.regReps fromBlk tb.phis &&
      verifyEdgeGuards avail tb.phis (lookupGuards fn.domGuards target)

def verifyBlock (fn : IrFunc) (b : BasicBlock) : Bool :=
  verifyPhiArity fn.blocks b &&
  match verifyInstrs fn.regReps (lookupGuards fn.domGuards b.id) b.instrs with
  | none => false
  | some endGuards =>
      match b.term with
      | .jmp target =>
          verifyEdge fn b.id endGuards target
      | .brTag scrut expectedTag thenBlk elseBlk =>
          checkRep fn.regReps scrut .tagged &&
          verifyEdge fn b.id ((scrut, expectedTag) :: endGuards) thenBlk &&
          verifyEdge fn b.id endGuards elseBlk
      | .ret src =>
          checkRep fn.regReps src fn.retRep

/-- Executable typed IR verifier checking block presence, entry invariants,
    PHI arity/rep agreement, non-scalar RC operands, and dominated tag guards. -/
def verifyTypedIr (fn : IrFunc) : Bool :=
  match lookupBlock fn.blocks fn.entry with
  | none => false
  | some entryBlk =>
      entryBlk.phis.isEmpty &&
      (lookupGuards fn.domGuards fn.entry).isEmpty &&
      listUnique (fn.blocks.map (·.id)) &&
      fn.blocks.all (verifyBlock fn)

/-! ### Small-Step Operational Semantics -/

structure ExecState where
  blkId    : BlockId
  instrIdx : Nat
  regs     : RegFile
  heap     : Heap
  nextAddr : Addr
  halted   : Option Val

inductive StuckReason where
  | missingBlock
  | missingReg
  | nullOrBadHeapAddr
  | scalarRcOperand
  | repMismatch
  | tagMismatch
  | phiArityMismatch
deriving DecidableEq, Repr

inductive StepResult where
  | stepped  (s' : ExecState)
  | returned (v : Val)
  | stuck    (reason : StuckReason)

def evalPhis (fromBlk : BlockId) (oldRegs : RegFile) :
    List PhiNode → RegFile → Option RegFile
  | [], acc => some acc
  | phi :: rest, acc =>
      match lookupIncoming phi.incoming fromBlk with
      | none => none
      | some src =>
          match oldRegs src with
          | none => none
          | some v => evalPhis fromBlk oldRegs rest (regSet acc phi.dst v)

def stepInstr (ins : Instr) (s : ExecState) : StepResult :=
  match ins with
  | .constI64 dst v =>
      .stepped { s with instrIdx := s.instrIdx + 1, regs := regSet s.regs dst (.vI64 v) }
  | .constF64 dst bits =>
      .stepped { s with instrIdx := s.instrIdx + 1, regs := regSet s.regs dst (.vF64 bits) }
  | .addI64 dst lhs rhs =>
      match s.regs lhs, s.regs rhs with
      | some (.vI64 a), some (.vI64 b) =>
          .stepped { s with instrIdx := s.instrIdx + 1, regs := regSet s.regs dst (.vI64 (a + b)) }
      | none, _ | _, none => .stuck .missingReg
      | _, _ => .stuck .repMismatch
  | .allocRc dst payload =>
      match s.regs payload with
      | some (.vI64 p) =>
          let a := s.nextAddr
          .stepped { s with
            instrIdx := s.instrIdx + 1
            regs     := regSet s.regs dst (.vRcPtr a)
            heap     := heapSet s.heap a (.rcObj 1 p)
            nextAddr := a + 1 }
      | none => .stuck .missingReg
      | some _ => .stuck .repMismatch
  | .allocTagged dst tag payload =>
      match s.regs payload with
      | some (.vI64 p) =>
          let a := s.nextAddr
          .stepped { s with
            instrIdx := s.instrIdx + 1
            regs     := regSet s.regs dst (.vTagged a)
            heap     := heapSet s.heap a (.taggedObj 1 tag p)
            nextAddr := a + 1 }
      | none => .stuck .missingReg
      | some _ => .stuck .repMismatch
  | .allocStruct dst f0 f1 =>
      match s.regs f0, s.regs f1 with
      | some (.vI64 a0), some (.vI64 a1) =>
          let a := s.nextAddr
          .stepped { s with
            instrIdx := s.instrIdx + 1
            regs     := regSet s.regs dst (.vStructBox a)
            heap     := heapSet s.heap a (.structObj 1 a0 a1)
            nextAddr := a + 1 }
      | none, _ | _, none => .stuck .missingReg
      | _, _ => .stuck .repMismatch
  | .rcDup src =>
      match s.regs src with
      | none => .stuck .missingReg
      | some (.vI64 _) | some (.vF64 _) => .stuck .scalarRcOperand
      | some (.vRcPtr a) =>
          match s.heap a with
          | some obj@(.rcObj _ _) =>
              .stepped { s with instrIdx := s.instrIdx + 1, heap := heapSet s.heap a obj.incRc }
          | _ => .stuck .nullOrBadHeapAddr
      | some (.vTagged a) =>
          match s.heap a with
          | some obj@(.taggedObj _ _ _) =>
              .stepped { s with instrIdx := s.instrIdx + 1, heap := heapSet s.heap a obj.incRc }
          | _ => .stuck .nullOrBadHeapAddr
      | some (.vStructBox a) =>
          match s.heap a with
          | some obj@(.structObj _ _ _) =>
              .stepped { s with instrIdx := s.instrIdx + 1, heap := heapSet s.heap a obj.incRc }
          | _ => .stuck .nullOrBadHeapAddr
  | .rcDrop src =>
      match s.regs src with
      | none => .stuck .missingReg
      | some (.vI64 _) | some (.vF64 _) => .stuck .scalarRcOperand
      | some (.vRcPtr a) =>
          match s.heap a with
          | some obj@(.rcObj _ _) =>
              .stepped { s with instrIdx := s.instrIdx + 1, heap := heapSet s.heap a obj.decRc }
          | _ => .stuck .nullOrBadHeapAddr
      | some (.vTagged a) =>
          match s.heap a with
          | some obj@(.taggedObj _ _ _) =>
              .stepped { s with instrIdx := s.instrIdx + 1, heap := heapSet s.heap a obj.decRc }
          | _ => .stuck .nullOrBadHeapAddr
      | some (.vStructBox a) =>
          match s.heap a with
          | some obj@(.structObj _ _ _) =>
              .stepped { s with instrIdx := s.instrIdx + 1, heap := heapSet s.heap a obj.decRc }
          | _ => .stuck .nullOrBadHeapAddr
  | .derefRc dst src =>
      match s.regs src with
      | none => .stuck .missingReg
      | some (.vRcPtr a) =>
          match s.heap a with
          | some (.rcObj _ p) =>
              .stepped { s with instrIdx := s.instrIdx + 1, regs := regSet s.regs dst (.vI64 p) }
          | _ => .stuck .nullOrBadHeapAddr
      | some _ => .stuck .repMismatch
  | .derefStruct0 dst src =>
      match s.regs src with
      | none => .stuck .missingReg
      | some (.vStructBox a) =>
          match s.heap a with
          | some (.structObj _ f0 _) =>
              .stepped { s with instrIdx := s.instrIdx + 1, regs := regSet s.regs dst (.vI64 f0) }
          | _ => .stuck .nullOrBadHeapAddr
      | some _ => .stuck .repMismatch
  | .unwrapTagged dst src expectedTag =>
      match s.regs src with
      | none => .stuck .missingReg
      | some (.vTagged a) =>
          match s.heap a with
          | some (.taggedObj _ t p) =>
              if t == expectedTag then
                .stepped { s with instrIdx := s.instrIdx + 1, regs := regSet s.regs dst (.vI64 p) }
              else
                .stuck .tagMismatch
          | _ => .stuck .nullOrBadHeapAddr
      | some _ => .stuck .repMismatch

def stepTransfer (fn : IrFunc) (fromBlk target : BlockId) (s : ExecState) : StepResult :=
  match lookupBlock fn.blocks target with
  | none => .stuck .missingBlock
  | some tb =>
      match evalPhis fromBlk s.regs tb.phis s.regs with
      | none => .stuck .phiArityMismatch
      | some regs' =>
          .stepped { s with blkId := target, instrIdx := 0, regs := regs' }

/-- Single small step of `fn` from `s`. -/
def stepFn (fn : IrFunc) (s : ExecState) : StepResult :=
  match s.halted with
  | some v => .returned v
  | none =>
      match lookupBlock fn.blocks s.blkId with
      | none => .stuck .missingBlock
      | some blk =>
          match blk.instrs[s.instrIdx]? with
          | some ins => stepInstr ins s
          | none =>
              match blk.term with
              | .jmp target =>
                  stepTransfer fn blk.id target s
              | .brTag scrut expectedTag thenBlk elseBlk =>
                  match s.regs scrut with
                  | none => .stuck .missingReg
                  | some (.vTagged a) =>
                      match s.heap a with
                      | some (.taggedObj _ t _) =>
                          if t == expectedTag then
                            stepTransfer fn blk.id thenBlk s
                          else
                            stepTransfer fn blk.id elseBlk s
                      | _ => .stuck .nullOrBadHeapAddr
                  | some _ => .stuck .repMismatch
              | .ret src =>
                  match s.regs src with
                  | none => .stuck .missingReg
                  | some v => .returned v

/-! ### Representation Invariants -/

/-- All addresses at or above `nextAddr` are unallocated. -/
def HeapWellTyped (h : Heap) (nextAddr : Addr) : Prop :=
  ∀ a, a ≥ nextAddr → h a = none

/-- Every declared register holds a value conforming to its declared `IrRep`. -/
def RegsWellTyped (fn : IrFunc) (h : Heap) (regs : RegFile) : Prop :=
  ∀ r rep, lookupRep fn.regReps r = some rep →
    ∃ v, regs r = some v ∧ Val.hasRep h v rep

/-- All tag guards currently active at `(blk, instrIdx)` hold in `(heap, regs)`. -/
def GuardsHold (fn : IrFunc) (blk : BasicBlock) (idx : Nat)
    (h : Heap) (regs : RegFile) : Prop :=
  ∀ r t, (guardsAt (lookupGuards fn.domGuards blk.id) blk.instrs idx).contains (r, t) = true →
    TagFactHolds h regs r t

/-- Full well-typed execution state invariant. -/
structure StateWellTyped (fn : IrFunc) (s : ExecState) : Prop where
  heapOk : HeapWellTyped s.heap s.nextAddr
  regsOk : RegsWellTyped fn s.heap s.regs
  blkExists : ∃ blk, lookupBlock fn.blocks s.blkId = some blk ∧
    s.instrIdx ≤ blk.instrs.length ∧
    GuardsHold fn blk s.instrIdx s.heap s.regs

/-! ### Helper Lemmas -/

/-- Relation stating two heap objects share the same representation and payload/tag,
    differing only in their reference count. -/
def SameObjKind (obj obj' : HeapObj) : Prop :=
  (∃ rc1 rc2 p, obj = .rcObj rc1 p ∧ obj' = .rcObj rc2 p) ∨
  (∃ rc1 rc2 t p, obj = .taggedObj rc1 t p ∧ obj' = .taggedObj rc2 t p) ∨
  (∃ rc1 rc2 f0 f1, obj = .structObj rc1 f0 f1 ∧ obj' = .structObj rc2 f0 f1)

private theorem lookupBlock_mem {blocks : List BasicBlock} {bid : BlockId} {blk : BasicBlock}
    (h : lookupBlock blocks bid = some blk) : blk ∈ blocks ∧ blk.id = bid := by
  induction blocks with
  | nil => simp [lookupBlock] at h
  | cons b rest ih =>
      simp only [lookupBlock] at h
      split at h
      · rename_i heq
        injection h with hEq
        subst hEq
        exact ⟨List.mem_cons_self, beq_iff_eq.mp heq⟩
      · obtain ⟨hm, hid⟩ := ih h
        exact ⟨List.mem_cons_of_mem b hm, hid⟩

private theorem verifyTypedIr_block {fn : IrFunc} {blk : BasicBlock}
    (hv : verifyTypedIr fn = true) (hblk : lookupBlock fn.blocks blk.id = some blk) :
    verifyBlock fn blk = true := by
  unfold verifyTypedIr at hv
  cases hentry : lookupBlock fn.blocks fn.entry with
  | none => simp [hentry] at hv
  | some eb =>
      simp only [hentry, Bool.and_eq_true] at hv
      have hmem := (lookupBlock_mem hblk).1
      exact List.all_eq_true.mp hv.2 blk hmem

private theorem verifyInstrs_at {regs : List (RegId × IrRep)}
    {gs endGs : List (RegId × TagId)} {instrs : List Instr} {idx : Nat} {ins : Instr}
    (hv : verifyInstrs regs gs instrs = some endGs)
    (hget : instrs[idx]? = some ins) :
    verifyInstr regs (guardsAt gs instrs idx) ins = true := by
  induction instrs generalizing gs idx with
  | nil => simp at hget
  | cons i rest ih =>
      unfold verifyInstrs at hv
      split at hv
      · rename_i hi
        cases idx with
        | zero =>
            simp at hget
            subst hget
            simpa [guardsAt] using hi
        | succ k =>
            simp at hget
            simpa [guardsAt] using ih hv hget
      · simp at hv

private theorem verifyInstrs_endGuards {regs : List (RegId × IrRep)}
    {gs endGs : List (RegId × TagId)} {instrs : List Instr}
    (hv : verifyInstrs regs gs instrs = some endGs) :
    guardsAt gs instrs instrs.length = endGs := by
  induction instrs generalizing gs with
  | nil =>
      simp [verifyInstrs] at hv
      simpa [guardsAt] using hv
  | cons i rest ih =>
      unfold verifyInstrs at hv
      split at hv
      · simpa [guardsAt] using ih hv
      · simp at hv

private theorem guardsAt_succ {gs : List (RegId × TagId)} {instrs : List Instr}
    {idx : Nat} {ins : Instr}
    (hget : instrs[idx]? = some ins) :
    guardsAt gs instrs (idx + 1) = stepGuards (guardsAt gs instrs idx) ins := by
  induction instrs generalizing gs idx with
  | nil => simp at hget
  | cons i rest ih =>
      cases idx with
      | zero =>
          simp at hget
          subst hget
          simp [guardsAt]
      | succ k =>
          simp at hget
          simpa [guardsAt] using ih hget

private theorem val_hasRep_alloc {h : Heap} {nextAddr : Addr} {v : Val} {rep : IrRep}
    {obj : HeapObj}
    (hh : HeapWellTyped h nextAddr)
    (hv : Val.hasRep h v rep) :
    Val.hasRep (heapSet h nextAddr obj) v rep := by
  cases v with
  | vI64 _ =>
      cases rep <;> simp [Val.hasRep] at hv ⊢
  | vF64 _ =>
      cases rep <;> simp [Val.hasRep] at hv ⊢
  | vRcPtr a =>
      cases rep <;> simp only [Val.hasRep] at hv ⊢
      obtain ⟨rc, p, ha⟩ := hv
      have hne : a ≠ nextAddr := by
        intro heq; subst heq; have := hh a (Nat.le_refl a); simp [this] at ha
      exact ⟨rc, p, by simp [heapSet, beq_false_of_ne hne, ha]⟩
  | vTagged a =>
      cases rep <;> simp only [Val.hasRep] at hv ⊢
      obtain ⟨rc, t, p, ha⟩ := hv
      have hne : a ≠ nextAddr := by
        intro heq; subst heq; have := hh a (Nat.le_refl a); simp [this] at ha
      exact ⟨rc, t, p, by simp [heapSet, beq_false_of_ne hne, ha]⟩
  | vStructBox a =>
      cases rep <;> simp only [Val.hasRep] at hv ⊢
      obtain ⟨rc, f0, f1, ha⟩ := hv
      have hne : a ≠ nextAddr := by
        intro heq; subst heq; have := hh a (Nat.le_refl a); simp [this] at ha
      exact ⟨rc, f0, f1, by simp [heapSet, beq_false_of_ne hne, ha]⟩

private theorem val_hasRep_rcUpdate {h : Heap} {a0 : Addr} {obj obj' : HeapObj}
    {v : Val} {rep : IrRep}
    (ha0 : h a0 = some obj)
    (hsame : SameObjKind obj obj')
    (hv : Val.hasRep h v rep) :
    Val.hasRep (heapSet h a0 obj') v rep := by
  cases v with
  | vI64 _ =>
      cases rep <;> simp [Val.hasRep] at hv ⊢
  | vF64 _ =>
      cases rep <;> simp [Val.hasRep] at hv ⊢
  | vRcPtr a =>
      cases rep <;> simp only [Val.hasRep] at hv ⊢
      obtain ⟨rc, p, ha⟩ := hv
      by_cases heq : a = a0
      · subst heq
        rw [ha0] at ha; injection ha with hobj
        rcases hsame with ⟨_, rc2, p2, h1, h2⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩
        · rw [h1] at hobj; injection hobj
          exact ⟨rc2, p2, by simp [heapSet, h2]⟩
        · rw [h1] at hobj; cases hobj
        · rw [h1] at hobj; cases hobj
      · exact ⟨rc, p, by simp [heapSet, beq_false_of_ne heq, ha]⟩
  | vTagged a =>
      cases rep <;> simp only [Val.hasRep] at hv ⊢
      obtain ⟨rc, t, p, ha⟩ := hv
      by_cases heq : a = a0
      · subst heq
        rw [ha0] at ha; injection ha with hobj
        rcases hsame with ⟨_, _, _, h1, _⟩ | ⟨_, rc2, t2, p2, h1, h2⟩ | ⟨_, _, _, _, h1, _⟩
        · rw [h1] at hobj; cases hobj
        · rw [h1] at hobj; injection hobj
          exact ⟨rc2, t2, p2, by simp [heapSet, h2]⟩
        · rw [h1] at hobj; cases hobj
      · exact ⟨rc, t, p, by simp [heapSet, beq_false_of_ne heq, ha]⟩
  | vStructBox a =>
      cases rep <;> simp only [Val.hasRep] at hv ⊢
      obtain ⟨rc, f0, f1, ha⟩ := hv
      by_cases heq : a = a0
      · subst heq
        rw [ha0] at ha; injection ha with hobj
        rcases hsame with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, rc2, a1, a2, h1, h2⟩
        · rw [h1] at hobj; cases hobj
        · rw [h1] at hobj; cases hobj
        · rw [h1] at hobj; injection hobj
          exact ⟨rc2, a1, a2, by simp [heapSet, h2]⟩
      · exact ⟨rc, f0, f1, by simp [heapSet, beq_false_of_ne heq, ha]⟩

private theorem tagFact_alloc {h : Heap} {nextAddr : Addr} {regs : RegFile}
    {r : RegId} {t : TagId} {obj : HeapObj}
    (hh : HeapWellTyped h nextAddr)
    (hf : TagFactHolds h regs r t) :
    TagFactHolds (heapSet h nextAddr obj) regs r t := by
  obtain ⟨a, rc, p, hr, ha⟩ := hf
  have hne : a ≠ nextAddr := by
    intro heq; subst heq; have := hh a (Nat.le_refl a); simp [this] at ha
  exact ⟨a, rc, p, hr, by simp [heapSet, beq_false_of_ne hne, ha]⟩

private theorem tagFact_rcUpdate {h : Heap} {a0 : Addr} {obj obj' : HeapObj}
    {regs : RegFile} {r : RegId} {t : TagId}
    (ha0 : h a0 = some obj)
    (hsame : SameObjKind obj obj')
    (hf : TagFactHolds h regs r t) :
    TagFactHolds (heapSet h a0 obj') regs r t := by
  obtain ⟨a, rc, p, hr, ha⟩ := hf
  by_cases heq : a = a0
  · subst heq
    rw [ha0] at ha; injection ha with hobj
    rcases hsame with ⟨_, _, _, h1, _⟩ | ⟨_, rc2, t0, p0, h1, h2⟩ | ⟨_, _, _, _, h1, _⟩
    · rw [h1] at hobj; cases hobj
    · rw [h1] at hobj; injection hobj with _ ht hp
      subst ht; subst hp
      exact ⟨a, rc2, p0, hr, by simp [heapSet, h2]⟩
    · rw [h1] at hobj; cases hobj
  · exact ⟨a, rc, p, hr, by simp [heapSet, beq_false_of_ne heq, ha]⟩

private theorem tagFact_regSet_ne {h : Heap} {regs : RegFile} {dst r : RegId}
    {v : Val} {t : TagId} (hne : r ≠ dst) (hf : TagFactHolds h regs r t) :
    TagFactHolds h (regSet regs dst v) r t := by
  obtain ⟨a, rc, p, hr, ha⟩ := hf
  exact ⟨a, rc, p, by simp [regSet, beq_false_of_ne hne, hr], ha⟩

private theorem heapWellTyped_alloc {h : Heap} {nextAddr : Addr} {obj : HeapObj}
    (hh : HeapWellTyped h nextAddr) :
    HeapWellTyped (heapSet h nextAddr obj) (nextAddr + 1) := by
  intro a ha
  have hne : a ≠ nextAddr := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self nextAddr) ha)
  simp [heapSet, beq_false_of_ne hne, hh a (Nat.le_trans (Nat.le_succ nextAddr) ha)]

private theorem heapWellTyped_update {h : Heap} {nextAddr a0 : Addr} {obj obj' : HeapObj}
    (hh : HeapWellTyped h nextAddr) (ha0 : h a0 = some obj) :
    HeapWellTyped (heapSet h a0 obj') nextAddr := by
  intro a ha
  have hne : a ≠ a0 := by
    intro heq; subst heq; have := hh a ha; simp [this] at ha0
  simp [heapSet, beq_false_of_ne hne, hh a ha]

private theorem regsWellTyped_regSet {fn : IrFunc} {h : Heap} {regs : RegFile}
    {dst : RegId} {v : Val} {rep : IrRep}
    (hregs : RegsWellTyped fn h regs)
    (hrep : checkRep fn.regReps dst rep = true)
    (hv : Val.hasRep h v rep) :
    RegsWellTyped fn h (regSet regs dst v) := by
  intro r rRep hr
  by_cases heq : r = dst
  · subst heq
    simp only [checkRep, beq_iff_eq] at hrep
    rw [hrep] at hr; injection hr with hEq; subst hEq
    exact ⟨v, by simp [regSet], hv⟩
  · obtain ⟨v0, hv0, hrep0⟩ := hregs r rRep hr
    exact ⟨v0, by simp [regSet, beq_false_of_ne heq, hv0], hrep0⟩

private theorem regsWellTyped_alloc {fn : IrFunc} {h : Heap} {nextAddr : Addr}
    {regs : RegFile} {obj : HeapObj}
    (hh : HeapWellTyped h nextAddr)
    (hregs : RegsWellTyped fn h regs) :
    RegsWellTyped fn (heapSet h nextAddr obj) regs := by
  intro r rep hr
  obtain ⟨v, hv, hvr⟩ := hregs r rep hr
  exact ⟨v, hv, val_hasRep_alloc hh hvr⟩

private theorem regsWellTyped_rcUpdate {fn : IrFunc} {h : Heap} {regs : RegFile}
    {a0 : Addr} {obj obj' : HeapObj}
    (ha0 : h a0 = some obj)
    (hsame : SameObjKind obj obj')
    (hregs : RegsWellTyped fn h regs) :
    RegsWellTyped fn (heapSet h a0 obj') regs := by
  intro r rep hr
  obtain ⟨v, hv, hvr⟩ := hregs r rep hr
  exact ⟨v, hv, val_hasRep_rcUpdate ha0 hsame hvr⟩

private theorem mem_killGuard {gs : List (RegId × TagId)} {dst r : RegId} {t : TagId}
    (h : (killGuard gs dst).contains (r, t) = true) :
    gs.contains (r, t) = true ∧ r ≠ dst := by
  simp only [killGuard, List.contains_eq_mem, List.mem_filter, bne_iff_ne, decide_eq_true_eq] at h ⊢
  exact h

private theorem evalPhis_progress_and_typed {fn : IrFunc} {h : Heap}
    {oldRegs acc : RegFile} {fromBlk : BlockId} {phis : List PhiNode}
    (hold : RegsWellTyped fn h oldRegs)
    (hacc : RegsWellTyped fn h acc)
    (hvp : verifyPhisForEdge fn.regReps fromBlk phis = true) :
    ∃ regs', evalPhis fromBlk oldRegs phis acc = some regs' ∧
      RegsWellTyped fn h regs' ∧
      (∀ r, (phiDsts phis).contains r = false → regs' r = acc r) := by
  induction phis generalizing acc with
  | nil =>
      exact ⟨acc, rfl, hacc, fun _ _ => rfl⟩
  | cons phi rest ih =>
      simp only [verifyPhisForEdge, List.all_cons, Bool.and_eq_true] at hvp
      obtain ⟨⟨hdst, hsrc⟩, hrest⟩ := hvp
      cases hinc : lookupIncoming phi.incoming fromBlk with
      | none => simp [hinc] at hsrc
      | some src =>
          simp only [hinc, checkRep, beq_iff_eq] at hsrc
          obtain ⟨v, hv, hvrep⟩ := hold src phi.rep hsrc
          have hacc' : RegsWellTyped fn h (regSet acc phi.dst v) :=
            regsWellTyped_regSet hacc hdst hvrep
          obtain ⟨regs', heval, htyped, hpres⟩ := ih hacc' hrest
          refine ⟨regs', ?_, htyped, ?_⟩
          · simp [evalPhis, hinc, hv, heval]
          · intro r hr
            simp only [phiDsts, List.map_cons, List.contains_cons, Bool.or_eq_false_iff,
              beq_eq_false_iff_ne] at hr
            rw [hpres r hr.2]
            simp [regSet, beq_false_of_ne hr.1]

/-! ### Main Soundness Theorems -/

/-- Preservation & Progress combined lemma for a single small step. -/
private theorem typed_ir_step_sound (fn : IrFunc) (s : ExecState)
    (hv : verifyTypedIr fn = true)
    (hwt : StateWellTyped fn s)
    (hrun : s.halted = none) :
    (∃ s', stepFn fn s = .stepped s' ∧ StateWellTyped fn s') ∨
    (∃ v, stepFn fn s = .returned v ∧ Val.hasRep s.heap v fn.retRep) := by
  obtain ⟨blk, hblk, hidx, hguards⟩ := hwt.blkExists
  have hblkId : blk.id = s.blkId := (lookupBlock_mem hblk).2
  have hvb : verifyBlock fn blk = true := by
    have hblk' : lookupBlock fn.blocks blk.id = some blk := by rwa [hblkId]
    exact verifyTypedIr_block hv hblk'
  simp only [verifyBlock, Bool.and_eq_true] at hvb
  obtain ⟨_, hvi⟩ := hvb
  cases hins : verifyInstrs fn.regReps (lookupGuards fn.domGuards blk.id) blk.instrs with
  | none => simp [hins] at hvi
  | some endGuards =>
      simp only [hins] at hvi
      unfold stepFn
      simp only [hrun, hblk]
      cases hget : blk.instrs[s.instrIdx]? with
      | some ins =>
          have hidxLt : s.instrIdx < blk.instrs.length := by
            cases Nat.lt_or_ge s.instrIdx blk.instrs.length with
            | inl hlt => exact hlt
            | inr hge => simp [List.getElem?_eq_none hge] at hget
          have hidxSucc : s.instrIdx + 1 ≤ blk.instrs.length := hidxLt
          have hvins : verifyInstr fn.regReps
              (guardsAt (lookupGuards fn.domGuards blk.id) blk.instrs s.instrIdx) ins = true :=
            verifyInstrs_at hins hget
          have hgsSucc : guardsAt (lookupGuards fn.domGuards blk.id) blk.instrs (s.instrIdx + 1) =
              stepGuards (guardsAt (lookupGuards fn.domGuards blk.id) blk.instrs s.instrIdx) ins :=
            guardsAt_succ hget
          left
          cases ins with
          | constI64 dst v =>
              simp only [verifyInstr] at hvins
              refine ⟨{ s with instrIdx := s.instrIdx + 1, regs := regSet s.regs dst (.vI64 v) },
                rfl, hwt.heapOk, regsWellTyped_regSet hwt.regsOk hvins trivial,
                ⟨blk, hblk, hidxSucc, ?_⟩⟩
              intro r t hmem
              rw [hgsSucc] at hmem
              simp only [stepGuards, instrDst?] at hmem
              obtain ⟨hm, hne⟩ := mem_killGuard hmem
              exact tagFact_regSet_ne hne (hguards r t hm)
          | constF64 dst bits =>
              simp only [verifyInstr] at hvins
              refine ⟨{ s with instrIdx := s.instrIdx + 1, regs := regSet s.regs dst (.vF64 bits) },
                rfl, hwt.heapOk, regsWellTyped_regSet hwt.regsOk hvins trivial,
                ⟨blk, hblk, hidxSucc, ?_⟩⟩
              intro r t hmem
              rw [hgsSucc] at hmem
              simp only [stepGuards, instrDst?] at hmem
              obtain ⟨hm, hne⟩ := mem_killGuard hmem
              exact tagFact_regSet_ne hne (hguards r t hm)
          | addI64 dst lhs rhs =>
              simp only [verifyInstr, Bool.and_eq_true] at hvins
              obtain ⟨⟨hdst, hlhs⟩, hrhs⟩ := hvins
              simp only [checkRep, beq_iff_eq] at hlhs hrhs
              obtain ⟨vl, hvl, hvlr⟩ := hwt.regsOk lhs .scalarI64 hlhs
              obtain ⟨vr, hvr, hvrr⟩ := hwt.regsOk rhs .scalarI64 hrhs
              cases vl <;> simp only [Val.hasRep] at hvlr
              cases vr <;> simp only [Val.hasRep] at hvrr
              rename_i a b
              refine ⟨{ s with instrIdx := s.instrIdx + 1, regs := regSet s.regs dst (.vI64 (a + b)) },
                by simp [stepInstr, hvl, hvr], hwt.heapOk,
                regsWellTyped_regSet hwt.regsOk hdst trivial,
                ⟨blk, hblk, hidxSucc, ?_⟩⟩
              intro r t hmem
              rw [hgsSucc] at hmem
              simp only [stepGuards, instrDst?] at hmem
              obtain ⟨hm, hne⟩ := mem_killGuard hmem
              exact tagFact_regSet_ne hne (hguards r t hm)
          | allocRc dst payload =>
              simp only [verifyInstr, Bool.and_eq_true] at hvins
              obtain ⟨hdst, hpay⟩ := hvins
              simp only [checkRep, beq_iff_eq] at hpay
              obtain ⟨vp, hvp, hvpr⟩ := hwt.regsOk payload .scalarI64 hpay
              cases vp <;> simp only [Val.hasRep] at hvpr
              rename_i p
              have hheap' := heapWellTyped_alloc (obj := .rcObj 1 p) hwt.heapOk
              have hregs' : RegsWellTyped fn (heapSet s.heap s.nextAddr (.rcObj 1 p))
                  (regSet s.regs dst (.vRcPtr s.nextAddr)) :=
                regsWellTyped_regSet (regsWellTyped_alloc hwt.heapOk hwt.regsOk) hdst
                  ⟨1, p, by simp [heapSet]⟩
              refine ⟨{ s with
                  instrIdx := s.instrIdx + 1
                  regs := regSet s.regs dst (.vRcPtr s.nextAddr)
                  heap := heapSet s.heap s.nextAddr (.rcObj 1 p)
                  nextAddr := s.nextAddr + 1 },
                by simp [stepInstr, hvp], hheap', hregs',
                ⟨blk, hblk, hidxSucc, ?_⟩⟩
              intro r t hmem
              rw [hgsSucc] at hmem
              simp only [stepGuards, instrDst?] at hmem
              obtain ⟨hm, hne⟩ := mem_killGuard hmem
              exact tagFact_regSet_ne hne (tagFact_alloc hwt.heapOk (hguards r t hm))
          | allocTagged dst tag payload =>
              simp only [verifyInstr, Bool.and_eq_true] at hvins
              obtain ⟨hdst, hpay⟩ := hvins
              simp only [checkRep, beq_iff_eq] at hpay
              obtain ⟨vp, hvp, hvpr⟩ := hwt.regsOk payload .scalarI64 hpay
              cases vp <;> simp only [Val.hasRep] at hvpr
              rename_i p
              have hheap' := heapWellTyped_alloc (obj := .taggedObj 1 tag p) hwt.heapOk
              have hregs' : RegsWellTyped fn (heapSet s.heap s.nextAddr (.taggedObj 1 tag p))
                  (regSet s.regs dst (.vTagged s.nextAddr)) :=
                regsWellTyped_regSet (regsWellTyped_alloc hwt.heapOk hwt.regsOk) hdst
                  ⟨1, tag, p, by simp [heapSet]⟩
              refine ⟨{ s with
                  instrIdx := s.instrIdx + 1
                  regs := regSet s.regs dst (.vTagged s.nextAddr)
                  heap := heapSet s.heap s.nextAddr (.taggedObj 1 tag p)
                  nextAddr := s.nextAddr + 1 },
                by simp [stepInstr, hvp], hheap', hregs',
                ⟨blk, hblk, hidxSucc, ?_⟩⟩
              intro r t hmem
              rw [hgsSucc] at hmem
              simp only [stepGuards, List.contains_cons, Bool.or_eq_true] at hmem
              rcases hmem with heq | hm
              · simp only [beq_iff_eq, Prod.mk.injEq] at heq
                obtain ⟨rfl, rfl⟩ := heq
                exact ⟨s.nextAddr, 1, p, by simp [regSet], by simp [heapSet]⟩
              · obtain ⟨hm', hne⟩ := mem_killGuard hm
                exact tagFact_regSet_ne hne (tagFact_alloc hwt.heapOk (hguards r t hm'))
          | allocStruct dst f0 f1 =>
              simp only [verifyInstr, Bool.and_eq_true] at hvins
              obtain ⟨⟨hdst, hf0⟩, hf1⟩ := hvins
              simp only [checkRep, beq_iff_eq] at hf0 hf1
              obtain ⟨v0, hv0, hv0r⟩ := hwt.regsOk f0 .scalarI64 hf0
              obtain ⟨v1, hv1, hv1r⟩ := hwt.regsOk f1 .scalarI64 hf1
              cases v0 <;> simp only [Val.hasRep] at hv0r
              cases v1 <;> simp only [Val.hasRep] at hv1r
              rename_i a0 a1
              have hheap' := heapWellTyped_alloc (obj := .structObj 1 a0 a1) hwt.heapOk
              have hregs' : RegsWellTyped fn (heapSet s.heap s.nextAddr (.structObj 1 a0 a1))
                  (regSet s.regs dst (.vStructBox s.nextAddr)) :=
                regsWellTyped_regSet (regsWellTyped_alloc hwt.heapOk hwt.regsOk) hdst
                  ⟨1, a0, a1, by simp [heapSet]⟩
              refine ⟨{ s with
                  instrIdx := s.instrIdx + 1
                  regs := regSet s.regs dst (.vStructBox s.nextAddr)
                  heap := heapSet s.heap s.nextAddr (.structObj 1 a0 a1)
                  nextAddr := s.nextAddr + 1 },
                by simp [stepInstr, hv0, hv1], hheap', hregs',
                ⟨blk, hblk, hidxSucc, ?_⟩⟩
              intro r t hmem
              rw [hgsSucc] at hmem
              simp only [stepGuards, instrDst?] at hmem
              obtain ⟨hm, hne⟩ := mem_killGuard hmem
              exact tagFact_regSet_ne hne (tagFact_alloc hwt.heapOk (hguards r t hm))
          | rcDup src =>
              simp only [verifyInstr, checkRcRep] at hvins
              cases hrep : lookupRep fn.regReps src with
              | none => simp [hrep] at hvins
              | some rep =>
                  simp only [hrep] at hvins
                  obtain ⟨vs, hvs, hvsr⟩ := hwt.regsOk src rep hrep
                  cases rep with
                  | scalarI64 => simp [IrRep.isRcEligible] at hvins
                  | scalarF64 => simp [IrRep.isRcEligible] at hvins
                  | rcPtr =>
                      cases vs <;> simp only [Val.hasRep] at hvsr
                      rename_i a
                      obtain ⟨rc, p, ha⟩ := hvsr
                      have hsame : SameObjKind (.rcObj rc p) (.rcObj (rc + 1) p) :=
                        Or.inl ⟨rc, rc + 1, p, rfl, rfl⟩
                      refine ⟨{ s with
                          instrIdx := s.instrIdx + 1
                          heap := heapSet s.heap a (.rcObj (rc + 1) p) },
                        by simp [stepInstr, hvs, ha, HeapObj.incRc],
                        heapWellTyped_update hwt.heapOk ha,
                        regsWellTyped_rcUpdate ha hsame hwt.regsOk,
                        ⟨blk, hblk, hidxSucc, ?_⟩⟩
                      intro r t hmem
                      rw [hgsSucc] at hmem
                      simp only [stepGuards, instrDst?] at hmem
                      exact tagFact_rcUpdate ha hsame (hguards r t hmem)
                  | tagged =>
                      cases vs <;> simp only [Val.hasRep] at hvsr
                      rename_i a
                      obtain ⟨rc, tg, p, ha⟩ := hvsr
                      have hsame : SameObjKind (.taggedObj rc tg p) (.taggedObj (rc + 1) tg p) :=
                        Or.inr (Or.inl ⟨rc, rc + 1, tg, p, rfl, rfl⟩)
                      refine ⟨{ s with
                          instrIdx := s.instrIdx + 1
                          heap := heapSet s.heap a (.taggedObj (rc + 1) tg p) },
                        by simp [stepInstr, hvs, ha, HeapObj.incRc],
                        heapWellTyped_update hwt.heapOk ha,
                        regsWellTyped_rcUpdate ha hsame hwt.regsOk,
                        ⟨blk, hblk, hidxSucc, ?_⟩⟩
                      intro r t hmem
                      rw [hgsSucc] at hmem
                      simp only [stepGuards, instrDst?] at hmem
                      exact tagFact_rcUpdate ha hsame (hguards r t hmem)
                  | structBox =>
                      cases vs <;> simp only [Val.hasRep] at hvsr
                      rename_i a
                      obtain ⟨rc, f0, f1, ha⟩ := hvsr
                      have hsame : SameObjKind (.structObj rc f0 f1) (.structObj (rc + 1) f0 f1) :=
                        Or.inr (Or.inr ⟨rc, rc + 1, f0, f1, rfl, rfl⟩)
                      refine ⟨{ s with
                          instrIdx := s.instrIdx + 1
                          heap := heapSet s.heap a (.structObj (rc + 1) f0 f1) },
                        by simp [stepInstr, hvs, ha, HeapObj.incRc],
                        heapWellTyped_update hwt.heapOk ha,
                        regsWellTyped_rcUpdate ha hsame hwt.regsOk,
                        ⟨blk, hblk, hidxSucc, ?_⟩⟩
                      intro r t hmem
                      rw [hgsSucc] at hmem
                      simp only [stepGuards, instrDst?] at hmem
                      exact tagFact_rcUpdate ha hsame (hguards r t hmem)
          | rcDrop src =>
              simp only [verifyInstr, checkRcRep] at hvins
              cases hrep : lookupRep fn.regReps src with
              | none => simp [hrep] at hvins
              | some rep =>
                  simp only [hrep] at hvins
                  obtain ⟨vs, hvs, hvsr⟩ := hwt.regsOk src rep hrep
                  cases rep with
                  | scalarI64 => simp [IrRep.isRcEligible] at hvins
                  | scalarF64 => simp [IrRep.isRcEligible] at hvins
                  | rcPtr =>
                      cases vs <;> simp only [Val.hasRep] at hvsr
                      rename_i a
                      obtain ⟨rc, p, ha⟩ := hvsr
                      have hsame : SameObjKind (.rcObj rc p) (.rcObj (rc - 1) p) :=
                        Or.inl ⟨rc, rc - 1, p, rfl, rfl⟩
                      refine ⟨{ s with
                          instrIdx := s.instrIdx + 1
                          heap := heapSet s.heap a (.rcObj (rc - 1) p) },
                        by simp [stepInstr, hvs, ha, HeapObj.decRc],
                        heapWellTyped_update hwt.heapOk ha,
                        regsWellTyped_rcUpdate ha hsame hwt.regsOk,
                        ⟨blk, hblk, hidxSucc, ?_⟩⟩
                      intro r t hmem
                      rw [hgsSucc] at hmem
                      simp only [stepGuards, instrDst?] at hmem
                      exact tagFact_rcUpdate ha hsame (hguards r t hmem)
                  | tagged =>
                      cases vs <;> simp only [Val.hasRep] at hvsr
                      rename_i a
                      obtain ⟨rc, tg, p, ha⟩ := hvsr
                      have hsame : SameObjKind (.taggedObj rc tg p) (.taggedObj (rc - 1) tg p) :=
                        Or.inr (Or.inl ⟨rc, rc - 1, tg, p, rfl, rfl⟩)
                      refine ⟨{ s with
                          instrIdx := s.instrIdx + 1
                          heap := heapSet s.heap a (.taggedObj (rc - 1) tg p) },
                        by simp [stepInstr, hvs, ha, HeapObj.decRc],
                        heapWellTyped_update hwt.heapOk ha,
                        regsWellTyped_rcUpdate ha hsame hwt.regsOk,
                        ⟨blk, hblk, hidxSucc, ?_⟩⟩
                      intro r t hmem
                      rw [hgsSucc] at hmem
                      simp only [stepGuards, instrDst?] at hmem
                      exact tagFact_rcUpdate ha hsame (hguards r t hmem)
                  | structBox =>
                      cases vs <;> simp only [Val.hasRep] at hvsr
                      rename_i a
                      obtain ⟨rc, f0, f1, ha⟩ := hvsr
                      have hsame : SameObjKind (.structObj rc f0 f1) (.structObj (rc - 1) f0 f1) :=
                        Or.inr (Or.inr ⟨rc, rc - 1, f0, f1, rfl, rfl⟩)
                      refine ⟨{ s with
                          instrIdx := s.instrIdx + 1
                          heap := heapSet s.heap a (.structObj (rc - 1) f0 f1) },
                        by simp [stepInstr, hvs, ha, HeapObj.decRc],
                        heapWellTyped_update hwt.heapOk ha,
                        regsWellTyped_rcUpdate ha hsame hwt.regsOk,
                        ⟨blk, hblk, hidxSucc, ?_⟩⟩
                      intro r t hmem
                      rw [hgsSucc] at hmem
                      simp only [stepGuards, instrDst?] at hmem
                      exact tagFact_rcUpdate ha hsame (hguards r t hmem)
          | derefRc dst src =>
              simp only [verifyInstr, Bool.and_eq_true] at hvins
              obtain ⟨hdst, hsrc⟩ := hvins
              simp only [checkRep, beq_iff_eq] at hsrc
              obtain ⟨vs, hvs, hvsr⟩ := hwt.regsOk src .rcPtr hsrc
              cases vs <;> simp only [Val.hasRep] at hvsr
              rename_i a
              obtain ⟨rc, p, ha⟩ := hvsr
              refine ⟨{ s with instrIdx := s.instrIdx + 1, regs := regSet s.regs dst (.vI64 p) },
                by simp [stepInstr, hvs, ha], hwt.heapOk,
                regsWellTyped_regSet hwt.regsOk hdst trivial,
                ⟨blk, hblk, hidxSucc, ?_⟩⟩
              intro r t hmem
              rw [hgsSucc] at hmem
              simp only [stepGuards, instrDst?] at hmem
              obtain ⟨hm, hne⟩ := mem_killGuard hmem
              exact tagFact_regSet_ne hne (hguards r t hm)
          | derefStruct0 dst src =>
              simp only [verifyInstr, Bool.and_eq_true] at hvins
              obtain ⟨hdst, hsrc⟩ := hvins
              simp only [checkRep, beq_iff_eq] at hsrc
              obtain ⟨vs, hvs, hvsr⟩ := hwt.regsOk src .structBox hsrc
              cases vs <;> simp only [Val.hasRep] at hvsr
              rename_i a
              obtain ⟨rc, f0, f1, ha⟩ := hvsr
              refine ⟨{ s with instrIdx := s.instrIdx + 1, regs := regSet s.regs dst (.vI64 f0) },
                by simp [stepInstr, hvs, ha], hwt.heapOk,
                regsWellTyped_regSet hwt.regsOk hdst trivial,
                ⟨blk, hblk, hidxSucc, ?_⟩⟩
              intro r t hmem
              rw [hgsSucc] at hmem
              simp only [stepGuards, instrDst?] at hmem
              obtain ⟨hm, hne⟩ := mem_killGuard hmem
              exact tagFact_regSet_ne hne (hguards r t hm)
          | unwrapTagged dst src expectedTag =>
              simp only [verifyInstr, Bool.and_eq_true] at hvins
              obtain ⟨⟨hdst, _⟩, hguard⟩ := hvins
              obtain ⟨a, rc, p, hvs, ha⟩ := hguards src expectedTag hguard
              refine ⟨{ s with instrIdx := s.instrIdx + 1, regs := regSet s.regs dst (.vI64 p) },
                by simp [stepInstr, hvs, ha], hwt.heapOk,
                regsWellTyped_regSet hwt.regsOk hdst trivial,
                ⟨blk, hblk, hidxSucc, ?_⟩⟩
              intro r t hmem
              rw [hgsSucc] at hmem
              simp only [stepGuards, instrDst?] at hmem
              obtain ⟨hm, hne⟩ := mem_killGuard hmem
              exact tagFact_regSet_ne hne (hguards r t hm)
      | none =>
          have hidxEq : s.instrIdx = blk.instrs.length := by
            cases Nat.lt_or_ge s.instrIdx blk.instrs.length with
            | inl hlt => simp [List.getElem?_eq_getElem hlt] at hget
            | inr hge => exact Nat.le_antisymm hidx hge
          have hendEq : guardsAt (lookupGuards fn.domGuards blk.id) blk.instrs s.instrIdx =
              endGuards := by
            rw [hidxEq]
            exact verifyInstrs_endGuards hins
          cases hterm : blk.term with
          | jmp target =>
              simp only [hterm, verifyEdge] at hvi
              cases htb : lookupBlock fn.blocks target with
              | none => simp [htb] at hvi
              | some tb =>
                  simp only [htb, Bool.and_eq_true] at hvi
                  obtain ⟨hvp, hvg⟩ := hvi
                  obtain ⟨regs', heval, htyped, hpres⟩ :=
                    evalPhis_progress_and_typed hwt.regsOk hwt.regsOk hvp
                  left
                  refine ⟨{ s with blkId := target, instrIdx := 0, regs := regs' },
                    by simp [stepTransfer, htb, heval], hwt.heapOk, htyped,
                    ⟨tb, htb, Nat.zero_le _, ?_⟩⟩
                  intro r t hmem
                  simp only [guardsAt] at hmem
                  have htbId : tb.id = target := (lookupBlock_mem htb).2
                  rw [htbId] at hmem
                  simp only [verifyEdgeGuards, List.all_eq_true, Bool.and_eq_true,
                    Bool.not_eq_true'] at hvg
                  have hpair := hvg (r, t) (List.contains_iff_mem.mp hmem)
                  have hold : TagFactHolds s.heap s.regs r t := by
                    apply hguards r t
                    rw [hendEq]
                    exact hpair.1
                  obtain ⟨a, rc, p, hr, ha⟩ := hold
                  exact ⟨a, rc, p, by dsimp only; rw [hpres r hpair.2]; exact hr, ha⟩
          | brTag scrut expectedTag thenBlk elseBlk =>
              simp only [hterm, Bool.and_eq_true] at hvi
              obtain ⟨⟨hscrut, hthen⟩, helse⟩ := hvi
              simp only [checkRep, beq_iff_eq] at hscrut
              obtain ⟨vs, hvs, hvsr⟩ := hwt.regsOk scrut .tagged hscrut
              cases vs <;> simp only [Val.hasRep] at hvsr
              rename_i a
              obtain ⟨rc, actualTag, p, ha⟩ := hvsr
              left
              by_cases htag : actualTag = expectedTag
              · subst htag
                simp only [verifyEdge] at hthen
                cases htb : lookupBlock fn.blocks thenBlk with
                | none => simp [htb] at hthen
                | some tb =>
                    simp only [htb, Bool.and_eq_true] at hthen
                    obtain ⟨hvp, hvg⟩ := hthen
                    obtain ⟨regs', heval, htyped, hpres⟩ :=
                      evalPhis_progress_and_typed hwt.regsOk hwt.regsOk hvp
                    refine ⟨{ s with blkId := thenBlk, instrIdx := 0, regs := regs' },
                      by simp [hvs, ha, stepTransfer, htb, heval], hwt.heapOk, htyped,
                      ⟨tb, htb, Nat.zero_le _, ?_⟩⟩
                    intro r t hmem
                    simp only [guardsAt] at hmem
                    have htbId : tb.id = thenBlk := (lookupBlock_mem htb).2
                    rw [htbId] at hmem
                    simp only [verifyEdgeGuards, List.all_eq_true, Bool.and_eq_true,
                      Bool.not_eq_true'] at hvg
                    have hpair := hvg (r, t) (List.contains_iff_mem.mp hmem)
                    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq,
                      Prod.mk.injEq] at hpair
                    rcases hpair.1 with ⟨rfl, rfl⟩ | holdIn
                    · exact ⟨a, rc, p, by dsimp only; rw [hpres r hpair.2]; exact hvs, ha⟩
                    · have hold : TagFactHolds s.heap s.regs r t := by
                        apply hguards r t; rw [hendEq]; exact holdIn
                      obtain ⟨a', rc', p', hr', ha'⟩ := hold
                      exact ⟨a', rc', p', by dsimp only; rw [hpres r hpair.2]; exact hr', ha'⟩
              · simp only [verifyEdge] at helse
                cases htb : lookupBlock fn.blocks elseBlk with
                | none => simp [htb] at helse
                | some tb =>
                    simp only [htb, Bool.and_eq_true] at helse
                    obtain ⟨hvp, hvg⟩ := helse
                    obtain ⟨regs', heval, htyped, hpres⟩ :=
                      evalPhis_progress_and_typed hwt.regsOk hwt.regsOk hvp
                    refine ⟨{ s with blkId := elseBlk, instrIdx := 0, regs := regs' },
                      by simp [hvs, ha, beq_false_of_ne htag, stepTransfer, htb, heval],
                      hwt.heapOk, htyped, ⟨tb, htb, Nat.zero_le _, ?_⟩⟩
                    intro r t hmem
                    simp only [guardsAt] at hmem
                    have htbId : tb.id = elseBlk := (lookupBlock_mem htb).2
                    rw [htbId] at hmem
                    simp only [verifyEdgeGuards, List.all_eq_true, Bool.and_eq_true,
                      Bool.not_eq_true'] at hvg
                    have hpair := hvg (r, t) (List.contains_iff_mem.mp hmem)
                    have hold : TagFactHolds s.heap s.regs r t := by
                      apply hguards r t; rw [hendEq]; exact hpair.1
                    obtain ⟨a', rc', p', hr', ha'⟩ := hold
                    exact ⟨a', rc', p', by dsimp only; rw [hpres r hpair.2]; exact hr', ha'⟩
          | ret src =>
              simp only [hterm, checkRep, beq_iff_eq] at hvi
              obtain ⟨v, hv, hvr⟩ := hwt.regsOk src fn.retRep hvi
              right
              exact ⟨v, by simp [hv], hvr⟩

/-- **Theorem 1 (`typed_ir_preservation`)**: Every small step from a well-typed
    state of a verified function preserves representation invariants
    (`HeapWellTyped`, `RegsWellTyped`, and dominated tag guards). -/
theorem typed_ir_preservation (fn : IrFunc) (s s' : ExecState)
    (hv : verifyTypedIr fn = true)
    (hwt : StateWellTyped fn s)
    (hstep : stepFn fn s = .stepped s') :
    StateWellTyped fn s' := by
  have hrun : s.halted = none := by
    cases hh : s.halted with
    | none => rfl
    | some v => simp [stepFn, hh] at hstep
  rcases typed_ir_step_sound fn s hv hwt hrun with ⟨s1, h1, hwt1⟩ | ⟨v, hret, _⟩
  · rw [h1] at hstep
    injection hstep with hEq
    subst hEq
    exact hwt1
  · rw [hret] at hstep
    cases hstep

/-- **Theorem 2 (`typed_ir_progress_no_stuck`)**: Any `verifyTypedIr = true`
    function in a well-typed state never gets stuck on null/scalar dereference,
    tag mismatch, or PHI arity mismatch. -/
theorem typed_ir_progress_no_stuck (fn : IrFunc) (s : ExecState)
    (hv : verifyTypedIr fn = true)
    (hwt : StateWellTyped fn s) :
    ∀ reason, stepFn fn s ≠ .stuck reason := by
  intro reason hstuck
  cases hh : s.halted with
  | some v =>
      simp [stepFn, hh] at hstuck
  | none =>
      rcases typed_ir_step_sound fn s hv hwt hh with ⟨s', h1, _⟩ | ⟨v, hret, _⟩
      · rw [h1] at hstuck; cases hstuck
      · rw [hret] at hstuck; cases hstuck

/-- Multi-step fuel executor for concrete witness evaluation and multi-step soundness. -/
def runSteps (fn : IrFunc) : Nat → ExecState → StepResult
  | 0, s => .stepped s
  | k + 1, s =>
      match stepFn fn s with
      | .stepped s' => runSteps fn k s'
      | .returned v => .returned v
      | .stuck r    => .stuck r

/-- **Corollary (`typed_ir_multi_step_no_stuck`)**: Over any number of steps `k`,
    a verified typed IR function never reaches a stuck state. -/
theorem typed_ir_multi_step_no_stuck (fn : IrFunc) (k : Nat) (s : ExecState)
    (hv : verifyTypedIr fn = true)
    (hwt : StateWellTyped fn s) :
    ∀ reason, runSteps fn k s ≠ .stuck reason := by
  induction k generalizing s with
  | zero =>
      intro reason h; simp [runSteps] at h
  | succ k ih =>
      intro reason h
      unfold runSteps at h
      cases hstep : stepFn fn s with
      | stepped s' =>
          simp only [hstep] at h
          exact ih s' (typed_ir_preservation fn s s' hv hwt hstep) reason h
      | returned v =>
          simp [hstep] at h
      | stuck r =>
          exact typed_ir_progress_no_stuck fn s hv hwt r hstep

/-! ### Concrete Positive & Negative IR Witness Checks (`decide` / `#eval`) -/

/-- Positive witness: allocates a tagged object (tag 7, payload 42), branches on
    `tag == 7`, unwraps under the dominated guard, joins via a well-typed PHI,
    and returns the resulting `scalarI64`. -/
def posWitnessFunc : IrFunc := {
  entry := 0
  retRep := .scalarI64
  regReps := [(0, .scalarI64), (1, .tagged), (2, .scalarI64), (3, .scalarI64), (4, .scalarI64)]
  blocks := [
    { id := 0
      phis := []
      instrs := [
        .constI64 0 42,
        .allocTagged 1 7 0,
        .rcDup 1,
        .rcDrop 1
      ]
      term := .brTag 1 7 1 2 },
    { id := 1
      phis := []
      instrs := [.unwrapTagged 2 1 7]
      term := .jmp 3 },
    { id := 2
      phis := []
      instrs := [.constI64 3 0]
      term := .jmp 3 },
    { id := 3
      phis := [{ dst := 4, rep := .scalarI64, incoming := [(1, 2), (2, 3)] }]
      instrs := []
      term := .ret 4 }
  ]
  domGuards := [(0, []), (1, [(1, 7)]), (2, []), (3, [])]
}

/-- Negative witness 1: `rcDup` applied to a `scalarI64` register. -/
def negScalarRcFunc : IrFunc := {
  entry := 0
  retRep := .scalarI64
  regReps := [(0, .scalarI64)]
  blocks := [
    { id := 0
      phis := []
      instrs := [.constI64 0 99, .rcDup 0]
      term := .ret 0 }
  ]
  domGuards := [(0, [])]
}

/-- Negative witness 2: `unwrapTagged` without a dominating `tag == 7` guard. -/
def negUnguardedUnwrapFunc : IrFunc := {
  entry := 0
  retRep := .scalarI64
  regReps := [(0, .scalarI64), (1, .tagged), (2, .scalarI64)]
  blocks := [
    { id := 0
      phis := []
      instrs := [.constI64 0 10, .allocTagged 1 3 0]
      term := .jmp 1 },
    { id := 1
      phis := []
      instrs := [.unwrapTagged 2 1 7]
      term := .ret 2 }
  ]
  domGuards := [(0, []), (1, [])]
}

/-- Negative witness 3: PHI node missing an incoming predecessor edge (arity mismatch). -/
def negPhiArityFunc : IrFunc := {
  entry := 0
  retRep := .scalarI64
  regReps := [(0, .scalarI64), (1, .tagged), (2, .scalarI64), (3, .scalarI64)]
  blocks := [
    { id := 0
      phis := []
      instrs := [.constI64 0 1, .allocTagged 1 1 0]
      term := .brTag 1 1 1 2 },
    { id := 1
      phis := []
      instrs := [.constI64 2 10]
      term := .jmp 3 },
    { id := 2
      phis := []
      instrs := [.constI64 2 20]
      term := .jmp 3 },
    { id := 3
      phis := [{ dst := 3, rep := .scalarI64, incoming := [(1, 2)] }]
      instrs := []
      term := .ret 3 }
  ]
  domGuards := [(0, []), (1, [(1, 1)]), (2, []), (3, [])]
}

/-- Negative witness 4: PHI node with mismatched incoming register representation. -/
def negPhiRepMismatchFunc : IrFunc := {
  entry := 0
  retRep := .scalarI64
  regReps := [(0, .scalarI64), (1, .tagged), (2, .scalarF64), (3, .scalarI64)]
  blocks := [
    { id := 0
      phis := []
      instrs := [.constI64 0 1, .allocTagged 1 1 0]
      term := .brTag 1 1 1 2 },
    { id := 1
      phis := []
      instrs := [.constI64 0 10]
      term := .jmp 3 },
    { id := 2
      phis := []
      instrs := [.constF64 2 0]
      term := .jmp 3 },
    { id := 3
      phis := [{ dst := 3, rep := .scalarI64, incoming := [(1, 0), (2, 2)] }]
      instrs := []
      term := .ret 3 }
  ]
  domGuards := [(0, []), (1, [(1, 1)]), (2, []), (3, [])]
}

theorem pos_witness_verifies : verifyTypedIr posWitnessFunc = true := by decide
theorem neg_scalar_rc_rejected : verifyTypedIr negScalarRcFunc = false := by decide
theorem neg_unguarded_unwrap_rejected : verifyTypedIr negUnguardedUnwrapFunc = false := by decide
theorem neg_phi_arity_rejected : verifyTypedIr negPhiArityFunc = false := by decide
theorem neg_phi_rep_mismatch_rejected : verifyTypedIr negPhiRepMismatchFunc = false := by decide

/-- Helper to run `posWitnessFunc` from a clean initial state. -/
def runPosWitness : Option Val :=
  let init : ExecState := {
    blkId := 0
    instrIdx := 0
    regs := fun _ => none
    heap := fun _ => none
    nextAddr := 0
    halted := none
  }
  match runSteps posWitnessFunc 20 init with
  | .returned v => some v
  | _ => none

/--
info: some (ZedVerify.TypedIrSoundness.Val.vI64 42)
-/
#guard_msgs in
#eval runPosWitness

/--
info: 'ZedVerify.TypedIrSoundness.typed_ir_preservation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms typed_ir_preservation

/--
info: 'ZedVerify.TypedIrSoundness.typed_ir_progress_no_stuck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms typed_ir_progress_no_stuck

/--
info: 'ZedVerify.TypedIrSoundness.typed_ir_multi_step_no_stuck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms typed_ir_multi_step_no_stuck

end ZedVerify.TypedIrSoundness
