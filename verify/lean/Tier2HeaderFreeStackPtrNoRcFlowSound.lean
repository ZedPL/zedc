/-
  Wave 74 — Zero-Trust Lean 4.36.0 Formal Soundness Proof
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Tier2HeaderFreeStackPtrNoRcFlowSound.lean

  5-Tier Zero-Alias Pointer-Kind Separation Theorem:
  Formalizes Zed's Unified Memory Plan (UMP) 5-Tier pointer-kind discipline,
  proving that a Tier-2 header-free stack pointer (`Placed::StackLocal`, which
  carries ZERO `ptr[-16]` 16-byte Perceus `S1RcHdr` reference-count header) can
  NEVER flow into:
    1. `s1_rc_dup` (reads & increments `ptr[-16]`),
    2. `s1_rc_drop` (reads & decrements `ptr[-16]`),
    3. a polymorphic `#any` slot (type-erased dynamic RC carrier),
    4. an escaping heap container (Tier-4 heap object field / global root),
    5. an escaping/owned call boundary, or
    6. an activation-frame return value.

  Escape Edges E1..E6 (Fail-Closed Separation Gates):
    - E1 (`e1Return`):        Frame return of a Tier-2 pointer (`retVar`).
    - E2 (`e2HeapStore`):     Store of a Tier-2 pointer into an escaping heap container.
    - E3 (`e3PolyAny`):       Boxing/coercion of a Tier-2 pointer into a `#any` slot.
    - E4 (`e4RcOp`):          Direct flow of a Tier-2 pointer into `s1_rc_dup` / `s1_rc_drop`.
    - E5 (`e5EscapingCall`):  Passing a Tier-2 pointer to an escaping/owned call.
    - E6 (`e6PhiKindMix`):    CFG PHI join collapsing a Tier-2 pointer with a Tier-4 RC pointer.

  Structure:
    - Section 1: 5-Tier UMP Hierarchy, Pointer-Kind Separation, & E1..E6 Promotion Gate.
    - Section 2: Concrete Typed Frame IR & Decidable Fail-Closed Verifier (`checkInstr`, `checkProg`).
    - Section 3: Concrete Operational Semantics with Explicit `ptr[-16]` Header Faults & Audit Logs.
    - Section 4: Separation Invariant (`StateWellSeparated`), Step & Multi-Step Soundness Theorems,
                 and Master 5-Tier Pointer-Kind Separation Theorem.
    - Section 5: Positive End-to-End Witnesses & Constructive Negative-Control Counterexample
                 Theorems for ALL Six Escape Edges E1..E6 (`decide`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/Tier2HeaderFreeStackPtrNoRcFlowSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/Tier2HeaderFreeStackPtrNoRcFlowSound.lean
-/

namespace ZedVerify.Tier2HeaderFreeStackPtrNoRcFlowSound

/-! ## Section 1: 5-Tier UMP Hierarchy, Pointer Kinds & Escape-Edge Gate E1..E6 -/

/-- The 5-Tier Unified Memory Plan (UMP) materialization hierarchy. -/
inductive MemTier where
  /-- Tier 0: `Elided::FusedStream` (vanished; 0 B heap, 0 B stack, 0 RC ops). -/
  | tier0FusedStream
  /-- Tier 1: `Elided::Scalarized` (SROA / SSA registers; 0 B heap, 0 B stack, 0 RC ops). -/
  | tier1Scalarized
  /-- Tier 2: `Placed::StackLocal` (header-free stack pointer; NO `ptr[-16]` RC header). -/
  | tier2StackHeaderFree
  /-- Tier 3: `Placed::RegionArena` (SESE bump arena; O(1) bulk reset, NO `ptr[-16]` RC header). -/
  | tier3RegionArena
  /-- Tier 4: `Placed::Heap` (Perceus heap object with 16-byte `S1RcHdr` at `ptr[-16]`). -/
  | tier4HeapRc
  deriving DecidableEq, Repr

/-- Number of Perceus RC header bytes located immediately before `ptr` (`ptr[-16]`). -/
def rcHeaderBytesOfTier : MemTier → Nat
  | .tier0FusedStream     => 0
  | .tier1Scalarized      => 0
  | .tier2StackHeaderFree => 0
  | .tier3RegionArena     => 0
  | .tier4HeapRc          => 16

/-- Static pointer-kind classification tracked by the SSA/frame verifier. -/
inductive PtrKind where
  /-- Unboxed scalar value (Tier 0 / Tier 1). -/
  | scalar
  /-- Tier-2 header-free stack pointer (NO `ptr[-16]` Perceus RC header). -/
  | tier2StackPtr
  /-- Tier-3 bump-arena pointer (NO `ptr[-16]` Perceus RC header). -/
  | tier3ArenaPtr
  /-- Tier-4 Perceus heap pointer (valid 16-byte `S1RcHdr` at `ptr[-16]`). -/
  | tier4HeapRcPtr
  /-- Polymorphic `#any` slot (may hold scalars or Tier-4 RC pointers, NEVER Tier-2/Tier-3). -/
  | polyAnySlot
  deriving DecidableEq, Repr

/-- True iff a `PtrKind` carries a valid `ptr[-16]` Perceus RC header (or safe `#any` RC wrapper). -/
def PtrKind.supportsRcOps : PtrKind → Bool
  | .scalar         => false
  | .tier2StackPtr  => false
  | .tier3ArenaPtr  => false
  | .tier4HeapRcPtr => true
  | .polyAnySlot    => true

/-- True iff a `PtrKind` is allowed to escape the activation frame (return, heap store, `#any`, call). -/
def PtrKind.canEscapeFrame : PtrKind → Bool
  | .scalar         => true
  | .tier2StackPtr  => false
  | .tier3ArenaPtr  => false
  | .tier4HeapRcPtr => true
  | .polyAnySlot    => true

/-- The six forbidden escape / illegal-flow edges E1..E6 for Tier-2 header-free stack pointers. -/
inductive EscapeEdge where
  /-- E1: Returning a Tier-2 pointer from its defining stack frame. -/
  | e1Return
  /-- E2: Storing a Tier-2 pointer into an escaping Tier-4 heap container. -/
  | e2HeapStore
  /-- E3: Boxing/coercing a Tier-2 pointer into a polymorphic `#any` slot. -/
  | e3PolyAny
  /-- E4: Flowing a Tier-2 pointer into `s1_rc_dup` or `s1_rc_drop` (`ptr[-16]` access). -/
  | e4RcOp
  /-- E5: Passing a Tier-2 pointer to an escaping / owned callee. -/
  | e5EscapingCall
  /-- E6: Merging a Tier-2 pointer with a different pointer kind at a CFG PHI join. -/
  | e6PhiKindMix
  deriving DecidableEq, Repr

/-- Static promotion certificate gating Tier-2 header-free stack allocation. -/
structure Tier2PromoCert where
  staticSizeOk     : Bool
  linearUnique     : Bool
  noE1Return       : Bool
  noE2HeapStore    : Bool
  noE3PolyAny      : Bool
  noE4RcOp         : Bool
  noE5EscapingCall : Bool
  noE6PhiKindMix   : Bool
  deriving DecidableEq, Repr

/-- Fail-closed promotion gate: Tier-2 header-free stack placement requires ALL 6 escape edges
    E1..E6 to be statically absent, plus static size and linear uniqueness. -/
def canPromoteTier2 (c : Tier2PromoCert) : Bool :=
  c.staticSizeOk &&
  c.linearUnique &&
  c.noE1Return &&
  c.noE2HeapStore &&
  c.noE3PolyAny &&
  c.noE4RcOp &&
  c.noE5EscapingCall &&
  c.noE6PhiKindMix

/-- Select allocation tier from `Tier2PromoCert` (fails closed to Tier-4 Perceus heap). -/
def selectAllocTier (c : Tier2PromoCert) : MemTier :=
  if canPromoteTier2 c then .tier2StackHeaderFree else .tier4HeapRc

/-- Resulting static `PtrKind` for an allocation gated by `Tier2PromoCert`. -/
def selectAllocPtrKind (c : Tier2PromoCert) : PtrKind :=
  if canPromoteTier2 c then .tier2StackPtr else .tier4HeapRcPtr

/-- Check whether a specific escape edge `e` is statically ruled out by `c`. -/
def certRulesOutEdge (c : Tier2PromoCert) : EscapeEdge → Bool
  | .e1Return       => c.noE1Return
  | .e2HeapStore    => c.noE2HeapStore
  | .e3PolyAny      => c.noE3PolyAny
  | .e4RcOp         => c.noE4RcOp
  | .e5EscapingCall => c.noE5EscapingCall
  | .e6PhiKindMix   => c.noE6PhiKindMix

theorem tier2_header_bytes_zero :
    rcHeaderBytesOfTier .tier2StackHeaderFree = 0 := rfl

theorem tier4_header_bytes_sixteen :
    rcHeaderBytesOfTier .tier4HeapRc = 16 := rfl

theorem canPromoteTier2_iff (c : Tier2PromoCert) :
    canPromoteTier2 c = true ↔
      c.staticSizeOk = true ∧
      c.linearUnique = true ∧
      c.noE1Return = true ∧
      c.noE2HeapStore = true ∧
      c.noE3PolyAny = true ∧
      c.noE4RcOp = true ∧
      c.noE5EscapingCall = true ∧
      c.noE6PhiKindMix = true := by
  unfold canPromoteTier2
  cases c.staticSizeOk <;> cases c.linearUnique <;>
  cases c.noE1Return <;> cases c.noE2HeapStore <;>
  cases c.noE3PolyAny <;> cases c.noE4RcOp <;>
  cases c.noE5EscapingCall <;> cases c.noE6PhiKindMix <;> simp

theorem canPromoteTier2_rules_out_every_edge (c : Tier2PromoCert)
    (h : canPromoteTier2 c = true) (e : EscapeEdge) :
    certRulesOutEdge c e = true := by
  have hc := (canPromoteTier2_iff c).mp h
  cases e <;> simp [certRulesOutEdge, hc]

theorem selectAllocTier_header_zero_when_promoted (c : Tier2PromoCert)
    (h : canPromoteTier2 c = true) :
    rcHeaderBytesOfTier (selectAllocTier c) = 0 := by
  simp [selectAllocTier, h, rcHeaderBytesOfTier]

theorem selectAllocTier_fails_closed_to_tier4 (c : Tier2PromoCert)
    (h : canPromoteTier2 c = false) :
    selectAllocTier c = .tier4HeapRc ∧ rcHeaderBytesOfTier (selectAllocTier c) = 16 := by
  simp [selectAllocTier, h, rcHeaderBytesOfTier]

/-! ## Section 2: Concrete Frame IR & Decidable Pointer-Kind Separation Verifier -/

abbrev Var := Nat
abbrev FieldIdx := Nat

/-- Concrete activation-frame IR covering all 5 tiers and escape edges E1..E6. -/
inductive Instr where
  /-- Tier 0/1 scalar integer constant. -/
  | constInt (dst : Var) (v : Int)
  /-- Allocate a Tier-2 header-free stack aggregate (or fail closed to Tier-4 heap). -/
  | allocTier2 (dst : Var) (cert : Tier2PromoCert) (init : List Int)
  /-- Allocate a Tier-3 bump-arena aggregate (no `ptr[-16]` RC header). -/
  | allocTier3 (dst : Var) (init : List Int)
  /-- Allocate a Tier-4 Perceus heap object (16-byte `ptr[-16]` RC header, `rc := 1`). -/
  | allocTier4 (dst : Var) (init : List Int)
  /-- SSA register copy preserving `PtrKind`. -/
  | copyVar (dst src : Var)
  /-- Read an integer payload field from a Tier-2, Tier-3, or Tier-4 aggregate. -/
  | readField (dst src : Var) (idx : FieldIdx)
  /-- Write a scalar integer into a payload field of a Tier-2, Tier-3, or Tier-4 aggregate. -/
  | writeField (dst : Var) (idx : FieldIdx) (valVar : Var)
  /-- Scalar addition `dst := a + b`. -/
  | addInt (dst a b : Var)
  /-- E4: Call `s1_rc_dup` (reads & increments `ptr[-16]` RC header). -/
  | s1RcDup (dst src : Var)
  /-- E4: Call `s1_rc_drop` (reads & decrements `ptr[-16]` RC header). -/
  | s1RcDrop (src : Var)
  /-- E3: Box a value into a polymorphic `#any` slot. -/
  | boxAny (dst src : Var)
  /-- E2: Store a value into an escaping Tier-4 heap container's child list. -/
  | heapContainerStore (container src : Var)
  /-- E5: Pass a value to an unknown / owned escaping call. -/
  | callEscaping (dst arg : Var)
  /-- E6: CFG PHI merge selecting `srcA` if `takeA` else `srcB`. -/
  | phiMerge (dst : Var) (takeA : Bool) (srcA srcB : Var)
  /-- E1: Return a value from the current activation frame. -/
  | retVar (src : Var)
  deriving DecidableEq, Repr

/-- Abstract environment mapping SSA variables to their statically verified `PtrKind`. -/
abbrev AbsEnv := Var → Option PtrKind

def AbsEnv.empty : AbsEnv := fun _ => none

def AbsEnv.set (env : AbsEnv) (x : Var) (k : PtrKind) : AbsEnv :=
  fun y => if y = x then some k else env y

theorem AbsEnv.set_self (env : AbsEnv) (x : Var) (k : PtrKind) :
    (env.set x k) x = some k := by
  simp [AbsEnv.set]

theorem AbsEnv.set_ne (env : AbsEnv) (x y : Var) (k : PtrKind) (h : y ≠ x) :
    (env.set x k) y = env y := by
  simp [AbsEnv.set, h]

/-- Decidable single-instruction pointer-kind separation verifier.
    Enforces fail-closed rejection of ALL six escape edges E1..E6 for Tier-2 (and Tier-3)
    header-free pointers. -/
def checkInstr (env : AbsEnv) : Instr → Option AbsEnv
  | .constInt dst _ =>
      some (env.set dst .scalar)
  | .allocTier2 dst cert _ =>
      some (env.set dst (selectAllocPtrKind cert))
  | .allocTier3 dst _ =>
      some (env.set dst .tier3ArenaPtr)
  | .allocTier4 dst _ =>
      some (env.set dst .tier4HeapRcPtr)
  | .copyVar dst src =>
      match env src with
      | some k => some (env.set dst k)
      | none   => none
  | .readField dst src _ =>
      match env src with
      | some .tier2StackPtr  => some (env.set dst .scalar)
      | some .tier3ArenaPtr  => some (env.set dst .scalar)
      | some .tier4HeapRcPtr => some (env.set dst .scalar)
      | _                    => none
  | .writeField dst _ valVar =>
      match env dst, env valVar with
      | some .tier2StackPtr,  some .scalar => some env
      | some .tier3ArenaPtr,  some .scalar => some env
      | some .tier4HeapRcPtr, some .scalar => some env
      | _, _                               => none
  | .addInt dst a b =>
      match env a, env b with
      | some .scalar, some .scalar => some (env.set dst .scalar)
      | _, _                       => none
  | .s1RcDup dst src =>
      match env src with
      | some k => if k.supportsRcOps then some (env.set dst k) else none
      | none   => none
  | .s1RcDrop src =>
      match env src with
      | some k => if k.supportsRcOps then some env else none
      | none   => none
  | .boxAny dst src =>
      match env src with
      | some k => if k.canEscapeFrame then some (env.set dst .polyAnySlot) else none
      | none   => none
  | .heapContainerStore container src =>
      match env container, env src with
      | some .tier4HeapRcPtr, some k => if k.canEscapeFrame then some env else none
      | _, _                         => none
  | .callEscaping dst arg =>
      match env arg with
      | some k => if k.canEscapeFrame then some (env.set dst .scalar) else none
      | none   => none
  | .phiMerge dst _ srcA srcB =>
      match env srcA, env srcB with
      | some kA, some kB => if kA == kB then some (env.set dst kA) else none
      | _, _             => none
  | .retVar src =>
      match env src with
      | some k => if k.canEscapeFrame then some env else none
      | none   => none

/-- Decidable whole-program pointer-kind separation verifier. -/
def checkProg (env : AbsEnv) : List Instr → Option AbsEnv
  | [] => some env
  | i :: rest =>
      match checkInstr env i with
      | some env' => checkProg env' rest
      | none      => none

/-! ## Section 3: Concrete Operational Semantics with `ptr[-16]` Header Faults & Audit Logs -/

/-- Concrete runtime values in the 5-Tier machine. -/
inductive RVal where
  | imm (n : Int)
  | stackPtr (slot : Nat)
  | arenaPtr (slot : Nat)
  | heapPtr (objId : Nat)
  | anyBox (inner : RVal)
  deriving DecidableEq, Repr

/-- True iff the value itself is a Tier-2 header-free stack pointer. -/
def RVal.isTier2StackPtr : RVal → Bool
  | .stackPtr _ => true
  | _           => false

/-- True iff the value is or transitively wraps (via `#any`) a Tier-2 header-free stack pointer. -/
def RVal.containsTier2StackPtr : RVal → Bool
  | .imm _        => false
  | .stackPtr _   => true
  | .arenaPtr _   => false
  | .heapPtr _    => false
  | .anyBox inner => inner.containsTier2StackPtr

/-- True iff the value is or transitively wraps a Tier-3 bump-arena pointer. -/
def RVal.containsTier3ArenaPtr : RVal → Bool
  | .imm _        => false
  | .stackPtr _   => false
  | .arenaPtr _   => true
  | .heapPtr _    => false
  | .anyBox inner => inner.containsTier3ArenaPtr

theorem rval_isTier2_imp_containsTier2 (v : RVal)
    (h : v.isTier2StackPtr = true) : v.containsTier2StackPtr = true := by
  cases v <;> simp [RVal.isTier2StackPtr, RVal.containsTier2StackPtr] at h ⊢

/-- Concrete runtime fault kinds distinguishing Tier-2 separation violations from general errors. -/
inductive FaultKind where
  /-- E4 violation: `s1_rc_dup` attempted to read/increment `ptr[-16]` on a header-free pointer. -/
  | noRcHeaderAtMinus16Dup
  /-- E4 violation: `s1_rc_drop` attempted to read/decrement `ptr[-16]` on a header-free pointer. -/
  | noRcHeaderAtMinus16Drop
  /-- E3 violation: Tier-2 header-free pointer flowed into a polymorphic `#any` slot. -/
  | tier2InPolyAnySlot
  /-- E2 violation: Tier-2 header-free pointer stored into an escaping Tier-4 heap container. -/
  | tier2InEscapingHeapContainer
  /-- E1 violation: Tier-2 header-free pointer escaped via activation-frame return. -/
  | tier2DanglingReturn
  /-- E5 violation: Tier-2 header-free pointer passed to an escaping/owned call. -/
  | tier2EscapingCall
  /-- General non-separation runtime errors (e.g., out-of-bounds field index or undefined var). -/
  | generalError
  deriving DecidableEq, Repr

/-- Predicate identifying any Tier-2 pointer-kind separation or `ptr[-16]` RC-header fault. -/
def FaultKind.isTier2SeparationFault : FaultKind → Bool
  | .noRcHeaderAtMinus16Dup       => true
  | .noRcHeaderAtMinus16Drop      => true
  | .tier2InPolyAnySlot           => true
  | .tier2InEscapingHeapContainer => true
  | .tier2DanglingReturn          => true
  | .tier2EscapingCall            => true
  | .generalError                 => false

/-- Tier-2 / Tier-3 header-free slot: structurally carries ZERO `rcHeader` word. -/
structure HeaderFreeSlot where
  fields : List Int
  deriving DecidableEq, Repr

/-- Tier-4 Perceus heap object: carries the 16-byte `ptr[-16]` RC header (`rcHeader`),
    integer payload fields, and escaping child references. -/
structure HeapObj where
  rcHeader : Nat
  fields   : List Int
  children : List RVal
  deriving DecidableEq, Repr

/-- Concrete register file. -/
abbrev RegFile := Var → Option RVal

def RegFile.empty : RegFile := fun _ => none

def RegFile.set (rf : RegFile) (x : Var) (v : RVal) : RegFile :=
  fun y => if y = x then some v else rf y

theorem RegFile.set_self (rf : RegFile) (x : Var) (v : RVal) :
    (rf.set x v) x = some v := by
  simp [RegFile.set]

theorem RegFile.set_ne (rf : RegFile) (x y : Var) (v : RVal) (h : y ≠ x) :
    (rf.set x v) y = rf y := by
  simp [RegFile.set, h]

/-- Helper: update element `idx` in a list if in bounds. -/
def listSet {α : Type} : List α → Nat → α → Option (List α)
  | [], _, _          => none
  | _ :: xs, 0, v     => some (v :: xs)
  | x :: xs, n + 1, v =>
      match listSet xs n v with
      | some xs' => some (x :: xs')
      | none     => none

theorem mem_listSet_of_mem {α : Type} {xs xs' : List α} {idx : Nat} {v w : α}
    (hSet : listSet xs idx v = some xs') (hMem : w ∈ xs') :
    w = v ∨ w ∈ xs := by
  induction xs generalizing idx xs' with
  | nil => simp [listSet] at hSet
  | cons x rest ih =>
      cases idx with
      | zero =>
          simp [listSet] at hSet
          subst hSet
          rcases List.mem_cons.mp hMem with rfl | hRest
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem x hRest)
      | succ n =>
          simp only [listSet] at hSet
          cases hRec : listSet rest n v with
          | none => simp [hRec] at hSet
          | some rest' =>
              simp [hRec] at hSet
              subst hSet
              rcases List.mem_cons.mp hMem with rfl | hRest'
              · exact Or.inr (List.mem_cons_self ..)
              · rcases ih hRec hRest' with rfl | hInRest
                · exact Or.inl rfl
                · exact Or.inr (List.mem_cons_of_mem x hInRest)

/-- Concrete machine state with explicit Tier-2/3/4 stores and flow audit logs. -/
structure MachState where
  regs             : RegFile
  stack            : List HeaderFreeSlot
  arena            : List HeaderFreeSlot
  heap             : List HeapObj
  rcDupArgs        : List RVal
  rcDropArgs       : List RVal
  anySlots         : List RVal
  escapingHeapRefs : List RVal

def MachState.empty : MachState :=
  { regs             := RegFile.empty
  , stack            := []
  , arena            := []
  , heap             := []
  , rcDupArgs        := []
  , rcDropArgs       := []
  , anySlots         := []
  , escapingHeapRefs := [] }

/-- Outcome of executing one or more instructions. -/
inductive StepResult where
  | ok (st : MachState)
  | ret (v : RVal) (st : MachState)
  | fault (k : FaultKind)

/-- Helper: execute `s1_rc_dup` on a runtime value `v`, updating `ptr[-16]` (`rcHeader`)
    for Tier-4 heap pointers and faulting immediately on header-free Tier-2/3 pointers. -/
def execRcDupVal (heap : List HeapObj) : RVal → Option (List HeapObj)
  | .imm _        => some heap
  | .stackPtr _   => none
  | .arenaPtr _   => none
  | .heapPtr id   =>
      match heap[id]? with
      | some obj => listSet heap id { obj with rcHeader := obj.rcHeader + 1 }
      | none     => none
  | .anyBox inner => execRcDupVal heap inner

/-- Helper: execute `s1_rc_drop` on a runtime value `v`, updating `ptr[-16]` (`rcHeader`)
    for Tier-4 heap pointers and faulting immediately on header-free Tier-2/3 pointers. -/
def execRcDropVal (heap : List HeapObj) : RVal → Option (List HeapObj)
  | .imm _        => some heap
  | .stackPtr _   => none
  | .arenaPtr _   => none
  | .heapPtr id   =>
      match heap[id]? with
      | some obj => listSet heap id { obj with rcHeader := obj.rcHeader - 1 }
      | none     => none
  | .anyBox inner => execRcDropVal heap inner

/-- Single-step operational semantics of the 5-Tier runtime machine. -/
def step (st : MachState) : Instr → StepResult
  | .constInt dst n =>
      .ok { st with regs := st.regs.set dst (.imm n) }
  | .allocTier2 dst cert init =>
      if canPromoteTier2 cert then
        let slotId := st.stack.length
        .ok { st with
                regs  := st.regs.set dst (.stackPtr slotId)
                stack := st.stack ++ [{ fields := init }] }
      else
        let objId := st.heap.length
        .ok { st with
                regs := st.regs.set dst (.heapPtr objId)
                heap := st.heap ++ [{ rcHeader := 1, fields := init, children := [] }] }
  | .allocTier3 dst init =>
      let slotId := st.arena.length
      .ok { st with
              regs  := st.regs.set dst (.arenaPtr slotId)
              arena := st.arena ++ [{ fields := init }] }
  | .allocTier4 dst init =>
      let objId := st.heap.length
      .ok { st with
              regs := st.regs.set dst (.heapPtr objId)
              heap := st.heap ++ [{ rcHeader := 1, fields := init, children := [] }] }
  | .copyVar dst src =>
      match st.regs src with
      | some v => .ok { st with regs := st.regs.set dst v }
      | none   => .fault .generalError
  | .readField dst src idx =>
      match st.regs src with
      | some (.stackPtr s) =>
          match st.stack[s]? with
          | some slot =>
              match slot.fields[idx]? with
              | some n => .ok { st with regs := st.regs.set dst (.imm n) }
              | none   => .fault .generalError
          | none => .fault .generalError
      | some (.arenaPtr s) =>
          match st.arena[s]? with
          | some slot =>
              match slot.fields[idx]? with
              | some n => .ok { st with regs := st.regs.set dst (.imm n) }
              | none   => .fault .generalError
          | none => .fault .generalError
      | some (.heapPtr id) =>
          match st.heap[id]? with
          | some obj =>
              match obj.fields[idx]? with
              | some n => .ok { st with regs := st.regs.set dst (.imm n) }
              | none   => .fault .generalError
          | none => .fault .generalError
      | _ => .fault .generalError
  | .writeField dst idx valVar =>
      match st.regs dst, st.regs valVar with
      | some (.stackPtr s), some (.imm n) =>
          match st.stack[s]? with
          | some slot =>
              match listSet slot.fields idx n with
              | some fs' =>
                  match listSet st.stack s { slot with fields := fs' } with
                  | some st' => .ok { st with stack := st' }
                  | none     => .fault .generalError
              | none => .fault .generalError
          | none => .fault .generalError
      | some (.arenaPtr s), some (.imm n) =>
          match st.arena[s]? with
          | some slot =>
              match listSet slot.fields idx n with
              | some fs' =>
                  match listSet st.arena s { slot with fields := fs' } with
                  | some ar' => .ok { st with arena := ar' }
                  | none     => .fault .generalError
              | none => .fault .generalError
          | none => .fault .generalError
      | some (.heapPtr id), some (.imm n) =>
          match st.heap[id]? with
          | some obj =>
              match listSet obj.fields idx n with
              | some fs' =>
                  match listSet st.heap id { obj with fields := fs' } with
                  | some hp' => .ok { st with heap := hp' }
                  | none     => .fault .generalError
              | none => .fault .generalError
          | none => .fault .generalError
      | _, _ => .fault .generalError
  | .addInt dst a b =>
      match st.regs a, st.regs b with
      | some (.imm x), some (.imm y) =>
          .ok { st with regs := st.regs.set dst (.imm (x + y)) }
      | _, _ => .fault .generalError
  | .s1RcDup dst src =>
      match st.regs src with
      | some v =>
          if v.containsTier2StackPtr || v.containsTier3ArenaPtr then
            .fault .noRcHeaderAtMinus16Dup
          else
            match execRcDupVal st.heap v with
            | some heap' =>
                .ok { st with
                        regs      := st.regs.set dst v
                        heap      := heap'
                        rcDupArgs := v :: st.rcDupArgs }
            | none => .fault .generalError
      | none => .fault .generalError
  | .s1RcDrop src =>
      match st.regs src with
      | some v =>
          if v.containsTier2StackPtr || v.containsTier3ArenaPtr then
            .fault .noRcHeaderAtMinus16Drop
          else
            match execRcDropVal st.heap v with
            | some heap' =>
                .ok { st with
                        heap       := heap'
                        rcDropArgs := v :: st.rcDropArgs }
            | none => .fault .generalError
      | none => .fault .generalError
  | .boxAny dst src =>
      match st.regs src with
      | some v =>
          if v.containsTier2StackPtr then
            .fault .tier2InPolyAnySlot
          else if v.containsTier3ArenaPtr then
            .fault .generalError
          else
            .ok { st with
                    regs     := st.regs.set dst (.anyBox v)
                    anySlots := v :: st.anySlots }
      | none => .fault .generalError
  | .heapContainerStore container src =>
      match st.regs container, st.regs src with
      | some (.heapPtr id), some v =>
          if v.containsTier2StackPtr then
            .fault .tier2InEscapingHeapContainer
          else if v.containsTier3ArenaPtr then
            .fault .generalError
          else
            match st.heap[id]? with
            | some obj =>
                match listSet st.heap id { obj with children := v :: obj.children } with
                | some heap' =>
                    .ok { st with
                            heap             := heap'
                            escapingHeapRefs := v :: st.escapingHeapRefs }
                | none => .fault .generalError
            | none => .fault .generalError
      | _, _ => .fault .generalError
  | .callEscaping dst arg =>
      match st.regs arg with
      | some v =>
          if v.containsTier2StackPtr then
            .fault .tier2EscapingCall
          else if v.containsTier3ArenaPtr then
            .fault .generalError
          else
            .ok { st with
                    regs             := st.regs.set dst (.imm 0)
                    escapingHeapRefs := v :: st.escapingHeapRefs }
      | none => .fault .generalError
  | .phiMerge dst takeA srcA srcB =>
      match st.regs srcA, st.regs srcB with
      | some vA, some vB =>
          let chosen := if takeA then vA else vB
          .ok { st with regs := st.regs.set dst chosen }
      | _, _ => .fault .generalError
  | .retVar src =>
      match st.regs src with
      | some v =>
          if v.containsTier2StackPtr then
            .fault .tier2DanglingReturn
          else if v.containsTier3ArenaPtr then
            .fault .generalError
          else
            .ret v st
      | none => .fault .generalError

/-- Multi-step operational execution of a program. -/
def exec (st : MachState) : List Instr → StepResult
  | [] => .ok st
  | i :: rest =>
      match step st i with
      | .ok st'     => exec st' rest
      | .ret v st'  => .ret v st'
      | .fault k    => .fault k

/-! ## Section 4: Separation Invariants, Soundness Proofs & Master Theorem -/

/-- Runtime-to-static pointer-kind conformance relation.
    Crucially, `polyAnySlot` enforces that NO Tier-2 (or Tier-3) header-free pointer
    is ever hidden inside an `#any` wrapper. -/
def ValHasKind : RVal → PtrKind → Prop
  | .imm _,       .scalar         => True
  | .stackPtr _,  .tier2StackPtr  => True
  | .arenaPtr _,  .tier3ArenaPtr  => True
  | .heapPtr _,   .tier4HeapRcPtr => True
  | .anyBox v,    .polyAnySlot    => v.containsTier2StackPtr = false ∧ v.containsTier3ArenaPtr = false
  | _,            _               => False

theorem valHasKind_not_tier2 {v : RVal} {k : PtrKind}
    (hV : ValHasKind v k) (hK : k ≠ .tier2StackPtr) :
    v.containsTier2StackPtr = false := by
  cases v <;> cases k <;> simp [ValHasKind, RVal.containsTier2StackPtr] at hV hK ⊢
  exact hV.1

theorem valHasKind_not_tier3 {v : RVal} {k : PtrKind}
    (hV : ValHasKind v k) (hK : k ≠ .tier3ArenaPtr) :
    v.containsTier3ArenaPtr = false := by
  cases v <;> cases k <;> simp [ValHasKind, RVal.containsTier3ArenaPtr] at hV hK ⊢
  exact hV.2

theorem valHasKind_supportsRcOps_no_headerfree {v : RVal} {k : PtrKind}
    (hV : ValHasKind v k) (hRc : k.supportsRcOps = true) :
    v.containsTier2StackPtr = false ∧ v.containsTier3ArenaPtr = false := by
  cases k <;> simp [PtrKind.supportsRcOps] at hRc
  · exact ⟨valHasKind_not_tier2 hV (by decide), valHasKind_not_tier3 hV (by decide)⟩
  · exact ⟨valHasKind_not_tier2 hV (by decide), valHasKind_not_tier3 hV (by decide)⟩

theorem valHasKind_canEscape_no_headerfree {v : RVal} {k : PtrKind}
    (hV : ValHasKind v k) (hEsc : k.canEscapeFrame = true) :
    v.containsTier2StackPtr = false ∧ v.containsTier3ArenaPtr = false := by
  cases k <;> simp [PtrKind.canEscapeFrame] at hEsc
  · exact ⟨valHasKind_not_tier2 hV (by decide), valHasKind_not_tier3 hV (by decide)⟩
  · exact ⟨valHasKind_not_tier2 hV (by decide), valHasKind_not_tier3 hV (by decide)⟩
  · exact ⟨valHasKind_not_tier2 hV (by decide), valHasKind_not_tier3 hV (by decide)⟩

/-- Global No-Tier-2-RC-Flow Invariant on a concrete machine state:
    a Tier-2 header-free stack pointer has NEVER flowed into `s1_rc_dup`, `s1_rc_drop`,
    any `#any` slot, any escaping heap container/call, or any Tier-4 heap object's children. -/
structure NoTier2FlowInvariant (st : MachState) : Prop where
  noDupTier2       : ∀ v ∈ st.rcDupArgs, v.containsTier2StackPtr = false
  noDropTier2      : ∀ v ∈ st.rcDropArgs, v.containsTier2StackPtr = false
  noAnyTier2       : ∀ v ∈ st.anySlots, v.containsTier2StackPtr = false
  noEscapingTier2  : ∀ v ∈ st.escapingHeapRefs, v.containsTier2StackPtr = false
  noHeapChildTier2 : ∀ obj ∈ st.heap, ∀ c ∈ obj.children, c.containsTier2StackPtr = false

private theorem NoTier2FlowInvariant.preserve_local {st : MachState}
    (h : NoTier2FlowInvariant st) (regs' : RegFile)
    (stack' arena' : List HeaderFreeSlot) :
    NoTier2FlowInvariant { st with regs := regs', stack := stack', arena := arena' } :=
  ⟨h.noDupTier2, h.noDropTier2, h.noAnyTier2, h.noEscapingTier2, h.noHeapChildTier2⟩

/-- Full inductive state separation invariant linking static `AbsEnv` and concrete `MachState`. -/
structure StateWellSeparated (env : AbsEnv) (st : MachState) : Prop where
  regsMatch : ∀ x k, env x = some k → ∃ v, st.regs x = some v ∧ ValHasKind v k
  flowInv   : NoTier2FlowInvariant st

theorem stateWellSeparated_empty :
    StateWellSeparated AbsEnv.empty MachState.empty := by
  refine ⟨?_, ?_⟩
  · intro x k h
    simp [AbsEnv.empty] at h
  · exact ⟨by simp [MachState.empty], by simp [MachState.empty],
           by simp [MachState.empty], by simp [MachState.empty],
           by simp [MachState.empty]⟩

private theorem regsMatch_set {env : AbsEnv} {rf : RegFile} {dst : Var} {v : RVal} {k : PtrKind}
    (hRegs : ∀ x k', env x = some k' → ∃ w, rf x = some w ∧ ValHasKind w k')
    (hVk : ValHasKind v k) :
    ∀ x k', (env.set dst k) x = some k' → ∃ w, (rf.set dst v) x = some w ∧ ValHasKind w k' := by
  intro x k' hEnv
  by_cases hEq : x = dst
  · subst hEq
    simp [AbsEnv.set] at hEnv
    subst hEnv
    exact ⟨v, RegFile.set_self rf x v, hVk⟩
  · rw [AbsEnv.set_ne env dst x k hEq] at hEnv
    rcases hRegs x k' hEnv with ⟨w, hW, hWk⟩
    exact ⟨w, by rw [RegFile.set_ne rf dst x v hEq]; exact hW, hWk⟩

private theorem execRcDupVal_preserves_heap_children {heap heap' : List HeapObj} {v : RVal}
    (hExec : execRcDupVal heap v = some heap')
    (hChild : ∀ obj ∈ heap, ∀ c ∈ obj.children, c.containsTier2StackPtr = false) :
    ∀ obj ∈ heap', ∀ c ∈ obj.children, c.containsTier2StackPtr = false := by
  induction v with
  | imm _ =>
      simp [execRcDupVal] at hExec
      subst hExec
      exact hChild
  | stackPtr _ =>
      simp [execRcDupVal] at hExec
  | arenaPtr _ =>
      simp [execRcDupVal] at hExec
  | heapPtr id =>
      simp only [execRcDupVal] at hExec
      cases hGet : heap[id]? with
      | none => simp [hGet] at hExec
      | some obj0 =>
          simp [hGet] at hExec
          intro obj hObj c hC
          rcases mem_listSet_of_mem hExec hObj with rfl | hOld
          · have hObj0Mem : obj0 ∈ heap := List.mem_of_getElem? hGet
            exact hChild obj0 hObj0Mem c hC
          · exact hChild obj hOld c hC
  | anyBox inner ih =>
      exact ih hExec

private theorem execRcDropVal_preserves_heap_children {heap heap' : List HeapObj} {v : RVal}
    (hExec : execRcDropVal heap v = some heap')
    (hChild : ∀ obj ∈ heap, ∀ c ∈ obj.children, c.containsTier2StackPtr = false) :
    ∀ obj ∈ heap', ∀ c ∈ obj.children, c.containsTier2StackPtr = false := by
  induction v with
  | imm _ =>
      simp [execRcDropVal] at hExec
      subst hExec
      exact hChild
  | stackPtr _ =>
      simp [execRcDropVal] at hExec
  | arenaPtr _ =>
      simp [execRcDropVal] at hExec
  | heapPtr id =>
      simp only [execRcDropVal] at hExec
      cases hGet : heap[id]? with
      | none => simp [hGet] at hExec
      | some obj0 =>
          simp [hGet] at hExec
          intro obj hObj c hC
          rcases mem_listSet_of_mem hExec hObj with rfl | hOld
          · have hObj0Mem : obj0 ∈ heap := List.mem_of_getElem? hGet
            exact hChild obj0 hObj0Mem c hC
          · exact hChild obj hOld c hC
  | anyBox inner ih =>
      exact ih hExec

/-- Step-level 5-Tier Pointer-Kind Separation Preservation Theorem:
    Any instruction accepted by `checkInstr` preserves `StateWellSeparated`, NEVER
    raises a Tier-2 separation or `ptr[-16]` RC-header fault, and never returns a Tier-2 pointer. -/
theorem step_preserves_separation {env env' : AbsEnv} {st : MachState} {i : Instr}
    (hSep : StateWellSeparated env st)
    (hChk : checkInstr env i = some env') :
    match step st i with
    | .ok st'    => StateWellSeparated env' st'
    | .ret v st' => StateWellSeparated env' st' ∧ v.containsTier2StackPtr = false
    | .fault k   => k.isTier2SeparationFault = false := by
  cases i with
  | constInt dst n =>
      simp [checkInstr] at hChk
      subst hChk
      simp only [step]
      exact ⟨regsMatch_set hSep.regsMatch trivial,
             hSep.flowInv.preserve_local _ st.stack st.arena⟩
  | allocTier2 dst cert init =>
      simp [checkInstr] at hChk
      subst hChk
      simp only [step]
      by_cases hP : canPromoteTier2 cert = true
      · simp only [hP, ↓reduceIte, selectAllocPtrKind]
        exact ⟨regsMatch_set hSep.regsMatch trivial,
               hSep.flowInv.preserve_local _ _ st.arena⟩
      · have hPf : canPromoteTier2 cert = false := Bool.eq_false_iff.mpr hP
        simp only [hPf, Bool.false_eq_true, ↓reduceIte, selectAllocPtrKind]
        refine ⟨regsMatch_set hSep.regsMatch trivial, ?_⟩
        refine ⟨hSep.flowInv.noDupTier2, hSep.flowInv.noDropTier2,
                hSep.flowInv.noAnyTier2, hSep.flowInv.noEscapingTier2, ?_⟩
        intro obj hObj c hC
        rcases List.mem_append.mp hObj with hOld | hNew
        · exact hSep.flowInv.noHeapChildTier2 obj hOld c hC
        · simp at hNew
          subst hNew
          simp at hC
  | allocTier3 dst init =>
      simp [checkInstr] at hChk
      subst hChk
      simp only [step]
      exact ⟨regsMatch_set hSep.regsMatch trivial,
             hSep.flowInv.preserve_local _ st.stack _⟩
  | allocTier4 dst init =>
      simp [checkInstr] at hChk
      subst hChk
      simp only [step]
      refine ⟨regsMatch_set hSep.regsMatch trivial, ?_⟩
      refine ⟨hSep.flowInv.noDupTier2, hSep.flowInv.noDropTier2,
              hSep.flowInv.noAnyTier2, hSep.flowInv.noEscapingTier2, ?_⟩
      intro obj hObj c hC
      rcases List.mem_append.mp hObj with hOld | hNew
      · exact hSep.flowInv.noHeapChildTier2 obj hOld c hC
      · simp at hNew
        subst hNew
        simp at hC
  | copyVar dst src =>
      simp only [checkInstr] at hChk
      cases hSrc : env src with
      | none => simp [hSrc] at hChk
      | some k =>
          simp [hSrc] at hChk
          subst hChk
          rcases hSep.regsMatch src k hSrc with ⟨v, hReg, hVk⟩
          simp only [step, hReg]
          exact ⟨regsMatch_set hSep.regsMatch hVk,
                 hSep.flowInv.preserve_local _ st.stack st.arena⟩
  | readField dst src idx =>
      simp only [checkInstr] at hChk
      cases hSrc : env src with
      | none => simp [hSrc] at hChk
      | some k =>
          cases k with
          | scalar | polyAnySlot => simp [hSrc] at hChk
          | tier2StackPtr =>
              simp [hSrc] at hChk
              subst hChk
              rcases hSep.regsMatch src .tier2StackPtr hSrc with ⟨v, hReg, hVk⟩
              cases v with
              | stackPtr s =>
                  simp only [step, hReg]
                  cases hSlot : st.stack[s]? with
                  | none => simp [FaultKind.isTier2SeparationFault]
                  | some slot =>
                      simp only
                      cases hFld : slot.fields[idx]? with
                      | none => simp [FaultKind.isTier2SeparationFault]
                      | some n =>
                          simp only
                          exact ⟨regsMatch_set hSep.regsMatch trivial,
                                 hSep.flowInv.preserve_local _ st.stack st.arena⟩
              | _ => simp [ValHasKind] at hVk
          | tier3ArenaPtr =>
              simp [hSrc] at hChk
              subst hChk
              rcases hSep.regsMatch src .tier3ArenaPtr hSrc with ⟨v, hReg, hVk⟩
              cases v with
              | arenaPtr s =>
                  simp only [step, hReg]
                  cases hSlot : st.arena[s]? with
                  | none => simp [FaultKind.isTier2SeparationFault]
                  | some slot =>
                      simp only
                      cases hFld : slot.fields[idx]? with
                      | none => simp [FaultKind.isTier2SeparationFault]
                      | some n =>
                          simp only
                          exact ⟨regsMatch_set hSep.regsMatch trivial,
                                 hSep.flowInv.preserve_local _ st.stack st.arena⟩
              | _ => simp [ValHasKind] at hVk
          | tier4HeapRcPtr =>
              simp [hSrc] at hChk
              subst hChk
              rcases hSep.regsMatch src .tier4HeapRcPtr hSrc with ⟨v, hReg, hVk⟩
              cases v with
              | heapPtr id =>
                  simp only [step, hReg]
                  cases hObj : st.heap[id]? with
                  | none => simp [FaultKind.isTier2SeparationFault]
                  | some obj =>
                      simp only
                      cases hFld : obj.fields[idx]? with
                      | none => simp [FaultKind.isTier2SeparationFault]
                      | some n =>
                          simp only
                          exact ⟨regsMatch_set hSep.regsMatch trivial,
                                 hSep.flowInv.preserve_local _ st.stack st.arena⟩
              | _ => simp [ValHasKind] at hVk
  | writeField dst idx valVar =>
      simp only [checkInstr] at hChk
      cases hDst : env dst with
      | none => simp [hDst] at hChk
      | some kDst =>
          cases hVal : env valVar with
          | none => simp [hDst, hVal] at hChk
          | some kVal =>
              cases kVal with
              | tier2StackPtr | tier3ArenaPtr | tier4HeapRcPtr | polyAnySlot =>
                  cases kDst <;> simp [hDst, hVal] at hChk
              | scalar =>
                  cases kDst with
                  | scalar | polyAnySlot => simp [hDst, hVal] at hChk
                  | tier2StackPtr =>
                      simp [hDst, hVal] at hChk
                      subst hChk
                      rcases hSep.regsMatch dst .tier2StackPtr hDst with ⟨vD, hRegD, hVkD⟩
                      rcases hSep.regsMatch valVar .scalar hVal with ⟨vV, hRegV, hVkV⟩
                      cases vD with
                      | stackPtr s =>
                          cases vV with
                          | imm n =>
                              simp only [step, hRegD, hRegV]
                              cases hSlot : st.stack[s]? with
                              | none => simp [FaultKind.isTier2SeparationFault]
                              | some slot =>
                                  simp only
                                  cases hFs : listSet slot.fields idx n with
                                  | none => simp [FaultKind.isTier2SeparationFault]
                                  | some fs' =>
                                      simp only
                                      cases hSt : listSet st.stack s { slot with fields := fs' } with
                                      | none => simp [FaultKind.isTier2SeparationFault]
                                      | some st' =>
                                          simp only
                                          exact ⟨hSep.regsMatch,
                                                 hSep.flowInv.preserve_local st.regs st' st.arena⟩
                          | _ => simp [ValHasKind] at hVkV
                      | _ => simp [ValHasKind] at hVkD
                  | tier3ArenaPtr =>
                      simp [hDst, hVal] at hChk
                      subst hChk
                      rcases hSep.regsMatch dst .tier3ArenaPtr hDst with ⟨vD, hRegD, hVkD⟩
                      rcases hSep.regsMatch valVar .scalar hVal with ⟨vV, hRegV, hVkV⟩
                      cases vD with
                      | arenaPtr s =>
                          cases vV with
                          | imm n =>
                              simp only [step, hRegD, hRegV]
                              cases hSlot : st.arena[s]? with
                              | none => simp [FaultKind.isTier2SeparationFault]
                              | some slot =>
                                  simp only
                                  cases hFs : listSet slot.fields idx n with
                                  | none => simp [FaultKind.isTier2SeparationFault]
                                  | some fs' =>
                                      simp only
                                      cases hAr : listSet st.arena s { slot with fields := fs' } with
                                      | none => simp [FaultKind.isTier2SeparationFault]
                                      | some ar' =>
                                          simp only
                                          exact ⟨hSep.regsMatch,
                                                 hSep.flowInv.preserve_local st.regs st.stack ar'⟩
                          | _ => simp [ValHasKind] at hVkV
                      | _ => simp [ValHasKind] at hVkD
                  | tier4HeapRcPtr =>
                      simp [hDst, hVal] at hChk
                      subst hChk
                      rcases hSep.regsMatch dst .tier4HeapRcPtr hDst with ⟨vD, hRegD, hVkD⟩
                      rcases hSep.regsMatch valVar .scalar hVal with ⟨vV, hRegV, hVkV⟩
                      cases vD with
                      | heapPtr id =>
                          cases vV with
                          | imm n =>
                              simp only [step, hRegD, hRegV]
                              cases hObj : st.heap[id]? with
                              | none => simp [FaultKind.isTier2SeparationFault]
                              | some obj =>
                                  simp only
                                  cases hFs : listSet obj.fields idx n with
                                  | none => simp [FaultKind.isTier2SeparationFault]
                                  | some fs' =>
                                      simp only
                                      cases hHp : listSet st.heap id { obj with fields := fs' } with
                                      | none => simp [FaultKind.isTier2SeparationFault]
                                      | some hp' =>
                                          simp only
                                          refine ⟨hSep.regsMatch, ?_⟩
                                          refine ⟨hSep.flowInv.noDupTier2, hSep.flowInv.noDropTier2,
                                                  hSep.flowInv.noAnyTier2, hSep.flowInv.noEscapingTier2, ?_⟩
                                          intro o hO c hC
                                          rcases mem_listSet_of_mem hHp hO with rfl | hOld
                                          · exact hSep.flowInv.noHeapChildTier2 obj (List.mem_of_getElem? hObj) c hC
                                          · exact hSep.flowInv.noHeapChildTier2 o hOld c hC
                          | _ => simp [ValHasKind] at hVkV
                      | _ => simp [ValHasKind] at hVkD
  | addInt dst a b =>
      simp only [checkInstr] at hChk
      cases hA : env a with
      | none => simp [hA] at hChk
      | some kA =>
          cases hB : env b with
          | none => simp [hA, hB] at hChk
          | some kB =>
              cases kA <;> cases kB <;> simp [hA, hB] at hChk
              subst hChk
              rcases hSep.regsMatch a .scalar hA with ⟨vA, hRegA, hVkA⟩
              rcases hSep.regsMatch b .scalar hB with ⟨vB, hRegB, hVkB⟩
              cases vA <;> cases vB <;> simp [ValHasKind] at hVkA hVkB
              simp only [step, hRegA, hRegB]
              exact ⟨regsMatch_set hSep.regsMatch trivial,
                     hSep.flowInv.preserve_local _ st.stack st.arena⟩
  | s1RcDup dst src =>
      simp only [checkInstr] at hChk
      cases hSrc : env src with
      | none => simp [hSrc] at hChk
      | some k =>
          simp only [hSrc] at hChk
          split at hChk
          · rename_i hRc
            simp at hChk
            subst hChk
            rcases hSep.regsMatch src k hSrc with ⟨v, hReg, hVk⟩
            have ⟨hNoT2, hNoT3⟩ := valHasKind_supportsRcOps_no_headerfree hVk hRc
            simp only [step, hReg, hNoT2, hNoT3, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            cases hDup : execRcDupVal st.heap v with
            | none => simp [FaultKind.isTier2SeparationFault]
            | some heap' =>
                simp only
                refine ⟨regsMatch_set hSep.regsMatch hVk, ?_⟩
                refine ⟨?_, hSep.flowInv.noDropTier2, hSep.flowInv.noAnyTier2,
                        hSep.flowInv.noEscapingTier2,
                        execRcDupVal_preserves_heap_children hDup hSep.flowInv.noHeapChildTier2⟩
                intro w hW
                rcases List.mem_cons.mp hW with rfl | hOld
                · exact hNoT2
                · exact hSep.flowInv.noDupTier2 w hOld
          · simp at hChk
  | s1RcDrop src =>
      simp only [checkInstr] at hChk
      cases hSrc : env src with
      | none => simp [hSrc] at hChk
      | some k =>
          simp only [hSrc] at hChk
          split at hChk
          · rename_i hRc
            simp at hChk
            subst hChk
            rcases hSep.regsMatch src k hSrc with ⟨v, hReg, hVk⟩
            have ⟨hNoT2, hNoT3⟩ := valHasKind_supportsRcOps_no_headerfree hVk hRc
            simp only [step, hReg, hNoT2, hNoT3, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            cases hDrop : execRcDropVal st.heap v with
            | none => simp [FaultKind.isTier2SeparationFault]
            | some heap' =>
                simp only
                refine ⟨hSep.regsMatch, ?_⟩
                refine ⟨hSep.flowInv.noDupTier2, ?_, hSep.flowInv.noAnyTier2,
                        hSep.flowInv.noEscapingTier2,
                        execRcDropVal_preserves_heap_children hDrop hSep.flowInv.noHeapChildTier2⟩
                intro w hW
                rcases List.mem_cons.mp hW with rfl | hOld
                · exact hNoT2
                · exact hSep.flowInv.noDropTier2 w hOld
          · simp at hChk
  | boxAny dst src =>
      simp only [checkInstr] at hChk
      cases hSrc : env src with
      | none => simp [hSrc] at hChk
      | some k =>
          simp only [hSrc] at hChk
          split at hChk
          · rename_i hEsc
            simp at hChk
            subst hChk
            rcases hSep.regsMatch src k hSrc with ⟨v, hReg, hVk⟩
            have ⟨hNoT2, hNoT3⟩ := valHasKind_canEscape_no_headerfree hVk hEsc
            simp only [step, hReg, hNoT2, hNoT3, Bool.false_eq_true, ↓reduceIte]
            refine ⟨regsMatch_set hSep.regsMatch ⟨hNoT2, hNoT3⟩, ?_⟩
            refine ⟨hSep.flowInv.noDupTier2, hSep.flowInv.noDropTier2, ?_,
                    hSep.flowInv.noEscapingTier2, hSep.flowInv.noHeapChildTier2⟩
            intro w hW
            rcases List.mem_cons.mp hW with rfl | hOld
            · exact hNoT2
            · exact hSep.flowInv.noAnyTier2 w hOld
          · simp at hChk
  | heapContainerStore container src =>
      simp only [checkInstr] at hChk
      cases hC : env container with
      | none => simp [hC] at hChk
      | some kC =>
          cases hS : env src with
          | none => simp [hC, hS] at hChk
          | some kS =>
              cases kC with
              | scalar | tier2StackPtr | tier3ArenaPtr | polyAnySlot =>
                  simp [hC, hS] at hChk
              | tier4HeapRcPtr =>
                  simp only [hC, hS] at hChk
                  split at hChk
                  · rename_i hEsc
                    simp at hChk
                    subst hChk
                    rcases hSep.regsMatch container .tier4HeapRcPtr hC with ⟨vC, hRegC, hVkC⟩
                    rcases hSep.regsMatch src kS hS with ⟨vS, hRegS, hVkS⟩
                    have ⟨hNoT2, hNoT3⟩ := valHasKind_canEscape_no_headerfree hVkS hEsc
                    cases vC with
                    | heapPtr id =>
                        simp only [step, hRegC, hRegS, hNoT2, hNoT3, Bool.false_eq_true, ↓reduceIte]
                        cases hObj : st.heap[id]? with
                        | none => simp [FaultKind.isTier2SeparationFault]
                        | some obj =>
                            simp only
                            cases hHp : listSet st.heap id { obj with children := vS :: obj.children } with
                            | none => simp [FaultKind.isTier2SeparationFault]
                            | some heap' =>
                                simp only
                                refine ⟨hSep.regsMatch, ?_⟩
                                refine ⟨hSep.flowInv.noDupTier2, hSep.flowInv.noDropTier2,
                                        hSep.flowInv.noAnyTier2, ?_, ?_⟩
                                · intro w hW
                                  rcases List.mem_cons.mp hW with rfl | hOld
                                  · exact hNoT2
                                  · exact hSep.flowInv.noEscapingTier2 w hOld
                                · intro o hO c hChild
                                  rcases mem_listSet_of_mem hHp hO with rfl | hOld
                                  · rcases List.mem_cons.mp hChild with rfl | hOldC
                                    · exact hNoT2
                                    · exact hSep.flowInv.noHeapChildTier2 obj (List.mem_of_getElem? hObj) c hOldC
                                  · exact hSep.flowInv.noHeapChildTier2 o hOld c hChild
                    | _ => simp [ValHasKind] at hVkC
                  · simp at hChk
  | callEscaping dst arg =>
      simp only [checkInstr] at hChk
      cases hArg : env arg with
      | none => simp [hArg] at hChk
      | some k =>
          simp only [hArg] at hChk
          split at hChk
          · rename_i hEsc
            simp at hChk
            subst hChk
            rcases hSep.regsMatch arg k hArg with ⟨v, hReg, hVk⟩
            have ⟨hNoT2, hNoT3⟩ := valHasKind_canEscape_no_headerfree hVk hEsc
            simp only [step, hReg, hNoT2, hNoT3, Bool.false_eq_true, ↓reduceIte]
            refine ⟨regsMatch_set hSep.regsMatch trivial, ?_⟩
            refine ⟨hSep.flowInv.noDupTier2, hSep.flowInv.noDropTier2,
                    hSep.flowInv.noAnyTier2, ?_, hSep.flowInv.noHeapChildTier2⟩
            intro w hW
            rcases List.mem_cons.mp hW with rfl | hOld
            · exact hNoT2
            · exact hSep.flowInv.noEscapingTier2 w hOld
          · simp at hChk
  | phiMerge dst takeA srcA srcB =>
      simp only [checkInstr] at hChk
      cases hA : env srcA with
      | none => simp [hA] at hChk
      | some kA =>
          cases hB : env srcB with
          | none => simp [hA, hB] at hChk
          | some kB =>
              simp only [hA, hB] at hChk
              split at hChk
              · rename_i hEq
                have hKeq : kA = kB := beq_iff_eq.mp hEq
                subst hKeq
                simp at hChk
                subst hChk
                rcases hSep.regsMatch srcA kA hA with ⟨vA, hRegA, hVkA⟩
                rcases hSep.regsMatch srcB kA hB with ⟨vB, hRegB, hVkB⟩
                simp only [step, hRegA, hRegB]
                cases takeA with
                | true  =>
                    exact ⟨regsMatch_set hSep.regsMatch hVkA,
                           hSep.flowInv.preserve_local _ st.stack st.arena⟩
                | false =>
                    exact ⟨regsMatch_set hSep.regsMatch hVkB,
                           hSep.flowInv.preserve_local _ st.stack st.arena⟩
              · simp at hChk
  | retVar src =>
      simp only [checkInstr] at hChk
      cases hSrc : env src with
      | none => simp [hSrc] at hChk
      | some k =>
          simp only [hSrc] at hChk
          split at hChk
          · rename_i hEsc
            simp at hChk
            subst hChk
            rcases hSep.regsMatch src k hSrc with ⟨v, hReg, hVk⟩
            have ⟨hNoT2, hNoT3⟩ := valHasKind_canEscape_no_headerfree hVk hEsc
            simp only [step, hReg, hNoT2, hNoT3, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hSep, trivial⟩
          · simp at hChk

/-- Multi-step 5-Tier Pointer-Kind Separation Preservation Theorem (arbitrary program length). -/
theorem exec_preserves_separation {env envFinal : AbsEnv} {st : MachState} {prog : List Instr}
    (hSep : StateWellSeparated env st)
    (hChk : checkProg env prog = some envFinal) :
    match exec st prog with
    | .ok st'    => NoTier2FlowInvariant st'
    | .ret v st' => NoTier2FlowInvariant st' ∧ v.containsTier2StackPtr = false
    | .fault k   => k.isTier2SeparationFault = false := by
  induction prog generalizing env st with
  | nil =>
      simp [exec]
      exact hSep.flowInv
  | cons i rest ih =>
      simp only [checkProg] at hChk
      cases hStepChk : checkInstr env i with
      | none => simp [hStepChk] at hChk
      | some env1 =>
          simp only [hStepChk] at hChk
          have hStep := step_preserves_separation hSep hStepChk
          simp only [exec]
          cases hRes : step st i with
          | ok st1 =>
              rw [hRes] at hStep
              exact ih hStep hChk
          | ret v st1 =>
              rw [hRes] at hStep
              exact ⟨hStep.1.flowInv, hStep.2⟩
          | fault k =>
              rw [hRes] at hStep
              exact hStep

/-- Master Theorem (5-Tier Zero-Alias Pointer-Kind Separation):
    For EVERY program `prog` accepted by the fail-closed verifier `checkProg AbsEnv.empty prog`:
      1. Execution NEVER triggers a `ptr[-16]` RC-header fault (`noRcHeaderAtMinus16Dup`,
         `noRcHeaderAtMinus16Drop`) or Tier-2 escape fault (`tier2InPolyAnySlot`,
         `tier2InEscapingHeapContainer`, `tier2DanglingReturn`, `tier2EscapingCall`);
      2. A Tier-2 header-free stack pointer NEVER flows into `s1_rc_dup`, `s1_rc_drop`,
         a polymorphic `#any` slot, an escaping heap container, an escaping call, or any
         Tier-4 heap object's children;
      3. No returned value ever contains a Tier-2 header-free stack pointer. -/
theorem master_five_tier_pointer_kind_separation {prog : List Instr} {envFinal : AbsEnv}
    (hChk : checkProg AbsEnv.empty prog = some envFinal) :
    match exec MachState.empty prog with
    | .ok st'    => NoTier2FlowInvariant st'
    | .ret v st' => NoTier2FlowInvariant st' ∧ v.containsTier2StackPtr = false
    | .fault k   => k.isTier2SeparationFault = false :=
  exec_preserves_separation stateWellSeparated_empty hChk

/-- Direct corollary: in any non-faulting final state of a verified program, no Tier-2 stack
    pointer ever reached `s1_rc_dup`, `s1_rc_drop`, `#any`, or an escaping heap container. -/
theorem verified_prog_zero_tier2_rc_or_escape_flow {prog : List Instr} {envFinal : AbsEnv}
    {v : RVal} {st' : MachState}
    (hChk : checkProg AbsEnv.empty prog = some envFinal)
    (hExec : exec MachState.empty prog = .ret v st') :
    (∀ w ∈ st'.rcDupArgs, w.containsTier2StackPtr = false) ∧
    (∀ w ∈ st'.rcDropArgs, w.containsTier2StackPtr = false) ∧
    (∀ w ∈ st'.anySlots, w.containsTier2StackPtr = false) ∧
    (∀ w ∈ st'.escapingHeapRefs, w.containsTier2StackPtr = false) ∧
    (∀ obj ∈ st'.heap, ∀ c ∈ obj.children, c.containsTier2StackPtr = false) ∧
    v.containsTier2StackPtr = false := by
  have hM := master_five_tier_pointer_kind_separation hChk
  rw [hExec] at hM
  exact ⟨hM.1.noDupTier2, hM.1.noDropTier2, hM.1.noAnyTier2,
         hM.1.noEscapingTier2, hM.1.noHeapChildTier2, hM.2⟩

/-! ## Section 5: Positive End-to-End Witnesses & Negative Controls CE1..CE6 (`decide`) -/

private def validTier2Cert : Tier2PromoCert :=
  { staticSizeOk     := true
  , linearUnique     := true
  , noE1Return       := true
  , noE2HeapStore    := true
  , noE3PolyAny      := true
  , noE4RcOp         := true
  , noE5EscapingCall := true
  , noE6PhiKindMix   := true }

private def resultRetVal : StepResult → Option RVal
  | .ret v _ => some v
  | _        => none

private def resultFault : StepResult → Option FaultKind
  | .fault k => some k
  | _        => none

private def resultStackLen : StepResult → Option Nat
  | .ok st    => some st.stack.length
  | .ret _ st => some st.stack.length
  | .fault _  => none

private def resultHeapLen : StepResult → Option Nat
  | .ok st    => some st.heap.length
  | .ret _ st => some st.heap.length
  | .fault _  => none

/-- Positive Witness 1: Pure Tier-2 header-free stack aggregate with field read/write and scalar
    return. Allocates 1 header-free stack slot, 0 heap objects, 0 RC ops, returns `32`. -/
theorem witness1_pure_tier2_header_free_stack_safe :
    let prog : List Instr :=
      [ .allocTier2 0 validTier2Cert [10, 20]
      , .constInt 1 22
      , .writeField 0 1 1
      , .readField 2 0 0
      , .readField 3 0 1
      , .addInt 4 2 3
      , .retVar 4 ]
    (checkProg AbsEnv.empty prog).isSome = true ∧
    resultRetVal (exec MachState.empty prog) = some (.imm 32) ∧
    resultStackLen (exec MachState.empty prog) = some 1 ∧
    resultHeapLen (exec MachState.empty prog) = some 0 := by decide

/-- Positive Witness 2: Mixed 5-Tier program combining Tier-2 header-free stack pointers
    (including a same-kind Tier-2 PHI merge), Tier-3 arena, and Tier-4 Perceus heap objects
    undergoing `s1_rc_dup`, `s1_rc_drop`, `#any` boxing, heap container storage, and escaping
    calls — all strictly separated and verified with zero faults. -/
theorem witness2_mixed_five_tier_separated_program :
    let prog : List Instr :=
      [ .allocTier2 0 validTier2Cert [7, 13]
      , .allocTier2 1 validTier2Cert [30, 40]
      , .phiMerge 2 true 0 1
      , .readField 3 2 1
      , .allocTier4 4 [87]
      , .s1RcDup 5 4
      , .boxAny 6 5
      , .heapContainerStore 4 6
      , .callEscaping 7 6
      , .readField 8 4 0
      , .s1RcDrop 5
      , .addInt 9 3 8
      , .retVar 9 ]
    (checkProg AbsEnv.empty prog).isSome = true ∧
    resultRetVal (exec MachState.empty prog) = some (.imm 100) ∧
    resultStackLen (exec MachState.empty prog) = some 2 ∧
    resultHeapLen (exec MachState.empty prog) = some 1 := by decide

/-- CE1 (Escape Edge E1 — Frame Return):
    Violating E1 (`noE1Return = false`) fails `canPromoteTier2` (demoting to Tier-4 heap);
    forcing Tier-2 allocation and returning it is rejected by `checkProg` (`= none`) and
    faults at runtime with `.tier2DanglingReturn`. -/
theorem ce1_escape_edge_e1_return_rejected_and_faults :
    let badCert : Tier2PromoCert := { validTier2Cert with noE1Return := false }
    let forcedProg : List Instr :=
      [ .allocTier2 0 validTier2Cert [1, 2]
      , .retVar 0 ]
    canPromoteTier2 badCert = false ∧
    selectAllocTier badCert = .tier4HeapRc ∧
    checkProg AbsEnv.empty forcedProg = none ∧
    resultFault (exec MachState.empty forcedProg) = some .tier2DanglingReturn := by decide

/-- CE2 (Escape Edge E2 — Escaping Heap Container Store):
    Violating E2 (`noE2HeapStore = false`) fails `canPromoteTier2`; forcing a Tier-2 pointer
    into a Tier-4 heap container is rejected by `checkProg` (`= none`) and faults at runtime
    with `.tier2InEscapingHeapContainer`. -/
theorem ce2_escape_edge_e2_heap_container_store_rejected_and_faults :
    let badCert : Tier2PromoCert := { validTier2Cert with noE2HeapStore := false }
    let forcedProg : List Instr :=
      [ .allocTier4 0 [100]
      , .allocTier2 1 validTier2Cert [5]
      , .heapContainerStore 0 1
      , .retVar 0 ]
    canPromoteTier2 badCert = false ∧
    selectAllocTier badCert = .tier4HeapRc ∧
    checkProg AbsEnv.empty forcedProg = none ∧
    resultFault (exec MachState.empty forcedProg) = some .tier2InEscapingHeapContainer := by decide

/-- CE3 (Escape Edge E3 — Polymorphic `#any` Slot):
    Violating E3 (`noE3PolyAny = false`) fails `canPromoteTier2`; forcing a Tier-2 pointer
    into a polymorphic `#any` slot is rejected by `checkProg` (`= none`) and faults at runtime
    with `.tier2InPolyAnySlot`. -/
theorem ce3_escape_edge_e3_poly_any_slot_rejected_and_faults :
    let badCert : Tier2PromoCert := { validTier2Cert with noE3PolyAny := false }
    let forcedProg : List Instr :=
      [ .allocTier2 0 validTier2Cert [9]
      , .boxAny 1 0
      , .retVar 1 ]
    canPromoteTier2 badCert = false ∧
    selectAllocTier badCert = .tier4HeapRc ∧
    checkProg AbsEnv.empty forcedProg = none ∧
    resultFault (exec MachState.empty forcedProg) = some .tier2InPolyAnySlot := by decide

/-- CE4a (Escape Edge E4 — Direct `s1_rc_dup` on Tier-2 Header-Free Pointer):
    Violating E4 (`noE4RcOp = false`) fails `canPromoteTier2`; forcing a Tier-2 pointer
    into `s1_rc_dup` is rejected by `checkProg` (`= none`) and faults at runtime with
    `.noRcHeaderAtMinus16Dup` (no `ptr[-16]` Perceus RC header). -/
theorem ce4a_escape_edge_e4_s1_rc_dup_rejected_and_faults :
    let badCert : Tier2PromoCert := { validTier2Cert with noE4RcOp := false }
    let forcedProg : List Instr :=
      [ .allocTier2 0 validTier2Cert [42]
      , .s1RcDup 1 0
      , .readField 2 1 0
      , .retVar 2 ]
    canPromoteTier2 badCert = false ∧
    selectAllocTier badCert = .tier4HeapRc ∧
    checkProg AbsEnv.empty forcedProg = none ∧
    resultFault (exec MachState.empty forcedProg) = some .noRcHeaderAtMinus16Dup := by decide

/-- CE4b (Escape Edge E4 — Direct `s1_rc_drop` on Tier-2 Header-Free Pointer):
    Forcing a Tier-2 header-free stack pointer into `s1_rc_drop` is rejected by `checkProg`
    (`= none`) and faults at runtime with `.noRcHeaderAtMinus16Drop` (no `ptr[-16]` RC header). -/
theorem ce4b_escape_edge_e4_s1_rc_drop_rejected_and_faults :
    let forcedProg : List Instr :=
      [ .allocTier2 0 validTier2Cert [42]
      , .s1RcDrop 0
      , .constInt 1 0
      , .retVar 1 ]
    checkProg AbsEnv.empty forcedProg = none ∧
    resultFault (exec MachState.empty forcedProg) = some .noRcHeaderAtMinus16Drop := by decide

/-- CE5 (Escape Edge E5 — Escaping / Owned Call Boundary):
    Violating E5 (`noE5EscapingCall = false`) fails `canPromoteTier2`; passing a Tier-2
    pointer to an escaping call is rejected by `checkProg` (`= none`) and faults at runtime
    with `.tier2EscapingCall`. -/
theorem ce5_escape_edge_e5_escaping_call_rejected_and_faults :
    let badCert : Tier2PromoCert := { validTier2Cert with noE5EscapingCall := false }
    let forcedProg : List Instr :=
      [ .allocTier2 0 validTier2Cert [7]
      , .callEscaping 1 0
      , .retVar 1 ]
    canPromoteTier2 badCert = false ∧
    selectAllocTier badCert = .tier4HeapRc ∧
    checkProg AbsEnv.empty forcedProg = none ∧
    resultFault (exec MachState.empty forcedProg) = some .tier2EscapingCall := by decide

/-- CE6 (Escape Edge E6 — CFG PHI Pointer-Kind Collapse):
    Violating E6 (`noE6PhiKindMix = false`) fails `canPromoteTier2`; merging a Tier-2
    header-free stack pointer with a Tier-4 Perceus heap pointer at `phiMerge` and then
    running `s1_rc_drop` on the merged value is rejected by `checkProg` (`= none`), and
    taking the Tier-2 branch faults with `.noRcHeaderAtMinus16Drop` (whereas the Tier-4
    branch succeeds). -/
theorem ce6_escape_edge_e6_phi_kind_mix_rejected_and_faults :
    let badCert : Tier2PromoCert := { validTier2Cert with noE6PhiKindMix := false }
    let forcedProgTier2Branch : List Instr :=
      [ .allocTier2 0 validTier2Cert [11]
      , .allocTier4 1 [22]
      , .phiMerge 2 true 0 1
      , .s1RcDrop 2
      , .constInt 3 1
      , .retVar 3 ]
    let forcedProgTier4Branch : List Instr :=
      [ .allocTier2 0 validTier2Cert [11]
      , .allocTier4 1 [22]
      , .phiMerge 2 false 0 1
      , .s1RcDrop 2
      , .constInt 3 1
      , .retVar 3 ]
    canPromoteTier2 badCert = false ∧
    selectAllocTier badCert = .tier4HeapRc ∧
    checkProg AbsEnv.empty forcedProgTier2Branch = none ∧
    resultFault (exec MachState.empty forcedProgTier2Branch) = some .noRcHeaderAtMinus16Drop ∧
    resultRetVal (exec MachState.empty forcedProgTier4Branch) = some (.imm 1) := by decide

end ZedVerify.Tier2HeaderFreeStackPtrNoRcFlowSound
