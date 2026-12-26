/-
  PerceusTier2StackLocalSroaSound.lean

  Zero-Trust Lean 4.36 Formal Soundness Proof for:
    Beyond-Perceus Tier-2 Non-Escaping Stack-Local Array/Struct + Caller sret
    and Tier-1 SROA Promotion Soundness.

  Proves:
  1. Fail-closed escape & budget gating (E1..E6 escape edges, loop-carried check,
     size bounds <= 512 bytes for Tier-2 stack slots, static-index SROA gating).
  2. Zero heap allocation, zero Perceus RC traffic, and zero RC header bytes for
     every promoted Tier-1 SROA, Tier-2 stack-local, and Tier-2 caller-sret program.
  3. Lockstep bisimulation and exact value/fault equivalence between reference
     heap-allocated Perceus execution and optimized Tier-1/Tier-2/sret execution.
  4. Frame-exit safety: callee stack-local slots are reclaimed cleanly while
     caller-owned `sret` buffers survive frame exit with exact payload equality.
  5. Concrete negative-control refutation theorems (`¬ ...`) proving buggy variants
     (RC ops on header-free slots, dangling stack return, ignoring E2/loop/size/E3)
     violate safety or soundness.
  6. Executable `rfl` / `decide` witnesses exercising every tier and fault path.

  Pure Lean 4.36 core / `Init` only. Zero `sorry`, `admit`, `axiom`, `unsafe`,
  `implemented_by`, or `native_decide`.
-/

namespace ZedVerify.PerceusTier2StackLocalSroaSound

/-! ## Section 1: Memory Tiers, Escape Lattice & Allocation Site Classifier -/

/-- Beyond-Perceus memory tiers for fixed-size aggregate allocation sites. -/
inductive MemTier where
  | tier1SroaScalar : MemTier  -- Scalar-replaced in SSA registers (0 header, 0 heap, 0 RC)
  | tier2StackLocal : MemTier  -- Callee stack slot, header-free (0 header, 0 heap, 0 RC)
  | tier2CallerSret : MemTier  -- Caller-owned sret buffer, header-free (0 header, 0 heap, 0 RC)
  | tier4HeapRc     : MemTier  -- Standard Perceus heap object with 16B RC header
  deriving DecidableEq, Repr

/-- Fixed-size aggregate kinds eligible for Tier-1/Tier-2 analysis. -/
inductive AggKind where
  | fixedArr    (len : Nat)    : AggKind
  | fixedStruct (fields : Nat) : AggKind
  deriving DecidableEq, Repr

/-- Six-edge escape summary (E1..E6) produced by intraprocedural escape analysis. -/
structure EscapeEdges where
  e1Return         : Bool  -- E1: returned from current function
  e2HeapStore      : Bool  -- E2: stored into another heap/escaping container
  e3ClosureCapture : Bool  -- E3: captured by a closure or spawned task
  e4UnknownCall    : Bool  -- E4: passed to an unknown / non-borrowing callee
  e5AliasMerge     : Bool  -- E5: merged across phi/select with escaping handle
  e6AddrTaken      : Bool  -- E6: raw address taken or passed to FFI/unsafe
  deriving DecidableEq, Repr

/-- Metadata attached to an aggregate allocation site. -/
structure AllocSite where
  aggKind         : AggKind
  escapes         : EscapeEdges
  loopCarried     : Bool  -- True if live across loop back-edge / dynamic lifetime
  staticConstIdx  : Bool  -- True if all element accesses use compile-time constant indices
  sretEligible    : Bool  -- True if ABI provides caller-allocated sret slot for return
  deriving DecidableEq, Repr

/-- Word width (8 bytes on 64-bit targets). -/
def wordBytes : Nat := 8

/-- Perceus heap object header size in bytes (RC word + tag/len metadata). -/
def perceusRcHeaderBytes : Nat := 16

/-- Tier-1 SROA maximum element/field count (<= 4 words = 32 bytes). -/
def maxTier1SroaElems : Nat := 4

/-- Tier-2 stack-local / sret minimum & maximum fixed array length (1..64 words = <= 512 bytes). -/
def minTier2ArrLen : Nat := 1
def maxTier2ArrLen : Nat := 64

/-- Tier-2 stack-local / sret minimum & maximum struct fields (1..64 words = <= 512 bytes). -/
def minTier2StructFields : Nat := 1
def maxTier2StructFields : Nat := 64

/-- Tier-2 stack-slot byte budget (64 words * 8 bytes = 512 bytes). -/
def maxTier2StackBytes : Nat := 512

/-- Number of scalar words in an aggregate. -/
def aggSize : AggKind → Nat
  | .fixedArr len       => len
  | .fixedStruct fields => fields

/-- Payload size in bytes (excluding any RC header). -/
def aggPayloadBytes (k : AggKind) : Nat :=
  aggSize k * wordBytes

/-- True iff no escape edge (E1..E6) is active. -/
def noEscape (e : EscapeEdges) : Bool :=
  !e.e1Return && !e.e2HeapStore && !e.e3ClosureCapture &&
  !e.e4UnknownCall && !e.e5AliasMerge && !e.e6AddrTaken

/-- True iff ONLY E1 (direct function return) is active and E2..E6 are all false. -/
def sretEscapeOnly (e : EscapeEdges) : Bool :=
  e.e1Return && !e.e2HeapStore && !e.e3ClosureCapture &&
  !e.e4UnknownCall && !e.e5AliasMerge && !e.e6AddrTaken

/-- Tier-1 SROA size predicate: 1..4 scalar elements/fields. -/
def tier1SizeOk : AggKind → Bool
  | .fixedArr len       => decide (1 ≤ len ∧ len ≤ maxTier1SroaElems)
  | .fixedStruct fields => decide (1 ≤ fields ∧ fields ≤ maxTier1SroaElems)

/-- Tier-2 stack/sret size predicate: 1..64 scalar elements/fields (<= 512 bytes). -/
def tier2SizeOk : AggKind → Bool
  | .fixedArr len       => decide (minTier2ArrLen ≤ len ∧ len ≤ maxTier2ArrLen)
  | .fixedStruct fields => decide (minTier2StructFields ≤ fields ∧ fields ≤ maxTier2StructFields)

/-- Tier-1 SROA promotion predicate. -/
def canPromoteSroa (s : AllocSite) : Bool :=
  noEscape s.escapes && !s.loopCarried && s.staticConstIdx && tier1SizeOk s.aggKind

/-- Tier-2 callee stack-local promotion predicate. -/
def canPromoteStackLocal (s : AllocSite) : Bool :=
  noEscape s.escapes && !s.loopCarried && tier2SizeOk s.aggKind

/-- Tier-2 caller-allocated `sret` promotion predicate. -/
def canPromoteCallerSret (s : AllocSite) : Bool :=
  sretEscapeOnly s.escapes && !s.loopCarried && s.sretEligible && tier2SizeOk s.aggKind

/-- Fail-closed Beyond-Perceus site classifier. -/
def classifySite (s : AllocSite) : MemTier :=
  if canPromoteSroa s then
    .tier1SroaScalar
  else if canPromoteStackLocal s then
    .tier2StackLocal
  else if canPromoteCallerSret s then
    .tier2CallerSret
  else
    .tier4HeapRc

/-- True iff `t` is a header-free, zero-heap, zero-RC promoted tier. -/
def isPromotedTier : MemTier → Bool
  | .tier1SroaScalar => true
  | .tier2StackLocal => true
  | .tier2CallerSret => true
  | .tier4HeapRc     => false

/-- Header bytes required by a tier (0 for promoted tiers, 16 for Tier-4 heap). -/
def headerBytes : MemTier → Nat
  | .tier1SroaScalar => 0
  | .tier2StackLocal => 0
  | .tier2CallerSret => 0
  | .tier4HeapRc     => perceusRcHeaderBytes

/-- Heap bytes allocated by a tier for aggregate `k`. -/
def heapCostBytes (t : MemTier) (k : AggKind) : Nat :=
  match t with
  | .tier4HeapRc => perceusRcHeaderBytes + aggPayloadBytes k
  | _            => 0

/-! ## Section 2: Executable IR, Reference Heap Semantics & Optimized Tier Semantics -/

abbrev Reg := Nat
abbrev Handle := Nat

/-- Core IR instructions modeling scalar ops, aggregate alloc/get/set, Perceus RC, and sret/return. -/
inductive Instr where
  | loadImm   (dst : Reg) (val : Int) : Instr
  | add       (dst : Reg) (a : Reg) (b : Reg) : Instr
  | alloc     (dst : Handle) (site : AllocSite) (initVal : Int) : Instr
  | get       (dst : Reg) (obj : Handle) (idx : Int) : Instr
  | set       (obj : Handle) (idx : Int) (valReg : Reg) : Instr
  | dup       (obj : Handle) : Instr
  | drop      (obj : Handle) : Instr
  | sretWrite (obj : Handle) : Instr
  | retScalar (src : Reg) : Instr
  deriving DecidableEq, Repr

abbrev Prog := List Instr

/-- Observable runtime faults. -/
inductive Fault where
  | none            : Fault
  | outOfBounds     : Fault
  | useAfterFree    : Fault
  | rcHeaderCorrupt : Fault  -- Fault when RC op hits a header-free promoted slot
  deriving DecidableEq, Repr

/-- Perceus heap-allocated aggregate object with reference count. -/
structure HeapObj where
  rc      : Nat
  kind    : AggKind
  payload : List Int
  deriving DecidableEq, Repr

/-- Header-free promoted aggregate slot (SROA register bundle, stack slot, or caller sret buffer). -/
structure HeaderFreeSlot where
  kind    : AggKind
  payload : List Int
  deriving DecidableEq, Repr

/-- Functional map update helper. -/
def mapSet {α : Type} (m : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun k' => if k' = k then v else m k'

/-- List element update at natural index. -/
def listSet : List Int → Nat → Int → List Int
  | [],      _,     _ => []
  | _ :: xs, 0,     v => v :: xs
  | x :: xs, n + 1, v => x :: listSet xs n v

/-- Bounds-checked element read from payload. -/
def readElem (payload : List Int) (idx : Int) : Option Int :=
  if idx < 0 then
    none
  else
    let i := idx.toNat
    if h : i < payload.length then some (payload[i]) else none

/-- Bounds-checked element write to payload. -/
def writeElem (payload : List Int) (idx : Int) (v : Int) : Option (List Int) :=
  if idx < 0 then
    none
  else
    let i := idx.toNat
    if i < payload.length then some (listSet payload i v) else none

/-- Reference Perceus heap-only machine state. -/
structure HeapState where
  regs             : Reg → Int
  heap             : Handle → Option HeapObj
  retVal           : Option Int
  sretResult       : Option (List Int)
  fault            : Fault
  heapAllocs       : Nat
  rcOps            : Nat
  headerBytesAlloc : Nat

def initHeapState : HeapState where
  regs             := fun _ => 0
  heap             := fun _ => none
  retVal           := none
  sretResult       := none
  fault            := .none
  heapAllocs       := 0
  rcOps            := 0
  headerBytesAlloc := 0

/-- Single-step execution in the reference heap-allocated Perceus machine. -/
def stepHeap (st : HeapState) (ins : Instr) : HeapState :=
  if st.fault ≠ .none then
    st
  else
    match ins with
    | .loadImm dst v =>
      { st with regs := mapSet st.regs dst v }
    | .add dst a b =>
      { st with regs := mapSet st.regs dst (st.regs a + st.regs b) }
    | .alloc dst site initVal =>
      let obj : HeapObj :=
        { rc := 1, kind := site.aggKind, payload := List.replicate (aggSize site.aggKind) initVal }
      { st with
        heap := mapSet st.heap dst (some obj)
        heapAllocs := st.heapAllocs + 1
        rcOps := st.rcOps + 1
        headerBytesAlloc := st.headerBytesAlloc + perceusRcHeaderBytes }
    | .get dst obj idx =>
      match st.heap obj with
      | none => { st with fault := .useAfterFree }
      | some o =>
        match readElem o.payload idx with
        | none   => { st with fault := .outOfBounds }
        | some v => { st with regs := mapSet st.regs dst v }
    | .set obj idx valReg =>
      match st.heap obj with
      | none => { st with fault := .useAfterFree }
      | some o =>
        match writeElem o.payload idx (st.regs valReg) with
        | none          => { st with fault := .outOfBounds }
        | some payload' => { st with heap := mapSet st.heap obj (some { o with payload := payload' }) }
    | .dup obj =>
      match st.heap obj with
      | none   => { st with fault := .useAfterFree }
      | some o =>
        { st with
          heap := mapSet st.heap obj (some { o with rc := o.rc + 1 })
          rcOps := st.rcOps + 1 }
    | .drop obj =>
      match st.heap obj with
      | none   => { st with fault := .useAfterFree }
      | some o =>
        if o.rc ≤ 1 then
          { st with heap := mapSet st.heap obj none, rcOps := st.rcOps + 1 }
        else
          { st with heap := mapSet st.heap obj (some { o with rc := o.rc - 1 }), rcOps := st.rcOps + 1 }
    | .sretWrite obj =>
      match st.heap obj with
      | none   => { st with fault := .useAfterFree }
      | some o => { st with sretResult := some o.payload }
    | .retScalar src =>
      { st with retVal := some (st.regs src) }

/-- Multi-step execution in the reference Perceus heap machine. -/
def execHeap (st : HeapState) : Prog → HeapState
  | []        => st
  | ins :: ps => execHeap (stepHeap st ins) ps

/-- Full program execution in the reference Perceus heap machine. -/
def execHeapProg (p : Prog) : HeapState :=
  execHeap initHeapState p

/-- Optimized Beyond-Perceus machine state with disjoint header-free SROA/stack/sret storage. -/
structure OptState where
  regs             : Reg → Int
  sroa             : Handle → Option HeaderFreeSlot
  stack            : Handle → Option HeaderFreeSlot
  sretBuf          : Handle → Option HeaderFreeSlot
  heap             : Handle → Option HeapObj
  retVal           : Option Int
  sretResult       : Option (List Int)
  fault            : Fault
  heapAllocs       : Nat
  rcOps            : Nat
  headerBytesAlloc : Nat

def initOptState : OptState where
  regs             := fun _ => 0
  sroa             := fun _ => none
  stack            := fun _ => none
  sretBuf          := fun _ => none
  heap             := fun _ => none
  retVal           := none
  sretResult       := none
  fault            := .none
  heapAllocs       := 0
  rcOps            := 0
  headerBytesAlloc := 0

/-- Unified payload lookup across SROA, callee stack, caller sret buffer, and fallback heap. -/
def OptState.lookupPayload (st : OptState) (h : Handle) : Option (AggKind × List Int) :=
  match st.sroa h with
  | some s => some (s.kind, s.payload)
  | none =>
    match st.stack h with
    | some s => some (s.kind, s.payload)
    | none =>
      match st.sretBuf h with
      | some s => some (s.kind, s.payload)
      | none =>
        match st.heap h with
        | some o => some (o.kind, o.payload)
        | none   => none

/-- Single-step execution in the optimized Beyond-Perceus machine. -/
def stepOpt (st : OptState) (ins : Instr) : OptState :=
  if st.fault ≠ .none then
    st
  else
    match ins with
    | .loadImm dst v =>
      { st with regs := mapSet st.regs dst v }
    | .add dst a b =>
      { st with regs := mapSet st.regs dst (st.regs a + st.regs b) }
    | .alloc dst site initVal =>
      let payload := List.replicate (aggSize site.aggKind) initVal
      let slot : HeaderFreeSlot := { kind := site.aggKind, payload := payload }
      match classifySite site with
      | .tier1SroaScalar =>
        { st with
          sroa := mapSet st.sroa dst (some slot)
          stack := mapSet st.stack dst none
          sretBuf := mapSet st.sretBuf dst none
          heap := mapSet st.heap dst none }
      | .tier2StackLocal =>
        { st with
          sroa := mapSet st.sroa dst none
          stack := mapSet st.stack dst (some slot)
          sretBuf := mapSet st.sretBuf dst none
          heap := mapSet st.heap dst none }
      | .tier2CallerSret =>
        { st with
          sroa := mapSet st.sroa dst none
          stack := mapSet st.stack dst none
          sretBuf := mapSet st.sretBuf dst (some slot)
          heap := mapSet st.heap dst none }
      | .tier4HeapRc =>
        let obj : HeapObj := { rc := 1, kind := site.aggKind, payload := payload }
        { st with
          sroa := mapSet st.sroa dst none
          stack := mapSet st.stack dst none
          sretBuf := mapSet st.sretBuf dst none
          heap := mapSet st.heap dst (some obj)
          heapAllocs := st.heapAllocs + 1
          rcOps := st.rcOps + 1
          headerBytesAlloc := st.headerBytesAlloc + perceusRcHeaderBytes }
    | .get dst obj idx =>
      match st.lookupPayload obj with
      | none => { st with fault := .useAfterFree }
      | some (_, payload) =>
        match readElem payload idx with
        | none   => { st with fault := .outOfBounds }
        | some v => { st with regs := mapSet st.regs dst v }
    | .set obj idx valReg =>
      let v := st.regs valReg
      match st.sroa obj with
      | some s =>
        match writeElem s.payload idx v with
        | none          => { st with fault := .outOfBounds }
        | some payload' => { st with sroa := mapSet st.sroa obj (some { s with payload := payload' }) }
      | none =>
        match st.stack obj with
        | some s =>
          match writeElem s.payload idx v with
          | none          => { st with fault := .outOfBounds }
          | some payload' => { st with stack := mapSet st.stack obj (some { s with payload := payload' }) }
        | none =>
          match st.sretBuf obj with
          | some s =>
            match writeElem s.payload idx v with
            | none          => { st with fault := .outOfBounds }
            | some payload' => { st with sretBuf := mapSet st.sretBuf obj (some { s with payload := payload' }) }
          | none =>
            match st.heap obj with
            | some o =>
              match writeElem o.payload idx v with
              | none          => { st with fault := .outOfBounds }
              | some payload' => { st with heap := mapSet st.heap obj (some { o with payload := payload' }) }
            | none => { st with fault := .useAfterFree }
    | .dup obj =>
      match st.heap obj with
      | some o =>
        { st with
          heap := mapSet st.heap obj (some { o with rc := o.rc + 1 })
          rcOps := st.rcOps + 1 }
      | none =>
        match st.lookupPayload obj with
        | some _ => { st with fault := .rcHeaderCorrupt }
        | none   => { st with fault := .useAfterFree }
    | .drop obj =>
      match st.heap obj with
      | some o =>
        if o.rc ≤ 1 then
          { st with heap := mapSet st.heap obj none, rcOps := st.rcOps + 1 }
        else
          { st with heap := mapSet st.heap obj (some { o with rc := o.rc - 1 }), rcOps := st.rcOps + 1 }
      | none =>
        match st.lookupPayload obj with
        | some _ => { st with fault := .rcHeaderCorrupt }
        | none   => { st with fault := .useAfterFree }
    | .sretWrite obj =>
      match st.sretBuf obj with
      | some s => { st with sretResult := some s.payload }
      | none =>
        match st.heap obj with
        | some o => { st with sretResult := some o.payload }
        | none   => { st with fault := .useAfterFree }
    | .retScalar src =>
      { st with retVal := some (st.regs src) }

/-- Multi-step execution in the optimized Beyond-Perceus machine. -/
def execOpt (st : OptState) : Prog → OptState
  | []        => st
  | ins :: ps => execOpt (stepOpt st ins) ps

/-- Frame exit reclaims all callee-local SROA and Tier-2 stack slots while preserving
    caller-owned `sretBuf`, `sretResult`, `retVal`, and `heap`. -/
def exitOptFrame (st : OptState) : OptState :=
  { st with
    sroa := fun _ => none
    stack := fun _ => none }

/-- Full program execution in the optimized Beyond-Perceus machine (including frame exit). -/
def execOptProg (p : Prog) : OptState :=
  exitOptFrame (execOpt initOptState p)

/-! ## Section 3: Decidable Static Tier Verifier & Promoted-Program Predicate -/

abbrev StaticEnv := Handle → Option (MemTier × AggKind)

def emptyEnv : StaticEnv := fun _ => none

/-- Static verifier for a single instruction:
    - `dup`/`drop` are permitted ONLY on `tier4HeapRc` handles (never on header-free slots).
    - `sretWrite` is permitted ONLY on `tier2CallerSret` or `tier4HeapRc` handles
      (never on callee-local `tier1SroaScalar` or `tier2StackLocal`).
    - `get`/`set` require a statically allocated handle. -/
def checkInstr (env : StaticEnv) : Instr → Option StaticEnv
  | .loadImm _ _ => some env
  | .add _ _ _ => some env
  | .alloc dst site _ =>
    some (mapSet env dst (some (classifySite site, site.aggKind)))
  | .get _ obj _ =>
    match env obj with
    | some _ => some env
    | none   => none
  | .set obj _ _ =>
    match env obj with
    | some _ => some env
    | none   => none
  | .dup obj =>
    match env obj with
    | some (.tier4HeapRc, _) => some env
    | _                      => none
  | .drop obj =>
    match env obj with
    | some (.tier4HeapRc, _) => some env
    | _                      => none
  | .sretWrite obj =>
    match env obj with
    | some (.tier2CallerSret, _) => some env
    | some (.tier4HeapRc, _)     => some env
    | _                          => none
  | .retScalar _ => some env

/-- Static verifier for a whole program. -/
def checkProg (env : StaticEnv) : Prog → Option StaticEnv
  | []        => some env
  | ins :: ps =>
    match checkInstr env ins with
    | none      => none
    | some env' => checkProg env' ps

/-- Boolean wrapper for decidable program verification. -/
def isVerifiedProg (p : Prog) : Bool :=
  (checkProg emptyEnv p).isSome

/-- True iff an instruction never touches the Perceus heap or RC machinery. -/
def isPromotedInstr : Instr → Bool
  | .loadImm _ _      => true
  | .add _ _ _        => true
  | .alloc _ site _   => isPromotedTier (classifySite site)
  | .get _ _ _        => true
  | .set _ _ _        => true
  | .dup _            => false
  | .drop _           => false
  | .sretWrite _      => true
  | .retScalar _      => true

/-- True iff every instruction in `p` is heap-free and RC-free. -/
def allPromotedProg : Prog → Bool
  | []        => true
  | ins :: ps => isPromotedInstr ins && allPromotedProg ps

/-! ## Section 4: Fail-Closed Escape Gate & Budget Theorems (Theorems 1–17) -/

/-- Theorem 1: Any `E2` heap-store escape forces fallback to `tier4HeapRc`. -/
theorem tier4_when_e2_heap_store (s : AllocSite) (h : s.escapes.e2HeapStore = true) :
    classifySite s = .tier4HeapRc := by
  simp [classifySite, canPromoteSroa, canPromoteStackLocal, canPromoteCallerSret,
        noEscape, sretEscapeOnly, h]

/-- Theorem 2: Any `E3` closure/task capture forces fallback to `tier4HeapRc`. -/
theorem tier4_when_e3_closure_capture (s : AllocSite) (h : s.escapes.e3ClosureCapture = true) :
    classifySite s = .tier4HeapRc := by
  simp [classifySite, canPromoteSroa, canPromoteStackLocal, canPromoteCallerSret,
        noEscape, sretEscapeOnly, h]

/-- Theorem 3: Any `E4` unknown-callee escape forces fallback to `tier4HeapRc`. -/
theorem tier4_when_e4_unknown_call (s : AllocSite) (h : s.escapes.e4UnknownCall = true) :
    classifySite s = .tier4HeapRc := by
  simp [classifySite, canPromoteSroa, canPromoteStackLocal, canPromoteCallerSret,
        noEscape, sretEscapeOnly, h]

/-- Theorem 4: Any `E5` alias-merge escape forces fallback to `tier4HeapRc`. -/
theorem tier4_when_e5_alias_merge (s : AllocSite) (h : s.escapes.e5AliasMerge = true) :
    classifySite s = .tier4HeapRc := by
  simp [classifySite, canPromoteSroa, canPromoteStackLocal, canPromoteCallerSret,
        noEscape, sretEscapeOnly, h]

/-- Theorem 5: Any `E6` address-taken/FFI escape forces fallback to `tier4HeapRc`. -/
theorem tier4_when_e6_addr_taken (s : AllocSite) (h : s.escapes.e6AddrTaken = true) :
    classifySite s = .tier4HeapRc := by
  simp [classifySite, canPromoteSroa, canPromoteStackLocal, canPromoteCallerSret,
        noEscape, sretEscapeOnly, h]

/-- Theorem 6: Returning (`E1`) without `sretEligible` forces fallback to `tier4HeapRc`. -/
theorem tier4_when_e1_without_sret (s : AllocSite)
    (he1 : s.escapes.e1Return = true) (hns : s.sretEligible = false) :
    classifySite s = .tier4HeapRc := by
  simp [classifySite, canPromoteSroa, canPromoteStackLocal, canPromoteCallerSret,
        noEscape, sretEscapeOnly, he1, hns]

/-- Theorem 7: Loop-carried lifetime forces fallback to `tier4HeapRc`. -/
theorem tier4_when_loop_carried (s : AllocSite) (hl : s.loopCarried = true) :
    classifySite s = .tier4HeapRc := by
  simp [classifySite, canPromoteSroa, canPromoteStackLocal, canPromoteCallerSret, hl]

/-- Helper: Tier-1 size implies Tier-2 size. -/
theorem tier1SizeOk_implies_tier2SizeOk (k : AggKind) (h : tier1SizeOk k = true) :
    tier2SizeOk k = true := by
  cases k with
  | fixedArr len =>
    simp only [tier1SizeOk, maxTier1SroaElems] at h
    have h' := of_decide_eq_true h
    simp only [tier2SizeOk, minTier2ArrLen, maxTier2ArrLen]
    exact decide_eq_true (by omega)
  | fixedStruct fields =>
    simp only [tier1SizeOk, maxTier1SroaElems] at h
    have h' := of_decide_eq_true h
    simp only [tier2SizeOk, minTier2StructFields, maxTier2StructFields]
    exact decide_eq_true (by omega)

/-- Theorem 8: Oversized or zero-length aggregates fail `tier2SizeOk` and fall back to `tier4HeapRc`. -/
theorem tier4_when_unsized_or_oversize (s : AllocSite) (h : tier2SizeOk s.aggKind = false) :
    classifySite s = .tier4HeapRc := by
  have h1 : tier1SizeOk s.aggKind = false := by
    cases h1' : tier1SizeOk s.aggKind with
    | false => rfl
    | true =>
      have h2 := tier1SizeOk_implies_tier2SizeOk s.aggKind h1'
      rw [h] at h2
      cases h2
  simp [classifySite, canPromoteSroa, canPromoteStackLocal, canPromoteCallerSret, h, h1]

/-- Theorem 9: Dynamic indexing blocks Tier-1 SROA (never classifies as `tier1SroaScalar`). -/
theorem dynamic_index_blocks_tier1_sroa (s : AllocSite) (hd : s.staticConstIdx = false) :
    classifySite s ≠ .tier1SroaScalar := by
  unfold classifySite canPromoteSroa
  simp only [hd, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split
  · intro h; cases h
  · split <;> (intro h; cases h)

/-- Theorem 10: Tier-1 SROA classification entails noEscape, non-loop-carried, static indexing, and Tier-1 size. -/
theorem tier1_sroa_inversion (s : AllocSite) (h : classifySite s = .tier1SroaScalar) :
    noEscape s.escapes = true ∧ s.loopCarried = false ∧
    s.staticConstIdx = true ∧ tier1SizeOk s.aggKind = true := by
  unfold classifySite at h
  cases hs : canPromoteSroa s with
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · split at h <;> cases h
  | true =>
    simp only [canPromoteSroa, Bool.and_eq_true, Bool.not_eq_true'] at hs
    exact ⟨hs.1.1.1, hs.1.1.2, hs.1.2, hs.2⟩

/-- Theorem 11: Tier-2 stack-local classification entails noEscape, non-loop-carried, and Tier-2 size. -/
theorem tier2_stack_local_inversion (s : AllocSite) (h : classifySite s = .tier2StackLocal) :
    noEscape s.escapes = true ∧ s.loopCarried = false ∧ tier2SizeOk s.aggKind = true := by
  unfold classifySite at h
  cases hs : canPromoteSroa s with
  | true =>
    simp only [hs, ↓reduceIte] at h
    cases h
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    cases h2 : canPromoteStackLocal s with
    | false =>
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> cases h
    | true =>
      simp only [canPromoteStackLocal, Bool.and_eq_true, Bool.not_eq_true'] at h2
      exact ⟨h2.1.1, h2.1.2, h2.2⟩

/-- Theorem 12: Tier-2 caller-sret classification entails E1-only escape, non-loop-carried,
    `sretEligible`, and Tier-2 size. -/
theorem tier2_caller_sret_inversion (s : AllocSite) (h : classifySite s = .tier2CallerSret) :
    sretEscapeOnly s.escapes = true ∧ s.loopCarried = false ∧
    s.sretEligible = true ∧ tier2SizeOk s.aggKind = true := by
  unfold classifySite at h
  cases hs : canPromoteSroa s with
  | true => simp only [hs, ↓reduceIte] at h; cases h
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    cases h2 : canPromoteStackLocal s with
    | true => simp only [h2, ↓reduceIte] at h; cases h
    | false =>
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      cases h3 : canPromoteCallerSret s with
      | false => simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
        simp only [canPromoteCallerSret, Bool.and_eq_true, Bool.not_eq_true'] at h3
        exact ⟨h3.1.1.1, h3.1.1.2, h3.1.2, h3.2⟩

/-- Theorem 13: Exact Tier-1 SROA characterization. -/
theorem classifySite_tier1_exact (s : AllocSite) (h : canPromoteSroa s = true) :
    classifySite s = .tier1SroaScalar := by
  simp [classifySite, h]

/-- Theorem 14: Exact Tier-2 stack-local characterization. -/
theorem classifySite_tier2_stack_exact (s : AllocSite)
    (h1 : canPromoteSroa s = false) (h2 : canPromoteStackLocal s = true) :
    classifySite s = .tier2StackLocal := by
  simp [classifySite, h1, h2]

/-- Theorem 15: Exact Tier-2 caller-sret characterization (E1-only automatically disables SROA/stack-local). -/
theorem classifySite_tier2_sret_exact (s : AllocSite) (h : canPromoteCallerSret s = true) :
    classifySite s = .tier2CallerSret := by
  have he1 : s.escapes.e1Return = true := by
    simp only [canPromoteCallerSret, sretEscapeOnly, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.1
  have hno : noEscape s.escapes = false := by
    simp [noEscape, he1]
  simp [classifySite, canPromoteSroa, canPromoteStackLocal, hno, h]

/-- Theorem 16: Every promoted tier incurs zero Perceus header bytes and zero heap cost bytes. -/
theorem promoted_tier_zero_header_and_heap_cost (t : MemTier) (k : AggKind)
    (hp : isPromotedTier t = true) :
    headerBytes t = 0 ∧ heapCostBytes t k = 0 := by
  cases t <;> simp [isPromotedTier, headerBytes, heapCostBytes] at hp ⊢

/-- Theorem 17: Every Tier-2-sized aggregate fits strictly within the 512-byte stack-slot budget. -/
theorem tier2_payload_within_stack_budget (k : AggKind) (hok : tier2SizeOk k = true) :
    aggPayloadBytes k ≤ maxTier2StackBytes := by
  cases k with
  | fixedArr len =>
    simp only [tier2SizeOk, minTier2ArrLen, maxTier2ArrLen] at hok
    have h' := of_decide_eq_true hok
    simp only [aggPayloadBytes, aggSize, wordBytes, maxTier2StackBytes]
    omega
  | fixedStruct fields =>
    simp only [tier2SizeOk, minTier2StructFields, maxTier2StructFields] at hok
    have h' := of_decide_eq_true hok
    simp only [aggPayloadBytes, aggSize, wordBytes, maxTier2StackBytes]
    omega

/-! ## Section 5: Zero Heap Allocation, Zero RC Traffic & Cost Monotonicity (Theorems 18–23) -/

/-- Theorem 18: Single-step execution of any promoted instruction preserves `heapAllocs`,
    `rcOps`, and `headerBytesAlloc`. -/
theorem stepOpt_promoted_zero_cost (st : OptState) (ins : Instr)
    (hp : isPromotedInstr ins = true) :
    (stepOpt st ins).heapAllocs = st.heapAllocs ∧
    (stepOpt st ins).rcOps = st.rcOps ∧
    (stepOpt st ins).headerBytesAlloc = st.headerBytesAlloc := by
  unfold stepOpt
  split
  · exact ⟨rfl, rfl, rfl⟩
  · cases ins with
    | loadImm _ _ => simp
    | add _ _ _ => simp
    | alloc _ site _ =>
      simp only [isPromotedInstr] at hp
      cases hcl : classifySite site <;> simp [hcl, isPromotedTier] at hp ⊢
    | get _ obj idx =>
      cases hlook : st.lookupPayload obj with
      | none => simp [hlook]
      | some p => cases hrd : readElem p.2 idx <;> simp [hlook, hrd]
    | set obj idx valReg =>
      cases hs1 : st.sroa obj with
      | some s => cases hw : writeElem s.payload idx (st.regs valReg) <;> simp [hs1, hw]
      | none =>
        cases hs2 : st.stack obj with
        | some s => cases hw : writeElem s.payload idx (st.regs valReg) <;> simp [hs1, hs2, hw]
        | none =>
          cases hs3 : st.sretBuf obj with
          | some s => cases hw : writeElem s.payload idx (st.regs valReg) <;> simp [hs1, hs2, hs3, hw]
          | none =>
            cases hs4 : st.heap obj with
            | some o => cases hw : writeElem o.payload idx (st.regs valReg) <;> simp [hs1, hs2, hs3, hs4, hw]
            | none => simp [hs1, hs2, hs3, hs4]
    | dup _ => simp [isPromotedInstr] at hp
    | drop _ => simp [isPromotedInstr] at hp
    | sretWrite obj =>
      cases hs3 : st.sretBuf obj with
      | some _ => simp [hs3]
      | none => cases hs4 : st.heap obj <;> simp [hs3, hs4]
    | retScalar _ => simp

/-- Theorem 19: Multi-step execution of any `allPromotedProg` preserves `heapAllocs`,
    `rcOps`, and `headerBytesAlloc`. -/
theorem execOpt_allPromoted_preserves_costs (st : OptState) (p : Prog)
    (hp : allPromotedProg p = true) :
    (execOpt st p).heapAllocs = st.heapAllocs ∧
    (execOpt st p).rcOps = st.rcOps ∧
    (execOpt st p).headerBytesAlloc = st.headerBytesAlloc := by
  induction p generalizing st with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons ins ps ih =>
    simp only [allPromotedProg, Bool.and_eq_true] at hp
    rcases hp with ⟨hins, hps⟩
    have hstep := stepOpt_promoted_zero_cost st ins hins
    have hrest := ih (stepOpt st ins) hps
    exact ⟨hrest.1.trans hstep.1, hrest.2.1.trans hstep.2.1, hrest.2.2.trans hstep.2.2⟩

/-- Theorem 20: Zero Heap Allocation, Zero RC Traffic & Zero Header Bytes for any
    all-promoted program including frame exit. -/
theorem execOptProg_zero_heap_zero_rc (p : Prog) (hp : allPromotedProg p = true) :
    (execOptProg p).heapAllocs = 0 ∧
    (execOptProg p).rcOps = 0 ∧
    (execOptProg p).headerBytesAlloc = 0 := by
  unfold execOptProg exitOptFrame
  exact execOpt_allPromoted_preserves_costs initOptState p hp

/-- Theorem 21: Single-step reference Perceus heap execution monotonically increases
    `heapAllocs`, `rcOps`, and `headerBytesAlloc`. -/
theorem stepHeap_monotone_costs (st : HeapState) (ins : Instr) :
    st.heapAllocs ≤ (stepHeap st ins).heapAllocs ∧
    st.rcOps ≤ (stepHeap st ins).rcOps ∧
    st.headerBytesAlloc ≤ (stepHeap st ins).headerBytesAlloc := by
  unfold stepHeap
  split
  · exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  · cases ins with
    | loadImm _ _ => simp
    | add _ _ _ => simp
    | alloc _ _ _ => simp
    | get _ obj idx =>
      cases hh : st.heap obj with
      | none => simp [hh]
      | some o => cases hr : readElem o.payload idx <;> simp [hh, hr]
    | set obj idx valReg =>
      cases hh : st.heap obj with
      | none => simp [hh]
      | some o => cases hw : writeElem o.payload idx (st.regs valReg) <;> simp [hh, hw]
    | dup obj =>
      cases hh : st.heap obj <;> simp [hh]
    | drop obj =>
      cases hh : st.heap obj with
      | none => simp [hh]
      | some o =>
        simp only [hh]
        split <;> simp
    | sretWrite obj =>
      cases hh : st.heap obj <;> simp [hh]
    | retScalar _ => simp

/-- Theorem 22: Multi-step reference heap execution is monotone in `heapAllocs`,
    `rcOps`, and `headerBytesAlloc`. -/
theorem execHeap_monotone_costs (st : HeapState) (p : Prog) :
    st.heapAllocs ≤ (execHeap st p).heapAllocs ∧
    st.rcOps ≤ (execHeap st p).rcOps ∧
    st.headerBytesAlloc ≤ (execHeap st p).headerBytesAlloc := by
  induction p generalizing st with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | cons ins ps ih =>
    have h1 := stepHeap_monotone_costs st ins
    have h2 := ih (stepHeap st ins)
    exact ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2.1 h2.2.1, Nat.le_trans h1.2.2 h2.2.2⟩

/-- Theorem 23: Every non-faulting `alloc` instruction strictly increases heap allocation,
    RC traffic, and header bytes in the reference Perceus machine. -/
theorem execHeap_strict_alloc_cost (st : HeapState) (dst : Handle) (site : AllocSite)
    (initVal : Int) (ps : Prog) (hnf : st.fault = .none) :
    st.heapAllocs + 1 ≤ (execHeap st (.alloc dst site initVal :: ps)).heapAllocs ∧
    st.rcOps + 1 ≤ (execHeap st (.alloc dst site initVal :: ps)).rcOps ∧
    st.headerBytesAlloc + perceusRcHeaderBytes ≤
      (execHeap st (.alloc dst site initVal :: ps)).headerBytesAlloc := by
  let st' : HeapState :=
    { st with
      heap := mapSet st.heap dst (some { rc := 1, kind := site.aggKind, payload := List.replicate (aggSize site.aggKind) initVal })
      heapAllocs := st.heapAllocs + 1
      rcOps := st.rcOps + 1
      headerBytesAlloc := st.headerBytesAlloc + perceusRcHeaderBytes }
  have hstep : stepHeap st (.alloc dst site initVal) = st' := by
    unfold stepHeap
    simp [hnf, st']
  rw [execHeap, hstep]
  exact execHeap_monotone_costs st' ps

/-! ## Section 6: Lockstep Bisimulation, Exact Value Equivalence & Master Soundness (Theorems 24–31) -/

/-- Theorem 24: Exact list-length preservation for `listSet`. -/
theorem listSet_length (xs : List Int) (i : Nat) (v : Int) :
    (listSet xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' => simp [listSet, ih]

/-- Lockstep bisimulation relation between reference `HeapState` and optimized `OptState`
    relative to the static tier environment `env`. -/
structure StateRel (env : StaticEnv) (sh : HeapState) (so : OptState) : Prop where
  fault_eq      : sh.fault = so.fault
  regs_eq       : sh.regs = so.regs
  retVal_eq     : sh.retVal = so.retVal
  sretResult_eq : sh.sretResult = so.sretResult
  handles_ok    : sh.fault = .none → ∀ h : Handle,
    match env h with
    | none =>
      sh.heap h = none ∧ so.sroa h = none ∧ so.stack h = none ∧
      so.sretBuf h = none ∧ so.heap h = none
    | some (.tier1SroaScalar, k) =>
      ∃ o s, sh.heap h = some o ∧ so.sroa h = some s ∧
        so.stack h = none ∧ so.sretBuf h = none ∧ so.heap h = none ∧
        o.kind = k ∧ s.kind = k ∧ o.payload = s.payload
    | some (.tier2StackLocal, k) =>
      ∃ o s, sh.heap h = some o ∧ so.sroa h = none ∧
        so.stack h = some s ∧ so.sretBuf h = none ∧ so.heap h = none ∧
        o.kind = k ∧ s.kind = k ∧ o.payload = s.payload
    | some (.tier2CallerSret, k) =>
      ∃ o s, sh.heap h = some o ∧ so.sroa h = none ∧
        so.stack h = none ∧ so.sretBuf h = some s ∧ so.heap h = none ∧
        o.kind = k ∧ s.kind = k ∧ o.payload = s.payload
    | some (.tier4HeapRc, k) =>
      so.sroa h = none ∧ so.stack h = none ∧ so.sretBuf h = none ∧
      so.heap h = sh.heap h ∧
      (∀ o, sh.heap h = some o → o.kind = k)

/-- Theorem 25: Initial states satisfy `StateRel emptyEnv`. -/
theorem stateRel_init : StateRel emptyEnv initHeapState initOptState where
  fault_eq := rfl
  regs_eq := rfl
  retVal_eq := rfl
  sretResult_eq := rfl
  handles_ok := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 26: Under `StateRel` (when not faulted), `so.lookupPayload h` agrees with
    `sh.heap h` on both existence and exact payload. -/
theorem stateRel_lookupPayload {env : StaticEnv} {sh : HeapState} {so : OptState}
    (hrel : StateRel env sh so) (hnf : sh.fault = .none) (h : Handle) :
    (sh.heap h = none → so.lookupPayload h = none) ∧
    (∀ o, sh.heap h = some o → so.lookupPayload h = some (o.kind, o.payload)) := by
  have hh := hrel.handles_ok hnf h
  cases henv : env h with
  | none =>
    rw [henv] at hh
    rcases hh with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun _ => ?_, fun o ho => ?_⟩
    · simp [OptState.lookupPayload, h2, h3, h4, h5]
    · rw [h1] at ho; cases ho
  | some p =>
    rcases p with ⟨tier, k⟩
    rw [henv] at hh
    cases tier with
    | tier1SroaScalar =>
      rcases hh with ⟨o, s, h1, h2, _, _, _, hok, hsk, hpay⟩
      refine ⟨fun hnone => ?_, fun o' ho' => ?_⟩
      · rw [h1] at hnone; cases hnone
      · rw [h1] at ho'; cases ho'
        simp [OptState.lookupPayload, h2, hok, hsk, hpay]
    | tier2StackLocal =>
      rcases hh with ⟨o, s, h1, h2, h3, _, _, hok, hsk, hpay⟩
      refine ⟨fun hnone => ?_, fun o' ho' => ?_⟩
      · rw [h1] at hnone; cases hnone
      · rw [h1] at ho'; cases ho'
        simp [OptState.lookupPayload, h2, h3, hok, hsk, hpay]
    | tier2CallerSret =>
      rcases hh with ⟨o, s, h1, h2, h3, h4, _, hok, hsk, hpay⟩
      refine ⟨fun hnone => ?_, fun o' ho' => ?_⟩
      · rw [h1] at hnone; cases hnone
      · rw [h1] at ho'; cases ho'
        simp [OptState.lookupPayload, h2, h3, h4, hok, hsk, hpay]
    | tier4HeapRc =>
      rcases hh with ⟨h2, h3, h4, h5, _⟩
      refine ⟨fun hnone => ?_, fun o' ho' => ?_⟩
      · simp [OptState.lookupPayload, h2, h3, h4, h5, hnone]
      · simp [OptState.lookupPayload, h2, h3, h4, h5, ho']

/-- Helper: handle relation at a single handle `h` depends only on the maps at `h`. -/
private theorem handles_ok_congr {env : StaticEnv} {sh sh' : HeapState} {so so' : OptState}
    (hrel : StateRel env sh so) (hnf : sh.fault = .none) (h : Handle)
    (hheap : sh'.heap h = sh.heap h)
    (hsroa : so'.sroa h = so.sroa h)
    (hstack : so'.stack h = so.stack h)
    (hsret : so'.sretBuf h = so.sretBuf h)
    (hoheap : so'.heap h = so.heap h) :
    match env h with
    | none =>
      sh'.heap h = none ∧ so'.sroa h = none ∧ so'.stack h = none ∧
      so'.sretBuf h = none ∧ so'.heap h = none
    | some (.tier1SroaScalar, k) =>
      ∃ o s, sh'.heap h = some o ∧ so'.sroa h = some s ∧
        so'.stack h = none ∧ so'.sretBuf h = none ∧ so'.heap h = none ∧
        o.kind = k ∧ s.kind = k ∧ o.payload = s.payload
    | some (.tier2StackLocal, k) =>
      ∃ o s, sh'.heap h = some o ∧ so'.sroa h = none ∧
        so'.stack h = some s ∧ so'.sretBuf h = none ∧ so'.heap h = none ∧
        o.kind = k ∧ s.kind = k ∧ o.payload = s.payload
    | some (.tier2CallerSret, k) =>
      ∃ o s, sh'.heap h = some o ∧ so'.sroa h = none ∧
        so'.stack h = none ∧ so'.sretBuf h = some s ∧ so'.heap h = none ∧
        o.kind = k ∧ s.kind = k ∧ o.payload = s.payload
    | some (.tier4HeapRc, k) =>
      so'.sroa h = none ∧ so'.stack h = none ∧ so'.sretBuf h = none ∧
      so'.heap h = sh'.heap h ∧
      (∀ o, sh'.heap h = some o → o.kind = k) := by
  have hprev := hrel.handles_ok hnf h
  rw [hheap, hsroa, hstack, hsret, hoheap]
  exact hprev

/-- Theorem 27 (Single-Step Lockstep Bisimulation): Every statically verified instruction
    preserves `StateRel` between `stepHeap` and `stepOpt`. -/
theorem step_bisim {env env' : StaticEnv} {sh : HeapState} {so : OptState} {ins : Instr}
    (hrel : StateRel env sh so) (hchk : checkInstr env ins = some env') :
    StateRel env' (stepHeap sh ins) (stepOpt so ins) := by
  by_cases hfault : sh.fault ≠ .none
  · have hfaulto : so.fault ≠ .none := by rw [← hrel.fault_eq]; exact hfault
    simp [stepHeap, stepOpt, hfault, hfaulto]
    exact
      { fault_eq := hrel.fault_eq
        regs_eq := hrel.regs_eq
        retVal_eq := hrel.retVal_eq
        sretResult_eq := hrel.sretResult_eq
        handles_ok := fun hnf => absurd hnf hfault }
  · have hnf : sh.fault = .none := Classical.not_not.mp hfault
    have hnfo : so.fault = .none := by rw [← hrel.fault_eq]; exact hnf
    simp only [stepHeap, stepOpt, hnf, hnfo, ne_eq, not_true_eq_false, ↓reduceIte]
    cases ins with
    | loadImm dst v =>
      simp only [checkInstr, Option.some.injEq] at hchk
      subst hchk
      exact
        { fault_eq := rfl
          regs_eq := by rw [hrel.regs_eq]
          retVal_eq := hrel.retVal_eq
          sretResult_eq := hrel.sretResult_eq
          handles_ok := fun _ => hrel.handles_ok hnf }
    | add dst a b =>
      simp only [checkInstr, Option.some.injEq] at hchk
      subst hchk
      exact
        { fault_eq := rfl
          regs_eq := by rw [hrel.regs_eq]
          retVal_eq := hrel.retVal_eq
          sretResult_eq := hrel.sretResult_eq
          handles_ok := fun _ => hrel.handles_ok hnf }
    | alloc dst site initVal =>
      simp only [checkInstr, Option.some.injEq] at hchk
      subst hchk
      dsimp only
      cases hcl : classifySite site <;>
      · refine
          { fault_eq := rfl
            regs_eq := hrel.regs_eq
            retVal_eq := hrel.retVal_eq
            sretResult_eq := hrel.sretResult_eq
            handles_ok := fun _ h => ?_ }
        by_cases heq : h = dst
        · subst heq
          simp [mapSet]
        · simp only [mapSet, heq, ↓reduceIte]
          exact handles_ok_congr hrel hnf h
            (by first | rfl | simp [mapSet, heq]) (by first | rfl | simp [mapSet, heq])
            (by first | rfl | simp [mapSet, heq]) (by first | rfl | simp [mapSet, heq])
            (by first | rfl | simp [mapSet, heq])
    | get dst obj idx =>
      simp only [checkInstr] at hchk
      cases henv : env obj with
      | none => rw [henv] at hchk; cases hchk
      | some tk =>
        rw [henv] at hchk
        simp only [Option.some.injEq] at hchk
        subst hchk
        dsimp only
        have hlook := stateRel_lookupPayload hrel hnf obj
        cases hheap : sh.heap obj with
        | none =>
          have hlo : so.lookupPayload obj = none := hlook.1 hheap
          simp only [hlo]
          exact
            { fault_eq := rfl
              regs_eq := hrel.regs_eq
              retVal_eq := hrel.retVal_eq
              sretResult_eq := hrel.sretResult_eq
              handles_ok := fun hbad => by cases hbad }
        | some o =>
          have hlo : so.lookupPayload obj = some (o.kind, o.payload) := hlook.2 o hheap
          simp only [hlo]
          cases hrd : readElem o.payload idx with
          | none =>
            exact
              { fault_eq := rfl
                regs_eq := hrel.regs_eq
                retVal_eq := hrel.retVal_eq
                sretResult_eq := hrel.sretResult_eq
                handles_ok := fun hbad => by cases hbad }
          | some v =>
            exact
              { fault_eq := rfl
                regs_eq := by rw [hrel.regs_eq]
                retVal_eq := hrel.retVal_eq
                sretResult_eq := hrel.sretResult_eq
                handles_ok := fun _ => hrel.handles_ok hnf }
    | set obj idx valReg =>
      simp only [checkInstr] at hchk
      cases henv : env obj with
      | none => rw [henv] at hchk; cases hchk
      | some tk =>
        rw [henv] at hchk
        simp only [Option.some.injEq] at hchk
        subst hchk
        dsimp only
        rcases tk with ⟨tier, k⟩
        have hobj := hrel.handles_ok hnf obj
        rw [henv] at hobj
        have hreg : sh.regs valReg = so.regs valReg := congrFun hrel.regs_eq valReg
        cases tier with
        | tier1SroaScalar =>
          rcases hobj with ⟨o, s, h1, h2, h3, h4, h5, hok, hsk, hpay⟩
          simp only [h1, h2, hpay, ← hreg]
          cases hwr : writeElem s.payload idx (sh.regs valReg) with
          | none =>
            exact
              { fault_eq := rfl
                regs_eq := hrel.regs_eq
                retVal_eq := hrel.retVal_eq
                sretResult_eq := hrel.sretResult_eq
                handles_ok := fun hbad => by cases hbad }
          | some payload' =>
            refine
              { fault_eq := rfl
                regs_eq := hrel.regs_eq
                retVal_eq := hrel.retVal_eq
                sretResult_eq := hrel.sretResult_eq
                handles_ok := fun _ h => ?_ }
            by_cases heq : h = obj
            · subst heq
              rw [henv]
              exact ⟨{ o with payload := payload' }, { s with payload := payload' },
                     by simp [mapSet], by simp [mapSet], h3, h4, h5, hok, hsk, rfl⟩
            · exact handles_ok_congr hrel hnf h
                (by simp [mapSet, heq]) (by simp [mapSet, heq]) rfl rfl rfl
        | tier2StackLocal =>
          rcases hobj with ⟨o, s, h1, h2, h3, h4, h5, hok, hsk, hpay⟩
          simp only [h1, h2, h3, hpay, ← hreg]
          cases hwr : writeElem s.payload idx (sh.regs valReg) with
          | none =>
            exact
              { fault_eq := rfl
                regs_eq := hrel.regs_eq
                retVal_eq := hrel.retVal_eq
                sretResult_eq := hrel.sretResult_eq
                handles_ok := fun hbad => by cases hbad }
          | some payload' =>
            refine
              { fault_eq := rfl
                regs_eq := hrel.regs_eq
                retVal_eq := hrel.retVal_eq
                sretResult_eq := hrel.sretResult_eq
                handles_ok := fun _ h => ?_ }
            by_cases heq : h = obj
            · subst heq
              rw [henv]
              exact ⟨{ o with payload := payload' }, { s with payload := payload' },
                     by simp [mapSet], h2, by simp [mapSet], h4, h5, hok, hsk, rfl⟩
            · exact handles_ok_congr hrel hnf h
                (by simp [mapSet, heq]) rfl (by simp [mapSet, heq]) rfl rfl
        | tier2CallerSret =>
          rcases hobj with ⟨o, s, h1, h2, h3, h4, h5, hok, hsk, hpay⟩
          simp only [h1, h2, h3, h4, hpay, ← hreg]
          cases hwr : writeElem s.payload idx (sh.regs valReg) with
          | none =>
            exact
              { fault_eq := rfl
                regs_eq := hrel.regs_eq
                retVal_eq := hrel.retVal_eq
                sretResult_eq := hrel.sretResult_eq
                handles_ok := fun hbad => by cases hbad }
          | some payload' =>
            refine
              { fault_eq := rfl
                regs_eq := hrel.regs_eq
                retVal_eq := hrel.retVal_eq
                sretResult_eq := hrel.sretResult_eq
                handles_ok := fun _ h => ?_ }
            by_cases heq : h = obj
            · subst heq
              rw [henv]
              exact ⟨{ o with payload := payload' }, { s with payload := payload' },
                     by simp [mapSet], h2, h3, by simp [mapSet], h5, hok, hsk, rfl⟩
            · exact handles_ok_congr hrel hnf h
                (by simp [mapSet, heq]) rfl rfl (by simp [mapSet, heq]) rfl
        | tier4HeapRc =>
          rcases hobj with ⟨h2, h3, h4, h5, hkind⟩
          simp only [h2, h3, h4, h5, ← hreg]
          cases h1 : sh.heap obj with
          | none =>
            dsimp only
            exact
              { fault_eq := rfl
                regs_eq := hrel.regs_eq
                retVal_eq := hrel.retVal_eq
                sretResult_eq := hrel.sretResult_eq
                handles_ok := fun hbad => by cases hbad }
          | some o =>
            dsimp only
            cases hwr : writeElem o.payload idx (sh.regs valReg) with
            | none =>
              dsimp only
              exact
                { fault_eq := rfl
                  regs_eq := hrel.regs_eq
                  retVal_eq := hrel.retVal_eq
                  sretResult_eq := hrel.sretResult_eq
                  handles_ok := fun hbad => by cases hbad }
            | some payload' =>
              dsimp only
              refine
                { fault_eq := rfl
                  regs_eq := hrel.regs_eq
                  retVal_eq := hrel.retVal_eq
                  sretResult_eq := hrel.sretResult_eq
                  handles_ok := fun _ h => ?_ }
              by_cases heq : h = obj
              · subst heq
                rw [henv]
                refine ⟨h2, h3, h4, by simp [mapSet], fun o' ho' => ?_⟩
                simp only [mapSet, ↓reduceIte, Option.some.injEq] at ho'
                subst ho'
                exact hkind o h1
              · exact handles_ok_congr hrel hnf h
                  (by simp [mapSet, heq]) rfl rfl rfl (by simp [mapSet, heq])
    | dup obj =>
      simp only [checkInstr] at hchk
      cases henv : env obj with
      | none => rw [henv] at hchk; cases hchk
      | some tk =>
        rcases tk with ⟨tier, k⟩
        cases tier with
        | tier1SroaScalar => rw [henv] at hchk; cases hchk
        | tier2StackLocal => rw [henv] at hchk; cases hchk
        | tier2CallerSret => rw [henv] at hchk; cases hchk
        | tier4HeapRc =>
          rw [henv] at hchk
          simp only [Option.some.injEq] at hchk
          subst hchk
          dsimp only
          have hobj := hrel.handles_ok hnf obj
          rw [henv] at hobj
          rcases hobj with ⟨h2, h3, h4, h5, hkind⟩
          cases h1 : sh.heap obj with
          | none =>
            have hlo : so.lookupPayload obj = none := by
              simp [OptState.lookupPayload, h2, h3, h4, h5, h1]
            simp only [h1, h5, hlo]
            exact
              { fault_eq := rfl
                regs_eq := hrel.regs_eq
                retVal_eq := hrel.retVal_eq
                sretResult_eq := hrel.sretResult_eq
                handles_ok := fun hbad => by cases hbad }
          | some o =>
            simp only [h1, h5]
            refine
              { fault_eq := rfl
                regs_eq := hrel.regs_eq
                retVal_eq := hrel.retVal_eq
                sretResult_eq := hrel.sretResult_eq
                handles_ok := fun _ h => ?_ }
            by_cases heq : h = obj
            · subst heq
              rw [henv]
              refine ⟨h2, h3, h4, by simp [mapSet], fun o' ho' => ?_⟩
              simp only [mapSet, ↓reduceIte, Option.some.injEq] at ho'
              subst ho'
              exact hkind o h1
            · exact handles_ok_congr hrel hnf h
                (by simp [mapSet, heq]) rfl rfl rfl (by simp [mapSet, heq])
    | drop obj =>
      simp only [checkInstr] at hchk
      cases henv : env obj with
      | none => rw [henv] at hchk; cases hchk
      | some tk =>
        rcases tk with ⟨tier, k⟩
        cases tier with
        | tier1SroaScalar => rw [henv] at hchk; cases hchk
        | tier2StackLocal => rw [henv] at hchk; cases hchk
        | tier2CallerSret => rw [henv] at hchk; cases hchk
        | tier4HeapRc =>
          rw [henv] at hchk
          simp only [Option.some.injEq] at hchk
          subst hchk
          dsimp only
          have hobj := hrel.handles_ok hnf obj
          rw [henv] at hobj
          rcases hobj with ⟨h2, h3, h4, h5, hkind⟩
          cases h1 : sh.heap obj with
          | none =>
            have hlo : so.lookupPayload obj = none := by
              simp [OptState.lookupPayload, h2, h3, h4, h5, h1]
            simp only [h1, h5, hlo]
            exact
              { fault_eq := rfl
                regs_eq := hrel.regs_eq
                retVal_eq := hrel.retVal_eq
                sretResult_eq := hrel.sretResult_eq
                handles_ok := fun hbad => by cases hbad }
          | some o =>
            simp only [h1, h5]
            by_cases hrc : o.rc ≤ 1
            · simp only [hrc, ↓reduceIte]
              refine
                { fault_eq := rfl
                  regs_eq := hrel.regs_eq
                  retVal_eq := hrel.retVal_eq
                  sretResult_eq := hrel.sretResult_eq
                  handles_ok := fun _ h => ?_ }
              by_cases heq : h = obj
              · subst heq
                rw [henv]
                refine ⟨h2, h3, h4, by simp [mapSet], fun o' ho' => ?_⟩
                simp [mapSet] at ho'
              · exact handles_ok_congr hrel hnf h
                  (by simp [mapSet, heq]) rfl rfl rfl (by simp [mapSet, heq])
            · simp only [hrc, ↓reduceIte]
              refine
                { fault_eq := rfl
                  regs_eq := hrel.regs_eq
                  retVal_eq := hrel.retVal_eq
                  sretResult_eq := hrel.sretResult_eq
                  handles_ok := fun _ h => ?_ }
              by_cases heq : h = obj
              · subst heq
                rw [henv]
                refine ⟨h2, h3, h4, by simp [mapSet], fun o' ho' => ?_⟩
                simp only [mapSet, ↓reduceIte, Option.some.injEq] at ho'
                subst ho'
                exact hkind o h1
              · exact handles_ok_congr hrel hnf h
                  (by simp [mapSet, heq]) rfl rfl rfl (by simp [mapSet, heq])
    | sretWrite obj =>
      simp only [checkInstr] at hchk
      cases henv : env obj with
      | none => rw [henv] at hchk; cases hchk
      | some tk =>
        rcases tk with ⟨tier, k⟩
        cases tier with
        | tier1SroaScalar => rw [henv] at hchk; cases hchk
        | tier2StackLocal => rw [henv] at hchk; cases hchk
        | tier2CallerSret =>
          rw [henv] at hchk
          simp only [Option.some.injEq] at hchk
          subst hchk
          dsimp only
          have hobj := hrel.handles_ok hnf obj
          rw [henv] at hobj
          rcases hobj with ⟨o, s, h1, _, _, h4, _, _, _, hpay⟩
          simp only [h1, h4, hpay]
          exact
            { fault_eq := rfl
              regs_eq := hrel.regs_eq
              retVal_eq := hrel.retVal_eq
              sretResult_eq := rfl
              handles_ok := fun _ => hrel.handles_ok hnf }
        | tier4HeapRc =>
          rw [henv] at hchk
          simp only [Option.some.injEq] at hchk
          subst hchk
          dsimp only
          have hobj := hrel.handles_ok hnf obj
          rw [henv] at hobj
          rcases hobj with ⟨_, _, h4, h5, _⟩
          cases h1 : sh.heap obj with
          | none =>
            simp only [h1, h4, h5]
            exact
              { fault_eq := rfl
                regs_eq := hrel.regs_eq
                retVal_eq := hrel.retVal_eq
                sretResult_eq := hrel.sretResult_eq
                handles_ok := fun hbad => by cases hbad }
          | some o =>
            simp only [h1, h4, h5]
            exact
              { fault_eq := rfl
                regs_eq := hrel.regs_eq
                retVal_eq := hrel.retVal_eq
                sretResult_eq := rfl
                handles_ok := fun _ => hrel.handles_ok hnf }
    | retScalar src =>
      simp only [checkInstr, Option.some.injEq] at hchk
      subst hchk
      dsimp only
      exact
        { fault_eq := rfl
          regs_eq := hrel.regs_eq
          retVal_eq := by rw [hrel.regs_eq]
          sretResult_eq := hrel.sretResult_eq
          handles_ok := fun _ => hrel.handles_ok hnf }

/-- Theorem 28 (Multi-Step Lockstep Bisimulation): Any statically verified program
    preserves `StateRel` across full execution. -/
theorem exec_bisim {env env' : StaticEnv} {sh : HeapState} {so : OptState} {p : Prog}
    (hrel : StateRel env sh so) (hchk : checkProg env p = some env') :
    StateRel env' (execHeap sh p) (execOpt so p) := by
  induction p generalizing env sh so with
  | nil =>
    simp only [checkProg, Option.some.injEq] at hchk
    subst hchk
    exact hrel
  | cons ins ps ih =>
    simp only [checkProg] at hchk
    cases h1 : checkInstr env ins with
    | none => rw [h1] at hchk; cases hchk
    | some env1 =>
      rw [h1] at hchk
      exact ih (step_bisim hrel h1) hchk

/-- Theorem 29 (Exact Value & Fault Equivalence): For every statically verified program,
    optimized Tier-1/Tier-2/sret execution produces the exact same fault, scalar return value,
    and caller `sret` aggregate result as reference Perceus heap execution. -/
theorem exact_value_equivalence (p : Prog) (hver : isVerifiedProg p = true) :
    (execOptProg p).fault = (execHeapProg p).fault ∧
    (execOptProg p).retVal = (execHeapProg p).retVal ∧
    (execOptProg p).sretResult = (execHeapProg p).sretResult := by
  unfold isVerifiedProg at hver
  cases hchk : checkProg emptyEnv p with
  | none => rw [hchk] at hver; cases hver
  | some env' =>
    have hbisim := exec_bisim stateRel_init hchk
    unfold execOptProg execHeapProg exitOptFrame
    exact ⟨hbisim.fault_eq.symm, hbisim.retVal_eq.symm, hbisim.sretResult_eq.symm⟩

/-- Theorem 30 (Frame Exit Reclamation & `sret` Survival): Exiting the callee frame reclaims
    every Tier-1 SROA and Tier-2 stack-local slot while preserving caller-owned `sretBuf`,
    `sretResult`, `retVal`, and `fault` verbatim. -/
theorem frame_exit_reclaims_stack_preserves_sret (st : OptState) (h : Handle) :
    (exitOptFrame st).sroa h = none ∧
    (exitOptFrame st).stack h = none ∧
    (exitOptFrame st).sretBuf h = st.sretBuf h ∧
    (exitOptFrame st).sretResult = st.sretResult ∧
    (exitOptFrame st).retVal = st.retVal ∧
    (exitOptFrame st).fault = st.fault := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 31 (Master Soundness Theorem — Beyond-Perceus Tier-2 Stack-Local + SROA + sret):
    For any statically verified, all-promoted program `p`:
    1. Exact fault equivalence with heap-allocated Perceus execution;
    2. Exact scalar return value equivalence;
    3. Exact caller `sret` aggregate payload equivalence;
    4. Zero heap allocations (`heapAllocs = 0`);
    5. Zero Perceus RC traffic (`rcOps = 0`);
    6. Zero RC header bytes allocated (`headerBytesAlloc = 0`);
    7. Complete reclamation of callee-local SROA and Tier-2 stack slots on frame exit. -/
theorem tier2_stack_local_sroa_sret_soundness_master (p : Prog)
    (hver : isVerifiedProg p = true) (hp : allPromotedProg p = true) :
    (execOptProg p).fault = (execHeapProg p).fault ∧
    (execOptProg p).retVal = (execHeapProg p).retVal ∧
    (execOptProg p).sretResult = (execHeapProg p).sretResult ∧
    (execOptProg p).heapAllocs = 0 ∧
    (execOptProg p).rcOps = 0 ∧
    (execOptProg p).headerBytesAlloc = 0 ∧
    (∀ h : Handle, (execOptProg p).sroa h = none ∧ (execOptProg p).stack h = none) := by
  have heq := exact_value_equivalence p hver
  have hzero := execOptProg_zero_heap_zero_rc p hp
  refine ⟨heq.1, heq.2.1, heq.2.2, hzero.1, hzero.2.1, hzero.2.2, fun h => ?_⟩
  unfold execOptProg exitOptFrame
  exact ⟨rfl, rfl⟩

/-! ## Section 7: Negative-Control Refutation Theorems (Proving Buggy Variants Fail) -/

/-- Shared non-escaping Tier-2 stack-local 8-element array site for negative controls. -/
def ncNoEscapeEdges : EscapeEdges :=
  { e1Return := false, e2HeapStore := false, e3ClosureCapture := false
    e4UnknownCall := false, e5AliasMerge := false, e6AddrTaken := false }

def ncStackLocalSite : AllocSite :=
  { aggKind := .fixedArr 8, escapes := ncNoEscapeEdges
    loopCarried := false, staticConstIdx := false, sretEligible := false }

/-- Negative Control 1: Emitting Perceus `dup` on a header-free Tier-2 stack-local object
    corrupts the missing RC header (`Fault.rcHeaderCorrupt`), breaking equivalence with
    reference heap execution (`Fault.none`). The static verifier rejects this program. -/
theorem neg_ctrl_buggy_rc_on_promoted_corrupts_header :
    let buggyProg : Prog := [.alloc 0 ncStackLocalSite 42, .dup 0]
    isVerifiedProg buggyProg = false ∧
    ¬ ((execOptProg buggyProg).fault = (execHeapProg buggyProg).fault) := by
  decide

/-- Negative Control 2: Attempting to keep a callee-local Tier-2 stack slot alive across
    function return (without `sret` promotion) fails: frame exit reclaims the stack slot
    and `sretWrite` on a Tier-2 stack-local handle faults (`useAfterFree`) and is rejected
    by `isVerifiedProg`. -/
theorem neg_ctrl_buggy_stack_local_returned_dangles :
    let buggyProg : Prog := [.alloc 0 ncStackLocalSite 7, .sretWrite 0]
    isVerifiedProg buggyProg = false ∧
    ¬ ((execOptProg buggyProg).sretResult = (execHeapProg buggyProg).sretResult) ∧
    ¬ ((execOptProg buggyProg).stack 0 = some { kind := .fixedArr 8, payload := List.replicate 8 7 }) := by
  decide

/-- Buggy classifier that forgets to check `E2` (heap-store escape). -/
def buggyClassifyIgnoreE2 (s : AllocSite) : MemTier :=
  let e := s.escapes
  let buggyNoEsc := !e.e1Return && !e.e3ClosureCapture && !e.e4UnknownCall && !e.e5AliasMerge && !e.e6AddrTaken
  if buggyNoEsc && !s.loopCarried && tier2SizeOk s.aggKind then
    .tier2StackLocal
  else
    .tier4HeapRc

/-- Negative Control 3: Ignoring `E2` (store into escaping heap object) unsoundly promotes
    an escaping aggregate to `tier2StackLocal`, whereas `classifySite` safely keeps it on
    `tier4HeapRc`. -/
theorem neg_ctrl_buggy_ignore_e2_heap_store_unsound :
    let escSite : AllocSite :=
      { aggKind := .fixedArr 8
        escapes := { ncNoEscapeEdges with e2HeapStore := true }
        loopCarried := false, staticConstIdx := false, sretEligible := false }
    classifySite escSite = .tier4HeapRc ∧
    ¬ (buggyClassifyIgnoreE2 escSite = .tier4HeapRc) := by
  decide

/-- Buggy classifier that forgets to check `loopCarried`. -/
def buggyClassifyIgnoreLoop (s : AllocSite) : MemTier :=
  if noEscape s.escapes && tier2SizeOk s.aggKind then
    .tier2StackLocal
  else
    .tier4HeapRc

/-- Negative Control 4: Ignoring `loopCarried` unsoundly promotes a loop-carried aggregate
    to a single stack slot, whereas `classifySite` forces `tier4HeapRc`. -/
theorem neg_ctrl_buggy_ignore_loop_carried_unsound :
    let loopSite : AllocSite :=
      { aggKind := .fixedArr 16, escapes := ncNoEscapeEdges
        loopCarried := true, staticConstIdx := false, sretEligible := false }
    classifySite loopSite = .tier4HeapRc ∧
    ¬ (buggyClassifyIgnoreLoop loopSite = .tier4HeapRc) := by
  decide

/-- Buggy classifier that omits the 512-byte stack-slot budget cap. -/
def buggyClassifyNoSizeCap (s : AllocSite) : MemTier :=
  if noEscape s.escapes && !s.loopCarried then
    .tier2StackLocal
  else
    .tier4HeapRc

/-- Negative Control 5: Omitting the 512-byte budget cap promotes a 65-word (520-byte)
    array that overflows `maxTier2StackBytes`, whereas `classifySite` rejects it to `tier4HeapRc`. -/
theorem neg_ctrl_buggy_oversize_stack_overflows_budget :
    let bigSite : AllocSite :=
      { aggKind := .fixedArr 65, escapes := ncNoEscapeEdges
        loopCarried := false, staticConstIdx := false, sretEligible := false }
    classifySite bigSite = .tier4HeapRc ∧
    ¬ (buggyClassifyNoSizeCap bigSite = .tier4HeapRc) ∧
    ¬ (aggPayloadBytes bigSite.aggKind ≤ maxTier2StackBytes) := by
  decide

/-- Buggy `sret` classifier that checks `e1Return` without excluding `e3ClosureCapture`. -/
def buggyClassifySretWithClosure (s : AllocSite) : MemTier :=
  if s.escapes.e1Return && !s.loopCarried && s.sretEligible && tier2SizeOk s.aggKind then
    .tier2CallerSret
  else
    .tier4HeapRc

/-- Negative Control 6: Allowing `sret` promotion when `E3` (closure capture) is also active
    unsoundly places a closure-captured aggregate in a caller stack `sret` slot, whereas
    `classifySite` enforces `tier4HeapRc`. -/
theorem neg_ctrl_buggy_sret_with_e3_closure_escape_unsound :
    let badSretSite : AllocSite :=
      { aggKind := .fixedStruct 4
        escapes := { ncNoEscapeEdges with e1Return := true, e3ClosureCapture := true }
        loopCarried := false, staticConstIdx := true, sretEligible := true }
    classifySite badSretSite = .tier4HeapRc ∧
    ¬ (buggyClassifySretWithClosure badSretSite = .tier4HeapRc) := by
  decide

/-! ## Section 8: Executable `rfl` / `decide` Witnesses -/

/-- Witness 1: Tier-1 SROA 3-field struct (`Point3D`) — zero heap allocs, zero RC ops,
    zero header bytes, exact scalar return equivalence (`some 60`), while reference heap
    incurs 1 heap alloc, 1 RC op, and 16 header bytes. -/
def witSroaSite : AllocSite :=
  { aggKind := .fixedStruct 3, escapes := ncNoEscapeEdges
    loopCarried := false, staticConstIdx := true, sretEligible := false }

def witSroaProg : Prog :=
  [ .alloc 0 witSroaSite 0
  , .loadImm 1 10
  , .loadImm 2 20
  , .loadImm 3 30
  , .set 0 0 1
  , .set 0 1 2
  , .set 0 2 3
  , .get 4 0 0
  , .get 5 0 1
  , .get 6 0 2
  , .add 7 4 5
  , .add 8 7 6
  , .retScalar 8 ]

theorem witness_tier1_sroa_struct :
    classifySite witSroaSite = .tier1SroaScalar ∧
    isVerifiedProg witSroaProg = true ∧
    allPromotedProg witSroaProg = true ∧
    (execOptProg witSroaProg).retVal = some 60 ∧
    (execHeapProg witSroaProg).retVal = some 60 ∧
    (execOptProg witSroaProg).heapAllocs = 0 ∧
    (execOptProg witSroaProg).rcOps = 0 ∧
    (execOptProg witSroaProg).headerBytesAlloc = 0 ∧
    (execHeapProg witSroaProg).heapAllocs = 1 ∧
    (execHeapProg witSroaProg).rcOps = 1 ∧
    (execHeapProg witSroaProg).headerBytesAlloc = 16 := by
  decide

/-- Witness 2: Tier-2 stack-local 8-element fixed array (dynamic-indexed, 64 bytes <= 512B) —
    zero heap allocs, zero RC ops, exact scalar sum match (`some 100`), and stack slot
    reclaimed on frame exit. -/
def witStackArrProg : Prog :=
  [ .alloc 0 ncStackLocalSite 5
  , .loadImm 1 40
  , .loadImm 2 55
  , .set 0 2 1
  , .set 0 7 2
  , .get 3 0 2
  , .get 4 0 7
  , .get 5 0 0
  , .add 6 3 4
  , .add 7 6 5
  , .retScalar 7 ]

theorem witness_tier2_stack_local_array :
    classifySite ncStackLocalSite = .tier2StackLocal ∧
    isVerifiedProg witStackArrProg = true ∧
    allPromotedProg witStackArrProg = true ∧
    (execOptProg witStackArrProg).retVal = some 100 ∧
    (execHeapProg witStackArrProg).retVal = some 100 ∧
    (execOptProg witStackArrProg).heapAllocs = 0 ∧
    (execOptProg witStackArrProg).rcOps = 0 ∧
    (execOptProg witStackArrProg).headerBytesAlloc = 0 ∧
    (execOptProg witStackArrProg).stack 0 = none := by
  decide

/-- Witness 3: Tier-2 caller-allocated `sret` 4-field struct — zero heap allocs, zero RC ops,
    exact `sretResult = some [10, 20, 30, 40]` surviving frame exit. -/
def witSretSite : AllocSite :=
  { aggKind := .fixedStruct 4
    escapes := { ncNoEscapeEdges with e1Return := true }
    loopCarried := false, staticConstIdx := true, sretEligible := true }

def witSretProg : Prog :=
  [ .alloc 0 witSretSite 0
  , .loadImm 1 10
  , .loadImm 2 20
  , .loadImm 3 30
  , .loadImm 4 40
  , .set 0 0 1
  , .set 0 1 2
  , .set 0 2 3
  , .set 0 3 4
  , .sretWrite 0 ]

theorem witness_tier2_caller_sret_struct :
    classifySite witSretSite = .tier2CallerSret ∧
    isVerifiedProg witSretProg = true ∧
    allPromotedProg witSretProg = true ∧
    (execOptProg witSretProg).sretResult = some [10, 20, 30, 40] ∧
    (execHeapProg witSretProg).sretResult = some [10, 20, 30, 40] ∧
    (execOptProg witSretProg).heapAllocs = 0 ∧
    (execOptProg witSretProg).rcOps = 0 ∧
    (execOptProg witSretProg).headerBytesAlloc = 0 := by
  decide

/-- Witness 4: Combined Tier-1 SROA + Tier-2 stack-local + Tier-2 caller-sret pipeline —
    3 allocations, 0 heap allocs, 0 RC ops, 0 header bytes (vs 3 heap allocs, 3 RC ops,
    48 header bytes in reference Perceus), exact equivalence on both scalar return and sret. -/
def witCombinedProg : Prog :=
  [ .alloc 0 witSroaSite 1
  , .alloc 1 ncStackLocalSite 2
  , .alloc 2 witSretSite 0
  , .loadImm 1 11
  , .loadImm 2 22
  , .set 0 0 1
  , .set 1 3 2
  , .get 3 0 0
  , .get 4 1 3
  , .add 5 3 4
  , .set 2 0 3
  , .set 2 1 4
  , .set 2 2 5
  , .sretWrite 2
  , .retScalar 5 ]

theorem witness_mixed_tier1_tier2_sret_pipeline :
    isVerifiedProg witCombinedProg = true ∧
    allPromotedProg witCombinedProg = true ∧
    (execOptProg witCombinedProg).retVal = some 33 ∧
    (execHeapProg witCombinedProg).retVal = some 33 ∧
    (execOptProg witCombinedProg).sretResult = some [11, 22, 33, 0] ∧
    (execHeapProg witCombinedProg).sretResult = some [11, 22, 33, 0] ∧
    (execOptProg witCombinedProg).heapAllocs = 0 ∧
    (execOptProg witCombinedProg).rcOps = 0 ∧
    (execOptProg witCombinedProg).headerBytesAlloc = 0 ∧
    (execHeapProg witCombinedProg).heapAllocs = 3 ∧
    (execHeapProg witCombinedProg).rcOps = 3 ∧
    (execHeapProg witCombinedProg).headerBytesAlloc = 48 := by
  decide

/-- Witness 5: Escaping `E2` site falls back to `tier4HeapRc` and executes `dup`/`drop`
    with exact value and RC equivalence to the reference Perceus heap machine. -/
def witEscapingSite : AllocSite :=
  { aggKind := .fixedArr 4
    escapes := { ncNoEscapeEdges with e2HeapStore := true }
    loopCarried := false, staticConstIdx := true, sretEligible := false }

def witEscapingProg : Prog :=
  [ .alloc 0 witEscapingSite 9
  , .dup 0
  , .loadImm 1 77
  , .set 0 1 1
  , .get 2 0 1
  , .drop 0
  , .drop 0
  , .retScalar 2 ]

theorem witness_tier4_fallback_escaping_rc :
    classifySite witEscapingSite = .tier4HeapRc ∧
    isVerifiedProg witEscapingProg = true ∧
    (execOptProg witEscapingProg).retVal = some 77 ∧
    (execHeapProg witEscapingProg).retVal = some 77 ∧
    (execOptProg witEscapingProg).fault = .none ∧
    (execHeapProg witEscapingProg).fault = .none ∧
    (execOptProg witEscapingProg).heapAllocs = 1 ∧
    (execOptProg witEscapingProg).rcOps = 4 := by
  decide

/-- Witness 6: Out-of-bounds read on a Tier-2 stack-local array yields exact `Fault.outOfBounds`
    equivalence between optimized Tier-2 and reference Perceus heap execution. -/
def witOobProg : Prog :=
  [ .alloc 0 ncStackLocalSite 0
  , .get 1 0 8
  , .retScalar 1 ]

theorem witness_oob_fault_equivalence :
    isVerifiedProg witOobProg = true ∧
    allPromotedProg witOobProg = true ∧
    (execOptProg witOobProg).fault = .outOfBounds ∧
    (execHeapProg witOobProg).fault = .outOfBounds ∧
    (execOptProg witOobProg).retVal = none ∧
    (execHeapProg witOobProg).retVal = none := by
  decide

/-- Witness 7 (`rfl` witness): Direct kernel definitional equality (`rfl`) confirming
    exact return value and zero heap allocation on the Tier-2 stack-local program. -/
theorem witness_combined_rfl :
    ((execOptProg witCombinedProg).retVal,
     (execHeapProg witCombinedProg).retVal,
     (execOptProg witCombinedProg).heapAllocs,
     (execOptProg witCombinedProg).rcOps) =
    (some 33, some 33, 0, 0) :=
  rfl

end ZedVerify.PerceusTier2StackLocalSroaSound
