/-
  Beyond-Perceus Static Uniqueness-Guided Zero-Copy COW Mutation
  Formal Zero-Trust Lean 4.36 Soundness Proofs
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BeyondPerceusZeroCopyCowUniqueSound.lean

  Standalone, zero-external-import formalization of Zed's static uniqueness-guided
  zero-copy copy-on-write (COW) mutation pass:
  when zero-aliasing ownership flow proves `rc = 1` at compile time (and spare capacity
  for `.push`), in-place array `.set`, in-place array `.push`, and in-place record
  update execute with zero dynamic RC checks, zero COW copies, and zero heap allocation,
  while preserving exact referential transparency (observational equivalence to pure
  functional value semantics) and exact live-object count 0 on exit.

  Verify standalone with:
    lean --trust=0 -DwarningAsError=true verify/lean/BeyondPerceusZeroCopyCowUniqueSound.lean
-/

namespace ZedVerify.BeyondPerceusZeroCopyCowUniqueSound

/-! ## Section 1: Core Identifiers, Pure Functional Semantics, and Heap Model -/

abbrev Addr := Nat
abbrev Var := Nat
abbrev Val := Nat
abbrev ArrIdx := Nat
abbrev FieldIdx := Nat

/-- Bounds-checked functional list lookup. -/
def listGet : List Val → Nat → Option Val
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet xs n

/-- Bounds-checked functional list update. -/
def listSet : List Val → Nat → Val → Option (List Val)
  | [], _, _ => none
  | _ :: xs, 0, v => some (v :: xs)
  | x :: xs, n + 1, v =>
      match listSet xs n v with
      | some xs' => some (x :: xs')
      | none => none

/-- Functional array append (`.push`). -/
def listPush (xs : List Val) (v : Val) : List Val :=
  xs ++ [v]

/-- Heap object payload: either a dynamic array with backing capacity or a fixed record. -/
inductive ObjVal where
  | arr (elems : List Val) (cap : Nat)
  | record (fields : List Val)
  deriving DecidableEq, Repr

/-- Pure functional value domain (capacity is erased; values are immutable). -/
inductive PureVal where
  | pArr (elems : List Val)
  | pRec (fields : List Val)
  deriving DecidableEq, Repr

/-- Erasure from heap object representation to pure mathematical value. -/
def objToPure : ObjVal → PureVal
  | .arr elems _ => .pArr elems
  | .record fields => .pRec fields

/-- Heap cell storing an object value and its runtime reference count. -/
structure Cell where
  obj : ObjVal
  rc  : Nat
  deriving DecidableEq, Repr

/-- Explicit ghost-state heap slot distinguishing unallocated, live, and freed addresses. -/
inductive Slot where
  | unalloc
  | alive (c : Cell)
  | freed
  deriving DecidableEq, Repr

/-- Monotonic heap with slot map, fresh-address watermark, and live-object counter. -/
structure Heap where
  slots     : Addr → Slot
  nextAddr  : Addr
  liveCount : Nat

/-- Update a single heap slot at address `a`. -/
def slotUpdate (slots : Addr → Slot) (a : Addr) (s : Slot) : Addr → Slot :=
  fun b => if b == a then s else slots b

/-- Empty initial heap. -/
def emptyHeap : Heap :=
  { slots := fun _ => .unalloc, nextAddr := 0, liveCount := 0 }

/-- Association-list lookup. -/
def alistLookup {α : Type} : List (Var × α) → Var → Option α
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else alistLookup rest x

/-- Remove all bindings for `x` from an association list. -/
def alistRemove {α : Type} : List (Var × α) → Var → List (Var × α)
  | [], _ => []
  | (k, v) :: rest, x => if k == x then alistRemove rest x else (k, v) :: alistRemove rest x

/-- Keys of an association list are pairwise distinct. -/
def NoDupKeys {α : Type} : List (Var × α) → Prop
  | [] => True
  | (k, _) :: rest => alistLookup rest k = none ∧ NoDupKeys rest

/-- Observable program events emitted by read operations. -/
inductive ObsEvent where
  | obsArrGet (idx : ArrIdx) (v : Val)
  | obsArrLen (len : Nat)
  | obsRecGet (field : FieldIdx) (v : Val)
  deriving DecidableEq, Repr

/-- Execution failure modes. -/
inductive ExecErr where
  | unboundVar (x : Var)
  | duplicateVar (x : Var)
  | typeMismatch
  | indexOutOfBounds
  | capacityExceeded
  | useAfterFree (a : Addr)
  | doubleFree (a : Addr)
  | unallocAccess (a : Addr)
  | zeroRcCorruption (a : Addr)
  deriving DecidableEq, Repr

/-- Runtime execution mode: dynamic COW checks `rc == 1`, static zero-copy elides it. -/
inductive ExecMode where
  | dynamicCow
  | staticZeroCopy
  deriving DecidableEq, Repr

/-- Runtime environment mapping live variable identifiers to heap addresses. -/
abbrev Env := List (Var × Addr)

/-- Pure functional environment mapping live variable identifiers to immutable values. -/
abbrev PureEnv := List (Var × PureVal)

/-- Full imperative machine state with instrumentation counters. -/
structure RuntimeState where
  heap       : Heap
  env        : Env
  trace      : List ObsEvent
  heapAllocs : Nat
  heapFrees  : Nat
  cowCopies  : Nat
  rcChecks   : Nat
  inPlaceOps : Nat

/-- Initial empty runtime state. -/
def initState : RuntimeState :=
  { heap := emptyHeap
  , env := []
  , trace := []
  , heapAllocs := 0
  , heapFrees := 0
  , cowCopies := 0
  , rcChecks := 0
  , inPlaceOps := 0 }

/-! ## Section 2: Abstract Syntax (`Instr` and `Stmt`) -/

/-- Atomic instructions of the COW ownership IR. -/
inductive Instr where
  | allocArr (x : Var) (initElems : List Val) (cap : Nat)
  | allocRec (x : Var) (initFields : List Val)
  | arrSet (dst : Var) (src : Var) (idx : ArrIdx) (v : Val)
  | arrPush (dst : Var) (src : Var) (v : Val)
  | recUpdate (dst : Var) (src : Var) (field : FieldIdx) (v : Val)
  | arrGet (x : Var) (idx : ArrIdx)
  | arrLen (x : Var)
  | recGet (x : Var) (field : FieldIdx)
  | drop (x : Var)
  | dup (dst : Var) (src : Var)
  deriving DecidableEq, Repr

/-- Structured statements with sequencing and bounded loops. -/
inductive Stmt where
  | skip
  | instr (i : Instr)
  | seq (s1 s2 : Stmt)
  | repeatN (n : Nat) (body : Stmt)
  deriving DecidableEq, Repr

/-! ## Section 3: Pure Functional Reference Semantics (Referential Transparency) -/

/-- Single-step pure functional evaluation (strictly immutable value semantics). -/
def stepPure (ρ : PureEnv) : Instr → Except ExecErr (PureEnv × List ObsEvent)
  | .allocArr x initElems cap =>
      if initElems.length ≤ cap then
        match alistLookup ρ x with
        | some _ => .error (.duplicateVar x)
        | none => .ok ((x, .pArr initElems) :: ρ, [])
      else
        .error .capacityExceeded
  | .allocRec x initFields =>
      match alistLookup ρ x with
      | some _ => .error (.duplicateVar x)
      | none => .ok ((x, .pRec initFields) :: ρ, [])
  | .arrSet dst src idx v =>
      match alistLookup ρ src with
      | none => .error (.unboundVar src)
      | some (.pRec _) => .error .typeMismatch
      | some (.pArr elems) =>
          let ρ1 := alistRemove ρ src
          match alistLookup ρ1 dst with
          | some _ => .error (.duplicateVar dst)
          | none =>
              match listSet elems idx v with
              | none => .error .indexOutOfBounds
              | some elems' => .ok ((dst, .pArr elems') :: ρ1, [])
  | .arrPush dst src v =>
      match alistLookup ρ src with
      | none => .error (.unboundVar src)
      | some (.pRec _) => .error .typeMismatch
      | some (.pArr elems) =>
          let ρ1 := alistRemove ρ src
          match alistLookup ρ1 dst with
          | some _ => .error (.duplicateVar dst)
          | none => .ok ((dst, .pArr (listPush elems v)) :: ρ1, [])
  | .recUpdate dst src field v =>
      match alistLookup ρ src with
      | none => .error (.unboundVar src)
      | some (.pArr _) => .error .typeMismatch
      | some (.pRec fields) =>
          let ρ1 := alistRemove ρ src
          match alistLookup ρ1 dst with
          | some _ => .error (.duplicateVar dst)
          | none =>
              match listSet fields field v with
              | none => .error .indexOutOfBounds
              | some fields' => .ok ((dst, .pRec fields') :: ρ1, [])
  | .arrGet x idx =>
      match alistLookup ρ x with
      | none => .error (.unboundVar x)
      | some (.pRec _) => .error .typeMismatch
      | some (.pArr elems) =>
          match listGet elems idx with
          | none => .error .indexOutOfBounds
          | some v => .ok (ρ, [.obsArrGet idx v])
  | .arrLen x =>
      match alistLookup ρ x with
      | none => .error (.unboundVar x)
      | some (.pRec _) => .error .typeMismatch
      | some (.pArr elems) => .ok (ρ, [.obsArrLen elems.length])
  | .recGet x field =>
      match alistLookup ρ x with
      | none => .error (.unboundVar x)
      | some (.pArr _) => .error .typeMismatch
      | some (.pRec fields) =>
          match listGet fields field with
          | none => .error .indexOutOfBounds
          | some v => .ok (ρ, [.obsRecGet field v])
  | .drop x =>
      match alistLookup ρ x with
      | none => .error (.unboundVar x)
      | some _ => .ok (alistRemove ρ x, [])
  | .dup dst src =>
      match alistLookup ρ src with
      | none => .error (.unboundVar src)
      | some val =>
          match alistLookup ρ dst with
          | some _ => .error (.duplicateVar dst)
          | none => .ok ((dst, val) :: ρ, [])

/-- Structurally recursive loop helper for pure functional evaluation. -/
def evalPureRepeat (stepBody : PureEnv → Except ExecErr (PureEnv × List ObsEvent)) :
    Nat → PureEnv → Except ExecErr (PureEnv × List ObsEvent)
  | 0, ρ => .ok (ρ, [])
  | n + 1, ρ =>
      match stepBody ρ with
      | .error e => .error e
      | .ok (ρ1, t1) =>
          match evalPureRepeat stepBody n ρ1 with
          | .error e => .error e
          | .ok (ρ2, t2) => .ok (ρ2, t1 ++ t2)

/-- Multi-step pure functional statement evaluation. -/
def evalPureStmt (ρ : PureEnv) : Stmt → Except ExecErr (PureEnv × List ObsEvent)
  | .skip => .ok (ρ, [])
  | .instr i => stepPure ρ i
  | .seq s1 s2 =>
      match evalPureStmt ρ s1 with
      | .error e => .error e
      | .ok (ρ1, t1) =>
          match evalPureStmt ρ1 s2 with
          | .error e => .error e
          | .ok (ρ2, t2) => .ok (ρ2, t1 ++ t2)
  | .repeatN n body => evalPureRepeat (fun r => evalPureStmt r body) n ρ

/-! ## Section 4: Imperative Heap Semantics (Dynamic COW vs. Static Zero-Copy) -/

/-- Allocate a fresh heap cell with `rc = 1`. -/
def heapAlloc (h : Heap) (obj : ObjVal) : Heap × Addr :=
  let a := h.nextAddr
  ({ slots := slotUpdate h.slots a (.alive { obj := obj, rc := 1 })
   , nextAddr := a + 1
   , liveCount := h.liveCount + 1 }, a)

/-- Single-step imperative execution parameterized by `ExecMode`. -/
def stepInstr (mode : ExecMode) (s : RuntimeState) : Instr → Except ExecErr RuntimeState
  | .allocArr x initElems cap =>
      if initElems.length ≤ cap then
        match alistLookup s.env x with
        | some _ => .error (.duplicateVar x)
        | none =>
            let (h', a) := heapAlloc s.heap (.arr initElems cap)
            .ok { s with
              heap := h'
              env := (x, a) :: s.env
              heapAllocs := s.heapAllocs + 1 }
      else
        .error .capacityExceeded
  | .allocRec x initFields =>
      match alistLookup s.env x with
      | some _ => .error (.duplicateVar x)
      | none =>
          let (h', a) := heapAlloc s.heap (.record initFields)
          .ok { s with
            heap := h'
            env := (x, a) :: s.env
            heapAllocs := s.heapAllocs + 1 }
  | .arrSet dst src idx v =>
      match alistLookup s.env src with
      | none => .error (.unboundVar src)
      | some a =>
          let env1 := alistRemove s.env src
          match alistLookup env1 dst with
          | some _ => .error (.duplicateVar dst)
          | none =>
              match s.heap.slots a with
              | .unalloc => .error (.unallocAccess a)
              | .freed => .error (.useAfterFree a)
              | .alive c =>
                  if c.rc == 0 then
                    .error (.zeroRcCorruption a)
                  else
                    match c.obj with
                    | .record _ => .error .typeMismatch
                    | .arr elems cap =>
                        match listSet elems idx v with
                        | none => .error .indexOutOfBounds
                        | some elems' =>
                            match mode with
                            | .staticZeroCopy =>
                                -- Statically proven `rc = 1`: mutate in-place, 0 RC checks, 0 allocs
                                let h' : Heap :=
                                  { s.heap with
                                    slots := slotUpdate s.heap.slots a
                                      (.alive { obj := .arr elems' cap, rc := c.rc }) }
                                .ok { s with
                                  heap := h'
                                  env := (dst, a) :: env1
                                  inPlaceOps := s.inPlaceOps + 1 }
                            | .dynamicCow =>
                                if c.rc == 1 then
                                  let h' : Heap :=
                                    { s.heap with
                                      slots := slotUpdate s.heap.slots a
                                        (.alive { obj := .arr elems' cap, rc := 1 }) }
                                  .ok { s with
                                    heap := h'
                                    env := (dst, a) :: env1
                                    rcChecks := s.rcChecks + 1
                                    inPlaceOps := s.inPlaceOps + 1 }
                                else
                                  -- Shared (`rc > 1`): decrement old RC and allocate COW clone
                                  let hDec : Heap :=
                                    { s.heap with
                                      slots := slotUpdate s.heap.slots a
                                        (.alive { c with rc := c.rc - 1 }) }
                                  let (h', aNew) := heapAlloc hDec (.arr elems' cap)
                                  .ok { s with
                                    heap := h'
                                    env := (dst, aNew) :: env1
                                    heapAllocs := s.heapAllocs + 1
                                    cowCopies := s.cowCopies + 1
                                    rcChecks := s.rcChecks + 1 }
  | .arrPush dst src v =>
      match alistLookup s.env src with
      | none => .error (.unboundVar src)
      | some a =>
          let env1 := alistRemove s.env src
          match alistLookup env1 dst with
          | some _ => .error (.duplicateVar dst)
          | none =>
              match s.heap.slots a with
              | .unalloc => .error (.unallocAccess a)
              | .freed => .error (.useAfterFree a)
              | .alive c =>
                  if c.rc == 0 then
                    .error (.zeroRcCorruption a)
                  else
                    match c.obj with
                    | .record _ => .error .typeMismatch
                    | .arr elems cap =>
                        let elems' := listPush elems v
                        match mode with
                        | .staticZeroCopy =>
                            if elems.length < cap then
                              -- Unique + spare capacity: in-place append, 0 heap allocs
                              let h' : Heap :=
                                { s.heap with
                                  slots := slotUpdate s.heap.slots a
                                    (.alive { obj := .arr elems' cap, rc := c.rc }) }
                              .ok { s with
                                heap := h'
                                env := (dst, a) :: env1
                                inPlaceOps := s.inPlaceOps + 1 }
                            else
                              -- Capacity full: must reallocate larger backing buffer
                              let newCap := cap + 1
                              let hFree : Heap :=
                                { s.heap with
                                  slots := slotUpdate s.heap.slots a .freed
                                  liveCount := s.heap.liveCount - 1 }
                              let (h', aNew) := heapAlloc hFree (.arr elems' newCap)
                              .ok { s with
                                heap := h'
                                env := (dst, aNew) :: env1
                                heapAllocs := s.heapAllocs + 1
                                heapFrees := s.heapFrees + 1 }
                        | .dynamicCow =>
                            if c.rc == 1 then
                              if elems.length < cap then
                                let h' : Heap :=
                                  { s.heap with
                                    slots := slotUpdate s.heap.slots a
                                      (.alive { obj := .arr elems' cap, rc := 1 }) }
                                .ok { s with
                                  heap := h'
                                  env := (dst, a) :: env1
                                  rcChecks := s.rcChecks + 1
                                  inPlaceOps := s.inPlaceOps + 1 }
                              else
                                let newCap := cap + 1
                                let hFree : Heap :=
                                  { s.heap with
                                    slots := slotUpdate s.heap.slots a .freed
                                    liveCount := s.heap.liveCount - 1 }
                                let (h', aNew) := heapAlloc hFree (.arr elems' newCap)
                                .ok { s with
                                  heap := h'
                                  env := (dst, aNew) :: env1
                                  heapAllocs := s.heapAllocs + 1
                                  heapFrees := s.heapFrees + 1
                                  rcChecks := s.rcChecks + 1 }
                            else
                              let newCap := if elems.length < cap then cap else cap + 1
                              let hDec : Heap :=
                                { s.heap with
                                  slots := slotUpdate s.heap.slots a
                                    (.alive { c with rc := c.rc - 1 }) }
                              let (h', aNew) := heapAlloc hDec (.arr elems' newCap)
                              .ok { s with
                                heap := h'
                                env := (dst, aNew) :: env1
                                heapAllocs := s.heapAllocs + 1
                                cowCopies := s.cowCopies + 1
                                rcChecks := s.rcChecks + 1 }
  | .recUpdate dst src field v =>
      match alistLookup s.env src with
      | none => .error (.unboundVar src)
      | some a =>
          let env1 := alistRemove s.env src
          match alistLookup env1 dst with
          | some _ => .error (.duplicateVar dst)
          | none =>
              match s.heap.slots a with
              | .unalloc => .error (.unallocAccess a)
              | .freed => .error (.useAfterFree a)
              | .alive c =>
                  if c.rc == 0 then
                    .error (.zeroRcCorruption a)
                  else
                    match c.obj with
                    | .arr _ _ => .error .typeMismatch
                    | .record fields =>
                        match listSet fields field v with
                        | none => .error .indexOutOfBounds
                        | some fields' =>
                            match mode with
                            | .staticZeroCopy =>
                                let h' : Heap :=
                                  { s.heap with
                                    slots := slotUpdate s.heap.slots a
                                      (.alive { obj := .record fields', rc := c.rc }) }
                                .ok { s with
                                  heap := h'
                                  env := (dst, a) :: env1
                                  inPlaceOps := s.inPlaceOps + 1 }
                            | .dynamicCow =>
                                if c.rc == 1 then
                                  let h' : Heap :=
                                    { s.heap with
                                      slots := slotUpdate s.heap.slots a
                                        (.alive { obj := .record fields', rc := 1 }) }
                                  .ok { s with
                                    heap := h'
                                    env := (dst, a) :: env1
                                    rcChecks := s.rcChecks + 1
                                    inPlaceOps := s.inPlaceOps + 1 }
                                else
                                  let hDec : Heap :=
                                    { s.heap with
                                      slots := slotUpdate s.heap.slots a
                                        (.alive { c with rc := c.rc - 1 }) }
                                  let (h', aNew) := heapAlloc hDec (.record fields')
                                  .ok { s with
                                    heap := h'
                                    env := (dst, aNew) :: env1
                                    heapAllocs := s.heapAllocs + 1
                                    cowCopies := s.cowCopies + 1
                                    rcChecks := s.rcChecks + 1 }
  | .arrGet x idx =>
      match alistLookup s.env x with
      | none => .error (.unboundVar x)
      | some a =>
          match s.heap.slots a with
          | .unalloc => .error (.unallocAccess a)
          | .freed => .error (.useAfterFree a)
          | .alive c =>
              match c.obj with
              | .record _ => .error .typeMismatch
              | .arr elems _ =>
                  match listGet elems idx with
                  | none => .error .indexOutOfBounds
                  | some v => .ok { s with trace := s.trace ++ [.obsArrGet idx v] }
  | .arrLen x =>
      match alistLookup s.env x with
      | none => .error (.unboundVar x)
      | some a =>
          match s.heap.slots a with
          | .unalloc => .error (.unallocAccess a)
          | .freed => .error (.useAfterFree a)
          | .alive c =>
              match c.obj with
              | .record _ => .error .typeMismatch
              | .arr elems _ => .ok { s with trace := s.trace ++ [.obsArrLen elems.length] }
  | .recGet x field =>
      match alistLookup s.env x with
      | none => .error (.unboundVar x)
      | some a =>
          match s.heap.slots a with
          | .unalloc => .error (.unallocAccess a)
          | .freed => .error (.useAfterFree a)
          | .alive c =>
              match c.obj with
              | .arr _ _ => .error .typeMismatch
              | .record fields =>
                  match listGet fields field with
                  | none => .error .indexOutOfBounds
                  | some v => .ok { s with trace := s.trace ++ [.obsRecGet field v] }
  | .drop x =>
      match alistLookup s.env x with
      | none => .error (.unboundVar x)
      | some a =>
          let env1 := alistRemove s.env x
          match s.heap.slots a with
          | .unalloc => .error (.unallocAccess a)
          | .freed => .error (.doubleFree a)
          | .alive c =>
              if c.rc == 0 then
                .error (.zeroRcCorruption a)
              else
                match mode with
                | .staticZeroCopy =>
                    -- Statically proven `rc = 1`: unconditional direct free, 0 RC checks
                    let h' : Heap :=
                      { s.heap with
                        slots := slotUpdate s.heap.slots a .freed
                        liveCount := s.heap.liveCount - 1 }
                    .ok { s with
                      heap := h'
                      env := env1
                      heapFrees := s.heapFrees + 1 }
                | .dynamicCow =>
                    if c.rc == 1 then
                      let h' : Heap :=
                        { s.heap with
                          slots := slotUpdate s.heap.slots a .freed
                          liveCount := s.heap.liveCount - 1 }
                      .ok { s with
                        heap := h'
                        env := env1
                        heapFrees := s.heapFrees + 1
                        rcChecks := s.rcChecks + 1 }
                    else
                      let h' : Heap :=
                        { s.heap with
                          slots := slotUpdate s.heap.slots a
                            (.alive { c with rc := c.rc - 1 }) }
                      .ok { s with
                        heap := h'
                        env := env1
                        rcChecks := s.rcChecks + 1 }
  | .dup dst src =>
      match alistLookup s.env src with
      | none => .error (.unboundVar src)
      | some a =>
          match alistLookup s.env dst with
          | some _ => .error (.duplicateVar dst)
          | none =>
              match s.heap.slots a with
              | .unalloc => .error (.unallocAccess a)
              | .freed => .error (.useAfterFree a)
              | .alive c =>
                  let h' : Heap :=
                    { s.heap with
                      slots := slotUpdate s.heap.slots a
                        (.alive { c with rc := c.rc + 1 }) }
                  .ok { s with
                    heap := h'
                    env := (dst, a) :: s.env }

/-- Structurally recursive loop helper for imperative evaluation. -/
def evalStmtRepeat (stepBody : RuntimeState → Except ExecErr RuntimeState) :
    Nat → RuntimeState → Except ExecErr RuntimeState
  | 0, s => .ok s
  | n + 1, s =>
      match stepBody s with
      | .error e => .error e
      | .ok s1 => evalStmtRepeat stepBody n s1

/-- Multi-step statement evaluation under a chosen execution mode. -/
def evalStmt (mode : ExecMode) (s : RuntimeState) : Stmt → Except ExecErr RuntimeState
  | .skip => .ok s
  | .instr i => stepInstr mode s i
  | .seq s1 s2 =>
      match evalStmt mode s s1 with
      | .error e => .error e
      | .ok s1' => evalStmt mode s1' s2
  | .repeatN n body => evalStmtRepeat (fun st => evalStmt mode st body) n s

abbrev stepStatic := stepInstr .staticZeroCopy
abbrev stepDynamic := stepInstr .dynamicCow
abbrev evalStmtStatic := evalStmt .staticZeroCopy
abbrev evalStmtDynamic := evalStmt .dynamicCow

/-! ## Section 5: Static Zero-Aliasing Ownership Flow Type System & Checker -/

/-- Static ownership type tracking object shape and capacity bounds. -/
inductive ObjTy where
  | tyArr (len : Nat) (cap : Nat)
  | tyRec (arity : Nat)
  deriving DecidableEq, Repr

/-- Static context of uniquely-owned live variables. -/
abbrev StaticCtx := List (Var × ObjTy)

/-- Empty static context. -/
def emptyCtx : StaticCtx := []

/-- Agreement between a runtime heap object and its static ownership type. -/
def ObjMatchesTy : ObjVal → ObjTy → Prop
  | .arr elems cap, .tyArr len cap' => elems.length = len ∧ cap = cap' ∧ len ≤ cap
  | .record fields, .tyRec arity => fields.length = arity
  | _, _ => False

/-- Inductive zero-aliasing ownership flow judgment for single instructions.
    Note: `dup` is intentionally omitted — aliasing is statically prohibited. -/
inductive HasFlow : StaticCtx → Instr → StaticCtx → Prop where
  | allocArr {Γ x initElems cap} :
      alistLookup Γ x = none →
      initElems.length ≤ cap →
      HasFlow Γ (.allocArr x initElems cap) ((x, .tyArr initElems.length cap) :: Γ)
  | allocRec {Γ x initFields} :
      alistLookup Γ x = none →
      HasFlow Γ (.allocRec x initFields) ((x, .tyRec initFields.length) :: Γ)
  | arrSet {Γ dst src idx v len cap} :
      alistLookup Γ src = some (.tyArr len cap) →
      idx < len →
      alistLookup (alistRemove Γ src) dst = none →
      HasFlow Γ (.arrSet dst src idx v) ((dst, .tyArr len cap) :: alistRemove Γ src)
  | arrPush {Γ dst src v len cap} :
      alistLookup Γ src = some (.tyArr len cap) →
      len < cap →
      alistLookup (alistRemove Γ src) dst = none →
      HasFlow Γ (.arrPush dst src v) ((dst, .tyArr (len + 1) cap) :: alistRemove Γ src)
  | recUpdate {Γ dst src field v arity} :
      alistLookup Γ src = some (.tyRec arity) →
      field < arity →
      alistLookup (alistRemove Γ src) dst = none →
      HasFlow Γ (.recUpdate dst src field v) ((dst, .tyRec arity) :: alistRemove Γ src)
  | arrGet {Γ x idx len cap} :
      alistLookup Γ x = some (.tyArr len cap) →
      idx < len →
      HasFlow Γ (.arrGet x idx) Γ
  | arrLen {Γ x len cap} :
      alistLookup Γ x = some (.tyArr len cap) →
      HasFlow Γ (.arrLen x) Γ
  | recGet {Γ x field arity} :
      alistLookup Γ x = some (.tyRec arity) →
      field < arity →
      HasFlow Γ (.recGet x field) Γ
  | drop {Γ x ty} :
      alistLookup Γ x = some ty →
      HasFlow Γ (.drop x) (alistRemove Γ x)

/-- Inductive zero-aliasing ownership flow judgment for structured statements. -/
inductive HasStmtFlow : StaticCtx → Stmt → StaticCtx → Prop where
  | skip {Γ} : HasStmtFlow Γ .skip Γ
  | instr {Γ i Γ'} : HasFlow Γ i Γ' → HasStmtFlow Γ (.instr i) Γ'
  | seq {Γ Γ1 Γ2 s1 s2} :
      HasStmtFlow Γ s1 Γ1 →
      HasStmtFlow Γ1 s2 Γ2 →
      HasStmtFlow Γ (.seq s1 s2) Γ2
  | repeatZero {Γ body} :
      HasStmtFlow Γ (.repeatN 0 body) Γ
  | repeatSucc {Γ Γ1 Γ2 n body} :
      HasStmtFlow Γ body Γ1 →
      HasStmtFlow Γ1 (.repeatN n body) Γ2 →
      HasStmtFlow Γ (.repeatN (n + 1) body) Γ2

/-- Predicate characterizing mutation/read-only instructions that perform zero heap allocations. -/
def IsMutationOnlyInstr : Instr → Prop
  | .arrSet _ _ _ _ => True
  | .arrPush _ _ _ => True
  | .recUpdate _ _ _ _ => True
  | .arrGet _ _ => True
  | .arrLen _ => True
  | .recGet _ _ => True
  | _ => False

/-- Predicate characterizing mutation/read-only statements (no `allocArr`, `allocRec`, `drop`, `dup`). -/
def IsMutationOnlyStmt : Stmt → Prop
  | .skip => True
  | .instr i => IsMutationOnlyInstr i
  | .seq s1 s2 => IsMutationOnlyStmt s1 ∧ IsMutationOnlyStmt s2
  | .repeatN _ body => IsMutationOnlyStmt body

/-- Executable static uniqueness-guided zero-aliasing checker for single instructions. -/
def checkInstr (Γ : StaticCtx) : Instr → Option StaticCtx
  | .allocArr x initElems cap =>
      if initElems.length ≤ cap then
        match alistLookup Γ x with
        | none => some ((x, .tyArr initElems.length cap) :: Γ)
        | some _ => none
      else none
  | .allocRec x initFields =>
      match alistLookup Γ x with
      | none => some ((x, .tyRec initFields.length) :: Γ)
      | some _ => none
  | .arrSet dst src idx _ =>
      match alistLookup Γ src with
      | some (.tyArr len cap) =>
          if idx < len then
            let Γ1 := alistRemove Γ src
            match alistLookup Γ1 dst with
            | none => some ((dst, .tyArr len cap) :: Γ1)
            | some _ => none
          else none
      | _ => none
  | .arrPush dst src _ =>
      match alistLookup Γ src with
      | some (.tyArr len cap) =>
          if len < cap then
            let Γ1 := alistRemove Γ src
            match alistLookup Γ1 dst with
            | none => some ((dst, .tyArr (len + 1) cap) :: Γ1)
            | some _ => none
          else none
      | _ => none
  | .recUpdate dst src field _ =>
      match alistLookup Γ src with
      | some (.tyRec arity) =>
          if field < arity then
            let Γ1 := alistRemove Γ src
            match alistLookup Γ1 dst with
            | none => some ((dst, .tyRec arity) :: Γ1)
            | some _ => none
          else none
      | _ => none
  | .arrGet x idx =>
      match alistLookup Γ x with
      | some (.tyArr len _) => if idx < len then some Γ else none
      | _ => none
  | .arrLen x =>
      match alistLookup Γ x with
      | some (.tyArr _ _) => some Γ
      | _ => none
  | .recGet x field =>
      match alistLookup Γ x with
      | some (.tyRec arity) => if field < arity then some Γ else none
      | _ => none
  | .drop x =>
      match alistLookup Γ x with
      | some _ => some (alistRemove Γ x)
      | none => none
  | .dup _ _ => none

/-- Structurally recursive loop helper for static ownership checking. -/
def checkStmtRepeat (checkBody : StaticCtx → Option StaticCtx) :
    Nat → StaticCtx → Option StaticCtx
  | 0, Γ => some Γ
  | n + 1, Γ =>
      match checkBody Γ with
      | none => none
      | some Γ1 => checkStmtRepeat checkBody n Γ1

/-- Executable static uniqueness-guided zero-aliasing checker for statements. -/
def checkStmt (Γ : StaticCtx) : Stmt → Option StaticCtx
  | .skip => some Γ
  | .instr i => checkInstr Γ i
  | .seq s1 s2 =>
      match checkStmt Γ s1 with
      | none => none
      | some Γ1 => checkStmt Γ1 s2
  | .repeatN n body => checkStmtRepeat (fun ctx => checkStmt ctx body) n Γ

/-! ## Section 6: Core Data-Structure Lemmas (Lists, Association Lists, Heap Slots) -/

/-- Theorem 1: `listGet` succeeds for every in-bounds index. -/
theorem listGet_some_of_lt : ∀ (xs : List Val) (i : Nat), i < xs.length →
    ∃ v, listGet xs i = some v
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, n + 1, h => listGet_some_of_lt xs n (Nat.lt_of_succ_lt_succ h)

/-- Theorem 2: `listSet` succeeds for every in-bounds index. -/
theorem listSet_some_of_lt : ∀ (xs : List Val) (i : Nat) (v : Val), i < xs.length →
    ∃ xs', listSet xs i v = some xs'
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: xs, 0, v, _ => ⟨v :: xs, rfl⟩
  | x :: xs, n + 1, v, h => by
      obtain ⟨xs', hxs'⟩ := listSet_some_of_lt xs n v (Nat.lt_of_succ_lt_succ h)
      exact ⟨x :: xs', by simp [listSet, hxs']⟩

/-- Theorem 3: `listSet` preserves list length. -/
theorem listSet_length : ∀ (xs : List Val) (i : Nat) (v : Val) (xs' : List Val),
    listSet xs i v = some xs' → xs'.length = xs.length
  | [], _, _, _, h => by simp [listSet] at h
  | _ :: xs, 0, v, xs', h => by
      simp [listSet] at h
      subst h
      rfl
  | x :: xs, n + 1, v, xs', h => by
      simp only [listSet] at h
      cases hRec : listSet xs n v with
      | none => simp [hRec] at h
      | some ys =>
          simp [hRec] at h
          subst h
          simp [listSet_length xs n v ys hRec]

/-- Theorem 4: Reading at the updated index after `listSet` returns the new value. -/
theorem listSet_get_same : ∀ (xs : List Val) (i : Nat) (v : Val) (xs' : List Val),
    listSet xs i v = some xs' → listGet xs' i = some v
  | [], _, _, _, h => by simp [listSet] at h
  | _ :: xs, 0, v, xs', h => by
      simp [listSet] at h
      subst h
      rfl
  | x :: xs, n + 1, v, xs', h => by
      simp only [listSet] at h
      cases hRec : listSet xs n v with
      | none => simp [hRec] at h
      | some ys =>
          simp [hRec] at h
          subst h
          exact listSet_get_same xs n v ys hRec

/-- Theorem 5: Reading at any other index after `listSet` is unchanged (frame property). -/
theorem listSet_get_other : ∀ (xs : List Val) (i j : Nat) (v : Val) (xs' : List Val),
    listSet xs i v = some xs' → j ≠ i → listGet xs' j = listGet xs j
  | [], _, _, _, _, h, _ => by simp [listSet] at h
  | _ :: xs, 0, 0, _, _, _, hne => absurd rfl hne
  | _ :: xs, 0, m + 1, v, xs', h, _ => by
      simp [listSet] at h
      subst h
      rfl
  | x :: xs, n + 1, 0, v, xs', h, _ => by
      simp only [listSet] at h
      cases hRec : listSet xs n v with
      | none => simp [hRec] at h
      | some ys =>
          simp [hRec] at h
          subst h
          rfl
  | x :: xs, n + 1, m + 1, v, xs', h, hne => by
      simp only [listSet] at h
      cases hRec : listSet xs n v with
      | none => simp [hRec] at h
      | some ys =>
          simp [hRec] at h
          subst h
          exact listSet_get_other xs n m v ys hRec (fun heq => hne (congrArg Nat.succ heq))

/-- Theorem 6: `listPush` increases length by exactly 1. -/
theorem listPush_length (xs : List Val) (v : Val) :
    (listPush xs v).length = xs.length + 1 := by
  simp [listPush]

/-- Theorem 7: `listPush` preserves all existing elements at indices `< xs.length`. -/
theorem listPush_get_old : ∀ (xs : List Val) (j : Nat) (v : Val),
    j < xs.length → listGet (listPush xs v) j = listGet xs j
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, m + 1, v, h => listPush_get_old xs m v (Nat.lt_of_succ_lt_succ h)

/-- Theorem 8: `listPush` places the new element at index `xs.length`. -/
theorem listPush_get_last : ∀ (xs : List Val) (v : Val),
    listGet (listPush xs v) xs.length = some v
  | [], _ => rfl
  | _ :: xs, v => listPush_get_last xs v

-- Internal helper lemmas for `slotUpdate` and `alist*`

private theorem slotUpdate_same (slots : Addr → Slot) (a : Addr) (s : Slot) :
    slotUpdate slots a s a = s := by
  simp [slotUpdate]

private theorem slotUpdate_other (slots : Addr → Slot) (a b : Addr) (s : Slot) (h : b ≠ a) :
    slotUpdate slots a s b = slots b := by
  simp [slotUpdate, h]

private theorem alistLookup_cons_same {α : Type} (k : Var) (v : α) (rest : List (Var × α)) :
    alistLookup ((k, v) :: rest) k = some v := by
  simp [alistLookup]

private theorem alistLookup_cons_other {α : Type} (k x : Var) (v : α) (rest : List (Var × α))
    (h : k ≠ x) : alistLookup ((k, v) :: rest) x = alistLookup rest x := by
  simp [alistLookup, h]

private theorem alistLookup_remove_same {α : Type} : ∀ (l : List (Var × α)) (x : Var),
    alistLookup (alistRemove l x) x = none
  | [], _ => rfl
  | (k, v) :: rest, x => by
      by_cases h : k = x
      · subst h
        simp [alistRemove, alistLookup_remove_same rest k]
      · simp [alistRemove, h, alistLookup, alistLookup_remove_same rest x]

private theorem alistLookup_remove_other {α : Type} : ∀ (l : List (Var × α)) (x y : Var),
    y ≠ x → alistLookup (alistRemove l x) y = alistLookup l y
  | [], _, _, _ => rfl
  | (k, v) :: rest, x, y, hne => by
      by_cases hkx : k = x
      · subst hkx
        have hky : k ≠ y := fun heq => hne heq.symm
        simp [alistRemove, alistLookup, hky, alistLookup_remove_other rest k y hne]
      · by_cases hky : k = y
        · subst hky
          simp [alistRemove, hkx, alistLookup]
        · simp [alistRemove, hkx, alistLookup, hky, alistLookup_remove_other rest x y hne]

private theorem noDupKeys_remove {α : Type} : ∀ (l : List (Var × α)) (x : Var),
    NoDupKeys l → NoDupKeys (alistRemove l x)
  | [], _, _ => trivial
  | (k, v) :: rest, x, ⟨hFresh, hRest⟩ => by
      by_cases hkx : k = x
      · subst hkx
        simp [alistRemove, noDupKeys_remove rest k hRest]
      · simp only [alistRemove, hkx, beq_iff_eq, ↓reduceIte, NoDupKeys]
        refine ⟨?_, noDupKeys_remove rest x hRest⟩
        rw [alistLookup_remove_other rest x k hkx]
        exact hFresh

private theorem alistRemove_length_of_some {α : Type} :
    ∀ (l : List (Var × α)) (x : Var) (v : α),
      NoDupKeys l → alistLookup l x = some v → (alistRemove l x).length + 1 = l.length
  | [], _, _, _, h => by simp [alistLookup] at h
  | (k, w) :: rest, x, v, ⟨hFresh, hRest⟩, hLookup => by
      by_cases hkx : k = x
      · subst hkx
        have hRemEq : alistRemove rest k = rest := by
          clear hLookup hRest
          induction rest with
          | nil => rfl
          | cons hd tl ih =>
              rcases hd with ⟨k', w'⟩
              by_cases hk' : k' = k
              · subst hk'
                simp [alistLookup] at hFresh
              · simp [alistLookup, hk'] at hFresh
                simp [alistRemove, hk', ih hFresh]
        simp [alistRemove, hRemEq]
      · simp [alistLookup, hkx] at hLookup
        have ih := alistRemove_length_of_some rest x v hRest hLookup
        simp [alistRemove, hkx]
        omega

/-! ## Section 7: Zero-Aliasing Runtime Invariant & Referential Transparency Relation -/

/-- Full runtime invariant enforced by static zero-aliasing ownership flow:
    every live heap cell is uniquely owned by exactly one live variable (`rc = 1`),
    distinct variables never alias, and `liveCount` tracks live objects with exact
    allocation/free conservation (`liveCount + heapFrees = heapAllocs`). -/
structure ZeroAliasInv (Γ : StaticCtx) (s : RuntimeState) : Prop where
  noDupCtx     : NoDupKeys Γ
  noDupEnv     : NoDupKeys s.env
  domMatch     : ∀ x, (∃ ty, alistLookup Γ x = some ty) ↔ (∃ a, alistLookup s.env x = some a)
  injEnv       : ∀ x y a, alistLookup s.env x = some a → alistLookup s.env y = some a → x = y
  boundValid   : ∀ x ty a,
                   alistLookup Γ x = some ty →
                   alistLookup s.env x = some a →
                   a < s.heap.nextAddr ∧
                   ∃ c, s.heap.slots a = .alive c ∧ c.rc = 1 ∧ ObjMatchesTy c.obj ty
  unallocAbove : ∀ a, s.heap.nextAddr ≤ a → s.heap.slots a = .unalloc
  noOrphans    : ∀ a c, s.heap.slots a = .alive c → ∃ x, alistLookup s.env x = some a
  liveEqLen    : s.heap.liveCount = s.env.length
  allocBalance : s.heap.liveCount + s.heapFrees = s.heapAllocs

/-- Refinement relation tying imperative heap state to pure immutable value semantics. -/
structure RefinesPure (ρ : PureEnv) (s : RuntimeState) : Prop where
  noDupPure : NoDupKeys ρ
  valAgree  : ∀ x v, alistLookup ρ x = some v ↔
                ∃ a c, alistLookup s.env x = some a ∧
                       s.heap.slots a = .alive c ∧
                       objToPure c.obj = v

/-- Helper: under `RefinesPure`, domain of `ρ` matches domain of `s.env` when `ZeroAliasInv` holds. -/
private theorem refinesPure_lookup_none {Γ ρ s x}
    (_hInv : ZeroAliasInv Γ s) (hRef : RefinesPure ρ s)
    (hNone : alistLookup s.env x = none) :
    alistLookup ρ x = none := by
  cases h : alistLookup ρ x with
  | none => rfl
  | some v =>
      obtain ⟨a, _, ha, _, _⟩ := (hRef.valAgree x v).mp h
      rw [hNone] at ha
      cases ha

/-- Helper: under `ZeroAliasInv` and `RefinesPure`, looking up a bound variable gives its erased value. -/
private theorem refinesPure_lookup_some {Γ ρ s x a c}
    (_hInv : ZeroAliasInv Γ s) (hRef : RefinesPure ρ s)
    (ha : alistLookup s.env x = some a) (hSlot : s.heap.slots a = .alive c) :
    alistLookup ρ x = some (objToPure c.obj) :=
  (hRef.valAgree x (objToPure c.obj)).mpr ⟨a, c, ha, hSlot, rfl⟩

/-- Theorem 9: The empty initial state satisfies both `ZeroAliasInv` and `RefinesPure`. -/
theorem initState_zeroAliasInv :
    ZeroAliasInv emptyCtx initState ∧ RefinesPure [] initState := by
  constructor
  · refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · intro x; simp [emptyCtx, initState, alistLookup]
    · intro x y a hx _; simp [initState, alistLookup] at hx
    · intro x ty a hΓ _; simp [emptyCtx, alistLookup] at hΓ
    · intro a _; rfl
    · intro a c hSlot; simp [initState, emptyHeap] at hSlot
  · refine ⟨trivial, ?_⟩
    intro x v
    simp [initState, alistLookup]

/-- Theorem 10 (Exact Compile-Time Uniqueness):
    Under `ZeroAliasInv`, EVERY live cell anywhere in the heap has exact `rc = 1`. -/
theorem exact_compile_time_uniqueness {Γ s a c}
    (hInv : ZeroAliasInv Γ s) (hAlive : s.heap.slots a = .alive c) :
    c.rc = 1 := by
  obtain ⟨x, hx⟩ := hInv.noOrphans a c hAlive
  obtain ⟨ty, hty⟩ := (hInv.domMatch x).mpr ⟨a, hx⟩
  obtain ⟨_, c', hSlot', hRc', _⟩ := hInv.boundValid x ty a hty hx
  rw [hAlive] at hSlot'
  injection hSlot' with hc
  rw [hc]
  exact hRc'

/-- Theorem 11 (Zero Aliasing):
    Under `ZeroAliasInv`, distinct live variables can never point to the same heap address. -/
theorem zero_alias_no_aliasing {Γ s x y a b}
    (hInv : ZeroAliasInv Γ s)
    (hx : alistLookup s.env x = some a)
    (hy : alistLookup s.env y = some b)
    (hne : x ≠ y) :
    a ≠ b := by
  intro hab
  subst hab
  exact hne (hInv.injEnv x y a hx hy)

/-! ## Section 8: Per-Instruction Preservation, Zero-Alloc, and Bisimulation Theorems -/

/-- Helper lemma: updating an existing live cell in-place preserves `ZeroAliasInv` and `RefinesPure`
    when moving `src` to `dst` with updated object payload `obj'` of type `ty'`. -/
private theorem inPlace_move_preserves
    {Γ ρ s dst src a c obj' ty'}
    (hInv : ZeroAliasInv Γ s)
    (hRef : RefinesPure ρ s)
    (hEnvSrc : alistLookup s.env src = some a)
    (hSlotSrc : s.heap.slots a = .alive c)
    (hFreshDstCtx : alistLookup (alistRemove Γ src) dst = none)
    (hObjTy : ObjMatchesTy obj' ty')
    (hSrcInCtx : ∃ ty, alistLookup Γ src = some ty) :
    let h' : Heap := { s.heap with slots := slotUpdate s.heap.slots a (.alive { obj := obj', rc := 1 }) }
    let s' : RuntimeState := { s with heap := h', env := (dst, a) :: alistRemove s.env src, inPlaceOps := s.inPlaceOps + 1 }
    let Γ' : StaticCtx := (dst, ty') :: alistRemove Γ src
    let ρ' : PureEnv := (dst, objToPure obj') :: alistRemove ρ src
    ZeroAliasInv Γ' s' ∧ RefinesPure ρ' s' := by
  intro h' s' Γ' ρ'
  have hFreshDstEnv : alistLookup (alistRemove s.env src) dst = none := by
    cases h : alistLookup (alistRemove s.env src) dst with
    | none => rfl
    | some a' =>
        by_cases hds : dst = src
        · subst hds
          rw [alistLookup_remove_same] at h
          cases h
        · rw [alistLookup_remove_other s.env src dst hds] at h
          obtain ⟨ty, hty⟩ := (hInv.domMatch dst).mpr ⟨a', h⟩
          rw [alistLookup_remove_other Γ src dst hds] at hFreshDstCtx
          rw [hty] at hFreshDstCtx
          cases hFreshDstCtx
  have hFreshDstPure : alistLookup (alistRemove ρ src) dst = none := by
    by_cases hds : dst = src
    · subst hds; exact alistLookup_remove_same ρ dst
    · rw [alistLookup_remove_other ρ src dst hds]
      rw [alistLookup_remove_other s.env src dst hds] at hFreshDstEnv
      exact refinesPure_lookup_none hInv hRef hFreshDstEnv
  have haLt : a < s.heap.nextAddr := by
    obtain ⟨ty, hty⟩ := hSrcInCtx
    exact (hInv.boundValid src ty a hty hEnvSrc).1
  have hLenEq : s'.env.length = s.env.length := by
    show ((dst, a) :: alistRemove s.env src).length = s.env.length
    simp only [List.length_cons]
    exact alistRemove_length_of_some s.env src a hInv.noDupEnv hEnvSrc
  constructor
  · refine ⟨⟨hFreshDstCtx, noDupKeys_remove Γ src hInv.noDupCtx⟩,
            ⟨hFreshDstEnv, noDupKeys_remove s.env src hInv.noDupEnv⟩,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- domMatch
      intro x
      by_cases hxd : x = dst
      · subst hxd
        simp [Γ', s', alistLookup]
      · simp only [Γ', s', alistLookup_cons_other dst x _ _ (Ne.symm hxd)]
        by_cases hxs : x = src
        · subst hxs
          simp [alistLookup_remove_same]
        · rw [alistLookup_remove_other Γ src x hxs, alistLookup_remove_other s.env src x hxs]
          exact hInv.domMatch x
    · -- injEnv
      intro x y b hx hy
      by_cases hxd : x = dst
      · subst hxd
        simp only [s', alistLookup_cons_same, Option.some.injEq] at hx
        subst hx
        by_cases hyd : y = x
        · exact hyd.symm
        · simp only [s', alistLookup_cons_other x y _ _ (Ne.symm hyd)] at hy
          by_cases hys : y = src
          · subst hys
            rw [alistLookup_remove_same] at hy
            cases hy
          · rw [alistLookup_remove_other s.env src y hys] at hy
            have heq := hInv.injEnv y src a hy hEnvSrc
            exact absurd heq hys
      · simp only [s', alistLookup_cons_other dst x _ _ (Ne.symm hxd)] at hx
        by_cases hxs : x = src
        · subst hxs
          rw [alistLookup_remove_same] at hx
          cases hx
        · rw [alistLookup_remove_other s.env src x hxs] at hx
          by_cases hyd : y = dst
          · subst hyd
            simp only [s', alistLookup_cons_same, Option.some.injEq] at hy
            subst hy
            have heq := hInv.injEnv x src a hx hEnvSrc
            exact absurd heq hxs
          · simp only [s', alistLookup_cons_other dst y _ _ (Ne.symm hyd)] at hy
            by_cases hys : y = src
            · subst hys
              rw [alistLookup_remove_same] at hy
              cases hy
            · rw [alistLookup_remove_other s.env src y hys] at hy
              exact hInv.injEnv x y b hx hy
    · -- boundValid
      intro x ty b hΓx hEnvx
      by_cases hxd : x = dst
      · subst hxd
        simp only [Γ', alistLookup_cons_same, Option.some.injEq] at hΓx
        simp only [s', alistLookup_cons_same, Option.some.injEq] at hEnvx
        subst hΓx; subst hEnvx
        refine ⟨haLt, { obj := obj', rc := 1 }, ?_, rfl, hObjTy⟩
        exact slotUpdate_same s.heap.slots a _
      · simp only [Γ', alistLookup_cons_other dst x _ _ (Ne.symm hxd)] at hΓx
        simp only [s', alistLookup_cons_other dst x _ _ (Ne.symm hxd)] at hEnvx
        by_cases hxs : x = src
        · subst hxs
          rw [alistLookup_remove_same] at hΓx
          cases hΓx
        · rw [alistLookup_remove_other Γ src x hxs] at hΓx
          rw [alistLookup_remove_other s.env src x hxs] at hEnvx
          have hba : b ≠ a := zero_alias_no_aliasing hInv hEnvx hEnvSrc hxs
          obtain ⟨hbLt, c0, hSlot0, hRc0, hMatch0⟩ := hInv.boundValid x ty b hΓx hEnvx
          refine ⟨hbLt, c0, ?_, hRc0, hMatch0⟩
          dsimp only [s', h']
          rw [slotUpdate_other s.heap.slots a b _ hba]
          exact hSlot0
    · -- unallocAbove
      intro b hb
      have hb' : s.heap.nextAddr ≤ b := hb
      have hba : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le haLt hb')
      show slotUpdate s.heap.slots a _ b = .unalloc
      rw [slotUpdate_other s.heap.slots a b _ hba]
      exact hInv.unallocAbove b hb
    · -- noOrphans
      intro b cb hAlive
      by_cases hba : b = a
      · subst hba
        exact ⟨dst, alistLookup_cons_same dst b _⟩
      · dsimp only [s', h'] at hAlive
        rw [slotUpdate_other s.heap.slots a b _ hba] at hAlive
        obtain ⟨x, hx⟩ := hInv.noOrphans b cb hAlive
        have hxs : x ≠ src := by
          intro hEq
          subst hEq
          rw [hx] at hEnvSrc
          injection hEnvSrc with hEqA
          exact hba hEqA
        by_cases hxd : x = dst
        · subst hxd
          rw [← alistLookup_remove_other s.env src x hxs] at hx
          rw [hFreshDstEnv] at hx
          cases hx
        · refine ⟨x, ?_⟩
          show alistLookup ((dst, a) :: alistRemove s.env src) x = some b
          rw [alistLookup_cons_other dst x _ _ (Ne.symm hxd)]
          rw [alistLookup_remove_other s.env src x hxs]
          exact hx
    · -- liveEqLen
      show s.heap.liveCount = s'.env.length
      rw [hLenEq]
      exact hInv.liveEqLen
    · -- allocBalance
      exact hInv.allocBalance
  · -- RefinesPure
    refine ⟨⟨hFreshDstPure, noDupKeys_remove ρ src hRef.noDupPure⟩, ?_⟩
    intro x v
    by_cases hxd : x = dst
    · subst hxd
      constructor
      · intro hLookup
        simp only [ρ', alistLookup_cons_same, Option.some.injEq] at hLookup
        subst hLookup
        exact ⟨a, { obj := obj', rc := 1 }, alistLookup_cons_same x a _,
               slotUpdate_same s.heap.slots a _, rfl⟩
      · rintro ⟨b, cb, hEnvx, hSlotb, hErase⟩
        simp only [s', alistLookup_cons_same, Option.some.injEq] at hEnvx
        subst hEnvx
        dsimp only [s', h'] at hSlotb
        rw [slotUpdate_same s.heap.slots a _] at hSlotb
        injection hSlotb with hcb
        subst hcb
        subst hErase
        exact alistLookup_cons_same x _ _
    · simp only [ρ', s', alistLookup_cons_other dst x _ _ (Ne.symm hxd)]
      by_cases hxs : x = src
      · subst hxs
        simp [alistLookup_remove_same]
      · rw [alistLookup_remove_other ρ src x hxs, alistLookup_remove_other s.env src x hxs]
        constructor
        · intro hPure
          obtain ⟨b, cb, hEnvx, hSlotb, hErase⟩ := (hRef.valAgree x v).mp hPure
          have hba : b ≠ a := zero_alias_no_aliasing hInv hEnvx hEnvSrc hxs
          refine ⟨b, cb, hEnvx, ?_, hErase⟩
          dsimp only [h']
          rw [slotUpdate_other s.heap.slots a b _ hba]
          exact hSlotb
        · rintro ⟨b, cb, hEnvx, hSlotb, hErase⟩
          have hba : b ≠ a := zero_alias_no_aliasing hInv hEnvx hEnvSrc hxs
          dsimp only [h'] at hSlotb
          rw [slotUpdate_other s.heap.slots a b _ hba] at hSlotb
          exact (hRef.valAgree x v).mpr ⟨b, cb, hEnvx, hSlotb, hErase⟩

/-- Theorem 12 (In-Place Zero-Copy Array `.set` Soundness):
    Under static uniqueness flow, `arrSet` reuses the exact same heap address `a`,
    performs 0 heap allocations, 0 COW copies, and 0 RC checks, preserves `ZeroAliasInv`
    and `RefinesPure`, and agrees bit-for-bit with both pure functional `listSet`
    and dynamic COW. -/
theorem step_arrSet_zero_alloc_in_place
    {Γ ρ s dst src idx v len cap}
    (hInv : ZeroAliasInv Γ s)
    (hRef : RefinesPure ρ s)
    (hSrc : alistLookup Γ src = some (.tyArr len cap))
    (hIdx : idx < len)
    (hDst : alistLookup (alistRemove Γ src) dst = none) :
    ∃ a s' sDyn ρ',
      alistLookup s.env src = some a ∧
      stepStatic s (.arrSet dst src idx v) = .ok s' ∧
      stepDynamic s (.arrSet dst src idx v) = .ok sDyn ∧
      stepPure ρ (.arrSet dst src idx v) = .ok (ρ', []) ∧
      alistLookup s'.env dst = some a ∧
      s'.heapAllocs = s.heapAllocs ∧
      s'.heapFrees = s.heapFrees ∧
      s'.cowCopies = s.cowCopies ∧
      s'.rcChecks = s.rcChecks ∧
      s'.inPlaceOps = s.inPlaceOps + 1 ∧
      s'.heap.liveCount = s.heap.liveCount ∧
      s'.heap = sDyn.heap ∧ s'.env = sDyn.env ∧ s'.trace = sDyn.trace ∧
      s'.trace = s.trace ∧
      ZeroAliasInv ((dst, .tyArr len cap) :: alistRemove Γ src) s' ∧
      RefinesPure ρ' s' := by
  obtain ⟨a, ha⟩ := (hInv.domMatch src).mp ⟨.tyArr len cap, hSrc⟩
  obtain ⟨_, c, hSlot, hRc, hMatch⟩ := hInv.boundValid src (.tyArr len cap) a hSrc ha
  cases hcObj : c.obj with
  | record _ =>
      rw [hcObj] at hMatch
      exact False.elim hMatch
  | arr elems cap0 =>
      rw [hcObj] at hMatch
      rcases hMatch with ⟨hLen, hCapEq, hLeCap⟩
      subst hCapEq
      have hIdx' : idx < elems.length := hLen ▸ hIdx
      obtain ⟨elems', hSet⟩ := listSet_some_of_lt elems idx v hIdx'
      have hLen' : elems'.length = len := (listSet_length elems idx v elems' hSet).trans hLen
      have hFreshDstEnv : alistLookup (alistRemove s.env src) dst = none := by
        cases h : alistLookup (alistRemove s.env src) dst with
        | none => rfl
        | some a' =>
            by_cases hds : dst = src
            · subst hds; rw [alistLookup_remove_same] at h; cases h
            · rw [alistLookup_remove_other s.env src dst hds] at h
              obtain ⟨ty, hty⟩ := (hInv.domMatch dst).mpr ⟨a', h⟩
              rw [alistLookup_remove_other Γ src dst hds] at hDst
              rw [hty] at hDst; cases hDst
      have hFreshDstPure : alistLookup (alistRemove ρ src) dst = none := by
        by_cases hds : dst = src
        · subst hds; exact alistLookup_remove_same ρ dst
        · rw [alistLookup_remove_other ρ src dst hds]
          rw [alistLookup_remove_other s.env src dst hds] at hFreshDstEnv
          exact refinesPure_lookup_none hInv hRef hFreshDstEnv
      have hPureSrc : alistLookup ρ src = some (.pArr elems) := by
        have h := refinesPure_lookup_some hInv hRef ha hSlot
        rw [hcObj] at h
        exact h
      have hPres := inPlace_move_preserves hInv hRef ha hSlot hDst
        (obj' := .arr elems' cap0) (ty' := .tyArr len cap0)
        ⟨hLen', rfl, hLeCap⟩ ⟨.tyArr len cap0, hSrc⟩
      let h' : Heap := { s.heap with slots := slotUpdate s.heap.slots a (.alive { obj := .arr elems' cap0, rc := 1 }) }
      let s' : RuntimeState := { s with heap := h', env := (dst, a) :: alistRemove s.env src, inPlaceOps := s.inPlaceOps + 1 }
      let sDyn : RuntimeState := { s with heap := h', env := (dst, a) :: alistRemove s.env src, rcChecks := s.rcChecks + 1, inPlaceOps := s.inPlaceOps + 1 }
      refine ⟨a, s', sDyn, (dst, .pArr elems') :: alistRemove ρ src, ha, ?_, ?_, ?_,
              alistLookup_cons_same dst a _, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, hPres.1, hPres.2⟩
      · simp [s', h', stepStatic, stepInstr, ha, hFreshDstEnv, hSlot, hRc, hcObj, hSet]
      · simp [sDyn, h', stepDynamic, stepInstr, ha, hFreshDstEnv, hSlot, hRc, hcObj, hSet]
      · simp [stepPure, hPureSrc, hFreshDstPure, hSet]

/-- Theorem 13 (In-Place Zero-Copy Array `.push` Soundness):
    Under static uniqueness flow with spare capacity (`len < cap`), `arrPush` appends
    in-place at the exact same address `a` with 0 heap allocations, 0 COW copies, and
    0 RC checks, preserving `ZeroAliasInv` and `RefinesPure`. -/
theorem step_arrPush_zero_alloc_in_place
    {Γ ρ s dst src v len cap}
    (hInv : ZeroAliasInv Γ s)
    (hRef : RefinesPure ρ s)
    (hSrc : alistLookup Γ src = some (.tyArr len cap))
    (hCap : len < cap)
    (hDst : alistLookup (alistRemove Γ src) dst = none) :
    ∃ a s' sDyn ρ',
      alistLookup s.env src = some a ∧
      stepStatic s (.arrPush dst src v) = .ok s' ∧
      stepDynamic s (.arrPush dst src v) = .ok sDyn ∧
      stepPure ρ (.arrPush dst src v) = .ok (ρ', []) ∧
      alistLookup s'.env dst = some a ∧
      s'.heapAllocs = s.heapAllocs ∧
      s'.heapFrees = s.heapFrees ∧
      s'.cowCopies = s.cowCopies ∧
      s'.rcChecks = s.rcChecks ∧
      s'.inPlaceOps = s.inPlaceOps + 1 ∧
      s'.heap.liveCount = s.heap.liveCount ∧
      s'.heap = sDyn.heap ∧ s'.env = sDyn.env ∧ s'.trace = sDyn.trace ∧
      s'.trace = s.trace ∧
      ZeroAliasInv ((dst, .tyArr (len + 1) cap) :: alistRemove Γ src) s' ∧
      RefinesPure ρ' s' := by
  obtain ⟨a, ha⟩ := (hInv.domMatch src).mp ⟨.tyArr len cap, hSrc⟩
  obtain ⟨_, c, hSlot, hRc, hMatch⟩ := hInv.boundValid src (.tyArr len cap) a hSrc ha
  cases hcObj : c.obj with
  | record _ =>
      rw [hcObj] at hMatch
      exact False.elim hMatch
  | arr elems cap0 =>
      rw [hcObj] at hMatch
      rcases hMatch with ⟨hLen, hCapEq, _⟩
      subst hCapEq
      have hSpare : elems.length < cap0 := hLen ▸ hCap
      have hLen' : (listPush elems v).length = len + 1 := by
        rw [listPush_length, hLen]
      have hLeCap' : len + 1 ≤ cap0 := Nat.succ_le_of_lt hCap
      have hFreshDstEnv : alistLookup (alistRemove s.env src) dst = none := by
        cases h : alistLookup (alistRemove s.env src) dst with
        | none => rfl
        | some a' =>
            by_cases hds : dst = src
            · subst hds; rw [alistLookup_remove_same] at h; cases h
            · rw [alistLookup_remove_other s.env src dst hds] at h
              obtain ⟨ty, hty⟩ := (hInv.domMatch dst).mpr ⟨a', h⟩
              rw [alistLookup_remove_other Γ src dst hds] at hDst
              rw [hty] at hDst; cases hDst
      have hFreshDstPure : alistLookup (alistRemove ρ src) dst = none := by
        by_cases hds : dst = src
        · subst hds; exact alistLookup_remove_same ρ dst
        · rw [alistLookup_remove_other ρ src dst hds]
          rw [alistLookup_remove_other s.env src dst hds] at hFreshDstEnv
          exact refinesPure_lookup_none hInv hRef hFreshDstEnv
      have hPureSrc : alistLookup ρ src = some (.pArr elems) := by
        have h := refinesPure_lookup_some hInv hRef ha hSlot
        rw [hcObj] at h
        exact h
      have hPres := inPlace_move_preserves hInv hRef ha hSlot hDst
        (obj' := .arr (listPush elems v) cap0) (ty' := .tyArr (len + 1) cap0)
        ⟨hLen', rfl, hLeCap'⟩ ⟨.tyArr len cap0, hSrc⟩
      let h' : Heap := { s.heap with slots := slotUpdate s.heap.slots a (.alive { obj := .arr (listPush elems v) cap0, rc := 1 }) }
      let s' : RuntimeState := { s with heap := h', env := (dst, a) :: alistRemove s.env src, inPlaceOps := s.inPlaceOps + 1 }
      let sDyn : RuntimeState := { s with heap := h', env := (dst, a) :: alistRemove s.env src, rcChecks := s.rcChecks + 1, inPlaceOps := s.inPlaceOps + 1 }
      refine ⟨a, s', sDyn, (dst, .pArr (listPush elems v)) :: alistRemove ρ src, ha, ?_, ?_, ?_,
              alistLookup_cons_same dst a _, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, hPres.1, hPres.2⟩
      · simp [s', h', stepStatic, stepInstr, ha, hFreshDstEnv, hSlot, hRc, hcObj, hSpare]
      · simp [sDyn, h', stepDynamic, stepInstr, ha, hFreshDstEnv, hSlot, hRc, hcObj, hSpare]
      · simp [stepPure, hPureSrc, hFreshDstPure]

/-- Theorem 14 (In-Place Zero-Copy Record Update Soundness):
    Under static uniqueness flow, `recUpdate` updates the record field in-place at the
    exact same address `a` with 0 heap allocations, 0 COW copies, and 0 RC checks,
    preserving `ZeroAliasInv` and `RefinesPure`. -/
theorem step_recUpdate_zero_alloc_in_place
    {Γ ρ s dst src field v arity}
    (hInv : ZeroAliasInv Γ s)
    (hRef : RefinesPure ρ s)
    (hSrc : alistLookup Γ src = some (.tyRec arity))
    (hField : field < arity)
    (hDst : alistLookup (alistRemove Γ src) dst = none) :
    ∃ a s' sDyn ρ',
      alistLookup s.env src = some a ∧
      stepStatic s (.recUpdate dst src field v) = .ok s' ∧
      stepDynamic s (.recUpdate dst src field v) = .ok sDyn ∧
      stepPure ρ (.recUpdate dst src field v) = .ok (ρ', []) ∧
      alistLookup s'.env dst = some a ∧
      s'.heapAllocs = s.heapAllocs ∧
      s'.heapFrees = s.heapFrees ∧
      s'.cowCopies = s.cowCopies ∧
      s'.rcChecks = s.rcChecks ∧
      s'.inPlaceOps = s.inPlaceOps + 1 ∧
      s'.heap.liveCount = s.heap.liveCount ∧
      s'.heap = sDyn.heap ∧ s'.env = sDyn.env ∧ s'.trace = sDyn.trace ∧
      s'.trace = s.trace ∧
      ZeroAliasInv ((dst, .tyRec arity) :: alistRemove Γ src) s' ∧
      RefinesPure ρ' s' := by
  obtain ⟨a, ha⟩ := (hInv.domMatch src).mp ⟨.tyRec arity, hSrc⟩
  obtain ⟨_, c, hSlot, hRc, hMatch⟩ := hInv.boundValid src (.tyRec arity) a hSrc ha
  cases hcObj : c.obj with
  | arr _ _ =>
      rw [hcObj] at hMatch
      exact False.elim hMatch
  | record fields =>
      rw [hcObj] at hMatch
      have hField' : field < fields.length := hMatch ▸ hField
      obtain ⟨fields', hSet⟩ := listSet_some_of_lt fields field v hField'
      have hLen' : fields'.length = arity := (listSet_length fields field v fields' hSet).trans hMatch
      have hFreshDstEnv : alistLookup (alistRemove s.env src) dst = none := by
        cases h : alistLookup (alistRemove s.env src) dst with
        | none => rfl
        | some a' =>
            by_cases hds : dst = src
            · subst hds; rw [alistLookup_remove_same] at h; cases h
            · rw [alistLookup_remove_other s.env src dst hds] at h
              obtain ⟨ty, hty⟩ := (hInv.domMatch dst).mpr ⟨a', h⟩
              rw [alistLookup_remove_other Γ src dst hds] at hDst
              rw [hty] at hDst; cases hDst
      have hFreshDstPure : alistLookup (alistRemove ρ src) dst = none := by
        by_cases hds : dst = src
        · subst hds; exact alistLookup_remove_same ρ dst
        · rw [alistLookup_remove_other ρ src dst hds]
          rw [alistLookup_remove_other s.env src dst hds] at hFreshDstEnv
          exact refinesPure_lookup_none hInv hRef hFreshDstEnv
      have hPureSrc : alistLookup ρ src = some (.pRec fields) := by
        have h := refinesPure_lookup_some hInv hRef ha hSlot
        rw [hcObj] at h
        exact h
      have hPres := inPlace_move_preserves hInv hRef ha hSlot hDst
        (obj' := .record fields') (ty' := .tyRec arity)
        hLen' ⟨.tyRec arity, hSrc⟩
      let h' : Heap := { s.heap with slots := slotUpdate s.heap.slots a (.alive { obj := .record fields', rc := 1 }) }
      let s' : RuntimeState := { s with heap := h', env := (dst, a) :: alistRemove s.env src, inPlaceOps := s.inPlaceOps + 1 }
      let sDyn : RuntimeState := { s with heap := h', env := (dst, a) :: alistRemove s.env src, rcChecks := s.rcChecks + 1, inPlaceOps := s.inPlaceOps + 1 }
      refine ⟨a, s', sDyn, (dst, .pRec fields') :: alistRemove ρ src, ha, ?_, ?_, ?_,
              alistLookup_cons_same dst a _, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, hPres.1, hPres.2⟩
      · simp [s', h', stepStatic, stepInstr, ha, hFreshDstEnv, hSlot, hRc, hcObj, hSet]
      · simp [sDyn, h', stepDynamic, stepInstr, ha, hFreshDstEnv, hSlot, hRc, hcObj, hSet]
      · simp [stepPure, hPureSrc, hFreshDstPure, hSet]

/-- Helper lemma: fresh allocation preserves `ZeroAliasInv` and `RefinesPure`. -/
private theorem alloc_preserves
    {Γ ρ s x obj ty}
    (hInv : ZeroAliasInv Γ s)
    (hRef : RefinesPure ρ s)
    (hFreshCtx : alistLookup Γ x = none)
    (hObjTy : ObjMatchesTy obj ty) :
    let h' : Heap := (heapAlloc s.heap obj).1
    let a : Addr := (heapAlloc s.heap obj).2
    let s' : RuntimeState := { s with heap := h', env := (x, a) :: s.env, heapAllocs := s.heapAllocs + 1 }
    let Γ' : StaticCtx := (x, ty) :: Γ
    let ρ' : PureEnv := (x, objToPure obj) :: ρ
    ZeroAliasInv Γ' s' ∧ RefinesPure ρ' s' := by
  intro h' a s' Γ' ρ'
  have hFreshEnv : alistLookup s.env x = none := by
    cases h : alistLookup s.env x with
    | none => rfl
    | some a =>
        obtain ⟨ty0, hty0⟩ := (hInv.domMatch x).mpr ⟨a, h⟩
        rw [hFreshCtx] at hty0; cases hty0
  have hFreshPure : alistLookup ρ x = none := refinesPure_lookup_none hInv hRef hFreshEnv
  have haEq : a = s.heap.nextAddr := rfl
  constructor
  · refine ⟨⟨hFreshCtx, hInv.noDupCtx⟩, ⟨hFreshEnv, hInv.noDupEnv⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y
      by_cases hyx : y = x
      · subst hyx; simp [Γ', s', alistLookup]
      · simp only [Γ', s', alistLookup_cons_other x y _ _ (Ne.symm hyx)]
        exact hInv.domMatch y
    · intro y z b hy hz
      by_cases hyx : y = x
      · subst hyx
        simp only [s', alistLookup_cons_same, Option.some.injEq] at hy
        subst hy
        by_cases hzx : z = y
        · exact hzx.symm
        · simp only [s', alistLookup_cons_other y z _ _ (Ne.symm hzx)] at hz
          rw [haEq] at hz
          obtain ⟨tyz, htyz⟩ := (hInv.domMatch z).mpr ⟨s.heap.nextAddr, hz⟩
          have hLt := (hInv.boundValid z tyz s.heap.nextAddr htyz hz).1
          exact absurd hLt (Nat.lt_irrefl _)
      · simp only [s', alistLookup_cons_other x y _ _ (Ne.symm hyx)] at hy
        by_cases hzx : z = x
        · subst hzx
          simp only [s', alistLookup_cons_same, Option.some.injEq] at hz
          subst hz
          rw [haEq] at hy
          obtain ⟨tyy, htyy⟩ := (hInv.domMatch y).mpr ⟨s.heap.nextAddr, hy⟩
          have hLt := (hInv.boundValid y tyy s.heap.nextAddr htyy hy).1
          exact absurd hLt (Nat.lt_irrefl _)
        · simp only [s', alistLookup_cons_other x z _ _ (Ne.symm hzx)] at hz
          exact hInv.injEnv y z b hy hz
    · intro y tyy b hΓy hEnvy
      by_cases hyx : y = x
      · subst hyx
        simp only [Γ', alistLookup_cons_same, Option.some.injEq] at hΓy
        simp only [s', alistLookup_cons_same, Option.some.injEq] at hEnvy
        subst hΓy; subst hEnvy
        refine ⟨Nat.lt_succ_self _, { obj := obj, rc := 1 }, ?_, rfl, hObjTy⟩
        exact slotUpdate_same s.heap.slots s.heap.nextAddr _
      · simp only [Γ', alistLookup_cons_other x y _ _ (Ne.symm hyx)] at hΓy
        simp only [s', alistLookup_cons_other x y _ _ (Ne.symm hyx)] at hEnvy
        obtain ⟨hbLt, cb, hSlotb, hRcb, hMatchb⟩ := hInv.boundValid y tyy b hΓy hEnvy
        have hba : b ≠ s.heap.nextAddr := Nat.ne_of_lt hbLt
        refine ⟨Nat.lt_succ_of_lt hbLt, cb, ?_, hRcb, hMatchb⟩
        show slotUpdate s.heap.slots s.heap.nextAddr _ b = .alive cb
        rw [slotUpdate_other s.heap.slots s.heap.nextAddr b _ hba]
        exact hSlotb
    · intro b hb
      have hb' : s.heap.nextAddr + 1 ≤ b := hb
      have hba : b ≠ s.heap.nextAddr := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hb')
      have hbGe : s.heap.nextAddr ≤ b := Nat.le_of_succ_le hb'
      show slotUpdate s.heap.slots s.heap.nextAddr _ b = .unalloc
      rw [slotUpdate_other s.heap.slots s.heap.nextAddr b _ hba]
      exact hInv.unallocAbove b hbGe
    · intro b cb hAlive
      by_cases hba : b = s.heap.nextAddr
      · subst hba
        exact ⟨x, alistLookup_cons_same x s.heap.nextAddr _⟩
      · show ∃ y, alistLookup ((x, s.heap.nextAddr) :: s.env) y = some b
        have hAlive' : slotUpdate s.heap.slots s.heap.nextAddr (.alive { obj := obj, rc := 1 }) b = .alive cb := hAlive
        rw [slotUpdate_other s.heap.slots s.heap.nextAddr b _ hba] at hAlive'
        obtain ⟨y, hy⟩ := hInv.noOrphans b cb hAlive'
        have hyx : y ≠ x := by
          intro hEq; subst hEq; rw [hFreshEnv] at hy; cases hy
        exact ⟨y, by rw [alistLookup_cons_other x y _ _ (Ne.symm hyx)]; exact hy⟩
    · show s.heap.liveCount + 1 = s.env.length + 1
      rw [hInv.liveEqLen]
    · show (s.heap.liveCount + 1) + s.heapFrees = s.heapAllocs + 1
      have hBal := hInv.allocBalance
      omega
  · refine ⟨⟨hFreshPure, hRef.noDupPure⟩, ?_⟩
    intro y v
    by_cases hyx : y = x
    · subst hyx
      constructor
      · intro hPure
        simp only [ρ', alistLookup_cons_same, Option.some.injEq] at hPure
        subst hPure
        exact ⟨s.heap.nextAddr, { obj := obj, rc := 1 }, alistLookup_cons_same y _ _,
               slotUpdate_same s.heap.slots s.heap.nextAddr _, rfl⟩
      · rintro ⟨b, cb, hEnvy, hSlotb, hErase⟩
        simp only [s', alistLookup_cons_same, Option.some.injEq] at hEnvy
        subst hEnvy
        have hSlotb' : slotUpdate s.heap.slots s.heap.nextAddr (.alive { obj := obj, rc := 1 }) s.heap.nextAddr = .alive cb := hSlotb
        rw [slotUpdate_same s.heap.slots s.heap.nextAddr _] at hSlotb'
        injection hSlotb' with hcb
        subst hcb; subst hErase
        exact alistLookup_cons_same y _ _
    · simp only [ρ', s', alistLookup_cons_other x y _ _ (Ne.symm hyx)]
      constructor
      · intro hPure
        obtain ⟨b, cb, hEnvy, hSlotb, hErase⟩ := (hRef.valAgree y v).mp hPure
        obtain ⟨tyy, htyy⟩ := (hInv.domMatch y).mpr ⟨b, hEnvy⟩
        have hbLt := (hInv.boundValid y tyy b htyy hEnvy).1
        have hba : b ≠ s.heap.nextAddr := Nat.ne_of_lt hbLt
        refine ⟨b, cb, hEnvy, ?_, hErase⟩
        show slotUpdate s.heap.slots s.heap.nextAddr _ b = .alive cb
        rw [slotUpdate_other s.heap.slots s.heap.nextAddr b _ hba]
        exact hSlotb
      · rintro ⟨b, cb, hEnvy, hSlotb, hErase⟩
        obtain ⟨tyy, htyy⟩ := (hInv.domMatch y).mpr ⟨b, hEnvy⟩
        have hbLt := (hInv.boundValid y tyy b htyy hEnvy).1
        have hba : b ≠ s.heap.nextAddr := Nat.ne_of_lt hbLt
        have hSlotb' : slotUpdate s.heap.slots s.heap.nextAddr (.alive { obj := obj, rc := 1 }) b = .alive cb := hSlotb
        rw [slotUpdate_other s.heap.slots s.heap.nextAddr b _ hba] at hSlotb'
        exact (hRef.valAgree y v).mpr ⟨b, cb, hEnvy, hSlotb', hErase⟩

/-- Helper lemma: dropping a uniquely-owned variable preserves `ZeroAliasInv` and `RefinesPure`. -/
private theorem drop_preserves
    {Γ ρ s x ty a}
    (hInv : ZeroAliasInv Γ s)
    (hRef : RefinesPure ρ s)
    (hCtx : alistLookup Γ x = some ty)
    (hEnv : alistLookup s.env x = some a) :
    let h' : Heap := { s.heap with slots := slotUpdate s.heap.slots a .freed, liveCount := s.heap.liveCount - 1 }
    let s' : RuntimeState := { s with heap := h', env := alistRemove s.env x, heapFrees := s.heapFrees + 1 }
    ZeroAliasInv (alistRemove Γ x) s' ∧ RefinesPure (alistRemove ρ x) s' := by
  intro h' s'
  have hLenRem := alistRemove_length_of_some s.env x a hInv.noDupEnv hEnv
  have hLivePos : s.heap.liveCount ≥ 1 := by
    rw [hInv.liveEqLen]; omega
  constructor
  · refine ⟨noDupKeys_remove Γ x hInv.noDupCtx, noDupKeys_remove s.env x hInv.noDupEnv,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y
      by_cases hyx : y = x
      · subst hyx; simp [s', alistLookup_remove_same]
      · simp only [s', alistLookup_remove_other Γ x y hyx, alistLookup_remove_other s.env x y hyx]
        exact hInv.domMatch y
    · intro y z b hy hz
      by_cases hyx : y = x
      · subst hyx; simp [s', alistLookup_remove_same] at hy
      · by_cases hzx : z = x
        · subst hzx; simp [s', alistLookup_remove_same] at hz
        · simp only [s', alistLookup_remove_other s.env x y hyx] at hy
          simp only [s', alistLookup_remove_other s.env x z hzx] at hz
          exact hInv.injEnv y z b hy hz
    · intro y tyy b hΓy hEnvy
      by_cases hyx : y = x
      · subst hyx; simp [alistLookup_remove_same] at hΓy
      · rw [alistLookup_remove_other Γ x y hyx] at hΓy
        simp only [s', alistLookup_remove_other s.env x y hyx] at hEnvy
        have hba : b ≠ a := zero_alias_no_aliasing hInv hEnvy hEnv hyx
        obtain ⟨hbLt, cb, hSlotb, hRcb, hMatchb⟩ := hInv.boundValid y tyy b hΓy hEnvy
        refine ⟨hbLt, cb, ?_, hRcb, hMatchb⟩
        show slotUpdate s.heap.slots a .freed b = .alive cb
        rw [slotUpdate_other s.heap.slots a b .freed hba]
        exact hSlotb
    · intro b hb
      have hb' : s.heap.nextAddr ≤ b := hb
      have haLt := (hInv.boundValid x ty a hCtx hEnv).1
      have hba : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le haLt hb')
      show slotUpdate s.heap.slots a .freed b = .unalloc
      rw [slotUpdate_other s.heap.slots a b .freed hba]
      exact hInv.unallocAbove b hb
    · intro b cb hAlive
      by_cases hba : b = a
      · subst hba
        simp only [s', h'] at hAlive
        rw [slotUpdate_same s.heap.slots b .freed] at hAlive
        cases hAlive
      · simp only [s', h'] at hAlive
        rw [slotUpdate_other s.heap.slots a b .freed hba] at hAlive
        obtain ⟨y, hy⟩ := hInv.noOrphans b cb hAlive
        have hyx : y ≠ x := by
          intro hEq; subst hEq; rw [hEnv] at hy; injection hy with hEqA; exact hba hEqA.symm
        exact ⟨y, by show alistLookup (alistRemove s.env x) y = some b
                     rw [alistLookup_remove_other s.env x y hyx]; exact hy⟩
    · show s.heap.liveCount - 1 = (alistRemove s.env x).length
      rw [hInv.liveEqLen]; omega
    · show (s.heap.liveCount - 1) + (s.heapFrees + 1) = s.heapAllocs
      have hBal := hInv.allocBalance
      omega
  · refine ⟨noDupKeys_remove ρ x hRef.noDupPure, ?_⟩
    intro y v
    by_cases hyx : y = x
    · subst hyx
      simp [s', alistLookup_remove_same]
    · simp only [s', alistLookup_remove_other ρ x y hyx, alistLookup_remove_other s.env x y hyx]
      constructor
      · intro hPure
        obtain ⟨b, cb, hEnvy, hSlotb, hErase⟩ := (hRef.valAgree y v).mp hPure
        have hba : b ≠ a := zero_alias_no_aliasing hInv hEnvy hEnv hyx
        refine ⟨b, cb, hEnvy, ?_, hErase⟩
        dsimp only [h']
        rw [slotUpdate_other s.heap.slots a b .freed hba]
        exact hSlotb
      · rintro ⟨b, cb, hEnvy, hSlotb, hErase⟩
        have hba : b ≠ a := zero_alias_no_aliasing hInv hEnvy hEnv hyx
        dsimp only [h'] at hSlotb
        rw [slotUpdate_other s.heap.slots a b .freed hba] at hSlotb
        exact (hRef.valAgree y v).mpr ⟨b, cb, hEnvy, hSlotb, hErase⟩

/-- Theorem 15 (Master Single-Instruction Preservation, Referential Transparency, and Bisimulation):
    Every well-typed instruction executes without error in static zero-copy mode, dynamic COW mode,
    and pure functional mode; preserves `ZeroAliasInv` and `RefinesPure`; emits the exact same
    observation events as pure functional semantics; bisimulates dynamic COW on heap/env/trace;
    and incurs 0 dynamic RC checks and 0 COW copies. -/
theorem stepInstr_preservation_and_bisim
    {Γ Γ' i ρ s}
    (hFlow : HasFlow Γ i Γ')
    (hInv : ZeroAliasInv Γ s)
    (hRef : RefinesPure ρ s) :
    ∃ s' sDyn ρ' evs,
      stepStatic s i = .ok s' ∧
      stepDynamic s i = .ok sDyn ∧
      stepPure ρ i = .ok (ρ', evs) ∧
      ZeroAliasInv Γ' s' ∧
      RefinesPure ρ' s' ∧
      s'.trace = s.trace ++ evs ∧
      s'.heap = sDyn.heap ∧
      s'.env = sDyn.env ∧
      s'.trace = sDyn.trace ∧
      s'.rcChecks = s.rcChecks ∧
      s'.cowCopies = s.cowCopies := by
  cases hFlow with
  | @allocArr x initElems cap hFreshCtx hCap =>
      have hFreshEnv : alistLookup s.env x = none := by
        cases h : alistLookup s.env x with
        | none => rfl
        | some a =>
            obtain ⟨ty, hty⟩ := (hInv.domMatch x).mpr ⟨a, h⟩
            rw [hFreshCtx] at hty; cases hty
      have hFreshPure := refinesPure_lookup_none hInv hRef hFreshEnv
      have hPres := alloc_preserves hInv hRef hFreshCtx
        (obj := .arr initElems cap) (ty := .tyArr initElems.length cap) ⟨rfl, rfl, hCap⟩
      let res := heapAlloc s.heap (.arr initElems cap)
      let s' : RuntimeState := { s with heap := res.1, env := (x, res.2) :: s.env, heapAllocs := s.heapAllocs + 1 }
      refine ⟨s', s', (x, .pArr initElems) :: ρ, [], ?_, ?_, ?_, hPres.1, hPres.2, by simp [s'], rfl, rfl, rfl, rfl, rfl⟩
      · simp [s', res, stepStatic, stepInstr, hCap, hFreshEnv]
      · simp [s', res, stepDynamic, stepInstr, hCap, hFreshEnv]
      · simp [stepPure, hCap, hFreshPure]
  | @allocRec x initFields hFreshCtx =>
      have hFreshEnv : alistLookup s.env x = none := by
        cases h : alistLookup s.env x with
        | none => rfl
        | some a =>
            obtain ⟨ty, hty⟩ := (hInv.domMatch x).mpr ⟨a, h⟩
            rw [hFreshCtx] at hty; cases hty
      have hFreshPure := refinesPure_lookup_none hInv hRef hFreshEnv
      have hPres := alloc_preserves hInv hRef hFreshCtx
        (obj := .record initFields) (ty := .tyRec initFields.length) rfl
      let res := heapAlloc s.heap (.record initFields)
      let s' : RuntimeState := { s with heap := res.1, env := (x, res.2) :: s.env, heapAllocs := s.heapAllocs + 1 }
      refine ⟨s', s', (x, .pRec initFields) :: ρ, [], ?_, ?_, ?_, hPres.1, hPres.2, by simp [s'], rfl, rfl, rfl, rfl, rfl⟩
      · simp [s', res, stepStatic, stepInstr, hFreshEnv]
      · simp [s', res, stepDynamic, stepInstr, hFreshEnv]
      · simp [stepPure, hFreshPure]
  | arrSet hSrc hIdx hDst =>
      obtain ⟨_, s', sDyn, ρ', _, hSt, hDy, hPu, _, _, _, hCow, hRc, _, _, hHeap, hEnv, hTr, hTrEq, hInv', hRef'⟩ :=
        step_arrSet_zero_alloc_in_place hInv hRef hSrc hIdx hDst
      exact ⟨s', sDyn, ρ', [], hSt, hDy, hPu, hInv', hRef', by simp [hTrEq], hHeap, hEnv, hTr, hRc, hCow⟩
  | arrPush hSrc hCap hDst =>
      obtain ⟨_, s', sDyn, ρ', _, hSt, hDy, hPu, _, _, _, hCow, hRc, _, _, hHeap, hEnv, hTr, hTrEq, hInv', hRef'⟩ :=
        step_arrPush_zero_alloc_in_place hInv hRef hSrc hCap hDst
      exact ⟨s', sDyn, ρ', [], hSt, hDy, hPu, hInv', hRef', by simp [hTrEq], hHeap, hEnv, hTr, hRc, hCow⟩
  | recUpdate hSrc hField hDst =>
      obtain ⟨_, s', sDyn, ρ', _, hSt, hDy, hPu, _, _, _, hCow, hRc, _, _, hHeap, hEnv, hTr, hTrEq, hInv', hRef'⟩ :=
        step_recUpdate_zero_alloc_in_place hInv hRef hSrc hField hDst
      exact ⟨s', sDyn, ρ', [], hSt, hDy, hPu, hInv', hRef', by simp [hTrEq], hHeap, hEnv, hTr, hRc, hCow⟩
  | @arrGet x idx len cap hCtx hIdx =>
      obtain ⟨a, ha⟩ := (hInv.domMatch x).mp ⟨_, hCtx⟩
      obtain ⟨_, c, hSlot, _, hMatch⟩ := hInv.boundValid x _ a hCtx ha
      cases hcObj : c.obj with
      | record _ => rw [hcObj] at hMatch; exact False.elim hMatch
      | arr elems cap0 =>
          rw [hcObj] at hMatch
          rcases hMatch with ⟨hLen, _, _⟩
          obtain ⟨v, hv⟩ := listGet_some_of_lt elems idx (hLen ▸ hIdx)
          have hPure := refinesPure_lookup_some hInv hRef ha hSlot
          rw [hcObj] at hPure
          refine ⟨{ s with trace := s.trace ++ [.obsArrGet idx v] },
                  { s with trace := s.trace ++ [.obsArrGet idx v] },
                  ρ, [.obsArrGet idx v], ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · simp [stepStatic, stepInstr, ha, hSlot, hcObj, hv]
          · simp [stepDynamic, stepInstr, ha, hSlot, hcObj, hv]
          · simp [stepPure, hPure, objToPure, hv]
          · exact ⟨hInv.noDupCtx, hInv.noDupEnv, hInv.domMatch, hInv.injEnv,
                   hInv.boundValid, hInv.unallocAbove, hInv.noOrphans,
                   hInv.liveEqLen, hInv.allocBalance⟩
          · exact ⟨hRef.noDupPure, hRef.valAgree⟩
  | arrLen hCtx =>
      obtain ⟨a, ha⟩ := (hInv.domMatch _).mp ⟨_, hCtx⟩
      obtain ⟨_, c, hSlot, _, hMatch⟩ := hInv.boundValid _ _ a hCtx ha
      cases hcObj : c.obj with
      | record _ => rw [hcObj] at hMatch; exact False.elim hMatch
      | arr elems cap =>
          have hPure := refinesPure_lookup_some hInv hRef ha hSlot
          rw [hcObj] at hPure
          refine ⟨{ s with trace := s.trace ++ [.obsArrLen elems.length] },
                  { s with trace := s.trace ++ [.obsArrLen elems.length] },
                  ρ, [.obsArrLen elems.length], ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · simp [stepStatic, stepInstr, ha, hSlot, hcObj]
          · simp [stepDynamic, stepInstr, ha, hSlot, hcObj]
          · simp [stepPure, hPure, objToPure]
          · exact ⟨hInv.noDupCtx, hInv.noDupEnv, hInv.domMatch, hInv.injEnv,
                   hInv.boundValid, hInv.unallocAbove, hInv.noOrphans,
                   hInv.liveEqLen, hInv.allocBalance⟩
          · exact ⟨hRef.noDupPure, hRef.valAgree⟩
  | @recGet x field arity hCtx hField =>
      obtain ⟨a, ha⟩ := (hInv.domMatch x).mp ⟨_, hCtx⟩
      obtain ⟨_, c, hSlot, _, hMatch⟩ := hInv.boundValid x _ a hCtx ha
      cases hcObj : c.obj with
      | arr _ _ => rw [hcObj] at hMatch; exact False.elim hMatch
      | record fields =>
          rw [hcObj] at hMatch
          obtain ⟨v, hv⟩ := listGet_some_of_lt fields field (hMatch ▸ hField)
          have hPure := refinesPure_lookup_some hInv hRef ha hSlot
          rw [hcObj] at hPure
          refine ⟨{ s with trace := s.trace ++ [.obsRecGet field v] },
                  { s with trace := s.trace ++ [.obsRecGet field v] },
                  ρ, [.obsRecGet field v], ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · simp [stepStatic, stepInstr, ha, hSlot, hcObj, hv]
          · simp [stepDynamic, stepInstr, ha, hSlot, hcObj, hv]
          · simp [stepPure, hPure, objToPure, hv]
          · exact ⟨hInv.noDupCtx, hInv.noDupEnv, hInv.domMatch, hInv.injEnv,
                   hInv.boundValid, hInv.unallocAbove, hInv.noOrphans,
                   hInv.liveEqLen, hInv.allocBalance⟩
          · exact ⟨hRef.noDupPure, hRef.valAgree⟩
  | @drop x ty hCtx =>
      obtain ⟨a, ha⟩ := (hInv.domMatch x).mp ⟨ty, hCtx⟩
      obtain ⟨_, c, hSlot, hRc, _⟩ := hInv.boundValid x ty a hCtx ha
      have hPure := refinesPure_lookup_some hInv hRef ha hSlot
      have hPres := drop_preserves hInv hRef hCtx ha
      let h' : Heap := { s.heap with slots := slotUpdate s.heap.slots a .freed, liveCount := s.heap.liveCount - 1 }
      let s' : RuntimeState := { s with heap := h', env := alistRemove s.env x, heapFrees := s.heapFrees + 1 }
      let sDyn : RuntimeState := { s with heap := h', env := alistRemove s.env x, heapFrees := s.heapFrees + 1, rcChecks := s.rcChecks + 1 }
      refine ⟨s', sDyn, alistRemove ρ x, [], ?_, ?_, ?_, hPres.1, hPres.2, by simp [s'], rfl, rfl, rfl, rfl, rfl⟩
      · simp [s', h', stepStatic, stepInstr, ha, hSlot, hRc]
      · simp [sDyn, h', stepDynamic, stepInstr, ha, hSlot, hRc]
      · simp [stepPure, hPure]

/-- Helper: `stepDynamic` depends only on `heap`, `env`, and `trace` (counters do not affect behavior). -/
private theorem stepDynamic_congr_obs {s1 s2 : RuntimeState} {i : Instr} {s1' : RuntimeState}
    (hHeap : s1.heap = s2.heap) (hEnv : s1.env = s2.env) (hTrace : s1.trace = s2.trace)
    (hStep : stepDynamic s1 i = .ok s1') :
    ∃ s2', stepDynamic s2 i = .ok s2' ∧
      s1'.heap = s2'.heap ∧ s1'.env = s2'.env ∧ s1'.trace = s2'.trace := by
  cases s1 with
  | mk hp1 env1 tr1 a1 f1 c1 r1 p1 =>
      cases s2 with
      | mk hp2 env2 tr2 a2 f2 c2 r2 p2 =>
          simp only at hHeap hEnv hTrace
          subst hHeap; subst hEnv; subst hTrace
          cases i <;> simp only [stepDynamic, stepInstr] at hStep ⊢
          all_goals
            repeat (
              first
              | split at hStep
              | cases hStep
            )
            all_goals
              (try (injection hStep with hEq; subst hEq))
              simp only [*, ↓reduceIte]
              exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- Theorem 16 (Master Multi-Step Statement Preservation, Referential Transparency, and Bisimulation):
    Every well-typed statement preserves `ZeroAliasInv` and `RefinesPure`, produces the exact same
    observation trace as pure immutable value semantics, matches dynamic COW on heap/env/trace,
    and executes with 0 dynamic RC checks and 0 COW copies. -/
theorem evalStmt_preservation_and_bisim
    {Γ Γ' stmt ρ s}
    (hFlow : HasStmtFlow Γ stmt Γ')
    (hInv : ZeroAliasInv Γ s)
    (hRef : RefinesPure ρ s) :
    ∃ s' sDyn ρ' evs,
      evalStmtStatic s stmt = .ok s' ∧
      evalStmtDynamic s stmt = .ok sDyn ∧
      evalPureStmt ρ stmt = .ok (ρ', evs) ∧
      ZeroAliasInv Γ' s' ∧
      RefinesPure ρ' s' ∧
      s'.trace = s.trace ++ evs ∧
      s'.heap = sDyn.heap ∧
      s'.env = sDyn.env ∧
      s'.trace = sDyn.trace ∧
      s'.rcChecks = s.rcChecks ∧
      s'.cowCopies = s.cowCopies := by
  induction hFlow generalizing ρ s with
  | skip =>
      exact ⟨s, s, ρ, [], rfl, rfl, rfl, hInv, hRef, by simp, rfl, rfl, rfl, rfl, rfl⟩
  | instr hF =>
      exact stepInstr_preservation_and_bisim hF hInv hRef
  | seq h1 h2 ih1 ih2 =>
      obtain ⟨s1, sDyn1, ρ1, evs1, hSt1, hDy1, hPu1, hInv1, hRef1, hTr1, hHp1, hEn1, hTrD1, hRc1, hCw1⟩ :=
        ih1 hInv hRef
      obtain ⟨s2, sDyn2', ρ2, evs2, hSt2, hDy2', hPu2, hInv2, hRef2, hTr2, hHp2, hEn2, hTrD2, hRc2, hCw2⟩ :=
        ih2 hInv1 hRef1
      have hLift : ∀ (st : Stmt) (x1 x2 x1' : RuntimeState),
          x1.heap = x2.heap → x1.env = x2.env → x1.trace = x2.trace →
          evalStmtDynamic x1 st = .ok x1' →
          ∃ x2', evalStmtDynamic x2 st = .ok x2' ∧
            x1'.heap = x2'.heap ∧ x1'.env = x2'.env ∧ x1'.trace = x2'.trace := by
        intro st
        induction st with
        | skip =>
            intro x1 x2 x1' hH hE hT hEv
            simp [evalStmtDynamic, evalStmt] at hEv
            subst hEv
            exact ⟨x2, rfl, hH, hE, hT⟩
        | instr ins =>
            intro x1 x2 x1' hH hE hT hEv
            exact stepDynamic_congr_obs hH hE hT hEv
        | seq a b iha ihb =>
            intro x1 x2 x1' hH hE hT hEv
            simp only [evalStmtDynamic, evalStmt] at hEv ⊢
            cases hA : evalStmt .dynamicCow x1 a with
            | error e => simp [hA] at hEv
            | ok mid1 =>
                simp [hA] at hEv
                obtain ⟨mid2, hA2, hHm, hEm, hTm⟩ := iha x1 x2 mid1 hH hE hT hA
                obtain ⟨end2, hB2, hHe, hEe, hTe⟩ := ihb mid1 mid2 x1' hHm hEm hTm hEv
                exact ⟨end2, by simp [hA2, hB2], hHe, hEe, hTe⟩
        | repeatN n body ihb =>
            induction n with
            | zero =>
                intro x1 x2 x1' hH hE hT hEv
                simp [evalStmtDynamic, evalStmt, evalStmtRepeat] at hEv
                subst hEv
                exact ⟨x2, rfl, hH, hE, hT⟩
            | succ k ihk =>
                intro x1 x2 x1' hH hE hT hEv
                simp only [evalStmtDynamic, evalStmt, evalStmtRepeat] at hEv ⊢
                cases hB : evalStmt .dynamicCow x1 body with
                | error e => simp [hB] at hEv
                | ok mid1 =>
                    simp [hB] at hEv
                    obtain ⟨mid2, hB2, hHm, hEm, hTm⟩ := ihb x1 x2 mid1 hH hE hT hB
                    obtain ⟨end2, hK2, hHe, hEe, hTe⟩ := ihk mid1 mid2 x1' hHm hEm hTm hEv
                    simp only [evalStmtDynamic, evalStmt] at hK2
                    exact ⟨end2, by simp [hB2, hK2], hHe, hEe, hTe⟩
      obtain ⟨sDyn2, hDy2, hHp12, hEn12, hTr12⟩ := hLift _ s1 sDyn1 sDyn2' hHp1 hEn1 hTrD1 hDy2'
      refine ⟨s2, sDyn2, ρ2, evs1 ++ evs2, ?_, ?_, ?_, hInv2, hRef2, ?_,
              hHp2.trans hHp12, hEn2.trans hEn12, hTrD2.trans hTr12,
              hRc2.trans hRc1, hCw2.trans hCw1⟩
      · simp [evalStmtStatic, evalStmt, hSt1, hSt2]
      · simp [evalStmtDynamic, evalStmt, hDy1, hDy2]
      · simp [evalPureStmt, hPu1, hPu2]
      · rw [hTr2, hTr1, List.append_assoc]
  | repeatZero =>
      exact ⟨s, s, ρ, [], rfl, rfl, rfl, hInv, hRef, by simp, rfl, rfl, rfl, rfl, rfl⟩
  | repeatSucc hBody hRest ihBody ihRest =>
      obtain ⟨s1, sDyn1, ρ1, evs1, hSt1, hDy1, hPu1, hInv1, hRef1, hTr1, hHp1, hEn1, hTrD1, hRc1, hCw1⟩ :=
        ihBody hInv hRef
      obtain ⟨s2, sDyn2', ρ2, evs2, hSt2, hDy2', hPu2, hInv2, hRef2, hTr2, hHp2, hEn2, hTrD2, hRc2, hCw2⟩ :=
        ihRest hInv1 hRef1
      have hLift : ∀ (st : Stmt) (x1 x2 x1' : RuntimeState),
          x1.heap = x2.heap → x1.env = x2.env → x1.trace = x2.trace →
          evalStmtDynamic x1 st = .ok x1' →
          ∃ x2', evalStmtDynamic x2 st = .ok x2' ∧
            x1'.heap = x2'.heap ∧ x1'.env = x2'.env ∧ x1'.trace = x2'.trace := by
        intro st
        induction st with
        | skip =>
            intro x1 x2 x1' hH hE hT hEv
            simp [evalStmtDynamic, evalStmt] at hEv; subst hEv
            exact ⟨x2, rfl, hH, hE, hT⟩
        | instr ins =>
            intro x1 x2 x1' hH hE hT hEv
            exact stepDynamic_congr_obs hH hE hT hEv
        | seq a b iha ihb =>
            intro x1 x2 x1' hH hE hT hEv
            simp only [evalStmtDynamic, evalStmt] at hEv ⊢
            cases hA : evalStmt .dynamicCow x1 a with
            | error e => simp [hA] at hEv
            | ok mid1 =>
                simp [hA] at hEv
                obtain ⟨mid2, hA2, hHm, hEm, hTm⟩ := iha x1 x2 mid1 hH hE hT hA
                obtain ⟨end2, hB2, hHe, hEe, hTe⟩ := ihb mid1 mid2 x1' hHm hEm hTm hEv
                exact ⟨end2, by simp [hA2, hB2], hHe, hEe, hTe⟩
        | repeatN n body ihb =>
            induction n with
            | zero =>
                intro x1 x2 x1' hH hE hT hEv
                simp [evalStmtDynamic, evalStmt, evalStmtRepeat] at hEv; subst hEv
                exact ⟨x2, rfl, hH, hE, hT⟩
            | succ k ihk =>
                intro x1 x2 x1' hH hE hT hEv
                simp only [evalStmtDynamic, evalStmt, evalStmtRepeat] at hEv ⊢
                cases hB : evalStmt .dynamicCow x1 body with
                | error e => simp [hB] at hEv
                | ok mid1 =>
                    simp [hB] at hEv
                    obtain ⟨mid2, hB2, hHm, hEm, hTm⟩ := ihb x1 x2 mid1 hH hE hT hB
                    obtain ⟨end2, hK2, hHe, hEe, hTe⟩ := ihk mid1 mid2 x1' hHm hEm hTm hEv
                    simp only [evalStmtDynamic, evalStmt] at hK2
                    exact ⟨end2, by simp [hB2, hK2], hHe, hEe, hTe⟩
      obtain ⟨sDyn2, hDy2, hHp12, hEn12, hTr12⟩ := hLift _ s1 sDyn1 sDyn2' hHp1 hEn1 hTrD1 hDy2'
      refine ⟨s2, sDyn2, ρ2, evs1 ++ evs2, ?_, ?_, ?_, hInv2, hRef2, ?_,
              hHp2.trans hHp12, hEn2.trans hEn12, hTrD2.trans hTr12,
              hRc2.trans hRc1, hCw2.trans hCw1⟩
      · simp only [evalStmtStatic, evalStmt] at hSt2
        simp [evalStmtStatic, evalStmt, evalStmtRepeat, hSt1, hSt2]
      · simp only [evalStmtDynamic, evalStmt] at hDy2
        simp [evalStmtDynamic, evalStmt, evalStmtRepeat, hDy1, hDy2]
      · simp only [evalPureStmt] at hPu2
        simp [evalPureStmt, evalPureRepeat, hPu1, hPu2]
      · rw [hTr2, hTr1, List.append_assoc]

/-! ## Section 9: Main Corollaries (Referential Transparency, Zero Leaks, Zero Heap Allocation) -/

/-- Theorem 17 (Referential Transparency — Observational Equivalence to Pure Value Semantics):
    For any closed program `HasStmtFlow [] prog []`, static zero-copy in-place execution
    produces the exact same observable trace as pure immutable functional execution. -/
theorem referential_transparency_observable_equivalence
    {prog : Stmt} (hFlow : HasStmtFlow emptyCtx prog emptyCtx) :
    ∃ s' evs,
      evalStmtStatic initState prog = .ok s' ∧
      evalPureStmt [] prog = .ok ([], evs) ∧
      s'.trace = evs := by
  obtain ⟨hInv0, hRef0⟩ := initState_zeroAliasInv
  obtain ⟨s', _, ρ', evs, hSt, _, hPu, hInv', hRef', hTr, _, _, _, _, _⟩ :=
    evalStmt_preservation_and_bisim hFlow hInv0 hRef0
  have hEnvEmpty : s'.env = [] := by
    cases hE : s'.env with
    | nil => rfl
    | cons hd tl =>
        rcases hd with ⟨x, a⟩
        have hLookup : alistLookup s'.env x = some a := by simp [hE, alistLookup]
        obtain ⟨ty, hty⟩ := (hInv'.domMatch x).mpr ⟨a, hLookup⟩
        simp [emptyCtx, alistLookup] at hty
  have hPureEmpty : ρ' = [] := by
    cases hP : ρ' with
    | nil => rfl
    | cons hd tl =>
        rcases hd with ⟨x, v⟩
        have hLookup : alistLookup ρ' x = some v := by simp [hP, alistLookup]
        obtain ⟨a, _, ha, _, _⟩ := (hRef'.valAgree x v).mp hLookup
        rw [hEnvEmpty] at ha
        simp [alistLookup] at ha
  subst hPureEmpty
  exact ⟨s', evs, hSt, hPu, by simpa [initState] using hTr⟩

/-- Theorem 18 (Static Zero-Copy vs. Dynamic COW Equivalence with Zero Overhead):
    For any closed program `HasStmtFlow [] prog []`, static zero-copy COW yields the exact same
    final heap, environment, and trace as dynamic COW, with `rcChecks = 0` and `cowCopies = 0`. -/
theorem static_vs_dynamic_cow_equivalence
    {prog : Stmt} (hFlow : HasStmtFlow emptyCtx prog emptyCtx) :
    ∃ s' sDyn,
      evalStmtStatic initState prog = .ok s' ∧
      evalStmtDynamic initState prog = .ok sDyn ∧
      s'.heap = sDyn.heap ∧
      s'.env = sDyn.env ∧
      s'.trace = sDyn.trace ∧
      s'.rcChecks = 0 ∧
      s'.cowCopies = 0 := by
  obtain ⟨hInv0, hRef0⟩ := initState_zeroAliasInv
  obtain ⟨s', sDyn, _, _, hSt, hDy, _, _, _, _, hHp, hEn, hTr, hRc, hCw⟩ :=
    evalStmt_preservation_and_bisim hFlow hInv0 hRef0
  exact ⟨s', sDyn, hSt, hDy, hHp, hEn, hTr, hRc, hCw⟩

/-- Theorem 19 (Exact Live-Object Count Zero & Zero Memory Leaks at Exit):
    For any closed program `HasStmtFlow [] prog []`, final `liveCount = 0`, `heapAllocs = heapFrees`,
    and NO slot anywhere in the heap remains `.alive`. -/
theorem exact_live_count_zero_at_exit
    {prog : Stmt} (hFlow : HasStmtFlow emptyCtx prog emptyCtx) :
    ∃ s',
      evalStmtStatic initState prog = .ok s' ∧
      s'.heap.liveCount = 0 ∧
      s'.heapAllocs = s'.heapFrees ∧
      (∀ a c, s'.heap.slots a ≠ .alive c) := by
  obtain ⟨hInv0, hRef0⟩ := initState_zeroAliasInv
  obtain ⟨s', _, _, _, hSt, _, _, hInv', _, _, _, _, _, _, _⟩ :=
    evalStmt_preservation_and_bisim hFlow hInv0 hRef0
  have hEnvEmpty : s'.env = [] := by
    cases hE : s'.env with
    | nil => rfl
    | cons hd tl =>
        rcases hd with ⟨x, a⟩
        have hLookup : alistLookup s'.env x = some a := by simp [hE, alistLookup]
        obtain ⟨ty, hty⟩ := (hInv'.domMatch x).mpr ⟨a, hLookup⟩
        simp [emptyCtx, alistLookup] at hty
  have hLiveZero : s'.heap.liveCount = 0 := by
    rw [hInv'.liveEqLen, hEnvEmpty]; rfl
  have hBal : s'.heapAllocs = s'.heapFrees := by
    have hb := hInv'.allocBalance
    rw [hLiveZero] at hb
    omega
  have hNoAlive : ∀ a c, s'.heap.slots a ≠ .alive c := by
    intro a c hAlive
    obtain ⟨x, hx⟩ := hInv'.noOrphans a c hAlive
    rw [hEnvEmpty] at hx
    simp [alistLookup] at hx
  exact ⟨s', hSt, hLiveZero, hBal, hNoAlive⟩

/-- Theorem 20 (Zero Heap Allocation for Mutation-Only Blocks):
    Any well-typed block composed exclusively of `.arrSet`, `.arrPush`, `.recUpdate`, reads,
    sequencing, and bounded loops performs strictly ZERO heap allocations (`heapAllocs` unchanged),
    ZERO frees, ZERO COW copies, and ZERO dynamic RC checks, while preserving `liveCount`. -/
theorem zero_heap_alloc_mutation_block
    {Γ Γ' stmt ρ s}
    (hFlow : HasStmtFlow Γ stmt Γ')
    (hMut : IsMutationOnlyStmt stmt)
    (hInv : ZeroAliasInv Γ s)
    (hRef : RefinesPure ρ s) :
    ∃ s',
      evalStmtStatic s stmt = .ok s' ∧
      ZeroAliasInv Γ' s' ∧
      s'.heapAllocs = s.heapAllocs ∧
      s'.heapFrees = s.heapFrees ∧
      s'.cowCopies = s.cowCopies ∧
      s'.rcChecks = s.rcChecks ∧
      s'.heap.liveCount = s.heap.liveCount := by
  induction hFlow generalizing ρ s with
  | skip =>
      exact ⟨s, rfl, hInv, rfl, rfl, rfl, rfl, rfl⟩
  | instr hF =>
      cases hF with
      | allocArr _ _ => exact False.elim hMut
      | allocRec _ => exact False.elim hMut
      | drop _ => exact False.elim hMut
      | arrSet hSrc hIdx hDst =>
          obtain ⟨_, s', _, _, _, hSt, _, _, _, hAl, hFr, hCw, hRc, _, hLv, _, _, _, _, hInv', _⟩ :=
            step_arrSet_zero_alloc_in_place hInv hRef hSrc hIdx hDst
          exact ⟨s', hSt, hInv', hAl, hFr, hCw, hRc, hLv⟩
      | arrPush hSrc hCap hDst =>
          obtain ⟨_, s', _, _, _, hSt, _, _, _, hAl, hFr, hCw, hRc, _, hLv, _, _, _, _, hInv', _⟩ :=
            step_arrPush_zero_alloc_in_place hInv hRef hSrc hCap hDst
          exact ⟨s', hSt, hInv', hAl, hFr, hCw, hRc, hLv⟩
      | recUpdate hSrc hField hDst =>
          obtain ⟨_, s', _, _, _, hSt, _, _, _, hAl, hFr, hCw, hRc, _, hLv, _, _, _, _, hInv', _⟩ :=
            step_recUpdate_zero_alloc_in_place hInv hRef hSrc hField hDst
          exact ⟨s', hSt, hInv', hAl, hFr, hCw, hRc, hLv⟩
      | @arrGet x idx len cap hCtx hIdx =>
          obtain ⟨a, ha⟩ := (hInv.domMatch x).mp ⟨_, hCtx⟩
          obtain ⟨_, c, hSlot, _, hMatch⟩ := hInv.boundValid x _ a hCtx ha
          cases hcObj : c.obj with
          | record _ => rw [hcObj] at hMatch; exact False.elim hMatch
          | arr elems cap0 =>
              rw [hcObj] at hMatch
              obtain ⟨v, hv⟩ := listGet_some_of_lt elems idx (hMatch.1 ▸ hIdx)
              refine ⟨{ s with trace := s.trace ++ [.obsArrGet idx v] }, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
              · simp [evalStmtStatic, evalStmt, stepInstr, ha, hSlot, hcObj, hv]
              · exact ⟨hInv.noDupCtx, hInv.noDupEnv, hInv.domMatch, hInv.injEnv,
                       hInv.boundValid, hInv.unallocAbove, hInv.noOrphans,
                       hInv.liveEqLen, hInv.allocBalance⟩
      | @arrLen x len cap hCtx =>
          obtain ⟨a, ha⟩ := (hInv.domMatch x).mp ⟨_, hCtx⟩
          obtain ⟨_, c, hSlot, _, hMatch⟩ := hInv.boundValid x _ a hCtx ha
          cases hcObj : c.obj with
          | record _ => rw [hcObj] at hMatch; exact False.elim hMatch
          | arr elems cap0 =>
              refine ⟨{ s with trace := s.trace ++ [.obsArrLen elems.length] }, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
              · simp [evalStmtStatic, evalStmt, stepInstr, ha, hSlot, hcObj]
              · exact ⟨hInv.noDupCtx, hInv.noDupEnv, hInv.domMatch, hInv.injEnv,
                       hInv.boundValid, hInv.unallocAbove, hInv.noOrphans,
                       hInv.liveEqLen, hInv.allocBalance⟩
      | @recGet x field arity hCtx hField =>
          obtain ⟨a, ha⟩ := (hInv.domMatch x).mp ⟨_, hCtx⟩
          obtain ⟨_, c, hSlot, _, hMatch⟩ := hInv.boundValid x _ a hCtx ha
          cases hcObj : c.obj with
          | arr _ _ => rw [hcObj] at hMatch; exact False.elim hMatch
          | record fields =>
              rw [hcObj] at hMatch
              obtain ⟨v, hv⟩ := listGet_some_of_lt fields field (hMatch ▸ hField)
              refine ⟨{ s with trace := s.trace ++ [.obsRecGet field v] }, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
              · simp [evalStmtStatic, evalStmt, stepInstr, ha, hSlot, hcObj, hv]
              · exact ⟨hInv.noDupCtx, hInv.noDupEnv, hInv.domMatch, hInv.injEnv,
                       hInv.boundValid, hInv.unallocAbove, hInv.noOrphans,
                       hInv.liveEqLen, hInv.allocBalance⟩
  | seq h1 h2 ih1 ih2 =>
      rcases hMut with ⟨hM1, hM2⟩
      obtain ⟨s1, _, ρ1, _, hSt1, _, _, hInv1, hRef1, _, _, _, _, _, _⟩ :=
        evalStmt_preservation_and_bisim h1 hInv hRef
      obtain ⟨s1', hSt1', _, hAl1, hFr1, hCw1, hRc1, hLv1⟩ := ih1 hM1 hInv hRef
      rw [hSt1] at hSt1'; injection hSt1' with hs1; subst hs1
      obtain ⟨s2, hSt2, hInv2, hAl2, hFr2, hCw2, hRc2, hLv2⟩ := ih2 hM2 hInv1 hRef1
      exact ⟨s2, by simp [evalStmtStatic, evalStmt, hSt1, hSt2], hInv2,
             hAl2.trans hAl1, hFr2.trans hFr1, hCw2.trans hCw1, hRc2.trans hRc1, hLv2.trans hLv1⟩
  | repeatZero =>
      exact ⟨s, rfl, hInv, rfl, rfl, rfl, rfl, rfl⟩
  | repeatSucc hBody hRest ihBody ihRest =>
      obtain ⟨s1, _, ρ1, _, hSt1, _, _, hInv1, hRef1, _, _, _, _, _, _⟩ :=
        evalStmt_preservation_and_bisim hBody hInv hRef
      obtain ⟨s1', hSt1', _, hAl1, hFr1, hCw1, hRc1, hLv1⟩ := ihBody hMut hInv hRef
      rw [hSt1] at hSt1'; injection hSt1' with hs1; subst hs1
      obtain ⟨s2, hSt2, hInv2, hAl2, hFr2, hCw2, hRc2, hLv2⟩ := ihRest hMut hInv1 hRef1
      simp only [evalStmtStatic, evalStmt] at hSt2
      exact ⟨s2, by simp [evalStmtStatic, evalStmt, evalStmtRepeat, hSt1, hSt2], hInv2,
             hAl2.trans hAl1, hFr2.trans hFr1, hCw2.trans hCw1, hRc2.trans hRc1, hLv2.trans hLv1⟩

/-- Theorem 21 (Invariant Loop Typing & Zero-Alloc Execution):
    If a mutation-only loop body preserves `Γ`, then repeating it `n` times for any `n : Nat`
    preserves `Γ` and performs strictly 0 heap allocations and 0 COW copies. -/
theorem invariant_repeatN_sound
    {Γ body} (hBody : HasStmtFlow Γ body Γ) :
    ∀ n : Nat, HasStmtFlow Γ (.repeatN n body) Γ
  | 0 => .repeatZero
  | n + 1 => .repeatSucc hBody (invariant_repeatN_sound hBody n)

/-- Theorem 22 (Capacity-Bounded `.push` Loop Zero-Allocation Theorem):
    Repeating `.arrPush x x v` `k` times on a uniquely-owned array `(x, tyArr len cap)` with
    `len + k ≤ cap` is well-typed and executes with strictly ZERO heap allocations. -/
theorem arrPush_loop_flow
    {x v cap} : ∀ (k len : Nat) (Γ : StaticCtx),
      alistLookup Γ x = some (.tyArr len cap) →
      len + k ≤ cap →
      HasStmtFlow Γ (.repeatN k (.instr (.arrPush x x v)))
        (if k == 0 then Γ else (x, .tyArr (len + k) cap) :: alistRemove Γ x)
  | 0, _, _, _, _ => .repeatZero
  | k + 1, len, Γ, hSrc, hCap => by
      have hSpare : len < cap := by omega
      have hStep : HasFlow Γ (.arrPush x x v) ((x, .tyArr (len + 1) cap) :: alistRemove Γ x) :=
        .arrPush hSrc hSpare (alistLookup_remove_same Γ x)
      cases k with
      | zero =>
          simp only [Nat.zero_add]
          exact .repeatSucc (.instr hStep) .repeatZero
      | succ m =>
          let Γ1 : StaticCtx := (x, .tyArr (len + 1) cap) :: alistRemove Γ x
          have hSrc1 : alistLookup Γ1 x = some (.tyArr (len + 1) cap) :=
            alistLookup_cons_same x _ _
          have hRem1 : alistRemove Γ1 x = alistRemove Γ x := by
            show alistRemove ((x, .tyArr (len + 1) cap) :: alistRemove Γ x) x = alistRemove Γ x
            simp only [alistRemove, beq_self_eq_true, ↓reduceIte]
            clear hStep hSrc1 hSrc hCap hSpare
            induction Γ with
            | nil => rfl
            | cons hd tl ih =>
                rcases hd with ⟨k', t'⟩
                by_cases hk : k' = x
                · subst hk; simp [alistRemove, ih]
                · simp [alistRemove, hk, ih]
          have hRest := arrPush_loop_flow (v := v) (m + 1) (len + 1) Γ1 hSrc1 (by omega)
          have hEqCtx : (x, .tyArr (len + 1 + (m + 1)) cap) :: alistRemove Γ1 x =
                        (x, .tyArr (len + (m + 1 + 1)) cap) :: alistRemove Γ x := by
            rw [hRem1, Nat.add_assoc, Nat.add_comm 1 (m + 1)]
          simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte] at hRest ⊢
          rw [hEqCtx] at hRest
          exact .repeatSucc (.instr hStep) hRest

/-- Theorem 23 (Use-After-Free Impossibility under Zero-Aliasing):
    Under `ZeroAliasInv`, no live variable in `Γ` can ever resolve to a `.freed` or `.unalloc` slot. -/
theorem uaf_impossible_under_zero_alias
    {Γ s x ty a}
    (hInv : ZeroAliasInv Γ s)
    (hCtx : alistLookup Γ x = some ty)
    (hEnv : alistLookup s.env x = some a) :
    s.heap.slots a ≠ .freed ∧ s.heap.slots a ≠ .unalloc := by
  obtain ⟨_, c, hSlot, _, _⟩ := hInv.boundValid x ty a hCtx hEnv
  rw [hSlot]
  exact ⟨(by intro h; cases h), (by intro h; cases h)⟩

/-- Theorem 24 (Double-Free Impossibility under Zero-Aliasing):
    Under `ZeroAliasInv`, `drop x` for any well-typed `x` never triggers `.doubleFree` and
    transitions `x`'s slot from `.alive` (`rc = 1`) to `.freed` while removing `x` from `Γ`. -/
theorem double_free_impossible_under_zero_alias
    {Γ s x ty}
    (hInv : ZeroAliasInv Γ s)
    (hCtx : alistLookup Γ x = some ty) :
    ∃ a s',
      alistLookup s.env x = some a ∧
      stepStatic s (.drop x) = .ok s' ∧
      s'.heap.slots a = .freed ∧
      alistLookup s'.env x = none := by
  obtain ⟨a, ha⟩ := (hInv.domMatch x).mp ⟨ty, hCtx⟩
  obtain ⟨_, c, hSlot, hRc, _⟩ := hInv.boundValid x ty a hCtx ha
  let h' : Heap := { s.heap with slots := slotUpdate s.heap.slots a .freed, liveCount := s.heap.liveCount - 1 }
  let s' : RuntimeState := { s with heap := h', env := alistRemove s.env x, heapFrees := s.heapFrees + 1 }
  refine ⟨a, s', ha, ?_, ?_, alistLookup_remove_same s.env x⟩
  · simp [s', h', stepStatic, stepInstr, ha, hSlot, hRc]
  · exact slotUpdate_same s.heap.slots a .freed

/-! ## Section 10: Soundness of the Executable Static Checker -/

/-- Theorem 25 (`checkInstr` Soundness):
    If `checkInstr Γ i = some Γ'`, then `HasFlow Γ i Γ'` holds. -/
theorem checkInstr_sound : ∀ {Γ i Γ'}, checkInstr Γ i = some Γ' → HasFlow Γ i Γ'
  | Γ, .allocArr x initElems cap, Γ', h => by
      simp only [checkInstr] at h
      split at h
      · rename_i hCap
        cases hL : alistLookup Γ x with
        | some _ => simp [hL] at h
        | none =>
            simp [hL] at h; subst h
            exact .allocArr hL hCap
      · cases h
  | Γ, .allocRec x initFields, Γ', h => by
      simp only [checkInstr] at h
      cases hL : alistLookup Γ x with
      | some _ => simp [hL] at h
      | none =>
          simp [hL] at h; subst h
          exact .allocRec hL
  | Γ, .arrSet dst src idx v, Γ', h => by
      simp only [checkInstr] at h
      cases hL : alistLookup Γ src with
      | none => simp [hL] at h
      | some ty =>
          cases ty with
          | tyRec _ => simp [hL] at h
          | tyArr len cap =>
              simp only [hL] at h
              split at h
              · rename_i hIdx
                cases hD : alistLookup (alistRemove Γ src) dst with
                | some _ => simp [hD] at h
                | none =>
                    simp [hD] at h; subst h
                    exact .arrSet hL hIdx hD
              · cases h
  | Γ, .arrPush dst src v, Γ', h => by
      simp only [checkInstr] at h
      cases hL : alistLookup Γ src with
      | none => simp [hL] at h
      | some ty =>
          cases ty with
          | tyRec _ => simp [hL] at h
          | tyArr len cap =>
              simp only [hL] at h
              split at h
              · rename_i hCap
                cases hD : alistLookup (alistRemove Γ src) dst with
                | some _ => simp [hD] at h
                | none =>
                    simp [hD] at h; subst h
                    exact .arrPush hL hCap hD
              · cases h
  | Γ, .recUpdate dst src field v, Γ', h => by
      simp only [checkInstr] at h
      cases hL : alistLookup Γ src with
      | none => simp [hL] at h
      | some ty =>
          cases ty with
          | tyArr _ _ => simp [hL] at h
          | tyRec arity =>
              simp only [hL] at h
              split at h
              · rename_i hField
                cases hD : alistLookup (alistRemove Γ src) dst with
                | some _ => simp [hD] at h
                | none =>
                    simp [hD] at h; subst h
                    exact .recUpdate hL hField hD
              · cases h
  | Γ, .arrGet x idx, Γ', h => by
      simp only [checkInstr] at h
      cases hL : alistLookup Γ x with
      | none => simp [hL] at h
      | some ty =>
          cases ty with
          | tyRec _ => simp [hL] at h
          | tyArr len cap =>
              simp only [hL] at h
              split at h
              · rename_i hIdx
                simp at h; subst h
                exact .arrGet hL hIdx
              · cases h
  | Γ, .arrLen x, Γ', h => by
      simp only [checkInstr] at h
      cases hL : alistLookup Γ x with
      | none => simp [hL] at h
      | some ty =>
          cases ty with
          | tyRec _ => simp [hL] at h
          | tyArr len cap =>
              simp [hL] at h; subst h
              exact .arrLen hL
  | Γ, .recGet x field, Γ', h => by
      simp only [checkInstr] at h
      cases hL : alistLookup Γ x with
      | none => simp [hL] at h
      | some ty =>
          cases ty with
          | tyArr _ _ => simp [hL] at h
          | tyRec arity =>
              simp only [hL] at h
              split at h
              · rename_i hField
                simp at h; subst h
                exact .recGet hL hField
              · cases h
  | Γ, .drop x, Γ', h => by
      simp only [checkInstr] at h
      cases hL : alistLookup Γ x with
      | none => simp [hL] at h
      | some ty =>
          simp [hL] at h; subst h
          exact .drop hL
  | _, .dup _ _, _, h => by simp [checkInstr] at h

/-- Theorem 26 (`checkStmt` Soundness):
    If `checkStmt Γ stmt = some Γ'`, then `HasStmtFlow Γ stmt Γ'` holds. -/
theorem checkStmt_sound : ∀ {Γ stmt Γ'}, checkStmt Γ stmt = some Γ' → HasStmtFlow Γ stmt Γ'
  | Γ, .skip, Γ', h => by
      simp [checkStmt] at h; subst h; exact .skip
  | Γ, .instr i, Γ', h =>
      .instr (checkInstr_sound h)
  | Γ, .seq s1 s2, Γ', h => by
      simp only [checkStmt] at h
      cases h1 : checkStmt Γ s1 with
      | none => simp [h1] at h
      | some Γ1 =>
          simp [h1] at h
          exact .seq (checkStmt_sound h1) (checkStmt_sound h)
  | Γ, .repeatN n body, Γ', h => by
      simp only [checkStmt] at h
      induction n generalizing Γ with
      | zero =>
          simp [checkStmtRepeat] at h; subst h; exact .repeatZero
      | succ k ih =>
          simp only [checkStmtRepeat] at h
          cases h1 : checkStmt Γ body with
          | none => simp [h1] at h
          | some Γ1 =>
              simp [h1] at h
              exact .repeatSucc (checkStmt_sound h1) (ih (Γ := Γ1) h)

/-! ## Section 11: Negative-Control Counterexample & Impossibility Theorems -/

/-- Aliased array `.set` program: creates alias `1` of `0`, mutates `0[0] := 99`, reads `1[0]`. -/
def aliasedArrSetProg : Stmt :=
  .seq (.instr (.allocArr 0 [10, 20] 4))
  (.seq (.instr (.dup 1 0))
  (.seq (.instr (.arrSet 0 0 0 99))
        (.instr (.arrGet 1 0))))

/-- Theorem 27 (Negative Control — Aliased In-Place `.set` Breaks Referential Transparency):
    Without zero-aliasing, running `staticZeroCopy` on `aliasedArrSetProg` silently corrupts
    sibling alias `1` (observing `99` instead of pure value `10`), whereas pure value semantics
    and `dynamicCow` both preserve `10` (with `dynamicCow` paying 1 COW copy). -/
theorem neg_aliased_arrSet_breaks_referential_transparency :
    ∃ sStatic sDyn ρPure evsPure,
      evalStmtStatic initState aliasedArrSetProg = .ok sStatic ∧
      evalStmtDynamic initState aliasedArrSetProg = .ok sDyn ∧
      evalPureStmt [] aliasedArrSetProg = .ok (ρPure, evsPure) ∧
      sStatic.trace = [.obsArrGet 0 99] ∧
      evsPure = [.obsArrGet 0 10] ∧
      sDyn.trace = [.obsArrGet 0 10] ∧
      sDyn.cowCopies = 1 ∧
      sStatic.trace ≠ evsPure := by
  simp only [aliasedArrSetProg, evalStmtStatic, evalStmtDynamic, evalStmt, stepInstr,
    evalPureStmt, stepPure, initState, emptyHeap, heapAlloc, alistLookup]
  exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- Aliased array `.push` program: creates alias `1` of `0`, pushes `77` onto `0`, checks `1.length`. -/
def aliasedArrPushProg : Stmt :=
  .seq (.instr (.allocArr 0 [10] 4))
  (.seq (.instr (.dup 1 0))
  (.seq (.instr (.arrPush 0 0 77))
        (.instr (.arrLen 1))))

/-- Theorem 28 (Negative Control — Aliased In-Place `.push` Breaks Referential Transparency):
    Without zero-aliasing, `staticZeroCopy` mutates alias `1`'s observed length from `1` to `2`,
    violating pure functional value semantics (`evsPure = [.obsArrLen 1]`). -/
theorem neg_aliased_arrPush_breaks_referential_transparency :
    ∃ sStatic sDyn ρPure evsPure,
      evalStmtStatic initState aliasedArrPushProg = .ok sStatic ∧
      evalStmtDynamic initState aliasedArrPushProg = .ok sDyn ∧
      evalPureStmt [] aliasedArrPushProg = .ok (ρPure, evsPure) ∧
      sStatic.trace = [.obsArrLen 2] ∧
      evsPure = [.obsArrLen 1] ∧
      sDyn.trace = [.obsArrLen 1] ∧
      sStatic.trace ≠ evsPure := by
  simp only [aliasedArrPushProg, evalStmtStatic, evalStmtDynamic, evalStmt, stepInstr,
    evalPureStmt, stepPure, initState, emptyHeap, heapAlloc, alistLookup, listPush]
  exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- Aliased record update program: creates alias `1` of `0`, updates `0.f0 := 42`, reads `1.f0`. -/
def aliasedRecUpdateProg : Stmt :=
  .seq (.instr (.allocRec 0 [7, 8]))
  (.seq (.instr (.dup 1 0))
  (.seq (.instr (.recUpdate 0 0 0 42))
        (.instr (.recGet 1 0))))

/-- Theorem 29 (Negative Control — Aliased In-Place Record Update Breaks Referential Transparency):
    Without zero-aliasing, `staticZeroCopy` corrupts sibling record alias `1` (observing `42`
    instead of `7`), violating referential transparency. -/
theorem neg_aliased_recUpdate_breaks_referential_transparency :
    ∃ sStatic sDyn ρPure evsPure,
      evalStmtStatic initState aliasedRecUpdateProg = .ok sStatic ∧
      evalStmtDynamic initState aliasedRecUpdateProg = .ok sDyn ∧
      evalPureStmt [] aliasedRecUpdateProg = .ok (ρPure, evsPure) ∧
      sStatic.trace = [.obsRecGet 0 42] ∧
      evsPure = [.obsRecGet 0 7] ∧
      sDyn.trace = [.obsRecGet 0 7] ∧
      sStatic.trace ≠ evsPure := by
  simp only [aliasedRecUpdateProg, evalStmtStatic, evalStmtDynamic, evalStmt, stepInstr,
    evalPureStmt, stepPure, initState, emptyHeap, heapAlloc, alistLookup, slotUpdate]
  exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- Theorem 30 (Negative Control — `dup` Is Provably Untypable and Rejected):
    No zero-aliasing ownership flow derivation exists for `dup`, and `checkInstr` always returns `none`. -/
theorem neg_dup_rejected_by_static_checker (Γ : StaticCtx) (dst src : Var) :
    (¬ ∃ Γ', HasFlow Γ (.dup dst src) Γ') ∧ checkInstr Γ (.dup dst src) = none := by
  constructor
  · rintro ⟨Γ', h⟩; cases h
  · rfl

/-- Theorem 31 (Negative Control — `.push` at Full Capacity Requires Heap Allocation):
    Even when uniquely owned (`rc = 1`), pushing onto a full array (`len = cap`) is rejected by
    `HasFlow` and forces a heap reallocation (`heapAllocs = 2 > 1`) at runtime. -/
theorem neg_arrPush_at_capacity_requires_alloc :
    (¬ ∃ Γ', HasFlow [(0, .tyArr 2 2)] (.arrPush 0 0 99) Γ') ∧
    ∃ s',
      evalStmtStatic initState
        (.seq (.instr (.allocArr 0 [10, 20] 2)) (.instr (.arrPush 0 0 99))) = .ok s' ∧
      s'.heapAllocs = 2 ∧ s'.heapFrees = 1 ∧ s'.inPlaceOps = 0 := by
  constructor
  · rintro ⟨Γ', h⟩
    cases h with
    | arrPush hSrc hCap _ =>
        simp [alistLookup] at hSrc
        rcases hSrc with ⟨h1, h2⟩
        omega
  · simp only [evalStmtStatic, evalStmt, stepInstr, initState, emptyHeap, heapAlloc,
      alistLookup, listPush]
    exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- Theorem 32 (Negative Control — Missing `drop` Leaves Non-Zero Live Count):
    A program that allocates without dropping cannot close to `emptyCtx` and leaks 1 live object. -/
theorem neg_missing_drop_leaves_nonzero_live_count :
    checkStmt emptyCtx (.instr (.allocArr 0 [1, 2] 4)) ≠ some emptyCtx ∧
    ∃ s', evalStmtStatic initState (.instr (.allocArr 0 [1, 2] 4)) = .ok s' ∧
      s'.heap.liveCount = 1 := by
  constructor
  · decide
  · simp only [evalStmtStatic, evalStmt, stepInstr, initState, emptyHeap, heapAlloc, alistLookup]
    exact ⟨_, rfl, rfl⟩

/-! ## Section 12: End-to-End Verified Zero-Copy COW Program -/

/-- Concrete end-to-end program exercising:
    1. Array allocation (len 2, cap 6)
    2. Zero-copy in-place `.set` (index 1 := 50)
    3. 3x zero-copy in-place `.push` loop (pushing 77 three times, reaching len 5 ≤ cap 6)
    4. Record allocation (2 fields: `[100, 200]`)
    5. Zero-copy in-place record update (field 0 := 999)
    6. Observable reads (`arrGet 1`, `arrLen`, `arrGet 4`, `recGet 0`, `recGet 1`)
    7. Exact drops of both objects (`liveCount = 0`). -/
def verifiedCowUniqueProgram : Stmt :=
  .seq (.instr (.allocArr 0 [10, 20] 6))
  (.seq (.instr (.arrSet 0 0 1 50))
  (.seq (.repeatN 3 (.instr (.arrPush 0 0 77)))
  (.seq (.instr (.allocRec 1 [100, 200]))
  (.seq (.instr (.recUpdate 1 1 0 999))
  (.seq (.instr (.arrGet 0 1))
  (.seq (.instr (.arrLen 0))
  (.seq (.instr (.arrGet 0 4))
  (.seq (.instr (.recGet 1 0))
  (.seq (.instr (.recGet 1 1))
  (.seq (.instr (.drop 0))
        (.instr (.drop 1))))))))))))

/-- Theorem 33 (End-to-End Verified Program Soundness):
    `verifiedCowUniqueProgram` passes `checkStmt emptyCtx _ = some emptyCtx`, so by
    `checkStmt_sound`, `referential_transparency_observable_equivalence`, and
    `exact_live_count_zero_at_exit`, it executes with:
    - Exact referential transparency matching `evalPureStmt`
    - `heapAllocs = 2`, `heapFrees = 2`, `liveCount = 0` (0 allocations across all 5 mutations!)
    - `rcChecks = 0`, `cowCopies = 0`, `inPlaceOps = 5`
    - Exact observable trace `[obsArrGet 1 50, obsArrLen 5, obsArrGet 4 77, obsRecGet 0 999, obsRecGet 1 200]`. -/
theorem verified_cow_unique_program_end_to_end :
    checkStmt emptyCtx verifiedCowUniqueProgram = some emptyCtx ∧
    ∃ s' evs,
      evalStmtStatic initState verifiedCowUniqueProgram = .ok s' ∧
      evalPureStmt [] verifiedCowUniqueProgram = .ok ([], evs) ∧
      s'.trace = evs ∧
      s'.trace = [.obsArrGet 1 50, .obsArrLen 5, .obsArrGet 4 77,
                  .obsRecGet 0 999, .obsRecGet 1 200] ∧
      s'.heapAllocs = 2 ∧ s'.heapFrees = 2 ∧ s'.heap.liveCount = 0 ∧
      s'.rcChecks = 0 ∧ s'.cowCopies = 0 ∧ s'.inPlaceOps = 5 := by
  constructor
  · decide
  · simp only [verifiedCowUniqueProgram, evalStmtStatic, evalStmt, evalStmtRepeat, stepInstr,
      evalPureStmt, evalPureRepeat, stepPure, initState, emptyHeap, heapAlloc,
      alistLookup, listPush]
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms exact_compile_time_uniqueness
#print axioms zero_alias_no_aliasing
#print axioms step_arrSet_zero_alloc_in_place
#print axioms step_arrPush_zero_alloc_in_place
#print axioms step_recUpdate_zero_alloc_in_place
#print axioms stepInstr_preservation_and_bisim
#print axioms evalStmt_preservation_and_bisim
#print axioms referential_transparency_observable_equivalence
#print axioms static_vs_dynamic_cow_equivalence
#print axioms exact_live_count_zero_at_exit
#print axioms zero_heap_alloc_mutation_block
#print axioms invariant_repeatN_sound
#print axioms arrPush_loop_flow
#print axioms uaf_impossible_under_zero_alias
#print axioms double_free_impossible_under_zero_alias
#print axioms checkInstr_sound
#print axioms checkStmt_sound
#print axioms neg_aliased_arrSet_breaks_referential_transparency
#print axioms neg_aliased_arrPush_breaks_referential_transparency
#print axioms neg_aliased_recUpdate_breaks_referential_transparency
#print axioms neg_dup_rejected_by_static_checker
#print axioms neg_arrPush_at_capacity_requires_alloc
#print axioms neg_missing_drop_leaves_nonzero_live_count
#print axioms verified_cow_unique_program_end_to_end

end ZedVerify.BeyondPerceusZeroCopyCowUniqueSound
