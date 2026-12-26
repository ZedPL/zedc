/-
  Wave w74 — Zero-Trust Lean 4.36.0 Formal Soundness Proofs
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Tier2StackStructRcSubfieldOwnershipSound.lean

  Tier-2 Stack-Allocated Struct Subfield Ownership Discipline:
  Formalizes Zed's Tier-2 stack-struct lowering where a non-escaping, uniquely
  owned stack-allocated struct container holds RC-managed heap child fields
  (alongside scalar fields), proving:
    1. ZERO RC header words on the struct container (`containerHeaderWords = 0`,
       saving 1 header word per struct container vs. a Perceus heap container),
    2. ZERO heap allocations and ZERO RC dup/drop ops on the container itself
       (`containerHeapAllocs = 0`, `containerRcOps = 0`),
    3. Exact Perceus refcount balance (`RcBalanced`) for every heap-allocated
       child object across:
         - Struct initialization (`initStackStruct` with scalar, move-child,
           and dup-child initializers of arbitrary arity),
         - Subfield overwrite (`overwriteFieldScalar`, `overwriteFieldMove`,
           `overwriteFieldDup`, including self-overwrite where old and new
           handles alias the same heap object),
         - Subfield extraction and duplication (`moveOutFieldChild`,
           `dupFieldChild`),
         - Explicit struct destruction (`dropStackStruct`) and deterministic
           frame exit (`exitFrame`),
    4. Zero memory leaks and zero dangling pointers at frame exit: every
       non-escaping child heap object reaches `rc = 0, live = false`, while
       every child escaped to a global root retains its exact global refcount,
    5. Constructive negative-control counterexamples proving that omitting
       subfield drops on overwrite, omitting subfield drops on frame exit,
       aliasing a header-free container, or dropping before duping on
       self-overwrite all break Perceus refcount balance or trap with UAF.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/Tier2StackStructRcSubfieldOwnershipSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/Tier2StackStructRcSubfieldOwnershipSound.lean
-/

namespace ZedVerify.Tier2StackStructRcSubfieldOwnershipSound

/-! ## Section 1: Struct Layout, Tier-2 Eligibility Gate & Header-Elision Savings -/

/-- Classification of a struct field in Tier-2 stack-struct analysis. -/
inductive FieldKind where
  | scalarField
  | rcChildField
  deriving DecidableEq, Repr

/-- Ownership and escape profile of a struct container allocation site. -/
structure StructContainerProfile where
  fieldKinds : List FieldKind
  uniqueContainerOwner : Bool
  frameLocalContainer : Bool
  withinStackLimit : Bool
  deriving DecidableEq, Repr

/-- True iff the struct contains at least one RC-managed child field. -/
def StructContainerProfile.hasRcSubfields (p : StructContainerProfile) : Bool :=
  p.fieldKinds.any (fun k => k == .rcChildField)

/-- Placement chosen for the struct container itself. -/
inductive ContainerPlacement where
  | heapContainerRC
  | stackContainerHeaderFree
  deriving DecidableEq, Repr

/-- RC header words required on the struct container (1 for heap, 0 for Tier-2 stack). -/
def containerHeaderWordsOf : ContainerPlacement → Nat
  | .heapContainerRC          => 1
  | .stackContainerHeaderFree => 0

/-- Total words occupied by the struct container (header + fields). -/
def containerTotalWordsOf (pl : ContainerPlacement) (p : StructContainerProfile) : Nat :=
  containerHeaderWordsOf pl + p.fieldKinds.length

/--
  Fail-closed Tier-2 eligibility gate:
  Unlike Tier-1 (which required all fields to be scalars), Tier-2 permits
  arbitrary RC-managed child fields (`hasRcSubfields = true`) on the stack
  as long as the *container itself* is uniquely owned, frame-local, and
  within the stack size limit.
-/
def canStackAllocTier2Container (p : StructContainerProfile) : Bool :=
  p.uniqueContainerOwner && p.frameLocalContainer && p.withinStackLimit

/-- Container placement selector driven by `canStackAllocTier2Container`. -/
def selectContainerPlacement (p : StructContainerProfile) : ContainerPlacement :=
  if canStackAllocTier2Container p then .stackContainerHeaderFree else .heapContainerRC

theorem canStackAllocTier2Container_iff (p : StructContainerProfile) :
    canStackAllocTier2Container p = true ↔
      p.uniqueContainerOwner = true ∧
      p.frameLocalContainer = true ∧
      p.withinStackLimit = true := by
  unfold canStackAllocTier2Container
  simp [Bool.and_eq_true, and_assoc]

theorem tier2_container_header_words_zero (p : StructContainerProfile)
    (h : canStackAllocTier2Container p = true) :
    containerHeaderWordsOf (selectContainerPlacement p) = 0 := by
  simp [selectContainerPlacement, h, containerHeaderWordsOf]

theorem tier2_container_saves_one_header_word (p : StructContainerProfile)
    (h : canStackAllocTier2Container p = true) :
    containerTotalWordsOf (selectContainerPlacement p) p + 1 =
      containerTotalWordsOf .heapContainerRC p := by
  simp [selectContainerPlacement, h, containerTotalWordsOf, containerHeaderWordsOf, Nat.add_comm]

theorem tier2_allows_rc_subfields_with_zero_container_header (p : StructContainerProfile)
    (h : canStackAllocTier2Container p = true) (_hrc : p.hasRcSubfields = true) :
    containerHeaderWordsOf (selectContainerPlacement p) = 0 ∧
    containerTotalWordsOf (selectContainerPlacement p) p = p.fieldKinds.length := by
  simp [selectContainerPlacement, h, containerHeaderWordsOf, containerTotalWordsOf]

/-! ## Section 2: List-Counting & Functional Array Lemmas -/

/-- Sum a `Nat`-valued weight function across a list. -/
def sumMap {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumMap f xs

theorem sumMap_append {α : Type} (f : α → Nat) (xs ys : List α) :
    sumMap f (xs ++ ys) = sumMap f xs + sumMap f ys := by
  induction xs with
  | nil => simp [sumMap]
  | cons x xs ih =>
      simp only [List.cons_append, sumMap, ih]
      omega

theorem sumMap_set {α : Type} (f : α → Nat) (xs : List α) (i : Nat) (v : α)
    (h : i < xs.length) :
    sumMap f (xs.set i v) + f xs[i] = sumMap f xs + f v := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
      cases i with
      | zero =>
          simp only [List.set_cons_zero, sumMap, List.getElem_cons_zero]
          omega
      | succ i' =>
          simp only [List.set_cons_succ, sumMap, List.getElem_cons_succ]
          have h' : i' < xs.length := by simpa using h
          have hih := ih i' h'
          omega

theorem sumMap_ge_getElem {α : Type} (f : α → Nat) (xs : List α) (i : Nat)
    (h : i < xs.length) :
    f xs[i] ≤ sumMap f xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
      cases i with
      | zero =>
          simp only [sumMap, List.getElem_cons_zero]
          omega
      | succ i' =>
          simp only [sumMap, List.getElem_cons_succ]
          have h' : i' < xs.length := by simpa using h
          have hih := ih i' h'
          omega

theorem sumMap_eq_zero_of_all_zero {α : Type} (f : α → Nat) (xs : List α)
    (h : ∀ x, x ∈ xs → f x = 0) :
    sumMap f xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [sumMap]
      have hx : f x = 0 := h x (List.mem_cons_self ..)
      have hxs : sumMap f xs = 0 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      omega

theorem sumMap_replicate_zero {α : Type} (f : α → Nat) (n : Nat) (a : α) (ha : f a = 0) :
    sumMap f (List.replicate n a) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, sumMap, ha, ih]

/-! ## Section 3: Concrete Tier-2 Operational Machine & Exact Refcount Accounting -/

/-- RC-managed heap child object carrying a 1-word Perceus reference count (`rc`). -/
structure HeapObj where
  rc : Nat
  payload : Int
  live : Bool
  deriving DecidableEq, Repr

/-- Value stored inside a subfield of a Tier-2 stack-allocated struct. -/
inductive FieldVal where
  | uninit
  | scalar (v : Int)
  | rcChild (hid : Nat)
  deriving DecidableEq, Repr

/--
  Tier-2 stack-allocated struct slot:
  Structurally carries ZERO RC header words — only its field array and frame-liveness bit.
-/
structure StackStruct where
  fields : List FieldVal
  live : Bool
  deriving DecidableEq, Repr

/-- Value stored in a local frame variable. -/
inductive VarVal where
  | uninit
  | scalar (v : Int)
  | rcChild (hid : Nat)
  | stackStruct (sid : Nat)
  deriving DecidableEq, Repr

/-- Exact resource-accounting counters separating container vs. child RC costs. -/
structure CostMetrics where
  containerHeapAllocs : Nat := 0
  containerStackAllocs : Nat := 0
  containerHeaderWords : Nat := 0
  containerRcOps : Nat := 0
  childHeapAllocs : Nat := 0
  childRcOps : Nat := 0
  deriving DecidableEq, Repr

/-- Concrete Tier-2 machine state for a single activation frame plus shared Perceus heap. -/
structure MachineState where
  vars : List VarVal
  stack : List StackStruct
  heap : List HeapObj
  globals : List Nat
  metrics : CostMetrics
  deriving DecidableEq, Repr

/-- Empty initial state with `numVars` uninitialized local variable slots. -/
def MachineState.init (numVars : Nat) : MachineState :=
  { vars := List.replicate numVars .uninit
    stack := []
    heap := []
    globals := []
    metrics := {} }

/-- Indicator: 1 iff `fv` is a reference to heap child `hid`. -/
def fieldRefCount (hid : Nat) : FieldVal → Nat
  | .rcChild h => if h == hid then 1 else 0
  | _ => 0

/-- Indicator: 1 iff local variable value `vv` is a reference to heap child `hid`. -/
def varRefCount (hid : Nat) : VarVal → Nat
  | .rcChild h => if h == hid then 1 else 0
  | _ => 0

/-- Total references to `hid` held inside a single stack struct (0 if dead). -/
def structRefCount (hid : Nat) (s : StackStruct) : Nat :=
  if s.live then sumMap (fieldRefCount hid) s.fields else 0

/-- Indicator: 1 iff global root `g` equals `hid`. -/
def globalRefCount (hid : Nat) (g : Nat) : Nat :=
  if g == hid then 1 else 0

/-- Total references to `hid` across all local variables. -/
def varsRefs (vs : List VarVal) (hid : Nat) : Nat :=
  sumMap (varRefCount hid) vs

/-- Total references to `hid` across all live Tier-2 stack structs. -/
def stackRefs (ss : List StackStruct) (hid : Nat) : Nat :=
  sumMap (structRefCount hid) ss

/-- Total references to `hid` across all global roots. -/
def globalsRefs (gs : List Nat) (hid : Nat) : Nat :=
  sumMap (globalRefCount hid) gs

/-- Exact total live reference count to heap object `hid` across the entire machine. -/
def totalRefs (st : MachineState) (hid : Nat) : Nat :=
  varsRefs st.vars hid + stackRefs st.stack hid + globalsRefs st.globals hid

/-! ## Section 4: Core Invariants (`RcBalanced`, `ZeroContainerOverhead`, `Tier2Inv`) -/

/--
  Exact Perceus Refcount Balance Invariant:
    1. Every allocated heap object `hid < heap.length` has `obj.rc = totalRefs st hid`
       and `obj.live = true ↔ obj.rc > 0` (exact balance, no leaks, no dangling refs).
    2. Every unallocated heap ID `hid ≥ heap.length` has `totalRefs st hid = 0`.
-/
def RcBalanced (st : MachineState) : Prop :=
  (∀ hid (h : hid < st.heap.length),
    st.heap[hid].rc = totalRefs st hid ∧
    st.heap[hid].live = decide (st.heap[hid].rc > 0)) ∧
  (∀ hid, st.heap.length ≤ hid → totalRefs st hid = 0)

/-- Computable boolean checker for `RcBalanced` (used in constructive witnesses & counterexamples). -/
def checkRcBalancedRange (st : MachineState) : Nat → Bool
  | 0 => true
  | k + 1 =>
      match st.heap[k]? with
      | none => false
      | some obj =>
          (obj.rc == totalRefs st k) &&
          (obj.live == decide (obj.rc > 0)) &&
          checkRcBalancedRange st k

def allFieldHidsBounded (limit : Nat) (fs : List FieldVal) : Bool :=
  fs.all (fun fv => match fv with | .rcChild h => h < limit | _ => true)

def allVarHidsBounded (limit : Nat) (vs : List VarVal) : Bool :=
  vs.all (fun vv => match vv with | .rcChild h => h < limit | _ => true)

def allStackHidsBounded (limit : Nat) (ss : List StackStruct) : Bool :=
  ss.all (fun s => !s.live || allFieldHidsBounded limit s.fields)

def allGlobalHidsBounded (limit : Nat) (gs : List Nat) : Bool :=
  gs.all (fun g => g < limit)

def checkRcBalanced (st : MachineState) : Bool :=
  checkRcBalancedRange st st.heap.length &&
  allVarHidsBounded st.heap.length st.vars &&
  allStackHidsBounded st.heap.length st.stack &&
  allGlobalHidsBounded st.heap.length st.globals

/-- Zero-overhead invariant for Tier-2 stack-allocated struct containers. -/
def ZeroContainerOverhead (m : CostMetrics) : Prop :=
  m.containerHeapAllocs = 0 ∧
  m.containerHeaderWords = 0 ∧
  m.containerRcOps = 0

/-- Combined Tier-2 soundness invariant preserved by every well-formed step. -/
structure Tier2Inv (st : MachineState) : Prop where
  balanced : RcBalanced st
  zeroContainer : ZeroContainerOverhead st.metrics

theorem tier2Inv_init (n : Nat) : Tier2Inv (MachineState.init n) := by
  refine ⟨⟨?_, ?_⟩, ⟨rfl, rfl, rfl⟩⟩
  · intro hid h; simp [MachineState.init] at h
  · intro hid _
    simp only [MachineState.init, totalRefs, varsRefs, stackRefs, globalsRefs, sumMap]
    have hv : sumMap (varRefCount hid) (List.replicate n VarVal.uninit) = 0 :=
      sumMap_replicate_zero (varRefCount hid) n .uninit rfl
    omega

/-- Useful consequence of `RcBalanced`: any positive reference implies `hid < heap.length` and `live ∧ rc > 0`. -/
theorem rcBalanced_pos_ref {st : MachineState} (hbal : RcBalanced st) {hid : Nat}
    (hpos : totalRefs st hid > 0) :
    ∃ (hlt : hid < st.heap.length), st.heap[hid].live = true ∧ st.heap[hid].rc > 0 := by
  by_cases hlt : hid < st.heap.length
  · have ⟨hrc, hlive⟩ := hbal.1 hid hlt
    refine ⟨hlt, ?_, by omega⟩
    rw [hlive]
    have hgt : st.heap[hid].rc > 0 := by omega
    simp [hgt]
  · have hge : st.heap.length ≤ hid := by omega
    have hz := hbal.2 hid hge
    omega

/-! ## Section 5: Atomic Heap RC Primitives & Subfield Drop Epilogue -/

/-- Increment RC of a live heap child object by 1. -/
def dupHeapChild (heap : List HeapObj) (hid : Nat) : Option (List HeapObj) :=
  match heap[hid]? with
  | none => none
  | some obj =>
      if obj.live && obj.rc > 0 then
        some (heap.set hid { obj with rc := obj.rc + 1 })
      else none

/-- Decrement RC of a live heap child object by 1, freeing (`live := false`) at `rc = 0`. -/
def dropHeapChild (heap : List HeapObj) (hid : Nat) : Option (List HeapObj) :=
  match heap[hid]? with
  | none => none
  | some obj =>
      if obj.live && obj.rc > 0 then
        let newRc := obj.rc - 1
        some (heap.set hid { obj with rc := newRc, live := decide (newRc > 0) })
      else none

/-- Drop a single `FieldVal`: drops its RC child if `.rcChild`, no-op for `.scalar`/`.uninit`. -/
def dropFieldVal (heap : List HeapObj) (rcOps : Nat) : FieldVal → Option (List HeapObj × Nat)
  | .rcChild hid =>
      match dropHeapChild heap hid with
      | none => none
      | some heap' => some (heap', rcOps + 1)
  | .scalar _ => some (heap, rcOps)
  | .uninit => some (heap, rcOps)

/-- Deterministic subfield drop epilogue for a list of struct fields. -/
def dropFieldList (heap : List HeapObj) (rcOps : Nat) : List FieldVal → Option (List HeapObj × Nat)
  | [] => some (heap, rcOps)
  | fv :: rest =>
      match dropFieldVal heap rcOps fv with
      | none => none
      | some (heap', rcOps') => dropFieldList heap' rcOps' rest

/-! ## Section 6: Tier-2 Instruction Set & Concrete Operational Semantics -/

/-- Initializer specification for a single field of a Tier-2 stack struct. -/
inductive FieldInit where
  | scalar (v : Int)
  | moveChild (srcVar : Nat)
  | dupChild (srcVar : Nat)
  deriving DecidableEq, Repr

/-- Tier-2 activation-frame instructions covering init, overwrite, extraction, and destruction. -/
inductive Tier2Instr where
  | allocChild (dstVar : Nat) (payload : Int)
  | setScalar (dstVar : Nat) (v : Int)
  | dupLocalChild (dstVar : Nat) (srcVar : Nat)
  | dropLocalChild (srcVar : Nat)
  | escapeChildToGlobal (srcVar : Nat)
  | initStackStruct (dstVar : Nat) (inits : List FieldInit)
  | overwriteFieldScalar (structVar : Nat) (fieldIdx : Nat) (v : Int)
  | overwriteFieldMove (structVar : Nat) (fieldIdx : Nat) (srcVar : Nat)
  | overwriteFieldDup (structVar : Nat) (fieldIdx : Nat) (srcVar : Nat)
  | dupFieldChild (dstVar : Nat) (structVar : Nat) (fieldIdx : Nat)
  | moveOutFieldChild (dstVar : Nat) (structVar : Nat) (fieldIdx : Nat)
  | dropStackStruct (structVar : Nat)
  deriving DecidableEq, Repr

/-- True iff a local variable slot can be bound without leaking an owned RC child. -/
def canBindVar : VarVal → Bool
  | .uninit => true
  | .scalar _ => true
  | .rcChild _ => false
  | .stackStruct _ => false

/-- Append a single initialized field into live stack struct `sid`. -/
def stepAppendField (st : MachineState) (sid : Nat) (fi : FieldInit) : Option MachineState :=
  match st.stack[sid]? with
  | none => none
  | some s =>
      if !s.live then none
      else
        match fi with
        | .scalar v =>
            let s' := { s with fields := s.fields ++ [.scalar v] }
            some { st with stack := st.stack.set sid s' }
        | .moveChild srcVar =>
            match st.vars[srcVar]? with
            | some (.rcChild hid) =>
                let s' := { s with fields := s.fields ++ [.rcChild hid] }
                some { st with
                  vars := st.vars.set srcVar .uninit
                  stack := st.stack.set sid s' }
            | _ => none
        | .dupChild srcVar =>
            match st.vars[srcVar]? with
            | some (.rcChild hid) =>
                match dupHeapChild st.heap hid with
                | none => none
                | some heap' =>
                    let s' := { s with fields := s.fields ++ [.rcChild hid] }
                    let m := st.metrics
                    some { st with
                      stack := st.stack.set sid s'
                      heap := heap'
                      metrics := { m with childRcOps := m.childRcOps + 1 } }
            | _ => none

/-- Sequentially initialize all fields of live stack struct `sid`. -/
def stepInitFields (st : MachineState) (sid : Nat) : List FieldInit → Option MachineState
  | [] => some st
  | fi :: rest =>
      match stepAppendField st sid fi with
      | none => none
      | some st' => stepInitFields st' sid rest

/-- Single-step execution of a Tier-2 instruction. -/
def step (st : MachineState) (ins : Tier2Instr) : Option MachineState :=
  match ins with
  | .allocChild dstVar payload =>
      match st.vars[dstVar]? with
      | some vv =>
          if !canBindVar vv then none
          else
            let hid := st.heap.length
            let obj : HeapObj := { rc := 1, payload := payload, live := true }
            let m := st.metrics
            some { st with
              vars := st.vars.set dstVar (.rcChild hid)
              heap := st.heap ++ [obj]
              metrics := { m with childHeapAllocs := m.childHeapAllocs + 1 } }
      | none => none
  | .setScalar dstVar v =>
      match st.vars[dstVar]? with
      | some vv =>
          if !canBindVar vv then none
          else some { st with vars := st.vars.set dstVar (.scalar v) }
      | none => none
  | .dupLocalChild dstVar srcVar =>
      match st.vars[dstVar]?, st.vars[srcVar]? with
      | some dv, some (.rcChild hid) =>
          if !canBindVar dv then none
          else
            match dupHeapChild st.heap hid with
            | none => none
            | some heap' =>
                let m := st.metrics
                some { st with
                  vars := st.vars.set dstVar (.rcChild hid)
                  heap := heap'
                  metrics := { m with childRcOps := m.childRcOps + 1 } }
      | _, _ => none
  | .dropLocalChild srcVar =>
      match st.vars[srcVar]? with
      | some (.rcChild hid) =>
          match dropHeapChild st.heap hid with
          | none => none
          | some heap' =>
              let m := st.metrics
              some { st with
                vars := st.vars.set srcVar .uninit
                heap := heap'
                metrics := { m with childRcOps := m.childRcOps + 1 } }
      | _ => none
  | .escapeChildToGlobal srcVar =>
      match st.vars[srcVar]? with
      | some (.rcChild hid) =>
          some { st with
            vars := st.vars.set srcVar .uninit
            globals := hid :: st.globals }
      | _ => none
  | .initStackStruct dstVar inits =>
      match st.vars[dstVar]? with
      | some dv =>
          if !canBindVar dv then none
          else
            let sid := st.stack.length
            let emptyStruct : StackStruct := { fields := [], live := true }
            let m := st.metrics
            let st0 : MachineState :=
              { st with
                vars := st.vars.set dstVar (.stackStruct sid)
                stack := st.stack ++ [emptyStruct]
                metrics := { m with containerStackAllocs := m.containerStackAllocs + 1 } }
            stepInitFields st0 sid inits
      | none => none
  | .overwriteFieldScalar structVar fieldIdx v =>
      match st.vars[structVar]? with
      | some (.stackStruct sid) =>
          match st.stack[sid]? with
          | some s =>
              if !s.live then none
              else
                match s.fields[fieldIdx]? with
                | none => none
                | some oldFv =>
                    let s' := { s with fields := s.fields.set fieldIdx (.scalar v) }
                    match dropFieldVal st.heap st.metrics.childRcOps oldFv with
                    | none => none
                    | some (heap', rcOps') =>
                        some { st with
                          stack := st.stack.set sid s'
                          heap := heap'
                          metrics := { st.metrics with childRcOps := rcOps' } }
          | none => none
      | _ => none
  | .overwriteFieldMove structVar fieldIdx srcVar =>
      match st.vars[structVar]?, st.vars[srcVar]? with
      | some (.stackStruct sid), some (.rcChild newHid) =>
          match st.stack[sid]? with
          | some s =>
              if !s.live then none
              else
                match s.fields[fieldIdx]? with
                | none => none
                | some oldFv =>
                    let s' := { s with fields := s.fields.set fieldIdx (.rcChild newHid) }
                    match dropFieldVal st.heap st.metrics.childRcOps oldFv with
                    | none => none
                    | some (heap', rcOps') =>
                        some { st with
                          vars := st.vars.set srcVar .uninit
                          stack := st.stack.set sid s'
                          heap := heap'
                          metrics := { st.metrics with childRcOps := rcOps' } }
          | none => none
      | _, _ => none
  | .overwriteFieldDup structVar fieldIdx srcVar =>
      match st.vars[structVar]?, st.vars[srcVar]? with
      | some (.stackStruct sid), some (.rcChild newHid) =>
          match st.stack[sid]? with
          | some s =>
              if !s.live then none
              else
                match s.fields[fieldIdx]? with
                | none => none
                | some oldFv =>
                    -- Dup new child FIRST, then drop old subfield (safe even when oldHid == newHid).
                    match dupHeapChild st.heap newHid with
                    | none => none
                    | some heap1 =>
                        let rcOps1 := st.metrics.childRcOps + 1
                        let s' := { s with fields := s.fields.set fieldIdx (.rcChild newHid) }
                        match dropFieldVal heap1 rcOps1 oldFv with
                        | none => none
                        | some (heap2, rcOps2) =>
                            some { st with
                              stack := st.stack.set sid s'
                              heap := heap2
                              metrics := { st.metrics with childRcOps := rcOps2 } }
          | none => none
      | _, _ => none
  | .dupFieldChild dstVar structVar fieldIdx =>
      match st.vars[dstVar]?, st.vars[structVar]? with
      | some dv, some (.stackStruct sid) =>
          if !canBindVar dv then none
          else
            match st.stack[sid]? with
            | some s =>
                if !s.live then none
                else
                  match s.fields[fieldIdx]? with
                  | some (.rcChild hid) =>
                      match dupHeapChild st.heap hid with
                      | none => none
                      | some heap' =>
                          let m := st.metrics
                          some { st with
                            vars := st.vars.set dstVar (.rcChild hid)
                            heap := heap'
                            metrics := { m with childRcOps := m.childRcOps + 1 } }
                  | _ => none
            | none => none
      | _, _ => none
  | .moveOutFieldChild dstVar structVar fieldIdx =>
      match st.vars[dstVar]?, st.vars[structVar]? with
      | some dv, some (.stackStruct sid) =>
          if !canBindVar dv then none
          else
            match st.stack[sid]? with
            | some s =>
                if !s.live then none
                else
                  match s.fields[fieldIdx]? with
                  | some (.rcChild hid) =>
                      let s' := { s with fields := s.fields.set fieldIdx .uninit }
                      some { st with
                        vars := st.vars.set dstVar (.rcChild hid)
                        stack := st.stack.set sid s' }
                  | _ => none
            | none => none
      | _, _ => none
  | .dropStackStruct structVar =>
      match st.vars[structVar]? with
      | some (.stackStruct sid) =>
          match st.stack[sid]? with
          | some s =>
              if !s.live then none
              else
                match dropFieldList st.heap st.metrics.childRcOps s.fields with
                | none => none
                | some (heap', rcOps') =>
                    let s' : StackStruct := { fields := [], live := false }
                    some { st with
                      vars := st.vars.set structVar .uninit
                      stack := st.stack.set sid s'
                      heap := heap'
                      metrics := { st.metrics with childRcOps := rcOps' } }
          | none => none
      | _ => none

/-- Multi-step execution of a Tier-2 instruction sequence. -/
def exec (st : MachineState) : List Tier2Instr → Option MachineState
  | [] => some st
  | ins :: rest =>
      match step st ins with
      | none => none
      | some st' => exec st' rest

/--
  Drop all live stack structs in slots `0 .. k-1` by running the deterministic
  subfield drop epilogue on each live struct (zero container RC ops).
-/
def dropStackPrefix (st : MachineState) : Nat → Option MachineState
  | 0 => some st
  | k + 1 =>
      match st.stack[k]? with
      | none => dropStackPrefix st k
      | some s =>
          if !s.live then dropStackPrefix st k
          else
            match dropFieldList st.heap st.metrics.childRcOps s.fields with
            | none => none
            | some (heap', rcOps') =>
                let s' : StackStruct := { fields := [], live := false }
                let st' : MachineState :=
                  { st with
                    stack := st.stack.set k s'
                    heap := heap'
                    metrics := { st.metrics with childRcOps := rcOps' } }
                dropStackPrefix st' k

/-- Drop all remaining local variable slots `0 .. k-1`. -/
def dropVarsPrefix (st : MachineState) : Nat → Option MachineState
  | 0 => some st
  | k + 1 =>
      match st.vars[k]? with
      | none => dropVarsPrefix st k
      | some (.rcChild hid) =>
          match dropHeapChild st.heap hid with
          | none => none
          | some heap' =>
              let st' : MachineState :=
                { st with
                  vars := st.vars.set k .uninit
                  heap := heap'
                  metrics := { st.metrics with childRcOps := st.metrics.childRcOps + 1 } }
              dropVarsPrefix st' k
      | some _ =>
          let st' : MachineState := { st with vars := st.vars.set k .uninit }
          dropVarsPrefix st' k

/--
  Deterministic Tier-2 Frame Exit:
    1. Pop all live stack structs by dropping their RC child subfields (0 container RC ops).
    2. Drop all remaining local RC child variables.
-/
def exitFrame (st : MachineState) : Option MachineState :=
  match dropStackPrefix st st.stack.length with
  | none => none
  | some st1 => dropVarsPrefix st1 st1.vars.length

/-! ## Section 7: Core Refcount-Balance Preservation Lemmas -/

private theorem varRefCount_canBind_zero {vv : VarVal} (h : canBindVar vv = true) (hid : Nat) :
    varRefCount hid vv = 0 := by
  cases vv <;> simp [canBindVar, varRefCount] at h ⊢

private theorem getElem_of_getElem?_eq_some {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) :
    ∃ (hlt : i < xs.length), xs[i]'hlt = a := by
  cases Decidable.em (i < xs.length) with
  | inl hlt =>
      rw [List.getElem?_eq_getElem hlt] at h
      cases h
      exact ⟨hlt, rfl⟩
  | inr hge =>
      rw [List.getElem?_eq_none (by omega)] at h
      cases h

/--
  Generic lemma: if a state transition increases `totalRefs` by `+1` at `target`
  and leaves all other `hid` unchanged, and `dupHeapChild` runs on `target`,
  then `RcBalanced` is preserved.
-/
private theorem rcBalanced_of_dup {st st' : MachineState} {target : Nat}
    (hbal : RcBalanced st)
    (hdup : dupHeapChild st.heap target = some st'.heap)
    (hrefs : ∀ hid, totalRefs st' hid = totalRefs st hid + (if target == hid then 1 else 0)) :
    RcBalanced st' := by
  unfold dupHeapChild at hdup
  cases hget : st.heap[target]? with
  | none => simp [hget] at hdup
  | some obj =>
      rw [hget] at hdup; simp only at hdup
      have ⟨hltT, hobj⟩ := getElem_of_getElem?_eq_some hget
      split at hdup
      · rename_i hlive
        have hheq : st'.heap = st.heap.set target { obj with rc := obj.rc + 1 } := by
          exact (Option.some.inj hdup).symm
        have hlen : st'.heap.length = st.heap.length := by rw [hheq]; simp
        refine ⟨?_, ?_⟩
        · intro hid hlt'
          have hlt : hid < st.heap.length := by omega
          have ⟨hrc0, hlive0⟩ := hbal.1 hid hlt
          have href := hrefs hid
          by_cases hteq : target = hid
          · subst hteq
            have hget' : st'.heap[target]'hlt' = { obj with rc := obj.rc + 1 } := by
              simp [hheq]
            rw [hget']
            simp only [beq_self_eq_true, ↓reduceIte] at href
            have hrcObj : obj.rc = totalRefs st target := by rw [← hobj]; exact hrc0
            have hobjLive : obj.live = true := (Bool.and_eq_true _ _).mp hlive |>.1
            have hpos : obj.rc + 1 > 0 := by omega
            refine ⟨by dsimp only; omega, ?_⟩
            simp [hobjLive, hpos]
          · have hne : hid ≠ target := fun h => hteq h.symm
            have hget' : st'.heap[hid]'hlt' = st.heap[hid]'hlt := by
              simp [hheq, List.getElem_set_ne (Ne.symm hne)]
            rw [hget']
            have hbeq : (target == hid) = false := beq_false_of_ne hteq
            rw [hbeq] at href
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at href
            exact ⟨by omega, hlive0⟩
        · intro hid hge'
          have hge : st.heap.length ≤ hid := by omega
          have hne : target ≠ hid := by omega
          have hbeq : (target == hid) = false := beq_false_of_ne hne
          have href := hrefs hid
          rw [hbeq] at href
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at href
          have hz := hbal.2 hid hge
          omega
      · contradiction

/--
  Generic lemma: if a state transition decreases `totalRefs` by `-1` at `target`
  and leaves all other `hid` unchanged, and `dropHeapChild` runs on `target`,
  then `RcBalanced` is preserved.
-/
private theorem rcBalanced_of_drop {st st' : MachineState} {target : Nat}
    (hbal : RcBalanced st)
    (hdrop : dropHeapChild st.heap target = some st'.heap)
    (hrefs : ∀ hid, totalRefs st' hid + (if target == hid then 1 else 0) = totalRefs st hid) :
    RcBalanced st' := by
  unfold dropHeapChild at hdrop
  cases hget : st.heap[target]? with
  | none => simp [hget] at hdrop
  | some obj =>
      rw [hget] at hdrop; simp only at hdrop
      have ⟨hltT, hobj⟩ := getElem_of_getElem?_eq_some hget
      split at hdrop
      · have hheq : st'.heap = st.heap.set target
            { obj with rc := obj.rc - 1, live := decide (obj.rc - 1 > 0) } := by
          exact (Option.some.inj hdrop).symm
        have hlen : st'.heap.length = st.heap.length := by rw [hheq]; simp
        refine ⟨?_, ?_⟩
        · intro hid hlt'
          have hlt : hid < st.heap.length := by omega
          have ⟨hrc0, hlive0⟩ := hbal.1 hid hlt
          have href := hrefs hid
          by_cases hteq : target = hid
          · subst hteq
            have hget' : st'.heap[target]'hlt' =
                { obj with rc := obj.rc - 1, live := decide (obj.rc - 1 > 0) } := by
              simp [hheq]
            rw [hget']
            simp only [beq_self_eq_true, ↓reduceIte] at href
            have hrcObj : obj.rc = totalRefs st target := by rw [← hobj]; exact hrc0
            exact ⟨by dsimp only; omega, rfl⟩
          · have hne : hid ≠ target := fun h => hteq h.symm
            have hget' : st'.heap[hid]'hlt' = st.heap[hid]'hlt := by
              simp [hheq, List.getElem_set_ne (Ne.symm hne)]
            rw [hget']
            have hbeq : (target == hid) = false := beq_false_of_ne hteq
            rw [hbeq] at href
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at href
            exact ⟨by omega, hlive0⟩
        · intro hid hge'
          have hge : st.heap.length ≤ hid := by omega
          have hz := hbal.2 hid hge
          have href := hrefs hid
          omega
      · contradiction

/-- Generic lemma: if heap and `totalRefs` are unchanged, `RcBalanced` is preserved. -/
private theorem rcBalanced_of_same {st st' : MachineState}
    (hbal : RcBalanced st)
    (hheap : st'.heap = st.heap)
    (hrefs : ∀ hid, totalRefs st' hid = totalRefs st hid) :
    RcBalanced st' := by
  refine ⟨?_, ?_⟩
  · intro hid hlt'
    have hlt : hid < st.heap.length := by rw [← hheap]; exact hlt'
    have ⟨hrc0, hlive0⟩ := hbal.1 hid hlt
    have hget : st'.heap[hid]'hlt' = st.heap[hid]'hlt := by simp [hheap]
    rw [hget, hrefs hid]
    exact ⟨hrc0, hlive0⟩
  · intro hid hge'
    have hge : st.heap.length ≤ hid := by rw [← hheap]; exact hge'
    rw [hrefs hid]
    exact hbal.2 hid hge

/-- Generic lemma for `dropFieldVal`: subtracting `fieldRefCount hid oldFv` from `totalRefs`. -/
private theorem rcBalanced_of_dropFieldVal {st st' : MachineState} {oldFv : FieldVal}
    {rcOps rcOps' : Nat}
    (hbal : RcBalanced st)
    (hdrop : dropFieldVal st.heap rcOps oldFv = some (st'.heap, rcOps'))
    (hrefs : ∀ hid, totalRefs st' hid + fieldRefCount hid oldFv = totalRefs st hid) :
    RcBalanced st' := by
  cases oldFv with
  | uninit =>
      simp only [dropFieldVal, Option.some.injEq, Prod.mk.injEq] at hdrop
      exact rcBalanced_of_same hbal hdrop.1.symm (fun hid => by
        have h := hrefs hid; simp [fieldRefCount] at h; omega)
  | scalar v =>
      simp only [dropFieldVal, Option.some.injEq, Prod.mk.injEq] at hdrop
      exact rcBalanced_of_same hbal hdrop.1.symm (fun hid => by
        have h := hrefs hid; simp [fieldRefCount] at h; omega)
  | rcChild oldHid =>
      simp only [dropFieldVal] at hdrop
      cases hd : dropHeapChild st.heap oldHid with
      | none => rw [hd] at hdrop; cases hdrop
      | some heap' =>
          rw [hd] at hdrop
          simp only [Option.some.injEq, Prod.mk.injEq] at hdrop
          rw [hdrop.1] at hd
          exact rcBalanced_of_drop hbal hd (fun hid => by
            have h := hrefs hid; simpa [fieldRefCount] using h)

/-- Helper: `dropFieldList` preserves `RcBalanced` when the dropped fields are removed from `totalRefs`. -/
private theorem rcBalanced_of_dropFieldList {heap heap' : List HeapObj} {rcOps rcOps' : Nat}
    {fs : List FieldVal} {vars : List VarVal} {stack : List StackStruct} {globals : List Nat}
    {m m' : CostMetrics}
    (hbal : RcBalanced { vars := vars, stack := stack, heap := heap, globals := globals, metrics := m })
    (hdrop : dropFieldList heap rcOps fs = some (heap', rcOps')) :
    ∀ (vars' : List VarVal) (stack' : List StackStruct) (globals' : List Nat),
      (∀ hid,
        (varsRefs vars' hid + stackRefs stack' hid + globalsRefs globals' hid) +
          sumMap (fieldRefCount hid) fs =
        varsRefs vars hid + stackRefs stack hid + globalsRefs globals hid) →
      RcBalanced { vars := vars', stack := stack', heap := heap', globals := globals', metrics := m' } := by
  induction fs generalizing heap rcOps vars stack globals m with
  | nil =>
      intro vars' stack' globals' hsub
      simp only [dropFieldList, Option.some.injEq, Prod.mk.injEq] at hdrop
      exact rcBalanced_of_same hbal hdrop.1.symm (fun hid => by
        have h1 := hsub hid
        simp only [sumMap, totalRefs] at h1 ⊢
        omega)
  | cons fv rest ih =>
      intro vars' stack' globals' hsub
      simp only [dropFieldList] at hdrop
      cases h1 : dropFieldVal heap rcOps fv with
      | none => rw [h1] at hdrop; cases hdrop
      | some pair =>
          rcases pair with ⟨heap1, rcOps1⟩
          rw [h1] at hdrop
          let stMid : MachineState :=
            { vars := vars'
              stack := { fields := rest, live := true } :: stack'
              heap := heap1
              globals := globals'
              metrics := m }
          have hbalMid : RcBalanced stMid := by
            refine rcBalanced_of_dropFieldVal
              (st := { vars := vars, stack := stack, heap := heap, globals := globals, metrics := m })
              (st' := stMid) hbal h1 ?_
            intro hid
            have hs := hsub hid
            simp only [stMid, totalRefs, stackRefs, sumMap, structRefCount, ↓reduceIte] at hs ⊢
            omega
          exact ih hbalMid hdrop vars' stack' globals' (fun hid => by
            simp only [stackRefs, sumMap, structRefCount, ↓reduceIte]
            omega)

/-! ## Section 8: Soundness Theorems (Initialization, Overwrite, Step, Exec, Frame Exit) -/

/-- Appending a single initialized field to a live Tier-2 stack struct preserves `Tier2Inv`. -/
theorem stepAppendField_preserves_inv {st st' : MachineState} {sid : Nat} {fi : FieldInit}
    (hinv : Tier2Inv st) (hstep : stepAppendField st sid fi = some st') :
    Tier2Inv st' := by
  unfold stepAppendField at hstep
  cases hgetS : st.stack[sid]? with
  | none => simp [hgetS] at hstep
  | some s =>
      rw [hgetS] at hstep; simp only at hstep
      have ⟨hltS, hsEq⟩ := getElem_of_getElem?_eq_some hgetS
      split at hstep
      · contradiction
      · rename_i hnotDead
        have hsLive : s.live = true := by cases hl : s.live <;> simp [hl] at hnotDead ⊢
        cases fi with
        | scalar v =>
            cases hstep
            refine ⟨rcBalanced_of_same hinv.balanced rfl ?_, hinv.zeroContainer⟩
            intro hid
            simp only [totalRefs, stackRefs]
            have hset := sumMap_set (structRefCount hid) st.stack sid
              { s with fields := s.fields ++ [.scalar v] } hltS
            rw [hsEq] at hset
            have hsc : structRefCount hid { s with fields := s.fields ++ [.scalar v] } =
                structRefCount hid s := by
              simp [structRefCount, hsLive, sumMap_append, sumMap, fieldRefCount]
            omega
        | moveChild srcVar =>
            simp only at hstep
            cases hgetV : st.vars[srcVar]? with
            | none => simp [hgetV] at hstep
            | some vv =>
                rw [hgetV] at hstep
                cases vv with
                | uninit | scalar _ | stackStruct _ => simp at hstep
                | rcChild hid0 =>
                    simp only [Option.some.injEq] at hstep
                    cases hstep
                    have ⟨hltV, hvEq⟩ := getElem_of_getElem?_eq_some hgetV
                    refine ⟨rcBalanced_of_same hinv.balanced rfl ?_, hinv.zeroContainer⟩
                    intro hid
                    simp only [totalRefs, varsRefs, stackRefs]
                    have hsetV := sumMap_set (varRefCount hid) st.vars srcVar .uninit hltV
                    rw [hvEq] at hsetV
                    have hsetS := sumMap_set (structRefCount hid) st.stack sid
                      { s with fields := s.fields ++ [.rcChild hid0] } hltS
                    rw [hsEq] at hsetS
                    have hsc : structRefCount hid { s with fields := s.fields ++ [.rcChild hid0] } =
                        structRefCount hid s + fieldRefCount hid (.rcChild hid0) := by
                      simp [structRefCount, hsLive, sumMap_append, sumMap]
                    have hfv : fieldRefCount hid (.rcChild hid0) = varRefCount hid (.rcChild hid0) := rfl
                    have hvu : varRefCount hid .uninit = 0 := rfl
                    omega
        | dupChild srcVar =>
            simp only at hstep
            cases hgetV : st.vars[srcVar]? with
            | none => simp [hgetV] at hstep
            | some vv =>
                rw [hgetV] at hstep
                cases vv with
                | uninit | scalar _ | stackStruct _ => simp at hstep
                | rcChild hid0 =>
                    simp only at hstep
                    cases hdup : dupHeapChild st.heap hid0 with
                    | none => rw [hdup] at hstep; cases hstep
                    | some heap' =>
                        rw [hdup] at hstep
                        simp only [Option.some.injEq] at hstep
                        cases hstep
                        refine ⟨rcBalanced_of_dup hinv.balanced hdup ?_, hinv.zeroContainer⟩
                        intro hid
                        simp only [totalRefs, stackRefs]
                        have hsetS := sumMap_set (structRefCount hid) st.stack sid
                          { s with fields := s.fields ++ [.rcChild hid0] } hltS
                        rw [hsEq] at hsetS
                        have hsc : structRefCount hid { s with fields := s.fields ++ [.rcChild hid0] } =
                            structRefCount hid s + (if hid0 == hid then 1 else 0) := by
                          simp [structRefCount, hsLive, sumMap_append, sumMap, fieldRefCount]
                        omega

/-- Initializing an arbitrary list of fields on a Tier-2 stack struct preserves `Tier2Inv`. -/
theorem stepInitFields_preserves_inv {st st' : MachineState} {sid : Nat} {inits : List FieldInit}
    (hinv : Tier2Inv st) (hstep : stepInitFields st sid inits = some st') :
    Tier2Inv st' := by
  induction inits generalizing st with
  | nil =>
      simp only [stepInitFields, Option.some.injEq] at hstep
      subst hstep; exact hinv
  | cons fi rest ih =>
      simp only [stepInitFields] at hstep
      cases h1 : stepAppendField st sid fi with
      | none => rw [h1] at hstep; cases hstep
      | some st1 =>
          rw [h1] at hstep
          exact ih (stepAppendField_preserves_inv hinv h1) hstep

/--
  Single-Step Soundness Theorem:
  Every Tier-2 instruction (heap child allocation, scalar/move/dup struct initialization,
  subfield scalar/move/dup overwrite including self-overwrite, subfield dup/move-out,
  global escape, and explicit stack struct destruction) preserves exact Perceus refcount
  balance AND zero container RC header / heap / RC-op overhead.
-/
theorem step_preserves_inv {st st' : MachineState} {ins : Tier2Instr}
    (hinv : Tier2Inv st) (hstep : step st ins = some st') :
    Tier2Inv st' := by
  cases ins with
  | allocChild dstVar payload =>
      simp only [step] at hstep
      cases hgetV : st.vars[dstVar]? with
      | none => rw [hgetV] at hstep; cases hstep
      | some vv =>
          rw [hgetV] at hstep; simp only at hstep
          split at hstep
          · contradiction
          · rename_i hcan
            have hbind : canBindVar vv = true := by cases hb : canBindVar vv <;> simp [hb] at hcan ⊢
            cases hstep
            have ⟨hltV, hvEq⟩ := getElem_of_getElem?_eq_some hgetV
            refine ⟨⟨?_, ?_⟩, hinv.zeroContainer⟩
            · intro hid hlt'
              dsimp only at hlt'
              have hlen' : (st.heap ++ [({ rc := 1, payload := payload, live := true } : HeapObj)]).length =
                  st.heap.length + 1 := by simp
              have hsetV := sumMap_set (varRefCount hid) st.vars dstVar (.rcChild st.heap.length) hltV
              rw [hvEq, varRefCount_canBind_zero hbind hid] at hsetV
              by_cases heq : hid = st.heap.length
              · subst heq
                have hgetNew : (st.heap ++ [({ rc := 1, payload := payload, live := true } : HeapObj)])[st.heap.length]'hlt' =
                    { rc := 1, payload := payload, live := true } := by simp
                rw [hgetNew]
                have hz := hinv.balanced.2 st.heap.length (Nat.le_refl _)
                simp only [totalRefs, varsRefs] at hz ⊢
                have hvr : varRefCount st.heap.length (.rcChild st.heap.length) = 1 := by simp [varRefCount]
                refine ⟨by omega, rfl⟩
              · have hlt : hid < st.heap.length := by omega
                have hgetOld : (st.heap ++ [({ rc := 1, payload := payload, live := true } : HeapObj)])[hid]'hlt' =
                    st.heap[hid]'hlt := by
                  rw [List.getElem_append_left hlt]
                rw [hgetOld]
                have ⟨hrc0, hlive0⟩ := hinv.balanced.1 hid hlt
                have hne : (st.heap.length == hid) = false := beq_false_of_ne (Ne.symm heq)
                have hvr : varRefCount hid (.rcChild st.heap.length) = 0 := by simp [varRefCount, hne]
                simp only [totalRefs, varsRefs] at hrc0 ⊢
                exact ⟨by omega, hlive0⟩
            · intro hid hge'
              dsimp only at hge'
              have hlen' : (st.heap ++ [({ rc := 1, payload := payload, live := true } : HeapObj)]).length =
                  st.heap.length + 1 := by simp
              have hge : st.heap.length ≤ hid := by omega
              have hne : (st.heap.length == hid) = false := beq_false_of_ne (by omega)
              have hsetV := sumMap_set (varRefCount hid) st.vars dstVar (.rcChild st.heap.length) hltV
              rw [hvEq, varRefCount_canBind_zero hbind hid] at hsetV
              have hvr : varRefCount hid (.rcChild st.heap.length) = 0 := by simp [varRefCount, hne]
              have hz := hinv.balanced.2 hid hge
              simp only [totalRefs, varsRefs] at hz ⊢
              omega
  | setScalar dstVar v =>
      simp only [step] at hstep
      cases hgetV : st.vars[dstVar]? with
      | none => rw [hgetV] at hstep; cases hstep
      | some vv =>
          rw [hgetV] at hstep; simp only at hstep
          split at hstep
          · contradiction
          · rename_i hcan
            have hbind : canBindVar vv = true := by cases hb : canBindVar vv <;> simp [hb] at hcan ⊢
            cases hstep
            have ⟨hltV, hvEq⟩ := getElem_of_getElem?_eq_some hgetV
            refine ⟨rcBalanced_of_same hinv.balanced rfl ?_, hinv.zeroContainer⟩
            intro hid
            have hsetV := sumMap_set (varRefCount hid) st.vars dstVar (.scalar v) hltV
            rw [hvEq, varRefCount_canBind_zero hbind hid] at hsetV
            simp only [totalRefs, varsRefs, varRefCount] at hsetV ⊢
            omega
  | dupLocalChild dstVar srcVar =>
      simp only [step] at hstep
      cases hgetD : st.vars[dstVar]? with
      | none => simp [hgetD] at hstep
      | some dv =>
          cases hgetS : st.vars[srcVar]? with
          | none => simp [hgetD, hgetS] at hstep
          | some sv =>
              rw [hgetD, hgetS] at hstep
              cases sv with
              | uninit | scalar _ | stackStruct _ => simp at hstep
              | rcChild hid0 =>
                  simp only at hstep
                  split at hstep
                  · contradiction
                  · rename_i hcan
                    have hbind : canBindVar dv = true := by cases hb : canBindVar dv <;> simp [hb] at hcan ⊢
                    cases hdup : dupHeapChild st.heap hid0 with
                    | none => rw [hdup] at hstep; cases hstep
                    | some heap' =>
                        rw [hdup] at hstep
                        cases hstep
                        have ⟨hltD, hdvEq⟩ := getElem_of_getElem?_eq_some hgetD
                        refine ⟨rcBalanced_of_dup hinv.balanced hdup ?_, hinv.zeroContainer⟩
                        intro hid
                        have hsetD := sumMap_set (varRefCount hid) st.vars dstVar (.rcChild hid0) hltD
                        rw [hdvEq, varRefCount_canBind_zero hbind hid] at hsetD
                        simp only [totalRefs, varsRefs, varRefCount] at hsetD ⊢
                        omega
  | dropLocalChild srcVar =>
      simp only [step] at hstep
      cases hgetS : st.vars[srcVar]? with
      | none => simp [hgetS] at hstep
      | some sv =>
          rw [hgetS] at hstep
          cases sv with
          | uninit | scalar _ | stackStruct _ => simp at hstep
          | rcChild hid0 =>
              simp only at hstep
              cases hdrop : dropHeapChild st.heap hid0 with
              | none => rw [hdrop] at hstep; cases hstep
              | some heap' =>
                  rw [hdrop] at hstep
                  cases hstep
                  have ⟨hltS, hsvEq⟩ := getElem_of_getElem?_eq_some hgetS
                  refine ⟨rcBalanced_of_drop hinv.balanced hdrop ?_, hinv.zeroContainer⟩
                  intro hid
                  have hsetS := sumMap_set (varRefCount hid) st.vars srcVar .uninit hltS
                  rw [hsvEq] at hsetS
                  simp only [totalRefs, varsRefs, varRefCount] at hsetS ⊢
                  omega
  | escapeChildToGlobal srcVar =>
      simp only [step] at hstep
      cases hgetS : st.vars[srcVar]? with
      | none => simp [hgetS] at hstep
      | some sv =>
          rw [hgetS] at hstep
          cases sv with
          | uninit | scalar _ | stackStruct _ => simp at hstep
          | rcChild hid0 =>
              cases hstep
              have ⟨hltS, hsvEq⟩ := getElem_of_getElem?_eq_some hgetS
              refine ⟨rcBalanced_of_same hinv.balanced rfl ?_, hinv.zeroContainer⟩
              intro hid
              have hsetS := sumMap_set (varRefCount hid) st.vars srcVar .uninit hltS
              rw [hsvEq] at hsetS
              simp only [totalRefs, varsRefs, globalsRefs, sumMap, varRefCount, globalRefCount] at hsetS ⊢
              omega
  | initStackStruct dstVar inits =>
      simp only [step] at hstep
      cases hgetD : st.vars[dstVar]? with
      | none => simp [hgetD] at hstep
      | some dv =>
          rw [hgetD] at hstep; simp only at hstep
          split at hstep
          · contradiction
          · rename_i hcan
            have hbind : canBindVar dv = true := by cases hb : canBindVar dv <;> simp [hb] at hcan ⊢
            have ⟨hltD, hdvEq⟩ := getElem_of_getElem?_eq_some hgetD
            let st0 : MachineState :=
              { st with
                vars := st.vars.set dstVar (.stackStruct st.stack.length)
                stack := st.stack ++ [{ fields := [], live := true }]
                metrics := { st.metrics with containerStackAllocs := st.metrics.containerStackAllocs + 1 } }
            have hinv0 : Tier2Inv st0 := by
              refine ⟨rcBalanced_of_same hinv.balanced rfl ?_, hinv.zeroContainer⟩
              intro hid
              have hsetD := sumMap_set (varRefCount hid) st.vars dstVar (.stackStruct st.stack.length) hltD
              rw [hdvEq, varRefCount_canBind_zero hbind hid] at hsetD
              simp only [st0, totalRefs, varsRefs, stackRefs, sumMap_append, sumMap,
                         structRefCount, varRefCount, ↓reduceIte] at hsetD ⊢
              omega
            exact stepInitFields_preserves_inv hinv0 hstep
  | overwriteFieldScalar structVar fieldIdx v =>
      simp only [step] at hstep
      cases hgetV : st.vars[structVar]? with
      | none => simp [hgetV] at hstep
      | some sv =>
          rw [hgetV] at hstep
          cases sv with
          | uninit | scalar _ | rcChild _ => simp at hstep
          | stackStruct sid =>
              simp only at hstep
              cases hgetS : st.stack[sid]? with
              | none => simp [hgetS] at hstep
              | some s =>
                  rw [hgetS] at hstep; simp only at hstep
                  split at hstep
                  · contradiction
                  · rename_i hnotDead
                    have hsLive : s.live = true := by cases hl : s.live <;> simp [hl] at hnotDead ⊢
                    cases hgetF : s.fields[fieldIdx]? with
                    | none => simp [hgetF] at hstep
                    | some oldFv =>
                        rw [hgetF] at hstep; simp only at hstep
                        cases hdrop : dropFieldVal st.heap st.metrics.childRcOps oldFv with
                        | none => rw [hdrop] at hstep; cases hstep
                        | some pair =>
                            rcases pair with ⟨heap', rcOps'⟩
                            rw [hdrop] at hstep
                            cases hstep
                            have ⟨hltS, hsEq⟩ := getElem_of_getElem?_eq_some hgetS
                            have ⟨hltF, hfEq⟩ := getElem_of_getElem?_eq_some hgetF
                            refine ⟨rcBalanced_of_dropFieldVal hinv.balanced hdrop ?_, hinv.zeroContainer⟩
                            intro hid
                            have hsetS := sumMap_set (structRefCount hid) st.stack sid
                              { s with fields := s.fields.set fieldIdx (.scalar v) } hltS
                            rw [hsEq] at hsetS
                            have hsetF := sumMap_set (fieldRefCount hid) s.fields fieldIdx (.scalar v) hltF
                            rw [hfEq] at hsetF
                            simp only [totalRefs, stackRefs, structRefCount, hsLive, ↓reduceIte,
                                       fieldRefCount] at hsetS hsetF ⊢
                            omega
  | overwriteFieldMove structVar fieldIdx srcVar =>
      simp only [step] at hstep
      cases hgetSt : st.vars[structVar]? with
      | none => simp [hgetSt] at hstep
      | some sv =>
          cases hgetSrc : st.vars[srcVar]? with
          | none => simp [hgetSt, hgetSrc] at hstep
          | some srcv =>
              rw [hgetSt, hgetSrc] at hstep
              cases sv with
              | uninit | scalar _ | rcChild _ => simp at hstep
              | stackStruct sid =>
                  cases srcv with
                  | uninit | scalar _ | stackStruct _ => simp at hstep
                  | rcChild newHid =>
                      simp only at hstep
                      cases hgetS : st.stack[sid]? with
                      | none => simp [hgetS] at hstep
                      | some s =>
                          rw [hgetS] at hstep; simp only at hstep
                          split at hstep
                          · contradiction
                          · rename_i hnotDead
                            have hsLive : s.live = true := by cases hl : s.live <;> simp [hl] at hnotDead ⊢
                            cases hgetF : s.fields[fieldIdx]? with
                            | none => simp [hgetF] at hstep
                            | some oldFv =>
                                rw [hgetF] at hstep; simp only at hstep
                                cases hdrop : dropFieldVal st.heap st.metrics.childRcOps oldFv with
                                | none => rw [hdrop] at hstep; cases hstep
                                | some pair =>
                                    rcases pair with ⟨heap', rcOps'⟩
                                    rw [hdrop] at hstep
                                    cases hstep
                                    have ⟨hltSrc, hsrcEq⟩ := getElem_of_getElem?_eq_some hgetSrc
                                    have ⟨hltS, hsEq⟩ := getElem_of_getElem?_eq_some hgetS
                                    have ⟨hltF, hfEq⟩ := getElem_of_getElem?_eq_some hgetF
                                    refine ⟨rcBalanced_of_dropFieldVal hinv.balanced hdrop ?_, hinv.zeroContainer⟩
                                    intro hid
                                    have hsetV := sumMap_set (varRefCount hid) st.vars srcVar .uninit hltSrc
                                    rw [hsrcEq] at hsetV
                                    have hsetS := sumMap_set (structRefCount hid) st.stack sid
                                      { s with fields := s.fields.set fieldIdx (.rcChild newHid) } hltS
                                    rw [hsEq] at hsetS
                                    have hsetF := sumMap_set (fieldRefCount hid) s.fields fieldIdx (.rcChild newHid) hltF
                                    rw [hfEq] at hsetF
                                    have hfv : fieldRefCount hid (.rcChild newHid) = varRefCount hid (.rcChild newHid) := rfl
                                    simp only [totalRefs, varsRefs, stackRefs, structRefCount,
                                               hsLive, ↓reduceIte, varRefCount] at hsetV hsetS hsetF hfv ⊢
                                    omega
  | overwriteFieldDup structVar fieldIdx srcVar =>
      simp only [step] at hstep
      cases hgetSt : st.vars[structVar]? with
      | none => simp [hgetSt] at hstep
      | some sv =>
          cases hgetSrc : st.vars[srcVar]? with
          | none => simp [hgetSt, hgetSrc] at hstep
          | some srcv =>
              rw [hgetSt, hgetSrc] at hstep
              cases sv with
              | uninit | scalar _ | rcChild _ => simp at hstep
              | stackStruct sid =>
                  cases srcv with
                  | uninit | scalar _ | stackStruct _ => simp at hstep
                  | rcChild newHid =>
                      simp only at hstep
                      cases hgetS : st.stack[sid]? with
                      | none => simp [hgetS] at hstep
                      | some s =>
                          rw [hgetS] at hstep; simp only at hstep
                          split at hstep
                          · contradiction
                          · rename_i hnotDead
                            have hsLive : s.live = true := by cases hl : s.live <;> simp [hl] at hnotDead ⊢
                            cases hgetF : s.fields[fieldIdx]? with
                            | none => simp [hgetF] at hstep
                            | some oldFv =>
                                rw [hgetF] at hstep; simp only at hstep
                                cases hdup : dupHeapChild st.heap newHid with
                                | none => rw [hdup] at hstep; cases hstep
                                | some heap1 =>
                                    rw [hdup] at hstep; simp only at hstep
                                    cases hdrop : dropFieldVal heap1 (st.metrics.childRcOps + 1) oldFv with
                                    | none => rw [hdrop] at hstep; cases hstep
                                    | some pair =>
                                        rcases pair with ⟨heap2, rcOps2⟩
                                        rw [hdrop] at hstep
                                        cases hstep
                                        have ⟨hltS, hsEq⟩ := getElem_of_getElem?_eq_some hgetS
                                        have ⟨hltF, hfEq⟩ := getElem_of_getElem?_eq_some hgetF
                                        -- Intermediate balanced state after dup (before dropping oldFv):
                                        let st1 : MachineState :=
                                          { st with
                                            stack := { fields := [.rcChild newHid], live := true } :: st.stack
                                            heap := heap1 }
                                        have hbal1 : RcBalanced st1 := by
                                          refine rcBalanced_of_dup hinv.balanced hdup ?_
                                          intro hid
                                          simp only [st1, totalRefs, stackRefs, sumMap, structRefCount,
                                                     fieldRefCount, ↓reduceIte]
                                          omega
                                        refine ⟨rcBalanced_of_dropFieldVal hbal1 hdrop ?_, hinv.zeroContainer⟩
                                        intro hid
                                        have hsetS := sumMap_set (structRefCount hid) st.stack sid
                                          { s with fields := s.fields.set fieldIdx (.rcChild newHid) } hltS
                                        rw [hsEq] at hsetS
                                        have hsetF := sumMap_set (fieldRefCount hid) s.fields fieldIdx (.rcChild newHid) hltF
                                        rw [hfEq] at hsetF
                                        simp only [st1, totalRefs, stackRefs, sumMap, structRefCount,
                                                   hsLive, ↓reduceIte, fieldRefCount] at hsetS hsetF ⊢
                                        omega
  | dupFieldChild dstVar structVar fieldIdx =>
      simp only [step] at hstep
      cases hgetD : st.vars[dstVar]? with
      | none => simp [hgetD] at hstep
      | some dv =>
          cases hgetSt : st.vars[structVar]? with
          | none => simp [hgetD, hgetSt] at hstep
          | some sv =>
              rw [hgetD, hgetSt] at hstep
              cases sv with
              | uninit | scalar _ | rcChild _ => simp at hstep
              | stackStruct sid =>
                  simp only at hstep
                  split at hstep
                  · contradiction
                  · rename_i hcan
                    have hbind : canBindVar dv = true := by cases hb : canBindVar dv <;> simp [hb] at hcan ⊢
                    cases hgetS : st.stack[sid]? with
                    | none => simp [hgetS] at hstep
                    | some s =>
                        rw [hgetS] at hstep; simp only at hstep
                        split at hstep
                        · contradiction
                        · cases hgetF : s.fields[fieldIdx]? with
                          | none => simp [hgetF] at hstep
                          | some fv =>
                              rw [hgetF] at hstep
                              cases fv with
                              | uninit | scalar _ => simp at hstep
                              | rcChild hid0 =>
                                  simp only at hstep
                                  cases hdup : dupHeapChild st.heap hid0 with
                                  | none => rw [hdup] at hstep; cases hstep
                                  | some heap' =>
                                      rw [hdup] at hstep
                                      cases hstep
                                      have ⟨hltD, hdvEq⟩ := getElem_of_getElem?_eq_some hgetD
                                      refine ⟨rcBalanced_of_dup hinv.balanced hdup ?_, hinv.zeroContainer⟩
                                      intro hid
                                      have hsetD := sumMap_set (varRefCount hid) st.vars dstVar (.rcChild hid0) hltD
                                      rw [hdvEq, varRefCount_canBind_zero hbind hid] at hsetD
                                      simp only [totalRefs, varsRefs, varRefCount] at hsetD ⊢
                                      omega
  | moveOutFieldChild dstVar structVar fieldIdx =>
      simp only [step] at hstep
      cases hgetD : st.vars[dstVar]? with
      | none => simp [hgetD] at hstep
      | some dv =>
          cases hgetSt : st.vars[structVar]? with
          | none => simp [hgetD, hgetSt] at hstep
          | some sv =>
              rw [hgetD, hgetSt] at hstep
              cases sv with
              | uninit | scalar _ | rcChild _ => simp at hstep
              | stackStruct sid =>
                  simp only at hstep
                  split at hstep
                  · contradiction
                  · rename_i hcan
                    have hbind : canBindVar dv = true := by cases hb : canBindVar dv <;> simp [hb] at hcan ⊢
                    cases hgetS : st.stack[sid]? with
                    | none => simp [hgetS] at hstep
                    | some s =>
                        rw [hgetS] at hstep; simp only at hstep
                        split at hstep
                        · contradiction
                        · rename_i hnotDead
                          have hsLive : s.live = true := by cases hl : s.live <;> simp [hl] at hnotDead ⊢
                          cases hgetF : s.fields[fieldIdx]? with
                          | none => simp [hgetF] at hstep
                          | some fv =>
                              rw [hgetF] at hstep
                              cases fv with
                              | uninit | scalar _ => simp at hstep
                              | rcChild hid0 =>
                                  cases hstep
                                  have ⟨hltD, hdvEq⟩ := getElem_of_getElem?_eq_some hgetD
                                  have ⟨hltS, hsEq⟩ := getElem_of_getElem?_eq_some hgetS
                                  have ⟨hltF, hfEq⟩ := getElem_of_getElem?_eq_some hgetF
                                  refine ⟨rcBalanced_of_same hinv.balanced rfl ?_, hinv.zeroContainer⟩
                                  intro hid
                                  have hsetD := sumMap_set (varRefCount hid) st.vars dstVar (.rcChild hid0) hltD
                                  rw [hdvEq, varRefCount_canBind_zero hbind hid] at hsetD
                                  have hsetS := sumMap_set (structRefCount hid) st.stack sid
                                    { s with fields := s.fields.set fieldIdx .uninit } hltS
                                  rw [hsEq] at hsetS
                                  have hsetF := sumMap_set (fieldRefCount hid) s.fields fieldIdx .uninit hltF
                                  rw [hfEq] at hsetF
                                  have hfv : fieldRefCount hid (.rcChild hid0) = varRefCount hid (.rcChild hid0) := rfl
                                  simp only [totalRefs, varsRefs, stackRefs, structRefCount,
                                             hsLive, ↓reduceIte, fieldRefCount, varRefCount] at hsetD hsetS hsetF hfv ⊢
                                  omega
  | dropStackStruct structVar =>
      simp only [step] at hstep
      cases hgetV : st.vars[structVar]? with
      | none => simp [hgetV] at hstep
      | some sv =>
          rw [hgetV] at hstep
          cases sv with
          | uninit | scalar _ | rcChild _ => simp at hstep
          | stackStruct sid =>
              simp only at hstep
              cases hgetS : st.stack[sid]? with
              | none => simp [hgetS] at hstep
              | some s =>
                  rw [hgetS] at hstep; simp only at hstep
                  split at hstep
                  · contradiction
                  · rename_i hnotDead
                    have hsLive : s.live = true := by cases hl : s.live <;> simp [hl] at hnotDead ⊢
                    cases hdrop : dropFieldList st.heap st.metrics.childRcOps s.fields with
                    | none => rw [hdrop] at hstep; cases hstep
                    | some pair =>
                        rcases pair with ⟨heap', rcOps'⟩
                        rw [hdrop] at hstep
                        cases hstep
                        have ⟨hltV, hvEq⟩ := getElem_of_getElem?_eq_some hgetV
                        have ⟨hltS, hsEq⟩ := getElem_of_getElem?_eq_some hgetS
                        refine ⟨?_, hinv.zeroContainer⟩
                        exact rcBalanced_of_dropFieldList hinv.balanced hdrop
                          (st.vars.set structVar .uninit)
                          (st.stack.set sid { fields := [], live := false })
                          st.globals (fun hid => by
                            have hsetV := sumMap_set (varRefCount hid) st.vars structVar .uninit hltV
                            rw [hvEq] at hsetV
                            have hsetS := sumMap_set (structRefCount hid) st.stack sid
                              { fields := [], live := false } hltS
                            rw [hsEq] at hsetS
                            simp only [varsRefs, stackRefs, structRefCount, hsLive,
                                       Bool.false_eq_true, ↓reduceIte, varRefCount] at hsetV hsetS ⊢
                            omega)

/-- Multi-step soundness: any instruction program preserves `Tier2Inv`. -/
theorem exec_preserves_inv {st st' : MachineState} {prog : List Tier2Instr}
    (hinv : Tier2Inv st) (hexec : exec st prog = some st') :
    Tier2Inv st' := by
  induction prog generalizing st with
  | nil =>
      simp only [exec, Option.some.injEq] at hexec
      subst hexec; exact hinv
  | cons ins rest ih =>
      simp only [exec] at hexec
      cases h1 : step st ins with
      | none => rw [h1] at hexec; cases hexec
      | some st1 =>
          rw [h1] at hexec
          exact ih (step_preserves_inv hinv h1) hexec

/-! ## Section 9: Frame Exit Epilogue Soundness & Zero-Leak Theorems -/

private theorem dropStackPrefix_preserves_inv_and_clears {st st' : MachineState} {k : Nat}
    (hinv : Tier2Inv st) (hdrop : dropStackPrefix st k = some st') :
    Tier2Inv st' ∧
    st'.stack.length = st.stack.length ∧
    st'.vars = st.vars ∧
    st'.globals = st.globals ∧
    (∀ i (hi : i < st'.stack.length), i < k → st'.stack[i].live = false) ∧
    (∀ i (hi : i < st'.stack.length) (hi0 : i < st.stack.length), k ≤ i → st'.stack[i] = st.stack[i]) := by
  induction k generalizing st with
  | zero =>
      simp only [dropStackPrefix, Option.some.injEq] at hdrop
      subst hdrop
      exact ⟨hinv, rfl, rfl, rfl, fun _ _ h => by omega, fun _ _ _ _ => rfl⟩
  | succ k ih =>
      simp only [dropStackPrefix] at hdrop
      cases hgetS : st.stack[k]? with
      | none =>
          rw [hgetS] at hdrop; simp only at hdrop
          have hge : st.stack.length ≤ k := by
            cases Decidable.em (k < st.stack.length) with
            | inl h => rw [List.getElem?_eq_getElem h] at hgetS; cases hgetS
            | inr h => omega
          have ⟨hinv', hlen', hvars', hglob', hclr, hkeep⟩ := ih hinv hdrop
          refine ⟨hinv', hlen', hvars', hglob', ?_, ?_⟩
          · intro i hilt _; exact hclr i hilt (by omega)
          · intro i hilt hilt0 hki; exact hkeep i hilt hilt0 (by omega)
      | some s =>
          rw [hgetS] at hdrop; simp only at hdrop
          have ⟨hltS, hsEq⟩ := getElem_of_getElem?_eq_some hgetS
          split at hdrop
          · rename_i hdead
            have hsFalse : s.live = false := by cases hl : s.live <;> simp [hl] at hdead ⊢
            have ⟨hinv', hlen', hvars', hglob', hclr, hkeep⟩ := ih hinv hdrop
            refine ⟨hinv', hlen', hvars', hglob', ?_, ?_⟩
            · intro i hilt hik
              by_cases hik' : i < k
              · exact hclr i hilt hik'
              · have hieq : i = k := by omega
                subst hieq
                rw [hkeep i hilt hltS (Nat.le_refl _), hsEq, hsFalse]
            · intro i hilt hilt0 hki
              exact hkeep i hilt hilt0 (by omega)
          · rename_i hnotDead
            have hsLive : s.live = true := by cases hl : s.live <;> simp [hl] at hnotDead ⊢
            cases hdl : dropFieldList st.heap st.metrics.childRcOps s.fields with
            | none => rw [hdl] at hdrop; cases hdrop
            | some pair =>
                rcases pair with ⟨heap1, rcOps1⟩
                rw [hdl] at hdrop; simp only at hdrop
                let st1 : MachineState :=
                  { st with
                    stack := st.stack.set k { fields := [], live := false }
                    heap := heap1
                    metrics := { st.metrics with childRcOps := rcOps1 } }
                have hinv1 : Tier2Inv st1 := by
                  refine ⟨?_, hinv.zeroContainer⟩
                  exact rcBalanced_of_dropFieldList hinv.balanced hdl
                    st.vars (st.stack.set k { fields := [], live := false }) st.globals (fun hid => by
                      have hsetS := sumMap_set (structRefCount hid) st.stack k
                        { fields := [], live := false } hltS
                      rw [hsEq] at hsetS
                      simp only [stackRefs, structRefCount, hsLive,
                                 Bool.false_eq_true, ↓reduceIte] at hsetS ⊢
                      omega)
                have ⟨hinv', hlen', hvars', hglob', hclr, hkeep⟩ := ih hinv1 hdrop
                have hlen1 : st1.stack.length = st.stack.length := by simp [st1]
                refine ⟨hinv', by omega, hvars', hglob', ?_, ?_⟩
                · intro i hilt hik
                  by_cases hik' : i < k
                  · exact hclr i hilt hik'
                  · have hieq : i = k := by omega
                    subst hieq
                    have hilt1 : i < st1.stack.length := by omega
                    rw [hkeep i hilt hilt1 (Nat.le_refl _)]
                    simp [st1]
                · intro i hilt hilt0 hki
                  have hilt1 : i < st1.stack.length := by omega
                  rw [hkeep i hilt hilt1 (by omega)]
                  have hne : k ≠ i := by omega
                  simp [st1, List.getElem_set_ne hne]

private theorem dropVarsPrefix_preserves_inv_and_clears {st st' : MachineState} {k : Nat}
    (hinv : Tier2Inv st) (hdrop : dropVarsPrefix st k = some st') :
    Tier2Inv st' ∧
    st'.vars.length = st.vars.length ∧
    st'.stack = st.stack ∧
    st'.globals = st.globals ∧
    (∀ i (hi : i < st'.vars.length), i < k → st'.vars[i] = .uninit) ∧
    (∀ i (hi : i < st'.vars.length) (hi0 : i < st.vars.length), k ≤ i → st'.vars[i] = st.vars[i]) := by
  induction k generalizing st with
  | zero =>
      simp only [dropVarsPrefix, Option.some.injEq] at hdrop
      subst hdrop
      exact ⟨hinv, rfl, rfl, rfl, fun _ _ h => by omega, fun _ _ _ _ => rfl⟩
  | succ k ih =>
      simp only [dropVarsPrefix] at hdrop
      cases hgetV : st.vars[k]? with
      | none =>
          rw [hgetV] at hdrop; simp only at hdrop
          have hge : st.vars.length ≤ k := by
            cases Decidable.em (k < st.vars.length) with
            | inl h => rw [List.getElem?_eq_getElem h] at hgetV; cases hgetV
            | inr h => omega
          have ⟨hinv', hlen', hstk', hglob', hclr, hkeep⟩ := ih hinv hdrop
          refine ⟨hinv', hlen', hstk', hglob', ?_, ?_⟩
          · intro i hilt _; exact hclr i hilt (by omega)
          · intro i hilt hilt0 hki; exact hkeep i hilt hilt0 (by omega)
      | some vv =>
          rw [hgetV] at hdrop
          have ⟨hltV, hvEq⟩ := getElem_of_getElem?_eq_some hgetV
          cases vv with
          | rcChild hid0 =>
              simp only at hdrop
              cases hd : dropHeapChild st.heap hid0 with
              | none => rw [hd] at hdrop; cases hdrop
              | some heap1 =>
                  rw [hd] at hdrop; simp only at hdrop
                  let st1 : MachineState :=
                    { st with
                      vars := st.vars.set k .uninit
                      heap := heap1
                      metrics := { st.metrics with childRcOps := st.metrics.childRcOps + 1 } }
                  have hinv1 : Tier2Inv st1 := by
                    refine ⟨rcBalanced_of_drop hinv.balanced hd ?_, hinv.zeroContainer⟩
                    intro hid
                    have hsetV := sumMap_set (varRefCount hid) st.vars k .uninit hltV
                    rw [hvEq] at hsetV
                    simp only [st1, totalRefs, varsRefs, varRefCount] at hsetV ⊢
                    omega
                  have ⟨hinv', hlen', hstk', hglob', hclr, hkeep⟩ := ih hinv1 hdrop
                  have hlen1 : st1.vars.length = st.vars.length := by simp [st1]
                  refine ⟨hinv', by omega, hstk', hglob', ?_, ?_⟩
                  · intro i hilt hik
                    by_cases hik' : i < k
                    · exact hclr i hilt hik'
                    · have hieq : i = k := by omega
                      subst hieq
                      have hilt1 : i < st1.vars.length := by omega
                      rw [hkeep i hilt hilt1 (Nat.le_refl _)]
                      simp [st1]
                  · intro i hilt hilt0 hki
                    have hilt1 : i < st1.vars.length := by omega
                    rw [hkeep i hilt hilt1 (by omega)]
                    have hne : k ≠ i := by omega
                    simp [st1, List.getElem_set_ne hne]
          | uninit | scalar _ | stackStruct _ =>
              simp only at hdrop
              let st1 : MachineState := { st with vars := st.vars.set k .uninit }
              have hinv1 : Tier2Inv st1 := by
                refine ⟨rcBalanced_of_same hinv.balanced rfl ?_, hinv.zeroContainer⟩
                intro hid
                have hsetV := sumMap_set (varRefCount hid) st.vars k .uninit hltV
                rw [hvEq] at hsetV
                simp only [st1, totalRefs, varsRefs, varRefCount] at hsetV ⊢
                omega
              have ⟨hinv', hlen', hstk', hglob', hclr, hkeep⟩ := ih hinv1 hdrop
              have hlen1 : st1.vars.length = st.vars.length := by simp [st1]
              refine ⟨hinv', by omega, hstk', hglob', ?_, ?_⟩
              · intro i hilt hik
                by_cases hik' : i < k
                · exact hclr i hilt hik'
                · have hieq : i = k := by omega
                  subst hieq
                  have hilt1 : i < st1.vars.length := by omega
                  rw [hkeep i hilt hilt1 (Nat.le_refl _)]
                  simp [st1]
              · intro i hilt hilt0 hki
                have hilt1 : i < st1.vars.length := by omega
                rw [hkeep i hilt hilt1 (by omega)]
                have hne : k ≠ i := by omega
                simp [st1, List.getElem_set_ne hne]

private theorem all_dead_stackRefs_zero {ss : List StackStruct}
    (hdead : ∀ i (h : i < ss.length), ss[i].live = false) (hid : Nat) :
    stackRefs ss hid = 0 := by
  unfold stackRefs
  apply sumMap_eq_zero_of_all_zero
  intro s hs
  rw [List.mem_iff_getElem] at hs
  rcases hs with ⟨i, hi, rfl⟩
  simp [structRefCount, hdead i hi]

private theorem all_uninit_varsRefs_zero {vs : List VarVal}
    (huninit : ∀ i (h : i < vs.length), vs[i] = .uninit) (hid : Nat) :
    varsRefs vs hid = 0 := by
  unfold varsRefs
  apply sumMap_eq_zero_of_all_zero
  intro v hv
  rw [List.mem_iff_getElem] at hv
  rcases hv with ⟨i, hi, rfl⟩
  simp [varRefCount, huninit i hi]

/--
  Frame-Exit Soundness & Zero-Leak Theorem:
  After `exitFrame`, the machine:
    1. Preserves exact `RcBalanced` and `ZeroContainerOverhead`,
    2. Holds 0 references in stack structs (`stackRefs = 0`) and 0 in locals (`varsRefs = 0`),
    3. Every allocated heap child has `obj.rc = globalsRefs st'.globals hid`,
    4. Every non-escaping heap child (`globalsRefs = 0`) is deterministically freed
       (`obj.rc = 0 ∧ obj.live = false`, proving ZERO memory leaks!).
-/
theorem exitFrame_sound_and_zero_leaks {st st' : MachineState}
    (hinv : Tier2Inv st) (hexit : exitFrame st = some st') :
    Tier2Inv st' ∧
    (∀ hid, stackRefs st'.stack hid = 0 ∧ varsRefs st'.vars hid = 0) ∧
    (∀ hid (h : hid < st'.heap.length),
      st'.heap[hid].rc = globalsRefs st'.globals hid ∧
      (globalsRefs st'.globals hid = 0 → st'.heap[hid].rc = 0 ∧ st'.heap[hid].live = false)) := by
  unfold exitFrame at hexit
  cases h1 : dropStackPrefix st st.stack.length with
  | none => rw [h1] at hexit; cases hexit
  | some st1 =>
      rw [h1] at hexit; simp only at hexit
      have ⟨hinv1, hlen1, _, _, hclrS, _⟩ := dropStackPrefix_preserves_inv_and_clears hinv h1
      have ⟨hinv2, hlen2, hstk2, _, hclrV, _⟩ := dropVarsPrefix_preserves_inv_and_clears hinv1 hexit
      have hstkZero : ∀ hid, stackRefs st'.stack hid = 0 := by
        intro hid
        rw [hstk2]
        apply all_dead_stackRefs_zero
        intro i hi
        exact hclrS i hi (by omega)
      have hvarZero : ∀ hid, varsRefs st'.vars hid = 0 := by
        intro hid
        apply all_uninit_varsRefs_zero
        intro i hi
        exact hclrV i hi (by omega)
      refine ⟨hinv2, fun hid => ⟨hstkZero hid, hvarZero hid⟩, ?_⟩
      intro hid hlt
      have ⟨hrc, hlive⟩ := hinv2.balanced.1 hid hlt
      have hs0 := hstkZero hid
      have hv0 := hvarZero hid
      have hrcG : st'.heap[hid].rc = globalsRefs st'.globals hid := by
        simp only [totalRefs] at hrc
        omega
      refine ⟨hrcG, ?_⟩
      intro hg0
      have hrc0 : st'.heap[hid].rc = 0 := by omega
      refine ⟨hrc0, ?_⟩
      rw [hlive, hrc0]
      rfl

/--
  Master Soundness Theorem (Wave w74):
  Starting from an empty frame `MachineState.init numVars`, for ANY Tier-2 program `prog`
  and frame exit `exitFrame`:
    1. Exact Perceus refcount balance holds after execution AND after frame exit,
    2. ZERO RC header words, ZERO heap allocations, and ZERO RC ops are ever incurred
       for stack-allocated struct containers (`ZeroContainerOverhead`),
    3. Every non-escaping RC child stored in any stack struct is deterministically freed
       with `rc = 0, live = false` at frame exit (zero leaks, zero dangling refs),
    4. Every RC child escaped to a global root retains its exact global refcount.
-/
theorem master_tier2_stack_struct_rc_subfield_ownership_sound
    {numVars : Nat} {prog : List Tier2Instr} {stMid stEnd : MachineState}
    (hexec : exec (MachineState.init numVars) prog = some stMid)
    (hexit : exitFrame stMid = some stEnd) :
    Tier2Inv stMid ∧
    Tier2Inv stEnd ∧
    ZeroContainerOverhead stEnd.metrics ∧
    (∀ hid (h : hid < stEnd.heap.length),
      stEnd.heap[hid].rc = globalsRefs stEnd.globals hid ∧
      (globalsRefs stEnd.globals hid = 0 → stEnd.heap[hid].rc = 0 ∧ stEnd.heap[hid].live = false)) := by
  have hinvMid := exec_preserves_inv (tier2Inv_init numVars) hexec
  have ⟨hinvEnd, _, hzeroLeak⟩ := exitFrame_sound_and_zero_leaks hinvMid hexit
  exact ⟨hinvMid, hinvEnd, hinvEnd.zeroContainer, hzeroLeak⟩

/-! ## Section 10: Positive End-to-End Witnesses (`decide`) -/

private def runAndExit (numVars : Nat) (prog : List Tier2Instr) :
    Option (MachineState × MachineState) :=
  match exec (MachineState.init numVars) prog with
  | none => none
  | some stMid =>
      match exitFrame stMid with
      | none => none
      | some stEnd => some (stMid, stEnd)

/--
  Witness 1: Tier-2 stack struct initialized with a scalar, a moved RC child, and a duped
  RC child; overwritten with both move and dup (including self-overwrite of the same child),
  then exited cleanly with zero container RC overhead and zero leaks.
-/
theorem witness1_init_overwrite_self_alias_and_frame_exit :
    let prog : List Tier2Instr :=
      [ .allocChild 0 100
      , .allocChild 1 200
      , .initStackStruct 2 [ .scalar 7, .moveChild 0, .dupChild 1 ]
      , .overwriteFieldDup 2 2 1       -- self-overwrite: oldHid == newHid == 1
      , .allocChild 3 300
      , .overwriteFieldMove 2 1 3      -- replaces child 0 (drops 0 -> freed) with child 3
      , .overwriteFieldScalar 2 2 99   -- replaces child 1 (drops 1 -> rc=1) with scalar 99
      ]
    (match runAndExit 4 prog with
     | none => false
     | some (stMid, stEnd) =>
         checkRcBalanced stMid &&
         checkRcBalanced stEnd &&
         (stEnd.metrics.containerHeaderWords == 0) &&
         (stEnd.metrics.containerHeapAllocs == 0) &&
         (stEnd.metrics.containerRcOps == 0) &&
         (stEnd.metrics.containerStackAllocs == 1) &&
         stEnd.heap.all (fun o => o.rc == 0 && !o.live)) = true := by decide

/--
  Witness 2: Mixed escaping + non-escaping RC children inside a single Tier-2 stack struct.
  Child 0 is moved out and escaped to a global root; child 1 stays in the stack struct.
  At frame exit, child 0 survives with exact `rc = 1, live = true`, while child 1 is freed
  (`rc = 0, live = false`), with 0 container RC headers and 0 container RC ops.
-/
theorem witness2_mixed_escaping_and_local_rc_subfields :
    let prog : List Tier2Instr :=
      [ .allocChild 0 11
      , .allocChild 1 22
      , .initStackStruct 2 [ .moveChild 0, .moveChild 1 ]
      , .moveOutFieldChild 3 2 0
      , .escapeChildToGlobal 3
      ]
    (match runAndExit 4 prog with
     | none => false
     | some (stMid, stEnd) =>
         checkRcBalanced stMid &&
         checkRcBalanced stEnd &&
         (stEnd.metrics.containerHeaderWords == 0) &&
         (stEnd.metrics.containerRcOps == 0) &&
         (stEnd.heap[0]? == some { rc := 1, payload := 11, live := true }) &&
         (stEnd.heap[1]? == some { rc := 0, payload := 22, live := false })) = true := by decide

/-! ## Section 11: Constructive Negative-Control Counterexamples (`decide`) -/

/--
  Unsafe Model A (for CE1): Overwrites a stack struct subfield with a scalar WITHOUT
  dropping the previous RC child held in that subfield.
-/
def stepOverwriteFieldLeaky (st : MachineState) (structVar fieldIdx : Nat) (v : Int) :
    Option MachineState :=
  match st.vars[structVar]? with
  | some (.stackStruct sid) =>
      match st.stack[sid]? with
      | some s =>
          if !s.live || fieldIdx >= s.fields.length then none
          else
            let s' := { s with fields := s.fields.set fieldIdx (.scalar v) }
            some { st with stack := st.stack.set sid s' }
      | none => none
  | _ => none

/--
  CE1 (Missing Subfield Drop on Overwrite -> Perceus Memory Leak):
  Omitting the subfield drop during overwrite breaks `checkRcBalanced`: heap child 0
  remains stuck at `rc = 1, live = true` even though `totalRefs = 0`.
-/
theorem ce1_overwrite_without_subfield_drop_leaks :
    let setup : List Tier2Instr :=
      [ .allocChild 0 42
      , .initStackStruct 1 [ .moveChild 0 ] ]
    (match exec (MachineState.init 2) setup with
     | none => false
     | some st0 =>
         match stepOverwriteFieldLeaky st0 1 0 99 with
         | none => false
         | some stBad =>
             checkRcBalanced st0 &&
             !checkRcBalanced stBad &&
             (stBad.heap[0]? == some { rc := 1, payload := 42, live := true }) &&
             (totalRefs stBad 0 == 0)) = true := by decide

/--
  Unsafe Model B (for CE2): Naive frame exit that pops all stack structs (`live := false`)
  WITHOUT running the Tier-2 subfield drop epilogue on RC child fields.
-/
def exitFrameNaivePop (st : MachineState) : MachineState :=
  { st with
    vars := List.replicate st.vars.length .uninit
    stack := st.stack.map (fun _ => { fields := [], live := false }) }

/--
  CE2 (Missing Subfield Drop Epilogue on Frame Exit -> Perceus Memory Leak):
  Popping a header-free Tier-2 stack struct without dropping its RC child fields leaves
  heap child 0 leaked (`rc = 1, live = true, totalRefs = 0`), whereas proper `exitFrame`
  deterministically frees it (`rc = 0, live = false`).
-/
theorem ce2_frame_exit_without_subfield_drop_leaks :
    let setup : List Tier2Instr :=
      [ .allocChild 0 77
      , .initStackStruct 1 [ .moveChild 0 ] ]
    (match exec (MachineState.init 2) setup with
     | none => false
     | some st0 =>
         let stBad := exitFrameNaivePop st0
         match exitFrame st0 with
         | none => false
         | some stGood =>
             checkRcBalanced st0 &&
             !checkRcBalanced stBad &&
             (stBad.heap[0]? == some { rc := 1, payload := 77, live := true }) &&
             (totalRefs stBad 0 == 0) &&
             checkRcBalanced stGood &&
             (stGood.heap[0]? == some { rc := 0, payload := 77, live := false })) = true := by decide

/--
  Unsafe Model C (for CE3): Illegally aliases a header-free stack struct handle into a
  second local variable without an RC header.
-/
def stepUnsafeAliasContainer (st : MachineState) (dstVar srcVar : Nat) : Option MachineState :=
  match st.vars[srcVar]? with
  | some (.stackStruct sid) => some { st with vars := st.vars.set dstVar (.stackStruct sid) }
  | _ => none

/--
  CE3 (Aliasing a Header-Free Container -> Double-Drop / Use-After-Free Trap):
  Because a Tier-2 stack struct has no RC header, aliasing its handle to two variables
  causes the second `dropStackStruct` to trap (`none`) after the first destroys the slot,
  and `canStackAllocTier2Container` rejects non-unique containers (`false`).
-/
theorem ce3_aliased_header_free_container_traps_double_drop :
    let badProf : StructContainerProfile :=
      { fieldKinds := [.rcChildField], uniqueContainerOwner := false,
        frameLocalContainer := true, withinStackLimit := true }
    let setup : List Tier2Instr :=
      [ .allocChild 0 55
      , .initStackStruct 1 [ .moveChild 0 ] ]
    canStackAllocTier2Container badProf = false ∧
    (match exec (MachineState.init 3) setup with
     | none => false
     | some st0 =>
         match stepUnsafeAliasContainer st0 2 1 with
         | none => false
         | some stAlias =>
             match step stAlias (.dropStackStruct 1) with
             | none => false
             | some stAfterFirst =>
                 (step stAfterFirst (.dropStackStruct 2)).isNone) = true := by decide

/--
  Unsafe Model D (for CE4): Self-copy of a struct field (`s.f := dup(s.f)`) performed in
  the WRONG order (drop old BEFORE dup new) vs. the SAFE order (dup new BEFORE drop old).
-/
def stepSelfFieldDupWrongOrder (st : MachineState) (structVar fieldIdx : Nat) :
    Option MachineState :=
  match st.vars[structVar]? with
  | some (.stackStruct sid) =>
      match st.stack[sid]? with
      | some s =>
          match s.fields[fieldIdx]? with
          | some (.rcChild hid) =>
              -- WRONG ORDER: drop first, then dup!
              match dropHeapChild st.heap hid with
              | none => none
              | some heap1 =>
                  match dupHeapChild heap1 hid with
                  | none => none
                  | some heap2 => some { st with heap := heap2 }
          | _ => none
      | none => none
  | _ => none

def stepSelfFieldDupSafeOrder (st : MachineState) (structVar fieldIdx : Nat) :
    Option MachineState :=
  match st.vars[structVar]? with
  | some (.stackStruct sid) =>
      match st.stack[sid]? with
      | some s =>
          match s.fields[fieldIdx]? with
          | some (.rcChild hid) =>
              -- SAFE ORDER: dup first, then drop!
              match dupHeapChild st.heap hid with
              | none => none
              | some heap1 =>
                  match dropHeapChild heap1 hid with
                  | none => none
                  | some heap2 => some { st with heap := heap2 }
          | _ => none
      | none => none
  | _ => none

/--
  CE4 (Drop-Before-Dup on Self-Overwrite -> Premature Free / UAF Trap):
  When a stack struct subfield holds the sole reference (`rc = 1`) to heap child 0,
  self-duplicating in drop-before-dup order prematurely frees child 0 and traps (`none`),
  whereas dup-before-drop succeeds and preserves exact `checkRcBalanced`.
-/
theorem ce4_drop_before_dup_self_overwrite_traps_uaf :
    let setup : List Tier2Instr :=
      [ .allocChild 0 88
      , .initStackStruct 1 [ .moveChild 0 ] ]
    (match exec (MachineState.init 2) setup with
     | none => false
     | some st0 =>
         (stepSelfFieldDupWrongOrder st0 1 0).isNone &&
         match stepSelfFieldDupSafeOrder st0 1 0 with
         | none => false
         | some stOk =>
             checkRcBalanced stOk &&
             (stOk.heap[0]? == some { rc := 1, payload := 88, live := true })) = true := by decide

end ZedVerify.Tier2StackStructRcSubfieldOwnershipSound
