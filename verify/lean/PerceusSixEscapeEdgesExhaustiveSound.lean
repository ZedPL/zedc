/-
  Wave w74 — Zero-Trust Lean 4.36.0 Formal Soundness Proof
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/PerceusSixEscapeEdgesExhaustiveSound.lean

  Perceus Six Exhaustive Escape Edges Soundness Theorem:
  Formalizes the Six Exhaustive Escape Edges in a small-step operational semantics
  for immutable DAG values without mutable places:
    - E1 (`e1Return`):          Frame return value
    - E2 (`e2HeapStore`):       Store into persistent / global heap root
    - E3 (`e3ClosureCapture`):  Capture into an escaping closure environment
    - E4 (`e4NonBorrowedCall`): Passing an owned (non-borrowed) argument to a callee
    - E5 (`e5PortSpawn`):       Sending across a port / channel / spawn boundary
    - E6 (`e6EscapingLoopPhi`): Carrying across an escaping loop-carried PHI node

  Core Theorem (`master_six_escape_edges_exhaustive_sound`):
    In any execution starting from a well-formed frame entry state over an immutable
    DAG heap without mutable places, NO frame-allocated value (`frameEntryId ≤ nid`)
    can be observed after frame exit (`ObservableAfterExit`) unless it crosses at
    least one of the six escape edges E1..E6 (directly or transitively via an
    ancestor in the immutable DAG).

  Structure:
    - Section 1: Escape Edge Classification, Immutable DAG Heap & Acyclicity
                 (`EscapeEdge`, `DagNode`, `DagWellFormed`, `Reachable`,
                  `reachable_le`, `preexisting_cannot_reach_fresh`,
                  `reachableBool_sound`, `reachableBool_complete`).
    - Section 2: Small-Step Operational Semantics for Immutable DAG Frames
                 (`Instr`, `FrameState`, `stepInstr`, `SmallStep`, `StarStep`,
                  `execProg`, `execProg_starStep`).
    - Section 3: Frame Invariant Preservation & Six-Edge Exhaustiveness Soundness
                 (`FrameInvariant`, `stepInstr_preserves_invariant`,
                  `starStep_preserves_invariant`,
                  `invariant_observable_implies_crossed_six_edges`,
                  `master_six_escape_edges_exhaustive_sound`,
                  `non_escaping_frame_value_unobservable_after_exit`).
    - Section 4: Decidable Static Escape-Edge Analyzer & Static-to-Dynamic Soundness
                 (`AbsOrigin`, `AbsFrameState`, `analyzeInstr`, `analyzeProg`,
                  `analyzeProg_sound_no_post_exit_observation`).
    - Section 5: Executable Decidable Observability, Positive Witnesses (W1–W2),
                 and Eight Constructive Negative-Control Counterexamples (CE1–CE8):
                 * CE1: Dropping immutability (adding a single mutable-place write)
                        breaks exhaustiveness — observation after exit with zero E1..E6.
                 * CE2–CE7: Minimality of each edge E1..E6 — omitting any single edge
                        allows post-exit observation without crossing the other 5.
                 * CE8: Transitive DAG child escape — direct-only tracking misses a
                        child reachable from an E1-returned parent.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/PerceusSixEscapeEdgesExhaustiveSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/PerceusSixEscapeEdgesExhaustiveSound.lean
-/

namespace ZedVerify.PerceusSixEscapeEdgesExhaustiveSound

/-! ## Section 1: Escape Edge Classification, Immutable DAG Heap & Acyclicity -/

/-- The six exhaustive escape edges for immutable DAG values without mutable places. -/
inductive EscapeEdge where
  | e1Return
  | e2HeapStore
  | e3ClosureCapture
  | e4NonBorrowedCall
  | e5PortSpawn
  | e6EscapingLoopPhi
  deriving DecidableEq, Repr

/-- Complete enumeration of all six escape edges. -/
def allSixEscapeEdges : List EscapeEdge :=
  [ .e1Return
  , .e2HeapStore
  , .e3ClosureCapture
  , .e4NonBorrowedCall
  , .e5PortSpawn
  , .e6EscapingLoopPhi ]

theorem escapeEdge_mem_allSix (e : EscapeEdge) : e ∈ allSixEscapeEdges := by
  cases e <;> simp [allSixEscapeEdges]

theorem allSixEscapeEdges_length : allSixEscapeEdges.length = 6 := rfl

/-- Calling convention borrow discipline for callee arguments. -/
inductive BorrowMode where
  | borrowed
  | owned
  deriving DecidableEq, Repr

/-- Loop-carried PHI classification. -/
inductive PhiEscapeKind where
  | loopLocal
  | escapingPhi
  deriving DecidableEq, Repr

-- Node IDs and frame-local variable identifiers are represented directly as `Nat`.

/-- Runtime value stored in a frame-local variable: either an unboxed scalar or a DAG node ID. -/
inductive Val where
  | scalar (v : Int)
  | ref (nid : Nat)
  deriving DecidableEq, Repr

/-- An immutable DAG node allocated in the heap. Children are fixed at allocation time. -/
structure DagNode where
  id : Nat
  children : List Nat
  payload : Int
  deriving DecidableEq, Repr

/-- Lookup a DAG node by its allocation ID. -/
def lookupNode : List DagNode → Nat → Option DagNode
  | [], _ => none
  | nd :: rest, nid => if nd.id == nid then some nd else lookupNode rest nid

theorem lookupNode_mem {heap : List DagNode} {nid : Nat} {nd : DagNode}
    (h : lookupNode heap nid = some nd) : nd ∈ heap ∧ nd.id = nid := by
  induction heap with
  | nil => simp [lookupNode] at h
  | cons hd tl ih =>
      simp only [lookupNode] at h
      by_cases heq : (hd.id == nid) = true
      · rw [heq] at h
        simp only [ite_true, Option.some.injEq] at h
        subst h
        exact ⟨List.mem_cons_self, beq_iff_eq.mp heq⟩
      · simp only [Bool.not_eq_true] at heq
        rw [heq] at h
        simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨hmem, hid⟩ := ih h
        exact ⟨List.mem_cons_of_mem hd hmem, hid⟩

/-- Well-formedness of an immutable DAG heap:
    1. Every node ID is strictly below `nextId`.
    2. Strict topological acyclicity: every child pointer of `nd` has strictly smaller ID
       than `nd.id` (enforced because nodes are immutable and constructed only from
       already-allocated children, with no mutable places). -/
structure DagWellFormed (heap : List DagNode) (nextId : Nat) : Prop where
  idBounded : ∀ nd ∈ heap, nd.id < nextId
  acyclic   : ∀ nd ∈ heap, ∀ c ∈ nd.children, c < nd.id

theorem dagWellFormed_empty (nextId : Nat) : DagWellFormed [] nextId := by
  refine ⟨?_, ?_⟩
  · intro nd h; cases h
  · intro nd h; cases h

theorem dagWellFormed_cons {heap : List DagNode} {nextId : Nat} {children : List Nat}
    {payload : Int}
    (hwf : DagWellFormed heap nextId)
    (hchildren : ∀ c ∈ children, c < nextId) :
    DagWellFormed ({ id := nextId, children := children, payload := payload } :: heap)
      (nextId + 1) := by
  refine ⟨?_, ?_⟩
  · intro nd hmem
    rcases List.mem_cons.mp hmem with rfl | htl
    · dsimp only; omega
    · have hb := hwf.idBounded nd htl
      omega
  · intro nd hmem c hc
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact hchildren c hc
    · exact hwf.acyclic nd htl c hc

/-- One-step direct child edge in the immutable DAG. -/
def DirectChild (heap : List DagNode) (parent child : Nat) : Prop :=
  ∃ nd, lookupNode heap parent = some nd ∧ child ∈ nd.children

/-- Reflexive-transitive reachability along immutable DAG child pointers. -/
inductive Reachable (heap : List DagNode) : Nat → Nat → Prop where
  | refl (x : Nat) : Reachable heap x x
  | step {x y z : Nat} : DirectChild heap x y → Reachable heap y z → Reachable heap x z

theorem reachable_trans {heap : List DagNode} {x y z : Nat}
    (hxy : Reachable heap x y) (hyz : Reachable heap y z) :
    Reachable heap x z := by
  induction hxy with
  | refl _ => exact hyz
  | step hstep _ ih => exact .step hstep (ih hyz)

/-- In an acyclic immutable DAG, every direct child has a strictly smaller allocation ID. -/
theorem directChild_lt {heap : List DagNode} {nextId : Nat} {x y : Nat}
    (hwf : DagWellFormed heap nextId) (h : DirectChild heap x y) : y < x := by
  obtain ⟨nd, hlook, hmem⟩ := h
  obtain ⟨hndMem, hndId⟩ := lookupNode_mem hlook
  have hlt := hwf.acyclic nd hndMem y hmem
  omega

/-- Key DAG monotonicity lemma: in a well-formed immutable DAG, if `dst` is reachable
    from `src`, then `dst ≤ src`. -/
theorem reachable_le {heap : List DagNode} {nextId : Nat} {src dst : Nat}
    (hwf : DagWellFormed heap nextId) (h : Reachable heap src dst) : dst ≤ src := by
  induction h with
  | refl x => exact Nat.le_refl x
  | step hxy _ ih =>
      have hlt : _ < _ := directChild_lt hwf hxy
      omega

/-- Fundamental immutability corollary: no pre-existing external node (`src < frameEntryId`)
    can ever reach a node allocated in the current frame (`frameEntryId ≤ dst`). -/
theorem preexisting_cannot_reach_fresh {heap : List DagNode} {nextId frameEntryId src dst : Nat}
    (hwf : DagWellFormed heap nextId)
    (hpre : src < frameEntryId)
    (hfresh : frameEntryId ≤ dst) :
    ¬ Reachable heap src dst := by
  intro hreach
  have hle := reachable_le hwf hreach
  omega

/-- Prepending a freshly allocated node (`id = nextId`) preserves all existing lookups
    and reachability in the immutable DAG. -/
theorem lookupNode_cons_of_lt {heap : List DagNode} {nextId : Nat}
    {children : List Nat} {payload : Int} {nid : Nat}
    (hlt : nid < nextId) :
    lookupNode ({ id := nextId, children := children, payload := payload } :: heap) nid =
      lookupNode heap nid := by
  have hne : nextId ≠ nid := by omega
  have hbeq : (nextId == nid) = false := beq_false_of_ne hne
  simp [lookupNode, hbeq]

theorem reachable_cons_fresh {heap : List DagNode} {nextId : Nat}
    {children : List Nat} {payload : Int} {src dst : Nat}
    (hwf : DagWellFormed heap nextId)
    (h : Reachable heap src dst) :
    Reachable ({ id := nextId, children := children, payload := payload } :: heap) src dst := by
  induction h with
  | refl x => exact .refl x
  | @step x y z hxy _ ih =>
      obtain ⟨nd, hlook, hmem⟩ := hxy
      obtain ⟨hndMem, hndId⟩ := lookupNode_mem hlook
      have hlt : x < nextId := by
        have hb := hwf.idBounded nd hndMem
        omega
      refine .step ?_ ih
      refine ⟨nd, ?_, hmem⟩
      rw [lookupNode_cons_of_lt hlt]
      exact hlook

/-- Decidable bounded-fuel reachability check for executable witnesses and counterexamples. -/
def reachableBool : Nat → List DagNode → Nat → Nat → Bool
  | 0, _, src, dst => src == dst
  | fuel + 1, heap, src, dst =>
      if src == dst then true
      else
        match lookupNode heap src with
        | none => false
        | some nd => nd.children.any (fun c => reachableBool fuel heap c dst)

/-- `reachableBool` is sound with respect to inductive `Reachable`. -/
theorem reachableBool_sound :
    ∀ (fuel : Nat) (heap : List DagNode) (src dst : Nat),
      reachableBool fuel heap src dst = true → Reachable heap src dst
  | 0, _, src, dst, h => by
      simp only [reachableBool] at h
      have heq : src = dst := beq_iff_eq.mp h
      subst heq
      exact .refl src
  | fuel + 1, heap, src, dst, h => by
      simp only [reachableBool] at h
      by_cases heq : (src == dst) = true
      · have hsd : src = dst := beq_iff_eq.mp heq
        subst hsd
        exact .refl src
      · simp only [Bool.not_eq_true] at heq
        rw [heq] at h
        simp only [Bool.false_eq_true, ite_false] at h
        cases hlook : lookupNode heap src with
        | none =>
            rw [hlook] at h
            contradiction
        | some nd =>
            rw [hlook] at h
            obtain ⟨c, hcMem, hcReach⟩ := List.any_eq_true.mp h
            exact .step ⟨nd, hlook, hcMem⟩ (reachableBool_sound fuel heap c dst hcReach)

/-- `reachableBool` is complete with sufficient fuel (`src`) on any acyclic DAG. -/
theorem reachableBool_complete {heap : List DagNode} {nextId : Nat}
    (hwf : DagWellFormed heap nextId) :
    ∀ {src dst : Nat} (fuel : Nat),
      src ≤ fuel → Reachable heap src dst → reachableBool fuel heap src dst = true := by
  intro src dst fuel hfuel hreach
  induction hreach generalizing fuel with
  | refl x =>
      cases fuel with
      | zero => simp [reachableBool]
      | succ k => simp [reachableBool]
  | @step x y z hxy hyz ih =>
      have hlt : y < x := directChild_lt hwf hxy
      cases fuel with
      | zero => omega
      | succ k =>
          simp only [reachableBool]
          by_cases heq : (x == z) = true
          · simp [heq]
          · simp only [Bool.not_eq_true] at heq
            rw [heq]
            simp only [Bool.false_eq_true, ite_false]
            obtain ⟨nd, hlook, hcMem⟩ := hxy
            rw [hlook]
            exact List.any_eq_true.mpr ⟨y, hcMem, ih k (by omega)⟩

/-! ## Section 2: Small-Step Operational Semantics for Immutable DAG Frames -/

/-- Frame-local variable environment operations (association list). -/
def lookupVar : List (Nat × Val) → Nat → Option Val
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else lookupVar rest x

def setVar (env : List (Nat × Val)) (x : Nat) (v : Val) : List (Nat × Val) :=
  (x, v) :: env

def removeVar (env : List (Nat × Val)) (x : Nat) : List (Nat × Val) :=
  env.filter (fun p => !(p.1 == x))

theorem lookupVar_setVar_eq (env : List (Nat × Val)) (x : Nat) (v : Val) :
    lookupVar (setVar env x v) x = some v := by
  simp [setVar, lookupVar]

theorem lookupVar_setVar_ne (env : List (Nat × Val)) (x y : Nat) (v : Val) (h : x ≠ y) :
    lookupVar (setVar env x v) y = lookupVar env y := by
  have hbeq : (x == y) = false := beq_false_of_ne h
  simp [setVar, lookupVar, hbeq]

theorem lookupVar_removeVar_some {env : List (Nat × Val)} {x y : Nat} {v : Val}
    (h : lookupVar (removeVar env x) y = some v) :
    y ≠ x ∧ lookupVar env y = some v := by
  induction env with
  | nil => simp [removeVar, lookupVar] at h
  | cons hd tl ih =>
      obtain ⟨k, kv⟩ := hd
      simp only [removeVar, List.filter_cons] at h
      by_cases hkx : (k == x) = true
      · rw [hkx] at h
        simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
        obtain ⟨hyx, htl⟩ := ih h
        have hkeq : k = x := beq_iff_eq.mp hkx
        have hky : (k == y) = false := beq_false_of_ne (by omega)
        simp only [lookupVar, hky, Bool.false_eq_true, ite_false]
        exact ⟨hyx, htl⟩
      · simp only [Bool.not_eq_true] at hkx
        rw [hkx] at h
        simp only [Bool.not_false, ite_true, lookupVar] at h
        by_cases hky : (k == y) = true
        · rw [hky] at h
          simp only [ite_true] at h
          have hkeqy : k = y := beq_iff_eq.mp hky
          have hkne : k ≠ x := by intro he; rw [he, beq_self_eq_true] at hkx; cases hkx
          refine ⟨by omega, ?_⟩
          simp [lookupVar, hky, h]
        · simp only [Bool.not_eq_true] at hky
          rw [hky] at h
          simp only [Bool.false_eq_true, ite_false] at h
          obtain ⟨hyx, htl⟩ := ih h
          refine ⟨hyx, ?_⟩
          simp [lookupVar, hky, htl]

/-- Collect all node references currently held by a list of local variables. -/
def refIdsOf (env : List (Nat × Val)) : List Nat → List Nat
  | [] => []
  | v :: vs =>
      match lookupVar env v with
      | some (.ref nid) => nid :: refIdsOf env vs
      | _ => refIdsOf env vs

theorem refIdsOf_mem {env : List (Nat × Val)} {vs : List Nat} {nid : Nat}
    (h : nid ∈ refIdsOf env vs) :
    ∃ v ∈ vs, lookupVar env v = some (.ref nid) := by
  induction vs with
  | nil => simp [refIdsOf] at h
  | cons v rest ih =>
      simp only [refIdsOf] at h
      cases hlook : lookupVar env v with
      | none =>
          rw [hlook] at h
          obtain ⟨w, hwMem, hwLook⟩ := ih h
          exact ⟨w, List.mem_cons_of_mem v hwMem, hwLook⟩
      | some val =>
          cases val with
          | scalar _ =>
              rw [hlook] at h
              obtain ⟨w, hwMem, hwLook⟩ := ih h
              exact ⟨w, List.mem_cons_of_mem v hwMem, hwLook⟩
          | ref n =>
              rw [hlook] at h
              rcases List.mem_cons.mp h with rfl | htl
              · exact ⟨v, List.mem_cons_self, hlook⟩
              · obtain ⟨w, hwMem, hwLook⟩ := ih htl
                exact ⟨w, List.mem_cons_of_mem v hwMem, hwLook⟩

/-- Recorded witness of a root node crossing one of the six escape edges E1..E6. -/
structure EscapeEvent where
  rootId : Nat
  edge : EscapeEdge
  deriving DecidableEq, Repr

/-- Complete instruction set for an immutable-DAG activation frame without mutable places. -/
inductive Instr where
  /-- Allocate a fresh immutable DAG node with child references from `childVars`. -/
  | allocNode (dst : Nat) (childVars : List Nat) (payload : Int)
  /-- Load a scalar integer constant into a local variable. -/
  | constInt (dst : Nat) (v : Int)
  /-- Project the `idx`-th immutable child of a DAG node into `dst`. -/
  | projectChild (dst : Nat) (src : Nat) (idx : Nat)
  /-- Copy / alias a local variable to another local variable (purely frame-local). -/
  | copyVar (dst : Nat) (src : Nat)
  /-- Read the integer payload of a DAG node into `dst` (always writes a scalar). -/
  | readPayload (dst : Nat) (src : Nat)
  /-- Drop / clear a local variable binding. -/
  | dropLocal (v : Nat)
  /-- Call a callee with `args` under `mode`:
      - `.borrowed`: callee only borrows during the call (no escape);
      - `.owned`: non-borrowed callee may retain args (Escape Edge E4). -/
  | callFn (dst : Nat) (args : List Nat) (mode : BorrowMode) (retScalar : Int)
  /-- Store a value into a global / persistent heap root (Escape Edge E2). -/
  | heapStore (src : Nat)
  /-- Construct a closure capturing `captures`. If `escapesFrame = true`, the closure
      escapes the frame (Escape Edge E3); otherwise it remains frame-local. -/
  | makeClosure (dst : Nat) (captures : List Nat) (escapesFrame : Bool)
  /-- Send a value across a port / channel / spawn boundary (Escape Edge E5). -/
  | portSpawnSend (src : Nat)
  /-- Loop-carried PHI merge: `.loopLocal` stays inside the frame; `.escapingPhi`
      flows out of the loop/frame (Escape Edge E6). -/
  | loopPhi (dst : Nat) (incoming : Nat) (kind : PhiEscapeKind)
  /-- Return a value from the frame and exit (Escape Edge E1). -/
  | frameReturn (src : Nat)
  /-- Exit the frame returning void (no value returned). -/
  | frameExitVoid
  deriving DecidableEq, Repr

/-- Concrete machine state for small-step operational semantics of an activation frame. -/
structure FrameState where
  frameEntryId : Nat
  nextId : Nat
  heap : List DagNode
  locals : List (Nat × Val)
  extRoots : List Nat
  escapeLog : List EscapeEvent
  exited : Bool
  deriving DecidableEq, Repr

/-- Build an initial frame state given a pre-existing well-formed heap and pre-existing
    external roots (all `< nextId`). -/
def FrameState.init (heap : List DagNode) (nextId : Nat) (preRoots : List Nat) :
    FrameState :=
  { frameEntryId := nextId
  , nextId := nextId
  , heap := heap
  , locals := []
  , extRoots := preRoots
  , escapeLog := []
  , exited := false }

/-- Small-step operational semantics transition for a single instruction.
    Once `st.exited = true`, the frame has already popped and further instructions are no-ops. -/
def stepInstr (st : FrameState) (ins : Instr) : FrameState :=
  if st.exited then st
  else
    match ins with
    | .allocNode dst childVars payload =>
        let children := refIdsOf st.locals childVars
        let nid := st.nextId
        let nd : DagNode := { id := nid, children := children, payload := payload }
        { st with
          nextId := nid + 1
        , heap := nd :: st.heap
        , locals := setVar st.locals dst (.ref nid) }
    | .constInt dst v =>
        { st with locals := setVar st.locals dst (.scalar v) }
    | .projectChild dst src idx =>
        match lookupVar st.locals src with
        | some (.ref nid) =>
            match lookupNode st.heap nid with
            | some nd =>
                match nd.children[idx]? with
                | some cid => { st with locals := setVar st.locals dst (.ref cid) }
                | none => st
            | none => st
        | _ => st
    | .copyVar dst src =>
        match lookupVar st.locals src with
        | some val => { st with locals := setVar st.locals dst val }
        | none => st
    | .readPayload dst src =>
        let payloadVal : Int :=
          match lookupVar st.locals src with
          | some (.ref nid) =>
              match lookupNode st.heap nid with
              | some nd => nd.payload
              | none => 0
          | _ => 0
        { st with locals := setVar st.locals dst (.scalar payloadVal) }
    | .dropLocal v =>
        { st with locals := removeVar st.locals v }
    | .callFn dst args mode retScalar =>
        let locals' := setVar st.locals dst (.scalar retScalar)
        match mode with
        | .borrowed =>
            { st with locals := locals' }
        | .owned =>
            let argIds := refIdsOf st.locals args
            let evs := argIds.map (fun nid => { rootId := nid, edge := .e4NonBorrowedCall })
            { st with
              locals := locals'
            , extRoots := argIds ++ st.extRoots
            , escapeLog := evs ++ st.escapeLog }
    | .heapStore src =>
        match lookupVar st.locals src with
        | some (.ref nid) =>
            { st with
              extRoots := nid :: st.extRoots
            , escapeLog := { rootId := nid, edge := .e2HeapStore } :: st.escapeLog }
        | _ => st
    | .makeClosure dst captures escapesFrame =>
        let capIds := refIdsOf st.locals captures
        let cid := st.nextId
        let nd : DagNode := { id := cid, children := capIds, payload := 0 }
        let locals' := setVar st.locals dst (.ref cid)
        if escapesFrame then
          { st with
            nextId := cid + 1
          , heap := nd :: st.heap
          , locals := locals'
          , extRoots := cid :: st.extRoots
          , escapeLog := { rootId := cid, edge := .e3ClosureCapture } :: st.escapeLog }
        else
          { st with
            nextId := cid + 1
          , heap := nd :: st.heap
          , locals := locals' }
    | .portSpawnSend src =>
        match lookupVar st.locals src with
        | some (.ref nid) =>
            { st with
              extRoots := nid :: st.extRoots
            , escapeLog := { rootId := nid, edge := .e5PortSpawn } :: st.escapeLog }
        | _ => st
    | .loopPhi dst incoming kind =>
        match lookupVar st.locals incoming with
        | some val =>
            let locals' := setVar st.locals dst val
            match kind, val with
            | .escapingPhi, .ref nid =>
                { st with
                  locals := locals'
                , extRoots := nid :: st.extRoots
                , escapeLog := { rootId := nid, edge := .e6EscapingLoopPhi } :: st.escapeLog }
            | _, _ =>
                { st with locals := locals' }
        | none => st
    | .frameReturn src =>
        match lookupVar st.locals src with
        | some (.ref nid) =>
            { st with
              locals := []
            , extRoots := nid :: st.extRoots
            , escapeLog := { rootId := nid, edge := .e1Return } :: st.escapeLog
            , exited := true }
        | _ =>
            { st with
              locals := []
            , exited := true }
    | .frameExitVoid =>
        { st with
          locals := []
        , exited := true }

/-- Multi-step execution of an instruction list. -/
def execProg (st : FrameState) : List Instr → FrameState
  | [] => st
  | ins :: rest => execProg (stepInstr st ins) rest

/-- Inductive one-step relation (`s --[ins]--> s'`). -/
inductive SmallStep : FrameState → Instr → FrameState → Prop where
  | mk (st : FrameState) (ins : Instr) : SmallStep st ins (stepInstr st ins)

/-- Reflexive-transitive closure of `SmallStep` across arbitrary instruction traces. -/
inductive StarStep : FrameState → FrameState → Prop where
  | refl (st : FrameState) : StarStep st st
  | step {s1 s2 s3 : FrameState} {ins : Instr} :
      SmallStep s1 ins s2 → StarStep s2 s3 → StarStep s1 s3

theorem execProg_starStep (st : FrameState) (prog : List Instr) :
    StarStep st (execProg st prog) := by
  induction prog generalizing st with
  | nil => exact .refl st
  | cons ins rest ih =>
      exact .step (.mk st ins) (ih (stepInstr st ins))

/-! ## Section 3: Frame Invariant Preservation & Six-Edge Exhaustiveness Soundness -/

/-- A node `nid` is observable after frame exit iff the frame has exited and some
    external root `r ∈ st.extRoots` reaches `nid` in the immutable DAG heap. -/
def ObservableAfterExit (st : FrameState) (nid : Nat) : Prop :=
  st.exited = true ∧ ∃ r ∈ st.extRoots, Reachable st.heap r nid

/-- A node `nid` crossed escape edge `e` iff some event `ev ∈ st.escapeLog` with
    `ev.edge = e` has `ev.rootId` reaching `nid` in the immutable DAG heap. -/
def CrossedEdge (st : FrameState) (nid : Nat) (e : EscapeEdge) : Prop :=
  ∃ ev ∈ st.escapeLog, ev.edge = e ∧ Reachable st.heap ev.rootId nid

/-- A node `nid` crossed at least one of the six escape edges E1..E6. -/
def CrossedAnySixEdge (st : FrameState) (nid : Nat) : Prop :=
  ∃ e : EscapeEdge, CrossedEdge st nid e

/-- Core frame invariant maintained by every small step of the immutable-DAG machine:
    1. `frameEntryId ≤ nextId` (monotonic allocation counter).
    2. `DagWellFormed heap nextId` (bounded IDs and strict topological acyclicity).
    3. `localsBounded`: every local reference points to an allocated node `< nextId`.
    4. `rootsAccounted`: every external root is either pre-existing (`< frameEntryId`)
       or explicitly logged as crossing one of E1..E6 in `escapeLog`. -/
structure FrameInvariant (st : FrameState) : Prop where
  entryLeNext    : st.frameEntryId ≤ st.nextId
  dagWf          : DagWellFormed st.heap st.nextId
  localsBounded  : ∀ x nid, lookupVar st.locals x = some (.ref nid) → nid < st.nextId
  rootsAccounted :
    ∀ r ∈ st.extRoots, r < st.frameEntryId ∨ ∃ ev ∈ st.escapeLog, ev.rootId = r

theorem frameInvariant_init {heap : List DagNode} {nextId : Nat} {preRoots : List Nat}
    (hwf : DagWellFormed heap nextId)
    (hpre : ∀ r ∈ preRoots, r < nextId) :
    FrameInvariant (FrameState.init heap nextId preRoots) := by
  refine ⟨Nat.le_refl nextId, hwf, ?_, ?_⟩
  · intro x nid h; simp [FrameState.init, lookupVar] at h
  · intro r hr; exact Or.inl (hpre r hr)

private theorem localsBounded_setVar_scalar {locals : List (Nat × Val)} {nextId : Nat}
    {dst : Nat} {v : Int}
    (hb : ∀ x nid, lookupVar locals x = some (.ref nid) → nid < nextId) :
    ∀ x nid, lookupVar (setVar locals dst (.scalar v)) x = some (.ref nid) → nid < nextId := by
  intro x nid h
  by_cases hdx : dst = x
  · subst hdx; rw [lookupVar_setVar_eq] at h; cases h
  · rw [lookupVar_setVar_ne _ _ _ _ hdx] at h; exact hb x nid h

private theorem localsBounded_setVar_ref {locals : List (Nat × Val)} {nextId nextId' : Nat}
    {dst : Nat} {rnid : Nat}
    (hb : ∀ x nid, lookupVar locals x = some (.ref nid) → nid < nextId)
    (hle : nextId ≤ nextId')
    (hr : rnid < nextId') :
    ∀ x nid, lookupVar (setVar locals dst (.ref rnid)) x = some (.ref nid) → nid < nextId' := by
  intro x nid h
  by_cases hdx : dst = x
  · subst hdx; rw [lookupVar_setVar_eq] at h; cases h; exact hr
  · rw [lookupVar_setVar_ne _ _ _ _ hdx] at h
    have hlt := hb x nid h
    omega

private theorem localsBounded_setVar_val {locals : List (Nat × Val)} {nextId : Nat}
    {dst : Nat} {val : Val}
    (hb : ∀ x nid, lookupVar locals x = some (.ref nid) → nid < nextId)
    (hval : ∀ nid, val = .ref nid → nid < nextId) :
    ∀ x nid, lookupVar (setVar locals dst val) x = some (.ref nid) → nid < nextId := by
  cases val with
  | scalar v => exact localsBounded_setVar_scalar hb
  | ref rnid => exact localsBounded_setVar_ref hb (Nat.le_refl _) (hval rnid rfl)

private theorem refIdsOf_bounded {locals : List (Nat × Val)} {nextId : Nat} {vs : List Nat}
    (hb : ∀ x nid, lookupVar locals x = some (.ref nid) → nid < nextId) :
    ∀ c ∈ refIdsOf locals vs, c < nextId := by
  intro c hc
  obtain ⟨v, _, hv⟩ := refIdsOf_mem hc
  exact hb v c hv

private theorem rootsAccounted_cons {frameEntryId : Nat}
    {extRoots : List Nat} {escapeLog : List EscapeEvent}
    {nid : Nat} {edge : EscapeEdge}
    (hacc : ∀ r ∈ extRoots, r < frameEntryId ∨ ∃ ev ∈ escapeLog, ev.rootId = r) :
    ∀ r ∈ nid :: extRoots,
      r < frameEntryId ∨ ∃ ev ∈ ({ rootId := nid, edge := edge } :: escapeLog), ev.rootId = r := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | htl
  · exact Or.inr ⟨{ rootId := r, edge := edge }, List.mem_cons_self, rfl⟩
  · rcases hacc r htl with hlt | ⟨ev, hev, hroot⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨ev, List.mem_cons_of_mem _ hev, hroot⟩

/-- Every single small-step transition preserves `FrameInvariant`. -/
theorem stepInstr_preserves_invariant {st : FrameState} {ins : Instr}
    (hinv : FrameInvariant st) :
    FrameInvariant (stepInstr st ins) := by
  unfold stepInstr
  cases hex : st.exited with
  | true => simp [hinv]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases ins with
    | allocNode dst childVars payload =>
        dsimp only
        refine ⟨Nat.le_succ_of_le hinv.entryLeNext, ?_, ?_, ?_⟩
        · exact dagWellFormed_cons hinv.dagWf (refIdsOf_bounded hinv.localsBounded)
        · exact localsBounded_setVar_ref hinv.localsBounded (Nat.le_succ st.nextId) (Nat.lt_succ_self st.nextId)
        · exact hinv.rootsAccounted
    | constInt dst v =>
        dsimp only
        refine ⟨hinv.entryLeNext, hinv.dagWf, ?_, hinv.rootsAccounted⟩
        exact localsBounded_setVar_scalar hinv.localsBounded
    | projectChild dst src idx =>
        dsimp only
        cases hsrc : lookupVar st.locals src with
        | none => exact hinv
        | some val =>
            cases val with
            | scalar _ => exact hinv
            | ref nid =>
                dsimp only
                cases hnd : lookupNode st.heap nid with
                | none => exact hinv
                | some nd =>
                    dsimp only
                    cases hch : nd.children[idx]? with
                    | none => exact hinv
                    | some cid =>
                        dsimp only
                        have hcMem : cid ∈ nd.children := List.mem_of_getElem? hch
                        obtain ⟨hndMem, _⟩ := lookupNode_mem hnd
                        have hlt1 : cid < nd.id := hinv.dagWf.acyclic nd hndMem cid hcMem
                        have hlt2 : nd.id < st.nextId := hinv.dagWf.idBounded nd hndMem
                        refine ⟨hinv.entryLeNext, hinv.dagWf, ?_, hinv.rootsAccounted⟩
                        exact localsBounded_setVar_ref hinv.localsBounded (Nat.le_refl _) (Nat.lt_trans hlt1 hlt2)
    | copyVar dst src =>
        dsimp only
        cases hsrc : lookupVar st.locals src with
        | none => exact hinv
        | some val =>
            refine ⟨hinv.entryLeNext, hinv.dagWf, ?_, hinv.rootsAccounted⟩
            refine localsBounded_setVar_val hinv.localsBounded ?_
            intro nid hval; subst hval; exact hinv.localsBounded src nid hsrc
    | readPayload dst src =>
        dsimp only
        refine ⟨hinv.entryLeNext, hinv.dagWf, ?_, hinv.rootsAccounted⟩
        exact localsBounded_setVar_scalar hinv.localsBounded
    | dropLocal v =>
        dsimp only
        refine ⟨hinv.entryLeNext, hinv.dagWf, ?_, hinv.rootsAccounted⟩
        intro x nid hx
        obtain ⟨_, hxOld⟩ := lookupVar_removeVar_some hx
        exact hinv.localsBounded x nid hxOld
    | callFn dst args mode retScalar =>
        dsimp only
        cases mode with
        | borrowed =>
            refine ⟨hinv.entryLeNext, hinv.dagWf, ?_, hinv.rootsAccounted⟩
            exact localsBounded_setVar_scalar hinv.localsBounded
        | owned =>
            refine ⟨hinv.entryLeNext, hinv.dagWf, ?_, ?_⟩
            · exact localsBounded_setVar_scalar hinv.localsBounded
            · intro r hr
              rcases List.mem_append.mp hr with harg | hold
              · right
                refine ⟨{ rootId := r, edge := .e4NonBorrowedCall }, ?_, rfl⟩
                exact List.mem_append_left _ (List.mem_map.mpr ⟨r, harg, rfl⟩)
              · rcases hinv.rootsAccounted r hold with hlt | ⟨ev, hev, hroot⟩
                · exact Or.inl hlt
                · exact Or.inr ⟨ev, List.mem_append_right _ hev, hroot⟩
    | heapStore src =>
        dsimp only
        cases hsrc : lookupVar st.locals src with
        | none => exact hinv
        | some val =>
            cases val with
            | scalar _ => exact hinv
            | ref nid =>
                refine ⟨hinv.entryLeNext, hinv.dagWf, hinv.localsBounded, ?_⟩
                exact rootsAccounted_cons hinv.rootsAccounted
    | makeClosure dst captures escapesFrame =>
        dsimp only
        cases escapesFrame with
        | false =>
            refine ⟨Nat.le_succ_of_le hinv.entryLeNext, ?_, ?_, hinv.rootsAccounted⟩
            · exact dagWellFormed_cons hinv.dagWf (refIdsOf_bounded hinv.localsBounded)
            · exact localsBounded_setVar_ref hinv.localsBounded (Nat.le_succ st.nextId) (Nat.lt_succ_self st.nextId)
        | true =>
            refine ⟨Nat.le_succ_of_le hinv.entryLeNext, ?_, ?_, ?_⟩
            · exact dagWellFormed_cons hinv.dagWf (refIdsOf_bounded hinv.localsBounded)
            · exact localsBounded_setVar_ref hinv.localsBounded (Nat.le_succ st.nextId) (Nat.lt_succ_self st.nextId)
            · exact rootsAccounted_cons hinv.rootsAccounted
    | portSpawnSend src =>
        dsimp only
        cases hsrc : lookupVar st.locals src with
        | none => exact hinv
        | some val =>
            cases val with
            | scalar _ => exact hinv
            | ref nid =>
                refine ⟨hinv.entryLeNext, hinv.dagWf, hinv.localsBounded, ?_⟩
                exact rootsAccounted_cons hinv.rootsAccounted
    | loopPhi dst incoming kind =>
        dsimp only
        cases hinc : lookupVar st.locals incoming with
        | none => exact hinv
        | some val =>
            cases kind with
            | loopLocal =>
                refine ⟨hinv.entryLeNext, hinv.dagWf, ?_, hinv.rootsAccounted⟩
                refine localsBounded_setVar_val hinv.localsBounded ?_
                intro nid hval; subst hval; exact hinv.localsBounded incoming nid hinc
            | escapingPhi =>
                cases val with
                | scalar v =>
                    refine ⟨hinv.entryLeNext, hinv.dagWf, ?_, hinv.rootsAccounted⟩
                    exact localsBounded_setVar_scalar hinv.localsBounded
                | ref nid =>
                    refine ⟨hinv.entryLeNext, hinv.dagWf, ?_, ?_⟩
                    · exact localsBounded_setVar_ref hinv.localsBounded (Nat.le_refl _)
                        (hinv.localsBounded incoming nid hinc)
                    · exact rootsAccounted_cons hinv.rootsAccounted
    | frameReturn src =>
        dsimp only
        cases hsrc : lookupVar st.locals src with
        | none =>
            refine ⟨hinv.entryLeNext, hinv.dagWf, ?_, hinv.rootsAccounted⟩
            intro x nid h; simp [lookupVar] at h
        | some val =>
            cases val with
            | scalar _ =>
                refine ⟨hinv.entryLeNext, hinv.dagWf, ?_, hinv.rootsAccounted⟩
                intro x nid h; simp [lookupVar] at h
            | ref nid =>
                refine ⟨hinv.entryLeNext, hinv.dagWf, ?_, ?_⟩
                · intro x n h; simp [lookupVar] at h
                · exact rootsAccounted_cons hinv.rootsAccounted
    | frameExitVoid =>
        dsimp only
        refine ⟨hinv.entryLeNext, hinv.dagWf, ?_, hinv.rootsAccounted⟩
        intro x nid h; simp [lookupVar] at h

/-- `stepInstr` never modifies `frameEntryId`. -/
theorem stepInstr_frameEntryId (st : FrameState) (ins : Instr) :
    (stepInstr st ins).frameEntryId = st.frameEntryId := by
  unfold stepInstr
  cases hex : st.exited with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases ins with
    | allocNode _ _ _ => rfl
    | constInt _ _ => rfl
    | projectChild _ src idx =>
        dsimp only
        cases lookupVar st.locals src with
        | none => rfl
        | some v =>
            cases v with
            | scalar _ => rfl
            | ref nid =>
                dsimp only
                cases lookupNode st.heap nid with
                | none => rfl
                | some nd =>
                    dsimp only
                    cases nd.children[idx]? <;> rfl
    | copyVar _ src => dsimp only; cases lookupVar st.locals src <;> rfl
    | readPayload _ _ => rfl
    | dropLocal _ => rfl
    | callFn _ _ mode _ => dsimp only; cases mode <;> rfl
    | heapStore src =>
        dsimp only
        cases lookupVar st.locals src with
        | none => rfl
        | some v => cases v <;> rfl
    | makeClosure _ _ esc => dsimp only; cases esc <;> rfl
    | portSpawnSend src =>
        dsimp only
        cases lookupVar st.locals src with
        | none => rfl
        | some v => cases v <;> rfl
    | loopPhi _ inc kind =>
        dsimp only
        cases lookupVar st.locals inc with
        | none => rfl
        | some v => cases kind <;> cases v <;> rfl
    | frameReturn src =>
        dsimp only
        cases lookupVar st.locals src with
        | none => rfl
        | some v => cases v <;> rfl
    | frameExitVoid => rfl

/-- Multi-step `StarStep` preserves `FrameInvariant` and `frameEntryId`. -/
theorem starStep_preserves_invariant {s0 s1 : FrameState}
    (hinv : FrameInvariant s0) (hstar : StarStep s0 s1) :
    FrameInvariant s1 ∧ s1.frameEntryId = s0.frameEntryId := by
  induction hstar with
  | refl st => exact ⟨hinv, rfl⟩
  | @step sa sb sc ins hstep _ ih =>
      cases hstep
      have hinvB := stepInstr_preserves_invariant (ins := ins) hinv
      have hentry := stepInstr_frameEntryId sa ins
      obtain ⟨hinvC, hentryC⟩ := ih hinvB
      exact ⟨hinvC, hentryC.trans hentry⟩

/-- **Core Theorem (Six Escape Edges Exhaustiveness)**:
    In any state satisfying `FrameInvariant`, if a frame-allocated value (`st.frameEntryId ≤ nid`)
    is observable after frame exit (`ObservableAfterExit st nid`), then it MUST have crossed at
    least one of the six escape edges E1..E6. -/
theorem invariant_observable_implies_crossed_six_edges {st : FrameState} {nid : Nat}
    (hinv : FrameInvariant st)
    (hfresh : st.frameEntryId ≤ nid)
    (hobs : ObservableAfterExit st nid) :
    CrossedAnySixEdge st nid := by
  obtain ⟨_, r, hrMem, hreach⟩ := hobs
  have hle : nid ≤ r := reachable_le hinv.dagWf hreach
  rcases hinv.rootsAccounted r hrMem with hpre | ⟨ev, hevMem, hroot⟩
  · omega
  · refine ⟨ev.edge, ev, hevMem, rfl, ?_⟩
    rw [hroot]
    exact hreach

/-- **Master Theorem (Small-Step Exhaustiveness over Arbitrary Traces)**:
    Starting from any well-formed frame entry state `s0 = FrameState.init heap nextId preRoots`
    and executing any small-step trace `StarStep s0 sFinal`, NO frame-allocated node
    (`nextId ≤ nid`) can be observed after frame exit unless it crosses one of:
    E1 (return), E2 (heap store), E3 (closure capture), E4 (non-borrowed callee),
    E5 (port/spawn boundary), or E6 (escaping loop-carried PHI). -/
theorem master_six_escape_edges_exhaustive_sound
    {heap : List DagNode} {nextId : Nat} {preRoots : List Nat}
    {sFinal : FrameState} {nid : Nat}
    (hwf : DagWellFormed heap nextId)
    (hpre : ∀ r ∈ preRoots, r < nextId)
    (hstar : StarStep (FrameState.init heap nextId preRoots) sFinal)
    (hfresh : nextId ≤ nid)
    (hobs : ObservableAfterExit sFinal nid) :
    CrossedEdge sFinal nid .e1Return ∨
    CrossedEdge sFinal nid .e2HeapStore ∨
    CrossedEdge sFinal nid .e3ClosureCapture ∨
    CrossedEdge sFinal nid .e4NonBorrowedCall ∨
    CrossedEdge sFinal nid .e5PortSpawn ∨
    CrossedEdge sFinal nid .e6EscapingLoopPhi := by
  have hinv0 := frameInvariant_init hwf hpre
  obtain ⟨hinvF, hentryF⟩ := starStep_preserves_invariant hinv0 hstar
  have hfreshF : sFinal.frameEntryId ≤ nid := by
    rw [hentryF]; exact hfresh
  obtain ⟨e, hcross⟩ := invariant_observable_implies_crossed_six_edges hinvF hfreshF hobs
  cases e with
  | e1Return          => exact Or.inl hcross
  | e2HeapStore       => exact Or.inr (Or.inl hcross)
  | e3ClosureCapture  => exact Or.inr (Or.inr (Or.inl hcross))
  | e4NonBorrowedCall => exact Or.inr (Or.inr (Or.inr (Or.inl hcross)))
  | e5PortSpawn       => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hcross))))
  | e6EscapingLoopPhi => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hcross))))

/-- **Contrapositive / Perceus Stack-Promotion Safety Corollary**:
    If a frame-allocated value (`nextId ≤ nid`) never crosses E1..E6 during `prog`,
    then it is provably unobservable after frame exit. -/
theorem non_escaping_frame_value_unobservable_after_exit
    {heap : List DagNode} {nextId : Nat} {preRoots : List Nat}
    {prog : List Instr} {nid : Nat}
    (hwf : DagWellFormed heap nextId)
    (hpre : ∀ r ∈ preRoots, r < nextId)
    (hfresh : nextId ≤ nid)
    (hnoEscape : ¬ CrossedAnySixEdge (execProg (FrameState.init heap nextId preRoots) prog) nid) :
    ¬ ObservableAfterExit (execProg (FrameState.init heap nextId preRoots) prog) nid := by
  intro hobs
  have hinv0 := frameInvariant_init hwf hpre
  have hstar := execProg_starStep (FrameState.init heap nextId preRoots) prog
  obtain ⟨hinvF, hentryF⟩ := starStep_preserves_invariant hinv0 hstar
  have hfreshF : (execProg (FrameState.init heap nextId preRoots) prog).frameEntryId ≤ nid := by
    rw [hentryF]; exact hfresh
  exact hnoEscape (invariant_observable_implies_crossed_six_edges hinvF hfreshF hobs)

/-! ## Section 4: Decidable Static Escape-Edge Analyzer & Static-to-Dynamic Soundness -/

/-- Abstract escape-origin lattice for frame-local variables:
    `noFrameRef` guarantees the variable does NOT point to any frame-allocated node;
    `mayFrameRef` conservatively allows a frame-allocated node. -/
inductive AbsOrigin where
  | noFrameRef
  | mayFrameRef
  deriving DecidableEq, Repr

def AbsOrigin.join : AbsOrigin → AbsOrigin → AbsOrigin
  | .noFrameRef, .noFrameRef => .noFrameRef
  | _, _ => .mayFrameRef

theorem AbsOrigin.join_may_left (b : AbsOrigin) : AbsOrigin.join .mayFrameRef b = .mayFrameRef := by
  cases b <;> rfl

theorem AbsOrigin.join_may_right (a : AbsOrigin) : AbsOrigin.join a .mayFrameRef = .mayFrameRef := by
  cases a <;> rfl

def lookupAbs : List (Nat × AbsOrigin) → Nat → AbsOrigin
  | [], _ => .noFrameRef
  | (k, o) :: rest, x => if k == x then o else lookupAbs rest x

def setAbs (env : List (Nat × AbsOrigin)) (x : Nat) (o : AbsOrigin) : List (Nat × AbsOrigin) :=
  (x, o) :: env

def anyMayFrameRef (env : List (Nat × AbsOrigin)) : List Nat → Bool
  | [] => false
  | v :: vs =>
      match lookupAbs env v with
      | .mayFrameRef => true
      | .noFrameRef => anyMayFrameRef env vs

/-- Abstract state for the decidable static six-edge escape analyzer. -/
structure AbsFrameState where
  vars : List (Nat × AbsOrigin)
  triggeredEdges : List EscapeEdge
  exited : Bool
  deriving DecidableEq, Repr

def AbsFrameState.init : AbsFrameState :=
  { vars := [], triggeredEdges := [], exited := false }

/-- Decidable single-instruction static escape analyzer. -/
def analyzeInstr (abs : AbsFrameState) (ins : Instr) : AbsFrameState :=
  if abs.exited then abs
  else
    match ins with
    | .allocNode dst _ _ =>
        { abs with vars := setAbs abs.vars dst .mayFrameRef }
    | .constInt dst _ =>
        { abs with vars := setAbs abs.vars dst .noFrameRef }
    | .projectChild dst src _ =>
        let o := (lookupAbs abs.vars dst).join (lookupAbs abs.vars src)
        { abs with vars := setAbs abs.vars dst o }
    | .copyVar dst src =>
        let o := (lookupAbs abs.vars dst).join (lookupAbs abs.vars src)
        { abs with vars := setAbs abs.vars dst o }
    | .readPayload dst _ =>
        { abs with vars := setAbs abs.vars dst .noFrameRef }
    | .dropLocal v =>
        { abs with vars := setAbs abs.vars v .noFrameRef }
    | .callFn dst args mode _ =>
        let vars' := setAbs abs.vars dst .noFrameRef
        match mode with
        | .borrowed => { abs with vars := vars' }
        | .owned =>
            if anyMayFrameRef abs.vars args then
              { abs with vars := vars', triggeredEdges := .e4NonBorrowedCall :: abs.triggeredEdges }
            else
              { abs with vars := vars' }
    | .heapStore src =>
        match lookupAbs abs.vars src with
        | .mayFrameRef => { abs with triggeredEdges := .e2HeapStore :: abs.triggeredEdges }
        | .noFrameRef => abs
    | .makeClosure dst _ escapesFrame =>
        let vars' := setAbs abs.vars dst .mayFrameRef
        if escapesFrame then
          { abs with vars := vars', triggeredEdges := .e3ClosureCapture :: abs.triggeredEdges }
        else
          { abs with vars := vars' }
    | .portSpawnSend src =>
        match lookupAbs abs.vars src with
        | .mayFrameRef => { abs with triggeredEdges := .e5PortSpawn :: abs.triggeredEdges }
        | .noFrameRef => abs
    | .loopPhi dst incoming kind =>
        let oSrc := lookupAbs abs.vars incoming
        let oDst := (lookupAbs abs.vars dst).join oSrc
        let vars' := setAbs abs.vars dst oDst
        match kind, oSrc with
        | .escapingPhi, .mayFrameRef =>
            { abs with vars := vars', triggeredEdges := .e6EscapingLoopPhi :: abs.triggeredEdges }
        | _, _ =>
            { abs with vars := vars' }
    | .frameReturn src =>
        match lookupAbs abs.vars src with
        | .mayFrameRef =>
            { vars := [], triggeredEdges := .e1Return :: abs.triggeredEdges, exited := true }
        | .noFrameRef =>
            { vars := [], triggeredEdges := abs.triggeredEdges, exited := true }
    | .frameExitVoid =>
        { vars := [], triggeredEdges := abs.triggeredEdges, exited := true }

/-- Decidable whole-program static escape analyzer. -/
def analyzeProg (abs : AbsFrameState) : List Instr → AbsFrameState
  | [] => abs
  | ins :: rest => analyzeProg (analyzeInstr abs ins) rest

/-- Simulation relation linking the abstract escape state to the concrete machine state. -/
structure AbsSoundRel (abs : AbsFrameState) (st : FrameState) : Prop where
  exitedEq : abs.exited = st.exited
  varsSound :
    ∀ x nid, lookupVar st.locals x = some (.ref nid) →
      st.frameEntryId ≤ nid → lookupAbs abs.vars x = .mayFrameRef
  edgesSound :
    ∀ ev ∈ st.escapeLog, st.frameEntryId ≤ ev.rootId → ev.edge ∈ abs.triggeredEdges

theorem absSoundRel_init (heap : List DagNode) (nextId : Nat) (preRoots : List Nat) :
    AbsSoundRel AbsFrameState.init (FrameState.init heap nextId preRoots) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro x nid h; simp [FrameState.init, lookupVar] at h
  · intro ev h; simp [FrameState.init] at h

private theorem lookupAbs_setAbs_eq (env : List (Nat × AbsOrigin)) (x : Nat) (o : AbsOrigin) :
    lookupAbs (setAbs env x o) x = o := by
  simp [setAbs, lookupAbs]

private theorem lookupAbs_setAbs_ne (env : List (Nat × AbsOrigin)) (x y : Nat) (o : AbsOrigin)
    (h : x ≠ y) :
    lookupAbs (setAbs env x o) y = lookupAbs env y := by
  have hbeq : (x == y) = false := beq_false_of_ne h
  simp [setAbs, lookupAbs, hbeq]

private theorem anyMayFrameRef_of_mem {env : List (Nat × AbsOrigin)} {vs : List Nat} {v : Nat}
    (hv : v ∈ vs) (hmay : lookupAbs env v = .mayFrameRef) :
    anyMayFrameRef env vs = true := by
  induction vs with
  | nil => cases hv
  | cons hd tl ih =>
      rcases List.mem_cons.mp hv with rfl | htl
      · simp [anyMayFrameRef, hmay]
      · simp only [anyMayFrameRef]
        cases lookupAbs env hd with
        | mayFrameRef => rfl
        | noFrameRef => exact ih htl

/-- `analyzeInstr` is sound with respect to `stepInstr`. -/
theorem analyzeInstr_preserves_sound {abs : AbsFrameState} {st : FrameState} {ins : Instr}
    (hinv : FrameInvariant st)
    (hrel : AbsSoundRel abs st) :
    AbsSoundRel (analyzeInstr abs ins) (stepInstr st ins) := by
  unfold analyzeInstr stepInstr
  rw [hrel.exitedEq]
  cases hex : st.exited with
  | true => simp [hrel]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases ins with
    | allocNode dst childVars payload =>
        dsimp only
        refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, ?_, hrel.edgesSound⟩
        intro x nid hx hfresh
        by_cases hdx : dst = x
        · subst hdx; exact lookupAbs_setAbs_eq _ _ _
        · rw [lookupVar_setVar_ne _ _ _ _ hdx] at hx
          rw [lookupAbs_setAbs_ne _ _ _ _ hdx]
          exact hrel.varsSound x nid hx hfresh
    | constInt dst v =>
        dsimp only
        refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, ?_, hrel.edgesSound⟩
        intro x nid hx hfresh
        by_cases hdx : dst = x
        · subst hdx; rw [lookupVar_setVar_eq] at hx; cases hx
        · rw [lookupVar_setVar_ne _ _ _ _ hdx] at hx
          rw [lookupAbs_setAbs_ne _ _ _ _ hdx]
          exact hrel.varsSound x nid hx hfresh
    | projectChild dst src idx =>
        dsimp only
        cases hsrc : lookupVar st.locals src with
        | none =>
            refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, ?_, hrel.edgesSound⟩
            intro x nid hx hfresh
            by_cases hdx : dst = x
            · subst hdx
              rw [lookupAbs_setAbs_eq, hrel.varsSound dst nid hx hfresh]
              exact AbsOrigin.join_may_left _
            · rw [lookupAbs_setAbs_ne _ _ _ _ hdx]
              exact hrel.varsSound x nid hx hfresh
        | some val =>
            cases val with
            | scalar _ =>
                refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, ?_, hrel.edgesSound⟩
                intro x nid hx hfresh
                by_cases hdx : dst = x
                · subst hdx
                  rw [lookupAbs_setAbs_eq, hrel.varsSound dst nid hx hfresh]
                  exact AbsOrigin.join_may_left _
                · rw [lookupAbs_setAbs_ne _ _ _ _ hdx]
                  exact hrel.varsSound x nid hx hfresh
            | ref pnid =>
                dsimp only
                cases hnd : lookupNode st.heap pnid with
                | none =>
                    refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, ?_, hrel.edgesSound⟩
                    intro x nid hx hfresh
                    by_cases hdx : dst = x
                    · subst hdx
                      rw [lookupAbs_setAbs_eq, hrel.varsSound dst nid hx hfresh]
                      exact AbsOrigin.join_may_left _
                    · rw [lookupAbs_setAbs_ne _ _ _ _ hdx]
                      exact hrel.varsSound x nid hx hfresh
                | some nd =>
                    dsimp only
                    cases hch : nd.children[idx]? with
                    | none =>
                        refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, ?_, hrel.edgesSound⟩
                        intro x nid hx hfresh
                        by_cases hdx : dst = x
                        · subst hdx
                          rw [lookupAbs_setAbs_eq, hrel.varsSound dst nid hx hfresh]
                          exact AbsOrigin.join_may_left _
                        · rw [lookupAbs_setAbs_ne _ _ _ _ hdx]
                          exact hrel.varsSound x nid hx hfresh
                    | some cid =>
                        dsimp only
                        refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, ?_, hrel.edgesSound⟩
                        intro x nid hx hfresh
                        by_cases hdx : dst = x
                        · subst hdx
                          rw [lookupVar_setVar_eq] at hx; cases hx
                          rw [lookupAbs_setAbs_eq]
                          have hcMem : cid ∈ nd.children := List.mem_of_getElem? hch
                          obtain ⟨hndMem, hndId⟩ := lookupNode_mem hnd
                          have hlt : cid < nd.id := hinv.dagWf.acyclic nd hndMem cid hcMem
                          have hpFresh : st.frameEntryId ≤ pnid := by dsimp only at hfresh; omega
                          rw [hrel.varsSound src pnid hsrc hpFresh]
                          exact AbsOrigin.join_may_right _
                        · rw [lookupVar_setVar_ne _ _ _ _ hdx] at hx
                          rw [lookupAbs_setAbs_ne _ _ _ _ hdx]
                          exact hrel.varsSound x nid hx hfresh
    | copyVar dst src =>
        dsimp only
        cases hsrc : lookupVar st.locals src with
        | none =>
            refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, ?_, hrel.edgesSound⟩
            intro x nid hx hfresh
            by_cases hdx : dst = x
            · subst hdx
              rw [lookupAbs_setAbs_eq, hrel.varsSound dst nid hx hfresh]
              exact AbsOrigin.join_may_left _
            · rw [lookupAbs_setAbs_ne _ _ _ _ hdx]
              exact hrel.varsSound x nid hx hfresh
        | some val =>
            refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, ?_, hrel.edgesSound⟩
            intro x nid hx hfresh
            by_cases hdx : dst = x
            · subst hdx
              rw [lookupVar_setVar_eq] at hx; cases hx
              rw [lookupAbs_setAbs_eq, hrel.varsSound src nid hsrc hfresh]
              exact AbsOrigin.join_may_right _
            · rw [lookupVar_setVar_ne _ _ _ _ hdx] at hx
              rw [lookupAbs_setAbs_ne _ _ _ _ hdx]
              exact hrel.varsSound x nid hx hfresh
    | readPayload dst src =>
        dsimp only
        refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, ?_, hrel.edgesSound⟩
        intro x nid hx hfresh
        by_cases hdx : dst = x
        · subst hdx; rw [lookupVar_setVar_eq] at hx; cases hx
        · rw [lookupVar_setVar_ne _ _ _ _ hdx] at hx
          rw [lookupAbs_setAbs_ne _ _ _ _ hdx]
          exact hrel.varsSound x nid hx hfresh
    | dropLocal v =>
        dsimp only
        refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, ?_, hrel.edgesSound⟩
        intro x nid hx hfresh
        obtain ⟨hxv, hxOld⟩ := lookupVar_removeVar_some hx
        rw [lookupAbs_setAbs_ne _ _ _ _ (Ne.symm hxv)]
        exact hrel.varsSound x nid hxOld hfresh
    | callFn dst args mode retScalar =>
        dsimp only
        cases mode with
        | borrowed =>
            refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, ?_, hrel.edgesSound⟩
            intro x nid hx hfresh
            by_cases hdx : dst = x
            · subst hdx; rw [lookupVar_setVar_eq] at hx; cases hx
            · rw [lookupVar_setVar_ne _ _ _ _ hdx] at hx
              rw [lookupAbs_setAbs_ne _ _ _ _ hdx]
              exact hrel.varsSound x nid hx hfresh
        | owned =>
            by_cases hany : anyMayFrameRef abs.vars args = true
            · simp only [hany, ite_true]
              refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, ?_, ?_⟩
              · intro x nid hx hfresh
                by_cases hdx : dst = x
                · subst hdx; rw [lookupVar_setVar_eq] at hx; cases hx
                · rw [lookupVar_setVar_ne _ _ _ _ hdx] at hx
                  rw [lookupAbs_setAbs_ne _ _ _ _ hdx]
                  exact hrel.varsSound x nid hx hfresh
              · intro ev hev hfresh
                rcases List.mem_append.mp hev with hnew | hold
                · obtain ⟨nid, _, rfl⟩ := List.mem_map.mp hnew
                  exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (hrel.edgesSound ev hold hfresh)
            · simp only [Bool.not_eq_true] at hany
              simp only [hany, Bool.false_eq_true, ite_false]
              refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, ?_, ?_⟩
              · intro x nid hx hfresh
                by_cases hdx : dst = x
                · subst hdx; rw [lookupVar_setVar_eq] at hx; cases hx
                · rw [lookupVar_setVar_ne _ _ _ _ hdx] at hx
                  rw [lookupAbs_setAbs_ne _ _ _ _ hdx]
                  exact hrel.varsSound x nid hx hfresh
              · intro ev hev hfresh
                rcases List.mem_append.mp hev with hnew | hold
                · obtain ⟨nid, hnidMem, rfl⟩ := List.mem_map.mp hnew
                  obtain ⟨v, hvMem, hvLook⟩ := refIdsOf_mem hnidMem
                  have hmay := hrel.varsSound v nid hvLook hfresh
                  have htrue := anyMayFrameRef_of_mem hvMem hmay
                  rw [htrue] at hany; cases hany
                · exact hrel.edgesSound ev hold hfresh
    | heapStore src =>
        dsimp only
        cases hsrc : lookupVar st.locals src with
        | none =>
            cases lookupAbs abs.vars src with
            | noFrameRef => exact hrel
            | mayFrameRef =>
                refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, hrel.varsSound, ?_⟩
                intro ev hev hfresh
                exact List.mem_cons_of_mem _ (hrel.edgesSound ev hev hfresh)
        | some val =>
            cases val with
            | scalar _ =>
                cases lookupAbs abs.vars src with
                | noFrameRef => exact hrel
                | mayFrameRef =>
                    refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, hrel.varsSound, ?_⟩
                    intro ev hev hfresh
                    exact List.mem_cons_of_mem _ (hrel.edgesSound ev hev hfresh)
            | ref nid =>
                cases habs : lookupAbs abs.vars src with
                | mayFrameRef =>
                    refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, hrel.varsSound, ?_⟩
                    intro ev hev hfresh
                    rcases List.mem_cons.mp hev with rfl | htl
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (hrel.edgesSound ev htl hfresh)
                | noFrameRef =>
                    refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, hrel.varsSound, ?_⟩
                    intro ev hev hfresh
                    rcases List.mem_cons.mp hev with rfl | htl
                    · have hmay := hrel.varsSound src nid hsrc hfresh
                      rw [hmay] at habs; cases habs
                    · exact hrel.edgesSound ev htl hfresh
    | makeClosure dst captures escapesFrame =>
        dsimp only
        cases escapesFrame with
        | false =>
            simp only [Bool.false_eq_true, ite_false]
            refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, ?_, hrel.edgesSound⟩
            intro x nid hx hfresh
            by_cases hdx : dst = x
            · subst hdx; exact lookupAbs_setAbs_eq _ _ _
            · rw [lookupVar_setVar_ne _ _ _ _ hdx] at hx
              rw [lookupAbs_setAbs_ne _ _ _ _ hdx]
              exact hrel.varsSound x nid hx hfresh
        | true =>
            simp only [ite_true]
            refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, ?_, ?_⟩
            · intro x nid hx hfresh
              by_cases hdx : dst = x
              · subst hdx; exact lookupAbs_setAbs_eq _ _ _
              · rw [lookupVar_setVar_ne _ _ _ _ hdx] at hx
                rw [lookupAbs_setAbs_ne _ _ _ _ hdx]
                exact hrel.varsSound x nid hx hfresh
            · intro ev hev hfresh
              rcases List.mem_cons.mp hev with rfl | htl
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hrel.edgesSound ev htl hfresh)
    | portSpawnSend src =>
        dsimp only
        cases hsrc : lookupVar st.locals src with
        | none =>
            cases lookupAbs abs.vars src with
            | noFrameRef => exact hrel
            | mayFrameRef =>
                refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, hrel.varsSound, ?_⟩
                intro ev hev hfresh
                exact List.mem_cons_of_mem _ (hrel.edgesSound ev hev hfresh)
        | some val =>
            cases val with
            | scalar _ =>
                cases lookupAbs abs.vars src with
                | noFrameRef => exact hrel
                | mayFrameRef =>
                    refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, hrel.varsSound, ?_⟩
                    intro ev hev hfresh
                    exact List.mem_cons_of_mem _ (hrel.edgesSound ev hev hfresh)
            | ref nid =>
                cases habs : lookupAbs abs.vars src with
                | mayFrameRef =>
                    refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, hrel.varsSound, ?_⟩
                    intro ev hev hfresh
                    rcases List.mem_cons.mp hev with rfl | htl
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (hrel.edgesSound ev htl hfresh)
                | noFrameRef =>
                    refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, hrel.varsSound, ?_⟩
                    intro ev hev hfresh
                    rcases List.mem_cons.mp hev with rfl | htl
                    · have hmay := hrel.varsSound src nid hsrc hfresh
                      rw [hmay] at habs; cases habs
                    · exact hrel.edgesSound ev htl hfresh
    | loopPhi dst incoming kind =>
        dsimp only
        cases hinc : lookupVar st.locals incoming with
        | none =>
            cases kind <;> cases habs : lookupAbs abs.vars incoming
            all_goals
              refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, ?_, ?_⟩
              · intro x nid hx hfresh
                by_cases hdx : dst = x
                · subst hdx
                  rw [lookupAbs_setAbs_eq, hrel.varsSound dst nid hx hfresh]
                  exact AbsOrigin.join_may_left _
                · rw [lookupAbs_setAbs_ne _ _ _ _ hdx]
                  exact hrel.varsSound x nid hx hfresh
              · intro ev hev hfresh
                first
                | exact List.mem_cons_of_mem _ (hrel.edgesSound ev hev hfresh)
                | exact hrel.edgesSound ev hev hfresh
        | some val =>
            cases kind with
            | loopLocal =>
                cases habs : lookupAbs abs.vars incoming <;>
                · refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, ?_, hrel.edgesSound⟩
                  intro x nid hx hfresh
                  by_cases hdx : dst = x
                  · subst hdx
                    rw [lookupVar_setVar_eq] at hx; cases hx
                    rw [lookupAbs_setAbs_eq]
                    have hmay := hrel.varsSound incoming nid hinc hfresh
                    rw [hmay] at habs
                    first | exact AbsOrigin.join_may_right _ | cases habs
                  · rw [lookupVar_setVar_ne _ _ _ _ hdx] at hx
                    rw [lookupAbs_setAbs_ne _ _ _ _ hdx]
                    exact hrel.varsSound x nid hx hfresh
            | escapingPhi =>
                cases val with
                | scalar v =>
                    cases habs : lookupAbs abs.vars incoming <;>
                    · refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, ?_, ?_⟩
                      · intro x nid hx hfresh
                        by_cases hdx : dst = x
                        · subst hdx; rw [lookupVar_setVar_eq] at hx; cases hx
                        · rw [lookupVar_setVar_ne _ _ _ _ hdx] at hx
                          rw [lookupAbs_setAbs_ne _ _ _ _ hdx]
                          exact hrel.varsSound x nid hx hfresh
                      · intro ev hev hfresh
                        first
                        | exact List.mem_cons_of_mem _ (hrel.edgesSound ev hev hfresh)
                        | exact hrel.edgesSound ev hev hfresh
                | ref nid =>
                    cases habs : lookupAbs abs.vars incoming with
                    | mayFrameRef =>
                        refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, ?_, ?_⟩
                        · intro x n hx hfresh
                          by_cases hdx : dst = x
                          · subst hdx
                            rw [lookupAbs_setAbs_eq]
                            exact AbsOrigin.join_may_right _
                          · rw [lookupVar_setVar_ne _ _ _ _ hdx] at hx
                            rw [lookupAbs_setAbs_ne _ _ _ _ hdx]
                            exact hrel.varsSound x n hx hfresh
                        · intro ev hev hfresh
                          rcases List.mem_cons.mp hev with rfl | htl
                          · exact List.mem_cons_self
                          · exact List.mem_cons_of_mem _ (hrel.edgesSound ev htl hfresh)
                    | noFrameRef =>
                        refine ⟨by first | rfl | exact hex.symm | exact hrel.exitedEq.trans hex | exact hrel.exitedEq, ?_, ?_⟩
                        · intro x n hx hfresh
                          by_cases hdx : dst = x
                          · subst hdx
                            rw [lookupVar_setVar_eq] at hx; cases hx
                            have hmay := hrel.varsSound incoming nid hinc hfresh
                            rw [hmay] at habs; cases habs
                          · rw [lookupVar_setVar_ne _ _ _ _ hdx] at hx
                            rw [lookupAbs_setAbs_ne _ _ _ _ hdx]
                            exact hrel.varsSound x n hx hfresh
                        · intro ev hev hfresh
                          rcases List.mem_cons.mp hev with rfl | htl
                          · have hmay := hrel.varsSound incoming nid hinc hfresh
                            rw [hmay] at habs; cases habs
                          · exact hrel.edgesSound ev htl hfresh
    | frameReturn src =>
        dsimp only
        cases hsrc : lookupVar st.locals src with
        | none =>
            cases lookupAbs abs.vars src <;>
            · refine ⟨rfl, ?_, ?_⟩
              · intro x nid hx; simp [lookupVar] at hx
              · intro ev hev hfresh
                first
                | exact List.mem_cons_of_mem _ (hrel.edgesSound ev hev hfresh)
                | exact hrel.edgesSound ev hev hfresh
        | some val =>
            cases val with
            | scalar _ =>
                cases lookupAbs abs.vars src <;>
                · refine ⟨rfl, ?_, ?_⟩
                  · intro x nid hx; simp [lookupVar] at hx
                  · intro ev hev hfresh
                    first
                    | exact List.mem_cons_of_mem _ (hrel.edgesSound ev hev hfresh)
                    | exact hrel.edgesSound ev hev hfresh
            | ref nid =>
                cases habs : lookupAbs abs.vars src with
                | mayFrameRef =>
                    refine ⟨rfl, ?_, ?_⟩
                    · intro x n hx; simp [lookupVar] at hx
                    · intro ev hev hfresh
                      rcases List.mem_cons.mp hev with rfl | htl
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (hrel.edgesSound ev htl hfresh)
                | noFrameRef =>
                    refine ⟨rfl, ?_, ?_⟩
                    · intro x n hx; simp [lookupVar] at hx
                    · intro ev hev hfresh
                      rcases List.mem_cons.mp hev with rfl | htl
                      · have hmay := hrel.varsSound src nid hsrc hfresh
                        rw [hmay] at habs; cases habs
                      · exact hrel.edgesSound ev htl hfresh
    | frameExitVoid =>
        dsimp only
        refine ⟨rfl, ?_, hrel.edgesSound⟩
        intro x nid hx; simp [lookupVar] at hx

/-- Whole-program static-to-dynamic soundness of `analyzeProg`. -/
theorem analyzeProg_preserves_sound {abs : AbsFrameState} {st : FrameState} {prog : List Instr}
    (hinv : FrameInvariant st)
    (hrel : AbsSoundRel abs st) :
    AbsSoundRel (analyzeProg abs prog) (execProg st prog) := by
  induction prog generalizing abs st with
  | nil => exact hrel
  | cons ins rest ih =>
      exact ih (stepInstr_preserves_invariant hinv) (analyzeInstr_preserves_sound hinv hrel)

/-- **Static Escape-Free Soundness Theorem**:
    If the decidable static analyzer `analyzeProg` reports `triggeredEdges = []` (no frame-local
    value crosses any of E1..E6), then for EVERY frame-allocated node `nid` (`nextId ≤ nid`),
    `nid` is provably unobservable after frame exit in the concrete small-step semantics. -/
theorem analyzeProg_sound_no_post_exit_observation
    {heap : List DagNode} {nextId : Nat} {preRoots : List Nat}
    {prog : List Instr} {nid : Nat}
    (hwf : DagWellFormed heap nextId)
    (hpre : ∀ r ∈ preRoots, r < nextId)
    (hstatic : (analyzeProg AbsFrameState.init prog).triggeredEdges = [])
    (hfresh : nextId ≤ nid) :
    ¬ ObservableAfterExit (execProg (FrameState.init heap nextId preRoots) prog) nid := by
  intro hobs
  let s0 := FrameState.init heap nextId preRoots
  let sF := execProg s0 prog
  have hinv0 := frameInvariant_init hwf hpre
  have hstar := execProg_starStep s0 prog
  obtain ⟨hinvF, hentryF⟩ := starStep_preserves_invariant hinv0 hstar
  have hrelF := analyzeProg_preserves_sound hinv0 (absSoundRel_init heap nextId preRoots) (prog := prog)
  have hfreshF : sF.frameEntryId ≤ nid := by rw [hentryF]; exact hfresh
  obtain ⟨e, ev, hevMem, _, hreach⟩ := invariant_observable_implies_crossed_six_edges hinvF hfreshF hobs
  have hle : nid ≤ ev.rootId := reachable_le hinvF.dagWf hreach
  have hrootFresh : sF.frameEntryId ≤ ev.rootId := by omega
  have hin : ev.edge ∈ (analyzeProg AbsFrameState.init prog).triggeredEdges :=
    hrelF.edgesSound ev hevMem hrootFresh
  rw [hstatic] at hin
  cases hin

/-! ## Section 5: Executable Decidable Observability, Witnesses & Negative Controls -/

/-- Decidable post-exit observability checker (exact on any well-formed DAG via fuel `st.nextId`). -/
def isObservableAfterExitBool (st : FrameState) (nid : Nat) : Bool :=
  st.exited && st.extRoots.any (fun r => reachableBool st.nextId st.heap r nid)

/-- Decidable check for whether `nid` crossed escape edge `e` (directly or transitively). -/
def crossedEdgeBool (st : FrameState) (nid : Nat) (e : EscapeEdge) : Bool :=
  st.escapeLog.any (fun ev => ev.edge == e && reachableBool st.nextId st.heap ev.rootId nid)

/-- Decidable check for whether `nid` was *directly* logged (ignoring DAG reachability). -/
def directlyLoggedBool (st : FrameState) (nid : Nat) : Bool :=
  st.escapeLog.any (fun ev => ev.rootId == nid)

/-- `isObservableAfterExitBool = true` implies `ObservableAfterExit`. -/
theorem isObservableAfterExitBool_sound {st : FrameState} {nid : Nat}
    (h : isObservableAfterExitBool st nid = true) :
    ObservableAfterExit st nid := by
  unfold isObservableAfterExitBool at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hex, hany⟩ := h
  obtain ⟨r, hrMem, hrReach⟩ := List.any_eq_true.mp hany
  exact ⟨hex, r, hrMem, reachableBool_sound st.nextId st.heap r nid hrReach⟩

/-- Pre-existing heap fixture: one outer-frame root node `id = 0` (`< frameEntryId = 1`). -/
def preExistingHeap : List DagNode :=
  [ { id := 0, children := [], payload := 777 } ]

def fixtureInit : FrameState :=
  FrameState.init preExistingHeap 1 [0]

theorem fixtureInit_wf : DagWellFormed preExistingHeap 1 := by
  refine ⟨?_, ?_⟩
  · intro nd h
    rcases List.mem_cons.mp h with rfl | hnil
    · decide
    · cases hnil
  · intro nd h c hc
    rcases List.mem_cons.mp h with rfl | hnil
    · cases hc
    · cases hnil

/-- **Positive Witness W1 (Pure Frame-Local DAG — Zero Escape Edges)**:
    Exercises `allocNode`, `copyVar`, `projectChild`, `readPayload`, `callFn .borrowed`,
    `makeClosure false`, `loopPhi .loopLocal`, `dropLocal`, and `frameExitVoid`.
    None of E1..E6 are triggered; static analysis certifies `triggeredEdges = []`,
    and neither frame-allocated node (`1`, `2`, `3`) is observable after exit. -/
theorem witness_w1_pure_frame_local_unobservable :
    let prog : List Instr :=
      [ .allocNode 0 [] 10
      , .allocNode 1 [0] 20
      , .copyVar 2 1
      , .projectChild 3 2 0
      , .readPayload 4 3
      , .callFn 5 [1, 3] .borrowed 99
      , .makeClosure 6 [0, 1] false
      , .loopPhi 7 1 .loopLocal
      , .dropLocal 7
      , .frameExitVoid ]
    let sF := execProg fixtureInit prog
    (analyzeProg AbsFrameState.init prog).triggeredEdges = [] ∧
    sF.escapeLog = [] ∧
    isObservableAfterExitBool sF 1 = false ∧
    isObservableAfterExitBool sF 2 = false ∧
    isObservableAfterExitBool sF 3 = false := by decide

/-- **Positive Witness W2 (Mixed Frame: Local Temp + Returned Node)**:
    Allocates a frame-local temporary `nid = 1` and a returned node `nid = 2`.
    `nid = 2` crosses E1 (`e1Return`) and is observable after exit;
    `nid = 1` crosses NONE of E1..E6 and is unobservable after exit. -/
theorem witness_w2_mixed_local_temp_and_returned_node :
    let prog : List Instr :=
      [ .allocNode 0 [] 11
      , .allocNode 1 [] 22
      , .frameReturn 1 ]
    let sF := execProg fixtureInit prog
    isObservableAfterExitBool sF 2 = true ∧
    crossedEdgeBool sF 2 .e1Return = true ∧
    isObservableAfterExitBool sF 1 = false ∧
    allSixEscapeEdges.all (fun e => !crossedEdgeBool sF 1 e) = true := by decide

/-! ### Negative-Control Counterexample CE1: Mutable Place Breaks Exhaustiveness -/

/-- Extended instruction set adding ONE mutable-place mutation (`mutateChild`) to a
    pre-existing heap node. -/
inductive MutInstr where
  | base (ins : Instr)
  | mutateChild (targetNodeId : Nat) (newChildVar : Nat)
  deriving DecidableEq, Repr

/-- In-place mutation of an existing heap node's `children` list (violates immutability). -/
def mutateNodeInHeap (targetId : Nat) (newChild : Nat) : List DagNode → List DagNode
  | [] => []
  | nd :: rest =>
      if nd.id == targetId then
        { nd with children := newChild :: nd.children } :: rest
      else
        nd :: mutateNodeInHeap targetId newChild rest

def stepMutInstr (st : FrameState) (ins : MutInstr) : FrameState :=
  if st.exited then st
  else
    match ins with
    | .base b => stepInstr st b
    | .mutateChild targetId newChildVar =>
        match lookupVar st.locals newChildVar with
        | some (.ref cid) =>
            { st with heap := mutateNodeInHeap targetId cid st.heap }
        | _ => st

def execMutProg (st : FrameState) : List MutInstr → FrameState
  | [] => st
  | ins :: rest => execMutProg (stepMutInstr st ins) rest

/-- **CE1 (Necessity of "Immutable DAG Without Mutable Places")**:
    Adding a single mutable-place write (`mutateChild 0 0`) allows a frame-allocated
    node `nid = 1` (`≥ frameEntryId = 1`) to become **observable after frame exit**
    via pre-existing root `0` (`< frameEntryId`) with `escapeLog = []` (ZERO of E1..E6
    crossed!). This proves the no-mutable-places hypothesis is mathematically essential. -/
theorem ce1_mutable_place_breaks_six_edge_exhaustiveness :
    let mutProg : List MutInstr :=
      [ .base (.allocNode 0 [] 42)
      , .mutateChild 0 0
      , .base .frameExitVoid ]
    let sF := execMutProg fixtureInit mutProg
    sF.exited = true ∧
    sF.escapeLog = [] ∧
    isObservableAfterExitBool sF 1 = true ∧
    allSixEscapeEdges.all (fun e => !crossedEdgeBool sF 1 e) = true := by decide

/-- **CE2 (Minimality — Omitting E1 Return)**:
    A frame-allocated node `nid = 1` returned via `frameReturn` is observable after exit
    while crossing NONE of E2, E3, E4, E5, E6. -/
theorem ce2_omitting_e1_return_unsound :
    let prog : List Instr :=
      [ .allocNode 0 [] 101
      , .frameReturn 0 ]
    let sF := execProg fixtureInit prog
    isObservableAfterExitBool sF 1 = true ∧
    crossedEdgeBool sF 1 .e1Return = true ∧
    crossedEdgeBool sF 1 .e2HeapStore = false ∧
    crossedEdgeBool sF 1 .e3ClosureCapture = false ∧
    crossedEdgeBool sF 1 .e4NonBorrowedCall = false ∧
    crossedEdgeBool sF 1 .e5PortSpawn = false ∧
    crossedEdgeBool sF 1 .e6EscapingLoopPhi = false := by decide

/-- **CE3 (Minimality — Omitting E2 Heap Store)**:
    A frame-allocated node `nid = 1` stored into a persistent heap root via `heapStore`
    is observable after exit while crossing NONE of E1, E3, E4, E5, E6. -/
theorem ce3_omitting_e2_heap_store_unsound :
    let prog : List Instr :=
      [ .allocNode 0 [] 102
      , .heapStore 0
      , .frameExitVoid ]
    let sF := execProg fixtureInit prog
    isObservableAfterExitBool sF 1 = true ∧
    crossedEdgeBool sF 1 .e1Return = false ∧
    crossedEdgeBool sF 1 .e2HeapStore = true ∧
    crossedEdgeBool sF 1 .e3ClosureCapture = false ∧
    crossedEdgeBool sF 1 .e4NonBorrowedCall = false ∧
    crossedEdgeBool sF 1 .e5PortSpawn = false ∧
    crossedEdgeBool sF 1 .e6EscapingLoopPhi = false := by decide

/-- **CE4 (Minimality — Omitting E3 Closure Capture)**:
    A frame-allocated node `nid = 1` captured into an escaping closure (`makeClosure ... true`)
    is observable after exit while crossing NONE of E1, E2, E4, E5, E6. -/
theorem ce4_omitting_e3_closure_capture_unsound :
    let prog : List Instr :=
      [ .allocNode 0 [] 103
      , .makeClosure 1 [0] true
      , .frameExitVoid ]
    let sF := execProg fixtureInit prog
    isObservableAfterExitBool sF 1 = true ∧
    crossedEdgeBool sF 1 .e1Return = false ∧
    crossedEdgeBool sF 1 .e2HeapStore = false ∧
    crossedEdgeBool sF 1 .e3ClosureCapture = true ∧
    crossedEdgeBool sF 1 .e4NonBorrowedCall = false ∧
    crossedEdgeBool sF 1 .e5PortSpawn = false ∧
    crossedEdgeBool sF 1 .e6EscapingLoopPhi = false := by decide

/-- **CE5 (Minimality — Omitting E4 Non-Borrowed Callee)**:
    A frame-allocated node `nid = 1` passed as an `.owned` argument to a callee (`callFn ... .owned`)
    is observable after exit while crossing NONE of E1, E2, E3, E5, E6. -/
theorem ce5_omitting_e4_non_borrowed_call_unsound :
    let prog : List Instr :=
      [ .allocNode 0 [] 104
      , .callFn 1 [0] .owned 0
      , .frameExitVoid ]
    let sF := execProg fixtureInit prog
    isObservableAfterExitBool sF 1 = true ∧
    crossedEdgeBool sF 1 .e1Return = false ∧
    crossedEdgeBool sF 1 .e2HeapStore = false ∧
    crossedEdgeBool sF 1 .e3ClosureCapture = false ∧
    crossedEdgeBool sF 1 .e4NonBorrowedCall = true ∧
    crossedEdgeBool sF 1 .e5PortSpawn = false ∧
    crossedEdgeBool sF 1 .e6EscapingLoopPhi = false := by decide

/-- **CE6 (Minimality — Omitting E5 Port/Spawn Boundary)**:
    A frame-allocated node `nid = 1` sent across a port/spawn boundary (`portSpawnSend`)
    is observable after exit while crossing NONE of E1, E2, E3, E4, E6. -/
theorem ce6_omitting_e5_port_spawn_unsound :
    let prog : List Instr :=
      [ .allocNode 0 [] 105
      , .portSpawnSend 0
      , .frameExitVoid ]
    let sF := execProg fixtureInit prog
    isObservableAfterExitBool sF 1 = true ∧
    crossedEdgeBool sF 1 .e1Return = false ∧
    crossedEdgeBool sF 1 .e2HeapStore = false ∧
    crossedEdgeBool sF 1 .e3ClosureCapture = false ∧
    crossedEdgeBool sF 1 .e4NonBorrowedCall = false ∧
    crossedEdgeBool sF 1 .e5PortSpawn = true ∧
    crossedEdgeBool sF 1 .e6EscapingLoopPhi = false := by decide

/-- **CE7 (Minimality — Omitting E6 Escaping Loop-Carried PHI)**:
    A frame-allocated node `nid = 1` flowing through an `.escapingPhi` (`loopPhi ... .escapingPhi`)
    is observable after exit while crossing NONE of E1, E2, E3, E4, E5. -/
theorem ce7_omitting_e6_escaping_loop_phi_unsound :
    let prog : List Instr :=
      [ .allocNode 0 [] 106
      , .loopPhi 1 0 .escapingPhi
      , .frameExitVoid ]
    let sF := execProg fixtureInit prog
    isObservableAfterExitBool sF 1 = true ∧
    crossedEdgeBool sF 1 .e1Return = false ∧
    crossedEdgeBool sF 1 .e2HeapStore = false ∧
    crossedEdgeBool sF 1 .e3ClosureCapture = false ∧
    crossedEdgeBool sF 1 .e4NonBorrowedCall = false ∧
    crossedEdgeBool sF 1 .e5PortSpawn = false ∧
    crossedEdgeBool sF 1 .e6EscapingLoopPhi = true := by decide

/-- **CE8 (Transitive DAG Reachability — Direct-Only Escape Tracking Is Unsound)**:
    Child node `nid = 1` is NEVER directly passed to any of E1..E6 (`directlyLoggedBool sF 1 = false`),
    yet its parent `nid = 2` crosses E1 (`frameReturn`), making child `nid = 1` observable after
    frame exit (`isObservableAfterExitBool sF 1 = true`) via transitive DAG reachability
    (`crossedEdgeBool sF 1 .e1Return = true`). -/
theorem ce8_transitive_dag_child_escape :
    let prog : List Instr :=
      [ .allocNode 0 [] 500
      , .allocNode 1 [0] 600
      , .frameReturn 1 ]
    let sF := execProg fixtureInit prog
    directlyLoggedBool sF 1 = false ∧
    isObservableAfterExitBool sF 1 = true ∧
    crossedEdgeBool sF 1 .e1Return = true := by decide

end ZedVerify.PerceusSixEscapeEdgesExhaustiveSound
