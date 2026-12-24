/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Beyond-Perceus #3 — Whole-Subgraph Mark-Reset Bump-Arena Reclamation
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BumpArenaMarkResetSound.lean

  Complete zero-trust, zero-import formal proofs covering small-step heap +
  bump-arena semantics with frame mark/reset, formal non-escape predicate,
  observational equivalence, zero dangling pointers, zero memory leaks,
  exact memory conservation against standard Perceus RC allocation/drop,
  nested multi-frame mark-reset composition, and fail-closed negative controls:

    Part 1 — Unified Memory Model, Acyclic DAG Heap, Bump Arena & Non-Escape
      - `arena_dag_below_mark_closed`
      - `bumpReset_preserves_wf_and_reclaims`
      - `evalValTree_bumpReset_eq`

    Part 2 — Small-Step Perceus RC Semantics & Cascading Frame-Exit Drop
      - `dropLoop_preserves_wf_and_outer`
      - `stepRc_preserves_wf_and_outer`
      - `runRc_preserves_wf_and_outer`
      - `rc_frame_exit_reclaims_all_frame_cells`
      - `rc_frame_exit_restores_outer_heap`
      - `rc_frame_exit_exact_conservation`

    Part 3 — Small-Step Bump-Arena Semantics & Lockstep Bisimulation
      - `step_lockstep_bisim`
      - `run_lockstep_bisim`
      - `evalValTree_sim_eq`

    Part 4 — Main End-to-End Whole-Subgraph Mark-Reset Soundness
      - `bump_arena_mark_reset_sound`

    Part 5 — Nested Multi-Frame Mark-Reset Stack Composition
      - `nested_bump_frame_mark_reset_sound`

    Part 6 — Fail-Closed Negative-Control Counterexamples
      - `neg_escaping_return_ptr_dangles`
      - `neg_escaping_outer_root_dangles`
      - `neg_missing_reset_leaks_arena_frame`
      - `neg_reset_below_mark_corrupts_outer_frame`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/BumpArenaMarkResetSound.lean
-/

namespace ZedVerify.BumpArenaMarkResetSound

/-! ============================================================================
    Part 1: Unified Memory Model, Acyclic DAG Heap, Bump Arena & Non-Escape
    ============================================================================ -/

/-- Memory location: either a long-lived Perceus RC heap cell or a bump-arena slot. -/
inductive Loc where
  | heap (id : Nat)
  | arena (idx : Nat)
  deriving DecidableEq, Repr

/-- Runtime value: either an unboxed integer scalar or a memory location pointer. -/
inductive Val where
  | scalar (v : Int)
  | ptr (loc : Loc)
  deriving DecidableEq, Repr

/-- A Perceus RC heap cell with explicit reference count, scalar payload, and
    child heap pointers. -/
structure Cell where
  rc : Nat
  payload : Int
  children : List Nat
  deriving DecidableEq, Repr

/-- A headerless bump-arena cell (no RC header), carrying a scalar payload and
    child locations (which may borrow outer heap cells or reference earlier
    arena cells). -/
structure ArenaCell where
  payload : Int
  children : List Loc
  deriving DecidableEq, Repr

/-- Total map from heap address to optional live RC cell. -/
abbrev Heap := Nat → Option Cell

/-- Contiguous bump-allocated arena with monotonic bump pointer `top`. -/
structure BumpArena where
  slots : Nat → Option ArenaCell
  top : Nat

/-- Empty bump arena with `top = 0`. -/
def emptyArena : BumpArena :=
  { slots := fun _ => none, top := 0 }

/-- Finite environment mapping register/root slots to optional values. -/
abbrev Env := List (Option Val)

/-- Pointwise heap update at address `p`. -/
def heapUpdate (h : Heap) (p : Nat) (v : Option Cell) : Heap :=
  fun q => if q = p then v else h q

/-- Look up slot `x` in `env`. -/
def envGet : Env → Nat → Option Val
  | [], _ => none
  | v :: _, 0 => v
  | _ :: xs, n + 1 => envGet xs n

/-- Update slot `x` in `env`. -/
def envSet : Env → Nat → Option Val → Env
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: envSet xs n v

/-- Indicator `1` if `o = some (Val.ptr (Loc.heap p))`, else `0`. -/
def optHeapEq (o : Option Val) (p : Nat) : Nat :=
  if o = some (.ptr (.heap p)) then 1 else 0

/-- Number of root references to heap address `p` in `env`. -/
def rootRefs : Env → Nat → Nat
  | [], _ => 0
  | o :: xs, p => optHeapEq o p + rootRefs xs p

/-- Number of occurrences of heap address `p` in a pointer list. -/
def countPtr : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, p => (if x = p then 1 else 0) + countPtr xs p

/-- Extract all heap pointers held in an environment. -/
def envHeapPtrs : Env → List Nat
  | [] => []
  | some (.ptr (.heap p)) :: xs => p :: envHeapPtrs xs
  | _ :: xs => envHeapPtrs xs

/-- Number of heap references to `p` held by cell `q`. -/
def cellRefs (h : Heap) (q p : Nat) : Nat :=
  match h q with
  | none => 0
  | some c => countPtr c.children p

/-- Total number of heap references to `p` from all cells `q < limit`. -/
def heapRefs (h : Heap) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, p => heapRefs h n p + cellRefs h n p

/-- Reference count of cell `q`, or `0` if unallocated/freed. -/
def cellRc (h : Heap) (q : Nat) : Nat :=
  match h q with
  | none => 0
  | some c => c.rc

/-- Sum of reference counts across all cells `q < limit` (drop termination measure). -/
def rcSum (h : Heap) : Nat → Nat
  | 0 => 0
  | n + 1 => rcSum h n + cellRc h n

/-- Count of currently live cells in `h` below `limit`. -/
def liveCount (h : Heap) : Nat → Nat
  | 0 => 0
  | n + 1 => liveCount h n + if (h n).isSome then 1 else 0

/-- Every allocated heap cell index is strictly below `nextId`. -/
def HeapBounded (h : Heap) (nextId : Nat) : Prop :=
  ∀ q, nextId ≤ q → h q = none

/-- Acyclic RC value heap (DAG): every child pointer points strictly below its parent. -/
def HeapDAG (h : Heap) : Prop :=
  ∀ q c ch, h q = some c → ch ∈ c.children → ch < q

/-- Exact Perceus reference-counting invariant with pending-drop worklist `W`. -/
def RcWithWorklist (h : Heap) (nextId : Nat) (env : Env) (W : List Nat) : Prop :=
  ∀ p, match h p with
    | none => rootRefs env p = 0 ∧ heapRefs h nextId p = 0 ∧ countPtr W p = 0
    | some c => c.rc = rootRefs env p + heapRefs h nextId p + countPtr W p ∧ c.rc > 0

/-- Quiescent exact Perceus reference-counting invariant (`W = []`). -/
def RcExact (h : Heap) (nextId : Nat) (env : Env) : Prop :=
  ∀ p, match h p with
    | none => rootRefs env p = 0 ∧ heapRefs h nextId p = 0
    | some c => c.rc = rootRefs env p + heapRefs h nextId p ∧ c.rc > 0

/-- Well-formedness of an outer/quiescent Perceus RC heap with root environment `env`. -/
structure HeapWF (h : Heap) (nextId : Nat) (env : Env) : Prop where
  bounded : HeapBounded h nextId
  dag : HeapDAG h
  rcExact : RcExact h nextId env

/-- Well-formed bump arena: every slot `< top` is live and every slot `≥ top` is empty. -/
def ArenaWF (a : BumpArena) : Prop :=
  (∀ idx, a.top ≤ idx → a.slots idx = none) ∧
  (∀ idx, idx < a.top → a.slots idx ≠ none)

/-- Acyclic bump arena (DAG): every arena child of slot `idx` lies strictly below `idx`. -/
def ArenaDAG (a : BumpArena) : Prop :=
  ∀ idx ac ch, a.slots idx = some ac → Loc.arena ch ∈ ac.children → ch < idx

/-- Every outer-heap reference stored in a bump-arena cell points to a live outer cell `< M`. -/
def ArenaHeapRefsValid (h : Heap) (M : Nat) (a : BumpArena) : Prop :=
  ∀ idx ac p, a.slots idx = some ac → Loc.heap p ∈ ac.children → p < M ∧ h p ≠ none

/-- Full well-formedness of a bump arena relative to outer heap `(h, M)`. -/
structure FullArenaWF (h : Heap) (M : Nat) (a : BumpArena) : Prop where
  wf : ArenaWF a
  dag : ArenaDAG a
  heapRefs : ArenaHeapRefsValid h M a

/-- Validity (non-danglingness) of a location in `(h, M, a)`. -/
def ValidLoc (h : Heap) (M : Nat) (a : BumpArena) : Loc → Prop
  | .heap p => p < M ∧ h p ≠ none
  | .arena idx => idx < a.top ∧ a.slots idx ≠ none

/-- Validity (non-danglingness) of a runtime value in `(h, M, a)`. -/
def ValidVal (h : Heap) (M : Nat) (a : BumpArena) : Val → Prop
  | .scalar _ => True
  | .ptr loc => ValidLoc h M a loc

/-- Validity of an optional register value in `(h, M, a)`. -/
def ValidOptVal (h : Heap) (M : Nat) (a : BumpArena) : Option Val → Prop
  | none => True
  | some v => ValidVal h M a v

/-- Validity of every slot in an environment. -/
def ValidEnv (h : Heap) (M : Nat) (a : BumpArena) (env : Env) : Prop :=
  ∀ i, ValidOptVal h M a (envGet env i)

/-- Formal Non-Escape Predicate on a location: does NOT point into the current
    bump frame `[mark, top)`. -/
def NonEscapingLoc (mark top : Nat) : Loc → Prop
  | .heap _ => True
  | .arena idx => ¬ (mark ≤ idx ∧ idx < top)

/-- Formal Non-Escape Predicate on a value. -/
def NonEscapingVal (mark top : Nat) : Val → Prop
  | .scalar _ => True
  | .ptr loc => NonEscapingLoc mark top loc

/-- Formal Non-Escape Predicate on an optional value. -/
def NonEscapingOptVal (mark top : Nat) : Option Val → Prop
  | none => True
  | some v => NonEscapingVal mark top v

/-- Formal Non-Escape Predicate on an entire environment (e.g., surviving outer roots). -/
def NonEscapingEnv (mark top : Nat) (env : Env) : Prop :=
  ∀ i, NonEscapingOptVal mark top (envGet env i)

/-- Allocate one headerless cell at `a.top` in O(1). -/
def arenaAlloc (a : BumpArena) (ac : ArenaCell) : BumpArena × Nat :=
  let idx := a.top
  ({ slots := fun k => if k = idx then some ac else a.slots k, top := idx + 1 }, idx)

/-- O(1) mark-reset of a bump arena back to `mark`, reclaiming all slots in `[mark, top)`. -/
def bumpReset (a : BumpArena) (mark : Nat) : BumpArena :=
  { slots := fun k => if k < mark then a.slots k else none
    top := mark }

/-- Count of live bump-arena slots in the current frame `[mark, a.top)`. -/
def arenaLiveInFrame (a : BumpArena) (mark : Nat) : Nat :=
  a.top - mark

/-- Deep recursive value tree for observational equivalence of nested DAG values. -/
inductive ValTree where
  | scalar (v : Int)
  | node (payload : Int) (children : List ValTree)
  | dangling
  deriving Repr

/-- Fuel-bounded deep dereference of a location into a `ValTree`. -/
def evalLocTree (h : Heap) (a : BumpArena) : Nat → Loc → ValTree
  | 0, _ => .dangling
  | fuel + 1, .heap p =>
      match h p with
      | none => .dangling
      | some c => .node c.payload (c.children.map (fun ch => evalLocTree h a fuel (.heap ch)))
  | fuel + 1, .arena idx =>
      match a.slots idx with
      | none => .dangling
      | some ac => .node ac.payload (ac.children.map (evalLocTree h a fuel))

/-- Fuel-bounded deep dereference of a `Val` into a `ValTree`. -/
def evalValTree (h : Heap) (a : BumpArena) (fuel : Nat) : Val → ValTree
  | .scalar v => .scalar v
  | .ptr loc => evalLocTree h a fuel loc

/-- Fuel-bounded deep dereference of an `Option Val`. -/
def evalOptValTree (h : Heap) (a : BumpArena) (fuel : Nat) : Option Val → Option ValTree
  | none => none
  | some v => some (evalValTree h a fuel v)

/-- Evaluating a heap location's value tree does not depend on the bump arena. -/
theorem evalLocTree_heap_arena_irrel (h : Heap) (a1 a2 : BumpArena) :
    ∀ (fuel p : Nat), evalLocTree h a1 fuel (.heap p) = evalLocTree h a2 fuel (.heap p)
  | 0, _ => rfl
  | fuel + 1, p => by
      simp only [evalLocTree]
      cases h p with
      | none => rfl
      | some c =>
          dsimp only
          congr 1
          exact List.map_congr_left (fun ch _ => evalLocTree_heap_arena_irrel h a1 a2 fuel ch)

/-- Theorem (Part 1a — `arena_dag_below_mark_closed`):
    In an acyclic bump arena, any cell strictly below `mark` can only reference
    arena children strictly below `mark` (it is closed under non-escape from `[mark, top)`). -/
theorem arena_dag_below_mark_closed
    (a : BumpArena) (hdag : ArenaDAG a) (mark idx : Nat) (ac : ArenaCell)
    (hlt : idx < mark) (hslot : a.slots idx = some ac) :
    ∀ ch ∈ ac.children, NonEscapingLoc mark a.top ch := by
  intro ch hmem
  cases ch with
  | heap _ => trivial
  | arena j =>
      have hj : j < idx := hdag idx ac j hslot hmem
      simp only [NonEscapingLoc]
      omega

/-- Theorem (Part 1b — `bumpReset_preserves_wf_and_reclaims`):
    O(1) `bumpReset` back to `mark ≤ a.top` preserves full arena well-formedness,
    preserves every slot `< mark` verbatim, reclaims every slot `≥ mark` (zero leaks),
    and leaves `arenaLiveInFrame = 0`. -/
theorem bumpReset_preserves_wf_and_reclaims
    (h : Heap) (M : Nat) (a : BumpArena) (hwf : FullArenaWF h M a)
    (mark : Nat) (hle : mark ≤ a.top) :
    let a' := bumpReset a mark
    FullArenaWF h M a' ∧
    a'.top = mark ∧
    arenaLiveInFrame a' mark = 0 ∧
    (∀ idx, idx < mark → a'.slots idx = a.slots idx) ∧
    (∀ idx, mark ≤ idx → a'.slots idx = none) := by
  refine ⟨?_, rfl, by simp [arenaLiveInFrame, bumpReset], ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro idx hge
      dsimp only [bumpReset] at hge ⊢
      have hnot : ¬ (idx < mark) := by omega
      simp [hnot]
    · intro idx hlt
      dsimp only [bumpReset] at hlt ⊢
      simp [hlt, hwf.wf.2 idx (by omega)]
    · intro idx ac ch hslot hmem
      dsimp only [bumpReset] at hslot
      by_cases hlt : idx < mark
      · simp [hlt] at hslot
        exact hwf.dag idx ac ch hslot hmem
      · simp [hlt] at hslot
    · intro idx ac p hslot hmem
      dsimp only [bumpReset] at hslot
      by_cases hlt : idx < mark
      · simp [hlt] at hslot
        exact hwf.heapRefs idx ac p hslot hmem
      · simp [hlt] at hslot
  · intro idx hlt
    simp [bumpReset, hlt]
  · intro idx hge
    have hnot : ¬ (idx < mark) := by omega
    simp [bumpReset, hnot]

/-- Deep value trees of non-escaping valid locations are completely invariant
    under O(1) `bumpReset`. -/
theorem evalLocTree_bumpReset_eq
    (h : Heap) (M : Nat) (a : BumpArena) (hwf : FullArenaWF h M a)
    (mark : Nat) (hle : mark ≤ a.top) :
    ∀ (fuel : Nat) (loc : Loc),
      ValidLoc h M a loc →
      NonEscapingLoc mark a.top loc →
      evalLocTree h (bumpReset a mark) fuel loc = evalLocTree h a fuel loc
  | 0, _, _, _ => rfl
  | fuel + 1, .heap p, _, _ =>
      evalLocTree_heap_arena_irrel h (bumpReset a mark) a (fuel + 1) p
  | fuel + 1, .arena idx, hval, hne => by
      simp only [ValidLoc, NonEscapingLoc] at hval hne
      have hlt : idx < mark := by omega
      simp only [evalLocTree, bumpReset, hlt, ↓reduceIte]
      cases hslot : a.slots idx with
      | none => rfl
      | some ac =>
          dsimp only
          congr 1
          apply List.map_congr_left
          intro ch hmem
          have hchNe : NonEscapingLoc mark a.top ch :=
            arena_dag_below_mark_closed a hwf.dag mark idx ac hlt hslot ch hmem
          have hchVal : ValidLoc h M a ch := by
            cases ch with
            | heap p => exact hwf.heapRefs idx ac p hslot hmem
            | arena j =>
                have hj : j < idx := hwf.dag idx ac j hslot hmem
                exact ⟨by omega, hwf.wf.2 j (by omega)⟩
          exact evalLocTree_bumpReset_eq h M a hwf mark hle fuel ch hchVal hchNe

/-- Theorem (Part 1c — `evalValTree_bumpReset_eq`):
    Deep value trees of non-escaping valid values are invariant under O(1) `bumpReset`. -/
theorem evalValTree_bumpReset_eq
    (h : Heap) (M : Nat) (a : BumpArena) (hwf : FullArenaWF h M a)
    (mark : Nat) (hle : mark ≤ a.top) (fuel : Nat) (v : Val)
    (hval : ValidVal h M a v) (hne : NonEscapingVal mark a.top v) :
    evalValTree h (bumpReset a mark) fuel v = evalValTree h a fuel v := by
  cases v with
  | scalar _ => rfl
  | ptr loc => exact evalLocTree_bumpReset_eq h M a hwf mark hle fuel loc hval hne

/-! ============================================================================
    Part 2: Small-Step Perceus RC Semantics & Cascading Frame-Exit Drop
    ============================================================================ -/

/-- Binary scalar operations for observable computations inside a subgraph frame. -/
inductive BinOp where
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

/-- Evaluate a binary scalar operation. -/
def evalBinOpVal : BinOp → Int → Int → Int
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y

/-- Small-step instructions executed inside a whole-subgraph frame. -/
inductive Instr where
  | loadOuter (outerIdx : Nat)
  | constScalar (v : Int)
  | allocNode (payload : Int) (childRegs : List Nat)
  | readPayload (localIdx : Nat)
  | readChild (localIdx : Nat) (fieldIdx : Nat)
  | dupLocal (localIdx : Nat)
  | clearLocal (localIdx : Nat)
  | evalBinOp (op : BinOp) (lhs rhs : Nat)
  deriving DecidableEq, Repr

/-- Observable event emitted during small-step execution. -/
inductive Obs where
  | readVal (v : Int)
  | computed (v : Int)
  | uaf
  | typeErr
  deriving DecidableEq, Repr

/-- Reference Perceus RC machine state during subgraph execution. -/
structure RcState where
  heap : Heap
  nextId : Nat
  outerEnv : Env
  localEnv : Env
  obs : List Obs
  rcOps : Nat
  allocCount : Nat
  freeCount : Nat

/-- Outer heap preservation invariant: every outer address `< M` preserves its
    liveness, scalar payload, and child pointers throughout the frame. -/
def OuterPreserved (outerHeap : Heap) (M : Nat) (h : Heap) : Prop :=
  ∀ q, q < M →
    (outerHeap q = none → h q = none) ∧
    (∀ c0, outerHeap q = some c0 →
      ∃ c, h q = some c ∧ c.payload = c0.payload ∧ c.children = c0.children)

/-- Increment the reference count of a single heap cell `p` if live. -/
def incRc (h : Heap) (p : Nat) : Heap :=
  match h p with
  | none => h
  | some c => heapUpdate h p (some { c with rc := c.rc + 1 })

/-- Increment reference counts for every pointer in a list. -/
def incRcList (h : Heap) : List Nat → Heap
  | [] => h
  | p :: ps => incRcList (incRc h p) ps

/-- Extract heap pointers from `localEnv` for a list of register indices. -/
def extractHeapPtrs (env : Env) : List Nat → List Nat
  | [] => []
  | r :: rs =>
      match envGet env r with
      | some (.ptr (.heap p)) => p :: extractHeapPtrs env rs
      | _ => extractHeapPtrs env rs

/-- Look up the `idx`-th element of a list. -/
def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGetOpt xs n

/-- Single Perceus cascading-drop step on pending worklist `W`. -/
def dropStep (h : Heap) (W : List Nat) (rcOps freeCount : Nat) :
    Heap × List Nat × Nat × Nat :=
  match W with
  | [] => (h, [], rcOps, freeCount)
  | p :: rest =>
      match h p with
      | none => (h, rest, rcOps, freeCount)
      | some c =>
          if c.rc ≤ 1 then
            (heapUpdate h p none, c.children ++ rest, rcOps + 1, freeCount + 1)
          else
            (heapUpdate h p (some { c with rc := c.rc - 1 }), rest, rcOps + 1, freeCount)

/-- Fuel-bounded Perceus cascading-drop loop. -/
def dropLoop : Nat → Heap → List Nat → Nat → Nat → Heap × List Nat × Nat × Nat
  | 0, h, W, rcOps, freeCount => (h, W, rcOps, freeCount)
  | fuel + 1, h, W, rcOps, freeCount =>
      match W with
      | [] => (h, [], rcOps, freeCount)
      | _ :: _ =>
          let (h', W', rcOps', freeCount') := dropStep h W rcOps freeCount
          dropLoop fuel h' W' rcOps' freeCount'

/-- Single small-step transition of the Reference Perceus RC machine. -/
def stepRc (st : RcState) (instr : Instr) : RcState :=
  match instr with
  | .loadOuter outerIdx =>
      let v := envGet st.outerEnv outerIdx
      match v with
      | some (.ptr (.heap p)) =>
          { st with
            heap := incRc st.heap p
            localEnv := st.localEnv ++ [some (.ptr (.heap p))]
            rcOps := st.rcOps + 1 }
      | _ =>
          { st with localEnv := st.localEnv ++ [v] }
  | .constScalar v =>
      { st with localEnv := st.localEnv ++ [some (.scalar v)] }
  | .allocNode payload childRegs =>
      let childPtrs := extractHeapPtrs st.localEnv childRegs
      let h1 := incRcList st.heap childPtrs
      let newCell : Cell := { rc := 1, payload := payload, children := childPtrs }
      let h2 := heapUpdate h1 st.nextId (some newCell)
      { st with
        heap := h2
        nextId := st.nextId + 1
        localEnv := st.localEnv ++ [some (.ptr (.heap st.nextId))]
        rcOps := st.rcOps + 1 + childPtrs.length
        allocCount := st.allocCount + 1 }
  | .readPayload localIdx =>
      match envGet st.localEnv localIdx with
      | some (.ptr (.heap p)) =>
          match st.heap p with
          | none =>
              { st with
                localEnv := st.localEnv ++ [none]
                obs := st.obs ++ [.uaf] }
          | some c =>
              { st with
                localEnv := st.localEnv ++ [some (.scalar c.payload)]
                obs := st.obs ++ [.readVal c.payload] }
      | _ =>
          { st with
            localEnv := st.localEnv ++ [none]
            obs := st.obs ++ [.typeErr] }
  | .readChild localIdx fieldIdx =>
      match envGet st.localEnv localIdx with
      | some (.ptr (.heap p)) =>
          match st.heap p with
          | none =>
              { st with
                localEnv := st.localEnv ++ [none]
                obs := st.obs ++ [.uaf] }
          | some c =>
              match listGetOpt c.children fieldIdx with
              | none => { st with localEnv := st.localEnv ++ [none] }
              | some ch =>
                  { st with
                    heap := incRc st.heap ch
                    localEnv := st.localEnv ++ [some (.ptr (.heap ch))]
                    rcOps := st.rcOps + 1 }
      | _ =>
          { st with
            localEnv := st.localEnv ++ [none]
            obs := st.obs ++ [.typeErr] }
  | .dupLocal localIdx =>
      let v := envGet st.localEnv localIdx
      match v with
      | some (.ptr (.heap p)) =>
          { st with
            heap := incRc st.heap p
            localEnv := st.localEnv ++ [some (.ptr (.heap p))]
            rcOps := st.rcOps + 1 }
      | _ =>
          { st with localEnv := st.localEnv ++ [v] }
  | .clearLocal localIdx =>
      let old := envGet st.localEnv localIdx
      let localEnv' := envSet st.localEnv localIdx none
      match old with
      | some (.ptr (.heap p)) =>
          let (h', _, rcOps', freeCount') :=
            dropLoop (rcSum st.heap st.nextId) st.heap [p] st.rcOps st.freeCount
          { st with
            heap := h'
            localEnv := localEnv'
            rcOps := rcOps'
            freeCount := freeCount' }
      | _ =>
          { st with localEnv := localEnv' }
  | .evalBinOp op lhs rhs =>
      match envGet st.localEnv lhs, envGet st.localEnv rhs with
      | some (.scalar x), some (.scalar y) =>
          let res := evalBinOpVal op x y
          { st with
            localEnv := st.localEnv ++ [some (.scalar res)]
            obs := st.obs ++ [.computed res] }
      | _, _ =>
          { st with
            localEnv := st.localEnv ++ [none]
            obs := st.obs ++ [.typeErr] }

/-- Execute a list of small-step instructions on the Perceus RC machine. -/
def runRc : List Instr → RcState → RcState
  | [], st => st
  | instr :: rest, st => runRc rest (stepRc st instr)

/-- Perceus RC frame exit: drops all remaining frame-local bindings via cascading `dropLoop`. -/
def exitFrameRc (st : RcState) : RcState :=
  let W := envHeapPtrs st.localEnv
  let (h', _, rcOps', freeCount') :=
    dropLoop (rcSum st.heap st.nextId) st.heap W st.rcOps st.freeCount
  { st with
    heap := h'
    localEnv := []
    rcOps := rcOps'
    freeCount := freeCount' }

/-! ### Arithmetic and Accounting Lemmas for Perceus RC -/

private theorem rootRefs_append (e1 e2 : Env) (p : Nat) :
    rootRefs (e1 ++ e2) p = rootRefs e1 p + rootRefs e2 p := by
  induction e1 with
  | nil => simp [rootRefs]
  | cons x xs ih =>
      simp only [List.cons_append, rootRefs, ih]
      omega

private theorem countPtr_append (l1 l2 : List Nat) (p : Nat) :
    countPtr (l1 ++ l2) p = countPtr l1 p + countPtr l2 p := by
  induction l1 with
  | nil => simp [countPtr]
  | cons x xs ih =>
      simp only [List.cons_append, countPtr, ih]
      omega

private theorem countPtr_pos_of_mem {l : List Nat} {p : Nat} (hmem : p ∈ l) :
    0 < countPtr l p := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
      simp only [countPtr]
      cases hmem with
      | head => simp; omega
      | tail _ htail =>
          have h := ih htail
          omega

private theorem mem_of_countPtr_pos {l : List Nat} {p : Nat} (hpos : 0 < countPtr l p) :
    p ∈ l := by
  induction l with
  | nil => simp [countPtr] at hpos
  | cons x xs ih =>
      simp only [countPtr] at hpos
      by_cases hx : x = p
      · subst hx; exact List.Mem.head _
      · simp [hx] at hpos
        exact List.Mem.tail _ (ih hpos)

private theorem countPtr_envHeapPtrs (env : Env) (p : Nat) :
    countPtr (envHeapPtrs env) p = rootRefs env p := by
  induction env with
  | nil => rfl
  | cons o xs ih =>
      cases o with
      | none => simp [envHeapPtrs, rootRefs, optHeapEq, ih]
      | some v =>
          cases v with
          | scalar _ => simp [envHeapPtrs, rootRefs, optHeapEq, ih]
          | ptr loc =>
              cases loc with
              | arena _ => simp [envHeapPtrs, rootRefs, optHeapEq, ih]
              | heap q =>
                  simp only [envHeapPtrs, countPtr, rootRefs, optHeapEq, ih]
                  by_cases hqp : q = p
                  · subst hqp; simp
                  · have hne : (some (Val.ptr (Loc.heap q)) = some (Val.ptr (Loc.heap p))) ↔ False := by
                      simp [hqp]
                    simp [hqp, hne]

private theorem rootRefs_pos_of_envGet {env : Env} {i p : Nat}
    (hget : envGet env i = some (.ptr (.heap p))) :
    0 < rootRefs env p := by
  induction env generalizing i with
  | nil => simp [envGet] at hget
  | cons o xs ih =>
      cases i with
      | zero =>
          simp only [envGet] at hget
          subst hget
          simp [rootRefs, optHeapEq]; omega
      | succ n =>
          simp only [envGet] at hget
          have h := ih hget
          simp only [rootRefs]
          omega

private theorem rootRefs_envSet_none_hit (env : Env) (i p : Nat)
    (hget : envGet env i = some (.ptr (.heap p))) :
    ∀ q, rootRefs (envSet env i none) q + (if q = p then 1 else 0) = rootRefs env q := by
  induction env generalizing i with
  | nil => simp [envGet] at hget
  | cons o xs ih =>
      cases i with
      | zero =>
          simp only [envGet] at hget
          subst hget
          intro q
          simp only [envSet, rootRefs, optHeapEq]
          by_cases hqp : q = p
          · subst hqp; simp; omega
          · have hne : (some (Val.ptr (Loc.heap p)) = some (Val.ptr (Loc.heap q))) ↔ False := by
              constructor
              · intro h; injection h with h1; injection h1 with h2; injection h2 with h3; exact hqp h3.symm
              · intro hf; exact hf.elim
            simp [hqp, hne]
      | succ n =>
          simp only [envGet] at hget
          intro q
          have h := ih n hget q
          simp only [envSet, rootRefs]
          omega

private theorem rootRefs_envSet_none_miss (env : Env) (i : Nat)
    (hmiss : ∀ p, envGet env i ≠ some (.ptr (.heap p))) :
    ∀ q, rootRefs (envSet env i none) q = rootRefs env q := by
  induction env generalizing i with
  | nil => intro q; rfl
  | cons o xs ih =>
      cases i with
      | zero =>
          simp only [envGet] at hmiss
          intro q
          simp only [envSet, rootRefs, optHeapEq]
          have hne : o ≠ some (.ptr (.heap q)) := hmiss q
          simp [hne]
      | succ n =>
          simp only [envGet] at hmiss
          intro q
          simp only [envSet, rootRefs, ih n hmiss q]

private theorem heapRefs_mono (h : Heap) {n m : Nat} (hle : n ≤ m) (p : Nat) :
    heapRefs h n p ≤ heapRefs h m p := by
  induction m with
  | zero =>
      have hn : n = 0 := by omega
      subst hn; exact Nat.le_refl _
  | succ k ih =>
      by_cases hnk : n ≤ k
      · have h1 := ih hnk
        simp only [heapRefs]
        omega
      · have hnk' : n = k + 1 := by omega
        subst hnk'
        exact Nat.le_refl _

private theorem heapRefs_congr (h1 h2 : Heap) (limit p : Nat)
    (hEq : ∀ q, q < limit → cellRefs h1 q p = cellRefs h2 q p) :
    heapRefs h1 limit p = heapRefs h2 limit p := by
  induction limit with
  | zero => rfl
  | succ k ih =>
      simp only [heapRefs]
      rw [ih (fun q hq => hEq q (by omega)), hEq k (by omega)]

private theorem heapRefs_update_of_ge (h : Heap) (limit q p : Nat) (v : Option Cell)
    (hge : limit ≤ q) :
    heapRefs (heapUpdate h q v) limit p = heapRefs h limit p := by
  apply heapRefs_congr
  intro r hr
  have hne : r ≠ q := by omega
  simp [cellRefs, heapUpdate, hne]

private theorem heapRefs_update_lt (h : Heap) (limit q p : Nat) (v : Option Cell)
    (hlt : q < limit) :
    heapRefs (heapUpdate h q v) limit p + cellRefs h q p =
      heapRefs h limit p + cellRefs (heapUpdate h q v) q p := by
  induction limit with
  | zero => omega
  | succ k ih =>
      simp only [heapRefs]
      by_cases hqk : q = k
      · subst hqk
        rw [heapRefs_update_of_ge h q q p v (Nat.le_refl _)]
        omega
      · have hlt' : q < k := by omega
        have hne : k ≠ q := by omega
        have hcell : cellRefs (heapUpdate h q v) k p = cellRefs h k p := by
          simp [cellRefs, heapUpdate, hne]
        have h1 := ih hlt'
        rw [hcell]
        omega

private theorem rcSum_congr (h1 h2 : Heap) (limit : Nat)
    (hEq : ∀ q, q < limit → cellRc h1 q = cellRc h2 q) :
    rcSum h1 limit = rcSum h2 limit := by
  induction limit with
  | zero => rfl
  | succ k ih =>
      simp only [rcSum]
      rw [ih (fun q hq => hEq q (by omega)), hEq k (by omega)]

private theorem rcSum_update_of_ge (h : Heap) (limit q : Nat) (v : Option Cell)
    (hge : limit ≤ q) :
    rcSum (heapUpdate h q v) limit = rcSum h limit := by
  apply rcSum_congr
  intro r hr
  have hne : r ≠ q := by omega
  simp [cellRc, heapUpdate, hne]

private theorem rcSum_update_lt (h : Heap) (limit q : Nat) (v : Option Cell)
    (hlt : q < limit) :
    rcSum (heapUpdate h q v) limit + cellRc h q =
      rcSum h limit + cellRc (heapUpdate h q v) q := by
  induction limit with
  | zero => omega
  | succ k ih =>
      simp only [rcSum]
      by_cases hqk : q = k
      · subst hqk
        rw [rcSum_update_of_ge h q q v (Nat.le_refl _)]
        omega
      · have hlt' : q < k := by omega
        have hne : k ≠ q := by omega
        have hcell : cellRc (heapUpdate h q v) k = cellRc h k := by
          simp [cellRc, heapUpdate, hne]
        have h1 := ih hlt'
        rw [hcell]
        omega

private theorem cellRc_le_rcSum (h : Heap) (limit q : Nat) (hlt : q < limit) :
    cellRc h q ≤ rcSum h limit := by
  induction limit with
  | zero => omega
  | succ k ih =>
      simp only [rcSum]
      by_cases hqk : q = k
      · subst hqk; omega
      · have := ih (by omega); omega

private theorem liveCount_congr (h1 h2 : Heap) (limit : Nat)
    (hEq : ∀ q, q < limit → (h1 q).isSome = (h2 q).isSome) :
    liveCount h1 limit = liveCount h2 limit := by
  induction limit with
  | zero => rfl
  | succ k ih =>
      simp only [liveCount]
      rw [ih (fun q hq => hEq q (by omega)), hEq k (by omega)]

private theorem liveCount_update_of_ge (h : Heap) (limit q : Nat) (v : Option Cell)
    (hge : limit ≤ q) :
    liveCount (heapUpdate h q v) limit = liveCount h limit := by
  apply liveCount_congr
  intro r hr
  have hne : r ≠ q := by omega
  simp [heapUpdate, hne]

private theorem liveCount_update_lt (h : Heap) (limit q : Nat) (v : Option Cell)
    (hlt : q < limit) :
    liveCount (heapUpdate h q v) limit + (if (h q).isSome then 1 else 0) =
      liveCount h limit + (if v.isSome then 1 else 0) := by
  induction limit with
  | zero => omega
  | succ k ih =>
      simp only [liveCount]
      by_cases hqk : q = k
      · subst hqk
        rw [liveCount_update_of_ge h q q v (Nat.le_refl _)]
        simp [heapUpdate]
        omega
      · have hlt' : q < k := by omega
        have hne : k ≠ q := by omega
        have hcell : (heapUpdate h q v k).isSome = (h k).isSome := by
          simp [heapUpdate, hne]
        have h1 := ih hlt'
        rw [hcell]
        omega

private theorem heapRefs_of_outerPreserved (outerHeap h : Heap) (M p : Nat)
    (hOuter : OuterPreserved outerHeap M h) :
    heapRefs h M p = heapRefs outerHeap M p := by
  apply heapRefs_congr
  intro q hq
  rcases hOuter q hq with ⟨hnone, hsome⟩
  simp only [cellRefs]
  cases h0 : outerHeap q with
  | none =>
      rw [hnone h0]
  | some c0 =>
      rcases hsome c0 h0 with ⟨c, hc, _, hch⟩
      rw [hc]; dsimp only; rw [hch]

private theorem dropStep_preserves
    (outerHeap : Heap) (M : Nat) (outerEnv localEnv : Env)
    (hOuterWF : HeapWF outerHeap M outerEnv)
    (h : Heap) (nextId : Nat) (hM : M ≤ nextId)
    (p : Nat) (rest : List Nat) (rcOps freeCount : Nat)
    (hBnd : HeapBounded h nextId)
    (hDag : HeapDAG h)
    (hRc : RcWithWorklist h nextId (outerEnv ++ localEnv) (p :: rest))
    (hOuter : OuterPreserved outerHeap M h) :
    let res := dropStep h (p :: rest) rcOps freeCount
    let h' := res.1
    let W' := res.2.1
    let freeCount' := res.2.2.2
    HeapBounded h' nextId ∧
    HeapDAG h' ∧
    RcWithWorklist h' nextId (outerEnv ++ localEnv) W' ∧
    OuterPreserved outerHeap M h' ∧
    rcSum h' nextId + 1 = rcSum h nextId ∧
    liveCount h' nextId + freeCount' = liveCount h nextId + freeCount := by
  have hRcP := hRc p
  have hCountPos : 0 < countPtr (p :: rest) p := by simp [countPtr]; omega
  cases hp : h p with
  | none =>
      rw [hp] at hRcP
      omega
  | some c =>
      rw [hp] at hRcP
      have hpLt : p < nextId := by
        by_cases hlt : p < nextId
        · exact hlt
        · have hnone := hBnd p (by omega)
          rw [hp] at hnone
          cases hnone
      have hRcSumUpd : ∀ v, rcSum (heapUpdate h p v) nextId + cellRc h p =
          rcSum h nextId + cellRc (heapUpdate h p v) p :=
        fun v => rcSum_update_lt h nextId p v hpLt
      have hLiveUpd : ∀ v, liveCount (heapUpdate h p v) nextId + (if (h p).isSome then 1 else 0) =
          liveCount h nextId + (if v.isSome then 1 else 0) :=
        fun v => liveCount_update_lt h nextId p v hpLt
      by_cases hrc1 : c.rc ≤ 1
      · -- Free branch: c.rc = 1, so p ≥ M (cannot be an outer cell!)
        have hcRcEq1 : c.rc = 1 := by omega
        have hpGeM : M ≤ p := by
          by_cases hge : M ≤ p
          · exact hge
          · exfalso
            have hltM' : p < M := by omega
            rcases hOuter p hltM' with ⟨hnone0, hsome0⟩
            cases h0 : outerHeap p with
            | none =>
                have := hnone0 h0
                rw [hp] at this; cases this
            | some c0 =>
                have hOuterRcP := hOuterWF.rcExact p
                rw [h0] at hOuterRcP
                have hHeapGe : heapRefs outerHeap M p ≤ heapRefs h nextId p := by
                  rw [← heapRefs_of_outerPreserved outerHeap h M p hOuter]
                  exact heapRefs_mono h hM p
                have hRootApp := rootRefs_append outerEnv localEnv p
                omega
        have hRootZero : rootRefs (outerEnv ++ localEnv) p = 0 := by omega
        have hHeapZero : heapRefs h nextId p = 0 := by omega
        have hRestZero : countPtr rest p = 0 := by
          simp only [countPtr, ↓reduceIte] at hRcP
          omega
        have hSelfChildZero : countPtr c.children p = 0 := by
          by_cases hz : countPtr c.children p = 0
          · exact hz
          · exfalso
            have hpos : 0 < countPtr c.children p := by omega
            have hmem := mem_of_countPtr_pos hpos
            have hlt := hDag p c p hp hmem
            omega
        simp only [dropStep, hp, hrc1, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · -- HeapBounded
          intro q hq
          simp only [heapUpdate]
          by_cases hqp : q = p
          · simp [hqp]
          · simp [hqp, hBnd q hq]
        · -- HeapDAG
          intro q cq ch hq hmem
          simp only [heapUpdate] at hq
          by_cases hqp : q = p
          · simp [hqp] at hq
          · simp [hqp] at hq
            exact hDag q cq ch hq hmem
        · -- RcWithWorklist
          intro q
          have hHeapUpd := heapRefs_update_lt h nextId p q none hpLt
          have hCellOld : cellRefs h p q = countPtr c.children q := by simp [cellRefs, hp]
          have hCellNew : cellRefs (heapUpdate h p none) p q = 0 := by simp [cellRefs, heapUpdate]
          rw [hCellOld, hCellNew] at hHeapUpd
          have hRcQ := hRc q
          by_cases hqp : q = p
          · subst hqp
            simp only [heapUpdate, ↓reduceIte]
            refine ⟨hRootZero, by omega, ?_⟩
            rw [countPtr_append, hSelfChildZero, hRestZero]
          · simp only [heapUpdate, hqp, ↓reduceIte]
            have hCountStep : countPtr (p :: rest) q = countPtr rest q := by
              have hne : p ≠ q := fun heq => hqp heq.symm
              simp [countPtr, hne]
            rw [hCountStep] at hRcQ
            cases hq : h q with
            | none =>
                rw [hq] at hRcQ
                have hChildZero : countPtr c.children q = 0 := by omega
                refine ⟨hRcQ.1, by omega, ?_⟩
                rw [countPtr_append, hChildZero, hRcQ.2.2]
            | some cq =>
                rw [hq] at hRcQ
                refine ⟨?_, hRcQ.2⟩
                rw [countPtr_append]
                omega
        · -- OuterPreserved
          intro q hq
          have hne : q ≠ p := by omega
          have hEq : heapUpdate h p none q = h q := by simp [heapUpdate, hne]
          rw [hEq]
          exact hOuter q hq
        · -- rcSum decreases by 1
          have h1 := hRcSumUpd none
          simp only [cellRc, hp, heapUpdate, ↓reduceIte] at h1
          omega
        · -- liveCount + freeCount preserved
          have h1 := hLiveUpd none
          simp only [hp, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1
          omega
      · -- Decrement branch: c.rc > 1
        simp only [dropStep, hp, hrc1, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · -- HeapBounded
          intro q hq
          have hne : q ≠ p := by omega
          simp [heapUpdate, hne, hBnd q hq]
        · -- HeapDAG
          intro q cq ch hq hmem
          simp only [heapUpdate] at hq
          by_cases hqp : q = p
          · subst hqp
            simp only [↓reduceIte, Option.some.injEq] at hq
            subst hq
            exact hDag q c ch hp hmem
          · simp [hqp] at hq
            exact hDag q cq ch hq hmem
        · -- RcWithWorklist
          intro q
          have hHeapEq : heapRefs (heapUpdate h p (some { c with rc := c.rc - 1 })) nextId q =
              heapRefs h nextId q := by
            apply heapRefs_congr
            intro r _
            simp only [cellRefs, heapUpdate]
            by_cases hrp : r = p
            · subst hrp; simp [hp]
            · simp [hrp]
          rw [hHeapEq]
          have hRcQ := hRc q
          by_cases hqp : q = p
          · subst hqp
            simp only [heapUpdate, ↓reduceIte]
            simp only [countPtr, ↓reduceIte] at hRcP
            refine ⟨by omega, by omega⟩
          · simp only [heapUpdate, hqp, ↓reduceIte]
            have hne : p ≠ q := fun heq => hqp heq.symm
            simp only [countPtr, hne, ↓reduceIte, Nat.zero_add] at hRcQ
            exact hRcQ
        · -- OuterPreserved
          intro q hq
          by_cases hqp : q = p
          · subst hqp
            rcases hOuter q hq with ⟨hnone0, hsome0⟩
            constructor
            · intro h0
              have := hnone0 h0
              rw [hp] at this; cases this
            · intro c0 h0
              rcases hsome0 c0 h0 with ⟨c', hc', hpay, hch⟩
              rw [hp] at hc'
              injection hc' with hcEq
              subst hcEq
              exact ⟨{ c with rc := c.rc - 1 }, by simp [heapUpdate], hpay, hch⟩
          · have hEq : heapUpdate h p (some { c with rc := c.rc - 1 }) q = h q := by
              simp [heapUpdate, hqp]
            rw [hEq]
            exact hOuter q hq
        · -- rcSum decreases by 1
          have h1 := hRcSumUpd (some { c with rc := c.rc - 1 })
          simp only [cellRc, hp, heapUpdate, ↓reduceIte] at h1
          omega
        · -- liveCount + freeCount preserved
          have h1 := hLiveUpd (some { c with rc := c.rc - 1 })
          simp only [hp, Option.isSome_some, ↓reduceIte] at h1
          omega

/-- Theorem (Part 2a — `dropLoop_preserves_wf_and_outer`):
    Running `dropLoop` with `fuel ≥ rcSum h nextId` drains the pending drop
    worklist completely to `[]`, preserves `HeapBounded`, `HeapDAG`, `RcExact`,
    and `OuterPreserved`, and conserves `liveCount + freeCount`. -/
theorem dropLoop_preserves_wf_and_outer
    (outerHeap : Heap) (M : Nat) (outerEnv localEnv : Env)
    (hOuterWF : HeapWF outerHeap M outerEnv) :
    ∀ (fuel : Nat) (h : Heap) (nextId : Nat) (W : List Nat) (rcOps freeCount : Nat),
      M ≤ nextId →
      rcSum h nextId ≤ fuel →
      HeapBounded h nextId →
      HeapDAG h →
      RcWithWorklist h nextId (outerEnv ++ localEnv) W →
      OuterPreserved outerHeap M h →
      let res := dropLoop fuel h W rcOps freeCount
      let h' := res.1
      let W' := res.2.1
      let freeCount' := res.2.2.2
      W' = [] ∧
      HeapBounded h' nextId ∧
      HeapDAG h' ∧
      RcExact h' nextId (outerEnv ++ localEnv) ∧
      OuterPreserved outerHeap M h' ∧
      liveCount h' nextId + freeCount' = liveCount h nextId + freeCount
  | 0, h, nextId, W, rcOps, freeCount, _hM, hFuel, hBnd, hDag, hRc, hOuter => by
      cases W with
      | nil =>
          refine ⟨rfl, hBnd, hDag, ?_, hOuter, rfl⟩
          intro q
          dsimp only [dropLoop]
          have hq := hRc q
          cases hq' : h q with
          | none => rw [hq'] at hq; exact ⟨hq.1, hq.2.1⟩
          | some c =>
              rw [hq'] at hq
              simp only [countPtr, Nat.add_zero] at hq
              exact hq
      | cons p rest =>
          have hRcP := hRc p
          have hCountPos : 0 < countPtr (p :: rest) p := by simp [countPtr]; omega
          cases hp : h p with
          | none => rw [hp] at hRcP; omega
          | some c =>
              rw [hp] at hRcP
              have hpLt : p < nextId := by
                by_cases hlt : p < nextId
                · exact hlt
                · have := hBnd p (by omega)
                  rw [hp] at this; cases this
              have hle := cellRc_le_rcSum h nextId p hpLt
              simp only [cellRc, hp] at hle
              omega
  | fuel + 1, h, nextId, W, rcOps, freeCount, hM, hFuel, hBnd, hDag, hRc, hOuter => by
      cases W with
      | nil =>
          refine ⟨rfl, hBnd, hDag, ?_, hOuter, rfl⟩
          intro q
          dsimp only [dropLoop]
          have hq := hRc q
          cases hq' : h q with
          | none => rw [hq'] at hq; exact ⟨hq.1, hq.2.1⟩
          | some c =>
              rw [hq'] at hq
              simp only [countPtr, Nat.add_zero] at hq
              exact hq
      | cons p rest =>
          have hStep := dropStep_preserves outerHeap M outerEnv localEnv hOuterWF
            h nextId hM p rest rcOps freeCount hBnd hDag hRc hOuter
          rcases hStep with ⟨hBnd1, hDag1, hRc1, hOuter1, hSum1, hLive1⟩
          have hFuel1 : rcSum (dropStep h (p :: rest) rcOps freeCount).1 nextId ≤ fuel := by omega
          have ih := dropLoop_preserves_wf_and_outer outerHeap M outerEnv localEnv hOuterWF
            fuel (dropStep h (p :: rest) rcOps freeCount).1 nextId
            (dropStep h (p :: rest) rcOps freeCount).2.1
            (dropStep h (p :: rest) rcOps freeCount).2.2.1
            (dropStep h (p :: rest) rcOps freeCount).2.2.2
            hM hFuel1 hBnd1 hDag1 hRc1 hOuter1
          rcases ih with ⟨hW2, hBnd2, hDag2, hRc2, hOuter2, hLive2⟩
          dsimp only [dropLoop]
          exact ⟨hW2, hBnd2, hDag2, hRc2, hOuter2, by rw [hLive2, hLive1]⟩

private theorem dropStep_live_subset (h : Heap) (W : List Nat) (rcOps freeCount : Nat) :
    ∀ q c', (dropStep h W rcOps freeCount).1 q = some c' →
      ∃ c, h q = some c ∧ c'.payload = c.payload ∧ c'.children = c.children := by
  intro q c' hq'
  cases W with
  | nil => exact ⟨c', hq', rfl, rfl⟩
  | cons p rest =>
      dsimp only [dropStep] at hq'
      cases hp : h p with
      | none =>
          rw [hp] at hq'
          exact ⟨c', hq', rfl, rfl⟩
      | some cp =>
          rw [hp] at hq'
          dsimp only at hq'
          by_cases hrc : cp.rc ≤ 1
          · simp only [hrc, ↓reduceIte, heapUpdate] at hq'
            by_cases hqp : q = p
            · simp [hqp] at hq'
            · simp [hqp] at hq'
              exact ⟨c', hq', rfl, rfl⟩
          · simp only [hrc, ↓reduceIte, heapUpdate] at hq'
            by_cases hqp : q = p
            · subst hqp
              simp only [↓reduceIte, Option.some.injEq] at hq'
              subst hq'
              exact ⟨cp, hp, rfl, rfl⟩
            · simp [hqp] at hq'
              exact ⟨c', hq', rfl, rfl⟩

private theorem dropLoop_live_subset :
    ∀ (fuel : Nat) (h : Heap) (W : List Nat) (rcOps freeCount : Nat) (q : Nat) (c' : Cell),
      (dropLoop fuel h W rcOps freeCount).1 q = some c' →
      ∃ c, h q = some c ∧ c'.payload = c.payload ∧ c'.children = c.children
  | 0, _, _, _, _, _, _, hq' => ⟨_, hq', rfl, rfl⟩
  | fuel + 1, h, W, rcOps, freeCount, q, c', hq' => by
      cases W with
      | nil => exact ⟨c', hq', rfl, rfl⟩
      | cons p rest =>
          dsimp only [dropLoop] at hq'
          rcases dropLoop_live_subset fuel
            (dropStep h (p :: rest) rcOps freeCount).1
            (dropStep h (p :: rest) rcOps freeCount).2.1
            (dropStep h (p :: rest) rcOps freeCount).2.2.1
            (dropStep h (p :: rest) rcOps freeCount).2.2.2 q c' hq' with ⟨c1, hc1, hp1, hch1⟩
          rcases dropStep_live_subset h (p :: rest) rcOps freeCount q c1 hc1 with ⟨c0, hc0, hp0, hch0⟩
          exact ⟨c0, hc0, hp1.trans hp0, hch1.trans hch0⟩

/-! ### Helper Lemmas for `incRc`, `incRcList`, and `stepRc` -/

private theorem incRc_preserves_all
    (outerHeap : Heap) (M : Nat) (h : Heap) (nextId p : Nat) (c : Cell)
    (hp : h p = some c)
    (hBnd : HeapBounded h nextId)
    (hDag : HeapDAG h)
    (hOuter : OuterPreserved outerHeap M h) :
    let h' := incRc h p
    HeapBounded h' nextId ∧
    HeapDAG h' ∧
    OuterPreserved outerHeap M h' ∧
    liveCount h' nextId = liveCount h nextId ∧
    (∀ q, heapRefs h' nextId q = heapRefs h nextId q) ∧
    (∀ q, q ≠ p → h' q = h q) ∧
    h' p = some { c with rc := c.rc + 1 } := by
  have hpLt : p < nextId := by
    by_cases hlt : p < nextId
    · exact hlt
    · have := hBnd p (by omega)
      rw [hp] at this; cases this
  have hDef : incRc h p = heapUpdate h p (some { c with rc := c.rc + 1 }) := by
    simp [incRc, hp]
  rw [hDef]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by simp [heapUpdate]⟩
  · intro q hq
    have hne : q ≠ p := by omega
    simp [heapUpdate, hne, hBnd q hq]
  · intro q cq ch hq hmem
    simp only [heapUpdate] at hq
    by_cases hqp : q = p
    · subst hqp
      simp only [↓reduceIte, Option.some.injEq] at hq
      subst hq
      exact hDag q c ch hp hmem
    · simp [hqp] at hq
      exact hDag q cq ch hq hmem
  · intro q hq
    by_cases hqp : q = p
    · subst hqp
      rcases hOuter q hq with ⟨hnone0, hsome0⟩
      constructor
      · intro h0
        have := hnone0 h0
        rw [hp] at this; cases this
      · intro c0 h0
        rcases hsome0 c0 h0 with ⟨c', hc', hpay, hch⟩
        rw [hp] at hc'
        injection hc' with hcEq
        subst hcEq
        exact ⟨{ c with rc := c.rc + 1 }, by simp [heapUpdate], hpay, hch⟩
    · simp only [heapUpdate, hqp, ↓reduceIte]
      exact hOuter q hq
  · apply liveCount_congr
    intro q _
    by_cases hqp : q = p
    · subst hqp; simp [heapUpdate, hp]
    · simp [heapUpdate, hqp]
  · intro q
    apply heapRefs_congr
    intro r _
    simp only [cellRefs, heapUpdate]
    by_cases hrp : r = p
    · subst hrp; simp [hp]
    · simp [hrp]
  · intro q hqp
    simp [heapUpdate, hqp]

private theorem incRcList_preserves
    (outerHeap : Heap) (M : Nat) (nextId : Nat) :
    ∀ (ps : List Nat) (h : Heap),
      (∀ p ∈ ps, h p ≠ none) →
      HeapBounded h nextId →
      HeapDAG h →
      OuterPreserved outerHeap M h →
      let h' := incRcList h ps
      HeapBounded h' nextId ∧
      HeapDAG h' ∧
      OuterPreserved outerHeap M h' ∧
      liveCount h' nextId = liveCount h nextId ∧
      (∀ q, heapRefs h' nextId q = heapRefs h nextId q) ∧
      (∀ q, match h q with
        | none => h' q = none
        | some c => h' q = some { c with rc := c.rc + countPtr ps q })
  | [], h, _, hBnd, hDag, hOuter => by
      refine ⟨hBnd, hDag, hOuter, rfl, fun _ => rfl, ?_⟩
      intro q
      cases hq : h q <;> simp [incRcList, countPtr, hq]
  | p :: rest, h, hLive, hBnd, hDag, hOuter => by
      have hpLive : h p ≠ none := hLive p (List.Mem.head _)
      cases hp : h p with
      | none => exact (hpLive hp).elim
      | some c =>
          rcases incRc_preserves_all outerHeap M h nextId p c hp hBnd hDag hOuter with
            ⟨hBnd1, hDag1, hOuter1, hLive1, hHeap1, hOther1, hAtP1⟩
          have hLiveRest : ∀ q ∈ rest, incRc h p q ≠ none := by
            intro q hq
            by_cases hqp : q = p
            · subst hqp; rw [hAtP1]; simp
            · rw [hOther1 q hqp]; exact hLive q (List.Mem.tail _ hq)
          rcases incRcList_preserves outerHeap M nextId rest (incRc h p) hLiveRest hBnd1 hDag1 hOuter1 with
            ⟨hBnd2, hDag2, hOuter2, hLive2, hHeap2, hCells2⟩
          refine ⟨hBnd2, hDag2, hOuter2, by dsimp only [incRcList]; rw [hLive2, hLive1],
            fun q => by dsimp only [incRcList]; rw [hHeap2 q, hHeap1 q], ?_⟩
          intro q
          have hq2 := hCells2 q
          by_cases hqp : q = p
          · subst hqp
            rw [hAtP1] at hq2
            rw [hp]
            dsimp only [incRcList]
            simp only [countPtr, ↓reduceIte]
            rw [hq2]
            dsimp only
            congr 1; congr 1; omega
          · have hne : p ≠ q := fun heq => hqp heq.symm
            rw [hOther1 q hqp] at hq2
            simp only [incRcList, countPtr, hne, ↓reduceIte, Nat.zero_add]
            exact hq2

private theorem extractHeapPtrs_mem_env {env : Env} :
    ∀ {regs : List Nat} {p : Nat},
      p ∈ extractHeapPtrs env regs → ∃ r, envGet env r = some (.ptr (.heap p))
  | [], _, hmem => by simp [extractHeapPtrs] at hmem
  | r :: rs, p, hmem => by
      simp only [extractHeapPtrs] at hmem
      cases hget : envGet env r with
      | none =>
          rw [hget] at hmem
          exact extractHeapPtrs_mem_env hmem
      | some v =>
          rw [hget] at hmem
          cases v with
          | scalar _ => exact extractHeapPtrs_mem_env hmem
          | ptr loc =>
              cases loc with
              | arena _ => exact extractHeapPtrs_mem_env hmem
              | heap q =>
                  cases hmem with
                  | head => exact ⟨r, hget⟩
                  | tail _ htail => exact extractHeapPtrs_mem_env htail

private theorem listGetOpt_mem {α : Type} :
    ∀ {l : List α} {idx : Nat} {x : α}, listGetOpt l idx = some x → x ∈ l
  | [], _, _, h => by simp [listGetOpt] at h
  | y :: ys, 0, x, h => by
      simp only [listGetOpt, Option.some.injEq] at h
      subst h; exact List.Mem.head _
  | _ :: ys, n + 1, x, h => List.Mem.tail _ (listGetOpt_mem h)

/-- Full Perceus RC frame invariant maintained at every small step during a frame. -/
structure RcFrameInv (outerHeap : Heap) (M : Nat) (st : RcState) : Prop where
  leNextId : M ≤ st.nextId
  bounded : HeapBounded st.heap st.nextId
  dag : HeapDAG st.heap
  rcExact : RcExact st.heap st.nextId (st.outerEnv ++ st.localEnv)
  outerPres : OuterPreserved outerHeap M st.heap
  liveCons : liveCount st.heap st.nextId + st.freeCount = liveCount outerHeap M + st.allocCount

private theorem pushNonHeap_preserves_inv
    (outerHeap : Heap) (M : Nat) (st : RcState) (v : Option Val) (obs' : List Obs)
    (hInv : RcFrameInv outerHeap M st)
    (hNotHeap : ∀ p, v ≠ some (.ptr (.heap p))) :
    RcFrameInv outerHeap M { st with localEnv := st.localEnv ++ [v], obs := obs' } := by
  refine ⟨hInv.leNextId, hInv.bounded, hInv.dag, ?_, hInv.outerPres, hInv.liveCons⟩
  intro q
  dsimp only
  have hRoot : rootRefs (st.outerEnv ++ (st.localEnv ++ [v])) q =
      rootRefs (st.outerEnv ++ st.localEnv) q := by
    rw [rootRefs_append, rootRefs_append, rootRefs_append]
    have hne : v ≠ some (.ptr (.heap q)) := hNotHeap q
    simp [rootRefs, optHeapEq, hne]
  rw [hRoot]
  exact hInv.rcExact q

private theorem pushHeap_preserves_inv
    (outerHeap : Heap) (M : Nat) (st : RcState) (p : Nat)
    (hInv : RcFrameInv outerHeap M st)
    (hLive : st.heap p ≠ none) :
    RcFrameInv outerHeap M
      { st with
        heap := incRc st.heap p
        localEnv := st.localEnv ++ [some (.ptr (.heap p))]
        rcOps := st.rcOps + 1 } := by
  cases hp : st.heap p with
  | none => exact (hLive hp).elim
  | some c =>
      rcases incRc_preserves_all outerHeap M st.heap st.nextId p c hp
        hInv.bounded hInv.dag hInv.outerPres with
        ⟨hBnd1, hDag1, hOuter1, hLive1, hHeap1, hOther1, hAtP1⟩
      refine ⟨hInv.leNextId, hBnd1, hDag1, ?_, hOuter1, by dsimp only; rw [hLive1]; exact hInv.liveCons⟩
      intro q
      dsimp only
      rw [hHeap1 q]
      have hRoot : rootRefs (st.outerEnv ++ (st.localEnv ++ [some (.ptr (.heap p))])) q =
          rootRefs (st.outerEnv ++ st.localEnv) q + (if p = q then 1 else 0) := by
        rw [rootRefs_append, rootRefs_append, rootRefs_append]
        simp only [rootRefs, optHeapEq, Nat.add_zero]
        by_cases hpq : p = q
        · subst hpq; simp; omega
        · have hne : (some (Val.ptr (Loc.heap p)) = some (Val.ptr (Loc.heap q))) ↔ False := by
            constructor
            · intro h; injection h with h1; injection h1 with h2; injection h2 with h3; exact hpq h3
            · intro hf; exact hf.elim
          simp [hpq, hne]
      rw [hRoot]
      have hq := hInv.rcExact q
      by_cases hqp : q = p
      · subst hqp
        rw [hAtP1]
        rw [hp] at hq
        simp only [↓reduceIte]
        exact ⟨by omega, by omega⟩
      · have hne : p ≠ q := fun heq => hqp heq.symm
        rw [hOther1 q hqp]
        simp only [hne, ↓reduceIte, Nat.add_zero]
        exact hq

/-- Theorem (Part 2b — `stepRc_preserves_wf_and_outer`):
    Every small-step Perceus RC instruction preserves `RcFrameInv` (boundedness,
    DAG acyclicity, exact reference counts, outer-heap preservation, and exact
    `liveCount + freeCount = liveCount_0 + allocCount` conservation). -/
theorem stepRc_preserves_wf_and_outer
    (outerHeap : Heap) (M : Nat) (st : RcState) (instr : Instr)
    (hOuterWF : HeapWF outerHeap M st.outerEnv)
    (hInv : RcFrameInv outerHeap M st) :
    RcFrameInv outerHeap M (stepRc st instr) := by
  cases instr with
  | loadOuter outerIdx =>
      dsimp only [stepRc]
      cases hget : envGet st.outerEnv outerIdx with
      | none =>
          exact pushNonHeap_preserves_inv outerHeap M st none st.obs hInv (fun _ h => by cases h)
      | some v =>
          cases v with
          | scalar s =>
              exact pushNonHeap_preserves_inv outerHeap M st (some (.scalar s)) st.obs hInv (fun _ h => by cases h)
          | ptr loc =>
              cases loc with
              | arena idx =>
                  exact pushNonHeap_preserves_inv outerHeap M st (some (.ptr (.arena idx))) st.obs hInv (fun _ h => by cases h)
              | heap p =>
                  apply pushHeap_preserves_inv outerHeap M st p hInv
                  have hpos := rootRefs_pos_of_envGet hget
                  have hq := hInv.rcExact p
                  intro hnone
                  rw [hnone] at hq
                  have happ := rootRefs_append st.outerEnv st.localEnv p
                  omega
  | constScalar v =>
      dsimp only [stepRc]
      exact pushNonHeap_preserves_inv outerHeap M st (some (.scalar v)) st.obs hInv (fun _ h => by cases h)
  | allocNode payload childRegs =>
      dsimp only [stepRc]
      let childPtrs := extractHeapPtrs st.localEnv childRegs
      have hChildrenLive : ∀ p ∈ childPtrs, st.heap p ≠ none := by
        intro p hp
        rcases extractHeapPtrs_mem_env hp with ⟨r, hr⟩
        have hpos := rootRefs_pos_of_envGet hr
        have hq := hInv.rcExact p
        intro hnone
        rw [hnone] at hq
        have happ := rootRefs_append st.outerEnv st.localEnv p
        omega
      rcases incRcList_preserves outerHeap M st.nextId childPtrs st.heap hChildrenLive
        hInv.bounded hInv.dag hInv.outerPres with
        ⟨hBnd1, hDag1, hOuter1, hLive1, hHeap1, hCells1⟩
      let h1 := incRcList st.heap childPtrs
      let newCell : Cell := { rc := 1, payload := payload, children := childPtrs }
      let h2 := heapUpdate h1 st.nextId (some newCell)
      have hNextNone : st.heap st.nextId = none := hInv.bounded st.nextId (Nat.le_refl _)
      refine ⟨by dsimp only; have := hInv.leNextId; omega, ?_, ?_, ?_, ?_, ?_⟩
      · -- HeapBounded
        intro q hq
        dsimp only at hq ⊢
        have hne : q ≠ st.nextId := by omega
        simp only [heapUpdate, hne, ↓reduceIte]
        exact hBnd1 q (by omega)
      · -- HeapDAG
        intro q cq ch hq hmem
        dsimp only at hq
        simp only [heapUpdate] at hq
        by_cases hqn : q = st.nextId
        · subst hqn
          simp only [↓reduceIte, Option.some.injEq] at hq
          subst hq
          have hchLive : st.heap ch ≠ none := hChildrenLive ch hmem
          by_cases hlt : ch < st.nextId
          · exact hlt
          · exact (hchLive (hInv.bounded ch (by omega))).elim
        · simp [hqn] at hq
          exact hDag1 q cq ch hq hmem
      · -- RcExact
        intro q
        dsimp only
        have hRoot : rootRefs (st.outerEnv ++ (st.localEnv ++ [some (.ptr (.heap st.nextId))])) q =
            rootRefs (st.outerEnv ++ st.localEnv) q + (if st.nextId = q then 1 else 0) := by
          rw [rootRefs_append, rootRefs_append, rootRefs_append]
          simp only [rootRefs, optHeapEq, Nat.add_zero]
          by_cases hnq : st.nextId = q
          · subst hnq; simp; omega
          · have hne : (some (Val.ptr (Loc.heap st.nextId)) = some (Val.ptr (Loc.heap q))) ↔ False := by
              constructor
              · intro h; injection h with h1'; injection h1' with h2'; injection h2' with h3'; exact hnq h3'
              · intro hf; exact hf.elim
            simp [hnq, hne]
        rw [hRoot]
        have hHeap2 : heapRefs h2 (st.nextId + 1) q =
            heapRefs st.heap st.nextId q + countPtr childPtrs q := by
          simp only [heapRefs]
          rw [heapRefs_update_of_ge h1 st.nextId st.nextId q (some newCell) (Nat.le_refl _)]
          rw [hHeap1 q]
          simp [h2, cellRefs, heapUpdate, newCell]
        change match h2 q with
          | none => rootRefs (st.outerEnv ++ st.localEnv) q + (if st.nextId = q then 1 else 0) = 0 ∧
              heapRefs h2 (st.nextId + 1) q = 0
          | some c => c.rc = rootRefs (st.outerEnv ++ st.localEnv) q + (if st.nextId = q then 1 else 0) +
              heapRefs h2 (st.nextId + 1) q ∧ c.rc > 0
        rw [hHeap2]
        by_cases hqn : q = st.nextId
        · subst hqn
          simp only [h2, heapUpdate, ↓reduceIte]
          have hRcNext := hInv.rcExact st.nextId
          rw [hNextNone] at hRcNext
          have hChildSelfZero : countPtr childPtrs st.nextId = 0 := by
            by_cases hz : countPtr childPtrs st.nextId = 0
            · exact hz
            · exfalso
              have hpos : 0 < countPtr childPtrs st.nextId := Nat.pos_of_ne_zero hz
              have hmem := mem_of_countPtr_pos hpos
              exact hChildrenLive st.nextId hmem hNextNone
          simp only [newCell]
          refine ⟨by omega, by omega⟩
        · have hne : st.nextId ≠ q := fun heq => hqn heq.symm
          simp only [h2, heapUpdate, hqn, hne, ↓reduceIte, Nat.add_zero]
          have hRcQ := hInv.rcExact q
          have hCellQ := hCells1 q
          cases hq0 : st.heap q with
          | none =>
              rw [hq0] at hRcQ hCellQ
              dsimp only [h1]
              rw [hCellQ]
              have hChildZero : countPtr childPtrs q = 0 := by
                by_cases hz : countPtr childPtrs q = 0
                · exact hz
                · exfalso
                  have hpos : 0 < countPtr childPtrs q := Nat.pos_of_ne_zero hz
                  have hmem := mem_of_countPtr_pos hpos
                  exact hChildrenLive q hmem hq0
              exact ⟨hRcQ.1, by omega⟩
          | some cq =>
              rw [hq0] at hRcQ hCellQ
              dsimp only [h1]
              rw [hCellQ]
              dsimp only
              exact ⟨by omega, by omega⟩
      · -- OuterPreserved
        intro q hq
        dsimp only
        have hne : q ≠ st.nextId := by have := hInv.leNextId; omega
        have hEq : h2 q = h1 q := by simp [h2, heapUpdate, hne]
        change (outerHeap q = none → h2 q = none) ∧
          (∀ c0, outerHeap q = some c0 → ∃ c, h2 q = some c ∧ c.payload = c0.payload ∧ c.children = c0.children)
        rw [hEq]
        exact hOuter1 q hq
      · -- liveCount conservation
        dsimp only
        change liveCount h2 (st.nextId + 1) + st.freeCount = liveCount outerHeap M + (st.allocCount + 1)
        simp only [liveCount]
        rw [liveCount_update_of_ge h1 st.nextId st.nextId (some newCell) (Nat.le_refl _)]
        simp only [h2, heapUpdate, ↓reduceIte, Option.isSome_some]
        dsimp only [h1]
        rw [hLive1]
        have := hInv.liveCons
        omega
  | readPayload localIdx =>
      dsimp only [stepRc]
      cases envGet st.localEnv localIdx with
      | none =>
          exact pushNonHeap_preserves_inv outerHeap M st none (st.obs ++ [.typeErr]) hInv (fun _ h => by cases h)
      | some v =>
          cases v with
          | scalar _ =>
              exact pushNonHeap_preserves_inv outerHeap M st none (st.obs ++ [.typeErr]) hInv (fun _ h => by cases h)
          | ptr loc =>
              cases loc with
              | arena _ =>
                  exact pushNonHeap_preserves_inv outerHeap M st none (st.obs ++ [.typeErr]) hInv (fun _ h => by cases h)
              | heap p =>
                  dsimp only
                  cases st.heap p with
                  | none =>
                      exact pushNonHeap_preserves_inv outerHeap M st none (st.obs ++ [.uaf]) hInv (fun _ h => by cases h)
                  | some c =>
                      exact pushNonHeap_preserves_inv outerHeap M st (some (.scalar c.payload))
                        (st.obs ++ [.readVal c.payload]) hInv (fun _ h => by cases h)
  | readChild localIdx fieldIdx =>
      dsimp only [stepRc]
      cases hget : envGet st.localEnv localIdx with
      | none =>
          exact pushNonHeap_preserves_inv outerHeap M st none (st.obs ++ [.typeErr]) hInv (fun _ h => by cases h)
      | some v =>
          cases v with
          | scalar _ =>
              exact pushNonHeap_preserves_inv outerHeap M st none (st.obs ++ [.typeErr]) hInv (fun _ h => by cases h)
          | ptr loc =>
              cases loc with
              | arena _ =>
                  exact pushNonHeap_preserves_inv outerHeap M st none (st.obs ++ [.typeErr]) hInv (fun _ h => by cases h)
              | heap p =>
                  dsimp only
                  cases hp : st.heap p with
                  | none =>
                      exact pushNonHeap_preserves_inv outerHeap M st none (st.obs ++ [.uaf]) hInv (fun _ h => by cases h)
                  | some c =>
                      dsimp only
                      cases hch : listGetOpt c.children fieldIdx with
                      | none =>
                          exact pushNonHeap_preserves_inv outerHeap M st none st.obs hInv (fun _ h => by cases h)
                      | some ch =>
                          apply pushHeap_preserves_inv outerHeap M st ch hInv
                          have hmem := listGetOpt_mem hch
                          have hpLt : p < st.nextId := by
                            by_cases hlt : p < st.nextId
                            · exact hlt
                            · have := hInv.bounded p (by omega)
                              rw [hp] at this; cases this
                          have hCellPos : 0 < cellRefs st.heap p ch := by
                            simp only [cellRefs, hp]
                            exact countPtr_pos_of_mem hmem
                          have hHeapPos : 0 < heapRefs st.heap st.nextId ch := by
                            have h1 : heapRefs st.heap (p + 1) ch ≤ heapRefs st.heap st.nextId ch :=
                              heapRefs_mono st.heap (by omega) ch
                            simp only [heapRefs] at h1
                            omega
                          have hRcQ := hInv.rcExact ch
                          intro hnone
                          rw [hnone] at hRcQ
                          omega
  | dupLocal localIdx =>
      dsimp only [stepRc]
      cases hget : envGet st.localEnv localIdx with
      | none =>
          exact pushNonHeap_preserves_inv outerHeap M st none st.obs hInv (fun _ h => by cases h)
      | some v =>
          cases v with
          | scalar s =>
              exact pushNonHeap_preserves_inv outerHeap M st (some (.scalar s)) st.obs hInv (fun _ h => by cases h)
          | ptr loc =>
              cases loc with
              | arena idx =>
                  exact pushNonHeap_preserves_inv outerHeap M st (some (.ptr (.arena idx))) st.obs hInv (fun _ h => by cases h)
              | heap p =>
                  apply pushHeap_preserves_inv outerHeap M st p hInv
                  have hpos := rootRefs_pos_of_envGet hget
                  have hq := hInv.rcExact p
                  intro hnone
                  rw [hnone] at hq
                  have happ := rootRefs_append st.outerEnv st.localEnv p
                  omega
  | clearLocal localIdx =>
      dsimp only [stepRc]
      cases hget : envGet st.localEnv localIdx with
      | none =>
          have hMiss : ∀ p, envGet st.localEnv localIdx ≠ some (.ptr (.heap p)) := by
            intro p h; rw [hget] at h; cases h
          refine ⟨hInv.leNextId, hInv.bounded, hInv.dag, ?_, hInv.outerPres, hInv.liveCons⟩
          intro q
          rw [rootRefs_append, rootRefs_envSet_none_miss st.localEnv localIdx hMiss q, ← rootRefs_append]
          exact hInv.rcExact q
      | some v =>
          cases v with
          | scalar _ =>
              have hMiss : ∀ p, envGet st.localEnv localIdx ≠ some (.ptr (.heap p)) := by
                intro p h; rw [hget] at h; cases h
              refine ⟨hInv.leNextId, hInv.bounded, hInv.dag, ?_, hInv.outerPres, hInv.liveCons⟩
              intro q
              rw [rootRefs_append, rootRefs_envSet_none_miss st.localEnv localIdx hMiss q, ← rootRefs_append]
              exact hInv.rcExact q
          | ptr loc =>
              cases loc with
              | arena _ =>
                  have hMiss : ∀ p, envGet st.localEnv localIdx ≠ some (.ptr (.heap p)) := by
                    intro p h; rw [hget] at h; cases h
                  refine ⟨hInv.leNextId, hInv.bounded, hInv.dag, ?_, hInv.outerPres, hInv.liveCons⟩
                  intro q
                  rw [rootRefs_append, rootRefs_envSet_none_miss st.localEnv localIdx hMiss q, ← rootRefs_append]
                  exact hInv.rcExact q
              | heap p =>
                  have hRcW : RcWithWorklist st.heap st.nextId
                      (st.outerEnv ++ envSet st.localEnv localIdx none) [p] := by
                    intro q
                    have hHit := rootRefs_envSet_none_hit st.localEnv localIdx p hget q
                    have hApp1 := rootRefs_append st.outerEnv (envSet st.localEnv localIdx none) q
                    have hApp2 := rootRefs_append st.outerEnv st.localEnv q
                    have hCount : countPtr [p] q = if q = p then 1 else 0 := by
                      simp only [countPtr, Nat.add_zero]
                      by_cases hqp : q = p
                      · subst hqp; simp
                      · have hne : p ≠ q := fun heq => hqp heq.symm
                        simp [hqp, hne]
                    have hq := hInv.rcExact q
                    cases hsq : st.heap q with
                    | none => rw [hsq] at hq; refine ⟨by omega, hq.2, by omega⟩
                    | some c => rw [hsq] at hq; exact ⟨by omega, hq.2⟩
                  have hLoop := dropLoop_preserves_wf_and_outer outerHeap M st.outerEnv
                    (envSet st.localEnv localIdx none) hOuterWF
                    (rcSum st.heap st.nextId) st.heap st.nextId [p] st.rcOps st.freeCount
                    hInv.leNextId (Nat.le_refl _) hInv.bounded hInv.dag hRcW hInv.outerPres
                  rcases hLoop with ⟨_, hBnd', hDag', hRc', hOuter', hLive'⟩
                  dsimp only
                  exact ⟨hInv.leNextId, hBnd', hDag', hRc', hOuter', by dsimp only; rw [hLive', hInv.liveCons]⟩
  | evalBinOp op lhs rhs =>
      dsimp only [stepRc]
      cases envGet st.localEnv lhs with
      | none =>
          exact pushNonHeap_preserves_inv outerHeap M st none (st.obs ++ [.typeErr]) hInv (fun _ h => by cases h)
      | some v1 =>
          cases v1 with
          | ptr _ =>
              exact pushNonHeap_preserves_inv outerHeap M st none (st.obs ++ [.typeErr]) hInv (fun _ h => by cases h)
          | scalar x =>
              cases envGet st.localEnv rhs with
              | none =>
                  exact pushNonHeap_preserves_inv outerHeap M st none (st.obs ++ [.typeErr]) hInv (fun _ h => by cases h)
              | some v2 =>
                  cases v2 with
                  | ptr _ =>
                      exact pushNonHeap_preserves_inv outerHeap M st none (st.obs ++ [.typeErr]) hInv (fun _ h => by cases h)
                  | scalar y =>
                      exact pushNonHeap_preserves_inv outerHeap M st
                        (some (.scalar (evalBinOpVal op x y)))
                        (st.obs ++ [.computed (evalBinOpVal op x y)]) hInv (fun _ h => by cases h)

/-- Multi-step preservation: `stepRc` never modifies `outerEnv`. -/
private theorem stepRc_outerEnv (st : RcState) (instr : Instr) :
    (stepRc st instr).outerEnv = st.outerEnv := by
  cases instr with
  | loadOuter i =>
      dsimp only [stepRc]
      cases envGet st.outerEnv i with
      | none => rfl
      | some v => cases v with
        | scalar _ => rfl
        | ptr loc => cases loc <;> rfl
  | constScalar _ => rfl
  | allocNode _ _ => rfl
  | readPayload i =>
      dsimp only [stepRc]
      cases envGet st.localEnv i with
      | none => rfl
      | some v => cases v with
        | scalar _ => rfl
        | ptr loc => cases loc with
          | arena _ => rfl
          | heap p => dsimp only; cases st.heap p <;> rfl
  | readChild i f =>
      dsimp only [stepRc]
      cases envGet st.localEnv i with
      | none => rfl
      | some v => cases v with
        | scalar _ => rfl
        | ptr loc => cases loc with
          | arena _ => rfl
          | heap p => dsimp only; cases st.heap p with
            | none => rfl
            | some c => dsimp only; cases listGetOpt c.children f <;> rfl
  | dupLocal i =>
      dsimp only [stepRc]
      cases envGet st.localEnv i with
      | none => rfl
      | some v => cases v with
        | scalar _ => rfl
        | ptr loc => cases loc <;> rfl
  | clearLocal i =>
      dsimp only [stepRc]
      cases envGet st.localEnv i with
      | none => rfl
      | some v => cases v with
        | scalar _ => rfl
        | ptr loc => cases loc <;> rfl
  | evalBinOp _ l r =>
      dsimp only [stepRc]
      cases envGet st.localEnv l with
      | none => rfl
      | some v1 => cases v1 with
        | ptr _ => rfl
        | scalar _ => cases envGet st.localEnv r with
          | none => rfl
          | some v2 => cases v2 <;> rfl

/-- Theorem (Part 2c — `runRc_preserves_wf_and_outer`):
    Executing any instruction sequence `prog` on the Perceus RC machine preserves
    `RcFrameInv` and leaves `outerEnv` unchanged. -/
theorem runRc_preserves_wf_and_outer
    (outerHeap : Heap) (M : Nat) :
    ∀ (prog : List Instr) (st : RcState),
      HeapWF outerHeap M st.outerEnv →
      RcFrameInv outerHeap M st →
      RcFrameInv outerHeap M (runRc prog st) ∧ (runRc prog st).outerEnv = st.outerEnv
  | [], st, _, hInv => ⟨hInv, rfl⟩
  | instr :: rest, st, hOuterWF, hInv => by
      have hOutEq : (stepRc st instr).outerEnv = st.outerEnv := stepRc_outerEnv st instr
      have hInv1 := stepRc_preserves_wf_and_outer outerHeap M st instr hOuterWF hInv
      have hOuterWF1 : HeapWF outerHeap M (stepRc st instr).outerEnv := by
        rw [hOutEq]; exact hOuterWF
      rcases runRc_preserves_wf_and_outer outerHeap M rest (stepRc st instr) hOuterWF1 hInv1 with
        ⟨hInv2, hOut2⟩
      exact ⟨hInv2, by dsimp only [runRc]; rw [hOut2, hOutEq]⟩

/-- Helper: `exitFrameRc` preserves `RcFrameInv` with empty `localEnv = []`. -/
private theorem exitFrameRc_inv
    (outerHeap : Heap) (M : Nat) (st : RcState)
    (hOuterWF : HeapWF outerHeap M st.outerEnv)
    (hInv : RcFrameInv outerHeap M st) :
    let st' := exitFrameRc st
    st'.localEnv = [] ∧
    st'.outerEnv = st.outerEnv ∧
    st'.nextId = st.nextId ∧
    st'.allocCount = st.allocCount ∧
    st'.obs = st.obs ∧
    HeapBounded st'.heap st'.nextId ∧
    HeapDAG st'.heap ∧
    RcExact st'.heap st'.nextId st.outerEnv ∧
    OuterPreserved outerHeap M st'.heap ∧
    liveCount st'.heap st'.nextId + st'.freeCount = liveCount outerHeap M + st'.allocCount := by
  have hRcW : RcWithWorklist st.heap st.nextId (st.outerEnv ++ []) (envHeapPtrs st.localEnv) := by
    intro q
    rw [List.append_nil, countPtr_envHeapPtrs]
    have hApp := rootRefs_append st.outerEnv st.localEnv q
    have hq := hInv.rcExact q
    cases hsq : st.heap q with
    | none => rw [hsq] at hq; exact ⟨by omega, hq.2, by omega⟩
    | some c => rw [hsq] at hq; exact ⟨by omega, hq.2⟩
  have hLoop := dropLoop_preserves_wf_and_outer outerHeap M st.outerEnv [] hOuterWF
    (rcSum st.heap st.nextId) st.heap st.nextId (envHeapPtrs st.localEnv) st.rcOps st.freeCount
    hInv.leNextId (Nat.le_refl _) hInv.bounded hInv.dag hRcW hInv.outerPres
  rcases hLoop with ⟨_, hBnd', hDag', hRc', hOuter', hLive'⟩
  rw [List.append_nil] at hRc'
  refine ⟨rfl, rfl, rfl, rfl, rfl, hBnd', hDag', hRc', hOuter', ?_⟩
  dsimp only [exitFrameRc]
  rw [hLive', hInv.liveCons]

/-- Helper: if `outerEnv` only references addresses `< M`, then `rootRefs outerEnv q = 0` for `q ≥ M`. -/
private theorem rootRefs_zero_of_ge (outerHeap : Heap) (M : Nat) (outerEnv : Env)
    (hOuterWF : HeapWF outerHeap M outerEnv) (q : Nat) (hge : M ≤ q) :
    rootRefs outerEnv q = 0 := by
  have hNone := hOuterWF.bounded q hge
  have hRc := hOuterWF.rcExact q
  rw [hNone] at hRc
  exact hRc.1

/-- Theorem (Part 2d — `rc_frame_exit_reclaims_all_frame_cells`):
    After `exitFrameRc`, because the value heap is a DAG and `outerEnv` holds no
    references into `[M, nextId)`, Perceus cascading drop reclaims EVERY single
    frame-allocated cell `q ≥ M` (`st'.heap q = none`). -/
theorem rc_frame_exit_reclaims_all_frame_cells
    (outerHeap : Heap) (M : Nat) (st : RcState)
    (hOuterWF : HeapWF outerHeap M st.outerEnv)
    (hInv : RcFrameInv outerHeap M st) :
    ∀ q, M ≤ q → (exitFrameRc st).heap q = none := by
  rcases exitFrameRc_inv outerHeap M st hOuterWF hInv with
    ⟨_, _, _, _, _, hBnd', hDag', hRc', _, _⟩
  let h' := (exitFrameRc st).heap
  let N := (exitFrameRc st).nextId
  have hDown : ∀ (k q : Nat), N - k ≤ q → M ≤ q → h' q = none := by
    intro k
    induction k with
    | zero =>
        intro q hge _
        exact hBnd' q (by omega)
    | succ k ih =>
        intro q hge hMq
        by_cases hgt : N - k ≤ q
        · exact ih q hgt hMq
        · cases hq : h' q with
          | none => rfl
          | some c =>
              have hRcQ : c.rc = rootRefs st.outerEnv q + heapRefs h' N q ∧ c.rc > 0 := by
                have h1 := hRc' q
                change match h' q with
                  | none => rootRefs st.outerEnv q = 0 ∧ heapRefs h' N q = 0
                  | some c => c.rc = rootRefs st.outerEnv q + heapRefs h' N q ∧ c.rc > 0 at h1
                rw [hq] at h1
                exact h1
              have hRootZero := rootRefs_zero_of_ge outerHeap M st.outerEnv hOuterWF q hMq
              have hHeapZero : heapRefs h' N q = 0 := by
                have hZeroBelow : ∀ lim, heapRefs h' lim q = 0 := by
                  intro lim
                  induction lim with
                  | zero => rfl
                  | succ r ihr =>
                      simp only [heapRefs, ihr, Nat.zero_add, cellRefs]
                      by_cases hrq : r ≤ q
                      · cases hr : h' r with
                        | none => rfl
                        | some cr =>
                            by_cases hz : countPtr cr.children q = 0
                            · exact hz
                            · exfalso
                              have hmem : q ∈ cr.children := mem_of_countPtr_pos (by omega)
                              have hlt : q < r := hDag' r cr q hr hmem
                              omega
                      · have hgt' : N - k ≤ r := by omega
                        have hMr : M ≤ r := by omega
                        rw [ih r hgt' hMr]
                exact hZeroBelow N
              omega
  intro q hMq
  exact hDown N q (by omega) hMq

/-- Theorem (Part 2e — `rc_frame_exit_restores_outer_heap`):
    After `exitFrameRc`, EVERY outer heap cell `p < M` is restored verbatim to
    its exact pre-frame state (identical `rc`, `payload`, and `children`). -/
theorem rc_frame_exit_restores_outer_heap
    (outerHeap : Heap) (M : Nat) (st : RcState)
    (hOuterWF : HeapWF outerHeap M st.outerEnv)
    (hInv : RcFrameInv outerHeap M st) :
    ∀ p, (exitFrameRc st).heap p = outerHeap p := by
  have hReclaim := rc_frame_exit_reclaims_all_frame_cells outerHeap M st hOuterWF hInv
  rcases exitFrameRc_inv outerHeap M st hOuterWF hInv with
    ⟨_, _, hNextEq, _, _, _, _, hRc', hOuter', _⟩
  let h' := (exitFrameRc st).heap
  let N := (exitFrameRc st).nextId
  have hMN : M ≤ N := by change M ≤ (exitFrameRc st).nextId; rw [hNextEq]; exact hInv.leNextId
  intro p
  by_cases hpM : M ≤ p
  · rw [hReclaim p hpM, hOuterWF.bounded p hpM]
  · have hltM : p < M := by omega
    rcases hOuter' p hltM with ⟨hnone0, hsome0⟩
    cases h0 : outerHeap p with
    | none => exact hnone0 h0
    | some c0 =>
        rcases hsome0 c0 h0 with ⟨c, hc, hpay, hch⟩
        have hRcPost : c.rc = rootRefs st.outerEnv p + heapRefs h' N p ∧ c.rc > 0 := by
          have h1 := hRc' p
          rw [hc] at h1
          exact h1
        have hRcPre := hOuterWF.rcExact p
        rw [h0] at hRcPre
        have hHeapEq : heapRefs h' N p = heapRefs outerHeap M p := by
          have hSplit : ∀ n, M ≤ n → heapRefs h' n p = heapRefs h' M p := by
            intro n hn
            induction n with
            | zero =>
                have hM0 : M = 0 := by omega
                subst hM0; rfl
            | succ k ihk =>
                by_cases hMk : M ≤ k
                · simp only [heapRefs, cellRefs]
                  have hrk : h' k = none := hReclaim k hMk
                  rw [hrk]
                  simp only [Nat.add_zero]
                  exact ihk hMk
                · have hEq : M = k + 1 := by omega
                  subst hEq; rfl
          rw [hSplit N hMN, heapRefs_of_outerPreserved outerHeap h' M p hOuter']
        have hRcEq : c.rc = c0.rc := by omega
        rw [hc]
        cases c; cases c0
        simp only at hpay hch hRcEq
        subst hpay; subst hch; subst hRcEq
        rfl

/-- Theorem (Part 2f — `rc_frame_exit_exact_conservation`):
    After `exitFrameRc`, the live cell count equals the exact pre-frame outer
    heap live count, and `freeCount = allocCount` (zero leaked cells). -/
theorem rc_frame_exit_exact_conservation
    (outerHeap : Heap) (M : Nat) (st : RcState)
    (hOuterWF : HeapWF outerHeap M st.outerEnv)
    (hInv : RcFrameInv outerHeap M st) :
    let st' := exitFrameRc st
    liveCount st'.heap st'.nextId = liveCount outerHeap M ∧
    st'.freeCount = st'.allocCount := by
  have hRest := rc_frame_exit_restores_outer_heap outerHeap M st hOuterWF hInv
  rcases exitFrameRc_inv outerHeap M st hOuterWF hInv with
    ⟨_, _, hNextEq, _, _, _, _, _, _, hLiveCons⟩
  let st' := exitFrameRc st
  have hMN : M ≤ st'.nextId := by change M ≤ (exitFrameRc st).nextId; rw [hNextEq]; exact hInv.leNextId
  have hLiveEq : liveCount st'.heap st'.nextId = liveCount outerHeap M := by
    have hSplit : ∀ n, M ≤ n → liveCount st'.heap n = liveCount outerHeap M := by
      intro n hn
      induction n with
      | zero =>
          have hM0 : M = 0 := by omega
          subst hM0; rfl
      | succ k ihk =>
          by_cases hMk : M ≤ k
          · simp only [liveCount]
            have hrk : st'.heap k = none := by rw [hRest k, hOuterWF.bounded k hMk]
            rw [hrk]
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact ihk hMk
          · have hEq : M = k + 1 := by omega
            subst hEq
            apply liveCount_congr
            intro q _
            rw [hRest q]
    exact hSplit st'.nextId hMN
  exact ⟨hLiveEq, by
    change (exitFrameRc st).freeCount = (exitFrameRc st).allocCount
    have h1 : liveCount (exitFrameRc st).heap (exitFrameRc st).nextId = liveCount outerHeap M := hLiveEq
    omega⟩


/-! ============================================================================
    Part 3: Small-Step Bump-Arena Semantics & Lockstep Bisimulation
    ============================================================================ -/

/-- Hybrid Outer-Heap + Bump-Arena machine state for Beyond-Perceus #3 execution. -/
structure ArenaState where
  outerHeap : Heap
  outerNextId : Nat
  arena : BumpArena
  mark : Nat
  outerEnv : Env
  localEnv : Env
  obs : List Obs
  rcOps : Nat
  allocCount : Nat
  resetOps : Nat

/-- Extract locations from `localEnv` for a list of register indices. -/
def extractLocs (env : Env) : List Nat → List Loc
  | [] => []
  | r :: rs =>
      match envGet env r with
      | some (.ptr loc) => loc :: extractLocs env rs
      | _ => extractLocs env rs

/-- Single small-step transition of the Hybrid Heap + Bump-Arena machine.
    Performs ZERO per-object RC increments/decrements (`rcOps` never increases). -/
def stepArena (st : ArenaState) (instr : Instr) : ArenaState :=
  match instr with
  | .loadOuter outerIdx =>
      let v := envGet st.outerEnv outerIdx
      { st with localEnv := st.localEnv ++ [v] }
  | .constScalar v =>
      { st with localEnv := st.localEnv ++ [some (.scalar v)] }
  | .allocNode payload childRegs =>
      let childLocs := extractLocs st.localEnv childRegs
      let (a', idx) := arenaAlloc st.arena { payload := payload, children := childLocs }
      { st with
        arena := a'
        localEnv := st.localEnv ++ [some (.ptr (.arena idx))]
        allocCount := st.allocCount + 1 }
  | .readPayload localIdx =>
      match envGet st.localEnv localIdx with
      | some (.ptr (.heap p)) =>
          match st.outerHeap p with
          | none =>
              { st with
                localEnv := st.localEnv ++ [none]
                obs := st.obs ++ [.uaf] }
          | some c =>
              { st with
                localEnv := st.localEnv ++ [some (.scalar c.payload)]
                obs := st.obs ++ [.readVal c.payload] }
      | some (.ptr (.arena idx)) =>
          match st.arena.slots idx with
          | none =>
              { st with
                localEnv := st.localEnv ++ [none]
                obs := st.obs ++ [.uaf] }
          | some ac =>
              { st with
                localEnv := st.localEnv ++ [some (.scalar ac.payload)]
                obs := st.obs ++ [.readVal ac.payload] }
      | _ =>
          { st with
            localEnv := st.localEnv ++ [none]
            obs := st.obs ++ [.typeErr] }
  | .readChild localIdx fieldIdx =>
      match envGet st.localEnv localIdx with
      | some (.ptr (.heap p)) =>
          match st.outerHeap p with
          | none =>
              { st with
                localEnv := st.localEnv ++ [none]
                obs := st.obs ++ [.uaf] }
          | some c =>
              match listGetOpt c.children fieldIdx with
              | none => { st with localEnv := st.localEnv ++ [none] }
              | some ch => { st with localEnv := st.localEnv ++ [some (.ptr (.heap ch))] }
      | some (.ptr (.arena idx)) =>
          match st.arena.slots idx with
          | none =>
              { st with
                localEnv := st.localEnv ++ [none]
                obs := st.obs ++ [.uaf] }
          | some ac =>
              match listGetOpt ac.children fieldIdx with
              | none => { st with localEnv := st.localEnv ++ [none] }
              | some ch => { st with localEnv := st.localEnv ++ [some (.ptr ch)] }
      | _ =>
          { st with
            localEnv := st.localEnv ++ [none]
            obs := st.obs ++ [.typeErr] }
  | .dupLocal localIdx =>
      let v := envGet st.localEnv localIdx
      { st with localEnv := st.localEnv ++ [v] }
  | .clearLocal localIdx =>
      { st with localEnv := envSet st.localEnv localIdx none }
  | .evalBinOp op lhs rhs =>
      match envGet st.localEnv lhs, envGet st.localEnv rhs with
      | some (.scalar x), some (.scalar y) =>
          let res := evalBinOpVal op x y
          { st with
            localEnv := st.localEnv ++ [some (.scalar res)]
            obs := st.obs ++ [.computed res] }
      | _, _ =>
          { st with
            localEnv := st.localEnv ++ [none]
            obs := st.obs ++ [.typeErr] }

/-- Execute a list of small-step instructions on the Bump-Arena machine. -/
def runArena : List Instr → ArenaState → ArenaState
  | [], st => st
  | instr :: rest, st => runArena rest (stepArena st instr)

/-- O(1) mark-reset bump-frame exit: resets `arena.top := st.mark`, reclaims
    all frame-local slots `[mark, top)`, and clears `localEnv`. -/
def exitFrameArena (st : ArenaState) : ArenaState :=
  { st with
    arena := bumpReset st.arena st.mark
    localEnv := []
    resetOps := st.resetOps + 1 }

/-- Canonical address translation from Hybrid Heap+Arena locations to Reference
    Perceus RC heap addresses: outer heap pointers stay at `p < M`, while
    frame-local arena slots `idx ∈ [mark, top)` map bijectively to `M + (idx - mark)`. -/
def locToRc (M mark : Nat) : Loc → Nat
  | .heap p => p
  | .arena idx => M + (idx - mark)

/-- Value translation from Hybrid Heap+Arena values to Reference Perceus RC values. -/
def valToRc (M mark : Nat) : Val → Val
  | .scalar v => .scalar v
  | .ptr loc => .ptr (.heap (locToRc M mark loc))

/-- Optional value translation. -/
def optValToRc (M mark : Nat) : Option Val → Option Val
  | none => none
  | some v => some (valToRc M mark v)

/-- Frame-locality predicate on a location: either an outer heap address `< M`
    or a current-frame bump-arena slot `idx ∈ [mark, top)`. -/
def LocInFrame (M mark top : Nat) : Loc → Prop
  | .heap p => p < M
  | .arena idx => mark ≤ idx ∧ idx < top

/-- Outer environment contains only scalars and valid outer heap pointers `< M`. -/
def OuterEnvHeapOnly (M : Nat) (env : Env) : Prop :=
  ∀ i v, envGet env i = some v →
    match v with
    | .scalar _ => True
    | .ptr (.heap p) => p < M
    | .ptr (.arena _) => False

/-- Lockstep bisimulation invariant relating the Reference Perceus RC state `rcSt`
    and the Hybrid Heap + Bump-Arena state `arSt`. -/
structure SimRel (outerHeap : Heap) (M mark : Nat) (rcSt : RcState) (arSt : ArenaState) : Prop where
  outerHeapEq : arSt.outerHeap = outerHeap
  outerNextIdEq : arSt.outerNextId = M
  markEq : arSt.mark = mark
  outerEnvEq : arSt.outerEnv = rcSt.outerEnv
  outerHeapOnly : OuterEnvHeapOnly M arSt.outerEnv
  markLeTop : mark ≤ arSt.arena.top
  nextIdLockstep : rcSt.nextId = M + (arSt.arena.top - mark)
  allocLockstep : rcSt.allocCount = arSt.allocCount
  zeroRcOps : arSt.rcOps = 0
  zeroResetOps : arSt.resetOps = 0
  obsEq : rcSt.obs = arSt.obs
  noUaf : Obs.uaf ∉ arSt.obs
  arenaWF : FullArenaWF outerHeap M arSt.arena
  rcInv : RcFrameInv outerHeap M rcSt
  localEnvSim : rcSt.localEnv = arSt.localEnv.map (optValToRc M mark)
  localInFrame : ∀ i loc, envGet arSt.localEnv i = some (.ptr loc) → LocInFrame M mark arSt.arena.top loc
  cellsSim : ∀ idx, mark ≤ idx → idx < arSt.arena.top →
    ∀ c, rcSt.heap (M + (idx - mark)) = some c →
      ∃ ac, arSt.arena.slots idx = some ac ∧
        ac.payload = c.payload ∧
        ac.children.map (locToRc M mark) = c.children ∧
        (∀ ch ∈ ac.children, LocInFrame M mark arSt.arena.top ch)

private theorem envGet_map (f : Option Val → Option Val) (hNone : f none = none) :
    ∀ (env : Env) (i : Nat), envGet (env.map f) i = f (envGet env i)
  | [], _ => by simp [envGet, hNone]
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => envGet_map f hNone xs n

private theorem envSet_map_none (f : Option Val → Option Val) (hNone : f none = none) :
    ∀ (env : Env) (i : Nat), envSet (env.map f) i none = (envSet env i none).map f
  | [], _ => rfl
  | _ :: _, 0 => by simp [envSet, hNone]
  | _ :: xs, n + 1 => by simp only [List.map_cons, envSet, envSet_map_none f hNone xs n]

private theorem listGetOpt_map {α β : Type} (f : α → β) :
    ∀ (l : List α) (i : Nat), listGetOpt (l.map f) i = (listGetOpt l i).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => listGetOpt_map f xs n

private theorem extractHeapPtrs_map (M mark : Nat) (env : Env) :
    ∀ (regs : List Nat),
      extractHeapPtrs (env.map (optValToRc M mark)) regs =
        (extractLocs env regs).map (locToRc M mark)
  | [] => rfl
  | r :: rs => by
      simp only [extractHeapPtrs, extractLocs]
      rw [envGet_map (optValToRc M mark) rfl env r]
      cases envGet env r with
      | none => exact extractHeapPtrs_map M mark env rs
      | some v =>
          cases v with
          | scalar _ => exact extractHeapPtrs_map M mark env rs
          | ptr loc =>
              simp only [optValToRc, valToRc, List.map_cons]
              rw [extractHeapPtrs_map M mark env rs]

private theorem extractLocs_mem_env {env : Env} :
    ∀ {regs : List Nat} {loc : Loc},
      loc ∈ extractLocs env regs → ∃ r, envGet env r = some (.ptr loc)
  | [], _, hmem => by simp [extractLocs] at hmem
  | r :: rs, loc, hmem => by
      simp only [extractLocs] at hmem
      cases hget : envGet env r with
      | none => rw [hget] at hmem; exact extractLocs_mem_env hmem
      | some v =>
          rw [hget] at hmem
          cases v with
          | scalar _ => exact extractLocs_mem_env hmem
          | ptr loc' =>
              cases hmem with
              | head => exact ⟨r, hget⟩
              | tail _ htail => exact extractLocs_mem_env htail

private theorem envGet_append_last (env : Env) (v : Option Val) :
    ∀ i, envGet (env ++ [v]) i = if i < env.length then envGet env i else if i = env.length then v else none := by
  induction env with
  | nil =>
      intro i
      cases i with
      | zero => simp [envGet]
      | succ n => simp [envGet]
  | cons x xs ih =>
      intro i
      cases i with
      | zero => simp [envGet]
      | succ n =>
          simp only [List.cons_append, envGet, List.length_cons]
          rw [ih n]
          by_cases hlt : n < xs.length
          · have hlt' : n + 1 < xs.length + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ (n + 1 < xs.length + 1) := by omega
            by_cases heq : n = xs.length
            · subst heq; simp [hlt, hlt']
            · simp [hlt, hlt', heq]

private theorem locInFrame_mono {M mark top1 top2 : Nat} (hle : top1 ≤ top2) {loc : Loc}
    (h : LocInFrame M mark top1 loc) : LocInFrame M mark top2 loc := by
  cases loc with
  | heap _ => exact h
  | arena idx => simp only [LocInFrame] at h ⊢; exact ⟨h.1, by omega⟩

private theorem envGet_envSet_none_of_some {env : Env} {i j : Nat} {v : Val}
    (hget : envGet (envSet env i none) j = some v) : envGet env j = some v := by
  induction env generalizing i j with
  | nil => simp [envSet, envGet] at hget
  | cons x xs ih =>
      cases i with
      | zero =>
          cases j with
          | zero => simp [envSet, envGet] at hget
          | succ m => exact hget
      | succ n =>
          cases j with
          | zero => exact hget
          | succ m => exact ih hget

/-- Theorem (Part 3a — `step_lockstep_bisim`):
    Every small-step instruction executes in exact lockstep between the Reference
    Perceus RC machine and the O(1) Bump-Arena machine, preserving `SimRel`,
    identical observations (`obs`), zero UAF, and zero arena RC operations. -/
theorem step_lockstep_bisim
    (outerHeap : Heap) (M mark : Nat) (rcSt : RcState) (arSt : ArenaState) (instr : Instr)
    (hOuterWF : HeapWF outerHeap M rcSt.outerEnv)
    (hSim : SimRel outerHeap M mark rcSt arSt) :
    SimRel outerHeap M mark (stepRc rcSt instr) (stepArena arSt instr) := by
  have hRcInv' : RcFrameInv outerHeap M (stepRc rcSt instr) :=
    stepRc_preserves_wf_and_outer outerHeap M rcSt instr hOuterWF hSim.rcInv
  have hOutEq' : (stepRc rcSt instr).outerEnv = rcSt.outerEnv := stepRc_outerEnv rcSt instr
  have hArOuterHeap : arSt.outerHeap = outerHeap := hSim.outerHeapEq
  have hArNextId : arSt.outerNextId = M := hSim.outerNextIdEq
  have hArMark : arSt.mark = mark := hSim.markEq
  have hArOuterEnv : arSt.outerEnv = rcSt.outerEnv := hSim.outerEnvEq
  cases instr with
  | loadOuter outerIdx =>
      dsimp only [stepRc, stepArena] at hRcInv' ⊢
      have hOuterGet := hSim.outerHeapOnly outerIdx
      have hOuterOnlyRc : OuterEnvHeapOnly M rcSt.outerEnv := by rw [← hArOuterEnv]; exact hSim.outerHeapOnly
      cases hget : envGet rcSt.outerEnv outerIdx with
      | none =>
          rw [hget] at hRcInv'
          rw [hArOuterEnv, hget]
          refine ⟨hArOuterHeap, hArNextId, hArMark, rfl, hOuterOnlyRc, hSim.markLeTop,
            hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
            hSim.obsEq, hSim.noUaf, hSim.arenaWF, hRcInv', ?_, ?_, hSim.cellsSim⟩
          · rw [List.map_append, hSim.localEnvSim]; rfl
          · intro i loc hi
            rw [envGet_append_last] at hi
            by_cases hlt : i < arSt.localEnv.length
            · simp only [hlt, ↓reduceIte] at hi; exact hSim.localInFrame i loc hi
            · simp only [hlt, ↓reduceIte] at hi
              by_cases heq : i = arSt.localEnv.length <;> simp [heq] at hi
      | some v =>
          have hv := hOuterGet v (by rw [hArOuterEnv]; exact hget)
          cases v with
          | scalar s =>
              rw [hget] at hRcInv'
              rw [hArOuterEnv, hget]
              refine ⟨hArOuterHeap, hArNextId, hArMark, rfl, hOuterOnlyRc, hSim.markLeTop,
                hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
                hSim.obsEq, hSim.noUaf, hSim.arenaWF, hRcInv', ?_, ?_, hSim.cellsSim⟩
              · rw [List.map_append, hSim.localEnvSim]; rfl
              · intro i loc hi
                rw [envGet_append_last] at hi
                by_cases hlt : i < arSt.localEnv.length
                · simp only [hlt, ↓reduceIte] at hi; exact hSim.localInFrame i loc hi
                · simp only [hlt, ↓reduceIte] at hi
                  by_cases heq : i = arSt.localEnv.length <;> simp [heq] at hi
          | ptr loc =>
              cases loc with
              | arena _ => exact hv.elim
              | heap p =>
                  rw [hget] at hRcInv'
                  rw [hArOuterEnv, hget]
                  have hneP : ∀ idx, mark ≤ idx → M + (idx - mark) ≠ p := by
                    intro idx _; simp only at hv; omega
                  refine ⟨hArOuterHeap, hArNextId, hArMark, rfl, hOuterOnlyRc, hSim.markLeTop,
                    hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
                    hSim.obsEq, hSim.noUaf, hSim.arenaWF, hRcInv', ?_, ?_, ?_⟩
                  · rw [List.map_append, hSim.localEnvSim]; rfl
                  · intro i loc' hi
                    rw [envGet_append_last] at hi
                    by_cases hlt : i < arSt.localEnv.length
                    · simp only [hlt, ↓reduceIte] at hi; exact hSim.localInFrame i loc' hi
                    · simp only [hlt, ↓reduceIte] at hi
                      by_cases heq : i = arSt.localEnv.length
                      · simp only [heq, ↓reduceIte, Option.some.injEq, Val.ptr.injEq] at hi
                        subst hi; exact hv
                      · simp [heq] at hi
                  · intro idx hge hlt c hc
                    dsimp only at hc ⊢
                    have hne := hneP idx hge
                    have hIncEq : incRc rcSt.heap p (M + (idx - mark)) = rcSt.heap (M + (idx - mark)) := by
                      simp only [incRc]
                      cases rcSt.heap p with
                      | none => rfl
                      | some cp => simp [heapUpdate, hne]
                    rw [hIncEq] at hc
                    exact hSim.cellsSim idx hge hlt c hc
  | constScalar s =>
      dsimp only [stepRc, stepArena]
      refine ⟨hArOuterHeap, hArNextId, hArMark, hArOuterEnv, hSim.outerHeapOnly, hSim.markLeTop,
        hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
        hSim.obsEq, hSim.noUaf, hSim.arenaWF, hRcInv', ?_, ?_, hSim.cellsSim⟩
      · rw [List.map_append, hSim.localEnvSim]; rfl
      · intro i loc hi
        rw [envGet_append_last] at hi
        by_cases hlt : i < arSt.localEnv.length
        · simp only [hlt, ↓reduceIte] at hi; exact hSim.localInFrame i loc hi
        · simp only [hlt, ↓reduceIte] at hi
          by_cases heq : i = arSt.localEnv.length <;> simp [heq] at hi
  | allocNode payload childRegs =>
      dsimp only [stepRc, stepArena, arenaAlloc]
      let childLocs := extractLocs arSt.localEnv childRegs
      have hChildMap : extractHeapPtrs rcSt.localEnv childRegs = childLocs.map (locToRc M mark) := by
        rw [hSim.localEnvSim]
        exact extractHeapPtrs_map M mark arSt.localEnv childRegs
      have hChildInFrame : ∀ ch ∈ childLocs, LocInFrame M mark arSt.arena.top ch := by
        intro ch hmem
        rcases extractLocs_mem_env hmem with ⟨r, hr⟩
        exact hSim.localInFrame r ch hr
      have hChildPtrsLive : ∀ p ∈ extractHeapPtrs rcSt.localEnv childRegs, rcSt.heap p ≠ none := by
        intro p hp
        rcases extractHeapPtrs_mem_env hp with ⟨r, hr⟩
        have hpos := rootRefs_pos_of_envGet hr
        have hq := hSim.rcInv.rcExact p
        intro hnone
        rw [hnone] at hq
        have happ := rootRefs_append rcSt.outerEnv rcSt.localEnv p
        omega
      rcases incRcList_preserves outerHeap M rcSt.nextId (extractHeapPtrs rcSt.localEnv childRegs) rcSt.heap
        hChildPtrsLive hSim.rcInv.bounded hSim.rcInv.dag hSim.rcInv.outerPres with
        ⟨_, _, _, _, _, hCellsInc⟩
      have hArenaWF' : FullArenaWF outerHeap M
          { slots := fun k => if k = arSt.arena.top then some { payload := payload, children := childLocs }
                              else arSt.arena.slots k
            top := arSt.arena.top + 1 } := by
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · intro idx hge
          dsimp only at hge ⊢
          have hne : idx ≠ arSt.arena.top := by omega
          simp [hne, hSim.arenaWF.wf.1 idx (by omega)]
        · intro idx hlt
          dsimp only at hlt ⊢
          by_cases heq : idx = arSt.arena.top
          · simp [heq]
          · simp [heq, hSim.arenaWF.wf.2 idx (by omega)]
        · intro idx ac ch hslot hmem
          dsimp only at hslot
          by_cases heq : idx = arSt.arena.top
          · subst heq
            simp only [↓reduceIte, Option.some.injEq] at hslot
            subst hslot
            have hinf := hChildInFrame (.arena ch) hmem
            exact hinf.2
          · simp only [heq, ↓reduceIte] at hslot
            exact hSim.arenaWF.dag idx ac ch hslot hmem
        · intro idx ac p hslot hmem
          dsimp only at hslot
          by_cases heq : idx = arSt.arena.top
          · subst heq
            simp only [↓reduceIte, Option.some.injEq] at hslot
            subst hslot
            have hpIn : p < M := hChildInFrame (.heap p) hmem
            have hpMem : p ∈ extractHeapPtrs rcSt.localEnv childRegs := by
              rw [hChildMap]
              exact List.mem_map_of_mem hmem
            have hpLiveRc : rcSt.heap p ≠ none := hChildPtrsLive p hpMem
            refine ⟨hpIn, ?_⟩
            intro hnone0
            exact hpLiveRc ((hSim.rcInv.outerPres p hpIn).1 hnone0)
          · simp only [heq, ↓reduceIte] at hslot
            exact hSim.arenaWF.heapRefs idx ac p hslot hmem
      refine ⟨hArOuterHeap, hArNextId, hArMark, hArOuterEnv, hSim.outerHeapOnly,
        by dsimp only; have := hSim.markLeTop; omega,
        by dsimp only; have := hSim.nextIdLockstep; have := hSim.markLeTop; omega,
        by dsimp only; have := hSim.allocLockstep; omega,
        hSim.zeroRcOps, hSim.zeroResetOps, hSim.obsEq, hSim.noUaf, hArenaWF', hRcInv', ?_, ?_, ?_⟩
      · rw [List.map_append, hSim.localEnvSim]
        simp only [List.map_cons, List.map_nil, optValToRc, valToRc, locToRc]
        rw [hSim.nextIdLockstep]
      · intro i loc hi
        rw [envGet_append_last] at hi
        by_cases hlt : i < arSt.localEnv.length
        · simp only [hlt, ↓reduceIte] at hi
          exact locInFrame_mono (Nat.le_succ _) (hSim.localInFrame i loc hi)
        · simp only [hlt, ↓reduceIte] at hi
          by_cases heq : i = arSt.localEnv.length
          · simp only [heq, ↓reduceIte, Option.some.injEq, Val.ptr.injEq] at hi
            subst hi
            exact ⟨hSim.markLeTop, Nat.lt_succ_self _⟩
          · simp [heq] at hi
      · intro idx hge hlt c hc
        dsimp only at hc hlt ⊢
        by_cases htop : idx = arSt.arena.top
        · subst htop
          have hAddrEq : M + (arSt.arena.top - mark) = rcSt.nextId := hSim.nextIdLockstep.symm
          rw [hAddrEq] at hc
          simp only [heapUpdate, ↓reduceIte, Option.some.injEq] at hc
          subst hc
          refine ⟨{ payload := payload, children := childLocs }, by simp [childLocs], rfl, hChildMap.symm, ?_⟩
          intro ch hmem
          exact locInFrame_mono (Nat.le_succ _) (hChildInFrame ch hmem)
        · have hltOld : idx < arSt.arena.top := by omega
          have hAddrNe : M + (idx - mark) ≠ rcSt.nextId := by
            have := hSim.nextIdLockstep; omega
          simp only [heapUpdate, hAddrNe, ↓reduceIte] at hc
          have hCellQ := hCellsInc (M + (idx - mark))
          cases hOld : rcSt.heap (M + (idx - mark)) with
          | none =>
              rw [hOld] at hCellQ
              rw [hCellQ] at hc
              cases hc
          | some cOld =>
              rw [hOld] at hCellQ
              rw [hCellQ] at hc
              injection hc with hcEq
              subst hcEq
              rcases hSim.cellsSim idx hge hltOld cOld hOld with ⟨ac, hslot, hpay, hch, hinf⟩
              refine ⟨ac, by simp [htop, hslot], hpay, hch, ?_⟩
              intro ch hmem
              exact locInFrame_mono (Nat.le_succ _) (hinf ch hmem)
  | readPayload localIdx =>
      dsimp only [stepRc, stepArena] at hRcInv' ⊢
      have hGetMap : envGet rcSt.localEnv localIdx = optValToRc M mark (envGet arSt.localEnv localIdx) := by
        rw [hSim.localEnvSim]
        exact envGet_map (optValToRc M mark) rfl arSt.localEnv localIdx
      rw [hGetMap] at hRcInv' ⊢
      cases hget : envGet arSt.localEnv localIdx with
      | none =>
          rw [hget] at hRcInv'
          dsimp only [optValToRc] at hRcInv' ⊢
          refine ⟨hArOuterHeap, hArNextId, hArMark, hArOuterEnv, hSim.outerHeapOnly, hSim.markLeTop,
            hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
            by rw [hSim.obsEq], ?_, hSim.arenaWF, hRcInv', ?_, ?_, hSim.cellsSim⟩
          · intro hmem
            cases List.mem_append.mp hmem with
            | inl h1 => exact hSim.noUaf h1
            | inr h2 => simp at h2
          · rw [List.map_append, hSim.localEnvSim]; rfl
          · intro i loc hi
            rw [envGet_append_last] at hi
            by_cases hlt : i < arSt.localEnv.length
            · simp only [hlt, ↓reduceIte] at hi; exact hSim.localInFrame i loc hi
            · simp only [hlt, ↓reduceIte] at hi
              by_cases heq : i = arSt.localEnv.length <;> simp [heq] at hi
      | some v =>
          rw [hget] at hRcInv'
          cases v with
          | scalar s =>
              dsimp only [optValToRc, valToRc] at hRcInv' ⊢
              refine ⟨hArOuterHeap, hArNextId, hArMark, hArOuterEnv, hSim.outerHeapOnly, hSim.markLeTop,
                hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
                by rw [hSim.obsEq], ?_, hSim.arenaWF, hRcInv', ?_, ?_, hSim.cellsSim⟩
              · intro hmem
                cases List.mem_append.mp hmem with
                | inl h1 => exact hSim.noUaf h1
                | inr h2 => simp at h2
              · rw [List.map_append, hSim.localEnvSim]; rfl
              · intro i loc hi
                rw [envGet_append_last] at hi
                by_cases hlt : i < arSt.localEnv.length
                · simp only [hlt, ↓reduceIte] at hi; exact hSim.localInFrame i loc hi
                · simp only [hlt, ↓reduceIte] at hi
                  by_cases heq : i = arSt.localEnv.length <;> simp [heq] at hi
          | ptr loc =>
              have hInF := hSim.localInFrame localIdx loc hget
              have hRcGet : envGet rcSt.localEnv localIdx = some (.ptr (.heap (locToRc M mark loc))) := by
                rw [hGetMap, hget]; rfl
              have hRcLive : rcSt.heap (locToRc M mark loc) ≠ none := by
                have hpos := rootRefs_pos_of_envGet hRcGet
                have hq := hSim.rcInv.rcExact (locToRc M mark loc)
                intro hnone
                rw [hnone] at hq
                have happ := rootRefs_append rcSt.outerEnv rcSt.localEnv (locToRc M mark loc)
                omega
              cases loc with
              | heap p =>
                  dsimp only [optValToRc, valToRc, locToRc] at hRcLive hRcInv' ⊢
                  cases hpRc : rcSt.heap p with
                  | none => exact (hRcLive hpRc).elim
                  | some cRc =>
                      rw [hpRc] at hRcInv'
                      have hpM : p < M := hInF
                      rcases hSim.rcInv.outerPres p hpM with ⟨hnone0, hsome0⟩
                      cases hpOut : outerHeap p with
                      | none =>
                          have := hnone0 hpOut
                          rw [hpRc] at this; cases this
                      | some c0 =>
                          rcases hsome0 c0 hpOut with ⟨c', hc', hpay, _⟩
                          rw [hpRc] at hc'; injection hc' with hcEq; subst hcEq
                          dsimp only at hRcInv'
                          rw [hpay] at hRcInv'
                          rw [hArOuterHeap, hpOut]
                          dsimp only
                          rw [hpay]
                          refine ⟨rfl, hArNextId, hArMark, hArOuterEnv, hSim.outerHeapOnly, hSim.markLeTop,
                            hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
                            by rw [hSim.obsEq], ?_, hSim.arenaWF, hRcInv', ?_, ?_, hSim.cellsSim⟩
                          · intro hmem
                            cases List.mem_append.mp hmem with
                            | inl h1 => exact hSim.noUaf h1
                            | inr h2 => simp at h2
                          · rw [List.map_append, hSim.localEnvSim]; rfl
                          · intro i loc' hi
                            rw [envGet_append_last] at hi
                            by_cases hlt : i < arSt.localEnv.length
                            · simp only [hlt, ↓reduceIte] at hi; exact hSim.localInFrame i loc' hi
                            · simp only [hlt, ↓reduceIte] at hi
                              by_cases heq : i = arSt.localEnv.length <;> simp [heq] at hi
              | arena idx =>
                  dsimp only [optValToRc, valToRc, locToRc] at hRcLive hRcInv' ⊢
                  cases hRcCell : rcSt.heap (M + (idx - mark)) with
                  | none => exact (hRcLive hRcCell).elim
                  | some cRc =>
                      rw [hRcCell] at hRcInv'
                      rcases hSim.cellsSim idx hInF.1 hInF.2 cRc hRcCell with ⟨ac, hslot, hpay, _, _⟩
                      rw [hslot]
                      dsimp only
                      rw [hpay]
                      refine ⟨hArOuterHeap, hArNextId, hArMark, hArOuterEnv, hSim.outerHeapOnly, hSim.markLeTop,
                        hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
                        by rw [hSim.obsEq], ?_, hSim.arenaWF, hRcInv', ?_, ?_, hSim.cellsSim⟩
                      · intro hmem
                        cases List.mem_append.mp hmem with
                        | inl h1 => exact hSim.noUaf h1
                        | inr h2 => simp at h2
                      · rw [List.map_append, hSim.localEnvSim]; rfl
                      · intro i loc' hi
                        rw [envGet_append_last] at hi
                        by_cases hlt : i < arSt.localEnv.length
                        · simp only [hlt, ↓reduceIte] at hi; exact hSim.localInFrame i loc' hi
                        · simp only [hlt, ↓reduceIte] at hi
                          by_cases heq : i = arSt.localEnv.length <;> simp [heq] at hi
  | readChild localIdx fieldIdx =>
      dsimp only [stepRc, stepArena] at hRcInv' ⊢
      have hGetMap : envGet rcSt.localEnv localIdx = optValToRc M mark (envGet arSt.localEnv localIdx) := by
        rw [hSim.localEnvSim]
        exact envGet_map (optValToRc M mark) rfl arSt.localEnv localIdx
      rw [hGetMap] at hRcInv' ⊢
      cases hget : envGet arSt.localEnv localIdx with
      | none =>
          rw [hget] at hRcInv'
          dsimp only [optValToRc] at hRcInv' ⊢
          refine ⟨hArOuterHeap, hArNextId, hArMark, hArOuterEnv, hSim.outerHeapOnly, hSim.markLeTop,
            hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
            by rw [hSim.obsEq], ?_, hSim.arenaWF, hRcInv', ?_, ?_, hSim.cellsSim⟩
          · intro hmem
            cases List.mem_append.mp hmem with
            | inl h1 => exact hSim.noUaf h1
            | inr h2 => simp at h2
          · rw [List.map_append, hSim.localEnvSim]; rfl
          · intro i loc hi
            rw [envGet_append_last] at hi
            by_cases hlt : i < arSt.localEnv.length
            · simp only [hlt, ↓reduceIte] at hi; exact hSim.localInFrame i loc hi
            · simp only [hlt, ↓reduceIte] at hi
              by_cases heq : i = arSt.localEnv.length <;> simp [heq] at hi
      | some v =>
          rw [hget] at hRcInv'
          cases v with
          | scalar s =>
              dsimp only [optValToRc, valToRc] at hRcInv' ⊢
              refine ⟨hArOuterHeap, hArNextId, hArMark, hArOuterEnv, hSim.outerHeapOnly, hSim.markLeTop,
                hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
                by rw [hSim.obsEq], ?_, hSim.arenaWF, hRcInv', ?_, ?_, hSim.cellsSim⟩
              · intro hmem
                cases List.mem_append.mp hmem with
                | inl h1 => exact hSim.noUaf h1
                | inr h2 => simp at h2
              · rw [List.map_append, hSim.localEnvSim]; rfl
              · intro i loc hi
                rw [envGet_append_last] at hi
                by_cases hlt : i < arSt.localEnv.length
                · simp only [hlt, ↓reduceIte] at hi; exact hSim.localInFrame i loc hi
                · simp only [hlt, ↓reduceIte] at hi
                  by_cases heq : i = arSt.localEnv.length <;> simp [heq] at hi
          | ptr loc =>
              have hInF := hSim.localInFrame localIdx loc hget
              have hRcGet : envGet rcSt.localEnv localIdx = some (.ptr (.heap (locToRc M mark loc))) := by
                rw [hGetMap, hget]; rfl
              have hRcLive : rcSt.heap (locToRc M mark loc) ≠ none := by
                have hpos := rootRefs_pos_of_envGet hRcGet
                have hq := hSim.rcInv.rcExact (locToRc M mark loc)
                intro hnone
                rw [hnone] at hq
                have happ := rootRefs_append rcSt.outerEnv rcSt.localEnv (locToRc M mark loc)
                omega
              cases loc with
              | heap p =>
                  dsimp only [optValToRc, valToRc, locToRc] at hRcLive hRcInv' ⊢
                  cases hpRc : rcSt.heap p with
                  | none => exact (hRcLive hpRc).elim
                  | some cRc =>
                      rw [hpRc] at hRcInv'
                      dsimp only at hRcInv'
                      have hpM : p < M := hInF
                      rcases hSim.rcInv.outerPres p hpM with ⟨hnone0, hsome0⟩
                      cases hpOut : outerHeap p with
                      | none =>
                          have := hnone0 hpOut
                          rw [hpRc] at this; cases this
                      | some c0 =>
                          rcases hsome0 c0 hpOut with ⟨c', hc', _, hchEq⟩
                          rw [hpRc] at hc'; injection hc' with hcEq; subst hcEq
                          rw [hchEq] at hRcInv'
                          rw [hArOuterHeap, hpOut]
                          dsimp only
                          rw [hchEq]
                          cases hch : listGetOpt c0.children fieldIdx with
                          | none =>
                              rw [hch] at hRcInv'
                              refine ⟨rfl, hArNextId, hArMark, hArOuterEnv, hSim.outerHeapOnly, hSim.markLeTop,
                                hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
                                hSim.obsEq, hSim.noUaf, hSim.arenaWF, hRcInv', ?_, ?_, hSim.cellsSim⟩
                              · rw [List.map_append, hSim.localEnvSim]; rfl
                              · intro i loc' hi
                                rw [envGet_append_last] at hi
                                by_cases hlt : i < arSt.localEnv.length
                                · simp only [hlt, ↓reduceIte] at hi; exact hSim.localInFrame i loc' hi
                                · simp only [hlt, ↓reduceIte] at hi
                                  by_cases heq : i = arSt.localEnv.length <;> simp [heq] at hi
                          | some ch =>
                              rw [hch] at hRcInv'
                              have hchLt : ch < M := by
                                have hmem := listGetOpt_mem hch
                                have hltP := hOuterWF.dag p c0 ch hpOut hmem
                                omega
                              refine ⟨rfl, hArNextId, hArMark, hArOuterEnv, hSim.outerHeapOnly, hSim.markLeTop,
                                hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
                                hSim.obsEq, hSim.noUaf, hSim.arenaWF, hRcInv', ?_, ?_, ?_⟩
                              · rw [List.map_append, hSim.localEnvSim]; rfl
                              · intro i loc' hi
                                rw [envGet_append_last] at hi
                                by_cases hlt : i < arSt.localEnv.length
                                · simp only [hlt, ↓reduceIte] at hi; exact hSim.localInFrame i loc' hi
                                · simp only [hlt, ↓reduceIte] at hi
                                  by_cases heq : i = arSt.localEnv.length
                                  · simp only [heq, ↓reduceIte, Option.some.injEq, Val.ptr.injEq] at hi
                                    subst hi; exact hchLt
                                  · simp [heq] at hi
                              · intro idx hge hlt c hc
                                dsimp only at hc hlt
                                have hne : M + (idx - mark) ≠ ch := by omega
                                have hIncEq : incRc rcSt.heap ch (M + (idx - mark)) = rcSt.heap (M + (idx - mark)) := by
                                  simp only [incRc]
                                  cases rcSt.heap ch with
                                  | none => rfl
                                  | some cch => simp [heapUpdate, hne]
                                rw [hIncEq] at hc
                                exact hSim.cellsSim idx hge hlt c hc
              | arena idx =>
                  dsimp only [optValToRc, valToRc, locToRc] at hRcLive hRcInv' ⊢
                  cases hRcCell : rcSt.heap (M + (idx - mark)) with
                  | none => exact (hRcLive hRcCell).elim
                  | some cRc =>
                      rw [hRcCell] at hRcInv'
                      dsimp only at hRcInv'
                      rcases hSim.cellsSim idx hInF.1 hInF.2 cRc hRcCell with ⟨ac, hslot, _, hchMap, hchInF⟩
                      rw [← hchMap, listGetOpt_map] at hRcInv'
                      rw [hslot]
                      dsimp only
                      rw [← hchMap, listGetOpt_map]
                      cases hch : listGetOpt ac.children fieldIdx with
                      | none =>
                          rw [hch] at hRcInv'
                          dsimp only [Option.map] at hRcInv' ⊢
                          refine ⟨hArOuterHeap, hArNextId, hArMark, hArOuterEnv, hSim.outerHeapOnly, hSim.markLeTop,
                            hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
                            hSim.obsEq, hSim.noUaf, hSim.arenaWF, hRcInv', ?_, ?_, hSim.cellsSim⟩
                          · rw [List.map_append, hSim.localEnvSim]; rfl
                          · intro i loc' hi
                            rw [envGet_append_last] at hi
                            by_cases hlt : i < arSt.localEnv.length
                            · simp only [hlt, ↓reduceIte] at hi; exact hSim.localInFrame i loc' hi
                            · simp only [hlt, ↓reduceIte] at hi
                              by_cases heq : i = arSt.localEnv.length <;> simp [heq] at hi
                      | some ch =>
                          rw [hch] at hRcInv'
                          dsimp only [Option.map] at hRcInv' ⊢
                          have hchIn : LocInFrame M mark arSt.arena.top ch := hchInF ch (listGetOpt_mem hch)
                          refine ⟨hArOuterHeap, hArNextId, hArMark, hArOuterEnv, hSim.outerHeapOnly, hSim.markLeTop,
                            hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
                            hSim.obsEq, hSim.noUaf, hSim.arenaWF, hRcInv', ?_, ?_, ?_⟩
                          · rw [List.map_append, hSim.localEnvSim]; rfl
                          · intro i loc' hi
                            rw [envGet_append_last] at hi
                            by_cases hlt : i < arSt.localEnv.length
                            · simp only [hlt, ↓reduceIte] at hi; exact hSim.localInFrame i loc' hi
                            · simp only [hlt, ↓reduceIte] at hi
                              by_cases heq : i = arSt.localEnv.length
                              · simp only [heq, ↓reduceIte, Option.some.injEq, Val.ptr.injEq] at hi
                                subst hi; exact hchIn
                              · simp [heq] at hi
                          · intro idx' hge' hlt' c hc
                            by_cases hEqAddr : M + (idx' - mark) = locToRc M mark ch
                            · simp only [incRc] at hc
                              cases hChCell : rcSt.heap (locToRc M mark ch) with
                              | none =>
                                  rw [hChCell] at hc
                                  exact hSim.cellsSim idx' hge' hlt' c hc
                              | some cch =>
                                  rw [hChCell] at hc
                                  simp only [heapUpdate, hEqAddr, ↓reduceIte, Option.some.injEq] at hc
                                  subst hc
                                  rw [← hEqAddr] at hChCell
                                  exact hSim.cellsSim idx' hge' hlt' cch hChCell
                            · dsimp only at hc
                              have hIncEq : incRc rcSt.heap (locToRc M mark ch) (M + (idx' - mark)) =
                                  rcSt.heap (M + (idx' - mark)) := by
                                simp only [incRc]
                                cases rcSt.heap (locToRc M mark ch) with
                                | none => rfl
                                | some cch => simp [heapUpdate, hEqAddr]
                              rw [hIncEq] at hc
                              exact hSim.cellsSim idx' hge' hlt' c hc
  | dupLocal localIdx =>
      dsimp only [stepRc, stepArena] at hRcInv' ⊢
      have hGetMap : envGet rcSt.localEnv localIdx = optValToRc M mark (envGet arSt.localEnv localIdx) := by
        rw [hSim.localEnvSim]
        exact envGet_map (optValToRc M mark) rfl arSt.localEnv localIdx
      rw [hGetMap] at hRcInv' ⊢
      cases hget : envGet arSt.localEnv localIdx with
      | none =>
          rw [hget] at hRcInv'
          dsimp only [optValToRc] at hRcInv' ⊢
          refine ⟨hArOuterHeap, hArNextId, hArMark, hArOuterEnv, hSim.outerHeapOnly, hSim.markLeTop,
            hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
            hSim.obsEq, hSim.noUaf, hSim.arenaWF, hRcInv', ?_, ?_, hSim.cellsSim⟩
          · rw [List.map_append, hSim.localEnvSim]; rfl
          · intro i loc hi
            rw [envGet_append_last] at hi
            by_cases hlt : i < arSt.localEnv.length
            · simp only [hlt, ↓reduceIte] at hi; exact hSim.localInFrame i loc hi
            · simp only [hlt, ↓reduceIte] at hi
              by_cases heq : i = arSt.localEnv.length <;> simp [heq] at hi
      | some v =>
          rw [hget] at hRcInv'
          cases v with
          | scalar s =>
              dsimp only [optValToRc, valToRc] at hRcInv' ⊢
              refine ⟨hArOuterHeap, hArNextId, hArMark, hArOuterEnv, hSim.outerHeapOnly, hSim.markLeTop,
                hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
                hSim.obsEq, hSim.noUaf, hSim.arenaWF, hRcInv', ?_, ?_, hSim.cellsSim⟩
              · rw [List.map_append, hSim.localEnvSim]; rfl
              · intro i loc hi
                rw [envGet_append_last] at hi
                by_cases hlt : i < arSt.localEnv.length
                · simp only [hlt, ↓reduceIte] at hi; exact hSim.localInFrame i loc hi
                · simp only [hlt, ↓reduceIte] at hi
                  by_cases heq : i = arSt.localEnv.length <;> simp [heq] at hi
          | ptr loc =>
              have hInF := hSim.localInFrame localIdx loc hget
              dsimp only [optValToRc, valToRc] at hRcInv' ⊢
              refine ⟨hArOuterHeap, hArNextId, hArMark, hArOuterEnv, hSim.outerHeapOnly, hSim.markLeTop,
                hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
                hSim.obsEq, hSim.noUaf, hSim.arenaWF, hRcInv', ?_, ?_, ?_⟩
              · rw [List.map_append, hSim.localEnvSim]; rfl
              · intro i loc' hi
                rw [envGet_append_last] at hi
                by_cases hlt : i < arSt.localEnv.length
                · simp only [hlt, ↓reduceIte] at hi; exact hSim.localInFrame i loc' hi
                · simp only [hlt, ↓reduceIte] at hi
                  by_cases heq : i = arSt.localEnv.length
                  · simp only [heq, ↓reduceIte, Option.some.injEq, Val.ptr.injEq] at hi
                    subst hi; exact hInF
                  · simp [heq] at hi
              · intro idx' hge' hlt' c hc
                by_cases hEqAddr : M + (idx' - mark) = locToRc M mark loc
                · simp only [incRc] at hc
                  cases hLocCell : rcSt.heap (locToRc M mark loc) with
                  | none =>
                      rw [hLocCell] at hc
                      exact hSim.cellsSim idx' hge' hlt' c hc
                  | some cloc =>
                      rw [hLocCell] at hc
                      simp only [heapUpdate, hEqAddr, ↓reduceIte, Option.some.injEq] at hc
                      subst hc
                      rw [← hEqAddr] at hLocCell
                      exact hSim.cellsSim idx' hge' hlt' cloc hLocCell
                · dsimp only at hc
                  have hIncEq : incRc rcSt.heap (locToRc M mark loc) (M + (idx' - mark)) =
                      rcSt.heap (M + (idx' - mark)) := by
                    simp only [incRc]
                    cases rcSt.heap (locToRc M mark loc) with
                    | none => rfl
                    | some cloc => simp [heapUpdate, hEqAddr]
                  rw [hIncEq] at hc
                  exact hSim.cellsSim idx' hge' hlt' c hc
  | clearLocal localIdx =>
      dsimp only [stepRc, stepArena] at hRcInv' ⊢
      have hGetMap : envGet rcSt.localEnv localIdx = optValToRc M mark (envGet arSt.localEnv localIdx) := by
        rw [hSim.localEnvSim]
        exact envGet_map (optValToRc M mark) rfl arSt.localEnv localIdx
      have hSetMap : envSet rcSt.localEnv localIdx none =
          (envSet arSt.localEnv localIdx none).map (optValToRc M mark) := by
        rw [hSim.localEnvSim]
        exact envSet_map_none (optValToRc M mark) rfl arSt.localEnv localIdx
      have hLocInF' : ∀ i loc, envGet (envSet arSt.localEnv localIdx none) i = some (.ptr loc) →
          LocInFrame M mark arSt.arena.top loc := by
        intro i loc hi
        exact hSim.localInFrame i loc (envGet_envSet_none_of_some hi)
      rw [hGetMap] at hRcInv' ⊢
      cases hget : envGet arSt.localEnv localIdx with
      | none =>
          rw [hget] at hRcInv'
          dsimp only [optValToRc] at hRcInv' ⊢
          exact ⟨hArOuterHeap, hArNextId, hArMark, hArOuterEnv, hSim.outerHeapOnly, hSim.markLeTop,
            hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
            hSim.obsEq, hSim.noUaf, hSim.arenaWF, hRcInv', hSetMap, hLocInF', hSim.cellsSim⟩
      | some v =>
          rw [hget] at hRcInv'
          cases v with
          | scalar s =>
              dsimp only [optValToRc, valToRc] at hRcInv' ⊢
              exact ⟨hArOuterHeap, hArNextId, hArMark, hArOuterEnv, hSim.outerHeapOnly, hSim.markLeTop,
                hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
                hSim.obsEq, hSim.noUaf, hSim.arenaWF, hRcInv', hSetMap, hLocInF', hSim.cellsSim⟩
          | ptr loc =>
              dsimp only [optValToRc, valToRc] at hRcInv' ⊢
              refine ⟨hArOuterHeap, hArNextId, hArMark, hArOuterEnv, hSim.outerHeapOnly, hSim.markLeTop,
                hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
                hSim.obsEq, hSim.noUaf, hSim.arenaWF, hRcInv', hSetMap, hLocInF', ?_⟩
              intro idx' hge' hlt' c' hc'
              rcases dropLoop_live_subset (rcSum rcSt.heap rcSt.nextId) rcSt.heap
                [locToRc M mark loc] rcSt.rcOps rcSt.freeCount (M + (idx' - mark)) c' hc' with
                ⟨c0, hc0, hpay, hch⟩
              rcases hSim.cellsSim idx' hge' hlt' c0 hc0 with ⟨ac, hslot, hpay0, hch0, hinf0⟩
              exact ⟨ac, hslot, hpay0.trans hpay.symm, hch0.trans hch.symm, hinf0⟩
  | evalBinOp op lhs rhs =>
      dsimp only [stepRc, stepArena] at hRcInv' ⊢
      have hGetL : envGet rcSt.localEnv lhs = optValToRc M mark (envGet arSt.localEnv lhs) := by
        rw [hSim.localEnvSim]
        exact envGet_map (optValToRc M mark) rfl arSt.localEnv lhs
      have hGetR : envGet rcSt.localEnv rhs = optValToRc M mark (envGet arSt.localEnv rhs) := by
        rw [hSim.localEnvSim]
        exact envGet_map (optValToRc M mark) rfl arSt.localEnv rhs
      rw [hGetL, hGetR] at hRcInv' ⊢
      cases hL : envGet arSt.localEnv lhs with
      | none =>
          rw [hL] at hRcInv'
          dsimp only [optValToRc] at hRcInv' ⊢
          refine ⟨hArOuterHeap, hArNextId, hArMark, hArOuterEnv, hSim.outerHeapOnly, hSim.markLeTop,
            hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
            by rw [hSim.obsEq], ?_, hSim.arenaWF, hRcInv', ?_, ?_, hSim.cellsSim⟩
          · intro hmem; cases List.mem_append.mp hmem with
            | inl h1 => exact hSim.noUaf h1
            | inr h2 => simp at h2
          · rw [List.map_append, hSim.localEnvSim]; rfl
          · intro i loc hi
            rw [envGet_append_last] at hi
            by_cases hlt : i < arSt.localEnv.length
            · simp only [hlt, ↓reduceIte] at hi; exact hSim.localInFrame i loc hi
            · simp only [hlt, ↓reduceIte] at hi
              by_cases heq : i = arSt.localEnv.length <;> simp [heq] at hi
      | some v1 =>
          rw [hL] at hRcInv'
          cases v1 with
          | ptr loc1 =>
              dsimp only [optValToRc, valToRc] at hRcInv' ⊢
              refine ⟨hArOuterHeap, hArNextId, hArMark, hArOuterEnv, hSim.outerHeapOnly, hSim.markLeTop,
                hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
                by rw [hSim.obsEq], ?_, hSim.arenaWF, hRcInv', ?_, ?_, hSim.cellsSim⟩
              · intro hmem; cases List.mem_append.mp hmem with
                | inl h1 => exact hSim.noUaf h1
                | inr h2 => simp at h2
              · rw [List.map_append, hSim.localEnvSim]; rfl
              · intro i loc hi
                rw [envGet_append_last] at hi
                by_cases hlt : i < arSt.localEnv.length
                · simp only [hlt, ↓reduceIte] at hi; exact hSim.localInFrame i loc hi
                · simp only [hlt, ↓reduceIte] at hi
                  by_cases heq : i = arSt.localEnv.length <;> simp [heq] at hi
          | scalar x =>
              cases hR : envGet arSt.localEnv rhs with
              | none =>
                  rw [hR] at hRcInv'
                  dsimp only [optValToRc, valToRc] at hRcInv' ⊢
                  refine ⟨hArOuterHeap, hArNextId, hArMark, hArOuterEnv, hSim.outerHeapOnly, hSim.markLeTop,
                    hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
                    by rw [hSim.obsEq], ?_, hSim.arenaWF, hRcInv', ?_, ?_, hSim.cellsSim⟩
                  · intro hmem; cases List.mem_append.mp hmem with
                    | inl h1 => exact hSim.noUaf h1
                    | inr h2 => simp at h2
                  · rw [List.map_append, hSim.localEnvSim]; rfl
                  · intro i loc hi
                    rw [envGet_append_last] at hi
                    by_cases hlt : i < arSt.localEnv.length
                    · simp only [hlt, ↓reduceIte] at hi; exact hSim.localInFrame i loc hi
                    · simp only [hlt, ↓reduceIte] at hi
                      by_cases heq : i = arSt.localEnv.length <;> simp [heq] at hi
              | some v2 =>
                  rw [hR] at hRcInv'
                  cases v2 with
                  | ptr loc2 =>
                      dsimp only [optValToRc, valToRc] at hRcInv' ⊢
                      refine ⟨hArOuterHeap, hArNextId, hArMark, hArOuterEnv, hSim.outerHeapOnly, hSim.markLeTop,
                        hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
                        by rw [hSim.obsEq], ?_, hSim.arenaWF, hRcInv', ?_, ?_, hSim.cellsSim⟩
                      · intro hmem; cases List.mem_append.mp hmem with
                        | inl h1 => exact hSim.noUaf h1
                        | inr h2 => simp at h2
                      · rw [List.map_append, hSim.localEnvSim]; rfl
                      · intro i loc hi
                        rw [envGet_append_last] at hi
                        by_cases hlt : i < arSt.localEnv.length
                        · simp only [hlt, ↓reduceIte] at hi; exact hSim.localInFrame i loc hi
                        · simp only [hlt, ↓reduceIte] at hi
                          by_cases heq : i = arSt.localEnv.length <;> simp [heq] at hi
                  | scalar y =>
                      dsimp only [optValToRc, valToRc] at hRcInv' ⊢
                      refine ⟨hArOuterHeap, hArNextId, hArMark, hArOuterEnv, hSim.outerHeapOnly, hSim.markLeTop,
                        hSim.nextIdLockstep, hSim.allocLockstep, hSim.zeroRcOps, hSim.zeroResetOps,
                        by rw [hSim.obsEq], ?_, hSim.arenaWF, hRcInv', ?_, ?_, hSim.cellsSim⟩
                      · intro hmem; cases List.mem_append.mp hmem with
                        | inl h1 => exact hSim.noUaf h1
                        | inr h2 => simp at h2
                      · rw [List.map_append, hSim.localEnvSim]; rfl
                      · intro i loc hi
                        rw [envGet_append_last] at hi
                        by_cases hlt : i < arSt.localEnv.length
                        · simp only [hlt, ↓reduceIte] at hi; exact hSim.localInFrame i loc hi
                        · simp only [hlt, ↓reduceIte] at hi
                          by_cases heq : i = arSt.localEnv.length <;> simp [heq] at hi

/-- Theorem (Part 3b — `run_lockstep_bisim`):
    Multi-step lockstep bisimulation over arbitrary subgraph instruction sequences `prog`. -/
theorem run_lockstep_bisim
    (outerHeap : Heap) (M mark : Nat) :
    ∀ (prog : List Instr) (rcSt : RcState) (arSt : ArenaState),
      HeapWF outerHeap M rcSt.outerEnv →
      SimRel outerHeap M mark rcSt arSt →
      SimRel outerHeap M mark (runRc prog rcSt) (runArena prog arSt)
  | [], _, _, _, hSim => hSim
  | instr :: rest, rcSt, arSt, hOuterWF, hSim => by
      have hSim1 := step_lockstep_bisim outerHeap M mark rcSt arSt instr hOuterWF hSim
      have hOutWF1 : HeapWF outerHeap M (stepRc rcSt instr).outerEnv := by
        rw [stepRc_outerEnv]; exact hOuterWF
      exact run_lockstep_bisim outerHeap M mark rest (stepRc rcSt instr) (stepArena arSt instr) hOutWF1 hSim1

/-- Helper: deep recursive value trees of outer heap pointers match between
    `outerHeap` and any `rcHeap` satisfying `OuterPreserved outerHeap M rcHeap`. -/
private theorem evalLocTree_outerPreserved
    (outerHeap rcHeap : Heap) (M : Nat) (hOuterDag : HeapDAG outerHeap)
    (hOuter : OuterPreserved outerHeap M rcHeap) (a1 a2 : BumpArena) :
    ∀ (fuel p : Nat), p < M →
      evalLocTree outerHeap a1 fuel (.heap p) = evalLocTree rcHeap a2 fuel (.heap p)
  | 0, _, _ => rfl
  | fuel + 1, p, hpM => by
      simp only [evalLocTree]
      rcases hOuter p hpM with ⟨hnone0, hsome0⟩
      cases h0 : outerHeap p with
      | none =>
          rw [hnone0 h0]
      | some c0 =>
          rcases hsome0 c0 h0 with ⟨c, hc, hpay, hch⟩
          rw [hc]
          dsimp only
          rw [hpay, hch]
          congr 1
          apply List.map_congr_left
          intro ch hmem
          have hchLt : ch < p := hOuterDag p c0 ch h0 hmem
          exact evalLocTree_outerPreserved outerHeap rcHeap M hOuterDag hOuter a1 a2 fuel ch (by omega)

/-- Theorem (Part 3c — `evalValTree_sim_eq`):
    For any value in `arSt.localEnv` (or any valid in-frame location) whose mapped
    Perceus RC location is live, its deep recursive `ValTree` snapshot in the
    Bump-Arena machine is IDENTICAL to its deep `ValTree` snapshot in the Perceus RC machine. -/
theorem evalValTree_sim_eq
    (outerHeap : Heap) (M mark : Nat) (rcSt : RcState) (arSt : ArenaState)
    (hOuterDag : HeapDAG outerHeap)
    (hSim : SimRel outerHeap M mark rcSt arSt) :
    ∀ (fuel : Nat) (loc : Loc),
      LocInFrame M mark arSt.arena.top loc →
      rcSt.heap (locToRc M mark loc) ≠ none →
      evalLocTree arSt.outerHeap arSt.arena fuel loc =
        evalLocTree rcSt.heap emptyArena fuel (.heap (locToRc M mark loc))
  | 0, _, _, _ => rfl
  | fuel + 1, .heap p, hInF, _ => by
      rw [hSim.outerHeapEq]
      exact evalLocTree_outerPreserved outerHeap rcSt.heap M hOuterDag hSim.rcInv.outerPres
        arSt.arena emptyArena (fuel + 1) p hInF
  | fuel + 1, .arena idx, hInF, hLive => by
      simp only [evalLocTree, locToRc] at hLive ⊢
      cases hRcCell : rcSt.heap (M + (idx - mark)) with
      | none => exact (hLive hRcCell).elim
      | some cRc =>
          rcases hSim.cellsSim idx hInF.1 hInF.2 cRc hRcCell with ⟨ac, hslot, hpay, hchMap, hchInF⟩
          rw [hslot]
          dsimp only
          rw [hpay, ← hchMap]
          congr 1
          rw [List.map_map]
          apply List.map_congr_left
          intro ch hmem
          have hchIn : LocInFrame M mark arSt.arena.top ch := hchInF ch hmem
          have hchLive : rcSt.heap (locToRc M mark ch) ≠ none := by
            have hchMemRc : locToRc M mark ch ∈ cRc.children := by
              rw [← hchMap]; exact List.mem_map_of_mem hmem
            have hIdxLt : M + (idx - mark) < rcSt.nextId := by
              rw [hSim.nextIdLockstep]; have := hInF.1; have := hInF.2; omega
            have hCellPos : 0 < cellRefs rcSt.heap (M + (idx - mark)) (locToRc M mark ch) := by
              simp only [cellRefs, hRcCell]
              exact countPtr_pos_of_mem hchMemRc
            have hHeapPos : 0 < heapRefs rcSt.heap rcSt.nextId (locToRc M mark ch) := by
              have h1 : heapRefs rcSt.heap (M + (idx - mark) + 1) (locToRc M mark ch) ≤
                  heapRefs rcSt.heap rcSt.nextId (locToRc M mark ch) :=
                heapRefs_mono rcSt.heap (by omega) (locToRc M mark ch)
              simp only [heapRefs] at h1
              omega
            have hRcQ := hSim.rcInv.rcExact (locToRc M mark ch)
            intro hnone
            rw [hnone] at hRcQ
            omega
          exact evalValTree_sim_eq outerHeap M mark rcSt arSt hOuterDag hSim fuel ch hchIn hchLive

/-! ============================================================================
    Part 4: Main End-to-End Whole-Subgraph Mark-Reset Soundness Theorem
    ============================================================================ -/

/-- Construct initial Perceus RC state at bump-frame entry. -/
def initRcState (outerHeap : Heap) (M : Nat) (outerEnv : Env) : RcState :=
  { heap := outerHeap
    nextId := M
    outerEnv := outerEnv
    localEnv := []
    obs := []
    rcOps := 0
    allocCount := 0
    freeCount := 0 }

/-- Construct initial Hybrid Heap + Bump-Arena state at bump-frame entry (`mark = arena0.top`). -/
def initArenaState (outerHeap : Heap) (M : Nat) (arena0 : BumpArena) (outerEnv : Env) : ArenaState :=
  { outerHeap := outerHeap
    outerNextId := M
    arena := arena0
    mark := arena0.top
    outerEnv := outerEnv
    localEnv := []
    obs := []
    rcOps := 0
    allocCount := 0
    resetOps := 0 }

/-- Theorem (Part 4 — `bump_arena_mark_reset_sound`):
    End-to-End Zero-Trust Soundness of Beyond-Perceus #3 Whole-Subgraph
    Mark-Reset Bump-Arena Reclamation!

    Given:
    - Any well-formed outer Perceus RC heap `(outerHeap, M, outerEnv)` (`HeapWF`),
    - Any well-formed pre-existing bump arena `arena0` (`FullArenaWF`, `mark = arena0.top`),
    - Any subgraph instruction sequence `prog : List Instr`,
    - Any return register `retReg : Nat` whose value satisfies the formal
      Non-Escape Predicate (`NonEscapingOptVal mark arMid.arena.top retVal_ar`),

    executing `prog` followed by O(1) `exitFrameArena` vs standard Perceus RC
    `exitFrameRc` guarantees:
    1. **Observational Equivalence**:
       - Exact step-by-step observation trace equality (`arPost.obs = rcPost.obs`), with zero UAF (`Obs.uaf ∉ arPost.obs`).
       - Exact deep recursive value-tree equality of the returned value between `arPost`, `arMid`, and `rcPost` for every fuel `fuel`.
       - Exact deep recursive value-tree equality of every surviving outer root between `arPost`, `rcPost`, and the initial pre-frame state.
    2. **Zero Dangling Pointers**:
       - Every surviving outer root is valid (`ValidEnv`) in both `arPost` and `rcPost`.
       - The returned value is valid (`ValidOptVal`) in `arPost` and `rcPost`.
    3. **Zero Memory Leaks**:
       - `arPost.arena.top = mark`, `arenaLiveInFrame arPost.arena mark = 0`, and `∀ idx ≥ mark, arPost.arena.slots idx = none`.
       - `∀ q ≥ M, rcPost.heap q = none`.
    4. **Exact Memory Conservation & O(1) Reclamation**:
       - `arPost.outerHeap = rcPost.heap` pointwise (both equal `outerHeap` verbatim, including exact RC!).
       - `liveCount arPost.outerHeap M = liveCount rcPost.heap rcPost.nextId = liveCount outerHeap M`.
       - `rcPost.freeCount = rcPost.allocCount = arMid.allocCount` (every allocated cell reclaimed).
       - `arPost.rcOps = 0` and `arPost.resetOps = 1` (zero per-object RC traffic, O(1) single mark-reset).
       - Full arena well-formedness (`FullArenaWF`) preserved after reset. -/
theorem bump_arena_mark_reset_sound
    (outerHeap : Heap) (M : Nat) (outerEnv : Env)
    (arena0 : BumpArena)
    (hOuterWF : HeapWF outerHeap M outerEnv)
    (hOuterHeapOnly : OuterEnvHeapOnly M outerEnv)
    (hArenaWF0 : FullArenaWF outerHeap M arena0)
    (prog : List Instr)
    (retReg : Nat)
    (hRetNonEscaping :
      let arMid := runArena prog (initArenaState outerHeap M arena0 outerEnv)
      NonEscapingOptVal arena0.top arMid.arena.top (envGet arMid.localEnv retReg)) :
    let mark := arena0.top
    let rcMid := runRc prog (initRcState outerHeap M outerEnv)
    let arMid := runArena prog (initArenaState outerHeap M arena0 outerEnv)
    let rcPost := exitFrameRc rcMid
    let arPost := exitFrameArena arMid
    let retValAr := envGet arMid.localEnv retReg
    let retValRc := envGet rcMid.localEnv retReg
    -- 1. Observational equivalence & zero UAF
    arPost.obs = rcPost.obs ∧
    Obs.uaf ∉ arPost.obs ∧
    (∀ fuel,
      evalOptValTree arPost.outerHeap arPost.arena fuel retValAr =
        evalOptValTree arMid.outerHeap arMid.arena fuel retValAr ∧
      evalOptValTree arPost.outerHeap arPost.arena fuel retValAr =
        evalOptValTree rcPost.heap emptyArena fuel retValRc) ∧
    (∀ fuel i,
      evalOptValTree arPost.outerHeap arPost.arena fuel (envGet outerEnv i) =
        evalOptValTree rcPost.heap emptyArena fuel (envGet outerEnv i) ∧
      evalOptValTree arPost.outerHeap arPost.arena fuel (envGet outerEnv i) =
        evalOptValTree outerHeap arena0 fuel (envGet outerEnv i)) ∧
    -- 2. Zero dangling pointers
    ValidEnv arPost.outerHeap M arPost.arena outerEnv ∧
    ValidOptVal arPost.outerHeap M arPost.arena retValAr ∧
    ValidOptVal rcPost.heap M emptyArena retValRc ∧
    -- 3. Zero memory leaks
    arPost.arena.top = mark ∧
    arenaLiveInFrame arPost.arena mark = 0 ∧
    (∀ idx, mark ≤ idx → arPost.arena.slots idx = none) ∧
    (∀ q, M ≤ q → rcPost.heap q = none) ∧
    -- 4. Exact memory conservation & O(1) reclamation
    (∀ p, arPost.outerHeap p = rcPost.heap p ∧ rcPost.heap p = outerHeap p) ∧
    liveCount arPost.outerHeap M = liveCount rcPost.heap rcPost.nextId ∧
    rcPost.freeCount = rcPost.allocCount ∧
    rcPost.allocCount = arMid.allocCount ∧
    arPost.rcOps = 0 ∧
    arPost.resetOps = 1 ∧
    FullArenaWF arPost.outerHeap M arPost.arena := by
  have hInitRcInv : RcFrameInv outerHeap M (initRcState outerHeap M outerEnv) := by
    refine ⟨Nat.le_refl _, hOuterWF.bounded, hOuterWF.dag, ?_, ?_, by simp [initRcState]⟩
    · simp only [initRcState, List.append_nil]; exact hOuterWF.rcExact
    · intro q _; exact ⟨fun h => h, fun c0 h => ⟨c0, h, rfl, rfl⟩⟩
  have hInitSim : SimRel outerHeap M arena0.top
      (initRcState outerHeap M outerEnv) (initArenaState outerHeap M arena0 outerEnv) := by
    refine ⟨rfl, rfl, rfl, rfl, hOuterHeapOnly, Nat.le_refl _, by simp [initRcState, initArenaState],
      rfl, rfl, rfl, rfl, by simp [initArenaState], hArenaWF0, hInitRcInv, rfl, ?_, ?_⟩
    · intro i loc hi; simp [initArenaState, envGet] at hi
    · intro idx hge hlt; simp [initArenaState] at hlt; omega
  have hSimMid := run_lockstep_bisim outerHeap M arena0.top prog
    (initRcState outerHeap M outerEnv) (initArenaState outerHeap M arena0 outerEnv) hOuterWF hInitSim
  let rcMid := runRc prog (initRcState outerHeap M outerEnv)
  let arMid := runArena prog (initArenaState outerHeap M arena0 outerEnv)
  have hRcOuterEnv : rcMid.outerEnv = outerEnv := by
    have h := (runRc_preserves_wf_and_outer outerHeap M prog (initRcState outerHeap M outerEnv) hOuterWF hInitRcInv).2
    exact h
  have hOuterWFMid : HeapWF outerHeap M rcMid.outerEnv := by rw [hRcOuterEnv]; exact hOuterWF
  have hRcReclaim := rc_frame_exit_reclaims_all_frame_cells outerHeap M rcMid hOuterWFMid hSimMid.rcInv
  have hRcRestore := rc_frame_exit_restores_outer_heap outerHeap M rcMid hOuterWFMid hSimMid.rcInv
  have hRcCons := rc_frame_exit_exact_conservation outerHeap M rcMid hOuterWFMid hSimMid.rcInv
  rcases bumpReset_preserves_wf_and_reclaims outerHeap M arMid.arena hSimMid.arenaWF arena0.top hSimMid.markLeTop with
    ⟨hArenaWFPost, hTopPost, hLiveFramePost, hSlotsBelow, hSlotsAbove⟩
  have hRetMap : envGet rcMid.localEnv retReg = optValToRc M arena0.top (envGet arMid.localEnv retReg) := by
    rw [hSimMid.localEnvSim]
    exact envGet_map (optValToRc M arena0.top) rfl arMid.localEnv retReg
  have hOuterValid : ValidEnv outerHeap M (bumpReset arMid.arena arena0.top) outerEnv := by
    intro i
    cases hget : envGet outerEnv i with
    | none => trivial
    | some v =>
        have hv := hOuterHeapOnly i v hget
        cases v with
        | scalar _ => trivial
        | ptr loc =>
            cases loc with
            | arena _ => exact hv.elim
            | heap p =>
                refine ⟨hv, ?_⟩
                have hpos := rootRefs_pos_of_envGet hget
                have hrc := hOuterWF.rcExact p
                intro hnone
                rw [hnone] at hrc
                omega
  have hRetNotArena : ∀ idx, envGet arMid.localEnv retReg ≠ some (.ptr (.arena idx)) := by
    intro idx heq
    have hInF := hSimMid.localInFrame retReg (.arena idx) heq
    have hNe : NonEscapingOptVal arena0.top arMid.arena.top (some (.ptr (.arena idx))) := by
      rw [← heq]; exact hRetNonEscaping
    exact hNe hInF
  have hRetValidAr : ValidOptVal outerHeap M (bumpReset arMid.arena arena0.top) (envGet arMid.localEnv retReg) := by
    cases hget : envGet arMid.localEnv retReg with
    | none => trivial
    | some v =>
        cases v with
        | scalar _ => trivial
        | ptr loc =>
            cases loc with
            | arena idx => exact (hRetNotArena idx hget).elim
            | heap p =>
                have hpM : p < M := hSimMid.localInFrame retReg (.heap p) hget
                have hRcGet : envGet rcMid.localEnv retReg = some (.ptr (.heap p)) := by
                  rw [hRetMap, hget]; rfl
                have hpos := rootRefs_pos_of_envGet hRcGet
                have hrc := hSimMid.rcInv.rcExact p
                have hpLiveRc : rcMid.heap p ≠ none := by
                  intro hnone
                  rw [hnone] at hrc
                  have happ := rootRefs_append rcMid.outerEnv rcMid.localEnv p
                  dsimp only [rcMid] at happ hpos
                  dsimp only at hrc
                  omega
                refine ⟨hpM, ?_⟩
                intro hnone0
                exact hpLiveRc ((hSimMid.rcInv.outerPres p hpM).1 hnone0)
  have hRetEq : envGet rcMid.localEnv retReg = envGet arMid.localEnv retReg := by
    rw [hRetMap]
    cases hget : envGet arMid.localEnv retReg with
    | none => rfl
    | some v =>
        cases v with
        | scalar _ => rfl
        | ptr loc =>
            cases loc with
            | arena idx => exact (hRetNotArena idx hget).elim
            | heap p => rfl
  have hRcHeapEqOuter : (exitFrameRc rcMid).heap = outerHeap := funext hRcRestore
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- arPost.obs = rcPost.obs
    dsimp only [exitFrameArena, exitFrameRc]
    exact hSimMid.obsEq.symm
  · -- Obs.uaf ∉ arPost.obs
    dsimp only [exitFrameArena]
    exact hSimMid.noUaf
  · -- Deep return value observational equivalence
    intro fuel
    dsimp only [exitFrameArena]
    rw [hSimMid.outerHeapEq, hSimMid.markEq, hRetEq, hRcHeapEqOuter]
    cases hget : envGet arMid.localEnv retReg with
    | none => exact ⟨rfl, rfl⟩
    | some v =>
        cases v with
        | scalar _ => exact ⟨rfl, rfl⟩
        | ptr loc =>
            cases loc with
            | arena idx => exact (hRetNotArena idx hget).elim
            | heap p =>
                refine ⟨?_, ?_⟩
                · simp only [evalOptValTree, evalValTree]
                  exact congrArg some (evalLocTree_heap_arena_irrel outerHeap (bumpReset arMid.arena arena0.top) arMid.arena fuel p)
                · simp only [evalOptValTree, evalValTree]
                  exact congrArg some (evalLocTree_heap_arena_irrel outerHeap (bumpReset arMid.arena arena0.top) emptyArena fuel p)
  · -- Deep outer root observational equivalence
    intro fuel i
    dsimp only [exitFrameArena]
    rw [hSimMid.outerHeapEq, hSimMid.markEq, hRcHeapEqOuter]
    cases hget : envGet outerEnv i with
    | none => exact ⟨rfl, rfl⟩
    | some v =>
        have hv := hOuterHeapOnly i v hget
        cases v with
        | scalar _ => exact ⟨rfl, rfl⟩
        | ptr loc =>
            cases loc with
            | arena _ => exact hv.elim
            | heap p =>
                refine ⟨?_, ?_⟩
                · simp only [evalOptValTree, evalValTree]
                  exact congrArg some (evalLocTree_heap_arena_irrel outerHeap (bumpReset arMid.arena arena0.top) emptyArena fuel p)
                · simp only [evalOptValTree, evalValTree]
                  exact congrArg some (evalLocTree_heap_arena_irrel outerHeap (bumpReset arMid.arena arena0.top) arena0 fuel p)
  · -- ValidEnv outerEnv
    dsimp only [exitFrameArena]
    rw [hSimMid.outerHeapEq, hSimMid.markEq]
    exact hOuterValid
  · -- ValidOptVal retValAr
    dsimp only [exitFrameArena]
    rw [hSimMid.outerHeapEq, hSimMid.markEq]
    exact hRetValidAr
  · -- ValidOptVal retValRc
    rw [hRetEq, hRcHeapEqOuter]
    cases hget : envGet arMid.localEnv retReg with
    | none => trivial
    | some v =>
        cases v with
        | scalar _ => trivial
        | ptr loc =>
            cases loc with
            | arena idx => exact (hRetNotArena idx hget).elim
            | heap p =>
                rw [hget] at hRetValidAr
                exact hRetValidAr
  · -- arPost.arena.top = mark
    dsimp only [exitFrameArena]; rw [hSimMid.markEq]; exact hTopPost
  · -- arenaLiveInFrame = 0
    dsimp only [exitFrameArena]; rw [hSimMid.markEq]; exact hLiveFramePost
  · -- ∀ idx ≥ mark, slots idx = none
    dsimp only [exitFrameArena]; rw [hSimMid.markEq]; exact hSlotsAbove
  · -- ∀ q ≥ M, rcPost.heap q = none
    exact hRcReclaim
  · -- arPost.outerHeap p = rcPost.heap p = outerHeap p
    intro p
    dsimp only [exitFrameArena]
    rw [hSimMid.outerHeapEq, hRcRestore p]
    exact ⟨rfl, rfl⟩
  · -- liveCount exact conservation
    dsimp only [exitFrameArena]
    rw [hSimMid.outerHeapEq]
    exact hRcCons.1.symm
  · -- rcPost.freeCount = rcPost.allocCount
    exact hRcCons.2
  · -- rcPost.allocCount = arMid.allocCount
    dsimp only [exitFrameRc]
    exact hSimMid.allocLockstep
  · -- arPost.rcOps = 0
    dsimp only [exitFrameArena]; exact hSimMid.zeroRcOps
  · -- arPost.resetOps = 1
    dsimp only [exitFrameArena]; rw [hSimMid.zeroResetOps]
  · -- FullArenaWF preserved
    dsimp only [exitFrameArena]
    rw [hSimMid.outerHeapEq, hSimMid.markEq]
    exact hArenaWFPost

/-! ============================================================================
    Part 5: Nested Multi-Frame Mark-Reset Stack Composition
    ============================================================================ -/

/-- Theorem (Part 5 — `nested_bump_frame_mark_reset_sound`):
    Nested LIFO bump-arena frames (`markOuter ≤ markInner ≤ topInner`) compose
    soundly:
    1. Resetting the inner frame to `markInner` reclaims `[markInner, topInner)`
       in O(1) while preserving all outer-frame slots `[markOuter, markInner)`
       and all pre-outer slots `< markOuter`, keeping every outer-frame root
       valid and observationally identical (`evalValTree`).
    2. Subsequently resetting the outer frame to `markOuter` reclaims ALL slots
       in `[markOuter, topInner)` in O(1), restoring `top = markOuter` with
       `arenaLiveInFrame = 0` and preserving `FullArenaWF`. -/
theorem nested_bump_frame_mark_reset_sound
    (h : Heap) (M : Nat) (a : BumpArena)
    (hwf : FullArenaWF h M a)
    (markOuter markInner : Nat)
    (hStack : markOuter ≤ markInner ∧ markInner ≤ a.top)
    (outerFrameRoots : Env)
    (hRootsValid : ValidEnv h M a outerFrameRoots)
    (hRootsNonEscInner : NonEscapingEnv markInner a.top outerFrameRoots)
    (preOuterRoots : Env)
    (hPreValid : ValidEnv h M a preOuterRoots)
    (hPreNonEscOuter : NonEscapingEnv markOuter a.top preOuterRoots) :
    let aAfterInner := bumpReset a markInner
    let aAfterOuter := bumpReset aAfterInner markOuter
    -- After inner reset: outer-frame roots survive intact & valid, inner frame reclaimed
    FullArenaWF h M aAfterInner ∧
    aAfterInner.top = markInner ∧
    arenaLiveInFrame aAfterInner markInner = 0 ∧
    (∀ idx, markInner ≤ idx → aAfterInner.slots idx = none) ∧
    (∀ idx, idx < markInner → aAfterInner.slots idx = a.slots idx) ∧
    ValidEnv h M aAfterInner outerFrameRoots ∧
    (∀ fuel i, evalOptValTree h aAfterInner fuel (envGet outerFrameRoots i) =
      evalOptValTree h a fuel (envGet outerFrameRoots i)) ∧
    -- After outer reset: entire nested span [markOuter, top) reclaimed, pre-outer roots intact
    FullArenaWF h M aAfterOuter ∧
    aAfterOuter.top = markOuter ∧
    arenaLiveInFrame aAfterOuter markOuter = 0 ∧
    (∀ idx, markOuter ≤ idx → aAfterOuter.slots idx = none) ∧
    ValidEnv h M aAfterOuter preOuterRoots ∧
    (∀ fuel i, evalOptValTree h aAfterOuter fuel (envGet preOuterRoots i) =
      evalOptValTree h a fuel (envGet preOuterRoots i)) := by
  rcases hStack with ⟨hOM, hMT⟩
  rcases bumpReset_preserves_wf_and_reclaims h M a hwf markInner hMT with
    ⟨hwfInner, hTopInner, hLiveInner, hBelowInner, hAboveInner⟩
  have hLeOuter : markOuter ≤ (bumpReset a markInner).top := by rw [hTopInner]; exact hOM
  rcases bumpReset_preserves_wf_and_reclaims h M (bumpReset a markInner) hwfInner markOuter hLeOuter with
    ⟨hwfOuter, hTopOuter, hLiveOuter, hBelowOuter, hAboveOuter⟩
  have hOuterRootsValidAfterInner : ValidEnv h M (bumpReset a markInner) outerFrameRoots := by
    intro i
    have hv := hRootsValid i
    have hne := hRootsNonEscInner i
    cases hget : envGet outerFrameRoots i with
    | none => trivial
    | some v =>
        rw [hget] at hv hne
        cases v with
        | scalar _ => trivial
        | ptr loc =>
            cases loc with
            | heap p => exact hv
            | arena idx =>
                dsimp only [ValidOptVal, ValidVal, ValidLoc, NonEscapingOptVal, NonEscapingVal, NonEscapingLoc] at hv hne ⊢
                have hlt : idx < markInner := by omega
                refine ⟨by rw [hTopInner]; exact hlt, ?_⟩
                rw [hBelowInner idx hlt]
                exact hv.2
  have hPreValidAfterInner : ValidEnv h M (bumpReset a markInner) preOuterRoots := by
    intro i
    have hv := hPreValid i
    have hne := hPreNonEscOuter i
    cases hget : envGet preOuterRoots i with
    | none => trivial
    | some v =>
        rw [hget] at hv hne
        cases v with
        | scalar _ => trivial
        | ptr loc =>
            cases loc with
            | heap p => exact hv
            | arena idx =>
                dsimp only [ValidOptVal, ValidVal, ValidLoc, NonEscapingOptVal, NonEscapingVal, NonEscapingLoc] at hv hne ⊢
                have hlt : idx < markOuter := by omega
                refine ⟨by rw [hTopInner]; omega, ?_⟩
                rw [hBelowInner idx (by omega)]
                exact hv.2
  have hPreValidAfterOuter : ValidEnv h M (bumpReset (bumpReset a markInner) markOuter) preOuterRoots := by
    intro i
    have hv := hPreValidAfterInner i
    have hne := hPreNonEscOuter i
    have hv0 := hPreValid i
    cases hget : envGet preOuterRoots i with
    | none => trivial
    | some v =>
        rw [hget] at hv hne hv0
        cases v with
        | scalar _ => trivial
        | ptr loc =>
            cases loc with
            | heap p => exact hv
            | arena idx =>
                dsimp only [ValidOptVal, ValidVal, ValidLoc, NonEscapingOptVal, NonEscapingVal, NonEscapingLoc] at hv hne hv0 ⊢
                have hlt : idx < markOuter := by omega
                refine ⟨by rw [hTopOuter]; exact hlt, ?_⟩
                rw [hBelowOuter idx hlt]
                exact hv.2
  refine ⟨hwfInner, hTopInner, hLiveInner, hAboveInner, hBelowInner, hOuterRootsValidAfterInner, ?_,
    hwfOuter, hTopOuter, hLiveOuter, hAboveOuter, hPreValidAfterOuter, ?_⟩
  · intro fuel i
    have hv := hRootsValid i
    have hne := hRootsNonEscInner i
    cases hget : envGet outerFrameRoots i with
    | none => rfl
    | some v =>
        rw [hget] at hv hne
        exact congrArg some (evalValTree_bumpReset_eq h M a hwf markInner hMT fuel v hv hne)
  · intro fuel i
    have hv0 := hPreValid i
    have hne0 := hPreNonEscOuter i
    have hv1 := hPreValidAfterInner i
    cases hget : envGet preOuterRoots i with
    | none => rfl
    | some v =>
        rw [hget] at hv0 hne0 hv1
        have hneInner : NonEscapingVal markInner a.top v := by
          cases v with
          | scalar _ => trivial
          | ptr loc =>
              cases loc with
              | heap _ => trivial
              | arena idx =>
                  dsimp only [NonEscapingOptVal, NonEscapingVal, NonEscapingLoc] at hne0 ⊢
                  omega
        have hneOuter1 : NonEscapingVal markOuter (bumpReset a markInner).top v := by
          cases v with
          | scalar _ => trivial
          | ptr loc =>
              cases loc with
              | heap _ => trivial
              | arena idx =>
                  dsimp only [ValidOptVal, ValidVal, ValidLoc, NonEscapingOptVal, NonEscapingVal, NonEscapingLoc] at hv0 hne0 ⊢
                  rw [hTopInner]
                  omega
        have hEq1 := evalValTree_bumpReset_eq h M a hwf markInner hMT fuel v hv0 hneInner
        have hEq2 := evalValTree_bumpReset_eq h M (bumpReset a markInner) hwfInner markOuter hLeOuter fuel v hv1 hneOuter1
        exact congrArg some (hEq2.trans hEq1)

/-! ============================================================================
    Part 6: Fail-Closed Negative-Control Counterexamples
    ============================================================================ -/

/-- Negative Control 1 (`neg_escaping_return_ptr_dangles`):
    Returning a frame-local bump-arena pointer `idx ∈ [mark, top)` violates
    `NonEscapingVal` and yields a dangling pointer (`¬ ValidVal`, deep snapshot
    `evalValTree = .dangling`) after `bumpReset`. -/
theorem neg_escaping_return_ptr_dangles :
    let h0 : Heap := fun _ => none
    let a0 : BumpArena := emptyArena
    let (a1, idx) := arenaAlloc a0 { payload := 42, children := [] }
    let aRst := bumpReset a1 a0.top
    let escaped := Val.ptr (.arena idx)
    ¬ NonEscapingVal a0.top a1.top escaped ∧
    ¬ ValidVal h0 0 aRst escaped ∧
    evalValTree h0 aRst 4 escaped = .dangling := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    simp [emptyArena, NonEscapingVal, NonEscapingLoc] at hne
  · intro hv
    simp [emptyArena, bumpReset, ValidVal, ValidLoc] at hv
  · simp [emptyArena, bumpReset, evalValTree, evalLocTree]

/-- Negative Control 2 (`neg_escaping_outer_root_dangles`):
    If a surviving outer root holds a pointer into the bump frame `[mark, top)`,
    `NonEscapingEnv` fails and `bumpReset` turns that surviving outer root into
    a dangling pointer whose dereference in `stepArena .readPayload` emits `Obs.uaf`. -/
theorem neg_escaping_outer_root_dangles :
    let h0 : Heap := fun _ => none
    let a0 : BumpArena := emptyArena
    let (a1, idx) := arenaAlloc a0 { payload := 77, children := [] }
    let aRst := bumpReset a1 a0.top
    let badOuterEnv : Env := [some (.ptr (.arena idx))]
    let stPost : ArenaState :=
      { outerHeap := h0, outerNextId := 0, arena := aRst, mark := 0,
        outerEnv := badOuterEnv, localEnv := [some (.ptr (.arena idx))],
        obs := [], rcOps := 0, allocCount := 1, resetOps := 1 }
    ¬ NonEscapingEnv a0.top a1.top badOuterEnv ∧
    ¬ ValidEnv h0 0 aRst badOuterEnv ∧
    (stepArena stPost (.readPayload 0)).obs = [.uaf] := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    have h0 := hne 0
    simp [emptyArena, envGet, NonEscapingOptVal, NonEscapingVal, NonEscapingLoc] at h0
  · intro hv
    have h0 := hv 0
    simp [emptyArena, bumpReset, envGet, ValidOptVal, ValidVal, ValidLoc] at h0
  · simp [emptyArena, bumpReset, stepArena, envGet]

/-- Negative Control 3 (`neg_missing_reset_leaks_arena_frame`):
    Omitting O(1) `bumpReset` at frame exit after allocating 2 frame-local nodes
    leaks 2 arena slots (`arenaLiveInFrame = 2 ≠ 0`), breaking exact memory
    conservation against Perceus RC (`liveCount = 0`). -/
theorem neg_missing_reset_leaks_arena_frame :
    let h0 : Heap := fun _ => none
    let prog : List Instr := [.allocNode 10 [], .allocNode 20 [0]]
    let arMid := runArena prog (initArenaState h0 0 emptyArena [])
    let rcPost := exitFrameRc (runRc prog (initRcState h0 0 []))
    arenaLiveInFrame arMid.arena 0 = 2 ∧
    arenaLiveInFrame arMid.arena 0 ≠ liveCount rcPost.heap rcPost.nextId := by
  decide

/-- Negative Control 4 (`neg_reset_below_mark_corrupts_outer_frame`):
    Resetting `top` strictly below `mark` (`resetTarget = 0 < mark = 1`) destroys
    a surviving outer-frame cell at slot `0`, causing `evalValTree` to return
    `.dangling` instead of `.node 99 []`. -/
theorem neg_reset_below_mark_corrupts_outer_frame :
    let h0 : Heap := fun _ => none
    let (aOuter, outerIdx) := arenaAlloc emptyArena { payload := 99, children := [] }
    let (aInner, _) := arenaAlloc aOuter { payload := 123, children := [.arena outerIdx] }
    let aCorrupt := bumpReset aInner 0
    evalValTree h0 aOuter 4 (.ptr (.arena outerIdx)) = .node 99 [] ∧
    evalValTree h0 aCorrupt 4 (.ptr (.arena outerIdx)) = .dangling := by
  constructor
  · simp [emptyArena, evalValTree, evalLocTree]
  · simp [emptyArena, bumpReset, evalValTree, evalLocTree]

/-! ============================================================================
    Zero-Trust Axiom Verification Guards
    ============================================================================ -/

/--
info: 'ZedVerify.BumpArenaMarkResetSound.arena_dag_below_mark_closed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BumpArenaMarkResetSound.arena_dag_below_mark_closed

/--
info: 'ZedVerify.BumpArenaMarkResetSound.bumpReset_preserves_wf_and_reclaims' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BumpArenaMarkResetSound.bumpReset_preserves_wf_and_reclaims

/--
info: 'ZedVerify.BumpArenaMarkResetSound.evalValTree_bumpReset_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BumpArenaMarkResetSound.evalValTree_bumpReset_eq

/--
info: 'ZedVerify.BumpArenaMarkResetSound.dropLoop_preserves_wf_and_outer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BumpArenaMarkResetSound.dropLoop_preserves_wf_and_outer

/--
info: 'ZedVerify.BumpArenaMarkResetSound.stepRc_preserves_wf_and_outer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BumpArenaMarkResetSound.stepRc_preserves_wf_and_outer

/--
info: 'ZedVerify.BumpArenaMarkResetSound.runRc_preserves_wf_and_outer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BumpArenaMarkResetSound.runRc_preserves_wf_and_outer

/--
info: 'ZedVerify.BumpArenaMarkResetSound.rc_frame_exit_reclaims_all_frame_cells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BumpArenaMarkResetSound.rc_frame_exit_reclaims_all_frame_cells

/--
info: 'ZedVerify.BumpArenaMarkResetSound.rc_frame_exit_restores_outer_heap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BumpArenaMarkResetSound.rc_frame_exit_restores_outer_heap

/--
info: 'ZedVerify.BumpArenaMarkResetSound.rc_frame_exit_exact_conservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BumpArenaMarkResetSound.rc_frame_exit_exact_conservation

/--
info: 'ZedVerify.BumpArenaMarkResetSound.step_lockstep_bisim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BumpArenaMarkResetSound.step_lockstep_bisim

/--
info: 'ZedVerify.BumpArenaMarkResetSound.run_lockstep_bisim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BumpArenaMarkResetSound.run_lockstep_bisim

/--
info: 'ZedVerify.BumpArenaMarkResetSound.evalValTree_sim_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BumpArenaMarkResetSound.evalValTree_sim_eq

/--
info: 'ZedVerify.BumpArenaMarkResetSound.bump_arena_mark_reset_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BumpArenaMarkResetSound.bump_arena_mark_reset_sound

/--
info: 'ZedVerify.BumpArenaMarkResetSound.nested_bump_frame_mark_reset_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BumpArenaMarkResetSound.nested_bump_frame_mark_reset_sound

/--
info: 'ZedVerify.BumpArenaMarkResetSound.neg_escaping_return_ptr_dangles' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BumpArenaMarkResetSound.neg_escaping_return_ptr_dangles

/--
info: 'ZedVerify.BumpArenaMarkResetSound.neg_escaping_outer_root_dangles' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BumpArenaMarkResetSound.neg_escaping_outer_root_dangles

/--
info: 'ZedVerify.BumpArenaMarkResetSound.neg_missing_reset_leaks_arena_frame' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BumpArenaMarkResetSound.neg_missing_reset_leaks_arena_frame

/--
info: 'ZedVerify.BumpArenaMarkResetSound.neg_reset_below_mark_corrupts_outer_frame' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BumpArenaMarkResetSound.neg_reset_below_mark_corrupts_outer_frame

end ZedVerify.BumpArenaMarkResetSound
