/-
  Beyond-Perceus — Zero-Alias Escape Analysis & Stack-Local Allocation Soundness (ZedPL/zedc)
  Module: verify/lean/BeyondPerceusEscapeLocalStackSound.lean

  Formally proves that in a zero-aliasing value graph (no cycles, immutable binding identity),
  any allocation whose uses never escape its defining frame (not returned, not stored in an
  escaping aggregate, not passed to an escaping parameter) can be safely promoted to stack-frame
  storage with:
    1. Exact semantic equivalence (identical observable return value and escaping object graph),
    2. Zero heap allocation for every stack-promoted non-escaping allocation,
    3. Zero RC operations (zero rcInc, rcDec, rcFree) for stack-promoted allocations and frame exit,
    4. Zero dangling pointers on frame exit (every address reachable from the return value or any
       escaping root through arbitrary heap dereferences resides in live heap storage),
    5. Value-graph acyclicity, immutable binding identity, and runtime heap acyclicity.

  Includes executable positive witnesses and negative-control counterexamples (CE1-CE6)
  demonstrating that every escape condition and SSA invariant is necessary.

  Pure Lean 4 `Init` (zero imports, zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`,
  zero `implemented_by`, zero `partial`, zero `native_decide`).
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/BeyondPerceusEscapeLocalStackSound.lean
-/

namespace ZedVerify.BeyondPerceusEscapeLocalStackSound

/-! ## Section 1: Identifiers, Storage Regions, Values, Objects, and Map Helpers -/

abbrev Var := Nat

inductive Region where
  | heap
  | stack
  deriving DecidableEq, Repr

structure Addr where
  region : Region
  id : Nat
  deriving DecidableEq, Repr

inductive Val where
  | imm (n : Nat)
  | ref (a : Addr)
  deriving DecidableEq, Repr

structure Obj where
  tag : Nat
  fields : List Val
  deriving DecidableEq, Repr

structure HeapCell where
  obj : Obj
  rc : Nat
  alive : Bool
  deriving DecidableEq, Repr

/-- Stack-frame slot carries zero reference-count metadata. -/
structure StackSlot where
  obj : Obj
  alive : Bool
  deriving DecidableEq, Repr

def updMap {α β : Type} [DecidableEq α] (m : α → Option β) (k : α) (v : Option β) : α → Option β :=
  fun x => if x = k then v else m x

theorem updMap_eq {α β : Type} [DecidableEq α] (m : α → Option β) (k : α) (v : Option β) :
    updMap m k v k = v := by
  simp [updMap]

theorem updMap_ne {α β : Type} [DecidableEq α] (m : α → Option β) (k x : α) (v : Option β)
    (h : x ≠ k) : updMap m k v x = m x := by
  simp [updMap, h]

/-! ## Section 2: Frame IR, Zero-Aliasing SSA Well-Formedness, and Value-Graph Acyclicity -/

inductive EscapeParam where
  | nonEscaping
  | escaping
  deriving DecidableEq, Repr

inductive Instr where
  | alloc (dst : Var) (tag : Nat) (args : List Var)
  | loadField (dst : Var) (src : Var) (idx : Nat)
  | readTag (dst : Var) (src : Var)
  | constImm (dst : Var) (n : Nat)
  | addImm (dst : Var) (a : Var) (b : Var)
  | call (dst : Var) (paramMode : EscapeParam) (arg : Var)
  | storeExternal (src : Var)
  deriving DecidableEq, Repr

structure FrameProg where
  body : List Instr
  retVar : Var
  deriving DecidableEq, Repr

def defVar : Instr → Option Var
  | .alloc dst _ _ => some dst
  | .loadField dst _ _ => some dst
  | .readTag dst _ => some dst
  | .constImm dst _ => some dst
  | .addImm dst _ _ => some dst
  | .call dst _ _ => some dst
  | .storeExternal _ => none

def readVars : Instr → List Var
  | .alloc _ _ args => args
  | .loadField _ src _ => [src]
  | .readTag _ src => [src]
  | .constImm _ _ => []
  | .addImm _ a b => [a, b]
  | .call _ _ arg => [arg]
  | .storeExternal src => [src]

/-- SSA immutable binding discipline: every use references an already-defined variable,
    and every defining instruction introduces a fresh variable never previously bound. -/
def SSAWellFormed (defined : List Var) : List Instr → Prop
  | [] => True
  | ins :: rest =>
    (∀ v, v ∈ readVars ins → v ∈ defined) ∧
    match defVar ins with
    | some d => d ∉ defined ∧ SSAWellFormed (d :: defined) rest
    | none => SSAWellFormed defined rest

/-- Decidable executable checker for `SSAWellFormed`. -/
def ssaCheck (defined : List Var) : List Instr → Bool
  | [] => true
  | ins :: rest =>
    (readVars ins).all (fun v => v ∈ defined) &&
    match defVar ins with
    | some d => !(d ∈ defined) && ssaCheck (d :: defined) rest
    | none => ssaCheck defined rest

theorem ssaCheck_sound (defined : List Var) (body : List Instr)
    (h : ssaCheck defined body = true) : SSAWellFormed defined body := by
  induction body generalizing defined with
  | nil => trivial
  | cons ins rest ih =>
    simp only [ssaCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hReads, hTail⟩
    constructor
    · exact hReads
    · cases hDef : defVar ins with
      | none =>
        simp [hDef] at hTail
        exact ih defined hTail
      | some d =>
        simp [hDef, Bool.and_eq_true] at hTail
        exact ⟨hTail.1, ih (d :: defined) hTail.2⟩

/-- Directed edge `u → v` in the value graph: binding `u` depends on binding `v`. -/
def ValueGraphEdge (body : List Instr) (u v : Var) : Prop :=
  ∃ ins, ins ∈ body ∧ defVar ins = some u ∧ v ∈ readVars ins

/-- Non-empty directed path in the value graph. -/
inductive ReachableEdge (body : List Instr) : Var → Var → Prop where
  | single {u v} : ValueGraphEdge body u v → ReachableEdge body u v
  | step {u w v} : ValueGraphEdge body u w → ReachableEdge body w v → ReachableEdge body u v

def defIndex : List Instr → Var → Nat
  | [], _ => 0
  | ins :: rest, v => if defVar ins = some v then 0 else defIndex rest v + 1

theorem ssa_def_not_in_defined {defined : List Var} {body : List Instr}
    (hWf : SSAWellFormed defined body) {ins : Instr} (hMem : ins ∈ body)
    {u : Var} (hDef : defVar ins = some u) : u ∉ defined := by
  induction body generalizing defined with
  | nil => cases hMem
  | cons i rest ih =>
    rcases hWf with ⟨_, hRest⟩
    cases hMem with
    | head =>
      rw [hDef] at hRest
      exact hRest.1
    | tail _ hInRest =>
      cases hDi : defVar i with
      | none =>
        rw [hDi] at hRest
        exact ih hRest hInRest
      | some d =>
        rw [hDi] at hRest
        have hNotIn := ih hRest.2 hInRest
        intro hu
        exact hNotIn (List.mem_cons_of_mem d hu)

theorem value_graph_edge_strict_order {defined : List Var} {body : List Instr}
    (hWf : SSAWellFormed defined body) {u v : Var} (hEdge : ValueGraphEdge body u v) :
    v ∈ defined ∨ defIndex body v < defIndex body u := by
  induction body generalizing defined with
  | nil =>
    rcases hEdge with ⟨_, hMem, _, _⟩
    cases hMem
  | cons i rest ih =>
    rcases hEdge with ⟨ins, hMem, hDef, hRead⟩
    rcases hWf with ⟨hReadsI, hRest⟩
    cases hMem with
    | head =>
      exact Or.inl (hReadsI v hRead)
    | tail _ hInRest =>
      cases hDi : defVar i with
      | none =>
        rw [hDi] at hRest
        have hSub := ih hRest ⟨ins, hInRest, hDef, hRead⟩
        cases hSub with
        | inl hv => exact Or.inl hv
        | inr hLt =>
          right
          simp [defIndex, hDi]
          exact hLt
      | some d =>
        rw [hDi] at hRest
        have huNotIn : u ∉ d :: defined := ssa_def_not_in_defined hRest.2 hInRest hDef
        have huNeD : d ≠ u := by
          intro hEq
          subst hEq
          exact huNotIn (List.mem_cons_self ..)
        have hSub := ih hRest.2 ⟨ins, hInRest, hDef, hRead⟩
        cases hSub with
        | inl hv =>
          cases hv with
          | head =>
            right
            simp [defIndex, hDi, huNeD]
          | tail _ hvDef =>
            exact Or.inl hvDef
        | inr hLt =>
          right
          by_cases hvd : d = v
          · subst hvd
            simp [defIndex, hDi, huNeD]
          · simp [defIndex, hDi, hvd, huNeD]
            exact hLt

theorem reachable_edge_strict_order {body : List Instr} (hWf : SSAWellFormed [] body)
    {u v : Var} (hPath : ReachableEdge body u v) : defIndex body v < defIndex body u := by
  induction hPath with
  | single hEdge =>
    rcases value_graph_edge_strict_order hWf hEdge with hMem | hLt
    · cases hMem
    · exact hLt
  | step hEdge _ ih =>
    rcases value_graph_edge_strict_order hWf hEdge with hMem | hLt
    · cases hMem
    · exact Nat.lt_trans ih hLt

/-- Zero-aliasing value-graph acyclicity: no non-empty directed cycle can exist in an SSA frame. -/
theorem value_graph_acyclic {body : List Instr} (hWf : SSAWellFormed [] body) :
    ∀ v, ¬ ReachableEdge body v v := by
  intro v hCyc
  exact Nat.lt_irrefl (defIndex body v) (reachable_edge_strict_order hWf hCyc)

/-! ## Section 3: Backward Escape Analysis and Exact Closure Proof -/

/-- Single backward transfer step for escape propagation. -/
def stepEscape (ins : Instr) (esc : List Var) : List Var :=
  match ins with
  | .alloc dst _ args => if dst ∈ esc then args ++ esc else esc
  | .loadField dst src _ => if dst ∈ esc then src :: esc else esc
  | .readTag _ _ => esc
  | .constImm _ _ => esc
  | .addImm _ _ _ => esc
  | .call _ .escaping arg => arg :: esc
  | .call _ .nonEscaping _ => esc
  | .storeExternal src => src :: esc

/-- Computable backward escape analysis over a frame body, seeded by `prog.retVar`. -/
def escapeSet (prog : FrameProg) : List Var :=
  prog.body.foldr stepEscape [prog.retVar]

theorem stepEscape_mono (ins : Instr) (esc : List Var) {v : Var} (h : v ∈ esc) :
    v ∈ stepEscape ins esc := by
  cases ins with
  | alloc dst tag args =>
    simp only [stepEscape]
    split
    · exact List.mem_append_right args h
    · exact h
  | loadField dst src idx =>
    simp only [stepEscape]
    split
    · exact List.mem_cons_of_mem src h
    · exact h
  | readTag dst src => exact h
  | constImm dst n => exact h
  | addImm dst a b => exact h
  | call dst mode arg =>
    cases mode with
    | nonEscaping => exact h
    | escaping => exact List.mem_cons_of_mem arg h
  | storeExternal src => exact List.mem_cons_of_mem src h

theorem foldr_stepEscape_mono (body : List Instr) (esc : List Var) {v : Var} (h : v ∈ esc) :
    v ∈ body.foldr stepEscape esc := by
  induction body with
  | nil => exact h
  | cons ins rest ih => exact stepEscape_mono ins _ ih

theorem stepEscape_mem_elim (ins : Instr) (esc : List Var) {v : Var}
    (h : v ∈ stepEscape ins esc) : v ∈ esc ∨ v ∈ readVars ins := by
  cases ins with
  | alloc dst tag args =>
    simp only [stepEscape] at h
    split at h
    · rcases List.mem_append.mp h with hArg | hEsc
      · exact Or.inr hArg
      · exact Or.inl hEsc
    · exact Or.inl h
  | loadField dst src idx =>
    simp only [stepEscape] at h
    split at h
    · cases h with
      | head => exact Or.inr (List.mem_cons_self ..)
      | tail _ hEsc => exact Or.inl hEsc
    · exact Or.inl h
  | readTag dst src => exact Or.inl h
  | constImm dst n => exact Or.inl h
  | addImm dst a b => exact Or.inl h
  | call dst mode arg =>
    cases mode with
    | nonEscaping => exact Or.inl h
    | escaping =>
      cases h with
      | head => exact Or.inr (List.mem_cons_self ..)
      | tail _ hEsc => exact Or.inl hEsc
  | storeExternal src =>
    cases h with
    | head => exact Or.inr (List.mem_cons_self ..)
    | tail _ hEsc => exact Or.inl hEsc

/-- Structural escape closure predicate: a set `esc` is closed under all escape edges of `body`
    and contains `retVar`. -/
structure EscapeClosed (prog : FrameProg) (esc : List Var) : Prop where
  ret_escapes : prog.retVar ∈ esc
  store_ext_escapes : ∀ src, .storeExternal src ∈ prog.body → src ∈ esc
  call_esc_escapes : ∀ dst arg, .call dst .escaping arg ∈ prog.body → arg ∈ esc
  alloc_fields_escape :
    ∀ dst tag args, .alloc dst tag args ∈ prog.body → dst ∈ esc → ∀ a, a ∈ args → a ∈ esc
  load_src_escapes :
    ∀ dst src idx, .loadField dst src idx ∈ prog.body → dst ∈ esc → src ∈ esc

/-- Helper: under SSA well-formedness, `foldr stepEscape init body` is closed for every
    instruction in `body` relative to any superset `escTop` that only adds variables
    outside the fresh definitions of `body`. -/
theorem foldr_stepEscape_closed_aux {defined : List Var} {body : List Instr}
    (hWf : SSAWellFormed defined body) (init : List Var) (escTop : List Var)
    (hSub : ∀ v, v ∈ body.foldr stepEscape init → v ∈ escTop)
    (hNoFresh : ∀ v, v ∈ escTop → v ∉ defined → v ∈ body.foldr stepEscape init) :
    (∀ src, .storeExternal src ∈ body → src ∈ escTop) ∧
    (∀ dst arg, .call dst .escaping arg ∈ body → arg ∈ escTop) ∧
    (∀ dst tag args, .alloc dst tag args ∈ body → dst ∈ escTop → ∀ a, a ∈ args → a ∈ escTop) ∧
    (∀ dst src idx, .loadField dst src idx ∈ body → dst ∈ escTop → src ∈ escTop) := by
  induction body generalizing defined with
  | nil =>
    exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h),
           (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | cons ins rest ih =>
    rcases hWf with ⟨hReads, hTail⟩
    have hRestSub : ∀ v, v ∈ rest.foldr stepEscape init → v ∈ escTop := fun v hv =>
      hSub v (stepEscape_mono ins _ hv)
    have hRestNoFresh :
        match defVar ins with
        | some d => ∀ v, v ∈ escTop → v ∉ d :: defined → v ∈ rest.foldr stepEscape init
        | none => ∀ v, v ∈ escTop → v ∉ defined → v ∈ rest.foldr stepEscape init := by
      cases hDef : defVar ins with
      | none =>
        intro v hvTop hvNotDef
        have hvStep := hNoFresh v hvTop hvNotDef
        rcases stepEscape_mem_elim ins _ hvStep with hInRest | hInRead
        · exact hInRest
        · exact absurd (hReads v hInRead) hvNotDef
      | some d =>
        intro v hvTop hvNotDef
        have hvNotDef' : v ∉ defined := fun h => hvNotDef (List.mem_cons_of_mem d h)
        have hvStep := hNoFresh v hvTop hvNotDef'
        rcases stepEscape_mem_elim ins _ hvStep with hInRest | hInRead
        · exact hInRest
        · exact absurd (hReads v hInRead) hvNotDef'
    have hRec :
        (∀ src, .storeExternal src ∈ rest → src ∈ escTop) ∧
        (∀ dst arg, .call dst .escaping arg ∈ rest → arg ∈ escTop) ∧
        (∀ dst tag args, .alloc dst tag args ∈ rest → dst ∈ escTop → ∀ a, a ∈ args → a ∈ escTop) ∧
        (∀ dst src idx, .loadField dst src idx ∈ rest → dst ∈ escTop → src ∈ escTop) := by
      cases hDef : defVar ins with
      | none =>
        rw [hDef] at hTail hRestNoFresh
        exact ih hTail hRestSub hRestNoFresh
      | some d =>
        rw [hDef] at hTail hRestNoFresh
        exact ih hTail.2 hRestSub hRestNoFresh
    rcases hRec with ⟨hS, hC, hA, hL⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro src hMem
      cases hMem with
      | head =>
        exact hSub src (by simp [stepEscape])
      | tail _ hIn => exact hS src hIn
    · intro dst arg hMem
      cases hMem with
      | head =>
        exact hSub arg (by simp [stepEscape])
      | tail _ hIn => exact hC dst arg hIn
    · intro dst tag args hMem hDstEsc a ha
      cases hMem with
      | head =>
        simp only [defVar] at hTail
        have hDstStep : dst ∈ stepEscape (.alloc dst tag args) (rest.foldr stepEscape init) :=
          hNoFresh dst hDstEsc hTail.1
        have hDstRest : dst ∈ rest.foldr stepEscape init := by
          rcases stepEscape_mem_elim (.alloc dst tag args) _ hDstStep with hInR | hInRd
          · exact hInR
          · exact absurd (hReads dst hInRd) hTail.1
        exact hSub a (by simp [stepEscape, hDstRest, ha])
      | tail _ hIn => exact hA dst tag args hIn hDstEsc a ha
    · intro dst src idx hMem hDstEsc
      cases hMem with
      | head =>
        simp only [defVar] at hTail
        have hDstStep : dst ∈ stepEscape (.loadField dst src idx) (rest.foldr stepEscape init) :=
          hNoFresh dst hDstEsc hTail.1
        have hDstRest : dst ∈ rest.foldr stepEscape init := by
          rcases stepEscape_mem_elim (.loadField dst src idx) _ hDstStep with hInR | hInRd
          · exact hInR
          · exact absurd (hReads dst hInRd) hTail.1
        exact hSub src (by simp [stepEscape, hDstRest])
      | tail _ hIn => exact hL dst src idx hIn hDstEsc

/-- Master escape-analysis closure theorem: for every SSA-well-formed frame, `escapeSet prog`
    is closed under return, external stores, escaping parameters, escaping aggregate fields,
    and field loads whose results escape. -/
theorem escapeSet_closed (prog : FrameProg) (hWf : SSAWellFormed [] prog.body) :
    EscapeClosed prog (escapeSet prog) := by
  have hAux := foldr_stepEscape_closed_aux hWf [prog.retVar] (escapeSet prog)
    (fun _ h => h) (fun _ h _ => h)
  rcases hAux with ⟨hS, hC, hA, hL⟩
  exact {
    ret_escapes := foldr_stepEscape_mono prog.body [prog.retVar] (List.mem_cons_self ..)
    store_ext_escapes := hS
    call_esc_escapes := hC
    alloc_fields_escape := hA
    load_src_escapes := hL
  }

/-! ## Section 4: Operational Semantics (Baseline Perceus Heap vs. Stack-Promoted) -/

inductive AllocMode where
  | baselineHeap
  | stackPromoted (esc : List Var)
  deriving DecidableEq, Repr

structure MachineState where
  heap : Nat → Option HeapCell
  stack : Nat → Option StackSlot
  env : Var → Option Val
  escapedRoots : List Val
  nextHeapId : Nat
  nextStackId : Nat
  heapAllocs : Nat
  stackAllocs : Nat
  rcIncOps : Nat
  rcDecOps : Nat
  rcFreeOps : Nat

def emptyState : MachineState :=
  { heap := fun _ => none
  , stack := fun _ => none
  , env := fun _ => none
  , escapedRoots := []
  , nextHeapId := 0
  , nextStackId := 0
  , heapAllocs := 0
  , stackAllocs := 0
  , rcIncOps := 0
  , rcDecOps := 0
  , rcFreeOps := 0 }

def readObj (st : MachineState) (a : Addr) : Option (Obj × Bool) :=
  match a.region with
  | .heap => (st.heap a.id).map (fun c => (c.obj, c.alive))
  | .stack => (st.stack a.id).map (fun s => (s.obj, s.alive))

def incHeapRef (h : Nat → Option HeapCell) (v : Val) : (Nat → Option HeapCell) × Nat :=
  match v with
  | .ref ⟨.heap, id⟩ =>
    match h id with
    | some c => (updMap h id (some { c with rc := c.rc + 1 }), 1)
    | none => (h, 0)
  | _ => (h, 0)

def incHeapRefs (h : Nat → Option HeapCell) : List Val → (Nat → Option HeapCell) × Nat
  | [] => (h, 0)
  | v :: vs =>
    let (h1, n1) := incHeapRef h v
    let (h2, n2) := incHeapRefs h1 vs
    (h2, n1 + n2)

theorem incHeapRef_preserves_shape (h : Nat → Option HeapCell) (v : Val) (k : Nat) :
    ((incHeapRef h v).1 k).map (fun c => (c.obj, c.alive)) =
    (h k).map (fun c => (c.obj, c.alive)) := by
  cases v with
  | imm _ => rfl
  | ref a =>
    cases a with
    | mk reg id =>
      cases reg with
      | stack => rfl
      | heap =>
        simp only [incHeapRef]
        cases hCell : h id with
        | none => rfl
        | some c =>
          by_cases hEq : k = id
          · subst hEq
            simp [updMap_eq, hCell]
          · simp [updMap_ne _ _ _ _ hEq]

theorem incHeapRefs_preserves_shape (h : Nat → Option HeapCell) (vs : List Val) (k : Nat) :
    ((incHeapRefs h vs).1 k).map (fun c => (c.obj, c.alive)) =
    (h k).map (fun c => (c.obj, c.alive)) := by
  induction vs generalizing h with
  | nil => rfl
  | cons v rest ih =>
    simp only [incHeapRefs]
    rw [ih (incHeapRef h v).1]
    exact incHeapRef_preserves_shape h v k

def listGetD {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => listGetD xs n d

def execInstr (mode : AllocMode) (ins : Instr) (st : MachineState) : MachineState :=
  match ins with
  | .alloc dst tag args =>
    let fieldVals := args.map (fun v => (st.env v).getD (.imm 0))
    let obj : Obj := { tag := tag, fields := fieldVals }
    match mode with
    | .stackPromoted esc =>
      if dst ∈ esc then
        let (h1, nInc) := incHeapRefs st.heap fieldVals
        let id := st.nextHeapId
        { st with
          heap := updMap h1 id (some { obj := obj, rc := 1, alive := true })
          env := updMap st.env dst (some (.ref ⟨.heap, id⟩))
          nextHeapId := id + 1
          heapAllocs := st.heapAllocs + 1
          rcIncOps := st.rcIncOps + nInc }
      else
        -- Stack-frame promotion: zero heap allocation, zero RC operations!
        let id := st.nextStackId
        { st with
          stack := updMap st.stack id (some { obj := obj, alive := true })
          env := updMap st.env dst (some (.ref ⟨.stack, id⟩))
          nextStackId := id + 1
          stackAllocs := st.stackAllocs + 1 }
    | .baselineHeap =>
      let (h1, nInc) := incHeapRefs st.heap fieldVals
      let id := st.nextHeapId
      { st with
        heap := updMap h1 id (some { obj := obj, rc := 1, alive := true })
        env := updMap st.env dst (some (.ref ⟨.heap, id⟩))
        nextHeapId := id + 1
        heapAllocs := st.heapAllocs + 1
        rcIncOps := st.rcIncOps + nInc }
  | .loadField dst src idx =>
    let resVal :=
      match st.env src with
      | some (.ref a) =>
        match readObj st a with
        | some (o, true) => listGetD o.fields idx (.imm 0)
        | _ => .imm 0
      | _ => .imm 0
    { st with env := updMap st.env dst (some resVal) }
  | .readTag dst src =>
    let tagVal :=
      match st.env src with
      | some (.ref a) =>
        match readObj st a with
        | some (o, true) => o.tag
        | _ => 0
      | _ => 0
    { st with env := updMap st.env dst (some (.imm tagVal)) }
  | .constImm dst n =>
    { st with env := updMap st.env dst (some (.imm n)) }
  | .addImm dst a b =>
    let va := match st.env a with | some (.imm n) => n | _ => 0
    let vb := match st.env b with | some (.imm n) => n | _ => 0
    { st with env := updMap st.env dst (some (.imm (va + vb))) }
  | .call dst modeParam arg =>
    let argVal := (st.env arg).getD (.imm 0)
    let retTag :=
      match argVal with
      | .imm n => n
      | .ref a =>
        match readObj st a with
        | some (o, true) => o.tag
        | _ => 0
    match modeParam with
    | .nonEscaping =>
      -- Callee inspects borrowed argument without retaining any reference (0 RC ops).
      { st with env := updMap st.env dst (some (.imm retTag)) }
    | .escaping =>
      -- Callee retains `argVal` in `escapedRoots` (and increments heap RC if heap ref).
      let (h1, nInc) := incHeapRef st.heap argVal
      { st with
        heap := h1
        env := updMap st.env dst (some (.imm retTag))
        escapedRoots := argVal :: st.escapedRoots
        rcIncOps := st.rcIncOps + nInc }
  | .storeExternal src =>
    let srcVal := (st.env src).getD (.imm 0)
    let (h1, nInc) := incHeapRef st.heap srcVal
    { st with
      heap := h1
      escapedRoots := srcVal :: st.escapedRoots
      rcIncOps := st.rcIncOps + nInc }

def execBody (mode : AllocMode) : List Instr → MachineState → MachineState
  | [], st => st
  | ins :: rest, st => execBody mode rest (execInstr mode ins st)

/-- Count of allocations in `body` whose `dst` is NOT in `esc` (promoted to stack). -/
def countNonEscAllocs (esc : List Var) : List Instr → Nat
  | [] => 0
  | .alloc dst _ _ :: rest => (if dst ∈ esc then 0 else 1) + countNonEscAllocs esc rest
  | _ :: rest => countNonEscAllocs esc rest

/-- Count of allocations in `body` whose `dst` IS in `esc` (remain on heap). -/
def countEscAllocs (esc : List Var) : List Instr → Nat
  | [] => 0
  | .alloc dst _ _ :: rest => (if dst ∈ esc then 1 else 0) + countEscAllocs esc rest
  | _ :: rest => countEscAllocs esc rest

/-- Frame exit:
    - In `stackPromoted`: pops the stack frame in O(1) by marking all stack slots `alive := false`
      with ZERO heap RC decrements and ZERO heap frees.
    - In `baselineHeap`: Perceus drops every non-escaping local allocation (`rcDecOps`, `rcFreeOps`). -/
def exitFrame (mode : AllocMode) (esc : List Var) (body : List Instr) (st : MachineState) :
    MachineState :=
  match mode with
  | .stackPromoted _ =>
    { st with stack := fun id => (st.stack id).map (fun s => { s with alive := false }) }
  | .baselineHeap =>
    let nLocal := countNonEscAllocs esc body
    { st with
      rcDecOps := st.rcDecOps + nLocal
      rcFreeOps := st.rcFreeOps + nLocal }

/-- Immutable binding identity: an SSA-well-formed suffix never overwrites any already-defined
    variable in `st.env`. -/
theorem immutable_binding_identity (mode : AllocMode) {defined : List Var} {body : List Instr}
    (hWf : SSAWellFormed defined body) (st : MachineState) {v : Var} (hv : v ∈ defined) :
    (execBody mode body st).env v = st.env v := by
  induction body generalizing defined st with
  | nil => rfl
  | cons ins rest ih =>
    rcases hWf with ⟨_, hTail⟩
    cases ins with
    | alloc dst tag args =>
      simp only [defVar] at hTail
      have hvNe : v ≠ dst := fun h => hTail.1 (h ▸ hv)
      have hStep : (execInstr mode (.alloc dst tag args) st).env v = st.env v := by
        cases mode with
        | baselineHeap => simp [execInstr, updMap_ne _ _ _ _ hvNe]
        | stackPromoted esc =>
          simp only [execInstr]
          split <;> simp [updMap_ne _ _ _ _ hvNe]
      rw [execBody, ih hTail.2 _ (List.mem_cons_of_mem dst hv), hStep]
    | loadField dst src idx =>
      simp only [defVar] at hTail
      have hvNe : v ≠ dst := fun h => hTail.1 (h ▸ hv)
      rw [execBody, ih hTail.2 _ (List.mem_cons_of_mem dst hv)]
      simp [execInstr, updMap_ne _ _ _ _ hvNe]
    | readTag dst src =>
      simp only [defVar] at hTail
      have hvNe : v ≠ dst := fun h => hTail.1 (h ▸ hv)
      rw [execBody, ih hTail.2 _ (List.mem_cons_of_mem dst hv)]
      simp [execInstr, updMap_ne _ _ _ _ hvNe]
    | constImm dst n =>
      simp only [defVar] at hTail
      have hvNe : v ≠ dst := fun h => hTail.1 (h ▸ hv)
      rw [execBody, ih hTail.2 _ (List.mem_cons_of_mem dst hv)]
      simp [execInstr, updMap_ne _ _ _ _ hvNe]
    | addImm dst a b =>
      simp only [defVar] at hTail
      have hvNe : v ≠ dst := fun h => hTail.1 (h ▸ hv)
      rw [execBody, ih hTail.2 _ (List.mem_cons_of_mem dst hv)]
      simp [execInstr, updMap_ne _ _ _ _ hvNe]
    | call dst modeParam arg =>
      simp only [defVar] at hTail
      have hvNe : v ≠ dst := fun h => hTail.1 (h ▸ hv)
      have hStep : (execInstr mode (.call dst modeParam arg) st).env v = st.env v := by
        cases modeParam <;> simp [execInstr, updMap_ne _ _ _ _ hvNe]
      rw [execBody, ih hTail.2 _ (List.mem_cons_of_mem dst hv), hStep]
    | storeExternal src =>
      simp only [defVar] at hTail
      rw [execBody, ih hTail _ hv]
      rfl

/-! ## Section 5: Allocation & RC Accounting Theorems -/

theorem execBody_alloc_counts (esc : List Var) (body : List Instr) (stH stS : MachineState) :
    (execBody .baselineHeap body stH).heapAllocs =
      stH.heapAllocs + countEscAllocs esc body + countNonEscAllocs esc body ∧
    (execBody (.stackPromoted esc) body stS).heapAllocs =
      stS.heapAllocs + countEscAllocs esc body ∧
    (execBody (.stackPromoted esc) body stS).stackAllocs =
      stS.stackAllocs + countNonEscAllocs esc body := by
  induction body generalizing stH stS with
  | nil =>
    simp [execBody, countEscAllocs, countNonEscAllocs]
  | cons ins rest ih =>
    cases ins with
    | alloc dst tag args =>
      simp only [execBody, countEscAllocs, countNonEscAllocs]
      by_cases hEsc : dst ∈ esc
      · have hRec := ih (execInstr .baselineHeap (.alloc dst tag args) stH)
          (execInstr (.stackPromoted esc) (.alloc dst tag args) stS)
        simp only [execInstr, hEsc, ↓reduceIte] at hRec ⊢
        omega
      · have hRec := ih (execInstr .baselineHeap (.alloc dst tag args) stH)
          (execInstr (.stackPromoted esc) (.alloc dst tag args) stS)
        simp only [execInstr, hEsc, ↓reduceIte] at hRec ⊢
        omega
    | loadField dst src idx =>
      have hRec := ih (execInstr .baselineHeap (.loadField dst src idx) stH)
        (execInstr (.stackPromoted esc) (.loadField dst src idx) stS)
      simp only [execBody, execInstr, countEscAllocs, countNonEscAllocs] at hRec ⊢
      exact hRec
    | readTag dst src =>
      have hRec := ih (execInstr .baselineHeap (.readTag dst src) stH)
        (execInstr (.stackPromoted esc) (.readTag dst src) stS)
      simp only [execBody, execInstr, countEscAllocs, countNonEscAllocs] at hRec ⊢
      exact hRec
    | constImm dst n =>
      have hRec := ih (execInstr .baselineHeap (.constImm dst n) stH)
        (execInstr (.stackPromoted esc) (.constImm dst n) stS)
      simp only [execBody, execInstr, countEscAllocs, countNonEscAllocs] at hRec ⊢
      exact hRec
    | addImm dst a b =>
      have hRec := ih (execInstr .baselineHeap (.addImm dst a b) stH)
        (execInstr (.stackPromoted esc) (.addImm dst a b) stS)
      simp only [execBody, execInstr, countEscAllocs, countNonEscAllocs] at hRec ⊢
      exact hRec
    | call dst modeParam arg =>
      have hRec := ih (execInstr .baselineHeap (.call dst modeParam arg) stH)
        (execInstr (.stackPromoted esc) (.call dst modeParam arg) stS)
      cases modeParam <;>
        (simp only [execBody, execInstr, countEscAllocs, countNonEscAllocs] at hRec ⊢; exact hRec)
    | storeExternal src =>
      have hRec := ih (execInstr .baselineHeap (.storeExternal src) stH)
        (execInstr (.stackPromoted esc) (.storeExternal src) stS)
      simp only [execBody, execInstr, countEscAllocs, countNonEscAllocs] at hRec ⊢
      exact hRec

/-- A frame is purely frame-local if no allocation escapes, no escaping call is made,
    and no external store occurs. -/
def PurelyLocalFrame (esc : List Var) (body : List Instr) : Prop :=
  (∀ dst tag args, .alloc dst tag args ∈ body → dst ∉ esc) ∧
  (∀ dst arg, .call dst .escaping arg ∉ body) ∧
  (∀ src, .storeExternal src ∉ body)

/-- When a frame is purely frame-local, stack-promoted execution performs ZERO heap allocations
    and ZERO RC operations (zero rcInc, zero rcDec, zero rcFree) through frame exit. -/
theorem purely_local_zero_heap_and_zero_rc (esc : List Var) (body : List Instr)
    (hLocal : PurelyLocalFrame esc body) (st : MachineState) :
    let stEnd := exitFrame (.stackPromoted esc) esc body (execBody (.stackPromoted esc) body st)
    stEnd.heapAllocs = st.heapAllocs ∧
    stEnd.rcIncOps = st.rcIncOps ∧
    stEnd.rcDecOps = st.rcDecOps ∧
    stEnd.rcFreeOps = st.rcFreeOps := by
  induction body generalizing st with
  | nil =>
    simp [execBody, exitFrame]
  | cons ins rest ih =>
    have hLocalRest : PurelyLocalFrame esc rest :=
      ⟨fun d t a hm => hLocal.1 d t a (List.mem_cons_of_mem ins hm),
       fun d a hm => hLocal.2.1 d a (List.mem_cons_of_mem ins hm),
       fun s hm => hLocal.2.2 s (List.mem_cons_of_mem ins hm)⟩
    cases ins with
    | alloc dst tag args =>
      have hNotEsc : dst ∉ esc := hLocal.1 dst tag args (List.mem_cons_self ..)
      have hRec := ih hLocalRest (execInstr (.stackPromoted esc) (.alloc dst tag args) st)
      simpa [execBody, exitFrame, execInstr, hNotEsc] using hRec
    | loadField dst src idx =>
      simpa [execBody, exitFrame, execInstr] using
        ih hLocalRest (execInstr (.stackPromoted esc) (.loadField dst src idx) st)
    | readTag dst src =>
      simpa [execBody, exitFrame, execInstr] using
        ih hLocalRest (execInstr (.stackPromoted esc) (.readTag dst src) st)
    | constImm dst n =>
      simpa [execBody, exitFrame, execInstr] using
        ih hLocalRest (execInstr (.stackPromoted esc) (.constImm dst n) st)
    | addImm dst a b =>
      simpa [execBody, exitFrame, execInstr] using
        ih hLocalRest (execInstr (.stackPromoted esc) (.addImm dst a b) st)
    | call dst modeParam arg =>
      cases modeParam with
      | nonEscaping =>
        simpa [execBody, exitFrame, execInstr] using
          ih hLocalRest (execInstr (.stackPromoted esc) (.call dst .nonEscaping arg) st)
      | escaping =>
        exact absurd (List.mem_cons_self ..) (hLocal.2.1 dst arg)
    | storeExternal src =>
      exact absurd (List.mem_cons_self ..) (hLocal.2.2 src)

/-! ## Section 6: Refinement Simulation Relation, Runtime Acyclicity, and Dangling Freedom -/

/-- Pointwise list relation (self-contained replacement for `ListRel` in pure `Init`). -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a b xs ys} : R a b → ListRel R xs ys → ListRel R (a :: xs) (b :: ys)

/-- Value correspondence under address translation `ρ : Nat → Option Addr`. -/
inductive ValRel (ρ : Nat → Option Addr) : Val → Val → Prop where
  | imm (n : Nat) : ValRel ρ (.imm n) (.imm n)
  | ref {hId : Nat} {aS : Addr} : ρ hId = some aS → ValRel ρ (.ref ⟨.heap, hId⟩) (.ref aS)

/-- Object correspondence: identical tag and field-by-field `ValRel`. -/
structure ObjRel (ρ : Nat → Option Addr) (oH oS : Obj) : Prop where
  tag_eq : oH.tag = oS.tag
  fields_rel : ListRel (ValRel ρ) oH.fields oS.fields

/-- A value is heap-only (never points to a stack slot) and if a heap ref, strictly `< bound`. -/
def ValHeapBound (bound : Nat) : Val → Prop
  | .imm _ => True
  | .ref ⟨.heap, id⟩ => id < bound
  | .ref ⟨.stack, _⟩ => False

/-- A value is valid in `st` (heap refs `< nextHeapId`, stack refs `< nextStackId`). -/
def ValInBounds (st : MachineState) : Val → Prop
  | .imm _ => True
  | .ref ⟨.heap, id⟩ => id < st.nextHeapId
  | .ref ⟨.stack, id⟩ => id < st.nextStackId

/-- Runtime heap acyclicity + heap-never-points-to-stack invariant on `stS`:
    every heap cell at `id < stS.nextHeapId` is alive, and every reference stored in its fields
    is a heap reference with strictly smaller ID `< id` (so no cycles and no heap->stack edges!). -/
def HeapAcyclicAndStackFree (st : MachineState) : Prop :=
  (∀ id, id < st.nextHeapId →
    ∃ c, st.heap id = some c ∧ c.alive = true ∧
      ∀ v, v ∈ c.obj.fields → ValHeapBound id v) ∧
  (∀ id, st.nextHeapId ≤ id → st.heap id = none)

/-- All allocated stack slots `< nextStackId` are alive during frame execution. -/
def StackAllLive (st : MachineState) : Prop :=
  (∀ id, id < st.nextStackId → ∃ s, st.stack id = some s ∧ s.alive = true) ∧
  (∀ id, st.nextStackId ≤ id → st.stack id = none)

/-- Full refinement invariant between baseline heap-only state `stH` and stack-promoted state `stS`. -/
structure StateRel (esc : List Var) (defined : List Var) (ρ : Nat → Option Addr)
    (stH stS : MachineState) : Prop where
  -- Baseline heap has all IDs < nextHeapId alive and none above
  heapH_dom : ∀ id, id < stH.nextHeapId → ∃ c, stH.heap id = some c ∧ c.alive = true
  heapH_none : ∀ id, stH.nextHeapId ≤ id → stH.heap id = none
  stackH_empty : ∀ id, stH.stack id = none
  -- Promoted state has acyclic, stack-free, all-live heap and all-live stack
  heapS_wf : HeapAcyclicAndStackFree stS
  stackS_wf : StackAllLive stS
  -- Address translation `ρ` maps every live baseline heap ID to a live promoted address
  map_dom : ∀ hId, hId < stH.nextHeapId →
    ∃ aS oH oS, ρ hId = some aS ∧
      readObj stH ⟨.heap, hId⟩ = some (oH, true) ∧
      readObj stS aS = some (oS, true) ∧
      ObjRel ρ oH oS ∧
      ValInBounds stS (.ref aS)
  map_none : ∀ hId, stH.nextHeapId ≤ hId → ρ hId = none
  -- Environment correspondence + escape-set heap-only invariant
  env_rel : ∀ v, v ∈ defined →
    ∃ vH vS, stH.env v = some vH ∧ stS.env v = some vS ∧
      ValRel ρ vH vS ∧ ValInBounds stS vS ∧
      (v ∈ esc → ValHeapBound stS.nextHeapId vS)
  -- Escaped roots correspondence + heap-only invariant
  roots_rel : ListRel (ValRel ρ) stH.escapedRoots stS.escapedRoots
  roots_heap : ∀ v, v ∈ stS.escapedRoots → ValHeapBound stS.nextHeapId v

theorem valHeapBound_mono {b1 b2 : Nat} (hLe : b1 ≤ b2) {v : Val} (h : ValHeapBound b1 v) :
    ValHeapBound b2 v := by
  cases v with
  | imm _ => trivial
  | ref a =>
    cases a with
    | mk reg id =>
      cases reg with
      | heap => exact Nat.lt_of_lt_of_le h hLe
      | stack => exact h

theorem valHeapBound_to_inBounds {st : MachineState} {v : Val}
    (h : ValHeapBound st.nextHeapId v) : ValInBounds st v := by
  cases v with
  | imm _ => trivial
  | ref a =>
    cases a with
    | mk reg id =>
      cases reg with
      | heap => exact h
      | stack => exact False.elim h

theorem valRel_mono {ρ1 ρ2 : Nat → Option Addr}
    (hExt : ∀ id a, ρ1 id = some a → ρ2 id = some a) {vH vS : Val}
    (hRel : ValRel ρ1 vH vS) : ValRel ρ2 vH vS := by
  cases hRel with
  | imm n => exact .imm n
  | ref hMap => exact .ref (hExt _ _ hMap)

theorem list_valRel_mono {ρ1 ρ2 : Nat → Option Addr}
    (hExt : ∀ id a, ρ1 id = some a → ρ2 id = some a) {xs ys : List Val}
    (hRel : ListRel (ValRel ρ1) xs ys) : ListRel (ValRel ρ2) xs ys := by
  induction hRel with
  | nil => exact .nil
  | cons hHead _ ih => exact .cons (valRel_mono hExt hHead) ih

theorem objRel_mono {ρ1 ρ2 : Nat → Option Addr}
    (hExt : ∀ id a, ρ1 id = some a → ρ2 id = some a) {oH oS : Obj}
    (hRel : ObjRel ρ1 oH oS) : ObjRel ρ2 oH oS :=
  ⟨hRel.tag_eq, list_valRel_mono hExt hRel.fields_rel⟩

theorem listGetD_valRel {ρ : Nat → Option Addr} {xs ys : List Val}
    (hRel : ListRel (ValRel ρ) xs ys) (idx : Nat) :
    ValRel ρ (listGetD xs idx (.imm 0)) (listGetD ys idx (.imm 0)) := by
  induction hRel generalizing idx with
  | nil => exact .imm 0
  | cons hHead _ ih =>
    cases idx with
    | zero => exact hHead
    | succ n => exact ih n

theorem listGetD_mem_or_default {α : Type} (xs : List α) (idx : Nat) (d : α) :
    listGetD xs idx d = d ∨ listGetD xs idx d ∈ xs := by
  induction xs generalizing idx with
  | nil => exact Or.inl rfl
  | cons x rest ih =>
    cases idx with
    | zero => exact Or.inr (List.mem_cons_self ..)
    | succ n =>
      rcases ih n with hDef | hMem
      · exact Or.inl hDef
      · exact Or.inr (List.mem_cons_of_mem x hMem)

theorem readObj_incHeapRefs (st : MachineState) (vs : List Val) (a : Addr) :
    readObj { st with heap := (incHeapRefs st.heap vs).1 } a = readObj st a := by
  cases a with
  | mk reg id =>
    cases reg with
    | stack => rfl
    | heap =>
      simp only [readObj]
      exact incHeapRefs_preserves_shape st.heap vs id

theorem readObj_incHeapRef (st : MachineState) (v : Val) (a : Addr) :
    readObj { st with heap := (incHeapRef st.heap v).1 } a = readObj st a := by
  cases a with
  | mk reg id =>
    cases reg with
    | stack => rfl
    | heap =>
      simp only [readObj]
      exact incHeapRef_preserves_shape st.heap v id

theorem heapAcyclic_incHeapRefs {st : MachineState} (hWf : HeapAcyclicAndStackFree st)
    (vs : List Val) :
    HeapAcyclicAndStackFree { st with heap := (incHeapRefs st.heap vs).1 } := by
  constructor
  · intro id hLt
    rcases hWf.1 id hLt with ⟨c, hCell, hAlive, hFields⟩
    have hShape := incHeapRefs_preserves_shape st.heap vs id
    rw [hCell] at hShape
    cases hNew : (incHeapRefs st.heap vs).1 id with
    | none => simp [hNew] at hShape
    | some c' =>
      simp [hNew] at hShape
      exact ⟨c', hNew, hShape.2 ▸ hAlive, fun v hv => hFields v (hShape.1 ▸ hv)⟩
  · intro id hGe
    have hShape := incHeapRefs_preserves_shape st.heap vs id
    rw [hWf.2 id hGe] at hShape
    cases hNew : (incHeapRefs st.heap vs).1 id with
    | none => exact hNew
    | some c' => simp [hNew] at hShape

theorem heapAcyclic_incHeapRef {st : MachineState} (hWf : HeapAcyclicAndStackFree st) (v : Val) :
    HeapAcyclicAndStackFree { st with heap := (incHeapRef st.heap v).1 } := by
  constructor
  · intro id hLt
    rcases hWf.1 id hLt with ⟨c, hCell, hAlive, hFields⟩
    have hShape := incHeapRef_preserves_shape st.heap v id
    rw [hCell] at hShape
    cases hNew : (incHeapRef st.heap v).1 id with
    | none => simp [hNew] at hShape
    | some c' =>
      simp [hNew] at hShape
      exact ⟨c', hNew, hShape.2 ▸ hAlive, fun v hv => hFields v (hShape.1 ▸ hv)⟩
  · intro id hGe
    have hShape := incHeapRef_preserves_shape st.heap v id
    rw [hWf.2 id hGe] at hShape
    cases hNew : (incHeapRef st.heap v).1 id with
    | none => exact hNew
    | some c' => simp [hNew] at hShape

theorem valRel_env_map {esc defined : List Var} {ρ : Nat → Option Addr}
    {stH stS : MachineState} (hRel : StateRel esc defined ρ stH stS)
    {args : List Var} (hArgs : ∀ a, a ∈ args → a ∈ defined) :
    ListRel (ValRel ρ)
      (args.map (fun v => (stH.env v).getD (.imm 0)))
      (args.map (fun v => (stS.env v).getD (.imm 0))) := by
  induction args with
  | nil => exact .nil
  | cons a rest ih =>
    rcases hRel.env_rel a (hArgs a (List.mem_cons_self ..)) with ⟨vH, vS, hEH, hES, hVR, _, _⟩
    exact .cons (by simp [hEH, hES]; exact hVR)
      (ih (fun x hx => hArgs x (List.mem_cons_of_mem a hx)))

theorem args_heapBound {esc defined : List Var} {ρ : Nat → Option Addr}
    {stH stS : MachineState} (hRel : StateRel esc defined ρ stH stS)
    {args : List Var} (hArgs : ∀ a, a ∈ args → a ∈ defined)
    (hArgsEsc : ∀ a, a ∈ args → a ∈ esc) :
    ∀ v, v ∈ args.map (fun x => (stS.env x).getD (.imm 0)) →
      ValHeapBound stS.nextHeapId v := by
  intro v hv
  rcases List.mem_map.mp hv with ⟨a, haMem, rfl⟩
  rcases hRel.env_rel a (hArgs a haMem) with ⟨_, vS, _, hES, _, _, hBound⟩
  simpa [hES] using hBound (hArgsEsc a haMem)

theorem stateRel_empty : StateRel esc [] (fun _ => none) emptyState emptyState := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro id hLt; simp [emptyState] at hLt
  · intro _ _; rfl
  · intro _; rfl
  · exact ⟨fun _ h => by simp [emptyState] at h, fun _ _ => rfl⟩
  · exact ⟨fun _ h => by simp [emptyState] at h, fun _ _ => rfl⟩
  · intro id hLt; simp [emptyState] at hLt
  · intro _ _; rfl
  · intro _ h; cases h
  · exact .nil
  · intro _ h; cases h

/-- Helper: if `ValRel ρ vH vS` holds and `stH`/`stS` satisfy `StateRel`, then reading `vS`
    yields a value that is in bounds and (if `vS` is a heap ref) heap-bounded. -/
theorem load_field_inBounds {esc defined : List Var} {ρ : Nat → Option Addr}
    {stH stS : MachineState} (hRel : StateRel esc defined ρ stH stS)
    {aS : Addr} {oS : Obj} (hRead : readObj stS aS = some (oS, true))
    (hHeapOnly : aS.region = .heap) (hBound : ValInBounds stS (.ref aS))
    {v : Val} (hv : v ∈ oS.fields) : ValHeapBound stS.nextHeapId v := by
  cases aS with
  | mk reg id =>
    simp only at hHeapOnly
    subst hHeapOnly
    simp only [ValInBounds] at hBound
    rcases hRel.heapS_wf.1 id hBound with ⟨c, hCell, _, hFields⟩
    simp [readObj, hCell] at hRead
    rw [← hRead.1] at hv
    exact valHeapBound_mono (Nat.le_of_lt hBound) (hFields v hv)

/-- Single-instruction simulation step: preserves `StateRel` under `EscapeClosed`. -/
theorem execInstr_sim {prog : FrameProg} {esc defined : List Var}
    (hClosed : EscapeClosed prog esc)
    {ins : Instr} (hInBody : ins ∈ prog.body)
    (hReads : ∀ v, v ∈ readVars ins → v ∈ defined)
    (hFresh : match defVar ins with | some d => d ∉ defined | none => True)
    {ρ : Nat → Option Addr} {stH stS : MachineState}
    (hRel : StateRel esc defined ρ stH stS) :
    ∃ ρ', (∀ id a, ρ id = some a → ρ' id = some a) ∧
      StateRel esc (match defVar ins with | some d => d :: defined | none => defined) ρ'
        (execInstr .baselineHeap ins stH) (execInstr (.stackPromoted esc) ins stS) := by
  cases ins with
  | alloc dst tag args =>
    simp only [defVar] at hFresh ⊢
    simp only [readVars] at hReads
    let fieldValsH := args.map (fun v => (stH.env v).getD (.imm 0))
    let fieldValsS := args.map (fun v => (stS.env v).getD (.imm 0))
    let objH : Obj := { tag := tag, fields := fieldValsH }
    let objS : Obj := { tag := tag, fields := fieldValsS }
    have hFieldsRel : ListRel (ValRel ρ) fieldValsH fieldValsS :=
      valRel_env_map hRel hReads
    have hHeapHDom1 : ∀ id, id < stH.nextHeapId →
        ∃ c, (incHeapRefs stH.heap fieldValsH).1 id = some c ∧ c.alive = true := by
      intro id hLt
      rcases hRel.heapH_dom id hLt with ⟨c, hCell, hAlive⟩
      have hSh := incHeapRefs_preserves_shape stH.heap fieldValsH id
      rw [hCell] at hSh
      cases hNew : (incHeapRefs stH.heap fieldValsH).1 id with
      | none => simp [hNew] at hSh
      | some c' =>
        simp [hNew] at hSh
        exact ⟨c', rfl, hSh.2 ▸ hAlive⟩
    have hHeapHNone1 : ∀ id, stH.nextHeapId ≤ id →
        (incHeapRefs stH.heap fieldValsH).1 id = none := by
      intro id hGe
      have hSh := incHeapRefs_preserves_shape stH.heap fieldValsH id
      rw [hRel.heapH_none id hGe] at hSh
      cases hNew : (incHeapRefs stH.heap fieldValsH).1 id with
      | none => rfl
      | some c' => simp [hNew] at hSh
    by_cases hDstEsc : dst ∈ esc
    · -- Case 1: `dst ∈ esc` -> both baseline and promoted allocate on heap
      let aNew : Addr := ⟨.heap, stS.nextHeapId⟩
      let ρ' := updMap ρ stH.nextHeapId (some aNew)
      have hExt : ∀ id a, ρ id = some a → ρ' id = some a := by
        intro id a hMap
        have hNe : id ≠ stH.nextHeapId := by
          intro hEq
          subst hEq
          rw [hRel.map_none _ (Nat.le_refl _)] at hMap
          cases hMap
        exact (updMap_ne ρ stH.nextHeapId id (some aNew) hNe).trans hMap
      have hArgsEsc : ∀ a, a ∈ args → a ∈ esc :=
        hClosed.alloc_fields_escape dst tag args hInBody hDstEsc
      have hFieldsBound : ∀ v, v ∈ fieldValsS → ValHeapBound stS.nextHeapId v :=
        args_heapBound hRel hReads hArgsEsc
      have hS1Wf := heapAcyclic_incHeapRefs hRel.heapS_wf fieldValsS
      refine ⟨ρ', hExt, ?_⟩
      simp only [execInstr, hDstEsc, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro id hLt
        dsimp only at hLt ⊢
        by_cases hEq : id = stH.nextHeapId
        · subst hEq; exact ⟨{ obj := objH, rc := 1, alive := true }, updMap_eq .., rfl⟩
        · have hLt' : id < stH.nextHeapId := by omega
          rcases hHeapHDom1 id hLt' with ⟨c, hC, hA⟩
          exact ⟨c, by simp [updMap_ne _ _ _ _ hEq]; exact hC, hA⟩
      · intro id hGe
        dsimp only at hGe ⊢
        have hNe : id ≠ stH.nextHeapId := by omega
        rw [updMap_ne _ _ _ _ hNe]
        exact hHeapHNone1 id (by omega)
      · exact hRel.stackH_empty
      · constructor
        · intro id hLt
          dsimp only at hLt ⊢
          by_cases hEq : id = stS.nextHeapId
          · subst hEq
            exact ⟨{ obj := objS, rc := 1, alive := true }, updMap_eq .., rfl, hFieldsBound⟩
          · have hLt' : id < stS.nextHeapId := by omega
            rcases hS1Wf.1 id hLt' with ⟨c, hC, hA, hF⟩
            exact ⟨c, by simp [updMap_ne _ _ _ _ hEq]; exact hC, hA, hF⟩
        · intro id hGe
          dsimp only at hGe ⊢
          have hNe : id ≠ stS.nextHeapId := by omega
          rw [updMap_ne _ _ _ _ hNe]
          exact hS1Wf.2 id (by dsimp only; omega)
      · exact hRel.stackS_wf
      · intro hId hLt
        dsimp only at hLt ⊢
        by_cases hEq : hId = stH.nextHeapId
        · subst hEq
          refine ⟨aNew, objH, objS, updMap_eq .., ?_, ?_, ?_, ?_⟩
          · simp [readObj, updMap_eq, objH, fieldValsH]
          · simp [readObj, aNew, updMap_eq, objS, fieldValsS]
          · exact ⟨rfl, list_valRel_mono hExt hFieldsRel⟩
          · simp [ValInBounds, aNew]
        · have hLt' : hId < stH.nextHeapId := by omega
          rcases hRel.map_dom hId hLt' with ⟨aS, oH, oS, hMap, hRH, hRS, hOR, hB⟩
          refine ⟨aS, oH, oS, hExt _ _ hMap, ?_, ?_, objRel_mono hExt hOR, ?_⟩
          · simp only [readObj] at hRH ⊢
            rw [updMap_ne _ _ _ _ hEq]
            rw [incHeapRefs_preserves_shape]
            exact hRH
          · cases aS with
            | mk reg sId =>
              cases reg with
              | stack => exact hRS
              | heap =>
                simp only [ValInBounds] at hB
                have hsNe : sId ≠ stS.nextHeapId := by omega
                simp only [readObj] at hRS ⊢
                rw [updMap_ne _ _ _ _ hsNe]
                rw [incHeapRefs_preserves_shape]
                exact hRS
          · cases aS with
            | mk reg sId =>
              cases reg with
              | stack => exact hB
              | heap => simp only [ValInBounds] at hB ⊢; omega
      · intro hId hGe
        dsimp only at hGe ⊢
        have hNe : hId ≠ stH.nextHeapId := by omega
        dsimp only [ρ']
        rw [updMap_ne _ _ _ _ hNe]
        exact hRel.map_none hId (by omega)
      · intro v hv
        cases hv with
        | head =>
          refine ⟨.ref ⟨.heap, stH.nextHeapId⟩, .ref aNew, updMap_eq .., updMap_eq ..,
                  .ref (updMap_eq ..), ?_, ?_⟩
          · simp [ValInBounds, aNew]
          · intro _; simp [ValHeapBound, aNew]
        | tail _ hvDef =>
          have hvNe : v ≠ dst := fun h => hFresh (h ▸ hvDef)
          rcases hRel.env_rel v hvDef with ⟨vH, vS, hEH, hES, hVR, hB, hHB⟩
          refine ⟨vH, vS, by simp [updMap_ne _ _ _ _ hvNe, hEH],
                  by simp [updMap_ne _ _ _ _ hvNe, hES],
                  valRel_mono hExt hVR, ?_, ?_⟩
          · cases vS with
            | imm _ => trivial
            | ref a =>
              cases a with
              | mk reg id =>
                cases reg with
                | stack => exact hB
                | heap => simp only [ValInBounds] at hB ⊢; omega
          · intro hVEsc
            exact valHeapBound_mono (Nat.le_succ _) (hHB hVEsc)
      · exact list_valRel_mono hExt hRel.roots_rel
      · intro v hv
        exact valHeapBound_mono (Nat.le_succ _) (hRel.roots_heap v hv)
    · -- Case 2: `dst ∉ esc` -> baseline allocates on heap, promoted allocates in stack frame!
      let aNew : Addr := ⟨.stack, stS.nextStackId⟩
      let ρ' := updMap ρ stH.nextHeapId (some aNew)
      have hExt : ∀ id a, ρ id = some a → ρ' id = some a := by
        intro id a hMap
        have hNe : id ≠ stH.nextHeapId := by
          intro hEq
          subst hEq
          rw [hRel.map_none _ (Nat.le_refl _)] at hMap
          cases hMap
        exact (updMap_ne ρ stH.nextHeapId id (some aNew) hNe).trans hMap
      refine ⟨ρ', hExt, ?_⟩
      simp only [execInstr, hDstEsc, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro id hLt
        dsimp only at hLt ⊢
        by_cases hEq : id = stH.nextHeapId
        · subst hEq; exact ⟨{ obj := objH, rc := 1, alive := true }, updMap_eq .., rfl⟩
        · have hLt' : id < stH.nextHeapId := by omega
          rcases hHeapHDom1 id hLt' with ⟨c, hC, hA⟩
          exact ⟨c, by simp [updMap_ne _ _ _ _ hEq]; exact hC, hA⟩
      · intro id hGe
        dsimp only at hGe ⊢
        have hNe : id ≠ stH.nextHeapId := by omega
        rw [updMap_ne _ _ _ _ hNe]
        exact hHeapHNone1 id (by omega)
      · exact hRel.stackH_empty
      · exact hRel.heapS_wf
      · constructor
        · intro id hLt
          dsimp only at hLt ⊢
          by_cases hEq : id = stS.nextStackId
          · subst hEq; exact ⟨{ obj := objS, alive := true }, updMap_eq .., rfl⟩
          · have hLt' : id < stS.nextStackId := by omega
            rcases hRel.stackS_wf.1 id hLt' with ⟨s, hS, hA⟩
            exact ⟨s, by simp [updMap_ne _ _ _ _ hEq]; exact hS, hA⟩
        · intro id hGe
          dsimp only at hGe ⊢
          have hNe : id ≠ stS.nextStackId := by omega
          rw [updMap_ne _ _ _ _ hNe]
          exact hRel.stackS_wf.2 id (by omega)
      · intro hId hLt
        dsimp only at hLt ⊢
        by_cases hEq : hId = stH.nextHeapId
        · subst hEq
          refine ⟨aNew, objH, objS, updMap_eq .., ?_, ?_, ?_, ?_⟩
          · simp [readObj, updMap_eq, objH, fieldValsH]
          · simp [readObj, aNew, updMap_eq, objS, fieldValsS]
          · exact ⟨rfl, list_valRel_mono hExt hFieldsRel⟩
          · simp [ValInBounds, aNew]
        · have hLt' : hId < stH.nextHeapId := by omega
          rcases hRel.map_dom hId hLt' with ⟨aS, oH, oS, hMap, hRH, hRS, hOR, hB⟩
          refine ⟨aS, oH, oS, hExt _ _ hMap, ?_, ?_, objRel_mono hExt hOR, ?_⟩
          · simp only [readObj] at hRH ⊢
            rw [updMap_ne _ _ _ _ hEq]
            rw [incHeapRefs_preserves_shape]
            exact hRH
          · cases aS with
            | mk reg sId =>
              cases reg with
              | heap => exact hRS
              | stack =>
                simp only [ValInBounds] at hB
                have hsNe : sId ≠ stS.nextStackId := by omega
                simp only [readObj] at hRS ⊢
                rw [updMap_ne _ _ _ _ hsNe]
                exact hRS
          · cases aS with
            | mk reg sId =>
              cases reg with
              | heap => exact hB
              | stack => simp only [ValInBounds] at hB ⊢; omega
      · intro hId hGe
        dsimp only at hGe ⊢
        have hNe : hId ≠ stH.nextHeapId := by omega
        dsimp only [ρ']
        rw [updMap_ne _ _ _ _ hNe]
        exact hRel.map_none hId (by omega)
      · intro v hv
        cases hv with
        | head =>
          refine ⟨.ref ⟨.heap, stH.nextHeapId⟩, .ref aNew, updMap_eq .., updMap_eq ..,
                  .ref (updMap_eq ..), ?_, ?_⟩
          · simp [ValInBounds, aNew]
          · intro hIn; exact absurd hIn hDstEsc
        | tail _ hvDef =>
          have hvNe : v ≠ dst := fun h => hFresh (h ▸ hvDef)
          rcases hRel.env_rel v hvDef with ⟨vH, vS, hEH, hES, hVR, hB, hHB⟩
          refine ⟨vH, vS, by simp [updMap_ne _ _ _ _ hvNe, hEH],
                  by simp [updMap_ne _ _ _ _ hvNe, hES],
                  valRel_mono hExt hVR, ?_, hHB⟩
          cases vS with
          | imm _ => trivial
          | ref a =>
            cases a with
            | mk reg id =>
              cases reg with
              | heap => exact hB
              | stack => simp only [ValInBounds] at hB ⊢; omega
      · exact list_valRel_mono hExt hRel.roots_rel
      · exact hRel.roots_heap
  | loadField dst src idx =>
    simp only [defVar] at hFresh ⊢
    simp only [readVars] at hReads
    have hSrcDef : src ∈ defined := hReads src (List.mem_cons_self ..)
    rcases hRel.env_rel src hSrcDef with ⟨vH, vS, hEH, hES, hVR, hBS, hHBS⟩
    refine ⟨ρ, fun _ _ h => h, ?_⟩
    simp only [execInstr]
    refine ⟨hRel.heapH_dom, hRel.heapH_none, hRel.stackH_empty, hRel.heapS_wf, hRel.stackS_wf,
            hRel.map_dom, hRel.map_none, ?_, hRel.roots_rel, hRel.roots_heap⟩
    intro v hv
    cases hv with
    | head =>
      cases hVR with
      | imm n =>
        refine ⟨.imm 0, .imm 0, ?_, ?_, .imm 0, trivial, fun _ => trivial⟩
        · simp [updMap_eq, hEH]
        · simp [updMap_eq, hES]
      | @ref hId aS hMap =>
        have hIdLt : hId < stH.nextHeapId :=
          match Nat.lt_or_ge hId stH.nextHeapId with
          | Or.inl h => h
          | Or.inr hGe => by rw [hRel.map_none hId hGe] at hMap; cases hMap
        rcases hRel.map_dom hId hIdLt with ⟨aS', oH, oS, hMap', hRH, hRS, hOR, hBA⟩
        rw [hMap] at hMap'
        cases hMap'
        have hResRel : ValRel ρ (listGetD oH.fields idx (.imm 0)) (listGetD oS.fields idx (.imm 0)) :=
          listGetD_valRel hOR.fields_rel idx
        have hResInBounds : ValInBounds stS (listGetD oS.fields idx (.imm 0)) := by
          generalize hEqH : listGetD oH.fields idx (.imm 0) = rH' at hResRel
          generalize hEqS : listGetD oS.fields idx (.imm 0) = rS' at hResRel ⊢
          cases hResRel with
          | imm _ => trivial
          | @ref hId2 aS2 hM =>
            have hId2Lt : hId2 < stH.nextHeapId :=
              match Nat.lt_or_ge hId2 stH.nextHeapId with
              | Or.inl h => h
              | Or.inr hGe => by rw [hRel.map_none hId2 hGe] at hM; cases hM
            rcases hRel.map_dom hId2 hId2Lt with ⟨aS2', _, _, hM', _, _, _, hB2⟩
            rw [hM] at hM'
            cases hM'
            exact hB2
        refine ⟨listGetD oH.fields idx (.imm 0), listGetD oS.fields idx (.imm 0),
                ?_, ?_, hResRel, hResInBounds, ?_⟩
        · simp [updMap_eq, hEH, hRH]
        · simp [updMap_eq, hES, hRS]
        · intro hDstEsc
          have hSrcEsc : src ∈ esc := hClosed.load_src_escapes dst src idx hInBody hDstEsc
          have hSrcHeap : ValHeapBound stS.nextHeapId (.ref aS) := hHBS hSrcEsc
          have hRegHeap : aS.region = .heap := by
            cases aS with
            | mk reg id =>
              cases reg with
              | heap => rfl
              | stack => exact False.elim hSrcHeap
          rcases listGetD_mem_or_default oS.fields idx (.imm 0) with hDef | hMem
          · rw [hDef]; trivial
          · exact load_field_inBounds hRel hRS hRegHeap hBA hMem
    | tail _ hvDef =>
      have hvNe : v ≠ dst := fun h => hFresh (h ▸ hvDef)
      rcases hRel.env_rel v hvDef with ⟨vH', vS', hEH', hES', hVR', hB', hHB'⟩
      exact ⟨vH', vS', by simp [updMap_ne _ _ _ _ hvNe, hEH'],
             by simp [updMap_ne _ _ _ _ hvNe, hES'], hVR', hB', hHB'⟩
  | readTag dst src =>
    simp only [defVar] at hFresh ⊢
    simp only [readVars] at hReads
    have hSrcDef : src ∈ defined := hReads src (List.mem_cons_self ..)
    rcases hRel.env_rel src hSrcDef with ⟨vH, vS, hEH, hES, hVR, _, _⟩
    refine ⟨ρ, fun _ _ h => h, ?_⟩
    simp only [execInstr]
    refine ⟨hRel.heapH_dom, hRel.heapH_none, hRel.stackH_empty, hRel.heapS_wf, hRel.stackS_wf,
            hRel.map_dom, hRel.map_none, ?_, hRel.roots_rel, hRel.roots_heap⟩
    intro v hv
    cases hv with
    | head =>
      cases hVR with
      | imm n =>
        refine ⟨.imm 0, .imm 0, ?_, ?_, .imm 0, trivial, fun _ => trivial⟩
        · simp [updMap_eq, hEH]
        · simp [updMap_eq, hES]
      | @ref hId aS hMap =>
        have hIdLt : hId < stH.nextHeapId :=
          match Nat.lt_or_ge hId stH.nextHeapId with
          | Or.inl h => h
          | Or.inr hGe => by rw [hRel.map_none hId hGe] at hMap; cases hMap
        rcases hRel.map_dom hId hIdLt with ⟨aS', oH, oS, hMap', hRH, hRS, hOR, _⟩
        rw [hMap] at hMap'
        cases hMap'
        refine ⟨.imm oH.tag, .imm oS.tag, ?_, ?_, ?_, trivial, fun _ => trivial⟩
        · simp [updMap_eq, hEH, hRH]
        · simp [updMap_eq, hES, hRS]
        · rw [hOR.tag_eq]; exact .imm oS.tag
    | tail _ hvDef =>
      have hvNe : v ≠ dst := fun h => hFresh (h ▸ hvDef)
      rcases hRel.env_rel v hvDef with ⟨vH', vS', hEH', hES', hVR', hB', hHB'⟩
      exact ⟨vH', vS', by simp [updMap_ne _ _ _ _ hvNe, hEH'],
             by simp [updMap_ne _ _ _ _ hvNe, hES'], hVR', hB', hHB'⟩
  | constImm dst n =>
    simp only [defVar] at hFresh ⊢
    refine ⟨ρ, fun _ _ h => h, ?_⟩
    simp only [execInstr]
    refine ⟨hRel.heapH_dom, hRel.heapH_none, hRel.stackH_empty, hRel.heapS_wf, hRel.stackS_wf,
            hRel.map_dom, hRel.map_none, ?_, hRel.roots_rel, hRel.roots_heap⟩
    intro v hv
    cases hv with
    | head =>
      exact ⟨.imm n, .imm n, updMap_eq .., updMap_eq .., .imm n, trivial, fun _ => trivial⟩
    | tail _ hvDef =>
      have hvNe : v ≠ dst := fun h => hFresh (h ▸ hvDef)
      rcases hRel.env_rel v hvDef with ⟨vH', vS', hEH', hES', hVR', hB', hHB'⟩
      exact ⟨vH', vS', by simp [updMap_ne _ _ _ _ hvNe, hEH'],
             by simp [updMap_ne _ _ _ _ hvNe, hES'], hVR', hB', hHB'⟩
  | addImm dst a b =>
    simp only [defVar] at hFresh ⊢
    simp only [readVars] at hReads
    have haDef : a ∈ defined := hReads a (List.mem_cons_self ..)
    have hbDef : b ∈ defined := hReads b (List.mem_cons_of_mem a (List.mem_cons_self ..))
    rcases hRel.env_rel a haDef with ⟨vaH, vaS, hEHa, hESa, hVRa, _, _⟩
    rcases hRel.env_rel b hbDef with ⟨vbH, vbS, hEHb, hESb, hVRb, _, _⟩
    have hSumEq :
        (match stH.env a with | some (.imm n) => n | _ => 0) +
        (match stH.env b with | some (.imm n) => n | _ => 0) =
        (match stS.env a with | some (.imm n) => n | _ => 0) +
        (match stS.env b with | some (.imm n) => n | _ => 0) := by
      rw [hEHa, hESa, hEHb, hESb]
      cases hVRa <;> cases hVRb <;> rfl
    refine ⟨ρ, fun _ _ h => h, ?_⟩
    simp only [execInstr]
    refine ⟨hRel.heapH_dom, hRel.heapH_none, hRel.stackH_empty, hRel.heapS_wf, hRel.stackS_wf,
            hRel.map_dom, hRel.map_none, ?_, hRel.roots_rel, hRel.roots_heap⟩
    intro v hv
    cases hv with
    | head =>
      refine ⟨_, _, updMap_eq .., updMap_eq .., ?_, trivial, fun _ => trivial⟩
      rw [hSumEq]
      exact .imm _
    | tail _ hvDef =>
      have hvNe : v ≠ dst := fun h => hFresh (h ▸ hvDef)
      rcases hRel.env_rel v hvDef with ⟨vH', vS', hEH', hES', hVR', hB', hHB'⟩
      exact ⟨vH', vS', by simp [updMap_ne _ _ _ _ hvNe, hEH'],
             by simp [updMap_ne _ _ _ _ hvNe, hES'], hVR', hB', hHB'⟩
  | call dst modeParam arg =>
    simp only [defVar] at hFresh ⊢
    simp only [readVars] at hReads
    have hArgDef : arg ∈ defined := hReads arg (List.mem_cons_self ..)
    rcases hRel.env_rel arg hArgDef with ⟨vH, vS, hEH, hES, hVR, _, hHBS⟩
    have hTagEq :
        (match (stH.env arg).getD (.imm 0) with
         | .imm n => n
         | .ref a => match readObj stH a with | some (o, true) => o.tag | _ => 0) =
        (match (stS.env arg).getD (.imm 0) with
         | .imm n => n
         | .ref a => match readObj stS a with | some (o, true) => o.tag | _ => 0) := by
      rw [hEH, hES]
      cases hVR with
      | imm n => rfl
      | @ref hId aS hMap =>
        have hIdLt : hId < stH.nextHeapId :=
          match Nat.lt_or_ge hId stH.nextHeapId with
          | Or.inl h => h
          | Or.inr hGe => by rw [hRel.map_none hId hGe] at hMap; cases hMap
        rcases hRel.map_dom hId hIdLt with ⟨aS', oH, oS, hMap', hRH, hRS, hOR, _⟩
        rw [hMap] at hMap'
        cases hMap'
        simp [hRH, hRS, hOR.tag_eq]
    cases modeParam with
    | nonEscaping =>
      refine ⟨ρ, fun _ _ h => h, ?_⟩
      simp only [execInstr]
      refine ⟨hRel.heapH_dom, hRel.heapH_none, hRel.stackH_empty, hRel.heapS_wf, hRel.stackS_wf,
              hRel.map_dom, hRel.map_none, ?_, hRel.roots_rel, hRel.roots_heap⟩
      intro v hv
      cases hv with
      | head =>
        refine ⟨_, _, updMap_eq .., updMap_eq .., ?_, trivial, fun _ => trivial⟩
        rw [hTagEq]
        exact .imm _
      | tail _ hvDef =>
        have hvNe : v ≠ dst := fun h => hFresh (h ▸ hvDef)
        rcases hRel.env_rel v hvDef with ⟨vH', vS', hEH', hES', hVR', hB', hHB'⟩
        exact ⟨vH', vS', by simp [updMap_ne _ _ _ _ hvNe, hEH'],
               by simp [updMap_ne _ _ _ _ hvNe, hES'], hVR', hB', hHB'⟩
    | escaping =>
      have hArgEsc : arg ∈ esc := hClosed.call_esc_escapes dst arg hInBody
      have hArgHeap : ValHeapBound stS.nextHeapId vS := hHBS hArgEsc
      have hHeapS1 := heapAcyclic_incHeapRef hRel.heapS_wf ((stS.env arg).getD (.imm 0))
      refine ⟨ρ, fun _ _ h => h, ?_⟩
      simp only [execInstr]
      refine ⟨?_, ?_, hRel.stackH_empty, hHeapS1, hRel.stackS_wf, ?_, hRel.map_none, ?_, ?_, ?_⟩
      · intro id hLt
        rcases hRel.heapH_dom id hLt with ⟨c, hCell, hAlive⟩
        have hSh := incHeapRef_preserves_shape stH.heap ((stH.env arg).getD (.imm 0)) id
        rw [hCell] at hSh
        cases hNew : (incHeapRef stH.heap ((stH.env arg).getD (.imm 0))).1 id with
        | none => simp [hNew] at hSh
        | some c' =>
          simp [hNew] at hSh
          exact ⟨c', hNew, hSh.2 ▸ hAlive⟩
      · intro id hGe
        have hSh := incHeapRef_preserves_shape stH.heap ((stH.env arg).getD (.imm 0)) id
        rw [hRel.heapH_none id hGe] at hSh
        cases hNew : (incHeapRef stH.heap ((stH.env arg).getD (.imm 0))).1 id with
        | none => exact hNew
        | some c' => simp [hNew] at hSh
      · intro hId hLt
        rcases hRel.map_dom hId hLt with ⟨aS, oH, oS, hMap, hRH, hRS, hOR, hB⟩
        refine ⟨aS, oH, oS, hMap, ?_, ?_, hOR, hB⟩
        · simp only [readObj] at hRH ⊢
          rw [incHeapRef_preserves_shape]
          exact hRH
        · cases aS with
          | mk reg sId =>
            cases reg with
            | stack => exact hRS
            | heap =>
              simp only [readObj] at hRS ⊢
              rw [incHeapRef_preserves_shape]
              exact hRS
      · intro v hv
        cases hv with
        | head =>
          refine ⟨_, _, updMap_eq .., updMap_eq .., ?_, trivial, fun _ => trivial⟩
          rw [hTagEq]
          exact .imm _
        | tail _ hvDef =>
          have hvNe : v ≠ dst := fun h => hFresh (h ▸ hvDef)
          rcases hRel.env_rel v hvDef with ⟨vH', vS', hEH', hES', hVR', hB', hHB'⟩
          exact ⟨vH', vS', by simp [updMap_ne _ _ _ _ hvNe, hEH'],
                 by simp [updMap_ne _ _ _ _ hvNe, hES'], hVR', hB', hHB'⟩
      · exact .cons (by simp [hEH, hES]; exact hVR) hRel.roots_rel
      · intro v hv
        cases hv with
        | head => simpa [hES] using hArgHeap
        | tail _ hvOld => exact hRel.roots_heap v hvOld
  | storeExternal src =>
    simp only [defVar] at hFresh ⊢
    simp only [readVars] at hReads
    have hSrcDef : src ∈ defined := hReads src (List.mem_cons_self ..)
    rcases hRel.env_rel src hSrcDef with ⟨vH, vS, hEH, hES, hVR, _, hHBS⟩
    have hSrcEsc : src ∈ esc := hClosed.store_ext_escapes src hInBody
    have hSrcHeap : ValHeapBound stS.nextHeapId vS := hHBS hSrcEsc
    have hHeapS1 := heapAcyclic_incHeapRef hRel.heapS_wf ((stS.env src).getD (.imm 0))
    refine ⟨ρ, fun _ _ h => h, ?_⟩
    simp only [execInstr]
    refine ⟨?_, ?_, hRel.stackH_empty, hHeapS1, hRel.stackS_wf, ?_, hRel.map_none,
            hRel.env_rel, ?_, ?_⟩
    · intro id hLt
      rcases hRel.heapH_dom id hLt with ⟨c, hCell, hAlive⟩
      have hSh := incHeapRef_preserves_shape stH.heap ((stH.env src).getD (.imm 0)) id
      rw [hCell] at hSh
      cases hNew : (incHeapRef stH.heap ((stH.env src).getD (.imm 0))).1 id with
      | none => simp [hNew] at hSh
      | some c' =>
        simp [hNew] at hSh
        exact ⟨c', hNew, hSh.2 ▸ hAlive⟩
    · intro id hGe
      have hSh := incHeapRef_preserves_shape stH.heap ((stH.env src).getD (.imm 0)) id
      rw [hRel.heapH_none id hGe] at hSh
      cases hNew : (incHeapRef stH.heap ((stH.env src).getD (.imm 0))).1 id with
      | none => exact hNew
      | some c' => simp [hNew] at hSh
    · intro hId hLt
      rcases hRel.map_dom hId hLt with ⟨aS, oH, oS, hMap, hRH, hRS, hOR, hB⟩
      refine ⟨aS, oH, oS, hMap, ?_, ?_, hOR, hB⟩
      · simp only [readObj] at hRH ⊢
        rw [incHeapRef_preserves_shape]
        exact hRH
      · cases aS with
        | mk reg sId =>
          cases reg with
          | stack => exact hRS
          | heap =>
            simp only [readObj] at hRS ⊢
            rw [incHeapRef_preserves_shape]
            exact hRS
    · exact .cons (by simp [hEH, hES]; exact hVR) hRel.roots_rel
    · intro v hv
      cases hv with
      | head => simpa [hES] using hSrcHeap
      | tail _ hvOld => exact hRel.roots_heap v hvOld

def definedAfter (defined : List Var) : List Instr → List Var
  | [] => defined
  | ins :: rest =>
    match defVar ins with
    | some d => definedAfter (d :: defined) rest
    | none => definedAfter defined rest

/-- Multi-step body simulation theorem. -/
theorem execBody_sim {prog : FrameProg} {esc : List Var} (hClosed : EscapeClosed prog esc)
    {defined : List Var} {suffix : List Instr}
    (hSub : ∀ ins, ins ∈ suffix → ins ∈ prog.body)
    (hWf : SSAWellFormed defined suffix)
    {ρ : Nat → Option Addr} {stH stS : MachineState}
    (hRel : StateRel esc defined ρ stH stS) :
    ∃ ρ', StateRel esc (definedAfter defined suffix) ρ'
      (execBody .baselineHeap suffix stH) (execBody (.stackPromoted esc) suffix stS) := by
  induction suffix generalizing defined ρ stH stS with
  | nil => exact ⟨ρ, hRel⟩
  | cons ins rest ih =>
    rcases hWf with ⟨hReads, hTail⟩
    have hInBody : ins ∈ prog.body := hSub ins (List.mem_cons_self ..)
    have hFresh : match defVar ins with | some d => d ∉ defined | none => True := by
      cases hDef : defVar ins with
      | none => trivial
      | some d => rw [hDef] at hTail; exact hTail.1
    rcases execInstr_sim hClosed hInBody hReads hFresh hRel with ⟨ρ1, _, hRel1⟩
    cases hDef : defVar ins with
    | none =>
      rw [hDef] at hTail hRel1
      simpa [execBody, definedAfter, hDef] using
        ih (fun x hx => hSub x (List.mem_cons_of_mem ins hx)) hTail hRel1
    | some d =>
      rw [hDef] at hTail hRel1
      simpa [execBody, definedAfter, hDef] using
        ih (fun x hx => hSub x (List.mem_cons_of_mem ins hx)) hTail.2 hRel1

/-! ## Section 7: Post-Exit Dangling-Pointer Freedom & Master Soundness Theorem -/

/-- An address is live in `st` iff reading it returns `some (_, true)`. -/
def AddrLive (st : MachineState) (a : Addr) : Prop :=
  ∃ o, readObj st a = some (o, true)

/-- Value `v` is reachable from `roots` through 0 or more live object field dereferences in `st`. -/
inductive ReachableVal (st : MachineState) (roots : List Val) : Val → Prop where
  | root {v} : v ∈ roots → ReachableVal st roots v
  | field {a o v} :
      ReachableVal st roots (.ref a) →
      readObj st a = some (o, true) →
      v ∈ o.fields →
      ReachableVal st roots v

/-- After `exitFrame (.stackPromoted esc)`, every value reachable from `roots` (where all roots
    satisfy `ValHeapBound st.nextHeapId`) resides strictly in live `.heap` storage:
    ZERO dangling pointers at any dereference depth! -/
theorem no_dangling_reachable_after_exit (esc : List Var) (body : List Instr)
    (st : MachineState) (hHeapWf : HeapAcyclicAndStackFree st)
    (roots : List Val) (hRoots : ∀ v, v ∈ roots → ValHeapBound st.nextHeapId v) :
    let stExit := exitFrame (.stackPromoted esc) esc body st
    ∀ a, ReachableVal stExit roots (.ref a) →
      a.region = .heap ∧ AddrLive stExit a := by
  intro stExit a hReach
  have hBound : ∀ v, ReachableVal stExit roots v → ValHeapBound st.nextHeapId v := by
    intro v hv
    induction hv with
    | root hMem => exact hRoots _ hMem
    | @field aParent oParent vChild _ hRead hvField ih =>
      cases aParent with
      | mk reg id =>
        cases reg with
        | stack => exact False.elim ih
        | heap =>
          simp only [ValHeapBound] at ih
          rcases hHeapWf.1 id ih with ⟨c, hCell, _, hFields⟩
          simp [stExit, exitFrame, readObj, hCell] at hRead
          rw [← hRead.1] at hvField
          exact valHeapBound_mono (Nat.le_of_lt ih) (hFields vChild hvField)
  have hA := hBound (.ref a) hReach
  cases a with
  | mk reg id =>
    cases reg with
    | stack => exact False.elim hA
    | heap =>
      simp only [ValHeapBound] at hA
      rcases hHeapWf.1 id hA with ⟨c, hCell, hAlive, _⟩
      exact ⟨rfl, c.obj, by simp [stExit, exitFrame, readObj, hCell, hAlive]⟩

/-- Runtime heap graph acyclicity: in the promoted state, every heap pointer edge `id1 → id2`
    satisfies `id2 < id1`, so no cycle can exist in the runtime heap. -/
def HeapEdge (st : MachineState) (id1 id2 : Nat) : Prop :=
  ∃ c, st.heap id1 = some c ∧ Val.ref ⟨.heap, id2⟩ ∈ c.obj.fields

inductive HeapReach (st : MachineState) : Nat → Nat → Prop where
  | single {a b} : HeapEdge st a b → HeapReach st a b
  | step {a b c} : HeapEdge st a b → HeapReach st b c → HeapReach st a c

theorem heap_reach_lt {st : MachineState} (hWf : HeapAcyclicAndStackFree st)
    {a b : Nat} (hR : HeapReach st a b) : b < a := by
  induction hR with
  | @single a0 b0 hE =>
    rcases hE with ⟨c, hCell, hMem⟩
    have hLt : a0 < st.nextHeapId :=
      match Nat.lt_or_ge a0 st.nextHeapId with
      | Or.inl h => h
      | Or.inr hGe => by rw [hWf.2 a0 hGe] at hCell; cases hCell
    rcases hWf.1 a0 hLt with ⟨c', hCell', _, hFields⟩
    rw [hCell] at hCell'
    cases hCell'
    exact hFields _ hMem
  | @step a0 b0 c0 hE _ ih =>
    rcases hE with ⟨c, hCell, hMem⟩
    have hLt : a0 < st.nextHeapId :=
      match Nat.lt_or_ge a0 st.nextHeapId with
      | Or.inl h => h
      | Or.inr hGe => by rw [hWf.2 a0 hGe] at hCell; cases hCell
    rcases hWf.1 a0 hLt with ⟨c', hCell', _, hFields⟩
    rw [hCell] at hCell'
    cases hCell'
    exact Nat.lt_trans ih (hFields _ hMem)

theorem runtime_heap_acyclic {st : MachineState} (hWf : HeapAcyclicAndStackFree st) :
    ∀ id, ¬ HeapReach st id id := by
  intro id hCyc
  exact Nat.lt_irrefl id (heap_reach_lt hWf hCyc)

/-- **Master Soundness Theorem (`beyond_perceus_escape_local_stack_sound`)**:
    For any SSA-well-formed frame `prog` whose `retVar` is defined by `prog.body`,
    running Beyond-Perceus escape analysis `esc := escapeSet prog` and promoting every
    non-escaping allocation (`dst ∉ esc`) to stack-frame storage guarantees:
    1. **Zero-Aliasing Value-Graph Acyclicity**: no directed cycles in the value graph.
    2. **Runtime Heap Acyclicity**: no directed cycles in the promoted runtime heap.
    3. **Exact Semantic Equivalence**: return values and all escaping roots correspond under
       a sound address bijection `ρ` (identical scalar return values and isomorphic object graphs).
    4. **Zero Heap Allocations for Non-Escaping Allocs**: `stSExit.heapAllocs = countEscAllocs esc prog.body`
       while `stSExit.stackAllocs = countNonEscAllocs esc prog.body` (and baseline performs
       `countEscAllocs + countNonEscAllocs` heap allocations).
    5. **Zero RC Operations for Purely Frame-Local Frames & Zero Frame-Exit RC Ops**:
       `exitFrame` performs 0 `rcDecOps` and 0 `rcFreeOps`; and if `PurelyLocalFrame esc prog.body`,
       then `heapAllocs = 0 ∧ rcIncOps = 0 ∧ rcDecOps = 0 ∧ rcFreeOps = 0`.
    6. **Zero Dangling Pointers on Frame Exit**: after popping the stack frame, every address
       reachable from `{retS} ∪ stSExit.escapedRoots` through arbitrary heap field dereferences
       resides in `.heap` and is `alive = true`. -/
theorem beyond_perceus_escape_local_stack_sound (prog : FrameProg)
    (hWf : SSAWellFormed [] prog.body)
    (hRetDef : prog.retVar ∈ definedAfter [] prog.body) :
    let esc := escapeSet prog
    let stH := execBody .baselineHeap prog.body emptyState
    let stS := execBody (.stackPromoted esc) prog.body emptyState
    let stHExit := exitFrame .baselineHeap esc prog.body stH
    let stSExit := exitFrame (.stackPromoted esc) esc prog.body stS
    -- (1) Zero-aliasing value-graph acyclicity
    (∀ v, ¬ ReachableEdge prog.body v v) ∧
    -- (2) Runtime heap acyclicity
    (∀ id, ¬ HeapReach stSExit id id) ∧
    -- (3) Exact semantic equivalence (return value + escaped roots)
    (∃ ρ retH retS,
      stHExit.env prog.retVar = some retH ∧
      stSExit.env prog.retVar = some retS ∧
      ValRel ρ retH retS ∧
      ListRel (ValRel ρ) stHExit.escapedRoots stSExit.escapedRoots ∧
      -- (6) Zero dangling pointers on frame exit (for return value & all escaped roots, transitively)
      (∀ a, ReachableVal stSExit (retS :: stSExit.escapedRoots) (.ref a) →
        a.region = .heap ∧ AddrLive stSExit a)) ∧
    -- (4) Exact zero-heap-allocation accounting for non-escaping allocations
    (stHExit.heapAllocs = countEscAllocs esc prog.body + countNonEscAllocs esc prog.body ∧
     stSExit.heapAllocs = countEscAllocs esc prog.body ∧
     stSExit.stackAllocs = countNonEscAllocs esc prog.body) ∧
    -- (5) Zero frame-exit RC ops, and zero total heap/RC ops on purely local frames
    (stSExit.rcDecOps = stS.rcDecOps ∧
     stSExit.rcFreeOps = stS.rcFreeOps ∧
     (PurelyLocalFrame esc prog.body →
       stSExit.heapAllocs = 0 ∧ stSExit.rcIncOps = 0 ∧
       stSExit.rcDecOps = 0 ∧ stSExit.rcFreeOps = 0)) := by
  intro esc stH stS stHExit stSExit
  have hClosed : EscapeClosed prog esc := escapeSet_closed prog hWf
  rcases execBody_sim hClosed (fun _ h => h) hWf (stateRel_empty (esc := esc)) with ⟨ρ, hRel⟩
  rcases hRel.env_rel prog.retVar hRetDef with ⟨retH, retS, hRetH, hRetS, hRetVR, _, hRetHB⟩
  have hRetHeap : ValHeapBound stS.nextHeapId retS := hRetHB hClosed.ret_escapes
  have hCounts := execBody_alloc_counts esc prog.body emptyState emptyState
  have hExitHeapWf : HeapAcyclicAndStackFree stSExit := hRel.heapS_wf
  refine ⟨value_graph_acyclic hWf, runtime_heap_acyclic hExitHeapWf, ?_, ?_, ?_⟩
  · refine ⟨ρ, retH, retS, hRetH, hRetS, hRetVR, hRel.roots_rel, ?_⟩
    have hAllRoots : ∀ v, v ∈ retS :: stSExit.escapedRoots → ValHeapBound stS.nextHeapId v := by
      intro v hv
      cases hv with
      | head => exact hRetHeap
      | tail _ hvEsc => exact hRel.roots_heap v hvEsc
    exact no_dangling_reachable_after_exit esc prog.body stS hRel.heapS_wf
      (retS :: stSExit.escapedRoots) hAllRoots
  · refine ⟨?_, ?_, ?_⟩
    · simpa [stHExit, stH, exitFrame, emptyState] using hCounts.1
    · simpa [stSExit, stS, exitFrame, emptyState] using hCounts.2.1
    · simpa [stSExit, stS, exitFrame, emptyState] using hCounts.2.2
  · refine ⟨rfl, rfl, ?_⟩
    intro hPure
    have hZ := purely_local_zero_heap_and_zero_rc esc prog.body hPure emptyState
    simpa [stSExit, stS, emptyState] using hZ

/-! ## Section 8: Executable Positive Witnesses & Negative Controls (CE1-CE6) -/

/-- Positive Witness 1: Nested non-escaping aggregates + non-escaping borrow call + field load +
    tag read. Both allocations promote to stack with 0 heap allocs, 0 RC ops, identical return
    value `42`, and 0 dangling pointers on frame exit. -/
def wfPureLocalProg : FrameProg :=
  { body :=
      [ .constImm 0 10
      , .alloc 1 32 [0]          -- non-escaping inner aggregate (tag 32)
      , .alloc 2 99 [1]          -- non-escaping outer aggregate holding inner
      , .loadField 3 2 0         -- loads inner aggregate (does not escape)
      , .call 4 .nonEscaping 3   -- non-escaping borrow call reads tag 32
      , .addImm 5 4 0            -- 32 + 10 = 42
      ]
  , retVar := 5 }

theorem witness_pure_local_zero_alloc_zero_rc :
    ssaCheck [] wfPureLocalProg.body = true ∧
    let esc := escapeSet wfPureLocalProg
    let stHExit := exitFrame .baselineHeap esc wfPureLocalProg.body
      (execBody .baselineHeap wfPureLocalProg.body emptyState)
    let stSExit := exitFrame (.stackPromoted esc) esc wfPureLocalProg.body
      (execBody (.stackPromoted esc) wfPureLocalProg.body emptyState)
    stHExit.env wfPureLocalProg.retVar = some (.imm 42) ∧
    stSExit.env wfPureLocalProg.retVar = some (.imm 42) ∧
    stHExit.heapAllocs = 2 ∧
    stSExit.heapAllocs = 0 ∧
    stSExit.stackAllocs = 2 ∧
    stSExit.rcIncOps = 0 ∧
    stSExit.rcDecOps = 0 ∧
    stSExit.rcFreeOps = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Positive Witness 2: Mixed frame with one non-escaping temporary aggregate (stack-promoted)
    and one returned escaping aggregate (kept on heap). -/
def wfMixedFrameProg : FrameProg :=
  { body :=
      [ .constImm 0 7
      , .alloc 1 50 [0]          -- non-escaping temporary -> stack
      , .readTag 2 1             -- scalar 50
      , .alloc 3 77 [2]          -- returned aggregate -> heap
      ]
  , retVar := 3 }

theorem witness_mixed_frame_partial_promote :
    ssaCheck [] wfMixedFrameProg.body = true ∧
    let esc := escapeSet wfMixedFrameProg
    let stSExit := exitFrame (.stackPromoted esc) esc wfMixedFrameProg.body
      (execBody (.stackPromoted esc) wfMixedFrameProg.body emptyState)
    (1 ∉ esc) ∧ (3 ∈ esc) ∧
    stSExit.heapAllocs = 1 ∧
    stSExit.stackAllocs = 1 ∧
    stSExit.env 3 = some (.ref ⟨.heap, 0⟩) ∧
    (stSExit.heap 0).map (fun c => (c.obj.tag, c.alive)) = some (77, true) :=
  ⟨rfl, by decide, by decide, rfl, rfl, rfl, rfl⟩

/-- Negative Control CE1: Direct return escape.
    `escapeSet` catches `0 ∈ esc`; if an unsound compiler ignores `esc` (`[]`) and forces stack
    promotion, `retVar` becomes a dangling pointer (`alive = false`) on frame exit! -/
def ce1DirectReturnProg : FrameProg :=
  { body := [.alloc 0 11 []], retVar := 0 }

theorem ce1_direct_return_escape_caught_and_unsound_dangles :
    ssaCheck [] ce1DirectReturnProg.body = true ∧
    (0 ∈ escapeSet ce1DirectReturnProg) ∧
    let stBad := exitFrame (.stackPromoted []) [] ce1DirectReturnProg.body
      (execBody (.stackPromoted []) ce1DirectReturnProg.body emptyState)
    stBad.env 0 = some (.ref ⟨.stack, 0⟩) ∧
    readObj stBad ⟨.stack, 0⟩ = some ({ tag := 11, fields := [] }, false) :=
  ⟨rfl, by decide, rfl, rfl⟩

/-- Negative Control CE2: Stored in an escaping (returned) aggregate.
    `escapeSet` propagates escape from returned aggregate `1` to field `0`; forcing `0` onto
    the stack leaves a dangling field pointer inside live heap object `1` on frame exit! -/
def ce2StoredInEscapingAggProg : FrameProg :=
  { body := [.alloc 0 11 [], .alloc 1 22 [0]], retVar := 1 }

theorem ce2_stored_in_escaping_agg_caught_and_unsound_dangles :
    ssaCheck [] ce2StoredInEscapingAggProg.body = true ∧
    (0 ∈ escapeSet ce2StoredInEscapingAggProg) ∧
    (1 ∈ escapeSet ce2StoredInEscapingAggProg) ∧
    let stBad := exitFrame (.stackPromoted [1]) [1] ce2StoredInEscapingAggProg.body
      (execBody (.stackPromoted [1]) ce2StoredInEscapingAggProg.body emptyState)
    stBad.env 1 = some (.ref ⟨.heap, 0⟩) ∧
    (stBad.heap 0).map (fun c => c.obj.fields) = some [.ref ⟨.stack, 0⟩] ∧
    readObj stBad ⟨.stack, 0⟩ = some ({ tag := 11, fields := [] }, false) :=
  ⟨rfl, by decide, by decide, rfl, rfl, rfl⟩

/-- Negative Control CE3: Passed to an escaping callee parameter.
    `escapeSet` marks `0` escaping; forcing stack promotion leaves a dangling pointer in
    `escapedRoots` on frame exit! -/
def ce3EscapingParamProg : FrameProg :=
  { body := [.alloc 0 33 [], .call 1 .escaping 0], retVar := 1 }

theorem ce3_escaping_param_caught_and_unsound_dangles :
    ssaCheck [] ce3EscapingParamProg.body = true ∧
    (0 ∈ escapeSet ce3EscapingParamProg) ∧
    let stBad := exitFrame (.stackPromoted [1]) [1] ce3EscapingParamProg.body
      (execBody (.stackPromoted [1]) ce3EscapingParamProg.body emptyState)
    stBad.escapedRoots = [.ref ⟨.stack, 0⟩] ∧
    readObj stBad ⟨.stack, 0⟩ = some ({ tag := 33, fields := [] }, false) :=
  ⟨rfl, by decide, rfl, rfl⟩

/-- Negative Control CE4: Transitive 3-level aggregate escape via `storeExternal`.
    `0 → 1 → 2 → storeExternal 2`. `escapeSet` transitively marks `2`, `1`, AND `0` escaping. -/
def ce4TransitiveAggEscapeProg : FrameProg :=
  { body :=
      [ .alloc 0 10 []
      , .alloc 1 20 [0]
      , .alloc 2 30 [1]
      , .storeExternal 2
      , .constImm 3 0
      ]
  , retVar := 3 }

theorem ce4_transitive_agg_escape_caught :
    ssaCheck [] ce4TransitiveAggEscapeProg.body = true ∧
    (0 ∈ escapeSet ce4TransitiveAggEscapeProg) ∧
    (1 ∈ escapeSet ce4TransitiveAggEscapeProg) ∧
    (2 ∈ escapeSet ce4TransitiveAggEscapeProg) ∧
    let stBad := exitFrame (.stackPromoted [1, 2, 3]) [1, 2, 3] ce4TransitiveAggEscapeProg.body
      (execBody (.stackPromoted [1, 2, 3]) ce4TransitiveAggEscapeProg.body emptyState)
    readObj stBad ⟨.stack, 0⟩ = some ({ tag := 10, fields := [] }, false) :=
  ⟨rfl, by decide, by decide, by decide, rfl⟩

/-- Negative Control CE5: Field loaded from a local aggregate and then returned.
    `0` is stored in `1`, loaded into `2`, and `2` is returned. `escapeSet` marks `0` escaping;
    forcing `0` onto the stack leaves `retVar = 2` dangling on frame exit! -/
def ce5LoadFieldThenReturnProg : FrameProg :=
  { body :=
      [ .alloc 0 44 []
      , .alloc 1 55 [0]
      , .loadField 2 1 0
      ]
  , retVar := 2 }

theorem ce5_load_field_then_return_caught_and_unsound_dangles :
    ssaCheck [] ce5LoadFieldThenReturnProg.body = true ∧
    (0 ∈ escapeSet ce5LoadFieldThenReturnProg) ∧
    let stBad := exitFrame (.stackPromoted [2]) [2] ce5LoadFieldThenReturnProg.body
      (execBody (.stackPromoted [2]) ce5LoadFieldThenReturnProg.body emptyState)
    stBad.env 2 = some (.ref ⟨.stack, 0⟩) ∧
    readObj stBad ⟨.stack, 0⟩ = some ({ tag := 44, fields := [] }, false) :=
  ⟨rfl, by decide, rfl, rfl⟩

/-- Negative Control CE6: Violating immutable binding identity (re-binding variable `0`)
    is rejected by `ssaCheck`. -/
def ce6RebindViolationProg : FrameProg :=
  { body := [.constImm 0 1, .alloc 0 99 []], retVar := 0 }

theorem ce6_rebind_violation_rejected :
    ssaCheck [] ce6RebindViolationProg.body = false :=
  rfl

end ZedVerify.BeyondPerceusEscapeLocalStackSound

#print axioms ZedVerify.BeyondPerceusEscapeLocalStackSound.beyond_perceus_escape_local_stack_sound
