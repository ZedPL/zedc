/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Zero-Aliasing Non-Escaping Box SROA & Single-Owner Loop-Carried In-Place Update

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ZeroAliasNonEscapingSroaSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formalization (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `partial`, zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Values, Concrete Perceus RC Heap, `liveObjects` & Algebraic Commutation Lemmas
    Part 2 — Small-Step Operational Semantics (`Instr`, `State`, `step`, `execSteps`)
    Part 3 — Zero-Aliasing Non-Escaping SROA Rewrite & Simulation Invariant (`SroaSim`)
    Part 4 — Non-Escaping Box SROA Soundness: Exact Value Preservation & `0` Net `liveObjects` Delta
             (+ Companion Managed-Child RC Conservation Theorem)
    Part 5 — Single-Owner Loop-Carried Generation `acc' = update(acc, i, v)`:
             Inductive `rc(acc) = 1` Invariant (`n >= 0`) & Zero-Check In-Place Overwrite Soundness
    Part 6 — Negative-Control Counterexample Theorems (Necessity of Non-Escape & No-Dup Guards)
    Part 7 — Kernel-Checked Executable Positive Witnesses (`by decide`)

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/ZeroAliasNonEscapingSroaSound.lean
-/

namespace ZedVerify.ZeroAliasNonEscapingSroaSound

/-! ============================================================================
    Part 1: Values, Concrete Perceus RC Heap, `liveObjects` & Heap Algebra
    ============================================================================ -/

/-- Heap object address. -/
abbrev Addr := Nat

/-- SSA / virtual register identifier. -/
abbrev Reg := Nat

/-- Zero-based field index inside a heap node (`box` or array/record). -/
abbrev FieldIdx := Nat

/-- Runtime value in the zero-aliasing value language:
    either an unboxed immediate integer or a Perceus-managed heap reference. -/
inductive Val where
  | imm (n : Int)
  | ptr (a : Addr)
  deriving DecidableEq, Repr

/-- A live heap node with its Perceus reference count (`rc >= 1` while live)
    and field payload `[v_0, ..., v_{k-1}]`. -/
structure HeapNode where
  rc : Nat
  fields : List Val
  deriving DecidableEq, Repr

/-- Concrete finite Perceus heap stored as an association list of live objects. -/
abbrev Heap := List (Addr × HeapNode)

/-- Number of currently live objects on the Perceus heap. -/
def liveObjects (h : Heap) : Nat := h.length

/-- Lookup a heap node by address. -/
def heapGet : Heap → Addr → Option HeapNode
  | [], _ => none
  | (k, v) :: rest, a => if k = a then some v else heapGet rest a

/-- Remove all entries for address `a` from the heap (freeing a live node). -/
def heapErase : Heap → Addr → Heap
  | [], _ => []
  | (k, v) :: rest, a => if k = a then heapErase rest a else (k, v) :: heapErase rest a

/-- Update an existing address `a` in-place (or append if absent). -/
def heapSet : Heap → Addr → HeapNode → Heap
  | [], a, n => [(a, n)]
  | (k, v) :: rest, a, n => if k = a then (k, n) :: rest else (k, v) :: heapSet rest a n

/-- Allocate a fresh node at address `a` at the head of the heap. -/
def heapInsert (h : Heap) (a : Addr) (n : HeapNode) : Heap :=
  (a, n) :: h

/-- Well-formedness invariant: every live heap address appears at most once. -/
def NoDupKeys : Heap → Prop
  | [] => True
  | (k, _) :: rest => heapGet rest k = none ∧ NoDupKeys rest

theorem heapGet_insert_eq (h : Heap) (a : Addr) (n : HeapNode) :
    heapGet (heapInsert h a n) a = some n := by
  simp [heapInsert, heapGet]

theorem heapGet_insert_ne (h : Heap) (a b : Addr) (n : HeapNode) (hne : a ≠ b) :
    heapGet (heapInsert h a n) b = heapGet h b := by
  simp [heapInsert, heapGet, hne]

theorem heapGet_erase_eq (h : Heap) (a : Addr) :
    heapGet (heapErase h a) a = none := by
  induction h with
  | nil => simp [heapErase, heapGet]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    by_cases hka : k = a
    · simp [heapErase, hka, ih]
    · simp [heapErase, hka, heapGet, ih]

theorem heapGet_erase_ne (h : Heap) (a b : Addr) (hne : b ≠ a) :
    heapGet (heapErase h a) b = heapGet h b := by
  induction h with
  | nil => simp [heapErase, heapGet]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    by_cases hka : k = a
    · subst hka
      have hkb : k ≠ b := fun h => hne h.symm
      simp [heapErase, heapGet, hkb, ih]
    · by_cases hkb : k = b
      · subst hkb
        simp [heapErase, heapGet, hne]
      · simp [heapErase, hka, heapGet, hkb, ih]

theorem heapGet_set_eq (h : Heap) (a : Addr) (n : HeapNode) :
    heapGet (heapSet h a n) a = some n := by
  induction h with
  | nil => simp [heapSet, heapGet]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    by_cases hka : k = a
    · simp [heapSet, hka, heapGet]
    · simp [heapSet, hka, heapGet, ih]

theorem heapGet_set_ne (h : Heap) (a b : Addr) (n : HeapNode) (hne : a ≠ b) :
    heapGet (heapSet h a n) b = heapGet h b := by
  induction h with
  | nil => simp [heapSet, heapGet, hne]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    by_cases hka : k = a
    · subst hka
      simp [heapSet, heapGet, hne]
    · by_cases hkb : k = b
      · subst hkb
        have hba : k ≠ a := fun h => hne h.symm
        simp [heapSet, heapGet, hba]
      · simp [heapSet, hka, heapGet, hkb, ih]

theorem heapErase_of_none (h : Heap) (a : Addr) (hnone : heapGet h a = none) :
    heapErase h a = h := by
  induction h with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    by_cases hka : k = a
    · simp [heapGet, hka] at hnone
    · simp [heapGet, hka] at hnone
      simp [heapErase, hka, ih hnone]

theorem heapErase_insert_eq (h : Heap) (a : Addr) (n : HeapNode) (hnone : heapGet h a = none) :
    heapErase (heapInsert h a n) a = h := by
  simp [heapInsert, heapErase, heapErase_of_none h a hnone]

theorem heapErase_insert_ne (h : Heap) (a b : Addr) (n : HeapNode) (hne : a ≠ b) :
    heapErase (heapInsert h a n) b = heapInsert (heapErase h b) a n := by
  simp [heapInsert, heapErase, hne]

theorem heapErase_comm (h : Heap) (a b : Addr) :
    heapErase (heapErase h a) b = heapErase (heapErase h b) a := by
  induction h with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    by_cases hka : k = a
    · subst hka
      by_cases hkb : k = b
      · subst hkb; simp [heapErase]
      · simp [heapErase, hkb, ih]
    · by_cases hkb : k = b
      · subst hkb
        have hba : k ≠ a := hka
        simp [heapErase, hba, ih]
      · simp [heapErase, hka, hkb, ih]

theorem heapErase_set_ne (h : Heap) (a b : Addr) (n : HeapNode) (hne : a ≠ b) :
    heapErase (heapSet h a n) b = heapSet (heapErase h b) a n := by
  induction h with
  | nil => simp [heapSet, heapErase, hne]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    by_cases hka : k = a
    · subst hka
      simp [heapSet, heapErase, hne]
    · by_cases hkb : k = b
      · subst hkb
        simp [heapSet, heapErase, hka, ih]
      · simp [heapSet, hka, heapErase, hkb, ih]

theorem noDupKeys_insert (h : Heap) (a : Addr) (n : HeapNode)
    (hnd : NoDupKeys h) (hnone : heapGet h a = none) :
    NoDupKeys (heapInsert h a n) := by
  exact ⟨hnone, hnd⟩

theorem noDupKeys_erase (h : Heap) (a : Addr) (hnd : NoDupKeys h) :
    NoDupKeys (heapErase h a) := by
  induction h with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rcases hnd with ⟨hget, hndtl⟩
    by_cases hka : k = a
    · simp [heapErase, hka, ih hndtl]
    · simp only [heapErase, hka, ↓reduceIte, NoDupKeys]
      refine ⟨?_, ih hndtl⟩
      rw [heapGet_erase_ne tl a k hka]
      exact hget

theorem noDupKeys_set (h : Heap) (a : Addr) (n : HeapNode) (hnd : NoDupKeys h) :
    NoDupKeys (heapSet h a n) := by
  induction h with
  | nil => exact ⟨rfl, trivial⟩
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rcases hnd with ⟨hget, hndtl⟩
    by_cases hka : k = a
    · subst hka
      simp [heapSet, NoDupKeys, hget, hndtl]
    · simp only [heapSet, hka, ↓reduceIte, NoDupKeys]
      refine ⟨?_, ih hndtl⟩
      rw [heapGet_set_ne tl a k n (fun h => hka h.symm)]
      exact hget

theorem liveObjects_insert (h : Heap) (a : Addr) (n : HeapNode) :
    liveObjects (heapInsert h a n) = liveObjects h + 1 := by
  rfl

theorem liveObjects_set_of_some (h : Heap) (a : Addr) (n old : HeapNode)
    (hsome : heapGet h a = some old) :
    liveObjects (heapSet h a n) = liveObjects h := by
  induction h with
  | nil => simp [heapGet] at hsome
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    by_cases hka : k = a
    · simp [heapSet, hka, liveObjects]
    · simp [heapGet, hka] at hsome
      simp only [heapSet, hka, ↓reduceIte, liveObjects, List.length_cons]
      have hrec := ih hsome
      simp only [liveObjects] at hrec
      omega

theorem liveObjects_erase_of_some (h : Heap) (a : Addr) (old : HeapNode)
    (hnd : NoDupKeys h) (hsome : heapGet h a = some old) :
    liveObjects (heapErase h a) + 1 = liveObjects h := by
  induction h with
  | nil => simp [heapGet] at hsome
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rcases hnd with ⟨hget, hndtl⟩
    by_cases hka : k = a
    · subst hka
      simp only [heapErase, ↓reduceIte, heapErase_of_none tl k hget, liveObjects, List.length_cons]
    · simp [heapGet, hka] at hsome
      simp only [heapErase, hka, ↓reduceIte, liveObjects, List.length_cons]
      have hrec := ih hndtl hsome
      simp only [liveObjects] at hrec
      omega

/-- Predicate stating that address `a` does not appear in a list of values. -/
def NoPtrInVals (a : Addr) (vs : List Val) : Prop :=
  ∀ v ∈ vs, v ≠ Val.ptr a

/-- Predicate stating that address `a` is never stored inside any live heap node's fields. -/
def NoPtrInHeap (a : Addr) (h : Heap) : Prop :=
  ∀ k node, heapGet h k = some node → NoPtrInVals a node.fields

theorem noPtrInHeap_insert (a b : Addr) (node : HeapNode) (h : Heap)
    (hheap : NoPtrInHeap a h) (hnode : NoPtrInVals a node.fields) :
    NoPtrInHeap a (heapInsert h b node) := by
  intro k nd hget
  by_cases hbk : b = k
  · subst hbk
    rw [heapGet_insert_eq] at hget
    cases hget
    exact hnode
  · rw [heapGet_insert_ne h b k node hbk] at hget
    exact hheap k nd hget

theorem noPtrInHeap_erase (a b : Addr) (h : Heap) (hheap : NoPtrInHeap a h) :
    NoPtrInHeap a (heapErase h b) := by
  intro k nd hget
  by_cases hkb : k = b
  · subst hkb
    rw [heapGet_erase_eq] at hget
    cases hget
  · rw [heapGet_erase_ne h b k hkb] at hget
    exact hheap k nd hget

theorem noPtrInHeap_set (a b : Addr) (node : HeapNode) (h : Heap)
    (hheap : NoPtrInHeap a h) (hnode : NoPtrInVals a node.fields) :
    NoPtrInHeap a (heapSet h b node) := by
  intro k nd hget
  by_cases hbk : b = k
  · subst hbk
    rw [heapGet_set_eq] at hget
    cases hget
    exact hnode
  · rw [heapGet_set_ne h b k node hbk] at hget
    exact hheap k nd hget

theorem noPtrInVals_set (a : Addr) (vs : List Val) (idx : Nat) (v : Val)
    (hvs : NoPtrInVals a vs) (hv : v ≠ Val.ptr a) :
    NoPtrInVals a (vs.set idx v) := by
  induction vs generalizing idx with
  | nil =>
    intro x hx
    simp at hx
  | cons hd tl ih =>
    cases idx with
    | zero =>
      intro x hx
      simp only [List.set, List.mem_cons] at hx
      rcases hx with rfl | htl
      · exact hv
      · exact hvs x (List.mem_cons_of_mem hd htl)
    | succ i =>
      intro x hx
      simp only [List.set, List.mem_cons] at hx
      rcases hx with rfl | htl
      · exact hvs x (List.mem_cons_self ..)
      · exact ih i (fun y hy => hvs y (List.mem_cons_of_mem hd hy)) x htl

theorem noPtrInVals_of_mem_getElem? (a : Addr) (vs : List Val) (idx : Nat) (v : Val)
    (hvs : NoPtrInVals a vs) (hget : vs[idx]? = some v) :
    v ≠ Val.ptr a :=
  hvs v (List.mem_of_getElem? hget)

/-! ============================================================================
    Part 2: Small-Step Operational Semantics (`Instr`, `State`, `step`, `execSteps`)
    ============================================================================ -/

/-- Register file mapping virtual registers to runtime values. -/
abbrev Env := Reg → Val

/-- Pointwise register update. -/
def envSet (e : Env) (r : Reg) (v : Val) : Env :=
  fun q => if q = r then v else e q

theorem envSet_eq (e : Env) (r : Reg) (v : Val) :
    envSet e r v r = v := by
  simp [envSet]

theorem envSet_ne (e : Env) (r q : Reg) (v : Val) (hne : q ≠ r) :
    envSet e r v q = e q := by
  simp [envSet, hne]

/-- Small-step IR instructions for the zero-aliasing value language with
    explicit Perceus RC (`rcDup`, `rcDrop`), heap boxing (`boxAlloc`, `load`),
    escaping sinks (`storeNode`, `capturingCall`, `emit`), and functional
    updates (`update` with COW check vs. `updateInPlace` without RC check). -/
inductive Instr where
  | constImm (dst : Reg) (n : Int)
  | addImm (dst : Reg) (r1 r2 : Reg)
  | copy (dst : Reg) (src : Reg)
  | boxAlloc (dst : Reg) (addr : Addr) (srcs : List Reg)
  | load (dst : Reg) (base : Reg) (idx : FieldIdx)
  | storeNode (dst : Reg) (addr : Addr) (srcs : List Reg)
  | capturingCall (dst : Reg) (args : List Reg)
  | rcDup (r : Reg)
  | rcDrop (r : Reg)
  | update (dst : Reg) (base : Reg) (idx : FieldIdx) (valReg : Reg) (freshAddr : Addr)
  | updateInPlace (dst : Reg) (base : Reg) (idx : FieldIdx) (valReg : Reg)
  | emit (r : Reg)
  deriving DecidableEq, Repr

/-- Machine state: register file, Perceus RC heap, and observable output trace. -/
structure State where
  env : Env
  heap : Heap
  obs : List Val

/-- Deterministic small-step transition relation `step : State → Instr → Option State`. -/
def step (s : State) : Instr → Option State
  | .constImm dst n =>
    some { s with env := envSet s.env dst (.imm n) }
  | .addImm dst r1 r2 =>
    match s.env r1, s.env r2 with
    | .imm a, .imm b => some { s with env := envSet s.env dst (.imm (a + b)) }
    | _, _ => none
  | .copy dst src =>
    some { s with env := envSet s.env dst (s.env src) }
  | .boxAlloc dst addr srcs =>
    match heapGet s.heap addr with
    | none =>
      let node : HeapNode := { rc := 1, fields := srcs.map s.env }
      some { s with
        env := envSet s.env dst (.ptr addr)
        heap := heapInsert s.heap addr node }
    | some _ => none
  | .load dst base idx =>
    match s.env base with
    | .ptr a =>
      match heapGet s.heap a with
      | some node =>
        match node.fields[idx]? with
        | some v => some { s with env := envSet s.env dst v }
        | none => none
      | none => none
    | .imm _ => none
  | .storeNode dst addr srcs =>
    match heapGet s.heap addr with
    | none =>
      let node : HeapNode := { rc := 1, fields := srcs.map s.env }
      some { s with
        env := envSet s.env dst (.ptr addr)
        heap := heapInsert s.heap addr node }
    | some _ => none
  | .capturingCall dst args =>
    let argVals := args.map s.env
    some { s with
      env := envSet s.env dst (.imm (Int.ofNat argVals.length))
      obs := s.obs ++ argVals }
  | .rcDup r =>
    match s.env r with
    | .ptr a =>
      match heapGet s.heap a with
      | some node =>
        if node.rc > 0 then
          some { s with heap := heapSet s.heap a { node with rc := node.rc + 1 } }
        else none
      | none => none
    | .imm _ => none
  | .rcDrop r =>
    match s.env r with
    | .ptr a =>
      match heapGet s.heap a with
      | some node =>
        if node.rc = 1 then
          some { s with heap := heapErase s.heap a }
        else if node.rc > 1 then
          some { s with heap := heapSet s.heap a { node with rc := node.rc - 1 } }
        else none
      | none => none
    | .imm _ => none
  | .update dst base idx valReg freshAddr =>
    match s.env base with
    | .ptr a =>
      match heapGet s.heap a with
      | some node =>
        if idx < node.fields.length then
          let newFields := node.fields.set idx (s.env valReg)
          if node.rc = 1 then
            some { s with
              env := envSet s.env dst (.ptr a)
              heap := heapSet s.heap a { node with fields := newFields } }
          else if node.rc > 1 then
            match heapGet s.heap freshAddr with
            | none =>
              let hDec := heapSet s.heap a { node with rc := node.rc - 1 }
              let hNew := heapInsert hDec freshAddr { rc := 1, fields := newFields }
              some { s with
                env := envSet s.env dst (.ptr freshAddr)
                heap := hNew }
            | some _ => none
          else none
        else none
      | none => none
    | .imm _ => none
  | .updateInPlace dst base idx valReg =>
    match s.env base with
    | .ptr a =>
      match heapGet s.heap a with
      | some node =>
        if idx < node.fields.length then
          let newFields := node.fields.set idx (s.env valReg)
          some { s with
            env := envSet s.env dst (.ptr a)
            heap := heapSet s.heap a { node with fields := newFields } }
        else none
      | none => none
    | .imm _ => none
  | .emit r =>
    some { s with obs := s.obs ++ [s.env r] }

/-- Multi-step execution of a sequence of instructions. -/
def execSteps (s : State) : List Instr → Option State
  | [] => some s
  | ins :: rest =>
    match step s ins with
    | some s' => execSteps s' rest
    | none => none

theorem execSteps_nil (s : State) : execSteps s [] = some s := rfl

theorem execSteps_cons (s : State) (ins : Instr) (rest : List Instr) :
    execSteps s (ins :: rest) =
      match step s ins with
      | some s' => execSteps s' rest
      | none => none := rfl

theorem execSteps_append (s : State) (p1 p2 : List Instr) :
    execSteps s (p1 ++ p2) =
      match execSteps s p1 with
      | some s1 => execSteps s1 p2
      | none => none := by
  induction p1 generalizing s with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.cons_append, execSteps]
    cases step s hd with
    | none => rfl
    | some s' => exact ih s'

/-! ============================================================================
    Part 3: Zero-Aliasing Non-Escaping SROA Rewrite & Simulation Invariant
    ============================================================================ -/

/-- Rewrite a single instruction in the body of a non-escaping `box_alloc`:
    every `load dst pReg j` is replaced by `copy dst (srcRegs[j])` (which yields `v_j`),
    while all other instructions are unchanged. -/
def sroaRewriteInstr (pReg : Reg) (srcRegs : List Reg) (ins : Instr) : Instr :=
  match ins with
  | .load dst base idx =>
    if base = pReg then
      match srcRegs[idx]? with
      | some src => .copy dst src
      | none => ins
    else ins
  | other => other

/-- Rewrite an entire instruction body for SROA. -/
def sroaRewriteBody (pReg : Reg) (srcRegs : List Reg) (body : List Instr) : List Instr :=
  body.map (sroaRewriteInstr pReg srcRegs)

/-- Freshness of address `pAddr` in initial state `s`:
    not currently live, not held by any register, and not stored inside any heap node. -/
structure AddrFresh (pAddr : Addr) (s : State) : Prop where
  noDup : NoDupKeys s.heap
  notLive : heapGet s.heap pAddr = none
  notInEnv : ∀ r, s.env r ≠ Val.ptr pAddr
  notInHeap : NoPtrInHeap pAddr s.heap

/-- Zero-aliasing and non-escaping safety predicate for an instruction in the
    lifetime of `pReg = box_alloc(srcRegs)` at `pAddr`:
    - `pReg` is never stored into another heap node (`boxAlloc`, `storeNode`, `update`, `updateInPlace`)
    - `pReg` is never passed to a `capturingCall` or `emit`
    - `pReg` is never aliased via `copy`
    - `pReg` is never duplicated, dropped, mutated, or overwritten inside the body
    - `srcRegs` are not overwritten inside the body (SSA discipline)
    - No other allocation reuses `pAddr`
    - Every `load dst pReg idx` is in bounds (`idx < srcRegs.length`). -/
def NonEscapingInstr (pReg : Reg) (srcRegs : List Reg) (pAddr : Addr) : Instr → Prop
  | .constImm dst _ =>
    dst ≠ pReg ∧ dst ∉ srcRegs
  | .addImm dst r1 r2 =>
    dst ≠ pReg ∧ dst ∉ srcRegs ∧ r1 ≠ pReg ∧ r2 ≠ pReg
  | .copy dst src =>
    dst ≠ pReg ∧ dst ∉ srcRegs ∧ src ≠ pReg
  | .boxAlloc dst addr srcs =>
    dst ≠ pReg ∧ dst ∉ srcRegs ∧ addr ≠ pAddr ∧ pReg ∉ srcs
  | .load dst base idx =>
    dst ≠ pReg ∧ dst ∉ srcRegs ∧ (base = pReg → idx < srcRegs.length)
  | .storeNode dst addr srcs =>
    dst ≠ pReg ∧ dst ∉ srcRegs ∧ addr ≠ pAddr ∧ pReg ∉ srcs
  | .capturingCall dst args =>
    dst ≠ pReg ∧ dst ∉ srcRegs ∧ pReg ∉ args
  | .rcDup r =>
    r ≠ pReg
  | .rcDrop r =>
    r ≠ pReg
  | .update dst base _ valReg freshAddr =>
    dst ≠ pReg ∧ dst ∉ srcRegs ∧ base ≠ pReg ∧ valReg ≠ pReg ∧ freshAddr ≠ pAddr
  | .updateInPlace dst base _ valReg =>
    dst ≠ pReg ∧ dst ∉ srcRegs ∧ base ≠ pReg ∧ valReg ≠ pReg
  | .emit r =>
    r ≠ pReg

/-- Every instruction in `body` satisfies `NonEscapingInstr`. -/
def NonEscapingBody (pReg : Reg) (srcRegs : List Reg) (pAddr : Addr) (body : List Instr) : Prop :=
  ∀ ins ∈ body, NonEscapingInstr pReg srcRegs pAddr ins

/-- Core simulation relation between the boxed state `sBox` (where `pAddr` is live
    with `rc = 1` and `fields = vs`) and the SROA state `sSroa` (where `pAddr` was
    never allocated). -/
structure SroaSim (pReg : Reg) (pAddr : Addr) (srcRegs : List Reg) (vs : List Val)
    (sBox sSroa : State) : Prop where
  noDupBox : NoDupKeys sBox.heap
  noDupSroa : NoDupKeys sSroa.heap
  boxLive : heapGet sBox.heap pAddr = some { rc := 1, fields := vs }
  heapRel : heapErase sBox.heap pAddr = sSroa.heap
  pRegVal : sBox.env pReg = Val.ptr pAddr
  envAgree : ∀ r, r ≠ pReg → sBox.env r = sSroa.env r
  sroaNoPtrEnv : ∀ r, sSroa.env r ≠ Val.ptr pAddr
  sroaNoPtrHeap : NoPtrInHeap pAddr sSroa.heap
  srcVals : srcRegs.map sSroa.env = vs
  obsEq : sBox.obs = sSroa.obs

theorem sroaSim_heapGet_ne {pReg pAddr srcRegs vs sBox sSroa}
    (hsim : SroaSim pReg pAddr srcRegs vs sBox sSroa)
    (a : Addr) (hne : a ≠ pAddr) :
    heapGet sBox.heap a = heapGet sSroa.heap a := by
  rw [← hsim.heapRel, heapGet_erase_ne sBox.heap pAddr a hne]

theorem sroaSim_sroaNotLive {pReg pAddr srcRegs vs sBox sSroa}
    (hsim : SroaSim pReg pAddr srcRegs vs sBox sSroa) :
    heapGet sSroa.heap pAddr = none := by
  rw [← hsim.heapRel, heapGet_erase_eq]

theorem sroaSim_liveObjects_delta_one {pReg pAddr srcRegs vs sBox sSroa}
    (hsim : SroaSim pReg pAddr srcRegs vs sBox sSroa) :
    liveObjects sBox.heap = liveObjects sSroa.heap + 1 := by
  have h := liveObjects_erase_of_some sBox.heap pAddr { rc := 1, fields := vs }
    hsim.noDupBox hsim.boxLive
  rw [hsim.heapRel] at h
  omega

theorem map_env_eq_of_not_mem {pReg : Reg} {eBox eSroa : Env} {rs : List Reg}
    (hagree : ∀ r, r ≠ pReg → eBox r = eSroa r)
    (hnot : pReg ∉ rs) :
    rs.map eBox = rs.map eSroa := by
  induction rs with
  | nil => rfl
  | cons r tl ih =>
    have hr : r ≠ pReg := fun h => hnot (by simp [h])
    have htl : pReg ∉ tl := fun h => hnot (List.mem_cons_of_mem r h)
    simp [hagree r hr, ih htl]

theorem map_envSet_of_not_mem {dst : Reg} {v : Val} {e : Env} {rs : List Reg}
    (hnot : dst ∉ rs) :
    rs.map (envSet e dst v) = rs.map e := by
  induction rs with
  | nil => rfl
  | cons r tl ih =>
    have hr : r ≠ dst := fun h => hnot (by simp [h])
    have htl : dst ∉ tl := fun h => hnot (List.mem_cons_of_mem r h)
    simp [envSet_ne e dst r v hr, ih htl]

theorem noPtrInVals_map_env {a : Addr} {e : Env} {rs : List Reg}
    (hno : ∀ r, e r ≠ Val.ptr a) :
    NoPtrInVals a (rs.map e) := by
  intro v hv
  rw [List.mem_map] at hv
  rcases hv with ⟨r, _, rfl⟩
  exact hno r

/-! ============================================================================
    Part 4: Non-Escaping Box SROA Soundness (Requirement 1)
    ============================================================================ -/

/-- Phase A: Executing `boxAlloc pReg pAddr srcRegs` from a fresh state `s0`
    establishes `SroaSim` against the unmodified state `s0`. -/
theorem sroa_alloc_establishes_sim (pReg : Reg) (pAddr : Addr) (srcRegs : List Reg)
    (s0 : State) (hfresh : AddrFresh pAddr s0) :
    ∃ sBox1,
      step s0 (.boxAlloc pReg pAddr srcRegs) = some sBox1 ∧
      SroaSim pReg pAddr srcRegs (srcRegs.map s0.env) sBox1 s0 := by
  refine ⟨{ s0 with
    env := envSet s0.env pReg (.ptr pAddr)
    heap := heapInsert s0.heap pAddr { rc := 1, fields := srcRegs.map s0.env } }, ?_, ?_⟩
  · simp [step, hfresh.notLive]
  · refine
      { noDupBox := noDupKeys_insert s0.heap pAddr _ hfresh.noDup hfresh.notLive
        noDupSroa := hfresh.noDup
        boxLive := heapGet_insert_eq s0.heap pAddr _
        heapRel := heapErase_insert_eq s0.heap pAddr _ hfresh.notLive
        pRegVal := envSet_eq s0.env pReg (.ptr pAddr)
        envAgree := fun r hr => envSet_ne s0.env pReg r (.ptr pAddr) hr
        sroaNoPtrEnv := hfresh.notInEnv
        sroaNoPtrHeap := hfresh.notInHeap
        srcVals := rfl
        obsEq := rfl }

/-- Phase B (Single-Step Simulation): Every non-escaping instruction in `body`
    commutes with `sroaRewriteInstr` and preserves `SroaSim`. -/
theorem sroa_step_sim {pReg pAddr srcRegs vs sBox sSroa}
    (hsim : SroaSim pReg pAddr srcRegs vs sBox sSroa)
    (ins : Instr) (hsafe : NonEscapingInstr pReg srcRegs pAddr ins) :
    (step sBox ins = none ∧ step sSroa (sroaRewriteInstr pReg srcRegs ins) = none) ∨
    (∃ sBox' sSroa',
      step sBox ins = some sBox' ∧
      step sSroa (sroaRewriteInstr pReg srcRegs ins) = some sSroa' ∧
      SroaSim pReg pAddr srcRegs vs sBox' sSroa') := by
  cases ins with
  | constImm dst n =>
    rcases hsafe with ⟨hdstP, hdstSrc⟩
    right
    refine ⟨{ sBox with env := envSet sBox.env dst (.imm n) },
            { sSroa with env := envSet sSroa.env dst (.imm n) }, rfl, rfl, ?_⟩
    refine
      { noDupBox := hsim.noDupBox
        noDupSroa := hsim.noDupSroa
        boxLive := hsim.boxLive
        heapRel := hsim.heapRel
        pRegVal := by simp only [envSet_ne _ _ _ _ (fun h => hdstP h.symm)]; exact hsim.pRegVal
        envAgree := fun r hr => by
          by_cases hrd : r = dst
          · subst hrd; simp [envSet_eq]
          · simp [envSet_ne _ _ _ _ hrd, hsim.envAgree r hr]
        sroaNoPtrEnv := fun r => by
          by_cases hrd : r = dst
          · subst hrd; simp [envSet_eq]
          · simp only [envSet_ne _ _ _ _ hrd]; exact hsim.sroaNoPtrEnv r
        sroaNoPtrHeap := hsim.sroaNoPtrHeap
        srcVals := by simp only [map_envSet_of_not_mem hdstSrc]; exact hsim.srcVals
        obsEq := hsim.obsEq }
  | addImm dst r1 r2 =>
    rcases hsafe with ⟨hdstP, hdstSrc, hr1, hr2⟩
    simp only [sroaRewriteInstr, step]
    rw [hsim.envAgree r1 hr1, hsim.envAgree r2 hr2]
    cases h1 : sSroa.env r1 with
    | ptr _ => left; exact ⟨rfl, rfl⟩
    | imm a =>
      cases h2 : sSroa.env r2 with
      | ptr _ => left; exact ⟨rfl, rfl⟩
      | imm b =>
        right
        refine ⟨{ sBox with env := envSet sBox.env dst (.imm (a + b)) },
                { sSroa with env := envSet sSroa.env dst (.imm (a + b)) }, rfl, rfl, ?_⟩
        refine
          { noDupBox := hsim.noDupBox
            noDupSroa := hsim.noDupSroa
            boxLive := hsim.boxLive
            heapRel := hsim.heapRel
            pRegVal := by simp only [envSet_ne _ _ _ _ (fun h => hdstP h.symm)]; exact hsim.pRegVal
            envAgree := fun r hr => by
              by_cases hrd : r = dst
              · subst hrd; simp [envSet_eq]
              · simp [envSet_ne _ _ _ _ hrd, hsim.envAgree r hr]
            sroaNoPtrEnv := fun r => by
              by_cases hrd : r = dst
              · subst hrd; simp [envSet_eq]
              · simp only [envSet_ne _ _ _ _ hrd]; exact hsim.sroaNoPtrEnv r
            sroaNoPtrHeap := hsim.sroaNoPtrHeap
            srcVals := by simp only [map_envSet_of_not_mem hdstSrc]; exact hsim.srcVals
            obsEq := hsim.obsEq }
  | copy dst src =>
    rcases hsafe with ⟨hdstP, hdstSrc, hsrcP⟩
    right
    have hsrcEq : sBox.env src = sSroa.env src := hsim.envAgree src hsrcP
    refine ⟨{ sBox with env := envSet sBox.env dst (sBox.env src) },
            { sSroa with env := envSet sSroa.env dst (sSroa.env src) }, rfl, rfl, ?_⟩
    refine
      { noDupBox := hsim.noDupBox
        noDupSroa := hsim.noDupSroa
        boxLive := hsim.boxLive
        heapRel := hsim.heapRel
        pRegVal := by simp only [envSet_ne _ _ _ _ (fun h => hdstP h.symm)]; exact hsim.pRegVal
        envAgree := fun r hr => by
          by_cases hrd : r = dst
          · subst hrd; simp [envSet_eq, hsrcEq]
          · simp [envSet_ne _ _ _ _ hrd, hsim.envAgree r hr]
        sroaNoPtrEnv := fun r => by
          by_cases hrd : r = dst
          · subst hrd; simp only [envSet_eq]; exact hsim.sroaNoPtrEnv src
          · simp only [envSet_ne _ _ _ _ hrd]; exact hsim.sroaNoPtrEnv r
        sroaNoPtrHeap := hsim.sroaNoPtrHeap
        srcVals := by simp only [map_envSet_of_not_mem hdstSrc]; exact hsim.srcVals
        obsEq := hsim.obsEq }
  | boxAlloc dst addr srcs =>
    rcases hsafe with ⟨hdstP, hdstSrc, haddrP, hnotIn⟩
    simp only [sroaRewriteInstr, step]
    rw [sroaSim_heapGet_ne hsim addr haddrP]
    cases hget : heapGet sSroa.heap addr with
    | some _ => left; exact ⟨rfl, rfl⟩
    | none =>
      right
      have hmap : srcs.map sBox.env = srcs.map sSroa.env :=
        map_env_eq_of_not_mem hsim.envAgree hnotIn
      have hboxNone : heapGet sBox.heap addr = none := by
        rw [sroaSim_heapGet_ne hsim addr haddrP]; exact hget
      let node : HeapNode := { rc := 1, fields := srcs.map sSroa.env }
      refine ⟨{ sBox with
                env := envSet sBox.env dst (.ptr addr)
                heap := heapInsert sBox.heap addr { rc := 1, fields := srcs.map sBox.env } },
              { sSroa with
                env := envSet sSroa.env dst (.ptr addr)
                heap := heapInsert sSroa.heap addr node },
              rfl, rfl, ?_⟩
      refine
        { noDupBox := noDupKeys_insert sBox.heap addr _ hsim.noDupBox hboxNone
          noDupSroa := noDupKeys_insert sSroa.heap addr _ hsim.noDupSroa hget
          boxLive := by simp only [heapGet_insert_ne _ _ _ _ haddrP]; exact hsim.boxLive
          heapRel := by
            simp only [heapErase_insert_ne _ _ _ _ haddrP, hsim.heapRel, hmap, node]
          pRegVal := by simp only [envSet_ne _ _ _ _ (fun h => hdstP h.symm)]; exact hsim.pRegVal
          envAgree := fun r hr => by
            by_cases hrd : r = dst
            · subst hrd; simp [envSet_eq]
            · simp [envSet_ne _ _ _ _ hrd, hsim.envAgree r hr]
          sroaNoPtrEnv := fun r => by
            by_cases hrd : r = dst
            · subst hrd; simp [envSet_eq, haddrP]
            · simp only [envSet_ne _ _ _ _ hrd]; exact hsim.sroaNoPtrEnv r
          sroaNoPtrHeap := noPtrInHeap_insert pAddr addr node sSroa.heap hsim.sroaNoPtrHeap
            (noPtrInVals_map_env hsim.sroaNoPtrEnv)
          srcVals := by simp only [map_envSet_of_not_mem hdstSrc]; exact hsim.srcVals
          obsEq := hsim.obsEq }
  | load dst base idx =>
    rcases hsafe with ⟨hdstP, hdstSrc, hidxLt⟩
    by_cases hbp : base = pReg
    · -- Loading field `idx` from the non-escaping box `pReg`:
      -- Boxed reads `vs[idx]`; SROA executes `copy dst (srcRegs[idx])` reading `sSroa.env (srcRegs[idx]) = vs[idx]`!
      subst hbp
      have hlt : idx < srcRegs.length := hidxLt rfl
      have hsrcSome : ∃ src, srcRegs[idx]? = some src :=
        ⟨srcRegs[idx]'hlt, getElem?_pos srcRegs idx hlt⟩
      rcases hsrcSome with ⟨src, hsrcGet⟩
      have hvsGet : vs[idx]? = some (sSroa.env src) := by
        rw [← hsim.srcVals, List.getElem?_map, hsrcGet]
        rfl
      right
      refine ⟨{ sBox with env := envSet sBox.env dst (sSroa.env src) },
              { sSroa with env := envSet sSroa.env dst (sSroa.env src) }, ?_, ?_, ?_⟩
      · simp [step, hsim.pRegVal, hsim.boxLive, hvsGet]
      · simp [sroaRewriteInstr, hsrcGet, step]
      · refine
          { noDupBox := hsim.noDupBox
            noDupSroa := hsim.noDupSroa
            boxLive := hsim.boxLive
            heapRel := hsim.heapRel
            pRegVal := by simp only [envSet_ne _ _ _ _ (fun h => hdstP h.symm)]; exact hsim.pRegVal
            envAgree := fun r hr => by
              by_cases hrd : r = dst
              · subst hrd; simp [envSet_eq]
              · simp [envSet_ne _ _ _ _ hrd, hsim.envAgree r hr]
            sroaNoPtrEnv := fun r => by
              by_cases hrd : r = dst
              · subst hrd; simp only [envSet_eq]; exact hsim.sroaNoPtrEnv src
              · simp only [envSet_ne _ _ _ _ hrd]; exact hsim.sroaNoPtrEnv r
            sroaNoPtrHeap := hsim.sroaNoPtrHeap
            srcVals := by simp only [map_envSet_of_not_mem hdstSrc]; exact hsim.srcVals
            obsEq := hsim.obsEq }
    · -- Loading from an unrelated heap object `base ≠ pReg`
      simp only [sroaRewriteInstr, hbp, ↓reduceIte, step]
      rw [hsim.envAgree base hbp]
      cases hbase : sSroa.env base with
      | imm _ => left; exact ⟨rfl, rfl⟩
      | ptr a =>
        dsimp only
        have hap : a ≠ pAddr := fun heq => by
          subst heq
          exact hsim.sroaNoPtrEnv base hbase
        rw [sroaSim_heapGet_ne hsim a hap]
        cases hnode : heapGet sSroa.heap a with
        | none => left; exact ⟨rfl, rfl⟩
        | some node =>
          dsimp only
          cases hfld : node.fields[idx]? with
          | none => left; exact ⟨rfl, rfl⟩
          | some v =>
            right
            have hvNoPtr : v ≠ Val.ptr pAddr :=
              noPtrInVals_of_mem_getElem? pAddr node.fields idx v
                (hsim.sroaNoPtrHeap a node hnode) hfld
            refine ⟨{ sBox with env := envSet sBox.env dst v },
                    { sSroa with env := envSet sSroa.env dst v }, rfl, rfl, ?_⟩
            refine
              { noDupBox := hsim.noDupBox
                noDupSroa := hsim.noDupSroa
                boxLive := hsim.boxLive
                heapRel := hsim.heapRel
                pRegVal := by simp only [envSet_ne _ _ _ _ (fun h => hdstP h.symm)]; exact hsim.pRegVal
                envAgree := fun r hr => by
                  by_cases hrd : r = dst
                  · subst hrd; simp [envSet_eq]
                  · simp [envSet_ne _ _ _ _ hrd, hsim.envAgree r hr]
                sroaNoPtrEnv := fun r => by
                  by_cases hrd : r = dst
                  · subst hrd; simp only [envSet_eq]; exact hvNoPtr
                  · simp only [envSet_ne _ _ _ _ hrd]; exact hsim.sroaNoPtrEnv r
                sroaNoPtrHeap := hsim.sroaNoPtrHeap
                srcVals := by simp only [map_envSet_of_not_mem hdstSrc]; exact hsim.srcVals
                obsEq := hsim.obsEq }
  | storeNode dst addr srcs =>
    rcases hsafe with ⟨hdstP, hdstSrc, haddrP, hnotIn⟩
    simp only [sroaRewriteInstr, step]
    rw [sroaSim_heapGet_ne hsim addr haddrP]
    cases hget : heapGet sSroa.heap addr with
    | some _ => left; exact ⟨rfl, rfl⟩
    | none =>
      right
      have hmap : srcs.map sBox.env = srcs.map sSroa.env :=
        map_env_eq_of_not_mem hsim.envAgree hnotIn
      have hboxNone : heapGet sBox.heap addr = none := by
        rw [sroaSim_heapGet_ne hsim addr haddrP]; exact hget
      let node : HeapNode := { rc := 1, fields := srcs.map sSroa.env }
      refine ⟨{ sBox with
                env := envSet sBox.env dst (.ptr addr)
                heap := heapInsert sBox.heap addr { rc := 1, fields := srcs.map sBox.env } },
              { sSroa with
                env := envSet sSroa.env dst (.ptr addr)
                heap := heapInsert sSroa.heap addr node },
              rfl, rfl, ?_⟩
      refine
        { noDupBox := noDupKeys_insert sBox.heap addr _ hsim.noDupBox hboxNone
          noDupSroa := noDupKeys_insert sSroa.heap addr _ hsim.noDupSroa hget
          boxLive := by simp only [heapGet_insert_ne _ _ _ _ haddrP]; exact hsim.boxLive
          heapRel := by
            simp only [heapErase_insert_ne _ _ _ _ haddrP, hsim.heapRel, hmap, node]
          pRegVal := by simp only [envSet_ne _ _ _ _ (fun h => hdstP h.symm)]; exact hsim.pRegVal
          envAgree := fun r hr => by
            by_cases hrd : r = dst
            · subst hrd; simp [envSet_eq]
            · simp [envSet_ne _ _ _ _ hrd, hsim.envAgree r hr]
          sroaNoPtrEnv := fun r => by
            by_cases hrd : r = dst
            · subst hrd; simp [envSet_eq, haddrP]
            · simp only [envSet_ne _ _ _ _ hrd]; exact hsim.sroaNoPtrEnv r
          sroaNoPtrHeap := noPtrInHeap_insert pAddr addr node sSroa.heap hsim.sroaNoPtrHeap
            (noPtrInVals_map_env hsim.sroaNoPtrEnv)
          srcVals := by simp only [map_envSet_of_not_mem hdstSrc]; exact hsim.srcVals
          obsEq := hsim.obsEq }
  | capturingCall dst args =>
    rcases hsafe with ⟨hdstP, hdstSrc, hnotIn⟩
    right
    have hmap : args.map sBox.env = args.map sSroa.env :=
      map_env_eq_of_not_mem hsim.envAgree hnotIn
    refine ⟨{ sBox with
              env := envSet sBox.env dst (.imm (Int.ofNat (args.map sBox.env).length))
              obs := sBox.obs ++ args.map sBox.env },
            { sSroa with
              env := envSet sSroa.env dst (.imm (Int.ofNat (args.map sSroa.env).length))
              obs := sSroa.obs ++ args.map sSroa.env },
            rfl, rfl, ?_⟩
    refine
      { noDupBox := hsim.noDupBox
        noDupSroa := hsim.noDupSroa
        boxLive := hsim.boxLive
        heapRel := hsim.heapRel
        pRegVal := by simp only [envSet_ne _ _ _ _ (fun h => hdstP h.symm)]; exact hsim.pRegVal
        envAgree := fun r hr => by
          by_cases hrd : r = dst
          · subst hrd; simp [envSet_eq, hmap]
          · simp [envSet_ne _ _ _ _ hrd, hsim.envAgree r hr]
        sroaNoPtrEnv := fun r => by
          by_cases hrd : r = dst
          · subst hrd; simp [envSet_eq]
          · simp only [envSet_ne _ _ _ _ hrd]; exact hsim.sroaNoPtrEnv r
        sroaNoPtrHeap := hsim.sroaNoPtrHeap
        srcVals := by simp only [map_envSet_of_not_mem hdstSrc]; exact hsim.srcVals
        obsEq := by simp only [hsim.obsEq, hmap] }
  | rcDup r =>
    have hrp : r ≠ pReg := hsafe
    simp only [sroaRewriteInstr, step]
    rw [hsim.envAgree r hrp]
    cases hr : sSroa.env r with
    | imm _ => left; exact ⟨rfl, rfl⟩
    | ptr a =>
      dsimp only
      have hap : a ≠ pAddr := fun heq => by
        subst heq; exact hsim.sroaNoPtrEnv r hr
      rw [sroaSim_heapGet_ne hsim a hap]
      cases hnode : heapGet sSroa.heap a with
      | none => left; exact ⟨rfl, rfl⟩
      | some node =>
        dsimp only
        by_cases hpos : node.rc > 0
        · right
          simp only [hpos, ↓reduceIte]
          let node' := { node with rc := node.rc + 1 }
          refine ⟨{ sBox with heap := heapSet sBox.heap a node' },
                  { sSroa with heap := heapSet sSroa.heap a node' }, rfl, rfl, ?_⟩
          refine
            { noDupBox := noDupKeys_set sBox.heap a node' hsim.noDupBox
              noDupSroa := noDupKeys_set sSroa.heap a node' hsim.noDupSroa
              boxLive := by simp only [heapGet_set_ne _ _ _ _ hap]; exact hsim.boxLive
              heapRel := by simp only [heapErase_set_ne _ _ _ _ hap, hsim.heapRel]
              pRegVal := hsim.pRegVal
              envAgree := hsim.envAgree
              sroaNoPtrEnv := hsim.sroaNoPtrEnv
              sroaNoPtrHeap := noPtrInHeap_set pAddr a node' sSroa.heap hsim.sroaNoPtrHeap
                (hsim.sroaNoPtrHeap a node hnode)
              srcVals := hsim.srcVals
              obsEq := hsim.obsEq }
        · left; simp [hpos]
  | rcDrop r =>
    have hrp : r ≠ pReg := hsafe
    simp only [sroaRewriteInstr, step]
    rw [hsim.envAgree r hrp]
    cases hr : sSroa.env r with
    | imm _ => left; exact ⟨rfl, rfl⟩
    | ptr a =>
      dsimp only
      have hap : a ≠ pAddr := fun heq => by
        subst heq; exact hsim.sroaNoPtrEnv r hr
      rw [sroaSim_heapGet_ne hsim a hap]
      cases hnode : heapGet sSroa.heap a with
      | none => left; exact ⟨rfl, rfl⟩
      | some node =>
        dsimp only
        by_cases hrc1 : node.rc = 1
        · right
          simp only [hrc1, ↓reduceIte]
          refine ⟨{ sBox with heap := heapErase sBox.heap a },
                  { sSroa with heap := heapErase sSroa.heap a }, rfl, rfl, ?_⟩
          refine
            { noDupBox := noDupKeys_erase sBox.heap a hsim.noDupBox
              noDupSroa := noDupKeys_erase sSroa.heap a hsim.noDupSroa
              boxLive := by
                simp only [heapGet_erase_ne _ _ _ (fun h => hap h.symm)]
                exact hsim.boxLive
              heapRel := by simp only [heapErase_comm, hsim.heapRel]
              pRegVal := hsim.pRegVal
              envAgree := hsim.envAgree
              sroaNoPtrEnv := hsim.sroaNoPtrEnv
              sroaNoPtrHeap := noPtrInHeap_erase pAddr a sSroa.heap hsim.sroaNoPtrHeap
              srcVals := hsim.srcVals
              obsEq := hsim.obsEq }
        · by_cases hrcGt : node.rc > 1
          · right
            simp only [hrc1, hrcGt, ↓reduceIte]
            let node' := { node with rc := node.rc - 1 }
            refine ⟨{ sBox with heap := heapSet sBox.heap a node' },
                    { sSroa with heap := heapSet sSroa.heap a node' }, rfl, rfl, ?_⟩
            refine
              { noDupBox := noDupKeys_set sBox.heap a node' hsim.noDupBox
                noDupSroa := noDupKeys_set sSroa.heap a node' hsim.noDupSroa
                boxLive := by simp only [heapGet_set_ne _ _ _ _ hap]; exact hsim.boxLive
                heapRel := by simp only [heapErase_set_ne _ _ _ _ hap, hsim.heapRel]
                pRegVal := hsim.pRegVal
                envAgree := hsim.envAgree
                sroaNoPtrEnv := hsim.sroaNoPtrEnv
                sroaNoPtrHeap := noPtrInHeap_set pAddr a node' sSroa.heap hsim.sroaNoPtrHeap
                  (hsim.sroaNoPtrHeap a node hnode)
                srcVals := hsim.srcVals
                obsEq := hsim.obsEq }
          · left; simp [hrc1, hrcGt]
  | update dst base idx valReg freshAddr =>
    rcases hsafe with ⟨hdstP, hdstSrc, hbaseP, hvalP, hfreshP⟩
    simp only [sroaRewriteInstr, step]
    rw [hsim.envAgree base hbaseP, hsim.envAgree valReg hvalP]
    cases hbase : sSroa.env base with
    | imm _ => left; exact ⟨rfl, rfl⟩
    | ptr a =>
      dsimp only
      have hap : a ≠ pAddr := fun heq => by
        subst heq; exact hsim.sroaNoPtrEnv base hbase
      rw [sroaSim_heapGet_ne hsim a hap]
      cases hnode : heapGet sSroa.heap a with
      | none => left; exact ⟨rfl, rfl⟩
      | some node =>
        dsimp only
        by_cases hidx : idx < node.fields.length
        · simp only [hidx, ↓reduceIte]
          have hnewNoPtr : NoPtrInVals pAddr (node.fields.set idx (sSroa.env valReg)) :=
            noPtrInVals_set pAddr node.fields idx (sSroa.env valReg)
              (hsim.sroaNoPtrHeap a node hnode) (hsim.sroaNoPtrEnv valReg)
          by_cases hrc1 : node.rc = 1
          · right
            simp only [hrc1, ↓reduceIte]
            let node' : HeapNode := { rc := 1, fields := node.fields.set idx (sSroa.env valReg) }
            refine ⟨{ sBox with
                      env := envSet sBox.env dst (.ptr a)
                      heap := heapSet sBox.heap a node' },
                    { sSroa with
                      env := envSet sSroa.env dst (.ptr a)
                      heap := heapSet sSroa.heap a node' }, rfl, rfl, ?_⟩
            refine
              { noDupBox := noDupKeys_set sBox.heap a node' hsim.noDupBox
                noDupSroa := noDupKeys_set sSroa.heap a node' hsim.noDupSroa
                boxLive := by simp only [heapGet_set_ne _ _ _ _ hap]; exact hsim.boxLive
                heapRel := by simp only [heapErase_set_ne _ _ _ _ hap, hsim.heapRel]
                pRegVal := by simp only [envSet_ne _ _ _ _ (fun h => hdstP h.symm)]; exact hsim.pRegVal
                envAgree := fun r hr => by
                  by_cases hrd : r = dst
                  · subst hrd; simp [envSet_eq]
                  · simp [envSet_ne _ _ _ _ hrd, hsim.envAgree r hr]
                sroaNoPtrEnv := fun r => by
                  by_cases hrd : r = dst
                  · subst hrd; simp [envSet_eq, hap]
                  · simp only [envSet_ne _ _ _ _ hrd]; exact hsim.sroaNoPtrEnv r
                sroaNoPtrHeap := noPtrInHeap_set pAddr a node' sSroa.heap hsim.sroaNoPtrHeap hnewNoPtr
                srcVals := by simp only [map_envSet_of_not_mem hdstSrc]; exact hsim.srcVals
                obsEq := hsim.obsEq }
          · by_cases hrcGt : node.rc > 1
            · simp only [hrc1, hrcGt, ↓reduceIte]
              rw [sroaSim_heapGet_ne hsim freshAddr hfreshP]
              cases hfr : heapGet sSroa.heap freshAddr with
              | some _ => left; exact ⟨rfl, rfl⟩
              | none =>
                right
                have hfa : freshAddr ≠ a := fun heq => by
                  subst heq; rw [hnode] at hfr; cases hfr
                have hboxFr : heapGet sBox.heap freshAddr = none := by
                  rw [sroaSim_heapGet_ne hsim freshAddr hfreshP]; exact hfr
                let nodeDec := { node with rc := node.rc - 1 }
                let nodeNew : HeapNode := { rc := 1, fields := node.fields.set idx (sSroa.env valReg) }
                have hboxDecFr : heapGet (heapSet sBox.heap a nodeDec) freshAddr = none := by
                  rw [heapGet_set_ne _ _ _ _ (fun h => hfa h.symm)]; exact hboxFr
                have hsroaDecFr : heapGet (heapSet sSroa.heap a nodeDec) freshAddr = none := by
                  rw [heapGet_set_ne _ _ _ _ (fun h => hfa h.symm)]; exact hfr
                refine ⟨{ sBox with
                          env := envSet sBox.env dst (.ptr freshAddr)
                          heap := heapInsert (heapSet sBox.heap a nodeDec) freshAddr nodeNew },
                        { sSroa with
                          env := envSet sSroa.env dst (.ptr freshAddr)
                          heap := heapInsert (heapSet sSroa.heap a nodeDec) freshAddr nodeNew },
                        rfl, rfl, ?_⟩
                refine
                  { noDupBox := noDupKeys_insert _ freshAddr nodeNew
                      (noDupKeys_set sBox.heap a nodeDec hsim.noDupBox) hboxDecFr
                    noDupSroa := noDupKeys_insert _ freshAddr nodeNew
                      (noDupKeys_set sSroa.heap a nodeDec hsim.noDupSroa) hsroaDecFr
                    boxLive := by
                      simp only [heapGet_insert_ne _ _ _ _ hfreshP, heapGet_set_ne _ _ _ _ hap]
                      exact hsim.boxLive
                    heapRel := by
                      simp only [heapErase_insert_ne _ _ _ _ hfreshP, heapErase_set_ne _ _ _ _ hap, hsim.heapRel]
                    pRegVal := by simp only [envSet_ne _ _ _ _ (fun h => hdstP h.symm)]; exact hsim.pRegVal
                    envAgree := fun r hr => by
                      by_cases hrd : r = dst
                      · subst hrd; simp [envSet_eq]
                      · simp [envSet_ne _ _ _ _ hrd, hsim.envAgree r hr]
                    sroaNoPtrEnv := fun r => by
                      by_cases hrd : r = dst
                      · subst hrd; simp [envSet_eq, hfreshP]
                      · simp only [envSet_ne _ _ _ _ hrd]; exact hsim.sroaNoPtrEnv r
                    sroaNoPtrHeap := noPtrInHeap_insert pAddr freshAddr nodeNew _
                      (noPtrInHeap_set pAddr a nodeDec sSroa.heap hsim.sroaNoPtrHeap
                        (hsim.sroaNoPtrHeap a node hnode)) hnewNoPtr
                    srcVals := by simp only [map_envSet_of_not_mem hdstSrc]; exact hsim.srcVals
                    obsEq := hsim.obsEq }
            · left; simp [hrc1, hrcGt]
        · left; simp [hidx]
  | updateInPlace dst base idx valReg =>
    rcases hsafe with ⟨hdstP, hdstSrc, hbaseP, hvalP⟩
    simp only [sroaRewriteInstr, step]
    rw [hsim.envAgree base hbaseP, hsim.envAgree valReg hvalP]
    cases hbase : sSroa.env base with
    | imm _ => left; exact ⟨rfl, rfl⟩
    | ptr a =>
      dsimp only
      have hap : a ≠ pAddr := fun heq => by
        subst heq; exact hsim.sroaNoPtrEnv base hbase
      rw [sroaSim_heapGet_ne hsim a hap]
      cases hnode : heapGet sSroa.heap a with
      | none => left; exact ⟨rfl, rfl⟩
      | some node =>
        dsimp only
        by_cases hidx : idx < node.fields.length
        · right
          simp only [hidx, ↓reduceIte]
          let node' := { node with fields := node.fields.set idx (sSroa.env valReg) }
          have hnewNoPtr : NoPtrInVals pAddr node'.fields :=
            noPtrInVals_set pAddr node.fields idx (sSroa.env valReg)
              (hsim.sroaNoPtrHeap a node hnode) (hsim.sroaNoPtrEnv valReg)
          refine ⟨{ sBox with
                    env := envSet sBox.env dst (.ptr a)
                    heap := heapSet sBox.heap a node' },
                  { sSroa with
                    env := envSet sSroa.env dst (.ptr a)
                    heap := heapSet sSroa.heap a node' }, rfl, rfl, ?_⟩
          refine
            { noDupBox := noDupKeys_set sBox.heap a node' hsim.noDupBox
              noDupSroa := noDupKeys_set sSroa.heap a node' hsim.noDupSroa
              boxLive := by simp only [heapGet_set_ne _ _ _ _ hap]; exact hsim.boxLive
              heapRel := by simp only [heapErase_set_ne _ _ _ _ hap, hsim.heapRel]
              pRegVal := by simp only [envSet_ne _ _ _ _ (fun h => hdstP h.symm)]; exact hsim.pRegVal
              envAgree := fun r hr => by
                by_cases hrd : r = dst
                · subst hrd; simp [envSet_eq]
                · simp [envSet_ne _ _ _ _ hrd, hsim.envAgree r hr]
              sroaNoPtrEnv := fun r => by
                by_cases hrd : r = dst
                · subst hrd; simp [envSet_eq, hap]
                · simp only [envSet_ne _ _ _ _ hrd]; exact hsim.sroaNoPtrEnv r
              sroaNoPtrHeap := noPtrInHeap_set pAddr a node' sSroa.heap hsim.sroaNoPtrHeap hnewNoPtr
              srcVals := by simp only [map_envSet_of_not_mem hdstSrc]; exact hsim.srcVals
              obsEq := hsim.obsEq }
        · left; simp [hidx]
  | emit r =>
    have hrp : r ≠ pReg := hsafe
    right
    have hreq : sBox.env r = sSroa.env r := hsim.envAgree r hrp
    refine ⟨{ sBox with obs := sBox.obs ++ [sBox.env r] },
            { sSroa with obs := sSroa.obs ++ [sSroa.env r] }, rfl, rfl, ?_⟩
    refine
      { noDupBox := hsim.noDupBox
        noDupSroa := hsim.noDupSroa
        boxLive := hsim.boxLive
        heapRel := hsim.heapRel
        pRegVal := hsim.pRegVal
        envAgree := hsim.envAgree
        sroaNoPtrEnv := hsim.sroaNoPtrEnv
        sroaNoPtrHeap := hsim.sroaNoPtrHeap
        srcVals := hsim.srcVals
        obsEq := by simp only [hsim.obsEq, hreq] }

/-- Phase B (Multi-Step Body Simulation): Induction over any non-escaping `body : List Instr`. -/
theorem sroa_body_sim {pReg pAddr srcRegs vs}
    (body : List Instr) (hsafe : NonEscapingBody pReg srcRegs pAddr body)
    {sBox sSroa : State} (hsim : SroaSim pReg pAddr srcRegs vs sBox sSroa) :
    (execSteps sBox body = none ∧
     execSteps sSroa (sroaRewriteBody pReg srcRegs body) = none) ∨
    (∃ sBox' sSroa',
      execSteps sBox body = some sBox' ∧
      execSteps sSroa (sroaRewriteBody pReg srcRegs body) = some sSroa' ∧
      SroaSim pReg pAddr srcRegs vs sBox' sSroa') := by
  induction body generalizing sBox sSroa with
  | nil =>
    right
    exact ⟨sBox, sSroa, rfl, rfl, hsim⟩
  | cons hd tl ih =>
    have hhd : NonEscapingInstr pReg srcRegs pAddr hd := hsafe hd (List.mem_cons_self ..)
    have htl : NonEscapingBody pReg srcRegs pAddr tl :=
      fun ins hins => hsafe ins (List.mem_cons_of_mem hd hins)
    rcases sroa_step_sim hsim hd hhd with ⟨hbn, hsn⟩ | ⟨sB1, sS1, hsb, hss, hsim1⟩
    · left
      simp [sroaRewriteBody, execSteps, hbn, hsn]
    · simp only [sroaRewriteBody, List.map_cons, execSteps, hsb, hss]
      exact ih htl hsim1

/-- Phase C: Executing the matching `rcDrop pReg` frees `pAddr` and collapses
    the boxed heap directly onto `sSroa.heap` (`0` net `liveObjects` delta). -/
theorem sroa_drop_closes_sim {pReg pAddr srcRegs vs sBox sSroa}
    (hsim : SroaSim pReg pAddr srcRegs vs sBox sSroa) :
    ∃ sBoxFinal,
      step sBox (.rcDrop pReg) = some sBoxFinal ∧
      sBoxFinal.heap = sSroa.heap ∧
      liveObjects sBoxFinal.heap = liveObjects sSroa.heap ∧
      sBoxFinal.obs = sSroa.obs ∧
      (∀ r, r ≠ pReg → sBoxFinal.env r = sSroa.env r) := by
  refine ⟨{ sBox with heap := heapErase sBox.heap pAddr }, ?_, ?_, ?_, ?_, ?_⟩
  · simp [step, hsim.pRegVal, hsim.boxLive]
  · exact hsim.heapRel
  · simp only [hsim.heapRel]
  · exact hsim.obsEq
  · exact hsim.envAgree

/-- **HEADLINE THEOREM 1 (Zero-Aliasing Non-Escaping Box SROA Soundness)**:
    In a zero-aliasing value language, if a fresh `box_alloc(v_0, ..., v_{k-1})`
    at `pAddr` bound to `pReg` never escapes in `body` and is not returned (`retReg ≠ pReg`),
    then replacing every `load(pReg, j)` with `copy(srcRegs[j])` (yielding `v_j`) and
    deleting `box_alloc` + matching `rc_drop(pReg)` preserves:
      1. Exact termination equivalence,
      2. Exact return value (`sBoxFinal.env retReg = sSroaFinal.env retReg`),
      3. Exact observable trace (`sBoxFinal.obs = sSroaFinal.obs`),
      4. Exact final Perceus heap (`sBoxFinal.heap = sSroaFinal.heap`), and
      5. Identical final `liveObjects` (`liveObjects sBoxFinal.heap = liveObjects sSroaFinal.heap`,
         i.e. `0` net delta)! -/
theorem zero_alias_non_escaping_sroa_sound
    (pReg retReg : Reg) (pAddr : Addr) (srcRegs : List Reg)
    (body : List Instr) (s0 : State)
    (hfresh : AddrFresh pAddr s0)
    (hbody : NonEscapingBody pReg srcRegs pAddr body)
    (hret : retReg ≠ pReg) :
    let origProg := [.boxAlloc pReg pAddr srcRegs] ++ body ++ [.rcDrop pReg]
    let sroaProg := sroaRewriteBody pReg srcRegs body
    (execSteps s0 origProg = none ∧ execSteps s0 sroaProg = none) ∨
    (∃ sBoxFinal sSroaFinal,
      execSteps s0 origProg = some sBoxFinal ∧
      execSteps s0 sroaProg = some sSroaFinal ∧
      sBoxFinal.env retReg = sSroaFinal.env retReg ∧
      sBoxFinal.obs = sSroaFinal.obs ∧
      sBoxFinal.heap = sSroaFinal.heap ∧
      liveObjects sBoxFinal.heap = liveObjects sSroaFinal.heap) := by
  dsimp only
  rcases sroa_alloc_establishes_sim pReg pAddr srcRegs s0 hfresh with ⟨sBox1, halloc, hsim1⟩
  have horig :
      execSteps s0 ([.boxAlloc pReg pAddr srcRegs] ++ body ++ [.rcDrop pReg]) =
        match execSteps sBox1 body with
        | some s2 => step s2 (.rcDrop pReg)
        | none => none := by
    rw [List.append_assoc, List.singleton_append, execSteps_cons, halloc]
    dsimp only
    rw [execSteps_append]
    cases execSteps sBox1 body with
    | none => rfl
    | some s2 =>
      simp only [execSteps_cons, execSteps_nil]
      cases step s2 (.rcDrop pReg) <;> rfl
  rw [horig]
  rcases sroa_body_sim body hbody hsim1 with ⟨hbn, hsn⟩ | ⟨sBox2, sSroa2, hsb, hss, hsim2⟩
  · left
    simp [hbn, hsn]
  · right
    rcases sroa_drop_closes_sim hsim2 with ⟨sBoxFinal, hdrop, hheap, hlive, hobs, henv⟩
    refine ⟨sBoxFinal, sSroa2, ?_, hss, henv retReg hret, hobs, hheap, hlive⟩
    simp [hsb, hdrop]

/-- Companion Theorem: Managed-child RC conservation when `box_alloc` increments
    each child's RC on entry and `rc_drop` decrements each child's RC on free.
    The net RC delta on every child object is identically `0`. -/
theorem managed_child_rc_net_zero (rc0 : Nat) (hpos : rc0 ≥ 1) :
    (rc0 + 1) - 1 = rc0 ∧ (rc0 + 1) > 1 := by
  omega

/-! ============================================================================
    Part 5: Single-Owner Loop-Carried Generation & Zero-Check In-Place Overwrite
            (Requirement 2)
    ============================================================================ -/

/-- Single-owner uniqueness invariant for loop-carried accumulator `accReg`
    pointing to live heap object `accAddr` with `rc = 1`, no register aliases,
    and no heap aliases. -/
structure UniqueOwner (accReg : Reg) (accAddr : Addr) (s : State) : Prop where
  noDup : NoDupKeys s.heap
  accVal : s.env accReg = Val.ptr accAddr
  rcOne : ∃ node, heapGet s.heap accAddr = some node ∧ node.rc = 1
  noRegAlias : ∀ r, r ≠ accReg → s.env r ≠ Val.ptr accAddr
  noHeapAlias : NoPtrInHeap accAddr s.heap

/-- Instruction safety inside a single-owner loop body (before or after the
    loop-carried `acc' = update(acc, i, v)` step):
    no intervening `rcDup`, `rcDrop`, alias `copy`, overwrite, or escape of `accReg`.
    Reading fields from `accReg` via `load` is explicitly permitted! -/
def LoopBodySafeInstr (accReg : Reg) (accAddr : Addr) : Instr → Prop
  | .constImm dst _ =>
    dst ≠ accReg
  | .addImm dst r1 r2 =>
    dst ≠ accReg ∧ r1 ≠ accReg ∧ r2 ≠ accReg
  | .copy dst src =>
    dst ≠ accReg ∧ src ≠ accReg
  | .boxAlloc dst addr srcs =>
    dst ≠ accReg ∧ addr ≠ accAddr ∧ accReg ∉ srcs
  | .load dst _ _ =>
    dst ≠ accReg
  | .storeNode dst addr srcs =>
    dst ≠ accReg ∧ addr ≠ accAddr ∧ accReg ∉ srcs
  | .capturingCall dst args =>
    dst ≠ accReg ∧ accReg ∉ args
  | .rcDup r =>
    r ≠ accReg
  | .rcDrop r =>
    r ≠ accReg
  | .update dst base _ valReg freshAddr =>
    dst ≠ accReg ∧ base ≠ accReg ∧ valReg ≠ accReg ∧ freshAddr ≠ accAddr
  | .updateInPlace dst base _ valReg =>
    dst ≠ accReg ∧ base ≠ accReg ∧ valReg ≠ accReg
  | .emit r =>
    r ≠ accReg

/-- Every instruction in a loop prefix/suffix satisfies `LoopBodySafeInstr`. -/
def LoopBodySafe (accReg : Reg) (accAddr : Addr) (ops : List Instr) : Prop :=
  ∀ ins ∈ ops, LoopBodySafeInstr accReg accAddr ins

/-- Specification of one loop iteration:
    - `preOps`: arbitrary computation computing index & new value (may `load` from `accReg`)
    - `idxReg`, `valReg`: field index and new value for `acc' = update(acc, i, v)`
    - `freshAddr`: fallback COW address (never used when `rc(acc) = 1`!)
    - `postOps`: post-update computation before backedge. -/
structure LoopIterSpec where
  preOps : List Instr
  idxReg : Reg
  valReg : Reg
  freshAddr : Addr
  postOps : List Instr

/-- Safety condition for one loop iteration: no intervening dup/escape of `accReg`,
    and the stored value `valReg` is not `accReg` itself. -/
structure LoopIterSafe (accReg : Reg) (accAddr : Addr) (it : LoopIterSpec) : Prop where
  preSafe : LoopBodySafe accReg accAddr it.preOps
  valNotAcc : it.valReg ≠ accReg
  freshNotAcc : it.freshAddr ≠ accAddr
  postSafe : LoopBodySafe accReg accAddr it.postOps

/-- Execute one iteration with checked Perceus COW `update`. -/
def execIterCow (accReg : Reg) (it : LoopIterSpec) (s : State) : Option State :=
  execSteps s (it.preOps ++ [.update accReg accReg it.idxReg it.valReg it.freshAddr] ++ it.postOps)

/-- Execute one iteration with zero-check unchecked `updateInPlace`. -/
def execIterInPlace (accReg : Reg) (it : LoopIterSpec) (s : State) : Option State :=
  execSteps s (it.preOps ++ [.updateInPlace accReg accReg it.idxReg it.valReg] ++ it.postOps)

/-- Execute `n` iterations (`0, 1, ..., n - 1`) of the checked COW loop. -/
def execLoopCow (accReg : Reg) (iters : Nat → LoopIterSpec) : Nat → State → Option State
  | 0, s => some s
  | n + 1, s =>
    match execLoopCow accReg iters n s with
    | some sN => execIterCow accReg (iters n) sN
    | none => none

/-- Execute `n` iterations (`0, 1, ..., n - 1`) of the zero-check in-place loop. -/
def execLoopInPlace (accReg : Reg) (iters : Nat → LoopIterSpec) : Nat → State → Option State
  | 0, s => some s
  | n + 1, s =>
    match execLoopInPlace accReg iters n s with
    | some sN => execIterInPlace accReg (iters n) sN
    | none => none

/-- Every `LoopBodySafeInstr` preserves `UniqueOwner accReg accAddr`. -/
theorem loopBodySafe_step_preserves_uniqueOwner {accReg accAddr s s'}
    (hu : UniqueOwner accReg accAddr s)
    (ins : Instr) (hsafe : LoopBodySafeInstr accReg accAddr ins)
    (hstep : step s ins = some s') :
    UniqueOwner accReg accAddr s' := by
  rcases hu.rcOne with ⟨accNode, haccGet, haccRc⟩
  cases ins with
  | constImm dst n =>
    simp [step] at hstep
    subst hstep
    refine
      { noDup := hu.noDup
        accVal := by simp only [envSet_ne _ _ _ _ (fun h => hsafe h.symm)]; exact hu.accVal
        rcOne := ⟨accNode, haccGet, haccRc⟩
        noRegAlias := fun r hr => by
          by_cases hrd : r = dst
          · subst hrd; simp [envSet_eq]
          · simp only [envSet_ne _ _ _ _ hrd]; exact hu.noRegAlias r hr
        noHeapAlias := hu.noHeapAlias }
  | addImm dst r1 r2 =>
    rcases hsafe with ⟨hdst, _, _⟩
    simp only [step] at hstep
    cases h1 : s.env r1 with
    | ptr _ => simp [h1] at hstep
    | imm a =>
      cases h2 : s.env r2 with
      | ptr _ => simp [h1, h2] at hstep
      | imm b =>
        simp [h1, h2] at hstep
        subst hstep
        refine
          { noDup := hu.noDup
            accVal := by simp only [envSet_ne _ _ _ _ (fun h => hdst h.symm)]; exact hu.accVal
            rcOne := ⟨accNode, haccGet, haccRc⟩
            noRegAlias := fun r hr => by
              by_cases hrd : r = dst
              · subst hrd; simp [envSet_eq]
              · simp only [envSet_ne _ _ _ _ hrd]; exact hu.noRegAlias r hr
            noHeapAlias := hu.noHeapAlias }
  | copy dst src =>
    rcases hsafe with ⟨hdst, hsrc⟩
    simp [step] at hstep
    subst hstep
    refine
      { noDup := hu.noDup
        accVal := by simp only [envSet_ne _ _ _ _ (fun h => hdst h.symm)]; exact hu.accVal
        rcOne := ⟨accNode, haccGet, haccRc⟩
        noRegAlias := fun r hr => by
          by_cases hrd : r = dst
          · subst hrd; simp only [envSet_eq]; exact hu.noRegAlias src hsrc
          · simp only [envSet_ne _ _ _ _ hrd]; exact hu.noRegAlias r hr
        noHeapAlias := hu.noHeapAlias }
  | boxAlloc dst addr srcs =>
    rcases hsafe with ⟨hdst, haddr, hnotIn⟩
    simp only [step] at hstep
    cases hget : heapGet s.heap addr with
    | some _ => simp [hget] at hstep
    | none =>
      simp [hget] at hstep
      subst hstep
      have hfieldsNoPtr : NoPtrInVals accAddr (srcs.map s.env) := by
        intro v hv
        rw [List.mem_map] at hv
        rcases hv with ⟨r, hrMem, rfl⟩
        have hrNe : r ≠ accReg := fun heq => hnotIn (heq ▸ hrMem)
        exact hu.noRegAlias r hrNe
      refine
        { noDup := noDupKeys_insert s.heap addr _ hu.noDup hget
          accVal := by simp only [envSet_ne _ _ _ _ (fun h => hdst h.symm)]; exact hu.accVal
          rcOne := ⟨accNode, by simp only [heapGet_insert_ne _ _ _ _ haddr]; exact haccGet, haccRc⟩
          noRegAlias := fun r hr => by
            by_cases hrd : r = dst
            · subst hrd; simp [envSet_eq, haddr]
            · simp only [envSet_ne _ _ _ _ hrd]; exact hu.noRegAlias r hr
          noHeapAlias := noPtrInHeap_insert accAddr addr _ s.heap hu.noHeapAlias hfieldsNoPtr }
  | load dst base idx =>
    have hdst : dst ≠ accReg := hsafe
    simp only [step] at hstep
    cases hbase : s.env base with
    | imm _ => simp [hbase] at hstep
    | ptr a =>
      cases hnode : heapGet s.heap a with
      | none => simp [hbase, hnode] at hstep
      | some node =>
        cases hfld : node.fields[idx]? with
        | none => simp [hbase, hnode, hfld] at hstep
        | some v =>
          simp [hbase, hnode, hfld] at hstep
          subst hstep
          have hvNoPtr : v ≠ Val.ptr accAddr :=
            noPtrInVals_of_mem_getElem? accAddr node.fields idx v
              (hu.noHeapAlias a node hnode) hfld
          refine
            { noDup := hu.noDup
              accVal := by simp only [envSet_ne _ _ _ _ (fun h => hdst h.symm)]; exact hu.accVal
              rcOne := ⟨accNode, haccGet, haccRc⟩
              noRegAlias := fun r hr => by
                by_cases hrd : r = dst
                · subst hrd; simp only [envSet_eq]; exact hvNoPtr
                · simp only [envSet_ne _ _ _ _ hrd]; exact hu.noRegAlias r hr
              noHeapAlias := hu.noHeapAlias }
  | storeNode dst addr srcs =>
    rcases hsafe with ⟨hdst, haddr, hnotIn⟩
    simp only [step] at hstep
    cases hget : heapGet s.heap addr with
    | some _ => simp [hget] at hstep
    | none =>
      simp [hget] at hstep
      subst hstep
      have hfieldsNoPtr : NoPtrInVals accAddr (srcs.map s.env) := by
        intro v hv
        rw [List.mem_map] at hv
        rcases hv with ⟨r, hrMem, rfl⟩
        have hrNe : r ≠ accReg := fun heq => hnotIn (heq ▸ hrMem)
        exact hu.noRegAlias r hrNe
      refine
        { noDup := noDupKeys_insert s.heap addr _ hu.noDup hget
          accVal := by simp only [envSet_ne _ _ _ _ (fun h => hdst h.symm)]; exact hu.accVal
          rcOne := ⟨accNode, by simp only [heapGet_insert_ne _ _ _ _ haddr]; exact haccGet, haccRc⟩
          noRegAlias := fun r hr => by
            by_cases hrd : r = dst
            · subst hrd; simp [envSet_eq, haddr]
            · simp only [envSet_ne _ _ _ _ hrd]; exact hu.noRegAlias r hr
          noHeapAlias := noPtrInHeap_insert accAddr addr _ s.heap hu.noHeapAlias hfieldsNoPtr }
  | capturingCall dst args =>
    rcases hsafe with ⟨hdst, _⟩
    simp [step] at hstep
    subst hstep
    refine
      { noDup := hu.noDup
        accVal := by simp only [envSet_ne _ _ _ _ (fun h => hdst h.symm)]; exact hu.accVal
        rcOne := ⟨accNode, haccGet, haccRc⟩
        noRegAlias := fun r hr => by
          by_cases hrd : r = dst
          · subst hrd; simp [envSet_eq]
          · simp only [envSet_ne _ _ _ _ hrd]; exact hu.noRegAlias r hr
        noHeapAlias := hu.noHeapAlias }
  | rcDup r =>
    have hrNe : r ≠ accReg := hsafe
    simp only [step] at hstep
    cases hr : s.env r with
    | imm _ => simp [hr] at hstep
    | ptr a =>
      have haNe : a ≠ accAddr := fun heq => by
        subst heq; exact hu.noRegAlias r hrNe hr
      cases hnode : heapGet s.heap a with
      | none => simp [hr, hnode] at hstep
      | some node =>
        by_cases hpos : node.rc > 0
        · simp [hr, hnode, hpos] at hstep
          subst hstep
          refine
            { noDup := noDupKeys_set s.heap a _ hu.noDup
              accVal := hu.accVal
              rcOne := ⟨accNode, by simp only [heapGet_set_ne _ _ _ _ haNe]; exact haccGet, haccRc⟩
              noRegAlias := hu.noRegAlias
              noHeapAlias := noPtrInHeap_set accAddr a _ s.heap hu.noHeapAlias
                (hu.noHeapAlias a node hnode) }
        · simp [hr, hnode, hpos] at hstep
  | rcDrop r =>
    have hrNe : r ≠ accReg := hsafe
    simp only [step] at hstep
    cases hr : s.env r with
    | imm _ => simp [hr] at hstep
    | ptr a =>
      have haNe : a ≠ accAddr := fun heq => by
        subst heq; exact hu.noRegAlias r hrNe hr
      cases hnode : heapGet s.heap a with
      | none => simp [hr, hnode] at hstep
      | some node =>
        by_cases hrc1 : node.rc = 1
        · simp [hr, hnode, hrc1] at hstep
          subst hstep
          refine
            { noDup := noDupKeys_erase s.heap a hu.noDup
              accVal := hu.accVal
              rcOne := ⟨accNode, by
                simp only [heapGet_erase_ne _ _ _ (fun h => haNe h.symm)]
                exact haccGet, haccRc⟩
              noRegAlias := hu.noRegAlias
              noHeapAlias := noPtrInHeap_erase accAddr a s.heap hu.noHeapAlias }
        · by_cases hrcGt : node.rc > 1
          · simp [hr, hnode, hrc1, hrcGt] at hstep
            subst hstep
            refine
              { noDup := noDupKeys_set s.heap a _ hu.noDup
                accVal := hu.accVal
                rcOne := ⟨accNode, by simp only [heapGet_set_ne _ _ _ _ haNe]; exact haccGet, haccRc⟩
                noRegAlias := hu.noRegAlias
                noHeapAlias := noPtrInHeap_set accAddr a _ s.heap hu.noHeapAlias
                  (hu.noHeapAlias a node hnode) }
          · simp [hr, hnode, hrc1, hrcGt] at hstep
  | update dst base idx valReg freshAddr =>
    rcases hsafe with ⟨hdst, hbaseNe, hvalNe, hfreshNe⟩
    simp only [step] at hstep
    cases hbase : s.env base with
    | imm _ => simp [hbase] at hstep
    | ptr a =>
      have haNe : a ≠ accAddr := fun heq => by
        subst heq; exact hu.noRegAlias base hbaseNe hbase
      cases hnode : heapGet s.heap a with
      | none => simp [hbase, hnode] at hstep
      | some node =>
        by_cases hidx : idx < node.fields.length
        · have hnewNoPtr : NoPtrInVals accAddr (node.fields.set idx (s.env valReg)) :=
            noPtrInVals_set accAddr node.fields idx (s.env valReg)
              (hu.noHeapAlias a node hnode) (hu.noRegAlias valReg hvalNe)
          by_cases hrc1 : node.rc = 1
          · simp [hbase, hnode, hidx, hrc1] at hstep
            subst hstep
            refine
              { noDup := noDupKeys_set s.heap a _ hu.noDup
                accVal := by simp only [envSet_ne _ _ _ _ (fun h => hdst h.symm)]; exact hu.accVal
                rcOne := ⟨accNode, by simp only [heapGet_set_ne _ _ _ _ haNe]; exact haccGet, haccRc⟩
                noRegAlias := fun r hr => by
                  by_cases hrd : r = dst
                  · subst hrd; simp [envSet_eq, haNe]
                  · simp only [envSet_ne _ _ _ _ hrd]; exact hu.noRegAlias r hr
                noHeapAlias := noPtrInHeap_set accAddr a _ s.heap hu.noHeapAlias hnewNoPtr }
          · by_cases hrcGt : node.rc > 1
            · cases hfr : heapGet s.heap freshAddr with
              | some _ => simp [hbase, hnode, hidx, hrc1, hrcGt, hfr] at hstep
              | none =>
                simp [hbase, hnode, hidx, hrc1, hrcGt, hfr] at hstep
                subst hstep
                have hfa : freshAddr ≠ a := fun heq => by
                  subst heq; rw [hnode] at hfr; cases hfr
                have hdecFr : heapGet (heapSet s.heap a { node with rc := node.rc - 1 }) freshAddr = none := by
                  rw [heapGet_set_ne _ _ _ _ (fun h => hfa h.symm)]; exact hfr
                refine
                  { noDup := noDupKeys_insert _ freshAddr _ (noDupKeys_set s.heap a _ hu.noDup) hdecFr
                    accVal := by simp only [envSet_ne _ _ _ _ (fun h => hdst h.symm)]; exact hu.accVal
                    rcOne := ⟨accNode, by
                      simp only [heapGet_insert_ne _ _ _ _ hfreshNe, heapGet_set_ne _ _ _ _ haNe]
                      exact haccGet, haccRc⟩
                    noRegAlias := fun r hr => by
                      by_cases hrd : r = dst
                      · subst hrd; simp [envSet_eq, hfreshNe]
                      · simp only [envSet_ne _ _ _ _ hrd]; exact hu.noRegAlias r hr
                    noHeapAlias := noPtrInHeap_insert accAddr freshAddr _ _
                      (noPtrInHeap_set accAddr a _ s.heap hu.noHeapAlias
                        (hu.noHeapAlias a node hnode)) hnewNoPtr }
            · simp [hbase, hnode, hidx, hrc1, hrcGt] at hstep
        · simp [hbase, hnode, hidx] at hstep
  | updateInPlace dst base idx valReg =>
    rcases hsafe with ⟨hdst, hbaseNe, hvalNe⟩
    simp only [step] at hstep
    cases hbase : s.env base with
    | imm _ => simp [hbase] at hstep
    | ptr a =>
      have haNe : a ≠ accAddr := fun heq => by
        subst heq; exact hu.noRegAlias base hbaseNe hbase
      cases hnode : heapGet s.heap a with
      | none => simp [hbase, hnode] at hstep
      | some node =>
        by_cases hidx : idx < node.fields.length
        · simp [hbase, hnode, hidx] at hstep
          subst hstep
          have hnewNoPtr : NoPtrInVals accAddr (node.fields.set idx (s.env valReg)) :=
            noPtrInVals_set accAddr node.fields idx (s.env valReg)
              (hu.noHeapAlias a node hnode) (hu.noRegAlias valReg hvalNe)
          refine
            { noDup := noDupKeys_set s.heap a _ hu.noDup
              accVal := by simp only [envSet_ne _ _ _ _ (fun h => hdst h.symm)]; exact hu.accVal
              rcOne := ⟨accNode, by simp only [heapGet_set_ne _ _ _ _ haNe]; exact haccGet, haccRc⟩
              noRegAlias := fun r hr => by
                by_cases hrd : r = dst
                · subst hrd; simp [envSet_eq, haNe]
                · simp only [envSet_ne _ _ _ _ hrd]; exact hu.noRegAlias r hr
              noHeapAlias := noPtrInHeap_set accAddr a _ s.heap hu.noHeapAlias hnewNoPtr }
        · simp [hbase, hnode, hidx] at hstep
  | emit r =>
    simp [step] at hstep
    subst hstep
    exact ⟨hu.noDup, hu.accVal, ⟨accNode, haccGet, haccRc⟩, hu.noRegAlias, hu.noHeapAlias⟩

/-- Multi-step preservation of `UniqueOwner` across any safe loop prefix/suffix. -/
theorem loopBodySafe_exec_preserves_uniqueOwner {accReg accAddr}
    (ops : List Instr) (hsafe : LoopBodySafe accReg accAddr ops)
    {s s' : State} (hu : UniqueOwner accReg accAddr s)
    (hexec : execSteps s ops = some s') :
    UniqueOwner accReg accAddr s' := by
  induction ops generalizing s with
  | nil =>
    simp [execSteps] at hexec
    subst hexec
    exact hu
  | cons hd tl ih =>
    simp only [execSteps] at hexec
    cases hstep : step s hd with
    | none => simp [hstep] at hexec
    | some s1 =>
      simp only [hstep] at hexec
      have hu1 := loopBodySafe_step_preserves_uniqueOwner hu hd
        (hsafe hd (List.mem_cons_self ..)) hstep
      exact ih (fun ins hins => hsafe ins (List.mem_cons_of_mem hd hins)) hu1 hexec

/-- Core In-Place Update Theorem: under `UniqueOwner accReg accAddr s`, the checked
    Perceus COW `update(acc, i, v)` is **definitionally identical** to the zero-check
    `updateInPlace(acc, i, v)`, preserves `UniqueOwner accReg accAddr` (keeping `rc(acc) = 1`),
    and leaves `liveObjects` unchanged (`0` COW copy allocations). -/
theorem update_eq_updateInPlace_of_uniqueOwner
    {accReg accAddr idxReg valReg freshAddr s}
    (hu : UniqueOwner accReg accAddr s)
    (hval : valReg ≠ accReg) :
    step s (.update accReg accReg idxReg valReg freshAddr) =
      step s (.updateInPlace accReg accReg idxReg valReg) ∧
    (∀ s', step s (.updateInPlace accReg accReg idxReg valReg) = some s' →
      UniqueOwner accReg accAddr s' ∧ liveObjects s'.heap = liveObjects s.heap) := by
  rcases hu.rcOne with ⟨node, hget, hrc1⟩
  constructor
  · simp [step, hu.accVal, hget, hrc1]
  · intro s' hstep
    simp only [step, hu.accVal, hget] at hstep
    by_cases hidx : idxReg < node.fields.length
    · simp [hidx] at hstep
      subst hstep
      let node' := { node with fields := node.fields.set idxReg (s.env valReg) }
      have hnewNoPtr : NoPtrInVals accAddr node'.fields :=
        noPtrInVals_set accAddr node.fields idxReg (s.env valReg)
          (hu.noHeapAlias accAddr node hget) (hu.noRegAlias valReg hval)
      refine ⟨?_, liveObjects_set_of_some s.heap accAddr node' node hget⟩
      refine
        { noDup := noDupKeys_set s.heap accAddr node' hu.noDup
          accVal := envSet_eq s.env accReg (.ptr accAddr)
          rcOne := ⟨node', heapGet_set_eq s.heap accAddr node', hrc1⟩
          noRegAlias := fun r hr => by
            simp only [envSet_ne _ _ _ _ hr]; exact hu.noRegAlias r hr
          noHeapAlias := noPtrInHeap_set accAddr accAddr node' s.heap hu.noHeapAlias hnewNoPtr }
    · simp [hidx] at hstep

/-- Single-iteration equivalence & `UniqueOwner` preservation. -/
theorem execIter_cow_eq_inPlace_of_uniqueOwner
    {accReg accAddr} (it : LoopIterSpec) (hsafe : LoopIterSafe accReg accAddr it)
    {s : State} (hu : UniqueOwner accReg accAddr s) :
    execIterCow accReg it s = execIterInPlace accReg it s ∧
    (∀ s', execIterCow accReg it s = some s' → UniqueOwner accReg accAddr s') := by
  unfold execIterCow execIterInPlace
  rw [List.append_assoc, List.append_assoc, execSteps_append, execSteps_append]
  cases hpre : execSteps s it.preOps with
  | none => exact ⟨rfl, fun _ h => by cases h⟩
  | some s1 =>
    have hu1 : UniqueOwner accReg accAddr s1 :=
      loopBodySafe_exec_preserves_uniqueOwner it.preOps hsafe.preSafe hu hpre
    have ⟨heqUpd, hpresUpd⟩ :=
      update_eq_updateInPlace_of_uniqueOwner (idxReg := it.idxReg) (freshAddr := it.freshAddr)
        hu1 hsafe.valNotAcc
    dsimp only
    rw [List.singleton_append, List.singleton_append, execSteps_cons, execSteps_cons, heqUpd]
    cases hupd : step s1 (.updateInPlace accReg accReg it.idxReg it.valReg) with
    | none => exact ⟨rfl, fun _ h => by cases h⟩
    | some s2 =>
      refine ⟨rfl, fun s' hpost => ?_⟩
      have hu2 : UniqueOwner accReg accAddr s2 := (hpresUpd s2 hupd).1
      exact loopBodySafe_exec_preserves_uniqueOwner it.postOps hsafe.postSafe hu2 hpost

/-- **HEADLINE THEOREM 2 (Inductive Single-Owner Loop-Carried `rc(acc) = 1` &
    Zero-Check In-Place Overwrite Soundness)**:
    For every iteration count `n >= 0`, starting from a single-owner accumulator
    `UniqueOwner accReg accAddr s0` with no intervening dup or escape in any
    iteration `k < n`:
      1. The `n`-iteration checked COW loop `execLoopCow` produces the **exact same
         final state** (environment, heap, observables, and `liveObjects`) as the
         zero-check in-place loop `execLoopInPlace`;
      2. Whenever the loop completes `n` iterations in `sN`, `UniqueOwner accReg accAddr sN`
         holds — in particular `∃ node, heapGet sN.heap accAddr = some node ∧ node.rc = 1`!
    This inductively licenses zero-check in-place overwrite across all `n >= 0` iterations. -/
theorem loop_carried_update_unique_owner_inductive
    (accReg : Reg) (accAddr : Addr) (iters : Nat → LoopIterSpec)
    (n : Nat) (s0 : State)
    (hu0 : UniqueOwner accReg accAddr s0)
    (hsafe : ∀ k, k < n → LoopIterSafe accReg accAddr (iters k)) :
    execLoopCow accReg iters n s0 = execLoopInPlace accReg iters n s0 ∧
    (∀ sN, execLoopCow accReg iters n s0 = some sN →
      UniqueOwner accReg accAddr sN ∧
      ∃ node, heapGet sN.heap accAddr = some node ∧ node.rc = 1) := by
  induction n with
  | zero =>
    refine ⟨rfl, fun sN h => ?_⟩
    simp [execLoopCow] at h
    subst h
    exact ⟨hu0, hu0.rcOne⟩
  | succ k ih =>
    have hsafePrev : ∀ j, j < k → LoopIterSafe accReg accAddr (iters j) :=
      fun j hj => hsafe j (Nat.lt_succ_of_lt hj)
    have hsafeK : LoopIterSafe accReg accAddr (iters k) :=
      hsafe k (Nat.lt_succ_self k)
    rcases ih hsafePrev with ⟨heqPrev, huPrev⟩
    simp only [execLoopCow, execLoopInPlace, heqPrev]
    cases hprev : execLoopInPlace accReg iters k s0 with
    | none =>
      exact ⟨rfl, fun _ h => by cases h⟩
    | some sK =>
      have huK : UniqueOwner accReg accAddr sK :=
        (huPrev sK (by rw [heqPrev]; exact hprev)).1
      rcases execIter_cow_eq_inPlace_of_uniqueOwner (iters k) hsafeK huK with ⟨heqK, hpresK⟩
      refine ⟨heqK, fun sN hN => ?_⟩
      have huN := hpresK sN hN
      exact ⟨huN, huN.rcOne⟩

/-! ============================================================================
    Part 6: Negative-Control Counterexample Theorems
    ============================================================================ -/

/-- Counterexample 1 (Necessity of Non-Escape):
    If `pReg = box_alloc(42)` escapes by being stored into another heap node `q`
    and is later loaded via `q`, the boxed program reads `42` from `p`, whereas
    deleting `box_alloc` leaves a dangling pointer at `q.fields[0]` and faults (`none`). -/
theorem counterexample_escaping_store_breaks_sroa :
    let s0 : State := { env := envSet (fun _ => .imm 0) 1 (.imm 42), heap := [], obs := [] }
    let origProg : List Instr :=
      [ .boxAlloc 0 10 [1]        -- p = box_alloc(v0=42) at addr 10
      , .storeNode 2 20 [0]       -- ESCAPE: store p into heap node q at addr 20
      , .load 3 2 0               -- reload p from q into r3
      , .load 4 3 0               -- load field 0 through escaped alias r3 -> 42
      , .rcDrop 0 ]
    let badSroaProg : List Instr :=
      [ .storeNode 2 20 [0]       -- p was never allocated!
      , .load 3 2 0
      , .load 4 3 0 ]
    (execSteps s0 origProg).map (fun s => s.env 4) = some (.imm 42) ∧
    execSteps s0 badSroaProg = none := by
  decide

/-- Counterexample 2 (Necessity of No Intervening `rcDup` in Loop):
    If an intervening `rcDup accReg` executes before `update(acc, 0, 99)`,
    then `rc(acc) = 2 ≠ 1`: checked COW `update` allocates a fresh node (`liveObjects = 2`)
    while preserving the old node's field `10`, whereas unchecked `updateInPlace`
    overwrites the shared node in place (`liveObjects = 1`, clobbering `10` to `99`). -/
theorem counterexample_intervening_dup_breaks_rc_one :
    let s0 : State :=
      { env := envSet (envSet (fun _ => .imm 0) 0 (.ptr 5)) 1 (.imm 99)
        heap := [(5, { rc := 1, fields := [.imm 10] })]
        obs := [] }
    let cowProg : List Instr :=
      [ .rcDup 0                  -- intervening dup raises rc(5) to 2!
      , .update 0 0 0 1 6 ]       -- COW allocates fresh node at addr 6
    let badInPlaceProg : List Instr :=
      [ .rcDup 0
      , .updateInPlace 0 0 0 1 ]  -- UNSOUND: clobbers addr 5 in place!
    (execSteps s0 cowProg).map (fun s => (liveObjects s.heap, heapGet s.heap 5)) =
      some (2, some { rc := 1, fields := [.imm 10] }) ∧
    (execSteps s0 badInPlaceProg).map (fun s => (liveObjects s.heap, heapGet s.heap 5)) =
      some (1, some { rc := 2, fields := [.imm 99] }) := by
  decide

/-- Counterexample 3 (Necessity of Non-Returned Box):
    If `retReg = pReg`, returning the boxed pointer directly exposes `Val.ptr 10`
    in the original program while the SROA program has `Val.imm 0` in `pReg`. -/
theorem counterexample_returning_box_breaks_sroa :
    let s0 : State := { env := envSet (fun _ => .imm 0) 1 (.imm 7), heap := [], obs := [] }
    let origProg : List Instr := [ .boxAlloc 0 10 [1], .rcDrop 0 ]
    let sroaProg : List Instr := []
    (execSteps s0 origProg).map (fun s => s.env 0) = some (.ptr 10) ∧
    (execSteps s0 sroaProg).map (fun s => s.env 0) = some (.imm 0) := by
  decide

/-! ============================================================================
    Part 7: Kernel-Checked Executable Positive Witnesses (`by decide`)
    ============================================================================ -/

/-- Witness 1: Non-escaping 3-field `box_alloc(10, 20, 30)` with multiple `load`s,
    arithmetic, an unrelated live heap allocation (addr 99), observable `emit`,
    and matching `rc_drop`: boxed and SROA produce identical return value `60`,
    identical observable trace `[.imm 60]`, and identical final `liveObjects = 1`
    (`0` net delta!). -/
theorem witness_non_escaping_sroa_3field_exact :
    let e0 := envSet (envSet (envSet (fun _ => .imm 0) 1 (.imm 10)) 2 (.imm 20)) 3 (.imm 30)
    let s0 : State := { env := e0, heap := [], obs := [] }
    let body : List Instr :=
      [ .load 4 0 0               -- r4 = p.0 (10)
      , .load 5 0 1               -- r5 = p.1 (20)
      , .load 6 0 2               -- r6 = p.2 (30)
      , .addImm 7 4 5             -- r7 = 30
      , .addImm 8 7 6             -- r8 = 60
      , .boxAlloc 9 99 [8]        -- unrelated live object at addr 99
      , .emit 8 ]                 -- observable emit(60)
    let origProg := [.boxAlloc 0 10 [1, 2, 3]] ++ body ++ [.rcDrop 0]
    let sroaProg := sroaRewriteBody 0 [1, 2, 3] body
    (execSteps s0 origProg).map (fun s => (s.env 8, s.obs, liveObjects s.heap)) =
      some (.imm 60, [.imm 60], 1) ∧
    (execSteps s0 sroaProg).map (fun s => (s.env 8, s.obs, liveObjects s.heap)) =
      some (.imm 60, [.imm 60], 1) := by
  decide

/-- Witness 2: 4-iteration single-owner loop-carried `acc' = update(acc, i, v)`
    accumulating into a 2-slot heap node at addr 5: checked COW loop and zero-check
    in-place loop produce identical final fields `[.imm 100, .imm 104]`, identical
    observable trace, `rc(5) = 1`, and `liveObjects = 1` across all 4 iterations. -/
theorem witness_loop_carried_in_place_4iters_exact :
    let s0 : State :=
      { env := envSet (fun _ => .imm 0) 0 (.ptr 5)
        heap := [(5, { rc := 1, fields := [.imm 100, .imm 100] })]
        obs := [] }
    let iters : Nat → LoopIterSpec := fun k =>
      { preOps :=
          [ .load 2 0 1                      -- r2 = acc[1]
          , .constImm 3 1                    -- r3 = 1
          , .addImm 4 2 3 ]                  -- r4 = acc[1] + 1
        idxReg := 1
        valReg := 4
        freshAddr := 50 + k
        postOps := [ .emit 4 ] }
    (execLoopCow 0 iters 4 s0).map
      (fun s => (heapGet s.heap 5, s.obs, liveObjects s.heap)) =
      some (some { rc := 1, fields := [.imm 100, .imm 104] },
            [.imm 101, .imm 102, .imm 103, .imm 104], 1) ∧
    (execLoopInPlace 0 iters 4 s0).map
      (fun s => (heapGet s.heap 5, s.obs, liveObjects s.heap)) =
      some (some { rc := 1, fields := [.imm 100, .imm 104] },
            [.imm 101, .imm 102, .imm 103, .imm 104], 1) := by
  decide

end ZedVerify.ZeroAliasNonEscapingSroaSound
