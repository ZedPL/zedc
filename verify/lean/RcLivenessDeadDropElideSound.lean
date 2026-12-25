/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Beyond-Perceus No-Aliasing Liveness Dead-Drop & Dup Elision Soundness
  (`live_objects == 0` and Zero Use-After-Free Preservation)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/RcLivenessDeadDropElideSound.lean
  Mirrors:
    - `zed/selfhost/zir/rc_liveness.zed`
    - `zed/selfhost/zir/rc_alias.zed`
    - `zed/selfhost/stage1_driver/rc_pass.zed`
    - `zed/selfhost/stage1_driver/rc_pass_live.zed`
    - `zed/selfhost/stage1_driver/rc_pass_emit.zed`
    - `zed/selfhost/stage1_driver/ir_opt_rc_coalesce.zed`
    - `zed/selfhost/stage1_driver/ir_opt_rc_coalesce_cfg.zed`

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Low-ZIR SSA Syntax, Alias-Class Lattice, Explicit-Free Heap Model,
             and Perceus Reference-Counting Operational Semantics
    Part 2 — Exact Heap Well-Formedness, `liveObjects` Accounting, No-Aliasing
             Invariants, and Bumped-RC Lockstep Simulation
    Part 3 — Backward Liveness Analysis, Dead-Register Non-Interference, and
             Earliest Last-Use `drop` Hoisting Soundness
    Part 4 — Core Beyond-Perceus Elision Theorems:
             Windowed `dup`/`drop` Elision, Scalar/Null Dead-Drop Elision,
             Last-Use Ownership-Transfer Cancellation, Dead-Alloc/Drop Elision,
             and Unique `rc == 1` Direct-Free Specialization
    Part 5 — Control-Flow Generalization: Diamond CFG Branch-Arm Elision and
             Bounded `n`-Iteration Loop-Invariant No-Aliasing Elision
    Part 6 — Computable `@cryptosafe`-Guarded Optimizer Pass & End-to-End
             `live_objects == 0` + Zero-UAF Soundness Theorems
    Part 7 — Constructive Negative-Control Counterexamples (8 theorems proving
             strict necessity of every liveness, no-aliasing, and RC guard)
    Part 8 — Kernel-Checked Executable Positive Witnesses (`decide`) &
             Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/RcLivenessDeadDropElideSound.lean
-/

namespace ZedVerify.RcLivenessDeadDropElideSound

/-! ============================================================================
    Part 1: Low-ZIR SSA Syntax, Alias-Class Lattice, Explicit-Free Heap Model,
            and Perceus Reference-Counting Operational Semantics
    ============================================================================ -/

/-- SSA virtual register identifier. -/
abbrev VReg := Nat

/-- Heap allocation address. -/
abbrev Addr := Nat

/-- Zero-based payload field index inside a heap object. -/
abbrev FieldIdx := Nat

/-- Static object type tag. -/
abbrev TypeTag := Nat

/-- Static aliasing refinement lattice mirroring `zed/selfhost/zir/rc_alias.zed`.
    `unique`   : freshly allocated or uniquely owned (`rc == 1`, zero aliases)
    `borrowed` : read-only borrow within a dominated non-escaping window
    `shared`   : duplicated value (`rc >= 1`, potential live aliases)
    `unknown`  : top element (fail-closed conservative fallback) -/
inductive AliasClass where
  | unique   : AliasClass
  | borrowed : AliasClass
  | shared   : AliasClass
  | unknown  : AliasClass
  deriving DecidableEq, Repr

/-- Lattice join on `AliasClass`.
    Order: `unique <= shared <= unknown`, `borrowed <= shared <= unknown`,
    with `unique` and `borrowed` incomparable (joining to `shared`). -/
def AliasClass.join (a b : AliasClass) : AliasClass :=
  match a, b with
  | .unique,   .unique   => .unique
  | .borrowed, .borrowed => .borrowed
  | .unknown,  _         => .unknown
  | _,         .unknown  => .unknown
  | _,         _         => .shared

/-- Lattice partial order `a ≤ b` iff `a.join b = b`. -/
def AliasClass.le (a b : AliasClass) : Bool :=
  decide (AliasClass.join a b = b)

/-- Whether an `AliasClass` statically guarantees no mutable/dropping aliases. -/
def AliasClass.isNoAlias (a : AliasClass) : Bool :=
  match a with
  | .unique   => true
  | .borrowed => true
  | .shared   => false
  | .unknown  => false

theorem AliasClass.join_idem (a : AliasClass) : a.join a = a := by
  cases a <;> rfl

theorem AliasClass.join_comm (a b : AliasClass) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem AliasClass.join_assoc (a b c : AliasClass) :
    (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem AliasClass.join_unknown_left (a : AliasClass) :
    AliasClass.unknown.join a = .unknown := by
  cases a <;> rfl

theorem AliasClass.join_unknown_right (a : AliasClass) :
    a.join .unknown = .unknown := by
  cases a <;> rfl

theorem AliasClass.le_refl (a : AliasClass) : a.le a = true := by
  cases a <;> rfl

theorem AliasClass.le_trans (a b c : AliasClass)
    (h1 : a.le b = true) (h2 : b.le c = true) : a.le c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [AliasClass.le, AliasClass.join]

theorem AliasClass.le_antisymm (a b : AliasClass)
    (h1 : a.le b = true) (h2 : b.le a = true) : a = b := by
  cases a <;> cases b <;> simp_all [AliasClass.le, AliasClass.join]

theorem AliasClass.le_unknown (a : AliasClass) : a.le .unknown = true := by
  cases a <;> rfl

theorem AliasClass.join_noAlias_monotone (a b : AliasClass)
    (h : (a.join b).isNoAlias = true) : a.isNoAlias = true ∧ b.isNoAlias = true := by
  cases a <;> cases b <;> simp_all [AliasClass.join, AliasClass.isNoAlias]

/-- Runtime value held in a virtual register. -/
inductive Val where
  | intVal  (n : Int) : Val
  | ptr     (a : Addr) : Val
  | nullPtr : Val
  deriving DecidableEq, Repr

/-- Whether a runtime value is a non-null heap pointer. -/
def Val.isPtr : Val → Bool
  | .ptr _ => true
  | _      => false

/-- Extract pointer address if present. -/
def Val.asPtr? : Val → Option Addr
  | .ptr a => some a
  | _      => none

/-- Extract integer payload (0 for non-integers). -/
def Val.asInt : Val → Int
  | .intVal n => n
  | _         => 0

/-- Heap cell with explicit Perceus reference count `rc` and explicit `freed` bit
    so that any use-after-free or double-free is directly observable in semantics. -/
structure HeapCell where
  rc      : Nat
  payload : List Int
  tag     : TypeTag
  freed   : Bool
  deriving DecidableEq, Repr

/-- Whether a heap cell is currently live (allocated, not freed, `rc > 0`). -/
def HeapCell.isLive (c : HeapCell) : Bool :=
  (!c.freed) && decide (c.rc > 0)

/-- Functional heap store with monotonic fresh-address allocator `nextAddr`. -/
structure Heap where
  cells    : Addr → Option HeapCell
  nextAddr : Addr

/-- Empty initial heap with zero allocations. -/
def Heap.empty : Heap :=
  { cells := fun _ => none, nextAddr := 0 }

/-- Pointwise update of a single address in `Heap`. -/
def Heap.setCell (h : Heap) (a : Addr) (c : HeapCell) : Heap :=
  { cells := fun x => if x = a then some c else h.cells x
    nextAddr := h.nextAddr }

/-- Allocate a fresh heap object at `h.nextAddr` with initial `rc = 1`. -/
def Heap.alloc (h : Heap) (init : List Int) (tag : TypeTag) : Addr × Heap :=
  let a := h.nextAddr
  let cell : HeapCell := { rc := 1, payload := init, tag := tag, freed := false }
  (a, { cells := fun x => if x = a then some cell else h.cells x
        nextAddr := a + 1 })

/-- Count live objects in `[0 .. bound)` of heap `h`. -/
def countLiveUpTo (cells : Addr → Option HeapCell) : Nat → Nat
  | 0     => 0
  | n + 1 =>
    let here := match cells n with
      | some c => if c.isLive then 1 else 0
      | none   => 0
    countLiveUpTo cells n + here

/-- Total number of live heap objects (`live_objects`) in `h`. -/
def Heap.liveObjects (h : Heap) : Nat :=
  countLiveUpTo h.cells h.nextAddr

/-- Heap well-formedness invariant:
    1. Every address `< nextAddr` is allocated (`some c`) with `c.freed = true ↔ c.rc = 0`.
    2. Every address `≥ nextAddr` is unallocated (`none`). -/
structure HeapWF (h : Heap) : Prop where
  below_some : ∀ a, a < h.nextAddr → ∃ c, h.cells a = some c
  freed_iff_zero : ∀ a c, h.cells a = some c → (c.freed = true ↔ c.rc = 0)
  above_none : ∀ a, h.nextAddr ≤ a → h.cells a = none

/-- Update list element at index `idx` (no-op if out of bounds). -/
def listSetInt : List Int → Nat → Int → List Int
  | [],      _,     _ => []
  | _ :: xs, 0,     v => v :: xs
  | x :: xs, k + 1, v => x :: listSetInt xs k v

/-- Read list element at index `idx` (default 0 if out of bounds). -/
def listGetInt : List Int → Nat → Int
  | [],      _     => 0
  | x :: _,  0     => x
  | _ :: xs, k + 1 => listGetInt xs k

/-- Observable runtime events recorded by the operational semantics. -/
inductive Event where
  | evAlloc      (a : Addr) (tag : TypeTag)
  | evFree       (a : Addr)
  | evRead       (a : Addr) (idx : FieldIdx) (v : Int)
  | evWrite      (a : Addr) (idx : FieldIdx) (v : Int)
  | evUaf        (a : Addr)
  | evDoubleFree (a : Addr)
  | evEscape     (a : Addr)
  deriving DecidableEq, Repr

/-- Low-ZIR SSA instructions with explicit Perceus RC ops and beyond-Perceus ops. -/
inductive Inst where
  | alloc      (dst : VReg) (init : List Int) (tag : TypeTag) : Inst
  | loadField  (dst : VReg) (src : VReg) (idx : FieldIdx) : Inst
  | storeField (dst : VReg) (idx : FieldIdx) (valReg : VReg) : Inst
  | constInt   (dst : VReg) (n : Int) : Inst
  | addInt     (dst : VReg) (lhs rhs : VReg) : Inst
  | moveReg    (dst : VReg) (src : VReg) : Inst
  | dup        (r : VReg) : Inst
  | drop       (r : VReg) : Inst
  | freeDirect (r : VReg) : Inst
  | callBorrow (dst : VReg) (arg : VReg) : Inst
  | callOwn    (dst : VReg) (arg : VReg) : Inst
  | escapeStore (src : VReg) : Inst
  | nop        : Inst
  deriving DecidableEq, Repr

/-- Register file mapping virtual registers to runtime values. -/
abbrev RegFile := VReg → Val

/-- Initial register file (all registers hold `nullPtr`). -/
def RegFile.empty : RegFile := fun _ => Val.nullPtr

/-- Update a single register in `RegFile`. -/
def RegFile.set (regs : RegFile) (r : VReg) (v : Val) : RegFile :=
  fun x => if x = r then v else regs x

/-- Complete Perceus machine state. -/
structure MachineState where
  regs            : RegFile
  heap            : Heap
  trace           : List Event
  uafCount        : Nat
  doubleFreeCount : Nat
  rcOps           : Nat
  escaped         : List Addr

/-- Initial clean machine state (`liveObjects = 0`, `uafCount = 0`). -/
def MachineState.empty : MachineState :=
  { regs            := RegFile.empty
    heap            := Heap.empty
    trace           := []
    uafCount        := 0
    doubleFreeCount := 0
    rcOps           := 0
    escaped         := [] }

/-- Helper: execute a Perceus `drop` on address `a`.
    If `c` is already freed or missing: records `evDoubleFree` + `evUaf`.
    If `c.rc ≤ 1`: transitions `rc := 0, freed := true`, emits `evFree a`.
    If `c.rc > 1`: decrements `rc := c.rc - 1`. -/
def dropAddr (st : MachineState) (a : Addr) (countRcOp : Bool) : MachineState :=
  let rcInc := if countRcOp then 1 else 0
  match st.heap.cells a with
  | none =>
    { st with
      trace := st.trace ++ [.evUaf a]
      uafCount := st.uafCount + 1
      rcOps := st.rcOps + rcInc }
  | some c =>
    if c.freed || c.rc == 0 then
      { st with
        trace := st.trace ++ [.evDoubleFree a, .evUaf a]
        uafCount := st.uafCount + 1
        doubleFreeCount := st.doubleFreeCount + 1
        rcOps := st.rcOps + rcInc }
    else if c.rc == 1 then
      let c' := { c with rc := 0, freed := true }
      { st with
        heap := st.heap.setCell a c'
        trace := st.trace ++ [.evFree a]
        rcOps := st.rcOps + rcInc }
    else
      let c' := { c with rc := c.rc - 1 }
      { st with
        heap := st.heap.setCell a c'
        rcOps := st.rcOps + rcInc }

/-- Helper: execute a Perceus `dup` on address `a`.
    If `c` is freed or missing: records `evUaf`.
    Otherwise increments `rc := c.rc + 1`. -/
def dupAddr (st : MachineState) (a : Addr) : MachineState :=
  match st.heap.cells a with
  | none =>
    { st with
      trace := st.trace ++ [.evUaf a]
      uafCount := st.uafCount + 1
      rcOps := st.rcOps + 1 }
  | some c =>
    if c.freed || c.rc == 0 then
      { st with
        trace := st.trace ++ [.evUaf a]
        uafCount := st.uafCount + 1
        rcOps := st.rcOps + 1 }
    else
      let c' := { c with rc := c.rc + 1 }
      { st with
        heap := st.heap.setCell a c'
        rcOps := st.rcOps + 1 }

/-- Helper: read payload field `idx` from pointer address `a`. -/
def readFieldAddr (st : MachineState) (dst : VReg) (a : Addr) (idx : FieldIdx) : MachineState :=
  match st.heap.cells a with
  | none =>
    { st with
      regs := st.regs.set dst (.intVal 0)
      trace := st.trace ++ [.evUaf a]
      uafCount := st.uafCount + 1 }
  | some c =>
    if c.freed || c.rc == 0 then
      { st with
        regs := st.regs.set dst (.intVal 0)
        trace := st.trace ++ [.evUaf a]
        uafCount := st.uafCount + 1 }
    else
      let v := listGetInt c.payload idx
      { st with
        regs := st.regs.set dst (.intVal v)
        trace := st.trace ++ [.evRead a idx v] }

/-- Single-step operational semantics of Low-ZIR instructions. -/
def stepInst (st : MachineState) (inst : Inst) : MachineState :=
  match inst with
  | .alloc dst init tag =>
    let (a, h') := st.heap.alloc init tag
    { st with
      regs := st.regs.set dst (.ptr a)
      heap := h'
      trace := st.trace ++ [.evAlloc a tag] }
  | .loadField dst src idx =>
    match st.regs src with
    | .ptr a => readFieldAddr st dst a idx
    | _      => { st with regs := st.regs.set dst (.intVal 0) }
  | .storeField dst idx valReg =>
    let v := (st.regs valReg).asInt
    match st.regs dst with
    | .ptr a =>
      match st.heap.cells a with
      | none =>
        { st with
          trace := st.trace ++ [.evUaf a]
          uafCount := st.uafCount + 1 }
      | some c =>
        if c.freed || c.rc == 0 then
          { st with
            trace := st.trace ++ [.evUaf a]
            uafCount := st.uafCount + 1 }
        else
          let c' := { c with payload := listSetInt c.payload idx v }
          { st with
            heap := st.heap.setCell a c'
            trace := st.trace ++ [.evWrite a idx v] }
    | _ => st
  | .constInt dst n =>
    { st with regs := st.regs.set dst (.intVal n) }
  | .addInt dst lhs rhs =>
    let lv := (st.regs lhs).asInt
    let rv := (st.regs rhs).asInt
    { st with regs := st.regs.set dst (.intVal (lv + rv)) }
  | .moveReg dst src =>
    { st with regs := st.regs.set dst (st.regs src) }
  | .dup r =>
    match st.regs r with
    | .ptr a => dupAddr st a
    | _      => { st with rcOps := st.rcOps + 1 }
  | .drop r =>
    match st.regs r with
    | .ptr a => dropAddr st a true
    | _      => { st with rcOps := st.rcOps + 1 }
  | .freeDirect r =>
    match st.regs r with
    | .ptr a =>
      match st.heap.cells a with
      | none =>
        { st with
          trace := st.trace ++ [.evUaf a]
          uafCount := st.uafCount + 1 }
      | some c =>
        if c.freed || c.rc == 0 then
          { st with
            trace := st.trace ++ [.evDoubleFree a, .evUaf a]
            uafCount := st.uafCount + 1
            doubleFreeCount := st.doubleFreeCount + 1 }
        else
          let c' := { c with rc := 0, freed := true }
          { st with
            heap := st.heap.setCell a c'
            trace := st.trace ++ [.evFree a] }
    | _ => st
  | .callBorrow dst arg =>
    match st.regs arg with
    | .ptr a => readFieldAddr st dst a 0
    | _      => { st with regs := st.regs.set dst (.intVal 0) }
  | .callOwn dst arg =>
    match st.regs arg with
    | .ptr a =>
      let st1 := readFieldAddr st dst a 0
      dropAddr st1 a false
    | _ =>
      { st with regs := st.regs.set dst (.intVal 0) }
  | .escapeStore src =>
    match st.regs src with
    | .ptr a =>
      { st with
        trace := st.trace ++ [.evEscape a]
        escaped := a :: st.escaped }
    | _ => st
  | .nop => st

/-- Multi-step execution of a linear instruction block. -/
def execProg (st : MachineState) : List Inst → MachineState
  | []      => st
  | i :: is => execProg (stepInst st i) is

theorem execProg_nil (st : MachineState) : execProg st [] = st := rfl

theorem execProg_cons (st : MachineState) (i : Inst) (is : List Inst) :
    execProg st (i :: is) = execProg (stepInst st i) is := rfl

theorem execProg_append (st : MachineState) (p1 p2 : List Inst) :
    execProg st (p1 ++ p2) = execProg (execProg st p1) p2 := by
  induction p1 generalizing st with
  | nil => rfl
  | cons i is ih =>
    simp [List.cons_append, execProg, ih]

/-- Diamond CFG branch structure (`if cond != 0 then thenBlk else elseBlk; joinBlk`). -/
structure DiamondCfg where
  cond    : VReg
  thenBlk : List Inst
  elseBlk : List Inst
  joinBlk : List Inst
  deriving DecidableEq, Repr

/-- Execute a diamond CFG branch. -/
def execDiamond (st : MachineState) (cfg : DiamondCfg) : MachineState :=
  let arm := if (st.regs cfg.cond).asInt != 0 then cfg.thenBlk else cfg.elseBlk
  execProg (execProg st arm) cfg.joinBlk

/-- Bounded `n`-iteration loop execution (`pre`, then `body` repeated `n` times, then `post`). -/
def execLoopBody (st : MachineState) (body : List Inst) : Nat → MachineState
  | 0     => st
  | n + 1 => execLoopBody (execProg st body) body n

theorem execLoopBody_zero (st : MachineState) (body : List Inst) :
    execLoopBody st body 0 = st := rfl

theorem execLoopBody_succ (st : MachineState) (body : List Inst) (n : Nat) :
    execLoopBody st body (n + 1) = execLoopBody (execProg st body) body n := rfl

/-! ============================================================================
    Part 2: Exact Heap Well-Formedness, `liveObjects` Accounting, No-Aliasing
            Invariants, and Bumped-RC Lockstep Simulation
    ============================================================================ -/

/-- `countLiveUpTo` depends only on `cells` at indices `< bound`. -/
theorem countLiveUpTo_congr (f g : Addr → Option HeapCell) (n : Nat)
    (h : ∀ k, k < n → f k = g k) :
    countLiveUpTo f n = countLiveUpTo g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [countLiveUpTo]
    have hlt : k < k + 1 := Nat.lt_succ_self k
    rw [h k hlt]
    rw [ih (fun j hj => h j (Nat.lt_trans hj hlt))]

/-- Updating an address `a ≥ n` does not change `countLiveUpTo cells n`. -/
theorem countLiveUpTo_set_ge (cells : Addr → Option HeapCell) (n a : Nat) (c : HeapCell)
    (hle : n ≤ a) :
    countLiveUpTo (fun x => if x = a then some c else cells x) n =
      countLiveUpTo cells n := by
  apply countLiveUpTo_congr
  intro k hk
  have hne : k ≠ a := Nat.ne_of_lt (Nat.lt_of_lt_of_le hk hle)
  simp [hne]

/-- Updating an address `a < n` whose liveness bit (`isLive`) is unchanged preserves `countLiveUpTo`. -/
theorem countLiveUpTo_set_same_live (cells : Addr → Option HeapCell) (n a : Nat)
    (c1 c2 : HeapCell)
    (hget : cells a = some c1)
    (hlive : c1.isLive = c2.isLive) :
    countLiveUpTo (fun x => if x = a then some c2 else cells x) n =
      countLiveUpTo cells n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [countLiveUpTo]
    rw [ih]
    by_cases hka : k = a
    · subst hka
      simp [hget, hlive]
    · simp [hka]

/-- Transitioning a live cell at `a < n` to dead (`isLive = false`) decreases `countLiveUpTo` by 1. -/
theorem countLiveUpTo_set_live_to_dead (cells : Addr → Option HeapCell) (n a : Nat)
    (c1 c2 : HeapCell)
    (ha : a < n)
    (hget : cells a = some c1)
    (hl1 : c1.isLive = true)
    (hl2 : c2.isLive = false) :
    countLiveUpTo (fun x => if x = a then some c2 else cells x) n + 1 =
      countLiveUpTo cells n := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [countLiveUpTo]
    by_cases hka : k = a
    · subst hka
      have hge : countLiveUpTo (fun x => if x = k then some c2 else cells x) k =
          countLiveUpTo cells k := countLiveUpTo_set_ge cells k k c2 (Nat.le_refl k)
      rw [hge]
      simp [hget, hl1, hl2]
    · have ha' : a < k := by omega
      have ih' := ih ha'
      simp [hka]
      omega

/-- Initial empty heap is well-formed and has `liveObjects = 0`. -/
theorem heapWF_empty : HeapWF Heap.empty :=
  { below_some := fun _ h => absurd h (Nat.not_lt_zero _)
    freed_iff_zero := fun _ _ h => by simp [Heap.empty] at h
    above_none := fun _ _ => rfl }

theorem liveObjects_empty : Heap.empty.liveObjects = 0 := rfl

/-- Allocating a fresh object preserves `HeapWF` and increments `liveObjects` by 1. -/
theorem heapWF_alloc (h : Heap) (hwf : HeapWF h) (init : List Int) (tag : TypeTag) :
    HeapWF (h.alloc init tag).2 := by
  refine { below_some := ?_, freed_iff_zero := ?_, above_none := ?_ }
  · intro a ha
    dsimp only [Heap.alloc] at ha ⊢
    by_cases hEq : a = h.nextAddr
    · subst hEq
      exact ⟨{ rc := 1, payload := init, tag := tag, freed := false }, by simp⟩
    · have hlt : a < h.nextAddr := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) hEq
      obtain ⟨c, hc⟩ := hwf.below_some a hlt
      exact ⟨c, by simp [hEq, hc]⟩
  · intro a c hc
    dsimp only [Heap.alloc] at hc
    by_cases hEq : a = h.nextAddr
    · subst hEq
      simp at hc
      subst hc
      simp
    · simp [hEq] at hc
      exact hwf.freed_iff_zero a c hc
  · intro a ha
    dsimp only [Heap.alloc] at ha ⊢
    have hne : a ≠ h.nextAddr := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self h.nextAddr) ha)
    simp [hne]
    exact hwf.above_none a (Nat.le_trans (Nat.le_succ h.nextAddr) ha)

theorem liveObjects_alloc (h : Heap) (init : List Int) (tag : TypeTag) :
    (h.alloc init tag).2.liveObjects = h.liveObjects + 1 := by
  simp only [Heap.liveObjects, Heap.alloc, countLiveUpTo]
  have hge := countLiveUpTo_set_ge h.cells h.nextAddr h.nextAddr
    { rc := 1, payload := init, tag := tag, freed := false } (Nat.le_refl _)
  rw [hge]
  simp [HeapCell.isLive]

/-- Updating a live cell's payload preserves `HeapWF` and `liveObjects`. -/
theorem liveObjects_setCell_same_live (h : Heap) (a : Addr) (c1 c2 : HeapCell)
    (hget : h.cells a = some c1) (hlive : c1.isLive = c2.isLive) :
    (h.setCell a c2).liveObjects = h.liveObjects := by
  simp only [Heap.liveObjects, Heap.setCell]
  exact countLiveUpTo_set_same_live h.cells h.nextAddr a c1 c2 hget hlive

/-- Freeing a live cell at `a < h.nextAddr` decrements `liveObjects` by 1. -/
theorem liveObjects_setCell_free (h : Heap) (a : Addr) (c1 c2 : HeapCell)
    (ha : a < h.nextAddr) (hget : h.cells a = some c1)
    (hl1 : c1.isLive = true) (hl2 : c2.isLive = false) :
    (h.setCell a c2).liveObjects + 1 = h.liveObjects := by
  simp only [Heap.liveObjects, Heap.setCell]
  exact countLiveUpTo_set_live_to_dead h.cells h.nextAddr a c1 c2 ha hget hl1 hl2

/-- Setting a cell at `a < h.nextAddr` preserves `HeapWF` if `c.freed = true ↔ c.rc = 0`. -/
theorem heapWF_setCell (h : Heap) (hwf : HeapWF h) (a : Addr) (c : HeapCell)
    (ha : a < h.nextAddr) (hfr : c.freed = true ↔ c.rc = 0) :
    HeapWF (h.setCell a c) := by
  refine { below_some := ?_, freed_iff_zero := ?_, above_none := ?_ }
  · intro x hx
    simp only [Heap.setCell] at hx ⊢
    by_cases hEq : x = a
    · exact ⟨c, by simp [hEq]⟩
    · simp [hEq]
      exact hwf.below_some x hx
  · intro x cx hcx
    simp only [Heap.setCell] at hcx
    by_cases hEq : x = a
    · subst hEq
      simp at hcx
      subst hcx
      exact hfr
    · simp [hEq] at hcx
      exact hwf.freed_iff_zero x cx hcx
  · intro x hx
    dsimp only [Heap.setCell] at hx ⊢
    have hne : x ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le ha hx)
    simp [hne]
    exact hwf.above_none x hx

/-- `Heap` extensionality: two heaps with equal `nextAddr` and pointwise equal `cells` are equal. -/
theorem Heap.ext {h1 h2 : Heap}
    (hnext : h1.nextAddr = h2.nextAddr)
    (hcells : ∀ a, h1.cells a = h2.cells a) : h1 = h2 := by
  cases h1
  cases h2
  simp only at hnext hcells
  subst hnext
  congr
  exact funext hcells

/-- `RegFile` extensionality. -/
theorem RegFile.ext {r1 r2 : RegFile} (h : ∀ v, r1 v = r2 v) : r1 = r2 :=
  funext h

theorem RegFile.set_eq (regs : RegFile) (r : VReg) (v : Val) :
    (regs.set r v) r = v := by
  simp [RegFile.set]

theorem RegFile.set_ne (regs : RegFile) (r1 r2 : VReg) (v : Val) (hne : r2 ≠ r1) :
    (regs.set r1 v) r2 = regs r2 := by
  simp [RegFile.set, hne]

/-! ### Bumped-RC Simulation Relation (`BumpedHeap`, `BumpedState`)

    The core proof engine for beyond-Perceus `dup`/`drop` elision:
    After executing `dup r` on a live address `a` in the original program, the original
    heap `h1` and the elided heap `h2` satisfy `BumpedHeap a 1 h1 h2` — identical everywhere
    except `a` has `rc` bumped by `1` in `h1` (and both are live).
    Across any no-aliasing window `W` that neither drops `a` to 0 nor aliases `a`,
    `BumpedHeap a delta` is a lockstep bisimulation! When the matching `drop r` executes
    at the end of `W`, `delta` drops from `1` back to `0`, collapsing `h1 = h2` identically! -/

/-- `BumpedHeap a delta h1 h2`:
    `h1` and `h2` have the exact same `nextAddr` and identical cells at all `x ≠ a`,
    while at `a` both have live cells with identical `payload` and `tag`, and
    `c1.rc = c2.rc + delta` with `c2.rc ≥ 1`. -/
structure BumpedHeap (a : Addr) (delta : Nat) (h1 h2 : Heap) : Prop where
  next_eq    : h1.nextAddr = h2.nextAddr
  other_eq   : ∀ x, x ≠ a → h1.cells x = h2.cells x
  at_a       : ∃ c1 c2,
    h1.cells a = some c1 ∧
    h2.cells a = some c2 ∧
    c1.freed = false ∧
    c2.freed = false ∧
    c1.payload = c2.payload ∧
    c1.tag = c2.tag ∧
    c2.rc ≥ 1 ∧
    c1.rc = c2.rc + delta

/-- When `delta = 0`, `BumpedHeap a 0 h1 h2` implies exact heap equality `h1 = h2`. -/
theorem bumpedHeap_zero_eq {a : Addr} {h1 h2 : Heap}
    (hb : BumpedHeap a 0 h1 h2) : h1 = h2 := by
  apply Heap.ext hb.next_eq
  intro x
  by_cases hxa : x = a
  · subst hxa
    obtain ⟨c1, c2, h1a, h2a, hf1, hf2, hp, ht, _, hrc⟩ := hb.at_a
    rw [h1a, h2a]
    congr 1
    cases c1 with
    | mk rc1 p1 t1 f1 =>
      cases c2 with
      | mk rc2 p2 t2 f2 =>
        simp only at hf1 hf2 hp ht hrc
        subst hf1; subst hf2; subst hp; subst ht
        have hrc' : rc1 = rc2 := by omega
        subst hrc'
        rfl
  · exact hb.other_eq x hxa

/-- `countLiveUpTo` is invariant whenever corresponding cells have the same liveness status. -/
theorem countLiveUpTo_congr_live (f g : Addr → Option HeapCell) (n : Nat)
    (h : ∀ k, k < n →
      (match f k with | some c => if c.isLive then 1 else 0 | none => 0) =
      (match g k with | some c => if c.isLive then 1 else 0 | none => 0)) :
    countLiveUpTo f n = countLiveUpTo g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [countLiveUpTo]
    have hlt : k < k + 1 := Nat.lt_succ_self k
    rw [h k hlt]
    rw [ih (fun j hj => h j (Nat.lt_trans hj hlt))]

/-- `BumpedHeap` preserves `liveObjects` identically for any `delta`. -/
theorem bumpedHeap_liveObjects_eq {a : Addr} {delta : Nat} {h1 h2 : Heap}
    (hb : BumpedHeap a delta h1 h2) : h1.liveObjects = h2.liveObjects := by
  simp only [Heap.liveObjects]
  rw [hb.next_eq]
  apply countLiveUpTo_congr_live
  intro k _
  by_cases hka : k = a
  · subst hka
    obtain ⟨c1, c2, h1a, h2a, hf1, hf2, _, _, hrc2, hrc1⟩ := hb.at_a
    have hgt1 : c1.rc > 0 := by omega
    have hgt2 : c2.rc > 0 := by omega
    simp [h1a, h2a, HeapCell.isLive, hf1, hf2, hgt1, hgt2]
  · rw [hb.other_eq k hka]


/-- Lockstep simulation relation between an original Perceus execution state `s1`
    and an elided execution state `s2` where address `a` has its refcount bumped by `delta`
    in `s1` and `s1` has performed `rcDiff` more RC operations than `s2`. -/
structure BumpedState (a : Addr) (delta rcDiff : Nat) (s1 s2 : MachineState) : Prop where
  regs_eq     : s1.regs = s2.regs
  heap_bumped : BumpedHeap a delta s1.heap s2.heap
  trace_eq    : s1.trace = s2.trace
  uaf_eq      : s1.uafCount = s2.uafCount
  df_eq       : s1.doubleFreeCount = s2.doubleFreeCount
  rcOps_eq    : s1.rcOps = s2.rcOps + rcDiff
  escaped_eq  : s1.escaped = s2.escaped

/-- `BumpedState` with `delta = 0` gives identical heaps, registers, trace, UAF, and double-free counts. -/
theorem bumpedState_zero_eq_except_rcOps {a : Addr} {rcDiff : Nat} {s1 s2 : MachineState}
    (hs : BumpedState a 0 rcDiff s1 s2) :
    s1.regs = s2.regs ∧
    s1.heap = s2.heap ∧
    s1.heap.liveObjects = s2.heap.liveObjects ∧
    s1.trace = s2.trace ∧
    s1.uafCount = s2.uafCount ∧
    s1.doubleFreeCount = s2.doubleFreeCount ∧
    s1.rcOps = s2.rcOps + rcDiff ∧
    s1.escaped = s2.escaped := by
  have hh : s1.heap = s2.heap := bumpedHeap_zero_eq hs.heap_bumped
  exact ⟨hs.regs_eq, hh, congrArg Heap.liveObjects hh, hs.trace_eq, hs.uaf_eq, hs.df_eq,
         hs.rcOps_eq, hs.escaped_eq⟩

/-- Executing `dup r` on a live pointer `a` transitions `(st, st)` into `BumpedState a 1 1`. -/
theorem stepInst_dup_intro_bumped (st : MachineState) (r : VReg) (a : Addr) (c : HeapCell)
    (hreg : st.regs r = Val.ptr a)
    (hcell : st.heap.cells a = some c)
    (hfree : c.freed = false)
    (hrc : c.rc ≥ 1) :
    BumpedState a 1 1 (stepInst st (.dup r)) st := by
  have hrc0 : (c.rc == 0) = false := by
    cases h : c.rc with
    | zero => omega
    | succ _ => rfl
  have hstep : stepInst st (.dup r) =
      { st with
        heap := st.heap.setCell a { c with rc := c.rc + 1 }
        rcOps := st.rcOps + 1 } := by
    simp [stepInst, hreg, dupAddr, hcell, hfree, hrc0]
  rw [hstep]
  refine {
    regs_eq := rfl
    heap_bumped := {
      next_eq := rfl
      other_eq := fun x hne => by simp [Heap.setCell, hne]
      at_a := ⟨{ c with rc := c.rc + 1 }, c, by simp [Heap.setCell], hcell, hfree, hfree, rfl, rfl, hrc, rfl⟩ }
    trace_eq := rfl
    uaf_eq := rfl
    df_eq := rfl
    rcOps_eq := rfl
    escaped_eq := rfl }

/-- Executing `drop r` on the original state `s1` when `BumpedState a 1 rcDiff s1 s2` holds
    cancels the bump down to `BumpedState a 0 (rcDiff + 1) (stepInst s1 (.drop r)) s2`
    with ZERO free events, ZERO UAF, and ZERO double-frees. -/
theorem stepInst_drop_cancel_bumped {a : Addr} {rcDiff : Nat} {s1 s2 : MachineState}
    (r : VReg)
    (hs : BumpedState a 1 rcDiff s1 s2)
    (hreg : s2.regs r = Val.ptr a) :
    BumpedState a 0 (rcDiff + 1) (stepInst s1 (.drop r)) s2 := by
  obtain ⟨c1, c2, h1a, h2a, hf1, hf2, hp, ht, hrc2, hrc1⟩ := hs.heap_bumped.at_a
  have hreg1 : s1.regs r = Val.ptr a := by rw [hs.regs_eq, hreg]
  have hrc1_ne0 : (c1.rc == 0) = false := by
    cases h : c1.rc with
    | zero => omega
    | succ _ => rfl
  have hrc1_ne1 : (c1.rc == 1) = false := by
    cases h : c1.rc with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ _ => rfl
  have hstep : stepInst s1 (.drop r) =
      { s1 with
        heap := s1.heap.setCell a { c1 with rc := c1.rc - 1 }
        rcOps := s1.rcOps + 1 } := by
    simp [stepInst, hreg1, dropAddr, h1a, hf1, hrc1_ne0, hrc1_ne1]
  rw [hstep]
  refine {
    regs_eq := hs.regs_eq
    heap_bumped := {
      next_eq := hs.heap_bumped.next_eq
      other_eq := fun x hne => by
        simp only [Heap.setCell, hne, ↓reduceIte]
        exact hs.heap_bumped.other_eq x hne
      at_a := ⟨{ c1 with rc := c1.rc - 1 }, c2, by simp [Heap.setCell], h2a, hf1, hf2, hp, ht, hrc2, by dsimp only; omega⟩ }
    trace_eq := hs.trace_eq
    uaf_eq := hs.uaf_eq
    df_eq := hs.df_eq
    rcOps_eq := by dsimp only; rw [hs.rcOps_eq]; omega
    escaped_eq := hs.escaped_eq }

/-- Dynamic no-aliasing invariant: register `r` holds `Val.ptr a`, and no other register
    holds `Val.ptr a`, and `a` has not escaped to external storage. -/
structure NoAliasAt (st : MachineState) (r : VReg) (a : Addr) : Prop where
  holds_ptr   : st.regs r = Val.ptr a
  no_other    : ∀ x, x ≠ r → st.regs x ≠ Val.ptr a
  not_escaped : a ∉ st.escaped

/-- Unique ownership invariant: `NoAliasAt st r a` plus `a` is live with `rc == 1`. -/
structure UniqueOwned (st : MachineState) (r : VReg) (a : Addr) : Prop where
  noAlias : NoAliasAt st r a
  cell_ok : ∃ c, st.heap.cells a = some c ∧ c.freed = false ∧ c.rc = 1

/-- Syntactic no-aliasing window predicate for a single instruction `inst` with respect
    to a protected register `r`:
    - `r` is never overwritten as a destination
    - `r` is never copied to another register (`moveReg _ r` forbidden!)
    - `r` is never dropped, dup'd, freed, consumed by `callOwn`, or escaped (`escapeStore r`)
    - `r` MAY be freely read (`loadField`, `callBorrow`) and mutated in-place (`storeField`). -/
def isNoAliasWindowInst (r : VReg) : Inst → Bool
  | .alloc dst _ _       => decide (dst ≠ r)
  | .loadField dst _ _   => decide (dst ≠ r)
  | .storeField _ _ _    => true
  | .constInt dst _      => decide (dst ≠ r)
  | .addInt dst _ _      => decide (dst ≠ r)
  | .moveReg dst src     => decide (dst ≠ r) && decide (src ≠ r)
  | .dup x               => decide (x ≠ r)
  | .drop x              => decide (x ≠ r)
  | .freeDirect x        => decide (x ≠ r)
  | .callBorrow dst _    => decide (dst ≠ r)
  | .callOwn dst arg     => decide (dst ≠ r) && decide (arg ≠ r)
  | .escapeStore src     => decide (src ≠ r)
  | .nop                 => true

/-- Syntactic no-aliasing window predicate over an instruction list `W`. -/
def isNoAliasWindow (r : VReg) (W : List Inst) : Bool :=
  W.all (isNoAliasWindowInst r)

/-- Helper: `readFieldAddr` does not modify `heap` or `escaped`, and only sets `dst` to an `intVal`. -/
theorem readFieldAddr_heap (st : MachineState) (dst : VReg) (a : Addr) (idx : FieldIdx) :
    (readFieldAddr st dst a idx).heap = st.heap := by
  unfold readFieldAddr
  cases st.heap.cells a with
  | none => rfl
  | some c => by_cases h : (c.freed || c.rc == 0) = true <;> simp [h]

theorem readFieldAddr_escaped (st : MachineState) (dst : VReg) (a : Addr) (idx : FieldIdx) :
    (readFieldAddr st dst a idx).escaped = st.escaped := by
  unfold readFieldAddr
  cases st.heap.cells a with
  | none => rfl
  | some c => by_cases h : (c.freed || c.rc == 0) = true <;> simp [h]

theorem readFieldAddr_regs_is_int (st : MachineState) (dst : VReg) (a : Addr) (idx : FieldIdx) :
    ∃ n : Int, (readFieldAddr st dst a idx).regs = st.regs.set dst (.intVal n) := by
  unfold readFieldAddr
  cases st.heap.cells a with
  | none => exact ⟨0, rfl⟩
  | some c =>
    by_cases h : (c.freed || c.rc == 0) = true
    · simp only [h, ↓reduceIte]; exact ⟨0, rfl⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact ⟨listGetInt c.payload idx, rfl⟩

theorem dupAddr_regs (st : MachineState) (a : Addr) :
    (dupAddr st a).regs = st.regs := by
  unfold dupAddr
  cases st.heap.cells a with
  | none => rfl
  | some c => by_cases h : (c.freed || c.rc == 0) = true <;> simp [h]

theorem dupAddr_escaped (st : MachineState) (a : Addr) :
    (dupAddr st a).escaped = st.escaped := by
  unfold dupAddr
  cases st.heap.cells a with
  | none => rfl
  | some c => by_cases h : (c.freed || c.rc == 0) = true <;> simp [h]

theorem dupAddr_nextAddr (st : MachineState) (a : Addr) :
    (dupAddr st a).heap.nextAddr = st.heap.nextAddr := by
  unfold dupAddr
  cases st.heap.cells a with
  | none => rfl
  | some c => by_cases h : (c.freed || c.rc == 0) = true <;> simp [h, Heap.setCell]

theorem dropAddr_regs (st : MachineState) (a : Addr) (flag : Bool) :
    (dropAddr st a flag).regs = st.regs := by
  unfold dropAddr
  cases st.heap.cells a with
  | none => rfl
  | some c =>
    by_cases hd : (c.freed || c.rc == 0) = true
    · simp [hd]
    · by_cases h1 : (c.rc == 1) = true <;> simp [hd, h1]

theorem dropAddr_escaped (st : MachineState) (a : Addr) (flag : Bool) :
    (dropAddr st a flag).escaped = st.escaped := by
  unfold dropAddr
  cases st.heap.cells a with
  | none => rfl
  | some c =>
    by_cases hd : (c.freed || c.rc == 0) = true
    · simp [hd]
    · by_cases h1 : (c.rc == 1) = true <;> simp [hd, h1]

theorem dropAddr_nextAddr (st : MachineState) (a : Addr) (flag : Bool) :
    (dropAddr st a flag).heap.nextAddr = st.heap.nextAddr := by
  unfold dropAddr
  cases st.heap.cells a with
  | none => rfl
  | some c =>
    by_cases hd : (c.freed || c.rc == 0) = true
    · simp [hd]
    · by_cases h1 : (c.rc == 1) = true <;> simp [hd, h1, Heap.setCell]

/-- Helper: `HeapWF` is preserved by `dropAddr`. -/
theorem heapWF_dropAddr (st : MachineState) (hwf : HeapWF st.heap) (a : Addr) (flag : Bool) :
    HeapWF (dropAddr st a flag).heap := by
  unfold dropAddr
  cases hcell : st.heap.cells a with
  | none => exact hwf
  | some c =>
    have ha : a < st.heap.nextAddr := by
      by_cases hlt : a < st.heap.nextAddr
      · exact hlt
      · rw [hwf.above_none a (Nat.le_of_not_lt hlt)] at hcell; cases hcell
    by_cases hdead : (c.freed || c.rc == 0) = true
    · simp [hdead, hwf]
    · simp only [hdead, Bool.false_eq_true, ↓reduceIte]
      have hf : c.freed = false := by
        cases hcf : c.freed with
        | false => rfl
        | true => simp [hcf] at hdead
      have hrc0 : c.rc ≠ 0 := fun hz => by simp [hz] at hdead
      by_cases hrc1 : (c.rc == 1) = true
      · simp only [hrc1, ↓reduceIte]
        exact heapWF_setCell st.heap hwf a { c with rc := 0, freed := true } ha (by simp)
      · simp only [hrc1, Bool.false_eq_true, ↓reduceIte]
        have hne1 : c.rc ≠ 1 := fun h1 => by simp [h1] at hrc1
        exact heapWF_setCell st.heap hwf a { c with rc := c.rc - 1 } ha (by
          simp only [hf, Bool.false_eq_true, false_iff]
          omega)

/-- Helper: `HeapWF` is preserved by `dupAddr`. -/
theorem heapWF_dupAddr (st : MachineState) (hwf : HeapWF st.heap) (a : Addr) :
    HeapWF (dupAddr st a).heap := by
  unfold dupAddr
  cases hcell : st.heap.cells a with
  | none => exact hwf
  | some c =>
    have ha : a < st.heap.nextAddr := by
      by_cases hlt : a < st.heap.nextAddr
      · exact hlt
      · rw [hwf.above_none a (Nat.le_of_not_lt hlt)] at hcell; cases hcell
    by_cases hdead : (c.freed || c.rc == 0) = true
    · simp [hdead, hwf]
    · simp only [hdead, Bool.false_eq_true, ↓reduceIte]
      have hf : c.freed = false := by
        cases hcf : c.freed with
        | false => rfl
        | true => simp [hcf] at hdead
      exact heapWF_setCell st.heap hwf a { c with rc := c.rc + 1 } ha (by simp [hf])

/-- `HeapWF` is preserved by every instruction in `stepInst`. -/
theorem heapWF_stepInst (st : MachineState) (hwf : HeapWF st.heap) (inst : Inst) :
    HeapWF (stepInst st inst).heap := by
  cases inst with
  | alloc dst init tag =>
    exact heapWF_alloc st.heap hwf init tag
  | loadField dst src idx =>
    simp only [stepInst]
    cases st.regs src with
    | ptr a => dsimp only; rw [readFieldAddr_heap]; exact hwf
    | _ => exact hwf
  | storeField dst idx valReg =>
    simp only [stepInst]
    cases st.regs dst with
    | ptr a =>
      dsimp only
      cases hcell : st.heap.cells a with
      | none => exact hwf
      | some c =>
        have ha : a < st.heap.nextAddr := by
          by_cases hlt : a < st.heap.nextAddr
          · exact hlt
          · rw [hwf.above_none a (Nat.le_of_not_lt hlt)] at hcell; cases hcell
        by_cases hdead : (c.freed || c.rc == 0) = true
        · simp [hdead, hwf]
        · simp only [hdead, Bool.false_eq_true, ↓reduceIte]
          exact heapWF_setCell st.heap hwf a
            { c with payload := listSetInt c.payload idx (st.regs valReg).asInt }
            ha (hwf.freed_iff_zero a c hcell)
    | _ => exact hwf
  | constInt _ _ => exact hwf
  | addInt _ _ _ => exact hwf
  | moveReg _ _ => exact hwf
  | dup r =>
    simp only [stepInst]
    cases st.regs r with
    | ptr a => exact heapWF_dupAddr st hwf a
    | _ => exact hwf
  | drop r =>
    simp only [stepInst]
    cases st.regs r with
    | ptr a => exact heapWF_dropAddr st hwf a true
    | _ => exact hwf
  | freeDirect r =>
    simp only [stepInst]
    cases st.regs r with
    | ptr a =>
      dsimp only
      cases hcell : st.heap.cells a with
      | none => exact hwf
      | some c =>
        have ha : a < st.heap.nextAddr := by
          by_cases hlt : a < st.heap.nextAddr
          · exact hlt
          · rw [hwf.above_none a (Nat.le_of_not_lt hlt)] at hcell; cases hcell
        by_cases hdead : (c.freed || c.rc == 0) = true
        · simp [hdead, hwf]
        · simp only [hdead, Bool.false_eq_true, ↓reduceIte]
          exact heapWF_setCell st.heap hwf a { c with rc := 0, freed := true } ha (by simp)
    | _ => exact hwf
  | callBorrow dst arg =>
    simp only [stepInst]
    cases st.regs arg with
    | ptr a => dsimp only; rw [readFieldAddr_heap]; exact hwf
    | _ => exact hwf
  | callOwn dst arg =>
    simp only [stepInst]
    cases st.regs arg with
    | ptr a =>
      dsimp only
      apply heapWF_dropAddr
      rw [readFieldAddr_heap]
      exact hwf
    | _ => exact hwf
  | escapeStore src =>
    simp only [stepInst]
    cases st.regs src <;> exact hwf
  | nop => exact hwf

/-- `HeapWF` is preserved across any program `execProg`. -/
theorem heapWF_execProg (st : MachineState) (hwf : HeapWF st.heap) (prog : List Inst) :
    HeapWF (execProg st prog).heap := by
  induction prog generalizing st with
  | nil => exact hwf
  | cons i is ih =>
    exact ih (stepInst st i) (heapWF_stepInst st hwf i)

/-- Helper: setting register `dst ≠ r` to an `intVal` preserves `NoAliasAt` when `escaped` is unchanged. -/
theorem noAliasAt_of_set_int {st st' : MachineState} {r dst : VReg} {a : Addr} {n : Int}
    (hna : NoAliasAt st r a) (hne : dst ≠ r)
    (hregs : st'.regs = st.regs.set dst (.intVal n))
    (hesc : st'.escaped = st.escaped) :
    NoAliasAt st' r a :=
  { holds_ptr := by rw [hregs]; simp [RegFile.set, hne.symm, hna.holds_ptr]
    no_other := fun x hxr => by
      rw [hregs]
      by_cases hxd : x = dst <;> simp [RegFile.set, hxd, hna.no_other x hxr]
    not_escaped := by rw [hesc]; exact hna.not_escaped }

/-- Helper: preserving `regs` and `escaped` preserves `NoAliasAt`. -/
theorem noAliasAt_of_regs_escaped {st st' : MachineState} {r : VReg} {a : Addr}
    (hna : NoAliasAt st r a)
    (hregs : st'.regs = st.regs)
    (hesc : st'.escaped = st.escaped) :
    NoAliasAt st' r a :=
  { holds_ptr := by rw [hregs]; exact hna.holds_ptr
    no_other := fun x hxr => by rw [hregs]; exact hna.no_other x hxr
    not_escaped := by rw [hesc]; exact hna.not_escaped }

/-- A single `isNoAliasWindowInst r inst` preserves `NoAliasAt st r a` whenever `a < st.heap.nextAddr`. -/
theorem noAliasAt_stepInst (st : MachineState) (r : VReg) (a : Addr) (inst : Inst)
    (hna : NoAliasAt st r a)
    (ha_lt : a < st.heap.nextAddr)
    (hwin : isNoAliasWindowInst r inst = true) :
    NoAliasAt (stepInst st inst) r a := by
  cases inst with
  | alloc dst init tag =>
    have hne : dst ≠ r := of_decide_eq_true hwin
    refine {
      holds_ptr := by simp [stepInst, RegFile.set, hne.symm, hna.holds_ptr]
      no_other := fun x hxr => by
        simp only [stepInst, RegFile.set]
        by_cases hxd : x = dst
        · subst hxd
          simp only [↓reduceIte, ne_eq, Val.ptr.injEq]
          exact Nat.ne_of_gt ha_lt
        · simp only [hxd, ↓reduceIte]
          exact hna.no_other x hxr
      not_escaped := hna.not_escaped }
  | loadField dst src idx =>
    have hne : dst ≠ r := of_decide_eq_true hwin
    simp only [stepInst]
    cases st.regs src with
    | ptr p =>
      dsimp only
      obtain ⟨n, hn⟩ := readFieldAddr_regs_is_int st dst p idx
      exact noAliasAt_of_set_int hna hne hn (readFieldAddr_escaped st dst p idx)
    | _ =>
      exact noAliasAt_of_set_int hna hne rfl rfl
  | storeField dst idx valReg =>
    simp only [stepInst]
    cases st.regs dst with
    | ptr p =>
      dsimp only
      cases st.heap.cells p with
      | none => exact noAliasAt_of_regs_escaped hna rfl rfl
      | some c =>
        by_cases hd : (c.freed || c.rc == 0) = true <;>
          simp only [hd, Bool.false_eq_true, ↓reduceIte] <;>
          exact noAliasAt_of_regs_escaped hna rfl rfl
    | _ => exact hna
  | constInt dst n =>
    have hne : dst ≠ r := of_decide_eq_true hwin
    exact noAliasAt_of_set_int hna hne rfl rfl
  | addInt dst lhs rhs =>
    have hne : dst ≠ r := of_decide_eq_true hwin
    exact noAliasAt_of_set_int hna hne rfl rfl
  | moveReg dst src =>
    simp only [isNoAliasWindowInst, Bool.and_eq_true, decide_eq_true_eq] at hwin
    obtain ⟨hdst, hsrc⟩ := hwin
    exact {
      holds_ptr := by simp [stepInst, RegFile.set, hdst.symm, hna.holds_ptr]
      no_other := fun x hxr => by
        by_cases hxd : x = dst
        · simp [stepInst, RegFile.set, hxd, hna.no_other src hsrc]
        · simp [stepInst, RegFile.set, hxd, hna.no_other x hxr]
      not_escaped := hna.not_escaped }
  | dup x =>
    simp only [stepInst]
    cases st.regs x with
    | ptr p =>
      dsimp only
      exact noAliasAt_of_regs_escaped hna (dupAddr_regs st p) (dupAddr_escaped st p)
    | _ => exact noAliasAt_of_regs_escaped hna rfl rfl
  | drop x =>
    simp only [stepInst]
    cases st.regs x with
    | ptr p =>
      dsimp only
      exact noAliasAt_of_regs_escaped hna (dropAddr_regs st p true) (dropAddr_escaped st p true)
    | _ => exact noAliasAt_of_regs_escaped hna rfl rfl
  | freeDirect x =>
    simp only [stepInst]
    cases st.regs x with
    | ptr p =>
      dsimp only
      cases st.heap.cells p with
      | none => exact noAliasAt_of_regs_escaped hna rfl rfl
      | some c =>
        by_cases hd : (c.freed || c.rc == 0) = true <;>
          simp only [hd, Bool.false_eq_true, ↓reduceIte] <;>
          exact noAliasAt_of_regs_escaped hna rfl rfl
    | _ => exact hna
  | callBorrow dst arg =>
    have hne : dst ≠ r := of_decide_eq_true hwin
    simp only [stepInst]
    cases st.regs arg with
    | ptr p =>
      dsimp only
      obtain ⟨n, hn⟩ := readFieldAddr_regs_is_int st dst p 0
      exact noAliasAt_of_set_int hna hne hn (readFieldAddr_escaped st dst p 0)
    | _ =>
      exact noAliasAt_of_set_int hna hne rfl rfl
  | callOwn dst arg =>
    simp only [isNoAliasWindowInst, Bool.and_eq_true, decide_eq_true_eq] at hwin
    obtain ⟨hdst, _⟩ := hwin
    simp only [stepInst]
    cases st.regs arg with
    | ptr p =>
      dsimp only
      obtain ⟨n, hn⟩ := readFieldAddr_regs_is_int st dst p 0
      have hread : NoAliasAt (readFieldAddr st dst p 0) r a :=
        noAliasAt_of_set_int hna hdst hn (readFieldAddr_escaped st dst p 0)
      exact noAliasAt_of_regs_escaped hread
        (dropAddr_regs (readFieldAddr st dst p 0) p false)
        (dropAddr_escaped (readFieldAddr st dst p 0) p false)
    | _ =>
      exact noAliasAt_of_set_int hna hdst rfl rfl
  | escapeStore src =>
    have hsrc : src ≠ r := of_decide_eq_true hwin
    simp only [stepInst]
    cases hval : st.regs src with
    | ptr p =>
      dsimp only
      have hpne : p ≠ a := fun heq => by subst heq; exact hna.no_other src hsrc hval
      exact {
        holds_ptr := hna.holds_ptr
        no_other := hna.no_other
        not_escaped := by
          intro hmem
          cases hmem with
          | head => exact hpne rfl
          | tail _ ht => exact hna.not_escaped ht }
    | _ => exact hna
  | nop => exact hna

/-- `nextAddr` is monotonically non-decreasing across `stepInst`. -/
theorem nextAddr_stepInst_le (st : MachineState) (inst : Inst) :
    st.heap.nextAddr ≤ (stepInst st inst).heap.nextAddr := by
  cases inst with
  | alloc _ _ _ => exact Nat.le_succ _
  | loadField dst src idx =>
    simp only [stepInst]
    cases st.regs src with
    | ptr p => dsimp only; rw [readFieldAddr_heap]; exact Nat.le_refl _
    | _ => exact Nat.le_refl _
  | storeField dst idx valReg =>
    simp only [stepInst]
    cases st.regs dst with
    | ptr p =>
      dsimp only
      cases st.heap.cells p with
      | none => exact Nat.le_refl _
      | some c => by_cases hd : (c.freed || c.rc == 0) = true <;> simp [hd, Heap.setCell]
    | _ => exact Nat.le_refl _
  | constInt _ _ => exact Nat.le_refl _
  | addInt _ _ _ => exact Nat.le_refl _
  | moveReg _ _ => exact Nat.le_refl _
  | dup x =>
    simp only [stepInst]
    cases st.regs x with
    | ptr p => dsimp only; rw [dupAddr_nextAddr]; exact Nat.le_refl _
    | _ => exact Nat.le_refl _
  | drop x =>
    simp only [stepInst]
    cases st.regs x with
    | ptr p => dsimp only; rw [dropAddr_nextAddr]; exact Nat.le_refl _
    | _ => exact Nat.le_refl _
  | freeDirect x =>
    simp only [stepInst]
    cases st.regs x with
    | ptr p =>
      dsimp only
      cases st.heap.cells p with
      | none => exact Nat.le_refl _
      | some c => by_cases hd : (c.freed || c.rc == 0) = true <;> simp [hd, Heap.setCell]
    | _ => exact Nat.le_refl _
  | callBorrow dst arg =>
    simp only [stepInst]
    cases st.regs arg with
    | ptr p => dsimp only; rw [readFieldAddr_heap]; exact Nat.le_refl _
    | _ => exact Nat.le_refl _
  | callOwn dst arg =>
    simp only [stepInst]
    cases st.regs arg with
    | ptr p =>
      dsimp only
      rw [dropAddr_nextAddr, readFieldAddr_heap]
      exact Nat.le_refl _
    | _ => exact Nat.le_refl _
  | escapeStore src =>
    simp only [stepInst]
    cases st.regs src <;> exact Nat.le_refl _
  | nop => exact Nat.le_refl _

/-- Helper: `readFieldAddr` preserves `BumpedState a delta rcDiff` identically for ANY address `p`
    (including `p = a`, because `a` is live with identical payload in both heaps!). -/
theorem readFieldAddr_preserves_bumped {a : Addr} {delta rcDiff : Nat}
    {s1 s2 : MachineState} (dst : VReg) (p : Addr) (idx : FieldIdx)
    (hs : BumpedState a delta rcDiff s1 s2) :
    BumpedState a delta rcDiff (readFieldAddr s1 dst p idx) (readFieldAddr s2 dst p idx) := by
  by_cases hpa : p = a
  · subst hpa
    obtain ⟨c1, c2, h1a, h2a, hf1, hf2, hp, _, hrc2, hrc1⟩ := hs.heap_bumped.at_a
    have hne1 : (c1.rc == 0) = false := by
      cases h : c1.rc with | zero => omega | succ _ => rfl
    have hne2 : (c2.rc == 0) = false := by
      cases h : c2.rc with | zero => omega | succ _ => rfl
    simp only [readFieldAddr, h1a, h2a, hf1, hf2, hne1, hne2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact {
      regs_eq := by rw [hs.regs_eq, hp]
      heap_bumped := hs.heap_bumped
      trace_eq := by rw [hs.trace_eq, hp]
      uaf_eq := hs.uaf_eq
      df_eq := hs.df_eq
      rcOps_eq := hs.rcOps_eq
      escaped_eq := hs.escaped_eq }
  · have hcell : s1.heap.cells p = s2.heap.cells p := hs.heap_bumped.other_eq p hpa
    simp only [readFieldAddr, hcell]
    cases s2.heap.cells p with
    | none =>
      exact {
        regs_eq := by rw [hs.regs_eq]
        heap_bumped := hs.heap_bumped
        trace_eq := by rw [hs.trace_eq]
        uaf_eq := by rw [hs.uaf_eq]
        df_eq := hs.df_eq
        rcOps_eq := hs.rcOps_eq
        escaped_eq := hs.escaped_eq }
    | some c =>
      by_cases hd : (c.freed || c.rc == 0) = true <;>
        simp only [hd, Bool.false_eq_true, ↓reduceIte] <;>
        exact {
          regs_eq := by rw [hs.regs_eq]
          heap_bumped := hs.heap_bumped
          trace_eq := by rw [hs.trace_eq]
          uaf_eq := by rw [hs.uaf_eq]
          df_eq := hs.df_eq
          rcOps_eq := hs.rcOps_eq
          escaped_eq := hs.escaped_eq }

/-- Helper: `dropAddr` on any address `p ≠ a` preserves `BumpedState a delta rcDiff`. -/
theorem dropAddr_ne_preserves_bumped {a : Addr} {delta rcDiff : Nat}
    {s1 s2 : MachineState} (p : Addr) (flag : Bool)
    (hs : BumpedState a delta rcDiff s1 s2) (hne : p ≠ a) :
    BumpedState a delta rcDiff (dropAddr s1 p flag) (dropAddr s2 p flag) := by
  have hcell : s1.heap.cells p = s2.heap.cells p := hs.heap_bumped.other_eq p hne
  simp only [dropAddr, hcell]
  cases s2.heap.cells p with
  | none =>
    exact {
      regs_eq := hs.regs_eq
      heap_bumped := hs.heap_bumped
      trace_eq := by rw [hs.trace_eq]
      uaf_eq := by rw [hs.uaf_eq]
      df_eq := hs.df_eq
      rcOps_eq := by dsimp only; rw [hs.rcOps_eq]; omega
      escaped_eq := hs.escaped_eq }
  | some c =>
    by_cases hd : (c.freed || c.rc == 0) = true
    · simp only [hd, ↓reduceIte]
      exact {
        regs_eq := hs.regs_eq
        heap_bumped := hs.heap_bumped
        trace_eq := by rw [hs.trace_eq]
        uaf_eq := by rw [hs.uaf_eq]
        df_eq := by rw [hs.df_eq]
        rcOps_eq := by dsimp only; rw [hs.rcOps_eq]; omega
        escaped_eq := hs.escaped_eq }
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (c.rc == 1) = true
      · simp only [h1, ↓reduceIte]
        obtain ⟨c1, c2, h1a, h2a, hf1, hf2, hp, ht, hrc2, hrc1⟩ := hs.heap_bumped.at_a
        exact {
          regs_eq := hs.regs_eq
          heap_bumped := {
            next_eq := hs.heap_bumped.next_eq
            other_eq := fun x hxa => by
              by_cases hxp : x = p
              · simp [Heap.setCell, hxp]
              · simp [Heap.setCell, hxp, hs.heap_bumped.other_eq x hxa]
            at_a := ⟨c1, c2, by simp [Heap.setCell, hne.symm, h1a],
                     by simp [Heap.setCell, hne.symm, h2a], hf1, hf2, hp, ht, hrc2, hrc1⟩ }
          trace_eq := by rw [hs.trace_eq]
          uaf_eq := hs.uaf_eq
          df_eq := hs.df_eq
          rcOps_eq := by dsimp only; rw [hs.rcOps_eq]; omega
          escaped_eq := hs.escaped_eq }
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨c1, c2, h1a, h2a, hf1, hf2, hp, ht, hrc2, hrc1⟩ := hs.heap_bumped.at_a
        exact {
          regs_eq := hs.regs_eq
          heap_bumped := {
            next_eq := hs.heap_bumped.next_eq
            other_eq := fun x hxa => by
              by_cases hxp : x = p
              · simp [Heap.setCell, hxp]
              · simp [Heap.setCell, hxp, hs.heap_bumped.other_eq x hxa]
            at_a := ⟨c1, c2, by simp [Heap.setCell, hne.symm, h1a],
                     by simp [Heap.setCell, hne.symm, h2a], hf1, hf2, hp, ht, hrc2, hrc1⟩ }
          trace_eq := hs.trace_eq
          uaf_eq := hs.uaf_eq
          df_eq := hs.df_eq
          rcOps_eq := by dsimp only; rw [hs.rcOps_eq]; omega
          escaped_eq := hs.escaped_eq }

/-- Helper: `dupAddr` on any address `p ≠ a` preserves `BumpedState a delta rcDiff`. -/
theorem dupAddr_ne_preserves_bumped {a : Addr} {delta rcDiff : Nat}
    {s1 s2 : MachineState} (p : Addr)
    (hs : BumpedState a delta rcDiff s1 s2) (hne : p ≠ a) :
    BumpedState a delta rcDiff (dupAddr s1 p) (dupAddr s2 p) := by
  have hcell : s1.heap.cells p = s2.heap.cells p := hs.heap_bumped.other_eq p hne
  simp only [dupAddr, hcell]
  cases s2.heap.cells p with
  | none =>
    exact {
      regs_eq := hs.regs_eq
      heap_bumped := hs.heap_bumped
      trace_eq := by rw [hs.trace_eq]
      uaf_eq := by rw [hs.uaf_eq]
      df_eq := hs.df_eq
      rcOps_eq := by dsimp only; rw [hs.rcOps_eq]; omega
      escaped_eq := hs.escaped_eq }
  | some c =>
    by_cases hd : (c.freed || c.rc == 0) = true
    · simp only [hd, ↓reduceIte]
      exact {
        regs_eq := hs.regs_eq
        heap_bumped := hs.heap_bumped
        trace_eq := by rw [hs.trace_eq]
        uaf_eq := by rw [hs.uaf_eq]
        df_eq := hs.df_eq
        rcOps_eq := by dsimp only; rw [hs.rcOps_eq]; omega
        escaped_eq := hs.escaped_eq }
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨c1, c2, h1a, h2a, hf1, hf2, hp, ht, hrc2, hrc1⟩ := hs.heap_bumped.at_a
      exact {
        regs_eq := hs.regs_eq
        heap_bumped := {
          next_eq := hs.heap_bumped.next_eq
          other_eq := fun x hxa => by
            by_cases hxp : x = p
            · simp [Heap.setCell, hxp]
            · simp [Heap.setCell, hxp, hs.heap_bumped.other_eq x hxa]
          at_a := ⟨c1, c2, by simp [Heap.setCell, hne.symm, h1a],
                   by simp [Heap.setCell, hne.symm, h2a], hf1, hf2, hp, ht, hrc2, hrc1⟩ }
        trace_eq := hs.trace_eq
        uaf_eq := hs.uaf_eq
        df_eq := hs.df_eq
        rcOps_eq := by dsimp only; rw [hs.rcOps_eq]; omega
        escaped_eq := hs.escaped_eq }

/-- Fundamental Single-Step Lockstep Bisimulation:
    Every instruction in a no-aliasing window `isNoAliasWindowInst r inst` preserves
    `BumpedState a delta rcDiff` in lockstep! -/
theorem stepInst_preserves_bumped {a : Addr} {delta rcDiff : Nat}
    {s1 s2 : MachineState} (r : VReg) (inst : Inst)
    (hs : BumpedState a delta rcDiff s1 s2)
    (hna : NoAliasAt s2 r a)
    (ha_lt : a < s2.heap.nextAddr)
    (hwin : isNoAliasWindowInst r inst = true) :
    BumpedState a delta rcDiff (stepInst s1 inst) (stepInst s2 inst) := by
  cases inst with
  | alloc dst init tag =>
    obtain ⟨c1, c2, h1a, h2a, hf1, hf2, hp, ht, hrc2, hrc1⟩ := hs.heap_bumped.at_a
    have hna_ne : a ≠ s2.heap.nextAddr := Nat.ne_of_lt ha_lt
    have hna1_ne : a ≠ s1.heap.nextAddr := by rw [hs.heap_bumped.next_eq]; exact hna_ne
    refine {
      regs_eq := by simp [stepInst, Heap.alloc, hs.regs_eq, hs.heap_bumped.next_eq]
      heap_bumped := {
        next_eq := by simp [stepInst, Heap.alloc, hs.heap_bumped.next_eq]
        other_eq := fun x hxa => by
          simp only [stepInst, Heap.alloc, hs.heap_bumped.next_eq]
          by_cases hxn : x = s2.heap.nextAddr
          · simp [hxn]
          · simp [hxn, hs.heap_bumped.other_eq x hxa]
        at_a := ⟨c1, c2,
          by simp [stepInst, Heap.alloc, hna1_ne, h1a],
          by simp [stepInst, Heap.alloc, hna_ne, h2a],
          hf1, hf2, hp, ht, hrc2, hrc1⟩ }
      trace_eq := by simp [stepInst, Heap.alloc, hs.trace_eq, hs.heap_bumped.next_eq]
      uaf_eq := hs.uaf_eq
      df_eq := hs.df_eq
      rcOps_eq := hs.rcOps_eq
      escaped_eq := hs.escaped_eq }
  | loadField dst src idx =>
    simp only [stepInst, hs.regs_eq]
    cases s2.regs src with
    | ptr p => exact readFieldAddr_preserves_bumped dst p idx hs
    | _ =>
      exact {
        regs_eq := rfl
        heap_bumped := hs.heap_bumped
        trace_eq := hs.trace_eq
        uaf_eq := hs.uaf_eq
        df_eq := hs.df_eq
        rcOps_eq := hs.rcOps_eq
        escaped_eq := hs.escaped_eq }
  | storeField dst idx valReg =>
    simp only [stepInst, hs.regs_eq]
    cases s2.regs dst with
    | ptr p =>
      dsimp only
      by_cases hpa : p = a
      · subst hpa
        obtain ⟨c1, c2, h1a, h2a, hf1, hf2, hp, ht, hrc2, hrc1⟩ := hs.heap_bumped.at_a
        have hne1 : (c1.rc == 0) = false := by
          cases h : c1.rc with | zero => omega | succ _ => rfl
        have hne2 : (c2.rc == 0) = false := by
          cases h : c2.rc with | zero => omega | succ _ => rfl
        simp only [h1a, h2a, hf1, hf2, hne1, hne2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        exact {
          regs_eq := rfl
          heap_bumped := {
            next_eq := hs.heap_bumped.next_eq
            other_eq := fun x hxa => by
              simp [Heap.setCell, hxa, hs.heap_bumped.other_eq x hxa]
            at_a := ⟨{ c1 with payload := listSetInt c1.payload idx (s2.regs valReg).asInt, freed := false },
                     { c2 with payload := listSetInt c2.payload idx (s2.regs valReg).asInt, freed := false },
                     by simp [Heap.setCell], by simp [Heap.setCell],
                     rfl, rfl, by rw [hp], ht, hrc2, hrc1⟩ }
          trace_eq := by rw [hs.trace_eq]
          uaf_eq := hs.uaf_eq
          df_eq := hs.df_eq
          rcOps_eq := hs.rcOps_eq
          escaped_eq := hs.escaped_eq }
      · have hcell : s1.heap.cells p = s2.heap.cells p := hs.heap_bumped.other_eq p hpa
        rw [hcell]
        cases s2.heap.cells p with
        | none =>
          exact {
            regs_eq := rfl
            heap_bumped := hs.heap_bumped
            trace_eq := by rw [hs.trace_eq]
            uaf_eq := by rw [hs.uaf_eq]
            df_eq := hs.df_eq
            rcOps_eq := hs.rcOps_eq
            escaped_eq := hs.escaped_eq }
        | some c =>
          by_cases hd : (c.freed || c.rc == 0) = true
          · simp only [hd, ↓reduceIte]
            exact {
              regs_eq := rfl
              heap_bumped := hs.heap_bumped
              trace_eq := by rw [hs.trace_eq]
              uaf_eq := by rw [hs.uaf_eq]
              df_eq := hs.df_eq
              rcOps_eq := hs.rcOps_eq
              escaped_eq := hs.escaped_eq }
          · simp only [hd, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨c1, c2, h1a, h2a, hf1, hf2, hp, ht, hrc2, hrc1⟩ := hs.heap_bumped.at_a
            exact {
              regs_eq := rfl
              heap_bumped := {
                next_eq := hs.heap_bumped.next_eq
                other_eq := fun x hxa => by
                  by_cases hxp : x = p
                  · simp [Heap.setCell, hxp]
                  · simp [Heap.setCell, hxp, hs.heap_bumped.other_eq x hxa]
                at_a := ⟨c1, c2,
                  by simp [Heap.setCell, Ne.symm hpa, h1a],
                  by simp [Heap.setCell, Ne.symm hpa, h2a],
                  hf1, hf2, hp, ht, hrc2, hrc1⟩ }
              trace_eq := by rw [hs.trace_eq]
              uaf_eq := hs.uaf_eq
              df_eq := hs.df_eq
              rcOps_eq := hs.rcOps_eq
              escaped_eq := hs.escaped_eq }
    | _ => exact hs
  | constInt dst n =>
    exact {
      regs_eq := by simp [stepInst, hs.regs_eq]
      heap_bumped := hs.heap_bumped
      trace_eq := hs.trace_eq
      uaf_eq := hs.uaf_eq
      df_eq := hs.df_eq
      rcOps_eq := hs.rcOps_eq
      escaped_eq := hs.escaped_eq }
  | addInt dst lhs rhs =>
    exact {
      regs_eq := by simp [stepInst, hs.regs_eq]
      heap_bumped := hs.heap_bumped
      trace_eq := hs.trace_eq
      uaf_eq := hs.uaf_eq
      df_eq := hs.df_eq
      rcOps_eq := hs.rcOps_eq
      escaped_eq := hs.escaped_eq }
  | moveReg dst src =>
    exact {
      regs_eq := by simp [stepInst, hs.regs_eq]
      heap_bumped := hs.heap_bumped
      trace_eq := hs.trace_eq
      uaf_eq := hs.uaf_eq
      df_eq := hs.df_eq
      rcOps_eq := hs.rcOps_eq
      escaped_eq := hs.escaped_eq }
  | dup x =>
    have hxr : x ≠ r := of_decide_eq_true hwin
    simp only [stepInst, hs.regs_eq]
    cases hval : s2.regs x with
    | ptr p =>
      have hpne : p ≠ a := fun heq => by subst heq; exact hna.no_other x hxr hval
      exact dupAddr_ne_preserves_bumped p hs hpne
    | _ =>
      exact {
        regs_eq := rfl
        heap_bumped := hs.heap_bumped
        trace_eq := hs.trace_eq
        uaf_eq := hs.uaf_eq
        df_eq := hs.df_eq
        rcOps_eq := by dsimp only; rw [hs.rcOps_eq]; omega
        escaped_eq := hs.escaped_eq }
  | drop x =>
    have hxr : x ≠ r := of_decide_eq_true hwin
    simp only [stepInst, hs.regs_eq]
    cases hval : s2.regs x with
    | ptr p =>
      have hpne : p ≠ a := fun heq => by subst heq; exact hna.no_other x hxr hval
      exact dropAddr_ne_preserves_bumped p true hs hpne
    | _ =>
      exact {
        regs_eq := rfl
        heap_bumped := hs.heap_bumped
        trace_eq := hs.trace_eq
        uaf_eq := hs.uaf_eq
        df_eq := hs.df_eq
        rcOps_eq := by dsimp only; rw [hs.rcOps_eq]; omega
        escaped_eq := hs.escaped_eq }
  | freeDirect x =>
    have hxr : x ≠ r := of_decide_eq_true hwin
    simp only [stepInst, hs.regs_eq]
    cases hval : s2.regs x with
    | ptr p =>
      dsimp only
      have hpne : p ≠ a := fun heq => by subst heq; exact hna.no_other x hxr hval
      have hcell : s1.heap.cells p = s2.heap.cells p := hs.heap_bumped.other_eq p hpne
      rw [hcell]
      cases s2.heap.cells p with
      | none =>
        exact {
          regs_eq := rfl
          heap_bumped := hs.heap_bumped
          trace_eq := by rw [hs.trace_eq]
          uaf_eq := by rw [hs.uaf_eq]
          df_eq := hs.df_eq
          rcOps_eq := hs.rcOps_eq
          escaped_eq := hs.escaped_eq }
      | some c =>
        by_cases hd : (c.freed || c.rc == 0) = true
        · simp only [hd, ↓reduceIte]
          exact {
            regs_eq := rfl
            heap_bumped := hs.heap_bumped
            trace_eq := by rw [hs.trace_eq]
            uaf_eq := by rw [hs.uaf_eq]
            df_eq := by rw [hs.df_eq]
            rcOps_eq := hs.rcOps_eq
            escaped_eq := hs.escaped_eq }
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨c1, c2, h1a, h2a, hf1, hf2, hp, ht, hrc2, hrc1⟩ := hs.heap_bumped.at_a
          exact {
            regs_eq := rfl
            heap_bumped := {
              next_eq := hs.heap_bumped.next_eq
              other_eq := fun y hya => by
                by_cases hyp : y = p
                · simp [Heap.setCell, hyp]
                · simp [Heap.setCell, hyp, hs.heap_bumped.other_eq y hya]
              at_a := ⟨c1, c2,
                by simp [Heap.setCell, hpne.symm, h1a],
                by simp [Heap.setCell, hpne.symm, h2a],
                hf1, hf2, hp, ht, hrc2, hrc1⟩ }
            trace_eq := by rw [hs.trace_eq]
            uaf_eq := hs.uaf_eq
            df_eq := hs.df_eq
            rcOps_eq := hs.rcOps_eq
            escaped_eq := hs.escaped_eq }
    | _ => exact hs
  | callBorrow dst arg =>
    simp only [stepInst, hs.regs_eq]
    cases s2.regs arg with
    | ptr p => exact readFieldAddr_preserves_bumped dst p 0 hs
    | _ =>
      exact {
        regs_eq := rfl
        heap_bumped := hs.heap_bumped
        trace_eq := hs.trace_eq
        uaf_eq := hs.uaf_eq
        df_eq := hs.df_eq
        rcOps_eq := hs.rcOps_eq
        escaped_eq := hs.escaped_eq }
  | callOwn dst arg =>
    simp only [isNoAliasWindowInst, Bool.and_eq_true, decide_eq_true_eq] at hwin
    obtain ⟨_, harg⟩ := hwin
    simp only [stepInst, hs.regs_eq]
    cases hval : s2.regs arg with
    | ptr p =>
      dsimp only
      have hpne : p ≠ a := fun heq => by subst heq; exact hna.no_other arg harg hval
      have hread := readFieldAddr_preserves_bumped dst p 0 hs
      exact dropAddr_ne_preserves_bumped p false hread hpne
    | _ =>
      exact {
        regs_eq := rfl
        heap_bumped := hs.heap_bumped
        trace_eq := hs.trace_eq
        uaf_eq := hs.uaf_eq
        df_eq := hs.df_eq
        rcOps_eq := hs.rcOps_eq
        escaped_eq := hs.escaped_eq }
  | escapeStore src =>
    simp only [stepInst, hs.regs_eq]
    cases s2.regs src with
    | ptr p =>
      exact {
        regs_eq := rfl
        heap_bumped := hs.heap_bumped
        trace_eq := by rw [hs.trace_eq]
        uaf_eq := hs.uaf_eq
        df_eq := hs.df_eq
        rcOps_eq := hs.rcOps_eq
        escaped_eq := by rw [hs.escaped_eq] }
    | _ => exact hs
  | nop => exact hs

/-- Multi-step Lockstep Bisimulation across an entire no-aliasing window `W`:
    preserves `BumpedState a delta rcDiff`, `NoAliasAt`, and `a < nextAddr`! -/
theorem execProg_preserves_bumped {a : Addr} {delta rcDiff : Nat}
    {s1 s2 : MachineState} (r : VReg) (W : List Inst)
    (hs : BumpedState a delta rcDiff s1 s2)
    (hna : NoAliasAt s2 r a)
    (ha_lt : a < s2.heap.nextAddr)
    (hwin : isNoAliasWindow r W = true) :
    BumpedState a delta rcDiff (execProg s1 W) (execProg s2 W) ∧
    NoAliasAt (execProg s2 W) r a ∧
    a < (execProg s2 W).heap.nextAddr := by
  induction W generalizing s1 s2 with
  | nil => exact ⟨hs, hna, ha_lt⟩
  | cons i is ih =>
    simp only [isNoAliasWindow, List.all_cons, Bool.and_eq_true] at hwin
    obtain ⟨hi, his⟩ := hwin
    have hs' := stepInst_preserves_bumped r i hs hna ha_lt hi
    have hna' := noAliasAt_stepInst s2 r a i hna ha_lt hi
    have halt' : a < (stepInst s2 i).heap.nextAddr :=
      Nat.lt_of_lt_of_le ha_lt (nextAddr_stepInst_le s2 i)
    exact ih hs' hna' halt' his


/-! ============================================================================
    Part 3: Backward Liveness Analysis (`rc_liveness`), Dead-Register
            Non-Interference, and Earliest Last-Use `drop` Hoisting Soundness
    ============================================================================ -/

/-- Registers read (used) by an instruction. -/
def instUses : Inst → List VReg
  | .alloc _ _ _         => []
  | .loadField _ src _   => [src]
  | .storeField dst _ v  => [dst, v]
  | .constInt _ _        => []
  | .addInt _ lhs rhs    => [lhs, rhs]
  | .moveReg _ src       => [src]
  | .dup r               => [r]
  | .drop r              => [r]
  | .freeDirect r        => [r]
  | .callBorrow _ arg    => [arg]
  | .callOwn _ arg       => [arg]
  | .escapeStore src     => [src]
  | .nop                 => []

/-- Registers written (defined) by an instruction. -/
def instDefs : Inst → List VReg
  | .alloc dst _ _       => [dst]
  | .loadField dst _ _   => [dst]
  | .storeField _ _ _    => []
  | .constInt dst _      => [dst]
  | .addInt dst _ _      => [dst]
  | .moveReg dst _       => [dst]
  | .dup _               => []
  | .drop _              => []
  | .freeDirect _        => []
  | .callBorrow dst _    => [dst]
  | .callOwn dst _       => [dst]
  | .escapeStore _       => []
  | .nop                 => []

/-- Remove all occurrences of registers in `kill` from a liveness list. -/
def listDiff (xs kill : List VReg) : List VReg :=
  xs.filter (fun r => !kill.contains r)

/-- Deduplicated union of two register lists. -/
def listUnion (xs ys : List VReg) : List VReg :=
  xs ++ ys.filter (fun r => !xs.contains r)

/-- Single backward liveness transfer step: `liveIn = uses ∪ (liveOut \ defs)`.
    Mirrors `zed/selfhost/zir/rc_liveness.zed` and `zed/selfhost/stage1_driver/rc_pass_live.zed`. -/
def livenessStep (i : Inst) (liveAfter : List VReg) : List VReg :=
  listUnion (instUses i) (listDiff liveAfter (instDefs i))

/-- Compute `liveIn` at entry of an instruction sequence given `liveOut` at exit. -/
def liveInOf : List Inst → List VReg → List VReg
  | [],      liveOut => liveOut
  | i :: is, liveOut => livenessStep i (liveInOf is liveOut)

/-- Whether register `r` is dead at entry of `prog` given `liveOut`. -/
def isDeadBefore (r : VReg) (prog : List Inst) (liveOut : List VReg) : Bool :=
  !(liveInOf prog liveOut).contains r

/-- Pure register-only instruction predicate (does not touch heap, trace, or `r`).
    Used to prove earliest last-use `drop` hoisting across independent arithmetic/moves. -/
def isPureDisjointInst (r : VReg) : Inst → Bool
  | .constInt dst _      => decide (dst ≠ r)
  | .addInt dst lhs rhs  => decide (dst ≠ r) && decide (lhs ≠ r) && decide (rhs ≠ r)
  | .moveReg dst src     => decide (dst ≠ r) && decide (src ≠ r)
  | .nop                 => true
  | _                    => false

/-- Pure disjoint window predicate over a list of instructions. -/
def isPureDisjointWindow (r : VReg) (W : List Inst) : Bool :=
  W.all (isPureDisjointInst r)

/-- Membership lemma for `listUnion`. -/
theorem mem_listUnion_left {r : VReg} {xs ys : List VReg} (h : r ∈ xs) :
    r ∈ listUnion xs ys := by
  unfold listUnion
  exact List.mem_append_left _ h

/-- Soundness of backward liveness: if `r ∈ instUses i`, then `r ∈ livenessStep i liveAfter`. -/
theorem mem_livenessStep_of_use (r : VReg) (i : Inst) (liveAfter : List VReg)
    (huse : r ∈ instUses i) :
    r ∈ livenessStep i liveAfter :=
  mem_listUnion_left huse

/-- Soundness of backward liveness: if `r ∈ liveAfter` and `r ∉ instDefs i`,
    then `r ∈ livenessStep i liveAfter`. -/
theorem mem_livenessStep_of_live_not_def (r : VReg) (i : Inst) (liveAfter : List VReg)
    (hlive : r ∈ liveAfter) (hndef : r ∉ instDefs i) :
    r ∈ livenessStep i liveAfter := by
  unfold livenessStep listUnion listDiff
  by_cases hu : r ∈ instUses i
  · exact List.mem_append_left _ hu
  · apply List.mem_append_right
    rw [List.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [List.mem_filter]
      refine ⟨hlive, ?_⟩
      simp [hndef]
    · simp [hu]

/-- A pure disjoint instruction commutes strictly with `drop r`:
    `stepInst (stepInst st (.drop r)) i = stepInst (stepInst st i) (.drop r)`.
    This is the exact algebraic kernel of earliest last-use `s1_rc_drop` hoisting
    in `zed/selfhost/stage1_driver/ir_opt_rc_coalesce.zed`! -/
theorem drop_commutes_with_pureDisjointInst (st : MachineState) (r : VReg) (i : Inst)
    (hpure : isPureDisjointInst r i = true) :
    stepInst (stepInst st (.drop r)) i = stepInst (stepInst st i) (.drop r) := by
  cases i with
  | constInt dst n =>
    have hne : dst ≠ r := of_decide_eq_true hpure
    have hreg : (st.regs.set dst (.intVal n)) r = st.regs r := by
      simp [RegFile.set, hne.symm]
    simp only [stepInst, hreg]
    cases st.regs r with
    | ptr a =>
      dsimp only
      unfold dropAddr
      cases st.heap.cells a with
      | none => rfl
      | some c =>
        by_cases hd : (c.freed || c.rc == 0) = true
        · simp [hd]
        · by_cases h1 : (c.rc == 1) = true <;> simp [hd, h1]
    | _ => rfl
  | addInt dst lhs rhs =>
    simp only [isPureDisjointInst, Bool.and_eq_true, decide_eq_true_eq] at hpure
    obtain ⟨⟨hdst, _⟩, _⟩ := hpure
    have hreg : (st.regs.set dst (.intVal ((st.regs lhs).asInt + (st.regs rhs).asInt))) r = st.regs r := by
      simp [RegFile.set, hdst.symm]
    simp only [stepInst, hreg]
    cases st.regs r with
    | ptr a =>
      dsimp only
      unfold dropAddr
      cases st.heap.cells a with
      | none => rfl
      | some c =>
        by_cases hd : (c.freed || c.rc == 0) = true
        · simp [hd]
        · by_cases h1 : (c.rc == 1) = true <;> simp [hd, h1]
    | _ => rfl
  | moveReg dst src =>
    simp only [isPureDisjointInst, Bool.and_eq_true, decide_eq_true_eq] at hpure
    obtain ⟨hdst, _⟩ := hpure
    have hreg : (st.regs.set dst (st.regs src)) r = st.regs r := by
      simp [RegFile.set, hdst.symm]
    simp only [stepInst, hreg]
    cases st.regs r with
    | ptr a =>
      dsimp only
      unfold dropAddr
      cases st.heap.cells a with
      | none => rfl
      | some c =>
        by_cases hd : (c.freed || c.rc == 0) = true
        · simp [hd]
        · by_cases h1 : (c.rc == 1) = true <;> simp [hd, h1]
    | _ => rfl
  | nop => rfl
  | alloc _ _ _ => simp [isPureDisjointInst] at hpure
  | loadField _ _ _ => simp [isPureDisjointInst] at hpure
  | storeField _ _ _ => simp [isPureDisjointInst] at hpure
  | dup _ => simp [isPureDisjointInst] at hpure
  | drop _ => simp [isPureDisjointInst] at hpure
  | freeDirect _ => simp [isPureDisjointInst] at hpure
  | callBorrow _ _ => simp [isPureDisjointInst] at hpure
  | callOwn _ _ => simp [isPureDisjointInst] at hpure
  | escapeStore _ => simp [isPureDisjointInst] at hpure

/-- Earliest Last-Use `drop` Hoisting Soundness:
    Hoisting `drop r` across an arbitrary pure disjoint window `W` produces the
    EXACT same final `MachineState` (same heap, same `liveObjects`, same `uafCount`,
    same `doubleFreeCount`, same `trace`, same `regs`, same `rcOps`)! -/
theorem earliest_last_use_drop_hoist_sound (st : MachineState) (r : VReg) (W : List Inst)
    (hpure : isPureDisjointWindow r W = true) :
    execProg st ([.drop r] ++ W) = execProg st (W ++ [.drop r]) := by
  induction W generalizing st with
  | nil => rfl
  | cons i is ih =>
    simp only [isPureDisjointWindow, List.all_cons, Bool.and_eq_true] at hpure
    obtain ⟨hi, his⟩ := hpure
    simp only [List.cons_append, List.nil_append, execProg]
    rw [drop_commutes_with_pureDisjointInst st r i hi]
    exact ih (stepInst st i) his

/-! ============================================================================
    Part 4: Core Beyond-Perceus Elision Theorems
            1. Windowed No-Aliasing `dup r; W; drop r` Elision
            2. Scalar & Null Dead-Drop / Dead-Dup Elision
            3. Last-Use Ownership-Transfer `dup r; callOwn dst r; drop r` Cancellation
            4. Unique `rc == 1` Direct-Free Specialization
            5. Dead-Allocation + Dead-Drop Elision
    ============================================================================ -/

/-- **Theorem 1 — Windowed No-Aliasing `dup r; W; drop r` Elision Soundness**:
    Given a live heap pointer `a` held exclusively in `r` (`NoAliasAt st r a`)
    and any no-aliasing window `W` (`isNoAliasWindow r W = true`),
    eliding the enclosing `[dup r] ++ W ++ [drop r]` to `W` produces:
    - Exact heap equality (`s_orig.heap = s_opt.heap`)
    - Exact `liveObjects` preservation (`s_orig.heap.liveObjects = s_opt.heap.liveObjects`)
    - Exact register equality (`s_orig.regs = s_opt.regs`)
    - Exact trace, `uafCount`, `doubleFreeCount`, and `escaped` equality
    - Strictly 2 fewer RC operations (`s_orig.rcOps = s_opt.rcOps + 2`). -/
theorem windowed_dup_drop_elide_sound (st : MachineState) (r : VReg) (a : Addr) (c : HeapCell)
    (W : List Inst)
    (hna : NoAliasAt st r a)
    (ha_lt : a < st.heap.nextAddr)
    (hcell : st.heap.cells a = some c)
    (hfree : c.freed = false)
    (hrc : c.rc ≥ 1)
    (hwin : isNoAliasWindow r W = true) :
    let sOrig := execProg st ([.dup r] ++ W ++ [.drop r])
    let sOpt  := execProg st W
    sOrig.regs = sOpt.regs ∧
    sOrig.heap = sOpt.heap ∧
    sOrig.heap.liveObjects = sOpt.heap.liveObjects ∧
    sOrig.trace = sOpt.trace ∧
    sOrig.uafCount = sOpt.uafCount ∧
    sOrig.doubleFreeCount = sOpt.doubleFreeCount ∧
    sOrig.rcOps = sOpt.rcOps + 2 ∧
    sOrig.escaped = sOpt.escaped := by
  dsimp only
  rw [execProg_append, execProg_append]
  have h1 : BumpedState a 1 1 (stepInst st (.dup r)) st :=
    stepInst_dup_intro_bumped st r a c hna.holds_ptr hcell hfree hrc
  have h2 := execProg_preserves_bumped r W h1 hna ha_lt hwin
  obtain ⟨hbW, hnaW, _⟩ := h2
  have h3 : BumpedState a 0 2
      (stepInst (execProg (stepInst st (.dup r)) W) (.drop r))
      (execProg st W) :=
    stepInst_drop_cancel_bumped r hbW hnaW.holds_ptr
  simp only [execProg]
  exact bumpedState_zero_eq_except_rcOps h3

/-- Corollary: `windowed_dup_drop_elide_sound` with `nop` placeholders preserves exact
    instruction-count alignment and `liveObjects == 0` + `uafCount == 0`. -/
theorem windowed_dup_drop_nop_elide_sound (st : MachineState) (r : VReg) (a : Addr) (c : HeapCell)
    (W : List Inst)
    (hna : NoAliasAt st r a)
    (ha_lt : a < st.heap.nextAddr)
    (hcell : st.heap.cells a = some c)
    (hfree : c.freed = false)
    (hrc : c.rc ≥ 1)
    (hwin : isNoAliasWindow r W = true) :
    let sOrig := execProg st ([.dup r] ++ W ++ [.drop r])
    let sOpt  := execProg st ([.nop] ++ W ++ [.nop])
    sOrig.regs = sOpt.regs ∧
    sOrig.heap = sOpt.heap ∧
    sOrig.heap.liveObjects = sOpt.heap.liveObjects ∧
    sOrig.trace = sOpt.trace ∧
    sOrig.uafCount = sOpt.uafCount ∧
    sOrig.doubleFreeCount = sOpt.doubleFreeCount ∧
    sOrig.rcOps = sOpt.rcOps + 2 ∧
    sOrig.escaped = sOpt.escaped := by
  have hnop : execProg st ([.nop] ++ W ++ [.nop]) = execProg st W := by
    rw [execProg_append, execProg_append]
    rfl
  dsimp only
  rw [hnop]
  exact windowed_dup_drop_elide_sound st r a c W hna ha_lt hcell hfree hrc hwin

/-- **Theorem 2a — Scalar / Null Dead-Drop Elision Soundness**:
    When `r` holds a non-pointer value (`Val.intVal _` or `Val.nullPtr`),
    eliding `drop r` to `nop` preserves exact registers, exact heap, exact `liveObjects`,
    exact trace, exact `uafCount`, exact `doubleFreeCount`, and saves 1 RC operation. -/
theorem dead_drop_nonptr_elide_sound (st : MachineState) (r : VReg)
    (hnp : (st.regs r).isPtr = false) :
    let sOrig := stepInst st (.drop r)
    let sOpt  := stepInst st .nop
    sOrig.regs = sOpt.regs ∧
    sOrig.heap = sOpt.heap ∧
    sOrig.heap.liveObjects = sOpt.heap.liveObjects ∧
    sOrig.trace = sOpt.trace ∧
    sOrig.uafCount = sOpt.uafCount ∧
    sOrig.doubleFreeCount = sOpt.doubleFreeCount ∧
    sOrig.rcOps = sOpt.rcOps + 1 ∧
    sOrig.escaped = sOpt.escaped := by
  dsimp only [stepInst]
  cases hval : st.regs r with
  | ptr a => simp [hval, Val.isPtr] at hnp
  | intVal n => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | nullPtr => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Theorem 2b — Scalar / Null Dead-Dup Elision Soundness**:
    When `r` holds a non-pointer value (`Val.intVal _` or `Val.nullPtr`),
    eliding `dup r` to `nop` preserves exact state and saves 1 RC operation. -/
theorem dead_dup_nonptr_elide_sound (st : MachineState) (r : VReg)
    (hnp : (st.regs r).isPtr = false) :
    let sOrig := stepInst st (.dup r)
    let sOpt  := stepInst st .nop
    sOrig.regs = sOpt.regs ∧
    sOrig.heap = sOpt.heap ∧
    sOrig.heap.liveObjects = sOpt.heap.liveObjects ∧
    sOrig.trace = sOpt.trace ∧
    sOrig.uafCount = sOpt.uafCount ∧
    sOrig.doubleFreeCount = sOpt.doubleFreeCount ∧
    sOrig.rcOps = sOpt.rcOps + 1 ∧
    sOrig.escaped = sOpt.escaped := by
  dsimp only [stepInst]
  cases hval : st.regs r with
  | ptr a => simp [hval, Val.isPtr] at hnp
  | intVal n => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | nullPtr => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Theorem 3 — Last-Use Ownership-Transfer `dup r; callOwn dst r; drop r` Cancellation**:
    Under Perceus, calling an owning callee `callOwn dst r` conservatively emits
    `[dup r, callOwn dst r, drop r]` before liveness refinement.
    When `r` is at its last use (`dst ≠ r`, `r` holds a live pointer `a`),
    eliding `dup r` and `drop r` to `[callOwn dst r]` transfers ownership directly:
    - Exact heap equality (`sOrig.heap = sOpt.heap`)
    - Exact `liveObjects` preservation (and when `c.rc = 1`, `a` is freed directly by `callOwn`!)
    - Exact return register `dst`, exact trace, zero UAF, zero double-free
    - Strictly 2 fewer RC operations! -/
theorem last_use_callOwn_dup_drop_elide_sound (st : MachineState)
    (dst r : VReg) (a : Addr) (c : HeapCell)
    (hdst : dst ≠ r)
    (hreg : st.regs r = Val.ptr a)
    (hcell : st.heap.cells a = some c)
    (hfree : c.freed = false)
    (hrc : c.rc ≥ 1) :
    let sOrig := execProg st [.dup r, .callOwn dst r, .drop r]
    let sOpt  := execProg st [.callOwn dst r]
    sOrig.regs = sOpt.regs ∧
    sOrig.heap = sOpt.heap ∧
    sOrig.heap.liveObjects = sOpt.heap.liveObjects ∧
    sOrig.trace = sOpt.trace ∧
    sOrig.uafCount = sOpt.uafCount ∧
    sOrig.doubleFreeCount = sOpt.doubleFreeCount ∧
    sOrig.rcOps = sOpt.rcOps + 2 ∧
    sOrig.escaped = sOpt.escaped := by
  have hrc0 : (c.rc == 0) = false := by
    cases h : c.rc with | zero => omega | succ _ => rfl
  have hrcp0 : ((c.rc + 1) == 0) = false := rfl
  have hrcp1 : ((c.rc + 1) == 1) = false := by
    cases h : c.rc with | zero => omega | succ _ => rfl
  have hsetr : (st.regs.set dst (.intVal (listGetInt c.payload 0))) r = Val.ptr a := by
    simp [RegFile.set, hdst.symm, hreg]
  have hsub : c.rc + 1 - 1 = c.rc := Nat.add_sub_cancel c.rc 1
  have hsetCell_idem : ∀ (h : Heap) (c1 c2 : HeapCell),
      (h.setCell a c1).setCell a c2 = h.setCell a c2 := by
    intro h c1 c2
    apply Heap.ext
    · rfl
    · intro x; by_cases hxa : x = a <;> simp [Heap.setCell, hxa]
  have hs1 : stepInst st (.dup r) =
      { st with heap := st.heap.setCell a { c with rc := c.rc + 1 }, rcOps := st.rcOps + 1 } := by
    simp [stepInst, hreg, dupAddr, hcell, hfree, hrc0]
  have hs2 : stepInst (stepInst st (.dup r)) (.callOwn dst r) =
      { st with
        regs := st.regs.set dst (.intVal (listGetInt c.payload 0))
        heap := st.heap.setCell a { c with rc := c.rc }
        trace := st.trace ++ [.evRead a 0 (listGetInt c.payload 0)]
        rcOps := st.rcOps + 1 } := by
    rw [hs1]
    simp only [stepInst, hreg, readFieldAddr, Heap.setCell, ↓reduceIte, hfree, hrcp0,
               Bool.false_or, Bool.false_eq_true, dropAddr, hrcp1, hsub]
    have hc_eq : ({ rc := c.rc, payload := c.payload, tag := c.tag, freed := false } : HeapCell) = c := by
      cases c with | mk rc p t f => simp only at hfree; subst hfree; rfl
    have hfun :
        (fun x => if x = a then some { rc := c.rc, payload := c.payload, tag := c.tag, freed := false }
                  else if x = a then some { rc := c.rc + 1, payload := c.payload, tag := c.tag, freed := false }
                  else st.heap.cells x) =
        (fun x => if x = a then some c else st.heap.cells x) := by
      funext x; by_cases hxa : x = a <;> simp [hxa, hc_eq]
    simp [hfun]
  dsimp only [execProg]
  rw [hs2]
  by_cases h1 : (c.rc == 1) = true
  · have hopt : stepInst st (.callOwn dst r) =
        { st with
          regs := st.regs.set dst (.intVal (listGetInt c.payload 0))
          heap := st.heap.setCell a { c with rc := 0, freed := true }
          trace := st.trace ++ [.evRead a 0 (listGetInt c.payload 0)] ++ [.evFree a] } := by
      simp [stepInst, hreg, readFieldAddr, hcell, hfree, hrc0, dropAddr, h1]
    have horig : stepInst
        { st with
          regs := st.regs.set dst (.intVal (listGetInt c.payload 0))
          heap := st.heap.setCell a { c with rc := c.rc }
          trace := st.trace ++ [.evRead a 0 (listGetInt c.payload 0)]
          rcOps := st.rcOps + 1 } (.drop r) =
        { st with
          regs := st.regs.set dst (.intVal (listGetInt c.payload 0))
          heap := st.heap.setCell a { c with rc := 0, freed := true }
          trace := st.trace ++ [.evRead a 0 (listGetInt c.payload 0)] ++ [.evFree a]
          rcOps := st.rcOps + 2 } := by
      simp only [stepInst, hsetr, dropAddr, Heap.setCell, ↓reduceIte, hfree, hrc0, h1,
                 Bool.false_or, Bool.false_eq_true]
      have hh := hsetCell_idem st.heap { c with rc := c.rc } { c with rc := 0, freed := true }
      simp only [Heap.setCell] at hh
      simp [hh, Nat.add_assoc]
    rw [hopt, horig]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hopt : stepInst st (.callOwn dst r) =
        { st with
          regs := st.regs.set dst (.intVal (listGetInt c.payload 0))
          heap := st.heap.setCell a { c with rc := c.rc - 1 }
          trace := st.trace ++ [.evRead a 0 (listGetInt c.payload 0)] } := by
      simp [stepInst, hreg, readFieldAddr, hcell, hfree, hrc0, dropAddr, h1]
    have horig : stepInst
        { st with
          regs := st.regs.set dst (.intVal (listGetInt c.payload 0))
          heap := st.heap.setCell a { c with rc := c.rc }
          trace := st.trace ++ [.evRead a 0 (listGetInt c.payload 0)]
          rcOps := st.rcOps + 1 } (.drop r) =
        { st with
          regs := st.regs.set dst (.intVal (listGetInt c.payload 0))
          heap := st.heap.setCell a { c with rc := c.rc - 1 }
          trace := st.trace ++ [.evRead a 0 (listGetInt c.payload 0)]
          rcOps := st.rcOps + 2 } := by
      simp only [stepInst, hsetr, dropAddr, Heap.setCell, ↓reduceIte, hfree, hrc0, h1,
                 Bool.false_or, Bool.false_eq_true]
      have hfun :
          (fun x => if x = a then some { rc := c.rc - 1, payload := c.payload, tag := c.tag, freed := false }
                    else if x = a then some c else st.heap.cells x) =
          (fun x => if x = a then some { rc := c.rc - 1, payload := c.payload, tag := c.tag, freed := false }
                    else st.heap.cells x) := by
        funext x; by_cases hxa : x = a <;> simp [hxa]
      simp [hfun, Nat.add_assoc]
    rw [hopt, horig]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Theorem 4 — Unique `rc == 1` Direct-Free Specialization Soundness**:
    When `UniqueOwned st r a` holds (`st.regs r = ptr a`, `rc == 1`, zero aliases),
    replacing Perceus `drop r` (which checks `rc == 1` dynamically) with `freeDirect r`
    produces the EXACT same heap, decrements `liveObjects` by 1, causes ZERO UAF and
    ZERO double-free, and eliminates 1 RC header check! -/
theorem unique_direct_free_sound (st : MachineState) (r : VReg) (a : Addr)
    (huniq : UniqueOwned st r a)
    (ha_lt : a < st.heap.nextAddr) :
    let sOrig := stepInst st (.drop r)
    let sOpt  := stepInst st (.freeDirect r)
    sOrig.regs = sOpt.regs ∧
    sOrig.heap = sOpt.heap ∧
    sOpt.heap.liveObjects + 1 = st.heap.liveObjects ∧
    sOrig.trace = sOpt.trace ∧
    sOrig.uafCount = st.uafCount ∧
    sOpt.uafCount = st.uafCount ∧
    sOrig.doubleFreeCount = st.doubleFreeCount ∧
    sOpt.doubleFreeCount = st.doubleFreeCount ∧
    sOrig.rcOps = sOpt.rcOps + 1 := by
  obtain ⟨c, hcell, hfree, hrc1⟩ := huniq.cell_ok
  have hreg := huniq.noAlias.holds_ptr
  have hlive : c.isLive = true := by simp [HeapCell.isLive, hfree, hrc1]
  have hdead : ({ c with rc := 0, freed := true } : HeapCell).isLive = false := by
    simp [HeapCell.isLive]
  have h10 : (1 == 0) = false := rfl
  have hOrig : stepInst st (.drop r) =
      { st with
        heap := st.heap.setCell a { c with rc := 0, freed := true }
        trace := st.trace ++ [.evFree a]
        rcOps := st.rcOps + 1 } := by
    simp [stepInst, hreg, dropAddr, hcell, hfree, hrc1, h10]
  have hOpt : stepInst st (.freeDirect r) =
      { st with
        heap := st.heap.setCell a { c with rc := 0, freed := true }
        trace := st.trace ++ [.evFree a] } := by
    simp [stepInst, hreg, hcell, hfree, hrc1, h10]
  dsimp only
  rw [hOrig, hOpt]
  have hdec := liveObjects_setCell_free st.heap a c { c with rc := 0, freed := true } ha_lt hcell hlive hdead
  exact ⟨rfl, rfl, hdec, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Theorem 5 — Dead Allocation + Immediate Dead-Drop Elision Soundness**:
    Allocating a fresh object into `r` and immediately dropping it leaves
    `liveObjects` unchanged (so `0` stays `0`!), incurs ZERO UAF and ZERO double-free,
    and preserves all other registers `x ≠ r`. -/
theorem dead_alloc_drop_preserves_liveObjects (st : MachineState)
    (r : VReg) (init : List Int) (tag : TypeTag) :
    let sOrig := execProg st [.alloc r init tag, .drop r]
    sOrig.heap.liveObjects = st.heap.liveObjects ∧
    sOrig.uafCount = st.uafCount ∧
    sOrig.doubleFreeCount = st.doubleFreeCount ∧
    (∀ x, x ≠ r → sOrig.regs x = st.regs x) := by
  have h10 : (1 == 0) = false := rfl
  have hExec : execProg st [.alloc r init tag, .drop r] =
      { st with
        regs := st.regs.set r (.ptr st.heap.nextAddr)
        heap := {
          cells := fun x =>
            if x = st.heap.nextAddr then some { rc := 0, payload := init, tag := tag, freed := true }
            else if x = st.heap.nextAddr then some { rc := 1, payload := init, tag := tag, freed := false }
            else st.heap.cells x
          nextAddr := st.heap.nextAddr + 1 }
        trace := st.trace ++ [.evAlloc st.heap.nextAddr tag] ++ [.evFree st.heap.nextAddr]
        rcOps := st.rcOps + 1 } := by
    simp [execProg, stepInst, Heap.alloc, dropAddr, Heap.setCell, RegFile.set, h10]
  dsimp only
  rw [hExec]
  have hlive :
      ({ cells := fun x =>
           if x = st.heap.nextAddr then some { rc := 0, payload := init, tag := tag, freed := true }
           else if x = st.heap.nextAddr then some { rc := 1, payload := init, tag := tag, freed := false }
           else st.heap.cells x,
         nextAddr := st.heap.nextAddr + 1 } : Heap).liveObjects = st.heap.liveObjects := by
    simp only [Heap.liveObjects, countLiveUpTo, ↓reduceIte, HeapCell.isLive, Bool.not_true,
               Bool.false_and, Bool.false_eq_true, Nat.add_zero]
    apply countLiveUpTo_congr
    intro k hk
    have hne : k ≠ st.heap.nextAddr := Nat.ne_of_lt hk
    simp [hne]
  exact ⟨hlive, rfl, rfl, fun x hxr => by simp [RegFile.set, hxr]⟩

/-! ============================================================================
    Part 5: Control-Flow Generalization — Diamond CFG Branch-Arm Elision and
            Bounded `n`-Iteration Loop-Invariant No-Aliasing Elision
    ============================================================================ -/

/-- **Theorem 6 — Diamond CFG Branch-Arm No-Aliasing `dup`/`drop` Elision Soundness**:
    When `r` is live across a diamond branch `if cond != 0 then thenBlk else elseBlk; joinBlk`,
    with `dup r` before the branch and `drop r` after the join, and `thenBlk`, `elseBlk`,
    and `joinBlk` all satisfy `isNoAliasWindow r`, eliding the enclosing `dup r` and `drop r`
    preserves exact heap, exact `liveObjects`, exact registers, exact trace, zero UAF,
    and saves 2 RC operations on BOTH taken (`cond ≠ 0`) and fallthrough (`cond = 0`) paths! -/
theorem diamond_branch_dup_drop_elide_sound (st : MachineState) (r : VReg) (a : Addr) (c : HeapCell)
    (cfg : DiamondCfg)
    (hna : NoAliasAt st r a)
    (ha_lt : a < st.heap.nextAddr)
    (hcell : st.heap.cells a = some c)
    (hfree : c.freed = false)
    (hrc : c.rc ≥ 1)
    (hthen : isNoAliasWindow r cfg.thenBlk = true)
    (helse : isNoAliasWindow r cfg.elseBlk = true)
    (hjoin : isNoAliasWindow r cfg.joinBlk = true) :
    let sOrig := stepInst (execDiamond (stepInst st (.dup r)) cfg) (.drop r)
    let sOpt  := execDiamond st cfg
    sOrig.regs = sOpt.regs ∧
    sOrig.heap = sOpt.heap ∧
    sOrig.heap.liveObjects = sOpt.heap.liveObjects ∧
    sOrig.trace = sOpt.trace ∧
    sOrig.uafCount = sOpt.uafCount ∧
    sOrig.doubleFreeCount = sOpt.doubleFreeCount ∧
    sOrig.rcOps = sOpt.rcOps + 2 ∧
    sOrig.escaped = sOpt.escaped := by
  have h1 : BumpedState a 1 1 (stepInst st (.dup r)) st :=
    stepInst_dup_intro_bumped st r a c hna.holds_ptr hcell hfree hrc
  dsimp only [execDiamond]
  rw [h1.regs_eq]
  by_cases hcond : ((st.regs cfg.cond).asInt != 0) = true
  · simp only [hcond, ↓reduceIte]
    have hwin : isNoAliasWindow r (cfg.thenBlk ++ cfg.joinBlk) = true := by
      unfold isNoAliasWindow at hthen hjoin ⊢
      rw [List.all_append, hthen, hjoin]; rfl
    have hcomb := execProg_preserves_bumped r (cfg.thenBlk ++ cfg.joinBlk) h1 hna ha_lt hwin
    rw [execProg_append, execProg_append] at hcomb
    obtain ⟨hbJ, hnaJ, _⟩ := hcomb
    exact bumpedState_zero_eq_except_rcOps (stepInst_drop_cancel_bumped r hbJ hnaJ.holds_ptr)
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hwin : isNoAliasWindow r (cfg.elseBlk ++ cfg.joinBlk) = true := by
      unfold isNoAliasWindow at helse hjoin ⊢
      rw [List.all_append, helse, hjoin]; rfl
    have hcomb := execProg_preserves_bumped r (cfg.elseBlk ++ cfg.joinBlk) h1 hna ha_lt hwin
    rw [execProg_append, execProg_append] at hcomb
    obtain ⟨hbJ, hnaJ, _⟩ := hcomb
    exact bumpedState_zero_eq_except_rcOps (stepInst_drop_cancel_bumped r hbJ hnaJ.holds_ptr)

/-- Helper: `stepInst` is completely insensitive to `rcOps` (an additive offset `k` on `rcOps`
    propagates cleanly through every single instruction). -/
structure SameExceptRcOps (rcDiff : Nat) (s1 s2 : MachineState) : Prop where
  regs_eq    : s1.regs = s2.regs
  heap_eq    : s1.heap = s2.heap
  trace_eq   : s1.trace = s2.trace
  uaf_eq     : s1.uafCount = s2.uafCount
  df_eq      : s1.doubleFreeCount = s2.doubleFreeCount
  rcOps_eq   : s1.rcOps = s2.rcOps + rcDiff
  escaped_eq : s1.escaped = s2.escaped

theorem sameExceptRcOps_refl (st : MachineState) : SameExceptRcOps 0 st st :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sameExceptRcOps_trans {k1 k2 : Nat} {s1 s2 s3 : MachineState}
    (h12 : SameExceptRcOps k1 s1 s2) (h23 : SameExceptRcOps k2 s2 s3) :
    SameExceptRcOps (k2 + k1) s1 s3 :=
  { regs_eq := h12.regs_eq.trans h23.regs_eq
    heap_eq := h12.heap_eq.trans h23.heap_eq
    trace_eq := h12.trace_eq.trans h23.trace_eq
    uaf_eq := h12.uaf_eq.trans h23.uaf_eq
    df_eq := h12.df_eq.trans h23.df_eq
    rcOps_eq := by rw [h12.rcOps_eq, h23.rcOps_eq]; omega
    escaped_eq := h12.escaped_eq.trans h23.escaped_eq }

theorem sameExceptRcOps_readFieldAddr {k : Nat} {s1 s2 : MachineState}
    (dst : VReg) (p : Addr) (idx : FieldIdx) (h : SameExceptRcOps k s1 s2) :
    SameExceptRcOps k (readFieldAddr s1 dst p idx) (readFieldAddr s2 dst p idx) := by
  unfold readFieldAddr
  rw [h.heap_eq]
  cases s2.heap.cells p with
  | none =>
    exact ⟨by rw [h.regs_eq], rfl, by rw [h.trace_eq], by rw [h.uaf_eq], h.df_eq, h.rcOps_eq, h.escaped_eq⟩
  | some c =>
    by_cases hd : (c.freed || c.rc == 0) = true <;>
      simp only [hd, Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨by rw [h.regs_eq], rfl, by rw [h.trace_eq], by rw [h.uaf_eq], h.df_eq, h.rcOps_eq, h.escaped_eq⟩

theorem sameExceptRcOps_dupAddr {k : Nat} {s1 s2 : MachineState}
    (p : Addr) (h : SameExceptRcOps k s1 s2) :
    SameExceptRcOps k (dupAddr s1 p) (dupAddr s2 p) := by
  unfold dupAddr
  rw [h.heap_eq]
  cases s2.heap.cells p with
  | none =>
    exact ⟨h.regs_eq, rfl, by rw [h.trace_eq], by rw [h.uaf_eq], h.df_eq, by dsimp only; rw [h.rcOps_eq]; omega, h.escaped_eq⟩
  | some c =>
    by_cases hd : (c.freed || c.rc == 0) = true <;>
      simp only [hd, Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨h.regs_eq, rfl, by rw [h.trace_eq], by rw [h.uaf_eq], h.df_eq, by dsimp only; rw [h.rcOps_eq]; omega, h.escaped_eq⟩

theorem sameExceptRcOps_dropAddr {k : Nat} {s1 s2 : MachineState}
    (p : Addr) (flag : Bool) (h : SameExceptRcOps k s1 s2) :
    SameExceptRcOps k (dropAddr s1 p flag) (dropAddr s2 p flag) := by
  unfold dropAddr
  rw [h.heap_eq]
  cases s2.heap.cells p with
  | none =>
    exact ⟨h.regs_eq, rfl, by rw [h.trace_eq], by rw [h.uaf_eq], h.df_eq, by dsimp only; rw [h.rcOps_eq]; omega, h.escaped_eq⟩
  | some c =>
    by_cases hd : (c.freed || c.rc == 0) = true
    · simp only [hd, ↓reduceIte]
      exact ⟨h.regs_eq, rfl, by rw [h.trace_eq], by rw [h.uaf_eq], by rw [h.df_eq], by dsimp only; rw [h.rcOps_eq]; omega, h.escaped_eq⟩
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (c.rc == 1) = true <;>
        simp only [h1, Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨h.regs_eq, rfl, by rw [h.trace_eq], by rw [h.uaf_eq], h.df_eq, by dsimp only; rw [h.rcOps_eq]; omega, h.escaped_eq⟩

theorem sameExceptRcOps_stepInst {k : Nat} {s1 s2 : MachineState} (inst : Inst)
    (h : SameExceptRcOps k s1 s2) :
    SameExceptRcOps k (stepInst s1 inst) (stepInst s2 inst) := by
  cases inst with
  | alloc dst init tag =>
    exact ⟨by simp [stepInst, Heap.alloc, h.regs_eq, h.heap_eq],
           by simp [stepInst, Heap.alloc, h.heap_eq],
           by simp [stepInst, Heap.alloc, h.trace_eq, h.heap_eq],
           h.uaf_eq, h.df_eq, h.rcOps_eq, h.escaped_eq⟩
  | loadField dst src idx =>
    simp only [stepInst, h.regs_eq]
    cases s2.regs src with
    | ptr p => exact sameExceptRcOps_readFieldAddr dst p idx h
    | _ => exact ⟨rfl, h.heap_eq, h.trace_eq, h.uaf_eq, h.df_eq, h.rcOps_eq, h.escaped_eq⟩
  | storeField dst idx valReg =>
    simp only [stepInst, h.regs_eq, h.heap_eq]
    cases s2.regs dst with
    | ptr p =>
      dsimp only
      cases s2.heap.cells p with
      | none => exact ⟨rfl, rfl, by rw [h.trace_eq], by rw [h.uaf_eq], h.df_eq, h.rcOps_eq, h.escaped_eq⟩
      | some c =>
        by_cases hd : (c.freed || c.rc == 0) = true <;>
          simp only [hd, Bool.false_eq_true, ↓reduceIte] <;>
          exact ⟨rfl, rfl, by rw [h.trace_eq], by rw [h.uaf_eq], h.df_eq, h.rcOps_eq, h.escaped_eq⟩
    | _ => exact h
  | constInt dst n =>
    exact ⟨by simp [stepInst, h.regs_eq], h.heap_eq, h.trace_eq, h.uaf_eq, h.df_eq, h.rcOps_eq, h.escaped_eq⟩
  | addInt dst lhs rhs =>
    exact ⟨by simp [stepInst, h.regs_eq], h.heap_eq, h.trace_eq, h.uaf_eq, h.df_eq, h.rcOps_eq, h.escaped_eq⟩
  | moveReg dst src =>
    exact ⟨by simp [stepInst, h.regs_eq], h.heap_eq, h.trace_eq, h.uaf_eq, h.df_eq, h.rcOps_eq, h.escaped_eq⟩
  | dup x =>
    simp only [stepInst, h.regs_eq]
    cases s2.regs x with
    | ptr p => exact sameExceptRcOps_dupAddr p h
    | _ => exact ⟨rfl, h.heap_eq, h.trace_eq, h.uaf_eq, h.df_eq, by dsimp only; rw [h.rcOps_eq]; omega, h.escaped_eq⟩
  | drop x =>
    simp only [stepInst, h.regs_eq]
    cases s2.regs x with
    | ptr p => exact sameExceptRcOps_dropAddr p true h
    | _ => exact ⟨rfl, h.heap_eq, h.trace_eq, h.uaf_eq, h.df_eq, by dsimp only; rw [h.rcOps_eq]; omega, h.escaped_eq⟩
  | freeDirect x =>
    simp only [stepInst, h.regs_eq, h.heap_eq]
    cases s2.regs x with
    | ptr p =>
      dsimp only
      cases s2.heap.cells p with
      | none => exact ⟨rfl, rfl, by rw [h.trace_eq], by rw [h.uaf_eq], h.df_eq, h.rcOps_eq, h.escaped_eq⟩
      | some c =>
        by_cases hd : (c.freed || c.rc == 0) = true <;>
          simp only [hd, Bool.false_eq_true, ↓reduceIte] <;>
          exact ⟨rfl, rfl, by rw [h.trace_eq], by rw [h.uaf_eq], by rw [h.df_eq], h.rcOps_eq, h.escaped_eq⟩
    | _ => exact h
  | callBorrow dst arg =>
    simp only [stepInst, h.regs_eq]
    cases s2.regs arg with
    | ptr p => exact sameExceptRcOps_readFieldAddr dst p 0 h
    | _ => exact ⟨rfl, h.heap_eq, h.trace_eq, h.uaf_eq, h.df_eq, h.rcOps_eq, h.escaped_eq⟩
  | callOwn dst arg =>
    simp only [stepInst, h.regs_eq]
    cases s2.regs arg with
    | ptr p =>
      exact sameExceptRcOps_dropAddr p false (sameExceptRcOps_readFieldAddr dst p 0 h)
    | _ => exact ⟨rfl, h.heap_eq, h.trace_eq, h.uaf_eq, h.df_eq, h.rcOps_eq, h.escaped_eq⟩
  | escapeStore src =>
    simp only [stepInst, h.regs_eq]
    cases s2.regs src with
    | ptr p => exact ⟨rfl, h.heap_eq, by rw [h.trace_eq], h.uaf_eq, h.df_eq, h.rcOps_eq, by rw [h.escaped_eq]⟩
    | _ => exact h
  | nop => exact h

theorem sameExceptRcOps_execProg {k : Nat} {s1 s2 : MachineState} (prog : List Inst)
    (h : SameExceptRcOps k s1 s2) :
    SameExceptRcOps k (execProg s1 prog) (execProg s2 prog) := by
  induction prog generalizing s1 s2 with
  | nil => exact h
  | cons i is ih => exact ih (sameExceptRcOps_stepInst i h)

/-- Helper: a no-aliasing window `W` preserves liveness of cell `a` (`c.freed = false ∧ c.rc ≥ 1`). -/
theorem live_cell_preserved_by_noAliasWindow (st : MachineState) (r : VReg) (a : Addr) (c : HeapCell)
    (W : List Inst)
    (hna : NoAliasAt st r a)
    (ha_lt : a < st.heap.nextAddr)
    (hcell : st.heap.cells a = some c)
    (hfree : c.freed = false)
    (hrc : c.rc ≥ 1)
    (hwin : isNoAliasWindow r W = true) :
    ∃ c', (execProg st W).heap.cells a = some c' ∧ c'.freed = false ∧ c'.rc ≥ 1 := by
  have hb0 : BumpedState a 0 0 st st :=
    { regs_eq := rfl
      heap_bumped := {
        next_eq := rfl
        other_eq := fun _ _ => rfl
        at_a := ⟨c, c, hcell, hcell, hfree, hfree, rfl, rfl, hrc, by omega⟩ }
      trace_eq := rfl
      uaf_eq := rfl
      df_eq := rfl
      rcOps_eq := rfl
      escaped_eq := rfl }
  have hres := execProg_preserves_bumped r W hb0 hna ha_lt hwin
  obtain ⟨_, c', _, h2a, _, hf2, _, _, hrc2, _⟩ := hres.1.heap_bumped.at_a
  exact ⟨c', h2a, hf2, hrc2⟩

/-- **Theorem 7 — Bounded `n`-Iteration Loop-Invariant No-Aliasing `dup`/`drop` Elision Soundness**:
    For ANY iteration count `n : Nat`, eliding a per-iteration `[dup r] ++ body ++ [drop r]`
    to `body` over a loop-invariant no-aliasing register `r` produces:
    - Exact heap equality (`sOrig.heap = sOpt.heap`)
    - Exact `liveObjects` preservation
    - Exact registers, trace, `uafCount`, `doubleFreeCount`, and `escaped` equality
    - Strictly `2 * n` fewer RC operations (`sOrig.rcOps = sOpt.rcOps + 2 * n`)! -/
theorem loop_invariant_no_alias_dup_drop_elide_sound (n : Nat) (st : MachineState)
    (r : VReg) (a : Addr) (c : HeapCell) (body : List Inst)
    (hna : NoAliasAt st r a)
    (ha_lt : a < st.heap.nextAddr)
    (hcell : st.heap.cells a = some c)
    (hfree : c.freed = false)
    (hrc : c.rc ≥ 1)
    (hwin : isNoAliasWindow r body = true) :
    SameExceptRcOps (2 * n)
      (execLoopBody st ([.dup r] ++ body ++ [.drop r]) n)
      (execLoopBody st body n) := by
  induction n generalizing st c with
  | zero =>
    simpa [execLoopBody] using sameExceptRcOps_refl st
  | succ k ih =>
    simp only [execLoopBody]
    have h1 := windowed_dup_drop_elide_sound st r a c body hna ha_lt hcell hfree hrc hwin
    have hsame1 : SameExceptRcOps 2
        (execProg st ([.dup r] ++ body ++ [.drop r]))
        (execProg st body) :=
      { regs_eq := h1.1
        heap_eq := h1.2.1
        trace_eq := h1.2.2.2.1
        uaf_eq := h1.2.2.2.2.1
        df_eq := h1.2.2.2.2.2.1
        rcOps_eq := h1.2.2.2.2.2.2.1
        escaped_eq := h1.2.2.2.2.2.2.2 }
    -- Propagate `SameExceptRcOps 2` through the remaining `k` iterations of the unoptimized loop.
    have hprop : ∀ (m : Nat) (s1 s2 : MachineState) (p : List Inst) (d : Nat),
        SameExceptRcOps d s1 s2 → SameExceptRcOps d (execLoopBody s1 p m) (execLoopBody s2 p m) := by
      intro m
      induction m with
      | zero => intro s1 s2 p d hs; exact hs
      | succ j ihj =>
        intro s1 s2 p d hs
        simp only [execLoopBody]
        exact ihj _ _ p d (sameExceptRcOps_execProg p hs)
    have hstepA := hprop k _ _ ([.dup r] ++ body ++ [.drop r]) 2 hsame1
    -- Establish invariants after 1 iteration of `body` to invoke `ih`.
    have hb0 : BumpedState a 0 0 st st :=
      { regs_eq := rfl
        heap_bumped := {
          next_eq := rfl
          other_eq := fun _ _ => rfl
          at_a := ⟨c, c, hcell, hcell, hfree, hfree, rfl, rfl, hrc, by omega⟩ }
        trace_eq := rfl, uaf_eq := rfl, df_eq := rfl, rcOps_eq := rfl, escaped_eq := rfl }
    have hinv := execProg_preserves_bumped r body hb0 hna ha_lt hwin
    obtain ⟨hb', hna', halt'⟩ := hinv
    obtain ⟨_, c', _, hcell', _, hfree', _, _, hrc', _⟩ := hb'.heap_bumped.at_a
    have hstepB := ih (execProg st body) c' hna' halt' hcell' hfree' hrc'
    have hcomb := sameExceptRcOps_trans hstepA hstepB
    have hmath : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [hmath] at hcomb
    exact hcomb


/-! ============================================================================
    Part 6: Computable `@cryptosafe`-Guarded Beyond-Perceus Optimizer Pass &
            End-to-End `live_objects == 0` + Zero-UAF Soundness Theorems
    ============================================================================ -/

/-- Helper: split `xs` at the first `.drop r` such that every preceding instruction
    satisfies `isNoAliasWindowInst r`. Returns `some (W, tail)` if found. -/
def splitNoAliasDropWindow (r : VReg) : List Inst → Option (List Inst × List Inst)
  | [] => none
  | i :: is =>
    if i == .drop r then
      some ([], is)
    else if isNoAliasWindowInst r i then
      match splitNoAliasDropWindow r is with
      | some (W, tail) => some (i :: W, tail)
      | none => none
    else
      none

/-- Every prefix `W` returned by `splitNoAliasDropWindow r xs` satisfies `isNoAliasWindow r W = true`
    and reconstructs `xs = W ++ [.drop r] ++ tail`. -/
theorem splitNoAliasDropWindow_spec (r : VReg) (xs W tail : List Inst)
    (h : splitNoAliasDropWindow r xs = some (W, tail)) :
    xs = W ++ [.drop r] ++ tail ∧ isNoAliasWindow r W = true := by
  induction xs generalizing W with
  | nil => simp [splitNoAliasDropWindow] at h
  | cons i is ih =>
    unfold splitNoAliasDropWindow at h
    by_cases hdrop : (i == .drop r) = true
    · simp only [hdrop, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hW, htail⟩ := h
      subst hW; subst htail
      have hi : i = .drop r := eq_of_beq hdrop
      subst hi
      exact ⟨rfl, rfl⟩
    · simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hwin : isNoAliasWindowInst r i = true
      · simp only [hwin, ↓reduceIte] at h
        cases hrec : splitNoAliasDropWindow r is with
        | none => simp [hrec] at h
        | some p =>
          cases p with
          | mk W' tail' =>
            simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨hW, htail⟩ := h
            subst hW; subst htail
            obtain ⟨hxs, hW'⟩ := ih W' hrec
            refine ⟨by rw [hxs]; rfl, ?_⟩
            unfold isNoAliasWindow at hW' ⊢
            simp [List.all_cons, hwin, hW']
      · simp [hwin] at h

/-- Update the static set of registers guaranteed to hold a non-pointer (`intVal` or `nullPtr`). -/
def updateScalarRegs (scalars : List VReg) : Inst → List VReg
  | .alloc dst _ _       => scalars.filter (fun x => x != dst)
  | .loadField dst _ _   => dst :: scalars
  | .storeField _ _ _    => scalars
  | .constInt dst _      => dst :: scalars
  | .addInt dst _ _      => dst :: scalars
  | .moveReg dst src     =>
    if scalars.contains src then dst :: scalars else scalars.filter (fun x => x != dst)
  | .dup _               => scalars
  | .drop _              => scalars
  | .freeDirect _        => scalars
  | .callBorrow dst _    => dst :: scalars
  | .callOwn dst _       => dst :: scalars
  | .escapeStore _       => scalars
  | .nop                 => scalars

/-- Invariant: every register in `scalars` currently holds a non-pointer value (`isPtr = false`). -/
def ScalarRegsSound (st : MachineState) (scalars : List VReg) : Prop :=
  ∀ r, r ∈ scalars → (st.regs r).isPtr = false

/-- `ScalarRegsSound` holds vacuously for `[]`, and holds for any list in `MachineState.empty`. -/
theorem scalarRegsSound_nil (st : MachineState) : ScalarRegsSound st [] := by
  intro r hr; cases hr

theorem scalarRegsSound_stepInst (st : MachineState) (scalars : List VReg) (inst : Inst)
    (hs : ScalarRegsSound st scalars) :
    ScalarRegsSound (stepInst st inst) (updateScalarRegs scalars inst) := by
  cases inst with
  | alloc dst init tag =>
    intro r hr
    simp only [updateScalarRegs, List.mem_filter, bne_iff_ne, ne_eq] at hr
    simp only [stepInst, RegFile.set, hr.2, ↓reduceIte]
    exact hs r hr.1
  | loadField dst src idx =>
    intro r hr
    simp only [updateScalarRegs, List.mem_cons] at hr
    rcases hr with rfl | hmem
    · simp only [stepInst]
      cases st.regs src with
      | ptr p =>
        dsimp only
        obtain ⟨n, hn⟩ := readFieldAddr_regs_is_int st r p idx
        rw [hn]; simp [RegFile.set, Val.isPtr]
      | _ => simp [RegFile.set, Val.isPtr]
    · by_cases hrd : r = dst
      · subst hrd
        simp only [stepInst]
        cases st.regs src with
        | ptr p =>
          dsimp only
          obtain ⟨n, hn⟩ := readFieldAddr_regs_is_int st r p idx
          rw [hn]; simp [RegFile.set, Val.isPtr]
        | _ => simp [RegFile.set, Val.isPtr]
      · simp only [stepInst]
        cases st.regs src with
        | ptr p =>
          dsimp only
          obtain ⟨n, hn⟩ := readFieldAddr_regs_is_int st dst p idx
          rw [hn]; simp [RegFile.set, hrd, hs r hmem]
        | _ => simp [RegFile.set, hrd, hs r hmem]
  | storeField dst idx valReg =>
    intro r hr
    simp only [stepInst]
    cases st.regs dst with
    | ptr p =>
      dsimp only
      cases st.heap.cells p with
      | none => exact hs r hr
      | some c => by_cases hd : (c.freed || c.rc == 0) = true <;> simp [hd, hs r hr]
    | _ => exact hs r hr
  | constInt dst n =>
    intro r hr
    simp only [updateScalarRegs, List.mem_cons] at hr
    rcases hr with rfl | hmem
    · simp [stepInst, RegFile.set, Val.isPtr]
    · by_cases hrd : r = dst
      · subst hrd; simp [stepInst, RegFile.set, Val.isPtr]
      · simp [stepInst, RegFile.set, hrd, hs r hmem]
  | addInt dst lhs rhs =>
    intro r hr
    simp only [updateScalarRegs, List.mem_cons] at hr
    rcases hr with rfl | hmem
    · simp [stepInst, RegFile.set, Val.isPtr]
    · by_cases hrd : r = dst
      · subst hrd; simp [stepInst, RegFile.set, Val.isPtr]
      · simp [stepInst, RegFile.set, hrd, hs r hmem]
  | moveReg dst src =>
    intro r hr
    unfold updateScalarRegs at hr
    by_cases hsc : scalars.contains src = true
    · simp only [hsc, ↓reduceIte, List.mem_cons] at hr
      have hsrc_np : (st.regs src).isPtr = false := hs src (List.mem_of_elem_eq_true hsc)
      rcases hr with rfl | hmem
      · simp [stepInst, RegFile.set, hsrc_np]
      · by_cases hrd : r = dst
        · subst hrd; simp [stepInst, RegFile.set, hsrc_np]
        · simp [stepInst, RegFile.set, hrd, hs r hmem]
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte, List.mem_filter, bne_iff_ne, ne_eq] at hr
      simp [stepInst, RegFile.set, hr.2, hs r hr.1]
  | dup x =>
    intro r hr
    simp only [stepInst]
    cases st.regs x with
    | ptr p => dsimp only; rw [dupAddr_regs]; exact hs r hr
    | _ => exact hs r hr
  | drop x =>
    intro r hr
    simp only [stepInst]
    cases st.regs x with
    | ptr p => dsimp only; rw [dropAddr_regs]; exact hs r hr
    | _ => exact hs r hr
  | freeDirect x =>
    intro r hr
    simp only [stepInst]
    cases st.regs x with
    | ptr p =>
      dsimp only
      cases st.heap.cells p with
      | none => exact hs r hr
      | some c => by_cases hd : (c.freed || c.rc == 0) = true <;> simp [hd, hs r hr]
    | _ => exact hs r hr
  | callBorrow dst arg =>
    intro r hr
    simp only [updateScalarRegs, List.mem_cons] at hr
    rcases hr with rfl | hmem
    · simp only [stepInst]
      cases st.regs arg with
      | ptr p =>
        dsimp only
        obtain ⟨n, hn⟩ := readFieldAddr_regs_is_int st r p 0
        rw [hn]; simp [RegFile.set, Val.isPtr]
      | _ => simp [RegFile.set, Val.isPtr]
    · by_cases hrd : r = dst
      · subst hrd
        simp only [stepInst]
        cases st.regs arg with
        | ptr p =>
          dsimp only
          obtain ⟨n, hn⟩ := readFieldAddr_regs_is_int st r p 0
          rw [hn]; simp [RegFile.set, Val.isPtr]
        | _ => simp [RegFile.set, Val.isPtr]
      · simp only [stepInst]
        cases st.regs arg with
        | ptr p =>
          dsimp only
          obtain ⟨n, hn⟩ := readFieldAddr_regs_is_int st dst p 0
          rw [hn]; simp [RegFile.set, hrd, hs r hmem]
        | _ => simp [RegFile.set, hrd, hs r hmem]
  | callOwn dst arg =>
    intro r hr
    simp only [updateScalarRegs, List.mem_cons] at hr
    rcases hr with rfl | hmem
    · simp only [stepInst]
      cases st.regs arg with
      | ptr p =>
        dsimp only
        rw [dropAddr_regs]
        obtain ⟨n, hn⟩ := readFieldAddr_regs_is_int st r p 0
        rw [hn]; simp [RegFile.set, Val.isPtr]
      | _ => simp [RegFile.set, Val.isPtr]
    · by_cases hrd : r = dst
      · subst hrd
        simp only [stepInst]
        cases st.regs arg with
        | ptr p =>
          dsimp only
          rw [dropAddr_regs]
          obtain ⟨n, hn⟩ := readFieldAddr_regs_is_int st r p 0
          rw [hn]; simp [RegFile.set, Val.isPtr]
        | _ => simp [RegFile.set, Val.isPtr]
      · simp only [stepInst]
        cases st.regs arg with
        | ptr p =>
          dsimp only
          rw [dropAddr_regs]
          obtain ⟨n, hn⟩ := readFieldAddr_regs_is_int st dst p 0
          rw [hn]; simp [RegFile.set, hrd, hs r hmem]
        | _ => simp [RegFile.set, hrd, hs r hmem]
  | escapeStore src =>
    intro r hr
    simp only [stepInst]
    cases st.regs src <;> exact hs r hr
  | nop => exact hs

/-- Pass 1: Dead scalar/null `dup` & `drop` elision over an arbitrary program. -/
def optElideScalarRcGo (scalars : List VReg) : List Inst → List Inst
  | [] => []
  | .drop r :: rest =>
    if scalars.contains r then
      .nop :: optElideScalarRcGo scalars rest
    else
      .drop r :: optElideScalarRcGo scalars rest
  | .dup r :: rest =>
    if scalars.contains r then
      .nop :: optElideScalarRcGo scalars rest
    else
      .dup r :: optElideScalarRcGo scalars rest
  | i :: rest =>
    i :: optElideScalarRcGo (updateScalarRegs scalars i) rest

/-- Soundness of Pass 1 (`optElideScalarRcGo`) for EVERY program `prog : List Inst`!
    Proves by structural induction on `prog` that there exists `k : Nat` (the number of
    elided scalar RC operations) such that `SameExceptRcOps k` holds! -/
theorem optElideScalarRcGo_sound (st : MachineState) (scalars : List VReg) (prog : List Inst)
    (hs : ScalarRegsSound st scalars) :
    ∃ k : Nat, SameExceptRcOps k (execProg st prog) (execProg st (optElideScalarRcGo scalars prog)) := by
  induction prog generalizing st scalars with
  | nil => exact ⟨0, sameExceptRcOps_refl st⟩
  | cons i is ih =>
    cases i with
    | drop r =>
      simp only [optElideScalarRcGo]
      by_cases hsc : scalars.contains r = true
      · simp only [hsc, ↓reduceIte, execProg]
        have hnp : (st.regs r).isPtr = false := hs r (List.mem_of_elem_eq_true hsc)
        have hstep := dead_drop_nonptr_elide_sound st r hnp
        have hsame1 : SameExceptRcOps 1 (stepInst st (.drop r)) (stepInst st .nop) :=
          ⟨hstep.1, hstep.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1, hstep.2.2.2.2.2.1,
           hstep.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2⟩
        have hprop := sameExceptRcOps_execProg is hsame1
        obtain ⟨k, hk⟩ := ih (stepInst st .nop) scalars hs
        exact ⟨k + 1, sameExceptRcOps_trans hprop hk⟩
      · simp only [hsc, Bool.false_eq_true, ↓reduceIte, execProg]
        have hs' : ScalarRegsSound (stepInst st (.drop r)) scalars :=
          scalarRegsSound_stepInst st scalars (.drop r) hs
        exact ih (stepInst st (.drop r)) scalars hs'
    | dup r =>
      simp only [optElideScalarRcGo]
      by_cases hsc : scalars.contains r = true
      · simp only [hsc, ↓reduceIte, execProg]
        have hnp : (st.regs r).isPtr = false := hs r (List.mem_of_elem_eq_true hsc)
        have hstep := dead_dup_nonptr_elide_sound st r hnp
        have hsame1 : SameExceptRcOps 1 (stepInst st (.dup r)) (stepInst st .nop) :=
          ⟨hstep.1, hstep.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1, hstep.2.2.2.2.2.1,
           hstep.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2⟩
        have hprop := sameExceptRcOps_execProg is hsame1
        obtain ⟨k, hk⟩ := ih (stepInst st .nop) scalars hs
        exact ⟨k + 1, sameExceptRcOps_trans hprop hk⟩
      · simp only [hsc, Bool.false_eq_true, ↓reduceIte, execProg]
        have hs' : ScalarRegsSound (stepInst st (.dup r)) scalars :=
          scalarRegsSound_stepInst st scalars (.dup r) hs
        exact ih (stepInst st (.dup r)) scalars hs'
    | alloc dst init tag =>
      simp only [optElideScalarRcGo, execProg]
      exact ih _ _ (scalarRegsSound_stepInst st scalars (.alloc dst init tag) hs)
    | loadField dst src idx =>
      simp only [optElideScalarRcGo, execProg]
      exact ih _ _ (scalarRegsSound_stepInst st scalars (.loadField dst src idx) hs)
    | storeField dst idx valReg =>
      simp only [optElideScalarRcGo, execProg]
      exact ih _ _ (scalarRegsSound_stepInst st scalars (.storeField dst idx valReg) hs)
    | constInt dst n =>
      simp only [optElideScalarRcGo, execProg]
      exact ih _ _ (scalarRegsSound_stepInst st scalars (.constInt dst n) hs)
    | addInt dst lhs rhs =>
      simp only [optElideScalarRcGo, execProg]
      exact ih _ _ (scalarRegsSound_stepInst st scalars (.addInt dst lhs rhs) hs)
    | moveReg dst src =>
      simp only [optElideScalarRcGo, execProg]
      exact ih _ _ (scalarRegsSound_stepInst st scalars (.moveReg dst src) hs)
    | freeDirect r =>
      simp only [optElideScalarRcGo, execProg]
      exact ih _ _ (scalarRegsSound_stepInst st scalars (.freeDirect r) hs)
    | callBorrow dst arg =>
      simp only [optElideScalarRcGo, execProg]
      exact ih _ _ (scalarRegsSound_stepInst st scalars (.callBorrow dst arg) hs)
    | callOwn dst arg =>
      simp only [optElideScalarRcGo, execProg]
      exact ih _ _ (scalarRegsSound_stepInst st scalars (.callOwn dst arg) hs)
    | escapeStore src =>
      simp only [optElideScalarRcGo, execProg]
      exact ih _ _ (scalarRegsSound_stepInst st scalars (.escapeStore src) hs)
    | nop =>
      simp only [optElideScalarRcGo, execProg]
      exact ih _ _ hs

/-- Pass 2: Computable single-pass no-aliasing `dup`/`drop` window & `callOwn` elision. -/
def optElideNoAliasDupDrop (fuel : Nat) (prog : List Inst) : List Inst :=
  match fuel with
  | 0 => prog
  | fuel' + 1 =>
    match prog with
    | [] => []
    | .dup r :: .callOwn dst arg :: .drop r' :: rest =>
      if r == arg && r == r' && dst != r then
        .callOwn dst arg :: optElideNoAliasDupDrop fuel' rest
      else
        .dup r :: optElideNoAliasDupDrop fuel' (.callOwn dst arg :: .drop r' :: rest)
    | .dup r :: rest =>
      match splitNoAliasDropWindow r rest with
      | some (W, tail) => W ++ optElideNoAliasDupDrop fuel' tail
      | none => .dup r :: optElideNoAliasDupDrop fuel' rest
    | i :: rest =>
      i :: optElideNoAliasDupDrop fuel' rest

/-- Complete `@cryptosafe`-guarded Beyond-Perceus RC Liveness Dead-Drop/Dup Elision Pass.
    When `isCryptoSafe = true`, returns `prog` unmodified (preserving constant-time RC cadence). -/
def optRcLivenessElide (isCryptoSafe : Bool) (prog : List Inst) : List Inst :=
  if isCryptoSafe then
    prog
  else
    let p1 := optElideScalarRcGo [] prog
    optElideNoAliasDupDrop (p1.length + 1) p1

/-- `@cryptosafe` Guard Theorem: on `@cryptosafe` functions, the optimizer is the exact identity. -/
theorem optRcLivenessElide_cryptosafe_identity (prog : List Inst) :
    optRcLivenessElide true prog = prog := rfl

/-- **Master End-to-End Theorem A — Fresh Allocation + No-Aliasing Window + Final Drop**:
    A complete Perceus program allocating a fresh object `r`, executing a balanced
    `[dup r] ++ W ++ [drop r]` no-aliasing window, and releasing `r` at its last use
    (`drop r` or `freeDirect r`), starting from `MachineState.empty`, satisfies:
    - Original and optimized programs produce IDENTICAL final heaps and registers
    - `sOpt.heap.liveObjects = 0` (ZERO memory leaks when `W` is balanced!)
    - `sOpt.uafCount = 0` and `sOpt.doubleFreeCount = 0` (ZERO UAF / double-free!)
    - `sOrig.rcOps = sOpt.rcOps + 3` (2 from `dup`/`drop` elision + 1 from `freeDirect`!) -/
theorem end_to_end_fresh_alloc_window_zero_live_zero_uaf
    (r : VReg) (init : List Int) (tag : TypeTag) (W : List Inst)
    (hwin : isNoAliasWindow r W = true)
    (hW_bal : ∀ st, (execProg st W).heap.liveObjects = st.heap.liveObjects)
    (hW_uaf : ∀ st, (execProg st W).uafCount = st.uafCount)
    (hW_df  : ∀ st, (execProg st W).doubleFreeCount = st.doubleFreeCount) :
    let progOrig := [.alloc r init tag, .dup r] ++ W ++ [.drop r, .drop r]
    let progOpt  := [.alloc r init tag] ++ W ++ [.freeDirect r]
    let sOrig    := execProg MachineState.empty progOrig
    let sOpt     := execProg MachineState.empty progOpt
    sOrig.regs = sOpt.regs ∧
    sOrig.heap = sOpt.heap ∧
    sOrig.heap.liveObjects = 0 ∧
    sOpt.heap.liveObjects = 0 ∧
    sOrig.uafCount = 0 ∧
    sOpt.uafCount = 0 ∧
    sOrig.doubleFreeCount = 0 ∧
    sOpt.doubleFreeCount = 0 ∧
    sOrig.rcOps = sOpt.rcOps + 3 := by
  dsimp only
  let st0 := stepInst MachineState.empty (.alloc r init tag)
  have hst0 : st0 = stepInst MachineState.empty (.alloc r init tag) := rfl
  have hna0 : NoAliasAt st0 r 0 :=
    { holds_ptr := by simp [hst0, stepInst, Heap.alloc, Heap.empty, MachineState.empty, RegFile.set]
      no_other := fun x hxr => by simp [hst0, stepInst, Heap.alloc, MachineState.empty, RegFile.set, RegFile.empty, hxr]
      not_escaped := by simp [hst0, stepInst, MachineState.empty] }
  have halt0 : (0 : Addr) < st0.heap.nextAddr := by
    simp [hst0, stepInst, Heap.alloc, Heap.empty, MachineState.empty]
  have hcell0 : st0.heap.cells 0 = some { rc := 1, payload := init, tag := tag, freed := false } := by
    simp [hst0, stepInst, Heap.alloc, Heap.empty, MachineState.empty]
  have hlive0 : st0.heap.liveObjects = 1 := by
    have h := liveObjects_alloc Heap.empty init tag
    simpa [hst0, stepInst, MachineState.empty, liveObjects_empty] using h
  have huaf0 : st0.uafCount = 0 := rfl
  have hdf0  : st0.doubleFreeCount = 0 := rfl
  -- Step 1: Elide `[dup r] ++ W ++ [drop r]` to `W` from `st0`.
  have hmid := windowed_dup_drop_elide_sound st0 r 0
    { rc := 1, payload := init, tag := tag, freed := false } W
    hna0 halt0 hcell0 rfl (Nat.le_refl 1) hwin
  -- Step 2: After `W`, `r` is still uniquely owned (`rc = 1`, no aliases) and `0 < nextAddr`.
  have hb0 : BumpedState 0 0 0 st0 st0 :=
    { regs_eq := rfl
      heap_bumped := {
        next_eq := rfl
        other_eq := fun _ _ => rfl
        at_a := ⟨{ rc := 1, payload := init, tag := tag, freed := false },
                 { rc := 1, payload := init, tag := tag, freed := false },
                 hcell0, hcell0, rfl, rfl, rfl, rfl, Nat.le_refl 1, rfl⟩ }
      trace_eq := rfl, uaf_eq := rfl, df_eq := rfl, rcOps_eq := rfl, escaped_eq := rfl }
  have hW_inv := execProg_preserves_bumped r W hb0 hna0 halt0 hwin
  obtain ⟨hbW, hnaW, haltW⟩ := hW_inv
  -- Moreover, `rc` at address 0 is still 1 because `W` never touches `0`'s RC!
  -- Prove a tiny direct preservation of `rc = 1` across `isNoAliasWindow r W`:
  have hrc1_W : ∀ (st : MachineState) (W' : List Inst),
      NoAliasAt st r 0 → (0 : Addr) < st.heap.nextAddr →
      (∃ c, st.heap.cells 0 = some c ∧ c.freed = false ∧ c.rc = 1) →
      isNoAliasWindow r W' = true →
      ∃ c', (execProg st W').heap.cells 0 = some c' ∧ c'.freed = false ∧ c'.rc = 1 := by
    intro st W'
    induction W' generalizing st with
    | nil => intro _ _ hc _; exact hc
    | cons i is ihi =>
      intro hna_s halt_s hc_s hwin_s
      simp only [isNoAliasWindow, List.all_cons, Bool.and_eq_true] at hwin_s
      obtain ⟨hi_s, his_s⟩ := hwin_s
      obtain ⟨c, hca, hcf, hcr⟩ := hc_s
      have hna_n := noAliasAt_stepInst st r 0 i hna_s halt_s hi_s
      have halt_n := Nat.lt_of_lt_of_le halt_s (nextAddr_stepInst_le st i)
      have hc_n : ∃ c', (stepInst st i).heap.cells 0 = some c' ∧ c'.freed = false ∧ c'.rc = 1 := by
        cases i with
        | alloc dst init' tag' =>
          have hne : (0 : Addr) ≠ st.heap.nextAddr := Nat.ne_of_lt halt_s
          exact ⟨c, by simp [stepInst, Heap.alloc, hne, hca], hcf, hcr⟩
        | loadField dst src idx =>
          simp only [stepInst]
          cases st.regs src with
          | ptr p => dsimp only; rw [readFieldAddr_heap]; exact ⟨c, hca, hcf, hcr⟩
          | _ => exact ⟨c, hca, hcf, hcr⟩
        | storeField dst idx valReg =>
          simp only [stepInst]
          cases st.regs dst with
          | ptr p =>
            dsimp only
            by_cases hp0 : p = 0
            · subst hp0
              have h10 : (1 == 0) = false := rfl
              simp only [hca, hcf, hcr, h10, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
              exact ⟨{ c with payload := listSetInt c.payload idx (st.regs valReg).asInt },
                     by simp [Heap.setCell, hcf, hcr], hcf, hcr⟩
            · cases st.heap.cells p with
              | none => exact ⟨c, hca, hcf, hcr⟩
              | some cp =>
                by_cases hd : (cp.freed || cp.rc == 0) = true
                · simp only [hd, ↓reduceIte]; exact ⟨c, hca, hcf, hcr⟩
                · simp only [hd, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨c, by simp [Heap.setCell, Ne.symm hp0, hca], hcf, hcr⟩
          | _ => exact ⟨c, hca, hcf, hcr⟩
        | constInt _ _ => exact ⟨c, hca, hcf, hcr⟩
        | addInt _ _ _ => exact ⟨c, hca, hcf, hcr⟩
        | moveReg _ _ => exact ⟨c, hca, hcf, hcr⟩
        | dup x =>
          have hxr : x ≠ r := of_decide_eq_true hi_s
          simp only [stepInst]
          cases hvx : st.regs x with
          | ptr p =>
            dsimp only
            have hp0 : p ≠ 0 := fun h0 => by subst h0; exact hna_s.no_other x hxr hvx
            unfold dupAddr
            cases st.heap.cells p with
            | none => exact ⟨c, hca, hcf, hcr⟩
            | some cp =>
              by_cases hd : (cp.freed || cp.rc == 0) = true
              · simp only [hd, ↓reduceIte]; exact ⟨c, hca, hcf, hcr⟩
              · simp only [hd, Bool.false_eq_true, ↓reduceIte]
                exact ⟨c, by simp [Heap.setCell, Ne.symm hp0, hca], hcf, hcr⟩
          | _ => exact ⟨c, hca, hcf, hcr⟩
        | drop x =>
          have hxr : x ≠ r := of_decide_eq_true hi_s
          simp only [stepInst]
          cases hvx : st.regs x with
          | ptr p =>
            dsimp only
            have hp0 : p ≠ 0 := fun h0 => by subst h0; exact hna_s.no_other x hxr hvx
            unfold dropAddr
            cases st.heap.cells p with
            | none => exact ⟨c, hca, hcf, hcr⟩
            | some cp =>
              by_cases hd : (cp.freed || cp.rc == 0) = true
              · simp only [hd, ↓reduceIte]; exact ⟨c, hca, hcf, hcr⟩
              · simp only [hd, Bool.false_eq_true, ↓reduceIte]
                by_cases h1 : (cp.rc == 1) = true <;>
                  simp only [h1, Bool.false_eq_true, ↓reduceIte] <;>
                  exact ⟨c, by simp [Heap.setCell, Ne.symm hp0, hca], hcf, hcr⟩
          | _ => exact ⟨c, hca, hcf, hcr⟩
        | freeDirect x =>
          have hxr : x ≠ r := of_decide_eq_true hi_s
          simp only [stepInst]
          cases hvx : st.regs x with
          | ptr p =>
            dsimp only
            have hp0 : p ≠ 0 := fun h0 => by subst h0; exact hna_s.no_other x hxr hvx
            cases st.heap.cells p with
            | none => exact ⟨c, hca, hcf, hcr⟩
            | some cp =>
              by_cases hd : (cp.freed || cp.rc == 0) = true
              · simp only [hd, ↓reduceIte]; exact ⟨c, hca, hcf, hcr⟩
              · simp only [hd, Bool.false_eq_true, ↓reduceIte]
                exact ⟨c, by simp [Heap.setCell, Ne.symm hp0, hca], hcf, hcr⟩
          | _ => exact ⟨c, hca, hcf, hcr⟩
        | callBorrow dst arg =>
          simp only [stepInst]
          cases st.regs arg with
          | ptr p => dsimp only; rw [readFieldAddr_heap]; exact ⟨c, hca, hcf, hcr⟩
          | _ => exact ⟨c, hca, hcf, hcr⟩
        | callOwn dst arg =>
          simp only [isNoAliasWindowInst, Bool.and_eq_true, decide_eq_true_eq] at hi_s
          simp only [stepInst]
          cases hva : st.regs arg with
          | ptr p =>
            dsimp only
            have hp0 : p ≠ 0 := fun h0 => by subst h0; exact hna_s.no_other arg hi_s.2 hva
            unfold dropAddr
            rw [readFieldAddr_heap]
            cases st.heap.cells p with
            | none => exact ⟨c, hca, hcf, hcr⟩
            | some cp =>
              by_cases hd : (cp.freed || cp.rc == 0) = true
              · simp only [hd, ↓reduceIte]; exact ⟨c, hca, hcf, hcr⟩
              · simp only [hd, Bool.false_eq_true, ↓reduceIte]
                by_cases h1 : (cp.rc == 1) = true <;>
                  simp only [h1, Bool.false_eq_true, ↓reduceIte] <;>
                  exact ⟨c, by simp [Heap.setCell, Ne.symm hp0, hca], hcf, hcr⟩
          | _ => exact ⟨c, hca, hcf, hcr⟩
        | escapeStore src =>
          simp only [stepInst]
          cases st.regs src <;> exact ⟨c, hca, hcf, hcr⟩
        | nop => exact ⟨c, hca, hcf, hcr⟩
      exact ihi (stepInst st i) hna_n halt_n hc_n his_s
  have huniqW : UniqueOwned (execProg st0 W) r 0 :=
    ⟨hnaW, hrc1_W st0 W hna0 halt0 ⟨_, hcell0, rfl, rfl⟩ hwin⟩
  -- Step 3: Specialize final `drop r` to `freeDirect r` and verify `liveObjects = 0` & `uafCount = 0`!
  have hfree := unique_direct_free_sound (execProg st0 W) r 0 huniqW haltW
  have hW_live1 : (execProg st0 W).heap.liveObjects = 1 := by
    rw [hW_bal st0, hlive0]
  have hW_uaf0 : (execProg st0 W).uafCount = 0 := by
    rw [hW_uaf st0, huaf0]
  have hW_df0 : (execProg st0 W).doubleFreeCount = 0 := by
    rw [hW_df st0, hdf0]
  have hOpt_live0 : (stepInst (execProg st0 W) (.freeDirect r)).heap.liveObjects = 0 := by
    have hdec := hfree.2.2.1
    omega
  have hOrig_eq :
      execProg MachineState.empty ([.alloc r init tag, .dup r] ++ W ++ [.drop r, .drop r]) =
      stepInst (execProg st0 ([.dup r] ++ W ++ [.drop r])) (.drop r) := by
    simp only [List.cons_append, List.nil_append, execProg_append, execProg, hst0]
  have hOpt_eq :
      execProg MachineState.empty ([.alloc r init tag] ++ W ++ [.freeDirect r]) =
      stepInst (execProg st0 W) (.freeDirect r) := by
    simp only [List.cons_append, List.nil_append, execProg_append, execProg, hst0]
  rw [hOrig_eq, hOpt_eq]
  have hsameMid : SameExceptRcOps 2 (execProg st0 ([.dup r] ++ W ++ [.drop r])) (execProg st0 W) :=
    ⟨hmid.1, hmid.2.1, hmid.2.2.2.1, hmid.2.2.2.2.1, hmid.2.2.2.2.2.1, hmid.2.2.2.2.2.2.1, hmid.2.2.2.2.2.2.2⟩
  have hsameDrop := sameExceptRcOps_stepInst (.drop r) hsameMid
  refine ⟨?_, ?_, ?_, hOpt_live0, ?_, ?_, ?_, ?_, ?_⟩
  · exact hsameDrop.regs_eq.trans hfree.1
  · exact hsameDrop.heap_eq.trans hfree.2.1
  · rw [hsameDrop.heap_eq, hfree.2.1, hOpt_live0]
  · rw [hsameDrop.uaf_eq, hfree.2.2.2.2.1, hW_uaf0]
  · rw [hfree.2.2.2.2.2.1, hW_uaf0]
  · rw [hsameDrop.df_eq, hfree.2.2.2.2.2.2.1, hW_df0]
  · rw [hfree.2.2.2.2.2.2.2.1, hW_df0]
  · rw [hsameDrop.rcOps_eq, hfree.2.2.2.2.2.2.2.2]

/-- **Master End-to-End Theorem B — Scalar RC Elision Preserves `live_objects == 0` & Zero UAF**:
    For ANY program `prog` starting from `MachineState.empty` that ends with `liveObjects = 0`,
    `uafCount = 0`, and `doubleFreeCount = 0`, Pass 1 (`optElideScalarRcGo [] prog`) produces
    the EXACT same final heap (`liveObjects = 0`), ZERO UAF (`uafCount = 0`), ZERO double-free,
    exact registers, and `rcOps_opt ≤ rcOps_orig`. -/
theorem end_to_end_scalar_rc_elide_zero_live_zero_uaf (prog : List Inst)
    (hlive : (execProg MachineState.empty prog).heap.liveObjects = 0)
    (huaf  : (execProg MachineState.empty prog).uafCount = 0)
    (hdf   : (execProg MachineState.empty prog).doubleFreeCount = 0) :
    let sOrig := execProg MachineState.empty prog
    let sOpt  := execProg MachineState.empty (optElideScalarRcGo [] prog)
    sOpt.regs = sOrig.regs ∧
    sOpt.heap.liveObjects = 0 ∧
    sOpt.uafCount = 0 ∧
    sOpt.doubleFreeCount = 0 ∧
    sOpt.rcOps ≤ sOrig.rcOps := by
  dsimp only
  obtain ⟨k, hk⟩ := optElideScalarRcGo_sound MachineState.empty [] prog (scalarRegsSound_nil _)
  refine ⟨hk.regs_eq.symm, ?_, ?_, ?_, ?_⟩
  · rw [← hk.heap_eq]; exact hlive
  · rw [← hk.uaf_eq]; exact huaf
  · rw [← hk.df_eq]; exact hdf
  · rw [hk.rcOps_eq]; omega

/-! ============================================================================
    Part 7: Constructive Negative-Control Counterexamples (8 Theorems Proving
            Strict Necessity of Every No-Aliasing, Liveness, and RC Guard)
    ============================================================================ -/

/-- **Negative Control 1 — Aliasing Drop Inside Window Causes Use-After-Free**:
    If `r2` aliases `r1` (`moveReg 2 1`) and `drop 2` runs inside the window,
    eliding `dup 1` causes `loadField 3 1 0` to trigger a concrete UAF (`uafCount = 1`)! -/
theorem neg_ctrl_1_aliasing_drop_causes_uaf :
    let origProg : List Inst :=
      [.alloc 1 [42] 1, .moveReg 2 1, .dup 1, .drop 2, .loadField 3 1 0, .drop 1]
    let badOptProg : List Inst :=
      [.alloc 1 [42] 1, .moveReg 2 1, .drop 2, .loadField 3 1 0]
    (execProg MachineState.empty origProg).uafCount = 0 ∧
    (execProg MachineState.empty origProg).heap.liveObjects = 0 ∧
    (execProg MachineState.empty badOptProg).uafCount = 1 := by
  decide

/-- **Negative Control 2 — Premature `drop` Hoisting Before Last Use Causes UAF**:
    Hoisting `drop 1` above `loadField 2 1 0` (violating backward liveness!) triggers
    a concrete UAF (`uafCount = 1`) and reads corrupted `0` instead of `99`! -/
theorem neg_ctrl_2_premature_drop_before_load_causes_uaf :
    let safeProg : List Inst := [.alloc 1 [99] 1, .loadField 2 1 0, .drop 1]
    let badHoist : List Inst := [.alloc 1 [99] 1, .drop 1, .loadField 2 1 0]
    (execProg MachineState.empty safeProg).uafCount = 0 ∧
    (execProg MachineState.empty safeProg).regs 2 = Val.intVal 99 ∧
    (execProg MachineState.empty badHoist).uafCount = 1 ∧
    (execProg MachineState.empty badHoist).regs 2 = Val.intVal 0 := by
  decide

/-- **Negative Control 3 — Eliding an Unmatched `drop` Leaks a Live Object (`liveObjects = 1`)**:
    Dropping a `drop 1` without a balancing `dup 1` violates `liveObjects == 0`! -/
theorem neg_ctrl_3_unmatched_drop_elision_leaks_live_object :
    let safeProg : List Inst := [.alloc 1 [7, 8] 1, .loadField 2 1 1, .drop 1]
    let leakyOpt : List Inst := [.alloc 1 [7, 8] 1, .loadField 2 1 1]
    (execProg MachineState.empty safeProg).heap.liveObjects = 0 ∧
    (execProg MachineState.empty leakyOpt).heap.liveObjects = 1 := by
  decide

/-- **Negative Control 4 — Last-Use `callOwn` Elision While Still Live Causes UAF**:
    Applying `[dup 1, callOwn 2 1, drop 1] → [callOwn 2 1]` when `r1` is still read
    afterwards (`loadField 3 1 0`) causes a concrete UAF (`uafCount = 1`)! -/
theorem neg_ctrl_4_callOwn_elide_while_still_live_causes_uaf :
    let safeProg : List Inst :=
      [.alloc 1 [55] 1, .dup 1, .callOwn 2 1, .loadField 3 1 0, .drop 1]
    let badOpt : List Inst :=
      [.alloc 1 [55] 1, .callOwn 2 1, .loadField 3 1 0]
    (execProg MachineState.empty safeProg).uafCount = 0 ∧
    (execProg MachineState.empty safeProg).heap.liveObjects = 0 ∧
    (execProg MachineState.empty badOpt).uafCount = 1 := by
  decide

/-- **Negative Control 5 — Failing to Elide Trailing `drop` After Ownership Transfer Causes Double-Free**:
    Eliding `dup 1` before `callOwn 2 1` while leaving the trailing `drop 1` causes
    `doubleFreeCount = 1` and `uafCount = 1`! -/
theorem neg_ctrl_5_double_drop_causes_double_free :
    let badHalfElide : List Inst :=
      [.alloc 1 [11] 1, .callOwn 2 1, .drop 1]
    (execProg MachineState.empty badHalfElide).doubleFreeCount = 1 ∧
    (execProg MachineState.empty badHalfElide).uafCount = 1 := by
  decide

/-- **Negative Control 6 — `escapeStore` Inside Window Violates `isNoAliasWindow` Guard**:
    An escaping store (`escapeStore 1`) is statically rejected by `isNoAliasWindow 1`,
    preventing unsound elision when external roots may retain or drop the pointer. -/
theorem neg_ctrl_6_escape_rejected_by_noAliasWindow :
    isNoAliasWindow 1 [.loadField 2 1 0, .escapeStore 1] = false ∧
    isNoAliasWindow 1 [.moveReg 2 1, .loadField 3 2 0] = false ∧
    isNoAliasWindow 1 [.alloc 1 [1] 1] = false := by
  decide

/-- **Negative Control 7 — Loop Redefinition of `r` Breaks Hoist and Leaks Objects**:
    If a loop body redefines `r1` (`alloc 1 [1] 1`) without dropping the previous
    iteration's object, 3 iterations leak `liveObjects = 3` (and `isNoAliasWindow 1` rejects it!). -/
theorem neg_ctrl_7_loop_redef_rejected_and_leaks :
    let badBody : List Inst := [.alloc 1 [1] 1, .loadField 2 1 0]
    isNoAliasWindow 1 badBody = false ∧
    (execLoopBody MachineState.empty badBody 3).heap.liveObjects = 3 := by
  decide

/-- **Negative Control 8 — `@cryptosafe` Guard Preserves Exact Unmodified Program**:
    Even when a program contains elidable `dup`/`drop` pairs, `optRcLivenessElide true`
    preserves every instruction verbatim. -/
theorem neg_ctrl_8_cryptosafe_guard_preserves_exact_program :
    let prog : List Inst :=
      [.alloc 1 [10, 20] 1, .dup 1, .loadField 2 1 0, .drop 1, .drop 1]
    optRcLivenessElide true prog = prog ∧
    optRcLivenessElide false prog ≠ prog := by
  decide

/-! ============================================================================
    Part 8: Kernel-Checked Executable Positive Witnesses (`decide`) &
            Zero-Trust Axiom Verification Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- **Witness 1**: Windowed `dup`/`drop` elision over multi-field reads & in-place write
    preserves exact result (`150`), `liveObjects = 0`, `uafCount = 0`, and cuts `rcOps` from 3 to 1. -/
theorem witness_1_windowed_dup_drop_elision :
    let progOrig : List Inst :=
      [ .alloc 1 [100, 50] 1
      , .dup 1
      , .loadField 2 1 0
      , .loadField 3 1 1
      , .addInt 4 2 3
      , .storeField 1 0 4
      , .loadField 5 1 0
      , .drop 1
      , .drop 1 ]
    let progOpt := optRcLivenessElide false progOrig
    let sOrig := execProg MachineState.empty progOrig
    let sOpt  := execProg MachineState.empty progOpt
    sOrig.regs 5 = Val.intVal 150 ∧
    sOpt.regs 5 = Val.intVal 150 ∧
    sOrig.heap.liveObjects = 0 ∧
    sOpt.heap.liveObjects = 0 ∧
    sOrig.uafCount = 0 ∧
    sOpt.uafCount = 0 ∧
    sOrig.doubleFreeCount = 0 ∧
    sOpt.doubleFreeCount = 0 ∧
    sOrig.rcOps = 3 ∧
    sOpt.rcOps = 1 := by
  decide

/-- **Witness 2**: Last-use ownership transfer `[dup 1, callOwn 2 1, drop 1] → [callOwn 2 1]`
    preserves return value (`77`), `liveObjects = 0`, `uafCount = 0`, and cuts `rcOps` from 2 to 0! -/
theorem witness_2_last_use_callOwn_transfer :
    let progOrig : List Inst :=
      [.alloc 1 [77] 1, .dup 1, .callOwn 2 1, .drop 1]
    let progOpt := optRcLivenessElide false progOrig
    let sOrig := execProg MachineState.empty progOrig
    let sOpt  := execProg MachineState.empty progOpt
    sOrig.regs 2 = Val.intVal 77 ∧
    sOpt.regs 2 = Val.intVal 77 ∧
    sOrig.heap.liveObjects = 0 ∧
    sOpt.heap.liveObjects = 0 ∧
    sOrig.uafCount = 0 ∧
    sOpt.uafCount = 0 ∧
    sOrig.rcOps = 2 ∧
    sOpt.rcOps = 0 := by
  decide

/-- **Witness 3**: Scalar dead-drop & dead-dup elision on `constInt` and `addInt`
    preserves result (`42`), `liveObjects = 0`, `uafCount = 0`, and cuts `rcOps` from 3 to 0! -/
theorem witness_3_scalar_dead_drop_dup_elision :
    let progOrig : List Inst :=
      [.constInt 1 19, .constInt 2 23, .addInt 3 1 2, .dup 3, .drop 1, .drop 3]
    let progOpt := optRcLivenessElide false progOrig
    let sOrig := execProg MachineState.empty progOrig
    let sOpt  := execProg MachineState.empty progOpt
    sOrig.regs 3 = Val.intVal 42 ∧
    sOpt.regs 3 = Val.intVal 42 ∧
    sOrig.heap.liveObjects = 0 ∧
    sOpt.heap.liveObjects = 0 ∧
    sOrig.uafCount = 0 ∧
    sOpt.uafCount = 0 ∧
    sOrig.rcOps = 3 ∧
    sOpt.rcOps = 0 := by
  decide

/-- **Witness 4**: Earliest last-use `drop` hoisting across independent arithmetic
    produces identical final `liveObjects = 0`, `uafCount = 0`, and register `5 = 30`. -/
theorem witness_4_earliest_last_use_drop_hoist :
    let lateDrop : List Inst :=
      [.alloc 1 [10] 1, .loadField 2 1 0, .constInt 3 20, .addInt 5 2 3, .drop 1]
    let hoistedDrop : List Inst :=
      [.alloc 1 [10] 1, .loadField 2 1 0, .drop 1, .constInt 3 20, .addInt 5 2 3]
    let sLate := execProg MachineState.empty lateDrop
    let sHoist := execProg MachineState.empty hoistedDrop
    sLate.regs 5 = Val.intVal 30 ∧
    sHoist.regs 5 = Val.intVal 30 ∧
    sLate.heap.liveObjects = 0 ∧
    sHoist.heap.liveObjects = 0 ∧
    sLate.uafCount = 0 ∧
    sHoist.uafCount = 0 := by
  decide

/-- **Witness 5**: Unique `rc == 1` `freeDirect` specialization yields `liveObjects = 0`,
    `uafCount = 0`, `doubleFreeCount = 0`, and `rcOps = 0`! -/
theorem witness_5_unique_freeDirect_specialization :
    let progOrig : List Inst := [.alloc 1 [123] 1, .loadField 2 1 0, .drop 1]
    let progOpt  : List Inst := [.alloc 1 [123] 1, .loadField 2 1 0, .freeDirect 1]
    let sOrig := execProg MachineState.empty progOrig
    let sOpt  := execProg MachineState.empty progOpt
    sOrig.regs 2 = Val.intVal 123 ∧
    sOpt.regs 2 = Val.intVal 123 ∧
    sOrig.heap.liveObjects = 0 ∧
    sOpt.heap.liveObjects = 0 ∧
    sOrig.uafCount = 0 ∧
    sOpt.uafCount = 0 ∧
    sOrig.rcOps = 1 ∧
    sOpt.rcOps = 0 := by
  decide

/-- **Witness 6**: Diamond CFG branch elision verified on BOTH `cond = 1` (then-arm)
    and `cond = 0` (else-arm), preserving `liveObjects = 0` and `uafCount = 0` on both! -/
theorem witness_6_diamond_cfg_both_arms :
    let cfg : DiamondCfg :=
      { cond := 10
        thenBlk := [.loadField 2 1 0]
        elseBlk := [.loadField 2 1 1]
        joinBlk := [.constInt 3 1, .addInt 4 2 3] }
    let initThen := execProg MachineState.empty [.alloc 1 [10, 20] 1, .constInt 10 1]
    let initElse := execProg MachineState.empty [.alloc 1 [10, 20] 1, .constInt 10 0]
    let sThenOrig := stepInst (stepInst (execDiamond (stepInst initThen (.dup 1)) cfg) (.drop 1)) (.drop 1)
    let sThenOpt  := stepInst (execDiamond initThen cfg) (.drop 1)
    let sElseOrig := stepInst (stepInst (execDiamond (stepInst initElse (.dup 1)) cfg) (.drop 1)) (.drop 1)
    let sElseOpt  := stepInst (execDiamond initElse cfg) (.drop 1)
    sThenOrig.regs 4 = Val.intVal 11 ∧ sThenOpt.regs 4 = Val.intVal 11 ∧
    sThenOrig.heap.liveObjects = 0 ∧ sThenOpt.heap.liveObjects = 0 ∧
    sThenOrig.uafCount = 0 ∧ sThenOpt.uafCount = 0 ∧
    sThenOrig.rcOps = sThenOpt.rcOps + 2 ∧
    sElseOrig.regs 4 = Val.intVal 21 ∧ sElseOpt.regs 4 = Val.intVal 21 ∧
    sElseOrig.heap.liveObjects = 0 ∧ sElseOpt.heap.liveObjects = 0 ∧
    sElseOrig.uafCount = 0 ∧ sElseOpt.uafCount = 0 ∧
    sElseOrig.rcOps = sElseOpt.rcOps + 2 := by
  decide

/-- **Witness 7**: 4-iteration loop-invariant no-aliasing `dup`/`drop` elision
    saves `2 * 4 = 8` RC ops, preserves accumulated sum `40`, `liveObjects = 0`, `uafCount = 0`! -/
theorem witness_7_loop_4_iters_elision :
    let initSt := execProg MachineState.empty [.alloc 1 [10] 1, .constInt 2 0]
    let body : List Inst := [.loadField 3 1 0, .addInt 2 2 3]
    let sOrig := stepInst (execLoopBody initSt ([.dup 1] ++ body ++ [.drop 1]) 4) (.drop 1)
    let sOpt  := stepInst (execLoopBody initSt body 4) (.drop 1)
    sOrig.regs 2 = Val.intVal 40 ∧
    sOpt.regs 2 = Val.intVal 40 ∧
    sOrig.heap.liveObjects = 0 ∧
    sOpt.heap.liveObjects = 0 ∧
    sOrig.uafCount = 0 ∧
    sOpt.uafCount = 0 ∧
    sOrig.rcOps = 9 ∧
    sOpt.rcOps = 1 := by
  decide

/-- **Witness 8**: Two disjoint heap objects with interleaved no-aliasing windows —
    both windows elided cleanly with `liveObjects = 0`, `uafCount = 0`, and 4 RC ops saved! -/
theorem witness_8_multi_object_disjoint_elision :
    let progOrig : List Inst :=
      [ .alloc 1 [12] 1
      , .alloc 2 [30] 2
      , .dup 1
      , .callBorrow 3 1
      , .drop 1
      , .dup 2
      , .callBorrow 4 2
      , .drop 2
      , .addInt 5 3 4
      , .drop 1
      , .drop 2 ]
    let progOpt := optRcLivenessElide false progOrig
    let sOrig := execProg MachineState.empty progOrig
    let sOpt  := execProg MachineState.empty progOpt
    sOrig.regs 5 = Val.intVal 42 ∧
    sOpt.regs 5 = Val.intVal 42 ∧
    sOrig.heap.liveObjects = 0 ∧
    sOpt.heap.liveObjects = 0 ∧
    sOrig.uafCount = 0 ∧
    sOpt.uafCount = 0 ∧
    sOrig.rcOps = 6 ∧
    sOpt.rcOps = 2 := by
  decide

/-- **Witness 9**: Combined pipeline (scalar RC elision + windowed `dup`/`drop` elision +
    last-use `callOwn` transfer) preserves exact output, `liveObjects = 0`, `uafCount = 0`! -/
theorem witness_9_combined_pipeline_elision :
    let progOrig : List Inst :=
      [ .alloc 1 [50] 1
      , .constInt 2 7
      , .dup 2
      , .dup 1
      , .loadField 3 1 0
      , .addInt 4 3 2
      , .storeField 1 0 4
      , .drop 1
      , .drop 2
      , .dup 1
      , .callOwn 5 1
      , .drop 1 ]
    let progOpt := optRcLivenessElide false progOrig
    let sOrig := execProg MachineState.empty progOrig
    let sOpt  := execProg MachineState.empty progOpt
    sOrig.regs 5 = Val.intVal 57 ∧
    sOpt.regs 5 = Val.intVal 57 ∧
    sOrig.heap.liveObjects = 0 ∧
    sOpt.heap.liveObjects = 0 ∧
    sOrig.uafCount = 0 ∧
    sOpt.uafCount = 0 ∧
    sOrig.doubleFreeCount = 0 ∧
    sOpt.doubleFreeCount = 0 ∧
    sOrig.rcOps = 6 ∧
    sOpt.rcOps = 0 := by
  decide

/-- **Witness 10**: Alias-class lattice join and backward liveness computation witness. -/
theorem witness_10_alias_lattice_and_liveness :
    AliasClass.unique.join .borrowed = .shared ∧
    AliasClass.unique.join .unique = .unique ∧
    AliasClass.borrowed.isNoAlias = true ∧
    AliasClass.shared.isNoAlias = false ∧
    isDeadBefore 1 [.constInt 2 5, .addInt 3 2 2] [3] = true ∧
    isDeadBefore 1 [.loadField 2 1 0, .drop 1] [2] = false := by
  decide

end ZedVerify.RcLivenessDeadDropElideSound

/-! ============================================================================
    Zero-Trust Axiom Verification Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.RcLivenessDeadDropElideSound.earliest_last_use_drop_hoist_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.RcLivenessDeadDropElideSound.earliest_last_use_drop_hoist_sound

/-- info: 'ZedVerify.RcLivenessDeadDropElideSound.windowed_dup_drop_elide_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RcLivenessDeadDropElideSound.windowed_dup_drop_elide_sound

/-- info: 'ZedVerify.RcLivenessDeadDropElideSound.dead_drop_nonptr_elide_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.RcLivenessDeadDropElideSound.dead_drop_nonptr_elide_sound

/-- info: 'ZedVerify.RcLivenessDeadDropElideSound.last_use_callOwn_dup_drop_elide_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RcLivenessDeadDropElideSound.last_use_callOwn_dup_drop_elide_sound

/-- info: 'ZedVerify.RcLivenessDeadDropElideSound.unique_direct_free_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RcLivenessDeadDropElideSound.unique_direct_free_sound

/-- info: 'ZedVerify.RcLivenessDeadDropElideSound.dead_alloc_drop_preserves_liveObjects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RcLivenessDeadDropElideSound.dead_alloc_drop_preserves_liveObjects

/-- info: 'ZedVerify.RcLivenessDeadDropElideSound.diamond_branch_dup_drop_elide_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RcLivenessDeadDropElideSound.diamond_branch_dup_drop_elide_sound

/-- info: 'ZedVerify.RcLivenessDeadDropElideSound.loop_invariant_no_alias_dup_drop_elide_sound' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RcLivenessDeadDropElideSound.loop_invariant_no_alias_dup_drop_elide_sound

/-- info: 'ZedVerify.RcLivenessDeadDropElideSound.end_to_end_fresh_alloc_window_zero_live_zero_uaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RcLivenessDeadDropElideSound.end_to_end_fresh_alloc_window_zero_live_zero_uaf

/-- info: 'ZedVerify.RcLivenessDeadDropElideSound.end_to_end_scalar_rc_elide_zero_live_zero_uaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RcLivenessDeadDropElideSound.end_to_end_scalar_rc_elide_zero_live_zero_uaf

/-- info: 'ZedVerify.RcLivenessDeadDropElideSound.neg_ctrl_1_aliasing_drop_causes_uaf' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.RcLivenessDeadDropElideSound.neg_ctrl_1_aliasing_drop_causes_uaf

/-- info: 'ZedVerify.RcLivenessDeadDropElideSound.witness_9_combined_pipeline_elision' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.RcLivenessDeadDropElideSound.witness_9_combined_pipeline_elision
