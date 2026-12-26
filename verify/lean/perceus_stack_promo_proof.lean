/-
  Wave 99 — Zero-Trust Lean 4.36.0 Formal Soundness Proof
  Repository: ZedPL/zedc (ZedPL v0.9.1)
  Module: verify/lean/perceus_stack_promo_proof.lean

  Tier-2 Stack-Local & `sret` Promotion Soundness for Perceus Memory Management:
  Proves that promoting non-escaping local aggregates (`localOnly` / E0 and
  `sretDirect` / E1) from the Perceus RC-managed heap to the caller/callee
  stack frame preserves full observational semantics (scalar registers and
  `sret` return payloads) while maintaining zero live heap objects and zero
  Perceus RC operations.

  Key results:
    1. Fail-closed Tier-2 promotion gate (`promoteTier`): requires unique
       ownership, disjoint stack-slot assignment, frame-budget fit, and
       non-escaping classification (`localOnly` or `sretDirect`).
    2. Disjoint stack-slot non-interference: mutating or popping a promoted
       slot never affects any other stack slot.
    3. Single-step & inductive multi-step simulation (`StateSim`): baseline
       Perceus heap execution and Tier-2 promoted execution produce identical
       observable scalar registers and `sret` return payloads for any valid
       statement sequence.
    4. Zero live heap objects & zero RC overhead: when all local aggregates
       in a frame pass the Tier-2 gate, the promoted machine keeps an empty
       heap (`EmptyHeap`, `ZeroLiveHeap`, `liveHeapCount = 0`) and executes
       zero heap allocations and zero Perceus RC operations.
    5. End-to-end `sret` direct handoff soundness and frame-exit parity.
    6. Three concrete negative-control counterexample theorems demonstrating
       that relaxing escape, slot-disjointness, or unique-ownership guards
       breaks observational equivalence.

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/perceus_stack_promo_proof.lean
-/

namespace ZedVerify.PerceusStackPromoProof

/-! ## Section 1: Escape Classes, Allocation Tiers & Fail-Closed Promotion Gate -/

/-- Escape classification for a local aggregate allocation in ZedPL v0.9.1. -/
inductive EscapeClass where
  | localOnly  : EscapeClass  -- E0: strictly confined to defining stack frame
  | sretDirect : EscapeClass  -- E1: returned directly into caller-provided `sret` slot
  | heapEscape : EscapeClass  -- E2: escapes via heap store, closure, global, or ref return
  deriving DecidableEq, Repr

/-- Target storage tier selected by Tier-2 Perceus optimization. -/
inductive AllocTier where
  | perceusHeap : AllocTier   -- Standard Perceus RC-managed heap object
  | stackLocal  : AllocTier   -- Promoted to local stack frame slot (0 RC, 0 heap)
  | stackSret   : AllocTier   -- Promoted to caller-allocated `sret` slot (0 RC, 0 heap)
  deriving DecidableEq, Repr

/-- Static analysis metadata for a candidate local aggregate allocation. -/
structure AggregateSpec where
  arity         : Nat
  escape        : EscapeClass
  isUniqueOwned : Bool
  slotDisjoint  : Bool
  frameFits     : Bool
  deriving DecidableEq, Repr

/-- Fail-closed Tier-2 promotion gate: promotes only uniquely owned, slot-disjoint,
    frame-fitting, non-escaping (`localOnly` or `sretDirect`) aggregates. -/
def promoteTier (spec : AggregateSpec) : AllocTier :=
  if spec.isUniqueOwned && spec.slotDisjoint && spec.frameFits then
    match spec.escape with
    | .localOnly  => .stackLocal
    | .sretDirect => .stackSret
    | .heapEscape => .perceusHeap
  else
    .perceusHeap

/-- Predicate indicating whether a tier is stack-promoted (`stackLocal` or `stackSret`). -/
def isPromoted : AllocTier → Bool
  | .perceusHeap => false
  | .stackLocal  => true
  | .stackSret   => true

/-- **Theorem 1 (`promoteTier_fail_closed_escape`)**:
    Any aggregate classified as `heapEscape` stays on the Perceus heap regardless of
    uniqueness, slot disjointness, or frame size. -/
theorem promoteTier_fail_closed_escape (spec : AggregateSpec)
    (hesc : spec.escape = .heapEscape) :
    promoteTier spec = .perceusHeap := by
  unfold promoteTier
  rw [hesc]
  split <;> rfl

/-- **Theorem 2 (`promoteTier_requires_all_guards`)**:
    Whenever `promoteTier` selects a stack tier (`stackLocal` or `stackSret`), every
    safety guard holds: unique ownership, disjoint stack slot, frame fit, and non-escape. -/
theorem promoteTier_requires_all_guards (spec : AggregateSpec)
    (hp : isPromoted (promoteTier spec) = true) :
    spec.isUniqueOwned = true ∧
    spec.slotDisjoint = true ∧
    spec.frameFits = true ∧
    spec.escape ≠ .heapEscape := by
  unfold promoteTier at hp
  cases hu : spec.isUniqueOwned <;>
  cases hd : spec.slotDisjoint <;>
  cases hf : spec.frameFits <;>
  cases he : spec.escape <;>
  simp [hu, hd, hf, he, isPromoted] at hp ⊢

/-- **Theorem 3 (`promoteTier_characterization`)**:
    Exact positive characterization of `localOnly` and `sretDirect` promotion when all
    static safety guards hold. -/
theorem promoteTier_characterization (spec : AggregateSpec)
    (hu : spec.isUniqueOwned = true)
    (hd : spec.slotDisjoint = true)
    (hf : spec.frameFits = true) :
    (spec.escape = .localOnly → promoteTier spec = .stackLocal) ∧
    (spec.escape = .sretDirect → promoteTier spec = .stackSret) := by
  constructor
  · intro he
    simp [promoteTier, hu, hd, hf, he]
  · intro he
    simp [promoteTier, hu, hd, hf, he]

/-! ## Section 2: Machine Model, Stores & Non-Interference -/

abbrev VarId    := Nat
abbrev Addr     := Nat
abbrev FieldIdx := Nat
abbrev Word     := Nat

/-- A Perceus heap-allocated aggregate object with reference count and payload fields. -/
structure HeapObj where
  rc     : Nat
  fields : List Word
  deriving DecidableEq, Repr

/-- Functional store update helper. -/
def storeSet {α : Type} (m : Nat → Option α) (k : Nat) (v : Option α) : Nat → Option α :=
  fun x => if x = k then v else m x

/-- Scalar register file update helper. -/
def regSet (r : VarId → Word) (x : VarId) (w : Word) : VarId → Word :=
  fun y => if y = x then w else r y

theorem storeSet_eq {α : Type} (m : Nat → Option α) (k : Nat) (v : Option α) :
    storeSet m k v k = v := by
  simp [storeSet]

theorem storeSet_ne {α : Type} (m : Nat → Option α) (k k' : Nat) (v : Option α)
    (hne : k' ≠ k) :
    storeSet m k v k' = m k' := by
  simp [storeSet, hne]

/-- **Theorem 4 (`stack_noninterference_disjoint_slot`)**:
    Writing to or popping a promoted stack slot `s1` leaves every disjoint stack slot
    `s2 ≠ s1` completely unchanged. -/
theorem stack_noninterference_disjoint_slot
    (stk : Addr → Option (List Word)) (s1 s2 : Addr) (v : Option (List Word))
    (hdisj : s2 ≠ s1) :
    storeSet stk s1 v s2 = stk s2 :=
  storeSet_ne stk s1 s2 v hdisj

/-- Heap emptiness predicate: no heap addresses are occupied. -/
def EmptyHeap (h : Addr → Option HeapObj) : Prop :=
  ∀ a, h a = none

/-- Zero live heap objects predicate: no heap address has `rc > 0`. -/
def ZeroLiveHeap (h : Addr → Option HeapObj) : Prop :=
  ∀ a obj, h a = some obj → obj.rc = 0

/-- Computable count of live heap objects (`rc > 0`) over any finite address domain. -/
def liveHeapCount (dom : List Addr) (h : Addr → Option HeapObj) : Nat :=
  match dom with
  | [] => 0
  | a :: rest =>
      let here := match h a with
        | some obj => if obj.rc > 0 then 1 else 0
        | none     => 0
      here + liveHeapCount rest h

theorem emptyHeap_implies_zeroLive {h : Addr → Option HeapObj} (he : EmptyHeap h) :
    ZeroLiveHeap h := by
  intro a obj ha
  rw [he a] at ha
  cases ha

theorem zeroLiveHeap_implies_count_zero {h : Addr → Option HeapObj}
    (hz : ZeroLiveHeap h) :
    ∀ dom : List Addr, liveHeapCount dom h = 0
  | [] => rfl
  | a :: rest => by
      simp only [liveHeapCount]
      have hrest := zeroLiveHeap_implies_count_zero hz rest
      rw [hrest]
      cases ha : h a with
      | none => simp
      | some obj =>
          have hrc : obj.rc = 0 := hz a obj ha
          simp [hrc]

/-! ## Section 3: Core Frame IR & Dual Operational Semantics -/

/-- Frame-level IR statements operating on local aggregates and scalar registers. -/
inductive Stmt where
  /-- Allocate local aggregate `v` at unique address/slot `addr` with `spec` and initial fields. -/
  | allocAgg  (v : VarId) (addr : Addr) (spec : AggregateSpec) (initFields : List Word)
  /-- Read field `idx` of aggregate `v` into scalar register `dst`. -/
  | readField (dst : VarId) (v : VarId) (idx : FieldIdx)
  /-- In-place update field `idx` of uniquely owned aggregate `v` to `val`. -/
  | writeField (v : VarId) (idx : FieldIdx) (val : Word)
  /-- Drop local aggregate `v` at end of scope (Perceus `dec` or stack pop). -/
  | dropAgg   (v : VarId)
  /-- Return aggregate `v` via `sret` into caller-provided output payload and release local binding. -/
  | sretReturn (v : VarId)
  deriving DecidableEq, Repr

/-- Execution state for both the baseline Perceus heap machine and the Tier-2 promoted machine. -/
structure MachineState where
  regs       : VarId → Word
  bindings   : VarId → Option (AllocTier × Addr)
  heap       : Addr → Option HeapObj
  stack      : Addr → Option (List Word)
  sretOut    : Option (List Word)
  heapAllocs : Nat
  rcOps      : Nat

/-- Initial empty frame state with a given initial scalar register file. -/
def initState (initRegs : VarId → Word) : MachineState :=
  { regs       := initRegs
  , bindings   := fun _ => none
  , heap       := fun _ => none
  , stack      := fun _ => none
  , sretOut    := none
  , heapAllocs := 0
  , rcOps      := 0 }

/-- Read field `idx` from a word list with `0` default on out-of-bounds. -/
def readWord (ws : List Word) (idx : FieldIdx) : Word :=
  ws.getD idx 0

/-- Update field `idx` in a word list. -/
def writeWord (ws : List Word) (idx : FieldIdx) (val : Word) : List Word :=
  ws.set idx val

/-- Decrement reference count of a Perceus heap object; frees (`none`) when `rc` reaches `0`. -/
def decHeapAddr (h : Addr → Option HeapObj) (a : Addr) : Addr → Option HeapObj :=
  match h a with
  | none => h
  | some obj =>
      if obj.rc ≤ 1 then
        storeSet h a none
      else
        storeSet h a (some { obj with rc := obj.rc - 1 })

/-- Single-step **Baseline Perceus Heap Semantics**: every `allocAgg` allocates on the
    Perceus heap with `rc = 1`, and every `dropAgg` / `sretReturn` performs an RC decrement. -/
def stepBaseline (st : MachineState) : Stmt → MachineState
  | .allocAgg v addr _spec initFields =>
      { st with
        bindings   := storeSet st.bindings v (some (.perceusHeap, addr))
        heap       := storeSet st.heap addr (some { rc := 1, fields := initFields })
        heapAllocs := st.heapAllocs + 1
        rcOps      := st.rcOps + 1 }
  | .readField dst v idx =>
      match st.bindings v with
      | some (.perceusHeap, addr) =>
          match st.heap addr with
          | some obj => { st with regs := regSet st.regs dst (readWord obj.fields idx) }
          | none     => st
      | _ => st
  | .writeField v idx val =>
      match st.bindings v with
      | some (.perceusHeap, addr) =>
          match st.heap addr with
          | some obj =>
              { st with
                heap := storeSet st.heap addr
                  (some { obj with fields := writeWord obj.fields idx val }) }
          | none => st
      | _ => st
  | .dropAgg v =>
      match st.bindings v with
      | some (.perceusHeap, addr) =>
          { st with
            bindings := storeSet st.bindings v none
            heap     := decHeapAddr st.heap addr
            rcOps    := st.rcOps + 1 }
      | _ => st
  | .sretReturn v =>
      match st.bindings v with
      | some (.perceusHeap, addr) =>
          match st.heap addr with
          | some obj =>
              { st with
                bindings := storeSet st.bindings v none
                heap     := decHeapAddr st.heap addr
                sretOut  := some obj.fields
                rcOps    := st.rcOps + 1 }
          | none => st
      | _ => st

/-- Single-step **Tier-2 Promoted Semantics**: aggregates passing `promoteTier` are
    allocated in the stack frame (`stackLocal` / `stackSret`) with 0 heap allocations
    and 0 Perceus RC operations; non-promoted aggregates fall back to the Perceus heap. -/
def stepPromoted (st : MachineState) : Stmt → MachineState
  | .allocAgg v addr spec initFields =>
      let tier := promoteTier spec
      match tier with
      | .perceusHeap =>
          { st with
            bindings   := storeSet st.bindings v (some (.perceusHeap, addr))
            heap       := storeSet st.heap addr (some { rc := 1, fields := initFields })
            heapAllocs := st.heapAllocs + 1
            rcOps      := st.rcOps + 1 }
      | .stackLocal =>
          { st with
            bindings := storeSet st.bindings v (some (.stackLocal, addr))
            stack    := storeSet st.stack addr (some initFields) }
      | .stackSret =>
          { st with
            bindings := storeSet st.bindings v (some (.stackSret, addr))
            stack    := storeSet st.stack addr (some initFields) }
  | .readField dst v idx =>
      match st.bindings v with
      | some (.perceusHeap, addr) =>
          match st.heap addr with
          | some obj => { st with regs := regSet st.regs dst (readWord obj.fields idx) }
          | none     => st
      | some (.stackLocal, addr) | some (.stackSret, addr) =>
          match st.stack addr with
          | some ws => { st with regs := regSet st.regs dst (readWord ws idx) }
          | none    => st
      | none => st
  | .writeField v idx val =>
      match st.bindings v with
      | some (.perceusHeap, addr) =>
          match st.heap addr with
          | some obj =>
              { st with
                heap := storeSet st.heap addr
                  (some { obj with fields := writeWord obj.fields idx val }) }
          | none => st
      | some (.stackLocal, addr) | some (.stackSret, addr) =>
          match st.stack addr with
          | some ws =>
              { st with
                stack := storeSet st.stack addr (some (writeWord ws idx val)) }
          | none => st
      | none => st
  | .dropAgg v =>
      match st.bindings v with
      | some (.perceusHeap, addr) =>
          { st with
            bindings := storeSet st.bindings v none
            heap     := decHeapAddr st.heap addr
            rcOps    := st.rcOps + 1 }
      | some (.stackLocal, addr) | some (.stackSret, addr) =>
          { st with
            bindings := storeSet st.bindings v none
            stack    := storeSet st.stack addr none }
      | none => st
  | .sretReturn v =>
      match st.bindings v with
      | some (.perceusHeap, addr) =>
          match st.heap addr with
          | some obj =>
              { st with
                bindings := storeSet st.bindings v none
                heap     := decHeapAddr st.heap addr
                sretOut  := some obj.fields
                rcOps    := st.rcOps + 1 }
          | none => st
      | some (.stackLocal, addr) | some (.stackSret, addr) =>
          match st.stack addr with
          | some ws =>
              { st with
                bindings := storeSet st.bindings v none
                stack    := storeSet st.stack addr none
                sretOut  := some ws }
          | none => st
      | none => st

/-- Multi-step execution for the baseline Perceus heap machine. -/
def execBaseline (st : MachineState) : List Stmt → MachineState
  | [] => st
  | s :: rest => execBaseline (stepBaseline st s) rest

/-- Multi-step execution for the Tier-2 promoted machine. -/
def execPromoted (st : MachineState) : List Stmt → MachineState
  | [] => st
  | s :: rest => execPromoted (stepPromoted st s) rest

/-! ## Section 4: Bisimulation Invariant & Observational Equivalence -/

/-- Well-formedness of bindings: every bound variable owns a unique address (no two
    distinct live variables share the same address). -/
def UniqueAddrBindings (b : VarId → Option (AllocTier × Addr)) : Prop :=
  ∀ v1 v2 t1 t2 a1 a2,
    b v1 = some (t1, a1) →
    b v2 = some (t2, a2) →
    a1 = a2 →
    v1 = v2

/-- Simulation relation `StateSim stH stP` between a baseline Perceus heap state `stH`
    and a Tier-2 promoted state `stP`:
    - Observable scalar registers and `sret` return outputs are identical.
    - Bindings have unique addresses (no aliasing between distinct live locals).
    - Every bound variable has the same address in both machines, and:
      - Baseline always stores it on `stH.heap` with `rc = 1`.
      - If promoted (`stackLocal` / `stackSret`), `stP.stack` holds the exact same fields.
      - If unpromoted (`perceusHeap`), `stP.heap` holds the exact same `HeapObj` (`rc = 1`). -/
structure StateSim (stH stP : MachineState) : Prop where
  regs_eq      : stH.regs = stP.regs
  sret_eq      : stH.sretOut = stP.sretOut
  uniq_H       : UniqueAddrBindings stH.bindings
  uniq_P       : UniqueAddrBindings stP.bindings
  bind_none    : ∀ v, stH.bindings v = none ↔ stP.bindings v = none
  bind_some    : ∀ v tP addr,
    stP.bindings v = some (tP, addr) →
    stH.bindings v = some (.perceusHeap, addr)
  bind_some_H  : ∀ v addr,
    stH.bindings v = some (.perceusHeap, addr) →
    ∃ tP, stP.bindings v = some (tP, addr)
  baseline_tier : ∀ v tH addr,
    stH.bindings v = some (tH, addr) → tH = .perceusHeap
  val_sync     : ∀ v tP addr,
    stP.bindings v = some (tP, addr) →
    ∃ fields,
      stH.heap addr = some { rc := 1, fields := fields } ∧
      (match tP with
       | .perceusHeap => stP.heap addr = some { rc := 1, fields := fields }
       | .stackLocal  => stP.stack addr = some fields
       | .stackSret   => stP.stack addr = some fields)

/-- Freshness precondition for `allocAgg`: the newly allocated address/slot `addr` is
    disjoint from all currently bound variables' addresses. -/
def StmtValid (stP : MachineState) : Stmt → Prop
  | .allocAgg v addr _spec _initFields =>
      ∀ w tW aW, w ≠ v → stP.bindings w = some (tW, aW) → aW ≠ addr
  | _ => True

/-- Program-level validity: every statement in `prog` is valid at its execution point. -/
def ProgValid (stP : MachineState) : List Stmt → Prop
  | [] => True
  | s :: rest => StmtValid stP s ∧ ProgValid (stepPromoted stP s) rest

/-- Helper: `initState` satisfies `StateSim` with itself. -/
theorem stateSim_init (initRegs : VarId → Word) :
    StateSim (initState initRegs) (initState initRegs) := by
  refine
    { regs_eq := rfl
      sret_eq := rfl
      uniq_H := fun _ _ _ _ _ _ h _ _ => by cases h
      uniq_P := fun _ _ _ _ _ _ h _ _ => by cases h
      bind_none := fun _ => Iff.rfl
      bind_some := fun _ _ _ h => by cases h
      bind_some_H := fun _ _ h => by cases h
      baseline_tier := fun _ _ _ h => by cases h
      val_sync := fun _ _ _ h => by cases h }

private theorem uniqueAddr_storeSet_some
    {b : VarId → Option (AllocTier × Addr)}
    (huniq : UniqueAddrBindings b)
    (v : VarId) (t : AllocTier) (addr : Addr)
    (hfresh : ∀ w tW aW, w ≠ v → b w = some (tW, aW) → aW ≠ addr) :
    UniqueAddrBindings (storeSet b v (some (t, addr))) := by
  intro v1 v2 t1 t2 a1 a2 h1 h2 haeq
  by_cases hv1 : v1 = v
  · subst hv1
    rw [storeSet_eq] at h1
    injection h1 with h1'
    injection h1' with _ ha1
    by_cases hv2 : v2 = v1
    · exact hv2.symm
    · rw [storeSet_ne _ _ _ _ hv2] at h2
      have hne := hfresh v2 t2 a2 hv2 h2
      exact absurd (haeq.symm.trans ha1.symm) hne
  · rw [storeSet_ne _ _ _ _ hv1] at h1
    by_cases hv2 : v2 = v
    · subst hv2
      rw [storeSet_eq] at h2
      injection h2 with h2'
      injection h2' with _ ha2
      have hne := hfresh v1 t1 a1 hv1 h1
      exact absurd (haeq.trans ha2.symm) hne
    · rw [storeSet_ne _ _ _ _ hv2] at h2
      exact huniq v1 v2 t1 t2 a1 a2 h1 h2 haeq

private theorem uniqueAddr_storeSet_none
    {b : VarId → Option (AllocTier × Addr)}
    (huniq : UniqueAddrBindings b)
    (v : VarId) :
    UniqueAddrBindings (storeSet b v none) := by
  intro v1 v2 t1 t2 a1 a2 h1 h2 haeq
  by_cases hv1 : v1 = v
  · subst hv1; rw [storeSet_eq] at h1; cases h1
  · rw [storeSet_ne _ _ _ _ hv1] at h1
    by_cases hv2 : v2 = v
    · subst hv2; rw [storeSet_eq] at h2; cases h2
    · rw [storeSet_ne _ _ _ _ hv2] at h2
      exact huniq v1 v2 t1 t2 a1 a2 h1 h2 haeq

/-- Helper for `dropAgg` and `sretReturn`: unbinding `v` and clearing `addr` on both
    machines preserves `StateSim` for any shared `newSret`. -/
private theorem stateSim_unbind_clear
    {stH stP : MachineState} (hsim : StateSim stH stP)
    {v : VarId} {tP : AllocTier} {addr : Addr}
    (hbP : stP.bindings v = some (tP, addr))
    (newSret : Option (List Word))
    (newHeapP : Addr → Option HeapObj) (newStackP : Addr → Option (List Word))
    (hHeapOther : ∀ aW, aW ≠ addr → newHeapP aW = stP.heap aW)
    (hStackOther : ∀ aW, aW ≠ addr → newStackP aW = stP.stack aW)
    (rcH rcP : Nat) :
    StateSim
      { stH with
        bindings := storeSet stH.bindings v none
        heap     := storeSet stH.heap addr none
        sretOut  := newSret
        rcOps    := rcH }
      { stP with
        bindings := storeSet stP.bindings v none
        heap     := newHeapP
        stack    := newStackP
        sretOut  := newSret
        rcOps    := rcP } := by
  refine
    { regs_eq := hsim.regs_eq
      sret_eq := rfl
      uniq_H := uniqueAddr_storeSet_none hsim.uniq_H v
      uniq_P := uniqueAddr_storeSet_none hsim.uniq_P v
      bind_none := by
        intro w
        by_cases hw : w = v
        · subst hw; simp [storeSet_eq]
        · simp [storeSet_ne _ _ _ _ hw, hsim.bind_none w]
      bind_some := by
        intro w tW aW hbW
        by_cases hw : w = v
        · subst hw; simp [storeSet_eq] at hbW
        · simp only [storeSet_ne _ _ _ _ hw] at hbW ⊢
          exact hsim.bind_some w tW aW hbW
      bind_some_H := by
        intro w aW hbW
        by_cases hw : w = v
        · subst hw; simp [storeSet_eq] at hbW
        · simp only [storeSet_ne _ _ _ _ hw] at hbW
          rcases hsim.bind_some_H w aW hbW with ⟨tW, hW⟩
          exact ⟨tW, by simp [storeSet_ne _ _ _ _ hw, hW]⟩
      baseline_tier := by
        intro w tW aW hbW
        by_cases hw : w = v
        · subst hw; simp [storeSet_eq] at hbW
        · simp only [storeSet_ne _ _ _ _ hw] at hbW
          exact hsim.baseline_tier w tW aW hbW
      val_sync := by
        intro w tW aW hbW
        by_cases hw : w = v
        · subst hw; simp [storeSet_eq] at hbW
        · simp only [storeSet_ne _ _ _ _ hw] at hbW
          have hneA : aW ≠ addr :=
            fun heq => hw (hsim.uniq_P w v tW tP aW addr hbW hbP heq)
          rcases hsim.val_sync w tW aW hbW with ⟨fsW, hHW, hPW⟩
          refine ⟨fsW, by simp [storeSet_ne _ _ _ _ hneA, hHW], ?_⟩
          cases tW with
          | perceusHeap => simp [hHeapOther aW hneA, hPW]
          | stackLocal  => simp [hStackOther aW hneA, hPW]
          | stackSret   => simp [hStackOther aW hneA, hPW] }

/-- **Theorem 5 (`single_step_simulation`)**:
    Every valid IR statement preserves the `StateSim` bisimulation invariant between
    the baseline Perceus heap machine and the Tier-2 promoted machine. -/
theorem single_step_simulation
    {stH stP : MachineState} (hsim : StateSim stH stP)
    (s : Stmt) (hval : StmtValid stP s) :
    StateSim (stepBaseline stH s) (stepPromoted stP s) := by
  cases s with
  | allocAgg v addr spec initFields =>
      have hfreshP : ∀ w tW aW, w ≠ v → stP.bindings w = some (tW, aW) → aW ≠ addr := hval
      have hfreshH : ∀ w tW aW, w ≠ v → stH.bindings w = some (tW, aW) → aW ≠ addr := by
        intro w tW aW hne hbH
        have htH := hsim.baseline_tier w tW aW hbH
        subst htH
        rcases hsim.bind_some_H w aW hbH with ⟨tP, hbP⟩
        exact hfreshP w tP aW hne hbP
      cases ht : promoteTier spec with
      | perceusHeap =>
          simp only [stepBaseline, stepPromoted, ht]
          refine
            { regs_eq := hsim.regs_eq
              sret_eq := hsim.sret_eq
              uniq_H := uniqueAddr_storeSet_some hsim.uniq_H v .perceusHeap addr hfreshH
              uniq_P := uniqueAddr_storeSet_some hsim.uniq_P v .perceusHeap addr hfreshP
              bind_none := by
                intro w
                by_cases hw : w = v
                · subst hw; simp [storeSet_eq]
                · simp [storeSet_ne _ _ _ _ hw, hsim.bind_none w]
              bind_some := by
                intro w tP a hbP
                by_cases hw : w = v
                · subst hw
                  simp only [storeSet_eq, Option.some.injEq, Prod.mk.injEq] at hbP
                  rcases hbP with ⟨rfl, rfl⟩
                  simp [storeSet_eq]
                · simp only [storeSet_ne _ _ _ _ hw] at hbP ⊢
                  exact hsim.bind_some w tP a hbP
              bind_some_H := by
                intro w a hbH
                by_cases hw : w = v
                · subst hw
                  simp only [storeSet_eq, Option.some.injEq, Prod.mk.injEq] at hbH
                  rcases hbH with ⟨_, rfl⟩
                  exact ⟨.perceusHeap, by simp [storeSet_eq]⟩
                · simp only [storeSet_ne _ _ _ _ hw] at hbH
                  rcases hsim.bind_some_H w a hbH with ⟨tP, hbP⟩
                  exact ⟨tP, by simp [storeSet_ne _ _ _ _ hw, hbP]⟩
              baseline_tier := by
                intro w tH a hbH
                by_cases hw : w = v
                · subst hw
                  simp only [storeSet_eq, Option.some.injEq, Prod.mk.injEq] at hbH
                  exact hbH.1.symm
                · simp only [storeSet_ne _ _ _ _ hw] at hbH
                  exact hsim.baseline_tier w tH a hbH
              val_sync := by
                intro w tP a hbP
                by_cases hw : w = v
                · subst hw
                  simp only [storeSet_eq, Option.some.injEq, Prod.mk.injEq] at hbP
                  rcases hbP with ⟨rfl, rfl⟩
                  exact ⟨initFields, by simp [storeSet_eq], by simp [storeSet_eq]⟩
                · simp only [storeSet_ne _ _ _ _ hw] at hbP
                  have hneA : a ≠ addr := hfreshP w tP a hw hbP
                  rcases hsim.val_sync w tP a hbP with ⟨fs, hH, hP⟩
                  refine ⟨fs, by simp [storeSet_ne _ _ _ _ hneA, hH], ?_⟩
                  cases tP <;> simp [storeSet_ne _ _ _ _ hneA, hP] }
      | stackLocal =>
          simp only [stepBaseline, stepPromoted, ht]
          refine
            { regs_eq := hsim.regs_eq
              sret_eq := hsim.sret_eq
              uniq_H := uniqueAddr_storeSet_some hsim.uniq_H v .perceusHeap addr hfreshH
              uniq_P := uniqueAddr_storeSet_some hsim.uniq_P v .stackLocal addr hfreshP
              bind_none := by
                intro w
                by_cases hw : w = v
                · subst hw; simp [storeSet_eq]
                · simp [storeSet_ne _ _ _ _ hw, hsim.bind_none w]
              bind_some := by
                intro w tP a hbP
                by_cases hw : w = v
                · subst hw
                  simp only [storeSet_eq, Option.some.injEq, Prod.mk.injEq] at hbP
                  rcases hbP with ⟨rfl, rfl⟩
                  simp [storeSet_eq]
                · simp only [storeSet_ne _ _ _ _ hw] at hbP ⊢
                  exact hsim.bind_some w tP a hbP
              bind_some_H := by
                intro w a hbH
                by_cases hw : w = v
                · subst hw
                  simp only [storeSet_eq, Option.some.injEq, Prod.mk.injEq] at hbH
                  rcases hbH with ⟨_, rfl⟩
                  exact ⟨.stackLocal, by simp [storeSet_eq]⟩
                · simp only [storeSet_ne _ _ _ _ hw] at hbH
                  rcases hsim.bind_some_H w a hbH with ⟨tP, hbP⟩
                  exact ⟨tP, by simp [storeSet_ne _ _ _ _ hw, hbP]⟩
              baseline_tier := by
                intro w tH a hbH
                by_cases hw : w = v
                · subst hw
                  simp only [storeSet_eq, Option.some.injEq, Prod.mk.injEq] at hbH
                  exact hbH.1.symm
                · simp only [storeSet_ne _ _ _ _ hw] at hbH
                  exact hsim.baseline_tier w tH a hbH
              val_sync := by
                intro w tP a hbP
                by_cases hw : w = v
                · subst hw
                  simp only [storeSet_eq, Option.some.injEq, Prod.mk.injEq] at hbP
                  rcases hbP with ⟨rfl, rfl⟩
                  exact ⟨initFields, by simp [storeSet_eq], by simp [storeSet_eq]⟩
                · simp only [storeSet_ne _ _ _ _ hw] at hbP
                  have hneA : a ≠ addr := hfreshP w tP a hw hbP
                  rcases hsim.val_sync w tP a hbP with ⟨fs, hH, hP⟩
                  refine ⟨fs, by simp [storeSet_ne _ _ _ _ hneA, hH], ?_⟩
                  cases tP <;> simp [storeSet_ne _ _ _ _ hneA, hP] }
      | stackSret =>
          simp only [stepBaseline, stepPromoted, ht]
          refine
            { regs_eq := hsim.regs_eq
              sret_eq := hsim.sret_eq
              uniq_H := uniqueAddr_storeSet_some hsim.uniq_H v .perceusHeap addr hfreshH
              uniq_P := uniqueAddr_storeSet_some hsim.uniq_P v .stackSret addr hfreshP
              bind_none := by
                intro w
                by_cases hw : w = v
                · subst hw; simp [storeSet_eq]
                · simp [storeSet_ne _ _ _ _ hw, hsim.bind_none w]
              bind_some := by
                intro w tP a hbP
                by_cases hw : w = v
                · subst hw
                  simp only [storeSet_eq, Option.some.injEq, Prod.mk.injEq] at hbP
                  rcases hbP with ⟨rfl, rfl⟩
                  simp [storeSet_eq]
                · simp only [storeSet_ne _ _ _ _ hw] at hbP ⊢
                  exact hsim.bind_some w tP a hbP
              bind_some_H := by
                intro w a hbH
                by_cases hw : w = v
                · subst hw
                  simp only [storeSet_eq, Option.some.injEq, Prod.mk.injEq] at hbH
                  rcases hbH with ⟨_, rfl⟩
                  exact ⟨.stackSret, by simp [storeSet_eq]⟩
                · simp only [storeSet_ne _ _ _ _ hw] at hbH
                  rcases hsim.bind_some_H w a hbH with ⟨tP, hbP⟩
                  exact ⟨tP, by simp [storeSet_ne _ _ _ _ hw, hbP]⟩
              baseline_tier := by
                intro w tH a hbH
                by_cases hw : w = v
                · subst hw
                  simp only [storeSet_eq, Option.some.injEq, Prod.mk.injEq] at hbH
                  exact hbH.1.symm
                · simp only [storeSet_ne _ _ _ _ hw] at hbH
                  exact hsim.baseline_tier w tH a hbH
              val_sync := by
                intro w tP a hbP
                by_cases hw : w = v
                · subst hw
                  simp only [storeSet_eq, Option.some.injEq, Prod.mk.injEq] at hbP
                  rcases hbP with ⟨rfl, rfl⟩
                  exact ⟨initFields, by simp [storeSet_eq], by simp [storeSet_eq]⟩
                · simp only [storeSet_ne _ _ _ _ hw] at hbP
                  have hneA : a ≠ addr := hfreshP w tP a hw hbP
                  rcases hsim.val_sync w tP a hbP with ⟨fs, hH, hP⟩
                  refine ⟨fs, by simp [storeSet_ne _ _ _ _ hneA, hH], ?_⟩
                  cases tP <;> simp [storeSet_ne _ _ _ _ hneA, hP] }
  | readField dst v idx =>
      cases hbP : stP.bindings v with
      | none =>
          have hbH : stH.bindings v = none := (hsim.bind_none v).mpr hbP
          simp only [stepBaseline, stepPromoted, hbH, hbP]
          exact hsim
      | some p =>
          rcases p with ⟨tP, addr⟩
          have hbH : stH.bindings v = some (.perceusHeap, addr) := hsim.bind_some v tP addr hbP
          rcases hsim.val_sync v tP addr hbP with ⟨fs, hH, hP⟩
          cases tP <;>
          · simp only [stepBaseline, stepPromoted, hbH, hbP, hH, hP]
            exact
              { regs_eq := by rw [hsim.regs_eq]
                sret_eq := hsim.sret_eq
                uniq_H := hsim.uniq_H
                uniq_P := hsim.uniq_P
                bind_none := hsim.bind_none
                bind_some := hsim.bind_some
                bind_some_H := hsim.bind_some_H
                baseline_tier := hsim.baseline_tier
                val_sync := hsim.val_sync }
  | writeField v idx val =>
      cases hbP : stP.bindings v with
      | none =>
          have hbH : stH.bindings v = none := (hsim.bind_none v).mpr hbP
          simp only [stepBaseline, stepPromoted, hbH, hbP]
          exact hsim
      | some p =>
          rcases p with ⟨tP, addr⟩
          have hbH : stH.bindings v = some (.perceusHeap, addr) := hsim.bind_some v tP addr hbP
          rcases hsim.val_sync v tP addr hbP with ⟨fs, hH, hP⟩
          cases tP with
          | perceusHeap =>
              simp only [stepBaseline, stepPromoted, hbH, hbP, hH, hP]
              refine
                { regs_eq := hsim.regs_eq
                  sret_eq := hsim.sret_eq
                  uniq_H := hsim.uniq_H
                  uniq_P := hsim.uniq_P
                  bind_none := hsim.bind_none
                  bind_some := hsim.bind_some
                  bind_some_H := hsim.bind_some_H
                  baseline_tier := hsim.baseline_tier
                  val_sync := ?_ }
              intro w tW aW hbW
              by_cases hw : w = v
              · subst hw
                rw [hbP] at hbW
                injection hbW with hpair
                injection hpair with htW haW
                subst htW; subst haW
                exact ⟨writeWord fs idx val, by simp [storeSet_eq], by simp [storeSet_eq]⟩
              · have hneA : aW ≠ addr := fun heq => hw (hsim.uniq_P w v tW .perceusHeap aW addr hbW hbP heq)
                rcases hsim.val_sync w tW aW hbW with ⟨fsW, hHW, hPW⟩
                refine ⟨fsW, by simp [storeSet_ne _ _ _ _ hneA, hHW], ?_⟩
                cases tW <;> simp [storeSet_ne _ _ _ _ hneA, hPW]
          | stackLocal =>
              simp only [stepBaseline, stepPromoted, hbH, hbP, hH, hP]
              refine
                { regs_eq := hsim.regs_eq
                  sret_eq := hsim.sret_eq
                  uniq_H := hsim.uniq_H
                  uniq_P := hsim.uniq_P
                  bind_none := hsim.bind_none
                  bind_some := hsim.bind_some
                  bind_some_H := hsim.bind_some_H
                  baseline_tier := hsim.baseline_tier
                  val_sync := ?_ }
              intro w tW aW hbW
              by_cases hw : w = v
              · subst hw
                rw [hbP] at hbW
                injection hbW with hpair
                injection hpair with htW haW
                subst htW; subst haW
                exact ⟨writeWord fs idx val, by simp [storeSet_eq], by simp [storeSet_eq]⟩
              · have hneA : aW ≠ addr := fun heq => hw (hsim.uniq_P w v tW .stackLocal aW addr hbW hbP heq)
                rcases hsim.val_sync w tW aW hbW with ⟨fsW, hHW, hPW⟩
                refine ⟨fsW, by simp [storeSet_ne _ _ _ _ hneA, hHW], ?_⟩
                cases tW <;> simp [storeSet_ne _ _ _ _ hneA, hPW]
          | stackSret =>
              simp only [stepBaseline, stepPromoted, hbH, hbP, hH, hP]
              refine
                { regs_eq := hsim.regs_eq
                  sret_eq := hsim.sret_eq
                  uniq_H := hsim.uniq_H
                  uniq_P := hsim.uniq_P
                  bind_none := hsim.bind_none
                  bind_some := hsim.bind_some
                  bind_some_H := hsim.bind_some_H
                  baseline_tier := hsim.baseline_tier
                  val_sync := ?_ }
              intro w tW aW hbW
              by_cases hw : w = v
              · subst hw
                rw [hbP] at hbW
                injection hbW with hpair
                injection hpair with htW haW
                subst htW; subst haW
                exact ⟨writeWord fs idx val, by simp [storeSet_eq], by simp [storeSet_eq]⟩
              · have hneA : aW ≠ addr := fun heq => hw (hsim.uniq_P w v tW .stackSret aW addr hbW hbP heq)
                rcases hsim.val_sync w tW aW hbW with ⟨fsW, hHW, hPW⟩
                refine ⟨fsW, by simp [storeSet_ne _ _ _ _ hneA, hHW], ?_⟩
                cases tW <;> simp [storeSet_ne _ _ _ _ hneA, hPW]
  | dropAgg v =>
      cases hbP : stP.bindings v with
      | none =>
          have hbH : stH.bindings v = none := (hsim.bind_none v).mpr hbP
          simp only [stepBaseline, stepPromoted, hbH, hbP]
          exact hsim
      | some p =>
          rcases p with ⟨tP, addr⟩
          have hbH : stH.bindings v = some (.perceusHeap, addr) := hsim.bind_some v tP addr hbP
          rcases hsim.val_sync v tP addr hbP with ⟨fs, hH, hP⟩
          have hdecH : decHeapAddr stH.heap addr = storeSet stH.heap addr none := by
            simp [decHeapAddr, hH]
          cases tP with
          | perceusHeap =>
              have hdecP : decHeapAddr stP.heap addr = storeSet stP.heap addr none := by
                simp [decHeapAddr, hP]
              simp only [stepBaseline, stepPromoted, hbH, hbP, hdecH, hdecP]
              rw [hsim.sret_eq]
              exact stateSim_unbind_clear hsim hbP stP.sretOut
                (storeSet stP.heap addr none) stP.stack
                (fun aW hne => storeSet_ne _ _ _ _ hne) (fun _ _ => rfl)
                (stH.rcOps + 1) (stP.rcOps + 1)
          | stackLocal =>
              simp only [stepBaseline, stepPromoted, hbH, hbP, hdecH]
              rw [hsim.sret_eq]
              exact stateSim_unbind_clear hsim hbP stP.sretOut
                stP.heap (storeSet stP.stack addr none)
                (fun _ _ => rfl) (fun aW hne => storeSet_ne _ _ _ _ hne)
                (stH.rcOps + 1) stP.rcOps
          | stackSret =>
              simp only [stepBaseline, stepPromoted, hbH, hbP, hdecH]
              rw [hsim.sret_eq]
              exact stateSim_unbind_clear hsim hbP stP.sretOut
                stP.heap (storeSet stP.stack addr none)
                (fun _ _ => rfl) (fun aW hne => storeSet_ne _ _ _ _ hne)
                (stH.rcOps + 1) stP.rcOps
  | sretReturn v =>
      cases hbP : stP.bindings v with
      | none =>
          have hbH : stH.bindings v = none := (hsim.bind_none v).mpr hbP
          simp only [stepBaseline, stepPromoted, hbH, hbP]
          exact hsim
      | some p =>
          rcases p with ⟨tP, addr⟩
          have hbH : stH.bindings v = some (.perceusHeap, addr) := hsim.bind_some v tP addr hbP
          rcases hsim.val_sync v tP addr hbP with ⟨fs, hH, hP⟩
          have hdecH : decHeapAddr stH.heap addr = storeSet stH.heap addr none := by
            simp [decHeapAddr, hH]
          cases tP with
          | perceusHeap =>
              have hdecP : decHeapAddr stP.heap addr = storeSet stP.heap addr none := by
                simp [decHeapAddr, hP]
              simp only [stepBaseline, stepPromoted, hbH, hbP, hH, hP, hdecH, hdecP]
              exact stateSim_unbind_clear hsim hbP (some fs)
                (storeSet stP.heap addr none) stP.stack
                (fun aW hne => storeSet_ne _ _ _ _ hne) (fun _ _ => rfl)
                (stH.rcOps + 1) (stP.rcOps + 1)
          | stackLocal =>
              simp only [stepBaseline, stepPromoted, hbH, hbP, hH, hP, hdecH]
              exact stateSim_unbind_clear hsim hbP (some fs)
                stP.heap (storeSet stP.stack addr none)
                (fun _ _ => rfl) (fun aW hne => storeSet_ne _ _ _ _ hne)
                (stH.rcOps + 1) stP.rcOps
          | stackSret =>
              simp only [stepBaseline, stepPromoted, hbH, hbP, hH, hP, hdecH]
              exact stateSim_unbind_clear hsim hbP (some fs)
                stP.heap (storeSet stP.stack addr none)
                (fun _ _ => rfl) (fun aW hne => storeSet_ne _ _ _ _ hne)
                (stH.rcOps + 1) stP.rcOps

/-- **Theorem 6 (`multi_step_simulation`)**:
    For any valid program `prog`, executing `prog` under the Tier-2 promoted machine
    preserves `StateSim` and produces the exact same observable scalar register file and
    `sret` return payload as the baseline Perceus heap machine. -/
theorem multi_step_simulation
    (prog : List Stmt) {stH stP : MachineState}
    (hsim : StateSim stH stP) (hval : ProgValid stP prog) :
    StateSim (execBaseline stH prog) (execPromoted stP prog) ∧
    (execBaseline stH prog).regs = (execPromoted stP prog).regs ∧
    (execBaseline stH prog).sretOut = (execPromoted stP prog).sretOut := by
  induction prog generalizing stH stP with
  | nil =>
      exact ⟨hsim, hsim.regs_eq, hsim.sret_eq⟩
  | cons s rest ih =>
      rcases hval with ⟨hs, hrest⟩
      have hsim' := single_step_simulation hsim s hs
      exact ih hsim' hrest

/-! ## Section 5: Zero Live Heap Objects & Zero Perceus RC Overhead -/

/-- All aggregate allocations in `prog` pass the Tier-2 promotion gate. -/
def AllPromoted : List Stmt → Prop
  | [] => True
  | .allocAgg _ _ spec _ :: rest => isPromoted (promoteTier spec) = true ∧ AllPromoted rest
  | _ :: rest => AllPromoted rest

/-- State invariant: no live variable is bound to the Perceus heap, the heap is empty,
    and zero heap allocations / zero RC operations have been executed. -/
structure ZeroHeapInv (st : MachineState) : Prop where
  empty_heap  : EmptyHeap st.heap
  no_heap_var : ∀ v a, st.bindings v ≠ some (.perceusHeap, a)
  zero_allocs : st.heapAllocs = 0
  zero_rc     : st.rcOps = 0

theorem zeroHeapInv_init (initRegs : VarId → Word) :
    ZeroHeapInv (initState initRegs) := by
  refine
    { empty_heap := fun _ => rfl
      no_heap_var := fun _ _ h => by cases h
      zero_allocs := rfl
      zero_rc := rfl }

private theorem stepPromoted_preserves_zeroHeapInv
    {st : MachineState} (hinv : ZeroHeapInv st) (s : Stmt)
    (hp : match s with | .allocAgg _ _ spec _ => isPromoted (promoteTier spec) = true | _ => True) :
    ZeroHeapInv (stepPromoted st s) := by
  cases s with
  | allocAgg v addr spec initFields =>
      cases ht : promoteTier spec with
      | perceusHeap =>
          simp [ht, isPromoted] at hp
      | stackLocal =>
          refine
            { empty_heap := by simp [stepPromoted, ht]; exact hinv.empty_heap
              no_heap_var := by
                intro w a hb
                by_cases hw : w = v
                · subst hw; simp [stepPromoted, ht, storeSet_eq] at hb
                · simp [stepPromoted, ht, storeSet_ne _ _ _ _ hw] at hb
                  exact hinv.no_heap_var w a hb
              zero_allocs := by simp [stepPromoted, ht, hinv.zero_allocs]
              zero_rc := by simp [stepPromoted, ht, hinv.zero_rc] }
      | stackSret =>
          refine
            { empty_heap := by simp [stepPromoted, ht]; exact hinv.empty_heap
              no_heap_var := by
                intro w a hb
                by_cases hw : w = v
                · subst hw; simp [stepPromoted, ht, storeSet_eq] at hb
                · simp [stepPromoted, ht, storeSet_ne _ _ _ _ hw] at hb
                  exact hinv.no_heap_var w a hb
              zero_allocs := by simp [stepPromoted, ht, hinv.zero_allocs]
              zero_rc := by simp [stepPromoted, ht, hinv.zero_rc] }
  | readField dst v idx =>
      cases hb : st.bindings v with
      | none => simp only [stepPromoted, hb]; exact hinv
      | some p =>
          rcases p with ⟨t, addr⟩
          cases t with
          | perceusHeap => exact absurd hb (hinv.no_heap_var v addr)
          | stackLocal =>
              cases hs : st.stack addr with
              | none => simp only [stepPromoted, hb, hs]; exact hinv
              | some ws =>
                  refine
                    { empty_heap := by simp [stepPromoted, hb, hs]; exact hinv.empty_heap
                      no_heap_var := by simp [stepPromoted, hb, hs]; exact hinv.no_heap_var
                      zero_allocs := by simp [stepPromoted, hb, hs, hinv.zero_allocs]
                      zero_rc := by simp [stepPromoted, hb, hs, hinv.zero_rc] }
          | stackSret =>
              cases hs : st.stack addr with
              | none => simp only [stepPromoted, hb, hs]; exact hinv
              | some ws =>
                  refine
                    { empty_heap := by simp [stepPromoted, hb, hs]; exact hinv.empty_heap
                      no_heap_var := by simp [stepPromoted, hb, hs]; exact hinv.no_heap_var
                      zero_allocs := by simp [stepPromoted, hb, hs, hinv.zero_allocs]
                      zero_rc := by simp [stepPromoted, hb, hs, hinv.zero_rc] }
  | writeField v idx val =>
      cases hb : st.bindings v with
      | none => simp only [stepPromoted, hb]; exact hinv
      | some p =>
          rcases p with ⟨t, addr⟩
          cases t with
          | perceusHeap => exact absurd hb (hinv.no_heap_var v addr)
          | stackLocal =>
              cases hs : st.stack addr with
              | none => simp only [stepPromoted, hb, hs]; exact hinv
              | some ws =>
                  refine
                    { empty_heap := by simp [stepPromoted, hb, hs]; exact hinv.empty_heap
                      no_heap_var := by simp [stepPromoted, hb, hs]; exact hinv.no_heap_var
                      zero_allocs := by simp [stepPromoted, hb, hs, hinv.zero_allocs]
                      zero_rc := by simp [stepPromoted, hb, hs, hinv.zero_rc] }
          | stackSret =>
              cases hs : st.stack addr with
              | none => simp only [stepPromoted, hb, hs]; exact hinv
              | some ws =>
                  refine
                    { empty_heap := by simp [stepPromoted, hb, hs]; exact hinv.empty_heap
                      no_heap_var := by simp [stepPromoted, hb, hs]; exact hinv.no_heap_var
                      zero_allocs := by simp [stepPromoted, hb, hs, hinv.zero_allocs]
                      zero_rc := by simp [stepPromoted, hb, hs, hinv.zero_rc] }
  | dropAgg v =>
      cases hb : st.bindings v with
      | none => simp only [stepPromoted, hb]; exact hinv
      | some p =>
          rcases p with ⟨t, addr⟩
          cases t with
          | perceusHeap => exact absurd hb (hinv.no_heap_var v addr)
          | stackLocal =>
              refine
                { empty_heap := by simp [stepPromoted, hb]; exact hinv.empty_heap
                  no_heap_var := by
                    intro w a hbw
                    by_cases hw : w = v
                    · subst hw; simp [stepPromoted, hb, storeSet_eq] at hbw
                    · simp [stepPromoted, hb, storeSet_ne _ _ _ _ hw] at hbw
                      exact hinv.no_heap_var w a hbw
                  zero_allocs := by simp [stepPromoted, hb, hinv.zero_allocs]
                  zero_rc := by simp [stepPromoted, hb, hinv.zero_rc] }
          | stackSret =>
              refine
                { empty_heap := by simp [stepPromoted, hb]; exact hinv.empty_heap
                  no_heap_var := by
                    intro w a hbw
                    by_cases hw : w = v
                    · subst hw; simp [stepPromoted, hb, storeSet_eq] at hbw
                    · simp [stepPromoted, hb, storeSet_ne _ _ _ _ hw] at hbw
                      exact hinv.no_heap_var w a hbw
                  zero_allocs := by simp [stepPromoted, hb, hinv.zero_allocs]
                  zero_rc := by simp [stepPromoted, hb, hinv.zero_rc] }
  | sretReturn v =>
      cases hb : st.bindings v with
      | none => simp only [stepPromoted, hb]; exact hinv
      | some p =>
          rcases p with ⟨t, addr⟩
          cases t with
          | perceusHeap => exact absurd hb (hinv.no_heap_var v addr)
          | stackLocal =>
              cases hs : st.stack addr with
              | none => simp only [stepPromoted, hb, hs]; exact hinv
              | some ws =>
                  refine
                    { empty_heap := by simp [stepPromoted, hb, hs]; exact hinv.empty_heap
                      no_heap_var := by
                        intro w a hbw
                        by_cases hw : w = v
                        · subst hw; simp [stepPromoted, hb, hs, storeSet_eq] at hbw
                        · simp [stepPromoted, hb, hs, storeSet_ne _ _ _ _ hw] at hbw
                          exact hinv.no_heap_var w a hbw
                      zero_allocs := by simp [stepPromoted, hb, hs, hinv.zero_allocs]
                      zero_rc := by simp [stepPromoted, hb, hs, hinv.zero_rc] }
          | stackSret =>
              cases hs : st.stack addr with
              | none => simp only [stepPromoted, hb, hs]; exact hinv
              | some ws =>
                  refine
                    { empty_heap := by simp [stepPromoted, hb, hs]; exact hinv.empty_heap
                      no_heap_var := by
                        intro w a hbw
                        by_cases hw : w = v
                        · subst hw; simp [stepPromoted, hb, hs, storeSet_eq] at hbw
                        · simp [stepPromoted, hb, hs, storeSet_ne _ _ _ _ hw] at hbw
                          exact hinv.no_heap_var w a hbw
                      zero_allocs := by simp [stepPromoted, hb, hs, hinv.zero_allocs]
                      zero_rc := by simp [stepPromoted, hb, hs, hinv.zero_rc] }

private theorem execPromoted_preserves_zeroHeapInv
    (prog : List Stmt) {st : MachineState}
    (hinv : ZeroHeapInv st) (hall : AllPromoted prog) :
    ZeroHeapInv (execPromoted st prog) := by
  induction prog generalizing st with
  | nil => exact hinv
  | cons s rest ih =>
      cases s with
      | allocAgg v addr spec initFields =>
          rcases hall with ⟨hp, hrest⟩
          exact ih (stepPromoted_preserves_zeroHeapInv hinv (.allocAgg v addr spec initFields) hp) hrest
      | readField dst v idx =>
          exact ih (stepPromoted_preserves_zeroHeapInv hinv (.readField dst v idx) trivial) hall
      | writeField v idx val =>
          exact ih (stepPromoted_preserves_zeroHeapInv hinv (.writeField v idx val) trivial) hall
      | dropAgg v =>
          exact ih (stepPromoted_preserves_zeroHeapInv hinv (.dropAgg v) trivial) hall
      | sretReturn v =>
          exact ih (stepPromoted_preserves_zeroHeapInv hinv (.sretReturn v) trivial) hall

/-- **Theorem 7 (`promoted_zero_live_heap_invariant`)**:
    When all allocations in `prog` are non-escaping and pass the Tier-2 promotion gate,
    executing `prog` from `initState` maintains an empty heap (`EmptyHeap`), zero live
    heap objects (`ZeroLiveHeap`), and `liveHeapCount dom = 0` for every address domain. -/
theorem promoted_zero_live_heap_invariant
    (initRegs : VarId → Word) (prog : List Stmt) (hall : AllPromoted prog)
    (dom : List Addr) :
    EmptyHeap (execPromoted (initState initRegs) prog).heap ∧
    ZeroLiveHeap (execPromoted (initState initRegs) prog).heap ∧
    liveHeapCount dom (execPromoted (initState initRegs) prog).heap = 0 := by
  have hinv := execPromoted_preserves_zeroHeapInv prog (zeroHeapInv_init initRegs) hall
  have hzero := emptyHeap_implies_zeroLive hinv.empty_heap
  exact ⟨hinv.empty_heap, hzero, zeroLiveHeap_implies_count_zero hzero dom⟩

/-- **Theorem 8 (`promoted_zero_rc_ops`)**:
    Under `AllPromoted prog`, the Tier-2 promoted machine performs strictly zero heap
    allocations and strictly zero Perceus RC operations, while preserving full observational
    equivalence with the baseline Perceus heap machine. -/
theorem promoted_zero_rc_ops
    (initRegs : VarId → Word) (prog : List Stmt)
    (hall : AllPromoted prog) (hval : ProgValid (initState initRegs) prog) :
    (execPromoted (initState initRegs) prog).heapAllocs = 0 ∧
    (execPromoted (initState initRegs) prog).rcOps = 0 ∧
    (execBaseline (initState initRegs) prog).regs =
      (execPromoted (initState initRegs) prog).regs ∧
    (execBaseline (initState initRegs) prog).sretOut =
      (execPromoted (initState initRegs) prog).sretOut := by
  have hinv := execPromoted_preserves_zeroHeapInv prog (zeroHeapInv_init initRegs) hall
  have hsim := multi_step_simulation prog (stateSim_init initRegs) hval
  exact ⟨hinv.zero_allocs, hinv.zero_rc, hsim.2.1, hsim.2.2⟩

/-! ## Section 6: End-to-End `sret` Handoff & Local Frame-Exit Soundness -/

/-- Canonical Tier-2 `sretDirect` specification (e.g., 3-word aggregate returned via `sret`). -/
def sretSpec (n : Nat) : AggregateSpec :=
  { arity := n, escape := .sretDirect, isUniqueOwned := true, slotDisjoint := true, frameFits := true }

/-- Canonical Tier-2 `localOnly` specification. -/
def localSpec (n : Nat) : AggregateSpec :=
  { arity := n, escape := .localOnly, isUniqueOwned := true, slotDisjoint := true, frameFits := true }

/-- **Theorem 9 (`sret_direct_handoff_soundness`)**:
    End-to-end `sret` promotion soundness: a callee that constructs a `sretDirect`
    aggregate, updates field `idx` to `newVal`, reads field `readIdx` into `dst`, and
    returns via `sretReturn` delivers the exact same `sretOut` payload and scalar register
    as the baseline Perceus heap machine, with `0` heap allocations, `0` RC ops, and
    `0` live heap objects (whereas baseline performs `1` heap alloc and `2` RC ops). -/
theorem sret_direct_handoff_soundness
    (initRegs : VarId → Word) (v dst : VarId) (slot : Addr)
    (initFields : List Word) (idx readIdx : FieldIdx) (newVal : Word) :
    let prog : List Stmt :=
      [ .allocAgg v slot (sretSpec initFields.length) initFields
      , .writeField v idx newVal
      , .readField dst v readIdx
      , .sretReturn v ]
    let stH := execBaseline (initState initRegs) prog
    let stP := execPromoted (initState initRegs) prog
    stH.sretOut = stP.sretOut ∧
    stP.sretOut = some (writeWord initFields idx newVal) ∧
    stH.regs = stP.regs ∧
    EmptyHeap stP.heap ∧
    stP.heapAllocs = 0 ∧
    stP.rcOps = 0 ∧
    stH.heapAllocs = 1 ∧
    stH.rcOps = 2 := by
  intro prog stH stP
  have hP_sret : stP.sretOut = some (writeWord initFields idx newVal) := by
    simp [stP, prog, execPromoted, stepPromoted, initState, sretSpec, promoteTier, storeSet_eq]
  have hH_sret : stH.sretOut = some (writeWord initFields idx newVal) := by
    simp [stH, prog, execBaseline, stepBaseline, initState, storeSet_eq]
  have hregs : stH.regs = stP.regs := by
    simp [stH, stP, prog, execBaseline, execPromoted, stepBaseline, stepPromoted,
      initState, sretSpec, promoteTier, storeSet_eq]
  have hempty : EmptyHeap stP.heap := by
    intro a
    simp [stP, prog, execPromoted, stepPromoted, initState, sretSpec, promoteTier, storeSet_eq]
  have hP_allocs : stP.heapAllocs = 0 := by
    simp [stP, prog, execPromoted, stepPromoted, initState, sretSpec, promoteTier, storeSet_eq]
  have hP_rc : stP.rcOps = 0 := by
    simp [stP, prog, execPromoted, stepPromoted, initState, sretSpec, promoteTier, storeSet_eq]
  have hH_allocs : stH.heapAllocs = 1 := by
    simp [stH, prog, execBaseline, stepBaseline, initState, storeSet_eq]
  have hH_rc : stH.rcOps = 2 := by
    simp [stH, prog, execBaseline, stepBaseline, initState, storeSet_eq]
  exact ⟨hH_sret.trans hP_sret.symm, hP_sret, hregs, hempty, hP_allocs, hP_rc, hH_allocs, hH_rc⟩

/-- **Theorem 10 (`baseline_balanced_drop_zero_live`)**:
    Frame-exit parity for a `localOnly` aggregate: after allocation, field read, and
    scope-exit `dropAgg`, both machines finish with `EmptyHeap` (hence `ZeroLiveHeap`)
    and identical observable scalar registers, while the promoted machine eliminates all
    intermediate heap allocations and RC traffic. -/
theorem baseline_balanced_drop_zero_live
    (initRegs : VarId → Word) (v dst : VarId) (slot : Addr)
    (initFields : List Word) (idx : FieldIdx) :
    let prog : List Stmt :=
      [ .allocAgg v slot (localSpec initFields.length) initFields
      , .readField dst v idx
      , .dropAgg v ]
    let stH := execBaseline (initState initRegs) prog
    let stP := execPromoted (initState initRegs) prog
    EmptyHeap stH.heap ∧
    EmptyHeap stP.heap ∧
    stH.regs = stP.regs ∧
    stP.heapAllocs = 0 ∧
    stP.rcOps = 0 := by
  intro prog stH stP
  have hH_empty : EmptyHeap stH.heap := by
    intro a
    by_cases ha : a = slot
    · subst ha
      simp [stH, prog, execBaseline, stepBaseline, initState, decHeapAddr, storeSet_eq]
    · simp [stH, prog, execBaseline, stepBaseline, initState, decHeapAddr, storeSet_eq,
        storeSet_ne _ _ _ _ ha]
  have hP_empty : EmptyHeap stP.heap := by
    intro a
    simp [stP, prog, execPromoted, stepPromoted, initState, localSpec, promoteTier, storeSet_eq]
  have hregs : stH.regs = stP.regs := by
    simp [stH, stP, prog, execBaseline, execPromoted, stepBaseline, stepPromoted,
      initState, localSpec, promoteTier, storeSet_eq]
  have hP_allocs : stP.heapAllocs = 0 := by
    simp [stP, prog, execPromoted, stepPromoted, initState, localSpec, promoteTier, storeSet_eq]
  have hP_rc : stP.rcOps = 0 := by
    simp [stP, prog, execPromoted, stepPromoted, initState, localSpec, promoteTier, storeSet_eq]
  exact ⟨hH_empty, hP_empty, hregs, hP_allocs, hP_rc⟩

/-! ## Section 7: Negative-Control Counterexample Theorems -/

/-- **Theorem 11 (`neg_control_escaping_promo_dangling`)**:
    Negative Control 1 (Escape Guard): If an escaping (`heapEscape`) aggregate is
    unsoundly promoted to a stack slot and the defining frame exits (popping the stack
    slot), an external escaping reader sees a dangling `none`, whereas the Perceus heap
    machine still retains the live object (`some { rc := 1, fields := [42, 99] }`). -/
theorem neg_control_escaping_promo_dangling :
    let payload : List Word := [42, 99]
    let slot : Addr := 0
    -- Escaping heap object survives defining-frame exit with rc = 1:
    let heapAfterExit : Addr → Option HeapObj :=
      storeSet (fun _ => none) slot (some { rc := 1, fields := payload })
    -- Unsoundly stack-promoted object is invalidated when frame pops:
    let stackBeforeExit : Addr → Option (List Word) :=
      storeSet (fun _ => none) slot (some payload)
    let stackAfterExit : Addr → Option (List Word) :=
      storeSet stackBeforeExit slot none
    (heapAfterExit slot).map HeapObj.fields ≠ stackAfterExit slot ∧
    promoteTier { arity := 2, escape := .heapEscape, isUniqueOwned := true,
                  slotDisjoint := true, frameFits := true } = .perceusHeap := by
  decide

/-- **Theorem 12 (`neg_control_aliasing_slot_clobber`)**:
    Negative Control 2 (Slot-Disjointness Guard): If two simultaneously live promoted
    aggregates (`v1 = 1`, `v2 = 2`) are unsafely assigned the SAME stack slot `0`,
    allocating `v2` silently clobbers `v1`'s fields `[10, 20]` with `[77, 88]`, producing
    an observable scalar result (`77`) that disagrees with the disjoint baseline (`10`). -/
theorem neg_control_aliasing_slot_clobber :
    let initRegs : VarId → Word := fun _ => 0
    let spec := localSpec 2
    -- Disjoint baseline execution (`v1` at addr 0, `v2` at addr 1):
    let stDisjoint := execBaseline (initState initRegs)
      [ .allocAgg 1 0 spec [10, 20]
      , .allocAgg 2 1 spec [77, 88]
      , .readField 100 1 0 ]
    -- Unsound colliding stack-slot execution (`v1` and `v2` both mapped to slot 0):
    let stColliding := execPromoted (initState initRegs)
      [ .allocAgg 1 0 spec [10, 20]
      , .allocAgg 2 0 spec [77, 88]
      , .readField 100 1 0 ]
    stDisjoint.regs 100 = 10 ∧
    stColliding.regs 100 = 77 ∧
    stDisjoint.regs 100 ≠ stColliding.regs 100 := by
  simp [execBaseline, execPromoted, stepBaseline, stepPromoted, initState,
    localSpec, promoteTier, storeSet, regSet, readWord]

/-- **Theorem 13 (`neg_control_shared_rc_premature_pop`)**:
    Negative Control 3 (Unique-Ownership Guard): When an aggregate is shared by two
    aliases (`rc = 2` in Perceus), dropping one alias leaves `rc = 1` and preserves the
    object on the heap, whereas dropping a stack-promoted slot destroys the storage
    (`none`), breaking observational equivalence for the remaining alias. -/
theorem neg_control_shared_rc_premature_pop :
    let payload : List Word := [5, 15]
    let addr : Addr := 3
    let sharedHeap : Addr → Option HeapObj :=
      storeSet (fun _ => none) addr (some { rc := 2, fields := payload })
    let heapAfterOneDrop := decHeapAddr sharedHeap addr
    let stackBeforeDrop : Addr → Option (List Word) :=
      storeSet (fun _ => none) addr (some payload)
    let stackAfterOneDrop := storeSet stackBeforeDrop addr none
    heapAfterOneDrop addr = some { rc := 1, fields := payload } ∧
    stackAfterOneDrop addr = none ∧
    (heapAfterOneDrop addr).map HeapObj.fields ≠ stackAfterOneDrop addr ∧
    promoteTier { arity := 2, escape := .localOnly, isUniqueOwned := false,
                  slotDisjoint := true, frameFits := true } = .perceusHeap := by
  decide

end ZedVerify.PerceusStackPromoProof
