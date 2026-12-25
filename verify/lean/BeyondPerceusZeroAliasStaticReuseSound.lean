/-
  Beyond-Perceus Zero-Aliasing Static Reuse — Formal Zero-Trust Lean 4.36 Soundness Proofs
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BeyondPerceusZeroAliasStaticReuseSound.lean

  Standalone, zero-external-import formalization of Zed's zero-aliasing Perceus extension:
  when value aliasing is statically impossible, every live heap object has exact compile-time
  reference count `rc = 1`, eliminating dynamic `rc == 1` uniqueness-check branches and
  enabling guaranteed 0-copy in-place mutation (`@inPlace` / FIP `reset`+`reuse`) with
  zero use-after-free, zero double-free, zero copy-on-write fallback, and zero memory leaks.

  Verify standalone with:
    lean --trust=0 -DwarningAsError=true verify/lean/BeyondPerceusZeroAliasStaticReuseSound.lean
-/

namespace ZedVerify.BeyondPerceusZeroAliasStaticReuseSound

/-! ## Section 1: Core Syntax, Heap Model, and Static Contexts -/

abbrev Addr := Nat
abbrev Var := Nat
abbrev Tag := Nat
abbrev Payload := Nat
abbrev SizeClass := Nat

/-- Heap object cell with constructor tag, payload, backing size class, and reference count. -/
structure Cell where
  tag       : Tag
  payload   : Payload
  sizeClass : SizeClass
  rc        : Nat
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

/-- Perceus reuse token extracted by `reset` and consumed by `reuse` for FIP construction. -/
structure ReuseToken where
  addr      : Addr
  sizeClass : SizeClass
  deriving DecidableEq, Repr

/-- Runtime environment mapping live variable identifiers to heap addresses. -/
abbrev Env := List (Var × Addr)

/-- Static zero-aliasing typing context tracking live uniquely-owned variables and token state. -/
structure StaticCtx where
  vars    : List (Var × SizeClass)
  tokSize : Option SizeClass
  deriving DecidableEq, Repr

def emptyCtx : StaticCtx := { vars := [], tokSize := none }

/-- Core Perceus + `@inPlace` / FIP IR instructions. -/
inductive Instr where
  | alloc (dst : Var) (tag : Tag) (payload : Payload) (sizeClass : SizeClass)
  | read (src : Var)
  | inPlaceUpdate (target : Var) (newTag : Tag) (delta : Payload)
  | move (src : Var) (dst : Var)
  | dup (src : Var) (dst : Var)
  | reset (src : Var)
  | reuse (dst : Var) (newTag : Tag) (newPayload : Payload) (reqSize : SizeClass)
  | drop (src : Var)
  | dropToken
  deriving DecidableEq, Repr

/-- Structured statement language supporting sequences, branches, and `@inPlace` loops. -/
inductive Stmt where
  | instr (i : Instr)
  | seq (s1 s2 : Stmt)
  | ite (cond : Bool) (thenBranch elseBranch : Stmt)
  | repeatN (n : Nat) (body : Stmt)
  deriving DecidableEq, Repr

/-- Explicit runtime safety failure modes. -/
inductive RuntimeErr where
  | uaf
  | doubleFree
  | unboundVar
  | missingToken
  | tokenOccupied
  | sizeOverflow
  deriving DecidableEq, Repr

/-- Execution result distinguishing clean state transition from safety faults. -/
inductive ExecResult (σ : Type) where
  | ok (st : σ)
  | err (e : RuntimeErr)
  deriving DecidableEq, Repr

/-- Full machine state tracking heap, environment, reuse token, observable read trace,
    and exact instrumentation counters (RC checks, COW copies, reuse hits, allocs, frees). -/
structure MachineState where
  heap      : Heap
  env       : Env
  tok       : Option ReuseToken
  trace     : List (Tag × Payload)
  rcChecks  : Nat
  cowCopies : Nat
  reuseHits : Nat
  allocs    : Nat
  frees     : Nat

def emptyHeap : Heap :=
  { slots := fun _ => .unalloc, nextAddr := 0, liveCount := 0 }

def initState : MachineState :=
  { heap := emptyHeap
  , env := []
  , tok := none
  , trace := []
  , rcChecks := 0
  , cowCopies := 0
  , reuseHits := 0
  , allocs := 0
  , frees := 0 }

/-! ## Section 2: Association List & Reference-Multiplicity Helpers -/

def alistLookup {α : Type} (l : List (Var × α)) (x : Var) : Option α :=
  match l with
  | [] => none
  | (k, v) :: rest => if k = x then some v else alistLookup rest x

def alistRemove {α : Type} (l : List (Var × α)) (x : Var) : List (Var × α) :=
  match l with
  | [] => []
  | (k, v) :: rest => if k = x then rest else (k, v) :: alistRemove rest x

def alistUpdate {α : Type} (l : List (Var × α)) (x : Var) (v' : α) : List (Var × α) :=
  match l with
  | [] => []
  | (k, v) :: rest => if k = x then (k, v') :: rest else (k, v) :: alistUpdate rest x v'

def envCountAddr (env : Env) (a : Addr) : Nat :=
  match env with
  | [] => 0
  | (_, addr) :: rest => (if addr = a then 1 else 0) + envCountAddr rest a

def tokenCountAddr (tok : Option ReuseToken) (a : Addr) : Nat :=
  match tok with
  | none => 0
  | some t => if t.addr = a then 1 else 0

def totalRefCount (env : Env) (tok : Option ReuseToken) (a : Addr) : Nat :=
  envCountAddr env a + tokenCountAddr tok a

def keysUnique {α : Type} : List (Var × α) → Prop
  | [] => True
  | (k, _) :: rest => alistLookup rest k = none ∧ keysUnique rest

def slotUpdate (slots : Addr → Slot) (a : Addr) (s : Slot) : Addr → Slot :=
  fun k => if k = a then s else slots k

@[simp] theorem slotUpdate_eq (slots : Addr → Slot) (a : Addr) (s : Slot) :
    slotUpdate slots a s a = s := by
  simp [slotUpdate]

@[simp] theorem slotUpdate_ne (slots : Addr → Slot) {a b : Addr} (s : Slot) (h : b ≠ a) :
    slotUpdate slots a s b = slots b := by
  simp [slotUpdate, h]

/-- Theorem 1: A successful environment lookup guarantees positive reference multiplicity. -/
theorem envLookup_some_implies_count_pos (env : Env) (x : Var) (a : Addr)
    (h : alistLookup env x = some a) : envCountAddr env a ≥ 1 := by
  induction env with
  | nil => simp [alistLookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [alistLookup] at h
    by_cases hkx : k = x
    · simp only [hkx, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [envCountAddr]
    · simp only [hkx, ↓reduceIte] at h
      have hpos := ih h
      simp only [envCountAddr]
      omega

/-- Theorem 2: Removing a present binding from a key-unique environment decrements
    the target address's multiplicity by exactly 1. -/
theorem envCountAddr_remove_self (env : Env) (x : Var) (a : Addr)
    (huniq : keysUnique env) (hlook : alistLookup env x = some a) :
    envCountAddr (alistRemove env x) a + 1 = envCountAddr env a := by
  induction env with
  | nil => simp [alistLookup] at hlook
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rcases huniq with ⟨_, htl⟩
    simp only [alistLookup, alistRemove, envCountAddr] at *
    by_cases hkx : k = x
    · simp only [hkx, ↓reduceIte, Option.some.injEq] at hlook ⊢
      subst hlook
      simp only [↓reduceIte]
      omega
    · simp only [hkx, ↓reduceIte] at hlook ⊢
      have hih := ih htl hlook
      simp only [envCountAddr]
      omega

/-- Theorem 3: Removing a binding pointing to `a` leaves the reference multiplicity
    of every other address `b ≠ a` unchanged. -/
theorem envCountAddr_remove_other (env : Env) (x : Var) (a b : Addr)
    (huniq : keysUnique env) (hlook : alistLookup env x = some a) (hne : b ≠ a) :
    envCountAddr (alistRemove env x) b = envCountAddr env b := by
  induction env with
  | nil => simp [alistLookup] at hlook
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rcases huniq with ⟨_, htl⟩
    simp only [alistLookup, alistRemove, envCountAddr] at *
    by_cases hkx : k = x
    · simp only [hkx, ↓reduceIte, Option.some.injEq] at hlook ⊢
      subst hlook
      have hne' : v ≠ b := Ne.symm hne
      simp [hne']
    · simp only [hkx, ↓reduceIte] at hlook ⊢
      have hih := ih htl hlook
      simp only [envCountAddr, hih]

/-- Theorem 4: Removing a key preserves lookups for all distinct keys. -/
theorem alistLookup_remove_ne {α : Type} (l : List (Var × α)) (x y : Var) (hne : y ≠ x) :
    alistLookup (alistRemove l x) y = alistLookup l y := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [alistRemove, alistLookup]
    by_cases hkx : k = x
    · subst hkx
      have hne' : k ≠ y := Ne.symm hne
      simp [hne']
    · simp only [hkx, ↓reduceIte, alistLookup]
      by_cases hky : k = y
      · simp [hky]
      · simp [hky, ih]

/-- Theorem 5: Removing a key from a key-unique association list yields `none` on subsequent lookup. -/
theorem alistLookup_remove_self {α : Type} (l : List (Var × α)) (x : Var)
    (huniq : keysUnique l) : alistLookup (alistRemove l x) x = none := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rcases huniq with ⟨hnone, htl⟩
    simp only [alistRemove]
    by_cases hkx : k = x
    · subst hkx
      simp [hnone]
    · simp [hkx, alistLookup, ih htl]

/-- Theorem 6: `alistRemove` preserves key uniqueness. -/
theorem keysUnique_remove {α : Type} (l : List (Var × α)) (x : Var)
    (huniq : keysUnique l) : keysUnique (alistRemove l x) := by
  induction l with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rcases huniq with ⟨hnone, htl⟩
    simp only [alistRemove]
    by_cases hkx : k = x
    · simp [hkx, htl]
    · simp only [hkx, ↓reduceIte, keysUnique]
      exact ⟨by rw [alistLookup_remove_ne tl x k hkx]; exact hnone, ih htl⟩

theorem alistRemove_length_of_some {α : Type} (l : List (Var × α)) (x : Var) (v : α)
    (h : alistLookup l x = some v) : (alistRemove l x).length + 1 = l.length := by
  induction l with
  | nil => simp [alistLookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, val⟩
    simp only [alistLookup, alistRemove] at *
    by_cases hkx : k = x
    · simp [hkx]
    · simp only [hkx, ↓reduceIte] at h ⊢
      have := ih h
      simp only [List.length_cons]
      omega

/-! ## Section 3: Operational Semantics — Dynamic Perceus vs. Static Zero-Alias Elision -/

/-- Dynamic Perceus single-instruction step with explicit runtime `rc == 1` branches
    and copy-on-write fallback when `rc > 1`. -/
def stepDyn (st : MachineState) (i : Instr) : ExecResult MachineState :=
  match i with
  | .alloc dst tag payload sc =>
    let a := st.heap.nextAddr
    let c : Cell := { tag := tag, payload := payload, sizeClass := sc, rc := 1 }
    let h' : Heap := {
      slots := slotUpdate st.heap.slots a (.alive c)
      nextAddr := a + 1
      liveCount := st.heap.liveCount + 1
    }
    .ok { st with
      heap := h'
      env := (dst, a) :: st.env
      allocs := st.allocs + 1 }
  | .read src =>
    match alistLookup st.env src with
    | none => .err .unboundVar
    | some a =>
      match st.heap.slots a with
      | .alive c => .ok { st with trace := st.trace ++ [(c.tag, c.payload)] }
      | _ => .err .uaf
  | .inPlaceUpdate target newTag delta =>
    match alistLookup st.env target with
    | none => .err .unboundVar
    | some a =>
      match st.heap.slots a with
      | .alive c =>
        if c.rc = 1 then
          let c' := { c with tag := newTag, payload := c.payload + delta }
          let h' := { st.heap with slots := slotUpdate st.heap.slots a (.alive c') }
          .ok { st with
            heap := h'
            rcChecks := st.rcChecks + 1
            reuseHits := st.reuseHits + 1 }
        else
          let cOld := { c with rc := c.rc - 1 }
          let aNew := st.heap.nextAddr
          let cNew : Cell := {
            tag := newTag, payload := c.payload + delta, sizeClass := c.sizeClass, rc := 1
          }
          let slots1 := slotUpdate st.heap.slots a (.alive cOld)
          let slots2 := slotUpdate slots1 aNew (.alive cNew)
          let h' : Heap := {
            slots := slots2
            nextAddr := aNew + 1
            liveCount := st.heap.liveCount + 1
          }
          .ok { st with
            heap := h'
            env := alistUpdate st.env target aNew
            rcChecks := st.rcChecks + 1
            cowCopies := st.cowCopies + 1
            allocs := st.allocs + 1 }
      | _ => .err .uaf
  | .move src dst =>
    match alistLookup st.env src with
    | none => .err .unboundVar
    | some a =>
      .ok { st with env := (dst, a) :: alistRemove st.env src }
  | .dup src dst =>
    match alistLookup st.env src with
    | none => .err .unboundVar
    | some a =>
      match st.heap.slots a with
      | .alive c =>
        let c' := { c with rc := c.rc + 1 }
        let h' := { st.heap with slots := slotUpdate st.heap.slots a (.alive c') }
        .ok { st with heap := h', env := (dst, a) :: st.env }
      | _ => .err .uaf
  | .reset src =>
    if st.tok.isSome then .err .tokenOccupied
    else
      match alistLookup st.env src with
      | none => .err .unboundVar
      | some a =>
        match st.heap.slots a with
        | .alive c =>
          if c.rc = 1 then
            .ok { st with
              env := alistRemove st.env src
              tok := some { addr := a, sizeClass := c.sizeClass }
              rcChecks := st.rcChecks + 1 }
          else
            let c' := { c with rc := c.rc - 1 }
            let h' := { st.heap with slots := slotUpdate st.heap.slots a (.alive c') }
            .ok { st with
              heap := h'
              env := alistRemove st.env src
              tok := none
              rcChecks := st.rcChecks + 1 }
        | _ => .err .uaf
  | .reuse dst newTag newPayload reqSize =>
    match st.tok with
    | some t =>
      if reqSize ≤ t.sizeClass then
        match st.heap.slots t.addr with
        | .alive _ =>
          let c' : Cell := {
            tag := newTag, payload := newPayload, sizeClass := t.sizeClass, rc := 1
          }
          let h' := { st.heap with slots := slotUpdate st.heap.slots t.addr (.alive c') }
          .ok { st with
            heap := h'
            env := (dst, t.addr) :: st.env
            tok := none
            reuseHits := st.reuseHits + 1 }
        | _ => .err .uaf
      else
        .err .sizeOverflow
    | none =>
      let a := st.heap.nextAddr
      let c : Cell := { tag := newTag, payload := newPayload, sizeClass := reqSize, rc := 1 }
      let h' : Heap := {
        slots := slotUpdate st.heap.slots a (.alive c)
        nextAddr := a + 1
        liveCount := st.heap.liveCount + 1
      }
      .ok { st with
        heap := h'
        env := (dst, a) :: st.env
        cowCopies := st.cowCopies + 1
        allocs := st.allocs + 1 }
  | .drop src =>
    match alistLookup st.env src with
    | none => .err .unboundVar
    | some a =>
      match st.heap.slots a with
      | .freed => .err .doubleFree
      | .unalloc => .err .uaf
      | .alive c =>
        if c.rc ≤ 1 then
          let h' : Heap := {
            slots := slotUpdate st.heap.slots a .freed
            nextAddr := st.heap.nextAddr
            liveCount := st.heap.liveCount - 1
          }
          .ok { st with
            heap := h'
            env := alistRemove st.env src
            rcChecks := st.rcChecks + 1
            frees := st.frees + 1 }
        else
          let c' := { c with rc := c.rc - 1 }
          let h' := { st.heap with slots := slotUpdate st.heap.slots a (.alive c') }
          .ok { st with
            heap := h'
            env := alistRemove st.env src
            rcChecks := st.rcChecks + 1 }
  | .dropToken =>
    match st.tok with
    | none => .err .missingToken
    | some t =>
      match st.heap.slots t.addr with
      | .freed => .err .doubleFree
      | .unalloc => .err .uaf
      | .alive _ =>
        let h' : Heap := {
          slots := slotUpdate st.heap.slots t.addr .freed
          nextAddr := st.heap.nextAddr
          liveCount := st.heap.liveCount - 1
        }
        .ok { st with
          heap := h'
          tok := none
          frees := st.frees + 1 }

/-- Static zero-alias elided single-instruction step:
    all dynamic `rc == 1` branches are eliminated; `@inPlace`, `reset`, `reuse`, and `drop`
    execute unconditionally in place / directly with zero RC checks. -/
def stepStatic (st : MachineState) (i : Instr) : ExecResult MachineState :=
  match i with
  | .alloc dst tag payload sc =>
    let a := st.heap.nextAddr
    let c : Cell := { tag := tag, payload := payload, sizeClass := sc, rc := 1 }
    let h' : Heap := {
      slots := slotUpdate st.heap.slots a (.alive c)
      nextAddr := a + 1
      liveCount := st.heap.liveCount + 1
    }
    .ok { st with
      heap := h'
      env := (dst, a) :: st.env
      allocs := st.allocs + 1 }
  | .read src =>
    match alistLookup st.env src with
    | none => .err .unboundVar
    | some a =>
      match st.heap.slots a with
      | .alive c => .ok { st with trace := st.trace ++ [(c.tag, c.payload)] }
      | _ => .err .uaf
  | .inPlaceUpdate target newTag delta =>
    match alistLookup st.env target with
    | none => .err .unboundVar
    | some a =>
      match st.heap.slots a with
      | .alive c =>
        let c' := { c with tag := newTag, payload := c.payload + delta }
        let h' := { st.heap with slots := slotUpdate st.heap.slots a (.alive c') }
        .ok { st with
          heap := h'
          reuseHits := st.reuseHits + 1 }
      | _ => .err .uaf
  | .move src dst =>
    match alistLookup st.env src with
    | none => .err .unboundVar
    | some a =>
      .ok { st with env := (dst, a) :: alistRemove st.env src }
  | .dup src dst =>
    match alistLookup st.env src with
    | none => .err .unboundVar
    | some a =>
      match st.heap.slots a with
      | .alive _ => .ok { st with env := (dst, a) :: st.env }
      | _ => .err .uaf
  | .reset src =>
    if st.tok.isSome then .err .tokenOccupied
    else
      match alistLookup st.env src with
      | none => .err .unboundVar
      | some a =>
        match st.heap.slots a with
        | .alive c =>
          .ok { st with
            env := alistRemove st.env src
            tok := some { addr := a, sizeClass := c.sizeClass } }
        | _ => .err .uaf
  | .reuse dst newTag newPayload reqSize =>
    match st.tok with
    | none => .err .missingToken
    | some t =>
      if reqSize ≤ t.sizeClass then
        match st.heap.slots t.addr with
        | .alive _ =>
          let c' : Cell := {
            tag := newTag, payload := newPayload, sizeClass := t.sizeClass, rc := 1
          }
          let h' := { st.heap with slots := slotUpdate st.heap.slots t.addr (.alive c') }
          .ok { st with
            heap := h'
            env := (dst, t.addr) :: st.env
            tok := none
            reuseHits := st.reuseHits + 1 }
        | _ => .err .uaf
      else
        .err .sizeOverflow
  | .drop src =>
    match alistLookup st.env src with
    | none => .err .unboundVar
    | some a =>
      match st.heap.slots a with
      | .freed => .err .doubleFree
      | .unalloc => .err .uaf
      | .alive _ =>
        let h' : Heap := {
          slots := slotUpdate st.heap.slots a .freed
          nextAddr := st.heap.nextAddr
          liveCount := st.heap.liveCount - 1
        }
        .ok { st with
          heap := h'
          env := alistRemove st.env src
          frees := st.frees + 1 }
  | .dropToken =>
    match st.tok with
    | none => .err .missingToken
    | some t =>
      match st.heap.slots t.addr with
      | .freed => .err .doubleFree
      | .unalloc => .err .uaf
      | .alive _ =>
        let h' : Heap := {
          slots := slotUpdate st.heap.slots t.addr .freed
          nextAddr := st.heap.nextAddr
          liveCount := st.heap.liveCount - 1
        }
        .ok { st with
          heap := h'
          tok := none
          frees := st.frees + 1 }

/-- Generic structured statement evaluator parameterized by single-instruction semantics. -/
def evalStmt (step : MachineState → Instr → ExecResult MachineState)
    (st : MachineState) : Stmt → ExecResult MachineState
  | .instr i => step st i
  | .seq s1 s2 =>
    match evalStmt step st s1 with
    | .err e => .err e
    | .ok st1 => evalStmt step st1 s2
  | .ite cond t e =>
    if cond then evalStmt step st t else evalStmt step st e
  | .repeatN 0 _ => .ok st
  | .repeatN (n + 1) body =>
    match evalStmt step st body with
    | .err e => .err e
    | .ok st1 => evalStmt step st1 (.repeatN n body)

abbrev evalStmtDyn := evalStmt stepDyn
abbrev evalStmtStatic := evalStmt stepStatic

/-! ## Section 4: Static Zero-Aliasing Linear Type System & Decidable Checker -/

/-- Static zero-aliasing typing judgment for a single instruction.
    Note: `Instr.dup` has NO typing rule — aliasing is statically impossible. -/
inductive ZeroAliasInstr : StaticCtx → Instr → StaticCtx → Prop where
  | alloc {Γ : StaticCtx} {dst tag payload sc} :
      alistLookup Γ.vars dst = none →
      ZeroAliasInstr Γ (.alloc dst tag payload sc) { Γ with vars := (dst, sc) :: Γ.vars }
  | read {Γ : StaticCtx} {src sc} :
      alistLookup Γ.vars src = some sc →
      ZeroAliasInstr Γ (.read src) Γ
  | inPlaceUpdate {Γ : StaticCtx} {target newTag delta sc} :
      alistLookup Γ.vars target = some sc →
      ZeroAliasInstr Γ (.inPlaceUpdate target newTag delta) Γ
  | move {Γ : StaticCtx} {src dst sc} :
      alistLookup Γ.vars src = some sc →
      alistLookup (alistRemove Γ.vars src) dst = none →
      ZeroAliasInstr Γ (.move src dst) { Γ with vars := (dst, sc) :: alistRemove Γ.vars src }
  | reset {Γ : StaticCtx} {src sc} :
      Γ.tokSize = none →
      alistLookup Γ.vars src = some sc →
      ZeroAliasInstr Γ (.reset src) { vars := alistRemove Γ.vars src, tokSize := some sc }
  | reuse {Γ : StaticCtx} {dst newTag newPayload reqSize tokSc} :
      Γ.tokSize = some tokSc →
      reqSize ≤ tokSc →
      alistLookup Γ.vars dst = none →
      ZeroAliasInstr Γ (.reuse dst newTag newPayload reqSize)
        { vars := (dst, tokSc) :: Γ.vars, tokSize := none }
  | drop {Γ : StaticCtx} {src sc} :
      alistLookup Γ.vars src = some sc →
      ZeroAliasInstr Γ (.drop src) { Γ with vars := alistRemove Γ.vars src }
  | dropToken {Γ : StaticCtx} {sc} :
      Γ.tokSize = some sc →
      ZeroAliasInstr Γ .dropToken { Γ with tokSize := none }

/-- Static zero-aliasing typing judgment for structured statements. -/
inductive ZeroAliasTyped : StaticCtx → Stmt → StaticCtx → Prop where
  | instr {Γ Γ' i} :
      ZeroAliasInstr Γ i Γ' →
      ZeroAliasTyped Γ (.instr i) Γ'
  | seq {Γ Γ1 Γ2 s1 s2} :
      ZeroAliasTyped Γ s1 Γ1 →
      ZeroAliasTyped Γ1 s2 Γ2 →
      ZeroAliasTyped Γ (.seq s1 s2) Γ2
  | ite {Γ Γ' cond t e} :
      ZeroAliasTyped Γ t Γ' →
      ZeroAliasTyped Γ e Γ' →
      ZeroAliasTyped Γ (.ite cond t e) Γ'
  | repeatN {Γ n body} :
      ZeroAliasTyped Γ body Γ →
      ZeroAliasTyped Γ (.repeatN n body) Γ

/-- Executable static zero-aliasing checker for single instructions. -/
def checkInstr (Γ : StaticCtx) (i : Instr) : Option StaticCtx :=
  match i with
  | .alloc dst _ _ sc =>
    match alistLookup Γ.vars dst with
    | none => some { Γ with vars := (dst, sc) :: Γ.vars }
    | some _ => none
  | .read src =>
    match alistLookup Γ.vars src with
    | some _ => some Γ
    | none => none
  | .inPlaceUpdate target _ _ =>
    match alistLookup Γ.vars target with
    | some _ => some Γ
    | none => none
  | .move src dst =>
    match alistLookup Γ.vars src with
    | none => none
    | some sc =>
      let vars' := alistRemove Γ.vars src
      match alistLookup vars' dst with
      | none => some { Γ with vars := (dst, sc) :: vars' }
      | some _ => none
  | .dup _ _ => none
  | .reset src =>
    match Γ.tokSize with
    | some _ => none
    | none =>
      match alistLookup Γ.vars src with
      | none => none
      | some sc => some { vars := alistRemove Γ.vars src, tokSize := some sc }
  | .reuse dst _ _ reqSize =>
    match Γ.tokSize with
    | none => none
    | some tokSc =>
      if reqSize ≤ tokSc then
        match alistLookup Γ.vars dst with
        | none => some { vars := (dst, tokSc) :: Γ.vars, tokSize := none }
        | some _ => none
      else none
  | .drop src =>
    match alistLookup Γ.vars src with
    | none => none
    | some _ => some { Γ with vars := alistRemove Γ.vars src }
  | .dropToken =>
    match Γ.tokSize with
    | none => none
    | some _ => some { Γ with tokSize := none }

/-- Executable static zero-aliasing checker for structured statements. -/
def checkStmt (Γ : StaticCtx) : Stmt → Option StaticCtx
  | .instr i => checkInstr Γ i
  | .seq s1 s2 =>
    match checkStmt Γ s1 with
    | none => none
    | some Γ1 => checkStmt Γ1 s2
  | .ite _ t e =>
    match checkStmt Γ t, checkStmt Γ e with
    | some Γ1, some Γ2 => if Γ1 == Γ2 then some Γ1 else none
    | _, _ => none
  | .repeatN _ body =>
    match checkStmt Γ body with
    | some Γ1 => if Γ1 == Γ then some Γ else none
    | none => none

/-! ## Section 5: Structural Heap & Uniqueness Invariants -/

/-- Inductive correspondence between static context bindings and live heap cells. -/
inductive EnvMatchesCtx : List (Var × SizeClass) → Env → Heap → Prop where
  | nil {h : Heap} : EnvMatchesCtx [] [] h
  | cons {k : Var} {sc : SizeClass} {a : Addr} {c : Cell}
      {vars : List (Var × SizeClass)} {env : Env} {h : Heap} :
      h.slots a = .alive c →
      c.sizeClass = sc →
      EnvMatchesCtx vars env h →
      EnvMatchesCtx ((k, sc) :: vars) ((k, a) :: env) h

/-- Exact correspondence between static reuse-token state and runtime reuse token. -/
def TokenMatchesCtx (tokSize : Option SizeClass) (tok : Option ReuseToken) (h : Heap) : Prop :=
  match tokSize, tok with
  | none, none => True
  | some sc, some t => t.sizeClass = sc ∧ ∃ c, h.slots t.addr = .alive c ∧ c.sizeClass = sc
  | _, _ => False

/-- Exact Perceus reference-count accounting invariant. -/
def ExactRcInv (env : Env) (tok : Option ReuseToken) (h : Heap) : Prop :=
  (∀ a, a ≥ h.nextAddr → h.slots a = .unalloc ∧ totalRefCount env tok a = 0) ∧
  (∀ a c, h.slots a = .alive c → c.rc = totalRefCount env tok a ∧ c.rc ≥ 1 ∧ a < h.nextAddr) ∧
  (∀ a, h.slots a = .freed → totalRefCount env tok a = 0) ∧
  (∀ a, h.slots a = .unalloc → totalRefCount env tok a = 0)

/-- Zero-aliasing invariant: every heap address has at most 1 live reference across `env` and `tok`. -/
def ZeroAliasInv (env : Env) (tok : Option ReuseToken) : Prop :=
  ∀ a, totalRefCount env tok a ≤ 1

/-- Combined well-formedness invariant for a zero-alias runtime state. -/
structure WellFormedState (Γ : StaticCtx) (st : MachineState) : Prop where
  envMatch    : EnvMatchesCtx Γ.vars st.env st.heap
  tokMatch    : TokenMatchesCtx Γ.tokSize st.tok st.heap
  ctxUnique   : keysUnique Γ.vars
  envUnique   : keysUnique st.env
  exactRc     : ExactRcInv st.env st.tok st.heap
  zeroAlias   : ZeroAliasInv st.env st.tok
  liveEq      : st.heap.liveCount = st.env.length + (if st.tok.isSome then 1 else 0)
  allocFreeEq : st.allocs = st.frees + st.heap.liveCount

/-- Lockstep bisimulation relation between dynamic Perceus (`d`) and static zero-alias elided (`s`).
    Every observable and memory-layout field is identical; only `d.rcChecks` advances while
    `s.rcChecks = 0` and `cowCopies = 0` on both sides. -/
structure SimRel (d s : MachineState) : Prop where
  slotsEq     : d.heap.slots = s.heap.slots
  nextAddrEq  : d.heap.nextAddr = s.heap.nextAddr
  liveCountEq : d.heap.liveCount = s.heap.liveCount
  envEq       : d.env = s.env
  tokEq       : d.tok = s.tok
  traceEq     : d.trace = s.trace
  dynNoCow    : d.cowCopies = 0
  statNoCow   : s.cowCopies = 0
  statNoRc    : s.rcChecks = 0
  reuseHitsEq : d.reuseHits = s.reuseHits
  allocsEq    : d.allocs = s.allocs
  freesEq     : d.frees = s.frees

/-! ## Section 6: Environment-Context Correspondence Lemmas -/

/-- Theorem 7: Context-matched environment has the exact same length as static context. -/
theorem envMatchesCtx_length {vars : List (Var × SizeClass)} {env : Env} {h : Heap}
    (hm : EnvMatchesCtx vars env h) : vars.length = env.length := by
  induction hm with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

/-- Theorem 8: Static lookup in a context-matched environment guarantees a live heap cell
    with the exact static size class. -/
theorem envMatchesCtx_lookup_some {vars : List (Var × SizeClass)} {env : Env} {h : Heap}
    (hm : EnvMatchesCtx vars env h) {x : Var} {sc : SizeClass}
    (hlook : alistLookup vars x = some sc) :
    ∃ a c, alistLookup env x = some a ∧ h.slots a = .alive c ∧ c.sizeClass = sc := by
  induction hm with
  | nil => simp [alistLookup] at hlook
  | @cons k sc1 a2 c2 vars' env' _ hslot hsc _ ih =>
    simp only [alistLookup] at hlook ⊢
    by_cases hkx : k = x
    · simp only [hkx, ↓reduceIte, Option.some.injEq] at hlook ⊢
      subst hlook
      exact ⟨a2, c2, rfl, hslot, hsc⟩
    · simp only [hkx, ↓reduceIte] at hlook ⊢
      exact ih hlook

/-- Theorem 9: Absence in the static context guarantees absence in the runtime environment. -/
theorem envMatchesCtx_lookup_none {vars : List (Var × SizeClass)} {env : Env} {h : Heap}
    (hm : EnvMatchesCtx vars env h) {x : Var}
    (hlook : alistLookup vars x = none) : alistLookup env x = none := by
  induction hm with
  | nil => rfl
  | @cons k _ _ _ _ _ _ _ _ _ ih =>
    simp only [alistLookup] at hlook ⊢
    by_cases hkx : k = x
    · simp [hkx] at hlook
    · simp only [hkx, ↓reduceIte] at hlook ⊢
      exact ih hlook

/-- Theorem 10: Removing a key from both static context and runtime environment preserves matching. -/
theorem envMatchesCtx_remove {vars : List (Var × SizeClass)} {env : Env} {h : Heap}
    (hm : EnvMatchesCtx vars env h) (x : Var) :
    EnvMatchesCtx (alistRemove vars x) (alistRemove env x) h := by
  induction hm with
  | nil => exact EnvMatchesCtx.nil
  | @cons k _ _ _ _ _ _ hslot hsc htl ih =>
    simp only [alistRemove]
    by_cases hkx : k = x
    · simp [hkx, htl]
    · simp only [hkx, ↓reduceIte]
      exact EnvMatchesCtx.cons hslot hsc ih

theorem envMatchesCtx_update_slot_preserved {vars : List (Var × SizeClass)} {env : Env}
    {h h' : Heap} (hm : EnvMatchesCtx vars env h)
    (hpres : ∀ a c, envCountAddr env a ≥ 1 → h.slots a = .alive c →
      ∃ c', h'.slots a = .alive c' ∧ c'.sizeClass = c.sizeClass) :
    EnvMatchesCtx vars env h' := by
  induction hm with
  | nil => exact EnvMatchesCtx.nil
  | @cons k sc a2 c2 vars' env' _ hslot hsc _ ih =>
    have hcnt : envCountAddr ((k, a2) :: env') a2 ≥ 1 := by simp [envCountAddr]
    rcases hpres a2 c2 hcnt hslot with ⟨c', hslot', hsc'⟩
    refine EnvMatchesCtx.cons hslot' (hsc'.trans hsc) ?_
    apply ih
    intro a c0 hcnt0 hslot0
    apply hpres a c0 _ hslot0
    simp only [envCountAddr]
    omega

theorem tokenMatchesCtx_update_slot_preserved {tokSize : Option SizeClass}
    {tok : Option ReuseToken} {h h' : Heap}
    (hm : TokenMatchesCtx tokSize tok h)
    (hpres : ∀ t c, tok = some t → h.slots t.addr = .alive c →
      ∃ c', h'.slots t.addr = .alive c' ∧ c'.sizeClass = c.sizeClass) :
    TokenMatchesCtx tokSize tok h' := by
  cases tokSize with
  | none =>
    cases tok with
    | none => trivial
    | some _ => exact hm
  | some sc =>
    cases tok with
    | none => exact hm
    | some t =>
      rcases hm with ⟨htsc, c, hslot, hcs⟩
      rcases hpres t c rfl hslot with ⟨c', hslot', hcs'⟩
      exact ⟨htsc, c', hslot', hcs'.trans hcs⟩

/-! ## Section 7: Core Compile-Time Uniqueness & Memory-Safety Invariants -/

/-- Theorem 11 (Exact Compile-Time Uniqueness):
    Under `WellFormedState`, EVERY live heap cell has exact reference count `c.rc = 1`.
    This mathematically justifies erasing all dynamic `rc == 1` uniqueness checks. -/
theorem exact_compile_time_uniqueness {Γ : StaticCtx} {st : MachineState}
    (hwf : WellFormedState Γ st) {a : Addr} {c : Cell}
    (halive : st.heap.slots a = .alive c) : c.rc = 1 := by
  have hrc := hwf.exactRc.2.1 a c halive
  have hza := hwf.zeroAlias a
  omega

/-- Theorem 12 (No Dangling Environment Pointers — Zero UAF Precondition):
    Every variable binding in `st.env` points to a currently `.alive` heap cell with `rc = 1`. -/
theorem no_dangling_env_pointers {Γ : StaticCtx} {st : MachineState}
    (hwf : WellFormedState Γ st) {x : Var} {a : Addr}
    (hlook : alistLookup st.env x = some a) :
    ∃ c, st.heap.slots a = .alive c ∧ c.rc = 1 := by
  have hpos : envCountAddr st.env a ≥ 1 := envLookup_some_implies_count_pos st.env x a hlook
  have htot : totalRefCount st.env st.tok a ≥ 1 := by simp only [totalRefCount]; omega
  cases hslot : st.heap.slots a with
  | unalloc =>
    have h0 := hwf.exactRc.2.2.2 a hslot
    omega
  | freed =>
    have h0 := hwf.exactRc.2.2.1 a hslot
    omega
  | alive c =>
    exact ⟨c, rfl, exact_compile_time_uniqueness hwf hslot⟩

/-- Theorem 13 (No Dangling Reuse-Token Pointer):
    Any active `ReuseToken` points to a live heap cell with `rc = 1` and matching `sizeClass`. -/
theorem no_dangling_token_pointer {Γ : StaticCtx} {st : MachineState}
    (hwf : WellFormedState Γ st) {t : ReuseToken} (htok : st.tok = some t) :
    ∃ c, st.heap.slots t.addr = .alive c ∧ c.rc = 1 ∧ c.sizeClass = t.sizeClass := by
  cases hts : Γ.tokSize with
  | none =>
    have hm := hwf.tokMatch
    simp [TokenMatchesCtx, hts, htok] at hm
  | some sc =>
    have hm := hwf.tokMatch
    simp [TokenMatchesCtx, hts, htok] at hm
    rcases hm with ⟨htsc, c, hslot, hcs⟩
    exact ⟨c, hslot, exact_compile_time_uniqueness hwf hslot, hcs.trans htsc.symm⟩

/-- Theorem 14 (Exact Live-Object Accounting):
    Live heap object count equals the exact number of owned handles (`env` + `tok`). -/
theorem live_count_equals_owned_handles {Γ : StaticCtx} {st : MachineState}
    (hwf : WellFormedState Γ st) :
    st.heap.liveCount = st.env.length + (if st.tok.isSome then 1 else 0) :=
  hwf.liveEq

/-- Theorem 15 (Zero Memory Leak at Empty Context):
    When all owned bindings and tokens have been consumed (`emptyCtx`), `liveCount = 0`,
    `allocs = frees`, and NO address in the entire heap is `.alive`. -/
theorem zero_leak_at_empty_ctx {st : MachineState}
    (hwf : WellFormedState emptyCtx st) :
    st.heap.liveCount = 0 ∧ st.allocs = st.frees ∧ ∀ a c, st.heap.slots a ≠ .alive c := by
  have henv : st.env = [] := by
    cases h : st.env with
    | nil => rfl
    | cons _ _ =>
      have hlen := envMatchesCtx_length hwf.envMatch
      simp [emptyCtx, h] at hlen
  have htok : st.tok = none := by
    cases h : st.tok with
    | none => rfl
    | some _ =>
      have hm := hwf.tokMatch
      simp [TokenMatchesCtx, emptyCtx, h] at hm
  have hlive : st.heap.liveCount = 0 := by
    rw [hwf.liveEq, henv, htok]
    rfl
  have haf : st.allocs = st.frees := by
    have := hwf.allocFreeEq
    omega
  refine ⟨hlive, haf, ?_⟩
  intro a c halive
  have hrc := hwf.exactRc.2.1 a c halive
  have hzero : totalRefCount st.env st.tok a = 0 := by
    simp [totalRefCount, henv, htok, envCountAddr, tokenCountAddr]
  omega

/-- Theorem 16: The initial empty machine state is well-formed and self-similar. -/
theorem initState_well_formed :
    WellFormedState emptyCtx initState ∧ SimRel initState initState := by
  constructor
  · refine {
      envMatch := EnvMatchesCtx.nil
      tokMatch := trivial
      ctxUnique := trivial
      envUnique := trivial
      exactRc := ?_
      zeroAlias := ?_
      liveEq := rfl
      allocFreeEq := rfl
    }
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro a _; exact ⟨rfl, rfl⟩
      · intro a c h; simp [initState, emptyHeap] at h
      · intro a h; simp [initState, emptyHeap] at h
      · intro a _; rfl
    · intro a; simp [initState, totalRefCount, envCountAddr, tokenCountAddr]
  · exact {
      slotsEq := rfl, nextAddrEq := rfl, liveCountEq := rfl,
      envEq := rfl, tokEq := rfl, traceEq := rfl,
      dynNoCow := rfl, statNoCow := rfl, statNoRc := rfl,
      reuseHitsEq := rfl, allocsEq := rfl, freesEq := rfl
    }

/-! ## Section 8: Single-Instruction Preservation & Lockstep Bisimulation -/

/-- Auxiliary lemma: `SimRel` transfers `WellFormedState` from `d` to `s`. -/
theorem wellFormed_of_simRel {Γ : StaticCtx} {d s : MachineState}
    (hwf : WellFormedState Γ d) (hsim : SimRel d s) : WellFormedState Γ s := by
  have hheap : ∀ a, s.heap.slots a = d.heap.slots a := fun a => (congrFun hsim.slotsEq a).symm
  refine {
    envMatch := ?_
    tokMatch := ?_
    ctxUnique := hwf.ctxUnique
    envUnique := hsim.envEq ▸ hwf.envUnique
    exactRc := ?_
    zeroAlias := ?_
    liveEq := by rw [← hsim.liveCountEq, ← hsim.envEq, ← hsim.tokEq]; exact hwf.liveEq
    allocFreeEq := by rw [← hsim.allocsEq, ← hsim.freesEq, ← hsim.liveCountEq]; exact hwf.allocFreeEq
  }
  · rw [← hsim.envEq]
    apply envMatchesCtx_update_slot_preserved hwf.envMatch
    intro a c _ hslot
    exact ⟨c, by rw [hheap a, hslot], rfl⟩
  · rw [← hsim.tokEq]
    apply tokenMatchesCtx_update_slot_preserved hwf.tokMatch
    intro t c _ hslot
    exact ⟨c, by rw [hheap t.addr, hslot], rfl⟩
  · rcases hwf.exactRc with ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha
      rw [← hsim.nextAddrEq] at ha
      rw [hheap a, ← hsim.envEq, ← hsim.tokEq]
      exact h1 a ha
    · intro a c ha
      rw [hheap a] at ha
      rw [← hsim.envEq, ← hsim.tokEq, ← hsim.nextAddrEq]
      exact h2 a c ha
    · intro a ha
      rw [hheap a] at ha
      rw [← hsim.envEq, ← hsim.tokEq]
      exact h3 a ha
    · intro a ha
      rw [hheap a] at ha
      rw [← hsim.envEq, ← hsim.tokEq]
      exact h4 a ha
  · intro a
    rw [← hsim.envEq, ← hsim.tokEq]
    exact hwf.zeroAlias a

/-- Theorem 17 (Single-Instruction Preservation & Static Elision Bisimulation):
    Every statically zero-alias typed instruction succeeds without error under BOTH
    dynamic Perceus (`stepDyn`) and static zero-alias elided semantics (`stepStatic`),
    preserves `WellFormedState`, and preserves `SimRel` (eliminating dynamic RC checks
    and COW copies while keeping observable trace and heap layout identical). -/
theorem step_preservation_and_sim {Γ Γ' : StaticCtx} {i : Instr}
    (htyp : ZeroAliasInstr Γ i Γ') {d s : MachineState}
    (hwf : WellFormedState Γ d) (hsim : SimRel d s) :
    ∃ d' s', stepDyn d i = .ok d' ∧ stepStatic s i = .ok s' ∧
      WellFormedState Γ' d' ∧ SimRel d' s' := by
  cases htyp with
  | alloc hnone =>
    rename_i dst tag payload sc
    have hnoneEnv : alistLookup d.env dst = none := envMatchesCtx_lookup_none hwf.envMatch hnone
    have haUnalloc : d.heap.slots d.heap.nextAddr = .unalloc ∧
        totalRefCount d.env d.tok d.heap.nextAddr = 0 :=
      hwf.exactRc.1 d.heap.nextAddr (Nat.le_refl _)
    have haEnvZero : envCountAddr d.env d.heap.nextAddr = 0 := by
      have := haUnalloc.2; simp only [totalRefCount] at this; omega
    have haTokZero : tokenCountAddr d.tok d.heap.nextAddr = 0 := by
      have := haUnalloc.2; simp only [totalRefCount] at this; omega
    let cNew : Cell := { tag := tag, payload := payload, sizeClass := sc, rc := 1 }
    let d' : MachineState := { d with
      heap := { slots := slotUpdate d.heap.slots d.heap.nextAddr (.alive cNew)
              , nextAddr := d.heap.nextAddr + 1
              , liveCount := d.heap.liveCount + 1 }
      env := (dst, d.heap.nextAddr) :: d.env
      allocs := d.allocs + 1 }
    let s' : MachineState := { s with
      heap := { slots := slotUpdate s.heap.slots s.heap.nextAddr (.alive cNew)
              , nextAddr := s.heap.nextAddr + 1
              , liveCount := s.heap.liveCount + 1 }
      env := (dst, s.heap.nextAddr) :: s.env
      allocs := s.allocs + 1 }
    refine ⟨d', s', rfl, rfl, ?_, ?_⟩
    · refine {
        envMatch := ?_
        tokMatch := ?_
        ctxUnique := ⟨hnone, hwf.ctxUnique⟩
        envUnique := ⟨hnoneEnv, hwf.envUnique⟩
        exactRc := ?_
        zeroAlias := ?_
        liveEq := by
          have hl := hwf.liveEq
          simp only [d', List.length_cons]
          omega
        allocFreeEq := by
          have haf := hwf.allocFreeEq
          simp only [d']
          omega
      }
      · refine EnvMatchesCtx.cons (c := cNew) (by simp [d']) rfl ?_
        apply envMatchesCtx_update_slot_preserved hwf.envMatch
        intro b c hcnt hslot
        have hne : b ≠ d.heap.nextAddr := by intro heq; subst heq; omega
        exact ⟨c, by simp [d', slotUpdate_ne _ _ hne, hslot], rfl⟩
      · apply tokenMatchesCtx_update_slot_preserved hwf.tokMatch
        intro t c hdt hslot
        have hne : t.addr ≠ d.heap.nextAddr := by
          intro heq; simp [tokenCountAddr, hdt, heq] at haTokZero
        exact ⟨c, by simp [d', slotUpdate_ne _ _ hne, hslot], rfl⟩
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro b hb
          dsimp only [d'] at hb ⊢
          have hne : b ≠ d.heap.nextAddr := Nat.ne_of_gt hb
          have hne' : d.heap.nextAddr ≠ b := Ne.symm hne
          have h0 := hwf.exactRc.1 b (Nat.le_of_succ_le hb)
          exact ⟨by rw [slotUpdate_ne _ _ hne]; exact h0.1,
            by simp only [totalRefCount, envCountAddr, hne', ↓reduceIte, Nat.zero_add]; exact h0.2⟩
        · intro b c hb
          dsimp only [d'] at hb ⊢
          by_cases hba : b = d.heap.nextAddr
          · subst hba
            rw [slotUpdate_eq] at hb
            cases hb
            refine ⟨?_, Nat.le_refl 1, Nat.lt_succ_self _⟩
            simp [cNew, totalRefCount, envCountAddr, haEnvZero, haTokZero]
          · rw [slotUpdate_ne _ _ hba] at hb
            have h0 := hwf.exactRc.2.1 b c hb
            have hne' : d.heap.nextAddr ≠ b := Ne.symm hba
            exact ⟨by simp only [totalRefCount, envCountAddr, hne', ↓reduceIte, Nat.zero_add]; exact h0.1,
              h0.2.1, Nat.lt_succ_of_lt h0.2.2⟩
        · intro b hb
          dsimp only [d'] at hb ⊢
          by_cases hba : b = d.heap.nextAddr
          · subst hba; rw [slotUpdate_eq] at hb; cases hb
          · rw [slotUpdate_ne _ _ hba] at hb
            have hne' : d.heap.nextAddr ≠ b := Ne.symm hba
            simp only [totalRefCount, envCountAddr, hne', ↓reduceIte, Nat.zero_add]
            exact hwf.exactRc.2.2.1 b hb
        · intro b hb
          dsimp only [d'] at hb ⊢
          by_cases hba : b = d.heap.nextAddr
          · subst hba; rw [slotUpdate_eq] at hb; cases hb
          · rw [slotUpdate_ne _ _ hba] at hb
            have hne' : d.heap.nextAddr ≠ b := Ne.symm hba
            simp only [totalRefCount, envCountAddr, hne', ↓reduceIte, Nat.zero_add]
            exact hwf.exactRc.2.2.2 b hb
      · intro b
        simp only [d']
        by_cases hba : b = d.heap.nextAddr
        · subst hba
          simp [totalRefCount, envCountAddr, haEnvZero, haTokZero]
        · have hne' : d.heap.nextAddr ≠ b := Ne.symm hba
          simp only [totalRefCount, envCountAddr, hne', ↓reduceIte, Nat.zero_add]
          exact hwf.zeroAlias b
    · exact {
        slotsEq := by simp only [d', s']; rw [hsim.slotsEq, hsim.nextAddrEq]
        nextAddrEq := by simp only [d', s']; rw [hsim.nextAddrEq]
        liveCountEq := by simp only [d', s']; rw [hsim.liveCountEq]
        envEq := by simp only [d', s']; rw [hsim.envEq, hsim.nextAddrEq]
        tokEq := hsim.tokEq
        traceEq := hsim.traceEq
        dynNoCow := hsim.dynNoCow
        statNoCow := hsim.statNoCow
        statNoRc := hsim.statNoRc
        reuseHitsEq := hsim.reuseHitsEq
        allocsEq := by simp only [d', s']; rw [hsim.allocsEq]
        freesEq := hsim.freesEq
      }
  | read hlook =>
    rename_i src sc
    rcases envMatchesCtx_lookup_some hwf.envMatch hlook with ⟨a, c, hlookEnv, hslot, _⟩
    have hlookEnvS : alistLookup s.env src = some a := by rw [← hsim.envEq]; exact hlookEnv
    have hslotS : s.heap.slots a = .alive c := by rw [← hsim.slotsEq]; exact hslot
    let d' := { d with trace := d.trace ++ [(c.tag, c.payload)] }
    let s' := { s with trace := s.trace ++ [(c.tag, c.payload)] }
    refine ⟨d', s', by simp [d', stepDyn, hlookEnv, hslot],
      by simp [s', stepStatic, hlookEnvS, hslotS], ?_, ?_⟩
    · exact { hwf with }
    · exact { hsim with traceEq := by simp only [d', s']; rw [hsim.traceEq] }
  | inPlaceUpdate hlook =>
    rename_i target newTag delta sc
    rcases envMatchesCtx_lookup_some hwf.envMatch hlook with ⟨a, c, hlookEnv, hslot, _⟩
    have hrc1 : c.rc = 1 := exact_compile_time_uniqueness hwf hslot
    have hlookEnvS : alistLookup s.env target = some a := by rw [← hsim.envEq]; exact hlookEnv
    have hslotS : s.heap.slots a = .alive c := by rw [← hsim.slotsEq]; exact hslot
    let c' : Cell := { c with tag := newTag, payload := c.payload + delta }
    let d' : MachineState := { d with
      heap := { d.heap with slots := slotUpdate d.heap.slots a (.alive c') }
      rcChecks := d.rcChecks + 1
      reuseHits := d.reuseHits + 1 }
    let s' : MachineState := { s with
      heap := { s.heap with slots := slotUpdate s.heap.slots a (.alive c') }
      reuseHits := s.reuseHits + 1 }
    refine ⟨d', s', by simp [d', c', stepDyn, hlookEnv, hslot, hrc1],
      by simp [s', c', stepStatic, hlookEnvS, hslotS], ?_, ?_⟩
    · refine {
        envMatch := ?_
        tokMatch := ?_
        ctxUnique := hwf.ctxUnique
        envUnique := hwf.envUnique
        exactRc := ?_
        zeroAlias := hwf.zeroAlias
        liveEq := hwf.liveEq
        allocFreeEq := hwf.allocFreeEq
      }
      · apply envMatchesCtx_update_slot_preserved hwf.envMatch
        intro b c0 _ hslot0
        by_cases hba : b = a
        · subst hba
          rw [hslot] at hslot0; cases hslot0
          exact ⟨c', by simp [d'], rfl⟩
        · exact ⟨c0, by simp [d', slotUpdate_ne _ _ hba, hslot0], rfl⟩
      · apply tokenMatchesCtx_update_slot_preserved hwf.tokMatch
        intro t c0 _ hslot0
        by_cases hba : t.addr = a
        · subst hba
          rw [hslot] at hslot0; cases hslot0
          exact ⟨c', by simp [d'], rfl⟩
        · exact ⟨c0, by simp [d', slotUpdate_ne _ _ hba, hslot0], rfl⟩
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro b hb
          dsimp only [d'] at hb ⊢
          have hne : b ≠ a :=
            Nat.ne_of_gt (Nat.lt_of_lt_of_le (hwf.exactRc.2.1 a c hslot).2.2 hb)
          rw [slotUpdate_ne _ _ hne]
          exact hwf.exactRc.1 b hb
        · intro b c0 hb
          dsimp only [d'] at hb ⊢
          by_cases hba : b = a
          · subst hba
            rw [slotUpdate_eq] at hb
            cases hb
            exact hwf.exactRc.2.1 b c hslot
          · rw [slotUpdate_ne _ _ hba] at hb
            exact hwf.exactRc.2.1 b c0 hb
        · intro b hb
          dsimp only [d'] at hb ⊢
          by_cases hba : b = a
          · subst hba; rw [slotUpdate_eq] at hb; cases hb
          · rw [slotUpdate_ne _ _ hba] at hb
            exact hwf.exactRc.2.2.1 b hb
        · intro b hb
          dsimp only [d'] at hb ⊢
          by_cases hba : b = a
          · subst hba; rw [slotUpdate_eq] at hb; cases hb
          · rw [slotUpdate_ne _ _ hba] at hb
            exact hwf.exactRc.2.2.2 b hb
    · exact {
        slotsEq := by simp only [d', s']; rw [hsim.slotsEq]
        nextAddrEq := hsim.nextAddrEq
        liveCountEq := hsim.liveCountEq
        envEq := hsim.envEq
        tokEq := hsim.tokEq
        traceEq := hsim.traceEq
        dynNoCow := hsim.dynNoCow
        statNoCow := hsim.statNoCow
        statNoRc := hsim.statNoRc
        reuseHitsEq := by simp only [d', s']; rw [hsim.reuseHitsEq]
        allocsEq := hsim.allocsEq
        freesEq := hsim.freesEq
      }
  | move hlook hnone =>
    rename_i src dst sc
    rcases envMatchesCtx_lookup_some hwf.envMatch hlook with ⟨a, c, hlookEnv, hslot, hsc⟩
    have hlookEnvS : alistLookup s.env src = some a := by rw [← hsim.envEq]; exact hlookEnv
    have hmRem : EnvMatchesCtx (alistRemove Γ.vars src) (alistRemove d.env src) d.heap :=
      envMatchesCtx_remove hwf.envMatch src
    have hnoneEnvRem : alistLookup (alistRemove d.env src) dst = none :=
      envMatchesCtx_lookup_none hmRem hnone
    have hcntEq : ∀ b, envCountAddr ((dst, a) :: alistRemove d.env src) b = envCountAddr d.env b := by
      intro b
      simp only [envCountAddr]
      by_cases hba : a = b
      · subst hba
        simp only [↓reduceIte]
        have hrem := envCountAddr_remove_self d.env src a hwf.envUnique hlookEnv
        omega
      · simp only [hba, ↓reduceIte, Nat.zero_add]
        exact envCountAddr_remove_other d.env src a b hwf.envUnique hlookEnv (Ne.symm hba)
    have htotEq : ∀ b, totalRefCount ((dst, a) :: alistRemove d.env src) d.tok b =
        totalRefCount d.env d.tok b := by
      intro b; simp only [totalRefCount, hcntEq b]
    have hlen : ((dst, a) :: alistRemove d.env src).length = d.env.length := by
      simp only [List.length_cons]
      exact alistRemove_length_of_some d.env src a hlookEnv
    let d' := { d with env := (dst, a) :: alistRemove d.env src }
    let s' := { s with env := (dst, a) :: alistRemove s.env src }
    refine ⟨d', s', by simp [d', stepDyn, hlookEnv], by simp [s', stepStatic, hlookEnvS], ?_, ?_⟩
    · refine {
        envMatch := EnvMatchesCtx.cons hslot hsc hmRem
        tokMatch := hwf.tokMatch
        ctxUnique := ⟨hnone, keysUnique_remove Γ.vars src hwf.ctxUnique⟩
        envUnique := ⟨hnoneEnvRem, keysUnique_remove d.env src hwf.envUnique⟩
        exactRc := ?_
        zeroAlias := fun b => by simp only [d']; rw [htotEq b]; exact hwf.zeroAlias b
        liveEq := by simp only [d', hlen]; exact hwf.liveEq
        allocFreeEq := hwf.allocFreeEq
      }
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro b hb; dsimp only [d'] at hb ⊢; rw [htotEq b]; exact hwf.exactRc.1 b hb
      · intro b c0 hb; dsimp only [d'] at hb ⊢; rw [htotEq b]; exact hwf.exactRc.2.1 b c0 hb
      · intro b hb; dsimp only [d'] at hb ⊢; rw [htotEq b]; exact hwf.exactRc.2.2.1 b hb
      · intro b hb; dsimp only [d'] at hb ⊢; rw [htotEq b]; exact hwf.exactRc.2.2.2 b hb
    · exact { hsim with envEq := by simp only [d', s']; rw [hsim.envEq] }
  | reset htokNone hlook =>
    rename_i src sc
    have hdtokNone : d.tok = none := by
      cases hdt : d.tok with
      | none => rfl
      | some _ => have hm := hwf.tokMatch; simp [TokenMatchesCtx, htokNone, hdt] at hm
    have hstokNone : s.tok = none := by rw [← hsim.tokEq]; exact hdtokNone
    rcases envMatchesCtx_lookup_some hwf.envMatch hlook with ⟨a, c, hlookEnv, hslot, hsc⟩
    have hrc1 : c.rc = 1 := exact_compile_time_uniqueness hwf hslot
    have hlookEnvS : alistLookup s.env src = some a := by rw [← hsim.envEq]; exact hlookEnv
    have hslotS : s.heap.slots a = .alive c := by rw [← hsim.slotsEq]; exact hslot
    have htotEq : ∀ b, totalRefCount (alistRemove d.env src)
        (some { addr := a, sizeClass := c.sizeClass }) b = totalRefCount d.env d.tok b := by
      intro b
      simp only [totalRefCount, tokenCountAddr, hdtokNone, Nat.add_zero]
      by_cases hba : a = b
      · subst hba
        simp only [↓reduceIte]
        exact envCountAddr_remove_self d.env src a hwf.envUnique hlookEnv
      · simp only [hba, ↓reduceIte, Nat.add_zero]
        exact envCountAddr_remove_other d.env src a b hwf.envUnique hlookEnv (Ne.symm hba)
    have hlen := alistRemove_length_of_some d.env src a hlookEnv
    let d' := { d with
      env := alistRemove d.env src
      tok := some { addr := a, sizeClass := c.sizeClass }
      rcChecks := d.rcChecks + 1 }
    let s' := { s with
      env := alistRemove s.env src
      tok := some { addr := a, sizeClass := c.sizeClass } }
    refine ⟨d', s',
      by simp [d', stepDyn, hdtokNone, hlookEnv, hslot, hrc1],
      by simp [s', stepStatic, hstokNone, hlookEnvS, hslotS], ?_, ?_⟩
    · refine {
        envMatch := envMatchesCtx_remove hwf.envMatch src
        tokMatch := by simp [d', TokenMatchesCtx]; exact ⟨hsc, c, hslot, hsc⟩
        ctxUnique := keysUnique_remove Γ.vars src hwf.ctxUnique
        envUnique := keysUnique_remove d.env src hwf.envUnique
        exactRc := ?_
        zeroAlias := fun b => by simp only [d']; rw [htotEq b]; exact hwf.zeroAlias b
        liveEq := by
          have hl := hwf.liveEq
          simp only [hdtokNone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hl
          simp only [d', Option.isSome_some, ↓reduceIte]
          omega
        allocFreeEq := hwf.allocFreeEq
      }
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro b hb; dsimp only [d'] at hb ⊢; rw [htotEq b]; exact hwf.exactRc.1 b hb
      · intro b c0 hb; dsimp only [d'] at hb ⊢; rw [htotEq b]; exact hwf.exactRc.2.1 b c0 hb
      · intro b hb; dsimp only [d'] at hb ⊢; rw [htotEq b]; exact hwf.exactRc.2.2.1 b hb
      · intro b hb; dsimp only [d'] at hb ⊢; rw [htotEq b]; exact hwf.exactRc.2.2.2 b hb
    · exact {
        slotsEq := hsim.slotsEq
        nextAddrEq := hsim.nextAddrEq
        liveCountEq := hsim.liveCountEq
        envEq := by simp only [d', s']; rw [hsim.envEq]
        tokEq := rfl
        traceEq := hsim.traceEq
        dynNoCow := hsim.dynNoCow
        statNoCow := hsim.statNoCow
        statNoRc := hsim.statNoRc
        reuseHitsEq := hsim.reuseHitsEq
        allocsEq := hsim.allocsEq
        freesEq := hsim.freesEq
      }
  | reuse htokSome hle hnone =>
    rename_i dst newTag newPayload reqSize tokSc
    cases hdt : d.tok with
    | none =>
      have hm := hwf.tokMatch; simp [TokenMatchesCtx, htokSome, hdt] at hm
    | some t =>
      have hm := hwf.tokMatch; simp [TokenMatchesCtx, htokSome, hdt] at hm
      rcases hm with ⟨htsc, c, hslot, hcs⟩
      have hst : s.tok = some t := by rw [← hsim.tokEq]; exact hdt
      have hslotS : s.heap.slots t.addr = .alive c := by rw [← hsim.slotsEq]; exact hslot
      have hle' : reqSize ≤ t.sizeClass := by rw [htsc]; exact hle
      have hnoneEnv : alistLookup d.env dst = none := envMatchesCtx_lookup_none hwf.envMatch hnone
      have htotEq : ∀ b, totalRefCount ((dst, t.addr) :: d.env) none b =
          totalRefCount d.env (some t) b := by
        intro b
        simp only [totalRefCount, envCountAddr, tokenCountAddr]
        omega
      have hrc1 : c.rc = 1 := exact_compile_time_uniqueness hwf hslot
      have hrcTok : totalRefCount d.env (some t) t.addr = 1 := by
        have := (hwf.exactRc.2.1 t.addr c hslot).1
        rw [hdt] at this
        omega
      let cNew : Cell := { tag := newTag, payload := newPayload, sizeClass := t.sizeClass, rc := 1 }
      let d' : MachineState := { d with
        heap := { d.heap with slots := slotUpdate d.heap.slots t.addr (.alive cNew) }
        env := (dst, t.addr) :: d.env
        tok := none
        reuseHits := d.reuseHits + 1 }
      let s' : MachineState := { s with
        heap := { s.heap with slots := slotUpdate s.heap.slots t.addr (.alive cNew) }
        env := (dst, t.addr) :: s.env
        tok := none
        reuseHits := s.reuseHits + 1 }
      refine ⟨d', s',
        by simp [d', cNew, stepDyn, hdt, hle', hslot],
        by simp [s', cNew, stepStatic, hst, hle', hslotS], ?_, ?_⟩
      · refine {
          envMatch := ?_
          tokMatch := trivial
          ctxUnique := ⟨hnone, hwf.ctxUnique⟩
          envUnique := ⟨hnoneEnv, hwf.envUnique⟩
          exactRc := ?_
          zeroAlias := fun b => by simp only [d']; rw [htotEq b, ← hdt]; exact hwf.zeroAlias b
          liveEq := by
            have hl := hwf.liveEq
            simp only [hdt, Option.isSome_some, ↓reduceIte] at hl
            simp only [d', List.length_cons, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              Nat.add_zero]
            exact hl
          allocFreeEq := hwf.allocFreeEq
        }
        · refine EnvMatchesCtx.cons (c := cNew) (by simp [d']) htsc ?_
          apply envMatchesCtx_update_slot_preserved hwf.envMatch
          intro b c0 hcnt0 hslot0
          have hne : b ≠ t.addr := by
            intro heq; subst heq
            simp only [totalRefCount, tokenCountAddr, ↓reduceIte] at hrcTok
            omega
          exact ⟨c0, by simp [d', slotUpdate_ne _ _ hne, hslot0], rfl⟩
        · refine ⟨?_, ?_, ?_, ?_⟩
          · intro b hb
            dsimp only [d'] at hb ⊢
            have hne : b ≠ t.addr :=
              Nat.ne_of_gt (Nat.lt_of_lt_of_le (hwf.exactRc.2.1 t.addr c hslot).2.2 hb)
            rw [htotEq b, ← hdt, slotUpdate_ne _ _ hne]
            exact hwf.exactRc.1 b hb
          · intro b c0 hb
            dsimp only [d'] at hb ⊢
            by_cases hba : b = t.addr
            · subst hba
              rw [slotUpdate_eq] at hb
              cases hb
              have h0 := hwf.exactRc.2.1 t.addr c hslot
              rw [htotEq t.addr]
              exact ⟨by simp only [cNew]; omega, Nat.le_refl 1, h0.2.2⟩
            · rw [slotUpdate_ne _ _ hba] at hb
              rw [htotEq b, ← hdt]
              exact hwf.exactRc.2.1 b c0 hb
          · intro b hb
            dsimp only [d'] at hb ⊢
            by_cases hba : b = t.addr
            · subst hba; rw [slotUpdate_eq] at hb; cases hb
            · rw [slotUpdate_ne _ _ hba] at hb
              rw [htotEq b, ← hdt]
              exact hwf.exactRc.2.2.1 b hb
          · intro b hb
            dsimp only [d'] at hb ⊢
            by_cases hba : b = t.addr
            · subst hba; rw [slotUpdate_eq] at hb; cases hb
            · rw [slotUpdate_ne _ _ hba] at hb
              rw [htotEq b, ← hdt]
              exact hwf.exactRc.2.2.2 b hb
      · exact {
          slotsEq := by simp only [d', s']; rw [hsim.slotsEq]
          nextAddrEq := hsim.nextAddrEq
          liveCountEq := hsim.liveCountEq
          envEq := by simp only [d', s']; rw [hsim.envEq]
          tokEq := rfl
          traceEq := hsim.traceEq
          dynNoCow := hsim.dynNoCow
          statNoCow := hsim.statNoCow
          statNoRc := hsim.statNoRc
          reuseHitsEq := by simp only [d', s']; rw [hsim.reuseHitsEq]
          allocsEq := hsim.allocsEq
          freesEq := hsim.freesEq
        }
  | drop hlook =>
    rename_i src sc
    rcases envMatchesCtx_lookup_some hwf.envMatch hlook with ⟨a, c, hlookEnv, hslot, _⟩
    have hrc1 : c.rc = 1 := exact_compile_time_uniqueness hwf hslot
    have hlookEnvS : alistLookup s.env src = some a := by rw [← hsim.envEq]; exact hlookEnv
    have hslotS : s.heap.slots a = .alive c := by rw [← hsim.slotsEq]; exact hslot
    have htotSelf : totalRefCount (alistRemove d.env src) d.tok a = 0 := by
      have htot := (hwf.exactRc.2.1 a c hslot).1
      have hrem := envCountAddr_remove_self d.env src a hwf.envUnique hlookEnv
      simp only [totalRefCount] at htot ⊢
      omega
    have htotOther : ∀ b, b ≠ a → totalRefCount (alistRemove d.env src) d.tok b =
        totalRefCount d.env d.tok b := by
      intro b hne
      simp only [totalRefCount]
      rw [envCountAddr_remove_other d.env src a b hwf.envUnique hlookEnv hne]
    have hlen := alistRemove_length_of_some d.env src a hlookEnv
    have hlivePos : d.heap.liveCount ≥ 1 := by
      have hl := hwf.liveEq; omega
    let d' : MachineState := { d with
      heap := { slots := slotUpdate d.heap.slots a .freed
              , nextAddr := d.heap.nextAddr
              , liveCount := d.heap.liveCount - 1 }
      env := alistRemove d.env src
      rcChecks := d.rcChecks + 1
      frees := d.frees + 1 }
    let s' : MachineState := { s with
      heap := { slots := slotUpdate s.heap.slots a .freed
              , nextAddr := s.heap.nextAddr
              , liveCount := s.heap.liveCount - 1 }
      env := alistRemove s.env src
      frees := s.frees + 1 }
    refine ⟨d', s',
      by simp [d', stepDyn, hlookEnv, hslot, hrc1],
      by simp [s', stepStatic, hlookEnvS, hslotS], ?_, ?_⟩
    · refine {
        envMatch := ?_
        tokMatch := ?_
        ctxUnique := keysUnique_remove Γ.vars src hwf.ctxUnique
        envUnique := keysUnique_remove d.env src hwf.envUnique
        exactRc := ?_
        zeroAlias := ?_
        liveEq := by have hl := hwf.liveEq; simp only [d']; omega
        allocFreeEq := by have haf := hwf.allocFreeEq; simp only [d']; omega
      }
      · apply envMatchesCtx_update_slot_preserved (envMatchesCtx_remove hwf.envMatch src)
        intro b c0 hcnt0 hslot0
        have hne : b ≠ a := by
          intro heq; subst heq
          simp only [totalRefCount] at htotSelf; omega
        exact ⟨c0, by simp [d', slotUpdate_ne _ _ hne, hslot0], rfl⟩
      · apply tokenMatchesCtx_update_slot_preserved hwf.tokMatch
        intro t c0 hdt hslot0
        have hne : t.addr ≠ a := by
          intro heq
          simp only [totalRefCount, tokenCountAddr, hdt, heq, ↓reduceIte] at htotSelf
          omega
        exact ⟨c0, by simp [d', slotUpdate_ne _ _ hne, hslot0], rfl⟩
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro b hb
          dsimp only [d'] at hb ⊢
          have hne : b ≠ a :=
            Nat.ne_of_gt (Nat.lt_of_lt_of_le (hwf.exactRc.2.1 a c hslot).2.2 hb)
          rw [htotOther b hne, slotUpdate_ne _ _ hne]
          exact hwf.exactRc.1 b hb
        · intro b c0 hb
          dsimp only [d'] at hb ⊢
          by_cases hba : b = a
          · subst hba; rw [slotUpdate_eq] at hb; cases hb
          · rw [slotUpdate_ne _ _ hba] at hb
            rw [htotOther b hba]
            exact hwf.exactRc.2.1 b c0 hb
        · intro b hb
          dsimp only [d'] at hb ⊢
          by_cases hba : b = a
          · subst hba; exact htotSelf
          · rw [slotUpdate_ne _ _ hba] at hb
            rw [htotOther b hba]
            exact hwf.exactRc.2.2.1 b hb
        · intro b hb
          dsimp only [d'] at hb ⊢
          by_cases hba : b = a
          · subst hba; rw [slotUpdate_eq] at hb; cases hb
          · rw [slotUpdate_ne _ _ hba] at hb
            rw [htotOther b hba]
            exact hwf.exactRc.2.2.2 b hb
      · intro b
        simp only [d']
        by_cases hba : b = a
        · subst hba; omega
        · rw [htotOther b hba]; exact hwf.zeroAlias b
    · exact {
        slotsEq := by simp only [d', s']; rw [hsim.slotsEq]
        nextAddrEq := hsim.nextAddrEq
        liveCountEq := by simp only [d', s']; rw [hsim.liveCountEq]
        envEq := by simp only [d', s']; rw [hsim.envEq]
        tokEq := hsim.tokEq
        traceEq := hsim.traceEq
        dynNoCow := hsim.dynNoCow
        statNoCow := hsim.statNoCow
        statNoRc := hsim.statNoRc
        reuseHitsEq := hsim.reuseHitsEq
        allocsEq := hsim.allocsEq
        freesEq := by simp only [d', s']; rw [hsim.freesEq]
      }
  | dropToken htokSome =>
    rename_i sc
    cases hdt : d.tok with
    | none =>
      have hm := hwf.tokMatch; simp [TokenMatchesCtx, htokSome, hdt] at hm
    | some t =>
      have hm := hwf.tokMatch; simp [TokenMatchesCtx, htokSome, hdt] at hm
      rcases hm with ⟨_, c, hslot, _⟩
      have hrc1 : c.rc = 1 := exact_compile_time_uniqueness hwf hslot
      have hst : s.tok = some t := by rw [← hsim.tokEq]; exact hdt
      have hslotS : s.heap.slots t.addr = .alive c := by rw [← hsim.slotsEq]; exact hslot
      have htotSelf : totalRefCount d.env none t.addr = 0 := by
        have htot := (hwf.exactRc.2.1 t.addr c hslot).1
        simp only [totalRefCount, tokenCountAddr, hdt, ↓reduceIte] at htot ⊢
        omega
      have htotOther : ∀ b, b ≠ t.addr → totalRefCount d.env none b =
          totalRefCount d.env (some t) b := by
        intro b hne
        have hne' : t.addr ≠ b := Ne.symm hne
        simp [totalRefCount, tokenCountAddr, hne']
      have hlivePos : d.heap.liveCount ≥ 1 := by
        have hl := hwf.liveEq; simp [hdt] at hl; omega
      let d' : MachineState := { d with
        heap := { slots := slotUpdate d.heap.slots t.addr .freed
                , nextAddr := d.heap.nextAddr
                , liveCount := d.heap.liveCount - 1 }
        tok := none
        frees := d.frees + 1 }
      let s' : MachineState := { s with
        heap := { slots := slotUpdate s.heap.slots t.addr .freed
                , nextAddr := s.heap.nextAddr
                , liveCount := s.heap.liveCount - 1 }
        tok := none
        frees := s.frees + 1 }
      refine ⟨d', s',
        by simp [d', stepDyn, hdt, hslot],
        by simp [s', stepStatic, hst, hslotS], ?_, ?_⟩
      · refine {
          envMatch := ?_
          tokMatch := trivial
          ctxUnique := hwf.ctxUnique
          envUnique := hwf.envUnique
          exactRc := ?_
          zeroAlias := ?_
          liveEq := by
            have hl := hwf.liveEq
            simp only [hdt, Option.isSome_some, ↓reduceIte] at hl
            simp only [d', Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            omega
          allocFreeEq := by have haf := hwf.allocFreeEq; simp only [d']; omega
        }
        · apply envMatchesCtx_update_slot_preserved hwf.envMatch
          intro b c0 hcnt0 hslot0
          have hne : b ≠ t.addr := by
            intro heq; subst heq
            simp only [totalRefCount, tokenCountAddr, Nat.add_zero] at htotSelf; omega
          exact ⟨c0, by simp [d', slotUpdate_ne _ _ hne, hslot0], rfl⟩
        · refine ⟨?_, ?_, ?_, ?_⟩
          · intro b hb
            dsimp only [d'] at hb ⊢
            have hne : b ≠ t.addr :=
              Nat.ne_of_gt (Nat.lt_of_lt_of_le (hwf.exactRc.2.1 t.addr c hslot).2.2 hb)
            rw [htotOther b hne, ← hdt, slotUpdate_ne _ _ hne]
            exact hwf.exactRc.1 b hb
          · intro b c0 hb
            dsimp only [d'] at hb ⊢
            by_cases hba : b = t.addr
            · subst hba; rw [slotUpdate_eq] at hb; cases hb
            · rw [slotUpdate_ne _ _ hba] at hb
              rw [htotOther b hba, ← hdt]
              exact hwf.exactRc.2.1 b c0 hb
          · intro b hb
            dsimp only [d'] at hb ⊢
            by_cases hba : b = t.addr
            · subst hba; exact htotSelf
            · rw [slotUpdate_ne _ _ hba] at hb
              rw [htotOther b hba, ← hdt]
              exact hwf.exactRc.2.2.1 b hb
          · intro b hb
            dsimp only [d'] at hb ⊢
            by_cases hba : b = t.addr
            · subst hba; rw [slotUpdate_eq] at hb; cases hb
            · rw [slotUpdate_ne _ _ hba] at hb
              rw [htotOther b hba, ← hdt]
              exact hwf.exactRc.2.2.2 b hb
        · intro b
          simp only [d']
          by_cases hba : b = t.addr
          · subst hba; omega
          · rw [htotOther b hba, ← hdt]; exact hwf.zeroAlias b
      · exact {
          slotsEq := by simp only [d', s']; rw [hsim.slotsEq]
          nextAddrEq := hsim.nextAddrEq
          liveCountEq := by simp only [d', s']; rw [hsim.liveCountEq]
          envEq := hsim.envEq
          tokEq := rfl
          traceEq := hsim.traceEq
          dynNoCow := hsim.dynNoCow
          statNoCow := hsim.statNoCow
          statNoRc := hsim.statNoRc
          reuseHitsEq := hsim.reuseHitsEq
          allocsEq := hsim.allocsEq
          freesEq := by simp only [d', s']; rw [hsim.freesEq]
        }

/-! ## Section 9: Structured Statement Soundness, Elision & Impossibility Theorems -/

/-- Theorem 18 (Full Statement Preservation & Bisimulation):
    Every statically zero-alias well-typed structured statement (`instr`, `seq`, `ite`, `repeatN`)
    evaluates cleanly under both dynamic Perceus and static elided semantics, preserving
    `WellFormedState` and lockstep `SimRel`. -/
theorem evalStmt_preservation_and_sim {Γ Γ' : StaticCtx} {st : Stmt}
    (htyp : ZeroAliasTyped Γ st Γ') :
    ∀ {d s : MachineState}, WellFormedState Γ d → SimRel d s →
      ∃ d' s', evalStmtDyn d st = .ok d' ∧ evalStmtStatic s st = .ok s' ∧
        WellFormedState Γ' d' ∧ SimRel d' s' := by
  induction htyp with
  | instr hi =>
    intro d s hwf hsim
    rcases step_preservation_and_sim hi hwf hsim with ⟨d', s', hd', hs', hwf', hsim'⟩
    exact ⟨d', s', by simpa [evalStmtDyn, evalStmt] using hd',
      by simpa [evalStmtStatic, evalStmt] using hs', hwf', hsim'⟩
  | seq _ _ ih1 ih2 =>
    intro d s hwf hsim
    rcases ih1 hwf hsim with ⟨d1, s1, hd1, hs1, hwf1, hsim1⟩
    rcases ih2 hwf1 hsim1 with ⟨d2, s2, hd2, hs2, hwf2, hsim2⟩
    exact ⟨d2, s2, by simp [evalStmtDyn, evalStmt, hd1, hd2],
      by simp [evalStmtStatic, evalStmt, hs1, hs2], hwf2, hsim2⟩
  | @ite _ _ cond _ _ _ _ iht ihe =>
    intro d s hwf hsim
    cases cond
    · rcases ihe hwf hsim with ⟨d', s', hd', hs', hwf', hsim'⟩
      exact ⟨d', s', by simp [evalStmtDyn, evalStmt, hd'],
        by simp [evalStmtStatic, evalStmt, hs'], hwf', hsim'⟩
    · rcases iht hwf hsim with ⟨d', s', hd', hs', hwf', hsim'⟩
      exact ⟨d', s', by simp [evalStmtDyn, evalStmt, hd'],
        by simp [evalStmtStatic, evalStmt, hs'], hwf', hsim'⟩
  | @repeatN _ n _ _ ih =>
    induction n with
    | zero =>
      intro d s hwf hsim
      exact ⟨d, s, by simp [evalStmtDyn, evalStmt], by simp [evalStmtStatic, evalStmt], hwf, hsim⟩
    | succ k ihk =>
      intro d s hwf hsim
      rcases ih hwf hsim with ⟨d1, s1, hd1, hs1, hwf1, hsim1⟩
      rcases ihk hwf1 hsim1 with ⟨d2, s2, hd2, hs2, hwf2, hsim2⟩
      exact ⟨d2, s2, by simp [evalStmtDyn, evalStmt, hd1, hd2],
        by simp [evalStmtStatic, evalStmt, hs1, hs2], hwf2, hsim2⟩

/-- Theorem 19 (Zero Dynamic RC Checks under Static Elision):
    Any zero-alias well-typed program starting from `initState` executes with `rcChecks = 0`. -/
theorem static_elision_zero_rc_checks {Γ' : StaticCtx} {prog : Stmt}
    (htyp : ZeroAliasTyped emptyCtx prog Γ') :
    ∃ s', evalStmtStatic initState prog = .ok s' ∧ s'.rcChecks = 0 := by
  have ⟨hwf0, hsim0⟩ := initState_well_formed
  rcases evalStmt_preservation_and_sim htyp hwf0 hsim0 with ⟨_, s', _, hs', _, hsim'⟩
  exact ⟨s', hs', hsim'.statNoRc⟩

/-- Theorem 20 (Zero Copy-on-Write Fallback Copies):
    Neither dynamic Perceus nor static elision ever triggers a copy-on-write fallback
    (`cowCopies = 0`) on a zero-alias well-typed program. -/
theorem static_elision_zero_cow_copies {Γ' : StaticCtx} {prog : Stmt}
    (htyp : ZeroAliasTyped emptyCtx prog Γ') :
    ∃ d' s', evalStmtDyn initState prog = .ok d' ∧ evalStmtStatic initState prog = .ok s' ∧
      d'.cowCopies = 0 ∧ s'.cowCopies = 0 := by
  have ⟨hwf0, hsim0⟩ := initState_well_formed
  rcases evalStmt_preservation_and_sim htyp hwf0 hsim0 with ⟨d', s', hd', hs', _, hsim'⟩
  exact ⟨d', s', hd', hs', hsim'.dynNoCow, hsim'.statNoCow⟩

/-- Theorem 21 (Observable Equivalence of Static Elision and Dynamic Perceus):
    Static zero-alias elision produces the exact same observable read trace and heap slots
    as full dynamic Perceus reference counting. -/
theorem static_elision_observable_equivalence {Γ' : StaticCtx} {prog : Stmt}
    (htyp : ZeroAliasTyped emptyCtx prog Γ') :
    ∃ d' s', evalStmtDyn initState prog = .ok d' ∧ evalStmtStatic initState prog = .ok s' ∧
      d'.trace = s'.trace ∧ d'.heap.slots = s'.heap.slots := by
  have ⟨hwf0, hsim0⟩ := initState_well_formed
  rcases evalStmt_preservation_and_sim htyp hwf0 hsim0 with ⟨d', s', hd', hs', _, hsim'⟩
  exact ⟨d', s', hd', hs', hsim'.traceEq, hsim'.slotsEq⟩

/-- Theorem 22 (Closed Program Zero-Leak & Exact Alloc-Free Conservation):
    Any closed zero-alias program (`emptyCtx ⊢ prog ⊣ emptyCtx`) terminates with
    `liveCount = 0`, `allocs = frees`, and zero live objects remaining on the heap. -/
theorem zero_alias_program_zero_leak {prog : Stmt}
    (htyp : ZeroAliasTyped emptyCtx prog emptyCtx) :
    ∃ s', evalStmtStatic initState prog = .ok s' ∧
      s'.heap.liveCount = 0 ∧ s'.allocs = s'.frees ∧ s'.rcChecks = 0 ∧
      ∀ a c, s'.heap.slots a ≠ .alive c := by
  have ⟨hwf0, hsim0⟩ := initState_well_formed
  rcases evalStmt_preservation_and_sim htyp hwf0 hsim0 with ⟨d', s', _, hs', hwf', hsim'⟩
  have hwfS : WellFormedState emptyCtx s' := wellFormed_of_simRel hwf' hsim'
  rcases zero_leak_at_empty_ctx hwfS with ⟨hlive, haf, hnoalive⟩
  exact ⟨s', hs', hlive, haf, hsim'.statNoRc, hnoalive⟩

/-- Theorem 23 (Impossibility of Use-After-Free):
    No zero-alias well-typed statement can ever trigger `.err .uaf` under static elision. -/
theorem uaf_impossible_under_zero_alias {Γ Γ' : StaticCtx} {st : Stmt}
    (htyp : ZeroAliasTyped Γ st Γ') {d s : MachineState}
    (hwf : WellFormedState Γ d) (hsim : SimRel d s) :
    evalStmtStatic s st ≠ .err .uaf := by
  rcases evalStmt_preservation_and_sim htyp hwf hsim with ⟨_, s', _, hs', _, _⟩
  rw [hs']; intro h; cases h

/-- Theorem 24 (Impossibility of Double-Free):
    No zero-alias well-typed statement can ever trigger `.err .doubleFree` under static elision. -/
theorem double_free_impossible_under_zero_alias {Γ Γ' : StaticCtx} {st : Stmt}
    (htyp : ZeroAliasTyped Γ st Γ') {d s : MachineState}
    (hwf : WellFormedState Γ d) (hsim : SimRel d s) :
    evalStmtStatic s st ≠ .err .doubleFree := by
  rcases evalStmt_preservation_and_sim htyp hwf hsim with ⟨_, s', _, hs', _, _⟩
  rw [hs']; intro h; cases h

/-- Theorem 25 (Impossibility of Size-Class Overflow on FIP Reuse):
    No zero-alias well-typed statement can ever trigger `.err .sizeOverflow`. -/
theorem size_overflow_impossible_under_zero_alias {Γ Γ' : StaticCtx} {st : Stmt}
    (htyp : ZeroAliasTyped Γ st Γ') {d s : MachineState}
    (hwf : WellFormedState Γ d) (hsim : SimRel d s) :
    evalStmtStatic s st ≠ .err .sizeOverflow := by
  rcases evalStmt_preservation_and_sim htyp hwf hsim with ⟨_, s', _, hs', _, _⟩
  rw [hs']; intro h; cases h

/-! ## Section 10: `@inPlace` FIP Loop & Cross-Constructor Reuse Soundness -/

/-- Theorem 26 (`@inPlace` Loop 0-Copy Pointer Preservation & Exact RC-Check Savings):
    Running `n` iterations of `inPlaceUpdate` on a uniquely owned cell at address `0`
    preserves the exact heap address `0` (true 0-copy in-place mutation), allocates 0 new
    cells, computes exact final payload `p0 + n * delta`, executes `0` RC checks under
    static elision, and saves exactly `n` redundant RC checks compared to dynamic Perceus. -/
theorem inplace_loop_zero_copy_same_addr (n : Nat) (x : Var) (t0 newTag : Tag)
    (p0 delta : Payload) (sc : SizeClass) :
    let loopBody : Stmt := .instr (.inPlaceUpdate x newTag delta)
    let st0 : MachineState := {
      heap := { slots := slotUpdate emptyHeap.slots 0 (.alive ⟨t0, p0, sc, 1⟩)
              , nextAddr := 1, liveCount := 1 }
      env := [(x, 0)], tok := none, trace := [],
      rcChecks := 0, cowCopies := 0, reuseHits := 0, allocs := 1, frees := 0
    }
    ∃ d' s',
      evalStmtDyn st0 (.repeatN n loopBody) = .ok d' ∧
      evalStmtStatic st0 (.repeatN n loopBody) = .ok s' ∧
      alistLookup s'.env x = some 0 ∧
      s'.heap.slots 0 = .alive ⟨if n = 0 then t0 else newTag, p0 + n * delta, sc, 1⟩ ∧
      s'.allocs = 1 ∧ s'.cowCopies = 0 ∧
      s'.reuseHits = n ∧ s'.rcChecks = 0 ∧ d'.rcChecks = n := by
  intro loopBody
  suffices h : ∀ k (curTag : Tag) (curP : Payload) (dRc sHits : Nat),
      let dSt : MachineState := {
        heap := { slots := slotUpdate emptyHeap.slots 0 (.alive ⟨curTag, curP, sc, 1⟩)
                , nextAddr := 1, liveCount := 1 }
        env := [(x, 0)], tok := none, trace := [],
        rcChecks := dRc, cowCopies := 0, reuseHits := sHits, allocs := 1, frees := 0
      }
      let sSt : MachineState := { dSt with rcChecks := 0 }
      ∃ d' s',
        evalStmtDyn dSt (.repeatN k loopBody) = .ok d' ∧
        evalStmtStatic sSt (.repeatN k loopBody) = .ok s' ∧
        alistLookup s'.env x = some 0 ∧
        s'.heap.slots 0 = .alive ⟨if k = 0 then curTag else newTag, curP + k * delta, sc, 1⟩ ∧
        s'.allocs = 1 ∧ s'.cowCopies = 0 ∧
        s'.reuseHits = sHits + k ∧ s'.rcChecks = 0 ∧ d'.rcChecks = dRc + k by
    simpa using h n t0 p0 0 0
  intro k
  induction k with
  | zero =>
    intro curTag curP dRc sHits dSt sSt
    exact ⟨dSt, sSt, by simp [evalStmtDyn, evalStmt], by simp [evalStmtStatic, evalStmt],
      by simp [sSt, dSt, alistLookup], by simp [sSt, dSt],
      rfl, rfl, by simp [sSt, dSt], rfl, by simp [dSt]⟩
  | succ m ih =>
    intro curTag curP dRc sHits dSt sSt
    have hupd : slotUpdate (slotUpdate emptyHeap.slots 0 (.alive ⟨curTag, curP, sc, 1⟩)) 0
        (.alive ⟨newTag, curP + delta, sc, 1⟩) =
        slotUpdate emptyHeap.slots 0 (.alive ⟨newTag, curP + delta, sc, 1⟩) := by
      funext a; by_cases ha : a = 0 <;> simp [slotUpdate, ha]
    rcases ih newTag (curP + delta) (dRc + 1) (sHits + 1) with
      ⟨d', s', hd', hs', hlook', hslot', halloc', hcow', hhits', hsrc', hdrc'⟩
    refine ⟨d', s', ?_, ?_, hlook', ?_, halloc', hcow', by omega, hsrc', by omega⟩
    · simp only [evalStmtDyn, evalStmt, loopBody, stepDyn, dSt, alistLookup, ↓reduceIte,
        slotUpdate_eq]
      simpa [hupd] using hd'
    · simp only [evalStmtStatic, evalStmt, loopBody, stepStatic, sSt, dSt, alistLookup,
        ↓reduceIte, slotUpdate_eq]
      simpa [hupd] using hs'
    · rw [hslot']
      have hpay : curP + delta + m * delta = curP + (m + 1) * delta := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm delta (m * delta)]
      simp [hpay]

/-- Theorem 27 (FIP Cross-Constructor `reset`+`reuse` Loop: Zero Allocations, Same Slot):
    Iterating a cross-constructor `reset x; reuse x tag2 p2 reqSize` FIP cycle `n` times
    with `reqSize ≤ sc` reuses address `0` on every single iteration with `0` fresh heap
    allocations, `0` COW copies, `0` RC checks under static elision, and `n` reuse hits. -/
theorem fip_reset_reuse_loop_zero_alloc (n : Nat) (x : Var) (t0 t1 : Tag)
    (p0 p1 : Payload) (sc reqSize : SizeClass) (hle : reqSize ≤ sc) :
    let fipBody : Stmt := .seq (.instr (.reset x)) (.instr (.reuse x t1 p1 reqSize))
    let st0 : MachineState := {
      heap := { slots := slotUpdate emptyHeap.slots 0 (.alive ⟨t0, p0, sc, 1⟩)
              , nextAddr := 1, liveCount := 1 }
      env := [(x, 0)], tok := none, trace := [],
      rcChecks := 0, cowCopies := 0, reuseHits := 0, allocs := 1, frees := 0
    }
    ∃ d' s',
      evalStmtDyn st0 (.repeatN n fipBody) = .ok d' ∧
      evalStmtStatic st0 (.repeatN n fipBody) = .ok s' ∧
      alistLookup s'.env x = some 0 ∧
      s'.allocs = 1 ∧ s'.frees = 0 ∧ s'.cowCopies = 0 ∧
      s'.reuseHits = n ∧ s'.rcChecks = 0 ∧ d'.rcChecks = n := by
  intro fipBody
  suffices h : ∀ k (curTag : Tag) (curP : Payload) (dRc sHits : Nat),
      let dSt : MachineState := {
        heap := { slots := slotUpdate emptyHeap.slots 0 (.alive ⟨curTag, curP, sc, 1⟩)
                , nextAddr := 1, liveCount := 1 }
        env := [(x, 0)], tok := none, trace := [],
        rcChecks := dRc, cowCopies := 0, reuseHits := sHits, allocs := 1, frees := 0
      }
      let sSt : MachineState := { dSt with rcChecks := 0 }
      ∃ d' s',
        evalStmtDyn dSt (.repeatN k fipBody) = .ok d' ∧
        evalStmtStatic sSt (.repeatN k fipBody) = .ok s' ∧
        alistLookup s'.env x = some 0 ∧
        s'.allocs = 1 ∧ s'.frees = 0 ∧ s'.cowCopies = 0 ∧
        s'.reuseHits = sHits + k ∧ s'.rcChecks = 0 ∧ d'.rcChecks = dRc + k by
    simpa using h n t0 p0 0 0
  intro k
  induction k with
  | zero =>
    intro curTag curP dRc sHits dSt sSt
    exact ⟨dSt, sSt, by simp [evalStmtDyn, evalStmt], by simp [evalStmtStatic, evalStmt],
      by simp [sSt, dSt, alistLookup], rfl, rfl, rfl,
      by simp [sSt, dSt], rfl, by simp [dSt]⟩
  | succ m ih =>
    intro curTag curP dRc sHits dSt sSt
    have hupd : slotUpdate (slotUpdate emptyHeap.slots 0 (.alive ⟨curTag, curP, sc, 1⟩)) 0
        (.alive ⟨t1, p1, sc, 1⟩) =
        slotUpdate emptyHeap.slots 0 (.alive ⟨t1, p1, sc, 1⟩) := by
      funext a; by_cases ha : a = 0 <;> simp [slotUpdate, ha]
    rcases ih t1 p1 (dRc + 1) (sHits + 1) with
      ⟨d', s', hd', hs', hlook', halloc', hfree', hcow', hhits', hsrc', hdrc'⟩
    refine ⟨d', s', ?_, ?_, hlook', halloc', hfree', hcow', by omega, hsrc', by omega⟩
    · simp only [evalStmtDyn, evalStmt, fipBody, stepDyn, dSt, alistLookup, alistRemove,
        ↓reduceIte, Option.isSome_none, Bool.false_eq_true, slotUpdate_eq, hle]
      simpa [hupd] using hd'
    · simp only [evalStmtStatic, evalStmt, fipBody, stepStatic, sSt, dSt, alistLookup, alistRemove,
        ↓reduceIte, Option.isSome_none, Bool.false_eq_true, slotUpdate_eq, hle]
      simpa [hupd] using hs'

/-! ## Section 11: Soundness of the Executable Static Zero-Alias Checker -/

theorem checkInstr_sound {Γ Γ' : StaticCtx} {i : Instr}
    (h : checkInstr Γ i = some Γ') : ZeroAliasInstr Γ i Γ' := by
  cases i with
  | alloc dst tag payload sc =>
    simp only [checkInstr] at h
    cases hl : alistLookup Γ.vars dst with
    | some _ => simp [hl] at h
    | none =>
      simp [hl] at h; subst h
      exact ZeroAliasInstr.alloc hl
  | read src =>
    simp only [checkInstr] at h
    cases hl : alistLookup Γ.vars src with
    | none => simp [hl] at h
    | some sc =>
      simp [hl] at h; subst h
      exact ZeroAliasInstr.read hl
  | inPlaceUpdate target newTag delta =>
    simp only [checkInstr] at h
    cases hl : alistLookup Γ.vars target with
    | none => simp [hl] at h
    | some sc =>
      simp [hl] at h; subst h
      exact ZeroAliasInstr.inPlaceUpdate hl
  | move src dst =>
    simp only [checkInstr] at h
    cases hl : alistLookup Γ.vars src with
    | none => simp [hl] at h
    | some sc =>
      simp only [hl] at h
      cases hl2 : alistLookup (alistRemove Γ.vars src) dst with
      | some _ => simp [hl2] at h
      | none =>
        simp [hl2] at h; subst h
        exact ZeroAliasInstr.move hl hl2
  | dup _ _ =>
    simp [checkInstr] at h
  | reset src =>
    simp only [checkInstr] at h
    cases ht : Γ.tokSize with
    | some _ => simp [ht] at h
    | none =>
      simp only [ht] at h
      cases hl : alistLookup Γ.vars src with
      | none => simp [hl] at h
      | some sc =>
        simp [hl] at h; subst h
        exact ZeroAliasInstr.reset ht hl
  | reuse dst newTag newPayload reqSize =>
    simp only [checkInstr] at h
    cases ht : Γ.tokSize with
    | none => simp [ht] at h
    | some tokSc =>
      simp only [ht] at h
      by_cases hle : reqSize ≤ tokSc
      · simp only [hle, ↓reduceIte] at h
        cases hl : alistLookup Γ.vars dst with
        | some _ => simp [hl] at h
        | none =>
          simp [hl] at h; subst h
          exact ZeroAliasInstr.reuse ht hle hl
      · simp [hle] at h
  | drop src =>
    simp only [checkInstr] at h
    cases hl : alistLookup Γ.vars src with
    | none => simp [hl] at h
    | some sc =>
      simp [hl] at h; subst h
      exact ZeroAliasInstr.drop hl
  | dropToken =>
    simp only [checkInstr] at h
    cases ht : Γ.tokSize with
    | none => simp [ht] at h
    | some sc =>
      simp [ht] at h; subst h
      exact ZeroAliasInstr.dropToken ht

/-- Theorem 28 (Soundness of the Decidable Static Zero-Alias Checker):
    Whenever `checkStmt Γ s = some Γ'`, the statement satisfies `ZeroAliasTyped Γ s Γ'`,
    so all uniqueness, elision, 0-copy, 0-UAF, 0-double-free, and 0-leak guarantees hold. -/
theorem checkStmt_sound {Γ Γ' : StaticCtx} {s : Stmt}
    (h : checkStmt Γ s = some Γ') : ZeroAliasTyped Γ s Γ' := by
  induction s generalizing Γ Γ' with
  | instr i =>
    exact ZeroAliasTyped.instr (checkInstr_sound h)
  | seq s1 s2 ih1 ih2 =>
    simp only [checkStmt] at h
    cases h1 : checkStmt Γ s1 with
    | none => simp [h1] at h
    | some Γ1 =>
      simp only [h1] at h
      exact ZeroAliasTyped.seq (ih1 h1) (ih2 h)
  | ite cond t e iht ihe =>
    simp only [checkStmt] at h
    cases ht : checkStmt Γ t with
    | none => simp [ht] at h
    | some Γ1 =>
      cases he : checkStmt Γ e with
      | none => simp [ht, he] at h
      | some Γ2 =>
        simp only [ht, he] at h
        by_cases heq : (Γ1 == Γ2) = true
        · simp [heq] at h; subst h
          have h12 : Γ1 = Γ2 := beq_iff_eq.mp heq
          subst h12
          exact ZeroAliasTyped.ite (iht ht) (ihe he)
        · simp [heq] at h
  | repeatN n body ih =>
    simp only [checkStmt] at h
    cases hb : checkStmt Γ body with
    | none => simp [hb] at h
    | some Γ1 =>
      simp only [hb] at h
      by_cases heq : (Γ1 == Γ) = true
      · simp [heq] at h; subst h
        have h1 : Γ1 = Γ := beq_iff_eq.mp heq
        subst h1
        exact ZeroAliasTyped.repeatN (ih hb)
      · simp [heq] at h

/-! ## Section 12: Negative-Control Counterexample Theorems -/

/-- Theorem 29 (Negative Control 1 — Aliased `@inPlace` Corrupts Sibling Alias):
    When variable `1` aliases variable `0` via `dup` (`rc = 2`), skipping the dynamic
    `rc == 1` check (`evalStmtStatic`) mutates the shared cell in place and corrupts
    variable `1`'s read from `100` to `150`, whereas dynamic Perceus (`evalStmtDyn`)
    triggers COW and preserves variable `1`'s original value `100`. -/
theorem neg_aliased_inplace_corrupts_sibling :
    let prog : Stmt :=
      .seq (.instr (.alloc 0 1 100 4))
      (.seq (.instr (.dup 0 1))
      (.seq (.instr (.inPlaceUpdate 0 1 50))
            (.instr (.read 1))))
    ∃ d' s',
      evalStmtDyn initState prog = .ok d' ∧
      evalStmtStatic initState prog = .ok s' ∧
      d'.trace = [(1, 100)] ∧
      s'.trace = [(1, 150)] ∧
      s'.trace ≠ d'.trace ∧
      d'.cowCopies = 1 := by
  intro prog
  simp only [prog, evalStmtDyn, evalStmtStatic, evalStmt, stepDyn, stepStatic,
    initState, emptyHeap, alistLookup, slotUpdate]
  exact ⟨_, _, rfl, rfl, rfl, rfl, by decide, rfl⟩

/-- Theorem 30 (Negative Control 2 — Aliased Unconditional `drop` Causes UAF):
    When variable `1` aliases variable `0` via `dup` (`rc = 2`), static unchecked `drop 0`
    unconditionally frees the shared cell, causing `read 1` to fault with `.err .uaf`,
    whereas dynamic Perceus decrements `rc` to 1 and reads variable `1` cleanly. -/
theorem neg_aliased_unconditional_free_causes_uaf :
    let prog : Stmt :=
      .seq (.instr (.alloc 0 1 42 4))
      (.seq (.instr (.dup 0 1))
      (.seq (.instr (.drop 0))
            (.instr (.read 1))))
    evalStmtStatic initState prog = .err .uaf ∧
    ∃ d', evalStmtDyn initState prog = .ok d' ∧ d'.trace = [(1, 42)] := by
  intro prog
  simp only [prog, evalStmtDyn, evalStmtStatic, evalStmt, stepDyn, stepStatic,
    initState, emptyHeap, alistLookup, slotUpdate]
  exact ⟨rfl, _, rfl, rfl⟩

/-- Theorem 31 (Negative Control 3 — Repeated `drop` Causes Double-Free):
    Dropping an already-freed aliased address under static unchecked elision triggers
    `.err .doubleFree`. -/
theorem neg_double_drop_causes_double_free :
    let prog : Stmt :=
      .seq (.instr (.alloc 0 1 7 4))
      (.seq (.instr (.dup 0 1))
      (.seq (.instr (.drop 0))
            (.instr (.drop 1))))
    evalStmtStatic initState prog = .err .doubleFree := by
  intro prog
  simp [prog, evalStmtStatic, evalStmt, stepStatic, initState, emptyHeap,
    alistLookup, alistRemove, slotUpdate]

/-- Theorem 32 (Negative Control 4 — Unconsumed Live Binding Causes Memory Leak):
    Allocating without dropping leaves `liveCount = 1 ≠ 0` (`allocs ≠ frees`),
    and the static checker rejects it as a closed (`emptyCtx`) program. -/
theorem neg_unconsumed_binding_causes_leak :
    let prog : Stmt := .instr (.alloc 0 1 99 4)
    (∃ s', evalStmtStatic initState prog = .ok s' ∧
      s'.heap.liveCount = 1 ∧ s'.allocs ≠ s'.frees) ∧
    checkStmt emptyCtx prog ≠ some emptyCtx := by
  intro prog
  constructor
  · simp only [prog, evalStmtStatic, evalStmt, stepStatic, initState, emptyHeap]
    exact ⟨_, rfl, rfl, by decide⟩
  · decide

/-- Theorem 33 (Negative Control 5 — Size-Class Overflow Rejected on FIP Reuse):
    Attempting to `reuse` a `sizeClass = 2` slot for a `reqSize = 8` constructor
    triggers `.err .sizeOverflow` at runtime and is statically rejected by `checkStmt`. -/
theorem neg_size_mismatch_reuse_overflow :
    let prog : Stmt :=
      .seq (.instr (.alloc 0 1 10 2))
      (.seq (.instr (.reset 0))
            (.instr (.reuse 1 2 20 8)))
    evalStmtStatic initState prog = .err .sizeOverflow ∧
    checkStmt emptyCtx prog = none := by
  intro prog
  constructor
  · simp [prog, evalStmtStatic, evalStmt, stepStatic, initState, emptyHeap,
      alistLookup, alistRemove, slotUpdate]
  · decide

/-- Theorem 34 (Negative Control 6 — `dup` Statically Rejected by Zero-Alias Checker):
    Any program containing `Instr.dup` is unconditionally rejected by `checkStmt` (`= none`),
    and no `ZeroAliasInstr` derivation exists for `Instr.dup`. -/
theorem neg_dup_rejected_by_zero_alias_checker (Γ Γ' : StaticCtx) (x y : Var) :
    checkStmt Γ (.instr (.dup x y)) = none ∧ ¬ ZeroAliasInstr Γ (.dup x y) Γ' := by
  refine ⟨rfl, ?_⟩
  intro h
  cases h

/-! ## Section 13: End-to-End Verified Example & Foundation Audit -/

/-- End-to-end verified closed program exercising `alloc`, `@inPlace` loop,
    cross-constructor `reset`+`reuse` FIP, `read`, and `drop` with zero RC checks and zero leak. -/
def verifiedFipProgram : Stmt :=
  .seq (.instr (.alloc 0 1 10 8))
  (.seq (.repeatN 5 (.instr (.inPlaceUpdate 0 1 3)))
  (.seq (.instr (.read 0))
  (.seq (.instr (.reset 0))
  (.seq (.instr (.reuse 1 2 99 4))
  (.seq (.instr (.read 1))
        (.instr (.drop 1)))))))

/-- Theorem 35 (End-to-End Verified Program Soundness):
    `verifiedFipProgram` passes the static zero-alias checker cleanly to `emptyCtx`,
    so by `checkStmt_sound` + `zero_alias_program_zero_leak` it runs with `rcChecks = 0`,
    `liveCount = 0`, `allocs = frees`, and exact trace `[(1, 25), (2, 99)]`. -/
theorem verified_fip_program_end_to_end :
    checkStmt emptyCtx verifiedFipProgram = some emptyCtx ∧
    ∃ s', evalStmtStatic initState verifiedFipProgram = .ok s' ∧
      s'.trace = [(1, 25), (2, 99)] ∧
      s'.rcChecks = 0 ∧ s'.cowCopies = 0 ∧
      s'.reuseHits = 6 ∧ s'.allocs = 1 ∧ s'.frees = 1 ∧ s'.heap.liveCount = 0 := by
  constructor
  · decide
  · simp only [verifiedFipProgram, evalStmtStatic, evalStmt, stepStatic, initState, emptyHeap,
      alistLookup, slotUpdate]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms exact_compile_time_uniqueness
#print axioms evalStmt_preservation_and_sim
#print axioms static_elision_zero_rc_checks
#print axioms static_elision_observable_equivalence
#print axioms zero_alias_program_zero_leak
#print axioms uaf_impossible_under_zero_alias
#print axioms double_free_impossible_under_zero_alias
#print axioms inplace_loop_zero_copy_same_addr
#print axioms fip_reset_reuse_loop_zero_alloc
#print axioms checkStmt_sound
#print axioms neg_aliased_inplace_corrupts_sibling
#print axioms neg_aliased_unconditional_free_causes_uaf
#print axioms neg_dup_rejected_by_zero_alias_checker
#print axioms verified_fip_program_end_to_end

end ZedVerify.BeyondPerceusZeroAliasStaticReuseSound
