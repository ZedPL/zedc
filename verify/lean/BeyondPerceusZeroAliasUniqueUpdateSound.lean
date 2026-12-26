/-
  Beyond-Perceus Zero-Value-Aliasing Static Uniqueness & In-Place Reuse Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BeyondPerceusZeroAliasUniqueUpdateSound.lean

  Standalone, zero-external-import Lean 4.36 formalization proving that in Zed's
  value-semantic IR (absence of mutable places):
    1. Exact reference-count accounting guarantees that `rc == 1` implies zero live
       aliasing (`∀ y ≠ x, env(y) ≠ env(x)`).
    2. Perceus `rc == 1` in-place field updates and `reset`+`reuse` FIP updates preserve
       frame invariance (zero aliasing hazards on all sibling bindings) and full
       observational purity (bisimulation against a heapless, immutable pure semantics).
    3. Statically unique bindings (zero-value-aliasing) guarantee `rc == 1` at runtime,
       enabling dynamic RC-check elision (`rcChecks = 0`, `cowCopies = 0`, `0` loop
       allocations) with zero use-after-free, zero double-free, and zero leaks.
    4. Negative-control refutations prove that introducing mutable places, skipping
       `rc == 1` checks on shared aliases, violating exact RC accounting, or
       unconditionally freeing shared cells breaks observational purity / memory safety.

  Verify standalone with:
    lean --trust=0 -DwarningAsError=true verify/lean/BeyondPerceusZeroAliasUniqueUpdateSound.lean
-/

namespace ZedVerify.BeyondPerceusZeroAliasUniqueUpdateSound

/-! ## Section 1: Core Data Types & Association-List Primitives -/

abbrev Var := Nat
abbrev Addr := Nat
abbrev Tag := Nat
abbrev Val := Nat
abbrev SizeClass := Nat

/-- Immutable value-semantic 2-field record with constructor tag and backing size class. -/
structure Record where
  tag       : Tag
  f0        : Val
  f1        : Val
  sizeClass : SizeClass
  deriving DecidableEq, Repr

/-- Read field `idx` (`0` → `f0`, otherwise `f1`). -/
def getField (r : Record) (idx : Nat) : Val :=
  match idx with
  | 0 => r.f0
  | _ => r.f1

/-- Pure functional field update returning a new `Record` value. -/
def setField (r : Record) (idx : Nat) (v : Val) : Record :=
  match idx with
  | 0 => { r with f0 := v }
  | _ => { r with f1 := v }

/-- Lookup a key in an association list. -/
def alistLookup {α β : Type} [BEq α] : List (α × β) → α → Option β
  | [], _ => none
  | (k, v) :: rest, key => if k == key then some v else alistLookup rest key

/-- Remove all entries matching `key` from an association list. -/
def alistRemove {α β : Type} [BEq α] : List (α × β) → α → List (α × β)
  | [], _ => []
  | (k, v) :: rest, key =>
      if k == key then alistRemove rest key else (k, v) :: alistRemove rest key

/-- Insert `(key, val)` after removing any prior binding for `key`, preserving unique keys. -/
def alistInsert {α β : Type} [BEq α] (xs : List (α × β)) (key : α) (val : β) : List (α × β) :=
  (key, val) :: alistRemove xs key

/-- Predicate asserting that every key appears at most once in an association list. -/
inductive NoDupKeys {α β : Type} [BEq α] : List (α × β) → Prop where
  | nil : NoDupKeys []
  | cons {k : α} {v : β} {rest : List (α × β)} :
      alistLookup rest k = none → NoDupKeys rest → NoDupKeys ((k, v) :: rest)

/-- Count how many live bindings in `env` reference heap address `a`. -/
def countAddr : List (Var × Addr) → Addr → Nat
  | [], _ => 0
  | (_, a') :: rest, a => (if a' == a then 1 else 0) + countAddr rest a

/-! ## Section 2: Association-List & Exact Reference-Count Lemmas -/

theorem alistLookup_remove_eq (xs : List (Var × β)) (x : Var) :
    alistLookup (alistRemove xs x) x = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      simp only [alistRemove]
      by_cases hkx : k = x
      · subst hkx
        simp [ih]
      · have hbeq : (k == x) = false := beq_false_of_ne hkx
        simp [hbeq, alistLookup, ih]

theorem alistLookup_remove_ne (xs : List (Var × β)) {x y : Var} (hne : y ≠ x) :
    alistLookup (alistRemove xs x) y = alistLookup xs y := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      simp only [alistRemove, alistLookup]
      by_cases hkx : k = x
      · subst hkx
        have hky : (k == y) = false := beq_false_of_ne (Ne.symm hne)
        simp [hky, ih]
      · have hbx : (k == x) = false := beq_false_of_ne hkx
        simp only [hbx, Bool.false_eq_true, ↓reduceIte, alistLookup]
        by_cases hky : k = y
        · subst hky; simp
        · have hby : (k == y) = false := beq_false_of_ne hky
          simp [hby, ih]

theorem alistLookup_insert_eq (xs : List (Var × β)) (x : Var) (v : β) :
    alistLookup (alistInsert xs x v) x = some v := by
  simp [alistInsert, alistLookup]

theorem alistLookup_insert_ne (xs : List (Var × β)) {x y : Var} (v : β) (hne : y ≠ x) :
    alistLookup (alistInsert xs x v) y = alistLookup xs y := by
  have hxy : (x == y) = false := beq_false_of_ne (Ne.symm hne)
  simp [alistInsert, alistLookup, hxy, alistLookup_remove_ne xs hne]

theorem noDupKeys_remove {β : Type} (xs : List (Var × β)) (x : Var) (hnd : NoDupKeys xs) :
    NoDupKeys (alistRemove xs x) := by
  induction hnd with
  | nil => exact .nil
  | @cons k v rest hnone _ ih =>
      simp only [alistRemove]
      by_cases hkx : k = x
      · subst hkx
        simp [ih]
      · have hbx : (k == x) = false := beq_false_of_ne hkx
        simp only [hbx, Bool.false_eq_true, ↓reduceIte]
        refine .cons ?_ ih
        rw [alistLookup_remove_ne rest hkx]
        exact hnone

theorem noDupKeys_insert {β : Type} (xs : List (Var × β)) (x : Var) (v : β) (hnd : NoDupKeys xs) :
    NoDupKeys (alistInsert xs x v) :=
  .cons (alistLookup_remove_eq xs x) (noDupKeys_remove xs x hnd)

theorem alistRemove_of_lookup_none {β : Type} (xs : List (Var × β)) (x : Var)
    (hnone : alistLookup xs x = none) :
    alistRemove xs x = xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      simp only [alistLookup] at hnone
      by_cases hkx : k = x
      · subst hkx; simp at hnone
      · have hbx : (k == x) = false := beq_false_of_ne hkx
        simp only [hbx, Bool.false_eq_true, ↓reduceIte] at hnone
        simp [alistRemove, hbx, ih hnone]

/-- Theorem 1 (Live Binding Implies Positive Reference Count):
    If variable `x` maps to address `a` in `env`, then `countAddr env a ≥ 1`. -/
theorem lookup_some_imp_countAddr_pos (env : List (Var × Addr)) (x : Var) (a : Addr)
    (hlook : alistLookup env x = some a) :
    countAddr env a ≥ 1 := by
  induction env with
  | nil => simp [alistLookup] at hlook
  | cons hd tl ih =>
      rcases hd with ⟨k, a'⟩
      simp only [alistLookup] at hlook
      by_cases hkx : k = x
      · subst hkx
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlook
        subst hlook
        simp [countAddr]
      · have hbx : (k == x) = false := beq_false_of_ne hkx
        simp only [hbx, Bool.false_eq_true, ↓reduceIte] at hlook
        have hpos := ih hlook
        simp only [countAddr]
        omega

/-- Theorem 2 (Exact RC Decrement on Removal of Target Address):
    Removing a live binding `x ↦ a` from a `NoDupKeys` environment decreases `countAddr` at `a`
    by exactly `1`. -/
theorem countAddr_remove_eq (env : List (Var × Addr)) (x : Var) (a : Addr)
    (hnd : NoDupKeys env) (hlook : alistLookup env x = some a) :
    countAddr (alistRemove env x) a + 1 = countAddr env a := by
  induction hnd with
  | nil => simp [alistLookup] at hlook
  | @cons k a' rest hnone _ ih =>
      simp only [alistLookup] at hlook
      by_cases hkx : k = x
      · subst hkx
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlook
        subst a'
        simp only [alistRemove, beq_self_eq_true, ↓reduceIte, countAddr]
        rw [alistRemove_of_lookup_none rest k hnone]
        omega
      · have hbx : (k == x) = false := beq_false_of_ne hkx
        simp only [hbx, Bool.false_eq_true, ↓reduceIte] at hlook
        have hrec := ih hlook
        simp only [alistRemove, hbx, Bool.false_eq_true, ↓reduceIte, countAddr]
        omega

/-- Theorem 3 (Exact RC Invariance on Removal for Unrelated Addresses):
    Removing a live binding `x ↦ a` from a `NoDupKeys` environment leaves `countAddr` at
    every `b ≠ a` unchanged. -/
theorem countAddr_remove_ne (env : List (Var × Addr)) (x : Var) {a b : Addr}
    (hnd : NoDupKeys env) (hlook : alistLookup env x = some a) (hne : b ≠ a) :
    countAddr (alistRemove env x) b = countAddr env b := by
  induction hnd with
  | nil => simp [alistLookup] at hlook
  | @cons k a' rest hnone _ ih =>
      simp only [alistLookup] at hlook
      by_cases hkx : k = x
      · subst hkx
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlook
        subst a'
        have hab : (a == b) = false := beq_false_of_ne (Ne.symm hne)
        simp only [alistRemove, beq_self_eq_true, ↓reduceIte, countAddr, hab, Bool.false_eq_true]
        rw [alistRemove_of_lookup_none rest k hnone]
        omega
      · have hbx : (k == x) = false := beq_false_of_ne hkx
        simp only [hbx, Bool.false_eq_true, ↓reduceIte] at hlook
        have hrec := ih hlook
        simp only [alistRemove, hbx, Bool.false_eq_true, ↓reduceIte, countAddr]
        omega

/-- Theorem 4 (Exact RC Update on Fresh Insertion):
    Inserting a fresh variable `x ↦ a` (where `x` is not currently bound) increments
    `countAddr` at `a` by 1 and preserves `countAddr` at all `b ≠ a`. -/
theorem countAddr_insert_fresh (env : List (Var × Addr)) (x : Var) (a b : Addr)
    (hnone : alistLookup env x = none) :
    countAddr (alistInsert env x a) b =
      (if a == b then 1 else 0) + countAddr env b := by
  simp [alistInsert, alistRemove_of_lookup_none env x hnone, countAddr]

/-- Theorem 5 (Core Zero-Aliasing Uniqueness Theorem):
    In any `NoDupKeys` environment, if `x ↦ a` and `countAddr env a = 1`, then NO OTHER
    variable `y ≠ x` can alias `a`. -/
theorem unique_rc_implies_no_alias (env : List (Var × Addr)) (x y : Var) (a : Addr)
    (hnd : NoDupKeys env)
    (hlook : alistLookup env x = some a)
    (hrc1 : countAddr env a = 1)
    (hne : y ≠ x) :
    alistLookup env y ≠ some a := by
  intro hy
  have hy_rem : alistLookup (alistRemove env x) y = some a := by
    rw [alistLookup_remove_ne env hne]
    exact hy
  have hpos : countAddr (alistRemove env x) a ≥ 1 :=
    lookup_some_imp_countAddr_pos (alistRemove env x) y a hy_rem
  have hdec : countAddr (alistRemove env x) a + 1 = countAddr env a :=
    countAddr_remove_eq env x a hnd hlook
  omega

/-- Theorem 6 (Exact RC Zero Implies Unbound Across Environment):
    If `countAddr env a = 0`, no variable in `env` points to `a`. -/
theorem countAddr_zero_no_binding (env : List (Var × Addr)) (a : Addr)
    (hzero : countAddr env a = 0) (x : Var) :
    alistLookup env x ≠ some a := by
  intro hlook
  have hpos := lookup_some_imp_countAddr_pos env x a hlook
  omega

/-! ## Section 3: Core Safe Zed IR (Zero Mutable Places) & Pure Value Semantics -/

/-- Safe Zed value-semantic IR instructions (NO mutable places). -/
inductive Instr where
  | alloc (dst : Var) (rec : Record)
  | clone (src dst : Var)
  | readField (src : Var) (idx : Nat)
  | updateField (src dst : Var) (idx : Nat) (v : Val)
  | updateInPlaceStatic (x : Var) (idx : Nat) (v : Val)
  | resetReuse (src dst : Var) (newTag : Tag) (newF0 newF1 : Val)
  | drop (src : Var)
  deriving DecidableEq, Repr

/-- Structured statement language supporting sequences, conditionals, and bounded loops. -/
inductive Stmt where
  | instr (i : Instr)
  | seq (s1 s2 : Stmt)
  | branch (cond : Bool) (t e : Stmt)
  | repeatN (n : Nat) (body : Stmt)
  deriving DecidableEq, Repr

/-- Pure heapless state: immutable value environment + observable read trace. -/
structure PureState where
  env   : List (Var × Record)
  trace : List (Tag × Val)
  deriving DecidableEq, Repr

def initPureState : PureState := { env := [], trace := [] }

/-- Pure value-semantic single-instruction evaluator (no heap, no addresses, no aliasing). -/
def evalPureInstr (p : PureState) : Instr → Option PureState
  | .alloc dst rec =>
      some { p with env := alistInsert p.env dst rec }
  | .clone src dst =>
      match alistLookup p.env src with
      | none => none
      | some rec => some { p with env := alistInsert p.env dst rec }
  | .readField src idx =>
      match alistLookup p.env src with
      | none => none
      | some rec => some { p with trace := p.trace ++ [(rec.tag, getField rec idx)] }
  | .updateField src dst idx v =>
      match alistLookup p.env src with
      | none => none
      | some rec =>
          let env1 := alistRemove p.env src
          some { p with env := alistInsert env1 dst (setField rec idx v) }
  | .updateInPlaceStatic x idx v =>
      match alistLookup p.env x with
      | none => none
      | some rec =>
          some { p with env := alistInsert p.env x (setField rec idx v) }
  | .resetReuse src dst newTag newF0 newF1 =>
      match alistLookup p.env src with
      | none => none
      | some rec =>
          let env1 := alistRemove p.env src
          let rec' : Record := { tag := newTag, f0 := newF0, f1 := newF1, sizeClass := rec.sizeClass }
          some { p with env := alistInsert env1 dst rec' }
  | .drop src =>
      match alistLookup p.env src with
      | none => none
      | some _ => some { p with env := alistRemove p.env src }

/-- Structurally recursive loop combinator for pure evaluation (enables `rfl` reduction). -/
def repeatPure (step : PureState → Option PureState) : Nat → PureState → Option PureState
  | 0, p => some p
  | n + 1, p =>
      match step p with
      | none => none
      | some p1 => repeatPure step n p1

/-- Pure value-semantic statement evaluator (structurally recursive on `Stmt`). -/
def evalPureStmt (p : PureState) : Stmt → Option PureState
  | .instr i => evalPureInstr p i
  | .seq s1 s2 =>
      match evalPureStmt p s1 with
      | none => none
      | some p1 => evalPureStmt p1 s2
  | .branch cond t e =>
      if cond then evalPureStmt p t else evalPureStmt p e
  | .repeatN n body => repeatPure (fun st => evalPureStmt st body) n p

/-! ## Section 4: Perceus RC Heap Operational Semantics -/

/-- Heap cell storing an immutable record payload and its exact reference count. -/
structure Cell where
  payload : Record
  rc      : Nat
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

def emptyHeap : Heap :=
  { slots := fun _ => .unalloc, nextAddr := 0, liveCount := 0 }

/-- Functional heap slot update. -/
def slotUpdate (slots : Addr → Slot) (a : Addr) (s : Slot) : Addr → Slot :=
  fun b => if b == a then s else slots b

/-- Count of `alive` slots strictly below `bound`. -/
def countAlive (slots : Addr → Slot) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      (match slots n with | .alive _ => 1 | _ => 0) + countAlive slots n

/-- Explicit runtime error tags for memory safety and aliasing verification. -/
inductive RuntimeErr where
  | unboundVar
  | useAfterFree
  | doubleFree
  | zeroRcCorruption
  deriving DecidableEq, Repr

/-- Execution outcome distinguishing clean success from memory errors. -/
inductive Outcome (α : Type) where
  | ok (val : α)
  | err (e : RuntimeErr)
  deriving DecidableEq, Repr

/-- Full Perceus RC runtime state with instrumentation counters. -/
structure RcState where
  heap      : Heap
  env       : List (Var × Addr)
  trace     : List (Tag × Val)
  rcChecks  : Nat
  cowCopies : Nat
  reuseHits : Nat
  allocs    : Nat
  frees     : Nat

def initRcState : RcState :=
  { heap := emptyHeap
    env := []
    trace := []
    rcChecks := 0
    cowCopies := 0
    reuseHits := 0
    allocs := 0
    frees := 0 }

/-- Perceus RC single-instruction semantics:
    - `updateField` and `resetReuse` perform in-place reuse when `rc == 1`, else COW copy.
    - `updateInPlaceStatic` elides the dynamic `rc == 1` check (sound under static uniqueness). -/
def evalRcInstr (s : RcState) : Instr → Outcome RcState
  | .alloc dst rec =>
      let a := s.heap.nextAddr
      let c : Cell := { payload := rec, rc := 1 }
      let h' : Heap :=
        { slots := slotUpdate s.heap.slots a (.alive c)
          nextAddr := a + 1
          liveCount := s.heap.liveCount + 1 }
      .ok { s with
            heap := h'
            env := alistInsert s.env dst a
            allocs := s.allocs + 1 }
  | .clone src dst =>
      match alistLookup s.env src with
      | none => .err .unboundVar
      | some a =>
          match s.heap.slots a with
          | .unalloc => .err .useAfterFree
          | .freed => .err .useAfterFree
          | .alive c =>
              if c.rc == 0 then .err .zeroRcCorruption
              else
                let c' : Cell := { c with rc := c.rc + 1 }
                let h' : Heap := { s.heap with slots := slotUpdate s.heap.slots a (.alive c') }
                .ok { s with heap := h', env := alistInsert s.env dst a }
  | .readField src idx =>
      match alistLookup s.env src with
      | none => .err .unboundVar
      | some a =>
          match s.heap.slots a with
          | .unalloc => .err .useAfterFree
          | .freed => .err .useAfterFree
          | .alive c =>
              .ok { s with trace := s.trace ++ [(c.payload.tag, getField c.payload idx)] }
  | .updateField src dst idx v =>
      match alistLookup s.env src with
      | none => .err .unboundVar
      | some a =>
          match s.heap.slots a with
          | .unalloc => .err .useAfterFree
          | .freed => .err .useAfterFree
          | .alive c =>
              let env1 := alistRemove s.env src
              let rec' := setField c.payload idx v
              if c.rc == 0 then .err .zeroRcCorruption
              else if c.rc == 1 then
                -- Perceus in-place reuse fast path (zero allocations, zero COW copies)
                let h' : Heap :=
                  { s.heap with slots := slotUpdate s.heap.slots a (.alive { payload := rec', rc := 1 }) }
                .ok { s with
                      heap := h'
                      env := alistInsert env1 dst a
                      rcChecks := s.rcChecks + 1
                      reuseHits := s.reuseHits + 1 }
              else
                -- Shared value (`rc > 1`): decrement old cell, allocate COW copy with `rc = 1`
                let aNew := s.heap.nextAddr
                let slots1 := slotUpdate s.heap.slots a (.alive { c with rc := c.rc - 1 })
                let slots2 := slotUpdate slots1 aNew (.alive { payload := rec', rc := 1 })
                let h' : Heap :=
                  { slots := slots2
                    nextAddr := aNew + 1
                    liveCount := s.heap.liveCount + 1 }
                .ok { s with
                      heap := h'
                      env := alistInsert env1 dst aNew
                      rcChecks := s.rcChecks + 1
                      cowCopies := s.cowCopies + 1
                      allocs := s.allocs + 1 }
  | .updateInPlaceStatic x idx v =>
      match alistLookup s.env x with
      | none => .err .unboundVar
      | some a =>
          match s.heap.slots a with
          | .unalloc => .err .useAfterFree
          | .freed => .err .useAfterFree
          | .alive c =>
              -- Statically unique: NO dynamic `rc == 1` check!
              let rec' := setField c.payload idx v
              let h' : Heap :=
                { s.heap with slots := slotUpdate s.heap.slots a (.alive { c with payload := rec' }) }
              .ok { s with
                    heap := h'
                    reuseHits := s.reuseHits + 1 }
  | .resetReuse src dst newTag newF0 newF1 =>
      match alistLookup s.env src with
      | none => .err .unboundVar
      | some a =>
          match s.heap.slots a with
          | .unalloc => .err .useAfterFree
          | .freed => .err .useAfterFree
          | .alive c =>
              let env1 := alistRemove s.env src
              let rec' : Record :=
                { tag := newTag, f0 := newF0, f1 := newF1, sizeClass := c.payload.sizeClass }
              if c.rc == 0 then .err .zeroRcCorruption
              else if c.rc == 1 then
                -- Perceus FIP in-place reuse
                let h' : Heap :=
                  { s.heap with slots := slotUpdate s.heap.slots a (.alive { payload := rec', rc := 1 }) }
                .ok { s with
                      heap := h'
                      env := alistInsert env1 dst a
                      rcChecks := s.rcChecks + 1
                      reuseHits := s.reuseHits + 1 }
              else
                -- Shared value (`rc > 1`): decrement old cell, allocate fresh cell
                let aNew := s.heap.nextAddr
                let slots1 := slotUpdate s.heap.slots a (.alive { c with rc := c.rc - 1 })
                let slots2 := slotUpdate slots1 aNew (.alive { payload := rec', rc := 1 })
                let h' : Heap :=
                  { slots := slots2
                    nextAddr := aNew + 1
                    liveCount := s.heap.liveCount + 1 }
                .ok { s with
                      heap := h'
                      env := alistInsert env1 dst aNew
                      rcChecks := s.rcChecks + 1
                      cowCopies := s.cowCopies + 1
                      allocs := s.allocs + 1 }
  | .drop src =>
      match alistLookup s.env src with
      | none => .err .unboundVar
      | some a =>
          match s.heap.slots a with
          | .unalloc => .err .useAfterFree
          | .freed => .err .doubleFree
          | .alive c =>
              let env1 := alistRemove s.env src
              if c.rc == 0 then .err .zeroRcCorruption
              else if c.rc == 1 then
                let h' : Heap :=
                  { s.heap with
                    slots := slotUpdate s.heap.slots a .freed
                    liveCount := s.heap.liveCount - 1 }
                .ok { s with
                      heap := h'
                      env := env1
                      rcChecks := s.rcChecks + 1
                      frees := s.frees + 1 }
              else
                let h' : Heap :=
                  { s.heap with slots := slotUpdate s.heap.slots a (.alive { c with rc := c.rc - 1 }) }
                .ok { s with
                      heap := h'
                      env := env1
                      rcChecks := s.rcChecks + 1 }

/-- Structurally recursive loop combinator for RC evaluation (enables `rfl` reduction). -/
def repeatRc (step : RcState → Outcome RcState) : Nat → RcState → Outcome RcState
  | 0, s => .ok s
  | n + 1, s =>
      match step s with
      | .err e => .err e
      | .ok s1 => repeatRc step n s1

/-- Perceus RC statement evaluator (structurally recursive on `Stmt`). -/
def evalRcStmt (s : RcState) : Stmt → Outcome RcState
  | .instr i => evalRcInstr s i
  | .seq s1 s2 =>
      match evalRcStmt s s1 with
      | .err e => .err e
      | .ok s1' => evalRcStmt s1' s2
  | .branch cond t e =>
      if cond then evalRcStmt s t else evalRcStmt s e
  | .repeatN n body => repeatRc (fun st => evalRcStmt st body) n s

/-! ## Section 5: Heap Invariants, Refinement Relation & Static Uniqueness Checker -/

/-- Decode a variable's pure immutable value from the RC heap. -/
def decodeVar (h : Heap) (env : List (Var × Addr)) (x : Var) : Option Record :=
  match alistLookup env x with
  | none => none
  | some a =>
      match h.slots a with
      | .alive c => some c.payload
      | _ => none

/-- Exact heap well-formedness and RC accounting invariant. -/
structure HeapInv (h : Heap) (env : List (Var × Addr)) : Prop where
  noDup        : NoDupKeys env
  unallocAbove : ∀ a, a ≥ h.nextAddr → h.slots a = .unalloc
  envAlive     : ∀ x a, alistLookup env x = some a → ∃ c, h.slots a = .alive c ∧ a < h.nextAddr
  exactRc      : ∀ a c, h.slots a = .alive c → c.rc = countAddr env a ∧ c.rc ≥ 1
  liveCountEq  : h.liveCount = countAlive h.slots h.nextAddr

/-- Observational purity & heap-to-pure bisimulation invariant. -/
structure StateRefines (s : RcState) (p : PureState) : Prop where
  inv          : HeapInv s.heap s.env
  traceEq      : s.trace = p.trace
  envRefine    : ∀ x, decodeVar s.heap s.env x = alistLookup p.env x
  allocBalance : s.heap.liveCount + s.frees = s.allocs

/-- Static ownership mode: `.unique` guarantees `rc = 1` (zero aliasing); `.shared` is read-only/COW. -/
inductive Ownership where
  | unique
  | shared
  deriving DecidableEq, Repr

abbrev StaticCtx := List (Var × Ownership)

/-- Soundness relation tying static ownership context `Γ` to runtime environment `env`. -/
structure CtxSound (Γ : StaticCtx) (env : List (Var × Addr)) : Prop where
  domEq : ∀ x, (alistLookup Γ x).isSome = (alistLookup env x).isSome
  uniqueExact : ∀ x a,
    alistLookup Γ x = some .unique →
    alistLookup env x = some a →
    countAddr env a = 1

/-- Executable static uniqueness & zero-aliasing checker for single instructions. -/
def checkInstr (Γ : StaticCtx) : Instr → Option StaticCtx
  | .alloc dst _ =>
      match alistLookup Γ dst with
      | none => some (alistInsert Γ dst .unique)
      | some _ => none
  | .clone src dst =>
      match alistLookup Γ src, alistLookup Γ dst with
      | some _, none =>
          let Γ1 := alistInsert Γ src .shared
          some (alistInsert Γ1 dst .shared)
      | _, _ => none
  | .readField src _ =>
      match alistLookup Γ src with
      | some _ => some Γ
      | none => none
  | .updateField src dst _ _ =>
      match alistLookup Γ src with
      | none => none
      | some _ =>
          let Γ1 := alistRemove Γ src
          match alistLookup Γ1 dst with
          | none => some (alistInsert Γ1 dst .unique)
          | some _ => none
  | .updateInPlaceStatic x _ _ =>
      match alistLookup Γ x with
      | some .unique => some Γ
      | _ => none
  | .resetReuse src dst _ _ _ =>
      match alistLookup Γ src with
      | none => none
      | some _ =>
          let Γ1 := alistRemove Γ src
          match alistLookup Γ1 dst with
          | none => some (alistInsert Γ1 dst .unique)
          | some _ => none
  | .drop src =>
      match alistLookup Γ src with
      | some _ => some (alistRemove Γ src)
      | none => none

/-- Executable static uniqueness & zero-aliasing checker for structured statements. -/
def checkStmt (Γ : StaticCtx) : Stmt → Option StaticCtx
  | .instr i => checkInstr Γ i
  | .seq s1 s2 =>
      match checkStmt Γ s1 with
      | none => none
      | some Γ1 => checkStmt Γ1 s2
  | .branch _ t e =>
      match checkStmt Γ t, checkStmt Γ e with
      | some Γt, some Γe => if Γt == Γe then some Γt else none
      | _, _ => none
  | .repeatN _ body =>
      match checkStmt Γ body with
      | some Γ' => if Γ' == Γ then some Γ else none
      | none => none

/-- Predicate for statements in the strict zero-aliasing subset (no `clone`). -/
def isZeroAliasStmt : Stmt → Bool
  | .instr (.clone _ _) => false
  | .instr _ => true
  | .seq s1 s2 => isZeroAliasStmt s1 && isZeroAliasStmt s2
  | .branch _ t e => isZeroAliasStmt t && isZeroAliasStmt e
  | .repeatN _ body => isZeroAliasStmt body

/-- Predicate asserting every variable in `Γ` is statically `.unique`. -/
def AllUniqueCtx (Γ : StaticCtx) : Prop :=
  ∀ x o, alistLookup Γ x = some o → o = .unique

/-! ## Section 6: Heap Slot & Live-Count Helper Lemmas -/

theorem slotUpdate_eq (slots : Addr → Slot) (a : Addr) (v : Slot) :
    slotUpdate slots a v a = v := by
  simp [slotUpdate]

theorem slotUpdate_ne (slots : Addr → Slot) {a b : Addr} (v : Slot) (hne : b ≠ a) :
    slotUpdate slots a v b = slots b := by
  have hba : (b == a) = false := beq_false_of_ne hne
  simp [slotUpdate, hba]

theorem countAlive_congr_slotUpdate (slots : Addr → Slot) (a : Addr) (v : Slot) :
    ∀ m : Nat, m ≤ a → countAlive (slotUpdate slots a v) m = countAlive slots m := by
  intro m hm
  induction m with
  | zero => rfl
  | succ m' ih =>
      simp only [countAlive]
      have hne : m' ≠ a := by omega
      rw [slotUpdate_ne slots v hne, ih (by omega)]

/-- Theorem 7 (In-Place Overwrite Preserves Live Count):
    Replacing an `alive` slot at `a < n` with another `alive` cell leaves `countAlive` unchanged. -/
theorem countAlive_update_alive_to_alive (slots : Addr → Slot) (n : Nat) (a : Addr) (c c' : Cell)
    (hlt : a < n) (halive : slots a = .alive c) :
    countAlive (slotUpdate slots a (.alive c')) n = countAlive slots n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero a hlt)
  | succ k ih =>
      simp only [countAlive]
      by_cases hka : k = a
      · subst hka
        rw [slotUpdate_eq, halive, countAlive_congr_slotUpdate slots k (.alive c') k (Nat.le_refl k)]
      · rw [slotUpdate_ne slots (.alive c') hka,
            ih (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (Ne.symm hka))]

/-- Theorem 8 (Freeing an Alive Cell Decrements Live Count by 1):
    Replacing an `alive` slot at `a < n` with `freed` reduces `countAlive` by exactly `1`. -/
theorem countAlive_update_alive_to_freed (slots : Addr → Slot) (n : Nat) (a : Addr) (c : Cell)
    (hlt : a < n) (halive : slots a = .alive c) :
    countAlive (slotUpdate slots a .freed) n + 1 = countAlive slots n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero a hlt)
  | succ k ih =>
      simp only [countAlive]
      by_cases hka : k = a
      · subst hka
        rw [slotUpdate_eq, halive, countAlive_congr_slotUpdate slots k .freed k (Nat.le_refl k)]
        simp only
        omega
      · rw [slotUpdate_ne slots .freed hka]
        have hrec := ih (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (Ne.symm hka))
        omega

/-- Theorem 9 (Fresh Allocation Increments Live Count by 1):
    Writing a new `alive` cell at `nextAddr` increments `countAlive` at `nextAddr + 1` by `1`. -/
theorem countAlive_alloc_fresh (slots : Addr → Slot) (n : Nat) (c : Cell) :
    countAlive (slotUpdate slots n (.alive c)) (n + 1) = countAlive slots n + 1 := by
  simp only [countAlive, slotUpdate_eq]
  rw [countAlive_congr_slotUpdate slots n (.alive c) n (Nat.le_refl n)]
  omega

/-- Theorem 10 (Empty Environment Implies Zero Live Objects):
    Under `HeapInv`, if `env = []` then `h.liveCount = 0`. -/
theorem heapInv_empty_env_liveCount_zero (h : Heap) (hinv : HeapInv h []) :
    h.liveCount = 0 := by
  rw [hinv.liveCountEq]
  have hnoAlive : ∀ n, countAlive h.slots n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
        simp only [countAlive, ih]
        cases hsk : h.slots k with
        | unalloc => rfl
        | freed => rfl
        | alive c =>
            have hrc := (hinv.exactRc k c hsk).2
            have hrc0 := (hinv.exactRc k c hsk).1
            simp [countAddr] at hrc0
            omega
  exact hnoAlive h.nextAddr

/-- Theorem 11 (Frame Invariance of `rc == 1` In-Place Mutation):
    In a well-formed heap, mutating the payload of a cell `a` with `rc == 1` owned by `x`
    leaves `decodeVar` of every other variable `y ≠ x` completely unchanged (zero aliasing hazard). -/
theorem rc_one_update_frame_invariance (h : Heap) (env : List (Var × Addr))
    (hinv : HeapInv h env) (x y : Var) (a : Addr) (c : Cell) (rec' : Record)
    (hlook : alistLookup env x = some a)
    (hslot : h.slots a = .alive c)
    (hrc1 : c.rc = 1)
    (hne : y ≠ x) :
    let h' : Heap := { h with slots := slotUpdate h.slots a (.alive { c with payload := rec' }) }
    decodeVar h' env y = decodeVar h env y := by
  intro h'
  have hcnt1 : countAddr env a = 1 := by
    have h := (hinv.exactRc a c hslot).1
    omega
  have hnoAlias : alistLookup env y ≠ some a :=
    unique_rc_implies_no_alias env x y a hinv.noDup hlook hcnt1 hne
  simp only [decodeVar, h']
  cases hy : alistLookup env y with
  | none => rfl
  | some b =>
      dsimp only
      have hba : b ≠ a := by
        intro heq
        subst heq
        exact hnoAlias hy
      rw [slotUpdate_ne h.slots _ hba]

/-- Constructive helper: if every live binding in `e` has address `< bound`, then `countAddr e bound = 0`. -/
theorem countAddr_zero_of_all_lt (bound : Addr) :
    ∀ e : List (Var × Addr), NoDupKeys e →
      (∀ x a, alistLookup e x = some a → a < bound) →
      countAddr e bound = 0 := by
  intro e hnd hlt
  induction hnd with
  | nil => rfl
  | @cons k a' rest hnone _ ih =>
      have hk : a' < bound := hlt k a' (by simp [alistLookup])
      have hba : (a' == bound) = false := beq_false_of_ne (Nat.ne_of_lt hk)
      have hrest : ∀ x a, alistLookup rest x = some a → a < bound := by
        intro x a hx
        have hkx : k ≠ x := by
          intro heq; subst heq; rw [hnone] at hx; cases hx
        exact hlt x a (by simp [alistLookup, beq_false_of_ne hkx, hx])
      simp [countAddr, hba, ih hrest]

/-- Theorem 12 (Fresh Address Unbound in Environment):
    Under `HeapInv`, `countAddr env h.nextAddr = 0` and no variable points to `h.nextAddr`. -/
theorem heapInv_nextAddr_count_zero (h : Heap) (env : List (Var × Addr))
    (hinv : HeapInv h env) :
    countAddr env h.nextAddr = 0 :=
  countAddr_zero_of_all_lt h.nextAddr env hinv.noDup (fun x a hx => (hinv.envAlive x a hx).choose_spec.2)

/-- Helper: `domEq` transfers `none` between `Γ` and `env`. -/
theorem ctxSound_none_iff {Γ : StaticCtx} {env : List (Var × Addr)}
    (hcs : CtxSound Γ env) (x : Var) :
    alistLookup Γ x = none ↔ alistLookup env x = none := by
  have h := hcs.domEq x
  cases h1 : alistLookup Γ x <;> cases h2 : alistLookup env x <;> simp [h1, h2] at h ⊢

/-- Helper: `domEq` transfers `some` existence between `Γ` and `env`. -/
theorem ctxSound_some_of_gamma {Γ : StaticCtx} {env : List (Var × Addr)}
    (hcs : CtxSound Γ env) {x : Var} {o : Ownership} (hg : alistLookup Γ x = some o) :
    ∃ a, alistLookup env x = some a := by
  have h := hcs.domEq x
  rw [hg] at h
  cases he : alistLookup env x with
  | none => simp [he] at h
  | some a => exact ⟨a, rfl⟩

/-- Helper: `StateRefines` transfers `some` from `env` to `p.env`. -/
theorem refines_pure_some_of_rc {s : RcState} {p : PureState}
    (href : StateRefines s p) {x : Var} {a : Addr} {c : Cell}
    (hlook : alistLookup s.env x = some a) (hslot : s.heap.slots a = .alive c) :
    alistLookup p.env x = some c.payload := by
  have h := href.envRefine x
  simp only [decodeVar, hlook, hslot] at h
  exact h.symm

/-! ## Section 7: Per-Instruction Preservation, Purity & Uniqueness Theorems -/

/-- Theorem 13 (`alloc` Preservation & Observational Purity):
    Allocating a fresh variable produces a unique `rc = 1` cell, preserves `StateRefines`
    and `CtxSound`, and agrees with pure value semantics. -/
theorem step_alloc_refines (s : RcState) (p : PureState) (Γ Γ' : StaticCtx)
    (dst : Var) (rec : Record)
    (hchk : checkInstr Γ (.alloc dst rec) = some Γ')
    (href : StateRefines s p) (hcs : CtxSound Γ s.env) :
    ∃ s' p',
      evalRcInstr s (.alloc dst rec) = .ok s' ∧
      evalPureInstr p (.alloc dst rec) = some p' ∧
      StateRefines s' p' ∧ CtxSound Γ' s'.env := by
  simp only [checkInstr] at hchk
  cases hgd : alistLookup Γ dst with
  | some _ => simp [hgd] at hchk
  | none =>
      simp only [hgd, Option.some.injEq] at hchk
      subst hchk
      have hed : alistLookup s.env dst = none := (ctxSound_none_iff hcs dst).mp hgd
      have hcnt0 : countAddr s.env s.heap.nextAddr = 0 :=
        heapInv_nextAddr_count_zero s.heap s.env href.inv
      let h' : Heap :=
        { slots := slotUpdate s.heap.slots s.heap.nextAddr (.alive { payload := rec, rc := 1 })
          nextAddr := s.heap.nextAddr + 1
          liveCount := s.heap.liveCount + 1 }
      let s' : RcState := { s with heap := h', env := alistInsert s.env dst s.heap.nextAddr, allocs := s.allocs + 1 }
      let p' : PureState := { p with env := alistInsert p.env dst rec }
      refine ⟨s', p', rfl, rfl, ?_, ?_⟩
      · refine ⟨?_, href.traceEq, ?_, ?_⟩
        · refine ⟨noDupKeys_insert s.env dst s.heap.nextAddr href.inv.noDup, ?_, ?_, ?_, ?_⟩
          · intro a ha
            simp only [s', h'] at ha ⊢
            have han : a ≠ s.heap.nextAddr := Nat.ne_of_gt (Nat.lt_of_succ_le ha)
            rw [slotUpdate_ne _ _ han]
            exact href.inv.unallocAbove a (Nat.le_of_succ_le ha)
          · intro x a hx
            dsimp only [s', h'] at hx ⊢
            by_cases hxd : x = dst
            · subst x
              rw [alistLookup_insert_eq] at hx
              injection hx with ha; subst ha
              exact ⟨⟨rec, 1⟩, slotUpdate_eq _ _ _, Nat.lt_succ_self _⟩
            · rw [alistLookup_insert_ne _ _ hxd] at hx
              rcases href.inv.envAlive x a hx with ⟨c, hsc, hlt⟩
              exact ⟨c, by rw [slotUpdate_ne _ _ (Nat.ne_of_lt hlt)]; exact hsc, Nat.lt_succ_of_lt hlt⟩
          · intro a c hsc
            dsimp only [s', h'] at hsc ⊢
            by_cases han : a = s.heap.nextAddr
            · subst han
              rw [slotUpdate_eq] at hsc
              injection hsc with hc; subst hc
              rw [countAddr_insert_fresh s.env dst s.heap.nextAddr s.heap.nextAddr hed]
              simp [hcnt0]
            · rw [slotUpdate_ne _ _ han] at hsc
              have hrc := href.inv.exactRc a c hsc
              rw [countAddr_insert_fresh s.env dst s.heap.nextAddr a hed]
              have hne : (s.heap.nextAddr == a) = false := beq_false_of_ne (Ne.symm han)
              simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              exact hrc
          · dsimp only [s', h']
            rw [countAlive_alloc_fresh, href.inv.liveCountEq]
        · intro x
          dsimp only [s', h', p']
          by_cases hxd : x = dst
          · subst x
            simp [decodeVar, alistLookup_insert_eq, slotUpdate_eq]
          · simp only [decodeVar, alistLookup_insert_ne _ _ hxd]
            cases hx : alistLookup s.env x with
            | none =>
                dsimp only
                have hr := href.envRefine x
                simp [decodeVar, hx] at hr
                exact hr
            | some a =>
                dsimp only
                rcases href.inv.envAlive x a hx with ⟨c, hsc, hlt⟩
                rw [slotUpdate_ne _ _ (Nat.ne_of_lt hlt)]
                have hr := href.envRefine x
                simp [decodeVar, hx, hsc] at hr
                simp [hsc, hr]
        · simp only [s', h']; have hb := href.allocBalance; omega
      · refine ⟨?_, ?_⟩
        · intro x
          dsimp only [s']
          by_cases hxd : x = dst
          · subst x; simp [alistLookup_insert_eq]
          · simp [alistLookup_insert_ne _ _ hxd, hcs.domEq x]
        · intro x a hgx hex
          dsimp only [s'] at hex
          by_cases hxd : x = dst
          · subst x
            rw [alistLookup_insert_eq] at hex
            injection hex with ha; subst ha
            rw [countAddr_insert_fresh s.env dst s.heap.nextAddr s.heap.nextAddr hed]
            simp [hcnt0]
          · rw [alistLookup_insert_ne _ _ hxd] at hgx hex
            have h1 := hcs.uniqueExact x a hgx hex
            rcases href.inv.envAlive x a hex with ⟨_, _, hlt⟩
            rw [countAddr_insert_fresh s.env dst s.heap.nextAddr a hed]
            have hne : (s.heap.nextAddr == a) = false := beq_false_of_ne (Nat.ne_of_gt hlt)
            simp [hne, h1]

/-- Theorem 14 (`clone` Preservation & Observational Purity):
    Cloning a variable increments `rc` and demotes both `src` and `dst` to `.shared`,
    preserving exact RC accounting and pure value equivalence. -/
theorem step_clone_refines (s : RcState) (p : PureState) (Γ Γ' : StaticCtx)
    (src dst : Var)
    (hchk : checkInstr Γ (.clone src dst) = some Γ')
    (href : StateRefines s p) (hcs : CtxSound Γ s.env) :
    ∃ s' p',
      evalRcInstr s (.clone src dst) = .ok s' ∧
      evalPureInstr p (.clone src dst) = some p' ∧
      StateRefines s' p' ∧ CtxSound Γ' s'.env := by
  simp only [checkInstr] at hchk
  cases hgs : alistLookup Γ src with
  | none => simp [hgs] at hchk
  | some os =>
      cases hgd : alistLookup Γ dst with
      | some _ => simp [hgs, hgd] at hchk
      | none =>
          simp only [hgs, hgd, Option.some.injEq] at hchk
          subst hchk
          rcases ctxSound_some_of_gamma hcs hgs with ⟨a, has⟩
          have hed : alistLookup s.env dst = none := (ctxSound_none_iff hcs dst).mp hgd
          rcases href.inv.envAlive src a has with ⟨c, hsa, hlt⟩
          have hrc := href.inv.exactRc a c hsa
          have hrcNe0 : (c.rc == 0) = false := beq_false_of_ne (by omega)
          have hpSrc : alistLookup p.env src = some c.payload :=
            refines_pure_some_of_rc href has hsa
          let h' : Heap := { s.heap with slots := slotUpdate s.heap.slots a (.alive { c with rc := c.rc + 1 }) }
          let s' : RcState := { s with heap := h', env := alistInsert s.env dst a }
          let p' : PureState := { p with env := alistInsert p.env dst c.payload }
          refine ⟨s', p', ?_, ?_, ?_, ?_⟩
          · simp [evalRcInstr, has, hsa, hrcNe0, s', h']
          · simp [evalPureInstr, hpSrc, p']
          · refine ⟨?_, href.traceEq, ?_, href.allocBalance⟩
            · refine ⟨noDupKeys_insert s.env dst a href.inv.noDup, ?_, ?_, ?_, ?_⟩
              · intro b hb
                simp only [s', h'] at hb ⊢
                have hba : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hb)
                rw [slotUpdate_ne _ _ hba]
                exact href.inv.unallocAbove b hb
              · intro x b hx
                dsimp only [s', h'] at hx ⊢
                by_cases hxd : x = dst
                · subst x
                  rw [alistLookup_insert_eq] at hx
                  injection hx with hb; subst hb
                  exact ⟨{ c with rc := c.rc + 1 }, slotUpdate_eq _ _ _, hlt⟩
                · rw [alistLookup_insert_ne _ _ hxd] at hx
                  rcases href.inv.envAlive x b hx with ⟨cb, hsb, hltb⟩
                  by_cases hba : b = a
                  · subst hba
                    exact ⟨{ c with rc := c.rc + 1 }, slotUpdate_eq _ _ _, hlt⟩
                  · exact ⟨cb, by rw [slotUpdate_ne _ _ hba]; exact hsb, hltb⟩
              · intro b cb hsb
                dsimp only [s', h'] at hsb ⊢
                by_cases hba : b = a
                · subst b
                  rw [slotUpdate_eq] at hsb
                  injection hsb with hcb; subst hcb
                  rw [countAddr_insert_fresh s.env dst a a hed]
                  simp [hrc.1]
                  omega
                · rw [slotUpdate_ne _ _ hba] at hsb
                  have hrcb := href.inv.exactRc b cb hsb
                  rw [countAddr_insert_fresh s.env dst a b hed]
                  have hab : (a == b) = false := beq_false_of_ne (Ne.symm hba)
                  simp only [hab, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                  exact hrcb
              · dsimp only [s', h']
                rw [countAlive_update_alive_to_alive s.heap.slots s.heap.nextAddr a c _ hlt hsa]
                exact href.inv.liveCountEq
            · intro x
              dsimp only [s', h', p']
              by_cases hxd : x = dst
              · subst x
                simp [decodeVar, alistLookup_insert_eq, slotUpdate_eq]
              · simp only [decodeVar, alistLookup_insert_ne _ _ hxd]
                cases hx : alistLookup s.env x with
                | none =>
                    dsimp only
                    have hr := href.envRefine x
                    simp [decodeVar, hx] at hr
                    exact hr
                | some b =>
                    dsimp only
                    have hr := href.envRefine x
                    simp only [decodeVar, hx] at hr
                    by_cases hba : b = a
                    · subst hba
                      rw [slotUpdate_eq]
                      rw [hsa] at hr
                      exact hr
                    · rw [slotUpdate_ne _ _ hba]
                      exact hr
          · refine ⟨?_, ?_⟩
            · intro x
              dsimp only [s']
              by_cases hxd : x = dst
              · subst x; simp [alistLookup_insert_eq]
              · rw [alistLookup_insert_ne _ _ hxd, alistLookup_insert_ne _ _ hxd]
                by_cases hxs : x = src
                · subst x; simp [alistLookup_insert_eq, has]
                · rw [alistLookup_insert_ne _ _ hxs]
                  exact hcs.domEq x
            · intro x b hgx hex
              dsimp only [s'] at hex
              by_cases hxd : x = dst
              · subst x; simp [alistLookup_insert_eq] at hgx
              · rw [alistLookup_insert_ne _ _ hxd] at hgx hex
                by_cases hxs : x = src
                · subst x; simp [alistLookup_insert_eq] at hgx
                · rw [alistLookup_insert_ne _ _ hxs] at hgx
                  have h1 := hcs.uniqueExact x b hgx hex
                  have hba : b ≠ a := by
                    intro heq; subst heq
                    have hno := unique_rc_implies_no_alias s.env x src b href.inv.noDup hex h1 (Ne.symm hxs)
                    exact hno has
                  rw [countAddr_insert_fresh s.env dst a b hed]
                  have hab : (a == b) = false := beq_false_of_ne (Ne.symm hba)
                  simp [hab, h1]

/-- Theorem 15 (`readField` Preservation & Observational Purity):
    Reading a field appends the exact same `(tag, fieldVal)` observation to both RC and pure traces. -/
theorem step_readField_refines (s : RcState) (p : PureState) (Γ Γ' : StaticCtx)
    (src : Var) (idx : Nat)
    (hchk : checkInstr Γ (.readField src idx) = some Γ')
    (href : StateRefines s p) (hcs : CtxSound Γ s.env) :
    ∃ s' p',
      evalRcInstr s (.readField src idx) = .ok s' ∧
      evalPureInstr p (.readField src idx) = some p' ∧
      StateRefines s' p' ∧ CtxSound Γ' s'.env := by
  simp only [checkInstr] at hchk
  cases hgs : alistLookup Γ src with
  | none => simp [hgs] at hchk
  | some os =>
      simp only [hgs, Option.some.injEq] at hchk
      subst hchk
      rcases ctxSound_some_of_gamma hcs hgs with ⟨a, has⟩
      rcases href.inv.envAlive src a has with ⟨c, hsa, _⟩
      have hpSrc : alistLookup p.env src = some c.payload :=
        refines_pure_some_of_rc href has hsa
      let s' : RcState := { s with trace := s.trace ++ [(c.payload.tag, getField c.payload idx)] }
      let p' : PureState := { p with trace := p.trace ++ [(c.payload.tag, getField c.payload idx)] }
      refine ⟨s', p', ?_, ?_, ?_, hcs⟩
      · simp [evalRcInstr, has, hsa, s']
      · simp [evalPureInstr, hpSrc, p']
      · refine ⟨href.inv, ?_, href.envRefine, href.allocBalance⟩
        simp [s', p', href.traceEq]

/-- Theorem 16 (`updateInPlaceStatic` Preservation, Purity & Zero-RC-Check Elision):
    On a statically `.unique` variable, `updateInPlaceStatic` executes in-place with
    ZERO dynamic RC checks, ZERO allocations, ZERO COW copies, and preserves observational purity. -/
theorem step_updateInPlaceStatic_refines (s : RcState) (p : PureState) (Γ Γ' : StaticCtx)
    (x : Var) (idx : Nat) (v : Val)
    (hchk : checkInstr Γ (.updateInPlaceStatic x idx v) = some Γ')
    (href : StateRefines s p) (hcs : CtxSound Γ s.env) :
    ∃ s' p',
      evalRcInstr s (.updateInPlaceStatic x idx v) = .ok s' ∧
      evalPureInstr p (.updateInPlaceStatic x idx v) = some p' ∧
      StateRefines s' p' ∧ CtxSound Γ' s'.env ∧
      s'.rcChecks = s.rcChecks ∧ s'.cowCopies = s.cowCopies ∧
      s'.allocs = s.allocs ∧ s'.reuseHits = s.reuseHits + 1 := by
  simp only [checkInstr] at hchk
  cases hgx : alistLookup Γ x with
  | none => simp [hgx] at hchk
  | some ox =>
      cases ox with
      | shared => simp [hgx] at hchk
      | unique =>
          simp only [hgx, Option.some.injEq] at hchk
          subst hchk
          rcases ctxSound_some_of_gamma hcs hgx with ⟨a, hax⟩
          rcases href.inv.envAlive x a hax with ⟨c, hsa, hlt⟩
          have hcnt1 : countAddr s.env a = 1 := hcs.uniqueExact x a hgx hax
          have hrc1 : c.rc = 1 := by
            have h := (href.inv.exactRc a c hsa).1
            omega
          have hpSrc : alistLookup p.env x = some c.payload :=
            refines_pure_some_of_rc href hax hsa
          let h' : Heap :=
            { s.heap with slots := slotUpdate s.heap.slots a (.alive { c with payload := setField c.payload idx v }) }
          let s' : RcState := { s with heap := h', reuseHits := s.reuseHits + 1 }
          let p' : PureState := { p with env := alistInsert p.env x (setField c.payload idx v) }
          refine ⟨s', p', ?_, ?_, ?_, hcs, rfl, rfl, rfl, rfl⟩
          · simp [evalRcInstr, hax, hsa, s', h']
          · simp [evalPureInstr, hpSrc, p']
          · refine ⟨?_, href.traceEq, ?_, href.allocBalance⟩
            · refine ⟨href.inv.noDup, ?_, ?_, ?_, ?_⟩
              · intro b hb
                simp only [s', h'] at hb ⊢
                have hba : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hb)
                rw [slotUpdate_ne _ _ hba]
                exact href.inv.unallocAbove b hb
              · intro y b hy
                dsimp only [s', h'] at hy ⊢
                rcases href.inv.envAlive y b hy with ⟨cb, hsb, hltb⟩
                by_cases hba : b = a
                · subst hba
                  exact ⟨{ c with payload := setField c.payload idx v }, slotUpdate_eq _ _ _, hlt⟩
                · exact ⟨cb, by rw [slotUpdate_ne _ _ hba]; exact hsb, hltb⟩
              · intro b cb hsb
                dsimp only [s', h'] at hsb ⊢
                by_cases hba : b = a
                · subst b
                  rw [slotUpdate_eq] at hsb
                  injection hsb with hcb; subst hcb
                  exact href.inv.exactRc a c hsa
                · rw [slotUpdate_ne _ _ hba] at hsb
                  exact href.inv.exactRc b cb hsb
              · dsimp only [s', h']
                rw [countAlive_update_alive_to_alive s.heap.slots s.heap.nextAddr a c _ hlt hsa]
                exact href.inv.liveCountEq
            · intro y
              dsimp only [s', h', p']
              by_cases hyx : y = x
              · subst y
                simp [decodeVar, hax, slotUpdate_eq, alistLookup_insert_eq]
              · rw [alistLookup_insert_ne _ _ hyx]
                rw [rc_one_update_frame_invariance s.heap s.env href.inv x y a c
                      (setField c.payload idx v) hax hsa hrc1 hyx]
                exact href.envRefine y

/-- Shared helper lemma for `updateField` and `resetReuse` (both follow the exact same
    Perceus `rc == 1` in-place reuse vs. `rc > 1` COW copy discipline). -/
private theorem perceus_consume_rebuild_refines
    (s : RcState) (p : PureState) (Γ : StaticCtx)
    (src dst : Var) (a : Addr) (c : Cell) (rec' : Record)
    (hsrcEnv : alistLookup s.env src = some a)
    (hslot : s.heap.slots a = .alive c)
    (hdstFree : alistLookup (alistRemove Γ src) dst = none)
    (href : StateRefines s p) (hcs : CtxSound Γ s.env) :
    let env1 := alistRemove s.env src
    let Γ' := alistInsert (alistRemove Γ src) dst .unique
    let p' : PureState := { p with env := alistInsert (alistRemove p.env src) dst rec' }
    if c.rc == 1 then
      let h' : Heap := { s.heap with slots := slotUpdate s.heap.slots a (.alive { payload := rec', rc := 1 }) }
      let s' : RcState :=
        { s with heap := h', env := alistInsert env1 dst a,
                 rcChecks := s.rcChecks + 1, reuseHits := s.reuseHits + 1 }
      StateRefines s' p' ∧ CtxSound Γ' s'.env
    else
      let aNew := s.heap.nextAddr
      let slots1 := slotUpdate s.heap.slots a (.alive { c with rc := c.rc - 1 })
      let slots2 := slotUpdate slots1 aNew (.alive { payload := rec', rc := 1 })
      let h' : Heap := { slots := slots2, nextAddr := aNew + 1, liveCount := s.heap.liveCount + 1 }
      let s' : RcState :=
        { s with heap := h', env := alistInsert env1 dst aNew,
                 rcChecks := s.rcChecks + 1, cowCopies := s.cowCopies + 1, allocs := s.allocs + 1 }
      StateRefines s' p' ∧ CtxSound Γ' s'.env := by
  intro env1 Γ' p'
  rcases href.inv.envAlive src a hsrcEnv with ⟨c0, hsc0, hlt⟩
  rw [hslot] at hsc0; injection hsc0 with hc0; subst hc0
  have hrc := href.inv.exactRc a c hslot
  have hnd1 : NoDupKeys env1 := noDupKeys_remove s.env src href.inv.noDup
  have hdstEnv1 : alistLookup env1 dst = none := by
    by_cases hds : dst = src
    · subst hds; exact alistLookup_remove_eq s.env dst
    · rw [alistLookup_remove_ne Γ hds] at hdstFree
      rw [alistLookup_remove_ne s.env hds]
      exact (ctxSound_none_iff hcs dst).mp hdstFree
  have hcnt1_a : countAddr env1 a + 1 = countAddr s.env a :=
    countAddr_remove_eq s.env src a href.inv.noDup hsrcEnv
  by_cases hrc1 : c.rc = 1
  · -- Branch 1: `rc == 1` in-place reuse!
    simp only [hrc1, beq_self_eq_true, ↓reduceIte]
    have hcnt1_zero : countAddr env1 a = 0 := by omega
    refine ⟨⟨?_, href.traceEq, ?_, href.allocBalance⟩, ?_⟩
    · refine ⟨noDupKeys_insert env1 dst a hnd1, ?_, ?_, ?_, ?_⟩
      · intro b hb
        simp only at hb ⊢
        have hba : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hb)
        rw [slotUpdate_ne _ _ hba]
        exact href.inv.unallocAbove b hb
      · intro x b hx
        dsimp only at hx ⊢
        by_cases hxd : x = dst
        · subst x
          rw [alistLookup_insert_eq] at hx
          injection hx with hb; subst hb
          exact ⟨{ payload := rec', rc := 1 }, slotUpdate_eq _ _ _, hlt⟩
        · rw [alistLookup_insert_ne _ _ hxd] at hx
          have hxs : x ≠ src := by
            intro heq; subst heq; rw [alistLookup_remove_eq] at hx; cases hx
          rw [alistLookup_remove_ne s.env hxs] at hx
          rcases href.inv.envAlive x b hx with ⟨cb, hsb, hltb⟩
          have hba : b ≠ a := by
            intro heq; subst heq
            have hno := unique_rc_implies_no_alias s.env src x b href.inv.noDup hsrcEnv (by omega) hxs
            exact hno hx
          exact ⟨cb, by rw [slotUpdate_ne _ _ hba]; exact hsb, hltb⟩
      · intro b cb hsb
        dsimp only at hsb ⊢
        by_cases hba : b = a
        · subst b
          rw [slotUpdate_eq] at hsb
          injection hsb with hcb; subst hcb
          rw [countAddr_insert_fresh env1 dst a a hdstEnv1]
          simp [hcnt1_zero]
        · rw [slotUpdate_ne _ _ hba] at hsb
          have hrcb := href.inv.exactRc b cb hsb
          rw [countAddr_insert_fresh env1 dst a b hdstEnv1]
          have hab : (a == b) = false := beq_false_of_ne (Ne.symm hba)
          rw [countAddr_remove_ne s.env src href.inv.noDup hsrcEnv hba]
          simp only [hab, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact hrcb
      · dsimp only
        rw [countAlive_update_alive_to_alive s.heap.slots s.heap.nextAddr a c _ hlt hslot]
        exact href.inv.liveCountEq
    · intro x
      dsimp only [p']
      by_cases hxd : x = dst
      · subst x
        simp [decodeVar, alistLookup_insert_eq, slotUpdate_eq]
      · simp only [decodeVar, alistLookup_insert_ne _ _ hxd]
        by_cases hxs : x = src
        · subst x
          simp [env1, alistLookup_remove_eq]
        · simp only [env1, alistLookup_remove_ne _ hxs]
          have hfr := rc_one_update_frame_invariance s.heap s.env href.inv src x a c rec'
                        hsrcEnv hslot hrc1 hxs
          have hfr' : decodeVar { s.heap with slots := slotUpdate s.heap.slots a (.alive { payload := rec', rc := 1 }) } s.env x =
                      decodeVar s.heap s.env x := by
            have hceq : ({ c with payload := rec' } : Cell) = { payload := rec', rc := 1 } := by
              cases c; simp at hrc1 ⊢; exact hrc1
            simpa [hceq] using hfr
          simpa [decodeVar] using hfr'.trans (href.envRefine x)
    · refine ⟨?_, ?_⟩
      · intro x
        dsimp only [Γ', env1]
        by_cases hxd : x = dst
        · subst x; simp [alistLookup_insert_eq]
        · simp only [alistLookup_insert_ne _ _ hxd]
          by_cases hxs : x = src
          · subst x; simp [alistLookup_remove_eq]
          · simp [alistLookup_remove_ne _ hxs, hcs.domEq x]
      · intro x b hgx hex
        dsimp only [Γ', env1] at hgx hex
        by_cases hxd : x = dst
        · subst x
          rw [alistLookup_insert_eq] at hex
          injection hex with hb; subst hb
          rw [countAddr_insert_fresh env1 dst a a hdstEnv1]
          simp [hcnt1_zero]
        · rw [alistLookup_insert_ne _ _ hxd] at hgx hex
          have hxs : x ≠ src := by
            intro heq; subst heq; rw [alistLookup_remove_eq] at hex; cases hex
          rw [alistLookup_remove_ne Γ hxs] at hgx
          rw [alistLookup_remove_ne s.env hxs] at hex
          have h1 := hcs.uniqueExact x b hgx hex
          have hba : b ≠ a := by
            intro heq; subst heq
            have hno := unique_rc_implies_no_alias s.env src x b href.inv.noDup hsrcEnv (by omega) hxs
            exact hno hex
          rw [countAddr_insert_fresh env1 dst a b hdstEnv1]
          have hab : (a == b) = false := beq_false_of_ne (Ne.symm hba)
          rw [countAddr_remove_ne s.env src href.inv.noDup hsrcEnv hba]
          simp [hab, h1]
  · -- Branch 2: `rc > 1` COW copy fallback!
    have hrcNe1 : (c.rc == 1) = false := beq_false_of_ne hrc1
    simp only [hrcNe1, Bool.false_eq_true, ↓reduceIte]
    have hrcGe2 : c.rc ≥ 2 := by omega
    have hcntNext0 : countAddr s.env s.heap.nextAddr = 0 :=
      heapInv_nextAddr_count_zero s.heap s.env href.inv
    have hcnt1Next0 : countAddr env1 s.heap.nextAddr = 0 := by
      rw [countAddr_remove_ne s.env src href.inv.noDup hsrcEnv (Nat.ne_of_gt hlt)]
      exact hcntNext0
    refine ⟨⟨?_, href.traceEq, ?_, ?_⟩, ?_⟩
    · refine ⟨noDupKeys_insert env1 dst s.heap.nextAddr hnd1, ?_, ?_, ?_, ?_⟩
      · intro b hb
        simp only at hb ⊢
        have hbn : b ≠ s.heap.nextAddr := Nat.ne_of_gt (Nat.lt_of_succ_le hb)
        have hba : b ≠ a := Nat.ne_of_gt (Nat.lt_trans hlt (Nat.lt_of_succ_le hb))
        rw [slotUpdate_ne _ _ hbn, slotUpdate_ne _ _ hba]
        exact href.inv.unallocAbove b (Nat.le_of_succ_le hb)
      · intro x b hx
        dsimp only at hx ⊢
        by_cases hxd : x = dst
        · subst x
          rw [alistLookup_insert_eq] at hx
          injection hx with hb; subst hb
          exact ⟨{ payload := rec', rc := 1 }, slotUpdate_eq _ _ _, Nat.lt_succ_self _⟩
        · rw [alistLookup_insert_ne _ _ hxd] at hx
          have hxs : x ≠ src := by
            intro heq; subst heq; rw [alistLookup_remove_eq] at hx; cases hx
          rw [alistLookup_remove_ne s.env hxs] at hx
          rcases href.inv.envAlive x b hx with ⟨cb, hsb, hltb⟩
          rw [slotUpdate_ne _ _ (Nat.ne_of_lt hltb)]
          by_cases hba : b = a
          · subst hba
            exact ⟨{ c with rc := c.rc - 1 }, slotUpdate_eq _ _ _, Nat.lt_succ_of_lt hlt⟩
          · exact ⟨cb, by rw [slotUpdate_ne _ _ hba]; exact hsb, Nat.lt_succ_of_lt hltb⟩
      · intro b cb hsb
        dsimp only at hsb ⊢
        by_cases hbn : b = s.heap.nextAddr
        · subst b
          rw [slotUpdate_eq] at hsb
          injection hsb with hcb; subst hcb
          rw [countAddr_insert_fresh env1 dst s.heap.nextAddr s.heap.nextAddr hdstEnv1]
          simp [hcnt1Next0]
        · rw [slotUpdate_ne _ _ hbn] at hsb
          by_cases hba : b = a
          · subst b
            rw [slotUpdate_eq] at hsb
            injection hsb with hcb; subst hcb
            rw [countAddr_insert_fresh env1 dst s.heap.nextAddr a hdstEnv1]
            have hna : (s.heap.nextAddr == a) = false := beq_false_of_ne (Nat.ne_of_gt hlt)
            simp only [hna, Bool.false_eq_true, ↓reduceIte]
            omega
          · rw [slotUpdate_ne _ _ hba] at hsb
            have hrcb := href.inv.exactRc b cb hsb
            rw [countAddr_insert_fresh env1 dst s.heap.nextAddr b hdstEnv1]
            have hnb : (s.heap.nextAddr == b) = false := beq_false_of_ne (Ne.symm hbn)
            rw [countAddr_remove_ne s.env src href.inv.noDup hsrcEnv hba]
            simp only [hnb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            exact hrcb
      · dsimp only
        rw [countAlive_alloc_fresh]
        rw [countAlive_update_alive_to_alive s.heap.slots s.heap.nextAddr a c _ hlt hslot]
        rw [href.inv.liveCountEq]
    · intro x
      dsimp only [p']
      by_cases hxd : x = dst
      · subst x
        simp [decodeVar, alistLookup_insert_eq, slotUpdate_eq]
      · simp only [decodeVar, alistLookup_insert_ne _ _ hxd]
        by_cases hxs : x = src
        · subst x
          simp [env1, alistLookup_remove_eq]
        · simp only [env1, alistLookup_remove_ne _ hxs]
          cases hx : alistLookup s.env x with
          | none =>
              dsimp only
              have hr := href.envRefine x
              simp [decodeVar, hx] at hr
              exact hr
          | some b =>
              dsimp only
              rcases href.inv.envAlive x b hx with ⟨cb, hsb, hltb⟩
              have hr := href.envRefine x
              simp only [decodeVar, hx, hsb] at hr
              rw [slotUpdate_ne _ _ (Nat.ne_of_lt hltb)]
              by_cases hba : b = a
              · subst hba
                rw [slotUpdate_eq]
                rw [hslot] at hsb; injection hsb with hcb; subst hcb
                exact hr
              · rw [slotUpdate_ne _ _ hba, hsb]
                exact hr
    · simp only; have hb := href.allocBalance; omega
    · refine ⟨?_, ?_⟩
      · intro x
        dsimp only [Γ', env1]
        by_cases hxd : x = dst
        · subst x; simp [alistLookup_insert_eq]
        · simp only [alistLookup_insert_ne _ _ hxd]
          by_cases hxs : x = src
          · subst x; simp [alistLookup_remove_eq]
          · simp [alistLookup_remove_ne _ hxs, hcs.domEq x]
      · intro x b hgx hex
        dsimp only [Γ', env1] at hgx hex
        by_cases hxd : x = dst
        · subst x
          rw [alistLookup_insert_eq] at hex
          injection hex with hb; subst hb
          rw [countAddr_insert_fresh env1 dst s.heap.nextAddr s.heap.nextAddr hdstEnv1]
          simp [hcnt1Next0]
        · rw [alistLookup_insert_ne _ _ hxd] at hgx hex
          have hxs : x ≠ src := by
            intro heq; subst heq; rw [alistLookup_remove_eq] at hex; cases hex
          rw [alistLookup_remove_ne Γ hxs] at hgx
          rw [alistLookup_remove_ne s.env hxs] at hex
          have h1 := hcs.uniqueExact x b hgx hex
          rcases href.inv.envAlive x b hex with ⟨_, _, hltb⟩
          have hba : b ≠ a := by
            intro heq; subst heq; omega
          rw [countAddr_insert_fresh env1 dst s.heap.nextAddr b hdstEnv1]
          have hnb : (s.heap.nextAddr == b) = false := beq_false_of_ne (Nat.ne_of_gt hltb)
          rw [countAddr_remove_ne s.env src href.inv.noDup hsrcEnv hba]
          simp [hnb, h1]

/-- Theorem 17 (`updateField` Preservation & Observational Purity):
    Perceus `updateField` refines pure functional field update whether `rc == 1` (in-place
    reuse) or `rc > 1` (COW fallback). -/
theorem step_updateField_refines (s : RcState) (p : PureState) (Γ Γ' : StaticCtx)
    (src dst : Var) (idx : Nat) (v : Val)
    (hchk : checkInstr Γ (.updateField src dst idx v) = some Γ')
    (href : StateRefines s p) (hcs : CtxSound Γ s.env) :
    ∃ s' p',
      evalRcInstr s (.updateField src dst idx v) = .ok s' ∧
      evalPureInstr p (.updateField src dst idx v) = some p' ∧
      StateRefines s' p' ∧ CtxSound Γ' s'.env := by
  simp only [checkInstr] at hchk
  cases hgs : alistLookup Γ src with
  | none => simp [hgs] at hchk
  | some os =>
      cases hgd : alistLookup (alistRemove Γ src) dst with
      | some _ => simp [hgs, hgd] at hchk
      | none =>
          simp only [hgs, hgd, Option.some.injEq] at hchk
          subst hchk
          rcases ctxSound_some_of_gamma hcs hgs with ⟨a, has⟩
          rcases href.inv.envAlive src a has with ⟨c, hsa, _⟩
          have hrc := href.inv.exactRc a c hsa
          have hpSrc : alistLookup p.env src = some c.payload :=
            refines_pure_some_of_rc href has hsa
          have hmain := perceus_consume_rebuild_refines s p Γ src dst a c
            (setField c.payload idx v) has hsa hgd href hcs
          by_cases hrc1 : c.rc = 1
          · simp only [hrc1, beq_self_eq_true, ↓reduceIte] at hmain
            refine ⟨_, _, ?_, ?_, hmain.1, hmain.2⟩
            · simp [evalRcInstr, has, hsa, hrc1]
            · simp [evalPureInstr, hpSrc]
          · have hrcNe0 : (c.rc == 0) = false := beq_false_of_ne (by omega)
            have hrcNe1 : (c.rc == 1) = false := beq_false_of_ne hrc1
            simp only [hrcNe1, Bool.false_eq_true, ↓reduceIte] at hmain
            refine ⟨_, _, ?_, ?_, hmain.1, hmain.2⟩
            · simp [evalRcInstr, has, hsa, hrcNe0, hrcNe1]
            · simp [evalPureInstr, hpSrc]

/-- Theorem 18 (Static Uniqueness Guarantees `updateField` In-Place Fast Path):
    When `src` has static ownership `.unique`, `updateField` ALWAYS executes in-place
    with zero COW copies, zero allocations, and reuses the exact same heap address. -/
theorem step_updateField_unique_in_place (s : RcState) (p : PureState) (Γ : StaticCtx)
    (src dst : Var) (idx : Nat) (v : Val) (a : Addr)
    (huniq : alistLookup Γ src = some .unique)
    (hsrcEnv : alistLookup s.env src = some a)
    (href : StateRefines s p) (hcs : CtxSound Γ s.env) :
    ∃ s',
      evalRcInstr s (.updateField src dst idx v) = .ok s' ∧
      alistLookup s'.env dst = some a ∧
      s'.cowCopies = s.cowCopies ∧ s'.allocs = s.allocs ∧
      s'.reuseHits = s.reuseHits + 1 := by
  rcases href.inv.envAlive src a hsrcEnv with ⟨c, hsa, _⟩
  have hcnt1 : countAddr s.env a = 1 := hcs.uniqueExact src a huniq hsrcEnv
  have hrc1 : c.rc = 1 := by
    have h := (href.inv.exactRc a c hsa).1
    omega
  let h' : Heap :=
    { s.heap with slots := slotUpdate s.heap.slots a (.alive { payload := setField c.payload idx v, rc := 1 }) }
  let s' : RcState :=
    { s with heap := h', env := alistInsert (alistRemove s.env src) dst a,
             rcChecks := s.rcChecks + 1, reuseHits := s.reuseHits + 1 }
  refine ⟨s', ?_, ?_, rfl, rfl, rfl⟩
  · simp [evalRcInstr, hsrcEnv, hsa, hrc1, s', h']
  · simp [s', alistLookup_insert_eq]

/-- Theorem 19 (`resetReuse` Preservation & Observational Purity):
    Perceus FIP `reset`+`reuse` refines pure constructor rebuilding whether `rc == 1`
    (in-place FIP reuse) or `rc > 1` (fresh allocation fallback). -/
theorem step_resetReuse_refines (s : RcState) (p : PureState) (Γ Γ' : StaticCtx)
    (src dst : Var) (newTag : Tag) (newF0 newF1 : Val)
    (hchk : checkInstr Γ (.resetReuse src dst newTag newF0 newF1) = some Γ')
    (href : StateRefines s p) (hcs : CtxSound Γ s.env) :
    ∃ s' p',
      evalRcInstr s (.resetReuse src dst newTag newF0 newF1) = .ok s' ∧
      evalPureInstr p (.resetReuse src dst newTag newF0 newF1) = some p' ∧
      StateRefines s' p' ∧ CtxSound Γ' s'.env := by
  simp only [checkInstr] at hchk
  cases hgs : alistLookup Γ src with
  | none => simp [hgs] at hchk
  | some os =>
      cases hgd : alistLookup (alistRemove Γ src) dst with
      | some _ => simp [hgs, hgd] at hchk
      | none =>
          simp only [hgs, hgd, Option.some.injEq] at hchk
          subst hchk
          rcases ctxSound_some_of_gamma hcs hgs with ⟨a, has⟩
          rcases href.inv.envAlive src a has with ⟨c, hsa, _⟩
          have hrc := href.inv.exactRc a c hsa
          have hpSrc : alistLookup p.env src = some c.payload :=
            refines_pure_some_of_rc href has hsa
          let rec' : Record :=
            { tag := newTag, f0 := newF0, f1 := newF1, sizeClass := c.payload.sizeClass }
          have hmain := perceus_consume_rebuild_refines s p Γ src dst a c
            rec' has hsa hgd href hcs
          by_cases hrc1 : c.rc = 1
          · simp only [hrc1, beq_self_eq_true, ↓reduceIte] at hmain
            refine ⟨_, _, ?_, ?_, hmain.1, hmain.2⟩
            · simp [evalRcInstr, has, hsa, hrc1, rec']
            · simp [evalPureInstr, hpSrc, rec']
          · have hrcNe0 : (c.rc == 0) = false := beq_false_of_ne (by omega)
            have hrcNe1 : (c.rc == 1) = false := beq_false_of_ne hrc1
            simp only [hrcNe1, Bool.false_eq_true, ↓reduceIte] at hmain
            refine ⟨_, _, ?_, ?_, hmain.1, hmain.2⟩
            · simp [evalRcInstr, has, hsa, hrcNe0, hrcNe1, rec']
            · simp [evalPureInstr, hpSrc, rec']

/-- Theorem 20 (Static Uniqueness Guarantees FIP `resetReuse` Zero-Allocation Reuse):
    When `src` is statically `.unique`, `resetReuse` reuses `src`'s exact cell address
    in-place with zero allocations and zero COW copies. -/
theorem step_resetReuse_unique_fip (s : RcState) (p : PureState) (Γ : StaticCtx)
    (src dst : Var) (newTag : Tag) (newF0 newF1 : Val) (a : Addr)
    (huniq : alistLookup Γ src = some .unique)
    (hsrcEnv : alistLookup s.env src = some a)
    (href : StateRefines s p) (hcs : CtxSound Γ s.env) :
    ∃ s',
      evalRcInstr s (.resetReuse src dst newTag newF0 newF1) = .ok s' ∧
      alistLookup s'.env dst = some a ∧
      s'.cowCopies = s.cowCopies ∧ s'.allocs = s.allocs ∧
      s'.reuseHits = s.reuseHits + 1 := by
  rcases href.inv.envAlive src a hsrcEnv with ⟨c, hsa, _⟩
  have hcnt1 : countAddr s.env a = 1 := hcs.uniqueExact src a huniq hsrcEnv
  have hrc1 : c.rc = 1 := by
    have h := (href.inv.exactRc a c hsa).1
    omega
  let rec' : Record := { tag := newTag, f0 := newF0, f1 := newF1, sizeClass := c.payload.sizeClass }
  let h' : Heap :=
    { s.heap with slots := slotUpdate s.heap.slots a (.alive { payload := rec', rc := 1 }) }
  let s' : RcState :=
    { s with heap := h', env := alistInsert (alistRemove s.env src) dst a,
             rcChecks := s.rcChecks + 1, reuseHits := s.reuseHits + 1 }
  refine ⟨s', ?_, ?_, rfl, rfl, rfl⟩
  · simp [evalRcInstr, hsrcEnv, hsa, hrc1, s', h', rec']
  · simp [s', alistLookup_insert_eq]

/-- Theorem 21 (`drop` Preservation & Exact Deallocation):
    Dropping a binding frees the cell if and only if `rc == 1` (decrementing `liveCount`
    and incrementing `frees`), or decrements `rc` safely if `rc > 1`, preserving `StateRefines`. -/
theorem step_drop_refines (s : RcState) (p : PureState) (Γ Γ' : StaticCtx)
    (src : Var)
    (hchk : checkInstr Γ (.drop src) = some Γ')
    (href : StateRefines s p) (hcs : CtxSound Γ s.env) :
    ∃ s' p',
      evalRcInstr s (.drop src) = .ok s' ∧
      evalPureInstr p (.drop src) = some p' ∧
      StateRefines s' p' ∧ CtxSound Γ' s'.env := by
  simp only [checkInstr] at hchk
  cases hgs : alistLookup Γ src with
  | none => simp [hgs] at hchk
  | some os =>
      simp only [hgs, Option.some.injEq] at hchk
      subst hchk
      rcases ctxSound_some_of_gamma hcs hgs with ⟨a, has⟩
      rcases href.inv.envAlive src a has with ⟨c, hsa, hlt⟩
      have hrc := href.inv.exactRc a c hsa
      have hpSrc : alistLookup p.env src = some c.payload :=
        refines_pure_some_of_rc href has hsa
      have hnd1 := noDupKeys_remove s.env src href.inv.noDup
      have hdec := countAddr_remove_eq s.env src a href.inv.noDup has
      let p' : PureState := { p with env := alistRemove p.env src }
      by_cases hrc1 : c.rc = 1
      · -- Free cell at `rc == 1`
        have hlivePos : s.heap.liveCount ≥ 1 := by
          have hc := countAlive_update_alive_to_freed s.heap.slots s.heap.nextAddr a c hlt hsa
          have hl := href.inv.liveCountEq
          omega
        let h' : Heap :=
          { s.heap with slots := slotUpdate s.heap.slots a .freed, liveCount := s.heap.liveCount - 1 }
        let s' : RcState :=
          { s with heap := h', env := alistRemove s.env src, rcChecks := s.rcChecks + 1, frees := s.frees + 1 }
        refine ⟨s', p', ?_, ?_, ?_, ?_⟩
        · simp [evalRcInstr, has, hsa, hrc1, s', h']
        · simp [evalPureInstr, hpSrc, p']
        · refine ⟨?_, href.traceEq, ?_, ?_⟩
          · refine ⟨hnd1, ?_, ?_, ?_, ?_⟩
            · intro b hb
              simp only [s', h'] at hb ⊢
              have hba : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hb)
              rw [slotUpdate_ne _ _ hba]
              exact href.inv.unallocAbove b hb
            · intro x b hx
              dsimp only [s', h'] at hx ⊢
              have hxs : x ≠ src := by
                intro heq; subst heq; rw [alistLookup_remove_eq] at hx; cases hx
              rw [alistLookup_remove_ne s.env hxs] at hx
              rcases href.inv.envAlive x b hx with ⟨cb, hsb, hltb⟩
              have hba : b ≠ a := by
                intro heq; subst heq
                have hno := unique_rc_implies_no_alias s.env src x b href.inv.noDup has (by omega) hxs
                exact hno hx
              exact ⟨cb, by rw [slotUpdate_ne _ _ hba]; exact hsb, hltb⟩
            · intro b cb hsb
              dsimp only [s', h'] at hsb ⊢
              by_cases hba : b = a
              · subst b; rw [slotUpdate_eq] at hsb; cases hsb
              · rw [slotUpdate_ne _ _ hba] at hsb
                have hrcb := href.inv.exactRc b cb hsb
                rw [countAddr_remove_ne s.env src href.inv.noDup has hba]
                exact hrcb
            · simp only [s', h']
              have hc := countAlive_update_alive_to_freed s.heap.slots s.heap.nextAddr a c hlt hsa
              have hl := href.inv.liveCountEq
              omega
          · intro x
            dsimp only [s', h', p']
            by_cases hxs : x = src
            · subst x; simp [decodeVar, alistLookup_remove_eq]
            · simp only [decodeVar, alistLookup_remove_ne _ hxs]
              cases hx : alistLookup s.env x with
              | none =>
                  dsimp only
                  have hr := href.envRefine x
                  simp [decodeVar, hx] at hr
                  exact hr
              | some b =>
                  dsimp only
                  have hba : b ≠ a := by
                    intro heq; subst heq
                    have hno := unique_rc_implies_no_alias s.env src x b href.inv.noDup has (by omega) hxs
                    exact hno hx
                  rw [slotUpdate_ne _ _ hba]
                  have hr := href.envRefine x
                  simp only [decodeVar, hx] at hr
                  exact hr
          · simp only [s', h']; have hb := href.allocBalance; omega
        · refine ⟨?_, ?_⟩
          · intro x
            dsimp only [s']
            by_cases hxs : x = src
            · subst x; simp [alistLookup_remove_eq]
            · simp [alistLookup_remove_ne _ hxs, hcs.domEq x]
          · intro x b hgx hex
            dsimp only [s'] at hex
            have hxs : x ≠ src := by
              intro heq; subst heq; rw [alistLookup_remove_eq] at hex; cases hex
            rw [alistLookup_remove_ne Γ hxs] at hgx
            rw [alistLookup_remove_ne s.env hxs] at hex
            have h1 := hcs.uniqueExact x b hgx hex
            have hba : b ≠ a := by
              intro heq; subst heq
              have hno := unique_rc_implies_no_alias s.env src x b href.inv.noDup has (by omega) hxs
              exact hno hex
            rw [countAddr_remove_ne s.env src href.inv.noDup has hba]
            exact h1
      · -- Decrement `rc > 1` without freeing
        have hrcNe0 : (c.rc == 0) = false := beq_false_of_ne (by omega)
        have hrcNe1 : (c.rc == 1) = false := beq_false_of_ne hrc1
        let h' : Heap :=
          { s.heap with slots := slotUpdate s.heap.slots a (.alive { c with rc := c.rc - 1 }) }
        let s' : RcState :=
          { s with heap := h', env := alistRemove s.env src, rcChecks := s.rcChecks + 1 }
        refine ⟨s', p', ?_, ?_, ?_, ?_⟩
        · simp [evalRcInstr, has, hsa, hrcNe0, hrcNe1, s', h']
        · simp [evalPureInstr, hpSrc, p']
        · refine ⟨?_, href.traceEq, ?_, href.allocBalance⟩
          · refine ⟨hnd1, ?_, ?_, ?_, ?_⟩
            · intro b hb
              simp only [s', h'] at hb ⊢
              have hba : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hb)
              rw [slotUpdate_ne _ _ hba]
              exact href.inv.unallocAbove b hb
            · intro x b hx
              dsimp only [s', h'] at hx ⊢
              have hxs : x ≠ src := by
                intro heq; subst heq; rw [alistLookup_remove_eq] at hx; cases hx
              rw [alistLookup_remove_ne s.env hxs] at hx
              rcases href.inv.envAlive x b hx with ⟨cb, hsb, hltb⟩
              by_cases hba : b = a
              · subst hba
                exact ⟨{ c with rc := c.rc - 1 }, slotUpdate_eq _ _ _, hlt⟩
              · exact ⟨cb, by rw [slotUpdate_ne _ _ hba]; exact hsb, hltb⟩
            · intro b cb hsb
              dsimp only [s', h'] at hsb ⊢
              by_cases hba : b = a
              · subst b
                rw [slotUpdate_eq] at hsb
                injection hsb with hcb; subst hcb
                dsimp only
                omega
              · rw [slotUpdate_ne _ _ hba] at hsb
                have hrcb := href.inv.exactRc b cb hsb
                rw [countAddr_remove_ne s.env src href.inv.noDup has hba]
                exact hrcb
            · dsimp only [s', h']
              rw [countAlive_update_alive_to_alive s.heap.slots s.heap.nextAddr a c _ hlt hsa]
              exact href.inv.liveCountEq
          · intro x
            dsimp only [s', h', p']
            by_cases hxs : x = src
            · subst x; simp [decodeVar, alistLookup_remove_eq]
            · simp only [decodeVar, alistLookup_remove_ne _ hxs]
              cases hx : alistLookup s.env x with
              | none =>
                  dsimp only
                  have hr := href.envRefine x
                  simp [decodeVar, hx] at hr
                  exact hr
              | some b =>
                  dsimp only
                  have hr := href.envRefine x
                  simp only [decodeVar, hx] at hr
                  by_cases hba : b = a
                  · subst hba
                    rw [slotUpdate_eq]
                    rw [hsa] at hr
                    exact hr
                  · rw [slotUpdate_ne _ _ hba]
                    exact hr
        · refine ⟨?_, ?_⟩
          · intro x
            dsimp only [s']
            by_cases hxs : x = src
            · subst x; simp [alistLookup_remove_eq]
            · simp [alistLookup_remove_ne _ hxs, hcs.domEq x]
          · intro x b hgx hex
            dsimp only [s'] at hex
            have hxs : x ≠ src := by
              intro heq; subst heq; rw [alistLookup_remove_eq] at hex; cases hex
            rw [alistLookup_remove_ne Γ hxs] at hgx
            rw [alistLookup_remove_ne s.env hxs] at hex
            have h1 := hcs.uniqueExact x b hgx hex
            have hba : b ≠ a := by
              intro heq; subst heq; omega
            rw [countAddr_remove_ne s.env src href.inv.noDup has hba]
            exact h1

/-! ## Section 8: Main End-to-End Observational Purity, Memory Safety & Zero-Alloc Theorems -/

/-- Theorem 22 (Unified Single-Instruction Soundness & Observational Purity):
    Every statically verified safe Zed instruction executes cleanly and refines pure semantics. -/
theorem evalRcInstr_sound_and_pure (s : RcState) (p : PureState) (Γ Γ' : StaticCtx) (i : Instr)
    (hchk : checkInstr Γ i = some Γ')
    (href : StateRefines s p) (hcs : CtxSound Γ s.env) :
    ∃ s' p',
      evalRcInstr s i = .ok s' ∧
      evalPureInstr p i = some p' ∧
      StateRefines s' p' ∧ CtxSound Γ' s'.env := by
  cases i with
  | alloc dst rec => exact step_alloc_refines s p Γ Γ' dst rec hchk href hcs
  | clone src dst => exact step_clone_refines s p Γ Γ' src dst hchk href hcs
  | readField src idx => exact step_readField_refines s p Γ Γ' src idx hchk href hcs
  | updateField src dst idx v => exact step_updateField_refines s p Γ Γ' src dst idx v hchk href hcs
  | updateInPlaceStatic x idx v =>
      rcases step_updateInPlaceStatic_refines s p Γ Γ' x idx v hchk href hcs with
        ⟨s', p', hr, hp, href', hcs', _, _, _, _⟩
      exact ⟨s', p', hr, hp, href', hcs'⟩
  | resetReuse src dst t f0 f1 =>
      exact step_resetReuse_refines s p Γ Γ' src dst t f0 f1 hchk href hcs
  | drop src => exact step_drop_refines s p Γ Γ' src hchk href hcs

/-- Theorem 23 (Main Theorem — Absence of Mutable Places Implies Observational Purity):
    For EVERY structured Zed statement `stmt` passing `checkStmt Γ stmt = some Γ'`,
    Perceus RC execution with `rc == 1` in-place reuse and static uniqueness elision:
      1. Never fails with any runtime memory error (no UAF, no double-free, no RC corruption),
      2. Produces the EXACT same observable trace as the pure heapless value semantics,
      3. Decodes every live variable to the EXACT same immutable value as pure semantics. -/
theorem evalRcStmt_sound_and_pure (stmt : Stmt) :
    ∀ s p Γ Γ',
      checkStmt Γ stmt = some Γ' →
      StateRefines s p →
      CtxSound Γ s.env →
      ∃ s' p',
        evalRcStmt s stmt = .ok s' ∧
        evalPureStmt p stmt = some p' ∧
        StateRefines s' p' ∧ CtxSound Γ' s'.env := by
  induction stmt with
  | instr i =>
      intro s p Γ Γ' hchk href hcs
      exact evalRcInstr_sound_and_pure s p Γ Γ' i hchk href hcs
  | seq s1 s2 ih1 ih2 =>
      intro s p Γ Γ' hchk href hcs
      simp only [checkStmt] at hchk
      cases h1 : checkStmt Γ s1 with
      | none => simp [h1] at hchk
      | some Γ1 =>
          simp only [h1] at hchk
          rcases ih1 s p Γ Γ1 h1 href hcs with ⟨s1', p1', hr1, hp1, href1, hcs1⟩
          rcases ih2 s1' p1' Γ1 Γ' hchk href1 hcs1 with ⟨s2', p2', hr2, hp2, href2, hcs2⟩
          exact ⟨s2', p2', by simp [evalRcStmt, hr1, hr2], by simp [evalPureStmt, hp1, hp2], href2, hcs2⟩
  | branch cond t e iht ihe =>
      intro s p Γ Γ' hchk href hcs
      simp only [checkStmt] at hchk
      cases ht : checkStmt Γ t with
      | none => simp [ht] at hchk
      | some Γt =>
          cases he : checkStmt Γ e with
          | none => simp [ht, he] at hchk
          | some Γe =>
              simp only [ht, he] at hchk
              by_cases hte : Γt = Γe
              · subst hte
                simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hchk
                subst hchk
                cases cond with
                | true =>
                    rcases iht s p Γ Γt ht href hcs with ⟨s', p', hr, hp, href', hcs'⟩
                    exact ⟨s', p', by simp [evalRcStmt, hr], by simp [evalPureStmt, hp], href', hcs'⟩
                | false =>
                    rcases ihe s p Γ Γt he href hcs with ⟨s', p', hr, hp, href', hcs'⟩
                    exact ⟨s', p', by simp [evalRcStmt, hr], by simp [evalPureStmt, hp], href', hcs'⟩
              · have hbf : (Γt == Γe) = false := beq_false_of_ne hte
                simp [hbf] at hchk
  | repeatN n body ih =>
      intro s p Γ Γ' hchk href hcs
      simp only [checkStmt] at hchk
      cases hb : checkStmt Γ body with
      | none => simp [hb] at hchk
      | some Γb =>
          simp only [hb] at hchk
          by_cases hbg : Γb = Γ
          · rw [hbg] at hb
            simp only [hbg, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hchk
            subst hchk
            induction n generalizing s p with
            | zero => exact ⟨s, p, rfl, rfl, href, hcs⟩
            | succ k ihk =>
                rcases ih s p Γ Γ hb href hcs with ⟨s1, p1, hr1, hp1, href1, hcs1⟩
                rcases ihk s1 p1 href1 hcs1 with ⟨s2, p2, hr2, hp2, href2, hcs2⟩
                exact ⟨s2, p2, by simp [evalRcStmt, repeatRc, hr1] at hr2 ⊢; exact hr2,
                       by simp [evalPureStmt, repeatPure, hp1] at hp2 ⊢; exact hp2, href2, hcs2⟩
          · have hbf : (Γb == Γ) = false := beq_false_of_ne hbg
            simp [hbf] at hchk

/-- Theorem 24 (Initial State Refines Pure State & Empty Context):
    `initRcState` refines `initPureState` and satisfies `CtxSound [] []`. -/
theorem init_state_refines :
    StateRefines initRcState initPureState ∧ CtxSound [] initRcState.env := by
  refine ⟨⟨⟨.nil, ?_, ?_, ?_, rfl⟩, rfl, ?_, rfl⟩, ⟨?_, ?_⟩⟩
  · intro a _; rfl
  · intro x a hx; simp [initRcState, alistLookup] at hx
  · intro a c hsc; simp [initRcState, emptyHeap] at hsc
  · intro x; rfl
  · intro x; rfl
  · intro x a hx; simp [alistLookup] at hx

/-- Theorem 25 (Closed-Program End-to-End Purity, Zero Memory Errors & Zero Leaks):
    Any closed program verified with `checkStmt [] prog = some []` executes from
    `initRcState` with exact pure trace, zero memory errors, `liveCount = 0`, and `allocs = frees`. -/
theorem closed_program_pure_and_zero_leak (prog : Stmt)
    (hchk : checkStmt [] prog = some []) :
    ∃ s' p',
      evalRcStmt initRcState prog = .ok s' ∧
      evalPureStmt initPureState prog = some p' ∧
      s'.trace = p'.trace ∧
      s'.heap.liveCount = 0 ∧
      s'.allocs = s'.frees := by
  rcases init_state_refines with ⟨href0, hcs0⟩
  rcases evalRcStmt_sound_and_pure prog initRcState initPureState [] [] hchk href0 hcs0 with
    ⟨s', p', hr, hp, href', hcs'⟩
  have henvEmpty : s'.env = [] := by
    cases he : s'.env with
    | nil => rfl
    | cons hd tl =>
        rcases hd with ⟨k, a⟩
        have hdom := hcs'.domEq k
        simp [he, alistLookup] at hdom
  have hinvEmpty : HeapInv s'.heap [] := henvEmpty ▸ href'.inv
  have hlive0 : s'.heap.liveCount = 0 := heapInv_empty_env_liveCount_zero s'.heap hinvEmpty
  have hbal := href'.allocBalance
  exact ⟨s', p', hr, hp, href'.traceEq, hlive0, by omega⟩

/-- Theorem 26 (Zero Use-After-Free & Zero Double-Free Under Safe Typing):
    No statically verified program can ever reach `.err e` for any `RuntimeErr`. -/
theorem zero_memory_errors_under_safe_typing (prog : Stmt) (Γ' : StaticCtx)
    (hchk : checkStmt [] prog = some Γ') (e : RuntimeErr) :
    evalRcStmt initRcState prog ≠ .err e := by
  rcases init_state_refines with ⟨href0, hcs0⟩
  rcases evalRcStmt_sound_and_pure prog initRcState initPureState [] Γ' hchk href0 hcs0 with
    ⟨s', _, hr, _, _, _⟩
  rw [hr]
  intro h; cases h

/-- Theorem 27 (Zero-Aliasing Loop: Zero Allocations, Zero COW Copies, Zero RC Checks):
    Iterating `updateInPlaceStatic x idx v` `n` times on a statically unique variable `x`
    performs `n` in-place reuse hits with `0` allocations, `0` COW copies, `0` RC checks,
    and preserves observational purity. -/
theorem static_unique_loop_zero_alloc_zero_rc_check
    (n : Nat) (x : Var) (idx : Nat) (v : Val) (Γ : StaticCtx)
    (huniq : alistLookup Γ x = some .unique) :
    ∀ s p, StateRefines s p → CtxSound Γ s.env →
      ∃ s' p',
        evalRcStmt s (.repeatN n (.instr (.updateInPlaceStatic x idx v))) = .ok s' ∧
        evalPureStmt p (.repeatN n (.instr (.updateInPlaceStatic x idx v))) = some p' ∧
        StateRefines s' p' ∧ CtxSound Γ s'.env ∧
        s'.rcChecks = s.rcChecks ∧ s'.cowCopies = s.cowCopies ∧
        s'.allocs = s.allocs ∧ s'.reuseHits = s.reuseHits + n := by
  have hchk : checkInstr Γ (.updateInPlaceStatic x idx v) = some Γ := by
    simp [checkInstr, huniq]
  induction n with
  | zero =>
      intro s p href hcs
      exact ⟨s, p, rfl, rfl, href, hcs, rfl, rfl, rfl, by omega⟩
  | succ k ih =>
      intro s p href hcs
      rcases step_updateInPlaceStatic_refines s p Γ Γ x idx v hchk href hcs with
        ⟨s1, p1, hr1, hp1, href1, hcs1, hrc1, hcow1, halloc1, hreuse1⟩
      rcases ih s1 p1 href1 hcs1 with
        ⟨s2, p2, hr2, hp2, href2, hcs2, hrc2, hcow2, halloc2, hreuse2⟩
      exact ⟨s2, p2, by simp [evalRcStmt, repeatRc, hr1] at hr2 ⊢; exact hr2,
             by simp [evalPureStmt, repeatPure, hp1] at hp2 ⊢; exact hp2,
             href2, hcs2, by omega, by omega, by omega, by omega⟩

/-- Theorem 28 (Zero-Aliasing Subset Guarantees Zero COW Copies):
    Any zero-aliasing statement (no `clone`) executed from an all-unique context preserves
    `AllUniqueCtx` and incurs ZERO copy-on-write copies (`s'.cowCopies = s.cowCopies`). -/
theorem zero_alias_stmt_zero_cow_copies (stmt : Stmt) :
    ∀ s p Γ Γ',
      isZeroAliasStmt stmt = true →
      AllUniqueCtx Γ →
      checkStmt Γ stmt = some Γ' →
      StateRefines s p →
      CtxSound Γ s.env →
      ∃ s' p',
        evalRcStmt s stmt = .ok s' ∧
        evalPureStmt p stmt = some p' ∧
        StateRefines s' p' ∧ CtxSound Γ' s'.env ∧
        AllUniqueCtx Γ' ∧ s'.cowCopies = s.cowCopies := by
  induction stmt with
  | instr i =>
      intro s p Γ Γ' hza hall hchk href hcs
      cases i with
      | clone src dst => simp [isZeroAliasStmt] at hza
      | alloc dst rec =>
          rcases step_alloc_refines s p Γ Γ' dst rec hchk href hcs with
            ⟨s', p', hr, hp, href', hcs'⟩
          simp only [checkStmt, checkInstr] at hchk
          cases hgd : alistLookup Γ dst with
          | some _ => simp [hgd] at hchk
          | none =>
              simp only [hgd, Option.some.injEq] at hchk; subst hchk
              have hall' : AllUniqueCtx (alistInsert Γ dst .unique) := by
                intro y o hy
                by_cases hyd : y = dst
                · subst y; rw [alistLookup_insert_eq] at hy; injection hy with ho; exact ho.symm
                · rw [alistLookup_insert_ne _ _ hyd] at hy; exact hall y o hy
              have hcow : s'.cowCopies = s.cowCopies := by
                simp only [evalRcInstr, Outcome.ok.injEq] at hr; rw [← hr]
              exact ⟨s', p', hr, hp, href', hcs', hall', hcow⟩
      | readField src idx =>
          rcases step_readField_refines s p Γ Γ' src idx hchk href hcs with
            ⟨s', p', hr, hp, href', hcs'⟩
          simp only [checkStmt, checkInstr] at hchk
          cases hgs : alistLookup Γ src with
          | none => simp [hgs] at hchk
          | some _ =>
              simp only [hgs, Option.some.injEq] at hchk; subst hchk
              have hcow : s'.cowCopies = s.cowCopies := by
                rcases ctxSound_some_of_gamma hcs hgs with ⟨a, has⟩
                rcases href.inv.envAlive src a has with ⟨c, hsa, _⟩
                simp only [evalRcInstr, has, hsa, Outcome.ok.injEq] at hr; rw [← hr]
              exact ⟨s', p', hr, hp, href', hcs', hall, hcow⟩
      | updateField src dst idx v =>
          rcases step_updateField_refines s p Γ Γ' src dst idx v hchk href hcs with
            ⟨s', p', hr, hp, href', hcs'⟩
          simp only [checkStmt, checkInstr] at hchk
          cases hgs : alistLookup Γ src with
          | none => simp [hgs] at hchk
          | some os =>
              have hos : os = .unique := hall src os hgs
              subst hos
              cases hgd : alistLookup (alistRemove Γ src) dst with
              | some _ => simp [hgs, hgd] at hchk
              | none =>
                  simp only [hgs, hgd, Option.some.injEq] at hchk; subst hchk
                  rcases ctxSound_some_of_gamma hcs hgs with ⟨a, has⟩
                  rcases step_updateField_unique_in_place s p Γ src dst idx v a
                    hgs has href hcs with ⟨s'', hr'', _, hcow'', _, _⟩
                  rw [hr] at hr''; injection hr'' with hs; subst hs
                  have hall' : AllUniqueCtx (alistInsert (alistRemove Γ src) dst .unique) := by
                    intro y o hy
                    by_cases hyd : y = dst
                    · subst y; rw [alistLookup_insert_eq] at hy; injection hy with ho; exact ho.symm
                    · rw [alistLookup_insert_ne _ _ hyd] at hy
                      by_cases hys : y = src
                      · subst y; rw [alistLookup_remove_eq] at hy; cases hy
                      · rw [alistLookup_remove_ne _ hys] at hy; exact hall y o hy
                  exact ⟨s', p', hr, hp, href', hcs', hall', hcow''⟩
      | updateInPlaceStatic x idx v =>
          rcases step_updateInPlaceStatic_refines s p Γ Γ' x idx v hchk href hcs with
            ⟨s', p', hr, hp, href', hcs', _, hcow, _, _⟩
          simp only [checkStmt, checkInstr] at hchk
          cases hgx : alistLookup Γ x with
          | none => simp [hgx] at hchk
          | some ox =>
              cases ox with
              | shared => simp [hgx] at hchk
              | unique =>
                  simp only [hgx, Option.some.injEq] at hchk; subst hchk
                  exact ⟨s', p', hr, hp, href', hcs', hall, hcow⟩
      | resetReuse src dst t f0 f1 =>
          rcases step_resetReuse_refines s p Γ Γ' src dst t f0 f1 hchk href hcs with
            ⟨s', p', hr, hp, href', hcs'⟩
          simp only [checkStmt, checkInstr] at hchk
          cases hgs : alistLookup Γ src with
          | none => simp [hgs] at hchk
          | some os =>
              have hos : os = .unique := hall src os hgs
              subst hos
              cases hgd : alistLookup (alistRemove Γ src) dst with
              | some _ => simp [hgs, hgd] at hchk
              | none =>
                  simp only [hgs, hgd, Option.some.injEq] at hchk; subst hchk
                  rcases ctxSound_some_of_gamma hcs hgs with ⟨a, has⟩
                  rcases step_resetReuse_unique_fip s p Γ src dst t f0 f1 a
                    hgs has href hcs with ⟨s'', hr'', _, hcow'', _, _⟩
                  rw [hr] at hr''; injection hr'' with hs; subst hs
                  have hall' : AllUniqueCtx (alistInsert (alistRemove Γ src) dst .unique) := by
                    intro y o hy
                    by_cases hyd : y = dst
                    · subst y; rw [alistLookup_insert_eq] at hy; injection hy with ho; exact ho.symm
                    · rw [alistLookup_insert_ne _ _ hyd] at hy
                      by_cases hys : y = src
                      · subst y; rw [alistLookup_remove_eq] at hy; cases hy
                      · rw [alistLookup_remove_ne _ hys] at hy; exact hall y o hy
                  exact ⟨s', p', hr, hp, href', hcs', hall', hcow''⟩
      | drop src =>
          rcases step_drop_refines s p Γ Γ' src hchk href hcs with
            ⟨s', p', hr, hp, href', hcs'⟩
          simp only [checkStmt, checkInstr] at hchk
          cases hgs : alistLookup Γ src with
          | none => simp [hgs] at hchk
          | some _ =>
              simp only [hgs, Option.some.injEq] at hchk; subst hchk
              have hall' : AllUniqueCtx (alistRemove Γ src) := by
                intro y o hy
                by_cases hys : y = src
                · subst y; rw [alistLookup_remove_eq] at hy; cases hy
                · rw [alistLookup_remove_ne _ hys] at hy; exact hall y o hy
              have hcow : s'.cowCopies = s.cowCopies := by
                rcases ctxSound_some_of_gamma hcs hgs with ⟨a, has⟩
                rcases href.inv.envAlive src a has with ⟨c, hsa, _⟩
                have hrc := href.inv.exactRc a c hsa
                by_cases hrc1 : c.rc = 1
                · simp [evalRcInstr, has, hsa, hrc1] at hr
                  rw [← hr]
                · have hne0 : (c.rc == 0) = false := beq_false_of_ne (by omega)
                  have hne1 : (c.rc == 1) = false := beq_false_of_ne hrc1
                  simp only [evalRcInstr, has, hsa, hne0, hne1, Bool.false_eq_true, ↓reduceIte,
                             Outcome.ok.injEq] at hr
                  rw [← hr]
              exact ⟨s', p', hr, hp, href', hcs', hall', hcow⟩
  | seq s1 s2 ih1 ih2 =>
      intro s p Γ Γ' hza hall hchk href hcs
      simp only [isZeroAliasStmt, Bool.and_eq_true] at hza
      simp only [checkStmt] at hchk
      cases h1 : checkStmt Γ s1 with
      | none => simp [h1] at hchk
      | some Γ1 =>
          simp only [h1] at hchk
          rcases ih1 s p Γ Γ1 hza.1 hall h1 href hcs with
            ⟨s1', p1', hr1, hp1, href1, hcs1, hall1, hcow1⟩
          rcases ih2 s1' p1' Γ1 Γ' hza.2 hall1 hchk href1 hcs1 with
            ⟨s2', p2', hr2, hp2, href2, hcs2, hall2, hcow2⟩
          exact ⟨s2', p2', by simp [evalRcStmt, hr1, hr2], by simp [evalPureStmt, hp1, hp2],
                 href2, hcs2, hall2, by omega⟩
  | branch cond t e iht ihe =>
      intro s p Γ Γ' hza hall hchk href hcs
      simp only [isZeroAliasStmt, Bool.and_eq_true] at hza
      simp only [checkStmt] at hchk
      cases ht : checkStmt Γ t with
      | none => simp [ht] at hchk
      | some Γt =>
          cases he : checkStmt Γ e with
          | none => simp [ht, he] at hchk
          | some Γe =>
              simp only [ht, he] at hchk
              by_cases hte : Γt = Γe
              · subst hte
                simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hchk
                subst hchk
                cases cond with
                | true =>
                    rcases iht s p Γ Γt hza.1 hall ht href hcs with
                      ⟨s', p', hr, hp, href', hcs', hall', hcow'⟩
                    exact ⟨s', p', by simp [evalRcStmt, hr], by simp [evalPureStmt, hp],
                           href', hcs', hall', hcow'⟩
                | false =>
                    rcases ihe s p Γ Γt hza.2 hall he href hcs with
                      ⟨s', p', hr, hp, href', hcs', hall', hcow'⟩
                    exact ⟨s', p', by simp [evalRcStmt, hr], by simp [evalPureStmt, hp],
                           href', hcs', hall', hcow'⟩
              · have hbf : (Γt == Γe) = false := beq_false_of_ne hte
                simp [hbf] at hchk
  | repeatN n body ih =>
      intro s p Γ Γ' hza hall hchk href hcs
      simp only [isZeroAliasStmt] at hza
      simp only [checkStmt] at hchk
      cases hb : checkStmt Γ body with
      | none => simp [hb] at hchk
      | some Γb =>
          simp only [hb] at hchk
          by_cases hbg : Γb = Γ
          · rw [hbg] at hb
            simp only [hbg, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hchk
            subst hchk
            induction n generalizing s p with
            | zero => exact ⟨s, p, rfl, rfl, href, hcs, hall, rfl⟩
            | succ k ihk =>
                rcases ih s p Γ Γ hza hall hb href hcs with
                  ⟨s1, p1, hr1, hp1, href1, hcs1, _, hcow1⟩
                rcases ihk s1 p1 href1 hcs1 with
                  ⟨s2, p2, hr2, hp2, href2, hcs2, hall2, hcow2⟩
                exact ⟨s2, p2, by simp [evalRcStmt, repeatRc, hr1] at hr2 ⊢; exact hr2,
                       by simp [evalPureStmt, repeatPure, hp1] at hp2 ⊢; exact hp2,
                       href2, hcs2, hall2, by omega⟩
          · have hbf : (Γb == Γ) = false := beq_false_of_ne hbg
            simp [hbf] at hchk

/-! ## Section 9: Negative-Control Refutation Theorems (`¬ ...`) -/

/-- Buggy mutable-place operation (simulating `&mut` / shared mutable reference without RC check). -/
def buggyMutatePlace (s : RcState) (target : Var) (idx : Nat) (v : Val) : Outcome RcState :=
  match alistLookup s.env target with
  | none => .err .unboundVar
  | some a =>
      match s.heap.slots a with
      | .alive c =>
          let h' : Heap :=
            { s.heap with slots := slotUpdate s.heap.slots a (.alive { c with payload := setField c.payload idx v }) }
          .ok { s with heap := h' }
      | _ => .err .useAfterFree

/-- Buggy unconditional free (drops heap cell without checking `rc == 1`). -/
def buggyUnconditionalFree (s : RcState) (target : Var) : Outcome RcState :=
  match alistLookup s.env target with
  | none => .err .unboundVar
  | some a =>
      match s.heap.slots a with
      | .alive _ =>
          let h' : Heap :=
            { s.heap with slots := slotUpdate s.heap.slots a .freed, liveCount := s.heap.liveCount - 1 }
          .ok { s with heap := h', env := alistRemove s.env target, frees := s.frees + 1 }
      | .freed => .err .doubleFree
      | .unalloc => .err .useAfterFree

/-- Theorem 29 (Negative Control 1 — Mutable Place Breaks Observational Purity):
    Adding a mutable-place write (`buggyMutatePlace`) to an aliased value (`rc = 2`)
    corrupts the sibling binding's observed trace, refuting observational purity (`¬ ...`). -/
theorem neg_mutable_place_violates_observational_purity :
    let rec0 : Record := { tag := 1, f0 := 10, f1 := 20, sizeClass := 8 }
    let setup : Stmt := .seq (.instr (.alloc 0 rec0)) (.instr (.clone 0 1))
    let pureUpdateRead : Stmt :=
      .seq setup (.seq (.instr (.updateField 0 0 0 99)) (.instr (.readField 1 0)))
    ∃ sMut pPure,
      (match evalRcStmt initRcState setup with
       | .ok s1 =>
           match buggyMutatePlace s1 0 0 99 with
           | .ok s2 => evalRcInstr s2 (.readField 1 0)
           | .err e => .err e
       | .err e => .err e) = .ok sMut ∧
      evalPureStmt initPureState pureUpdateRead = some pPure ∧
      ¬ (sMut.trace = pPure.trace) := by
  dsimp only
  refine ⟨_, _, rfl, rfl, ?_⟩
  decide

/-- Theorem 30 (Negative Control 2 — Unchecked In-Place Update at `rc = 2` Violates Frame Invariance):
    Running `updateInPlaceStatic` on a shared variable (`rc = 2`) silently mutates
    sibling variable `1`, refuting frame invariance (`¬ ...`). -/
theorem neg_unchecked_inplace_at_rc2_corrupts_sibling :
    let rec0 : Record := { tag := 7, f0 := 42, f1 := 5, sizeClass := 8 }
    let setup : Stmt := .seq (.instr (.alloc 0 rec0)) (.instr (.clone 0 1))
    ∃ s1 s2,
      evalRcStmt initRcState setup = .ok s1 ∧
      evalRcInstr s1 (.updateInPlaceStatic 0 0 777) = .ok s2 ∧
      ¬ (decodeVar s2.heap s2.env 1 = decodeVar s1.heap s1.env 1) := by
  dsimp only
  refine ⟨_, _, rfl, rfl, ?_⟩
  decide

/-- Theorem 31 (Negative Control 3 — Stale RC Under-Count Causes Aliasing Corruption):
    If exact RC accounting is violated (a cell has `rc = 1` despite two live aliases `0` and `1`),
    even the `rc == 1`-checked `updateField` overwrites in-place and corrupts alias `1` (`¬ ...`). -/
theorem neg_stale_rc_under_count_corrupts_alias :
    let rec0 : Record := { tag := 3, f0 := 11, f1 := 22, sizeClass := 8 }
    let staleHeap : Heap :=
      { slots := slotUpdate (fun _ => .unalloc) 0 (.alive { payload := rec0, rc := 1 })
        nextAddr := 1
        liveCount := 1 }
    let staleState : RcState :=
      { initRcState with heap := staleHeap, env := [(0, 0), (1, 0)], allocs := 1 }
    ∃ s',
      evalRcInstr staleState (.updateField 0 2 0 555) = .ok s' ∧
      ¬ (decodeVar s'.heap s'.env 1 = some rec0) := by
  dsimp only
  refine ⟨_, rfl, ?_⟩
  decide

/-- Theorem 32 (Negative Control 4 — Unconditional Free on Shared Alias Causes UAF):
    Unconditionally freeing address `0` while sibling `1` still references it causes
    `readField 1` to fail with `.err .useAfterFree`, refuting safe execution (`¬ ∃ s', ...`). -/
theorem neg_unconditional_free_on_alias_causes_uaf :
    let rec0 : Record := { tag := 2, f0 := 8, f1 := 9, sizeClass := 8 }
    let setup : Stmt := .seq (.instr (.alloc 0 rec0)) (.instr (.clone 0 1))
    ¬ (∃ s',
        (match evalRcStmt initRcState setup with
         | .ok s1 =>
             match buggyUnconditionalFree s1 0 with
             | .ok s2 => evalRcInstr s2 (.readField 1 0)
             | .err e => .err e
         | .err e => .err e) = .ok s') := by
  dsimp only
  intro ⟨s', h⟩
  simp [evalRcStmt, evalRcInstr, buggyUnconditionalFree, initRcState, emptyHeap,
        alistInsert, alistRemove, alistLookup, slotUpdate] at h

/-- Theorem 33 (Negative Control 5 — Static Checker Rejects In-Place Static Update on Shared Var):
    Attempting `updateInPlaceStatic` after `clone` is statically rejected by `checkStmt` (`¬ ∃ Γ', ...`). -/
theorem neg_static_checker_rejects_inplace_on_shared :
    let rec0 : Record := { tag := 1, f0 := 1, f1 := 2, sizeClass := 8 }
    let badProg : Stmt :=
      .seq (.instr (.alloc 0 rec0))
      (.seq (.instr (.clone 0 1))
            (.instr (.updateInPlaceStatic 0 0 99)))
    ¬ (∃ Γ', checkStmt [] badProg = some Γ') := by
  dsimp only
  intro ⟨Γ', h⟩
  simp [checkStmt, checkInstr, alistInsert, alistRemove, alistLookup] at h

/-- Theorem 34 (Negative Control 6 — Static Checker Rejects Use-After-Drop):
    Reading a variable after `drop` is statically rejected by `checkStmt` (`¬ ∃ Γ', ...`). -/
theorem neg_static_checker_rejects_use_after_drop :
    let rec0 : Record := { tag := 1, f0 := 1, f1 := 2, sizeClass := 8 }
    let badProg : Stmt :=
      .seq (.instr (.alloc 0 rec0))
      (.seq (.instr (.drop 0))
            (.instr (.readField 0 0)))
    ¬ (∃ Γ', checkStmt [] badProg = some Γ') := by
  dsimp only
  intro ⟨Γ', h⟩
  simp [checkStmt, checkInstr, alistInsert, alistRemove, alistLookup] at h

/-! ## Section 10: Executable `rfl` / `decide` Witnesses -/

def demoUniqueProg : Stmt :=
  .seq (.instr (.alloc 0 { tag := 1, f0 := 10, f1 := 20, sizeClass := 8 }))
  (.seq (.instr (.updateField 0 0 0 77))
  (.seq (.instr (.readField 0 0))
        (.instr (.drop 0))))

def demoSharedCowProg : Stmt :=
  .seq (.instr (.alloc 0 { tag := 1, f0 := 10, f1 := 20, sizeClass := 8 }))
  (.seq (.instr (.clone 0 1))
  (.seq (.instr (.updateField 0 2 0 99))
  (.seq (.instr (.readField 1 0))
  (.seq (.instr (.readField 2 0))
  (.seq (.instr (.drop 1))
        (.instr (.drop 2)))))))

def demoStaticLoopProg : Stmt :=
  .seq (.instr (.alloc 0 { tag := 5, f0 := 1, f1 := 2, sizeClass := 8 }))
  (.seq (.repeatN 10 (.instr (.updateInPlaceStatic 0 0 42)))
  (.seq (.instr (.readField 0 0))
        (.instr (.drop 0))))

def demoFipReuseProg : Stmt :=
  .seq (.instr (.alloc 0 { tag := 1, f0 := 1, f1 := 2, sizeClass := 16 }))
  (.seq (.repeatN 4 (.instr (.resetReuse 0 0 9 100 200)))
  (.seq (.instr (.readField 0 1))
        (.instr (.drop 0))))

/-- Witness 1 (`decide`): Static checker accepts all four demo programs as closed. -/
theorem witness_checker_accepts_demos :
    checkStmt [] demoUniqueProg = some [] ∧
    checkStmt [] demoSharedCowProg = some [] ∧
    checkStmt [] demoStaticLoopProg = some [] ∧
    checkStmt [] demoFipReuseProg = some [] := by
  decide

/-- Witness 2 (`decide`): Zero-aliasing predicate holds on `demoUniqueProg`, `demoStaticLoopProg`,
    and `demoFipReuseProg`, and is `false` on `demoSharedCowProg`. -/
theorem witness_zero_alias_classification :
    isZeroAliasStmt demoUniqueProg = true ∧
    isZeroAliasStmt demoStaticLoopProg = true ∧
    isZeroAliasStmt demoFipReuseProg = true ∧
    isZeroAliasStmt demoSharedCowProg = false := by
  decide

/-- Witness 3 (`rfl`): `demoUniqueProg` reuses in-place (`cowCopies = 0`, `reuseHits = 1`,
    `allocs = 1`, `frees = 1`, `liveCount = 0`) with exact pure trace `[(1, 77)]`. -/
theorem witness_unique_inplace_reuse_purity :
    (match evalRcStmt initRcState demoUniqueProg, evalPureStmt initPureState demoUniqueProg with
     | .ok s', some p' =>
         s'.trace == p'.trace && s'.trace == [(1, 77)] &&
         s'.cowCopies == 0 && s'.reuseHits == 1 &&
         s'.allocs == 1 && s'.frees == 1 && s'.heap.liveCount == 0
     | _, _ => false) = true := rfl

/-- Witness 4 (`rfl`): `demoSharedCowProg` triggers COW (`cowCopies = 1`), preserves original
    alias `1` at `10`, updates `2` to `99`, matches pure trace `[(1, 10), (1, 99)]`, and frees cleanly. -/
theorem witness_shared_cow_preserves_purity :
    (match evalRcStmt initRcState demoSharedCowProg, evalPureStmt initPureState demoSharedCowProg with
     | .ok s', some p' =>
         s'.trace == p'.trace && s'.trace == [(1, 10), (1, 99)] &&
         s'.cowCopies == 1 && s'.allocs == 2 && s'.frees == 2 && s'.heap.liveCount == 0
     | _, _ => false) = true := rfl

/-- Witness 5 (`rfl`): `demoStaticLoopProg` runs 10 static in-place updates with `0` COW copies,
    `10` reuse hits, `1` total allocation, `1` RC check (only the final `drop`), and trace `[(5, 42)]`. -/
theorem witness_static_elision_loop_zero_cow :
    (match evalRcStmt initRcState demoStaticLoopProg, evalPureStmt initPureState demoStaticLoopProg with
     | .ok s', some p' =>
         s'.trace == p'.trace && s'.trace == [(5, 42)] &&
         s'.rcChecks == 1 && s'.cowCopies == 0 && s'.reuseHits == 10 &&
         s'.allocs == 1 && s'.frees == 1 && s'.heap.liveCount == 0
     | _, _ => false) = true := rfl

/-- Witness 6 (`rfl`): `demoFipReuseProg` runs 4 FIP `resetReuse` iterations with `0` COW copies,
    `4` reuse hits, `1` allocation, `1` free, `liveCount = 0`, and trace `[(9, 200)]`. -/
theorem witness_fip_reset_reuse_zero_alloc :
    (match evalRcStmt initRcState demoFipReuseProg, evalPureStmt initPureState demoFipReuseProg with
     | .ok s', some p' =>
         s'.trace == p'.trace && s'.trace == [(9, 200)] &&
         s'.cowCopies == 0 && s'.reuseHits == 4 &&
         s'.allocs == 1 && s'.frees == 1 && s'.heap.liveCount == 0
     | _, _ => false) = true := rfl

/-! ## Section 11: Zero-Trust Axiom Audit -/

#print axioms unique_rc_implies_no_alias
#print axioms rc_one_update_frame_invariance
#print axioms step_updateField_unique_in_place
#print axioms step_updateInPlaceStatic_refines
#print axioms step_resetReuse_unique_fip
#print axioms evalRcStmt_sound_and_pure
#print axioms closed_program_pure_and_zero_leak
#print axioms zero_memory_errors_under_safe_typing
#print axioms static_unique_loop_zero_alloc_zero_rc_check
#print axioms zero_alias_stmt_zero_cow_copies
#print axioms neg_mutable_place_violates_observational_purity
#print axioms neg_unchecked_inplace_at_rc2_corrupts_sibling
#print axioms neg_stale_rc_under_count_corrupts_alias
#print axioms neg_unconditional_free_on_alias_causes_uaf
#print axioms neg_static_checker_rejects_inplace_on_shared
#print axioms neg_static_checker_rejects_use_after_drop

end ZedVerify.BeyondPerceusZeroAliasUniqueUpdateSound
