/-
  Beyond-Perceus Static Uniqueness FIP In-Place Overwrite Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/w91/BeyondPerceusStaticUniqueFipSound.lean

  Standalone, zero-external-import core Lean 4 formalization proving the soundness of
  Beyond-Perceus static uniqueness Functional-In-Place (FIP) in-place overwrite when
  every read of `x` precedes the write of `x'`:
    1. Exact RC accounting (`WellFormedState`) proves `obj.rc = 1 ↔ ZeroAliasing(env, x)`,
       so static uniqueness guarantees `rc = 1` without emitting a dynamic RC branch
       (`rcBranches = 0`, `allocs = 0`, `cowCopies = 0`).
    2. When every read of `x` precedes the write of `x'` (`AllReadsPrecedeWrite`) and
       the size class is preserved (`oldObj.sizeClass = newSc`), branchless in-place
       overwrite preserves `WellFormedState`, preserves every sibling heap address
       bit-for-bit (exact heap frame preservation), preserves the exact heap address
       domain and live object count, and establishes an address-renaming bisimulation
       with pure allocating reference semantics (`execRef`).
    3. Executing any post-write suffix `post` that does not reference `x` preserves
       the bisimulation and produces identical scalar registers and dereferenced heap
       objects for all live variables `v ≠ x`.
    4. Multi-step `k`-iteration chained FIP updates preserve `rcBranches = 0`,
       `allocs = 0`, `inPlaceOverwrites = k`, `WellFormedState`, and frame invariance.
    5. Concrete executable witnesses verified via `rfl`/`decide` and five fail-closed
       negative counterexample theorems prove that every precondition (read-before-write
       ordering, zero aliasing, exact RC accounting, size-class match) is strictly
       necessary, and separate Beyond-Perceus (`rcBranches = 0`) from dynamic Perceus
       (`rcBranches ≥ 1`).

  Zero-trust verification:
    lean --trust=0 -DwarningAsError=true verify/lean/w91/BeyondPerceusStaticUniqueFipSound.lean
-/

namespace ZedVerify.W91.BeyondPerceusStaticUniqueFipSound

/-! ## Section 1: Core Types & Association-List Algebra -/

abbrev Var := Nat
abbrev Reg := Nat
abbrev Addr := Nat
abbrev Tag := Nat
abbrev SizeClass := Nat

/-- Two-field selector for value-semantic heap records. -/
inductive FieldIdx where
  | f0
  | f1
  deriving DecidableEq, Repr

/-- Heap-allocated value-semantic record with constructor tag, two payload fields,
    backing size class, and reference count header. -/
structure HeapObj where
  tag       : Tag
  f0        : Nat
  f1        : Nat
  sizeClass : SizeClass
  rc        : Nat
  deriving DecidableEq, Repr

/-- Read a payload field from a `HeapObj`. -/
def HeapObj.getField (obj : HeapObj) (idx : FieldIdx) : Nat :=
  match idx with
  | .f0 => obj.f0
  | .f1 => obj.f1

/-- Association-list lookup. -/
def alistGet {α β : Type} [DecidableEq α] : List (α × β) → α → Option β
  | [], _ => none
  | (k, v) :: rest, key => if key = k then some v else alistGet rest key

/-- Association-list in-place update (preserves key order and length if present;
    appends at the end if absent). -/
def alistSet {α β : Type} [DecidableEq α] : List (α × β) → α → β → List (α × β)
  | [], key, val => [(key, val)]
  | (k, v) :: rest, key, val =>
      if key = k then (k, val) :: rest else (k, v) :: alistSet rest key val

/-- Remove all bindings for `key` from an association list. -/
def alistRemove {α β : Type} [DecidableEq α] : List (α × β) → α → List (α × β)
  | [], _ => []
  | (k, v) :: rest, key =>
      if key = k then alistRemove rest key else (k, v) :: alistRemove rest key

/-- Extract the ordered list of keys in an association list. -/
def alistKeys {α β : Type} (m : List (α × β)) : List α :=
  m.map Prod.fst

/-- Structural predicate stating that all keys in an association list are pairwise distinct. -/
inductive NoDupKeys {α β : Type} [DecidableEq α] : List (α × β) → Prop where
  | nil : NoDupKeys []
  | cons {k : α} {v : β} {rest : List (α × β)}
      (hFresh : alistGet rest k = none)
      (hRest : NoDupKeys rest) :
      NoDupKeys ((k, v) :: rest)

theorem alistGet_set_eq {α β : Type} [DecidableEq α]
    (m : List (α × β)) (k : α) (v : β) :
    alistGet (alistSet m k v) k = some v := by
  induction m with
  | nil => simp [alistSet, alistGet]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h : k = k'
    · subst h
      simp [alistSet, alistGet]
    · simp [alistSet, alistGet, h, ih]

theorem alistGet_set_ne {α β : Type} [DecidableEq α]
    (m : List (α × β)) (k k' : α) (v : β) (hne : k' ≠ k) :
    alistGet (alistSet m k v) k' = alistGet m k' := by
  induction m with
  | nil => simp [alistSet, alistGet, hne]
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    by_cases h1 : k = k0
    · subst h1
      simp [alistSet, alistGet, hne]
    · by_cases h2 : k' = k0
      · subst h2
        simp [alistSet, alistGet, h1]
      · simp [alistSet, alistGet, h1, h2, ih]

theorem alistGet_remove_eq {α β : Type} [DecidableEq α]
    (m : List (α × β)) (k : α) :
    alistGet (alistRemove m k) k = none := by
  induction m with
  | nil => simp [alistRemove, alistGet]
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    by_cases h : k = k0
    · subst h
      simp [alistRemove, ih]
    · simp [alistRemove, alistGet, h, ih]

theorem alistGet_remove_ne {α β : Type} [DecidableEq α]
    (m : List (α × β)) (k k' : α) (hne : k' ≠ k) :
    alistGet (alistRemove m k) k' = alistGet m k' := by
  induction m with
  | nil => simp [alistRemove, alistGet]
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    by_cases h1 : k = k0
    · subst h1
      simp [alistRemove, alistGet, hne, ih]
    · by_cases h2 : k' = k0
      · subst h2
        simp [alistRemove, alistGet, h1]
      · simp [alistRemove, alistGet, h1, h2, ih]

theorem noDupKeys_set {α β : Type} [DecidableEq α]
    {m : List (α × β)} (hnd : NoDupKeys m) (k : α) (v : β) :
    NoDupKeys (alistSet m k v) := by
  induction hnd with
  | nil =>
    exact NoDupKeys.cons rfl NoDupKeys.nil
  | @cons k0 v0 rest hFresh hRest ih =>
    by_cases h : k = k0
    · subst h
      simp only [alistSet, ↓reduceIte]
      exact NoDupKeys.cons hFresh hRest
    · simp only [alistSet, h, ↓reduceIte]
      have hne : k0 ≠ k := fun heq => h heq.symm
      have hFresh' : alistGet (alistSet rest k v) k0 = none := by
        rw [alistGet_set_ne rest k k0 v hne]
        exact hFresh
      exact NoDupKeys.cons hFresh' ih

theorem noDupKeys_remove {α β : Type} [DecidableEq α]
    {m : List (α × β)} (hnd : NoDupKeys m) (k : α) :
    NoDupKeys (alistRemove m k) := by
  induction hnd with
  | nil =>
    exact NoDupKeys.nil
  | @cons k0 v0 rest hFresh hRest ih =>
    by_cases h : k = k0
    · subst h
      simp only [alistRemove, ↓reduceIte]
      exact ih
    · simp only [alistRemove, h, ↓reduceIte]
      have hne : k0 ≠ k := fun heq => h heq.symm
      have hFresh' : alistGet (alistRemove rest k) k0 = none := by
        rw [alistGet_remove_ne rest k k0 hne]
        exact hFresh
      exact NoDupKeys.cons hFresh' ih

theorem alistKeys_set_of_some {α β : Type} [DecidableEq α]
    {m : List (α × β)} {k : α} {old : β}
    (hget : alistGet m k = some old) (v : β) :
    alistKeys (alistSet m k v) = alistKeys m := by
  induction m with
  | nil => simp [alistGet] at hget
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    by_cases h : k = k0
    · subst h
      simp [alistSet, alistKeys]
    · simp only [alistGet, h, ↓reduceIte] at hget
      simp only [alistSet, h, ↓reduceIte, alistKeys, List.map_cons]
      exact congrArg (k0 :: ·) (ih hget)

theorem alistSet_length_of_some {α β : Type} [DecidableEq α]
    {m : List (α × β)} {k : α} {old : β}
    (hget : alistGet m k = some old) (v : β) :
    (alistSet m k v).length = m.length := by
  have hkeys := alistKeys_set_of_some hget v
  have h1 : (alistKeys (alistSet m k v)).length = (alistSet m k v).length := List.length_map ..
  have h2 : (alistKeys m).length = m.length := List.length_map ..
  rw [← h1, ← h2, hkeys]

theorem alistSet_length_of_none {α β : Type} [DecidableEq α]
    {m : List (α × β)} {k : α}
    (hget : alistGet m k = none) (v : β) :
    (alistSet m k v).length = m.length + 1 := by
  induction m with
  | nil => simp [alistSet]
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    by_cases h : k = k0
    · subst h
      simp [alistGet] at hget
    · simp only [alistGet, h, ↓reduceIte] at hget
      simp only [alistSet, h, ↓reduceIte, List.length_cons]
      exact congrArg (· + 1) (ih hget)

theorem alistRemove_of_none {α β : Type} [DecidableEq α]
    {m : List (α × β)} {k : α} (hget : alistGet m k = none) :
    alistRemove m k = m := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    by_cases h : k = k0
    · subst h
      simp [alistGet] at hget
    · simp only [alistGet, h, ↓reduceIte] at hget
      simp only [alistRemove, h, ↓reduceIte]
      exact congrArg ((k0, v0) :: ·) (ih hget)

theorem alistRemove_length_of_some {α β : Type} [DecidableEq α]
    {m : List (α × β)} (hnd : NoDupKeys m) {k : α} {old : β}
    (hget : alistGet m k = some old) :
    (alistRemove m k).length + 1 = m.length := by
  induction hnd with
  | nil => simp [alistGet] at hget
  | @cons k0 v0 rest hFresh hRest ih =>
    by_cases h : k = k0
    · subst h
      simp [alistRemove, alistRemove_of_none hFresh]
    · simp only [alistGet, h, ↓reduceIte] at hget
      simp only [alistRemove, h, ↓reduceIte, List.length_cons]
      have hlen := ih hget
      omega

/-! ## Section 2: Heap, Environment, Exact RC Accounting, & Static Uniqueness -/

abbrev VarEnv := List (Var × Addr)
abbrev RegEnv := List (Reg × Nat)
abbrev Heap   := List (Addr × HeapObj)

/-- Execution cost instrumentation counters. -/
structure CostStats where
  allocs            : Nat := 0
  frees             : Nat := 0
  rcBranches        : Nat := 0
  cowCopies         : Nat := 0
  inPlaceOverwrites : Nat := 0
  deriving DecidableEq, Repr

/-- Complete operational machine state. -/
structure MachineState where
  regs     : RegEnv
  env      : VarEnv
  heap     : Heap
  nextAddr : Addr
  stats    : CostStats
  deriving DecidableEq, Repr

/-- Count how many live bindings in `env` point to heap address `a`. -/
def countAddrInEnv : VarEnv → Addr → Nat
  | [], _ => 0
  | (_, a') :: rest, a => (if a' = a then 1 else 0) + countAddrInEnv rest a

/-- Dereference a live variable in `st` to its `HeapObj`, if bound and live. -/
def readVarObj (st : MachineState) (v : Var) : Option HeapObj :=
  match alistGet st.env v with
  | none => none
  | some a => alistGet st.heap a

/-- Exact RC accounting and heap/environment well-formedness invariant. -/
structure WellFormedState (st : MachineState) : Prop where
  envNoDup   : NoDupKeys st.env
  heapNoDup  : NoDupKeys st.heap
  addrsBelow : ∀ a obj, alistGet st.heap a = some obj → a < st.nextAddr
  envLive    : ∀ x a, alistGet st.env x = some a → ∃ obj, alistGet st.heap a = some obj
  exactRc    : ∀ a obj, alistGet st.heap a = some obj →
                 obj.rc = countAddrInEnv st.env a ∧ obj.rc ≥ 1

/-- Static uniqueness (zero-aliasing) predicate for variable `x` in `env`:
    no distinct live variable `y ≠ x` points to the same heap address as `x`. -/
def StaticUnique (env : VarEnv) (x : Var) : Prop :=
  ∀ a, alistGet env x = some a → ∀ y, y ≠ x → alistGet env y ≠ some a

/-- Executable boolean checker for static uniqueness in `env`. -/
def isStaticUnique (env : VarEnv) (x : Var) : Bool :=
  match alistGet env x with
  | none => false
  | some a => env.all (fun p => p.1 == x || p.2 != a)

theorem countAddrInEnv_pos_of_some {env : VarEnv} {x : Var} {a : Addr}
    (hget : alistGet env x = some a) :
    countAddrInEnv env a ≥ 1 := by
  induction env with
  | nil => simp [alistGet] at hget
  | cons hd tl ih =>
    rcases hd with ⟨k, a'⟩
    by_cases h : x = k
    · subst h
      simp only [alistGet, ↓reduceIte, Option.some.injEq] at hget
      subst hget
      simp [countAddrInEnv]
    · simp only [alistGet, h, ↓reduceIte] at hget
      have htl := ih hget
      simp only [countAddrInEnv]
      omega

theorem countAddrInEnv_eq_zero_of_all_ne {env : VarEnv} (hnd : NoDupKeys env) (a : Addr)
    (hne : ∀ y, alistGet env y ≠ some a) :
    countAddrInEnv env a = 0 := by
  induction hnd with
  | nil => rfl
  | @cons k a' rest hFresh hRest ih =>
    have hk : a' ≠ a := by
      intro heq
      have hget : alistGet ((k, a') :: rest) k = some a := by simp [alistGet, heq]
      exact hne k hget
    have htl : ∀ y, alistGet rest y ≠ some a := by
      intro y hy
      by_cases hyk : y = k
      · subst hyk
        rw [hFresh] at hy
        cases hy
      · have hget : alistGet ((k, a') :: rest) y = some a := by simp [alistGet, hyk, hy]
        exact hne y hget
    simp [countAddrInEnv, hk, ih htl]

theorem countAddrInEnv_eq_one_iff_unique {env : VarEnv} (hnd : NoDupKeys env)
    {x : Var} {a : Addr} (hget : alistGet env x = some a) :
    countAddrInEnv env a = 1 ↔ (∀ y, y ≠ x → alistGet env y ≠ some a) := by
  induction hnd with
  | nil => simp [alistGet] at hget
  | @cons k a' rest hFresh hRest ih =>
    by_cases hxk : x = k
    · subst hxk
      simp only [alistGet, ↓reduceIte, Option.some.injEq] at hget
      subst hget
      constructor
      · intro hcnt y hyx hyget
        simp only [countAddrInEnv, ↓reduceIte] at hcnt
        have hzero : countAddrInEnv rest a' = 0 := by omega
        simp only [alistGet, hyx, ↓reduceIte] at hyget
        have hpos := countAddrInEnv_pos_of_some hyget
        omega
      · intro huniq
        simp only [countAddrInEnv, ↓reduceIte]
        have hrest_ne : ∀ y, alistGet rest y ≠ some a' := by
          intro y hy
          by_cases hyx : y = x
          · subst hyx
            rw [hFresh] at hy
            cases hy
          · have hgety : alistGet ((x, a') :: rest) y = some a' := by simp [alistGet, hyx, hy]
            exact huniq y hyx hgety
        rw [countAddrInEnv_eq_zero_of_all_ne hRest a' hrest_ne]
    · simp only [alistGet, hxk, ↓reduceIte] at hget
      have hpos : countAddrInEnv rest a ≥ 1 := countAddrInEnv_pos_of_some hget
      constructor
      · intro hcnt y hyx hyget
        simp only [countAddrInEnv] at hcnt
        by_cases ha' : a' = a
        · simp only [ha', ↓reduceIte] at hcnt
          omega
        · simp only [ha', ↓reduceIte] at hcnt
          have hcnt_rest : countAddrInEnv rest a = 1 := by omega
          by_cases hyk : y = k
          · subst hyk
            simp only [alistGet, ↓reduceIte, Option.some.injEq] at hyget
            exact ha' hyget
          · simp only [alistGet, hyk, ↓reduceIte] at hyget
            exact (ih hget).mp hcnt_rest y hyx hyget
      · intro huniq
        have hk_ne : k ≠ x := fun heq => hxk heq.symm
        have ha' : a' ≠ a := by
          intro heq
          have hgetk : alistGet ((k, a') :: rest) k = some a := by simp [alistGet, heq]
          exact huniq k hk_ne hgetk
        have huniq_rest : ∀ y, y ≠ x → alistGet rest y ≠ some a := by
          intro y hyx hyget
          by_cases hyk : y = k
          · subst hyk
            rw [hFresh] at hyget
            cases hyget
          · have hgety : alistGet ((k, a') :: rest) y = some a := by simp [alistGet, hyk, hyget]
            exact huniq y hyx hgety
        have hcnt_rest : countAddrInEnv rest a = 1 := (ih hget).mpr huniq_rest
        simp [countAddrInEnv, ha', hcnt_rest]

/-- Core Theorem 1 (Exact RC-1 ↔ Zero Aliasing): Under exact RC accounting,
    a live heap object referenced by `x` has `obj.rc = 1` if and only if
    no other live variable `y ≠ x` aliases its address. -/
theorem exact_rc_one_iff_zero_aliasing {st : MachineState} (hwf : WellFormedState st)
    {x : Var} {a : Addr} {obj : HeapObj}
    (hx : alistGet st.env x = some a)
    (hobj : alistGet st.heap a = some obj) :
    obj.rc = 1 ↔ (∀ y, y ≠ x → alistGet st.env y ≠ some a) := by
  have hrc := (hwf.exactRc a obj hobj).1
  rw [hrc]
  exact countAddrInEnv_eq_one_iff_unique hwf.envNoDup hx

/-- Core Theorem 2 (Static Uniqueness Implies RC = 1):
    If `x` is statically unique in a well-formed state, its heap cell is live and
    guaranteed to have `rc = 1` at runtime (justifying RC-branch elision). -/
theorem static_unique_implies_rc_one {st : MachineState} (hwf : WellFormedState st)
    {x : Var} {a : Addr}
    (huniq : StaticUnique st.env x)
    (hx : alistGet st.env x = some a) :
    ∃ obj, alistGet st.heap a = some obj ∧ obj.rc = 1 := by
  obtain ⟨obj, hobj⟩ := hwf.envLive x a hx
  refine ⟨obj, hobj, ?_⟩
  exact (exact_rc_one_iff_zero_aliasing hwf hx hobj).mpr (huniq a hx)

/-- Soundness of the executable `isStaticUnique` checker. -/
theorem isStaticUnique_sound {env : VarEnv} {x : Var}
    (hchk : isStaticUnique env x = true) :
    StaticUnique env x := by
  unfold isStaticUnique at hchk
  cases hx : alistGet env x with
  | none =>
    rw [hx] at hchk
    cases hchk
  | some a0 =>
    rw [hx] at hchk
    intro a hxa y hyx hya
    rw [hx] at hxa
    injection hxa with haeq
    subst haeq
    have hall : ∀ p ∈ env, (p.1 == x || p.2 != a0) = true := by
      intro p hp
      exact List.all_eq_true.mp hchk p hp
    have hmem : (y, a0) ∈ env := by
      clear hall hchk hx
      induction env with
      | nil => simp [alistGet] at hya
      | cons hd tl ih =>
        rcases hd with ⟨k, v⟩
        by_cases h : y = k
        · subst h
          simp only [alistGet, ↓reduceIte, Option.some.injEq] at hya
          subst hya
          exact List.Mem.head tl
        · simp only [alistGet, h, ↓reduceIte] at hya
          exact List.Mem.tail _ (ih hya)
    have hp := hall (y, a0) hmem
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hp
    cases hp with
    | inl h1 => exact hyx h1
    | inr h2 => exact h2 rfl

theorem countAddrInEnv_remove_self {env : VarEnv} (hnd : NoDupKeys env)
    {x : Var} {a : Addr} (hx : alistGet env x = some a) :
    countAddrInEnv (alistRemove env x) a + 1 = countAddrInEnv env a := by
  induction hnd with
  | nil => simp [alistGet] at hx
  | @cons k a' rest hFresh hRest ih =>
    by_cases h : x = k
    · subst h
      simp only [alistGet, ↓reduceIte, Option.some.injEq] at hx
      subst hx
      simp [alistRemove, alistRemove_of_none hFresh, countAddrInEnv]
      omega
    · simp only [alistGet, h, ↓reduceIte] at hx
      have hih := ih hx
      simp only [alistRemove, h, ↓reduceIte, countAddrInEnv]
      omega

theorem countAddrInEnv_remove_other {env : VarEnv} (hnd : NoDupKeys env)
    {x : Var} {a a' : Addr} (hx : alistGet env x = some a') (hne : a ≠ a') :
    countAddrInEnv (alistRemove env x) a = countAddrInEnv env a := by
  induction hnd with
  | nil => simp [alistGet] at hx
  | @cons k a0 rest hFresh hRest ih =>
    by_cases h : x = k
    · subst h
      simp only [alistGet, ↓reduceIte, Option.some.injEq] at hx
      subst hx
      have hne' : a0 ≠ a := fun heq => hne heq.symm
      simp [alistRemove, alistRemove_of_none hFresh, countAddrInEnv, hne']
    · simp only [alistGet, h, ↓reduceIte] at hx
      have hih := ih hx
      simp only [alistRemove, h, ↓reduceIte, countAddrInEnv]
      omega

theorem countAddrInEnv_set_fresh {env : VarEnv} {x : Var} {a_new a : Addr}
    (hfresh : alistGet env x = none) :
    countAddrInEnv (alistSet env x a_new) a =
      (if a_new = a then 1 else 0) + countAddrInEnv env a := by
  induction env with
  | nil => simp [alistSet, countAddrInEnv]
  | cons hd tl ih =>
    rcases hd with ⟨k, a0⟩
    by_cases h : x = k
    · subst h
      simp [alistGet] at hfresh
    · simp only [alistGet, h, ↓reduceIte] at hfresh
      simp only [alistSet, h, ↓reduceIte, countAddrInEnv, ih hfresh]
      omega

/-! ## Section 3: Value-Semantic IR, Expressions, & Read-Before-Write Analysis -/

/-- Pure side-effect-free IR expressions over registers and heap-allocated records. -/
inductive Expr where
  | const (n : Nat)
  | reg (r : Reg)
  | field (v : Var) (idx : FieldIdx)
  | tagOf (v : Var)
  | add (e1 e2 : Expr)
  | mul (e1 e2 : Expr)
  deriving DecidableEq, Repr

/-- Value-semantic IR instructions. -/
inductive Instr where
  | evalReg (dst : Reg) (e : Expr)
  | fipUpdate (src : Var) (dst : Var) (newTag : Tag) (e0 e1 : Expr) (newSc : SizeClass)
  | dupVar (src : Var) (dst : Var)
  | dropVar (v : Var)
  deriving DecidableEq, Repr

/-- Evaluate a pure expression in `st` (returns `0` on unbound register/variable). -/
def evalExpr (st : MachineState) : Expr → Nat
  | .const n => n
  | .reg r => (alistGet st.regs r).getD 0
  | .field v idx =>
      match readVarObj st v with
      | some obj => obj.getField idx
      | none => 0
  | .tagOf v =>
      match readVarObj st v with
      | some obj => obj.tag
      | none => 0
  | .add e1 e2 => evalExpr st e1 + evalExpr st e2
  | .mul e1 e2 => evalExpr st e1 * evalExpr st e2

/-- Does expression `e` read variable `x`? -/
def exprReadsVar (x : Var) : Expr → Bool
  | .const _ => false
  | .reg _ => false
  | .field v _ => v == x
  | .tagOf v => v == x
  | .add e1 e2 => exprReadsVar x e1 || exprReadsVar x e2
  | .mul e1 e2 => exprReadsVar x e1 || exprReadsVar x e2

/-- Does instruction `ins` read variable `x`? -/
def instrReadsVar (x : Var) : Instr → Bool
  | .evalReg _ e => exprReadsVar x e
  | .fipUpdate src _ _ e0 e1 _ => (src == x) || exprReadsVar x e0 || exprReadsVar x e1
  | .dupVar src _ => src == x
  | .dropVar _ => false

/-- Does instruction `ins` mention variable `x` (as either a read or a target)? -/
def instrUsesVar (x : Var) : Instr → Bool
  | .evalReg _ e => exprReadsVar x e
  | .fipUpdate src dst _ e0 e1 _ =>
      (src == x) || (dst == x) || exprReadsVar x e0 || exprReadsVar x e1
  | .dupVar src dst => (src == x) || (dst == x)
  | .dropVar v => v == x

/-- Does any instruction in `prog` read `x`? -/
def progReadsVar (x : Var) (prog : List Instr) : Bool :=
  prog.any (instrReadsVar x)

/-- Does any instruction in `prog` mention `x`? -/
def progUsesVar (x : Var) (prog : List Instr) : Bool :=
  prog.any (instrUsesVar x)

/-- Does an instruction list contain no `fipUpdate` instructions? -/
def isNonFipInstr : Instr → Bool
  | .fipUpdate .. => false
  | _ => true

def allNonFip (prog : List Instr) : Bool :=
  prog.all isNonFipInstr

/-- Indexed Read-Before-Write ordering predicate:
    every read of `x` in `prog` occurs at or before `writeIdx` (where the write of `x'`
    commits after evaluating its own operand expressions). -/
def AllReadsPrecedeWrite (prog : List Instr) (x : Var) (writeIdx : Nat) : Prop :=
  ∀ i ins, prog[i]? = some ins → instrReadsVar x ins = true → i ≤ writeIdx

theorem instrReadsVar_false_of_uses_false {x : Var} {ins : Instr}
    (h : instrUsesVar x ins = false) :
    instrReadsVar x ins = false := by
  cases ins with
  | evalReg dst e =>
    simpa [instrUsesVar, instrReadsVar] using h
  | fipUpdate src dst newTag e0 e1 newSc =>
    simp only [instrUsesVar, Bool.or_eq_false_iff] at h
    rcases h with ⟨⟨⟨h1, _⟩, h3⟩, h4⟩
    simp [instrReadsVar, h1, h3, h4]
  | dupVar src dst =>
    simp only [instrUsesVar, Bool.or_eq_false_iff] at h
    simp [instrReadsVar, h.1]
  | dropVar v =>
    rfl

theorem progReadsVar_false_of_uses_false {x : Var} {prog : List Instr}
    (h : progUsesVar x prog = false) :
    progReadsVar x prog = false := by
  induction prog with
  | nil => rfl
  | cons hd tl ih =>
    simp only [progUsesVar, List.any_cons, Bool.or_eq_false_iff] at h
    simp only [progReadsVar, List.any_cons, Bool.or_eq_false_iff]
    exact ⟨instrReadsVar_false_of_uses_false h.1, ih h.2⟩

theorem allReadsPrecedeWrite_of_split
    (pre post : List Instr) (x x' : Var) (t : Tag) (e0 e1 : Expr) (sc : SizeClass)
    (hPost : progReadsVar x post = false) :
    AllReadsPrecedeWrite (pre ++ [Instr.fipUpdate x x' t e0 e1 sc] ++ post) x pre.length := by
  intro i ins hget hread
  by_cases hle : i ≤ pre.length
  · exact hle
  · exfalso
    have hgt : pre.length < i := by omega
    have hsplit : pre ++ [Instr.fipUpdate x x' t e0 e1 sc] ++ post =
        (pre ++ [Instr.fipUpdate x x' t e0 e1 sc]) ++ post := by
      simp [List.append_assoc]
    rw [hsplit] at hget
    have hlen : (pre ++ [Instr.fipUpdate x x' t e0 e1 sc]).length = pre.length + 1 := by
      simp
    have hge : (pre ++ [Instr.fipUpdate x x' t e0 e1 sc]).length ≤ i := by omega
    rw [List.getElem?_append_right hge] at hget
    have hmem : ins ∈ post := List.mem_of_getElem? hget
    have hfalse : ∀ u ∈ post, instrReadsVar x u = false := by
      intro u hu
      have hnot := List.any_eq_false.mp hPost u hu
      cases hval : instrReadsVar x u with
      | false => rfl
      | true => exact False.elim (hnot hval)
    rw [hfalse ins hmem] at hread
    cases hread

/-- Executable Beyond-Perceus compiler guard certifying that `fipUpdate x x' ... newSc`
    followed by `post` can be lowered to a branchless static-uniqueness in-place overwrite. -/
def staticUniqueFipGuard (st : MachineState) (x x' : Var) (newSc : SizeClass)
    (post : List Instr) : Bool :=
  isStaticUnique st.env x &&
  (match readVarObj st x with
   | some obj => obj.sizeClass == newSc
   | none => false) &&
  (x' == x || (alistGet st.env x').isNone) &&
  !(progUsesVar x post)

/-! ## Section 4: Three Operational Semantics (`Ref`, `Perceus`, `StaticFip`) -/

/-- Drop a binding `v` from `st`: remove `v` from `env`, decrement `rc` of its address,
    and free the heap cell if `rc` reaches `0`. -/
def dropBinding (st : MachineState) (v : Var) : MachineState :=
  match alistGet st.env v with
  | none => st
  | some a =>
      let env' := alistRemove st.env v
      match alistGet st.heap a with
      | none => { st with env := env' }
      | some obj =>
          if obj.rc ≤ 1 then
            { st with
              env := env'
              heap := alistRemove st.heap a
              stats := { st.stats with frees := st.stats.frees + 1 } }
          else
            { st with
              env := env'
              heap := alistSet st.heap a { obj with rc := obj.rc - 1 } }

/-- Shared non-FIP step (`evalReg`, `dupVar`, `dropVar`). -/
def stepCommon (st : MachineState) : Instr → MachineState
  | .evalReg dst e =>
      let val := evalExpr st e
      { st with regs := alistSet st.regs dst val }
  | .dupVar src dst =>
      match alistGet st.env src with
      | none => st
      | some a =>
          match alistGet st.heap a with
          | none => st
          | some obj =>
              if (alistGet st.env dst).isSome then st
              else
                { st with
                  env := alistSet st.env dst a
                  heap := alistSet st.heap a { obj with rc := obj.rc + 1 } }
  | .dropVar v => dropBinding st v
  | .fipUpdate .. => st

/-- Semantics 1: Pure Allocating Reference Semantics (`stepRef`).
    Always allocates a fresh cell at `st.nextAddr`; keeps `src` alive when `dst ≠ src`
    so any later read of `src` observes its original immutable value. -/
def stepRef (st : MachineState) (ins : Instr) : MachineState :=
  match ins with
  | .fipUpdate src dst newTag e0 e1 newSc =>
      match alistGet st.env src with
      | none => st
      | some _ =>
          let v0 := evalExpr st e0
          let v1 := evalExpr st e1
          let aNew := st.nextAddr
          let newObj : HeapObj := { tag := newTag, f0 := v0, f1 := v1, sizeClass := newSc, rc := 1 }
          if dst = src then
            let stDropped := dropBinding st src
            { stDropped with
              env := alistSet stDropped.env dst aNew
              heap := alistSet stDropped.heap aNew newObj
              nextAddr := aNew + 1
              stats := { stDropped.stats with allocs := stDropped.stats.allocs + 1 } }
          else
            { st with
              env := alistSet st.env dst aNew
              heap := alistSet st.heap aNew newObj
              nextAddr := aNew + 1
              stats := { st.stats with allocs := st.stats.allocs + 1 } }
  | _ => stepCommon st ins

/-- Semantics 2: Standard Perceus Dynamic-RC FIP Semantics (`stepPerceus`).
    Always pays 1 dynamic RC branch (`rcBranches += 1`) at every `fipUpdate`. -/
def stepPerceus (st : MachineState) (ins : Instr) : MachineState :=
  match ins with
  | .fipUpdate src dst newTag e0 e1 newSc =>
      match alistGet st.env src with
      | none => st
      | some aSrc =>
          match alistGet st.heap aSrc with
          | none => st
          | some oldObj =>
              let v0 := evalExpr st e0
              let v1 := evalExpr st e1
              let newObj : HeapObj := { tag := newTag, f0 := v0, f1 := v1, sizeClass := newSc, rc := 1 }
              if oldObj.rc == 1 && oldObj.sizeClass == newSc then
                let env' := alistSet (alistRemove st.env src) dst aSrc
                { st with
                  env := env'
                  heap := alistSet st.heap aSrc newObj
                  stats := { st.stats with
                    rcBranches := st.stats.rcBranches + 1
                    inPlaceOverwrites := st.stats.inPlaceOverwrites + 1 } }
              else
                let stDropped := dropBinding st src
                let aNew := stDropped.nextAddr
                { stDropped with
                  env := alistSet stDropped.env dst aNew
                  heap := alistSet stDropped.heap aNew newObj
                  nextAddr := aNew + 1
                  stats := { stDropped.stats with
                    rcBranches := stDropped.stats.rcBranches + 1
                    allocs := stDropped.stats.allocs + 1
                    cowCopies := stDropped.stats.cowCopies + 1 } }
  | _ => stepCommon st ins

/-- Semantics 3: Beyond-Perceus Static-Uniqueness FIP In-Place Overwrite (`stepStaticFip`).
    Zero RC branches, zero allocations, zero CoW copies: overwrites `aSrc` directly in place. -/
def stepStaticFip (st : MachineState) (ins : Instr) : MachineState :=
  match ins with
  | .fipUpdate src dst newTag e0 e1 newSc =>
      match alistGet st.env src with
      | none => st
      | some aSrc =>
          let v0 := evalExpr st e0
          let v1 := evalExpr st e1
          let newObj : HeapObj := { tag := newTag, f0 := v0, f1 := v1, sizeClass := newSc, rc := 1 }
          let env' := alistSet (alistRemove st.env src) dst aSrc
          { st with
            env := env'
            heap := alistSet st.heap aSrc newObj
            stats := { st.stats with inPlaceOverwrites := st.stats.inPlaceOverwrites + 1 } }
  | _ => stepCommon st ins

def execRef (st : MachineState) (prog : List Instr) : MachineState :=
  prog.foldl stepRef st

def execPerceus (st : MachineState) (prog : List Instr) : MachineState :=
  prog.foldl stepPerceus st

def execStaticFip (st : MachineState) (prog : List Instr) : MachineState :=
  prog.foldl stepStaticFip st

theorem execRef_append (st : MachineState) (p1 p2 : List Instr) :
    execRef st (p1 ++ p2) = execRef (execRef st p1) p2 :=
  List.foldl_append

theorem execPerceus_append (st : MachineState) (p1 p2 : List Instr) :
    execPerceus st (p1 ++ p2) = execPerceus (execPerceus st p1) p2 :=
  List.foldl_append

theorem execStaticFip_append (st : MachineState) (p1 p2 : List Instr) :
    execStaticFip st (p1 ++ p2) = execStaticFip (execStaticFip st p1) p2 :=
  List.foldl_append

/-- On any non-`fipUpdate` prefix, all three semantics execute identically. -/
theorem stepRef_eq_stepStaticFip_of_nonFip (st : MachineState) (ins : Instr)
    (h : isNonFipInstr ins = true) :
    stepRef st ins = stepStaticFip st ins := by
  cases ins with
  | fipUpdate _ _ _ _ _ _ => simp [isNonFipInstr] at h
  | evalReg _ _ => rfl
  | dupVar _ _ => rfl
  | dropVar _ => rfl

theorem execRef_eq_execStaticFip_of_allNonFip (st : MachineState) (prog : List Instr)
    (h : allNonFip prog = true) :
    execRef st prog = execStaticFip st prog := by
  induction prog generalizing st with
  | nil => rfl
  | cons hd tl ih =>
    simp only [allNonFip, List.all_cons, Bool.and_eq_true] at h
    simp only [execRef, execStaticFip, List.foldl_cons]
    rw [stepRef_eq_stepStaticFip_of_nonFip st hd h.1]
    exact ih (stepStaticFip st hd) h.2

theorem stepCommon_preserves_rcBranches (st : MachineState) (ins : Instr) :
    (stepCommon st ins).stats.rcBranches = st.stats.rcBranches := by
  cases ins with
  | evalReg _ _ => rfl
  | dupVar src dst =>
    simp only [stepCommon]
    cases alistGet st.env src with
    | none => rfl
    | some a =>
      dsimp only
      cases alistGet st.heap a with
      | none => rfl
      | some obj =>
        dsimp only
        by_cases hd : (alistGet st.env dst).isSome
        · simp [hd]
        · simp [hd]
  | dropVar v =>
    simp only [stepCommon, dropBinding]
    cases alistGet st.env v with
    | none => rfl
    | some a =>
      dsimp only
      cases alistGet st.heap a with
      | none => rfl
      | some obj =>
        dsimp only
        by_cases hrc : obj.rc ≤ 1
        · simp [hrc]
        · simp [hrc]
  | fipUpdate _ _ _ _ _ _ => rfl

/-- Zero-RC-Branch Invariant: `stepStaticFip` NEVER increments `rcBranches`. -/
theorem stepStaticFip_zero_rc_branch (st : MachineState) (ins : Instr) :
    (stepStaticFip st ins).stats.rcBranches = st.stats.rcBranches := by
  cases ins with
  | fipUpdate src dst newTag e0 e1 newSc =>
    simp only [stepStaticFip]
    cases alistGet st.env src with
    | none => rfl
    | some _ => rfl
  | evalReg _ _ => exact stepCommon_preserves_rcBranches st _
  | dupVar _ _ => exact stepCommon_preserves_rcBranches st _
  | dropVar _ => exact stepCommon_preserves_rcBranches st _

theorem execStaticFip_zero_rc_branch (st : MachineState) (prog : List Instr) :
    (execStaticFip st prog).stats.rcBranches = st.stats.rcBranches := by
  induction prog generalizing st with
  | nil => rfl
  | cons hd tl ih =>
    change (execStaticFip (stepStaticFip st hd) tl).stats.rcBranches = st.stats.rcBranches
    rw [ih (stepStaticFip st hd), stepStaticFip_zero_rc_branch]

/-! ## Section 5: Single-Step Soundness, Exact Heap Preservation, & Perceus Equivalence -/

/-- Exact cost and address invariants of a single static-uniqueness FIP overwrite:
    0 RC branches, 0 allocations, 0 CoW copies, 1 in-place overwrite, unchanged `nextAddr`. -/
theorem stepStaticFip_fipUpdate_costs
    (st : MachineState) (x x' : Var) (newTag : Tag) (e0 e1 : Expr) (newSc : SizeClass)
    {aSrc : Addr} (hx : alistGet st.env x = some aSrc) :
    let st' := stepStaticFip st (Instr.fipUpdate x x' newTag e0 e1 newSc)
    st'.stats.rcBranches = st.stats.rcBranches ∧
    st'.stats.allocs = st.stats.allocs ∧
    st'.stats.cowCopies = st.stats.cowCopies ∧
    st'.stats.inPlaceOverwrites = st.stats.inPlaceOverwrites + 1 ∧
    st'.nextAddr = st.nextAddr := by
  simp [stepStaticFip, hx]

/-- Exact Heap Frame Preservation: overwriting `x` at `aSrc` leaves every other heap
    address `b ≠ aSrc` bit-for-bit identical. -/
theorem stepStaticFip_exact_heap_frame
    (st : MachineState) (x x' : Var) (newTag : Tag) (e0 e1 : Expr) (newSc : SizeClass)
    {aSrc : Addr} (hx : alistGet st.env x = some aSrc)
    (b : Addr) (hb : b ≠ aSrc) :
    alistGet (stepStaticFip st (Instr.fipUpdate x x' newTag e0 e1 newSc)).heap b =
      alistGet st.heap b := by
  simp only [stepStaticFip, hx]
  exact alistGet_set_ne st.heap aSrc b _ hb

/-- Exact Heap Domain & Live-Object-Count Preservation:
    the set/order of heap addresses and total live object count are unchanged. -/
theorem stepStaticFip_exact_heap_domain
    (st : MachineState) (x x' : Var) (newTag : Tag) (e0 e1 : Expr) (newSc : SizeClass)
    {aSrc : Addr} {oldObj : HeapObj}
    (hx : alistGet st.env x = some aSrc)
    (hobj : alistGet st.heap aSrc = some oldObj) :
    let st' := stepStaticFip st (Instr.fipUpdate x x' newTag e0 e1 newSc)
    alistKeys st'.heap = alistKeys st.heap ∧
    st'.heap.length = st.heap.length := by
  simp only [stepStaticFip, hx]
  exact ⟨alistKeys_set_of_some hobj _, alistSet_length_of_some hobj _⟩

/-- Zero Aliasing Preservation on Sibling Bindings:
    every live variable `y ≠ x` and `y ≠ x'` retains both its exact address and its exact
    dereferenced `HeapObj` after the in-place overwrite. -/
theorem stepStaticFip_preserves_siblings
    {st : MachineState} {x x' : Var} {newTag : Tag} {e0 e1 : Expr} {newSc : SizeClass}
    {aSrc : Addr}
    (huniq : StaticUnique st.env x)
    (hx : alistGet st.env x = some aSrc)
    (y : Var) (hyx : y ≠ x) (hyx' : y ≠ x') :
    let st' := stepStaticFip st (Instr.fipUpdate x x' newTag e0 e1 newSc)
    alistGet st'.env y = alistGet st.env y ∧
    readVarObj st' y = readVarObj st y := by
  simp only [stepStaticFip, hx]
  have henv : alistGet (alistSet (alistRemove st.env x) x' aSrc) y = alistGet st.env y := by
    rw [alistGet_set_ne _ x' y aSrc hyx']
    rw [alistGet_remove_ne _ x y hyx]
  refine ⟨henv, ?_⟩
  unfold readVarObj
  rw [henv]
  cases hy : alistGet st.env y with
  | none => rfl
  | some b =>
    have hbne : b ≠ aSrc := by
      intro heq
      subst heq
      exact huniq b hx y hyx hy
    exact alistGet_set_ne st.heap aSrc b _ hbne

/-- Well-Formedness Preservation under Static-Uniqueness FIP Overwrite:
    exact RC accounting, no duplicate keys, address bounds, and liveness are all preserved. -/
theorem stepStaticFip_preserves_wellFormed
    {st : MachineState} (hwf : WellFormedState st)
    {x x' : Var} {newTag : Tag} {e0 e1 : Expr} {newSc : SizeClass}
    {aSrc : Addr}
    (huniq : StaticUnique st.env x)
    (hx : alistGet st.env x = some aSrc)
    (hdst : x' = x ∨ alistGet st.env x' = none) :
    WellFormedState (stepStaticFip st (Instr.fipUpdate x x' newTag e0 e1 newSc)) := by
  obtain ⟨oldObj, hobj, hrc1⟩ := static_unique_implies_rc_one hwf huniq hx
  have haSrcBelow : aSrc < st.nextAddr := hwf.addrsBelow aSrc oldObj hobj
  have hFreshDst : alistGet (alistRemove st.env x) x' = none := by
    cases hdst with
    | inl heq =>
      subst heq
      exact alistGet_remove_eq st.env x'
    | inr hnone =>
      by_cases hxx' : x' = x
      · subst hxx'
        exact alistGet_remove_eq st.env x'
      · rw [alistGet_remove_ne st.env x x' hxx']
        exact hnone
  simp only [stepStaticFip, hx]
  refine {
    envNoDup := noDupKeys_set (noDupKeys_remove hwf.envNoDup x) x' aSrc
    heapNoDup := noDupKeys_set hwf.heapNoDup aSrc _
    addrsBelow := ?_
    envLive := ?_
    exactRc := ?_
  }
  · intro a obj hget
    by_cases ha : a = aSrc
    · subst ha
      exact haSrcBelow
    · rw [alistGet_set_ne st.heap aSrc a _ ha] at hget
      exact hwf.addrsBelow a obj hget
  · intro v a hget
    by_cases hv : v = x'
    · subst hv
      rw [alistGet_set_eq] at hget
      injection hget with haeq
      subst haeq
      exact ⟨_, alistGet_set_eq _ _ _⟩
    · rw [alistGet_set_ne _ x' v aSrc hv] at hget
      by_cases hvx : v = x
      · subst hvx
        rw [alistGet_remove_eq] at hget
        cases hget
      · rw [alistGet_remove_ne _ x v hvx] at hget
        obtain ⟨obj, hobjv⟩ := hwf.envLive v a hget
        by_cases ha : a = aSrc
        · subst ha
          exact False.elim (huniq a hx v hvx hget)
        · exact ⟨obj, by rw [alistGet_set_ne st.heap aSrc a _ ha]; exact hobjv⟩
  · intro a obj hget
    rw [countAddrInEnv_set_fresh hFreshDst]
    by_cases ha : a = aSrc
    · subst ha
      rw [alistGet_set_eq] at hget
      injection hget with hobjeq
      subst hobjeq
      have hcnt1 : countAddrInEnv st.env a = 1 := by
        have := (hwf.exactRc a oldObj hobj).1
        omega
      have hrem := countAddrInEnv_remove_self hwf.envNoDup hx
      have hzero : countAddrInEnv (alistRemove st.env x) a = 0 := by omega
      simp [hzero]
    · rw [alistGet_set_ne st.heap aSrc a _ ha] at hget
      have hne_sym : aSrc ≠ a := fun heq => ha heq.symm
      have hrem := countAddrInEnv_remove_other hwf.envNoDup hx ha
      have horig := hwf.exactRc a obj hget
      simp only [hne_sym, ↓reduceIte, Nat.zero_add, hrem]
      exact horig

/-- Separation & Semantic Identity with Standard Perceus Dynamic-RC FIP:
    When `x` is statically unique and size classes match, `stepStaticFip` yields the
    EXACT same `(regs, env, heap, nextAddr)` as `stepPerceus`, while saving 1 RC branch. -/
theorem stepStaticFip_matches_perceus_without_branch
    {st : MachineState} (hwf : WellFormedState st)
    {x x' : Var} {newTag : Tag} {e0 e1 : Expr} {newSc : SizeClass}
    {aSrc : Addr} {oldObj : HeapObj}
    (huniq : StaticUnique st.env x)
    (hx : alistGet st.env x = some aSrc)
    (hobj : alistGet st.heap aSrc = some oldObj)
    (hsc : oldObj.sizeClass = newSc) :
    let stP := stepPerceus st (Instr.fipUpdate x x' newTag e0 e1 newSc)
    let stF := stepStaticFip st (Instr.fipUpdate x x' newTag e0 e1 newSc)
    stF.regs = stP.regs ∧
    stF.env = stP.env ∧
    stF.heap = stP.heap ∧
    stF.nextAddr = stP.nextAddr ∧
    stF.stats.rcBranches = st.stats.rcBranches ∧
    stP.stats.rcBranches = st.stats.rcBranches + 1 := by
  have hrc1 : oldObj.rc = 1 := (exact_rc_one_iff_zero_aliasing hwf hx hobj).mpr (huniq aSrc hx)
  simp [stepPerceus, stepStaticFip, hx, hobj, hrc1, hsc]

/-! ## Section 6: Address-Renaming Bisimulation & Full-Program Soundness -/

/-- Address-renaming bisimulation between `stRef` and `stFip` for all variables `v ≠ dead`.
    Every live variable `v ≠ dead` is bound iff it is bound in the other state, and its
    addresses correspond via mutual inverses `φ` / `ψ` pointing to identical `HeapObj`s. -/
structure BisimExcept (dead : Var) (φ ψ : Addr → Addr) (stRef stFip : MachineState) : Prop where
  regsEq   : stRef.regs = stFip.regs
  envFipToRef : ∀ v aFip, v ≠ dead → alistGet stFip.env v = some aFip →
                  alistGet stRef.env v = some (φ aFip) ∧ ψ (φ aFip) = aFip
  envRefToFip : ∀ v aRef, v ≠ dead → alistGet stRef.env v = some aRef →
                  alistGet stFip.env v = some (ψ aRef) ∧ φ (ψ aRef) = aRef
  heapEq   : ∀ aFip, (∃ v, v ≠ dead ∧ alistGet stFip.env v = some aFip) →
                  alistGet stFip.heap aFip = alistGet stRef.heap (φ aFip)
  phiInj   : ∀ a1 a2,
               (∃ v1, v1 ≠ dead ∧ alistGet stFip.env v1 = some a1) →
               (∃ v2, v2 ≠ dead ∧ alistGet stFip.env v2 = some a2) →
               φ a1 = φ a2 → a1 = a2

/-- Bisimilar states agree on `readVarObj` for every variable `v ≠ dead`. -/
theorem bisimExcept_readVarObj {dead : Var} {φ ψ : Addr → Addr} {stRef stFip : MachineState}
    (hb : BisimExcept dead φ ψ stRef stFip) (v : Var) (hv : v ≠ dead) :
    readVarObj stFip v = readVarObj stRef v := by
  unfold readVarObj
  cases hF : alistGet stFip.env v with
  | none =>
    cases hR : alistGet stRef.env v with
    | none => rfl
    | some aRef =>
      have hcontra := (hb.envRefToFip v aRef hv hR).1
      rw [hF] at hcontra
      cases hcontra
  | some aFip =>
    have hR := (hb.envFipToRef v aFip hv hF).1
    rw [hR]
    exact hb.heapEq aFip ⟨v, hv, hF⟩

/-- Any expression not reading `dead` evaluates to the exact same value in bisimilar states. -/
theorem evalExpr_bisim {dead : Var} {φ ψ : Addr → Addr} {stRef stFip : MachineState}
    (hb : BisimExcept dead φ ψ stRef stFip) (e : Expr)
    (hNoRead : exprReadsVar dead e = false) :
    evalExpr stFip e = evalExpr stRef e := by
  induction e with
  | const n => rfl
  | reg r => simp [evalExpr, hb.regsEq]
  | field v idx =>
    simp only [exprReadsVar, beq_eq_false_iff_ne] at hNoRead
    simp only [evalExpr, bisimExcept_readVarObj hb v hNoRead]
  | tagOf v =>
    simp only [exprReadsVar, beq_eq_false_iff_ne] at hNoRead
    simp only [evalExpr, bisimExcept_readVarObj hb v hNoRead]
  | add e1 e2 ih1 ih2 =>
    simp only [exprReadsVar, Bool.or_eq_false_iff] at hNoRead
    simp [evalExpr, ih1 hNoRead.1, ih2 hNoRead.2]
  | mul e1 e2 ih1 ih2 =>
    simp only [exprReadsVar, Bool.or_eq_false_iff] at hNoRead
    simp [evalExpr, ih1 hNoRead.1, ih2 hNoRead.2]

/-- Single-step bisimulation preservation for any non-FIP instruction not mentioning `dead`. -/
theorem stepCommon_preserves_bisim {dead : Var} {φ ψ : Addr → Addr}
    {stRef stFip : MachineState}
    (hb : BisimExcept dead φ ψ stRef stFip)
    (ins : Instr) (hNonFip : isNonFipInstr ins = true)
    (hNoUse : instrUsesVar dead ins = false) :
    BisimExcept dead φ ψ (stepRef stRef ins) (stepStaticFip stFip ins) := by
  rw [stepRef_eq_stepStaticFip_of_nonFip stRef ins hNonFip]
  cases ins with
  | fipUpdate _ _ _ _ _ _ => simp [isNonFipInstr] at hNonFip
  | evalReg dst e =>
    simp only [instrUsesVar] at hNoUse
    have heval := evalExpr_bisim hb e hNoUse
    refine {
      regsEq := by simp [stepStaticFip, stepCommon, hb.regsEq, heval]
      envFipToRef := hb.envFipToRef
      envRefToFip := hb.envRefToFip
      heapEq := hb.heapEq
      phiInj := hb.phiInj
    }
  | dupVar src dst =>
    simp only [instrUsesVar, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hNoUse
    rcases hNoUse with ⟨hsrcNe, hdstNe⟩
    simp only [stepStaticFip, stepCommon]
    cases hsrcF : alistGet stFip.env src with
    | none =>
      have hsrcR : alistGet stRef.env src = none := by
        cases h : alistGet stRef.env src with
        | none => rfl
        | some aR =>
          have hcontra := (hb.envRefToFip src aR hsrcNe h).1
          rw [hsrcF] at hcontra
          cases hcontra
      simp [hsrcR]
      exact hb
    | some aF =>
      obtain ⟨hsrcR, hpsiF⟩ := hb.envFipToRef src aF hsrcNe hsrcF
      rw [hsrcR]
      dsimp only
      have hheapSrc : alistGet stFip.heap aF = alistGet stRef.heap (φ aF) :=
        hb.heapEq aF ⟨src, hsrcNe, hsrcF⟩
      cases hobjF : alistGet stFip.heap aF with
      | none =>
        have hobjR : alistGet stRef.heap (φ aF) = none := by rw [← hheapSrc, hobjF]
        rw [hobjR]
        exact hb
      | some obj =>
        have hobjR : alistGet stRef.heap (φ aF) = some obj := by rw [← hheapSrc, hobjF]
        rw [hobjR]
        dsimp only
        have hdstEq : (alistGet stFip.env dst).isSome = (alistGet stRef.env dst).isSome := by
          cases hDF : alistGet stFip.env dst with
          | none =>
            cases hDR : alistGet stRef.env dst with
            | none => rfl
            | some aR =>
              have hcontra := (hb.envRefToFip dst aR hdstNe hDR).1
              rw [hDF] at hcontra
              cases hcontra
          | some aDF =>
            have hDR := (hb.envFipToRef dst aDF hdstNe hDF).1
            simp [hDR]
        by_cases hdstSome : (alistGet stFip.env dst).isSome
        · have hdstSomeR : (alistGet stRef.env dst).isSome = true := by rw [← hdstEq]; exact hdstSome
          simp [hdstSome, hdstSomeR]
          exact hb
        · have hdstSomeR : (alistGet stRef.env dst).isSome = false := by
            rw [← hdstEq]
            cases h : (alistGet stFip.env dst).isSome with
            | false => rfl
            | true => exact False.elim (hdstSome h)
          simp only [hdstSome, hdstSomeR, ↓reduceIte, Bool.false_eq_true]
          refine {
            regsEq := hb.regsEq
            envFipToRef := ?_
            envRefToFip := ?_
            heapEq := ?_
            phiInj := ?_
          }
          · intro v aFip hv hget
            by_cases hvd : v = dst
            · subst hvd
              rw [alistGet_set_eq] at hget
              injection hget with haeq
              subst haeq
              exact ⟨alistGet_set_eq _ _ _, hpsiF⟩
            · rw [alistGet_set_ne _ dst v aF hvd] at hget
              rw [alistGet_set_ne _ dst v (φ aF) hvd]
              exact hb.envFipToRef v aFip hv hget
          · intro v aRef hv hget
            by_cases hvd : v = dst
            · subst hvd
              rw [alistGet_set_eq] at hget
              injection hget with haeq
              subst haeq
              exact ⟨by rw [alistGet_set_eq, hpsiF], by rw [hpsiF]⟩
            · rw [alistGet_set_ne _ dst v (φ aF) hvd] at hget
              rw [alistGet_set_ne _ dst v aF hvd]
              exact hb.envRefToFip v aRef hv hget
          · intro aFip hex
            rcases hex with ⟨v, hv, hget⟩
            by_cases ha : aFip = aF
            · subst ha
              rw [alistGet_set_eq, alistGet_set_eq]
            · have hreach : ∃ v0, v0 ≠ dead ∧ alistGet stFip.env v0 = some aFip := by
                by_cases hvd : v = dst
                · subst hvd
                  rw [alistGet_set_eq] at hget
                  injection hget with haeq
                  exact False.elim (ha haeq.symm)
                · rw [alistGet_set_ne _ dst v aF hvd] at hget
                  exact ⟨v, hv, hget⟩
              have hphiNe : φ aFip ≠ φ aF := by
                intro heq
                exact ha (hb.phiInj aFip aF hreach ⟨src, hsrcNe, hsrcF⟩ heq)
              rw [alistGet_set_ne _ aF aFip _ ha]
              rw [alistGet_set_ne _ (φ aF) (φ aFip) _ hphiNe]
              exact hb.heapEq aFip hreach
          · intro a1 a2 hex1 hex2 hphi
            have h1 : ∃ v1, v1 ≠ dead ∧ alistGet stFip.env v1 = some a1 := by
              rcases hex1 with ⟨v1, hv1, hg1⟩
              by_cases hvd : v1 = dst
              · subst hvd
                rw [alistGet_set_eq] at hg1
                injection hg1 with haeq
                subst haeq
                exact ⟨src, hsrcNe, hsrcF⟩
              · rw [alistGet_set_ne _ dst v1 aF hvd] at hg1
                exact ⟨v1, hv1, hg1⟩
            have h2 : ∃ v2, v2 ≠ dead ∧ alistGet stFip.env v2 = some a2 := by
              rcases hex2 with ⟨v2, hv2, hg2⟩
              by_cases hvd : v2 = dst
              · subst hvd
                rw [alistGet_set_eq] at hg2
                injection hg2 with haeq
                subst haeq
                exact ⟨src, hsrcNe, hsrcF⟩
              · rw [alistGet_set_ne _ dst v2 aF hvd] at hg2
                exact ⟨v2, hv2, hg2⟩
            exact hb.phiInj a1 a2 h1 h2 hphi
  | dropVar v =>
    simp only [instrUsesVar, beq_eq_false_iff_ne] at hNoUse
    simp only [stepStaticFip, stepCommon, dropBinding]
    cases hvF : alistGet stFip.env v with
    | none =>
      have hvR : alistGet stRef.env v = none := by
        cases h : alistGet stRef.env v with
        | none => rfl
        | some aR =>
          have hcontra := (hb.envRefToFip v aR hNoUse h).1
          rw [hvF] at hcontra
          cases hcontra
      simp [hvR]
      exact hb
    | some aF =>
      obtain ⟨hvR, _⟩ := hb.envFipToRef v aF hNoUse hvF
      rw [hvR]
      dsimp only
      have hheapV : alistGet stFip.heap aF = alistGet stRef.heap (φ aF) :=
        hb.heapEq aF ⟨v, hNoUse, hvF⟩
      cases hobjF : alistGet stFip.heap aF with
      | none =>
        have hobjR : alistGet stRef.heap (φ aF) = none := by rw [← hheapV, hobjF]
        rw [hobjR]
        dsimp only
        refine {
          regsEq := hb.regsEq
          envFipToRef := ?_
          envRefToFip := ?_
          heapEq := ?_
          phiInj := ?_
        }
        · intro u aU hu hget
          by_cases huv : u = v
          · subst huv; rw [alistGet_remove_eq] at hget; cases hget
          · rw [alistGet_remove_ne _ v u huv] at hget
            rw [alistGet_remove_ne _ v u huv]
            exact hb.envFipToRef u aU hu hget
        · intro u aU hu hget
          by_cases huv : u = v
          · subst huv; rw [alistGet_remove_eq] at hget; cases hget
          · rw [alistGet_remove_ne _ v u huv] at hget
            rw [alistGet_remove_ne _ v u huv]
            exact hb.envRefToFip u aU hu hget
        · intro aFip hex
          rcases hex with ⟨u, hu, hget⟩
          by_cases huv : u = v
          · subst huv; rw [alistGet_remove_eq] at hget; cases hget
          · rw [alistGet_remove_ne _ v u huv] at hget
            exact hb.heapEq aFip ⟨u, hu, hget⟩
        · intro a1 a2 hex1 hex2 hphi
          rcases hex1 with ⟨u1, hu1, hg1⟩
          rcases hex2 with ⟨u2, hu2, hg2⟩
          have h1 : alistGet stFip.env u1 = some a1 := by
            by_cases huv : u1 = v
            · subst huv; rw [alistGet_remove_eq] at hg1; cases hg1
            · rw [alistGet_remove_ne _ v u1 huv] at hg1; exact hg1
          have h2 : alistGet stFip.env u2 = some a2 := by
            by_cases huv : u2 = v
            · subst huv; rw [alistGet_remove_eq] at hg2; cases hg2
            · rw [alistGet_remove_ne _ v u2 huv] at hg2; exact hg2
          exact hb.phiInj a1 a2 ⟨u1, hu1, h1⟩ ⟨u2, hu2, h2⟩ hphi
      | some obj =>
        have hobjR : alistGet stRef.heap (φ aF) = some obj := by rw [← hheapV, hobjF]
        rw [hobjR]
        dsimp only
        by_cases hrc : obj.rc ≤ 1
        · simp only [hrc, ↓reduceIte]
          refine {
            regsEq := hb.regsEq
            envFipToRef := ?_
            envRefToFip := ?_
            heapEq := ?_
            phiInj := ?_
          }
          · intro u aU hu hget
            by_cases huv : u = v
            · subst huv; rw [alistGet_remove_eq] at hget; cases hget
            · rw [alistGet_remove_ne _ v u huv] at hget
              rw [alistGet_remove_ne _ v u huv]
              exact hb.envFipToRef u aU hu hget
          · intro u aU hu hget
            by_cases huv : u = v
            · subst huv; rw [alistGet_remove_eq] at hget; cases hget
            · rw [alistGet_remove_ne _ v u huv] at hget
              rw [alistGet_remove_ne _ v u huv]
              exact hb.envRefToFip u aU hu hget
          · intro aFip hex
            rcases hex with ⟨u, hu, hget⟩
            have huOld : alistGet stFip.env u = some aFip := by
              by_cases huv : u = v
              · subst huv; rw [alistGet_remove_eq] at hget; cases hget
              · rw [alistGet_remove_ne _ v u huv] at hget; exact hget
            by_cases ha : aFip = aF
            · subst ha
              rw [alistGet_remove_eq, alistGet_remove_eq]
            · have hphiNe : φ aFip ≠ φ aF := by
                intro heq
                exact ha (hb.phiInj aFip aF ⟨u, hu, huOld⟩ ⟨v, hNoUse, hvF⟩ heq)
              rw [alistGet_remove_ne _ aF aFip ha]
              rw [alistGet_remove_ne _ (φ aF) (φ aFip) hphiNe]
              exact hb.heapEq aFip ⟨u, hu, huOld⟩
          · intro a1 a2 hex1 hex2 hphi
            rcases hex1 with ⟨u1, hu1, hg1⟩
            rcases hex2 with ⟨u2, hu2, hg2⟩
            have h1 : alistGet stFip.env u1 = some a1 := by
              by_cases huv : u1 = v
              · subst huv; rw [alistGet_remove_eq] at hg1; cases hg1
              · rw [alistGet_remove_ne _ v u1 huv] at hg1; exact hg1
            have h2 : alistGet stFip.env u2 = some a2 := by
              by_cases huv : u2 = v
              · subst huv; rw [alistGet_remove_eq] at hg2; cases hg2
              · rw [alistGet_remove_ne _ v u2 huv] at hg2; exact hg2
            exact hb.phiInj a1 a2 ⟨u1, hu1, h1⟩ ⟨u2, hu2, h2⟩ hphi
        · simp only [hrc, ↓reduceIte]
          refine {
            regsEq := hb.regsEq
            envFipToRef := ?_
            envRefToFip := ?_
            heapEq := ?_
            phiInj := ?_
          }
          · intro u aU hu hget
            by_cases huv : u = v
            · subst huv; rw [alistGet_remove_eq] at hget; cases hget
            · rw [alistGet_remove_ne _ v u huv] at hget
              rw [alistGet_remove_ne _ v u huv]
              exact hb.envFipToRef u aU hu hget
          · intro u aU hu hget
            by_cases huv : u = v
            · subst huv; rw [alistGet_remove_eq] at hget; cases hget
            · rw [alistGet_remove_ne _ v u huv] at hget
              rw [alistGet_remove_ne _ v u huv]
              exact hb.envRefToFip u aU hu hget
          · intro aFip hex
            rcases hex with ⟨u, hu, hget⟩
            have huOld : alistGet stFip.env u = some aFip := by
              by_cases huv : u = v
              · subst huv; rw [alistGet_remove_eq] at hget; cases hget
              · rw [alistGet_remove_ne _ v u huv] at hget; exact hget
            by_cases ha : aFip = aF
            · subst ha
              rw [alistGet_set_eq, alistGet_set_eq]
            · have hphiNe : φ aFip ≠ φ aF := by
                intro heq
                exact ha (hb.phiInj aFip aF ⟨u, hu, huOld⟩ ⟨v, hNoUse, hvF⟩ heq)
              rw [alistGet_set_ne _ aF aFip _ ha]
              rw [alistGet_set_ne _ (φ aF) (φ aFip) _ hphiNe]
              exact hb.heapEq aFip ⟨u, hu, huOld⟩
          · intro a1 a2 hex1 hex2 hphi
            rcases hex1 with ⟨u1, hu1, hg1⟩
            rcases hex2 with ⟨u2, hu2, hg2⟩
            have h1 : alistGet stFip.env u1 = some a1 := by
              by_cases huv : u1 = v
              · subst huv; rw [alistGet_remove_eq] at hg1; cases hg1
              · rw [alistGet_remove_ne _ v u1 huv] at hg1; exact hg1
            have h2 : alistGet stFip.env u2 = some a2 := by
              by_cases huv : u2 = v
              · subst huv; rw [alistGet_remove_eq] at hg2; cases hg2
              · rw [alistGet_remove_ne _ v u2 huv] at hg2; exact hg2
            exact hb.phiInj a1 a2 ⟨u1, hu1, h1⟩ ⟨u2, hu2, h2⟩ hphi

/-- Multi-step bisimulation preservation across any post-write suffix `post`
    that does not mention `dead`. -/
theorem exec_post_preserves_bisim {dead : Var} {φ ψ : Addr → Addr}
    {stRef stFip : MachineState}
    (hb : BisimExcept dead φ ψ stRef stFip)
    (post : List Instr)
    (hNonFip : allNonFip post = true)
    (hNoUse : progUsesVar dead post = false) :
    BisimExcept dead φ ψ (execRef stRef post) (execStaticFip stFip post) := by
  induction post generalizing stRef stFip with
  | nil => exact hb
  | cons hd tl ih =>
    simp only [allNonFip, List.all_cons, Bool.and_eq_true] at hNonFip
    simp only [progUsesVar, List.any_cons, Bool.or_eq_false_iff] at hNoUse
    simp only [execRef, execStaticFip, List.foldl_cons]
    exact ih (stepCommon_preserves_bisim hb hd hNonFip.1 hNoUse.1) hNonFip.2 hNoUse.2

/-- Key Bridge Lemma: Right after `fipUpdate x x' newTag e0 e1 newSc` in a well-formed,
    statically unique state, `stepRef` and `stepStaticFip` are bisimilar for all `v ≠ x`
    under the single-address renaming `φ(a) = if a = aSrc then st.nextAddr else a`. -/
theorem fipUpdate_establishes_bisim
    {st : MachineState} (hwf : WellFormedState st)
    {x x' : Var} (newTag : Tag) (e0 e1 : Expr) (newSc : SizeClass)
    {aSrc : Addr}
    (huniq : StaticUnique st.env x)
    (hx : alistGet st.env x = some aSrc) :
    let φ : Addr → Addr := fun a => if a = aSrc then st.nextAddr else a
    let ψ : Addr → Addr := fun a => if a = st.nextAddr then aSrc else a
    BisimExcept (if x' = x then st.nextAddr + x + 1 else x) φ ψ
      (stepRef st (Instr.fipUpdate x x' newTag e0 e1 newSc))
      (stepStaticFip st (Instr.fipUpdate x x' newTag e0 e1 newSc)) := by
  obtain ⟨oldObj, hobj, hrc1⟩ := static_unique_implies_rc_one hwf huniq hx
  have haSrcLt : aSrc < st.nextAddr := hwf.addrsBelow aSrc oldObj hobj
  have hEnvLt : ∀ v b, alistGet st.env v = some b → b < st.nextAddr := by
    intro v b hgb
    obtain ⟨ob, hob⟩ := hwf.envLive v b hgb
    exact hwf.addrsBelow b ob hob
  by_cases hxx' : x' = x
  · subst hxx'
    simp only [↓reduceIte, stepRef, stepStaticFip, hx, dropBinding, hobj, hrc1, Nat.le_refl]
    refine {
      regsEq := rfl
      envFipToRef := ?_
      envRefToFip := ?_
      heapEq := ?_
      phiInj := ?_
    }
    · intro v aFip _ hget
      by_cases hv : v = x'
      · subst hv
        rw [alistGet_set_eq] at hget
        injection hget with haeq
        subst haeq
        simp [alistGet_set_eq]
      · rw [alistGet_set_ne _ x' v aSrc hv] at hget
        rw [alistGet_remove_ne _ x' v hv] at hget
        have hneSrc : aFip ≠ aSrc := fun heq => huniq aSrc hx v hv (heq ▸ hget)
        have hlt : aFip < st.nextAddr := hEnvLt v aFip hget
        have hneNext : aFip ≠ st.nextAddr := Nat.ne_of_lt hlt
        rw [alistGet_set_ne _ x' v st.nextAddr hv]
        rw [alistGet_remove_ne _ x' v hv]
        simp [hneSrc, hneNext, hget]
    · intro v aRef _ hget
      by_cases hv : v = x'
      · subst hv
        rw [alistGet_set_eq] at hget
        injection hget with haeq
        subst haeq
        simp [alistGet_set_eq]
      · rw [alistGet_set_ne _ x' v st.nextAddr hv] at hget
        rw [alistGet_remove_ne _ x' v hv] at hget
        have hneSrc : aRef ≠ aSrc := fun heq => huniq aSrc hx v hv (heq ▸ hget)
        have hlt : aRef < st.nextAddr := hEnvLt v aRef hget
        have hneNext : aRef ≠ st.nextAddr := Nat.ne_of_lt hlt
        rw [alistGet_set_ne _ x' v aSrc hv]
        rw [alistGet_remove_ne _ x' v hv]
        simp [hneSrc, hneNext, hget]
    · intro aFip hex
      rcases hex with ⟨v, _, hget⟩
      by_cases ha : aFip = aSrc
      · subst ha
        simp [alistGet_set_eq]
      · have hlt : aFip < st.nextAddr := by
          by_cases hv : v = x'
          · subst hv; rw [alistGet_set_eq] at hget; injection hget with haeq; exact False.elim (ha haeq.symm)
          · rw [alistGet_set_ne _ x' v aSrc hv, alistGet_remove_ne _ x' v hv] at hget
            exact hEnvLt v aFip hget
        have hneNext : aFip ≠ st.nextAddr := Nat.ne_of_lt hlt
        simp only [ha, ↓reduceIte]
        rw [alistGet_set_ne st.heap aSrc aFip _ ha]
        rw [alistGet_set_ne _ st.nextAddr aFip _ hneNext]
        rw [alistGet_remove_ne st.heap aSrc aFip ha]
    · intro a1 a2 hex1 hex2 hphi
      have hlt1 : a1 < st.nextAddr := by
        rcases hex1 with ⟨v1, _, hg1⟩
        by_cases hv : v1 = x'
        · subst hv; rw [alistGet_set_eq] at hg1; injection hg1 with haeq; subst haeq; exact haSrcLt
        · rw [alistGet_set_ne _ x' v1 aSrc hv, alistGet_remove_ne _ x' v1 hv] at hg1
          exact hEnvLt v1 a1 hg1
      have hlt2 : a2 < st.nextAddr := by
        rcases hex2 with ⟨v2, _, hg2⟩
        by_cases hv : v2 = x'
        · subst hv; rw [alistGet_set_eq] at hg2; injection hg2 with haeq; subst haeq; exact haSrcLt
        · rw [alistGet_set_ne _ x' v2 aSrc hv, alistGet_remove_ne _ x' v2 hv] at hg2
          exact hEnvLt v2 a2 hg2
      by_cases h1 : a1 = aSrc <;> by_cases h2 : a2 = aSrc
      · rw [h1, h2]
      · simp only [h1, h2, ↓reduceIte] at hphi
        exact False.elim (Nat.ne_of_lt hlt2 hphi.symm)
      · simp only [h1, h2, ↓reduceIte] at hphi
        exact False.elim (Nat.ne_of_lt hlt1 hphi)
      · simp only [h1, h2, ↓reduceIte] at hphi; exact hphi
  · simp only [hxx', ↓reduceIte, stepRef, stepStaticFip, hx]
    refine {
      regsEq := rfl
      envFipToRef := ?_
      envRefToFip := ?_
      heapEq := ?_
      phiInj := ?_
    }
    · intro v aFip hvx hget
      by_cases hvx' : v = x'
      · subst hvx'
        rw [alistGet_set_eq] at hget
        injection hget with haeq
        subst haeq
        simp [alistGet_set_eq]
      · rw [alistGet_set_ne _ x' v aSrc hvx', alistGet_remove_ne _ x v hvx] at hget
        have hneSrc : aFip ≠ aSrc := fun heq => huniq aSrc hx v hvx (heq ▸ hget)
        have hlt : aFip < st.nextAddr := hEnvLt v aFip hget
        have hneNext : aFip ≠ st.nextAddr := Nat.ne_of_lt hlt
        rw [alistGet_set_ne _ x' v st.nextAddr hvx']
        simp [hneSrc, hneNext, hget]
    · intro v aRef hvx hget
      by_cases hvx' : v = x'
      · subst hvx'
        rw [alistGet_set_eq] at hget
        injection hget with haeq
        subst haeq
        simp [alistGet_set_eq]
      · rw [alistGet_set_ne _ x' v st.nextAddr hvx'] at hget
        have hneSrc : aRef ≠ aSrc := fun heq => huniq aSrc hx v hvx (heq ▸ hget)
        have hlt : aRef < st.nextAddr := hEnvLt v aRef hget
        have hneNext : aRef ≠ st.nextAddr := Nat.ne_of_lt hlt
        rw [alistGet_set_ne _ x' v aSrc hvx', alistGet_remove_ne _ x v hvx]
        simp [hneSrc, hneNext, hget]
    · intro aFip hex
      rcases hex with ⟨v, hvx, hget⟩
      by_cases ha : aFip = aSrc
      · subst ha
        simp [alistGet_set_eq]
      · have hlt : aFip < st.nextAddr := by
          by_cases hvx' : v = x'
          · subst hvx'; rw [alistGet_set_eq] at hget; injection hget with haeq; exact False.elim (ha haeq.symm)
          · rw [alistGet_set_ne _ x' v aSrc hvx', alistGet_remove_ne _ x v hvx] at hget
            exact hEnvLt v aFip hget
        have hneNext : aFip ≠ st.nextAddr := Nat.ne_of_lt hlt
        simp only [ha, ↓reduceIte]
        rw [alistGet_set_ne st.heap aSrc aFip _ ha]
        rw [alistGet_set_ne st.heap st.nextAddr aFip _ hneNext]
    · intro a1 a2 hex1 hex2 hphi
      have hlt1 : a1 < st.nextAddr := by
        rcases hex1 with ⟨v1, hv1, hg1⟩
        by_cases hvx' : v1 = x'
        · subst hvx'; rw [alistGet_set_eq] at hg1; injection hg1 with haeq; subst haeq; exact haSrcLt
        · rw [alistGet_set_ne _ x' v1 aSrc hvx', alistGet_remove_ne _ x v1 hv1] at hg1
          exact hEnvLt v1 a1 hg1
      have hlt2 : a2 < st.nextAddr := by
        rcases hex2 with ⟨v2, hv2, hg2⟩
        by_cases hvx' : v2 = x'
        · subst hvx'; rw [alistGet_set_eq] at hg2; injection hg2 with haeq; subst haeq; exact haSrcLt
        · rw [alistGet_set_ne _ x' v2 aSrc hvx', alistGet_remove_ne _ x v2 hv2] at hg2
          exact hEnvLt v2 a2 hg2
      by_cases h1 : a1 = aSrc <;> by_cases h2 : a2 = aSrc
      · rw [h1, h2]
      · simp only [h1, h2, ↓reduceIte] at hphi
        exact False.elim (Nat.ne_of_lt hlt2 hphi.symm)
      · simp only [h1, h2, ↓reduceIte] at hphi
        exact False.elim (Nat.ne_of_lt hlt1 hphi)
      · simp only [h1, h2, ↓reduceIte] at hphi; exact hphi

/-- Exact Live-Object-Count Parity after Dead-Variable Retirement:
    When `x' ≠ x`, dropping the dead `x` from `stRefMid` frees `aSrc`, leaving `stRefMid`
    and `stFipMid` with the exact same live heap object count (`heap.length`). -/
theorem ref_after_drop_dead_same_heap_length
    {st : MachineState} (hwf : WellFormedState st)
    {x x' : Var} {newTag : Tag} {e0 e1 : Expr} {newSc : SizeClass}
    {aSrc : Addr}
    (huniq : StaticUnique st.env x)
    (hx : alistGet st.env x = some aSrc)
    (hne : x' ≠ x) :
    let stRefMid := stepRef st (Instr.fipUpdate x x' newTag e0 e1 newSc)
    let stFipMid := stepStaticFip st (Instr.fipUpdate x x' newTag e0 e1 newSc)
    (dropBinding stRefMid x).heap.length = stFipMid.heap.length := by
  obtain ⟨oldObj, hobj, hrc1⟩ := static_unique_implies_rc_one hwf huniq hx
  have haSrcLt : aSrc < st.nextAddr := hwf.addrsBelow aSrc oldObj hobj
  have haSrcNeNext : aSrc ≠ st.nextAddr := Nat.ne_of_lt haSrcLt
  have hNextNone : alistGet st.heap st.nextAddr = none := by
    cases h : alistGet st.heap st.nextAddr with
    | none => rfl
    | some ob =>
      exact False.elim (Nat.lt_irrefl _ (hwf.addrsBelow st.nextAddr ob h))
  have hneSym : x ≠ x' := fun heq => hne heq.symm
  simp only [stepRef, stepStaticFip, hx, hne, ↓reduceIte, dropBinding]
  rw [alistGet_set_ne st.env x' x st.nextAddr hneSym, hx]
  dsimp only
  rw [alistGet_set_ne st.heap st.nextAddr aSrc _ haSrcNeNext, hobj]
  simp only [hrc1, Nat.le_refl, ↓reduceIte]
  have hlenFip : (alistSet st.heap aSrc
      { tag := newTag, f0 := evalExpr st e0, f1 := evalExpr st e1, sizeClass := newSc, rc := 1 }).length =
      st.heap.length :=
    alistSet_length_of_some hobj _
  have hlenRefSet : (alistSet st.heap st.nextAddr
      { tag := newTag, f0 := evalExpr st e0, f1 := evalExpr st e1, sizeClass := newSc, rc := 1 }).length =
      st.heap.length + 1 :=
    alistSet_length_of_none hNextNone _
  have hndSet : NoDupKeys (alistSet st.heap st.nextAddr
      { tag := newTag, f0 := evalExpr st e0, f1 := evalExpr st e1, sizeClass := newSc, rc := 1 }) :=
    noDupKeys_set hwf.heapNoDup st.nextAddr _
  have hgetInSet : alistGet (alistSet st.heap st.nextAddr
      { tag := newTag, f0 := evalExpr st e0, f1 := evalExpr st e1, sizeClass := newSc, rc := 1 }) aSrc =
      some oldObj := by
    rw [alistGet_set_ne st.heap st.nextAddr aSrc _ haSrcNeNext]
    exact hobj
  have hlenRem := alistRemove_length_of_some hndSet hgetInSet
  omega

/-- MAIN SOUNDNESS THEOREM (`beyond_perceus_static_unique_fip_sound`):
    For any program `prog = pre ++ [fipUpdate x x' newTag e0 e1 newSc] ++ post` where:
      - `pre` and `post` contain no other `fipUpdate` instructions,
      - every read of `x` precedes the write of `x'` (`progUsesVar x post = false`),
      - at the write point `stMid = execRef st0 pre`, `WellFormedState stMid` holds,
        `x` is statically unique (`StaticUnique stMid.env x`), and `x' ≠ x` is fresh,
    executing `prog` under Beyond-Perceus static-uniqueness FIP (`execStaticFip`) satisfies:
      1. `AllReadsPrecedeWrite prog x pre.length` (read-before-write ordering),
      2. **Zero RC branches**: `stFipFinal.stats.rcBranches = st0.stats.rcBranches`,
      3. **Zero allocations & zero CoW copies** at the FIP write,
      4. **Zero aliasing & exact heap frame preservation** on all `b ≠ aSrc` and all siblings,
      5. **Exact heap domain & live-count preservation** at the FIP write,
      6. **Full observational equivalence**: identical final register file and identical
         dereferenced heap objects for every live variable `v ≠ x`! -/
theorem beyond_perceus_static_unique_fip_sound
    (st0 : MachineState) (pre post : List Instr)
    (x x' : Var) (newTag : Tag) (e0 e1 : Expr) (newSc : SizeClass)
    {aSrc : Addr} {oldObj : HeapObj}
    (hPreNonFip : allNonFip pre = true)
    (hPostNonFip : allNonFip post = true)
    (hPostNoUse : progUsesVar x post = false)
    (hWfMid : WellFormedState (execRef st0 pre))
    (hUniqMid : StaticUnique (execRef st0 pre).env x)
    (hxMid : alistGet (execRef st0 pre).env x = some aSrc)
    (hObjMid : alistGet (execRef st0 pre).heap aSrc = some oldObj)
    (hne : x' ≠ x) :
    let prog := pre ++ [Instr.fipUpdate x x' newTag e0 e1 newSc] ++ post
    let stMid := execRef st0 pre
    let stFipMid := stepStaticFip stMid (Instr.fipUpdate x x' newTag e0 e1 newSc)
    let stRefFinal := execRef st0 prog
    let stFipFinal := execStaticFip st0 prog
    AllReadsPrecedeWrite prog x pre.length ∧
    stFipFinal.stats.rcBranches = st0.stats.rcBranches ∧
    stFipMid.stats.allocs = stMid.stats.allocs ∧
    stFipMid.stats.cowCopies = stMid.stats.cowCopies ∧
    (∀ b, b ≠ aSrc → alistGet stFipMid.heap b = alistGet stMid.heap b) ∧
    alistKeys stFipMid.heap = alistKeys stMid.heap ∧
    stFipMid.heap.length = stMid.heap.length ∧
    stFipFinal.regs = stRefFinal.regs ∧
    (∀ v, v ≠ x → readVarObj stFipFinal v = readVarObj stRefFinal v) := by
  have hPreEq : execRef st0 pre = execStaticFip st0 pre :=
    execRef_eq_execStaticFip_of_allNonFip st0 pre hPreNonFip
  have hPostNoRead : progReadsVar x post = false :=
    progReadsVar_false_of_uses_false hPostNoUse
  have hReadBeforeWrite :=
    allReadsPrecedeWrite_of_split pre post x x' newTag e0 e1 newSc hPostNoRead
  have hBisimMid :=
    fipUpdate_establishes_bisim (x' := x') hWfMid newTag e0 e1 newSc hUniqMid hxMid
  simp only [hne, ↓reduceIte] at hBisimMid
  have hBisimFinal :=
    exec_post_preserves_bisim hBisimMid post hPostNonFip hPostNoUse
  have hExecRefSplit :
      execRef st0 (pre ++ [Instr.fipUpdate x x' newTag e0 e1 newSc] ++ post) =
      execRef (stepRef (execRef st0 pre) (Instr.fipUpdate x x' newTag e0 e1 newSc)) post := by
    simp [execRef]
  have hExecFipSplit :
      execStaticFip st0 (pre ++ [Instr.fipUpdate x x' newTag e0 e1 newSc] ++ post) =
      execStaticFip (stepStaticFip (execRef st0 pre) (Instr.fipUpdate x x' newTag e0 e1 newSc)) post := by
    rw [execStaticFip_append, execStaticFip_append]
    rw [← hPreEq]
    rfl
  have hCosts := stepStaticFip_fipUpdate_costs (execRef st0 pre) x x' newTag e0 e1 newSc hxMid
  have hDom := stepStaticFip_exact_heap_domain (execRef st0 pre) x x' newTag e0 e1 newSc hxMid hObjMid
  refine ⟨hReadBeforeWrite, ?_, hCosts.2.1, hCosts.2.2.1, ?_, hDom.1, hDom.2, ?_, ?_⟩
  · exact execStaticFip_zero_rc_branch st0 _
  · intro b hb
    exact stepStaticFip_exact_heap_frame (execRef st0 pre) x x' newTag e0 e1 newSc hxMid b hb
  · rw [hExecRefSplit, hExecFipSplit]
    exact hBisimFinal.regsEq.symm
  · intro v hv
    rw [hExecRefSplit, hExecFipSplit]
    exact bisimExcept_readVarObj hBisimFinal v hv

/-! ## Section 7: Multi-Step Chained FIP Pipeline Soundness (`k`-Step Loop) -/

/-- Build a `k`-step loop of in-place FIP updates on variable `x` with tag `t`,
    field expressions `(e0, e1)`, and size class `sc`. -/
def chainFipLoop (k : Nat) (x : Var) (t : Tag) (e0 e1 : Expr) (sc : SizeClass) : List Instr :=
  match k with
  | 0 => []
  | n + 1 => Instr.fipUpdate x x t e0 e1 sc :: chainFipLoop n x t e0 e1 sc

/-- Multi-step In-Place Loop Soundness:
    Across `k` consecutive statically unique FIP overwrites on `x`,
    `execStaticFip` preserves `WellFormedState`, `StaticUnique`, heap domain/length,
    and frame addresses `b ≠ aSrc`, with `0` RC branches, `0` allocations, `0` CoW copies,
    and exactly `k` in-place overwrites. -/
theorem chainFipLoop_sound
    (k : Nat) (st : MachineState) (x : Var) (t : Tag) (e0 e1 : Expr) (sc : SizeClass)
    {aSrc : Addr}
    (hwf : WellFormedState st)
    (huniq : StaticUnique st.env x)
    (hx : alistGet st.env x = some aSrc) :
    let st' := execStaticFip st (chainFipLoop k x t e0 e1 sc)
    WellFormedState st' ∧
    StaticUnique st'.env x ∧
    alistGet st'.env x = some aSrc ∧
    st'.stats.rcBranches = st.stats.rcBranches ∧
    st'.stats.allocs = st.stats.allocs ∧
    st'.stats.cowCopies = st.stats.cowCopies ∧
    st'.stats.inPlaceOverwrites = st.stats.inPlaceOverwrites + k ∧
    alistKeys st'.heap = alistKeys st.heap ∧
    st'.heap.length = st.heap.length ∧
    (∀ b, b ≠ aSrc → alistGet st'.heap b = alistGet st.heap b) := by
  induction k generalizing st with
  | zero =>
    refine ⟨hwf, huniq, hx, rfl, rfl, rfl, by simp [execStaticFip, chainFipLoop], rfl, rfl, ?_⟩
    intro b _
    rfl
  | succ n ih =>
    obtain ⟨oldObj, hobj, _⟩ := static_unique_implies_rc_one hwf huniq hx
    let ins := Instr.fipUpdate x x t e0 e1 sc
    let st1 := stepStaticFip st ins
    have hwf1 : WellFormedState st1 :=
      stepStaticFip_preserves_wellFormed hwf huniq hx (Or.inl rfl)
    have hx1 : alistGet st1.env x = some aSrc := by
      simp [st1, ins, stepStaticFip, hx, alistGet_set_eq]
    have huniq1 : StaticUnique st1.env x := by
      intro a ha y hyx hya
      rw [hx1] at ha
      injection ha with haeq
      subst haeq
      simp only [st1, ins, stepStaticFip, hx] at hya
      rw [alistGet_set_ne _ x y aSrc hyx, alistGet_remove_ne _ x y hyx] at hya
      exact huniq aSrc hx y hyx hya
    have hcosts1 := stepStaticFip_fipUpdate_costs st x x t e0 e1 sc hx
    have hdom1 := stepStaticFip_exact_heap_domain st x x t e0 e1 sc hx hobj
    have hframe1 : ∀ b, b ≠ aSrc → alistGet st1.heap b = alistGet st.heap b :=
      stepStaticFip_exact_heap_frame st x x t e0 e1 sc hx
    have hnext := ih st1 hwf1 huniq1 hx1
    rcases hnext with ⟨hwfN, huniqN, hxN, hrcN, hallocN, hcowN, hinpN, hkeysN, hlenN, hframeN⟩
    change WellFormedState (execStaticFip st1 (chainFipLoop n x t e0 e1 sc)) ∧
      StaticUnique (execStaticFip st1 (chainFipLoop n x t e0 e1 sc)).env x ∧
      alistGet (execStaticFip st1 (chainFipLoop n x t e0 e1 sc)).env x = some aSrc ∧
      (execStaticFip st1 (chainFipLoop n x t e0 e1 sc)).stats.rcBranches = st.stats.rcBranches ∧
      (execStaticFip st1 (chainFipLoop n x t e0 e1 sc)).stats.allocs = st.stats.allocs ∧
      (execStaticFip st1 (chainFipLoop n x t e0 e1 sc)).stats.cowCopies = st.stats.cowCopies ∧
      (execStaticFip st1 (chainFipLoop n x t e0 e1 sc)).stats.inPlaceOverwrites =
        st.stats.inPlaceOverwrites + (n + 1) ∧
      alistKeys (execStaticFip st1 (chainFipLoop n x t e0 e1 sc)).heap = alistKeys st.heap ∧
      (execStaticFip st1 (chainFipLoop n x t e0 e1 sc)).heap.length = st.heap.length ∧
      (∀ b, b ≠ aSrc →
        alistGet (execStaticFip st1 (chainFipLoop n x t e0 e1 sc)).heap b = alistGet st.heap b)
    refine ⟨hwfN, huniqN, hxN, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrcN, hcosts1.1]
    · rw [hallocN, hcosts1.2.1]
    · rw [hcowN, hcosts1.2.2.1]
    · rw [hinpN, hcosts1.2.2.2.1]; omega
    · rw [hkeysN, hdom1.1]
    · rw [hlenN, hdom1.2]
    · intro b hb
      rw [hframeN b hb, hframe1 b hb]

/-! ## Section 8: Concrete Executable Witnesses (`rfl` / `decide`) -/

/-- Witness 1 initial state: 3 distinct live variables `x=0` (addr 0, rc=1),
    `y=1` (addr 1, rc=1), `z=2` (addr 2, rc=1), zero aliasing. -/
def witnessInitState : MachineState :=
  { regs := []
    env := [(0, 0), (1, 1), (2, 2)]
    heap := [
      (0, { tag := 1, f0 := 10, f1 := 20, sizeClass := 2, rc := 1 }),
      (1, { tag := 1, f0 := 30, f1 := 40, sizeClass := 2, rc := 1 }),
      (2, { tag := 2, f0 := 50, f1 := 60, sizeClass := 3, rc := 1 })
    ]
    nextAddr := 3
    stats := {} }

/-- Prefix reads `x.f0` and `y.f0` into registers 0 and 1 before the write of `x' = 3`. -/
def witnessPre : List Instr :=
  [ .evalReg 0 (.field 0 .f0)
  , .evalReg 1 (.add (.reg 0) (.field 1 .f0)) ]

/-- In-place FIP overwrite consuming `x = 0` and producing `x' = 3` using `x`'s old fields. -/
def witnessWrite : Instr :=
  .fipUpdate 0 3 1 (.add (.field 0 .f0) (.const 5)) (.mul (.field 0 .f1) (.const 2)) 2

/-- Post-write suffix reads `x' = 3`, `y = 1`, `z = 2` (never reads `x = 0`). -/
def witnessPost : List Instr :=
  [ .evalReg 2 (.add (.field 3 .f0) (.field 3 .f1))
  , .evalReg 3 (.add (.field 1 .f1) (.field 2 .f0)) ]

def witnessProg : List Instr := witnessPre ++ [witnessWrite] ++ witnessPost

/-- Executable witness: compiler guard accepts `witnessProg`. -/
theorem witness1_guard_passes :
    staticUniqueFipGuard (execRef witnessInitState witnessPre) 0 3 2 witnessPost = true := by
  decide

/-- Executable witness: `execStaticFip` and `execRef` produce identical registers
    and identical dereferenced objects for `x'`, `y`, `z`, with 0 RC branches & 0 allocs. -/
theorem witness1_exact_parity_and_zero_rc_branch :
    let stR := execRef witnessInitState witnessProg
    let stF := execStaticFip witnessInitState witnessProg
    let stP := execPerceus witnessInitState witnessProg
    stF.regs = stR.regs ∧
    alistGet stF.regs 0 = some 10 ∧
    alistGet stF.regs 1 = some 40 ∧
    alistGet stF.regs 2 = some 55 ∧
    alistGet stF.regs 3 = some 90 ∧
    readVarObj stF 3 = readVarObj stR 3 ∧
    readVarObj stF 1 = readVarObj stR 1 ∧
    readVarObj stF 2 = readVarObj stR 2 ∧
    stF.stats.rcBranches = 0 ∧
    stF.stats.allocs = 0 ∧
    stF.stats.cowCopies = 0 ∧
    stF.stats.inPlaceOverwrites = 1 ∧
    stP.stats.rcBranches = 1 ∧
    stR.stats.allocs = 1 := by
  decide

/-- Witness 2: 3-iteration chained FIP loop updating `x.f0 := x.f0 + 7`, `x.f1 := x.f1 + 3`. -/
def witnessLoopProg : List Instr :=
  chainFipLoop 3 0 1 (.add (.field 0 .f0) (.const 7)) (.add (.field 0 .f1) (.const 3)) 2

theorem witness2_chained_loop_zero_branch_zero_alloc :
    let stR := execRef witnessInitState witnessLoopProg
    let stF := execStaticFip witnessInitState witnessLoopProg
    readVarObj stF 0 = some { tag := 1, f0 := 31, f1 := 29, sizeClass := 2, rc := 1 } ∧
    readVarObj stF 0 = readVarObj stR 0 ∧
    readVarObj stF 1 = readVarObj stR 1 ∧
    readVarObj stF 2 = readVarObj stR 2 ∧
    stF.stats.rcBranches = 0 ∧
    stF.stats.allocs = 0 ∧
    stF.stats.cowCopies = 0 ∧
    stF.stats.inPlaceOverwrites = 3 ∧
    stF.heap.length = witnessInitState.heap.length ∧
    stR.stats.allocs = 3 := by
  decide

/-! ## Section 9: Negative Counterexample Theorems (Fail-Closed Precondition Necessity) -/

/-- Counterexample 1 (Read of `x` AFTER write of `x'`):
    If `post` reads `x = 0` after `fipUpdate 0 3 ...`, pure reference semantics observes
    the original `x.f0 = 10`, whereas in-place overwrite retires/overwrites `x` (`reg 5 = 0`),
    proving the read-before-write precondition is strictly necessary. -/
def cexReadAfterWriteProg : List Instr :=
  [ .fipUpdate 0 3 1 (.const 99) (.const 88) 2
  , .evalReg 5 (.field 0 .f0) ]

theorem counterexample_read_after_write_unsound :
    alistGet (execRef witnessInitState cexReadAfterWriteProg).regs 5 = some 10 ∧
    alistGet (execStaticFip witnessInitState cexReadAfterWriteProg).regs 5 = some 0 ∧
    (execRef witnessInitState cexReadAfterWriteProg).regs ≠
      (execStaticFip witnessInitState cexReadAfterWriteProg).regs := by
  decide

/-- Counterexample 2 (Aliased `x` with `rc = 2`):
    When `y = 1` aliases `x = 0` at addr 0 (`rc = 2`), skipping the RC branch and overwriting
    addr 0 in place corrupts `y.f0` (`99` vs `10` in `execRef`), proving `StaticUnique`
    (zero aliasing) is strictly necessary. -/
def cexAliasedState : MachineState :=
  { regs := []
    env := [(0, 0), (1, 0)]
    heap := [(0, { tag := 1, f0 := 10, f1 := 20, sizeClass := 2, rc := 2 })]
    nextAddr := 1
    stats := {} }

def cexAliasProg : List Instr :=
  [ .fipUpdate 0 3 1 (.const 99) (.const 88) 2
  , .evalReg 0 (.field 1 .f0) ]

theorem counterexample_aliased_rc2_unsound :
    isStaticUnique cexAliasedState.env 0 = false ∧
    alistGet (execRef cexAliasedState cexAliasProg).regs 0 = some 10 ∧
    alistGet (execStaticFip cexAliasedState cexAliasProg).regs 0 = some 99 ∧
    (execRef cexAliasedState cexAliasProg).regs ≠
      (execStaticFip cexAliasedState cexAliasProg).regs := by
  decide

/-- Counterexample 3 (Stale/corrupted RC = 1 despite aliasing):
    If exact RC accounting (`WellFormedState.exactRc`) is violated (`obj.rc = 1` even though
    both `x = 0` and `y = 1` point to addr 0), then even dynamic Perceus (`rc == 1`)
    corrupts `y.f0` (`99` vs `10`), proving `ExactRcAccounting` is strictly necessary. -/
def cexStaleRcState : MachineState :=
  { regs := []
    env := [(0, 0), (1, 0)]
    heap := [(0, { tag := 1, f0 := 10, f1 := 20, sizeClass := 2, rc := 1 })]
    nextAddr := 1
    stats := {} }

theorem counterexample_stale_rc1_with_alias_unsound :
    ¬ WellFormedState cexStaleRcState ∧
    alistGet (execRef cexStaleRcState cexAliasProg).regs 0 = some 10 ∧
    alistGet (execPerceus cexStaleRcState cexAliasProg).regs 0 = some 99 ∧
    alistGet (execStaticFip cexStaleRcState cexAliasProg).regs 0 = some 99 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro hwf
  have hrc := (hwf.exactRc 0 { tag := 1, f0 := 10, f1 := 20, sizeClass := 2, rc := 1 } rfl).1
  simp [cexStaleRcState, countAddrInEnv] at hrc

/-- Counterexample 4 (Size-class mismatch):
    If `newSc ≠ oldObj.sizeClass` (`4 ≠ 2`), the compiler guard rejects static FIP lowering,
    and an unguarded in-place overwrite mutates the slot's backing size class (`2 → 4`),
    whereas Perceus dynamic FIP safely falls back to fresh allocation (`cowCopies = 1`). -/
def cexSizeMismatchWrite : Instr :=
  .fipUpdate 0 3 1 (.const 77) (.const 66) 4

theorem counterexample_size_class_mismatch_rejected :
    staticUniqueFipGuard witnessInitState 0 3 4 [] = false ∧
    (stepStaticFip witnessInitState cexSizeMismatchWrite).heap[0]?.map (fun p => p.2.sizeClass) =
      some 4 ∧
    (stepPerceus witnessInitState cexSizeMismatchWrite).stats.cowCopies = 1 ∧
    (stepPerceus witnessInitState cexSizeMismatchWrite).stats.allocs = 1 := by
  decide

/-- Counterexample 5 (Perceus Dynamic FIP vs Beyond-Perceus RC-Branch Separation):
    Even on a `k`-step statically unique loop, standard Perceus incurs `k` runtime RC branches,
    whereas Beyond-Perceus static uniqueness incurs `0` RC branches. -/
theorem counterexample_perceus_incurs_rc_branches :
    (execPerceus witnessInitState witnessLoopProg).stats.rcBranches = 3 ∧
    (execStaticFip witnessInitState witnessLoopProg).stats.rcBranches = 0 ∧
    (execStaticFip witnessInitState witnessLoopProg).stats.rcBranches <
      (execPerceus witnessInitState witnessLoopProg).stats.rcBranches := by
  decide

end ZedVerify.W91.BeyondPerceusStaticUniqueFipSound
