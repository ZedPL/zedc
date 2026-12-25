/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Zero-Aliasing Linear-Ownership Static Uniqueness (`UNIQ=1`) Dataflow Analysis
  for `rc == 1` Branch Elimination and Functional In-Place (FIP) Mutation
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/StaticUniqFipBranchElideSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formalization covering:

    Part 1 — Reference-Counted Value Heap, Root/Heap Reference Accounting,
             and the Zero-Aliasing Equivalence (`ZeroAliased <-> rc = 1`)
    Part 2 — Static Uniqueness (`UNIQ=1`) Dataflow Lattice, Abstract Environment,
             and Conservative CFG Join Algebra
    Part 3 — FIP Mutation IR & Operational Semantics (`dynCowBranch` vs.
             `staticFipElide` with exact `rcChecks`, `cowCopies`, `inPlaceWrites`,
             and `ZED_RT_ASSERT_UNIQUE` `poisonTrips` accounting)
    Part 4 — Forward Linear-Ownership `UNIQ=1` Dataflow Analyzer &
             `rc == 1` Branch-Elimination Pass (`elideFipBranches`)
    Part 5 — Main Soundness, Semantic Equivalence, Zero-Poison, Exact Branch-Check
             Elimination, K-Step FIP Loop Chain, and CFG Diamond Join Theorems
    Part 6 — Negative Counterexample / Boundary Theorems Proving Necessity of
             Every Side Condition (Root Aliasing, Heap-Child Aliasing, Immortal
             Objects, Optimistic CFG Join, and Non-Clearing Linear Move)
    Part 7 — Kernel Dependency Audit (`#guard_msgs in #print axioms`)
-/

namespace ZedVerify.StaticUniqFipBranchElideSound

/-! ## Part 1: Reference-Counted Value Heap & Zero-Aliasing Equivalence -/

abbrev Addr := Nat
abbrev Var := Nat
abbrev FieldIdx := Nat
abbrev Val := Int

/-- A heap-allocated aggregate object with Perceus reference count `rc`,
    an `immortal` flag (modeling static rodata or `STACK_UNIQ_RC` non-heap slots),
    mutable scalar `fields`, and heap-internal `children` references. -/
structure HeapObj where
  rc : Nat
  immortal : Bool
  fields : List Val
  children : List Addr
  deriving Repr, DecidableEq

/-- Slot-indexed root environment mapping `Var` to an optional heap `Addr`. -/
abbrev Env := List (Option Addr)

/-- Slot-indexed heap mapping `Addr` to an optional live `HeapObj`. -/
abbrev Heap := List (Option HeapObj)

/-- Total lookup in `Env` (out-of-range registers are unbound `none`). -/
def getEnv (env : Env) (v : Var) : Option Addr :=
  match env, v with
  | [], _ => none
  | x :: _, 0 => x
  | _ :: xs, v + 1 => getEnv xs v

/-- Total update in `Env`, extending with `none` if `v >= env.length`. -/
def setEnv (env : Env) (v : Var) (oa : Option Addr) : Env :=
  match env, v with
  | [], 0 => [oa]
  | [], v + 1 => none :: setEnv [] v oa
  | _ :: xs, 0 => oa :: xs
  | x :: xs, v + 1 => x :: setEnv xs v oa

/-- Total lookup in `Heap`. -/
def getHeap (heap : Heap) (a : Addr) : Option HeapObj :=
  match heap, a with
  | [], _ => none
  | x :: _, 0 => x
  | _ :: xs, a + 1 => getHeap xs a

/-- Total update in `Heap`, extending with `none` if `a >= heap.length`. -/
def setHeap (heap : Heap) (a : Addr) (oo : Option HeapObj) : Heap :=
  match heap, a with
  | [], 0 => [oo]
  | [], a + 1 => none :: setHeap [] a oo
  | _ :: xs, 0 => oo :: xs
  | x :: xs, a + 1 => x :: setHeap xs a oo

/-- Total field update on a `List Val` (leaves list unchanged if out of bounds). -/
def setField (fs : List Val) (idx : FieldIdx) (val : Val) : List Val :=
  match fs, idx with
  | [], _ => []
  | _ :: xs, 0 => val :: xs
  | x :: xs, i + 1 => x :: setField xs i val

/-- Number of occurrences of `a` in a list of addresses. -/
def countAddr (xs : List Addr) (a : Addr) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => (if x = a then 1 else 0) + countAddr rest a

/-- Number of root variables in `env` currently pointing to `a`. -/
def envRefCount (env : Env) (a : Addr) : Nat :=
  match env with
  | [] => 0
  | none :: rest => envRefCount rest a
  | some b :: rest => (if b = a then 1 else 0) + envRefCount rest a

/-- Number of heap-internal child pointers across all live objects in `heap`
    pointing to `a`. -/
def heapRefCount (heap : Heap) (a : Addr) : Nat :=
  match heap with
  | [] => 0
  | none :: rest => heapRefCount rest a
  | some obj :: rest => countAddr obj.children a + heapRefCount rest a

/-- Total Perceus reference count of `a` (root references + heap-internal references). -/
def totalRefCount (env : Env) (heap : Heap) (a : Addr) : Nat :=
  envRefCount env a + heapRefCount heap a

/-- Runtime machine state with exact instrumentation counters. -/
structure State where
  env : Env
  heap : Heap
  rcChecks : Nat := 0
  cowCopies : Nat := 0
  inPlaceWrites : Nat := 0
  poisonTrips : Nat := 0
  deriving Repr, DecidableEq

/-- Semantic data equivalence between two states (ignoring instrumentation metrics). -/
def StateDataEquiv (s1 s2 : State) : Prop :=
  s1.env = s2.env ∧ s1.heap = s2.heap

/-- Well-formedness invariant for Perceus reference-counted heaps:
    1. Every root reference points to a live heap object.
    2. Every heap-internal child reference points to a live heap object.
    3. Every live non-immortal object has `obj.rc = totalRefCount env heap a`. -/
structure WellFormed (st : State) : Prop where
  envLive : ∀ v a, getEnv st.env v = some a → ∃ obj, getHeap st.heap a = some obj
  childLive : ∀ a obj c, getHeap st.heap a = some obj → c ∈ obj.children →
    ∃ cobj, getHeap st.heap c = some cobj
  rcExact : ∀ a obj, getHeap st.heap a = some obj → obj.immortal = false →
    obj.rc = totalRefCount st.env st.heap a

/-- Zero-aliasing ownership predicate: variable `v` is the sole root reference
    to `a`, and no heap object holds a child reference to `a`. -/
structure ZeroAliased (st : State) (v : Var) (a : Addr) : Prop where
  bound : getEnv st.env v = some a
  soleRoot : ∀ v', v' ≠ v → getEnv st.env v' ≠ some a
  noHeapAlias : heapRefCount st.heap a = 0

/-! ### Basic `Env` and `Heap` Accessor Lemmas -/

theorem getEnv_nil (v : Var) : getEnv [] v = none := by
  cases v <;> rfl

theorem getEnv_setEnv_same (env : Env) (v : Var) (oa : Option Addr) :
    getEnv (setEnv env v oa) v = oa := by
  induction env generalizing v with
  | nil =>
    induction v with
    | zero => rfl
    | succ v ih => simp [setEnv, getEnv, ih]
  | cons x xs ih =>
    cases v with
    | zero => rfl
    | succ v => simp [setEnv, getEnv, ih]

theorem getEnv_setEnv_ne (env : Env) (v w : Var) (oa : Option Addr) (h : w ≠ v) :
    getEnv (setEnv env v oa) w = getEnv env w := by
  induction env generalizing v w with
  | nil =>
    induction v generalizing w with
    | zero =>
      cases w with
      | zero => exact False.elim (h rfl)
      | succ w => simp [setEnv, getEnv]
    | succ v ih =>
      cases w with
      | zero => rfl
      | succ w =>
        simp [setEnv, getEnv]
        exact ih w (fun heq => h (congrArg Nat.succ heq))
  | cons x xs ih =>
    cases v with
    | zero =>
      cases w with
      | zero => exact False.elim (h rfl)
      | succ w => rfl
    | succ v =>
      cases w with
      | zero => rfl
      | succ w =>
        simp [setEnv, getEnv]
        exact ih v w (fun heq => h (congrArg Nat.succ heq))

theorem getHeap_nil (a : Addr) : getHeap [] a = none := by
  cases a <;> rfl

theorem getHeap_setHeap_same (heap : Heap) (a : Addr) (oo : Option HeapObj) :
    getHeap (setHeap heap a oo) a = oo := by
  induction heap generalizing a with
  | nil =>
    induction a with
    | zero => rfl
    | succ a ih => simp [setHeap, getHeap, ih]
  | cons x xs ih =>
    cases a with
    | zero => rfl
    | succ a => simp [setHeap, getHeap, ih]

theorem getHeap_setHeap_ne (heap : Heap) (a b : Addr) (oo : Option HeapObj) (h : b ≠ a) :
    getHeap (setHeap heap a oo) b = getHeap heap b := by
  induction heap generalizing a b with
  | nil =>
    induction a generalizing b with
    | zero =>
      cases b with
      | zero => exact False.elim (h rfl)
      | succ b => simp [setHeap, getHeap]
    | succ a ih =>
      cases b with
      | zero => rfl
      | succ b =>
        simp [setHeap, getHeap]
        exact ih b (fun heq => h (congrArg Nat.succ heq))
  | cons x xs ih =>
    cases a with
    | zero =>
      cases b with
      | zero => exact False.elim (h rfl)
      | succ b => rfl
    | succ a =>
      cases b with
      | zero => rfl
      | succ b =>
        simp [setHeap, getHeap]
        exact ih a b (fun heq => h (congrArg Nat.succ heq))

theorem getHeap_append_left (heap : Heap) (tail : Heap) (a : Addr) (h : a < heap.length) :
    getHeap (heap ++ tail) a = getHeap heap a := by
  induction heap generalizing a with
  | nil => cases h
  | cons x xs ih =>
    cases a with
    | zero => rfl
    | succ a =>
      simp [getHeap]
      exact ih a (Nat.lt_of_succ_lt_succ h)

theorem getHeap_append_at_length (heap : Heap) (oo : Option HeapObj) :
    getHeap (heap ++ [oo]) heap.length = oo := by
  induction heap with
  | nil => rfl
  | cons x xs ih => simp [getHeap, ih]

theorem getHeap_none_of_ge_length (heap : Heap) (a : Addr) (h : heap.length ≤ a) :
    getHeap heap a = none := by
  induction heap generalizing a with
  | nil => exact getHeap_nil a
  | cons x xs ih =>
    cases a with
    | zero => cases h
    | succ a => exact ih a (Nat.le_of_succ_le_succ h)

theorem getHeap_some_lt_length (heap : Heap) (a : Addr) (obj : HeapObj)
    (h : getHeap heap a = some obj) : a < heap.length := by
  cases Nat.lt_or_ge a heap.length with
  | inl hlt => exact hlt
  | inr hge =>
    rw [getHeap_none_of_ge_length heap a hge] at h
    cases h

theorem getHeap_append_single_cases (heap : Heap) (oo : Option HeapObj) (a : Addr) :
    getHeap (heap ++ [oo]) a =
      if a = heap.length then oo
      else if a < heap.length then getHeap heap a
      else none := by
  by_cases heq : a = heap.length
  · subst heq; simp [getHeap_append_at_length]
  · by_cases hlt : a < heap.length
    · simp [heq, hlt, getHeap_append_left heap [oo] a hlt]
    · have hge : (heap ++ [oo]).length ≤ a := by
        rw [List.length_append]
        exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
      simp [heq, hlt, getHeap_none_of_ge_length (heap ++ [oo]) a hge]

/-! ### Reference Counting Lemmas -/

theorem envRefCount_zero_of_all_ne (env : Env) (a : Addr)
    (h : ∀ v, getEnv env v ≠ some a) : envRefCount env a = 0 := by
  induction env with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none =>
      simp [envRefCount]
      exact ih (fun v => h (v + 1))
    | some b =>
      have hne : b ≠ a := fun heq => h 0 (by simp [getEnv, heq])
      simp [envRefCount, hne]
      exact ih (fun v => h (v + 1))

theorem envRefCount_eq_one_of_soleRoot (env : Env) (v : Var) (a : Addr)
    (hbound : getEnv env v = some a)
    (hsole : ∀ v', v' ≠ v → getEnv env v' ≠ some a) :
    envRefCount env a = 1 := by
  induction env generalizing v with
  | nil =>
    rw [getEnv_nil] at hbound
    cases hbound
  | cons x xs ih =>
    cases v with
    | zero =>
      simp [getEnv] at hbound
      subst hbound
      have hrest : envRefCount xs a = 0 :=
        envRefCount_zero_of_all_ne xs a (fun w => hsole (w + 1) (Nat.succ_ne_zero w))
      simp [envRefCount, hrest]
    | succ v =>
      simp [getEnv] at hbound
      have h0 : x ≠ some a := hsole 0 (Nat.zero_ne_add_one v)
      have hih : envRefCount xs a = 1 :=
        ih v hbound (fun w hw => hsole (w + 1) (fun heq => hw (Nat.succ.inj heq)))
      cases x with
      | none => simp [envRefCount, hih]
      | some b =>
        have hba : b ≠ a := fun heq => h0 (congrArg some heq)
        simp [envRefCount, hba, hih]

theorem envRefCount_pos_of_getEnv (env : Env) (v : Var) (a : Addr)
    (h : getEnv env v = some a) : 0 < envRefCount env a := by
  induction env generalizing v with
  | nil =>
    rw [getEnv_nil] at h
    cases h
  | cons x xs ih =>
    cases v with
    | zero =>
      simp [getEnv] at h
      subst h
      simp [envRefCount]; omega
    | succ v =>
      simp [getEnv] at h
      have hpos := ih v h
      cases x with
      | none => exact hpos
      | some b =>
        simp [envRefCount]
        omega

theorem envRefCount_ge_two_of_two_roots (env : Env) (v1 v2 : Var) (a : Addr)
    (hne : v1 ≠ v2) (h1 : getEnv env v1 = some a) (h2 : getEnv env v2 = some a) :
    2 ≤ envRefCount env a := by
  induction env generalizing v1 v2 with
  | nil =>
    rw [getEnv_nil] at h1
    cases h1
  | cons x xs ih =>
    cases v1 with
    | zero =>
      cases v2 with
      | zero => exact False.elim (hne rfl)
      | succ v2 =>
        simp [getEnv] at h1 h2
        subst h1
        have hpos := envRefCount_pos_of_getEnv xs v2 a h2
        simp [envRefCount]
        omega
    | succ v1 =>
      cases v2 with
      | zero =>
        simp [getEnv] at h1 h2
        subst h2
        have hpos := envRefCount_pos_of_getEnv xs v1 a h1
        simp [envRefCount]
        omega
      | succ v2 =>
        simp [getEnv] at h1 h2
        have hge := ih v1 v2 (fun heq => hne (congrArg Nat.succ heq)) h1 h2
        cases x with
        | none => exact hge
        | some b =>
          simp [envRefCount]
          omega

theorem envRefCount_setEnv (env : Env) (v : Var) (oa : Option Addr) (a : Addr) :
    envRefCount (setEnv env v oa) a + (if getEnv env v = some a then 1 else 0) =
    envRefCount env a + (if oa = some a then 1 else 0) := by
  induction env generalizing v with
  | nil =>
    induction v with
    | zero =>
      cases oa with
      | none => simp [setEnv, getEnv, envRefCount]
      | some b =>
        by_cases hba : b = a
        · subst hba; simp [setEnv, getEnv, envRefCount]
        · simp [setEnv, getEnv, envRefCount, hba]
    | succ v ih =>
      simp [setEnv, getEnv, envRefCount] at ih ⊢
      exact ih
  | cons x xs ih =>
    cases v with
    | zero =>
      cases x <;> cases oa <;> simp [setEnv, getEnv, envRefCount] <;> omega
    | succ v =>
      have hih := ih v
      cases x with
      | none =>
        simp [setEnv, getEnv, envRefCount]
        exact hih
      | some b =>
        by_cases hgv : getEnv xs v = some a <;>
        by_cases hoa : oa = some a <;>
        by_cases hba : b = a <;>
        simp [setEnv, getEnv, envRefCount, hgv, hoa, hba] at hih ⊢ <;> omega

theorem heapRefCount_setHeap (heap : Heap) (idx : Addr) (oo : Option HeapObj) (a : Addr) :
    heapRefCount (setHeap heap idx oo) a +
      (match getHeap heap idx with | none => 0 | some o => countAddr o.children a) =
    heapRefCount heap a +
      (match oo with | none => 0 | some o => countAddr o.children a) := by
  induction heap generalizing idx with
  | nil =>
    induction idx with
    | zero =>
      cases oo <;> simp [setHeap, getHeap, heapRefCount]
    | succ idx ih =>
      simp [setHeap, getHeap, heapRefCount] at ih ⊢
      exact ih
  | cons x xs ih =>
    cases idx with
    | zero =>
      cases x <;> cases oo <;> simp [setHeap, getHeap, heapRefCount] <;> omega
    | succ idx =>
      have hih := ih idx
      cases x with
      | none =>
        simp [setHeap, getHeap, heapRefCount]
        exact hih
      | some o =>
        simp [setHeap, getHeap, heapRefCount]
        omega

theorem heapRefCount_append (h1 h2 : Heap) (a : Addr) :
    heapRefCount (h1 ++ h2) a = heapRefCount h1 a + heapRefCount h2 a := by
  induction h1 with
  | nil => simp [heapRefCount]
  | cons x xs ih =>
    cases x with
    | none => simp [heapRefCount, ih]
    | some o => simp [heapRefCount, ih, Nat.add_assoc]

theorem countAddr_zero_of_not_mem (xs : List Addr) (a : Addr) (h : a ∉ xs) :
    countAddr xs a = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hne : x ≠ a := fun heq => h (by simp [heq])
    have hnot : a ∉ rest := fun hm => h (by simp [hm])
    simp [countAddr, hne, ih hnot]

theorem countAddr_pos_of_mem (xs : List Addr) (a : Addr) (h : a ∈ xs) :
    0 < countAddr xs a := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    simp only [countAddr]
    cases h with
    | head => simp; omega
    | tail _ hm => have := ih hm; omega

theorem heapRefCount_fresh_addr (st : State) (hwf : WellFormed st) :
    heapRefCount st.heap st.heap.length = 0 := by
  have haux : ∀ (h : Heap) (a : Addr),
      (∀ i o, getHeap h i = some o → a ∉ o.children) → heapRefCount h a = 0 := by
    intro h a hall
    induction h with
    | nil => rfl
    | cons x xs ih =>
      cases x with
      | none =>
        simp [heapRefCount]
        exact ih (fun i o ho => hall (i + 1) o ho)
      | some o =>
        have hnot : a ∉ o.children := hall 0 o rfl
        simp [heapRefCount, countAddr_zero_of_not_mem o.children a hnot]
        exact ih (fun i o ho => hall (i + 1) o ho)
  apply haux
  intro i o ho hmem
  obtain ⟨cobj, hcobj⟩ := hwf.childLive i o st.heap.length ho hmem
  have hlt := getHeap_some_lt_length st.heap st.heap.length cobj hcobj
  exact Nat.lt_irrefl _ hlt

theorem envRefCount_fresh_addr (st : State) (hwf : WellFormed st) :
    envRefCount st.env st.heap.length = 0 := by
  apply envRefCount_zero_of_all_ne
  intro v hv
  obtain ⟨obj, hobj⟩ := hwf.envLive v st.heap.length hv
  have hlt := getHeap_some_lt_length st.heap st.heap.length obj hobj
  exact Nat.lt_irrefl _ hlt

/-- **Theorem 1 (Fundamental Zero-Aliasing Equivalence)**:
    Under `WellFormed st`, for any live non-immortal object `obj` at `a` bound to `v`,
    `ZeroAliased st v a` holds if and only if `obj.rc = 1`. -/
theorem zeroAliased_iff_rc_eq_one (st : State) (v : Var) (a : Addr) (obj : HeapObj)
    (hwf : WellFormed st)
    (hbound : getEnv st.env v = some a)
    (hobj : getHeap st.heap a = some obj)
    (hmut : obj.immortal = false) :
    ZeroAliased st v a ↔ obj.rc = 1 := by
  have hrc : obj.rc = envRefCount st.env a + heapRefCount st.heap a :=
    hwf.rcExact a obj hobj hmut
  constructor
  · intro hza
    have henv : envRefCount st.env a = 1 :=
      envRefCount_eq_one_of_soleRoot st.env v a hza.bound hza.soleRoot
    rw [hrc, henv, hza.noHeapAlias]
  · intro hrc1
    have hpos : 0 < envRefCount st.env a := envRefCount_pos_of_getEnv st.env v a hbound
    have henv1 : envRefCount st.env a = 1 := by omega
    have hheap0 : heapRefCount st.heap a = 0 := by omega
    refine ⟨hbound, ?_, hheap0⟩
    intro v' hne hv'
    have hge2 := envRefCount_ge_two_of_two_roots st.env v v' a (Ne.symm hne) hbound hv'
    omega

/-! ## Part 2: Static Uniqueness (`UNIQ=1`) Lattice & Abstract Ownership Domain -/

/-- Static uniqueness abstract value (`UNIQ=1` dataflow lattice):
    - `uniq1`: statically proven zero-aliased mutable heap object (`rc == 1`, non-immortal)
    - `immortal`: statically proven immortal / rodata object (never mutated in place)
    - `shared`: top element (`UNIQ=0`, possibly aliased, unbound, or unknown provenance) -/
inductive UniqTag where
  | uniq1
  | immortal
  | shared
  deriving Repr, DecidableEq

/-- Conservative join on `UniqTag`: agrees on identical tags, demotes mismatches to `shared`. -/
def UniqTag.join (a b : UniqTag) : UniqTag :=
  if a = b then a else .shared

/-- Lattice order `a ≤ b` iff `join a b = b`. -/
def UniqTag.le (a b : UniqTag) : Prop :=
  UniqTag.join a b = b

theorem UniqTag.join_comm (a b : UniqTag) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem UniqTag.join_assoc (a b c : UniqTag) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem UniqTag.join_idem (a : UniqTag) : a.join a = a := by
  cases a <;> rfl

theorem UniqTag.join_shared_left (a : UniqTag) : UniqTag.shared.join a = .shared := by
  cases a <;> rfl

theorem UniqTag.join_shared_right (a : UniqTag) : a.join .shared = .shared := by
  cases a <;> rfl

theorem UniqTag.le_refl (a : UniqTag) : a.le a := UniqTag.join_idem a

theorem UniqTag.le_antisymm (a b : UniqTag) (h1 : a.le b) (h2 : b.le a) : a = b := by
  rw [UniqTag.le] at h1 h2
  rw [UniqTag.join_comm] at h2
  rw [← h1, h2]

theorem UniqTag.le_trans (a b c : UniqTag) (h1 : a.le b) (h2 : b.le c) : a.le c := by
  unfold UniqTag.le at *
  calc a.join c
      = a.join (b.join c) := by rw [h2]
    _ = (a.join b).join c := by rw [UniqTag.join_assoc]
    _ = b.join c := by rw [h1]
    _ = c := h2

theorem UniqTag.join_is_lub (a b c : UniqTag) :
    (a.join b).le c ↔ a.le c ∧ b.le c := by
  cases a <;> cases b <;> cases c <;> simp [UniqTag.le, UniqTag.join]

/-- Exact characterization of when a CFG join preserves `UNIQ=1`:
    both incoming branches MUST prove `UNIQ=1`. -/
theorem UniqTag.join_eq_uniq1_iff (a b : UniqTag) :
    a.join b = .uniq1 ↔ a = .uniq1 ∧ b = .uniq1 := by
  cases a <;> cases b <;> simp [UniqTag.join]

theorem UniqTag.join_eq_immortal_iff (a b : UniqTag) :
    a.join b = .immortal ↔ a = .immortal ∧ b = .immortal := by
  cases a <;> cases b <;> simp [UniqTag.join]

/-- Abstract register environment mapping each `Var` to a `UniqTag` (default `.shared`). -/
abbrev AbsEnv := List UniqTag

def getAbs (abs : AbsEnv) (v : Var) : UniqTag :=
  match abs, v with
  | [], _ => .shared
  | x :: _, 0 => x
  | _ :: xs, v + 1 => getAbs xs v

def setAbs (abs : AbsEnv) (v : Var) (t : UniqTag) : AbsEnv :=
  match abs, v with
  | [], 0 => [t]
  | [], v + 1 => .shared :: setAbs [] v t
  | _ :: xs, 0 => t :: xs
  | x :: xs, v + 1 => x :: setAbs xs v t

/-- Pointwise conservative CFG join of two abstract environments. -/
def joinAbsEnv (a b : AbsEnv) : AbsEnv :=
  match a, b with
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => x.join y :: joinAbsEnv xs ys

theorem getAbs_nil (v : Var) : getAbs [] v = .shared := by
  cases v <;> rfl

theorem getAbs_setAbs_same (abs : AbsEnv) (v : Var) (t : UniqTag) :
    getAbs (setAbs abs v t) v = t := by
  induction abs generalizing v with
  | nil =>
    induction v with
    | zero => rfl
    | succ v ih => simp [setAbs, getAbs, ih]
  | cons x xs ih =>
    cases v with
    | zero => rfl
    | succ v => simp [setAbs, getAbs, ih]

theorem getAbs_setAbs_ne (abs : AbsEnv) (v w : Var) (t : UniqTag) (h : w ≠ v) :
    getAbs (setAbs abs v t) w = getAbs abs w := by
  induction abs generalizing v w with
  | nil =>
    induction v generalizing w with
    | zero =>
      cases w with
      | zero => exact False.elim (h rfl)
      | succ w => simp [setAbs, getAbs]
    | succ v ih =>
      cases w with
      | zero => rfl
      | succ w =>
        simp [setAbs, getAbs]
        exact ih w (fun heq => h (congrArg Nat.succ heq))
  | cons x xs ih =>
    cases v with
    | zero =>
      cases w with
      | zero => exact False.elim (h rfl)
      | succ w => rfl
    | succ v =>
      cases w with
      | zero => rfl
      | succ w =>
        simp [setAbs, getAbs]
        exact ih v w (fun heq => h (congrArg Nat.succ heq))

theorem getAbs_joinAbsEnv (a b : AbsEnv) (v : Var) :
    getAbs (joinAbsEnv a b) v = (getAbs a v).join (getAbs b v) := by
  induction a generalizing b v with
  | nil =>
    simp [joinAbsEnv, getAbs_nil, UniqTag.join_shared_left]
  | cons x xs ih =>
    cases b with
    | nil =>
      simp [joinAbsEnv, getAbs_nil, UniqTag.join_shared_right]
    | cons y ys =>
      cases v with
      | zero => rfl
      | succ v => simp [joinAbsEnv, getAbs, ih]

/-- Soundness concretization relation `AbsSound abs st`:
    Whenever static analysis asserts `UNIQ=1` on register `v`, `v` is bound to a
    live, non-immortal heap object that is `ZeroAliased` in `st`.
    Whenever static analysis asserts `immortal` on `v`, any bound object is immortal. -/
structure AbsSound (abs : AbsEnv) (st : State) : Prop where
  uniqSound : ∀ v, getAbs abs v = .uniq1 →
    ∃ a obj, getEnv st.env v = some a ∧
      getHeap st.heap a = some obj ∧
      obj.immortal = false ∧
      ZeroAliased st v a
  immortalSound : ∀ v a obj, getAbs abs v = .immortal →
    getEnv st.env v = some a → getHeap st.heap a = some obj → obj.immortal = true

theorem absSound_nil (st : State) : AbsSound [] st := by
  refine ⟨?_, ?_⟩
  · intro v hv; rw [getAbs_nil] at hv; cases hv
  · intro v _ _ hv _ _; rw [getAbs_nil] at hv; cases hv

/-- **Corollary (Static `UNIQ=1` Implies Dynamic `rc == 1`)**:
    Under `WellFormed st` and `AbsSound abs st`, any register tagged `uniq1`
    points to a live non-immortal heap object with `obj.rc = 1`. -/
theorem absSound_uniq1_implies_rc_one (abs : AbsEnv) (st : State) (v : Var)
    (hwf : WellFormed st) (hs : AbsSound abs st) (hu : getAbs abs v = .uniq1) :
    ∃ a obj, getEnv st.env v = some a ∧
      getHeap st.heap a = some obj ∧
      obj.immortal = false ∧
      obj.rc = 1 := by
  obtain ⟨a, obj, hbound, hobj, hmut, hza⟩ := hs.uniqSound v hu
  have hrc1 : obj.rc = 1 := (zeroAliased_iff_rc_eq_one st v a obj hwf hbound hobj hmut).mp hza
  exact ⟨a, obj, hbound, hobj, hmut, hrc1⟩

/-- Conservative CFG join is unconditionally sound from either incoming branch. -/
theorem joinAbsEnv_sound_left (a b : AbsEnv) (st : State) (hsa : AbsSound a st) :
    AbsSound (joinAbsEnv a b) st := by
  refine ⟨?_, ?_⟩
  · intro v hv
    rw [getAbs_joinAbsEnv, UniqTag.join_eq_uniq1_iff] at hv
    exact hsa.uniqSound v hv.1
  · intro v addr obj hv he ho
    rw [getAbs_joinAbsEnv, UniqTag.join_eq_immortal_iff] at hv
    exact hsa.immortalSound v addr obj hv.1 he ho

theorem joinAbsEnv_sound_right (a b : AbsEnv) (st : State) (hsb : AbsSound b st) :
    AbsSound (joinAbsEnv a b) st := by
  refine ⟨?_, ?_⟩
  · intro v hv
    rw [getAbs_joinAbsEnv, UniqTag.join_eq_uniq1_iff] at hv
    exact hsb.uniqSound v hv.2
  · intro v addr obj hv he ho
    rw [getAbs_joinAbsEnv, UniqTag.join_eq_immortal_iff] at hv
    exact hsb.immortalSound v addr obj hv.2 he ho

/-! ## Part 3: FIP Mutation IR & Operational Semantics -/

/-- Mutation lowering mode for functional in-place updates:
    - `dynCowBranch`: runtime `if (!immortal && rc == 1)` branch with copy-on-write fallback
    - `staticFipElide`: branchless direct in-place mutation (0 `rc == 1` checks, 0 copy fallback) -/
inductive MutMode where
  | dynCowBranch
  | staticFipElide
  deriving Repr, DecidableEq

/-- Perceus linear-ownership & FIP mutation IR instructions. -/
inductive Instr where
  | alloc (dst : Var) (fields : List Val)
  | allocImmortal (dst : Var) (fields : List Val)
  | moveLinear (dst src : Var)
  | dupAlias (dst src : Var)
  | storeChild (parent child : Var)
  | dropVar (v : Var)
  | fipMutate (mode : MutMode) (dst src : Var) (idx : FieldIdx) (val : Val)
  deriving Repr, DecidableEq

/-- Decrement `rc` of a non-immortal heap object at `a` by 1. -/
def decRcAt (heap : Heap) (a : Addr) : Heap :=
  match getHeap heap a with
  | none => heap
  | some obj =>
    if obj.immortal then heap
    else setHeap heap a (some { obj with rc := obj.rc - 1 })

/-- Increment `rc` of a non-immortal heap object at `a` by 1. -/
def incRcAt (heap : Heap) (a : Addr) : Heap :=
  match getHeap heap a with
  | none => heap
  | some obj =>
    if obj.immortal then heap
    else setHeap heap a (some { obj with rc := obj.rc + 1 })

/-- Increment `rc` for each child address in `cs` (used when cloning an object). -/
def incRcList (heap : Heap) (cs : List Addr) : Heap :=
  match cs with
  | [] => heap
  | c :: rest => incRcList (incRcAt heap c) rest

/-- Drop the root reference currently stored in variable `v`, decrementing its `rc`. -/
def dropRoot (env : Env) (heap : Heap) (v : Var) : Env × Heap :=
  match getEnv env v with
  | none => (env, heap)
  | some a => (setEnv env v none, decRcAt heap a)

/-- Single-step operational semantics for `Instr`. -/
def stepInstr (st : State) (ins : Instr) : Option State :=
  match ins with
  | .alloc dst fields =>
    let (env1, heap1) := dropRoot st.env st.heap dst
    let newAddr := heap1.length
    let newObj : HeapObj := { rc := 1, immortal := false, fields := fields, children := [] }
    some { st with
      env := setEnv env1 dst (some newAddr),
      heap := heap1 ++ [some newObj] }
  | .allocImmortal dst fields =>
    let (env1, heap1) := dropRoot st.env st.heap dst
    let newAddr := heap1.length
    let newObj : HeapObj := { rc := 1, immortal := true, fields := fields, children := [] }
    some { st with
      env := setEnv env1 dst (some newAddr),
      heap := heap1 ++ [some newObj] }
  | .moveLinear dst src =>
    match getEnv st.env src with
    | none => none
    | some a =>
      if dst = src then
        some st
      else
        let (env1, heap1) := dropRoot st.env st.heap dst
        let env2 := setEnv (setEnv env1 src none) dst (some a)
        some { st with env := env2, heap := heap1 }
  | .dupAlias dst src =>
    match getEnv st.env src with
    | none => none
    | some a =>
      if dst = src then
        some st
      else
        let (env1, heap1) := dropRoot st.env st.heap dst
        let env2 := setEnv env1 dst (some a)
        let heap2 := incRcAt heap1 a
        some { st with env := env2, heap := heap2 }
  | .storeChild parent child =>
    match getEnv st.env parent, getEnv st.env child with
    | some pa, some ca =>
      match getHeap st.heap pa, getHeap st.heap ca with
      | some pobj, some _ =>
        let heap1 := setHeap st.heap pa (some { pobj with children := ca :: pobj.children })
        let heap2 := incRcAt heap1 ca
        some { st with heap := heap2 }
      | _, _ => none
    | _, _ => none
  | .dropVar v =>
    let (env1, heap1) := dropRoot st.env st.heap v
    some { st with env := env1, heap := heap1 }
  | .fipMutate mode dst src idx val =>
    match getEnv st.env src with
    | none => none
    | some a =>
      match getHeap st.heap a with
      | none => none
      | some obj =>
        let newFields := setField obj.fields idx val
        match mode with
        | .dynCowBranch =>
          if !obj.immortal && obj.rc == 1 then
            let (env1, heap1) := if dst = src then (st.env, st.heap) else dropRoot st.env st.heap dst
            let obj1 := match getHeap heap1 a with | some o => o | none => obj
            let heap2 := setHeap heap1 a (some { obj1 with fields := newFields })
            let env2 := setEnv (setEnv env1 src none) dst (some a)
            some { st with
              env := env2,
              heap := heap2,
              rcChecks := st.rcChecks + 1,
              inPlaceWrites := st.inPlaceWrites + 1 }
          else
            let (env1, heap1) := if dst = src then (st.env, st.heap) else dropRoot st.env st.heap dst
            let env2 := setEnv env1 src none
            let heap2 := decRcAt heap1 a
            let heap3 := incRcList heap2 obj.children
            let newAddr := heap3.length
            let cloneObj : HeapObj := {
              rc := 1, immortal := false, fields := newFields, children := obj.children
            }
            some { st with
              env := setEnv env2 dst (some newAddr),
              heap := heap3 ++ [some cloneObj],
              rcChecks := st.rcChecks + 1,
              cowCopies := st.cowCopies + 1 }
        | .staticFipElide =>
          let trip := if !obj.immortal && obj.rc == 1 then 0 else 1
          let (env1, heap1) := if dst = src then (st.env, st.heap) else dropRoot st.env st.heap dst
          let obj1 := match getHeap heap1 a with | some o => o | none => obj
          let heap2 := setHeap heap1 a (some { obj1 with fields := newFields })
          let env2 := setEnv (setEnv env1 src none) dst (some a)
          some { st with
            env := env2,
            heap := heap2,
            inPlaceWrites := st.inPlaceWrites + 1,
            poisonTrips := st.poisonTrips + trip }

/-- Multi-step execution of a linear instruction sequence. -/
def execProg (st : State) (prog : List Instr) : Option State :=
  match prog with
  | [] => some st
  | ins :: rest =>
    match stepInstr st ins with
    | none => none
    | some st' => execProg st' rest

/-! ## Part 4: Forward `UNIQ=1` Dataflow Analyzer & Branch-Elision Pass -/

/-- Forward abstract transfer function for `UNIQ=1` linear-ownership dataflow. -/
def transferInstr (abs : AbsEnv) (ins : Instr) : AbsEnv :=
  match ins with
  | .alloc dst _ => setAbs abs dst .uniq1
  | .allocImmortal dst _ => setAbs abs dst .immortal
  | .moveLinear dst src =>
    if dst = src then abs
    else setAbs (setAbs abs src .shared) dst (getAbs abs src)
  | .dupAlias dst src =>
    setAbs (setAbs abs src .shared) dst .shared
  | .storeChild _ child =>
    setAbs abs child .shared
  | .dropVar v =>
    setAbs abs v .shared
  | .fipMutate mode dst src _ _ =>
    let resTag :=
      match mode with
      | .dynCowBranch => .uniq1
      | .staticFipElide => if getAbs abs src = .uniq1 then .uniq1 else .shared
    if dst = src then setAbs abs dst resTag
    else setAbs (setAbs abs src .shared) dst resTag

/-- Forward abstract transfer over a program. -/
def analyzeProg (abs : AbsEnv) (prog : List Instr) : AbsEnv :=
  match prog with
  | [] => abs
  | ins :: rest => analyzeProg (transferInstr abs ins) rest

/-- Single-instruction `rc == 1` branch-elision rewrite:
    lowers `.dynCowBranch` to `.staticFipElide` iff `getAbs abs src = .uniq1`. -/
def elideInstr (abs : AbsEnv) (ins : Instr) : Instr :=
  match ins with
  | .fipMutate .dynCowBranch dst src idx val =>
    if getAbs abs src = .uniq1 then
      .fipMutate .staticFipElide dst src idx val
    else
      .fipMutate .dynCowBranch dst src idx val
  | other => other

/-- Whole-program `rc == 1` branch-elision pass. -/
def elideFipBranches (abs : AbsEnv) (prog : List Instr) : List Instr :=
  match prog with
  | [] => []
  | ins :: rest =>
    elideInstr abs ins :: elideFipBranches (transferInstr abs ins) rest

/-- Single-instruction count (1 if `elideInstr` elides an `rc == 1` branch, else 0). -/
def countElidedInstr (abs : AbsEnv) (ins : Instr) : Nat :=
  match ins with
  | .fipMutate .dynCowBranch _ src _ _ => if getAbs abs src = .uniq1 then 1 else 0
  | _ => 0

/-- Exact number of `rc == 1` branch checks eliminated by `elideFipBranches`. -/
def countElided (abs : AbsEnv) (prog : List Instr) : Nat :=
  match prog with
  | [] => 0
  | ins :: rest =>
    countElidedInstr abs ins + countElided (transferInstr abs ins) rest

theorem transferInstr_elideInstr_eq (abs : AbsEnv) (ins : Instr) :
    transferInstr abs (elideInstr abs ins) = transferInstr abs ins := by
  cases ins with
  | fipMutate mode dst src idx val =>
    cases mode with
    | dynCowBranch =>
      by_cases hu : getAbs abs src = .uniq1
      · simp [elideInstr, transferInstr, hu]
      · simp [elideInstr, transferInstr, hu]
    | staticFipElide => rfl
  | _ => rfl

/-! ## Part 5: Helper Invariants & Main Soundness Theorems -/

/-! ### Heap Mutation Helper Lemmas -/

theorem getHeap_decRcAt_ne (heap : Heap) (a b : Addr) (h : b ≠ a) :
    getHeap (decRcAt heap a) b = getHeap heap b := by
  unfold decRcAt
  cases getHeap heap a with
  | none => rfl
  | some obj =>
    by_cases himm : obj.immortal = true
    · simp [himm]
    · simp [himm, getHeap_setHeap_ne heap a b _ h]

theorem getHeap_incRcAt_ne (heap : Heap) (a b : Addr) (h : b ≠ a) :
    getHeap (incRcAt heap a) b = getHeap heap b := by
  unfold incRcAt
  cases getHeap heap a with
  | none => rfl
  | some obj =>
    by_cases himm : obj.immortal = true
    · simp [himm]
    · simp [himm, getHeap_setHeap_ne heap a b _ h]

theorem heapRefCount_decRcAt (heap : Heap) (a x : Addr) :
    heapRefCount (decRcAt heap a) x = heapRefCount heap x := by
  unfold decRcAt
  cases hget : getHeap heap a with
  | none => rfl
  | some obj =>
    by_cases himm : obj.immortal = true
    · simp [himm]
    · have hf : obj.immortal = false := Bool.eq_false_iff.mpr himm
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have h := heapRefCount_setHeap heap a (some { obj with rc := obj.rc - 1, immortal := false }) x
      rw [hget] at h; dsimp at h
      omega

theorem heapRefCount_incRcAt (heap : Heap) (a x : Addr) :
    heapRefCount (incRcAt heap a) x = heapRefCount heap x := by
  unfold incRcAt
  cases hget : getHeap heap a with
  | none => rfl
  | some obj =>
    by_cases himm : obj.immortal = true
    · simp [himm]
    · have hf : obj.immortal = false := Bool.eq_false_iff.mpr himm
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have h := heapRefCount_setHeap heap a (some { obj with rc := obj.rc + 1, immortal := false }) x
      rw [hget] at h; dsimp at h
      omega

theorem heapRefCount_incRcList (heap : Heap) (cs : List Addr) (x : Addr) :
    heapRefCount (incRcList heap cs) x = heapRefCount heap x := by
  induction cs generalizing heap with
  | nil => rfl
  | cons c rest ih =>
    simp [incRcList, ih, heapRefCount_incRcAt]

theorem length_setHeap_of_some (heap : Heap) (a : Addr) (obj : HeapObj) (oo : Option HeapObj)
    (h : getHeap heap a = some obj) : (setHeap heap a oo).length = heap.length := by
  induction heap generalizing a with
  | nil => rw [getHeap_nil] at h; cases h
  | cons x xs ih =>
    cases a with
    | zero => rfl
    | succ a =>
      simp [setHeap, List.length]
      exact ih a h

theorem length_decRcAt (heap : Heap) (a : Addr) :
    (decRcAt heap a).length = heap.length := by
  unfold decRcAt
  cases hget : getHeap heap a with
  | none => rfl
  | some obj =>
    by_cases himm : obj.immortal = true
    · simp [himm]
    · simp [himm, length_setHeap_of_some heap a obj _ hget]

theorem length_incRcAt (heap : Heap) (a : Addr) :
    (incRcAt heap a).length = heap.length := by
  unfold incRcAt
  cases hget : getHeap heap a with
  | none => rfl
  | some obj =>
    by_cases himm : obj.immortal = true
    · simp [himm]
    · simp [himm, length_setHeap_of_some heap a obj _ hget]

theorem length_incRcList (heap : Heap) (cs : List Addr) :
    (incRcList heap cs).length = heap.length := by
  induction cs generalizing heap with
  | nil => rfl
  | cons c rest ih => simp [incRcList, ih, length_incRcAt]

theorem getHeap_decRcAt_spec (heap : Heap) (a b : Addr) :
    match getHeap heap b with
    | none => getHeap (decRcAt heap a) b = none
    | some obj =>
      getHeap (decRcAt heap a) b =
        some (if b = a ∧ obj.immortal = false then { obj with rc := obj.rc - 1 } else obj) := by
  by_cases hba : b = a
  · subst hba
    unfold decRcAt
    cases hget : getHeap heap b with
    | none => exact hget
    | some obj =>
      by_cases himm : obj.immortal = true
      · simp [himm, hget]
      · have hfalse : obj.immortal = false := Bool.eq_false_iff.mpr himm
        simp [hfalse, getHeap_setHeap_same]
  · rw [getHeap_decRcAt_ne heap a b hba]
    cases getHeap heap b with
    | none => rfl
    | some obj => simp [hba]

theorem getHeap_incRcAt_spec (heap : Heap) (a b : Addr) :
    match getHeap heap b with
    | none => getHeap (incRcAt heap a) b = none
    | some obj =>
      getHeap (incRcAt heap a) b =
        some (if b = a ∧ obj.immortal = false then { obj with rc := obj.rc + 1 } else obj) := by
  by_cases hba : b = a
  · subst hba
    unfold incRcAt
    cases hget : getHeap heap b with
    | none => exact hget
    | some obj =>
      by_cases himm : obj.immortal = true
      · simp [himm, hget]
      · have hfalse : obj.immortal = false := Bool.eq_false_iff.mpr himm
        simp [hfalse, getHeap_setHeap_same]
  · rw [getHeap_incRcAt_ne heap a b hba]
    cases getHeap heap b with
    | none => rfl
    | some obj => simp [hba]

theorem getHeap_incRcList_spec (heap : Heap) (cs : List Addr) (b : Addr) :
    match getHeap heap b with
    | none => getHeap (incRcList heap cs) b = none
    | some obj =>
      getHeap (incRcList heap cs) b =
        some (if obj.immortal = false then { obj with rc := obj.rc + countAddr cs b } else obj) := by
  induction cs generalizing heap with
  | nil =>
    cases hget : getHeap heap b with
    | none => exact hget
    | some obj =>
      by_cases himm : obj.immortal = false <;> (simp [incRcList, countAddr, hget, himm]; try (cases obj; simp_all))
  | cons c rest ih =>
    simp only [incRcList, countAddr]
    have hstep := getHeap_incRcAt_spec heap c b
    have hrec := ih (incRcAt heap c)
    cases hget : getHeap heap b with
    | none =>
      rw [hget] at hstep
      rw [hstep] at hrec
      exact hrec
    | some obj =>
      rw [hget] at hstep
      rw [hstep] at hrec
      by_cases hbc : b = c
      · subst hbc
        by_cases himm : obj.immortal = false
        · simp [himm] at hrec ⊢
          rw [hrec]
          congr 1; congr 1
          omega
        · simp [himm] at hrec ⊢
          exact hrec
      · have hcb : c ≠ b := Ne.symm hbc
        by_cases himm : obj.immortal = false
        · simp [hbc, hcb, himm] at hrec ⊢
          exact hrec
        · simp [hbc, himm] at hrec ⊢
          exact hrec

/-- `dropRoot` preserves `WellFormed`. -/
theorem dropRoot_wellFormed (st : State) (v : Var) (hwf : WellFormed st) :
    let (env1, heap1) := dropRoot st.env st.heap v
    WellFormed { st with env := env1, heap := heap1 } := by
  dsimp only [dropRoot]
  cases hv : getEnv st.env v with
  | none => exact hwf
  | some oldAddr =>
    refine ⟨?_, ?_, ?_⟩
    · intro w a hw
      by_cases hwv : w = v
      · subst hwv; rw [getEnv_setEnv_same] at hw; cases hw
      · rw [getEnv_setEnv_ne _ _ _ _ hwv] at hw
        obtain ⟨obj, hobj⟩ := hwf.envLive w a hw
        have hspec := getHeap_decRcAt_spec st.heap oldAddr a
        rw [hobj] at hspec
        exact ⟨_, hspec⟩
    · intro a obj c ha hmem
      have hspec := getHeap_decRcAt_spec st.heap oldAddr a
      cases horig : getHeap st.heap a with
      | none => rw [horig] at hspec; rw [hspec] at ha; cases ha
      | some o0 =>
        rw [horig] at hspec; rw [hspec] at ha
        injection ha with haeq
        have hchildren : obj.children = o0.children := by
          rw [← haeq]; split <;> rfl
        rw [hchildren] at hmem
        obtain ⟨cobj, hcobj⟩ := hwf.childLive a o0 c horig hmem
        have hcspec := getHeap_decRcAt_spec st.heap oldAddr c
        rw [hcobj] at hcspec
        exact ⟨_, hcspec⟩
    · intro a obj ha hmut
      have hspec := getHeap_decRcAt_spec st.heap oldAddr a
      cases horig : getHeap st.heap a with
      | none => rw [horig] at hspec; rw [hspec] at ha; cases ha
      | some o0 =>
        rw [horig] at hspec; rw [hspec] at ha
        injection ha with haeq
        have himm0 : o0.immortal = false := by
          rw [← haeq] at hmut; split at hmut <;> exact hmut
        have hrc0 := hwf.rcExact a o0 horig himm0
        have henv := envRefCount_setEnv st.env v none a
        have hheap := heapRefCount_decRcAt st.heap oldAddr a
        unfold totalRefCount at hrc0 ⊢
        by_cases haold : a = oldAddr
        · subst haold
          have hpos := envRefCount_pos_of_getEnv st.env v a hv
          simp [himm0] at haeq
          rw [hv] at henv
          simp at henv
          rw [← haeq]
          dsimp at *
          omega
        · simp [haold, himm0] at haeq
          have hvne : getEnv st.env v ≠ some a := by
            rw [hv]; intro heq; exact haold (Option.some.inj heq).symm
          simp [hvne] at henv
          rw [← haeq]
          dsimp at *
          omega

/-- `dropRoot` preserves `AbsSound` on all registers other than `v` (setting `v` to `.shared`). -/
theorem dropRoot_absSound (st : State) (abs : AbsEnv) (v : Var)
    (hs : AbsSound abs st) :
    let (env1, heap1) := dropRoot st.env st.heap v
    AbsSound (setAbs abs v .shared) { st with env := env1, heap := heap1 } := by
  dsimp only [dropRoot]
  cases hv : getEnv st.env v with
  | none =>
    refine ⟨?_, ?_⟩
    · intro w hw
      by_cases hwv : w = v
      · subst hwv; rw [getAbs_setAbs_same] at hw; cases hw
      · rw [getAbs_setAbs_ne _ _ _ _ hwv] at hw
        exact hs.uniqSound w hw
    · intro w a obj hw he ho
      by_cases hwv : w = v
      · subst hwv; rw [getAbs_setAbs_same] at hw; cases hw
      · rw [getAbs_setAbs_ne _ _ _ _ hwv] at hw
        exact hs.immortalSound w a obj hw he ho
  | some oldAddr =>
    refine ⟨?_, ?_⟩
    · intro w hw
      by_cases hwv : w = v
      · subst hwv; rw [getAbs_setAbs_same] at hw; cases hw
      · rw [getAbs_setAbs_ne _ _ _ _ hwv] at hw
        obtain ⟨a, obj, hbound, hobj, hmut, hza⟩ := hs.uniqSound w hw
        have ha_ne : a ≠ oldAddr := by
          intro heq; subst heq
          exact hza.soleRoot v (Ne.symm hwv) hv
        refine ⟨a, obj, ?_, ?_, hmut, ?_⟩
        · rw [getEnv_setEnv_ne _ _ _ _ hwv]; exact hbound
        · rw [getHeap_decRcAt_ne _ _ _ ha_ne]; exact hobj
        · refine ⟨?_, ?_, ?_⟩
          · rw [getEnv_setEnv_ne _ _ _ _ hwv]; exact hbound
          · intro w' hw'
            by_cases hw'v : w' = v
            · subst hw'v; rw [getEnv_setEnv_same]; simp
            · rw [getEnv_setEnv_ne _ _ _ _ hw'v]; exact hza.soleRoot w' hw'
          · rw [heapRefCount_decRcAt]; exact hza.noHeapAlias
    · intro w a obj hw he ho
      by_cases hwv : w = v
      · subst hwv; rw [getAbs_setAbs_same] at hw; cases hw
      · rw [getAbs_setAbs_ne _ _ _ _ hwv] at hw
        rw [getEnv_setEnv_ne _ _ _ _ hwv] at he
        have hspec := getHeap_decRcAt_spec st.heap oldAddr a
        cases horig : getHeap st.heap a with
        | none => rw [horig] at hspec; rw [hspec] at ho; cases ho
        | some o0 =>
          rw [horig] at hspec; rw [hspec] at ho
          injection ho with hoeq
          have himm0 := hs.immortalSound w a o0 hw he horig
          rw [← hoeq]; simp [himm0]

/-- **Theorem 2 (Single-Step Dataflow Soundness & Preservation)**:
    For every instruction `ins`, if `WellFormed st`, `AbsSound abs st`, and
    `stepInstr st ins = some st'`, then `WellFormed st'` and
    `AbsSound (transferInstr abs ins) st'`. -/
theorem transferInstr_sound (st st' : State) (abs : AbsEnv) (ins : Instr)
    (hwf : WellFormed st) (hs : AbsSound abs st)
    (hstep : stepInstr st ins = some st') :
    WellFormed st' ∧ AbsSound (transferInstr abs ins) st' := by
  cases ins with
  | alloc dst fields =>
    simp only [stepInstr] at hstep
    have hwf1 := dropRoot_wellFormed st dst hwf
    have hs1 := dropRoot_absSound st abs dst hs
    cases hdrop : dropRoot st.env st.heap dst with
    | mk env1 heap1 =>
    simp only [hdrop] at hstep hwf1 hs1
    injection hstep with hst'
    subst hst'
    have hdst_none : getEnv env1 dst = none := by
      unfold dropRoot at hdrop
      cases h : getEnv st.env dst with
      | none => rw [h] at hdrop; injection hdrop with he _; rw [← he]; exact h
      | some _ => rw [h] at hdrop; injection hdrop with he _; rw [← he]; exact getEnv_setEnv_same st.env dst none
    have hfresh_env : envRefCount env1 heap1.length = 0 :=
      envRefCount_fresh_addr { st with env := env1, heap := heap1 } hwf1
    have hfresh_heap : heapRefCount heap1 heap1.length = 0 :=
      heapRefCount_fresh_addr { st with env := env1, heap := heap1 } hwf1
    let newObj : HeapObj := { rc := 1, immortal := false, fields := fields, children := [] }
    constructor
    · refine ⟨?_, ?_, ?_⟩
      · intro w a hw
        by_cases hwd : w = dst
        · subst hwd
          rw [getEnv_setEnv_same] at hw
          injection hw with ha
          subst ha
          exact ⟨newObj, getHeap_append_at_length heap1 (some newObj)⟩
        · rw [getEnv_setEnv_ne _ _ _ _ hwd] at hw
          obtain ⟨o, ho⟩ := hwf1.envLive w a hw
          have hlt := getHeap_some_lt_length heap1 a o ho
          exact ⟨o, by rw [getHeap_append_left heap1 [some newObj] a hlt]; exact ho⟩
      · intro a o c ha hmem
        rw [getHeap_append_single_cases] at ha
        by_cases hlen : a = heap1.length
        · simp [hlen] at ha; subst ha; cases hmem
        · by_cases hlt : a < heap1.length
          · simp [hlen, hlt] at ha
            obtain ⟨co, hco⟩ := hwf1.childLive a o c ha hmem
            have hclt := getHeap_some_lt_length heap1 c co hco
            exact ⟨co, by rw [getHeap_append_left heap1 [some newObj] c hclt]; exact hco⟩
          · simp [hlen, hlt] at ha
      · intro a o ha hmut
        rw [getHeap_append_single_cases] at ha
        have henv := envRefCount_setEnv env1 dst (some heap1.length) a
        have hheap := heapRefCount_append heap1 [some newObj] a
        have htail : heapRefCount [some newObj] a = 0 := rfl
        rw [htail, Nat.add_zero] at hheap
        unfold totalRefCount
        by_cases hlen : a = heap1.length
        · subst hlen
          simp at ha; subst ha
          simp [hdst_none] at henv
          dsimp only at *
          rw [hheap, hfresh_heap]
          omega
        · by_cases hlt : a < heap1.length
          · simp [hlen, hlt] at ha
            have hrc0 := hwf1.rcExact a o ha hmut
            unfold totalRefCount at hrc0
            have hne' : some heap1.length ≠ some a := fun heq => hlen (Option.some.inj heq).symm
            simp [hdst_none, hne'] at henv
            dsimp only at *
            rw [hheap]
            omega
          · simp [hlen, hlt] at ha
    · refine ⟨?_, ?_⟩
      · intro w hw
        simp only [transferInstr] at hw
        by_cases hwd : w = dst
        · subst hwd
          refine ⟨heap1.length, newObj, getEnv_setEnv_same _ _ _,
            getHeap_append_at_length heap1 (some newObj), rfl, ?_⟩
          refine ⟨getEnv_setEnv_same _ _ _, ?_, ?_⟩
          · intro w' hw' hget
            rw [getEnv_setEnv_ne _ _ _ _ hw'] at hget
            obtain ⟨o, ho⟩ := hwf1.envLive w' heap1.length hget
            exact Nat.lt_irrefl _ (getHeap_some_lt_length heap1 heap1.length o ho)
          · rw [heapRefCount_append]; simp [heapRefCount, countAddr, hfresh_heap]
        · rw [getAbs_setAbs_ne _ _ _ _ hwd] at hw
          have hw1 : getAbs (setAbs abs dst .shared) w = .uniq1 := by
            rw [getAbs_setAbs_ne _ _ _ _ hwd]; exact hw
          obtain ⟨a, o, hbound, hobj, hmut, hza⟩ := hs1.uniqSound w hw1
          have hlt := getHeap_some_lt_length heap1 a o hobj
          have hne : heap1.length ≠ a := Nat.ne_of_gt hlt
          refine ⟨a, o, ?_, ?_, hmut, ?_⟩
          · rw [getEnv_setEnv_ne _ _ _ _ hwd]; exact hbound
          · rw [getHeap_append_left heap1 [some newObj] a hlt]; exact hobj
          · refine ⟨by rw [getEnv_setEnv_ne _ _ _ _ hwd]; exact hbound, ?_, ?_⟩
            · intro w' hw'
              by_cases hw'd : w' = dst
              · subst hw'd; rw [getEnv_setEnv_same]; intro heq; exact hne (Option.some.inj heq)
              · rw [getEnv_setEnv_ne _ _ _ _ hw'd]; exact hza.soleRoot w' hw'
            · rw [heapRefCount_append]; simp [heapRefCount, countAddr, hza.noHeapAlias]
      · intro w a o hw he ho
        simp only [transferInstr] at hw
        by_cases hwd : w = dst
        · subst hwd; rw [getAbs_setAbs_same] at hw; cases hw
        · rw [getAbs_setAbs_ne _ _ _ _ hwd] at hw
          rw [getEnv_setEnv_ne _ _ _ _ hwd] at he
          have hw1 : getAbs (setAbs abs dst .shared) w = .immortal := by
            rw [getAbs_setAbs_ne _ _ _ _ hwd]; exact hw
          obtain ⟨o0, ho0⟩ := hwf1.envLive w a he
          have hlt := getHeap_some_lt_length heap1 a o0 ho0
          rw [getHeap_append_left heap1 [some newObj] a hlt] at ho
          exact hs1.immortalSound w a o hw1 he ho

  | allocImmortal dst fields =>
    simp only [stepInstr] at hstep
    have hwf1 := dropRoot_wellFormed st dst hwf
    have hs1 := dropRoot_absSound st abs dst hs
    cases hdrop : dropRoot st.env st.heap dst with
    | mk env1 heap1 =>
    simp only [hdrop] at hstep hwf1 hs1
    injection hstep with hst'
    subst hst'
    have hdst_none : getEnv env1 dst = none := by
      unfold dropRoot at hdrop
      cases h : getEnv st.env dst with
      | none => rw [h] at hdrop; injection hdrop with he _; rw [← he]; exact h
      | some _ => rw [h] at hdrop; injection hdrop with he _; rw [← he]; exact getEnv_setEnv_same st.env dst none
    let newObj : HeapObj := { rc := 1, immortal := true, fields := fields, children := [] }
    constructor
    · refine ⟨?_, ?_, ?_⟩
      · intro w a hw
        by_cases hwd : w = dst
        · subst hwd
          rw [getEnv_setEnv_same] at hw
          injection hw with ha; subst ha
          exact ⟨newObj, getHeap_append_at_length heap1 (some newObj)⟩
        · rw [getEnv_setEnv_ne _ _ _ _ hwd] at hw
          obtain ⟨o, ho⟩ := hwf1.envLive w a hw
          have hlt := getHeap_some_lt_length heap1 a o ho
          exact ⟨o, by rw [getHeap_append_left heap1 [some newObj] a hlt]; exact ho⟩
      · intro a o c ha hmem
        rw [getHeap_append_single_cases] at ha
        by_cases hlen : a = heap1.length
        · simp [hlen] at ha; subst ha; cases hmem
        · by_cases hlt : a < heap1.length
          · simp [hlen, hlt] at ha
            obtain ⟨co, hco⟩ := hwf1.childLive a o c ha hmem
            have hclt := getHeap_some_lt_length heap1 c co hco
            exact ⟨co, by rw [getHeap_append_left heap1 [some newObj] c hclt]; exact hco⟩
          · simp [hlen, hlt] at ha
      · intro a o ha hmut
        rw [getHeap_append_single_cases] at ha
        have henv := envRefCount_setEnv env1 dst (some heap1.length) a
        have hheap := heapRefCount_append heap1 [some newObj] a
        have htail : heapRefCount [some newObj] a = 0 := rfl
        rw [htail, Nat.add_zero] at hheap
        unfold totalRefCount
        by_cases hlen : a = heap1.length
        · subst hlen; simp at ha; subst ha; cases hmut
        · by_cases hlt : a < heap1.length
          · simp [hlen, hlt] at ha
            have hrc0 := hwf1.rcExact a o ha hmut
            unfold totalRefCount at hrc0
            have hne' : some heap1.length ≠ some a := fun heq => hlen (Option.some.inj heq).symm
            simp [hdst_none, hne'] at henv
            dsimp only at *
            rw [hheap]
            omega
          · simp [hlen, hlt] at ha
    · refine ⟨?_, ?_⟩
      · intro w hw
        simp only [transferInstr] at hw
        by_cases hwd : w = dst
        · subst hwd; rw [getAbs_setAbs_same] at hw; cases hw
        · rw [getAbs_setAbs_ne _ _ _ _ hwd] at hw
          have hw1 : getAbs (setAbs abs dst .shared) w = .uniq1 := by
            rw [getAbs_setAbs_ne _ _ _ _ hwd]; exact hw
          obtain ⟨a, o, hbound, hobj, hmut, hza⟩ := hs1.uniqSound w hw1
          have hlt := getHeap_some_lt_length heap1 a o hobj
          have hne : heap1.length ≠ a := Nat.ne_of_gt hlt
          refine ⟨a, o, ?_, ?_, hmut, ?_⟩
          · rw [getEnv_setEnv_ne _ _ _ _ hwd]; exact hbound
          · rw [getHeap_append_left heap1 [some newObj] a hlt]; exact hobj
          · refine ⟨by rw [getEnv_setEnv_ne _ _ _ _ hwd]; exact hbound, ?_, ?_⟩
            · intro w' hw'
              by_cases hw'd : w' = dst
              · subst hw'd; rw [getEnv_setEnv_same]; intro heq; exact hne (Option.some.inj heq)
              · rw [getEnv_setEnv_ne _ _ _ _ hw'd]; exact hza.soleRoot w' hw'
            · rw [heapRefCount_append]; simp [heapRefCount, countAddr, hza.noHeapAlias]
      · intro w a o hw he ho
        simp only [transferInstr] at hw
        by_cases hwd : w = dst
        · subst hwd
          rw [getEnv_setEnv_same] at he
          injection he with ha; subst ha
          rw [getHeap_append_at_length] at ho
          injection ho with hoo; subst hoo; rfl
        · rw [getAbs_setAbs_ne _ _ _ _ hwd] at hw
          rw [getEnv_setEnv_ne _ _ _ _ hwd] at he
          have hw1 : getAbs (setAbs abs dst .shared) w = .immortal := by
            rw [getAbs_setAbs_ne _ _ _ _ hwd]; exact hw
          obtain ⟨o0, ho0⟩ := hwf1.envLive w a he
          have hlt := getHeap_some_lt_length heap1 a o0 ho0
          rw [getHeap_append_left heap1 [some newObj] a hlt] at ho
          exact hs1.immortalSound w a o hw1 he ho

  | moveLinear dst src =>
    simp only [stepInstr] at hstep
    cases hsrc : getEnv st.env src with
    | none => rw [hsrc] at hstep; cases hstep
    | some a =>
      rw [hsrc] at hstep
      by_cases hds : dst = src
      · simp [hds] at hstep
        subst hstep
        simp [transferInstr, hds]
        exact ⟨hwf, hs⟩
      · simp only [hds, ↓reduceIte] at hstep
        have hwf1 := dropRoot_wellFormed st dst hwf
        have hs1 := dropRoot_absSound st abs dst hs
        cases hdrop : dropRoot st.env st.heap dst with
        | mk env1 heap1 =>
        simp only [hdrop] at hstep hwf1 hs1
        injection hstep with hst'
        subst hst'
        have hdst_none : getEnv env1 dst = none := by
          unfold dropRoot at hdrop
          cases h : getEnv st.env dst with
          | none => rw [h] at hdrop; injection hdrop with he _; rw [← he]; exact h
          | some _ => rw [h] at hdrop; injection hdrop with he _; rw [← he]; exact getEnv_setEnv_same st.env dst none
        have hsrc1 : getEnv env1 src = some a := by
          unfold dropRoot at hdrop
          cases h : getEnv st.env dst with
          | none => rw [h] at hdrop; injection hdrop with he _; rw [← he]; exact hsrc
          | some _ => rw [h] at hdrop; injection hdrop with he _; rw [← he, getEnv_setEnv_ne _ _ _ _ (Ne.symm hds)]; exact hsrc
        have hsrc_live : ∃ obj, getHeap heap1 a = some obj := hwf1.envLive src a hsrc1
        constructor
        · refine ⟨?_, ?_, ?_⟩
          · intro w b hw
            by_cases hwd : w = dst
            · subst hwd; rw [getEnv_setEnv_same] at hw; injection hw with hb; subst hb; exact hsrc_live
            · rw [getEnv_setEnv_ne _ _ _ _ hwd] at hw
              by_cases hws : w = src
              · subst hws; rw [getEnv_setEnv_same] at hw; cases hw
              · rw [getEnv_setEnv_ne _ _ _ _ hws] at hw
                exact hwf1.envLive w b hw
          · exact hwf1.childLive
          · intro b o hb hmut
            have hrc1 := hwf1.rcExact b o hb hmut
            have h1 := envRefCount_setEnv env1 src none b
            have h2 := envRefCount_setEnv (setEnv env1 src none) dst (some a) b
            have hdst2 : getEnv (setEnv env1 src none) dst = none := by
              rw [getEnv_setEnv_ne _ _ _ _ hds]; exact hdst_none
            rw [hsrc1] at h1
            rw [hdst2] at h2
            simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero] at h1 h2
            unfold totalRefCount at hrc1 ⊢
            dsimp only at *
            omega
        · refine ⟨?_, ?_⟩
          · intro w hw
            simp only [transferInstr, hds, ↓reduceIte] at hw
            by_cases hwd : w = dst
            · subst hwd
              rw [getAbs_setAbs_same] at hw
              have hsrc_uniq : getAbs (setAbs abs w .shared) src = .uniq1 := by
                rw [getAbs_setAbs_ne _ _ _ _ (Ne.symm hds)]; exact hw
              obtain ⟨a', o, hbound, hobj, hmut, hza⟩ := hs1.uniqSound src hsrc_uniq
              rw [hsrc1] at hbound; injection hbound with haeq; subst haeq
              refine ⟨a, o, getEnv_setEnv_same _ _ _, hobj, hmut, ?_⟩
              refine ⟨getEnv_setEnv_same _ _ _, ?_, hza.noHeapAlias⟩
              intro w' hw'
              rw [getEnv_setEnv_ne _ _ _ _ hw']
              by_cases hw's : w' = src
              · subst hw's; rw [getEnv_setEnv_same]; simp
              · rw [getEnv_setEnv_ne _ _ _ _ hw's]; exact hza.soleRoot w' hw's
            · rw [getAbs_setAbs_ne _ _ _ _ hwd] at hw
              by_cases hws : w = src
              · subst hws; rw [getAbs_setAbs_same] at hw; cases hw
              · rw [getAbs_setAbs_ne _ _ _ _ hws] at hw
                have hw1 : getAbs (setAbs abs dst .shared) w = .uniq1 := by
                  rw [getAbs_setAbs_ne _ _ _ _ hwd]; exact hw
                obtain ⟨b, o, hbound, hobj, hmut, hza⟩ := hs1.uniqSound w hw1
                have hba : b ≠ a := by
                  intro heq; subst heq
                  exact hza.soleRoot src (Ne.symm hws) hsrc1
                refine ⟨b, o, ?_, hobj, hmut, ?_⟩
                · rw [getEnv_setEnv_ne _ _ _ _ hwd, getEnv_setEnv_ne _ _ _ _ hws]; exact hbound
                · refine ⟨by rw [getEnv_setEnv_ne _ _ _ _ hwd, getEnv_setEnv_ne _ _ _ _ hws]; exact hbound,
                    ?_, hza.noHeapAlias⟩
                  intro w' hw'
                  by_cases hw'd : w' = dst
                  · subst hw'd; rw [getEnv_setEnv_same]
                    intro heq; exact hba (Option.some.inj heq).symm
                  · rw [getEnv_setEnv_ne _ _ _ _ hw'd]
                    by_cases hw's : w' = src
                    · subst hw's; rw [getEnv_setEnv_same]; simp
                    · rw [getEnv_setEnv_ne _ _ _ _ hw's]; exact hza.soleRoot w' hw'
          · intro w b o hw he ho
            simp only [transferInstr, hds, ↓reduceIte] at hw
            by_cases hwd : w = dst
            · subst hwd
              rw [getAbs_setAbs_same] at hw
              rw [getEnv_setEnv_same] at he
              injection he with hb; subst hb
              have hsrc_imm : getAbs (setAbs abs w .shared) src = .immortal := by
                rw [getAbs_setAbs_ne _ _ _ _ (Ne.symm hds)]; exact hw
              exact hs1.immortalSound src a o hsrc_imm hsrc1 ho
            · rw [getAbs_setAbs_ne _ _ _ _ hwd] at hw
              rw [getEnv_setEnv_ne _ _ _ _ hwd] at he
              by_cases hws : w = src
              · subst hws; rw [getAbs_setAbs_same] at hw; cases hw
              · rw [getAbs_setAbs_ne _ _ _ _ hws] at hw
                rw [getEnv_setEnv_ne _ _ _ _ hws] at he
                have hw1 : getAbs (setAbs abs dst .shared) w = .immortal := by
                  rw [getAbs_setAbs_ne _ _ _ _ hwd]; exact hw
                exact hs1.immortalSound w b o hw1 he ho

  | dupAlias dst src =>
    simp only [stepInstr] at hstep
    cases hsrc : getEnv st.env src with
    | none => rw [hsrc] at hstep; cases hstep
    | some a =>
      rw [hsrc] at hstep
      by_cases hds : dst = src
      · simp [hds] at hstep
        subst hstep
        refine ⟨hwf, ⟨?_, ?_⟩⟩
        · intro w hw
          simp only [transferInstr] at hw
          by_cases hwd : w = dst
          · subst hwd; rw [getAbs_setAbs_same] at hw; cases hw
          · rw [getAbs_setAbs_ne _ _ _ _ hwd] at hw
            rw [getAbs_setAbs_ne _ _ _ _ (by rw [← hds]; exact hwd)] at hw
            exact hs.uniqSound w hw
        · intro w b o hw he ho
          simp only [transferInstr] at hw
          by_cases hwd : w = dst
          · subst hwd; rw [getAbs_setAbs_same] at hw; cases hw
          · rw [getAbs_setAbs_ne _ _ _ _ hwd] at hw
            rw [getAbs_setAbs_ne _ _ _ _ (by rw [← hds]; exact hwd)] at hw
            exact hs.immortalSound w b o hw he ho
      · simp only [hds, ↓reduceIte] at hstep
        have hwf1 := dropRoot_wellFormed st dst hwf
        have hs1 := dropRoot_absSound st abs dst hs
        cases hdrop : dropRoot st.env st.heap dst with
        | mk env1 heap1 =>
        simp only [hdrop] at hstep hwf1 hs1
        injection hstep with hst'
        subst hst'
        have hdst_none : getEnv env1 dst = none := by
          unfold dropRoot at hdrop
          cases h : getEnv st.env dst with
          | none => rw [h] at hdrop; injection hdrop with he _; rw [← he]; exact h
          | some _ => rw [h] at hdrop; injection hdrop with he _; rw [← he]; exact getEnv_setEnv_same st.env dst none
        have hsrc1 : getEnv env1 src = some a := by
          unfold dropRoot at hdrop
          cases h : getEnv st.env dst with
          | none => rw [h] at hdrop; injection hdrop with he _; rw [← he]; exact hsrc
          | some _ => rw [h] at hdrop; injection hdrop with he _; rw [← he, getEnv_setEnv_ne _ _ _ _ (Ne.symm hds)]; exact hsrc
        constructor
        · refine ⟨?_, ?_, ?_⟩
          · intro w b hw
            by_cases hwd : w = dst
            · subst hwd
              rw [getEnv_setEnv_same] at hw
              injection hw with hb; subst hb
              obtain ⟨o, ho⟩ := hwf1.envLive src a hsrc1
              have hspec := getHeap_incRcAt_spec heap1 a a
              rw [ho] at hspec
              exact ⟨_, hspec⟩
            · rw [getEnv_setEnv_ne _ _ _ _ hwd] at hw
              obtain ⟨o, ho⟩ := hwf1.envLive w b hw
              have hspec := getHeap_incRcAt_spec heap1 a b
              rw [ho] at hspec
              exact ⟨_, hspec⟩
          · intro b o c hb hmem
            have hspec := getHeap_incRcAt_spec heap1 a b
            cases horig : getHeap heap1 b with
            | none => rw [horig] at hspec; rw [hspec] at hb; cases hb
            | some o0 =>
              rw [horig] at hspec; rw [hspec] at hb
              injection hb with hbeq
              have hch : o.children = o0.children := by rw [← hbeq]; split <;> rfl
              rw [hch] at hmem
              obtain ⟨co, hco⟩ := hwf1.childLive b o0 c horig hmem
              have hcspec := getHeap_incRcAt_spec heap1 a c
              rw [hco] at hcspec
              exact ⟨_, hcspec⟩
          · intro b o hb hmut
            have hspec := getHeap_incRcAt_spec heap1 a b
            cases horig : getHeap heap1 b with
            | none => rw [horig] at hspec; rw [hspec] at hb; cases hb
            | some o0 =>
              rw [horig] at hspec; rw [hspec] at hb
              injection hb with hbeq
              have himm0 : o0.immortal = false := by
                rw [← hbeq] at hmut; split at hmut <;> exact hmut
              have hrc1 := hwf1.rcExact b o0 horig himm0
              have henv := envRefCount_setEnv env1 dst (some a) b
              have hheap := heapRefCount_incRcAt heap1 a b
              unfold totalRefCount at hrc1 ⊢
              by_cases hba : b = a
              · subst hba
                simp [himm0] at hbeq
                rw [hdst_none] at henv
                simp at henv
                rw [← hbeq]
                dsimp only at *
                omega
              · simp [hba, himm0] at hbeq
                have hne' : some a ≠ some b := fun heq => hba (Option.some.inj heq).symm
                simp [hdst_none, hne'] at henv
                rw [← hbeq]
                dsimp only at *
                omega
        · refine ⟨?_, ?_⟩
          · intro w hw
            simp only [transferInstr] at hw
            by_cases hwd : w = dst
            · subst hwd; rw [getAbs_setAbs_same] at hw; cases hw
            · rw [getAbs_setAbs_ne _ _ _ _ hwd] at hw
              by_cases hws : w = src
              · subst hws; rw [getAbs_setAbs_same] at hw; cases hw
              · rw [getAbs_setAbs_ne _ _ _ _ hws] at hw
                have hw1 : getAbs (setAbs abs dst .shared) w = .uniq1 := by
                  rw [getAbs_setAbs_ne _ _ _ _ hwd]; exact hw
                obtain ⟨b, o, hbound, hobj, hmut, hza⟩ := hs1.uniqSound w hw1
                have hba : b ≠ a := by
                  intro heq; subst heq
                  exact hza.soleRoot src (Ne.symm hws) hsrc1
                refine ⟨b, o, ?_, ?_, hmut, ?_⟩
                · rw [getEnv_setEnv_ne _ _ _ _ hwd]; exact hbound
                · rw [getHeap_incRcAt_ne _ _ _ hba]; exact hobj
                · refine ⟨by rw [getEnv_setEnv_ne _ _ _ _ hwd]; exact hbound, ?_, ?_⟩
                  · intro w' hw'
                    by_cases hw'd : w' = dst
                    · subst hw'd; rw [getEnv_setEnv_same]
                      intro heq; exact hba (Option.some.inj heq).symm
                    · rw [getEnv_setEnv_ne _ _ _ _ hw'd]; exact hza.soleRoot w' hw'
                  · rw [heapRefCount_incRcAt]; exact hza.noHeapAlias
          · intro w b o hw he ho
            simp only [transferInstr] at hw
            by_cases hwd : w = dst
            · subst hwd; rw [getAbs_setAbs_same] at hw; cases hw
            · rw [getAbs_setAbs_ne _ _ _ _ hwd] at hw
              rw [getEnv_setEnv_ne _ _ _ _ hwd] at he
              by_cases hws : w = src
              · subst hws; rw [getAbs_setAbs_same] at hw; cases hw
              · rw [getAbs_setAbs_ne _ _ _ _ hws] at hw
                have hw1 : getAbs (setAbs abs dst .shared) w = .immortal := by
                  rw [getAbs_setAbs_ne _ _ _ _ hwd]; exact hw
                have hspec := getHeap_incRcAt_spec heap1 a b
                cases horig : getHeap heap1 b with
                | none => rw [horig] at hspec; rw [hspec] at ho; cases ho
                | some o0 =>
                  rw [horig] at hspec; rw [hspec] at ho
                  injection ho with hoeq
                  have himm0 := hs1.immortalSound w b o0 hw1 he horig
                  rw [← hoeq]; simp [himm0]

  | storeChild parent child =>
    simp only [stepInstr] at hstep
    cases hp : getEnv st.env parent with
    | none => simp only [hp] at hstep; cases hstep
    | some pa =>
      cases hc : getEnv st.env child with
      | none => simp only [hp, hc] at hstep; cases hstep
      | some ca =>
        cases hpo : getHeap st.heap pa with
        | none => simp only [hp, hc, hpo] at hstep; cases hstep
        | some pobj =>
          cases hco : getHeap st.heap ca with
          | none => simp only [hp, hc, hpo, hco] at hstep; cases hstep
          | some cobj =>
            simp only [hp, hc, hpo, hco] at hstep
            injection hstep with hst'
            subst hst'
            let heap1 := setHeap st.heap pa (some { pobj with children := ca :: pobj.children })
            let heap2 := incRcAt heap1 ca
            have hlive1 : ∀ x, (∃ o, getHeap st.heap x = some o) → (∃ o, getHeap heap1 x = some o) := by
              intro x ⟨o, ho⟩
              by_cases hxpa : x = pa
              · subst hxpa; exact ⟨_, getHeap_setHeap_same _ _ _⟩
              · exact ⟨o, by rw [getHeap_setHeap_ne _ _ _ _ hxpa]; exact ho⟩
            have hheap1_rc : ∀ x, heapRefCount heap1 x =
                heapRefCount st.heap x + (if ca = x then 1 else 0) := by
              intro x
              have h := heapRefCount_setHeap st.heap pa
                (some { pobj with children := ca :: pobj.children }) x
              rw [hpo] at h
              dsimp only [heap1] at *
              simp only [countAddr] at h
              omega
            constructor
            · refine ⟨?_, ?_, ?_⟩
              · intro w a hw
                obtain ⟨o, ho⟩ := hlive1 a (hwf.envLive w a hw)
                have hspec := getHeap_incRcAt_spec heap1 ca a
                rw [ho] at hspec
                exact ⟨_, hspec⟩
              · intro a o c ha hmem
                have hspec := getHeap_incRcAt_spec heap1 ca a
                cases h1 : getHeap heap1 a with
                | none => rw [h1] at hspec; rw [hspec] at ha; cases ha
                | some o1 =>
                  rw [h1] at hspec; rw [hspec] at ha
                  injection ha with haeq
                  have hch : o.children = o1.children := by rw [← haeq]; split <;> rfl
                  rw [hch] at hmem
                  have hc_live : ∃ co, getHeap st.heap c = some co := by
                    by_cases hapa : a = pa
                    · subst hapa
                      rw [getHeap_setHeap_same] at h1
                      injection h1 with ho1; subst ho1
                      simp at hmem
                      cases hmem with
                      | inl hcca => subst hcca; exact ⟨cobj, hco⟩
                      | inr hmem0 => exact hwf.childLive a pobj c hpo hmem0
                    · rw [getHeap_setHeap_ne _ _ _ _ hapa] at h1
                      exact hwf.childLive a o1 c h1 hmem
                  obtain ⟨co1, hco1⟩ := hlive1 c hc_live
                  have hcspec := getHeap_incRcAt_spec heap1 ca c
                  rw [hco1] at hcspec
                  exact ⟨_, hcspec⟩
              · intro a o ha hmut
                have hspec := getHeap_incRcAt_spec heap1 ca a
                cases h1 : getHeap heap1 a with
                | none => rw [h1] at hspec; rw [hspec] at ha; cases ha
                | some o1 =>
                  rw [h1] at hspec; rw [hspec] at ha
                  injection ha with haeq
                  have himm1 : o1.immortal = false := by
                    rw [← haeq] at hmut; split at hmut <;> exact hmut
                  have hrc0 : o1.rc = totalRefCount st.env st.heap a := by
                    by_cases hapa : a = pa
                    · subst hapa
                      rw [getHeap_setHeap_same] at h1
                      injection h1 with ho1; subst ho1
                      exact hwf.rcExact a pobj hpo himm1
                    · rw [getHeap_setHeap_ne _ _ _ _ hapa] at h1
                      exact hwf.rcExact a o1 h1 himm1
                  have hheap2 : heapRefCount heap2 a =
                      heapRefCount st.heap a + (if ca = a then 1 else 0) := by
                    rw [heapRefCount_incRcAt, hheap1_rc]
                  unfold totalRefCount at hrc0 ⊢
                  by_cases haca : a = ca
                  · subst haca
                    simp [himm1] at haeq
                    rw [← haeq, hheap2]
                    simp
                    omega
                  · have hne' : ca ≠ a := Ne.symm haca
                    simp [haca, himm1] at haeq
                    rw [← haeq, hheap2]
                    simp [hne']
                    omega
            · refine ⟨?_, ?_⟩
              · intro w hw
                simp only [transferInstr] at hw
                by_cases hwc : w = child
                · subst hwc; rw [getAbs_setAbs_same] at hw; cases hw
                · rw [getAbs_setAbs_ne _ _ _ _ hwc] at hw
                  obtain ⟨a, o, hbound, hobj, hmut, hza⟩ := hs.uniqSound w hw
                  have haca : a ≠ ca := by
                    intro heq; subst heq
                    exact hza.soleRoot child (Ne.symm hwc) hc
                  have hheap2 : heapRefCount heap2 a = 0 := by
                    rw [heapRefCount_incRcAt, hheap1_rc]
                    have hne' : ca ≠ a := Ne.symm haca
                    simp [hne', hza.noHeapAlias]
                  by_cases hapa : a = pa
                  · subst hapa
                    rw [hpo] at hobj; injection hobj with ho; subst ho
                    have hget2 : getHeap heap2 a = some { pobj with children := ca :: pobj.children } := by
                      rw [getHeap_incRcAt_ne _ _ _ haca]
                      exact getHeap_setHeap_same _ _ _
                    exact ⟨a, { pobj with children := ca :: pobj.children },
                      hbound, hget2, hmut, ⟨hbound, hza.soleRoot, hheap2⟩⟩
                  · have hget2 : getHeap heap2 a = some o := by
                      rw [getHeap_incRcAt_ne _ _ _ haca, getHeap_setHeap_ne _ _ _ _ hapa]
                      exact hobj
                    exact ⟨a, o, hbound, hget2, hmut, ⟨hbound, hza.soleRoot, hheap2⟩⟩
              · intro w a o hw he ho
                simp only [transferInstr] at hw
                by_cases hwc : w = child
                · subst hwc; rw [getAbs_setAbs_same] at hw; cases hw
                · rw [getAbs_setAbs_ne _ _ _ _ hwc] at hw
                  have hspec := getHeap_incRcAt_spec heap1 ca a
                  cases h1 : getHeap heap1 a with
                  | none => rw [h1] at hspec; rw [hspec] at ho; cases ho
                  | some o1 =>
                    rw [h1] at hspec; rw [hspec] at ho
                    injection ho with hoeq
                    have himm1 : o1.immortal = true := by
                      by_cases hapa : a = pa
                      · subst hapa
                        rw [getHeap_setHeap_same] at h1
                        injection h1 with ho1; subst ho1
                        exact hs.immortalSound w a pobj hw he hpo
                      · rw [getHeap_setHeap_ne _ _ _ _ hapa] at h1
                        exact hs.immortalSound w a o1 hw he h1
                    rw [← hoeq]; simp [himm1]

  | dropVar v =>
    simp only [stepInstr] at hstep
    injection hstep with hst'
    subst hst'
    exact ⟨dropRoot_wellFormed st v hwf, dropRoot_absSound st abs v hs⟩

  | fipMutate mode dst src idx val =>
    simp only [stepInstr] at hstep
    cases hsrc : getEnv st.env src with
    | none => rw [hsrc] at hstep; cases hstep
    | some a =>
      cases hobj : getHeap st.heap a with
      | none => simp only [hsrc, hobj] at hstep; cases hstep
      | some obj =>
        simp only [hsrc, hobj] at hstep
        cases mode with
        | dynCowBranch =>
          by_cases huniq : (!obj.immortal && obj.rc == 1) = true
          · -- Dynamic fast path: in-place mutation (`!obj.immortal && obj.rc == 1`)
            simp only [huniq, ↓reduceIte] at hstep
            injection hstep with hst'
            subst hst'
            have hmut : obj.immortal = false := by
              cases him : obj.immortal <;> simp [him] at huniq; rfl
            have hrc1 : obj.rc = 1 := by
              simp [hmut] at huniq; exact huniq
            have hza_src : ZeroAliased st src a :=
              (zeroAliased_iff_rc_eq_one st src a obj hwf hsrc hobj hmut).mpr hrc1
            -- Show that dropping `dst` (when `dst ≠ src`) preserves `WellFormed`, `AbsSound`, and `obj` at `a`
            have hpre :
                let pair := if dst = src then (st.env, st.heap) else dropRoot st.env st.heap dst
                WellFormed { st with env := pair.1, heap := pair.2 } ∧
                getEnv pair.1 src = some a ∧
                getHeap pair.2 a = some obj ∧
                ZeroAliased { st with env := pair.1, heap := pair.2 } src a ∧
                (dst ≠ src → getEnv pair.1 dst = none) ∧
                (∀ w, w ≠ dst → w ≠ src → getAbs abs w = .uniq1 →
                  ∃ b o, getEnv pair.1 w = some b ∧ getHeap pair.2 b = some o ∧
                    o.immortal = false ∧ ZeroAliased { st with env := pair.1, heap := pair.2 } w b) ∧
                (∀ w b o, w ≠ dst → w ≠ src → getAbs abs w = .immortal →
                  getEnv pair.1 w = some b → getHeap pair.2 b = some o → o.immortal = true) := by
              by_cases hds : dst = src
              · simp only [hds, ↓reduceIte]
                refine ⟨hwf, hsrc, hobj, hza_src, fun h => False.elim (h rfl), ?_, ?_⟩
                · intro w _ _ hw; exact hs.uniqSound w hw
                · intro w b o _ _ hw he ho; exact hs.immortalSound w b o hw he ho
              · simp only [hds, ↓reduceIte]
                have hwf1 := dropRoot_wellFormed st dst hwf
                have hs1 := dropRoot_absSound st abs dst hs
                have hdst_ne_a : getEnv st.env dst ≠ some a := hza_src.soleRoot dst hds
                have hsrc1 : getEnv (dropRoot st.env st.heap dst).1 src = some a := by
                  dsimp only [dropRoot]
                  cases hd : getEnv st.env dst with
                  | none => exact hsrc
                  | some _ => rw [getEnv_setEnv_ne _ _ _ _ (Ne.symm hds)]; exact hsrc
                have hobj1 : getHeap (dropRoot st.env st.heap dst).2 a = some obj := by
                  dsimp only [dropRoot]
                  cases hd : getEnv st.env dst with
                  | none => exact hobj
                  | some old =>
                    have haold : a ≠ old := fun heq => hdst_ne_a (by rw [hd, heq])
                    rw [getHeap_decRcAt_ne _ _ _ haold]; exact hobj
                have hza1 : ZeroAliased { st with env := (dropRoot st.env st.heap dst).1, heap := (dropRoot st.env st.heap dst).2 } src a := by
                  refine ⟨hsrc1, ?_, ?_⟩
                  · intro w hw
                    dsimp only [dropRoot]
                    cases hd : getEnv st.env dst with
                    | none => exact hza_src.soleRoot w hw
                    | some _ =>
                      by_cases hwd : w = dst
                      · subst hwd; rw [getEnv_setEnv_same]; simp
                      · rw [getEnv_setEnv_ne _ _ _ _ hwd]; exact hza_src.soleRoot w hw
                  · dsimp only [dropRoot]
                    cases hd : getEnv st.env dst with
                    | none => exact hza_src.noHeapAlias
                    | some _ => rw [heapRefCount_decRcAt]; exact hza_src.noHeapAlias
                have hdst_none : getEnv (dropRoot st.env st.heap dst).1 dst = none := by
                  dsimp only [dropRoot]
                  cases hd : getEnv st.env dst with
                  | none => exact hd
                  | some _ => exact getEnv_setEnv_same _ _ _
                refine ⟨hwf1, hsrc1, hobj1, hza1, fun _ => hdst_none, ?_, ?_⟩
                · intro w hwd _ hw
                  have hw1 : getAbs (setAbs abs dst .shared) w = .uniq1 := by
                    rw [getAbs_setAbs_ne _ _ _ _ hwd]; exact hw
                  exact hs1.uniqSound w hw1
                · intro w b o hwd _ hw he ho
                  have hw1 : getAbs (setAbs abs dst .shared) w = .immortal := by
                    rw [getAbs_setAbs_ne _ _ _ _ hwd]; exact hw
                  exact hs1.immortalSound w b o hw1 he ho
            let env1 := (if dst = src then (st.env, st.heap) else dropRoot st.env st.heap dst).1
            let heap1 := (if dst = src then (st.env, st.heap) else dropRoot st.env st.heap dst).2
            obtain ⟨hwf1, hsrc1, hobj1, hza1, hdst_none, huniq_other, himm_other⟩ := hpre
            simp only [hobj1]
            let obj' : HeapObj := { obj with fields := setField obj.fields idx val }
            let heap2 := setHeap heap1 a (some obj')
            let env2 := setEnv (setEnv env1 src none) dst (some a)
            have hheap2_rc : ∀ x, heapRefCount heap2 x = heapRefCount heap1 x := by
              intro x
              have h := heapRefCount_setHeap heap1 a (some obj') x
              rw [hobj1] at h
              dsimp only [heap2, obj'] at *
              omega
            have henv2_rc : ∀ x, envRefCount env2 x = envRefCount env1 x := by
              intro x
              have h1 := envRefCount_setEnv env1 src none x
              have h2 := envRefCount_setEnv (setEnv env1 src none) dst (some a) x
              rw [hsrc1] at h1
              have hd2 : getEnv (setEnv env1 src none) dst = none := by
                by_cases hds : dst = src
                · subst hds; exact getEnv_setEnv_same _ _ _
                · rw [getEnv_setEnv_ne _ _ _ _ hds]; exact hdst_none hds
              rw [hd2] at h2
              simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero] at h1 h2
              dsimp only [env2] at *
              omega
            constructor
            · refine ⟨?_, ?_, ?_⟩
              · intro w b hw
                by_cases hwd : w = dst
                · subst hwd; rw [getEnv_setEnv_same] at hw
                  injection hw with hb; subst hb
                  exact ⟨obj', getHeap_setHeap_same _ _ _⟩
                · rw [getEnv_setEnv_ne _ _ _ _ hwd] at hw
                  by_cases hws : w = src
                  · subst hws; rw [getEnv_setEnv_same] at hw; cases hw
                  · rw [getEnv_setEnv_ne _ _ _ _ hws] at hw
                    obtain ⟨o, ho⟩ := hwf1.envLive w b hw
                    by_cases hba : b = a
                    · subst hba; exact ⟨obj', getHeap_setHeap_same _ _ _⟩
                    · exact ⟨o, by rw [getHeap_setHeap_ne _ _ _ _ hba]; exact ho⟩
              · intro b o c hb hmem
                have hlive_c : ∃ co, getHeap heap1 c = some co := by
                  by_cases hba : b = a
                  · subst hba; rw [getHeap_setHeap_same] at hb
                    injection hb with ho; subst ho
                    exact hwf1.childLive b obj c hobj1 hmem
                  · rw [getHeap_setHeap_ne _ _ _ _ hba] at hb
                    exact hwf1.childLive b o c hb hmem
                obtain ⟨co, hco⟩ := hlive_c
                by_cases hca : c = a
                · subst hca; exact ⟨obj', getHeap_setHeap_same _ _ _⟩
                · exact ⟨co, by rw [getHeap_setHeap_ne _ _ _ _ hca]; exact hco⟩
              · intro b o hb hmut_o
                unfold totalRefCount
                rw [henv2_rc b, hheap2_rc b]
                by_cases hba : b = a
                · subst hba; rw [getHeap_setHeap_same] at hb
                  injection hb with ho; subst ho
                  exact hwf1.rcExact b obj hobj1 hmut
                · rw [getHeap_setHeap_ne _ _ _ _ hba] at hb
                  exact hwf1.rcExact b o hb hmut_o
            · refine ⟨?_, ?_⟩
              · intro w hw
                by_cases hwd : w = dst
                · subst hwd
                  refine ⟨a, obj', getEnv_setEnv_same _ _ _, getHeap_setHeap_same _ _ _, hmut, ?_⟩
                  refine ⟨getEnv_setEnv_same _ _ _, ?_, ?_⟩
                  · intro w' hw'
                    rw [getEnv_setEnv_ne _ _ _ _ hw']
                    by_cases hw's : w' = src
                    · subst hw's; rw [getEnv_setEnv_same]; simp
                    · rw [getEnv_setEnv_ne _ _ _ _ hw's]; exact hza1.soleRoot w' hw's
                  · rw [hheap2_rc]; exact hza1.noHeapAlias
                · have hws : w ≠ src := by
                    intro heq; subst heq
                    simp only [transferInstr] at hw
                    by_cases hds : dst = w
                    · exact hwd hds.symm
                    · simp [hds, getAbs_setAbs_ne _ _ _ _ hwd, getAbs_setAbs_same] at hw
                  have hw_orig : getAbs abs w = .uniq1 := by
                    simp only [transferInstr] at hw
                    by_cases hds : dst = src
                    · subst hds; simp only [↓reduceIte, getAbs_setAbs_ne _ _ _ _ hwd] at hw; exact hw
                    · simp [hds, getAbs_setAbs_ne _ _ _ _ hwd, getAbs_setAbs_ne _ _ _ _ hws] at hw
                      exact hw
                  obtain ⟨b, o, hbound, ho, hmut_o, hza_w⟩ := huniq_other w hwd hws hw_orig
                  have hba : b ≠ a := by
                    intro heq; subst heq
                    exact hza1.soleRoot w hws hbound
                  refine ⟨b, o, ?_, ?_, hmut_o, ?_⟩
                  · rw [getEnv_setEnv_ne _ _ _ _ hwd, getEnv_setEnv_ne _ _ _ _ hws]; exact hbound
                  · rw [getHeap_setHeap_ne _ _ _ _ hba]; exact ho
                  · refine ⟨by rw [getEnv_setEnv_ne _ _ _ _ hwd, getEnv_setEnv_ne _ _ _ _ hws]; exact hbound,
                      ?_, by rw [hheap2_rc]; exact hza_w.noHeapAlias⟩
                    intro w' hw'
                    by_cases hw'd : w' = dst
                    · subst hw'd; rw [getEnv_setEnv_same]
                      intro heq; exact hba (Option.some.inj heq).symm
                    · rw [getEnv_setEnv_ne _ _ _ _ hw'd]
                      by_cases hw's : w' = src
                      · subst hw's; rw [getEnv_setEnv_same]; simp
                      · rw [getEnv_setEnv_ne _ _ _ _ hw's]; exact hza_w.soleRoot w' hw'
              · intro w b o hw he ho
                by_cases hwd : w = dst
                · subst hwd
                  simp only [transferInstr] at hw
                  by_cases hds : w = src
                  · simp [hds, getAbs_setAbs_same] at hw
                  · simp [hds, getAbs_setAbs_same] at hw
                · have hws : w ≠ src := by
                    intro heq; subst heq
                    simp only [transferInstr] at hw
                    by_cases hds : dst = w
                    · exact hwd hds.symm
                    · simp [hds, getAbs_setAbs_ne _ _ _ _ hwd, getAbs_setAbs_same] at hw
                  have hw_orig : getAbs abs w = .immortal := by
                    simp only [transferInstr] at hw
                    by_cases hds : dst = src
                    · subst hds; simp only [↓reduceIte, getAbs_setAbs_ne _ _ _ _ hwd] at hw; exact hw
                    · simp [hds, getAbs_setAbs_ne _ _ _ _ hwd, getAbs_setAbs_ne _ _ _ _ hws] at hw
                      exact hw
                  rw [getEnv_setEnv_ne _ _ _ _ hwd, getEnv_setEnv_ne _ _ _ _ hws] at he
                  have hba : b ≠ a := by
                    intro heq; subst heq
                    exact hza1.soleRoot w hws he
                  rw [getHeap_setHeap_ne _ _ _ _ hba] at ho
                  exact himm_other w b o hwd hws hw_orig he ho
          · -- Dynamic CoW clone fallback path (`obj.immortal || obj.rc ≠ 1`)
            simp only [huniq] at hstep
            injection hstep with hst'
            subst hst'
            have hstep1 :
                let pair := if dst = src then (st.env, st.heap) else dropRoot st.env st.heap dst
                WellFormed { st with env := pair.1, heap := pair.2 } ∧
                getEnv pair.1 src = some a ∧
                (dst ≠ src → getEnv pair.1 dst = none) ∧
                (∀ w, w ≠ dst → w ≠ src → getAbs abs w = .uniq1 →
                  ∃ b o, getEnv pair.1 w = some b ∧ getHeap pair.2 b = some o ∧
                    o.immortal = false ∧ ZeroAliased { st with env := pair.1, heap := pair.2 } w b) ∧
                (∀ w b o, w ≠ dst → w ≠ src → getAbs abs w = .immortal →
                  getEnv pair.1 w = some b → getHeap pair.2 b = some o → o.immortal = true) := by
              by_cases hds : dst = src
              · simp only [hds, ↓reduceIte]
                refine ⟨hwf, hsrc, fun h => False.elim (h rfl), ?_, ?_⟩
                · intro w _ _ hw; exact hs.uniqSound w hw
                · intro w b o _ _ hw he ho; exact hs.immortalSound w b o hw he ho
              · simp only [hds, ↓reduceIte]
                have hwf1 := dropRoot_wellFormed st dst hwf
                have hs1 := dropRoot_absSound st abs dst hs
                have hsrc1 : getEnv (dropRoot st.env st.heap dst).1 src = some a := by
                  dsimp only [dropRoot]
                  cases hd : getEnv st.env dst with
                  | none => exact hsrc
                  | some _ => rw [getEnv_setEnv_ne _ _ _ _ (Ne.symm hds)]; exact hsrc
                have hdst_none : getEnv (dropRoot st.env st.heap dst).1 dst = none := by
                  dsimp only [dropRoot]
                  cases hd : getEnv st.env dst with
                  | none => exact hd
                  | some _ => exact getEnv_setEnv_same _ _ _
                refine ⟨hwf1, hsrc1, fun _ => hdst_none, ?_, ?_⟩
                · intro w hwd _ hw
                  have hw1 : getAbs (setAbs abs dst .shared) w = .uniq1 := by
                    rw [getAbs_setAbs_ne _ _ _ _ hwd]; exact hw
                  exact hs1.uniqSound w hw1
                · intro w b o hwd _ hw he ho
                  have hw1 : getAbs (setAbs abs dst .shared) w = .immortal := by
                    rw [getAbs_setAbs_ne _ _ _ _ hwd]; exact hw
                  exact hs1.immortalSound w b o hw1 he ho
            let env1 := (if dst = src then (st.env, st.heap) else dropRoot st.env st.heap dst).1
            let heap1 := (if dst = src then (st.env, st.heap) else dropRoot st.env st.heap dst).2
            obtain ⟨hwf1, hsrc1, hdst_none, huniq_other, himm_other⟩ := hstep1
            have hwf2 : WellFormed { st with env := setEnv env1 src none, heap := decRcAt heap1 a } := by
              have hdrop := dropRoot_wellFormed { st with env := env1, heap := heap1 } src hwf1
              dsimp only [dropRoot] at hdrop
              rw [hsrc1] at hdrop
              exact hdrop
            let env2 := setEnv env1 src none
            let heap2 := decRcAt heap1 a
            let heap3 := incRcList heap2 obj.children
            let cloneObj : HeapObj := {
              rc := 1, immortal := false,
              fields := setField obj.fields idx val,
              children := obj.children
            }
            have hdst2 : getEnv env2 dst = none := by
              by_cases hds : dst = src
              · subst hds; exact getEnv_setEnv_same _ _ _
              · rw [getEnv_setEnv_ne _ _ _ _ hds]; exact hdst_none hds
            have hlen3 : heap3.length = heap2.length := length_incRcList heap2 obj.children
            have hfresh_env : envRefCount env2 heap3.length = 0 := by
              rw [hlen3]; exact envRefCount_fresh_addr { st with env := env2, heap := heap2 } hwf2
            have hfresh_heap2 : heapRefCount heap2 heap3.length = 0 := by
              rw [hlen3]; exact heapRefCount_fresh_addr { st with env := env2, heap := heap2 } hwf2
            have hchild_live2 : ∀ c, c ∈ obj.children → ∃ co, getHeap heap2 c = some co := by
              intro c hc
              obtain ⟨co0, hco0⟩ := hwf.childLive a obj c hobj hc
              have hco1 : ∃ co1, getHeap heap1 c = some co1 := by
                by_cases hds : dst = src
                · simp only [heap1, hds, ↓reduceIte]; exact ⟨co0, hco0⟩
                · simp only [heap1, hds, ↓reduceIte, dropRoot]
                  cases hd : getEnv st.env dst with
                  | none => exact ⟨co0, hco0⟩
                  | some old =>
                    have hsp := getHeap_decRcAt_spec st.heap old c
                    rw [hco0] at hsp; exact ⟨_, hsp⟩
              obtain ⟨co1, hco1⟩ := hco1
              have hsp2 := getHeap_decRcAt_spec heap1 a c
              rw [hco1] at hsp2
              exact ⟨_, hsp2⟩
            have hnot_mem_fresh : heap3.length ∉ obj.children := by
              intro hmem
              obtain ⟨co, hco⟩ := hchild_live2 heap3.length hmem
              have hlt := getHeap_some_lt_length heap2 heap3.length co hco
              rw [hlen3] at hlt
              exact Nat.lt_irrefl _ hlt
            constructor
            · refine ⟨?_, ?_, ?_⟩
              · intro w b hw
                by_cases hwd : w = dst
                · subst hwd; rw [getEnv_setEnv_same] at hw
                  injection hw with hb; subst hb
                  exact ⟨cloneObj, getHeap_append_at_length heap3 (some cloneObj)⟩
                · rw [getEnv_setEnv_ne _ _ _ _ hwd] at hw
                  obtain ⟨o2, ho2⟩ := hwf2.envLive w b hw
                  have hsp := getHeap_incRcList_spec heap2 obj.children b
                  rw [ho2] at hsp
                  have hlt : b < heap3.length := by
                    rw [hlen3]; exact getHeap_some_lt_length heap2 b o2 ho2
                  exact ⟨_, by rw [getHeap_append_left heap3 [some cloneObj] b hlt]; exact hsp⟩
              · intro b o c hb hmem
                change getHeap (heap3 ++ [some cloneObj]) b = some o at hb
                rw [getHeap_append_single_cases] at hb
                by_cases hlen : b = heap3.length
                · simp [hlen] at hb; subst hb
                  obtain ⟨co2, hco2⟩ := hchild_live2 c hmem
                  have hsp := getHeap_incRcList_spec heap2 obj.children c
                  rw [hco2] at hsp
                  have hlt : c < heap3.length := by
                    rw [hlen3]; exact getHeap_some_lt_length heap2 c co2 hco2
                  exact ⟨_, by rw [getHeap_append_left heap3 [some cloneObj] c hlt]; exact hsp⟩
                · by_cases hlt : b < heap3.length
                  · simp [hlen, hlt] at hb
                    have hsp := getHeap_incRcList_spec heap2 obj.children b
                    cases h2 : getHeap heap2 b with
                    | none => rw [h2] at hsp; rw [hsp] at hb; cases hb
                    | some o2 =>
                      rw [h2] at hsp; rw [hsp] at hb
                      injection hb with hbeq
                      have hch : o.children = o2.children := by rw [← hbeq]; split <;> rfl
                      rw [hch] at hmem
                      obtain ⟨co2, hco2⟩ := hwf2.childLive b o2 c h2 hmem
                      have hcsp := getHeap_incRcList_spec heap2 obj.children c
                      rw [hco2] at hcsp
                      have hclt : c < heap3.length := by
                        rw [hlen3]; exact getHeap_some_lt_length heap2 c co2 hco2
                      exact ⟨_, by rw [getHeap_append_left heap3 [some cloneObj] c hclt]; exact hcsp⟩
                  · simp [hlen, hlt] at hb
              · intro b o hb hmut_o
                change getHeap (heap3 ++ [some cloneObj]) b = some o at hb
                rw [getHeap_append_single_cases] at hb
                have henv := envRefCount_setEnv env2 dst (some heap3.length) b
                have hheap_app := heapRefCount_append heap3 [some cloneObj] b
                have hheap3 : heapRefCount heap3 b = heapRefCount heap2 b :=
                  heapRefCount_incRcList heap2 obj.children b
                have htail : heapRefCount [some cloneObj] b = countAddr obj.children b := by
                  simp [heapRefCount, cloneObj]
                rw [hheap3, htail] at hheap_app
                unfold totalRefCount
                by_cases hlen : b = heap3.length
                · subst hlen
                  simp at hb; subst hb
                  simp [hdst2] at henv
                  change cloneObj.rc = envRefCount (setEnv env2 dst (some heap3.length)) heap3.length +
                    heapRefCount (heap3 ++ [some cloneObj]) heap3.length
                  rw [hheap_app, hfresh_heap2, countAddr_zero_of_not_mem obj.children _ hnot_mem_fresh]
                  dsimp only [cloneObj]
                  omega
                · by_cases hlt : b < heap3.length
                  · simp [hlen, hlt] at hb
                    have hsp := getHeap_incRcList_spec heap2 obj.children b
                    cases h2 : getHeap heap2 b with
                    | none => rw [h2] at hsp; rw [hsp] at hb; cases hb
                    | some o2 =>
                      rw [h2] at hsp; rw [hsp] at hb
                      injection hb with hbeq
                      have himm2 : o2.immortal = false := by
                        rw [← hbeq] at hmut_o; split at hmut_o <;> exact hmut_o
                      have hrc2 := hwf2.rcExact b o2 h2 himm2
                      unfold totalRefCount at hrc2
                      change o2.rc = envRefCount env2 b + heapRefCount heap2 b at hrc2
                      have hne' : some heap3.length ≠ some b := fun heq => hlen (Option.some.inj heq).symm
                      simp [hdst2, hne'] at henv
                      simp [himm2] at hbeq
                      change o.rc = envRefCount (setEnv env2 dst (some heap3.length)) b +
                        heapRefCount (heap3 ++ [some cloneObj]) b
                      rw [← hbeq, hheap_app]
                      dsimp only
                      omega
                  · simp [hlen, hlt] at hb
            · refine ⟨?_, ?_⟩
              · intro w hw
                by_cases hwd : w = dst
                · subst hwd
                  refine ⟨heap3.length, cloneObj, getEnv_setEnv_same _ _ _,
                    getHeap_append_at_length heap3 (some cloneObj), rfl, ?_⟩
                  refine ⟨getEnv_setEnv_same _ _ _, ?_, ?_⟩
                  · intro w' hw' hget
                    rw [getEnv_setEnv_ne _ _ _ _ hw'] at hget
                    obtain ⟨o2, ho2⟩ := hwf2.envLive w' heap3.length hget
                    have hlt := getHeap_some_lt_length heap2 heap3.length o2 ho2
                    rw [hlen3] at hlt
                    exact Nat.lt_irrefl _ hlt
                  · rw [heapRefCount_append, heapRefCount_incRcList, hfresh_heap2]
                    simp [heapRefCount, countAddr_zero_of_not_mem obj.children _ hnot_mem_fresh]
                · have hws : w ≠ src := by
                    intro heq; subst heq
                    simp only [transferInstr] at hw
                    by_cases hds : dst = w
                    · exact hwd hds.symm
                    · simp [hds, getAbs_setAbs_ne _ _ _ _ hwd, getAbs_setAbs_same] at hw
                  have hw_orig : getAbs abs w = .uniq1 := by
                    simp only [transferInstr] at hw
                    by_cases hds : dst = src
                    · subst hds; simp only [↓reduceIte, getAbs_setAbs_ne _ _ _ _ hwd] at hw; exact hw
                    · simp [hds, getAbs_setAbs_ne _ _ _ _ hwd, getAbs_setAbs_ne _ _ _ _ hws] at hw
                      exact hw
                  obtain ⟨b, o, hbound, ho, hmut_o, hza_w⟩ := huniq_other w hwd hws hw_orig
                  have hba : b ≠ a := by
                    intro heq; subst heq
                    exact hza_w.soleRoot src (Ne.symm hws) hsrc1
                  have hnot_child : b ∉ obj.children := by
                    intro hmem
                    -- If `b ∈ obj.children`, then `heapRefCount st.heap b ≥ 1`, contradicting `hza_w.noHeapAlias`!
                    have hcnt_pos : 0 < countAddr obj.children b :=
                      countAddr_pos_of_mem obj.children b hmem
                    have hpos_heap : ∀ (h : Heap) (i : Addr) (oo : HeapObj),
                        getHeap h i = some oo → countAddr oo.children b ≤ heapRefCount h b := by
                      intro h
                      induction h with
                      | nil => intro i oo hi; rw [getHeap_nil] at hi; cases hi
                      | cons x xs ih =>
                        intro i oo hi
                        cases i with
                        | zero =>
                          simp [getHeap] at hi; subst hi
                          simp [heapRefCount]
                        | succ i =>
                          simp [getHeap] at hi
                          have hle := ih i oo hi
                          cases x with
                          | none => exact hle
                          | some _ => simp [heapRefCount]; omega
                    have hst_hpos := hpos_heap st.heap a obj hobj
                    have h1_eq : heapRefCount heap1 b = heapRefCount st.heap b := by
                      by_cases hds : dst = src
                      · simp only [heap1, hds, ↓reduceIte]
                      · simp only [heap1, hds, ↓reduceIte, dropRoot]
                        cases hd : getEnv st.env dst with
                        | none => rfl
                        | some _ => exact heapRefCount_decRcAt st.heap _ b
                    have h0 := hza_w.noHeapAlias
                    dsimp only [heap1] at h1_eq h0
                    omega
                  have ho2 : getHeap heap2 b = some o := by
                    rw [getHeap_decRcAt_ne _ _ _ hba]; exact ho
                  have ho3 : getHeap heap3 b = some o := by
                    have hsp := getHeap_incRcList_spec heap2 obj.children b
                    rw [ho2, countAddr_zero_of_not_mem obj.children b hnot_child] at hsp
                    simp [hmut_o] at hsp
                    cases o; simp_all [heap3]
                  have hlt : b < heap3.length := by
                    rw [hlen3]; exact getHeap_some_lt_length heap2 b o ho2
                  have hne_fresh : heap3.length ≠ b := Nat.ne_of_gt hlt
                  refine ⟨b, o, ?_, ?_, hmut_o, ?_⟩
                  · rw [getEnv_setEnv_ne _ _ _ _ hwd, getEnv_setEnv_ne _ _ _ _ hws]; exact hbound
                  · rw [getHeap_append_left heap3 [some cloneObj] b hlt]; exact ho3
                  · refine ⟨by rw [getEnv_setEnv_ne _ _ _ _ hwd, getEnv_setEnv_ne _ _ _ _ hws]; exact hbound,
                      ?_, ?_⟩
                    · intro w' hw'
                      by_cases hw'd : w' = dst
                      · subst hw'd; rw [getEnv_setEnv_same]
                        intro heq; exact hne_fresh (Option.some.inj heq)
                      · rw [getEnv_setEnv_ne _ _ _ _ hw'd]
                        by_cases hw's : w' = src
                        · subst hw's; rw [getEnv_setEnv_same]; simp
                        · rw [getEnv_setEnv_ne _ _ _ _ hw's]; exact hza_w.soleRoot w' hw'
                    · rw [heapRefCount_append, heapRefCount_incRcList, heapRefCount_decRcAt]
                      simp [heapRefCount, countAddr_zero_of_not_mem obj.children b hnot_child,
                        hza_w.noHeapAlias]
              · intro w b o hw he ho
                by_cases hwd : w = dst
                · subst hwd
                  simp only [transferInstr] at hw
                  by_cases hds : w = src
                  · simp [hds, getAbs_setAbs_same] at hw
                  · simp [hds, getAbs_setAbs_same] at hw
                · have hws : w ≠ src := by
                    intro heq; subst heq
                    simp only [transferInstr] at hw
                    by_cases hds : dst = w
                    · exact hwd hds.symm
                    · simp [hds, getAbs_setAbs_ne _ _ _ _ hwd, getAbs_setAbs_same] at hw
                  have hw_orig : getAbs abs w = .immortal := by
                    simp only [transferInstr] at hw
                    by_cases hds : dst = src
                    · subst hds; simp only [↓reduceIte, getAbs_setAbs_ne _ _ _ _ hwd] at hw; exact hw
                    · simp [hds, getAbs_setAbs_ne _ _ _ _ hwd, getAbs_setAbs_ne _ _ _ _ hws] at hw
                      exact hw
                  rw [getEnv_setEnv_ne _ _ _ _ hwd, getEnv_setEnv_ne _ _ _ _ hws] at he
                  obtain ⟨o1, ho1⟩ := hwf1.envLive w b he
                  have himm1 := himm_other w b o1 hwd hws hw_orig he ho1
                  have hsp2 := getHeap_decRcAt_spec heap1 a b
                  rw [ho1] at hsp2
                  simp [himm1] at hsp2
                  have hsp3 := getHeap_incRcList_spec heap2 obj.children b
                  rw [hsp2] at hsp3
                  simp [himm1] at hsp3
                  have hlt : b < heap3.length := by
                    rw [hlen3]; exact getHeap_some_lt_length heap2 b o1 hsp2
                  rw [getHeap_append_left heap3 [some cloneObj] b hlt, hsp3] at ho
                  injection ho with hoo; subst hoo; exact himm1

        | staticFipElide =>
          injection hstep with hst'
          subst hst'
          -- In `staticFipElide`, if `dst` is `uniq1` in `transferInstr`, then `getAbs abs src = .uniq1`!
          -- First note that `WellFormed` holds regardless of `getAbs abs src` because `rc` and `children`
          -- are preserved when `dst ≠ src` drops `dst` and `src` moves to `dst`!
          have hstep1 :
              let pair := if dst = src then (st.env, st.heap) else dropRoot st.env st.heap dst
              WellFormed { st with env := pair.1, heap := pair.2 } ∧
              getEnv pair.1 src = some a ∧
              (dst ≠ src → getEnv pair.1 dst = none) ∧
              (∀ w, w ≠ dst → w ≠ src → getAbs abs w = .uniq1 →
                ∃ b o, getEnv pair.1 w = some b ∧ getHeap pair.2 b = some o ∧
                  o.immortal = false ∧ ZeroAliased { st with env := pair.1, heap := pair.2 } w b) ∧
              (∀ w b o, w ≠ dst → w ≠ src → getAbs abs w = .immortal →
                getEnv pair.1 w = some b → getHeap pair.2 b = some o → o.immortal = true) := by
            by_cases hds : dst = src
            · simp only [hds, ↓reduceIte]
              refine ⟨hwf, hsrc, fun h => False.elim (h rfl), ?_, ?_⟩
              · intro w _ _ hw; exact hs.uniqSound w hw
              · intro w b o _ _ hw he ho; exact hs.immortalSound w b o hw he ho
            · simp only [hds, ↓reduceIte]
              have hwf1 := dropRoot_wellFormed st dst hwf
              have hs1 := dropRoot_absSound st abs dst hs
              have hsrc1 : getEnv (dropRoot st.env st.heap dst).1 src = some a := by
                dsimp only [dropRoot]
                cases hd : getEnv st.env dst with
                | none => exact hsrc
                | some _ => rw [getEnv_setEnv_ne _ _ _ _ (Ne.symm hds)]; exact hsrc
              have hdst_none : getEnv (dropRoot st.env st.heap dst).1 dst = none := by
                dsimp only [dropRoot]
                cases hd : getEnv st.env dst with
                | none => exact hd
                | some _ => exact getEnv_setEnv_same _ _ _
              refine ⟨hwf1, hsrc1, fun _ => hdst_none, ?_, ?_⟩
              · intro w hwd _ hw
                have hw1 : getAbs (setAbs abs dst .shared) w = .uniq1 := by
                  rw [getAbs_setAbs_ne _ _ _ _ hwd]; exact hw
                exact hs1.uniqSound w hw1
              · intro w b o hwd _ hw he ho
                have hw1 : getAbs (setAbs abs dst .shared) w = .immortal := by
                  rw [getAbs_setAbs_ne _ _ _ _ hwd]; exact hw
                exact hs1.immortalSound w b o hw1 he ho
          let env1 := (if dst = src then (st.env, st.heap) else dropRoot st.env st.heap dst).1
          let heap1 := (if dst = src then (st.env, st.heap) else dropRoot st.env st.heap dst).2
          obtain ⟨hwf1, hsrc1, hdst_none, huniq_other, himm_other⟩ := hstep1
          obtain ⟨obj1, hobj1⟩ := hwf1.envLive src a hsrc1
          simp only [hobj1]
          let obj' : HeapObj := { obj1 with fields := setField obj.fields idx val }
          let heap2 := setHeap heap1 a (some obj')
          let env2 := setEnv (setEnv env1 src none) dst (some a)
          have hheap2_rc : ∀ x, heapRefCount heap2 x = heapRefCount heap1 x := by
            intro x
            have h := heapRefCount_setHeap heap1 a (some obj') x
            rw [hobj1] at h
            dsimp only [heap2, obj'] at *
            omega
          have henv2_rc : ∀ x, envRefCount env2 x = envRefCount env1 x := by
            intro x
            have h1 := envRefCount_setEnv env1 src none x
            have h2 := envRefCount_setEnv (setEnv env1 src none) dst (some a) x
            rw [hsrc1] at h1
            have hd2 : getEnv (setEnv env1 src none) dst = none := by
              by_cases hds : dst = src
              · subst hds; exact getEnv_setEnv_same _ _ _
              · rw [getEnv_setEnv_ne _ _ _ _ hds]; exact hdst_none hds
            rw [hd2] at h2
            simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero] at h1 h2
            dsimp only [env2] at *
            omega
          constructor
          · refine ⟨?_, ?_, ?_⟩
            · intro w b hw
              by_cases hwd : w = dst
              · subst hwd; rw [getEnv_setEnv_same] at hw
                injection hw with hb; subst hb
                exact ⟨obj', getHeap_setHeap_same _ _ _⟩
              · rw [getEnv_setEnv_ne _ _ _ _ hwd] at hw
                by_cases hws : w = src
                · subst hws; rw [getEnv_setEnv_same] at hw; cases hw
                · rw [getEnv_setEnv_ne _ _ _ _ hws] at hw
                  obtain ⟨o, ho⟩ := hwf1.envLive w b hw
                  by_cases hba : b = a
                  · subst hba; exact ⟨obj', getHeap_setHeap_same _ _ _⟩
                  · exact ⟨o, by rw [getHeap_setHeap_ne _ _ _ _ hba]; exact ho⟩
            · intro b o c hb hmem
              have hlive_c : ∃ co, getHeap heap1 c = some co := by
                by_cases hba : b = a
                · subst hba; rw [getHeap_setHeap_same] at hb
                  injection hb with ho; subst ho
                  exact hwf1.childLive b obj1 c hobj1 hmem
                · rw [getHeap_setHeap_ne _ _ _ _ hba] at hb
                  exact hwf1.childLive b o c hb hmem
              obtain ⟨co, hco⟩ := hlive_c
              by_cases hca : c = a
              · subst hca; exact ⟨obj', getHeap_setHeap_same _ _ _⟩
              · exact ⟨co, by rw [getHeap_setHeap_ne _ _ _ _ hca]; exact hco⟩
            · intro b o hb hmut_o
              unfold totalRefCount
              rw [henv2_rc b, hheap2_rc b]
              by_cases hba : b = a
              · subst hba; rw [getHeap_setHeap_same] at hb
                injection hb with ho; subst ho
                exact hwf1.rcExact b obj1 hobj1 hmut_o
              · rw [getHeap_setHeap_ne _ _ _ _ hba] at hb
                exact hwf1.rcExact b o hb hmut_o
          · refine ⟨?_, ?_⟩
            · intro w hw
              by_cases hwd : w = dst
              · subst hwd
                have hsrc_u : getAbs abs src = .uniq1 := by
                  simp only [transferInstr] at hw
                  by_cases hds : w = src
                  · simp [hds, getAbs_setAbs_same] at hw; exact hw
                  · simp [hds, getAbs_setAbs_same] at hw; exact hw
                obtain ⟨a', o0, hbound0, ho0, hmut0, hza0⟩ := hs.uniqSound src hsrc_u
                rw [hsrc] at hbound0; injection hbound0 with haeq; subst haeq
                rw [hobj] at ho0; injection ho0 with hoeq; subst hoeq
                have hza1 : ZeroAliased { st with env := env1, heap := heap1 } src a := by
                  by_cases hds : w = src
                  · simp only [env1, heap1, hds, ↓reduceIte]; exact hza0
                  · simp only [env1, heap1, hds, ↓reduceIte] at hsrc1 ⊢
                    refine ⟨hsrc1, ?_, ?_⟩
                    · intro w' hw'
                      dsimp only [dropRoot]
                      cases hd : getEnv st.env w with
                      | none => exact hza0.soleRoot w' hw'
                      | some _ =>
                        by_cases hw'w : w' = w
                        · subst hw'w; rw [getEnv_setEnv_same]; simp
                        · rw [getEnv_setEnv_ne _ _ _ _ hw'w]; exact hza0.soleRoot w' hw'
                    · dsimp only [dropRoot]
                      cases hd : getEnv st.env w with
                      | none => exact hza0.noHeapAlias
                      | some _ => rw [heapRefCount_decRcAt]; exact hza0.noHeapAlias
                have hmut1 : obj1.immortal = false := by
                  by_cases hds : w = src
                  · simp only [hds, ↓reduceIte] at hobj1
                    rw [hobj] at hobj1; injection hobj1 with h; subst h; exact hmut0
                  · simp only [hds, ↓reduceIte, dropRoot] at hobj1
                    cases hd : getEnv st.env w with
                    | none => rw [hd] at hobj1; rw [hobj] at hobj1; injection hobj1 with h; subst h; exact hmut0
                    | some old =>
                      rw [hd] at hobj1
                      have haold : a ≠ old := fun heq => hza0.soleRoot w hds (by rw [hd, heq])
                      rw [getHeap_decRcAt_ne _ _ _ haold, hobj] at hobj1
                      injection hobj1 with h; subst h; exact hmut0
                refine ⟨a, obj', getEnv_setEnv_same _ _ _, getHeap_setHeap_same _ _ _, hmut1, ?_⟩
                refine ⟨getEnv_setEnv_same _ _ _, ?_, by rw [hheap2_rc]; exact hza1.noHeapAlias⟩
                intro w' hw'
                rw [getEnv_setEnv_ne _ _ _ _ hw']
                by_cases hw's : w' = src
                · subst hw's; rw [getEnv_setEnv_same]; simp
                · rw [getEnv_setEnv_ne _ _ _ _ hw's]; exact hza1.soleRoot w' hw's
              · have hws : w ≠ src := by
                  intro heq; subst heq
                  simp only [transferInstr] at hw
                  by_cases hds : dst = w
                  · exact hwd hds.symm
                  · simp [hds, getAbs_setAbs_ne _ _ _ _ hwd, getAbs_setAbs_same] at hw
                have hw_orig : getAbs abs w = .uniq1 := by
                  simp only [transferInstr] at hw
                  by_cases hds : dst = src
                  · subst hds; simp only [↓reduceIte, getAbs_setAbs_ne _ _ _ _ hwd] at hw; exact hw
                  · simp [hds, getAbs_setAbs_ne _ _ _ _ hwd, getAbs_setAbs_ne _ _ _ _ hws] at hw
                    exact hw
                obtain ⟨b, o, hbound, ho, hmut_o, hza_w⟩ := huniq_other w hwd hws hw_orig
                have hba : b ≠ a := by
                  intro heq; subst heq
                  exact hza_w.soleRoot src (Ne.symm hws) hsrc1
                refine ⟨b, o, ?_, ?_, hmut_o, ?_⟩
                · rw [getEnv_setEnv_ne _ _ _ _ hwd, getEnv_setEnv_ne _ _ _ _ hws]; exact hbound
                · rw [getHeap_setHeap_ne _ _ _ _ hba]; exact ho
                · refine ⟨by rw [getEnv_setEnv_ne _ _ _ _ hwd, getEnv_setEnv_ne _ _ _ _ hws]; exact hbound,
                    ?_, by rw [hheap2_rc]; exact hza_w.noHeapAlias⟩
                  intro w' hw'
                  by_cases hw'd : w' = dst
                  · subst hw'd; rw [getEnv_setEnv_same]
                    intro heq; exact hba (Option.some.inj heq).symm
                  · rw [getEnv_setEnv_ne _ _ _ _ hw'd]
                    by_cases hw's : w' = src
                    · subst hw's; rw [getEnv_setEnv_same]; simp
                    · rw [getEnv_setEnv_ne _ _ _ _ hw's]; exact hza_w.soleRoot w' hw'
            · intro w b o hw he ho
              by_cases hwd : w = dst
              · subst hwd
                simp only [transferInstr] at hw
                by_cases hds : w = src
                · simp only [hds, ↓reduceIte, getAbs_setAbs_same] at hw; split at hw <;> cases hw
                · simp only [hds, ↓reduceIte, getAbs_setAbs_same] at hw; split at hw <;> cases hw
              · have hws : w ≠ src := by
                  intro heq; subst heq
                  simp only [transferInstr] at hw
                  by_cases hds : dst = w
                  · exact hwd hds.symm
                  · simp [hds, getAbs_setAbs_ne _ _ _ _ hwd, getAbs_setAbs_same] at hw
                have hw_orig : getAbs abs w = .immortal := by
                  simp only [transferInstr] at hw
                  by_cases hds : dst = src
                  · subst hds; simp only [↓reduceIte, getAbs_setAbs_ne _ _ _ _ hwd] at hw; exact hw
                  · simp [hds, getAbs_setAbs_ne _ _ _ _ hwd, getAbs_setAbs_ne _ _ _ _ hws] at hw
                    exact hw
                rw [getEnv_setEnv_ne _ _ _ _ hwd, getEnv_setEnv_ne _ _ _ _ hws] at he
                by_cases hba : b = a
                · subst hba
                  rw [getHeap_setHeap_same] at ho
                  injection ho with hoo; subst hoo
                  exact himm_other w b obj1 hwd hws hw_orig he hobj1
                · rw [getHeap_setHeap_ne _ _ _ _ hba] at ho
                  exact himm_other w b o hwd hws hw_orig he ho

/-- **Theorem 3 (Single-Step `rc == 1` Branch-Elimination Semantic Equivalence)**:
    Whenever `WellFormed st`, `AbsSound abs st`, and `getAbs abs src = .uniq1`,
    eliding the `rc == 1` branch on `fipMutate .dynCowBranch dst src idx val` to
    `fipMutate .staticFipElide dst src idx val`:
    1. Produces the exact same `env` and `heap` (`StateDataEquiv`);
    2. Performs the exact same `cowCopies` (0 new copies) and `inPlaceWrites` (+1);
    3. Triggers ZERO `ZED_RT_ASSERT_UNIQUE` `poisonTrips`;
    4. Executes strictly 1 fewer runtime `rc == 1` branch check (`rcChecks + 1 = dyn.rcChecks`). -/
theorem fipMutate_elision_equiv (st : State) (abs : AbsEnv)
    (dst src : Var) (idx : FieldIdx) (val : Val)
    (hwf : WellFormed st) (hs : AbsSound abs st) (hu : getAbs abs src = .uniq1) :
    ∃ st_dyn st_elide,
      stepInstr st (.fipMutate .dynCowBranch dst src idx val) = some st_dyn ∧
      stepInstr st (.fipMutate .staticFipElide dst src idx val) = some st_elide ∧
      StateDataEquiv st_elide st_dyn ∧
      st_elide.cowCopies = st_dyn.cowCopies ∧
      st_elide.inPlaceWrites = st_dyn.inPlaceWrites ∧
      st_elide.poisonTrips = st.poisonTrips ∧
      st_elide.rcChecks + 1 = st_dyn.rcChecks := by
  obtain ⟨a, obj, hbound, hobj, hmut, hrc1⟩ := absSound_uniq1_implies_rc_one abs st src hwf hs hu
  have hcond : (!obj.immortal && obj.rc == 1) = true := by
    simp [hmut, hrc1]
  simp only [stepInstr, hbound, hobj, hcond, ↓reduceIte]
  exact ⟨_, _, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, Nat.add_zero _, rfl⟩

/-- Single-step helper: lifting `stepInstr` over `StateDataEquiv` when instrumentation differs. -/
theorem stepInstr_data_congr (s1 s2 : State) (ins : Instr) (heq : StateDataEquiv s1 s2) :
    match stepInstr s1 ins, stepInstr s2 ins with
    | none, none => True
    | some s1', some s2' =>
      StateDataEquiv s1' s2' ∧
      s1'.rcChecks - s1.rcChecks = s2'.rcChecks - s2.rcChecks ∧
      s1.rcChecks ≤ s1'.rcChecks ∧ s2.rcChecks ≤ s2'.rcChecks ∧
      s1'.cowCopies - s1.cowCopies = s2'.cowCopies - s2.cowCopies ∧
      s1.cowCopies ≤ s1'.cowCopies ∧ s2.cowCopies ≤ s2'.cowCopies ∧
      s1'.inPlaceWrites - s1.inPlaceWrites = s2'.inPlaceWrites - s2.inPlaceWrites ∧
      s1.inPlaceWrites ≤ s1'.inPlaceWrites ∧ s2.inPlaceWrites ≤ s2'.inPlaceWrites ∧
      s1'.poisonTrips - s1.poisonTrips = s2'.poisonTrips - s2.poisonTrips ∧
      s1.poisonTrips ≤ s1'.poisonTrips ∧ s2.poisonTrips ≤ s2'.poisonTrips
    | _, _ => False := by
  cases s1 with
  | mk env1 heap1 rc1 cop1 inp1 poi1 =>
  cases s2 with
  | mk env2 heap2 rc2 cop2 inp2 poi2 =>
  obtain ⟨henv, hheap⟩ := heq
  dsimp only at henv hheap
  subst henv hheap
  cases ins with
  | alloc dst fields =>
    simp [stepInstr, StateDataEquiv]
  | allocImmortal dst fields =>
    simp [stepInstr, StateDataEquiv]
  | moveLinear dst src =>
    simp only [stepInstr]
    cases getEnv env1 src with
    | none => trivial
    | some a =>
      by_cases hds : dst = src <;> simp [hds, StateDataEquiv]
  | dupAlias dst src =>
    simp only [stepInstr]
    cases getEnv env1 src with
    | none => trivial
    | some a =>
      by_cases hds : dst = src <;> simp [hds, StateDataEquiv]
  | storeChild parent child =>
    simp only [stepInstr]
    cases hp : getEnv env1 parent with
    | none => simp
    | some pa =>
      cases hc : getEnv env1 child with
      | none => simp
      | some ca =>
        cases hpa : getHeap heap1 pa with
        | none => simp [hpa]
        | some pobj =>
          cases hca : getHeap heap1 ca with
          | none => simp [hpa, hca]
          | some cobj => simp [hpa, hca, StateDataEquiv]
  | dropVar v =>
    simp [stepInstr, StateDataEquiv]
  | fipMutate mode dst src idx val =>
    simp only [stepInstr]
    cases hs : getEnv env1 src with
    | none => simp
    | some a =>
      cases ho : getHeap heap1 a with
      | none => simp [ho]
      | some obj =>
        cases mode with
        | dynCowBranch =>
          by_cases hcond : (!obj.immortal && obj.rc == 1) = true <;>
            simp [ho, hcond, StateDataEquiv]
        | staticFipElide =>
          simp [ho, StateDataEquiv]

/-- Auxiliary generalization of whole-program soundness allowing different starting
    `rcChecks` counters on `StateDataEquiv` states. -/
theorem elideFipBranches_sound_aux (prog : List Instr) (abs : AbsEnv) (s_dyn s_el : State)
    (hwf : WellFormed s_dyn) (hs : AbsSound abs s_dyn)
    (heq : StateDataEquiv s_el s_dyn)
    (hcop : s_el.cowCopies = s_dyn.cowCopies)
    (hinp : s_el.inPlaceWrites = s_dyn.inPlaceWrites)
    (hpoi : s_el.poisonTrips = s_dyn.poisonTrips) :
    match execProg s_dyn prog, execProg s_el (elideFipBranches abs prog) with
    | none, none => True
    | some fd, some fe =>
      StateDataEquiv fe fd ∧
      fe.cowCopies = fd.cowCopies ∧
      fe.inPlaceWrites = fd.inPlaceWrites ∧
      fe.poisonTrips = fd.poisonTrips ∧
      fe.rcChecks + countElided abs prog + s_dyn.rcChecks = fd.rcChecks + s_el.rcChecks
    | _, _ => False := by
  induction prog generalizing abs s_dyn s_el with
  | nil =>
    simp only [execProg, elideFipBranches, countElided]
    refine ⟨heq, hcop, hinp, hpoi, by omega⟩
  | cons ins rest ih =>
    simp only [execProg, elideFipBranches, countElided]
    by_cases hel : ∃ dst src idx val, ins = .fipMutate .dynCowBranch dst src idx val ∧
        getAbs abs src = .uniq1
    · obtain ⟨dst, src, idx, val, hins, hu⟩ := hel
      subst hins
      simp only [elideInstr, countElidedInstr, hu, ↓reduceIte]
      have hwf_el : WellFormed s_el := by
        obtain ⟨henv, hheap⟩ := heq
        exact ⟨by rw [henv, hheap]; exact hwf.envLive,
               by rw [hheap]; exact hwf.childLive,
               by rw [henv, hheap]; exact hwf.rcExact⟩
      have hs_el : AbsSound abs s_el := by
        obtain ⟨henv, hheap⟩ := heq
        refine ⟨?_, ?_⟩
        · intro v hv
          obtain ⟨a, o, hb, ho, hm, hza⟩ := hs.uniqSound v hv
          exact ⟨a, o, by rw [henv]; exact hb, by rw [hheap]; exact ho, hm,
            ⟨by rw [henv]; exact hza.bound, by rw [henv]; exact hza.soleRoot,
             by rw [hheap]; exact hza.noHeapAlias⟩⟩
        · intro v a o hv he' ho'
          exact hs.immortalSound v a o hv (by rw [← henv]; exact he') (by rw [← hheap]; exact ho')
      obtain ⟨s_el_dyn, s_el', hstep_el_dyn, hstep_el', heq1, hcop1, hinp1, hpoi1, hrc1⟩ :=
        fipMutate_elision_equiv s_el abs dst src idx val hwf_el hs_el hu
      have hcongr := stepInstr_data_congr s_el s_dyn (.fipMutate .dynCowBranch dst src idx val) heq
      rw [hstep_el_dyn] at hcongr
      cases hstep_dyn : stepInstr s_dyn (.fipMutate .dynCowBranch dst src idx val) with
      | none => rw [hstep_dyn] at hcongr; exact False.elim hcongr
      | some s_dyn' =>
        rw [hstep_dyn] at hcongr
        simp only [hstep_el']
        obtain ⟨heq_dd, hrc_d, hrc_le1, hrc_le2, hcop_d, hcop_le1, hcop_le2,
                hinp_d, hinp_le1, hinp_le2, hpoi_d, hpoi_le1, hpoi_le2⟩ := hcongr
        have hstep_sound := transferInstr_sound s_dyn s_dyn' abs
          (.fipMutate .dynCowBranch dst src idx val) hwf hs hstep_dyn
        have heq' : StateDataEquiv s_el' s_dyn' :=
          ⟨heq1.1.trans heq_dd.1, heq1.2.trans heq_dd.2⟩
        have hcop' : s_el'.cowCopies = s_dyn'.cowCopies := by omega
        have hinp' : s_el'.inPlaceWrites = s_dyn'.inPlaceWrites := by omega
        have hpoi' : s_el'.poisonTrips = s_dyn'.poisonTrips := by
          -- `s_el_dyn.poisonTrips = s_el.poisonTrips` because `dynCowBranch` never increments `poisonTrips`
          have hdyn_poi : s_el_dyn.poisonTrips = s_el.poisonTrips := by
            obtain ⟨a, o, hb, ho, hm, hr1⟩ := absSound_uniq1_implies_rc_one abs s_el src hwf_el hs_el hu
            have hc : (!o.immortal && o.rc == 1) = true := by simp [hm, hr1]
            simp only [stepInstr, hb, ho, hc, ↓reduceIte] at hstep_el_dyn
            injection hstep_el_dyn with h; rw [← h]
          omega
        have hrec := ih (transferInstr abs (.fipMutate .dynCowBranch dst src idx val))
          s_dyn' s_el' hstep_sound.1 hstep_sound.2 heq' hcop' hinp' hpoi'
        cases hfd : execProg s_dyn' rest with
        | none =>
          rw [hfd] at hrec
          cases hfe : execProg s_el' (elideFipBranches (transferInstr abs (.fipMutate .dynCowBranch dst src idx val)) rest) with
          | none => trivial
          | some _ => rw [hfe] at hrec; exact False.elim hrec
        | some fd =>
          rw [hfd] at hrec
          cases hfe : execProg s_el' (elideFipBranches (transferInstr abs (.fipMutate .dynCowBranch dst src idx val)) rest) with
          | none => rw [hfe] at hrec; exact False.elim hrec
          | some fe =>
            rw [hfe] at hrec
            dsimp at hrec ⊢
            obtain ⟨heqf, hcopf, hinpf, hpoif, hrcf⟩ := hrec
            exact ⟨heqf, hcopf, hinpf, hpoif, by omega⟩
    · -- Non-elided instruction: `elideInstr abs ins = ins` and `here = 0`
      have hno_elide : elideInstr abs ins = ins := by
        cases ins with
        | fipMutate mode dst src idx val =>
          cases mode with
          | dynCowBranch =>
            have hnu : getAbs abs src ≠ .uniq1 := fun hu => hel ⟨dst, src, idx, val, rfl, hu⟩
            simp [elideInstr, hnu]
          | staticFipElide => rfl
        | _ => rfl
      have hzero : countElidedInstr abs ins = 0 := by
        cases ins with
        | fipMutate mode dst src idx val =>
          cases mode with
          | dynCowBranch =>
            have hnu : getAbs abs src ≠ .uniq1 := fun hu => hel ⟨dst, src, idx, val, rfl, hu⟩
            simp [countElidedInstr, hnu]
          | staticFipElide => rfl
        | _ => rfl
      rw [hno_elide]
      have hcongr := stepInstr_data_congr s_el s_dyn ins heq
      cases hstep_dyn : stepInstr s_dyn ins with
      | none =>
        rw [hstep_dyn] at hcongr
        cases hstep_el : stepInstr s_el ins with
        | none => trivial
        | some _ => rw [hstep_el] at hcongr; exact False.elim hcongr
      | some s_dyn' =>
        rw [hstep_dyn] at hcongr
        cases hstep_el : stepInstr s_el ins with
        | none => rw [hstep_el] at hcongr; exact False.elim hcongr
        | some s_el' =>
          rw [hstep_el] at hcongr
          obtain ⟨heq', hrc_d, hrc_le1, hrc_le2, hcop_d, hcop_le1, hcop_le2,
                  hinp_d, hinp_le1, hinp_le2, hpoi_d, hpoi_le1, hpoi_le2⟩ := hcongr
          have hstep_sound := transferInstr_sound s_dyn s_dyn' abs ins hwf hs hstep_dyn
          have hrec := ih (transferInstr abs ins) s_dyn' s_el'
            hstep_sound.1 hstep_sound.2 heq' (by omega) (by omega) (by omega)
          dsimp only
          cases hfd : execProg s_dyn' rest with
          | none =>
            rw [hfd] at hrec
            cases hfe : execProg s_el' (elideFipBranches (transferInstr abs ins) rest) with
            | none => trivial
            | some _ => rw [hfe] at hrec; exact False.elim hrec
          | some fd =>
            rw [hfd] at hrec
            cases hfe : execProg s_el' (elideFipBranches (transferInstr abs ins) rest) with
            | none => rw [hfe] at hrec; exact False.elim hrec
            | some fe =>
              rw [hfe] at hrec
              dsimp only at hrec ⊢
              obtain ⟨heqf, hcopf, hinpf, hpoif, hrcf⟩ := hrec
              exact ⟨heqf, hcopf, hinpf, hpoif, by rw [hzero]; omega⟩

/-- **Theorem 4 (Whole-Program `UNIQ=1` FIP Branch-Elimination Soundness)**:
    For ANY program `prog`, starting from any `WellFormed st` with `AbsSound abs st`:
    - `execProg st (elideFipBranches abs prog)` succeeds iff `execProg st prog` succeeds;
    - Both produce identical final environments and heaps (`StateDataEquiv`);
    - Zero spurious CoW copies and zero `ZED_RT_ASSERT_UNIQUE` poison trips;
    - Exact branch-check savings: `fe.rcChecks + countElided abs prog = fd.rcChecks`. -/
theorem elideFipBranches_sound (st : State) (abs : AbsEnv) (prog : List Instr)
    (hwf : WellFormed st) (hs : AbsSound abs st) :
    match execProg st prog, execProg st (elideFipBranches abs prog) with
    | none, none => True
    | some fd, some fe =>
      StateDataEquiv fe fd ∧
      fe.cowCopies = fd.cowCopies ∧
      fe.inPlaceWrites = fd.inPlaceWrites ∧
      fe.poisonTrips = fd.poisonTrips ∧
      fe.rcChecks + countElided abs prog = fd.rcChecks
    | _, _ => False := by
  have h := elideFipBranches_sound_aux prog abs st st hwf hs ⟨rfl, rfl⟩ rfl rfl rfl
  cases hd : execProg st prog with
  | none =>
    rw [hd] at h
    cases he : execProg st (elideFipBranches abs prog) with
    | none => trivial
    | some _ => rw [he] at h; exact False.elim h
  | some fd =>
    rw [hd] at h
    cases he : execProg st (elideFipBranches abs prog) with
    | none => rw [he] at h; exact False.elim h
    | some fe =>
      rw [he] at h
      obtain ⟨heq, hcop, hinp, hpoi, hrc⟩ := h
      exact ⟨heq, hcop, hinp, hpoi, by omega⟩

/-! ### K-Step FIP Mutation Loop Chain & CFG Diamond Join Theorems -/

/-- A `k`-step in-place mutation chain on register `v` (initially allocated via `alloc`). -/
def fipMutateChain (v : Var) (idx : FieldIdx) (k : Nat) : List Instr :=
  match k with
  | 0 => []
  | n + 1 => .fipMutate .dynCowBranch v v idx (Int.ofNat (n + 1)) :: fipMutateChain v idx n

theorem countElided_fipMutateChain (abs : AbsEnv) (v : Var) (idx : FieldIdx) (k : Nat)
    (hu : getAbs abs v = .uniq1) :
    countElided abs (fipMutateChain v idx k) = k := by
  induction k generalizing abs with
  | zero => rfl
  | succ n ih =>
    simp only [fipMutateChain, countElided, countElidedInstr, hu, ↓reduceIte]
    have hnext : getAbs (transferInstr abs (.fipMutate .dynCowBranch v v idx (Int.ofNat (n + 1)))) v = .uniq1 := by
      simp [transferInstr, getAbs_setAbs_same]
    rw [ih _ hnext]
    omega

theorem execProg_fipMutateChain_dyn (st : State) (v : Var) (idx : FieldIdx) (k : Nat)
    (hwf : WellFormed st) (a : Addr) (obj : HeapObj)
    (hbound : getEnv st.env v = some a) (hobj : getHeap st.heap a = some obj)
    (hmut : obj.immortal = false) (hrc1 : obj.rc = 1) :
    ∃ st', execProg st (fipMutateChain v idx k) = some st' ∧
      st'.rcChecks = st.rcChecks + k ∧
      st'.cowCopies = st.cowCopies ∧
      st'.inPlaceWrites = st.inPlaceWrites + k ∧
      st'.poisonTrips = st.poisonTrips := by
  induction k generalizing st obj with
  | zero =>
    exact ⟨st, rfl, by omega, rfl, by omega, rfl⟩
  | succ n ih =>
    have hcond : (!obj.immortal && obj.rc == 1) = true := by simp [hmut, hrc1]
    simp only [fipMutateChain, execProg, stepInstr, hbound, hobj, hcond, ↓reduceIte]
    let obj1 : HeapObj := { obj with fields := setField obj.fields idx (Int.ofNat (n + 1)) }
    let st1 : State := { st with
      env := setEnv (setEnv st.env v none) v (some a),
      heap := setHeap st.heap a (some obj1),
      rcChecks := st.rcChecks + 1,
      inPlaceWrites := st.inPlaceWrites + 1 }
    have hstep1 : stepInstr st (.fipMutate .dynCowBranch v v idx (Int.ofNat (n + 1))) = some st1 := by
      simp only [stepInstr, hbound, hobj, hcond, ↓reduceIte]; rfl
    have hwf1 : WellFormed st1 := (transferInstr_sound st st1 [] _ hwf (absSound_nil st) hstep1).1
    have hbound1 : getEnv st1.env v = some a := getEnv_setEnv_same _ _ _
    have hobj1 : getHeap st1.heap a = some obj1 := getHeap_setHeap_same _ _ _
    obtain ⟨st', hexec, hrc, hcop, hinp, hpoi⟩ := ih st1 hwf1 obj1 hbound1 hobj1 hmut hrc1
    exact ⟨st', hexec, by simp only [st1] at hrc; omega, hcop,
      by simp only [st1] at hinp; omega, hpoi⟩

/-- **Theorem 5 (Arbitrary-Length `k`-Step FIP Chain: Zero `rc == 1` Checks & Zero Copies)**:
    For any `k : Nat`, allocating a mutable object and executing `k` sequential
    `fipMutate` updates under `elideFipBranches` eliminates ALL `k` runtime `rc == 1`
    branch checks (`rcChecks = 0`), allocates `0` copies (`cowCopies = 0`), performs
    `k` in-place writes, trips `0` poison guards, and matches the unoptimized program's
    final heap and environment identically. -/
theorem fipChain_zero_rc_checks_and_zero_copies (k : Nat) (initFields : List Val) :
    let init : State := { env := [], heap := [] }
    let prog : List Instr := .alloc 0 initFields :: fipMutateChain 0 0 k
    ∃ fd fe,
      execProg init prog = some fd ∧
      execProg init (elideFipBranches [] prog) = some fe ∧
      StateDataEquiv fe fd ∧
      fd.rcChecks = k ∧
      fe.rcChecks = 0 ∧
      fe.cowCopies = 0 ∧
      fe.inPlaceWrites = k ∧
      fe.poisonTrips = 0 := by
  intro init prog
  have hwf0 : WellFormed init := by
    refine ⟨?_, ?_, ?_⟩
    · intro v a h; rw [getEnv_nil] at h; cases h
    · intro a o c h; rw [getHeap_nil] at h; cases h
    · intro a o h; rw [getHeap_nil] at h; cases h
  have hs0 : AbsSound [] init := absSound_nil init
  have hsound := elideFipBranches_sound init [] prog hwf0 hs0
  -- Execute the initial `alloc 0 initFields`
  let st1 : State := {
    env := [some 0],
    heap := [some { rc := 1, immortal := false, fields := initFields, children := [] }]
  }
  have halloc : stepInstr init (.alloc 0 initFields) = some st1 := rfl
  have hwf1 : WellFormed st1 := (transferInstr_sound init st1 [] (.alloc 0 initFields) hwf0 hs0 halloc).1
  obtain ⟨fd, hfd, hfd_rc, hfd_cop, hfd_inp, hfd_poi⟩ :=
    execProg_fipMutateChain_dyn st1 0 0 k hwf1 0
      { rc := 1, immortal := false, fields := initFields, children := [] }
      rfl rfl rfl rfl
  have hprog_fd : execProg init prog = some fd := by
    simp only [prog, execProg, halloc]
    exact hfd
  have hcnt : countElided [] prog = k := by
    simp only [prog, countElided, countElidedInstr, Nat.zero_add]
    exact countElided_fipMutateChain (transferInstr [] (.alloc 0 initFields)) 0 0 k rfl
  rw [hprog_fd] at hsound
  cases hprog_fe : execProg init (elideFipBranches [] prog) with
  | none => rw [hprog_fe] at hsound; exact False.elim hsound
  | some fe =>
    rw [hprog_fe] at hsound
    obtain ⟨heq, hcop, hinp, hpoi, hrc⟩ := hsound
    rw [hcnt] at hrc
    simp only [st1] at hfd_rc hfd_cop hfd_inp hfd_poi
    exact ⟨fd, fe, hprog_fd, rfl, heq, by omega, by omega, by omega, by omega, by omega⟩

/-- **Theorem 6 (CFG Diamond Join Soundness)**:
    Given two branches `b1`, `b2` starting from `(st, abs)` and merging via `joinAbsEnv`:
    whichever branch `cond` takes, the joined abstract environment `joinAbsEnv a1 a2`
    is sound for the post-branch state, so any post-join `elideFipBranches` pass is
    sound and zero-poison on BOTH paths. -/
theorem diamond_cfg_join_sound (st st1 st2 : State) (abs : AbsEnv)
    (b1 b2 tail : List Instr) (cond : Bool)
    (hwf : WellFormed st) (hs : AbsSound abs st)
    (hb1 : execProg st b1 = some st1) (hb2 : execProg st b2 = some st2) :
    let a1 := analyzeProg abs b1
    let a2 := analyzeProg abs b2
    let aJoin := joinAbsEnv a1 a2
    let stBranch := if cond then st1 else st2
    match execProg stBranch tail, execProg stBranch (elideFipBranches aJoin tail) with
    | none, none => True
    | some fd, some fe =>
      StateDataEquiv fe fd ∧
      fe.poisonTrips = fd.poisonTrips ∧
      fe.rcChecks + countElided aJoin tail = fd.rcChecks
    | _, _ => False := by
  have hprog_sound : ∀ (p : List Instr) (s s' : State) (a : AbsEnv),
      WellFormed s → AbsSound a s → execProg s p = some s' →
      WellFormed s' ∧ AbsSound (analyzeProg a p) s' := by
    intro p
    induction p with
    | nil =>
      intro s s' a hw ha hx
      simp only [execProg] at hx; injection hx with h; subst h
      exact ⟨hw, ha⟩
    | cons i ps ih =>
      intro s s' a hw ha hx
      simp only [execProg] at hx
      cases hsi : stepInstr s i with
      | none => rw [hsi] at hx; cases hx
      | some sm =>
        rw [hsi] at hx
        have hstep := transferInstr_sound s sm a i hw ha hsi
        exact ih sm s' (transferInstr a i) hstep.1 hstep.2 hx
  have h1 := hprog_sound b1 st st1 abs hwf hs hb1
  have h2 := hprog_sound b2 st st2 abs hwf hs hb2
  cases cond with
  | true =>
    simp only [↓reduceIte]
    have hjoin := joinAbsEnv_sound_left (analyzeProg abs b1) (analyzeProg abs b2) st1 h1.2
    have hres := elideFipBranches_sound st1 (joinAbsEnv (analyzeProg abs b1) (analyzeProg abs b2))
      tail h1.1 hjoin
    cases hd : execProg st1 tail with
    | none =>
      rw [hd] at hres
      cases he : execProg st1 (elideFipBranches _ tail) with
      | none => trivial
      | some _ => rw [he] at hres; exact False.elim hres
    | some fd =>
      rw [hd] at hres
      cases he : execProg st1 (elideFipBranches _ tail) with
      | none => rw [he] at hres; exact False.elim hres
      | some fe =>
        rw [he] at hres
        exact ⟨hres.1, hres.2.2.2.1, hres.2.2.2.2⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hjoin := joinAbsEnv_sound_right (analyzeProg abs b1) (analyzeProg abs b2) st2 h2.2
    have hres := elideFipBranches_sound st2 (joinAbsEnv (analyzeProg abs b1) (analyzeProg abs b2))
      tail h2.1 hjoin
    cases hd : execProg st2 tail with
    | none =>
      rw [hd] at hres
      cases he : execProg st2 (elideFipBranches _ tail) with
      | none => trivial
      | some _ => rw [he] at hres; exact False.elim hres
    | some fd =>
      rw [hd] at hres
      cases he : execProg st2 (elideFipBranches _ tail) with
      | none => rw [he] at hres; exact False.elim hres
      | some fe =>
        rw [he] at hres
        exact ⟨hres.1, hres.2.2.2.1, hres.2.2.2.2⟩

/-! ## Part 6: Negative Counterexample / Boundary Theorems -/

/-- Helper to read field `idx` of the object bound to `v` in `st`. -/
def readField (st : State) (v : Var) (idx : FieldIdx) : Option Val :=
  match getEnv st.env v with
  | none => none
  | some a =>
    match getHeap st.heap a with
    | none => none
    | some obj => obj.fields[idx]?

/-- **Negative Control 1 (Root Aliasing Violation)**:
    After `dupAlias 1 0` (creating a second root alias with `rc = 2`), forcing
    `staticFipElide` on register `0` corrupts alias register `1` (observing `99`
    instead of `10`), diverges from `dynCowBranch`, and trips `poisonTrips = 1`. -/
theorem neg_elide_after_dupAlias_corrupts_alias :
    let init : State := { env := [], heap := [] }
    let dynProg : List Instr :=
      [.alloc 0 [10], .dupAlias 1 0, .fipMutate .dynCowBranch 0 0 0 99]
    let badProg : List Instr :=
      [.alloc 0 [10], .dupAlias 1 0, .fipMutate .staticFipElide 0 0 0 99]
    ∃ stDyn stBad,
      execProg init dynProg = some stDyn ∧
      execProg init badProg = some stBad ∧
      readField stDyn 1 0 = some 10 ∧
      readField stBad 1 0 = some 99 ∧
      stDyn.poisonTrips = 0 ∧
      stBad.poisonTrips = 1 ∧
      ¬ StateDataEquiv stBad stDyn := by
  refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro ⟨henv, _⟩
  cases henv

/-- **Negative Control 2 (Heap-Internal Child Aliasing Violation)**:
    Even when register `1` is the SOLE root variable referencing its object
    (`envRefCount = 1`), storing `1` as a child of parent `0` (`storeChild 0 1`)
    raises `heapRefCount = 1` (`rc = 2`). Forcing `staticFipElide` on `1` mutates
    the child visible through `0` in-place (corrupting it from `10` to `77`),
    diverges from `dynCowBranch`, and trips `poisonTrips = 1`. -/
theorem neg_elide_after_heap_storeChild_corrupts_parent :
    let init : State := { env := [], heap := [] }
    let dynProg : List Instr :=
      [.alloc 0 [1], .alloc 1 [10], .storeChild 0 1, .fipMutate .dynCowBranch 1 1 0 77]
    let badProg : List Instr :=
      [.alloc 0 [1], .alloc 1 [10], .storeChild 0 1, .fipMutate .staticFipElide 1 1 0 77]
    ∃ stDyn stBad,
      execProg init dynProg = some stDyn ∧
      execProg init badProg = some stBad ∧
      -- Address 1 is stored in parent 0's children: under dynCowBranch it stays 10,
      -- under bad staticFipElide it is corrupted in-place to 77!
      (getHeap stDyn.heap 1).bind (fun o => o.fields[0]?) = some 10 ∧
      (getHeap stBad.heap 1).bind (fun o => o.fields[0]?) = some 77 ∧
      stBad.poisonTrips = 1 ∧
      ¬ StateDataEquiv stBad stDyn := by
  refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro ⟨henv, _⟩
  cases henv

/-- **Negative Control 3 (Immortal / Rodata Object Violation)**:
    Even with ZERO aliases (`envRefCount = 1`, `heapRefCount = 0`, `rc = 1`),
    an `immortal = true` object MUST NOT be mutated in place. Forcing
    `staticFipElide` overwrites immortal storage in place and trips `poisonTrips = 1`,
    diverging from `dynCowBranch` which allocates a mutable clone. -/
theorem neg_elide_on_immortal_object_unsound :
    let init : State := { env := [], heap := [] }
    let dynProg : List Instr :=
      [.allocImmortal 0 [42], .fipMutate .dynCowBranch 0 0 0 99]
    let badProg : List Instr :=
      [.allocImmortal 0 [42], .fipMutate .staticFipElide 0 0 0 99]
    ∃ stDyn stBad,
      execProg init dynProg = some stDyn ∧
      execProg init badProg = some stBad ∧
      (getHeap stDyn.heap 0).bind (fun o => o.fields[0]?) = some 42 ∧
      (getHeap stBad.heap 0).bind (fun o => o.fields[0]?) = some 99 ∧
      stDyn.cowCopies = 1 ∧
      stBad.poisonTrips = 1 ∧
      ¬ StateDataEquiv stBad stDyn := by
  refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro ⟨henv, _⟩
  cases henv

/-- **Negative Control 4 (Optimistic CFG Join Violation)**:
    If a buggy CFG join optimistically treats `uniq1 ⊔_buggy shared = uniq1` on a
    diamond where branch 1 preserves uniqueness (`[]`) and branch 2 duplicates
    register `0` (`[.dupAlias 1 0]`), then taking branch 2 and eliding the
    post-join `rc == 1` branch corrupts alias `1` and trips `poisonTrips = 1`,
    whereas conservative `joinAbsEnv` demotes register `0` to `.shared`. -/
theorem neg_cfg_optimistic_join_one_shared_branch_unsound :
    let init : State := { env := [], heap := [] }
    let setup : List Instr := [.alloc 0 [10]]
    let b1 : List Instr := []
    let b2 : List Instr := [.dupAlias 1 0]
    let a0 := analyzeProg [] setup
    let a1 := analyzeProg a0 b1
    let a2 := analyzeProg a0 b2
    -- Conservative join demotes register 0 to `.shared`
    getAbs (joinAbsEnv a1 a2) 0 = .shared ∧
    -- Whereas optimistic elision on branch 2 corrupts alias 1 and trips poison
    ∃ stDyn stBad,
      execProg init (setup ++ b2 ++ [.fipMutate .dynCowBranch 0 0 0 88]) = some stDyn ∧
      execProg init (setup ++ b2 ++ [.fipMutate .staticFipElide 0 0 0 88]) = some stBad ∧
      readField stDyn 1 0 = some 10 ∧
      readField stBad 1 0 = some 88 ∧
      stBad.poisonTrips = 1 := by
  exact ⟨rfl, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- **Negative Control 5 (Non-Clearing Linear Move Violation)**:
    Linear ownership transfer (`moveLinear dst src`) MUST clear `src` so that
    `envRefCount` remains `1`. If `src` is left live (equivalent to `dupAlias`),
    treating `dst` as `UNIQ=1` and eliding the `rc == 1` branch on `dst` corrupts
    the supposedly consumed `src` register and trips `poisonTrips = 1`. -/
theorem neg_move_without_clear_creates_alias_unsound :
    let init : State := { env := [], heap := [] }
    -- Proper linear move clears `0`, leaving `1` uniquely owned (0 poison, 0 copies, 0 checks)
    let goodProg : List Instr :=
      [.alloc 0 [5], .moveLinear 1 0, .fipMutate .staticFipElide 1 1 0 55]
    -- Buggy move that leaves `0` live (`dupAlias`) makes `staticFipElide` on `1` unsound
    let buggyProg : List Instr :=
      [.alloc 0 [5], .dupAlias 1 0, .fipMutate .staticFipElide 1 1 0 55]
    ∃ stGood stBuggy,
      execProg init goodProg = some stGood ∧
      execProg init buggyProg = some stBuggy ∧
      getEnv stGood.env 0 = none ∧
      stGood.poisonTrips = 0 ∧
      readField stBuggy 0 0 = some 55 ∧
      stBuggy.poisonTrips = 1 := by
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Part 7: Kernel Dependency Audit (`#guard_msgs in #print axioms`) -/

/--
info: 'ZedVerify.StaticUniqFipBranchElideSound.zeroAliased_iff_rc_eq_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StaticUniqFipBranchElideSound.zeroAliased_iff_rc_eq_one

/--
info: 'ZedVerify.StaticUniqFipBranchElideSound.absSound_uniq1_implies_rc_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StaticUniqFipBranchElideSound.absSound_uniq1_implies_rc_one

/--
info: 'ZedVerify.StaticUniqFipBranchElideSound.transferInstr_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StaticUniqFipBranchElideSound.transferInstr_sound

/--
info: 'ZedVerify.StaticUniqFipBranchElideSound.fipMutate_elision_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StaticUniqFipBranchElideSound.fipMutate_elision_equiv

/--
info: 'ZedVerify.StaticUniqFipBranchElideSound.elideFipBranches_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StaticUniqFipBranchElideSound.elideFipBranches_sound

/--
info: 'ZedVerify.StaticUniqFipBranchElideSound.fipChain_zero_rc_checks_and_zero_copies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StaticUniqFipBranchElideSound.fipChain_zero_rc_checks_and_zero_copies

/--
info: 'ZedVerify.StaticUniqFipBranchElideSound.diamond_cfg_join_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StaticUniqFipBranchElideSound.diamond_cfg_join_sound

/-- info: 'ZedVerify.StaticUniqFipBranchElideSound.neg_elide_after_dupAlias_corrupts_alias' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.StaticUniqFipBranchElideSound.neg_elide_after_dupAlias_corrupts_alias

/--
info: 'ZedVerify.StaticUniqFipBranchElideSound.neg_elide_after_heap_storeChild_corrupts_parent' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StaticUniqFipBranchElideSound.neg_elide_after_heap_storeChild_corrupts_parent

/-- info: 'ZedVerify.StaticUniqFipBranchElideSound.neg_elide_on_immortal_object_unsound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.StaticUniqFipBranchElideSound.neg_elide_on_immortal_object_unsound

/--
info: 'ZedVerify.StaticUniqFipBranchElideSound.neg_cfg_optimistic_join_one_shared_branch_unsound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StaticUniqFipBranchElideSound.neg_cfg_optimistic_join_one_shared_branch_unsound

/--
info: 'ZedVerify.StaticUniqFipBranchElideSound.neg_move_without_clear_creates_alias_unsound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StaticUniqFipBranchElideSound.neg_move_without_clear_creates_alias_unsound

end ZedVerify.StaticUniqFipBranchElideSound
