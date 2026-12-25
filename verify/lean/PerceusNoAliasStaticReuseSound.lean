/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Perceus Zero-Value-Aliasing Invariant ("No Current Value of a Mutable Place")
  and Static Uniqueness Analysis for `rc == 1` Branch Elimination in
  In-Place Generation Overwrites and Linear Consumer Chains
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/PerceusNoAliasStaticReuseSound.lean
  Mirrors:
    - zed/selfhost/zir/memory_plan.zed (`StaticCard`, `NodeElisionPlan`)
    - zed/selfhost/zir/rc_alias.zed (`AliasClass`, static uniqueness refinement)
    - zed/selfhost/verify/memory_plan_check.zed (`card_is_sound_demotion`, cert check)
    - zed/selfhost/codegen/ssa_ump_elide.zed (`should_elide_cow`, `UmpLowerState`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only, zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Acyclic Value Heap, Exact Perceus RC, and Zero-Value-Aliasing
             ("No Current Value of a Mutable Place")
      - `Cell`, `Heap`, `Env`, `State`, `WellFormed` (`HeapBounded`, `HeapDAG`, `RcExact`)
      - `NoMutablePlaceAlias`: sole root ownership + zero heap-internal aliases
      - Exact equivalence `noMutablePlaceAlias_iff_rc_eq_one` under `WellFormed`
      - Disjoint mutable generation places (`GenPlaceDisjoint`)

    Part 2 — Static Uniqueness Lattice (`StaticCard`), Abstract Environment (`CardEnv`),
             and Conservative Demotion Soundness
      - `StaticCard` (`scalar`, `borrowed`, `unique`, `knownShared`, `dynamic`)
      - Lattice `join` algebraic laws (`idemp`, `comm`, `assoc`, `unique_iff`)
      - `isSoundDemotion` (mirroring `memory_plan_check.zed`) and transitivity
      - `CardEnvSound` concretization relation and `cardEnvSound_unique_implies_rc_one`

    Part 3 — Perceus Reuse IR (`ReuseMode`, `Instr`, `Prog`) & Operational Semantics
      - `alloc`, `allocWithChild`, `genOverwrite`, `linearConsume`, `dup`, `dropShared`, `genLoop`
      - Dynamic `rc == 1` branch mode (`.dynCheck`) vs. branchless static reuse (`.staticDirect`)
      - Exact instrumentation counters (`cowBranchChecks`, `cowClones`, `inPlaceReuses`, `heapAllocs`)

    Part 4 — Static Uniqueness Analyzer (`analyzeInstr`, `analyzeProg`), Static Reuse
             Rewriter (`elideRcChecks`), and Certificate Verifier (`verifyPlanCert`)
      - Fail-closed abstract transfer functions preserving `CardEnvSound`
      - Automatic `.dynCheck` -> `.staticDirect` lowering for proven-unique sites
      - Tiny-TCB certificate verification for demoted plans

    Part 5 — Soundness, Preservation, Progress, Generation-Loop & Linear-Chain Theorems
      - `analyzeInstr_sound` & `analyzeProg_sound` (progress + `WellFormed` + `CardEnvSound`)
      - `elideRcChecks_preserves_semantics` (`StateEquiv` + strict check-count reduction)
      - `genLoop_static_zero_checks_and_exact_gen` (0 `rc == 1` checks, 0 allocs, exact gen/payload)
      - `genLoop_dyn_vs_static_exact_savings` (exact `k`-check savings vs. `.dynCheck`)
      - `linearChain_static_zero_checks_and_zero_allocs` (arbitrary-length linear consumer chains)
      - `verifyPlanCert_sound` (certified plan soundness)

    Part 6 — Concrete Negative-Control Counterexample Theorems (`¬ ...`)
      - `neg_ctrl_staticDirect_after_dup_corrupts_alias`
      - `neg_ctrl_staticDirect_on_heap_aliased_child_corrupts_parent`
      - `neg_ctrl_linearConsume_on_shared_src_corrupts_alias`
      - `neg_ctrl_demote_dynamic_to_unique_unsound`
      - `neg_ctrl_cyclic_heap_violates_dag`
      - `neg_ctrl_unverified_elision_on_shared_loop_diverges`
      - `neg_ctrl_dropShared_invalidates_other_knownShared`

    Part 7 — Kernel-Checked Executable Witnesses (`rfl` / `decide`) & Foundation Audits

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/PerceusNoAliasStaticReuseSound.lean
-/

namespace ZedVerify.PerceusNoAliasStaticReuseSound

/-! ============================================================================
    Part 1: Acyclic Value Heap, Exact Perceus RC, and Zero-Value-Aliasing
            ("No Current Value of a Mutable Place")
    ============================================================================ -/

/-- Variable slot identifier (0-indexed into `Env` and `CardEnv`). -/
abbrev VarId := Nat

/-- Perceus heap object address (monotonically allocated `0, 1, 2, ...`). -/
abbrev Addr := Nat

/-- Generation counter tracking in-place overwrites on a heap buffer/cell. -/
abbrev GenId := Nat

/-- A Perceus reference-counted heap cell carrying its reference count `rc`,
    in-place generation counter `gen`, representative scalar `payload`,
    immutable DAG `children` pointers, and layout/size-class `tag`. -/
structure Cell where
  rc : Nat
  gen : Nat
  payload : Int
  children : List Nat
  tag : Nat
  deriving DecidableEq, Repr

/-- Total map from heap address to optional live heap cell. -/
abbrev Heap := Nat → Option Cell

/-- Finite root environment mapping variable slots to optional live heap pointers. -/
abbrev Env := List (Option Nat)

/-- Machine state for the Perceus zero-aliasing value heap, equipped with
    exact branch-check, clone, reuse, and allocation counters. -/
structure State where
  heap : Heap
  env : Env
  nextId : Nat
  cowBranchChecks : Nat
  cowClones : Nat
  inPlaceReuses : Nat
  heapAllocs : Nat

/-- Empty initial state with `n` unoccupied variable slots. -/
def State.empty (n : Nat) : State :=
  { heap := fun _ => none
  , env := List.replicate n none
  , nextId := 0
  , cowBranchChecks := 0
  , cowClones := 0
  , inPlaceReuses := 0
  , heapAllocs := 0 }

/-- Pointwise heap update at address `p`. -/
def heapUpdate (h : Heap) (p : Nat) (v : Option Cell) : Heap :=
  fun q => if q = p then v else h q

@[simp]
theorem heapUpdate_same (h : Heap) (p : Nat) (v : Option Cell) :
    heapUpdate h p v p = v := by
  simp [heapUpdate]

@[simp]
theorem heapUpdate_ne (h : Heap) (p q : Nat) (v : Option Cell) (hne : q ≠ p) :
    heapUpdate h p v q = h q := by
  simp [heapUpdate, hne]

/-- Look up variable slot `x` in `env`. -/
def envGet : Env → Nat → Option Nat
  | [], _ => none
  | v :: _, 0 => v
  | _ :: xs, n + 1 => envGet xs n

/-- Update variable slot `x` in `env`. -/
def envSet : Env → Nat → Option Nat → Env
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | y :: xs, n + 1, v => y :: envSet xs n v

@[simp]
theorem envSet_length (env : Env) (x : Nat) (v : Option Nat) :
    (envSet env x v).length = env.length := by
  induction env generalizing x with
  | nil => rfl
  | cons y ys ih =>
    cases x with
    | zero => rfl
    | succ k => simp [envSet, ih]

theorem envGet_none_of_ge (env : Env) (x : Nat) (h : env.length ≤ x) :
    envGet env x = none := by
  induction env generalizing x with
  | nil => rfl
  | cons y ys ih =>
    cases x with
    | zero => simp at h
    | succ k =>
      simp only [envGet]
      apply ih
      simp only [List.length_cons] at h
      omega

theorem envGet_envSet_same (env : Env) (x : Nat) (v : Option Nat) (hx : x < env.length) :
    envGet (envSet env x v) x = v := by
  induction env generalizing x with
  | nil => simp at hx
  | cons y ys ih =>
    cases x with
    | zero => rfl
    | succ k =>
      simp only [envSet, envGet]
      apply ih
      simp only [List.length_cons] at hx
      omega

theorem envGet_envSet_ne (env : Env) (x y : Nat) (v : Option Nat) (hne : y ≠ x) :
    envGet (envSet env x v) y = envGet env y := by
  induction env generalizing x y with
  | nil => rfl
  | cons z zs ih =>
    cases x with
    | zero =>
      cases y with
      | zero => exact absurd rfl hne
      | succ k => rfl
    | succ j =>
      cases y with
      | zero => rfl
      | succ k =>
        simp only [envSet, envGet]
        apply ih
        omega

theorem envGet_replicate_none (n x : Nat) :
    envGet (List.replicate n none) x = none := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    cases x with
    | zero => rfl
    | succ j => exact ih j

/-- Indicator `1` if `o = some p`, else `0`. -/
def optEq (o : Option Nat) (p : Nat) : Nat :=
  if o = some p then 1 else 0

@[simp]
theorem optEq_none (p : Nat) : optEq none p = 0 := rfl

@[simp]
theorem optEq_some_self (p : Nat) : optEq (some p) p = 1 := by
  simp [optEq]

theorem optEq_some_ne (p q : Nat) (hne : q ≠ p) : optEq (some q) p = 0 := by
  simp [optEq, hne]

/-- Number of root references to address `p` in `env`. -/
def rootRefs : Env → Nat → Nat
  | [], _ => 0
  | o :: xs, p => optEq o p + rootRefs xs p

theorem rootRefs_replicate_none (n : Nat) (p : Nat) :
    rootRefs (List.replicate n none) p = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate, rootRefs, ih]

theorem rootRefs_pos_of_envGet (env : Env) (x : Nat) (p : Nat)
    (h : envGet env x = some p) : 1 ≤ rootRefs env p := by
  induction env generalizing x with
  | nil => simp [envGet] at h
  | cons o os ih =>
    cases x with
    | zero =>
      simp [envGet] at h
      subst h
      simp [rootRefs]
    | succ k =>
      simp [envGet] at h
      have h1 := ih k h
      simp [rootRefs]
      omega

theorem rootRefs_zero_iff (env : Env) (p : Nat) :
    rootRefs env p = 0 ↔ ∀ x, envGet env x ≠ some p := by
  induction env with
  | nil =>
    constructor
    · intro _ x; simp [envGet]
    · intro _; rfl
  | cons o os ih =>
    constructor
    · intro h x
      simp only [rootRefs] at h
      have ho : optEq o p = 0 := by omega
      have hos : rootRefs os p = 0 := by omega
      cases x with
      | zero =>
        simp only [envGet]
        intro heq
        rw [heq] at ho
        simp at ho
      | succ k =>
        exact (ih.mp hos) k
    · intro h
      have h0 : o ≠ some p := h 0
      have ho : optEq o p = 0 := by simp [optEq, h0]
      have hos : rootRefs os p = 0 := ih.mpr (fun k => h (k + 1))
      simp [rootRefs, ho, hos]

theorem rootRefs_envSet (env : Env) (x : Nat) (v : Option Nat) (p : Nat)
    (hx : x < env.length) :
    rootRefs (envSet env x v) p + optEq (envGet env x) p =
      rootRefs env p + optEq v p := by
  induction env generalizing x with
  | nil => simp at hx
  | cons o os ih =>
    cases x with
    | zero =>
      simp [envSet, envGet, rootRefs]
      omega
    | succ k =>
      simp only [List.length_cons] at hx
      have hrec := ih k (by omega)
      simp only [envSet, envGet, rootRefs]
      omega

theorem rootRefs_eq_one_of_unique_slot (env : Env) (x : Nat) (p : Nat)
    (hget : envGet env x = some p)
    (huniq : ∀ y, y ≠ x → envGet env y ≠ some p) :
    rootRefs env p = 1 := by
  induction env generalizing x with
  | nil => simp [envGet] at hget
  | cons o os ih =>
    cases x with
    | zero =>
      simp [envGet] at hget
      subst hget
      have hos : rootRefs os p = 0 := by
        rw [rootRefs_zero_iff]
        intro k
        exact huniq (k + 1) (by omega)
      simp [rootRefs, hos]
    | succ k =>
      simp [envGet] at hget
      have h0 : o ≠ some p := huniq 0 (by omega)
      have ho : optEq o p = 0 := by simp [optEq, h0]
      have hos : rootRefs os p = 1 := ih k hget (fun y hy => huniq (y + 1) (by omega))
      simp [rootRefs, ho, hos]

theorem unique_slot_of_rootRefs_eq_one (env : Env) (x : Nat) (p : Nat)
    (hget : envGet env x = some p)
    (hrr : rootRefs env p = 1) :
    ∀ y, y ≠ x → envGet env y ≠ some p := by
  induction env generalizing x with
  | nil => simp [envGet] at hget
  | cons o os ih =>
    cases x with
    | zero =>
      simp [envGet] at hget
      subst hget
      simp [rootRefs] at hrr
      have hall := (rootRefs_zero_iff os p).mp hrr
      intro y hy
      cases y with
      | zero => exact absurd rfl hy
      | succ k => exact hall k
    | succ k =>
      simp [envGet] at hget
      have hos_pos : 1 ≤ rootRefs os p := rootRefs_pos_of_envGet os k p hget
      simp only [rootRefs] at hrr
      have ho_zero : optEq o p = 0 := by omega
      have hos_one : rootRefs os p = 1 := by omega
      have h0_ne : o ≠ some p := by
        intro heq
        rw [heq] at ho_zero
        simp at ho_zero
      intro y hy
      cases y with
      | zero => exact h0_ne
      | succ j => exact ih k hget hos_one j (by omega)

/-- Number of occurrences of address `p` in a pointer list. -/
def countPtr : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, p => (if x = p then 1 else 0) + countPtr xs p

theorem countPtr_zero_iff (xs : List Nat) (p : Nat) :
    countPtr xs p = 0 ↔ p ∉ xs := by
  induction xs with
  | nil => simp [countPtr]
  | cons y ys ih =>
    simp only [countPtr, List.mem_cons, not_or]
    constructor
    · intro h
      have hy : y ≠ p := by
        intro heq
        subst heq
        simp at h
      have hys : countPtr ys p = 0 := by
        simp [hy] at h
        exact h
      exact ⟨Ne.symm hy, ih.mp hys⟩
    · intro ⟨hne, hnotin⟩
      have hne' : y ≠ p := Ne.symm hne
      simp [hne', ih.mpr hnotin]

theorem countPtr_pos_of_mem (xs : List Nat) (p : Nat) (h : p ∈ xs) :
    1 ≤ countPtr xs p := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [countPtr]
    cases h with
    | head => simp
    | tail _ hmem =>
      have h1 := ih hmem
      omega

/-- Number of references to `p` held by heap cell `q`. -/
def cellRefs (h : Heap) (q p : Nat) : Nat :=
  match h q with
  | none => 0
  | some c => countPtr c.children p

/-- Total number of heap references to `p` from all cells `q < limit`. -/
def heapRefs (h : Heap) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, p => heapRefs h n p + cellRefs h n p

theorem heapRefs_empty (n : Nat) (p : Nat) :
    heapRefs (fun _ => none) n p = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [heapRefs, cellRefs, ih]

theorem heapRefs_congr (h₁ h₂ : Heap) (n : Nat) (p : Nat)
    (heq : ∀ q, q < n → cellRefs h₁ q p = cellRefs h₂ q p) :
    heapRefs h₁ n p = heapRefs h₂ n p := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [heapRefs]
    rw [ih (fun q hq => heq q (by omega)), heq k (by omega)]

theorem heapRefs_heapUpdate_same_children (h : Heap) (n q p : Nat) (c c' : Cell)
    (hq : h q = some c) (hch : c'.children = c.children) :
    heapRefs (heapUpdate h q (some c')) n p = heapRefs h n p := by
  apply heapRefs_congr
  intro r _
  by_cases hr : r = q
  · subst hr
    simp [cellRefs, heapUpdate, hq, hch]
  · simp [cellRefs, heapUpdate, hr]

theorem heapRefs_heapUpdate_ge (h : Heap) (n q p : Nat) (v : Option Cell)
    (hge : n ≤ q) :
    heapRefs (heapUpdate h q v) n p = heapRefs h n p := by
  apply heapRefs_congr
  intro r hr
  have hne : r ≠ q := by omega
  simp [cellRefs, heapUpdate, hne]

theorem cellRefs_le_heapRefs (h : Heap) (n q p : Nat) (hq : q < n) :
    cellRefs h q p ≤ heapRefs h n p := by
  induction n with
  | zero => exact absurd hq (Nat.not_lt_zero q)
  | succ k ih =>
    simp only [heapRefs]
    by_cases hqk : q = k
    · subst hqk; omega
    · have := ih (by omega); omega

/-- Every allocated cell address is strictly below `nextId`. -/
def HeapBounded (h : Heap) (nextId : Nat) : Prop :=
  ∀ q : Nat, nextId ≤ q → h q = none

/-- Acyclic value-heap (DAG) invariant: every child pointer points strictly to
    a lower-index cell. -/
def HeapDAG (h : Heap) : Prop :=
  ∀ q c ch, h q = some c → ch ∈ c.children → ch < q

/-- Exact Perceus reference-counting invariant at quiescent machine states:
    every live cell has `rc == rootRefs + heapRefs > 0`, and every unallocated
    or freed address has zero root and heap references. -/
def RcExact (s : State) : Prop :=
  ∀ p : Nat, match s.heap p with
    | none => rootRefs s.env p = 0 ∧ heapRefs s.heap s.nextId p = 0
    | some c => c.rc = rootRefs s.env p + heapRefs s.heap s.nextId p ∧ c.rc > 0

/-- Full well-formedness of a Perceus zero-aliasing machine state. -/
structure WellFormed (s : State) : Prop where
  bounded : HeapBounded s.heap s.nextId
  dag : HeapDAG s.heap
  rcExact : RcExact s

theorem State.empty_wellFormed (n : Nat) : WellFormed (State.empty n) where
  bounded := fun _ _ => rfl
  dag := fun _ _ _ h => by simp [State.empty] at h
  rcExact := fun p => by
    simp [State.empty, rootRefs_replicate_none, heapRefs_empty]

/-- If `WellFormed s` and `envGet s.env x = some p`, then `p` is live in `s.heap`
    with `p < s.nextId` and `c.rc ≥ 1`. -/
theorem wellFormed_envGet_live (s : State) (hwf : WellFormed s) (x : Nat) (p : Nat)
    (hget : envGet s.env x = some p) :
    ∃ c, s.heap p = some c ∧ p < s.nextId ∧ 1 ≤ c.rc := by
  have hrr : 1 ≤ rootRefs s.env p := rootRefs_pos_of_envGet s.env x p hget
  have hrc := hwf.rcExact p
  cases hp : s.heap p with
  | none =>
    rw [hp] at hrc
    omega
  | some c =>
    rw [hp] at hrc
    have hlt : p < s.nextId := by
      rcases Nat.lt_or_ge p s.nextId with hlt | hge
      · exact hlt
      · have hnone := hwf.bounded p hge
        rw [hnone] at hp
        cases hp
    exact ⟨c, rfl, hlt, hrc.2⟩

/-- Acyclic DAG property: no cell can point to itself. -/
theorem dag_no_self_loop (h : Heap) (hdag : HeapDAG h) (q : Nat) (c : Cell)
    (hq : h q = some c) : q ∉ c.children := by
  intro hmem
  exact Nat.lt_irrefl q (hdag q c q hq hmem)

/-- Zed's Zero-Value-Aliasing Invariant ("No Current Value of a Mutable Place"):
    variable `x` holds the unique live root reference to heap cell `p`, no other
    variable `y ≠ x` binds `p`, and no live heap cell holds a child pointer to `p`. -/
structure NoMutablePlaceAlias (s : State) (x : VarId) (p : Addr) : Prop where
  boundAt : envGet s.env x = some p
  noOtherRoot : ∀ y, y ≠ x → envGet s.env y ≠ some p
  noHeapAlias : heapRefs s.heap s.nextId p = 0

/-- Core Bridge Theorem (Soundness of Zero-Value-Aliasing):
    Under a well-formed Perceus heap, if mutable place `x` satisfies
    `NoMutablePlaceAlias s x p`, then cell `p` is live and has exact runtime
    reference count `rc == 1`. -/
theorem noMutablePlaceAlias_implies_rc_eq_one (s : State) (hwf : WellFormed s)
    (x : VarId) (p : Addr) (hno : NoMutablePlaceAlias s x p) :
    ∃ c, s.heap p = some c ∧ c.rc = 1 := by
  have hrr : rootRefs s.env p = 1 :=
    rootRefs_eq_one_of_unique_slot s.env x p hno.boundAt hno.noOtherRoot
  have hrc := hwf.rcExact p
  cases hp : s.heap p with
  | none =>
    rw [hp] at hrc
    omega
  | some c =>
    rw [hp] at hrc
    exact ⟨c, rfl, by rw [hrc.1, hrr, hno.noHeapAlias]⟩

/-- Converse Bridge Theorem:
    Under a well-formed Perceus heap, if variable `x` points to live cell `p`
    with runtime `rc == 1`, then `NoMutablePlaceAlias s x p` holds. -/
theorem rc_eq_one_implies_noMutablePlaceAlias (s : State) (hwf : WellFormed s)
    (x : VarId) (p : Addr) (c : Cell)
    (hget : envGet s.env x = some p) (hp : s.heap p = some c) (hrc1 : c.rc = 1) :
    NoMutablePlaceAlias s x p := by
  have hrr_pos : 1 ≤ rootRefs s.env p := rootRefs_pos_of_envGet s.env x p hget
  have hrc := hwf.rcExact p
  rw [hp] at hrc
  have hrr : rootRefs s.env p = 1 := by omega
  have hhr : heapRefs s.heap s.nextId p = 0 := by omega
  exact
    { boundAt := hget
    , noOtherRoot := unique_slot_of_rootRefs_eq_one s.env x p hget hrr
    , noHeapAlias := hhr }

/-- Exact Bidirectional Characterization of Zed's Zero-Value-Aliasing Invariant:
    For any well-formed state `s` with `envGet s.env x = some p`,
    `NoMutablePlaceAlias s x p ↔ (∃ c, s.heap p = some c ∧ c.rc = 1)`. -/
theorem noMutablePlaceAlias_iff_rc_eq_one (s : State) (hwf : WellFormed s)
    (x : VarId) (p : Addr) (hget : envGet s.env x = some p) :
    NoMutablePlaceAlias s x p ↔ (∃ c, s.heap p = some c ∧ c.rc = 1) := by
  constructor
  · exact noMutablePlaceAlias_implies_rc_eq_one s hwf x p
  · rintro ⟨c, hp, hrc1⟩
    exact rc_eq_one_implies_noMutablePlaceAlias s hwf x p c hget hp hrc1

/-- A list of mutable generation places is disjoint and alias-free when every
    listed variable satisfies `NoMutablePlaceAlias` with its bound address. -/
def GenPlaceDisjoint (s : State) (places : List VarId) : Prop :=
  ∀ x, x ∈ places → ∃ p, NoMutablePlaceAlias s x p

theorem genPlaceDisjoint_pairwise_ne (s : State) (places : List VarId)
    (hdisj : GenPlaceDisjoint s places)
    (x y : VarId) (px py : Addr)
    (hx : x ∈ places) (hne : x ≠ y)
    (hgetx : envGet s.env x = some px) (hgety : envGet s.env y = some py) :
    px ≠ py := by
  obtain ⟨p, hno⟩ := hdisj x hx
  have hpx : p = px := by
    have := hno.boundAt
    rw [hgetx] at this
    exact Option.some.inj this.symm
  subst hpx
  intro heq
  subst heq
  exact hno.noOtherRoot y (Ne.symm hne) hgety

/-! ============================================================================
    Part 2: Static Uniqueness Lattice (`StaticCard`), Abstract Environment
            (`CardEnv`), and Conservative Demotion Soundness
    ============================================================================ -/

/-- Static ownership cardinality lattice mirroring `zed/selfhost/zir/memory_plan.zed`. -/
inductive StaticCard where
  | scalar
  | borrowed
  | unique
  | knownShared
  | dynamic
  deriving DecidableEq, Repr

/-- Lattice join on `StaticCard`. -/
def StaticCard.join : StaticCard → StaticCard → StaticCard
  | .scalar, .scalar => .scalar
  | .borrowed, .borrowed => .borrowed
  | .unique, .unique => .unique
  | .knownShared, .knownShared => .knownShared
  | _, _ => .dynamic

@[simp]
theorem StaticCard.join_idemp (a : StaticCard) : a.join a = a := by
  cases a <;> rfl

theorem StaticCard.join_comm (a b : StaticCard) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem StaticCard.join_assoc (a b c : StaticCard) :
    (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem StaticCard.join_unique_iff (a b : StaticCard) :
    a.join b = .unique ↔ a = .unique ∧ b = .unique := by
  cases a <;> cases b <;> simp [StaticCard.join]

/-- Conservative cardinality demotion check mirroring
    `zed/selfhost/verify/memory_plan_check.zed::card_is_sound_demotion`. -/
def StaticCard.isSoundDemotion (claimed proved : StaticCard) : Bool :=
  if claimed == proved then true
  else match claimed with
    | .dynamic => match proved with | .scalar => false | _ => true
    | _ => false

theorem StaticCard.isSoundDemotion_refl (a : StaticCard) :
    StaticCard.isSoundDemotion a a = true := by
  cases a <;> rfl

theorem StaticCard.isSoundDemotion_trans (a b c : StaticCard)
    (hab : StaticCard.isSoundDemotion a b = true)
    (hbc : StaticCard.isSoundDemotion b c = true) :
    StaticCard.isSoundDemotion a c = true := by
  cases a <;> cases b <;> cases c <;> simp [StaticCard.isSoundDemotion] at hab hbc ⊢

theorem StaticCard.isSoundDemotion_unique_only_from_unique (proved : StaticCard)
    (h : StaticCard.isSoundDemotion .unique proved = true) :
    proved = .unique := by
  cases proved <;> simp [StaticCard.isSoundDemotion] at h ⊢

/-- Abstract cardinality environment mapping each `VarId` to its `StaticCard`. -/
abbrev CardEnv := List StaticCard

/-- Initial abstract environment with `n` unoccupied `.scalar` slots. -/
def CardEnv.empty (n : Nat) : CardEnv :=
  List.replicate n .scalar

/-- Look up variable `x` in `CardEnv` (out-of-bounds defaults to `.scalar`). -/
def cardGet : CardEnv → Nat → StaticCard
  | [], _ => .scalar
  | c :: _, 0 => c
  | _ :: cs, n + 1 => cardGet cs n

/-- Update variable `x` in `CardEnv`. -/
def cardSet : CardEnv → Nat → StaticCard → CardEnv
  | [], _, _ => []
  | _ :: cs, 0, c => c :: cs
  | d :: cs, n + 1, c => d :: cardSet cs n c

@[simp]
theorem cardSet_length (Γ : CardEnv) (x : Nat) (c : StaticCard) :
    (cardSet Γ x c).length = Γ.length := by
  induction Γ generalizing x with
  | nil => rfl
  | cons d ds ih =>
    cases x with
    | zero => rfl
    | succ k => simp [cardSet, ih]

theorem cardGet_cardSet_same (Γ : CardEnv) (x : Nat) (c : StaticCard)
    (hx : x < Γ.length) :
    cardGet (cardSet Γ x c) x = c := by
  induction Γ generalizing x with
  | nil => simp at hx
  | cons d ds ih =>
    cases x with
    | zero => rfl
    | succ k =>
      simp only [cardSet, cardGet]
      apply ih
      simp only [List.length_cons] at hx
      omega

theorem cardGet_cardSet_ne (Γ : CardEnv) (x y : Nat) (c : StaticCard) (hne : y ≠ x) :
    cardGet (cardSet Γ x c) y = cardGet Γ y := by
  induction Γ generalizing x y with
  | nil => rfl
  | cons d ds ih =>
    cases x with
    | zero =>
      cases y with
      | zero => exact absurd rfl hne
      | succ k => rfl
    | succ j =>
      cases y with
      | zero => rfl
      | succ k =>
        simp only [cardSet, cardGet]
        apply ih
        omega

theorem cardGet_empty (n x : Nat) :
    cardGet (CardEnv.empty n) x = .scalar := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    cases x with
    | zero => rfl
    | succ j => exact ih j

/-- Pointwise soundness of a single `StaticCard` against a concrete state `s` and slot `x`. -/
def CardSlotSound (s : State) (x : VarId) : StaticCard → Prop
  | .scalar => envGet s.env x = none
  | .unique => ∃ p, NoMutablePlaceAlias s x p
  | .knownShared => ∃ p c, envGet s.env x = some p ∧ s.heap p = some c ∧ 2 ≤ c.rc
  | .borrowed => ∃ p c, envGet s.env x = some p ∧ s.heap p = some c ∧ 1 ≤ c.rc
  | .dynamic => ∃ p c, envGet s.env x = some p ∧ s.heap p = some c ∧ 1 ≤ c.rc

/-- Full abstract environment soundness. -/
structure CardEnvSound (s : State) (Γ : CardEnv) : Prop where
  lenEq : s.env.length = Γ.length
  slotSound : ∀ x, CardSlotSound s x (cardGet Γ x)

theorem CardEnvSound.empty (n : Nat) : CardEnvSound (State.empty n) (CardEnv.empty n) where
  lenEq := by simp [State.empty, CardEnv.empty]
  slotSound := fun x => by
    rw [cardGet_empty]
    exact envGet_replicate_none n x

theorem cardEnvSound_unique_implies_rc_one (s : State) (Γ : CardEnv)
    (hwf : WellFormed s) (hs : CardEnvSound s Γ) (x : VarId)
    (huniq : cardGet Γ x = .unique) :
    ∃ p c, envGet s.env x = some p ∧ s.heap p = some c ∧ c.rc = 1 ∧ NoMutablePlaceAlias s x p := by
  have hslot := hs.slotSound x
  rw [huniq] at hslot
  obtain ⟨p, hno⟩ := hslot
  obtain ⟨c, hp, hrc1⟩ := noMutablePlaceAlias_implies_rc_eq_one s hwf x p hno
  exact ⟨p, c, hno.boundAt, hp, hrc1, hno⟩

theorem cardEnvSound_nonScalar_implies_live (s : State) (Γ : CardEnv)
    (hwf : WellFormed s) (hs : CardEnvSound s Γ) (x : VarId)
    (hne : cardGet Γ x ≠ .scalar) :
    ∃ p c, envGet s.env x = some p ∧ s.heap p = some c ∧ p < s.nextId ∧ 1 ≤ c.rc := by
  have hslot := hs.slotSound x
  cases hc : cardGet Γ x with
  | scalar => exact absurd hc hne
  | unique =>
    rw [hc] at hslot
    obtain ⟨p, hno⟩ := hslot
    obtain ⟨c, hp, hlt, hrc⟩ := wellFormed_envGet_live s hwf x p hno.boundAt
    exact ⟨p, c, hno.boundAt, hp, hlt, hrc⟩
  | knownShared =>
    rw [hc] at hslot
    obtain ⟨p, c, hget, hp, hrc⟩ := hslot
    obtain ⟨c', hp', hlt, _⟩ := wellFormed_envGet_live s hwf x p hget
    rw [hp] at hp'; cases hp'
    exact ⟨p, c, hget, hp, hlt, by omega⟩
  | borrowed =>
    rw [hc] at hslot
    obtain ⟨p, c, hget, hp, hrc⟩ := hslot
    obtain ⟨c', hp', hlt, _⟩ := wellFormed_envGet_live s hwf x p hget
    rw [hp] at hp'; cases hp'
    exact ⟨p, c, hget, hp, hlt, hrc⟩
  | dynamic =>
    rw [hc] at hslot
    obtain ⟨p, c, hget, hp, hrc⟩ := hslot
    obtain ⟨c', hp', hlt, _⟩ := wellFormed_envGet_live s hwf x p hget
    rw [hp] at hp'; cases hp'
    exact ⟨p, c, hget, hp, hlt, hrc⟩

theorem cardSlotSound_of_demotion (s : State) (hwf : WellFormed s) (x : VarId)
    (claimed proved : StaticCard)
    (hdem : StaticCard.isSoundDemotion claimed proved = true)
    (hproved : CardSlotSound s x proved) :
    CardSlotSound s x claimed := by
  cases claimed <;> cases proved <;> simp [StaticCard.isSoundDemotion] at hdem
  · exact hproved
  · exact hproved
  · exact hproved
  · exact hproved
  · exact hproved
  · obtain ⟨p, hno⟩ := hproved
    obtain ⟨c, hp, hrc1⟩ := noMutablePlaceAlias_implies_rc_eq_one s hwf x p hno
    exact ⟨p, c, hno.boundAt, hp, by omega⟩
  · obtain ⟨p, c, hget, hp, hrc2⟩ := hproved
    exact ⟨p, c, hget, hp, by omega⟩
  · exact hproved

def CardEnvDemotion (claimed proved : CardEnv) : Prop :=
  claimed.length = proved.length ∧
  ∀ x, StaticCard.isSoundDemotion (cardGet claimed x) (cardGet proved x) = true

theorem cardEnvSound_of_demotion (s : State) (hwf : WellFormed s)
    (claimed proved : CardEnv)
    (hdem : CardEnvDemotion claimed proved)
    (hproved : CardEnvSound s proved) :
    CardEnvSound s claimed where
  lenEq := hproved.lenEq.trans hdem.1.symm
  slotSound := fun x =>
    cardSlotSound_of_demotion s hwf x (cardGet claimed x) (cardGet proved x)
      (hdem.2 x) (hproved.slotSound x)

/-! ============================================================================
    Part 3: Perceus Reuse IR (`ReuseMode`, `Instr`, `Prog`) & Operational Semantics
    ============================================================================ -/

/-- Codegen lowering mode for a Perceus mutating / consuming operation. -/
inductive ReuseMode where
  | dynCheck
  | staticDirect
  deriving DecidableEq, Repr

/-- Perceus zero-aliasing reuse IR. -/
inductive Instr where
  | alloc (dst : VarId) (tag : Nat) (initVal : Int)
  | allocWithChild (dst child : VarId) (tag : Nat) (initVal : Int)
  | genOverwrite (x : VarId) (delta : Int) (mode : ReuseMode)
  | linearConsume (src dst : VarId) (delta : Int) (mode : ReuseMode)
  | dup (src dst : VarId)
  | dropShared (x : VarId)
  | genLoop (iters : Nat) (x : VarId) (delta : Int) (mode : ReuseMode)
  deriving DecidableEq, Repr

abbrev Prog := List Instr

/-- Increment the reference count of cell `p` by 1 if live. -/
def incCellRc (h : Heap) (p : Nat) : Heap :=
  match h p with
  | none => h
  | some c => heapUpdate h p (some { c with rc := c.rc + 1 })

/-- Increment the reference counts of every child pointer in `cs` (with multiplicity). -/
def incChildren (h : Heap) : List Nat → Heap
  | [] => h
  | ch :: rest => incChildren (incCellRc h ch) rest

theorem incCellRc_spec (h : Heap) (q p : Nat) :
    incCellRc h q p =
      match h p with
      | none => none
      | some c => some { c with rc := c.rc + (if q = p then 1 else 0) } := by
  unfold incCellRc
  by_cases hqp : q = p
  · subst hqp
    cases hq : h q with
    | none => simp [hq]
    | some c => simp
  · have hpq : p ≠ q := fun heq => hqp heq.symm
    cases hq : h q with
    | none =>
      cases hp : h p with
      | none => simp [hp]
      | some c => simp [hp, hqp]
    | some cq =>
      cases hp : h p with
      | none => simp [hp, hpq]
      | some cp => simp [hp, hpq, hqp]

theorem incChildren_spec (h : Heap) (cs : List Nat) (p : Nat) :
    incChildren h cs p =
      match h p with
      | none => none
      | some c => some { c with rc := c.rc + countPtr cs p } := by
  induction cs generalizing h with
  | nil =>
    simp only [incChildren, countPtr]
    cases h p with
    | none => rfl
    | some c => simp
  | cons ch rest ih =>
    simp only [incChildren, countPtr]
    rw [ih (incCellRc h ch), incCellRc_spec h ch p]
    cases hp : h p with
    | none => rfl
    | some c =>
      simp only []
      congr 1
      have hadd : c.rc + (if ch = p then 1 else 0) + countPtr rest p =
          c.rc + ((if ch = p then 1 else 0) + countPtr rest p) := by omega
      simp [hadd]

theorem incChildren_bounded (h : Heap) (nextId : Nat) (cs : List Nat)
    (hb : HeapBounded h nextId) :
    HeapBounded (incChildren h cs) nextId := by
  intro q hq
  rw [incChildren_spec, hb q hq]

theorem incChildren_dag (h : Heap) (cs : List Nat) (hdag : HeapDAG h) :
    HeapDAG (incChildren h cs) := by
  intro q c ch hq hmem
  rw [incChildren_spec] at hq
  cases hq0 : h q with
  | none => rw [hq0] at hq; cases hq
  | some c0 =>
    rw [hq0] at hq; cases hq
    exact hdag q c0 ch hq0 hmem

theorem incChildren_heapRefs (h : Heap) (n : Nat) (cs : List Nat) (p : Nat) :
    heapRefs (incChildren h cs) n p = heapRefs h n p := by
  apply heapRefs_congr
  intro q _
  simp only [cellRefs, incChildren_spec]
  cases h q with
  | none => rfl
  | some c => rfl

/-- In-place generation overwrite helper on cell `p`. -/
def overwriteInPlace (s : State) (p : Nat) (c : Cell) (delta : Int) (checksDelta : Nat) : State :=
  let c' : Cell := { c with gen := c.gen + 1, payload := c.payload + delta }
  { s with
    heap := heapUpdate s.heap p (some c')
  , cowBranchChecks := s.cowBranchChecks + checksDelta
  , inPlaceReuses := s.inPlaceReuses + 1 }

/-- Copy-on-write clone helper for `genOverwrite` when `c.rc > 1`. -/
def overwriteCowClone (s : State) (x : VarId) (p : Nat) (c : Cell) (delta : Int) : State :=
  let hDec := heapUpdate s.heap p (some { c with rc := c.rc - 1 })
  let hInc := incChildren hDec c.children
  let fresh : Cell :=
    { rc := 1, gen := c.gen + 1, payload := c.payload + delta, children := c.children, tag := c.tag }
  { s with
    heap := heapUpdate hInc s.nextId (some fresh)
  , env := envSet s.env x (some s.nextId)
  , nextId := s.nextId + 1
  , cowBranchChecks := s.cowBranchChecks + 1
  , cowClones := s.cowClones + 1
  , heapAllocs := s.heapAllocs + 1 }

/-- Execute one `genOverwrite` step on variable `x`. -/
def stepGenOverwrite (s : State) (x : VarId) (delta : Int) (mode : ReuseMode) : Option State :=
  if x < s.env.length then
    match envGet s.env x with
    | none => none
    | some p =>
      match s.heap p with
      | none => none
      | some c =>
        match mode with
        | .staticDirect => some (overwriteInPlace s p c delta 0)
        | .dynCheck =>
          if c.rc == 1 then
            some (overwriteInPlace s p c delta 1)
          else if c.rc > 1 then
            some (overwriteCowClone s x p c delta)
          else
            none
  else none

/-- Execute one `linearConsume` step transferring `src` to `dst`. -/
def stepLinearConsume (s : State) (src dst : VarId) (delta : Int) (mode : ReuseMode) : Option State :=
  if src ≠ dst ∧ src < s.env.length ∧ dst < s.env.length then
    match envGet s.env src, envGet s.env dst with
    | some p, none =>
      match s.heap p with
      | none => none
      | some c =>
        match mode with
        | .staticDirect =>
          let c' : Cell := { c with gen := c.gen + 1, payload := c.payload + delta }
          let env' := envSet (envSet s.env src none) dst (some p)
          some
            { s with
              heap := heapUpdate s.heap p (some c')
            , env := env'
            , inPlaceReuses := s.inPlaceReuses + 1 }
        | .dynCheck =>
          if c.rc == 1 then
            let c' : Cell := { c with gen := c.gen + 1, payload := c.payload + delta }
            let env' := envSet (envSet s.env src none) dst (some p)
            some
              { s with
                heap := heapUpdate s.heap p (some c')
              , env := env'
              , cowBranchChecks := s.cowBranchChecks + 1
              , inPlaceReuses := s.inPlaceReuses + 1 }
          else if c.rc > 1 then
            let hDec := heapUpdate s.heap p (some { c with rc := c.rc - 1 })
            let hInc := incChildren hDec c.children
            let fresh : Cell :=
              { rc := 1, gen := c.gen + 1, payload := c.payload + delta
              , children := c.children, tag := c.tag }
            let env' := envSet (envSet s.env src none) dst (some s.nextId)
            some
              { s with
                heap := heapUpdate hInc s.nextId (some fresh)
              , env := env'
              , nextId := s.nextId + 1
              , cowBranchChecks := s.cowBranchChecks + 1
              , cowClones := s.cowClones + 1
              , heapAllocs := s.heapAllocs + 1 }
          else
            none
    | _, _ => none
  else none

/-- Execute `iters` sequential generation overwrites on variable `x`. -/
def stepGenLoop : Nat → State → VarId → Int → ReuseMode → Option State
  | 0, s, _, _, _ => some s
  | k + 1, s, x, delta, mode =>
    match stepGenOverwrite s x delta mode with
    | none => none
    | some s' => stepGenLoop k s' x delta mode

/-- Single-instruction operational semantics of `Instr`. -/
def step (s : State) : Instr → Option State
  | .alloc dst tag initVal =>
    if dst < s.env.length then
      match envGet s.env dst with
      | some _ => none
      | none =>
        let fresh : Cell := { rc := 1, gen := 0, payload := initVal, children := [], tag := tag }
        some
          { s with
            heap := heapUpdate s.heap s.nextId (some fresh)
          , env := envSet s.env dst (some s.nextId)
          , nextId := s.nextId + 1
          , heapAllocs := s.heapAllocs + 1 }
    else none
  | .allocWithChild dst child tag initVal =>
    if dst ≠ child ∧ dst < s.env.length ∧ child < s.env.length then
      match envGet s.env dst, envGet s.env child with
      | none, some cp =>
        match s.heap cp with
        | none => none
        | some cc =>
          let hInc := heapUpdate s.heap cp (some { cc with rc := cc.rc + 1 })
          let fresh : Cell := { rc := 1, gen := 0, payload := initVal, children := [cp], tag := tag }
          some
            { s with
              heap := heapUpdate hInc s.nextId (some fresh)
            , env := envSet s.env dst (some s.nextId)
            , nextId := s.nextId + 1
            , heapAllocs := s.heapAllocs + 1 }
      | _, _ => none
    else none
  | .genOverwrite x delta mode => stepGenOverwrite s x delta mode
  | .linearConsume src dst delta mode => stepLinearConsume s src dst delta mode
  | .dup src dst =>
    if src ≠ dst ∧ src < s.env.length ∧ dst < s.env.length then
      match envGet s.env src, envGet s.env dst with
      | some p, none =>
        match s.heap p with
        | none => none
        | some c =>
          some
            { s with
              heap := heapUpdate s.heap p (some { c with rc := c.rc + 1 })
            , env := envSet s.env dst (some p) }
      | _, _ => none
    else none
  | .dropShared x =>
    if x < s.env.length then
      match envGet s.env x with
      | none => none
      | some p =>
        match s.heap p with
        | none => none
        | some c =>
          if 2 ≤ c.rc then
            some
              { s with
                heap := heapUpdate s.heap p (some { c with rc := c.rc - 1 })
              , env := envSet s.env x none }
          else none
    else none
  | .genLoop iters x delta mode => stepGenLoop iters s x delta mode

/-- Multi-step execution of a program `Prog`. -/
def exec : State → Prog → Option State
  | s, [] => some s
  | s, i :: rest =>
    match step s i with
    | none => none
    | some s' => exec s' rest

theorem exec_append (s : State) (p₁ p₂ : Prog) :
    exec s (p₁ ++ p₂) =
      match exec s p₁ with
      | none => none
      | some s' => exec s' p₂ := by
  induction p₁ generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, exec]
    cases step s i with
    | none => rfl
    | some s' => exact ih s'

/-- Observable & heap state equivalence (bit-identical heap, env, nextId, clones,
    reuses, allocs, differing at most in elided `cowBranchChecks`). -/
structure StateEquiv (s₁ s₂ : State) : Prop where
  heapEq : s₁.heap = s₂.heap
  envEq : s₁.env = s₂.env
  nextIdEq : s₁.nextId = s₂.nextId
  clonesEq : s₁.cowClones = s₂.cowClones
  reusesEq : s₁.inPlaceReuses = s₂.inPlaceReuses
  allocsEq : s₁.heapAllocs = s₂.heapAllocs

theorem StateEquiv.refl (s : State) : StateEquiv s s where
  heapEq := rfl; envEq := rfl; nextIdEq := rfl
  clonesEq := rfl; reusesEq := rfl; allocsEq := rfl

theorem StateEquiv.symm {s₁ s₂ : State} (h : StateEquiv s₁ s₂) : StateEquiv s₂ s₁ where
  heapEq := h.heapEq.symm; envEq := h.envEq.symm; nextIdEq := h.nextIdEq.symm
  clonesEq := h.clonesEq.symm; reusesEq := h.reusesEq.symm; allocsEq := h.allocsEq.symm

theorem StateEquiv.trans {s₁ s₂ s₃ : State}
    (h₁ : StateEquiv s₁ s₂) (h₂ : StateEquiv s₂ s₃) : StateEquiv s₁ s₃ where
  heapEq := h₁.heapEq.trans h₂.heapEq; envEq := h₁.envEq.trans h₂.envEq
  nextIdEq := h₁.nextIdEq.trans h₂.nextIdEq; clonesEq := h₁.clonesEq.trans h₂.clonesEq
  reusesEq := h₁.reusesEq.trans h₂.reusesEq; allocsEq := h₁.allocsEq.trans h₂.allocsEq

theorem stateEquiv_preserves_wellFormed {s₁ s₂ : State}
    (heq : StateEquiv s₁ s₂) (hwf : WellFormed s₁) : WellFormed s₂ where
  bounded := by rw [← heq.heapEq, ← heq.nextIdEq]; exact hwf.bounded
  dag := by rw [← heq.heapEq]; exact hwf.dag
  rcExact := by intro p; rw [← heq.heapEq, ← heq.envEq, ← heq.nextIdEq]; exact hwf.rcExact p

theorem stateEquiv_preserves_noMutablePlaceAlias {s₁ s₂ : State}
    (heq : StateEquiv s₁ s₂) {x : VarId} {p : Addr}
    (hno : NoMutablePlaceAlias s₁ x p) : NoMutablePlaceAlias s₂ x p where
  boundAt := by rw [← heq.envEq]; exact hno.boundAt
  noOtherRoot := by rw [← heq.envEq]; exact hno.noOtherRoot
  noHeapAlias := by rw [← heq.heapEq, ← heq.nextIdEq]; exact hno.noHeapAlias

theorem stateEquiv_preserves_cardEnvSound {s₁ s₂ : State} {Γ : CardEnv}
    (heq : StateEquiv s₁ s₂) (hs : CardEnvSound s₁ Γ) : CardEnvSound s₂ Γ where
  lenEq := by rw [← heq.envEq]; exact hs.lenEq
  slotSound := fun x => by
    have h := hs.slotSound x
    cases hc : cardGet Γ x with
    | scalar => rw [hc] at h; rw [CardSlotSound, ← heq.envEq]; exact h
    | unique =>
      rw [hc] at h; obtain ⟨p, hno⟩ := h
      exact ⟨p, stateEquiv_preserves_noMutablePlaceAlias heq hno⟩
    | knownShared => rw [hc] at h; rw [CardSlotSound, ← heq.envEq, ← heq.heapEq]; exact h
    | borrowed => rw [hc] at h; rw [CardSlotSound, ← heq.envEq, ← heq.heapEq]; exact h
    | dynamic => rw [hc] at h; rw [CardSlotSound, ← heq.envEq, ← heq.heapEq]; exact h

/-! ============================================================================
    Part 4: Static Uniqueness Analyzer (`analyzeInstr`, `analyzeProg`),
            Static Reuse Rewriter (`elideRcChecks`), and Certificate Verifier
    ============================================================================ -/

/-- Conservatively demotes every `.knownShared` slot in `Γ` to `.dynamic`,
    leaving `.scalar`, `.unique`, `.borrowed`, and `.dynamic` intact. -/
def demoteShared (Γ : CardEnv) : CardEnv :=
  Γ.map (fun c => if c == .knownShared then .dynamic else c)

@[simp]
theorem demoteShared_length (Γ : CardEnv) : (demoteShared Γ).length = Γ.length := by
  simp [demoteShared]

theorem cardGet_demoteShared (Γ : CardEnv) (x : Nat) :
    cardGet (demoteShared Γ) x =
      if cardGet Γ x == .knownShared then .dynamic else cardGet Γ x := by
  induction Γ generalizing x with
  | nil => rfl
  | cons c cs ih =>
    cases x with
    | zero => rfl
    | succ k => exact ih k

/-- Fail-closed abstract transfer function for a single instruction. -/
def analyzeInstr (Γ : CardEnv) : Instr → Option CardEnv
  | .alloc dst _ _ =>
    if dst < Γ.length && cardGet Γ dst == .scalar then
      some (cardSet Γ dst .unique)
    else none
  | .allocWithChild dst child _ _ =>
    if dst != child && dst < Γ.length && child < Γ.length &&
       cardGet Γ dst == .scalar && cardGet Γ child != .scalar then
      some (cardSet (cardSet Γ child .knownShared) dst .unique)
    else none
  | .genOverwrite x _ mode =>
    if x < Γ.length && cardGet Γ x != .scalar then
      match mode with
      | .dynCheck =>
        if cardGet Γ x == .unique then some (cardSet Γ x .unique)
        else some (cardSet (demoteShared Γ) x .unique)
      | .staticDirect =>
        if cardGet Γ x == .unique then some (cardSet Γ x .unique)
        else none
    else none
  | .linearConsume src dst _ mode =>
    if src != dst && src < Γ.length && dst < Γ.length &&
       cardGet Γ src != .scalar && cardGet Γ dst == .scalar then
      match mode with
      | .dynCheck =>
        if cardGet Γ src == .unique then
          some (cardSet (cardSet Γ src .scalar) dst .unique)
        else
          some (cardSet (cardSet (demoteShared Γ) src .scalar) dst .unique)
      | .staticDirect =>
        if cardGet Γ src == .unique then
          some (cardSet (cardSet Γ src .scalar) dst .unique)
        else none
    else none
  | .dup src dst =>
    if src != dst && src < Γ.length && dst < Γ.length &&
       cardGet Γ src != .scalar && cardGet Γ dst == .scalar then
      some (cardSet (cardSet Γ src .knownShared) dst .knownShared)
    else none
  | .dropShared x =>
    if x < Γ.length && cardGet Γ x == .knownShared then
      some (cardSet (demoteShared Γ) x .scalar)
    else none
  | .genLoop iters x _ mode =>
    if x < Γ.length && cardGet Γ x != .scalar then
      match mode with
      | .dynCheck =>
        match iters with
        | 0 => some Γ
        | _ + 1 =>
          if cardGet Γ x == .unique then some (cardSet Γ x .unique)
          else some (cardSet (demoteShared Γ) x .unique)
      | .staticDirect =>
        if cardGet Γ x == .unique then some Γ
        else none
    else none

/-- Sequential static uniqueness analysis over a program `Prog`. -/
def analyzeProg : CardEnv → Prog → Option CardEnv
  | Γ, [] => some Γ
  | Γ, i :: rest =>
    match analyzeInstr Γ i with
    | none => none
    | some Γ' => analyzeProg Γ' rest

/-- Single-instruction static reuse rewriter: promotes `.dynCheck` to `.staticDirect`
    whenever the target slot is statically proven `.unique` in `Γ`. -/
def elideInstr (Γ : CardEnv) : Instr → Instr
  | .genOverwrite x delta .dynCheck =>
    if cardGet Γ x == .unique then .genOverwrite x delta .staticDirect
    else .genOverwrite x delta .dynCheck
  | .linearConsume src dst delta .dynCheck =>
    if cardGet Γ src == .unique then .linearConsume src dst delta .staticDirect
    else .linearConsume src dst delta .dynCheck
  | .genLoop iters x delta .dynCheck =>
    if cardGet Γ x == .unique then .genLoop iters x delta .staticDirect
    else .genLoop iters x delta .dynCheck
  | i => i

/-- Program-wide static reuse pass (`UMP-1B` `rc == 1` branch elision). -/
def elideRcChecks : CardEnv → Prog → Prog
  | _, [] => []
  | Γ, i :: rest =>
    let i' := elideInstr Γ i
    match analyzeInstr Γ i with
    | none => i :: rest
    | some Γ' => i' :: elideRcChecks Γ' rest

/-- Count how many `.staticDirect` elided sites appear in a program. -/
def countStaticDirectSites : Prog → Nat
  | [] => 0
  | .genOverwrite _ _ .staticDirect :: rest => 1 + countStaticDirectSites rest
  | .linearConsume _ _ _ .staticDirect :: rest => 1 + countStaticDirectSites rest
  | .genLoop _ _ _ .staticDirect :: rest => 1 + countStaticDirectSites rest
  | _ :: rest => countStaticDirectSites rest

/-- Lightweight static memory plan certificate. -/
structure PlanCert where
  initClaimed : CardEnv
  prog : Prog
  deriving DecidableEq, Repr

/-- Decidable check that `claimed` is a pointwise conservative demotion of `proved`. -/
def checkCardEnvDemotion (claimed proved : CardEnv) : Bool :=
  claimed.length == proved.length &&
  (List.zip claimed proved).all (fun p => StaticCard.isSoundDemotion p.1 p.2)

/-- Tiny-TCB certificate verifier. -/
def verifyPlanCert (provedInit : CardEnv) (cert : PlanCert) : Bool :=
  checkCardEnvDemotion cert.initClaimed provedInit &&
  (analyzeProg cert.initClaimed cert.prog).isSome


/-! ============================================================================
    Part 5: Soundness, Preservation, Progress, Generation-Loop & Linear-Chain
            Elimination Theorems, and Certificate Verifier Soundness
    ============================================================================ -/

theorem noMutablePlaceAlias_not_in_children (s : State) (y : VarId) (py q : Nat) (c : Cell)
    (hno : NoMutablePlaceAlias s y py) (hq_lt : q < s.nextId) (hq : s.heap q = some c) :
    py ∉ c.children := by
  intro hmem
  have hcp : 1 ≤ countPtr c.children py := countPtr_pos_of_mem c.children py hmem
  have hcr : cellRefs s.heap q py = countPtr c.children py := by simp [cellRefs, hq]
  have hle : cellRefs s.heap q py ≤ heapRefs s.heap s.nextId py :=
    cellRefs_le_heapRefs s.heap s.nextId q py hq_lt
  have hzero := hno.noHeapAlias
  omega

theorem overwriteInPlace_wellFormed (s : State) (hwf : WellFormed s)
    (p : Nat) (c : Cell) (delta : Int) (checksDelta : Nat)
    (hp : s.heap p = some c) :
    WellFormed (overwriteInPlace s p c delta checksDelta) := by
  constructor
  · intro q hq
    have hne : q ≠ p := by
      intro heq; subst heq; have hnone := hwf.bounded q hq; rw [hnone] at hp; cases hp
    simp [overwriteInPlace, heapUpdate, hne, hwf.bounded q hq]
  · intro q cq ch hq hmem
    simp only [overwriteInPlace, heapUpdate] at hq
    by_cases hqp : q = p
    · subst hqp; simp only [ite_true] at hq; cases hq; exact hwf.dag q c ch hp hmem
    · simp only [hqp, ite_false] at hq; exact hwf.dag q cq ch hq hmem
  · intro q
    have hhr : heapRefs (heapUpdate s.heap p
        (some { c with gen := c.gen + 1, payload := c.payload + delta })) s.nextId q =
        heapRefs s.heap s.nextId q :=
      heapRefs_heapUpdate_same_children s.heap s.nextId p q c _ hp rfl
    have hrc := hwf.rcExact q
    simp only [overwriteInPlace]
    rw [hhr]
    by_cases hqp : q = p
    · subst hqp; rw [hp] at hrc; simp only [heapUpdate_same]; exact hrc
    · simp only [heapUpdate_ne s.heap p q _ hqp]; exact hrc

theorem overwriteInPlace_cardEnvSound (s : State) (Γ : CardEnv)
    (hs : CardEnvSound s Γ) (p : Nat) (c : Cell) (delta : Int) (checksDelta : Nat)
    (hp : s.heap p = some c) :
    CardEnvSound (overwriteInPlace s p c delta checksDelta) Γ := by
  let c' : Cell := { c with gen := c.gen + 1, payload := c.payload + delta }
  constructor
  · exact hs.lenEq
  · intro y
    have hslot := hs.slotSound y
    have hhr_eq : ∀ q, heapRefs (heapUpdate s.heap p
        (some { c with gen := c.gen + 1, payload := c.payload + delta })) s.nextId q =
        heapRefs s.heap s.nextId q :=
      fun q => heapRefs_heapUpdate_same_children s.heap s.nextId p q c _ hp rfl
    cases hc : cardGet Γ y with
    | scalar => rw [hc] at hslot; exact hslot
    | unique =>
      rw [hc] at hslot; obtain ⟨py, hno⟩ := hslot
      exact ⟨py, { boundAt := hno.boundAt, noOtherRoot := hno.noOtherRoot
                 , noHeapAlias := by simp only [overwriteInPlace]; rw [hhr_eq py]; exact hno.noHeapAlias }⟩
    | knownShared =>
      rw [hc] at hslot; obtain ⟨py, cy, hget, hpy, hrc2⟩ := hslot
      by_cases hpyp : py = p
      · subst hpyp; rw [hp] at hpy; cases hpy
        exact ⟨py, c', hget, by simp [overwriteInPlace, c'], hrc2⟩
      · exact ⟨py, cy, hget, by simp [overwriteInPlace, heapUpdate_ne _ _ _ _ hpyp, hpy], hrc2⟩
    | borrowed =>
      rw [hc] at hslot; obtain ⟨py, cy, hget, hpy, hrc1⟩ := hslot
      by_cases hpyp : py = p
      · subst hpyp; rw [hp] at hpy; cases hpy
        exact ⟨py, c', hget, by simp [overwriteInPlace, c'], hrc1⟩
      · exact ⟨py, cy, hget, by simp [overwriteInPlace, heapUpdate_ne _ _ _ _ hpyp, hpy], hrc1⟩
    | dynamic =>
      rw [hc] at hslot; obtain ⟨py, cy, hget, hpy, hrc1⟩ := hslot
      by_cases hpyp : py = p
      · subst hpyp; rw [hp] at hpy; cases hpy
        exact ⟨py, c', hget, by simp [overwriteInPlace, c'], hrc1⟩
      · exact ⟨py, cy, hget, by simp [overwriteInPlace, heapUpdate_ne _ _ _ _ hpyp, hpy], hrc1⟩

theorem alloc_sound (s : State) (Γ : CardEnv) (hwf : WellFormed s) (hs : CardEnvSound s Γ)
    (dst : VarId) (tag : Nat) (initVal : Int)
    (hdst : dst < Γ.length) (hscalar : cardGet Γ dst = .scalar) :
    ∃ s', step s (.alloc dst tag initVal) = some s' ∧
      WellFormed s' ∧ CardEnvSound s' (cardSet Γ dst .unique) := by
  have hdst_env : dst < s.env.length := by rw [hs.lenEq]; exact hdst
  have hget_none : envGet s.env dst = none := by
    have h := hs.slotSound dst; rw [hscalar] at h; exact h
  let fresh : Cell := { rc := 1, gen := 0, payload := initVal, children := [], tag := tag }
  let s' : State :=
    { s with heap := heapUpdate s.heap s.nextId (some fresh)
           , env := envSet s.env dst (some s.nextId)
           , nextId := s.nextId + 1, heapAllocs := s.heapAllocs + 1 }
  have hstep : step s (.alloc dst tag initVal) = some s' := by
    simp [step, hdst_env, hget_none, s', fresh]
  have hhr_eq : ∀ q, heapRefs s'.heap s'.nextId q = heapRefs s.heap s.nextId q := by
    intro q
    simp only [s', heapRefs, cellRefs, heapUpdate_same, fresh, countPtr, Nat.add_zero]
    exact heapRefs_heapUpdate_ge s.heap s.nextId s.nextId q (some fresh) (Nat.le_refl _)
  have hrr_eq : ∀ q, rootRefs s'.env q = rootRefs s.env q + (if s.nextId = q then 1 else 0) := by
    intro q
    have h := rootRefs_envSet s.env dst (some s.nextId) q hdst_env
    rw [hget_none, optEq_none, Nat.add_zero] at h
    simp only [s', optEq] at h ⊢
    by_cases hq : s.nextId = q
    · subst hq; simp at h ⊢; omega
    · simp [hq] at h ⊢; exact h
  have hwf' : WellFormed s' := by
    constructor
    · intro q hq; dsimp only [s'] at hq
      have hne : q ≠ s.nextId := by omega
      simp [s', heapUpdate_ne _ _ _ _ hne, hwf.bounded q (by omega)]
    · intro q cq ch hq hmem
      simp only [s', heapUpdate] at hq
      by_cases hqn : q = s.nextId
      · subst hqn; simp only [ite_true] at hq; cases hq; cases hmem
      · simp only [hqn, ite_false] at hq; exact hwf.dag q cq ch hq hmem
    · intro q
      rw [hhr_eq q, hrr_eq q]
      have hrc := hwf.rcExact q
      by_cases hqn : q = s.nextId
      · rw [hqn] at hrc ⊢
        have hnone := hwf.bounded s.nextId (Nat.le_refl s.nextId)
        rw [hnone] at hrc
        simp [s', fresh, hrc.1, hrc.2]
      · have hnq : s.nextId ≠ q := fun heq => hqn heq.symm
        simp only [s', heapUpdate_ne _ _ _ _ hqn, hnq, ite_false, Nat.add_zero]
        exact hrc
  have hs' : CardEnvSound s' (cardSet Γ dst .unique) := by
    constructor
    · simp [s', hs.lenEq]
    · intro y
      by_cases hyd : y = dst
      · subst hyd; rw [cardGet_cardSet_same Γ y .unique hdst]
        have hnone := hwf.bounded s.nextId (Nat.le_refl _)
        have hrc_n := hwf.rcExact s.nextId; rw [hnone] at hrc_n
        have hno_old : ∀ z, envGet s.env z ≠ some s.nextId :=
          (rootRefs_zero_iff s.env s.nextId).mp hrc_n.1
        refine ⟨s.nextId, ?_⟩
        constructor
        · exact envGet_envSet_same s.env y (some s.nextId) hdst_env
        · intro z hz
          rw [show s'.env = envSet s.env y (some s.nextId) from rfl]
          rw [envGet_envSet_ne s.env y z (some s.nextId) hz]; exact hno_old z
        · rw [hhr_eq s.nextId]; exact hrc_n.2
      · rw [cardGet_cardSet_ne Γ dst y .unique hyd]
        have hslot := hs.slotSound y
        have hget_y : envGet s'.env y = envGet s.env y :=
          envGet_envSet_ne s.env dst y (some s.nextId) hyd
        cases hc : cardGet Γ y with
        | scalar => rw [hc] at hslot; rw [CardSlotSound, hget_y]; exact hslot
        | unique =>
          rw [hc] at hslot; obtain ⟨py, hno⟩ := hslot
          obtain ⟨_, _, hpy_lt, _⟩ := wellFormed_envGet_live s hwf y py hno.boundAt
          refine ⟨py, ?_⟩
          constructor
          · rw [hget_y]; exact hno.boundAt
          · intro z hz
            by_cases hzd : z = dst
            · subst hzd
              rw [show s'.env = envSet s.env z (some s.nextId) from rfl]
              rw [envGet_envSet_same s.env z (some s.nextId) hdst_env]
              intro heq; exact absurd (Option.some.inj heq).symm (Nat.ne_of_lt hpy_lt)
            · rw [show s'.env = envSet s.env dst (some s.nextId) from rfl]
              rw [envGet_envSet_ne s.env dst z (some s.nextId) hzd]; exact hno.noOtherRoot z hz
          · rw [hhr_eq py]; exact hno.noHeapAlias
        | knownShared =>
          rw [hc] at hslot; obtain ⟨py, cy, hget, hpy, hrc2⟩ := hslot
          obtain ⟨_, _, hpy_lt, _⟩ := wellFormed_envGet_live s hwf y py hget
          have hne : py ≠ s.nextId := Nat.ne_of_lt hpy_lt
          exact ⟨py, cy, by rw [hget_y]; exact hget, by simp [s', heapUpdate_ne _ _ _ _ hne, hpy], hrc2⟩
        | borrowed =>
          rw [hc] at hslot; obtain ⟨py, cy, hget, hpy, hrc1⟩ := hslot
          obtain ⟨_, _, hpy_lt, _⟩ := wellFormed_envGet_live s hwf y py hget
          have hne : py ≠ s.nextId := Nat.ne_of_lt hpy_lt
          exact ⟨py, cy, by rw [hget_y]; exact hget, by simp [s', heapUpdate_ne _ _ _ _ hne, hpy], hrc1⟩
        | dynamic =>
          rw [hc] at hslot; obtain ⟨py, cy, hget, hpy, hrc1⟩ := hslot
          obtain ⟨_, _, hpy_lt, _⟩ := wellFormed_envGet_live s hwf y py hget
          have hne : py ≠ s.nextId := Nat.ne_of_lt hpy_lt
          exact ⟨py, cy, by rw [hget_y]; exact hget, by simp [s', heapUpdate_ne _ _ _ _ hne, hpy], hrc1⟩
  exact ⟨s', hstep, hwf', hs'⟩

theorem allocWithChild_sound (s : State) (Γ : CardEnv) (hwf : WellFormed s) (hs : CardEnvSound s Γ)
    (dst child : VarId) (tag : Nat) (initVal : Int)
    (hne : dst ≠ child) (hdst : dst < Γ.length) (hchild : child < Γ.length)
    (hscalar : cardGet Γ dst = .scalar) (hch_ns : cardGet Γ child ≠ .scalar) :
    ∃ s', step s (.allocWithChild dst child tag initVal) = some s' ∧
      WellFormed s' ∧ CardEnvSound s' (cardSet (cardSet Γ child .knownShared) dst .unique) := by
  have hdst_env : dst < s.env.length := by rw [hs.lenEq]; exact hdst
  have hchild_env : child < s.env.length := by rw [hs.lenEq]; exact hchild
  have hget_dst : envGet s.env dst = none := by
    have h := hs.slotSound dst; rw [hscalar] at h; exact h
  obtain ⟨cp, cc, hget_child, hcp, hcp_lt, hcc_rc⟩ :=
    cardEnvSound_nonScalar_implies_live s Γ hwf hs child hch_ns
  let hInc := heapUpdate s.heap cp (some { cc with rc := cc.rc + 1 })
  let fresh : Cell := { rc := 1, gen := 0, payload := initVal, children := [cp], tag := tag }
  let s' : State :=
    { s with heap := heapUpdate hInc s.nextId (some fresh)
           , env := envSet s.env dst (some s.nextId)
           , nextId := s.nextId + 1, heapAllocs := s.heapAllocs + 1 }
  have hstep : step s (.allocWithChild dst child tag initVal) = some s' := by
    simp [step, hne, hdst_env, hchild_env, hget_dst, hget_child, hcp, s', hInc, fresh]
  have hhr_eq : ∀ q, heapRefs s'.heap s'.nextId q =
      heapRefs s.heap s.nextId q + (if cp = q then 1 else 0) := by
    intro q
    have h1 := heapRefs_heapUpdate_ge hInc s.nextId s.nextId q (some fresh) (Nat.le_refl _)
    have h2 : heapRefs hInc s.nextId q = heapRefs s.heap s.nextId q :=
      heapRefs_heapUpdate_same_children s.heap s.nextId cp q cc { cc with rc := cc.rc + 1 } hcp rfl
    simp only [s', heapRefs, h1, h2, cellRefs, heapUpdate_same, fresh, countPtr, Nat.add_zero]
  have hrr_eq : ∀ q, rootRefs s'.env q = rootRefs s.env q + (if s.nextId = q then 1 else 0) := by
    intro q
    have h := rootRefs_envSet s.env dst (some s.nextId) q hdst_env
    rw [hget_dst, optEq_none, Nat.add_zero] at h
    simp only [s', optEq] at h ⊢
    by_cases hq : s.nextId = q
    · subst hq; simp at h ⊢; omega
    · simp [hq] at h ⊢; exact h
  have hwf' : WellFormed s' := by
    constructor
    · intro q hq; dsimp only [s'] at hq
      have hqn : q ≠ s.nextId := by omega
      have hqc : q ≠ cp := by omega
      simp [s', hInc, heapUpdate_ne _ _ _ _ hqn, heapUpdate_ne _ _ _ _ hqc, hwf.bounded q (by omega)]
    · intro q cq ch hq hmem
      simp only [s', heapUpdate] at hq
      by_cases hqn : q = s.nextId
      · subst hqn; simp only [ite_true] at hq; cases hq; simp [fresh] at hmem; subst hmem; exact hcp_lt
      · simp only [hqn, ite_false, hInc, heapUpdate] at hq
        by_cases hqc : q = cp
        · subst hqc; simp only [ite_true] at hq; cases hq; exact hwf.dag q cc ch hcp hmem
        · simp only [hqc, ite_false] at hq; exact hwf.dag q cq ch hq hmem
    · intro q
      rw [hhr_eq q, hrr_eq q]
      have hrc := hwf.rcExact q
      by_cases hqn : q = s.nextId
      · rw [hqn] at hrc ⊢
        have hnone := hwf.bounded s.nextId (Nat.le_refl s.nextId)
        rw [hnone] at hrc
        have hcp_ne : cp ≠ s.nextId := Nat.ne_of_lt hcp_lt
        simp [s', fresh, hcp_ne, hrc.1, hrc.2]
      · have hnq : s.nextId ≠ q := fun heq => hqn heq.symm
        by_cases hqc : q = cp
        · subst hqc; rw [hcp] at hrc
          simp only [s', heapUpdate_ne _ _ _ _ hqn, hInc, heapUpdate_same, hnq, ite_false, ite_true, Nat.add_zero]
          omega
        · have hcq : cp ≠ q := fun heq => hqc heq.symm
          simp only [s', heapUpdate_ne _ _ _ _ hqn, hInc, heapUpdate_ne _ _ _ _ hqc, hnq, hcq, ite_false, Nat.add_zero]
          exact hrc
  have hs' : CardEnvSound s' (cardSet (cardSet Γ child .knownShared) dst .unique) := by
    constructor
    · simp [s', hs.lenEq]
    · intro y
      by_cases hyd : y = dst
      · subst hyd; rw [cardGet_cardSet_same _ y .unique (by simp [hdst])]
        have hnone := hwf.bounded s.nextId (Nat.le_refl _)
        have hrc_n := hwf.rcExact s.nextId; rw [hnone] at hrc_n
        have hno_old : ∀ z, envGet s.env z ≠ some s.nextId :=
          (rootRefs_zero_iff s.env s.nextId).mp hrc_n.1
        have hcp_ne : cp ≠ s.nextId := Nat.ne_of_lt hcp_lt
        refine ⟨s.nextId, ?_⟩
        constructor
        · exact envGet_envSet_same s.env y (some s.nextId) hdst_env
        · intro z hz
          rw [show s'.env = envSet s.env y (some s.nextId) from rfl]
          rw [envGet_envSet_ne s.env y z (some s.nextId) hz]; exact hno_old z
        · rw [hhr_eq s.nextId]; simp [hcp_ne, hrc_n.2]
      · rw [cardGet_cardSet_ne _ dst y .unique hyd]
        have hget_y : envGet s'.env y = envGet s.env y :=
          envGet_envSet_ne s.env dst y (some s.nextId) hyd
        by_cases hyc : y = child
        · subst hyc; rw [cardGet_cardSet_same Γ y .knownShared hchild]
          have hcp_ne : cp ≠ s.nextId := Nat.ne_of_lt hcp_lt
          exact ⟨cp, { cc with rc := cc.rc + 1 }, by rw [hget_y]; exact hget_child,
                 by simp [s', heapUpdate_ne _ _ _ _ hcp_ne, hInc], by dsimp; omega⟩
        · rw [cardGet_cardSet_ne Γ child y .knownShared hyc]
          have hslot := hs.slotSound y
          cases hc : cardGet Γ y with
          | scalar => rw [hc] at hslot; rw [CardSlotSound, hget_y]; exact hslot
          | unique =>
            rw [hc] at hslot; obtain ⟨py, hno⟩ := hslot
            obtain ⟨_, _, hpy_lt, _⟩ := wellFormed_envGet_live s hwf y py hno.boundAt
            have hpy_ne_cp : cp ≠ py := by
              intro heq; subst heq; exact hno.noOtherRoot child (fun heq => hyc heq.symm) hget_child
            refine ⟨py, ?_⟩
            constructor
            · rw [hget_y]; exact hno.boundAt
            · intro z hz
              by_cases hzd : z = dst
              · subst hzd
                rw [show s'.env = envSet s.env z (some s.nextId) from rfl]
                rw [envGet_envSet_same s.env z (some s.nextId) hdst_env]
                intro heq; exact absurd (Option.some.inj heq).symm (Nat.ne_of_lt hpy_lt)
              · rw [show s'.env = envSet s.env dst (some s.nextId) from rfl]
                rw [envGet_envSet_ne s.env dst z (some s.nextId) hzd]; exact hno.noOtherRoot z hz
            · rw [hhr_eq py]; simp [hpy_ne_cp, hno.noHeapAlias]
          | knownShared =>
            rw [hc] at hslot; obtain ⟨py, cy, hget, hpy, hrc2⟩ := hslot
            obtain ⟨_, _, hpy_lt, _⟩ := wellFormed_envGet_live s hwf y py hget
            have hne_n : py ≠ s.nextId := Nat.ne_of_lt hpy_lt
            by_cases hpy_cp : py = cp
            · subst hpy_cp; rw [hcp] at hpy; cases hpy
              exact ⟨py, { cc with rc := cc.rc + 1 }, by rw [hget_y]; exact hget,
                     by simp [s', heapUpdate_ne _ _ _ _ hne_n, hInc], by dsimp; omega⟩
            · exact ⟨py, cy, by rw [hget_y]; exact hget,
                     by simp [s', heapUpdate_ne _ _ _ _ hne_n, hInc, heapUpdate_ne _ _ _ _ hpy_cp, hpy], hrc2⟩
          | borrowed =>
            rw [hc] at hslot; obtain ⟨py, cy, hget, hpy, hrc1⟩ := hslot
            obtain ⟨_, _, hpy_lt, _⟩ := wellFormed_envGet_live s hwf y py hget
            have hne_n : py ≠ s.nextId := Nat.ne_of_lt hpy_lt
            by_cases hpy_cp : py = cp
            · subst hpy_cp; rw [hcp] at hpy; cases hpy
              exact ⟨py, { cc with rc := cc.rc + 1 }, by rw [hget_y]; exact hget,
                     by simp [s', heapUpdate_ne _ _ _ _ hne_n, hInc], by dsimp; omega⟩
            · exact ⟨py, cy, by rw [hget_y]; exact hget,
                     by simp [s', heapUpdate_ne _ _ _ _ hne_n, hInc, heapUpdate_ne _ _ _ _ hpy_cp, hpy], hrc1⟩
          | dynamic =>
            rw [hc] at hslot; obtain ⟨py, cy, hget, hpy, hrc1⟩ := hslot
            obtain ⟨_, _, hpy_lt, _⟩ := wellFormed_envGet_live s hwf y py hget
            have hne_n : py ≠ s.nextId := Nat.ne_of_lt hpy_lt
            by_cases hpy_cp : py = cp
            · subst hpy_cp; rw [hcp] at hpy; cases hpy
              exact ⟨py, { cc with rc := cc.rc + 1 }, by rw [hget_y]; exact hget,
                     by simp [s', heapUpdate_ne _ _ _ _ hne_n, hInc], by dsimp; omega⟩
            · exact ⟨py, cy, by rw [hget_y]; exact hget,
                     by simp [s', heapUpdate_ne _ _ _ _ hne_n, hInc, heapUpdate_ne _ _ _ _ hpy_cp, hpy], hrc1⟩
  exact ⟨s', hstep, hwf', hs'⟩

theorem overwriteCowClone_wellFormed (s : State) (hwf : WellFormed s)
    (x : VarId) (p : Nat) (c : Cell) (delta : Int)
    (hx : x < s.env.length) (hget : envGet s.env x = some p)
    (hp : s.heap p = some c) (hrc2 : 2 ≤ c.rc) :
    WellFormed (overwriteCowClone s x p c delta) := by
  have hp_lt : p < s.nextId := (wellFormed_envGet_live s hwf x p hget).choose_spec.2.1
  let hDec := heapUpdate s.heap p (some { c with rc := c.rc - 1 })
  let hInc := incChildren hDec c.children
  let fresh : Cell :=
    { rc := 1, gen := c.gen + 1, payload := c.payload + delta, children := c.children, tag := c.tag }
  have hDec_dag : HeapDAG hDec := by
    intro q cq ch hq hmem
    simp only [hDec, heapUpdate] at hq
    by_cases hqp : q = p
    · subst hqp; simp only [ite_true] at hq; cases hq; exact hwf.dag q c ch hp hmem
    · simp only [hqp, ite_false] at hq; exact hwf.dag q cq ch hq hmem
  have hDec_bd : HeapBounded hDec s.nextId := by
    intro q hq
    have hne : q ≠ p := fun heq => by subst heq; exact absurd hp_lt (Nat.not_lt.mpr hq)
    simp [hDec, heapUpdate_ne _ _ _ _ hne, hwf.bounded q hq]
  have hhr_eq : ∀ q, heapRefs (heapUpdate hInc s.nextId (some fresh)) (s.nextId + 1) q =
      heapRefs s.heap s.nextId q + countPtr c.children q := by
    intro q
    have h1 := heapRefs_heapUpdate_ge hInc s.nextId s.nextId q (some fresh) (Nat.le_refl _)
    have h2 : heapRefs hInc s.nextId q = heapRefs hDec s.nextId q :=
      incChildren_heapRefs hDec s.nextId c.children q
    have h3 : heapRefs hDec s.nextId q = heapRefs s.heap s.nextId q :=
      heapRefs_heapUpdate_same_children s.heap s.nextId p q c { c with rc := c.rc - 1 } hp rfl
    simp only [heapRefs, h1, h2, h3, cellRefs, heapUpdate_same, fresh]
  have hrr_eq : ∀ q, rootRefs (envSet s.env x (some s.nextId)) q + (if p = q then 1 else 0) =
      rootRefs s.env q + (if s.nextId = q then 1 else 0) := by
    intro q
    have h := rootRefs_envSet s.env x (some s.nextId) q hx
    rw [hget] at h; simp only [optEq] at h ⊢
    by_cases hqp : p = q <;> by_cases hqn : s.nextId = q
    · exact absurd (hqp.trans hqn.symm) (Nat.ne_of_lt hp_lt)
    · subst hqp; simp [hqn] at h ⊢; omega
    · subst hqn; simp [hqp] at h ⊢; omega
    · simp [hqp, hqn] at h ⊢; omega
  constructor
  · intro q hq; dsimp only [overwriteCowClone] at hq
    have hqn : q ≠ s.nextId := by omega
    simp only [overwriteCowClone, heapUpdate_ne _ _ _ _ hqn]
    exact incChildren_bounded hDec s.nextId c.children hDec_bd q (by omega)
  · intro q cq ch hq hmem
    simp only [overwriteCowClone, heapUpdate] at hq
    by_cases hqn : q = s.nextId
    · subst hqn; simp only [ite_true] at hq; cases hq
      exact Nat.lt_trans (hwf.dag p c ch hp hmem) hp_lt
    · simp only [hqn, ite_false] at hq
      exact incChildren_dag hDec c.children hDec_dag q cq ch hq hmem
  · intro q
    simp only [overwriteCowClone]; rw [hhr_eq q]
    have hrr := hrr_eq q; have hrc := hwf.rcExact q
    by_cases hqn : q = s.nextId
    · rw [hqn] at hrc hrr ⊢
      have hnone := hwf.bounded s.nextId (Nat.le_refl s.nextId)
      rw [hnone] at hrc
      have hpn : p ≠ s.nextId := Nat.ne_of_lt hp_lt
      have hcnt : countPtr c.children s.nextId = 0 := by
        rw [countPtr_zero_iff]; intro hmem
        exact Nat.lt_irrefl _ (Nat.lt_trans (hwf.dag p c s.nextId hp hmem) hp_lt)
      simp only [heapUpdate_same, hcnt, Nat.add_zero]
      simp only [hpn, ite_false, ite_true, Nat.add_zero] at hrr
      omega
    · have hnq : s.nextId ≠ q := fun heq => hqn heq.symm
      simp only [heapUpdate_ne _ _ _ _ hqn, incChildren_spec]
      by_cases hqp : q = p
      · subst hqp; rw [hp] at hrc
        have hcnt : countPtr c.children q = 0 := by
          rw [countPtr_zero_iff]; exact dag_no_self_loop s.heap hwf.dag q c hp
        simp only [heapUpdate_same, hcnt, Nat.add_zero]
        simp only [ite_true, hnq, ite_false, Nat.add_zero] at hrr
        omega
      · have hpq : p ≠ q := fun heq => hqp heq.symm
        simp only [heapUpdate_ne _ _ _ _ hqp]
        simp only [hpq, hnq, ite_false, Nat.add_zero] at hrr
        cases hq0 : s.heap q with
        | none =>
          rw [hq0] at hrc
          have hcnt : countPtr c.children q = 0 := by
            rw [countPtr_zero_iff]; intro hmem
            have hcp := countPtr_pos_of_mem c.children q hmem
            have hcr : cellRefs s.heap p q = countPtr c.children q := by simp [cellRefs, hp]
            have hle := cellRefs_le_heapRefs s.heap s.nextId p q hp_lt
            omega
          rw [hrr, hrc.1, hrc.2, hcnt]; exact ⟨rfl, rfl⟩
        | some cq => rw [hq0] at hrc; dsimp only; omega

theorem overwriteCowClone_cardEnvSound (s : State) (Γ : CardEnv)
    (hwf : WellFormed s) (hs : CardEnvSound s Γ)
    (x : VarId) (p : Nat) (c : Cell) (delta : Int)
    (hx : x < Γ.length) (hget : envGet s.env x = some p)
    (hp : s.heap p = some c) (hrc2 : 2 ≤ c.rc) :
    CardEnvSound (overwriteCowClone s x p c delta) (cardSet (demoteShared Γ) x .unique) := by
  have hx_env : x < s.env.length := by rw [hs.lenEq]; exact hx
  have hp_lt : p < s.nextId := (wellFormed_envGet_live s hwf x p hget).choose_spec.2.1
  let hDec := heapUpdate s.heap p (some { c with rc := c.rc - 1 })
  let hInc := incChildren hDec c.children
  let fresh : Cell :=
    { rc := 1, gen := c.gen + 1, payload := c.payload + delta, children := c.children, tag := c.tag }
  have hhr_eq : ∀ q, heapRefs (heapUpdate hInc s.nextId (some fresh)) (s.nextId + 1) q =
      heapRefs s.heap s.nextId q + countPtr c.children q := by
    intro q
    have h1 := heapRefs_heapUpdate_ge hInc s.nextId s.nextId q (some fresh) (Nat.le_refl _)
    have h2 : heapRefs hInc s.nextId q = heapRefs hDec s.nextId q :=
      incChildren_heapRefs hDec s.nextId c.children q
    have h3 : heapRefs hDec s.nextId q = heapRefs s.heap s.nextId q :=
      heapRefs_heapUpdate_same_children s.heap s.nextId p q c { c with rc := c.rc - 1 } hp rfl
    simp only [heapRefs, h1, h2, h3, cellRefs, heapUpdate_same, fresh]
  constructor
  · simp [overwriteCowClone, hs.lenEq]
  · intro y
    by_cases hyx : y = x
    · subst hyx; rw [cardGet_cardSet_same _ y .unique (by simp [hx])]
      have hnone := hwf.bounded s.nextId (Nat.le_refl _)
      have hrc_n := hwf.rcExact s.nextId; rw [hnone] at hrc_n
      have hno_old : ∀ z, envGet s.env z ≠ some s.nextId :=
        (rootRefs_zero_iff s.env s.nextId).mp hrc_n.1
      have hcnt_n : countPtr c.children s.nextId = 0 := by
        rw [countPtr_zero_iff]; intro hmem
        exact Nat.lt_irrefl _ (Nat.lt_trans (hwf.dag p c s.nextId hp hmem) hp_lt)
      refine ⟨s.nextId, ?_⟩
      constructor
      · exact envGet_envSet_same s.env y (some s.nextId) hx_env
      · intro z hz; simp only [overwriteCowClone]
        rw [envGet_envSet_ne s.env y z (some s.nextId) hz]; exact hno_old z
      · simp only [overwriteCowClone]; rw [hhr_eq s.nextId, hrc_n.2, hcnt_n]
    · rw [cardGet_cardSet_ne _ x y .unique hyx, cardGet_demoteShared]
      have hslot := hs.slotSound y
      have hget_y : envGet (overwriteCowClone s x p c delta).env y = envGet s.env y :=
        envGet_envSet_ne s.env x y (some s.nextId) hyx
      cases hc : cardGet Γ y with
      | scalar => rw [hc] at hslot; rw [CardSlotSound] at hslot; simp [CardSlotSound, hget_y, hslot]
      | unique =>
        rw [hc] at hslot; obtain ⟨py, hno⟩ := hslot
        obtain ⟨_, _, hpy_lt, _⟩ := wellFormed_envGet_live s hwf y py hno.boundAt
        have hcnt : countPtr c.children py = 0 :=
          (countPtr_zero_iff c.children py).mpr (noMutablePlaceAlias_not_in_children s y py p c hno hp_lt hp)
        simp only [show (StaticCard.unique == StaticCard.knownShared) = false from rfl]
        refine ⟨py, ?_⟩
        constructor
        · rw [hget_y]; exact hno.boundAt
        · intro z hz
          by_cases hzx : z = x
          · subst hzx; simp only [overwriteCowClone]
            rw [envGet_envSet_same s.env z (some s.nextId) hx_env]
            intro heq; exact absurd (Option.some.inj heq).symm (Nat.ne_of_lt hpy_lt)
          · simp only [overwriteCowClone]
            rw [envGet_envSet_ne s.env x z (some s.nextId) hzx]; exact hno.noOtherRoot z hz
        · simp only [overwriteCowClone]; rw [hhr_eq py, hno.noHeapAlias, hcnt]
      | knownShared =>
        rw [hc] at hslot; obtain ⟨py, cy, hgety, hpy, hrcy⟩ := hslot
        obtain ⟨_, _, hpy_lt, _⟩ := wellFormed_envGet_live s hwf y py hgety
        have hne_n : py ≠ s.nextId := Nat.ne_of_lt hpy_lt
        simp only [beq_self_eq_true, ite_true, CardSlotSound]
        by_cases hpy_p : py = p
        · subst hpy_p; rw [hp] at hpy; cases hpy
          exact ⟨py, { c with rc := c.rc - 1 + countPtr c.children py },
                 by rw [hget_y]; exact hgety,
                 by simp [overwriteCowClone, heapUpdate_ne _ _ _ _ hne_n, incChildren_spec], by dsimp; omega⟩
        · exact ⟨py, { cy with rc := cy.rc + countPtr c.children py },
                 by rw [hget_y]; exact hgety,
                 by simp [overwriteCowClone, heapUpdate_ne _ _ _ _ hne_n, incChildren_spec,
                          heapUpdate_ne _ _ _ _ hpy_p, hpy], by dsimp; omega⟩
      | borrowed =>
        rw [hc] at hslot; obtain ⟨py, cy, hgety, hpy, hrcy⟩ := hslot
        obtain ⟨_, _, hpy_lt, _⟩ := wellFormed_envGet_live s hwf y py hgety
        have hne_n : py ≠ s.nextId := Nat.ne_of_lt hpy_lt
        simp only [show (StaticCard.borrowed == StaticCard.knownShared) = false from rfl, CardSlotSound]
        by_cases hpy_p : py = p
        · subst hpy_p; rw [hp] at hpy; cases hpy
          exact ⟨py, { c with rc := c.rc - 1 + countPtr c.children py },
                 by rw [hget_y]; exact hgety,
                 by simp [overwriteCowClone, heapUpdate_ne _ _ _ _ hne_n, incChildren_spec], by dsimp; omega⟩
        · exact ⟨py, { cy with rc := cy.rc + countPtr c.children py },
                 by rw [hget_y]; exact hgety,
                 by simp [overwriteCowClone, heapUpdate_ne _ _ _ _ hne_n, incChildren_spec,
                          heapUpdate_ne _ _ _ _ hpy_p, hpy], by dsimp; omega⟩
      | dynamic =>
        rw [hc] at hslot; obtain ⟨py, cy, hgety, hpy, hrcy⟩ := hslot
        obtain ⟨_, _, hpy_lt, _⟩ := wellFormed_envGet_live s hwf y py hgety
        have hne_n : py ≠ s.nextId := Nat.ne_of_lt hpy_lt
        simp only [show (StaticCard.dynamic == StaticCard.knownShared) = false from rfl, CardSlotSound]
        by_cases hpy_p : py = p
        · subst hpy_p; rw [hp] at hpy; cases hpy
          exact ⟨py, { c with rc := c.rc - 1 + countPtr c.children py },
                 by rw [hget_y]; exact hgety,
                 by simp [overwriteCowClone, heapUpdate_ne _ _ _ _ hne_n, incChildren_spec], by dsimp; omega⟩
        · exact ⟨py, { cy with rc := cy.rc + countPtr c.children py },
                 by rw [hget_y]; exact hgety,
                 by simp [overwriteCowClone, heapUpdate_ne _ _ _ _ hne_n, incChildren_spec,
                          heapUpdate_ne _ _ _ _ hpy_p, hpy], by dsimp; omega⟩

theorem cardEnvDemotion_demoteShared (Γ : CardEnv) : CardEnvDemotion (demoteShared Γ) Γ where
  left := demoteShared_length Γ
  right := fun x => by rw [cardGet_demoteShared]; cases cardGet Γ x <;> rfl

theorem genOverwrite_sound (s : State) (Γ Γ' : CardEnv)
    (hwf : WellFormed s) (hs : CardEnvSound s Γ)
    (x : VarId) (delta : Int) (mode : ReuseMode)
    (han : analyzeInstr Γ (.genOverwrite x delta mode) = some Γ') :
    ∃ s', step s (.genOverwrite x delta mode) = some s' ∧
      WellFormed s' ∧ CardEnvSound s' Γ' := by
  simp only [analyzeInstr] at han
  split at han
  · rename_i hcond
    have hx : x < Γ.length := by simp at hcond; exact hcond.1
    have hns : cardGet Γ x ≠ .scalar := by simp at hcond; exact hcond.2
    have hx_env : x < s.env.length := by rw [hs.lenEq]; exact hx
    obtain ⟨p, c, hget, hp, _, hrc_pos⟩ :=
      cardEnvSound_nonScalar_implies_live s Γ hwf hs x hns
    cases mode with
    | staticDirect =>
      dsimp only at han; split at han
      · rename_i huniq_b
        have huniq : cardGet Γ x = .unique := by simpa using huniq_b
        cases han
        have hwf' := overwriteInPlace_wellFormed s hwf p c delta 0 hp
        have hs_orig := overwriteInPlace_cardEnvSound s Γ hs p c delta 0 hp
        have hs' : CardEnvSound (overwriteInPlace s p c delta 0) (cardSet Γ x .unique) := by
          constructor
          · simp [hs_orig.lenEq]
          · intro y
            by_cases hyx : y = x
            · subst hyx; rw [cardGet_cardSet_same Γ y .unique hx, ← huniq]; exact hs_orig.slotSound y
            · rw [cardGet_cardSet_ne Γ x y .unique hyx]; exact hs_orig.slotSound y
        exact ⟨overwriteInPlace s p c delta 0, by simp [step, stepGenOverwrite, hx_env, hget, hp], hwf', hs'⟩
      · cases han
    | dynCheck =>
      dsimp only at han; split at han
      · rename_i huniq_b
        have huniq : cardGet Γ x = .unique := by simpa using huniq_b
        cases han
        obtain ⟨p', c', hget', hp', hrc1, _⟩ :=
          cardEnvSound_unique_implies_rc_one s Γ hwf hs x huniq
        rw [hget] at hget'; cases hget'; rw [hp] at hp'; cases hp'
        have hwf' := overwriteInPlace_wellFormed s hwf p c delta 1 hp
        have hs_orig := overwriteInPlace_cardEnvSound s Γ hs p c delta 1 hp
        have hs' : CardEnvSound (overwriteInPlace s p c delta 1) (cardSet Γ x .unique) := by
          constructor
          · simp [hs_orig.lenEq]
          · intro y
            by_cases hyx : y = x
            · subst hyx; rw [cardGet_cardSet_same Γ y .unique hx, ← huniq]; exact hs_orig.slotSound y
            · rw [cardGet_cardSet_ne Γ x y .unique hyx]; exact hs_orig.slotSound y
        exact ⟨overwriteInPlace s p c delta 1, by simp [step, stepGenOverwrite, hx_env, hget, hp, hrc1], hwf', hs'⟩
      · cases han
        by_cases hrc1 : c.rc = 1
        · have hwf' := overwriteInPlace_wellFormed s hwf p c delta 1 hp
          have hno := rc_eq_one_implies_noMutablePlaceAlias s hwf x p c hget hp hrc1
          have hs_orig := overwriteInPlace_cardEnvSound s Γ hs p c delta 1 hp
          have hs_dem := cardEnvSound_of_demotion (overwriteInPlace s p c delta 1) hwf'
            (demoteShared Γ) Γ (cardEnvDemotion_demoteShared Γ) hs_orig
          have hs' : CardEnvSound (overwriteInPlace s p c delta 1) (cardSet (demoteShared Γ) x .unique) := by
            constructor
            · simp [hs_dem.lenEq]
            · intro y
              by_cases hyx : y = x
              · subst hyx; rw [cardGet_cardSet_same _ y .unique (by simp [hx])]
                refine ⟨p, { boundAt := hno.boundAt, noOtherRoot := hno.noOtherRoot, noHeapAlias := ?_ }⟩
                simp only [overwriteInPlace]
                rw [heapRefs_heapUpdate_same_children s.heap s.nextId p p c
                    { c with gen := c.gen + 1, payload := c.payload + delta } hp rfl]
                exact hno.noHeapAlias
              · rw [cardGet_cardSet_ne _ x y .unique hyx]; exact hs_dem.slotSound y
          exact ⟨overwriteInPlace s p c delta 1, by simp [step, stepGenOverwrite, hx_env, hget, hp, hrc1], hwf', hs'⟩
        · have hrc2 : 2 ≤ c.rc := by omega
          have hgt1 : c.rc > 1 := by omega
          exact ⟨overwriteCowClone s x p c delta,
                 by simp [step, stepGenOverwrite, hx_env, hget, hp, hrc1, hgt1],
                 overwriteCowClone_wellFormed s hwf x p c delta hx_env hget hp hrc2,
                 overwriteCowClone_cardEnvSound s Γ hwf hs x p c delta hx hget hp hrc2⟩
  · cases han

theorem dup_sound (s : State) (Γ : CardEnv) (hwf : WellFormed s) (hs : CardEnvSound s Γ)
    (src dst : VarId)
    (hne : src ≠ dst) (hsrc : src < Γ.length) (hdst : dst < Γ.length)
    (hsrc_ns : cardGet Γ src ≠ .scalar) (hdst_sc : cardGet Γ dst = .scalar) :
    ∃ s', step s (.dup src dst) = some s' ∧
      WellFormed s' ∧ CardEnvSound s' (cardSet (cardSet Γ src .knownShared) dst .knownShared) := by
  have hsrc_env : src < s.env.length := by rw [hs.lenEq]; exact hsrc
  have hdst_env : dst < s.env.length := by rw [hs.lenEq]; exact hdst
  obtain ⟨p, c, hget_src, hp, _, hrc_pos⟩ :=
    cardEnvSound_nonScalar_implies_live s Γ hwf hs src hsrc_ns
  have hget_dst : envGet s.env dst = none := by
    have h := hs.slotSound dst; rw [hdst_sc] at h; exact h
  let c' : Cell := { c with rc := c.rc + 1 }
  let s' : State := { s with heap := heapUpdate s.heap p (some c'), env := envSet s.env dst (some p) }
  have hstep : step s (.dup src dst) = some s' := by
    simp [step, hne, hsrc_env, hdst_env, hget_src, hget_dst, hp, s', c']
  have hhr_eq : ∀ q, heapRefs s'.heap s'.nextId q = heapRefs s.heap s.nextId q :=
    fun q => heapRefs_heapUpdate_same_children s.heap s.nextId p q c c' hp rfl
  have hrr_eq : ∀ q, rootRefs s'.env q = rootRefs s.env q + (if p = q then 1 else 0) := by
    intro q
    have h := rootRefs_envSet s.env dst (some p) q hdst_env
    rw [hget_dst, optEq_none, Nat.add_zero] at h
    simp only [s', optEq] at h ⊢
    by_cases hqp : p = q
    · subst hqp; simp at h ⊢; omega
    · simp [hqp] at h ⊢; exact h
  have hwf' : WellFormed s' := by
    constructor
    · intro q hq
      have hne_p : q ≠ p := by intro heq; subst heq; have hnone := hwf.bounded q hq; rw [hnone] at hp; cases hp
      simp [s', heapUpdate_ne _ _ _ _ hne_p, hwf.bounded q hq]
    · intro q cq ch hq hmem
      simp only [s', heapUpdate] at hq
      by_cases hqp : q = p
      · subst hqp; simp only [ite_true] at hq; cases hq; exact hwf.dag q c ch hp hmem
      · simp only [hqp, ite_false] at hq; exact hwf.dag q cq ch hq hmem
    · intro q
      rw [hhr_eq q, hrr_eq q]; have hrc := hwf.rcExact q
      by_cases hqp : q = p
      · subst hqp; rw [hp] at hrc; simp only [s', heapUpdate_same, c', ite_true]; omega
      · have hpq : p ≠ q := fun heq => hqp heq.symm
        simp only [s', heapUpdate_ne _ _ _ _ hqp, hpq, ite_false, Nat.add_zero]; exact hrc
  have hs' : CardEnvSound s' (cardSet (cardSet Γ src .knownShared) dst .knownShared) := by
    constructor
    · simp [s', hs.lenEq]
    · intro y
      by_cases hyd : y = dst
      · subst hyd; rw [cardGet_cardSet_same _ y .knownShared (by simp [hdst])]
        exact ⟨p, c', envGet_envSet_same s.env y (some p) hdst_env, by simp [s'], by dsimp [c']; omega⟩
      · rw [cardGet_cardSet_ne _ dst y .knownShared hyd]
        have hget_y : envGet s'.env y = envGet s.env y := envGet_envSet_ne s.env dst y (some p) hyd
        by_cases hys : y = src
        · subst hys; rw [cardGet_cardSet_same Γ y .knownShared hsrc]
          exact ⟨p, c', by rw [hget_y]; exact hget_src, by simp [s'], by dsimp [c']; omega⟩
        · rw [cardGet_cardSet_ne Γ src y .knownShared hys]
          have hslot := hs.slotSound y
          cases hc : cardGet Γ y with
          | scalar => rw [hc] at hslot; rw [CardSlotSound, hget_y]; exact hslot
          | unique =>
            rw [hc] at hslot; obtain ⟨py, hno⟩ := hslot
            have hpy_ne_p : py ≠ p := by
              intro heq; subst heq; exact hno.noOtherRoot src (fun heq => hys heq.symm) hget_src
            refine ⟨py, ?_⟩
            constructor
            · rw [hget_y]; exact hno.boundAt
            · intro z hz
              by_cases hzd : z = dst
              · subst hzd
                rw [show s'.env = envSet s.env z (some p) from rfl]
                rw [envGet_envSet_same s.env z (some p) hdst_env]
                intro heq; exact hpy_ne_p (Option.some.inj heq).symm
              · rw [show s'.env = envSet s.env dst (some p) from rfl]
                rw [envGet_envSet_ne s.env dst z (some p) hzd]; exact hno.noOtherRoot z hz
            · rw [hhr_eq py]; exact hno.noHeapAlias
          | knownShared =>
            rw [hc] at hslot; obtain ⟨py, cy, hgety, hpy, hrc2⟩ := hslot
            by_cases hpy_p : py = p
            · subst hpy_p; rw [hp] at hpy; cases hpy
              exact ⟨py, c', by rw [hget_y]; exact hgety, by simp [s'], by dsimp [c']; omega⟩
            · exact ⟨py, cy, by rw [hget_y]; exact hgety, by simp [s', heapUpdate_ne _ _ _ _ hpy_p, hpy], hrc2⟩
          | borrowed =>
            rw [hc] at hslot; obtain ⟨py, cy, hgety, hpy, hrc1⟩ := hslot
            by_cases hpy_p : py = p
            · subst hpy_p; rw [hp] at hpy; cases hpy
              exact ⟨py, c', by rw [hget_y]; exact hgety, by simp [s'], by dsimp [c']; omega⟩
            · exact ⟨py, cy, by rw [hget_y]; exact hgety, by simp [s', heapUpdate_ne _ _ _ _ hpy_p, hpy], hrc1⟩
          | dynamic =>
            rw [hc] at hslot; obtain ⟨py, cy, hgety, hpy, hrc1⟩ := hslot
            by_cases hpy_p : py = p
            · subst hpy_p; rw [hp] at hpy; cases hpy
              exact ⟨py, c', by rw [hget_y]; exact hgety, by simp [s'], by dsimp [c']; omega⟩
            · exact ⟨py, cy, by rw [hget_y]; exact hgety, by simp [s', heapUpdate_ne _ _ _ _ hpy_p, hpy], hrc1⟩
  exact ⟨s', hstep, hwf', hs'⟩

theorem dropShared_sound (s : State) (Γ : CardEnv) (hwf : WellFormed s) (hs : CardEnvSound s Γ)
    (x : VarId) (hx : x < Γ.length) (hks : cardGet Γ x = .knownShared) :
    ∃ s', step s (.dropShared x) = some s' ∧
      WellFormed s' ∧ CardEnvSound s' (cardSet (demoteShared Γ) x .scalar) := by
  have hx_env : x < s.env.length := by rw [hs.lenEq]; exact hx
  have hslot_x := hs.slotSound x; rw [hks] at hslot_x
  obtain ⟨p, c, hget, hp, hrc2⟩ := hslot_x
  let c' : Cell := { c with rc := c.rc - 1 }
  let s' : State := { s with heap := heapUpdate s.heap p (some c'), env := envSet s.env x none }
  have hstep : step s (.dropShared x) = some s' := by
    simp [step, hx_env, hget, hp, hrc2, s', c']
  have hhr_eq : ∀ q, heapRefs s'.heap s'.nextId q = heapRefs s.heap s.nextId q :=
    fun q => heapRefs_heapUpdate_same_children s.heap s.nextId p q c c' hp rfl
  have hrr_eq : ∀ q, rootRefs s'.env q + (if p = q then 1 else 0) = rootRefs s.env q := by
    intro q
    have h := rootRefs_envSet s.env x none q hx_env
    rw [hget, optEq_none, Nat.add_zero] at h
    simp only [s', optEq] at h ⊢
    by_cases hqp : p = q
    · subst hqp; simp at h ⊢; exact h
    · simp [hqp] at h ⊢; exact h
  have hwf' : WellFormed s' := by
    constructor
    · intro q hq
      have hne_p : q ≠ p := by intro heq; subst heq; have hnone := hwf.bounded q hq; rw [hnone] at hp; cases hp
      simp [s', heapUpdate_ne _ _ _ _ hne_p, hwf.bounded q hq]
    · intro q cq ch hq hmem
      simp only [s', heapUpdate] at hq
      by_cases hqp : q = p
      · subst hqp; simp only [ite_true] at hq; cases hq; exact hwf.dag q c ch hp hmem
      · simp only [hqp, ite_false] at hq; exact hwf.dag q cq ch hq hmem
    · intro q
      rw [hhr_eq q]; have hrr := hrr_eq q; have hrc := hwf.rcExact q
      by_cases hqp : q = p
      · subst hqp; rw [hp] at hrc; simp only [ite_true] at hrr
        simp only [s', heapUpdate_same, c'] at hrr ⊢; omega
      · have hpq : p ≠ q := fun heq => hqp heq.symm
        simp only [hpq, ite_false, Nat.add_zero] at hrr
        simp only [s', heapUpdate_ne _ _ _ _ hqp, hrr]; exact hrc
  have hs' : CardEnvSound s' (cardSet (demoteShared Γ) x .scalar) := by
    constructor
    · simp [s', hs.lenEq]
    · intro y
      by_cases hyx : y = x
      · subst hyx; rw [cardGet_cardSet_same _ y .scalar (by simp [hx])]
        exact envGet_envSet_same s.env y none hx_env
      · rw [cardGet_cardSet_ne _ x y .scalar hyx, cardGet_demoteShared]
        have hslot := hs.slotSound y
        have hget_y : envGet s'.env y = envGet s.env y := envGet_envSet_ne s.env x y none hyx
        cases hc : cardGet Γ y with
        | scalar => rw [hc] at hslot; rw [CardSlotSound] at hslot; simp [CardSlotSound, hget_y, hslot]
        | unique =>
          rw [hc] at hslot; obtain ⟨py, hno⟩ := hslot
          simp only [show (StaticCard.unique == StaticCard.knownShared) = false from rfl]
          refine ⟨py, ?_⟩
          constructor
          · rw [hget_y]; exact hno.boundAt
          · intro z hz
            by_cases hzx : z = x
            · subst hzx
              rw [show s'.env = envSet s.env z none from rfl, envGet_envSet_same s.env z none hx_env]
              simp
            · rw [show s'.env = envSet s.env x none from rfl, envGet_envSet_ne s.env x z none hzx]
              exact hno.noOtherRoot z hz
          · rw [hhr_eq py]; exact hno.noHeapAlias
        | knownShared =>
          rw [hc] at hslot; obtain ⟨py, cy, hgety, hpy, hrcy⟩ := hslot
          simp only [beq_self_eq_true, ite_true, CardSlotSound]
          by_cases hpy_p : py = p
          · subst hpy_p; rw [hp] at hpy; cases hpy
            exact ⟨py, c', by rw [hget_y]; exact hgety, by simp [s'], by dsimp [c']; omega⟩
          · exact ⟨py, cy, by rw [hget_y]; exact hgety, by simp [s', heapUpdate_ne _ _ _ _ hpy_p, hpy], by omega⟩
        | borrowed =>
          rw [hc] at hslot; obtain ⟨py, cy, hgety, hpy, hrcy⟩ := hslot
          simp only [show (StaticCard.borrowed == StaticCard.knownShared) = false from rfl, CardSlotSound]
          by_cases hpy_p : py = p
          · subst hpy_p; rw [hp] at hpy; cases hpy
            exact ⟨py, c', by rw [hget_y]; exact hgety, by simp [s'], by dsimp [c']; omega⟩
          · exact ⟨py, cy, by rw [hget_y]; exact hgety, by simp [s', heapUpdate_ne _ _ _ _ hpy_p, hpy], hrcy⟩
        | dynamic =>
          rw [hc] at hslot; obtain ⟨py, cy, hgety, hpy, hrcy⟩ := hslot
          simp only [show (StaticCard.dynamic == StaticCard.knownShared) = false from rfl, CardSlotSound]
          by_cases hpy_p : py = p
          · subst hpy_p; rw [hp] at hpy; cases hpy
            exact ⟨py, c', by rw [hget_y]; exact hgety, by simp [s'], by dsimp [c']; omega⟩
          · exact ⟨py, cy, by rw [hget_y]; exact hgety, by simp [s', heapUpdate_ne _ _ _ _ hpy_p, hpy], hrcy⟩
  exact ⟨s', hstep, hwf', hs'⟩

theorem linearConsume_inPlace_sound (s : State) (Γ : CardEnv)
    (hwf : WellFormed s) (hs : CardEnvSound s Γ)
    (src dst : VarId) (p : Nat) (c : Cell) (delta : Int) (checksDelta : Nat)
    (hne : src ≠ dst) (hsrc : src < Γ.length) (hdst : dst < Γ.length)
    (hno_src : NoMutablePlaceAlias s src p)
    (hdst_sc : cardGet Γ dst = .scalar) (hp : s.heap p = some c) :
    let c' : Cell := { c with gen := c.gen + 1, payload := c.payload + delta }
    let env' := envSet (envSet s.env src none) dst (some p)
    let s' : State :=
      { s with heap := heapUpdate s.heap p (some c'), env := env'
             , cowBranchChecks := s.cowBranchChecks + checksDelta
             , inPlaceReuses := s.inPlaceReuses + 1 }
    WellFormed s' ∧ CardEnvSound s' (cardSet (cardSet Γ src .scalar) dst .unique) := by
  intro c' env' s'
  have hsrc_env : src < s.env.length := by rw [hs.lenEq]; exact hsrc
  have hdst_env : dst < s.env.length := by rw [hs.lenEq]; exact hdst
  have hget_dst : envGet s.env dst = none := by
    have h := hs.slotSound dst; rw [hdst_sc] at h; exact h
  have hhr_eq : ∀ q, heapRefs s'.heap s'.nextId q = heapRefs s.heap s.nextId q :=
    fun q => heapRefs_heapUpdate_same_children s.heap s.nextId p q c c' hp rfl
  have hrr_eq : ∀ q, rootRefs env' q = rootRefs s.env q := by
    intro q
    have h1 := rootRefs_envSet s.env src none q hsrc_env
    rw [hno_src.boundAt, optEq_none, Nat.add_zero] at h1
    have h2 := rootRefs_envSet (envSet s.env src none) dst (some p) q (by simp [hdst_env])
    have hdst_mid : envGet (envSet s.env src none) dst = none := by
      rw [envGet_envSet_ne s.env src dst none (fun heq => hne heq.symm), hget_dst]
    rw [hdst_mid, optEq_none, Nat.add_zero] at h2
    dsimp only [env']; omega
  have hwf' : WellFormed s' := by
    constructor
    · intro q hq
      have hne_p : q ≠ p := by intro heq; subst heq; have hnone := hwf.bounded q hq; rw [hnone] at hp; cases hp
      simp [s', heapUpdate_ne _ _ _ _ hne_p, hwf.bounded q hq]
    · intro q cq ch hq hmem
      simp only [s', heapUpdate] at hq
      by_cases hqp : q = p
      · subst hqp; simp only [ite_true] at hq; cases hq; exact hwf.dag q c ch hp hmem
      · simp only [hqp, ite_false] at hq; exact hwf.dag q cq ch hq hmem
    · intro q
      rw [hhr_eq q]; have hrr := hrr_eq q; have hrc := hwf.rcExact q
      by_cases hqp : q = p
      · subst hqp; rw [hp] at hrc; simp only [s', heapUpdate_same, c', hrr]; exact hrc
      · simp only [s', heapUpdate_ne _ _ _ _ hqp, hrr]; exact hrc
  have hs' : CardEnvSound s' (cardSet (cardSet Γ src .scalar) dst .unique) := by
    constructor
    · simp [s', env', hs.lenEq]
    · intro y
      by_cases hyd : y = dst
      · subst hyd; rw [cardGet_cardSet_same _ y .unique (by simp [hdst])]
        refine ⟨p, ?_⟩
        constructor
        · exact envGet_envSet_same (envSet s.env src none) y (some p) (by simp [hdst_env])
        · intro z hz; simp only [s', env']; rw [envGet_envSet_ne _ y z (some p) hz]
          by_cases hzs : z = src
          · subst hzs; rw [envGet_envSet_same s.env z none hsrc_env]; simp
          · rw [envGet_envSet_ne s.env src z none hzs]; exact hno_src.noOtherRoot z hzs
        · rw [hhr_eq p]; exact hno_src.noHeapAlias
      · rw [cardGet_cardSet_ne _ dst y .unique hyd]
        by_cases hys : y = src
        · subst hys; rw [cardGet_cardSet_same Γ y .scalar hsrc]
          simp only [CardSlotSound, s', env']
          rw [envGet_envSet_ne _ dst y (some p) hyd, envGet_envSet_same s.env y none hsrc_env]
        · rw [cardGet_cardSet_ne Γ src y .scalar hys]
          have hslot := hs.slotSound y
          have hget_y : envGet s'.env y = envGet s.env y := by
            simp only [s', env']
            rw [envGet_envSet_ne _ dst y (some p) hyd, envGet_envSet_ne s.env src y none hys]
          cases hc : cardGet Γ y with
          | scalar => rw [hc] at hslot; rw [CardSlotSound, hget_y]; exact hslot
          | unique =>
            rw [hc] at hslot; obtain ⟨py, hno⟩ := hslot
            have hpy_ne_p : py ≠ p := by
              intro heq; subst heq; exact hno.noOtherRoot src (fun heq => hys heq.symm) hno_src.boundAt
            refine ⟨py, ?_⟩
            constructor
            · rw [hget_y]; exact hno.boundAt
            · intro z hz
              by_cases hzd : z = dst
              · subst hzd; simp only [s', env']
                rw [envGet_envSet_same _ z (some p) (by simp [hdst_env])]
                intro heq; exact hpy_ne_p (Option.some.inj heq).symm
              · by_cases hzs : z = src
                · subst hzs; simp only [s', env']
                  rw [envGet_envSet_ne _ dst z (some p) hzd, envGet_envSet_same s.env z none hsrc_env]; simp
                · simp only [s', env']
                  rw [envGet_envSet_ne _ dst z (some p) hzd, envGet_envSet_ne s.env src z none hzs]
                  exact hno.noOtherRoot z hz
            · rw [hhr_eq py]; exact hno.noHeapAlias
          | knownShared =>
            rw [hc] at hslot; obtain ⟨py, cy, hgety, hpy, hrc2⟩ := hslot
            by_cases hpy_p : py = p
            · subst hpy_p; rw [hp] at hpy; cases hpy
              exact ⟨py, c', by rw [hget_y]; exact hgety, by simp [s'], hrc2⟩
            · exact ⟨py, cy, by rw [hget_y]; exact hgety, by simp [s', heapUpdate_ne _ _ _ _ hpy_p, hpy], hrc2⟩
          | borrowed =>
            rw [hc] at hslot; obtain ⟨py, cy, hgety, hpy, hrc1⟩ := hslot
            by_cases hpy_p : py = p
            · subst hpy_p; rw [hp] at hpy; cases hpy
              exact ⟨py, c', by rw [hget_y]; exact hgety, by simp [s'], hrc1⟩
            · exact ⟨py, cy, by rw [hget_y]; exact hgety, by simp [s', heapUpdate_ne _ _ _ _ hpy_p, hpy], hrc1⟩
          | dynamic =>
            rw [hc] at hslot; obtain ⟨py, cy, hgety, hpy, hrc1⟩ := hslot
            by_cases hpy_p : py = p
            · subst hpy_p; rw [hp] at hpy; cases hpy
              exact ⟨py, c', by rw [hget_y]; exact hgety, by simp [s'], hrc1⟩
            · exact ⟨py, cy, by rw [hget_y]; exact hgety, by simp [s', heapUpdate_ne _ _ _ _ hpy_p, hpy], hrc1⟩
  exact ⟨hwf', hs'⟩

theorem linearConsume_sound (s : State) (Γ Γ' : CardEnv)
    (hwf : WellFormed s) (hs : CardEnvSound s Γ)
    (src dst : VarId) (delta : Int) (mode : ReuseMode)
    (han : analyzeInstr Γ (.linearConsume src dst delta mode) = some Γ') :
    ∃ s', step s (.linearConsume src dst delta mode) = some s' ∧
      WellFormed s' ∧ CardEnvSound s' Γ' := by
  simp only [analyzeInstr] at han
  split at han
  · rename_i hcond
    have hne : src ≠ dst := by simp at hcond; exact hcond.1.1.1.1
    have hsrc : src < Γ.length := by simp at hcond; exact hcond.1.1.1.2
    have hdst : dst < Γ.length := by simp at hcond; exact hcond.1.1.2
    have hsrc_ns : cardGet Γ src ≠ .scalar := by simp at hcond; exact hcond.1.2
    have hdst_sc : cardGet Γ dst = .scalar := by simp at hcond; exact hcond.2
    have hsrc_env : src < s.env.length := by rw [hs.lenEq]; exact hsrc
    have hdst_env : dst < s.env.length := by rw [hs.lenEq]; exact hdst
    have hget_dst : envGet s.env dst = none := by
      have h := hs.slotSound dst; rw [hdst_sc] at h; exact h
    obtain ⟨p, c, hget_src, hp, hp_lt, hrc_pos⟩ :=
      cardEnvSound_nonScalar_implies_live s Γ hwf hs src hsrc_ns
    cases mode with
    | staticDirect =>
      dsimp only at han; split at han
      · rename_i huniq_b
        have huniq : cardGet Γ src = .unique := by simpa using huniq_b
        cases han
        obtain ⟨p', c', hget', hp', _, hno_src⟩ :=
          cardEnvSound_unique_implies_rc_one s Γ hwf hs src huniq
        rw [hget_src] at hget'; cases hget'; rw [hp] at hp'; cases hp'
        obtain ⟨hwf', hs'⟩ :=
          linearConsume_inPlace_sound s Γ hwf hs src dst p c delta 0 hne hsrc hdst hno_src hdst_sc hp
        refine ⟨_, ?_, hwf', hs'⟩
        simp [step, stepLinearConsume, hne, hsrc_env, hdst_env, hget_src, hget_dst, hp]
      · cases han
    | dynCheck =>
      dsimp only at han; split at han
      · rename_i huniq_b
        have huniq : cardGet Γ src = .unique := by simpa using huniq_b
        cases han
        obtain ⟨p', c', hget', hp', hrc1, hno_src⟩ :=
          cardEnvSound_unique_implies_rc_one s Γ hwf hs src huniq
        rw [hget_src] at hget'; cases hget'; rw [hp] at hp'; cases hp'
        obtain ⟨hwf', hs'⟩ :=
          linearConsume_inPlace_sound s Γ hwf hs src dst p c delta 1 hne hsrc hdst hno_src hdst_sc hp
        refine ⟨_, ?_, hwf', hs'⟩
        simp [step, stepLinearConsume, hne, hsrc_env, hdst_env, hget_src, hget_dst, hp, hrc1]
      · cases han
        by_cases hrc1 : c.rc = 1
        · have hno_src := rc_eq_one_implies_noMutablePlaceAlias s hwf src p c hget_src hp hrc1
          have hs_dem := cardEnvSound_of_demotion s hwf (demoteShared Γ) Γ (cardEnvDemotion_demoteShared Γ) hs
          have hdst_dem : cardGet (demoteShared Γ) dst = .scalar := by rw [cardGet_demoteShared, hdst_sc]; rfl
          obtain ⟨hwf', hs'⟩ :=
            linearConsume_inPlace_sound s (demoteShared Γ) hwf hs_dem src dst p c delta 1
              hne (by simp [hsrc]) (by simp [hdst]) hno_src hdst_dem hp
          refine ⟨_, ?_, hwf', hs'⟩
          simp [step, stepLinearConsume, hne, hsrc_env, hdst_env, hget_src, hget_dst, hp, hrc1]
        · have hrc2 : 2 ≤ c.rc := by omega
          have hgt1 : c.rc > 1 := by omega
          let hDec := heapUpdate s.heap p (some { c with rc := c.rc - 1 })
          let hInc := incChildren hDec c.children
          let fresh : Cell :=
            { rc := 1, gen := c.gen + 1, payload := c.payload + delta, children := c.children, tag := c.tag }
          let env' := envSet (envSet s.env src none) dst (some s.nextId)
          let s' : State :=
            { s with heap := heapUpdate hInc s.nextId (some fresh), env := env'
                   , nextId := s.nextId + 1, cowBranchChecks := s.cowBranchChecks + 1
                   , cowClones := s.cowClones + 1, heapAllocs := s.heapAllocs + 1 }
          have hstep : step s (.linearConsume src dst delta .dynCheck) = some s' := by
            simp [step, stepLinearConsume, hne, hsrc_env, hdst_env, hget_src, hget_dst, hp,
                  hrc1, hgt1, s', hDec, hInc, fresh, env']
          have hDec_dag : HeapDAG hDec := by
            intro q cq ch hq hmem; simp only [hDec, heapUpdate] at hq
            by_cases hqp : q = p
            · subst hqp; simp only [ite_true] at hq; cases hq; exact hwf.dag q c ch hp hmem
            · simp only [hqp, ite_false] at hq; exact hwf.dag q cq ch hq hmem
          have hDec_bd : HeapBounded hDec s.nextId := by
            intro q hq; have hne_p : q ≠ p := by omega
            simp [hDec, heapUpdate_ne _ _ _ _ hne_p, hwf.bounded q hq]
          have hhr_eq : ∀ q, heapRefs s'.heap s'.nextId q = heapRefs s.heap s.nextId q + countPtr c.children q := by
            intro q
            have h1 := heapRefs_heapUpdate_ge hInc s.nextId s.nextId q (some fresh) (Nat.le_refl _)
            have h2 : heapRefs hInc s.nextId q = heapRefs hDec s.nextId q :=
              incChildren_heapRefs hDec s.nextId c.children q
            have h3 : heapRefs hDec s.nextId q = heapRefs s.heap s.nextId q :=
              heapRefs_heapUpdate_same_children s.heap s.nextId p q c { c with rc := c.rc - 1 } hp rfl
            simp only [s', heapRefs, h1, h2, h3, cellRefs, heapUpdate_same, fresh]
          have hrr_eq : ∀ q, rootRefs env' q + (if p = q then 1 else 0) =
              rootRefs s.env q + (if s.nextId = q then 1 else 0) := by
            intro q
            have h1 := rootRefs_envSet s.env src none q hsrc_env
            rw [hget_src, optEq_none, Nat.add_zero] at h1
            have h2 := rootRefs_envSet (envSet s.env src none) dst (some s.nextId) q (by simp [hdst_env])
            have hdst_mid : envGet (envSet s.env src none) dst = none := by
              rw [envGet_envSet_ne s.env src dst none (fun heq => hne heq.symm), hget_dst]
            rw [hdst_mid, optEq_none, Nat.add_zero] at h2
            simp only [env', optEq] at h1 h2 ⊢
            by_cases hqp : p = q <;> by_cases hqn : s.nextId = q
            · subst hqp; omega
            · subst hqp; simp [hqn] at h1 h2 ⊢; omega
            · subst hqn; simp [hqp] at h1 h2 ⊢; omega
            · simp [hqp, hqn] at h1 h2 ⊢; omega
          have hwf' : WellFormed s' := by
            constructor
            · intro q hq; dsimp only [s'] at hq
              have hqn : q ≠ s.nextId := by omega
              simp only [s', heapUpdate_ne _ _ _ _ hqn]
              exact incChildren_bounded hDec s.nextId c.children hDec_bd q (by omega)
            · intro q cq ch hq hmem; simp only [s', heapUpdate] at hq
              by_cases hqn : q = s.nextId
              · subst hqn; simp only [ite_true] at hq; cases hq; have := hwf.dag p c ch hp hmem; omega
              · simp only [hqn, ite_false] at hq; exact incChildren_dag hDec c.children hDec_dag q cq ch hq hmem
            · intro q
              rw [hhr_eq q]; have hrr := hrr_eq q; have hrc := hwf.rcExact q
              by_cases hqn : q = s.nextId
              · rw [hqn] at hrc hrr ⊢
                have hnone := hwf.bounded s.nextId (Nat.le_refl s.nextId); rw [hnone] at hrc
                have hpn : p ≠ s.nextId := Nat.ne_of_lt hp_lt
                have hcnt : countPtr c.children s.nextId = 0 := by
                  rw [countPtr_zero_iff]; intro hmem; have := hwf.dag p c s.nextId hp hmem; omega
                simp only [s', heapUpdate_same, fresh, hcnt, Nat.add_zero]
                simp only [hpn, ite_false, ite_true, Nat.add_zero] at hrr; omega
              · have hnq : s.nextId ≠ q := fun heq => hqn heq.symm
                simp only [s', heapUpdate_ne _ _ _ _ hqn, hInc, incChildren_spec]
                by_cases hqp : q = p
                · subst hqp; rw [hp] at hrc
                  have hcnt : countPtr c.children q = 0 := by
                    rw [countPtr_zero_iff]; exact dag_no_self_loop s.heap hwf.dag q c hp
                  simp only [hDec, heapUpdate_same, hcnt, Nat.add_zero]
                  simp only [ite_true, hnq, ite_false, Nat.add_zero] at hrr; omega
                · have hpq : p ≠ q := fun heq => hqp heq.symm
                  simp only [hDec, heapUpdate_ne _ _ _ _ hqp]
                  simp only [hpq, hnq, ite_false, Nat.add_zero] at hrr
                  cases hq0 : s.heap q with
                  | none =>
                    rw [hq0] at hrc
                    have hcnt : countPtr c.children q = 0 := by
                      rw [countPtr_zero_iff]; intro hmem
                      have hcp := countPtr_pos_of_mem c.children q hmem
                      have hcr : cellRefs s.heap p q = countPtr c.children q := by simp [cellRefs, hp]
                      have hle := cellRefs_le_heapRefs s.heap s.nextId p q hp_lt; omega
                    rw [hrr, hrc.1, hrc.2, hcnt]; exact ⟨rfl, rfl⟩
                  | some cq => rw [hq0] at hrc; dsimp only; omega
          have hs' : CardEnvSound s' (cardSet (cardSet (demoteShared Γ) src .scalar) dst .unique) := by
            constructor
            · simp [s', env', hs.lenEq]
            · intro y
              by_cases hyd : y = dst
              · subst hyd; rw [cardGet_cardSet_same _ y .unique (by simp [hdst])]
                have hnone := hwf.bounded s.nextId (Nat.le_refl _)
                have hrc_n := hwf.rcExact s.nextId; rw [hnone] at hrc_n
                have hno_old : ∀ z, envGet s.env z ≠ some s.nextId :=
                  (rootRefs_zero_iff s.env s.nextId).mp hrc_n.1
                have hcnt_n : countPtr c.children s.nextId = 0 := by
                  rw [countPtr_zero_iff]; intro hmem; have := hwf.dag p c s.nextId hp hmem; omega
                refine ⟨s.nextId, ?_⟩
                constructor
                · exact envGet_envSet_same (envSet s.env src none) y (some s.nextId) (by simp [hdst_env])
                · intro z hz; simp only [s', env']; rw [envGet_envSet_ne _ y z (some s.nextId) hz]
                  by_cases hzs : z = src
                  · subst hzs; rw [envGet_envSet_same s.env z none hsrc_env]; simp
                  · rw [envGet_envSet_ne s.env src z none hzs]; exact hno_old z
                · rw [hhr_eq s.nextId, hrc_n.2, hcnt_n]
              · rw [cardGet_cardSet_ne _ dst y .unique hyd]
                by_cases hys : y = src
                · subst hys; rw [cardGet_cardSet_same _ y .scalar (by simp [hsrc])]
                  simp only [CardSlotSound, s', env']
                  rw [envGet_envSet_ne _ dst y (some s.nextId) hyd, envGet_envSet_same s.env y none hsrc_env]
                · rw [cardGet_cardSet_ne _ src y .scalar hys, cardGet_demoteShared]
                  have hslot := hs.slotSound y
                  have hget_y : envGet s'.env y = envGet s.env y := by
                    simp only [s', env']
                    rw [envGet_envSet_ne _ dst y (some s.nextId) hyd, envGet_envSet_ne s.env src y none hys]
                  cases hc : cardGet Γ y with
                  | scalar => rw [hc] at hslot; rw [CardSlotSound] at hslot; simp [CardSlotSound, hget_y, hslot]
                  | unique =>
                    rw [hc] at hslot; obtain ⟨py, hno⟩ := hslot
                    obtain ⟨_, _, hpy_lt, _⟩ := wellFormed_envGet_live s hwf y py hno.boundAt
                    have hcnt : countPtr c.children py = 0 :=
                      (countPtr_zero_iff c.children py).mpr (noMutablePlaceAlias_not_in_children s y py p c hno hp_lt hp)
                    simp only [show (StaticCard.unique == StaticCard.knownShared) = false from rfl]
                    refine ⟨py, ?_⟩
                    constructor
                    · rw [hget_y]; exact hno.boundAt
                    · intro z hz
                      by_cases hzd : z = dst
                      · subst hzd; simp only [s', env']
                        rw [envGet_envSet_same _ z (some s.nextId) (by simp [hdst_env])]
                        intro heq; exact absurd (Option.some.inj heq).symm (Nat.ne_of_lt hpy_lt)
                      · by_cases hzs : z = src
                        · subst hzs; simp only [s', env']
                          rw [envGet_envSet_ne _ dst z (some s.nextId) hzd, envGet_envSet_same s.env z none hsrc_env]; simp
                        · simp only [s', env']
                          rw [envGet_envSet_ne _ dst z (some s.nextId) hzd, envGet_envSet_ne s.env src z none hzs]
                          exact hno.noOtherRoot z hz
                    · rw [hhr_eq py, hno.noHeapAlias, hcnt]
                  | knownShared =>
                    rw [hc] at hslot; obtain ⟨py, cy, hgety, hpy, hrcy⟩ := hslot
                    obtain ⟨_, _, hpy_lt, _⟩ := wellFormed_envGet_live s hwf y py hgety
                    have hne_n : py ≠ s.nextId := Nat.ne_of_lt hpy_lt
                    simp only [beq_self_eq_true, ite_true, CardSlotSound]
                    by_cases hpy_p : py = p
                    · subst hpy_p; rw [hp] at hpy; cases hpy
                      exact ⟨py, { c with rc := c.rc - 1 + countPtr c.children py }, by rw [hget_y]; exact hgety,
                             by simp [s', heapUpdate_ne _ _ _ _ hne_n, hInc, incChildren_spec, hDec], by dsimp; omega⟩
                    · exact ⟨py, { cy with rc := cy.rc + countPtr c.children py }, by rw [hget_y]; exact hgety,
                             by simp [s', heapUpdate_ne _ _ _ _ hne_n, hInc, incChildren_spec, hDec,
                                      heapUpdate_ne _ _ _ _ hpy_p, hpy], by dsimp; omega⟩
                  | borrowed =>
                    rw [hc] at hslot; obtain ⟨py, cy, hgety, hpy, hrcy⟩ := hslot
                    obtain ⟨_, _, hpy_lt, _⟩ := wellFormed_envGet_live s hwf y py hgety
                    have hne_n : py ≠ s.nextId := Nat.ne_of_lt hpy_lt
                    simp only [show (StaticCard.borrowed == StaticCard.knownShared) = false from rfl, CardSlotSound]
                    by_cases hpy_p : py = p
                    · subst hpy_p; rw [hp] at hpy; cases hpy
                      exact ⟨py, { c with rc := c.rc - 1 + countPtr c.children py }, by rw [hget_y]; exact hgety,
                             by simp [s', heapUpdate_ne _ _ _ _ hne_n, hInc, incChildren_spec, hDec], by dsimp; omega⟩
                    · exact ⟨py, { cy with rc := cy.rc + countPtr c.children py }, by rw [hget_y]; exact hgety,
                             by simp [s', heapUpdate_ne _ _ _ _ hne_n, hInc, incChildren_spec, hDec,
                                      heapUpdate_ne _ _ _ _ hpy_p, hpy], by dsimp; omega⟩
                  | dynamic =>
                    rw [hc] at hslot; obtain ⟨py, cy, hgety, hpy, hrcy⟩ := hslot
                    obtain ⟨_, _, hpy_lt, _⟩ := wellFormed_envGet_live s hwf y py hgety
                    have hne_n : py ≠ s.nextId := Nat.ne_of_lt hpy_lt
                    simp only [show (StaticCard.dynamic == StaticCard.knownShared) = false from rfl, CardSlotSound]
                    by_cases hpy_p : py = p
                    · subst hpy_p; rw [hp] at hpy; cases hpy
                      exact ⟨py, { c with rc := c.rc - 1 + countPtr c.children py }, by rw [hget_y]; exact hgety,
                             by simp [s', heapUpdate_ne _ _ _ _ hne_n, hInc, incChildren_spec, hDec], by dsimp; omega⟩
                    · exact ⟨py, { cy with rc := cy.rc + countPtr c.children py }, by rw [hget_y]; exact hgety,
                             by simp [s', heapUpdate_ne _ _ _ _ hne_n, hInc, incChildren_spec, hDec,
                                      heapUpdate_ne _ _ _ _ hpy_p, hpy], by dsimp; omega⟩
          exact ⟨s', hstep, hwf', hs'⟩
  · cases han

theorem genLoop_unique_sound (iters : Nat) (s : State) (Γ : CardEnv)
    (hwf : WellFormed s) (hs : CardEnvSound s Γ)
    (x : VarId) (delta : Int) (mode : ReuseMode)
    (hx : x < Γ.length) (huniq : cardGet Γ x = .unique) :
    ∃ s', stepGenLoop iters s x delta mode = some s' ∧
      WellFormed s' ∧ CardEnvSound s' Γ := by
  induction iters generalizing s with
  | zero => exact ⟨s, rfl, hwf, hs⟩
  | succ k ih =>
    have han1 : analyzeInstr Γ (.genOverwrite x delta mode) = some (cardSet Γ x .unique) := by
      cases mode <;> simp [analyzeInstr, hx, huniq]
    obtain ⟨s₁, hstep1, hwf1, hs1⟩ := genOverwrite_sound s Γ _ hwf hs x delta mode han1
    have hs1' : CardEnvSound s₁ Γ := by
      constructor
      · simpa using hs1.lenEq
      · intro y; have h := hs1.slotSound y
        by_cases hyx : y = x
        · subst hyx; rw [cardGet_cardSet_same Γ y .unique hx] at h; rw [huniq]; exact h
        · rw [cardGet_cardSet_ne Γ x y .unique hyx] at h; exact h
    obtain ⟨s₂, hloop, hwf2, hs2⟩ := ih s₁ hwf1 hs1'
    refine ⟨s₂, ?_, hwf2, hs2⟩
    simp [stepGenLoop, show stepGenOverwrite s x delta mode = some s₁ from hstep1, hloop]

/-- Main Single-Instruction Soundness (Progress + Preservation). -/
theorem analyzeInstr_sound (s : State) (Γ Γ' : CardEnv) (i : Instr)
    (hwf : WellFormed s) (hs : CardEnvSound s Γ)
    (han : analyzeInstr Γ i = some Γ') :
    ∃ s', step s i = some s' ∧ WellFormed s' ∧ CardEnvSound s' Γ' := by
  cases i with
  | alloc dst tag initVal =>
    simp only [analyzeInstr] at han; split at han
    · rename_i hcond; cases han
      exact alloc_sound s Γ hwf hs dst tag initVal (by simp at hcond; exact hcond.1) (by simp at hcond; exact hcond.2)
    · cases han
  | allocWithChild dst child tag initVal =>
    simp only [analyzeInstr] at han; split at han
    · rename_i hcond; cases han
      exact allocWithChild_sound s Γ hwf hs dst child tag initVal
        (by simp at hcond; exact hcond.1.1.1.1) (by simp at hcond; exact hcond.1.1.1.2)
        (by simp at hcond; exact hcond.1.1.2) (by simp at hcond; exact hcond.1.2) (by simp at hcond; exact hcond.2)
    · cases han
  | genOverwrite x delta mode => exact genOverwrite_sound s Γ Γ' hwf hs x delta mode han
  | linearConsume src dst delta mode => exact linearConsume_sound s Γ Γ' hwf hs src dst delta mode han
  | dup src dst =>
    simp only [analyzeInstr] at han; split at han
    · rename_i hcond; cases han
      exact dup_sound s Γ hwf hs src dst
        (by simp at hcond; exact hcond.1.1.1.1) (by simp at hcond; exact hcond.1.1.1.2)
        (by simp at hcond; exact hcond.1.1.2) (by simp at hcond; exact hcond.1.2) (by simp at hcond; exact hcond.2)
    · cases han
  | dropShared x =>
    simp only [analyzeInstr] at han; split at han
    · rename_i hcond; cases han
      exact dropShared_sound s Γ hwf hs x (by simp at hcond; exact hcond.1) (by simp at hcond; exact hcond.2)
    · cases han
  | genLoop iters x delta mode =>
    simp only [analyzeInstr] at han; split at han
    · rename_i hcond
      have hx : x < Γ.length := by simp at hcond; exact hcond.1
      have hns : cardGet Γ x ≠ .scalar := by simp at hcond; exact hcond.2
      cases mode with
      | staticDirect =>
        dsimp only at han; split at han
        · rename_i huniq_b; cases han
          exact genLoop_unique_sound iters s Γ hwf hs x delta .staticDirect hx (by simpa using huniq_b)
        · cases han
      | dynCheck =>
        dsimp only at han
        cases iters with
        | zero => cases han; exact ⟨s, rfl, hwf, hs⟩
        | succ k =>
          dsimp only at han; split at han
          · rename_i huniq_b
            have huniq : cardGet Γ x = .unique := by simpa using huniq_b
            cases han
            obtain ⟨s', hloop, hwf', hs'⟩ := genLoop_unique_sound (k + 1) s Γ hwf hs x delta .dynCheck hx huniq
            have hs'' : CardEnvSound s' (cardSet Γ x .unique) := by
              constructor
              · simp [hs'.lenEq]
              · intro y
                by_cases hyx : y = x
                · subst hyx; rw [cardGet_cardSet_same Γ y .unique hx, ← huniq]; exact hs'.slotSound y
                · rw [cardGet_cardSet_ne Γ x y .unique hyx]; exact hs'.slotSound y
            exact ⟨s', hloop, hwf', hs''⟩
          · rename_i hnot_u; cases han
            have han1 : analyzeInstr Γ (.genOverwrite x delta .dynCheck) = some (cardSet (demoteShared Γ) x .unique) := by
              simp [analyzeInstr, hx, hns, hnot_u]
            obtain ⟨s₁, hstep1, hwf1, hs1⟩ := genOverwrite_sound s Γ _ hwf hs x delta .dynCheck han1
            obtain ⟨s₂, hloop, hwf2, hs2⟩ := genLoop_unique_sound k s₁ _ hwf1 hs1 x delta .dynCheck
              (by simp [hx]) (cardGet_cardSet_same (demoteShared Γ) x .unique (by simp [hx]))
            refine ⟨s₂, ?_, hwf2, hs2⟩
            simp [step, stepGenLoop, show stepGenOverwrite s x delta .dynCheck = some s₁ from hstep1, hloop]
    · cases han

/-- Multi-step Program Soundness (Progress + Preservation). -/
theorem analyzeProg_sound (s : State) (Γ Γ' : CardEnv) (prog : Prog)
    (hwf : WellFormed s) (hs : CardEnvSound s Γ)
    (han : analyzeProg Γ prog = some Γ') :
    ∃ s', exec s prog = some s' ∧ WellFormed s' ∧ CardEnvSound s' Γ' := by
  induction prog generalizing s Γ with
  | nil => simp only [analyzeProg] at han; cases han; exact ⟨s, rfl, hwf, hs⟩
  | cons i rest ih =>
    simp only [analyzeProg] at han
    cases hi : analyzeInstr Γ i with
    | none => rw [hi] at han; cases han
    | some Γ₁ =>
      rw [hi] at han
      obtain ⟨s₁, hstep, hwf₁, hs₁⟩ := analyzeInstr_sound s Γ Γ₁ i hwf hs hi
      obtain ⟨s₂, hexec, hwf₂, hs₂⟩ := ih s₁ Γ₁ hwf₁ hs₁ han
      exact ⟨s₂, by simp [exec, hstep, hexec], hwf₂, hs₂⟩

theorem stepGenOverwrite_stateEquiv {s₁ s₂ s₁' : State} {x : VarId} {delta : Int} {mode : ReuseMode}
    (heq : StateEquiv s₁ s₂) (hchk : s₂.cowBranchChecks ≤ s₁.cowBranchChecks)
    (hstep : stepGenOverwrite s₁ x delta mode = some s₁') :
    ∃ s₂', stepGenOverwrite s₂ x delta mode = some s₂' ∧
      StateEquiv s₁' s₂' ∧ s₂'.cowBranchChecks ≤ s₁'.cowBranchChecks := by
  simp only [stepGenOverwrite] at hstep ⊢
  rw [← heq.envEq, ← heq.heapEq]
  split at hstep
  · rename_i hx; simp only [hx, ite_true]
    cases hget : envGet s₁.env x with
    | none => rw [hget] at hstep; cases hstep
    | some p =>
      rw [hget] at hstep; dsimp only at hstep ⊢
      cases hp : s₁.heap p with
      | none => rw [hp] at hstep; cases hstep
      | some c =>
        rw [hp] at hstep; dsimp only at hstep ⊢
        cases mode with
        | staticDirect =>
          cases hstep
          refine ⟨overwriteInPlace s₂ p c delta 0, rfl, ?_, by simp [overwriteInPlace]; omega⟩
          exact { heapEq := by simp [overwriteInPlace, heq.heapEq], envEq := heq.envEq, nextIdEq := heq.nextIdEq
                , clonesEq := heq.clonesEq, reusesEq := by simp [overwriteInPlace, heq.reusesEq], allocsEq := heq.allocsEq }
        | dynCheck =>
          dsimp only at hstep ⊢; split at hstep
          · rename_i hrc1; simp only [hrc1, ite_true]; cases hstep
            refine ⟨overwriteInPlace s₂ p c delta 1, rfl, ?_, by simp [overwriteInPlace]; omega⟩
            exact { heapEq := by simp [overwriteInPlace, heq.heapEq], envEq := heq.envEq, nextIdEq := heq.nextIdEq
                  , clonesEq := heq.clonesEq, reusesEq := by simp [overwriteInPlace, heq.reusesEq], allocsEq := heq.allocsEq }
          · rename_i hrc_ne1; simp only [hrc_ne1]; split at hstep
            · rename_i hrc_gt1; simp only [hrc_gt1, ite_true]; cases hstep
              refine ⟨overwriteCowClone s₂ x p c delta, rfl, ?_, by simp [overwriteCowClone]; omega⟩
              exact { heapEq := by simp [overwriteCowClone, heq.heapEq, heq.nextIdEq]
                    , envEq := by simp [overwriteCowClone, heq.envEq, heq.nextIdEq]
                    , nextIdEq := by simp [overwriteCowClone, heq.nextIdEq]
                    , clonesEq := by simp [overwriteCowClone, heq.clonesEq]
                    , reusesEq := heq.reusesEq, allocsEq := by simp [overwriteCowClone, heq.allocsEq] }
            · cases hstep
  · cases hstep

theorem stepGenLoop_stateEquiv (iters : Nat) {s₁ s₂ s₁' : State} {x : VarId} {delta : Int} {mode : ReuseMode}
    (heq : StateEquiv s₁ s₂) (hchk : s₂.cowBranchChecks ≤ s₁.cowBranchChecks)
    (hstep : stepGenLoop iters s₁ x delta mode = some s₁') :
    ∃ s₂', stepGenLoop iters s₂ x delta mode = some s₂' ∧
      StateEquiv s₁' s₂' ∧ s₂'.cowBranchChecks ≤ s₁'.cowBranchChecks := by
  induction iters generalizing s₁ s₂ with
  | zero => cases hstep; exact ⟨s₂, rfl, heq, hchk⟩
  | succ k ih =>
    simp only [stepGenLoop] at hstep ⊢
    cases h1 : stepGenOverwrite s₁ x delta mode with
    | none => rw [h1] at hstep; cases hstep
    | some s₁m =>
      rw [h1] at hstep
      obtain ⟨s₂m, h2, heqm, hchkm⟩ := stepGenOverwrite_stateEquiv heq hchk h1
      rw [h2]; exact ih heqm hchkm hstep

theorem step_stateEquiv_congr {s₁ s₂ s₁' : State} {i : Instr}
    (heq : StateEquiv s₁ s₂) (hchk : s₂.cowBranchChecks ≤ s₁.cowBranchChecks)
    (hstep : step s₁ i = some s₁') :
    ∃ s₂', step s₂ i = some s₂' ∧ StateEquiv s₁' s₂' ∧ s₂'.cowBranchChecks ≤ s₁'.cowBranchChecks := by
  cases i with
  | alloc dst tag initVal =>
    simp only [step] at hstep ⊢; rw [← heq.envEq]; split at hstep
    · rename_i hdst; simp only [hdst, ite_true]
      cases hget : envGet s₁.env dst with
      | some _ => rw [hget] at hstep; cases hstep
      | none =>
        rw [hget] at hstep; cases hstep
        exact ⟨_, rfl, { heapEq := by simp [heq.heapEq, heq.nextIdEq], envEq := by simp [heq.envEq, heq.nextIdEq]
                       , nextIdEq := by simp [heq.nextIdEq], clonesEq := heq.clonesEq, reusesEq := heq.reusesEq
                       , allocsEq := by simp [heq.allocsEq] }, hchk⟩
    · cases hstep
  | allocWithChild dst child tag initVal =>
    simp only [step] at hstep ⊢; rw [← heq.envEq, ← heq.heapEq]; split at hstep
    · rename_i hcond; rw [ite_eq_left hcond]
      cases hgd : envGet s₁.env dst with
      | some _ => rw [hgd] at hstep; cases hstep
      | none =>
        rw [hgd] at hstep
        cases hgc : envGet s₁.env child with
        | none => rw [hgc] at hstep; cases hstep
        | some cp =>
          rw [hgc] at hstep; dsimp only at hstep ⊢
          cases hcp : s₁.heap cp with
          | none => rw [hcp] at hstep; cases hstep
          | some cc =>
            rw [hcp] at hstep; dsimp only at hstep ⊢; cases hstep
            exact ⟨_, rfl, { heapEq := by simp [heq.heapEq, heq.nextIdEq], envEq := by simp [heq.envEq, heq.nextIdEq]
                           , nextIdEq := by simp [heq.nextIdEq], clonesEq := heq.clonesEq, reusesEq := heq.reusesEq
                           , allocsEq := by simp [heq.allocsEq] }, hchk⟩
    · cases hstep
  | genOverwrite x delta mode => exact stepGenOverwrite_stateEquiv heq hchk hstep
  | linearConsume src dst delta mode =>
    simp only [step, stepLinearConsume] at hstep ⊢; rw [← heq.envEq, ← heq.heapEq]; split at hstep
    · rename_i hcond; rw [ite_eq_left hcond]
      cases hgs : envGet s₁.env src with
      | none => rw [hgs] at hstep; cases hstep
      | some p =>
        rw [hgs] at hstep
        cases hgd : envGet s₁.env dst with
        | some _ => rw [hgd] at hstep; cases hstep
        | none =>
          rw [hgd] at hstep; dsimp only at hstep ⊢
          cases hp : s₁.heap p with
          | none => rw [hp] at hstep; cases hstep
          | some c =>
            rw [hp] at hstep; dsimp only at hstep ⊢
            cases mode with
            | staticDirect =>
              cases hstep
              exact ⟨_, rfl, { heapEq := by simp [heq.heapEq], envEq := by simp [heq.envEq], nextIdEq := heq.nextIdEq
                             , clonesEq := heq.clonesEq, reusesEq := by simp [heq.reusesEq], allocsEq := heq.allocsEq }, hchk⟩
            | dynCheck =>
              dsimp only at hstep ⊢; split at hstep
              · rename_i hrc1; simp only [hrc1, ite_true]; cases hstep
                exact ⟨_, rfl, { heapEq := by simp [heq.heapEq], envEq := by simp [heq.envEq], nextIdEq := heq.nextIdEq
                               , clonesEq := heq.clonesEq, reusesEq := by simp [heq.reusesEq], allocsEq := heq.allocsEq },
                       by dsimp; omega⟩
              · rename_i hrc_ne1; simp only [hrc_ne1]; split at hstep
                · rename_i hrc_gt1; simp only [hrc_gt1, ite_true]; cases hstep
                  exact ⟨_, rfl, { heapEq := by simp [heq.heapEq, heq.nextIdEq], envEq := by simp [heq.envEq, heq.nextIdEq]
                                 , nextIdEq := by simp [heq.nextIdEq], clonesEq := by simp [heq.clonesEq]
                                 , reusesEq := heq.reusesEq, allocsEq := by simp [heq.allocsEq] }, by dsimp; omega⟩
                · cases hstep
    · cases hstep
  | dup src dst =>
    simp only [step] at hstep ⊢; rw [← heq.envEq, ← heq.heapEq]; split at hstep
    · rename_i hcond; rw [ite_eq_left hcond]
      cases hgs : envGet s₁.env src with
      | none => rw [hgs] at hstep; cases hstep
      | some p =>
        rw [hgs] at hstep
        cases hgd : envGet s₁.env dst with
        | some _ => rw [hgd] at hstep; cases hstep
        | none =>
          rw [hgd] at hstep; dsimp only at hstep ⊢
          cases hp : s₁.heap p with
          | none => rw [hp] at hstep; cases hstep
          | some c =>
            rw [hp] at hstep; dsimp only at hstep ⊢; cases hstep
            exact ⟨_, rfl, { heapEq := by simp [heq.heapEq], envEq := by simp [heq.envEq], nextIdEq := heq.nextIdEq
                           , clonesEq := heq.clonesEq, reusesEq := heq.reusesEq, allocsEq := heq.allocsEq }, hchk⟩
    · cases hstep
  | dropShared x =>
    simp only [step] at hstep ⊢; rw [← heq.envEq, ← heq.heapEq]; split at hstep
    · rename_i hx; simp only [hx, ite_true]
      cases hget : envGet s₁.env x with
      | none => rw [hget] at hstep; cases hstep
      | some p =>
        rw [hget] at hstep; dsimp only at hstep ⊢
        cases hp : s₁.heap p with
        | none => rw [hp] at hstep; cases hstep
        | some c =>
          rw [hp] at hstep; dsimp only at hstep ⊢; split at hstep
          · rename_i hrc2; simp only [hrc2, ite_true]; cases hstep
            exact ⟨_, rfl, { heapEq := by simp [heq.heapEq], envEq := by simp [heq.envEq], nextIdEq := heq.nextIdEq
                           , clonesEq := heq.clonesEq, reusesEq := heq.reusesEq, allocsEq := heq.allocsEq }, hchk⟩
          · cases hstep
    · cases hstep
  | genLoop iters x delta mode => exact stepGenLoop_stateEquiv iters heq hchk hstep

/-- Exact In-Place Generation Overwrite Loop Theorem. -/
theorem genLoop_static_zero_checks_and_exact_gen (k : Nat) (s : State) (x : VarId)
    (p : Nat) (c : Cell) (delta : Int)
    (hx : x < s.env.length) (hget : envGet s.env x = some p) (hp : s.heap p = some c) :
    ∃ s', stepGenLoop k s x delta .staticDirect = some s' ∧
      s'.env = s.env ∧ s'.nextId = s.nextId ∧
      s'.cowBranchChecks = s.cowBranchChecks ∧ s'.cowClones = s.cowClones ∧
      s'.heapAllocs = s.heapAllocs ∧ s'.inPlaceReuses = s.inPlaceReuses + k ∧
      s'.heap p = some { c with gen := c.gen + k, payload := c.payload + (k : Int) * delta } := by
  induction k generalizing s c with
  | zero => refine ⟨s, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩; simpa using hp
  | succ m ih =>
    let c₁ : Cell := { c with gen := c.gen + 1, payload := c.payload + delta }
    let s₁ := overwriteInPlace s p c delta 0
    have hstep1 : stepGenOverwrite s x delta .staticDirect = some s₁ := by
      simp [stepGenOverwrite, hx, hget, hp, s₁]
    obtain ⟨s', hloop, henv, hnid, hchk, hcln, hall, hreu, hheap⟩ :=
      ih s₁ c₁ hx hget (by simp [s₁, overwriteInPlace, c₁])
    refine ⟨s', by simp [stepGenLoop, hstep1, hloop], henv, hnid, ?_, hcln, hall, ?_, ?_⟩
    · simp only [s₁, overwriteInPlace, Nat.add_zero] at hchk; exact hchk
    · rw [hreu]; change (s.inPlaceReuses + 1) + m = s.inPlaceReuses + (m + 1); omega
    · rw [hheap]; congr 1; dsimp only [c₁]
      have hgen : c.gen + 1 + m = c.gen + (m + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 m]
      have hpay : c.payload + delta + (m : Int) * delta = c.payload + ((m + 1 : Nat) : Int) * delta := by
        rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]; omega
      simp [hgen, hpay]

theorem stepGenLoop_checks_mono (m : Nat) (s s' : State) (x : VarId) (delta : Int)
    (mode : ReuseMode) (h : stepGenLoop m s x delta mode = some s') :
    s.cowBranchChecks ≤ s'.cowBranchChecks := by
  induction m generalizing s with
  | zero => cases h; exact Nat.le_refl _
  | succ r ih =>
    simp only [stepGenLoop] at h
    cases hs0 : stepGenOverwrite s x delta mode with
    | none => rw [hs0] at h; cases h
    | some sm =>
      rw [hs0] at h; dsimp only at h
      have hle1 : s.cowBranchChecks ≤ sm.cowBranchChecks := by
        simp only [stepGenOverwrite] at hs0; split at hs0
        · cases hg : envGet s.env x with
          | none => rw [hg] at hs0; cases hs0
          | some q =>
            rw [hg] at hs0; dsimp only at hs0
            cases hq : s.heap q with
            | none => rw [hq] at hs0; cases hs0
            | some cq =>
              rw [hq] at hs0; dsimp only at hs0
              cases mode with
              | staticDirect => cases hs0; simp [overwriteInPlace]
              | dynCheck =>
                dsimp only at hs0; split at hs0
                · cases hs0; simp [overwriteInPlace]
                · split at hs0
                  · cases hs0; simp [overwriteCowClone]
                  · cases hs0
        · cases hs0
      exact Nat.le_trans hle1 (ih sm h)

/-- Exact Branch-Check Elimination on Counted Generation Loops. -/
theorem genLoop_dyn_vs_static_exact_savings (k : Nat) (s₁ s₂ : State) (Γ : CardEnv)
    (hwf : WellFormed s₁) (hs : CardEnvSound s₁ Γ) (heq : StateEquiv s₁ s₂)
    (x : VarId) (delta : Int) (hx : x < Γ.length) (huniq : cardGet Γ x = .unique) :
    ∃ s₁' s₂',
      stepGenLoop k s₁ x delta .dynCheck = some s₁' ∧
      stepGenLoop k s₂ x delta .staticDirect = some s₂' ∧
      StateEquiv s₁' s₂' ∧
      s₁'.cowBranchChecks - s₁.cowBranchChecks = k ∧
      s₂'.cowBranchChecks = s₂.cowBranchChecks ∧
      WellFormed s₁' ∧ CardEnvSound s₁' Γ := by
  induction k generalizing s₁ s₂ with
  | zero => exact ⟨s₁, s₂, rfl, rfl, heq, by omega, rfl, hwf, hs⟩
  | succ m ih =>
    have hx_env : x < s₁.env.length := by rw [hs.lenEq]; exact hx
    obtain ⟨p, c, hget, hp, hrc1, _⟩ := cardEnvSound_unique_implies_rc_one s₁ Γ hwf hs x huniq
    let s₁m := overwriteInPlace s₁ p c delta 1
    let s₂m := overwriteInPlace s₂ p c delta 0
    have h1 : stepGenOverwrite s₁ x delta .dynCheck = some s₁m := by
      simp [stepGenOverwrite, hx_env, hget, hp, hrc1, s₁m]
    have h2 : stepGenOverwrite s₂ x delta .staticDirect = some s₂m := by
      simp [stepGenOverwrite, ← heq.envEq, ← heq.heapEq, hx_env, hget, hp, s₂m]
    have heqm : StateEquiv s₁m s₂m :=
      { heapEq := by simp [s₁m, s₂m, overwriteInPlace, heq.heapEq], envEq := heq.envEq, nextIdEq := heq.nextIdEq
      , clonesEq := heq.clonesEq, reusesEq := by simp [s₁m, s₂m, overwriteInPlace, heq.reusesEq], allocsEq := heq.allocsEq }
    obtain ⟨s₁', s₂', hl1, hl2, heq', hchk1, hchk2, hwf', hs'⟩ :=
      ih s₁m s₂m (overwriteInPlace_wellFormed s₁ hwf p c delta 1 hp)
        (overwriteInPlace_cardEnvSound s₁ Γ hs p c delta 1 hp) heqm
    refine ⟨s₁', s₂', by simp [stepGenLoop, h1, hl1], by simp [stepGenLoop, h2, hl2], heq', ?_, ?_, hwf', hs'⟩
    · have hmono := stepGenLoop_checks_mono m s₁m s₁' x delta .dynCheck hl1
      simp only [s₁m, overwriteInPlace] at hchk1 hmono; omega
    · simp only [s₂m, overwriteInPlace, Nat.add_zero] at hchk2; exact hchk2

theorem step_elideInstr_equiv {s₁ s₂ : State} {Γ Γ' : CardEnv} {i : Instr}
    (hwf : WellFormed s₁) (hs : CardEnvSound s₁ Γ)
    (heq : StateEquiv s₁ s₂) (hchk : s₂.cowBranchChecks ≤ s₁.cowBranchChecks)
    (han : analyzeInstr Γ i = some Γ') :
    ∃ s₁' s₂',
      step s₁ i = some s₁' ∧ step s₂ (elideInstr Γ i) = some s₂' ∧
      StateEquiv s₁' s₂' ∧ s₂'.cowBranchChecks ≤ s₁'.cowBranchChecks ∧
      WellFormed s₁' ∧ CardEnvSound s₁' Γ' := by
  obtain ⟨s₁', hstep1, hwf1, hs1⟩ := analyzeInstr_sound s₁ Γ Γ' i hwf hs han
  cases i with
  | genOverwrite x delta mode =>
    cases mode with
    | staticDirect =>
      obtain ⟨s₂', hstep2, heq', hchk'⟩ := step_stateEquiv_congr heq hchk hstep1
      exact ⟨s₁', s₂', hstep1, hstep2, heq', hchk', hwf1, hs1⟩
    | dynCheck =>
      by_cases huniq : cardGet Γ x = .unique
      · rw [show elideInstr Γ (.genOverwrite x delta .dynCheck) = .genOverwrite x delta .staticDirect by simp [elideInstr, huniq]]
        have hx : x < Γ.length := by
          simp only [analyzeInstr] at han
          split at han
          · rename_i hc; simp at hc; exact hc.1
          · cases han
        have hx_env : x < s₁.env.length := by rw [hs.lenEq]; exact hx
        obtain ⟨p, c, hget, hp, hrc1, _⟩ := cardEnvSound_unique_implies_rc_one s₁ Γ hwf hs x huniq
        have hstep1_eq : s₁' = overwriteInPlace s₁ p c delta 1 := by
          have : step s₁ (.genOverwrite x delta .dynCheck) = some (overwriteInPlace s₁ p c delta 1) := by
            simp [step, stepGenOverwrite, hx_env, hget, hp, hrc1]
          rw [this] at hstep1; exact (Option.some.inj hstep1).symm
        subst hstep1_eq
        refine ⟨overwriteInPlace s₁ p c delta 1, overwriteInPlace s₂ p c delta 0, hstep1,
                by simp [step, stepGenOverwrite, ← heq.envEq, ← heq.heapEq, hx_env, hget, hp],
                { heapEq := by simp [overwriteInPlace, heq.heapEq], envEq := heq.envEq, nextIdEq := heq.nextIdEq
                , clonesEq := heq.clonesEq, reusesEq := by simp [overwriteInPlace, heq.reusesEq], allocsEq := heq.allocsEq },
                by simp [overwriteInPlace]; omega, hwf1, hs1⟩
      · rw [show elideInstr Γ (.genOverwrite x delta .dynCheck) = .genOverwrite x delta .dynCheck by simp [elideInstr, huniq]]
        obtain ⟨s₂', hstep2, heq', hchk'⟩ := step_stateEquiv_congr heq hchk hstep1
        exact ⟨s₁', s₂', hstep1, hstep2, heq', hchk', hwf1, hs1⟩
  | linearConsume src dst delta mode =>
    cases mode with
    | staticDirect =>
      obtain ⟨s₂', hstep2, heq', hchk'⟩ := step_stateEquiv_congr heq hchk hstep1
      exact ⟨s₁', s₂', hstep1, hstep2, heq', hchk', hwf1, hs1⟩
    | dynCheck =>
      by_cases huniq : cardGet Γ src = .unique
      · rw [show elideInstr Γ (.linearConsume src dst delta .dynCheck) = .linearConsume src dst delta .staticDirect by simp [elideInstr, huniq]]
        simp only [analyzeInstr] at han; split at han
        · rename_i hcond
          have hne : src ≠ dst := by simp at hcond; exact hcond.1.1.1.1
          have hsrc : src < Γ.length := by simp at hcond; exact hcond.1.1.1.2
          have hdst : dst < Γ.length := by simp at hcond; exact hcond.1.1.2
          have hdst_sc : cardGet Γ dst = .scalar := by simp at hcond; exact hcond.2
          have hsrc_env : src < s₁.env.length := by rw [hs.lenEq]; exact hsrc
          have hdst_env : dst < s₁.env.length := by rw [hs.lenEq]; exact hdst
          have hget_dst : envGet s₁.env dst = none := by have h := hs.slotSound dst; rw [hdst_sc] at h; exact h
          obtain ⟨p, c, hget_src, hp, hrc1, _⟩ := cardEnvSound_unique_implies_rc_one s₁ Γ hwf hs src huniq
          let c' : Cell := { c with gen := c.gen + 1, payload := c.payload + delta }
          let s₁_exp : State :=
            { s₁ with heap := heapUpdate s₁.heap p (some c'), env := envSet (envSet s₁.env src none) dst (some p)
                    , cowBranchChecks := s₁.cowBranchChecks + 1, inPlaceReuses := s₁.inPlaceReuses + 1 }
          let s₂_exp : State :=
            { s₂ with heap := heapUpdate s₂.heap p (some c'), env := envSet (envSet s₂.env src none) dst (some p)
                    , inPlaceReuses := s₂.inPlaceReuses + 1 }
          have h1eq : s₁' = s₁_exp := by
            have : step s₁ (.linearConsume src dst delta .dynCheck) = some s₁_exp := by
              simp [step, stepLinearConsume, hne, hsrc_env, hdst_env, hget_src, hget_dst, hp, hrc1, s₁_exp, c']
            rw [this] at hstep1; exact (Option.some.inj hstep1).symm
          subst h1eq
          refine ⟨s₁_exp, s₂_exp, hstep1,
                  by simp [step, stepLinearConsume, ← heq.envEq, ← heq.heapEq, hne, hsrc_env, hdst_env, hget_src, hget_dst, hp, s₂_exp, c'],
                  { heapEq := by simp [s₁_exp, s₂_exp, heq.heapEq], envEq := by simp [s₁_exp, s₂_exp, heq.envEq]
                  , nextIdEq := heq.nextIdEq, clonesEq := heq.clonesEq, reusesEq := by simp [s₁_exp, s₂_exp, heq.reusesEq]
                  , allocsEq := heq.allocsEq }, by simp [s₁_exp, s₂_exp]; omega, hwf1, hs1⟩
        · cases han
      · rw [show elideInstr Γ (.linearConsume src dst delta .dynCheck) = .linearConsume src dst delta .dynCheck by simp [elideInstr, huniq]]
        obtain ⟨s₂', hstep2, heq', hchk'⟩ := step_stateEquiv_congr heq hchk hstep1
        exact ⟨s₁', s₂', hstep1, hstep2, heq', hchk', hwf1, hs1⟩
  | genLoop iters x delta mode =>
    cases mode with
    | staticDirect =>
      obtain ⟨s₂', hstep2, heq', hchk'⟩ := step_stateEquiv_congr heq hchk hstep1
      exact ⟨s₁', s₂', hstep1, hstep2, heq', hchk', hwf1, hs1⟩
    | dynCheck =>
      by_cases huniq : cardGet Γ x = .unique
      · rw [show elideInstr Γ (.genLoop iters x delta .dynCheck) = .genLoop iters x delta .staticDirect by simp [elideInstr, huniq]]
        have hx : x < Γ.length := by
          simp only [analyzeInstr] at han
          split at han
          · rename_i hc; simp at hc; exact hc.1
          · cases han
        obtain ⟨s₁_l, s₂_l, hl1, hl2, heql, _, hchk2, _, _⟩ :=
          genLoop_dyn_vs_static_exact_savings iters s₁ s₂ Γ hwf hs heq x delta hx huniq
        have h1eq : s₁_l = s₁' := by
          rw [show step s₁ (.genLoop iters x delta .dynCheck) = some s₁_l from hl1] at hstep1
          exact Option.some.inj hstep1
        subst h1eq
        refine ⟨s₁_l, s₂_l, hstep1, hl2, heql, ?_, hwf1, hs1⟩
        have hmono := stepGenLoop_checks_mono iters s₁ s₁_l x delta .dynCheck hl1
        rw [hchk2]; omega
      · rw [show elideInstr Γ (.genLoop iters x delta .dynCheck) = .genLoop iters x delta .dynCheck by simp [elideInstr, huniq]]
        obtain ⟨s₂', hstep2, heq', hchk'⟩ := step_stateEquiv_congr heq hchk hstep1
        exact ⟨s₁', s₂', hstep1, hstep2, heq', hchk', hwf1, hs1⟩
  | alloc _ _ _ => obtain ⟨s₂', h2, heq', hchk'⟩ := step_stateEquiv_congr heq hchk hstep1; exact ⟨s₁', s₂', hstep1, h2, heq', hchk', hwf1, hs1⟩
  | allocWithChild _ _ _ _ => obtain ⟨s₂', h2, heq', hchk'⟩ := step_stateEquiv_congr heq hchk hstep1; exact ⟨s₁', s₂', hstep1, h2, heq', hchk', hwf1, hs1⟩
  | dup _ _ => obtain ⟨s₂', h2, heq', hchk'⟩ := step_stateEquiv_congr heq hchk hstep1; exact ⟨s₁', s₂', hstep1, h2, heq', hchk', hwf1, hs1⟩
  | dropShared _ => obtain ⟨s₂', h2, heq', hchk'⟩ := step_stateEquiv_congr heq hchk hstep1; exact ⟨s₁', s₂', hstep1, h2, heq', hchk', hwf1, hs1⟩

theorem elideRcChecks_equiv_aux (prog : Prog) (s₁ s₂ : State) (Γ Γ' : CardEnv)
    (hwf : WellFormed s₁) (hs : CardEnvSound s₁ Γ)
    (heq : StateEquiv s₁ s₂) (hchk : s₂.cowBranchChecks ≤ s₁.cowBranchChecks)
    (han : analyzeProg Γ prog = some Γ') :
    ∃ s₁' s₂',
      exec s₁ prog = some s₁' ∧ exec s₂ (elideRcChecks Γ prog) = some s₂' ∧
      StateEquiv s₁' s₂' ∧ s₂'.cowBranchChecks ≤ s₁'.cowBranchChecks ∧
      WellFormed s₂' ∧ CardEnvSound s₂' Γ' := by
  induction prog generalizing s₁ s₂ Γ with
  | nil =>
    simp only [analyzeProg] at han; cases han
    exact ⟨s₁, s₂, rfl, rfl, heq, hchk, stateEquiv_preserves_wellFormed heq hwf, stateEquiv_preserves_cardEnvSound heq hs⟩
  | cons i rest ih =>
    simp only [analyzeProg] at han
    cases hi : analyzeInstr Γ i with
    | none => rw [hi] at han; cases han
    | some Γ₁ =>
      rw [hi] at han
      obtain ⟨s₁m, s₂m, hstep1, hstep2, heqm, hchkm, hwfm, hsm⟩ := step_elideInstr_equiv hwf hs heq hchk hi
      obtain ⟨s₁', s₂', hex1, hex2, heq', hchk', hwf2', hs2'⟩ := ih s₁m s₂m Γ₁ hwfm hsm heqm hchkm han
      exact ⟨s₁', s₂', by simp [exec, hstep1, hex1], by simp [elideRcChecks, hi, exec, hstep2, hex2], heq', hchk', hwf2', hs2'⟩

/-- End-to-End Static Reuse Soundness Theorem (`UMP-1B`). -/
theorem elideRcChecks_preserves_semantics (s : State) (Γ Γ' : CardEnv) (prog : Prog)
    (hwf : WellFormed s) (hs : CardEnvSound s Γ)
    (han : analyzeProg Γ prog = some Γ') :
    ∃ s_dyn s_opt,
      exec s prog = some s_dyn ∧ exec s (elideRcChecks Γ prog) = some s_opt ∧
      StateEquiv s_dyn s_opt ∧ s_opt.cowBranchChecks ≤ s_dyn.cowBranchChecks ∧
      WellFormed s_opt ∧ CardEnvSound s_opt Γ' :=
  elideRcChecks_equiv_aux prog s s Γ Γ' hwf hs (StateEquiv.refl s) (Nat.le_refl _) han

/-- Constructs an `n`-stage linear consumer chain `src → dst₁ → dst₂ → ... → dstₙ`. -/
def buildLinearChain (src : VarId) : List (VarId × Int) → ReuseMode → Prog
  | [], _ => []
  | (dst, delta) :: rest, mode => .linearConsume src dst delta mode :: buildLinearChain dst rest mode

def linearChainFinalSlot (src : VarId) : List (VarId × Int) → VarId
  | [] => src
  | (dst, _) :: rest => linearChainFinalSlot dst rest

def ValidLinearChain (Γ : CardEnv) (src : VarId) : List (VarId × Int) → Prop
  | [] => src < Γ.length ∧ cardGet Γ src = .unique
  | (dst, _) :: rest =>
    src < Γ.length ∧ dst < Γ.length ∧ src ≠ dst ∧
    cardGet Γ src = .unique ∧ cardGet Γ dst = .scalar ∧
    ValidLinearChain (cardSet (cardSet Γ src .scalar) dst .unique) dst rest

/-- Arbitrary-Length Linear Consumer Chain Zero-Check & Zero-Alloc Theorem. -/
theorem linearChain_static_zero_checks_and_zero_allocs
    (steps : List (VarId × Int)) (s : State) (Γ : CardEnv)
    (src : VarId) (p : Nat) (c : Cell)
    (hwf : WellFormed s) (hs : CardEnvSound s Γ)
    (hvalid : ValidLinearChain Γ src steps)
    (hno : NoMutablePlaceAlias s src p) (hp : s.heap p = some c) :
    ∃ s', exec s (buildLinearChain src steps .staticDirect) = some s' ∧
      WellFormed s' ∧ s'.cowBranchChecks = s.cowBranchChecks ∧
      s'.cowClones = s.cowClones ∧ s'.heapAllocs = s.heapAllocs ∧
      s'.inPlaceReuses = s.inPlaceReuses + steps.length ∧
      NoMutablePlaceAlias s' (linearChainFinalSlot src steps) p ∧
      ∃ c', s'.heap p = some c' ∧ c'.gen = c.gen + steps.length := by
  induction steps generalizing s Γ src c with
  | nil => exact ⟨s, rfl, hwf, rfl, rfl, rfl, rfl, hno, ⟨c, hp, rfl⟩⟩
  | cons hd rest ih =>
    rcases hd with ⟨dst, delta⟩
    rcases hvalid with ⟨hsrc, hdst, hne, hsrc_u, hdst_sc, hvalid_rest⟩
    have hsrc_env : src < s.env.length := by rw [hs.lenEq]; exact hsrc
    have hdst_env : dst < s.env.length := by rw [hs.lenEq]; exact hdst
    have hget_dst : envGet s.env dst = none := by have h := hs.slotSound dst; rw [hdst_sc] at h; exact h
    let c₁ : Cell := { c with gen := c.gen + 1, payload := c.payload + delta }
    let s₁ : State :=
      { s with heap := heapUpdate s.heap p (some c₁), env := envSet (envSet s.env src none) dst (some p)
             , inPlaceReuses := s.inPlaceReuses + 1 }
    have hstep1 : step s (.linearConsume src dst delta .staticDirect) = some s₁ := by
      simp [step, stepLinearConsume, hne, hsrc_env, hdst_env, hno.boundAt, hget_dst, hp, s₁, c₁]
    obtain ⟨hwf₁, hs₁⟩ := linearConsume_inPlace_sound s Γ hwf hs src dst p c delta 0 hne hsrc hdst hno hdst_sc hp
    have hno₁ : NoMutablePlaceAlias s₁ dst p := by
      have hslot := hs₁.slotSound dst; rw [cardGet_cardSet_same _ dst .unique (by simp [hdst])] at hslot
      obtain ⟨p', hno'⟩ := hslot
      have hbd : envGet s₁.env dst = some p := envGet_envSet_same (envSet s.env src none) dst (some p) (by simp [hdst_env])
      have hpeq : p' = p := by have := hno'.boundAt; rw [hbd] at this; exact Option.some.inj this.symm
      subst hpeq; exact hno'
    obtain ⟨s', hexec, hwf', hchk, hcln, hall, hreu, hno', ⟨c', hp', hgen'⟩⟩ :=
      ih s₁ (cardSet (cardSet Γ src .scalar) dst .unique) dst c₁ hwf₁ hs₁ hvalid_rest hno₁ (by simp [s₁])
    refine ⟨s', by simp [buildLinearChain, exec, hstep1, hexec], hwf', hchk, hcln, hall, ?_, hno', ⟨c', hp', ?_⟩⟩
    · rw [hreu]; change (s.inPlaceReuses + 1) + rest.length = s.inPlaceReuses + (rest.length + 1); omega
    · rw [hgen']; change c.gen + 1 + rest.length = c.gen + (rest.length + 1); rw [Nat.add_assoc, Nat.add_comm 1 rest.length]

theorem cardEnvDemotion_of_zip_all (claimed proved : CardEnv)
    (hlen : claimed.length = proved.length)
    (hall : (List.zip claimed proved).all (fun p => StaticCard.isSoundDemotion p.1 p.2) = true) :
    CardEnvDemotion claimed proved := by
  refine ⟨hlen, ?_⟩
  intro x
  induction claimed generalizing proved x with
  | nil => cases proved with | nil => rfl | cons _ _ => simp at hlen
  | cons c cs ih =>
    cases proved with
    | nil => simp at hlen
    | cons p ps =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
      cases x with
      | zero => exact hall.1
      | succ k => simp only [List.length_cons] at hlen; exact ih ps (by omega) hall.2 k

/-- Soundness of the Tiny-TCB Certificate Verifier (`verifyPlanCert`). -/
theorem verifyPlanCert_sound (s : State) (provedInit : CardEnv) (cert : PlanCert)
    (hwf : WellFormed s) (hs : CardEnvSound s provedInit)
    (hcert : verifyPlanCert provedInit cert = true) :
    ∃ s', exec s cert.prog = some s' ∧ WellFormed s' := by
  simp only [verifyPlanCert, checkCardEnvDemotion, Bool.and_eq_true, beq_iff_eq] at hcert
  have hs_claimed := cardEnvSound_of_demotion s hwf cert.initClaimed provedInit
    (cardEnvDemotion_of_zip_all cert.initClaimed provedInit hcert.1.1 hcert.1.2) hs
  cases han : analyzeProg cert.initClaimed cert.prog with
  | none => rw [han] at hcert; simp at hcert
  | some Γ' =>
    obtain ⟨s', hex, hwf', _⟩ := analyzeProg_sound s cert.initClaimed Γ' cert.prog hwf hs_claimed han
    exact ⟨s', hex, hwf'⟩

/-! ============================================================================
    Part 6: Concrete Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

theorem neg_ctrl_staticDirect_after_dup_corrupts_alias :
    ∃ s_bad s_good c_bad c_good,
      exec (State.empty 2) [.alloc 0 1 10, .dup 0 1, .genOverwrite 0 5 .staticDirect] = some s_bad ∧
      exec (State.empty 2) [.alloc 0 1 10, .dup 0 1, .genOverwrite 0 5 .dynCheck] = some s_good ∧
      envGet s_bad.env 1 = some 0 ∧ s_bad.heap 0 = some c_bad ∧ c_bad.payload = 15 ∧
      envGet s_good.env 1 = some 0 ∧ s_good.heap 0 = some c_good ∧ c_good.payload = 10 ∧
      c_bad.payload ≠ c_good.payload ∧
      analyzeProg (CardEnv.empty 2) [.alloc 0 1 10, .dup 0 1, .genOverwrite 0 5 .staticDirect] = none := by
  refine ⟨_, _, { rc := 2, gen := 1, payload := 15, children := [], tag := 1 },
          { rc := 1, gen := 0, payload := 10, children := [], tag := 1 },
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, rfl⟩

theorem neg_ctrl_staticDirect_on_heap_aliased_child_corrupts_parent :
    ∃ s_bad s_good c_bad c_good,
      exec (State.empty 2) [.alloc 0 1 10, .allocWithChild 1 0 2 99, .genOverwrite 0 7 .staticDirect] = some s_bad ∧
      exec (State.empty 2) [.alloc 0 1 10, .allocWithChild 1 0 2 99, .genOverwrite 0 7 .dynCheck] = some s_good ∧
      s_bad.heap 0 = some c_bad ∧ c_bad.payload = 17 ∧
      s_good.heap 0 = some c_good ∧ c_good.payload = 10 ∧
      c_bad.payload ≠ c_good.payload ∧
      analyzeProg (CardEnv.empty 2) [.alloc 0 1 10, .allocWithChild 1 0 2 99, .genOverwrite 0 7 .staticDirect] = none := by
  refine ⟨_, _, { rc := 2, gen := 1, payload := 17, children := [], tag := 1 },
          { rc := 1, gen := 0, payload := 10, children := [], tag := 1 },
          rfl, rfl, rfl, rfl, rfl, rfl, by decide, rfl⟩

theorem neg_ctrl_linearConsume_on_shared_src_corrupts_alias :
    ∃ s_bad s_good c_bad c_good,
      exec (State.empty 3) [.alloc 0 1 42, .dup 0 1, .linearConsume 0 2 8 .staticDirect] = some s_bad ∧
      exec (State.empty 3) [.alloc 0 1 42, .dup 0 1, .linearConsume 0 2 8 .dynCheck] = some s_good ∧
      envGet s_bad.env 1 = some 0 ∧ s_bad.heap 0 = some c_bad ∧ c_bad.payload = 50 ∧
      envGet s_good.env 1 = some 0 ∧ s_good.heap 0 = some c_good ∧ c_good.payload = 42 ∧
      c_bad.payload ≠ c_good.payload ∧
      analyzeProg (CardEnv.empty 3) [.alloc 0 1 42, .dup 0 1, .linearConsume 0 2 8 .staticDirect] = none := by
  refine ⟨_, _, { rc := 2, gen := 1, payload := 50, children := [], tag := 1 },
          { rc := 1, gen := 0, payload := 42, children := [], tag := 1 },
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, rfl⟩

theorem neg_ctrl_demote_dynamic_to_unique_unsound :
    StaticCard.isSoundDemotion .unique .dynamic = false ∧
    ∃ s, WellFormed s ∧ CardSlotSound s 0 .dynamic ∧ ¬ CardSlotSound s 0 .unique := by
  refine ⟨rfl, ?_⟩
  have han : analyzeProg (CardEnv.empty 2) [.alloc 0 1 10, .dup 0 1] = some [.knownShared, .knownShared] := rfl
  obtain ⟨s, _, hwf, hs⟩ := analyzeProg_sound (State.empty 2) (CardEnv.empty 2) [.knownShared, .knownShared]
    [.alloc 0 1 10, .dup 0 1] (State.empty_wellFormed 2) (CardEnvSound.empty 2) han
  obtain ⟨p, c, hget, hp, hrc2⟩ := hs.slotSound 0
  refine ⟨s, hwf, ⟨p, c, hget, hp, by omega⟩, ?_⟩
  rintro ⟨p', hno⟩
  have hpeq : p' = p := by have := hno.boundAt; rw [hget] at this; exact Option.some.inj this.symm
  subst hpeq
  obtain ⟨c', hp', hrc1⟩ := noMutablePlaceAlias_implies_rc_eq_one s hwf 0 p' hno
  rw [hp] at hp'; cases hp'; omega

theorem neg_ctrl_cyclic_heap_violates_dag :
    let h : Heap := heapUpdate (fun _ => none) 0 (some { rc := 1, gen := 0, payload := 0, children := [0], tag := 0 })
    ¬ HeapDAG h ∧ rootRefs [] 0 = 0 ∧ heapRefs h 1 0 = 1 := by
  intro h
  refine ⟨?_, rfl, rfl⟩
  intro hdag
  exact Nat.lt_irrefl 0 (hdag 0 { rc := 1, gen := 0, payload := 0, children := [0], tag := 0 } 0 (by simp [h]) (by simp))

theorem neg_ctrl_unverified_elision_on_shared_loop_diverges :
    ∃ s_bad s_good c_bad c_good,
      exec (State.empty 2) [.alloc 0 1 10, .dup 0 1, .genLoop 3 0 1 .staticDirect] = some s_bad ∧
      exec (State.empty 2) [.alloc 0 1 10, .dup 0 1, .genLoop 3 0 1 .dynCheck] = some s_good ∧
      s_bad.heap 0 = some c_bad ∧ c_bad.payload = 13 ∧
      s_good.heap 0 = some c_good ∧ c_good.payload = 10 ∧
      c_bad.payload ≠ c_good.payload ∧
      analyzeProg (CardEnv.empty 2) [.alloc 0 1 10, .dup 0 1, .genLoop 3 0 1 .staticDirect] = none := by
  refine ⟨_, _, { rc := 2, gen := 3, payload := 13, children := [], tag := 1 },
          { rc := 1, gen := 0, payload := 10, children := [], tag := 1 },
          rfl, rfl, rfl, rfl, rfl, rfl, by decide, rfl⟩

theorem neg_ctrl_dropShared_invalidates_other_knownShared :
    ∃ s', exec (State.empty 2) [.alloc 0 1 10, .dup 0 1, .dropShared 0] = some s' ∧
      ¬ CardSlotSound s' 1 .knownShared := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨p, c, hget, hp, hrc2⟩
  have hp0 : p = 0 := Option.some.inj hget.symm; subst hp0
  have hc : c = { rc := 1, gen := 0, payload := 10, children := [], tag := 1 } := Option.some.inj hp.symm
  subst hc; dsimp at hrc2; omega

/-! ============================================================================
    Part 7: Kernel-Checked Executable Witnesses (`rfl` / `decide`) & Audits
    ============================================================================ -/

theorem witness_genLoop_4_static_zero_checks :
    let prog : Prog := [.alloc 0 1 100, .genLoop 4 0 5 .dynCheck]
    let optProg : Prog := elideRcChecks (CardEnv.empty 1) prog
    optProg = [.alloc 0 1 100, .genLoop 4 0 5 .staticDirect] ∧
    (match exec (State.empty 1) prog, exec (State.empty 1) optProg with
     | some s_dyn, some s_opt =>
       s_dyn.cowBranchChecks == 4 && s_opt.cowBranchChecks == 0 &&
       s_opt.cowClones == 0 && s_opt.heapAllocs == 1 && s_opt.inPlaceReuses == 4 &&
       (s_opt.heap 0 == some { rc := 1, gen := 4, payload := 120, children := [], tag := 1 })
     | _, _ => false) = true := ⟨rfl, rfl⟩

theorem witness_linearChain_3_static_zero_checks :
    let prog : Prog := .alloc 0 1 10 :: buildLinearChain 0 [(1, 1), (2, 2), (3, 3)] .dynCheck
    let optProg : Prog := elideRcChecks (CardEnv.empty 4) prog
    countStaticDirectSites optProg = 3 ∧
    (match exec (State.empty 4) prog, exec (State.empty 4) optProg with
     | some s_dyn, some s_opt =>
       s_dyn.cowBranchChecks == 3 && s_opt.cowBranchChecks == 0 &&
       s_opt.cowClones == 0 && s_opt.heapAllocs == 1 && s_opt.inPlaceReuses == 3 &&
       s_opt.env == [none, none, none, some 0] &&
       (s_opt.heap 0 == some { rc := 1, gen := 3, payload := 16, children := [], tag := 1 })
     | _, _ => false) = true := ⟨rfl, rfl⟩

theorem witness_mixed_dup_then_cow_then_static :
    let prog : Prog := [.alloc 0 1 10, .dup 0 1, .genOverwrite 0 5 .dynCheck, .genOverwrite 0 7 .dynCheck]
    let optProg : Prog := elideRcChecks (CardEnv.empty 2) prog
    optProg = [.alloc 0 1 10, .dup 0 1, .genOverwrite 0 5 .dynCheck, .genOverwrite 0 7 .staticDirect] ∧
    (match exec (State.empty 2) prog, exec (State.empty 2) optProg with
     | some s_dyn, some s_opt =>
       s_dyn.cowBranchChecks == 2 && s_opt.cowBranchChecks == 1 &&
       s_opt.cowClones == 1 && s_opt.inPlaceReuses == 1 &&
       (s_opt.heap 0 == some { rc := 1, gen := 0, payload := 10, children := [], tag := 1 }) &&
       (s_opt.heap 1 == some { rc := 1, gen := 2, payload := 22, children := [], tag := 1 })
     | _, _ => false) = true := ⟨rfl, rfl⟩

theorem witness_cert_verifier_accepts_demoted_and_rejects_promoted :
    verifyPlanCert [.unique] { initClaimed := [.dynamic], prog := [.genOverwrite 0 1 .dynCheck] } = true ∧
    verifyPlanCert [.dynamic] { initClaimed := [.unique], prog := [.genOverwrite 0 1 .staticDirect] } = false :=
  ⟨rfl, rfl⟩

/-! ### Zero-Trust Kernel Foundation Audits -/

/--
info: 'ZedVerify.PerceusNoAliasStaticReuseSound.noMutablePlaceAlias_iff_rc_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noMutablePlaceAlias_iff_rc_eq_one

/-- info: 'ZedVerify.PerceusNoAliasStaticReuseSound.cardEnvSound_unique_implies_rc_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cardEnvSound_unique_implies_rc_one

/-- info: 'ZedVerify.PerceusNoAliasStaticReuseSound.analyzeProg_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms analyzeProg_sound

/--
info: 'ZedVerify.PerceusNoAliasStaticReuseSound.elideRcChecks_preserves_semantics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms elideRcChecks_preserves_semantics

/--
info: 'ZedVerify.PerceusNoAliasStaticReuseSound.genLoop_static_zero_checks_and_exact_gen' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms genLoop_static_zero_checks_and_exact_gen

/--
info: 'ZedVerify.PerceusNoAliasStaticReuseSound.genLoop_dyn_vs_static_exact_savings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms genLoop_dyn_vs_static_exact_savings

/--
info: 'ZedVerify.PerceusNoAliasStaticReuseSound.linearChain_static_zero_checks_and_zero_allocs' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearChain_static_zero_checks_and_zero_allocs

/--
info: 'ZedVerify.PerceusNoAliasStaticReuseSound.verifyPlanCert_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verifyPlanCert_sound

/-- info: 'ZedVerify.PerceusNoAliasStaticReuseSound.neg_ctrl_staticDirect_after_dup_corrupts_alias' depends on axioms: [propext] -/
#guard_msgs in
#print axioms neg_ctrl_staticDirect_after_dup_corrupts_alias

/-- info: 'ZedVerify.PerceusNoAliasStaticReuseSound.neg_ctrl_staticDirect_on_heap_aliased_child_corrupts_parent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms neg_ctrl_staticDirect_on_heap_aliased_child_corrupts_parent

/--
info: 'ZedVerify.PerceusNoAliasStaticReuseSound.neg_ctrl_demote_dynamic_to_unique_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neg_ctrl_demote_dynamic_to_unique_unsound

/-- info: 'ZedVerify.PerceusNoAliasStaticReuseSound.witness_genLoop_4_static_zero_checks' depends on axioms: [propext] -/
#guard_msgs in
#print axioms witness_genLoop_4_static_zero_checks

end ZedVerify.PerceusNoAliasStaticReuseSound
