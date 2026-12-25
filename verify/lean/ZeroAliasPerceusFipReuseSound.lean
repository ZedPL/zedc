/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Zed Single-Origin Zero-Value-Aliasing Invariant, Deterministic Perceus
  Acyclic RC Completeness & Verified Fully-In-Place (`@inPlace` / FIP) Slot Reuse
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ZeroAliasPerceusFipReuseSound.lean

  Self-contained, zero-import, zero-trust Lean 4.36.0 formalization covering:

    Part 1 — Single-Origin Value Heap, Size Classes & Strict DAG Order
    Part 2 — Exact Reference-Count Accounting & Deterministic Perceus Acyclic
             RC Completeness (Zero Cycle Leaks Without Tracing GC)
    Part 3 — Pure Value Semantics, Structural Snapshots & Zero-Aliasing Isolation
    Part 4 — Zed Perceus + `@inPlace` (FIP) Abstract Machine & Static Contract Verifier
    Part 5 — Pure-Functional vs. In-Place FIP Simulation & Semantic Equivalence
    Part 6 — `@cryptosafe` Constant-Time Non-Interference & Side-Channel Preservation
    Part 7 — Fail-Closed Negative-Control Counterexample Theorems
    Part 8 — Kernel-Checked Executable Positive & Negative Witnesses
    Part 9 — End-to-End Composed Master Soundness Theorem

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/ZeroAliasPerceusFipReuseSound.lean
-/

namespace ZedVerify.ZeroAliasPerceusFipReuseSound

/-! ============================================================================
    Part 1: Single-Origin Value Heap, Size Classes & Strict DAG Order
    ============================================================================ -/

/-- Fixed allocation size classes for Perceus / FIP slot reuse matching. -/
inductive SizeClass where
  | sc0  -- leaf cell (0 child pointers)
  | sc1  -- unary cell (1 child pointer)
  | sc2  -- binary cell (2 child pointers)
  | sc3  -- ternary cell (3 child pointers)
  deriving DecidableEq, Repr

/-- Number of child pointer slots in a given `SizeClass`. -/
def SizeClass.arity : SizeClass → Nat
  | .sc0 => 0
  | .sc1 => 1
  | .sc2 => 2
  | .sc3 => 3

/-- Constructor tag for algebraic data types. -/
abbrev Tag := Nat

/-- Information-flow security label for `@cryptosafe` constant-time verification. -/
inductive SecurityLabel where
  | pub
  | sec
  deriving DecidableEq, Repr

/-- A heap-allocated value slot carrying exact Perceus reference count,
    constructor tag, fixed size class, scalar payload, child pointers,
    security classification, and single-origin birth address. -/
structure Slot where
  rc : Nat
  tag : Tag
  sizeClass : SizeClass
  payload : Int
  children : List Nat
  sec : SecurityLabel
  origin : Nat
  deriving DecidableEq, Repr

/-- Total map from heap address to optional live slot. -/
abbrev Heap := Nat → Option Slot

/-- Finite register/variable environment mapping slot index to optional heap address. -/
abbrev Env := List (Option Nat)

/-- Linear FIP reuse token pool pairing freed slot address with its fixed size class. -/
abbrev ReusePool := List (Nat × SizeClass)

/-- Concrete machine state for the Zed Perceus + FIP runtime. -/
structure MachineState where
  heap : Heap
  env : Env
  pool : ReusePool
  nextId : Nat
  allocCount : Nat
  freeCount : Nat
  reuseCount : Nat
  cowCount : Nat
  cryptoMode : Bool

/-- Pointwise heap update at address `p`. -/
def heapSet (h : Heap) (p : Nat) (v : Option Slot) : Heap :=
  fun q => if q = p then v else h q

theorem heapSet_self (h : Heap) (p : Nat) (v : Option Slot) :
    heapSet h p v p = v := by
  simp [heapSet]

theorem heapSet_ne (h : Heap) (p q : Nat) (v : Option Slot) (hne : q ≠ p) :
    heapSet h p v q = h q := by
  simp [heapSet, hne]

/-- Look up register `x` in `env`. -/
def envGet : Env → Nat → Option Nat
  | [], _ => none
  | v :: _, 0 => v
  | _ :: xs, n + 1 => envGet xs n

/-- Update register `x` in `env`, extending with `none` if out of bounds. -/
def envSet : Env → Nat → Option Nat → Env
  | [], 0, v => [v]
  | [], n + 1, v => none :: envSet [] n v
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: envSet xs n v

theorem envGet_set_self (env : Env) (x : Nat) (v : Option Nat) :
    envGet (envSet env x v) x = v := by
  induction env generalizing x with
  | nil =>
    induction x with
    | zero => rfl
    | succ k ih => simpa [envSet, envGet] using ih
  | cons hd tl ih =>
    cases x with
    | zero => rfl
    | succ k => simpa [envSet, envGet] using ih k

theorem envGet_set_ne (env : Env) (x y : Nat) (v : Option Nat) (hne : y ≠ x) :
    envGet (envSet env x v) y = envGet env y := by
  induction env generalizing x y with
  | nil =>
    cases x with
    | zero =>
      cases y with
      | zero => exact absurd rfl hne
      | succ k => simp [envSet, envGet]
    | succ j =>
      cases y with
      | zero => simp [envSet, envGet]
      | succ k =>
        have hne' : k ≠ j := fun h => hne (congrArg Nat.succ h)
        have ih_nil : ∀ a b, b ≠ a → envGet (envSet [] a v) b = envGet [] b := by
          intro a
          induction a with
          | zero =>
            intro b hb
            cases b with
            | zero => exact absurd rfl hb
            | succ b' => simp [envSet, envGet]
          | succ a' iha =>
            intro b hb
            cases b with
            | zero => simp [envSet, envGet]
            | succ b' =>
              have hb' : b' ≠ a' := fun h => hb (congrArg Nat.succ h)
              simpa [envSet, envGet] using iha b' hb'
        simpa [envSet, envGet] using ih_nil j k hne'
  | cons hd tl ih =>
    cases x with
    | zero =>
      cases y with
      | zero => exact absurd rfl hne
      | succ k => rfl
    | succ j =>
      cases y with
      | zero => rfl
      | succ k =>
        have hne' : k ≠ j := fun h => hne (congrArg Nat.succ h)
        simpa [envSet, envGet] using ih j k hne'

/-- Direct child edge `p -> c` in heap `h`. -/
def ChildEdge (h : Heap) (p c : Nat) : Prop :=
  ∃ s, h p = some s ∧ c ∈ s.children

/-- Non-empty directed path of length `≥ 1` from `p` to `q` in heap `h`. -/
inductive HeapPath (h : Heap) : Nat → Nat → Prop where
  | single {p c : Nat} : ChildEdge h p c → HeapPath h p c
  | step {p m q : Nat} : ChildEdge h p m → HeapPath h m q → HeapPath h p q

/-- Non-empty directed path of exact length `k ≥ 1` from `p` to `q`. -/
inductive HeapPathLen (h : Heap) : Nat → Nat → Nat → Prop where
  | single {p c : Nat} : ChildEdge h p c → HeapPathLen h 1 p c
  | step {k p m q : Nat} : ChildEdge h p m → HeapPathLen h k m q → HeapPathLen h (k + 1) p q

theorem heapPath_implies_has_parent {h : Heap} {a b : Nat} (hp : HeapPath h a b) :
    ∃ q sq, h q = some sq ∧ b ∈ sq.children := by
  induction hp with
  | single he =>
    rcases he with ⟨s, hs, hmem⟩
    exact ⟨_, s, hs, hmem⟩
  | step _ _ ih =>
    exact ih

/-- Zed's Single-Origin Value DAG Invariant:
    Every live slot `p` has:
    (1) `p < nextId`
    (2) `s.origin = p` (single-origin identity)
    (3) `s.rc > 0`
    (4) `s.children.length = s.sizeClass.arity`
    (5) every child `c ∈ s.children` satisfies `c < p` (strict topological DAG order)
    (6) every child `c ∈ s.children` is live (`h c ≠ none`). -/
structure SingleOriginDag (h : Heap) (nextId : Nat) : Prop where
  addr_lt : ∀ p s, h p = some s → p < nextId
  origin_eq : ∀ p s, h p = some s → s.origin = p
  rc_pos : ∀ p s, h p = some s → s.rc > 0
  arity_ok : ∀ p s, h p = some s → s.children.length = s.sizeClass.arity
  child_lt : ∀ p s c, h p = some s → c ∈ s.children → c < p
  child_live : ∀ p s c, h p = some s → c ∈ s.children → h c ≠ none

theorem singleOriginDag_edge_lt {h : Heap} {n p c : Nat}
    (hdag : SingleOriginDag h n) (he : ChildEdge h p c) : c < p := by
  rcases he with ⟨s, hs, hmem⟩
  exact hdag.child_lt p s c hs hmem

theorem singleOriginDag_no_self_loop {h : Heap} {n p : Nat}
    (hdag : SingleOriginDag h n) : ¬ ChildEdge h p p := by
  intro he
  have hlt := singleOriginDag_edge_lt hdag he
  exact Nat.lt_irrefl p hlt

theorem singleOriginDag_path_strictly_decreasing {h : Heap} {n p q : Nat}
    (hdag : SingleOriginDag h n) (hp : HeapPath h p q) : q < p := by
  induction hp with
  | single he => exact singleOriginDag_edge_lt hdag he
  | step he _ ih => exact Nat.lt_trans ih (singleOriginDag_edge_lt hdag he)

/-- Core Acyclicity Theorem: Single-Origin Value DAG forbids any cycle `p ->+ p`. -/
theorem singleOriginDag_acyclic {h : Heap} {n p : Nat}
    (hdag : SingleOriginDag h n) : ¬ HeapPath h p p := by
  intro hcyc
  exact Nat.lt_irrefl p (singleOriginDag_path_strictly_decreasing hdag hcyc)

/-- No mutual cycles `p ->+ q` and `q ->+ p`. -/
theorem singleOriginDag_no_mutual_cycle {h : Heap} {n p q : Nat}
    (hdag : SingleOriginDag h n) (hpq : HeapPath h p q) (hqp : HeapPath h q p) : False := by
  have h1 := singleOriginDag_path_strictly_decreasing hdag hpq
  have h2 := singleOriginDag_path_strictly_decreasing hdag hqp
  exact Nat.lt_irrefl p (Nat.lt_trans h2 h1)

/-- Every directed path starting at `p` has length strictly bounded by `p + 1` (i.e. `k ≤ p`). -/
theorem singleOriginDag_bounded_depth {h : Heap} {n k p q : Nat}
    (hdag : SingleOriginDag h n) (hp : HeapPathLen h k p q) : q + k ≤ p := by
  induction hp with
  | single he =>
    have hlt := singleOriginDag_edge_lt hdag he
    omega
  | step he _ ih =>
    have hlt := singleOriginDag_edge_lt hdag he
    omega

/-- The empty heap satisfies `SingleOriginDag` for any `nextId`. -/
theorem singleOriginDag_empty (n : Nat) : SingleOriginDag (fun _ => none) n := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p s hs; cases hs
  · intro p s hs; cases hs
  · intro p s hs; cases hs
  · intro p s hs; cases hs
  · intro p s c hs; cases hs
  · intro p s c hs; cases hs

/-- Fresh allocation at `nextId` with live children `< nextId` preserves `SingleOriginDag`. -/
theorem singleOriginDag_alloc_fresh {h : Heap} {n : Nat}
    (hdag : SingleOriginDag h n)
    (tag : Tag) (sc : SizeClass) (payload : Int) (children : List Nat) (lbl : SecurityLabel)
    (harity : children.length = sc.arity)
    (hch_live : ∀ c ∈ children, h c ≠ none) :
    SingleOriginDag
      (heapSet h n (some ⟨1, tag, sc, payload, children, lbl, n⟩))
      (n + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p s hs
    by_cases hp : p = n
    · omega
    · rw [heapSet_ne _ _ _ _ hp] at hs
      exact Nat.lt_succ_of_lt (hdag.addr_lt p s hs)
  · intro p s hs
    by_cases hp : p = n
    · subst hp
      rw [heapSet_self] at hs
      injection hs with hs'
      rw [← hs']
    · rw [heapSet_ne _ _ _ _ hp] at hs
      exact hdag.origin_eq p s hs
  · intro p s hs
    by_cases hp : p = n
    · subst hp
      rw [heapSet_self] at hs
      injection hs with hs'
      rw [← hs']
      exact Nat.zero_lt_one
    · rw [heapSet_ne _ _ _ _ hp] at hs
      exact hdag.rc_pos p s hs
  · intro p s hs
    by_cases hp : p = n
    · subst hp
      rw [heapSet_self] at hs
      injection hs with hs'
      rw [← hs']
      exact harity
    · rw [heapSet_ne _ _ _ _ hp] at hs
      exact hdag.arity_ok p s hs
  · intro p s c hs hmem
    by_cases hp : p = n
    · subst hp
      rw [heapSet_self] at hs
      injection hs with hs'
      rw [← hs'] at hmem
      have hlive := hch_live c hmem
      cases hc : h c with
      | none => exact absurd hc hlive
      | some cs => exact hdag.addr_lt c cs hc
    · rw [heapSet_ne _ _ _ _ hp] at hs
      exact hdag.child_lt p s c hs hmem
  · intro p s c hs hmem
    by_cases hp : p = n
    · subst hp
      rw [heapSet_self] at hs
      injection hs with hs'
      rw [← hs'] at hmem
      have hlive := hch_live c hmem
      cases hc : h c with
      | none => exact absurd hc hlive
      | some cs =>
        have hlt := hdag.addr_lt c cs hc
        have hne : c ≠ p := Nat.ne_of_lt hlt
        rw [heapSet_ne _ _ _ _ hne, hc]
        intro hcontra
        cases hcontra
    · rw [heapSet_ne _ _ _ _ hp] at hs
      have hlive := hdag.child_live p s c hs hmem
      have hlt_p := hdag.addr_lt p s hs
      have hlt_c := hdag.child_lt p s c hs hmem
      have hne : c ≠ n := Nat.ne_of_lt (Nat.lt_trans hlt_c hlt_p)
      rw [heapSet_ne _ _ _ _ hne]
      exact hlive

/-- In-place payload/tag/rc update on a live slot preserves `SingleOriginDag`. -/
theorem singleOriginDag_update_payload {h : Heap} {n p : Nat} {s : Slot}
    (hdag : SingleOriginDag h n) (hp : h p = some s)
    (newRc : Nat) (hrc : newRc > 0) (newTag : Tag) (newPayload : Int) :
    SingleOriginDag
      (heapSet h p (some { s with rc := newRc, tag := newTag, payload := newPayload }))
      n := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q sq hq
    by_cases heq : q = p
    · subst heq
      exact hdag.addr_lt q s hp
    · rw [heapSet_ne _ _ _ _ heq] at hq
      exact hdag.addr_lt q sq hq
  · intro q sq hq
    by_cases heq : q = p
    · subst heq
      rw [heapSet_self] at hq
      injection hq with hq'
      rw [← hq']
      exact hdag.origin_eq q s hp
    · rw [heapSet_ne _ _ _ _ heq] at hq
      exact hdag.origin_eq q sq hq
  · intro q sq hq
    by_cases heq : q = p
    · subst heq
      rw [heapSet_self] at hq
      injection hq with hq'
      rw [← hq']
      exact hrc
    · rw [heapSet_ne _ _ _ _ heq] at hq
      exact hdag.rc_pos q sq hq
  · intro q sq hq
    by_cases heq : q = p
    · subst heq
      rw [heapSet_self] at hq
      injection hq with hq'
      rw [← hq']
      exact hdag.arity_ok q s hp
    · rw [heapSet_ne _ _ _ _ heq] at hq
      exact hdag.arity_ok q sq hq
  · intro q sq c hq hmem
    by_cases heq : q = p
    · subst heq
      rw [heapSet_self] at hq
      injection hq with hq'
      rw [← hq'] at hmem
      exact hdag.child_lt q s c hp hmem
    · rw [heapSet_ne _ _ _ _ heq] at hq
      exact hdag.child_lt q sq c hq hmem
  · intro q sq c hq hmem
    by_cases hcp : c = p
    · subst hcp
      rw [heapSet_self]
      intro hcontra
      cases hcontra
    · rw [heapSet_ne _ _ _ _ hcp]
      by_cases heq : q = p
      · subst heq
        rw [heapSet_self] at hq
        injection hq with hq'
        rw [← hq'] at hmem
        exact hdag.child_live q s c hp hmem
      · rw [heapSet_ne _ _ _ _ heq] at hq
        exact hdag.child_live q sq c hq hmem

/-- In-place FIP slot reuse at address `p < n` with live children strictly `< p`
    preserves `SingleOriginDag` without growing `nextId`. -/
theorem singleOriginDag_reuse_slot {h : Heap} {n p : Nat}
    (hdag : SingleOriginDag h n) (hp_lt : p < n)
    (tag : Tag) (sc : SizeClass) (payload : Int) (children : List Nat) (lbl : SecurityLabel)
    (harity : children.length = sc.arity)
    (hch_lt : ∀ c ∈ children, c < p)
    (hch_live : ∀ c ∈ children, h c ≠ none) :
    SingleOriginDag
      (heapSet h p (some ⟨1, tag, sc, payload, children, lbl, p⟩))
      n := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q sq hq
    by_cases heq : q = p
    · subst heq; exact hp_lt
    · rw [heapSet_ne _ _ _ _ heq] at hq
      exact hdag.addr_lt q sq hq
  · intro q sq hq
    by_cases heq : q = p
    · subst heq
      rw [heapSet_self] at hq
      injection hq with hq'
      rw [← hq']
    · rw [heapSet_ne _ _ _ _ heq] at hq
      exact hdag.origin_eq q sq hq
  · intro q sq hq
    by_cases heq : q = p
    · subst heq
      rw [heapSet_self] at hq
      injection hq with hq'
      rw [← hq']
      exact Nat.zero_lt_one
    · rw [heapSet_ne _ _ _ _ heq] at hq
      exact hdag.rc_pos q sq hq
  · intro q sq hq
    by_cases heq : q = p
    · subst heq
      rw [heapSet_self] at hq
      injection hq with hq'
      rw [← hq']
      exact harity
    · rw [heapSet_ne _ _ _ _ heq] at hq
      exact hdag.arity_ok q sq hq
  · intro q sq c hq hmem
    by_cases heq : q = p
    · subst heq
      rw [heapSet_self] at hq
      injection hq with hq'
      rw [← hq'] at hmem
      exact hch_lt c hmem
    · rw [heapSet_ne _ _ _ _ heq] at hq
      exact hdag.child_lt q sq c hq hmem
  · intro q sq c hq hmem
    by_cases hcp : c = p
    · subst hcp
      rw [heapSet_self]
      intro hcontra
      cases hcontra
    · rw [heapSet_ne _ _ _ _ hcp]
      by_cases heq : q = p
      · subst heq
        rw [heapSet_self] at hq
        injection hq with hq'
        rw [← hq'] at hmem
        exact hch_live c hmem
      · rw [heapSet_ne _ _ _ _ heq] at hq
        exact hdag.child_live q sq c hq hmem

/-! ============================================================================
    Part 2: Exact Reference-Count Accounting & Deterministic Perceus Acyclic
            RC Completeness (Zero Cycle Leaks Without Tracing GC)
    ============================================================================ -/

/-- Count occurrences of `x` in a list of `Nat`. -/
def countNat (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => (if y = x then 1 else 0) + countNat x ys

theorem countNat_pos_iff (x : Nat) (xs : List Nat) :
    countNat x xs > 0 ↔ x ∈ xs := by
  induction xs with
  | nil => simp [countNat]
  | cons y ys ih =>
    by_cases h : y = x
    · subst h
      simp [countNat]
      omega
    · simp [countNat, h, ih, Ne.symm h]

/-- Count occurrences of root pointer `some p` in `env`. -/
def envCount (env : Env) (p : Nat) : Nat :=
  match env with
  | [] => 0
  | v :: vs => (if v = some p then 1 else 0) + envCount vs p

theorem envCount_pos_iff (env : Env) (p : Nat) :
    envCount env p > 0 ↔ some p ∈ env := by
  induction env with
  | nil => simp [envCount]
  | cons v vs ih =>
    by_cases h : v = some p
    · subst h
      simp [envCount]
      omega
    · simp [envCount, h, ih, Ne.symm h]

theorem envGet_some_implies_mem (env : Env) (x p : Nat) (h : envGet env x = some p) :
    some p ∈ env := by
  induction env generalizing x with
  | nil => simp [envGet] at h
  | cons v vs ih =>
    cases x with
    | zero =>
      simp [envGet] at h
      subst h
      exact List.Mem.head vs
    | succ k =>
      simp [envGet] at h
      exact List.Mem.tail v (ih k h)

theorem envCount_ge_two_of_distinct_regs (env : Env) (x y p : Nat)
    (hne : x ≠ y) (hx : envGet env x = some p) (hy : envGet env y = some p) :
    envCount env p ≥ 2 := by
  induction env generalizing x y with
  | nil => simp [envGet] at hx
  | cons v vs ih =>
    cases x with
    | zero =>
      cases y with
      | zero => exact absurd rfl hne
      | succ ky =>
        simp [envGet] at hx hy
        subst hx
        have hmem := envGet_some_implies_mem vs ky p hy
        have hpos := (envCount_pos_iff vs p).mpr hmem
        simp [envCount]
        omega
    | succ kx =>
      cases y with
      | zero =>
        simp [envGet] at hx hy
        subst hy
        have hmem := envGet_some_implies_mem vs kx p hx
        have hpos := (envCount_pos_iff vs p).mpr hmem
        simp [envCount]
        omega
      | succ ky =>
        simp [envGet] at hx hy
        have hne' : kx ≠ ky := fun h => hne (congrArg Nat.succ h)
        have hsub := ih kx ky hne' hx hy
        simp [envCount]
        omega

/-- Sum of inbound child references to `p` from all heap addresses `0 .. n - 1`. -/
def heapChildCount (h : Heap) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, p =>
    let cur := match h n with
      | none => 0
      | some s => countNat p s.children
    cur + heapChildCount h n p

theorem heapChildCount_pos_iff (h : Heap) (n p : Nat) :
    heapChildCount h n p > 0 ↔ ∃ q < n, ∃ s, h q = some s ∧ p ∈ s.children := by
  induction n with
  | zero =>
    simp [heapChildCount]
  | succ k ih =>
    constructor
    · intro hpos
      simp only [heapChildCount] at hpos
      cases hk : h k with
      | none =>
        rw [hk] at hpos
        dsimp only at hpos
        have hrest : heapChildCount h k p > 0 := by omega
        rcases ih.mp hrest with ⟨q, hq, s, hs, hmem⟩
        exact ⟨q, Nat.lt_succ_of_lt hq, s, hs, hmem⟩
      | some sk =>
        rw [hk] at hpos
        dsimp only at hpos
        by_cases hc : countNat p sk.children > 0
        · exact ⟨k, Nat.lt_succ_self k, sk, hk, (countNat_pos_iff p sk.children).mp hc⟩
        · have hrest : heapChildCount h k p > 0 := by omega
          rcases ih.mp hrest with ⟨q, hq, s, hs, hmem⟩
          exact ⟨q, Nat.lt_succ_of_lt hq, s, hs, hmem⟩
    · rintro ⟨q, hq, s, hs, hmem⟩
      simp only [heapChildCount]
      by_cases hqk : q = k
      · subst hqk
        rw [hs]
        dsimp only
        have hc := (countNat_pos_iff p s.children).mpr hmem
        omega
      · have hqlt : q < k := by omega
        have hrest := ih.mpr ⟨q, hqlt, s, hs, hmem⟩
        omega

/-- Total exact inbound reference count to address `p` from root environment and heap. -/
def inRefs (h : Heap) (env : Env) (nextId : Nat) (p : Nat) : Nat :=
  envCount env p + heapChildCount h nextId p

/-- Exact Perceus RC accounting + well-formed FIP reuse pool invariant. -/
structure RcExact (st : MachineState) : Prop where
  rc_matches : ∀ p s, st.heap p = some s → s.rc = inRefs st.heap st.env st.nextId p
  env_live : ∀ p, some p ∈ st.env → st.heap p ≠ none
  pool_dead : ∀ p sc, (p, sc) ∈ st.pool → st.heap p = none ∧ p < st.nextId
  pool_nodup : (st.pool.map Prod.fst).Nodup

/-- Complete well-formedness invariant combining Single-Origin DAG and Exact Perceus RC. -/
structure WellFormed (st : MachineState) : Prop where
  dag : SingleOriginDag st.heap st.nextId
  rc : RcExact st

/-- Reachability from the root environment `env` through heap child pointers. -/
inductive Reachable (h : Heap) (env : Env) : Nat → Prop where
  | root {p : Nat} : some p ∈ env → Reachable h env p
  | child {parent c : Nat} {s : Slot} :
      Reachable h env parent → h parent = some s → c ∈ s.children → Reachable h env c

theorem reachable_implies_exists_root {h : Heap} {env : Env} {p : Nat}
    (hr : Reachable h env p) : ∃ r, some r ∈ env := by
  induction hr with
  | root hmem => exact ⟨_, hmem⟩
  | child _ _ _ ih => exact ih

theorem inRefs_pos_implies_root_or_parent (h : Heap) (env : Env) (n p : Nat)
    (hpos : inRefs h env n p > 0) :
    some p ∈ env ∨ ∃ q < n, ∃ s, h q = some s ∧ p ∈ s.children := by
  unfold inRefs at hpos
  by_cases he : envCount env p > 0
  · exact Or.inl ((envCount_pos_iff env p).mp he)
  · have hh : heapChildCount h n p > 0 := by omega
    exact Or.inr ((heapChildCount_pos_iff h n p).mp hh)

/-- Strong induction helper: in a `WellFormed` single-origin DAG state, every live
    slot `p` at distance `d = nextId - p` from `nextId` is reachable from `env`. -/
theorem acyclic_live_implies_reachable_aux (st : MachineState) (hwf : WellFormed st) :
    ∀ d p s, st.nextId - p ≤ d → st.heap p = some s → Reachable st.heap st.env p := by
  intro d
  induction d with
  | zero =>
    intro p s hdist hp
    have hlt := hwf.dag.addr_lt p s hp
    omega
  | succ k ih =>
    intro p s hdist hp
    have hrc_pos : s.rc > 0 := hwf.dag.rc_pos p s hp
    have hrc_eq : s.rc = inRefs st.heap st.env st.nextId p := hwf.rc.rc_matches p s hp
    have hin_pos : inRefs st.heap st.env st.nextId p > 0 := by omega
    rcases inRefs_pos_implies_root_or_parent st.heap st.env st.nextId p hin_pos with
      hroot | ⟨q, hq_lt, sq, hsq, hmem⟩
    · exact Reachable.root hroot
    · have hp_lt_q : p < q := hwf.dag.child_lt q sq p hsq hmem
      have hdist_q : st.nextId - q ≤ k := by omega
      have hreach_q : Reachable st.heap st.env q := ih q sq hdist_q hsq
      exact Reachable.child hreach_q hsq hmem

/-- **Deterministic Perceus Acyclic RC Completeness (Zero Cycle Leaks Without Tracing GC):**
    In any `WellFormed` single-origin DAG state, EVERY live heap slot is reachable
    from the root environment `env`. No unreachable cycle or leaked cell can exist. -/
theorem perceus_zero_cycle_leaks (st : MachineState) (hwf : WellFormed st)
    (p : Nat) (s : Slot) (hp : st.heap p = some s) :
    Reachable st.heap st.env p :=
  acyclic_live_implies_reachable_aux st hwf (st.nextId - p) p s (Nat.le_refl _) hp

/-- **Complete Deterministic Reclamation:** When the root environment holds no live
    pointers, the entire heap is completely empty (zero leaked slots). -/
theorem wellFormed_empty_env_empty_heap (st : MachineState) (hwf : WellFormed st)
    (hempty : ∀ p, some p ∉ st.env) :
    ∀ p, st.heap p = none := by
  intro p
  cases hp : st.heap p with
  | none => rfl
  | some s =>
    have hreach := perceus_zero_cycle_leaks st hwf p s hp
    rcases reachable_implies_exists_root hreach with ⟨r, hr⟩
    exact absurd hr (hempty r)

/-- **Zero Dangling Pointers / Zero UAF:** Every reachable pointer is live in `st.heap`. -/
theorem wellFormed_reachable_implies_live (st : MachineState) (hwf : WellFormed st)
    {p : Nat} (hreach : Reachable st.heap st.env p) :
    st.heap p ≠ none := by
  induction hreach with
  | root hmem => exact hwf.rc.env_live _ hmem
  | child _ hs hmem _ => exact hwf.dag.child_live _ _ _ hs hmem

/-- **Single-Origin Zero-Value-Aliasing Theorem:**
    If a live slot `p` has `s.rc = 1` and is held by register `x` (`envGet st.env x = some p`),
    then:
    (1) no other register `y ≠ x` points to `p` (`envGet st.env y ≠ some p`), and
    (2) no live heap cell holds `p` as a child (`heapChildCount = 0`). -/
theorem unique_rc_one_zero_alias (st : MachineState) (hwf : WellFormed st)
    (x p : Nat) (s : Slot)
    (hp : st.heap p = some s) (hrc1 : s.rc = 1) (hx : envGet st.env x = some p) :
    (∀ y, y ≠ x → envGet st.env y ≠ some p) ∧
    (∀ q sq, st.heap q = some sq → p ∉ sq.children) := by
  have hin : inRefs st.heap st.env st.nextId p = 1 := by
    rw [← hwf.rc.rc_matches p s hp, hrc1]
  have hmem_x : some p ∈ st.env := envGet_some_implies_mem st.env x p hx
  have henv_pos : envCount st.env p > 0 := (envCount_pos_iff st.env p).mpr hmem_x
  unfold inRefs at hin
  have henv_eq1 : envCount st.env p = 1 := by omega
  have hheap_eq0 : heapChildCount st.heap st.nextId p = 0 := by omega
  constructor
  · intro y hne hy
    have hge2 := envCount_ge_two_of_distinct_regs st.env x y p (Ne.symm hne) hx hy
    omega
  · intro q sq hsq hmem
    have hq_lt := hwf.dag.addr_lt q sq hsq
    have hpos := (heapChildCount_pos_iff st.heap st.nextId p).mpr ⟨q, hq_lt, sq, hsq, hmem⟩
    omega

/-! ============================================================================
    Part 3: Pure Value Semantics, Structural Snapshots & Zero-Aliasing Isolation
    ============================================================================ -/

/-- Pure mathematical immutable value trees matching Zed's `SizeClass` arities 0..3. -/
inductive PureVal where
  | v0 (tag : Tag) (payload : Int)
  | v1 (tag : Tag) (payload : Int) (c0 : PureVal)
  | v2 (tag : Tag) (payload : Int) (c0 c1 : PureVal)
  | v3 (tag : Tag) (payload : Int) (c0 c1 c2 : PureVal)
  deriving DecidableEq, Repr

/-- Extract the constructor tag of a `PureVal`. -/
def PureVal.tag : PureVal → Tag
  | .v0 t _ => t
  | .v1 t _ _ => t
  | .v2 t _ _ _ => t
  | .v3 t _ _ _ _ => t

/-- Extract the scalar payload of a `PureVal`. -/
def PureVal.payload : PureVal → Int
  | .v0 _ v => v
  | .v1 _ v _ => v
  | .v2 _ v _ _ => v
  | .v3 _ v _ _ _ => v

/-- Replace the scalar payload of a `PureVal` (pure functional update). -/
def PureVal.withPayload (newPayload : Int) : PureVal → PureVal
  | .v0 t _ => .v0 t newPayload
  | .v1 t _ c0 => .v1 t newPayload c0
  | .v2 t _ c0 c1 => .v2 t newPayload c0 c1
  | .v3 t _ c0 c1 c2 => .v3 t newPayload c0 c1 c2

/-- Construct a `PureVal` from tag, payload, and child values matching `SizeClass`. -/
def mkPureVal (tag : Tag) (sc : SizeClass) (payload : Int) (cs : List PureVal) : Option PureVal :=
  match sc, cs with
  | .sc0, [] => some (.v0 tag payload)
  | .sc1, [a] => some (.v1 tag payload a)
  | .sc2, [a, b] => some (.v2 tag payload a b)
  | .sc3, [a, b, c] => some (.v3 tag payload a b c)
  | _, _ => none

/-- Fuel-bounded structural readback from heap `h` at address `p`. -/
def readVal (h : Heap) : Nat → Nat → Option PureVal
  | 0, _ => none
  | fuel + 1, p =>
    match h p with
    | none => none
    | some s =>
      match s.sizeClass, s.children with
      | .sc0, [] => some (.v0 s.tag s.payload)
      | .sc1, [c0] =>
        match readVal h fuel c0 with
        | some v0 => some (.v1 s.tag s.payload v0)
        | none => none
      | .sc2, [c0, c1] =>
        match readVal h fuel c0, readVal h fuel c1 with
        | some v0, some v1 => some (.v2 s.tag s.payload v0 v1)
        | _, _ => none
      | .sc3, [c0, c1, c2] =>
        match readVal h fuel c0, readVal h fuel c1, readVal h fuel c2 with
        | some v0, some v1, some v2 => some (.v3 s.tag s.payload v0 v1 v2)
        | _, _, _ => none
      | _, _ => none

/-- Fuel irrelevance: in a `SingleOriginDag`, any two fuels strictly greater than `p`
    produce the exact same `PureVal` snapshot. -/
theorem readVal_fuel_irrel {h : Heap} {n : Nat} (hdag : SingleOriginDag h n) :
    ∀ p f1 f2, p < f1 → p < f2 → readVal h f1 p = readVal h f2 p := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro f1 f2 hf1 hf2
    cases f1 with
    | zero => omega
    | succ k1 =>
      cases f2 with
      | zero => omega
      | succ k2 =>
        cases hp : h p with
        | none => simp [readVal, hp]
        | some s =>
          have hch := hdag.child_lt p s
          cases hsc : s.sizeClass <;> cases hcs : s.children with
          | nil => simp [readVal, hp, hsc, hcs]
          | cons c0 tl0 =>
            cases tl0 with
            | nil =>
              have h0 : c0 < p := hch c0 hp (by rw [hcs]; exact List.Mem.head _)
              have eq0 := ih c0 h0 k1 k2 (by omega) (by omega)
              simp [readVal, hp, hsc, hcs, eq0]
            | cons c1 tl1 =>
              cases tl1 with
              | nil =>
                have h0 : c0 < p := hch c0 hp (by rw [hcs]; exact List.Mem.head _)
                have h1 : c1 < p := hch c1 hp (by rw [hcs]; exact List.Mem.tail _ (List.Mem.head _))
                have eq0 := ih c0 h0 k1 k2 (by omega) (by omega)
                have eq1 := ih c1 h1 k1 k2 (by omega) (by omega)
                simp [readVal, hp, hsc, hcs, eq0, eq1]
              | cons c2 tl2 =>
                cases tl2 with
                | nil =>
                  have h0 : c0 < p := hch c0 hp (by rw [hcs]; exact List.Mem.head _)
                  have h1 : c1 < p := hch c1 hp (by rw [hcs]; exact List.Mem.tail _ (List.Mem.head _))
                  have h2 : c2 < p := hch c2 hp (by rw [hcs]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
                  have eq0 := ih c0 h0 k1 k2 (by omega) (by omega)
                  have eq1 := ih c1 h1 k1 k2 (by omega) (by omega)
                  have eq2 := ih c2 h2 k1 k2 (by omega) (by omega)
                  simp [readVal, hp, hsc, hcs, eq0, eq1, eq2]
                | cons c3 tl3 =>
                  simp [readVal, hp, hsc, hcs]

/-- Totality of readback: in a `SingleOriginDag`, every live slot `p` reads back
    to `some v` with any fuel `> p`. -/
theorem readVal_total_on_live {h : Heap} {n : Nat} (hdag : SingleOriginDag h n) :
    ∀ p s, h p = some s → ∀ f, p < f → ∃ v, readVal h f p = some v := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro s hp f hf
    cases f with
    | zero => omega
    | succ k =>
      have har := hdag.arity_ok p s hp
      cases hsc : s.sizeClass with
      | sc0 =>
        rw [hsc] at har
        cases hcs : s.children with
        | nil => exact ⟨.v0 s.tag s.payload, by simp [readVal, hp, hsc, hcs]⟩
        | cons _ _ => rw [hcs] at har; simp [SizeClass.arity] at har
      | sc1 =>
        rw [hsc] at har
        cases hcs : s.children with
        | nil => rw [hcs] at har; simp [SizeClass.arity] at har
        | cons c0 tl0 =>
          cases tl0 with
          | cons _ _ => rw [hcs] at har; simp [SizeClass.arity] at har
          | nil =>
            have hm0 : c0 ∈ s.children := by rw [hcs]; exact List.Mem.head _
            have hlt0 := hdag.child_lt p s c0 hp hm0
            have hlv0 := hdag.child_live p s c0 hp hm0
            cases hc0 : h c0 with
            | none => exact absurd hc0 hlv0
            | some sc0 =>
              rcases ih c0 hlt0 sc0 hc0 k (by omega) with ⟨v0, hv0⟩
              exact ⟨.v1 s.tag s.payload v0, by simp [readVal, hp, hsc, hcs, hv0]⟩
      | sc2 =>
        rw [hsc] at har
        cases hcs : s.children with
        | nil => rw [hcs] at har; simp [SizeClass.arity] at har
        | cons c0 tl0 =>
          cases tl0 with
          | nil => rw [hcs] at har; simp [SizeClass.arity] at har
          | cons c1 tl1 =>
            cases tl1 with
            | cons _ _ => rw [hcs] at har; simp [SizeClass.arity] at har
            | nil =>
              have hm0 : c0 ∈ s.children := by rw [hcs]; exact List.Mem.head _
              have hm1 : c1 ∈ s.children := by rw [hcs]; exact List.Mem.tail _ (List.Mem.head _)
              have hlt0 := hdag.child_lt p s c0 hp hm0
              have hlt1 := hdag.child_lt p s c1 hp hm1
              have hlv0 := hdag.child_live p s c0 hp hm0
              have hlv1 := hdag.child_live p s c1 hp hm1
              cases hc0 : h c0 with
              | none => exact absurd hc0 hlv0
              | some sc0 =>
                cases hc1 : h c1 with
                | none => exact absurd hc1 hlv1
                | some sc1 =>
                  rcases ih c0 hlt0 sc0 hc0 k (by omega) with ⟨v0, hv0⟩
                  rcases ih c1 hlt1 sc1 hc1 k (by omega) with ⟨v1, hv1⟩
                  exact ⟨.v2 s.tag s.payload v0 v1, by simp [readVal, hp, hsc, hcs, hv0, hv1]⟩
      | sc3 =>
        rw [hsc] at har
        cases hcs : s.children with
        | nil => rw [hcs] at har; simp [SizeClass.arity] at har
        | cons c0 tl0 =>
          cases tl0 with
          | nil => rw [hcs] at har; simp [SizeClass.arity] at har
          | cons c1 tl1 =>
            cases tl1 with
            | nil => rw [hcs] at har; simp [SizeClass.arity] at har
            | cons c2 tl2 =>
              cases tl2 with
              | cons _ _ => rw [hcs] at har; simp [SizeClass.arity] at har
              | nil =>
                have hm0 : c0 ∈ s.children := by rw [hcs]; exact List.Mem.head _
                have hm1 : c1 ∈ s.children := by rw [hcs]; exact List.Mem.tail _ (List.Mem.head _)
                have hm2 : c2 ∈ s.children := by rw [hcs]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
                have hlt0 := hdag.child_lt p s c0 hp hm0
                have hlt1 := hdag.child_lt p s c1 hp hm1
                have hlt2 := hdag.child_lt p s c2 hp hm2
                have hlv0 := hdag.child_live p s c0 hp hm0
                have hlv1 := hdag.child_live p s c1 hp hm1
                have hlv2 := hdag.child_live p s c2 hp hm2
                cases hc0 : h c0 with
                | none => exact absurd hc0 hlv0
                | some sc0 =>
                  cases hc1 : h c1 with
                  | none => exact absurd hc1 hlv1
                  | some sc1 =>
                    cases hc2 : h c2 with
                    | none => exact absurd hc2 hlv2
                    | some sc2 =>
                      rcases ih c0 hlt0 sc0 hc0 k (by omega) with ⟨v0, hv0⟩
                      rcases ih c1 hlt1 sc1 hc1 k (by omega) with ⟨v1, hv1⟩
                      rcases ih c2 hlt2 sc2 hc2 k (by omega) with ⟨v2, hv2⟩
                      exact ⟨.v3 s.tag s.payload v0 v1 v2, by simp [readVal, hp, hsc, hcs, hv0, hv1, hv2]⟩

/-- Frame theorem: mutating heap at `q` leaves `readVal` unchanged for any `p`
    where `p ≠ q` and `¬ HeapPath h p q`. -/
theorem readVal_frame_unreachable {h : Heap} (q : Nat) (v : Option Slot) :
    ∀ fuel p, p ≠ q → (¬ HeapPath h p q) →
      readVal (heapSet h q v) fuel p = readVal h fuel p := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro p hne hno
    cases hp : h p with
    | none =>
      simp [readVal, heapSet_ne _ _ _ _ hne, hp]
    | some s =>
      have hp' : heapSet h q v p = some s := by rw [heapSet_ne _ _ _ _ hne, hp]
      have step_child : ∀ c ∈ s.children, readVal (heapSet h q v) k c = readVal h k c := by
        intro c hmem
        have hce : ChildEdge h p c := ⟨s, hp, hmem⟩
        have hcne : c ≠ q := by
          intro hcq; subst hcq; exact hno (HeapPath.single hce)
        have hcno : ¬ HeapPath h c q := by
          intro hcp; exact hno (HeapPath.step hce hcp)
        exact ih c hcne hcno
      cases hsc : s.sizeClass <;> cases hcs : s.children with
      | nil => simp [readVal, hp, hp', hsc, hcs]
      | cons c0 tl0 =>
        cases tl0 with
        | nil =>
          have eq0 := step_child c0 (by rw [hcs]; exact List.Mem.head _)
          simp [readVal, hp, hp', hsc, hcs, eq0]
        | cons c1 tl1 =>
          cases tl1 with
          | nil =>
            have eq0 := step_child c0 (by rw [hcs]; exact List.Mem.head _)
            have eq1 := step_child c1 (by rw [hcs]; exact List.Mem.tail _ (List.Mem.head _))
            simp [readVal, hp, hp', hsc, hcs, eq0, eq1]
          | cons c2 tl2 =>
            cases tl2 with
            | nil =>
              have eq0 := step_child c0 (by rw [hcs]; exact List.Mem.head _)
              have eq1 := step_child c1 (by rw [hcs]; exact List.Mem.tail _ (List.Mem.head _))
              have eq2 := step_child c2 (by rw [hcs]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
              simp [readVal, hp, hp', hsc, hcs, eq0, eq1, eq2]
            | cons c3 tl3 =>
              simp [readVal, hp, hp', hsc, hcs]

/-- Fresh allocation frame theorem: allocating at `n` leaves `readVal` bit-identical
    for every existing slot `p < n` in a `SingleOriginDag`. -/
theorem readVal_alloc_fresh_frame {h : Heap} {n : Nat} (hdag : SingleOriginDag h n)
    (v : Option Slot) (fuel p : Nat) (hp_lt : p < n) :
    readVal (heapSet h n v) fuel p = readVal h fuel p := by
  apply readVal_frame_unreachable n v fuel p (Nat.ne_of_lt hp_lt)
  intro hpath
  have hlt := singleOriginDag_path_strictly_decreasing hdag hpath
  omega

/-- Updating only the scalar payload of slot `p` in a `SingleOriginDag` transforms
    `readVal` at `p` by `PureVal.withPayload newPayload`. -/
theorem readVal_update_payload_self {h : Heap} {n p fuel : Nat} {s : Slot}
    (hdag : SingleOriginDag h n) (hp : h p = some s) (newPayload : Int) :
    readVal (heapSet h p (some { s with payload := newPayload })) (fuel + 1) p =
      (readVal h (fuel + 1) p).map (PureVal.withPayload newPayload) := by
  let s' : Slot := { s with payload := newPayload }
  have hchild_eq : ∀ c ∈ s.children, readVal (heapSet h p (some s')) fuel c = readVal h fuel c := by
    intro c hmem
    have hlt : c < p := hdag.child_lt p s c hp hmem
    apply readVal_frame_unreachable p (some s') fuel c (Nat.ne_of_lt hlt)
    intro hpath
    have hlt2 := singleOriginDag_path_strictly_decreasing hdag hpath
    omega
  change readVal (heapSet h p (some s')) (fuel + 1) p =
    (readVal h (fuel + 1) p).map (PureVal.withPayload newPayload)
  have hs'_sc : s'.sizeClass = s.sizeClass := rfl
  have hs'_ch : s'.children = s.children := rfl
  have hs'_tag : s'.tag = s.tag := rfl
  have hs'_pay : s'.payload = newPayload := rfl
  cases hsc : s.sizeClass <;> cases hcs : s.children with
  | nil =>
    simp [readVal, heapSet_self, hp, hs'_sc, hs'_ch, hs'_tag, hs'_pay, hsc, hcs, PureVal.withPayload]
  | cons c0 tl0 =>
    cases tl0 with
    | nil =>
      have eq0 := hchild_eq c0 (by rw [hcs]; exact List.Mem.head _)
      simp only [readVal, heapSet_self, hp, hs'_sc, hs'_ch, hs'_tag, hs'_pay, hsc, hcs, eq0]
      cases readVal h fuel c0 <;> rfl
    | cons c1 tl1 =>
      cases tl1 with
      | nil =>
        have eq0 := hchild_eq c0 (by rw [hcs]; exact List.Mem.head _)
        have eq1 := hchild_eq c1 (by rw [hcs]; exact List.Mem.tail _ (List.Mem.head _))
        simp only [readVal, heapSet_self, hp, hs'_sc, hs'_ch, hs'_tag, hs'_pay, hsc, hcs, eq0, eq1]
        cases readVal h fuel c0 <;> cases readVal h fuel c1 <;> rfl
      | cons c2 tl2 =>
        cases tl2 with
        | nil =>
          have eq0 := hchild_eq c0 (by rw [hcs]; exact List.Mem.head _)
          have eq1 := hchild_eq c1 (by rw [hcs]; exact List.Mem.tail _ (List.Mem.head _))
          have eq2 := hchild_eq c2 (by rw [hcs]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
          simp only [readVal, heapSet_self, hp, hs'_sc, hs'_ch, hs'_tag, hs'_pay, hsc, hcs, eq0, eq1, eq2]
          cases readVal h fuel c0 <;> cases readVal h fuel c1 <;> cases readVal h fuel c2 <;> rfl
        | cons c3 tl3 =>
          simp [readVal, heapSet_self, hp, hs'_sc, hs'_ch, hsc, hcs]

/-- Zero-aliasing isolation: in a `WellFormed` state, if `p` has `rc = 1` and is
    owned by register `x`, then `p` is not reachable along any `HeapPath` from
    any other register `y ≠ x`. -/
theorem unique_rc_one_not_reachable_from_other {st : MachineState} (hwf : WellFormed st)
    (x y p py : Nat) (s : Slot)
    (hp : st.heap p = some s) (hrc1 : s.rc = 1)
    (hx : envGet st.env x = some p) (hy : envGet st.env y = some py) (hne : y ≠ x) :
    py ≠ p ∧ ¬ HeapPath st.heap py p := by
  have ⟨hreg, hno_parent⟩ := unique_rc_one_zero_alias st hwf x p s hp hrc1 hx
  constructor
  · intro heq
    subst heq
    exact hreg y hne hy
  · intro hpath
    rcases heapPath_implies_has_parent hpath with ⟨q, sq, hsq, hmem⟩
    exact hno_parent q sq hsq hmem

/-- **Zero-Aliasing In-Place Mutation Isolation Theorem:**
    Mutating a unique `rc = 1` slot `p` (owned by register `x`) in place leaves
    the pure value snapshot of EVERY other register `y ≠ x` bit-identical! -/
theorem zero_alias_in_place_mutation_isolates_others {st : MachineState} (hwf : WellFormed st)
    (x y p py : Nat) (s : Slot) (v : Option Slot) (fuel : Nat)
    (hp : st.heap p = some s) (hrc1 : s.rc = 1)
    (hx : envGet st.env x = some p) (hy : envGet st.env y = some py) (hne : y ≠ x) :
    readVal (heapSet st.heap p v) fuel py = readVal st.heap fuel py := by
  have ⟨hpy_ne, hno_path⟩ :=
    unique_rc_one_not_reachable_from_other hwf x y p py s hp hrc1 hx hy hne
  exact readVal_frame_unreachable p v fuel py hpy_ne hno_path


/-! ============================================================================
    Part 4: Zed Perceus + `@inPlace` (FIP) Abstract Machine & Static Verifier
    ============================================================================ -/

/-- Pop the first reuse token matching `sc` from a linear `ReusePool`. -/
def poolPop : ReusePool → SizeClass → Option (Nat × ReusePool)
  | [], _ => none
  | (p, sc') :: rest, sc =>
    if sc' = sc then some (p, rest)
    else
      match poolPop rest sc with
      | none => none
      | some (q, rest') => some (q, (p, sc') :: rest')

theorem poolPop_mem {pool pool' : ReusePool} {sc : SizeClass} {p : Nat}
    (h : poolPop pool sc = some (p, pool')) : (p, sc) ∈ pool := by
  induction pool generalizing pool' with
  | nil => simp [poolPop] at h
  | cons hd tl ih =>
    rcases hd with ⟨q, sc'⟩
    simp only [poolPop] at h
    by_cases hsc : sc' = sc
    · subst hsc
      simp at h
      rcases h with ⟨rfl, _⟩
      exact List.Mem.head tl
    · simp [hsc] at h
      cases hpop : poolPop tl sc with
      | none => rw [hpop] at h; cases h
      | some res =>
        rcases res with ⟨r, rpool⟩
        rw [hpop] at h
        simp at h
        rcases h with ⟨rfl, _⟩
        exact List.Mem.tail _ (ih hpop)

theorem poolPop_subset {pool pool' : ReusePool} {sc : SizeClass} {p : Nat}
    (h : poolPop pool sc = some (p, pool')) :
    ∀ x, x ∈ pool' → x ∈ pool := by
  induction pool generalizing pool' p with
  | nil => simp [poolPop] at h
  | cons hd tl ih =>
    rcases hd with ⟨q, sc'⟩
    simp only [poolPop] at h
    by_cases hsc : sc' = sc
    · subst hsc
      simp at h
      rcases h with ⟨_, rfl⟩
      intro x hx
      exact List.Mem.tail _ hx
    · simp [hsc] at h
      cases hpop : poolPop tl sc with
      | none => rw [hpop] at h; cases h
      | some res =>
        rcases res with ⟨r, rpool⟩
        rw [hpop] at h
        simp at h
        rcases h with ⟨_, rfl⟩
        intro x hx
        cases hx with
        | head => exact List.Mem.head tl
        | tail _ hmem => exact List.Mem.tail _ (ih hpop x hmem)

theorem poolPop_length {pool pool' : ReusePool} {sc : SizeClass} {p : Nat}
    (h : poolPop pool sc = some (p, pool')) :
    pool'.length + 1 = pool.length := by
  induction pool generalizing pool' p with
  | nil => simp [poolPop] at h
  | cons hd tl ih =>
    rcases hd with ⟨q, sc'⟩
    simp only [poolPop] at h
    by_cases hsc : sc' = sc
    · subst hsc
      simp at h
      rcases h with ⟨_, rfl⟩
      simp
    · simp [hsc] at h
      cases hpop : poolPop tl sc with
      | none => rw [hpop] at h; cases h
      | some res =>
        rcases res with ⟨r, rpool⟩
        rw [hpop] at h
        simp at h
        rcases h with ⟨_, rfl⟩
        have hlen := ih hpop
        simp
        omega

/-- Resolve a list of child variable indices to heap addresses in `env`. -/
def resolveChildVars (env : Env) : List Nat → Option (List Nat)
  | [] => some []
  | v :: vs =>
    match envGet env v, resolveChildVars env vs with
    | some p, some ps => some (p :: ps)
    | _, _ => none

theorem resolveChildVars_length (env : Env) (vs ps : List Nat)
    (h : resolveChildVars env vs = some ps) : ps.length = vs.length := by
  induction vs generalizing ps with
  | nil =>
    simp [resolveChildVars] at h
    subst h
    rfl
  | cons v tl ih =>
    simp only [resolveChildVars] at h
    cases hv : envGet env v with
    | none => rw [hv] at h; cases h
    | some p =>
      rw [hv] at h
      cases htl : resolveChildVars env tl with
      | none => rw [htl] at h; cases h
      | some qs =>
        rw [htl] at h
        injection h with h'
        subst h'
        simp [ih qs htl]

/-- Increment RC of a list of child pointers in `heap`. -/
def incChildrenRc (h : Heap) : List Nat → Option Heap
  | [] => some h
  | c :: cs =>
    match h c with
    | none => none
    | some s => incChildrenRc (heapSet h c (some { s with rc := s.rc + 1 })) cs

/-- Assign a list of child addresses into destination registers. -/
def envSetList (env : Env) : List Nat → List Nat → Option Env
  | [], [] => some env
  | d :: ds, p :: ps => envSetList (envSet env d (some p)) ds ps
  | _, _ => none

/-- Fuel-bounded Perceus cascading drop on a heap pointer `p`.
    Returns `(newHeap, freedCount)`. -/
def dropPtr : Nat → Heap → Nat → Heap × Nat
  | 0, h, _ => (h, 0)
  | fuel + 1, h, p =>
    match h p with
    | none => (h, 0)
    | some s =>
      if s.rc > 1 then
        (heapSet h p (some { s with rc := s.rc - 1 }), 0)
      else
        let h1 := heapSet h p none
        let rec dropList : List Nat → Heap → Nat → Heap × Nat
          | [], hc, acc => (hc, acc)
          | c :: cs, hc, acc =>
            let (hc', n') := dropPtr fuel hc c
            dropList cs hc' (acc + n')
        dropList s.children h1 1

/-- Low-ZIR Perceus + `@inPlace` (FIP) instruction set. -/
inductive Instr where
  | nop
  | alloc (dst : Nat) (tag : Tag) (sc : SizeClass) (payload : Int)
      (childVars : List Nat) (lbl : SecurityLabel)
  | dup (dst : Nat) (src : Nat)
  | drop (src : Nat)
  | dismantleToPool (src : Nat) (childDsts : List Nat)
  | reuseFromPool (dst : Nat) (tag : Tag) (sc : SizeClass) (payload : Int)
      (childVars : List Nat) (lbl : SecurityLabel)
  | updatePayloadInPlace (src : Nat) (newPayload : Int)
  deriving DecidableEq, Repr

/-- Single-step executable semantics of Zed Perceus + FIP instructions. -/
def execInstr (st : MachineState) (ins : Instr) : Option MachineState :=
  match ins with
  | .nop => some st
  | .alloc dst tag sc payload childVars lbl =>
    if childVars.length != sc.arity then none
    else
      match resolveChildVars st.env childVars with
      | none => none
      | some cPtrs =>
        match incChildrenRc st.heap cPtrs with
        | none => none
        | some h1 =>
          let p := st.nextId
          let slot : Slot := ⟨1, tag, sc, payload, cPtrs, lbl, p⟩
          some {
            st with
            heap := heapSet h1 p (some slot)
            env := envSet st.env dst (some p)
            nextId := p + 1
            allocCount := st.allocCount + 1
          }
  | .dup dst src =>
    match envGet st.env src with
    | none => none
    | some p =>
      match st.heap p with
      | none => none
      | some s =>
        some {
          st with
          heap := heapSet st.heap p (some { s with rc := s.rc + 1 })
          env := envSet st.env dst (some p)
        }
  | .drop src =>
    match envGet st.env src with
    | none => none
    | some p =>
      let (h', freed) := dropPtr (st.nextId + 1) st.heap p
      some {
        st with
        heap := h'
        env := envSet st.env src none
        freeCount := st.freeCount + freed
      }
  | .dismantleToPool src childDsts =>
    match envGet st.env src with
    | none => none
    | some p =>
      match st.heap p with
      | none => none
      | some s =>
        if s.rc != 1 then none
        else if childDsts.length != s.children.length then none
        else
          let env1 := envSet st.env src none
          match envSetList env1 childDsts s.children with
          | none => none
          | some env2 =>
            some {
              st with
              heap := heapSet st.heap p none
              env := env2
              pool := (p, s.sizeClass) :: st.pool
            }
  | .reuseFromPool dst tag sc payload childVars lbl =>
    if childVars.length != sc.arity then none
    else
      match poolPop st.pool sc with
      | none => none
      | some (p, pool') =>
        match resolveChildVars st.env childVars with
        | none => none
        | some cPtrs =>
          if cPtrs.any (fun c => decide (c ≥ p)) then none
          else
            match incChildrenRc st.heap cPtrs with
            | none => none
            | some h1 =>
              let slot : Slot := ⟨1, tag, sc, payload, cPtrs, lbl, p⟩
              some {
                st with
                heap := heapSet h1 p (some slot)
                env := envSet st.env dst (some p)
                pool := pool'
                reuseCount := st.reuseCount + 1
              }
  | .updatePayloadInPlace src newPayload =>
    match envGet st.env src with
    | none => none
    | some p =>
      match st.heap p with
      | none => none
      | some s =>
        if s.rc == 1 then
          some {
            st with
            heap := heapSet st.heap p (some { s with payload := newPayload })
            reuseCount := st.reuseCount + 1
          }
        else
          match incChildrenRc st.heap s.children with
          | none => none
          | some h1 =>
            let h2 := heapSet h1 p (some { s with rc := s.rc - 1 })
            let q := st.nextId
            let newSlot : Slot := ⟨1, s.tag, s.sizeClass, newPayload, s.children, s.sec, q⟩
            some {
              st with
              heap := heapSet h2 q (some newSlot)
              env := envSet st.env src (some q)
              nextId := q + 1
              allocCount := st.allocCount + 1
              cowCount := st.cowCount + 1
            }

/-- Multi-step execution of a list of instructions. -/
def execProg (st : MachineState) : List Instr → Option MachineState
  | [] => some st
  | i :: is =>
    match execInstr st i with
    | none => none
    | some st' => execProg st' is

theorem execProg_nil (st : MachineState) : execProg st [] = some st := rfl

theorem execProg_cons (st : MachineState) (i : Instr) (is : List Instr) :
    execProg st (i :: is) = (execInstr st i).bind (fun st' => execProg st' is) := by
  cases h : execInstr st i <;> simp [execProg, h]

theorem execProg_append (st : MachineState) (p1 p2 : List Instr) :
    execProg st (p1 ++ p2) = (execProg st p1).bind (fun st' => execProg st' p2) := by
  induction p1 generalizing st with
  | nil => simp [execProg]
  | cons i is ih =>
    simp only [List.cons_append, execProg_cons]
    cases h : execInstr st i with
    | none => rfl
    | some st1 => simpa using ih st1

/-- In-place payload update on an `rc = 1` slot performs ZERO allocations,
    ZERO CoW copies, preserves `nextId`, and increments `reuseCount` by 1. -/
theorem exec_updatePayloadInPlace_rc1_zero_alloc {st st' : MachineState}
    {src p : Nat} {s : Slot} {newPayload : Int}
    (henv : envGet st.env src = some p)
    (hp : st.heap p = some s) (hrc1 : s.rc = 1)
    (hexec : execInstr st (.updatePayloadInPlace src newPayload) = some st') :
    st'.allocCount = st.allocCount ∧
    st'.cowCount = st.cowCount ∧
    st'.nextId = st.nextId ∧
    st'.reuseCount = st.reuseCount + 1 ∧
    st'.heap = heapSet st.heap p (some { s with payload := newPayload }) := by
  have hbeq : (s.rc == 1) = true := by simp [hrc1]
  simp only [execInstr, henv, hp, hbeq, ↓reduceIte, Option.some.injEq] at hexec
  subst hexec
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- In-place payload update on an `rc = 1` slot preserves `SingleOriginDag`. -/
theorem exec_updatePayloadInPlace_rc1_preserves_dag {st st' : MachineState}
    {src p : Nat} {s : Slot} {newPayload : Int}
    (hdag : SingleOriginDag st.heap st.nextId)
    (henv : envGet st.env src = some p)
    (hp : st.heap p = some s) (hrc1 : s.rc = 1)
    (hexec : execInstr st (.updatePayloadInPlace src newPayload) = some st') :
    SingleOriginDag st'.heap st'.nextId := by
  have ⟨_, _, hnext, _, hheap⟩ :=
    exec_updatePayloadInPlace_rc1_zero_alloc henv hp hrc1 hexec
  rw [hheap, hnext]
  exact singleOriginDag_update_payload hdag hp s.rc (by omega) s.tag newPayload

/-- Shared (`rc ≥ 2`) payload update triggers CoW clone: increments `cowCount` and `allocCount`,
    allocates at `st.nextId`, and decrements original slot's RC without mutating its payload. -/
theorem exec_updatePayloadInPlace_shared_triggers_cow {st st' : MachineState}
    {src p : Nat} {s : Slot} {newPayload : Int}
    (henv : envGet st.env src = some p)
    (hp : st.heap p = some s) (hrc2 : s.rc ≥ 2)
    (hexec : execInstr st (.updatePayloadInPlace src newPayload) = some st') :
    st'.cowCount = st.cowCount + 1 ∧
    st'.allocCount = st.allocCount + 1 ∧
    st'.nextId = st.nextId + 1 ∧
    envGet st'.env src = some st.nextId := by
  have hne1 : (s.rc == 1) = false := by
    simp
    omega
  simp only [execInstr, henv, hp, hne1] at hexec
  cases hinc : incChildrenRc st.heap s.children with
  | none => rw [hinc] at hexec; simp at hexec
  | some h1 =>
    rw [hinc] at hexec
    simp at hexec
    subst hexec
    exact ⟨rfl, rfl, rfl, envGet_set_self _ _ _⟩

/-- Dismantling a unique `rc = 1` slot into `ReusePool` performs zero allocations,
    frees the slot address into `pool`, and preserves `nextId`. -/
theorem exec_dismantleToPool_unique_puts_token {st st' : MachineState}
    {src p : Nat} {s : Slot} {childDsts : List Nat}
    (henv : envGet st.env src = some p)
    (hp : st.heap p = some s)
    (hexec : execInstr st (.dismantleToPool src childDsts) = some st') :
    s.rc = 1 ∧
    st'.allocCount = st.allocCount ∧
    st'.cowCount = st.cowCount ∧
    st'.nextId = st.nextId ∧
    st'.pool = (p, s.sizeClass) :: st.pool ∧
    st'.heap = heapSet st.heap p none := by
  simp only [execInstr, henv, hp] at hexec
  by_cases hrc : s.rc = 1
  · simp only [hrc, bne_self_eq_false] at hexec
    by_cases hlen : childDsts.length = s.children.length
    · simp only [hlen, bne_self_eq_false] at hexec
      cases hset : envSetList (envSet st.env src none) childDsts s.children with
      | none => rw [hset] at hexec; simp at hexec
      | some env2 =>
        rw [hset] at hexec
        simp at hexec
        subst hexec
        exact ⟨hrc, rfl, rfl, rfl, rfl, rfl⟩
    · have hb : (childDsts.length != s.children.length) = true := by
        simp [hlen]
      rw [hb] at hexec
      simp at hexec
  · have hb : (s.rc != 1) = true := by simp [hrc]
    rw [hb] at hexec
    simp at hexec

/-- Reusing a matching token from `ReusePool` performs ZERO fresh allocations,
    ZERO CoW copies, preserves `nextId`, and increments `reuseCount` by 1. -/
theorem exec_reuseFromPool_matching_zero_alloc {st st' : MachineState}
    {dst : Nat} {tag : Tag} {sc : SizeClass} {payload : Int}
    {childVars : List Nat} {lbl : SecurityLabel}
    (hexec : execInstr st (.reuseFromPool dst tag sc payload childVars lbl) = some st') :
    st'.allocCount = st.allocCount ∧
    st'.cowCount = st.cowCount ∧
    st'.nextId = st.nextId ∧
    st'.reuseCount = st.reuseCount + 1 ∧
    st'.pool.length + 1 = st.pool.length := by
  simp only [execInstr] at hexec
  by_cases har : childVars.length = sc.arity
  · simp only [har, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hexec
    cases hpop : poolPop st.pool sc with
    | none => simp [hpop] at hexec
    | some res =>
      rcases res with ⟨p, pool'⟩
      simp only [hpop] at hexec
      cases hres : resolveChildVars st.env childVars with
      | none => simp [hres] at hexec
      | some cPtrs =>
        simp only [hres] at hexec
        by_cases hany : cPtrs.any (fun c => decide (c ≥ p)) = true
        · simp [hany] at hexec
        · simp only [hany, ↓reduceIte, Bool.false_eq_true] at hexec
          cases hinc : incChildrenRc st.heap cPtrs with
          | none => simp [hinc] at hexec
          | some h1 =>
            simp only [hinc, Option.some.injEq] at hexec
            subst hexec
            exact ⟨rfl, rfl, rfl, rfl, poolPop_length hpop⟩
  · have hb : (childVars.length != sc.arity) = true := by simp [har]
    rw [hb] at hexec
    simp at hexec

/-- Composed Dismantle + Reuse Zero Heap Growth Theorem:
    dismantling a unique slot and immediately reusing it in place leaves `nextId`,
    `allocCount`, `cowCount`, and `pool.length` invariant while incrementing `reuseCount`. -/
theorem exec_dismantle_then_reuse_zero_heap_growth {st st1 st2 : MachineState}
    {src dst p : Nat} {s : Slot} {childDsts childVars : List Nat}
    {tag : Tag} {sc : SizeClass} {payload : Int} {lbl : SecurityLabel}
    (henv : envGet st.env src = some p) (hp : st.heap p = some s)
    (h1 : execInstr st (.dismantleToPool src childDsts) = some st1)
    (h2 : execInstr st1 (.reuseFromPool dst tag sc payload childVars lbl) = some st2) :
    st2.allocCount = st.allocCount ∧
    st2.cowCount = st.cowCount ∧
    st2.nextId = st.nextId ∧
    st2.reuseCount = st.reuseCount + 1 ∧
    st2.pool.length = st.pool.length := by
  have ⟨_, ha1, hc1, hn1, hpool1, _⟩ := exec_dismantleToPool_unique_puts_token henv hp h1
  have ⟨ha2, hc2, hn2, hr2, hplen2⟩ := exec_reuseFromPool_matching_zero_alloc h2
  have hr1 : st1.reuseCount = st.reuseCount := by
    simp only [execInstr, henv, hp] at h1
    by_cases hrc : s.rc = 1
    · simp only [hrc, bne_self_eq_false] at h1
      by_cases hlen : childDsts.length = s.children.length
      · simp only [hlen, bne_self_eq_false] at h1
        cases hset : envSetList (envSet st.env src none) childDsts s.children with
        | none => rw [hset] at h1; simp at h1
        | some env2 => rw [hset] at h1; simp at h1; subst h1; rfl
      · have hb : (childDsts.length != s.children.length) = true := by simp [hlen]
        rw [hb] at h1; simp at h1
    · have hb : (s.rc != 1) = true := by simp [hrc]
      rw [hb] at h1; simp at h1
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  rw [hpool1] at hplen2
  simp at hplen2
  exact hplen2

/-! ### Static `@inPlace` (FIP) Linear Contract Verifier -/

/-- Remove one occurrence of `sc` from a static token multiset `List SizeClass`. -/
def removeSc : List SizeClass → SizeClass → Option (List SizeClass)
  | [], _ => none
  | sc' :: rest, sc =>
    if sc' = sc then some rest
    else
      match removeSc rest sc with
      | none => none
      | some rest' => some (sc' :: rest')

/-- Remove register `r` from a list of statically-unique registers. -/
def removeReg (r : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = r then removeReg r xs else x :: removeReg r xs

/-- Static `@inPlace` (FIP) context tracking statically unique registers (`rc == 1`)
    and available linear reuse tokens by `SizeClass`. -/
structure FipCtx where
  uniqueRegs : List Nat
  tokens : List SizeClass
  deriving DecidableEq, Repr

/-- Sound static `@inPlace` contract checker for a single instruction.
    Forbids fresh `alloc`, forbids `dup` of unique registers without breaking uniqueness,
    requires `dismantleToPool` on statically unique registers, and requires `reuseFromPool`
    to match an available token in `ctx.tokens`. -/
def checkFipInstr (ctx : FipCtx) (ins : Instr) (dismantleSc : SizeClass) : Option FipCtx :=
  match ins with
  | .nop => some ctx
  | .alloc _ _ _ _ _ _ => none
  | .dup _ _ => none
  | .drop r => some { ctx with uniqueRegs := removeReg r ctx.uniqueRegs }
  | .dismantleToPool src childDsts =>
    if src ∈ ctx.uniqueRegs ∧ childDsts.length = dismantleSc.arity then
      some {
        uniqueRegs := removeReg src ctx.uniqueRegs
        tokens := dismantleSc :: ctx.tokens
      }
    else none
  | .reuseFromPool dst _ sc _ childVars _ =>
    if childVars.length != sc.arity then none
    else
      match removeSc ctx.tokens sc with
      | none => none
      | some toks' =>
        some {
          uniqueRegs := dst :: removeReg dst ctx.uniqueRegs
          tokens := toks'
        }
  | .updatePayloadInPlace src _ =>
    if src ∈ ctx.uniqueRegs then some ctx
    else none

/-- Check an annotated `@inPlace` program (list of `(Instr, SizeClass)` pairs, where the
    `SizeClass` annotation records the static size class for `dismantleToPool`).
    Requires zero leaked reuse tokens at exit (`finalCtx.tokens = []`). -/
def checkFipProgram (ctx : FipCtx) : List (Instr × SizeClass) → Bool
  | [] => ctx.tokens.isEmpty
  | (ins, sc) :: rest =>
    match checkFipInstr ctx ins sc with
    | none => false
    | some ctx' => checkFipProgram ctx' rest

/-- Runtime soundness invariant linking a static `FipCtx` to a concrete `MachineState`:
    every register in `ctx.uniqueRegs` points to a live slot with `rc = 1`. -/
def FipCtxSound (ctx : FipCtx) (st : MachineState) : Prop :=
  ∀ r, r ∈ ctx.uniqueRegs → ∃ p s, envGet st.env r = some p ∧ st.heap p = some s ∧ s.rc = 1

/-- Single-step `@inPlace` zero-allocation & zero-CoW theorem:
    any instruction passing `checkFipInstr` on a `FipCtxSound` state executes with
    ZERO fresh allocations, ZERO CoW copies, and ZERO heap growth (`nextId` invariant). -/
theorem fip_step_zero_alloc_and_zero_cow {ctx ctx' : FipCtx} {st st' : MachineState}
    {ins : Instr} {dsc : SizeClass}
    (hchk : checkFipInstr ctx ins dsc = some ctx')
    (hsound : FipCtxSound ctx st)
    (hexec : execInstr st ins = some st') :
    st'.allocCount = st.allocCount ∧
    st'.cowCount = st.cowCount ∧
    st'.nextId = st.nextId := by
  cases ins with
  | nop =>
    simp [execInstr] at hexec
    subst hexec
    exact ⟨rfl, rfl, rfl⟩
  | alloc dst tag sc payload childVars lbl =>
    simp [checkFipInstr] at hchk
  | dup dst src =>
    simp [checkFipInstr] at hchk
  | drop src =>
    simp only [execInstr] at hexec
    cases henv : envGet st.env src with
    | none => rw [henv] at hexec; cases hexec
    | some p =>
      rw [henv] at hexec
      simp at hexec
      subst hexec
      exact ⟨rfl, rfl, rfl⟩
  | dismantleToPool src childDsts =>
    simp only [checkFipInstr] at hchk
    by_cases hcond : src ∈ ctx.uniqueRegs ∧ childDsts.length = dsc.arity
    · rcases hsound src hcond.1 with ⟨p, s, henv, hp, _⟩
      have ⟨_, ha, hc, hn, _, _⟩ := exec_dismantleToPool_unique_puts_token henv hp hexec
      exact ⟨ha, hc, hn⟩
    · simp [hcond] at hchk
  | reuseFromPool dst tag sc payload childVars lbl =>
    have ⟨ha, hc, hn, _, _⟩ := exec_reuseFromPool_matching_zero_alloc hexec
    exact ⟨ha, hc, hn⟩
  | updatePayloadInPlace src newPayload =>
    simp only [checkFipInstr] at hchk
    by_cases hmem : src ∈ ctx.uniqueRegs
    · rcases hsound src hmem with ⟨p, s, henv, hp, hrc1⟩
      have ⟨ha, hc, hn, _, _⟩ := exec_updatePayloadInPlace_rc1_zero_alloc henv hp hrc1 hexec
      exact ⟨ha, hc, hn⟩
    · simp [hmem] at hchk

/-- Helper: `removeReg` preserves membership of other registers. -/
theorem mem_removeReg_iff (r x : Nat) (xs : List Nat) :
    x ∈ removeReg r xs ↔ x ≠ r ∧ x ∈ xs := by
  induction xs with
  | nil => simp [removeReg]
  | cons y ys ih =>
    by_cases hy : y = r
    · subst hy
      simp [removeReg, ih]
      intro hne heq
      exact absurd heq hne
    · simp only [removeReg, hy, ite_false, List.mem_cons, ih]
      constructor
      · intro h
        rcases h with rfl | ⟨hne, hmem⟩
        · exact ⟨hy, Or.inl rfl⟩
        · exact ⟨hne, Or.inr hmem⟩
      · rintro ⟨hne, rfl | hmem⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, hmem⟩

/-- Static `@inPlace` program invariant: every instruction in a verified FIP program
    without `alloc` or `dup` preserves `allocCount`, `cowCount`, and `nextId` across
    the entire execution trace (assuming unique-register soundness at each step). -/
theorem fip_program_zero_alloc_and_zero_cow :
    ∀ (prog : List (Instr × SizeClass)) (ctx : FipCtx) (st st' : MachineState),
      checkFipProgram ctx prog = true →
      (∀ (st_i st_next : MachineState) (c_i c_next : FipCtx) (ins : Instr) (sc : SizeClass),
        checkFipInstr c_i ins sc = some c_next →
        FipCtxSound c_i st_i →
        execInstr st_i ins = some st_next →
        FipCtxSound c_next st_next) →
      FipCtxSound ctx st →
      execProg st (prog.map Prod.fst) = some st' →
      st'.allocCount = st.allocCount ∧
      st'.cowCount = st.cowCount ∧
      st'.nextId = st.nextId := by
  intro prog
  induction prog with
  | nil =>
    intro ctx st st' _ _ _ hexec
    simp [execProg] at hexec
    subst hexec
    exact ⟨rfl, rfl, rfl⟩
  | cons hd tl ih =>
    intro ctx st st' hchk hpres hsound hexec
    rcases hd with ⟨ins, dsc⟩
    simp only [checkFipProgram] at hchk
    cases hc : checkFipInstr ctx ins dsc with
    | none => rw [hc] at hchk; simp at hchk
    | some ctx1 =>
      rw [hc] at hchk
      simp only [List.map_cons, execProg_cons] at hexec
      cases he : execInstr st ins with
      | none => rw [he] at hexec; cases hexec
      | some st1 =>
        rw [he] at hexec
        simp only [Option.bind_some] at hexec
        have ⟨ha1, hc1, hn1⟩ := fip_step_zero_alloc_and_zero_cow hc hsound he
        have hsound1 := hpres st st1 ctx ctx1 ins dsc hc hsound he
        have ⟨ha2, hc2, hn2⟩ := ih ctx1 st1 st' hchk hpres hsound1 hexec
        exact ⟨by omega, by omega, by omega⟩

/-! ============================================================================
    Part 5: Pure-Functional vs. In-Place FIP Simulation & Semantic Equivalence
    ============================================================================ -/

/-- Pure functional environment mapping registers directly to immutable `PureVal`s. -/
abbrev PureEnv := List (Option PureVal)

def penvGet : PureEnv → Nat → Option PureVal
  | [], _ => none
  | v :: _, 0 => v
  | _ :: xs, n + 1 => penvGet xs n

def penvSet : PureEnv → Nat → Option PureVal → PureEnv
  | [], 0, v => [v]
  | [], n + 1, v => none :: penvSet [] n v
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: penvSet xs n v

theorem penvGet_set_self (penv : PureEnv) (x : Nat) (v : Option PureVal) :
    penvGet (penvSet penv x v) x = v := by
  induction penv generalizing x with
  | nil =>
    induction x with
    | zero => rfl
    | succ k ih => simpa [penvSet, penvGet] using ih
  | cons hd tl ih =>
    cases x with
    | zero => rfl
    | succ k => simpa [penvSet, penvGet] using ih k

theorem penvGet_set_ne (penv : PureEnv) (x y : Nat) (v : Option PureVal) (hne : y ≠ x) :
    penvGet (penvSet penv x v) y = penvGet penv y := by
  induction penv generalizing x y with
  | nil =>
    cases x with
    | zero =>
      cases y with
      | zero => exact absurd rfl hne
      | succ k => simp [penvSet, penvGet]
    | succ j =>
      cases y with
      | zero => simp [penvSet, penvGet]
      | succ k =>
        have hne' : k ≠ j := fun h => hne (congrArg Nat.succ h)
        have ih_nil : ∀ a b, b ≠ a → penvGet (penvSet [] a v) b = penvGet [] b := by
          intro a
          induction a with
          | zero =>
            intro b hb
            cases b with
            | zero => exact absurd rfl hb
            | succ b' => simp [penvSet, penvGet]
          | succ a' iha =>
            intro b hb
            cases b with
            | zero => simp [penvSet, penvGet]
            | succ b' =>
              have hb' : b' ≠ a' := fun h => hb (congrArg Nat.succ h)
              simpa [penvSet, penvGet] using iha b' hb'
        simpa [penvSet, penvGet] using ih_nil j k hne'
  | cons hd tl ih =>
    cases x with
    | zero =>
      cases y with
      | zero => exact absurd rfl hne
      | succ k => rfl
    | succ j =>
      cases y with
      | zero => rfl
      | succ k =>
        have hne' : k ≠ j := fun h => hne (congrArg Nat.succ h)
        simpa [penvSet, penvGet] using ih j k hne'

/-- Readback of register `x` from machine state `st`. -/
def readReg (st : MachineState) (x : Nat) : Option PureVal :=
  match envGet st.env x with
  | none => none
  | some p => readVal st.heap (st.nextId + 1) p

/-- Refinement relation between a concrete Perceus+FIP `MachineState` and a pure
    functional `PureEnv`: `WellFormed st` holds, and every register `x` reads back
    to the exact bit-identical `PureVal` stored in `penv`. -/
structure StateRefines (st : MachineState) (penv : PureEnv) : Prop where
  wf : WellFormed st
  reg_eq : ∀ x, readReg st x = penvGet penv x

/-- Pure functional reference semantics for payload update on register `src`. -/
def evalPureUpdatePayload (penv : PureEnv) (src : Nat) (newPayload : Int) : Option PureEnv :=
  match penvGet penv src with
  | none => none
  | some v => some (penvSet penv src (some (v.withPayload newPayload)))

/-- Pure functional reference semantics for `dup dst src`. -/
def evalPureDup (penv : PureEnv) (dst src : Nat) : Option PureEnv :=
  match penvGet penv src with
  | none => none
  | some v => some (penvSet penv dst (some v))

/-- Pure functional reference semantics for `drop src`. -/
def evalPureDrop (penv : PureEnv) (src : Nat) : Option PureEnv :=
  match penvGet penv src with
  | none => none
  | some _ => some (penvSet penv src none)

/-- Pure functional reference semantics for leaf `alloc dst tag .sc0 payload []`. -/
def evalPureAllocLeaf (penv : PureEnv) (dst : Nat) (tag : Tag) (payload : Int) : PureEnv :=
  penvSet penv dst (some (.v0 tag payload))

theorem stateRefines_read_eq {st : MachineState} {penv : PureEnv}
    (href : StateRefines st penv) (x : Nat) :
    readReg st x = penvGet penv x :=
  href.reg_eq x

/-- **In-Place `rc = 1` Mutation Simulation Theorem:**
    Mutating a unique `rc = 1` slot in place produces a post-state whose `readReg`
    matches the pure functional update `evalPureUpdatePayload` on EVERY register `y`! -/
theorem updatePayloadInPlace_rc1_simulation {st st' : MachineState} {penv penv' : PureEnv}
    {src p : Nat} {s : Slot} {newPayload : Int}
    (href : StateRefines st penv)
    (henv : envGet st.env src = some p) (hp : st.heap p = some s) (hrc1 : s.rc = 1)
    (hexec : execInstr st (.updatePayloadInPlace src newPayload) = some st')
    (hpure : evalPureUpdatePayload penv src newPayload = some penv') :
    ∀ y, readReg st' y = penvGet penv' y := by
  have ⟨_, _, hnext, _, hheap⟩ :=
    exec_updatePayloadInPlace_rc1_zero_alloc henv hp hrc1 hexec
  have henv_eq : st'.env = st.env := by
    simp [execInstr, henv, hp, hrc1] at hexec
    subst hexec
    rfl
  simp only [evalPureUpdatePayload] at hpure
  cases hv : penvGet penv src with
  | none => rw [hv] at hpure; cases hpure
  | some v =>
    rw [hv] at hpure
    injection hpure with hpure'
    subst hpure'
    intro y
    by_cases hy : y = src
    · subst hy
      rw [penvGet_set_self]
      unfold readReg
      simp only [henv_eq, henv, hnext, hheap]
      rw [readVal_update_payload_self href.wf.dag hp newPayload]
      have hsrc := href.reg_eq y
      unfold readReg at hsrc
      simp only [henv, hv] at hsrc
      rw [hsrc]
      rfl
    · rw [penvGet_set_ne _ _ _ _ hy]
      rw [← href.reg_eq y]
      unfold readReg
      rw [henv_eq, hnext, hheap]
      cases hpy : envGet st.env y with
      | none => rfl
      | some py =>
        exact zero_alias_in_place_mutation_isolates_others
          href.wf src y p py s _ (st.nextId + 1) hp hrc1 henv hpy hy

/-- **`dup` Simulation Theorem:**
    Incrementing `rc` on `src` and copying the pointer to `dst` simulates `evalPureDup`
    bit-identically on every register! -/
theorem dup_simulation {st st' : MachineState} {penv penv' : PureEnv}
    {dst src p : Nat} {s : Slot}
    (href : StateRefines st penv)
    (henv : envGet st.env src = some p) (hp : st.heap p = some s)
    (hexec : execInstr st (.dup dst src) = some st')
    (hpure : evalPureDup penv dst src = some penv') :
    ∀ y, readReg st' y = penvGet penv' y := by
  simp only [execInstr, henv, hp] at hexec
  injection hexec with hexec'
  subst hexec'
  simp only [evalPureDup] at hpure
  cases hv : penvGet penv src with
  | none => rw [hv] at hpure; cases hpure
  | some v =>
    rw [hv] at hpure
    injection hpure with hpure'
    subst hpure'
    -- Changing only `rc` of `p` never changes `readVal` anywhere in the heap!
    let s' : Slot := { s with rc := s.rc + 1 }
    have hrc_irrel : ∀ fuel q,
        readVal (heapSet st.heap p (some s')) fuel q = readVal st.heap fuel q := by
      intro fuel
      induction fuel with
      | zero => intro _; rfl
      | succ k ih =>
        intro q
        by_cases hqp : q = p
        · subst hqp
          simp only [readVal, heapSet_self, hp]
          have hs'_sc : s'.sizeClass = s.sizeClass := rfl
          have hs'_ch : s'.children = s.children := rfl
          have hs'_tag : s'.tag = s.tag := rfl
          have hs'_pay : s'.payload = s.payload := rfl
          rw [hs'_sc, hs'_ch, hs'_tag, hs'_pay]
          cases s.sizeClass <;> cases s.children with
          | nil => rfl
          | cons c0 tl0 =>
            cases tl0 with
            | nil => simp [ih c0]
            | cons c1 tl1 =>
              cases tl1 with
              | nil => simp [ih c0, ih c1]
              | cons c2 tl2 =>
                cases tl2 with
                | nil => simp [ih c0, ih c1, ih c2]
                | cons _ _ => rfl
        · simp only [readVal, heapSet_ne _ _ _ _ hqp]
          cases hq : st.heap q with
          | none => rfl
          | some sq =>
            dsimp only
            cases sq.sizeClass <;> cases sq.children with
            | nil => rfl
            | cons c0 tl0 =>
              cases tl0 with
              | nil => simp [ih c0]
              | cons c1 tl1 =>
                cases tl1 with
                | nil => simp [ih c0, ih c1]
                | cons c2 tl2 =>
                  cases tl2 with
                  | nil => simp [ih c0, ih c1, ih c2]
                  | cons _ _ => rfl
    intro y
    by_cases hy : y = dst
    · subst hy
      rw [penvGet_set_self]
      unfold readReg
      simp only [envGet_set_self]
      change readVal (heapSet st.heap p (some s')) (st.nextId + 1) p = some v
      rw [hrc_irrel]
      have hsrc := href.reg_eq src
      unfold readReg at hsrc
      simp only [henv, hv] at hsrc
      exact hsrc
    · rw [penvGet_set_ne _ _ _ _ hy]
      rw [← href.reg_eq y]
      unfold readReg
      simp only [envGet_set_ne _ _ _ _ hy]
      cases envGet st.env y with
      | none => rfl
      | some py => exact hrc_irrel (st.nextId + 1) py

/-- **Leaf Fresh Allocation Simulation Theorem:**
    Allocating a `.sc0` leaf at `st.nextId` simulates `evalPureAllocLeaf` bit-identically
    on EVERY register `y`! -/
theorem alloc_leaf_simulation {st st' : MachineState} {penv : PureEnv}
    {dst : Nat} {tag : Tag} {payload : Int} {lbl : SecurityLabel}
    (href : StateRefines st penv)
    (hexec : execInstr st (.alloc dst tag .sc0 payload [] lbl) = some st') :
    ∀ y, readReg st' y = penvGet (evalPureAllocLeaf penv dst tag payload) y := by
  simp [execInstr, SizeClass.arity, resolveChildVars, incChildrenRc] at hexec
  subst hexec
  intro y
  unfold evalPureAllocLeaf
  by_cases hy : y = dst
  · subst hy
    rw [penvGet_set_self]
    unfold readReg
    simp [envGet_set_self, readVal, heapSet_self]
  · rw [penvGet_set_ne _ _ _ _ hy]
    rw [← href.reg_eq y]
    unfold readReg
    simp only [envGet_set_ne _ _ _ _ hy]
    cases hpy : envGet st.env y with
    | none => rfl
    | some py =>
      have hlive := href.wf.rc.env_live py (envGet_some_implies_mem st.env y py hpy)
      cases hsq : st.heap py with
      | none => exact absurd hsq hlive
      | some sq =>
        have hlt : py < st.nextId := href.wf.dag.addr_lt py sq hsq
        dsimp only
        rw [readVal_alloc_fresh_frame href.wf.dag _ (st.nextId + 1 + 1) py hlt]
        exact readVal_fuel_irrel href.wf.dag py (st.nextId + 1 + 1) (st.nextId + 1)
          (by omega) (by omega)

/-- **Leaf FIP Reuse Simulation Theorem:**
    Dismantling a unique `rc = 1` leaf slot `p` into `ReusePool` and immediately reusing it
    for a new leaf `(tag', payload')` simulates pure functional leaf reconstruction
    bit-identically on EVERY register `y` with ZERO heap allocations! -/
theorem dismantle_reuse_leaf_simulation {st st1 st2 : MachineState} {penv : PureEnv}
    {src p : Nat} {s : Slot} {tag' : Tag} {payload' : Int} {lbl' : SecurityLabel}
    (href : StateRefines st penv)
    (henv : envGet st.env src = some p) (hp : st.heap p = some s)
    (hsc0 : s.sizeClass = .sc0) (hch0 : s.children = []) (hrc1 : s.rc = 1)
    (h1 : execInstr st (.dismantleToPool src []) = some st1)
    (h2 : execInstr st1 (.reuseFromPool src tag' .sc0 payload' [] lbl') = some st2) :
    (∀ y, readReg st2 y = penvGet (penvSet penv src (some (.v0 tag' payload'))) y) ∧
    st2.allocCount = st.allocCount ∧
    st2.cowCount = st.cowCount := by
  simp [execInstr, henv, hp, hrc1, hch0, envSetList] at h1
  subst h1
  simp [execInstr, SizeClass.arity, poolPop, hsc0, resolveChildVars, incChildrenRc] at h2
  subst h2
  refine ⟨?_, rfl, rfl⟩
  intro y
  by_cases hy : y = src
  · subst hy
    rw [penvGet_set_self]
    unfold readReg
    simp [envGet_set_self, readVal, heapSet_self]
  · rw [penvGet_set_ne _ _ _ _ hy]
    rw [← href.reg_eq y]
    unfold readReg
    simp only [envGet_set_ne _ _ _ _ hy]
    cases hpy : envGet st.env y with
    | none => rfl
    | some py =>
      have ⟨hpy_ne, hno_path⟩ :=
        unique_rc_one_not_reachable_from_other href.wf src y p py s hp hrc1 henv hpy hy
      -- Applying `heapSet (heapSet h p none) p (some ...)` is equal to `heapSet h p (some ...)`
      have hcollapse :
          heapSet (heapSet st.heap p none) p (some ⟨1, tag', .sc0, payload', [], lbl', p⟩) =
            heapSet st.heap p (some ⟨1, tag', .sc0, payload', [], lbl', p⟩) := by
        funext q
        by_cases hqp : q = p
        · subst hqp; simp [heapSet]
        · simp [heapSet, hqp]
      rw [hcollapse]
      exact readVal_frame_unreachable p _ (st.nextId + 1) py hpy_ne hno_path

/-! ============================================================================
    Part 6: `@cryptosafe` Constant-Time Non-Interference & Side-Channel Security
    ============================================================================ -/

/-- Observable microarchitectural / allocator side-channel leakage events. -/
inductive LeakEvent where
  | evNop
  | evAlloc (sc : SizeClass) (addr : Nat)
  | evDup (addr : Nat)
  | evDrop (addr : Nat) (freed : Nat)
  | evDismantle (sc : SizeClass) (addr : Nat)
  | evReuse (sc : SizeClass) (addr : Nat)
  | evInPlace (addr : Nat)
  | evCow (sc : SizeClass) (oldAddr newAddr : Nat)
  | evBranch (taken : Bool)
  deriving DecidableEq, Repr

/-- Constant-time leakage trace emitted by executing a program. -/
abbrev LeakageTrace := List LeakEvent

/-- Low-equivalence on two heap slots: all metadata, addresses, RC, tags, size classes,
    children, security labels, and public payloads match; secret payloads may differ! -/
def LowEquivSlot (s1 s2 : Slot) : Prop :=
  s1.rc = s2.rc ∧
  s1.tag = s2.tag ∧
  s1.sizeClass = s2.sizeClass ∧
  s1.children = s2.children ∧
  s1.sec = s2.sec ∧
  s1.origin = s2.origin ∧
  (s1.sec = .pub → s1.payload = s2.payload)

/-- Pointwise low-equivalence on optional slots. -/
def LowEquivOptSlot : Option Slot → Option Slot → Prop
  | none, none => True
  | some s1, some s2 => LowEquivSlot s1 s2
  | _, _ => False

/-- Low-equivalence on two machine states: identical control/allocator metadata and
    pointwise low-equivalent heaps. -/
structure LowEquivState (st1 st2 : MachineState) : Prop where
  heap_eq : ∀ p, LowEquivOptSlot (st1.heap p) (st2.heap p)
  env_eq : st1.env = st2.env
  pool_eq : st1.pool = st2.pool
  nextId_eq : st1.nextId = st2.nextId
  alloc_eq : st1.allocCount = st2.allocCount
  free_eq : st1.freeCount = st2.freeCount
  reuse_eq : st1.reuseCount = st2.reuseCount
  cow_eq : st1.cowCount = st2.cowCount
  crypto_eq : st1.cryptoMode = st2.cryptoMode

theorem lowEquivSlot_refl (s : Slot) : LowEquivSlot s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem lowEquivSlot_symm {s1 s2 : Slot} (h : LowEquivSlot s1 s2) : LowEquivSlot s2 s1 := by
  rcases h with ⟨hrc, htag, hsc, hch, hsec, horig, hpub⟩
  exact ⟨hrc.symm, htag.symm, hsc.symm, hch.symm, hsec.symm, horig.symm,
    fun hp => (hpub (hsec.symm ▸ hp)).symm⟩

theorem lowEquivSlot_trans {s1 s2 s3 : Slot}
    (h12 : LowEquivSlot s1 s2) (h23 : LowEquivSlot s2 s3) : LowEquivSlot s1 s3 := by
  rcases h12 with ⟨hrc1, htag1, hsc1, hch1, hsec1, horig1, hpub1⟩
  rcases h23 with ⟨hrc2, htag2, hsc2, hch2, hsec2, horig2, hpub2⟩
  exact ⟨hrc1.trans hrc2, htag1.trans htag2, hsc1.trans hsc2, hch1.trans hch2,
    hsec1.trans hsec2, horig1.trans horig2,
    fun hp => (hpub1 hp).trans (hpub2 (hsec1 ▸ hp))⟩

theorem lowEquivState_refl (st : MachineState) : LowEquivState st st := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro p
  cases st.heap p with
  | none => trivial
  | some s => exact lowEquivSlot_refl s

theorem lowEquivState_symm {st1 st2 : MachineState} (h : LowEquivState st1 st2) :
    LowEquivState st2 st1 := by
  refine ⟨?_, h.env_eq.symm, h.pool_eq.symm, h.nextId_eq.symm, h.alloc_eq.symm,
    h.free_eq.symm, h.reuse_eq.symm, h.cow_eq.symm, h.crypto_eq.symm⟩
  intro p
  have hp := h.heap_eq p
  cases h1 : st1.heap p <;> cases h2 : st2.heap p <;> simp [h1, h2, LowEquivOptSlot] at hp ⊢
  exact lowEquivSlot_symm hp

theorem lowEquivState_trans {st1 st2 st3 : MachineState}
    (h12 : LowEquivState st1 st2) (h23 : LowEquivState st2 st3) :
    LowEquivState st1 st3 := by
  refine ⟨?_, h12.env_eq.trans h23.env_eq, h12.pool_eq.trans h23.pool_eq,
    h12.nextId_eq.trans h23.nextId_eq, h12.alloc_eq.trans h23.alloc_eq,
    h12.free_eq.trans h23.free_eq, h12.reuse_eq.trans h23.reuse_eq,
    h12.cow_eq.trans h23.cow_eq, h12.crypto_eq.trans h23.crypto_eq⟩
  intro p
  have hp1 := h12.heap_eq p
  have hp2 := h23.heap_eq p
  cases h1 : st1.heap p <;> cases h2 : st2.heap p <;> cases h3 : st3.heap p <;>
    simp [h1, h2, h3, LowEquivOptSlot] at hp1 hp2 ⊢
  exact lowEquivSlot_trans hp1 hp2

/-- Helper: `heapSet` preserves `LowEquivOptSlot` pointwise. -/
theorem lowEquiv_heapSet {h1 h2 : Heap} (heq : ∀ q, LowEquivOptSlot (h1 q) (h2 q))
    (p : Nat) (v1 v2 : Option Slot) (hv : LowEquivOptSlot v1 v2) :
    ∀ q, LowEquivOptSlot (heapSet h1 p v1 q) (heapSet h2 p v2 q) := by
  intro q
  by_cases hqp : q = p
  · subst hqp
    simpa [heapSet] using hv
  · simpa [heapSet, hqp] using heq q

/-- Helper: `incChildrenRc` preserves low-equivalence of heaps. -/
theorem lowEquiv_incChildrenRc (cs : List Nat) :
    ∀ {h1 h2 : Heap}, (∀ q, LowEquivOptSlot (h1 q) (h2 q)) →
      match incChildrenRc h1 cs, incChildrenRc h2 cs with
      | none, none => True
      | some h1', some h2' => ∀ q, LowEquivOptSlot (h1' q) (h2' q)
      | _, _ => False := by
  induction cs with
  | nil =>
    intro h1 h2 heq
    exact heq
  | cons c tl ih =>
    intro h1 h2 heq
    have hc := heq c
    cases h1c : h1 c with
    | none =>
      cases h2c : h2 c with
      | none => simp [incChildrenRc, h1c, h2c]
      | some s2 => simp [h1c, h2c, LowEquivOptSlot] at hc
    | some s1 =>
      cases h2c : h2 c with
      | none => simp [h1c, h2c, LowEquivOptSlot] at hc
      | some s2 =>
        simp [h1c, h2c, LowEquivOptSlot] at hc
        simp only [incChildrenRc, h1c, h2c]
        rcases hc with ⟨hrc, htag, hsc, hch, hsec, horig, hpub⟩
        have hv : LowEquivOptSlot
            (some { s1 with rc := s1.rc + 1 }) (some { s2 with rc := s2.rc + 1 }) :=
          ⟨by simp [hrc], htag, hsc, hch, hsec, horig, hpub⟩
        exact ih (lowEquiv_heapSet heq c _ _ hv)

/-- Helper: `dropPtr` preserves low-equivalence of heaps AND produces identical freed counts! -/
theorem lowEquiv_dropPtr (fuel : Nat) :
    ∀ (h1 h2 : Heap) (p : Nat), (∀ q, LowEquivOptSlot (h1 q) (h2 q)) →
      let (h1', n1) := dropPtr fuel h1 p
      let (h2', n2) := dropPtr fuel h2 p
      n1 = n2 ∧ ∀ q, LowEquivOptSlot (h1' q) (h2' q) := by
  induction fuel with
  | zero =>
    intro h1 h2 _ heq
    simp [dropPtr]
    exact heq
  | succ k ih =>
    intro h1 h2 p heq
    have hp := heq p
    cases h1p : h1 p with
    | none =>
      cases h2p : h2 p with
      | none =>
        simp [dropPtr, h1p, h2p]
        exact heq
      | some s2 => simp [h1p, h2p, LowEquivOptSlot] at hp
    | some s1 =>
      cases h2p : h2 p with
      | none => simp [h1p, h2p, LowEquivOptSlot] at hp
      | some s2 =>
        simp [h1p, h2p, LowEquivOptSlot] at hp
        rcases hp with ⟨hrc, htag, hsc, hch, hsec, horig, hpub⟩
        simp only [dropPtr, h1p, h2p, hrc]
        by_cases hgt : s2.rc > 1
        · simp only [hgt, ↓reduceIte]
          refine ⟨trivial, lowEquiv_heapSet heq p _ _ ?_⟩
          exact ⟨rfl, htag, hsc, hch, hsec, horig, hpub⟩
        · simp only [hgt, ↓reduceIte, hch]
          have hdropList : ∀ (cs : List Nat) (ha hb : Heap) (acc : Nat),
              (∀ q, LowEquivOptSlot (ha q) (hb q)) →
              let (ha', na) := dropPtr.dropList k cs ha acc
              let (hb', nb) := dropPtr.dropList k cs hb acc
              na = nb ∧ ∀ q, LowEquivOptSlot (ha' q) (hb' q) := by
            intro cs
            induction cs with
            | nil =>
              intro ha hb acc hab
              simp [dropPtr.dropList]
              exact hab
            | cons c tl iht =>
              intro ha hb acc hab
              simp only [dropPtr.dropList]
              have hstep := ih ha hb c hab
              rcases h1c : dropPtr k ha c with ⟨ha1, na1⟩
              rcases h2c : dropPtr k hb c with ⟨hb1, nb1⟩
              rw [h1c, h2c] at hstep
              rcases hstep with ⟨hne, hab1⟩
              rw [hne]
              exact iht ha1 hb1 (acc + nb1) hab1
          exact hdropList _ _ _ 1 (lowEquiv_heapSet heq p none none trivial)

/-- Constant-time instrumented single-step evaluator emitting exact `LeakageTrace`. -/
def execInstrCT (st : MachineState) (ins : Instr) : Option (MachineState × LeakageTrace) :=
  match ins with
  | .nop => some (st, [.evNop])
  | .alloc dst tag sc payload childVars lbl =>
    match execInstr st (.alloc dst tag sc payload childVars lbl) with
    | none => none
    | some st' => some (st', [.evAlloc sc st.nextId])
  | .dup dst src =>
    match envGet st.env src, execInstr st (.dup dst src) with
    | some p, some st' => some (st', [.evDup p])
    | _, _ => none
  | .drop src =>
    match envGet st.env src, execInstr st (.drop src) with
    | some p, some st' => some (st', [.evDrop p (st'.freeCount - st.freeCount)])
    | _, _ => none
  | .dismantleToPool src childDsts =>
    match envGet st.env src with
    | none => none
    | some p =>
      match st.heap p, execInstr st (.dismantleToPool src childDsts) with
      | some s, some st' => some (st', [.evDismantle s.sizeClass p])
      | _, _ => none
  | .reuseFromPool dst tag sc payload childVars lbl =>
    match poolPop st.pool sc, execInstr st (.reuseFromPool dst tag sc payload childVars lbl) with
    | some (p, _), some st' => some (st', [.evReuse sc p])
    | _, _ => none
  | .updatePayloadInPlace src newPayload =>
    match envGet st.env src with
    | none => none
    | some p =>
      match st.heap p, execInstr st (.updatePayloadInPlace src newPayload) with
      | some s, some st' =>
        if s.rc == 1 then some (st', [.evInPlace p])
        else some (st', [.evCow s.sizeClass p st.nextId])
      | _, _ => none

/-- Multi-step constant-time instrumented execution accumulating `LeakageTrace`. -/
def execProgCT (st : MachineState) : List Instr → Option (MachineState × LeakageTrace)
  | [] => some (st, [])
  | i :: is =>
    match execInstrCT st i with
    | none => none
    | some (st1, tr1) =>
      match execProgCT st1 is with
      | none => none
      | some (st2, tr2) => some (st2, tr1 ++ tr2)

/-- **RC Independence of Secrets Theorem:**
    In any two low-equivalent states, the Perceus uniqueness test `s.rc == 1` at any
    live address `p` yields the exact same boolean regardless of secret payloads. -/
theorem cryptosafe_rc_indep_of_secret {st1 st2 : MachineState}
    (hlow : LowEquivState st1 st2) {p : Nat} {s1 s2 : Slot}
    (h1 : st1.heap p = some s1) (h2 : st2.heap p = some s2) :
    (s1.rc == 1) = (s2.rc == 1) := by
  have hp := hlow.heap_eq p
  simp [h1, h2, LowEquivOptSlot] at hp
  rw [hp.1]

/-- **`@cryptosafe` Single-Step Constant-Time Non-Interference Theorem:**
    For ANY two low-equivalent states `st1` and `st2` (differing arbitrarily on secret
    payloads) and ANY instruction `ins`, if `execInstrCT st1 ins = some (st1', tr1)`,
    then `execInstrCT st2 ins = some (st2', tr2)` with:
    (1) BIT-IDENTICAL leakage trace `tr1 = tr2`, and
    (2) preserved `LowEquivState st1' st2'`! -/
theorem cryptosafe_step_noninterference {st1 st2 st1' : MachineState} {ins : Instr}
    {tr1 : LeakageTrace}
    (hlow : LowEquivState st1 st2)
    (h1 : execInstrCT st1 ins = some (st1', tr1)) :
    ∃ st2', execInstrCT st2 ins = some (st2', tr1) ∧ LowEquivState st1' st2' := by
  cases ins with
  | nop =>
    simp [execInstrCT] at h1
    rcases h1 with ⟨rfl, rfl⟩
    exact ⟨st2, rfl, hlow⟩
  | alloc dst tag sc payload childVars lbl =>
    simp only [execInstrCT, execInstr] at h1 ⊢
    rw [← hlow.env_eq, ← hlow.nextId_eq]
    by_cases har : childVars.length = sc.arity
    · simp only [har, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      cases hres : resolveChildVars st1.env childVars with
      | none => simp [hres] at h1
      | some cPtrs =>
        simp only [hres] at h1 ⊢
        have hinc := lowEquiv_incChildrenRc cPtrs hlow.heap_eq
        cases hinc1 : incChildrenRc st1.heap cPtrs with
        | none => simp [hinc1] at h1
        | some ha1 =>
          simp only [hinc1] at h1 hinc
          cases hinc2 : incChildrenRc st2.heap cPtrs with
          | none => simp [hinc2] at hinc
          | some ha2 =>
            simp only [hinc2] at hinc ⊢
            simp only [Option.some.injEq, Prod.mk.injEq] at h1
            rcases h1 with ⟨rfl, rfl⟩
            refine ⟨_, rfl, ?_⟩
            refine ⟨lowEquiv_heapSet hinc st1.nextId _ _ (lowEquivSlot_refl _),
              by simp [hlow.env_eq], hlow.pool_eq, by simp [hlow.nextId_eq],
              by simp [hlow.alloc_eq], hlow.free_eq, hlow.reuse_eq, hlow.cow_eq, hlow.crypto_eq⟩
    · have hb : (childVars.length != sc.arity) = true := by simp [har]
      simp [hb] at h1
  | dup dst src =>
    simp only [execInstrCT, execInstr] at h1 ⊢
    rw [← hlow.env_eq]
    cases henv : envGet st1.env src with
    | none => simp [henv] at h1
    | some p =>
      simp only [henv] at h1 ⊢
      have hp := hlow.heap_eq p
      cases h1p : st1.heap p with
      | none => simp [h1p] at h1
      | some s1 =>
        simp only [h1p] at h1 hp
        cases h2p : st2.heap p with
        | none => simp [h2p, LowEquivOptSlot] at hp
        | some s2 =>
          simp only [h2p, LowEquivOptSlot] at hp ⊢
          simp only [Option.some.injEq, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩
          rcases hp with ⟨hrc, htag, hsc, hch, hsec, horig, hpub⟩
          refine ⟨_, rfl, ?_⟩
          refine ⟨lowEquiv_heapSet hlow.heap_eq p _ _ ⟨by simp [hrc], htag, hsc, hch, hsec, horig, hpub⟩,
            by simp [hlow.env_eq], hlow.pool_eq, hlow.nextId_eq,
            hlow.alloc_eq, hlow.free_eq, hlow.reuse_eq, hlow.cow_eq, hlow.crypto_eq⟩
  | drop src =>
    simp only [execInstrCT, execInstr] at h1 ⊢
    rw [← hlow.env_eq, ← hlow.nextId_eq]
    cases henv : envGet st1.env src with
    | none => simp [henv] at h1
    | some p =>
      simp only [henv] at h1 ⊢
      have hdp := lowEquiv_dropPtr (st1.nextId + 1) st1.heap st2.heap p hlow.heap_eq
      rcases hd1 : dropPtr (st1.nextId + 1) st1.heap p with ⟨ha1, f1⟩
      rcases hd2 : dropPtr (st1.nextId + 1) st2.heap p with ⟨ha2, f2⟩
      rw [hd1, hd2] at hdp
      rcases hdp with ⟨hfeq, hheq⟩
      simp only [hd1, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      refine ⟨{ st2 with heap := ha2, env := envSet st1.env src none, nextId := st1.nextId, freeCount := st2.freeCount + f2 }, ?_, ?_⟩
      · simp [hlow.free_eq, hfeq]
      · refine ⟨hheq, rfl, hlow.pool_eq, rfl,
          hlow.alloc_eq, by simp [hlow.free_eq, hfeq], hlow.reuse_eq, hlow.cow_eq, hlow.crypto_eq⟩
  | dismantleToPool src childDsts =>
    simp only [execInstrCT, execInstr] at h1 ⊢
    rw [← hlow.env_eq]
    cases henv : envGet st1.env src with
    | none => simp [henv] at h1
    | some p =>
      simp only [henv] at h1 ⊢
      have hp := hlow.heap_eq p
      cases h1p : st1.heap p with
      | none => simp [h1p] at h1
      | some s1 =>
        simp only [h1p] at h1 hp
        cases h2p : st2.heap p with
        | none => simp [h2p, LowEquivOptSlot] at hp
        | some s2 =>
          simp only [h2p, LowEquivOptSlot] at hp ⊢
          rcases hp with ⟨hrc, htag, hsc, hch, hsec, horig, hpub⟩
          rw [← hrc, ← hch, ← hsc]
          by_cases hrc1 : s1.rc = 1
          · simp only [hrc1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
            by_cases hlen : childDsts.length = s1.children.length
            · simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
              cases hset : envSetList (envSet st1.env src none) childDsts s1.children with
              | none => simp [hset] at h1
              | some env2 =>
                simp only [hset, Option.some.injEq, Prod.mk.injEq] at h1 ⊢
                rcases h1 with ⟨rfl, rfl⟩
                refine ⟨_, ⟨rfl, by simp [hsc]⟩, ?_⟩
                refine ⟨lowEquiv_heapSet hlow.heap_eq p none none trivial,
                  rfl, by simp [hlow.pool_eq], hlow.nextId_eq,
                  hlow.alloc_eq, hlow.free_eq, hlow.reuse_eq, hlow.cow_eq, hlow.crypto_eq⟩
            · have hb : (childDsts.length != s1.children.length) = true := by simp [hlen]
              simp [hb] at h1
          · have hb : (s1.rc != 1) = true := by simp [hrc1]
            simp [hb] at h1
  | reuseFromPool dst tag sc payload childVars lbl =>
    simp only [execInstrCT, execInstr] at h1 ⊢
    rw [← hlow.env_eq, ← hlow.pool_eq]
    by_cases har : childVars.length = sc.arity
    · simp only [har, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      cases hpop : poolPop st1.pool sc with
      | none => simp [hpop] at h1
      | some res =>
        rcases res with ⟨p, pool'⟩
        simp only [hpop] at h1 ⊢
        cases hres : resolveChildVars st1.env childVars with
        | none => simp [hres] at h1
        | some cPtrs =>
          simp only [hres] at h1 ⊢
          by_cases hany : cPtrs.any (fun c => decide (c ≥ p)) = true
          · simp [hany] at h1
          · simp only [hany, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
            have hinc := lowEquiv_incChildrenRc cPtrs hlow.heap_eq
            cases hinc1 : incChildrenRc st1.heap cPtrs with
            | none => simp [hinc1] at h1
            | some ha1 =>
              simp only [hinc1] at h1 hinc
              cases hinc2 : incChildrenRc st2.heap cPtrs with
              | none => simp [hinc2] at hinc
              | some ha2 =>
                simp only [hinc2] at hinc ⊢
                simp only [Option.some.injEq, Prod.mk.injEq] at h1
                rcases h1 with ⟨rfl, rfl⟩
                refine ⟨_, rfl, ?_⟩
                refine ⟨lowEquiv_heapSet hinc p _ _ (lowEquivSlot_refl _),
                  by simp [hlow.env_eq], rfl, hlow.nextId_eq,
                  hlow.alloc_eq, hlow.free_eq, by simp [hlow.reuse_eq], hlow.cow_eq, hlow.crypto_eq⟩
    · have hb : (childVars.length != sc.arity) = true := by simp [har]
      simp [hb] at h1
  | updatePayloadInPlace src newPayload =>
    simp only [execInstrCT, execInstr] at h1 ⊢
    rw [← hlow.env_eq, ← hlow.nextId_eq]
    cases henv : envGet st1.env src with
    | none => simp [henv] at h1
    | some p =>
      simp only [henv] at h1 ⊢
      have hp := hlow.heap_eq p
      cases h1p : st1.heap p with
      | none => simp [h1p] at h1
      | some s1 =>
        simp only [h1p] at h1 hp
        cases h2p : st2.heap p with
        | none => simp [h2p, LowEquivOptSlot] at hp
        | some s2 =>
          simp only [h2p, LowEquivOptSlot] at hp ⊢
          rcases hp with ⟨hrc, htag, hsc, hch, hsec, horig, hpub⟩
          rw [← hrc, ← hsc, ← hch]
          by_cases hrc1 : s1.rc = 1
          · have hbeq1 : (s1.rc == 1) = true := by simp [hrc1]
            have hbeq2 : (s2.rc == 1) = true := by simp [← hrc, hrc1]
            simp only [hbeq1, hbeq2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1 ⊢
            rcases h1 with ⟨rfl, rfl⟩
            refine ⟨_, ⟨rfl, rfl⟩, ?_⟩
            refine ⟨lowEquiv_heapSet hlow.heap_eq p _ _ ⟨rfl, htag, rfl, rfl, hsec, horig, fun _ => rfl⟩,
              rfl, hlow.pool_eq, rfl,
              hlow.alloc_eq, hlow.free_eq, by simp [hlow.reuse_eq], hlow.cow_eq, hlow.crypto_eq⟩
          · have hb1 : (s1.rc == 1) = false := by simp [hrc1]
            simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
            have hinc := lowEquiv_incChildrenRc s1.children hlow.heap_eq
            cases hinc1 : incChildrenRc st1.heap s1.children with
            | none => simp [hinc1] at h1
            | some ha1 =>
              simp only [hinc1] at h1 hinc
              cases hinc2 : incChildrenRc st2.heap s1.children with
              | none => simp [hinc2] at hinc
              | some ha2 =>
                simp only [hinc2] at hinc ⊢
                have hb2 : (s2.rc == 1) = false := by simp [← hrc, hrc1]
                simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1 ⊢
                rcases h1 with ⟨rfl, rfl⟩
                refine ⟨_, ⟨rfl, by simp [hsc]⟩, ?_⟩
                have hdec : LowEquivOptSlot
                    (some { s1 with rc := s1.rc - 1 })
                    (some { rc := s1.rc - 1, tag := s2.tag, sizeClass := s1.sizeClass,
                            payload := s2.payload, children := s1.children,
                            sec := s2.sec, origin := s2.origin }) :=
                  ⟨rfl, htag, rfl, rfl, hsec, horig, hpub⟩
                have hnew : LowEquivOptSlot
                    (some ⟨1, s1.tag, s1.sizeClass, newPayload, s1.children, s1.sec, st1.nextId⟩)
                    (some ⟨1, s2.tag, s1.sizeClass, newPayload, s1.children, s2.sec, st1.nextId⟩) :=
                  ⟨rfl, htag, rfl, rfl, hsec, rfl, fun _ => rfl⟩
                have hmid := lowEquiv_heapSet hinc p _ _ hdec
                refine ⟨lowEquiv_heapSet hmid st1.nextId _ _ hnew,
                  by simp [hlow.env_eq], hlow.pool_eq, by simp [hlow.nextId_eq],
                  by simp [hlow.alloc_eq], hlow.free_eq, hlow.reuse_eq,
                  by simp [hlow.cow_eq], hlow.crypto_eq⟩

/-- **`@cryptosafe` Multi-Step Constant-Time Non-Interference Theorem:**
    Executing ANY program `prog` from two low-equivalent states produces BIT-IDENTICAL
    `LeakageTrace`s and preserves `LowEquivState`. -/
theorem cryptosafe_prog_noninterference (prog : List Instr) :
    ∀ {st1 st2 st1' : MachineState} {tr1 : LeakageTrace},
      LowEquivState st1 st2 →
      execProgCT st1 prog = some (st1', tr1) →
      ∃ st2', execProgCT st2 prog = some (st2', tr1) ∧ LowEquivState st1' st2' := by
  induction prog with
  | nil =>
    intro st1 st2 st1' tr1 hlow h1
    simp [execProgCT] at h1
    rcases h1 with ⟨rfl, rfl⟩
    exact ⟨st2, rfl, hlow⟩
  | cons i is ih =>
    intro st1 st2 st1' tr1 hlow h1
    simp only [execProgCT] at h1 ⊢
    cases hs1 : execInstrCT st1 i with
    | none => rw [hs1] at h1; cases h1
    | some r1 =>
      rcases r1 with ⟨stm1, tra1⟩
      simp only [hs1] at h1
      cases hp1 : execProgCT stm1 is with
      | none => simp [hp1] at h1
      | some r2 =>
        rcases r2 with ⟨stf1, trb1⟩
        simp only [hp1] at h1
        injection h1 with h1'
        rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
        rcases cryptosafe_step_noninterference hlow hs1 with ⟨stm2, hs2, hlowm⟩
        rcases ih hlowm hp1 with ⟨stf2, hp2, hlowf⟩
        simp only [hs2, hp2]
        exact ⟨stf2, rfl, hlowf⟩

/-- Predicate stating a leakage event is neither a heap allocation nor a CoW copy. -/
def isZeroAllocEvent : LeakEvent → Prop
  | .evAlloc _ _ => False
  | .evCow _ _ _ => False
  | _ => True

/-- **`@cryptosafe` + `@inPlace` Zero Allocator Timing-Channel Theorem:**
    Every step accepted by `checkFipInstr` on a `FipCtxSound` state emits ONLY
    zero-allocation, zero-CoW leakage events (eliminating allocator timing side-channels). -/
theorem cryptosafe_fip_step_no_alloc_or_cow_event {ctx ctx' : FipCtx}
    {st st' : MachineState} {ins : Instr} {dsc : SizeClass} {tr : LeakageTrace}
    (hchk : checkFipInstr ctx ins dsc = some ctx')
    (hsound : FipCtxSound ctx st)
    (hct : execInstrCT st ins = some (st', tr)) :
    ∀ ev ∈ tr, isZeroAllocEvent ev := by
  cases ins with
  | nop =>
    simp [execInstrCT] at hct
    rcases hct with ⟨_, rfl⟩
    intro ev hev
    simp at hev
    subst hev
    trivial
  | alloc _ _ _ _ _ _ => simp [checkFipInstr] at hchk
  | dup _ _ => simp [checkFipInstr] at hchk
  | drop src =>
    simp only [execInstrCT] at hct
    cases henv : envGet st.env src with
    | none => rw [henv] at hct; cases hct
    | some p =>
      rw [henv] at hct
      cases hex : execInstr st (.drop src) with
      | none => rw [hex] at hct; cases hct
      | some stm =>
        rw [hex] at hct
        simp at hct
        rcases hct with ⟨_, rfl⟩
        intro ev hev
        simp at hev
        subst hev
        trivial
  | dismantleToPool src childDsts =>
    simp only [execInstrCT] at hct
    cases henv : envGet st.env src with
    | none => simp [henv] at hct
    | some p =>
      simp only [henv] at hct
      cases hp : st.heap p with
      | none => simp [hp] at hct
      | some s =>
        simp only [hp] at hct
        cases hex : execInstr st (.dismantleToPool src childDsts) with
        | none => simp [hex] at hct
        | some stm =>
          simp only [hex, Option.some.injEq, Prod.mk.injEq] at hct
          rcases hct with ⟨_, rfl⟩
          intro ev hev
          simp at hev
          subst hev
          trivial
  | reuseFromPool dst tag sc payload childVars lbl =>
    simp only [execInstrCT] at hct
    cases hpop : poolPop st.pool sc with
    | none => simp [hpop] at hct
    | some res =>
      rcases res with ⟨p, pool'⟩
      simp only [hpop] at hct
      cases hex : execInstr st (.reuseFromPool dst tag sc payload childVars lbl) with
      | none => simp [hex] at hct
      | some stm =>
        simp only [hex, Option.some.injEq, Prod.mk.injEq] at hct
        rcases hct with ⟨_, rfl⟩
        intro ev hev
        simp at hev
        subst hev
        trivial
  | updatePayloadInPlace src newPayload =>
    simp only [checkFipInstr] at hchk
    by_cases hmem : src ∈ ctx.uniqueRegs
    · rcases hsound src hmem with ⟨p, s, henv, hp, hrc1⟩
      simp only [execInstrCT, henv, hp] at hct
      cases hex : execInstr st (.updatePayloadInPlace src newPayload) with
      | none => simp [hex] at hct
      | some stm =>
        have hbeq : (s.rc == 1) = true := by simp [hrc1]
        simp only [hex, hbeq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hct
        rcases hct with ⟨_, rfl⟩
        intro ev hev
        simp at hev
        subst hev
        trivial
    · simp [hmem] at hchk


/-! ============================================================================
    Part 7: Fail-Closed Negative-Control Counterexample Theorems
    ============================================================================ -/

/-- Counterexample 1: 2-node cyclic heap `0 ↔ 1` with `rc = 1` each and empty `env = []`.
    Proves that WITHOUT `SingleOriginDag`, exact Perceus RC (`RcExact`) STILL LEAKS CYCLES! -/
def cyclicTwoNodeHeap : Heap
  | 0 => some ⟨1, 10, .sc1, 100, [1], .pub, 0⟩
  | 1 => some ⟨1, 11, .sc1, 200, [0], .pub, 1⟩
  | _ => none

def cyclicTwoNodeState : MachineState :=
  { heap := cyclicTwoNodeHeap
    env := []
    pool := []
    nextId := 2
    allocCount := 2
    freeCount := 0
    reuseCount := 0
    cowCount := 0
    cryptoMode := false }

theorem neg_two_node_cycle_leaks_without_dag :
    RcExact cyclicTwoNodeState ∧
    ¬ SingleOriginDag cyclicTwoNodeState.heap cyclicTwoNodeState.nextId ∧
    cyclicTwoNodeState.heap 0 ≠ none ∧
    cyclicTwoNodeState.heap 1 ≠ none ∧
    ¬ Reachable cyclicTwoNodeState.heap cyclicTwoNodeState.env 0 ∧
    ¬ Reachable cyclicTwoNodeState.heap cyclicTwoNodeState.env 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro p s hp
      match p with
      | 0 =>
        simp [cyclicTwoNodeState, cyclicTwoNodeHeap] at hp
        subst hp
        rfl
      | 1 =>
        simp [cyclicTwoNodeState, cyclicTwoNodeHeap] at hp
        subst hp
        rfl
      | n + 2 =>
        simp [cyclicTwoNodeState, cyclicTwoNodeHeap] at hp
    · intro p hmem; cases hmem
    · intro p sc hmem; cases hmem
    · exact List.Pairwise.nil
  · intro hdag
    have hlt := hdag.child_lt 0 ⟨1, 10, .sc1, 100, [1], .pub, 0⟩ 1 rfl (List.Mem.head _)
    omega
  · simp [cyclicTwoNodeState, cyclicTwoNodeHeap]
  · simp [cyclicTwoNodeState, cyclicTwoNodeHeap]
  · intro hreach
    rcases reachable_implies_exists_root hreach with ⟨r, hr⟩
    cases hr
  · intro hreach
    rcases reachable_implies_exists_root hreach with ⟨r, hr⟩
    cases hr

/-- Counterexample 2: 1-node self-loop `0 → 0` with `rc = 1` and `env = []` leaks cell 0. -/
def selfLoopHeap : Heap
  | 0 => some ⟨1, 7, .sc1, 42, [0], .pub, 0⟩
  | _ => none

def selfLoopState : MachineState :=
  { heap := selfLoopHeap
    env := []
    pool := []
    nextId := 1
    allocCount := 1
    freeCount := 0
    reuseCount := 0
    cowCount := 0
    cryptoMode := false }

theorem neg_self_cycle_leaks_cell :
    RcExact selfLoopState ∧
    ¬ SingleOriginDag selfLoopState.heap selfLoopState.nextId ∧
    selfLoopState.heap 0 ≠ none ∧
    ¬ Reachable selfLoopState.heap selfLoopState.env 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro p s hp
      match p with
      | 0 =>
        simp [selfLoopState, selfLoopHeap] at hp
        subst hp
        rfl
      | n + 1 =>
        simp [selfLoopState, selfLoopHeap] at hp
    · intro p hmem; cases hmem
    · intro p sc hmem; cases hmem
    · exact List.Pairwise.nil
  · intro hdag
    have hlt := hdag.child_lt 0 ⟨1, 7, .sc1, 42, [0], .pub, 0⟩ 0 rfl (List.Mem.head _)
    omega
  · simp [selfLoopState, selfLoopHeap]
  · intro hreach
    rcases reachable_implies_exists_root hreach with ⟨r, hr⟩
    cases hr

/-- Shared `rc = 2` state: both register 0 and register 1 alias slot 0 (`payload = 42`). -/
def sharedAliasHeap : Heap
  | 0 => some ⟨2, 1, .sc0, 42, [], .pub, 0⟩
  | _ => none

def sharedAliasState : MachineState :=
  { heap := sharedAliasHeap
    env := [some 0, some 0]
    pool := []
    nextId := 1
    allocCount := 1
    freeCount := 0
    reuseCount := 0
    cowCount := 0
    cryptoMode := false }

/-- Counterexample 3: Dropping the `rc == 1` guard and mutating an `rc = 2` slot in place
    corrupts the pure value snapshot of alias register 1 (changes `42` to `999`)! -/
theorem neg_mutate_rc2_without_cow_corrupts_alias :
    let hBad := heapSet sharedAliasState.heap 0 (some ⟨2, 1, .sc0, 999, [], .pub, 0⟩)
    readVal sharedAliasState.heap 2 0 = some (.v0 1 42) ∧
    readVal hBad 2 0 = some (.v0 1 999) ∧
    readVal hBad 2 0 ≠ readVal sharedAliasState.heap 2 0 := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  cases h

/-- Counterexample 4: Attempting `dismantleToPool` on a shared `rc = 2` slot fails closed
    (`execInstr = none`), preventing use-after-free on alias register 1. -/
theorem neg_dismantle_shared_rejected :
    execInstr sharedAliasState (.dismantleToPool 0 []) = none := by
  rfl

/-- Counterexample 5: If the `rc == 1` guard on `dismantleToPool` were dropped, freeing
    slot 0 leaves alias register 1 dangling (`readVal = none`, use-after-free!). -/
theorem neg_unguarded_dismantle_shared_causes_uaf :
    let hUaf := heapSet sharedAliasState.heap 0 none
    envGet sharedAliasState.env 1 = some 0 ∧
    readVal sharedAliasState.heap 2 0 = some (.v0 1 42) ∧
    readVal hUaf 2 0 = none := by
  exact ⟨rfl, rfl, rfl⟩

/-- Counterexample 6: Attempting to reuse a `.sc1` token for a `.sc2` allocation is
    rejected by BOTH `checkFipProgram` and `execInstr`. -/
theorem neg_size_class_mismatch_reuse_rejected :
    let ctx : FipCtx := { uniqueRegs := [0], tokens := [.sc1] }
    let prog : List (Instr × SizeClass) :=
      [(.reuseFromPool 1 5 .sc2 77 [0, 0] .pub, .sc2)]
    let st : MachineState :=
      { heap := sharedAliasHeap, env := [some 0], pool := [(0, .sc1)],
        nextId := 1, allocCount := 1, freeCount := 0, reuseCount := 0,
        cowCount := 0, cryptoMode := false }
    checkFipProgram ctx prog = false ∧
    execInstr st (.reuseFromPool 1 5 .sc2 77 [0, 0] .pub) = none := by
  exact ⟨rfl, rfl⟩

/-- Counterexample 7: Consuming a single linear reuse token twice is rejected by BOTH
    `checkFipProgram` and `execProg`. -/
theorem neg_double_reuse_token_rejected :
    let ctx : FipCtx := { uniqueRegs := [], tokens := [.sc0] }
    let prog : List (Instr × SizeClass) :=
      [(.reuseFromPool 0 1 .sc0 10 [] .pub, .sc0),
       (.reuseFromPool 1 2 .sc0 20 [] .pub, .sc0)]
    let st : MachineState :=
      { heap := fun _ => none, env := [], pool := [(0, .sc0)],
        nextId := 1, allocCount := 1, freeCount := 0, reuseCount := 0,
        cowCount := 0, cryptoMode := false }
    checkFipProgram ctx prog = false ∧
    execProg st (prog.map Prod.fst) = none := by
  exact ⟨rfl, rfl⟩

/-- Counterexample 8: Dismantling a slot without reusing it leaks a reuse token and is
    rejected by `checkFipProgram` (`tokens` non-empty at exit). -/
theorem neg_leaked_reuse_token_rejected :
    let ctx : FipCtx := { uniqueRegs := [0], tokens := [] }
    let prog : List (Instr × SizeClass) :=
      [(.dismantleToPool 0 [], .sc0)]
    checkFipProgram ctx prog = false := by
  rfl

/-- Counterexample 9: Reusing an older slot `p = 0` with a newer child `c = 1 > p`
    violates `SingleOriginDag` and is rejected fail-closed by `reuseFromPool`. -/
theorem neg_back_edge_reuse_rejected :
    let h : Heap := fun q => if q = 1 then some ⟨1, 1, .sc0, 5, [], .pub, 1⟩ else none
    let st : MachineState :=
      { heap := h, env := [some 1], pool := [(0, .sc1)],
        nextId := 2, allocCount := 2, freeCount := 0, reuseCount := 0,
        cowCount := 0, cryptoMode := false }
    let hBad := heapSet h 0 (some ⟨1, 2, .sc1, 9, [1], .pub, 0⟩)
    execInstr st (.reuseFromPool 1 2 .sc1 9 [0] .pub) = none ∧
    ¬ SingleOriginDag hBad 2 := by
  constructor
  · rfl
  · intro hdag
    have hlt := hdag.child_lt 0 ⟨1, 2, .sc1, 9, [1], .pub, 0⟩ 1
      (by simp [heapSet]) (List.Mem.head _)
    omega

/-- Counterexample 10: Dropping `@cryptosafe` and branching on a secret payload leaks
    distinguishable `LeakageTrace`s on `LowEquivState` inputs. -/
def unsafeSecretBranchTrace (st : MachineState) (reg : Nat) : LeakageTrace :=
  match envGet st.env reg with
  | none => []
  | some p =>
    match st.heap p with
    | none => []
    | some s => [.evBranch (s.payload == 0)]

def secretZeroState : MachineState :=
  { heap := fun q => if q = 0 then some ⟨1, 1, .sc0, 0, [], .sec, 0⟩ else none
    env := [some 0]
    pool := []
    nextId := 1
    allocCount := 1
    freeCount := 0
    reuseCount := 0
    cowCount := 0
    cryptoMode := true }

def secretNonZeroState : MachineState :=
  { heap := fun q => if q = 0 then some ⟨1, 1, .sc0, 1337, [], .sec, 0⟩ else none
    env := [some 0]
    pool := []
    nextId := 1
    allocCount := 1
    freeCount := 0
    reuseCount := 0
    cowCount := 0
    cryptoMode := true }

theorem neg_secret_branch_breaks_ct_noninterference :
    LowEquivState secretZeroState secretNonZeroState ∧
    unsafeSecretBranchTrace secretZeroState 0 ≠
      unsafeSecretBranchTrace secretNonZeroState 0 := by
  constructor
  · refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro p
    cases p with
    | zero =>
      simp [secretZeroState, secretNonZeroState, LowEquivOptSlot, LowEquivSlot]
    | succ k =>
      simp [secretZeroState, secretNonZeroState, LowEquivOptSlot]
  · decide

/-! ============================================================================
    Part 8: Kernel-Checked Executable Positive & Negative Witnesses
    ============================================================================ -/

/-- Sample unique leaf initial state: reg 0 -> slot 0 (tag 1, payload 10, rc = 1). -/
def uniqueLeafState : MachineState :=
  { heap := fun q => if q = 0 then some ⟨1, 1, .sc0, 10, [], .pub, 0⟩ else none
    env := [some 0]
    pool := []
    nextId := 1
    allocCount := 1
    freeCount := 0
    reuseCount := 0
    cowCount := 0
    cryptoMode := false }

/-- Sample unique binary tree initial state:
    slot 0 = leaf(1, 10), slot 1 = leaf(1, 20), slot 2 = node2(2, 30, [0, 1]), reg 0 -> 2. -/
def uniqueTreeHeap : Heap
  | 0 => some ⟨1, 1, .sc0, 10, [], .pub, 0⟩
  | 1 => some ⟨1, 1, .sc0, 20, [], .pub, 1⟩
  | 2 => some ⟨1, 2, .sc2, 30, [0, 1], .pub, 2⟩
  | _ => none

def uniqueTreeState : MachineState :=
  { heap := uniqueTreeHeap
    env := [some 2, none, none]
    pool := []
    nextId := 3
    allocCount := 3
    freeCount := 0
    reuseCount := 0
    cowCount := 0
    cryptoMode := false }

/-- Witness 1 (Positive): In-place leaf update (`rc = 1`) achieves zero allocs,
    zero CoW copies, `reuseCount = 1`, and updated pure snapshot `v0 1 42`. -/
theorem witness_pos_leaf_inplace_update :
    (match execInstr uniqueLeafState (.updatePayloadInPlace 0 42) with
     | some st' =>
       st'.allocCount == 1 && st'.cowCount == 0 && st'.reuseCount == 1 &&
       st'.nextId == 1 && readReg st' 0 == some (.v0 1 42)
     | none => false) = true := by
  decide

/-- Witness 2 (Positive): Verified `@inPlace` binary tree mirror (dismantle node 2
    into child regs 1, 2, then reuse slot 2 with swapped children `[2, 1]` and new payload 99)
    passes `checkFipProgram`, achieves zero allocs / zero CoW / empty final pool, and
    produces the exact mirrored `PureVal`! -/
theorem witness_pos_tree_mirror_fip :
    let ctx : FipCtx := { uniqueRegs := [0], tokens := [] }
    let prog : List (Instr × SizeClass) :=
      [(.dismantleToPool 0 [1, 2], .sc2),
       (.reuseFromPool 0 2 .sc2 99 [2, 1] .pub, .sc2)]
    checkFipProgram ctx prog = true ∧
    (match execProg uniqueTreeState (prog.map Prod.fst) with
     | some st' =>
       st'.allocCount == 3 && st'.cowCount == 0 && st'.reuseCount == 1 &&
       st'.nextId == 3 && st'.pool.isEmpty &&
       readReg st' 0 == some (.v2 2 99 (.v0 1 20) (.v0 1 10))
     | none => false) = true := by
  constructor
  · decide
  · decide

/-- Witness 3 (Positive): Two-stage FIP pipeline (dismantle leaf -> reuse leaf -> in-place update)
    passes `checkFipProgram` and runs with ZERO heap growth and `reuseCount = 2`. -/
theorem witness_pos_two_stage_fip_pipeline :
    let ctx : FipCtx := { uniqueRegs := [0], tokens := [] }
    let prog : List (Instr × SizeClass) :=
      [(.dismantleToPool 0 [], .sc0),
       (.reuseFromPool 0 7 .sc0 55 [] .pub, .sc0),
       (.updatePayloadInPlace 0 88, .sc0)]
    checkFipProgram ctx prog = true ∧
    (match execProg uniqueLeafState (prog.map Prod.fst) with
     | some st' =>
       st'.allocCount == 1 && st'.cowCount == 0 && st'.reuseCount == 2 &&
       st'.pool.isEmpty && readReg st' 0 == some (.v0 7 88)
     | none => false) = true := by
  constructor
  · decide
  · decide

/-- Witness 4 (Positive): Shared `rc = 2` update triggers CoW clone (`cowCount = 1`),
    updates reg 0 to `99`, and preserves alias reg 1 at `42`. -/
theorem witness_pos_shared_cow_preserves_alias :
    (match execInstr sharedAliasState (.updatePayloadInPlace 0 99) with
     | some st' =>
       st'.cowCount == 1 && st'.allocCount == 2 &&
       readReg st' 0 == some (.v0 1 99) &&
       readReg st' 1 == some (.v0 1 42)
     | none => false) = true := by
  decide

/-- Witness 5 (Positive): Cascading Perceus drop on root of 3-node DAG reclaims
    ALL 3 slots deterministically (`freeCount = 3`, heap completely empty at 0, 1, 2). -/
theorem witness_pos_cascading_drop_reclaims_all :
    (match execInstr uniqueTreeState (.drop 0) with
     | some st' =>
       st'.freeCount == 3 &&
       st'.heap 0 == none && st'.heap 1 == none && st'.heap 2 == none
     | none => false) = true := by
  simp [execInstr, uniqueTreeState, uniqueTreeHeap, envGet, dropPtr, dropPtr.dropList, heapSet]

/-- Witness 6 (Positive): `@cryptosafe` FIP execution on two low-equivalent states
    with distinct secret payloads (`0` vs `1337`) emits BIT-IDENTICAL leakage traces! -/
theorem witness_pos_cryptosafe_equal_traces :
    let prog : List Instr :=
      [.updatePayloadInPlace 0 42, .dismantleToPool 0 [], .reuseFromPool 0 1 .sc0 7 [] .sec]
    (match execProgCT secretZeroState prog, execProgCT secretNonZeroState prog with
     | some (_, tr1), some (_, tr2) => tr1 == tr2
     | _, _ => false) = true := by
  decide

/-- Witness 7 (Negative): `checkFipProgram` rejects fresh `alloc` inside `@inPlace`. -/
theorem witness_neg_fip_rejects_fresh_alloc :
    checkFipProgram { uniqueRegs := [], tokens := [] }
      [(.alloc 0 1 .sc0 10 [] .pub, .sc0)] = false := by
  decide

/-- Witness 8 (Negative): `checkFipProgram` rejects `dup` inside `@inPlace`. -/
theorem witness_neg_fip_rejects_dup :
    checkFipProgram { uniqueRegs := [0], tokens := [] }
      [(.dup 1 0, .sc0)] = false := by
  decide

/-- Witness 9 (Negative): `checkFipProgram` rejects `updatePayloadInPlace` on non-unique reg. -/
theorem witness_neg_fip_rejects_shared_inplace :
    checkFipProgram { uniqueRegs := [], tokens := [] }
      [(.updatePayloadInPlace 0 99, .sc0)] = false := by
  decide

/-- Witness 10 (Negative): `checkFipProgram` rejects `dismantleToPool` on non-unique reg. -/
theorem witness_neg_fip_rejects_shared_dismantle :
    checkFipProgram { uniqueRegs := [], tokens := [] }
      [(.dismantleToPool 0 [], .sc0)] = false := by
  decide

/-- Witness 11 (Negative): `checkFipProgram` rejects arity mismatch on `reuseFromPool`. -/
theorem witness_neg_fip_rejects_arity_mismatch :
    checkFipProgram { uniqueRegs := [], tokens := [.sc2] }
      [(.reuseFromPool 0 1 .sc2 10 [0] .pub, .sc2)] = false := by
  decide

/-- Witness 12 (Negative): `unsafeSecretBranchTrace` distinguishes secret `0` from `1337`. -/
theorem witness_neg_ct_detects_secret_branch :
    (unsafeSecretBranchTrace secretZeroState 0 ==
      unsafeSecretBranchTrace secretNonZeroState 0) = false := by
  decide

/-! ============================================================================
    Part 9: End-to-End Composed Master Soundness Theorems
    ============================================================================ -/

/-- **Zed Single-Origin Zero-Aliasing, Perceus Acyclic RC Completeness & Verified
    `@inPlace` (FIP) Master Soundness Theorem:**
    For any `WellFormed` state `st` refining pure environment `penv`:
    1. **Zero Cycles:** No directed cycle `HeapPath st.heap p p` exists.
    2. **Perceus Zero-Cycle-Leak Completeness:** Every live slot is reachable from `st.env`
       (zero unreachable leaks without any tracing GC).
    3. **Zero UAF:** Every reachable pointer is live in `st.heap`.
    4. **Single-Origin Zero-Aliasing:** Any `rc = 1` slot owned by register `x` has zero
       other register aliases and zero heap parents.
    5. **Verified `@inPlace` FIP Reuse & Pure Equivalence:** In-place update on a unique
       `rc = 1` slot performs ZERO fresh allocations, ZERO CoW copies, preserves
       `SingleOriginDag`, and matches pure functional update bit-identically across all registers.
    6. **`@cryptosafe` Constant-Time Non-Interference:** On any low-equivalent peer state
       `st2`, executing any program `prog` emits bit-identical `LeakageTrace`s. -/
theorem zed_zero_alias_perceus_fip_master_soundness
    (st st' st2 : MachineState) (penv penv' : PureEnv)
    (src p : Nat) (s : Slot) (newPayload : Int)
    (prog : List Instr) (stCt' : MachineState) (tr : LeakageTrace)
    (href : StateRefines st penv)
    (hlow : LowEquivState st st2)
    (henv : envGet st.env src = some p)
    (hp : st.heap p = some s)
    (hrc1 : s.rc = 1)
    (hexec : execInstr st (.updatePayloadInPlace src newPayload) = some st')
    (hpure : evalPureUpdatePayload penv src newPayload = some penv')
    (hct : execProgCT st prog = some (stCt', tr)) :
    (∀ q, ¬ HeapPath st.heap q q) ∧
    (∀ q sq, st.heap q = some sq → Reachable st.heap st.env q) ∧
    (∀ q, Reachable st.heap st.env q → st.heap q ≠ none) ∧
    ((∀ y, y ≠ src → envGet st.env y ≠ some p) ∧
     (∀ q sq, st.heap q = some sq → p ∉ sq.children)) ∧
    (st'.allocCount = st.allocCount ∧ st'.cowCount = st.cowCount ∧
     SingleOriginDag st'.heap st'.nextId ∧
     ∀ y, readReg st' y = penvGet penv' y) ∧
    (∃ st2', execProgCT st2 prog = some (st2', tr) ∧ LowEquivState stCt' st2') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    exact singleOriginDag_acyclic href.wf.dag
  · intro q sq hsq
    exact perceus_zero_cycle_leaks st href.wf q sq hsq
  · intro q hreach
    exact wellFormed_reachable_implies_live st href.wf hreach
  · exact unique_rc_one_zero_alias st href.wf src p s hp hrc1 henv
  · have ⟨ha, hc, _, _, _⟩ := exec_updatePayloadInPlace_rc1_zero_alloc henv hp hrc1 hexec
    have hdag' := exec_updatePayloadInPlace_rc1_preserves_dag href.wf.dag henv hp hrc1 hexec
    have hsim := updatePayloadInPlace_rc1_simulation href henv hp hrc1 hexec hpure
    exact ⟨ha, hc, hdag', hsim⟩
  · exact cryptosafe_prog_noninterference prog hlow hct

/-- **Composed `@inPlace` + `@cryptosafe` Certification Corollary:**
    Any single FIP-checked step on a `FipCtxSound` state simultaneously guarantees:
    (a) zero fresh allocations, zero CoW copies, zero heap growth,
    (b) zero allocator/CoW timing events in the constant-time leakage trace, and
    (c) constant-time non-interference against any low-equivalent peer state. -/
theorem zed_fip_cryptosafe_certification_corollary
    {ctx ctx' : FipCtx} {st st' st2 : MachineState}
    {ins : Instr} {dsc : SizeClass} {tr : LeakageTrace}
    (hchk : checkFipInstr ctx ins dsc = some ctx')
    (hsound : FipCtxSound ctx st)
    (hlow : LowEquivState st st2)
    (hexec : execInstr st ins = some st')
    (hct : execInstrCT st ins = some (st', tr)) :
    (st'.allocCount = st.allocCount ∧ st'.cowCount = st.cowCount ∧ st'.nextId = st.nextId) ∧
    (∀ ev ∈ tr, isZeroAllocEvent ev) ∧
    (∃ st2', execInstrCT st2 ins = some (st2', tr) ∧ LowEquivState st' st2') := by
  exact ⟨
    fip_step_zero_alloc_and_zero_cow hchk hsound hexec,
    cryptosafe_fip_step_no_alloc_or_cow_event hchk hsound hct,
    cryptosafe_step_noninterference hlow hct
  ⟩

end ZedVerify.ZeroAliasPerceusFipReuseSound
