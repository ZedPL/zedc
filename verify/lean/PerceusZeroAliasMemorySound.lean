/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  End-to-End Beyond-Perceus Zero-Aliasing Memory Safety
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/PerceusZeroAliasMemorySound.lean

  Complete zero-trust, zero-import formal proofs covering Beyond-Perceus
  zero-aliasing value-heap memory safety plus explicit fail-closed
  negative-control counterexample theorems:

    Part 1 — Acyclic Value Heap (DAG), Perceus RC Invariants & Zero Leaks
      - Positive:
          * `dag_implies_acyclic`
          * `wellFormed_live_implies_reachable`
          * `wellFormed_no_leaks`
          * `wellFormed_reachable_implies_live`

    Part 2 — Perceus Cascading Drop, CoW Update, Zero UAF & Zero Double-Free
      - Positive:
          * `dropStep_safe_and_preserves`
          * `dropLoop_complete_and_safe`
          * `zero_use_after_free_read`
          * `zero_double_free_drop`
          * `step_preserves_wellFormed`
          * `exec_preserves_wellFormed`

    Part 3 — Value Snapshot & Read-Only Call Immutability
      - Positive:
          * `valSnapshot_fuel_irrel`
          * `valSnapshot_ne_dangling`
          * `step_preserves_unconsumed_snapshot`
          * `exec_preserves_unconsumed_snapshot`
          * `readonly_call_immutability`

    Part 4 — Fail-Closed Negative Controls
      - Negative Controls:
          * `neg_cyclic_pointer_leaks_cell`
          * `neg_mutate_rc2_without_cow_corrupts_snapshot`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/PerceusZeroAliasMemorySound.lean
-/

namespace ZedVerify.PerceusZeroAliasMemorySound

/-! ============================================================================
    Part 1: Acyclic Value Heap (DAG), Perceus RC Invariants & Zero Leaks
    ============================================================================ -/

/-- A heap-allocated value cell with reference count, scalar payload, and
    child pointers. -/
structure Cell where
  rc : Nat
  payload : Int
  children : List Nat
  deriving DecidableEq, Repr

/-- Total map from pointer index to optional live heap cell. -/
abbrev Heap := Nat → Option Cell

/-- Finite root environment mapping variable slots to optional heap pointers. -/
abbrev Env := List (Option Nat)

/-- Machine state for the Beyond-Perceus value heap. -/
structure State where
  heap : Heap
  env : Env
  nextId : Nat

/-- Pointwise heap update at address `p`. -/
def heapUpdate (h : Heap) (p : Nat) (v : Option Cell) : Heap :=
  fun q => if q = p then v else h q

/-- Look up variable slot `x` in `env`. -/
def envGet : Env → Nat → Option Nat
  | [], _ => none
  | v :: _, 0 => v
  | _ :: xs, n + 1 => envGet xs n

/-- Update variable slot `x` in `env`. -/
def envSet : Env → Nat → Option Nat → Env
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: envSet xs n v

/-- Indicator `1` if `o = some p`, else `0`. -/
def optEq (o : Option Nat) (p : Nat) : Nat :=
  if o = some p then 1 else 0

/-- Number of root references to pointer `p` in `env`. -/
def rootRefs : Env → Nat → Nat
  | [], _ => 0
  | o :: xs, p => optEq o p + rootRefs xs p

/-- Number of occurrences of pointer `p` in a pointer list. -/
def countPtr : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, p => (if x = p then 1 else 0) + countPtr xs p

/-- Number of references to `p` held by cell `q`. -/
def cellRefs (h : Heap) (q p : Nat) : Nat :=
  match h q with
  | none => 0
  | some c => countPtr c.children p

/-- Total number of heap references to `p` from all cells `q < limit`. -/
def heapRefs (h : Heap) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, p => heapRefs h n p + cellRefs h n p

/-- Reference count of cell `q`, or `0` if unallocated/freed. -/
def cellRc (h : Heap) (q : Nat) : Nat :=
  match h q with
  | none => 0
  | some c => c.rc

/-- Sum of reference counts across all cells `q < limit` (termination measure). -/
def rcSum (h : Heap) : Nat → Nat
  | 0 => 0
  | n + 1 => rcSum h n + cellRc h n

/-- Every allocated cell index is strictly below `nextId`. -/
def HeapBounded (h : Heap) (nextId : Nat) : Prop :=
  ∀ q, nextId ≤ q → h q = none

/-- Acyclic value heap (DAG) invariant: every child pointer points strictly to
    a lower-index cell. -/
def HeapDAG (h : Heap) : Prop :=
  ∀ q c ch, h q = some c → ch ∈ c.children → ch < q

/-- Exact Perceus reference-counting invariant parameterized by a pending-drop
    worklist `W`. -/
def RcWithWorklist (h : Heap) (nextId : Nat) (env : Env) (W : List Nat) : Prop :=
  ∀ p, match h p with
    | none => rootRefs env p = 0 ∧ heapRefs h nextId p = 0 ∧ countPtr W p = 0
    | some c => c.rc = rootRefs env p + heapRefs h nextId p + countPtr W p ∧ c.rc > 0

/-- Exact Perceus reference-counting invariant at quiescent states (`W = []`):
    `rc(p) == rootRefs(p) + heapRefs(p)` for live cells and `0` refs for freed cells. -/
def RcExact (s : State) : Prop :=
  ∀ p, match s.heap p with
    | none => rootRefs s.env p = 0 ∧ heapRefs s.heap s.nextId p = 0
    | some c => c.rc = rootRefs s.env p + heapRefs s.heap s.nextId p ∧ c.rc > 0

/-- Full well-formedness of a Beyond-Perceus machine state. -/
structure WellFormed (s : State) : Prop where
  bounded : HeapBounded s.heap s.nextId
  dag : HeapDAG s.heap
  rcExact : RcExact s

/-- Direct heap edge `q → p`. -/
def HeapEdge (h : Heap) (q p : Nat) : Prop :=
  ∃ c, h q = some c ∧ p ∈ c.children

/-- Reflexive-transitive reachability in the heap. -/
inductive HeapReach (h : Heap) : Nat → Nat → Prop where
  | refl (p : Nat) : HeapReach h p p
  | step {a b c : Nat} : HeapEdge h a b → HeapReach h b c → HeapReach h a c

/-- Non-empty path (1 or more steps) in the heap. -/
inductive HeapReachPlus (h : Heap) : Nat → Nat → Prop where
  | single {a b : Nat} : HeapEdge h a b → HeapReachPlus h a b
  | cons {a b c : Nat} : HeapEdge h a b → HeapReachPlus h b c → HeapReachPlus h a c

/-- Pointer `p` is reachable from some live root variable in `env`. -/
def RootReachable (h : Heap) (env : Env) (p : Nat) : Prop :=
  ∃ x r, envGet env x = some r ∧ HeapReach h r p

/-! ### Basic Helper Lemmas -/

private theorem heapUpdate_eq (h : Heap) (p : Nat) (v : Option Cell) :
    heapUpdate h p v p = v := by
  simp [heapUpdate]

private theorem heapUpdate_ne (h : Heap) (p q : Nat) (v : Option Cell) (hne : q ≠ p) :
    heapUpdate h p v q = h q := by
  simp [heapUpdate, hne]

private theorem envGet_envSet_eq (env : Env) (x : Nat) (v : Option Nat)
    (hx : x < env.length) :
    envGet (envSet env x v) x = v := by
  induction env generalizing x with
  | nil => simp at hx
  | cons a xs ih =>
    cases x with
    | zero => simp [envSet, envGet]
    | succ n =>
      simp only [List.length_cons] at hx
      exact ih n (by omega)

private theorem envGet_envSet_ne (env : Env) (x y : Nat) (v : Option Nat)
    (hne : y ≠ x) :
    envGet (envSet env x v) y = envGet env y := by
  induction env generalizing x y with
  | nil => simp [envSet, envGet]
  | cons a xs ih =>
    cases x with
    | zero =>
      cases y with
      | zero => exact absurd rfl hne
      | succ m => simp [envSet, envGet]
    | succ n =>
      cases y with
      | zero => simp [envSet, envGet]
      | succ m => exact ih n m (by omega)

private theorem rootRefs_envSet (env : Env) (x : Nat) (v : Option Nat) (p : Nat)
    (hx : x < env.length) :
    rootRefs (envSet env x v) p + optEq (envGet env x) p =
    rootRefs env p + optEq v p := by
  induction env generalizing x with
  | nil => simp at hx
  | cons a xs ih =>
    cases x with
    | zero =>
      simp only [envSet, envGet, rootRefs]
      omega
    | succ n =>
      simp only [List.length_cons] at hx
      have hih := ih n (by omega)
      simp only [envSet, envGet, rootRefs]
      omega

private theorem rootRefs_pos_iff_envGet (env : Env) (p : Nat) :
    rootRefs env p > 0 ↔ ∃ x, envGet env x = some p := by
  induction env with
  | nil =>
    constructor
    · intro h; simp [rootRefs] at h
    · rintro ⟨x, hx⟩; cases x <;> simp [envGet] at hx
  | cons o xs ih =>
    constructor
    · intro h
      simp only [rootRefs, optEq] at h
      by_cases ho : o = some p
      · exact ⟨0, by simp [envGet, ho]⟩
      · simp [ho] at h
        obtain ⟨x, hx⟩ := ih.mp h
        exact ⟨x + 1, by simp [envGet, hx]⟩
    · rintro ⟨x, hx⟩
      cases x with
      | zero =>
        simp only [envGet] at hx
        simp only [rootRefs, optEq, hx, ↓reduceIte]
        omega
      | succ n =>
        simp only [envGet] at hx
        have hpos := ih.mpr ⟨n, hx⟩
        simp only [rootRefs]
        omega

private theorem rootRefs_ge_one_of_envGet (env : Env) (x p : Nat)
    (hx : envGet env x = some p) :
    rootRefs env p ≥ 1 := by
  have := (rootRefs_pos_iff_envGet env p).mpr ⟨x, hx⟩
  omega

private theorem rootRefs_ge_two_of_two_vars (env : Env) (x y p : Nat)
    (hne : x ≠ y) (hx : envGet env x = some p) (hy : envGet env y = some p) :
    rootRefs env p ≥ 2 := by
  induction env generalizing x y with
  | nil => cases x <;> simp [envGet] at hx
  | cons o xs ih =>
    cases x with
    | zero =>
      cases y with
      | zero => exact absurd rfl hne
      | succ m =>
        simp only [envGet] at hx hy
        have hm := rootRefs_ge_one_of_envGet xs m p hy
        simp only [rootRefs, optEq, hx, ↓reduceIte]
        omega
    | succ n =>
      cases y with
      | zero =>
        simp only [envGet] at hx hy
        have hn := rootRefs_ge_one_of_envGet xs n p hx
        simp only [rootRefs, optEq, hy, ↓reduceIte]
        omega
      | succ m =>
        simp only [envGet] at hx hy
        have hnm := ih n m (by omega) hx hy
        simp only [rootRefs]
        omega

private theorem countPtr_append (xs ys : List Nat) (p : Nat) :
    countPtr (xs ++ ys) p = countPtr xs p + countPtr ys p := by
  induction xs with
  | nil => simp [countPtr]
  | cons a as ih =>
    simp only [List.cons_append, countPtr, ih]
    omega

private theorem countPtr_pos_iff_mem (xs : List Nat) (p : Nat) :
    countPtr xs p > 0 ↔ p ∈ xs := by
  induction xs with
  | nil => simp [countPtr]
  | cons a as ih =>
    simp only [countPtr, List.mem_cons]
    by_cases h : a = p
    · subst h; simp only [↓reduceIte, true_or, iff_true]; omega
    · simp [h, Ne.symm h, ih]

private theorem countPtr_eq_zero_of_not_mem (xs : List Nat) (p : Nat)
    (h : p ∉ xs) : countPtr xs p = 0 := by
  have hnot : ¬ (countPtr xs p > 0) := fun hpos => h ((countPtr_pos_iff_mem xs p).mp hpos)
  omega

private theorem heapRefs_update_ge (h : Heap) (n q p : Nat) (v : Option Cell)
    (hq : n ≤ q) :
    heapRefs (heapUpdate h q v) n p = heapRefs h n p := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hne : k ≠ q := by omega
    simp only [heapRefs, cellRefs, heapUpdate, hne, ↓reduceIte]
    rw [ih (by omega)]

private theorem heapRefs_update (h : Heap) (n q p : Nat) (v : Option Cell)
    (hq : q < n) :
    heapRefs (heapUpdate h q v) n p + cellRefs h q p =
    heapRefs h n p + cellRefs (heapUpdate h q v) q p := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hqk : q = k
    · subst hqk
      simp only [heapRefs]
      rw [heapRefs_update_ge h q q p v (Nat.le_refl q)]
      omega
    · have hne : k ≠ q := fun heq => hqk heq.symm
      have hih := ih (by omega)
      simp only [heapRefs]
      have hcell : cellRefs (heapUpdate h q v) k p = cellRefs h k p := by
        simp [cellRefs, heapUpdate, hne]
      rw [hcell]
      omega

private theorem heapRefs_pos_iff (h : Heap) (n p : Nat) :
    heapRefs h n p > 0 ↔ ∃ q, q < n ∧ HeapEdge h q p := by
  induction n with
  | zero =>
    simp only [heapRefs]
    constructor
    · intro h0; omega
    · rintro ⟨q, hq, _⟩; omega
  | succ k ih =>
    simp only [heapRefs]
    constructor
    · intro hpos
      by_cases h1 : heapRefs h k p > 0
      · obtain ⟨q, hqk, hedge⟩ := ih.mp h1
        exact ⟨q, by omega, hedge⟩
      · have h2 : cellRefs h k p > 0 := by omega
        simp only [cellRefs] at h2
        cases hk : h k with
        | none => simp [hk] at h2
        | some c =>
          simp [hk] at h2
          exact ⟨k, by omega, c, hk, (countPtr_pos_iff_mem c.children p).mp h2⟩
    · rintro ⟨q, hq, c, hcq, hmem⟩
      by_cases hqk : q = k
      · subst hqk
        have hcpos : cellRefs h q p > 0 := by
          simp only [cellRefs, hcq]
          exact (countPtr_pos_iff_mem c.children p).mpr hmem
        omega
      · have hih := ih.mpr ⟨q, by omega, c, hcq, hmem⟩
        omega

private theorem rcSum_update_ge (h : Heap) (n q : Nat) (v : Option Cell)
    (hq : n ≤ q) :
    rcSum (heapUpdate h q v) n = rcSum h n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hne : k ≠ q := by omega
    simp only [rcSum, cellRc, heapUpdate, hne, ↓reduceIte]
    rw [ih (by omega)]

private theorem rcSum_update (h : Heap) (n q : Nat) (v : Option Cell)
    (hq : q < n) :
    rcSum (heapUpdate h q v) n + cellRc h q =
    rcSum h n + cellRc (heapUpdate h q v) q := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hqk : q = k
    · subst hqk
      simp only [rcSum]
      rw [rcSum_update_ge h q q v (Nat.le_refl q)]
      omega
    · have hne : k ≠ q := fun heq => hqk heq.symm
      have hih := ih (by omega)
      simp only [rcSum]
      have hcell : cellRc (heapUpdate h q v) k = cellRc h k := by
        simp [cellRc, heapUpdate, hne]
      rw [hcell]
      omega

private theorem cellRc_le_rcSum (h : Heap) (n q : Nat) (hq : q < n) :
    cellRc h q ≤ rcSum h n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hqk : q = k
    · subst hqk; simp only [rcSum]; omega
    · have := ih (by omega); simp only [rcSum]; omega

private theorem heapReach_trans {h : Heap} {a b c : Nat}
    (h1 : HeapReach h a b) (h2 : HeapReach h b c) : HeapReach h a c := by
  induction h1 with
  | refl _ => exact h2
  | step edge _ ih => exact .step edge (ih h2)

private theorem heapReachPlus_lt {h : Heap} (hdag : HeapDAG h) {a b : Nat}
    (hpath : HeapReachPlus h a b) : b < a := by
  induction hpath with
  | single edge =>
    obtain ⟨c, hc, hmem⟩ := edge
    exact hdag _ c _ hc hmem
  | cons edge _ ih =>
    obtain ⟨c, hc, hmem⟩ := edge
    have hlt := hdag _ c _ hc hmem
    omega

private theorem lt_of_heapBounded_some {h : Heap} {n p : Nat} {c : Cell}
    (hb : HeapBounded h n) (hp : h p = some c) : p < n :=
  Nat.lt_of_not_ge fun hge => by
    have hnone := hb p hge
    rw [hnone] at hp
    cases hp

/-- **Theorem 1a (`dag_implies_acyclic`)**: Any heap satisfying the DAG invariant
    contains zero reference cycles (no non-empty path from any cell `p` back to `p`). -/
theorem dag_implies_acyclic (h : Heap) (hdag : HeapDAG h) :
    ∀ p, ¬ HeapReachPlus h p p := by
  intro p hcyc
  have hlt := heapReachPlus_lt hdag hcyc
  omega

/-- **Theorem 1b (`wellFormed_live_implies_reachable`)**: In a well-formed
    acyclic value heap with exact Perceus reference counts, every live cell is
    reachable from a live root variable. -/
theorem wellFormed_live_implies_reachable (s : State) (hwf : WellFormed s) :
    ∀ p c, s.heap p = some c → RootReachable s.heap s.env p := by
  -- Strong induction on `k = s.nextId - p`.
  suffices hstrong : ∀ k p c, s.nextId - p ≤ k → s.heap p = some c →
      RootReachable s.heap s.env p by
    intro p c hc
    exact hstrong (s.nextId - p) p c (Nat.le_refl _) hc
  intro k
  induction k with
  | zero =>
    intro p c hle hc
    have hge : s.nextId ≤ p := by omega
    have hnone := hwf.bounded p hge
    rw [hnone] at hc
    cases hc
  | succ k ih =>
    intro p c hle hc
    have hlt : p < s.nextId := lt_of_heapBounded_some hwf.bounded hc
    have hrc := hwf.rcExact p
    rw [hc] at hrc
    obtain ⟨heq, hpos⟩ := hrc
    by_cases hroot : rootRefs s.env p > 0
    · obtain ⟨x, hx⟩ := (rootRefs_pos_iff_envGet s.env p).mp hroot
      exact ⟨x, p, hx, .refl p⟩
    · have hheap : heapRefs s.heap s.nextId p > 0 := by omega
      obtain ⟨q, hqlt, cq, hcq, hmem⟩ := (heapRefs_pos_iff s.heap s.nextId p).mp hheap
      have hpq : p < q := hwf.dag q cq p hcq hmem
      have hreach_q : RootReachable s.heap s.env q :=
        ih q cq (by omega) hcq
      obtain ⟨x, r, hxr, hrq⟩ := hreach_q
      exact ⟨x, r, hxr, heapReach_trans hrq (.step ⟨cq, hcq, hmem⟩ (.refl p))⟩

/-- **Theorem 1c (`wellFormed_no_leaks`)**: Zero cycles + exact Perceus
    reference counting guarantees ZERO memory leaks — every cell unreachable
    from roots is freed (`none`). -/
theorem wellFormed_no_leaks (s : State) (hwf : WellFormed s) :
    ∀ p, ¬ RootReachable s.heap s.env p → s.heap p = none := by
  intro p hunreach
  cases hp : s.heap p with
  | none => rfl
  | some c => exact absurd (wellFormed_live_implies_reachable s hwf p c hp) hunreach

/-- **Theorem 1d (`wellFormed_reachable_implies_live`)**: Every cell reachable
    from a root variable is live with strictly positive reference count (`rc > 0`). -/
theorem wellFormed_reachable_implies_live (s : State) (hwf : WellFormed s) :
    ∀ p, RootReachable s.heap s.env p → ∃ c, s.heap p = some c ∧ c.rc > 0 := by
  rintro p ⟨x, r, hxr, hreach⟩
  have hr_live : ∃ cr, s.heap r = some cr ∧ cr.rc > 0 := by
    have hrc := hwf.rcExact r
    cases hr : s.heap r with
    | none =>
      rw [hr] at hrc
      have hge := rootRefs_ge_one_of_envGet s.env x r hxr
      omega
    | some cr =>
      rw [hr] at hrc
      exact ⟨cr, rfl, hrc.2⟩
  clear hxr
  induction hreach with
  | refl _ => exact hr_live
  | @step a b _ edge _ ih =>
    apply ih
    obtain ⟨ca, hca, hmem⟩ := edge
    have ha_lt := lt_of_heapBounded_some hwf.bounded hca
    have hb_pos : heapRefs s.heap s.nextId b > 0 :=
      (heapRefs_pos_iff s.heap s.nextId b).mpr ⟨a, ha_lt, ca, hca, hmem⟩
    have hrc := hwf.rcExact b
    cases hb : s.heap b with
    | none =>
      rw [hb] at hrc
      omega
    | some cb =>
      rw [hb] at hrc
      exact ⟨cb, rfl, hrc.2⟩

/-! ============================================================================
    Part 2: Perceus Cascading Drop, CoW Update, Zero UAF & Zero Double-Free
    ============================================================================ -/

/-- Increment reference count of a single live cell `p`. -/
def incRcOne (h : Heap) (p : Nat) : Heap :=
  match h p with
  | none => h
  | some c => heapUpdate h p (some { c with rc := c.rc + 1 })

/-- Increment reference counts for each pointer occurrence in `cs`. -/
def incRcList (h : Heap) : List Nat → Heap
  | [] => h
  | p :: ps => incRcList (incRcOne h p) ps

/-- Single Perceus worklist drop step. Returns `none` on double-free / UAF. -/
def dropStep (h : Heap) (W : List Nat) : Option (Heap × List Nat) :=
  match W with
  | [] => some (h, [])
  | p :: rest =>
    match h p with
    | none => none
    | some c =>
      if c.rc ≤ 1 then
        some (heapUpdate h p none, c.children ++ rest)
      else
        some (heapUpdate h p (some { c with rc := c.rc - 1 }), rest)

/-- Run Perceus cascading drop with explicit fuel `fuel`. -/
def dropLoop : Nat → Heap → List Nat → Option (Heap × List Nat)
  | 0, h, W => some (h, W)
  | fuel + 1, h, W =>
    match W with
    | [] => some (h, [])
    | _ =>
      match dropStep h W with
      | none => none
      | some (h', W') => dropLoop fuel h' W'

/-- Resolve a list of variable slots to their bound heap pointers. -/
def resolveVars (env : Env) : List Nat → Option (List Nat)
  | [] => some []
  | v :: vs =>
    match envGet env v, resolveVars env vs with
    | some p, some ps => some (p :: ps)
    | _, _ => none

/-- Read the scalar payload of variable `x`. Returns `none` on unbound or UAF. -/
def readCell (s : State) (x : Nat) : Option Int :=
  match envGet s.env x with
  | none => none
  | some p =>
    match s.heap p with
    | none => none
    | some c => some c.payload

/-- Beyond-Perceus instruction set. -/
inductive Instr where
  | alloc (dst : Nat) (payload : Int) (childVars : List Nat)
  | dup (src dst : Nat)
  | drop (x : Nat)
  | cowSet (x : Nat) (newPayload : Int)
  | readPayload (x : Nat)
  deriving DecidableEq, Repr

/-- Single-step operational semantics of Beyond-Perceus instructions. -/
def step (s : State) (instr : Instr) : Option State :=
  match instr with
  | .alloc dst payload childVars =>
    if dst < s.env.length then
      match envGet s.env dst with
      | some _ => none
      | none =>
        match resolveVars s.env childVars with
        | none => none
        | some cs =>
          let h1 := incRcList s.heap cs
          let h2 := heapUpdate h1 s.nextId (some { rc := 1, payload := payload, children := cs })
          let env' := envSet s.env dst (some s.nextId)
          some { heap := h2, env := env', nextId := s.nextId + 1 }
    else none
  | .dup src dst =>
    if dst < s.env.length then
      match envGet s.env src, envGet s.env dst with
      | some p, none =>
        match s.heap p with
        | none => none
        | some c =>
          let h' := heapUpdate s.heap p (some { c with rc := c.rc + 1 })
          let env' := envSet s.env dst (some p)
          some { heap := h', env := env', nextId := s.nextId }
      | _, _ => none
    else none
  | .drop x =>
    if x < s.env.length then
      match envGet s.env x with
      | none => none
      | some p =>
        let env' := envSet s.env x none
        match dropLoop (rcSum s.heap s.nextId) s.heap [p] with
        | some (h', []) => some { heap := h', env := env', nextId := s.nextId }
        | _ => none
    else none
  | .cowSet x newPayload =>
    if x < s.env.length then
      match envGet s.env x with
      | none => none
      | some p =>
        match s.heap p with
        | none => none
        | some c =>
          if c.rc == 1 then
            let h' := heapUpdate s.heap p (some { c with payload := newPayload })
            some { heap := h', env := s.env, nextId := s.nextId }
          else
            let h1 := incRcList s.heap c.children
            let h2 := match h1 p with
              | none => h1
              | some cp => heapUpdate h1 p (some { cp with rc := cp.rc - 1 })
            let h3 := heapUpdate h2 s.nextId
              (some { rc := 1, payload := newPayload, children := c.children })
            let env' := envSet s.env x (some s.nextId)
            some { heap := h3, env := env', nextId := s.nextId + 1 }
    else none
  | .readPayload x =>
    match readCell s x with
    | none => none
    | some _ => some s

/-- Multi-step execution of a program (instruction list). -/
def exec : State → List Instr → Option State
  | s, [] => some s
  | s, instr :: rest =>
    match step s instr with
    | none => none
    | some s' => exec s' rest

/-! ### Helper Lemmas for `incRcList` & `resolveVars` -/

private theorem incRcOne_spec (h : Heap) (p q : Nat) :
    match h q with
    | none => incRcOne h p q = none
    | some c => incRcOne h p q = some { c with rc := c.rc + (if p = q then 1 else 0) } := by
  unfold incRcOne
  by_cases hpq : p = q
  · subst hpq
    cases hp : h p with
    | none => simp [hp]
    | some c => simp [heapUpdate]
  · have hqp : q ≠ p := fun heq => hpq heq.symm
    cases hp : h p with
    | none =>
      cases hq : h q with
      | none => simp [hq]
      | some c => simp [hq, hpq]
    | some cp =>
      cases hq : h q with
      | none => simp [heapUpdate, hqp, hq]
      | some c => simp [heapUpdate, hqp, hq, hpq]

private theorem incRcList_spec (h : Heap) (cs : List Nat) (q : Nat) :
    match h q with
    | none => incRcList h cs q = none
    | some c => incRcList h cs q = some { c with rc := c.rc + countPtr cs q } := by
  induction cs generalizing h with
  | nil =>
    cases hq : h q with
    | none => simp [incRcList, hq]
    | some c => simp [incRcList, countPtr, hq]
  | cons p ps ih =>
    simp only [incRcList, countPtr]
    have hone := incRcOne_spec h p q
    have hih := ih (incRcOne h p)
    cases hq : h q with
    | none =>
      rw [hq] at hone
      rw [hone] at hih
      exact hih
    | some c =>
      rw [hq] at hone
      rw [hone] at hih
      simp only at hih
      rw [hih]
      congr 1
      cases c
      simp only [Cell.mk.injEq, and_true]
      omega

private theorem incRcList_heapRefs (h : Heap) (cs : List Nat) (n p : Nat) :
    heapRefs (incRcList h cs) n p = heapRefs h n p := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [heapRefs, ih]
    congr 1
    simp only [cellRefs]
    have hspec := incRcList_spec h cs k
    cases hk : h k with
    | none => rw [hk] at hspec; rw [hspec]
    | some c => rw [hk] at hspec; rw [hspec]

private theorem incRcList_bounded (h : Heap) (cs : List Nat) (n : Nat)
    (hb : HeapBounded h n) : HeapBounded (incRcList h cs) n := by
  intro q hq
  have hnone := hb q hq
  have hspec := incRcList_spec h cs q
  rw [hnone] at hspec
  exact hspec

private theorem incRcList_dag (h : Heap) (cs : List Nat) (hdag : HeapDAG h) :
    HeapDAG (incRcList h cs) := by
  intro q c' ch hq hmem
  have hspec := incRcList_spec h cs q
  cases hqo : h q with
  | none =>
    rw [hqo] at hspec
    rw [hspec] at hq
    cases hq
  | some c =>
    rw [hqo] at hspec
    rw [hspec] at hq
    cases hq
    exact hdag q c ch hqo hmem

private theorem resolveVars_mem (env : Env) (vs cs : List Nat)
    (hres : resolveVars env vs = some cs) :
    ∀ c, c ∈ cs → ∃ v, envGet env v = some c := by
  induction vs generalizing cs with
  | nil =>
    simp only [resolveVars, Option.some.injEq] at hres
    subst hres
    intro c hc; cases hc
  | cons v vs ih =>
    simp only [resolveVars] at hres
    cases hv : envGet env v with
    | none => simp [hv] at hres
    | some p =>
      cases hvs : resolveVars env vs with
      | none => simp [hv, hvs] at hres
      | some ps =>
        simp only [hv, hvs, Option.some.injEq] at hres
        subst hres
        intro c hc
        cases hc with
        | head => exact ⟨v, hv⟩
        | tail _ htail => exact ih ps hvs c htail

/-! ### Cascading Drop Soundness, Zero UAF & Zero Double-Free -/

/-- Surviving cells across a heap transition keep identical payload and children. -/
def PreservesSurviving (h h' : Heap) : Prop :=
  ∀ q c', h' q = some c' → ∃ c, h q = some c ∧ c'.payload = c.payload ∧ c'.children = c.children

private theorem preservesSurviving_refl (h : Heap) : PreservesSurviving h h := by
  intro q c' hq
  exact ⟨c', hq, rfl, rfl⟩

private theorem preservesSurviving_trans {h1 h2 h3 : Heap}
    (h12 : PreservesSurviving h1 h2) (h23 : PreservesSurviving h2 h3) :
    PreservesSurviving h1 h3 := by
  intro q c3 hq3
  obtain ⟨c2, hq2, hp2, hc2⟩ := h23 q c3 hq3
  obtain ⟨c1, hq1, hp1, hc1⟩ := h12 q c2 hq2
  exact ⟨c1, hq1, hp2.trans hp1, hc2.trans hc1⟩

/-- **Theorem 2a (`dropStep_safe_and_preserves`)**: On any non-empty worklist
    satisfying `HeapBounded`, `HeapDAG`, and `RcWithWorklist`, `dropStep` NEVER
    fails (zero double-free / zero UAF), preserves all invariants, strictly
    decreases `rcSum` by 1, and leaves surviving cell payloads/children intact. -/
theorem dropStep_safe_and_preserves (h : Heap) (n : Nat) (env : Env)
    (p : Nat) (rest : List Nat)
    (hb : HeapBounded h n) (hdag : HeapDAG h)
    (hrc : RcWithWorklist h n env (p :: rest)) :
    ∃ h' W',
      dropStep h (p :: rest) = some (h', W') ∧
      HeapBounded h' n ∧
      HeapDAG h' ∧
      RcWithWorklist h' n env W' ∧
      rcSum h' n + 1 = rcSum h n ∧
      PreservesSurviving h h' := by
  have hrc_p := hrc p
  cases hp : h p with
  | none =>
    rw [hp] at hrc_p
    have hcnt : countPtr (p :: rest) p ≥ 1 := by simp [countPtr]
    omega
  | some c =>
    rw [hp] at hrc_p
    obtain ⟨hc_eq, hc_pos⟩ := hrc_p
    have hp_lt : p < n := lt_of_heapBounded_some hb hp
    by_cases hle1 : c.rc ≤ 1
    · -- Free cell `p` and push `c.children` onto worklist.
      have hrc1 : c.rc = 1 := by omega
      have hcnt_p : countPtr (p :: rest) p = 1 + countPtr rest p := by simp [countPtr]
      have hroot0 : rootRefs env p = 0 := by omega
      have hheap0 : heapRefs h n p = 0 := by omega
      have hrest0 : countPtr rest p = 0 := by omega
      have hp_not_child : p ∉ c.children := by
        intro hmem
        have := hdag p c p hp hmem
        omega
      have hchild_p0 : countPtr c.children p = 0 :=
        countPtr_eq_zero_of_not_mem c.children p hp_not_child
      refine ⟨heapUpdate h p none, c.children ++ rest, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [dropStep, hp, hle1]
      · intro q hq
        by_cases hqp : q = p
        · subst hqp; simp [heapUpdate]
        · simp [heapUpdate, hqp, hb q hq]
      · intro q cq ch hq hmem
        by_cases hqp : q = p
        · subst hqp; simp [heapUpdate] at hq
        · simp [heapUpdate, hqp] at hq
          exact hdag q cq ch hq hmem
      · intro q
        have hrefs_eq := heapRefs_update h n p q none hp_lt
        simp only [cellRefs, hp, heapUpdate, ↓reduceIte] at hrefs_eq
        by_cases hqp : q = p
        · subst hqp
          simp only [heapUpdate, ↓reduceIte]
          refine ⟨hroot0, ?_, ?_⟩
          · omega
          · rw [countPtr_append, hchild_p0, hrest0]
        · have hrc_q := hrc q
          simp only [heapUpdate, hqp, ↓reduceIte]
          have hcnt_q : countPtr (p :: rest) q = countPtr rest q := by
            simp [countPtr, Ne.symm hqp]
          rw [countPtr_append]
          cases hq : h q with
          | none =>
            rw [hq] at hrc_q
            have hcq0 : countPtr c.children q = 0 := by omega
            refine ⟨hrc_q.1, ?_, ?_⟩
            · omega
            · omega
          | some cq =>
            rw [hq] at hrc_q
            refine ⟨?_, hrc_q.2⟩
            omega
      · have hsum := rcSum_update h n p none hp_lt
        simp only [cellRc, hp, heapUpdate, ↓reduceIte] at hsum
        omega
      · intro q cq hq
        by_cases hqp : q = p
        · subst hqp; simp [heapUpdate] at hq
        · simp [heapUpdate, hqp] at hq
          exact ⟨cq, hq, rfl, rfl⟩
    · -- Decrement `c.rc` in place (`c.rc > 1`).
      let c' : Cell := { c with rc := c.rc - 1 }
      refine ⟨heapUpdate h p (some c'), rest, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [dropStep, hp, hle1, c']
      · intro q hq
        have hqp : q ≠ p := by omega
        simp [heapUpdate, hqp, hb q hq]
      · intro q cq ch hq hmem
        by_cases hqp : q = p
        · subst hqp
          simp only [heapUpdate, ↓reduceIte, Option.some.injEq] at hq
          subst hq
          exact hdag q c ch hp hmem
        · simp [heapUpdate, hqp] at hq
          exact hdag q cq ch hq hmem
      · intro q
        have hrefs_eq := heapRefs_update h n p q (some c') hp_lt
        simp only [cellRefs, hp, heapUpdate, ↓reduceIte] at hrefs_eq
        have hrefs_same : heapRefs (heapUpdate h p (some c')) n q = heapRefs h n q := by
          change heapRefs (heapUpdate h p (some c')) n q + countPtr c.children q =
            heapRefs h n q + countPtr c.children q at hrefs_eq
          omega
        by_cases hqp : q = p
        · subst hqp
          simp only [heapUpdate, ↓reduceIte, c']
          have hcnt_p : countPtr (q :: rest) q = 1 + countPtr rest q := by simp [countPtr]
          rw [hrefs_same]
          constructor <;> omega
        · have hrc_q := hrc q
          simp only [heapUpdate, hqp, ↓reduceIte]
          have hcnt_q : countPtr (p :: rest) q = countPtr rest q := by
            simp [countPtr, Ne.symm hqp]
          rw [hrefs_same]
          cases hq : h q with
          | none =>
            rw [hq] at hrc_q
            exact ⟨hrc_q.1, hrc_q.2.1, by omega⟩
          | some cq =>
            rw [hq] at hrc_q
            exact ⟨by omega, hrc_q.2⟩
      · have hsum := rcSum_update h n p (some c') hp_lt
        simp only [cellRc, hp, heapUpdate, ↓reduceIte] at hsum
        change rcSum (heapUpdate h p (some c')) n + c.rc = rcSum h n + (c.rc - 1) at hsum
        omega
      · intro q cq hq
        by_cases hqp : q = p
        · subst hqp
          simp only [heapUpdate, ↓reduceIte, Option.some.injEq] at hq
          subst hq
          exact ⟨c, hp, rfl, rfl⟩
        · simp [heapUpdate, hqp] at hq
          exact ⟨cq, hq, rfl, rfl⟩

/-- **Theorem 2b (`dropLoop_complete_and_safe`)**: Running `dropLoop` with fuel
    `≥ rcSum h n` always succeeds, drains the entire worklist `W` to `[]`,
    preserves `HeapBounded`, `HeapDAG`, and `RcExact`, and leaves surviving cell
    payloads/children untouched. -/
theorem dropLoop_complete_and_safe (fuel : Nat) :
    ∀ (h : Heap) (n : Nat) (env : Env) (W : List Nat),
      HeapBounded h n →
      HeapDAG h →
      RcWithWorklist h n env W →
      rcSum h n ≤ fuel →
      ∃ h',
        dropLoop fuel h W = some (h', []) ∧
        WellFormed { heap := h', env := env, nextId := n } ∧
        PreservesSurviving h h' := by
  induction fuel with
  | zero =>
    intro h n env W hb hdag hrc hle
    cases W with
    | nil =>
      refine ⟨h, rfl, ⟨hb, hdag, ?_⟩, preservesSurviving_refl h⟩
      intro p
      have hp := hrc p
      simp only
      cases hq : h p with
      | none => rw [hq] at hp; exact ⟨hp.1, hp.2.1⟩
      | some c =>
        rw [hq] at hp
        simp only [countPtr, Nat.add_zero] at hp
        exact hp
    | cons p rest =>
      -- Contradiction: `p` must be live with `c.rc ≥ 1`, so `rcSum h n ≥ 1 > 0`.
      have hrc_p := hrc p
      cases hp : h p with
      | none =>
        rw [hp] at hrc_p
        have : countPtr (p :: rest) p ≥ 1 := by simp [countPtr]
        omega
      | some c =>
        rw [hp] at hrc_p
        have hp_lt : p < n := lt_of_heapBounded_some hb hp
        have hle_sum := cellRc_le_rcSum h n p hp_lt
        simp only [cellRc, hp] at hle_sum
        omega
  | succ f ih =>
    intro h n env W hb hdag hrc hle
    cases W with
    | nil =>
      refine ⟨h, rfl, ⟨hb, hdag, ?_⟩, preservesSurviving_refl h⟩
      intro p
      have hp := hrc p
      simp only
      cases hq : h p with
      | none => rw [hq] at hp; exact ⟨hp.1, hp.2.1⟩
      | some c =>
        rw [hq] at hp
        simp only [countPtr, Nat.add_zero] at hp
        exact hp
    | cons p rest =>
      obtain ⟨h1, W1, hstep, hb1, hdag1, hrc1, hsum1, hsurv1⟩ :=
        dropStep_safe_and_preserves h n env p rest hb hdag hrc
      obtain ⟨h2, hloop, hwf2, hsurv2⟩ :=
        ih h1 n env W1 hb1 hdag1 hrc1 (by omega)
      refine ⟨h2, ?_, hwf2, preservesSurviving_trans hsurv1 hsurv2⟩
      simp only [dropLoop, hstep, hloop]

/-- **Theorem 2c (`zero_use_after_free_read`)**: In any well-formed state,
    reading any bound variable `x` ALWAYS hits a live cell with `rc > 0`
    (zero use-after-free). -/
theorem zero_use_after_free_read (s : State) (hwf : WellFormed s) (x p : Nat)
    (hx : envGet s.env x = some p) :
    ∃ c, s.heap p = some c ∧ c.rc > 0 ∧ readCell s x = some c.payload := by
  have hrc := hwf.rcExact p
  cases hp : s.heap p with
  | none =>
    rw [hp] at hrc
    have hge := rootRefs_ge_one_of_envGet s.env x p hx
    omega
  | some c =>
    rw [hp] at hrc
    exact ⟨c, rfl, hrc.2, by simp [readCell, hx, hp]⟩

/-- **Theorem 2d (`zero_double_free_drop`)**: Dropping any bound variable `x` in
    a well-formed state ALWAYS succeeds without encountering any freed cell
    during cascading deallocation, and every freed cell in the resulting state
    has zero root references and zero heap references (so it can never be
    double-freed). -/
theorem zero_double_free_drop (s : State) (hwf : WellFormed s) (x p : Nat)
    (hx_lt : x < s.env.length) (hx : envGet s.env x = some p) :
    ∃ s',
      step s (.drop x) = some s' ∧
      WellFormed s' ∧
      (∀ q, s'.heap q = none → rootRefs s'.env q = 0 ∧ heapRefs s'.heap s'.nextId q = 0) := by
  let env' := envSet s.env x none
  have hrcW : RcWithWorklist s.heap s.nextId env' [p] := by
    intro q
    have hroot := rootRefs_envSet s.env x none q hx_lt
    simp only [hx, optEq, Option.some.injEq, reduceCtorEq, ↓reduceIte, Nat.add_zero] at hroot
    change rootRefs env' q + (if p = q then 1 else 0) = rootRefs s.env q at hroot
    have hq := hwf.rcExact q
    have hcnt : countPtr [p] q = (if p = q then 1 else 0) := by simp [countPtr]
    cases hsq : s.heap q with
    | none =>
      rw [hsq] at hq
      have hne : p ≠ q := by
        intro heq
        subst heq
        have hge := rootRefs_ge_one_of_envGet s.env x p hx
        omega
      simp only [hne, ↓reduceIte] at hcnt
      have hne' : ¬ (p = q) := hne
      simp only [hne', ↓reduceIte] at hroot
      exact ⟨by omega, hq.2, hcnt⟩
    | some c =>
      rw [hsq] at hq
      simp only at hq
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte] at hcnt hroot
        exact ⟨by rw [hcnt]; omega, hq.2⟩
      · simp only [hpq, ↓reduceIte] at hcnt hroot
        exact ⟨by rw [hcnt]; omega, hq.2⟩
  obtain ⟨h', hloop, hwf', _⟩ :=
    dropLoop_complete_and_safe (rcSum s.heap s.nextId) s.heap s.nextId env' [p]
      hwf.bounded hwf.dag hrcW (Nat.le_refl _)
  refine ⟨{ heap := h', env := env', nextId := s.nextId }, ?_, hwf', ?_⟩
  · simp [step, hx_lt, hx, env', hloop]
  · intro q hnone
    have hq := hwf'.rcExact q
    rw [hnone] at hq
    exact hq

/-- **Theorem 2e (`step_preserves_wellFormed`)**: Every instruction step
    (`alloc`, `dup`, `drop`, `cowSet`, `readPayload`) preserves `WellFormed`
    (HeapBounded + HeapDAG + RcExact). -/
theorem step_preserves_wellFormed (s s' : State) (instr : Instr)
    (hwf : WellFormed s) (hstep : step s instr = some s') :
    WellFormed s' := by
  cases instr with
  | alloc dst payload childVars =>
    simp only [step] at hstep
    split at hstep
    · rename_i hdst_lt
      cases hdst : envGet s.env dst with
      | some _ => simp [hdst] at hstep
      | none =>
        cases hres : resolveVars s.env childVars with
        | none => simp [hdst, hres] at hstep
        | some cs =>
          simp only [hdst, hres, Option.some.injEq] at hstep
          subst hstep
          have hcs_live : ∀ c, c ∈ cs → ∃ cell, s.heap c = some cell ∧ c < s.nextId := by
            intro c hc
            obtain ⟨v, hv⟩ := resolveVars_mem s.env childVars cs hres c hc
            obtain ⟨cell, hcell, _, _⟩ := zero_use_after_free_read s hwf v c hv
            have hlt : c < s.nextId := lt_of_heapBounded_some hwf.bounded hcell
            exact ⟨cell, hcell, hlt⟩
          let h1 := incRcList s.heap cs
          let h2 := heapUpdate h1 s.nextId (some { rc := 1, payload := payload, children := cs })
          let env' := envSet s.env dst (some s.nextId)
          refine ⟨?_, ?_, ?_⟩
          · -- HeapBounded
            intro q hq
            dsimp only at hq ⊢
            have hne : q ≠ s.nextId := by omega
            simp only [heapUpdate, hne, ↓reduceIte]
            exact incRcList_bounded s.heap cs s.nextId hwf.bounded q (by omega)
          · -- HeapDAG
            intro q c ch hq hmem
            dsimp only at hq
            by_cases hqn : q = s.nextId
            · subst hqn
              simp only [heapUpdate, ↓reduceIte, Option.some.injEq] at hq
              subst hq
              obtain ⟨_, _, hlt⟩ := hcs_live ch hmem; exact hlt
            · simp only [heapUpdate, hqn, ↓reduceIte] at hq
              exact incRcList_dag s.heap cs hwf.dag q c ch hq hmem
          · -- RcExact
            intro q
            dsimp only
            have hroot := rootRefs_envSet s.env dst (some s.nextId) q hdst_lt
            simp only [hdst, optEq, Option.some.injEq, reduceCtorEq, ↓reduceIte, Nat.add_zero] at hroot
            change rootRefs env' q = rootRefs s.env q + (if s.nextId = q then 1 else 0) at hroot
            have hrefs_n : heapRefs h2 s.nextId q = heapRefs s.heap s.nextId q := by
              have hge := heapRefs_update_ge h1 s.nextId s.nextId q
                (some { rc := 1, payload := payload, children := cs }) (Nat.le_refl _)
              rw [hge]
              exact incRcList_heapRefs s.heap cs s.nextId q
            have hrefs_succ : heapRefs h2 (s.nextId + 1) q =
                heapRefs s.heap s.nextId q + countPtr cs q := by
              simp only [heapRefs, hrefs_n, cellRefs, h2, heapUpdate, ↓reduceIte]
            by_cases hqn : q = s.nextId
            · subst hqn
              simp only [heapUpdate, ↓reduceIte]
              have hsn : s.heap s.nextId = none := hwf.bounded s.nextId (Nat.le_refl _)
              have hrc_n := hwf.rcExact s.nextId
              rw [hsn] at hrc_n
              simp only at hrc_n
              have hnot_mem : s.nextId ∉ cs := by
                intro hmem
                obtain ⟨_, _, hlt⟩ := hcs_live s.nextId hmem; omega
              have hcnt0 := countPtr_eq_zero_of_not_mem cs s.nextId hnot_mem
              simp only [↓reduceIte] at hroot
              change 1 = rootRefs env' s.nextId + heapRefs h2 (s.nextId + 1) s.nextId ∧ 1 > 0
              rw [hrefs_succ, hcnt0]
              constructor <;> omega
            · have hne : s.nextId ≠ q := fun heq => hqn heq.symm
              simp only [hne, ↓reduceIte, Nat.add_zero] at hroot
              have hspec := incRcList_spec s.heap cs q
              have hrc_q := hwf.rcExact q
              simp only [heapUpdate, hqn, ↓reduceIte]
              cases hqo : s.heap q with
              | none =>
                rw [hqo] at hspec hrc_q
                simp only at hrc_q
                rw [hspec]
                have hnot_mem : q ∉ cs := by
                  intro hmem
                  obtain ⟨cell, hcell, _⟩ := hcs_live q hmem
                  rw [hqo] at hcell
                  cases hcell
                have hcnt0 := countPtr_eq_zero_of_not_mem cs q hnot_mem
                change rootRefs env' q = 0 ∧ heapRefs h2 (s.nextId + 1) q = 0
                rw [hrefs_succ, hcnt0]
                constructor <;> omega
              | some c =>
                rw [hqo] at hspec hrc_q
                simp only at hrc_q
                rw [hspec]
                change c.rc + countPtr cs q = rootRefs env' q + heapRefs h2 (s.nextId + 1) q ∧
                  c.rc + countPtr cs q > 0
                rw [hrefs_succ]
                constructor <;> omega
    · simp at hstep
  | dup src dst =>
    simp only [step] at hstep
    split at hstep
    · rename_i hdst_lt
      cases hsrc : envGet s.env src with
      | none => simp [hsrc] at hstep
      | some p =>
        cases hdst : envGet s.env dst with
        | some _ => simp [hsrc, hdst] at hstep
        | none =>
          cases hp : s.heap p with
          | none => simp [hsrc, hdst, hp] at hstep
          | some c =>
            simp only [hsrc, hdst, hp, Option.some.injEq] at hstep
            subst hstep
            have hp_lt : p < s.nextId := lt_of_heapBounded_some hwf.bounded hp
            let c' : Cell := { c with rc := c.rc + 1 }
            let h' := heapUpdate s.heap p (some c')
            let env' := envSet s.env dst (some p)
            refine ⟨?_, ?_, ?_⟩
            · intro q hq
              dsimp only at hq ⊢
              have hne : q ≠ p := by omega
              simp [heapUpdate, hne, hwf.bounded q hq]
            · intro q cq ch hq hmem
              dsimp only at hq
              by_cases hqp : q = p
              · subst hqp
                simp only [heapUpdate, ↓reduceIte, Option.some.injEq] at hq
                subst hq
                exact hwf.dag q c ch hp hmem
              · simp [heapUpdate, hqp] at hq
                exact hwf.dag q cq ch hq hmem
            · intro q
              dsimp only
              have hroot := rootRefs_envSet s.env dst (some p) q hdst_lt
              simp only [hdst, optEq, Option.some.injEq, reduceCtorEq, ↓reduceIte, Nat.add_zero] at hroot
              change rootRefs env' q = rootRefs s.env q + (if p = q then 1 else 0) at hroot
              have hrefs_eq := heapRefs_update s.heap s.nextId p q (some c') hp_lt
              simp only [cellRefs, hp, heapUpdate, ↓reduceIte] at hrefs_eq
              have hrefs_same : heapRefs h' s.nextId q = heapRefs s.heap s.nextId q := by
                change heapRefs (heapUpdate s.heap p (some c')) s.nextId q + countPtr c.children q =
                  heapRefs s.heap s.nextId q + countPtr c.children q at hrefs_eq
                change heapRefs (heapUpdate s.heap p (some c')) s.nextId q = _
                omega
              have hrc_q := hwf.rcExact q
              by_cases hqp : q = p
              · subst hqp
                simp only [↓reduceIte] at hroot
                simp only [heapUpdate, ↓reduceIte]
                rw [hp] at hrc_q
                simp only at hrc_q
                change c.rc + 1 = rootRefs env' q + heapRefs h' s.nextId q ∧ c.rc + 1 > 0
                rw [hrefs_same]
                constructor <;> omega
              · have hne : p ≠ q := fun heq => hqp heq.symm
                simp only [hne, ↓reduceIte, Nat.add_zero] at hroot
                simp only [heapUpdate, hqp, ↓reduceIte]
                cases hqo : s.heap q with
                | none =>
                  rw [hqo] at hrc_q
                  simp only at hrc_q
                  change rootRefs env' q = 0 ∧ heapRefs h' s.nextId q = 0
                  rw [hrefs_same]
                  exact ⟨by omega, hrc_q.2⟩
                | some cq =>
                  rw [hqo] at hrc_q
                  simp only at hrc_q
                  change cq.rc = rootRefs env' q + heapRefs h' s.nextId q ∧ cq.rc > 0
                  rw [hrefs_same]
                  exact ⟨by omega, hrc_q.2⟩
    · simp at hstep
  | drop x =>
    simp only [step] at hstep
    split at hstep
    · rename_i hx_lt
      cases hx : envGet s.env x with
      | none => simp [hx] at hstep
      | some p =>
        obtain ⟨s1, hstep1, hwf1, _⟩ := zero_double_free_drop s hwf x p hx_lt hx
        simp only [step, hx_lt, ↓reduceIte] at hstep1
        rw [hstep1] at hstep
        simp only [Option.some.injEq] at hstep
        subst hstep
        exact hwf1
    · simp at hstep
  | cowSet x newPayload =>
    simp only [step] at hstep
    split at hstep
    · rename_i hx_lt
      cases hx : envGet s.env x with
      | none => simp [hx] at hstep
      | some p =>
        cases hp : s.heap p with
        | none => simp [hx, hp] at hstep
        | some c =>
          have hp_lt : p < s.nextId := lt_of_heapBounded_some hwf.bounded hp
          by_cases hrc1 : c.rc = 1
          · -- Unique ownership (rc == 1): in-place mutation.
            simp only [hx, hp, hrc1, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hstep
            subst hstep
            let c' : Cell := { rc := 1, payload := newPayload, children := c.children }
            let h' := heapUpdate s.heap p (some c')
            refine ⟨?_, ?_, ?_⟩
            · intro q hq
              dsimp only at hq ⊢
              have hne : q ≠ p := by omega
              simp [heapUpdate, hne, hwf.bounded q hq]
            · intro q cq ch hq hmem
              dsimp only at hq
              by_cases hqp : q = p
              · subst hqp
                simp only [heapUpdate, ↓reduceIte, Option.some.injEq] at hq
                subst hq
                exact hwf.dag q c ch hp hmem
              · simp [heapUpdate, hqp] at hq
                exact hwf.dag q cq ch hq hmem
            · intro q
              dsimp only
              have hrefs_eq := heapRefs_update s.heap s.nextId p q (some c') hp_lt
              simp only [cellRefs, hp, heapUpdate, ↓reduceIte] at hrefs_eq
              have hrefs_same : heapRefs h' s.nextId q = heapRefs s.heap s.nextId q := by
                change heapRefs h' s.nextId q + countPtr c.children q =
                  heapRefs s.heap s.nextId q + countPtr c.children q at hrefs_eq
                omega
              have hrc_q := hwf.rcExact q
              by_cases hqp : q = p
              · subst hqp
                simp only [heapUpdate, ↓reduceIte]
                rw [hp] at hrc_q
                simp only at hrc_q
                rw [hrc1] at hrc_q
                change 1 = rootRefs s.env q + heapRefs h' s.nextId q ∧ 1 > 0
                rw [hrefs_same]
                exact hrc_q
              · simp only [heapUpdate, hqp, ↓reduceIte]
                cases hqo : s.heap q with
                | none =>
                  rw [hqo] at hrc_q
                  simp only at hrc_q
                  dsimp only
                  change rootRefs s.env q = 0 ∧ heapRefs h' s.nextId q = 0
                  rw [hrefs_same]
                  exact hrc_q
                | some cq =>
                  rw [hqo] at hrc_q
                  simp only at hrc_q
                  dsimp only
                  change cq.rc = rootRefs s.env q + heapRefs h' s.nextId q ∧ cq.rc > 0
                  rw [hrefs_same]
                  exact hrc_q
          · -- Shared ownership (rc > 1): CoW clone into `s.nextId`.
            have hbeq : (c.rc == 1) = false := beq_false_of_ne hrc1
            simp only [hx, hp, hbeq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
            subst hstep
            have hrc_p := hwf.rcExact p
            rw [hp] at hrc_p
            simp only at hrc_p
            have hp_not_child : p ∉ c.children := by
              intro hmem
              have := hwf.dag p c p hp hmem
              omega
            have hcnt_p0 := countPtr_eq_zero_of_not_mem c.children p hp_not_child
            have hh1_p : incRcList s.heap c.children p = some c := by
              have hspec := incRcList_spec s.heap c.children p
              rw [hp, hcnt_p0] at hspec
              simp only [Nat.add_zero] at hspec
              exact hspec
            let h1 := incRcList s.heap c.children
            let c_dec : Cell := { c with rc := c.rc - 1 }
            let h2 := heapUpdate h1 p (some c_dec)
            let h3 := heapUpdate h2 s.nextId
              (some { rc := 1, payload := newPayload, children := c.children })
            let env' := envSet s.env x (some s.nextId)
            have hh2_eq : (match h1 p with
              | none => h1
              | some cp => heapUpdate h1 p (some { cp with rc := cp.rc - 1 })) = h2 := by
              change (match incRcList s.heap c.children p with
                | none => h1
                | some cp => heapUpdate h1 p (some { cp with rc := cp.rc - 1 })) = h2
              rw [hh1_p]
            have hch_live : ∀ ch, ch ∈ c.children → ∃ cell, s.heap ch = some cell ∧ ch < s.nextId := by
              intro ch hmem
              have hlt : ch < p := hwf.dag p c ch hp hmem
              have hpos : heapRefs s.heap s.nextId ch > 0 :=
                (heapRefs_pos_iff s.heap s.nextId ch).mpr ⟨p, hp_lt, c, hp, hmem⟩
              have hrc_ch := hwf.rcExact ch
              cases hch : s.heap ch with
              | none => rw [hch] at hrc_ch; omega
              | some cell => exact ⟨cell, rfl, by omega⟩
            -- Prove WellFormed for the CoW-cloned state using hh2_eq
            suffices hwf3 : WellFormed { heap := h3, env := env', nextId := s.nextId + 1 } by
              simpa only [h1, h2, h3, env', hh2_eq] using hwf3
            refine ⟨?_, ?_, ?_⟩
            · -- HeapBounded
              intro q hq
              dsimp only at hq ⊢
              have hqn : q ≠ s.nextId := by omega
              have hqp : q ≠ p := by omega
              simp only [h3, h2, heapUpdate, hqn, hqp, ↓reduceIte]
              exact incRcList_bounded s.heap c.children s.nextId hwf.bounded q (by omega)
            · -- HeapDAG
              intro q cq ch hq hmem
              dsimp only at hq
              by_cases hqn : q = s.nextId
              · subst hqn
                simp only [h3, heapUpdate, ↓reduceIte, Option.some.injEq] at hq
                subst hq
                obtain ⟨_, _, hlt⟩ := hch_live ch hmem; exact hlt
              · simp only [h3, heapUpdate, hqn, ↓reduceIte] at hq
                by_cases hqp : q = p
                · subst hqp
                  simp only [h2, heapUpdate, ↓reduceIte, Option.some.injEq] at hq
                  subst hq
                  exact hwf.dag q c ch hp hmem
                · simp only [h2, heapUpdate, hqp, ↓reduceIte] at hq
                  exact incRcList_dag s.heap c.children hwf.dag q cq ch hq hmem
            · -- RcExact
              intro q
              dsimp only
              have hroot := rootRefs_envSet s.env x (some s.nextId) q hx_lt
              simp only [hx, optEq, Option.some.injEq] at hroot
              change rootRefs env' q + (if p = q then 1 else 0) =
                rootRefs s.env q + (if s.nextId = q then 1 else 0) at hroot
              have hrefs_h2 : heapRefs h2 s.nextId q = heapRefs s.heap s.nextId q := by
                have hupd := heapRefs_update h1 s.nextId p q (some c_dec) hp_lt
                have hh1_p' : h1 p = some c := hh1_p
                simp only [cellRefs, hh1_p', heapUpdate, ↓reduceIte] at hupd
                have hh1_refs := incRcList_heapRefs s.heap c.children s.nextId q
                change heapRefs h2 s.nextId q + countPtr c.children q =
                  heapRefs h1 s.nextId q + countPtr c.children q at hupd
                change heapRefs h1 s.nextId q = heapRefs s.heap s.nextId q at hh1_refs
                omega
              have hrefs_h3 : heapRefs h3 (s.nextId + 1) q =
                  heapRefs s.heap s.nextId q + countPtr c.children q := by
                simp only [heapRefs]
                have hge := heapRefs_update_ge h2 s.nextId s.nextId q
                  (some { rc := 1, payload := newPayload, children := c.children }) (Nat.le_refl _)
                change heapRefs (heapUpdate h2 s.nextId _) s.nextId q + cellRefs h3 s.nextId q = _
                rw [hge, hrefs_h2]
                simp [cellRefs, h3, heapUpdate]
              by_cases hqn : q = s.nextId
              · subst hqn
                have hpn : p ≠ s.nextId := by omega
                simp only [hpn, ↓reduceIte] at hroot
                simp only [h3, heapUpdate, ↓reduceIte]
                have hsn : s.heap s.nextId = none := hwf.bounded s.nextId (Nat.le_refl _)
                have hrc_n := hwf.rcExact s.nextId
                rw [hsn] at hrc_n
                simp only at hrc_n
                have hnot_mem : s.nextId ∉ c.children := by
                  intro hmem
                  obtain ⟨_, _, hlt⟩ := hch_live s.nextId hmem; omega
                have hcnt0 := countPtr_eq_zero_of_not_mem c.children s.nextId hnot_mem
                rw [hrefs_h3, hcnt0]
                constructor <;> omega
              · have hnq : s.nextId ≠ q := fun heq => hqn heq.symm
                simp only [h3, heapUpdate, hqn, ↓reduceIte]
                by_cases hqp : q = p
                · subst hqp
                  simp only [hnq, ↓reduceIte] at hroot
                  simp only [h2, heapUpdate, ↓reduceIte, c_dec]
                  rw [hrefs_h3, hcnt_p0]
                  constructor <;> omega
                · have hpq : p ≠ q := fun heq => hqp heq.symm
                  simp only [hpq, hnq, ↓reduceIte] at hroot
                  simp only [h2, heapUpdate, hqp, ↓reduceIte]
                  have hspec := incRcList_spec s.heap c.children q
                  have hrc_q := hwf.rcExact q
                  cases hqo : s.heap q with
                  | none =>
                    rw [hqo] at hspec hrc_q
                    simp only at hrc_q
                    change h1 q = none at hspec
                    rw [hspec]
                    have hnot_mem : q ∉ c.children := by
                      intro hmem
                      obtain ⟨cell, hcell, _⟩ := hch_live q hmem
                      rw [hqo] at hcell
                      cases hcell
                    have hcnt0 := countPtr_eq_zero_of_not_mem c.children q hnot_mem
                    rw [hrefs_h3, hcnt0]
                    constructor <;> omega
                  | some cq =>
                    rw [hqo] at hspec hrc_q
                    simp only at hrc_q
                    change h1 q = some { cq with rc := cq.rc + countPtr c.children q } at hspec
                    rw [hspec]
                    dsimp only
                    rw [hrefs_h3]
                    constructor <;> omega
    · simp at hstep
  | readPayload x =>
    simp only [step] at hstep
    cases hread : readCell s x with
    | none => simp [hread] at hstep
    | some _ =>
      simp only [hread, Option.some.injEq] at hstep
      subst hstep
      exact hwf

/-- **Theorem 2f (`exec_preserves_wellFormed`)**: Any multi-step execution
    preserves `WellFormed` (zero leaks, zero UAF, zero double-free across every
    intermediate and final state). -/
theorem exec_preserves_wellFormed (s s' : State) (prog : List Instr)
    (hwf : WellFormed s) (hexec : exec s prog = some s') :
    WellFormed s' := by
  induction prog generalizing s with
  | nil =>
    simp only [exec, Option.some.injEq] at hexec
    subst hexec
    exact hwf
  | cons instr rest ih =>
    simp only [exec] at hexec
    cases hstep : step s instr with
    | none => simp [hstep] at hexec
    | some s1 =>
      simp only [hstep] at hexec
      exact ih s1 (step_preserves_wellFormed s s1 instr hwf hstep) hexec

/-! ============================================================================
    Part 3: Value Snapshot & Read-Only Call Immutability
    ============================================================================ -/

/-- Pure semantic value tree observed by dereferencing a heap pointer. -/
inductive SemVal where
  | node (payload : Int) (children : List SemVal)
  | dangling
  deriving Repr

/-- Fuel-bounded recursive value snapshot evaluation. -/
def evalVal (h : Heap) : Nat → Nat → SemVal
  | 0, _ => .dangling
  | fuel + 1, p =>
    match h p with
    | none => .dangling
    | some c => .node c.payload (c.children.map (evalVal h fuel))

/-- Canonical value snapshot of pointer `p` in heap `h`.
    On a DAG heap, `p + 1` fuel is always exact because every child has index `< p`. -/
def valSnapshot (h : Heap) (p : Nat) : SemVal :=
  evalVal h (p + 1) p

private theorem list_map_congr {α β : Type} (xs : List α) (f g : α → β)
    (h : ∀ x, x ∈ xs → f x = g x) : xs.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- **Theorem 3a (`valSnapshot_fuel_irrel`)**: On any DAG heap, `evalVal` is
    exact and fuel-independent for all `fuel ≥ p + 1`. -/
theorem valSnapshot_fuel_irrel (h : Heap) (hdag : HeapDAG h) :
    ∀ p fuel, p + 1 ≤ fuel → evalVal h fuel p = valSnapshot h p := by
  -- Strong induction on `p`.
  suffices hstrong : ∀ k p fuel, p ≤ k → p + 1 ≤ fuel → evalVal h fuel p = evalVal h (p + 1) p by
    intro p fuel hle
    exact hstrong p p fuel (Nat.le_refl p) hle
  intro k
  induction k with
  | zero =>
    intro p fuel hp hle
    have hp0 : p = 0 := by omega
    subst hp0
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [evalVal]
      cases h0 : h 0 with
      | none => rfl
      | some c =>
        dsimp only
        congr 1
        apply list_map_congr
        intro ch hmem
        have := hdag 0 c ch h0 hmem
        omega
  | succ k ih =>
    intro p fuel hp hle
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [evalVal]
      cases h0 : h p with
      | none => rfl
      | some c =>
        dsimp only
        congr 1
        apply list_map_congr
        intro ch hmem
        have hlt : ch < p := hdag p c ch h0 hmem
        have h1 := ih ch f (by omega) (by omega)
        have h2 := ih ch p (by omega) (by omega)
        exact h1.trans h2.symm

/-- **Theorem 3b (`valSnapshot_ne_dangling`)**: In any well-formed state, the
    snapshot of any live pointer `p` is never `.dangling`. -/
theorem valSnapshot_ne_dangling (s : State) (hwf : WellFormed s) (x p : Nat)
    (hx : envGet s.env x = some p) :
    valSnapshot s.heap p ≠ .dangling := by
  obtain ⟨c, hp, _, _⟩ := zero_use_after_free_read s hwf x p hx
  simp [valSnapshot, evalVal, hp]

/-- Core congruence lemma: if two heaps agree on `payload` and `children` for
    every cell reachable from `p`, then `evalVal` produces the exact same
    `SemVal` tree for any fuel. -/
private theorem evalVal_congr_reachable (h h' : Heap) (fuel p : Nat)
    (hagree : ∀ q, HeapReach h p q →
      ∀ c, h q = some c → ∃ c', h' q = some c' ∧ c'.payload = c.payload ∧ c'.children = c.children)
    (hnone : ∀ q, HeapReach h p q → h q = none → h' q = none) :
    evalVal h' fuel p = evalVal h fuel p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ f ih =>
    simp only [evalVal]
    cases hp : h p with
    | none =>
      rw [hnone p (.refl p) hp]
    | some c =>
      obtain ⟨c', hp', hpay, hch⟩ := hagree p (.refl p) c hp
      rw [hp']
      dsimp only
      rw [hpay, hch]
      congr 1
      apply list_map_congr
      intro ch hmem
      apply ih ch
      · intro q hreach cq hcq
        exact hagree q (.step ⟨c, hp, hmem⟩ hreach) cq hcq
      · intro q hreach hqnone
        exact hnone q (.step ⟨c, hp, hmem⟩ hreach) hqnone

/-- Helper: if `HeapReach h p q` and `p < n` on a `HeapBounded`/`HeapDAG` heap,
    then `q < n`. -/
private theorem heapReach_lt_of_lt (h : Heap) (hdag : HeapDAG h) {p q n : Nat}
    (hreach : HeapReach h p q) (hlt : p < n) : q < n := by
  induction hreach with
  | refl _ => exact hlt
  | step edge _ ih =>
    obtain ⟨c, hc, hmem⟩ := edge
    have hlt' := hdag _ c _ hc hmem
    exact ih (by omega)

/-- Helper: if `p` stays live across a surviving-preserving drop transition into a
    well-formed state `hwf'`, then every cell reachable from `p` stays live with
    identical payload and children. -/
private theorem heapReach_survives_drop (h h' : Heap) (n : Nat) (env' : Env)
    (hwf' : WellFormed { heap := h', env := env', nextId := n })
    (hsurv : PreservesSurviving h h') {p q : Nat}
    (hreach : HeapReach h p q) (hp_live : ∃ c', h' p = some c') :
    ∀ c, h q = some c → ∃ c', h' q = some c' ∧ c'.payload = c.payload ∧ c'.children = c.children := by
  induction hreach with
  | refl _ =>
    intro c hc
    obtain ⟨c', hc'⟩ := hp_live
    obtain ⟨c0, hc0, hpay, hch⟩ := hsurv _ c' hc'
    rw [hc] at hc0; cases hc0
    exact ⟨c', hc', hpay, hch⟩
  | @step a b _ edge _ ih =>
    apply ih
    obtain ⟨ca, hca, hmem⟩ := edge
    obtain ⟨ca', hca'⟩ := hp_live
    obtain ⟨ca0, hca0, _, hch_a⟩ := hsurv a ca' hca'
    rw [hca] at hca0; cases hca0
    have ha_lt := lt_of_heapBounded_some hwf'.bounded hca'
    have hmem' : b ∈ ca'.children := hch_a.symm ▸ hmem
    have hb_pos : heapRefs h' n b > 0 :=
      (heapRefs_pos_iff h' n b).mpr ⟨a, ha_lt, ca', hca', hmem'⟩
    have hrc_b := hwf'.rcExact b
    dsimp only at hrc_b
    cases hb : h' b with
    | none => rw [hb] at hrc_b; simp only at hrc_b; omega
    | some cb' => exact ⟨cb', rfl⟩

private theorem heapReach_step_incoming {h : Heap} {a b c : Nat}
    (edge : HeapEdge h a b) (rest : HeapReach h b c) : ∃ prev, HeapEdge h prev c := by
  induction rest generalizing a with
  | refl _ => exact ⟨a, edge⟩
  | step edge2 _ ih => exact ih edge2

/-- Whether instruction `instr` writes to, drops, or mutates variable slot `u`. -/
def targetsVar (instr : Instr) (u : Nat) : Prop :=
  match instr with
  | .alloc dst _ _ => dst = u
  | .dup _ dst => dst = u
  | .drop x => x = u
  | .cowSet x _ => x = u
  | .readPayload _ => False

/-- **Theorem 3c (`step_preserves_unconsumed_snapshot`)**: No single instruction
    not targeting variable `u` can alter `u`'s binding or `valSnapshot`. -/
theorem step_preserves_unconsumed_snapshot (s s' : State) (instr : Instr) (u pu : Nat)
    (hwf : WellFormed s) (hu : envGet s.env u = some pu)
    (hnot : ¬ targetsVar instr u) (hstep : step s instr = some s') :
    envGet s'.env u = some pu ∧ valSnapshot s'.heap pu = valSnapshot s.heap pu := by
  obtain ⟨cpu, hcpu, _, _⟩ := zero_use_after_free_read s hwf u pu hu
  have hpu_lt : pu < s.nextId := lt_of_heapBounded_some hwf.bounded hcpu
  cases instr with
  | alloc dst payload childVars =>
    simp only [targetsVar] at hnot
    simp only [step] at hstep
    split at hstep
    · cases hdst : envGet s.env dst with
      | some _ => simp [hdst] at hstep
      | none =>
        cases hres : resolveVars s.env childVars with
        | none => simp [hdst, hres] at hstep
        | some cs =>
          simp only [hdst, hres, Option.some.injEq] at hstep
          subst hstep
          constructor
          · exact (envGet_envSet_ne s.env dst u (some s.nextId) (Ne.symm hnot)).trans hu
          · apply evalVal_congr_reachable
            · intro q hreach cq hcq
              have hq_lt : q < s.nextId := heapReach_lt_of_lt s.heap hwf.dag hreach hpu_lt
              have hne : q ≠ s.nextId := by omega
              have hspec := incRcList_spec s.heap cs q
              rw [hcq] at hspec
              exact ⟨{ cq with rc := cq.rc + countPtr cs q }, by simp [heapUpdate, hne, hspec], rfl, rfl⟩
            · intro q hreach hqnone
              have hq_lt : q < s.nextId := heapReach_lt_of_lt s.heap hwf.dag hreach hpu_lt
              have hne : q ≠ s.nextId := by omega
              have hspec := incRcList_spec s.heap cs q
              rw [hqnone] at hspec
              simp [heapUpdate, hne, hspec]
    · simp at hstep
  | dup src dst =>
    simp only [targetsVar] at hnot
    simp only [step] at hstep
    split at hstep
    · cases hsrc : envGet s.env src with
      | none => simp [hsrc] at hstep
      | some p =>
        cases hdst : envGet s.env dst with
        | some _ => simp [hsrc, hdst] at hstep
        | none =>
          cases hp : s.heap p with
          | none => simp [hsrc, hdst, hp] at hstep
          | some c =>
            simp only [hsrc, hdst, hp, Option.some.injEq] at hstep
            subst hstep
            constructor
            · exact (envGet_envSet_ne s.env dst u (some p) (Ne.symm hnot)).trans hu
            · apply evalVal_congr_reachable
              · intro q _ cq hcq
                by_cases hqp : q = p
                · subst hqp
                  rw [hp] at hcq
                  cases hcq
                  exact ⟨{ c with rc := c.rc + 1 }, by simp [heapUpdate], rfl, rfl⟩
                · exact ⟨cq, by simp [heapUpdate, hqp, hcq], rfl, rfl⟩
              · intro q _ hqnone
                by_cases hqp : q = p
                · subst hqp; rw [hp] at hqnone; cases hqnone
                · simp [heapUpdate, hqp, hqnone]
    · simp at hstep
  | drop x =>
    simp only [targetsVar] at hnot
    simp only [step] at hstep
    split at hstep
    · rename_i hx_lt
      cases hx : envGet s.env x with
      | none => simp [hx] at hstep
      | some p =>
        let env' := envSet s.env x none
        have hrcW : RcWithWorklist s.heap s.nextId env' [p] := by
          intro q
          have hroot := rootRefs_envSet s.env x none q hx_lt
          simp only [hx, optEq, Option.some.injEq, reduceCtorEq, ↓reduceIte, Nat.add_zero] at hroot
          change rootRefs env' q + (if p = q then 1 else 0) = rootRefs s.env q at hroot
          have hq := hwf.rcExact q
          have hcnt : countPtr [p] q = (if p = q then 1 else 0) := by simp [countPtr]
          cases hsq : s.heap q with
          | none =>
            rw [hsq] at hq
            simp only at hq
            have hne : p ≠ q := by
              intro heq; subst heq
              have := rootRefs_ge_one_of_envGet s.env x p hx
              omega
            simp only [hne, ↓reduceIte] at hcnt hroot
            exact ⟨by omega, hq.2, hcnt⟩
          | some c =>
            rw [hsq] at hq
            simp only at hq
            by_cases hpq : p = q
            · subst hpq
              simp only [↓reduceIte] at hcnt hroot
              exact ⟨by rw [hcnt]; omega, hq.2⟩
            · simp only [hpq, ↓reduceIte] at hcnt hroot
              exact ⟨by rw [hcnt]; omega, hq.2⟩
        obtain ⟨h', hloop, hwf', hsurv⟩ :=
          dropLoop_complete_and_safe (rcSum s.heap s.nextId) s.heap s.nextId env' [p]
            hwf.bounded hwf.dag hrcW (Nat.le_refl _)
        simp only [hx, hloop, Option.some.injEq] at hstep
        subst hstep
        have hu' : envGet env' u = some pu :=
          (envGet_envSet_ne s.env x u none (Ne.symm hnot)).trans hu
        have hpu_surv : ∃ c', h' pu = some c' := by
          obtain ⟨c', hc', _, _⟩ := zero_use_after_free_read { heap := h', env := env', nextId := s.nextId } hwf' u pu hu'
          exact ⟨c', hc'⟩
        have hreach_surv : ∀ q, HeapReach s.heap pu q →
            ∀ c, s.heap q = some c → ∃ c', h' q = some c' ∧ c'.payload = c.payload ∧ c'.children = c.children :=
          fun _ hreach => heapReach_survives_drop s.heap h' s.nextId env' hwf' hsurv hreach hpu_surv
        refine ⟨hu', ?_⟩
        apply evalVal_congr_reachable
        · exact hreach_surv
        · intro q hreach hqnone
          -- Unreachable from `pu` cannot be `none` since `pu` is live and `hwf` has no dangling pointers.
          have hlive := wellFormed_reachable_implies_live s hwf q ⟨u, pu, hu, hreach⟩
          obtain ⟨cq, hcq, _⟩ := hlive
          rw [hqnone] at hcq; cases hcq
    · simp at hstep
  | cowSet x newPayload =>
    simp only [targetsVar] at hnot
    simp only [step] at hstep
    split at hstep
    · cases hx : envGet s.env x with
      | none => simp [hx] at hstep
      | some p =>
        cases hp : s.heap p with
        | none => simp [hx, hp] at hstep
        | some c =>
          by_cases hrc1 : c.rc = 1
          · -- Unique ownership (`rc == 1`): `p` is unreachable from `pu`!
            simp only [hx, hp, hrc1, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hstep
            subst hstep
            have hrc_p := hwf.rcExact p
            rw [hp] at hrc_p
            simp only at hrc_p
            rw [hrc1] at hrc_p
            have hroot_p : rootRefs s.env p ≥ 1 := rootRefs_ge_one_of_envGet s.env x p hx
            have hheap_p0 : heapRefs s.heap s.nextId p = 0 := by omega
            have hpu_ne_p : pu ≠ p := by
              intro heq
              subst heq
              have hge2 := rootRefs_ge_two_of_two_vars s.env x u pu hnot hx hu
              omega
            have hnot_reach_p : ∀ q, HeapReach s.heap pu q → q ≠ p := by
              intro q hreach
              cases hreach with
              | refl _ => exact hpu_ne_p
              | step edge hrest =>
                intro hqp
                obtain ⟨a, ca, hca, hmem⟩ := heapReach_step_incoming edge hrest
                have ha_lt := lt_of_heapBounded_some hwf.bounded hca
                rw [hqp] at hmem
                have hpos : heapRefs s.heap s.nextId p > 0 :=
                  (heapRefs_pos_iff s.heap s.nextId p).mpr ⟨a, ha_lt, ca, hca, hmem⟩
                omega
            refine ⟨hu, ?_⟩
            apply evalVal_congr_reachable
            · intro q hreach cq hcq
              have hqp := hnot_reach_p q hreach
              exact ⟨cq, by simp [heapUpdate, hqp, hcq], rfl, rfl⟩
            · intro q hreach hqnone
              have hqp := hnot_reach_p q hreach
              simp [heapUpdate, hqp, hqnone]
          · -- Shared ownership (`rc > 1`): CoW clone leaves all existing cells' payloads & children intact!
            have hbeq : (c.rc == 1) = false := beq_false_of_ne hrc1
            simp only [hx, hp, hbeq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
            subst hstep
            have hp_not_child : p ∉ c.children := by
              intro hmem
              have := hwf.dag p c p hp hmem
              omega
            have hh1_p : incRcList s.heap c.children p = some c := by
              have hspec := incRcList_spec s.heap c.children p
              rw [hp, countPtr_eq_zero_of_not_mem c.children p hp_not_child] at hspec
              simp only [Nat.add_zero] at hspec
              exact hspec
            constructor
            · exact (envGet_envSet_ne s.env x u (some s.nextId) (Ne.symm hnot)).trans hu
            · apply evalVal_congr_reachable
              · intro q hreach cq hcq
                have hq_lt : q < s.nextId := heapReach_lt_of_lt s.heap hwf.dag hreach hpu_lt
                have hqn : q ≠ s.nextId := by omega
                by_cases hqp : q = p
                · subst hqp
                  rw [hp] at hcq; cases hcq
                  refine ⟨{ c with rc := c.rc - 1 }, ?_, rfl, rfl⟩
                  simp [heapUpdate, hqn, hh1_p]
                · have hspec := incRcList_spec s.heap c.children q
                  rw [hcq] at hspec
                  refine ⟨{ cq with rc := cq.rc + countPtr c.children q }, ?_, rfl, rfl⟩
                  simp [heapUpdate, hqn, hh1_p, hqp, hspec]
              · intro q hreach hqnone
                have hlive := wellFormed_reachable_implies_live s hwf q ⟨u, pu, hu, hreach⟩
                obtain ⟨cq, hcq, _⟩ := hlive
                rw [hqnone] at hcq; cases hcq
    · simp at hstep
  | readPayload x =>
    simp only [step] at hstep
    cases hread : readCell s x with
    | none => simp [hread] at hstep
    | some _ =>
      simp only [hread, Option.some.injEq] at hstep
      subst hstep
      exact ⟨hu, rfl⟩

/-- **Theorem 3d (`exec_preserves_unconsumed_snapshot`)**: Across ANY program
    execution whose instructions do not target unconsumed variable `u`, `u`'s
    `valSnapshot` is NEVER altered. -/
theorem exec_preserves_unconsumed_snapshot (s s' : State) (prog : List Instr) (u pu : Nat)
    (hwf : WellFormed s) (hu : envGet s.env u = some pu)
    (hnot : ∀ instr, instr ∈ prog → ¬ targetsVar instr u)
    (hexec : exec s prog = some s') :
    envGet s'.env u = some pu ∧ valSnapshot s'.heap pu = valSnapshot s.heap pu := by
  induction prog generalizing s with
  | nil =>
    simp only [exec, Option.some.injEq] at hexec
    subst hexec
    exact ⟨hu, rfl⟩
  | cons instr rest ih =>
    simp only [exec] at hexec
    cases hstep : step s instr with
    | none => simp [hstep] at hexec
    | some s1 =>
      simp only [hstep] at hexec
      have hnot_i := hnot instr (List.mem_cons_self ..)
      have ⟨hu1, hsnap1⟩ := step_preserves_unconsumed_snapshot s s1 instr u pu hwf hu hnot_i hstep
      have hwf1 := step_preserves_wellFormed s s1 instr hwf hstep
      have ⟨hu2, hsnap2⟩ := ih s1 hwf1 hu1
        (fun i hi => hnot i (List.mem_cons_of_mem instr hi)) hexec
      exact ⟨hu2, hsnap2.trans hsnap1⟩

/-- Read-only value call: pass `argSrc` (which may be `u` itself or ANY other
    variable `v`) by value (`dup argSrc argDst`), execute ANY callee body `body`
    over callee slots (`≠ u`), and return the resulting state. -/
def callReadOnly (s : State) (argSrc argDst : Nat) (body : List Instr) : Option State :=
  exec s (Instr.dup argSrc argDst :: body)

/-- **Theorem 3e (`readonly_call_immutability`)**:
    The `valSnapshot` of an unconsumed variable `u` is NEVER altered by ANY call
    to ANY function `body` taking ANY value `argSrc` (including a read-only copy
    of `u` itself, or any other variable `v` sharing heap subgraphs with `u`)!
    This guarantee is impossible in mutable-aliasing languages without CoW. -/
theorem readonly_call_immutability (s s' : State) (u pu argSrc argDst : Nat)
    (body : List Instr)
    (hwf : WellFormed s)
    (hu : envGet s.env u = some pu)
    (hargDst : argDst ≠ u)
    (hbody : ∀ instr, instr ∈ body → ¬ targetsVar instr u)
    (hcall : callReadOnly s argSrc argDst body = some s') :
    WellFormed s' ∧
    envGet s'.env u = some pu ∧
    valSnapshot s'.heap pu = valSnapshot s.heap pu := by
  unfold callReadOnly at hcall
  have hwf' := exec_preserves_wellFormed s s' (Instr.dup argSrc argDst :: body) hwf hcall
  have hnot_all : ∀ instr, instr ∈ (Instr.dup argSrc argDst :: body) → ¬ targetsVar instr u := by
    intro instr hmem
    cases hmem with
    | head => exact hargDst
    | tail _ htail => exact hbody instr htail
  have ⟨hu', hsnap'⟩ :=
    exec_preserves_unconsumed_snapshot s s' (Instr.dup argSrc argDst :: body) u pu hwf hu hnot_all hcall
  exact ⟨hwf', hu', hsnap'⟩

/-! ============================================================================
    Part 4: Fail-Closed Negative Controls
    ============================================================================ -/

/-- Concrete cyclic 2-cell heap: cell 0 points to cell 1, cell 1 points to cell 0. -/
def cyclicHeap : Heap
  | 0 => some { rc := 1, payload := 42, children := [1] }
  | 1 => some { rc := 1, payload := 99, children := [0] }
  | _ => none

/-- Concrete cyclic machine state with ZERO root references (`env = []`). -/
def cyclicState : State :=
  { heap := cyclicHeap, env := [], nextId := 2 }

/-- **Negative Control 1 (`neg_cyclic_pointer_leaks_cell`)**:
    Without the `HeapDAG` invariant, a cyclic pointer graph can satisfy exact
    reference counting (`RcExact`: `rc(p) == rootRefs(p) + heapRefs(p)`) with
    ZERO root references (`env = []`), yet cell `0` is unreachable from roots
    and remains leaked (`cyclicHeap 0 ≠ none`). -/
theorem neg_cyclic_pointer_leaks_cell :
    HeapBounded cyclicHeap 2 ∧
    RcExact cyclicState ∧
    ¬ HeapDAG cyclicHeap ∧
    ¬ RootReachable cyclicHeap [] 0 ∧
    cyclicHeap 0 ≠ none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    match q with
    | 0 => omega
    | 1 => omega
    | _ + 2 => rfl
  · intro p
    match p with
    | 0 =>
      simp [cyclicState, cyclicHeap, rootRefs, heapRefs, cellRefs, countPtr]
    | 1 =>
      simp [cyclicState, cyclicHeap, rootRefs, heapRefs, cellRefs, countPtr]
    | n + 2 =>
      simp [cyclicState, cyclicHeap, rootRefs, heapRefs, cellRefs, countPtr]
  · intro hdag
    have hlt := hdag 0 { rc := 1, payload := 42, children := [1] } 1 rfl (List.mem_cons_self ..)
    omega
  · rintro ⟨x, r, hxr, _⟩
    cases x <;> simp [envGet] at hxr
  · simp [cyclicHeap]

/-- Naive in-place mutation WITHOUT the Beyond-Perceus CoW `rc == 1` check. -/
def naiveMutateInPlace (s : State) (x : Nat) (newPayload : Int) : Option State :=
  match envGet s.env x with
  | none => none
  | some p =>
    match s.heap p with
    | none => none
    | some c =>
      some { heap := heapUpdate s.heap p (some { c with payload := newPayload }),
             env := s.env,
             nextId := s.nextId }

/-- Concrete well-formed state where variable `u = 0` and variable `v = 1`
    share cell `0` (`rc = 2`, `payload = 10`). -/
def sharedHeap : Heap
  | 0 => some { rc := 2, payload := 10, children := [] }
  | _ => none

def sharedState : State :=
  { heap := sharedHeap, env := [some 0, some 0], nextId := 1 }

/-- **Negative Control 2 (`neg_mutate_rc2_without_cow_corrupts_snapshot`)**:
    Starting from a `WellFormed` state where `u = 0` and `v = 1` share a cell
    with `rc == 2`, mutating `v = 1` in place WITHOUT the CoW `rc == 1` guard
    silently corrupts the `valSnapshot` of the untouched variable `u = 0`. -/
theorem neg_mutate_rc2_without_cow_corrupts_snapshot :
    WellFormed sharedState ∧
    ∃ s_corrupt,
      naiveMutateInPlace sharedState 1 999 = some s_corrupt ∧
      envGet sharedState.env 0 = some 0 ∧
      envGet s_corrupt.env 0 = some 0 ∧
      valSnapshot s_corrupt.heap 0 ≠ valSnapshot sharedState.heap 0 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro q hq
    match q with
    | 0 => simp [sharedState] at hq
    | _ + 1 => rfl
  · intro q c ch hq hmem
    match q with
    | 0 =>
      simp only [sharedState, sharedHeap, Option.some.injEq] at hq
      subst hq
      cases hmem
    | _ + 1 => simp [sharedState, sharedHeap] at hq
  · intro p
    match p with
    | 0 =>
      simp [sharedState, sharedHeap, rootRefs, optEq, heapRefs, cellRefs, countPtr]
    | n + 1 =>
      simp [sharedState, sharedHeap, rootRefs, optEq, heapRefs, cellRefs, countPtr]
  · refine ⟨{ heap := heapUpdate sharedHeap 0 (some { rc := 2, payload := 999, children := [] }),
              env := [some 0, some 0],
              nextId := 1 }, ?_, rfl, rfl, ?_⟩
    · simp [naiveMutateInPlace, sharedState, sharedHeap, envGet]
    · intro heq
      simp [valSnapshot, evalVal, heapUpdate, sharedState, sharedHeap] at heq

/-! ============================================================================
    Zero-Trust Axiom Verification Guards
    ============================================================================ -/

/--
info: 'ZedVerify.PerceusZeroAliasMemorySound.dag_implies_acyclic' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusZeroAliasMemorySound.dag_implies_acyclic

/--
info: 'ZedVerify.PerceusZeroAliasMemorySound.wellFormed_live_implies_reachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusZeroAliasMemorySound.wellFormed_live_implies_reachable

/--
info: 'ZedVerify.PerceusZeroAliasMemorySound.wellFormed_no_leaks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusZeroAliasMemorySound.wellFormed_no_leaks

/--
info: 'ZedVerify.PerceusZeroAliasMemorySound.wellFormed_reachable_implies_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusZeroAliasMemorySound.wellFormed_reachable_implies_live

/--
info: 'ZedVerify.PerceusZeroAliasMemorySound.dropStep_safe_and_preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusZeroAliasMemorySound.dropStep_safe_and_preserves

/--
info: 'ZedVerify.PerceusZeroAliasMemorySound.dropLoop_complete_and_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusZeroAliasMemorySound.dropLoop_complete_and_safe

/--
info: 'ZedVerify.PerceusZeroAliasMemorySound.zero_use_after_free_read' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusZeroAliasMemorySound.zero_use_after_free_read

/--
info: 'ZedVerify.PerceusZeroAliasMemorySound.zero_double_free_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusZeroAliasMemorySound.zero_double_free_drop

/--
info: 'ZedVerify.PerceusZeroAliasMemorySound.step_preserves_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusZeroAliasMemorySound.step_preserves_wellFormed

/--
info: 'ZedVerify.PerceusZeroAliasMemorySound.exec_preserves_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusZeroAliasMemorySound.exec_preserves_wellFormed

/--
info: 'ZedVerify.PerceusZeroAliasMemorySound.valSnapshot_fuel_irrel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusZeroAliasMemorySound.valSnapshot_fuel_irrel

/--
info: 'ZedVerify.PerceusZeroAliasMemorySound.valSnapshot_ne_dangling' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusZeroAliasMemorySound.valSnapshot_ne_dangling

/--
info: 'ZedVerify.PerceusZeroAliasMemorySound.step_preserves_unconsumed_snapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusZeroAliasMemorySound.step_preserves_unconsumed_snapshot

/--
info: 'ZedVerify.PerceusZeroAliasMemorySound.exec_preserves_unconsumed_snapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusZeroAliasMemorySound.exec_preserves_unconsumed_snapshot

/--
info: 'ZedVerify.PerceusZeroAliasMemorySound.readonly_call_immutability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusZeroAliasMemorySound.readonly_call_immutability

/--
info: 'ZedVerify.PerceusZeroAliasMemorySound.neg_cyclic_pointer_leaks_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusZeroAliasMemorySound.neg_cyclic_pointer_leaks_cell

/--
info: 'ZedVerify.PerceusZeroAliasMemorySound.neg_mutate_rc2_without_cow_corrupts_snapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusZeroAliasMemorySound.neg_mutate_rc2_without_cow_corrupts_snapshot

end ZedVerify.PerceusZeroAliasMemorySound
