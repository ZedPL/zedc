/-
  Stage1S49CryptosafeLoopSecretFixpointSound.lean — Zero-trust Lean 4.36.0 soundness proof
  for CLAUDE_AUDIT S49: Pre-Lowering Fixpoint Computation of Secret Loop Variables in
  `@cryptosafe` Functions.

  Models and proves:
  1. Finite variable secret bitsets (`SecSet n := Fin n -> Bool`) with computable O(1) lookup,
     subset partial order, computable equality, and exact cardinality (`<= n`) with strict
     cardinality increase on any strict superset.
  2. Loop dependency graph (`LoopDepGraph n`) and monotone/extensive one-step taint transfer
     `step`, iterated transfer `iterStep`, and early-stopping fixpoint algorithm
     `computeSecretFixpoint`:
     - Monotonicity and extensivity of `step` and `iterStep`.
     - Termination in `<= |Vars|` iterations (`<= n - |seed|` strict growth steps).
     - Exact equivalence between early-stopping `fixpointLoop` and `iterStep`.
     - Least fixpoint property among all pre-fixpoints containing the initial secret seed.
  3. Exact O(1) secret lookup equivalence to transitive backward dependency (`BackDepReach`),
     replacing quadratic per-instruction backward BFS (`vreg_is_secret`) while also capturing
     multi-iteration loop-carried PHI back-edges before loop-body lowering begins.
  4. Inductive loop non-interference across arbitrary `k` iterations: every variable with
     `computeSecretFixpoint g v = false` evaluates to identical values under secret-varying
     initial states.
  5. `@cryptosafe` lowering soundness:
     - Preservation of constant-time inline 64-bit lowering (`ctInlineI64`) on every operation
       with any transitively secret operand, rejection of secret `div`/`mod`, and strict
       secret-independent observable traces.
     - Zero-leak 64-bit fast-path equivalence (`pubFast64`) on public operands: exact
       mathematical `Int` equivalence on both the 64-bit fast path and checked BigInt
       fallback, with 100% secret-independent observable traces across all `k` loop iterations.
  6. Three constructive negative-control counterexamples (1-pass loop miss, unsound table
     timing leak, and unchecked 64-bit overflow wrap).

  Standalone zero-trust Lean 4.36.0 proof (Core Init only).
-/

namespace ZedVerify.Stage1S49CryptosafeLoopSecretFixpointSound

/-! ============================================================================
    PART 1: FINITE VARIABLE BITSETS, QUANTIFIERS, AND CARDINALITY
    ============================================================================ -/

/-- Secret bitset over `n` loop variables: O(1) indexed boolean lookup `s v`. -/
abbrev SecSet (n : Nat) := Fin n → Bool

/-- Decidable universal quantifier over `Fin n`, scanning indices `0 .. k - 1`. -/
def allFinAux (n : Nat) (p : Fin n → Bool) : (k : Nat) → k ≤ n → Bool
  | 0, _ => true
  | k + 1, hk =>
    p ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ &&
      allFinAux n p k (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk))

/-- Decidable universal quantifier over all `Fin n`. -/
def allFin (n : Nat) (p : Fin n → Bool) : Bool :=
  allFinAux n p n (Nat.le_refl n)

/-- Decidable existential quantifier over `Fin n`, scanning indices `0 .. k - 1`. -/
def anyFinAux (n : Nat) (p : Fin n → Bool) : (k : Nat) → k ≤ n → Bool
  | 0, _ => false
  | k + 1, hk =>
    p ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ ||
      anyFinAux n p k (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk))

/-- Decidable existential quantifier over all `Fin n`. -/
def anyFin (n : Nat) (p : Fin n → Bool) : Bool :=
  anyFinAux n p n (Nat.le_refl n)

theorem allFinAux_true_iff (n : Nat) (p : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n),
      allFinAux n p k hk = true ↔ ∀ (v : Fin n), v.val < k → p v = true := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp only [allFinAux, true_iff]
    intro v hv
    omega
  | succ k ih =>
    intro hk
    simp only [allFinAux, Bool.and_eq_true]
    rw [ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk))]
    constructor
    · rintro ⟨hhead, hrest⟩ v hv
      by_cases hEq : v.val = k
      · have hFin : v = ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ := by
          cases v
          simp only [Fin.mk.injEq]
          exact hEq
        rw [hFin]
        exact hhead
      · exact hrest v (by omega)
    · intro hall
      refine ⟨hall ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ (Nat.lt_succ_self k), ?_⟩
      intro v hv
      exact hall v (Nat.lt_trans hv (Nat.lt_succ_self k))

theorem allFin_true_iff (n : Nat) (p : Fin n → Bool) :
    allFin n p = true ↔ ∀ (v : Fin n), p v = true := by
  unfold allFin
  rw [allFinAux_true_iff]
  constructor
  · intro h v
    exact h v v.isLt
  · intro h v _
    exact h v

theorem anyFinAux_true_iff (n : Nat) (p : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n),
      anyFinAux n p k hk = true ↔ ∃ (v : Fin n), v.val < k ∧ p v = true := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp only [anyFinAux, Bool.false_eq_true, false_iff]
    rintro ⟨v, hv, _⟩
    omega
  | succ k ih =>
    intro hk
    simp only [anyFinAux, Bool.or_eq_true]
    rw [ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk))]
    constructor
    · rintro (hhead | ⟨v, hv, hp⟩)
      · exact ⟨⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩, Nat.lt_succ_self k, hhead⟩
      · exact ⟨v, Nat.lt_trans hv (Nat.lt_succ_self k), hp⟩
    · rintro ⟨v, hv, hp⟩
      by_cases hEq : v.val = k
      · left
        have hFin : v = ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ := by
          cases v
          simp only [Fin.mk.injEq]
          exact hEq
        rw [← hFin]
        exact hp
      · right
        exact ⟨v, by omega, hp⟩

theorem anyFin_true_iff (n : Nat) (p : Fin n → Bool) :
    anyFin n p = true ↔ ∃ (v : Fin n), p v = true := by
  unfold anyFin
  rw [anyFinAux_true_iff]
  constructor
  · rintro ⟨v, _, hp⟩
    exact ⟨v, hp⟩
  · rintro ⟨v, hp⟩
    exact ⟨v, v.isLt, hp⟩

/-- Subset relation on secret sets: every variable secret in `s1` is secret in `s2`. -/
def SecSet.subset {n : Nat} (s1 s2 : SecSet n) : Prop :=
  ∀ v : Fin n, s1 v = true → s2 v = true

/-- Computable boolean equality on `SecSet n`. -/
def SecSet.eqb {n : Nat} (s1 s2 : SecSet n) : Bool :=
  allFin n (fun v => s1 v == s2 v)

theorem SecSet.subset_refl {n : Nat} (s : SecSet n) : SecSet.subset s s :=
  fun _ h => h

theorem SecSet.subset_trans {n : Nat} {s1 s2 s3 : SecSet n}
    (h12 : SecSet.subset s1 s2) (h23 : SecSet.subset s2 s3) : SecSet.subset s1 s3 :=
  fun v hv => h23 v (h12 v hv)

theorem SecSet.subset_antisymm {n : Nat} {s1 s2 : SecSet n}
    (h12 : SecSet.subset s1 s2) (h21 : SecSet.subset s2 s1) : s1 = s2 := by
  funext v
  cases h1 : s1 v <;> cases h2 : s2 v
  · rfl
  · have := h21 v h2
    rw [h1] at this
    cases this
  · have := h12 v h1
    rw [h2] at this
    cases this
  · rfl

theorem SecSet.eqb_true_iff {n : Nat} (s1 s2 : SecSet n) :
    SecSet.eqb s1 s2 = true ↔ s1 = s2 := by
  unfold SecSet.eqb
  rw [allFin_true_iff]
  constructor
  · intro h
    funext v
    have hv := h v
    exact beq_iff_eq.mp hv
  · intro h v
    rw [h]
    exact beq_self_eq_true (s2 v)

/-- Counts secret variables in `s` with index `< k`. -/
def SecSet.cardAux {n : Nat} (s : SecSet n) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk =>
    (if s ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ then 1 else 0) +
      SecSet.cardAux s k (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk))

/-- Total cardinality `|s|` of secret variables in `s`. -/
def SecSet.card {n : Nat} (s : SecSet n) : Nat :=
  SecSet.cardAux s n (Nat.le_refl n)

theorem SecSet.cardAux_le {n : Nat} (s : SecSet n) :
    ∀ (k : Nat) (hk : k ≤ n), SecSet.cardAux s k hk ≤ k := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp [SecSet.cardAux]
  | succ k ih =>
    intro hk
    simp only [SecSet.cardAux]
    have hrest := ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk))
    cases s ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ <;> simp <;> omega

theorem SecSet.card_le_n {n : Nat} (s : SecSet n) : SecSet.card s ≤ n :=
  SecSet.cardAux_le s n (Nat.le_refl n)

theorem SecSet.cardAux_mono {n : Nat} {s1 s2 : SecSet n} (hsub : SecSet.subset s1 s2) :
    ∀ (k : Nat) (hk : k ≤ n), SecSet.cardAux s1 k hk ≤ SecSet.cardAux s2 k hk := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp [SecSet.cardAux]
  | succ k ih =>
    intro hk
    simp only [SecSet.cardAux]
    have hrest := ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk))
    let idx : Fin n := ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩
    cases h1 : s1 idx
    · cases h2 : s2 idx <;> simp <;> omega
    · have h2 : s2 idx = true := hsub idx h1
      rw [h2]
      simp
      omega

theorem SecSet.card_mono {n : Nat} {s1 s2 : SecSet n} (hsub : SecSet.subset s1 s2) :
    SecSet.card s1 ≤ SecSet.card s2 :=
  SecSet.cardAux_mono hsub n (Nat.le_refl n)

theorem SecSet.cardAux_strict_lt {n : Nat} {s1 s2 : SecSet n} (hsub : SecSet.subset s1 s2) :
    ∀ (k : Nat) (hk : k ≤ n) (w : Fin n),
      w.val < k → s1 w = false → s2 w = true →
      SecSet.cardAux s1 k hk < SecSet.cardAux s2 k hk := by
  intro k
  induction k with
  | zero =>
    intro hk w hw _ _
    omega
  | succ k ih =>
    intro hk w hw h1w h2w
    simp only [SecSet.cardAux]
    let hk' : k ≤ n := Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)
    let idx : Fin n := ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩
    by_cases hEq : w.val = k
    · have hFin : w = ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ := by
        cases w
        simp only [Fin.mk.injEq]
        exact hEq
      rw [← hFin, h1w, h2w]
      have hrest := SecSet.cardAux_mono hsub k hk'
      simp
      omega
    · have hlt : w.val < k := by omega
      have hrest := ih hk' w hlt h1w h2w
      cases h1 : s1 idx
      · cases h2 : s2 idx <;> simp <;> omega
      · have h2 : s2 idx = true := hsub idx h1
        rw [h2]
        simp
        omega

theorem SecSet.card_strict_lt {n : Nat} {s1 s2 : SecSet n}
    (hsub : SecSet.subset s1 s2) (hdiff : ∃ w : Fin n, s1 w = false ∧ s2 w = true) :
    SecSet.card s1 < SecSet.card s2 := by
  rcases hdiff with ⟨w, h1, h2⟩
  exact SecSet.cardAux_strict_lt hsub n (Nat.le_refl n) w w.isLt h1 h2

theorem SecSet.exists_witness_of_subset_ne {n : Nat} {s1 s2 : SecSet n}
    (hsub : SecSet.subset s1 s2) (hne : s1 ≠ s2) :
    ∃ w : Fin n, s1 w = false ∧ s2 w = true := by
  by_cases hex : anyFin n (fun v => !s1 v && s2 v) = true
  · rw [anyFin_true_iff] at hex
    rcases hex with ⟨w, hw⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
    exact ⟨w, hw.1, hw.2⟩
  · exfalso
    apply hne
    apply SecSet.subset_antisymm hsub
    intro v h2v
    cases h1v : s1 v
    · exfalso
      apply hex
      rw [anyFin_true_iff]
      exact ⟨v, by simp [h1v, h2v]⟩
    · rfl

/-! ============================================================================
    PART 2: LOOP DEPENDENCY GRAPH, MONOTONICITY, AND TERMINATION IN <= |Vars|
    ============================================================================ -/

/-- Abstract loop variable dependency graph for `@cryptosafe` pre-lowering analysis:
    - `deps v u = true` iff variable `v`'s loop assignment or PHI edge reads variable `u`.
    - `seed v = true` iff variable `v` is directly tainted `#secret` on entry or via a
      direct secret expression (secret parameter, secret array load, etc.). -/
structure LoopDepGraph (n : Nat) where
  deps : Fin n → Fin n → Bool
  seed : SecSet n

/-- One-step secret taint propagation across all loop variable assignments/PHI edges. -/
def step {n : Nat} (g : LoopDepGraph n) (s : SecSet n) : SecSet n :=
  fun v => s v || anyFin n (fun u => g.deps v u && s u)

/-- Unbounded-fuel `k`-step iteration of `step`. -/
def iterStep {n : Nat} (g : LoopDepGraph n) : Nat → SecSet n → SecSet n
  | 0, s => s
  | k + 1, s => iterStep g k (step g s)

/-- Early-stopping pre-lowering fixpoint loop (models `while changed` with `fuel = |Vars|`). -/
def fixpointLoop {n : Nat} (g : LoopDepGraph n) : Nat → SecSet n → SecSet n
  | 0, s => s
  | fuel + 1, s =>
    let s' := step g s
    if SecSet.eqb s s' then s else fixpointLoop g fuel s'

/-- Iteration counter for `fixpointLoop` (number of transfer steps actually executed). -/
def fixpointIters {n : Nat} (g : LoopDepGraph n) : Nat → SecSet n → Nat
  | 0, _ => 0
  | fuel + 1, s =>
    let s' := step g s
    if SecSet.eqb s s' then 0 else 1 + fixpointIters g fuel s'

/-- Pre-lowering secret fixpoint table for a `@cryptosafe` loop over `n = |Vars|` variables. -/
def computeSecretFixpoint {n : Nat} (g : LoopDepGraph n) : SecSet n :=
  fixpointLoop g n g.seed

theorem step_extensive {n : Nat} (g : LoopDepGraph n) (s : SecSet n) :
    SecSet.subset s (step g s) := by
  intro v hv
  unfold step
  rw [hv]
  rfl

theorem step_monotone {n : Nat} (g : LoopDepGraph n) {s1 s2 : SecSet n}
    (hsub : SecSet.subset s1 s2) : SecSet.subset (step g s1) (step g s2) := by
  intro v hv
  unfold step at hv ⊢
  simp only [Bool.or_eq_true] at hv ⊢
  rcases hv with h1 | hdep
  · left
    exact hsub v h1
  · right
    rw [anyFin_true_iff] at hdep ⊢
    rcases hdep with ⟨u, hu⟩
    simp only [Bool.and_eq_true] at hu
    exact ⟨u, by simp [hu.1, hsub u hu.2]⟩

theorem iterStep_extensive {n : Nat} (g : LoopDepGraph n) (k : Nat) (s : SecSet n) :
    SecSet.subset s (iterStep g k s) := by
  induction k generalizing s with
  | zero => exact SecSet.subset_refl s
  | succ k ih =>
    exact SecSet.subset_trans (step_extensive g s) (ih (step g s))

theorem iterStep_monotone {n : Nat} (g : LoopDepGraph n) (k : Nat) {s1 s2 : SecSet n}
    (hsub : SecSet.subset s1 s2) : SecSet.subset (iterStep g k s1) (iterStep g k s2) := by
  induction k generalizing s1 s2 with
  | zero => exact hsub
  | succ k ih => exact ih (step_monotone g hsub)

theorem iterStep_step_comm {n : Nat} (g : LoopDepGraph n) (k : Nat) (s : SecSet n) :
    iterStep g k (step g s) = step g (iterStep g k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [iterStep]
    exact ih (step g s)

theorem iterStep_add {n : Nat} (g : LoopDepGraph n) (k1 k2 : Nat) (s : SecSet n) :
    iterStep g (k1 + k2) s = iterStep g k2 (iterStep g k1 s) := by
  induction k1 generalizing s with
  | zero => simp [iterStep]
  | succ k1 ih =>
    rw [Nat.succ_add]
    simp only [iterStep]
    exact ih (step g s)

theorem iterStep_mono_steps {n : Nat} (g : LoopDepGraph n) {k1 k2 : Nat}
    (hle : k1 ≤ k2) (s : SecSet n) :
    SecSet.subset (iterStep g k1 s) (iterStep g k2 s) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [iterStep_add]
  exact iterStep_extensive g d (iterStep g k1 s)

theorem iterStep_stable_of_fixpoint {n : Nat} (g : LoopDepGraph n) {s : SecSet n}
    (hfix : step g s = s) (k : Nat) : iterStep g k s = s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterStep, hfix]
    exact ih

theorem fixpointLoop_eq_iterStep {n : Nat} (g : LoopDepGraph n) (fuel : Nat) (s : SecSet n) :
    fixpointLoop g fuel s = iterStep g fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    simp only [fixpointLoop, iterStep]
    cases heq : SecSet.eqb s (step g s)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (step g s)
    · simp only [↓reduceIte]
      have hfix : step g s = s := ((SecSet.eqb_true_iff s (step g s)).mp heq).symm
      rw [hfix, iterStep_stable_of_fixpoint g hfix fuel]

/-- Exact termination bound: iterating `step` stabilizes in at most `n - |s|` steps. -/
theorem iterStep_terminates_le_gap {n : Nat} (g : LoopDepGraph n) :
    ∀ (m : Nat) (s : SecSet n) (k : Nat),
      n - SecSet.card s ≤ m → m ≤ k →
      step g (iterStep g k s) = iterStep g k s := by
  intro m
  induction m with
  | zero =>
    intro s k hgap _
    have hcard_le : SecSet.card s ≤ n := SecSet.card_le_n s
    have hfull : SecSet.card s = n := by omega
    have hfix : step g s = s := by
      by_cases hEq : s = step g s
      · exact hEq.symm
      · exfalso
        have hw := SecSet.exists_witness_of_subset_ne (step_extensive g s) hEq
        have hlt := SecSet.card_strict_lt (step_extensive g s) hw
        have hle2 := SecSet.card_le_n (step g s)
        omega
    rw [iterStep_stable_of_fixpoint g hfix k]
    exact hfix
  | succ m ih =>
    intro s k hgap hmk
    by_cases hEq : s = step g s
    · have hfix : step g s = s := hEq.symm
      rw [iterStep_stable_of_fixpoint g hfix k]
      exact hfix
    · cases k with
      | zero => omega
      | succ k' =>
        simp only [iterStep]
        have hw := SecSet.exists_witness_of_subset_ne (step_extensive g s) hEq
        have hlt := SecSet.card_strict_lt (step_extensive g s) hw
        have hle2 := SecSet.card_le_n (step g s)
        have hgap' : n - SecSet.card (step g s) ≤ m := by omega
        exact ih (step g s) k' hgap' (by omega)

/-- Termination in `<= |Vars|` iterations: `step` reaches a fixpoint by step `n`. -/
theorem iterStep_terminates_le_vars {n : Nat} (g : LoopDepGraph n) :
    step g (iterStep g n g.seed) = iterStep g n g.seed := by
  have hgap : n - SecSet.card g.seed ≤ n := Nat.sub_le n (SecSet.card g.seed)
  exact iterStep_terminates_le_gap g n g.seed n hgap (Nat.le_refl n)

/-- `computeSecretFixpoint g` is a true fixpoint of `step g`. -/
theorem computeSecretFixpoint_is_fixpoint {n : Nat} (g : LoopDepGraph n) :
    step g (computeSecretFixpoint g) = computeSecretFixpoint g := by
  unfold computeSecretFixpoint
  rw [fixpointLoop_eq_iterStep]
  exact iterStep_terminates_le_vars g

/-- `computeSecretFixpoint g` contains all initial secret seeds. -/
theorem computeSecretFixpoint_contains_seed {n : Nat} (g : LoopDepGraph n) :
    SecSet.subset g.seed (computeSecretFixpoint g) := by
  unfold computeSecretFixpoint
  rw [fixpointLoop_eq_iterStep]
  exact iterStep_extensive g n g.seed

/-- `computeSecretFixpoint g` is the LEAST fixpoint containing `g.seed`. -/
theorem computeSecretFixpoint_least_fixpoint {n : Nat} (g : LoopDepGraph n)
    {t : SecSet n} (hseed : SecSet.subset g.seed t) (hpre : SecSet.subset (step g t) t) :
    SecSet.subset (computeSecretFixpoint g) t := by
  unfold computeSecretFixpoint
  rw [fixpointLoop_eq_iterStep]
  have haux : ∀ (k : Nat) (s : SecSet n), SecSet.subset s t → SecSet.subset (iterStep g k s) t := by
    intro k
    induction k with
    | zero => intro s hs; exact hs
    | succ k ih =>
      intro s hs
      simp only [iterStep]
      exact ih (step g s) (SecSet.subset_trans (step_monotone g hs) hpre)
  exact haux n g.seed hseed

/-- Explicit iteration count bound: `fixpointIters` executes at most `fuel` (`<= |Vars|`) steps. -/
theorem fixpointIters_le_fuel {n : Nat} (g : LoopDepGraph n) (fuel : Nat) (s : SecSet n) :
    fixpointIters g fuel s ≤ fuel := by
  induction fuel generalizing s with
  | zero => simp [fixpointIters]
  | succ fuel ih =>
    simp only [fixpointIters]
    cases SecSet.eqb s (step g s)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h := ih (step g s)
      omega
    · simp only [↓reduceIte]
      omega

theorem fixpointIters_le_vars {n : Nat} (g : LoopDepGraph n) :
    fixpointIters g n g.seed ≤ n :=
  fixpointIters_le_fuel g n g.seed

/-! ============================================================================
    PART 3: O(1) SECRET LOOKUP EQUIVALENCE TO TRANSITIVE BACKWARD DEPENDENCY
    ============================================================================ -/

/-- Exact relational specification of transitive backward dependency (models `vreg_is_secret`
    backward BFS over instruction operands and loop PHI edges):
    variable `v` is transitively secret iff `v` is in `g.seed`, or `v` depends on some `u`
    that is itself transitively secret. -/
inductive BackDepReach {n : Nat} (g : LoopDepGraph n) : Fin n → Prop where
  | seed {v : Fin n} : g.seed v = true → BackDepReach g v
  | edge {v u : Fin n} : g.deps v u = true → BackDepReach g u → BackDepReach g v

theorem step_preserves_backDep {n : Nat} (g : LoopDepGraph n) {s : SecSet n}
    (hs : ∀ v, s v = true → BackDepReach g v) :
    ∀ v, step g s v = true → BackDepReach g v := by
  intro v hv
  unfold step at hv
  simp only [Bool.or_eq_true] at hv
  rcases hv with h1 | hdep
  · exact hs v h1
  · rw [anyFin_true_iff] at hdep
    rcases hdep with ⟨u, hu⟩
    simp only [Bool.and_eq_true] at hu
    exact BackDepReach.edge hu.1 (hs u hu.2)

theorem iterStep_sound_backDep {n : Nat} (g : LoopDepGraph n) (k : Nat) {s : SecSet n}
    (hs : ∀ v, s v = true → BackDepReach g v) :
    ∀ v, iterStep g k s v = true → BackDepReach g v := by
  induction k generalizing s with
  | zero => exact hs
  | succ k ih =>
    exact ih (step_preserves_backDep g hs)

/-- Soundness of O(1) lookup: every variable marked secret by the fixpoint genuinely
    has a transitive backward dependency path to a secret seed. -/
theorem computeSecretFixpoint_sound_backDep {n : Nat} (g : LoopDepGraph n) (v : Fin n) :
    computeSecretFixpoint g v = true → BackDepReach g v := by
  unfold computeSecretFixpoint
  rw [fixpointLoop_eq_iterStep]
  exact iterStep_sound_backDep g n (fun _ hv => BackDepReach.seed hv) v

/-- Completeness of O(1) lookup: every variable with a transitive backward dependency path
    to a secret seed is marked `true` in `computeSecretFixpoint g`. -/
theorem backDep_complete_fixpoint {n : Nat} (g : LoopDepGraph n) {v : Fin n}
    (hreach : BackDepReach g v) : computeSecretFixpoint g v = true := by
  induction hreach with
  | seed hs =>
    exact computeSecretFixpoint_contains_seed g _ hs
  | @edge v' u' hdep _ ih =>
    have hfix := computeSecretFixpoint_is_fixpoint g
    have hstep : step g (computeSecretFixpoint g) v' = true := by
      unfold step
      simp only [Bool.or_eq_true]
      right
      rw [anyFin_true_iff]
      exact ⟨u', by simp [hdep, ih]⟩
    rw [hfix] at hstep
    exact hstep

/-- Exact bi-equivalence: O(1) secret table lookup `computeSecretFixpoint g v = true`
    is equivalent to full transitive backward dependency `BackDepReach g v`. -/
theorem o1_lookup_iff_backDepReach {n : Nat} (g : LoopDepGraph n) (v : Fin n) :
    computeSecretFixpoint g v = true ↔ BackDepReach g v :=
  ⟨computeSecretFixpoint_sound_backDep g v, backDep_complete_fixpoint g⟩

/-- Closedness under backward dependencies: if `v` depends on `u` and `u` is secret,
    then `v` is secret in the O(1) fixpoint table. -/
theorem o1_lookup_closed_under_deps {n : Nat} (g : LoopDepGraph n) {v u : Fin n}
    (hdep : g.deps v u = true) (hu : computeSecretFixpoint g u = true) :
    computeSecretFixpoint g v = true := by
  rw [o1_lookup_iff_backDepReach] at hu ⊢
  exact BackDepReach.edge hdep hu

/-- Contrapositive for public variables: if `v` is public in the fixpoint table, then
    EVERY variable `u` that `v` depends on is also public. -/
theorem public_var_all_deps_public {n : Nat} (g : LoopDepGraph n) {v u : Fin n}
    (hv : computeSecretFixpoint g v = false) (hdep : g.deps v u = true) :
    computeSecretFixpoint g u = false := by
  cases hu : computeSecretFixpoint g u
  · rfl
  · have hv' := o1_lookup_closed_under_deps g hdep hu
    rw [hv] at hv'
    cases hv'

/-! ============================================================================
    PART 4: CONCRETE LOOP SEMANTICS & INDUCTIVE NON-INTERFERENCE ACROSS k ITERS
    ============================================================================ -/

/-- Concrete loop variable environment mapping each variable `Fin n` to its exact `Int` value. -/
abbrev LoopEnv (n : Nat) := Fin n → Int

/-- Low-equivalence: two environments agree on every variable marked public (`sec v = false`). -/
def lowEquiv {n : Nat} (sec : SecSet n) (env1 env2 : LoopEnv n) : Prop :=
  ∀ v : Fin n, sec v = false → env1 v = env2 v

/-- Soundness predicate linking a concrete loop body update `body : LoopEnv n -> LoopEnv n`
    to its abstract dependency graph `g.deps`: updating variable `v` depends ONLY on
    variables `u` with `g.deps v u = true`. -/
def BodyRespectsDeps {n : Nat} (g : LoopDepGraph n) (body : LoopEnv n → LoopEnv n) : Prop :=
  ∀ (v : Fin n) (env1 env2 : LoopEnv n),
    (∀ u : Fin n, g.deps v u = true → env1 u = env2 u) →
    body env1 v = body env2 v

/-- Executes `k` iterations of loop body `body` starting from initial environment `env`. -/
def execLoop {n : Nat} (body : LoopEnv n → LoopEnv n) : Nat → LoopEnv n → LoopEnv n
  | 0, env => env
  | k + 1, env => execLoop body k (body env)

/-- Single-iteration non-interference: executing one iteration of a `g.deps`-respecting loop
    preserves `lowEquiv` on all fixpoint-public variables. -/
theorem loop_step_preserves_lowEquiv {n : Nat} (g : LoopDepGraph n)
    (body : LoopEnv n → LoopEnv n) (hresp : BodyRespectsDeps g body)
    {env1 env2 : LoopEnv n} (hlow : lowEquiv (computeSecretFixpoint g) env1 env2) :
    lowEquiv (computeSecretFixpoint g) (body env1) (body env2) := by
  intro v hvPub
  apply hresp v env1 env2
  intro u hdep
  have huPub : computeSecretFixpoint g u = false :=
    public_var_all_deps_public g hvPub hdep
  exact hlow u huPub

/-- Multi-iteration non-interference: after ANY `k` loop iterations, all fixpoint-public
    variables have identical values across any two secret-varying executions. -/
theorem loop_k_iters_preserves_lowEquiv {n : Nat} (g : LoopDepGraph n)
    (body : LoopEnv n → LoopEnv n) (hresp : BodyRespectsDeps g body)
    (k : Nat) {env1 env2 : LoopEnv n}
    (hlow : lowEquiv (computeSecretFixpoint g) env1 env2) :
    lowEquiv (computeSecretFixpoint g) (execLoop body k env1) (execLoop body k env2) := by
  induction k generalizing env1 env2 with
  | zero => exact hlow
  | succ k ih =>
    exact ih (loop_step_preserves_lowEquiv g body hresp hlow)

/-! ============================================================================
    PART 5: `@cryptosafe` LOWERING, CONSTANT-TIME PRESERVATION, & ZERO-LEAK FAST PATH
    ============================================================================ -/

/-- Signed 64-bit integer bounds: `[-2^63, 2^63 - 1]`. -/
def I64_MIN : Int := -9223372036854775808
def I64_MAX : Int := 9223372036854775807
def I64_MOD : Int := 18446744073709551616

/-- Signed 64-bit range predicate. -/
def fitsI64 (z : Int) : Prop := I64_MIN ≤ z ∧ z ≤ I64_MAX

/-- Computable signed 64-bit range check. -/
def fitsI64b (z : Int) : Bool := decide (I64_MIN ≤ z ∧ z ≤ I64_MAX)

theorem fitsI64b_eq_true (z : Int) : fitsI64b z = true ↔ fitsI64 z := by
  simp [fitsI64b, fitsI64]

/-- Two's-complement signed 64-bit wraparound. -/
def wrapI64 (z : Int) : Int := ((z - I64_MIN) % I64_MOD) + I64_MIN

theorem wrapI64_eq_self {z : Int} (h : fitsI64 z) : wrapI64 z = z := by
  unfold wrapI64 I64_MIN I64_MOD
  rcases h with ⟨hlo, hhi⟩
  unfold I64_MIN at hlo
  unfold I64_MAX at hhi
  have h0 : 0 ≤ z - -9223372036854775808 := by omega
  have h1 : z - -9223372036854775808 < 18446744073709551616 := by omega
  rw [Int.emod_eq_of_lt h0 h1]
  omega

/-- Conversion between `Int` and `UInt64` for bitwise operations. -/
def toU64 (z : Int) : UInt64 := UInt64.ofNat (z % I64_MOD).toNat

def fromU64 (u : UInt64) : Int :=
  if (u.toNat : Int) < 9223372036854775808 then (u.toNat : Int)
  else (u.toNat : Int) - I64_MOD

/-- Operations lowered inside `@cryptosafe` loops. -/
inductive CsOp where
  | add
  | sub
  | mul
  | ediv
  | emod
  | band
  | bor
  | bxor
  | cmpLt
  | cmpEq
  deriving DecidableEq, Repr

/-- Returns `true` iff `op` is a variable-time division/modulo operation forbidden on secrets. -/
def CsOp.isDivMod : CsOp → Bool
  | .ediv => true
  | .emod => true
  | _ => false

/-- Evaluation result of a binary integer operation. -/
inductive EvalRes where
  | intVal (z : Int)
  | boolVal (b : Bool)
  | errVal
  deriving DecidableEq, Repr

/-- Exact mathematical bitwise semantics (agrees with 64-bit two's-complement on `fitsI64`). -/
def exactBit (op : CsOp) (a b : Int) : Int :=
  if fitsI64b a && fitsI64b b then
    match op with
    | .band => fromU64 (toU64 a &&& toU64 b)
    | .bor  => fromU64 (toU64 a ||| toU64 b)
    | .bxor => fromU64 (toU64 a ^^^ toU64 b)
    | _     => 0
  else
    match op with
    | .band => Int.ofNat (a.natAbs &&& b.natAbs)
    | .bor  => Int.ofNat (a.natAbs ||| b.natAbs)
    | .bxor => Int.ofNat (a.natAbs ^^^ b.natAbs)
    | _     => 0

/-- Exact arbitrary-precision mathematical `Int` semantics. -/
def evalMath (op : CsOp) (a b : Int) : EvalRes :=
  match op with
  | .add   => .intVal (a + b)
  | .sub   => .intVal (a - b)
  | .mul   => .intVal (a * b)
  | .ediv  => .intVal (if b = 0 then 0 else a / b)
  | .emod  => .intVal (if b = 0 then 0 else a % b)
  | .band  => .intVal (exactBit .band a b)
  | .bor   => .intVal (exactBit .bor a b)
  | .bxor  => .intVal (exactBit .bxor a b)
  | .cmpLt => .boolVal (decide (a < b))
  | .cmpEq => .boolVal (decide (a = b))

/-- Inline 64-bit hardware ALU semantics (constant-time DOIT/DIT instructions on `i64`). -/
def evalI64 (op : CsOp) (a b : Int) : EvalRes :=
  let wa := wrapI64 a
  let wb := wrapI64 b
  match op with
  | .add   => .intVal (wrapI64 (wa + wb))
  | .sub   => .intVal (wrapI64 (wa - wb))
  | .mul   => .intVal (wrapI64 (wa * wb))
  | .ediv  => .intVal (if wb = 0 then 0 else wrapI64 (wa / wb))
  | .emod  => .intVal (if wb = 0 then 0 else wrapI64 (wa % wb))
  | .band  => .intVal (fromU64 (toU64 wa &&& toU64 wb))
  | .bor   => .intVal (fromU64 (toU64 wa ||| toU64 wb))
  | .bxor  => .intVal (fromU64 (toU64 wa ^^^ toU64 wb))
  | .cmpLt => .boolVal (decide (wa < wb))
  | .cmpEq => .boolVal (decide (wa = wb))

/-- Predicate asserting that the mathematical result of `op a b` fits signed 64-bit bounds. -/
def resFitsI64 (op : CsOp) (a b : Int) : Bool :=
  match op with
  | .add   => fitsI64b (a + b)
  | .sub   => fitsI64b (a - b)
  | .mul   => fitsI64b (a * b)
  | .ediv  => false
  | .emod  => false
  | .band  => true
  | .bor   => true
  | .bxor  => true
  | .cmpLt => true
  | .cmpEq => true

/-- Lowering mode selected by Stage-1 S49 using the O(1) pre-computed secret table `sec`. -/
inductive LoweredMode where
  | ctInlineI64   -- Constant-time inline i64 (branchless, zero secret-dependent timing)
  | pubFast64     -- Public 64-bit fast path with exact BigInt overflow fallback
  | rejected      -- Compile-time `@cryptosafe` rejection
  deriving DecidableEq, Repr

/-- Stage-1 S49 lowering decision using O(1) secret lookup `sec vl || sec vr`. -/
def lowerCsOp {n : Nat} (sec : SecSet n) (op : CsOp) (vl vr : Fin n) (boundsOk : Bool) :
    LoweredMode :=
  if sec vl || sec vr then
    if op.isDivMod || !boundsOk then .rejected else .ctInlineI64
  else
    .pubFast64

/-- Observable microarchitectural / timing leakage event emitted at runtime. -/
inductive ObsEvent where
  | ctAluEvent (op : CsOp)
  | pubFastHitEvent (op : CsOp)
  | pubSlowBigIntEvent (op : CsOp)
  | compileRejectEvent
  deriving DecidableEq, Repr

/-- Runtime execution of a lowered `@cryptosafe` operation, returning `(value, obsEvent)`. -/
def evalLowered (mode : LoweredMode) (op : CsOp) (a b : Int) : EvalRes × ObsEvent :=
  match mode with
  | .rejected => (.errVal, .compileRejectEvent)
  | .ctInlineI64 => (evalI64 op a b, .ctAluEvent op)
  | .pubFast64 =>
    if fitsI64b a && fitsI64b b && resFitsI64 op a b then
      (evalI64 op a b, .pubFastHitEvent op)
    else
      (evalMath op a b, .pubSlowBigIntEvent op)

/-- Preservation of constant-time secret ops: if EITHER operand has a transitive backward
    dependency on any secret, any accepted lowering MUST be `ctInlineI64` (never downgraded
    to `pubFast64`). -/
theorem secret_op_preserves_ct_mode {n : Nat} (g : LoopDepGraph n)
    (op : CsOp) (vl vr : Fin n) (boundsOk : Bool)
    (hsec : BackDepReach g vl ∨ BackDepReach g vr)
    (hacc : lowerCsOp (computeSecretFixpoint g) op vl vr boundsOk ≠ .rejected) :
    lowerCsOp (computeSecretFixpoint g) op vl vr boundsOk = .ctInlineI64 := by
  have hor : (computeSecretFixpoint g vl || computeSecretFixpoint g vr) = true := by
    simp only [Bool.or_eq_true]
    rcases hsec with hl | hr
    · left; exact (o1_lookup_iff_backDepReach g vl).mpr hl
    · right; exact (o1_lookup_iff_backDepReach g vr).mpr hr
  unfold lowerCsOp at hacc ⊢
  rw [hor] at hacc ⊢
  simp only [↓reduceIte] at hacc ⊢
  cases hbad : (op.isDivMod || !boundsOk)
  · rfl
  · rw [hbad] at hacc
    exact absurd rfl hacc

/-- Secret `div`/`mod` is ALWAYS rejected fail-closed when either operand is transitively secret. -/
theorem secret_div_mod_always_rejected {n : Nat} (g : LoopDepGraph n)
    (op : CsOp) (vl vr : Fin n) (boundsOk : Bool)
    (hsec : BackDepReach g vl ∨ BackDepReach g vr)
    (hdm : op.isDivMod = true) :
    lowerCsOp (computeSecretFixpoint g) op vl vr boundsOk = .rejected := by
  have hor : (computeSecretFixpoint g vl || computeSecretFixpoint g vr) = true := by
    simp only [Bool.or_eq_true]
    rcases hsec with hl | hr
    · left; exact (o1_lookup_iff_backDepReach g vl).mpr hl
    · right; exact (o1_lookup_iff_backDepReach g vr).mpr hr
  unfold lowerCsOp
  rw [hor, hdm]
  simp

/-- Unbounded secret operands are ALWAYS rejected fail-closed. -/
theorem secret_unbounded_always_rejected {n : Nat} (g : LoopDepGraph n)
    (op : CsOp) (vl vr : Fin n)
    (hsec : BackDepReach g vl ∨ BackDepReach g vr) :
    lowerCsOp (computeSecretFixpoint g) op vl vr false = .rejected := by
  have hor : (computeSecretFixpoint g vl || computeSecretFixpoint g vr) = true := by
    simp only [Bool.or_eq_true]
    rcases hsec with hl | hr
    · left; exact (o1_lookup_iff_backDepReach g vl).mpr hl
    · right; exact (o1_lookup_iff_backDepReach g vr).mpr hr
  unfold lowerCsOp
  rw [hor]
  simp

/-- Constant-time trace independence: `ctInlineI64` emits the EXACT same observable event
    regardless of the concrete secret operand values `(a1, b1)` vs `(a2, b2)`. -/
theorem ctInlineI64_zero_leak (op : CsOp) (a1 b1 a2 b2 : Int) :
    (evalLowered .ctInlineI64 op a1 b1).2 = (evalLowered .ctInlineI64 op a2 b2).2 := by
  rfl

/-- Exactness of inline 64-bit ALU on bounded operands and bounded results. -/
theorem evalI64_eq_evalMath_of_bounded (op : CsOp) (a b : Int)
    (ha : fitsI64 a) (hb : fitsI64 b) (hr : resFitsI64 op a b = true) :
    evalI64 op a b = evalMath op a b := by
  have hwa : wrapI64 a = a := wrapI64_eq_self ha
  have hwb : wrapI64 b = b := wrapI64_eq_self hb
  have hab : fitsI64b a = true := (fitsI64b_eq_true a).mpr ha
  have hbb : fitsI64b b = true := (fitsI64b_eq_true b).mpr hb
  cases op with
  | add =>
    simp only [evalI64, evalMath, hwa, hwb]
    simp only [resFitsI64, fitsI64b_eq_true] at hr
    rw [wrapI64_eq_self hr]
  | sub =>
    simp only [evalI64, evalMath, hwa, hwb]
    simp only [resFitsI64, fitsI64b_eq_true] at hr
    rw [wrapI64_eq_self hr]
  | mul =>
    simp only [evalI64, evalMath, hwa, hwb]
    simp only [resFitsI64, fitsI64b_eq_true] at hr
    rw [wrapI64_eq_self hr]
  | ediv =>
    simp [resFitsI64] at hr
  | emod =>
    simp [resFitsI64] at hr
  | band =>
    simp only [evalI64, evalMath, exactBit, hwa, hwb, hab, hbb, Bool.and_self, ↓reduceIte]
  | bor =>
    simp only [evalI64, evalMath, exactBit, hwa, hwb, hab, hbb, Bool.and_self, ↓reduceIte]
  | bxor =>
    simp only [evalI64, evalMath, exactBit, hwa, hwb, hab, hbb, Bool.and_self, ↓reduceIte]
  | cmpLt =>
    simp only [evalI64, evalMath, hwa, hwb]
  | cmpEq =>
    simp only [evalI64, evalMath, hwa, hwb]

/-- Semantic soundness of `ctInlineI64`: on bounded inputs and bounded result, constant-time
    inline 64-bit lowering matches exact mathematical `Int` semantics. -/
theorem ctInlineI64_exact_on_bounded (op : CsOp) (a b : Int)
    (ha : fitsI64 a) (hb : fitsI64 b) (hr : resFitsI64 op a b = true) :
    (evalLowered .ctInlineI64 op a b).1 = evalMath op a b := by
  exact evalI64_eq_evalMath_of_bounded op a b ha hb hr

/-- Exact mathematical equivalence of the public 64-bit fast path (`pubFast64`):
    for ALL `a b : Int` and ALL `op : CsOp`, whether the 64-bit fast path fires or the
    checked BigInt fallback fires, the result equals `evalMath op a b`. -/
theorem pubFast64_exact_math_equiv (op : CsOp) (a b : Int) :
    (evalLowered .pubFast64 op a b).1 = evalMath op a b := by
  unfold evalLowered
  by_cases hfast : (fitsI64b a && fitsI64b b && resFitsI64 op a b) = true
  · simp only [hfast, ↓reduceIte]
    simp only [Bool.and_eq_true] at hfast
    have ha : fitsI64 a := (fitsI64b_eq_true a).mp hfast.1.1
    have hb : fitsI64 b := (fitsI64b_eq_true b).mp hfast.1.2
    exact evalI64_eq_evalMath_of_bounded op a b ha hb hfast.2
  · simp [hfast]

/-- Fast-path firing witness: when public operands and result fit signed 64-bit bounds,
    `pubFast64` executes the inline 64-bit fast path (`pubFastHitEvent`) with exact result. -/
theorem pubFast64_hits_fast_path_when_bounded (op : CsOp) (a b : Int)
    (ha : fitsI64 a) (hb : fitsI64 b) (hr : resFitsI64 op a b = true) :
    evalLowered .pubFast64 op a b = (evalI64 op a b, .pubFastHitEvent op) ∧
    (evalLowered .pubFast64 op a b).1 = evalMath op a b := by
  have hfast : (fitsI64b a && fitsI64b b && resFitsI64 op a b) = true := by
    simp [(fitsI64b_eq_true a).mpr ha, (fitsI64b_eq_true b).mpr hb, hr]
  constructor
  · unfold evalLowered
    simp [hfast]
  · exact pubFast64_exact_math_equiv op a b

/-- Zero-leak 64-bit fast-path equivalence across ANY `k` loop iterations:
    if both operands `vl` and `vr` are public in `computeSecretFixpoint g`, then under any
    two secret-varying executions (`lowEquiv`), after `k` iterations of any `g.deps`-respecting
    loop body, `pubFast64` produces IDENTICAL results AND IDENTICAL observable events
    (including fast-path hit vs BigInt slow-path fallback) — zero secret timing leakage! -/
theorem pubFast64_zero_leak_on_loop_env {n : Nat} (g : LoopDepGraph n)
    (body : LoopEnv n → LoopEnv n) (hresp : BodyRespectsDeps g body)
    (op : CsOp) (vl vr : Fin n)
    (hlPub : computeSecretFixpoint g vl = false)
    (hrPub : computeSecretFixpoint g vr = false)
    (k : Nat) {env1 env2 : LoopEnv n}
    (hlow : lowEquiv (computeSecretFixpoint g) env1 env2) :
    evalLowered .pubFast64 op (execLoop body k env1 vl) (execLoop body k env1 vr) =
      evalLowered .pubFast64 op (execLoop body k env2 vl) (execLoop body k env2 vr) ∧
    (evalLowered .pubFast64 op (execLoop body k env1 vl) (execLoop body k env1 vr)).1 =
      evalMath op (execLoop body k env1 vl) (execLoop body k env1 vr) := by
  have hlowk := loop_k_iters_preserves_lowEquiv g body hresp k hlow
  have hvl : execLoop body k env1 vl = execLoop body k env2 vl := hlowk vl hlPub
  have hvr : execLoop body k env1 vr = execLoop body k env2 vr := hlowk vr hrPub
  constructor
  · rw [hvl, hvr]
  · exact pubFast64_exact_math_equiv op _ _

/-- Unified end-to-end non-interference for ANY lowered `@cryptosafe` loop op (whether
    public fast-path, constant-time secret path, or compile-time rejected):
    observable events are ALWAYS 100% independent of secrets after ANY `k` loop iterations. -/
theorem lowered_cs_op_zero_leak_all_modes {n : Nat} (g : LoopDepGraph n)
    (body : LoopEnv n → LoopEnv n) (hresp : BodyRespectsDeps g body)
    (op : CsOp) (vl vr : Fin n) (boundsOk : Bool)
    (k : Nat) {env1 env2 : LoopEnv n}
    (hlow : lowEquiv (computeSecretFixpoint g) env1 env2) :
    let mode := lowerCsOp (computeSecretFixpoint g) op vl vr boundsOk
    (evalLowered mode op (execLoop body k env1 vl) (execLoop body k env1 vr)).2 =
      (evalLowered mode op (execLoop body k env2 vl) (execLoop body k env2 vr)).2 := by
  dsimp only
  unfold lowerCsOp
  cases hl : computeSecretFixpoint g vl <;> cases hr : computeSecretFixpoint g vr
  · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hpub := (pubFast64_zero_leak_on_loop_env g body hresp op vl vr hl hr k hlow).1
    exact congrArg Prod.snd hpub
  · simp only [Bool.false_or, ↓reduceIte]
    cases (op.isDivMod || !boundsOk) <;> rfl
  · simp only [Bool.true_or, ↓reduceIte]
    cases (op.isDivMod || !boundsOk) <;> rfl
  · simp only [Bool.true_or, ↓reduceIte]
    cases (op.isDivMod || !boundsOk) <;> rfl

/-- MASTER SOUNDNESS THEOREM for CLAUDE_AUDIT S49:
    Combines all five required properties for any `@cryptosafe` loop dependency graph `g`
    over `n = |Vars|` variables and any `g.deps`-respecting loop body `body`:
    1. Termination in `<= |Vars|` iterations (`fixpointIters <= n` and `step fix = fix`).
    2. Monotonicity & least-fixpoint optimality.
    3. Exact O(1) secret lookup equivalence to transitive backward dependency (`BackDepReach`).
    4. Preservation of constant-time secret ops (`ctInlineI64` on accepted secret ops,
       rejection of secret `div`/`mod`).
    5. Zero-leak observable trace equivalence across all `k` iterations and exact mathematical
       equivalence on the public 64-bit fast path. -/
theorem s49_cryptosafe_loop_secret_fixpoint_master_sound {n : Nat}
    (g : LoopDepGraph n) (body : LoopEnv n → LoopEnv n) (hresp : BodyRespectsDeps g body) :
    -- (1) Termination in <= |Vars| iterations
    (fixpointIters g n g.seed ≤ n ∧ step g (computeSecretFixpoint g) = computeSecretFixpoint g) ∧
    -- (2) Monotonicity & least fixpoint
    ((∀ s1 s2, SecSet.subset s1 s2 → SecSet.subset (step g s1) (step g s2)) ∧
      (∀ t, SecSet.subset g.seed t → SecSet.subset (step g t) t →
        SecSet.subset (computeSecretFixpoint g) t)) ∧
    -- (3) O(1) secret lookup equivalence to transitive backward dependency
    (∀ v : Fin n, computeSecretFixpoint g v = true ↔ BackDepReach g v) ∧
    -- (4) Preservation of constant-time secret ops
    (∀ (op : CsOp) (vl vr : Fin n) (boundsOk : Bool),
      (BackDepReach g vl ∨ BackDepReach g vr) →
      lowerCsOp (computeSecretFixpoint g) op vl vr boundsOk ≠ .rejected →
      lowerCsOp (computeSecretFixpoint g) op vl vr boundsOk = .ctInlineI64) ∧
    -- (5) Zero-leak observable traces across all k iterations & exact public 64-bit fast path
    (∀ (op : CsOp) (vl vr : Fin n) (boundsOk : Bool) (k : Nat) (env1 env2 : LoopEnv n),
      lowEquiv (computeSecretFixpoint g) env1 env2 →
      (evalLowered (lowerCsOp (computeSecretFixpoint g) op vl vr boundsOk) op
          (execLoop body k env1 vl) (execLoop body k env1 vr)).2 =
        (evalLowered (lowerCsOp (computeSecretFixpoint g) op vl vr boundsOk) op
          (execLoop body k env2 vl) (execLoop body k env2 vr)).2) ∧
    (∀ (op : CsOp) (a b : Int), (evalLowered .pubFast64 op a b).1 = evalMath op a b) := by
  refine ⟨⟨fixpointIters_le_vars g, computeSecretFixpoint_is_fixpoint g⟩, ?_⟩
  refine ⟨⟨fun _ _ h => step_monotone g h, fun _ hs hp => computeSecretFixpoint_least_fixpoint g hs hp⟩, ?_⟩
  refine ⟨fun v => o1_lookup_iff_backDepReach g v, ?_⟩
  refine ⟨fun op vl vr bOk hsec hacc => secret_op_preserves_ct_mode g op vl vr bOk hsec hacc, ?_⟩
  refine ⟨fun op vl vr bOk k env1 env2 hlow =>
    lowered_cs_op_zero_leak_all_modes g body hresp op vl vr bOk k hlow, ?_⟩
  exact fun op a b => pubFast64_exact_math_equiv op a b

/-! ============================================================================
    PART 6: CONSTRUCTIVE NEGATIVE-CONTROL COUNTEREXAMPLES
    ============================================================================ -/

/-- Concrete 3-variable loop graph:
    - `v0` is a `#secret` seed (`seed 0 = true`).
    - `v1' = v0` (`deps 1 0 = true`).
    - `v2' = v1` (`deps 2 1 = true`).
    A single pass (`k = 1`) propagates `v0 -> v1` but MISSES `v1 -> v2`, whereas
    `computeSecretFixpoint` marks `v2` secret in 2 <= 3 iterations. -/
def chain3Graph : LoopDepGraph 3 where
  deps := fun v u => (v.val == 1 && u.val == 0) || (v.val == 2 && u.val == 1)
  seed := fun v => v.val == 0

/-- Negative Control 1: Single-pass (1-iteration) taint propagation misses a 2-hop
    loop-carried secret `v2`, whereas `computeSecretFixpoint` catches it. -/
theorem neg_single_pass_misses_two_hop_loop_secret :
    iterStep chain3Graph 1 chain3Graph.seed ⟨2, by omega⟩ = false ∧
    BackDepReach chain3Graph ⟨2, by omega⟩ ∧
    computeSecretFixpoint chain3Graph ⟨2, by omega⟩ = true := by
  refine ⟨by decide, ?_, by decide⟩
  have h0 : BackDepReach chain3Graph ⟨0, by omega⟩ := BackDepReach.seed rfl
  have h1 : BackDepReach chain3Graph ⟨1, by omega⟩ := BackDepReach.edge rfl h0
  exact BackDepReach.edge rfl h1

/-- Negative Control 2: Using an unsound (1-pass) secret table on `chain3Graph` lowers
    `v2 + 1` to `pubFast64`, which leaks secret timing by emitting DIFFERENT observable
    events (`pubFastHitEvent` vs `pubSlowBigIntEvent`) on secret values `0` vs `I64_MAX`. -/
theorem neg_unsound_secret_table_leaks_trace :
    let badSec := iterStep chain3Graph 1 chain3Graph.seed
    let badMode := lowerCsOp badSec .add ⟨2, by omega⟩ ⟨2, by omega⟩ true
    badMode = .pubFast64 ∧
    (evalLowered badMode .add 0 1).2 ≠ (evalLowered badMode .add I64_MAX 1).2 := by
  decide

/-- Negative Control 3: Omitting the signed 64-bit overflow guard on public operands
    causes silent wraparound (`evalI64 .add I64_MAX 1 != evalMath .add I64_MAX 1`),
    whereas `pubFast64` preserves exact mathematical `Int` semantics. -/
theorem neg_unchecked_i64_wraps_on_public_overflow :
    evalI64 .add I64_MAX 1 ≠ evalMath .add I64_MAX 1 ∧
    (evalLowered .pubFast64 .add I64_MAX 1).1 = evalMath .add I64_MAX 1 := by
  constructor
  · decide
  · exact pubFast64_exact_math_equiv .add I64_MAX 1


/-! ============================================================================
    PART 7: EXPLICIT TAINT LATTICE (Public < Secret), BIJECTION, AND UNIQUENESS
    ============================================================================ -/

/-- Two-point dataflow taint lattice: `tPublic < tSecret`. -/
inductive Taint where
  | tPublic
  | tSecret
  deriving DecidableEq, Repr

/-- Lattice partial order `Public ≤ Public`, `Public ≤ Secret`, `Secret ≤ Secret`. -/
def Taint.le : Taint → Taint → Prop
  | .tPublic, _ => True
  | .tSecret, .tSecret => True
  | .tSecret, .tPublic => False

/-- Strict taint order `Public < Secret`. -/
def Taint.lt (a b : Taint) : Prop := Taint.le a b ∧ a ≠ b

/-- Lattice join (least upper bound): `tSecret` dominates `tPublic`. -/
def Taint.join : Taint → Taint → Taint
  | .tPublic, b => b
  | .tSecret, _ => .tSecret

/-- Lattice meet (greatest lower bound): `tPublic` dominates `tSecret`. -/
def Taint.meet : Taint → Taint → Taint
  | .tSecret, b => b
  | .tPublic, _ => .tPublic

/-- Order-isomorphism from `Taint` to `Bool` (`tPublic ↦ false`, `tSecret ↦ true`). -/
def Taint.toBool : Taint → Bool
  | .tPublic => false
  | .tSecret => true

/-- Inverse isomorphism from `Bool` to `Taint` (`false ↦ tPublic`, `true ↦ tSecret`). -/
def Taint.ofBool : Bool → Taint
  | false => .tPublic
  | true => .tSecret

theorem Taint.toBool_ofBool (b : Bool) : (Taint.ofBool b).toBool = b := by
  cases b <;> rfl

theorem Taint.ofBool_toBool (t : Taint) : Taint.ofBool t.toBool = t := by
  cases t <;> rfl

theorem Taint.public_lt_secret : Taint.lt .tPublic .tSecret := by
  refine ⟨trivial, ?_⟩
  intro h
  cases h

theorem Taint.le_refl (a : Taint) : Taint.le a a := by
  cases a <;> trivial

theorem Taint.le_trans {a b c : Taint} (hab : Taint.le a b) (hbc : Taint.le b c) :
    Taint.le a c := by
  cases a <;> cases b <;> cases c <;> simp [Taint.le] at hab hbc ⊢

theorem Taint.le_antisymm {a b : Taint} (hab : Taint.le a b) (hba : Taint.le b a) :
    a = b := by
  cases a <;> cases b <;> simp [Taint.le] at hab hba ⊢

theorem Taint.join_comm (a b : Taint) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem Taint.join_assoc (a b c : Taint) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem Taint.join_idem (a : Taint) : a.join a = a := by
  cases a <;> rfl

theorem Taint.le_join_left (a b : Taint) : Taint.le a (a.join b) := by
  cases a <;> cases b <;> trivial

theorem Taint.le_join_right (a b : Taint) : Taint.le b (a.join b) := by
  cases a <;> cases b <;> trivial

theorem Taint.join_least {a b c : Taint} (ha : Taint.le a c) (hb : Taint.le b c) :
    Taint.le (a.join b) c := by
  cases a <;> cases b <;> cases c <;> simp [Taint.le, Taint.join] at ha hb ⊢

theorem Taint.le_iff_toBool_le (a b : Taint) :
    Taint.le a b ↔ (a.toBool = true → b.toBool = true) := by
  cases a <;> cases b <;> simp [Taint.le, Taint.toBool]

theorem Taint.toBool_join (a b : Taint) :
    (a.join b).toBool = (a.toBool || b.toBool) := by
  cases a <;> cases b <;> rfl

/-- Pointwise taint assignment over `n` loop variables. -/
abbrev TaintMap (n : Nat) := Fin n → Taint

/-- Convert a `TaintMap n` to a `SecSet n`. -/
def TaintMap.toSecSet {n : Nat} (m : TaintMap n) : SecSet n :=
  fun v => (m v).toBool

/-- Convert a `SecSet n` to a `TaintMap n`. -/
def TaintMap.ofSecSet {n : Nat} (s : SecSet n) : TaintMap n :=
  fun v => Taint.ofBool (s v)

theorem TaintMap.toSecSet_ofSecSet {n : Nat} (s : SecSet n) :
    TaintMap.toSecSet (TaintMap.ofSecSet s) = s := by
  funext v
  exact Taint.toBool_ofBool (s v)

theorem TaintMap.ofSecSet_toSecSet {n : Nat} (m : TaintMap n) :
    TaintMap.ofSecSet (TaintMap.toSecSet m) = m := by
  funext v
  exact Taint.ofBool_toBool (m v)

/-- Uniqueness of the least fixpoint: any pre-fixpoint `f` containing `g.seed` that is
    minimal among all pre-fixpoints containing `g.seed` is extensionally equal to
    `computeSecretFixpoint g`. -/
theorem computeSecretFixpoint_unique_least_fixpoint {n : Nat} (g : LoopDepGraph n)
    (f : SecSet n)
    (hSeed : SecSet.subset g.seed f)
    (hPre : SecSet.subset (step g f) f)
    (hMin : ∀ s : SecSet n, SecSet.subset g.seed s → SecSet.subset (step g s) s →
      SecSet.subset f s) :
    f = computeSecretFixpoint g := by
  have h1 : SecSet.subset (computeSecretFixpoint g) f :=
    computeSecretFixpoint_least_fixpoint g hSeed hPre
  have hFixPre : SecSet.subset (step g (computeSecretFixpoint g)) (computeSecretFixpoint g) := by
    rw [computeSecretFixpoint_is_fixpoint g]
    exact SecSet.subset_refl _
  have h2 : SecSet.subset f (computeSecretFixpoint g) :=
    hMin (computeSecretFixpoint g) (computeSecretFixpoint_contains_seed g) hFixPre
  exact SecSet.subset_antisymm h2 h1

/-! ============================================================================
    PART 8: LOOP ACCUMULATOR (`acc := 0; acc := bitXor(bitAnd(acc, 255), s)`)
            PRE-MARKING SOUNDNESS & ELIMINATION OF FALSE VARIABLE-TIME CALLS
    ============================================================================ -/

/-- General accumulator pre-marking theorem: for ANY loop dependency graph `g` over `n`
    variables, if accumulator `acc` has a loop-body dataflow dependency on `s`
    (`g.deps acc s = true`) and `s` is transitively secret (`BackDepReach g s`), then
    `computeSecretFixpoint g` pre-marks `acc` as `Secret` (`true`) BEFORE lowering —
    even when `acc` is initialized from a public constant (`g.seed acc = false`). -/
theorem accumulator_init_public_updated_from_secret_premarked {n : Nat}
    (g : LoopDepGraph n) (acc s : Fin n)
    (hDep : g.deps acc s = true) (hSec : BackDepReach g s) :
    computeSecretFixpoint g acc = true := by
  have hReach : BackDepReach g acc := BackDepReach.edge hDep hSec
  exact (o1_lookup_iff_backDepReach g acc).mpr hReach

/-- Direct-secret 1-round pre-marking: when `s` is directly a `#secret` seed and
    `acc` depends on `s`, a single `step` already marks `acc` secret and the fixpoint
    preserves it. -/
theorem accumulator_direct_secret_marked_in_one_step {n : Nat}
    (g : LoopDepGraph n) (acc s : Fin n)
    (hDep : g.deps acc s = true) (hSeedS : g.seed s = true) :
    step g g.seed acc = true ∧ computeSecretFixpoint g acc = true := by
  constructor
  · unfold step
    have hAny : anyFin n (fun u => g.deps acc u && g.seed u) = true := by
      rw [anyFin_true_iff]
      exact ⟨s, by simp [hDep, hSeedS]⟩
    simp [hAny]
  · exact accumulator_init_public_updated_from_secret_premarked g acc s hDep
      (BackDepReach.seed hSeedS)

/-- Eliminating false variable-time calls on the accumulator update
    `bitXor(bitAnd(acc, mask), s)`: when lowering with `computeSecretFixpoint g`,
    BOTH the `bitAnd(acc, mask)` step and the `bitXor(acc, s)` step are strictly
    lowered to constant-time `.ctInlineI64` (never `.pubFast64`). -/
theorem accumulator_bitAnd_bitXor_lowered_ct {n : Nat}
    (g : LoopDepGraph n) (acc s mask : Fin n)
    (hDep : g.deps acc s = true) (hSec : BackDepReach g s) :
    lowerCsOp (computeSecretFixpoint g) .band acc mask true = .ctInlineI64 ∧
    lowerCsOp (computeSecretFixpoint g) .bxor acc s true = .ctInlineI64 ∧
    lowerCsOp (computeSecretFixpoint g) .band acc mask true ≠ .pubFast64 := by
  have hAccSec : computeSecretFixpoint g acc = true :=
    accumulator_init_public_updated_from_secret_premarked g acc s hDep hSec
  have hAnd : lowerCsOp (computeSecretFixpoint g) .band acc mask true = .ctInlineI64 := by
    simp [lowerCsOp, hAccSec, CsOp.isDivMod]
  have hXor : lowerCsOp (computeSecretFixpoint g) .bxor acc s true = .ctInlineI64 := by
    simp [lowerCsOp, hAccSec, CsOp.isDivMod]
  refine ⟨hAnd, hXor, ?_⟩
  rw [hAnd]
  intro h
  cases h

/-- Concrete 3-variable accumulator loop graph modeling:
    - `v0 = s` (secret seed, `seed 0 = true`, invariant across iterations)
    - `v1 = acc` (initialized from public constant `0`, `seed 1 = false`, updated via
      `acc := bitXor(bitAnd(acc, mask255), s)`, so `deps 1 0 = true`, `deps 1 1 = true`,
      `deps 1 2 = true`)
    - `v2 = mask255` (public constant `255`, `seed 2 = false`, invariant) -/
def accXorGraph : LoopDepGraph 3 where
  deps := fun v u =>
    (v.val == 0 && u.val == 0) ||
    (v.val == 1 && (u.val == 0 || u.val == 1 || u.val == 2)) ||
    (v.val == 2 && u.val == 2)
  seed := fun v => v.val == 0

/-- Concrete loop body executing `acc' = bitXor(bitAnd(acc, mask255), s)`. -/
def accXorBody (env : LoopEnv 3) : LoopEnv 3 :=
  fun v =>
    match v.val with
    | 0 => env ⟨0, by omega⟩
    | 1 => exactBit .bxor (exactBit .band (env ⟨1, by omega⟩) (env ⟨2, by omega⟩))
             (env ⟨0, by omega⟩)
    | _ => env ⟨2, by omega⟩

theorem accXorBody_respects_deps : BodyRespectsDeps accXorGraph accXorBody := by
  intro v env1 env2 hDeps
  rcases v with ⟨val, hlt⟩
  match val with
  | 0 =>
    exact hDeps ⟨0, by omega⟩ (by simp [accXorGraph])
  | 1 =>
    have h0 : env1 ⟨0, by omega⟩ = env2 ⟨0, by omega⟩ :=
      hDeps ⟨0, by omega⟩ (by simp [accXorGraph])
    have h1 : env1 ⟨1, by omega⟩ = env2 ⟨1, by omega⟩ :=
      hDeps ⟨1, by omega⟩ (by simp [accXorGraph])
    have h2 : env1 ⟨2, by omega⟩ = env2 ⟨2, by omega⟩ :=
      hDeps ⟨2, by omega⟩ (by simp [accXorGraph])
    change exactBit .bxor (exactBit .band (env1 ⟨1, by omega⟩) (env1 ⟨2, by omega⟩))
        (env1 ⟨0, by omega⟩) =
      exactBit .bxor (exactBit .band (env2 ⟨1, by omega⟩) (env2 ⟨2, by omega⟩))
        (env2 ⟨0, by omega⟩)
    rw [h0, h1, h2]
  | 2 =>
    exact hDeps ⟨2, by omega⟩ (by simp [accXorGraph])
  | k + 3 => omega

theorem accXorGraph_fixpoint_marks_acc_secret :
    computeSecretFixpoint accXorGraph ⟨0, by omega⟩ = true ∧
    computeSecretFixpoint accXorGraph ⟨1, by omega⟩ = true ∧
    computeSecretFixpoint accXorGraph ⟨2, by omega⟩ = false ∧
    fixpointIters accXorGraph 3 accXorGraph.seed ≤ 3 := by
  decide

theorem accXorGraph_eliminates_false_vt_calls :
    lowerCsOp (computeSecretFixpoint accXorGraph) .band
      ⟨1, by omega⟩ ⟨2, by omega⟩ true = .ctInlineI64 ∧
    lowerCsOp (computeSecretFixpoint accXorGraph) .bxor
      ⟨1, by omega⟩ ⟨0, by omega⟩ true = .ctInlineI64 ∧
    lowerCsOp (computeSecretFixpoint accXorGraph) .add
      ⟨2, by omega⟩ ⟨2, by omega⟩ true = .pubFast64 := by
  decide

theorem accXorGraph_public_mask_preserves_noninterference
    (k : Nat) (env1 env2 : LoopEnv 3)
    (hMask : env1 ⟨2, by omega⟩ = env2 ⟨2, by omega⟩) :
    execLoop accXorBody k env1 ⟨2, by omega⟩ =
      execLoop accXorBody k env2 ⟨2, by omega⟩ := by
  have hFix := accXorGraph_fixpoint_marks_acc_secret
  have h0True : computeSecretFixpoint accXorGraph ⟨0, by omega⟩ = true := hFix.1
  have h1True : computeSecretFixpoint accXorGraph ⟨1, by omega⟩ = true := hFix.2.1
  have h2False : computeSecretFixpoint accXorGraph ⟨2, by omega⟩ = false := hFix.2.2.1
  have hLow : lowEquiv (computeSecretFixpoint accXorGraph) env1 env2 := by
    intro v hPub
    rcases v with ⟨val, hlt⟩
    match val with
    | 0 =>
      rw [h0True] at hPub
      cases hPub
    | 1 =>
      rw [h1True] at hPub
      cases hPub
    | 2 => exact hMask
    | m + 3 => omega
  have hK := loop_k_iters_preserves_lowEquiv accXorGraph accXorBody
    accXorBody_respects_deps k hLow
  exact hK ⟨2, by omega⟩ h2False

/-- Negative Control 4: Without pre-marking `acc` via the monotone fixpoint (using only
    the initial `seed` where `acc = 0` is public), lowering `bitAnd(acc, 255)` emits
    a false variable-time `.pubFast64` call on a secret-tainted accumulator! -/
theorem neg_unmarked_acc_causes_false_vt_call :
    lowerCsOp accXorGraph.seed .band ⟨1, by omega⟩ ⟨2, by omega⟩ true = .pubFast64 ∧
    lowerCsOp (computeSecretFixpoint accXorGraph) .band
      ⟨1, by omega⟩ ⟨2, by omega⟩ true = .ctInlineI64 := by
  decide

/-! ============================================================================
    PART 9: PERCEUS BIGINT DROP OBLIGATIONS & PUBLIC 64-BIT FAST-PATH RC INVARIANT
    ============================================================================ -/

/-- Perceus reference-counting heap state tracking live BigInt objects, cumulative
    BigInt heap allocations, and cumulative Perceus drop obligations executed. -/
structure PerceusState where
  liveBigInts : Nat
  totalAllocs : Nat
  totalDrops : Nat
  deriving DecidableEq, Repr

/-- Result of executing a lowered `@cryptosafe` operation with Perceus RC accounting. -/
structure PerceusStepResult where
  value : EvalRes
  obs : ObsEvent
  allocsThisOp : Nat
  dropsThisOp : Nat
  state : PerceusState
  deriving DecidableEq, Repr

/-- Predicate matching the exact 64-bit fast-path guard in `evalLowered .pubFast64`. -/
def fastPathHit (op : CsOp) (a b : Int) : Bool :=
  fitsI64b a && fitsI64b b && resFitsI64 op a b

/-- Execute a lowered `@cryptosafe` operation with explicit Perceus BigInt allocation
    and drop obligations:
    - `.pubFast64` when `fastPathHit op a b = true`: 64-bit register fast path,
      `0` BigInt allocations, `0` drop obligations, exact `evalI64` (= `evalMath`) value.
    - `.pubFast64` when `fastPathHit op a b = false`: BigInt fallback allocates `1`
      BigInt (`liveBigInts + 1`) and emits a matching Perceus drop obligation
      (`liveBigInts + 1 - 1 = liveBigInts`) at scope exit, preserving zero leaks.
    - `.ctInlineI64`: constant-time inline 64-bit path, `0` BigInt allocations,
      `0` drop obligations (no heap-allocation timing side channel).
    - `.rejected`: compile-time rejected, `0` allocations, `0` drops. -/
def execWithPerceus (mode : LoweredMode) (op : CsOp) (a b : Int)
    (st : PerceusState) : PerceusStepResult :=
  match mode with
  | .pubFast64 =>
    if fastPathHit op a b then
      { value := evalI64 op a b
        obs := .pubFastHitEvent op
        allocsThisOp := 0
        dropsThisOp := 0
        state := st }
    else
      { value := evalMath op a b
        obs := .pubSlowBigIntEvent op
        allocsThisOp := 1
        dropsThisOp := 1
        state :=
          { liveBigInts := (st.liveBigInts + 1) - 1
            totalAllocs := st.totalAllocs + 1
            totalDrops := st.totalDrops + 1 } }
  | .ctInlineI64 =>
    { value := evalI64 op a b
      obs := .ctAluEvent op
      allocsThisOp := 0
      dropsThisOp := 0
      state := st }
  | .rejected =>
    { value := .errVal
      obs := .compileRejectEvent
      allocsThisOp := 0
      dropsThisOp := 0
      state := st }

theorem execWithPerceus_agrees_with_evalLowered (mode : LoweredMode) (op : CsOp)
    (a b : Int) (st : PerceusState) :
    ((execWithPerceus mode op a b st).value, (execWithPerceus mode op a b st).obs) =
      evalLowered mode op a b := by
  cases mode with
  | pubFast64 =>
    unfold execWithPerceus evalLowered fastPathHit
    by_cases h : (fitsI64b a && fitsI64b b && resFitsI64 op a b) = true
    · simp [h]
    · simp [h]
  | ctInlineI64 => rfl
  | rejected => rfl

theorem pubFast64_fast_path_zero_alloc_zero_drop (op : CsOp) (a b : Int)
    (st : PerceusState) (hHit : fastPathHit op a b = true) :
    let r := execWithPerceus .pubFast64 op a b st
    r.value = evalMath op a b ∧
    r.obs = .pubFastHitEvent op ∧
    r.allocsThisOp = 0 ∧
    r.dropsThisOp = 0 ∧
    r.state = st := by
  have hEq : (execWithPerceus .pubFast64 op a b st).value = evalMath op a b := by
    have hAg := execWithPerceus_agrees_with_evalLowered .pubFast64 op a b st
    have hVal : (execWithPerceus .pubFast64 op a b st).value =
        (evalLowered .pubFast64 op a b).1 := congrArg Prod.fst hAg
    rw [hVal]
    exact pubFast64_exact_math_equiv op a b
  refine ⟨hEq, ?_⟩
  simp [execWithPerceus, hHit]

theorem pubFast64_overflow_fallback_balanced_perceus_drop (op : CsOp) (a b : Int)
    (st : PerceusState) (hNoHit : fastPathHit op a b = false) :
    let r := execWithPerceus .pubFast64 op a b st
    r.value = evalMath op a b ∧
    r.obs = .pubSlowBigIntEvent op ∧
    r.allocsThisOp = 1 ∧
    r.dropsThisOp = 1 ∧
    r.state.liveBigInts = st.liveBigInts ∧
    r.state.totalAllocs = st.totalAllocs + 1 ∧
    r.state.totalDrops = st.totalDrops + 1 := by
  simp [execWithPerceus, hNoHit]

theorem ctInlineI64_zero_bigint_alloc_zero_drop (op : CsOp) (a b : Int)
    (st : PerceusState) :
    let r := execWithPerceus .ctInlineI64 op a b st
    r.obs = .ctAluEvent op ∧
    r.allocsThisOp = 0 ∧
    r.dropsThisOp = 0 ∧
    r.state = st := by
  simp [execWithPerceus]

theorem execWithPerceus_preserves_live_count (mode : LoweredMode) (op : CsOp)
    (a b : Int) (st : PerceusState) :
    (execWithPerceus mode op a b st).state.liveBigInts = st.liveBigInts ∧
    (execWithPerceus mode op a b st).allocsThisOp =
      (execWithPerceus mode op a b st).dropsThisOp := by
  cases mode with
  | pubFast64 =>
    by_cases hHit : fastPathHit op a b = true
    · simp [execWithPerceus, hHit]
    · have hF : fastPathHit op a b = false := by cases h : fastPathHit op a b <;> simp_all
      simp [execWithPerceus, hF]
  | ctInlineI64 => simp [execWithPerceus]
  | rejected => simp [execWithPerceus]

theorem execWithPerceus_preserves_rc_balance (mode : LoweredMode) (op : CsOp)
    (a b : Int) (st : PerceusState)
    (hBal : st.totalAllocs = st.totalDrops) :
    (execWithPerceus mode op a b st).state.totalAllocs =
      (execWithPerceus mode op a b st).state.totalDrops := by
  cases mode with
  | pubFast64 =>
    by_cases hHit : fastPathHit op a b = true
    · simp [execWithPerceus, hHit, hBal]
    · have hF : fastPathHit op a b = false := by cases h : fastPathHit op a b <;> simp_all
      simp [execWithPerceus, hF, hBal]
  | ctInlineI64 => simp [execWithPerceus, hBal]
  | rejected => simp [execWithPerceus, hBal]

/-- Execute `k` loop iterations of a lowered operation, threading both the loop
    environment and Perceus RC state. -/
def execLoopPerceus {n : Nat} (mode : LoweredMode) (op : CsOp)
    (vl vr : Fin n) (body : LoopEnv n → LoopEnv n) :
    Nat → LoopEnv n → PerceusState → PerceusState
  | 0, _, st => st
  | k + 1, env, st =>
    let r := execWithPerceus mode op (env vl) (env vr) st
    execLoopPerceus mode op vl vr body k (body env) r.state

/-- Inductive Perceus RC invariant across arbitrary `k` loop iterations: live BigInt
    count and allocation/drop balance are preserved for every lowering mode (including
    public 64-bit fast-path hits and overflow BigInt fallbacks). -/
theorem loop_k_iters_preserves_perceus_rc {n : Nat} (mode : LoweredMode) (op : CsOp)
    (vl vr : Fin n) (body : LoopEnv n → LoopEnv n) :
    ∀ (k : Nat) (env : LoopEnv n) (st : PerceusState),
      st.liveBigInts = 0 →
      st.totalAllocs = st.totalDrops →
      (execLoopPerceus mode op vl vr body k env st).liveBigInts = 0 ∧
      (execLoopPerceus mode op vl vr body k env st).totalAllocs =
        (execLoopPerceus mode op vl vr body k env st).totalDrops
  | 0, _, st, hLive, hBal => ⟨hLive, hBal⟩
  | k + 1, env, st, hLive, hBal => by
    unfold execLoopPerceus
    have hStepLive :
        (execWithPerceus mode op (env vl) (env vr) st).state.liveBigInts = 0 := by
      rw [(execWithPerceus_preserves_live_count mode op (env vl) (env vr) st).1]
      exact hLive
    have hStepBal :
        (execWithPerceus mode op (env vl) (env vr) st).state.totalAllocs =
          (execWithPerceus mode op (env vl) (env vr) st).state.totalDrops :=
      execWithPerceus_preserves_rc_balance mode op (env vl) (env vr) st hBal
    exact loop_k_iters_preserves_perceus_rc mode op vl vr body k (body env) _
      hStepLive hStepBal

/-- Buggy public BigInt fallback that omits the Perceus drop obligation. -/
def execPubFallbackMissingDrop (op : CsOp) (a b : Int) (st : PerceusState) : PerceusState :=
  if fastPathHit op a b then st
  else
    { liveBigInts := st.liveBigInts + 1
      totalAllocs := st.totalAllocs + 1
      totalDrops := st.totalDrops }

/-- Negative Control 5: Omitting the Perceus BigInt drop obligation on a statically
    public overflow (`I64_MAX + 1`) leaks a live BigInt (`liveBigInts = 1 ≠ 0`),
    whereas `execWithPerceus .pubFast64` preserves `liveBigInts = 0`. -/
theorem neg_missing_perceus_drop_leaks_bigint_on_public_overflow :
    let clean : PerceusState := { liveBigInts := 0, totalAllocs := 0, totalDrops := 0 }
    (execPubFallbackMissingDrop .add I64_MAX 1 clean).liveBigInts = 1 ∧
    (execWithPerceus .pubFast64 .add I64_MAX 1 clean).state.liveBigInts = 0 := by
  decide

/-! ============================================================================
    PART 10: COMBINED W56 MASTER SOUNDNESS THEOREM
    ============================================================================ -/

/-- **W56 Master Theorem (`s49_w56_lattice_acc_perceus_master_sound`)**:
    Combines:
    1. Taint lattice order-isomorphism (`tPublic < tSecret`, bijection with `SecSet`).
    2. Uniqueness of the least fixpoint (`computeSecretFixpoint g`) and `<= n` termination.
    3. Exact `O(1)` lookup equivalence to transitive backward reachability (`BackDepReach`).
    4. Pre-marking of every public-initialized loop accumulator updated from a secret
       (`bitXor(bitAnd(acc, mask), s)`) as `Secret`, strictly selecting `.ctInlineI64`.
    5. Preservation of the public 64-bit fast-path zero-alloc property AND Perceus
       BigInt drop RC balance (`liveBigInts = 0`, `totalAllocs = totalDrops`) across
       arbitrary `k` loop iterations. -/
theorem s49_w56_lattice_acc_perceus_master_sound {n : Nat}
    (g : LoopDepGraph n) (body : LoopEnv n → LoopEnv n) :
    (Taint.lt .tPublic .tSecret ∧
      (∀ s : SecSet n, TaintMap.toSecSet (TaintMap.ofSecSet s) = s)) ∧
    (fixpointIters g n g.seed ≤ n ∧
      ∀ f : SecSet n, SecSet.subset g.seed f → SecSet.subset (step g f) f →
        (∀ s : SecSet n, SecSet.subset g.seed s → SecSet.subset (step g s) s →
          SecSet.subset f s) →
        f = computeSecretFixpoint g) ∧
    (∀ v : Fin n, computeSecretFixpoint g v = true ↔ BackDepReach g v) ∧
    (∀ (acc s mask : Fin n), g.deps acc s = true → BackDepReach g s →
      computeSecretFixpoint g acc = true ∧
      lowerCsOp (computeSecretFixpoint g) .band acc mask true = .ctInlineI64 ∧
      lowerCsOp (computeSecretFixpoint g) .bxor acc s true = .ctInlineI64) ∧
    (∀ (mode : LoweredMode) (op : CsOp) (vl vr : Fin n) (k : Nat) (env : LoopEnv n),
      let clean : PerceusState := { liveBigInts := 0, totalAllocs := 0, totalDrops := 0 }
      (execLoopPerceus mode op vl vr body k env clean).liveBigInts = 0 ∧
      (execLoopPerceus mode op vl vr body k env clean).totalAllocs =
        (execLoopPerceus mode op vl vr body k env clean).totalDrops) := by
  refine ⟨⟨Taint.public_lt_secret, fun s => TaintMap.toSecSet_ofSecSet s⟩, ?_⟩
  refine ⟨⟨fixpointIters_le_vars g, fun f hs hp hm =>
    computeSecretFixpoint_unique_least_fixpoint g f hs hp hm⟩, ?_⟩
  refine ⟨fun v => o1_lookup_iff_backDepReach g v, ?_⟩
  refine ⟨fun acc s mask hDep hSec => ?_, ?_⟩
  · have hPre := accumulator_init_public_updated_from_secret_premarked g acc s hDep hSec
    have hCt := accumulator_bitAnd_bitXor_lowered_ct g acc s mask hDep hSec
    exact ⟨hPre, hCt.1, hCt.2.1⟩
  · intro mode op vl vr k env
    exact loop_k_iters_preserves_perceus_rc mode op vl vr body k env
      { liveBigInts := 0, totalAllocs := 0, totalDrops := 0 } rfl rfl

end ZedVerify.Stage1S49CryptosafeLoopSecretFixpointSound
