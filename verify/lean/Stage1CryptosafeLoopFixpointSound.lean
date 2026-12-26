/-
  Stage1CryptosafeLoopFixpointSound.lean — Zero-trust Lean 4.36.0 proof for
  S49 `@cryptosafe` Loop-Variable Secret Fixpoint & Public Fast-Path Soundness.

  Formalizes and proves:
  1. Two-point security lattice (`SecLevel`: `pub < sec`) and finite taint maps
     (`TaintEnv n := Fin n → SecLevel`) with exact secret cardinality and strict growth.
  2. Loop-carried PHI dependency graphs (`LoopPhiGraph n`), monotone/extensive taint
     transfer (`phiStep`), iterated transfer (`iterPhiStep`), and early-stopping worklist
     fixpoint (`leastSecretFixpoint`):
     - Monotonicity, extensivity, and termination in `≤ n` iterations.
     - Least fixpoint optimality and uniqueness among all pre-fixpoints.
     - Exact equivalence to transitive secret-cone reachability (`InSecretCone`).
  3. Inductive `k`-iteration loop non-interference for variables outside the secret cone.
  4. `@cryptosafe` arithmetic lowering (`lowerCsArith`):
     - Bounded public arithmetic outside the secret cone takes `.pubFastI64` with zero
       secret leakage and exact `Int` semantics; unbounded public ops take `.pubBigIntChecked`.
     - Secret-cone ops never take public paths, reject `div`/`mod`, and emit
       secret-independent constant-time traces on `.ctInlineI64`.
  5. BigInt reference-count (RC) balance on public allocations inside `@cryptosafe`
     (`live = 0`, `allocs = drops` across arbitrary `k` loop iterations).
  6. Combined master soundness theorem and 5 constructive negative counterexamples.

  Standalone zero-trust Lean 4.36.0 proof (Core `Init` only, zero external imports).
-/

namespace ZedVerify.Stage1CryptosafeLoopFixpointSound

/-! === PART 1: TWO-POINT SECURITY LATTICE & FINITE TAINT MAPS === -/

/-- Two-point information-flow security lattice for `@cryptosafe` variables. -/
inductive SecLevel where
  | pub : SecLevel
  | sec : SecLevel
  deriving DecidableEq, Repr

/-- Lattice join: secret dominates public. -/
def SecLevel.join : SecLevel → SecLevel → SecLevel
  | .pub, b => b
  | .sec, _ => .sec

/-- Lattice partial order: `pub ≤ pub`, `pub ≤ sec`, `sec ≤ sec`. -/
def SecLevel.le : SecLevel → SecLevel → Prop
  | .pub, _ => True
  | .sec, .sec => True
  | .sec, .pub => False

theorem SecLevel.join_comm (a b : SecLevel) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem SecLevel.join_assoc (a b c : SecLevel) :
    (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem SecLevel.le_refl (a : SecLevel) : a.le a := by
  cases a <;> trivial

theorem SecLevel.le_trans {a b c : SecLevel} (hab : a.le b) (hbc : b.le c) : a.le c := by
  cases a <;> cases b <;> cases c <;> simp_all [SecLevel.le]

theorem SecLevel.le_antisymm {a b : SecLevel} (hab : a.le b) (hba : b.le a) : a = b := by
  cases a <;> cases b <;> simp_all [SecLevel.le]

theorem SecLevel.le_join_left (a b : SecLevel) : a.le (a.join b) := by
  cases a <;> cases b <;> trivial

theorem SecLevel.join_mono {a₁ a₂ b₁ b₂ : SecLevel} (ha : a₁.le a₂) (hb : b₁.le b₂) :
    (a₁.join b₁).le (a₂.join b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all [SecLevel.join, SecLevel.le]

/-- Taint assignment mapping each of `n` loop variables to `SecLevel`. -/
abbrev TaintEnv (n : Nat) := Fin n → SecLevel

/-- Pointwise lattice order on taint assignments. -/
def TaintEnv.le {n : Nat} (e₁ e₂ : TaintEnv n) : Prop :=
  ∀ v : Fin n, (e₁ v).le (e₂ v)

theorem TaintEnv.le_refl {n : Nat} (e : TaintEnv n) : TaintEnv.le e e :=
  fun v => SecLevel.le_refl (e v)

theorem TaintEnv.le_trans {n : Nat} {e₁ e₂ e₃ : TaintEnv n}
    (h₁₂ : TaintEnv.le e₁ e₂) (h₂₃ : TaintEnv.le e₂ e₃) : TaintEnv.le e₁ e₃ :=
  fun v => SecLevel.le_trans (h₁₂ v) (h₂₃ v)

theorem TaintEnv.le_antisymm {n : Nat} {e₁ e₂ : TaintEnv n}
    (h₁₂ : TaintEnv.le e₁ e₂) (h₂₁ : TaintEnv.le e₂ e₁) : e₁ = e₂ :=
  funext fun v => SecLevel.le_antisymm (h₁₂ v) (h₂₁ v)

/-- Counts secret variables in indices `0 .. k - 1`. -/
def countSecAux (n : Nat) (e : TaintEnv n) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk =>
    (if e ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ = .sec then 1 else 0) +
      countSecAux n e k (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk))

/-- Total number of variables currently marked `.sec` in `e`. -/
def countSec {n : Nat} (e : TaintEnv n) : Nat :=
  countSecAux n e n (Nat.le_refl n)

private theorem countSecAux_le (n : Nat) (e : TaintEnv n) :
    ∀ (k : Nat) (hk : k ≤ n), countSecAux n e k hk ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    unfold countSecAux
    have ih := countSecAux_le n e k (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk))
    split <;> omega

/-- **Theorem 1**: The secret count of any taint environment over `n` variables is at most `n`. -/
theorem countSec_le_n {n : Nat} (e : TaintEnv n) : countSec e ≤ n :=
  countSecAux_le n e n (Nat.le_refl n)

private theorem countSecAux_mono (n : Nat) (e₁ e₂ : TaintEnv n) (hle : TaintEnv.le e₁ e₂) :
    ∀ (k : Nat) (hk : k ≤ n), countSecAux n e₁ k hk ≤ countSecAux n e₂ k hk
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    unfold countSecAux
    have ih := countSecAux_mono n e₁ e₂ hle k
      (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk))
    have hv := hle ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩
    cases h1 : e₁ ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ <;>
      cases h2 : e₂ ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ <;>
      simp_all [SecLevel.le] <;> omega

/-- **Theorem 2**: Secret cardinality is monotone with respect to `TaintEnv.le`. -/
theorem countSec_mono {n : Nat} {e₁ e₂ : TaintEnv n} (hle : TaintEnv.le e₁ e₂) :
    countSec e₁ ≤ countSec e₂ :=
  countSecAux_mono n e₁ e₂ hle n (Nat.le_refl n)

private theorem countSecAux_strict (n : Nat) (e₁ e₂ : TaintEnv n) (hle : TaintEnv.le e₁ e₂) :
    ∀ (k : Nat) (hk : k ≤ n) (v : Fin n),
      v.val < k → e₁ v = .pub → e₂ v = .sec →
      countSecAux n e₁ k hk < countSecAux n e₂ k hk
  | 0, _, v, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | k + 1, hk, v, hlt, hp, hs => by
    unfold countSecAux
    have hk' : k ≤ n := Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)
    by_cases heq : v.val = k
    · have hveq : v = ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ := Fin.ext heq
      have hmono := countSecAux_mono n e₁ e₂ hle k hk'
      rw [← hveq, hp, hs]
      simp only [reduceCtorEq, ↓reduceIte]
      omega
    · have hvlt : v.val < k := by omega
      have ih := countSecAux_strict n e₁ e₂ hle k hk' v hvlt hp hs
      have hv := hle ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩
      cases h1 : e₁ ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ <;>
        cases h2 : e₂ ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ <;>
        simp_all [SecLevel.le] <;> omega

/-- **Theorem 3**: Any strict increase in taint strictly increases `countSec`. -/
theorem countSec_strict_of_strict_le {n : Nat} {e₁ e₂ : TaintEnv n}
    (hle : TaintEnv.le e₁ e₂) (hne : e₁ ≠ e₂) :
    countSec e₁ < countSec e₂ := by
  have hex : ∃ v : Fin n, e₁ v ≠ e₂ v := by
    by_cases h : ∀ v : Fin n, e₁ v = e₂ v
    · exact absurd (funext h) hne
    · exact Classical.not_forall.mp h
  rcases hex with ⟨v, hvne⟩
  have hvle := hle v
  cases h1 : e₁ v <;> cases h2 : e₂ v <;> simp_all [SecLevel.le]
  exact countSecAux_strict n e₁ e₂ hle n (Nat.le_refl n) v v.isLt h1 h2

/-- Computable boolean equality on `TaintEnv n`. -/
def taintEnvEqAux (n : Nat) (e₁ e₂ : TaintEnv n) : (k : Nat) → k ≤ n → Bool
  | 0, _ => true
  | k + 1, hk =>
    decide (e₁ ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ =
      e₂ ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩) &&
      taintEnvEqAux n e₁ e₂ k (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk))

def taintEnvEqBool {n : Nat} (e₁ e₂ : TaintEnv n) : Bool :=
  taintEnvEqAux n e₁ e₂ n (Nat.le_refl n)

private theorem taintEnvEqAux_iff (n : Nat) (e₁ e₂ : TaintEnv n) :
    ∀ (k : Nat) (hk : k ≤ n),
      taintEnvEqAux n e₁ e₂ k hk = true ↔ ∀ v : Fin n, v.val < k → e₁ v = e₂ v
  | 0, _ => ⟨fun _ v hv => absurd hv (Nat.not_lt_zero _), fun _ => rfl⟩
  | k + 1, hk => by
    unfold taintEnvEqAux
    have hk' : k ≤ n := Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)
    rw [Bool.and_eq_true, decide_eq_true_eq, taintEnvEqAux_iff n e₁ e₂ k hk']
    constructor
    · rintro ⟨hcur, hrest⟩ v hv
      by_cases heq : v.val = k
      · have hveq : v = ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ := Fin.ext heq
        rw [hveq]; exact hcur
      · exact hrest v (by omega)
    · intro hall
      exact ⟨hall ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ (Nat.lt_succ_self k),
        fun v hv => hall v (Nat.lt_trans hv (Nat.lt_succ_self k))⟩

theorem taintEnvEqBool_iff {n : Nat} (e₁ e₂ : TaintEnv n) :
    taintEnvEqBool e₁ e₂ = true ↔ e₁ = e₂ := by
  unfold taintEnvEqBool
  rw [taintEnvEqAux_iff]
  exact ⟨fun h => funext fun v => h v v.isLt, fun h v _ => by rw [h]⟩

/-! === PART 2: LOOP-CARRIED PHI GRAPH & ITERATIVE LEAST FIXPOINT === -/

/-- Loop-carried PHI dependency graph over `n` loop variables. -/
structure LoopPhiGraph (n : Nat) where
  initTaint : TaintEnv n
  phiDeps : Fin n → List (Fin n)

/-- Joins the taint levels of all dependencies in `deps`. -/
def listJoinTaint {n : Nat} (e : TaintEnv n) : List (Fin n) → SecLevel
  | [] => .pub
  | u :: rest => (e u).join (listJoinTaint e rest)

theorem listJoinTaint_eq_sec_iff {n : Nat} (e : TaintEnv n) :
    ∀ (deps : List (Fin n)), listJoinTaint e deps = .sec ↔ ∃ u ∈ deps, e u = .sec
  | [] => by simp [listJoinTaint]
  | u :: rest => by
    simp only [listJoinTaint, List.mem_cons, exists_eq_or_imp]
    cases hu : e u
    · simp only [SecLevel.join, reduceCtorEq, false_or]
      exact listJoinTaint_eq_sec_iff e rest
    · simp [SecLevel.join]

theorem listJoinTaint_mono {n : Nat} {e₁ e₂ : TaintEnv n} (hle : TaintEnv.le e₁ e₂) :
    ∀ (deps : List (Fin n)), (listJoinTaint e₁ deps).le (listJoinTaint e₂ deps)
  | [] => SecLevel.le_refl .pub
  | u :: rest => SecLevel.join_mono (hle u) (listJoinTaint_mono hle rest)

/-- One iteration of loop-carried PHI taint propagation. -/
def phiStep {n : Nat} (g : LoopPhiGraph n) (e : TaintEnv n) : TaintEnv n :=
  fun v => (e v).join (listJoinTaint e (g.phiDeps v))

/-- Iterates `phiStep` exactly `k` times from `e`. -/
def iterPhiStep {n : Nat} (g : LoopPhiGraph n) : Nat → TaintEnv n → TaintEnv n
  | 0, e => e
  | k + 1, e => iterPhiStep g k (phiStep g e)

/-- Early-stopping fixpoint driver (stops once `phiStep g cur = cur`). -/
def fixpointRun {n : Nat} (g : LoopPhiGraph n) : Nat → TaintEnv n → TaintEnv n
  | 0, cur => cur
  | fuel + 1, cur =>
    if taintEnvEqBool cur (phiStep g cur) then cur else fixpointRun g fuel (phiStep g cur)

/-- Counts iterations performed by `fixpointRun` before convergence. -/
def fixpointSteps {n : Nat} (g : LoopPhiGraph n) : Nat → TaintEnv n → Nat
  | 0, _ => 0
  | fuel + 1, cur =>
    if taintEnvEqBool cur (phiStep g cur) then 0 else 1 + fixpointSteps g fuel (phiStep g cur)

/-- Pre-lowering least secret fixpoint over loop-carried PHIs. -/
def leastSecretFixpoint {n : Nat} (g : LoopPhiGraph n) : TaintEnv n :=
  fixpointRun g n g.initTaint

/-- **Theorem 4**: `phiStep` is extensive (never demotes `.sec` to `.pub`). -/
theorem phiStep_extensive {n : Nat} (g : LoopPhiGraph n) (e : TaintEnv n) :
    TaintEnv.le e (phiStep g e) :=
  fun v => SecLevel.le_join_left (e v) (listJoinTaint e (g.phiDeps v))

/-- **Theorem 5**: `phiStep` is monotone over `TaintEnv.le`. -/
theorem phiStep_monotone {n : Nat} (g : LoopPhiGraph n) {e₁ e₂ : TaintEnv n}
    (hle : TaintEnv.le e₁ e₂) :
    TaintEnv.le (phiStep g e₁) (phiStep g e₂) :=
  fun v => SecLevel.join_mono (hle v) (listJoinTaint_mono hle (g.phiDeps v))

theorem iterPhiStep_succ_right {n : Nat} (g : LoopPhiGraph n) (k : Nat) (e : TaintEnv n) :
    iterPhiStep g (k + 1) e = phiStep g (iterPhiStep g k e) := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih => exact ih (phiStep g e)

theorem iterPhiStep_fixpoint {n : Nat} (g : LoopPhiGraph n) {e : TaintEnv n}
    (hfix : phiStep g e = e) :
    ∀ k : Nat, iterPhiStep g k e = e
  | 0 => rfl
  | k + 1 => by simp only [iterPhiStep, hfix]; exact iterPhiStep_fixpoint g hfix k

/-- **Theorem 6**: `iterPhiStep` is monotone in the iteration count `k`. -/
theorem iterPhiStep_monotone_steps {n : Nat} (g : LoopPhiGraph n) (e : TaintEnv n)
    {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) :
    TaintEnv.le (iterPhiStep g k₁ e) (iterPhiStep g k₂ e) := by
  induction hle with
  | refl => exact TaintEnv.le_refl _
  | @step m _ ih =>
    rw [iterPhiStep_succ_right]
    exact TaintEnv.le_trans ih (phiStep_extensive g _)

private theorem iterPhiStep_budget_converges {n : Nat} (g : LoopPhiGraph n) :
    ∀ (fuel : Nat) (e : TaintEnv n),
      n - countSec e ≤ fuel →
      phiStep g (iterPhiStep g fuel e) = iterPhiStep g fuel e
  | 0, e, hle => by
    simp only [iterPhiStep]
    by_cases heq : e = phiStep g e
    · exact heq.symm
    · have hlt := countSec_strict_of_strict_le (phiStep_extensive g e) heq
      have hcap := countSec_le_n (phiStep g e)
      omega
  | fuel + 1, e, hle => by
    by_cases heq : e = phiStep g e
    · have hfix : phiStep g e = e := heq.symm
      rw [iterPhiStep_fixpoint g hfix (fuel + 1), hfix]
    · have hlt := countSec_strict_of_strict_le (phiStep_extensive g e) heq
      have hcap := countSec_le_n (phiStep g e)
      exact iterPhiStep_budget_converges g fuel (phiStep g e) (by omega)

/-- **Theorem 7**: Iterating `phiStep` `n` times from `g.initTaint` reaches a fixpoint. -/
theorem iterPhiStep_stable_at_n {n : Nat} (g : LoopPhiGraph n) :
    phiStep g (iterPhiStep g n g.initTaint) = iterPhiStep g n g.initTaint :=
  iterPhiStep_budget_converges g n g.initTaint (Nat.sub_le n _)

private theorem fixpointRun_eq_iterPhiStep {n : Nat} (g : LoopPhiGraph n) :
    ∀ (fuel : Nat) (e : TaintEnv n), fixpointRun g fuel e = iterPhiStep g fuel e
  | 0, _ => rfl
  | fuel + 1, e => by
    unfold fixpointRun
    by_cases h : taintEnvEqBool e (phiStep g e) = true
    · simp only [h, ↓reduceIte]
      have hfix : phiStep g e = e := ((taintEnvEqBool_iff e (phiStep g e)).mp h).symm
      exact (iterPhiStep_fixpoint g hfix (fuel + 1)).symm
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact fixpointRun_eq_iterPhiStep g fuel (phiStep g e)

/-- **Theorem 8**: Early-stopping `leastSecretFixpoint` equals `iterPhiStep g n g.initTaint`
    and is a true fixpoint of `phiStep`. -/
theorem leastSecretFixpoint_is_fixpoint {n : Nat} (g : LoopPhiGraph n) :
    leastSecretFixpoint g = iterPhiStep g n g.initTaint ∧
    phiStep g (leastSecretFixpoint g) = leastSecretFixpoint g := by
  have heq : leastSecretFixpoint g = iterPhiStep g n g.initTaint :=
    fixpointRun_eq_iterPhiStep g n g.initTaint
  exact ⟨heq, by rw [heq]; exact iterPhiStep_stable_at_n g⟩

private theorem fixpointSteps_le_fuel {n : Nat} (g : LoopPhiGraph n) :
    ∀ (fuel : Nat) (e : TaintEnv n), fixpointSteps g fuel e ≤ fuel
  | 0, _ => Nat.le_refl 0
  | fuel + 1, e => by
    unfold fixpointSteps
    split
    · exact Nat.zero_le _
    · have ih := fixpointSteps_le_fuel g fuel (phiStep g e)
      omega

/-- **Theorem 9 (Termination)**: `fixpointSteps` terminates in at most `n` iterations. -/
theorem fixpointSteps_le_vars {n : Nat} (g : LoopPhiGraph n) :
    fixpointSteps g n g.initTaint ≤ n :=
  fixpointSteps_le_fuel g n g.initTaint

private theorem iterPhiStep_le_prefixpoint {n : Nat} (g : LoopPhiGraph n) (f : TaintEnv n)
    (hpre : TaintEnv.le (phiStep g f) f) :
    ∀ (k : Nat) (e : TaintEnv n), TaintEnv.le e f → TaintEnv.le (iterPhiStep g k e) f
  | 0, _, hle => hle
  | k + 1, e, hle =>
    iterPhiStep_le_prefixpoint g f hpre k (phiStep g e)
      (TaintEnv.le_trans (phiStep_monotone g hle) hpre)

/-- **Theorem 10 (Least Fixpoint Optimality & Uniqueness)**:
    `leastSecretFixpoint g` is below every pre-fixpoint above `g.initTaint`, and is unique. -/
theorem leastSecretFixpoint_is_least {n : Nat} (g : LoopPhiGraph n) (f : TaintEnv n)
    (hinit : TaintEnv.le g.initTaint f) (hpre : TaintEnv.le (phiStep g f) f) :
    TaintEnv.le (leastSecretFixpoint g) f := by
  rw [(leastSecretFixpoint_is_fixpoint g).1]
  exact iterPhiStep_le_prefixpoint g f hpre n g.initTaint hinit

theorem leastSecretFixpoint_unique {n : Nat} (g : LoopPhiGraph n) (f : TaintEnv n)
    (hinit : TaintEnv.le g.initTaint f) (hpre : TaintEnv.le (phiStep g f) f)
    (hleast : ∀ s : TaintEnv n, TaintEnv.le g.initTaint s → TaintEnv.le (phiStep g s) s →
      TaintEnv.le f s) :
    f = leastSecretFixpoint g := by
  have hfp := leastSecretFixpoint_is_fixpoint g
  have h1 := leastSecretFixpoint_is_least g f hinit hpre
  have h2 : TaintEnv.le f (leastSecretFixpoint g) := by
    apply hleast (leastSecretFixpoint g)
    · rw [hfp.1]; exact iterPhiStep_monotone_steps g g.initTaint (Nat.zero_le n)
    · rw [hfp.2]; exact TaintEnv.le_refl _
  exact TaintEnv.le_antisymm h2 h1

/-- Inductive secret cone: starts secret or transitively depends via PHI back-edges. -/
inductive InSecretCone {n : Nat} (g : LoopPhiGraph n) : Fin n → Prop where
  | seed {v : Fin n} : g.initTaint v = .sec → InSecretCone g v
  | step {v u : Fin n} : u ∈ g.phiDeps v → InSecretCone g u → InSecretCone g v

/-- **Theorem 11 (Exact Secret-Cone Equivalence)**:
    `leastSecretFixpoint g v = .sec` if and only if `InSecretCone g v`. -/
theorem leastSecretFixpoint_iff_secretCone {n : Nat} (g : LoopPhiGraph n) (v : Fin n) :
    leastSecretFixpoint g v = .sec ↔ InSecretCone g v := by
  classical
  have hfp := leastSecretFixpoint_is_fixpoint g
  constructor
  · intro hsec
    let coneEnv : TaintEnv n := fun w => if InSecretCone g w then .sec else .pub
    have hinit : TaintEnv.le g.initTaint coneEnv := by
      intro w
      cases hw : g.initTaint w
      · trivial
      · have hcone : InSecretCone g w := .seed hw
        simp only [coneEnv, hcone, ↓reduceIte]; trivial
    have hpre : TaintEnv.le (phiStep g coneEnv) coneEnv := by
      intro w
      cases hcw : phiStep g coneEnv w
      · trivial
      · unfold phiStep at hcw
        cases h1 : coneEnv w
        · simp only [h1, SecLevel.join] at hcw
          rw [listJoinTaint_eq_sec_iff] at hcw
          rcases hcw with ⟨u, huMem, huSec⟩
          have huCone : InSecretCone g u := by
            by_cases hc : InSecretCone g u
            · exact hc
            · simp [coneEnv, hc] at huSec
          have hwCone : InSecretCone g w := .step huMem huCone
          simp [coneEnv, hwCone] at h1
        · trivial
    have hle := leastSecretFixpoint_is_least g coneEnv hinit hpre v
    rw [hsec] at hle
    by_cases hc : InSecretCone g v
    · exact hc
    · simp [coneEnv, hc, SecLevel.le] at hle
  · intro hcone
    induction hcone with
    | @seed w hw =>
      have hge := iterPhiStep_monotone_steps g g.initTaint (Nat.zero_le n) w
      simp only [iterPhiStep] at hge
      rw [← hfp.1, hw] at hge
      cases hfv : leastSecretFixpoint g w <;> simp_all [SecLevel.le]
    | @step w u huMem _ ih =>
      have hstep := congrFun hfp.2 w
      rw [← hstep]
      unfold phiStep
      have hlist : listJoinTaint (leastSecretFixpoint g) (g.phiDeps w) = .sec :=
        (listJoinTaint_eq_sec_iff _ _).mpr ⟨u, huMem, ih⟩
      rw [hlist]
      cases leastSecretFixpoint g w <;> rfl

/-! === PART 3: MULTI-ITERATION LOOP NON-INTERFERENCE === -/

/-- Concrete runtime state assigning an integer value to each of `n` loop variables. -/
abbrev ValState (n : Nat) := Fin n → Int

/-- Two runtime states are low-equivalent under `t` iff they agree on all `.pub` variables. -/
def lowEquiv {n : Nat} (t : TaintEnv n) (s₁ s₂ : ValState n) : Prop :=
  ∀ v : Fin n, t v = .pub → s₁ v = s₂ v

/-- A loop body respects `g` when each variable's next value depends only on `g.phiDeps v`. -/
def RespectsPhiDeps {n : Nat} (g : LoopPhiGraph n) (body : ValState n → ValState n) : Prop :=
  ∀ (v : Fin n) (s₁ s₂ : ValState n),
    (∀ u ∈ g.phiDeps v, s₁ u = s₂ u) → body s₁ v = body s₂ v

/-- Executes `body` for `k` iterations from initial state `s`. -/
def execLoop {n : Nat} (body : ValState n → ValState n) : Nat → ValState n → ValState n
  | 0, s => s
  | k + 1, s => execLoop body k (body s)

/-- **Theorem 12**: One loop iteration preserves low-equivalence at `leastSecretFixpoint g`. -/
theorem step_preserves_lowEquiv {n : Nat} (g : LoopPhiGraph n)
    (body : ValState n → ValState n) (hresp : RespectsPhiDeps g body)
    {s₁ s₂ : ValState n} (hlow : lowEquiv (leastSecretFixpoint g) s₁ s₂) :
    lowEquiv (leastSecretFixpoint g) (body s₁) (body s₂) := by
  intro v hvPub
  apply hresp v s₁ s₂
  intro u huMem
  apply hlow u
  cases hu : leastSecretFixpoint g u
  · rfl
  · have huCone := (leastSecretFixpoint_iff_secretCone g u).mp hu
    have hvSec := (leastSecretFixpoint_iff_secretCone g v).mpr (.step huMem huCone)
    rw [hvPub] at hvSec
    exact absurd hvSec (by decide)

/-- **Theorem 13 (Inductive `k`-Iteration Non-Interference)**:
    Across arbitrary `k` iterations, all variables outside the secret cone evaluate
    identically under any two secret-varying initial states. -/
theorem loop_k_iters_noninterference {n : Nat} (g : LoopPhiGraph n)
    (body : ValState n → ValState n) (hresp : RespectsPhiDeps g body) :
    ∀ (k : Nat) (s₁ s₂ : ValState n),
      lowEquiv (leastSecretFixpoint g) s₁ s₂ →
      lowEquiv (leastSecretFixpoint g) (execLoop body k s₁) (execLoop body k s₂)
  | 0, _, _, hlow => hlow
  | k + 1, s₁, s₂, hlow =>
    loop_k_iters_noninterference g body hresp k (body s₁) (body s₂)
      (step_preserves_lowEquiv g body hresp hlow)

/-- **Theorem 14 (Secret-Cone Isolation)**:
    Any variable `v` outside `InSecretCone g` is invariant across `k` iterations under
    arbitrary perturbations of secret-cone inputs. -/
theorem outside_secretCone_invariant {n : Nat} (g : LoopPhiGraph n)
    (body : ValState n → ValState n) (hresp : RespectsPhiDeps g body)
    (k : Nat) (s₁ s₂ : ValState n) (v : Fin n)
    (hlow : lowEquiv (leastSecretFixpoint g) s₁ s₂)
    (hnotCone : ¬ InSecretCone g v) :
    execLoop body k s₁ v = execLoop body k s₂ v := by
  have hvPub : leastSecretFixpoint g v = .pub := by
    cases h : leastSecretFixpoint g v
    · rfl
    · exact absurd ((leastSecretFixpoint_iff_secretCone g v).mp h) hnotCone
  exact loop_k_iters_noninterference g body hresp k s₁ s₂ hlow v hvPub

/-! === PART 4: `@cryptosafe` PUBLIC FAST-PATH LOWERING & ZERO SECRET LEAKAGE === -/

def I64_MIN : Int := -9223372036854775808
def I64_MAX : Int := 9223372036854775807
def I64_MOD : Int := 18446744073709551616

def fitsI64 (z : Int) : Prop := I64_MIN ≤ z ∧ z ≤ I64_MAX

def wrapI64 (z : Int) : Int := ((z - I64_MIN) % I64_MOD) + I64_MIN

theorem wrapI64_eq_self {z : Int} (h : fitsI64 z) : wrapI64 z = z := by
  unfold wrapI64 I64_MIN I64_MOD
  rcases h with ⟨hlo, hhi⟩
  unfold I64_MIN at hlo; unfold I64_MAX at hhi
  have h0 : 0 ≤ z - -9223372036854775808 := by omega
  have h1 : z - -9223372036854775808 < 18446744073709551616 := by omega
  rw [Int.emod_eq_of_lt h0 h1]
  omega

/-- Arithmetic and bitwise operations lowered inside `@cryptosafe`. -/
inductive CsArithOp where
  | add | sub | mul | div | mod | band | bor | bxor | cmp
  deriving DecidableEq, Repr

def CsArithOp.isDivMod : CsArithOp → Bool
  | .div | .mod => true
  | _ => false

/-- Exact mathematical `Int` semantics for binary operations (zero-divisor yields `0`). -/
def evalMathOp : CsArithOp → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => if b = 0 then 0 else a / b
  | .mod, a, b => if b = 0 then 0 else a % b
  | .band, a, b => Int.ofNat (a.toNat &&& b.toNat)
  | .bor, a, b => Int.ofNat (a.toNat ||| b.toNat)
  | .bxor, a, b => Int.ofNat (a.toNat ^^^ b.toNat)
  | .cmp, a, b => if a < b then -1 else if a = b then 0 else 1

/-- Lowering paths selected by Stage 1 inside `@cryptosafe`. -/
inductive LowerPath where
  | ctInlineI64
  | pubFastI64
  | pubBigIntChecked
  | rejected
  deriving DecidableEq, Repr

/-- Stage 1 S49 `@cryptosafe` lowering dispatch using the pre-computed taint fixpoint. -/
def lowerCsArith {n : Nat} (t : TaintEnv n) (op : CsArithOp)
    (lhs rhs : Fin n) (boundsOk : Bool) : LowerPath :=
  match t lhs, t rhs with
  | .pub, .pub => if boundsOk then .pubFastI64 else .pubBigIntChecked
  | _, _ =>
    if op.isDivMod then .rejected
    else if boundsOk then .ctInlineI64
    else .rejected

/-- Timing/allocation observable trace of executing a lowered `@cryptosafe` operation. -/
inductive ObsTrace where
  | ctFixed (op : CsArithOp)
  | pubFast (op : CsArithOp)
  | pubBigInt (op : CsArithOp) (resultVal : Int)
  | compileRejected
  deriving DecidableEq, Repr

/-- Executes a lowered `@cryptosafe` operation, returning `(value, observableTrace)`. -/
def execCsOp (path : LowerPath) (op : CsArithOp) (a b : Int) : Option (Int × ObsTrace) :=
  match path with
  | .ctInlineI64 => some (wrapI64 (evalMathOp op a b), .ctFixed op)
  | .pubFastI64 => some (wrapI64 (evalMathOp op a b), .pubFast op)
  | .pubBigIntChecked =>
    let r := evalMathOp op a b
    some (r, .pubBigInt op r)
  | .rejected => none

/-- **Theorem 15 (Public Fast-Path Selection)**:
    Bounded arithmetic on variables outside the secret cone always takes `.pubFastI64`. -/
theorem pub_outside_cone_takes_fast_path {n : Nat} (g : LoopPhiGraph n)
    (op : CsArithOp) (lhs rhs : Fin n)
    (hL : ¬ InSecretCone g lhs) (hR : ¬ InSecretCone g rhs) :
    lowerCsArith (leastSecretFixpoint g) op lhs rhs true = .pubFastI64 := by
  have hLp : leastSecretFixpoint g lhs = .pub := by
    cases h : leastSecretFixpoint g lhs
    · rfl
    · exact absurd ((leastSecretFixpoint_iff_secretCone g lhs).mp h) hL
  have hRp : leastSecretFixpoint g rhs = .pub := by
    cases h : leastSecretFixpoint g rhs
    · rfl
    · exact absurd ((leastSecretFixpoint_iff_secretCone g rhs).mp h) hR
  simp [lowerCsArith, hLp, hRp]

/-- **Theorem 16 (Public Arithmetic Zero Secret Leakage Across `k` Iterations)**:
    Evaluating any lowered public operation outside the secret cone after `k` loop
    iterations yields identical values and identical observable traces across all
    low-equivalent initial states. -/
theorem pub_outside_cone_zero_secret_leakage {n : Nat} (g : LoopPhiGraph n)
    (body : ValState n → ValState n) (hresp : RespectsPhiDeps g body)
    (op : CsArithOp) (lhs rhs : Fin n) (boundsOk : Bool)
    (hL : ¬ InSecretCone g lhs) (hR : ¬ InSecretCone g rhs)
    (k : Nat) (s₁ s₂ : ValState n)
    (hlow : lowEquiv (leastSecretFixpoint g) s₁ s₂) :
    let path := lowerCsArith (leastSecretFixpoint g) op lhs rhs boundsOk
    execCsOp path op (execLoop body k s₁ lhs) (execLoop body k s₁ rhs) =
      execCsOp path op (execLoop body k s₂ lhs) (execLoop body k s₂ rhs) := by
  have hEqL := outside_secretCone_invariant g body hresp k s₁ s₂ lhs hlow hL
  have hEqR := outside_secretCone_invariant g body hresp k s₁ s₂ rhs hlow hR
  simp only [hEqL, hEqR]

/-- **Theorem 17 (Secret-Cone Isolation from Public Paths)**:
    If either operand is in the secret cone, lowering never selects `.pubFastI64`
    or `.pubBigIntChecked`. -/
theorem secret_cone_never_takes_pub_path {n : Nat} (g : LoopPhiGraph n)
    (op : CsArithOp) (lhs rhs : Fin n) (boundsOk : Bool)
    (hSec : InSecretCone g lhs ∨ InSecretCone g rhs) :
    lowerCsArith (leastSecretFixpoint g) op lhs rhs boundsOk ≠ .pubFastI64 ∧
    lowerCsArith (leastSecretFixpoint g) op lhs rhs boundsOk ≠ .pubBigIntChecked := by
  rcases hSec with hL | hR
  · have hLs := (leastSecretFixpoint_iff_secretCone g lhs).mpr hL
    unfold lowerCsArith; rw [hLs]
    cases op.isDivMod <;> cases boundsOk <;> simp
  · have hRs := (leastSecretFixpoint_iff_secretCone g rhs).mpr hR
    unfold lowerCsArith; rw [hRs]
    cases leastSecretFixpoint g lhs <;> cases op.isDivMod <;> cases boundsOk <;> simp

/-- **Theorem 18 (Secret `div`/`mod` Rejection)**:
    Any `div` or `mod` touching the secret cone is rejected at compile time. -/
theorem secret_div_mod_always_rejected {n : Nat} (g : LoopPhiGraph n)
    (op : CsArithOp) (lhs rhs : Fin n) (boundsOk : Bool)
    (hdm : op.isDivMod = true)
    (hSec : InSecretCone g lhs ∨ InSecretCone g rhs) :
    lowerCsArith (leastSecretFixpoint g) op lhs rhs boundsOk = .rejected := by
  rcases hSec with hL | hR
  · have hLs := (leastSecretFixpoint_iff_secretCone g lhs).mpr hL
    simp [lowerCsArith, hLs, hdm]
  · have hRs := (leastSecretFixpoint_iff_secretCone g rhs).mpr hR
    cases hL : leastSecretFixpoint g lhs <;> simp [lowerCsArith, hRs, hdm]

/-- **Theorem 19 (Constant-Time Trace Secret Independence)**:
    On `.ctInlineI64`, the observable trace depends solely on `op` and is independent
    of secret operand values. -/
theorem ct_inline_trace_secret_independent (op : CsArithOp) (a₁ b₁ a₂ b₂ : Int) :
    (execCsOp .ctInlineI64 op a₁ b₁).map Prod.snd =
      (execCsOp .ctInlineI64 op a₂ b₂).map Prod.snd := rfl

/-- **Theorem 20 (Exact Mathematical `Int` Semantics on Public Paths)**:
    Both `.pubFastI64` (under proven `fitsI64` result bounds) and `.pubBigIntChecked`
    compute exact mathematical `Int` results without silent wrap. -/
theorem pub_paths_exact_math (op : CsArithOp) (a b : Int) :
    (fitsI64 (evalMathOp op a b) →
      (execCsOp .pubFastI64 op a b).map Prod.fst = some (evalMathOp op a b)) ∧
    ((execCsOp .pubBigIntChecked op a b).map Prod.fst = some (evalMathOp op a b)) :=
  ⟨fun hfit => by simp only [execCsOp, Option.map_some, wrapI64_eq_self hfit], rfl⟩

/-! === PART 5: BIGINT RC BALANCE ON PUBLIC ALLOCATIONS INSIDE `@cryptosafe` === -/

/-- Perceus BigInt reference-count accounting state for a `@cryptosafe` loop. -/
structure BigIntRcState where
  live : Nat
  allocs : Nat
  drops : Nat
  deriving DecidableEq, Repr

def BigIntRcState.clean : BigIntRcState := { live := 0, allocs := 0, drops := 0 }

def BigIntRcState.wellFormed (st : BigIntRcState) : Prop := st.live + st.drops = st.allocs

def rcAllocBigInt (st : BigIntRcState) : BigIntRcState :=
  { live := st.live + 1, allocs := st.allocs + 1, drops := st.drops }

def rcDropBigInt (st : BigIntRcState) : BigIntRcState :=
  { live := st.live - 1, allocs := st.allocs, drops := st.drops + 1 }

/-- RC effect of executing one lowered `@cryptosafe` op with Perceus scope-exit drop. -/
def stepOpRc (path : LowerPath) (st : BigIntRcState) : BigIntRcState :=
  match path with
  | .ctInlineI64 => st
  | .pubFastI64 => st
  | .pubBigIntChecked => rcDropBigInt (rcAllocBigInt st)
  | .rejected => st

def stepBlockRc (ops : List LowerPath) (st : BigIntRcState) : BigIntRcState :=
  ops.foldl (fun acc p => stepOpRc p acc) st

def execLoopRc (ops : List LowerPath) : Nat → BigIntRcState → BigIntRcState
  | 0, st => st
  | k + 1, st => execLoopRc ops k (stepBlockRc ops st)

/-- **Theorem 21**: `.pubFastI64` performs zero BigInt allocations and zero drops. -/
theorem pub_fast_path_zero_bigint_alloc (st : BigIntRcState) :
    stepOpRc .pubFastI64 st = st := rfl

/-- **Theorem 22**: `.ctInlineI64` performs zero BigInt allocations and zero drops. -/
theorem ct_inline_zero_bigint_alloc (st : BigIntRcState) :
    stepOpRc .ctInlineI64 st = st := rfl

/-- **Theorem 23**: `.pubBigIntChecked` with Perceus `s1_int_drop` preserves `live`
    and increments both `allocs` and `drops` by 1. -/
theorem pub_bigint_checked_balanced_rc (st : BigIntRcState) :
    (stepOpRc .pubBigIntChecked st).live = st.live ∧
    (stepOpRc .pubBigIntChecked st).allocs = st.allocs + 1 ∧
    (stepOpRc .pubBigIntChecked st).drops = st.drops + 1 := by
  simp [stepOpRc, rcAllocBigInt, rcDropBigInt]

/-- **Theorem 24**: Every lowered operation preserves `live` and `wellFormed`. -/
theorem stepOpRc_preserves_balance (p : LowerPath) (st : BigIntRcState)
    (hwf : st.wellFormed) :
    (stepOpRc p st).live = st.live ∧ (stepOpRc p st).wellFormed := by
  cases p <;> simp [stepOpRc, rcAllocBigInt, rcDropBigInt, BigIntRcState.wellFormed] at hwf ⊢ <;>
    omega

/-- **Theorem 25**: Any block of lowered operations preserves `live` and `wellFormed`. -/
theorem stepBlockRc_preserves_balance :
    ∀ (ops : List LowerPath) (st : BigIntRcState),
      st.wellFormed →
      (stepBlockRc ops st).live = st.live ∧ (stepBlockRc ops st).wellFormed
  | [], st, hwf => ⟨rfl, hwf⟩
  | p :: rest, st, hwf => by
    simp only [stepBlockRc, List.foldl_cons]
    have ⟨hl1, hwf1⟩ := stepOpRc_preserves_balance p st hwf
    have ⟨hl2, hwf2⟩ := stepBlockRc_preserves_balance rest (stepOpRc p st) hwf1
    exact ⟨hl2.trans hl1, hwf2⟩

/-- **Theorem 26 (`k`-Iteration BigInt RC Balance)**:
    Across arbitrary `k` iterations of a `@cryptosafe` loop starting from clean RC state,
    `live = 0` and `allocs = drops` (zero leaks, zero double-drops). -/
theorem loop_k_iters_bigint_rc_balanced (ops : List LowerPath) (k : Nat) :
    (execLoopRc ops k BigIntRcState.clean).live = 0 ∧
    (execLoopRc ops k BigIntRcState.clean).allocs =
      (execLoopRc ops k BigIntRcState.clean).drops := by
  have hgen : ∀ (m : Nat) (st : BigIntRcState),
      st.live = 0 → st.wellFormed →
      (execLoopRc ops m st).live = 0 ∧ (execLoopRc ops m st).wellFormed := by
    intro m
    induction m with
    | zero => intro st hl hwf; exact ⟨hl, hwf⟩
    | succ m ih =>
      intro st hl hwf
      have ⟨hl1, hwf1⟩ := stepBlockRc_preserves_balance ops st hwf
      exact ih (stepBlockRc ops st) (hl1.trans hl) hwf1
  have ⟨hl, hwf⟩ := hgen k BigIntRcState.clean rfl
    (by simp [BigIntRcState.clean, BigIntRcState.wellFormed])
  unfold BigIntRcState.wellFormed at hwf
  exact ⟨hl, by omega⟩

/-! === PART 6: MASTER SOUNDNESS THEOREM & NEGATIVE COUNTEREXAMPLES === -/

/-- **Theorem 27 (Master Soundness Theorem)**:
    Combines termination (`≤ n`), fixpoint stability, exact `InSecretCone` equivalence,
    `k`-iteration non-interference, public fast-path selection, secret-cone isolation,
    secret `div`/`mod` rejection, and `k`-iteration BigInt RC balance. -/
theorem cryptosafe_loop_fixpoint_master_sound {n : Nat}
    (g : LoopPhiGraph n) (body : ValState n → ValState n) (hresp : RespectsPhiDeps g body) :
    (fixpointSteps g n g.initTaint ≤ n ∧
      phiStep g (leastSecretFixpoint g) = leastSecretFixpoint g) ∧
    (∀ v : Fin n, leastSecretFixpoint g v = .sec ↔ InSecretCone g v) ∧
    (∀ (k : Nat) (s₁ s₂ : ValState n),
      lowEquiv (leastSecretFixpoint g) s₁ s₂ →
      lowEquiv (leastSecretFixpoint g) (execLoop body k s₁) (execLoop body k s₂)) ∧
    (∀ (op : CsArithOp) (lhs rhs : Fin n),
      ¬ InSecretCone g lhs → ¬ InSecretCone g rhs →
      lowerCsArith (leastSecretFixpoint g) op lhs rhs true = .pubFastI64) ∧
    (∀ (op : CsArithOp) (lhs rhs : Fin n) (boundsOk : Bool),
      (InSecretCone g lhs ∨ InSecretCone g rhs) →
      lowerCsArith (leastSecretFixpoint g) op lhs rhs boundsOk ≠ .pubFastI64 ∧
      (op.isDivMod = true →
        lowerCsArith (leastSecretFixpoint g) op lhs rhs boundsOk = .rejected)) ∧
    (∀ (ops : List LowerPath) (k : Nat),
      (execLoopRc ops k BigIntRcState.clean).live = 0 ∧
      (execLoopRc ops k BigIntRcState.clean).allocs =
        (execLoopRc ops k BigIntRcState.clean).drops) :=
  ⟨⟨fixpointSteps_le_vars g, (leastSecretFixpoint_is_fixpoint g).2⟩,
   fun v => leastSecretFixpoint_iff_secretCone g v,
   fun k s₁ s₂ hlow => loop_k_iters_noninterference g body hresp k s₁ s₂ hlow,
   fun op lhs rhs hL hR => pub_outside_cone_takes_fast_path g op lhs rhs hL hR,
   fun op lhs rhs boundsOk hSec =>
     ⟨(secret_cone_never_takes_pub_path g op lhs rhs boundsOk hSec).1,
      fun hdm => secret_div_mod_always_rejected g op lhs rhs boundsOk hdm hSec⟩,
   fun ops k => loop_k_iters_bigint_rc_balanced ops k⟩

/-! ### Constructive Negative Counterexamples & Rejection Proofs -/

/-- 3-variable loop chain: `v0 ← v1 ← v2`, with only `v2` initially secret. -/
private def threeHopGraph : LoopPhiGraph 3 where
  initTaint := fun v => if v.val = 2 then .sec else .pub
  phiDeps := fun v =>
    match v.val with
    | 0 => [⟨1, by omega⟩]
    | 1 => [⟨2, by omega⟩]
    | _ => []

/-- **Theorem 28 (Negative Control — 1-Pass Misses Multi-Hop Loop PHI)**:
    A single pass leaves `v0 = .pub`, whereas `leastSecretFixpoint` marks `v0 = .sec`. -/
theorem neg_single_pass_misses_multi_hop_phi :
    iterPhiStep threeHopGraph 1 threeHopGraph.initTaint ⟨0, by omega⟩ = .pub ∧
    leastSecretFixpoint threeHopGraph ⟨0, by omega⟩ = .sec := by
  decide

/-- **Theorem 29 (Negative Control — Unsound Public Path Leaks Secret)**:
    Routing secret operands to `.pubBigIntChecked` produces distinct observable traces. -/
theorem neg_unsound_pub_bigint_leaks_secret :
    (execCsOp .pubBigIntChecked .add 10 1).map Prod.snd ≠
      (execCsOp .pubBigIntChecked .add 20 1).map Prod.snd := by
  decide

/-- **Theorem 30 (Negative Control — Unchecked 64-Bit Wrap Is Unsound)**:
    `I64_MAX + 1` wraps under `wrapI64`, whereas `.pubBigIntChecked` is exact. -/
theorem neg_unchecked_i64_wrap_unsound :
    wrapI64 (I64_MAX + 1) ≠ I64_MAX + 1 ∧
    (execCsOp .pubBigIntChecked .add I64_MAX 1).map Prod.fst = some (I64_MAX + 1) := by
  decide

/-- **Theorem 31 (Negative Control — Secret `div` Rejected Even When Bounded)**:
    Dividing a secret-cone variable in `threeHopGraph` is always `.rejected`. -/
theorem neg_secret_div_rejected_even_bounded :
    lowerCsArith (leastSecretFixpoint threeHopGraph) .div ⟨0, by omega⟩ ⟨0, by omega⟩ true =
      .rejected := by
  decide

/-- Leaky RC step omitting `rcDropBigInt` on `.pubBigIntChecked`. -/
private def leakyStepOpRc (path : LowerPath) (st : BigIntRcState) : BigIntRcState :=
  match path with
  | .pubBigIntChecked => rcAllocBigInt st
  | _ => st

private def execLeakyLoopRc : Nat → BigIntRcState → BigIntRcState
  | 0, st => st
  | k + 1, st => execLeakyLoopRc k (leakyStepOpRc .pubBigIntChecked st)

/-- **Theorem 32 (Negative Control — Missing BigInt Drop Leaks `k` Objects)**:
    Omitting `s1_int_drop` inside a `k`-iteration loop (`k ≥ 1`) leaves `live = k`
    and `drops < allocs`. -/
theorem neg_missing_bigint_drop_leaks_rc (k : Nat) (hk : 1 ≤ k) :
    (execLeakyLoopRc k BigIntRcState.clean).live = k ∧
    (execLeakyLoopRc k BigIntRcState.clean).drops <
      (execLeakyLoopRc k BigIntRcState.clean).allocs := by
  have hgen : ∀ (m : Nat) (st : BigIntRcState),
      (execLeakyLoopRc m st).live = st.live + m ∧
      (execLeakyLoopRc m st).allocs = st.allocs + m ∧
      (execLeakyLoopRc m st).drops = st.drops := by
    intro m
    induction m with
    | zero =>
      intro st
      exact ⟨(Nat.add_zero _).symm, (Nat.add_zero _).symm, rfl⟩
    | succ m ih =>
      intro st
      simp only [execLeakyLoopRc, leakyStepOpRc, rcAllocBigInt]
      have ⟨h1, h2, h3⟩ := ih { live := st.live + 1, allocs := st.allocs + 1, drops := st.drops }
      dsimp only at h1 h2 h3
      exact ⟨by omega, by omega, h3⟩
  have ⟨hl, ha, hd⟩ := hgen k BigIntRcState.clean
  rw [hl, ha, hd]
  simp only [BigIntRcState.clean]
  omega

end ZedVerify.Stage1CryptosafeLoopFixpointSound
