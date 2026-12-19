/-
  Zero-Trust Lean 4 (`--trust=0`) Formal Proof:
  1-Iteration Theta Loop Peeling, Polymorphization & Compile-DAG Budget Soundness:
  (1) 1-iteration `Theta` loop peeling (`peel1(init, body, cond)`) equals unpeeled
      `Theta` step-for-step for 0, 1, and `k >= 2` iterations (plus post-test Theta).
  (2) Gating loop peeling off under `@fuel(n)` and `@cryptosafe` preserves exact
      fuel exhaustion and constant-time trace equivalence (with ungated witnesses).
  (3) Polymorphization specialization preserves call-site semantics while bounded
      by `max_clones`.
  (4) Monotonic compile-DAG budget accounting (`total <= budget` fail-closed).
-/
namespace ZedVerify.LoopPeelPolyBudgetSound

/-! ## 1. 1-Iteration `Theta` Loop Peeling (`peel1(init, body, cond)`) -/

def iterN {α : Type} (f : α → α) : Nat → α → α
  | 0, s => s
  | n + 1, s => iterN f n (f s)

/-- Fuel-bounded pre-test `Theta` loop evaluation returning final state and remaining fuel. -/
def thetaEval {α : Type} (body : α → α) (cond : α → Bool) : Nat → α → Option (α × Nat)
  | 0, s => if cond s then none else some (s, 0)
  | n + 1, s => if cond s then thetaEval body cond n (body s) else some (s, n + 1)

/-- Step-for-step state trace of pre-test `Theta` loop evaluation. -/
def thetaTrace {α : Type} (body : α → α) (cond : α → Bool) : Nat → α → Option (List α × Nat)
  | 0, s => if cond s then none else some ([s], 0)
  | n + 1, s =>
      if cond s then
        match thetaTrace body cond n (body s) with
        | none => none
        | some (tr, rem) => some (s :: tr, rem)
      else
        some ([s], n + 1)

/-- 1-iteration peeled `Theta` loop (`peel1(init, body, cond)`). -/
def peel1Eval {α : Type} (body : α → α) (cond : α → Bool) (fuel : Nat) (init : α) :
    Option (α × Nat) :=
  if cond init then
    match fuel with
    | 0 => none
    | n + 1 =>
        let s1 := body init
        if cond s1 then thetaEval body cond n s1 else some (s1, n)
  else
    some (init, fuel)

/-- Step-for-step state trace of 1-iteration peeled `Theta` loop. -/
def peel1Trace {α : Type} (body : α → α) (cond : α → Bool) (fuel : Nat) (init : α) :
    Option (List α × Nat) :=
  if cond init then
    match fuel with
    | 0 => none
    | n + 1 =>
        let s1 := body init
        if cond s1 then
          match thetaTrace body cond n s1 with
          | none => none
          | some (tr, rem) => some (init :: tr, rem)
        else
          some ([init, s1], n)
  else
    some ([init], fuel)

/-- Post-test RVSDG `Theta` loop (`do { s := body s } while (cond s)`). -/
def postThetaEval {α : Type} (body : α → α) (cond : α → Bool) : Nat → α → Option (α × Nat)
  | 0, _ => none
  | n + 1, s =>
      let s' := body s
      if cond s' then postThetaEval body cond n s' else some (s', n)

/-- 1-iteration peeled post-test RVSDG `Theta` loop. -/
def postPeel1Eval {α : Type} (body : α → α) (cond : α → Bool) (fuel : Nat) (init : α) :
    Option (α × Nat) :=
  match fuel with
  | 0 => none
  | n + 1 =>
      let s1 := body init
      if cond s1 then postThetaEval body cond n s1 else some (s1, n)

theorem thetaEval_false {α : Type} (body : α → α) (cond : α → Bool) (fuel : Nat) (s : α)
    (h : cond s = false) : thetaEval body cond fuel s = some (s, fuel) := by
  cases fuel <;> simp [thetaEval, h]
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.thetaEval_false' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.thetaEval_false

theorem thetaTrace_false {α : Type} (body : α → α) (cond : α → Bool) (fuel : Nat) (s : α)
    (h : cond s = false) : thetaTrace body cond fuel s = some ([s], fuel) := by
  cases fuel <;> simp [thetaTrace, h]
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.thetaTrace_false' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.thetaTrace_false

theorem peel1_zero_iter {α : Type} (body : α → α) (cond : α → Bool) (fuel : Nat) (init : α)
    (h0 : cond init = false) :
    peel1Eval body cond fuel init = some (init, fuel) ∧
    peel1Eval body cond fuel init = thetaEval body cond fuel init := by
  simp [peel1Eval, h0, thetaEval_false body cond fuel init h0]
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.peel1_zero_iter' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.peel1_zero_iter

theorem peel1_one_iter {α : Type} (body : α → α) (cond : α → Bool) (fuel : Nat) (init : α)
    (h0 : cond init = true) (h1 : cond (body init) = false) :
    peel1Eval body cond (fuel + 1) init = some (body init, fuel) ∧
    peel1Eval body cond (fuel + 1) init = thetaEval body cond (fuel + 1) init := by
  simp [peel1Eval, thetaEval, h0, h1, thetaEval_false body cond fuel (body init) h1]
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.peel1_one_iter' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.peel1_one_iter

theorem peel1_ge_two_iter {α : Type} (body : α → α) (cond : α → Bool) (n : Nat) (init : α)
    (h0 : cond init = true) (h1 : cond (body init) = true) :
    peel1Eval body cond (n + 2) init = thetaEval body cond n (body (body init)) ∧
    peel1Eval body cond (n + 2) init = thetaEval body cond (n + 2) init := by
  simp [peel1Eval, thetaEval, h0, h1]
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.peel1_ge_two_iter' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.peel1_ge_two_iter

theorem peel1_eval_eq_theta {α : Type} (body : α → α) (cond : α → Bool) (fuel : Nat) (init : α) :
    peel1Eval body cond fuel init = thetaEval body cond fuel init := by
  unfold peel1Eval
  cases h0 : cond init with
  | false => simp [thetaEval_false body cond fuel init h0]
  | true =>
      cases fuel with
      | zero => simp [thetaEval, h0]
      | succ n =>
          simp only [thetaEval, h0, ↓reduceIte]
          cases h1 : cond (body init) with
          | false => simp [thetaEval_false body cond n (body init) h1]
          | true => simp
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.peel1_eval_eq_theta' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.peel1_eval_eq_theta

theorem peel1_trace_eq_theta {α : Type} (body : α → α) (cond : α → Bool) (fuel : Nat) (init : α) :
    peel1Trace body cond fuel init = thetaTrace body cond fuel init := by
  unfold peel1Trace
  cases h0 : cond init with
  | false => simp [thetaTrace_false body cond fuel init h0]
  | true =>
      cases fuel with
      | zero => simp [thetaTrace, h0]
      | succ n =>
          simp only [thetaTrace, h0, ↓reduceIte]
          cases h1 : cond (body init) with
          | false => simp [thetaTrace_false body cond n (body init) h1]
          | true => simp
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.peel1_trace_eq_theta' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.peel1_trace_eq_theta

theorem theta_exact_k_steps {α : Type} (body : α → α) (cond : α → Bool) :
    ∀ (k extra : Nat) (init : α),
      (∀ j, j < k → cond (iterN body j init) = true) →
      cond (iterN body k init) = false →
      peel1Eval body cond (k + extra) init = some (iterN body k init, extra) := by
  intro k extra init htrue hfalse
  rw [peel1_eval_eq_theta]
  induction k generalizing init with
  | zero =>
      simp only [Nat.zero_add, iterN] at hfalse ⊢
      exact thetaEval_false body cond extra init hfalse
  | succ k ih =>
      have hc0 : cond init = true := htrue 0 (Nat.zero_lt_succ k)
      have hsub : ∀ j, j < k → cond (iterN body j (body init)) = true := by
        intro j hj
        exact htrue (j + 1) (Nat.succ_lt_succ hj)
      have hterm : cond (iterN body k (body init)) = false := hfalse
      have hadd : k + 1 + extra = (k + extra) + 1 := by omega
      rw [hadd]
      simp only [thetaEval, hc0, ↓reduceIte]
      exact ih (body init) hsub hterm
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.theta_exact_k_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.theta_exact_k_steps

theorem postPeel1_eq_postTheta {α : Type} (body : α → α) (cond : α → Bool) (fuel : Nat) (init : α) :
    postPeel1Eval body cond fuel init = postThetaEval body cond fuel init := by
  cases fuel <;> rfl
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.postPeel1_eq_postTheta' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.postPeel1_eq_postTheta

/-! ## 2. Gating Loop Peeling Off under `@fuel(n)` and `@cryptosafe` -/

structure FuncAttrs where
  hasFuel : Bool
  isCryptosafe : Bool
  deriving DecidableEq, Repr

/-- Peel gate: loop peeling is enabled only when neither `@fuel(n)` nor `@cryptosafe` is active. -/
def peelGateEnabled (attrs : FuncAttrs) : Bool :=
  !attrs.hasFuel && !attrs.isCryptosafe

inductive LoopForm where
  | unpeeled
  | peeled
  deriving DecidableEq, Repr

def applyPeelPass (attrs : FuncAttrs) (form : LoopForm) : LoopForm :=
  if peelGateEnabled attrs then .peeled else form

inductive FuelOutcome (α : Type) where
  | ok (val : α) (remaining : Nat)
  | exhausted (stepsTaken : Nat)
  deriving DecidableEq, Repr

/-- Exact fuel-metered loop execution. -/
def evalFuelMetered {α : Type} (body : α → α) (cond : α → Bool) :
    Nat → Nat → α → FuelOutcome α
  | 0, taken, s => if cond s then .exhausted taken else .ok s 0
  | n + 1, taken, s =>
      if cond s then evalFuelMetered body cond n (taken + 1) (body s)
      else .ok s (n + 1)

/-- Unguarded peel that skips the initial fuel check on the peeled iteration (unsound under `@fuel`). -/
def evalUnsafeFuelPeel {α : Type} (body : α → α) (cond : α → Bool) (fuel : Nat) (init : α) :
    FuelOutcome α :=
  if cond init then
    evalFuelMetered body cond fuel 1 (body init)
  else
    .ok init fuel

def evalLoopWithFuel {α : Type} (body : α → α) (cond : α → Bool) (form : LoopForm)
    (fuel : Nat) (init : α) : FuelOutcome α :=
  match form with
  | .unpeeled => evalFuelMetered body cond fuel 0 init
  | .peeled => evalUnsafeFuelPeel body cond fuel init

inductive BranchEvent where
  | headerCheck (taken : Bool)
  | peelFastExit
  | peelEnterLoop
  deriving DecidableEq, Repr

/-- Observable microarchitectural branch trace for constant-time (`@cryptosafe`) checking. -/
def cryptoTraceUnpeeled {α : Type} (body : α → α) (cond : α → Bool) :
    Nat → α → List BranchEvent
  | 0, _ => []
  | n + 1, s =>
      let c := cond s
      .headerCheck c :: if c then cryptoTraceUnpeeled body cond n (body s) else []

def cryptoTracePeeled {α : Type} (body : α → α) (cond : α → Bool) :
    Nat → α → List BranchEvent
  | 0, _ => []
  | n + 1, s =>
      let c := cond s
      if c then
        .peelEnterLoop :: cryptoTraceUnpeeled body cond n (body s)
      else
        [.peelFastExit]

def evalCryptoTrace {α : Type} (body : α → α) (cond : α → Bool) (form : LoopForm)
    (steps : Nat) (init : α) : List BranchEvent :=
  match form with
  | .unpeeled => cryptoTraceUnpeeled body cond steps init
  | .peeled => cryptoTracePeeled body cond steps init

def IsConstantTime {P S α : Type} (mkInit : P → S → α) (body : α → α) (cond : α → Bool)
    (form : LoopForm) (steps : Nat) : Prop :=
  ∀ (pub : P) (sec1 sec2 : S),
    evalCryptoTrace body cond form steps (mkInit pub sec1) =
    evalCryptoTrace body cond form steps (mkInit pub sec2)

theorem peel_gate_blocks_fuel (attrs : FuncAttrs) (h : attrs.hasFuel = true) :
    peelGateEnabled attrs = false := by
  simp [peelGateEnabled, h]
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.peel_gate_blocks_fuel' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.peel_gate_blocks_fuel

theorem peel_gate_blocks_cryptosafe (attrs : FuncAttrs) (h : attrs.isCryptosafe = true) :
    peelGateEnabled attrs = false := by
  simp [peelGateEnabled, h]
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.peel_gate_blocks_cryptosafe' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.peel_gate_blocks_cryptosafe

theorem gated_peel_preserves_fuel_exhaustion {α : Type} (attrs : FuncAttrs)
    (body : α → α) (cond : α → Bool) (fuel : Nat) (init : α) (hfuel : attrs.hasFuel = true) :
    evalLoopWithFuel body cond (applyPeelPass attrs .unpeeled) fuel init =
    evalLoopWithFuel body cond .unpeeled fuel init := by
  simp [applyPeelPass, peel_gate_blocks_fuel attrs hfuel]
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.gated_peel_preserves_fuel_exhaustion' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.gated_peel_preserves_fuel_exhaustion

theorem gated_peel_preserves_cryptosafe_trace {α : Type} (attrs : FuncAttrs)
    (body : α → α) (cond : α → Bool) (steps : Nat) (init : α) (hcs : attrs.isCryptosafe = true) :
    evalCryptoTrace body cond (applyPeelPass attrs .unpeeled) steps init =
    evalCryptoTrace body cond .unpeeled steps init := by
  simp [applyPeelPass, peel_gate_blocks_cryptosafe attrs hcs]
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.gated_peel_preserves_cryptosafe_trace' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.gated_peel_preserves_cryptosafe_trace

theorem gated_peel_preserves_constant_time {P S α : Type} (attrs : FuncAttrs)
    (mkInit : P → S → α) (body : α → α) (cond : α → Bool) (steps : Nat)
    (hcs : attrs.isCryptosafe = true)
    (hct : IsConstantTime mkInit body cond .unpeeled steps) :
    IsConstantTime mkInit body cond (applyPeelPass attrs .unpeeled) steps := by
  intro pub sec1 sec2
  rw [gated_peel_preserves_cryptosafe_trace attrs body cond steps _ hcs,
      gated_peel_preserves_cryptosafe_trace attrs body cond steps _ hcs]
  exact hct pub sec1 sec2
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.gated_peel_preserves_constant_time' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.gated_peel_preserves_constant_time

theorem ungated_peel_breaks_fuel_witness :
    evalLoopWithFuel (fun n : Nat => n - 1) (fun n => n > 0) .peeled 0 1 ≠
    evalLoopWithFuel (fun n : Nat => n - 1) (fun n => n > 0) .unpeeled 0 1 := by
  decide
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.ungated_peel_breaks_fuel_witness' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.ungated_peel_breaks_fuel_witness

theorem ungated_peel_breaks_ct_trace_witness :
    evalCryptoTrace (fun n : Nat => n - 1) (fun n => n > 0) .peeled 2 1 ≠
    evalCryptoTrace (fun n : Nat => n - 1) (fun n => n > 0) .unpeeled 2 1 := by
  decide
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.ungated_peel_breaks_ct_trace_witness' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.ungated_peel_breaks_ct_trace_witness

/-! ## 3. Polymorphization Specialization Soundness & `max_clones` Bound -/

structure PolyFn (T V : Type) where
  genericEval : T → V → V

abbrev SpecTable (T V : Type) := List (T × (V → V))

def lookupSpec {T V : Type} [DecidableEq T] : SpecTable T V → T → Option (V → V)
  | [], _ => none
  | (k, f) :: rest, t => if k = t then some f else lookupSpec rest t

def specializeOne {T V : Type} [DecidableEq T] (maxClones : Nat) (fn : PolyFn T V)
    (tbl : SpecTable T V) (t : T) : SpecTable T V :=
  match lookupSpec tbl t with
  | some _ => tbl
  | none =>
      if tbl.length < maxClones then
        (t, fun v => fn.genericEval t v) :: tbl
      else
        tbl

def specializeAll {T V : Type} [DecidableEq T] (maxClones : Nat) (fn : PolyFn T V) :
    SpecTable T V → List T → SpecTable T V
  | tbl, [] => tbl
  | tbl, t :: ts => specializeAll maxClones fn (specializeOne maxClones fn tbl t) ts

def dispatchCall {T V : Type} [DecidableEq T] (fn : PolyFn T V) (tbl : SpecTable T V)
    (t : T) (v : V) : V :=
  match lookupSpec tbl t with
  | some specFn => specFn v
  | none => fn.genericEval t v

def SpecTableSound {T V : Type} (fn : PolyFn T V) (tbl : SpecTable T V) : Prop :=
  ∀ (k : T) (f : V → V), (k, f) ∈ tbl → ∀ v, f v = fn.genericEval k v

theorem lookupSpec_mem {T V : Type} [DecidableEq T] (tbl : SpecTable T V) (t : T) (f : V → V)
    (h : lookupSpec tbl t = some f) : (t, f) ∈ tbl := by
  induction tbl with
  | nil => simp [lookupSpec] at h
  | cons hd rest ih =>
      rcases hd with ⟨k, g⟩
      simp only [lookupSpec] at h
      split at h
      · rename_i heq
        injection h with hfg
        subst heq; subst hfg
        exact List.Mem.head rest
      · exact List.Mem.tail (k, g) (ih h)
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.lookupSpec_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.lookupSpec_mem

theorem specializeOne_preserves_sound {T V : Type} [DecidableEq T] (maxClones : Nat)
    (fn : PolyFn T V) (tbl : SpecTable T V) (t : T) (hs : SpecTableSound fn tbl) :
    SpecTableSound fn (specializeOne maxClones fn tbl t) := by
  unfold specializeOne
  cases lookupSpec tbl t with
  | some _ => exact hs
  | none =>
      dsimp only
      split
      · intro k f hmem v
        cases hmem with
        | head => rfl
        | tail _ htail => exact hs k f htail v
      · exact hs
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.specializeOne_preserves_sound' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.specializeOne_preserves_sound

theorem specializeAll_preserves_sound {T V : Type} [DecidableEq T] (maxClones : Nat)
    (fn : PolyFn T V) (tbl : SpecTable T V) (sites : List T) (hs : SpecTableSound fn tbl) :
    SpecTableSound fn (specializeAll maxClones fn tbl sites) := by
  induction sites generalizing tbl with
  | nil => exact hs
  | cons t ts ih =>
      exact ih (specializeOne maxClones fn tbl t) (specializeOne_preserves_sound maxClones fn tbl t hs)
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.specializeAll_preserves_sound' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.specializeAll_preserves_sound

theorem specializeOne_len_le_max {T V : Type} [DecidableEq T] (maxClones : Nat)
    (fn : PolyFn T V) (tbl : SpecTable T V) (t : T) (hbound : tbl.length ≤ maxClones) :
    (specializeOne maxClones fn tbl t).length ≤ maxClones := by
  unfold specializeOne
  cases lookupSpec tbl t with
  | some _ => exact hbound
  | none =>
      dsimp only
      split
      · rename_i hlt; simp only [List.length_cons]; omega
      · exact hbound
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.specializeOne_len_le_max' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.specializeOne_len_le_max

theorem specializeAll_len_le_max {T V : Type} [DecidableEq T] (maxClones : Nat)
    (fn : PolyFn T V) (tbl : SpecTable T V) (sites : List T) (hbound : tbl.length ≤ maxClones) :
    (specializeAll maxClones fn tbl sites).length ≤ maxClones := by
  induction sites generalizing tbl with
  | nil => exact hbound
  | cons t ts ih =>
      exact ih (specializeOne maxClones fn tbl t) (specializeOne_len_le_max maxClones fn tbl t hbound)
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.specializeAll_len_le_max' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.specializeAll_len_le_max

theorem specializeOne_idempotent_on_hit {T V : Type} [DecidableEq T] (maxClones : Nat)
    (fn : PolyFn T V) (tbl : SpecTable T V) (t : T) (f : V → V)
    (hhit : lookupSpec tbl t = some f) :
    specializeOne maxClones fn tbl t = tbl := by
  simp [specializeOne, hhit]
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.specializeOne_idempotent_on_hit' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.specializeOne_idempotent_on_hit

theorem dispatchCall_eq_generic {T V : Type} [DecidableEq T] (fn : PolyFn T V)
    (tbl : SpecTable T V) (hs : SpecTableSound fn tbl) (t : T) (v : V) :
    dispatchCall fn tbl t v = fn.genericEval t v := by
  unfold dispatchCall
  cases h : lookupSpec tbl t with
  | none => rfl
  | some specFn => exact hs t specFn (lookupSpec_mem tbl t specFn h) v
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.dispatchCall_eq_generic' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.dispatchCall_eq_generic

theorem poly_specialize_preserves_all_callsites {T V : Type} [DecidableEq T] (maxClones : Nat)
    (fn : PolyFn T V) (sites : List T) (t : T) (v : V) :
    let tbl := specializeAll maxClones fn [] sites
    dispatchCall fn tbl t v = fn.genericEval t v ∧ tbl.length ≤ maxClones := by
  have hempty : SpecTableSound fn ([] : SpecTable T V) := by
    intro _ _ h; cases h
  have hsound := specializeAll_preserves_sound maxClones fn [] sites hempty
  have hbound := specializeAll_len_le_max maxClones fn [] sites (Nat.zero_le maxClones)
  exact ⟨dispatchCall_eq_generic fn _ hsound t v, hbound⟩
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.poly_specialize_preserves_all_callsites' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.poly_specialize_preserves_all_callsites

/-! ## 4. Monotonic Compile-DAG Budget Accounting (`total <= budget` Fail-Closed) -/

structure BudgetState where
  budget : Nat
  used : Nat
  deriving DecidableEq, Repr

def BudgetState.wellFormed (st : BudgetState) : Prop :=
  st.used ≤ st.budget

def BudgetState.remaining (st : BudgetState) : Nat :=
  st.budget - st.used

def charge (st : BudgetState) (cost : Nat) : Option BudgetState :=
  if st.used + cost ≤ st.budget then
    some { budget := st.budget, used := st.used + cost }
  else
    none

def chargeAll : BudgetState → List Nat → Option BudgetState
  | st, [] => some st
  | st, c :: cs =>
      match charge st c with
      | none => none
      | some st' => chargeAll st' cs

def tryCommit {α : Type} (st : BudgetState) (cost : Nat) (cur next : α) : α × BudgetState :=
  match charge st cost with
  | some st' => (next, st')
  | none => (cur, st)

def runDagSteps {α : Type} : BudgetState → α → List (Nat × (α → α)) → α × BudgetState
  | st, cur, [] => (cur, st)
  | st, cur, (cost, step) :: rest =>
      let (cur', st') := tryCommit st cost cur (step cur)
      runDagSteps st' cur' rest

theorem charge_preserves_wf (st st' : BudgetState) (cost : Nat)
    (h : charge st cost = some st') :
    st'.wellFormed ∧ st'.budget = st.budget := by
  unfold charge at h
  split at h
  · rename_i hle
    injection h with heq
    subst heq
    exact ⟨hle, rfl⟩
  · cases h
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.charge_preserves_wf' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.charge_preserves_wf

theorem charge_monotone (st st' : BudgetState) (cost : Nat)
    (h : charge st cost = some st') :
    st.used ≤ st'.used ∧ st'.remaining ≤ st.remaining := by
  unfold charge at h
  split at h
  · rename_i hle
    injection h with heq
    subst heq
    simp only [BudgetState.remaining]
    omega
  · cases h
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.charge_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.charge_monotone

theorem charge_fail_closed (st : BudgetState) (cost : Nat) (hover : st.used + cost > st.budget) :
    charge st cost = none := by
  unfold charge
  have hnot : ¬ (st.used + cost ≤ st.budget) := by omega
  simp [hnot]
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.charge_fail_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.charge_fail_closed

theorem tryCommit_preserves_wf {α : Type} (st : BudgetState) (cost : Nat) (cur next : α)
    (hwf : st.wellFormed) :
    (tryCommit st cost cur next).2.wellFormed := by
  unfold tryCommit
  cases h : charge st cost with
  | none => exact hwf
  | some st' => exact (charge_preserves_wf st st' cost h).1
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.tryCommit_preserves_wf' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.tryCommit_preserves_wf

theorem tryCommit_monotone {α : Type} (st : BudgetState) (cost : Nat) (cur next : α) :
    st.used ≤ (tryCommit st cost cur next).2.used := by
  unfold tryCommit
  cases h : charge st cost with
  | none => exact Nat.le_refl _
  | some st' => exact (charge_monotone st st' cost h).1
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.tryCommit_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.tryCommit_monotone

theorem tryCommit_over_budget_noop {α : Type} (st : BudgetState) (cost : Nat) (cur next : α)
    (hover : st.used + cost > st.budget) :
    tryCommit st cost cur next = (cur, st) := by
  simp [tryCommit, charge_fail_closed st cost hover]
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.tryCommit_over_budget_noop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.tryCommit_over_budget_noop

theorem runDagSteps_preserves_wf {α : Type} (st : BudgetState) (cur : α)
    (steps : List (Nat × (α → α))) (hwf : st.wellFormed) :
    (runDagSteps st cur steps).2.wellFormed := by
  induction steps generalizing st cur with
  | nil => exact hwf
  | cons hd rest ih =>
      rcases hd with ⟨cost, step⟩
      simp only [runDagSteps]
      exact ih (tryCommit st cost cur (step cur)).2 (tryCommit st cost cur (step cur)).1
        (tryCommit_preserves_wf st cost cur (step cur) hwf)
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.runDagSteps_preserves_wf' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.runDagSteps_preserves_wf

theorem runDagSteps_monotone {α : Type} (st : BudgetState) (cur : α)
    (steps : List (Nat × (α → α))) :
    st.used ≤ (runDagSteps st cur steps).2.used := by
  induction steps generalizing st cur with
  | nil => exact Nat.le_refl _
  | cons hd rest ih =>
      rcases hd with ⟨cost, step⟩
      simp only [runDagSteps]
      exact Nat.le_trans (tryCommit_monotone st cost cur (step cur))
        (ih (tryCommit st cost cur (step cur)).2 (tryCommit st cost cur (step cur)).1)
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.runDagSteps_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.runDagSteps_monotone

theorem chargeAll_sum_and_bound (st st' : BudgetState) (costs : List Nat)
    (hwf : st.wellFormed) (h : chargeAll st costs = some st') :
    st'.used = st.used + costs.sum ∧ st'.used ≤ st.budget ∧ st'.budget = st.budget := by
  induction costs generalizing st with
  | nil =>
      simp only [chargeAll] at h
      injection h with heq
      subst heq
      exact ⟨by simp, hwf, rfl⟩
  | cons c cs ih =>
      simp only [chargeAll] at h
      cases hc : charge st c with
      | none => simp [hc] at h
      | some st1 =>
          simp only [hc] at h
          have hwf1 : st1.wellFormed := (charge_preserves_wf st st1 c hc).1
          have ⟨hsum, hle, hbud⟩ := ih st1 hwf1 h
          unfold charge at hc
          split at hc
          · injection hc with heq1
            subst heq1
            simp only [List.sum_cons] at hsum hle hbud ⊢
            exact ⟨by omega, by omega, hbud⟩
          · cases hc
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.chargeAll_sum_and_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.chargeAll_sum_and_bound

theorem budget_zero_blocks_positive_cost (cost : Nat) (hpos : cost > 0) :
    charge { budget := 0, used := 0 } cost = none := by
  exact charge_fail_closed { budget := 0, used := 0 } cost (by simp; omega)
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.budget_zero_blocks_positive_cost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.budget_zero_blocks_positive_cost

theorem pipeline_peel_poly_budget_sound {T V α : Type} [DecidableEq T]
    (attrs : FuncAttrs) (body : α → α) (cond : α → Bool) (fuel : Nat) (init : α)
    (maxClones : Nat) (fn : PolyFn T V) (sites : List T) (t : T) (v : V)
    (budget : Nat) (steps : List (Nat × (Nat → Nat))) :
    let st0 : BudgetState := { budget := budget, used := 0 }
    let (_, stFinal) := runDagSteps st0 0 steps
    let tbl := specializeAll maxClones fn [] sites
    peel1Eval body cond fuel init = thetaEval body cond fuel init ∧
    (attrs.hasFuel = true →
      evalLoopWithFuel body cond (applyPeelPass attrs .unpeeled) fuel init =
      evalLoopWithFuel body cond .unpeeled fuel init) ∧
    (attrs.isCryptosafe = true →
      evalCryptoTrace body cond (applyPeelPass attrs .unpeeled) fuel init =
      evalCryptoTrace body cond .unpeeled fuel init) ∧
    dispatchCall fn tbl t v = fn.genericEval t v ∧
    tbl.length ≤ maxClones ∧
    stFinal.wellFormed := by
  refine ⟨peel1_eval_eq_theta body cond fuel init,
    fun hf => gated_peel_preserves_fuel_exhaustion attrs body cond fuel init hf,
    fun hc => gated_peel_preserves_cryptosafe_trace attrs body cond fuel init hc,
    (poly_specialize_preserves_all_callsites maxClones fn sites t v).1,
    (poly_specialize_preserves_all_callsites maxClones fn sites t v).2,
    runDagSteps_preserves_wf { budget := budget, used := 0 } 0 steps (Nat.zero_le budget)⟩
/-- info: 'ZedVerify.LoopPeelPolyBudgetSound.pipeline_peel_poly_budget_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LoopPeelPolyBudgetSound.pipeline_peel_poly_budget_sound

end ZedVerify.LoopPeelPolyBudgetSound
