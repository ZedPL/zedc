/-
  Wave 69 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/GenieZed014MixPartialEvalSound.lean

  Formalizes Zed's `mix(f, static_args...)` compile-time partial evaluation
  specialization with explicit `#static` vs `#dynamic` binding-time division:
    1. Multi-argument binding-time division (`BindingTime.bStatic` / `bDynamic`),
       surface IR (`Expr`) with failure-as-data (`ErrAtom`) and observable port
       effects (`portRead`, `portWrite`).
    2. Reference big-step operational semantics (`evalExpr`, `evalFn`) producing
       both return values and exact observable I/O traces (`Outcome`).
    3. Multi-argument partial evaluator (`peExpr`, `mix`) with static branch
       pruning, constant folding, lexical shadow clearing, and effect preservation.
    4. Main observational equivalence theorem (`mix_observational_equiv`):
       for every admissible `mix(f, staticArgs) = some rf`, direct evaluation of
       `f` on interleaved arguments produces the exact same value and I/O trace
       as evaluating the residualized `rf` on the dynamic arguments.
    5. Binding-time analysis (`btaExpr`) completeness (`bta_static_folds_to_lit`),
       zero residual static-variable leakage (`peExpr_no_free_static_var`), and
       static-branch dead-code pruning (`peExpr_prunes_static_ite_true`).
    6. Positive specialization witnesses + 6 negative-control counterexamples
       proving every precondition is necessary.

  Verify: lean --trust=0 -DwarningAsError=true verify/lean/GenieZed014MixPartialEvalSound.lean
-/

namespace ZedVerify.GenieZed014MixPartialEvalSound

/-! ## Section 1: Binding-Time Division, Surface IR, and Values -/

abbrev Var := Nat
abbrev PortId := Nat

/-- Binding-time division tag: `#static` vs `#dynamic`. -/
inductive BindingTime where | bStatic | bDynamic deriving DecidableEq, Repr

/-- Failure-as-data error atoms in Zed expressions. -/
inductive ErrAtom where | divByZero | typeMismatch | unboundVar deriving DecidableEq, Repr

/-- Runtime values. -/
inductive Val where
  | int (n : Int) | bool (b : Bool) | tag (k : Nat) | err (e : ErrAtom)
  deriving DecidableEq, Repr

/-- Binary operators over values. -/
inductive BinOp where | add | sub | mul | eq | lt | div deriving DecidableEq, Repr

/-- Core expression language with lexical `let`, branching, and port effects. -/
inductive Expr where
  | lit (v : Val) | var (x : Var) | neg (e : Expr)
  | binop (op : BinOp) (lhs rhs : Expr) | ite (cond thenE elseE : Expr)
  | letIn (x : Var) (rhs body : Expr) | portRead (p : PortId) | portWrite (p : PortId) (arg : Expr)
  deriving DecidableEq, Repr

/-- Function parameter annotated with its `#static` or `#dynamic` binding time. -/
structure Param where
  name : Var
  bt : BindingTime
  deriving DecidableEq, Repr

/-- Source function eligible for `mix(f, static_args...)`. -/
structure MixFn where
  params : List Param
  body : Expr
  deriving DecidableEq, Repr

/-- Residualized function parameterized strictly by `#dynamic` parameters. -/
structure ResidualFn where
  dynParams : List Var
  body : Expr
  deriving DecidableEq, Repr

/-! ## Section 2: Direct Operational Semantics with Observable I/O Traces -/

/-- Observable port I/O events emitted during evaluation. -/
inductive TraceEvent where | read (p : PortId) (v : Val) | write (p : PortId) (v : Val)
  deriving DecidableEq, Repr

abbrev Trace := List TraceEvent
abbrev Env := Var → Option Val
abbrev PortOracle := PortId → Val

/-- Complete observable outcome: final value plus exact event trace. -/
structure Outcome where
  val : Val
  trace : Trace
  deriving DecidableEq, Repr

def envEmpty : Env := fun _ => none
def envUpdate (ρ : Env) (x : Var) (v : Val) : Env := fun y => if y == x then some v else ρ y

def evalNeg : Val → Val
  | .int n => .int (-n) | .bool b => .bool (!b) | .err e => .err e | .tag _ => .err .typeMismatch

def evalBinOp (op : BinOp) (v1 v2 : Val) : Val :=
  match v1, v2 with
  | .err e, _ | _, .err e => .err e
  | .int a, .int b => match op with
    | .add => .int (a + b) | .sub => .int (a - b) | .mul => .int (a * b)
    | .eq => .bool (a == b) | .lt => .bool (a < b)
    | .div => if b == 0 then .err .divByZero else .int (a / b)
  | .bool a, .bool b => match op with | .eq => .bool (a == b) | _ => .err .typeMismatch
  | .tag a, .tag b => match op with | .eq => .bool (a == b) | _ => .err .typeMismatch
  | _, _ => .err .typeMismatch

/-- Strict left-to-right big-step operational semantics producing `(val, trace)`. -/
def evalExpr (oracle : PortOracle) (ρ : Env) : Expr → Outcome
  | .lit v => ⟨v, []⟩
  | .var x => match ρ x with | some v => ⟨v, []⟩ | none => ⟨.err .unboundVar, []⟩
  | .neg e => let r := evalExpr oracle ρ e; ⟨evalNeg r.val, r.trace⟩
  | .binop op l r =>
    let rl := evalExpr oracle ρ l
    match rl.val with
    | .err e => ⟨.err e, rl.trace⟩
    | v1 => let rr := evalExpr oracle ρ r; ⟨evalBinOp op v1 rr.val, rl.trace ++ rr.trace⟩
  | .ite c t e =>
    let rc := evalExpr oracle ρ c
    match rc.val with
    | .bool true => let rt := evalExpr oracle ρ t; ⟨rt.val, rc.trace ++ rt.trace⟩
    | .bool false => let re := evalExpr oracle ρ e; ⟨re.val, rc.trace ++ re.trace⟩
    | .err err => ⟨.err err, rc.trace⟩
    | _ => ⟨.err .typeMismatch, rc.trace⟩
  | .letIn x rhs body =>
    let rr := evalExpr oracle ρ rhs
    let rb := evalExpr oracle (envUpdate ρ x rr.val) body
    ⟨rb.val, rr.trace ++ rb.trace⟩
  | .portRead p => let v := oracle p; ⟨v, [.read p v]⟩
  | .portWrite p arg => let ra := evalExpr oracle ρ arg; ⟨ra.val, ra.trace ++ [.write p ra.val]⟩

/-- Bind all function parameters to a full argument vector. -/
def bindParams : List Param → List Val → Option Env
  | [], [] => some envEmpty
  | p :: ps, v :: vs => (bindParams ps vs).map (fun ρ => envUpdate ρ p.name v)
  | _, _ => none

/-- Bind residual `#dynamic` parameters to a dynamic argument vector. -/
def bindDynEnv : List Var → List Val → Option Env
  | [], [] => some envEmpty
  | x :: xs, v :: vs => (bindDynEnv xs vs).map (fun ρ => envUpdate ρ x v)
  | _, _ => none

/-- Interleave `#static` and `#dynamic` argument vectors according to `params`. -/
def interleaveVals : List Param → List Val → List Val → Option (List Val)
  | [], [], [] => some []
  | ⟨_, .bStatic⟩ :: ps, sv :: svs, dvs => (interleaveVals ps svs dvs).map (sv :: ·)
  | ⟨_, .bDynamic⟩ :: ps, svs, dv :: dvs => (interleaveVals ps svs dvs).map (dv :: ·)
  | _, _, _ => none

def evalFn (oracle : PortOracle) (f : MixFn) (fullArgs : List Val) : Option Outcome :=
  (bindParams f.params fullArgs).map (fun ρ => evalExpr oracle ρ f.body)

def evalResidual (oracle : PortOracle) (rf : ResidualFn) (dynArgs : List Val) : Option Outcome :=
  (bindDynEnv rf.dynParams dynArgs).map (fun ρ => evalExpr oracle ρ rf.body)

/-! ## Section 3: Compile-Time Partial Evaluator `mix(f, static_args...)` -/

abbrev StaticEnv := Var → Option Val
def senvEmpty : StaticEnv := fun _ => none
def senvUpdate (σ : StaticEnv) (x : Var) (v : Option Val) : StaticEnv :=
  fun y => if y == x then v else σ y

/-- Decidable duplicate-free check for parameter variable lists. -/
def noDupVars : List Var → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && noDupVars xs

/-- Extract `#dynamic` parameter names in declaration order. -/
def dynParamNames : List Param → List Var
  | [] => []
  | ⟨_, .bStatic⟩ :: ps => dynParamNames ps
  | ⟨x, .bDynamic⟩ :: ps => x :: dynParamNames ps

/-- Build initial compile-time static environment from `#static` arguments. -/
def buildStaticEnv : List Param → List Val → Option StaticEnv
  | [], [] => some senvEmpty
  | ⟨x, .bStatic⟩ :: ps, sv :: svs =>
    (buildStaticEnv ps svs).map (fun σ => senvUpdate σ x (some sv))
  | ⟨_, .bDynamic⟩ :: ps, svs => buildStaticEnv ps svs
  | _, _ => none

/-- Expression-level partial evaluator with branch pruning and shadow clearing. -/
def peExpr (σ : StaticEnv) : Expr → Expr
  | .lit v => .lit v
  | .var x => match σ x with | some v => .lit v | none => .var x
  | .neg e => match peExpr σ e with | .lit v => .lit (evalNeg v) | e' => .neg e'
  | .binop op l r => match peExpr σ l, peExpr σ r with
    | .lit (.err e), _ => .lit (.err e)
    | .lit v1, .lit v2 => .lit (evalBinOp op v1 v2)
    | l', r' => .binop op l' r'
  | .ite c t e => match peExpr σ c with
    | .lit (.bool true) => peExpr σ t | .lit (.bool false) => peExpr σ e
    | .lit (.err err) => .lit (.err err) | .lit _ => .lit (.err .typeMismatch)
    | c' => .ite c' (peExpr σ t) (peExpr σ e)
  | .letIn x rhs body => match peExpr σ rhs with
    | .lit v => peExpr (senvUpdate σ x (some v)) body
    | rhs' => .letIn x rhs' (peExpr (senvUpdate σ x none) body)
  | .portRead p => .portRead p
  | .portWrite p arg => .portWrite p (peExpr σ arg)

/-- Zed's `mix(f, staticArgs)` specialization entry point. -/
def mix (f : MixFn) (staticArgs : List Val) : Option ResidualFn :=
  if noDupVars (f.params.map Param.name) then
    match buildStaticEnv f.params staticArgs with
    | some σ => some ⟨dynParamNames f.params, peExpr σ f.body⟩
    | none => none
  else none

/-! ## Section 4: Environment Agreement Invariant & Observational Equivalence -/

/-- Agreement between compile-time static bindings `σ`, residual env `ρRes`, and full env `ρFull`. -/
def EnvMatch (σ : StaticEnv) (ρRes ρFull : Env) : Prop :=
  (∀ x v, σ x = some v → ρFull x = some v) ∧ (∀ x, σ x = none → ρRes x = ρFull x)

theorem envMatch_empty : EnvMatch senvEmpty envEmpty envEmpty :=
  ⟨fun _ _ h => by simp [senvEmpty] at h, fun _ _ => rfl⟩

theorem envMatch_update_static {σ : StaticEnv} {ρRes ρFull : Env} {x : Var} {v : Val}
    (h : EnvMatch σ ρRes ρFull) :
    EnvMatch (senvUpdate σ x (some v)) ρRes (envUpdate ρFull x v) := by
  constructor
  · intro y w hy; unfold senvUpdate at hy; unfold envUpdate
    by_cases hyx : y == x <;> simp [hyx] at hy ⊢
    · exact hy
    · exact h.1 y w hy
  · intro y hy; unfold senvUpdate at hy; unfold envUpdate
    by_cases hyx : y == x <;> simp [hyx] at hy ⊢; exact h.2 y hy

theorem envMatch_update_dyn {σ : StaticEnv} {ρRes ρFull : Env} {x : Var} {v : Val}
    (h : EnvMatch σ ρRes ρFull) :
    EnvMatch (senvUpdate σ x none) (envUpdate ρRes x v) (envUpdate ρFull x v) := by
  constructor
  · intro y w hy; unfold senvUpdate at hy; unfold envUpdate
    by_cases hyx : y == x <;> simp [hyx] at hy ⊢; exact h.1 y w hy
  · intro y hy; unfold senvUpdate at hy; unfold envUpdate
    by_cases hyx : y == x <;> simp [hyx] at hy ⊢; exact h.2 y hy

theorem envMatch_update_dyn_fresh {σ : StaticEnv} {ρRes ρFull : Env} {x : Var} {v : Val}
    (h : EnvMatch σ ρRes ρFull) (hfresh : σ x = none) :
    EnvMatch σ (envUpdate ρRes x v) (envUpdate ρFull x v) := by
  constructor
  · intro y w hy; unfold envUpdate
    by_cases hyx : y == x
    · have hEq : y = x := beq_iff_eq.mp hyx; subst hEq; rw [hfresh] at hy; cases hy
    · simp [hyx]; exact h.1 y w hy
  · intro y hy; unfold envUpdate
    by_cases hyx : y == x <;> simp [hyx]; exact h.2 y hy

private theorem evalExpr_binop_congr {oracle : PortOracle} {ρ1 ρ2 : Env} {op : BinOp}
    {l1 l2 r1 r2 : Expr}
    (hl : evalExpr oracle ρ1 l1 = evalExpr oracle ρ2 l2)
    (hr : evalExpr oracle ρ1 r1 = evalExpr oracle ρ2 r2) :
    evalExpr oracle ρ1 (.binop op l1 r1) = evalExpr oracle ρ2 (.binop op l2 r2) := by
  simp only [evalExpr, hl, hr]

private theorem evalExpr_ite_congr {oracle : PortOracle} {ρ1 ρ2 : Env} {c1 c2 t1 t2 e1 e2 : Expr}
    (hc : evalExpr oracle ρ1 c1 = evalExpr oracle ρ2 c2)
    (ht : evalExpr oracle ρ1 t1 = evalExpr oracle ρ2 t2)
    (he : evalExpr oracle ρ1 e1 = evalExpr oracle ρ2 e2) :
    evalExpr oracle ρ1 (.ite c1 t1 e1) = evalExpr oracle ρ2 (.ite c2 t2 e2) := by
  simp only [evalExpr, hc, ht, he]

private theorem evalExpr_letIn_congr {oracle : PortOracle} {ρ1 ρ2 : Env} {x : Var}
    {r1 r2 b1 b2 : Expr}
    (hr : evalExpr oracle ρ1 r1 = evalExpr oracle ρ2 r2)
    (hb : evalExpr oracle (envUpdate ρ1 x (evalExpr oracle ρ2 r2).val) b1 =
          evalExpr oracle (envUpdate ρ2 x (evalExpr oracle ρ2 r2).val) b2) :
    evalExpr oracle ρ1 (.letIn x r1 b1) = evalExpr oracle ρ2 (.letIn x r2 b2) := by
  simp only [evalExpr, hr, hb]

/-- Core expression observational equivalence: exact value AND I/O trace parity. -/
theorem peExpr_sound (oracle : PortOracle) (σ : StaticEnv) (ρRes ρFull : Env)
    (h : EnvMatch σ ρRes ρFull) :
    ∀ (e : Expr), evalExpr oracle ρRes (peExpr σ e) = evalExpr oracle ρFull e
  | .lit _ => rfl
  | .var x => by
    simp only [peExpr]; cases hσ : σ x with
    | none => simp [evalExpr, h.2 x hσ]
    | some v => simp [evalExpr, h.1 x v hσ]
  | .neg e => by
    simp only [peExpr]; have ih := peExpr_sound oracle σ ρRes ρFull h e
    cases hpe : peExpr σ e <;> simp [evalExpr, ← ih, hpe]
  | .binop op l r => by
    simp only [peExpr]
    have ihl := peExpr_sound oracle σ ρRes ρFull h l
    have ihr := peExpr_sound oracle σ ρRes ρFull h r
    cases hpl : peExpr σ l with
    | lit v1 =>
      have hl : evalExpr oracle ρFull l = ⟨v1, []⟩ := by simpa [evalExpr, hpl] using ihl.symm
      cases v1 with
      | err e => simp [evalExpr, hl]
      | int _ | bool _ | tag _ =>
        cases hpr : peExpr σ r with
        | lit v2 =>
          have hr : evalExpr oracle ρFull r = ⟨v2, []⟩ := by simpa [evalExpr, hpr] using ihr.symm
          simp [evalExpr, hl, hr]
        | var _ | neg _ | binop _ _ _ | ite _ _ _ | letIn _ _ _ | portRead _ | portWrite _ _ =>
          rw [hpl] at ihl; rw [hpr] at ihr; exact evalExpr_binop_congr ihl ihr
    | var _ | neg _ | binop _ _ _ | ite _ _ _ | letIn _ _ _ | portRead _ | portWrite _ _ =>
      rw [hpl] at ihl
      cases hpr : peExpr σ r <;> (rw [hpr] at ihr; exact evalExpr_binop_congr ihl ihr)
  | .ite c t e => by
    simp only [peExpr]
    have ihc := peExpr_sound oracle σ ρRes ρFull h c
    have iht := peExpr_sound oracle σ ρRes ρFull h t
    have ihe := peExpr_sound oracle σ ρRes ρFull h e
    cases hpc : peExpr σ c with
    | lit v =>
      have hc : evalExpr oracle ρFull c = ⟨v, []⟩ := by simpa [evalExpr, hpc] using ihc.symm
      cases v with
      | bool b => cases b <;> simp [evalExpr, hc, iht, ihe]
      | err _ | int _ | tag _ => simp [evalExpr, hc]
    | var _ | neg _ | binop _ _ _ | ite _ _ _ | letIn _ _ _ | portRead _ | portWrite _ _ =>
      rw [hpc] at ihc; exact evalExpr_ite_congr ihc iht ihe
  | .letIn x rhs body => by
    simp only [peExpr]; have ihr := peExpr_sound oracle σ ρRes ρFull h rhs
    cases hpr : peExpr σ rhs with
    | lit v =>
      have hr : evalExpr oracle ρFull rhs = ⟨v, []⟩ := by simpa [evalExpr, hpr] using ihr.symm
      simp only [evalExpr, hr, List.nil_append]
      exact peExpr_sound oracle (senvUpdate σ x (some v)) ρRes (envUpdate ρFull x v)
        (envMatch_update_static h) body
    | var _ | neg _ | binop _ _ _ | ite _ _ _ | letIn _ _ _ | portRead _ | portWrite _ _ =>
      rw [hpr] at ihr
      have ihb := peExpr_sound oracle (senvUpdate σ x none)
        (envUpdate ρRes x (evalExpr oracle ρFull rhs).val)
        (envUpdate ρFull x (evalExpr oracle ρFull rhs).val)
        (envMatch_update_dyn h) body
      exact evalExpr_letIn_congr ihr ihb
  | .portRead _ => rfl
  | .portWrite p arg => by
    simp only [peExpr, evalExpr]; rw [peExpr_sound oracle σ ρRes ρFull h arg]

/-- Variables absent from `ps` are never bound in `buildStaticEnv ps sArgs`. -/
theorem buildStaticEnv_none_of_not_mem :
    ∀ (ps : List Param) (sArgs : List Val) (σ : StaticEnv) (x : Var),
      (ps.map Param.name).contains x = false → buildStaticEnv ps sArgs = some σ → σ x = none
  | [], [], σ, _, _, h => by simp only [buildStaticEnv, Option.some.injEq] at h; subst h; rfl
  | [], _ :: _, _, _, _, h => by simp [buildStaticEnv] at h
  | ⟨_, .bStatic⟩ :: _, [], _, _, _, h => by simp [buildStaticEnv] at h
  | ⟨y, .bStatic⟩ :: ps, sv :: svs, σ, x, hnot, h => by
    simp only [List.map, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot
    simp only [buildStaticEnv, Option.map_eq_some_iff] at h
    rcases h with ⟨σ', hσ', rfl⟩
    simp only [senvUpdate, beq_false_of_ne hnot.1, Bool.false_eq_true, ↓reduceIte]
    exact buildStaticEnv_none_of_not_mem ps svs σ' x hnot.2 hσ'
  | ⟨_, .bDynamic⟩ :: ps, svs, σ, x, hnot, h => by
    simp only [List.map, List.contains_cons, Bool.or_eq_false_iff] at hnot
    exact buildStaticEnv_none_of_not_mem ps svs σ x hnot.2 h

/-- Multi-argument parameter binding preserves `EnvMatch` under distinct parameter names. -/
theorem envMatch_mix_params :
    ∀ (ps : List Param) (sArgs dArgs fullArgs : List Val) (σ : StaticEnv) (ρRes ρFull : Env),
      noDupVars (ps.map Param.name) = true → buildStaticEnv ps sArgs = some σ →
      bindDynEnv (dynParamNames ps) dArgs = some ρRes →
      interleaveVals ps sArgs dArgs = some fullArgs →
      bindParams ps fullArgs = some ρFull → EnvMatch σ ρRes ρFull
  | [], [], [], _, _, _, _, _, hσ, hRes, hInt, hFull => by
    simp only [buildStaticEnv, Option.some.injEq] at hσ; subst hσ
    simp only [dynParamNames, bindDynEnv, Option.some.injEq] at hRes; subst hRes
    simp only [interleaveVals, Option.some.injEq] at hInt; subst hInt
    simp only [bindParams, Option.some.injEq] at hFull; subst hFull
    exact envMatch_empty
  | [], [], _ :: _, _, _, _, _, _, _, _, hInt, _ => by simp [interleaveVals] at hInt
  | [], _ :: _, _, _, _, _, _, _, hσ, _, _, _ => by simp [buildStaticEnv] at hσ
  | ⟨_, .bStatic⟩ :: _, [], _, _, _, _, _, _, hσ, _, _, _ => by simp [buildStaticEnv] at hσ
  | ⟨_, .bDynamic⟩ :: _, _, [], _, _, _, _, _, _, hRes, _, _ => by
    simp [dynParamNames, bindDynEnv] at hRes
  | ⟨x, .bStatic⟩ :: ps, sv :: svs, dArgs, _, _, ρRes, _, hnd, hσ, hRes, hInt, hFull => by
    simp only [List.map, noDupVars, Bool.and_eq_true] at hnd
    simp only [buildStaticEnv, Option.map_eq_some_iff] at hσ; rcases hσ with ⟨σ', hσ', rfl⟩
    simp only [dynParamNames] at hRes
    simp only [interleaveVals, Option.map_eq_some_iff] at hInt; rcases hInt with ⟨rv, hInt', rfl⟩
    simp only [bindParams, Option.map_eq_some_iff] at hFull; rcases hFull with ⟨ρF', hFull', rfl⟩
    exact envMatch_update_static
      (envMatch_mix_params ps svs dArgs rv σ' ρRes ρF' hnd.2 hσ' hRes hInt' hFull')
  | ⟨x, .bDynamic⟩ :: ps, sArgs, dv :: dvs, _, σ, _, _, hnd, hσ, hRes, hInt, hFull => by
    simp only [List.map, noDupVars, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    simp only [buildStaticEnv] at hσ
    simp only [dynParamNames, bindDynEnv, Option.map_eq_some_iff] at hRes
    rcases hRes with ⟨ρR', hRes', rfl⟩
    simp only [interleaveVals, Option.map_eq_some_iff] at hInt; rcases hInt with ⟨rv, hInt', rfl⟩
    simp only [bindParams, Option.map_eq_some_iff] at hFull; rcases hFull with ⟨ρF', hFull', rfl⟩
    have hfresh : σ x = none := buildStaticEnv_none_of_not_mem ps sArgs σ x hnd.1 hσ
    exact envMatch_update_dyn_fresh
      (envMatch_mix_params ps sArgs dvs rv σ ρR' ρF' hnd.2 hσ hRes' hInt' hFull') hfresh

private theorem interleave_gives_envs :
    ∀ (ps : List Param) (svs dvs fvs : List Val), interleaveVals ps svs dvs = some fvs →
      (∃ ρR, bindDynEnv (dynParamNames ps) dvs = some ρR) ∧ (∃ ρF, bindParams ps fvs = some ρF)
  | [], [], [], _, h => by
    simp only [interleaveVals, Option.some.injEq] at h; subst h
    exact ⟨⟨envEmpty, rfl⟩, ⟨envEmpty, rfl⟩⟩
  | [], [], _ :: _, _, h | [], _ :: _, _, _, h => by simp [interleaveVals] at h
  | ⟨_, .bStatic⟩ :: _, [], _, _, h | ⟨_, .bDynamic⟩ :: _, _, [], _, h => by
    simp [interleaveVals] at h
  | ⟨x, .bStatic⟩ :: ps, sv :: svs, dvs, _, h => by
    simp only [interleaveVals, Option.map_eq_some_iff] at h; rcases h with ⟨rv, h', rfl⟩
    rcases interleave_gives_envs ps svs dvs rv h' with ⟨hR, ⟨ρF, hF⟩⟩
    exact ⟨hR, ⟨envUpdate ρF x sv, by simp [bindParams, hF]⟩⟩
  | ⟨x, .bDynamic⟩ :: ps, svs, dv :: dvs, _, h => by
    simp only [interleaveVals, Option.map_eq_some_iff] at h; rcases h with ⟨rv, h', rfl⟩
    rcases interleave_gives_envs ps svs dvs rv h' with ⟨⟨ρR, hR⟩, ⟨ρF, hF⟩⟩
    exact ⟨⟨envUpdate ρR x dv, by simp [dynParamNames, bindDynEnv, hR]⟩,
           ⟨envUpdate ρF x dv, by simp [bindParams, hF]⟩⟩

/--
  Main Theorem (First Futamura Projection / Observational Equivalence for Zed `mix`):
  Evaluating the residualized function `rf = mix(f, staticArgs)` on `dynArgs`
  produces the exact same return value AND observable I/O trace as directly
  evaluating `f` on the interleaved `(staticArgs, dynArgs)` vector.
-/
theorem mix_observational_equiv
    (oracle : PortOracle) (f : MixFn) (sArgs dArgs fullArgs : List Val) (rf : ResidualFn)
    (hmix : mix f sArgs = some rf)
    (hint : interleaveVals f.params sArgs dArgs = some fullArgs) :
    evalResidual oracle rf dArgs = evalFn oracle f fullArgs := by
  unfold mix at hmix
  split at hmix
  · rename_i hnd
    cases hσ : buildStaticEnv f.params sArgs with
    | none => simp [hσ] at hmix
    | some σ =>
      simp only [hσ, Option.some.injEq] at hmix; subst hmix
      rcases interleave_gives_envs f.params sArgs dArgs fullArgs hint with ⟨⟨ρRes, hRes⟩, ⟨ρFull, hFull⟩⟩
      simp only [evalResidual, evalFn, hRes, hFull, Option.map_some, Option.some.injEq]
      exact peExpr_sound oracle σ ρRes ρFull
        (envMatch_mix_params f.params sArgs dArgs fullArgs σ ρRes ρFull hnd hσ hRes hint hFull)
        f.body
  · simp at hmix

/-! ## Section 5: Binding-Time Analysis Completeness & Static Variable Elimination -/

abbrev BTEnv := Var → BindingTime

/-- Binding-time analysis classifying expressions as `#static` or `#dynamic`. -/
def btaExpr (β : BTEnv) : Expr → BindingTime
  | .lit _ => .bStatic
  | .var x => β x
  | .neg e => btaExpr β e
  | .binop _ l r => match btaExpr β l, btaExpr β r with
    | .bStatic, .bStatic => .bStatic | _, _ => .bDynamic
  | .ite c t e => match btaExpr β c, btaExpr β t, btaExpr β e with
    | .bStatic, .bStatic, .bStatic => .bStatic | _, _, _ => .bDynamic
  | .letIn x rhs body => match btaExpr β rhs with
    | .bStatic => btaExpr (fun y => if y == x then .bStatic else β y) body
    | .bDynamic => .bDynamic
  | .portRead _ | .portWrite _ _ => .bDynamic

/-- Completeness of `#static` binding time: every `#static` expression folds to a literal. -/
theorem bta_static_folds_to_lit (e : Expr) :
    ∀ (β : BTEnv) (σ : StaticEnv),
      (∀ x, β x = .bStatic → ∃ v, σ x = some v) →
      btaExpr β e = .bStatic → ∃ v, peExpr σ e = .lit v := by
  induction e with
  | lit v => intro _ _ _ _; exact ⟨v, rfl⟩
  | var x => intro β σ hcov hbt; rcases hcov x hbt with ⟨v, hv⟩; exact ⟨v, by simp [peExpr, hv]⟩
  | neg e ih =>
    intro β σ hcov hbt; rcases ih β σ hcov hbt with ⟨v, hv⟩
    exact ⟨evalNeg v, by simp [peExpr, hv]⟩
  | binop op l r ihl ihr =>
    intro β σ hcov hbt; simp only [btaExpr] at hbt
    cases hl : btaExpr β l <;> cases hr : btaExpr β r <;> simp [hl, hr] at hbt
    rcases ihl β σ hcov hl with ⟨v1, hv1⟩; rcases ihr β σ hcov hr with ⟨v2, hv2⟩
    cases v1 with
    | err e => exact ⟨.err e, by simp [peExpr, hv1, hv2]⟩
    | int n => exact ⟨evalBinOp op (.int n) v2, by simp [peExpr, hv1, hv2]⟩
    | bool b => exact ⟨evalBinOp op (.bool b) v2, by simp [peExpr, hv1, hv2]⟩
    | tag k => exact ⟨evalBinOp op (.tag k) v2, by simp [peExpr, hv1, hv2]⟩
  | ite c t e ihc iht ihe =>
    intro β σ hcov hbt; simp only [btaExpr] at hbt
    cases hc : btaExpr β c <;> cases ht : btaExpr β t <;> cases he : btaExpr β e <;>
      simp [hc, ht, he] at hbt
    rcases ihc β σ hcov hc with ⟨vc, hvc⟩
    rcases iht β σ hcov ht with ⟨vt, hvt⟩
    rcases ihe β σ hcov he with ⟨ve, hve⟩
    cases vc with
    | bool b =>
      cases b with
      | false => exact ⟨ve, by simp [peExpr, hvc, hve]⟩
      | true => exact ⟨vt, by simp [peExpr, hvc, hvt]⟩
    | err err => exact ⟨.err err, by simp [peExpr, hvc]⟩
    | int _ | tag _ => exact ⟨.err .typeMismatch, by simp [peExpr, hvc]⟩
  | letIn x rhs body ihr ihb =>
    intro β σ hcov hbt; simp only [btaExpr] at hbt
    cases hr : btaExpr β rhs with
    | bDynamic => simp [hr] at hbt
    | bStatic =>
      simp only [hr] at hbt; rcases ihr β σ hcov hr with ⟨v, hv⟩
      have hcov' : ∀ y, (if y == x then BindingTime.bStatic else β y) = .bStatic →
          ∃ w, senvUpdate σ x (some v) y = some w := by
        intro y hy; by_cases hyx : y == x
        · exact ⟨v, by simp [senvUpdate, hyx]⟩
        · simp [hyx] at hy; rcases hcov y hy with ⟨w, hw⟩; exact ⟨w, by simp [senvUpdate, hyx, hw]⟩
      rcases ihb _ (senvUpdate σ x (some v)) hcov' hbt with ⟨w, hw⟩
      exact ⟨w, by simp [peExpr, hv, hw]⟩
  | portRead _ | portWrite _ _ => intro _ _ _ hbt; simp [btaExpr] at hbt

/-- Decidable check for whether variable `x` occurs free in expression `e`. -/
def hasFreeVar (x : Var) : Expr → Bool
  | .lit _ => false
  | .var y => y == x
  | .neg e => hasFreeVar x e
  | .binop _ l r => hasFreeVar x l || hasFreeVar x r
  | .ite c t e => hasFreeVar x c || hasFreeVar x t || hasFreeVar x e
  | .letIn y rhs body => hasFreeVar x rhs || (if x == y then false else hasFreeVar x body)
  | .portRead _ => false
  | .portWrite _ arg => hasFreeVar x arg

/-- No `#static`-bound variable appears free anywhere in the residualized expression. -/
theorem peExpr_no_free_static_var (x : Var) (e : Expr) :
    ∀ (σ : StaticEnv) (v : Val), σ x = some v → hasFreeVar x (peExpr σ e) = false := by
  induction e with
  | lit _ | portRead _ => intro _ _ _; rfl
  | var y =>
    intro σ v hσ; simp only [peExpr]
    by_cases hyx : y == x
    · have hEq : y = x := beq_iff_eq.mp hyx; subst hEq; simp [hσ, hasFreeVar]
    · cases σ y with | some _ => rfl | none => simp [hasFreeVar, hyx]
  | neg e ih =>
    intro σ v hσ; have h1 := ih σ v hσ; simp only [peExpr]
    cases hpe : peExpr σ e with
    | lit _ => rfl
    | var _ | neg _ | binop _ _ _ | ite _ _ _ | letIn _ _ _ | portRead _ | portWrite _ _ =>
      rw [hpe] at h1; rw [hasFreeVar, h1]
  | binop op l r ihl ihr =>
    intro σ v hσ; have hl := ihl σ v hσ; have hr := ihr σ v hσ; simp only [peExpr]
    cases hpl : peExpr σ l with
    | lit v1 =>
      cases v1 with
      | err _ => rfl
      | int _ | bool _ | tag _ =>
        cases hpr : peExpr σ r with
        | lit _ => rfl
        | var _ | neg _ | binop _ _ _ | ite _ _ _ | letIn _ _ _ | portRead _ | portWrite _ _ =>
          rw [hpr] at hr; rw [hasFreeVar, hasFreeVar, hr]; rfl
    | var _ | neg _ | binop _ _ _ | ite _ _ _ | letIn _ _ _ | portRead _ | portWrite _ _ =>
      rw [hpl] at hl
      cases hpr : peExpr σ r <;> (rw [hpr] at hr; rw [hasFreeVar, hl, hr]; rfl)
  | ite c t e ihc iht ihe =>
    intro σ v hσ; have hc := ihc σ v hσ; have ht := iht σ v hσ; have he := ihe σ v hσ
    simp only [peExpr]
    cases hpc : peExpr σ c with
    | lit vc =>
      cases vc with
      | bool b => cases b <;> simp [ht, he]
      | err _ | int _ | tag _ => rfl
    | var _ | neg _ | binop _ _ _ | ite _ _ _ | letIn _ _ _ | portRead _ | portWrite _ _ =>
      rw [hpc] at hc; rw [hasFreeVar, hc, ht, he]; rfl
  | letIn y rhs body ihr ihb =>
    intro σ v hσ; have hr := ihr σ v hσ; simp only [peExpr]
    cases hpr : peExpr σ rhs with
    | lit w =>
      by_cases hxy : x == y
      · exact ihb (senvUpdate σ y (some w)) w (by simp [senvUpdate, hxy])
      · exact ihb (senvUpdate σ y (some w)) v (by simp [senvUpdate, hxy, hσ])
    | var _ | neg _ | binop _ _ _ | ite _ _ _ | letIn _ _ _ | portRead _ | portWrite _ _ =>
      rw [hpr] at hr; rw [hasFreeVar, hr, Bool.false_or]
      by_cases hxy : x == y
      · simp [hxy]
      · simp only [hxy, Bool.false_eq_true, ↓reduceIte]
        exact ihb (senvUpdate σ y none) v (by simp [senvUpdate, hxy, hσ])
  | portWrite _ arg ih => intro σ v hσ; simp only [peExpr, hasFreeVar]; exact ih σ v hσ

/-- Static branch pruning: when condition folds to `true`, the `else` branch is eliminated. -/
theorem peExpr_prunes_static_ite_true (σ : StaticEnv) (c t e : Expr)
    (hc : peExpr σ c = .lit (.bool true)) : peExpr σ (.ite c t e) = peExpr σ t := by
  simp [peExpr, hc]

/-! ## Section 6: Positive Specialization Witnesses & Negative-Control Counterexamples -/

/-- Witness 1: Multi-argument affine kernel `f(scale:#static, x:#dynamic, bias:#static, addMode:#static)`. -/
def affineFn : MixFn :=
  { params := [⟨0, .bStatic⟩, ⟨1, .bDynamic⟩, ⟨2, .bStatic⟩, ⟨3, .bStatic⟩]
    body := .ite (.var 3)
      (.binop .add (.binop .mul (.var 0) (.var 1)) (.var 2))
      (.binop .sub (.binop .mul (.var 0) (.var 1)) (.var 2)) }

theorem witness_affine_specializes_and_matches (oracle : PortOracle) (x : Int) :
    ∃ rf, mix affineFn [.int 3, .int 5, .bool true] = some rf ∧
      rf.body = .binop .add (.binop .mul (.lit (.int 3)) (.var 1)) (.lit (.int 5)) ∧
      evalResidual oracle rf [.int x] =
        evalFn oracle affineFn [.int 3, .int x, .int 5, .bool true] := by
  refine ⟨⟨[1], .binop .add (.binop .mul (.lit (.int 3)) (.var 1)) (.lit (.int 5))⟩, rfl, rfl, ?_⟩
  exact mix_observational_equiv oracle affineFn
    [.int 3, .int 5, .bool true] [.int x] [.int 3, .int x, .int 5, .bool true] _ rfl rfl

/-- Witness 2: Effectful function with `#static` port selector preserves exact I/O trace. -/
def effectFn : MixFn :=
  { params := [⟨0, .bStatic⟩, ⟨1, .bDynamic⟩]
    body := .ite (.var 0)
      (.letIn 2 (.portRead 7) (.portWrite 8 (.binop .add (.var 2) (.var 1))))
      (.portWrite 9 (.var 1)) }

theorem witness_effectful_trace_preserved (oracle : PortOracle) (d : Int) :
    ∃ rf, mix effectFn [.bool true] = some rf ∧
      evalResidual oracle rf [.int d] = evalFn oracle effectFn [.bool true, .int d] := by
  refine ⟨⟨[1], .letIn 2 (.portRead 7) (.portWrite 8 (.binop .add (.var 2) (.var 1)))⟩, rfl, ?_⟩
  exact mix_observational_equiv oracle effectFn [.bool true] [.int d] [.bool true, .int d] _ rfl rfl

/-- CE1: Duplicate parameter names (`#dynamic` shadowing `#static`) are rejected; naive `mix` is unsound. -/
def dupParamFn : MixFn :=
  { params := [⟨0, .bDynamic⟩, ⟨0, .bStatic⟩], body := .var 0 }

theorem ce1_dup_param_rejected_and_naive_unsound :
    mix dupParamFn [.int 99] = none ∧
    let naiveRf : ResidualFn := ⟨[0], peExpr (senvUpdate senvEmpty 0 (some (.int 99))) dupParamFn.body⟩
    evalResidual (fun _ => .int 0) naiveRf [.int 42] ≠
      evalFn (fun _ => .int 0) dupParamFn [.int 42, .int 99] :=
  ⟨rfl, by decide⟩

/-- CE2: Static argument arity mismatch is rejected; naive zero-filling breaks equivalence. -/
theorem ce2_static_arity_mismatch_rejected_and_naive_unsound :
    mix affineFn [.int 3] = none ∧
    let naiveRf : ResidualFn :=
      ⟨[1], peExpr (senvUpdate (senvUpdate (senvUpdate senvEmpty 0 (some (.int 3))) 2 (some (.int 0)))
        3 (some (.bool true))) affineFn.body⟩
    evalResidual (fun _ => .int 0) naiveRf [.int 10] ≠
      evalFn (fun _ => .int 0) affineFn [.int 3, .int 10, .int 5, .bool true] :=
  ⟨rfl, by decide⟩

/-- CE3: Dropping an unused effectful `let` binding breaks observable I/O trace equivalence. -/
theorem ce3_dropping_effectful_let_breaks_trace :
    let orig : Expr := .letIn 0 (.portWrite 1 (.lit (.int 7))) (.lit (.int 1))
    let dropped : Expr := .lit (.int 1)
    evalExpr (fun _ => .int 0) envEmpty dropped ≠ evalExpr (fun _ => .int 0) envEmpty orig := by
  decide

/-- CE4: Forgetting to clear a `#static` variable on dynamic `let` shadowing breaks equivalence. -/
theorem ce4_missing_shadow_clear_unsound :
    let σ := senvUpdate senvEmpty 0 (some (.int 10))
    let orig : Expr := .letIn 0 (.var 1) (.var 0)
    let buggyResidual : Expr := .letIn 0 (.var 1) (peExpr σ (.var 0))
    let ρRes := envUpdate envEmpty 1 (.int 55)
    let ρFull := envUpdate (envUpdate envEmpty 0 (.int 10)) 1 (.int 55)
    evalExpr (fun _ => .int 0) ρRes buggyResidual ≠ evalExpr (fun _ => .int 0) ρFull orig := by
  decide

/-- CE5: Eagerly evaluating an untaken static branch propagates spurious division-by-zero errors. -/
theorem ce5_eager_untaken_branch_unsound :
    let orig : Expr := .ite (.lit (.bool true)) (.lit (.int 7))
      (.binop .div (.lit (.int 1)) (.lit (.int 0)))
    let eagerWrong : Expr := .lit (evalBinOp .div (.int 1) (.int 0))
    evalExpr (fun _ => .int 0) envEmpty eagerWrong ≠ evalExpr (fun _ => .int 0) envEmpty orig := by
  decide

/-- CE6: A `#dynamic` parameter cannot be folded to a literal without static binding-time assignment. -/
theorem ce6_dynamic_var_not_static_lit :
    ∀ v : Val, peExpr senvEmpty (.var 0) ≠ .lit v := by
  intro v h; simp [peExpr, senvEmpty] at h

end ZedVerify.GenieZed014MixPartialEvalSound
