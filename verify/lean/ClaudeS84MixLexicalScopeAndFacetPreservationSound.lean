/-
  Wave 70 — Claude S84: Soundness of `mix(f, static_args...)` Partial Evaluation with
  Lexical Scope Resolution, Static-Arg Range Checking, and Dynamic-Param Range & Unit Preservation
  (`verify/lean/ClaudeS84MixLexicalScopeAndFacetPreservationSound.lean`).

  Standalone, zero-trust Lean 4.36.0 proof (pure `Init` only; zero Mathlib; zero escape hatches):
  - Models surface `mix(f, static_args...)` with lexical call-site resolution (respecting
    local/parameter shadowing of both `mix` and target `f`), parameter & return facets
    (base type, inclusive integer range `IntRange`, and physical unit `UnitTag`),
    left-to-right parameter shadowing, and local `let`-binding shadowing.
  - Proves exact Futamura Projection 1 equivalence `eval(mix(f, s), d) == eval(f, s, d)`
    across valid executions and fail-closed errors, exact dynamic-parameter range & unit
    facet preservation, curried multi-stage `mix` composition, complete constant folding
    of closed pure expressions, and 7 negative-control counterexamples (`CE1`–`CE7`).
-/
namespace ClaudeS84MixSound

/-! ## 1. Facets (Base Type, Integer Range, Unit), Values & Surface Expressions -/

abbrev Var := Nat
abbrev UnitTag := Nat

structure IntRange where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def IntRange.contains (r : IntRange) (n : Int) : Bool :=
  decide (r.lo ≤ n ∧ n ≤ r.hi)

inductive BaseTy where | int | bool deriving DecidableEq, Repr

structure Facet where
  base : BaseTy
  range : Option IntRange
  unit : UnitTag
  deriving DecidableEq, Repr

structure Param where
  name : Var
  facet : Facet
  deriving DecidableEq, Repr

inductive EvalErr where
  | unboundVar (x : Var) | typeMismatch | unitMismatch | rangeViolation | arityMismatch | divByZero
  deriving DecidableEq, Repr

inductive Val where
  | int (n : Int) (u : UnitTag) | bool (b : Bool) | err (e : EvalErr)
  deriving DecidableEq, Repr

def checkFacet (f : Facet) : Val → Option EvalErr
  | .err e => some e
  | .int n u =>
      if f.base != .int then some .typeMismatch
      else if u != f.unit then some .unitMismatch
      else match f.range with
        | none => none
        | some r => if r.contains n then none else some .rangeViolation
  | .bool _ => if f.base != .bool then some .typeMismatch else none

inductive BinOp where | add | sub | mul | eq | lt | div deriving DecidableEq, Repr

inductive Expr where
  | lit (v : Val)
  | var (x : Var)
  | neg (e : Expr)
  | binop (op : BinOp) (lhs rhs : Expr)
  | ite (cond thenE elseE : Expr)
  | letIn (x : Var) (rhs body : Expr)
  | effectRead (port : Nat)
  deriving DecidableEq, Repr

structure FnDecl where
  params : List Param
  retFacet : Facet
  body : Expr
  deriving DecidableEq, Repr

def isPureExpr : Expr → Bool
  | .lit _ | .var _ => true
  | .neg e => isPureExpr e
  | .binop _ l r => isPureExpr l && isPureExpr r
  | .ite c t e => isPureExpr c && isPureExpr t && isPureExpr e
  | .letIn _ r b => isPureExpr r && isPureExpr b
  | .effectRead _ => false

/-! ## 2. Call-Site Lexical Scope Resolution (Respecting Local/Param Shadowing) -/

inductive ScopeBinding where | localVal (v : Val) | fnRef (f : FnDecl) deriving DecidableEq, Repr
abbrev LexicalScope := List (Var × ScopeBinding)
abbrev ModuleEnv := Var → Option FnDecl

def resolveLexical (scope : LexicalScope) (x : Var) : Option ScopeBinding :=
  match scope with
  | [] => none
  | (y, b) :: rest => if x == y then some b else resolveLexical rest x

inductive CalleeRes where
  | shadowedLocal (v : Val) | resolvedFn (f : FnDecl) | builtinMix | unbound
  deriving DecidableEq, Repr

def resolveCallee (mixSym : Var) (modEnv : ModuleEnv) (scope : LexicalScope) (callee : Var) :
    CalleeRes :=
  match resolveLexical scope callee with
  | some (.localVal v) => .shadowedLocal v
  | some (.fnRef f) => .resolvedFn f
  | none =>
      match modEnv callee with
      | some f => .resolvedFn f
      | none => if callee == mixSym then .builtinMix else .unbound

def resolveMixTarget (modEnv : ModuleEnv) (scope : LexicalScope) (target : Var) : Option FnDecl :=
  match resolveLexical scope target with
  | some (.localVal _) => none
  | some (.fnRef f) => some f
  | none => modEnv target

theorem resolveCallee_local_shadows_mix
    (mixSym : Var) (modEnv : ModuleEnv) (scope : LexicalScope) (v : Val) :
    resolveCallee mixSym modEnv ((mixSym, .localVal v) :: scope) mixSym = .shadowedLocal v := by
  simp [resolveCallee, resolveLexical]

theorem resolveCallee_modFn_shadows_mix
    (mixSym : Var) (modEnv : ModuleEnv) (scope : LexicalScope) (f : FnDecl)
    (hnone : resolveLexical scope mixSym = none) (hmod : modEnv mixSym = some f) :
    resolveCallee mixSym modEnv scope mixSym = .resolvedFn f := by
  simp [resolveCallee, hnone, hmod]

theorem resolveMixTarget_local_shadows_modFn
    (modEnv : ModuleEnv) (scope : LexicalScope) (target : Var) (v : Val) :
    resolveMixTarget modEnv ((target, .localVal v) :: scope) target = none := by
  simp [resolveMixTarget, resolveLexical]

/-! ## 3. Reference Big-Step Semantics & Parameter Facet Binding -/

abbrev Env := Var → Option Val
abbrev PortOracle := Nat → Val

def envEmpty : Env := fun _ => none
def envUpdate (ρ : Env) (x : Var) (v : Val) : Env := fun y => if y == x then some v else ρ y
def envDrop (ρ : Env) (x : Var) : Env := fun y => if y == x then none else ρ y

def envDropList (ρ : Env) : List Var → Env
  | [] => ρ
  | x :: xs => envDropList (envDrop ρ x) xs

def evalNeg : Val → Val
  | .int n u => .int (-n) u | .bool b => .bool (!b) | .err e => .err e

def evalBinOp (op : BinOp) (v1 v2 : Val) : Val :=
  match v1, v2 with
  | .err e, _ => .err e
  | _, .err e => .err e
  | .int a u1, .int b u2 =>
      match op with
      | .add => if u1 == u2 then .int (a + b) u1 else .err .unitMismatch
      | .sub => if u1 == u2 then .int (a - b) u1 else .err .unitMismatch
      | .eq  => if u1 == u2 then .bool (a == b) else .err .unitMismatch
      | .lt  => if u1 == u2 then .bool (a < b) else .err .unitMismatch
      | .mul =>
          if u1 == 0 then .int (a * b) u2
          else if u2 == 0 then .int (a * b) u1
          else .err .unitMismatch
      | .div =>
          if b == 0 then .err .divByZero
          else if u2 == 0 then .int (a / b) u1
          else if u1 == u2 then .int (a / b) 0
          else .err .unitMismatch
  | .bool a, .bool b => match op with | .eq => .bool (a == b) | _ => .err .typeMismatch
  | _, _ => .err .typeMismatch

def evalExpr (oracle : PortOracle) (ρ : Env) : Expr → Val
  | .lit v => v
  | .var x => match ρ x with | some v => v | none => .err (.unboundVar x)
  | .neg e => evalNeg (evalExpr oracle ρ e)
  | .binop op l r => evalBinOp op (evalExpr oracle ρ l) (evalExpr oracle ρ r)
  | .ite c t e =>
      match evalExpr oracle ρ c with
      | .bool true => evalExpr oracle ρ t
      | .bool false => evalExpr oracle ρ e
      | .err err => .err err
      | _ => .err .typeMismatch
  | .letIn x rhs body => evalExpr oracle (envUpdate ρ x (evalExpr oracle ρ rhs)) body
  | .effectRead p => oracle p

def bindParams (ρ : Env) : List Param → List Val → Except EvalErr Env
  | [], [] => .ok ρ
  | p :: ps, v :: vs =>
      match checkFacet p.facet v with
      | some err => .error err
      | none => bindParams (envUpdate ρ p.name v) ps vs
  | _, _ => .error .arityMismatch

def applyRetFacet (rf : Facet) (v : Val) : Val :=
  match checkFacet rf v with | some err => .err err | none => v

def evalFn (oracle : PortOracle) (f : FnDecl) (args : List Val) : Val :=
  match bindParams envEmpty f.params args with
  | .error e => .err e
  | .ok ρ => applyRetFacet f.retFacet (evalExpr oracle ρ f.body)

/-! ## 4. Partial Evaluator `peExpr` and `mixFn` with Facet Preservation -/

def peExpr (σ : Env) : Expr → Expr
  | .lit v => .lit v
  | .var x => match σ x with | some v => .lit v | none => .var x
  | .neg e => match peExpr σ e with | .lit v => .lit (evalNeg v) | e' => .neg e'
  | .binop op l r =>
      match peExpr σ l, peExpr σ r with
      | .lit v1, .lit v2 => .lit (evalBinOp op v1 v2)
      | l', r' => .binop op l' r'
  | .ite c t e =>
      match peExpr σ c with
      | .lit (.bool true) => peExpr σ t
      | .lit (.bool false) => peExpr σ e
      | .lit (.err err) => .lit (.err err)
      | .lit _ => .lit (.err .typeMismatch)
      | c' => .ite c' (peExpr σ t) (peExpr σ e)
  | .letIn x rhs body =>
      let rhs' := peExpr σ rhs
      match rhs' with
      | .lit v => peExpr (envUpdate σ x v) body
      | _ => .letIn x rhs' (peExpr (envDrop σ x) body)
  | .effectRead p => .effectRead p

def mixFn (f : FnDecl) (staticArgs : List Val) : Except EvalErr FnDecl :=
  if staticArgs.length == 0 || staticArgs.length > f.params.length then
    .error .arityMismatch
  else
    let staticParams := f.params.take staticArgs.length
    let dynParams := f.params.drop staticArgs.length
    match bindParams envEmpty staticParams staticArgs with
    | .error e => .error e
    | .ok σ =>
        let σClean := envDropList σ (dynParams.map Param.name)
        .ok { params := dynParams, retFacet := f.retFacet, body := peExpr σClean f.body }

def evalMixResult (oracle : PortOracle) (r : Except EvalErr FnDecl) (dynArgs : List Val) : Val :=
  match r with | .error e => .err e | .ok res => evalFn oracle res dynArgs

/-! ## 5. Core Semantic Invariants & Futamura Projection 1 Soundness -/

def EnvCompat (σ ρRes ρOrig : Env) : Prop :=
  ∀ x, match σ x with | some v => ρOrig x = some v | none => ρOrig x = ρRes x

theorem envCompat_init (σ : Env) : EnvCompat σ envEmpty σ := by
  intro x; cases σ x <;> rfl

theorem envCompat_update_static {σ ρRes ρOrig : Env} {x : Var} {v : Val}
    (h : EnvCompat σ ρRes ρOrig) :
    EnvCompat (envUpdate σ x v) ρRes (envUpdate ρOrig x v) := by
  intro y; unfold envUpdate
  by_cases hy : (y == x) = true <;> simp [hy]; exact h y

theorem envCompat_drop_static {σ ρRes ρOrig : Env} {x : Var} {v : Val}
    (h : EnvCompat σ ρRes ρOrig) :
    EnvCompat (envDrop σ x) (envUpdate ρRes x v) (envUpdate ρOrig x v) := by
  intro y; unfold envDrop envUpdate
  by_cases hy : (y == x) = true <;> simp [hy]; exact h y

private theorem evalExpr_ite_congr (oracle : PortOracle) (ρRes ρOrig : Env)
    (c' c t' t e' e : Expr)
    (hc : evalExpr oracle ρRes c' = evalExpr oracle ρOrig c)
    (ht : evalExpr oracle ρRes t' = evalExpr oracle ρOrig t)
    (he : evalExpr oracle ρRes e' = evalExpr oracle ρOrig e) :
    evalExpr oracle ρRes (.ite c' t' e') = evalExpr oracle ρOrig (.ite c t e) := by
  simp only [evalExpr, hc]
  cases evalExpr oracle ρOrig c with
  | bool b => cases b <;> assumption
  | int _ _ => rfl
  | err _ => rfl

theorem peExpr_eval_equiv (oracle : PortOracle) (e : Expr) :
    ∀ {σ ρRes ρOrig : Env}, EnvCompat σ ρRes ρOrig →
      evalExpr oracle ρRes (peExpr σ e) = evalExpr oracle ρOrig e := by
  induction e with
  | lit _ => intro _ _ _ _; rfl
  | var x =>
      intro σ ρRes ρOrig hcompat
      have hx := hcompat x
      simp only [peExpr, evalExpr]
      cases hσ : σ x with
      | none => rw [hσ] at hx; simp [evalExpr, hx]
      | some v => rw [hσ] at hx; simp [evalExpr, hx]
  | neg e ih =>
      intro σ ρRes ρOrig hcompat
      have he := ih hcompat
      simp only [peExpr, evalExpr]
      cases hpe : peExpr σ e <;> simp [evalExpr, ← he, hpe]
  | binop op l r ihl ihr =>
      intro σ ρRes ρOrig hcompat
      have hl := ihl hcompat; have hr := ihr hcompat
      simp only [peExpr, evalExpr]
      cases hpl : peExpr σ l <;> cases hpr : peExpr σ r <;> simp [evalExpr, ← hl, ← hr, hpl, hpr]
  | ite c t e ihc iht ihe =>
      intro σ ρRes ρOrig hcompat
      have hc := ihc hcompat; have ht := iht hcompat; have he := ihe hcompat
      simp only [peExpr]
      cases hpc : peExpr σ c with
      | lit v =>
          rw [hpc] at hc; simp only [evalExpr] at hc
          simp only [evalExpr, ← hc]
          cases v with
          | bool b => cases b <;> simp [ht, he]
          | int _ _ => rfl
          | err _ => rfl
      | var _ | neg _ | binop _ _ _ | ite _ _ _ | letIn _ _ _ | effectRead _ =>
          rw [hpc] at hc
          exact evalExpr_ite_congr oracle ρRes ρOrig _ c _ t _ e hc ht he
  | letIn x rhs body ihr ihb =>
      intro σ ρRes ρOrig hcompat
      have hr := ihr hcompat
      simp only [peExpr]
      cases hpr : peExpr σ rhs with
      | lit v =>
          rw [hpr] at hr; simp only [evalExpr] at hr
          simp only [evalExpr, ← hr]
          exact ihb (envCompat_update_static hcompat)
      | var _ | neg _ | binop _ _ _ | ite _ _ _ | letIn _ _ _ | effectRead _ =>
          rw [hpr] at hr
          show evalExpr oracle (envUpdate ρRes x (evalExpr oracle ρRes _))
                (peExpr (envDrop σ x) body) =
               evalExpr oracle (envUpdate ρOrig x (evalExpr oracle ρOrig rhs)) body
          rw [hr]
          exact ihb (envCompat_drop_static hcompat)
  | effectRead _ => intro _ _ _ _; rfl

theorem bindParams_append (ps1 ps2 : List Param) (vs1 vs2 : List Val) (ρ : Env)
    (hlen : ps1.length = vs1.length) :
    bindParams ρ (ps1 ++ ps2) (vs1 ++ vs2) =
      match bindParams ρ ps1 vs1 with
      | .error e => .error e
      | .ok ρ1 => bindParams ρ1 ps2 vs2 := by
  induction ps1 generalizing vs1 ρ with
  | nil => cases vs1 with | nil => rfl | cons _ _ => cases hlen
  | cons p ps ih =>
      cases vs1 with
      | nil => cases hlen
      | cons v vs =>
          simp only [List.cons_append, bindParams]
          cases checkFacet p.facet v with
          | some _ => rfl
          | none => exact ih vs (envUpdate ρ p.name v) (Nat.succ.inj hlen)

theorem bindParams_agree_or_compat (ps : List Param) (vs : List Val) :
    ∀ (σ ρRes ρOrig : Env), EnvCompat σ ρRes ρOrig →
      match bindParams ρRes ps vs, bindParams ρOrig ps vs with
      | .error e1, .error e2 => e1 = e2
      | .ok ρRes', .ok ρOrig' => EnvCompat (envDropList σ (ps.map Param.name)) ρRes' ρOrig'
      | _, _ => False := by
  induction ps generalizing vs with
  | nil => intro σ ρRes ρOrig hcompat; cases vs with | nil => exact hcompat | cons _ _ => rfl
  | cons p ps ih =>
      intro σ ρRes ρOrig hcompat
      cases vs with
      | nil => rfl
      | cons v vs =>
          simp only [bindParams, List.map_cons, envDropList]
          cases checkFacet p.facet v with
          | some _ => rfl
          | none =>
              exact ih vs (envDrop σ p.name) (envUpdate ρRes p.name v) (envUpdate ρOrig p.name v)
                (envCompat_drop_static hcompat)

/-- **Main Theorem (Futamura Projection 1 Soundness):**
    For any function `f`, non-empty static prefix `s` (`1 ≤ s.length ≤ f.params.length`),
    dynamic suffix `d`, and port oracle `oracle`, `eval(mix(f, s), d) == eval(f, s ++ d)`. -/
theorem mixFn_futamura1_sound
    (oracle : PortOracle) (f : FnDecl) (s d : List Val)
    (hne : 0 < s.length) (hle : s.length ≤ f.params.length) :
    evalMixResult oracle (mixFn f s) d = evalFn oracle f (s ++ d) := by
  have hcond : (s.length == 0 || s.length > f.params.length) = false := by
    have h1 : (s.length == 0) = false := beq_false_of_ne (Nat.ne_of_gt hne)
    have h2 : decide (s.length > f.params.length) = false := decide_eq_false (Nat.not_lt.mpr hle)
    simp [h1, h2]
  have htakelen : (f.params.take s.length).length = s.length := by
    simp [List.length_take, Nat.min_eq_left hle]
  have hbind : bindParams envEmpty f.params (s ++ d) =
      match bindParams envEmpty (f.params.take s.length) s with
      | .error e => .error e
      | .ok ρ1 => bindParams ρ1 (f.params.drop s.length) d := by
    conv => lhs; rw [← List.take_append_drop s.length f.params]
    exact bindParams_append _ _ _ _ envEmpty htakelen
  unfold evalMixResult mixFn evalFn
  rw [hcond, hbind]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hstatic : bindParams envEmpty (f.params.take s.length) s with
  | error e => rfl
  | ok σ =>
      have hdyn := bindParams_agree_or_compat (f.params.drop s.length) d σ envEmpty σ
        (envCompat_init σ)
      dsimp only
      cases hres : bindParams envEmpty (f.params.drop s.length) d with
      | error e1 =>
          rw [hres] at hdyn
          cases horig : bindParams σ (f.params.drop s.length) d with
          | error e2 => rw [horig] at hdyn; exact congrArg Val.err hdyn
          | ok _ => rw [horig] at hdyn; exact False.elim hdyn
      | ok ρRes =>
          rw [hres] at hdyn
          cases horig : bindParams σ (f.params.drop s.length) d with
          | error _ => rw [horig] at hdyn; exact False.elim hdyn
          | ok ρOrig =>
              rw [horig] at hdyn
              exact congrArg (applyRetFacet f.retFacet) (peExpr_eval_equiv oracle f.body hdyn)

/-- **Dynamic-Parameter Range & Unit Facet Preservation Theorem.** -/
theorem mixFn_preserves_dyn_facets
    (f res : FnDecl) (s : List Val) (hok : mixFn f s = .ok res) :
    res.params = f.params.drop s.length ∧
    res.retFacet = f.retFacet ∧
    (∀ i, (res.params[i]?).map Param.facet = (f.params[s.length + i]?).map Param.facet) := by
  unfold mixFn at hok
  split at hok
  · cases hok
  · dsimp only at hok
    split at hok
    · cases hok
    · cases hok
      refine ⟨rfl, rfl, ?_⟩
      intro i; simp [List.getElem?_drop]

/-- **Curried Multi-Stage `mix` Composition Theorem.** -/
theorem mixFn_curried_futamura_sound
    (oracle : PortOracle) (f f1 f2 : FnDecl) (s1 s2 d : List Val)
    (hne1 : 0 < s1.length) (hle1 : s1.length ≤ f.params.length)
    (hne2 : 0 < s2.length) (hle2 : s2.length ≤ f1.params.length)
    (hm1 : mixFn f s1 = .ok f1) (hm2 : mixFn f1 s2 = .ok f2) :
    evalFn oracle f2 d = evalFn oracle f (s1 ++ s2 ++ d) := by
  have h2 := mixFn_futamura1_sound oracle f1 s2 d hne2 hle2
  have h1 := mixFn_futamura1_sound oracle f s1 (s2 ++ d) hne1 hle1
  rw [hm2] at h2; rw [hm1] at h1
  simp only [evalMixResult] at h1 h2
  rw [h2, h1, List.append_assoc]

/-- **Complete Constant Folding for Pure Closed Expressions.** -/
def allVarsBound (σ : Env) : Expr → Prop
  | .lit _ | .effectRead _ => True
  | .var x => ∃ v, σ x = some v
  | .neg e => allVarsBound σ e
  | .binop _ l r => allVarsBound σ l ∧ allVarsBound σ r
  | .ite c t e => allVarsBound σ c ∧ allVarsBound σ t ∧ allVarsBound σ e
  | .letIn x r b => allVarsBound σ r ∧ ∀ v, allVarsBound (envUpdate σ x v) b

theorem peExpr_folds_pure_closed (e : Expr) :
    ∀ {σ : Env}, isPureExpr e = true → allVarsBound σ e → ∃ v, peExpr σ e = .lit v := by
  induction e with
  | lit v => intro _ _ _; exact ⟨v, rfl⟩
  | var x => intro σ _ ⟨v, hv⟩; exact ⟨v, by simp [peExpr, hv]⟩
  | neg e ih =>
      intro σ hp hb; obtain ⟨v, hv⟩ := ih hp hb; exact ⟨evalNeg v, by simp [peExpr, hv]⟩
  | binop op l r ihl ihr =>
      intro σ hp ⟨hbl, hbr⟩
      simp only [isPureExpr, Bool.and_eq_true] at hp
      obtain ⟨v1, hv1⟩ := ihl hp.1 hbl; obtain ⟨v2, hv2⟩ := ihr hp.2 hbr
      exact ⟨evalBinOp op v1 v2, by simp [peExpr, hv1, hv2]⟩
  | ite c t e ihc iht ihe =>
      intro σ hp ⟨hbc, hbt, hbe⟩
      simp only [isPureExpr, Bool.and_eq_true] at hp
      obtain ⟨vc, hvc⟩ := ihc hp.1.1 hbc
      cases vc with
      | bool b =>
          cases b with
          | true => obtain ⟨vt, hvt⟩ := iht hp.1.2 hbt; exact ⟨vt, by simp [peExpr, hvc, hvt]⟩
          | false => obtain ⟨ve, hve⟩ := ihe hp.2 hbe; exact ⟨ve, by simp [peExpr, hvc, hve]⟩
      | int _ _ => exact ⟨.err .typeMismatch, by simp [peExpr, hvc]⟩
      | err err => exact ⟨.err err, by simp [peExpr, hvc]⟩
  | letIn x r b ihr ihb =>
      intro σ hp ⟨hbr, hbb⟩
      simp only [isPureExpr, Bool.and_eq_true] at hp
      obtain ⟨vr, hvr⟩ := ihr hp.1 hbr; obtain ⟨vb, hvb⟩ := ihb hp.2 (hbb vr)
      exact ⟨vb, by simp [peExpr, hvr, hvb]⟩
  | effectRead _ => intro _ hp _; cases hp

/-! ## 6. Negative-Control Counterexamples (`CE1`–`CE7`) -/

private def unitDimless : UnitTag := 0
private def unitMeters : UnitTag := 1
private def unitSeconds : UnitTag := 2
private def facetIntAny : Facet := { base := .int, range := none, unit := unitDimless }
private def facetPos10 : Facet :=
  { base := .int, range := some { lo := 1, hi := 10 }, unit := unitDimless }
private def facetMetersPos : Facet :=
  { base := .int, range := some { lo := 0, hi := 100 }, unit := unitMeters }
private def zeroOracle : PortOracle := fun _ => .int 0 unitDimless

def resolveCalleeNaive (mixSym : Var) (modEnv : ModuleEnv) (callee : Var) : CalleeRes :=
  if callee == mixSym then .builtinMix
  else match modEnv callee with | some f => .resolvedFn f | none => .unbound

theorem ce1_callsite_mix_shadowing :
    let mixSym := 99
    let scope : LexicalScope := [(mixSym, .localVal (.int 7 unitDimless))]
    resolveCallee mixSym (fun _ => none) scope mixSym ≠
      resolveCalleeNaive mixSym (fun _ => none) mixSym := by decide

theorem ce2_callsite_target_shadowing :
    let fn0 : FnDecl := { params := [], retFacet := facetIntAny, body := .lit (.int 1 unitDimless) }
    let target := 5
    let modEnv : ModuleEnv := fun x => if x == target then some fn0 else none
    let scope : LexicalScope := [(target, .localVal (.int 42 unitDimless))]
    resolveMixTarget modEnv scope target ≠ modEnv target := by decide

def peExprLeakyLet (σ : Env) : Expr → Expr
  | .lit v => .lit v
  | .var x => match σ x with | some v => .lit v | none => .var x
  | .neg e => .neg (peExprLeakyLet σ e)
  | .binop op l r => .binop op (peExprLeakyLet σ l) (peExprLeakyLet σ r)
  | .ite c t e => .ite (peExprLeakyLet σ c) (peExprLeakyLet σ t) (peExprLeakyLet σ e)
  | .letIn x rhs body => .letIn x (peExprLeakyLet σ rhs) (peExprLeakyLet σ body)
  | .effectRead p => .effectRead p

theorem ce3_body_let_shadowing_necessary :
    let f : FnDecl := {
      params := [{ name := 0, facet := facetIntAny }, { name := 1, facet := facetIntAny }]
      retFacet := facetIntAny, body := .letIn 0 (.var 1) (.var 0) }
    let s := [Val.int 10 unitDimless]; let d := [Val.int 99 unitDimless]
    let buggyRes : FnDecl := {
      params := [{ name := 1, facet := facetIntAny }], retFacet := facetIntAny
      body := peExprLeakyLet (envUpdate envEmpty 0 (.int 10 unitDimless)) f.body }
    evalFn zeroOracle buggyRes d ≠ evalFn zeroOracle f (s ++ d) := by decide

theorem ce4_param_shadowing_necessary :
    let f : FnDecl := {
      params := [{ name := 0, facet := facetIntAny }, { name := 0, facet := facetIntAny }]
      retFacet := facetIntAny, body := .var 0 }
    let s := [Val.int 10 unitDimless]; let d := [Val.int 77 unitDimless]
    let buggyRes : FnDecl := {
      params := [{ name := 0, facet := facetIntAny }], retFacet := facetIntAny
      body := peExpr (envUpdate envEmpty 0 (.int 10 unitDimless)) f.body }
    evalFn zeroOracle buggyRes d ≠ evalFn zeroOracle f (s ++ d) := by decide

theorem ce5_static_range_check_necessary :
    let f : FnDecl := {
      params := [{ name := 0, facet := facetPos10 }, { name := 1, facet := facetIntAny }]
      retFacet := facetIntAny, body := .binop .add (.var 0) (.var 1) }
    let sBad := [Val.int 999 unitDimless]; let d := [Val.int 1 unitDimless]
    let buggyRes : FnDecl := {
      params := [{ name := 1, facet := facetIntAny }], retFacet := facetIntAny
      body := peExpr (envUpdate envEmpty 0 (.int 999 unitDimless)) f.body }
    evalFn zeroOracle buggyRes d ≠ evalFn zeroOracle f (sBad ++ d) ∧
      evalMixResult zeroOracle (mixFn f sBad) d = .err .rangeViolation := by decide

theorem ce6_dyn_range_preservation_necessary :
    let f : FnDecl := {
      params := [{ name := 0, facet := facetIntAny }, { name := 1, facet := facetPos10 }]
      retFacet := facetIntAny, body := .binop .add (.var 0) (.var 1) }
    let s := [Val.int 2 unitDimless]; let dBad := [Val.int 50 unitDimless]
    let buggyRes : FnDecl := {
      params := [{ name := 1, facet := { facetPos10 with range := none } }]
      retFacet := facetIntAny
      body := peExpr (envUpdate envEmpty 0 (.int 2 unitDimless)) f.body }
    evalFn zeroOracle buggyRes dBad ≠ evalFn zeroOracle f (s ++ dBad) ∧
      evalMixResult zeroOracle (mixFn f s) dBad = .err .rangeViolation := by decide

theorem ce7_dyn_unit_preservation_necessary :
    let f : FnDecl := {
      params := [{ name := 0, facet := facetIntAny }, { name := 1, facet := facetMetersPos }]
      retFacet := { base := .int, range := none, unit := unitMeters }
      body := .binop .mul (.var 0) (.var 1) }
    let s := [Val.int 2 unitDimless]; let dBad := [Val.int 5 unitSeconds]
    let buggyRes : FnDecl := {
      params := [{ name := 1, facet := { facetMetersPos with unit := unitSeconds } }]
      retFacet := { base := .int, range := none, unit := unitSeconds }
      body := peExpr (envUpdate envEmpty 0 (.int 2 unitDimless)) f.body }
    evalFn zeroOracle buggyRes dBad ≠ evalFn zeroOracle f (s ++ dBad) ∧
      evalMixResult zeroOracle (mixFn f s) dBad = .err .unitMismatch := by decide

end ClaudeS84MixSound
