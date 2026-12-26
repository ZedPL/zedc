/-
  Wave 86 — S84: Universal Partial Evaluation `mix(p, s)` and First Futamura Projection
  Semantic Equivalence `eval(mix(p, s), d) == eval(p, s, d)`
  (`verify/lean/PartialEvalMixFutamuraFirstSound.lean`).

  Standalone, zero-trust Lean 4.36.0 proof (pure `Init` only; zero Mathlib; zero `sorry`;
  zero `axiom`; zero `admit`; zero `unsafe`; zero `implemented_by`):
  - Formalizes a two-level S84 partial evaluation IR with values, explicit error semantics,
    pure and trapping operators (`div`), conditionals, lexical `let`-bindings with shadowing,
    S84 `pe_barrier` dynamic boundaries, and Jones's Trick finite-domain `jonesDispatch`.
  - Formalizes binding-time analysis (BTA) over the `{static, dynamic}` lattice, arbitrary
    `SpecMask` / `SpecArg` static-dynamic parameter splitting with left-to-right shadowing,
    exact `StageLimits` budget-metered partial evaluation (`mixExprBudget` / `mixProgBudget`),
    and memoized residual caching (`MixCache`).
  - Proves exact First Futamura Projection equivalence `eval(mix(p, s), d) == eval(p, s, d)`
    across both normal values and fail-closed runtime errors, for arbitrary specialization
    budgets (including budget exhaustion), BTA static determinism and complete folding,
    S84 barrier preservation, memoization cache coherence, interpreter compilation
    `eval(mix(interp, src), d) == eval(interp, src, d)`, and curried multi-stage composition.
  - Includes 5 concrete negative-control counterexample / refutation theorems (`CE1`–`CE5`)
    demonstrating why each soundness guard is strictly necessary.
-/

namespace ZedVerify.PartialEvalMixFutamuraFirstSound

/-! ## 1. Identifiers, Binding-Time Lattice, Values & Error Semantics -/

abbrev Var := Nat

/-- Binding-time classification in the S84 two-level lattice (`static < dynamic`). -/
inductive BindingTime where
  | static
  | dynamic
  deriving DecidableEq, Repr

/-- Lattice join on binding times: dynamic taints static. -/
def btJoin : BindingTime → BindingTime → BindingTime
  | .static, .static => .static
  | _, _ => .dynamic

/-- Partial order `a ≤ b` on binding times (`static ≤ dynamic`). -/
def btLe : BindingTime → BindingTime → Bool
  | .static, _ => true
  | .dynamic, .dynamic => true
  | .dynamic, .static => false

theorem btJoin_comm (a b : BindingTime) : btJoin a b = btJoin b a := by
  cases a <;> cases b <;> rfl

theorem btJoin_assoc (a b c : BindingTime) :
    btJoin (btJoin a b) c = btJoin a (btJoin b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem btJoin_idem (a : BindingTime) : btJoin a a = a := by
  cases a <;> rfl

theorem btJoin_static_left (a : BindingTime) : btJoin .static a = a := by
  cases a <;> rfl

theorem btJoin_dynamic_left (a : BindingTime) : btJoin .dynamic a = .dynamic := by
  cases a <;> rfl

theorem btJoin_eq_static_iff (a b : BindingTime) :
    btJoin a b = .static ↔ a = .static ∧ b = .static := by
  cases a <;> cases b <;> simp [btJoin]

inductive UnOp where
  | neg
  | not_
  deriving DecidableEq, Repr

inductive BinOp where
  | add
  | sub
  | mul
  | div
  | eq
  | lt
  | and_
  | or_
  deriving DecidableEq, Repr

inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  deriving DecidableEq, Repr

inductive EvalErr where
  | unboundVar (x : Var)
  | typeMismatch
  | divByZero
  | arityMismatch
  deriving DecidableEq, Repr

inductive EvalRes where
  | ok (v : Val)
  | err (e : EvalErr)
  deriving DecidableEq, Repr

def evalUnOp : UnOp → Val → EvalRes
  | .neg, .int n => .ok (.int (-n))
  | .not_, .bool b => .ok (.bool (!b))
  | _, _ => .err .typeMismatch

def evalBinOp : BinOp → Val → Val → EvalRes
  | .add, .int a, .int b => .ok (.int (a + b))
  | .sub, .int a, .int b => .ok (.int (a - b))
  | .mul, .int a, .int b => .ok (.int (a * b))
  | .div, .int a, .int b =>
      if b == 0 then .err .divByZero else .ok (.int (a / b))
  | .eq, .int a, .int b => .ok (.bool (a == b))
  | .eq, .bool a, .bool b => .ok (.bool (a == b))
  | .lt, .int a, .int b => .ok (.bool (decide (a < b)))
  | .and_, .bool a, .bool b => .ok (.bool (a && b))
  | .or_, .bool a, .bool b => .ok (.bool (a || b))
  | _, _, _ => .err .typeMismatch

/-! ## 2. Environments & Split-Environment Agreement Invariant -/

abbrev Env := List (Var × Val)

def envLookup : Env → Var → Option Val
  | [], _ => none
  | (y, v) :: rest, x => if y == x then some v else envLookup rest x

def envExtend (env : Env) (x : Var) (v : Val) : Env :=
  (x, v) :: env

def envRemove : Env → Var → Env
  | [], _ => []
  | (y, v) :: rest, x =>
      if y == x then envRemove rest x else (y, v) :: envRemove rest x

theorem envLookup_extend_same (env : Env) (x : Var) (v : Val) :
    envLookup (envExtend env x v) x = some v := by
  simp [envExtend, envLookup]

theorem envLookup_extend_ne (env : Env) (x y : Var) (v : Val) (h : x ≠ y) :
    envLookup (envExtend env x v) y = envLookup env y := by
  have hbeq : (x == y) = false := beq_false_of_ne h
  simp [envExtend, envLookup, hbeq]

theorem envLookup_remove_same (env : Env) (x : Var) :
    envLookup (envRemove env x) x = none := by
  induction env with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨y, v⟩
      by_cases h : y = x
      · subst h
        simp [envRemove, ih]
      · have hbeq : (y == x) = false := beq_false_of_ne h
        simp [envRemove, envLookup, hbeq, ih]

theorem envLookup_remove_ne (env : Env) (x y : Var) (h : x ≠ y) :
    envLookup (envRemove env x) y = envLookup env y := by
  induction env with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨z, v⟩
      by_cases hzx : z = x
      · subst hzx
        have hzy : (z == y) = false := beq_false_of_ne h
        simp [envRemove, envLookup, hzy, ih]
      · have hzx_f : (z == x) = false := beq_false_of_ne hzx
        by_cases hzy : z = y
        · subst hzy
          simp [envRemove, envLookup, hzx_f]
        · have hzy_f : (z == y) = false := beq_false_of_ne hzy
          simp [envRemove, envLookup, hzx_f, hzy_f, ih]

theorem envLookup_append (e1 e2 : Env) (x : Var) :
    envLookup (e1 ++ e2) x =
      match envLookup e1 x with
      | some v => some v
      | none => envLookup e2 x := by
  induction e1 with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨y, v⟩
      by_cases h : y = x
      · subst h
        simp [envLookup]
      · have hbeq : (y == x) = false := beq_false_of_ne h
        simp [envLookup, hbeq, ih]

/-- Core split-environment agreement invariant: looking up any variable `x` in the static
    environment `σ`, falling back to the dynamic environment `δ`, agrees identically with
    looking up `x` in the full runtime environment `full`. -/
def envAgrees (σ δ full : Env) : Prop :=
  ∀ x : Var,
    (match envLookup σ x with
     | some v => some v
     | none => envLookup δ x) = envLookup full x

theorem envAgrees_empty : envAgrees [] [] [] := by
  intro x
  rfl

theorem envAgrees_append (σ δ : Env) : envAgrees σ δ (σ ++ δ) := by
  intro x
  exact (envLookup_append σ δ x).symm

theorem envAgrees_extend_static {σ δ full : Env} (h : envAgrees σ δ full)
    (x : Var) (v : Val) :
    envAgrees (envExtend σ x v) δ (envExtend full x v) := by
  intro y
  by_cases hxy : x = y
  · subst hxy
    simp [envLookup_extend_same]
  · simp [envLookup_extend_ne _ _ _ _ hxy, h y]

theorem envAgrees_extend_dynamic {σ δ full : Env} (h : envAgrees σ δ full)
    (x : Var) (v : Val) :
    envAgrees (envRemove σ x) (envExtend δ x v) (envExtend full x v) := by
  intro y
  by_cases hxy : x = y
  · subst hxy
    simp [envLookup_remove_same, envLookup_extend_same]
  · simp [envLookup_remove_ne _ _ _ hxy, envLookup_extend_ne _ _ _ _ hxy, h y]

/-! ## 3. Core S84 Two-Level Expression IR & Big-Step Semantics -/

mutual
  /-- Core S84 expression IR supporting literals, variables, unary/binary operators
      (including trapping integer division), conditionals, lexical `let`-bindings, explicit
      S84 `peBarrier` residualization boundaries, and Jones's Trick finite-domain dispatch. -/
  inductive Expr where
    | lit (v : Val)
    | var (x : Var)
    | unOp (op : UnOp) (e : Expr)
    | binOp (op : BinOp) (lhs rhs : Expr)
    | ite (cond thenBr elseBr : Expr)
    | letE (x : Var) (rhs body : Expr)
    | peBarrier (e : Expr)
    | jonesDispatch (scrut : Expr) (cases : CaseList) (defaultBr : Expr)
    deriving DecidableEq, Repr

  /-- Finite-domain dispatch branch list for Jones's Trick specialization. -/
  inductive CaseList where
    | nil
    | cons (key : Int) (branch : Expr) (rest : CaseList)
    deriving DecidableEq, Repr
end

mutual
  /-- Big-step reference evaluator `evalExpr`. -/
  def evalExpr (env : Env) : Expr → EvalRes
    | .lit v => .ok v
    | .var x =>
        match envLookup env x with
        | some v => .ok v
        | none => .err (.unboundVar x)
    | .unOp op e =>
        match evalExpr env e with
        | .ok v => evalUnOp op v
        | .err err => .err err
    | .binOp op l r =>
        match evalExpr env l with
        | .err err => .err err
        | .ok vl =>
            match evalExpr env r with
            | .err err => .err err
            | .ok vr => evalBinOp op vl vr
    | .ite c t e =>
        match evalExpr env c with
        | .ok (.bool true) => evalExpr env t
        | .ok (.bool false) => evalExpr env e
        | .ok (.int _) => .err .typeMismatch
        | .err err => .err err
    | .letE x rhs body =>
        match evalExpr env rhs with
        | .ok v => evalExpr (envExtend env x v) body
        | .err err => .err err
    | .peBarrier e => evalExpr env e
    | .jonesDispatch scrut cases defBr =>
        match evalExpr env scrut with
        | .ok (.int n) =>
            match evalCases env n cases with
            | some res => res
            | none => evalExpr env defBr
        | .ok (.bool _) => .err .typeMismatch
        | .err err => .err err

  /-- Evaluates a Jones's Trick `CaseList` on integer scrutinee `n`. -/
  def evalCases (env : Env) (n : Int) : CaseList → Option EvalRes
    | .nil => none
    | .cons k br rest =>
        if k == n then some (evalExpr env br) else evalCases env n rest
end

mutual
  /-- Environment extensionality: two environments with identical lookups produce identical
      evaluation results on every expression. -/
  theorem evalExpr_env_ext {env1 env2 : Env}
      (heq : ∀ x, envLookup env1 x = envLookup env2 x) :
      ∀ e : Expr, evalExpr env1 e = evalExpr env2 e
    | .lit _ => rfl
    | .var x => by simp [evalExpr, heq x]
    | .unOp op e => by simp [evalExpr, evalExpr_env_ext heq e]
    | .binOp op l r => by simp [evalExpr, evalExpr_env_ext heq l, evalExpr_env_ext heq r]
    | .ite c t e => by
        simp [evalExpr, evalExpr_env_ext heq c, evalExpr_env_ext heq t, evalExpr_env_ext heq e]
    | .letE x rhs body => by
        have hrhs := evalExpr_env_ext heq rhs
        simp only [evalExpr, hrhs]
        cases evalExpr env2 rhs with
        | err _ => rfl
        | ok v =>
            apply evalExpr_env_ext
            intro y
            by_cases hxy : x = y
            · subst hxy
              simp [envLookup_extend_same]
            · simp [envLookup_extend_ne _ _ _ _ hxy, heq y]
    | .peBarrier e => by simp [evalExpr, evalExpr_env_ext heq e]
    | .jonesDispatch scrut cases defBr => by
        have hscrut := evalExpr_env_ext heq scrut
        simp only [evalExpr, hscrut]
        cases evalExpr env2 scrut with
        | err _ => rfl
        | ok v =>
            cases v with
            | bool _ => rfl
            | int n =>
                simp only [evalCases_env_ext heq n cases, evalExpr_env_ext heq defBr]

  theorem evalCases_env_ext {env1 env2 : Env}
      (heq : ∀ x, envLookup env1 x = envLookup env2 x) (n : Int) :
      ∀ (cs : CaseList), evalCases env1 n cs = evalCases env2 n cs
    | .nil => rfl
    | .cons k br rest => by
        simp only [evalCases]
        by_cases hkn : (k == n) = true
        · simp [hkn, evalExpr_env_ext heq br]
        · simp [hkn, evalCases_env_ext heq n rest]
end

/-- Wrapping an expression `e` in residual `let`-bindings for a static environment `σ`
    (used as the fail-safe fallback when specialization budget reaches `0`). -/
def wrapEnv : Env → Expr → Expr
  | [], e => e
  | (x, v) :: rest, e => wrapEnv rest (.letE x (.lit v) e)

/-- `wrapEnv` binds the tail of `σ` outer and the head of `σ` inner, preserving exact
    left-to-right shadowing order of `σ ++ δ`. -/
theorem evalExpr_wrapEnv (σ δ : Env) (e : Expr) :
    evalExpr δ (wrapEnv σ e) = evalExpr (σ ++ δ) e := by
  induction σ generalizing e with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨x, v⟩
      simp only [wrapEnv, ih, List.cons_append]
      rfl

/-! ## 4. Universal Partial Evaluator `mixExpr` & Budget-Metered `mixExprBudget` -/

/-- Smart constructor for unary operator folding: folds `.ok` results, preserves traps lazily. -/
def mkUnOp (op : UnOp) (e' : Expr) : Expr :=
  match e' with
  | .lit v =>
      match evalUnOp op v with
      | .ok res => .lit res
      | .err _ => .unOp op (.lit v)
  | _ => .unOp op e'

/-- Smart constructor for binary operator folding: folds `.ok` results, preserves traps lazily. -/
def mkBinOp (op : BinOp) (l' r' : Expr) : Expr :=
  match l', r' with
  | .lit vl, .lit vr =>
      match evalBinOp op vl vr with
      | .ok res => .lit res
      | .err _ => .binOp op (.lit vl) (.lit vr)
  | _, _ => .binOp op l' r'

/-- Smart constructor for conditional specialization: eliminates dead branch on static bool. -/
def mkIte (c' t' e' : Expr) : Expr :=
  match c' with
  | .lit (.bool true) => t'
  | .lit (.bool false) => e'
  | _ => .ite c' t' e'

theorem evalExpr_mkUnOp (env : Env) (op : UnOp) (e' : Expr) :
    evalExpr env (mkUnOp op e') = evalExpr env (.unOp op e') := by
  cases e' with
  | lit v =>
      simp only [mkUnOp, evalExpr]
      cases h : evalUnOp op v with
      | ok res => simp [evalExpr]
      | err _ => simp [evalExpr, h]
  | var _ | unOp _ _ | binOp _ _ _ | ite _ _ _ | letE _ _ _ | peBarrier _ | jonesDispatch _ _ _ =>
      rfl

theorem evalExpr_mkBinOp (env : Env) (op : BinOp) (l' r' : Expr) :
    evalExpr env (mkBinOp op l' r') = evalExpr env (.binOp op l' r') := by
  cases l' with
  | lit vl =>
      cases r' with
      | lit vr =>
          simp only [mkBinOp, evalExpr]
          cases h : evalBinOp op vl vr with
          | ok res => simp [evalExpr]
          | err _ => simp [evalExpr, h]
      | var _ | unOp _ _ | binOp _ _ _ | ite _ _ _ | letE _ _ _ | peBarrier _ | jonesDispatch _ _ _ =>
          rfl
  | var _ | unOp _ _ | binOp _ _ _ | ite _ _ _ | letE _ _ _ | peBarrier _ | jonesDispatch _ _ _ =>
      rfl

theorem evalExpr_mkIte (env : Env) (c' t' e' : Expr) :
    evalExpr env (mkIte c' t' e') = evalExpr env (.ite c' t' e') := by
  cases c' with
  | lit v =>
      cases v with
      | bool b => cases b <;> rfl
      | int _ => rfl
  | var _ | unOp _ _ | binOp _ _ _ | ite _ _ _ | letE _ _ _ | peBarrier _ | jonesDispatch _ _ _ =>
      rfl

mutual
  /-- Exact S84 expression partial evaluator `mixExpr`:
      - Substitutes statically bound variables to `.lit v`.
      - Folds pure static `unOp` and `binOp` ONLY when evaluation succeeds (`.ok v`);
        static traps (e.g., `1 / 0`) are preserved as residual expressions so untaken
        branches never abort specialization and taken branches raise the exact error.
      - Eliminates dead branches on statically known `ite` conditions.
      - Eliminates static `let`-bindings and removes shadowed static variables (`envRemove`)
        before specializing the body of a dynamic `let`-binding.
      - Preserves `peBarrier` boundaries (never strips or folds across a barrier).
      - Performs Jones's Trick specialization on `jonesDispatch` (folding to the selected
        branch when `scrut` is static, or specializing every branch when dynamic). -/
  def mixExpr (σ : Env) : Expr → Expr
    | .lit v => .lit v
    | .var x =>
        match envLookup σ x with
        | some v => .lit v
        | none => .var x
    | .unOp op e => mkUnOp op (mixExpr σ e)
    | .binOp op l r => mkBinOp op (mixExpr σ l) (mixExpr σ r)
    | .ite c t e => mkIte (mixExpr σ c) (mixExpr σ t) (mixExpr σ e)
    | .letE x rhs body =>
        let rhs' := mixExpr σ rhs
        match rhs' with
        | .lit v => mixExpr (envExtend σ x v) body
        | _ => .letE x rhs' (mixExpr (envRemove σ x) body)
    | .peBarrier e => .peBarrier (mixExpr σ e)
    | .jonesDispatch scrut cases defBr =>
        let scrut' := mixExpr σ scrut
        match scrut' with
        | .lit (.int n) =>
            match mixSelectCase σ n cases with
            | some br' => br'
            | none => mixExpr σ defBr
        | _ => .jonesDispatch scrut' (mixCases σ cases) (mixExpr σ defBr)

  /-- Specializes all branches in a Jones's Trick dispatch table. -/
  def mixCases (σ : Env) : CaseList → CaseList
    | .nil => .nil
    | .cons k br rest => .cons k (mixExpr σ br) (mixCases σ rest)

  /-- Static Jones's Trick selection: selects and specializes the matching branch if present. -/
  def mixSelectCase (σ : Env) (n : Int) : CaseList → Option Expr
    | .nil => none
    | .cons k br rest =>
        if k == n then some (mixExpr σ br) else mixSelectCase σ n rest
end

mutual
  /-- `StageLimits`-metered partial evaluator `mixExprBudget`:
      When `budget = 0`, fails safe by residualizing `wrapEnv σ e` without losing any
      static bindings or altering runtime semantics. -/
  def mixExprBudget : Nat → Env → Expr → Expr
    | 0, σ, e => wrapEnv σ e
    | _ + 1, _, .lit v => .lit v
    | _ + 1, σ, .var x =>
        match envLookup σ x with
        | some v => .lit v
        | none => .var x
    | b + 1, σ, .unOp op e => mkUnOp op (mixExprBudget b σ e)
    | b + 1, σ, .binOp op l r => mkBinOp op (mixExprBudget b σ l) (mixExprBudget b σ r)
    | b + 1, σ, .ite c t e => mkIte (mixExprBudget b σ c) (mixExprBudget b σ t) (mixExprBudget b σ e)
    | b + 1, σ, .letE x rhs body =>
        let rhs' := mixExprBudget b σ rhs
        match rhs' with
        | .lit v => mixExprBudget b (envExtend σ x v) body
        | _ => .letE x rhs' (mixExprBudget b (envRemove σ x) body)
    | b + 1, σ, .peBarrier e => .peBarrier (mixExprBudget b σ e)
    | b + 1, σ, .jonesDispatch scrut cases defBr =>
        let scrut' := mixExprBudget b σ scrut
        match scrut' with
        | .lit (.int n) =>
            match mixSelectCaseBudget b σ n cases with
            | some br' => br'
            | none => mixExprBudget b σ defBr
        | _ => .jonesDispatch scrut' (mixCasesBudget b σ cases) (mixExprBudget b σ defBr)

  def mixCasesBudget (b : Nat) (σ : Env) : CaseList → CaseList
    | .nil => .nil
    | .cons k br rest => .cons k (mixExprBudget b σ br) (mixCasesBudget b σ rest)

  def mixSelectCaseBudget (b : Nat) (σ : Env) (n : Int) : CaseList → Option Expr
    | .nil => none
    | .cons k br rest =>
        if k == n then some (mixExprBudget b σ br) else mixSelectCaseBudget b σ n rest
end

/-- Helper lemma: evaluating a residual `letE x rhs' body'` equals evaluating `letE x rhs body`
    when `rhs'` and `body'` agree with `rhs` and `body`. -/
theorem evalExpr_letE_congr (δ full : Env) (x : Var) (rhs' rhs body' body : Expr)
    (hrhs : evalExpr δ rhs' = evalExpr full rhs)
    (hbody : ∀ v, evalExpr (envExtend δ x v) body' = evalExpr (envExtend full x v) body) :
    evalExpr δ (.letE x rhs' body') = evalExpr full (.letE x rhs body) := by
  show (match evalExpr δ rhs' with
        | .ok v => evalExpr (envExtend δ x v) body'
        | .err err => .err err) =
       (match evalExpr full rhs with
        | .ok v => evalExpr (envExtend full x v) body
        | .err err => .err err)
  rw [hrhs]
  cases evalExpr full rhs with
  | err _ => rfl
  | ok v => exact hbody v

/-- Helper lemma: evaluating a residual `jonesDispatch` equals evaluating the original. -/
theorem evalExpr_jones_congr (δ full : Env) (scrut' scrut : Expr)
    (cases' cases : CaseList) (defBr' defBr : Expr)
    (hscrut : evalExpr δ scrut' = evalExpr full scrut)
    (hcases : ∀ n, evalCases δ n cases' = evalCases full n cases)
    (hdef : evalExpr δ defBr' = evalExpr full defBr) :
    evalExpr δ (.jonesDispatch scrut' cases' defBr') =
      evalExpr full (.jonesDispatch scrut cases defBr) := by
  show (match evalExpr δ scrut' with
        | .ok (.int n) =>
            match evalCases δ n cases' with
            | some res => res
            | none => evalExpr δ defBr'
        | .ok (.bool _) => .err .typeMismatch
        | .err err => .err err) =
       (match evalExpr full scrut with
        | .ok (.int n) =>
            match evalCases full n cases with
            | some res => res
            | none => evalExpr full defBr
        | .ok (.bool _) => .err .typeMismatch
        | .err err => .err err)
  rw [hscrut]
  cases evalExpr full scrut with
  | err _ => rfl
  | ok v =>
      cases v with
      | bool _ => rfl
      | int n => simp only [hcases n, hdef]

mutual
  /-- **Core Expression Soundness Theorem (`mixExpr_sound`)**:
      For every expression `e` and every split-agreeing environment triple `(σ, δ, full)`,
      evaluating the specialized expression `mixExpr σ e` in `δ` yields the exact same
      `EvalRes` (value or error) as evaluating `e` in `full`. -/
  theorem mixExpr_sound :
      ∀ (e : Expr) (σ δ full : Env),
        envAgrees σ δ full →
        evalExpr δ (mixExpr σ e) = evalExpr full e
    | .lit _, _, _, _, _ => rfl
    | .var x, σ, δ, full, h => by
        have hx := h x
        simp only [mixExpr, evalExpr]
        cases hs : envLookup σ x with
        | some v =>
            rw [hs] at hx
            simp [evalExpr, ← hx]
        | none =>
            rw [hs] at hx
            simp [evalExpr, ← hx]
    | .unOp op e, σ, δ, full, h => by
        simp only [mixExpr, evalExpr_mkUnOp]
        show (match evalExpr δ (mixExpr σ e) with
              | .ok v => evalUnOp op v
              | .err err => .err err) =
             (match evalExpr full e with
              | .ok v => evalUnOp op v
              | .err err => .err err)
        rw [mixExpr_sound e σ δ full h]
    | .binOp op l r, σ, δ, full, h => by
        simp only [mixExpr, evalExpr_mkBinOp]
        show (match evalExpr δ (mixExpr σ l) with
              | .err err => EvalRes.err err
              | .ok vl =>
                  match evalExpr δ (mixExpr σ r) with
                  | .err err => EvalRes.err err
                  | .ok vr => evalBinOp op vl vr) =
             (match evalExpr full l with
              | .err err => EvalRes.err err
              | .ok vl =>
                  match evalExpr full r with
                  | .err err => EvalRes.err err
                  | .ok vr => evalBinOp op vl vr)
        rw [mixExpr_sound l σ δ full h, mixExpr_sound r σ δ full h]
    | .ite c t e, σ, δ, full, h => by
        simp only [mixExpr, evalExpr_mkIte]
        show (match evalExpr δ (mixExpr σ c) with
              | .ok (.bool true) => evalExpr δ (mixExpr σ t)
              | .ok (.bool false) => evalExpr δ (mixExpr σ e)
              | .ok (.int _) => .err .typeMismatch
              | .err err => .err err) =
             (match evalExpr full c with
              | .ok (.bool true) => evalExpr full t
              | .ok (.bool false) => evalExpr full e
              | .ok (.int _) => .err .typeMismatch
              | .err err => .err err)
        rw [mixExpr_sound c σ δ full h, mixExpr_sound t σ δ full h, mixExpr_sound e σ δ full h]
    | .letE x rhs body, σ, δ, full, h => by
        have ihrhs := mixExpr_sound rhs σ δ full h
        simp only [mixExpr]
        cases hmr : mixExpr σ rhs with
        | lit v =>
            rw [hmr] at ihrhs
            simp only [evalExpr] at ihrhs
            simp only [evalExpr, ← ihrhs]
            exact mixExpr_sound body (envExtend σ x v) δ (envExtend full x v)
              (envAgrees_extend_static h x v)
        | var _ | unOp _ _ | binOp _ _ _ | ite _ _ _ | letE _ _ _ | peBarrier _ | jonesDispatch _ _ _ =>
            rw [hmr] at ihrhs
            exact evalExpr_letE_congr δ full x _ rhs _ body ihrhs (fun v =>
              mixExpr_sound body (envRemove σ x) (envExtend δ x v) (envExtend full x v)
                (envAgrees_extend_dynamic h x v))
    | .peBarrier e, σ, δ, full, h => by
        simp [mixExpr, evalExpr, mixExpr_sound e σ δ full h]
    | .jonesDispatch scrut cases defBr, σ, δ, full, h => by
        have ihs := mixExpr_sound scrut σ δ full h
        simp only [mixExpr]
        cases hms : mixExpr σ scrut with
        | lit v =>
            rw [hms] at ihs
            simp only [evalExpr] at ihs
            cases v with
            | int n =>
                simp only [evalExpr, ← ihs]
                have hsel := mixSelectCase_sound cases n σ δ full h
                cases hmsel : mixSelectCase σ n cases with
                | some br' =>
                    rw [hmsel] at hsel
                    simp [← hsel]
                | none =>
                    rw [hmsel] at hsel
                    simp [← hsel, mixExpr_sound defBr σ δ full h]
            | bool _ => simp [evalExpr, ← ihs]
        | var _ | unOp _ _ | binOp _ _ _ | ite _ _ _ | letE _ _ _ | peBarrier _ | jonesDispatch _ _ _ =>
            rw [hms] at ihs
            exact evalExpr_jones_congr δ full _ scrut _ cases _ defBr ihs
              (fun n => mixCases_sound cases n σ δ full h)
              (mixExpr_sound defBr σ δ full h)

  theorem mixCases_sound :
      ∀ (cs : CaseList) (n : Int) (σ δ full : Env),
        envAgrees σ δ full →
        evalCases δ n (mixCases σ cs) = evalCases full n cs
    | .nil, _, _, _, _, _ => rfl
    | .cons k br rest, n, σ, δ, full, h => by
        simp only [mixCases, evalCases]
        by_cases hkn : (k == n) = true
        · simp [hkn, mixExpr_sound br σ δ full h]
        · simp [hkn, mixCases_sound rest n σ δ full h]

  theorem mixSelectCase_sound :
      ∀ (cs : CaseList) (n : Int) (σ δ full : Env),
        envAgrees σ δ full →
        (mixSelectCase σ n cs).map (evalExpr δ) = evalCases full n cs
    | .nil, _, _, _, _, _ => rfl
    | .cons k br rest, n, σ, δ, full, h => by
        simp only [mixSelectCase, evalCases]
        by_cases hkn : (k == n) = true
        · simp [hkn, mixExpr_sound br σ δ full h]
        · simp [hkn, mixSelectCase_sound rest n σ δ full h]
end

mutual
  /-- **Budget-Exhaustion Soundness Theorem (`mixExprBudget_sound`)**:
      For EVERY specialization budget `budget : Nat` (including `budget = 0` or partial
      exhaustion mid-AST), `mixExprBudget` preserves exact evaluation semantics. -/
  theorem mixExprBudget_sound :
      ∀ (budget : Nat) (e : Expr) (σ δ full : Env),
        envAgrees σ δ full →
        evalExpr δ (mixExprBudget budget σ e) = evalExpr full e
    | 0, e, σ, δ, full, h => by
        simp only [mixExprBudget, evalExpr_wrapEnv]
        apply evalExpr_env_ext
        intro x
        rw [envLookup_append]
        exact h x
    | _ + 1, .lit _, _, _, _, _ => rfl
    | _ + 1, .var x, σ, δ, full, h => by
        have hx := h x
        simp only [mixExprBudget, evalExpr]
        cases hs : envLookup σ x with
        | some v =>
            rw [hs] at hx
            simp [evalExpr, ← hx]
        | none =>
            rw [hs] at hx
            simp [evalExpr, ← hx]
    | b + 1, .unOp op e, σ, δ, full, h => by
        simp only [mixExprBudget, evalExpr_mkUnOp]
        show (match evalExpr δ (mixExprBudget b σ e) with
              | .ok v => evalUnOp op v
              | .err err => .err err) =
             (match evalExpr full e with
              | .ok v => evalUnOp op v
              | .err err => .err err)
        rw [mixExprBudget_sound b e σ δ full h]
    | b + 1, .binOp op l r, σ, δ, full, h => by
        simp only [mixExprBudget, evalExpr_mkBinOp]
        show (match evalExpr δ (mixExprBudget b σ l) with
              | .err err => EvalRes.err err
              | .ok vl =>
                  match evalExpr δ (mixExprBudget b σ r) with
                  | .err err => EvalRes.err err
                  | .ok vr => evalBinOp op vl vr) =
             (match evalExpr full l with
              | .err err => EvalRes.err err
              | .ok vl =>
                  match evalExpr full r with
                  | .err err => EvalRes.err err
                  | .ok vr => evalBinOp op vl vr)
        rw [mixExprBudget_sound b l σ δ full h, mixExprBudget_sound b r σ δ full h]
    | b + 1, .ite c t e, σ, δ, full, h => by
        simp only [mixExprBudget, evalExpr_mkIte]
        show (match evalExpr δ (mixExprBudget b σ c) with
              | .ok (.bool true) => evalExpr δ (mixExprBudget b σ t)
              | .ok (.bool false) => evalExpr δ (mixExprBudget b σ e)
              | .ok (.int _) => .err .typeMismatch
              | .err err => .err err) =
             (match evalExpr full c with
              | .ok (.bool true) => evalExpr full t
              | .ok (.bool false) => evalExpr full e
              | .ok (.int _) => .err .typeMismatch
              | .err err => .err err)
        rw [mixExprBudget_sound b c σ δ full h, mixExprBudget_sound b t σ δ full h,
          mixExprBudget_sound b e σ δ full h]
    | b + 1, .letE x rhs body, σ, δ, full, h => by
        have ihrhs := mixExprBudget_sound b rhs σ δ full h
        simp only [mixExprBudget]
        cases hmr : mixExprBudget b σ rhs with
        | lit v =>
            rw [hmr] at ihrhs
            simp only [evalExpr] at ihrhs
            simp only [evalExpr, ← ihrhs]
            exact mixExprBudget_sound b body (envExtend σ x v) δ (envExtend full x v)
              (envAgrees_extend_static h x v)
        | var _ | unOp _ _ | binOp _ _ _ | ite _ _ _ | letE _ _ _ | peBarrier _ | jonesDispatch _ _ _ =>
            rw [hmr] at ihrhs
            exact evalExpr_letE_congr δ full x _ rhs _ body ihrhs (fun v =>
              mixExprBudget_sound b body (envRemove σ x) (envExtend δ x v) (envExtend full x v)
                (envAgrees_extend_dynamic h x v))
    | b + 1, .peBarrier e, σ, δ, full, h => by
        simp [mixExprBudget, evalExpr, mixExprBudget_sound b e σ δ full h]
    | b + 1, .jonesDispatch scrut cases defBr, σ, δ, full, h => by
        have ihs := mixExprBudget_sound b scrut σ δ full h
        simp only [mixExprBudget]
        cases hms : mixExprBudget b σ scrut with
        | lit v =>
            rw [hms] at ihs
            simp only [evalExpr] at ihs
            cases v with
            | int n =>
                simp only [evalExpr, ← ihs]
                have hsel := mixSelectCaseBudget_sound b cases n σ δ full h
                cases hmsel : mixSelectCaseBudget b σ n cases with
                | some br' =>
                    rw [hmsel] at hsel
                    simp [← hsel]
                | none =>
                    rw [hmsel] at hsel
                    simp [← hsel, mixExprBudget_sound b defBr σ δ full h]
            | bool _ => simp [evalExpr, ← ihs]
        | var _ | unOp _ _ | binOp _ _ _ | ite _ _ _ | letE _ _ _ | peBarrier _ | jonesDispatch _ _ _ =>
            rw [hms] at ihs
            exact evalExpr_jones_congr δ full _ scrut _ cases _ defBr ihs
              (fun n => mixCasesBudget_sound b cases n σ δ full h)
              (mixExprBudget_sound b defBr σ δ full h)

  theorem mixCasesBudget_sound (b : Nat) :
      ∀ (cs : CaseList) (n : Int) (σ δ full : Env),
        envAgrees σ δ full →
        evalCases δ n (mixCasesBudget b σ cs) = evalCases full n cs
    | .nil, _, _, _, _, _ => rfl
    | .cons k br rest, n, σ, δ, full, h => by
        simp only [mixCasesBudget, evalCases]
        by_cases hkn : (k == n) = true
        · simp [hkn, mixExprBudget_sound b br σ δ full h]
        · simp [hkn, mixCasesBudget_sound b rest n σ δ full h]

  theorem mixSelectCaseBudget_sound (b : Nat) :
      ∀ (cs : CaseList) (n : Int) (σ δ full : Env),
        envAgrees σ δ full →
        (mixSelectCaseBudget b σ n cs).map (evalExpr δ) = evalCases full n cs
    | .nil, _, _, _, _, _ => rfl
    | .cons k br rest, n, σ, δ, full, h => by
        simp only [mixSelectCaseBudget, evalCases]
        by_cases hkn : (k == n) = true
        · simp [hkn, mixExprBudget_sound b br σ δ full h]
        · simp [hkn, mixSelectCaseBudget_sound b rest n σ δ full h]
end

/-! ## 5. Binding-Time Analysis (BTA), Static Determinism, Complete Folding & Barrier Safety -/

abbrev BtEnv := Var → BindingTime

def btExtend (bt : BtEnv) (x : Var) (b : BindingTime) : BtEnv :=
  fun y => if x == y then b else bt y

mutual
  /-- Binding-time analysis over `Expr`. Note `peBarrier` unconditionally returns `.dynamic`. -/
  def btaExpr (bt : BtEnv) : Expr → BindingTime
    | .lit _ => .static
    | .var x => bt x
    | .unOp _ e => btaExpr bt e
    | .binOp _ l r => btJoin (btaExpr bt l) (btaExpr bt r)
    | .ite c t e => btJoin (btaExpr bt c) (btJoin (btaExpr bt t) (btaExpr bt e))
    | .letE x rhs body =>
        btJoin (btaExpr bt rhs) (btaExpr (btExtend bt x (btaExpr bt rhs)) body)
    | .peBarrier _ => .dynamic
    | .jonesDispatch scrut cases defBr =>
        btJoin (btaExpr bt scrut) (btJoin (btaCases bt cases) (btaExpr bt defBr))

  def btaCases (bt : BtEnv) : CaseList → BindingTime
    | .nil => .static
    | .cons _ br rest => btJoin (btaExpr bt br) (btaCases bt rest)
end

/-- Static environment `σ` satisfies BTA environment `bt` if every static variable is bound in `σ`. -/
def envSatisfiesBt (bt : BtEnv) (σ : Env) : Prop :=
  ∀ x : Var, bt x = .static → (envLookup σ x).isSome = true

theorem envSatisfiesBt_extend_static {bt : BtEnv} {σ : Env} (h : envSatisfiesBt bt σ)
    (x : Var) (v : Val) :
    envSatisfiesBt (btExtend bt x .static) (envExtend σ x v) := by
  intro y hy
  by_cases hxy : x = y
  · subst hxy
    simp [envLookup_extend_same]
  · have hbeq : (x == y) = false := beq_false_of_ne hxy
    simp only [btExtend, hbeq] at hy
    rw [envLookup_extend_ne _ _ _ _ hxy]
    exact h y hy

mutual
  /-- **BTA Complete Static Folding Theorem (`bta_static_complete_fold`)**:
      If `btaExpr bt e = .static`, `σ` satisfies `bt`, and `evalExpr (σ ++ δ) e = .ok v`,
      then `mixExpr σ e` folds completely to `.lit v` (zero residual computation). -/
  theorem bta_static_complete_fold :
      ∀ (e : Expr) (bt : BtEnv) (σ δ : Env) (v : Val),
        btaExpr bt e = .static →
        envSatisfiesBt bt σ →
        evalExpr (σ ++ δ) e = .ok v →
        mixExpr σ e = .lit v
    | .lit _, _, _, _, _, _, _, hev => by
        simp [evalExpr] at hev
        subst hev
        rfl
    | .var x, bt, σ, δ, v, hbta, hsat, hev => by
        have hsome := hsat x hbta
        simp only [mixExpr]
        cases hlk : envLookup σ x with
        | none => simp [hlk] at hsome
        | some w =>
            simp only [evalExpr, envLookup_append, hlk] at hev
            injection hev with hwv
            subst hwv
            rfl
    | .unOp op e, bt, σ, δ, v, hbta, hsat, hev => by
        simp only [evalExpr] at hev
        cases he : evalExpr (σ ++ δ) e with
        | err _ => simp [he] at hev
        | ok ve =>
            rw [he] at hev
            have ihm := bta_static_complete_fold e bt σ δ ve hbta hsat he
            simp [mixExpr, mkUnOp, ihm, hev]
    | .binOp op l r, bt, σ, δ, v, hbta, hsat, hev => by
        rcases (btJoin_eq_static_iff _ _).mp hbta with ⟨hbl, hbr⟩
        simp only [evalExpr] at hev
        cases hl : evalExpr (σ ++ δ) l with
        | err _ => simp [hl] at hev
        | ok vl =>
            rw [hl] at hev
            cases hr : evalExpr (σ ++ δ) r with
            | err _ => simp [hr] at hev
            | ok vr =>
                rw [hr] at hev
                have ihml := bta_static_complete_fold l bt σ δ vl hbl hsat hl
                have ihmr := bta_static_complete_fold r bt σ δ vr hbr hsat hr
                simp [mixExpr, mkBinOp, ihml, ihmr, hev]
    | .ite c t e, bt, σ, δ, v, hbta, hsat, hev => by
        rcases (btJoin_eq_static_iff _ _).mp hbta with ⟨hbc, hbte⟩
        rcases (btJoin_eq_static_iff _ _).mp hbte with ⟨hbt, hbe⟩
        simp only [evalExpr] at hev
        cases hc : evalExpr (σ ++ δ) c with
        | err _ => simp [hc] at hev
        | ok vc =>
            rw [hc] at hev
            cases vc with
            | int _ => simp at hev
            | bool b =>
                have ihmc := bta_static_complete_fold c bt σ δ (.bool b) hbc hsat hc
                cases b
                · simp only [mixExpr, mkIte, ihmc]
                  exact bta_static_complete_fold e bt σ δ v hbe hsat hev
                · simp only [mixExpr, mkIte, ihmc]
                  exact bta_static_complete_fold t bt σ δ v hbt hsat hev
    | .letE x rhs body, bt, σ, δ, v, hbta, hsat, hev => by
        rcases (btJoin_eq_static_iff _ _).mp hbta with ⟨hbrhs, hbbody⟩
        rw [hbrhs] at hbbody
        simp only [evalExpr] at hev
        cases hr : evalExpr (σ ++ δ) rhs with
        | err _ => simp [hr] at hev
        | ok vr =>
            rw [hr] at hev
            have ihmr := bta_static_complete_fold rhs bt σ δ vr hbrhs hsat hr
            simp only [mixExpr, ihmr]
            have hev' : evalExpr (envExtend σ x vr ++ δ) body = .ok v := by
              simpa [envExtend, List.cons_append] using hev
            exact bta_static_complete_fold body (btExtend bt x .static) (envExtend σ x vr) δ v
              hbbody (envSatisfiesBt_extend_static hsat x vr) hev'
    | .peBarrier _, _, _, _, _, hbta, _, _ => by
        simp [btaExpr] at hbta
    | .jonesDispatch scrut cases defBr, bt, σ, δ, v, hbta, hsat, hev => by
        rcases (btJoin_eq_static_iff _ _).mp hbta with ⟨hbs, hbcd⟩
        rcases (btJoin_eq_static_iff _ _).mp hbcd with ⟨hbcases, hbd⟩
        simp only [evalExpr] at hev
        cases hs : evalExpr (σ ++ δ) scrut with
        | err _ => simp [hs] at hev
        | ok vs =>
            rw [hs] at hev
            cases vs with
            | bool _ => simp at hev
            | int n =>
                have ihms := bta_static_complete_fold scrut bt σ δ (.int n) hbs hsat hs
                simp only [mixExpr, ihms]
                cases hcs : evalCases (σ ++ δ) n cases with
                | some res =>
                    simp only [hcs] at hev
                    subst hev
                    have hsel := bta_static_complete_fold_cases cases n bt σ δ v hbcases hsat hcs
                    simp [hsel]
                | none =>
                    simp only [hcs] at hev
                    have hnone := bta_select_none_of_eval_none cases n σ δ hcs
                    simp [hnone, bta_static_complete_fold defBr bt σ δ v hbd hsat hev]

  theorem bta_static_complete_fold_cases :
      ∀ (cs : CaseList) (n : Int) (bt : BtEnv) (σ δ : Env) (v : Val),
        btaCases bt cs = .static →
        envSatisfiesBt bt σ →
        evalCases (σ ++ δ) n cs = some (.ok v) →
        mixSelectCase σ n cs = some (.lit v)
    | .nil, _, _, _, _, _, _, _, hev => nomatch hev
    | .cons k br rest, n, bt, σ, δ, v, hbcs, hsat, hev => by
        rcases (btJoin_eq_static_iff _ _).mp hbcs with ⟨hbbr, hbrest⟩
        simp only [mixSelectCase]
        simp only [evalCases] at hev
        by_cases hkn : (k == n) = true
        · simp only [hkn, ↓reduceIte, Option.some.injEq] at hev ⊢
          exact bta_static_complete_fold br bt σ δ v hbbr hsat hev
        · simp only [hkn, Bool.false_eq_true, ↓reduceIte] at hev ⊢
          exact bta_static_complete_fold_cases rest n bt σ δ v hbrest hsat hev

  theorem bta_select_none_of_eval_none :
      ∀ (cs : CaseList) (n : Int) (σ δ : Env),
        evalCases (σ ++ δ) n cs = none →
        mixSelectCase σ n cs = none
    | .nil, _, _, _, _ => rfl
    | .cons k _ rest, n, σ, δ, h => by
        simp only [evalCases] at h
        simp only [mixSelectCase]
        by_cases hkn : (k == n) = true
        · simp [hkn] at h
        · simp only [hkn, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact bta_select_none_of_eval_none rest n σ δ h
end

/-- **BTA Static Determinism (Non-Interference of Dynamic Inputs)**:
    If `btaExpr bt e = .static`, `σ` satisfies `bt`, and `evalExpr (σ ++ δ1) e = .ok v`,
    then `evalExpr (σ ++ δ2) e = .ok v` for EVERY dynamic environment `δ2`. -/
theorem bta_static_noninterference (e : Expr) (bt : BtEnv) (σ δ1 δ2 : Env) (v : Val)
    (hbta : btaExpr bt e = .static) (hsat : envSatisfiesBt bt σ)
    (hev : evalExpr (σ ++ δ1) e = .ok v) :
    evalExpr (σ ++ δ2) e = .ok v := by
  have hfold := bta_static_complete_fold e bt σ δ1 v hbta hsat hev
  have hsound := mixExpr_sound e σ δ2 (σ ++ δ2) (envAgrees_append σ δ2)
  rw [hfold] at hsound
  exact hsound.symm

/-- **S84 Barrier Residualization Invariant**:
    `mixExpr` never collapses a `peBarrier` expression to a bare literal. -/
theorem mixExpr_peBarrier_never_lit (σ : Env) (e : Expr) (v : Val) :
    mixExpr σ (.peBarrier e) ≠ .lit v := by
  simp [mixExpr]

/-! ## 6. Programs, Arbitrary `SpecMask` Parameter Splitting & First Futamura Projection -/

/-- A first-order program parameterized by an ordered list of formal parameter names. -/
structure Program where
  params : List Var
  body : Expr
  deriving DecidableEq, Repr

/-- Specialization argument descriptor matching Zed's `SpecArg` (`staticVal` vs `dynamicSlot`). -/
inductive SpecArg where
  | staticVal (v : Val)
  | dynamicSlot
  deriving DecidableEq, Repr

/-- Binds formal parameters to runtime values left-to-right (later duplicates shadow earlier). -/
def bindArgsAux (acc : Env) : List Var → List Val → Option Env
  | [], [] => some acc
  | x :: xs, v :: vs => bindArgsAux (envExtend acc x v) xs vs
  | _, _ => none

def bindArgs (params : List Var) (args : List Val) : Option Env :=
  bindArgsAux [] params args

/-- Evaluates a `Program` on a full list of runtime arguments. -/
def evalProg (p : Program) (args : List Val) : EvalRes :=
  match bindArgs p.params args with
  | some env => evalExpr env p.body
  | none => .err .arityMismatch

/-- Splits `(params, specArgs)` left-to-right into:
    - static environment `σ` (removing shadowed static bindings when a later duplicate
      parameter is dynamic), and
    - residual dynamic parameter list `dynParams` in original order. -/
def splitParamsAux (σ : Env) (dynRev : List Var) :
    List Var → List SpecArg → Option (Env × List Var)
  | [], [] => some (σ, dynRev.reverse)
  | x :: xs, .staticVal v :: ss => splitParamsAux (envExtend σ x v) dynRev xs ss
  | x :: xs, .dynamicSlot :: ss => splitParamsAux (envRemove σ x) (x :: dynRev) xs ss
  | _, _ => none

def splitParams (params : List Var) (specArgs : List SpecArg) : Option (Env × List Var) :=
  splitParamsAux [] [] params specArgs

/-- Merges specialization arguments with dynamic runtime values into the full argument list. -/
def mergeArgs : List SpecArg → List Val → Option (List Val)
  | [], [] => some []
  | .staticVal v :: ss, ds =>
      match mergeArgs ss ds with
      | some rest => some (v :: rest)
      | none => none
  | .dynamicSlot :: ss, d :: ds =>
      match mergeArgs ss ds with
      | some rest => some (d :: rest)
      | none => none
  | _, _ => none

/-- Universal partial evaluator `mix(p, s)` for programs (`mixProg`). -/
def mixProg (p : Program) (specArgs : List SpecArg) : Option Program :=
  match splitParams p.params specArgs with
  | none => none
  | some (σ, dynParams) => some { params := dynParams, body := mixExpr σ p.body }

/-- Budget-metered universal partial evaluator `mixProgBudget(budget, p, s)`. -/
def mixProgBudget (budget : Nat) (p : Program) (specArgs : List SpecArg) : Option Program :=
  match splitParams p.params specArgs with
  | none => none
  | some (σ, dynParams) =>
      some { params := dynParams, body := mixExprBudget budget σ p.body }

/-- Helper: `bindArgsAux` over `xs ++ ys`. -/
theorem bindArgsAux_append (acc : Env) (xs ys : List Var) (vs : List Val) :
    bindArgsAux acc (xs ++ ys) vs =
      match bindArgsAux acc xs (vs.take xs.length) with
      | none => none
      | some acc' =>
          if xs.length ≤ vs.length then bindArgsAux acc' ys (vs.drop xs.length) else none := by
  induction xs generalizing acc vs with
  | nil => simp [bindArgsAux]
  | cons x xs ih =>
      cases vs with
      | nil => simp [bindArgsAux]
      | cons v vs =>
          simp only [List.cons_append, bindArgsAux, List.length_cons, List.take_succ_cons,
            List.drop_succ_cons, Nat.succ_le_succ_iff]
          exact ih (envExtend acc x v) vs

/-- Exact split-binding agreement invariant:
    binding residual dynamic parameters `dynParams` to `d` and merging `specArgs` with `d`
    for `params` produces an `(σ, δ, full)` triple satisfying `envAgrees σ δ full`, even in
    the presence of duplicate parameter names and arbitrary static/dynamic interleaving. -/
theorem splitParamsAux_agrees :
    ∀ (params : List Var) (specArgs : List SpecArg) (σ_in δ_in full_in : Env)
      (dynRev : List Var) (d : List Val) (σ_out : Env) (dynOut : List Var),
      envAgrees σ_in δ_in full_in →
      splitParamsAux σ_in dynRev params specArgs = some (σ_out, dynOut) →
      ∀ (dPrefix : List Val),
        bindArgsAux [] dynRev.reverse dPrefix = some δ_in →
        (∃ δ_out full_out merged,
          mergeArgs specArgs d = some merged ∧
          bindArgsAux δ_in (dynOut.drop dynRev.length) d = some δ_out ∧
          bindArgsAux full_in params merged = some full_out ∧
          envAgrees σ_out δ_out full_out) ∨
        (mergeArgs specArgs d = none ∧
          bindArgsAux δ_in (dynOut.drop dynRev.length) d = none) := by
  intro params
  induction params with
  | nil =>
      intro specArgs σ_in δ_in full_in dynRev d σ_out dynOut hag hsplit dPrefix _
      cases specArgs with
      | nil =>
          simp only [splitParamsAux, Option.some.injEq, Prod.mk.injEq] at hsplit
          rcases hsplit with ⟨rfl, rfl⟩
          have hdrop : dynRev.reverse.drop dynRev.length = [] := by
            rw [← List.length_reverse]
            exact List.drop_length
          rw [hdrop]
          cases d with
          | nil =>
              left
              exact ⟨δ_in, full_in, [], rfl, rfl, rfl, hag⟩
          | cons _ _ =>
              right
              exact ⟨rfl, rfl⟩
      | cons _ _ => simp [splitParamsAux] at hsplit
  | cons x xs ih =>
      intro specArgs σ_in δ_in full_in dynRev d σ_out dynOut hag hsplit dPrefix hpre
      cases specArgs with
      | nil => simp [splitParamsAux] at hsplit
      | cons sa ss =>
          cases sa with
          | staticVal v =>
              simp only [splitParamsAux] at hsplit
              have hag' := envAgrees_extend_static hag x v
              have hrec := ih ss (envExtend σ_in x v) δ_in (envExtend full_in x v)
                dynRev d σ_out dynOut hag' hsplit dPrefix hpre
              rcases hrec with ⟨δ_out, full_out, merged, hmerge, hbindD, hbindF, hagOut⟩ | ⟨hmergeNone, hbindDNone⟩
              · left
                refine ⟨δ_out, full_out, v :: merged, ?_, hbindD, ?_, hagOut⟩
                · simp [mergeArgs, hmerge]
                · simp [bindArgsAux, hbindF]
              · right
                refine ⟨?_, hbindDNone⟩
                simp [mergeArgs, hmergeNone]
          | dynamicSlot =>
              simp only [splitParamsAux] at hsplit
              cases d with
              | nil =>
                  have hnonempty : ∃ rest, dynOut.drop dynRev.length = x :: rest := by
                    clear ih hpre hag
                    suffices ∀ (ps : List Var) (sas : List SpecArg) (σ0 : Env) (dr : List Var)
                        (σ1 : Env) (do1 : List Var),
                        splitParamsAux σ0 dr ps sas = some (σ1, do1) →
                        ∃ tail, do1 = dr.reverse ++ tail by
                      rcases this xs ss (envRemove σ_in x) (x :: dynRev) σ_out dynOut hsplit with ⟨tail, hdo⟩
                      rw [hdo]
                      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
                      exact ⟨tail, by
                        have hlen : dynRev.reverse.length = dynRev.length := List.length_reverse
                        rw [← hlen, List.drop_left]⟩
                    intro ps
                    induction ps with
                    | nil =>
                        intro sas σ0 dr σ1 do1 hs
                        cases sas with
                        | nil =>
                            simp only [splitParamsAux, Option.some.injEq, Prod.mk.injEq] at hs
                            rcases hs with ⟨_, rfl⟩
                            exact ⟨[], by simp⟩
                        | cons _ _ => simp [splitParamsAux] at hs
                    | cons p ps ihp =>
                        intro sas σ0 dr σ1 do1 hs
                        cases sas with
                        | nil => simp [splitParamsAux] at hs
                        | cons a as =>
                            cases a with
                            | staticVal _ => exact ihp as _ dr σ1 do1 hs
                            | dynamicSlot =>
                                rcases ihp as _ (p :: dr) σ1 do1 hs with ⟨tail, hdo⟩
                                exact ⟨p :: tail, by simp [hdo, List.reverse_cons, List.append_assoc]⟩
                  rcases hnonempty with ⟨rest, hdrop⟩
                  right
                  simp [mergeArgs, hdrop, bindArgsAux]
              | cons dv ds =>
                  have hdrop_step :
                      dynOut.drop dynRev.length = x :: dynOut.drop (dynRev.length + 1) := by
                    clear ih hpre hag
                    suffices ∀ (ps : List Var) (sas : List SpecArg) (σ0 : Env) (dr : List Var)
                        (σ1 : Env) (do1 : List Var),
                        splitParamsAux σ0 dr ps sas = some (σ1, do1) →
                        ∃ tail, do1 = dr.reverse ++ tail by
                      rcases this xs ss (envRemove σ_in x) (x :: dynRev) σ_out dynOut hsplit with ⟨tail, hdo⟩
                      rw [hdo]
                      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
                      have hlen : dynRev.reverse.length = dynRev.length := List.length_reverse
                      have h1 : (dynRev.reverse ++ x :: tail).drop dynRev.length = x :: tail := by
                        rw [← hlen, List.drop_left]
                      have h2 : (dynRev.reverse ++ x :: tail).drop (dynRev.length + 1) = tail := by
                        have : dynRev.reverse ++ x :: tail = (dynRev.reverse ++ [x]) ++ tail := by
                          simp [List.append_assoc]
                        rw [this]
                        have hlen2 : (dynRev.reverse ++ [x]).length = dynRev.length + 1 := by
                          simp
                        rw [← hlen2, List.drop_left]
                      rw [h1, h2]
                    intro ps
                    induction ps with
                    | nil =>
                        intro sas σ0 dr σ1 do1 hs
                        cases sas with
                        | nil =>
                            simp only [splitParamsAux, Option.some.injEq, Prod.mk.injEq] at hs
                            rcases hs with ⟨_, rfl⟩
                            exact ⟨[], by simp⟩
                        | cons _ _ => simp [splitParamsAux] at hs
                    | cons p ps ihp =>
                        intro sas σ0 dr σ1 do1 hs
                        cases sas with
                        | nil => simp [splitParamsAux] at hs
                        | cons a as =>
                            cases a with
                            | staticVal _ => exact ihp as _ dr σ1 do1 hs
                            | dynamicSlot =>
                                rcases ihp as _ (p :: dr) σ1 do1 hs with ⟨tail, hdo⟩
                                exact ⟨p :: tail, by simp [hdo, List.reverse_cons, List.append_assoc]⟩
                  have hag' := envAgrees_extend_dynamic hag x dv
                  have hpre' :
                      bindArgsAux [] (x :: dynRev).reverse (dPrefix ++ [dv]) =
                        some (envExtend δ_in x dv) := by
                    have hlenPre : dynRev.reverse.length = dPrefix.length := by
                      clear hsplit hdrop_step ih hag hag'
                      suffices ∀ (acc : Env) (ys : List Var) (vs : List Val) (res : Env),
                          bindArgsAux acc ys vs = some res → ys.length = vs.length by
                        exact this [] dynRev.reverse dPrefix δ_in hpre
                      intro acc ys
                      induction ys generalizing acc with
                      | nil =>
                          intro vs res hb
                          cases vs with
                          | nil => rfl
                          | cons _ _ => simp [bindArgsAux] at hb
                      | cons y ys ihy =>
                          intro vs res hb
                          cases vs with
                          | nil => simp [bindArgsAux] at hb
                          | cons w ws =>
                              simp only [bindArgsAux] at hb
                              simp [ihy _ _ _ hb]
                    rw [List.reverse_cons, bindArgsAux_append]
                    have htake : (dPrefix ++ [dv]).take dynRev.reverse.length = dPrefix := by
                      rw [hlenPre, List.take_left]
                    have hdrop : (dPrefix ++ [dv]).drop dynRev.reverse.length = [dv] := by
                      rw [hlenPre, List.drop_left]
                    have hle : dynRev.reverse.length ≤ (dPrefix ++ [dv]).length := by
                      rw [hlenPre]
                      simp
                    simp only [htake, hdrop, hpre, hle, ↓reduceIte, bindArgsAux]
                  have hrec := ih ss (envRemove σ_in x) (envExtend δ_in x dv)
                    (envExtend full_in x dv) (x :: dynRev) ds σ_out dynOut hag' hsplit
                    (dPrefix ++ [dv]) hpre'
                  rw [hdrop_step]
                  rcases hrec with ⟨δ_out, full_out, merged, hmerge, hbindD, hbindF, hagOut⟩ | ⟨hmergeNone, hbindDNone⟩
                  · left
                    refine ⟨δ_out, full_out, dv :: merged, ?_, ?_, ?_, hagOut⟩
                    · simp [mergeArgs, hmerge]
                    · simp only [bindArgsAux]
                      exact hbindD
                    · simp [bindArgsAux, hbindF]
                  · right
                    refine ⟨?_, ?_⟩
                    · simp [mergeArgs, hmergeNone]
                    · simp only [bindArgsAux]
                      exact hbindDNone

/-- Evaluates a program `p` with static arguments `s` and dynamic arguments `d` merged. -/
def evalProgMerged (p : Program) (s : List SpecArg) (d : List Val) : EvalRes :=
  match mergeArgs s d with
  | some fullArgs => evalProg p fullArgs
  | none => .err .arityMismatch

/-- **First Futamura Projection Equivalence (`mixProg_futamura_first`)**:
    For ANY program `p`, ANY static/dynamic argument specification `s` matching `p`'s arity
    such that `mixProg p s = some p_res`, and ANY dynamic argument list `d`:
    `eval(mix(p, s), d) == eval(p, s, d)` — identically for both values and errors! -/
theorem mixProg_futamura_first (p p_res : Program) (s : List SpecArg) (d : List Val)
    (hmix : mixProg p s = some p_res) :
    evalProg p_res d = evalProgMerged p s d := by
  simp only [mixProg] at hmix
  cases hsplit : splitParams p.params s with
  | none => simp [hsplit] at hmix
  | some pair =>
      rcases pair with ⟨σ, dynParams⟩
      simp only [hsplit, Option.some.injEq] at hmix
      subst hmix
      have hsp := splitParamsAux_agrees p.params s [] [] [] [] d σ dynParams
        envAgrees_empty hsplit [] rfl
      simp only [List.length_nil, List.drop_zero] at hsp
      rcases hsp with ⟨δ_out, full_out, merged, hmerge, hbindD, hbindF, hag⟩ | ⟨hmergeNone, hbindDNone⟩
      · simp only [evalProg, evalProgMerged, bindArgs, hmerge, hbindD, hbindF]
        exact mixExpr_sound p.body σ δ_out full_out hag
      · simp [evalProg, evalProgMerged, bindArgs, hmergeNone, hbindDNone]

/-- **Budget-Metered First Futamura Projection Equivalence (`mixProgBudget_futamura_first`)**:
    For ANY specialization budget `budget : Nat` (including `0`), `mixProgBudget` satisfies
    exact First Futamura Projection equivalence `eval(mix(p, s), d) == eval(p, s, d)`. -/
theorem mixProgBudget_futamura_first (budget : Nat) (p p_res : Program)
    (s : List SpecArg) (d : List Val)
    (hmix : mixProgBudget budget p s = some p_res) :
    evalProg p_res d = evalProgMerged p s d := by
  simp only [mixProgBudget] at hmix
  cases hsplit : splitParams p.params s with
  | none => simp [hsplit] at hmix
  | some pair =>
      rcases pair with ⟨σ, dynParams⟩
      simp only [hsplit, Option.some.injEq] at hmix
      subst hmix
      have hsp := splitParamsAux_agrees p.params s [] [] [] [] d σ dynParams
        envAgrees_empty hsplit [] rfl
      simp only [List.length_nil, List.drop_zero] at hsp
      rcases hsp with ⟨δ_out, full_out, merged, hmerge, hbindD, hbindF, hag⟩ | ⟨hmergeNone, hbindDNone⟩
      · simp only [evalProg, evalProgMerged, bindArgs, hmerge, hbindD, hbindF]
        exact mixExprBudget_sound budget p.body σ δ_out full_out hag
      · simp [evalProg, evalProgMerged, bindArgs, hmergeNone, hbindDNone]

/-! ## 7. First Futamura Projection for Interpreters, Memoization Cache & Curried Composition -/

/-- Compiling a static source program `src` via a 2-parameter interpreter `interp(src, d)`:
    `target = mix(interp, [staticVal src, dynamicSlot])`. -/
def compileViaFirstFutamura (interp : Program) (src : Val) : Option Program :=
  mixProg interp [.staticVal src, .dynamicSlot]

/-- **First Futamura Projection — Interpreter Compilation Soundness**:
    Specializing any 2-parameter interpreter `interp` with respect to a static source
    program `src` produces a compiled target program `target` whose execution on any
    dynamic input `d` is identically equal to interpreting `(src, d)`. -/
theorem first_futamura_interpreter_compilation_sound
    (interp target : Program) (src d : Val)
    (hcomp : compileViaFirstFutamura interp src = some target) :
    evalProg target [d] = evalProg interp [src, d] := by
  have h := mixProg_futamura_first interp target [.staticVal src, .dynamicSlot] [d] hcomp
  simpa [evalProgMerged, mergeArgs] using h

/-- Memoized residual specialization cache (`MixCache`), modeling `stage/memo.zed`. -/
abbrev MixCache := List ((Program × List SpecArg) × Program)

def cacheLookup : MixCache → Program → List SpecArg → Option Program
  | [], _, _ => none
  | ((p', s'), res) :: rest, p, s =>
      if p' == p && s' == s then some res else cacheLookup rest p s

/-- Cache soundness invariant: every cached residual program satisfies First Futamura equivalence. -/
def cacheSound (c : MixCache) : Prop :=
  ∀ (p p_res : Program) (s : List SpecArg),
    cacheLookup c p s = some p_res →
    ∀ d : List Val, evalProg p_res d = evalProgMerged p s d

/-- Memoized `mix`: returns cached residual on hit, or computes `mixProg` and inserts on miss. -/
def mixProgCached (c : MixCache) (p : Program) (s : List SpecArg) :
    MixCache × Option Program :=
  match cacheLookup c p s with
  | some p_res => (c, some p_res)
  | none =>
      match mixProg p s with
      | none => (c, none)
      | some p_res => (((p, s), p_res) :: c, some p_res)

theorem cacheSound_empty : cacheSound [] := by
  intro p p_res s h
  simp [cacheLookup] at h

/-- **Memoized `mix` Cache Coherence & Soundness Theorem**:
    `mixProgCached` preserves `cacheSound` across every specialization call and returns a
    residual program satisfying First Futamura equivalence on both hits and misses. -/
theorem mixProgCached_sound (c : MixCache) (p : Program) (s : List SpecArg)
    (hc : cacheSound c) :
    cacheSound (mixProgCached c p s).1 ∧
    ∀ p_res d, (mixProgCached c p s).2 = some p_res →
      evalProg p_res d = evalProgMerged p s d := by
  simp only [mixProgCached]
  cases hlk : cacheLookup c p s with
  | some p_res =>
      refine ⟨hc, ?_⟩
      intro p_res' d h
      injection h with heq
      subst heq
      exact hc p p_res s hlk d
  | none =>
      cases hmix : mixProg p s with
      | none =>
          exact ⟨hc, fun _ _ h => nomatch h⟩
      | some p_res =>
          refine ⟨?_, ?_⟩
          · intro p' p_res' s' hlk' d
            simp only [cacheLookup] at hlk'
            by_cases hcond : (p == p' && s == s') = true
            · simp only [hcond, ↓reduceIte, Option.some.injEq] at hlk'
              subst hlk'
              have hpeq : p = p' := by
                have := Bool.and_eq_true _ _ |>.mp hcond
                exact beq_iff_eq.mp this.1
              have hseq : s = s' := by
                have := Bool.and_eq_true _ _ |>.mp hcond
                exact beq_iff_eq.mp this.2
              subst hpeq
              subst hseq
              exact mixProg_futamura_first p p_res s d hmix
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hlk'
              exact hc p' p_res' s' hlk' d
          · intro p_res' d h
            injection h with heq
            subst heq
            exact mixProg_futamura_first p p_res s d hmix

/-- **Curried Multi-Stage `mix` Composition Theorem**:
    Specializing a 3-argument program `p(x, y, z)` first on static `sx` to obtain `p1(y, z)`
    and then specializing `p1` on static `sy` to obtain `p2(z)` yields exact semantic
    equivalence to direct evaluation `eval(p, [sx, sy, dz])`. -/
theorem mixProg_curried_two_stage_sound
    (p p1 p2 : Program) (sx sy dz : Val)
    (h1 : mixProg p [.staticVal sx, .dynamicSlot, .dynamicSlot] = some p1)
    (h2 : mixProg p1 [.staticVal sy, .dynamicSlot] = some p2) :
    evalProg p2 [dz] = evalProg p [sx, sy, dz] := by
  have heq2 := mixProg_futamura_first p1 p2 [.staticVal sy, .dynamicSlot] [dz] h2
  have heq1 := mixProg_futamura_first p p1 [.staticVal sx, .dynamicSlot, .dynamicSlot] [sy, dz] h1
  simp only [evalProgMerged, mergeArgs] at heq1 heq2
  rw [heq2, heq1]

/-! ## 8. Negative-Control Counterexamples & Refutation Theorems (CE1–CE5) -/

/-- **CE1 (Buggy Dynamic `let` Without Static Shadowing Removal)**:
    A buggy partial evaluator that forgets `envRemove σ x` when residualizing a dynamic
    `let x = rhs in body` allows an outer static binding `x ↦ 10` to shadow the inner
    dynamic binding `x ↦ 99`, breaking `eval(mix(p, s), d) == eval(p, s, d)`. -/
def buggyMixNoShadowRemove (σ : Env) : Expr → Expr
  | .lit v => .lit v
  | .var x =>
      match envLookup σ x with
      | some v => .lit v
      | none => .var x
  | .letE x rhs body =>
      let rhs' := buggyMixNoShadowRemove σ rhs
      match rhs' with
      | .lit v => buggyMixNoShadowRemove (envExtend σ x v) body
      | _ => .letE x rhs' (buggyMixNoShadowRemove σ body) -- BUG: missing `envRemove σ x`
  | e => e

theorem ce1_buggy_dynamic_let_no_shadow_remove :
    ∃ (σ δ : Env) (e : Expr),
      evalExpr δ (buggyMixNoShadowRemove σ e) ≠ evalExpr (σ ++ δ) e := by
  refine ⟨[(0, .int 10)], [(1, .int 99)], .letE 0 (.var 1) (.var 0), ?_⟩
  decide

/-- **CE2 (Buggy Eager Branch Trap Hoisting in `ite`)**:
    A buggy partial evaluator that eagerly simplifies/evaluates a trapping branch (`1 / 0`)
    when the `ite` condition is dynamic turns a valid execution `.ok 42` into `.err .divByZero`. -/
def buggyMixEagerBranch : Expr → EvalRes
  | .ite c t e =>
      match evalExpr [] t, evalExpr [] e with
      | .err err, _ => .err err
      | _, .err err => .err err
      | .ok vt, .ok ve =>
          match evalExpr [(0, .bool true)] c with
          | .ok (.bool true) => .ok vt
          | .ok (.bool false) => .ok ve
          | _ => .err .typeMismatch
  | e => evalExpr [(0, .bool true)] e

theorem ce2_buggy_eager_branch_trap_hoisting :
    ∃ (e : Expr),
      buggyMixEagerBranch e ≠ evalExpr [(0, .bool true)] e := by
  refine ⟨.ite (.var 0) (.lit (.int 42)) (.binOp .div (.lit (.int 1)) (.lit (.int 0))), ?_⟩
  decide

/-- **CE3 (Buggy Impure `0 * e ↦ 0` Algebraic Folding Drops Division-by-Zero Trap)**:
    A buggy partial evaluator that blindly folds `0 * rhs ↦ 0` without checking whether
    `rhs` can trap silently erases `.err .divByZero` and returns `.ok (.int 0)`. -/
def buggyMixMulZeroFold (σ : Env) : Expr → Expr
  | .binOp .mul l r =>
      let l' := mixExpr σ l
      let r' := mixExpr σ r
      match l' with
      | .lit (.int 0) => .lit (.int 0) -- BUG: drops traps in `r'`
      | _ => .binOp .mul l' r'
  | e => mixExpr σ e

theorem ce3_buggy_mul_zero_drops_div_by_zero_trap :
    ∃ (σ δ : Env) (e : Expr),
      evalExpr δ (buggyMixMulZeroFold σ e) ≠ evalExpr (σ ++ δ) e := by
  refine ⟨[(0, .int 0)], [(1, .int 0)],
    .binOp .mul (.var 0) (.binOp .div (.lit (.int 1)) (.var 1)), ?_⟩
  decide

/-- **CE4 (Buggy S84 `peBarrier` Erasure Violates Residualization Isolation)**:
    A buggy partial evaluator that strips `peBarrier` collapses a barrier-protected static
    expression to a bare `.lit` constant, violating `mixExpr_peBarrier_never_lit`. -/
def buggyMixStripBarrier (σ : Env) : Expr → Expr
  | .peBarrier e => mixExpr σ e -- BUG: strips `peBarrier`
  | e => mixExpr σ e

theorem ce4_buggy_barrier_erasure_folds_to_lit :
    ∃ (σ : Env) (e : Expr) (v : Val),
      buggyMixStripBarrier σ (.peBarrier e) = .lit v ∧
      mixExpr σ (.peBarrier e) ≠ .lit v := by
  refine ⟨[(0, .int 7)], .var 0, .int 7, rfl, ?_⟩
  simp [mixExpr]

/-- **CE5 (Buggy Duplicate Parameter Splitting Without Static Shadowing Removal)**:
    If a program has duplicate parameter names `[0, 0]` where the first is static (`10`) and
    the second is dynamic (`20`), a buggy splitter that fails to remove `0` from `σ` when
    binding the second (dynamic) parameter produces `.ok (.int 10)` instead of `.ok (.int 20)`. -/
def buggySplitParams (σ : Env) (dynRev : List Var) :
    List Var → List SpecArg → Option (Env × List Var)
  | [], [] => some (σ, dynRev.reverse)
  | x :: xs, .staticVal v :: ss => buggySplitParams (envExtend σ x v) dynRev xs ss
  | x :: xs, .dynamicSlot :: ss => buggySplitParams σ (x :: dynRev) xs ss -- BUG: missing `envRemove σ x`
  | _, _ => none

def buggyMixProg (p : Program) (s : List SpecArg) : Option Program :=
  match buggySplitParams [] [] p.params s with
  | none => none
  | some (σ, dynParams) => some { params := dynParams, body := mixExpr σ p.body }

theorem ce5_buggy_duplicate_param_wrong_precedence :
    ∃ (p p_bug : Program) (s : List SpecArg) (d : List Val),
      buggyMixProg p s = some p_bug ∧
      evalProg p_bug d ≠ evalProgMerged p s d := by
  refine ⟨{ params := [0, 0], body := .var 0 },
          { params := [0], body := .lit (.int 10) },
          [.staticVal (.int 10), .dynamicSlot],
          [.int 20],
          rfl, ?_⟩
  decide

/-! ## 9. Master Soundness Theorem & Zero-Trust Axiom Verification -/

/-- **Master Theorem (`master_partial_eval_mix_futamura_first_sound`)**:
    Certifies the complete S84 Universal Partial Evaluation & First Futamura Projection
    soundness stack in one theorem:
    1. Exact First Futamura Projection equivalence `eval(mix(p, s), d) == eval(p, s, d)`
       for arbitrary `SpecArg` static/dynamic splits (values & errors).
    2. Exact budget-metered equivalence for every `StageLimits` budget `budget : Nat`
       (including `budget = 0` fail-safe residualization).
    3. First Futamura Projection interpreter compilation soundness:
       `eval(mix(interp, src), d) == eval(interp, src, d)`.
    4. Memoization cache coherence & soundness (`mixProgCached`).
    5. Curried multi-stage specialization composition soundness.
    6. BTA static non-interference & complete folding.
    7. S84 `peBarrier` residualization isolation invariant. -/
theorem master_partial_eval_mix_futamura_first_sound :
    (∀ (p p_res : Program) (s : List SpecArg) (d : List Val),
      mixProg p s = some p_res → evalProg p_res d = evalProgMerged p s d) ∧
    (∀ (budget : Nat) (p p_res : Program) (s : List SpecArg) (d : List Val),
      mixProgBudget budget p s = some p_res → evalProg p_res d = evalProgMerged p s d) ∧
    (∀ (interp target : Program) (src d : Val),
      compileViaFirstFutamura interp src = some target →
      evalProg target [d] = evalProg interp [src, d]) ∧
    (∀ (c : MixCache) (p : Program) (s : List SpecArg),
      cacheSound c →
      cacheSound (mixProgCached c p s).1 ∧
      ∀ p_res d, (mixProgCached c p s).2 = some p_res →
        evalProg p_res d = evalProgMerged p s d) ∧
    (∀ (p p1 p2 : Program) (sx sy dz : Val),
      mixProg p [.staticVal sx, .dynamicSlot, .dynamicSlot] = some p1 →
      mixProg p1 [.staticVal sy, .dynamicSlot] = some p2 →
      evalProg p2 [dz] = evalProg p [sx, sy, dz]) ∧
    (∀ (e : Expr) (bt : BtEnv) (σ δ1 δ2 : Env) (v : Val),
      btaExpr bt e = .static → envSatisfiesBt bt σ →
      evalExpr (σ ++ δ1) e = .ok v → evalExpr (σ ++ δ2) e = .ok v) ∧
    (∀ (σ : Env) (e : Expr) (v : Val),
      mixExpr σ (.peBarrier e) ≠ .lit v) :=
  ⟨mixProg_futamura_first,
   mixProgBudget_futamura_first,
   first_futamura_interpreter_compilation_sound,
   mixProgCached_sound,
   mixProg_curried_two_stage_sound,
   bta_static_noninterference,
   mixExpr_peBarrier_never_lit⟩

#print axioms master_partial_eval_mix_futamura_first_sound

end ZedVerify.PartialEvalMixFutamuraFirstSound
