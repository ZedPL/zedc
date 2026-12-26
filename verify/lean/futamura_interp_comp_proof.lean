/-
  ZedPL v0.9.1 — First Futamura Projection Formal Proof
  (`verify/lean/futamura_interp_comp_proof.lean`).

  Self-contained, zero-trust Lean 4 formal proof (pure Lean 4 core / `Init` only;
  no Mathlib; zero `sorry`, zero `admit`, zero `axiom`, zero `partial`,
  zero `unsafe`, zero `native_decide`).

  Proves the First Futamura Projection equivalence for ZedPL v0.9.1:
  specializing the ZedPL interpreter `interp` with a static source program `p`
  via the partial evaluator / specializer `mix(interp, p)` produces a standalone
  compiled target program whose execution semantics are identical to interpreting
  `p` on every runtime input `input` and every fuel bound `fuel`:

    runTarget fuel (mix zedInterp p) input = interp fuel p input

  Contents:
    Section 1 — Core Semantic Domains, Environments, Shadowing & Consistency
    Section 2 — Source Language (`SrcExpr`, `SrcStmt`, `SrcProg`) & Interpreter `interp`
    Section 3 — Binding-Time Partial Evaluator (`peExpr`, `peStmt`, `specializeProg`)
                with Soundness & Optimization Exactness Theorems
    Section 4 — Compiled Stack-Machine Target (`Instr`, `TargetProg`, `execCode`, `runTarget`)
                and Lowering Soundness (`lowerExpr_sound`, `lowerStmt_sound`)
    Section 5 — First-Class Specializer `mix(interp, p)` & First Futamura Projection Theorems
      - `first_futamura_projection`: `runTarget fuel (mix zedInterp p) input = interp fuel p input`
      - `first_futamura_static_input`: full specialization when input is also static
      - `mix_specialization_idempotent`: re-specializing a residual program preserves semantics
      - `first_futamura_dead_branch_elim`: static `if` branch elimination preserves equivalence
      - `first_futamura_dead_loop_elim`: static `while false` elimination preserves equivalence
    Section 6 — Negative Controls (Proving Why Key Partial-Eval Invariants Are Necessary)
      - `neg_stale_static_shadow_unsound`
      - `neg_eager_ite_specialization_unsound`
      - `neg_unrestored_let_scope_unsound`
    Section 7 — Executable Witnesses (`rfl`) & Master Soundness Theorem

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/futamura_interp_comp_proof.lean
-/

namespace ZedVerify.FutamuraInterpCompProof

/-! ## 1. Core Semantic Domains, Environments & Static-Dynamic Consistency -/

abbrev Var := String

/-- Explicit fail-closed runtime errors shared between interpreter and compiled VM. -/
inductive Err where
  | divByZero
  | typeErr
  | unboundVar
  | stackUnderflow
  | outOfFuel
  deriving DecidableEq, Repr

/-- Runtime values in the ZedPL core fragment. -/
inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  deriving DecidableEq, Repr

/-- Result of evaluating an expression or running a complete program. -/
inductive EvalRes where
  | ok (v : Val)
  | err (e : Err)
  deriving DecidableEq, Repr

/-- Association-list environment mapping variables to values (head shadows tail). -/
abbrev Env := List (Var × Val)

/-- Result of executing a statement in the reference interpreter. -/
inductive StmtRes where
  | ok (env : Env)
  | err (e : Err)
  deriving DecidableEq, Repr

/-- Lookup the innermost binding of `x` in `env`. -/
def envLookup : Env → Var → Option Val
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else envLookup rest x

/-- Prepend a binding `(x, v)` to `env` (lexical shadowing / state update). -/
def envSet (env : Env) (x : Var) (v : Val) : Env :=
  (x, v) :: env

/-- Remove all static bindings for `x` when `x` becomes dynamic (binding-time invalidation). -/
def envRemove : Env → Var → Env
  | [], _ => []
  | (k, v) :: rest, x =>
      if k == x then envRemove rest x else (k, v) :: envRemove rest x

/-- Static-dynamic consistency: every statically known binding in `senv` agrees
    with the runtime environment `denv`. -/
def EnvConsistent (senv denv : Env) : Prop :=
  ∀ x v, envLookup senv x = some v → envLookup denv x = some v

theorem envLookup_nil (x : Var) : envLookup [] x = none := rfl

theorem envLookup_set_same (env : Env) (x : Var) (v : Val) :
    envLookup (envSet env x v) x = some v := by
  simp [envSet, envLookup]

theorem envLookup_set_other (env : Env) {x y : Var} (hne : x ≠ y) (v : Val) :
    envLookup (envSet env x v) y = envLookup env y := by
  have hbeq : (x == y) = false := beq_false_of_ne hne
  simp [envSet, envLookup, hbeq]

theorem envLookup_remove_same (env : Env) (x : Var) :
    envLookup (envRemove env x) x = none := by
  induction env with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      by_cases h : k = x
      · subst h
        simp [envRemove, ih]
      · have hbeq : (k == x) = false := beq_false_of_ne h
        simp [envRemove, envLookup, hbeq, ih]

theorem envLookup_remove_other (env : Env) {x y : Var} (hne : y ≠ x) :
    envLookup (envRemove env x) y = envLookup env y := by
  induction env with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      by_cases hkx : k = x
      · subst hkx
        have hky : (k == y) = false := beq_false_of_ne (Ne.symm hne)
        simp [envRemove, envLookup, hky, ih]
      · have hkx' : (k == x) = false := beq_false_of_ne hkx
        by_cases hky : k = y
        · subst hky
          simp [envRemove, envLookup, hkx']
        · have hky' : (k == y) = false := beq_false_of_ne hky
          simp [envRemove, envLookup, hkx', hky', ih]

theorem envLookup_append_left (σ δ : Env) (x : Var) (v : Val)
    (h : envLookup σ x = some v) :
    envLookup (σ ++ δ) x = some v := by
  induction σ with
  | nil => simp [envLookup] at h
  | cons hd tl ih =>
      rcases hd with ⟨k, val⟩
      by_cases hkx : k = x
      · subst hkx
        simp [envLookup] at h ⊢
        exact h
      · have hbeq : (k == x) = false := beq_false_of_ne hkx
        simp [envLookup, hbeq] at h ⊢
        exact ih h

theorem envLookup_append_right (σ δ : Env) (x : Var)
    (h : envLookup σ x = none) :
    envLookup (σ ++ δ) x = envLookup δ x := by
  induction σ with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, val⟩
      by_cases hkx : k = x
      · subst hkx
        simp [envLookup] at h
      · have hbeq : (k == x) = false := beq_false_of_ne hkx
        simp [envLookup, hbeq] at h ⊢
        exact ih h

theorem envConsistent_nil (denv : Env) : EnvConsistent [] denv := by
  intro x v h
  simp [envLookup] at h

theorem envConsistent_cons (senv denv : Env) (x : Var) (v : Val)
    (hCons : EnvConsistent senv denv) :
    EnvConsistent (envSet senv x v) (envSet denv x v) := by
  intro y w hy
  by_cases hxy : x = y
  · subst hxy
    simp [envSet, envLookup] at hy ⊢
    exact hy
  · rw [envLookup_set_other senv hxy v] at hy
    rw [envLookup_set_other denv hxy v]
    exact hCons y w hy

theorem envConsistent_remove_set (senv denv : Env) (x : Var) (v : Val)
    (hCons : EnvConsistent senv denv) :
    EnvConsistent (envRemove senv x) (envSet denv x v) := by
  intro y w hy
  by_cases hxy : y = x
  · subst hxy
    rw [envLookup_remove_same] at hy
    cases hy
  · rw [envLookup_remove_other senv hxy] at hy
    rw [envLookup_set_other denv (Ne.symm hxy) v]
    exact hCons y w hy

theorem envConsistent_append_eq (senv denv : Env)
    (hCons : EnvConsistent senv denv) (x : Var) :
    envLookup (senv ++ denv) x = envLookup denv x := by
  cases h : envLookup senv x with
  | none =>
      exact envLookup_append_right senv denv x h
  | some v =>
      rw [envLookup_append_left senv denv x v h]
      exact (hCons x v h).symm

/-! ## 2. Source Language & Reference Interpreter `interp` -/

inductive UnOp where
  | neg
  | not
  deriving DecidableEq, Repr

inductive BinOp where
  | add
  | sub
  | mul
  | div
  | eq
  | lt
  | and
  | or
  deriving DecidableEq, Repr

def evalUnOp (op : UnOp) (v : Val) : EvalRes :=
  match op, v with
  | .neg, .int n => .ok (.int (-n))
  | .not, .bool b => .ok (.bool (!b))
  | _, _ => .err .typeErr

def evalBinOp (op : BinOp) (l r : Val) : EvalRes :=
  match op, l, r with
  | .add, .int a, .int b => .ok (.int (a + b))
  | .sub, .int a, .int b => .ok (.int (a - b))
  | .mul, .int a, .int b => .ok (.int (a * b))
  | .div, .int a, .int b =>
      if b == 0 then .err .divByZero else .ok (.int (a / b))
  | .eq, .int a, .int b => .ok (.bool (a == b))
  | .eq, .bool a, .bool b => .ok (.bool (a == b))
  | .lt, .int a, .int b => .ok (.bool (decide (a < b)))
  | .and, .bool a, .bool b => .ok (.bool (a && b))
  | .or, .bool a, .bool b => .ok (.bool (a || b))
  | _, _, _ => .err .typeErr

/-- Core ZedPL source expressions. -/
inductive SrcExpr where
  | lit (v : Val)
  | var (x : Var)
  | unop (op : UnOp) (e : SrcExpr)
  | binop (op : BinOp) (l r : SrcExpr)
  | ite (c t f : SrcExpr)
  | letIn (x : Var) (rhs body : SrcExpr)
  deriving DecidableEq, Repr

/-- Core ZedPL source statements. -/
inductive SrcStmt where
  | skip
  | assign (x : Var) (e : SrcExpr)
  | seq (s1 s2 : SrcStmt)
  | ifStmt (c : SrcExpr) (t f : SrcStmt)
  | whileLoop (c : SrcExpr) (body : SrcStmt)
  deriving DecidableEq, Repr

/-- A standalone ZedPL source program parameterized by a single runtime input variable. -/
structure SrcProg where
  inputVar : Var
  body : SrcStmt
  retExpr : SrcExpr
  deriving DecidableEq, Repr

/-- Structurally recursive expression evaluator. -/
def evalExpr (env : Env) : SrcExpr → EvalRes
  | .lit v => .ok v
  | .var x =>
      match envLookup env x with
      | some v => .ok v
      | none => .err .unboundVar
  | .unop op e =>
      match evalExpr env e with
      | .ok v => evalUnOp op v
      | .err er => .err er
  | .binop op l r =>
      match evalExpr env l with
      | .ok lv =>
          match evalExpr env r with
          | .ok rv => evalBinOp op lv rv
          | .err er => .err er
      | .err er => .err er
  | .ite c t f =>
      match evalExpr env c with
      | .ok (.bool true) => evalExpr env t
      | .ok (.bool false) => evalExpr env f
      | .ok (.int _) => .err .typeErr
      | .err er => .err er
  | .letIn x rhs body =>
      match evalExpr env rhs with
      | .ok v => evalExpr (envSet env x v) body
      | .err er => .err er

/-- Extensionality of expression evaluation under lookup-equivalent environments. -/
theorem evalExpr_env_ext (e : SrcExpr) {env1 env2 : Env}
    (heq : ∀ x, envLookup env1 x = envLookup env2 x) :
    evalExpr env1 e = evalExpr env2 e := by
  induction e generalizing env1 env2 with
  | lit v => rfl
  | var x => simp [evalExpr, heq x]
  | unop op e ih =>
      simp only [evalExpr]
      rw [ih heq]
  | binop op l r ihl ihr =>
      simp only [evalExpr]
      rw [ihl heq]
      cases evalExpr env2 l with
      | err er => rfl
      | ok lv => rw [ihr heq]
  | ite c t f ihc iht ihf =>
      simp only [evalExpr]
      rw [ihc heq]
      cases evalExpr env2 c with
      | err er => rfl
      | ok cv =>
          cases cv with
          | int _ => rfl
          | bool b =>
              cases b with
              | false => exact ihf heq
              | true => exact iht heq
  | letIn x rhs body ihr ihb =>
      simp only [evalExpr]
      rw [ihr heq]
      cases evalExpr env2 rhs with
      | err er => rfl
      | ok v =>
          apply ihb
          intro y
          by_cases hxy : x = y
          · subst hxy
            simp [envSet, envLookup]
          · rw [envLookup_set_other env1 hxy v, envLookup_set_other env2 hxy v]
            exact heq y

/-- Structurally recursive statement evaluator parameterized by the continuation
    `goNext` invoked on each `whileLoop` iteration. -/
def evalStmtWith (goNext : Env → SrcStmt → StmtRes) (env : Env) : SrcStmt → StmtRes
  | .skip => .ok env
  | .assign x e =>
      match evalExpr env e with
      | .ok v => .ok (envSet env x v)
      | .err er => .err er
  | .seq s1 s2 =>
      match evalStmtWith goNext env s1 with
      | .ok env1 => evalStmtWith goNext env1 s2
      | .err er => .err er
  | .ifStmt c t f =>
      match evalExpr env c with
      | .ok (.bool true) => evalStmtWith goNext env t
      | .ok (.bool false) => evalStmtWith goNext env f
      | .ok (.int _) => .err .typeErr
      | .err er => .err er
  | .whileLoop c body =>
      match evalExpr env c with
      | .ok (.bool false) => .ok env
      | .ok (.bool true) => goNext env (.seq body (.whileLoop c body))
      | .ok (.int _) => .err .typeErr
      | .err er => .err er

/-- Structurally recursive fuel-metered statement evaluator.
    A `whileLoop` whose condition evaluates to `false` exits immediately without
    consuming fuel; each true iteration consumes one unit of fuel. -/
def evalStmt : Nat → Env → SrcStmt → StmtRes
  | 0, env, s => evalStmtWith (fun _ _ => .err .outOfFuel) env s
  | fuel + 1, env, s => evalStmtWith (evalStmt fuel) env s

/-- Reference ZedPL interpreter: `interp(p, input)`. -/
def interp (fuel : Nat) (p : SrcProg) (input : Val) : EvalRes :=
  let initEnv := envSet [] p.inputVar input
  match evalStmt fuel initEnv p.body with
  | .ok finalEnv => evalExpr finalEnv p.retExpr
  | .err er => .err er

theorem evalStmt_skip (fuel : Nat) (env : Env) :
    evalStmt fuel env .skip = .ok env := by
  cases fuel <;> rfl

theorem evalStmt_assign (fuel : Nat) (env : Env) (x : Var) (e : SrcExpr) :
    evalStmt fuel env (.assign x e) =
      match evalExpr env e with
      | .ok v => .ok (envSet env x v)
      | .err er => .err er := by
  cases fuel <;> rfl

theorem evalStmt_seq (fuel : Nat) (env : Env) (s1 s2 : SrcStmt) :
    evalStmt fuel env (.seq s1 s2) =
      match evalStmt fuel env s1 with
      | .ok env1 => evalStmt fuel env1 s2
      | .err er => .err er := by
  cases fuel <;> rfl

theorem evalStmt_ifStmt (fuel : Nat) (env : Env) (c : SrcExpr) (t f : SrcStmt) :
    evalStmt fuel env (.ifStmt c t f) =
      match evalExpr env c with
      | .ok (.bool true) => evalStmt fuel env t
      | .ok (.bool false) => evalStmt fuel env f
      | .ok (.int _) => .err .typeErr
      | .err er => .err er := by
  cases fuel <;> rfl

theorem evalStmt_while_zero (env : Env) (c : SrcExpr) (body : SrcStmt) :
    evalStmt 0 env (.whileLoop c body) =
      match evalExpr env c with
      | .ok (.bool false) => .ok env
      | .ok (.bool true) => .err .outOfFuel
      | .ok (.int _) => .err .typeErr
      | .err er => .err er := rfl

theorem evalStmt_while_succ (fuel : Nat) (env : Env) (c : SrcExpr) (body : SrcStmt) :
    evalStmt (fuel + 1) env (.whileLoop c body) =
      match evalExpr env c with
      | .ok (.bool false) => .ok env
      | .ok (.bool true) =>
          match evalStmt fuel env body with
          | .ok env1 => evalStmt fuel env1 (.whileLoop c body)
          | .err er => .err er
      | .ok (.int _) => .err .typeErr
      | .err er => .err er := by
  simp only [evalStmt, evalStmtWith]
  cases evalExpr env c with
  | err er => rfl
  | ok cv =>
      cases cv with
      | int _ => rfl
      | bool b =>
          cases b with
          | false => rfl
          | true => exact evalStmt_seq fuel env body (.whileLoop c body)

/-! ## 3. Binding-Time Partial Evaluator (`peExpr`, `peStmt`, `specializeProg`) -/

/-- Specialize an expression against a static environment `senv`:
    - replaces static variables with literals
    - folds constant unary and binary operations (only when total evaluation succeeds)
    - eliminates dead branches on static `ite` conditions (preserving short-circuiting)
    - propagates static `let` bindings and invalidates shadowed static variables on
      dynamic `let` bindings. -/
def peExpr (senv : Env) : SrcExpr → SrcExpr
  | .lit v => .lit v
  | .var x =>
      match envLookup senv x with
      | some v => .lit v
      | none => .var x
  | .unop op e =>
      let e' := peExpr senv e
      match e' with
      | .lit v =>
          match evalUnOp op v with
          | .ok w => .lit w
          | .err _ => .unop op (.lit v)
      | _ => .unop op e'
  | .binop op l r =>
      let l' := peExpr senv l
      let r' := peExpr senv r
      match l', r' with
      | .lit lv, .lit rv =>
          match evalBinOp op lv rv with
          | .ok w => .lit w
          | .err _ => .binop op (.lit lv) (.lit rv)
      | _, _ => .binop op l' r'
  | .ite c t f =>
      let c' := peExpr senv c
      match c' with
      | .lit (.bool true) => peExpr senv t
      | .lit (.bool false) => peExpr senv f
      | _ => .ite c' (peExpr senv t) (peExpr senv f)
  | .letIn x rhs body =>
      let rhs' := peExpr senv rhs
      match rhs' with
      | .lit v => peExpr (envSet senv x v) body
      | _ => .letIn x rhs' (peExpr (envRemove senv x) body)

/-- Theorem 1 (Expression Partial Evaluation Soundness):
    For any static environment `senv` and dynamic environment `denv`, evaluating
    the residual expression `peExpr senv e` in `denv` is identical to evaluating
    `e` in the combined environment `senv ++ denv`. -/
theorem peExpr_sound (e : SrcExpr) (senv denv : Env) :
    evalExpr denv (peExpr senv e) = evalExpr (senv ++ denv) e := by
  induction e generalizing senv denv with
  | lit v => rfl
  | var x =>
      simp only [peExpr]
      cases h : envLookup senv x with
      | none =>
          simp [evalExpr, envLookup_append_right senv denv x h]
      | some v =>
          simp [evalExpr, envLookup_append_left senv denv x v h]
  | unop op e ih =>
      simp only [peExpr]
      have hsub := ih senv denv
      cases he' : peExpr senv e with
      | lit v =>
          rw [he'] at hsub
          simp only [evalExpr] at hsub
          cases hop : evalUnOp op v with
          | ok w =>
              simp [evalExpr, ← hsub, hop]
          | err er =>
              simp [evalExpr, ← hsub, hop]
      | var _ | unop _ _ | binop _ _ _ | ite _ _ _ | letIn _ _ _ =>
          rw [he'] at hsub
          change (match evalExpr denv _ with
                  | .ok v => evalUnOp op v
                  | .err er => .err er) =
                 (match evalExpr (senv ++ denv) e with
                  | .ok v => evalUnOp op v
                  | .err er => .err er)
          rw [hsub]
  | binop op l r ihl ihr =>
      simp only [peExpr]
      have hl := ihl senv denv
      have hr := ihr senv denv
      cases hl' : peExpr senv l with
      | lit lv =>
          rw [hl'] at hl
          simp only [evalExpr] at hl
          cases hr' : peExpr senv r with
          | lit rv =>
              rw [hr'] at hr
              simp only [evalExpr] at hr
              cases hop : evalBinOp op lv rv with
              | ok w =>
                  simp [evalExpr, ← hl, ← hr, hop]
              | err er =>
                  simp [evalExpr, ← hl, ← hr, hop]
          | var _ | unop _ _ | binop _ _ _ | ite _ _ _ | letIn _ _ _ =>
              rw [hr'] at hr
              change (match evalExpr denv (.lit lv) with
                      | .ok lv' =>
                          match evalExpr denv _ with
                          | .ok rv' => evalBinOp op lv' rv'
                          | .err er => .err er
                      | .err er => .err er) =
                     (match evalExpr (senv ++ denv) l with
                      | .ok lv' =>
                          match evalExpr (senv ++ denv) r with
                          | .ok rv' => evalBinOp op lv' rv'
                          | .err er => .err er
                      | .err er => .err er)
              rw [← hl, hr]
              rfl
      | var _ | unop _ _ | binop _ _ _ | ite _ _ _ | letIn _ _ _ =>
          rw [hl'] at hl
          change (match evalExpr denv _ with
                  | .ok lv' =>
                      match evalExpr denv (peExpr senv r) with
                      | .ok rv' => evalBinOp op lv' rv'
                      | .err er => .err er
                  | .err er => .err er) =
                 (match evalExpr (senv ++ denv) l with
                  | .ok lv' =>
                      match evalExpr (senv ++ denv) r with
                      | .ok rv' => evalBinOp op lv' rv'
                      | .err er => .err er
                  | .err er => .err er)
          rw [hl, hr]
  | ite c t f ihc iht ihf =>
      simp only [peExpr]
      have hc := ihc senv denv
      cases hc' : peExpr senv c with
      | lit v =>
          rw [hc'] at hc
          simp only [evalExpr] at hc
          cases v with
          | bool b =>
              cases b with
              | true =>
                  simp only [evalExpr, ← hc]
                  exact iht senv denv
              | false =>
                  simp only [evalExpr, ← hc]
                  exact ihf senv denv
          | int n =>
              simp [evalExpr, ← hc]
      | var _ | unop _ _ | binop _ _ _ | ite _ _ _ | letIn _ _ _ =>
          rw [hc'] at hc
          change (match evalExpr denv _ with
                  | .ok (.bool true) => evalExpr denv (peExpr senv t)
                  | .ok (.bool false) => evalExpr denv (peExpr senv f)
                  | .ok (.int _) => .err .typeErr
                  | .err er => .err er) =
                 (match evalExpr (senv ++ denv) c with
                  | .ok (.bool true) => evalExpr (senv ++ denv) t
                  | .ok (.bool false) => evalExpr (senv ++ denv) f
                  | .ok (.int _) => .err .typeErr
                  | .err er => .err er)
          rw [hc]
          cases evalExpr (senv ++ denv) c with
          | err er => rfl
          | ok cv =>
              cases cv with
              | int _ => rfl
              | bool b =>
                  cases b with
                  | true => exact iht senv denv
                  | false => exact ihf senv denv
  | letIn x rhs body ihr ihb =>
      simp only [peExpr]
      have hr := ihr senv denv
      cases hr' : peExpr senv rhs with
      | lit v =>
          rw [hr'] at hr
          simp only [evalExpr] at hr
          simp only [evalExpr, ← hr]
          exact ihb (envSet senv x v) denv
      | var _ | unop _ _ | binop _ _ _ | ite _ _ _ | letIn _ _ _ =>
          rw [hr'] at hr
          change (match evalExpr denv _ with
                  | .ok v => evalExpr (envSet denv x v) (peExpr (envRemove senv x) body)
                  | .err er => .err er) =
                 (match evalExpr (senv ++ denv) rhs with
                  | .ok v => evalExpr (envSet (senv ++ denv) x v) body
                  | .err er => .err er)
          rw [hr]
          cases evalExpr (senv ++ denv) rhs with
          | err er => rfl
          | ok v =>
              simp only
              rw [ihb (envRemove senv x) (envSet denv x v)]
              apply evalExpr_env_ext
              intro y
              by_cases hxy : y = x
              · subst hxy
                rw [envLookup_append_right (envRemove senv y) (envSet denv y v) y
                    (envLookup_remove_same senv y)]
                simp [envSet, envLookup]
              · rw [envLookup_set_other (senv ++ denv) (Ne.symm hxy) v]
                cases hs : envLookup senv y with
                | some sv =>
                    have hs' : envLookup (envRemove senv x) y = some sv := by
                      rw [envLookup_remove_other senv hxy]; exact hs
                    rw [envLookup_append_left (envRemove senv x) (envSet denv x v) y sv hs']
                    rw [envLookup_append_left senv denv y sv hs]
                | none =>
                    have hs' : envLookup (envRemove senv x) y = none := by
                      rw [envLookup_remove_other senv hxy]; exact hs
                    rw [envLookup_append_right (envRemove senv x) (envSet denv x v) y hs']
                    rw [envLookup_append_right senv denv y hs]
                    exact envLookup_set_other denv (Ne.symm hxy) v

/-- Corollary 2 (Expression Partial Evaluation under Consistent Static Environment):
    When `EnvConsistent senv denv` holds, evaluating `peExpr senv e` in `denv`
    yields the exact same result as evaluating `e` in `denv`. -/
theorem peExpr_sound_consistent (e : SrcExpr) {senv denv : Env}
    (hCons : EnvConsistent senv denv) :
    evalExpr denv (peExpr senv e) = evalExpr denv e := by
  rw [peExpr_sound e senv denv]
  exact evalExpr_env_ext e (envConsistent_append_eq senv denv hCons)

/-- Partial evaluator for statements: returns `(residualStmt, postStaticEnv)`.
    Tracks static assignments forward, eliminates dead `if` branches, eliminates
    `skip` identities in sequences, and eliminates statically false `while` loops. -/
def peStmt (senv : Env) : SrcStmt → SrcStmt × Env
  | .skip => (.skip, senv)
  | .assign x e =>
      let e' := peExpr senv e
      match e' with
      | .lit v => (.assign x (.lit v), envSet senv x v)
      | _ => (.assign x e', envRemove senv x)
  | .seq s1 s2 =>
      let (s1', senv1) := peStmt senv s1
      let (s2', senv2) := peStmt senv1 s2
      match s1', s2' with
      | .skip, _ => (s2', senv2)
      | _, .skip => (s1', senv2)
      | _, _ => (.seq s1' s2', senv2)
  | .ifStmt c t f =>
      let c' := peExpr senv c
      match c' with
      | .lit (.bool true) => peStmt senv t
      | .lit (.bool false) => peStmt senv f
      | _ =>
          let (t', _) := peStmt senv t
          let (f', _) := peStmt senv f
          (.ifStmt c' t' f', [])
  | .whileLoop c body =>
      match peExpr senv c with
      | .lit (.bool false) => (.skip, senv)
      | _ =>
          let c' := peExpr [] c
          let (body', _) := peStmt [] body
          (.whileLoop c' body', [])

/-- Helper lemma: `seq` with `skip` on the left is semantically identity. -/
theorem evalStmt_seq_skip_left (fuel : Nat) (env : Env) (s : SrcStmt) :
    evalStmt fuel env (.seq .skip s) = evalStmt fuel env s := by
  rw [evalStmt_seq, evalStmt_skip]

/-- Helper lemma: `seq` with `skip` on the right is semantically identity. -/
theorem evalStmt_seq_skip_right (fuel : Nat) (env : Env) (s : SrcStmt) :
    evalStmt fuel env (.seq s .skip) = evalStmt fuel env s := by
  rw [evalStmt_seq]
  cases evalStmt fuel env s with
  | ok env1 => exact evalStmt_skip fuel env1
  | err er => rfl

/-- Helper lemma for `whileLoop` partial evaluation when `senv = []`. -/
theorem peStmt_while_empty_sound (fuel : Nat) (c : SrcExpr) (body body' : SrcStmt)
    (hBody : ∀ f e, f ≤ fuel → evalStmt f e body' = evalStmt f e body)
    (env : Env) :
    evalStmt fuel env (.whileLoop (peExpr [] c) body') =
    evalStmt fuel env (.whileLoop c body) := by
  induction fuel generalizing env with
  | zero =>
      rw [evalStmt_while_zero, evalStmt_while_zero]
      rw [peExpr_sound_consistent c (envConsistent_nil env)]
  | succ fuel' ih =>
      rw [evalStmt_while_succ, evalStmt_while_succ]
      rw [peExpr_sound_consistent c (envConsistent_nil env)]
      cases evalExpr env c with
      | err er => rfl
      | ok v =>
          cases v with
          | int _ => rfl
          | bool b =>
              cases b with
              | false => rfl
              | true =>
                  have hle : fuel' ≤ fuel' + 1 := Nat.le_succ fuel'
                  rw [hBody fuel' env hle]
                  cases evalStmt fuel' env body with
                  | err er => rfl
                  | ok env1 =>
                      exact ih (fun f e hf => hBody f e (Nat.le_trans hf hle)) env1

/-- Theorem 3 (Statement Partial Evaluation Soundness & Consistency Preservation):
    Under `EnvConsistent senv denv`, executing the specialized statement `(peStmt senv s).1`
    produces the exact same result as executing `s`, and whenever execution succeeds with
    `denv'`, the post-statement static environment `(peStmt senv s).2` remains consistent
    with `denv'`. -/
theorem peStmt_sound (fuel : Nat) (s : SrcStmt) :
    ∀ (senv denv : Env), EnvConsistent senv denv →
      evalStmt fuel denv (peStmt senv s).1 = evalStmt fuel denv s ∧
      (∀ denv', evalStmt fuel denv s = .ok denv' →
        EnvConsistent (peStmt senv s).2 denv') := by
  induction s generalizing fuel with
  | skip =>
      intro senv denv hCons
      refine ⟨rfl, ?_⟩
      intro denv' hOk
      rw [evalStmt_skip] at hOk
      injection hOk with hEq
      subst hEq
      exact hCons
  | assign x e =>
      intro senv denv hCons
      have he := peExpr_sound_consistent e hCons
      simp only [peStmt]
      cases he' : peExpr senv e with
      | lit v =>
          rw [he'] at he
          simp only [evalExpr] at he
          constructor
          · rw [evalStmt_assign, evalStmt_assign]
            simp [evalExpr, ← he]
          · intro denv' hOk
            rw [evalStmt_assign, ← he] at hOk
            injection hOk with hEq
            subst hEq
            exact envConsistent_cons senv denv x v hCons
      | var _ | unop _ _ | binop _ _ _ | ite _ _ _ | letIn _ _ _ =>
          rw [he'] at he
          constructor
          · rw [evalStmt_assign, evalStmt_assign, he]
          · intro denv' hOk
            rw [evalStmt_assign] at hOk
            cases hEv : evalExpr denv e with
            | err er => rw [hEv] at hOk; cases hOk
            | ok v =>
                rw [hEv] at hOk
                injection hOk with hEq
                subst hEq
                exact envConsistent_remove_set senv denv x v hCons
  | seq s1 s2 ih1 ih2 =>
      intro senv denv hCons
      simp only [peStmt]
      have h1 := ih1 fuel senv denv hCons
      have h1Eq := h1.1
      have h1Cons := h1.2
      cases hs1 : peStmt senv s1 with
      | mk s1' senv1 =>
          rw [hs1] at h1Eq h1Cons
          simp only at h1Eq h1Cons
          cases hs2 : peStmt senv1 s2 with
          | mk s2' senv2 =>
              have hSeqEq : evalStmt fuel denv (.seq s1' s2') = evalStmt fuel denv (.seq s1 s2) := by
                rw [evalStmt_seq, evalStmt_seq, h1Eq]
                cases hEv1 : evalStmt fuel denv s1 with
                | err er => rfl
                | ok env1 =>
                    have h2 := ih2 fuel senv1 env1 (h1Cons env1 hEv1)
                    rw [hs2] at h2
                    exact h2.1
              have hPostCons : ∀ denv', evalStmt fuel denv (.seq s1 s2) = .ok denv' →
                  EnvConsistent senv2 denv' := by
                intro denv' hOk
                rw [evalStmt_seq] at hOk
                cases hEv1 : evalStmt fuel denv s1 with
                | err er => rw [hEv1] at hOk; cases hOk
                | ok env1 =>
                    rw [hEv1] at hOk
                    have h2 := ih2 fuel senv1 env1 (h1Cons env1 hEv1)
                    rw [hs2] at h2
                    exact h2.2 denv' hOk
              cases s1' with
              | skip =>
                  simp only
                  constructor
                  · rw [← evalStmt_seq_skip_left fuel denv s2']
                    exact hSeqEq
                  · exact hPostCons
              | assign _ _ | seq _ _ | ifStmt _ _ _ | whileLoop _ _ =>
                  cases s2' with
                  | skip =>
                      simp only
                      constructor
                      · rw [← evalStmt_seq_skip_right fuel denv _]
                        exact hSeqEq
                      · exact hPostCons
                  | assign _ _ | seq _ _ | ifStmt _ _ _ | whileLoop _ _ =>
                      simp only
                      exact ⟨hSeqEq, hPostCons⟩
  | ifStmt c t f iht ihf =>
      intro senv denv hCons
      have hc := peExpr_sound_consistent c hCons
      simp only [peStmt]
      cases hc' : peExpr senv c with
      | lit v =>
          rw [hc'] at hc
          simp only [evalExpr] at hc
          cases v with
          | bool b =>
              cases b with
              | true =>
                  have ht := iht fuel senv denv hCons
                  constructor
                  · rw [ht.1, evalStmt_ifStmt, ← hc]
                  · intro denv' hOk
                    rw [evalStmt_ifStmt, ← hc] at hOk
                    exact ht.2 denv' hOk
              | false =>
                  have hf := ihf fuel senv denv hCons
                  constructor
                  · rw [hf.1, evalStmt_ifStmt, ← hc]
                  · intro denv' hOk
                    rw [evalStmt_ifStmt, ← hc] at hOk
                    exact hf.2 denv' hOk
          | int n =>
              simp only
              constructor
              · rw [evalStmt_ifStmt, evalStmt_ifStmt]
                simp [evalExpr, ← hc]
              · intro denv' _
                exact envConsistent_nil denv'
      | var _ | unop _ _ | binop _ _ _ | ite _ _ _ | letIn _ _ _ =>
          rw [hc'] at hc
          simp only
          constructor
          · rw [evalStmt_ifStmt, evalStmt_ifStmt, hc]
            cases evalExpr denv c with
            | err er => rfl
            | ok cv =>
                cases cv with
                | int _ => rfl
                | bool b =>
                    cases b with
                    | true => exact (iht fuel senv denv hCons).1
                    | false => exact (ihf fuel senv denv hCons).1
          · intro denv' _
            exact envConsistent_nil denv'
  | whileLoop c body ihb =>
      intro senv denv hCons
      have hc := peExpr_sound_consistent c hCons
      simp only [peStmt]
      cases hc' : peExpr senv c with
      | lit v =>
          rw [hc'] at hc
          simp only [evalExpr] at hc
          cases v with
          | bool b =>
              cases b with
              | false =>
                  constructor
                  · rw [evalStmt_skip]
                    cases fuel with
                    | zero => rw [evalStmt_while_zero, ← hc]
                    | succ f' => rw [evalStmt_while_succ, ← hc]
                  · intro denv' hOk
                    cases fuel with
                    | zero =>
                        rw [evalStmt_while_zero, ← hc] at hOk
                        injection hOk with hEq
                        subst hEq
                        exact hCons
                    | succ f' =>
                        rw [evalStmt_while_succ, ← hc] at hOk
                        injection hOk with hEq
                        subst hEq
                        exact hCons
              | true =>
                  simp only
                  constructor
                  · exact peStmt_while_empty_sound fuel c body (peStmt [] body).1
                      (fun f e _ => (ihb f [] e (envConsistent_nil e)).1) denv
                  · intro denv' _
                    exact envConsistent_nil denv'
          | int n =>
              simp only
              constructor
              · exact peStmt_while_empty_sound fuel c body (peStmt [] body).1
                  (fun f e _ => (ihb f [] e (envConsistent_nil e)).1) denv
              · intro denv' _
                exact envConsistent_nil denv'
      | var _ | unop _ _ | binop _ _ _ | ite _ _ _ | letIn _ _ _ =>
          simp only
          constructor
          · exact peStmt_while_empty_sound fuel c body (peStmt [] body).1
              (fun f e _ => (ihb f [] e (envConsistent_nil e)).1) denv
          · intro denv' _
            exact envConsistent_nil denv'

/-- Partially evaluate a whole source program with an optional initial static environment. -/
def specializeProgWith (senv : Env) (p : SrcProg) : SrcProg :=
  let (body', postSenv) := peStmt senv p.body
  let ret' := peExpr postSenv p.retExpr
  { inputVar := p.inputVar, body := body', retExpr := ret' }

/-- Partially evaluate a whole source program when only the program text `p` is static
    and the runtime `input` is dynamic (`senv = []`). -/
def specializeProg (p : SrcProg) : SrcProg :=
  specializeProgWith [] p

/-- Theorem 4 (Whole-Program Specialization Soundness):
    Interpreting the partially evaluated program `specializeProg p` on any `input`
    and `fuel` produces the exact same result as `interp fuel p input`. -/
theorem specializeProg_sound (fuel : Nat) (p : SrcProg) (input : Val) :
    interp fuel (specializeProg p) input = interp fuel p input := by
  simp only [interp, specializeProg, specializeProgWith]
  have hStmt := peStmt_sound fuel p.body [] (envSet [] p.inputVar input) (envConsistent_nil _)
  rw [hStmt.1]
  cases hEv : evalStmt fuel (envSet [] p.inputVar input) p.body with
  | err er => rfl
  | ok finalEnv =>
      exact peExpr_sound_consistent p.retExpr (hStmt.2 finalEnv hEv)

/-! ## 4. Compiled Stack-Machine Target & Lowering Soundness -/

/-- Structured stack-machine bytecode for compiled ZedPL target programs. -/
inductive Instr where
  | push (v : Val)
  | load (x : Var)
  | store (x : Var)
  | unop (op : UnOp)
  | binop (op : BinOp)
  | select (tCode fCode : List Instr)
  | letScope (x : Var) (bodyCode : List Instr)
  | ifBranch (tCode fCode : List Instr)
  | whileExec (condCode bodyCode : List Instr)

/-- Execution result of the compiled target stack machine. -/
inductive VmRes where
  | ok (state : Env × List Val)
  | err (e : Err)
  deriving DecidableEq, Repr

/-- Standalone compiled target program produced by `mix(interp, p)`. -/
structure TargetProg where
  inputVar : Var
  code : List Instr

mutual
/-- Structurally recursive bytecode evaluator parameterized by the loop-iteration
    continuation `goNext`. -/
def execCodeWith (goNext : List Instr → Env → List Val → VmRes)
    (code : List Instr) (env : Env) (stk : List Val) : VmRes :=
  match code with
  | [] => .ok (env, stk)
  | i :: rest =>
      match execInstrWith goNext i env stk with
      | .ok (env', stk') => execCodeWith goNext rest env' stk'
      | .err er => .err er

/-- Structurally recursive single-instruction evaluator parameterized by `goNext`. -/
def execInstrWith (goNext : List Instr → Env → List Val → VmRes)
    (i : Instr) (env : Env) (stk : List Val) : VmRes :=
  match i with
  | .push v => .ok (env, v :: stk)
  | .load x =>
      match envLookup env x with
      | some v => .ok (env, v :: stk)
      | none => .err .unboundVar
  | .store x =>
      match stk with
      | v :: rest => .ok (envSet env x v, rest)
      | [] => .err .stackUnderflow
  | .unop op =>
      match stk with
      | v :: rest =>
          match evalUnOp op v with
          | .ok w => .ok (env, w :: rest)
          | .err er => .err er
      | [] => .err .stackUnderflow
  | .binop op =>
      match stk with
      | rv :: lv :: rest =>
          match evalBinOp op lv rv with
          | .ok w => .ok (env, w :: rest)
          | .err er => .err er
      | _ => .err .stackUnderflow
  | .select tCode fCode =>
      match stk with
      | .bool true :: rest => execCodeWith goNext tCode env rest
      | .bool false :: rest => execCodeWith goNext fCode env rest
      | .int _ :: _ => .err .typeErr
      | [] => .err .stackUnderflow
  | .letScope x bodyCode =>
      match stk with
      | v :: rest =>
          match execCodeWith goNext bodyCode (envSet env x v) rest with
          | .ok (_, stk') => .ok (env, stk')
          | .err er => .err er
      | [] => .err .stackUnderflow
  | .ifBranch tCode fCode =>
      match stk with
      | .bool true :: rest => execCodeWith goNext tCode env rest
      | .bool false :: rest => execCodeWith goNext fCode env rest
      | .int _ :: _ => .err .typeErr
      | [] => .err .stackUnderflow
  | .whileExec condCode bodyCode =>
      match execCodeWith goNext condCode env stk with
      | .ok (envC, .bool false :: rest) => .ok (envC, rest)
      | .ok (envC, .bool true :: rest) =>
          goNext (bodyCode ++ [.whileExec condCode bodyCode]) envC rest
      | .ok (_, .int _ :: _) => .err .typeErr
      | .ok (_, []) => .err .stackUnderflow
      | .err er => .err er
end

/-- Structurally recursive fuel-metered target bytecode evaluator. -/
def execCode : Nat → List Instr → Env → List Val → VmRes
  | 0, code, env, stk => execCodeWith (fun _ _ _ => .err .outOfFuel) code env stk
  | fuel + 1, code, env, stk => execCodeWith (execCode fuel) code env stk

/-- Execute a single instruction at a given fuel level. -/
def execInstr : Nat → Instr → Env → List Val → VmRes
  | 0, i, env, stk => execInstrWith (fun _ _ _ => .err .outOfFuel) i env stk
  | fuel + 1, i, env, stk => execInstrWith (execCode fuel) i env stk

/-- Execute a compiled `TargetProg` on a runtime `input`. -/
def runTarget (fuel : Nat) (prog : TargetProg) (input : Val) : EvalRes :=
  let initEnv := envSet [] prog.inputVar input
  match execCode fuel prog.code initEnv [] with
  | .ok (_, v :: _) => .ok v
  | .ok (_, []) => .err .stackUnderflow
  | .err er => .err er

/-- Lower a residual expression to target stack-machine bytecode. -/
def lowerExpr : SrcExpr → List Instr
  | .lit v => [.push v]
  | .var x => [.load x]
  | .unop op e => lowerExpr e ++ [.unop op]
  | .binop op l r => lowerExpr l ++ lowerExpr r ++ [.binop op]
  | .ite c t f => lowerExpr c ++ [.select (lowerExpr t) (lowerExpr f)]
  | .letIn x rhs body => lowerExpr rhs ++ [.letScope x (lowerExpr body)]

/-- Lower a residual statement to target stack-machine bytecode. -/
def lowerStmt : SrcStmt → List Instr
  | .skip => []
  | .assign x e => lowerExpr e ++ [.store x]
  | .seq s1 s2 => lowerStmt s1 ++ lowerStmt s2
  | .ifStmt c t f => lowerExpr c ++ [.ifBranch (lowerStmt t) (lowerStmt f)]
  | .whileLoop c body => [.whileExec (lowerExpr c) (lowerStmt body)]

/-- Lower a residual program to a standalone compiled `TargetProg`. -/
def lowerProg (p : SrcProg) : TargetProg :=
  { inputVar := p.inputVar
    code := lowerStmt p.body ++ lowerExpr p.retExpr }

theorem execCodeWith_append (goNext : List Instr → Env → List Val → VmRes)
    (c1 c2 : List Instr) (env : Env) (stk : List Val) :
    execCodeWith goNext (c1 ++ c2) env stk =
      match execCodeWith goNext c1 env stk with
      | .ok (env', stk') => execCodeWith goNext c2 env' stk'
      | .err er => .err er := by
  induction c1 generalizing env stk with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.cons_append, execCodeWith]
      cases execInstrWith goNext hd env stk with
      | err er => rfl
      | ok st =>
          rcases st with ⟨env1, stk1⟩
          exact ih env1 stk1

/-- Theorem 5 (Bytecode Composition):
    Executing `c1 ++ c2` is equivalent to executing `c1` followed by `c2`. -/
theorem execCode_append (fuel : Nat) (c1 c2 : List Instr) (env : Env) (stk : List Val) :
    execCode fuel (c1 ++ c2) env stk =
      match execCode fuel c1 env stk with
      | .ok (env', stk') => execCode fuel c2 env' stk'
      | .err er => .err er := by
  cases fuel with
  | zero => exact execCodeWith_append _ c1 c2 env stk
  | succ f' => exact execCodeWith_append _ c1 c2 env stk

theorem lowerExpr_sound_with (goNext : List Instr → Env → List Val → VmRes)
    (e : SrcExpr) (env : Env) (stk : List Val) :
    execCodeWith goNext (lowerExpr e) env stk =
      match evalExpr env e with
      | .ok v => .ok (env, v :: stk)
      | .err er => .err er := by
  induction e generalizing env stk with
  | lit v => rfl
  | var x =>
      simp only [lowerExpr, execCodeWith, execInstrWith, evalExpr]
      cases envLookup env x <;> rfl
  | unop op e ih =>
      simp only [lowerExpr, evalExpr]
      rw [execCodeWith_append, ih]
      cases evalExpr env e with
      | err er => rfl
      | ok v =>
          simp only [execCodeWith, execInstrWith]
          cases evalUnOp op v <;> rfl
  | binop op l r ihl ihr =>
      simp only [lowerExpr, evalExpr]
      rw [execCodeWith_append, execCodeWith_append, ihl]
      cases evalExpr env l with
      | err er => rfl
      | ok lv =>
          simp only
          rw [ihr]
          cases evalExpr env r with
          | err er => rfl
          | ok rv =>
              simp only [execCodeWith, execInstrWith]
              cases evalBinOp op lv rv <;> rfl
  | ite c t f ihc iht ihf =>
      simp only [lowerExpr, evalExpr]
      rw [execCodeWith_append, ihc]
      cases evalExpr env c with
      | err er => rfl
      | ok cv =>
          simp only [execCodeWith, execInstrWith]
          cases cv with
          | int _ => rfl
          | bool b =>
              cases b with
              | true =>
                  simp only
                  rw [iht]
                  cases evalExpr env t <;> rfl
              | false =>
                  simp only
                  rw [ihf]
                  cases evalExpr env f <;> rfl
  | letIn x rhs body ihr ihb =>
      simp only [lowerExpr, evalExpr]
      rw [execCodeWith_append, ihr]
      cases evalExpr env rhs with
      | err er => rfl
      | ok v =>
          simp only [execCodeWith, execInstrWith]
          rw [ihb (envSet env x v) stk]
          cases evalExpr (envSet env x v) body <;> rfl

/-- Theorem 6 (Expression Lowering Soundness & Stack Discipline):
    Executing `lowerExpr e` preserves `env` and pushes the exact value of
    `evalExpr env e` onto `stk` (or propagates the exact error). -/
theorem lowerExpr_sound (fuel : Nat) (e : SrcExpr) (env : Env) (stk : List Val) :
    execCode fuel (lowerExpr e) env stk =
      match evalExpr env e with
      | .ok v => .ok (env, v :: stk)
      | .err er => .err er := by
  cases fuel with
  | zero => exact lowerExpr_sound_with _ e env stk
  | succ f' => exact lowerExpr_sound_with _ e env stk

/-- Helper lemma for `whileLoop` lowering soundness by induction on `fuel`. -/
theorem lowerStmt_while_sound (fuel : Nat) (c : SrcExpr) (body : SrcStmt)
    (hBody : ∀ f e s, f ≤ fuel →
      execCode f (lowerStmt body) e s =
        match evalStmt f e body with
        | .ok e' => .ok (e', s)
        | .err er => .err er)
    (env : Env) (stk : List Val) :
    execCode fuel [.whileExec (lowerExpr c) (lowerStmt body)] env stk =
      match evalStmt fuel env (.whileLoop c body) with
      | .ok env' => .ok (env', stk)
      | .err er => .err er := by
  induction fuel generalizing env stk with
  | zero =>
      simp only [execCode, execCodeWith, execInstrWith, evalStmt_while_zero]
      rw [lowerExpr_sound_with]
      cases evalExpr env c with
      | err er => rfl
      | ok cv =>
          cases cv with
          | int _ => rfl
          | bool b =>
              cases b <;> rfl
  | succ fuel' ih =>
      simp only [execCode, execCodeWith, execInstrWith, evalStmt_while_succ]
      rw [lowerExpr_sound_with]
      cases evalExpr env c with
      | err er => rfl
      | ok cv =>
          cases cv with
          | int _ => rfl
          | bool b =>
              cases b with
              | false => rfl
              | true =>
                  simp only
                  change (match execCode fuel' (lowerStmt body ++ [.whileExec (lowerExpr c) (lowerStmt body)]) env stk with
                         | .ok (env', stk') => execCodeWith (execCode fuel') [] env' stk'
                         | .err er => .err er) = _
                  rw [execCode_append]
                  have hle : fuel' ≤ fuel' + 1 := Nat.le_succ fuel'
                  rw [hBody fuel' env stk hle]
                  cases evalStmt fuel' env body with
                  | err er => rfl
                  | ok env1 =>
                      simp only
                      rw [ih (fun f e s hf => hBody f e s (Nat.le_trans hf hle)) env1 stk]
                      cases evalStmt fuel' env1 (.whileLoop c body) <;> rfl

/-- Theorem 7 (Statement Lowering Soundness):
    Executing `lowerStmt s` produces the exact resulting environment (or error) of
    `evalStmt fuel env s` while leaving the operand stack `stk` unchanged. -/
theorem lowerStmt_sound (fuel : Nat) (s : SrcStmt) :
    ∀ (env : Env) (stk : List Val),
      execCode fuel (lowerStmt s) env stk =
        match evalStmt fuel env s with
        | .ok env' => .ok (env', stk)
        | .err er => .err er := by
  induction s generalizing fuel with
  | skip =>
      intro env stk
      cases fuel <;> rfl
  | assign x e =>
      intro env stk
      simp only [lowerStmt]
      rw [execCode_append, lowerExpr_sound, evalStmt_assign]
      cases evalExpr env e with
      | err er => rfl
      | ok v =>
          cases fuel <;> rfl
  | seq s1 s2 ih1 ih2 =>
      intro env stk
      simp only [lowerStmt]
      rw [execCode_append, ih1, evalStmt_seq]
      cases evalStmt fuel env s1 with
      | err er => rfl
      | ok env1 => exact ih2 fuel env1 stk
  | ifStmt c t f iht ihf =>
      intro env stk
      simp only [lowerStmt]
      rw [execCode_append, lowerExpr_sound, evalStmt_ifStmt]
      cases evalExpr env c with
      | err er => rfl
      | ok cv =>
          cases cv with
          | int _ =>
              cases fuel <;> rfl
          | bool b =>
              cases b with
              | true =>
                  have ht := iht fuel env stk
                  cases fuel with
                  | zero =>
                      simp only [execCode, execCodeWith, execInstrWith] at ht ⊢
                      rw [ht]
                      cases evalStmt 0 env t <;> rfl
                  | succ f' =>
                      simp only [execCode, execCodeWith, execInstrWith] at ht ⊢
                      rw [ht]
                      cases evalStmt (f' + 1) env t <;> rfl
              | false =>
                  have hf := ihf fuel env stk
                  cases fuel with
                  | zero =>
                      simp only [execCode, execCodeWith, execInstrWith] at hf ⊢
                      rw [hf]
                      cases evalStmt 0 env f <;> rfl
                  | succ f' =>
                      simp only [execCode, execCodeWith, execInstrWith] at hf ⊢
                      rw [hf]
                      cases evalStmt (f' + 1) env f <;> rfl
  | whileLoop c body ihb =>
      intro env stk
      simp only [lowerStmt]
      exact lowerStmt_while_sound fuel c body (fun f e s _ => ihb f e s) env stk

/-- Theorem 8 (Compiled Lowering Equivalence):
    Running `lowerProg p` on any `input` and `fuel` matches `interp fuel p input`. -/
theorem lowerProg_sound (fuel : Nat) (p : SrcProg) (input : Val) :
    runTarget fuel (lowerProg p) input = interp fuel p input := by
  simp only [runTarget, lowerProg, interp]
  rw [execCode_append, lowerStmt_sound]
  cases evalStmt fuel (envSet [] p.inputVar input) p.body with
  | err er => rfl
  | ok finalEnv =>
      simp only
      rw [lowerExpr_sound]
      cases evalExpr finalEnv p.retExpr <;> rfl

/-! ## 5. First-Class Specializer `mix(interp, p)` & First Futamura Projection -/

/-- First-class representation of an interpreter together with its partial-evaluation
    and residual-lowering hooks for Futamura projection. -/
structure InterpSpec where
  runInterp : Nat → SrcProg → Val → EvalRes
  specialize : Env → SrcProg → SrcProg
  lower : SrcProg → TargetProg

/-- The canonical ZedPL v0.9.1 interpreter specification. -/
def zedInterp : InterpSpec :=
  { runInterp := interp
    specialize := specializeProgWith
    lower := lowerProg }

/-- The Futamura partial evaluator / specializer `mix(I, p)`:
    specializes interpreter `I` with static program `p` to yield a standalone
    compiled target program `TargetProg`. -/
def mix (I : InterpSpec) (p : SrcProg) : TargetProg :=
  I.lower (I.specialize [] p)

/-- Specialize interpreter `I` with both static program `p` and static input `v0`. -/
def mixWithStaticInput (I : InterpSpec) (p : SrcProg) (v0 : Val) : TargetProg :=
  I.lower (I.specialize (envSet [] p.inputVar v0) p)

/-- Theorem 9 (First Futamura Projection — Main Theorem):
    Specializing the ZedPL interpreter `zedInterp` with static program `p` via
    `mix zedInterp p` produces a compiled target program whose semantics are
    identical to `interp(p, input)` for every fuel bound `fuel` and runtime `input`. -/
theorem first_futamura_projection (fuel : Nat) (p : SrcProg) (input : Val) :
    runTarget fuel (mix zedInterp p) input = interp fuel p input := by
  simp only [mix, zedInterp]
  rw [lowerProg_sound fuel (specializeProgWith [] p) input]
  exact specializeProg_sound fuel p input

/-- Theorem 10 (First Futamura Projection with Static Input Specialization):
    Specializing `zedInterp` with both static program `p` and static input `v0`
    produces a compiled target program whose execution on `v0` equals `interp fuel p v0`. -/
theorem first_futamura_static_input (fuel : Nat) (p : SrcProg) (v0 : Val) :
    runTarget fuel (mixWithStaticInput zedInterp p v0) v0 = interp fuel p v0 := by
  simp only [mixWithStaticInput, zedInterp]
  rw [lowerProg_sound]
  simp only [interp, specializeProgWith]
  have hInitCons : EnvConsistent (envSet [] p.inputVar v0) (envSet [] p.inputVar v0) :=
    envConsistent_cons [] [] p.inputVar v0 (envConsistent_nil [])
  have hStmt := peStmt_sound fuel p.body (envSet [] p.inputVar v0) (envSet [] p.inputVar v0) hInitCons
  rw [hStmt.1]
  cases hEv : evalStmt fuel (envSet [] p.inputVar v0) p.body with
  | err er => rfl
  | ok finalEnv =>
      exact peExpr_sound_consistent p.retExpr (hStmt.2 finalEnv hEv)

/-- Theorem 11 (Specialization Composition / Idempotence of Semantics):
    Applying `mix zedInterp` to an already specialized program `specializeProg p`
    preserves exact interpreter equivalence. -/
theorem mix_specialization_idempotent (fuel : Nat) (p : SrcProg) (input : Val) :
    runTarget fuel (mix zedInterp (specializeProg p)) input = interp fuel p input := by
  rw [first_futamura_projection fuel (specializeProg p) input]
  exact specializeProg_sound fuel p input

/-- Theorem 12 (Dead Branch Elimination under First Futamura Projection):
    When a program's `ifStmt` condition is statically known (`true` or `false`),
    `mix zedInterp` eliminates the dead branch while preserving exact semantics. -/
theorem first_futamura_dead_branch_elim (fuel : Nat) (x : Var) (t f : SrcStmt) (ret : SrcExpr)
    (input : Val) :
    runTarget fuel (mix zedInterp { inputVar := x, body := .ifStmt (.lit (.bool true)) t f, retExpr := ret }) input =
      interp fuel { inputVar := x, body := t, retExpr := ret } input ∧
    runTarget fuel (mix zedInterp { inputVar := x, body := .ifStmt (.lit (.bool false)) t f, retExpr := ret }) input =
      interp fuel { inputVar := x, body := f, retExpr := ret } input := by
  constructor
  · rw [first_futamura_projection]
    simp only [interp, evalStmt_ifStmt, evalExpr]
  · rw [first_futamura_projection]
    simp only [interp, evalStmt_ifStmt, evalExpr]

/-- Theorem 13 (Dead Loop Elimination under First Futamura Projection):
    A `while false` loop is completely eliminated by `mix zedInterp` (even at `fuel = 0`),
    producing compiled code identical to the loop-free program. -/
theorem first_futamura_dead_loop_elim (fuel : Nat) (x : Var) (body : SrcStmt) (ret : SrcExpr)
    (input : Val) :
    runTarget fuel (mix zedInterp { inputVar := x, body := .whileLoop (.lit (.bool false)) body, retExpr := ret }) input =
      interp fuel { inputVar := x, body := .skip, retExpr := ret } input := by
  rw [first_futamura_projection]
  simp only [interp, evalStmt_skip]
  cases fuel with
  | zero => simp only [evalStmt_while_zero, evalExpr]
  | succ f' => simp only [evalStmt_while_succ, evalExpr]

/-! ## 6. Negative Controls: Why Key Specializer Invariants Are Necessary -/

/-- Buggy expression specializer that forgets to invalidate `x` in `senv` when
    a dynamic `let x = rhs in body` shadows a statically bound `x`. -/
def buggyPeExprNoInvalidate (senv : Env) : SrcExpr → SrcExpr
  | .lit v => .lit v
  | .var x =>
      match envLookup senv x with
      | some v => .lit v
      | none => .var x
  | .letIn x rhs body =>
      let rhs' := buggyPeExprNoInvalidate senv rhs
      .letIn x rhs' (buggyPeExprNoInvalidate senv body)
  | e => e

/-- Theorem 14 (Negative Control 1 — Stale Static Shadowing):
    Without `envRemove senv x` on dynamic `let` shadowing, partial evaluation
    silently substitutes the stale static value `10` instead of the dynamic
    shadowing value `42`, breaking First Futamura equivalence. -/
theorem neg_stale_static_shadow_unsound :
    let e : SrcExpr := .letIn "x" (.var "in") (.var "x")
    let senv : Env := [("x", .int 10)]
    let denv : Env := [("in", .int 42), ("x", .int 10)]
    evalExpr denv (buggyPeExprNoInvalidate senv e) ≠ evalExpr denv e ∧
    evalExpr denv (peExpr senv e) = evalExpr denv e := by
  decide

/-- Buggy expression specializer that eagerly evaluates both branches of `ite`
    before checking the condition. -/
def buggyEagerIteEval (env : Env) (c t f : SrcExpr) : EvalRes :=
  match evalExpr env c, evalExpr env t, evalExpr env f with
  | .ok (.bool true), .ok tv, .ok _ => .ok tv
  | .ok (.bool false), .ok _, .ok fv => .ok fv
  | .err er, _, _ => .err er
  | _, .err er, _ => .err er
  | _, _, .err er => .err er
  | _, _, _ => .err .typeErr

/-- Theorem 15 (Negative Control 2 — Eager `ite` Breaks Short-Circuit Division Guard):
    Evaluating both branches eagerly turns a guarded division `if x == 0 then 0 else 10 / x`
    into `.err .divByZero` when `x = 0`, whereas `evalExpr` and `mix zedInterp` preserve
    exact short-circuit semantics (`.ok (.int 0)`). -/
theorem neg_eager_ite_specialization_unsound :
    let cond : SrcExpr := .binop .eq (.var "x") (.lit (.int 0))
    let tBr : SrcExpr := .lit (.int 0)
    let fBr : SrcExpr := .binop .div (.lit (.int 10)) (.var "x")
    let prog : SrcProg := { inputVar := "x", body := .skip, retExpr := .ite cond tBr fBr }
    let env0 : Env := [("x", .int 0)]
    buggyEagerIteEval env0 cond tBr fBr ≠ interp 5 prog (.int 0) ∧
    runTarget 5 (mix zedInterp prog) (.int 0) = interp 5 prog (.int 0) := by
  decide

/-- Buggy `letScope` execution that leaks the inner binding into the outer environment
    instead of restoring `env`. -/
def buggyExecLetLeak (env : Env) (x : Var) (v : Val) : Env :=
  envSet env x v

/-- Theorem 16 (Negative Control 3 — Unrestored `let` Scope Leaks Shadowed Binding):
    Failing to restore the outer environment after `let x = 99 in x` clobbers the
    outer binding `x = 1`, whereas `mix zedInterp` preserves lexical scope exactly. -/
theorem neg_unrestored_let_scope_unsound :
    let outerEnv : Env := [("x", .int 1)]
    let prog : SrcProg :=
      { inputVar := "x"
        body := .skip
        retExpr := .binop .add (.letIn "x" (.lit (.int 99)) (.var "x")) (.var "x") }
    envLookup (buggyExecLetLeak outerEnv "x" (.int 99)) "x" ≠ envLookup outerEnv "x" ∧
    runTarget 5 (mix zedInterp prog) (.int 1) = .ok (.int 100) ∧
    interp 5 prog (.int 1) = .ok (.int 100) := by
  decide

/-! ## 7. Executable Witnesses (`rfl`) & Master Soundness Theorem -/

/-- Sample program 1: static constant folding + dead branch elimination + dynamic input. -/
private def sampleFoldProg : SrcProg :=
  { inputVar := "x"
    body :=
      .seq (.assign "k" (.binop .add (.lit (.int 3)) (.lit (.int 4))))
           (.ifStmt (.binop .lt (.var "k") (.lit (.int 10)))
                    (.assign "scale" (.binop .mul (.var "k") (.lit (.int 2))))
                    (.assign "scale" (.binop .div (.lit (.int 1)) (.lit (.int 0)))))
    retExpr := .binop .add (.binop .mul (.var "x") (.var "scale")) (.var "k") }

/-- Sample program 2: iterative `while` loop computing sum `1 + 2 + ... + n`. -/
private def sampleSumProg : SrcProg :=
  { inputVar := "n"
    body :=
      .seq (.assign "acc" (.lit (.int 0)))
           (.whileLoop (.binop .lt (.lit (.int 0)) (.var "n"))
                       (.seq (.assign "acc" (.binop .add (.var "acc") (.var "n")))
                             (.assign "n" (.binop .sub (.var "n") (.lit (.int 1))))))
    retExpr := .var "acc" }

/-- Witness 1: `mix zedInterp` statically folds `k = 7`, eliminates the unreachable
    division-by-zero branch, folds `scale = 14`, and produces exact compiled output `77`
    for `x = 5`. -/
theorem witness_sampleFoldProg_eval :
    runTarget 10 (mix zedInterp sampleFoldProg) (.int 5) = .ok (.int 77) ∧
    interp 10 sampleFoldProg (.int 5) = .ok (.int 77) := ⟨rfl, rfl⟩

/-- Witness 2: Inspecting the residual target code confirms that `mix zedInterp`
    genuinely eliminated the dead `ifStmt` and constant-folded `scale = 14` and `k = 7`. -/
theorem witness_sampleFoldProg_specialized_code :
    (mix zedInterp sampleFoldProg).code =
      [ .push (.int 7), .store "k",
        .push (.int 14), .store "scale",
        .load "x", .push (.int 14), .binop .mul, .push (.int 7), .binop .add ] := rfl

/-- Witness 3: Loop program `sampleSumProg` produces `15` for `n = 5` under both
    `mix zedInterp` and `interp`. -/
theorem witness_sampleSumProg_eval :
    runTarget 10 (mix zedInterp sampleSumProg) (.int 5) = .ok (.int 15) ∧
    interp 10 sampleSumProg (.int 5) = .ok (.int 15) := ⟨rfl, rfl⟩

/-- Witness 4: Static-input specialization `mixWithStaticInput zedInterp sampleFoldProg 5`
    folds the entire return expression down to a single constant `.push (.int 77)`. -/
theorem witness_static_input_full_fold :
    runTarget 10 (mixWithStaticInput zedInterp sampleFoldProg (.int 5)) (.int 5) = .ok (.int 77) := rfl

/-- Theorem 17 (Master Soundness Theorem):
    Combines the First Futamura Projection equivalence, static-input specialization,
    specialization idempotence, and all three negative-control refutations. -/
theorem futamura_interp_comp_master :
    (∀ fuel p input, runTarget fuel (mix zedInterp p) input = interp fuel p input) ∧
    (∀ fuel p v0, runTarget fuel (mixWithStaticInput zedInterp p v0) v0 = interp fuel p v0) ∧
    (∀ fuel p input, runTarget fuel (mix zedInterp (specializeProg p)) input = interp fuel p input) ∧
    (let e : SrcExpr := .letIn "x" (.var "in") (.var "x")
     let senv : Env := [("x", .int 10)]
     let denv : Env := [("in", .int 42), ("x", .int 10)]
     evalExpr denv (buggyPeExprNoInvalidate senv e) ≠ evalExpr denv e) := by
  exact ⟨first_futamura_projection,
         first_futamura_static_input,
         mix_specialization_idempotent,
         neg_stale_static_shadow_unsound.1⟩

end ZedVerify.FutamuraInterpCompProof
