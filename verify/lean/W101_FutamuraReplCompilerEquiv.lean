/-!
# W101_FutamuraReplCompilerEquiv

Self-contained, stdlib-only Lean 4 formalization of a small expression language
with interpreter `eval`, binding-time partial evaluator `pe`, and stack-machine
compiler `compile` with executor `exec`.

Core kernel-checked theorems:
1. `exec_compile_eq_eval` / `exec_compile_fn_eq_eval`: `exec (compile p) = eval p`.
2. `eval_pe_eq_eval`: `eval (pe p env_static) env_dyn = eval p (env_static ++ env_dyn)`.
3. `futamura_first_projection`:
   `exec (compile (pe p env_static)) env_dyn = eval p (env_static ++ env_dyn)`.
4. `repl_closed_compile_equiv` and `pe_static_lit_residual`:
   REPL specialization equivalence and zero-lookup literal residual.
5. Three negative-control counterexample theorems verifying that unsound
   `x * 0 ↦ 0` folding, omitting `removeKey` on dynamic `let`-shadowing, and
   reversing `binop` compilation order all break equivalence.
-/

namespace W101.FutamuraReplCompilerEquiv

/-! ## 1. Environments and Lookup Lemmas -/

/-- Association-list environment mapping variable names to integer values. -/
abbrev Env := List (String × Int)

/-- Look up the innermost binding of variable `x` in `env`. -/
def lookup : Env → String → Option Int
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else lookup rest x

/-- Remove all bindings for `x` from `env` (preserves lexical shadowing when
    a dynamic `let` shadows a static binding). -/
def removeKey (x : String) : Env → Env
  | [] => []
  | (k, v) :: rest => if k == x then removeKey x rest else (k, v) :: removeKey x rest

theorem lookup_append (env₁ env₂ : Env) (x : String) :
    lookup (env₁ ++ env₂) x =
      match lookup env₁ x with
      | some v => some v
      | none => lookup env₂ x := by
  induction env₁ with
  | nil => rfl
  | cons kv rest ih =>
      rcases kv with ⟨k, v⟩
      simp only [List.cons_append, lookup]
      cases (k == x)
      · exact ih
      · rfl

theorem lookup_removeKey_self (env : Env) (x : String) :
    lookup (removeKey x env) x = none := by
  induction env with
  | nil => rfl
  | cons kv rest ih =>
      rcases kv with ⟨k, v⟩
      simp only [removeKey]
      cases h : (k == x)
      · simp [lookup, h, ih]
      · exact ih

theorem lookup_removeKey_ne (env : Env) (x y : String) (hxy : (x == y) = false) :
    lookup (removeKey x env) y = lookup env y := by
  induction env with
  | nil => rfl
  | cons kv rest ih =>
      rcases kv with ⟨k, v⟩
      simp only [removeKey]
      cases hkx : (k == x)
      · simp only [Bool.false_eq_true, ↓reduceIte, lookup]
        cases (k == y)
        · simp [ih]
        · rfl
      · have hkx_eq : k = x := beq_iff_eq.mp hkx
        subst hkx_eq
        simp [lookup, hxy, ih]

theorem lookup_removeKey_append_cons (env_s env_d : Env) (x : String) (v : Int) (y : String) :
    lookup (removeKey x env_s ++ (x, v) :: env_d) y =
      lookup ((x, v) :: (env_s ++ env_d)) y := by
  rw [lookup_append]
  cases hxy : (x == y)
  · rw [lookup_removeKey_ne env_s x y hxy]
    simp only [lookup, hxy, Bool.false_eq_true, ↓reduceIte]
    rw [lookup_append]
  · have hxy_eq : x = y := beq_iff_eq.mp hxy
    subst hxy_eq
    rw [lookup_removeKey_self]
    simp [lookup]

/-! ## 2. Source Expression Language and Interpreter (`eval`) -/

inductive UnOp where | neg | abs | lnot deriving DecidableEq, Repr
inductive BinOp where | add | sub | mul | div | mod | eq | lt deriving DecidableEq, Repr

inductive Expr where
  | lit (n : Int)
  | var (x : String)
  | unop (op : UnOp) (e : Expr)
  | binop (op : BinOp) (lhs rhs : Expr)
  | ifNz (cond thenBr elseBr : Expr)
  | letIn (x : String) (rhs body : Expr)
  deriving DecidableEq, Repr

def evalUnOp : UnOp → Int → Int
  | .neg, a => -a
  | .abs, a => if a < 0 then -a else a
  | .lnot, a => if a == 0 then 1 else 0

def evalBinOp : BinOp → Int → Int → Option Int
  | .add, a, b => some (a + b)
  | .sub, a, b => some (a - b)
  | .mul, a, b => some (a * b)
  | .div, a, b => if b == 0 then none else some (a / b)
  | .mod, a, b => if b == 0 then none else some (a % b)
  | .eq,  a, b => some (if a == b then 1 else 0)
  | .lt,  a, b => some (if a < b then 1 else 0)

/-- Fail-closed reference big-step interpreter (`none` on unbound variable or
    division/modulo by zero). -/
def eval : Expr → Env → Option Int
  | .lit n, _ => some n
  | .var x, env => lookup env x
  | .unop op e, env =>
      match eval e env with
      | some a => some (evalUnOp op a)
      | none => none
  | .binop op l r, env =>
      match eval l env with
      | some a =>
          match eval r env with
          | some b => evalBinOp op a b
          | none => none
      | none => none
  | .ifNz c t f, env =>
      match eval c env with
      | some v => if v == 0 then eval f env else eval t env
      | none => none
  | .letIn x rhs body, env =>
      match eval rhs env with
      | some v => eval body ((x, v) :: env)
      | none => none

/-- Extensional environment congruence for `eval`. -/
theorem eval_env_congr (e : Expr) :
    ∀ {env₁ env₂ : Env}, (∀ y, lookup env₁ y = lookup env₂ y) →
      eval e env₁ = eval e env₂ := by
  induction e with
  | lit n => intro _ _ _; rfl
  | var x => intro _ _ h; exact h x
  | unop op e ih => intro _ _ h; simp only [eval, ih h]
  | binop op l r ihl ihr => intro _ _ h; simp only [eval, ihl h, ihr h]
  | ifNz c t f ihc iht ihf => intro _ _ h; simp only [eval, ihc h, iht h, ihf h]
  | letIn x rhs body ihr ihb =>
      intro env₁ env₂ h
      simp only [eval, ihr h]
      cases eval rhs env₂ with
      | none => rfl
      | some v =>
          apply ihb; intro y; simp only [lookup]
          cases (x == y)
          · exact h y
          · rfl

/-! ## 3. Partial Evaluator (`pe`) and Staging Soundness -/

def mkUnOp (op : UnOp) : Expr → Expr
  | .lit a => .lit (evalUnOp op a)
  | e => .unop op e

def mkBinOp (op : BinOp) : Expr → Expr → Expr
  | .lit a, .lit b =>
      match evalBinOp op a b with
      | some v => .lit v
      | none => .binop op (.lit a) (.lit b)
  | l, r => .binop op l r

def mkIfNz : Expr → Expr → Expr → Expr
  | .lit v, t, f => if v == 0 then f else t
  | c, t, f => .ifNz c t f

theorem eval_mkUnOp (op : UnOp) (e : Expr) (env : Env) :
    eval (mkUnOp op e) env = eval (.unop op e) env := by
  cases e <;> rfl

theorem eval_mkBinOp (op : BinOp) (l r : Expr) (env : Env) :
    eval (mkBinOp op l r) env = eval (.binop op l r) env := by
  cases l <;> cases r <;> try rfl
  simp only [mkBinOp, eval]
  cases h : evalBinOp op _ _ <;> simp [eval, h]

theorem eval_mkIfNz (c t f : Expr) (env : Env) :
    eval (mkIfNz c t f) env = eval (.ifNz c t f) env := by
  cases c with
  | lit v => simp only [mkIfNz, eval]; cases (v == 0) <;> rfl
  | var _ | unop _ _ | binop _ _ _ | ifNz _ _ _ | letIn _ _ _ => rfl

/-- Binding-time partial evaluator specializing `Expr` with static environment `env_static`. -/
def pe : Expr → Env → Expr
  | .lit n, _ => .lit n
  | .var x, env_s =>
      match lookup env_s x with
      | some v => .lit v
      | none => .var x
  | .unop op e, env_s => mkUnOp op (pe e env_s)
  | .binop op l r, env_s => mkBinOp op (pe l env_s) (pe r env_s)
  | .ifNz c t f, env_s => mkIfNz (pe c env_s) (pe t env_s) (pe f env_s)
  | .letIn x rhs body, env_s =>
      match pe rhs env_s with
      | .lit v => pe body ((x, v) :: env_s)
      | rhs' => .letIn x rhs' (pe body (removeKey x env_s))

/-- Core Partial-Evaluation Soundness Theorem:
    `eval (pe p env_static) env_dyn = eval p (env_static ++ env_dyn)`. -/
theorem eval_pe_eq_eval (p : Expr) :
    ∀ (env_static env_dyn : Env),
      eval (pe p env_static) env_dyn = eval p (env_static ++ env_dyn) := by
  induction p with
  | lit n => intro _ _; rfl
  | var x =>
      intro env_s env_d
      simp only [pe, eval, lookup_append]
      cases lookup env_s x <;> rfl
  | unop op e ih =>
      intro env_s env_d; simp only [pe, eval_mkUnOp, eval, ih env_s env_d]
  | binop op l r ihl ihr =>
      intro env_s env_d; simp only [pe, eval_mkBinOp, eval, ihl env_s env_d, ihr env_s env_d]
  | ifNz c t f ihc iht ihf =>
      intro env_s env_d
      simp only [pe, eval_mkIfNz, eval, ihc env_s env_d, iht env_s env_d, ihf env_s env_d]
  | letIn x rhs body ihr ihb =>
      intro env_s env_d
      have hr := ihr env_s env_d
      simp only [pe]
      cases hpr : pe rhs env_s with
      | lit v =>
          rw [hpr] at hr; simp only [eval] at hr
          simp only [eval, ← hr]
          exact ihb ((x, v) :: env_s) env_d
      | var _ | unop _ _ | binop _ _ _ | ifNz _ _ _ | letIn _ _ _ =>
          rw [hpr] at hr
          have hstep :
              eval (.letIn x (pe rhs env_s) (pe body (removeKey x env_s))) env_d =
                match eval rhs (env_s ++ env_d) with
                | some v => eval (pe body (removeKey x env_s)) ((x, v) :: env_d)
                | none => none := by
            simp only [eval, hpr, hr]
          rw [hpr] at hstep; rw [hstep]; simp only [eval]
          cases eval rhs (env_s ++ env_d) with
          | none => rfl
          | some v =>
              dsimp only
              rw [ihb (removeKey x env_s) ((x, v) :: env_d)]
              exact eval_env_congr body (lookup_removeKey_append_cons env_s env_d x v)

/-! ## 4. Stack-Machine Bytecode, Compiler (`compile`), and Executor (`exec`) -/

inductive Instr where
  | push (n : Int)
  | load (x : String)
  | unop (op : UnOp)
  | binop (op : BinOp)
  | branch (thenCode elseCode : List Instr)
  | bindLocal (x : String)
  | unbindLocal
  deriving Repr

/-- Compile an `Expr` into a structured stack-machine instruction sequence. -/
def compile : Expr → List Instr
  | .lit n => [.push n]
  | .var x => [.load x]
  | .unop op e => compile e ++ [.unop op]
  | .binop op l r => compile l ++ compile r ++ [.binop op]
  | .ifNz c t f => compile c ++ [.branch (compile t) (compile f)]
  | .letIn x rhs body => compile rhs ++ [.bindLocal x] ++ compile body ++ [.unbindLocal]

-- Mutually recursive bytecode step and sequence execution.
mutual
  /-- Execute a single bytecode instruction. -/
  def execInstr : Instr → Env → List Int → Option (Env × List Int)
    | .push n, env, stk => some (env, n :: stk)
    | .load x, env, stk =>
        match lookup env x with
        | some v => some (env, v :: stk)
        | none => none
    | .unop op, env, stk =>
        match stk with
        | a :: stk' => some (env, evalUnOp op a :: stk')
        | [] => none
    | .binop op, env, stk =>
        match stk with
        | b :: a :: stk' =>
            match evalBinOp op a b with
            | some r => some (env, r :: stk')
            | none => none
        | _ => none
    | .branch tCode eCode, env, stk =>
        match stk with
        | c :: stk' => if c == 0 then execCode eCode env stk' else execCode tCode env stk'
        | [] => none
    | .bindLocal x, env, stk =>
        match stk with
        | v :: stk' => some ((x, v) :: env, stk')
        | [] => none
    | .unbindLocal, env, stk =>
        match env with
        | _ :: env' => some (env', stk)
        | [] => none

  /-- Execute a sequence of bytecode instructions. -/
  def execCode : List Instr → Env → List Int → Option (Env × List Int)
    | [], env, stk => some (env, stk)
    | i :: rest, env, stk =>
        match execInstr i env stk with
        | some (env', stk') => execCode rest env' stk'
        | none => none
end

/-- Top-level native/bytecode executor starting from an empty operand stack. -/
def exec (code : List Instr) (env : Env) : Option Int :=
  match execCode code env [] with
  | some (_, [v]) => some v
  | _ => none

/-- Sequential composition law for `execCode`. -/
theorem execCode_append (c₁ c₂ : List Instr) :
    ∀ (env : Env) (stk : List Int),
      execCode (c₁ ++ c₂) env stk =
        match execCode c₁ env stk with
        | some (env', stk') => execCode c₂ env' stk'
        | none => none := by
  induction c₁ with
  | nil => intro _ _; rfl
  | cons i rest ih =>
      intro env stk
      simp only [List.cons_append, execCode]
      cases execInstr i env stk with
      | none => rfl
      | some st => exact ih st.1 st.2

/-- Generalized stack-machine compiler correctness invariant: executing
    `compile p` preserves `env` and pushes `eval p env` onto `stk`. -/
theorem execCode_compile (p : Expr) :
    ∀ (env : Env) (stk : List Int),
      execCode (compile p) env stk =
        match eval p env with
        | some v => some (env, v :: stk)
        | none => none := by
  induction p with
  | lit n => intro _ _; rfl
  | var x =>
      intro env stk; simp only [compile, execCode, execInstr, eval]
      cases lookup env x <;> rfl
  | unop op e ih =>
      intro env stk; simp only [compile, execCode_append, ih, eval]
      cases eval e env <;> rfl
  | binop op l r ihl ihr =>
      intro env stk; simp only [compile, execCode_append, ihl, eval]
      cases eval l env with
      | none => rfl
      | some a =>
          simp only [ihr]
          cases eval r env with
          | none => rfl
          | some b =>
              simp only [execCode, execInstr]
              cases evalBinOp op a b <;> rfl
  | ifNz c t f ihc iht ihf =>
      intro env stk; simp only [compile, execCode_append, ihc, eval]
      cases eval c env with
      | none => rfl
      | some v =>
          simp only [execCode, execInstr]
          cases (v == 0)
          · simp only [iht]; cases eval t env <;> rfl
          · simp only [ihf]; cases eval f env <;> rfl
  | letIn x rhs body ihr ihb =>
      intro env stk; simp only [compile, execCode_append, ihr, eval]
      cases eval rhs env with
      | none => rfl
      | some v =>
          simp only [execCode, execInstr]
          rw [ihb ((x, v) :: env) stk]
          cases eval body ((x, v) :: env) <;> rfl

/-- Pointwise Compiler Equivalence: `exec (compile p) env = eval p env`. -/
theorem exec_compile_eq_eval (p : Expr) (env : Env) :
    exec (compile p) env = eval p env := by
  simp only [exec, execCode_compile]
  cases eval p env <;> rfl

/-- Extensional Compiler Equivalence: `exec (compile p) = eval p`. -/
theorem exec_compile_fn_eq_eval (p : Expr) :
    exec (compile p) = eval p := by
  funext env
  exact exec_compile_eq_eval p env

/-! ## 5. First Futamura Projection & REPL Equivalence Corollaries -/

/-- First Futamura Projection: compiling the specialized residual `pe p env_static`
    matches interpreting `p` over `env_static ++ env_dyn`. -/
theorem futamura_first_projection (p : Expr) (env_static env_dyn : Env) :
    exec (compile (pe p env_static)) env_dyn = eval p (env_static ++ env_dyn) := by
  rw [exec_compile_eq_eval, eval_pe_eq_eval]

/-- REPL Session Equivalence: when all bindings live in the REPL environment
    (`env_dyn = []`), executing the compiled specialized residual equals direct
    REPL evaluation. -/
theorem repl_closed_compile_equiv (p : Expr) (env_repl : Env) :
    exec (compile (pe p env_repl)) [] = eval p env_repl := by
  rw [futamura_first_projection, List.append_nil]

/-- Zero-Lookup Residual: whenever `pe` folds `p` to a literal `v`, the
    compiled residual is a single `[Instr.push v]`. -/
theorem pe_static_lit_residual (p : Expr) (env_static : Env) (v : Int)
    (h : pe p env_static = .lit v) :
    compile (pe p env_static) = [.push v] := by
  rw [h]; rfl

/-! ## 6. Negative-Control Counterexample Theorems -/

/-- Negative Control 1: Unsound `x * 0 ↦ 0` folding breaks staging soundness
    when `x` is unbound or traps. -/
def buggyPeMulZero : Expr → Env → Expr
  | .binop .mul _ (.lit 0), _ => .lit 0
  | e, env_s => pe e env_s

theorem neg_ctrl_buggy_mul_zero_unsound :
    ∃ (p : Expr) (env_s env_d : Env),
      eval (buggyPeMulZero p env_s) env_d ≠ eval p (env_s ++ env_d) := by
  refine ⟨.binop .mul (.var "x") (.lit 0), [], [], ?_⟩; decide

/-- Negative Control 2: Omitting `removeKey` on dynamic `let` breaks staging
    soundness when `let` shadows a static binding. -/
def buggyPeLetShadow : Expr → Env → Expr
  | .letIn x rhs body, env_s =>
      match pe rhs env_s with
      | .lit v => pe body ((x, v) :: env_s)
      | rhs' => .letIn x rhs' (pe body env_s)
  | e, env_s => pe e env_s

theorem neg_ctrl_buggy_let_shadow_unsound :
    ∃ (p : Expr) (env_s env_d : Env),
      eval (buggyPeLetShadow p env_s) env_d ≠ eval p (env_s ++ env_d) := by
  refine ⟨.letIn "x" (.var "y") (.var "x"), [("x", 10)], [("y", 42)], ?_⟩; decide

/-- Negative Control 3: Reversing `binop` operand compilation order breaks
    `exec (compile p) = eval p` for non-commutative `sub`. -/
def buggyCompileSwap : Expr → List Instr
  | .binop op l r => compile r ++ compile l ++ [.binop op]
  | e => compile e

theorem neg_ctrl_buggy_compile_swap_unsound :
    ∃ (p : Expr) (env : Env),
      exec (buggyCompileSwap p) env ≠ eval p env := by
  refine ⟨.binop .sub (.lit 10) (.lit 3), [], ?_⟩; decide

end W101.FutamuraReplCompilerEquiv
