/-
  Wave 89 — Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Futamura First Projection Equivalence Soundness Between Zed Interpreter/REPL
  Evaluation and Compiled Native Execution (`eval(p, x) = run(compile(p), x)`)
  for Expressions, `><` Reductions, and Loops.

  Module: `verify/lean/FutamuraFirstProjectionInterpCompilerEqSound.lean`
  Repository: `ZedPL/zedc`

  Standalone, pure-`Init` (zero Mathlib imports), zero-trust
  (`lean --trust=0 -DwarningAsError=true`) formal proof suite with ZERO `sorry`,
  ZERO `admit`, ZERO `axiom`, ZERO `unsafe`, ZERO `implemented_by`, ZERO `partial`,
  and ZERO `native_decide`.

  Contents:
    1. Core Values, Explicit Fail-Closed Error Semantics, Environments, and Operators
       (including Zed's `><` reduction operators `+`, `*`, `min`, `max`, and
       non-associative `-`).
    2. Algebraic & Structural Laws for Zed `><` Reductions (left-fold append,
       monoid splits for `>< +` and `>< *`, semigroup associativity for `>< min`
       and `>< max`).
    3. Zed Source Language (`Expr`, `Stmt`, `Program`):
       - Expressions: literals, variables, unary/binary ops, short-circuit `ite`,
         lexical `let` with shadowing, array literals, bounds-checked array indexing,
         unseeded `arr >< op` reductions, and seeded `arr >< (init, op)` reductions.
       - Statements: `skip`, `assign`, `seq`, `ifStmt`, fuel-metered `whileLoop`,
         and counted `forRange` loops (evaluating bounds once up front).
    4. Structurally Recursive Reference Zed Interpreter (`evalExpr`, `evalStmt`, `eval`)
       and Incremental REPL Session Evaluator (`ReplState`, `replStep`, `replEval`).
    5. Compiled Native Stack-Machine Target (`Instr`, `NativeProg`), Compiler
       (`compileExpr`, `compileStmt`, `compile`), and Structurally Recursive Native
       Execution Engine (`execCode`, `execInstr`, `run`).
    6. Core Equivalence Proofs:
       - `execCode_append`: bytecode stream composition
       - `execCode_compileExpr_sound`: exact stack-discipline expression & `><` soundness
       - `execCode_compileStmt_sound`: exact statement, `while`, and `forRange` soundness
       - `futamura_first_projection_eq`: `eval fuel p x = run fuel (compile p) x`
       - `repl_eq_compiled_native`: `replEval fuel p x = run fuel (compile p) x`
    7. Static Partial Evaluation Pre-Pass (`peExpr`) & Specialization-Compilation
       Equivalence (`futamura_pe_compile_eq`).
    8. Six Concrete Negative-Control Refutation Theorems (`¬ ...`) proving that
       eager `ite`, right-folded `>< -`, default-zero empty `><`, un-restored `let`
       shadowing, re-evaluated `for` bounds, and mismatched `while` fuel all break
       interpreter/compiler equivalence.
    9. Eight Executable `rfl` / `decide` Witnesses and Master Soundness Theorem
       with `#print axioms`.
-/

namespace ZedVerify.FutamuraFirstProjectionInterpCompilerEqSound

-- ============================================================================
-- Section 1: Identifiers, Errors, Values, Environments, and Operators
-- ============================================================================

abbrev Var := Nat

/-- Explicit fail-closed runtime errors shared by interpreter, REPL, and native VM. -/
inductive Err where
  | divByZero
  | typeErr
  | unboundVar
  | emptyReduce
  | oob
  | outOfFuel
  deriving DecidableEq, Repr

/-- Runtime values in the Zed core fragment. -/
inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | arr (xs : List Int)
  deriving DecidableEq, Repr

/-- Result of evaluating an expression or running a program. -/
inductive EvalRes where
  | ok (v : Val)
  | err (e : Err)
  deriving DecidableEq, Repr

/-- Association-list environment mapping variables to values (head shadows tail). -/
abbrev Env := List (Var × Val)

/-- Result of executing a statement. -/
inductive StmtRes where
  | ok (env : Env)
  | err (e : Err)
  deriving DecidableEq, Repr

/-- Lookup the innermost binding of `x` in `env`. -/
def envLookup (env : Env) (x : Var) : Option Val :=
  match env with
  | [] => none
  | (k, v) :: rest => if k == x then some v else envLookup rest x

/-- Bind `x` to `v` in `env` (prepends shadow entry). -/
def envSet (env : Env) (x : Var) (v : Val) : Env :=
  (x, v) :: env

/-- Push a lexical shadow binding for `x`. -/
def envPush (env : Env) (x : Var) (v : Val) : Env :=
  (x, v) :: env

theorem envLookup_envSet_same (env : Env) (x : Var) (v : Val) :
    envLookup (envSet env x v) x = some v := by
  simp [envSet, envLookup]

theorem envLookup_envSet_other (env : Env) (x y : Var) (v : Val) (hne : y ≠ x) :
    envLookup (envSet env x v) y = envLookup env y := by
  simp [envSet, envLookup, Ne.symm hne]

theorem envLookup_append_left (σ δ : Env) (x : Var) (v : Val)
    (h : envLookup σ x = some v) :
    envLookup (σ ++ δ) x = some v := by
  induction σ with
  | nil => simp [envLookup] at h
  | cons hd tl ih =>
      rcases hd with ⟨k, val⟩
      simp only [List.cons_append, envLookup] at h ⊢
      by_cases hkx : (k == x) = true
      · simp [hkx] at h ⊢; exact h
      · simp [hkx] at h ⊢; exact ih h

theorem envLookup_append_none (σ δ : Env) (x : Var)
    (h : envLookup σ x = none) :
    envLookup (σ ++ δ) x = envLookup δ x := by
  induction σ with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, val⟩
      simp only [List.cons_append, envLookup] at h ⊢
      by_cases hkx : (k == x) = true
      · simp [hkx] at h
      · simp [hkx] at h ⊢; exact ih h

/-- Unary operators. -/
inductive UnOp where
  | neg
  | not_
  | arrLen
  deriving DecidableEq, Repr

/-- Binary operators. -/
inductive BinOp where
  | add
  | sub
  | mul
  | div
  | mod_
  | eq
  | lt
  | le
  | and_
  | or_
  deriving DecidableEq, Repr

/-- Zed `><` reduction operators (including non-associative `rSub`). -/
inductive ReduceOp where
  | rAdd
  | rMul
  | rMin
  | rMax
  | rSub
  deriving DecidableEq, Repr

/-- Evaluate a unary operator. -/
def evalUnOp (op : UnOp) (v : Val) : EvalRes :=
  match op, v with
  | .neg, .int n => .ok (.int (-n))
  | .not_, .bool b => .ok (.bool (!b))
  | .arrLen, .arr xs => .ok (.int (Int.ofNat xs.length))
  | _, _ => .err .typeErr

/-- Evaluate a binary operator with fail-closed division/modulo by zero. -/
def evalBinOp (op : BinOp) (v1 v2 : Val) : EvalRes :=
  match op, v1, v2 with
  | .add, .int a, .int b => .ok (.int (a + b))
  | .sub, .int a, .int b => .ok (.int (a - b))
  | .mul, .int a, .int b => .ok (.int (a * b))
  | .div, .int a, .int b => if b == 0 then .err .divByZero else .ok (.int (a / b))
  | .mod_, .int a, .int b => if b == 0 then .err .divByZero else .ok (.int (a % b))
  | .eq, .int a, .int b => .ok (.bool (a == b))
  | .eq, .bool a, .bool b => .ok (.bool (a == b))
  | .lt, .int a, .int b => .ok (.bool (decide (a < b)))
  | .le, .int a, .int b => .ok (.bool (decide (a ≤ b)))
  | .and_, .bool a, .bool b => .ok (.bool (a && b))
  | .or_, .bool a, .bool b => .ok (.bool (a || b))
  | _, _, _ => .err .typeErr

/-- Single step of a Zed `><` reduction on integer accumulators. -/
def evalReduceStep (op : ReduceOp) (acc x : Int) : Int :=
  match op with
  | .rAdd => acc + x
  | .rMul => acc * x
  | .rMin => if acc ≤ x then acc else x
  | .rMax => if acc ≥ x then acc else x
  | .rSub => acc - x

/-- Canonical left-to-right fold for Zed `><` reductions. -/
def foldReduce (op : ReduceOp) (acc : Int) : List Int → Int
  | [] => acc
  | x :: xs => foldReduce op (evalReduceStep op acc x) xs

/-- Safe bounds-checked integer list indexing. -/
def listGetInt (xs : List Int) (idx : Int) : EvalRes :=
  if idx < 0 then
    .err .oob
  else
    match xs[idx.toNat]? with
    | some n => .ok (.int n)
    | none => .err .oob

/-- Convert a list of runtime values into a list of integers, failing on non-integers. -/
def valsToInts : List Val → Option (List Int)
  | [] => some []
  | .int n :: rest =>
      match valsToInts rest with
      | some ns => some (n :: ns)
      | none => none
  | _ :: _ => none

-- ============================================================================
-- Section 2: Algebraic & Structural Laws for Zed `><` Reductions
-- ============================================================================

theorem foldReduce_nil (op : ReduceOp) (acc : Int) :
    foldReduce op acc [] = acc := rfl

theorem foldReduce_cons (op : ReduceOp) (acc x : Int) (xs : List Int) :
    foldReduce op acc (x :: xs) = foldReduce op (evalReduceStep op acc x) xs := rfl

theorem foldReduce_append (op : ReduceOp) (acc : Int) (xs ys : List Int) :
    foldReduce op acc (xs ++ ys) = foldReduce op (foldReduce op acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.cons_append, foldReduce]
      exact ih (evalReduceStep op acc x)

theorem foldReduce_rAdd_shift (a b : Int) (xs : List Int) :
    foldReduce .rAdd (a + b) xs = a + foldReduce .rAdd b xs := by
  induction xs generalizing b with
  | nil => rfl
  | cons x rest ih =>
      simp only [foldReduce, evalReduceStep]
      rw [Int.add_assoc]
      exact ih (b + x)

theorem foldReduce_rAdd_split (init : Int) (xs ys : List Int) :
    foldReduce .rAdd init (xs ++ ys) =
      foldReduce .rAdd init xs + foldReduce .rAdd 0 ys := by
  rw [foldReduce_append]
  have h := foldReduce_rAdd_shift (foldReduce .rAdd init xs) 0 ys
  simpa [Int.add_zero] using h

theorem foldReduce_rMul_scale (a b : Int) (xs : List Int) :
    foldReduce .rMul (a * b) xs = a * foldReduce .rMul b xs := by
  induction xs generalizing b with
  | nil => rfl
  | cons x rest ih =>
      simp only [foldReduce, evalReduceStep]
      rw [Int.mul_assoc]
      exact ih (b * x)

theorem foldReduce_rMul_split (init : Int) (xs ys : List Int) :
    foldReduce .rMul init (xs ++ ys) =
      foldReduce .rMul init xs * foldReduce .rMul 1 ys := by
  rw [foldReduce_append]
  have h := foldReduce_rMul_scale (foldReduce .rMul init xs) 1 ys
  simpa [Int.mul_one] using h

theorem evalReduceStep_rMin_assoc (a b c : Int) :
    evalReduceStep .rMin (evalReduceStep .rMin a b) c =
      evalReduceStep .rMin a (evalReduceStep .rMin b c) := by
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c <;>
    simp [evalReduceStep, h1, h2, h3] <;> omega

theorem evalReduceStep_rMax_assoc (a b c : Int) :
    evalReduceStep .rMax (evalReduceStep .rMax a b) c =
      evalReduceStep .rMax a (evalReduceStep .rMax b c) := by
  by_cases h1 : a ≥ b <;> by_cases h2 : b ≥ c <;> by_cases h3 : a ≥ c <;>
    simp [evalReduceStep, h1, h2, h3] <;> omega

theorem foldReduce_rMin_assoc_shift (a b : Int) (xs : List Int) :
    foldReduce .rMin (evalReduceStep .rMin a b) xs =
      evalReduceStep .rMin a (foldReduce .rMin b xs) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x rest ih =>
      simp only [foldReduce]
      rw [evalReduceStep_rMin_assoc]
      exact ih (evalReduceStep .rMin b x)

theorem foldReduce_rMax_assoc_shift (a b : Int) (xs : List Int) :
    foldReduce .rMax (evalReduceStep .rMax a b) xs =
      evalReduceStep .rMax a (foldReduce .rMax b xs) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x rest ih =>
      simp only [foldReduce]
      rw [evalReduceStep_rMax_assoc]
      exact ih (evalReduceStep .rMax b x)

-- ============================================================================
-- Section 3: Zed Source Language (Expressions, `><` Reductions, Statements, Loops)
-- ============================================================================

/-- Core Zed expressions including `><` reductions, arrays, short-circuit `ite`, and `let`. -/
inductive Expr where
  | lit (v : Val)
  | var (x : Var)
  | un (op : UnOp) (e : Expr)
  | bin (op : BinOp) (lhs rhs : Expr)
  | ite (cond thn els : Expr)
  | letIn (x : Var) (rhs body : Expr)
  | arrLit (elems : List Expr)
  | arrGet (arrExpr idxExpr : Expr)
  | reduce (op : ReduceOp) (arrExpr : Expr)
  | reduceInit (op : ReduceOp) (initExpr arrExpr : Expr)

/-- Core Zed imperative statements including `while` and counted `forRange` loops. -/
inductive Stmt where
  | skip
  | assign (x : Var) (e : Expr)
  | seq (s1 s2 : Stmt)
  | ifStmt (cond : Expr) (thn els : Stmt)
  | whileLoop (cond : Expr) (body : Stmt)
  | forRange (idxVar : Var) (loExpr hiExpr : Expr) (body : Stmt)

/-- A closed Zed program taking a single input `x` bound to `inputVar`. -/
structure Program where
  inputVar : Var
  body : Stmt
  retExpr : Expr

-- ============================================================================
-- Section 4: Reference Zed Interpreter & Incremental REPL Evaluator
-- ============================================================================

/-- Result of evaluating a list of expressions left-to-right. -/
inductive ValListRes where
  | ok (vs : List Val)
  | err (e : Err)
  deriving DecidableEq, Repr

mutual
/-- Reference interpreter evaluation of a Zed expression. -/
def evalExpr (env : Env) : Expr → EvalRes
  | .lit v => .ok v
  | .var x =>
      match envLookup env x with
      | some v => .ok v
      | none => .err .unboundVar
  | .un op e =>
      match evalExpr env e with
      | .ok v => evalUnOp op v
      | .err err => .err err
  | .bin op lhs rhs =>
      match evalExpr env lhs with
      | .err err => .err err
      | .ok v1 =>
          match evalExpr env rhs with
          | .err err => .err err
          | .ok v2 => evalBinOp op v1 v2
  | .ite cond thn els =>
      match evalExpr env cond with
      | .ok (.bool true) => evalExpr env thn
      | .ok (.bool false) => evalExpr env els
      | .ok _ => .err .typeErr
      | .err err => .err err
  | .letIn x rhs body =>
      match evalExpr env rhs with
      | .err err => .err err
      | .ok v => evalExpr (envPush env x v) body
  | .arrLit elems =>
      match evalValList env elems with
      | .err err => .err err
      | .ok vs =>
          match valsToInts vs with
          | some xs => .ok (.arr xs)
          | none => .err .typeErr
  | .arrGet arrExpr idxExpr =>
      match evalExpr env arrExpr with
      | .err err => .err err
      | .ok vArr =>
          match evalExpr env idxExpr with
          | .err err => .err err
          | .ok vIdx =>
              match vArr, vIdx with
              | .arr xs, .int idx => listGetInt xs idx
              | _, _ => .err .typeErr
  | .reduce op arrExpr =>
      match evalExpr env arrExpr with
      | .err err => .err err
      | .ok (.arr []) => .err .emptyReduce
      | .ok (.arr (a :: rest)) => .ok (.int (foldReduce op a rest))
      | .ok _ => .err .typeErr
  | .reduceInit op initExpr arrExpr =>
      match evalExpr env initExpr with
      | .err err => .err err
      | .ok vInit =>
          match evalExpr env arrExpr with
          | .err err => .err err
          | .ok vArr =>
              match vInit, vArr with
              | .int acc, .arr xs => .ok (.int (foldReduce op acc xs))
              | _, _ => .err .typeErr

/-- Evaluate a list of expressions left-to-right into runtime values. -/
def evalValList (env : Env) : List Expr → ValListRes
  | [] => .ok []
  | e :: rest =>
      match evalExpr env e with
      | .err err => .err err
      | .ok v =>
          match evalValList env rest with
          | .err err => .err err
          | .ok vs => .ok (v :: vs)
end

/-- Counted loop helper for `forRange` (structurally recursive on remaining `steps`). -/
def evalForSteps (runBody : Env → StmtRes) (idxVar : Var) :
    Nat → Int → Env → StmtRes
  | 0, _, env => .ok env
  | n + 1, cur, env =>
      match runBody (envSet env idxVar (.int cur)) with
      | .err err => .err err
      | .ok env' => evalForSteps runBody idxVar n (cur + 1) env'

/-- Structurally recursive statement evaluator parameterized by a `while` handler. -/
def evalStmtWith (evalWhile : Env → Expr → Stmt → StmtRes) (env : Env) : Stmt → StmtRes
  | .skip => .ok env
  | .assign x e =>
      match evalExpr env e with
      | .err err => .err err
      | .ok v => .ok (envSet env x v)
  | .seq s1 s2 =>
      match evalStmtWith evalWhile env s1 with
      | .err err => .err err
      | .ok env1 => evalStmtWith evalWhile env1 s2
  | .ifStmt cond thn els =>
      match evalExpr env cond with
      | .ok (.bool true) => evalStmtWith evalWhile env thn
      | .ok (.bool false) => evalStmtWith evalWhile env els
      | .ok _ => .err .typeErr
      | .err err => .err err
  | .whileLoop cond body => evalWhile env cond body
  | .forRange idxVar loExpr hiExpr body =>
      match evalExpr env loExpr with
      | .err err => .err err
      | .ok vLo =>
          match evalExpr env hiExpr with
          | .err err => .err err
          | .ok vHi =>
              match vLo, vHi with
              | .int lo, .int hi =>
                  evalForSteps (fun e => evalStmtWith evalWhile e body) idxVar (hi - lo).toNat lo env
              | _, _ => .err .typeErr

/-- Structurally recursive reference interpreter execution of a Zed statement with
    fuel-metered `while` loops (fully kernel-reducible for `rfl` / `decide`). -/
def evalStmt : Nat → Env → Stmt → StmtRes
  | 0, env, s => evalStmtWith (fun _ _ _ => .err .outOfFuel) env s
  | k + 1, env, s =>
      evalStmtWith
        (fun e cond body =>
          match evalExpr e cond with
          | .ok (.bool false) => .ok e
          | .ok (.bool true) =>
              match evalStmt k e body with
              | .err err => .err err
              | .ok env1 => evalStmt k env1 (.whileLoop cond body)
          | .ok _ => .err .typeErr
          | .err err => .err err)
        env s

/-- Reference Zed interpreter `eval(p, x)`. -/
def eval (fuel : Nat) (p : Program) (x : Val) : EvalRes :=
  let initEnv := envSet [] p.inputVar x
  match evalStmt fuel initEnv p.body with
  | .err err => .err err
  | .ok finalEnv => evalExpr finalEnv p.retExpr

/-- Incremental REPL session state holding the current lexical environment and revision. -/
structure ReplState where
  env : Env
  revision : Nat
  deriving DecidableEq, Repr

/-- Initialize a REPL session with a single binding. -/
def ReplState.initWith (x : Var) (v : Val) : ReplState :=
  { env := envSet [] x v, revision := 0 }

/-- Execute a statement inside a REPL session (atomic rollback on error). -/
def replStep (fuel : Nat) (st : ReplState) (s : Stmt) : ReplState × Option Err :=
  match evalStmt fuel st.env s with
  | .ok env' => ({ env := env', revision := st.revision + 1 }, none)
  | .err err => (st, some err)

/-- Evaluate a program via the Zed REPL session interface. -/
def replEval (fuel : Nat) (p : Program) (x : Val) : EvalRes :=
  let st0 := ReplState.initWith p.inputVar x
  let (st1, mErr) := replStep fuel st0 p.body
  match mErr with
  | some err => .err err
  | none => evalExpr st1.env p.retExpr

theorem replStep_error_preserves_state (fuel : Nat) (st : ReplState) (s : Stmt) (err : Err)
    (h : evalStmt fuel st.env s = .err err) :
    replStep fuel st s = (st, some err) := by
  simp [replStep, h]

theorem replStep_ok_advances_revision (fuel : Nat) (st : ReplState) (s : Stmt) (env' : Env)
    (h : evalStmt fuel st.env s = .ok env') :
    (replStep fuel st s).1.revision = st.revision + 1 := by
  simp [replStep, h]

theorem replEval_eq_eval (fuel : Nat) (p : Program) (x : Val) :
    replEval fuel p x = eval fuel p x := by
  simp only [replEval, replStep, ReplState.initWith, eval]
  cases evalStmt fuel (envSet [] p.inputVar x) p.body <;> rfl

-- ============================================================================
-- Section 5: Compiled Native Stack-Machine Target, Compiler, and Execution
-- ============================================================================

/-- Structured native stack-machine bytecode instructions (Wasm / Zed ZIR style). -/
inductive Instr where
  | nop
  | push (v : Val)
  | load (x : Var)
  | store (x : Var)
  | unOp (op : UnOp)
  | binOp (op : BinOp)
  | mkArr (n : Nat)
  | arrGet
  | reduceLoop (op : ReduceOp)
  | reduceInitLoop (op : ReduceOp)
  | branch (thn els : List Instr)
  | letScope (x : Var) (body : List Instr)
  | whileBlock (condCode bodyCode : List Instr)
  | forBlock (idxVar : Var) (bodyCode : List Instr)

/-- Compiled native program artifact produced by the First Futamura Projection. -/
structure NativeProg where
  inputVar : Var
  code : List Instr

abbrev Stack := List Val

/-- Native machine execution outcome. -/
inductive MachRes where
  | ok (env : Env) (stk : Stack)
  | err (e : Err)
  deriving DecidableEq, Repr

/-- Pop `n` values from the top of the stack in original evaluation order. -/
def popVals : Nat → Stack → Option (List Val × Stack)
  | 0, stk => some ([], stk)
  | n + 1, v :: rest =>
      match popVals n rest with
      | some (vs, stk') => some (vs ++ [v], stk')
      | none => none
  | _ + 1, [] => none

theorem popVals_add (m n : Nat) (stk : Stack) (vs1 vs2 : List Val) (stk1 stk2 : Stack)
    (h1 : popVals m stk = some (vs1, stk1))
    (h2 : popVals n stk1 = some (vs2, stk2)) :
    popVals (m + n) stk = some (vs2 ++ vs1, stk2) := by
  induction m generalizing stk vs1 with
  | zero =>
      simp [popVals] at h1
      rcases h1 with ⟨rfl, rfl⟩
      simpa [Nat.zero_add] using h2
  | succ k ih =>
      cases stk with
      | nil => simp [popVals] at h1
      | cons v rest =>
          simp only [popVals] at h1
          cases hp : popVals k rest with
          | none => simp [hp] at h1
          | some pair =>
              rcases pair with ⟨vs1', stk1'⟩
              simp [hp] at h1
              rcases h1 with ⟨rfl, rfl⟩
              have hRec := ih rest vs1' hp
              rw [Nat.succ_add]
              simp only [popVals, hRec, List.append_assoc]

theorem popVals_reverse_append (vs : List Val) (stk : Stack) :
    popVals vs.length (vs.reverse ++ stk) = some (vs, stk) := by
  induction vs generalizing stk with
  | nil => rfl
  | cons v rest ih =>
      simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      have h1 : popVals rest.length (rest.reverse ++ (v :: stk)) = some (rest, v :: stk) :=
        ih (v :: stk)
      have h2 : popVals 1 (v :: stk) = some ([v], stk) := rfl
      have hAdd := popVals_add rest.length 1 (rest.reverse ++ (v :: stk)) rest [v] (v :: stk) stk h1 h2
      simpa using hAdd

/-- Native counted-loop driver for `forBlock` (structurally recursive on `steps`). -/
def execForSteps (runBody : Env → Stack → MachRes) (idxVar : Var) :
    Nat → Int → Env → Stack → MachRes
  | 0, _, env, stk => .ok env stk
  | n + 1, cur, env, stk =>
      match runBody (envSet env idxVar (.int cur)) stk with
      | .err err => .err err
      | .ok env' stk' => execForSteps runBody idxVar n (cur + 1) env' stk'

-- Structurally recursive native bytecode execution parameterized by a `whileBlock` handler.
mutual
def execCodeWith (execWhile : Env → Stack → List Instr → List Instr → MachRes)
    (env : Env) (stk : Stack) : List Instr → MachRes
  | [] => .ok env stk
  | ins :: rest =>
      match execInstrWith execWhile env stk ins with
      | .err err => .err err
      | .ok env1 stk1 => execCodeWith execWhile env1 stk1 rest

def execInstrWith (execWhile : Env → Stack → List Instr → List Instr → MachRes)
    (env : Env) (stk : Stack) : Instr → MachRes
  | .nop => .ok env stk
  | .push v => .ok env (v :: stk)
  | .load x =>
      match envLookup env x with
      | some v => .ok env (v :: stk)
      | none => .err .unboundVar
  | .store x =>
      match stk with
      | v :: stk' => .ok (envSet env x v) stk'
      | [] => .err .typeErr
  | .unOp op =>
      match stk with
      | v :: stk' =>
          match evalUnOp op v with
          | .ok r => .ok env (r :: stk')
          | .err err => .err err
      | [] => .err .typeErr
  | .binOp op =>
      match stk with
      | v2 :: v1 :: stk' =>
          match evalBinOp op v1 v2 with
          | .ok r => .ok env (r :: stk')
          | .err err => .err err
      | _ => .err .typeErr
  | .mkArr n =>
      match popVals n stk with
      | some (vs, stk') =>
          match valsToInts vs with
          | some xs => .ok env (.arr xs :: stk')
          | none => .err .typeErr
      | none => .err .typeErr
  | .arrGet =>
      match stk with
      | vIdx :: vArr :: stk' =>
          match vArr, vIdx with
          | .arr xs, .int idx =>
              match listGetInt xs idx with
              | .ok r => .ok env (r :: stk')
              | .err err => .err err
          | _, _ => .err .typeErr
      | _ => .err .typeErr
  | .reduceLoop op =>
      match stk with
      | .arr [] :: _ => .err .emptyReduce
      | .arr (a :: rest) :: stk' => .ok env (.int (foldReduce op a rest) :: stk')
      | _ => .err .typeErr
  | .reduceInitLoop op =>
      match stk with
      | vArr :: vInit :: stk' =>
          match vInit, vArr with
          | .int acc, .arr xs => .ok env (.int (foldReduce op acc xs) :: stk')
          | _, _ => .err .typeErr
      | _ => .err .typeErr
  | .branch thn els =>
      match stk with
      | .bool true :: stk' => execCodeWith execWhile env stk' thn
      | .bool false :: stk' => execCodeWith execWhile env stk' els
      | _ => .err .typeErr
  | .letScope x body =>
      match stk with
      | v :: stk' =>
          match execCodeWith execWhile (envPush env x v) stk' body with
          | .err err => .err err
          | .ok _ stk'' => .ok env stk''
      | [] => .err .typeErr
  | .whileBlock condCode bodyCode => execWhile env stk condCode bodyCode
  | .forBlock idxVar bodyCode =>
      match stk with
      | vHi :: vLo :: stk' =>
          match vLo, vHi with
          | .int lo, .int hi =>
              execForSteps (fun e s => execCodeWith execWhile e s bodyCode) idxVar (hi - lo).toNat lo env stk'
          | _, _ => .err .typeErr
      | _ => .err .typeErr
end

/-- Structurally recursive native bytecode execution with fuel-metered `whileBlock`
    (fully kernel-reducible for `rfl` / `decide`). -/
def execCode : Nat → Env → Stack → List Instr → MachRes
  | 0, env, stk, code => execCodeWith (fun _ _ _ _ => .err .outOfFuel) env stk code
  | k + 1, env, stk, code =>
      execCodeWith
        (fun e s condCode bodyCode =>
          match execCode k e s condCode with
          | .err err => .err err
          | .ok envC (.bool false :: stkC) => .ok envC stkC
          | .ok envC (.bool true :: stkC) =>
              match execCode k envC stkC bodyCode with
              | .err err => .err err
              | .ok envB stkB => execCode k envB stkB [.whileBlock condCode bodyCode]
          | .ok _ _ => .err .typeErr)
        env stk code

/-- Execute a compiled `NativeProg` on input `x` with fuel `fuel`. -/
def run (fuel : Nat) (np : NativeProg) (x : Val) : EvalRes :=
  let initEnv := envSet [] np.inputVar x
  match execCode fuel initEnv [] np.code with
  | .ok _ (v :: _) => .ok v
  | .ok _ [] => .err .typeErr
  | .err err => .err err

-- ============================================================================
-- Section 6: Compiler (First Futamura Projection `compile(p) = mix(interp, p)`)
-- ============================================================================

mutual
/-- Compile a Zed expression into stack-machine bytecode. -/
def compileExpr : Expr → List Instr
  | .lit v => [.push v]
  | .var x => [.load x]
  | .un op e => compileExpr e ++ [.unOp op]
  | .bin op lhs rhs => compileExpr lhs ++ compileExpr rhs ++ [.binOp op]
  | .ite cond thn els => compileExpr cond ++ [.branch (compileExpr thn) (compileExpr els)]
  | .letIn x rhs body => compileExpr rhs ++ [.letScope x (compileExpr body)]
  | .arrLit elems => compileExprList elems ++ [.mkArr elems.length]
  | .arrGet arrExpr idxExpr => compileExpr arrExpr ++ compileExpr idxExpr ++ [.arrGet]
  | .reduce op arrExpr => compileExpr arrExpr ++ [.reduceLoop op]
  | .reduceInit op initExpr arrExpr =>
      compileExpr initExpr ++ compileExpr arrExpr ++ [.reduceInitLoop op]

/-- Compile a list of expressions left-to-right onto the stack. -/
def compileExprList : List Expr → List Instr
  | [] => []
  | e :: rest => compileExpr e ++ compileExprList rest
end

/-- Compile a Zed statement into stack-preserving native bytecode. -/
def compileStmt : Stmt → List Instr
  | .skip => [.nop]
  | .assign x e => compileExpr e ++ [.store x]
  | .seq s1 s2 => compileStmt s1 ++ compileStmt s2
  | .ifStmt cond thn els => compileExpr cond ++ [.branch (compileStmt thn) (compileStmt els)]
  | .whileLoop cond body => [.whileBlock (compileExpr cond) (compileStmt body)]
  | .forRange idxVar loExpr hiExpr body =>
      compileExpr loExpr ++ compileExpr hiExpr ++ [.forBlock idxVar (compileStmt body)]

/-- Compile a full Zed program `p` into a `NativeProg`. -/
def compile (p : Program) : NativeProg :=
  { inputVar := p.inputVar
    code := compileStmt p.body ++ compileExpr p.retExpr }

/-- First Futamura Projection alias: specializing the universal interpreter to `p`. -/
abbrev futamuraFirst (p : Program) : NativeProg := compile p

-- ============================================================================
-- Section 7: Core Soundness Theorems (`eval(p, x) = run(compile(p), x)`)
-- ============================================================================

/-- Sequential composition law for `execCodeWith`. -/
theorem execCodeWith_append
    (execWhile : Env → Stack → List Instr → List Instr → MachRes)
    (env : Env) (stk : Stack) (c1 c2 : List Instr) :
    execCodeWith execWhile env stk (c1 ++ c2) =
      match execCodeWith execWhile env stk c1 with
      | .ok env1 stk1 => execCodeWith execWhile env1 stk1 c2
      | .err err => .err err := by
  induction c1 generalizing env stk with
  | nil => rfl
  | cons ins rest ih =>
      simp only [List.cons_append, execCodeWith]
      cases execInstrWith execWhile env stk ins with
      | err _ => rfl
      | ok env1 stk1 => exact ih env1 stk1

/-- Sequential composition law for `execCode`. -/
theorem execCode_append (fuel : Nat) (env : Env) (stk : Stack) (c1 c2 : List Instr) :
    execCode fuel env stk (c1 ++ c2) =
      match execCode fuel env stk c1 with
      | .ok env1 stk1 => execCode fuel env1 stk1 c2
      | .err err => .err err := by
  cases fuel <;> exact execCodeWith_append _ env stk c1 c2

/-- Length preservation for `evalValList`. -/
theorem evalValList_length (env : Env) (elems : List Expr) (vs : List Val)
    (h : evalValList env elems = .ok vs) :
    vs.length = elems.length := by
  induction elems generalizing vs with
  | nil =>
      simp [evalValList] at h
      cases h
      rfl
  | cons e rest ih =>
      simp only [evalValList] at h
      cases he : evalExpr env e with
      | err _ => simp [he] at h
      | ok v =>
          simp only [he] at h
          cases hr : evalValList env rest with
          | err _ => simp [hr] at h
          | ok vs' =>
              simp only [hr] at h
              cases h
              simp [ih vs' hr]

/-- Exact stack-discipline soundness for `compileExpr` and `compileExprList`
    under any `whileBlock` handler (showing expressions are completely fuel-invariant). -/
theorem compileExpr_sound_with_mutual
    (execWhile : Env → Stack → List Instr → List Instr → MachRes) :
    (∀ (e : Expr) (env : Env) (stk : Stack),
      execCodeWith execWhile env stk (compileExpr e) =
        match evalExpr env e with
        | .ok v => .ok env (v :: stk)
        | .err err => .err err) ∧
    (∀ (es : List Expr) (env : Env) (stk : Stack),
      execCodeWith execWhile env stk (compileExprList es) =
        match evalValList env es with
        | .ok vs => .ok env (vs.reverse ++ stk)
        | .err err => .err err) := by
  suffices h :
      ∀ (n : Nat),
        (∀ (e : Expr) (env : Env) (stk : Stack), sizeOf e ≤ n →
          execCodeWith execWhile env stk (compileExpr e) =
            match evalExpr env e with
            | .ok v => .ok env (v :: stk)
            | .err err => .err err) ∧
        (∀ (es : List Expr) (env : Env) (stk : Stack), sizeOf es ≤ n →
          execCodeWith execWhile env stk (compileExprList es) =
            match evalValList env es with
            | .ok vs => .ok env (vs.reverse ++ stk)
            | .err err => .err err) by
    exact ⟨fun e env stk => (h (sizeOf e)).1 e env stk (Nat.le_refl _),
           fun es env stk => (h (sizeOf es)).2 es env stk (Nat.le_refl _)⟩
  intro n
  induction n with
  | zero =>
      constructor
      · intro e _ _ hle; cases e <;> simp_all
      · intro es _ _ hle; cases es <;> simp_all
  | succ k ih =>
      constructor
      · intro e env stk hle
        cases e with
        | lit v =>
            simp [compileExpr, execCodeWith, execInstrWith, evalExpr]
        | var x =>
            simp only [compileExpr, execCodeWith, execInstrWith, evalExpr]
            cases envLookup env x <;> rfl
        | un op e1 =>
            have h1 : sizeOf e1 ≤ k := by simp at hle; omega
            simp only [compileExpr, execCodeWith_append, evalExpr]
            rw [ih.1 e1 env stk h1]
            cases evalExpr env e1 with
            | err err => rfl
            | ok v =>
                dsimp only
                simp only [execCodeWith, execInstrWith]
                cases evalUnOp op v <;> rfl
        | bin op lhs rhs =>
            have h1 : sizeOf lhs ≤ k := by simp at hle; omega
            have h2 : sizeOf rhs ≤ k := by simp at hle; omega
            simp only [compileExpr, execCodeWith_append, evalExpr]
            rw [ih.1 lhs env stk h1]
            cases evalExpr env lhs with
            | err err => rfl
            | ok v1 =>
                dsimp only
                rw [ih.1 rhs env (v1 :: stk) h2]
                cases evalExpr env rhs with
                | err err => rfl
                | ok v2 =>
                    dsimp only
                    simp only [execCodeWith, execInstrWith]
                    cases evalBinOp op v1 v2 <;> rfl
        | ite cond thn els =>
            have hc : sizeOf cond ≤ k := by simp at hle; omega
            have ht : sizeOf thn ≤ k := by simp at hle; omega
            have he : sizeOf els ≤ k := by simp at hle; omega
            simp only [compileExpr, execCodeWith_append, evalExpr]
            rw [ih.1 cond env stk hc]
            cases evalExpr env cond with
            | err err => rfl
            | ok vc =>
                dsimp only
                cases vc with
                | int _ => simp [execCodeWith, execInstrWith]
                | arr _ => simp [execCodeWith, execInstrWith]
                | bool b =>
                    cases b with
                    | true =>
                        simp only [execCodeWith, execInstrWith]
                        rw [ih.1 thn env stk ht]
                        cases evalExpr env thn <;> rfl
                    | false =>
                        simp only [execCodeWith, execInstrWith]
                        rw [ih.1 els env stk he]
                        cases evalExpr env els <;> rfl
        | letIn x rhs body =>
            have hr : sizeOf rhs ≤ k := by simp at hle; omega
            have hb : sizeOf body ≤ k := by simp at hle; omega
            simp only [compileExpr, execCodeWith_append, evalExpr]
            rw [ih.1 rhs env stk hr]
            cases evalExpr env rhs with
            | err err => rfl
            | ok v =>
                dsimp only
                simp only [execCodeWith, execInstrWith]
                rw [ih.1 body (envPush env x v) stk hb]
                cases evalExpr (envPush env x v) body <;> rfl
        | arrLit elems =>
            have he : sizeOf elems ≤ k := by simp at hle; omega
            simp only [compileExpr, execCodeWith_append, evalExpr]
            rw [ih.2 elems env stk he]
            cases hvs : evalValList env elems with
            | err err => rfl
            | ok vs =>
                dsimp only
                have hlen := evalValList_length env elems vs hvs
                simp only [execCodeWith, execInstrWith]
                rw [← hlen, popVals_reverse_append]
                cases hvi : valsToInts vs <;> simp [hvi]
        | arrGet arrExpr idxExpr =>
            have ha : sizeOf arrExpr ≤ k := by simp at hle; omega
            have hi : sizeOf idxExpr ≤ k := by simp at hle; omega
            simp only [compileExpr, execCodeWith_append, evalExpr]
            rw [ih.1 arrExpr env stk ha]
            cases evalExpr env arrExpr with
            | err err => rfl
            | ok vArr =>
                dsimp only
                rw [ih.1 idxExpr env (vArr :: stk) hi]
                cases evalExpr env idxExpr with
                | err err => rfl
                | ok vIdx =>
                    dsimp only
                    cases vArr <;> cases vIdx <;> simp only [execCodeWith, execInstrWith] <;> try rfl
                    rename_i xs idx
                    cases listGetInt xs idx <;> rfl
        | reduce op arrExpr =>
            have ha : sizeOf arrExpr ≤ k := by simp at hle; omega
            simp only [compileExpr, execCodeWith_append, evalExpr]
            rw [ih.1 arrExpr env stk ha]
            cases evalExpr env arrExpr with
            | err err => rfl
            | ok vArr =>
                dsimp only
                cases vArr with
                | int _ => simp [execCodeWith, execInstrWith]
                | bool _ => simp [execCodeWith, execInstrWith]
                | arr xs =>
                    cases xs with
                    | nil => simp [execCodeWith, execInstrWith]
                    | cons a rest => simp [execCodeWith, execInstrWith]
        | reduceInit op initExpr arrExpr =>
            have hi : sizeOf initExpr ≤ k := by simp at hle; omega
            have ha : sizeOf arrExpr ≤ k := by simp at hle; omega
            simp only [compileExpr, execCodeWith_append, evalExpr]
            rw [ih.1 initExpr env stk hi]
            cases evalExpr env initExpr with
            | err err => rfl
            | ok vInit =>
                dsimp only
                rw [ih.1 arrExpr env (vInit :: stk) ha]
                cases evalExpr env arrExpr with
                | err err => rfl
                | ok vArr =>
                    dsimp only
                    cases vInit <;> cases vArr <;> simp [execCodeWith, execInstrWith]
      · intro es env stk hle
        cases es with
        | nil =>
            simp [compileExprList, execCodeWith, evalValList]
        | cons e rest =>
            have h1 : sizeOf e ≤ k := by simp at hle; omega
            have h2 : sizeOf rest ≤ k := by simp at hle; omega
            simp only [compileExprList, execCodeWith_append, evalValList]
            rw [ih.1 e env stk h1]
            cases evalExpr env e with
            | err err => rfl
            | ok v =>
                dsimp only
                rw [ih.2 rest env (v :: stk) h2]
                cases evalValList env rest with
                | err err => rfl
                | ok vs =>
                    simp [List.reverse_cons, List.append_assoc]

/-- Direct expression compiler soundness theorem. -/
theorem execCode_compileExpr_sound (fuel : Nat) (e : Expr) (env : Env) (stk : Stack) :
    execCode fuel env stk (compileExpr e) =
      match evalExpr env e with
      | .ok v => .ok env (v :: stk)
      | .err err => .err err := by
  cases fuel <;> exact (compileExpr_sound_with_mutual _).1 e env stk

/-- Continuation-passing form of expression compiler soundness. -/
theorem execCode_compileExpr_cont (fuel : Nat) (e : Expr) (rest : List Instr)
    (env : Env) (stk : Stack) :
    execCode fuel env stk (compileExpr e ++ rest) =
      match evalExpr env e with
      | .ok v => execCode fuel env (v :: stk) rest
      | .err err => .err err := by
  rw [execCode_append, execCode_compileExpr_sound]
  cases evalExpr env e <;> rfl

/-- Counted `forRange` loop bisimulation between `evalForSteps` and `execForSteps`. -/
theorem execForSteps_sound
    (runStmt : Env → StmtRes) (runCode : Env → Stack → MachRes)
    (hBody : ∀ env stk,
      runCode env stk =
        match runStmt env with
        | .ok env' => .ok env' stk
        | .err err => .err err)
    (idxVar : Var) (steps : Nat) (cur : Int) (env : Env) (stk : Stack) :
    execForSteps runCode idxVar steps cur env stk =
      match evalForSteps runStmt idxVar steps cur env with
      | .ok env' => .ok env' stk
      | .err err => .err err := by
  induction steps generalizing cur env with
  | zero =>
      simp [execForSteps, evalForSteps]
  | succ n ih =>
      simp only [execForSteps, evalForSteps]
      rw [hBody (envSet env idxVar (.int cur)) stk]
      cases runStmt (envSet env idxVar (.int cur)) with
      | err err => rfl
      | ok env' => exact ih (cur + 1) env'

/-- Parametric statement compiler soundness for any bisimilar `while` handlers. -/
theorem execCodeWith_compileStmt_sound
    (evalWhile : Env → Expr → Stmt → StmtRes)
    (execWhile : Env → Stack → List Instr → List Instr → MachRes)
    (hWhile : ∀ env stk cond body,
      execWhile env stk (compileExpr cond) (compileStmt body) =
        match evalWhile env cond body with
        | .ok env' => .ok env' stk
        | .err err => .err err)
    (s : Stmt) (env : Env) (stk : Stack) :
    execCodeWith execWhile env stk (compileStmt s) =
      match evalStmtWith evalWhile env s with
      | .ok env' => .ok env' stk
      | .err err => .err err := by
  induction s generalizing env stk with
  | skip =>
      simp [compileStmt, execCodeWith, execInstrWith, evalStmtWith]
  | assign x e =>
      simp only [compileStmt, execCodeWith_append, (compileExpr_sound_with_mutual execWhile).1, evalStmtWith]
      cases evalExpr env e <;> simp [execCodeWith, execInstrWith]
  | seq s1 s2 ih1 ih2 =>
      simp only [compileStmt, execCodeWith_append, evalStmtWith]
      rw [ih1 env stk]
      cases evalStmtWith evalWhile env s1 with
      | err err => rfl
      | ok env1 => exact ih2 env1 stk
  | ifStmt cond thn els ihT ihE =>
      simp only [compileStmt, execCodeWith_append, (compileExpr_sound_with_mutual execWhile).1, evalStmtWith]
      cases evalExpr env cond with
      | err err => rfl
      | ok vc =>
          dsimp only
          cases vc with
          | int _ => simp [execCodeWith, execInstrWith]
          | arr _ => simp [execCodeWith, execInstrWith]
          | bool b =>
              cases b with
              | true =>
                  simp only [execCodeWith, execInstrWith]
                  rw [ihT env stk]
                  cases evalStmtWith evalWhile env thn <;> rfl
              | false =>
                  simp only [execCodeWith, execInstrWith]
                  rw [ihE env stk]
                  cases evalStmtWith evalWhile env els <;> rfl
  | whileLoop cond body _ =>
      simp only [compileStmt, execCodeWith, execInstrWith, evalStmtWith]
      rw [hWhile env stk cond body]
      cases evalWhile env cond body <;> rfl
  | forRange idxVar loExpr hiExpr body ihB =>
      simp only [compileStmt, execCodeWith_append, (compileExpr_sound_with_mutual execWhile).1, evalStmtWith]
      cases evalExpr env loExpr with
      | err err => rfl
      | ok vLo =>
          dsimp only
          cases evalExpr env hiExpr with
          | err err => rfl
          | ok vHi =>
              dsimp only
              cases vLo <;> cases vHi <;> simp only [execCodeWith, execInstrWith] <;> try rfl
              rename_i lo hi
              rw [execForSteps_sound
                (fun e => evalStmtWith evalWhile e body)
                (fun e s => execCodeWith execWhile e s (compileStmt body))
                (fun e s => ihB e s)]
              cases evalForSteps (fun e => evalStmtWith evalWhile e body) idxVar (hi - lo).toNat lo env <;> rfl

/-- Exact statement & loop compiler soundness theorem (covers `whileLoop` and `forRange`). -/
theorem execCode_compileStmt_sound (fuel : Nat) (s : Stmt) (env : Env) (stk : Stack) :
    execCode fuel env stk (compileStmt s) =
      match evalStmt fuel env s with
      | .ok env' => .ok env' stk
      | .err err => .err err := by
  induction fuel generalizing s env stk with
  | zero =>
      exact execCodeWith_compileStmt_sound _ _ (fun _ _ _ _ => rfl) s env stk
  | succ k ihFuel =>
      apply execCodeWith_compileStmt_sound
      intro e st cond body
      rw [execCode_compileExpr_sound k cond e st]
      cases evalExpr e cond with
      | err err => rfl
      | ok vc =>
          dsimp only
          cases vc with
          | int _ => rfl
          | arr _ => rfl
          | bool b =>
              cases b with
              | false => rfl
              | true =>
                  dsimp only
                  rw [ihFuel body e st]
                  cases evalStmt k e body with
                  | err err => rfl
                  | ok env1 =>
                      dsimp only
                      exact ihFuel (.whileLoop cond body) env1 st

/-- **Main Theorem (First Futamura Projection Equivalence)**:
    For every Zed program `p`, input `x`, and fuel bound `fuel`,
    interpreter evaluation equals compiled native execution:
    `eval(p, x) = run(compile(p), x)`. -/
theorem futamura_first_projection_eq (fuel : Nat) (p : Program) (x : Val) :
    eval fuel p x = run fuel (compile p) x := by
  simp only [eval, run, compile, execCode_append]
  rw [execCode_compileStmt_sound]
  cases evalStmt fuel (envSet [] p.inputVar x) p.body with
  | err err => rfl
  | ok finalEnv =>
      dsimp only
      rw [execCode_compileExpr_sound]
      cases evalExpr finalEnv p.retExpr <;> rfl

/-- **REPL-Compiler Equivalence Theorem**:
    Zed REPL evaluation equals compiled native execution for every program and input. -/
theorem repl_eq_compiled_native (fuel : Nat) (p : Program) (x : Val) :
    replEval fuel p x = run fuel (compile p) x := by
  rw [replEval_eq_eval, futamura_first_projection_eq]

/-- Dedicated corollary: unseeded `><` reduction compilation equals interpreter evaluation. -/
theorem compile_reduce_eq_eval (fuel : Nat) (inputVar : Var) (op : ReduceOp)
    (arrExpr : Expr) (x : Val) :
    eval fuel { inputVar := inputVar, body := .skip, retExpr := .reduce op arrExpr } x =
      run fuel (compile { inputVar := inputVar, body := .skip, retExpr := .reduce op arrExpr }) x :=
  futamura_first_projection_eq fuel _ x

/-- Dedicated corollary: seeded `><` reduction compilation equals interpreter evaluation. -/
theorem compile_reduceInit_eq_eval (fuel : Nat) (inputVar : Var) (op : ReduceOp)
    (initExpr arrExpr : Expr) (x : Val) :
    eval fuel { inputVar := inputVar, body := .skip, retExpr := .reduceInit op initExpr arrExpr } x =
      run fuel (compile { inputVar := inputVar, body := .skip, retExpr := .reduceInit op initExpr arrExpr }) x :=
  futamura_first_projection_eq fuel _ x

/-- Dedicated corollary: `while` loop compilation equals interpreter evaluation. -/
theorem compile_while_eq_eval (fuel : Nat) (inputVar : Var) (cond : Expr)
    (body : Stmt) (retExpr : Expr) (x : Val) :
    eval fuel { inputVar := inputVar, body := .whileLoop cond body, retExpr := retExpr } x =
      run fuel (compile { inputVar := inputVar, body := .whileLoop cond body, retExpr := retExpr }) x :=
  futamura_first_projection_eq fuel _ x

/-- Dedicated corollary: `forRange` loop compilation equals interpreter evaluation. -/
theorem compile_forRange_eq_eval (fuel : Nat) (inputVar idxVar : Var)
    (loExpr hiExpr : Expr) (body : Stmt) (retExpr : Expr) (x : Val) :
    eval fuel { inputVar := inputVar, body := .forRange idxVar loExpr hiExpr body, retExpr := retExpr } x =
      run fuel (compile { inputVar := inputVar, body := .forRange idxVar loExpr hiExpr body, retExpr := retExpr }) x :=
  futamura_first_projection_eq fuel _ x

-- ============================================================================
-- Section 8: Static Partial Evaluation Pre-Pass (`mix`) & Specialization Parity
-- ============================================================================

/-- Remove all bindings of `x` from a static specialization environment `σ`. -/
def envRemove (σ : Env) (x : Var) : Env :=
  σ.filter (fun p => !(p.1 == x))

theorem envLookup_envRemove_same (σ : Env) (x : Var) :
    envLookup (envRemove σ x) x = none := by
  induction σ with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      simp only [envRemove, List.filter]
      by_cases hkx : (k == x) = true
      · simp [hkx]; exact ih
      · simp [hkx, envLookup]; exact ih

theorem envLookup_envRemove_other (σ : Env) (x y : Var) (hne : y ≠ x) :
    envLookup (envRemove σ x) y = envLookup σ y := by
  induction σ with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      simp only [envRemove, List.filter]
      by_cases hkx : (k == x) = true
      · have hkEq : k = x := Nat.beq_eq.mp hkx
        have hky : (k == y) = false := by
          subst hkEq
          exact beq_false_of_ne (Ne.symm hne)
        simp [hkx, envLookup, hky]
        exact ih
      · simp only [hkx, Bool.not_false, envLookup]
        by_cases hky : (k == y) = true
        · simp [hky]
        · simp [hky]; exact ih

mutual
/-- Binding-time partial evaluator `peExpr σ e` specializing static subexpressions
    (literals, static variables, constant ops, static `ite`, static `><` reductions). -/
def peExpr (σ : Env) : Expr → Expr
  | .lit v => .lit v
  | .var x =>
      match envLookup σ x with
      | some v => .lit v
      | none => .var x
  | .un op e =>
      let e' := peExpr σ e
      match e' with
      | .lit v =>
          match evalUnOp op v with
          | .ok r => .lit r
          | .err _ => .un op (.lit v)
      | _ => .un op e'
  | .bin op lhs rhs =>
      let l' := peExpr σ lhs
      let r' := peExpr σ rhs
      match l', r' with
      | .lit v1, .lit v2 =>
          match evalBinOp op v1 v2 with
          | .ok r => .lit r
          | .err _ => .bin op (.lit v1) (.lit v2)
      | _, _ => .bin op l' r'
  | .ite cond thn els =>
      let c' := peExpr σ cond
      match c' with
      | .lit (.bool true) => peExpr σ thn
      | .lit (.bool false) => peExpr σ els
      | _ => .ite c' (peExpr σ thn) (peExpr σ els)
  | .letIn x rhs body =>
      let r' := peExpr σ rhs
      match r' with
      | .lit v => peExpr (envPush σ x v) body
      | _ => .letIn x r' (peExpr (envRemove σ x) body)
  | .arrLit elems =>
      .arrLit (peExprList σ elems)
  | .arrGet arrExpr idxExpr =>
      .arrGet (peExpr σ arrExpr) (peExpr σ idxExpr)
  | .reduce op arrExpr =>
      let a' := peExpr σ arrExpr
      match a' with
      | .lit (.arr (a :: rest)) => .lit (.int (foldReduce op a rest))
      | _ => .reduce op a'
  | .reduceInit op initExpr arrExpr =>
      let i' := peExpr σ initExpr
      let a' := peExpr σ arrExpr
      match i', a' with
      | .lit (.int acc), .lit (.arr xs) => .lit (.int (foldReduce op acc xs))
      | _, _ => .reduceInit op i' a'

def peExprList (σ : Env) : List Expr → List Expr
  | [] => []
  | e :: rest => peExpr σ e :: peExprList σ rest
end

/-- Environment-equivalence helper: if two environments agree on all lookups,
    `evalExpr` and `evalValList` return identical results. -/
theorem evalExpr_env_congr_mutual :
    (∀ (e : Expr) (env1 env2 : Env),
      (∀ x, envLookup env1 x = envLookup env2 x) →
      evalExpr env1 e = evalExpr env2 e) ∧
    (∀ (es : List Expr) (env1 env2 : Env),
      (∀ x, envLookup env1 x = envLookup env2 x) →
      evalValList env1 es = evalValList env2 es) := by
  suffices h :
      ∀ (n : Nat),
        (∀ (e : Expr) (env1 env2 : Env), sizeOf e ≤ n →
          (∀ x, envLookup env1 x = envLookup env2 x) →
          evalExpr env1 e = evalExpr env2 e) ∧
        (∀ (es : List Expr) (env1 env2 : Env), sizeOf es ≤ n →
          (∀ x, envLookup env1 x = envLookup env2 x) →
          evalValList env1 es = evalValList env2 es) by
    exact ⟨fun e e1 e2 hEq => (h (sizeOf e)).1 e e1 e2 (Nat.le_refl _) hEq,
           fun es e1 e2 hEq => (h (sizeOf es)).2 es e1 e2 (Nat.le_refl _) hEq⟩
  intro n
  induction n with
  | zero =>
      constructor
      · intro e _ _ hle _; cases e <;> simp_all
      · intro es _ _ hle _; cases es <;> simp_all
  | succ k ih =>
      constructor
      · intro e env1 env2 hle hEq
        cases e with
        | lit v => rfl
        | var x => simp [evalExpr, hEq x]
        | un op e1 =>
            have h1 : sizeOf e1 ≤ k := by simp at hle; omega
            simp only [evalExpr, ih.1 e1 env1 env2 h1 hEq]
        | bin op lhs rhs =>
            have h1 : sizeOf lhs ≤ k := by simp at hle; omega
            have h2 : sizeOf rhs ≤ k := by simp at hle; omega
            simp only [evalExpr, ih.1 lhs env1 env2 h1 hEq, ih.1 rhs env1 env2 h2 hEq]
        | ite cond thn els =>
            have hc : sizeOf cond ≤ k := by simp at hle; omega
            have ht : sizeOf thn ≤ k := by simp at hle; omega
            have he : sizeOf els ≤ k := by simp at hle; omega
            simp only [evalExpr, ih.1 cond env1 env2 hc hEq, ih.1 thn env1 env2 ht hEq,
              ih.1 els env1 env2 he hEq]
        | letIn x rhs body =>
            have hr : sizeOf rhs ≤ k := by simp at hle; omega
            have hb : sizeOf body ≤ k := by simp at hle; omega
            simp only [evalExpr, ih.1 rhs env1 env2 hr hEq]
            cases evalExpr env2 rhs with
            | err _ => rfl
            | ok v =>
                apply ih.1 body (envPush env1 x v) (envPush env2 x v) hb
                intro y
                by_cases hyx : y = x
                · subst hyx; simp [envPush, envLookup]
                · simp [envPush, envLookup, Ne.symm hyx, hEq y]
        | arrLit elems =>
            have he : sizeOf elems ≤ k := by simp at hle; omega
            simp only [evalExpr, ih.2 elems env1 env2 he hEq]
        | arrGet a i =>
            have ha : sizeOf a ≤ k := by simp at hle; omega
            have hi : sizeOf i ≤ k := by simp at hle; omega
            simp only [evalExpr, ih.1 a env1 env2 ha hEq, ih.1 i env1 env2 hi hEq]
        | reduce op a =>
            have ha : sizeOf a ≤ k := by simp at hle; omega
            simp only [evalExpr, ih.1 a env1 env2 ha hEq]
        | reduceInit op i a =>
            have hi : sizeOf i ≤ k := by simp at hle; omega
            have ha : sizeOf a ≤ k := by simp at hle; omega
            simp only [evalExpr, ih.1 i env1 env2 hi hEq, ih.1 a env1 env2 ha hEq]
      · intro es env1 env2 hle hEq
        cases es with
        | nil => rfl
        | cons e rest =>
            have h1 : sizeOf e ≤ k := by simp at hle; omega
            have h2 : sizeOf rest ≤ k := by simp at hle; omega
            simp only [evalValList, ih.1 e env1 env2 h1 hEq, ih.2 rest env1 env2 h2 hEq]

/-- Partial evaluation soundness: `evalExpr δ (peExpr σ e) = evalExpr (σ ++ δ) e`. -/
theorem peExpr_sound_mutual :
    (∀ (e : Expr) (σ δ : Env), evalExpr δ (peExpr σ e) = evalExpr (σ ++ δ) e) ∧
    (∀ (es : List Expr) (σ δ : Env), evalValList δ (peExprList σ es) = evalValList (σ ++ δ) es) := by
  suffices h :
      ∀ (n : Nat),
        (∀ (e : Expr) (σ δ : Env), sizeOf e ≤ n →
          evalExpr δ (peExpr σ e) = evalExpr (σ ++ δ) e) ∧
        (∀ (es : List Expr) (σ δ : Env), sizeOf es ≤ n →
          evalValList δ (peExprList σ es) = evalValList (σ ++ δ) es) by
    exact ⟨fun e σ δ => (h (sizeOf e)).1 e σ δ (Nat.le_refl _),
           fun es σ δ => (h (sizeOf es)).2 es σ δ (Nat.le_refl _)⟩
  intro n
  induction n with
  | zero =>
      constructor
      · intro e _ _ hle; cases e <;> simp_all
      · intro es _ _ hle; cases es <;> simp_all
  | succ k ih =>
      constructor
      · intro e σ δ hle
        cases e with
        | lit v => rfl
        | var x =>
            simp only [peExpr, evalExpr]
            cases hLook : envLookup σ x with
            | some v =>
                rw [envLookup_append_left σ δ x v hLook]; rfl
            | none =>
                rw [envLookup_append_none σ δ x hLook]; rfl
        | un op e1 =>
            have h1 : sizeOf e1 ≤ k := by simp at hle; omega
            have he1 := ih.1 e1 σ δ h1
            simp only [peExpr]
            split
            · rename_i v hpe
              rw [hpe] at he1
              simp only [evalExpr] at he1
              cases hOp : evalUnOp op v <;> simp [evalExpr, ← he1, hOp]
            · simp only [evalExpr, he1]
        | bin op lhs rhs =>
            have h1 : sizeOf lhs ≤ k := by simp at hle; omega
            have h2 : sizeOf rhs ≤ k := by simp at hle; omega
            have hl := ih.1 lhs σ δ h1
            have hr := ih.1 rhs σ δ h2
            simp only [peExpr]
            split
            · rename_i v1 v2 hpl hpr
              rw [hpl] at hl; rw [hpr] at hr
              simp only [evalExpr] at hl hr
              cases hOp : evalBinOp op v1 v2 <;> simp [evalExpr, ← hl, ← hr, hOp]
            · simp only [evalExpr, hl, hr]
        | ite cond thn els =>
            have hc : sizeOf cond ≤ k := by simp at hle; omega
            have ht : sizeOf thn ≤ k := by simp at hle; omega
            have he : sizeOf els ≤ k := by simp at hle; omega
            have hce := ih.1 cond σ δ hc
            simp only [peExpr]
            split
            · rename_i hpc
              rw [hpc] at hce
              simp only [evalExpr] at hce
              simp only [evalExpr, ← hce]
              exact ih.1 thn σ δ ht
            · rename_i hpc
              rw [hpc] at hce
              simp only [evalExpr] at hce
              simp only [evalExpr, ← hce]
              exact ih.1 els σ δ he
            · simp only [evalExpr, hce, ih.1 thn σ δ ht, ih.1 els σ δ he]
        | letIn x rhs body =>
            have hr : sizeOf rhs ≤ k := by simp at hle; omega
            have hb : sizeOf body ≤ k := by simp at hle; omega
            have hre := ih.1 rhs σ δ hr
            simp only [peExpr]
            split
            · rename_i v hpr
              rw [hpr] at hre
              simp only [evalExpr] at hre
              simp only [evalExpr, ← hre]
              exact ih.1 body (envPush σ x v) δ hb
            · simp only [evalExpr, hre]
              cases evalExpr (σ ++ δ) rhs with
              | err _ => rfl
              | ok v =>
                  dsimp only
                  rw [ih.1 body (envRemove σ x) (envPush δ x v) hb]
                  apply evalExpr_env_congr_mutual.1
                  intro y
                  by_cases hyx : y = x
                  · subst hyx
                    rw [envLookup_append_none (envRemove σ y) (envPush δ y v) y
                          (envLookup_envRemove_same σ y)]
                    simp [envPush, envLookup]
                  · simp only [envPush]
                    have hOther := envLookup_envRemove_other σ x y hyx
                    cases hσ : envLookup σ y with
                    | some val =>
                        rw [hσ] at hOther
                        rw [envLookup_append_left (envRemove σ x) ((x, v) :: δ) y val hOther]
                        simp [envLookup, Ne.symm hyx, envLookup_append_left σ δ y val hσ]
                    | none =>
                        rw [hσ] at hOther
                        rw [envLookup_append_none (envRemove σ x) ((x, v) :: δ) y hOther]
                        simp [envLookup, Ne.symm hyx, envLookup_append_none σ δ y hσ]
        | arrLit elems =>
            have he : sizeOf elems ≤ k := by simp at hle; omega
            simp only [peExpr, evalExpr, ih.2 elems σ δ he]
        | arrGet a i =>
            have ha : sizeOf a ≤ k := by simp at hle; omega
            have hi : sizeOf i ≤ k := by simp at hle; omega
            simp only [peExpr, evalExpr, ih.1 a σ δ ha, ih.1 i σ δ hi]
        | reduce op a =>
            have ha : sizeOf a ≤ k := by simp at hle; omega
            have hae := ih.1 a σ δ ha
            simp only [peExpr]
            split
            · rename_i hd tl hpa
              rw [hpa] at hae
              simp only [evalExpr] at hae
              simp [evalExpr, ← hae]
            · simp only [evalExpr, hae]
        | reduceInit op i a =>
            have hi : sizeOf i ≤ k := by simp at hle; omega
            have ha : sizeOf a ≤ k := by simp at hle; omega
            have hie := ih.1 i σ δ hi
            have hae := ih.1 a σ δ ha
            simp only [peExpr]
            split
            · rename_i acc xs hpi hpa
              rw [hpi] at hie; rw [hpa] at hae
              simp only [evalExpr] at hie hae
              simp [evalExpr, ← hie, ← hae]
            · simp only [evalExpr, hie, hae]
      · intro es σ δ hle
        cases es with
        | nil => rfl
        | cons e rest =>
            have h1 : sizeOf e ≤ k := by simp at hle; omega
            have h2 : sizeOf rest ≤ k := by simp at hle; omega
            simp only [peExprList, evalValList, ih.1 e σ δ h1, ih.2 rest σ δ h2]

theorem peExpr_sound (e : Expr) (σ δ : Env) :
    evalExpr δ (peExpr σ e) = evalExpr (σ ++ δ) e :=
  peExpr_sound_mutual.1 e σ δ

/-- **Futamura Partial-Evaluation + Compilation Equivalence**:
    Specializing an expression with static environment `σ` via `peExpr` and then
    compiling to native bytecode produces the exact same result as interpreting
    the original expression in `σ ++ [(inputVar, d)]`. -/
theorem futamura_pe_compile_eq (fuel : Nat) (inputVar : Var) (σ : Env) (e : Expr) (d : Val) :
    run fuel (compile { inputVar := inputVar, body := .skip, retExpr := peExpr σ e }) d =
      evalExpr (σ ++ envSet [] inputVar d) e := by
  rw [← futamura_first_projection_eq]
  cases fuel <;> simp only [eval, evalStmt, evalStmtWith] <;> exact peExpr_sound e σ (envSet [] inputVar d)

-- ============================================================================
-- Section 9: Six Concrete Negative-Control Refutation Theorems (`¬ ...`)
-- ============================================================================

/-- Buggy Compiler 1: Eager `ite` evaluates both branches before branching. -/
def compileExprBuggyEagerIte : Expr → List Instr
  | .ite cond thn els =>
      compileExpr cond ++ compileExpr thn ++ compileExpr els ++ [.nop]
  | e => compileExpr e

def compileBuggyEagerIte (p : Program) : NativeProg :=
  { inputVar := p.inputVar
    code := compileStmt p.body ++ compileExprBuggyEagerIte p.retExpr }

/-- Negative Control 1: Eager `ite` compilation breaks short-circuit parity on div-by-zero. -/
theorem neg_ctrl_1_eager_ite_breaks_short_circuit_parity :
    ¬ (∀ (fuel : Nat) (p : Program) (x : Val),
        eval fuel p x = run fuel (compileBuggyEagerIte p) x) := by
  intro hAll
  let p : Program :=
    { inputVar := 0
      body := .skip
      retExpr := .ite (.lit (.bool true))
                      (.lit (.int 42))
                      (.bin .div (.lit (.int 1)) (.lit (.int 0))) }
  have h := hAll 5 p (.int 0)
  have hEval : eval 5 p (.int 0) = .ok (.int 42) := by decide
  have hBug : run 5 (compileBuggyEagerIte p) (.int 0) = .err .divByZero := by decide
  rw [hEval, hBug] at h
  cases h

/-- Buggy Reduction 2: Right-folding `foldr` instead of left-folding `foldl` for `><`. -/
def foldReduceBuggyRight (op : ReduceOp) (acc : Int) : List Int → Int
  | [] => acc
  | x :: xs => evalReduceStep op acc (foldReduceBuggyRight op x xs)

/-- Negative Control 2: Right-folding `>< -` diverges from canonical left-to-right `>< -`. -/
theorem neg_ctrl_2_wrong_reduce_direction_breaks_sub_parity :
    ¬ (∀ (op : ReduceOp) (a : Int) (rest : List Int),
        foldReduce op a rest = foldReduceBuggyRight op a rest) := by
  intro hAll
  have h := hAll .rSub 10 [3, 2]
  have hL : foldReduce .rSub 10 [3, 2] = 5 := by decide
  have hR : foldReduceBuggyRight .rSub 10 [3, 2] = 9 := by decide
  rw [hL, hR] at h
  omega

/-- Buggy Reduction 3: Returning `0` on empty unseeded `><` instead of `Err.emptyReduce`. -/
def execReduceBuggyDefaultZero (op : ReduceOp) (v : Val) : EvalRes :=
  match v with
  | .arr [] => .ok (.int 0)
  | .arr (a :: rest) => .ok (.int (foldReduce op a rest))
  | _ => .err .typeErr

/-- Negative Control 3: Defaulting empty unseeded `><` to `0` breaks fail-closed parity. -/
theorem neg_ctrl_3_unseeded_empty_reduce_default_zero_breaks_parity :
    ¬ (∀ (op : ReduceOp) (xs : List Int),
        evalExpr [] (.reduce op (.lit (.arr xs))) = execReduceBuggyDefaultZero op (.arr xs)) := by
  intro hAll
  have h := hAll .rAdd []
  have hEval : evalExpr [] (.reduce .rAdd (.lit (.arr []))) = .err .emptyReduce := by decide
  have hBug : execReduceBuggyDefaultZero .rAdd (.arr []) = .ok (.int 0) := by decide
  rw [hEval, hBug] at h
  cases h

/-- Buggy Compiler 4: Lowering `letIn` via `store` without restoring outer lexical scope. -/
def compileExprBuggyLeakyLet : Expr → List Instr
  | .bin op lhs rhs => compileExprBuggyLeakyLet lhs ++ compileExprBuggyLeakyLet rhs ++ [.binOp op]
  | .letIn x rhs body => compileExpr rhs ++ [.store x] ++ compileExpr body
  | e => compileExpr e

def compileBuggyLeakyLet (p : Program) : NativeProg :=
  { inputVar := p.inputVar
    code := compileStmt p.body ++ compileExprBuggyLeakyLet p.retExpr }

/-- Negative Control 4: Omitting lexical scope restoration in `let` breaks shadowing parity. -/
theorem neg_ctrl_4_missing_let_restore_breaks_shadowing_parity :
    ¬ (∀ (fuel : Nat) (p : Program) (x : Val),
        eval fuel p x = run fuel (compileBuggyLeakyLet p) x) := by
  intro hAll
  let p : Program :=
    { inputVar := 0
      body := .skip
      retExpr := .bin .add (.letIn 0 (.lit (.int 100)) (.var 0)) (.var 0) }
  have h := hAll 5 p (.int 7)
  have hEval : eval 5 p (.int 7) = .ok (.int 107) := by decide
  have hBug : run 5 (compileBuggyLeakyLet p) (.int 7) = .ok (.int 200) := by decide
  rw [hEval, hBug] at h
  cases h

/-- Buggy `forRange` loop that re-evaluates `hiExpr` on every iteration instead of once. -/
def evalForBuggyReevalHi (fuel : Nat) (idxVar : Var) (hiExpr : Expr) (body : Stmt) :
    Nat → Int → Env → StmtRes
  | 0, _, _ => .err .outOfFuel
  | k + 1, cur, env =>
      match evalExpr env hiExpr with
      | .err err => .err err
      | .ok (.int hi) =>
          if cur < hi then
            match evalStmt fuel (envSet env idxVar (.int cur)) body with
            | .err err => .err err
            | .ok env' => evalForBuggyReevalHi fuel idxVar hiExpr body k (cur + 1) env'
          else
            .ok env
      | .ok _ => .err .typeErr

/-- Negative Control 5: Re-evaluating `for` upper bound on every iteration diverges when
    the loop body mutates a variable referenced in `hiExpr`. -/
theorem neg_ctrl_5_for_loop_reeval_bound_breaks_parity :
    ¬ (∀ (fuel : Nat) (env : Env) (idxVar : Var) (lo hi : Expr) (body : Stmt),
        evalStmt fuel env (.forRange idxVar lo hi body) =
          match evalExpr env lo with
          | .ok (.int loV) => evalForBuggyReevalHi fuel idxVar hi body fuel loV env
          | _ => .err .typeErr) := by
  intro hAll
  let env0 : Env := [(0, .int 3), (2, .int 0)]
  let body : Stmt :=
    .seq (.assign 0 (.lit (.int 1)))
         (.assign 2 (.bin .add (.var 2) (.lit (.int 1))))
  have h := hAll 10 env0 1 (.lit (.int 0)) (.var 0) body
  have hCanon :
      (match evalStmt 10 env0 (.forRange 1 (.lit (.int 0)) (.var 0) body) with
       | .ok e => evalExpr e (.var 2)
       | .err err => .err err) = .ok (.int 3) := by decide
  have hBug :
      (match evalForBuggyReevalHi 10 1 (.var 0) body 10 0 env0 with
       | .ok e => evalExpr e (.var 2)
       | .err err => .err err) = .ok (.int 1) := by decide
  simp only [evalExpr] at h
  rw [h] at hCanon
  rw [hBug] at hCanon
  cases hCanon

/-- Buggy native `while` execution that drains 2 units of fuel per iteration. -/
def execWhileBuggyDoubleFuel (cond : Expr) (body : Stmt) : Nat → Env → StmtRes
  | 0, _ => .err .outOfFuel
  | 1, _ => .err .outOfFuel
  | k + 2, env =>
      match evalExpr env cond with
      | .ok (.bool false) => .ok env
      | .ok (.bool true) =>
          match evalStmt k env body with
          | .err err => .err err
          | .ok env1 => execWhileBuggyDoubleFuel cond body k env1
      | .ok _ => .err .typeErr
      | .err err => .err err

/-- Negative Control 6: Mismatched `while` loop fuel consumption breaks termination parity. -/
theorem neg_ctrl_6_while_off_by_one_fuel_breaks_parity :
    ¬ (∀ (fuel : Nat) (env : Env) (cond : Expr) (body : Stmt),
        evalStmt fuel env (.whileLoop cond body) =
          execWhileBuggyDoubleFuel cond body fuel env) := by
  intro hAll
  let cond : Expr := .bin .lt (.var 0) (.lit (.int 1))
  let body : Stmt := .assign 0 (.bin .add (.var 0) (.lit (.int 1)))
  have h := hAll 2 [(0, .int 0)] cond body
  have hCanon : evalStmt 2 [(0, .int 0)] (.whileLoop cond body) =
      .ok [(0, .int 1), (0, .int 0)] := by decide
  have hBug : execWhileBuggyDoubleFuel cond body 2 [(0, .int 0)] = .err .outOfFuel := by decide
  rw [hCanon, hBug] at h
  cases h

-- ============================================================================
-- Section 10: Eight Executable `rfl` / `decide` Witnesses
-- ============================================================================

/-- Witness 1: Expression with `let`-shadowing and short-circuit `ite`. -/
def witnessExprProg : Program :=
  { inputVar := 0
    body := .skip
    retExpr :=
      .bin .add
        (.letIn 0 (.bin .mul (.var 0) (.lit (.int 10)))
          (.ite (.bin .lt (.lit (.int 0)) (.var 0))
                (.var 0)
                (.bin .div (.lit (.int 1)) (.lit (.int 0)))))
        (.var 0) }

theorem witness_1_expr_let_ite_parity :
    eval 10 witnessExprProg (.int 7) = .ok (.int 77) ∧
    run 10 (compile witnessExprProg) (.int 7) = .ok (.int 77) := by
  decide

/-- Witness 2: Unseeded non-associative `>< -` reduction `[10, 3, 2] >< - = 5`. -/
def witnessReduceSubProg : Program :=
  { inputVar := 0
    body := .skip
    retExpr := .reduce .rSub (.arrLit [.var 0, .lit (.int 3), .lit (.int 2)]) }

theorem witness_2_reduce_sub_parity :
    eval 10 witnessReduceSubProg (.int 10) = .ok (.int 5) ∧
    run 10 (compile witnessReduceSubProg) (.int 10) = .ok (.int 5) := by
  decide

/-- Witness 3: Seeded `>< *` reduction `[2, 3, 4] >< (5, *) = 120`. -/
def witnessReduceInitMulProg : Program :=
  { inputVar := 0
    body := .skip
    retExpr := .reduceInit .rMul (.var 0)
                 (.arrLit [.lit (.int 2), .lit (.int 3), .lit (.int 4)]) }

theorem witness_3_reduceInit_mul_parity :
    eval 10 witnessReduceInitMulProg (.int 5) = .ok (.int 120) ∧
    run 10 (compile witnessReduceInitMulProg) (.int 5) = .ok (.int 120) := by
  decide

/-- Witness 4: Empty unseeded `>< +` reduction fails closed with `Err.emptyReduce`. -/
def witnessEmptyReduceProg : Program :=
  { inputVar := 0
    body := .skip
    retExpr := .reduce .rAdd (.arrLit []) }

theorem witness_4_empty_reduce_error_parity :
    eval 10 witnessEmptyReduceProg (.int 0) = .err .emptyReduce ∧
    run 10 (compile witnessEmptyReduceProg) (.int 0) = .err .emptyReduce := by
  decide

/-- Witness 5: `while` loop computing triangular sum `1 + 2 + 3 + 4 + 5 = 15`. -/
def witnessWhileSumProg : Program :=
  { inputVar := 0
    body :=
      .seq (.assign 1 (.lit (.int 0)))
        (.whileLoop (.bin .lt (.lit (.int 0)) (.var 0))
          (.seq (.assign 1 (.bin .add (.var 1) (.var 0)))
                (.assign 0 (.bin .sub (.var 0) (.lit (.int 1))))))
    retExpr := .var 1 }

theorem witness_5_while_loop_sum_parity :
    eval 10 witnessWhileSumProg (.int 5) = .ok (.int 15) ∧
    run 10 (compile witnessWhileSumProg) (.int 5) = .ok (.int 15) := by
  decide

/-- Witness 6: `forRange` loop computing sum of squares `0^2 + 1^2 + 2^2 + 3^2 + 4^2 = 30`. -/
def witnessForSumSqProg : Program :=
  { inputVar := 0
    body :=
      .seq (.assign 2 (.lit (.int 0)))
        (.forRange 1 (.lit (.int 0)) (.var 0)
          (.assign 2 (.bin .add (.var 2) (.bin .mul (.var 1) (.var 1)))))
    retExpr := .var 2 }

theorem witness_6_forRange_sum_squares_parity :
    eval 10 witnessForSumSqProg (.int 5) = .ok (.int 30) ∧
    run 10 (compile witnessForSumSqProg) (.int 5) = .ok (.int 30) := by
  decide

/-- Witness 7: REPL session evaluation matches compiled native execution on `>< min` + assign. -/
def witnessReplProg : Program :=
  { inputVar := 0
    body := .assign 1 (.reduce .rMin (.arrLit [.var 0, .lit (.int 4), .lit (.int 9)]))
    retExpr := .bin .add (.var 1) (.lit (.int 100)) }

theorem witness_7_repl_compiled_parity :
    replEval 10 witnessReplProg (.int 2) = .ok (.int 102) ∧
    run 10 (compile witnessReplProg) (.int 2) = .ok (.int 102) := by
  decide

/-- Witness 8: Partial evaluation + compilation Futamura specialization witness. -/
theorem witness_8_pe_compile_futamura_parity :
    let σ : Env := [(1, .int 10)]
    let e : Expr := .bin .add (.reduce .rAdd (.arrLit [.var 1, .lit (.int 5)])) (.var 0)
    run 10 (compile { inputVar := 0, body := .skip, retExpr := peExpr σ e }) (.int 7) =
      .ok (.int 22) ∧
    evalExpr (σ ++ envSet [] 0 (.int 7)) e = .ok (.int 22) := by
  decide

-- ============================================================================
-- Section 11: Master Soundness Theorem & Zero-Trust Axiom Audit
-- ============================================================================

/-- **Master Futamura First Projection Soundness Theorem**:
    Combines exact interpreter-compiler equivalence (`eval(p, x) = run(compile(p), x)`),
    REPL-compiler equivalence, expression/`><` reduction/loop specialization parity,
    reduction split laws, and all six concrete negative-control refutations. -/
theorem futamura_first_projection_master_sound :
    -- (1) Exact Futamura First Projection: eval(p, x) = run(compile(p), x)
    (∀ (fuel : Nat) (p : Program) (x : Val),
      eval fuel p x = run fuel (compile p) x) ∧
    -- (2) Exact REPL-Compiler Equivalence
    (∀ (fuel : Nat) (p : Program) (x : Val),
      replEval fuel p x = run fuel (compile p) x) ∧
    -- (3) Exact stack-discipline expression & `><` reduction compilation soundness
    (∀ (fuel : Nat) (e : Expr) (env : Env) (stk : Stack),
      execCode fuel env stk (compileExpr e) =
        match evalExpr env e with
        | .ok v => .ok env (v :: stk)
        | .err err => .err err) ∧
    -- (4) Exact statement, `while`, and `forRange` loop compilation soundness
    (∀ (fuel : Nat) (s : Stmt) (env : Env) (stk : Stack),
      execCode fuel env stk (compileStmt s) =
        match evalStmt fuel env s with
        | .ok env' => .ok env' stk
        | .err err => .err err) ∧
    -- (5) Static partial evaluation + compilation Futamura equivalence
    (∀ (fuel : Nat) (inputVar : Var) (σ : Env) (e : Expr) (d : Val),
      run fuel (compile { inputVar := inputVar, body := .skip, retExpr := peExpr σ e }) d =
        evalExpr (σ ++ envSet [] inputVar d) e) ∧
    -- (6) `>< +` and `>< *` monoid split laws
    ((∀ init xs ys, foldReduce .rAdd init (xs ++ ys) =
        foldReduce .rAdd init xs + foldReduce .rAdd 0 ys) ∧
     (∀ init xs ys, foldReduce .rMul init (xs ++ ys) =
        foldReduce .rMul init xs * foldReduce .rMul 1 ys)) ∧
    -- (7) All six concrete negative-control refutations
    (¬ (∀ fuel p x, eval fuel p x = run fuel (compileBuggyEagerIte p) x) ∧
     ¬ (∀ op a rest, foldReduce op a rest = foldReduceBuggyRight op a rest) ∧
     ¬ (∀ op xs, evalExpr [] (.reduce op (.lit (.arr xs))) = execReduceBuggyDefaultZero op (.arr xs)) ∧
     ¬ (∀ fuel p x, eval fuel p x = run fuel (compileBuggyLeakyLet p) x) ∧
     ¬ (∀ fuel env idxVar lo hi body,
          evalStmt fuel env (.forRange idxVar lo hi body) =
            match evalExpr env lo with
            | .ok (.int loV) => evalForBuggyReevalHi fuel idxVar hi body fuel loV env
            | _ => .err .typeErr) ∧
     ¬ (∀ fuel env cond body,
          evalStmt fuel env (.whileLoop cond body) =
            execWhileBuggyDoubleFuel cond body fuel env)) :=
  ⟨futamura_first_projection_eq,
   repl_eq_compiled_native,
   execCode_compileExpr_sound,
   execCode_compileStmt_sound,
   futamura_pe_compile_eq,
   ⟨foldReduce_rAdd_split, foldReduce_rMul_split⟩,
   ⟨neg_ctrl_1_eager_ite_breaks_short_circuit_parity,
    neg_ctrl_2_wrong_reduce_direction_breaks_sub_parity,
    neg_ctrl_3_unseeded_empty_reduce_default_zero_breaks_parity,
    neg_ctrl_4_missing_let_restore_breaks_shadowing_parity,
    neg_ctrl_5_for_loop_reeval_bound_breaks_parity,
    neg_ctrl_6_while_off_by_one_fuel_breaks_parity⟩⟩

#print axioms futamura_first_projection_eq
#print axioms repl_eq_compiled_native
#print axioms futamura_pe_compile_eq
#print axioms futamura_first_projection_master_sound

end ZedVerify.FutamuraFirstProjectionInterpCompilerEqSound
