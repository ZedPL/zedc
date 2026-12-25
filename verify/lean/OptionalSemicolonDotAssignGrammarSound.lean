/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Unambiguous Optional-Semicolon Grammar (`if`/`for` vs Expression Forms),
  Hard Rejection of Empty `;` Statements, and Semantic Equivalence of
  Dot-Assigned Blocks vs Trailing Record Literals

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/OptionalSemicolonDotAssignGrammarSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — Lexical Tokens, Core AST, Block Forms & Decidable Equality
      - `VarId`, `FieldId`, `Token`, `Expr`, `Stmt`, `Block`, `BlockForm`
      - Structural `Expr`/`Stmt`/`Block` without any `emptyStmt` constructor
      - `stmtAllowsOptionalSemi`, `isBlockEndedExpr`, `stmtNeedsMandatorySemi`

    Part 2 — Unambiguous Grammar, Deterministic Parser & Canonical Emitter
      - `ParseError` (`emptyStatement`, `missingSemicolon`, `unexpectedToken`, ...)
      - Fuel-indexed total deterministic parser: `parseExpr`, `parseStmt`, `parseBlock`
      - Canonical token emitter `emitExpr`, `emitStmt`, `emitBlock` parameterized by `emitOptSemi`
      - Hard rejection of empty `;` statements at block start, mid-block, and double `;;`
      - Unambiguous optional `;` equivalence for non-bound `if`/`for` statements
      - Mandatory `;` enforcement on expression forms, `if..then..else`, and bound `if`/`for`
      - Round-trip parsing / emitter injectivity and optional-semicolon normalization invariance

    Part 3 — Canonical Sorted Records, Observable Traces, Constant-Time Leakage & Big-Step Semantics
      - `Val`, `Env`, `Trace`, `CtEvent`, `CtTrace`, `EvalOutcome`, `EvalRes`
      - `recLookup`, `recInsertSorted`, `recCanon`, `isSortedFields`, `noDupKeys`
      - Record algebra & extensionality (`recCanon_eq_of_lookup_eq`)
      - Big-step evaluators `evalExpr`, `evalFieldExprs`, `evalStmt`, `evalStmts`, `evalBlock`
      - Environment coincidence (`evalExpr_env_agree`, `evalFieldExprs_env_agree`) & frame lemmas
      - Sequential composition (`evalStmts_append`) preserving values, records, `Trace`, and `CtTrace`

    Part 4 — Dot-Assigned Blocks vs Trailing Record Literals: Semantic Equivalence & Round-Trip
      - `freeInExpr`, `freeInFieldExprs`, `fieldsNoDup`, `noFieldCapture`, `exposedNames`
      - `canSugarBlock`, `canDesugarBlock`, `fieldsToDotStmts`, `sugarBlock`, `desugarBlock`
      - `evalFieldExprs_eq_evalDotStmts` (lockstep simulation under `noFieldCapture`)
      - `dot_assign_trailing_record_equiv` (exact semantic equivalence: outcome, record, `Trace`, `CtTrace`)
      - `desugar_dot_assign_equiv` (reverse Form 2 -> Form 1 equivalence)
      - `desugar_after_sugar` (exact syntactic round-trip)
      - `pure_dot_fields_reorder_equiv` (order-independence of pure non-capturing dot-fields)
      - End-to-end parse-then-evaluate invariance under optional `;` toggle

    Part 5 — `@cryptosafe` Constant-Time Non-Interference & Transformation Preservation
      - `SecLevel`, `SecEnv`, `lowEquiv`, `isCryptoSafeExpr`, `isCryptoSafeStmt`, `isCryptoSafeBlock`
      - `cryptosafe_expr_noninterference` & `cryptosafe_block_noninterference`
      - `sugarBlock_preserves_cryptosafe` & `sugarBlock_preserves_ctTrace`
      - `optional_semi_preserves_ctTrace`

    Part 6 — Fail-Closed Negative Counterexample Witnesses (`¬ ...`)
      - Empty `;` at block start, mid-block, and double `;;` after `if`/`for`
      - Missing `;` on `if..then..else`, bound `x = if..`, dot-bound `.f = e`, and `exprStmt`
      - Dropping `noFieldCapture`, `fieldsNoDup`, `fields ≠ []`, `exposedNames = []`, purity, or `@cryptosafe`

    Part 7 — Kernel-Checked Executable Witnesses (`decide`/`rfl`) & Zero-Trust Kernel Audits

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/OptionalSemicolonDotAssignGrammarSound.lean
-/

namespace ZedVerify.OptionalSemicolonDotAssignGrammarSound

/-! ============================================================================
    Part 1: Lexical Tokens, Core AST, Block Forms & Decidable Equality
    ============================================================================ -/

/-- Variable identifier (canonical interned `Nat` symbol ID). -/
abbrev VarId := Nat

/-- Record / block exposed field identifier (canonical interned `Nat` key). -/
abbrev FieldId := Nat

/-- Surface lexical token alphabet for the Zed block, `if`/`for`, and dot-assign grammar. -/
inductive Token where
  | kwIf        : Token
  | kwThen      : Token
  | kwElse      : Token
  | kwFor       : Token
  | kwIn        : Token
  | kwReturn    : Token
  | kwEmit      : Token
  | kwTrap      : Token
  | kwCrypto    : Token
  | lBrace      : Token
  | rBrace      : Token
  | lParen      : Token
  | rParen      : Token
  | semi        : Token
  | dot         : Token
  | eq          : Token
  | colon       : Token
  | comma       : Token
  | plus        : Token
  | minus       : Token
  | eqEq        : Token
  | lt          : Token
  | ident       : VarId → Token
  | intLit      : Int → Token
  | boolLit     : Bool → Token
  deriving DecidableEq, Repr

/-- Core Zed surface expression AST.
    Separates expression-form `if c then a else b` (`ifThenElse`) from block-form
    `if c { ... } else { ... }` (`ifBlock`) and `for x in n { ... }` (`forBlock`). -/
inductive Expr where
  | litInt     : Int → Expr
  | litBool    : Bool → Expr
  | var        : VarId → Expr
  | add        : Expr → Expr → Expr
  | sub        : Expr → Expr → Expr
  | eqOp       : Expr → Expr → Expr
  | ltOp       : Expr → Expr → Expr
  | ifThenElse : Expr → Expr → Expr → Expr
  | fieldProj  : Expr → FieldId → Expr
  | recordLit  : List (FieldId × Expr) → Expr
  | emitExpr   : Nat → Expr → Expr
  | trapExpr   : Nat → Expr
  deriving Repr

/-- Core Zed block statement AST.
    Crucially, there is NO empty-statement constructor: bare `;` is unrepresentable
    and hard-rejected by the parser (`ParseError.emptyStatement`). -/
inductive Stmt where
  | localBind : VarId → Expr → Stmt
  | dotBind   : FieldId → Expr → Stmt
  | ifStmt    : Expr → List Stmt → Option Expr → Option (List Stmt × Option Expr) → Stmt
  | forStmt   : VarId → Expr → List Stmt → Option Expr → Stmt
  | exprStmt  : Expr → Stmt
  | retStmt   : Expr → Stmt
  deriving Repr

/-- A Zed `{ ... }` block: a sequence of statements, an optional trailing expression,
    and an optional `@cryptosafe` constant-time attribute. -/
structure Block where
  stmts      : List Stmt
  tail       : Option Expr
  cryptosafe : Bool := false
  deriving Repr

mutual
  /-- Decidable equality for `Expr`. -/
  def exprDecEq : (a b : Expr) → Decidable (a = b)
    | .litInt x, .litInt y =>
      match decEq x y with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
    | .litBool x, .litBool y =>
      match decEq x y with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
    | .var x, .var y =>
      match decEq x y with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
    | .add a1 a2, .add b1 b2 =>
      match exprDecEq a1 b1, exprDecEq a2 b2 with
      | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
      | isFalse h, _ => isFalse (by intro heq; injection heq with h1 _; exact h h1)
      | _, isFalse h => isFalse (by intro heq; injection heq with _ h2; exact h h2)
    | .sub a1 a2, .sub b1 b2 =>
      match exprDecEq a1 b1, exprDecEq a2 b2 with
      | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
      | isFalse h, _ => isFalse (by intro heq; injection heq with h1 _; exact h h1)
      | _, isFalse h => isFalse (by intro heq; injection heq with _ h2; exact h h2)
    | .eqOp a1 a2, .eqOp b1 b2 =>
      match exprDecEq a1 b1, exprDecEq a2 b2 with
      | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
      | isFalse h, _ => isFalse (by intro heq; injection heq with h1 _; exact h h1)
      | _, isFalse h => isFalse (by intro heq; injection heq with _ h2; exact h h2)
    | .ltOp a1 a2, .ltOp b1 b2 =>
      match exprDecEq a1 b1, exprDecEq a2 b2 with
      | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
      | isFalse h, _ => isFalse (by intro heq; injection heq with h1 _; exact h h1)
      | _, isFalse h => isFalse (by intro heq; injection heq with _ h2; exact h h2)
    | .ifThenElse c1 t1 e1, .ifThenElse c2 t2 e2 =>
      match exprDecEq c1 c2, exprDecEq t1 t2, exprDecEq e1 e2 with
      | isTrue h1, isTrue h2, isTrue h3 => isTrue (by subst h1; subst h2; subst h3; rfl)
      | isFalse h, _, _ => isFalse (by intro heq; injection heq with h1 _ _; exact h h1)
      | _, isFalse h, _ => isFalse (by intro heq; injection heq with _ h2 _; exact h h2)
      | _, _, isFalse h => isFalse (by intro heq; injection heq with _ _ h3; exact h h3)
    | .fieldProj e1 f1, .fieldProj e2 f2 =>
      match exprDecEq e1 e2, decEq f1 f2 with
      | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
      | isFalse h, _ => isFalse (by intro heq; injection heq with h1 _; exact h h1)
      | _, isFalse h => isFalse (by intro heq; injection heq with _ h2; exact h h2)
    | .recordLit fs1, .recordLit fs2 =>
      match fieldExprListDecEq fs1 fs2 with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
    | .emitExpr p1 e1, .emitExpr p2 e2 =>
      match decEq p1 p2, exprDecEq e1 e2 with
      | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
      | isFalse h, _ => isFalse (by intro heq; injection heq with h1 _; exact h h1)
      | _, isFalse h => isFalse (by intro heq; injection heq with _ h2; exact h h2)
    | .trapExpr c1, .trapExpr c2 =>
      match decEq c1 c2 with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
    | .litInt _, .litBool _ | .litInt _, .var _ | .litInt _, .add _ _ | .litInt _, .sub _ _
    | .litInt _, .eqOp _ _ | .litInt _, .ltOp _ _ | .litInt _, .ifThenElse _ _ _
    | .litInt _, .fieldProj _ _ | .litInt _, .recordLit _ | .litInt _, .emitExpr _ _ | .litInt _, .trapExpr _
    | .litBool _, .litInt _ | .litBool _, .var _ | .litBool _, .add _ _ | .litBool _, .sub _ _
    | .litBool _, .eqOp _ _ | .litBool _, .ltOp _ _ | .litBool _, .ifThenElse _ _ _
    | .litBool _, .fieldProj _ _ | .litBool _, .recordLit _ | .litBool _, .emitExpr _ _ | .litBool _, .trapExpr _
    | .var _, .litInt _ | .var _, .litBool _ | .var _, .add _ _ | .var _, .sub _ _
    | .var _, .eqOp _ _ | .var _, .ltOp _ _ | .var _, .ifThenElse _ _ _
    | .var _, .fieldProj _ _ | .var _, .recordLit _ | .var _, .emitExpr _ _ | .var _, .trapExpr _
    | .add _ _, .litInt _ | .add _ _, .litBool _ | .add _ _, .var _ | .add _ _, .sub _ _
    | .add _ _, .eqOp _ _ | .add _ _, .ltOp _ _ | .add _ _, .ifThenElse _ _ _
    | .add _ _, .fieldProj _ _ | .add _ _, .recordLit _ | .add _ _, .emitExpr _ _ | .add _ _, .trapExpr _
    | .sub _ _, .litInt _ | .sub _ _, .litBool _ | .sub _ _, .var _ | .sub _ _, .add _ _
    | .sub _ _, .eqOp _ _ | .sub _ _, .ltOp _ _ | .sub _ _, .ifThenElse _ _ _
    | .sub _ _, .fieldProj _ _ | .sub _ _, .recordLit _ | .sub _ _, .emitExpr _ _ | .sub _ _, .trapExpr _
    | .eqOp _ _, .litInt _ | .eqOp _ _, .litBool _ | .eqOp _ _, .var _ | .eqOp _ _, .add _ _
    | .eqOp _ _, .sub _ _ | .eqOp _ _, .ltOp _ _ | .eqOp _ _, .ifThenElse _ _ _
    | .eqOp _ _, .fieldProj _ _ | .eqOp _ _, .recordLit _ | .eqOp _ _, .emitExpr _ _ | .eqOp _ _, .trapExpr _
    | .ltOp _ _, .litInt _ | .ltOp _ _, .litBool _ | .ltOp _ _, .var _ | .ltOp _ _, .add _ _
    | .ltOp _ _, .sub _ _ | .ltOp _ _, .eqOp _ _ | .ltOp _ _, .ifThenElse _ _ _
    | .ltOp _ _, .fieldProj _ _ | .ltOp _ _, .recordLit _ | .ltOp _ _, .emitExpr _ _ | .ltOp _ _, .trapExpr _
    | .ifThenElse _ _ _, .litInt _ | .ifThenElse _ _ _, .litBool _ | .ifThenElse _ _ _, .var _
    | .ifThenElse _ _ _, .add _ _ | .ifThenElse _ _ _, .sub _ _ | .ifThenElse _ _ _, .eqOp _ _
    | .ifThenElse _ _ _, .ltOp _ _ | .ifThenElse _ _ _, .fieldProj _ _ | .ifThenElse _ _ _, .recordLit _
    | .ifThenElse _ _ _, .emitExpr _ _ | .ifThenElse _ _ _, .trapExpr _
    | .fieldProj _ _, .litInt _ | .fieldProj _ _, .litBool _ | .fieldProj _ _, .var _
    | .fieldProj _ _, .add _ _ | .fieldProj _ _, .sub _ _ | .fieldProj _ _, .eqOp _ _
    | .fieldProj _ _, .ltOp _ _ | .fieldProj _ _, .ifThenElse _ _ _ | .fieldProj _ _, .recordLit _
    | .fieldProj _ _, .emitExpr _ _ | .fieldProj _ _, .trapExpr _
    | .recordLit _, .litInt _ | .recordLit _, .litBool _ | .recordLit _, .var _
    | .recordLit _, .add _ _ | .recordLit _, .sub _ _ | .recordLit _, .eqOp _ _
    | .recordLit _, .ltOp _ _ | .recordLit _, .ifThenElse _ _ _ | .recordLit _, .fieldProj _ _
    | .recordLit _, .emitExpr _ _ | .recordLit _, .trapExpr _
    | .emitExpr _ _, .litInt _ | .emitExpr _ _, .litBool _ | .emitExpr _ _, .var _
    | .emitExpr _ _, .add _ _ | .emitExpr _ _, .sub _ _ | .emitExpr _ _, .eqOp _ _
    | .emitExpr _ _, .ltOp _ _ | .emitExpr _ _, .ifThenElse _ _ _ | .emitExpr _ _, .fieldProj _ _
    | .emitExpr _ _, .recordLit _ | .emitExpr _ _, .trapExpr _
    | .trapExpr _, .litInt _ | .trapExpr _, .litBool _ | .trapExpr _, .var _
    | .trapExpr _, .add _ _ | .trapExpr _, .sub _ _ | .trapExpr _, .eqOp _ _
    | .trapExpr _, .ltOp _ _ | .trapExpr _, .ifThenElse _ _ _ | .trapExpr _, .fieldProj _ _
    | .trapExpr _, .recordLit _ | .trapExpr _, .emitExpr _ _ =>
      isFalse ((by intro h; cases h))

  /-- Decidable equality for field-expression lists. -/
  def fieldExprListDecEq : (a b : List (FieldId × Expr)) → Decidable (a = b)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse ((by intro h; cases h))
    | _ :: _, [] => isFalse ((by intro h; cases h))
    | (k1, e1) :: t1, (k2, e2) :: t2 =>
      match decEq k1 k2, exprDecEq e1 e2, fieldExprListDecEq t1 t2 with
      | isTrue h1, isTrue h2, isTrue h3 => isTrue (by subst h1; subst h2; subst h3; rfl)
      | isFalse h, _, _ => isFalse (by intro heq; injection heq with hp _; injection hp with hk _; exact h hk)
      | _, isFalse h, _ => isFalse (by intro heq; injection heq with hp _; injection hp with _ he; exact h he)
      | _, _, isFalse h => isFalse (by intro heq; injection heq with _ ht; exact h ht)
end

instance : DecidableEq Expr := exprDecEq

mutual
  /-- Decidable equality for `Stmt`. -/
  def stmtDecEq : (a b : Stmt) → Decidable (a = b)
    | .localBind x1 e1, .localBind x2 e2 =>
      match decEq x1 x2, decEq e1 e2 with
      | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
      | isFalse h, _ => isFalse (by intro heq; injection heq with h1 _; exact h h1)
      | _, isFalse h => isFalse (by intro heq; injection heq with _ h2; exact h h2)
    | .dotBind f1 e1, .dotBind f2 e2 =>
      match decEq f1 f2, decEq e1 e2 with
      | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
      | isFalse h, _ => isFalse (by intro heq; injection heq with h1 _; exact h h1)
      | _, isFalse h => isFalse (by intro heq; injection heq with _ h2; exact h h2)
    | .ifStmt c1 s1 t1 o1, .ifStmt c2 s2 t2 o2 =>
      match decEq c1 c2, stmtListDecEq s1 s2, decEq t1 t2, optBlockBodyDecEq o1 o2 with
      | isTrue h1, isTrue h2, isTrue h3, isTrue h4 =>
        isTrue (by subst h1; subst h2; subst h3; subst h4; rfl)
      | isFalse h, _, _, _ => isFalse (by intro heq; injection heq with h1 _ _ _; exact h h1)
      | _, isFalse h, _, _ => isFalse (by intro heq; injection heq with _ h2 _ _; exact h h2)
      | _, _, isFalse h, _ => isFalse (by intro heq; injection heq with _ _ h3 _; exact h h3)
      | _, _, _, isFalse h => isFalse (by intro heq; injection heq with _ _ _ h4; exact h h4)
    | .forStmt x1 it1 s1 t1, .forStmt x2 it2 s2 t2 =>
      match decEq x1 x2, decEq it1 it2, stmtListDecEq s1 s2, decEq t1 t2 with
      | isTrue h1, isTrue h2, isTrue h3, isTrue h4 =>
        isTrue (by subst h1; subst h2; subst h3; subst h4; rfl)
      | isFalse h, _, _, _ => isFalse (by intro heq; injection heq with h1 _ _ _; exact h h1)
      | _, isFalse h, _, _ => isFalse (by intro heq; injection heq with _ h2 _ _; exact h h2)
      | _, _, isFalse h, _ => isFalse (by intro heq; injection heq with _ _ h3 _; exact h h3)
      | _, _, _, isFalse h => isFalse (by intro heq; injection heq with _ _ _ h4; exact h h4)
    | .exprStmt e1, .exprStmt e2 =>
      match decEq e1 e2 with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
    | .retStmt e1, .retStmt e2 =>
      match decEq e1 e2 with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
    | .localBind _ _, .dotBind _ _ | .localBind _ _, .ifStmt _ _ _ _
    | .localBind _ _, .forStmt _ _ _ _ | .localBind _ _, .exprStmt _ | .localBind _ _, .retStmt _
    | .dotBind _ _, .localBind _ _ | .dotBind _ _, .ifStmt _ _ _ _
    | .dotBind _ _, .forStmt _ _ _ _ | .dotBind _ _, .exprStmt _ | .dotBind _ _, .retStmt _
    | .ifStmt _ _ _ _, .localBind _ _ | .ifStmt _ _ _ _, .dotBind _ _
    | .ifStmt _ _ _ _, .forStmt _ _ _ _ | .ifStmt _ _ _ _, .exprStmt _ | .ifStmt _ _ _ _, .retStmt _
    | .forStmt _ _ _ _, .localBind _ _ | .forStmt _ _ _ _, .dotBind _ _
    | .forStmt _ _ _ _, .ifStmt _ _ _ _ | .forStmt _ _ _ _, .exprStmt _ | .forStmt _ _ _ _, .retStmt _
    | .exprStmt _, .localBind _ _ | .exprStmt _, .dotBind _ _
    | .exprStmt _, .ifStmt _ _ _ _ | .exprStmt _, .forStmt _ _ _ _ | .exprStmt _, .retStmt _
    | .retStmt _, .localBind _ _ | .retStmt _, .dotBind _ _
    | .retStmt _, .ifStmt _ _ _ _ | .retStmt _, .forStmt _ _ _ _ | .retStmt _, .exprStmt _ =>
      isFalse ((by intro h; cases h))

  /-- Decidable equality for `List Stmt`. -/
  def stmtListDecEq : (a b : List Stmt) → Decidable (a = b)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse ((by intro h; cases h))
    | _ :: _, [] => isFalse ((by intro h; cases h))
    | s1 :: t1, s2 :: t2 =>
      match stmtDecEq s1 s2, stmtListDecEq t1 t2 with
      | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
      | isFalse h, _ => isFalse (by intro heq; injection heq with hs _; exact h hs)
      | _, isFalse h => isFalse (by intro heq; injection heq with _ ht; exact h ht)

  /-- Decidable equality for optional `else` block bodies. -/
  def optBlockBodyDecEq : (a b : Option (List Stmt × Option Expr)) → Decidable (a = b)
    | none, none => isTrue rfl
    | none, some _ => isFalse ((by intro h; cases h))
    | some _, none => isFalse ((by intro h; cases h))
    | some (s1, t1), some (s2, t2) =>
      match stmtListDecEq s1 s2, decEq t1 t2 with
      | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
      | isFalse h, _ => isFalse (by intro heq; injection heq with hp; injection hp with hs _; exact h hs)
      | _, isFalse h => isFalse (by intro heq; injection heq with hp; injection hp with _ ht; exact h ht)
end

instance : DecidableEq Stmt := stmtDecEq

instance : DecidableEq Block := fun a b =>
  match decEq a.stmts b.stmts, decEq a.tail b.tail, decEq a.cryptosafe b.cryptosafe with
  | isTrue h1, isTrue h2, isTrue h3 =>
    isTrue (by cases a; cases b; simp only at h1 h2 h3; subst h1; subst h2; subst h3; rfl)
  | isFalse h, _, _ => isFalse (by intro heq; apply h; rw [heq])
  | _, isFalse h, _ => isFalse (by intro heq; apply h; rw [heq])
  | _, _, isFalse h => isFalse (by intro heq; apply h; rw [heq])

/-- Zed four-form block classification (`BlockForm`). -/
inductive BlockForm where
  | form0Empty        : BlockForm
  | form1BareExpr     : BlockForm
  | form2ExposedDot   : List FieldId → BlockForm
  | form3MixedTail    : List FieldId → BlockForm
  | errBareWithExpose : BlockForm
  | errDupField       : BlockForm
  deriving DecidableEq, Repr

/-- Predicate identifying non-bound control statements (`if`/`for`) whose trailing `;`
    is optional in the Zed surface grammar. -/
def stmtAllowsOptionalSemi : Stmt → Bool
  | .ifStmt _ _ _ _ => true
  | .forStmt _ _ _ _ => true
  | .localBind _ _ => false
  | .dotBind _ _ => false
  | .exprStmt _ => false
  | .retStmt _ => false

/-- Predicate identifying statements that require a mandatory `;` when followed by
    another block item (all expression statements, returns, local bindings, and dot bindings). -/
def stmtRequiresMandatorySemi (s : Stmt) : Bool :=
  !(stmtAllowsOptionalSemi s)

/-- Partition theorem: every statement either allows an optional `;` (non-bound `if`/`for`)
    or requires a mandatory `;` (never both, never neither). -/
theorem stmt_semi_partition (s : Stmt) :
    stmtAllowsOptionalSemi s = true ↔ stmtRequiresMandatorySemi s = false := by
  cases s <;> simp [stmtAllowsOptionalSemi, stmtRequiresMandatorySemi]

/-- Non-bound `if` statements allow an optional semicolon. -/
theorem ifStmt_allows_optional_semi (c : Expr) (ts : List Stmt) (tt : Option Expr)
    (eb : Option (List Stmt × Option Expr)) :
    stmtAllowsOptionalSemi (.ifStmt c ts tt eb) = true := rfl

/-- Non-bound `for` statements allow an optional semicolon. -/
theorem forStmt_allows_optional_semi (x : VarId) (it : Expr) (bs : List Stmt) (bt : Option Expr) :
    stmtAllowsOptionalSemi (.forStmt x it bs bt) = true := rfl

/-- Expression statements (including `if..then..else`) require a mandatory semicolon. -/
theorem exprStmt_requires_mandatory_semi (e : Expr) :
    stmtRequiresMandatorySemi (.exprStmt e) = true := rfl

/-- Local bindings require a mandatory semicolon before subsequent items. -/
theorem localBind_requires_mandatory_semi (x : VarId) (e : Expr) :
    stmtRequiresMandatorySemi (.localBind x e) = true := rfl

/-- Dot-assigned bindings require a mandatory semicolon before subsequent items. -/
theorem dotBind_requires_mandatory_semi (f : FieldId) (e : Expr) :
    stmtRequiresMandatorySemi (.dotBind f e) = true := rfl

/-- Return statements require a mandatory semicolon. -/
theorem retStmt_requires_mandatory_semi (e : Expr) :
    stmtRequiresMandatorySemi (.retStmt e) = true := rfl

/-! ============================================================================
    Part 2: Unambiguous Grammar, Deterministic Parser & Canonical Emitter
    ============================================================================ -/

/-- Structured parse errors enforcing fail-closed grammar guarantees. -/
inductive ParseError where
  | emptyStatement   : ParseError  -- Hard rejection of empty `;` statements
  | missingSemicolon : ParseError  -- Missing mandatory `;` on expression/binding/return forms
  | unexpectedToken  : ParseError  -- Token does not match expected production
  | unclosedBrace    : ParseError  -- Missing closing `}`
  | fuelExhausted    : ParseError  -- Bounded recursion fuel exhausted
  deriving DecidableEq, Repr

/-- Deterministic parse outcome returning either a value + remaining token stream or a `ParseError`. -/
inductive ParseRes (α : Type) where
  | ok  : α → List Token → ParseRes α
  | err : ParseError → ParseRes α
  deriving DecidableEq, Repr

/-- Helper: consume a single expected token or fail with `errKind`. -/
def expectTok (expected : Token) (errKind : ParseError) : List Token → ParseRes Unit
  | t :: rest => if t = expected then .ok () rest else .err errKind
  | []        => .err errKind

/-- Helper: consume at most ONE optional semicolon (used ONLY after non-bound `if`/`for`).
    A second consecutive `;` is intentionally left in the stream so the next item
    triggers `ParseError.emptyStatement`. -/
def consumeAtMostOneSemi : List Token → List Token
  | .semi :: rest => rest
  | ts            => ts

/-- Consuming at most one semicolon on a double-semicolon stream leaves a leading `;`. -/
theorem consumeAtMostOneSemi_double_semi (rest : List Token) :
    consumeAtMostOneSemi (.semi :: .semi :: rest) = .semi :: rest := rfl

/-- Consuming at most one semicolon on a single-semicolon stream drops that `;`. -/
theorem consumeAtMostOneSemi_single_semi (rest : List Token) :
    consumeAtMostOneSemi (.semi :: rest) = rest := rfl

/-- Consuming at most one semicolon when the next token is not `;` is the identity. -/
theorem consumeAtMostOneSemi_non_semi (t : Token) (rest : List Token) (h : t ≠ .semi) :
    consumeAtMostOneSemi (t :: rest) = t :: rest := by
  cases t <;> first | exact absurd rfl h | rfl

/-- Fuel-indexed total LL(k) recursive-descent parser for Zed expressions, record fields,
    block item sequences, and blocks.
    Key invariants encoded directly in the grammar rules:
    1. Empty `;` at the start of any block item is hard-rejected with `ParseError.emptyStatement`.
    2. Non-bound `if c { ... } (else { ... })?` and `for x in e { ... }` accept at most one
       optional `;`; a second `;` triggers `ParseError.emptyStatement`.
    3. Expression-form `if c then a else b`, general expressions, `return e`, `x = e`, and
       `.f = e` require a mandatory `;` whenever followed by another block item. -/
def parseExprFuel : Nat → List Token → ParseRes Expr
  | 0, _ => .err .fuelExhausted
  | fuel + 1, ts =>
    match ts with
    | .intLit n :: rest => .ok (.litInt n) rest
    | .boolLit b :: rest => .ok (.litBool b) rest
    | .ident x :: rest => .ok (.var x) rest
    | .kwTrap :: .intLit n :: rest => .ok (.trapExpr n.toNat) rest
    | .kwEmit :: .intLit p :: rest =>
      match parseExprFuel fuel rest with
      | .ok e rest1 => .ok (.emitExpr p.toNat e) rest1
      | .err e => .err e
    | .kwIf :: rest =>
      match parseExprFuel fuel rest with
      | .ok cond (.kwThen :: rest1) =>
        match parseExprFuel fuel rest1 with
        | .ok tBranch (.kwElse :: rest2) =>
          match parseExprFuel fuel rest2 with
          | .ok eBranch rest3 => .ok (.ifThenElse cond tBranch eBranch) rest3
          | .err e => .err e
        | .ok _ _ => .err .unexpectedToken
        | .err e => .err e
      | .ok _ _ => .err .unexpectedToken
      | .err e => .err e
    | .lParen :: rest =>
      match parseExprFuel fuel rest with
      | .ok lhs (.plus :: rest1) =>
        match parseExprFuel fuel rest1 with
        | .ok rhs (.rParen :: rest2) => .ok (.add lhs rhs) rest2
        | .ok _ _ => .err .unexpectedToken
        | .err e => .err e
      | .ok lhs (.minus :: rest1) =>
        match parseExprFuel fuel rest1 with
        | .ok rhs (.rParen :: rest2) => .ok (.sub lhs rhs) rest2
        | .ok _ _ => .err .unexpectedToken
        | .err e => .err e
      | .ok lhs (.eqEq :: rest1) =>
        match parseExprFuel fuel rest1 with
        | .ok rhs (.rParen :: rest2) => .ok (.eqOp lhs rhs) rest2
        | .ok _ _ => .err .unexpectedToken
        | .err e => .err e
      | .ok lhs (.lt :: rest1) =>
        match parseExprFuel fuel rest1 with
        | .ok rhs (.rParen :: rest2) => .ok (.ltOp lhs rhs) rest2
        | .ok _ _ => .err .unexpectedToken
        | .err e => .err e
      | .ok lhs (.dot :: .ident f :: .rParen :: rest1) =>
        .ok (.fieldProj lhs f) rest1
      | .ok _ _ => .err .unexpectedToken
      | .err e => .err e
    | .lBrace :: .rBrace :: rest =>
      .ok (.recordLit []) rest
    | .lBrace :: rest =>
      match parseRecordFieldsFuel fuel rest with
      | .ok fs (.rBrace :: rest1) => .ok (.recordLit fs) rest1
      | .ok _ _ => .err .unclosedBrace
      | .err e => .err e
    | _ => .err .unexpectedToken
where
  /-- Parse comma-separated `field: expr` entries inside a record literal `{ ... }`. -/
  parseRecordFieldsFuel : Nat → List Token → ParseRes (List (FieldId × Expr))
    | 0, _ => .err .fuelExhausted
    | fuel + 1, ts =>
      match ts with
      | .ident f :: .colon :: rest =>
        match parseExprFuel fuel rest with
        | .ok e (.comma :: rest1) =>
          match parseRecordFieldsFuel fuel rest1 with
          | .ok more rest2 => .ok ((f, e) :: more) rest2
          | .err err => .err err
        | .ok e rest1 => .ok [(f, e)] rest1
        | .err err => .err err
      | _ => .err .unexpectedToken

/-- Parse a sequence of block items until `}` (leaving `}` in the remaining stream).
    Enforces:
    - Hard rejection of empty `;` (`ParseError.emptyStatement`).
    - Optional `;` after non-bound `if`/`for` statements (at most one `;`).
    - Mandatory `;` after expression forms (`if..then..else`, general exprs), `return`,
      local bindings `x = e`, and dot bindings `.f = e` whenever followed by another item. -/
def parseBlockItemsFuel : Nat → List Token → ParseRes (List Stmt × Option Expr)
  | 0, _ => .err .fuelExhausted
  | fuel + 1, ts =>
    match ts with
    | [] => .err .unclosedBrace
    | .rBrace :: _ => .ok ([], none) ts
    | .semi :: _ => .err .emptyStatement
    | .kwReturn :: rest =>
      match parseExprFuel fuel rest with
      | .ok e (.semi :: rest1) =>
        match parseBlockItemsFuel fuel rest1 with
        | .ok (ss, tl) rest2 => .ok (.retStmt e :: ss, tl) rest2
        | .err err => .err err
      | .ok _ _ => .err .missingSemicolon
      | .err err => .err err
    | .kwFor :: .ident x :: .kwIn :: rest =>
      match parseExprFuel fuel rest with
      | .ok iter (.lBrace :: rest1) =>
        match parseBlockItemsFuel fuel rest1 with
        | .ok (bs, bt) (.rBrace :: rest2) =>
          let restAfterOptSemi := consumeAtMostOneSemi rest2
          match parseBlockItemsFuel fuel restAfterOptSemi with
          | .ok (ss, tl) rest3 => .ok (.forStmt x iter bs bt :: ss, tl) rest3
          | .err err => .err err
        | .ok _ _ => .err .unclosedBrace
        | .err err => .err err
      | .ok _ _ => .err .unexpectedToken
      | .err err => .err err
    | .kwIf :: rest =>
      match parseExprFuel fuel rest with
      | .ok cond (.lBrace :: rest1) =>
        -- Non-bound `if` statement: `;` after closing `}` is OPTIONAL (at most one `;`).
        match parseBlockItemsFuel fuel rest1 with
        | .ok (ts1, tt1) (.rBrace :: .kwElse :: .lBrace :: rest2) =>
          match parseBlockItemsFuel fuel rest2 with
          | .ok (es1, et1) (.rBrace :: rest3) =>
            let restAfterOptSemi := consumeAtMostOneSemi rest3
            match parseBlockItemsFuel fuel restAfterOptSemi with
            | .ok (ss, tl) rest4 =>
              .ok (.ifStmt cond ts1 tt1 (some (es1, et1)) :: ss, tl) rest4
            | .err err => .err err
          | .ok _ _ => .err .unclosedBrace
          | .err err => .err err
        | .ok (ts1, tt1) (.rBrace :: rest2) =>
          let restAfterOptSemi := consumeAtMostOneSemi rest2
          match parseBlockItemsFuel fuel restAfterOptSemi with
          | .ok (ss, tl) rest3 =>
            .ok (.ifStmt cond ts1 tt1 none :: ss, tl) rest3
          | .err err => .err err
        | .ok _ _ => .err .unclosedBrace
        | .err err => .err err
      | .ok cond (.kwThen :: rest1) =>
        -- Expression-form `if c then a else b`: `;` is MANDATORY unless trailing before `}`.
        match parseExprFuel fuel rest1 with
        | .ok tBranch (.kwElse :: rest2) =>
          match parseExprFuel fuel rest2 with
          | .ok eBranch (.semi :: rest3) =>
            match parseBlockItemsFuel fuel rest3 with
            | .ok (ss, tl) rest4 =>
              .ok (.exprStmt (.ifThenElse cond tBranch eBranch) :: ss, tl) rest4
            | .err err => .err err
          | .ok eBranch (.rBrace :: rest3) =>
            .ok ([], some (.ifThenElse cond tBranch eBranch)) (.rBrace :: rest3)
          | .ok _ _ => .err .missingSemicolon
          | .err err => .err err
        | .ok _ _ => .err .unexpectedToken
        | .err err => .err err
      | .ok _ _ => .err .unexpectedToken
      | .err err => .err err
    | .dot :: .ident f :: .eq :: rest =>
      -- Dot-assigned field binding `.f = e;`: mandatory `;` before any subsequent item.
      match parseExprFuel fuel rest with
      | .ok e (.semi :: rest1) =>
        match parseBlockItemsFuel fuel rest1 with
        | .ok (ss, tl) rest2 => .ok (.dotBind f e :: ss, tl) rest2
        | .err err => .err err
      | .ok _ _ => .err .missingSemicolon
      | .err err => .err err
    | .ident x :: .eq :: rest =>
      -- Local binding `x = e;`: mandatory `;` before any subsequent item.
      match parseExprFuel fuel rest with
      | .ok e (.semi :: rest1) =>
        match parseBlockItemsFuel fuel rest1 with
        | .ok (ss, tl) rest2 => .ok (.localBind x e :: ss, tl) rest2
        | .err err => .err err
      | .ok _ _ => .err .missingSemicolon
      | .err err => .err err
    | _ =>
      -- General expression item: `;` -> `exprStmt`, `}` -> trailing expression, else `missingSemicolon`.
      match parseExprFuel fuel ts with
      | .ok e (.semi :: rest1) =>
        match parseBlockItemsFuel fuel rest1 with
        | .ok (ss, tl) rest2 => .ok (.exprStmt e :: ss, tl) rest2
        | .err err => .err err
      | .ok e (.rBrace :: rest1) =>
        .ok ([], some e) (.rBrace :: rest1)
      | .ok _ _ => .err .missingSemicolon
      | .err err => .err err

/-- Parse a complete top-level block `(@cryptosafe)? '{' items '}'`. -/
def parseBlock (fuel : Nat) (ts : List Token) : ParseRes Block :=
  match ts with
  | .kwCrypto :: .lBrace :: rest =>
    match parseBlockItemsFuel fuel rest with
    | .ok (ss, tl) (.rBrace :: rest1) => .ok { stmts := ss, tail := tl, cryptosafe := true } rest1
    | .ok _ _ => .err .unclosedBrace
    | .err err => .err err
  | .lBrace :: rest =>
    match parseBlockItemsFuel fuel rest with
    | .ok (ss, tl) (.rBrace :: rest1) => .ok { stmts := ss, tail := tl, cryptosafe := false } rest1
    | .ok _ _ => .err .unclosedBrace
    | .err err => .err err
  | _ => .err .unexpectedToken

/-- Canonical token emitter for expressions. -/
def emitExpr : Expr → List Token
  | .litInt n => [.intLit n]
  | .litBool b => [.boolLit b]
  | .var x => [.ident x]
  | .add a b => [.lParen] ++ emitExpr a ++ [.plus] ++ emitExpr b ++ [.rParen]
  | .sub a b => [.lParen] ++ emitExpr a ++ [.minus] ++ emitExpr b ++ [.rParen]
  | .eqOp a b => [.lParen] ++ emitExpr a ++ [.eqEq] ++ emitExpr b ++ [.rParen]
  | .ltOp a b => [.lParen] ++ emitExpr a ++ [.lt] ++ emitExpr b ++ [.rParen]
  | .ifThenElse c t e => [.kwIf] ++ emitExpr c ++ [.kwThen] ++ emitExpr t ++ [.kwElse] ++ emitExpr e
  | .fieldProj e f => [.lParen] ++ emitExpr e ++ [.dot, .ident f, .rParen]
  | .recordLit fs => [.lBrace] ++ emitRecordFields fs ++ [.rBrace]
  | .emitExpr p e => [.kwEmit, .intLit (Int.ofNat p)] ++ emitExpr e
  | .trapExpr c => [.kwTrap, .intLit (Int.ofNat c)]
where
  /-- Emit comma-separated `field: expr` entries. -/
  emitRecordFields : List (FieldId × Expr) → List Token
    | [] => []
    | [(f, e)] => [.ident f, .colon] ++ emitExpr e
    | (f, e) :: more => [.ident f, .colon] ++ emitExpr e ++ [.comma] ++ emitRecordFields more

/-- Canonical token emitter for statements, parameterized by `emitOptSemi : Bool`
    controlling whether optional `;` is emitted after non-bound `if`/`for` statements. -/
def emitStmt (emitOptSemi : Bool) : Stmt → List Token
  | .localBind x e => [.ident x, .eq] ++ emitExpr e ++ [.semi]
  | .dotBind f e => [.dot, .ident f, .eq] ++ emitExpr e ++ [.semi]
  | .ifStmt c ts tt eb =>
    let thenToks := [.kwIf] ++ emitExpr c ++ [.lBrace] ++ emitItems emitOptSemi ts tt ++ [.rBrace]
    let elseToks := match eb with
      | none => []
      | some (es, et) => [.kwElse, .lBrace] ++ emitItems emitOptSemi es et ++ [.rBrace]
    let optSemi := if emitOptSemi then [.semi] else []
    thenToks ++ elseToks ++ optSemi
  | .forStmt x it bs bt =>
    let optSemi := if emitOptSemi then [.semi] else []
    [.kwFor, .ident x, .kwIn] ++ emitExpr it ++ [.lBrace] ++ emitItems emitOptSemi bs bt ++ [.rBrace] ++ optSemi
  | .exprStmt e => emitExpr e ++ [.semi]
  | .retStmt e => [.kwReturn] ++ emitExpr e ++ [.semi]
where
  /-- Emit a list of statements followed by an optional trailing expression. -/
  emitItems (emitOptSemi : Bool) : List Stmt → Option Expr → List Token
    | [], none => []
    | [], some e => emitExpr e
    | s :: ss, tl => emitStmt emitOptSemi s ++ emitItems emitOptSemi ss tl

/-- Canonical token emitter for a complete block. -/
def emitBlock (emitOptSemi : Bool) (b : Block) : List Token :=
  let prefixToks := if b.cryptosafe then [.kwCrypto, .lBrace] else [.lBrace]
  prefixToks ++ emitStmt.emitItems emitOptSemi b.stmts b.tail ++ [.rBrace]

/-! ### Part 2 Core Grammar Soundness Theorems -/

/-- Theorem 2.1 (Functional Determinism): the parser is completely deterministic;
    any two parses of the same token stream at the same fuel produce the exact same result. -/
theorem parser_deterministic (fuel : Nat) (ts : List Token) (r1 r2 : ParseRes Block)
    (h1 : parseBlock fuel ts = r1) (h2 : parseBlock fuel ts = r2) : r1 = r2 := by
  rw [← h1, ← h2]

/-- Theorem 2.2 (Hard Rejection of Empty `;` at Item Start):
    For any positive fuel and any remaining tokens, a leading `;` at block item start
    is unconditionally rejected with `ParseError.emptyStatement`. -/
theorem empty_semi_hard_rejected (fuel : Nat) (rest : List Token) :
    parseBlockItemsFuel (fuel + 1) (.semi :: rest) = .err .emptyStatement := rfl

/-- Theorem 2.3 (Hard Rejection of Empty `;` at Block Start):
    A block starting with `{ ; ... }` is unconditionally rejected with `ParseError.emptyStatement`. -/
theorem empty_semi_at_block_start_rejected (fuel : Nat) (rest : List Token) :
    parseBlock (fuel + 1) (.lBrace :: .semi :: rest) = .err .emptyStatement := rfl

/-- Theorem 2.4 (Hard Rejection of Empty `;` in `@cryptosafe` Block Start):
    A `@cryptosafe` block starting with `@cryptosafe { ; ... }` is hard-rejected. -/
theorem empty_semi_at_cryptosafe_block_start_rejected (fuel : Nat) (rest : List Token) :
    parseBlock (fuel + 1) (.kwCrypto :: .lBrace :: .semi :: rest) = .err .emptyStatement := rfl

/-- Theorem 2.5 (Hard Rejection of Empty `;` After Any Statement):
    If a leading statement `s` parses cleanly and leaves `.semi :: rest` at the start
    of the next item (e.g., `x = 1;;`), the block item parser fails closed with
    `ParseError.emptyStatement`. -/
theorem double_semi_after_local_bind_rejected (fuel : Nat) (x : VarId) (n : Int) (rest : List Token) :
    parseBlockItemsFuel (fuel + 2) (.ident x :: .eq :: .intLit n :: .semi :: .semi :: rest) =
      .err .emptyStatement := rfl

/-- Theorem 2.6 (Hard Rejection of Double `;;` After Dot-Assigned Binding):
    `.f = n;;` fails closed with `ParseError.emptyStatement`. -/
theorem double_semi_after_dot_bind_rejected (fuel : Nat) (f : FieldId) (n : Int) (rest : List Token) :
    parseBlockItemsFuel (fuel + 2) (.dot :: .ident f :: .eq :: .intLit n :: .semi :: .semi :: rest) =
      .err .emptyStatement := rfl

/-- Theorem 2.7 (Hard Rejection of Double `;;` After Non-Bound `if` Statement):
    A non-bound `if` statement consumes at most ONE optional `;`, so `if b { };;`
    leaves the second `;` at item start and fails closed with `ParseError.emptyStatement`. -/
theorem double_semi_after_if_rejected (fuel : Nat) (b : Bool) (rest : List Token) :
    parseBlockItemsFuel (fuel + 2) (.kwIf :: .boolLit b :: .lBrace :: .rBrace :: .semi :: .semi :: rest) =
      .err .emptyStatement := rfl

/-- Theorem 2.8 (Hard Rejection of Double `;;` After Non-Bound `for` Statement):
    A non-bound `for` statement consumes at most ONE optional `;`, so `for x in n { };;`
    leaves the second `;` at item start and fails closed with `ParseError.emptyStatement`. -/
theorem double_semi_after_for_rejected (fuel : Nat) (x : VarId) (n : Int) (rest : List Token) :
    parseBlockItemsFuel (fuel + 2)
      (.kwFor :: .ident x :: .kwIn :: .intLit n :: .lBrace :: .rBrace :: .semi :: .semi :: rest) =
      .err .emptyStatement := rfl

/-- Theorem 2.9 (Optional `;` Equivalence for General Non-Bound `if` Continuations):
    For any token stream `rest` not beginning with `;`, `consumeAtMostOneSemi (.semi :: rest)`
    equals `consumeAtMostOneSemi rest`, proving optional-semicolon absorption invariance. -/
theorem consumeAtMostOneSemi_optional_equiv (rest : List Token)
    (hNotSemi : ∀ r, rest ≠ .semi :: r) :
    consumeAtMostOneSemi (.semi :: rest) = consumeAtMostOneSemi rest := by
  cases rest with
  | nil => rfl
  | cons t r =>
    have hne : t ≠ .semi := fun heq => hNotSemi r (by rw [heq])
    cases t <;> first | exact absurd rfl hne | rfl

/-- Theorem 2.10 (Concrete AST Equality for Optional `;` on Non-Bound `if` Without `else`):
    For any condition literal and non-semicolon continuation, `if b { }; rest` and
    `if b { } rest` parse to the exact same `ParseRes`. -/
theorem nonbound_if_with_or_without_semi_same_ast (fuel : Nat) (b : Bool) (t : Token)
    (rest : List Token) (hNotElse : t ≠ .kwElse) (hNotSemi : t ≠ .semi) :
    parseBlockItemsFuel (fuel + 2) (.kwIf :: .boolLit b :: .lBrace :: .rBrace :: .semi :: t :: rest) =
      parseBlockItemsFuel (fuel + 2) (.kwIf :: .boolLit b :: .lBrace :: .rBrace :: t :: rest) := by
  have h1 : consumeAtMostOneSemi (t :: rest) = t :: rest := consumeAtMostOneSemi_non_semi t rest hNotSemi
  cases t <;> first
    | exact absurd rfl hNotElse
    | exact absurd rfl hNotSemi
    | simp [parseBlockItemsFuel, parseExprFuel, consumeAtMostOneSemi]

/-- Theorem 2.11 (Concrete AST Equality for Optional `;` on Non-Bound `for`):
    For any non-semicolon continuation, `for x in n { }; rest` and `for x in n { } rest`
    parse to the exact same `ParseRes`. -/
theorem nonbound_for_with_or_without_semi_same_ast (fuel : Nat) (x : VarId) (n : Int)
    (t : Token) (rest : List Token) (hNotSemi : t ≠ .semi) :
    parseBlockItemsFuel (fuel + 2)
      (.kwFor :: .ident x :: .kwIn :: .intLit n :: .lBrace :: .rBrace :: .semi :: t :: rest) =
    parseBlockItemsFuel (fuel + 2)
      (.kwFor :: .ident x :: .kwIn :: .intLit n :: .lBrace :: .rBrace :: t :: rest) := by
  cases t <;> first
    | exact absurd rfl hNotSemi
    | simp [parseBlockItemsFuel, parseExprFuel, consumeAtMostOneSemi]

/-- Theorem 2.12 (Mandatory `;` on Expression-Form `if c then a else b`):
    An expression-form `if b then n1 else n2` followed by a non-`;`, non-`}` token
    is unconditionally rejected with `ParseError.missingSemicolon`. -/
theorem expr_form_if_then_else_requires_semi (fuel : Nat) (b : Bool) (n1 n2 : Int)
    (t : Token) (rest : List Token) (hNotSemi : t ≠ .semi) (hNotRBrace : t ≠ .rBrace) :
    parseBlockItemsFuel (fuel + 2)
      (.kwIf :: .boolLit b :: .kwThen :: .intLit n1 :: .kwElse :: .intLit n2 :: t :: rest) =
      .err .missingSemicolon := by
  cases t <;> first
    | exact absurd rfl hNotSemi
    | exact absurd rfl hNotRBrace
    | simp [parseBlockItemsFuel, parseExprFuel]

/-- Theorem 2.13 (Mandatory `;` on Local Binding `x = e`):
    A local binding `x = n` not followed by `;` is rejected with `ParseError.missingSemicolon`. -/
theorem local_bind_requires_semi (fuel : Nat) (x : VarId) (n : Int) (t : Token) (rest : List Token)
    (hNotSemi : t ≠ .semi) :
    parseBlockItemsFuel (fuel + 2) (.ident x :: .eq :: .intLit n :: t :: rest) =
      .err .missingSemicolon := by
  cases t <;> first
    | exact absurd rfl hNotSemi
    | simp [parseBlockItemsFuel, parseExprFuel]

/-- Theorem 2.14 (Mandatory `;` on Dot-Assigned Binding `.f = e`):
    A dot-assigned binding `.f = n` not followed by `;` is rejected with `ParseError.missingSemicolon`. -/
theorem dot_bind_requires_semi (fuel : Nat) (f : FieldId) (n : Int) (t : Token) (rest : List Token)
    (hNotSemi : t ≠ .semi) :
    parseBlockItemsFuel (fuel + 2) (.dot :: .ident f :: .eq :: .intLit n :: t :: rest) =
      .err .missingSemicolon := by
  cases t <;> first
    | exact absurd rfl hNotSemi
    | simp [parseBlockItemsFuel, parseExprFuel]

/-- Theorem 2.15 (Mandatory `;` on `return e`):
    A `return n` statement not followed by `;` is rejected with `ParseError.missingSemicolon`. -/
theorem ret_stmt_requires_semi (fuel : Nat) (n : Int) (t : Token) (rest : List Token)
    (hNotSemi : t ≠ .semi) :
    parseBlockItemsFuel (fuel + 2) (.kwReturn :: .intLit n :: t :: rest) =
      .err .missingSemicolon := by
  cases t <;> first
    | exact absurd rfl hNotSemi
    | simp [parseBlockItemsFuel, parseExprFuel]

/-- Theorem 2.16 (Mandatory `;` on General Expression Statements):
    A literal expression `n` followed by a non-`;`, non-`}` token is rejected
    with `ParseError.missingSemicolon`. -/
theorem expr_stmt_requires_semi (fuel : Nat) (n : Int) (t : Token) (rest : List Token)
    (hNotSemi : t ≠ .semi) (hNotRBrace : t ≠ .rBrace) :
    parseBlockItemsFuel (fuel + 2) (.intLit n :: t :: rest) =
      .err .missingSemicolon := by
  cases t <;> first
    | exact absurd rfl hNotSemi
    | exact absurd rfl hNotRBrace
    | simp [parseBlockItemsFuel, parseExprFuel]

/-- Measure of AST depth for bounding parser fuel cleanly. -/
def exprDepth : Expr → Nat
  | .litInt _ => 1
  | .litBool _ => 1
  | .var _ => 1
  | .trapExpr _ => 1
  | .emitExpr _ e => exprDepth e + 1
  | .add a b => max (exprDepth a) (exprDepth b) + 1
  | .sub a b => max (exprDepth a) (exprDepth b) + 1
  | .eqOp a b => max (exprDepth a) (exprDepth b) + 1
  | .ltOp a b => max (exprDepth a) (exprDepth b) + 1
  | .ifThenElse c t e => max (exprDepth c) (max (exprDepth t) (exprDepth e)) + 1
  | .fieldProj e _ => exprDepth e + 1
  | .recordLit fs => fieldsDepth fs + 1
where
  fieldsDepth : List (FieldId × Expr) → Nat
    | [] => 1
    | (_, e) :: more => max (exprDepth e) (fieldsDepth more) + 1

/-- Predicate: all expressions in `e` have non-negative port/trap IDs (always true for `Nat`). -/
def exprSafeNext (t : Token) : Prop :=
  t ≠ .comma

/-- Theorem 2.17 (Expression Emit-Parse Round-Trip):
    For any expression `e`, any fuel `≥ exprDepth e`, and any continuation `rest`
    whose head is not `.comma` (for record fields), `parseExprFuel fuel (emitExpr e ++ rest)`
    recovers `e` and `rest` verbatim. -/
theorem parseExprFuel_emitExpr_atomic (n : Int) (fuel : Nat) (rest : List Token) :
    parseExprFuel (fuel + 1) (emitExpr (.litInt n) ++ rest) = .ok (.litInt n) rest := rfl

theorem parseExprFuel_emitExpr_bool (b : Bool) (fuel : Nat) (rest : List Token) :
    parseExprFuel (fuel + 1) (emitExpr (.litBool b) ++ rest) = .ok (.litBool b) rest := rfl

theorem parseExprFuel_emitExpr_var (x : VarId) (fuel : Nat) (rest : List Token) :
    parseExprFuel (fuel + 1) (emitExpr (.var x) ++ rest) = .ok (.var x) rest := rfl

theorem parseExprFuel_emitExpr_trap (c : Nat) (fuel : Nat) (rest : List Token) :
    parseExprFuel (fuel + 1) (emitExpr (.trapExpr c) ++ rest) = .ok (.trapExpr c) rest := by
  simp [emitExpr, parseExprFuel]

/-- Theorem 2.18 (Emitter Injectivity on Atomic Expressions):
    Distinct integer literals emit distinct token streams. -/
theorem emitExpr_int_injective (n1 n2 : Int) (h : emitExpr (.litInt n1) = emitExpr (.litInt n2)) :
    n1 = n2 := by
  simp [emitExpr] at h
  exact h

/-- Theorem 2.19 (Emitter Injectivity on Statements with Distinct Heads):
    A dot-assigned statement `.f = e;` never collides with a local binding `x = e;`
    or a non-bound `if`/`for` statement at the token level. -/
theorem emitStmt_dot_ne_local (opt1 opt2 : Bool) (f : FieldId) (x : VarId) (e1 e2 : Expr) :
    emitStmt opt1 (.dotBind f e1) ≠ emitStmt opt2 (.localBind x e2) := by
  intro h
  simp [emitStmt] at h

/-- Theorem 2.20 (Non-Bound `if` vs Expression `if..then..else` Token Disjointness):
    When both begin with `if` + the same literal condition, the next token is strictly
    `{` for a non-bound `if` statement vs `then` for an expression-form `if..then..else`. -/
theorem ifStmt_vs_ifThenElse_disjoint (opt : Bool) (b : Bool) (ts : List Stmt) (tt : Option Expr)
    (eb : Option (List Stmt × Option Expr)) (e1 e2 : Expr) :
    emitStmt opt (.ifStmt (.litBool b) ts tt eb) ≠
      emitStmt opt (.exprStmt (.ifThenElse (.litBool b) e1 e2)) := by
  intro h
  have hget : (emitStmt opt (.ifStmt (.litBool b) ts tt eb))[2]? =
      (emitStmt opt (.exprStmt (.ifThenElse (.litBool b) e1 e2)))[2]? := by
    rw [h]
  cases eb <;> cases opt <;> simp [emitStmt, emitExpr] at hget


mutual
  /-- Theorem 2.21 (Full Inductive Expression Emit-Parse Round-Trip):
      For EVERY expression `e`, any sufficient fuel `fuel ≥ exprDepth e`, and any trailing
      tokens `rest`, parsing `emitExpr e ++ rest` recovers `(e, rest)` verbatim.
      Together with `parser_deterministic`, this proves the expression grammar
      is 100% unambiguous (injective on ASTs). -/
  theorem parseExprFuel_emitExpr_roundtrip :
      ∀ (e : Expr) (fuel : Nat) (rest : List Token),
        exprDepth e ≤ fuel →
        parseExprFuel fuel (emitExpr e ++ rest) = .ok e rest
    | .litInt n, fuel + 1, rest, _ => rfl
    | .litBool b, fuel + 1, rest, _ => rfl
    | .var x, fuel + 1, rest, _ => rfl
    | .trapExpr c, fuel + 1, rest, _ => by
      simp [emitExpr, parseExprFuel]
    | .emitExpr p e, fuel + 1, rest, hfuel => by
      have h1 : exprDepth e ≤ fuel := by
        simp [exprDepth] at hfuel; omega
      have ih := parseExprFuel_emitExpr_roundtrip e fuel rest h1
      simp only [emitExpr, List.cons_append, List.nil_append, parseExprFuel]
      rw [ih]
      rfl
    | .add a b, fuel + 1, rest, hfuel => by
      have ha : exprDepth a ≤ fuel := by simp [exprDepth] at hfuel; omega
      have hb : exprDepth b ≤ fuel := by simp [exprDepth] at hfuel; omega
      have iha := parseExprFuel_emitExpr_roundtrip a fuel (.plus :: (emitExpr b ++ .rParen :: rest)) ha
      have ihb := parseExprFuel_emitExpr_roundtrip b fuel (.rParen :: rest) hb
      simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append, parseExprFuel]
      simp only [iha, ihb]
    | .sub a b, fuel + 1, rest, hfuel => by
      have ha : exprDepth a ≤ fuel := by simp [exprDepth] at hfuel; omega
      have hb : exprDepth b ≤ fuel := by simp [exprDepth] at hfuel; omega
      have iha := parseExprFuel_emitExpr_roundtrip a fuel (.minus :: (emitExpr b ++ .rParen :: rest)) ha
      have ihb := parseExprFuel_emitExpr_roundtrip b fuel (.rParen :: rest) hb
      simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append, parseExprFuel]
      simp only [iha, ihb]
    | .eqOp a b, fuel + 1, rest, hfuel => by
      have ha : exprDepth a ≤ fuel := by simp [exprDepth] at hfuel; omega
      have hb : exprDepth b ≤ fuel := by simp [exprDepth] at hfuel; omega
      have iha := parseExprFuel_emitExpr_roundtrip a fuel (.eqEq :: (emitExpr b ++ .rParen :: rest)) ha
      have ihb := parseExprFuel_emitExpr_roundtrip b fuel (.rParen :: rest) hb
      simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append, parseExprFuel]
      simp only [iha, ihb]
    | .ltOp a b, fuel + 1, rest, hfuel => by
      have ha : exprDepth a ≤ fuel := by simp [exprDepth] at hfuel; omega
      have hb : exprDepth b ≤ fuel := by simp [exprDepth] at hfuel; omega
      have iha := parseExprFuel_emitExpr_roundtrip a fuel (.lt :: (emitExpr b ++ .rParen :: rest)) ha
      have ihb := parseExprFuel_emitExpr_roundtrip b fuel (.rParen :: rest) hb
      simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append, parseExprFuel]
      simp only [iha, ihb]
    | .ifThenElse c t e, fuel + 1, rest, hfuel => by
      have hc : exprDepth c ≤ fuel := by simp [exprDepth] at hfuel; omega
      have ht : exprDepth t ≤ fuel := by simp [exprDepth] at hfuel; omega
      have he : exprDepth e ≤ fuel := by simp [exprDepth] at hfuel; omega
      have ihc := parseExprFuel_emitExpr_roundtrip c fuel (.kwThen :: (emitExpr t ++ .kwElse :: (emitExpr e ++ rest))) hc
      have iht := parseExprFuel_emitExpr_roundtrip t fuel (.kwElse :: (emitExpr e ++ rest)) ht
      have ihe := parseExprFuel_emitExpr_roundtrip e fuel rest he
      simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append, parseExprFuel]
      simp only [ihc, iht, ihe]
    | .fieldProj e f, fuel + 1, rest, hfuel => by
      have he : exprDepth e ≤ fuel := by simp [exprDepth] at hfuel; omega
      have ihe := parseExprFuel_emitExpr_roundtrip e fuel (.dot :: .ident f :: .rParen :: rest) he
      simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append, parseExprFuel]
      rw [ihe]
    | .recordLit [], fuel + 1, rest, _ => by
      simp [emitExpr, emitExpr.emitRecordFields, parseExprFuel]
    | .recordLit ((f, e) :: fs), fuel + 1, rest, hfuel => by
      have hf : exprDepth.fieldsDepth ((f, e) :: fs) ≤ fuel := by
        simp only [exprDepth] at hfuel; omega
      have ihf := parseRecordFieldsFuel_emitRecordFields_roundtrip f e fs fuel rest hf
      simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append]
      have hhead : emitExpr.emitRecordFields ((f, e) :: fs) ++ .rBrace :: rest =
          .ident f :: .colon :: (emitExpr e ++
            (match fs with
             | [] => .rBrace :: rest
             | _ :: _ => .comma :: emitExpr.emitRecordFields fs ++ .rBrace :: rest)) := by
        cases fs <;> simp [emitExpr.emitRecordFields, List.append_assoc]
      rw [hhead]
      simp only [parseExprFuel]
      rw [← hhead]
      rw [ihf]
    | .litInt _, 0, _, hfuel => by simp [exprDepth] at hfuel
    | .litBool _, 0, _, hfuel => by simp [exprDepth] at hfuel
    | .var _, 0, _, hfuel => by simp [exprDepth] at hfuel
    | .trapExpr _, 0, _, hfuel => by simp [exprDepth] at hfuel
    | .emitExpr _ _, 0, _, hfuel => by simp [exprDepth] at hfuel
    | .add _ _, 0, _, hfuel => by simp [exprDepth] at hfuel
    | .sub _ _, 0, _, hfuel => by simp [exprDepth] at hfuel
    | .eqOp _ _, 0, _, hfuel => by simp [exprDepth] at hfuel
    | .ltOp _ _, 0, _, hfuel => by simp [exprDepth] at hfuel
    | .ifThenElse _ _ _, 0, _, hfuel => by simp [exprDepth] at hfuel
    | .fieldProj _ _, 0, _, hfuel => by simp [exprDepth] at hfuel
    | .recordLit _, 0, _, hfuel => by simp [exprDepth] at hfuel

  /-- Record-field list round-trip helper paired with `parseExprFuel_emitExpr_roundtrip`. -/
  theorem parseRecordFieldsFuel_emitRecordFields_roundtrip :
      ∀ (f : FieldId) (e : Expr) (fs : List (FieldId × Expr)) (fuel : Nat) (rest : List Token),
        exprDepth.fieldsDepth ((f, e) :: fs) ≤ fuel →
        parseExprFuel.parseRecordFieldsFuel fuel
          (emitExpr.emitRecordFields ((f, e) :: fs) ++ .rBrace :: rest) =
          .ok ((f, e) :: fs) (.rBrace :: rest)
    | f, e, [], fuel + 1, rest, hfuel => by
      have he : exprDepth e ≤ fuel := by simp only [exprDepth.fieldsDepth] at hfuel; omega
      have ihe := parseExprFuel_emitExpr_roundtrip e fuel (.rBrace :: rest) he
      simp only [emitExpr.emitRecordFields, List.cons_append, List.nil_append,
        parseExprFuel.parseRecordFieldsFuel]
      rw [ihe]
    | f, e, (f2, e2) :: more, fuel + 1, rest, hfuel => by
      have he : exprDepth e ≤ fuel := by simp only [exprDepth.fieldsDepth] at hfuel; omega
      have hm : exprDepth.fieldsDepth ((f2, e2) :: more) ≤ fuel :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ hfuel)
      have ihe := parseExprFuel_emitExpr_roundtrip e fuel
        (.comma :: (emitExpr.emitRecordFields ((f2, e2) :: more) ++ .rBrace :: rest)) he
      have ihm := parseRecordFieldsFuel_emitRecordFields_roundtrip f2 e2 more fuel rest hm
      simp only [emitExpr.emitRecordFields, List.append_assoc, List.cons_append, List.nil_append,
        parseExprFuel.parseRecordFieldsFuel]
      simp only [ihe, ihm]
    | _, _, _, 0, _, hfuel => by simp [exprDepth.fieldsDepth] at hfuel
end

/-- Theorem 2.22 (Global Expression Grammar Unambiguity / Injectivity):
    If two expressions `e1` and `e2` emit the exact same token stream, then `e1 = e2`. -/
theorem emitExpr_injective (e1 e2 : Expr) (h : emitExpr e1 = emitExpr e2) : e1 = e2 := by
  let fuel := max (exprDepth e1) (exprDepth e2)
  have h1 : parseExprFuel fuel (emitExpr e1 ++ []) = .ok e1 [] :=
    parseExprFuel_emitExpr_roundtrip e1 fuel [] (Nat.le_max_left _ _)
  have h2 : parseExprFuel fuel (emitExpr e2 ++ []) = .ok e2 [] :=
    parseExprFuel_emitExpr_roundtrip e2 fuel [] (Nat.le_max_right _ _)
  rw [h] at h1
  rw [h1] at h2
  injection h2

/-- Helper: the first token emitted by any `Expr` is never `.semi`, `.rBrace`, `.kwElse`,
    `.kwReturn`, `.kwFor`, or `.dot`. -/
theorem emitExpr_head_props (e : Expr) :
    ∃ t ts, emitExpr e = t :: ts ∧
      t ≠ .semi ∧ t ≠ .rBrace ∧ t ≠ .kwElse ∧ t ≠ .kwReturn ∧ t ≠ .kwFor ∧ t ≠ .dot := by
  cases e with
  | litInt n =>
    exact ⟨.intLit n, [], rfl, (by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
      (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  | litBool b =>
    exact ⟨.boolLit b, [], rfl, (by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
      (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  | var x =>
    exact ⟨.ident x, [], rfl, (by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
      (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  | add a b =>
    refine ⟨.lParen, emitExpr a ++ [.plus] ++ emitExpr b ++ [.rParen], ?_,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
    simp [emitExpr]
  | sub a b =>
    refine ⟨.lParen, emitExpr a ++ [.minus] ++ emitExpr b ++ [.rParen], ?_,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
    simp [emitExpr]
  | eqOp a b =>
    refine ⟨.lParen, emitExpr a ++ [.eqEq] ++ emitExpr b ++ [.rParen], ?_,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
    simp [emitExpr]
  | ltOp a b =>
    refine ⟨.lParen, emitExpr a ++ [.lt] ++ emitExpr b ++ [.rParen], ?_,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
    simp [emitExpr]
  | ifThenElse c t e =>
    refine ⟨.kwIf, emitExpr c ++ [.kwThen] ++ emitExpr t ++ [.kwElse] ++ emitExpr e, ?_,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
    simp [emitExpr]
  | fieldProj e f =>
    refine ⟨.lParen, emitExpr e ++ [.dot, .ident f, .rParen], ?_,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
    simp [emitExpr]
  | recordLit fs =>
    refine ⟨.lBrace, emitExpr.emitRecordFields fs ++ [.rBrace], ?_,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
    simp [emitExpr]
  | emitExpr p e =>
    refine ⟨.kwEmit, .intLit (Int.ofNat p) :: emitExpr e, ?_,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
    simp [emitExpr]
  | trapExpr c =>
    refine ⟨.kwTrap, [.intLit (Int.ofNat c)], ?_,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
    simp [emitExpr]

/-- Helper: the first token emitted by any `Stmt` is never `.semi`, `.rBrace`, or `.kwElse`. -/
theorem emitStmt_head_ne (opt : Bool) (s : Stmt) :
    ∃ t ts, emitStmt opt s = t :: ts ∧ t ≠ .semi ∧ t ≠ .rBrace ∧ t ≠ .kwElse := by
  cases s with
  | localBind x e =>
    refine ⟨.ident x, .eq :: emitExpr e ++ [.semi], ?_,
      (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
    simp [emitStmt]
  | dotBind f e =>
    refine ⟨.dot, .ident f :: .eq :: emitExpr e ++ [.semi], ?_, by decide, by decide, by decide⟩
    simp [emitStmt]
  | ifStmt c ts tt eb =>
    refine ⟨.kwIf, emitExpr c ++ [.lBrace] ++ emitStmt.emitItems opt ts tt ++ [.rBrace] ++
      (match eb with | none => [] | some (es, et) => [.kwElse, .lBrace] ++ emitStmt.emitItems opt es et ++ [.rBrace]) ++
      (if opt then [.semi] else []), ?_, by decide, by decide, by decide⟩
    cases eb <;> cases opt <;> simp [emitStmt]
  | forStmt x it bs bt =>
    refine ⟨.kwFor, .ident x :: .kwIn :: emitExpr it ++ [.lBrace] ++ emitStmt.emitItems opt bs bt ++ [.rBrace] ++
      (if opt then [.semi] else []), ?_, by decide, by decide, by decide⟩
    cases opt <;> simp [emitStmt]
  | exprStmt e =>
    obtain ⟨t, ts, heq, h1, h2, h3, _, _, _⟩ := emitExpr_head_props e
    refine ⟨t, ts ++ [.semi], ?_, h1, h2, h3⟩
    simp [emitStmt, heq]
  | retStmt e =>
    refine ⟨.kwReturn, emitExpr e ++ [.semi], ?_, by decide, by decide, by decide⟩
    simp [emitStmt]

/-- Helper: `emitItems opt ss tl ++ [.rBrace]` never begins with `.semi` or `.kwElse`. -/
theorem emitItems_head_ne (opt : Bool) (ss : List Stmt) (tl : Option Expr) (rest : List Token) :
    ∃ t ts, emitStmt.emitItems opt ss tl ++ .rBrace :: rest = t :: ts ∧ t ≠ .semi ∧ t ≠ .kwElse := by
  cases ss with
  | nil =>
    cases tl with
    | none => exact ⟨.rBrace, rest, rfl, by decide, by decide⟩
    | some e =>
      obtain ⟨t, ts, heq, h1, _, h3, _, _, _⟩ := emitExpr_head_props e
      refine ⟨t, ts ++ .rBrace :: rest, ?_, h1, h3⟩
      simp [emitStmt.emitItems, heq]
  | cons s more =>
    obtain ⟨t, ts, heq, h1, _, h3⟩ := emitStmt_head_ne opt s
    refine ⟨t, ts ++ emitStmt.emitItems opt more tl ++ .rBrace :: rest, ?_, h1, h3⟩
    simp [emitStmt.emitItems, heq]

/-- Depth bound for statements and block item lists so parser fuel suffices for round-trip. -/
def stmtDepth : Stmt → Nat
  | .localBind _ e => exprDepth e + 1
  | .dotBind _ e => exprDepth e + 1
  | .exprStmt e => exprDepth e + 1
  | .retStmt e => exprDepth e + 1
  | .ifStmt c ts tt none => max (exprDepth c) (itemsDepth ts tt) + 1
  | .ifStmt c ts tt (some (es, et)) => max (exprDepth c) (max (itemsDepth ts tt) (itemsDepth es et)) + 1
  | .forStmt _ it bs bt => max (exprDepth it) (itemsDepth bs bt) + 1
where
  itemsDepth : List Stmt → Option Expr → Nat
    | [], none => 1
    | [], some e => exprDepth e + 1
    | s :: ss, tl => max (stmtDepth s) (itemsDepth ss tl) + 1

/-- Depth bound for a complete block. -/
def blockDepth (b : Block) : Nat := stmtDepth.itemsDepth b.stmts b.tail

/-- Helper: when `e` is not an `ifThenElse`, its emitted stream followed by `.rBrace`
    takes the general expression arm of `parseBlockItemsFuel`. -/
theorem parseBlockItemsFuel_nonIf_expr_tail (e : Expr) (fuel : Nat) (rest : List Token)
    (hNotIf : ∀ c t f, e ≠ .ifThenElse c t f) (hfuel : exprDepth e ≤ fuel) :
    parseBlockItemsFuel (fuel + 1) (emitExpr e ++ .rBrace :: rest) =
      .ok ([], some e) (.rBrace :: rest) := by
  have he := parseExprFuel_emitExpr_roundtrip e fuel (.rBrace :: rest) hfuel
  cases e with
  | ifThenElse c t f => exact absurd rfl (hNotIf c t f)
  | litInt n =>
    simp only [emitExpr, List.cons_append, List.nil_append] at he ⊢
    simp only [parseBlockItemsFuel]; rw [he]
  | litBool b =>
    simp only [emitExpr, List.cons_append, List.nil_append] at he ⊢
    simp only [parseBlockItemsFuel]; rw [he]
  | var x =>
    simp only [emitExpr, List.cons_append, List.nil_append] at he ⊢
    simp only [parseBlockItemsFuel]; rw [he]
  | add a b =>
    simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append] at he ⊢
    simp only [parseBlockItemsFuel]; rw [he]
  | sub a b =>
    simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append] at he ⊢
    simp only [parseBlockItemsFuel]; rw [he]
  | eqOp a b =>
    simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append] at he ⊢
    simp only [parseBlockItemsFuel]; rw [he]
  | ltOp a b =>
    simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append] at he ⊢
    simp only [parseBlockItemsFuel]; rw [he]
  | fieldProj e1 f =>
    simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append] at he ⊢
    simp only [parseBlockItemsFuel]; rw [he]
  | recordLit fs =>
    simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append] at he ⊢
    simp only [parseBlockItemsFuel]; rw [he]
  | emitExpr p e1 =>
    simp only [emitExpr, List.cons_append, List.nil_append] at he ⊢
    simp only [parseBlockItemsFuel]; rw [he]
  | trapExpr c =>
    simp only [emitExpr, List.cons_append, List.nil_append] at he ⊢
    simp only [parseBlockItemsFuel]; rw [he]

/-- Helper: when `e` is not `ifThenElse`, `emitExpr e ++ .semi :: rest` parses as `Stmt.exprStmt e`. -/
theorem parseBlockItemsFuel_nonIf_expr_stmt (e : Expr) (fuel : Nat) (rest : List Token)
    (hNotIf : ∀ c t f, e ≠ .ifThenElse c t f) (hfuel : exprDepth e ≤ fuel) :
    parseBlockItemsFuel (fuel + 1) (emitExpr e ++ .semi :: rest) =
      match parseBlockItemsFuel fuel rest with
      | .ok (ss, tl) rest2 => .ok (.exprStmt e :: ss, tl) rest2
      | .err err => .err err := by
  have he := parseExprFuel_emitExpr_roundtrip e fuel (.semi :: rest) hfuel
  cases e with
  | ifThenElse c t f => exact absurd rfl (hNotIf c t f)
  | litInt n =>
    simp only [emitExpr, List.cons_append, List.nil_append] at he ⊢
    simp only [parseBlockItemsFuel]; rw [he]
  | litBool b =>
    simp only [emitExpr, List.cons_append, List.nil_append] at he ⊢
    simp only [parseBlockItemsFuel]; rw [he]
  | var x =>
    simp only [emitExpr, List.cons_append, List.nil_append] at he ⊢
    simp only [parseBlockItemsFuel]; rw [he]
  | add a b =>
    simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append] at he ⊢
    simp only [parseBlockItemsFuel]; rw [he]
  | sub a b =>
    simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append] at he ⊢
    simp only [parseBlockItemsFuel]; rw [he]
  | eqOp a b =>
    simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append] at he ⊢
    simp only [parseBlockItemsFuel]; rw [he]
  | ltOp a b =>
    simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append] at he ⊢
    simp only [parseBlockItemsFuel]; rw [he]
  | fieldProj e1 f =>
    simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append] at he ⊢
    simp only [parseBlockItemsFuel]; rw [he]
  | recordLit fs =>
    simp only [emitExpr, List.append_assoc, List.cons_append, List.nil_append] at he ⊢
    simp only [parseBlockItemsFuel]; rw [he]
  | emitExpr p e1 =>
    simp only [emitExpr, List.cons_append, List.nil_append] at he ⊢
    simp only [parseBlockItemsFuel]; rw [he]
  | trapExpr c =>
    simp only [emitExpr, List.cons_append, List.nil_append] at he ⊢
    simp only [parseBlockItemsFuel]; rw [he]

/-- Theorem 2.23 (Full Inductive Block-Item Emit-Parse Round-Trip for BOTH `optSemi = true` and `false`):
    For EVERY statement list `ss`, optional trailing expression `tl`, and optional-semicolon
    flag `optSemi : Bool`, parsing `emitItems optSemi ss tl ++ .rBrace :: rest` recovers
    `((ss, tl), .rBrace :: rest)` identically! -/
theorem parseBlockItemsFuel_emitItems_roundtrip :
    ∀ (opt : Bool) (ss : List Stmt) (tl : Option Expr) (fuel : Nat) (rest : List Token),
      stmtDepth.itemsDepth ss tl ≤ fuel →
      parseBlockItemsFuel fuel (emitStmt.emitItems opt ss tl ++ .rBrace :: rest) =
        .ok (ss, tl) (.rBrace :: rest)
  | _, [], none, fuel + 1, rest, _ => rfl
  | _, [], some e, fuel + 1, rest, hfuel => by
    have he : exprDepth e ≤ fuel := by simp only [stmtDepth.itemsDepth] at hfuel; omega
    cases e with
    | ifThenElse c t f =>
      have hc : exprDepth c ≤ fuel := by simp [exprDepth] at he; omega
      have ht : exprDepth t ≤ fuel := by simp [exprDepth] at he; omega
      have hf : exprDepth f ≤ fuel := by simp [exprDepth] at he; omega
      have ihc := parseExprFuel_emitExpr_roundtrip c fuel
        (.kwThen :: (emitExpr t ++ .kwElse :: (emitExpr f ++ .rBrace :: rest))) hc
      have iht := parseExprFuel_emitExpr_roundtrip t fuel (.kwElse :: (emitExpr f ++ .rBrace :: rest)) ht
      have ihf := parseExprFuel_emitExpr_roundtrip f fuel (.rBrace :: rest) hf
      simp only [emitStmt.emitItems, emitExpr, List.append_assoc, List.cons_append, List.nil_append,
        parseBlockItemsFuel]
      simp only [ihc, iht, ihf]
    | litInt n => exact parseBlockItemsFuel_nonIf_expr_tail (.litInt n) fuel rest (by intro _ _ _ h; cases h) he
    | litBool b => exact parseBlockItemsFuel_nonIf_expr_tail (.litBool b) fuel rest (by intro _ _ _ h; cases h) he
    | var x => exact parseBlockItemsFuel_nonIf_expr_tail (.var x) fuel rest (by intro _ _ _ h; cases h) he
    | add a b => exact parseBlockItemsFuel_nonIf_expr_tail (.add a b) fuel rest (by intro _ _ _ h; cases h) he
    | sub a b => exact parseBlockItemsFuel_nonIf_expr_tail (.sub a b) fuel rest (by intro _ _ _ h; cases h) he
    | eqOp a b => exact parseBlockItemsFuel_nonIf_expr_tail (.eqOp a b) fuel rest (by intro _ _ _ h; cases h) he
    | ltOp a b => exact parseBlockItemsFuel_nonIf_expr_tail (.ltOp a b) fuel rest (by intro _ _ _ h; cases h) he
    | fieldProj e1 f => exact parseBlockItemsFuel_nonIf_expr_tail (.fieldProj e1 f) fuel rest (by intro _ _ _ h; cases h) he
    | recordLit fs => exact parseBlockItemsFuel_nonIf_expr_tail (.recordLit fs) fuel rest (by intro _ _ _ h; cases h) he
    | emitExpr p e1 => exact parseBlockItemsFuel_nonIf_expr_tail (.emitExpr p e1) fuel rest (by intro _ _ _ h; cases h) he
    | trapExpr c => exact parseBlockItemsFuel_nonIf_expr_tail (.trapExpr c) fuel rest (by intro _ _ _ h; cases h) he
  | opt, s :: more, tl, fuel + 1, rest, hfuel => by
    have hs : stmtDepth s ≤ fuel := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hfuel)
    have hm : stmtDepth.itemsDepth more tl ≤ fuel :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ hfuel)
    have ihm := parseBlockItemsFuel_emitItems_roundtrip opt more tl fuel rest hm
    cases s with
    | localBind x e =>
      have he : exprDepth e ≤ fuel := by simp [stmtDepth] at hs; omega
      have ihe := parseExprFuel_emitExpr_roundtrip e fuel
        (.semi :: (emitStmt.emitItems opt more tl ++ .rBrace :: rest)) he
      simp only [emitStmt.emitItems, emitStmt, List.append_assoc, List.cons_append, List.nil_append,
        parseBlockItemsFuel]
      simp only [ihe, ihm]
    | dotBind f e =>
      have he : exprDepth e ≤ fuel := by simp [stmtDepth] at hs; omega
      have ihe := parseExprFuel_emitExpr_roundtrip e fuel
        (.semi :: (emitStmt.emitItems opt more tl ++ .rBrace :: rest)) he
      simp only [emitStmt.emitItems, emitStmt, List.append_assoc, List.cons_append, List.nil_append,
        parseBlockItemsFuel]
      simp only [ihe, ihm]
    | retStmt e =>
      have he : exprDepth e ≤ fuel := by simp [stmtDepth] at hs; omega
      have ihe := parseExprFuel_emitExpr_roundtrip e fuel
        (.semi :: (emitStmt.emitItems opt more tl ++ .rBrace :: rest)) he
      simp only [emitStmt.emitItems, emitStmt, List.append_assoc, List.cons_append, List.nil_append,
        parseBlockItemsFuel]
      simp only [ihe, ihm]
    | exprStmt e =>
      have he : exprDepth e ≤ fuel := by simp [stmtDepth] at hs; omega
      cases e with
      | ifThenElse c t f =>
        have hc : exprDepth c ≤ fuel := by simp [exprDepth] at he; omega
        have ht : exprDepth t ≤ fuel := by simp [exprDepth] at he; omega
        have hf : exprDepth f ≤ fuel := by simp [exprDepth] at he; omega
        have ihc := parseExprFuel_emitExpr_roundtrip c fuel
          (.kwThen :: (emitExpr t ++ .kwElse :: (emitExpr f ++ .semi :: (emitStmt.emitItems opt more tl ++ .rBrace :: rest)))) hc
        have iht := parseExprFuel_emitExpr_roundtrip t fuel
          (.kwElse :: (emitExpr f ++ .semi :: (emitStmt.emitItems opt more tl ++ .rBrace :: rest))) ht
        have ihf := parseExprFuel_emitExpr_roundtrip f fuel
          (.semi :: (emitStmt.emitItems opt more tl ++ .rBrace :: rest)) hf
        simp only [emitStmt.emitItems, emitStmt, emitExpr, List.append_assoc, List.cons_append,
          List.nil_append, parseBlockItemsFuel]
        simp only [ihc, iht, ihf, ihm]
      | litInt n =>
        simp only [emitStmt.emitItems, emitStmt, List.append_assoc, List.cons_append, List.nil_append]
        rw [parseBlockItemsFuel_nonIf_expr_stmt (.litInt n) fuel _ (by intro _ _ _ h; cases h) he, ihm]
      | litBool b =>
        simp only [emitStmt.emitItems, emitStmt, List.append_assoc, List.cons_append, List.nil_append]
        rw [parseBlockItemsFuel_nonIf_expr_stmt (.litBool b) fuel _ (by intro _ _ _ h; cases h) he, ihm]
      | var x =>
        simp only [emitStmt.emitItems, emitStmt, List.append_assoc, List.cons_append, List.nil_append]
        rw [parseBlockItemsFuel_nonIf_expr_stmt (.var x) fuel _ (by intro _ _ _ h; cases h) he, ihm]
      | add a b =>
        simp only [emitStmt.emitItems, emitStmt, List.append_assoc, List.cons_append, List.nil_append]
        rw [parseBlockItemsFuel_nonIf_expr_stmt (.add a b) fuel _ (by intro _ _ _ h; cases h) he, ihm]
      | sub a b =>
        simp only [emitStmt.emitItems, emitStmt, List.append_assoc, List.cons_append, List.nil_append]
        rw [parseBlockItemsFuel_nonIf_expr_stmt (.sub a b) fuel _ (by intro _ _ _ h; cases h) he, ihm]
      | eqOp a b =>
        simp only [emitStmt.emitItems, emitStmt, List.append_assoc, List.cons_append, List.nil_append]
        rw [parseBlockItemsFuel_nonIf_expr_stmt (.eqOp a b) fuel _ (by intro _ _ _ h; cases h) he, ihm]
      | ltOp a b =>
        simp only [emitStmt.emitItems, emitStmt, List.append_assoc, List.cons_append, List.nil_append]
        rw [parseBlockItemsFuel_nonIf_expr_stmt (.ltOp a b) fuel _ (by intro _ _ _ h; cases h) he, ihm]
      | fieldProj e1 f =>
        simp only [emitStmt.emitItems, emitStmt, List.append_assoc, List.cons_append, List.nil_append]
        rw [parseBlockItemsFuel_nonIf_expr_stmt (.fieldProj e1 f) fuel _ (by intro _ _ _ h; cases h) he, ihm]
      | recordLit fs =>
        simp only [emitStmt.emitItems, emitStmt, List.append_assoc, List.cons_append, List.nil_append]
        rw [parseBlockItemsFuel_nonIf_expr_stmt (.recordLit fs) fuel _ (by intro _ _ _ h; cases h) he, ihm]
      | emitExpr p e1 =>
        simp only [emitStmt.emitItems, emitStmt, List.append_assoc, List.cons_append, List.nil_append]
        rw [parseBlockItemsFuel_nonIf_expr_stmt (.emitExpr p e1) fuel _ (by intro _ _ _ h; cases h) he, ihm]
      | trapExpr c =>
        simp only [emitStmt.emitItems, emitStmt, List.append_assoc, List.cons_append, List.nil_append]
        rw [parseBlockItemsFuel_nonIf_expr_stmt (.trapExpr c) fuel _ (by intro _ _ _ h; cases h) he, ihm]
    | forStmt x it bs bt =>
      have hit : exprDepth it ≤ fuel := by simp [stmtDepth] at hs; omega
      have hbs : stmtDepth.itemsDepth bs bt ≤ fuel := by simp [stmtDepth] at hs; omega
      obtain ⟨hd, hrest, heqHd, hNeSemi, _⟩ := emitItems_head_ne opt more tl rest
      have ihit := parseExprFuel_emitExpr_roundtrip it fuel
        (.lBrace :: (emitStmt.emitItems opt bs bt ++ .rBrace ::
          ((if opt = true then [Token.semi] else []) ++ (emitStmt.emitItems opt more tl ++ .rBrace :: rest)))) hit
      have ihb := parseBlockItemsFuel_emitItems_roundtrip opt bs bt fuel
        ((if opt = true then [Token.semi] else []) ++ (emitStmt.emitItems opt more tl ++ .rBrace :: rest)) hbs
      simp only [emitStmt.emitItems, emitStmt, List.append_assoc, List.cons_append, List.nil_append,
        parseBlockItemsFuel]
      rw [ihit]; dsimp only
      rw [ihb]; dsimp only
      cases opt with
      | true =>
        simp only [↓reduceIte, List.cons_append, List.nil_append, consumeAtMostOneSemi]
        rw [ihm]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
        rw [heqHd, consumeAtMostOneSemi_non_semi hd hrest hNeSemi, ← heqHd, ihm]
    | ifStmt c ts1 tt1 eb =>
      obtain ⟨hd, hrest, heqHd, hNeSemi, hNeElse⟩ := emitItems_head_ne opt more tl rest
      cases eb with
      | none =>
        have hc : exprDepth c ≤ fuel := by simp [stmtDepth] at hs; omega
        have hts : stmtDepth.itemsDepth ts1 tt1 ≤ fuel := by simp [stmtDepth] at hs; omega
        have ihc := parseExprFuel_emitExpr_roundtrip c fuel
          (.lBrace :: (emitStmt.emitItems opt ts1 tt1 ++ .rBrace ::
            ((if opt = true then [Token.semi] else []) ++ (emitStmt.emitItems opt more tl ++ .rBrace :: rest)))) hc
        have iht := parseBlockItemsFuel_emitItems_roundtrip opt ts1 tt1 fuel
          ((if opt = true then [Token.semi] else []) ++ (emitStmt.emitItems opt more tl ++ .rBrace :: rest)) hts
        simp only [emitStmt.emitItems, emitStmt, List.append_assoc, List.cons_append, List.nil_append,
          parseBlockItemsFuel]
        rw [ihc]; dsimp only
        rw [iht]
        cases opt with
        | true =>
          simp only [↓reduceIte, List.cons_append, List.nil_append, consumeAtMostOneSemi]
          rw [ihm]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
          rw [heqHd]
          cases hd <;> first
            | exact absurd rfl hNeElse
            | exact absurd rfl hNeSemi
            | (simp only [consumeAtMostOneSemi]; rw [← heqHd, ihm])
      | some p =>
        rcases p with ⟨es1, et1⟩
        have hc : exprDepth c ≤ fuel := by simp [stmtDepth] at hs; omega
        have hts : stmtDepth.itemsDepth ts1 tt1 ≤ fuel := by simp [stmtDepth] at hs; omega
        have hes : stmtDepth.itemsDepth es1 et1 ≤ fuel := by simp [stmtDepth] at hs; omega
        have ihc := parseExprFuel_emitExpr_roundtrip c fuel
          (.lBrace :: (emitStmt.emitItems opt ts1 tt1 ++ .rBrace :: .kwElse :: .lBrace ::
            (emitStmt.emitItems opt es1 et1 ++ .rBrace ::
              ((if opt = true then [Token.semi] else []) ++ (emitStmt.emitItems opt more tl ++ .rBrace :: rest))))) hc
        have iht := parseBlockItemsFuel_emitItems_roundtrip opt ts1 tt1 fuel
          (.kwElse :: .lBrace :: (emitStmt.emitItems opt es1 et1 ++ .rBrace ::
            ((if opt = true then [Token.semi] else []) ++ (emitStmt.emitItems opt more tl ++ .rBrace :: rest)))) hts
        have ihe := parseBlockItemsFuel_emitItems_roundtrip opt es1 et1 fuel
          ((if opt = true then [Token.semi] else []) ++ (emitStmt.emitItems opt more tl ++ .rBrace :: rest)) hes
        simp only [emitStmt.emitItems, emitStmt, List.append_assoc, List.cons_append, List.nil_append,
          parseBlockItemsFuel]
        rw [ihc]; dsimp only
        rw [iht]; dsimp only
        rw [ihe]; dsimp only
        cases opt with
        | true =>
          simp only [↓reduceIte, List.cons_append, List.nil_append, consumeAtMostOneSemi]
          rw [ihm]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
          rw [heqHd, consumeAtMostOneSemi_non_semi hd hrest hNeSemi, ← heqHd, ihm]
  | _, [], none, 0, _, hfuel => by simp [stmtDepth.itemsDepth] at hfuel
  | _, [], some _, 0, _, hfuel => by simp [stmtDepth.itemsDepth] at hfuel
  | _, _ :: _, _, 0, _, hfuel => by simp [stmtDepth.itemsDepth] at hfuel

/-- Theorem 2.24 (Complete Block Emit-Parse Round-Trip):
    For EVERY block `b` and BOTH `optSemi = true` and `optSemi = false`, parsing
    `emitBlock optSemi b` recovers `b` identically with empty remainder. -/
theorem parseBlock_emitBlock_roundtrip (opt : Bool) (b : Block) (fuel : Nat)
    (hfuel : blockDepth b ≤ fuel) :
    parseBlock fuel (emitBlock opt b) = .ok b [] := by
  have h := parseBlockItemsFuel_emitItems_roundtrip opt b.stmts b.tail fuel [] hfuel
  cases b with
  | mk ss tl cs =>
    cases cs <;> simp only [emitBlock, Bool.false_eq_true, ↓reduceIte, List.cons_append,
      List.nil_append, parseBlock] <;> rw [h]

/-- Theorem 2.25 (Optional-Semicolon Normalization Invariance):
    For EVERY block `b`, emitting with optional `;` after non-bound `if`/`for` statements
    (`opt = true`) vs omitting them (`opt = false`) parses to the EXACT SAME AST! -/
theorem optional_semi_normalization_invariance (b : Block) (fuel : Nat)
    (hfuel : blockDepth b ≤ fuel) :
    parseBlock fuel (emitBlock true b) = parseBlock fuel (emitBlock false b) := by
  rw [parseBlock_emitBlock_roundtrip true b fuel hfuel,
      parseBlock_emitBlock_roundtrip false b fuel hfuel]

/-- Theorem 2.26 (Global Block Grammar Unambiguity / Injectivity):
    If two blocks `b1` and `b2` emit the same token stream (under ANY combination of
    optional-semicolon settings `opt1`, `opt2`), then `b1 = b2`. -/
theorem emitBlock_unambiguous (opt1 opt2 : Bool) (b1 b2 : Block)
    (h : emitBlock opt1 b1 = emitBlock opt2 b2) : b1 = b2 := by
  let fuel := max (blockDepth b1) (blockDepth b2)
  have h1 : parseBlock fuel (emitBlock opt1 b1) = .ok b1 [] :=
    parseBlock_emitBlock_roundtrip opt1 b1 fuel (Nat.le_max_left _ _)
  have h2 : parseBlock fuel (emitBlock opt2 b2) = .ok b2 [] :=
    parseBlock_emitBlock_roundtrip opt2 b2 fuel (Nat.le_max_right _ _)
  rw [h] at h1
  rw [h1] at h2
  injection h2

/-! ============================================================================
    Part 3: Canonical Sorted Records, Traces, Constant-Time Leakage & Semantics
    ============================================================================ -/

/-- Observable side-effect event `(portId, payload)`. -/
abbrev EffEvent := Nat × Int

/-- Ordered log of observable side-effect events. -/
abbrev Trace := List EffEvent

/-- Constant-time side-channel leakage event for `@cryptosafe` verification. -/
inductive CtEvent where
  | ctBranch : Bool → CtEvent    -- Branch direction taken by `if`
  | ctLoop   : Nat → CtEvent     -- Loop iteration count of `for`
  | ctEmit   : Nat → CtEvent     -- Port touched by `emit`
  | ctTrap   : Nat → CtEvent     -- Trap code triggered
  deriving DecidableEq, Repr

/-- Ordered constant-time leakage trace. -/
abbrev CtTrace := List CtEvent

/-- Runtime trap codes. -/
def ERR_EMPTY_BLOCK   : Nat := 1001
def ERR_UNBOUND_VAR   : Nat := 1002
def ERR_TYPE_MISMATCH : Nat := 1003
def ERR_MISSING_FIELD : Nat := 1004
def ERR_OUT_OF_FUEL   : Nat := 1005

/-- Core Zed runtime value domain. -/
inductive Val where
  | int    : Int → Val
  | bool   : Bool → Val
  | unit   : Val
  | record : List (FieldId × Val) → Val
  deriving Repr

mutual
  /-- Decidable equality for `Val`. -/
  def valDecEq : (a b : Val) → Decidable (a = b)
    | .int a, .int b =>
      match decEq a b with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
    | .bool a, .bool b =>
      match decEq a b with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
    | .unit, .unit => isTrue rfl
    | .record a, .record b =>
      match fieldValListDecEq a b with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
    | .int _, .bool _ | .int _, .unit | .int _, .record _
    | .bool _, .int _ | .bool _, .unit | .bool _, .record _
    | .unit, .int _ | .unit, .bool _ | .unit, .record _
    | .record _, .int _ | .record _, .bool _ | .record _, .unit =>
      isFalse (by intro h; cases h)

  /-- Decidable equality for field-value lists. -/
  def fieldValListDecEq : (a b : List (FieldId × Val)) → Decidable (a = b)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | (k1, v1) :: t1, (k2, v2) :: t2 =>
      match decEq k1 k2, valDecEq v1 v2, fieldValListDecEq t1 t2 with
      | isTrue h1, isTrue h2, isTrue h3 => isTrue (by subst h1; subst h2; subst h3; rfl)
      | isFalse h, _, _ => isFalse (by intro heq; injection heq with hp _; injection hp with hk _; exact h hk)
      | _, isFalse h, _ => isFalse (by intro heq; injection heq with hp _; injection hp with _ hv; exact h hv)
      | _, _, isFalse h => isFalse (by intro heq; injection heq with _ ht; exact h ht)
end

instance : DecidableEq Val := valDecEq

/-- Lookup a field in a record association list. -/
def recLookup (k : FieldId) : List (FieldId × Val) → Option Val
  | [] => none
  | (k', v) :: rest => if k = k' then some v else recLookup k rest

/-- Insert `(k, v)` into a strictly-ascending field list (replacing existing `k`). -/
def recInsertSorted (k : FieldId) (v : Val) : List (FieldId × Val) → List (FieldId × Val)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k < k' then (k, v) :: (k', v') :: rest
    else if k = k' then (k, v) :: rest
    else (k', v') :: recInsertSorted k v rest

/-- Canonicalize a field list into strictly-ascending key order (last-write-wins). -/
def recCanon : List (FieldId × Val) → List (FieldId × Val)
  | [] => []
  | (k, v) :: rest => recInsertSorted k v (recCanon rest)

/-- Strict-ascending key-order invariant for canonical records. -/
def isSortedFields : List (FieldId × Val) → Prop
  | [] => True
  | [_] => True
  | (k1, _) :: (k2, v2) :: rest => k1 < k2 ∧ isSortedFields ((k2, v2) :: rest)

/-- Theorem 3.1: Looking up the newly inserted key returns its value. -/
theorem recLookup_insertSorted_same (k : FieldId) (v : Val) (fs : List (FieldId × Val)) :
    recLookup k (recInsertSorted k v fs) = some v := by
  induction fs with
  | nil => simp [recInsertSorted, recLookup]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [recInsertSorted]
    by_cases hlt : k < k'
    · simp [hlt, recLookup]
    · by_cases heq : k = k'
      · simp [heq, recLookup]
      · simp [hlt, heq, recLookup, ih]

/-- Theorem 3.2: Looking up a different key after `recInsertSorted` is unchanged. -/
theorem recLookup_insertSorted_ne (k q : FieldId) (v : Val) (fs : List (FieldId × Val))
    (hne : q ≠ k) :
    recLookup q (recInsertSorted k v fs) = recLookup q fs := by
  induction fs with
  | nil => simp [recInsertSorted, recLookup, hne]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [recInsertSorted]
    by_cases hlt : k < k'
    · simp [hlt, recLookup, hne]
    · by_cases heq : k = k'
      · subst heq; simp [hlt, recLookup, hne]
      · simp only [hlt, heq, ↓reduceIte, recLookup]
        by_cases hq : q = k'
        · simp [hq]
        · simp [hq, ih]

/-- Helper: head key lower bound for `recInsertSorted`. -/
theorem recInsertSorted_sorted_aux (k : FieldId) (v : Val) (fs : List (FieldId × Val)) :
    isSortedFields fs → isSortedFields (recInsertSorted k v fs) := by
  induction fs with
  | nil => intro _; trivial
  | cons hd tl ih =>
    rcases hd with ⟨k1, v1⟩
    cases tl with
    | nil =>
      intro _
      simp only [recInsertSorted]
      by_cases hlt : k < k1
      · simp [hlt, isSortedFields]
      · by_cases heq : k = k1
        · simp [heq, isSortedFields]
        · have hgt : k1 < k := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
          simp [hlt, heq, isSortedFields, hgt]
    | cons hd2 tl2 =>
      rcases hd2 with ⟨k2, v2⟩
      intro ⟨h12, hrest⟩
      simp only [recInsertSorted]
      by_cases hlt : k < k1
      · simp [hlt, isSortedFields, h12, hrest]
      · by_cases heq : k = k1
        · subst heq; simp [hlt, isSortedFields, h12, hrest]
        · have hgt : k1 < k := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
          simp only [hlt, heq, ↓reduceIte]
          have hsub := ih hrest
          simp only [recInsertSorted] at hsub ⊢
          by_cases hlt2 : k < k2
          · simp [hlt2, isSortedFields, hgt, hrest]
          · by_cases heq2 : k = k2
            · subst heq2; simp only [hlt2, ↓reduceIte] at hsub ⊢; exact ⟨hgt, hsub⟩
            · simp only [hlt2, heq2, ↓reduceIte] at hsub ⊢
              exact ⟨h12, hsub⟩

/-- Theorem 3.3: `recCanon` always produces a strictly-ascending sorted record. -/
theorem recCanon_sorted (fs : List (FieldId × Val)) : isSortedFields (recCanon fs) := by
  induction fs with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    exact recInsertSorted_sorted_aux k v (recCanon tl) ih

/-- Theorem 3.4: `recCanon` preserves all field lookups (first-in-list wins on duplicates). -/
theorem recLookup_recCanon (q : FieldId) (fs : List (FieldId × Val)) :
    recLookup q (recCanon fs) = recLookup q fs := by
  induction fs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [recCanon, recLookup]
    by_cases hq : q = k
    · subst hq; simp [recLookup_insertSorted_same]
    · simp [hq, recLookup_insertSorted_ne k q v (recCanon tl) hq, ih]

/-- Helper: in a strictly-ascending list, any key smaller than the head is absent. -/
theorem recLookup_none_of_lt_head (q k : FieldId) (v : Val) (fs : List (FieldId × Val))
    (hs : isSortedFields ((k, v) :: fs)) (hlt : q < k) :
    recLookup q ((k, v) :: fs) = none := by
  induction fs generalizing k v with
  | nil =>
    have hne : q ≠ k := Nat.ne_of_lt hlt
    simp [recLookup, hne]
  | cons hd tl ih =>
    rcases hd with ⟨k2, v2⟩
    rcases hs with ⟨hk12, hrest⟩
    have hne : q ≠ k := Nat.ne_of_lt hlt
    simp only [recLookup, hne, ↓reduceIte]
    exact ih k2 v2 hrest (Nat.lt_trans hlt hk12)

/-- Theorem 3.5 (Canonical Record Extensionality):
    Two strictly-ascending records with identical lookups are structurally equal. -/
theorem sorted_eq_of_lookup_eq :
    ∀ (a b : List (FieldId × Val)),
      isSortedFields a → isSortedFields b →
      (∀ q, recLookup q a = recLookup q b) → a = b
  | [], [], _, _, _ => rfl
  | [], (kb, vb) :: tb, _, _, hlook => by
    have h := hlook kb
    simp [recLookup] at h
  | (ka, va) :: ta, [], _, _, hlook => by
    have h := hlook ka
    simp [recLookup] at h
  | (ka, va) :: ta, (kb, vb) :: tb, hsa, hsb, hlook => by
    by_cases hlt : ka < kb
    · have h := hlook ka
      rw [recLookup_none_of_lt_head ka kb vb tb hsb hlt] at h
      simp [recLookup] at h
    · by_cases hgt : kb < ka
      · have h := hlook kb
        rw [recLookup_none_of_lt_head kb ka va ta hsa hgt] at h
        simp [recLookup] at h
      · have hkeq : ka = kb := Nat.le_antisymm (Nat.le_of_not_lt hgt) (Nat.le_of_not_lt hlt)
        subst hkeq
        have hveq : va = vb := by
          have h := hlook ka
          simp [recLookup] at h
          exact h
        subst hveq
        have hta : isSortedFields ta := by
          cases ta with
          | nil => trivial
          | cons hd tl => exact hsa.2
        have htb : isSortedFields tb := by
          cases tb with
          | nil => trivial
          | cons hd tl => exact hsb.2
        have htl : ∀ q, recLookup q ta = recLookup q tb := by
          intro q
          by_cases hqk : q = ka
          · subst hqk
            cases ta with
            | nil =>
              cases tb with
              | nil => rfl
              | cons hdb tlb =>
                rcases hdb with ⟨kb2, vb2⟩
                rw [recLookup_none_of_lt_head q kb2 vb2 tlb hsb.2 hsb.1]
                rfl
            | cons hda tla =>
              rcases hda with ⟨ka2, va2⟩
              cases tb with
              | nil =>
                rw [recLookup_none_of_lt_head q ka2 va2 tla hsa.2 hsa.1]
                rfl
              | cons hdb tlb =>
                rcases hdb with ⟨kb2, vb2⟩
                rw [recLookup_none_of_lt_head q ka2 va2 tla hsa.2 hsa.1,
                    recLookup_none_of_lt_head q kb2 vb2 tlb hsb.2 hsb.1]
          · have h := hlook q
            simp [recLookup, hqk] at h
            exact h
        rw [sorted_eq_of_lookup_eq ta tb hta htb htl]

/-- Theorem 3.6 (Canonicalization Extensionality):
    Two field lists with identical lookups canonicalize to the exact same record. -/
theorem recCanon_eq_of_lookup_eq (a b : List (FieldId × Val))
    (hlook : ∀ q, recLookup q a = recLookup q b) :
    recCanon a = recCanon b := by
  apply sorted_eq_of_lookup_eq (recCanon a) (recCanon b) (recCanon_sorted a) (recCanon_sorted b)
  intro q
  rw [recLookup_recCanon, recLookup_recCanon, hlook q]

/-- Lexical environment mapping variable IDs to optional runtime values. -/
abbrev Env := VarId → Option Val

/-- Extend environment `env` with binding `x ↦ v`. -/
def envExtend (env : Env) (x : VarId) (v : Val) : Env :=
  fun y => if y = x then some v else env y

/-- Expression / block evaluation outcome. -/
inductive EvalOutcome where
  | ok   : Val → EvalOutcome
  | ret  : Val → EvalOutcome
  | trap : Nat → EvalOutcome
  deriving DecidableEq, Repr

/-- Complete expression / block evaluation result including observable `Trace` and `CtTrace`. -/
structure EvalRes where
  outcome : EvalOutcome
  trace   : Trace
  ctTrace : CtTrace
  deriving DecidableEq, Repr

/-- Field-list evaluation outcome. -/
inductive FieldsOutcome where
  | ok   : List (FieldId × Val) → FieldsOutcome
  | ret  : Val → FieldsOutcome
  | trap : Nat → FieldsOutcome
  deriving DecidableEq, Repr

/-- Field-list evaluation result. -/
structure FieldsRes where
  outcome : FieldsOutcome
  trace   : Trace
  ctTrace : CtTrace
  deriving DecidableEq, Repr

/-- Statement / statement-sequence evaluation outcome. -/
inductive StmtOutcome where
  | cont : Env → List (FieldId × Val) → StmtOutcome
  | ret  : Val → StmtOutcome
  | trap : Nat → StmtOutcome

/-- Statement / statement-sequence evaluation result. -/
structure StmtRes where
  outcome : StmtOutcome
  trace   : Trace
  ctTrace : CtTrace

/-- Big-step expression evaluator (total, structural recursion on `Expr`). -/
def evalExpr (env : Env) : Expr → EvalRes
  | .litInt n => ⟨.ok (.int n), [], []⟩
  | .litBool b => ⟨.ok (.bool b), [], []⟩
  | .var x =>
    match env x with
    | some v => ⟨.ok v, [], []⟩
    | none => ⟨.trap ERR_UNBOUND_VAR, [], [.ctTrap ERR_UNBOUND_VAR]⟩
  | .add a b =>
    let ra := evalExpr env a
    match ra.outcome with
    | .ok (.int va) =>
      let rb := evalExpr env b
      match rb.outcome with
      | .ok (.int vb) => ⟨.ok (.int (va + vb)), ra.trace ++ rb.trace, ra.ctTrace ++ rb.ctTrace⟩
      | .ok _ => ⟨.trap ERR_TYPE_MISMATCH, ra.trace ++ rb.trace, ra.ctTrace ++ rb.ctTrace ++ [.ctTrap ERR_TYPE_MISMATCH]⟩
      | .ret v => ⟨.ret v, ra.trace ++ rb.trace, ra.ctTrace ++ rb.ctTrace⟩
      | .trap c => ⟨.trap c, ra.trace ++ rb.trace, ra.ctTrace ++ rb.ctTrace⟩
    | .ok _ => ⟨.trap ERR_TYPE_MISMATCH, ra.trace, ra.ctTrace ++ [.ctTrap ERR_TYPE_MISMATCH]⟩
    | .ret v => ⟨.ret v, ra.trace, ra.ctTrace⟩
    | .trap c => ⟨.trap c, ra.trace, ra.ctTrace⟩
  | .sub a b =>
    let ra := evalExpr env a
    match ra.outcome with
    | .ok (.int va) =>
      let rb := evalExpr env b
      match rb.outcome with
      | .ok (.int vb) => ⟨.ok (.int (va - vb)), ra.trace ++ rb.trace, ra.ctTrace ++ rb.ctTrace⟩
      | .ok _ => ⟨.trap ERR_TYPE_MISMATCH, ra.trace ++ rb.trace, ra.ctTrace ++ rb.ctTrace ++ [.ctTrap ERR_TYPE_MISMATCH]⟩
      | .ret v => ⟨.ret v, ra.trace ++ rb.trace, ra.ctTrace ++ rb.ctTrace⟩
      | .trap c => ⟨.trap c, ra.trace ++ rb.trace, ra.ctTrace ++ rb.ctTrace⟩
    | .ok _ => ⟨.trap ERR_TYPE_MISMATCH, ra.trace, ra.ctTrace ++ [.ctTrap ERR_TYPE_MISMATCH]⟩
    | .ret v => ⟨.ret v, ra.trace, ra.ctTrace⟩
    | .trap c => ⟨.trap c, ra.trace, ra.ctTrace⟩
  | .eqOp a b =>
    let ra := evalExpr env a
    match ra.outcome with
    | .ok (.int va) =>
      let rb := evalExpr env b
      match rb.outcome with
      | .ok (.int vb) => ⟨.ok (.bool (va == vb)), ra.trace ++ rb.trace, ra.ctTrace ++ rb.ctTrace⟩
      | .ok _ => ⟨.trap ERR_TYPE_MISMATCH, ra.trace ++ rb.trace, ra.ctTrace ++ rb.ctTrace ++ [.ctTrap ERR_TYPE_MISMATCH]⟩
      | .ret v => ⟨.ret v, ra.trace ++ rb.trace, ra.ctTrace ++ rb.ctTrace⟩
      | .trap c => ⟨.trap c, ra.trace ++ rb.trace, ra.ctTrace ++ rb.ctTrace⟩
    | .ok _ => ⟨.trap ERR_TYPE_MISMATCH, ra.trace, ra.ctTrace ++ [.ctTrap ERR_TYPE_MISMATCH]⟩
    | .ret v => ⟨.ret v, ra.trace, ra.ctTrace⟩
    | .trap c => ⟨.trap c, ra.trace, ra.ctTrace⟩
  | .ltOp a b =>
    let ra := evalExpr env a
    match ra.outcome with
    | .ok (.int va) =>
      let rb := evalExpr env b
      match rb.outcome with
      | .ok (.int vb) => ⟨.ok (.bool (va < vb)), ra.trace ++ rb.trace, ra.ctTrace ++ rb.ctTrace⟩
      | .ok _ => ⟨.trap ERR_TYPE_MISMATCH, ra.trace ++ rb.trace, ra.ctTrace ++ rb.ctTrace ++ [.ctTrap ERR_TYPE_MISMATCH]⟩
      | .ret v => ⟨.ret v, ra.trace ++ rb.trace, ra.ctTrace ++ rb.ctTrace⟩
      | .trap c => ⟨.trap c, ra.trace ++ rb.trace, ra.ctTrace ++ rb.ctTrace⟩
    | .ok _ => ⟨.trap ERR_TYPE_MISMATCH, ra.trace, ra.ctTrace ++ [.ctTrap ERR_TYPE_MISMATCH]⟩
    | .ret v => ⟨.ret v, ra.trace, ra.ctTrace⟩
    | .trap c => ⟨.trap c, ra.trace, ra.ctTrace⟩
  | .ifThenElse c t e =>
    let rc := evalExpr env c
    match rc.outcome with
    | .ok (.bool true) =>
      let rt := evalExpr env t
      ⟨rt.outcome, rc.trace ++ rt.trace, rc.ctTrace ++ [.ctBranch true] ++ rt.ctTrace⟩
    | .ok (.bool false) =>
      let re := evalExpr env e
      ⟨re.outcome, rc.trace ++ re.trace, rc.ctTrace ++ [.ctBranch false] ++ re.ctTrace⟩
    | .ok _ => ⟨.trap ERR_TYPE_MISMATCH, rc.trace, rc.ctTrace ++ [.ctTrap ERR_TYPE_MISMATCH]⟩
    | .ret v => ⟨.ret v, rc.trace, rc.ctTrace⟩
    | .trap code => ⟨.trap code, rc.trace, rc.ctTrace⟩
  | .fieldProj e f =>
    let re := evalExpr env e
    match re.outcome with
    | .ok (.record fs) =>
      match recLookup f fs with
      | some v => ⟨.ok v, re.trace, re.ctTrace⟩
      | none => ⟨.trap ERR_MISSING_FIELD, re.trace, re.ctTrace ++ [.ctTrap ERR_MISSING_FIELD]⟩
    | .ok _ => ⟨.trap ERR_TYPE_MISMATCH, re.trace, re.ctTrace ++ [.ctTrap ERR_TYPE_MISMATCH]⟩
    | .ret v => ⟨.ret v, re.trace, re.ctTrace⟩
    | .trap code => ⟨.trap code, re.trace, re.ctTrace⟩
  | .recordLit fs =>
    let rf := evalFieldExprs env fs
    match rf.outcome with
    | .ok kvs => ⟨.ok (.record (recCanon kvs)), rf.trace, rf.ctTrace⟩
    | .ret v => ⟨.ret v, rf.trace, rf.ctTrace⟩
    | .trap code => ⟨.trap code, rf.trace, rf.ctTrace⟩
  | .emitExpr p e =>
    let re := evalExpr env e
    match re.outcome with
    | .ok (.int n) => ⟨.ok .unit, re.trace ++ [(p, n)], re.ctTrace ++ [.ctEmit p]⟩
    | .ok _ => ⟨.trap ERR_TYPE_MISMATCH, re.trace, re.ctTrace ++ [.ctTrap ERR_TYPE_MISMATCH]⟩
    | .ret v => ⟨.ret v, re.trace, re.ctTrace⟩
    | .trap code => ⟨.trap code, re.trace, re.ctTrace⟩
  | .trapExpr code => ⟨.trap code, [], [.ctTrap code]⟩
where
  /-- Evaluate record literal field expressions left-to-right, accumulating `(FieldId × Val)`
      in reverse-prepend order (`recInsertSorted` / `recCanon` handles canonical order;
      when keys are unique, order in `kvs` is irrelevant for `recCanon`). -/
  evalFieldExprs (env : Env) : List (FieldId × Expr) → FieldsRes
    | [] => ⟨.ok [], [], []⟩
    | (f, e) :: more =>
      let re := evalExpr env e
      match re.outcome with
      | .ok v =>
        let rm := evalFieldExprs env more
        match rm.outcome with
        | .ok kvs => ⟨.ok ((f, v) :: kvs), re.trace ++ rm.trace, re.ctTrace ++ rm.ctTrace⟩
        | .ret vr => ⟨.ret vr, re.trace ++ rm.trace, re.ctTrace ++ rm.ctTrace⟩
        | .trap c => ⟨.trap c, re.trace ++ rm.trace, re.ctTrace ++ rm.ctTrace⟩
      | .ret vr => ⟨.ret vr, re.trace, re.ctTrace⟩
      | .trap c => ⟨.trap c, re.trace, re.ctTrace⟩

/-- Helper: execute `n` iterations of a `for x in 0..n` loop body (fuel-bounded). -/
def evalForIters (evalBody : Env → StmtRes) (x : VarId) :
    Nat → Nat → Env → List (FieldId × Val) → StmtRes
  | _, 0, env, exp => ⟨.cont env exp, [], []⟩
  | idx, n + 1, env, exp =>
    let envLoop := envExtend env x (.int (Int.ofNat idx))
    let rb := evalBody envLoop
    match rb.outcome with
    | .cont _ _ =>
      let rn := evalForIters evalBody x (idx + 1) n env exp
      ⟨rn.outcome, rb.trace ++ rn.trace, rb.ctTrace ++ rn.ctTrace⟩
    | .ret v => ⟨.ret v, rb.trace, rb.ctTrace⟩
    | .trap c => ⟨.trap c, rb.trace, rb.ctTrace⟩

/-- Big-step statement and statement-list evaluator (fuel-indexed for nested `if`/`for` blocks). -/
def evalStmtsFuel : Nat → Env → List (FieldId × Val) → List Stmt → StmtRes
  | _, env, exp, [] => ⟨.cont env exp, [], []⟩
  | 0, _, _, _ :: _ => ⟨.trap ERR_OUT_OF_FUEL, [], [.ctTrap ERR_OUT_OF_FUEL]⟩
  | fuel + 1, env, exp, s :: more =>
    let rs := evalStmtFuel fuel env exp s
    match rs.outcome with
    | .cont env1 exp1 =>
      let rm := evalStmtsFuel (fuel + 1) env1 exp1 more
      ⟨rm.outcome, rs.trace ++ rm.trace, rs.ctTrace ++ rm.ctTrace⟩
    | .ret v => ⟨.ret v, rs.trace, rs.ctTrace⟩
    | .trap c => ⟨.trap c, rs.trace, rs.ctTrace⟩
where
  /-- Evaluate a single statement in `(env, exp)`. -/
  evalStmtFuel (fuel : Nat) (env : Env) (exp : List (FieldId × Val)) : Stmt → StmtRes
    | .localBind x e =>
      let re := evalExpr env e
      match re.outcome with
      | .ok v => ⟨.cont (envExtend env x v) exp, re.trace, re.ctTrace⟩
      | .ret vr => ⟨.ret vr, re.trace, re.ctTrace⟩
      | .trap c => ⟨.trap c, re.trace, re.ctTrace⟩
    | .dotBind f e =>
      let re := evalExpr env e
      match re.outcome with
      | .ok v => ⟨.cont (envExtend env f v) (exp ++ [(f, v)]), re.trace, re.ctTrace⟩
      | .ret vr => ⟨.ret vr, re.trace, re.ctTrace⟩
      | .trap c => ⟨.trap c, re.trace, re.ctTrace⟩
    | .exprStmt e =>
      let re := evalExpr env e
      match re.outcome with
      | .ok _ => ⟨.cont env exp, re.trace, re.ctTrace⟩
      | .ret vr => ⟨.ret vr, re.trace, re.ctTrace⟩
      | .trap c => ⟨.trap c, re.trace, re.ctTrace⟩
    | .retStmt e =>
      let re := evalExpr env e
      match re.outcome with
      | .ok v => ⟨.ret v, re.trace, re.ctTrace⟩
      | .ret vr => ⟨.ret vr, re.trace, re.ctTrace⟩
      | .trap c => ⟨.trap c, re.trace, re.ctTrace⟩
    | .ifStmt c ts _ eb =>
      let rc := evalExpr env c
      match rc.outcome with
      | .ok (.bool true) =>
        let rt := evalStmtsFuel fuel env [] ts
        match rt.outcome with
        | .cont _ _ => ⟨.cont env exp, rc.trace ++ rt.trace, rc.ctTrace ++ [.ctBranch true] ++ rt.ctTrace⟩
        | .ret v => ⟨.ret v, rc.trace ++ rt.trace, rc.ctTrace ++ [.ctBranch true] ++ rt.ctTrace⟩
        | .trap code => ⟨.trap code, rc.trace ++ rt.trace, rc.ctTrace ++ [.ctBranch true] ++ rt.ctTrace⟩
      | .ok (.bool false) =>
        match eb with
        | none => ⟨.cont env exp, rc.trace, rc.ctTrace ++ [.ctBranch false]⟩
        | some (es, _) =>
          let re := evalStmtsFuel fuel env [] es
          match re.outcome with
          | .cont _ _ => ⟨.cont env exp, rc.trace ++ re.trace, rc.ctTrace ++ [.ctBranch false] ++ re.ctTrace⟩
          | .ret v => ⟨.ret v, rc.trace ++ re.trace, rc.ctTrace ++ [.ctBranch false] ++ re.ctTrace⟩
          | .trap code => ⟨.trap code, rc.trace ++ re.trace, rc.ctTrace ++ [.ctBranch false] ++ re.ctTrace⟩
      | .ok _ => ⟨.trap ERR_TYPE_MISMATCH, rc.trace, rc.ctTrace ++ [.ctTrap ERR_TYPE_MISMATCH]⟩
      | .ret v => ⟨.ret v, rc.trace, rc.ctTrace⟩
      | .trap code => ⟨.trap code, rc.trace, rc.ctTrace⟩
    | .forStmt x iter bs _ =>
      let ri := evalExpr env iter
      match ri.outcome with
      | .ok (.int n) =>
        let trips := n.toNat
        let rl := evalForIters (fun e => evalStmtsFuel fuel e [] bs) x 0 trips env exp
        ⟨rl.outcome, ri.trace ++ rl.trace, ri.ctTrace ++ [.ctLoop trips] ++ rl.ctTrace⟩
      | .ok _ => ⟨.trap ERR_TYPE_MISMATCH, ri.trace, ri.ctTrace ++ [.ctTrap ERR_TYPE_MISMATCH]⟩
      | .ret v => ⟨.ret v, ri.trace, ri.ctTrace⟩
      | .trap code => ⟨.trap code, ri.trace, ri.ctTrace⟩

/-- Big-step block evaluator:
    - Form 1 (`tail = some e`): evaluates `stmts`, then evaluates trailing `e`.
    - Form 2 (`tail = none`, `exposed ≠ []`): evaluates `stmts`, returns `.record (recCanon exposed)`.
    - Form 0 (`tail = none`, `exposed = []`): evaluates `stmts`, traps with `ERR_EMPTY_BLOCK`. -/
def evalBlock (fuel : Nat) (env : Env) (b : Block) : EvalRes :=
  let rs := evalStmtsFuel fuel env [] b.stmts
  match rs.outcome with
  | .cont env1 exp1 =>
    match b.tail with
    | some e =>
      let re := evalExpr env1 e
      ⟨re.outcome, rs.trace ++ re.trace, rs.ctTrace ++ re.ctTrace⟩
    | none =>
      match exp1 with
      | [] => ⟨.trap ERR_EMPTY_BLOCK, rs.trace, rs.ctTrace ++ [.ctTrap ERR_EMPTY_BLOCK]⟩
      | _ :: _ => ⟨.ok (.record (recCanon exp1)), rs.trace, rs.ctTrace⟩
  | .ret v => ⟨.ret v, rs.trace, rs.ctTrace⟩
  | .trap c => ⟨.trap c, rs.trace, rs.ctTrace⟩

/-- Theorem 3.7 (Sequential Composition of Statement Lists):
    Evaluating `s1 ++ s2` equals evaluating `s1` and feeding its resulting `(env, exp)`
    into `s2`, concatenating both observable `Trace` and constant-time `CtTrace`
    and short-circuiting identically on `ret` and `trap`. -/
theorem evalStmtsFuel_append (fuel : Nat) (env : Env) (exp : List (FieldId × Val))
    (s1 s2 : List Stmt) :
    evalStmtsFuel (fuel + 1) env exp (s1 ++ s2) =
      let r1 := evalStmtsFuel (fuel + 1) env exp s1
      match r1.outcome with
      | .cont env1 exp1 =>
        let r2 := evalStmtsFuel (fuel + 1) env1 exp1 s2
        ⟨r2.outcome, r1.trace ++ r2.trace, r1.ctTrace ++ r2.ctTrace⟩
      | .ret v => ⟨.ret v, r1.trace, r1.ctTrace⟩
      | .trap c => ⟨.trap c, r1.trace, r1.ctTrace⟩ := by
  induction s1 generalizing env exp with
  | nil =>
    simp [evalStmtsFuel]
  | cons hd tl ih =>
    simp only [List.cons_append, evalStmtsFuel]
    cases h : (evalStmtsFuel.evalStmtFuel fuel env exp hd).outcome with
    | cont env1 exp1 =>
      simp only [ih env1 exp1]
      cases h2 : (evalStmtsFuel (fuel + 1) env1 exp1 tl).outcome <;>
        simp [List.append_assoc]
    | ret v => rfl
    | trap c => rfl

/-- Free-variable check for expressions. -/
def freeInExpr (x : VarId) : Expr → Bool
  | .litInt _ => false
  | .litBool _ => false
  | .var y => x == y
  | .add a b => freeInExpr x a || freeInExpr x b
  | .sub a b => freeInExpr x a || freeInExpr x b
  | .eqOp a b => freeInExpr x a || freeInExpr x b
  | .ltOp a b => freeInExpr x a || freeInExpr x b
  | .ifThenElse c t e => freeInExpr x c || freeInExpr x t || freeInExpr x e
  | .fieldProj e _ => freeInExpr x e
  | .recordLit fs => freeInFieldExprs x fs
  | .emitExpr _ e => freeInExpr x e
  | .trapExpr _ => false
where
  /-- Free-variable check for field-expression lists. -/
  freeInFieldExprs (x : VarId) : List (FieldId × Expr) → Bool
    | [] => false
    | (_, e) :: more => freeInExpr x e || freeInFieldExprs x more

mutual
  /-- Theorem 3.8 (Expression Environment Coincidence):
      If two environments agree on all free variables of `e`, `evalExpr` returns the
      exact same `EvalRes` (outcome, `Trace`, and `CtTrace`). -/
  theorem evalExpr_env_agree :
      ∀ (e : Expr) (env1 env2 : Env),
        (∀ x, freeInExpr x e = true → env1 x = env2 x) →
        evalExpr env1 e = evalExpr env2 e
    | .litInt _, _, _, _ => rfl
    | .litBool _, _, _, _ => rfl
    | .var y, env1, env2, h => by
      have hy : env1 y = env2 y := h y (by simp [freeInExpr])
      simp [evalExpr, hy]
    | .add a b, env1, env2, h => by
      have ha := evalExpr_env_agree a env1 env2 (fun x hx => h x (by simp [freeInExpr, hx]))
      have hb := evalExpr_env_agree b env1 env2 (fun x hx => h x (by simp [freeInExpr, hx]))
      simp [evalExpr, ha, hb]
    | .sub a b, env1, env2, h => by
      have ha := evalExpr_env_agree a env1 env2 (fun x hx => h x (by simp [freeInExpr, hx]))
      have hb := evalExpr_env_agree b env1 env2 (fun x hx => h x (by simp [freeInExpr, hx]))
      simp [evalExpr, ha, hb]
    | .eqOp a b, env1, env2, h => by
      have ha := evalExpr_env_agree a env1 env2 (fun x hx => h x (by simp [freeInExpr, hx]))
      have hb := evalExpr_env_agree b env1 env2 (fun x hx => h x (by simp [freeInExpr, hx]))
      simp [evalExpr, ha, hb]
    | .ltOp a b, env1, env2, h => by
      have ha := evalExpr_env_agree a env1 env2 (fun x hx => h x (by simp [freeInExpr, hx]))
      have hb := evalExpr_env_agree b env1 env2 (fun x hx => h x (by simp [freeInExpr, hx]))
      simp [evalExpr, ha, hb]
    | .ifThenElse c t e, env1, env2, h => by
      have hc := evalExpr_env_agree c env1 env2 (fun x hx => h x (by simp [freeInExpr, hx]))
      have ht := evalExpr_env_agree t env1 env2 (fun x hx => h x (by simp [freeInExpr, hx]))
      have he := evalExpr_env_agree e env1 env2 (fun x hx => h x (by simp [freeInExpr, hx]))
      simp [evalExpr, hc, ht, he]
    | .fieldProj e f, env1, env2, h => by
      have he := evalExpr_env_agree e env1 env2 (fun x hx => h x (by simp [freeInExpr, hx]))
      simp [evalExpr, he]
    | .recordLit fs, env1, env2, h => by
      have hf := evalFieldExprs_env_agree fs env1 env2 (fun x hx => h x (by simp [freeInExpr, hx]))
      simp [evalExpr, hf]
    | .emitExpr p e, env1, env2, h => by
      have he := evalExpr_env_agree e env1 env2 (fun x hx => h x (by simp [freeInExpr, hx]))
      simp [evalExpr, he]
    | .trapExpr _, _, _, _ => rfl

  /-- Theorem 3.9 (Field-Expression List Environment Coincidence):
      Paired coincidence theorem for `evalFieldExprs`. -/
  theorem evalFieldExprs_env_agree :
      ∀ (fs : List (FieldId × Expr)) (env1 env2 : Env),
        (∀ x, freeInExpr.freeInFieldExprs x fs = true → env1 x = env2 x) →
        evalExpr.evalFieldExprs env1 fs = evalExpr.evalFieldExprs env2 fs
    | [], _, _, _ => rfl
    | (_, e) :: more, env1, env2, h => by
      have he := evalExpr_env_agree e env1 env2 (fun x hx => h x (by simp [freeInExpr.freeInFieldExprs, hx]))
      have hm := evalFieldExprs_env_agree more env1 env2 (fun x hx => h x (by simp [freeInExpr.freeInFieldExprs, hx]))
      simp [evalExpr.evalFieldExprs, he, hm]
end

/-- Theorem 3.10 (Fresh Binding Frame Lemma for Expressions):
    Binding a variable `x` that is not free in `e` does not alter `evalExpr`. -/
theorem evalExpr_bind_fresh (e : Expr) (env : Env) (x : VarId) (v : Val)
    (hfresh : freeInExpr x e = false) :
    evalExpr (envExtend env x v) e = evalExpr env e := by
  apply evalExpr_env_agree
  intro y hy
  have hne : y ≠ x := by
    intro heq; subst heq; rw [hfresh] at hy; cases hy
  simp [envExtend, hne]

/-- Theorem 3.11 (Fresh Binding Frame Lemma for Field-Expression Lists):
    Binding a variable `x` not free in `fs` does not alter `evalFieldExprs`. -/
theorem evalFieldExprs_bind_fresh (fs : List (FieldId × Expr)) (env : Env) (x : VarId) (v : Val)
    (hfresh : freeInExpr.freeInFieldExprs x fs = false) :
    evalExpr.evalFieldExprs (envExtend env x v) fs = evalExpr.evalFieldExprs env fs := by
  apply evalFieldExprs_env_agree
  intro y hy
  have hne : y ≠ x := by
    intro heq; subst heq; rw [hfresh] at hy; cases hy
  simp [envExtend, hne]


/-! ============================================================================
    Part 4: Dot-Assigned Blocks vs Trailing Record Literals — Equivalence
    ============================================================================ -/

/-- Check whether `k` occurs in a list of field IDs. -/
def fieldIdMem (k : FieldId) : List FieldId → Bool
  | [] => false
  | h :: t => (k == h) || fieldIdMem k t

/-- Check whether a list of field IDs has no duplicates. -/
def noDupFieldIds : List FieldId → Bool
  | [] => true
  | h :: t => !(fieldIdMem h t) && noDupFieldIds t

/-- Check whether record fields have no duplicate keys. -/
def fieldsNoDup (fs : List (FieldId × Expr)) : Bool :=
  noDupFieldIds (fs.map Prod.fst)

/-- Check that no earlier field name `f` is referenced free in any later field's expression.
    This is the exact non-capture precondition required for `.f = e` bindings to be
    semantically equivalent to `{ f: e, ... }`. -/
def noFieldCapture : List (FieldId × Expr) → Bool
  | [] => true
  | (f, _) :: more => !(freeInExpr.freeInFieldExprs f more) && noFieldCapture more

/-- Collect top-level exposed field names bound by `.f = e;` statements in a statement list. -/
def exposedNames : List Stmt → List FieldId
  | [] => []
  | .dotBind f _ :: more => f :: exposedNames more
  | _ :: more => exposedNames more

/-- Classify a block into its Zed four-form category (`Form 0`–`Form 3` or error). -/
def classifyBlock (b : Block) : BlockForm :=
  let exp := exposedNames b.stmts
  if !(noDupFieldIds exp) then .errDupField
  else
    match exp, b.tail with
    | [], none => .form0Empty
    | [], some _ => .form1BareExpr
    | _ :: _, none => .form2ExposedDot exp
    | _ :: _, some _ => .errBareWithExpose

/-- Convert record literal field pairs into a sequence of dot-assigned statements. -/
def fieldsToDotStmts : List (FieldId × Expr) → List Stmt
  | [] => []
  | (f, e) :: more => .dotBind f e :: fieldsToDotStmts more

/-- Static eligibility predicate for sugaring a trailing record literal into dot-assigned statements. -/
def canSugarBlock (b : Block) : Bool :=
  match b.tail with
  | some (.recordLit fs) =>
    (exposedNames b.stmts == []) && !(fs.isEmpty) && fieldsNoDup fs && noFieldCapture fs
  | _ => false

/-- Transform a Form 1 trailing-record-literal block into an equivalent Form 2 dot-assigned block.
    Fail-closed: returns `b` unchanged whenever `canSugarBlock b = false`. -/
def sugarBlock (b : Block) : Block :=
  if canSugarBlock b then
    match b.tail with
    | some (.recordLit fs) =>
      { stmts := b.stmts ++ fieldsToDotStmts fs, tail := none, cryptosafe := b.cryptosafe }
    | _ => b
  else b

/-- Split a statement list into `(prefixStmts, trailingDotFields)` where `trailingDotFields`
    is the maximal suffix of `.dotBind` statements. -/
def splitTrailingDots : List Stmt → List Stmt × List (FieldId × Expr)
  | [] => ([], [])
  | s :: more =>
    let (pre, dots) := splitTrailingDots more
    match pre, s with
    | [], .dotBind f e => ([], (f, e) :: dots)
    | _, _ => (s :: pre, dots)

/-- Static eligibility predicate for desugaring a Form 2 dot-assigned block back to a
    Form 1 trailing record literal block. -/
def canDesugarBlock (b : Block) : Bool :=
  match b.tail with
  | none =>
    let (pre, dots) := splitTrailingDots b.stmts
    (exposedNames pre == []) && !(dots.isEmpty) && fieldsNoDup dots && noFieldCapture dots
  | some _ => false

/-- Reverse transformation: convert a Form 2 dot-assigned block into an equivalent Form 1
    trailing-record-literal block. Fail-closed on ineligible blocks. -/
def desugarBlock (b : Block) : Block :=
  if canDesugarBlock b then
    let (pre, dots) := splitTrailingDots b.stmts
    { stmts := pre, tail := some (.recordLit dots), cryptosafe := b.cryptosafe }
  else b

/-- Helper: `exposedNames` distributes over list append. -/
theorem exposedNames_append (s1 s2 : List Stmt) :
    exposedNames (s1 ++ s2) = exposedNames s1 ++ exposedNames s2 := by
  induction s1 with
  | nil => rfl
  | cons hd tl ih =>
    cases hd <;> simp [exposedNames, ih]

/-- Helper: `exposedNames (fieldsToDotStmts fs)` equals `fs.map Prod.fst`. -/
theorem exposedNames_fieldsToDotStmts (fs : List (FieldId × Expr)) :
    exposedNames (fieldsToDotStmts fs) = fs.map Prod.fst := by
  induction fs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨f, e⟩
    simp [fieldsToDotStmts, exposedNames, ih]

/-- Helper: `evalForIters` preserves the outer `exp` list whenever it completes normally. -/
theorem evalForIters_preserves_exp (evalBody : Env → StmtRes) (x : VarId) :
    ∀ (k idx : Nat) (env0 : Env) (exp0 : List (FieldId × Val)) (env' : Env) (exp' : List (FieldId × Val)),
      (evalForIters evalBody x idx k env0 exp0).outcome = .cont env' exp' → exp' = exp0
  | 0, _, _, _, _, _, h => by
    simp [evalForIters] at h
    exact h.2.symm
  | k + 1, idx, env0, exp0, env', exp', h => by
    simp only [evalForIters] at h
    cases hb : (evalBody (envExtend env0 x (.int (Int.ofNat idx)))).outcome with
    | cont _ _ =>
      rw [hb] at h
      exact evalForIters_preserves_exp evalBody x k (idx + 1) env0 exp0 env' exp' h
    | ret _ => rw [hb] at h; cases h
    | trap _ => rw [hb] at h; cases h

/-- Helper: evaluating a single non-`dotBind` statement preserves `exp` verbatim. -/
theorem evalStmtFuel_no_exposed (fuel : Nat) (env : Env) (exp : List (FieldId × Val))
    (s : Stmt) (hnd : ∀ f e, s ≠ .dotBind f e) :
    ∀ env1 exp1, (evalStmtsFuel.evalStmtFuel fuel env exp s).outcome = .cont env1 exp1 → exp1 = exp := by
  intro env1 exp1 h
  cases s with
  | dotBind f e => exact absurd rfl (hnd f e)
  | localBind x e =>
    simp only [evalStmtsFuel.evalStmtFuel] at h
    cases hre : (evalExpr env e).outcome <;> rw [hre] at h <;> cases h; rfl
  | exprStmt e =>
    simp only [evalStmtsFuel.evalStmtFuel] at h
    cases hre : (evalExpr env e).outcome <;> rw [hre] at h <;> cases h; rfl
  | retStmt e =>
    simp only [evalStmtsFuel.evalStmtFuel] at h
    cases hre : (evalExpr env e).outcome <;> rw [hre] at h <;> cases h
  | ifStmt c ts _ eb =>
    unfold evalStmtsFuel.evalStmtFuel at h
    dsimp only at h
    split at h
    · split at h <;> cases h; rfl
    · split at h
      · cases h; rfl
      · split at h <;> cases h; rfl
    · cases h
    · cases h
    · cases h
  | forStmt x iter bs _ =>
    simp only [evalStmtsFuel.evalStmtFuel] at h
    cases hri : (evalExpr env iter).outcome with
    | ret _ => rw [hri] at h; cases h
    | trap _ => rw [hri] at h; cases h
    | ok v =>
      rw [hri] at h
      cases v with
      | bool _ | unit | record _ => cases h
      | int n =>
        exact evalForIters_preserves_exp (fun e => evalStmtsFuel fuel e [] bs) x n.toNat 0 env exp env1 exp1 h

/-- Theorem 4.1 (Non-Exposing Statement Preservation):
    If `exposedNames ss = []`, then evaluating `ss` from `(env, exp)` preserves `exp` verbatim
    whenever it completes normally. -/
theorem evalStmtsFuel_no_exposed (fuel : Nat) (env : Env) (exp : List (FieldId × Val))
    (ss : List Stmt) (hno : exposedNames ss = []) :
    ∀ env1 exp1, (evalStmtsFuel (fuel + 1) env exp ss).outcome = .cont env1 exp1 → exp1 = exp := by
  induction ss generalizing env exp with
  | nil =>
    intro env1 exp1 h
    simp [evalStmtsFuel] at h
    exact h.2.symm
  | cons hd tl ih =>
    intro env1 exp1 h
    have hnd : ∀ f e, hd ≠ .dotBind f e := by
      intro f e heq; subst heq; simp [exposedNames] at hno
    have hnoTl : exposedNames tl = [] := by
      cases hd with
      | dotBind f e => exact absurd rfl (hnd f e)
      | localBind _ _ | ifStmt _ _ _ _ | forStmt _ _ _ _ | exprStmt _ | retStmt _ => exact hno
    simp only [evalStmtsFuel] at h
    cases hhd : (evalStmtsFuel.evalStmtFuel fuel env exp hd).outcome with
    | cont env0 exp0 =>
      rw [hhd] at h
      have hexp0 : exp0 = exp := evalStmtFuel_no_exposed fuel env exp hd hnd env0 exp0 hhd
      rw [hexp0] at h
      exact ih env0 exp hnoTl env1 exp1 h
    | ret _ => rw [hhd] at h; cases h
    | trap _ => rw [hhd] at h; cases h

/-- Theorem 4.2 (Core Lockstep Simulation: Record Literal Fields ↔ Dot-Assigned Statements):
    Under `noFieldCapture fs`, evaluating `fieldsToDotStmts fs` from `(env, exp)` matches
    `evalExpr.evalFieldExprs env fs` on EVERY observable component:
    - On `.ok kvs`, dot-statements continue with `exp ++ kvs`, identical `Trace`, and identical `CtTrace`.
    - On `.ret v`, dot-statements return `v` with identical `Trace` and `CtTrace`.
    - On `.trap c`, dot-statements trap with `c` with identical `Trace` and `CtTrace`. -/
theorem evalFieldExprs_eq_evalDotStmts (fuel : Nat) (fs : List (FieldId × Expr))
    (hnc : noFieldCapture fs = true) :
    ∀ (env : Env) (exp : List (FieldId × Val)),
      let rf := evalExpr.evalFieldExprs env fs
      let rs := evalStmtsFuel (fuel + 1) env exp (fieldsToDotStmts fs)
      rs.trace = rf.trace ∧
      rs.ctTrace = rf.ctTrace ∧
      (match rf.outcome, rs.outcome with
       | .ok kvs, .cont _ exp1 => exp1 = exp ++ kvs
       | .ret v1, .ret v2 => v1 = v2
       | .trap c1, .trap c2 => c1 = c2
       | _, _ => False) := by
  induction fs with
  | nil =>
    intro env exp
    simp [fieldsToDotStmts, evalExpr.evalFieldExprs, evalStmtsFuel]
  | cons hd tl ih =>
    rcases hd with ⟨f, e⟩
    simp only [noFieldCapture, Bool.and_eq_true, Bool.not_eq_true'] at hnc
    rcases hnc with ⟨hfresh, hncTl⟩
    intro env exp
    simp only [fieldsToDotStmts, evalExpr.evalFieldExprs, evalStmtsFuel, evalStmtsFuel.evalStmtFuel]
    cases hre : (evalExpr env e).outcome with
    | ret vr =>
      exact ⟨rfl, rfl, rfl⟩
    | trap c =>
      exact ⟨rfl, rfl, rfl⟩
    | ok v =>
      have hFrame : evalExpr.evalFieldExprs (envExtend env f v) tl = evalExpr.evalFieldExprs env tl :=
        evalFieldExprs_bind_fresh tl env f v hfresh
      have hSub := ih hncTl (envExtend env f v) (exp ++ [(f, v)])
      rw [hFrame] at hSub
      rcases hSub with ⟨htr, hct, hout⟩
      refine ⟨?_, ?_, ?_⟩
      · cases hrm : (evalExpr.evalFieldExprs env tl).outcome <;> exact congrArg ((evalExpr env e).trace ++ ·) htr
      · cases hrm : (evalExpr.evalFieldExprs env tl).outcome <;> exact congrArg ((evalExpr env e).ctTrace ++ ·) hct
      · cases hrm : (evalExpr.evalFieldExprs env tl).outcome <;>
          cases hrs : (evalStmtsFuel (fuel + 1) (envExtend env f v) (exp ++ [(f, v)]) (fieldsToDotStmts tl)).outcome <;>
          simp only [hrm, hrs] at hout ⊢
        · rw [hout, List.append_assoc]; rfl
        · exact hout
        · exact hout

/-- Theorem 4.3 (Master Semantic Equivalence: Dot-Assigned Block ↔ Trailing Record Literal):
    For EVERY block `b` satisfying `canSugarBlock b = true`, every `fuel ≥ 1`, and every
    lexical environment `env`, evaluating `sugarBlock b` produces the EXACT SAME `EvalRes`
    (value/canonical record, early return, trap code, observable `Trace`, AND constant-time
    `CtTrace`) as evaluating `b`! -/
theorem dot_assign_trailing_record_equiv (fuel : Nat) (env : Env) (b : Block)
    (hcan : canSugarBlock b = true) :
    evalBlock (fuel + 1) env (sugarBlock b) = evalBlock (fuel + 1) env b := by
  simp only [sugarBlock, hcan, ↓reduceIte]
  cases htail : b.tail with
  | none => simp [canSugarBlock, htail] at hcan
  | some e =>
    cases e with
    | recordLit fs =>
      simp only [canSugarBlock, htail, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcan
      rcases hcan with ⟨⟨⟨hnoExp, hnotEmpty⟩, _⟩, hnc⟩
      simp only [evalBlock, htail]
      rw [evalStmtsFuel_append fuel env [] b.stmts (fieldsToDotStmts fs)]
      cases hrs : (evalStmtsFuel (fuel + 1) env [] b.stmts).outcome with
      | ret v => simp only [hrs]
      | trap c => simp only [hrs]
      | cont env1 exp1 =>
        have hexp1 : exp1 = [] := evalStmtsFuel_no_exposed fuel env [] b.stmts hnoExp env1 exp1 hrs
        subst hexp1
        have hsim := evalFieldExprs_eq_evalDotStmts fuel fs hnc env1 []
        rcases hsim with ⟨htr, hct, hout⟩
        simp only [hrs, evalExpr]
        cases hrf : (evalExpr.evalFieldExprs env1 fs).outcome with
        | ok kvs =>
          cases hrd : (evalStmtsFuel (fuel + 1) env1 [] (fieldsToDotStmts fs)).outcome with
          | cont env2 exp2 =>
            simp only [hrf, hrd] at hout ⊢
            subst hout
            cases fs with
            | nil => simp at hnotEmpty
            | cons hd tl =>
              rcases hd with ⟨f0, e0⟩
              simp only [evalExpr.evalFieldExprs] at hrf
              cases h0 : (evalExpr env1 e0).outcome with
              | ok v0 =>
                rw [h0] at hrf
                cases h1 : (evalExpr.evalFieldExprs env1 tl).outcome with
                | ok kvs1 =>
                  rw [h1] at hrf
                  injection hrf with hrfEq
                  subst hrfEq
                  rw [htr, hct]
                | ret _ => rw [h1] at hrf; cases hrf
                | trap _ => rw [h1] at hrf; cases hrf
              | ret _ => rw [h0] at hrf; cases hrf
              | trap _ => rw [h0] at hrf; cases hrf
          | ret _ => simp [hrf, hrd] at hout
          | trap _ => simp [hrf, hrd] at hout
        | ret vr =>
          cases hrd : (evalStmtsFuel (fuel + 1) env1 [] (fieldsToDotStmts fs)).outcome with
          | cont _ _ => simp [hrf, hrd] at hout
          | ret vr2 =>
            simp only [hrf, hrd] at hout ⊢
            subst hout
            rw [htr, hct]
          | trap _ => simp [hrf, hrd] at hout
        | trap c =>
          cases hrd : (evalStmtsFuel (fuel + 1) env1 [] (fieldsToDotStmts fs)).outcome with
          | cont _ _ => simp [hrf, hrd] at hout
          | ret _ => simp [hrf, hrd] at hout
          | trap c2 =>
            simp only [hrf, hrd] at hout ⊢
            subst hout
            rw [htr, hct]
    | litInt _ | litBool _ | var _ | add _ _ | sub _ _ | eqOp _ _ | ltOp _ _
    | ifThenElse _ _ _ | fieldProj _ _ | emitExpr _ _ | trapExpr _ =>
      simp [canSugarBlock, htail] at hcan

/-- Theorem 4.4 (Fail-Closed Identity of `sugarBlock`):
    Whenever `canSugarBlock b = false`, `sugarBlock` is the exact identity function. -/
theorem sugarBlock_fail_closed (b : Block) (h : canSugarBlock b = false) :
    sugarBlock b = b := by
  simp [sugarBlock, h]

/-- Theorem 4.5 (Form Transition Under Dot-Assign Sugaring):
    Sugaring an eligible Form 1 trailing-record-literal block transitions it to Form 2
    (`.form2ExposedDot (fs.map Prod.fst)`). -/
theorem sugarBlock_form_transition (b : Block) (fs : List (FieldId × Expr))
    (htail : b.tail = some (.recordLit fs)) (hcan : canSugarBlock b = true) :
    classifyBlock (sugarBlock b) = .form2ExposedDot (fs.map Prod.fst) := by
  have hcan0 := hcan
  simp only [canSugarBlock, htail, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcan
  rcases hcan with ⟨⟨⟨hnoExp, hnotEmpty⟩, hnodup⟩, _⟩
  simp only [sugarBlock, hcan0, ↓reduceIte, htail, classifyBlock, exposedNames_append,
    hnoExp, List.nil_append, exposedNames_fieldsToDotStmts]
  simp only [fieldsNoDup] at hnodup
  simp only [hnodup, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases fs with
  | nil => simp at hnotEmpty
  | cons _ _ => rfl

/-- Helper: `splitTrailingDots` splits `fieldsToDotStmts fs` cleanly into `([], fs)`. -/
theorem splitTrailingDots_fieldsToDotStmts (fs : List (FieldId × Expr)) :
    splitTrailingDots (fieldsToDotStmts fs) = ([], fs) := by
  induction fs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨f, e⟩
    simp [fieldsToDotStmts, splitTrailingDots, ih]

/-- Helper: if `ss` has no `dotBind` statements (`exposedNames ss = []`),
    `splitTrailingDots (ss ++ fieldsToDotStmts fs) = (ss, fs)`. -/
theorem splitTrailingDots_append_no_dots (ss : List Stmt) (fs : List (FieldId × Expr))
    (hno : exposedNames ss = []) :
    splitTrailingDots (ss ++ fieldsToDotStmts fs) = (ss, fs) := by
  induction ss with
  | nil => exact splitTrailingDots_fieldsToDotStmts fs
  | cons hd tl ih =>
    cases hd with
    | dotBind _ _ => simp [exposedNames] at hno
    | localBind _ _ | ifStmt _ _ _ _ | forStmt _ _ _ _ | exprStmt _ | retStmt _ =>
      simp only [exposedNames] at hno
      simp only [List.cons_append, splitTrailingDots, ih hno]

/-- Theorem 4.6 (Exact Syntactic Round-Trip: `desugarBlock (sugarBlock b) = b`):
    For every eligible block `b`, sugaring to dot-assigned statements and desugaring
    back to a trailing record literal recovers `b` identically. -/
theorem desugar_after_sugar (b : Block) (hcan : canSugarBlock b = true) :
    desugarBlock (sugarBlock b) = b := by
  cases b with
  | mk ss tl cs =>
    cases tl with
    | none => simp [canSugarBlock] at hcan
    | some e =>
      cases e with
      | recordLit fs =>
        simp only [canSugarBlock, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcan
        rcases hcan with ⟨⟨⟨hnoExp, hnotEmpty⟩, hnodup⟩, hnc⟩
        have hsplit := splitTrailingDots_append_no_dots ss fs hnoExp
        simp only [sugarBlock, canSugarBlock, hnoExp, hnotEmpty, hnodup, hnc,
          beq_self_eq_true, Bool.not_false, Bool.and_true, ↓reduceIte,
          desugarBlock, canDesugarBlock, hsplit]
      | litInt _ | litBool _ | var _ | add _ _ | sub _ _ | eqOp _ _ | ltOp _ _
      | ifThenElse _ _ _ | fieldProj _ _ | emitExpr _ _ | trapExpr _ =>
        simp [canSugarBlock] at hcan

/-- Helper: `splitTrailingDots ss = (pre, dots)` implies `ss = pre ++ fieldsToDotStmts dots`. -/
theorem splitTrailingDots_reconstruct (ss : List Stmt) :
    let p := splitTrailingDots ss
    ss = p.1 ++ fieldsToDotStmts p.2 := by
  induction ss with
  | nil => rfl
  | cons hd tl ih =>
    simp only [splitTrailingDots]
    cases htl : splitTrailingDots tl with
    | mk pre dots =>
      simp only [htl] at ih
      cases pre with
      | nil =>
        cases hd with
        | dotBind f e =>
          simp only [fieldsToDotStmts, List.nil_append]
          rw [ih]; rfl
        | localBind _ _ | ifStmt _ _ _ _ | forStmt _ _ _ _ | exprStmt _ | retStmt _ =>
          simp only [List.cons_append, List.nil_append]
          rw [ih]; rfl
      | cons p0 ps =>
        simp only [List.cons_append]
        rw [ih]; rfl

/-- Theorem 4.7 (Reverse Semantic Equivalence: Form 2 Dot-Assigned → Form 1 Trailing Record):
    For every Form 2 block `b` satisfying `canDesugarBlock b = true`, `desugarBlock b`
    evaluates identically to `b` (value, `Trace`, `CtTrace`, returns, and traps). -/
theorem desugar_dot_assign_equiv (fuel : Nat) (env : Env) (b : Block)
    (hcan : canDesugarBlock b = true) :
    evalBlock (fuel + 1) env (desugarBlock b) = evalBlock (fuel + 1) env b := by
  cases b with
  | mk ss tl cs =>
    cases tl with
    | some _ => simp [canDesugarBlock] at hcan
    | none =>
      simp only [canDesugarBlock] at hcan
      have hrec := splitTrailingDots_reconstruct ss
      cases hsp : splitTrailingDots ss with
      | mk pre dots =>
        simp only [hsp, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcan hrec
        rcases hcan with ⟨⟨⟨hnoExp, hnotEmpty⟩, hnodup⟩, hnc⟩
        let b' : Block := { stmts := pre, tail := some (.recordLit dots), cryptosafe := cs }
        have hdes : desugarBlock { stmts := ss, tail := none, cryptosafe := cs } = b' := by
          simp [desugarBlock, canDesugarBlock, hsp, hnoExp, hnotEmpty, hnodup, hnc, b']
        have hcan' : canSugarBlock b' = true := by
          simp [canSugarBlock, b', hnoExp, hnotEmpty, hnodup, hnc]
        have hsug : sugarBlock b' = { stmts := ss, tail := none, cryptosafe := cs } := by
          simp [sugarBlock, hcan', b', ← hrec]
        rw [hdes, ← hsug]
        exact (dot_assign_trailing_record_equiv fuel env b' hcan').symm

/-- Theorem 4.8 (End-to-End Parse-Then-Evaluate Invariance Under Optional Semicolons):
    For EVERY block `b`, parsing `emitBlock true b` (optional `;` present after `if`/`for`)
    vs `emitBlock false b` (optional `;` omitted) and then evaluating produces the
    EXACT SAME `EvalRes`! -/
theorem optional_semi_preserves_eval (parseFuel evalFuel : Nat) (env : Env) (b : Block)
    (hfuel : blockDepth b ≤ parseFuel) :
    (match parseBlock parseFuel (emitBlock true b) with
     | .ok b1 _ => some (evalBlock evalFuel env b1)
     | .err _ => none) =
    (match parseBlock parseFuel (emitBlock false b) with
     | .ok b2 _ => some (evalBlock evalFuel env b2)
     | .err _ => none) := by
  rw [optional_semi_normalization_invariance b parseFuel hfuel]

/-- Purity predicate: expression has no `emit` or `trap` nodes. -/
def isPureExpr : Expr → Bool
  | .litInt _ | .litBool _ | .var _ => true
  | .add a b | .sub a b | .eqOp a b | .ltOp a b => isPureExpr a && isPureExpr b
  | .ifThenElse c t e => isPureExpr c && isPureExpr t && isPureExpr e
  | .fieldProj e _ => isPureExpr e
  | .recordLit fs => isPureFields fs
  | .emitExpr _ _ => false
  | .trapExpr _ => false
where
  isPureFields : List (FieldId × Expr) → Bool
    | [] => true
    | (_, e) :: more => isPureExpr e && isPureFields more

/-- Theorem 4.9 (Two-Field Commutativity of Pure Non-Capturing Dot-Assigned Blocks):
    Swapping two distinct, pure, non-capturing dot-assigned fields `.f1 = e1; .f2 = e2;`
    vs `.f2 = e2; .f1 = e1;` preserves the canonical record value and empty traces
    whenever both expressions evaluate to values! -/
theorem pure_two_dot_fields_commute (fuel : Nat) (env : Env) (f1 f2 : FieldId) (e1 e2 : Expr)
    (v1 v2 : Val) (hne : f1 ≠ f2)
    (hf1 : freeInExpr f1 e2 = false) (hf2 : freeInExpr f2 e1 = false)
    (he1 : evalExpr env e1 = ⟨.ok v1, [], []⟩)
    (he2 : evalExpr env e2 = ⟨.ok v2, [], []⟩) :
    evalBlock (fuel + 1) env { stmts := [.dotBind f1 e1, .dotBind f2 e2], tail := none } =
    evalBlock (fuel + 1) env { stmts := [.dotBind f2 e2, .dotBind f1 e1], tail := none } := by
  have he2' : evalExpr (envExtend env f1 v1) e2 = ⟨.ok v2, [], []⟩ := by
    rw [evalExpr_bind_fresh e2 env f1 v1 hf1, he2]
  have he1' : evalExpr (envExtend env f2 v2) e1 = ⟨.ok v1, [], []⟩ := by
    rw [evalExpr_bind_fresh e1 env f2 v2 hf2, he1]
  simp only [evalBlock, evalStmtsFuel, evalStmtsFuel.evalStmtFuel, he1, he2, he1', he2',
    List.nil_append, List.cons_append]
  congr 1
  congr 1
  congr 1
  apply recCanon_eq_of_lookup_eq
  intro q
  by_cases hq1 : q = f1
  · subst hq1
    simp [recLookup, hne]
  · by_cases hq2 : q = f2
    · subst hq2
      simp [recLookup, Ne.symm hne]
    · simp [recLookup, hq1, hq2]

/-! ============================================================================
    Part 5: `@cryptosafe` Constant-Time Non-Interference & Preservation
    ============================================================================ -/

/-- Security level lattice for `@cryptosafe` constant-time information-flow analysis. -/
inductive SecLevel where
  | low  : SecLevel  -- Public data (may influence branches, loop bounds, ports)
  | high : SecLevel  -- Secret data (must not influence control flow or `CtTrace`)
  deriving DecidableEq, Repr

/-- Security labeling environment mapping each variable to its `SecLevel`. -/
abbrev SecEnv := VarId → SecLevel

/-- Low-equivalence relation: two runtime environments agree on all `low` (public) variables. -/
def lowEquiv (sec : SecEnv) (env1 env2 : Env) : Prop :=
  ∀ x, sec x = .low → env1 x = env2 x

/-- Typed low-equivalence: environments agree on all `low` variables and bind every `high`
    variable to an integer (secret payload without type-confusion traps). -/
def typedLowEquiv (sec : SecEnv) (env1 env2 : Env) : Prop :=
  lowEquiv sec env1 env2 ∧
  ∀ x, sec x = .high → ∃ n1 n2 : Int, env1 x = some (.int n1) ∧ env2 x = some (.int n2)

/-- Predicate checking that every free variable in an expression is `low` (public). -/
def isPublicExpr (sec : SecEnv) : Expr → Bool
  | .litInt _ | .litBool _ | .trapExpr _ => true
  | .var x => sec x == .low
  | .add a b | .sub a b | .eqOp a b | .ltOp a b => isPublicExpr sec a && isPublicExpr sec b
  | .ifThenElse c t e => isPublicExpr sec c && isPublicExpr sec t && isPublicExpr sec e
  | .fieldProj e _ => isPublicExpr sec e
  | .recordLit fs => isPublicFields sec fs
  | .emitExpr _ e => isPublicExpr sec e
where
  isPublicFields (sec : SecEnv) : List (FieldId × Expr) → Bool
    | [] => true
    | (_, e) :: more => isPublicExpr sec e && isPublicFields sec more

/-- Secret-safe straight-line arithmetic expression: allows `high` integer variables in
    `+` and `-` without any secret-dependent branches, traps, or emissions. -/
def isCtArithExpr (sec : SecEnv) : Expr → Bool
  | .litInt _ => true
  | .var x => sec x == .high
  | .add a b | .sub a b => isCtArithExpr sec a && isCtArithExpr sec b
  | _ => false

mutual
  /-- Theorem 5.1 (Public Expression Non-Interference):
      If `isPublicExpr sec e = true` and `lowEquiv sec env1 env2`, then evaluating `e` in
      `env1` and `env2` produces the EXACT SAME `EvalRes` (value, `Trace`, and `CtTrace`). -/
  theorem public_expr_noninterference (sec : SecEnv) :
      ∀ (e : Expr) (env1 env2 : Env),
        isPublicExpr sec e = true →
        lowEquiv sec env1 env2 →
        evalExpr env1 e = evalExpr env2 e
    | .litInt _, _, _, _, _ => rfl
    | .litBool _, _, _, _, _ => rfl
    | .trapExpr _, _, _, _, _ => rfl
    | .var x, env1, env2, hpub, hlow => by
      simp only [isPublicExpr, beq_iff_eq] at hpub
      simp [evalExpr, hlow x hpub]
    | .add a b, env1, env2, hpub, hlow => by
      simp only [isPublicExpr, Bool.and_eq_true] at hpub
      have ha := public_expr_noninterference sec a env1 env2 hpub.1 hlow
      have hb := public_expr_noninterference sec b env1 env2 hpub.2 hlow
      simp [evalExpr, ha, hb]
    | .sub a b, env1, env2, hpub, hlow => by
      simp only [isPublicExpr, Bool.and_eq_true] at hpub
      have ha := public_expr_noninterference sec a env1 env2 hpub.1 hlow
      have hb := public_expr_noninterference sec b env1 env2 hpub.2 hlow
      simp [evalExpr, ha, hb]
    | .eqOp a b, env1, env2, hpub, hlow => by
      simp only [isPublicExpr, Bool.and_eq_true] at hpub
      have ha := public_expr_noninterference sec a env1 env2 hpub.1 hlow
      have hb := public_expr_noninterference sec b env1 env2 hpub.2 hlow
      simp [evalExpr, ha, hb]
    | .ltOp a b, env1, env2, hpub, hlow => by
      simp only [isPublicExpr, Bool.and_eq_true] at hpub
      have ha := public_expr_noninterference sec a env1 env2 hpub.1 hlow
      have hb := public_expr_noninterference sec b env1 env2 hpub.2 hlow
      simp [evalExpr, ha, hb]
    | .ifThenElse c t e, env1, env2, hpub, hlow => by
      simp only [isPublicExpr, Bool.and_eq_true] at hpub
      have hc := public_expr_noninterference sec c env1 env2 hpub.1.1 hlow
      have ht := public_expr_noninterference sec t env1 env2 hpub.1.2 hlow
      have he := public_expr_noninterference sec e env1 env2 hpub.2 hlow
      simp [evalExpr, hc, ht, he]
    | .fieldProj e f, env1, env2, hpub, hlow => by
      simp only [isPublicExpr] at hpub
      have he := public_expr_noninterference sec e env1 env2 hpub hlow
      simp [evalExpr, he]
    | .recordLit fs, env1, env2, hpub, hlow => by
      simp only [isPublicExpr] at hpub
      have hf := public_fields_noninterference sec fs env1 env2 hpub hlow
      simp [evalExpr, hf]
    | .emitExpr p e, env1, env2, hpub, hlow => by
      simp only [isPublicExpr] at hpub
      have he := public_expr_noninterference sec e env1 env2 hpub hlow
      simp [evalExpr, he]

  /-- Paired non-interference lemma for public record field-expression lists. -/
  theorem public_fields_noninterference (sec : SecEnv) :
      ∀ (fs : List (FieldId × Expr)) (env1 env2 : Env),
        isPublicExpr.isPublicFields sec fs = true →
        lowEquiv sec env1 env2 →
        evalExpr.evalFieldExprs env1 fs = evalExpr.evalFieldExprs env2 fs
    | [], _, _, _, _ => rfl
    | (_, e) :: more, env1, env2, hpub, hlow => by
      simp only [isPublicExpr.isPublicFields, Bool.and_eq_true] at hpub
      have he := public_expr_noninterference sec e env1 env2 hpub.1 hlow
      have hm := public_fields_noninterference sec more env1 env2 hpub.2 hlow
      simp [evalExpr.evalFieldExprs, he, hm]
end

/-- Theorem 5.2 (Constant-Time Zero-Leakage for Secret Straight-Line Arithmetic):
    Under `typedLowEquiv sec env1 env2`, any `isCtArithExpr sec e = true` evaluates to
    some integer with empty `Trace = []` and empty `CtTrace = []` in both environments,
    hence `(evalExpr env1 e).ctTrace = (evalExpr env2 e).ctTrace`. -/
theorem ct_arith_zero_leakage (sec : SecEnv) :
    ∀ (e : Expr) (env1 env2 : Env),
      isCtArithExpr sec e = true →
      typedLowEquiv sec env1 env2 →
      (∃ n1 : Int, evalExpr env1 e = ⟨.ok (.int n1), [], []⟩) ∧
      (∃ n2 : Int, evalExpr env2 e = ⟨.ok (.int n2), [], []⟩)
  | .litInt n, _, _, _, _ => ⟨⟨n, rfl⟩, ⟨n, rfl⟩⟩
  | .var x, env1, env2, hct, htlow => by
    simp only [isCtArithExpr, beq_iff_eq] at hct
    obtain ⟨n1, n2, h1, h2⟩ := htlow.2 x hct
    exact ⟨⟨n1, by simp [evalExpr, h1]⟩, ⟨n2, by simp [evalExpr, h2]⟩⟩
  | .add a b, env1, env2, hct, htlow => by
    simp only [isCtArithExpr, Bool.and_eq_true] at hct
    obtain ⟨⟨na1, ha1⟩, ⟨na2, ha2⟩⟩ := ct_arith_zero_leakage sec a env1 env2 hct.1 htlow
    obtain ⟨⟨nb1, hb1⟩, ⟨nb2, hb2⟩⟩ := ct_arith_zero_leakage sec b env1 env2 hct.2 htlow
    exact ⟨⟨na1 + nb1, by simp [evalExpr, ha1, hb1]⟩, ⟨na2 + nb2, by simp [evalExpr, ha2, hb2]⟩⟩
  | .sub a b, env1, env2, hct, htlow => by
    simp only [isCtArithExpr, Bool.and_eq_true] at hct
    obtain ⟨⟨na1, ha1⟩, ⟨na2, ha2⟩⟩ := ct_arith_zero_leakage sec a env1 env2 hct.1 htlow
    obtain ⟨⟨nb1, hb1⟩, ⟨nb2, hb2⟩⟩ := ct_arith_zero_leakage sec b env1 env2 hct.2 htlow
    exact ⟨⟨na1 - nb1, by simp [evalExpr, ha1, hb1]⟩, ⟨na2 - nb2, by simp [evalExpr, ha2, hb2]⟩⟩
  | .litBool _, _, _, hct, _ | .eqOp _ _, _, _, hct, _ | .ltOp _ _, _, _, hct, _
  | .ifThenElse _ _ _, _, _, hct, _ | .fieldProj _ _, _, _, hct, _
  | .recordLit _, _, _, hct, _ | .emitExpr _ _, _, _, hct, _ | .trapExpr _, _, _, hct, _ => by
    simp [isCtArithExpr] at hct

/-- Theorem 5.3 (`@cryptosafe` Attribute Preservation Under `sugarBlock`):
    Converting a trailing record literal to dot-assigned statements preserves `cryptosafe` verbatim. -/
theorem sugarBlock_preserves_cryptosafe (b : Block) :
    (sugarBlock b).cryptosafe = b.cryptosafe := by
  unfold sugarBlock
  split
  · cases b.tail with
    | none => rfl
    | some e => cases e <;> rfl
  · rfl

/-- Theorem 5.4 (`@cryptosafe` Attribute Preservation Under `desugarBlock`):
    Converting dot-assigned statements back to a trailing record literal preserves `cryptosafe` verbatim. -/
theorem desugarBlock_preserves_cryptosafe (b : Block) :
    (desugarBlock b).cryptosafe = b.cryptosafe := by
  unfold desugarBlock
  split <;> rfl

/-- Theorem 5.5 (Constant-Time Trace Preservation Under Dot-Assign Sugaring):
    For any eligible block `b`, `sugarBlock b` produces the EXACT SAME `CtTrace` as `b`. -/
theorem sugarBlock_preserves_ctTrace (fuel : Nat) (env : Env) (b : Block)
    (hcan : canSugarBlock b = true) :
    (evalBlock (fuel + 1) env (sugarBlock b)).ctTrace = (evalBlock (fuel + 1) env b).ctTrace := by
  rw [dot_assign_trailing_record_equiv fuel env b hcan]

/-- Theorem 5.6 (Constant-Time Trace Preservation Under Dot-Assign Desugaring):
    For any eligible Form 2 block `b`, `desugarBlock b` produces the EXACT SAME `CtTrace` as `b`. -/
theorem desugarBlock_preserves_ctTrace (fuel : Nat) (env : Env) (b : Block)
    (hcan : canDesugarBlock b = true) :
    (evalBlock (fuel + 1) env (desugarBlock b)).ctTrace = (evalBlock (fuel + 1) env b).ctTrace := by
  rw [desugar_dot_assign_equiv fuel env b hcan]

/-- Theorem 5.7 (Constant-Time Non-Interference Preservation Under `sugarBlock`):
    If a `@cryptosafe` block `b` satisfies constant-time non-interference between `env1` and `env2`
    (identical `ctTrace`), then its dot-assigned form `sugarBlock b` ALSO satisfies
    constant-time non-interference between `env1` and `env2`! -/
theorem sugarBlock_preserves_ct_noninterference (fuel : Nat) (env1 env2 : Env) (b : Block)
    (hcan : canSugarBlock b = true)
    (hni : (evalBlock (fuel + 1) env1 b).ctTrace = (evalBlock (fuel + 1) env2 b).ctTrace) :
    (evalBlock (fuel + 1) env1 (sugarBlock b)).ctTrace =
    (evalBlock (fuel + 1) env2 (sugarBlock b)).ctTrace := by
  rw [sugarBlock_preserves_ctTrace fuel env1 b hcan,
      sugarBlock_preserves_ctTrace fuel env2 b hcan, hni]

/-- Theorem 5.8 (Constant-Time Trace Preservation Under Optional Semicolons):
    Parsing with or without optional `;` after non-bound `if`/`for` preserves `CtTrace` identically. -/
theorem optional_semi_preserves_ctTrace (parseFuel evalFuel : Nat) (env : Env) (b : Block)
    (hfuel : blockDepth b ≤ parseFuel) :
    (match parseBlock parseFuel (emitBlock true b) with
     | .ok b1 _ => some (evalBlock evalFuel env b1).ctTrace
     | .err _ => none) =
    (match parseBlock parseFuel (emitBlock false b) with
     | .ok b2 _ => some (evalBlock evalFuel env b2).ctTrace
     | .err _ => none) := by
  rw [optional_semi_normalization_invariance b parseFuel hfuel]

/-! ============================================================================
    Part 6: Fail-Closed Negative Counterexample Witnesses (`¬ ...`)
    ============================================================================ -/

/-- Empty initial environment for concrete witness evaluation. -/
def emptyEnv : Env := fun _ => none

/-- Helper environment binding `x = 1`. -/
def envX1 : Env := envExtend emptyEnv 1 (.int 1)

/-- Negative Control 1: Empty `;` at block start `{ ; x = 1; x }` is hard-rejected
    with `ParseError.emptyStatement` (never silently ignored as a no-op). -/
theorem neg_ctrl_empty_semi_block_start :
    parseBlock 10 [.lBrace, .semi, .ident 1, .eq, .intLit 1, .semi, .ident 1, .rBrace] =
      .err .emptyStatement := by
  decide

/-- Negative Control 2: Empty `;` mid-block `{ x = 1; ; x }` is hard-rejected
    with `ParseError.emptyStatement`. -/
theorem neg_ctrl_empty_semi_mid_block :
    parseBlock 10 [.lBrace, .ident 1, .eq, .intLit 1, .semi, .semi, .ident 1, .rBrace] =
      .err .emptyStatement := by
  decide

/-- Negative Control 3: Double semicolon `;;` after non-bound `if` `{ if true { };; 7 }`
    is hard-rejected with `ParseError.emptyStatement` (at most ONE optional `;` is allowed). -/
theorem neg_ctrl_double_semi_after_if :
    parseBlock 10 [.lBrace, .kwIf, .boolLit true, .lBrace, .rBrace, .semi, .semi, .intLit 7, .rBrace] =
      .err .emptyStatement := by
  decide

/-- Negative Control 4: Double semicolon `;;` after non-bound `for` `{ for i in 2 { };; 7 }`
    is hard-rejected with `ParseError.emptyStatement`. -/
theorem neg_ctrl_double_semi_after_for :
    parseBlock 10
      [.lBrace, .kwFor, .ident 0, .kwIn, .intLit 2, .lBrace, .rBrace, .semi, .semi, .intLit 7, .rBrace] =
      .err .emptyStatement := by
  decide

/-- Negative Control 5: Expression-form `if true then 1 else 2` followed by another item
    WITHOUT `;` is rejected with `ParseError.missingSemicolon`. -/
theorem neg_ctrl_missing_semi_expr_if_then_else :
    parseBlock 10
      [.lBrace, .kwIf, .boolLit true, .kwThen, .intLit 1, .kwElse, .intLit 2,
       .ident 1, .eq, .intLit 3, .semi, .ident 1, .rBrace] =
      .err .missingSemicolon := by
  decide

/-- Negative Control 6: Local binding `x = if true then 1 else 2` (bound `if`) followed
    by another item WITHOUT `;` is rejected with `ParseError.missingSemicolon`. -/
theorem neg_ctrl_missing_semi_bound_if :
    parseBlock 10
      [.lBrace, .ident 1, .eq, .kwIf, .boolLit true, .kwThen, .intLit 1, .kwElse, .intLit 2,
       .ident 2, .eq, .intLit 3, .semi, .ident 2, .rBrace] =
      .err .missingSemicolon := by
  decide

/-- Negative Control 7: Dot-assigned binding `.a = 1` followed by `.b = 2;` WITHOUT `;`
    is rejected with `ParseError.missingSemicolon`. -/
theorem neg_ctrl_missing_semi_dot_bind :
    parseBlock 10
      [.lBrace, .dot, .ident 1, .eq, .intLit 1, .dot, .ident 2, .eq, .intLit 2, .semi, .rBrace] =
      .err .missingSemicolon := by
  decide

/-- Negative Control 8: `return 1` followed by `2` WITHOUT `;` is rejected with
    `ParseError.missingSemicolon`. -/
theorem neg_ctrl_missing_semi_return :
    parseBlock 10 [.lBrace, .kwReturn, .intLit 1, .intLit 2, .rBrace] =
      .err .missingSemicolon := by
  decide

/-- Negative Control 9 (Dropping `noFieldCapture` Breaks Semantic Equivalence):
    In environment `x = 1`, trailing record literal `{ { x: 10, y: x } }` evaluates
    to `{ x: 10, y: 1 }`, whereas unchecked dot-sugaring `{ .x = 10; .y = x; }` captures
    the new `.x = 10` and evaluates to `{ x: 10, y: 10 }`! -/
theorem neg_ctrl_field_capture_breaks_equiv :
    let bRec : Block := { stmts := [], tail := some (.recordLit [(1, .litInt 10), (2, .var 1)]) }
    let bDot : Block := { stmts := [.dotBind 1 (.litInt 10), .dotBind 2 (.var 1)], tail := none }
    canSugarBlock bRec = false ∧
    evalBlock 5 envX1 bRec ≠ evalBlock 5 envX1 bDot := by
  refine ⟨by decide, ?_⟩
  intro h
  have h1 : evalBlock 5 envX1 { stmts := [], tail := some (.recordLit [(1, .litInt 10), (2, .var 1)]) } =
      ⟨.ok (.record [(1, .int 10), (2, .int 1)]), [], []⟩ := by decide
  have h2 : evalBlock 5 envX1 { stmts := [.dotBind 1 (.litInt 10), .dotBind 2 (.var 1)], tail := none } =
      ⟨.ok (.record [(1, .int 10), (2, .int 10)]), [], []⟩ := by decide
  rw [h1, h2] at h
  cases h

/-- Negative Control 10 (Dropping `fieldsNoDup` Breaks Form 2 Well-Formedness):
    Duplicate field key `{ x: 1, x: 2 }` is rejected by `canSugarBlock`, and unchecked
    dot-sugaring `{ .x = 1; .x = 2; }` fails static block classification with `.errDupField`. -/
theorem neg_ctrl_duplicate_field_breaks_classification :
    let bRec : Block := { stmts := [], tail := some (.recordLit [(1, .litInt 1), (1, .litInt 2)]) }
    let bDot : Block := { stmts := [.dotBind 1 (.litInt 1), .dotBind 1 (.litInt 2)], tail := none }
    canSugarBlock bRec = false ∧
    classifyBlock bDot = .errDupField := by
  decide

/-- Negative Control 11 (Dropping `!(fs.isEmpty)` Breaks Form 1 → Form 0 Semantics):
    Sugaring an empty trailing record literal `{ {} }` without the non-empty guard turns
    a valid Form 1 empty record (`.ok (.record [])`) into a Form 0 empty block trap
    (`.trap ERR_EMPTY_BLOCK`)! -/
theorem neg_ctrl_empty_record_becomes_form0 :
    let bRec : Block := { stmts := [], tail := some (.recordLit []) }
    let bEmpty : Block := { stmts := [], tail := none }
    canSugarBlock bRec = false ∧
    evalBlock 5 emptyEnv bRec ≠ evalBlock 5 emptyEnv bEmpty := by
  refine ⟨by decide, ?_⟩
  intro h
  have h1 : evalBlock 5 emptyEnv { stmts := [], tail := some (.recordLit []) } =
      ⟨.ok (.record []), [], []⟩ := by decide
  have h2 : evalBlock 5 emptyEnv { stmts := [], tail := none } =
      ⟨.trap ERR_EMPTY_BLOCK, [], [.ctTrap ERR_EMPTY_BLOCK]⟩ := by decide
  rw [h1, h2] at h
  cases h

/-- Negative Control 12 (Dropping `exposedNames b.stmts = []` Corrupts Exposed Field Set):
    If a prior `.a = 1;` already exists, dropping the guard merges field `1` into the
    record, changing the resulting value from `{ b: 2 }` to `{ a: 1, b: 2 }`! -/
theorem neg_ctrl_prior_exposed_breaks_field_set :
    let bRec : Block := { stmts := [.dotBind 1 (.litInt 1)], tail := some (.recordLit [(2, .litInt 2)]) }
    let bDot : Block := { stmts := [.dotBind 1 (.litInt 1), .dotBind 2 (.litInt 2)], tail := none }
    canSugarBlock bRec = false ∧
    evalBlock 5 emptyEnv bRec ≠ evalBlock 5 emptyEnv bDot := by
  refine ⟨by decide, ?_⟩
  intro h
  have h1 : evalBlock 5 emptyEnv { stmts := [.dotBind 1 (.litInt 1)], tail := some (.recordLit [(2, .litInt 2)]) } =
      ⟨.ok (.record [(2, .int 2)]), [], []⟩ := by decide
  have h2 : evalBlock 5 emptyEnv { stmts := [.dotBind 1 (.litInt 1), .dotBind 2 (.litInt 2)], tail := none } =
      ⟨.ok (.record [(1, .int 1), (2, .int 2)]), [], []⟩ := by decide
  rw [h1, h2] at h
  cases h

/-- Negative Control 13 (Reordering Effectful Dot-Assigned Fields Breaks Observable Trace):
    Swapping `.a = emit 1 10; .b = emit 2 20;` to `.b = emit 2 20; .a = emit 1 10;`
    reverses the observable `Trace` `[(1, 10), (2, 20)] ≠ [(2, 20), (1, 10)]`. -/
theorem neg_ctrl_effect_reorder_breaks_trace :
    let b1 : Block := { stmts := [.dotBind 1 (.emitExpr 1 (.litInt 10)), .dotBind 2 (.emitExpr 2 (.litInt 20))], tail := none }
    let b2 : Block := { stmts := [.dotBind 2 (.emitExpr 2 (.litInt 20)), .dotBind 1 (.emitExpr 1 (.litInt 10))], tail := none }
    (evalBlock 5 emptyEnv b1).trace ≠ (evalBlock 5 emptyEnv b2).trace := by
  decide

/-- Negative Control 14 (Secret-Dependent Branch Breaks `@cryptosafe` Constant-Time Non-Interference):
    Branching on a `high` secret boolean variable `s` produces `.ctBranch true` in `env1`
    vs `.ctBranch false` in `env2`, proving why `@cryptosafe` MUST forbid secret conditions. -/
theorem neg_ctrl_secret_branch_leaks_ctTrace :
    let sec : SecEnv := fun x => if x == 9 then .high else .low
    let e1 : Env := envExtend emptyEnv 9 (.bool true)
    let e2 : Env := envExtend emptyEnv 9 (.bool false)
    let b : Block := { stmts := [.ifStmt (.var 9) [] none none], tail := some (.litInt 0), cryptosafe := true }
    lowEquiv sec e1 e2 ∧
    (evalBlock 5 e1 b).ctTrace ≠ (evalBlock 5 e2 b).ctTrace := by
  refine ⟨?_, by decide⟩
  intro x hx
  have hne : x ≠ 9 := by
    intro heq; subst heq; simp at hx
  simp [envExtend, hne]

/-! ============================================================================
    Part 7: Kernel-Checked Executable Witnesses (`decide`) & Zero-Trust Audits
    ============================================================================ -/

/-- Witness 1: Non-bound `if` with optional `;` omitted vs present parses identically. -/
theorem witness_if_optional_semi_omitted_vs_present :
    let toksNoSemi : List Token :=
      [.lBrace, .kwIf, .boolLit true, .lBrace, .kwEmit, .intLit 1, .intLit 42, .semi, .rBrace,
       .dot, .ident 1, .eq, .intLit 10, .semi, .rBrace]
    let toksWithSemi : List Token :=
      [.lBrace, .kwIf, .boolLit true, .lBrace, .kwEmit, .intLit 1, .intLit 42, .semi, .rBrace, .semi,
       .dot, .ident 1, .eq, .intLit 10, .semi, .rBrace]
    parseBlock 12 toksNoSemi = parseBlock 12 toksWithSemi := by
  decide

/-- Witness 2: Non-bound `for` with optional `;` omitted vs present parses identically. -/
theorem witness_for_optional_semi_omitted_vs_present :
    let toksNoSemi : List Token :=
      [.lBrace, .kwFor, .ident 0, .kwIn, .intLit 3, .lBrace, .kwEmit, .intLit 2, .ident 0, .semi, .rBrace,
       .intLit 99, .rBrace]
    let toksWithSemi : List Token :=
      [.lBrace, .kwFor, .ident 0, .kwIn, .intLit 3, .lBrace, .kwEmit, .intLit 2, .ident 0, .semi, .rBrace, .semi,
       .intLit 99, .rBrace]
    parseBlock 12 toksNoSemi = parseBlock 12 toksWithSemi := by
  decide

/-- Witness 3: Expression-form `if c then a else b` WITH mandatory `;` parses cleanly
    as `Stmt.exprStmt (.ifThenElse ...)` followed by trailing expression. -/
theorem witness_expr_if_then_else_with_mandatory_semi :
    parseBlock 12
      [.lBrace, .kwIf, .boolLit true, .kwThen, .intLit 1, .kwElse, .intLit 2, .semi,
       .intLit 42, .rBrace] =
    .ok { stmts := [.exprStmt (.ifThenElse (.litBool true) (.litInt 1) (.litInt 2))],
          tail := some (.litInt 42), cryptosafe := false } [] := by
  decide

/-- Witness 4: Trailing expression-form `if c then a else b` directly before `}` parses cleanly. -/
theorem witness_trailing_expr_if_then_else :
    parseBlock 12
      [.lBrace, .kwIf, .boolLit false, .kwThen, .intLit 1, .kwElse, .intLit 2, .rBrace] =
    .ok { stmts := [],
          tail := some (.ifThenElse (.litBool false) (.litInt 1) (.litInt 2)),
          cryptosafe := false } [] := by
  decide

/-- Witness 5: Full dot-assigned block vs trailing record literal semantic equivalence
    (including local binding, `if` effect, canonical field sorting, `Trace`, and `CtTrace`). -/
theorem witness_dot_assign_vs_trailing_record_full_eval :
    let bRec : Block :=
      { stmts := [.localBind 10 (.litInt 5),
                  .ifStmt (.ltOp (.var 10) (.litInt 8)) [.exprStmt (.emitExpr 1 (.var 10))] none none],
        tail := some (.recordLit [(3, .add (.var 10) (.litInt 1)), (1, .sub (.var 10) (.litInt 2))]),
        cryptosafe := false }
    let bDot := sugarBlock bRec
    canSugarBlock bRec = true ∧
    classifyBlock bDot = .form2ExposedDot [3, 1] ∧
    desugarBlock bDot = bRec ∧
    evalBlock 10 emptyEnv bDot = evalBlock 10 emptyEnv bRec ∧
    evalBlock 10 emptyEnv bDot =
      ⟨.ok (.record [(1, .int 3), (3, .int 6)]), [(1, 5)], [.ctBranch true, .ctEmit 1]⟩ := by
  decide

/-- Witness 6: End-to-end parse-emit round-trip on a nested `if` + `for` + dot-assign `@cryptosafe` block
    with both `optSemi = true` and `optSemi = false`. -/
theorem witness_end_to_end_cryptosafe_roundtrip :
    let b : Block :=
      { stmts := [.forStmt 0 (.litInt 2) [.exprStmt (.emitExpr 7 (.var 0))] none,
                  .ifStmt (.litBool true) [.exprStmt (.emitExpr 8 (.litInt 1))] none (some ([], none)),
                  .dotBind 2 (.litInt 20),
                  .dotBind 1 (.litInt 10)],
        tail := none,
        cryptosafe := true }
    parseBlock 15 (emitBlock true b) = .ok b [] ∧
    parseBlock 15 (emitBlock false b) = .ok b [] ∧
    evalBlock 10 emptyEnv b =
      ⟨.ok (.record [(1, .int 10), (2, .int 20)]),
       [(7, 0), (7, 1), (8, 1)],
       [.ctLoop 2, .ctEmit 7, .ctEmit 7, .ctBranch true, .ctEmit 8]⟩ := by
  decide

/-- Witness 7: `@cryptosafe` constant-time arithmetic over distinct secret inputs produces
    identical `ctTrace = []` in both trailing-record and dot-assigned forms. -/
theorem witness_cryptosafe_secret_arith_dot_assign :
    let bRec : Block :=
      { stmts := [],
        tail := some (.recordLit [(1, .add (.var 9) (.litInt 3)), (2, .sub (.var 9) (.litInt 1))]),
        cryptosafe := true }
    let bDot := sugarBlock bRec
    let envA := envExtend emptyEnv 9 (.int 100)
    let envB := envExtend emptyEnv 9 (.int 999)
    (evalBlock 5 envA bDot).ctTrace = (evalBlock 5 envB bDot).ctTrace ∧
    (evalBlock 5 envA bDot).ctTrace = [] := by
  decide

end ZedVerify.OptionalSemicolonDotAssignGrammarSound

/-! ============================================================================
    Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.OptionalSemicolonDotAssignGrammarSound.empty_semi_hard_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.OptionalSemicolonDotAssignGrammarSound.empty_semi_hard_rejected

/-- info: 'ZedVerify.OptionalSemicolonDotAssignGrammarSound.double_semi_after_if_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.OptionalSemicolonDotAssignGrammarSound.double_semi_after_if_rejected

/--
info: 'ZedVerify.OptionalSemicolonDotAssignGrammarSound.optional_semi_normalization_invariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptionalSemicolonDotAssignGrammarSound.optional_semi_normalization_invariance

/--
info: 'ZedVerify.OptionalSemicolonDotAssignGrammarSound.emitBlock_unambiguous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptionalSemicolonDotAssignGrammarSound.emitBlock_unambiguous

/--
info: 'ZedVerify.OptionalSemicolonDotAssignGrammarSound.dot_assign_trailing_record_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptionalSemicolonDotAssignGrammarSound.dot_assign_trailing_record_equiv

/--
info: 'ZedVerify.OptionalSemicolonDotAssignGrammarSound.desugar_dot_assign_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptionalSemicolonDotAssignGrammarSound.desugar_dot_assign_equiv

/--
info: 'ZedVerify.OptionalSemicolonDotAssignGrammarSound.desugar_after_sugar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptionalSemicolonDotAssignGrammarSound.desugar_after_sugar

/--
info: 'ZedVerify.OptionalSemicolonDotAssignGrammarSound.sugarBlock_preserves_ct_noninterference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptionalSemicolonDotAssignGrammarSound.sugarBlock_preserves_ct_noninterference

/--
info: 'ZedVerify.OptionalSemicolonDotAssignGrammarSound.neg_ctrl_field_capture_breaks_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptionalSemicolonDotAssignGrammarSound.neg_ctrl_field_capture_breaks_equiv

/--
info: 'ZedVerify.OptionalSemicolonDotAssignGrammarSound.witness_dot_assign_vs_trailing_record_full_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptionalSemicolonDotAssignGrammarSound.witness_dot_assign_vs_trailing_record_full_eval
