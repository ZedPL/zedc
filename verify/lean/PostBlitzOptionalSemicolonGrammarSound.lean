/-
  Wave 89 Formal Proof (`w89_lean_01_post_blitz_semi`):
  Unambiguous Optional-Semicolon Grammar for Non-Bound `if`/`for` Statements,
  Strict Rejection of Empty `;` Statements (`E_SYN_EMPTY_STMT`), and
  Redundant Block-Return Detection & Semantics-Preserving Rewrite (`W_REDUNDANT_BLOCK_RETURN`).

  Standalone zero-trust Lean 4.36 mechanization (pure Lean core / `Init`, zero external imports)
  formalizing the post-blitz grammar and lint invariants of `zedc`:
    - `zed/selfhost/syntax/post_blitz_grammar_rules.zed`
    - `zed/selfhost/syntax/parser/stmt.zed` (`try_parse_opt_semi_ctrl_item`)
    - `zed/selfhost/syntax/parser/stmt_parts.zed` (`stmt_is_opt_semi_ctrl_expr`,
      `stmt_is_expr_continuation_tok`)
    - `zed/selfhost/syntax/block_lint.zed` (`can_rewrite_redundant_return_block`)
    - `zed/selfhost/syntax/warn_block_return.zed` (`warn_is_redundant_block_return`,
      `collect_asymmetric_if_branches`)

  Models and proves:
    1. Exact classification of optional-semicolon control forms (`isOptSemiCtrlExpr`),
       expression continuation tokens (`isExprContinuationTok`), and statement-start tokens
       (`isStmtStartTok`), including `.dot` lookahead disambiguation for Form-2 `.field = expr;`.
    2. Total, deterministic statement-sequence parser (`parseBlockSeq`) proving:
         - Unambiguous optional-semicolon equivalence for non-bound braced `if`/`for` statements;
         - Continuation preservation (never splitting `if { ... } + 1` or `if { ... }(x)`);
         - Mandatory `;` enforcement on bound `x = if/for/loop` and non-braced `if ... then ... else`;
         - Canonical render-parse roundtrip injectivity / unambiguity (`renderCanonical`).
    3. Strict rejection of empty `;` statements (`E_SYN_EMPTY_STMT`) at statement-start positions
       (leading `;`, double `;;` after optional-`;` `if`/`for`, simple statements, or bound forms),
       zero false positives on canonical streams, and `FormatOnly` deletion repair soundness
       (`repairEmptyStmts_preserves_ast_and_clears_empty`).
    4. Executable big-step semantics for blocks, bindings, Form-2 dot-exposed fields, anonymous
       record literals, and early `return` control flow, proving that when the normative
       `W_REDUNDANT_BLOCK_RETURN` soundness gate (`canRewriteRedundantReturnBlock`) holds,
       rewriting `{ f1: e1, ..., fk: ek }` to `.f1 = e1; ... .fk = ek;` preserves exact
       operational semantics (`rewrite_redundant_return_preserves_semantics`) and eliminates the
       warning (`rewrite_eliminates_warning`).
    5. Symmetric `if`-branch Form-2 shape compatibility (`ifTreeForm2Compatible`), proving
       suppression on one-armed `if` and asymmetric `if`/`else` arms to prevent
       `E_BRANCH_SHAPE_MISMATCH`, and shape preservation across symmetric rewrites.
    6. Seven concrete negative-control refutation theorems (`¬ ...`) proving buggy variants fail,
       nine executable `rfl`/`decide` witnesses, and a master soundness theorem audited with
       `#print axioms` (zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`,
       zero `implemented_by`, zero `partial`, zero `native_decide`).
-/

namespace ZedVerify.PostBlitzOptionalSemicolonGrammarSound

/-! === PART 1: SURFACE TOKENS, CONTROL FORMS & CONTINUATION DISAMBIGUATION === -/

/-- Surface lexer tokens relevant to optional-semicolon and continuation disambiguation. -/
inductive SurfaceTok where
  | kwIf
  | kwElse
  | kwThen
  | kwFor
  | kwLoop
  | kwReturn
  | kwBreak
  | ident (name : String)
  | intLit (n : Nat)
  | lBrace
  | rBrace
  | lParen
  | rParen
  | lBracket
  | rBracket
  | semi
  | eq
  | dot
  | colon
  | comma
  | plus
  | minus
  | star
  | dotDot
  | eof
  deriving DecidableEq, Repr

/-- Mirrors `stmt_is_expr_continuation_tok` in `zed/selfhost/syntax/parser/stmt_parts.zed`:
    tokens that continue an expression via postfix or infix syntax. -/
def isExprContinuationTok : SurfaceTok → Bool
  | .dot | .lParen | .lBracket | .plus | .minus | .star | .dotDot | .kwElse => true
  | _ => false

/-- Mirrors `is_stmt_start` in `zed/selfhost/syntax/post_blitz_grammar_rules.zed`:
    tokens that can begin a new statement inside a block. -/
def isStmtStartTok : SurfaceTok → Bool
  | .ident _ | .dot | .lBrace | .kwIf | .kwFor | .kwLoop | .kwReturn | .kwBreak => true
  | _ => false

/-- Lookahead mirroring `looks_like_dot_decl_item` in `zed/selfhost/syntax/parser/stmt.zed`:
    recognizes Form-2 `.field = ...` declarations vs postfix `.field` member access. -/
def looksLikeDotDecl : List SurfaceTok → Bool
  | .dot :: .ident _ :: .eq :: _ => true
  | _ => false

/-- Decision rule mirroring `try_parse_opt_semi_ctrl_item` (lines 172–176 of `stmt.zed`):
    given the remaining surface tokens after a non-bound braced `if`/`for` expression,
    returns `true` iff the parser terminates it as a statement (without `;`). -/
def terminatesOptSemiWithoutSemi : List SurfaceTok → Bool
  | [] => false
  | .rBrace :: _ => false
  | .eof :: _ => false
  | ts@(t :: _) => looksLikeDotDecl ts || !isExprContinuationTok t

/-- Theorem 1: Only `.dot` is shared between `isStmtStartTok` and `isExprContinuationTok`;
    every other token is strictly disjoint between statement starters and expression continuations. -/
theorem stmtStart_continuation_overlap_only_dot (t : SurfaceTok) :
    isStmtStartTok t = true → isExprContinuationTok t = true → t = .dot := by
  cases t <;> simp [isStmtStartTok, isExprContinuationTok]

/-- Theorem 2: A Form-2 dot declaration `.field = ...` always terminates a preceding
    non-bound braced `if`/`for` without requiring `;`. -/
theorem dotDecl_terminates_optSemi (f : String) (rest : List SurfaceTok) :
    terminatesOptSemiWithoutSemi (.dot :: .ident f :: .eq :: rest) = true := by
  rfl

/-- Theorem 3: A postfix field access `.field` (not followed by `=`) does NOT terminate
    a preceding braced `if`/`for` — it continues the expression. -/
theorem dotFieldAccess_continues_expr (f : String) (t : SurfaceTok) (rest : List SurfaceTok)
    (hne : t ≠ .eq) :
    terminatesOptSemiWithoutSemi (.dot :: .ident f :: t :: rest) = false := by
  cases t <;> simp [terminatesOptSemiWithoutSemi, looksLikeDotDecl, isExprContinuationTok] at hne ⊢

/-- Theorem 4: Any non-dot expression continuation (`+`, `-`, `*`, `(`, `[`, `..`, `else`)
    never terminates a preceding braced `if`/`for` as a standalone statement. -/
theorem nonDot_continuation_never_terminates (t : SurfaceTok) (rest : List SurfaceTok)
    (hcont : isExprContinuationTok t = true) (hndot : t ≠ .dot) :
    terminatesOptSemiWithoutSemi (t :: rest) = false := by
  cases t <;> simp [isExprContinuationTok, terminatesOptSemiWithoutSemi, looksLikeDotDecl] at hcont hndot ⊢

/-- Control-flow expression shapes distinguished by `stmt_is_opt_semi_ctrl_expr`. -/
inductive CtrlForm where
  | ifBlock        -- `if cond { ... }` or `if cond { ... } else { ... }`
  | ifElseIfBlock  -- `if c1 { ... } else if c2 { ... } else { ... }`
  | ifThenElse     -- `if cond then e1 else e2` (expression form, NOT opt-semi)
  | forBlock       -- `for x in xs { ... }`
  | forMatch       -- `for x in xs match { ... }`
  | forExpr        -- `for x in xs -> expr` (non-braced, NOT opt-semi)
  | loopBlock      -- `loop { ... }` (NOT opt-semi as non-bound statement per `stmt_parts.zed`)
  | otherExpr      -- arbitrary non-control expression
  deriving DecidableEq, Repr

/-- Mirrors `stmt_is_opt_semi_ctrl_expr` in `zed/selfhost/syntax/parser/stmt_parts.zed`. -/
def isOptSemiCtrlExpr : CtrlForm → Bool
  | .ifBlock | .ifElseIfBlock | .forBlock | .forMatch => true
  | .ifThenElse | .forExpr | .loopBlock | .otherExpr => false

/-- Theorem 5: `if ... then ... else ...` is strictly excluded from optional-semicolon omission. -/
theorem ifThenElse_not_optSemi : isOptSemiCtrlExpr .ifThenElse = false := rfl

/-- Theorem 6: `forExpr`, `loopBlock`, and `otherExpr` are strictly excluded from optional-semicolon omission. -/
theorem non_optSemi_forms_excluded :
    isOptSemiCtrlExpr .forExpr = false ∧
    isOptSemiCtrlExpr .loopBlock = false ∧
    isOptSemiCtrlExpr .otherExpr = false :=
  ⟨rfl, rfl, rfl⟩

/-! === PART 2: STATEMENT-SEQUENCE PARSER, UNAMBIGUITY & `E_SYN_EMPTY_STMT` === -/

/-- Diagnostic codes produced by the post-blitz grammar and lint passes. -/
inductive DiagCode where
  | E_SYN_EMPTY_STMT
  | E_SYN_MISSING_SEMI
  | W_REDUNDANT_BLOCK_RETURN
  | E_BRANCH_SHAPE_MISMATCH
  deriving DecidableEq, Repr

/-- Structured statement-level token stream inside a block body.
    Captures the exact grammar boundary between control-flow heads, bound forms,
    Form-2 dot declarations, expression continuations, and semicolons. -/
inductive StmtTok where
  | ctrl (cf : CtrlForm) (id : Nat)
  | boundCtrl (lhs : String) (cf : CtrlForm) (id : Nat)
  | simpleStmt (id : Nat)
  | dotDecl (field : String) (id : Nat)
  | contOp (opId : Nat) (rhsId : Nat)
  | semi
  deriving DecidableEq, Repr

/-- Parsed block item AST produced by `parseBlockSeq`. -/
inductive ParsedItem where
  | ctrlStmt (cf : CtrlForm) (id : Nat)
  | tailCtrl (cf : CtrlForm) (id : Nat)
  | continuedCtrl (cf : CtrlForm) (id : Nat) (opId : Nat) (rhsId : Nat)
  | bindCtrl (lhs : String) (cf : CtrlForm) (id : Nat)
  | simple (id : Nat)
  | dotBind (field : String) (id : Nat)
  deriving DecidableEq, Repr

/-- Parser output: ordered list of parsed items and ordered list of diagnostics. -/
structure ParseResult where
  items : List ParsedItem
  diags : List DiagCode
  deriving DecidableEq, Repr

/-- Predicate identifying a statement-starting token (not `.semi`, not `.contOp`). -/
def isStmtHeadTok : StmtTok → Bool
  | .ctrl _ _ | .boundCtrl _ _ _ | .simpleStmt _ | .dotDecl _ _ => true
  | .contOp _ _ | .semi => false

/-- Helper to prepend one parsed item and optional diagnostic to a recursive parse result. -/
def consItem (it : ParsedItem) (d? : Option DiagCode) (r : ParseResult) : ParseResult :=
  match d? with
  | none => { items := it :: r.items, diags := r.diags }
  | some d => { items := it :: r.items, diags := d :: r.diags }

/-- Total, structurally recursive deterministic parser for block statement sequences.
    Enforces:
      (1) Every stray `.semi` at statement position emits `E_SYN_EMPTY_STMT`;
      (2) Non-bound `if`/`for` with `isOptSemiCtrlExpr cf = true` accepts an optional single `;`,
          preserves `.contOp` continuations, and cleanly splits before any `isStmtHeadTok`
          (including `.dotDecl`);
      (3) Bound `x = if/for/loop`, non-braced `ifThenElse`, simple statements, dot declarations,
          and continued expressions require `;` whenever followed by another statement,
          emitting `E_SYN_MISSING_SEMI` otherwise. -/
def parseBlockSeq : List StmtTok → ParseResult
  | [] => { items := [], diags := [] }
  | .semi :: rest =>
      let r := parseBlockSeq rest
      { items := r.items, diags := .E_SYN_EMPTY_STMT :: r.diags }
  | .ctrl cf id :: rest =>
      match rest with
      | [] => { items := [.tailCtrl cf id], diags := [] }
      | .contOp op rhs :: rest2 =>
          match rest2 with
          | [] => { items := [.continuedCtrl cf id op rhs], diags := [] }
          | .semi :: rest3 =>
              consItem (.continuedCtrl cf id op rhs) none (parseBlockSeq rest3)
          | next :: rest3 =>
              consItem (.continuedCtrl cf id op rhs) (some .E_SYN_MISSING_SEMI)
                (parseBlockSeq (next :: rest3))
      | .semi :: rest2 =>
          consItem (.ctrlStmt cf id) none (parseBlockSeq rest2)
      | next :: rest2 =>
          if isOptSemiCtrlExpr cf then
            consItem (.ctrlStmt cf id) none (parseBlockSeq (next :: rest2))
          else
            consItem (.ctrlStmt cf id) (some .E_SYN_MISSING_SEMI)
              (parseBlockSeq (next :: rest2))
  | .boundCtrl lhs cf id :: rest =>
      match rest with
      | [] => { items := [.bindCtrl lhs cf id], diags := [] }
      | .semi :: rest2 =>
          consItem (.bindCtrl lhs cf id) none (parseBlockSeq rest2)
      | next :: rest2 =>
          consItem (.bindCtrl lhs cf id) (some .E_SYN_MISSING_SEMI)
            (parseBlockSeq (next :: rest2))
  | .simpleStmt id :: rest =>
      match rest with
      | [] => { items := [.simple id], diags := [] }
      | .semi :: rest2 =>
          consItem (.simple id) none (parseBlockSeq rest2)
      | next :: rest2 =>
          consItem (.simple id) (some .E_SYN_MISSING_SEMI)
            (parseBlockSeq (next :: rest2))
  | .dotDecl f id :: rest =>
      match rest with
      | [] => { items := [.dotBind f id], diags := [] }
      | .semi :: rest2 =>
          consItem (.dotBind f id) none (parseBlockSeq rest2)
      | next :: rest2 =>
          consItem (.dotBind f id) (some .E_SYN_MISSING_SEMI)
            (parseBlockSeq (next :: rest2))
  | .contOp _ _ :: rest =>
      let r := parseBlockSeq rest
      { items := r.items, diags := .E_SYN_MISSING_SEMI :: r.diags }

/-- Count of occurrences of `code` in a diagnostic list. -/
def countDiag (code : DiagCode) (ds : List DiagCode) : Nat :=
  ds.foldl (fun acc d => if d == code then acc + 1 else acc) 0

/-- Helper lemma: `countDiag` on `d :: ds` increments iff `d = code`. -/
theorem countDiag_cons (code d : DiagCode) (ds : List DiagCode) :
    countDiag code (d :: ds) = (if d == code then 1 else 0) + countDiag code ds := by
  unfold countDiag
  have hgen : ∀ (n : Nat) (xs : List DiagCode),
      xs.foldl (fun acc x => if x == code then acc + 1 else acc) n =
      n + xs.foldl (fun acc x => if x == code then acc + 1 else acc) 0 := by
    intro n xs
    induction xs generalizing n with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl]
      by_cases hx : (x == code) = true
      · simp only [hx, ite_true]
        rw [ih (n + 1), ih 1]
        omega
      · simp only [hx, Bool.false_eq_true, ite_false]
        rw [ih n]
  simp only [List.foldl]
  by_cases hd : (d == code) = true
  · simp only [hd, ite_true]
    exact hgen 1 ds
  · simp only [hd, Bool.false_eq_true, ite_false, Nat.zero_add]

/-- Theorem 7 (Optional-Semicolon Parse Equivalence):
    For any non-bound braced `if`/`for` (`isOptSemiCtrlExpr cf = true`) followed by any
    statement-starting token `next`, omitting or writing a single `;` yields the EXACT same
    parsed AST and diagnostics. -/
theorem optSemi_ctrl_with_and_without_semi_equiv
    (cf : CtrlForm) (id : Nat) (next : StmtTok) (rest : List StmtTok)
    (hopt : isOptSemiCtrlExpr cf = true)
    (hhead : isStmtHeadTok next = true) :
    parseBlockSeq (.ctrl cf id :: .semi :: next :: rest) =
    parseBlockSeq (.ctrl cf id :: next :: rest) := by
  cases next <;> simp [isStmtHeadTok] at hhead
  all_goals
    simp [parseBlockSeq, hopt]

/-- Theorem 8 (Non-Bound Braced `if`/`for` Continuation Preservation):
    When followed by `.contOp op rhs`, a non-bound braced `if`/`for` is NEVER split into
    separate statements; it always parses as a single `continuedCtrl` expression. -/
theorem optSemi_ctrl_with_contOp_not_split
    (cf : CtrlForm) (id op rhs : Nat) (rest : List StmtTok) :
    (parseBlockSeq (.ctrl cf id :: .contOp op rhs :: rest)).items =
      .continuedCtrl cf id op rhs ::
        (match rest with
         | [] => []
         | .semi :: r => (parseBlockSeq r).items
         | t :: r => (parseBlockSeq (t :: r)).items) := by
  cases rest with
  | nil => rfl
  | cons t r =>
    cases t <;> rfl

/-- Theorem 9 (Form-2 `.dotDecl` Boundary After Optional-Semicolon `if`/`for`):
    A non-bound braced `if`/`for` followed directly by `.dotDecl f id` (e.g. `.x = 1;`)
    splits cleanly without emitting `E_SYN_MISSING_SEMI`. -/
theorem optSemi_ctrl_followed_by_dotDecl_clean
    (cf : CtrlForm) (id id2 : Nat) (f : String) (rest : List StmtTok)
    (hopt : isOptSemiCtrlExpr cf = true) :
    parseBlockSeq (.ctrl cf id :: .dotDecl f id2 :: rest) =
    consItem (.ctrlStmt cf id) none (parseBlockSeq (.dotDecl f id2 :: rest)) := by
  simp [parseBlockSeq, hopt]

/-- Theorem 10 (Mandatory Semicolon on Bound `x = if/for/loop`):
    A bound `x = if/for/loop` followed by any statement without `;` ALWAYS emits
    `E_SYN_MISSING_SEMI`, even when `isOptSemiCtrlExpr cf = true`. -/
theorem bound_ctrl_requires_semi_before_stmt
    (lhs : String) (cf : CtrlForm) (id : Nat) (next : StmtTok) (rest : List StmtTok)
    (hhead : isStmtHeadTok next = true) :
    (parseBlockSeq (.boundCtrl lhs cf id :: next :: rest)).diags =
      .E_SYN_MISSING_SEMI :: (parseBlockSeq (next :: rest)).diags := by
  cases next <;> simp [isStmtHeadTok] at hhead
  all_goals rfl

/-- Theorem 11 (Bound `x = if/for/loop` With Semicolon Is Clean):
    Providing `;` after a bound `if`/`for`/`loop` consumes the `;` with zero diagnostics added. -/
theorem bound_ctrl_with_semi_clean
    (lhs : String) (cf : CtrlForm) (id : Nat) (rest : List StmtTok) :
    parseBlockSeq (.boundCtrl lhs cf id :: .semi :: rest) =
    consItem (.bindCtrl lhs cf id) none (parseBlockSeq rest) := by
  rfl

/-- Theorem 12 (Non-Braced `if ... then ... else ...` Requires Semicolon):
    A non-braced `ifThenElse` followed by another statement without `;` emits `E_SYN_MISSING_SEMI`. -/
theorem ifThenElse_requires_semi_before_stmt
    (id : Nat) (next : StmtTok) (rest : List StmtTok)
    (hhead : isStmtHeadTok next = true) :
    (parseBlockSeq (.ctrl .ifThenElse id :: next :: rest)).diags =
      .E_SYN_MISSING_SEMI :: (parseBlockSeq (next :: rest)).diags := by
  cases next <;> simp [isStmtHeadTok] at hhead
  all_goals simp [parseBlockSeq, isOptSemiCtrlExpr, consItem]

/-- Canonical well-formedness predicate for a parsed item list (tail items appear only last). -/
def isCanonicalItems : List ParsedItem → Bool
  | [] => true
  | [.tailCtrl _ _] => true
  | .tailCtrl _ _ :: _ => false
  | _ :: rest => isCanonicalItems rest

/-- Canonical serializer from a well-formed AST to a semicolon-minimal token stream
    (omits `;` on non-bound optional-semicolon `if`/`for`, writes `;` on all other non-tail items). -/
def renderCanonical : List ParsedItem → List StmtTok
  | [] => []
  | [.tailCtrl cf id] => [.ctrl cf id]
  | .tailCtrl cf id :: rest => .ctrl cf id :: renderCanonical rest
  | .ctrlStmt cf id :: [] => [.ctrl cf id, .semi]
  | .ctrlStmt cf id :: rest =>
      if isOptSemiCtrlExpr cf then
        .ctrl cf id :: renderCanonical rest
      else
        .ctrl cf id :: .semi :: renderCanonical rest
  | .continuedCtrl cf id op rhs :: [] => [.ctrl cf id, .contOp op rhs]
  | .continuedCtrl cf id op rhs :: rest =>
      .ctrl cf id :: .contOp op rhs :: .semi :: renderCanonical rest
  | .bindCtrl lhs cf id :: [] => [.boundCtrl lhs cf id]
  | .bindCtrl lhs cf id :: rest => .boundCtrl lhs cf id :: .semi :: renderCanonical rest
  | .simple id :: [] => [.simpleStmt id]
  | .simple id :: rest => .simpleStmt id :: .semi :: renderCanonical rest
  | .dotBind f id :: [] => [.dotDecl f id]
  | .dotBind f id :: rest => .dotDecl f id :: .semi :: renderCanonical rest

/-- Lemma 13: Every non-empty canonical item list renders to a stream starting with a statement head. -/
theorem renderCanonical_head_is_stmt (x : ParsedItem) (xs : List ParsedItem) :
    ∃ t rest, renderCanonical (x :: xs) = t :: rest ∧ isStmtHeadTok t = true := by
  cases x with
  | ctrlStmt cf id =>
    cases xs with
    | nil => exact ⟨.ctrl cf id, [.semi], rfl, rfl⟩
    | cons y ys =>
      by_cases h : isOptSemiCtrlExpr cf = true
      · exact ⟨.ctrl cf id, renderCanonical (y :: ys), by simp [renderCanonical, h], rfl⟩
      · exact ⟨.ctrl cf id, .semi :: renderCanonical (y :: ys), by simp [renderCanonical, h], rfl⟩
  | tailCtrl cf id =>
    cases xs with
    | nil => exact ⟨.ctrl cf id, [], rfl, rfl⟩
    | cons y ys => exact ⟨.ctrl cf id, renderCanonical (y :: ys), rfl, rfl⟩
  | continuedCtrl cf id op rhs =>
    cases xs with
    | nil => exact ⟨.ctrl cf id, [.contOp op rhs], rfl, rfl⟩
    | cons y ys => exact ⟨.ctrl cf id, .contOp op rhs :: .semi :: renderCanonical (y :: ys), rfl, rfl⟩
  | bindCtrl lhs cf id =>
    cases xs with
    | nil => exact ⟨.boundCtrl lhs cf id, [], rfl, rfl⟩
    | cons y ys => exact ⟨.boundCtrl lhs cf id, .semi :: renderCanonical (y :: ys), rfl, rfl⟩
  | simple id =>
    cases xs with
    | nil => exact ⟨.simpleStmt id, [], rfl, rfl⟩
    | cons y ys => exact ⟨.simpleStmt id, .semi :: renderCanonical (y :: ys), rfl, rfl⟩
  | dotBind f id =>
    cases xs with
    | nil => exact ⟨.dotDecl f id, [], rfl, rfl⟩
    | cons y ys => exact ⟨.dotDecl f id, .semi :: renderCanonical (y :: ys), rfl, rfl⟩

/-- Theorem 14 (Grammar Unambiguity / Render-Parse Roundtrip Soundness):
    Every canonical AST list renders to a token stream that parses back to the EXACT same
    AST with ZERO diagnostics (zero `E_SYN_EMPTY_STMT` and zero `E_SYN_MISSING_SEMI`). -/
theorem renderCanonical_parse_roundtrip (items : List ParsedItem)
    (hcanon : isCanonicalItems items = true) :
    parseBlockSeq (renderCanonical items) = { items := items, diags := [] } := by
  induction items with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases x <;> rfl
    | cons y ys =>
      have hcanon_tail : isCanonicalItems (y :: ys) = true := by
        cases x <;> simp [isCanonicalItems] at hcanon ⊢
        all_goals exact hcanon
      have ih' := ih hcanon_tail
      cases x with
      | tailCtrl cf id =>
        simp [isCanonicalItems] at hcanon
      | ctrlStmt cf id =>
        by_cases hopt : isOptSemiCtrlExpr cf = true
        · simp only [renderCanonical, hopt, ite_true]
          rcases renderCanonical_head_is_stmt y ys with ⟨t, r, htr, hhead⟩
          rw [htr]
          cases t <;> simp [isStmtHeadTok] at hhead
          all_goals
            simp [parseBlockSeq, hopt, consItem, ← htr, ih']
        · simp only [renderCanonical, hopt]
          simp [parseBlockSeq, consItem, ih']
      | continuedCtrl cf id op rhs =>
        simp [renderCanonical, parseBlockSeq, consItem, ih']
      | bindCtrl lhs cf id =>
        simp [renderCanonical, parseBlockSeq, consItem, ih']
      | simple id =>
        simp [renderCanonical, parseBlockSeq, consItem, ih']
      | dotBind f id =>
        simp [renderCanonical, parseBlockSeq, consItem, ih']

/-- Corollary 15 (Canonical Grammar Injectivity / Unambiguity):
    Two canonical ASTs that render to the same token stream are necessarily identical. -/
theorem renderCanonical_injective (a b : List ParsedItem)
    (ha : isCanonicalItems a = true) (hb : isCanonicalItems b = true)
    (heq : renderCanonical a = renderCanonical b) :
    a = b := by
  have h1 := renderCanonical_parse_roundtrip a ha
  have h2 := renderCanonical_parse_roundtrip b hb
  rw [heq] at h1
  rw [h1] at h2
  injection h2

/-! === PART 3: STRICT REJECTION OF EMPTY `;` STATEMENTS (`E_SYN_EMPTY_STMT`) & REPAIR === -/

/-- Theorem 16 (Strict Rejection of Leading Stray `;`):
    Every token stream starting with `.semi` produces `E_SYN_EMPTY_STMT` and has
    `countDiag .E_SYN_EMPTY_STMT ≥ 1`. -/
theorem leading_semi_rejected (rest : List StmtTok) :
    (parseBlockSeq (.semi :: rest)).diags =
      .E_SYN_EMPTY_STMT :: (parseBlockSeq rest).diags ∧
    countDiag .E_SYN_EMPTY_STMT (parseBlockSeq (.semi :: rest)).diags =
      countDiag .E_SYN_EMPTY_STMT (parseBlockSeq rest).diags + 1 := by
  constructor
  · rfl
  · change countDiag .E_SYN_EMPTY_STMT (.E_SYN_EMPTY_STMT :: (parseBlockSeq rest).diags) = _
    rw [countDiag_cons]
    simp [Nat.add_comm]

/-- Theorem 17 (Double Semicolon After Optional-`;` `if`/`for` Strictly Rejected):
    Writing `if c { ... };;` consumes the first `;` as optional terminator and
    strictly rejects the second `;` with `E_SYN_EMPTY_STMT`. -/
theorem double_semi_after_ctrl_rejected (cf : CtrlForm) (id : Nat) (rest : List StmtTok) :
    (parseBlockSeq (.ctrl cf id :: .semi :: .semi :: rest)).diags =
      .E_SYN_EMPTY_STMT :: (parseBlockSeq rest).diags := by
  rfl

/-- Theorem 18 (Double Semicolon After Bound `if`/`for`/`loop` or Simple Statement Strictly Rejected):
    Writing `x = if c { ... };;` or `s;;` strictly rejects the extra `;` with `E_SYN_EMPTY_STMT`. -/
theorem double_semi_after_bound_and_simple_rejected
    (lhs : String) (cf : CtrlForm) (id : Nat) (rest : List StmtTok) :
    (parseBlockSeq (.boundCtrl lhs cf id :: .semi :: .semi :: rest)).diags =
      .E_SYN_EMPTY_STMT :: (parseBlockSeq rest).diags ∧
    (parseBlockSeq (.simpleStmt id :: .semi :: .semi :: rest)).diags =
      .E_SYN_EMPTY_STMT :: (parseBlockSeq rest).diags :=
  ⟨rfl, rfl⟩

/-- Theorem 19 (`FormatOnly` Single-Deletion Repair Soundness):
    Deleting a stray leading `.semi` preserves the exact parsed AST while strictly
    reducing `E_SYN_EMPTY_STMT` count by 1. -/
theorem delete_leading_semi_repair_sound (rest : List StmtTok) :
    (parseBlockSeq rest).items = (parseBlockSeq (.semi :: rest)).items ∧
    countDiag .E_SYN_EMPTY_STMT (parseBlockSeq rest).diags + 1 =
      countDiag .E_SYN_EMPTY_STMT (parseBlockSeq (.semi :: rest)).diags := by
  constructor
  · rfl
  · exact (leading_semi_rejected rest).2.symm

/-- Total `FormatOnly` repair pass that deletes all stray statement-position `;` tokens. -/
def repairEmptyStmts : List StmtTok → List StmtTok
  | [] => []
  | .semi :: rest => repairEmptyStmts rest
  | .ctrl cf id :: rest =>
      match rest with
      | [] => [.ctrl cf id]
      | .contOp op rhs :: rest2 =>
          match rest2 with
          | [] => [.ctrl cf id, .contOp op rhs]
          | .semi :: rest3 => .ctrl cf id :: .contOp op rhs :: .semi :: repairEmptyStmts rest3
          | next :: rest3 => .ctrl cf id :: .contOp op rhs :: repairEmptyStmts (next :: rest3)
      | .semi :: rest2 => .ctrl cf id :: .semi :: repairEmptyStmts rest2
      | next :: rest2 => .ctrl cf id :: repairEmptyStmts (next :: rest2)
  | .boundCtrl lhs cf id :: rest =>
      match rest with
      | [] => [.boundCtrl lhs cf id]
      | .semi :: rest2 => .boundCtrl lhs cf id :: .semi :: repairEmptyStmts rest2
      | next :: rest2 => .boundCtrl lhs cf id :: repairEmptyStmts (next :: rest2)
  | .simpleStmt id :: rest =>
      match rest with
      | [] => [.simpleStmt id]
      | .semi :: rest2 => .simpleStmt id :: .semi :: repairEmptyStmts rest2
      | next :: rest2 => .simpleStmt id :: repairEmptyStmts (next :: rest2)
  | .dotDecl f id :: rest =>
      match rest with
      | [] => [.dotDecl f id]
      | .semi :: rest2 => .dotDecl f id :: .semi :: repairEmptyStmts rest2
      | next :: rest2 => .dotDecl f id :: repairEmptyStmts (next :: rest2)
  | .contOp op rhs :: rest => .contOp op rhs :: repairEmptyStmts rest

/-- Helper: every non-`.semi` head token stays at the head after `repairEmptyStmts`. -/
theorem repairEmptyStmts_nonsemi_head (t : StmtTok) (rest : List StmtTok) (hne : t ≠ .semi) :
    ∃ r', repairEmptyStmts (t :: rest) = t :: r' := by
  cases t with
  | semi => exact False.elim (hne rfl)
  | ctrl cf id =>
    cases rest with
    | nil => exact ⟨[], rfl⟩
    | cons t2 r2 =>
      cases t2 with
      | semi => exact ⟨.semi :: repairEmptyStmts r2, rfl⟩
      | contOp op rhs =>
        cases r2 with
        | nil => exact ⟨[.contOp op rhs], rfl⟩
        | cons t3 r3 =>
          cases t3 with
          | semi => exact ⟨.contOp op rhs :: .semi :: repairEmptyStmts r3, rfl⟩
          | _ => exact ⟨.contOp op rhs :: repairEmptyStmts (_ :: r3), rfl⟩
      | _ => exact ⟨repairEmptyStmts (_ :: r2), rfl⟩
  | boundCtrl lhs cf id =>
    cases rest with
    | nil => exact ⟨[], rfl⟩
    | cons t2 r2 =>
      cases t2 with
      | semi => exact ⟨.semi :: repairEmptyStmts r2, rfl⟩
      | _ => exact ⟨repairEmptyStmts (_ :: r2), rfl⟩
  | simpleStmt id =>
    cases rest with
    | nil => exact ⟨[], rfl⟩
    | cons t2 r2 =>
      cases t2 with
      | semi => exact ⟨.semi :: repairEmptyStmts r2, rfl⟩
      | _ => exact ⟨repairEmptyStmts (_ :: r2), rfl⟩
  | dotDecl f id =>
    cases rest with
    | nil => exact ⟨[], rfl⟩
    | cons t2 r2 =>
      cases t2 with
      | semi => exact ⟨.semi :: repairEmptyStmts r2, rfl⟩
      | _ => exact ⟨repairEmptyStmts (_ :: r2), rfl⟩
  | contOp op rhs =>
    exact ⟨repairEmptyStmts rest, rfl⟩

/-- Theorem 20 (Global `E_SYN_EMPTY_STMT` Repair Soundness):
    Running `repairEmptyStmts` on any token stream preserves the exact parsed AST
    and reduces `countDiag .E_SYN_EMPTY_STMT` to `0`. -/
theorem repairEmptyStmts_preserves_ast_and_clears_empty : ∀ (ts : List StmtTok),
    (parseBlockSeq (repairEmptyStmts ts)).items = (parseBlockSeq ts).items ∧
    countDiag .E_SYN_EMPTY_STMT (parseBlockSeq (repairEmptyStmts ts)).diags = 0
  | [] => ⟨rfl, rfl⟩
  | .semi :: rest => repairEmptyStmts_preserves_ast_and_clears_empty rest
  | .ctrl cf id :: [] => ⟨rfl, rfl⟩
  | .ctrl cf id :: .semi :: rest2 => by
      have ih := repairEmptyStmts_preserves_ast_and_clears_empty rest2
      simp only [repairEmptyStmts, parseBlockSeq, consItem]
      exact ⟨congrArg (ParsedItem.ctrlStmt cf id :: ·) ih.1, ih.2⟩
  | .ctrl cf id :: .contOp op rhs :: [] => ⟨rfl, rfl⟩
  | .ctrl cf id :: .contOp op rhs :: .semi :: rest3 => by
      have ih := repairEmptyStmts_preserves_ast_and_clears_empty rest3
      simp only [repairEmptyStmts, parseBlockSeq, consItem]
      exact ⟨congrArg (ParsedItem.continuedCtrl cf id op rhs :: ·) ih.1, ih.2⟩
  | .ctrl cf id :: .contOp op rhs :: next :: rest3 => by
      by_cases hsemi : next = .semi
      · subst hsemi
        have ih := repairEmptyStmts_preserves_ast_and_clears_empty rest3
        simp only [repairEmptyStmts, parseBlockSeq, consItem]
        exact ⟨congrArg (ParsedItem.continuedCtrl cf id op rhs :: ·) ih.1, ih.2⟩
      · have ih := repairEmptyStmts_preserves_ast_and_clears_empty (next :: rest3)
        rcases repairEmptyStmts_nonsemi_head next rest3 hsemi with ⟨r', hr'⟩
        have hstep : repairEmptyStmts (.ctrl cf id :: .contOp op rhs :: next :: rest3) =
            .ctrl cf id :: .contOp op rhs :: next :: r' := by
          cases next with
          | semi => exact False.elim (hsemi rfl)
          | contOp _ _ => simp [repairEmptyStmts] at hr' ⊢; exact hr'
          | _ => simp [repairEmptyStmts, hr']
        rw [hstep]
        rw [hr'] at ih
        cases next with
        | semi => exact False.elim (hsemi rfl)
        | _ =>
          simp only [parseBlockSeq, consItem]
          constructor
          · exact congrArg (ParsedItem.continuedCtrl cf id op rhs :: ·) ih.1
          · rw [countDiag_cons]; simpa [parseBlockSeq] using ih.2
  | .ctrl cf id :: next :: rest2 => by
      by_cases hsemi : next = .semi
      · subst hsemi
        have ih := repairEmptyStmts_preserves_ast_and_clears_empty rest2
        simp only [repairEmptyStmts, parseBlockSeq, consItem]
        exact ⟨congrArg (ParsedItem.ctrlStmt cf id :: ·) ih.1, ih.2⟩
      · cases hcont : next with
        | semi => exact False.elim (hsemi hcont)
        | contOp op rhs =>
          cases rest2 with
          | nil => exact ⟨rfl, rfl⟩
          | cons t3 r3 =>
            by_cases hsemi3 : t3 = .semi
            · subst hsemi3
              have ih := repairEmptyStmts_preserves_ast_and_clears_empty r3
              simp only [repairEmptyStmts, parseBlockSeq, consItem]
              exact ⟨congrArg (ParsedItem.continuedCtrl cf id op rhs :: ·) ih.1, ih.2⟩
            · have ih := repairEmptyStmts_preserves_ast_and_clears_empty (t3 :: r3)
              rcases repairEmptyStmts_nonsemi_head t3 r3 hsemi3 with ⟨r', hr'⟩
              have hstep : repairEmptyStmts (.ctrl cf id :: .contOp op rhs :: t3 :: r3) =
                  .ctrl cf id :: .contOp op rhs :: t3 :: r' := by
                cases t3 with
                | semi => exact False.elim (hsemi3 rfl)
                | contOp _ _ => simp [repairEmptyStmts] at hr' ⊢; exact hr'
                | _ => simp [repairEmptyStmts, hr']
              rw [hstep]
              rw [hr'] at ih
              cases t3 with
              | semi => exact False.elim (hsemi3 rfl)
              | _ =>
                simp only [parseBlockSeq, consItem]
                constructor
                · exact congrArg (ParsedItem.continuedCtrl cf id op rhs :: ·) ih.1
                · rw [countDiag_cons]; simpa [parseBlockSeq] using ih.2
        | ctrl cf' id' =>
          have ih := repairEmptyStmts_preserves_ast_and_clears_empty (.ctrl cf' id' :: rest2)
          rcases repairEmptyStmts_nonsemi_head (.ctrl cf' id') rest2 (by intro h; cases h) with ⟨r', hr'⟩
          have hstep : repairEmptyStmts (.ctrl cf id :: .ctrl cf' id' :: rest2) =
              .ctrl cf id :: .ctrl cf' id' :: r' := by simp [repairEmptyStmts, hr']
          rw [hstep]; rw [hr'] at ih
          by_cases hopt : isOptSemiCtrlExpr cf = true
          · simp [parseBlockSeq, hopt, consItem, ih.1, ih.2]
          · simp only [parseBlockSeq, hopt, Bool.false_eq_true, ite_false, consItem]
            exact ⟨congrArg (ParsedItem.ctrlStmt cf id :: ·) ih.1, by rw [countDiag_cons]; simpa [parseBlockSeq] using ih.2⟩
        | boundCtrl lhs' cf' id' =>
          have ih := repairEmptyStmts_preserves_ast_and_clears_empty (.boundCtrl lhs' cf' id' :: rest2)
          rcases repairEmptyStmts_nonsemi_head (.boundCtrl lhs' cf' id') rest2 (by intro h; cases h) with ⟨r', hr'⟩
          have hstep : repairEmptyStmts (.ctrl cf id :: .boundCtrl lhs' cf' id' :: rest2) =
              .ctrl cf id :: .boundCtrl lhs' cf' id' :: r' := by simp [repairEmptyStmts, hr']
          rw [hstep]; rw [hr'] at ih
          by_cases hopt : isOptSemiCtrlExpr cf = true
          · simp [parseBlockSeq, hopt, consItem, ih.1, ih.2]
          · simp only [parseBlockSeq, hopt, Bool.false_eq_true, ite_false, consItem]
            exact ⟨congrArg (ParsedItem.ctrlStmt cf id :: ·) ih.1, by rw [countDiag_cons]; simpa [parseBlockSeq] using ih.2⟩
        | simpleStmt id' =>
          have ih := repairEmptyStmts_preserves_ast_and_clears_empty (.simpleStmt id' :: rest2)
          rcases repairEmptyStmts_nonsemi_head (.simpleStmt id') rest2 (by intro h; cases h) with ⟨r', hr'⟩
          have hstep : repairEmptyStmts (.ctrl cf id :: .simpleStmt id' :: rest2) =
              .ctrl cf id :: .simpleStmt id' :: r' := by simp [repairEmptyStmts, hr']
          rw [hstep]; rw [hr'] at ih
          by_cases hopt : isOptSemiCtrlExpr cf = true
          · simp [parseBlockSeq, hopt, consItem, ih.1, ih.2]
          · simp only [parseBlockSeq, hopt, Bool.false_eq_true, ite_false, consItem]
            exact ⟨congrArg (ParsedItem.ctrlStmt cf id :: ·) ih.1, by rw [countDiag_cons]; simpa [parseBlockSeq] using ih.2⟩
        | dotDecl f' id' =>
          have ih := repairEmptyStmts_preserves_ast_and_clears_empty (.dotDecl f' id' :: rest2)
          rcases repairEmptyStmts_nonsemi_head (.dotDecl f' id') rest2 (by intro h; cases h) with ⟨r', hr'⟩
          have hstep : repairEmptyStmts (.ctrl cf id :: .dotDecl f' id' :: rest2) =
              .ctrl cf id :: .dotDecl f' id' :: r' := by simp [repairEmptyStmts, hr']
          rw [hstep]; rw [hr'] at ih
          by_cases hopt : isOptSemiCtrlExpr cf = true
          · simp [parseBlockSeq, hopt, consItem, ih.1, ih.2]
          · simp only [parseBlockSeq, hopt, Bool.false_eq_true, ite_false, consItem]
            exact ⟨congrArg (ParsedItem.ctrlStmt cf id :: ·) ih.1, by rw [countDiag_cons]; simpa [parseBlockSeq] using ih.2⟩
  | .boundCtrl lhs cf id :: [] => ⟨rfl, rfl⟩
  | .boundCtrl lhs cf id :: .semi :: rest2 => by
      have ih := repairEmptyStmts_preserves_ast_and_clears_empty rest2
      simp only [repairEmptyStmts, parseBlockSeq, consItem]
      exact ⟨congrArg (ParsedItem.bindCtrl lhs cf id :: ·) ih.1, ih.2⟩
  | .boundCtrl lhs cf id :: next :: rest2 => by
      by_cases hsemi : next = .semi
      · subst hsemi
        have ih := repairEmptyStmts_preserves_ast_and_clears_empty rest2
        simp only [repairEmptyStmts, parseBlockSeq, consItem]
        exact ⟨congrArg (ParsedItem.bindCtrl lhs cf id :: ·) ih.1, ih.2⟩
      · have ih := repairEmptyStmts_preserves_ast_and_clears_empty (next :: rest2)
        rcases repairEmptyStmts_nonsemi_head next rest2 hsemi with ⟨r', hr'⟩
        have hstep : repairEmptyStmts (.boundCtrl lhs cf id :: next :: rest2) =
            .boundCtrl lhs cf id :: next :: r' := by
          cases next with
          | semi => exact False.elim (hsemi rfl)
          | contOp _ _ => simp [repairEmptyStmts] at hr' ⊢; exact hr'
          | _ => simp [repairEmptyStmts, hr']
        rw [hstep]; rw [hr'] at ih
        cases next with
        | semi => exact False.elim (hsemi rfl)
        | _ =>
          simp only [parseBlockSeq, consItem]
          exact ⟨congrArg (ParsedItem.bindCtrl lhs cf id :: ·) ih.1, by rw [countDiag_cons]; simpa [parseBlockSeq] using ih.2⟩
  | .simpleStmt id :: [] => ⟨rfl, rfl⟩
  | .simpleStmt id :: .semi :: rest2 => by
      have ih := repairEmptyStmts_preserves_ast_and_clears_empty rest2
      simp only [repairEmptyStmts, parseBlockSeq, consItem]
      exact ⟨congrArg (ParsedItem.simple id :: ·) ih.1, ih.2⟩
  | .simpleStmt id :: next :: rest2 => by
      by_cases hsemi : next = .semi
      · subst hsemi
        have ih := repairEmptyStmts_preserves_ast_and_clears_empty rest2
        simp only [repairEmptyStmts, parseBlockSeq, consItem]
        exact ⟨congrArg (ParsedItem.simple id :: ·) ih.1, ih.2⟩
      · have ih := repairEmptyStmts_preserves_ast_and_clears_empty (next :: rest2)
        rcases repairEmptyStmts_nonsemi_head next rest2 hsemi with ⟨r', hr'⟩
        have hstep : repairEmptyStmts (.simpleStmt id :: next :: rest2) =
            .simpleStmt id :: next :: r' := by
          cases next with
          | semi => exact False.elim (hsemi rfl)
          | contOp _ _ => simp [repairEmptyStmts] at hr' ⊢; exact hr'
          | _ => simp [repairEmptyStmts, hr']
        rw [hstep]; rw [hr'] at ih
        cases next with
        | semi => exact False.elim (hsemi rfl)
        | _ =>
          simp only [parseBlockSeq, consItem]
          exact ⟨congrArg (ParsedItem.simple id :: ·) ih.1, by rw [countDiag_cons]; simpa [parseBlockSeq] using ih.2⟩
  | .dotDecl f id :: [] => ⟨rfl, rfl⟩
  | .dotDecl f id :: .semi :: rest2 => by
      have ih := repairEmptyStmts_preserves_ast_and_clears_empty rest2
      simp only [repairEmptyStmts, parseBlockSeq, consItem]
      exact ⟨congrArg (ParsedItem.dotBind f id :: ·) ih.1, ih.2⟩
  | .dotDecl f id :: next :: rest2 => by
      by_cases hsemi : next = .semi
      · subst hsemi
        have ih := repairEmptyStmts_preserves_ast_and_clears_empty rest2
        simp only [repairEmptyStmts, parseBlockSeq, consItem]
        exact ⟨congrArg (ParsedItem.dotBind f id :: ·) ih.1, ih.2⟩
      · have ih := repairEmptyStmts_preserves_ast_and_clears_empty (next :: rest2)
        rcases repairEmptyStmts_nonsemi_head next rest2 hsemi with ⟨r', hr'⟩
        have hstep : repairEmptyStmts (.dotDecl f id :: next :: rest2) =
            .dotDecl f id :: next :: r' := by
          cases next with
          | semi => exact False.elim (hsemi rfl)
          | contOp _ _ => simp [repairEmptyStmts] at hr' ⊢; exact hr'
          | _ => simp [repairEmptyStmts, hr']
        rw [hstep]; rw [hr'] at ih
        cases next with
        | semi => exact False.elim (hsemi rfl)
        | _ =>
          simp only [parseBlockSeq, consItem]
          exact ⟨congrArg (ParsedItem.dotBind f id :: ·) ih.1, by rw [countDiag_cons]; simpa [parseBlockSeq] using ih.2⟩
  | .contOp op rhs :: rest => by
      have ih := repairEmptyStmts_preserves_ast_and_clears_empty rest
      simp only [repairEmptyStmts, parseBlockSeq]
      exact ⟨ih.1, by rw [countDiag_cons]; simpa [parseBlockSeq] using ih.2⟩
termination_by ts => ts.length

/-! === PART 4: REDUNDANT BLOCK-RETURN (`W_REDUNDANT_BLOCK_RETURN`) & SEMANTICS PRESERVATION === -/

/-- Syntax mode (`#dotAssign` vs legacy). -/
inductive SyntaxMode where
  | legacy
  | dotAssign
  deriving DecidableEq, Repr

/-- Expressions inside block statements and trailing anonymous record literals. -/
inductive BExpr where
  | lit (n : Nat)
  | var (x : String)
  | add (a b : BExpr)
  | earlyRet (e : BExpr)
  deriving DecidableEq, Repr

/-- One named field `name: val` of a trailing anonymous record literal `{ f1: e1, ..., fk: ek }`. -/
structure RecField where
  name : String
  val : BExpr
  deriving DecidableEq, Repr

/-- Block statements: local binding `x = e;` or Form-2 dot-exposed field `.f = e;`. -/
inductive BStmt where
  | bind (x : String) (e : BExpr)
  | dotSet (f : String) (e : BExpr)
  deriving DecidableEq, Repr

/-- A block with sequential statements and an optional trailing anonymous record literal. -/
structure EvalBlock where
  stmts : List BStmt
  tailRec : Option (List RecField)
  deriving DecidableEq, Repr

/-- Checks whether variable `x` occurs free in expression `e`. -/
def exprMentionsVar (x : String) : BExpr → Bool
  | .lit _ => false
  | .var y => y == x
  | .add a b => exprMentionsVar x a || exprMentionsVar x b
  | .earlyRet e => exprMentionsVar x e

/-- Checks whether expression `e` contains unguarded control flow (`return`). -/
def exprHasUnguardedCtrl : BExpr → Bool
  | .lit _ | .var _ => false
  | .add a b => exprHasUnguardedCtrl a || exprHasUnguardedCtrl b
  | .earlyRet _ => true

/-- Checks whether a statement exposes a Form-2 dot field. -/
def stmtExposesDotField : BStmt → Bool
  | .bind _ _ => false
  | .dotSet _ _ => true

/-- Checks that all record field names are pairwise distinct. -/
def fieldsDistinct : List RecField → Bool
  | [] => true
  | f :: rest => !(rest.any (fun g => g.name == f.name)) && fieldsDistinct rest

/-- Mirrors `is_identity_field` in `zed/selfhost/syntax/block_lint.zed`:
    `true` iff field `x` is bound to the identically named variable `x` (`x: x` or `x:`). -/
def isIdentityField (f : RecField) : Bool :=
  f.val == .var f.name

/-- Mirrors `fields_have_no_shadowing` in `zed/selfhost/syntax/block_lint.zed`:
    no earlier non-identity field `f_i` occurs free in any later field expression `e_j` (`i < j`). -/
def fieldsNoShadowing : List RecField → Bool
  | [] => true
  | f :: rest =>
      (isIdentityField f || !(rest.any (fun g => exprMentionsVar f.name g.val))) &&
      fieldsNoShadowing rest

/-- Normative soundness gate mirroring `warn_is_redundant_block_return` (`warn_block_return.zed`)
    and `can_rewrite_redundant_return_block` (`block_lint.zed`). -/
def canRewriteRedundantReturnBlock (mode : SyntaxMode) (blk : EvalBlock) : Bool :=
  match blk.tailRec with
  | none => false
  | some fs =>
      mode == .dotAssign &&
      !fs.isEmpty &&
      blk.stmts.length > 0 &&
      !(blk.stmts.any stmtExposesDotField) &&
      fieldsDistinct fs &&
      fieldsNoShadowing fs &&
      !(fs.any (fun f => exprHasUnguardedCtrl f.val))

/-- Behavior-preserving rewrite turning trailing `{ f1: e1, ..., fk: ek }` into
    Form-2 dot-exposed statements `.f1 = e1; ... .fk = ek;`. -/
def rewriteRedundantReturnBlock (blk : EvalBlock) : EvalBlock :=
  match blk.tailRec with
  | none => blk
  | some fs =>
      { stmts := blk.stmts ++ fs.map (fun f => BStmt.dotSet f.name f.val)
        tailRec := none }

/-- Lexical variable environment. -/
abbrev Env := List (String × Nat)

/-- Looks up variable `x` in `env`. -/
def envLookup (env : Env) (x : String) : Option Nat :=
  match env with
  | [] => none
  | (k, v) :: rest => if k == x then some v else envLookup rest x

/-- Shadowing environment update (`x ↦ v`). -/
def envSet (env : Env) (x : String) (v : Nat) : Env :=
  (x, v) :: env

/-- Evaluation outcome of an expression: normal value `inl v`, early return `inr v`, or unbound error `none`. -/
def evalExpr (env : Env) : BExpr → Option (Sum Nat Nat)
  | .lit n => some (.inl n)
  | .var x => (envLookup env x).map Sum.inl
  | .add a b =>
      match evalExpr env a with
      | some (.inl va) =>
          match evalExpr env b with
          | some (.inl vb) => some (.inl (va + vb))
          | some (.inr r) => some (.inr r)
          | none => none
      | some (.inr r) => some (.inr r)
      | none => none
  | .earlyRet e =>
      match evalExpr env e with
      | some (.inl v) => some (.inr v)
      | some (.inr r) => some (.inr r)
      | none => none

/-- Result of evaluating a block: exposed record fields, early return value, or unbound error. -/
inductive BlockEvalResult where
  | okFields (fields : List (String × Nat))
  | earlyReturn (v : Nat)
  | err
  deriving DecidableEq, Repr

/-- Evaluates a trailing anonymous record literal `{ f1: e1, ..., fk: ek }` in a single fixed `env`
    (record literal fields do NOT bind into later field expressions). -/
def evalRecFields (env : Env) : List RecField → Option (Sum (List (String × Nat)) Nat)
  | [] => some (.inl [])
  | f :: rest =>
      match evalExpr env f.val with
      | some (.inl v) =>
          match evalRecFields env rest with
          | some (.inl vs) => some (.inl ((f.name, v) :: vs))
          | some (.inr r) => some (.inr r)
          | none => none
      | some (.inr r) => some (.inr r)
      | none => none

/-- Evaluates a sequence of block statements, threading lexical `env` and accumulating
    Form-2 dot-exposed fields `acc` (in order). -/
def evalStmts (env : Env) (acc : List (String × Nat)) :
    List BStmt → Option (Sum (Env × List (String × Nat)) Nat)
  | [] => some (.inl (env, acc))
  | .bind x e :: rest =>
      match evalExpr env e with
      | some (.inl v) => evalStmts (envSet env x v) acc rest
      | some (.inr r) => some (.inr r)
      | none => none
  | .dotSet f e :: rest =>
      match evalExpr env e with
      | some (.inl v) => evalStmts (envSet env f v) (acc ++ [(f, v)]) rest
      | some (.inr r) => some (.inr r)
      | none => none

/-- Big-step evaluator for a block. -/
def evalBlock (env : Env) (blk : EvalBlock) : BlockEvalResult :=
  match evalStmts env [] blk.stmts with
  | none => .err
  | some (.inr r) => .earlyReturn r
  | some (.inl (env', exposed)) =>
      match blk.tailRec with
      | none => .okFields exposed
      | some fs =>
          match evalRecFields env' fs with
          | none => .err
          | some (.inr r) => .earlyReturn r
          | some (.inl recVals) => .okFields recVals

/-- Lemma 21: Setting an unmentioned variable `x` does not change `evalExpr`. -/
theorem evalExpr_envSet_irrelevant (env : Env) (x : String) (v : Nat) (e : BExpr)
    (hnot : exprMentionsVar x e = false) :
    evalExpr (envSet env x v) e = evalExpr env e := by
  induction e with
  | lit n => rfl
  | var y =>
    simp only [exprMentionsVar] at hnot
    have hxy : (x == y) = false := by
      cases h : (x == y)
      · rfl
      · have heq : x = y := beq_iff_eq.mp h
        subst heq
        simp at hnot
    simp [evalExpr, envSet, envLookup, hxy]
  | add a b iha ihb =>
    simp only [exprMentionsVar, Bool.or_eq_false_iff] at hnot
    simp [evalExpr, iha hnot.1, ihb hnot.2]
  | earlyRet e ih =>
    simp only [exprMentionsVar] at hnot
    simp [evalExpr, ih hnot]

/-- Lemma 22: Setting `x` to its already-bound value in `env` does not change `evalExpr`
    (justifies the `isIdentityField` exception for `x: x` / `x:` punning). -/
theorem evalExpr_envSet_same_val (env : Env) (x : String) (v : Nat) (e : BExpr)
    (hlook : envLookup env x = some v) :
    evalExpr (envSet env x v) e = evalExpr env e := by
  induction e with
  | lit n => rfl
  | var y =>
    simp only [evalExpr, envSet, envLookup]
    by_cases hxy : (x == y) = true
    · have heq : x = y := beq_iff_eq.mp hxy
      subst heq
      simp [hlook]
    · simp [hxy]
  | add a b iha ihb =>
    simp [evalExpr, iha, ihb]
  | earlyRet e ih =>
    simp [evalExpr, ih]

/-- Lemma 23: Evaluating a list of statements with no `dotSet` leaves the exposed accumulator empty. -/
theorem evalStmts_no_dot_preserves_acc (env : Env) (acc : List (String × Nat)) (ss : List BStmt)
    (hnodot : ss.any stmtExposesDotField = false)
    (env' : Env) (acc' : List (String × Nat))
    (heval : evalStmts env acc ss = some (.inl (env', acc'))) :
    acc' = acc := by
  induction ss generalizing env acc with
  | nil =>
    simp [evalStmts] at heval
    exact heval.2.symm
  | cons s rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at hnodot
    cases s with
    | dotSet f e =>
      simp [stmtExposesDotField] at hnodot
    | bind x e =>
      simp only [evalStmts] at heval
      cases hval : evalExpr env e with
      | none => simp [hval] at heval
      | some res =>
        cases res with
        | inr r => simp [hval] at heval
        | inl v =>
          simp [hval] at heval
          exact ih (envSet env x v) acc hnodot.2 heval

/-- Lemma 24: `evalStmts` distributes cleanly over list concatenation `s1 ++ s2`. -/
theorem evalStmts_append (env : Env) (acc : List (String × Nat)) (s1 s2 : List BStmt) :
    evalStmts env acc (s1 ++ s2) =
      match evalStmts env acc s1 with
      | none => none
      | some (.inr r) => some (.inr r)
      | some (.inl (env', acc')) => evalStmts env' acc' s2 := by
  induction s1 generalizing env acc with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | bind x e =>
      simp only [List.cons_append, evalStmts]
      cases evalExpr env e with
      | none => rfl
      | some res =>
        cases res with
        | inr r => rfl
        | inl v => exact ih (envSet env x v) acc
    | dotSet f e =>
      simp only [List.cons_append, evalStmts]
      cases evalExpr env e with
      | none => rfl
      | some res =>
        cases res with
        | inr r => rfl
        | inl v => exact ih (envSet env f v) (acc ++ [(f, v)])

/-- Lemma 25: Under `fieldsNoShadowing`, evaluating `fs` as sequential Form-2 `.f = e;` statements
    produces the exact same result as simultaneous record-literal evaluation `evalRecFields`. -/
theorem evalDotStmts_eq_evalRecFields (env : Env) (acc : List (String × Nat)) (fs : List RecField)
    (hnoshad : fieldsNoShadowing fs = true) :
    (match evalStmts env acc (fs.map (fun f => BStmt.dotSet f.name f.val)) with
     | none => BlockEvalResult.err
     | some (.inr r) => BlockEvalResult.earlyReturn r
     | some (.inl (_, exposed)) => BlockEvalResult.okFields exposed) =
    (match evalRecFields env fs with
     | none => BlockEvalResult.err
     | some (.inr r) => BlockEvalResult.earlyReturn r
     | some (.inl vs) => BlockEvalResult.okFields (acc ++ vs)) := by
  induction fs generalizing env acc with
  | nil =>
    simp [evalStmts, evalRecFields]
  | cons f rest ih =>
    simp only [fieldsNoShadowing, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hnoshad
    rcases hnoshad with ⟨hf_ok, hrest_ok⟩
    simp only [List.map_cons, evalStmts, evalRecFields]
    cases hfv : evalExpr env f.val with
    | none => rfl
    | some res =>
      cases res with
      | inr r => rfl
      | inl v =>
        have hrec_eq : evalRecFields (envSet env f.name v) rest = evalRecFields env rest := by
          have hstep : ∀ (gs : List RecField),
              (isIdentityField f = true ∨ gs.any (fun g => exprMentionsVar f.name g.val) = false) →
              evalRecFields (envSet env f.name v) gs = evalRecFields env gs := by
            intro gs hgs
            induction gs with
            | nil => rfl
            | cons g gs' ihg =>
              have hg_eval : evalExpr (envSet env f.name v) g.val = evalExpr env g.val := by
                cases hgs with
                | inl hid =>
                  simp only [isIdentityField, beq_iff_eq] at hid
                  rw [hid] at hfv
                  simp only [evalExpr] at hfv
                  cases hlk : envLookup env f.name with
                  | none => simp [hlk] at hfv
                  | some v0 =>
                    simp [hlk] at hfv
                    subst hfv
                    exact evalExpr_envSet_same_val env f.name v0 g.val hlk
                | inr hnot =>
                  simp only [List.any_cons, Bool.or_eq_false_iff] at hnot
                  exact evalExpr_envSet_irrelevant env f.name v g.val hnot.1
              have hrest_gs : isIdentityField f = true ∨
                  gs'.any (fun g => exprMentionsVar f.name g.val) = false := by
                cases hgs with
                | inl hid => exact Or.inl hid
                | inr hnot =>
                  simp only [List.any_cons, Bool.or_eq_false_iff] at hnot
                  exact Or.inr hnot.2
              simp only [evalRecFields, hg_eval, ihg hrest_gs]
          exact hstep rest hf_ok
        have ih' := ih (envSet env f.name v) (acc ++ [(f.name, v)]) hrest_ok
        rw [ih', hrec_eq]
        cases evalRecFields env rest with
        | none => rfl
        | some r2 =>
          cases r2 with
          | inr r => rfl
          | inl vs => simp [List.append_assoc]

/-- Theorem 26 (Crown Jewel: `W_REDUNDANT_BLOCK_RETURN` Rewrite Preserves Operational Semantics):
    Whenever `canRewriteRedundantReturnBlock .dotAssign blk = true`, rewriting the trailing
    anonymous record literal `{ f1: e1, ..., fk: ek }` to Form-2 dot-exposed statements
    `.f1 = e1; ... .fk = ek;` preserves the EXACT `evalBlock` result for EVERY initial environment `env`. -/
theorem rewrite_redundant_return_preserves_semantics (env : Env) (blk : EvalBlock)
    (hgate : canRewriteRedundantReturnBlock .dotAssign blk = true) :
    evalBlock env (rewriteRedundantReturnBlock blk) = evalBlock env blk := by
  cases blk with
  | mk ss tail =>
    cases tail with
    | none => simp [canRewriteRedundantReturnBlock] at hgate
    | some fs =>
      simp only [canRewriteRedundantReturnBlock, beq_self_eq_true, Bool.true_and,
        Bool.and_eq_true, Bool.not_eq_true'] at hgate
      rcases hgate with ⟨⟨⟨⟨⟨_, _⟩, hnodot⟩, _⟩, hnoshad⟩, _⟩
      simp only [rewriteRedundantReturnBlock, evalBlock]
      rw [evalStmts_append]
      cases hss : evalStmts env [] ss with
      | none => rfl
      | some res =>
        cases res with
        | inr r => rfl
        | inl p =>
          rcases p with ⟨env', exposed⟩
          have hexp : exposed = [] := evalStmts_no_dot_preserves_acc env [] ss hnodot env' exposed hss
          subst hexp
          simpa using evalDotStmts_eq_evalRecFields env' [] fs hnoshad

/-- Theorem 27 (Rewrite Fixpoint / Warning Elimination):
    After applying `rewriteRedundantReturnBlock`, the warning gate `canRewriteRedundantReturnBlock`
    strictly becomes `false` (idempotence / no duplicate warning). -/
theorem rewrite_eliminates_warning (mode : SyntaxMode) (blk : EvalBlock) :
    canRewriteRedundantReturnBlock mode (rewriteRedundantReturnBlock blk) = false := by
  cases blk with
  | mk ss tail =>
    cases tail <;> rfl

/-- Theorem 28 (Single-Expression Blocks Never Warn):
    A block with `stmts = []` (e.g. a bare record literal `{ a: 1 }`) NEVER triggers
    `W_REDUNDANT_BLOCK_RETURN`. -/
theorem single_expr_block_never_warns (mode : SyntaxMode) (tail : Option (List RecField)) :
    canRewriteRedundantReturnBlock mode { stmts := [], tailRec := tail } = false := by
  cases tail <;> simp [canRewriteRedundantReturnBlock]

/-- Theorem 29 (Unguarded Control Flow Expression Never Returns When Gate Passes):
    If `exprHasUnguardedCtrl e = false`, evaluating `e` never produces an early return. -/
theorem evalExpr_no_ctrl_never_returns (env : Env) (e : BExpr) (r : Nat)
    (hno : exprHasUnguardedCtrl e = false) :
    evalExpr env e ≠ some (.inr r) := by
  induction e generalizing r with
  | lit n => simp [evalExpr]
  | var x =>
    simp only [evalExpr]
    cases envLookup env x <;> simp
  | add a b iha ihb =>
    simp only [exprHasUnguardedCtrl, Bool.or_eq_false_iff] at hno
    simp only [evalExpr]
    cases ha : evalExpr env a with
    | none => simp
    | some ra =>
      cases ra with
      | inr r' => exact absurd ha (iha r' hno.1)
      | inl va =>
        cases hb : evalExpr env b with
        | none => simp
        | some rb =>
          cases rb with
          | inr r' => exact absurd hb (ihb r' hno.2)
          | inl vb => simp
  | earlyRet e =>
    simp [exprHasUnguardedCtrl] at hno

/-! === PART 5: SYMMETRIC `if`-BRANCH FORM-2 SHAPE COMPATIBILITY === -/

/-- Tree of `if` / `else if` / `else` arms terminating in leaf blocks. -/
inductive IfBranchTree where
  | leaf (blk : EvalBlock)
  | oneArm (thenArm : IfBranchTree)
  | twoArm (thenArm : IfBranchTree) (elseArm : IfBranchTree)
  deriving DecidableEq, Repr

/-- Collects exposed dot-field names from statements (in declaration order). -/
def stmtExposedNames : List BStmt → List String
  | [] => []
  | .bind _ _ :: rest => stmtExposedNames rest
  | .dotSet f _ :: rest => f :: stmtExposedNames rest

/-- Computes the Form-2 exposed field shape of a block, mirroring `block_form2_shape`
    in `zed/selfhost/syntax/warn_block_return.zed`. -/
def blockForm2Shape (blk : EvalBlock) : Option (List String) :=
  match blk.tailRec with
  | none =>
      let fs := stmtExposedNames blk.stmts
      if fs.isEmpty then none else some fs
  | some fs =>
      if canRewriteRedundantReturnBlock .dotAssign blk then
        some (fs.map RecField.name)
      else
        none

/-- Computes the common Form-2 shape across all leaf branches of an `if` tree,
    returning `none` for one-armed `if` or mismatched branch shapes (preventing
    `E_BRANCH_SHAPE_MISMATCH`). -/
def ifTreeCommonShape : IfBranchTree → Option (List String)
  | .leaf blk => blockForm2Shape blk
  | .oneArm _ => none
  | .twoArm t e =>
      match ifTreeCommonShape t, ifTreeCommonShape e with
      | some st, some se => if st == se then some st else none
      | _, _ => none

/-- Predicate asserting all leaf branches of `t` share one identical Form-2 shape. -/
def ifTreeForm2Compatible (t : IfBranchTree) : Bool :=
  (ifTreeCommonShape t).isSome

/-- Rewrites every eligible leaf block in an `if` tree. -/
def rewriteIfTree : IfBranchTree → IfBranchTree
  | .leaf blk =>
      if canRewriteRedundantReturnBlock .dotAssign blk then
        .leaf (rewriteRedundantReturnBlock blk)
      else
        .leaf blk
  | .oneArm t => .oneArm (rewriteIfTree t)
  | .twoArm t e => .twoArm (rewriteIfTree t) (rewriteIfTree e)

/-- Lemma 30: Helper showing `stmtExposedNames` distributes over `++` and extracts mapped `dotSet` names. -/
theorem stmtExposedNames_append (s1 s2 : List BStmt) :
    stmtExposedNames (s1 ++ s2) = stmtExposedNames s1 ++ stmtExposedNames s2 := by
  induction s1 with
  | nil => rfl
  | cons s rest ih =>
    cases s <;> simp [stmtExposedNames, ih]

theorem stmtExposedNames_of_no_dot (ss : List BStmt)
    (hnodot : ss.any stmtExposesDotField = false) :
    stmtExposedNames ss = [] := by
  induction ss with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at hnodot
    cases s with
    | dotSet _ _ => simp [stmtExposesDotField] at hnodot
    | bind _ _ => exact ih hnodot.2

theorem stmtExposedNames_map_dotSet (fs : List RecField) :
    stmtExposedNames (fs.map (fun f => BStmt.dotSet f.name f.val)) = fs.map RecField.name := by
  induction fs with
  | nil => rfl
  | cons f rest ih => simp [stmtExposedNames, ih]

/-- Theorem 31 (One-Armed `if` Suppresses `W_REDUNDANT_BLOCK_RETURN`):
    Any one-armed `if` (`oneArm`) is strictly Form-2 incompatible, preventing
    `E_BRANCH_SHAPE_MISMATCH`. -/
theorem one_armed_if_suppresses_warning (t : IfBranchTree) :
    ifTreeForm2Compatible (.oneArm t) = false := rfl

/-- Theorem 32 (Asymmetric `if`/`else` Suppresses `W_REDUNDANT_BLOCK_RETURN`):
    If the `then` and `else` arms have distinct Form-2 shapes `s1 ≠ s2`, the tree is
    Form-2 incompatible. -/
theorem asymmetric_if_suppresses_warning (t e : IfBranchTree) (s1 s2 : List String)
    (ht : ifTreeCommonShape t = some s1) (he : ifTreeCommonShape e = some s2)
    (hne : s1 ≠ s2) :
    ifTreeForm2Compatible (.twoArm t e) = false := by
  have hbeq : (s1 == s2) = false := beq_false_of_ne hne
  simp [ifTreeForm2Compatible, ifTreeCommonShape, ht, he, hbeq]

/-- Theorem 33 (Symmetric `if`-Tree Rewrite Preserves Exact Form-2 Shape):
    Rewriting all eligible leaf blocks in an `if` tree preserves `ifTreeCommonShape` identically,
    guaranteeing zero `E_BRANCH_SHAPE_MISMATCH` regressions. -/
theorem rewriteIfTree_preserves_shape (t : IfBranchTree) :
    ifTreeCommonShape (rewriteIfTree t) = ifTreeCommonShape t := by
  induction t with
  | leaf blk =>
    simp only [rewriteIfTree]
    by_cases hgate : canRewriteRedundantReturnBlock .dotAssign blk = true
    · simp only [hgate, ite_true, ifTreeCommonShape]
      cases blk with
      | mk ss tail =>
        cases tail with
        | none => simp [canRewriteRedundantReturnBlock] at hgate
        | some fs =>
          have hgate_orig := hgate
          simp only [canRewriteRedundantReturnBlock, beq_self_eq_true, Bool.true_and,
            Bool.and_eq_true, Bool.not_eq_true'] at hgate
          rcases hgate with ⟨⟨⟨⟨⟨hne_empty, _⟩, hnodot⟩, _⟩, _⟩, _⟩
          have hfs_ne : (fs.map RecField.name).isEmpty = false := by
            cases fs with
            | nil => simp at hne_empty
            | cons _ _ => rfl
          simp only [rewriteRedundantReturnBlock, blockForm2Shape, stmtExposedNames_append,
            stmtExposedNames_of_no_dot ss hnodot, List.nil_append, stmtExposedNames_map_dotSet,
            hfs_ne, Bool.false_eq_true, ite_false]
          simp [hgate_orig]
    · simp [hgate]
  | oneArm t _ => rfl
  | twoArm t e iht ihe =>
    simp only [rewriteIfTree, ifTreeCommonShape, iht, ihe]

/-! === PART 6: CONCRETE NEGATIVE-CONTROL REFUTATION THEOREMS (`¬ ...`) === -/

/-- Buggy parser #1: mistakenly omits `;` requirement on `boundCtrl` (`x = if { ... }`). -/
def buggyParseAllowOptSemiOnBound : List StmtTok → ParseResult
  | .boundCtrl lhs cf id :: next :: rest =>
      consItem (.bindCtrl lhs cf id) none (parseBlockSeq (next :: rest))
  | ts => parseBlockSeq ts

/-- Negative Control 1 (Refutation of Optional `;` on Bound `if`):
    `buggyParseAllowOptSemiOnBound` fails to emit `E_SYN_MISSING_SEMI` on
    `x = if c { 1 } else { 2 } y = 3;`, whereas `parseBlockSeq` strictly requires it. -/
theorem neg_ctrl_buggy_opt_semi_on_bound_refuted :
    ¬ (∀ ts, buggyParseAllowOptSemiOnBound ts = parseBlockSeq ts) := by
  intro h
  have h1 := h [.boundCtrl "x" .ifBlock 1, .simpleStmt 2, .semi]
  simp [buggyParseAllowOptSemiOnBound, parseBlockSeq, consItem] at h1

/-- Buggy parser #2: ignores expression continuation tokens after non-bound `if`/`for`. -/
def buggyParseIgnoreContinuation : List StmtTok → ParseResult
  | .ctrl cf id :: .contOp op rhs :: rest =>
      consItem (.ctrlStmt cf id) none (parseBlockSeq (.contOp op rhs :: rest))
  | ts => parseBlockSeq ts

/-- Negative Control 2 (Refutation of Ignoring Continuation Tokens):
    `buggyParseIgnoreContinuation` erroneously splits `if c { a } else { b } + 1` into a
    standalone `ctrlStmt` plus a stray continuation error instead of `continuedCtrl`. -/
theorem neg_ctrl_buggy_ignore_continuation_refuted :
    ¬ (∀ ts, buggyParseIgnoreContinuation ts = parseBlockSeq ts) := by
  intro h
  have h1 := h [.ctrl .ifBlock 1, .contOp 10 20]
  simp [buggyParseIgnoreContinuation, parseBlockSeq, consItem] at h1

/-- Buggy parser #3: silently drops stray `.semi` instead of emitting `E_SYN_EMPTY_STMT`. -/
def buggyParseAllowEmptyStmt : List StmtTok → ParseResult
  | .semi :: rest => parseBlockSeq rest
  | ts => parseBlockSeq ts

/-- Negative Control 3 (Refutation of Allowing Empty `;` Statements):
    `buggyParseAllowEmptyStmt` silently accepts a leading stray `;` with zero diagnostics,
    violating strict `E_SYN_EMPTY_STMT` rejection. -/
theorem neg_ctrl_buggy_allow_empty_stmt_refuted :
    ¬ (∀ ts, countDiag .E_SYN_EMPTY_STMT (buggyParseAllowEmptyStmt ts).diags =
             countDiag .E_SYN_EMPTY_STMT (parseBlockSeq ts).diags) := by
  intro h
  have h1 := h [.semi]
  simp [buggyParseAllowEmptyStmt, parseBlockSeq, countDiag] at h1

/-- Negative Control 4 (Refutation of Omitting `fieldsNoShadowing` in `W_REDUNDANT_BLOCK_RETURN`):
    Rewriting `{ a: 10, b: a + 1 }` in environment `[("a", 1)]` changes `b` from `2` to `11`,
    proving `fieldsNoShadowing` is strictly necessary for semantics preservation! -/
theorem neg_ctrl_shadowing_breaks_rewrite_semantics :
    ¬ (∀ (env : Env) (blk : EvalBlock),
        evalBlock env (rewriteRedundantReturnBlock blk) = evalBlock env blk) := by
  intro h
  let env : Env := [("a", 1)]
  let blk : EvalBlock :=
    { stmts := [.bind "tmp" (.lit 0)]
      tailRec := some [{ name := "a", val := .lit 10 }, { name := "b", val := .add (.var "a") (.lit 1) }] }
  have h1 := h env blk
  exact absurd h1 (by decide)

/-- Negative Control 5 (Refutation of Omitting No-Prior-Dot-Field Check):
    Rewriting a block that already has `.x = 1;` before trailing `{ y: 2 }` changes the
    block's evaluated result from `[("y", 2)]` to `[("x", 1), ("y", 2)]`. -/
theorem neg_ctrl_prior_dot_field_breaks_rewrite_semantics :
    ¬ (∀ (env : Env) (blk : EvalBlock),
        (match blk.tailRec with | none => false | some fs => fieldsNoShadowing fs) = true →
        evalBlock env (rewriteRedundantReturnBlock blk) = evalBlock env blk) := by
  intro h
  let blk : EvalBlock :=
    { stmts := [.dotSet "x" (.lit 1)]
      tailRec := some [{ name := "y", val := .lit 2 }] }
  have h1 := h [] blk rfl
  exact absurd h1 (by decide)

/-- Negative Control 6 (Refutation of Allowing Unguarded Control Flow in Gate):
    A trailing record containing `return 99` is strictly rejected by `canRewriteRedundantReturnBlock`. -/
theorem neg_ctrl_unguarded_return_rejected_by_gate :
    ¬ (canRewriteRedundantReturnBlock .dotAssign
        { stmts := [.bind "x" (.lit 1)]
          tailRec := some [{ name := "a", val := .earlyRet (.lit 99) }] } = true) := by
  decide

/-- Negative Control 7 (Refutation of Asymmetric `if`-Branch Warning):
    An `if`/`else` whose branches expose `{ a: 1 }` vs `{ b: 2 }` is strictly incompatible
    for Form-2 rewriting (`¬ ifTreeForm2Compatible`). -/
theorem neg_ctrl_asymmetric_if_branches_refuted :
    ¬ (ifTreeForm2Compatible
        (.twoArm
          (.leaf { stmts := [.bind "t" (.lit 1)], tailRec := some [{ name := "a", val := .lit 1 }] })
          (.leaf { stmts := [.bind "t" (.lit 2)], tailRec := some [{ name := "b", val := .lit 2 }] }))
        = true) := by
  decide

/-! === PART 7: EXECUTABLE `rfl`/`decide` WITNESSES === -/

/-- Witness 1: Non-bound braced `if` with and without `;` before a statement produce identical AST & diags. -/
theorem witness_opt_semi_if_equiv :
    parseBlockSeq [.ctrl .ifBlock 1, .semi, .simpleStmt 2, .semi] =
    parseBlockSeq [.ctrl .ifBlock 1, .simpleStmt 2, .semi] := by
  rfl

/-- Witness 2: Non-bound braced `for` without `;` before `.x = 1;` parses cleanly with zero diagnostics. -/
theorem witness_opt_semi_for_before_dot_decl :
    parseBlockSeq [.ctrl .forBlock 1, .dotDecl "x" 2, .semi] =
    { items := [.ctrlStmt .forBlock 1, .dotBind "x" 2], diags := [] } := by
  rfl

/-- Witness 3: Non-bound braced `if` followed by `+ 1` parses as one `continuedCtrl` expression. -/
theorem witness_opt_semi_if_continuation :
    parseBlockSeq [.ctrl .ifBlock 1, .contOp 42 7, .semi] =
    { items := [.continuedCtrl .ifBlock 1 42 7], diags := [] } := by
  rfl

/-- Witness 4: Bound `x = if { ... }` without `;` before next statement emits `E_SYN_MISSING_SEMI`. -/
theorem witness_bound_if_missing_semi :
    (parseBlockSeq [.boundCtrl "x" .ifBlock 1, .simpleStmt 2, .semi]).diags =
    [.E_SYN_MISSING_SEMI] := by
  rfl

/-- Witness 5: Double `;;` after non-bound `if` emits `E_SYN_EMPTY_STMT`. -/
theorem witness_double_semi_empty_stmt :
    (parseBlockSeq [.ctrl .ifBlock 1, .semi, .semi, .simpleStmt 2, .semi]).diags =
    [.E_SYN_EMPTY_STMT] := by
  rfl

/-- Witness 6: `repairEmptyStmts` removes stray `;` and produces zero diagnostics with identical AST. -/
theorem witness_repair_empty_stmts :
    parseBlockSeq (repairEmptyStmts [.semi, .ctrl .ifBlock 1, .semi, .semi, .simpleStmt 2, .semi]) =
    { items := [.ctrlStmt .ifBlock 1, .simple 2], diags := [] } := by
  rfl

/-- Witness 7: Multi-statement block with non-shadowing trailing record `{ a: x + 1, b: y + 2 }`
    triggers `W_REDUNDANT_BLOCK_RETURN` and evaluates identically after rewrite. -/
theorem witness_redundant_return_rewrite_equiv :
    let blk : EvalBlock :=
      { stmts := [.bind "x" (.lit 3), .bind "y" (.lit 4)]
        tailRec := some [{ name := "a", val := .add (.var "x") (.lit 1) },
                         { name := "b", val := .add (.var "y") (.lit 2) }] }
    canRewriteRedundantReturnBlock .dotAssign blk = true ∧
    evalBlock [] (rewriteRedundantReturnBlock blk) = evalBlock [] blk ∧
    evalBlock [] blk = .okFields [("a", 4), ("b", 6)] := by
  decide

/-- Witness 8: Identity field punning `{ a: a, b: a + 1 }` is permitted by the gate and
    evaluates identically after rewrite. -/
theorem witness_identity_field_punning_sound :
    let blk : EvalBlock :=
      { stmts := [.bind "a" (.lit 5)]
        tailRec := some [{ name := "a", val := .var "a" },
                         { name := "b", val := .add (.var "a") (.lit 1) }] }
    canRewriteRedundantReturnBlock .dotAssign blk = true ∧
    evalBlock [] (rewriteRedundantReturnBlock blk) = evalBlock [] blk ∧
    evalBlock [] blk = .okFields [("a", 5), ("b", 6)] := by
  decide

/-- Witness 9: Symmetric `if`/`else` tree with matching `{ a: 1, b: 2 }` shapes is Form-2 compatible
    and preserves shape `["a", "b"]` under `rewriteIfTree`. -/
theorem witness_symmetric_if_tree_compatible :
    let t : IfBranchTree :=
      .twoArm
        (.leaf { stmts := [.bind "k" (.lit 1)],
                 tailRec := some [{ name := "a", val := .lit 1 }, { name := "b", val := .lit 2 }] })
        (.leaf { stmts := [.dotSet "a" (.lit 3), .dotSet "b" (.lit 4)], tailRec := none })
    ifTreeCommonShape t = some ["a", "b"] ∧
    ifTreeCommonShape (rewriteIfTree t) = some ["a", "b"] := by
  decide

/-! === PART 8: MASTER SOUNDNESS THEOREM & ZERO-TRUST AXIOM AUDIT === -/

/-- Master Soundness Theorem for Wave 89 (`w89_lean_01_post_blitz_semi`):
    Combines all three post-blitz grammar and lint soundness pillars:
      (1) Unambiguous optional-semicolon grammar for non-bound braced `if`/`for`
          (equivalence with/without `;`, continuation preservation, mandatory `;` on bound forms,
          and canonical render-parse roundtrip injectivity);
      (2) Strict rejection of empty `;` statements (`E_SYN_EMPTY_STMT`) and sound
          AST-preserving `FormatOnly` deletion repair (`repairEmptyStmts`);
      (3) Normative `W_REDUNDANT_BLOCK_RETURN` soundness gate preserving exact big-step
          evaluation semantics, eliminating the warning on rewrite, and preserving symmetric
          `if`-branch Form-2 shapes while suppressing one-armed/asymmetric `if` trees. -/
theorem post_blitz_optional_semicolon_master_soundness :
    (∀ (cf : CtrlForm) (id : Nat) (next : StmtTok) (rest : List StmtTok),
        isOptSemiCtrlExpr cf = true → isStmtHeadTok next = true →
        parseBlockSeq (.ctrl cf id :: .semi :: next :: rest) =
        parseBlockSeq (.ctrl cf id :: next :: rest)) ∧
    (∀ (lhs : String) (cf : CtrlForm) (id : Nat) (next : StmtTok) (rest : List StmtTok),
        isStmtHeadTok next = true →
        (parseBlockSeq (.boundCtrl lhs cf id :: next :: rest)).diags =
        .E_SYN_MISSING_SEMI :: (parseBlockSeq (next :: rest)).diags) ∧
    (∀ (items : List ParsedItem),
        isCanonicalItems items = true →
        parseBlockSeq (renderCanonical items) = { items := items, diags := [] }) ∧
    (∀ (ts : List StmtTok),
        (parseBlockSeq (repairEmptyStmts ts)).items = (parseBlockSeq ts).items ∧
        countDiag .E_SYN_EMPTY_STMT (parseBlockSeq (repairEmptyStmts ts)).diags = 0) ∧
    (∀ (env : Env) (blk : EvalBlock),
        canRewriteRedundantReturnBlock .dotAssign blk = true →
        evalBlock env (rewriteRedundantReturnBlock blk) = evalBlock env blk ∧
        canRewriteRedundantReturnBlock .dotAssign (rewriteRedundantReturnBlock blk) = false) ∧
    (∀ (t : IfBranchTree),
        ifTreeCommonShape (rewriteIfTree t) = ifTreeCommonShape t ∧
        ifTreeForm2Compatible (.oneArm t) = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact optSemi_ctrl_with_and_without_semi_equiv
  · exact bound_ctrl_requires_semi_before_stmt
  · exact renderCanonical_parse_roundtrip
  · exact repairEmptyStmts_preserves_ast_and_clears_empty
  · intro env blk hgate
    exact ⟨rewrite_redundant_return_preserves_semantics env blk hgate,
           rewrite_eliminates_warning .dotAssign blk⟩
  · intro t
    exact ⟨rewriteIfTree_preserves_shape t, one_armed_if_suppresses_warning t⟩

end ZedVerify.PostBlitzOptionalSemicolonGrammarSound

#print axioms ZedVerify.PostBlitzOptionalSemicolonGrammarSound.post_blitz_optional_semicolon_master_soundness
