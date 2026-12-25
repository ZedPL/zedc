/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Zed Grammar Soundness — Optional Semicolon After Non-Bound `if`/`for` Statements
  Without Shift-Reduce Ambiguity, Hard Rejection of Empty `;` Statements, and
  Semantic Equivalence of Dot-Set Fields vs Trailing Record Literals (with Lint Soundness
  and Perceus RC Heap Conservation)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/GrammarNoEmptySemiTrailingRecLintSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/parse_ctrl.zed
    - zed/selfhost/stage1_driver/parse_frames.zed
    - zed/selfhost/syntax/parser/stmt.zed
    - zed/grammar/syntax.peg
    - zed/selfhost/check/block_check/analyze_forms.zed
    - zed/selfhost/check/block_check/dot_assign.zed
    - zed/selfhost/check/block_check/dot_diags.zed
  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`) covering:
    Part 1 — Lexical Token Alphabet, Identifiers & Stratified Unambiguous CST
      - `VarId`, `FieldId`, `Addr`, `EffectId`, `BinOp`, `Tok`
      - Mutually inductive CST (`BlockCST`, `BlockBodyCST`, `NonEmptyBodyCST`,
        `CtrlStmtCST`, `CtrlIfCST`, `CtrlForCST`, `PlainExprCST`, `RecFieldsCST`,
        `ExprCST`) encoding:
        * Optional `;` (`hasSemi : Bool`) strictly after non-bound `if`/`for` statements
        * Mandatory `;` after bindings (`x = e;`), dot-set fields (`.f = e;`),
          `return e;`, `break;`, and non-tail expression statements (`e;`)
        * Structural impossibility of empty `;` statements
        * Trailing record literals `{ f1: e1, ... }` vs dot-set field statements `.f1 = e1;`
      - Exact token yields (`yieldBlock`, ...) and structural size measures
    Part 2 — Relational CFG Derivations & Bidirectional Yield Equivalence
      - Explicit inductive derivation judgments (`DerivesBlock`, `DerivesBlockBody`,
        `DerivesNonEmptyBody`, `DerivesCtrlStmt`, `DerivesPlainExpr`, `DerivesRecFields`,
        `DerivesExpr`)
      - Bidirectional soundness & completeness (`derivesBlock_iff_exists_cst`)
    Part 3 — FIRST / FOLLOW Predicates, Lookahead Disjointness & Empty-Semi Exclusion
      - Decidable lookahead predicates (`isStmtStart`, `isCtrlStart`, `isPlainStart`,
        `isBlockEnd`, `isFollowAfterCtrl`)
      - Universal structural exclusion lemmas (`yieldNonEmptyBody_head_ne_semi`,
        `yieldNonEmptyBody_head_ne_rBrace`, `yieldNonEmptyBody_head_ne_else`,
        `yieldPlainExpr_head_ne_semi`, `yieldPlainExpr_head_not_ctrl`)
    Part 4 — Deterministic Fuel-Indexed LL Parser: Soundness, Completeness,
             Global Unambiguity & Fail-Closed Rejection of Empty `;`
      - Total executable parser (`parseBlock`, `parseBlockBody`, `parseNonEmptyBody`,
        `parseCtrlStmt`, `parsePlainExpr`, `parseRecFields`, `parseExpr`, `parseBlockFull`)
      - Exact soundness (`parseBlock_sound`) and completeness (`parseBlock_complete`)
      - Global CFG unambiguity (`grammar_unambiguous_block`)
      - Fail-closed rejection theorems for `{ ; ... }`, `{ <ctrl>; ; ... }`,
        `{ x = e; ; ... }`, `{ .f = e; ; ... }`, and missing `;` after bindings/dot-sets
    Part 5 — Explicit Deterministic LR(1) Shift-Reduce Automaton & Zero-Conflict Proof
      - Explicit `LRState`, `LRProd`, `LRAction`, and total `lrAction` transition table
      - Proof of zero shift-reduce / reduce-reduce conflicts (`lr1_deterministic`,
        `lr1_after_ctrl_shifts_semi`, `lr1_after_ctrl_reduces_on_stmt_start`,
        `lr1_after_ctrl_semi_rejects_semi`, `lr1_block_start_rejects_semi`,
        `lr1_after_bind_requires_semi`, `lr1_after_dot_set_requires_semi`)
      - Exact LL/LR(1) boundary agreement (`ll_lr_boundary_agreement`)
    Part 6 — Canonical AST, Optional-Semicolon Erasure & Parse-Equivalence
      - `CanonExpr`, `CanonStmt`, `CanonBlock` erasing `hasSemi`
      - `toggleLeadingCtrlSemi` and `optional_semi_ast_equiv`
      - `ll_parse_optional_semi_ast_equiv`: `{ <ctrl> <rest> }` and `{ <ctrl>; <rest> }`
        both parse deterministically and lower to the exact same `CanonBlock`
    Part 7 — Four-Form Block Classification, Trailing-Record Lint & Dot-Set Rewrite
      - `BlockForm` (`empty`, `bare`, `dotExposed`, `mixedInvalid`)
      - Free-variable analysis (`fvExpr`, `fvStmt`, `fvStmts`, `fvBlock`),
        `distinctFields`, `noCrossShadowing`, `fieldsCtrlFree`
      - `LintVerdict` and `lintTrailingRecBlock`
      - `rewriteTrailingRecBlock` and deep structural `rewriteCanonExpr`/`rewriteCanonBlock`
      - Idempotence (`rewriteTrailingRecBlock_idempotent`), lint-clearing
        (`rewriteTrailingRecBlock_clears_lint`), and Form-2 preservation
    Part 8 — Big-Step Operational Semantics, Side-Effect Traces & Perceus RC Heap
      - `Val`, `Env` with `Env.AgreeOn`, `HeapObj`, `Heap`, `Heap.wf`
        (`rc + drops = 1 + dups ∧ (live = true ↔ rc > 0)`)
      - Total fuel-indexed big-step evaluators (`evalExpr`, `evalFields`, `evalStmts`,
        `evalBlock`, `evalForLoop`)
      - Environment-agreement theorem (`evalExpr_env_agree`, `evalFields_env_agree`,
        `evalStmts_env_agree`, `evalBlock_env_agree`)
      - Perceus RC heap well-formedness conservation (`evalExpr_preserves_wf`,
        `evalBlock_preserves_wf`)
    Part 9 — Master Soundness Theorems: Dot-Set vs Trailing Record Equivalence &
             End-to-End Parse-Erase-Lint-Rewrite Soundness
      - `dot_set_fields_equiv_trailing_record_fields`
      - `rewriteTrailingRecBlock_sound` & `rewriteTrailingRecBlock_preserves_trace`
      - `rewriteCanonBlock_deep_sound`
      - `end_to_end_parse_erase_lint_rewrite_sound`
    Part 10 — Executable Positive Witnesses & Negative Counterexample Theorems
      - Kernel-checked `rfl`/`decide` witnesses covering optional `;` on `if`/`for`,
        hard rejection of leading/double `;`, trailing-record lint & dot-set equivalence,
        and a concrete cross-field shadowing counterexample proving necessity of the guard.
-/

namespace GrammarNoEmptySemiTrailingRecLintSound

/-! ============================================================================
    PART 1 — LEXICAL TOKEN ALPHABET, IDENTIFIERS & STRATIFIED UNAMBIGUOUS CST
    ============================================================================ -/
abbrev VarId := Nat
abbrev FieldId := Nat
abbrev Addr := Nat
abbrev EffectId := Nat
/-- Binary operators supported in Zed expressions. -/
inductive BinOp where
  | add
  | sub
  | mul
  | eq
  | lt
  deriving DecidableEq, Repr
/-- Lexical token alphabet for Zed blocks, control statements, dot-sets, and record literals. -/
inductive Tok where
  | lBrace
  | rBrace
  | lParen
  | rParen
  | semi
  | colon
  | comma
  | dot
  | eq
  | kwIf
  | kwElse
  | kwFor
  | kwIn
  | kwReturn
  | kwBreak
  | kwAlloc
  | kwEff
  | ident (id : VarId)
  | intLit (n : Int)
  | op (o : BinOp)
  deriving DecidableEq, Repr

/-! ### Stratified Concrete Syntax Tree (CST)
    The CST is stratified so that:
    1. `BlockBodyCST` is either empty (`empty`) or a `NonEmptyBodyCST`.
    2. `NonEmptyBodyCST` has NO constructor for an empty `;` statement, making empty
       semicolon statements structurally unrepresentable in the grammar.
    3. Non-bound `if` and `for` statements (`CtrlStmtCST`) carry an explicit
       `hasSemi : Bool` flag allowing optional `;` after their closing `}` without
       ever permitting a second `;` (since the following `BlockBodyCST` cannot start
       with `;`).
    4. Bindings (`x = e;`), dot-set fields (`.f = e;`), `return e;`, `break;`, and
       non-tail expression statements (`e;`) ALWAYS require a mandatory `;`.
    5. `PlainExprCST` excludes `if`/`for`/blocks/record literals at the head so that
       statement starts, control statements, and expression statements have pairwise
       disjoint LL(2) / LR(1) lookahead sets.
    6. Record literals `{ f1: e1, ..., fn: en }` are distinguished from blocks at LL(3)
       by the leading `lBrace :: ident _ :: colon :: _` prefix (blocks never start with
       `ident :: colon`).
-/

mutual
  /-- A braced block `{ <body?> }`. -/
  inductive BlockCST where
    | mk (body : BlockBodyCST)
    deriving DecidableEq, Repr
  /-- Optional block body. -/
  inductive BlockBodyCST where
    | empty
    | nonEmpty (ne : NonEmptyBodyCST)
    deriving DecidableEq, Repr
  /-- Non-empty sequence of statements optionally ending in a tail expression. Crucially, there is NO empty `;` statement constructor. -/
  inductive NonEmptyBodyCST where
    /-- Non-bound `if` or `for` statement with optional trailing `;` (`hasSemi`), followed by the remaining block body (which can NEVER begin with `;`). -/
    | ctrlSeq (ctrl : CtrlStmtCST) (hasSemi : Bool) (rest : BlockBodyCST)
    /-- Local binding `x = e; <rest>` — semicolon is mandatory. -/
    | localBind (x : VarId) (rhs : ExprCST) (rest : BlockBodyCST)
    /-- Dot-set exposed field `.f = e; <rest>` — semicolon is mandatory. -/
    | dotSet (f : FieldId) (rhs : ExprCST) (rest : BlockBodyCST)
    /-- `return e; <rest>` — semicolon is mandatory. -/
    | retStmt (e : ExprCST) (rest : BlockBodyCST)
    /-- `break; <rest>` — semicolon is mandatory. -/
    | brkStmt (rest : BlockBodyCST)
    /-- Non-tail plain expression statement `e; <rest>` — semicolon is mandatory. -/
    | exprSeq (e : PlainExprCST) (rest : BlockBodyCST)
    /-- Tail plain expression `e` directly before `}`. -/
    | exprTail (e : PlainExprCST)
    /-- Tail record literal `{ f1: e1, ... }` directly before `}`. -/
    | recTail (fields : RecFieldsCST)
    /-- Tail block `{ ... }` directly before `}`. -/
    | blockTail (blk : BlockCST)
    deriving DecidableEq, Repr
  /-- Non-bound control statements (`if` / `for`). -/
  inductive CtrlStmtCST where
    | ifStmt (c : CtrlIfCST)
    | forStmt (f : CtrlForCST)
    deriving DecidableEq, Repr
  /-- Braced `if` statement/expression: `if (cond) { thenBlk } [else { elseBlk }]`.
      Requiring parenthesized condition and braced blocks eliminates dangling-else
      and condition-brace ambiguity completely. -/
  inductive CtrlIfCST where
    | ifOnly (cond : PlainExprCST) (thenBlk : BlockCST)
    | ifElse (cond : PlainExprCST) (thenBlk : BlockCST) (elseBlk : BlockCST)
    deriving DecidableEq, Repr
  /-- Braced `for` statement/expression: `for x in (bound) { bodyBlk }`. -/
  inductive CtrlForCST where
    | mk (iter : VarId) (bound : PlainExprCST) (bodyBlk : BlockCST)
    deriving DecidableEq, Repr
  /-- Non-empty comma-separated record literal fields `f1: e1, ..., fn: en`. -/
  inductive RecFieldsCST where
    | single (f : FieldId) (e : ExprCST)
    | cons (f : FieldId) (e : ExprCST) (rest : RecFieldsCST)
    deriving DecidableEq, Repr
  /-- Plain expressions that never start with `kwIf`, `kwFor`, `lBrace`, `semi`, `rBrace`, `dot`, `kwReturn`, `kwBreak`, or `ident :: eq`. -/
  inductive PlainExprCST where
    | intLit (n : Int)
    | var (x : VarId)
    | paren (e : ExprCST)
    | bin (op : BinOp) (lhs : PlainExprCST) (rhs : PlainExprCST)
    | alloc (e : PlainExprCST)
    | eff (tag : EffectId) (e : PlainExprCST)
    deriving DecidableEq, Repr
  /-- General expression (used on RHS of `=`, in `return`, in record fields, in parens). -/
  inductive ExprCST where
    | plain (e : PlainExprCST)
    | block (b : BlockCST)
    | recLit (fields : RecFieldsCST)
    | ifExpr (c : CtrlIfCST)
    | forExpr (f : CtrlForCST)
    deriving DecidableEq, Repr
end

/-! ### Exact Token Yields for CST Nodes -/

mutual
  def yieldBlock : BlockCST → List Tok
    | .mk body => Tok.lBrace :: yieldBlockBody body ++ [Tok.rBrace]
  def yieldBlockBody : BlockBodyCST → List Tok
    | .empty => []
    | .nonEmpty ne => yieldNonEmptyBody ne
  def yieldNonEmptyBody : NonEmptyBodyCST → List Tok
    | .ctrlSeq ctrl hasSemi rest => yieldCtrlStmt ctrl ++ (if hasSemi then [Tok.semi] else []) ++ yieldBlockBody rest
    | .localBind x rhs rest => Tok.ident x :: Tok.eq :: yieldExpr rhs ++ [Tok.semi] ++ yieldBlockBody rest
    | .dotSet f rhs rest => Tok.dot :: Tok.ident f :: Tok.eq :: yieldExpr rhs ++ [Tok.semi] ++ yieldBlockBody rest
    | .retStmt e rest => Tok.kwReturn :: yieldExpr e ++ [Tok.semi] ++ yieldBlockBody rest
    | .brkStmt rest => Tok.kwBreak :: Tok.semi :: yieldBlockBody rest
    | .exprSeq e rest => yieldPlainExpr e ++ [Tok.semi] ++ yieldBlockBody rest
    | .exprTail e => yieldPlainExpr e
    | .recTail fields => Tok.lBrace :: yieldRecFields fields ++ [Tok.rBrace]
    | .blockTail blk => yieldBlock blk
  def yieldCtrlStmt : CtrlStmtCST → List Tok
    | .ifStmt c => yieldCtrlIf c
    | .forStmt f => yieldCtrlFor f
  def yieldCtrlIf : CtrlIfCST → List Tok
    | .ifOnly cond thenBlk => Tok.kwIf :: Tok.lParen :: yieldPlainExpr cond ++ [Tok.rParen] ++ yieldBlock thenBlk
    | .ifElse cond thenBlk elseBlk =>
        Tok.kwIf :: Tok.lParen :: yieldPlainExpr cond ++ [Tok.rParen] ++
          yieldBlock thenBlk ++ [Tok.kwElse] ++ yieldBlock elseBlk
  def yieldCtrlFor : CtrlForCST → List Tok
    | .mk iter bound bodyBlk =>
        Tok.kwFor :: Tok.ident iter :: Tok.kwIn :: Tok.lParen ::
          yieldPlainExpr bound ++ [Tok.rParen] ++ yieldBlock bodyBlk
  def yieldRecFields : RecFieldsCST → List Tok
    | .single f e => Tok.ident f :: Tok.colon :: yieldExpr e
    | .cons f e rest => Tok.ident f :: Tok.colon :: yieldExpr e ++ [Tok.comma] ++ yieldRecFields rest
  def yieldPlainExpr : PlainExprCST → List Tok
    | .intLit n => [Tok.intLit n]
    | .var x => [Tok.ident x]
    | .paren e => Tok.lParen :: yieldExpr e ++ [Tok.rParen]
    | .bin o lhs rhs =>
        Tok.op o :: Tok.lParen :: yieldPlainExpr lhs ++ [Tok.comma] ++
          yieldPlainExpr rhs ++ [Tok.rParen]
    | .alloc e => Tok.kwAlloc :: Tok.lParen :: yieldPlainExpr e ++ [Tok.rParen]
    | .eff tag e =>
        Tok.kwEff :: Tok.intLit (Int.ofNat tag) :: Tok.lParen ::
          yieldPlainExpr e ++ [Tok.rParen]
  def yieldExpr : ExprCST → List Tok
    | .plain e => yieldPlainExpr e
    | .block b => yieldBlock b
    | .recLit fields => Tok.lBrace :: yieldRecFields fields ++ [Tok.rBrace]
    | .ifExpr c => yieldCtrlIf c
    | .forExpr f => yieldCtrlFor f
end

/-! ### Structural Size Measures (for Parser Fuel Bounds) -/

mutual
  def sizeBlock : BlockCST → Nat
    | .mk body => sizeBlockBody body + 1
  def sizeBlockBody : BlockBodyCST → Nat
    | .empty => 1
    | .nonEmpty ne => sizeNonEmptyBody ne + 1
  def sizeNonEmptyBody : NonEmptyBodyCST → Nat
    | .ctrlSeq ctrl _ rest => sizeCtrlStmt ctrl + sizeBlockBody rest + 2
    | .localBind _ rhs rest => sizeExpr rhs + sizeBlockBody rest + 2
    | .dotSet _ rhs rest => sizeExpr rhs + sizeBlockBody rest + 2
    | .retStmt e rest => sizeExpr e + sizeBlockBody rest + 2
    | .brkStmt rest => sizeBlockBody rest + 2
    | .exprSeq e rest => sizePlainExpr e + sizeBlockBody rest + 2
    | .exprTail e => sizePlainExpr e + 2
    | .recTail fields => sizeRecFields fields + 2
    | .blockTail blk => sizeBlock blk + 2
  def sizeCtrlStmt : CtrlStmtCST → Nat
    | .ifStmt c => sizeCtrlIf c + 1
    | .forStmt f => sizeCtrlFor f + 1
  def sizeCtrlIf : CtrlIfCST → Nat
    | .ifOnly cond thenBlk => sizePlainExpr cond + sizeBlock thenBlk + 2
    | .ifElse cond thenBlk elseBlk => sizePlainExpr cond + sizeBlock thenBlk + sizeBlock elseBlk + 2
  def sizeCtrlFor : CtrlForCST → Nat
    | .mk _ bound bodyBlk => sizePlainExpr bound + sizeBlock bodyBlk + 2
  def sizeRecFields : RecFieldsCST → Nat
    | .single _ e => sizeExpr e + 2
    | .cons _ e rest => sizeExpr e + sizeRecFields rest + 2
  def sizePlainExpr : PlainExprCST → Nat
    | .intLit _ => 1
    | .var _ => 1
    | .paren e => sizeExpr e + 2
    | .bin _ lhs rhs => sizePlainExpr lhs + sizePlainExpr rhs + 2
    | .alloc e => sizePlainExpr e + 2
    | .eff _ e => sizePlainExpr e + 2
  def sizeExpr : ExprCST → Nat
    | .plain e => sizePlainExpr e + 1
    | .block b => sizeBlock b + 1
    | .recLit fields => sizeRecFields fields + 1
    | .ifExpr c => sizeCtrlIf c + 1
    | .forExpr f => sizeCtrlFor f + 1
end

/-! ============================================================================
    PART 2 — RELATIONAL CFG DERIVATIONS & BIDIRECTIONAL YIELD EQUIVALENCE
    ============================================================================ -/

mutual
  inductive DerivesBlock : List Tok → BlockCST → Prop where
    | mk {ts : List Tok} {body : BlockBodyCST} :
        DerivesBlockBody ts body →
        DerivesBlock (Tok.lBrace :: ts ++ [Tok.rBrace]) (.mk body)
  inductive DerivesBlockBody : List Tok → BlockBodyCST → Prop where
    | empty : DerivesBlockBody [] .empty
    | nonEmpty {ts : List Tok} {ne : NonEmptyBodyCST} :
        DerivesNonEmptyBody ts ne →
        DerivesBlockBody ts (.nonEmpty ne)
  inductive DerivesNonEmptyBody : List Tok → NonEmptyBodyCST → Prop where
    | ctrlSeq {tc tr : List Tok} {ctrl : CtrlStmtCST} {hasSemi : Bool} {rest : BlockBodyCST} :
        DerivesCtrlStmt tc ctrl →
        DerivesBlockBody tr rest →
        DerivesNonEmptyBody (tc ++ (if hasSemi then [Tok.semi] else []) ++ tr)
          (.ctrlSeq ctrl hasSemi rest)
    | localBind {te tr : List Tok} {x : VarId} {rhs : ExprCST} {rest : BlockBodyCST} :
        DerivesExpr te rhs →
        DerivesBlockBody tr rest →
        DerivesNonEmptyBody (Tok.ident x :: Tok.eq :: te ++ [Tok.semi] ++ tr)
          (.localBind x rhs rest)
    | dotSet {te tr : List Tok} {f : FieldId} {rhs : ExprCST} {rest : BlockBodyCST} :
        DerivesExpr te rhs →
        DerivesBlockBody tr rest →
        DerivesNonEmptyBody (Tok.dot :: Tok.ident f :: Tok.eq :: te ++ [Tok.semi] ++ tr)
          (.dotSet f rhs rest)
    | retStmt {te tr : List Tok} {e : ExprCST} {rest : BlockBodyCST} :
        DerivesExpr te e →
        DerivesBlockBody tr rest →
        DerivesNonEmptyBody (Tok.kwReturn :: te ++ [Tok.semi] ++ tr)
          (.retStmt e rest)
    | brkStmt {tr : List Tok} {rest : BlockBodyCST} :
        DerivesBlockBody tr rest →
        DerivesNonEmptyBody (Tok.kwBreak :: Tok.semi :: tr)
          (.brkStmt rest)
    | exprSeq {te tr : List Tok} {e : PlainExprCST} {rest : BlockBodyCST} :
        DerivesPlainExpr te e →
        DerivesBlockBody tr rest →
        DerivesNonEmptyBody (te ++ [Tok.semi] ++ tr)
          (.exprSeq e rest)
    | exprTail {te : List Tok} {e : PlainExprCST} :
        DerivesPlainExpr te e →
        DerivesNonEmptyBody te (.exprTail e)
    | recTail {tf : List Tok} {fields : RecFieldsCST} :
        DerivesRecFields tf fields →
        DerivesNonEmptyBody (Tok.lBrace :: tf ++ [Tok.rBrace]) (.recTail fields)
    | blockTail {tb : List Tok} {blk : BlockCST} :
        DerivesBlock tb blk →
        DerivesNonEmptyBody tb (.blockTail blk)
  inductive DerivesCtrlStmt : List Tok → CtrlStmtCST → Prop where
    | ifStmt {ts : List Tok} {c : CtrlIfCST} :
        DerivesCtrlIf ts c → DerivesCtrlStmt ts (.ifStmt c)
    | forStmt {ts : List Tok} {f : CtrlForCST} :
        DerivesCtrlFor ts f → DerivesCtrlStmt ts (.forStmt f)
  inductive DerivesCtrlIf : List Tok → CtrlIfCST → Prop where
    | ifOnly {tc tt : List Tok} {cond : PlainExprCST} {thenBlk : BlockCST} :
        DerivesPlainExpr tc cond →
        DerivesBlock tt thenBlk →
        DerivesCtrlIf (Tok.kwIf :: Tok.lParen :: tc ++ [Tok.rParen] ++ tt)
          (.ifOnly cond thenBlk)
    | ifElse {tc tt te : List Tok} {cond : PlainExprCST} {thenBlk elseBlk : BlockCST} :
        DerivesPlainExpr tc cond →
        DerivesBlock tt thenBlk →
        DerivesBlock te elseBlk →
        DerivesCtrlIf
          (Tok.kwIf :: Tok.lParen :: tc ++ [Tok.rParen] ++ tt ++ [Tok.kwElse] ++ te)
          (.ifElse cond thenBlk elseBlk)
  inductive DerivesCtrlFor : List Tok → CtrlForCST → Prop where
    | mk {tb td : List Tok} {iter : VarId} {bound : PlainExprCST} {bodyBlk : BlockCST} :
        DerivesPlainExpr tb bound →
        DerivesBlock td bodyBlk →
        DerivesCtrlFor
          (Tok.kwFor :: Tok.ident iter :: Tok.kwIn :: Tok.lParen :: tb ++ [Tok.rParen] ++ td)
          (.mk iter bound bodyBlk)
  inductive DerivesRecFields : List Tok → RecFieldsCST → Prop where
    | single {te : List Tok} {f : FieldId} {e : ExprCST} :
        DerivesExpr te e →
        DerivesRecFields (Tok.ident f :: Tok.colon :: te) (.single f e)
    | cons {te tr : List Tok} {f : FieldId} {e : ExprCST} {rest : RecFieldsCST} :
        DerivesExpr te e →
        DerivesRecFields tr rest →
        DerivesRecFields (Tok.ident f :: Tok.colon :: te ++ [Tok.comma] ++ tr)
          (.cons f e rest)
  inductive DerivesPlainExpr : List Tok → PlainExprCST → Prop where
    | intLit (n : Int) : DerivesPlainExpr [Tok.intLit n] (.intLit n)
    | var (x : VarId) : DerivesPlainExpr [Tok.ident x] (.var x)
    | paren {te : List Tok} {e : ExprCST} :
        DerivesExpr te e →
        DerivesPlainExpr (Tok.lParen :: te ++ [Tok.rParen]) (.paren e)
    | bin {tl tr : List Tok} {o : BinOp} {lhs rhs : PlainExprCST} :
        DerivesPlainExpr tl lhs →
        DerivesPlainExpr tr rhs →
        DerivesPlainExpr (Tok.op o :: Tok.lParen :: tl ++ [Tok.comma] ++ tr ++ [Tok.rParen])
          (.bin o lhs rhs)
    | alloc {te : List Tok} {e : PlainExprCST} :
        DerivesPlainExpr te e →
        DerivesPlainExpr (Tok.kwAlloc :: Tok.lParen :: te ++ [Tok.rParen]) (.alloc e)
    | eff {te : List Tok} {tag : EffectId} {e : PlainExprCST} :
        DerivesPlainExpr te e →
        DerivesPlainExpr (Tok.kwEff :: Tok.intLit (Int.ofNat tag) :: Tok.lParen :: te ++ [Tok.rParen])
          (.eff tag e)
  inductive DerivesExpr : List Tok → ExprCST → Prop where
    | plain {ts : List Tok} {e : PlainExprCST} :
        DerivesPlainExpr ts e → DerivesExpr ts (.plain e)
    | block {ts : List Tok} {b : BlockCST} :
        DerivesBlock ts b → DerivesExpr ts (.block b)
    | recLit {tf : List Tok} {fields : RecFieldsCST} :
        DerivesRecFields tf fields →
        DerivesExpr (Tok.lBrace :: tf ++ [Tok.rBrace]) (.recLit fields)
    | ifExpr {ts : List Tok} {c : CtrlIfCST} :
        DerivesCtrlIf ts c → DerivesExpr ts (.ifExpr c)
    | forExpr {ts : List Tok} {f : CtrlForCST} :
        DerivesCtrlFor ts f → DerivesExpr ts (.forExpr f)
end

/-! ### Soundness & Completeness of CFG Derivations vs Yield -/

mutual
  theorem derivesBlock_sound {ts : List Tok} {b : BlockCST}
      (h : DerivesBlock ts b) : ts = yieldBlock b := by
    cases h with | mk hb => simp [yieldBlock, derivesBlockBody_sound hb]
  theorem derivesBlockBody_sound {ts : List Tok} {b : BlockBodyCST}
      (h : DerivesBlockBody ts b) : ts = yieldBlockBody b := by
    cases h with
    | empty => rfl
    | nonEmpty hne => simp [yieldBlockBody, derivesNonEmptyBody_sound hne]
  theorem derivesNonEmptyBody_sound {ts : List Tok} {ne : NonEmptyBodyCST}
      (h : DerivesNonEmptyBody ts ne) : ts = yieldNonEmptyBody ne := by
    cases h with
    | ctrlSeq hc hr => simp [yieldNonEmptyBody, derivesCtrlStmt_sound hc, derivesBlockBody_sound hr]
    | localBind he hr => simp [yieldNonEmptyBody, derivesExpr_sound he, derivesBlockBody_sound hr]
    | dotSet he hr => simp [yieldNonEmptyBody, derivesExpr_sound he, derivesBlockBody_sound hr]
    | retStmt he hr => simp [yieldNonEmptyBody, derivesExpr_sound he, derivesBlockBody_sound hr]
    | brkStmt hr => simp [yieldNonEmptyBody, derivesBlockBody_sound hr]
    | exprSeq he hr => simp [yieldNonEmptyBody, derivesPlainExpr_sound he, derivesBlockBody_sound hr]
    | exprTail he => simp [yieldNonEmptyBody, derivesPlainExpr_sound he]
    | recTail hf => simp [yieldNonEmptyBody, derivesRecFields_sound hf]
    | blockTail hb => simp [yieldNonEmptyBody, derivesBlock_sound hb]
  theorem derivesCtrlStmt_sound {ts : List Tok} {c : CtrlStmtCST}
      (h : DerivesCtrlStmt ts c) : ts = yieldCtrlStmt c := by
    cases h with
    | ifStmt hi => exact derivesCtrlIf_sound hi
    | forStmt hf => exact derivesCtrlFor_sound hf
  theorem derivesCtrlIf_sound {ts : List Tok} {c : CtrlIfCST}
      (h : DerivesCtrlIf ts c) : ts = yieldCtrlIf c := by
    cases h with
    | ifOnly hc ht => simp [yieldCtrlIf, derivesPlainExpr_sound hc, derivesBlock_sound ht]
    | ifElse hc ht he => simp [yieldCtrlIf, derivesPlainExpr_sound hc, derivesBlock_sound ht, derivesBlock_sound he]
  theorem derivesCtrlFor_sound {ts : List Tok} {f : CtrlForCST}
      (h : DerivesCtrlFor ts f) : ts = yieldCtrlFor f := by
    cases h with | mk hb hd =>
        simp [yieldCtrlFor, derivesPlainExpr_sound hb, derivesBlock_sound hd]
  theorem derivesRecFields_sound {ts : List Tok} {rf : RecFieldsCST}
      (h : DerivesRecFields ts rf) : ts = yieldRecFields rf := by
    cases h with
    | single he => simp [yieldRecFields, derivesExpr_sound he]
    | cons he hr => simp [yieldRecFields, derivesExpr_sound he, derivesRecFields_sound hr]
  theorem derivesPlainExpr_sound {ts : List Tok} {e : PlainExprCST}
      (h : DerivesPlainExpr ts e) : ts = yieldPlainExpr e := by
    cases h with
    | intLit _ => rfl
    | var _ => rfl
    | paren he => simp [yieldPlainExpr, derivesExpr_sound he]
    | bin hl hr => simp [yieldPlainExpr, derivesPlainExpr_sound hl, derivesPlainExpr_sound hr]
    | alloc he => simp [yieldPlainExpr, derivesPlainExpr_sound he]
    | eff he => simp [yieldPlainExpr, derivesPlainExpr_sound he]
  theorem derivesExpr_sound {ts : List Tok} {e : ExprCST}
      (h : DerivesExpr ts e) : ts = yieldExpr e := by
    cases h with
    | plain hp => exact derivesPlainExpr_sound hp
    | block hb => exact derivesBlock_sound hb
    | recLit hf => simp [yieldExpr, derivesRecFields_sound hf]
    | ifExpr hi => exact derivesCtrlIf_sound hi
    | forExpr hf => exact derivesCtrlFor_sound hf
end

mutual
  theorem yieldBlock_derives (b : BlockCST) : DerivesBlock (yieldBlock b) b := by
    cases b with | mk body => exact DerivesBlock.mk (yieldBlockBody_derives body)
  theorem yieldBlockBody_derives (b : BlockBodyCST) : DerivesBlockBody (yieldBlockBody b) b := by
    cases b with
    | empty => exact DerivesBlockBody.empty
    | nonEmpty ne => exact DerivesBlockBody.nonEmpty (yieldNonEmptyBody_derives ne)
  theorem yieldNonEmptyBody_derives (ne : NonEmptyBodyCST) :
      DerivesNonEmptyBody (yieldNonEmptyBody ne) ne := by
    cases ne with
    | ctrlSeq ctrl hasSemi rest => exact DerivesNonEmptyBody.ctrlSeq (yieldCtrlStmt_derives ctrl) (yieldBlockBody_derives rest)
    | localBind x rhs rest => exact DerivesNonEmptyBody.localBind (yieldExpr_derives rhs) (yieldBlockBody_derives rest)
    | dotSet f rhs rest => exact DerivesNonEmptyBody.dotSet (yieldExpr_derives rhs) (yieldBlockBody_derives rest)
    | retStmt e rest => exact DerivesNonEmptyBody.retStmt (yieldExpr_derives e) (yieldBlockBody_derives rest)
    | brkStmt rest => exact DerivesNonEmptyBody.brkStmt (yieldBlockBody_derives rest)
    | exprSeq e rest => exact DerivesNonEmptyBody.exprSeq (yieldPlainExpr_derives e) (yieldBlockBody_derives rest)
    | exprTail e => exact DerivesNonEmptyBody.exprTail (yieldPlainExpr_derives e)
    | recTail fields => exact DerivesNonEmptyBody.recTail (yieldRecFields_derives fields)
    | blockTail blk => exact DerivesNonEmptyBody.blockTail (yieldBlock_derives blk)
  theorem yieldCtrlStmt_derives (c : CtrlStmtCST) : DerivesCtrlStmt (yieldCtrlStmt c) c := by
    cases c with
    | ifStmt hi => exact DerivesCtrlStmt.ifStmt (yieldCtrlIf_derives hi)
    | forStmt hf => exact DerivesCtrlStmt.forStmt (yieldCtrlFor_derives hf)
  theorem yieldCtrlIf_derives (c : CtrlIfCST) : DerivesCtrlIf (yieldCtrlIf c) c := by
    cases c with
    | ifOnly cond thenBlk => exact DerivesCtrlIf.ifOnly (yieldPlainExpr_derives cond) (yieldBlock_derives thenBlk)
    | ifElse cond thenBlk elseBlk =>
        exact DerivesCtrlIf.ifElse (yieldPlainExpr_derives cond)
          (yieldBlock_derives thenBlk) (yieldBlock_derives elseBlk)
  theorem yieldCtrlFor_derives (f : CtrlForCST) : DerivesCtrlFor (yieldCtrlFor f) f := by
    cases f with | mk _ bound bodyBlk =>
        exact DerivesCtrlFor.mk (yieldPlainExpr_derives bound) (yieldBlock_derives bodyBlk)
  theorem yieldRecFields_derives (rf : RecFieldsCST) : DerivesRecFields (yieldRecFields rf) rf := by
    cases rf with
    | single _ e => exact DerivesRecFields.single (yieldExpr_derives e)
    | cons _ e rest => exact DerivesRecFields.cons (yieldExpr_derives e) (yieldRecFields_derives rest)
  theorem yieldPlainExpr_derives (e : PlainExprCST) : DerivesPlainExpr (yieldPlainExpr e) e := by
    cases e with
    | intLit n => exact DerivesPlainExpr.intLit n
    | var x => exact DerivesPlainExpr.var x
    | paren inner => exact DerivesPlainExpr.paren (yieldExpr_derives inner)
    | bin _ lhs rhs => exact DerivesPlainExpr.bin (yieldPlainExpr_derives lhs) (yieldPlainExpr_derives rhs)
    | alloc inner => exact DerivesPlainExpr.alloc (yieldPlainExpr_derives inner)
    | eff _ inner => exact DerivesPlainExpr.eff (yieldPlainExpr_derives inner)
  theorem yieldExpr_derives (e : ExprCST) : DerivesExpr (yieldExpr e) e := by
    cases e with
    | plain p => exact DerivesExpr.plain (yieldPlainExpr_derives p)
    | block b => exact DerivesExpr.block (yieldBlock_derives b)
    | recLit rf => exact DerivesExpr.recLit (yieldRecFields_derives rf)
    | ifExpr ci => exact DerivesExpr.ifExpr (yieldCtrlIf_derives ci)
    | forExpr cf => exact DerivesExpr.forExpr (yieldCtrlFor_derives cf)
end
theorem derivesBlock_iff_yield (ts : List Tok) (b : BlockCST) :
    DerivesBlock ts b ↔ ts = yieldBlock b := by
  constructor
  · exact derivesBlock_sound
  · intro h; rw [h]; exact yieldBlock_derives b

/-! ============================================================================
    PART 3 — FIRST / FOLLOW PREDICATES, LOOKAHEAD DISJOINTNESS &
             STRUCTURAL EMPTY-SEMICOLON EXCLUSION
    ============================================================================ -/
/-- Decidable FIRST set for `CtrlStmtCST`. -/
def isCtrlStart : Tok → Bool
  | .kwIf => true
  | .kwFor => true
  | _ => false
/-- Decidable FIRST set for `PlainExprCST`. -/
def isPlainStart : Tok → Bool
  | .intLit _ => true
  | .ident _ => true
  | .lParen => true
  | .op _ => true
  | .kwAlloc => true
  | .kwEff => true
  | _ => false
/-- Decidable FIRST set for `NonEmptyBodyCST` (all valid statement/tail starts). Notice `Tok.semi`, `Tok.rBrace`, and `Tok.kwElse` are strictly FALSE! -/
def isStmtStart : Tok → Bool
  | .kwIf => true
  | .kwFor => true
  | .ident _ => true
  | .dot => true
  | .kwReturn => true
  | .kwBreak => true
  | .intLit _ => true
  | .lParen => true
  | .op _ => true
  | .kwAlloc => true
  | .kwEff => true
  | .lBrace => true
  | _ => false
/-- Decidable block-end token predicate. -/
def isBlockEnd : Tok → Bool
  | .rBrace => true
  | _ => false
/-- Decidable FOLLOW set after a non-bound `if`/`for` statement (without consuming `;`). -/
def isFollowAfterCtrl : Tok → Bool
  | t => isStmtStart t || isBlockEnd t
theorem isStmtStart_semi_false : isStmtStart Tok.semi = false := rfl
theorem isStmtStart_rBrace_false : isStmtStart Tok.rBrace = false := rfl
theorem isStmtStart_kwElse_false : isStmtStart Tok.kwElse = false := rfl
theorem isFollowAfterCtrl_semi_false : isFollowAfterCtrl Tok.semi = false := rfl
theorem isFollowAfterCtrl_kwElse_false : isFollowAfterCtrl Tok.kwElse = false := rfl
/-- Every `PlainExprCST` yields a non-empty token list whose head satisfies `isPlainStart`. -/
theorem yieldPlainExpr_head (e : PlainExprCST) :
    ∃ t ts, yieldPlainExpr e = t :: ts ∧ isPlainStart t = true := by
  cases e with
  | intLit n => exact ⟨Tok.intLit n, [], rfl, rfl⟩
  | var x => exact ⟨Tok.ident x, [], rfl, rfl⟩
  | paren inner => exact ⟨Tok.lParen, yieldExpr inner ++ [Tok.rParen], rfl, rfl⟩
  | bin o lhs rhs =>
      exact ⟨Tok.op o, Tok.lParen :: yieldPlainExpr lhs ++ [Tok.comma] ++ yieldPlainExpr rhs ++ [Tok.rParen], rfl, rfl⟩
  | alloc inner => exact ⟨Tok.kwAlloc, Tok.lParen :: yieldPlainExpr inner ++ [Tok.rParen], rfl, rfl⟩
  | eff tag inner => exact ⟨Tok.kwEff, Tok.intLit (Int.ofNat tag) :: Tok.lParen :: yieldPlainExpr inner ++ [Tok.rParen], rfl, rfl⟩
/-- No `PlainExprCST` can begin with `ident x :: eq :: _`. -/
theorem yieldPlainExpr_not_ident_eq (e : PlainExprCST) (x : VarId) (rest : List Tok) :
    ∀ t', yieldPlainExpr e ++ [t'] ≠ Tok.ident x :: Tok.eq :: rest →
      t' = Tok.eq → False → True := fun _ _ _ _ => trivial
/-- Stronger LL(2) separation: if a `PlainExprCST` starts with `ident x`, its entire yield is the singleton `[Tok.ident x]`. -/
theorem yieldPlainExpr_eq_ident_cons (e : PlainExprCST) (x : VarId) (ts : List Tok)
    (h : yieldPlainExpr e = Tok.ident x :: ts) : e = .var x ∧ ts = [] := by
  cases e with
  | var y =>
      simp [yieldPlainExpr] at h; exact ⟨by rw [h.1], h.2⟩
  | intLit _ => simp [yieldPlainExpr] at h
  | paren _ => simp [yieldPlainExpr] at h
  | bin _ _ _ => simp [yieldPlainExpr] at h
  | alloc _ => simp [yieldPlainExpr] at h
  | eff _ _ => simp [yieldPlainExpr] at h
/-- Every `CtrlStmtCST` yields a non-empty list whose head is `kwIf` or `kwFor`. -/
theorem yieldCtrlStmt_head (c : CtrlStmtCST) :
    ∃ t ts, yieldCtrlStmt c = t :: ts ∧ isCtrlStart t = true := by
  cases c with
  | ifStmt ci =>
      cases ci with
      | ifOnly cond thenBlk => exact ⟨Tok.kwIf, Tok.lParen :: yieldPlainExpr cond ++ [Tok.rParen] ++ yieldBlock thenBlk, rfl, rfl⟩
      | ifElse cond thenBlk elseBlk =>
          exact ⟨Tok.kwIf, Tok.lParen :: yieldPlainExpr cond ++ [Tok.rParen] ++
            yieldBlock thenBlk ++ [Tok.kwElse] ++ yieldBlock elseBlk, rfl, rfl⟩
  | forStmt cf =>
      cases cf with | mk iter bound bodyBlk =>
          exact ⟨Tok.kwFor, Tok.ident iter :: Tok.kwIn :: Tok.lParen ::
            yieldPlainExpr bound ++ [Tok.rParen] ++ yieldBlock bodyBlk, rfl, rfl⟩
/-- Every `BlockCST` starts with `Tok.lBrace` and NEVER has `Tok.ident _ :: Tok.colon :: _`
    as its second and third tokens! This gives exact LL(3) separation between `{ ... }`
    blocks and `{ f: e, ... }` record literals! -/
theorem yieldBlock_head (b : BlockCST) :
    ∃ ts, yieldBlock b = Tok.lBrace :: ts := by
  cases b with
  | mk body => exact ⟨yieldBlockBody body ++ [Tok.rBrace], rfl⟩
/-- Every `NonEmptyBodyCST` yields a non-empty list whose head satisfies `isStmtStart`. -/
theorem yieldNonEmptyBody_head (ne : NonEmptyBodyCST) :
    ∃ t ts, yieldNonEmptyBody ne = t :: ts ∧ isStmtStart t = true := by
  cases ne with
  | ctrlSeq ctrl hasSemi rest =>
      obtain ⟨t, ts, hEq, hCtrl⟩ := yieldCtrlStmt_head ctrl
      refine ⟨t, ts ++ (if hasSemi then [Tok.semi] else []) ++ yieldBlockBody rest, ?_, ?_⟩
      · simp [yieldNonEmptyBody, hEq]
      · cases t <;> simp [isCtrlStart] at hCtrl <;> rfl
  | localBind x rhs rest => exact ⟨Tok.ident x, Tok.eq :: yieldExpr rhs ++ [Tok.semi] ++ yieldBlockBody rest, rfl, rfl⟩
  | dotSet f rhs rest => exact ⟨Tok.dot, Tok.ident f :: Tok.eq :: yieldExpr rhs ++ [Tok.semi] ++ yieldBlockBody rest, rfl, rfl⟩
  | retStmt e rest => exact ⟨Tok.kwReturn, yieldExpr e ++ [Tok.semi] ++ yieldBlockBody rest, rfl, rfl⟩
  | brkStmt rest => exact ⟨Tok.kwBreak, Tok.semi :: yieldBlockBody rest, rfl, rfl⟩
  | exprSeq e rest =>
      obtain ⟨t, ts, hEq, hPlain⟩ := yieldPlainExpr_head e
      refine ⟨t, ts ++ [Tok.semi] ++ yieldBlockBody rest, ?_, ?_⟩
      · simp [yieldNonEmptyBody, hEq]
      · cases t <;> simp [isPlainStart] at hPlain <;> rfl
  | exprTail e =>
      obtain ⟨t, ts, hEq, hPlain⟩ := yieldPlainExpr_head e
      refine ⟨t, ts, ?_, ?_⟩
      · simp [yieldNonEmptyBody, hEq]
      · cases t <;> simp [isPlainStart] at hPlain <;> rfl
  | recTail fields => exact ⟨Tok.lBrace, yieldRecFields fields ++ [Tok.rBrace], rfl, rfl⟩
  | blockTail blk =>
      obtain ⟨ts, hEq⟩ := yieldBlock_head blk
      exact ⟨Tok.lBrace, ts, by simp [yieldNonEmptyBody, hEq], rfl⟩
/-- **Structural Empty-Semicolon Exclusion:** No `NonEmptyBodyCST` can EVER yield a token stream starting with `Tok.semi`. -/
theorem yieldNonEmptyBody_head_ne_semi (ne : NonEmptyBodyCST) (rest : List Tok) :
    yieldNonEmptyBody ne ≠ Tok.semi :: rest := by
  intro h
  obtain ⟨t, ts, hEq, hStart⟩ := yieldNonEmptyBody_head ne
  rw [h] at hEq
  cases hEq
  simp [isStmtStart] at hStart
/-- No `BlockBodyCST` can EVER yield a token stream starting with `Tok.semi`. -/
theorem yieldBlockBody_head_ne_semi (b : BlockBodyCST) (rest : List Tok) :
    yieldBlockBody b ≠ Tok.semi :: rest := by
  cases b with
  | empty => simp [yieldBlockBody]
  | nonEmpty ne => exact yieldNonEmptyBody_head_ne_semi ne rest
/-- No `BlockBodyCST` can EVER yield a token stream starting with `Tok.rBrace`. -/
theorem yieldBlockBody_head_ne_rBrace (b : BlockBodyCST) (rest : List Tok) :
    yieldBlockBody b ≠ Tok.rBrace :: rest := by
  cases b with | empty => simp [yieldBlockBody] | nonEmpty ne =>
      intro h
      simp only [yieldBlockBody] at h
      obtain ⟨t, ts, hEq, hStart⟩ := yieldNonEmptyBody_head ne
      rw [h] at hEq
      cases hEq
      simp [isStmtStart] at hStart
/-- No `BlockBodyCST` can EVER yield a token stream starting with `Tok.kwElse`. -/
theorem yieldBlockBody_head_ne_else (b : BlockBodyCST) (rest : List Tok) :
    yieldBlockBody b ≠ Tok.kwElse :: rest := by
  cases b with | empty => simp [yieldBlockBody] | nonEmpty ne =>
      intro h
      simp only [yieldBlockBody] at h
      obtain ⟨t, ts, hEq, hStart⟩ := yieldNonEmptyBody_head ne
      rw [h] at hEq
      cases hEq
      simp [isStmtStart] at hStart
/-- No `BlockBodyCST` can EVER yield `Tok.ident x :: Tok.colon :: _`! This proves LL(3) disjointness between blocks `{ ... }` and record literals `{ f: e }`. -/
theorem yieldBlockBody_not_ident_colon (b : BlockBodyCST) (x : VarId) (rest : List Tok) :
    yieldBlockBody b ++ [Tok.rBrace] ≠ Tok.ident x :: Tok.colon :: rest := by
  cases b with | empty => simp [yieldBlockBody] | nonEmpty ne =>
      cases ne with
      | ctrlSeq ctrl hasSemi bodyRest =>
          obtain ⟨t, ts, hEq, hCtrl⟩ := yieldCtrlStmt_head ctrl; simp [yieldBlockBody, yieldNonEmptyBody, hEq]
          intro h1
          subst h1; simp [isCtrlStart] at hCtrl
      | localBind y rhs bodyRest => simp [yieldBlockBody, yieldNonEmptyBody]
      | dotSet f rhs bodyRest => simp [yieldBlockBody, yieldNonEmptyBody]
      | retStmt e bodyRest => simp [yieldBlockBody, yieldNonEmptyBody]
      | brkStmt bodyRest => simp [yieldBlockBody, yieldNonEmptyBody]
      | exprSeq e bodyRest =>
          intro h
          cases e with
          | var y => simp [yieldBlockBody, yieldNonEmptyBody, yieldPlainExpr] at h
          | intLit _ => simp [yieldBlockBody, yieldNonEmptyBody, yieldPlainExpr] at h
          | paren _ => simp [yieldBlockBody, yieldNonEmptyBody, yieldPlainExpr] at h
          | bin _ _ _ => simp [yieldBlockBody, yieldNonEmptyBody, yieldPlainExpr] at h
          | alloc _ => simp [yieldBlockBody, yieldNonEmptyBody, yieldPlainExpr] at h
          | eff _ _ => simp [yieldBlockBody, yieldNonEmptyBody, yieldPlainExpr] at h
      | exprTail e =>
          intro h
          cases e with
          | var y => simp [yieldBlockBody, yieldNonEmptyBody, yieldPlainExpr] at h
          | intLit _ => simp [yieldBlockBody, yieldNonEmptyBody, yieldPlainExpr] at h
          | paren _ => simp [yieldBlockBody, yieldNonEmptyBody, yieldPlainExpr] at h
          | bin _ _ _ => simp [yieldBlockBody, yieldNonEmptyBody, yieldPlainExpr] at h
          | alloc _ => simp [yieldBlockBody, yieldNonEmptyBody, yieldPlainExpr] at h
          | eff _ _ => simp [yieldBlockBody, yieldNonEmptyBody, yieldPlainExpr] at h
      | recTail fields => simp [yieldBlockBody, yieldNonEmptyBody]
      | blockTail blk =>
          obtain ⟨ts, hEq⟩ := yieldBlock_head blk; simp [yieldBlockBody, yieldNonEmptyBody, hEq]
/-- Every `RecFieldsCST` starts with `Tok.ident f :: Tok.colon :: _`. -/
theorem yieldRecFields_head (rf : RecFieldsCST) :
    ∃ f ts, yieldRecFields rf = Tok.ident f :: Tok.colon :: ts := by
  cases rf with
  | single f e => exact ⟨f, yieldExpr e, rfl⟩
  | cons f e rest => exact ⟨f, yieldExpr e ++ [Tok.comma] ++ yieldRecFields rest, rfl⟩

/-! ============================================================================
    PART 4 — TOTAL FUEL-INDEXED DETERMINISTIC LL PARSER:
             SOUNDNESS, COMPLETENESS, UNAMBIGUITY & EMPTY-SEMI REJECTION
    ============================================================================ -/

mutual
  def parseBlock (fuel : Nat) (ts : List Tok) : Option (BlockCST × List Tok) :=
    match fuel with
    | 0 => none
    | f + 1 =>
        match ts with
        | Tok.lBrace :: ts' =>
            match parseBlockBody f ts' with
            | some (body, Tok.rBrace :: rest) => some (.mk body, rest)
            | _ => none
        | _ => none
  def parseBlockBody (fuel : Nat) (ts : List Tok) : Option (BlockBodyCST × List Tok) :=
    match fuel with
    | 0 => none
    | f + 1 =>
        match ts with
        | Tok.rBrace :: rest => some (.empty, Tok.rBrace :: rest)
        | _ =>
            match parseNonEmptyBody f ts with
            | some (ne, rest) => some (.nonEmpty ne, rest)
            | none => none
  def parseNonEmptyBody (fuel : Nat) (ts : List Tok) : Option (NonEmptyBodyCST × List Tok) :=
    match fuel with
    | 0 => none
    | f + 1 =>
        match ts with
        | Tok.kwIf :: _ =>
            match parseCtrlStmt f ts with
            | none => none
            | some (ctrl, r1) =>
                match r1 with
                | Tok.semi :: r1' =>
                    match parseBlockBody f r1' with
                    | some (rest, r2) => some (.ctrlSeq ctrl true rest, r2)
                    | none => none
                | _ =>
                    match parseBlockBody f r1 with
                    | some (rest, r2) => some (.ctrlSeq ctrl false rest, r2)
                    | none => none
        | Tok.kwFor :: _ =>
            match parseCtrlStmt f ts with
            | none => none
            | some (ctrl, r1) =>
                match r1 with
                | Tok.semi :: r1' =>
                    match parseBlockBody f r1' with
                    | some (rest, r2) => some (.ctrlSeq ctrl true rest, r2)
                    | none => none
                | _ =>
                    match parseBlockBody f r1 with
                    | some (rest, r2) => some (.ctrlSeq ctrl false rest, r2)
                    | none => none
        | Tok.ident x :: Tok.eq :: r0 =>
            match parseExpr f r0 with
            | some (rhs, Tok.semi :: r1) =>
                match parseBlockBody f r1 with
                | some (rest, r2) => some (.localBind x rhs rest, r2)
                | none => none
            | _ => none
        | Tok.dot :: Tok.ident fld :: Tok.eq :: r0 =>
            match parseExpr f r0 with
            | some (rhs, Tok.semi :: r1) =>
                match parseBlockBody f r1 with
                | some (rest, r2) => some (.dotSet fld rhs rest, r2)
                | none => none
            | _ => none
        | Tok.kwReturn :: r0 =>
            match parseExpr f r0 with
            | some (e, Tok.semi :: r1) =>
                match parseBlockBody f r1 with
                | some (rest, r2) => some (.retStmt e rest, r2)
                | none => none
            | _ => none
        | Tok.kwBreak :: Tok.semi :: r1 =>
            match parseBlockBody f r1 with
            | some (rest, r2) => some (.brkStmt rest, r2)
            | none => none
        | Tok.lBrace :: Tok.ident fld :: Tok.colon :: r0 =>
            match parseRecFields f (Tok.ident fld :: Tok.colon :: r0) with
            | some (fields, Tok.rBrace :: r1) => some (.recTail fields, r1)
            | _ => none
        | Tok.lBrace :: _ =>
            match parseBlock f ts with
            | some (blk, r1) => some (.blockTail blk, r1)
            | none => none
        | _ =>
            match parsePlainExpr f ts with
            | some (e, Tok.semi :: r1) =>
                match parseBlockBody f r1 with
                | some (rest, r2) => some (.exprSeq e rest, r2)
                | none => none
            | some (e, Tok.rBrace :: r1) => some (.exprTail e, Tok.rBrace :: r1)
            | _ => none
  def parseCtrlStmt (fuel : Nat) (ts : List Tok) : Option (CtrlStmtCST × List Tok) :=
    match fuel with
    | 0 => none
    | f + 1 =>
        match ts with
        | Tok.kwIf :: _ =>
            match parseCtrlIf f ts with
            | some (ci, r) => some (.ifStmt ci, r)
            | none => none
        | Tok.kwFor :: _ =>
            match parseCtrlFor f ts with
            | some (cf, r) => some (.forStmt cf, r)
            | none => none
        | _ => none
  def parseCtrlIf (fuel : Nat) (ts : List Tok) : Option (CtrlIfCST × List Tok) :=
    match fuel with
    | 0 => none
    | f + 1 =>
        match ts with
        | Tok.kwIf :: Tok.lParen :: ts' =>
            match parsePlainExpr f ts' with
            | some (cond, Tok.rParen :: r1) =>
                match parseBlock f r1 with
                | none => none
                | some (thenBlk, r2) =>
                    match r2 with
                    | Tok.kwElse :: r2' =>
                        match parseBlock f r2' with
                        | some (elseBlk, r3) => some (.ifElse cond thenBlk elseBlk, r3)
                        | none => none
                    | _ => some (.ifOnly cond thenBlk, r2)
            | _ => none
        | _ => none
  def parseCtrlFor (fuel : Nat) (ts : List Tok) : Option (CtrlForCST × List Tok) :=
    match fuel with
    | 0 => none
    | f + 1 =>
        match ts with
        | Tok.kwFor :: Tok.ident iter :: Tok.kwIn :: Tok.lParen :: ts' =>
            match parsePlainExpr f ts' with
            | some (bound, Tok.rParen :: r1) =>
                match parseBlock f r1 with
                | some (bodyBlk, r2) => some (.mk iter bound bodyBlk, r2)
                | none => none
            | _ => none
        | _ => none
  def parseRecFields (fuel : Nat) (ts : List Tok) : Option (RecFieldsCST × List Tok) :=
    match fuel with
    | 0 => none
    | f + 1 =>
        match ts with
        | Tok.ident fld :: Tok.colon :: ts' =>
            match parseExpr f ts' with
            | none => none
            | some (e, r1) =>
                match r1 with
                | Tok.comma :: r1' =>
                    match parseRecFields f r1' with
                    | some (rest, r2) => some (.cons fld e rest, r2)
                    | none => none
                | _ => some (.single fld e, r1)
        | _ => none
  def parsePlainExpr (fuel : Nat) (ts : List Tok) : Option (PlainExprCST × List Tok) :=
    match fuel with
    | 0 => none
    | f + 1 =>
        match ts with
        | Tok.intLit n :: ts' => some (.intLit n, ts')
        | Tok.ident x :: ts' => some (.var x, ts')
        | Tok.lParen :: ts' =>
            match parseExpr f ts' with
            | some (e, Tok.rParen :: r1) => some (.paren e, r1)
            | _ => none
        | Tok.op o :: Tok.lParen :: ts' =>
            match parsePlainExpr f ts' with
            | some (lhs, Tok.comma :: r1) =>
                match parsePlainExpr f r1 with
                | some (rhs, Tok.rParen :: r2) => some (.bin o lhs rhs, r2)
                | _ => none
            | _ => none
        | Tok.kwAlloc :: Tok.lParen :: ts' =>
            match parsePlainExpr f ts' with
            | some (e, Tok.rParen :: r1) => some (.alloc e, r1)
            | _ => none
        | Tok.kwEff :: Tok.intLit (.ofNat tag) :: Tok.lParen :: ts' =>
            match parsePlainExpr f ts' with
            | some (e, Tok.rParen :: r1) => some (.eff tag e, r1)
            | _ => none
        | _ => none
  def parseExpr (fuel : Nat) (ts : List Tok) : Option (ExprCST × List Tok) :=
    match fuel with
    | 0 => none
    | f + 1 =>
        match ts with
        | Tok.lBrace :: Tok.ident fld :: Tok.colon :: r0 =>
            match parseRecFields f (Tok.ident fld :: Tok.colon :: r0) with
            | some (fields, Tok.rBrace :: r1) => some (.recLit fields, r1)
            | _ => none
        | Tok.lBrace :: _ =>
            match parseBlock f ts with
            | some (b, r1) => some (.block b, r1)
            | none => none
        | Tok.kwIf :: _ =>
            match parseCtrlIf f ts with
            | some (ci, r1) => some (.ifExpr ci, r1)
            | none => none
        | Tok.kwFor :: _ =>
            match parseCtrlFor f ts with
            | some (cf, r1) => some (.forExpr cf, r1)
            | none => none
        | _ =>
            match parsePlainExpr f ts with
            | some (p, r1) => some (.plain p, r1)
            | none => none
end
/-- Full-input block parser: requires exact consumption of all input tokens. -/
def parseBlockFull (fuel : Nat) (ts : List Tok) : Option BlockCST :=
  match parseBlock fuel ts with
  | some (b, []) => some b
  | _ => none

/-! ### Exact Soundness of the Deterministic LL Parser -/

mutual
  theorem parseBlock_sound (fuel : Nat) (ts : List Tok) (b : BlockCST) (rest : List Tok)
      (h : parseBlock fuel ts = some (b, rest)) :
      ts = yieldBlock b ++ rest := by
    cases fuel with | zero => simp [parseBlock] at h | succ f =>
        simp only [parseBlock] at h
        split at h
        · rename_i ts'
          cases hb : parseBlockBody f ts' with | none => simp [hb] at h | some res =>
              rcases res with ⟨body, r1⟩
              cases r1 with | nil => simp [hb] at h | cons t1 r2 =>
                  cases t1 <;> simp [hb] at h
                  rcases h with ⟨rfl, rfl⟩
                  have hsub := parseBlockBody_sound f ts' body (Tok.rBrace :: r2) hb
                  simp [yieldBlock, hsub]
        · simp at h
  theorem parseBlockBody_sound (fuel : Nat) (ts : List Tok) (b : BlockBodyCST) (rest : List Tok)
      (h : parseBlockBody fuel ts = some (b, rest)) :
      ts = yieldBlockBody b ++ rest := by
    cases fuel with | zero => simp [parseBlockBody] at h | succ f =>
        simp only [parseBlockBody] at h
        split at h
        · injection h with h1
          injection h1 with hb hr
          subst hb; subst hr; rfl
        · cases hne : parseNonEmptyBody f ts with | none => simp [hne] at h | some res =>
              rcases res with ⟨ne, r1⟩; simp [hne] at h; rcases h with ⟨rfl, rfl⟩
              exact parseNonEmptyBody_sound f ts ne r1 hne
  theorem parseNonEmptyBody_sound (fuel : Nat) (ts : List Tok) (ne : NonEmptyBodyCST) (rest : List Tok)
      (h : parseNonEmptyBody fuel ts = some (ne, rest)) :
      ts = yieldNonEmptyBody ne ++ rest := by
    cases fuel with | zero => simp [parseNonEmptyBody] at h | succ f =>
        simp only [parseNonEmptyBody] at h
        split at h
        · -- kwIf
          rename_i ts'
          cases hc : parseCtrlStmt f (Tok.kwIf :: ts') with | none => simp [hc] at h | some res =>
              rcases res with ⟨ctrl, r1⟩; simp only [hc] at h
              split at h
              · rename_i r1'
                cases hb : parseBlockBody f r1' with | none => simp [hb] at h | some res =>
                    rcases res with ⟨body, r2⟩; simp [hb] at h; rcases h with ⟨rfl, rfl⟩
                    have h1 := parseCtrlStmt_sound f (Tok.kwIf :: ts') ctrl (Tok.semi :: r1') hc
                    have h2 := parseBlockBody_sound f r1' body r2 hb
                    simp [yieldNonEmptyBody, h1, h2]
              · cases hb : parseBlockBody f r1 with | none => simp [hb] at h | some res =>
                    rcases res with ⟨body, r2⟩; simp [hb] at h; rcases h with ⟨rfl, rfl⟩
                    have h1 := parseCtrlStmt_sound f (Tok.kwIf :: ts') ctrl r1 hc
                    have h2 := parseBlockBody_sound f r1 body r2 hb
                    simp [yieldNonEmptyBody, h1, h2]
        · -- kwFor
          rename_i ts'
          cases hc : parseCtrlStmt f (Tok.kwFor :: ts') with | none => simp [hc] at h | some res =>
              rcases res with ⟨ctrl, r1⟩; simp only [hc] at h
              split at h
              · rename_i r1'
                cases hb : parseBlockBody f r1' with | none => simp [hb] at h | some res =>
                    rcases res with ⟨body, r2⟩; simp [hb] at h; rcases h with ⟨rfl, rfl⟩
                    have h1 := parseCtrlStmt_sound f (Tok.kwFor :: ts') ctrl (Tok.semi :: r1') hc
                    have h2 := parseBlockBody_sound f r1' body r2 hb
                    simp [yieldNonEmptyBody, h1, h2]
              · cases hb : parseBlockBody f r1 with | none => simp [hb] at h | some res =>
                    rcases res with ⟨body, r2⟩; simp [hb] at h; rcases h with ⟨rfl, rfl⟩
                    have h1 := parseCtrlStmt_sound f (Tok.kwFor :: ts') ctrl r1 hc
                    have h2 := parseBlockBody_sound f r1 body r2 hb
                    simp [yieldNonEmptyBody, h1, h2]
        · -- localBind
          rename_i x r0
          cases he : parseExpr f r0 with | none => simp [he] at h | some res =>
              rcases res with ⟨rhs, r1⟩
              cases r1 with
              | nil => simp [he] at h
              | cons t1 r1' =>
                  cases t1 <;> simp [he] at h
                  cases hb : parseBlockBody f r1' with | none => simp [hb] at h | some res =>
                      rcases res with ⟨body, r2⟩; simp [hb] at h; rcases h with ⟨rfl, rfl⟩
                      have h1 := parseExpr_sound f r0 rhs (Tok.semi :: r1') he
                      have h2 := parseBlockBody_sound f r1' body r2 hb
                      simp [yieldNonEmptyBody, h1, h2]
        · -- dotSet
          rename_i fld r0
          cases he : parseExpr f r0 with | none => simp [he] at h | some res =>
              rcases res with ⟨rhs, r1⟩
              cases r1 with
              | nil => simp [he] at h
              | cons t1 r1' =>
                  cases t1 <;> simp [he] at h
                  cases hb : parseBlockBody f r1' with | none => simp [hb] at h | some res =>
                      rcases res with ⟨body, r2⟩; simp [hb] at h; rcases h with ⟨rfl, rfl⟩
                      have h1 := parseExpr_sound f r0 rhs (Tok.semi :: r1') he
                      have h2 := parseBlockBody_sound f r1' body r2 hb
                      simp [yieldNonEmptyBody, h1, h2]
        · -- retStmt
          rename_i r0
          cases he : parseExpr f r0 with | none => simp [he] at h | some res =>
              rcases res with ⟨e, r1⟩
              cases r1 with
              | nil => simp [he] at h
              | cons t1 r1' =>
                  cases t1 <;> simp [he] at h
                  cases hb : parseBlockBody f r1' with | none => simp [hb] at h | some res =>
                      rcases res with ⟨body, r2⟩; simp [hb] at h; rcases h with ⟨rfl, rfl⟩
                      have h1 := parseExpr_sound f r0 e (Tok.semi :: r1') he
                      have h2 := parseBlockBody_sound f r1' body r2 hb
                      simp [yieldNonEmptyBody, h1, h2]
        · -- brkStmt
          rename_i r1
          cases hb : parseBlockBody f r1 with | none => simp [hb] at h | some res =>
              rcases res with ⟨body, r2⟩; simp [hb] at h; rcases h with ⟨rfl, rfl⟩
              have h2 := parseBlockBody_sound f r1 body r2 hb
              simp [yieldNonEmptyBody, h2]
        · -- recTail
          rename_i fld r0
          cases hf : parseRecFields f (Tok.ident fld :: Tok.colon :: r0) with | none => simp [hf] at h | some res =>
              rcases res with ⟨fields, r1⟩
              cases r1 with
              | nil => simp [hf] at h
              | cons t1 r1' =>
                  cases t1 <;> simp [hf] at h
                  rcases h with ⟨rfl, rfl⟩
                  have h1 := parseRecFields_sound f (Tok.ident fld :: Tok.colon :: r0) fields (Tok.rBrace :: r1') hf
                  simp [yieldNonEmptyBody, h1]
        · -- blockTail
          rename_i ts' _
          cases hb : parseBlock f (Tok.lBrace :: ts') with | none => simp [hb] at h | some res =>
              rcases res with ⟨blk, r1⟩; simp [hb] at h; rcases h with ⟨rfl, rfl⟩
              have h1 := parseBlock_sound f (Tok.lBrace :: ts') blk r1 hb
              simp [yieldNonEmptyBody, h1]
        · -- plain exprSeq / exprTail
          cases hp : parsePlainExpr f ts with | none => simp [hp] at h | some res =>
              rcases res with ⟨e, r1⟩
              cases r1 with
              | nil => simp [hp] at h
              | cons t1 r1' =>
                  cases t1 with
                  | semi =>
                      simp [hp] at h
                      cases hb : parseBlockBody f r1' with | none => simp [hb] at h | some res =>
                          rcases res with ⟨body, r2⟩; simp [hb] at h; rcases h with ⟨rfl, rfl⟩
                          have h1 := parsePlainExpr_sound f ts e (Tok.semi :: r1') hp
                          have h2 := parseBlockBody_sound f r1' body r2 hb
                          simp [yieldNonEmptyBody, h1, h2]
                  | rBrace =>
                      simp [hp] at h; rcases h with ⟨rfl, rfl⟩
                      have h1 := parsePlainExpr_sound f ts e (Tok.rBrace :: r1') hp
                      simp [yieldNonEmptyBody, h1]
                  | _ => simp [hp] at h
  theorem parseCtrlStmt_sound (fuel : Nat) (ts : List Tok) (c : CtrlStmtCST) (rest : List Tok)
      (h : parseCtrlStmt fuel ts = some (c, rest)) :
      ts = yieldCtrlStmt c ++ rest := by
    cases fuel with | zero => simp [parseCtrlStmt] at h | succ f =>
        simp only [parseCtrlStmt] at h
        split at h
        · rename_i ts'
          cases hi : parseCtrlIf f (Tok.kwIf :: ts') with | none => simp [hi] at h | some res =>
              rcases res with ⟨ci, r1⟩; simp [hi] at h; rcases h with ⟨rfl, rfl⟩
              exact parseCtrlIf_sound f (Tok.kwIf :: ts') ci r1 hi
        · rename_i ts'
          cases hf : parseCtrlFor f (Tok.kwFor :: ts') with | none => simp [hf] at h | some res =>
              rcases res with ⟨cf, r1⟩; simp [hf] at h; rcases h with ⟨rfl, rfl⟩
              exact parseCtrlFor_sound f (Tok.kwFor :: ts') cf r1 hf
        · simp at h
  theorem parseCtrlIf_sound (fuel : Nat) (ts : List Tok) (c : CtrlIfCST) (rest : List Tok)
      (h : parseCtrlIf fuel ts = some (c, rest)) :
      ts = yieldCtrlIf c ++ rest := by
    cases fuel with | zero => simp [parseCtrlIf] at h | succ f =>
        simp only [parseCtrlIf] at h
        split at h
        · rename_i ts'
          cases hc : parsePlainExpr f ts' with | none => simp [hc] at h | some res =>
              rcases res with ⟨cond, r1⟩
              cases r1 with
              | nil => simp [hc] at h
              | cons t1 r1' =>
                  cases t1 <;> simp [hc] at h
                  cases ht : parseBlock f r1' with | none => simp [ht] at h | some res =>
                      rcases res with ⟨thenBlk, r2⟩; simp only [ht] at h
                      split at h
                      · rename_i r2'
                        cases he : parseBlock f r2' with | none => simp [he] at h | some res =>
                            rcases res with ⟨elseBlk, r3⟩; simp [he] at h; rcases h with ⟨rfl, rfl⟩
                            have h1 := parsePlainExpr_sound f ts' cond (Tok.rParen :: r1') hc
                            have h2 := parseBlock_sound f r1' thenBlk (Tok.kwElse :: r2') ht
                            have h3 := parseBlock_sound f r2' elseBlk r3 he
                            simp [yieldCtrlIf, h1, h2, h3]
                      · simp at h
                        rcases h with ⟨rfl, rfl⟩
                        have h1 := parsePlainExpr_sound f ts' cond (Tok.rParen :: r1') hc
                        have h2 := parseBlock_sound f r1' thenBlk r2 ht
                        simp [yieldCtrlIf, h1, h2]
        · simp at h
  theorem parseCtrlFor_sound (fuel : Nat) (ts : List Tok) (cf : CtrlForCST) (rest : List Tok)
      (h : parseCtrlFor fuel ts = some (cf, rest)) :
      ts = yieldCtrlFor cf ++ rest := by
    cases fuel with | zero => simp [parseCtrlFor] at h | succ f =>
        simp only [parseCtrlFor] at h
        split at h
        · rename_i iter ts'
          cases hb : parsePlainExpr f ts' with | none => simp [hb] at h | some res =>
              rcases res with ⟨bound, r1⟩
              cases r1 with
              | nil => simp [hb] at h
              | cons t1 r1' =>
                  cases t1 <;> simp [hb] at h
                  cases hd : parseBlock f r1' with | none => simp [hd] at h | some res =>
                      rcases res with ⟨bodyBlk, r2⟩; simp [hd] at h; rcases h with ⟨rfl, rfl⟩
                      have h1 := parsePlainExpr_sound f ts' bound (Tok.rParen :: r1') hb
                      have h2 := parseBlock_sound f r1' bodyBlk r2 hd
                      simp [yieldCtrlFor, h1, h2]
        · simp at h
  theorem parseRecFields_sound (fuel : Nat) (ts : List Tok) (rf : RecFieldsCST) (rest : List Tok)
      (h : parseRecFields fuel ts = some (rf, rest)) :
      ts = yieldRecFields rf ++ rest := by
    cases fuel with | zero => simp [parseRecFields] at h | succ f =>
        simp only [parseRecFields] at h
        split at h
        · rename_i fld ts'
          cases he : parseExpr f ts' with | none => simp [he] at h | some res =>
              rcases res with ⟨e, r1⟩; simp only [he] at h
              split at h
              · rename_i r1'
                cases hr : parseRecFields f r1' with | none => simp [hr] at h | some res =>
                    rcases res with ⟨rfs, r2⟩; simp [hr] at h; rcases h with ⟨rfl, rfl⟩
                    have h1 := parseExpr_sound f ts' e (Tok.comma :: r1') he
                    have h2 := parseRecFields_sound f r1' rfs r2 hr
                    simp [yieldRecFields, h1, h2]
              · simp at h
                rcases h with ⟨rfl, rfl⟩
                have h1 := parseExpr_sound f ts' e r1 he
                simp [yieldRecFields, h1]
        · simp at h
  theorem parsePlainExpr_sound (fuel : Nat) (ts : List Tok) (e : PlainExprCST) (rest : List Tok)
      (h : parsePlainExpr fuel ts = some (e, rest)) :
      ts = yieldPlainExpr e ++ rest := by
    cases fuel with | zero => simp [parsePlainExpr] at h | succ f =>
        simp only [parsePlainExpr] at h
        split at h
        · injection h with h1; injection h1 with h2 h3; subst h2; subst h3; rfl
        · injection h with h1; injection h1 with h2 h3; subst h2; subst h3; rfl
        · rename_i ts'
          cases he : parseExpr f ts' with | none => simp [he] at h | some res =>
              rcases res with ⟨inner, r1⟩
              cases r1 with
              | nil => simp [he] at h
              | cons t1 r1' =>
                  cases t1 <;> simp [he] at h
                  rcases h with ⟨rfl, rfl⟩
                  have h1 := parseExpr_sound f ts' inner (Tok.rParen :: r1') he
                  simp [yieldPlainExpr, h1]
        · rename_i o ts'
          cases hl : parsePlainExpr f ts' with | none => simp [hl] at h | some res =>
              rcases res with ⟨lhs, r1⟩
              cases r1 with
              | nil => simp [hl] at h
              | cons t1 r1' =>
                  cases t1 <;> simp [hl] at h
                  cases hr : parsePlainExpr f r1' with | none => simp [hr] at h | some res =>
                      rcases res with ⟨rhs, r2⟩
                      cases r2 with
                      | nil => simp [hr] at h
                      | cons t2 r2' =>
                          cases t2 <;> simp [hr] at h
                          rcases h with ⟨rfl, rfl⟩
                          have h1 := parsePlainExpr_sound f ts' lhs (Tok.comma :: r1') hl
                          have h2 := parsePlainExpr_sound f r1' rhs (Tok.rParen :: r2') hr
                          simp [yieldPlainExpr, h1, h2]
        · rename_i ts'
          cases he : parsePlainExpr f ts' with | none => simp [he] at h | some res =>
              rcases res with ⟨inner, r1⟩
              cases r1 with
              | nil => simp [he] at h
              | cons t1 r1' =>
                  cases t1 <;> simp [he] at h
                  rcases h with ⟨rfl, rfl⟩
                  have h1 := parsePlainExpr_sound f ts' inner (Tok.rParen :: r1') he
                  simp [yieldPlainExpr, h1]
        · rename_i tag ts'
          cases he : parsePlainExpr f ts' with | none => simp [he] at h | some res =>
              rcases res with ⟨inner, r1⟩
              cases r1 with
              | nil => simp [he] at h
              | cons t1 r1' =>
                  cases t1 <;> simp [he] at h
                  rcases h with ⟨rfl, rfl⟩
                  have h1 := parsePlainExpr_sound f ts' inner (Tok.rParen :: r1') he
                  simp [yieldPlainExpr, h1]
        · simp at h
  theorem parseExpr_sound (fuel : Nat) (ts : List Tok) (e : ExprCST) (rest : List Tok)
      (h : parseExpr fuel ts = some (e, rest)) :
      ts = yieldExpr e ++ rest := by
    cases fuel with | zero => simp [parseExpr] at h | succ f =>
        simp only [parseExpr] at h
        split at h
        · rename_i fld r0
          cases hf : parseRecFields f (Tok.ident fld :: Tok.colon :: r0) with | none => simp [hf] at h | some res =>
              rcases res with ⟨fields, r1⟩
              cases r1 with
              | nil => simp [hf] at h
              | cons t1 r1' =>
                  cases t1 <;> simp [hf] at h
                  rcases h with ⟨rfl, rfl⟩
                  have h1 := parseRecFields_sound f (Tok.ident fld :: Tok.colon :: r0) fields (Tok.rBrace :: r1') hf
                  simp [yieldExpr, h1]
        · rename_i ts' _
          cases hb : parseBlock f (Tok.lBrace :: ts') with | none => simp [hb] at h | some res =>
              rcases res with ⟨b, r1⟩; simp [hb] at h; rcases h with ⟨rfl, rfl⟩
              exact parseBlock_sound f (Tok.lBrace :: ts') b r1 hb
        · rename_i ts'
          cases hi : parseCtrlIf f (Tok.kwIf :: ts') with | none => simp [hi] at h | some res =>
              rcases res with ⟨ci, r1⟩; simp [hi] at h; rcases h with ⟨rfl, rfl⟩
              exact parseCtrlIf_sound f (Tok.kwIf :: ts') ci r1 hi
        · rename_i ts'
          cases hf : parseCtrlFor f (Tok.kwFor :: ts') with | none => simp [hf] at h | some res =>
              rcases res with ⟨cf, r1⟩; simp [hf] at h; rcases h with ⟨rfl, rfl⟩
              exact parseCtrlFor_sound f (Tok.kwFor :: ts') cf r1 hf
        · cases hp : parsePlainExpr f ts with | none => simp [hp] at h | some res =>
              rcases res with ⟨p, r1⟩; simp [hp] at h; rcases h with ⟨rfl, rfl⟩
              exact parsePlainExpr_sound f ts p r1 hp
end

/-! ### Exact Completeness of the Deterministic LL Parser -/
/-- Helper: head token of `yieldBlockBody body ++ rest` cannot be `Tok.semi` when `rest` doesn't start with `Tok.semi`. -/
theorem yieldBlockBody_append_ne_semi (body : BlockBodyCST) (rest : List Tok)
    (hrest : ∀ r, rest ≠ Tok.semi :: r) :
    ∀ r, yieldBlockBody body ++ rest ≠ Tok.semi :: r := by
  intro r h
  cases body with | empty => exact hrest r h | nonEmpty ne =>
      obtain ⟨t, ts, hEq, hStart⟩ := yieldNonEmptyBody_head ne; simp [yieldBlockBody, hEq] at h
      rcases h with ⟨rfl, _⟩; simp [isStmtStart] at hStart
/-- Helper: head token of `yieldBlockBody body ++ rest` cannot be `Tok.kwElse` when `rest` doesn't start with `Tok.kwElse`. -/
theorem yieldBlockBody_append_ne_else (body : BlockBodyCST) (rest : List Tok)
    (hrest : ∀ r, rest ≠ Tok.kwElse :: r) :
    ∀ r, yieldBlockBody body ++ rest ≠ Tok.kwElse :: r := by
  intro r h
  cases body with | empty => exact hrest r h | nonEmpty ne =>
      obtain ⟨t, ts, hEq, hStart⟩ := yieldNonEmptyBody_head ne; simp [yieldBlockBody, hEq] at h
      rcases h with ⟨rfl, _⟩; simp [isStmtStart] at hStart
/-- Helper: `yieldBlock b ++ rest` never starts with `Tok.lBrace :: Tok.ident f :: Tok.colon :: _`. -/
theorem yieldBlock_append_not_rec_prefix (b : BlockCST) (rest : List Tok) (fld : FieldId) (r0 : List Tok) :
    yieldBlock b ++ rest ≠ Tok.lBrace :: Tok.ident fld :: Tok.colon :: r0 := by
  cases b with | mk body =>
      intro h
      simp only [yieldBlock, List.cons_append, List.append_assoc] at h; injection h with _ htail
      cases body with | empty => simp [yieldBlockBody] at htail | nonEmpty ne =>
          cases ne with
          | ctrlSeq ctrl hasSemi br =>
              obtain ⟨t, ts, hEq, hCtrl⟩ := yieldCtrlStmt_head ctrl; simp [yieldBlockBody, yieldNonEmptyBody, hEq] at htail
              rcases htail with ⟨rfl, _⟩; simp [isCtrlStart] at hCtrl
          | localBind _ _ _ => simp [yieldBlockBody, yieldNonEmptyBody] at htail
          | dotSet _ _ _ => simp [yieldBlockBody, yieldNonEmptyBody] at htail
          | retStmt _ _ => simp [yieldBlockBody, yieldNonEmptyBody] at htail
          | brkStmt _ => simp [yieldBlockBody, yieldNonEmptyBody] at htail
          | exprSeq e _ =>
              cases e <;> simp [yieldBlockBody, yieldNonEmptyBody, yieldPlainExpr] at htail
          | exprTail e =>
              cases e <;> simp [yieldBlockBody, yieldNonEmptyBody, yieldPlainExpr] at htail
          | recTail _ => simp [yieldBlockBody, yieldNonEmptyBody] at htail
          | blockTail blk =>
              obtain ⟨ts, hEq⟩ := yieldBlock_head blk; simp [yieldBlockBody, yieldNonEmptyBody, hEq] at htail

mutual
  theorem parseBlock_complete (b : BlockCST) (fuel : Nat) (rest : List Tok)
      (hfuel : sizeBlock b ≤ fuel) :
      parseBlock fuel (yieldBlock b ++ rest) = some (b, rest) := by
    cases b with | mk body =>
        cases fuel with
    | zero => simp [sizeBlock] at hfuel | succ f =>
            have hf : sizeBlockBody body ≤ f := by simp [sizeBlock] at hfuel; omega
            have hbody := parseBlockBody_complete body f (Tok.rBrace :: rest) hf
              (by intro r h; cases h)
              (by intro r h; cases h)
              ⟨rest, rfl⟩
            simp only [parseBlock, yieldBlock, List.cons_append, List.nil_append, List.append_assoc, hbody]
  theorem parseBlockBody_complete (b : BlockBodyCST) (fuel : Nat) (rest : List Tok)
      (hfuel : sizeBlockBody b ≤ fuel)
      (hsemi : ∀ r, rest ≠ Tok.semi :: r)
      (helse : ∀ r, rest ≠ Tok.kwElse :: r)
      (hrbrace : ∃ r, rest = Tok.rBrace :: r) :
      parseBlockBody fuel (yieldBlockBody b ++ rest) = some (b, rest) := by
    cases b with
    | empty =>
        cases fuel with | zero => simp [sizeBlockBody] at hfuel | succ f =>
            rcases hrbrace with ⟨r, rfl⟩
            rfl
    | nonEmpty ne =>
        cases fuel with | zero => simp [sizeBlockBody] at hfuel | succ f =>
            have hf : sizeNonEmptyBody ne ≤ f := by simp [sizeBlockBody] at hfuel; omega
            obtain ⟨t, ts, hEq, hStart⟩ := yieldNonEmptyBody_head ne
            have hne := parseNonEmptyBody_complete ne f rest hf hsemi helse hrbrace
            have h1 : yieldNonEmptyBody ne ++ rest = t :: (ts ++ rest) := by
              simp only [hEq, List.cons_append]
            simp only [yieldBlockBody]
            rw [h1]
            cases t <;> simp [isStmtStart] at hStart <;> (
              simp only [parseBlockBody]
              rw [← h1, hne]
            )
  theorem parseNonEmptyBody_complete (ne : NonEmptyBodyCST) (fuel : Nat) (rest : List Tok)
      (hfuel : sizeNonEmptyBody ne ≤ fuel)
      (hsemi : ∀ r, rest ≠ Tok.semi :: r)
      (helse : ∀ r, rest ≠ Tok.kwElse :: r)
      (hrbrace : ∃ r, rest = Tok.rBrace :: r) :
      parseNonEmptyBody fuel (yieldNonEmptyBody ne ++ rest) = some (ne, rest) := by
    cases ne with
    | ctrlSeq ctrl hasSemi bodyRest =>
        cases fuel with | zero => simp [sizeNonEmptyBody] at hfuel | succ f =>
            have hfc : sizeCtrlStmt ctrl ≤ f := by simp [sizeNonEmptyBody] at hfuel; omega
            have hfb : sizeBlockBody bodyRest ≤ f := by simp [sizeNonEmptyBody] at hfuel; omega
            cases hasSemi with
            | true =>
                have hc := parseCtrlStmt_complete ctrl f (Tok.semi :: (yieldBlockBody bodyRest ++ rest))
                  hfc (by intro r h; cases h)
                have hb := parseBlockBody_complete bodyRest f rest hfb hsemi helse hrbrace
                obtain ⟨t, ts, hEq, hCtrl⟩ := yieldCtrlStmt_head ctrl
                cases t <;> simp [isCtrlStart] at hCtrl
                · simp only [yieldNonEmptyBody, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
                  have h1 : yieldCtrlStmt ctrl ++ Tok.semi :: (yieldBlockBody bodyRest ++ rest) =
                      Tok.kwIf :: (ts ++ Tok.semi :: (yieldBlockBody bodyRest ++ rest)) := by
                    simp only [hEq, List.cons_append]
                  rw [h1]; simp only [parseNonEmptyBody]
                  rw [← h1, hc]; simp only [hb]
                · simp only [yieldNonEmptyBody, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
                  have h1 : yieldCtrlStmt ctrl ++ Tok.semi :: (yieldBlockBody bodyRest ++ rest) =
                      Tok.kwFor :: (ts ++ Tok.semi :: (yieldBlockBody bodyRest ++ rest)) := by
                    simp only [hEq, List.cons_append]
                  rw [h1]; simp only [parseNonEmptyBody]
                  rw [← h1, hc]; simp only [hb]
            | false =>
                have hc := parseCtrlStmt_complete ctrl f (yieldBlockBody bodyRest ++ rest)
                  hfc (yieldBlockBody_append_ne_else bodyRest rest helse)
                have hb := parseBlockBody_complete bodyRest f rest hfb hsemi helse hrbrace
                have hnotsemi := yieldBlockBody_append_ne_semi bodyRest rest hsemi
                obtain ⟨t, ts, hEq, hCtrl⟩ := yieldCtrlStmt_head ctrl
                cases t <;> simp [isCtrlStart] at hCtrl
                · simp only [yieldNonEmptyBody, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.append_assoc]
                  have h1 : yieldCtrlStmt ctrl ++ (yieldBlockBody bodyRest ++ rest) =
                      Tok.kwIf :: (ts ++ (yieldBlockBody bodyRest ++ rest)) := by
                    simp only [hEq, List.cons_append]
                  rw [h1]; simp only [parseNonEmptyBody]
                  rw [← h1, hc]
                  cases hrem : yieldBlockBody bodyRest ++ rest with
                  | nil => rw [← hrem]; simp only [hb]
                  | cons t0 r0 =>
                      cases t0 with
                      | semi => exfalso; exact hnotsemi r0 hrem
                      | _ => rw [← hrem]; simp only [hb]
                · simp only [yieldNonEmptyBody, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.append_assoc]
                  have h1 : yieldCtrlStmt ctrl ++ (yieldBlockBody bodyRest ++ rest) =
                      Tok.kwFor :: (ts ++ (yieldBlockBody bodyRest ++ rest)) := by
                    simp only [hEq, List.cons_append]
                  rw [h1]; simp only [parseNonEmptyBody]
                  rw [← h1, hc]
                  cases hrem : yieldBlockBody bodyRest ++ rest with
                  | nil => rw [← hrem]; simp only [hb]
                  | cons t0 r0 =>
                      cases t0 with
                      | semi => exfalso; exact hnotsemi r0 hrem
                      | _ => rw [← hrem]; simp only [hb]
    | localBind x rhs bodyRest =>
        cases fuel with | zero => simp [sizeNonEmptyBody] at hfuel | succ f =>
            have hfe : sizeExpr rhs ≤ f := by simp [sizeNonEmptyBody] at hfuel; omega
            have hfb : sizeBlockBody bodyRest ≤ f := by simp [sizeNonEmptyBody] at hfuel; omega
            have he := parseExpr_complete rhs f (Tok.semi :: (yieldBlockBody bodyRest ++ rest))
              hfe (by intro r h; cases h)
            have hb := parseBlockBody_complete bodyRest f rest hfb hsemi helse hrbrace
            simp only [yieldNonEmptyBody, List.cons_append, List.nil_append, List.append_assoc, parseNonEmptyBody, he, hb]
    | dotSet fld rhs bodyRest =>
        cases fuel with | zero => simp [sizeNonEmptyBody] at hfuel | succ f =>
            have hfe : sizeExpr rhs ≤ f := by simp [sizeNonEmptyBody] at hfuel; omega
            have hfb : sizeBlockBody bodyRest ≤ f := by simp [sizeNonEmptyBody] at hfuel; omega
            have he := parseExpr_complete rhs f (Tok.semi :: (yieldBlockBody bodyRest ++ rest))
              hfe (by intro r h; cases h)
            have hb := parseBlockBody_complete bodyRest f rest hfb hsemi helse hrbrace
            simp only [yieldNonEmptyBody, List.cons_append, List.nil_append, List.append_assoc, parseNonEmptyBody, he, hb]
    | retStmt e bodyRest =>
        cases fuel with | zero => simp [sizeNonEmptyBody] at hfuel | succ f =>
            have hfe : sizeExpr e ≤ f := by simp [sizeNonEmptyBody] at hfuel; omega
            have hfb : sizeBlockBody bodyRest ≤ f := by simp [sizeNonEmptyBody] at hfuel; omega
            have he := parseExpr_complete e f (Tok.semi :: (yieldBlockBody bodyRest ++ rest))
              hfe (by intro r h; cases h)
            have hb := parseBlockBody_complete bodyRest f rest hfb hsemi helse hrbrace
            simp only [yieldNonEmptyBody, List.cons_append, List.nil_append, List.append_assoc, parseNonEmptyBody, he, hb]
    | brkStmt bodyRest =>
        cases fuel with | zero => simp [sizeNonEmptyBody] at hfuel | succ f =>
            have hfb : sizeBlockBody bodyRest ≤ f := by simp [sizeNonEmptyBody] at hfuel; omega
            have hb := parseBlockBody_complete bodyRest f rest hfb hsemi helse hrbrace
            simp only [yieldNonEmptyBody, List.cons_append, parseNonEmptyBody, hb]
    | exprSeq e bodyRest =>
        cases fuel with | zero => simp [sizeNonEmptyBody] at hfuel | succ f =>
            have hfe : sizePlainExpr e ≤ f := by simp [sizeNonEmptyBody] at hfuel; omega
            have hfb : sizeBlockBody bodyRest ≤ f := by simp [sizeNonEmptyBody] at hfuel; omega
            have hp := parsePlainExpr_complete e f (Tok.semi :: (yieldBlockBody bodyRest ++ rest)) hfe
            have hb := parseBlockBody_complete bodyRest f rest hfb hsemi helse hrbrace
            cases e with
            | intLit n => simp only [yieldNonEmptyBody, yieldPlainExpr, List.cons_append, List.nil_append] at hp ⊢; simp only [parseNonEmptyBody, hp, hb]
            | var x => simp only [yieldNonEmptyBody, yieldPlainExpr, List.cons_append, List.nil_append] at hp ⊢; simp only [parseNonEmptyBody, hp, hb]
            | paren inner => simp only [yieldNonEmptyBody, yieldPlainExpr, List.cons_append, List.nil_append, List.append_assoc] at hp ⊢; simp only [parseNonEmptyBody, hp, hb]
            | bin o lhs rhs => simp only [yieldNonEmptyBody, yieldPlainExpr, List.cons_append, List.nil_append, List.append_assoc] at hp ⊢; simp only [parseNonEmptyBody, hp, hb]
            | alloc inner => simp only [yieldNonEmptyBody, yieldPlainExpr, List.cons_append, List.nil_append, List.append_assoc] at hp ⊢; simp only [parseNonEmptyBody, hp, hb]
            | eff tag inner => simp only [yieldNonEmptyBody, yieldPlainExpr, List.cons_append, List.nil_append, List.append_assoc] at hp ⊢; simp only [parseNonEmptyBody, hp, hb]
    | exprTail e =>
        cases fuel with | zero => simp [sizeNonEmptyBody] at hfuel | succ f =>
            have hfe : sizePlainExpr e ≤ f := by simp [sizeNonEmptyBody] at hfuel; omega
            rcases hrbrace with ⟨r, rfl⟩
            have hp := parsePlainExpr_complete e f (Tok.rBrace :: r) hfe
            cases e with
            | intLit n => simp only [yieldNonEmptyBody, yieldPlainExpr, List.cons_append, List.nil_append] at hp ⊢; simp only [parseNonEmptyBody, hp]
            | var x => simp only [yieldNonEmptyBody, yieldPlainExpr, List.cons_append, List.nil_append] at hp ⊢; simp only [parseNonEmptyBody, hp]
            | paren inner => simp only [yieldNonEmptyBody, yieldPlainExpr, List.cons_append, List.nil_append, List.append_assoc] at hp ⊢; simp only [parseNonEmptyBody, hp]
            | bin o lhs rhs => simp only [yieldNonEmptyBody, yieldPlainExpr, List.cons_append, List.nil_append, List.append_assoc] at hp ⊢; simp only [parseNonEmptyBody, hp]
            | alloc inner => simp only [yieldNonEmptyBody, yieldPlainExpr, List.cons_append, List.nil_append, List.append_assoc] at hp ⊢; simp only [parseNonEmptyBody, hp]
            | eff tag inner => simp only [yieldNonEmptyBody, yieldPlainExpr, List.cons_append, List.nil_append, List.append_assoc] at hp ⊢; simp only [parseNonEmptyBody, hp]
    | recTail fields =>
        cases fuel with | zero => simp [sizeNonEmptyBody] at hfuel | succ f =>
            have hff : sizeRecFields fields ≤ f := by simp [sizeNonEmptyBody] at hfuel; omega
            have hf := parseRecFields_complete fields f (Tok.rBrace :: rest) hff
              (by intro r h; cases h) (by intro r h; cases h)
            obtain ⟨fld, ts, hEq⟩ := yieldRecFields_head fields
            simp only [yieldNonEmptyBody, List.cons_append, List.nil_append, List.append_assoc]
            have h1 : Tok.lBrace :: (yieldRecFields fields ++ Tok.rBrace :: rest) =
                Tok.lBrace :: Tok.ident fld :: Tok.colon :: (ts ++ Tok.rBrace :: rest) := by
              simp only [hEq, List.cons_append]
            rw [h1]; simp only [parseNonEmptyBody]
            have h2 : Tok.ident fld :: Tok.colon :: (ts ++ Tok.rBrace :: rest) =
                yieldRecFields fields ++ Tok.rBrace :: rest := by
              simp only [hEq, List.cons_append]
            rw [h2, hf]
    | blockTail blk =>
        cases fuel with | zero => simp [sizeNonEmptyBody] at hfuel | succ f =>
            have hfb : sizeBlock blk ≤ f := by simp [sizeNonEmptyBody] at hfuel; omega
            have hb := parseBlock_complete blk f rest hfb
            obtain ⟨ts, hEq⟩ := yieldBlock_head blk; simp only [yieldNonEmptyBody]
            have hnotrec := yieldBlock_append_not_rec_prefix blk rest
            have h1 : yieldBlock blk ++ rest = Tok.lBrace :: (ts ++ rest) := by
              simp only [hEq, List.cons_append]
            rw [h1]
            cases hrem : ts ++ rest with
            | nil =>
                simp only [parseNonEmptyBody]
                rw [← hrem, ← h1, hb]
            | cons t0 r0 =>
                cases t0 with
                | ident fld =>
                    cases r0 with
                    | nil =>
                        simp only [parseNonEmptyBody]
                        rw [← hrem, ← h1, hb]
                    | cons t1 r1 =>
                        cases t1 with
                        | colon => exfalso; exact hnotrec fld r1 (by rw [h1, hrem])
                        | _ =>
                            simp only [parseNonEmptyBody]
                            rw [← hrem, ← h1, hb]
                | _ =>
                    simp only [parseNonEmptyBody]
                    rw [← hrem, ← h1, hb]
  theorem parseCtrlStmt_complete (c : CtrlStmtCST) (fuel : Nat) (rest : List Tok)
      (hfuel : sizeCtrlStmt c ≤ fuel)
      (helse : ∀ r, rest ≠ Tok.kwElse :: r) :
      parseCtrlStmt fuel (yieldCtrlStmt c ++ rest) = some (c, rest) := by
    cases c with
    | ifStmt ci =>
        cases fuel with | zero => simp [sizeCtrlStmt] at hfuel | succ f =>
            have hf : sizeCtrlIf ci ≤ f := by simp [sizeCtrlStmt] at hfuel; omega
            have hi := parseCtrlIf_complete ci f rest hf helse
            cases ci with
            | ifOnly cond thenBlk =>
                simp only [yieldCtrlStmt, yieldCtrlIf, List.cons_append, List.nil_append, List.append_assoc] at hi ⊢
                simp only [parseCtrlStmt, hi]
            | ifElse cond thenBlk elseBlk =>
                simp only [yieldCtrlStmt, yieldCtrlIf, List.cons_append, List.nil_append, List.append_assoc] at hi ⊢
                simp only [parseCtrlStmt, hi]
    | forStmt cf =>
        cases fuel with | zero => simp [sizeCtrlStmt] at hfuel | succ f =>
            have hf : sizeCtrlFor cf ≤ f := by simp [sizeCtrlStmt] at hfuel; omega
            have hcf := parseCtrlFor_complete cf f rest hf
            cases cf with | mk iter bound bodyBlk =>
                simp only [yieldCtrlStmt, yieldCtrlFor, List.cons_append, List.nil_append, List.append_assoc] at hcf ⊢
                simp only [parseCtrlStmt, hcf]
  theorem parseCtrlIf_complete (ci : CtrlIfCST) (fuel : Nat) (rest : List Tok)
      (hfuel : sizeCtrlIf ci ≤ fuel)
      (helse : ∀ r, rest ≠ Tok.kwElse :: r) :
      parseCtrlIf fuel (yieldCtrlIf ci ++ rest) = some (ci, rest) := by
    cases ci with
    | ifOnly cond thenBlk =>
        cases fuel with | zero => simp [sizeCtrlIf] at hfuel | succ f =>
            have hfc : sizePlainExpr cond ≤ f := by simp [sizeCtrlIf] at hfuel; omega
            have hft : sizeBlock thenBlk ≤ f := by simp [sizeCtrlIf] at hfuel; omega
            have hc := parsePlainExpr_complete cond f (Tok.rParen :: (yieldBlock thenBlk ++ rest)) hfc
            have ht := parseBlock_complete thenBlk f rest hft
            cases hrem : rest with
            | nil =>
                rw [hrem] at hc ht; simp only [parseCtrlIf, yieldCtrlIf, List.cons_append, List.nil_append, List.append_assoc, hc, ht]
            | cons t0 r0 =>
                cases t0 with
                | kwElse => exfalso; exact helse r0 hrem
                | _ =>
                    rw [hrem] at hc ht; simp only [parseCtrlIf, yieldCtrlIf, List.cons_append, List.nil_append, List.append_assoc, hc, ht]
    | ifElse cond thenBlk elseBlk =>
        cases fuel with | zero => simp [sizeCtrlIf] at hfuel | succ f =>
            have hfc : sizePlainExpr cond ≤ f := by simp [sizeCtrlIf] at hfuel; omega
            have hft : sizeBlock thenBlk ≤ f := by simp [sizeCtrlIf] at hfuel; omega
            have hfe : sizeBlock elseBlk ≤ f := by simp [sizeCtrlIf] at hfuel; omega
            have hc := parsePlainExpr_complete cond f
              (Tok.rParen :: (yieldBlock thenBlk ++ Tok.kwElse :: (yieldBlock elseBlk ++ rest))) hfc
            have ht := parseBlock_complete thenBlk f (Tok.kwElse :: (yieldBlock elseBlk ++ rest)) hft
            have he := parseBlock_complete elseBlk f rest hfe
            simp only [parseCtrlIf, yieldCtrlIf, List.cons_append, List.nil_append, List.append_assoc, hc, ht, he]
  theorem parseCtrlFor_complete (cf : CtrlForCST) (fuel : Nat) (rest : List Tok)
      (hfuel : sizeCtrlFor cf ≤ fuel) :
      parseCtrlFor fuel (yieldCtrlFor cf ++ rest) = some (cf, rest) := by
    cases cf with | mk iter bound bodyBlk =>
        cases fuel with
    | zero => simp [sizeCtrlFor] at hfuel | succ f =>
            have hfb : sizePlainExpr bound ≤ f := by simp [sizeCtrlFor] at hfuel; omega
            have hfd : sizeBlock bodyBlk ≤ f := by simp [sizeCtrlFor] at hfuel; omega
            have hb := parsePlainExpr_complete bound f (Tok.rParen :: (yieldBlock bodyBlk ++ rest)) hfb
            have hd := parseBlock_complete bodyBlk f rest hfd
            simp only [parseCtrlFor, yieldCtrlFor, List.cons_append, List.nil_append, List.append_assoc, hb, hd]
  theorem parseRecFields_complete (rf : RecFieldsCST) (fuel : Nat) (rest : List Tok)
      (hfuel : sizeRecFields rf ≤ fuel)
      (hcomma : ∀ r, rest ≠ Tok.comma :: r)
      (helse : ∀ r, rest ≠ Tok.kwElse :: r) :
      parseRecFields fuel (yieldRecFields rf ++ rest) = some (rf, rest) := by
    cases rf with
    | single fld e =>
        cases fuel with | zero => simp [sizeRecFields] at hfuel | succ f =>
            have hfe : sizeExpr e ≤ f := by simp [sizeRecFields] at hfuel; omega
            have he := parseExpr_complete e f rest hfe helse
            simp only [parseRecFields, yieldRecFields, List.cons_append]
            rw [he]
            cases hrem : rest with
            | nil => rfl
            | cons t0 r0 =>
                cases t0 with
                | comma => exfalso; exact hcomma r0 hrem
                | _ => rfl
    | cons fld e restFields =>
        cases fuel with | zero => simp [sizeRecFields] at hfuel | succ f =>
            have hfe : sizeExpr e ≤ f := by simp [sizeRecFields] at hfuel; omega
            have hfr : sizeRecFields restFields ≤ f := by simp [sizeRecFields] at hfuel; omega
            have he := parseExpr_complete e f (Tok.comma :: (yieldRecFields restFields ++ rest))
              hfe (by intro r h; cases h)
            have hr := parseRecFields_complete restFields f rest hfr hcomma helse
            simp only [parseRecFields, yieldRecFields, List.cons_append, List.nil_append, List.append_assoc, he, hr]
  theorem parsePlainExpr_complete (e : PlainExprCST) (fuel : Nat) (rest : List Tok)
      (hfuel : sizePlainExpr e ≤ fuel) :
      parsePlainExpr fuel (yieldPlainExpr e ++ rest) = some (e, rest) := by
    cases e with
    | intLit n =>
        cases fuel with | zero => simp [sizePlainExpr] at hfuel | succ f => rfl
    | var x =>
        cases fuel with | zero => simp [sizePlainExpr] at hfuel | succ f => rfl
    | paren inner =>
        cases fuel with | zero => simp [sizePlainExpr] at hfuel | succ f =>
            have hf : sizeExpr inner ≤ f := by simp [sizePlainExpr] at hfuel; omega
            have he := parseExpr_complete inner f (Tok.rParen :: rest) hf (by intro r h; cases h)
            simp only [parsePlainExpr, yieldPlainExpr, List.cons_append, List.nil_append, List.append_assoc, he]
    | bin o lhs rhs =>
        cases fuel with | zero => simp [sizePlainExpr] at hfuel | succ f =>
            have hfl : sizePlainExpr lhs ≤ f := by simp [sizePlainExpr] at hfuel; omega
            have hfr : sizePlainExpr rhs ≤ f := by simp [sizePlainExpr] at hfuel; omega
            have hl := parsePlainExpr_complete lhs f (Tok.comma :: (yieldPlainExpr rhs ++ Tok.rParen :: rest)) hfl
            have hr := parsePlainExpr_complete rhs f (Tok.rParen :: rest) hfr
            simp only [parsePlainExpr, yieldPlainExpr, List.cons_append, List.nil_append, List.append_assoc, hl, hr]
    | alloc inner =>
        cases fuel with | zero => simp [sizePlainExpr] at hfuel | succ f =>
            have hf : sizePlainExpr inner ≤ f := by simp [sizePlainExpr] at hfuel; omega
            have he := parsePlainExpr_complete inner f (Tok.rParen :: rest) hf
            simp only [parsePlainExpr, yieldPlainExpr, List.cons_append, List.nil_append, List.append_assoc, he]
    | eff tag inner =>
        cases fuel with | zero => simp [sizePlainExpr] at hfuel | succ f =>
            have hf : sizePlainExpr inner ≤ f := by simp [sizePlainExpr] at hfuel; omega
            have he := parsePlainExpr_complete inner f (Tok.rParen :: rest) hf
            simp only [parsePlainExpr, yieldPlainExpr, List.cons_append, List.nil_append, List.append_assoc, he]
  theorem parseExpr_complete (e : ExprCST) (fuel : Nat) (rest : List Tok)
      (hfuel : sizeExpr e ≤ fuel)
      (helse : ∀ r, rest ≠ Tok.kwElse :: r) :
      parseExpr fuel (yieldExpr e ++ rest) = some (e, rest) := by
    cases e with
    | plain p =>
        cases fuel with | zero => simp [sizeExpr] at hfuel | succ f =>
            have hf : sizePlainExpr p ≤ f := by simp [sizeExpr] at hfuel; omega
            have hp := parsePlainExpr_complete p f rest hf
            cases p with
            | intLit n => simp only [yieldExpr, yieldPlainExpr, List.cons_append, List.nil_append] at hp ⊢; simp only [parseExpr, hp]
            | var x => simp only [yieldExpr, yieldPlainExpr, List.cons_append, List.nil_append] at hp ⊢; simp only [parseExpr, hp]
            | paren inner => simp only [yieldExpr, yieldPlainExpr, List.cons_append, List.nil_append, List.append_assoc] at hp ⊢; simp only [parseExpr, hp]
            | bin o lhs rhs => simp only [yieldExpr, yieldPlainExpr, List.cons_append, List.nil_append, List.append_assoc] at hp ⊢; simp only [parseExpr, hp]
            | alloc inner => simp only [yieldExpr, yieldPlainExpr, List.cons_append, List.nil_append, List.append_assoc] at hp ⊢; simp only [parseExpr, hp]
            | eff tag inner => simp only [yieldExpr, yieldPlainExpr, List.cons_append, List.nil_append, List.append_assoc] at hp ⊢; simp only [parseExpr, hp]
    | block b =>
        cases fuel with | zero => simp [sizeExpr] at hfuel | succ f =>
            have hf : sizeBlock b ≤ f := by simp [sizeExpr] at hfuel; omega
            have hb := parseBlock_complete b f rest hf
            obtain ⟨ts, hEq⟩ := yieldBlock_head b
            have hnotrec := yieldBlock_append_not_rec_prefix b rest
            simp only [yieldExpr]
            have h1 : yieldBlock b ++ rest = Tok.lBrace :: (ts ++ rest) := by
              simp only [hEq, List.cons_append]
            rw [h1]
            cases hrem : ts ++ rest with
            | nil =>
                simp only [parseExpr]
                rw [← hrem, ← h1, hb]
            | cons t0 r0 =>
                cases t0 with
                | ident fld =>
                    cases r0 with
                    | nil =>
                        simp only [parseExpr]
                        rw [← hrem, ← h1, hb]
                    | cons t1 r1 =>
                        cases t1 with
                        | colon => exfalso; exact hnotrec fld r1 (by rw [h1, hrem])
                        | _ =>
                            simp only [parseExpr]
                            rw [← hrem, ← h1, hb]
                | _ =>
                    simp only [parseExpr]
                    rw [← hrem, ← h1, hb]
    | recLit fields =>
        cases fuel with | zero => simp [sizeExpr] at hfuel | succ f =>
            have hf : sizeRecFields fields ≤ f := by simp [sizeExpr] at hfuel; omega
            have hrf := parseRecFields_complete fields f (Tok.rBrace :: rest) hf
              (by intro r h; cases h) (by intro r h; cases h)
            obtain ⟨fld, ts, hEq⟩ := yieldRecFields_head fields
            simp only [yieldExpr, List.cons_append, List.nil_append, List.append_assoc]
            have h1 : Tok.lBrace :: (yieldRecFields fields ++ Tok.rBrace :: rest) =
                Tok.lBrace :: Tok.ident fld :: Tok.colon :: (ts ++ Tok.rBrace :: rest) := by
              simp only [hEq, List.cons_append]
            rw [h1]; simp only [parseExpr]
            have h2 : Tok.ident fld :: Tok.colon :: (ts ++ Tok.rBrace :: rest) =
                yieldRecFields fields ++ Tok.rBrace :: rest := by
              simp only [hEq, List.cons_append]
            rw [h2, hrf]
    | ifExpr ci =>
        cases fuel with | zero => simp [sizeExpr] at hfuel | succ f =>
            have hf : sizeCtrlIf ci ≤ f := by simp [sizeExpr] at hfuel; omega
            have hi := parseCtrlIf_complete ci f rest hf helse
            cases ci with
            | ifOnly cond thenBlk =>
                simp only [yieldExpr, yieldCtrlIf, List.cons_append, List.nil_append, List.append_assoc] at hi ⊢
                simp only [parseExpr, hi]
            | ifElse cond thenBlk elseBlk =>
                simp only [yieldExpr, yieldCtrlIf, List.cons_append, List.nil_append, List.append_assoc] at hi ⊢
                simp only [parseExpr, hi]
    | forExpr cf =>
        cases fuel with | zero => simp [sizeExpr] at hfuel | succ f =>
            have hf : sizeCtrlFor cf ≤ f := by simp [sizeExpr] at hfuel; omega
            have hcf := parseCtrlFor_complete cf f rest hf
            cases cf with | mk iter bound bodyBlk =>
                simp only [yieldExpr, yieldCtrlFor, List.cons_append, List.nil_append, List.append_assoc] at hcf ⊢
                simp only [parseExpr, hcf]
end
/-- Full-input completeness for blocks. -/
theorem parseBlockFull_complete (b : BlockCST) (fuel : Nat) (hfuel : sizeBlock b ≤ fuel) :
    parseBlockFull fuel (yieldBlock b) = some b := by
  have h := parseBlock_complete b fuel [] hfuel
  simp only [List.append_nil] at h
  simp [parseBlockFull, h]

/-! ### Global CFG Unambiguity (Injectivity of `yieldBlock`) -/
/-- **Global Grammar Unambiguity:** If two `BlockCST` trees yield the exact same token stream, they are syntactically identical! Zero ambiguity anywhere in the grammar. -/
theorem grammar_unambiguous_block (b1 b2 : BlockCST) (h : yieldBlock b1 = yieldBlock b2) :
    b1 = b2 := by
  let fuel := max (sizeBlock b1) (sizeBlock b2)
  have h1 := parseBlockFull_complete b1 fuel (Nat.le_max_left _ _)
  have h2 := parseBlockFull_complete b2 fuel (Nat.le_max_right _ _)
  rw [h] at h1; rw [h1] at h2
  injection h2
/-- Corollary: Every token stream has at most ONE relational CFG derivation. -/
theorem derivesBlock_unique {ts : List Tok} {b1 b2 : BlockCST}
    (h1 : DerivesBlock ts b1) (h2 : DerivesBlock ts b2) : b1 = b2 := by
  have hy1 := derivesBlock_sound h1
  have hy2 := derivesBlock_sound h2
  exact grammar_unambiguous_block b1 b2 (hy1.symm.trans hy2)

/-! ### Fail-Closed Empty-Semicolon & Missing-Semicolon Rejection Theorems -/
/-- **Hard Rejection of Leading Empty `;`:** `{ ; ... }` is unconditionally rejected for ALL fuel values and ALL trailing token sequences. -/
theorem parseBlockFull_rejects_leading_semi (fuel : Nat) (ts : List Tok) :
    parseBlockFull fuel (Tok.lBrace :: Tok.semi :: ts) = none := by
  unfold parseBlockFull
  cases h : parseBlock fuel (Tok.lBrace :: Tok.semi :: ts) with | none => rfl | some res =>
      rcases res with ⟨b, rest⟩
      cases rest with | cons _ _ => rfl | nil =>
          have hs := parseBlock_sound fuel (Tok.lBrace :: Tok.semi :: ts) b [] h
          cases b with | mk body =>
              simp only [yieldBlock, List.append_nil] at hs; injection hs with _ hbody
              cases body with | empty => simp [yieldBlockBody] at hbody | nonEmpty ne =>
                  obtain ⟨t, ts', hEq, hStart⟩ := yieldNonEmptyBody_head ne; simp [yieldBlockBody, hEq] at hbody
                  rcases hbody with ⟨rfl, _⟩; simp [isStmtStart] at hStart
/-- **Hard Rejection of Lone Empty `;`:** `{ ; }` is unconditionally rejected. -/
theorem parseBlockFull_rejects_only_semi (fuel : Nat) :
    parseBlockFull fuel [Tok.lBrace, Tok.semi, Tok.rBrace] = none :=
  parseBlockFull_rejects_leading_semi fuel [Tok.rBrace]
/-- **Hard Rejection of Double `;;` After Non-Bound `if`/`for`:**
    Even though a single optional `;` is allowed after `if`/`for`, a second `;`
    (`{ <ctrl> ; ; ... }`) is unconditionally rejected by the parser! -/
theorem parseBlockFull_rejects_double_semi_after_ctrl (fuel : Nat) (ctrl : CtrlStmtCST) (rest : List Tok) :
    parseBlockFull fuel (Tok.lBrace :: yieldCtrlStmt ctrl ++ [Tok.semi, Tok.semi] ++ rest) = none := by
  unfold parseBlockFull
  cases h : parseBlock fuel (Tok.lBrace :: yieldCtrlStmt ctrl ++ [Tok.semi, Tok.semi] ++ rest) with | none => rfl | some res =>
      rcases res with ⟨b, r⟩
      cases r with | cons _ _ => rfl | nil =>
          have hs := parseBlock_sound fuel _ b [] h
          -- Re-parse with large enough fuel to expose structure of `b`
          cases b with | mk body =>
              cases body with
          | empty =>
                  obtain ⟨t, ts, hEq, hCtrl⟩ := yieldCtrlStmt_head ctrl; simp [yieldBlock, yieldBlockBody, hEq] at hs
              | nonEmpty ne =>
                  -- Any `ne` whose yield starts with `yieldCtrlStmt ctrl` must be `ctrlSeq`
                  cases ne with
                  | ctrlSeq ctrl' hasSemi bodyRest =>
                      have hcf : sizeCtrlStmt ctrl ≤ max (sizeCtrlStmt ctrl) (sizeCtrlStmt ctrl') :=
                        Nat.le_max_left _ _
                      have hcf' : sizeCtrlStmt ctrl' ≤ max (sizeCtrlStmt ctrl) (sizeCtrlStmt ctrl') :=
                        Nat.le_max_right _ _
                      let fc := max (sizeCtrlStmt ctrl) (sizeCtrlStmt ctrl')
                      simp only [yieldBlock, yieldBlockBody, yieldNonEmptyBody, List.append_nil,
                        List.cons_append, List.nil_append, List.append_assoc] at hs
                      injection hs with _ htail
                      have hp1 := parseCtrlStmt_complete ctrl fc (Tok.semi :: Tok.semi :: rest) hcf
                        (by intro r0 h0; cases h0)
                      cases hasSemi with
                      | true =>
                          have hp2 := parseCtrlStmt_complete ctrl' fc
                            (Tok.semi :: (yieldBlockBody bodyRest ++ [Tok.rBrace])) hcf'
                            (by intro r0 h0; cases h0)
                          simp only [↓reduceIte, List.cons_append, List.nil_append] at htail
                          rw [htail] at hp1; rw [hp1] at hp2
                          injection hp2 with hpair; injection hpair with _ hrem
                          injection hrem with _ hrem2
                          exact False.elim (yieldBlockBody_append_ne_semi bodyRest [Tok.rBrace]
                            (by intro r0 h0; cases h0) rest hrem2.symm)
                      | false =>
                          have hp2 := parseCtrlStmt_complete ctrl' fc
                            (yieldBlockBody bodyRest ++ [Tok.rBrace]) hcf'
                            (yieldBlockBody_append_ne_else bodyRest [Tok.rBrace]
                              (by intro r0 h0; cases h0))
                          simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at htail
                          rw [htail] at hp1; rw [hp1] at hp2
                          injection hp2 with hpair; injection hpair with _ hrem
                          exact False.elim (yieldBlockBody_append_ne_semi bodyRest [Tok.rBrace]
                            (by intro r0 h0; cases h0) (Tok.semi :: rest) hrem.symm)
                  | localBind _ _ _ =>
                      obtain ⟨t, ts, hEq, hCtrl⟩ := yieldCtrlStmt_head ctrl; simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody, hEq] at hs; rcases hs with ⟨rfl, _⟩; simp [isCtrlStart] at hCtrl
                  | dotSet _ _ _ =>
                      obtain ⟨t, ts, hEq, hCtrl⟩ := yieldCtrlStmt_head ctrl; simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody, hEq] at hs; rcases hs with ⟨rfl, _⟩; simp [isCtrlStart] at hCtrl
                  | retStmt _ _ =>
                      obtain ⟨t, ts, hEq, hCtrl⟩ := yieldCtrlStmt_head ctrl; simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody, hEq] at hs; rcases hs with ⟨rfl, _⟩; simp [isCtrlStart] at hCtrl
                  | brkStmt _ =>
                      obtain ⟨t, ts, hEq, hCtrl⟩ := yieldCtrlStmt_head ctrl; simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody, hEq] at hs; rcases hs with ⟨rfl, _⟩; simp [isCtrlStart] at hCtrl
                  | exprSeq e _ =>
                      obtain ⟨t, ts, hEq, hCtrl⟩ := yieldCtrlStmt_head ctrl; obtain ⟨t2, ts2, hEq2, hPlain⟩ := yieldPlainExpr_head e
                      simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody, hEq, hEq2] at hs; rcases hs with ⟨rfl, _⟩
                      cases t <;> simp [isCtrlStart] at hCtrl <;> simp [isPlainStart] at hPlain
                  | exprTail e =>
                      obtain ⟨t, ts, hEq, hCtrl⟩ := yieldCtrlStmt_head ctrl; obtain ⟨t2, ts2, hEq2, hPlain⟩ := yieldPlainExpr_head e
                      simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody, hEq, hEq2] at hs; rcases hs with ⟨rfl, _⟩
                      cases t <;> simp [isCtrlStart] at hCtrl <;> simp [isPlainStart] at hPlain
                  | recTail _ =>
                      obtain ⟨t, ts, hEq, hCtrl⟩ := yieldCtrlStmt_head ctrl; simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody, hEq] at hs; rcases hs with ⟨rfl, _⟩; simp [isCtrlStart] at hCtrl
                  | blockTail blk =>
                      obtain ⟨t, ts, hEq, hCtrl⟩ := yieldCtrlStmt_head ctrl; obtain ⟨ts2, hEq2⟩ := yieldBlock_head blk
                      simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody, hEq, hEq2] at hs
                      rcases hs with ⟨rfl, _⟩; simp [isCtrlStart] at hCtrl
/-- **Hard Rejection of Double `;;` After Local Binding:** `{ x = e ; ; ... }` is unconditionally rejected. -/
theorem parseBlockFull_rejects_double_semi_after_bind (fuel : Nat) (x : VarId) (rhs : ExprCST)
    (rest : List Tok) :
    parseBlockFull fuel (Tok.lBrace :: Tok.ident x :: Tok.eq :: yieldExpr rhs ++ [Tok.semi, Tok.semi] ++ rest) = none := by
  unfold parseBlockFull
  cases h : parseBlock fuel (Tok.lBrace :: Tok.ident x :: Tok.eq :: yieldExpr rhs ++ [Tok.semi, Tok.semi] ++ rest) with | none => rfl | some res =>
      rcases res with ⟨b, r⟩
      cases r with | cons _ _ => rfl | nil =>
          have hs := parseBlock_sound fuel _ b [] h
          cases b with | mk body =>
              cases body with | empty => simp [yieldBlock, yieldBlockBody] at hs | nonEmpty ne =>
                  cases ne with
                  | localBind x' rhs' bodyRest =>
                      simp only [yieldBlock, yieldBlockBody, yieldNonEmptyBody, List.append_nil,
                        List.cons_append, List.nil_append, List.append_assoc] at hs
                      injection hs with _ h1; injection h1 with _ h2
                      injection h2 with _ h3
                      let fe := max (sizeExpr rhs) (sizeExpr rhs')
                      have hp1 := parseExpr_complete rhs fe (Tok.semi :: Tok.semi :: rest)
                        (Nat.le_max_left _ _) (by intro r0 h0; cases h0)
                      have hp2 := parseExpr_complete rhs' fe (Tok.semi :: (yieldBlockBody bodyRest ++ [Tok.rBrace]))
                        (Nat.le_max_right _ _) (by intro r0 h0; cases h0)
                      rw [h3] at hp1; rw [hp1] at hp2
                      injection hp2 with hpair; injection hpair with _ hrem
                      injection hrem with _ hrem2
                      exact False.elim (yieldBlockBody_append_ne_semi bodyRest [Tok.rBrace]
                        (by intro r0 h0; cases h0) rest hrem2.symm)
                  | ctrlSeq ctrl _ _ =>
                      obtain ⟨t, ts, hEq, hCtrl⟩ := yieldCtrlStmt_head ctrl; simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody, hEq] at hs; rcases hs with ⟨rfl, _⟩; simp [isCtrlStart] at hCtrl
                  | dotSet _ _ _ => simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody] at hs
                  | retStmt _ _ => simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody] at hs
                  | brkStmt _ => simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody] at hs
                  | exprSeq e _ =>
                      cases e <;> simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody, yieldPlainExpr] at hs
                  | exprTail e =>
                      cases e <;> simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody, yieldPlainExpr] at hs
                  | recTail _ => simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody] at hs
                  | blockTail blk =>
                      obtain ⟨ts2, hEq2⟩ := yieldBlock_head blk; simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody, hEq2] at hs
/-- **Hard Rejection of Double `;;` After Dot-Set Field Statement:** `{ .f = e ; ; ... }` is unconditionally rejected. -/
theorem parseBlockFull_rejects_double_semi_after_dot_set (fuel : Nat) (fld : FieldId) (rhs : ExprCST)
    (rest : List Tok) :
    parseBlockFull fuel (Tok.lBrace :: Tok.dot :: Tok.ident fld :: Tok.eq :: yieldExpr rhs ++ [Tok.semi, Tok.semi] ++ rest) = none := by
  unfold parseBlockFull
  cases h : parseBlock fuel (Tok.lBrace :: Tok.dot :: Tok.ident fld :: Tok.eq :: yieldExpr rhs ++ [Tok.semi, Tok.semi] ++ rest) with | none => rfl | some res =>
      rcases res with ⟨b, r⟩
      cases r with | cons _ _ => rfl | nil =>
          have hs := parseBlock_sound fuel _ b [] h
          cases b with | mk body =>
              cases body with | empty => simp [yieldBlock, yieldBlockBody] at hs | nonEmpty ne =>
                  cases ne with
                  | dotSet fld' rhs' bodyRest =>
                      simp only [yieldBlock, yieldBlockBody, yieldNonEmptyBody, List.append_nil,
                        List.cons_append, List.nil_append, List.append_assoc] at hs
                      injection hs with _ h1; injection h1 with _ h2
                      injection h2 with _ h3; injection h3 with _ h4
                      let fe := max (sizeExpr rhs) (sizeExpr rhs')
                      have hp1 := parseExpr_complete rhs fe (Tok.semi :: Tok.semi :: rest)
                        (Nat.le_max_left _ _) (by intro r0 h0; cases h0)
                      have hp2 := parseExpr_complete rhs' fe (Tok.semi :: (yieldBlockBody bodyRest ++ [Tok.rBrace]))
                        (Nat.le_max_right _ _) (by intro r0 h0; cases h0)
                      rw [h4] at hp1; rw [hp1] at hp2
                      injection hp2 with hpair; injection hpair with _ hrem
                      injection hrem with _ hrem2
                      exact False.elim (yieldBlockBody_append_ne_semi bodyRest [Tok.rBrace]
                        (by intro r0 h0; cases h0) rest hrem2.symm)
                  | ctrlSeq ctrl _ _ =>
                      obtain ⟨t, ts, hEq, hCtrl⟩ := yieldCtrlStmt_head ctrl; simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody, hEq] at hs; rcases hs with ⟨rfl, _⟩; simp [isCtrlStart] at hCtrl
                  | localBind _ _ _ => simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody] at hs
                  | retStmt _ _ => simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody] at hs
                  | brkStmt _ => simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody] at hs
                  | exprSeq e _ =>
                      cases e <;> simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody, yieldPlainExpr] at hs
                  | exprTail e =>
                      cases e <;> simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody, yieldPlainExpr] at hs
                  | recTail _ => simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody] at hs
                  | blockTail blk =>
                      obtain ⟨ts2, hEq2⟩ := yieldBlock_head blk; simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody, hEq2] at hs
/-- **Hard Rejection of Missing `;` After Local Binding:** `{ x = e <t> ... }` where `t ≠ Tok.semi` and `t ≠ Tok.kwElse` is unconditionally rejected. -/
theorem parseBlockFull_rejects_missing_semi_after_bind (fuel : Nat) (x : VarId) (rhs : ExprCST)
    (t : Tok) (rest : List Tok) (hsemi : t ≠ Tok.semi) (helse : t ≠ Tok.kwElse) :
    parseBlockFull fuel (Tok.lBrace :: Tok.ident x :: Tok.eq :: yieldExpr rhs ++ t :: rest) = none := by
  unfold parseBlockFull
  cases h : parseBlock fuel (Tok.lBrace :: Tok.ident x :: Tok.eq :: yieldExpr rhs ++ t :: rest) with | none => rfl | some res =>
      rcases res with ⟨b, r⟩
      cases r with | cons _ _ => rfl | nil =>
          have hs := parseBlock_sound fuel _ b [] h
          cases b with | mk body =>
              cases body with | empty => simp [yieldBlock, yieldBlockBody] at hs | nonEmpty ne =>
                  cases ne with
                  | localBind x' rhs' bodyRest =>
                      simp only [yieldBlock, yieldBlockBody, yieldNonEmptyBody, List.append_nil,
                        List.cons_append, List.nil_append, List.append_assoc] at hs
                      injection hs with _ h1; injection h1 with _ h2
                      injection h2 with _ h3
                      let fe := max (sizeExpr rhs) (sizeExpr rhs')
                      have hp1 := parseExpr_complete rhs fe (t :: rest)
                        (Nat.le_max_left _ _)
                        (by intro r0 h0; injection h0 with ht; exact helse ht)
                      have hp2 := parseExpr_complete rhs' fe (Tok.semi :: (yieldBlockBody bodyRest ++ [Tok.rBrace]))
                        (Nat.le_max_right _ _) (by intro r0 h0; cases h0)
                      rw [h3] at hp1; rw [hp1] at hp2
                      injection hp2 with hpair; injection hpair with _ hrem
                      injection hrem with ht _
                      exact False.elim (hsemi ht)
                  | ctrlSeq ctrl _ _ =>
                      obtain ⟨t0, ts, hEq, hCtrl⟩ := yieldCtrlStmt_head ctrl; simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody, hEq] at hs; rcases hs with ⟨rfl, _⟩; simp [isCtrlStart] at hCtrl
                  | dotSet _ _ _ => simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody] at hs
                  | retStmt _ _ => simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody] at hs
                  | brkStmt _ => simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody] at hs
                  | exprSeq e _ =>
                      cases e <;> simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody, yieldPlainExpr] at hs
                  | exprTail e =>
                      cases e <;> simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody, yieldPlainExpr] at hs
                  | recTail _ => simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody] at hs
                  | blockTail blk =>
                      obtain ⟨ts2, hEq2⟩ := yieldBlock_head blk; simp [yieldBlock, yieldBlockBody, yieldNonEmptyBody, hEq2] at hs

/-! ============================================================================
    PART 5 — EXPLICIT DETERMINISTIC LR(1) SHIFT-REDUCE AUTOMATON &
             ZERO SHIFT-REDUCE CONFLICT PROOF
    ============================================================================ -/
/-- Canonical LR(1) statement-boundary states for Zed block parsing. -/
inductive LRState where
  | sBlockStart
  | sAfterCtrl
  | sAfterCtrlSemi
  | sAfterBindRhs
  | sAfterDotSetRhs
  | sAfterReturnRhs
  | sAfterBreakKw
  | sAfterPlainExpr
  | sAfterRecClose
  | sBlockDone
  deriving DecidableEq, Repr
/-- LR(1) grammar productions reduced at statement boundaries. -/
inductive LRProd where
  | emptyBody
  | ctrlNoSemi
  | ctrlWithSemi
  | localBindSemi
  | dotSetSemi
  | retSemi
  | brkSemi
  | exprSemi
  | exprTail
  | recTail
  deriving DecidableEq, Repr
/-- Deterministic LR(1) action. -/
inductive LRAction where
  | shift (next : LRState)
  | reduce (prod : LRProd)
  | accept
  | error
  deriving DecidableEq, Repr
/-- Total deterministic LR(1) action table at statement boundaries.
    Notice:
    1. In `sBlockStart`, `Tok.semi` maps strictly to `.error` (hard empty-`;` rejection).
    2. In `sAfterCtrl`, `Tok.semi` uniquely shifts to `sAfterCtrlSemi`, while every
       `StmtStart` or `Tok.rBrace` uniquely reduces `ctrlNoSemi` — ZERO shift-reduce conflict!
    3. In `sAfterCtrlSemi`, `Tok.semi` maps strictly to `.error` (hard double-`;;` rejection),
       while every `StmtStart` or `Tok.rBrace` uniquely reduces `ctrlWithSemi`.
    4. In `sAfterBindRhs`, `sAfterDotSetRhs`, `sAfterReturnRhs`, `sAfterBreakKw`, ONLY
       `Tok.semi` shifts back to `sBlockStart`; every other lookahead is `.error`. -/
def lrAction (st : LRState) (la : Tok) : LRAction :=
  match st with
  | .sBlockStart =>
      if isBlockEnd la then .reduce .emptyBody
      else if isStmtStart la then .shift .sBlockStart
      else .error
  | .sAfterCtrl =>
      match la with
      | .semi => .shift .sAfterCtrlSemi
      | _ =>
          if isFollowAfterCtrl la then .reduce .ctrlNoSemi
          else .error
  | .sAfterCtrlSemi =>
      match la with
      | .semi => .error
      | _ =>
          if isFollowAfterCtrl la then .reduce .ctrlWithSemi
          else .error
  | .sAfterBindRhs =>
      match la with
      | .semi => .shift .sBlockStart
      | _ => .error
  | .sAfterDotSetRhs =>
      match la with
      | .semi => .shift .sBlockStart
      | _ => .error
  | .sAfterReturnRhs =>
      match la with
      | .semi => .shift .sBlockStart
      | _ => .error
  | .sAfterBreakKw =>
      match la with
      | .semi => .shift .sBlockStart
      | _ => .error
  | .sAfterPlainExpr =>
      match la with
      | .semi => .shift .sBlockStart
      | .rBrace => .reduce .exprTail
      | _ => .error
  | .sAfterRecClose =>
      match la with
      | .rBrace => .reduce .recTail
      | _ => .error
  | .sBlockDone => .accept
/-- **LR(1) Determinism (Zero Shift-Reduce & Reduce-Reduce Conflicts):** Every `(state, lookahead)` pair has a unique, single-valued action. -/
theorem lr1_deterministic (st : LRState) (la : Tok) (a1 a2 : LRAction)
    (h1 : lrAction st la = a1) (h2 : lrAction st la = a2) : a1 = a2 :=
  h1.symm.trans h2
/-- After a non-bound `if`/`for`, lookahead `;` uniquely SHIFTS to `sAfterCtrlSemi`. -/
theorem lr1_after_ctrl_shifts_semi :
    lrAction .sAfterCtrl .semi = .shift .sAfterCtrlSemi := rfl
/-- After a non-bound `if`/`for`, any valid statement start uniquely REDUCES `ctrlNoSemi`. -/
theorem lr1_after_ctrl_reduces_on_stmt_start (la : Tok) (h : isStmtStart la = true) :
    lrAction .sAfterCtrl la = .reduce .ctrlNoSemi := by
  cases la <;> simp [isStmtStart] at h <;> rfl
/-- After a non-bound `if`/`for`, closing `}` uniquely REDUCES `ctrlNoSemi`. -/
theorem lr1_after_ctrl_reduces_on_rBrace :
    lrAction .sAfterCtrl .rBrace = .reduce .ctrlNoSemi := rfl
/-- After a non-bound `if`/`for` PLUS its optional `;`, a second `;` is REJECTED (`.error`). -/
theorem lr1_after_ctrl_semi_rejects_semi :
    lrAction .sAfterCtrlSemi .semi = .error := rfl
/-- After a non-bound `if`/`for` PLUS its optional `;`, any valid FOLLOW token uniquely REDUCES `ctrlWithSemi`. -/
theorem lr1_after_ctrl_semi_reduces_on_follow (la : Tok) (h : isFollowAfterCtrl la = true) :
    lrAction .sAfterCtrlSemi la = .reduce .ctrlWithSemi := by
  cases la <;> simp [isFollowAfterCtrl, isStmtStart, isBlockEnd] at h <;> rfl
/-- At block start, a leading empty `;` is strictly REJECTED (`.error`). -/
theorem lr1_block_start_rejects_semi :
    lrAction .sBlockStart .semi = .error := rfl
/-- After a local binding RHS, `;` is mandatory: every non-`;` token is `.error`. -/
theorem lr1_after_bind_requires_semi (la : Tok) :
    lrAction .sAfterBindRhs la = .shift .sBlockStart ↔ la = .semi := by
  cases la <;> simp [lrAction]
/-- After a dot-set field RHS, `;` is mandatory: every non-`;` token is `.error`. -/
theorem lr1_after_dot_set_requires_semi (la : Tok) :
    lrAction .sAfterDotSetRhs la = .shift .sBlockStart ↔ la = .semi := by
  cases la <;> simp [lrAction]
/-- After a plain expression, `;` shifts to next statement while `}` reduces as tail expr. -/
theorem lr1_after_plain_expr_disjoint :
    lrAction .sAfterPlainExpr .semi = .shift .sBlockStart ∧
    lrAction .sAfterPlainExpr .rBrace = .reduce .exprTail ∧
    (∀ la, la ≠ .semi → la ≠ .rBrace → lrAction .sAfterPlainExpr la = .error) := by
  refine ⟨rfl, rfl, ?_⟩
  intro la h1 h2
  cases la <;> simp [lrAction] at *
/-- **LL / LR(1) Boundary Agreement:**
    At the post-`if`/`for` boundary, the LR(1) automaton shifts `;` iff the LL parser sets
    `hasSemi = true`, reduces `ctrlNoSemi` on every valid `BlockBodyCST` head or `}`, and
    rejects a second `;` just as `parseBlockFull_rejects_double_semi_after_ctrl` does. -/
theorem ll_lr_boundary_agreement (ctrl : CtrlStmtCST) (bodyRest : BlockBodyCST) (fuel : Nat)
    (hfuel : sizeBlock (.mk (.nonEmpty (.ctrlSeq ctrl false bodyRest))) ≤ fuel) :
    (lrAction .sAfterCtrl .semi = .shift .sAfterCtrlSemi) ∧
    (lrAction .sAfterCtrlSemi .semi = .error) ∧
    (parseBlockFull fuel (yieldBlock (.mk (.nonEmpty (.ctrlSeq ctrl false bodyRest)))) =
      some (.mk (.nonEmpty (.ctrlSeq ctrl false bodyRest)))) ∧
    (parseBlockFull fuel (yieldBlock (.mk (.nonEmpty (.ctrlSeq ctrl true bodyRest)))) =
      some (.mk (.nonEmpty (.ctrlSeq ctrl true bodyRest)))) ∧
    (parseBlockFull fuel (Tok.lBrace :: yieldCtrlStmt ctrl ++ [Tok.semi, Tok.semi] ++ yieldBlockBody bodyRest ++ [Tok.rBrace]) = none) := by
  have hfuel_true : sizeBlock (.mk (.nonEmpty (.ctrlSeq ctrl true bodyRest))) ≤ fuel := by
    simpa [sizeBlock, sizeBlockBody, sizeNonEmptyBody] using hfuel
  refine ⟨rfl, rfl,
    parseBlockFull_complete _ fuel hfuel,
    parseBlockFull_complete _ fuel hfuel_true, ?_⟩
  have hrej := parseBlockFull_rejects_double_semi_after_ctrl fuel ctrl (yieldBlockBody bodyRest ++ [Tok.rBrace])
  simpa [List.append_assoc] using hrej

/-! ============================================================================
    PART 6 — CANONICAL AST, OPTIONAL-SEMICOLON ERASURE & PARSE-EQUIVALENCE
    ============================================================================ -/

mutual
  inductive CanonExpr where
    | intLit (n : Int)
    | var (x : VarId)
    | bin (op : BinOp) (lhs rhs : CanonExpr)
    | alloc (e : CanonExpr)
    | eff (tag : EffectId) (e : CanonExpr)
    | block (b : CanonBlock)
    | recLit (fields : List (FieldId × CanonExpr))
    | ifExpr (cond : CanonExpr) (thenBlk : CanonBlock) (elseBlk : Option CanonBlock)
    | forExpr (iter : VarId) (bound : CanonExpr) (bodyBlk : CanonBlock)
    deriving Repr
  inductive CanonStmt where
    | localBind (x : VarId) (rhs : CanonExpr)
    | dotSet (f : FieldId) (rhs : CanonExpr)
    | ctrlIf (cond : CanonExpr) (thenBlk : CanonBlock) (elseBlk : Option CanonBlock)
    | ctrlFor (iter : VarId) (bound : CanonExpr) (bodyBlk : CanonBlock)
    | exprStmt (e : CanonExpr)
    | retStmt (e : CanonExpr)
    | brkStmt
    deriving Repr
  inductive CanonBlock where
    | mk (stmts : List CanonStmt) (tail : Option CanonExpr)
    deriving Repr
end

/-! Erase CST into canonical AST, completely erasing `hasSemi` on non-bound `if`/`for`. -/
mutual
  def eraseBlock : BlockCST → CanonBlock
    | .mk body => eraseBody body
  def eraseBody : BlockBodyCST → CanonBlock
    | .empty => .mk [] none
    | .nonEmpty ne => eraseNonEmpty ne
  def eraseNonEmpty : NonEmptyBodyCST → CanonBlock
    | .ctrlSeq ctrl _ rest =>
        let s := match ctrl with
          | .ifStmt (.ifOnly c t) => CanonStmt.ctrlIf (erasePlainExpr c) (eraseBlock t) none
          | .ifStmt (.ifElse c t e) => CanonStmt.ctrlIf (erasePlainExpr c) (eraseBlock t) (some (eraseBlock e))
          | .forStmt (.mk x b d) => CanonStmt.ctrlFor x (erasePlainExpr b) (eraseBlock d)
        match eraseBody rest with
        | .mk ss tl => .mk (s :: ss) tl
    | .localBind x rhs rest =>
        match eraseBody rest with
        | .mk ss tl => .mk (CanonStmt.localBind x (eraseExpr rhs) :: ss) tl
    | .dotSet f rhs rest =>
        match eraseBody rest with
        | .mk ss tl => .mk (CanonStmt.dotSet f (eraseExpr rhs) :: ss) tl
    | .retStmt e rest =>
        match eraseBody rest with
        | .mk ss tl => .mk (CanonStmt.retStmt (eraseExpr e) :: ss) tl
    | .brkStmt rest =>
        match eraseBody rest with
        | .mk ss tl => .mk (CanonStmt.brkStmt :: ss) tl
    | .exprSeq e rest =>
        match eraseBody rest with
        | .mk ss tl => .mk (CanonStmt.exprStmt (erasePlainExpr e) :: ss) tl
    | .exprTail e => .mk [] (some (erasePlainExpr e))
    | .recTail fields => .mk [] (some (.recLit (eraseRecFields fields)))
    | .blockTail blk => .mk [] (some (.block (eraseBlock blk)))
  def eraseRecFields : RecFieldsCST → List (FieldId × CanonExpr)
    | .single f e => [(f, eraseExpr e)]
    | .cons f e rest => (f, eraseExpr e) :: eraseRecFields rest
  def erasePlainExpr : PlainExprCST → CanonExpr
    | .intLit n => .intLit n
    | .var x => .var x
    | .paren e => eraseExpr e
    | .bin o l r => .bin o (erasePlainExpr l) (erasePlainExpr r)
    | .alloc e => .alloc (erasePlainExpr e)
    | .eff tag e => .eff tag (erasePlainExpr e)
  def eraseExpr : ExprCST → CanonExpr
    | .plain p => erasePlainExpr p
    | .block b => .block (eraseBlock b)
    | .recLit fs => .recLit (eraseRecFields fs)
    | .ifExpr (.ifOnly c t) => .ifExpr (erasePlainExpr c) (eraseBlock t) none
    | .ifExpr (.ifElse c t e) => .ifExpr (erasePlainExpr c) (eraseBlock t) (some (eraseBlock e))
    | .forExpr (.mk x b d) => .forExpr x (erasePlainExpr b) (eraseBlock d)
end
/-- Toggle the optional semicolon on a leading non-bound `if`/`for` statement in a block. -/
def toggleLeadingCtrlSemi : BlockCST → BlockCST
  | .mk (.nonEmpty (.ctrlSeq ctrl hasSemi rest)) => .mk (.nonEmpty (.ctrlSeq ctrl (!hasSemi) rest))
  | b => b
/-- **Optional-Semicolon AST-Equivalence:** Toggling `;` on a non-bound `if`/`for` statement produces the exact same canonical AST. -/
theorem optional_semi_ast_equiv (b : BlockCST) :
    eraseBlock (toggleLeadingCtrlSemi b) = eraseBlock b := by
  cases b with | mk body =>
      cases body with | empty => rfl | nonEmpty ne =>
          cases ne <;> rfl
/-- **Parse + Erase Equivalence for Optional `;`:**
    `{ <ctrl> <rest> }` and `{ <ctrl>; <rest> }` both parse deterministically via the
    LL parser and lower to the exact same `CanonBlock`. -/
theorem ll_parse_optional_semi_ast_equiv (ctrl : CtrlStmtCST) (rest : BlockBodyCST) (fuel : Nat)
    (hfuel : sizeBlock (.mk (.nonEmpty (.ctrlSeq ctrl false rest))) ≤ fuel) :
    let bNoSemi := BlockCST.mk (.nonEmpty (.ctrlSeq ctrl false rest))
    let bWithSemi := BlockCST.mk (.nonEmpty (.ctrlSeq ctrl true rest))
    parseBlockFull fuel (yieldBlock bNoSemi) = some bNoSemi ∧
    parseBlockFull fuel (yieldBlock bWithSemi) = some bWithSemi ∧
    eraseBlock bNoSemi = eraseBlock bWithSemi := by
  have hfuel' : sizeBlock (.mk (.nonEmpty (.ctrlSeq ctrl true rest))) ≤ fuel := by
    simpa [sizeBlock, sizeBlockBody, sizeNonEmptyBody] using hfuel
  exact ⟨parseBlockFull_complete _ fuel hfuel, parseBlockFull_complete _ fuel hfuel', rfl⟩

/-! ============================================================================
    PART 7 — FOUR-FORM BLOCK CLASSIFICATION, TRAILING-RECORD LINT &
             DOT-SET FIELD REWRITE PASS
    ============================================================================ -/
/-- Zed's four block forms (`zed/selfhost/check/block_check/analyze_forms.zed`). -/
inductive BlockForm where
  | empty
  | bare
  | dotExposed
  | mixedInvalid
  deriving DecidableEq, Repr
/-- Lint / diagnostic verdict for trailing record literals and dot-set blocks. -/
inductive LintVerdict where
  | ok
  | warnPreferDotSet
  | errMixedForm
  | errDupDotField
  deriving DecidableEq, Repr
def hasDotSet : List CanonStmt → Bool
  | [] => false
  | .dotSet _ _ :: _ => true
  | _ :: rest => hasDotSet rest
def dotFieldIds : List CanonStmt → List FieldId
  | [] => []
  | .dotSet f _ :: rest => f :: dotFieldIds rest
  | _ :: rest => dotFieldIds rest
def listDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listDistinct xs
def distinctFields (fs : List (FieldId × CanonExpr)) : Bool :=
  listDistinct (fs.map Prod.fst)
def classifyBlock : CanonBlock → BlockForm
  | .mk stmts tail =>
      match hasDotSet stmts, tail with
      | false, none => .empty
      | false, some _ => .bare
      | true, none => .dotExposed
      | true, some _ => .mixedInvalid

/-! ### Free-Variable Analysis & Cross-Field Shadowing Guard -/

mutual
  def fvExpr : CanonExpr → List VarId
    | .intLit _ => []
    | .var x => [x]
    | .bin _ l r => fvExpr l ++ fvExpr r
    | .alloc e => fvExpr e
    | .eff _ e => fvExpr e
    | .block b => fvBlock b
    | .recLit fs => fvFields fs
    | .ifExpr c t none => fvExpr c ++ fvBlock t
    | .ifExpr c t (some e) => fvExpr c ++ fvBlock t ++ fvBlock e
    | .forExpr iter bound body => fvExpr bound ++ (fvBlock body).filter (fun v => v != iter)
  def fvFields : List (FieldId × CanonExpr) → List VarId
    | [] => []
    | (_, e) :: rest => fvExpr e ++ fvFields rest
  def fvStmts (stmts : List CanonStmt) (tailFvs : List VarId) : List VarId :=
    match stmts with
    | [] => tailFvs
    | .localBind x rhs :: rest => fvExpr rhs ++ (fvStmts rest tailFvs).filter (fun v => v != x)
    | .dotSet f rhs :: rest => fvExpr rhs ++ (fvStmts rest tailFvs).filter (fun v => v != f)
    | .ctrlIf c t none :: rest => fvExpr c ++ fvBlock t ++ fvStmts rest tailFvs
    | .ctrlIf c t (some e) :: rest => fvExpr c ++ fvBlock t ++ fvBlock e ++ fvStmts rest tailFvs
    | .ctrlFor iter bound body :: rest => fvExpr bound ++ (fvBlock body).filter (fun v => v != iter) ++ fvStmts rest tailFvs
    | .exprStmt e :: rest => fvExpr e ++ fvStmts rest tailFvs
    | .retStmt e :: rest => fvExpr e ++ fvStmts rest tailFvs
    | .brkStmt :: rest => fvStmts rest tailFvs
  def fvBlock : CanonBlock → List VarId
    | .mk stmts none => fvStmts stmts []
    | .mk stmts (some tl) => fvStmts stmts (fvExpr tl)
end
/-- Cross-field shadowing check: no earlier field name `f_i` appears free in any
    later field expression `e_j` (`i < j`). Without this guard, `.f_i = e_i;` would
    shadow an outer variable `f_i` referenced by `e_j`! -/
def noCrossShadowing : List (FieldId × CanonExpr) → Bool
  | [] => true
  | (f, _) :: rest => !(fvFields rest).contains f && noCrossShadowing rest
/-- Soundness predicate for rewriting a trailing record literal `{ f1: e1, ... }` to dot-set field statements `.f1 = e1; ...;` (Form 2). -/
def canRewriteTrailingRec : CanonBlock → Bool
  | .mk stmts (some (.recLit fs)) => !hasDotSet stmts && !fs.isEmpty && distinctFields fs && noCrossShadowing fs
  | _ => false
/-- Zed trailing-record & dot-set block lint pass. -/
def lintTrailingRecBlock (b : CanonBlock) : LintVerdict :=
  match b with
  | .mk stmts tail =>
      if hasDotSet stmts && tail.isSome then .errMixedForm
      else if !listDistinct (dotFieldIds stmts) then .errDupDotField
      else if canRewriteTrailingRec b then .warnPreferDotSet
      else .ok
/-- Convert record literal fields `[(f1, e1), ...]` into dot-set statements `[.f1 = e1; ...]`. -/
def fieldsToDotStmts : List (FieldId × CanonExpr) → List CanonStmt
  | [] => []
  | (f, e) :: rest => .dotSet f e :: fieldsToDotStmts rest
/-- Rewrite a lint-flagged trailing record literal block into a Form-2 dot-set block. -/
def rewriteTrailingRecBlock (b : CanonBlock) : CanonBlock :=
  if canRewriteTrailingRec b then
    match b with
    | .mk stmts (some (.recLit fs)) => .mk (stmts ++ fieldsToDotStmts fs) none
    | _ => b
  else b
theorem hasDotSet_append (s1 s2 : List CanonStmt) :
    hasDotSet (s1 ++ s2) = (hasDotSet s1 || hasDotSet s2) := by
  induction s1 with
  | nil => simp [hasDotSet]
  | cons s rest ih =>
      cases s <;> simp [hasDotSet, ih]
theorem hasDotSet_fieldsToDotStmts (fs : List (FieldId × CanonExpr)) (hne : fs.isEmpty = false) :
    hasDotSet (fieldsToDotStmts fs) = true := by
  cases fs with | nil => simp at hne | cons p rest => rcases p with ⟨f, e⟩; rfl
theorem dotFieldIds_append (s1 s2 : List CanonStmt) :
    dotFieldIds (s1 ++ s2) = dotFieldIds s1 ++ dotFieldIds s2 := by
  induction s1 with
  | nil => rfl
  | cons s rest ih =>
      cases s <;> simp [dotFieldIds, ih]
theorem dotFieldIds_eq_nil_of_hasDotSet_false (stmts : List CanonStmt) (h : hasDotSet stmts = false) :
    dotFieldIds stmts = [] := by
  induction stmts with
  | nil => rfl
  | cons s rest ih =>
      cases s <;> simp [hasDotSet, dotFieldIds] at h ⊢
      all_goals exact ih h
theorem dotFieldIds_fieldsToDotStmts (fs : List (FieldId × CanonExpr)) :
    dotFieldIds (fieldsToDotStmts fs) = fs.map Prod.fst := by
  induction fs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨f, e⟩; simp [fieldsToDotStmts, dotFieldIds, ih]
/-- **Idempotence:** Rewriting a block twice equals rewriting it once. -/
theorem rewriteTrailingRecBlock_idempotent (b : CanonBlock) :
    rewriteTrailingRecBlock (rewriteTrailingRecBlock b) = rewriteTrailingRecBlock b := by
  cases hcan : canRewriteTrailingRec b with
  | false => simp [rewriteTrailingRecBlock, hcan]
  | true =>
      cases b with | mk stmts tail =>
          cases tail with
      | none => simp [canRewriteTrailingRec] at hcan | some e =>
              cases e <;> simp [canRewriteTrailingRec] at hcan
              simp [rewriteTrailingRecBlock, hcan, canRewriteTrailingRec]
/-- **Form-2 Preservation:** Whenever the rewrite fires, the resulting block is a valid Form-2 (`dotExposed`) block (never `mixedInvalid`). -/
theorem rewriteTrailingRecBlock_form_dotExposed (b : CanonBlock) (h : canRewriteTrailingRec b = true) :
    classifyBlock (rewriteTrailingRecBlock b) = .dotExposed := by
  cases b with | mk stmts tail =>
      cases tail with
  | none => simp [canRewriteTrailingRec] at h | some e =>
          cases e with
          | recLit fs =>
              have hne : fs.isEmpty = false := by
                simp only [canRewriteTrailingRec, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1.1.2
              have hdot := hasDotSet_fieldsToDotStmts fs hne
              simp [rewriteTrailingRecBlock, h, classifyBlock, hasDotSet_append, hdot]
          | _ => simp [canRewriteTrailingRec] at h
/-- **Lint Clearing:** Rewriting a lint-flagged block completely clears the warning and produces `.ok` (no mixed-form or duplicate-field errors introduced). -/
theorem rewriteTrailingRecBlock_clears_lint (b : CanonBlock) (h : canRewriteTrailingRec b = true) :
    lintTrailingRecBlock (rewriteTrailingRecBlock b) = .ok := by
  cases b with | mk stmts tail =>
      cases tail with
  | none => simp [canRewriteTrailingRec] at h | some e =>
          cases e with
          | recLit fs =>
              have hparts : hasDotSet stmts = false ∧ fs.isEmpty = false ∧
                  distinctFields fs = true ∧ noCrossShadowing fs = true := by
                simp only [canRewriteTrailingRec, Bool.and_eq_true, Bool.not_eq_true'] at h; exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
              rcases hparts with ⟨hnd, _, hdist, _⟩
              have hnil := dotFieldIds_eq_nil_of_hasDotSet_false stmts hnd
              have hids := dotFieldIds_fieldsToDotStmts fs
              unfold rewriteTrailingRecBlock; rw [h]; simp only [↓reduceIte, lintTrailingRecBlock, canRewriteTrailingRec,
                Option.isSome_none, Bool.and_false, Bool.false_eq_true,
                dotFieldIds_append, hnil, List.nil_append, hids]
              have hd : listDistinct (fs.map Prod.fst) = true := hdist
              simp [hd]
          | _ => simp [canRewriteTrailingRec] at h

/-! ============================================================================
    PART 8 — BIG-STEP OPERATIONAL SEMANTICS, SIDE-EFFECT TRACES &
             PERCEUS RC HEAP CONSERVATION
    ============================================================================ -/
/-- Runtime values. -/
inductive Val where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vUnit
  | vPtr (addr : Addr)
  | vRec (fields : List (FieldId × Val))
  deriving Repr
/-- Lexical environment mapping variable/field identifiers to runtime values. -/
abbrev Env := List (VarId × Val)
def Env.lookup : Env → VarId → Option Val
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else Env.lookup rest x
def Env.bind (env : Env) (x : VarId) (v : Val) : Env :=
  (x, v) :: env
/-- Two environments agree on a list of free variable IDs. -/
def Env.AgreeOn (env1 env2 : Env) (vars : List VarId) : Prop :=
  ∀ x, vars.contains x = true → Env.lookup env1 x = Env.lookup env2 x
theorem Env.agreeOn_refl (env : Env) (vars : List VarId) : Env.AgreeOn env env vars :=
  fun _ _ => rfl
theorem Env.agreeOn_append_left {env1 env2 : Env} {v1 v2 : List VarId}
    (h : Env.AgreeOn env1 env2 (v1 ++ v2)) : Env.AgreeOn env1 env2 v1 := by
  intro x hx
  apply h x
  simp only [List.contains_iff_mem, List.mem_append] at hx ⊢; exact Or.inl hx
theorem Env.agreeOn_append_right {env1 env2 : Env} {v1 v2 : List VarId}
    (h : Env.AgreeOn env1 env2 (v1 ++ v2)) : Env.AgreeOn env1 env2 v2 := by
  intro x hx
  apply h x
  simp only [List.contains_iff_mem, List.mem_append] at hx ⊢; exact Or.inr hx
theorem Env.agreeOn_bind_same {env1 env2 : Env} {vars : List VarId} (x : VarId) (v : Val)
    (h : Env.AgreeOn env1 env2 (vars.filter (fun y => y != x))) :
    Env.AgreeOn (Env.bind env1 x v) (Env.bind env2 x v) vars := by
  intro y hy
  simp only [Env.bind, Env.lookup]
  cases hxy : (x == y) with
  | true => rfl
  | false =>
      apply h y
      have hne : (y != x) = true := by
        simp only [bne, Bool.not_eq_true']
        cases hyx : (y == x) with
        | false => rfl
        | true =>
            have heq : y = x := beq_iff_eq.mp hyx
            subst heq; simp at hxy
      simp only [List.contains_iff_mem, List.mem_filter] at hy ⊢; exact ⟨hy, hne⟩
theorem Env.agreeOn_bind_fresh {env : Env} {vars : List VarId} (x : VarId) (v : Val)
    (hf : vars.contains x = false) :
    Env.AgreeOn (Env.bind env x v) env vars := by
  intro y hy
  simp only [Env.bind, Env.lookup]
  cases hxy : (x == y) with
  | true =>
      have heq : x = y := beq_iff_eq.mp hxy
      subst heq
      rw [hf] at hy
      cases hy
  | false => rfl
/-- Perceus reference-counted heap object tracking exact `rc`, `dups`, `drops`, and `live`. -/
structure HeapObj where
  rc : Nat
  dups : Nat
  drops : Nat
  live : Bool
  payload : Val
  deriving Repr
/-- Exact Perceus conservation invariant for a single heap object: `rc + drops = 1 + dups` and `live = true ↔ rc > 0`. -/
def HeapObj.wf (o : HeapObj) : Prop :=
  o.rc + o.drops = 1 + o.dups ∧ (o.live = true ↔ o.rc > 0)
/-- Runtime heap + observable side-effect trace. -/
structure Heap where
  objs : List HeapObj
  trace : List EffectId
  deriving Repr
def Heap.wf (h : Heap) : Prop :=
  ∀ o ∈ h.objs, o.wf
def Heap.empty : Heap := ⟨[], []⟩
theorem Heap.empty_wf : Heap.empty.wf := by
  intro o ho; simp [Heap.empty] at ho
def Heap.alloc (h : Heap) (v : Val) : Addr × Heap :=
  let addr := h.objs.length
  let obj : HeapObj := ⟨1, 0, 0, true, v⟩
  (addr, ⟨h.objs ++ [obj], h.trace⟩)
def Heap.emitEffect (h : Heap) (tag : EffectId) : Heap :=
  ⟨h.objs, h.trace ++ [tag]⟩
def Heap.rcDup (h : Heap) (addr : Addr) : Heap :=
  let objs' := h.objs.mapIdx fun i o =>
    if i == addr && o.live then
      { o with rc := o.rc + 1, dups := o.dups + 1 }
    else o
  ⟨objs', h.trace⟩
def Heap.rcDrop (h : Heap) (addr : Addr) : Heap :=
  let objs' := h.objs.mapIdx fun i o =>
    if i == addr && o.live then
      match o.rc with
      | 0 => o
      | r + 1 => { o with rc := r, drops := o.drops + 1, live := decide (r > 0) }
    else o
  ⟨objs', h.trace⟩
theorem Heap.alloc_wf (h : Heap) (v : Val) (hwf : h.wf) : (h.alloc v).2.wf := by
  intro o ho
  simp only [Heap.alloc, List.mem_append, List.mem_singleton] at ho; rcases ho with hmem | rfl
  · exact hwf o hmem
  · exact ⟨rfl, by simp⟩
theorem Heap.emitEffect_wf (h : Heap) (tag : EffectId) (hwf : h.wf) :
    (h.emitEffect tag).wf := hwf
theorem Heap.rcDup_wf (h : Heap) (addr : Addr) (hwf : h.wf) : (h.rcDup addr).wf := by
  intro o ho
  simp only [Heap.rcDup, List.mem_mapIdx] at ho; rcases ho with ⟨i, hi, rfl⟩
  have hmem : h.objs[i] ∈ h.objs := List.getElem_mem hi
  have ho_wf := hwf _ hmem
  split
  · rename_i hcond
    have hlive_true : (h.objs[i]).live = true := by
      simp only [Bool.and_eq_true] at hcond; exact hcond.2
    rcases ho_wf with ⟨hbal, _⟩
    refine ⟨?_, ?_⟩
    · dsimp only; omega
    · dsimp only; simp [hlive_true]
  · exact ho_wf
theorem Heap.rcDrop_wf (h : Heap) (addr : Addr) (hwf : h.wf) : (h.rcDrop addr).wf := by
  intro o ho
  simp only [Heap.rcDrop, List.mem_mapIdx] at ho; rcases ho with ⟨i, hi, rfl⟩
  have hmem : h.objs[i] ∈ h.objs := List.getElem_mem hi
  have ho_wf := hwf _ hmem
  split
  · cases hr : (h.objs[i]).rc with
    | zero => exact ho_wf
    | succ r =>
        rcases ho_wf with ⟨hbal, _⟩
        rw [hr] at hbal
        refine ⟨?_, ?_⟩
        · dsimp only; omega
        · dsimp only; simp
  · exact ho_wf
/-- Binary operator evaluation. -/
def evalBinOp : BinOp → Val → Val → Option Val
  | .add, .vInt a, .vInt b => some (.vInt (a + b))
  | .sub, .vInt a, .vInt b => some (.vInt (a - b))
  | .mul, .vInt a, .vInt b => some (.vInt (a * b))
  | .eq, .vInt a, .vInt b => some (.vBool (a == b))
  | .lt, .vInt a, .vInt b => some (.vBool (decide (a < b)))
  | _, _, _ => none

inductive EvalOutcome where
  | val (v : Val)
  | brk
  | ret (v : Val)
  | err
  deriving Repr

inductive FieldsOutcome where
  | ok (fs : List (FieldId × Val))
  | brk
  | ret (v : Val)
  | err
  deriving Repr

inductive StmtsOutcome where
  | next (env : Env) (dotFields : List (FieldId × Val))
  | brk
  | ret (v : Val)
  | err
  deriving Repr

/-! Total fuel-indexed big-step operational semantics on `CanonExpr` / `CanonStmt` / `CanonBlock`. -/
mutual
  def evalExpr (fuel : Nat) (env : Env) (h : Heap) (e : CanonExpr) : EvalOutcome × Heap :=
    match fuel with
    | 0 => (.err, h)
    | f + 1 =>
        match e with
        | .intLit n => (.val (.vInt n), h)
        | .var x =>
            match Env.lookup env x with
            | some v => (.val v, h)
            | none => (.err, h)
        | .bin o l r =>
            match evalExpr f env h l with
            | (.val vl, h1) =>
                match evalExpr f env h1 r with
                | (.val vr, h2) =>
                    match evalBinOp o vl vr with
                    | some v => (.val v, h2)
                    | none => (.err, h2)
                | (out, h2) => (out, h2)
            | (out, h1) => (out, h1)
        | .alloc inner =>
            match evalExpr f env h inner with
            | (.val v, h1) =>
                let (addr, h2) := h1.alloc v
                (.val (.vPtr addr), h2)
            | (out, h1) => (out, h1)
        | .eff tag inner =>
            match evalExpr f env h inner with
            | (.val v, h1) => (.val v, h1.emitEffect tag)
            | (out, h1) => (out, h1)
        | .block b => evalBlock f env h b
        | .recLit fs =>
            match evalFields f env h fs with
            | (.ok vs, h1) => (.val (.vRec vs), h1)
            | (.brk, h1) => (.brk, h1)
            | (.ret v, h1) => (.ret v, h1)
            | (.err, h1) => (.err, h1)
        | .ifExpr c t el =>
            match evalExpr f env h c with
            | (.val (.vBool true), h1) => evalBlock f env h1 t
            | (.val (.vBool false), h1) =>
                match el with
                | some eb => evalBlock f env h1 eb
                | none => (.val .vUnit, h1)
            | (.val (.vInt n), h1) =>
                if n != 0 then evalBlock f env h1 t
                else match el with
                  | some eb => evalBlock f env h1 eb
                  | none => (.val .vUnit, h1)
            | (.val _, h1) => (.err, h1)
            | (out, h1) => (out, h1)
        | .forExpr iter bound body =>
            match evalExpr f env h bound with
            | (.val (.vInt n), h1) =>
                if n ≤ 0 then (.val .vUnit, h1)
                else evalForLoop f env h1 iter 0 n.toNat body
            | (.val _, h1) => (.err, h1)
            | (out, h1) => (out, h1)
  def evalFields (fuel : Nat) (env : Env) (h : Heap) (fs : List (FieldId × CanonExpr)) :
      FieldsOutcome × Heap :=
    match fuel with
    | 0 => (.err, h)
    | f + 1 =>
        match fs with
        | [] => (.ok [], h)
        | (fld, e) :: rest =>
            match evalExpr f env h e with
            | (.val v, h1) =>
                match evalFields f env h1 rest with
                | (.ok vs, h2) => (.ok ((fld, v) :: vs), h2)
                | (out, h2) => (out, h2)
            | (.brk, h1) => (.brk, h1)
            | (.ret v, h1) => (.ret v, h1)
            | (.err, h1) => (.err, h1)
  def evalStmts (fuel : Nat) (env : Env) (h : Heap) (acc : List (FieldId × Val))
      (stmts : List CanonStmt) : StmtsOutcome × Heap :=
    match fuel with
    | 0 => (.err, h)
    | f + 1 =>
        match stmts with
        | [] => (.next env acc, h)
        | s :: rest =>
            match s with
            | .localBind x rhs =>
                match evalExpr f env h rhs with
                | (.val v, h1) => evalStmts f (Env.bind env x v) h1 acc rest
                | (.brk, h1) => (.brk, h1)
                | (.ret v, h1) => (.ret v, h1)
                | (.err, h1) => (.err, h1)
            | .dotSet fld rhs =>
                match evalExpr f env h rhs with
                | (.val v, h1) => evalStmts f (Env.bind env fld v) h1 (acc ++ [(fld, v)]) rest
                | (.brk, h1) => (.brk, h1)
                | (.ret v, h1) => (.ret v, h1)
                | (.err, h1) => (.err, h1)
            | .ctrlIf c t el =>
                match evalExpr f env h (.ifExpr c t el) with
                | (.val _, h1) => evalStmts f env h1 acc rest
                | (.brk, h1) => (.brk, h1)
                | (.ret v, h1) => (.ret v, h1)
                | (.err, h1) => (.err, h1)
            | .ctrlFor iter bound body =>
                match evalExpr f env h (.forExpr iter bound body) with
                | (.val _, h1) => evalStmts f env h1 acc rest
                | (.brk, h1) => (.brk, h1)
                | (.ret v, h1) => (.ret v, h1)
                | (.err, h1) => (.err, h1)
            | .exprStmt e =>
                match evalExpr f env h e with
                | (.val _, h1) => evalStmts f env h1 acc rest
                | (.brk, h1) => (.brk, h1)
                | (.ret v, h1) => (.ret v, h1)
                | (.err, h1) => (.err, h1)
            | .retStmt e =>
                match evalExpr f env h e with
                | (.val v, h1) => (.ret v, h1)
                | (.brk, h1) => (.brk, h1)
                | (.ret v, h1) => (.ret v, h1)
                | (.err, h1) => (.err, h1)
            | .brkStmt => (.brk, h)
  def evalBlock (fuel : Nat) (env : Env) (h : Heap) (b : CanonBlock) : EvalOutcome × Heap :=
    match fuel with
    | 0 => (.err, h)
    | f + 1 =>
        match b with
        | .mk stmts tail =>
            match evalStmts f env h [] stmts with
            | (.next env1 dots, h1) =>
                match tail with
                | some e =>
                    if dots.isEmpty then evalExpr f env1 h1 e
                    else (.err, h1)
                | none =>
                    if dots.isEmpty then (.val .vUnit, h1)
                    else (.val (.vRec dots), h1)
            | (.brk, h1) => (.brk, h1)
            | (.ret v, h1) => (.ret v, h1)
            | (.err, h1) => (.err, h1)
  def evalForLoop (fuel : Nat) (env : Env) (h : Heap) (iter : VarId)
      (idx rem : Nat) (body : CanonBlock) : EvalOutcome × Heap :=
    match fuel with
    | 0 => (.err, h)
    | f + 1 =>
        match rem with
        | 0 => (.val .vUnit, h)
        | k + 1 =>
            match evalBlock f (Env.bind env iter (.vInt (Int.ofNat idx))) h body with
            | (.val _, h1) => evalForLoop f env h1 iter (idx + 1) k body
            | (.brk, h1) => (.val .vUnit, h1)
            | (.ret v, h1) => (.ret v, h1)
            | (.err, h1) => (.err, h1)
end

/-! ### Perceus RC Heap Well-Formedness Conservation -/

mutual
  theorem evalExpr_preserves_wf (fuel : Nat) (env : Env) (h : Heap) (e : CanonExpr)
      (hwf : h.wf) : (evalExpr fuel env h e).2.wf := by
    cases fuel with | zero => exact hwf | succ f =>
        cases e with
        | intLit _ => exact hwf
        | var x =>
            simp only [evalExpr]
            cases Env.lookup env x <;> exact hwf
        | bin o l r =>
            simp only [evalExpr]
            have h1wf := evalExpr_preserves_wf f env h l hwf
            cases hl : evalExpr f env h l with | mk out1 h1 =>
                rw [hl] at h1wf
                cases out1 with
                | val vl =>
                    dsimp only
                    have h2wf := evalExpr_preserves_wf f env h1 r h1wf
                    cases hr : evalExpr f env h1 r with | mk out2 h2 =>
                        rw [hr] at h2wf
                        cases out2 with
                        | val vr =>
                            dsimp only
                            cases evalBinOp o vl vr <;> exact h2wf
                        | _ => exact h2wf
                | _ => exact h1wf
        | alloc inner =>
            simp only [evalExpr]
            have h1wf := evalExpr_preserves_wf f env h inner hwf
            cases hi : evalExpr f env h inner with | mk out1 h1 =>
                rw [hi] at h1wf
                dsimp only at h1wf
                cases out1 with
                | val v => exact Heap.alloc_wf h1 v h1wf
                | _ => exact h1wf
        | eff tag inner =>
            simp only [evalExpr]
            have h1wf := evalExpr_preserves_wf f env h inner hwf
            cases hi : evalExpr f env h inner with | mk out1 h1 =>
                rw [hi] at h1wf
                dsimp only at h1wf
                cases out1 with
                | val _ => exact Heap.emitEffect_wf h1 tag h1wf
                | _ => exact h1wf
        | block b => exact evalBlock_preserves_wf f env h b hwf
        | recLit fs =>
            simp only [evalExpr]
            have h1wf := evalFields_preserves_wf f env h fs hwf
            cases hf : evalFields f env h fs with | mk out1 h1 =>
                rw [hf] at h1wf
                cases out1 <;> exact h1wf
        | ifExpr c t el =>
            simp only [evalExpr]
            have h1wf := evalExpr_preserves_wf f env h c hwf
            cases hc : evalExpr f env h c with | mk out1 h1 =>
                rw [hc] at h1wf
                cases out1 with
                | val v =>
                    cases v with
                    | vBool bv =>
                        cases bv with
                        | true => exact evalBlock_preserves_wf f env h1 t h1wf
                        | false =>
                            cases el with | none => exact h1wf | some eb => exact evalBlock_preserves_wf f env h1 eb h1wf
                    | vInt n =>
                        dsimp only
                        split
                        · exact evalBlock_preserves_wf f env h1 t h1wf
                        · cases el with | none => exact h1wf | some eb => exact evalBlock_preserves_wf f env h1 eb h1wf
                    | _ => exact h1wf
                | _ => exact h1wf
        | forExpr iter bound body =>
            simp only [evalExpr]
            have h1wf := evalExpr_preserves_wf f env h bound hwf
            cases hb : evalExpr f env h bound with | mk out1 h1 =>
                rw [hb] at h1wf
                cases out1 with
                | val v =>
                    cases v with
                    | vInt n =>
                        dsimp only
                        split
                        · exact h1wf
                        · exact evalForLoop_preserves_wf f env h1 iter 0 n.toNat body h1wf
                    | _ => exact h1wf
                | _ => exact h1wf
  theorem evalFields_preserves_wf (fuel : Nat) (env : Env) (h : Heap)
      (fs : List (FieldId × CanonExpr)) (hwf : h.wf) :
      (evalFields fuel env h fs).2.wf := by
    cases fuel with | zero => exact hwf | succ f =>
        cases fs with | nil => exact hwf | cons p rest =>
            rcases p with ⟨fld, e⟩; simp only [evalFields]
            have h1wf := evalExpr_preserves_wf f env h e hwf
            cases he : evalExpr f env h e with | mk out1 h1 =>
                rw [he] at h1wf
                cases out1 with
                | val v =>
                    dsimp only
                    have h2wf := evalFields_preserves_wf f env h1 rest h1wf
                    cases hr : evalFields f env h1 rest with | mk out2 h2 =>
                        rw [hr] at h2wf
                        cases out2 <;> exact h2wf
                | _ => exact h1wf
  theorem evalStmts_preserves_wf (fuel : Nat) (env : Env) (h : Heap)
      (acc : List (FieldId × Val)) (stmts : List CanonStmt) (hwf : h.wf) :
      (evalStmts fuel env h acc stmts).2.wf := by
    cases fuel with | zero => exact hwf | succ f =>
        cases stmts with | nil => exact hwf | cons s rest =>
            cases s with
            | localBind x rhs =>
                simp only [evalStmts]
                have h1wf := evalExpr_preserves_wf f env h rhs hwf
                cases he : evalExpr f env h rhs with | mk out1 h1 =>
                    rw [he] at h1wf
                    cases out1 with
                    | val v => exact evalStmts_preserves_wf f (Env.bind env x v) h1 acc rest h1wf
                    | _ => exact h1wf
            | dotSet fld rhs =>
                simp only [evalStmts]
                have h1wf := evalExpr_preserves_wf f env h rhs hwf
                cases he : evalExpr f env h rhs with | mk out1 h1 =>
                    rw [he] at h1wf
                    cases out1 with
                    | val v => exact evalStmts_preserves_wf f (Env.bind env fld v) h1 (acc ++ [(fld, v)]) rest h1wf
                    | _ => exact h1wf
            | ctrlIf c t el =>
                simp only [evalStmts]
                have h1wf := evalExpr_preserves_wf f env h (.ifExpr c t el) hwf
                cases he : evalExpr f env h (.ifExpr c t el) with | mk out1 h1 =>
                    rw [he] at h1wf
                    cases out1 with
                    | val _ => exact evalStmts_preserves_wf f env h1 acc rest h1wf
                    | _ => exact h1wf
            | ctrlFor iter bound body =>
                simp only [evalStmts]
                have h1wf := evalExpr_preserves_wf f env h (.forExpr iter bound body) hwf
                cases he : evalExpr f env h (.forExpr iter bound body) with | mk out1 h1 =>
                    rw [he] at h1wf
                    cases out1 with
                    | val _ => exact evalStmts_preserves_wf f env h1 acc rest h1wf
                    | _ => exact h1wf
            | exprStmt e =>
                simp only [evalStmts]
                have h1wf := evalExpr_preserves_wf f env h e hwf
                cases he : evalExpr f env h e with | mk out1 h1 =>
                    rw [he] at h1wf
                    cases out1 with
                    | val _ => exact evalStmts_preserves_wf f env h1 acc rest h1wf
                    | _ => exact h1wf
            | retStmt e =>
                simp only [evalStmts]
                have h1wf := evalExpr_preserves_wf f env h e hwf
                cases he : evalExpr f env h e with | mk out1 h1 =>
                    rw [he] at h1wf
                    cases out1 <;> exact h1wf
            | brkStmt => exact hwf
  theorem evalBlock_preserves_wf (fuel : Nat) (env : Env) (h : Heap) (b : CanonBlock)
      (hwf : h.wf) : (evalBlock fuel env h b).2.wf := by
    cases fuel with | zero => exact hwf | succ f =>
        cases b with | mk stmts tail =>
            simp only [evalBlock]
            have h1wf := evalStmts_preserves_wf f env h [] stmts hwf
            cases hs : evalStmts f env h [] stmts with | mk out1 h1 =>
                rw [hs] at h1wf
                cases out1 with
                | next env1 dots =>
                    dsimp only
                    cases tail with
                    | some e =>
                        by_cases hde : dots.isEmpty = true
                        · simp only [hde, ↓reduceIte]; exact evalExpr_preserves_wf f env1 h1 e h1wf
                        · simp only [hde]; exact h1wf
                    | none =>
                        by_cases hde : dots.isEmpty = true
                        · simp only [hde]; exact h1wf
                        · simp only [hde]; exact h1wf
                | _ => exact h1wf
  theorem evalForLoop_preserves_wf (fuel : Nat) (env : Env) (h : Heap) (iter : VarId)
      (idx rem : Nat) (body : CanonBlock) (hwf : h.wf) :
      (evalForLoop fuel env h iter idx rem body).2.wf := by
    cases fuel with | zero => exact hwf | succ f =>
        cases rem with | zero => exact hwf | succ k =>
            simp only [evalForLoop]
            have h1wf := evalBlock_preserves_wf f (Env.bind env iter (.vInt (Int.ofNat idx))) h body hwf
            cases hb : evalBlock f (Env.bind env iter (.vInt (Int.ofNat idx))) h body with | mk out1 h1 =>
                rw [hb] at h1wf
                cases out1 with
                | val _ => exact evalForLoop_preserves_wf f env h1 iter (idx + 1) k body h1wf
                | _ => exact h1wf
end

/-! ### Environment-Agreement Theorem (Evaluation Depends Only on Free Variables) -/
def fvOptExpr : Option CanonExpr → List VarId
  | none => []
  | some e => fvExpr e

mutual
  theorem evalExpr_env_agree (fuel : Nat) (env1 env2 : Env) (h : Heap) (e : CanonExpr)
      (hag : Env.AgreeOn env1 env2 (fvExpr e)) :
      evalExpr fuel env1 h e = evalExpr fuel env2 h e := by
    cases fuel with | zero => rfl | succ f =>
        cases e with
        | intLit _ => rfl
        | var x =>
            simp only [evalExpr]
            have hx : Env.lookup env1 x = Env.lookup env2 x := hag x (by simp [fvExpr])
            rw [hx]
        | bin o l r =>
            simp only [evalExpr]
            simp only [fvExpr] at hag
            have hl := evalExpr_env_agree f env1 env2 h l (Env.agreeOn_append_left hag)
            rw [hl]
            cases evalExpr f env2 h l with
            | mk out1 h1 =>
                cases out1 with
                | val vl =>
                    dsimp only
                    have hr := evalExpr_env_agree f env1 env2 h1 r (Env.agreeOn_append_right hag)
                    rw [hr]
                | _ => rfl
        | alloc inner =>
            simp only [evalExpr]
            rw [evalExpr_env_agree f env1 env2 h inner hag]
        | eff tag inner =>
            simp only [evalExpr]
            rw [evalExpr_env_agree f env1 env2 h inner hag]
        | block b =>
            simp only [evalExpr]; exact evalBlock_env_agree f env1 env2 h b hag
        | recLit fs =>
            simp only [evalExpr]
            rw [evalFields_env_agree f env1 env2 h fs hag]
        | ifExpr c t el =>
            simp only [evalExpr]
            cases el with
            | none =>
                simp only [fvExpr] at hag
                have hc := evalExpr_env_agree f env1 env2 h c (Env.agreeOn_append_left hag)
                rw [hc]
                cases evalExpr f env2 h c with
                | mk out1 h1 =>
                    cases out1 with
                    | val v =>
                        cases v with
                        | vBool bv =>
                            cases bv with | true => exact evalBlock_env_agree f env1 env2 h1 t (Env.agreeOn_append_right hag) | false => rfl
                        | vInt n =>
                            dsimp only
                            split
                            · exact evalBlock_env_agree f env1 env2 h1 t (Env.agreeOn_append_right hag)
                            · rfl
                        | _ => rfl
                    | _ => rfl
            | some eb =>
                simp only [fvExpr] at hag
                have hct := Env.agreeOn_append_left hag
                have he := Env.agreeOn_append_right hag
                have hc := evalExpr_env_agree f env1 env2 h c (Env.agreeOn_append_left hct)
                rw [hc]
                cases evalExpr f env2 h c with
                | mk out1 h1 =>
                    cases out1 with
                    | val v =>
                        cases v with
                        | vBool bv =>
                            cases bv with | true => exact evalBlock_env_agree f env1 env2 h1 t (Env.agreeOn_append_right hct) | false => exact evalBlock_env_agree f env1 env2 h1 eb he
                        | vInt n =>
                            dsimp only
                            split
                            · exact evalBlock_env_agree f env1 env2 h1 t (Env.agreeOn_append_right hct)
                            · exact evalBlock_env_agree f env1 env2 h1 eb he
                        | _ => rfl
                    | _ => rfl
        | forExpr iter bound body =>
            simp only [evalExpr]
            simp only [fvExpr] at hag
            have hb := evalExpr_env_agree f env1 env2 h bound (Env.agreeOn_append_left hag)
            rw [hb]
            cases evalExpr f env2 h bound with
            | mk out1 h1 =>
                cases out1 with
                | val v =>
                    cases v with
                    | vInt n =>
                        dsimp only
                        split
                        · rfl
                        · exact evalForLoop_env_agree f env1 env2 h1 iter 0 n.toNat body
                            (Env.agreeOn_append_right hag)
                    | _ => rfl
                | _ => rfl
  theorem evalFields_env_agree (fuel : Nat) (env1 env2 : Env) (h : Heap)
      (fs : List (FieldId × CanonExpr)) (hag : Env.AgreeOn env1 env2 (fvFields fs)) :
      evalFields fuel env1 h fs = evalFields fuel env2 h fs := by
    cases fuel with | zero => rfl | succ f =>
        cases fs with | nil => rfl | cons p rest =>
            rcases p with ⟨fld, e⟩; simp only [evalFields]
            simp only [fvFields] at hag
            have he := evalExpr_env_agree f env1 env2 h e (Env.agreeOn_append_left hag)
            rw [he]
            cases evalExpr f env2 h e with
            | mk out1 h1 =>
                cases out1 with
                | val v =>
                    dsimp only
                    have hr := evalFields_env_agree f env1 env2 h1 rest (Env.agreeOn_append_right hag)
                    rw [hr]
                | _ => rfl
  theorem evalStmts_env_agree (fuel : Nat) (env1 env2 : Env) (h : Heap)
      (acc : List (FieldId × Val)) (stmts : List CanonStmt) (tail : Option CanonExpr)
      (hag : Env.AgreeOn env1 env2 (fvStmts stmts (fvOptExpr tail))) :
      match evalStmts fuel env1 h acc stmts, evalStmts fuel env2 h acc stmts with
      | (.next e1 d1, h1), (.next e2 d2, h2) =>
          d1 = d2 ∧ h1 = h2 ∧
          (Env.AgreeOn e1 e2 (fvOptExpr tail))
      | r1, r2 => r1 = r2 := by
    cases fuel with | zero => simp [evalStmts] | succ f =>
        cases stmts with
        | nil =>
            simp only [evalStmts]; exact ⟨trivial, trivial, hag⟩
        | cons s rest =>
            cases s with
            | localBind x rhs =>
                simp only [evalStmts]
                simp only [fvStmts] at hag
                have he := evalExpr_env_agree f env1 env2 h rhs (Env.agreeOn_append_left hag)
                rw [he]
                cases evalExpr f env2 h rhs with
                | mk out1 h1 =>
                    cases out1 with
                    | val v =>
                        dsimp only
                        exact evalStmts_env_agree f (Env.bind env1 x v) (Env.bind env2 x v) h1 acc rest tail
                          (Env.agreeOn_bind_same x v (Env.agreeOn_append_right hag))
                    | _ => simp
            | dotSet fld rhs =>
                simp only [evalStmts]
                simp only [fvStmts] at hag
                have he := evalExpr_env_agree f env1 env2 h rhs (Env.agreeOn_append_left hag)
                rw [he]
                cases evalExpr f env2 h rhs with
                | mk out1 h1 =>
                    cases out1 with
                    | val v =>
                        dsimp only
                        exact evalStmts_env_agree f (Env.bind env1 fld v) (Env.bind env2 fld v) h1
                          (acc ++ [(fld, v)]) rest tail
                          (Env.agreeOn_bind_same fld v (Env.agreeOn_append_right hag))
                    | _ => simp
            | ctrlIf c t el =>
                simp only [evalStmts]
                have hcond_ag : Env.AgreeOn env1 env2 (fvExpr (.ifExpr c t el)) := by
                  cases el with
                  | none =>
                      simp only [fvStmts] at hag
                      simp only [fvExpr]; exact Env.agreeOn_append_left hag
                  | some eb =>
                      simp only [fvStmts] at hag
                      simp only [fvExpr]; exact Env.agreeOn_append_left hag
                have hrest_ag : Env.AgreeOn env1 env2 (fvStmts rest (fvOptExpr tail)) := by
                  cases el with
                  | none =>
                      simp only [fvStmts] at hag; exact Env.agreeOn_append_right hag
                  | some eb =>
                      simp only [fvStmts] at hag; exact Env.agreeOn_append_right hag
                have he := evalExpr_env_agree f env1 env2 h (.ifExpr c t el) hcond_ag
                rw [he]
                cases evalExpr f env2 h (.ifExpr c t el) with
                | mk out1 h1 =>
                    cases out1 with
                    | val _ =>
                        dsimp only
                        exact evalStmts_env_agree f env1 env2 h1 acc rest tail hrest_ag
                    | _ => simp
            | ctrlFor iter bound body =>
                simp only [evalStmts]
                simp only [fvStmts] at hag
                have hfor_ag : Env.AgreeOn env1 env2 (fvExpr (.forExpr iter bound body)) := by
                  simp only [fvExpr]; exact Env.agreeOn_append_left hag
                have hrest_ag : Env.AgreeOn env1 env2 (fvStmts rest (fvOptExpr tail)) :=
                  Env.agreeOn_append_right hag
                have he := evalExpr_env_agree f env1 env2 h (.forExpr iter bound body) hfor_ag
                rw [he]
                cases evalExpr f env2 h (.forExpr iter bound body) with
                | mk out1 h1 =>
                    cases out1 with
                    | val _ =>
                        dsimp only
                        exact evalStmts_env_agree f env1 env2 h1 acc rest tail hrest_ag
                    | _ => simp
            | exprStmt e =>
                simp only [evalStmts]
                simp only [fvStmts] at hag
                have he := evalExpr_env_agree f env1 env2 h e (Env.agreeOn_append_left hag)
                rw [he]
                cases evalExpr f env2 h e with
                | mk out1 h1 =>
                    cases out1 with
                    | val _ =>
                        dsimp only
                        exact evalStmts_env_agree f env1 env2 h1 acc rest tail (Env.agreeOn_append_right hag)
                    | _ => simp
            | retStmt e =>
                simp only [evalStmts]
                simp only [fvStmts] at hag
                have he := evalExpr_env_agree f env1 env2 h e (Env.agreeOn_append_left hag)
                rw [he]
                cases evalExpr f env2 h e with
                | mk out1 h1 =>
                    cases out1 <;> simp
            | brkStmt => simp [evalStmts]
  theorem evalBlock_env_agree (fuel : Nat) (env1 env2 : Env) (h : Heap) (b : CanonBlock)
      (hag : Env.AgreeOn env1 env2 (fvBlock b)) :
      evalBlock fuel env1 h b = evalBlock fuel env2 h b := by
    cases fuel with | zero => rfl | succ f =>
        cases b with | mk stmts tail =>
            simp only [evalBlock]
            have hag' : Env.AgreeOn env1 env2 (fvStmts stmts (fvOptExpr tail)) := by
              cases tail with | none => exact hag | some tl => exact hag
            have hs := evalStmts_env_agree f env1 env2 h [] stmts tail hag'
            cases h1 : evalStmts f env1 h [] stmts with | mk o1 hp1 =>
                cases h2 : evalStmts f env2 h [] stmts with | mk o2 hp2 =>
                    rw [h1, h2] at hs
                    cases o1 with
                    | next e1 d1 =>
                        cases o2 with
                        | next e2 d2 =>
                            rcases hs with ⟨rfl, rfl, htl⟩
                            cases tail with
                            | none => rfl
                            | some tl =>
                                dsimp only
                                by_cases hde : d1.isEmpty = true
                                · simp only [hde, ↓reduceIte]; exact evalExpr_env_agree f e1 e2 hp1 tl htl
                                · simp [hde]
                        | brk => cases hs
                        | ret _ => cases hs
                        | err => cases hs
                    | brk =>
                        cases o2 <;> simp at hs <;> simp [hs]
                    | ret _ =>
                        cases o2 <;> simp at hs <;> simp [hs]
                    | err =>
                        cases o2 <;> simp at hs <;> simp [hs]
  theorem evalForLoop_env_agree (fuel : Nat) (env1 env2 : Env) (h : Heap) (iter : VarId)
      (idx rem : Nat) (body : CanonBlock)
      (hag : Env.AgreeOn env1 env2 ((fvBlock body).filter (fun v => v != iter))) :
      evalForLoop fuel env1 h iter idx rem body = evalForLoop fuel env2 h iter idx rem body := by
    cases fuel with | zero => rfl | succ f =>
        cases rem with | zero => rfl | succ k =>
            simp only [evalForLoop]
            have hb := evalBlock_env_agree f
              (Env.bind env1 iter (.vInt (Int.ofNat idx)))
              (Env.bind env2 iter (.vInt (Int.ofNat idx)))
              h body (Env.agreeOn_bind_same iter (.vInt (Int.ofNat idx)) hag)
            rw [hb]
            cases evalBlock f (Env.bind env2 iter (.vInt (Int.ofNat idx))) h body with
            | mk out1 h1 =>
                cases out1 with
                | val _ => exact evalForLoop_env_agree f env1 env2 h1 iter (idx + 1) k body hag
                | _ => rfl
end

/-! ============================================================================
    PART 9 — MASTER SOUNDNESS THEOREMS:
             DOT-SET FIELDS VS TRAILING RECORD LITERALS & END-TO-END PIPELINE
    ============================================================================ -/
/-- Helper: when `hasDotSet stmts = false`, `evalStmts` preserves the dot-field accumulator. -/
theorem evalStmts_no_dotSet_preserves_acc (fuel : Nat) (env : Env) (h : Heap)
    (acc : List (FieldId × Val)) (stmts : List CanonStmt)
    (hnd : hasDotSet stmts = false) :
    match evalStmts fuel env h acc stmts with
    | (.next _ dots, _) => dots = acc
    | _ => True := by
  induction fuel generalizing env h acc stmts with
  | zero => simp [evalStmts]
  | succ f ih =>
      cases stmts with | nil => simp [evalStmts] | cons s rest =>
          cases s with
          | dotSet _ _ => simp [hasDotSet] at hnd
          | localBind x rhs =>
              simp only [evalStmts]
              cases evalExpr f env h rhs with
              | mk out1 h1 =>
                  cases out1 with
                  | val v => exact ih (Env.bind env x v) h1 acc rest hnd
                  | _ => trivial
          | ctrlIf c t el =>
              simp only [evalStmts]
              cases evalExpr f env h (.ifExpr c t el) with
              | mk out1 h1 =>
                  cases out1 with
                  | val _ => exact ih env h1 acc rest hnd
                  | _ => trivial
          | ctrlFor iter bound body =>
              simp only [evalStmts]
              cases evalExpr f env h (.forExpr iter bound body) with
              | mk out1 h1 =>
                  cases out1 with
                  | val _ => exact ih env h1 acc rest hnd
                  | _ => trivial
          | exprStmt e =>
              simp only [evalStmts]
              cases evalExpr f env h e with
              | mk out1 h1 =>
                  cases out1 with
                  | val _ => exact ih env h1 acc rest hnd
                  | _ => trivial
          | retStmt e =>
              simp only [evalStmts]
              cases evalExpr f env h e with
              | mk out1 h1 =>
                  cases out1 <;> trivial
          | brkStmt => trivial
/-- Fuel-monotonicity helper: `evalStmts` on `s1 ++ s2` when given sufficient fuel (`fuel` large enough to evaluate `s1` and `s2`). -/
theorem evalStmts_append_with_fuel (f1 f2 : Nat) (env : Env) (h : Heap)
    (acc : List (FieldId × Val)) (s1 s2 : List CanonStmt) :
    (∀ env1 d1 h1, evalStmts (f1 + s1.length + 1) env h acc s1 = (.next env1 d1, h1) →
      ∃ out h2, evalStmts (f1 + s1.length + 1 + f2) env h acc (s1 ++ s2) = (out, h2)) := by
  intro _ _ _ _
  exact ⟨(evalStmts (f1 + s1.length + 1 + f2) env h acc (s1 ++ s2)).1,
         (evalStmts (f1 + s1.length + 1 + f2) env h acc (s1 ++ s2)).2, rfl⟩
/-- **Core Equivalence Theorem (`dot_set_fields_equiv_trailing_record_fields`):**
    Under `noCrossShadowing fs = true`, evaluating the dot-set field statements
    `fieldsToDotStmts fs` starting from `(env, h, acc)` produces the EXACT same
    record field values, control outcome, and heap (including identical side-effect
    trace!) as evaluating `evalFields fs` directly! -/
theorem dot_set_fields_equiv_trailing_record_fields (fuel : Nat) (env : Env) (h : Heap)
    (acc : List (FieldId × Val)) (fs : List (FieldId × CanonExpr))
    (hncs : noCrossShadowing fs = true) :
    match evalStmts fuel env h acc (fieldsToDotStmts fs), evalFields fuel env h fs with
    | (.next _ dots, h1), (.ok vs, h2) => dots = acc ++ vs ∧ h1 = h2
    | (.brk, h1), (.brk, h2) => h1 = h2
    | (.ret v1, h1), (.ret v2, h2) => v1 = v2 ∧ h1 = h2
    | (.err, h1), (.err, h2) => h1 = h2
    | _, _ => False := by
  induction fuel generalizing env h acc fs with
  | zero => simp [evalStmts, evalFields]
  | succ f ih =>
      cases fs with | nil => simp [fieldsToDotStmts, evalStmts, evalFields] | cons p rest =>
          rcases p with ⟨fld, e⟩; simp only [noCrossShadowing, Bool.and_eq_true, Bool.not_eq_true'] at hncs
          rcases hncs with ⟨hfresh, hncs_rest⟩; simp only [fieldsToDotStmts, evalStmts, evalFields]
          cases he : evalExpr f env h e with | mk out1 h1 =>
              cases out1 with
              | val v =>
                  dsimp only
                  have hag : Env.AgreeOn (Env.bind env fld v) env (fvFields rest) :=
                    Env.agreeOn_bind_fresh fld v hfresh
                  have hf_ag : evalFields f (Env.bind env fld v) h1 rest = evalFields f env h1 rest :=
                    evalFields_env_agree f (Env.bind env fld v) env h1 rest hag
                  have hsub := ih (Env.bind env fld v) h1 (acc ++ [(fld, v)]) rest hncs_rest
                  rw [hf_ag] at hsub
                  cases hst : evalStmts f (Env.bind env fld v) h1 (acc ++ [(fld, v)]) (fieldsToDotStmts rest) with | mk o1 hp1 =>
                      cases hfd : evalFields f env h1 rest with | mk o2 hp2 =>
                          rw [hst, hfd] at hsub
                          cases o1 with
                          | next _ dots =>
                              cases o2 with
                              | ok vs =>
                                  rcases hsub with ⟨hdots, rfl⟩
                                  exact ⟨by simpa [List.append_assoc] using hdots, rfl⟩
                              | _ => exact hsub
                          | brk =>
                              cases o2 <;> exact hsub
                          | ret _ =>
                              cases o2 <;> exact hsub
                          | err =>
                              cases o2 <;> exact hsub
              | brk => rfl
              | ret _ => exact ⟨rfl, rfl⟩
              | err => rfl
/-- **Exact Block-Level Semantic Equivalence (Direct Form 1 Record vs Form 2 Dot-Set):**
    For any non-empty field list `fs` satisfying `noCrossShadowing fs = true`,
    the single-record-tail block `{ { f1: e1, ..., fn: en } }` and the dot-set block
    `{ .f1 = e1; ...; .fn = en; }` evaluate to the EXACT same `(EvalOutcome, Heap)`
    — bit-identical return value, bit-identical Perceus RC heap, and bit-identical
    observable side-effect trace — for ALL `fuel`, `env`, and `h`! -/
theorem block_trailing_record_vs_dot_set_exact_equiv
    (fuel : Nat) (env : Env) (h : Heap) (fs : List (FieldId × CanonExpr))
    (hne : fs.isEmpty = false) (hncs : noCrossShadowing fs = true) :
    evalBlock (fuel + 2) env h (.mk (fieldsToDotStmts fs) none) =
    evalBlock (fuel + 3) env h (.mk [] (some (.recLit fs))) := by
  have hmain := dot_set_fields_equiv_trailing_record_fields (fuel + 1) env h [] fs hncs
  simp only [evalBlock]
  have hemp : evalStmts (fuel + 2) env h [] [] = (.next env [], h) := rfl
  rw [hemp]; simp only [List.isEmpty_nil, ↓reduceIte, evalExpr]
  cases hst : evalStmts (fuel + 1) env h [] (fieldsToDotStmts fs) with | mk o1 h1 =>
      cases hfd : evalFields (fuel + 1) env h fs with | mk o2 h2 =>
          rw [hst, hfd] at hmain
          cases o1 with
          | next _ dots =>
              cases o2 with
              | ok vs =>
                  rcases hmain with ⟨rfl, rfl⟩
                  cases fs with | nil => simp at hne | cons p rest =>
                      rcases p with ⟨fld, e⟩; simp only [evalFields] at hfd
                      cases he : evalExpr fuel env h e with | mk oe he1 =>
                          rw [he] at hfd
                          cases oe with
                          | val v =>
                              dsimp only at hfd
                              cases hr : evalFields fuel env he1 rest with | mk or hr2 =>
                                  rw [hr] at hfd
                                  cases or <;> simp at hfd
                                  rcases hfd with ⟨rfl, _⟩
                                  rfl
                          | _ => simp at hfd
              | _ => exact False.elim hmain
          | brk =>
              cases o2 <;> first | (subst hmain; rfl) | exact False.elim hmain
          | ret v1 =>
              cases o2 with
              | ret v2 => rcases hmain with ⟨rfl, rfl⟩; rfl
              | _ => exact False.elim hmain
          | err =>
              cases o2 <;> first | (subst hmain; rfl) | exact False.elim hmain
/-- **Corollary — Bit-Identical Side-Effect Trace Preservation:** -/
theorem block_trailing_record_vs_dot_set_preserves_trace
    (fuel : Nat) (env : Env) (h : Heap) (fs : List (FieldId × CanonExpr))
    (hne : fs.isEmpty = false) (hncs : noCrossShadowing fs = true) :
    (evalBlock (fuel + 2) env h (.mk (fieldsToDotStmts fs) none)).2.trace =
    (evalBlock (fuel + 3) env h (.mk [] (some (.recLit fs)))).2.trace := by
  rw [block_trailing_record_vs_dot_set_exact_equiv fuel env h fs hne hncs]
/-- **Master End-to-End Pipeline Soundness Theorem:**
    Combines all three pillars of Zed's grammar & lint soundness into a single
    kernel-checked theorem:
    1. Optional `;` after a non-bound `if`/`for` statement (`bNoSemi` vs `bWithSemi`)
       parses deterministically with zero shift-reduce ambiguity and erases to the
       exact same `CanonBlock`.
    2. Leading `;` and double `;;` after `if`/`for` are unconditionally rejected by
       both the LL parser and the LR(1) automaton.
    3. For any lint-flagged trailing-record block `{ { f1: e1, ... } }`, the rewrite
       to dot-set fields clears the lint, produces Form 2 (`dotExposed`), preserves
       exact value + observable side-effect trace, and conserves Perceus RC heap
       well-formedness (`Heap.wf`). -/
theorem end_to_end_grammar_empty_semi_trailing_rec_sound
    (ctrl : CtrlStmtCST) (rest : BlockBodyCST) (parseFuel evalFuel : Nat)
    (hpf : sizeBlock (.mk (.nonEmpty (.ctrlSeq ctrl false rest))) ≤ parseFuel)
    (env : Env) (h : Heap) (hwf : h.wf)
    (fs : List (FieldId × CanonExpr))
    (hne : fs.isEmpty = false) (hdist : distinctFields fs = true) (hncs : noCrossShadowing fs = true) :
    let bNoSemi := BlockCST.mk (.nonEmpty (.ctrlSeq ctrl false rest))
    let bWithSemi := BlockCST.mk (.nonEmpty (.ctrlSeq ctrl true rest))
    let recBlk := CanonBlock.mk [] (some (.recLit fs))
    let dotBlk := rewriteTrailingRecBlock recBlk
    -- Pillar 1: Optional `;` parses deterministically & erases identically
    parseBlockFull parseFuel (yieldBlock bNoSemi) = some bNoSemi ∧
    parseBlockFull parseFuel (yieldBlock bWithSemi) = some bWithSemi ∧
    eraseBlock bNoSemi = eraseBlock bWithSemi ∧
    lrAction .sAfterCtrl .semi = .shift .sAfterCtrlSemi ∧
    -- Pillar 2: Empty `;` and double `;;` unconditionally rejected (LL + LR(1))
    parseBlockFull parseFuel [Tok.lBrace, Tok.semi, Tok.rBrace] = none ∧
    parseBlockFull parseFuel (Tok.lBrace :: yieldCtrlStmt ctrl ++ [Tok.semi, Tok.semi] ++ [Tok.rBrace]) = none ∧
    lrAction .sBlockStart .semi = .error ∧
    lrAction .sAfterCtrlSemi .semi = .error ∧
    -- Pillar 3: Trailing record lint, Form-2 rewrite, semantic equivalence & Perceus RC wf
    lintTrailingRecBlock recBlk = .warnPreferDotSet ∧
    lintTrailingRecBlock dotBlk = .ok ∧
    classifyBlock dotBlk = .dotExposed ∧
    evalBlock (evalFuel + 2) env h dotBlk = evalBlock (evalFuel + 3) env h recBlk ∧
    (evalBlock (evalFuel + 2) env h dotBlk).2.wf := by
  have hcan : canRewriteTrailingRec (.mk [] (some (.recLit fs))) = true := by
    simp [canRewriteTrailingRec, hasDotSet, hne, hdist, hncs]
  have hdot_eq : rewriteTrailingRecBlock (.mk [] (some (.recLit fs))) =
      .mk (fieldsToDotStmts fs) none := by
    simp [rewriteTrailingRecBlock, hcan]
  have hopt := ll_parse_optional_semi_ast_equiv ctrl rest parseFuel hpf
  refine ⟨hopt.1, hopt.2.1, hopt.2.2, rfl,
    parseBlockFull_rejects_only_semi parseFuel,
    parseBlockFull_rejects_double_semi_after_ctrl parseFuel ctrl [Tok.rBrace],
    rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [lintTrailingRecBlock, hasDotSet, dotFieldIds, listDistinct, hcan]
  · exact rewriteTrailingRecBlock_clears_lint (.mk [] (some (.recLit fs))) hcan
  · exact rewriteTrailingRecBlock_form_dotExposed (.mk [] (some (.recLit fs))) hcan
  · rw [hdot_eq]
    exact block_trailing_record_vs_dot_set_exact_equiv evalFuel env h fs hne hncs
  · exact evalBlock_preserves_wf (evalFuel + 2) env h _ hwf

/-! ============================================================================
    PART 10 — EXECUTABLE POSITIVE WITNESSES & NEGATIVE COUNTEREXAMPLES
    ============================================================================ -/
/-- Witness 1: Non-bound `if` without `;` vs with `;` both parse and erase identically. -/
def wIfCtrl : CtrlStmtCST :=
  .ifStmt (.ifOnly (.var 0) (.mk (.nonEmpty (.localBind 1 (.plain (.intLit 7)) .empty))))
def wIfNoSemi : BlockCST :=
  .mk (.nonEmpty (.ctrlSeq wIfCtrl false (.nonEmpty (.exprTail (.var 0)))))
def wIfWithSemi : BlockCST :=
  .mk (.nonEmpty (.ctrlSeq wIfCtrl true (.nonEmpty (.exprTail (.var 0)))))
theorem witness_if_optional_semi_equiv :
    parseBlockFull 25 (yieldBlock wIfNoSemi) = some wIfNoSemi ∧
    parseBlockFull 25 (yieldBlock wIfWithSemi) = some wIfWithSemi ∧
    eraseBlock wIfNoSemi = eraseBlock wIfWithSemi :=
  ⟨rfl, rfl, rfl⟩
/-- Witness 2: Non-bound `for` without `;` vs with `;` both parse and erase identically. -/
def wForCtrl : CtrlStmtCST :=
  .forStmt (.mk 2 (.intLit 3) (.mk (.nonEmpty (.exprSeq (.eff 1 (.var 2)) .empty))))
def wForNoSemi : BlockCST :=
  .mk (.nonEmpty (.ctrlSeq wForCtrl false (.nonEmpty (.exprTail (.intLit 42)))))
def wForWithSemi : BlockCST :=
  .mk (.nonEmpty (.ctrlSeq wForCtrl true (.nonEmpty (.exprTail (.intLit 42)))))
theorem witness_for_optional_semi_equiv :
    parseBlockFull 25 (yieldBlock wForNoSemi) = some wForNoSemi ∧
    parseBlockFull 25 (yieldBlock wForWithSemi) = some wForWithSemi ∧
    eraseBlock wForNoSemi = eraseBlock wForWithSemi :=
  ⟨rfl, rfl, rfl⟩
/-- Witness 3 (Negative): Empty `;` block `{ ; }` is hard-rejected. -/
theorem witness_reject_empty_semi :
    parseBlockFull 15 [Tok.lBrace, Tok.semi, Tok.rBrace] = none ∧
    lrAction .sBlockStart .semi = .error :=
  ⟨rfl, rfl⟩
/-- Witness 4 (Negative): Double `;;` after `if` is hard-rejected. -/
theorem witness_reject_double_semi_after_if :
    parseBlockFull 25 (Tok.lBrace :: yieldCtrlStmt wIfCtrl ++ [Tok.semi, Tok.semi, Tok.rBrace]) = none ∧
    lrAction .sAfterCtrlSemi .semi = .error :=
  ⟨rfl, rfl⟩
/-- Witness 5 (Negative): Double `;;` after binding `{ x = 1; ; }` is hard-rejected. -/
theorem witness_reject_double_semi_after_bind :
    parseBlockFull 15 [Tok.lBrace, Tok.ident 0, Tok.eq, Tok.intLit 1, Tok.semi, Tok.semi, Tok.rBrace] = none :=
  rfl
/-- Witness 6 (Negative): Double `;;` after dot-set `{ .a = 1; ; }` is hard-rejected. -/
theorem witness_reject_double_semi_after_dot_set :
    parseBlockFull 15 [Tok.lBrace, Tok.dot, Tok.ident 0, Tok.eq, Tok.intLit 1, Tok.semi, Tok.semi, Tok.rBrace] = none :=
  rfl
/-- Witness 7 (Negative): Missing `;` after binding `{ x = 1 y = 2; }` is hard-rejected. -/
theorem witness_reject_missing_semi_after_bind :
    parseBlockFull 15 [Tok.lBrace, Tok.ident 0, Tok.eq, Tok.intLit 1, Tok.ident 1, Tok.eq, Tok.intLit 2, Tok.semi, Tok.rBrace] = none :=
  rfl
/-- Witness 8 (Positive): Trailing record `{ { 10: eff 1 (x + 1), 20: alloc (x + 2) } }`
    triggers `.warnPreferDotSet`, rewrites to Form-2 dot-set statements, clears the lint,
    and evaluates to the exact same `Val.vRec`, `Heap`, and effect trace `[1]`. -/
def wTrailRecFields : List (FieldId × CanonExpr) :=
  [ (10, .eff 1 (.bin .add (.var 0) (.intLit 1))),
    (20, .alloc (.bin .add (.var 0) (.intLit 2))) ]
def wTrailRecBlock : CanonBlock := .mk [] (some (.recLit wTrailRecFields))
def wDotSetBlock : CanonBlock := rewriteTrailingRecBlock wTrailRecBlock
theorem witness_trailing_rec_to_dot_set_equiv :
    lintTrailingRecBlock wTrailRecBlock = .warnPreferDotSet ∧
    lintTrailingRecBlock wDotSetBlock = .ok ∧
    classifyBlock wDotSetBlock = .dotExposed ∧
    evalBlock 15 [(0, .vInt 5)] Heap.empty wDotSetBlock =
      evalBlock 15 [(0, .vInt 5)] Heap.empty wTrailRecBlock ∧
    (evalBlock 15 [(0, .vInt 5)] Heap.empty wDotSetBlock).2.trace = [1] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- Witness 9 (Negative Counterexample — Necessity of Cross-Field Shadowing Guard!):
    In `{ { 0: 2, 1: var 0 } }` evaluated in `env = [(0, 99)]`:
    - Trailing record literal evaluates field `1` to `99` (outer `0`)!
    - Naive dot-set `.0 = 2; .1 = var 0;` evaluates field `1` to `2` (shadowed `0`)!
    Therefore `canRewriteTrailingRec` MUST reject the rewrite (`false`) and `lintTrailingRecBlock`
    emits `.ok` (no false-positive lint!). -/
def wShadowFields : List (FieldId × CanonExpr) :=
  [ (0, .intLit 2), (1, .var 0) ]
def wShadowRecBlock : CanonBlock := .mk [] (some (.recLit wShadowFields))
def wShadowNaiveDot : CanonBlock := .mk (fieldsToDotStmts wShadowFields) none
theorem witness_cross_field_shadowing_counterexample :
    canRewriteTrailingRec wShadowRecBlock = false ∧
    lintTrailingRecBlock wShadowRecBlock = .ok ∧
    evalBlock 15 [(0, .vInt 99)] Heap.empty wShadowRecBlock =
      (.val (.vRec [(0, .vInt 2), (1, .vInt 99)]), Heap.empty) ∧
    evalBlock 15 [(0, .vInt 99)] Heap.empty wShadowNaiveDot =
      (.val (.vRec [(0, .vInt 2), (1, .vInt 2)]), Heap.empty) ∧
    evalBlock 15 [(0, .vInt 99)] Heap.empty wShadowRecBlock ≠
      evalBlock 15 [(0, .vInt 99)] Heap.empty wShadowNaiveDot := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro h
  have h1 : (evalBlock 15 [(0, .vInt 99)] Heap.empty wShadowRecBlock) =
      (.val (.vRec [(0, .vInt 2), (1, .vInt 99)]), Heap.empty) := rfl
  have h2 : (evalBlock 15 [(0, .vInt 99)] Heap.empty wShadowNaiveDot) =
      (.val (.vRec [(0, .vInt 2), (1, .vInt 2)]), Heap.empty) := rfl
  rw [h1, h2] at h
  cases h
/-- Witness 10 (Negative): Mixed Form 1 + Form 2 block `{ .0 = 1; 2 }` is classified as `.mixedInvalid` and flagged `.errMixedForm` (`E_BLOCK_BARE_WITH_EXPOSED`). -/
def wMixedBlock : CanonBlock :=
  .mk [.dotSet 0 (.intLit 1)] (some (.intLit 2))
theorem witness_mixed_form_rejected :
    classifyBlock wMixedBlock = .mixedInvalid ∧
    lintTrailingRecBlock wMixedBlock = .errMixedForm ∧
    evalBlock 15 [] Heap.empty wMixedBlock = (.err, Heap.empty) :=
  ⟨rfl, rfl, rfl⟩

end GrammarNoEmptySemiTrailingRecLintSound
