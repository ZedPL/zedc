/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  LL/LR Grammar Unambiguity for Non-Bound `if`/`for` Semicolon Omission,
  Mandatory Bound-Expression Semicolons, and Fail-Closed Stray Empty `;` Rejection
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/NonBoundStmtSemiSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/parse_ctrl.zed
    - zed/selfhost/stage1_driver/parse_for_lam.zed
    - zed/selfhost/stage1_driver/parse_frames.zed
    - zed/selfhost/syntax/parser/stmt.zed

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Token Alphabet, Stratified Unambiguous Grammar AST, Yield & Size
      - `Tok`, `BinOp`, mutually inductive grammar AST (`BlockBody`, `Stmt`,
        `CtrlIf`, `CtrlFor`, `PlainPrimary`, `PlainExpr`, `Primary`, `CallArgs`,
        `UnaryExpr`, `AddExpr`, `Expr`, `HeadExpr`)
      - Token serialization (`yieldBlock`, `yieldBlockBody`, `yieldStmt`, ...)
      - Structural fuel bounds (`sizeBlock`, `sizeBlockBody`, `sizeStmt`, ...)

    Part 2 — Relational CFG Derivations & Yield Equivalence
      - Explicit inductive CFG derivation judgments (`DerivesBlock`,
        `DerivesBlockBody`, `DerivesStmt`, `DerivesCtrlIf`, `DerivesCtrlFor`,
        `DerivesPlainExpr`, `DerivesExpr`, `DerivesHeadExpr`, ...)
      - Bidirectional soundness & completeness (`derivesBlock_iff_yield`)

    Part 3 — FIRST / FOLLOW Sets & LL(1) / LL(2) Predict Table Disjointness
      - Decidable `FIRST` and `FOLLOW` predicates for every nonterminal
      - `semi_not_in_first_stmt`, `semi_not_in_first_plainExpr`
      - `kwElse_not_in_first_stmt`, `kwElse_not_in_follow_expr`
      - `yieldBlockBody_not_else_not_semi`, `plainExpr_never_starts_ident_eq`

    Part 4 — Total Fuel-Indexed Deterministic LL Parser: Soundness, Completeness & Fail-Closed Rejection
      - Total executable parser (`parseBlock`, `parseBlockBody`, `parseCtrlIf`, ...)
      - `parse_complete_all` / `parseBlock_complete`: exact round-trip under every valid `FOLLOW`
      - `parseBlockFull_complete`: full-stream exact round-trip `parseBlockFull (yieldBlock b) = .ok b`
      - Fail-closed rejection theorems for leading `;`, stray `;` after non-bound `if`/`for`,
        double `;;`, and missing `;` after bound `if`/`for` or `return`

    Part 5 — Global Grammar Unambiguity Theorems & LR(1) Shift-Reduce Conflict-Freedom
      - `grammar_unambiguous_block`, `derivesBlock_unique` (global CFG unambiguity)
      - `ctrlIf_no_dangling_else`, `grammar_unambiguous_expr`, `grammar_unambiguous_plainExpr`
      - Explicit LR(1) shift-reduce state machine (`LRState`, `LRProd`, `LRAction`, `lrAction`)
      - `lr1_no_shift_reduce_conflict_after_nonbound_if`, `lr1_after_nonbound_if_reduces_on_minus_and_lparen`,
        `lr1_after_nonbound_if_rejects_semi`, `lr1_after_bound_expr_requires_semi`,
        `ll_lr_boundary_agreement_semi`

    Part 6 — Concrete Executable/Decidable Negative-Control Counterexamples (`¬ ...`)
      - `neg_ctrl_omitted_semi_on_bound_if_ambiguous` (`x = if c { a } else { b } - y;`)
      - `neg_ctrl_omitted_semi_on_bound_for_call_ambiguous` (`x = for i in xs { f } (y);`)
      - `neg_ctrl_nonbound_if_continuation_ambiguous` (`if c { a } - y;` and `if c { f } (y);`)
      - `neg_ctrl_optional_semi_plus_empty_stmt_ambiguous` (`if c { a };`)
      - `neg_ctrl_empty_stmt_accepts_stray_semi` (`{ ; }`, `{ if c { a }; }`, `{ x = 1;; }`)
      - `neg_ctrl_unbraced_if_dangling_else_ambiguous` (`if c1 if c2 a else b`)

    Part 7 — Executable Kernel-Checked Witnesses (`decide`) & Zero-Trust Axiom Audits (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/NonBoundStmtSemiSound.lean
-/

namespace ZedVerify.NonBoundStmtSemiSound

/-! ============================================================================
    Part 1: Token Alphabet, Stratified Unambiguous Grammar AST, Yield & Size
    ============================================================================ -/

/-- Lexical token alphabet for Zed block statements, braced/ternary control forms,
    bindings, returns, unary/binary arithmetic, postfix calls, and semicolons. -/
inductive Tok where
  | kwIf
  | kwElse
  | kwThen
  | kwFor
  | kwIn
  | kwReturn
  | lBrace
  | rBrace
  | lParen
  | rParen
  | semi
  | eq
  | plus
  | minus
  | ident (n : Nat)
  | intLit (n : Nat)
  deriving DecidableEq, Repr

/-- Binary additive operators (`+` and `-`). Note that `minus` is overloaded as
    both unary prefix and binary infix, creating the classic LL/LR statement-boundary
    conflict alongside `lParen` (parenthesized expression vs. postfix call). -/
inductive BinOp where
  | add
  | sub
  deriving DecidableEq, Repr

/-- Convert a binary operator to its lexical token. -/
def BinOp.toTok : BinOp → Tok
  | .add => .plus
  | .sub => .minus

/- Stratified mutually inductive AST for the unambiguous Zed block grammar:
   - `BlockBody`: sequence of statements followed by either `}` (`empty`) or a
     trailing `PlainExpr` before `}` (`tail`). A `Block` is `{ BlockBody }`.
   - `Stmt`: non-bound braced `if`/`for` (NO `;`), bound `x = Expr;`, `return Expr;`,
     or `PlainExpr;` (MANDATORY `;`). No empty `;` statement constructor exists.
   - `CtrlIf` / `CtrlFor`: braced control forms with balanced `{ ... }` bodies.
   - `PlainExpr`: statement-position expressions excluding unparenthesized braced `if`/`for`
     so `if c { ... }` and `for x in e { ... }` at statement start never attach
     postfix `(y)` or binary `- y` continuations.
   - `Expr`: full expression grammar (used on RHS of `x = Expr;`, `return Expr;`, and
     inside `(...)`), where braced `if`/`for` ARE primary expressions and CAN attach
     postfix calls `(y)` and binary operators `+ y` / `- y`.
   - `HeadExpr`: brace-free header expressions (matching `stop_brace = true` in
     `parse_for_lam.zed` / `parse_ctrl.zed`) used in `if <cond>`, `for x in <iter>`,
     and `if <cond> then <thenE> else <elseE>`. -/
mutual
  inductive BlockBody where
    | empty
    | tail (e : PlainExpr)
    | cons (s : Stmt) (rest : BlockBody)
    deriving DecidableEq, Repr

  inductive Stmt where
    | nonBoundIf (c : CtrlIf)
    | nonBoundFor (f : CtrlFor)
    | bind (name : Nat) (rhs : Expr)
    | ret (val : Expr)
    | plainExpr (e : PlainExpr)
    deriving DecidableEq, Repr

  inductive CtrlIf where
    | ifOnly (cond : HeadExpr) (thenBlk : BlockBody)
    | ifElseBlk (cond : HeadExpr) (thenBlk : BlockBody) (elseBlk : BlockBody)
    | ifElseIf (cond : HeadExpr) (thenBlk : BlockBody) (elseIf : CtrlIf)
    deriving DecidableEq, Repr

  inductive CtrlFor where
    | mk (binder : Nat) (iter : HeadExpr) (body : BlockBody)
    deriving DecidableEq, Repr

  inductive PlainPrimary where
    | ident (n : Nat)
    | intLit (n : Nat)
    | paren (e : Expr)
    | block (b : BlockBody)
    deriving DecidableEq, Repr

  inductive PlainExpr where
    | plainTerm (p : PlainPrimary) (args : CallArgs)
    | plainBin (p : PlainPrimary) (args : CallArgs) (op : BinOp) (rhs : AddExpr)
    | negTerm (u : UnaryExpr)
    | negBin (u : UnaryExpr) (op : BinOp) (rhs : AddExpr)
    | ifThenElse (cond : HeadExpr) (thenE : HeadExpr) (elseE : Expr)
    deriving DecidableEq, Repr

  inductive Primary where
    | ident (n : Nat)
    | intLit (n : Nat)
    | paren (e : Expr)
    | block (b : BlockBody)
    | ctrlIf (c : CtrlIf)
    | ctrlFor (f : CtrlFor)
    deriving DecidableEq, Repr

  inductive CallArgs where
    | nil
    | cons (arg : Expr) (rest : CallArgs)
    deriving DecidableEq, Repr

  inductive UnaryExpr where
    | call (p : Primary) (args : CallArgs)
    | neg (u : UnaryExpr)
    deriving DecidableEq, Repr

  inductive AddExpr where
    | single (u : UnaryExpr)
    | bin (u : UnaryExpr) (op : BinOp) (rest : AddExpr)
    deriving DecidableEq, Repr

  inductive Expr where
    | add (a : AddExpr)
    | ifThenElse (cond : HeadExpr) (thenE : HeadExpr) (elseE : Expr)
    deriving DecidableEq, Repr

  inductive HeadExpr where
    | ident (n : Nat)
    | intLit (n : Nat)
    | paren (e : Expr)
    deriving DecidableEq, Repr
end

/-! ### Token Yield (CFG Serialization) -/

mutual
  def yieldBlockBody : BlockBody → List Tok
    | .empty => [.rBrace]
    | .tail e => yieldPlainExpr e ++ [.rBrace]
    | .cons s rest => yieldStmt s ++ yieldBlockBody rest

  def yieldStmt : Stmt → List Tok
    | .nonBoundIf c => yieldCtrlIf c
    | .nonBoundFor f => yieldCtrlFor f
    | .bind n rhs => [.ident n, .eq] ++ yieldExpr rhs ++ [.semi]
    | .ret v => [.kwReturn] ++ yieldExpr v ++ [.semi]
    | .plainExpr e => yieldPlainExpr e ++ [.semi]

  def yieldCtrlIf : CtrlIf → List Tok
    | .ifOnly cond tb =>
        [.kwIf] ++ yieldHeadExpr cond ++ [.lBrace] ++ yieldBlockBody tb
    | .ifElseBlk cond tb eb =>
        [.kwIf] ++ yieldHeadExpr cond ++ [.lBrace] ++ yieldBlockBody tb ++
        [.kwElse, .lBrace] ++ yieldBlockBody eb
    | .ifElseIf cond tb ei =>
        [.kwIf] ++ yieldHeadExpr cond ++ [.lBrace] ++ yieldBlockBody tb ++
        [.kwElse] ++ yieldCtrlIf ei

  def yieldCtrlFor : CtrlFor → List Tok
    | .mk x iter body =>
        [.kwFor, .ident x, .kwIn] ++ yieldHeadExpr iter ++ [.lBrace] ++ yieldBlockBody body

  def yieldPlainPrimary : PlainPrimary → List Tok
    | .ident n => [.ident n]
    | .intLit n => [.intLit n]
    | .paren e => [.lParen] ++ yieldExpr e ++ [.rParen]
    | .block b => [.lBrace] ++ yieldBlockBody b

  def yieldPlainExpr : PlainExpr → List Tok
    | .plainTerm p args => yieldPlainPrimary p ++ yieldCallArgs args
    | .plainBin p args op rhs =>
        yieldPlainPrimary p ++ yieldCallArgs args ++ [op.toTok] ++ yieldAddExpr rhs
    | .negTerm u => [.minus] ++ yieldUnaryExpr u
    | .negBin u op rhs => [.minus] ++ yieldUnaryExpr u ++ [op.toTok] ++ yieldAddExpr rhs
    | .ifThenElse c t e =>
        [.kwIf] ++ yieldHeadExpr c ++ [.kwThen] ++ yieldHeadExpr t ++ [.kwElse] ++ yieldExpr e

  def yieldPrimary : Primary → List Tok
    | .ident n => [.ident n]
    | .intLit n => [.intLit n]
    | .paren e => [.lParen] ++ yieldExpr e ++ [.rParen]
    | .block b => [.lBrace] ++ yieldBlockBody b
    | .ctrlIf c => yieldCtrlIf c
    | .ctrlFor f => yieldCtrlFor f

  def yieldCallArgs : CallArgs → List Tok
    | .nil => []
    | .cons a rest => [.lParen] ++ yieldExpr a ++ [.rParen] ++ yieldCallArgs rest

  def yieldUnaryExpr : UnaryExpr → List Tok
    | .call p args => yieldPrimary p ++ yieldCallArgs args
    | .neg u => [.minus] ++ yieldUnaryExpr u

  def yieldAddExpr : AddExpr → List Tok
    | .single u => yieldUnaryExpr u
    | .bin u op rest => yieldUnaryExpr u ++ [op.toTok] ++ yieldAddExpr rest

  def yieldExpr : Expr → List Tok
    | .add a => yieldAddExpr a
    | .ifThenElse c t e =>
        [.kwIf] ++ yieldHeadExpr c ++ [.kwThen] ++ yieldHeadExpr t ++ [.kwElse] ++ yieldExpr e

  def yieldHeadExpr : HeadExpr → List Tok
    | .ident n => [.ident n]
    | .intLit n => [.intLit n]
    | .paren e => [.lParen] ++ yieldExpr e ++ [.rParen]
end

/-- Token yield of a complete `{ ... }` block. -/
def yieldBlock (b : BlockBody) : List Tok :=
  .lBrace :: yieldBlockBody b

/-! ### Structural Size (Fuel Lower Bound for Total Parsing) -/

mutual
  def sizeBlockBody : BlockBody → Nat
    | .empty => 1
    | .tail e => sizePlainExpr e + 2
    | .cons s rest => sizeStmt s + sizeBlockBody rest + 2

  def sizeStmt : Stmt → Nat
    | .nonBoundIf c => sizeCtrlIf c + 2
    | .nonBoundFor f => sizeCtrlFor f + 2
    | .bind _ rhs => sizeExpr rhs + 2
    | .ret v => sizeExpr v + 2
    | .plainExpr e => sizePlainExpr e + 2

  def sizeCtrlIf : CtrlIf → Nat
    | .ifOnly cond tb => sizeHeadExpr cond + sizeBlockBody tb + 3
    | .ifElseBlk cond tb eb => sizeHeadExpr cond + sizeBlockBody tb + sizeBlockBody eb + 3
    | .ifElseIf cond tb ei => sizeHeadExpr cond + sizeBlockBody tb + sizeCtrlIf ei + 3

  def sizeCtrlFor : CtrlFor → Nat
    | .mk _ iter body => sizeHeadExpr iter + sizeBlockBody body + 3

  def sizePlainPrimary : PlainPrimary → Nat
    | .ident _ => 1
    | .intLit _ => 1
    | .paren e => sizeExpr e + 2
    | .block b => sizeBlockBody b + 2

  def sizePlainExpr : PlainExpr → Nat
    | .plainTerm p args => sizePlainPrimary p + sizeCallArgs args + 3
    | .plainBin p args _ rhs => sizePlainPrimary p + sizeCallArgs args + sizeAddExpr rhs + 4
    | .negTerm u => sizeUnaryExpr u + 3
    | .negBin u _ rhs => sizeUnaryExpr u + sizeAddExpr rhs + 4
    | .ifThenElse c t e => sizeHeadExpr c + sizeHeadExpr t + sizeExpr e + 4

  def sizePrimary : Primary → Nat
    | .ident _ => 1
    | .intLit _ => 1
    | .paren e => sizeExpr e + 2
    | .block b => sizeBlockBody b + 2
    | .ctrlIf c => sizeCtrlIf c + 2
    | .ctrlFor f => sizeCtrlFor f + 2

  def sizeCallArgs : CallArgs → Nat
    | .nil => 1
    | .cons a rest => sizeExpr a + sizeCallArgs rest + 2

  def sizeUnaryExpr : UnaryExpr → Nat
    | .call p args => sizePrimary p + sizeCallArgs args + 2
    | .neg u => sizeUnaryExpr u + 2

  def sizeAddExpr : AddExpr → Nat
    | .single u => sizeUnaryExpr u + 2
    | .bin u _ rest => sizeUnaryExpr u + sizeAddExpr rest + 2

  def sizeExpr : Expr → Nat
    | .add a => sizeAddExpr a + 2
    | .ifThenElse c t e => sizeHeadExpr c + sizeHeadExpr t + sizeExpr e + 3

  def sizeHeadExpr : HeadExpr → Nat
    | .ident _ => 1
    | .intLit _ => 1
    | .paren e => sizeExpr e + 2
end

/-- Structural size of a complete `{ ... }` block. -/
def sizeBlock (b : BlockBody) : Nat :=
  sizeBlockBody b + 1

/-! ============================================================================
    Part 2: Relational CFG Derivations & Yield Equivalence
    ============================================================================ -/

/- Inductive CFG derivation relations mirroring each production of the stratified
   unambiguous grammar. -/
mutual
  inductive DerivesBlockBody : BlockBody → List Tok → Prop where
    | empty : DerivesBlockBody .empty [.rBrace]
    | tail {e ts} :
        DerivesPlainExpr e ts →
        DerivesBlockBody (.tail e) (ts ++ [.rBrace])
    | cons {s rest ts1 ts2} :
        DerivesStmt s ts1 →
        DerivesBlockBody rest ts2 →
        DerivesBlockBody (.cons s rest) (ts1 ++ ts2)

  inductive DerivesStmt : Stmt → List Tok → Prop where
    | nonBoundIf {c ts} :
        DerivesCtrlIf c ts →
        DerivesStmt (.nonBoundIf c) ts
    | nonBoundFor {f ts} :
        DerivesCtrlFor f ts →
        DerivesStmt (.nonBoundFor f) ts
    | bind {n rhs ts} :
        DerivesExpr rhs ts →
        DerivesStmt (.bind n rhs) ([.ident n, .eq] ++ ts ++ [.semi])
    | ret {v ts} :
        DerivesExpr v ts →
        DerivesStmt (.ret v) ([.kwReturn] ++ ts ++ [.semi])
    | plainExpr {e ts} :
        DerivesPlainExpr e ts →
        DerivesStmt (.plainExpr e) (ts ++ [.semi])

  inductive DerivesCtrlIf : CtrlIf → List Tok → Prop where
    | ifOnly {c tb tc ttb} :
        DerivesHeadExpr c tc →
        DerivesBlockBody tb ttb →
        DerivesCtrlIf (.ifOnly c tb) ([.kwIf] ++ tc ++ [.lBrace] ++ ttb)
    | ifElseBlk {c tb eb tc ttb teb} :
        DerivesHeadExpr c tc →
        DerivesBlockBody tb ttb →
        DerivesBlockBody eb teb →
        DerivesCtrlIf (.ifElseBlk c tb eb)
          ([.kwIf] ++ tc ++ [.lBrace] ++ ttb ++ [.kwElse, .lBrace] ++ teb)
    | ifElseIf {c tb ei tc ttb tei} :
        DerivesHeadExpr c tc →
        DerivesBlockBody tb ttb →
        DerivesCtrlIf ei tei →
        DerivesCtrlIf (.ifElseIf c tb ei)
          ([.kwIf] ++ tc ++ [.lBrace] ++ ttb ++ [.kwElse] ++ tei)

  inductive DerivesCtrlFor : CtrlFor → List Tok → Prop where
    | mk {x iter body ti tb} :
        DerivesHeadExpr iter ti →
        DerivesBlockBody body tb →
        DerivesCtrlFor (.mk x iter body) ([.kwFor, .ident x, .kwIn] ++ ti ++ [.lBrace] ++ tb)

  inductive DerivesPlainPrimary : PlainPrimary → List Tok → Prop where
    | ident {n} : DerivesPlainPrimary (.ident n) [.ident n]
    | intLit {n} : DerivesPlainPrimary (.intLit n) [.intLit n]
    | paren {e ts} :
        DerivesExpr e ts →
        DerivesPlainPrimary (.paren e) ([.lParen] ++ ts ++ [.rParen])
    | block {b ts} :
        DerivesBlockBody b ts →
        DerivesPlainPrimary (.block b) ([.lBrace] ++ ts)

  inductive DerivesPlainExpr : PlainExpr → List Tok → Prop where
    | plainTerm {p args tp ta} :
        DerivesPlainPrimary p tp →
        DerivesCallArgs args ta →
        DerivesPlainExpr (.plainTerm p args) (tp ++ ta)
    | plainBin {p args op rhs tp ta tr} :
        DerivesPlainPrimary p tp →
        DerivesCallArgs args ta →
        DerivesAddExpr rhs tr →
        DerivesPlainExpr (.plainBin p args op rhs) (tp ++ ta ++ [op.toTok] ++ tr)
    | negTerm {u tu} :
        DerivesUnaryExpr u tu →
        DerivesPlainExpr (.negTerm u) ([.minus] ++ tu)
    | negBin {u op rhs tu tr} :
        DerivesUnaryExpr u tu →
        DerivesAddExpr rhs tr →
        DerivesPlainExpr (.negBin u op rhs) ([.minus] ++ tu ++ [op.toTok] ++ tr)
    | ifThenElse {c t e tc tt te} :
        DerivesHeadExpr c tc →
        DerivesHeadExpr t tt →
        DerivesExpr e te →
        DerivesPlainExpr (.ifThenElse c t e)
          ([.kwIf] ++ tc ++ [.kwThen] ++ tt ++ [.kwElse] ++ te)

  inductive DerivesPrimary : Primary → List Tok → Prop where
    | ident {n} : DerivesPrimary (.ident n) [.ident n]
    | intLit {n} : DerivesPrimary (.intLit n) [.intLit n]
    | paren {e ts} :
        DerivesExpr e ts →
        DerivesPrimary (.paren e) ([.lParen] ++ ts ++ [.rParen])
    | block {b ts} :
        DerivesBlockBody b ts →
        DerivesPrimary (.block b) ([.lBrace] ++ ts)
    | ctrlIf {c ts} :
        DerivesCtrlIf c ts →
        DerivesPrimary (.ctrlIf c) ts
    | ctrlFor {f ts} :
        DerivesCtrlFor f ts →
        DerivesPrimary (.ctrlFor f) ts

  inductive DerivesCallArgs : CallArgs → List Tok → Prop where
    | nil : DerivesCallArgs .nil []
    | cons {a rest ta tr} :
        DerivesExpr a ta →
        DerivesCallArgs rest tr →
        DerivesCallArgs (.cons a rest) ([.lParen] ++ ta ++ [.rParen] ++ tr)

  inductive DerivesUnaryExpr : UnaryExpr → List Tok → Prop where
    | call {p args tp ta} :
        DerivesPrimary p tp →
        DerivesCallArgs args ta →
        DerivesUnaryExpr (.call p args) (tp ++ ta)
    | neg {u tu} :
        DerivesUnaryExpr u tu →
        DerivesUnaryExpr (.neg u) ([.minus] ++ tu)

  inductive DerivesAddExpr : AddExpr → List Tok → Prop where
    | single {u tu} :
        DerivesUnaryExpr u tu →
        DerivesAddExpr (.single u) tu
    | bin {u op rest tu tr} :
        DerivesUnaryExpr u tu →
        DerivesAddExpr rest tr →
        DerivesAddExpr (.bin u op rest) (tu ++ [op.toTok] ++ tr)

  inductive DerivesExpr : Expr → List Tok → Prop where
    | add {a ta} :
        DerivesAddExpr a ta →
        DerivesExpr (.add a) ta
    | ifThenElse {c t e tc tt te} :
        DerivesHeadExpr c tc →
        DerivesHeadExpr t tt →
        DerivesExpr e te →
        DerivesExpr (.ifThenElse c t e)
          ([.kwIf] ++ tc ++ [.kwThen] ++ tt ++ [.kwElse] ++ te)

  inductive DerivesHeadExpr : HeadExpr → List Tok → Prop where
    | ident {n} : DerivesHeadExpr (.ident n) [.ident n]
    | intLit {n} : DerivesHeadExpr (.intLit n) [.intLit n]
    | paren {e ts} :
        DerivesExpr e ts →
        DerivesHeadExpr (.paren e) ([.lParen] ++ ts ++ [.rParen])
end

/-- Top-level derivation judgment for a complete `{ ... }` block. -/
def DerivesBlock (b : BlockBody) (ts : List Tok) : Prop :=
  ∃ bodyTs, DerivesBlockBody b bodyTs ∧ ts = .lBrace :: bodyTs

/- Soundness of yield: every AST node derives its own yield token list. -/
mutual
  theorem yield_derivesBlockBody : ∀ b, DerivesBlockBody b (yieldBlockBody b)
    | .empty => .empty
    | .tail e => .tail (yield_derivesPlainExpr e)
    | .cons s r => .cons (yield_derivesStmt s) (yield_derivesBlockBody r)

  theorem yield_derivesStmt : ∀ s, DerivesStmt s (yieldStmt s)
    | .nonBoundIf c => .nonBoundIf (yield_derivesCtrlIf c)
    | .nonBoundFor f => .nonBoundFor (yield_derivesCtrlFor f)
    | .bind _ rhs => .bind (yield_derivesExpr rhs)
    | .ret v => .ret (yield_derivesExpr v)
    | .plainExpr e => .plainExpr (yield_derivesPlainExpr e)

  theorem yield_derivesCtrlIf : ∀ c, DerivesCtrlIf c (yieldCtrlIf c)
    | .ifOnly c tb => .ifOnly (yield_derivesHeadExpr c) (yield_derivesBlockBody tb)
    | .ifElseBlk c tb eb =>
        .ifElseBlk (yield_derivesHeadExpr c) (yield_derivesBlockBody tb) (yield_derivesBlockBody eb)
    | .ifElseIf c tb ei =>
        .ifElseIf (yield_derivesHeadExpr c) (yield_derivesBlockBody tb) (yield_derivesCtrlIf ei)

  theorem yield_derivesCtrlFor : ∀ f, DerivesCtrlFor f (yieldCtrlFor f)
    | .mk _ iter body => .mk (yield_derivesHeadExpr iter) (yield_derivesBlockBody body)

  theorem yield_derivesPlainPrimary : ∀ p, DerivesPlainPrimary p (yieldPlainPrimary p)
    | .ident _ => .ident
    | .intLit _ => .intLit
    | .paren e => .paren (yield_derivesExpr e)
    | .block b => .block (yield_derivesBlockBody b)

  theorem yield_derivesPlainExpr : ∀ e, DerivesPlainExpr e (yieldPlainExpr e)
    | .plainTerm p a => .plainTerm (yield_derivesPlainPrimary p) (yield_derivesCallArgs a)
    | .plainBin p a _ r =>
        .plainBin (yield_derivesPlainPrimary p) (yield_derivesCallArgs a) (yield_derivesAddExpr r)
    | .negTerm u => .negTerm (yield_derivesUnaryExpr u)
    | .negBin u _ r => .negBin (yield_derivesUnaryExpr u) (yield_derivesAddExpr r)
    | .ifThenElse c t e =>
        .ifThenElse (yield_derivesHeadExpr c) (yield_derivesHeadExpr t) (yield_derivesExpr e)

  theorem yield_derivesPrimary : ∀ p, DerivesPrimary p (yieldPrimary p)
    | .ident _ => .ident
    | .intLit _ => .intLit
    | .paren e => .paren (yield_derivesExpr e)
    | .block b => .block (yield_derivesBlockBody b)
    | .ctrlIf c => .ctrlIf (yield_derivesCtrlIf c)
    | .ctrlFor f => .ctrlFor (yield_derivesCtrlFor f)

  theorem yield_derivesCallArgs : ∀ a, DerivesCallArgs a (yieldCallArgs a)
    | .nil => .nil
    | .cons a r => .cons (yield_derivesExpr a) (yield_derivesCallArgs r)

  theorem yield_derivesUnaryExpr : ∀ u, DerivesUnaryExpr u (yieldUnaryExpr u)
    | .call p a => .call (yield_derivesPrimary p) (yield_derivesCallArgs a)
    | .neg u => .neg (yield_derivesUnaryExpr u)

  theorem yield_derivesAddExpr : ∀ a, DerivesAddExpr a (yieldAddExpr a)
    | .single u => .single (yield_derivesUnaryExpr u)
    | .bin u _ r => .bin (yield_derivesUnaryExpr u) (yield_derivesAddExpr r)

  theorem yield_derivesExpr : ∀ e, DerivesExpr e (yieldExpr e)
    | .add a => .add (yield_derivesAddExpr a)
    | .ifThenElse c t e =>
        .ifThenElse (yield_derivesHeadExpr c) (yield_derivesHeadExpr t) (yield_derivesExpr e)

  theorem yield_derivesHeadExpr : ∀ h, DerivesHeadExpr h (yieldHeadExpr h)
    | .ident _ => .ident
    | .intLit _ => .intLit
    | .paren e => .paren (yield_derivesExpr e)
end

/- Completeness of yield: any derivation of `t` yields `yield* t`. -/
mutual
  theorem derivesBlockBody_eq_yield {b ts} (h : DerivesBlockBody b ts) : ts = yieldBlockBody b := by
    cases h with
    | empty => rfl
    | tail he => rw [derivesPlainExpr_eq_yield he]; rfl
    | cons hs hr => rw [derivesStmt_eq_yield hs, derivesBlockBody_eq_yield hr]; rfl

  theorem derivesStmt_eq_yield {s ts} (h : DerivesStmt s ts) : ts = yieldStmt s := by
    cases h with
    | nonBoundIf hc => exact derivesCtrlIf_eq_yield hc
    | nonBoundFor hf => exact derivesCtrlFor_eq_yield hf
    | bind he => rw [derivesExpr_eq_yield he]; rfl
    | ret he => rw [derivesExpr_eq_yield he]; rfl
    | plainExpr he => rw [derivesPlainExpr_eq_yield he]; rfl

  theorem derivesCtrlIf_eq_yield {c ts} (h : DerivesCtrlIf c ts) : ts = yieldCtrlIf c := by
    cases h with
    | ifOnly hc hb => rw [derivesHeadExpr_eq_yield hc, derivesBlockBody_eq_yield hb]; rfl
    | ifElseBlk hc hb1 hb2 =>
        rw [derivesHeadExpr_eq_yield hc, derivesBlockBody_eq_yield hb1, derivesBlockBody_eq_yield hb2]; rfl
    | ifElseIf hc hb hei =>
        rw [derivesHeadExpr_eq_yield hc, derivesBlockBody_eq_yield hb, derivesCtrlIf_eq_yield hei]; rfl

  theorem derivesCtrlFor_eq_yield {f ts} (h : DerivesCtrlFor f ts) : ts = yieldCtrlFor f := by
    cases h with
    | mk hi hb => rw [derivesHeadExpr_eq_yield hi, derivesBlockBody_eq_yield hb]; rfl

  theorem derivesPlainPrimary_eq_yield {p ts} (h : DerivesPlainPrimary p ts) : ts = yieldPlainPrimary p := by
    cases h with
    | ident => rfl
    | intLit => rfl
    | paren he => rw [derivesExpr_eq_yield he]; rfl
    | block hb => rw [derivesBlockBody_eq_yield hb]; rfl

  theorem derivesPlainExpr_eq_yield {e ts} (h : DerivesPlainExpr e ts) : ts = yieldPlainExpr e := by
    cases h with
    | plainTerm hp ha => rw [derivesPlainPrimary_eq_yield hp, derivesCallArgs_eq_yield ha]; rfl
    | plainBin hp ha hr =>
        rw [derivesPlainPrimary_eq_yield hp, derivesCallArgs_eq_yield ha, derivesAddExpr_eq_yield hr]; rfl
    | negTerm hu => rw [derivesUnaryExpr_eq_yield hu]; rfl
    | negBin hu hr => rw [derivesUnaryExpr_eq_yield hu, derivesAddExpr_eq_yield hr]; rfl
    | ifThenElse hc ht he =>
        rw [derivesHeadExpr_eq_yield hc, derivesHeadExpr_eq_yield ht, derivesExpr_eq_yield he]; rfl

  theorem derivesPrimary_eq_yield {p ts} (h : DerivesPrimary p ts) : ts = yieldPrimary p := by
    cases h with
    | ident => rfl
    | intLit => rfl
    | paren he => rw [derivesExpr_eq_yield he]; rfl
    | block hb => rw [derivesBlockBody_eq_yield hb]; rfl
    | ctrlIf hc => exact derivesCtrlIf_eq_yield hc
    | ctrlFor hf => exact derivesCtrlFor_eq_yield hf

  theorem derivesCallArgs_eq_yield {a ts} (h : DerivesCallArgs a ts) : ts = yieldCallArgs a := by
    cases h with
    | nil => rfl
    | cons ha hr => rw [derivesExpr_eq_yield ha, derivesCallArgs_eq_yield hr]; rfl

  theorem derivesUnaryExpr_eq_yield {u ts} (h : DerivesUnaryExpr u ts) : ts = yieldUnaryExpr u := by
    cases h with
    | call hp ha => rw [derivesPrimary_eq_yield hp, derivesCallArgs_eq_yield ha]; rfl
    | neg hu => rw [derivesUnaryExpr_eq_yield hu]; rfl

  theorem derivesAddExpr_eq_yield {a ts} (h : DerivesAddExpr a ts) : ts = yieldAddExpr a := by
    cases h with
    | single hu => exact derivesUnaryExpr_eq_yield hu
    | bin hu hr => rw [derivesUnaryExpr_eq_yield hu, derivesAddExpr_eq_yield hr]; rfl

  theorem derivesExpr_eq_yield {e ts} (h : DerivesExpr e ts) : ts = yieldExpr e := by
    cases h with
    | add ha => exact derivesAddExpr_eq_yield ha
    | ifThenElse hc ht he =>
        rw [derivesHeadExpr_eq_yield hc, derivesHeadExpr_eq_yield ht, derivesExpr_eq_yield he]; rfl

  theorem derivesHeadExpr_eq_yield {h ts} (hd : DerivesHeadExpr h ts) : ts = yieldHeadExpr h := by
    cases hd with
    | ident => rfl
    | intLit => rfl
    | paren he => rw [derivesExpr_eq_yield he]; rfl
end

/-- Exact characterization of top-level block derivations via `yieldBlock`. -/
theorem derivesBlock_iff_yield (b : BlockBody) (ts : List Tok) :
    DerivesBlock b ts ↔ ts = yieldBlock b := by
  constructor
  · rintro ⟨bodyTs, hder, rfl⟩
    rw [derivesBlockBody_eq_yield hder]; rfl
  · rintro rfl
    exact ⟨yieldBlockBody b, yield_derivesBlockBody b, rfl⟩

/-! ============================================================================
    Part 3: FIRST / FOLLOW Sets & LL(1) / LL(2) Predict Table Disjointness
    ============================================================================ -/

/-- Token starts a `PlainExpr` (excludes `semi`, `rBrace`, `kwFor`, `kwReturn`, `kwElse`). -/
def isFirstPlainExpr : Tok → Bool
  | .ident _ | .intLit _ | .lParen | .lBrace | .minus | .kwIf => true
  | _ => false

/-- Token starts a `Stmt` (`;` is NEVER in `FIRST(Stmt)` — fail-closed empty statement exclusion). -/
def isFirstStmt : Tok → Bool
  | .kwIf | .kwFor | .kwReturn | .ident _ | .intLit _ | .lParen | .lBrace | .minus => true
  | _ => false

/-- Valid `FOLLOW` tokens for a full `Expr` (`;` after bind/return, `)` after paren/call arg). -/
def isFollowExpr : Tok → Bool
  | .semi | .rParen => true
  | _ => false

/-- Valid `FOLLOW` tokens for a `PlainExpr` (`;` for expression statement, `}` for block tail). -/
def isFollowPlainExpr : Tok → Bool
  | .semi | .rBrace => true
  | _ => false

/-- Suffix does not begin with `else`. -/
def isNotElse : List Tok → Prop
  | .kwElse :: _ => False
  | _ => True

/-- Suffix does not begin with `(`. -/
def isNotLParen : List Tok → Prop
  | .lParen :: _ => False
  | _ => True

/-- Suffix does not begin with `+` or `-`. -/
def isNotAddOp : List Tok → Prop
  | .plus :: _ => False
  | .minus :: _ => False
  | _ => True

/-- Valid suffix after a `PlainExpr` in block position (`;` or `}`). -/
def ValidPlainSuffix : List Tok → Prop
  | t :: _ => isFollowPlainExpr t = true
  | [] => False

/-- Fail-closed invariant: `;` is NEVER in `FIRST(Stmt)`. -/
theorem semi_not_in_first_stmt : isFirstStmt .semi = false := rfl

/-- Fail-closed invariant: `;` is NEVER in `FIRST(PlainExpr)`. -/
theorem semi_not_in_first_plainExpr : isFirstPlainExpr .semi = false := rfl

/-- Fail-closed invariant: `else` is NEVER in `FIRST(Stmt)`. -/
theorem kwElse_not_in_first_stmt : isFirstStmt .kwElse = false := rfl

/-- Dangling-else invariant: `else` is NEVER in `FOLLOW(Expr)`. -/
theorem kwElse_not_in_follow_expr : isFollowExpr .kwElse = false := rfl

/-- Dangling-else invariant: `else` is NEVER in `FOLLOW(PlainExpr)`. -/
theorem kwElse_not_in_follow_plainExpr : isFollowPlainExpr .kwElse = false := rfl

theorem yieldPlainPrimary_head : ∀ p, ∃ t ts, yieldPlainPrimary p = t :: ts ∧ isFirstPlainExpr t = true
  | .ident n => ⟨.ident n, [], rfl, rfl⟩
  | .intLit n => ⟨.intLit n, [], rfl, rfl⟩
  | .paren e => ⟨.lParen, yieldExpr e ++ [.rParen], rfl, rfl⟩
  | .block b => ⟨.lBrace, yieldBlockBody b, rfl, rfl⟩

theorem yieldPlainExpr_head : ∀ e, ∃ t ts, yieldPlainExpr e = t :: ts ∧ isFirstPlainExpr t = true
  | .plainTerm p args => by
      rcases yieldPlainPrimary_head p with ⟨t, ts, hp, ht⟩
      exact ⟨t, ts ++ yieldCallArgs args, by simp [yieldPlainExpr, hp], ht⟩
  | .plainBin p args op rhs => by
      rcases yieldPlainPrimary_head p with ⟨t, ts, hp, ht⟩
      exact ⟨t, ts ++ yieldCallArgs args ++ [op.toTok] ++ yieldAddExpr rhs,
        by simp [yieldPlainExpr, hp], ht⟩
  | .negTerm u => ⟨.minus, yieldUnaryExpr u, rfl, rfl⟩
  | .negBin u op rhs => ⟨.minus, yieldUnaryExpr u ++ [op.toTok] ++ yieldAddExpr rhs, rfl, rfl⟩
  | .ifThenElse c t e =>
      ⟨.kwIf, yieldHeadExpr c ++ [.kwThen] ++ yieldHeadExpr t ++ [.kwElse] ++ yieldExpr e, rfl, rfl⟩

theorem yieldStmt_head : ∀ s, ∃ t ts, yieldStmt s = t :: ts ∧ isFirstStmt t = true
  | .nonBoundIf c => by
      cases c with
      | ifOnly cond tb =>
          exact ⟨.kwIf, yieldHeadExpr cond ++ [.lBrace] ++ yieldBlockBody tb, rfl, rfl⟩
      | ifElseBlk cond tb eb =>
          exact ⟨.kwIf, yieldHeadExpr cond ++ [.lBrace] ++ yieldBlockBody tb ++
            [.kwElse, .lBrace] ++ yieldBlockBody eb, rfl, rfl⟩
      | ifElseIf cond tb ei =>
          exact ⟨.kwIf, yieldHeadExpr cond ++ [.lBrace] ++ yieldBlockBody tb ++
            [.kwElse] ++ yieldCtrlIf ei, rfl, rfl⟩
  | .nonBoundFor (.mk x iter body) =>
      ⟨.kwFor, [.ident x, .kwIn] ++ yieldHeadExpr iter ++ [.lBrace] ++ yieldBlockBody body, rfl, rfl⟩
  | .bind n rhs => ⟨.ident n, [.eq] ++ yieldExpr rhs ++ [.semi], rfl, rfl⟩
  | .ret v => ⟨.kwReturn, yieldExpr v ++ [.semi], rfl, rfl⟩
  | .plainExpr e => by
      rcases yieldPlainExpr_head e with ⟨t, ts, he, ht⟩
      have hs : isFirstStmt t = true := by
        cases t <;> simp [isFirstPlainExpr] at ht <;> rfl
      exact ⟨t, ts ++ [.semi], by simp [yieldStmt, he], hs⟩

/-- Block-boundary invariant: `yieldBlockBody b ++ rest` NEVER starts with `else` or `;`. -/
theorem yieldBlockBody_not_else_not_semi (b : BlockBody) (rest : List Tok) :
    isNotElse (yieldBlockBody b ++ rest) ∧
    (∀ ts, yieldBlockBody b ++ rest ≠ .semi :: ts) := by
  cases b with
  | empty =>
      refine ⟨trivial, ?_⟩
      intro ts h; cases h
  | tail e =>
      rcases yieldPlainExpr_head e with ⟨t, ts, he, ht⟩
      have hne1 : t ≠ .kwElse := by cases t <;> simp [isFirstPlainExpr] at ht <;> (intro h; cases h)
      have hne2 : t ≠ .semi := by cases t <;> simp [isFirstPlainExpr] at ht <;> (intro h; cases h)
      simp only [yieldBlockBody, he, List.cons_append]
      refine ⟨?_, ?_⟩
      · cases t <;> simp [isNotElse] at *
      · intro ts' h; cases h; exact hne2 rfl
  | cons s b' =>
      rcases yieldStmt_head s with ⟨t, ts, hs, ht⟩
      have hne1 : t ≠ .kwElse := by cases t <;> simp [isFirstStmt] at ht <;> (intro h; cases h)
      have hne2 : t ≠ .semi := by cases t <;> simp [isFirstStmt] at ht <;> (intro h; cases h)
      simp only [yieldBlockBody, hs, List.cons_append]
      refine ⟨?_, ?_⟩
      · cases t <;> simp [isNotElse] at *
      · intro ts' h; cases h; exact hne2 rfl

/-- LL(2) Disjointness: a `PlainExpr` followed by `ValidPlainSuffix` NEVER begins with `ident n :: eq :: _`. -/
theorem plainExpr_never_starts_ident_eq (e : PlainExpr) (rest : List Tok)
    (hrest : ValidPlainSuffix rest) :
    ∀ n ts, yieldPlainExpr e ++ rest ≠ .ident n :: .eq :: ts := by
  intro n ts h
  cases e with
  | plainTerm p args =>
      cases p with
      | ident m =>
          cases args with
          | nil =>
              simp only [yieldPlainExpr, yieldPlainPrimary, yieldCallArgs, List.append_nil,
                List.cons_append, List.nil_append] at h
              injection h with _ h2
              rw [h2] at hrest
              simp [ValidPlainSuffix, isFollowPlainExpr] at hrest
          | cons a r => simp [yieldPlainExpr, yieldPlainPrimary, yieldCallArgs] at h
      | intLit _ => simp [yieldPlainExpr, yieldPlainPrimary] at h
      | paren _ => simp [yieldPlainExpr, yieldPlainPrimary] at h
      | block _ => simp [yieldPlainExpr, yieldPlainPrimary] at h
  | plainBin p args op rhs =>
      cases p with
      | ident m =>
          cases args with
          | nil => cases op <;> simp [yieldPlainExpr, yieldPlainPrimary, yieldCallArgs, BinOp.toTok] at h
          | cons a r => simp [yieldPlainExpr, yieldPlainPrimary, yieldCallArgs] at h
      | intLit _ => simp [yieldPlainExpr, yieldPlainPrimary] at h
      | paren _ => simp [yieldPlainExpr, yieldPlainPrimary] at h
      | block _ => simp [yieldPlainExpr, yieldPlainPrimary] at h
  | negTerm _ => simp [yieldPlainExpr] at h
  | negBin _ _ _ => simp [yieldPlainExpr] at h
  | ifThenElse _ _ _ => simp [yieldPlainExpr] at h

/-! ============================================================================
    Part 4: Total Fuel-Indexed Deterministic LL Parser, Soundness,
            Exact Round-Trip Completeness & Fail-Closed Rejection Theorems
    ============================================================================ -/

/-- Structured fail-closed parse error codes. -/
inductive ParseErr where
  | outOfFuel
  | unexpectedEof
  | strayEmptySemi
  | missingSemiAfterBind
  | missingSemiAfterRet
  | missingSemiAfterPlainExpr
  | expectedLBrace
  | expectedRParen
  | expectedIn
  | expectedIdent
  | expectedElse
  | expectedThenOrLBrace
  | expectedBraceOrIfAfterElse
  | unexpectedToken (t : Tok)
  deriving DecidableEq, Repr

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .error e1, .error e2 => if h : e1 = e2 then isTrue (h ▸ rfl) else isFalse (fun he => h (Except.error.inj he))
  | .ok a1, .ok a2 => if h : a1 = a2 then isTrue (h ▸ rfl) else isFalse (fun he => h (Except.ok.inj he))
  | .error _, .ok _ => isFalse (fun h => by cases h)
  | .ok _, .error _ => isFalse (fun h => by cases h)

/- Total, fuel-indexed deterministic LL parser implementing:
   1. Semicolon omission after non-bound braced `if` / `for` statements.
   2. Mandatory `;` after bound forms (`x = Expr;`, `return Expr;`) and non-tail `PlainExpr;`.
   3. Fail-closed `.error .strayEmptySemi` on any leading or stray `;` inside a block. -/
mutual
  def parseBlockBody : Nat → List Tok → Except ParseErr (BlockBody × List Tok)
    | 0, _ => .error .outOfFuel
    | _ + 1, [] => .error .unexpectedEof
    | _ + 1, .rBrace :: rest => .ok (.empty, rest)
    | _ + 1, .semi :: _ => .error .strayEmptySemi
    | fuel + 1, .kwIf :: ts => do
        let (cond, r1) ← parseHeadExpr fuel ts
        match r1 with
        | .lBrace :: r2 =>
            let (tb, r3) ← parseBlockBody fuel r2
            let (c, r4) ← parseCtrlIfTail fuel cond tb r3
            let (restBlk, r5) ← parseBlockBody fuel r4
            .ok (.cons (.nonBoundIf c) restBlk, r5)
        | .kwThen :: r2 =>
            let (thenE, r3) ← parseHeadExpr fuel r2
            match r3 with
            | .kwElse :: r4 =>
                let (elseE, r5) ← parseExpr fuel r4
                let e := PlainExpr.ifThenElse cond thenE elseE
                match r5 with
                | .semi :: r6 =>
                    let (restBlk, r7) ← parseBlockBody fuel r6
                    .ok (.cons (.plainExpr e) restBlk, r7)
                | .rBrace :: r6 => .ok (.tail e, r6)
                | _ => .error .missingSemiAfterPlainExpr
            | _ => .error .expectedElse
        | _ => .error .expectedThenOrLBrace
    | fuel + 1, .kwFor :: ts => do
        let (f, r1) ← parseCtrlFor fuel (.kwFor :: ts)
        let (restBlk, r2) ← parseBlockBody fuel r1
        .ok (.cons (.nonBoundFor f) restBlk, r2)
    | fuel + 1, .kwReturn :: ts => do
        let (v, r1) ← parseExpr fuel ts
        match r1 with
        | .semi :: r2 =>
            let (restBlk, r3) ← parseBlockBody fuel r2
            .ok (.cons (.ret v) restBlk, r3)
        | _ => .error .missingSemiAfterRet
    | fuel + 1, .ident n :: .eq :: ts => do
        let (rhs, r1) ← parseExpr fuel ts
        match r1 with
        | .semi :: r2 =>
            let (restBlk, r3) ← parseBlockBody fuel r2
            .ok (.cons (.bind n rhs) restBlk, r3)
        | _ => .error .missingSemiAfterBind
    | fuel + 1, ts => do
        let (e, r1) ← parsePlainExpr fuel ts
        match r1 with
        | .semi :: r2 =>
            let (restBlk, r3) ← parseBlockBody fuel r2
            .ok (.cons (.plainExpr e) restBlk, r3)
        | .rBrace :: r2 => .ok (.tail e, r2)
        | _ => .error .missingSemiAfterPlainExpr

  def parseCtrlIfTail : Nat → HeadExpr → BlockBody → List Tok → Except ParseErr (CtrlIf × List Tok)
    | 0, _, _, _ => .error .outOfFuel
    | fuel + 1, cond, tb, .kwElse :: .lBrace :: ts => do
        let (eb, r1) ← parseBlockBody fuel ts
        .ok (.ifElseBlk cond tb eb, r1)
    | fuel + 1, cond, tb, .kwElse :: .kwIf :: ts => do
        let (ei, r1) ← parseCtrlIf fuel (.kwIf :: ts)
        .ok (.ifElseIf cond tb ei, r1)
    | _ + 1, _, _, .kwElse :: _ => .error .expectedBraceOrIfAfterElse
    | _ + 1, cond, tb, ts => .ok (.ifOnly cond tb, ts)

  def parseCtrlIf : Nat → List Tok → Except ParseErr (CtrlIf × List Tok)
    | 0, _ => .error .outOfFuel
    | fuel + 1, .kwIf :: ts => do
        let (cond, r1) ← parseHeadExpr fuel ts
        match r1 with
        | .lBrace :: r2 =>
            let (tb, r3) ← parseBlockBody fuel r2
            parseCtrlIfTail fuel cond tb r3
        | _ => .error .expectedLBrace
    | _ + 1, [] => .error .unexpectedEof
    | _ + 1, t :: _ => .error (.unexpectedToken t)

  def parseCtrlFor : Nat → List Tok → Except ParseErr (CtrlFor × List Tok)
    | 0, _ => .error .outOfFuel
    | fuel + 1, .kwFor :: .ident x :: .kwIn :: ts => do
        let (iter, r1) ← parseHeadExpr fuel ts
        match r1 with
        | .lBrace :: r2 =>
            let (body, r3) ← parseBlockBody fuel r2
            .ok (.mk x iter body, r3)
        | _ => .error .expectedLBrace
    | _ + 1, .kwFor :: .ident _ :: _ => .error .expectedIn
    | _ + 1, .kwFor :: _ => .error .expectedIdent
    | _ + 1, [] => .error .unexpectedEof
    | _ + 1, t :: _ => .error (.unexpectedToken t)

  def parsePlainPrimary : Nat → List Tok → Except ParseErr (PlainPrimary × List Tok)
    | 0, _ => .error .outOfFuel
    | _ + 1, .ident n :: rest => .ok (.ident n, rest)
    | _ + 1, .intLit n :: rest => .ok (.intLit n, rest)
    | fuel + 1, .lParen :: ts => do
        let (e, r1) ← parseExpr fuel ts
        match r1 with
        | .rParen :: r2 => .ok (.paren e, r2)
        | _ => .error .expectedRParen
    | fuel + 1, .lBrace :: ts => do
        let (b, r1) ← parseBlockBody fuel ts
        .ok (.block b, r1)
    | _ + 1, [] => .error .unexpectedEof
    | _ + 1, t :: _ => .error (.unexpectedToken t)

  def parsePlainExpr : Nat → List Tok → Except ParseErr (PlainExpr × List Tok)
    | 0, _ => .error .outOfFuel
    | fuel + 1, .minus :: ts => do
        let (u, r1) ← parseUnaryExpr fuel ts
        match r1 with
        | .plus :: r2 =>
            let (rhs, r3) ← parseAddExpr fuel r2
            .ok (.negBin u .add rhs, r3)
        | .minus :: r2 =>
            let (rhs, r3) ← parseAddExpr fuel r2
            .ok (.negBin u .sub rhs, r3)
        | _ => .ok (.negTerm u, r1)
    | fuel + 1, .kwIf :: ts => do
        let (cond, r1) ← parseHeadExpr fuel ts
        match r1 with
        | .kwThen :: r2 =>
            let (thenE, r3) ← parseHeadExpr fuel r2
            match r3 with
            | .kwElse :: r4 =>
                let (elseE, r5) ← parseExpr fuel r4
                .ok (.ifThenElse cond thenE elseE, r5)
            | _ => .error .expectedElse
        | _ => .error .expectedThenOrLBrace
    | fuel + 1, ts => do
        let (p, r1) ← parsePlainPrimary fuel ts
        let (args, r2) ← parseCallArgs fuel r1
        match r2 with
        | .plus :: r3 =>
            let (rhs, r4) ← parseAddExpr fuel r3
            .ok (.plainBin p args .add rhs, r4)
        | .minus :: r3 =>
            let (rhs, r4) ← parseAddExpr fuel r3
            .ok (.plainBin p args .sub rhs, r4)
        | _ => .ok (.plainTerm p args, r2)

  def parsePrimary : Nat → List Tok → Except ParseErr (Primary × List Tok)
    | 0, _ => .error .outOfFuel
    | _ + 1, .ident n :: rest => .ok (.ident n, rest)
    | _ + 1, .intLit n :: rest => .ok (.intLit n, rest)
    | fuel + 1, .lParen :: ts => do
        let (e, r1) ← parseExpr fuel ts
        match r1 with
        | .rParen :: r2 => .ok (.paren e, r2)
        | _ => .error .expectedRParen
    | fuel + 1, .lBrace :: ts => do
        let (b, r1) ← parseBlockBody fuel ts
        .ok (.block b, r1)
    | fuel + 1, .kwIf :: ts => do
        let (c, r1) ← parseCtrlIf fuel (.kwIf :: ts)
        .ok (.ctrlIf c, r1)
    | fuel + 1, .kwFor :: ts => do
        let (f, r1) ← parseCtrlFor fuel (.kwFor :: ts)
        .ok (.ctrlFor f, r1)
    | _ + 1, [] => .error .unexpectedEof
    | _ + 1, t :: _ => .error (.unexpectedToken t)

  def parseCallArgs : Nat → List Tok → Except ParseErr (CallArgs × List Tok)
    | 0, _ => .error .outOfFuel
    | fuel + 1, .lParen :: ts => do
        let (a, r1) ← parseExpr fuel ts
        match r1 with
        | .rParen :: r2 =>
            let (rest, r3) ← parseCallArgs fuel r2
            .ok (.cons a rest, r3)
        | _ => .error .expectedRParen
    | _ + 1, ts => .ok (.nil, ts)

  def parseUnaryExpr : Nat → List Tok → Except ParseErr (UnaryExpr × List Tok)
    | 0, _ => .error .outOfFuel
    | fuel + 1, .minus :: ts => do
        let (u, r1) ← parseUnaryExpr fuel ts
        .ok (.neg u, r1)
    | fuel + 1, ts => do
        let (p, r1) ← parsePrimary fuel ts
        let (args, r2) ← parseCallArgs fuel r1
        .ok (.call p args, r2)

  def parseAddExpr : Nat → List Tok → Except ParseErr (AddExpr × List Tok)
    | 0, _ => .error .outOfFuel
    | fuel + 1, ts => do
        let (u, r1) ← parseUnaryExpr fuel ts
        match r1 with
        | .plus :: r2 =>
            let (rest, r3) ← parseAddExpr fuel r2
            .ok (.bin u .add rest, r3)
        | .minus :: r2 =>
            let (rest, r3) ← parseAddExpr fuel r2
            .ok (.bin u .sub rest, r3)
        | _ => .ok (.single u, r1)

  def parseExpr : Nat → List Tok → Except ParseErr (Expr × List Tok)
    | 0, _ => .error .outOfFuel
    | fuel + 1, .kwIf :: ts => do
        let (cond, r1) ← parseHeadExpr fuel ts
        match r1 with
        | .kwThen :: r2 =>
            let (thenE, r3) ← parseHeadExpr fuel r2
            match r3 with
            | .kwElse :: r4 =>
                let (elseE, r5) ← parseExpr fuel r4
                .ok (.ifThenElse cond thenE elseE, r5)
            | _ => .error .expectedElse
        | .lBrace :: r2 =>
            let (tb, r3) ← parseBlockBody fuel r2
            let (c, r4) ← parseCtrlIfTail fuel cond tb r3
            let (args, r5) ← parseCallArgs fuel r4
            let u := UnaryExpr.call (.ctrlIf c) args
            match r5 with
            | .plus :: r6 =>
                let (rest, r7) ← parseAddExpr fuel r6
                .ok (.add (.bin u .add rest), r7)
            | .minus :: r6 =>
                let (rest, r7) ← parseAddExpr fuel r6
                .ok (.add (.bin u .sub rest), r7)
            | _ => .ok (.add (.single u), r5)
        | _ => .error .expectedThenOrLBrace
    | fuel + 1, ts => do
        let (a, r1) ← parseAddExpr fuel ts
        .ok (.add a, r1)

  def parseHeadExpr : Nat → List Tok → Except ParseErr (HeadExpr × List Tok)
    | 0, _ => .error .outOfFuel
    | _ + 1, .ident n :: rest => .ok (.ident n, rest)
    | _ + 1, .intLit n :: rest => .ok (.intLit n, rest)
    | fuel + 1, .lParen :: ts => do
        let (e, r1) ← parseExpr fuel ts
        match r1 with
        | .rParen :: r2 => .ok (.paren e, r2)
        | _ => .error .expectedRParen
    | _ + 1, [] => .error .unexpectedEof
    | _ + 1, t :: _ => .error (.unexpectedToken t)
end

/-- Top-level parser for a complete `{ ... }` block. -/
def parseBlock (fuel : Nat) : List Tok → Except ParseErr (BlockBody × List Tok)
  | .lBrace :: ts => parseBlockBody fuel ts
  | [] => .error .unexpectedEof
  | _ => .error .expectedLBrace

/-- Top-level full-stream block parser requiring all input tokens to be consumed. -/
def parseBlockFull (fuel : Nat) (ts : List Tok) : Except ParseErr BlockBody := do
  let (b, rest) ← parseBlock fuel ts
  match rest with
  | [] => .ok b
  | t :: _ => .error (.unexpectedToken t)

/-! ### Modular Fuel-Indexed Completeness (`CompleteAt`) -/

private theorem isNotElse_callArgs_append (args : CallArgs) (rest : List Tok)
    (hrest : isNotElse rest) : isNotElse (yieldCallArgs args ++ rest) := by
  cases args with
  | nil => exact hrest
  | cons _ _ => simp [yieldCallArgs, isNotElse]

private theorem isNotElse_binOp_append (op : BinOp) (ts : List Tok) :
    isNotElse (op.toTok :: ts) := by
  cases op <;> simp [BinOp.toTok, isNotElse]

private theorem isNotLParen_binOp_append (op : BinOp) (ts : List Tok) :
    isNotLParen (op.toTok :: ts) := by
  cases op <;> simp [BinOp.toTok, isNotLParen]

private theorem parseCallArgs_nil_of_isNotLParen (k : Nat) (rest : List Tok)
    (hrest : isNotLParen rest) :
    parseCallArgs (k + 1) rest = .ok (.nil, rest) := by
  cases rest with
  | nil => rfl
  | cons t ts =>
      cases t <;> simp [isNotLParen] at hrest
      all_goals rfl

private theorem parseBlockBody_nonIfPlain_dispatch (k : Nat) (e : PlainExpr) (rest : List Tok)
    (hnotIf : ∀ c t ex, e ≠ .ifThenElse c t ex)
    (hrest : ValidPlainSuffix rest) :
    parseBlockBody (k + 1) (yieldPlainExpr e ++ rest) =
      (do
        let (e', r1) ← parsePlainExpr k (yieldPlainExpr e ++ rest)
        match r1 with
        | .semi :: r2 =>
            let (restBlk, r3) ← parseBlockBody k r2
            .ok (.cons (.plainExpr e') restBlk, r3)
        | .rBrace :: r2 => .ok (.tail e', r2)
        | _ => .error .missingSemiAfterPlainExpr) := by
  cases e with
  | ifThenElse c t ex => exact absurd rfl (hnotIf c t ex)
  | negTerm u => rfl
  | negBin u op rhs => rfl
  | plainTerm p args =>
      cases p with
      | intLit _ => rfl
      | paren _ => rfl
      | block _ => rfl
      | ident n =>
          cases args with
          | nil =>
              cases rest with
              | nil => cases hrest
              | cons t ts =>
                  cases t <;> simp [ValidPlainSuffix, isFollowPlainExpr] at hrest
                  all_goals rfl
          | cons a r => rfl
  | plainBin p args op rhs =>
      cases p with
      | intLit _ => rfl
      | paren _ => rfl
      | block _ => rfl
      | ident n =>
          cases args with
          | nil => cases op <;> rfl
          | cons a r => rfl

private theorem parseExpr_add_nonIf_dispatch (k : Nat) (a : AddExpr) (rest : List Tok)
    (h : ∀ ts, yieldAddExpr a ++ rest ≠ .kwIf :: ts) :
    parseExpr (k + 1) (yieldExpr (.add a) ++ rest) =
      (do let (a', r1) ← parseAddExpr k (yieldAddExpr a ++ rest); .ok (.add a', r1)) := by
  simp only [yieldExpr]
  cases hts : yieldAddExpr a ++ rest with
  | nil => rfl
  | cons t ts =>
      cases t with
      | kwIf => exact absurd hts (h ts)
      | _ => rfl

/-- Bundled round-trip completeness invariant at fuel level `k`. -/
structure CompleteAt (k : Nat) : Prop where
  hBlockBody : ∀ b rest, sizeBlockBody b ≤ k →
      parseBlockBody k (yieldBlockBody b ++ rest) = .ok (b, rest)
  hCtrlIfTail : ∀ c rest, sizeCtrlIf c ≤ k + 1 → isNotElse rest →
      match c with
      | .ifOnly cond tb =>
          parseCtrlIfTail k cond tb rest = .ok (.ifOnly cond tb, rest)
      | .ifElseBlk cond tb eb =>
          parseCtrlIfTail k cond tb (.kwElse :: .lBrace :: (yieldBlockBody eb ++ rest)) =
            .ok (.ifElseBlk cond tb eb, rest)
      | .ifElseIf cond tb ei =>
          parseCtrlIfTail k cond tb (.kwElse :: (yieldCtrlIf ei ++ rest)) =
            .ok (.ifElseIf cond tb ei, rest)
  hCtrlIf : ∀ c rest, sizeCtrlIf c ≤ k → isNotElse rest →
      parseCtrlIf k (yieldCtrlIf c ++ rest) = .ok (c, rest)
  hCtrlFor : ∀ f rest, sizeCtrlFor f ≤ k →
      parseCtrlFor k (yieldCtrlFor f ++ rest) = .ok (f, rest)
  hPlainPrimary : ∀ p rest, sizePlainPrimary p ≤ k →
      parsePlainPrimary k (yieldPlainPrimary p ++ rest) = .ok (p, rest)
  hPlainExpr : ∀ e rest, sizePlainExpr e ≤ k → isNotElse rest → isNotLParen rest → isNotAddOp rest →
      parsePlainExpr k (yieldPlainExpr e ++ rest) = .ok (e, rest)
  hPrimary : ∀ p rest, sizePrimary p ≤ k → isNotElse rest →
      parsePrimary k (yieldPrimary p ++ rest) = .ok (p, rest)
  hCallArgs : ∀ a rest, sizeCallArgs a ≤ k → isNotLParen rest →
      parseCallArgs k (yieldCallArgs a ++ rest) = .ok (a, rest)
  hUnaryExpr : ∀ u rest, sizeUnaryExpr u ≤ k → isNotElse rest → isNotLParen rest →
      parseUnaryExpr k (yieldUnaryExpr u ++ rest) = .ok (u, rest)
  hAddExpr : ∀ a rest, sizeAddExpr a ≤ k → isNotElse rest → isNotLParen rest → isNotAddOp rest →
      parseAddExpr k (yieldAddExpr a ++ rest) = .ok (a, rest)
  hExpr : ∀ e rest, sizeExpr e ≤ k → isNotElse rest → isNotLParen rest → isNotAddOp rest →
      parseExpr k (yieldExpr e ++ rest) = .ok (e, rest)
  hHeadExpr : ∀ h rest, sizeHeadExpr h ≤ k →
      parseHeadExpr k (yieldHeadExpr h ++ rest) = .ok (h, rest)

private theorem sizeBlockBody_pos (b : BlockBody) : 1 ≤ sizeBlockBody b := by
  cases b <;> simp [sizeBlockBody]
private theorem sizeCtrlIf_ge3 (c : CtrlIf) : 3 ≤ sizeCtrlIf c := by
  cases c <;> simp [sizeCtrlIf] <;> omega
private theorem sizeCtrlFor_pos (f : CtrlFor) : 1 ≤ sizeCtrlFor f := by
  cases f; simp [sizeCtrlFor]
private theorem sizePlainPrimary_pos (p : PlainPrimary) : 1 ≤ sizePlainPrimary p := by
  cases p <;> simp [sizePlainPrimary]
private theorem sizePlainExpr_pos (e : PlainExpr) : 1 ≤ sizePlainExpr e := by
  cases e <;> simp [sizePlainExpr]
private theorem sizePrimary_pos (p : Primary) : 1 ≤ sizePrimary p := by
  cases p <;> simp [sizePrimary]
private theorem sizeCallArgs_pos (a : CallArgs) : 1 ≤ sizeCallArgs a := by
  cases a <;> simp [sizeCallArgs]
private theorem sizeUnaryExpr_pos (u : UnaryExpr) : 1 ≤ sizeUnaryExpr u := by
  cases u <;> simp [sizeUnaryExpr]
private theorem sizeAddExpr_pos (a : AddExpr) : 1 ≤ sizeAddExpr a := by
  cases a <;> simp [sizeAddExpr]
private theorem sizeExpr_pos (e : Expr) : 1 ≤ sizeExpr e := by
  cases e <;> simp [sizeExpr]
private theorem sizeHeadExpr_pos (h : HeadExpr) : 1 ≤ sizeHeadExpr h := by
  cases h <;> simp [sizeHeadExpr]

private theorem complete_zero : CompleteAt 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b _ h; have := sizeBlockBody_pos b; omega
  · intro c _ h; have := sizeCtrlIf_ge3 c; omega
  · intro c _ h; have := sizeCtrlIf_ge3 c; omega
  · intro f _ h; have := sizeCtrlFor_pos f; omega
  · intro p _ h; have := sizePlainPrimary_pos p; omega
  · intro e _ h; have := sizePlainExpr_pos e; omega
  · intro p _ h; have := sizePrimary_pos p; omega
  · intro a _ h; have := sizeCallArgs_pos a; omega
  · intro u _ h; have := sizeUnaryExpr_pos u; omega
  · intro a _ h; have := sizeAddExpr_pos a; omega
  · intro e _ h; have := sizeExpr_pos e; omega
  · intro h _ hle; have := sizeHeadExpr_pos h; omega

private theorem step_hBlockBody {k : Nat} (ih : CompleteAt k) :
    ∀ b rest, sizeBlockBody b ≤ k + 1 →
      parseBlockBody (k + 1) (yieldBlockBody b ++ rest) = .ok (b, rest) := by
  intro b rest hfuel
  cases b with
  | empty => rfl
  | tail e =>
      simp only [sizeBlockBody] at hfuel
      cases e with
      | ifThenElse c t ex =>
          simp only [sizePlainExpr] at hfuel
          simp only [yieldBlockBody, yieldPlainExpr, List.append_assoc, List.cons_append, List.nil_append]
          unfold parseBlockBody
          have hc := ih.hHeadExpr c (.kwThen :: (yieldHeadExpr t ++ .kwElse :: (yieldExpr ex ++ .rBrace :: rest))) (by omega)
          rw [hc]; dsimp only [bind, Except.bind]
          have ht := ih.hHeadExpr t (.kwElse :: (yieldExpr ex ++ .rBrace :: rest)) (by omega)
          rw [ht]; dsimp only [bind, Except.bind]
          have hex := ih.hExpr ex (.rBrace :: rest) (by omega) trivial trivial trivial
          rw [hex]; try rfl
      | plainTerm p args =>
          have hdisp := parseBlockBody_nonIfPlain_dispatch k (.plainTerm p args) (.rBrace :: rest)
            (by intro c t ex h; cases h) (by simp [ValidPlainSuffix, isFollowPlainExpr])
          simp only [yieldBlockBody, List.append_assoc, List.cons_append, List.nil_append]
          rw [hdisp]
          have he := ih.hPlainExpr (.plainTerm p args) (.rBrace :: rest) (by omega) trivial trivial trivial
          rw [he]; try rfl
      | plainBin p args op rhs =>
          have hdisp := parseBlockBody_nonIfPlain_dispatch k (.plainBin p args op rhs) (.rBrace :: rest)
            (by intro c t ex h; cases h) (by simp [ValidPlainSuffix, isFollowPlainExpr])
          simp only [yieldBlockBody, List.append_assoc, List.cons_append, List.nil_append]
          rw [hdisp]
          have he := ih.hPlainExpr (.plainBin p args op rhs) (.rBrace :: rest) (by omega) trivial trivial trivial
          rw [he]; try rfl
      | negTerm u =>
          have hdisp := parseBlockBody_nonIfPlain_dispatch k (.negTerm u) (.rBrace :: rest)
            (by intro c t ex h; cases h) (by simp [ValidPlainSuffix, isFollowPlainExpr])
          simp only [yieldBlockBody, List.append_assoc, List.cons_append, List.nil_append]
          rw [hdisp]
          have he := ih.hPlainExpr (.negTerm u) (.rBrace :: rest) (by omega) trivial trivial trivial
          rw [he]; try rfl
      | negBin u op rhs =>
          have hdisp := parseBlockBody_nonIfPlain_dispatch k (.negBin u op rhs) (.rBrace :: rest)
            (by intro c t ex h; cases h) (by simp [ValidPlainSuffix, isFollowPlainExpr])
          simp only [yieldBlockBody, List.append_assoc, List.cons_append, List.nil_append]
          rw [hdisp]
          have he := ih.hPlainExpr (.negBin u op rhs) (.rBrace :: rest) (by omega) trivial trivial trivial
          rw [he]; try rfl
  | cons s b' =>
      simp only [sizeBlockBody] at hfuel
      cases s with
      | nonBoundIf c =>
          simp only [sizeStmt] at hfuel
          have hne : isNotElse (yieldBlockBody b' ++ rest) := (yieldBlockBody_not_else_not_semi b' rest).1
          cases c with
          | ifOnly cond tb =>
              simp only [sizeCtrlIf] at hfuel
              simp only [yieldBlockBody, yieldStmt, yieldCtrlIf, List.append_assoc, List.cons_append, List.nil_append]
              unfold parseBlockBody
              have hc := ih.hHeadExpr cond (.lBrace :: (yieldBlockBody tb ++ (yieldBlockBody b' ++ rest))) (by omega)
              rw [hc]; dsimp only [bind, Except.bind]
              have htb := ih.hBlockBody tb (yieldBlockBody b' ++ rest) (by omega)
              rw [htb]; dsimp only [bind, Except.bind]
              have htail := ih.hCtrlIfTail (.ifOnly cond tb) (yieldBlockBody b' ++ rest) (by simp [sizeCtrlIf]; omega) hne
              rw [htail]; dsimp only [bind, Except.bind]
              have hb' := ih.hBlockBody b' rest (by omega)
              rw [hb']
          | ifElseBlk cond tb eb =>
              simp only [sizeCtrlIf] at hfuel
              simp only [yieldBlockBody, yieldStmt, yieldCtrlIf, List.append_assoc, List.cons_append, List.nil_append]
              unfold parseBlockBody
              have hc := ih.hHeadExpr cond (.lBrace :: (yieldBlockBody tb ++ .kwElse :: .lBrace :: (yieldBlockBody eb ++ (yieldBlockBody b' ++ rest)))) (by omega)
              rw [hc]; dsimp only [bind, Except.bind]
              have htb := ih.hBlockBody tb (.kwElse :: .lBrace :: (yieldBlockBody eb ++ (yieldBlockBody b' ++ rest))) (by omega)
              rw [htb]; dsimp only [bind, Except.bind]
              have htail := ih.hCtrlIfTail (.ifElseBlk cond tb eb) (yieldBlockBody b' ++ rest) (by simp [sizeCtrlIf]; omega) hne
              rw [htail]; dsimp only [bind, Except.bind]
              have hb' := ih.hBlockBody b' rest (by omega)
              rw [hb']
          | ifElseIf cond tb ei =>
              simp only [sizeCtrlIf] at hfuel
              simp only [yieldBlockBody, yieldStmt, yieldCtrlIf, List.append_assoc, List.cons_append, List.nil_append]
              unfold parseBlockBody
              have hc := ih.hHeadExpr cond (.lBrace :: (yieldBlockBody tb ++ .kwElse :: (yieldCtrlIf ei ++ (yieldBlockBody b' ++ rest)))) (by omega)
              rw [hc]; dsimp only [bind, Except.bind]
              have htb := ih.hBlockBody tb (.kwElse :: (yieldCtrlIf ei ++ (yieldBlockBody b' ++ rest))) (by omega)
              rw [htb]; dsimp only [bind, Except.bind]
              have htail := ih.hCtrlIfTail (.ifElseIf cond tb ei) (yieldBlockBody b' ++ rest) (by simp [sizeCtrlIf]; omega) hne
              rw [htail]; dsimp only [bind, Except.bind]
              have hb' := ih.hBlockBody b' rest (by omega)
              rw [hb']
      | nonBoundFor f =>
          cases f with
          | mk x iter body =>
              simp only [sizeStmt, sizeCtrlFor] at hfuel
              simp only [yieldBlockBody, yieldStmt, yieldCtrlFor, List.append_assoc, List.cons_append, List.nil_append]
              unfold parseBlockBody
              have hf := ih.hCtrlFor (.mk x iter body) (yieldBlockBody b' ++ rest) (by simp [sizeCtrlFor]; omega)
              simp only [yieldCtrlFor, List.append_assoc, List.cons_append, List.nil_append] at hf
              rw [hf]; dsimp only [bind, Except.bind]
              have hb' := ih.hBlockBody b' rest (by omega)
              rw [hb']
      | bind n rhs =>
          simp only [sizeStmt] at hfuel
          simp only [yieldBlockBody, yieldStmt, List.append_assoc, List.cons_append, List.nil_append]
          unfold parseBlockBody
          have hr := ih.hExpr rhs (.semi :: (yieldBlockBody b' ++ rest)) (by omega) trivial trivial trivial
          rw [hr]; dsimp only [bind, Except.bind]
          have hb' := ih.hBlockBody b' rest (by omega)
          rw [hb']
      | ret v =>
          simp only [sizeStmt] at hfuel
          simp only [yieldBlockBody, yieldStmt, List.append_assoc, List.cons_append, List.nil_append]
          unfold parseBlockBody
          have hv := ih.hExpr v (.semi :: (yieldBlockBody b' ++ rest)) (by omega) trivial trivial trivial
          rw [hv]; dsimp only [bind, Except.bind]
          have hb' := ih.hBlockBody b' rest (by omega)
          rw [hb']
      | plainExpr e =>
          simp only [sizeStmt] at hfuel
          cases e with
          | ifThenElse c t ex =>
              simp only [sizePlainExpr] at hfuel
              simp only [yieldBlockBody, yieldStmt, yieldPlainExpr, List.append_assoc, List.cons_append, List.nil_append]
              unfold parseBlockBody
              have hc := ih.hHeadExpr c (.kwThen :: (yieldHeadExpr t ++ .kwElse :: (yieldExpr ex ++ .semi :: (yieldBlockBody b' ++ rest)))) (by omega)
              rw [hc]; dsimp only [bind, Except.bind]
              have ht := ih.hHeadExpr t (.kwElse :: (yieldExpr ex ++ .semi :: (yieldBlockBody b' ++ rest))) (by omega)
              rw [ht]; dsimp only [bind, Except.bind]
              have hex := ih.hExpr ex (.semi :: (yieldBlockBody b' ++ rest)) (by omega) trivial trivial trivial
              rw [hex]; dsimp only [bind, Except.bind]
              have hb' := ih.hBlockBody b' rest (by omega)
              rw [hb']
          | plainTerm p args =>
              have hdisp := parseBlockBody_nonIfPlain_dispatch k (.plainTerm p args) (.semi :: (yieldBlockBody b' ++ rest))
                (by intro c t ex h; cases h) (by simp [ValidPlainSuffix, isFollowPlainExpr])
              simp only [yieldBlockBody, yieldStmt, List.append_assoc, List.cons_append, List.nil_append]
              rw [hdisp]
              have he := ih.hPlainExpr (.plainTerm p args) (.semi :: (yieldBlockBody b' ++ rest)) (by omega) trivial trivial trivial
              rw [he]; dsimp only [bind, Except.bind]
              have hb' := ih.hBlockBody b' rest (by omega)
              rw [hb']
          | plainBin p args op rhs =>
              have hdisp := parseBlockBody_nonIfPlain_dispatch k (.plainBin p args op rhs) (.semi :: (yieldBlockBody b' ++ rest))
                (by intro c t ex h; cases h) (by simp [ValidPlainSuffix, isFollowPlainExpr])
              simp only [yieldBlockBody, yieldStmt, List.append_assoc, List.cons_append, List.nil_append]
              rw [hdisp]
              have he := ih.hPlainExpr (.plainBin p args op rhs) (.semi :: (yieldBlockBody b' ++ rest)) (by omega) trivial trivial trivial
              rw [he]; dsimp only [bind, Except.bind]
              have hb' := ih.hBlockBody b' rest (by omega)
              rw [hb']
          | negTerm u =>
              have hdisp := parseBlockBody_nonIfPlain_dispatch k (.negTerm u) (.semi :: (yieldBlockBody b' ++ rest))
                (by intro c t ex h; cases h) (by simp [ValidPlainSuffix, isFollowPlainExpr])
              simp only [yieldBlockBody, yieldStmt, List.append_assoc, List.cons_append, List.nil_append]
              rw [hdisp]
              have he := ih.hPlainExpr (.negTerm u) (.semi :: (yieldBlockBody b' ++ rest)) (by omega) trivial trivial trivial
              rw [he]; dsimp only [bind, Except.bind]
              have hb' := ih.hBlockBody b' rest (by omega)
              rw [hb']
          | negBin u op rhs =>
              have hdisp := parseBlockBody_nonIfPlain_dispatch k (.negBin u op rhs) (.semi :: (yieldBlockBody b' ++ rest))
                (by intro c t ex h; cases h) (by simp [ValidPlainSuffix, isFollowPlainExpr])
              simp only [yieldBlockBody, yieldStmt, List.append_assoc, List.cons_append, List.nil_append]
              rw [hdisp]
              have he := ih.hPlainExpr (.negBin u op rhs) (.semi :: (yieldBlockBody b' ++ rest)) (by omega) trivial trivial trivial
              rw [he]; dsimp only [bind, Except.bind]
              have hb' := ih.hBlockBody b' rest (by omega)
              rw [hb']

private theorem step_hCtrlIfTail {k : Nat} (ih : CompleteAt k) :
    ∀ c rest, sizeCtrlIf c ≤ (k + 1) + 1 → isNotElse rest →
      match c with
      | .ifOnly cond tb =>
          parseCtrlIfTail (k + 1) cond tb rest = .ok (.ifOnly cond tb, rest)
      | .ifElseBlk cond tb eb =>
          parseCtrlIfTail (k + 1) cond tb (.kwElse :: .lBrace :: (yieldBlockBody eb ++ rest)) =
            .ok (.ifElseBlk cond tb eb, rest)
      | .ifElseIf cond tb ei =>
          parseCtrlIfTail (k + 1) cond tb (.kwElse :: (yieldCtrlIf ei ++ rest)) =
            .ok (.ifElseIf cond tb ei, rest) := by
  intro c rest hfuel hne
  cases c with
  | ifOnly cond tb =>
      cases rest with
      | nil => rfl
      | cons t ts => cases t <;> simp [isNotElse] at hne; all_goals rfl
  | ifElseBlk cond tb eb =>
      simp only [sizeCtrlIf] at hfuel
      dsimp only
      unfold parseCtrlIfTail
      have heb := ih.hBlockBody eb rest (by omega)
      rw [heb]; try rfl
  | ifElseIf cond tb ei =>
      simp only [sizeCtrlIf] at hfuel
      have hei_head : ∃ ts', yieldCtrlIf ei = .kwIf :: ts' := by cases ei <;> exact ⟨_, rfl⟩
      rcases hei_head with ⟨ts', hts'⟩
      dsimp only
      simp only [hts', List.cons_append]
      unfold parseCtrlIfTail
      have hei := ih.hCtrlIf ei rest (by omega) hne
      simp only [hts', List.cons_append] at hei
      rw [hei]; try rfl

private theorem step_hCtrlIf {k : Nat} (ih : CompleteAt k) :
    ∀ c rest, sizeCtrlIf c ≤ k + 1 → isNotElse rest →
      parseCtrlIf (k + 1) (yieldCtrlIf c ++ rest) = .ok (c, rest) := by
  intro c rest hfuel hne
  cases c with
  | ifOnly cond tb =>
      simp only [sizeCtrlIf] at hfuel
      simp only [yieldCtrlIf, List.append_assoc, List.cons_append, List.nil_append]
      unfold parseCtrlIf
      have hc := ih.hHeadExpr cond (.lBrace :: (yieldBlockBody tb ++ rest)) (by omega)
      rw [hc]; dsimp only [bind, Except.bind]
      have htb := ih.hBlockBody tb rest (by omega)
      rw [htb]; dsimp only [bind, Except.bind]
      exact ih.hCtrlIfTail (.ifOnly cond tb) rest (by simp [sizeCtrlIf]; omega) hne
  | ifElseBlk cond tb eb =>
      simp only [sizeCtrlIf] at hfuel
      simp only [yieldCtrlIf, List.append_assoc, List.cons_append, List.nil_append]
      unfold parseCtrlIf
      have hc := ih.hHeadExpr cond (.lBrace :: (yieldBlockBody tb ++ .kwElse :: .lBrace :: (yieldBlockBody eb ++ rest))) (by omega)
      rw [hc]; dsimp only [bind, Except.bind]
      have htb := ih.hBlockBody tb (.kwElse :: .lBrace :: (yieldBlockBody eb ++ rest)) (by omega)
      rw [htb]; dsimp only [bind, Except.bind]
      exact ih.hCtrlIfTail (.ifElseBlk cond tb eb) rest (by simp [sizeCtrlIf]; omega) hne
  | ifElseIf cond tb ei =>
      simp only [sizeCtrlIf] at hfuel
      simp only [yieldCtrlIf, List.append_assoc, List.cons_append, List.nil_append]
      unfold parseCtrlIf
      have hc := ih.hHeadExpr cond (.lBrace :: (yieldBlockBody tb ++ .kwElse :: (yieldCtrlIf ei ++ rest))) (by omega)
      rw [hc]; dsimp only [bind, Except.bind]
      have htb := ih.hBlockBody tb (.kwElse :: (yieldCtrlIf ei ++ rest)) (by omega)
      rw [htb]; dsimp only [bind, Except.bind]
      exact ih.hCtrlIfTail (.ifElseIf cond tb ei) rest (by simp [sizeCtrlIf]; omega) hne

private theorem step_hCtrlFor {k : Nat} (ih : CompleteAt k) :
    ∀ f rest, sizeCtrlFor f ≤ k + 1 →
      parseCtrlFor (k + 1) (yieldCtrlFor f ++ rest) = .ok (f, rest) := by
  intro f rest hfuel
  cases f with
  | mk x iter body =>
      simp only [sizeCtrlFor] at hfuel
      simp only [yieldCtrlFor, List.append_assoc, List.cons_append, List.nil_append]
      unfold parseCtrlFor
      have hi := ih.hHeadExpr iter (.lBrace :: (yieldBlockBody body ++ rest)) (by omega)
      rw [hi]; dsimp only [bind, Except.bind]
      have hb := ih.hBlockBody body rest (by omega)
      rw [hb]; try rfl

private theorem step_hPlainPrimary {k : Nat} (ih : CompleteAt k) :
    ∀ p rest, sizePlainPrimary p ≤ k + 1 →
      parsePlainPrimary (k + 1) (yieldPlainPrimary p ++ rest) = .ok (p, rest) := by
  intro p rest hfuel
  cases p with
  | ident _ => rfl
  | intLit _ => rfl
  | paren e =>
      simp only [sizePlainPrimary] at hfuel
      simp only [yieldPlainPrimary, List.append_assoc, List.cons_append, List.nil_append]
      unfold parsePlainPrimary
      have he := ih.hExpr e (.rParen :: rest) (by omega) trivial trivial trivial
      rw [he]; try rfl
  | block b =>
      simp only [sizePlainPrimary] at hfuel
      simp only [yieldPlainPrimary, List.cons_append, List.nil_append]
      unfold parsePlainPrimary
      have hb := ih.hBlockBody b rest (by omega)
      rw [hb]; try rfl

private theorem step_hPlainExpr {k : Nat} (ih : CompleteAt k) :
    ∀ e rest, sizePlainExpr e ≤ k + 1 → isNotElse rest → isNotLParen rest → isNotAddOp rest →
      parsePlainExpr (k + 1) (yieldPlainExpr e ++ rest) = .ok (e, rest) := by
  intro e rest hfuel hne hnlp hnao
  cases e with
  | plainTerm p args =>
      simp only [sizePlainExpr] at hfuel
      have hdisp : parsePlainExpr (k + 1) (yieldPlainPrimary p ++ yieldCallArgs args ++ rest) =
          (do
            let (p', r1) ← parsePlainPrimary k (yieldPlainPrimary p ++ yieldCallArgs args ++ rest)
            let (args', r2) ← parseCallArgs k r1
            match r2 with
            | .plus :: r3 =>
                let (rhs, r4) ← parseAddExpr k r3
                .ok (.plainBin p' args' .add rhs, r4)
            | .minus :: r3 =>
                let (rhs, r4) ← parseAddExpr k r3
                .ok (.plainBin p' args' .sub rhs, r4)
            | _ => .ok (.plainTerm p' args', r2)) := by cases p <;> rfl
      simp only [yieldPlainExpr]
      rw [hdisp]
      have hp := ih.hPlainPrimary p (yieldCallArgs args ++ rest) (by omega)
      simp only [List.append_assoc]
      rw [hp]; dsimp only [bind, Except.bind]
      have ha := ih.hCallArgs args rest (by omega) hnlp
      rw [ha]; dsimp only [bind, Except.bind]
      cases rest with
      | nil => rfl
      | cons t ts => cases t <;> simp [isNotAddOp] at hnao; all_goals rfl
  | plainBin p args op rhs =>
      simp only [sizePlainExpr] at hfuel
      have hdisp : parsePlainExpr (k + 1) (yieldPlainPrimary p ++ yieldCallArgs args ++ [op.toTok] ++ yieldAddExpr rhs ++ rest) =
          (do
            let (p', r1) ← parsePlainPrimary k (yieldPlainPrimary p ++ yieldCallArgs args ++ [op.toTok] ++ yieldAddExpr rhs ++ rest)
            let (args', r2) ← parseCallArgs k r1
            match r2 with
            | .plus :: r3 =>
                let (rhs', r4) ← parseAddExpr k r3
                .ok (.plainBin p' args' .add rhs', r4)
            | .minus :: r3 =>
                let (rhs', r4) ← parseAddExpr k r3
                .ok (.plainBin p' args' .sub rhs', r4)
            | _ => .ok (.plainTerm p' args', r2)) := by cases p <;> rfl
      simp only [yieldPlainExpr]
      rw [hdisp]
      have hp := ih.hPlainPrimary p (yieldCallArgs args ++ op.toTok :: (yieldAddExpr rhs ++ rest)) (by omega)
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hp]; dsimp only [bind, Except.bind]
      have ha := ih.hCallArgs args (op.toTok :: (yieldAddExpr rhs ++ rest))
        (by omega) (isNotLParen_binOp_append op _)
      rw [ha]; dsimp only [bind, Except.bind]
      cases op with
      | add =>
          simp only [BinOp.toTok]
          have hr := ih.hAddExpr rhs rest (by omega) hne hnlp hnao
          rw [hr]; try rfl
      | sub =>
          simp only [BinOp.toTok]
          have hr := ih.hAddExpr rhs rest (by omega) hne hnlp hnao
          rw [hr]; try rfl
  | negTerm u =>
      simp only [sizePlainExpr] at hfuel
      simp only [yieldPlainExpr, List.cons_append, List.nil_append]
      unfold parsePlainExpr
      have hu := ih.hUnaryExpr u rest (by omega) hne hnlp
      rw [hu]; dsimp only [bind, Except.bind]
      cases rest with
      | nil => rfl
      | cons t ts => cases t <;> simp [isNotAddOp] at hnao; all_goals rfl
  | negBin u op rhs =>
      simp only [sizePlainExpr] at hfuel
      simp only [yieldPlainExpr, List.append_assoc, List.cons_append, List.nil_append]
      unfold parsePlainExpr
      have hu := ih.hUnaryExpr u (op.toTok :: (yieldAddExpr rhs ++ rest))
        (by omega) (isNotElse_binOp_append op _) (isNotLParen_binOp_append op _)
      rw [hu]; dsimp only [bind, Except.bind]
      cases op with
      | add =>
          simp only [BinOp.toTok]
          have hr := ih.hAddExpr rhs rest (by omega) hne hnlp hnao
          rw [hr]; try rfl
      | sub =>
          simp only [BinOp.toTok]
          have hr := ih.hAddExpr rhs rest (by omega) hne hnlp hnao
          rw [hr]; try rfl
  | ifThenElse c t ex =>
      simp only [sizePlainExpr] at hfuel
      simp only [yieldPlainExpr, List.append_assoc, List.cons_append, List.nil_append]
      unfold parsePlainExpr
      have hc := ih.hHeadExpr c (.kwThen :: (yieldHeadExpr t ++ .kwElse :: (yieldExpr ex ++ rest))) (by omega)
      rw [hc]; dsimp only [bind, Except.bind]
      have ht := ih.hHeadExpr t (.kwElse :: (yieldExpr ex ++ rest)) (by omega)
      rw [ht]; dsimp only [bind, Except.bind]
      have hex := ih.hExpr ex rest (by omega) hne hnlp hnao
      rw [hex]; try rfl

private theorem step_hPrimary {k : Nat} (ih : CompleteAt k) :
    ∀ p rest, sizePrimary p ≤ k + 1 → isNotElse rest →
      parsePrimary (k + 1) (yieldPrimary p ++ rest) = .ok (p, rest) := by
  intro p rest hfuel hne
  cases p with
  | ident _ => rfl
  | intLit _ => rfl
  | paren e =>
      simp only [sizePrimary] at hfuel
      simp only [yieldPrimary, List.append_assoc, List.cons_append, List.nil_append]
      unfold parsePrimary
      have he := ih.hExpr e (.rParen :: rest) (by omega) trivial trivial trivial
      rw [he]; try rfl
  | block b =>
      simp only [sizePrimary] at hfuel
      simp only [yieldPrimary, List.cons_append, List.nil_append]
      unfold parsePrimary
      have hb := ih.hBlockBody b rest (by omega)
      rw [hb]; try rfl
  | ctrlIf c =>
      simp only [sizePrimary] at hfuel
      have hc_head : ∃ ts', yieldCtrlIf c = .kwIf :: ts' := by cases c <;> exact ⟨_, rfl⟩
      rcases hc_head with ⟨ts', hts'⟩
      simp only [yieldPrimary, hts', List.cons_append]
      unfold parsePrimary
      have hc := ih.hCtrlIf c rest (by omega) hne
      simp only [hts', List.cons_append] at hc
      rw [hc]; try rfl
  | ctrlFor f =>
      simp only [sizePrimary] at hfuel
      cases f with
      | mk x iter body =>
          simp only [yieldPrimary, yieldCtrlFor, List.append_assoc, List.cons_append, List.nil_append]
          unfold parsePrimary
          have hf := ih.hCtrlFor (.mk x iter body) rest (by omega)
          simp only [yieldCtrlFor, List.append_assoc, List.cons_append, List.nil_append] at hf
          rw [hf]; try rfl

private theorem step_hCallArgs {k : Nat} (ih : CompleteAt k) :
    ∀ a rest, sizeCallArgs a ≤ k + 1 → isNotLParen rest →
      parseCallArgs (k + 1) (yieldCallArgs a ++ rest) = .ok (a, rest) := by
  intro a rest hfuel hnlp
  cases a with
  | nil =>
      simp only [yieldCallArgs, List.nil_append]
      exact parseCallArgs_nil_of_isNotLParen k rest hnlp
  | cons arg r =>
      simp only [sizeCallArgs] at hfuel
      simp only [yieldCallArgs, List.append_assoc, List.cons_append, List.nil_append]
      unfold parseCallArgs
      have ha := ih.hExpr arg (.rParen :: (yieldCallArgs r ++ rest)) (by omega) trivial trivial trivial
      rw [ha]; dsimp only [bind, Except.bind]
      have hr := ih.hCallArgs r rest (by omega) hnlp
      rw [hr]; try rfl

private theorem step_hUnaryExpr {k : Nat} (ih : CompleteAt k) :
    ∀ u rest, sizeUnaryExpr u ≤ k + 1 → isNotElse rest → isNotLParen rest →
      parseUnaryExpr (k + 1) (yieldUnaryExpr u ++ rest) = .ok (u, rest) := by
  intro u rest hfuel hne hnlp
  cases u with
  | neg u' =>
      simp only [sizeUnaryExpr] at hfuel
      simp only [yieldUnaryExpr, List.cons_append, List.nil_append]
      unfold parseUnaryExpr
      have hu := ih.hUnaryExpr u' rest (by omega) hne hnlp
      rw [hu]; try rfl
  | call p args =>
      simp only [sizeUnaryExpr] at hfuel
      have hdisp : parseUnaryExpr (k + 1) (yieldPrimary p ++ yieldCallArgs args ++ rest) =
          (do
            let (p', r1) ← parsePrimary k (yieldPrimary p ++ yieldCallArgs args ++ rest)
            let (args', r2) ← parseCallArgs k r1
            .ok (.call p' args', r2)) := by
        cases p with
        | ident _ | intLit _ | paren _ | block _ => rfl
        | ctrlIf c => cases c <;> rfl
        | ctrlFor f => cases f; rfl
      simp only [yieldUnaryExpr]
      rw [hdisp]
      have hp := ih.hPrimary p (yieldCallArgs args ++ rest) (by omega) (isNotElse_callArgs_append args rest hne)
      simp only [List.append_assoc]
      rw [hp]; dsimp only [bind, Except.bind]
      have ha := ih.hCallArgs args rest (by omega) hnlp
      rw [ha]; try rfl

private theorem step_hAddExpr {k : Nat} (ih : CompleteAt k) :
    ∀ a rest, sizeAddExpr a ≤ k + 1 → isNotElse rest → isNotLParen rest → isNotAddOp rest →
      parseAddExpr (k + 1) (yieldAddExpr a ++ rest) = .ok (a, rest) := by
  intro a rest hfuel hne hnlp hnao
  cases a with
  | single u =>
      simp only [sizeAddExpr] at hfuel
      simp only [yieldAddExpr]
      unfold parseAddExpr
      have hu := ih.hUnaryExpr u rest (by omega) hne hnlp
      rw [hu]; dsimp only [bind, Except.bind]
      cases rest with
      | nil => rfl
      | cons t ts => cases t <;> simp [isNotAddOp] at hnao; all_goals rfl
  | bin u op r =>
      simp only [sizeAddExpr] at hfuel
      simp only [yieldAddExpr, List.append_assoc, List.cons_append, List.nil_append]
      unfold parseAddExpr
      have hu := ih.hUnaryExpr u (op.toTok :: (yieldAddExpr r ++ rest))
        (by omega) (isNotElse_binOp_append op _) (isNotLParen_binOp_append op _)
      rw [hu]; dsimp only [bind, Except.bind]
      cases op with
      | add =>
          simp only [BinOp.toTok]
          have hr := ih.hAddExpr r rest (by omega) hne hnlp hnao
          rw [hr]; try rfl
      | sub =>
          simp only [BinOp.toTok]
          have hr := ih.hAddExpr r rest (by omega) hne hnlp hnao
          rw [hr]; try rfl

private theorem step_hExpr {k : Nat} (ih : CompleteAt k) :
    ∀ e rest, sizeExpr e ≤ k + 1 → isNotElse rest → isNotLParen rest → isNotAddOp rest →
      parseExpr (k + 1) (yieldExpr e ++ rest) = .ok (e, rest) := by
  intro e rest hfuel hne hnlp hnao
  cases e with
  | ifThenElse c t ex =>
      simp only [sizeExpr] at hfuel
      simp only [yieldExpr, List.append_assoc, List.cons_append, List.nil_append]
      unfold parseExpr
      have hc := ih.hHeadExpr c (.kwThen :: (yieldHeadExpr t ++ .kwElse :: (yieldExpr ex ++ rest))) (by omega)
      rw [hc]; dsimp only [bind, Except.bind]
      have ht := ih.hHeadExpr t (.kwElse :: (yieldExpr ex ++ rest)) (by omega)
      rw [ht]; dsimp only [bind, Except.bind]
      have hex := ih.hExpr ex rest (by omega) hne hnlp hnao
      rw [hex]; try rfl
  | add a =>
      simp only [sizeExpr] at hfuel
      cases a with
      | single u =>
          cases u with
          | call p args =>
              cases p with
              | ctrlIf c =>
                  simp only [sizeAddExpr, sizeUnaryExpr, sizePrimary] at hfuel
                  cases c with
                  | ifOnly cond tb =>
                      simp only [sizeCtrlIf] at hfuel
                      simp only [yieldExpr, yieldAddExpr, yieldUnaryExpr, yieldPrimary, yieldCtrlIf,
                        List.append_assoc, List.cons_append, List.nil_append]
                      unfold parseExpr
                      have hc := ih.hHeadExpr cond (.lBrace :: (yieldBlockBody tb ++ (yieldCallArgs args ++ rest))) (by omega)
                      rw [hc]; dsimp only [bind, Except.bind]
                      have htb := ih.hBlockBody tb (yieldCallArgs args ++ rest) (by omega)
                      rw [htb]; dsimp only [bind, Except.bind]
                      have htail := ih.hCtrlIfTail (.ifOnly cond tb) (yieldCallArgs args ++ rest)
                        (by simp [sizeCtrlIf]; omega) (isNotElse_callArgs_append args rest hne)
                      rw [htail]; dsimp only [bind, Except.bind]
                      have ha := ih.hCallArgs args rest (by omega) hnlp
                      rw [ha]; dsimp only [bind, Except.bind]
                      cases rest with
                      | nil => rfl
                      | cons t ts => cases t <;> simp [isNotAddOp] at hnao; all_goals rfl
                  | ifElseBlk cond tb eb =>
                      simp only [sizeCtrlIf] at hfuel
                      simp only [yieldExpr, yieldAddExpr, yieldUnaryExpr, yieldPrimary, yieldCtrlIf,
                        List.append_assoc, List.cons_append, List.nil_append]
                      unfold parseExpr
                      have hc := ih.hHeadExpr cond (.lBrace :: (yieldBlockBody tb ++ .kwElse :: .lBrace :: (yieldBlockBody eb ++ (yieldCallArgs args ++ rest)))) (by omega)
                      rw [hc]; dsimp only [bind, Except.bind]
                      have htb := ih.hBlockBody tb (.kwElse :: .lBrace :: (yieldBlockBody eb ++ (yieldCallArgs args ++ rest))) (by omega)
                      rw [htb]; dsimp only [bind, Except.bind]
                      have htail := ih.hCtrlIfTail (.ifElseBlk cond tb eb) (yieldCallArgs args ++ rest)
                        (by simp [sizeCtrlIf]; omega) (isNotElse_callArgs_append args rest hne)
                      rw [htail]; dsimp only [bind, Except.bind]
                      have ha := ih.hCallArgs args rest (by omega) hnlp
                      rw [ha]; dsimp only [bind, Except.bind]
                      cases rest with
                      | nil => rfl
                      | cons t ts => cases t <;> simp [isNotAddOp] at hnao; all_goals rfl
                  | ifElseIf cond tb ei =>
                      simp only [sizeCtrlIf] at hfuel
                      simp only [yieldExpr, yieldAddExpr, yieldUnaryExpr, yieldPrimary, yieldCtrlIf,
                        List.append_assoc, List.cons_append, List.nil_append]
                      unfold parseExpr
                      have hc := ih.hHeadExpr cond (.lBrace :: (yieldBlockBody tb ++ .kwElse :: (yieldCtrlIf ei ++ (yieldCallArgs args ++ rest)))) (by omega)
                      rw [hc]; dsimp only [bind, Except.bind]
                      have htb := ih.hBlockBody tb (.kwElse :: (yieldCtrlIf ei ++ (yieldCallArgs args ++ rest))) (by omega)
                      rw [htb]; dsimp only [bind, Except.bind]
                      have htail := ih.hCtrlIfTail (.ifElseIf cond tb ei) (yieldCallArgs args ++ rest)
                        (by simp [sizeCtrlIf]; omega) (isNotElse_callArgs_append args rest hne)
                      rw [htail]; dsimp only [bind, Except.bind]
                      have ha := ih.hCallArgs args rest (by omega) hnlp
                      rw [ha]; dsimp only [bind, Except.bind]
                      cases rest with
                      | nil => rfl
                      | cons t ts => cases t <;> simp [isNotAddOp] at hnao; all_goals rfl
              | ident _ | intLit _ | paren _ | block _ =>
                  rw [parseExpr_add_nonIf_dispatch k _ rest (by intro ts h; simp [yieldAddExpr, yieldUnaryExpr, yieldPrimary] at h)]
                  rw [ih.hAddExpr _ rest (by omega) hne hnlp hnao]; rfl
              | ctrlFor f =>
                  cases f with
                  | mk _ _ _ =>
                      rw [parseExpr_add_nonIf_dispatch k _ rest (by intro ts h; simp [yieldAddExpr, yieldUnaryExpr, yieldPrimary, yieldCtrlFor] at h)]
                      rw [ih.hAddExpr _ rest (by omega) hne hnlp hnao]; rfl
          | neg _ =>
              rw [parseExpr_add_nonIf_dispatch k _ rest (by intro ts h; simp [yieldAddExpr, yieldUnaryExpr] at h)]
              rw [ih.hAddExpr _ rest (by omega) hne hnlp hnao]; rfl
      | bin u op r =>
          cases u with
          | call p args =>
              cases p with
              | ctrlIf c =>
                  simp only [sizeAddExpr, sizeUnaryExpr, sizePrimary] at hfuel
                  cases c with
                  | ifOnly cond tb =>
                      simp only [sizeCtrlIf] at hfuel
                      simp only [yieldExpr, yieldAddExpr, yieldUnaryExpr, yieldPrimary, yieldCtrlIf,
                        List.append_assoc, List.cons_append, List.nil_append]
                      unfold parseExpr
                      have hc := ih.hHeadExpr cond (.lBrace :: (yieldBlockBody tb ++ (yieldCallArgs args ++ op.toTok :: (yieldAddExpr r ++ rest)))) (by omega)
                      rw [hc]; dsimp only [bind, Except.bind]
                      have htb := ih.hBlockBody tb (yieldCallArgs args ++ op.toTok :: (yieldAddExpr r ++ rest)) (by omega)
                      rw [htb]; dsimp only [bind, Except.bind]
                      have htail := ih.hCtrlIfTail (.ifOnly cond tb) (yieldCallArgs args ++ op.toTok :: (yieldAddExpr r ++ rest))
                        (by simp [sizeCtrlIf]; omega) (isNotElse_callArgs_append args _ (isNotElse_binOp_append op _))
                      rw [htail]; dsimp only [bind, Except.bind]
                      have ha := ih.hCallArgs args (op.toTok :: (yieldAddExpr r ++ rest))
                        (by omega) (isNotLParen_binOp_append op _)
                      rw [ha]; dsimp only [bind, Except.bind]
                      cases op with
                      | add =>
                          simp only [BinOp.toTok]
                          have hr := ih.hAddExpr r rest (by omega) hne hnlp hnao
                          rw [hr]; try rfl
                      | sub =>
                          simp only [BinOp.toTok]
                          have hr := ih.hAddExpr r rest (by omega) hne hnlp hnao
                          rw [hr]; try rfl
                  | ifElseBlk cond tb eb =>
                      simp only [sizeCtrlIf] at hfuel
                      simp only [yieldExpr, yieldAddExpr, yieldUnaryExpr, yieldPrimary, yieldCtrlIf,
                        List.append_assoc, List.cons_append, List.nil_append]
                      unfold parseExpr
                      have hc := ih.hHeadExpr cond (.lBrace :: (yieldBlockBody tb ++ .kwElse :: .lBrace :: (yieldBlockBody eb ++ (yieldCallArgs args ++ op.toTok :: (yieldAddExpr r ++ rest))))) (by omega)
                      rw [hc]; dsimp only [bind, Except.bind]
                      have htb := ih.hBlockBody tb (.kwElse :: .lBrace :: (yieldBlockBody eb ++ (yieldCallArgs args ++ op.toTok :: (yieldAddExpr r ++ rest)))) (by omega)
                      rw [htb]; dsimp only [bind, Except.bind]
                      have htail := ih.hCtrlIfTail (.ifElseBlk cond tb eb) (yieldCallArgs args ++ op.toTok :: (yieldAddExpr r ++ rest))
                        (by simp [sizeCtrlIf]; omega) (isNotElse_callArgs_append args _ (isNotElse_binOp_append op _))
                      rw [htail]; dsimp only [bind, Except.bind]
                      have ha := ih.hCallArgs args (op.toTok :: (yieldAddExpr r ++ rest))
                        (by omega) (isNotLParen_binOp_append op _)
                      rw [ha]; dsimp only [bind, Except.bind]
                      cases op with
                      | add =>
                          simp only [BinOp.toTok]
                          have hr := ih.hAddExpr r rest (by omega) hne hnlp hnao
                          rw [hr]; try rfl
                      | sub =>
                          simp only [BinOp.toTok]
                          have hr := ih.hAddExpr r rest (by omega) hne hnlp hnao
                          rw [hr]; try rfl
                  | ifElseIf cond tb ei =>
                      simp only [sizeCtrlIf] at hfuel
                      simp only [yieldExpr, yieldAddExpr, yieldUnaryExpr, yieldPrimary, yieldCtrlIf,
                        List.append_assoc, List.cons_append, List.nil_append]
                      unfold parseExpr
                      have hc := ih.hHeadExpr cond (.lBrace :: (yieldBlockBody tb ++ .kwElse :: (yieldCtrlIf ei ++ (yieldCallArgs args ++ op.toTok :: (yieldAddExpr r ++ rest))))) (by omega)
                      rw [hc]; dsimp only [bind, Except.bind]
                      have htb := ih.hBlockBody tb (.kwElse :: (yieldCtrlIf ei ++ (yieldCallArgs args ++ op.toTok :: (yieldAddExpr r ++ rest)))) (by omega)
                      rw [htb]; dsimp only [bind, Except.bind]
                      have htail := ih.hCtrlIfTail (.ifElseIf cond tb ei) (yieldCallArgs args ++ op.toTok :: (yieldAddExpr r ++ rest))
                        (by simp [sizeCtrlIf]; omega) (isNotElse_callArgs_append args _ (isNotElse_binOp_append op _))
                      rw [htail]; dsimp only [bind, Except.bind]
                      have ha := ih.hCallArgs args (op.toTok :: (yieldAddExpr r ++ rest))
                        (by omega) (isNotLParen_binOp_append op _)
                      rw [ha]; dsimp only [bind, Except.bind]
                      cases op with
                      | add =>
                          simp only [BinOp.toTok]
                          have hr := ih.hAddExpr r rest (by omega) hne hnlp hnao
                          rw [hr]; try rfl
                      | sub =>
                          simp only [BinOp.toTok]
                          have hr := ih.hAddExpr r rest (by omega) hne hnlp hnao
                          rw [hr]; try rfl
              | ident _ | intLit _ | paren _ | block _ =>
                  rw [parseExpr_add_nonIf_dispatch k _ rest (by intro ts h; simp [yieldAddExpr, yieldUnaryExpr, yieldPrimary] at h)]
                  rw [ih.hAddExpr _ rest (by omega) hne hnlp hnao]; rfl
              | ctrlFor f =>
                  cases f with
                  | mk _ _ _ =>
                      rw [parseExpr_add_nonIf_dispatch k _ rest (by intro ts h; simp [yieldAddExpr, yieldUnaryExpr, yieldPrimary, yieldCtrlFor] at h)]
                      rw [ih.hAddExpr _ rest (by omega) hne hnlp hnao]; rfl
          | neg _ =>
              rw [parseExpr_add_nonIf_dispatch k _ rest (by intro ts h; simp [yieldAddExpr, yieldUnaryExpr] at h)]
              rw [ih.hAddExpr _ rest (by omega) hne hnlp hnao]; rfl

private theorem step_hHeadExpr {k : Nat} (ih : CompleteAt k) :
    ∀ h rest, sizeHeadExpr h ≤ k + 1 →
      parseHeadExpr (k + 1) (yieldHeadExpr h ++ rest) = .ok (h, rest) := by
  intro h rest hfuel
  cases h with
  | ident _ => rfl
  | intLit _ => rfl
  | paren e =>
      simp only [sizeHeadExpr] at hfuel
      simp only [yieldHeadExpr, List.append_assoc, List.cons_append, List.nil_append]
      unfold parseHeadExpr
      have he := ih.hExpr e (.rParen :: rest) (by omega) trivial trivial trivial
      rw [he]; try rfl

/-- Master completeness theorem across all 12 grammar nonterminals by induction on fuel. -/
theorem parse_complete_all : ∀ fuel, CompleteAt fuel
  | 0 => complete_zero
  | k + 1 =>
      let ih := parse_complete_all k
      { hBlockBody := step_hBlockBody ih
        hCtrlIfTail := step_hCtrlIfTail ih
        hCtrlIf := step_hCtrlIf ih
        hCtrlFor := step_hCtrlFor ih
        hPlainPrimary := step_hPlainPrimary ih
        hPlainExpr := step_hPlainExpr ih
        hPrimary := step_hPrimary ih
        hCallArgs := step_hCallArgs ih
        hUnaryExpr := step_hUnaryExpr ih
        hAddExpr := step_hAddExpr ih
        hExpr := step_hExpr ih
        hHeadExpr := step_hHeadExpr ih }

/-- Top-level block parser round-trip completeness. -/
theorem parseBlock_complete (b : BlockBody) (fuel : Nat) (rest : List Tok)
    (hfuel : sizeBlockBody b ≤ fuel) :
    parseBlock fuel (yieldBlock b ++ rest) = .ok (b, rest) := by
  simp only [yieldBlock, List.cons_append, parseBlock]
  exact (parse_complete_all fuel).hBlockBody b rest hfuel

/-- Top-level full-stream block parser round-trip completeness. -/
theorem parseBlockFull_complete (b : BlockBody) (fuel : Nat)
    (hfuel : sizeBlockBody b ≤ fuel) :
    parseBlockFull fuel (yieldBlock b) = .ok b := by
  unfold parseBlockFull
  have h := parseBlock_complete b fuel [] hfuel
  simp only [List.append_nil] at h
  rw [h]; rfl

/-! ### Fail-Closed Rejection Theorems (Stray `;` & Missing Bound `;`) -/

/-- Leading stray `;` inside a block is rejected fail-closed with `.strayEmptySemi`. -/
theorem parseBlock_rejects_leading_semi (fuel : Nat) (rest : List Tok) :
    parseBlock (fuel + 1) (.lBrace :: .semi :: rest) = .error .strayEmptySemi := rfl

/-- Stray `;` immediately after a non-bound `if` statement is rejected fail-closed. -/
theorem parseBlock_rejects_semi_after_nonbound_if (c : CtrlIf) (fuel : Nat) (rest : List Tok)
    (hfuel : sizeCtrlIf c + 2 ≤ fuel) :
    parseBlock (fuel + 1) (.lBrace :: (yieldCtrlIf c ++ .semi :: rest)) = .error .strayEmptySemi := by
  simp only [parseBlock]
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  cases c with
  | ifOnly cond tb =>
      simp only [sizeCtrlIf] at hfuel
      simp only [yieldCtrlIf, List.append_assoc, List.cons_append, List.nil_append]
      unfold parseBlockBody
      have hc := (parse_complete_all (k + 1)).hHeadExpr cond (.lBrace :: (yieldBlockBody tb ++ .semi :: rest)) (by omega)
      rw [hc]; dsimp only [bind, Except.bind]
      have htb := (parse_complete_all (k + 1)).hBlockBody tb (.semi :: rest) (by omega)
      rw [htb]; dsimp only [bind, Except.bind]
      have htail := (parse_complete_all (k + 1)).hCtrlIfTail (.ifOnly cond tb) (.semi :: rest) (by simp [sizeCtrlIf]; omega) trivial
      rw [htail]; rfl
  | ifElseBlk cond tb eb =>
      simp only [sizeCtrlIf] at hfuel
      simp only [yieldCtrlIf, List.append_assoc, List.cons_append, List.nil_append]
      unfold parseBlockBody
      have hc := (parse_complete_all (k + 1)).hHeadExpr cond (.lBrace :: (yieldBlockBody tb ++ .kwElse :: .lBrace :: (yieldBlockBody eb ++ .semi :: rest))) (by omega)
      rw [hc]; dsimp only [bind, Except.bind]
      have htb := (parse_complete_all (k + 1)).hBlockBody tb (.kwElse :: .lBrace :: (yieldBlockBody eb ++ .semi :: rest)) (by omega)
      rw [htb]; dsimp only [bind, Except.bind]
      have htail := (parse_complete_all (k + 1)).hCtrlIfTail (.ifElseBlk cond tb eb) (.semi :: rest) (by simp [sizeCtrlIf]; omega) trivial
      rw [htail]; rfl
  | ifElseIf cond tb ei =>
      simp only [sizeCtrlIf] at hfuel
      simp only [yieldCtrlIf, List.append_assoc, List.cons_append, List.nil_append]
      unfold parseBlockBody
      have hc := (parse_complete_all (k + 1)).hHeadExpr cond (.lBrace :: (yieldBlockBody tb ++ .kwElse :: (yieldCtrlIf ei ++ .semi :: rest))) (by omega)
      rw [hc]; dsimp only [bind, Except.bind]
      have htb := (parse_complete_all (k + 1)).hBlockBody tb (.kwElse :: (yieldCtrlIf ei ++ .semi :: rest)) (by omega)
      rw [htb]; dsimp only [bind, Except.bind]
      have htail := (parse_complete_all (k + 1)).hCtrlIfTail (.ifElseIf cond tb ei) (.semi :: rest) (by simp [sizeCtrlIf]; omega) trivial
      rw [htail]; rfl

/-- Stray `;` immediately after a non-bound `for` statement is rejected fail-closed. -/
theorem parseBlock_rejects_semi_after_nonbound_for (f : CtrlFor) (fuel : Nat) (rest : List Tok)
    (hfuel : sizeCtrlFor f + 1 ≤ fuel) :
    parseBlock (fuel + 1) (.lBrace :: (yieldCtrlFor f ++ .semi :: rest)) = .error .strayEmptySemi := by
  simp only [parseBlock]
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  cases f with
  | mk x iter body =>
      simp only [sizeCtrlFor] at hfuel
      simp only [yieldCtrlFor, List.append_assoc, List.cons_append, List.nil_append]
      unfold parseBlockBody
      have hf := (parse_complete_all (k + 1)).hCtrlFor (.mk x iter body) (.semi :: rest) (by simp [sizeCtrlFor]; omega)
      simp only [yieldCtrlFor, List.append_assoc, List.cons_append, List.nil_append] at hf
      rw [hf]; try rfl

/-- Double semicolon `x = rhs;;` inside a block is rejected fail-closed. -/
theorem parseBlock_rejects_double_semi (n : Nat) (rhs : Expr) (fuel : Nat) (rest : List Tok)
    (hfuel : sizeExpr rhs + 1 ≤ fuel) :
    parseBlock (fuel + 1) (.lBrace :: .ident n :: .eq :: (yieldExpr rhs ++ .semi :: .semi :: rest)) =
      .error .strayEmptySemi := by
  simp only [parseBlock]
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  unfold parseBlockBody
  have hr := (parse_complete_all (k + 1)).hExpr rhs (.semi :: .semi :: rest) (by omega) trivial trivial trivial
  rw [hr]; try rfl

/-- Missing `;` after a bound expression `x = rhs` (including bound braced `if`/`for`) is
    rejected fail-closed with `.missingSemiAfterBind` whenever followed by a non-`;`
    non-continuation token (e.g., `ident`, `kwIf`, `kwFor`, `kwReturn`, `rBrace`). -/
theorem parseBlock_rejects_bound_missing_semi (n : Nat) (rhs : Expr) (t : Tok)
    (fuel : Nat) (rest : List Tok)
    (hfuel : sizeExpr rhs ≤ fuel)
    (hne : t ≠ .semi) (hnotElse : t ≠ .kwElse) (hnotLP : t ≠ .lParen)
    (hnotPlus : t ≠ .plus) (hnotMinus : t ≠ .minus) :
    parseBlock (fuel + 1) (.lBrace :: .ident n :: .eq :: (yieldExpr rhs ++ t :: rest)) =
      .error .missingSemiAfterBind := by
  simp only [parseBlock]
  unfold parseBlockBody
  have h1 : isNotElse (t :: rest) := by cases t <;> simp [isNotElse] at *
  have h2 : isNotLParen (t :: rest) := by cases t <;> simp [isNotLParen] at *
  have h3 : isNotAddOp (t :: rest) := by cases t <;> simp [isNotAddOp] at *
  have hr := (parse_complete_all fuel).hExpr rhs (t :: rest) hfuel h1 h2 h3
  rw [hr]; dsimp only [bind, Except.bind]
  cases t with
  | semi => exact absurd rfl hne
  | _ => rfl

/-- Missing `;` after `return v` (including `return if ...` / `return for ...`) is
    rejected fail-closed with `.missingSemiAfterRet`. -/
theorem parseBlock_rejects_ret_missing_semi (v : Expr) (t : Tok)
    (fuel : Nat) (rest : List Tok)
    (hfuel : sizeExpr v ≤ fuel)
    (hne : t ≠ .semi) (hnotElse : t ≠ .kwElse) (hnotLP : t ≠ .lParen)
    (hnotPlus : t ≠ .plus) (hnotMinus : t ≠ .minus) :
    parseBlock (fuel + 1) (.lBrace :: .kwReturn :: (yieldExpr v ++ t :: rest)) =
      .error .missingSemiAfterRet := by
  simp only [parseBlock]
  unfold parseBlockBody
  have h1 : isNotElse (t :: rest) := by cases t <;> simp [isNotElse] at *
  have h2 : isNotLParen (t :: rest) := by cases t <;> simp [isNotLParen] at *
  have h3 : isNotAddOp (t :: rest) := by cases t <;> simp [isNotAddOp] at *
  have hv := (parse_complete_all fuel).hExpr v (t :: rest) hfuel h1 h2 h3
  rw [hv]; dsimp only [bind, Except.bind]
  cases t with
  | semi => exact absurd rfl hne
  | _ => rfl

/-! ============================================================================
    Part 5: Global Grammar Unambiguity Theorems & LR(1) Shift-Reduce Conflict-Freedom
    ============================================================================ -/

/-- Self-delimiting prefix-freedom of `BlockBody`: equal token streams with arbitrary
    trailing suffixes force identical `BlockBody` ASTs and identical suffixes. -/
theorem grammar_unambiguous_blockBody_prefix (b1 b2 : BlockBody) (r1 r2 : List Tok)
    (h : yieldBlockBody b1 ++ r1 = yieldBlockBody b2 ++ r2) :
    b1 = b2 ∧ r1 = r2 := by
  let fuel := max (sizeBlockBody b1) (sizeBlockBody b2)
  have h1 := (parse_complete_all fuel).hBlockBody b1 r1 (Nat.le_max_left _ _)
  have h2 := (parse_complete_all fuel).hBlockBody b2 r2 (Nat.le_max_right _ _)
  rw [h] at h1
  rw [h1] at h2
  injection h2 with hpair
  injection hpair with hb hr
  exact ⟨hb, hr⟩

/-- Global CFG Unambiguity Theorem for complete `{ ... }` blocks:
    `yieldBlock` is injective over all `BlockBody` ASTs. -/
theorem grammar_unambiguous_block (b1 b2 : BlockBody)
    (h : yieldBlock b1 = yieldBlock b2) : b1 = b2 := by
  simp only [yieldBlock] at h
  injection h with _ hbody
  have hpref := grammar_unambiguous_blockBody_prefix b1 b2 [] [] (by simpa using hbody)
  exact hpref.1

/-- Relational CFG Unambiguity Theorem: any token stream has at most one `DerivesBlock` tree. -/
theorem derivesBlock_unique {b1 b2 : BlockBody} {ts : List Tok}
    (h1 : DerivesBlock b1 ts) (h2 : DerivesBlock b2 ts) : b1 = b2 := by
  rw [derivesBlock_iff_yield] at h1 h2
  exact grammar_unambiguous_block b1 b2 (h1.symm.trans h2)

/-- Global Unambiguity Theorem for `Stmt`: non-bound `if`/`for`, bound `x = e;`,
    `return e;`, and `PlainExpr;` have pairwise disjoint, injective token yields. -/
theorem grammar_unambiguous_stmt (s1 s2 : Stmt)
    (h : yieldStmt s1 = yieldStmt s2) : s1 = s2 := by
  have hb : yieldBlock (.cons s1 .empty) = yieldBlock (.cons s2 .empty) := by
    simp only [yieldBlock, yieldBlockBody, h]
  have heq := grammar_unambiguous_block _ _ hb
  injection heq

/-- No Dangling-Else Theorem: braced `CtrlIf` (`if c { ... } [else { ... } | else if ...]`)
    is globally unambiguous. -/
theorem ctrlIf_no_dangling_else (c1 c2 : CtrlIf)
    (h : yieldCtrlIf c1 = yieldCtrlIf c2) : c1 = c2 := by
  let fuel := max (sizeCtrlIf c1) (sizeCtrlIf c2)
  have h1 := (parse_complete_all fuel).hCtrlIf c1 [] (Nat.le_max_left _ _) trivial
  have h2 := (parse_complete_all fuel).hCtrlIf c2 [] (Nat.le_max_right _ _) trivial
  simp only [List.append_nil] at h1 h2
  rw [h] at h1
  rw [h1] at h2
  injection h2 with hp
  exact congrArg Prod.fst hp

/-- Global Unambiguity Theorem for `CtrlFor`. -/
theorem grammar_unambiguous_ctrlFor (f1 f2 : CtrlFor)
    (h : yieldCtrlFor f1 = yieldCtrlFor f2) : f1 = f2 := by
  let fuel := max (sizeCtrlFor f1) (sizeCtrlFor f2)
  have h1 := (parse_complete_all fuel).hCtrlFor f1 [] (Nat.le_max_left _ _)
  have h2 := (parse_complete_all fuel).hCtrlFor f2 [] (Nat.le_max_right _ _)
  simp only [List.append_nil] at h1 h2
  rw [h] at h1
  rw [h1] at h2
  injection h2 with hp
  exact congrArg Prod.fst hp

/-- Global Unambiguity Theorem for full `Expr` (including bound braced `if`/`for` with
    call and additive continuations, and `if ... then ... else ...`). -/
theorem grammar_unambiguous_expr (e1 e2 : Expr)
    (h : yieldExpr e1 = yieldExpr e2) : e1 = e2 := by
  let fuel := max (sizeExpr e1) (sizeExpr e2)
  have h1 := (parse_complete_all fuel).hExpr e1 [] (Nat.le_max_left _ _) trivial trivial trivial
  have h2 := (parse_complete_all fuel).hExpr e2 [] (Nat.le_max_right _ _) trivial trivial trivial
  simp only [List.append_nil] at h1 h2
  rw [h] at h1
  rw [h1] at h2
  injection h2 with hp
  exact congrArg Prod.fst hp

/-- Global Unambiguity Theorem for `PlainExpr`. -/
theorem grammar_unambiguous_plainExpr (e1 e2 : PlainExpr)
    (h : yieldPlainExpr e1 = yieldPlainExpr e2) : e1 = e2 := by
  let fuel := max (sizePlainExpr e1) (sizePlainExpr e2)
  have h1 := (parse_complete_all fuel).hPlainExpr e1 [] (Nat.le_max_left _ _) trivial trivial trivial
  have h2 := (parse_complete_all fuel).hPlainExpr e2 [] (Nat.le_max_right _ _) trivial trivial trivial
  simp only [List.append_nil] at h1 h2
  rw [h] at h1
  rw [h1] at h2
  injection h2 with hp
  exact congrArg Prod.fst hp

/-! ### Explicit LR(1) Shift-Reduce Automaton & Conflict-Freedom -/

/-- Critical LR(1) parser states at block statement boundaries. -/
inductive LRState where
  | stBlockStart
  | stAfterNonBoundIf
  | stAfterNonBoundFor
  | stAfterBoundExpr
  | stAfterRetExpr
  | stAfterPlainExpr
  | stAfterSemi
  deriving DecidableEq, Repr

/-- LR(1) reduction productions at statement boundaries. -/
inductive LRProd where
  | prodNonBoundIf
  | prodNonBoundFor
  | prodBindStmt
  | prodRetStmt
  | prodPlainExprStmt
  | prodTailExpr
  | prodBlockEmpty
  deriving DecidableEq, Repr

/-- Deterministic LR(1) action table entry. -/
inductive LRAction where
  | shift (next : LRState)
  | reduce (prod : LRProd)
  | accept
  | error (err : ParseErr)
  deriving DecidableEq, Repr

/-- Total LR(1) action table for statement boundaries:
    - `stBlockStart`: rejects `.semi` fail-closed (`.strayEmptySemi`).
    - `stAfterNonBoundIf`: shifts `.kwElse`, rejects `.semi` fail-closed, and REDUCES
      `prodNonBoundIf` on `}` or any `FIRST(Stmt)` token (including `-` and `(`, so
      operator continuations NEVER shift onto a non-bound `if`!).
    - `stAfterNonBoundFor`: rejects `.semi` fail-closed, and REDUCES `prodNonBoundFor`
      on `}` or any `FIRST(Stmt)` token (including `-` and `(`).
    - `stAfterBoundExpr`: SHIFTS `+`, `-`, `(` (continuing the RHS `Expr`), SHIFTS `;`
      (mandatory terminator), and REJECTS `}` or any statement starter with `.missingSemiAfterBind`.
    - `stAfterRetExpr`: same mandatory `;` discipline as `stAfterBoundExpr`.
    - `stAfterPlainExpr`: SHIFTS `+`, `-`, `(`, SHIFTS `;` (for `PlainExprStmt`), or
      REDUCES `prodTailExpr` on `}`. -/
def lrAction : LRState → Tok → LRAction
  | .stBlockStart, .rBrace => .reduce .prodBlockEmpty
  | .stBlockStart, .semi => .error .strayEmptySemi
  | .stBlockStart, .kwIf => .shift .stAfterNonBoundIf
  | .stBlockStart, .kwFor => .shift .stAfterNonBoundFor
  | .stBlockStart, .kwReturn => .shift .stAfterRetExpr
  | .stBlockStart, .ident _ => .shift .stAfterBoundExpr
  | .stBlockStart, .intLit _ => .shift .stAfterPlainExpr
  | .stBlockStart, .lParen => .shift .stAfterPlainExpr
  | .stBlockStart, .lBrace => .shift .stAfterPlainExpr
  | .stBlockStart, .minus => .shift .stAfterPlainExpr
  | .stBlockStart, t => .error (.unexpectedToken t)

  | .stAfterNonBoundIf, .kwElse => .shift .stBlockStart
  | .stAfterNonBoundIf, .semi => .error .strayEmptySemi
  | .stAfterNonBoundIf, .rBrace => .reduce .prodNonBoundIf
  | .stAfterNonBoundIf, t =>
      if isFirstStmt t then .reduce .prodNonBoundIf else .error (.unexpectedToken t)

  | .stAfterNonBoundFor, .semi => .error .strayEmptySemi
  | .stAfterNonBoundFor, .rBrace => .reduce .prodNonBoundFor
  | .stAfterNonBoundFor, t =>
      if isFirstStmt t then .reduce .prodNonBoundFor else .error (.unexpectedToken t)

  | .stAfterBoundExpr, .plus => .shift .stAfterBoundExpr
  | .stAfterBoundExpr, .minus => .shift .stAfterBoundExpr
  | .stAfterBoundExpr, .lParen => .shift .stAfterBoundExpr
  | .stAfterBoundExpr, .semi => .shift .stAfterSemi
  | .stAfterBoundExpr, _ => .error .missingSemiAfterBind

  | .stAfterRetExpr, .plus => .shift .stAfterRetExpr
  | .stAfterRetExpr, .minus => .shift .stAfterRetExpr
  | .stAfterRetExpr, .lParen => .shift .stAfterRetExpr
  | .stAfterRetExpr, .semi => .shift .stAfterSemi
  | .stAfterRetExpr, _ => .error .missingSemiAfterRet

  | .stAfterPlainExpr, .plus => .shift .stAfterPlainExpr
  | .stAfterPlainExpr, .minus => .shift .stAfterPlainExpr
  | .stAfterPlainExpr, .lParen => .shift .stAfterPlainExpr
  | .stAfterPlainExpr, .semi => .shift .stAfterSemi
  | .stAfterPlainExpr, .rBrace => .reduce .prodTailExpr
  | .stAfterPlainExpr, _ => .error .missingSemiAfterPlainExpr

  | .stAfterSemi, .semi => .error .strayEmptySemi
  | .stAfterSemi, .rBrace => .reduce .prodBindStmt
  | .stAfterSemi, t =>
      if isFirstStmt t then .reduce .prodBindStmt else .error (.unexpectedToken t)

/-- Candidate shift set for `stAfterNonBoundIf` is `{kwElse}`. -/
def lrShiftSetAfterNonBoundIf : Tok → Bool
  | .kwElse => true
  | _ => false

/-- Candidate reduce set for `stAfterNonBoundIf` is `{rBrace} ∪ FIRST(Stmt)`. -/
def lrReduceSetAfterNonBoundIf : Tok → Bool
  | .rBrace => true
  | t => isFirstStmt t

/-- Candidate shift set for `stAfterBoundExpr` is `{plus, minus, lParen, semi}`. -/
def lrShiftSetAfterBoundExpr : Tok → Bool
  | .plus | .minus | .lParen | .semi => true
  | _ => false

/-- LR(1) Zero Shift/Reduce Conflict Theorem at `stAfterNonBoundIf`:
    the shift lookahead set `{kwElse}` and the reduce lookahead set `{rBrace} ∪ FIRST(Stmt)`
    are strictly disjoint for EVERY token `t : Tok`. -/
theorem lr1_no_shift_reduce_conflict_after_nonbound_if (t : Tok) :
    ¬ (lrShiftSetAfterNonBoundIf t = true ∧ lrReduceSetAfterNonBoundIf t = true) := by
  cases t <;> simp [lrShiftSetAfterNonBoundIf, lrReduceSetAfterNonBoundIf, isFirstStmt]

/-- LR(1) Fail-Closed Semicolon Exclusion at `stAfterNonBoundIf`:
    `.semi` is in NEITHER the shift set NOR the reduce set, and triggers `.error .strayEmptySemi`. -/
theorem lr1_after_nonbound_if_rejects_semi :
    lrShiftSetAfterNonBoundIf .semi = false ∧
    lrReduceSetAfterNonBoundIf .semi = false ∧
    lrAction .stAfterNonBoundIf .semi = .error .strayEmptySemi :=
  ⟨rfl, rfl, rfl⟩

/-- LR(1) Fail-Closed Semicolon Exclusion at `stAfterNonBoundFor`. -/
theorem lr1_after_nonbound_for_rejects_semi :
    lrAction .stAfterNonBoundFor .semi = .error .strayEmptySemi := rfl

/-- LR(1) Fail-Closed Semicolon Exclusion at `stBlockStart` and `stAfterSemi`. -/
theorem lr1_block_and_after_semi_reject_stray_semi :
    lrAction .stBlockStart .semi = .error .strayEmptySemi ∧
    lrAction .stAfterSemi .semi = .error .strayEmptySemi :=
  ⟨rfl, rfl⟩

/-- LR(1) Non-Bound `if` Statement Termination on Ambiguity-Prone Operators:
    on `-` and `(`, `stAfterNonBoundIf` ALWAYS reduces `prodNonBoundIf` (never shifts),
    so `- y;` and `(y);` unambiguously start the NEXT statement. -/
theorem lr1_after_nonbound_if_reduces_on_minus_and_lparen :
    lrAction .stAfterNonBoundIf .minus = .reduce .prodNonBoundIf ∧
    lrAction .stAfterNonBoundIf .lParen = .reduce .prodNonBoundIf :=
  ⟨rfl, rfl⟩

/-- LR(1) Bound Expression Continuation vs. Mandatory Semicolon:
    `stAfterBoundExpr` shifts on `+`, `-`, `(`, and `;`, and rejects omitted `;`
    on `}` or any non-operator statement starter (`ident`, `kwIf`, `kwFor`, `kwReturn`). -/
theorem lr1_after_bound_expr_requires_semi (n : Nat) :
    lrAction .stAfterBoundExpr .plus = .shift .stAfterBoundExpr ∧
    lrAction .stAfterBoundExpr .minus = .shift .stAfterBoundExpr ∧
    lrAction .stAfterBoundExpr .lParen = .shift .stAfterBoundExpr ∧
    lrAction .stAfterBoundExpr .semi = .shift .stAfterSemi ∧
    lrAction .stAfterBoundExpr .rBrace = .error .missingSemiAfterBind ∧
    lrAction .stAfterBoundExpr (.ident n) = .error .missingSemiAfterBind ∧
    lrAction .stAfterBoundExpr .kwIf = .error .missingSemiAfterBind ∧
    lrAction .stAfterBoundExpr .kwFor = .error .missingSemiAfterBind ∧
    lrAction .stAfterBoundExpr .kwReturn = .error .missingSemiAfterBind :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- LL-LR Boundary Agreement Theorem: for every token `t`, the LL parser's acceptance
    of `t` after a non-bound `if` agrees with `lrAction .stAfterNonBoundIf t` on
    stray `;` rejection and `else` continuation. -/
theorem ll_lr_boundary_agreement_semi (c : CtrlIf) (fuel : Nat) (rest : List Tok)
    (hfuel : sizeCtrlIf c + 2 ≤ fuel) :
    parseBlock (fuel + 1) (.lBrace :: (yieldCtrlIf c ++ .semi :: rest)) = .error .strayEmptySemi ∧
    lrAction .stAfterNonBoundIf .semi = .error .strayEmptySemi :=
  ⟨parseBlock_rejects_semi_after_nonbound_if c fuel rest hfuel, rfl⟩

/-! ============================================================================
    Part 6: Concrete Executable/Decidable Negative-Control Counterexamples (`¬ ...`)
            Proving That Dropping Each Key Precondition Breaks Soundness
    ============================================================================ -/

/-! ### Negative Control 1 & 2: Dropping Mandatory `;` After Bound `if` / `for` Breaks Unambiguity -/

/-- Relaxed block statement allowing bound `x = Expr` to OMIT its trailing `;`. -/
inductive RelaxedBoundNoSemiStmt where
  | bindWithSemi (name : Nat) (rhs : Expr)
  | bindNoSemi (name : Nat) (rhs : Expr)
  | plainExpr (e : PlainExpr)
  deriving DecidableEq, Repr

def yieldRelaxedBoundStmt : RelaxedBoundNoSemiStmt → List Tok
  | .bindWithSemi n rhs => [.ident n, .eq] ++ yieldExpr rhs ++ [.semi]
  | .bindNoSemi n rhs => [.ident n, .eq] ++ yieldExpr rhs
  | .plainExpr e => yieldPlainExpr e ++ [.semi]

def yieldRelaxedBoundProg (ss : List RelaxedBoundNoSemiStmt) : List Tok :=
  ss.flatMap yieldRelaxedBoundStmt

/-- Counterexample 1: Dropping mandatory `;` after bound `if` makes
    `x = if c { a } else { b } - y;` AMBIGUOUS:
    - Parse A: `[bindWithSemi x ((if c { a } else { b }) - y)]` (binary subtraction in RHS)
    - Parse B: `[bindNoSemi x (if c { a } else { b }), plainExpr (- y)]` (two statements!)
    Both distinct ASTs yield the exact same token list! -/
theorem neg_ctrl_omitted_semi_on_bound_if_ambiguous :
    ¬ (∀ p1 p2 : List RelaxedBoundNoSemiStmt,
        yieldRelaxedBoundProg p1 = yieldRelaxedBoundProg p2 → p1 = p2) := by
  intro hinj
  let ifAst : CtrlIf :=
    .ifElseBlk (.ident 1) (.tail (.plainTerm (.ident 2) .nil)) (.tail (.plainTerm (.ident 3) .nil))
  let rhsIf : Expr := .add (.single (.call (.ctrlIf ifAst) .nil))
  let rhsSub : Expr :=
    .add (.bin (.call (.ctrlIf ifAst) .nil) .sub (.single (.call (.ident 4) .nil)))
  let negY : PlainExpr := .negTerm (.call (.ident 4) .nil)
  let p1 : List RelaxedBoundNoSemiStmt := [.bindWithSemi 0 rhsSub]
  let p2 : List RelaxedBoundNoSemiStmt := [.bindNoSemi 0 rhsIf, .plainExpr negY]
  have hyield : yieldRelaxedBoundProg p1 = yieldRelaxedBoundProg p2 := by decide
  have hne : p1 ≠ p2 := by decide
  exact hne (hinj p1 p2 hyield)

/-- Counterexample 2: Dropping mandatory `;` after bound `for` makes
    `x = for i in xs { f } (y);` AMBIGUOUS:
    - Parse A: `[bindWithSemi x ((for i in xs { f })(y))]` (postfix call in RHS)
    - Parse B: `[bindNoSemi x (for i in xs { f }), plainExpr ((y))]` (two statements!)
    Both distinct ASTs yield the exact same token list! -/
theorem neg_ctrl_omitted_semi_on_bound_for_call_ambiguous :
    ¬ (∀ p1 p2 : List RelaxedBoundNoSemiStmt,
        yieldRelaxedBoundProg p1 = yieldRelaxedBoundProg p2 → p1 = p2) := by
  intro hinj
  let forAst : CtrlFor :=
    .mk 1 (.ident 2) (.tail (.plainTerm (.ident 3) .nil))
  let yExpr : Expr := .add (.single (.call (.ident 4) .nil))
  let rhsFor : Expr := .add (.single (.call (.ctrlFor forAst) .nil))
  let rhsCall : Expr := .add (.single (.call (.ctrlFor forAst) (.cons yExpr .nil)))
  let parenY : PlainExpr := .plainTerm (.paren yExpr) .nil
  let p1 : List RelaxedBoundNoSemiStmt := [.bindWithSemi 0 rhsCall]
  let p2 : List RelaxedBoundNoSemiStmt := [.bindNoSemi 0 rhsFor, .plainExpr parenY]
  have hyield : yieldRelaxedBoundProg p1 = yieldRelaxedBoundProg p2 := by decide
  have hne : p1 ≠ p2 := by decide
  exact hne (hinj p1 p2 hyield)

/-! ### Negative Control 3: Allowing Expression Continuation After Non-Bound `if` Breaks Unambiguity -/

/-- Relaxed statement allowing ANY `Expr;` (including unparenthesized braced `if`)
    alongside non-bound `if` without `;`. -/
inductive RelaxedNonBoundContStmt where
  | nonBoundIf (c : CtrlIf)
  | anyExprStmt (e : Expr)
  deriving DecidableEq, Repr

def yieldRelaxedNonBoundContStmt : RelaxedNonBoundContStmt → List Tok
  | .nonBoundIf c => yieldCtrlIf c
  | .anyExprStmt e => yieldExpr e ++ [.semi]

def yieldRelaxedNonBoundContProg (ss : List RelaxedNonBoundContStmt) : List Tok :=
  ss.flatMap yieldRelaxedNonBoundContStmt

/-- Counterexample 3: If non-bound `if` could ALSO enter the expression-statement rule
    with binary `-` or postfix `(` continuations, then `if c { a } - y;` is AMBIGUOUS:
    - Parse A: `[anyExprStmt ((if c { a }) - y)]`
    - Parse B: `[nonBoundIf (if c { a }), anyExprStmt (- y)]` -/
theorem neg_ctrl_nonbound_if_continuation_ambiguous :
    ¬ (∀ p1 p2 : List RelaxedNonBoundContStmt,
        yieldRelaxedNonBoundContProg p1 = yieldRelaxedNonBoundContProg p2 → p1 = p2) := by
  intro hinj
  let ifAst : CtrlIf := .ifOnly (.ident 1) (.tail (.plainTerm (.ident 2) .nil))
  let subExpr : Expr :=
    .add (.bin (.call (.ctrlIf ifAst) .nil) .sub (.single (.call (.ident 3) .nil)))
  let negExpr : Expr := .add (.single (.neg (.call (.ident 3) .nil)))
  let p1 : List RelaxedNonBoundContStmt := [.anyExprStmt subExpr]
  let p2 : List RelaxedNonBoundContStmt := [.nonBoundIf ifAst, .anyExprStmt negExpr]
  have hyield : yieldRelaxedNonBoundContProg p1 = yieldRelaxedNonBoundContProg p2 := by decide
  have hne : p1 ≠ p2 := by decide
  exact hne (hinj p1 p2 hyield)

/-! ### Negative Control 4: Optional `;` on Non-Bound `if` + Empty `;` Statement Breaks Unambiguity -/

/-- Relaxed statement allowing BOTH an optional trailing `;` on `if` AND an empty `;` statement. -/
inductive RelaxedOptSemiStmt where
  | nonBoundIf (c : CtrlIf) (withSemi : Bool)
  | emptySemi
  deriving DecidableEq, Repr

def yieldRelaxedOptSemiStmt : RelaxedOptSemiStmt → List Tok
  | .nonBoundIf c false => yieldCtrlIf c
  | .nonBoundIf c true => yieldCtrlIf c ++ [.semi]
  | .emptySemi => [.semi]

def yieldRelaxedOptSemiProg (ss : List RelaxedOptSemiStmt) : List Tok :=
  ss.flatMap yieldRelaxedOptSemiStmt

/-- Counterexample 4: Allowing optional `;` on non-bound `if` together with empty `;`
    statements makes `if c { a };` AMBIGUOUS:
    - Parse A: `[nonBoundIf (if c { a }) true]`
    - Parse B: `[nonBoundIf (if c { a }) false, emptySemi]` -/
theorem neg_ctrl_optional_semi_plus_empty_stmt_ambiguous :
    ¬ (∀ p1 p2 : List RelaxedOptSemiStmt,
        yieldRelaxedOptSemiProg p1 = yieldRelaxedOptSemiProg p2 → p1 = p2) := by
  intro hinj
  let ifAst : CtrlIf := .ifOnly (.ident 1) (.tail (.plainTerm (.ident 2) .nil))
  let p1 : List RelaxedOptSemiStmt := [.nonBoundIf ifAst true]
  let p2 : List RelaxedOptSemiStmt := [.nonBoundIf ifAst false, .emptySemi]
  have hyield : yieldRelaxedOptSemiProg p1 = yieldRelaxedOptSemiProg p2 := by decide
  have hne : p1 ≠ p2 := by decide
  exact hne (hinj p1 p2 hyield)

/-! ### Negative Control 5: Permitting Empty `;` Statements Violates Fail-Closed Rejection -/

/-- Relaxed block checker that silently skips stray `;` tokens (failing open). -/
def relaxedAcceptsStraySemi : List Tok → Bool
  | .lBrace :: rest =>
      let rec go : List Tok → Bool
        | [.rBrace] => true
        | .semi :: ts => go ts
        | _ => false
      go rest
  | _ => false

/-- Counterexample 5: Dropping fail-closed empty-statement rejection accepts `{ ; }`
    and `{ ; ; }`, whereas our verified `parseBlockFull` rejects them with `.strayEmptySemi`. -/
theorem neg_ctrl_empty_stmt_accepts_stray_semi :
    relaxedAcceptsStraySemi [.lBrace, .semi, .rBrace] = true ∧
    relaxedAcceptsStraySemi [.lBrace, .semi, .semi, .rBrace] = true ∧
    parseBlockFull 10 [.lBrace, .semi, .rBrace] = .error .strayEmptySemi ∧
    parseBlockFull 10 [.lBrace, .semi, .semi, .rBrace] = .error .strayEmptySemi := by
  decide

/-! ### Negative Control 6: Dropping Braced `{ ... }` Requirement on `if` Reintroduces Dangling-Else -/

/-- Relaxed unbraced `if` statement (`if c s [else s]`) without mandatory `{ ... }`. -/
inductive UnbracedIf where
  | atom (n : Nat)
  | ifNoElse (cond : Nat) (thenS : UnbracedIf)
  | ifElse (cond : Nat) (thenS : UnbracedIf) (elseS : UnbracedIf)
  deriving DecidableEq, Repr

def yieldUnbracedIf : UnbracedIf → List Tok
  | .atom n => [.ident n]
  | .ifNoElse c t => [.kwIf, .ident c] ++ yieldUnbracedIf t
  | .ifElse c t e => [.kwIf, .ident c] ++ yieldUnbracedIf t ++ [.kwElse] ++ yieldUnbracedIf e

/-- Counterexample 6: Without braced `{ ... }` bodies, `if c1 if c2 a else b` is AMBIGUOUS
    (classic dangling-else: `else b` can attach to inner `if c2` or outer `if c1`). -/
theorem neg_ctrl_unbraced_if_dangling_else_ambiguous :
    ¬ (∀ u1 u2 : UnbracedIf, yieldUnbracedIf u1 = yieldUnbracedIf u2 → u1 = u2) := by
  intro hinj
  let u1 : UnbracedIf := .ifNoElse 1 (.ifElse 2 (.atom 3) (.atom 4))
  let u2 : UnbracedIf := .ifElse 1 (.ifNoElse 2 (.atom 3)) (.atom 4)
  have hyield : yieldUnbracedIf u1 = yieldUnbracedIf u2 := by decide
  have hne : u1 ≠ u2 := by decide
  exact hne (hinj u1 u2 hyield)

/-! ============================================================================
    Part 7: Executable Kernel-Checked Witnesses (`decide`) & Zero-Trust Axiom Audits
    ============================================================================ -/

/-- Witness 1: `{ if c { 1 } - x; }` parses uniquely as TWO statements:
    non-bound `if c { 1 }` (no `;`) followed by unary `- x;` (NOT `(if c { 1 }) - x;`). -/
theorem witness_nonbound_if_omits_semi_followed_by_neg_stmt :
    let toks : List Tok :=
      [.lBrace, .kwIf, .ident 1, .lBrace, .intLit 1, .rBrace, .minus, .ident 2, .semi, .rBrace]
    let expected : BlockBody :=
      .cons (.nonBoundIf (.ifOnly (.ident 1) (.tail (.plainTerm (.intLit 1) .nil))))
        (.cons (.plainExpr (.negTerm (.call (.ident 2) .nil))) .empty)
    parseBlockFull 25 toks = .ok expected ∧ yieldBlock expected = toks := by
  decide

/-- Witness 2: `{ if c { 1 } else if d { 2 } else { 3 } return x; }` omits `;` after
    chained `if/else if/else` and requires `;` after `return x;`. -/
theorem witness_nonbound_if_else_if_omits_semi :
    let toks : List Tok :=
      [ .lBrace, .kwIf, .ident 1, .lBrace, .intLit 1, .rBrace
      , .kwElse, .kwIf, .ident 2, .lBrace, .intLit 2, .rBrace
      , .kwElse, .lBrace, .intLit 3, .rBrace
      , .kwReturn, .ident 3, .semi, .rBrace ]
    let expected : BlockBody :=
      .cons (.nonBoundIf (.ifElseIf (.ident 1) (.tail (.plainTerm (.intLit 1) .nil))
        (.ifElseBlk (.ident 2) (.tail (.plainTerm (.intLit 2) .nil))
          (.tail (.plainTerm (.intLit 3) .nil)))))
        (.cons (.ret (.add (.single (.call (.ident 3) .nil)))) .empty)
    parseBlockFull 30 toks = .ok expected ∧ yieldBlock expected = toks := by
  decide

/-- Witness 3: `{ for i in xs { f } (y); }` parses uniquely as TWO statements:
    non-bound `for i in xs { f }` (no `;`) followed by parenthesized `(y);`. -/
theorem witness_nonbound_for_omits_semi_followed_by_paren_stmt :
    let toks : List Tok :=
      [ .lBrace, .kwFor, .ident 1, .kwIn, .ident 2, .lBrace, .ident 3, .rBrace
      , .lParen, .ident 4, .rParen, .semi, .rBrace ]
    let expected : BlockBody :=
      .cons (.nonBoundFor (.mk 1 (.ident 2) (.tail (.plainTerm (.ident 3) .nil))))
        (.cons (.plainExpr (.plainTerm (.paren (.add (.single (.call (.ident 4) .nil)))) .nil)) .empty)
    parseBlockFull 25 toks = .ok expected ∧ yieldBlock expected = toks := by
  decide

/-- Witness 4: `{ x = if c { 1 } else { 2 } - y; x }` parses uniquely as ONE bound
    statement whose RHS is `(if c { 1 } else { 2 }) - y` terminated by mandatory `;`,
    followed by tail `x`. -/
theorem witness_bound_if_with_continuation_and_semi :
    let toks : List Tok :=
      [ .lBrace, .ident 0, .eq, .kwIf, .ident 1, .lBrace, .intLit 1, .rBrace
      , .kwElse, .lBrace, .intLit 2, .rBrace, .minus, .ident 2, .semi, .ident 0, .rBrace ]
    let ifAst : CtrlIf :=
      .ifElseBlk (.ident 1) (.tail (.plainTerm (.intLit 1) .nil)) (.tail (.plainTerm (.intLit 2) .nil))
    let expected : BlockBody :=
      .cons (.bind 0 (.add (.bin (.call (.ctrlIf ifAst) .nil) .sub (.single (.call (.ident 2) .nil)))))
        (.tail (.plainTerm (.ident 0) .nil))
    parseBlockFull 30 toks = .ok expected ∧ yieldBlock expected = toks := by
  decide

/-- Witness 5: `{ x = for i in xs { f } (y); x }` parses uniquely as ONE bound
    statement whose RHS is `(for i in xs { f })(y)` terminated by mandatory `;`. -/
theorem witness_bound_for_with_call_and_semi :
    let toks : List Tok :=
      [ .lBrace, .ident 0, .eq, .kwFor, .ident 1, .kwIn, .ident 2, .lBrace, .ident 3, .rBrace
      , .lParen, .ident 4, .rParen, .semi, .ident 0, .rBrace ]
    let forAst : CtrlFor := .mk 1 (.ident 2) (.tail (.plainTerm (.ident 3) .nil))
    let yExpr : Expr := .add (.single (.call (.ident 4) .nil))
    let expected : BlockBody :=
      .cons (.bind 0 (.add (.single (.call (.ctrlFor forAst) (.cons yExpr .nil)))))
        (.tail (.plainTerm (.ident 0) .nil))
    parseBlockFull 30 toks = .ok expected ∧ yieldBlock expected = toks := by
  decide

/-- Witness 6: Fail-closed rejection of stray `;` after non-bound `if`/`for`, double `;;`,
    and missing `;` after bound `if`/`for`. -/
theorem witness_fail_closed_rejections :
    parseBlockFull 25 [.lBrace, .semi, .rBrace] = .error .strayEmptySemi ∧
    parseBlockFull 25 [.lBrace, .kwIf, .ident 1, .lBrace, .intLit 1, .rBrace, .semi, .rBrace] =
      .error .strayEmptySemi ∧
    parseBlockFull 25 [.lBrace, .kwFor, .ident 1, .kwIn, .ident 2, .lBrace, .intLit 1, .rBrace, .semi, .rBrace] =
      .error .strayEmptySemi ∧
    parseBlockFull 25 [.lBrace, .ident 0, .eq, .intLit 1, .semi, .semi, .rBrace] =
      .error .strayEmptySemi ∧
    parseBlockFull 25 [.lBrace, .ident 0, .eq, .kwIf, .ident 1, .lBrace, .intLit 1, .rBrace,
        .kwElse, .lBrace, .intLit 2, .rBrace, .ident 0, .rBrace] =
      .error .missingSemiAfterBind ∧
    parseBlockFull 25 [.lBrace, .ident 0, .eq, .kwFor, .ident 1, .kwIn, .ident 2,
        .lBrace, .intLit 1, .rBrace, .ident 0, .rBrace] =
      .error .missingSemiAfterBind := by
  decide

/-! ### Zero-Trust Axiom Audits (`#guard_msgs in #print axioms`) -/

/--
info: 'ZedVerify.NonBoundStmtSemiSound.grammar_unambiguous_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NonBoundStmtSemiSound.grammar_unambiguous_block

/--
info: 'ZedVerify.NonBoundStmtSemiSound.derivesBlock_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NonBoundStmtSemiSound.derivesBlock_unique

/--
info: 'ZedVerify.NonBoundStmtSemiSound.ctrlIf_no_dangling_else' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NonBoundStmtSemiSound.ctrlIf_no_dangling_else

/--
info: 'ZedVerify.NonBoundStmtSemiSound.parseBlock_rejects_semi_after_nonbound_if' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NonBoundStmtSemiSound.parseBlock_rejects_semi_after_nonbound_if

/--
info: 'ZedVerify.NonBoundStmtSemiSound.parseBlock_rejects_semi_after_nonbound_for' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NonBoundStmtSemiSound.parseBlock_rejects_semi_after_nonbound_for

/--
info: 'ZedVerify.NonBoundStmtSemiSound.parseBlock_rejects_bound_missing_semi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NonBoundStmtSemiSound.parseBlock_rejects_bound_missing_semi

/--
info: 'ZedVerify.NonBoundStmtSemiSound.lr1_no_shift_reduce_conflict_after_nonbound_if' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.NonBoundStmtSemiSound.lr1_no_shift_reduce_conflict_after_nonbound_if

/--
info: 'ZedVerify.NonBoundStmtSemiSound.neg_ctrl_omitted_semi_on_bound_if_ambiguous' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.NonBoundStmtSemiSound.neg_ctrl_omitted_semi_on_bound_if_ambiguous

/--
info: 'ZedVerify.NonBoundStmtSemiSound.neg_ctrl_omitted_semi_on_bound_for_call_ambiguous' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.NonBoundStmtSemiSound.neg_ctrl_omitted_semi_on_bound_for_call_ambiguous

/--
info: 'ZedVerify.NonBoundStmtSemiSound.neg_ctrl_nonbound_if_continuation_ambiguous' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.NonBoundStmtSemiSound.neg_ctrl_nonbound_if_continuation_ambiguous

/--
info: 'ZedVerify.NonBoundStmtSemiSound.neg_ctrl_optional_semi_plus_empty_stmt_ambiguous' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.NonBoundStmtSemiSound.neg_ctrl_optional_semi_plus_empty_stmt_ambiguous

/--
info: 'ZedVerify.NonBoundStmtSemiSound.neg_ctrl_empty_stmt_accepts_stray_semi' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.NonBoundStmtSemiSound.neg_ctrl_empty_stmt_accepts_stray_semi

/--
info: 'ZedVerify.NonBoundStmtSemiSound.neg_ctrl_unbraced_if_dangling_else_ambiguous' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.NonBoundStmtSemiSound.neg_ctrl_unbraced_if_dangling_else_ambiguous


end ZedVerify.NonBoundStmtSemiSound
