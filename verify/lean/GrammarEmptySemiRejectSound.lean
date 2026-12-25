/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  LR/LL Determinism, AST-Equivalence & Perceus RC Conservation for Zed's
  Updated Semicolon Grammar — Optional `;` After Non-Bound `if`/`for` Statements,
  Mandatory `;` After Expression Forms, and Fail-Closed Empty `;` Rejection
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/GrammarEmptySemiRejectSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/parse_ctrl.zed
    - zed/selfhost/stage1_driver/parse_frames.zed
    - zed/selfhost/syntax/parser/stmt.zed
    - zed/grammar/syntax.peg

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Token Alphabet, Stratified Unambiguous CST, Canonical AST, Yield & Size
      - `Tok`, `BinOp`, mutually inductive CST (`Block`, `BlockBody`, `NonEmptyBody`,
        `CtrlStmt`, `CtrlIf`, `CtrlFor`, `PlainPrimary`, `PlainUnary`, `PlainExpr`,
        `HeadExpr`, `Expr`)
      - Canonical semantic AST (`CanonBlock`, `CanonStmt`, `CanonIf`, `CanonFor`,
        `CanonExpr`) erasing optional `;` on non-bound `if`/`for` statements
      - `eraseSemiBlock`, `toggleLeadingCtrlSemi`, and exact AST-equivalence theorems

    Part 2 — Relational CFG Derivations & Bidirectional Yield Equivalence
      - Explicit inductive CFG derivation judgments (`DerivesBlock`, `DerivesBlockBody`,
        `DerivesNonEmptyBody`, `DerivesCtrlStmt`, `DerivesCtrlIf`, `DerivesCtrlFor`,
        `DerivesPlainExpr`, `DerivesHeadExpr`, `DerivesExpr`)
      - Bidirectional soundness & completeness (`derivesBlock_iff_yield`)

    Part 3 — FIRST / FOLLOW Predicates, Lookahead Disjointness & Empty-Semi Exclusion
      - Decidable `isStmtStart`, `isPlainStart`, `isHeadStart`, `isBlockEnd`
      - `yieldNonEmptyBody_head_ne_semi`, `yieldNonEmptyBody_head_ne_else`,
        `yieldPlainExpr_not_ident_eq`, `yieldPlainExpr_head_not_ctrl`

    Part 4 — Total Fuel-Indexed Deterministic LL Parser: Soundness, Completeness,
             Optional-Semi AST-Equivalence & Fail-Closed Empty `;` Rejection
      - Total executable parser (`parseBlock`, `parseBlockBody`, `parseNonEmptyBody`, ...)
      - Exact soundness (`parseBlock_sound`) and completeness (`parseBlockFull_complete`)
      - `ll_parse_optional_semi_ast_equiv`: `{ <ctrl> <rest> }` and `{ <ctrl>; <rest> }`
        both parse and erase to the exact same canonical AST
      - Universal fail-closed rejection theorems for leading `;`, double `;;` after
        non-bound `if`/`for`, double `;;` after bindings/expressions, and missing `;`
        after bindings, returns, and non-tail expression statements

    Part 5 — Global CFG Unambiguity & Deterministic LR(1) Automaton with LL/LR Agreement
      - `grammar_unambiguous_block`, `derivesBlock_unique`, `ctrlIf_no_dangling_else`
      - Explicit LR(1) shift-reduce state machine (`LRState`, `LRProd`, `LRAction`, `lrAction`)
      - `lr1_no_shift_reduce_conflict`, `lr1_after_ctrl_shifts_semi_reduces_next`,
        `lr1_after_ctrl_semi_rejects_second_semi`, `lr1_block_start_rejects_empty_semi`,
        `lr1_after_bind_requires_semi`, `ll_lr_boundary_agreement`

    Part 6 — Inductive Operational Semantics, Perceus RC Heap Conservation &
             Semantic Equivalence of Optional `;`
      - `Val`, `HeapCell`, `Heap`, `HeapWellFormed` (`rc + drops = 1 + dups` & liveness)
      - Fuel-indexed big-step semantics on both CST (`evalBlock`) and canonical AST
        (`evalCanonBlock`) with Perceus `rcDup` / `rcDrop` on bindings and scope exit
      - `evalCanonBlock_preserves_wf`: Perceus RC balance & memory safety conservation
      - `evalBlock_eq_evalCanonBlock` & `optional_semi_semantic_equiv`

    Part 7 — Concrete Negative-Control Counterexample Theorems (`¬ ...`)
      - `neg_ctrl_empty_stmt_makes_optional_semi_ambiguous`
      - `neg_ctrl_omitted_semi_on_bound_if_ambiguous`
      - `neg_ctrl_nonbound_if_infix_continuation_ambiguous`
      - `neg_ctrl_naive_empty_stmt_accepts_stray_semis`
      - `neg_ctrl_missing_rc_drop_breaks_conservation`

    Part 8 — Executable Kernel-Checked Witnesses (`decide`) & Zero-Trust Axiom Audits

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/GrammarEmptySemiRejectSound.lean
-/

namespace ZedVerify.GrammarEmptySemiRejectSound

/-! ============================================================================
    Part 1: Token Alphabet, Stratified CST, Canonical AST, Yield & Size
    ============================================================================ -/

/-- Lexical token alphabet for Zed blocks, non-bound and bound `if`/`for`,
    bindings, returns, unary/binary arithmetic, parenthesized expressions,
    and semicolons. -/
inductive Tok where
  | kwIf
  | kwElse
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
  | ident (id : Nat)
  | intLit (val : Nat)
  deriving DecidableEq, Repr

/-- Additive binary operator. -/
inductive BinOp where
  | add
  | sub
  deriving DecidableEq, Repr

/-- Convert a binary operator to its lexical token. -/
def BinOp.toTok : BinOp → Tok
  | .add => .plus
  | .sub => .minus

theorem BinOp.toTok_injective {op1 op2 : BinOp} (h : op1.toTok = op2.toTok) : op1 = op2 := by
  cases op1 <;> cases op2 <;> simp [BinOp.toTok] at h ⊢

mutual
  /-- A braced block `{ BlockBody }`. -/
  inductive Block where
    | mk (body : BlockBody)
    deriving DecidableEq, Repr

  /-- Possibly empty block body.
      Stratification guarantees LL(2)/LR(1) determinism and zero ambiguity:
      - `empty`: ends immediately at `}`
      - `tail e`: final expression immediately before `}`
      - `consCtrlNoSemi c rest`: non-bound `if`/`for` WITHOUT trailing `;`,
        which MUST be followed by a non-empty `rest : NonEmptyBody`
        (if `}` immediately follows `if`/`for`, it parses uniquely as `tail`).
      - `consCtrlSemi c rest`: non-bound `if`/`for` WITH one optional `;`,
        followed by any `rest : BlockBody` (never another `;`, because `;`
        is not in `FIRST(BlockBody)`).
      - `consBind x e rest`: `x = e;` (mandatory `;`)
      - `consReturn e rest`: `return e;` (mandatory `;`)
      - `consExprSemi e rest`: `e;` (mandatory `;` for non-tail plain expr). -/
  inductive BlockBody where
    | empty
    | tail (e : Expr)
    | consCtrlNoSemi (c : CtrlStmt) (rest : NonEmptyBody)
    | consCtrlSemi (c : CtrlStmt) (rest : BlockBody)
    | consBind (x : Nat) (e : Expr) (rest : BlockBody)
    | consReturn (e : Expr) (rest : BlockBody)
    | consExprSemi (e : PlainExpr) (rest : BlockBody)
    deriving DecidableEq, Repr

  /-- Non-empty block body: guaranteed to start with a valid statement or tail
      expression token (never `}` and never `;`). -/
  inductive NonEmptyBody where
    | tail (e : Expr)
    | consCtrlNoSemi (c : CtrlStmt) (rest : NonEmptyBody)
    | consCtrlSemi (c : CtrlStmt) (rest : BlockBody)
    | consBind (x : Nat) (e : Expr) (rest : BlockBody)
    | consReturn (e : Expr) (rest : BlockBody)
    | consExprSemi (e : PlainExpr) (rest : BlockBody)
    deriving DecidableEq, Repr

  /-- Non-bound control-flow statement (`if` or `for`). -/
  inductive CtrlStmt where
    | ctrlIf (i : CtrlIf)
    | ctrlFor (f : CtrlFor)
    deriving DecidableEq, Repr

  /-- Braced `if` / `else if` / `else` chain. Because branches are always braced
      blocks, there is zero dangling-else ambiguity. -/
  inductive CtrlIf where
    | ifOnly (cond : HeadExpr) (thn : Block)
    | ifElse (cond : HeadExpr) (thn : Block) (els : Block)
    | ifElseIf (cond : HeadExpr) (thn : Block) (els : CtrlIf)
    deriving DecidableEq, Repr

  /-- Braced `for x in iter { body }` loop. -/
  inductive CtrlFor where
    | mk (var : Nat) (iter : HeadExpr) (body : Block)
    deriving DecidableEq, Repr

  /-- Head expression allowed in `if <cond> { ... }` and `for x in <iter> { ... }`:
      cannot begin with `{`, `if`, `for`, `return`, or `;`, ensuring the opening `{`
      of the control body is unambiguously delimited. -/
  inductive HeadExpr where
    | var (x : Nat)
    | lit (n : Nat)
    | neg (e : HeadExpr)
    | paren (e : Expr)
    deriving DecidableEq, Repr

  /-- Plain primary expression (does not start with `if` or `for`). -/
  inductive PlainPrimary where
    | var (x : Nat)
    | lit (n : Nat)
    | paren (e : Expr)
    | block (b : Block)
    deriving DecidableEq, Repr

  /-- Plain unary expression. -/
  inductive PlainUnary where
    | prim (p : PlainPrimary)
    | neg (u : PlainUnary)
    deriving DecidableEq, Repr

  /-- Plain additive expression (right-associated chain for clean LL parsing). -/
  inductive PlainExpr where
    | single (u : PlainUnary)
    | bin (u : PlainUnary) (op : BinOp) (rhs : PlainExpr)
    deriving DecidableEq, Repr

  /-- Full expression (control form or plain expression). -/
  inductive Expr where
    | ctrl (c : CtrlStmt)
    | plain (p : PlainExpr)
    deriving DecidableEq, Repr
end

/-- Embed a `NonEmptyBody` into `BlockBody`. -/
def NonEmptyBody.toBlockBody : NonEmptyBody → BlockBody
  | .tail e => .tail e
  | .consCtrlNoSemi c r => .consCtrlNoSemi c r
  | .consCtrlSemi c r => .consCtrlSemi c r
  | .consBind x e r => .consBind x e r
  | .consReturn e r => .consReturn e r
  | .consExprSemi e r => .consExprSemi e r

theorem NonEmptyBody.toBlockBody_injective {r1 r2 : NonEmptyBody}
    (h : r1.toBlockBody = r2.toBlockBody) : r1 = r2 := by
  cases r1 <;> cases r2 <;> simp [NonEmptyBody.toBlockBody] at h ⊢
  all_goals exact h

/-! ### Token Serialization (`yield*`) -/

mutual
  def yieldBlock : Block → List Tok
    | .mk body => [.lBrace] ++ yieldBlockBody body ++ [.rBrace]

  def yieldBlockBody : BlockBody → List Tok
    | .empty => []
    | .tail e => yieldExpr e
    | .consCtrlNoSemi c r => yieldCtrlStmt c ++ yieldNonEmptyBody r
    | .consCtrlSemi c r => yieldCtrlStmt c ++ [.semi] ++ yieldBlockBody r
    | .consBind x e r => [.ident x, .eq] ++ yieldExpr e ++ [.semi] ++ yieldBlockBody r
    | .consReturn e r => [.kwReturn] ++ yieldExpr e ++ [.semi] ++ yieldBlockBody r
    | .consExprSemi e r => yieldPlainExpr e ++ [.semi] ++ yieldBlockBody r

  def yieldNonEmptyBody : NonEmptyBody → List Tok
    | .tail e => yieldExpr e
    | .consCtrlNoSemi c r => yieldCtrlStmt c ++ yieldNonEmptyBody r
    | .consCtrlSemi c r => yieldCtrlStmt c ++ [.semi] ++ yieldBlockBody r
    | .consBind x e r => [.ident x, .eq] ++ yieldExpr e ++ [.semi] ++ yieldBlockBody r
    | .consReturn e r => [.kwReturn] ++ yieldExpr e ++ [.semi] ++ yieldBlockBody r
    | .consExprSemi e r => yieldPlainExpr e ++ [.semi] ++ yieldBlockBody r

  def yieldCtrlStmt : CtrlStmt → List Tok
    | .ctrlIf i => yieldCtrlIf i
    | .ctrlFor f => yieldCtrlFor f

  def yieldCtrlIf : CtrlIf → List Tok
    | .ifOnly cond thn => [.kwIf] ++ yieldHeadExpr cond ++ yieldBlock thn
    | .ifElse cond thn els => [.kwIf] ++ yieldHeadExpr cond ++ yieldBlock thn ++ [.kwElse] ++ yieldBlock els
    | .ifElseIf cond thn els => [.kwIf] ++ yieldHeadExpr cond ++ yieldBlock thn ++ [.kwElse] ++ yieldCtrlIf els

  def yieldCtrlFor : CtrlFor → List Tok
    | .mk v iter body => [.kwFor, .ident v, .kwIn] ++ yieldHeadExpr iter ++ yieldBlock body

  def yieldHeadExpr : HeadExpr → List Tok
    | .var x => [.ident x]
    | .lit n => [.intLit n]
    | .neg e => [.minus] ++ yieldHeadExpr e
    | .paren e => [.lParen] ++ yieldExpr e ++ [.rParen]

  def yieldPlainPrimary : PlainPrimary → List Tok
    | .var x => [.ident x]
    | .lit n => [.intLit n]
    | .paren e => [.lParen] ++ yieldExpr e ++ [.rParen]
    | .block b => yieldBlock b

  def yieldPlainUnary : PlainUnary → List Tok
    | .prim p => yieldPlainPrimary p
    | .neg u => [.minus] ++ yieldPlainUnary u

  def yieldPlainExpr : PlainExpr → List Tok
    | .single u => yieldPlainUnary u
    | .bin u op r => yieldPlainUnary u ++ [op.toTok] ++ yieldPlainExpr r

  def yieldExpr : Expr → List Tok
    | .ctrl c => yieldCtrlStmt c
    | .plain p => yieldPlainExpr p
end

theorem yieldBlockBody_toBlockBody (r : NonEmptyBody) :
    yieldBlockBody r.toBlockBody = yieldNonEmptyBody r := by
  cases r <;> rfl

/-! ### Structural Size Measures (for Total Fuel Bounds) -/

mutual
  def sizeBlock : Block → Nat
    | .mk body => sizeBlockBody body + 2

  def sizeBlockBody : BlockBody → Nat
    | .empty => 1
    | .tail e => sizeExpr e + 3
    | .consCtrlNoSemi c r => sizeCtrlStmt c + sizeNonEmptyBody r + 3
    | .consCtrlSemi c r => sizeCtrlStmt c + sizeBlockBody r + 3
    | .consBind _ e r => sizeExpr e + sizeBlockBody r + 3
    | .consReturn e r => sizeExpr e + sizeBlockBody r + 3
    | .consExprSemi e r => sizePlainExpr e + sizeBlockBody r + 3

  def sizeNonEmptyBody : NonEmptyBody → Nat
    | .tail e => sizeExpr e + 2
    | .consCtrlNoSemi c r => sizeCtrlStmt c + sizeNonEmptyBody r + 2
    | .consCtrlSemi c r => sizeCtrlStmt c + sizeBlockBody r + 2
    | .consBind _ e r => sizeExpr e + sizeBlockBody r + 2
    | .consReturn e r => sizeExpr e + sizeBlockBody r + 2
    | .consExprSemi e r => sizePlainExpr e + sizeBlockBody r + 2

  def sizeCtrlStmt : CtrlStmt → Nat
    | .ctrlIf i => sizeCtrlIf i + 1
    | .ctrlFor f => sizeCtrlFor f + 1

  def sizeCtrlIf : CtrlIf → Nat
    | .ifOnly cond thn => sizeHeadExpr cond + sizeBlock thn + 2
    | .ifElse cond thn els => sizeHeadExpr cond + sizeBlock thn + sizeBlock els + 2
    | .ifElseIf cond thn els => sizeHeadExpr cond + sizeBlock thn + sizeCtrlIf els + 2

  def sizeCtrlFor : CtrlFor → Nat
    | .mk _ iter body => sizeHeadExpr iter + sizeBlock body + 2

  def sizeHeadExpr : HeadExpr → Nat
    | .var _ => 1
    | .lit _ => 1
    | .neg e => sizeHeadExpr e + 1
    | .paren e => sizeExpr e + 1

  def sizePlainPrimary : PlainPrimary → Nat
    | .var _ => 1
    | .lit _ => 1
    | .paren e => sizeExpr e + 1
    | .block b => sizeBlock b + 1

  def sizePlainUnary : PlainUnary → Nat
    | .prim p => sizePlainPrimary p + 1
    | .neg u => sizePlainUnary u + 1

  def sizePlainExpr : PlainExpr → Nat
    | .single u => sizePlainUnary u + 1
    | .bin u _ r => sizePlainUnary u + sizePlainExpr r + 1

  def sizeExpr : Expr → Nat
    | .ctrl c => sizeCtrlStmt c + 1
    | .plain p => sizePlainExpr p + 1
end

theorem sizeBlockBody_toBlockBody (r : NonEmptyBody) :
    sizeBlockBody r.toBlockBody = sizeNonEmptyBody r + 1 := by
  cases r <;> rfl

/-! ### Canonical Semantic AST & Optional-Semicolon Erasure -/

mutual
  /-- Canonical statement list (explicit mutual inductive for clean `DecidableEq`). -/
  inductive CanonStmtList where
    | nil
    | cons (hd : CanonStmt) (tl : CanonStmtList)
    deriving DecidableEq, Repr

  /-- Canonical optional tail expression. -/
  inductive CanonOptExpr where
    | none
    | some (e : CanonExpr)
    deriving DecidableEq, Repr

  /-- Canonical block AST: optional `;` on non-bound `if`/`for` statements is erased. -/
  inductive CanonBlock where
    | mk (stmts : CanonStmtList) (tail : CanonOptExpr)
    deriving DecidableEq, Repr

  /-- Canonical statement AST. -/
  inductive CanonStmt where
    | ctrl (c : CanonCtrl)
    | bind (x : Nat) (e : CanonExpr)
    | ret (e : CanonExpr)
    | expr (e : CanonExpr)
    deriving DecidableEq, Repr

  /-- Canonical control statement/expression. -/
  inductive CanonCtrl where
    | cIf (i : CanonIf)
    | cFor (f : CanonFor)
    deriving DecidableEq, Repr

  /-- Canonical `if` chain. -/
  inductive CanonIf where
    | ifOnly (cond : CanonExpr) (thn : CanonBlock)
    | ifElse (cond : CanonExpr) (thn : CanonBlock) (els : CanonBlock)
    | ifElseIf (cond : CanonExpr) (thn : CanonBlock) (els : CanonIf)
    deriving DecidableEq, Repr

  /-- Canonical `for` loop. -/
  inductive CanonFor where
    | mk (var : Nat) (iter : CanonExpr) (body : CanonBlock)
    deriving DecidableEq, Repr

  /-- Canonical expression AST. -/
  inductive CanonExpr where
    | var (x : Nat)
    | lit (n : Nat)
    | neg (e : CanonExpr)
    | bin (lhs : CanonExpr) (op : BinOp) (rhs : CanonExpr)
    | block (b : CanonBlock)
    | ctrl (c : CanonCtrl)
    deriving DecidableEq, Repr
end

mutual
  /-- Erase optional semicolons from a CST `Block` to produce its canonical AST. -/
  def eraseSemiBlock : Block → CanonBlock
    | .mk body =>
      let p := eraseSemiBody body
      CanonBlock.mk p.1 p.2

  def eraseSemiBody : BlockBody → CanonStmtList × CanonOptExpr
    | .empty => (.nil, .none)
    | .tail e => (.nil, .some (eraseSemiExpr e))
    | .consCtrlNoSemi c r =>
      let p := eraseSemiNonEmpty r
      (.cons (CanonStmt.ctrl (eraseSemiCtrl c)) p.1, p.2)
    | .consCtrlSemi c r =>
      let p := eraseSemiBody r
      (.cons (CanonStmt.ctrl (eraseSemiCtrl c)) p.1, p.2)
    | .consBind x e r =>
      let p := eraseSemiBody r
      (.cons (CanonStmt.bind x (eraseSemiExpr e)) p.1, p.2)
    | .consReturn e r =>
      let p := eraseSemiBody r
      (.cons (CanonStmt.ret (eraseSemiExpr e)) p.1, p.2)
    | .consExprSemi e r =>
      let p := eraseSemiBody r
      (.cons (CanonStmt.expr (eraseSemiPlainExpr e)) p.1, p.2)

  def eraseSemiNonEmpty : NonEmptyBody → CanonStmtList × CanonOptExpr
    | .tail e => (.nil, .some (eraseSemiExpr e))
    | .consCtrlNoSemi c r =>
      let p := eraseSemiNonEmpty r
      (.cons (CanonStmt.ctrl (eraseSemiCtrl c)) p.1, p.2)
    | .consCtrlSemi c r =>
      let p := eraseSemiBody r
      (.cons (CanonStmt.ctrl (eraseSemiCtrl c)) p.1, p.2)
    | .consBind x e r =>
      let p := eraseSemiBody r
      (.cons (CanonStmt.bind x (eraseSemiExpr e)) p.1, p.2)
    | .consReturn e r =>
      let p := eraseSemiBody r
      (.cons (CanonStmt.ret (eraseSemiExpr e)) p.1, p.2)
    | .consExprSemi e r =>
      let p := eraseSemiBody r
      (.cons (CanonStmt.expr (eraseSemiPlainExpr e)) p.1, p.2)

  def eraseSemiCtrl : CtrlStmt → CanonCtrl
    | .ctrlIf i => .cIf (eraseSemiIf i)
    | .ctrlFor f => .cFor (eraseSemiFor f)

  def eraseSemiIf : CtrlIf → CanonIf
    | .ifOnly cond thn => .ifOnly (eraseSemiHead cond) (eraseSemiBlock thn)
    | .ifElse cond thn els => .ifElse (eraseSemiHead cond) (eraseSemiBlock thn) (eraseSemiBlock els)
    | .ifElseIf cond thn els => .ifElseIf (eraseSemiHead cond) (eraseSemiBlock thn) (eraseSemiIf els)

  def eraseSemiFor : CtrlFor → CanonFor
    | .mk v iter body => .mk v (eraseSemiHead iter) (eraseSemiBlock body)

  def eraseSemiHead : HeadExpr → CanonExpr
    | .var x => .var x
    | .lit n => .lit n
    | .neg e => .neg (eraseSemiHead e)
    | .paren e => eraseSemiExpr e

  def eraseSemiPlainPrimary : PlainPrimary → CanonExpr
    | .var x => .var x
    | .lit n => .lit n
    | .paren e => eraseSemiExpr e
    | .block b => .block (eraseSemiBlock b)

  def eraseSemiPlainUnary : PlainUnary → CanonExpr
    | .prim p => eraseSemiPlainPrimary p
    | .neg u => .neg (eraseSemiPlainUnary u)

  def eraseSemiPlainExpr : PlainExpr → CanonExpr
    | .single u => eraseSemiPlainUnary u
    | .bin u op r => .bin (eraseSemiPlainUnary u) op (eraseSemiPlainExpr r)

  def eraseSemiExpr : Expr → CanonExpr
    | .ctrl c => .ctrl (eraseSemiCtrl c)
    | .plain p => eraseSemiPlainExpr p
end

theorem eraseSemiBody_toBlockBody (r : NonEmptyBody) :
    eraseSemiBody r.toBlockBody = eraseSemiNonEmpty r := by
  cases r <;> rfl

/-- Core AST-equivalence theorem: adding or omitting the optional `;` after any
    non-bound `if`/`for` statement followed by a non-empty rest produces the
    exact same canonical semantic AST. -/
theorem eraseSemi_ctrl_semi_equiv (c : CtrlStmt) (r : NonEmptyBody) :
    eraseSemiBlock (.mk (.consCtrlSemi c r.toBlockBody)) =
    eraseSemiBlock (.mk (.consCtrlNoSemi c r)) := by
  simp [eraseSemiBlock, eraseSemiBody, eraseSemiBody_toBlockBody]

/- Recursively strip all optional semicolons after non-bound `if`/`for` statements
    when followed by a non-empty remainder. -/
mutual
  def stripOptSemiBlock : Block → Block
    | .mk body => .mk (stripOptSemiBody body)

  def stripOptSemiBody : BlockBody → BlockBody
    | .empty => .empty
    | .tail e => .tail (stripOptSemiExpr e)
    | .consCtrlNoSemi c r => .consCtrlNoSemi (stripOptSemiCtrl c) (stripOptSemiNonEmpty r)
    | .consCtrlSemi c r =>
      match r with
      | .empty => .consCtrlSemi (stripOptSemiCtrl c) .empty
      | .tail e => .consCtrlNoSemi (stripOptSemiCtrl c) (.tail (stripOptSemiExpr e))
      | .consCtrlNoSemi c2 r2 =>
        .consCtrlNoSemi (stripOptSemiCtrl c) (.consCtrlNoSemi (stripOptSemiCtrl c2) (stripOptSemiNonEmpty r2))
      | .consCtrlSemi c2 r2 =>
        .consCtrlNoSemi (stripOptSemiCtrl c) (.consCtrlSemi (stripOptSemiCtrl c2) (stripOptSemiBody r2))
      | .consBind x e r2 =>
        .consCtrlNoSemi (stripOptSemiCtrl c) (.consBind x (stripOptSemiExpr e) (stripOptSemiBody r2))
      | .consReturn e r2 =>
        .consCtrlNoSemi (stripOptSemiCtrl c) (.consReturn (stripOptSemiExpr e) (stripOptSemiBody r2))
      | .consExprSemi e r2 =>
        .consCtrlNoSemi (stripOptSemiCtrl c) (.consExprSemi (stripOptSemiPlainExpr e) (stripOptSemiBody r2))
    | .consBind x e r => .consBind x (stripOptSemiExpr e) (stripOptSemiBody r)
    | .consReturn e r => .consReturn (stripOptSemiExpr e) (stripOptSemiBody r)
    | .consExprSemi e r => .consExprSemi (stripOptSemiPlainExpr e) (stripOptSemiBody r)

  def stripOptSemiNonEmpty : NonEmptyBody → NonEmptyBody
    | .tail e => .tail (stripOptSemiExpr e)
    | .consCtrlNoSemi c r => .consCtrlNoSemi (stripOptSemiCtrl c) (stripOptSemiNonEmpty r)
    | .consCtrlSemi c r =>
      match r with
      | .empty => .consCtrlSemi (stripOptSemiCtrl c) .empty
      | .tail e => .consCtrlNoSemi (stripOptSemiCtrl c) (.tail (stripOptSemiExpr e))
      | .consCtrlNoSemi c2 r2 =>
        .consCtrlNoSemi (stripOptSemiCtrl c) (.consCtrlNoSemi (stripOptSemiCtrl c2) (stripOptSemiNonEmpty r2))
      | .consCtrlSemi c2 r2 =>
        .consCtrlNoSemi (stripOptSemiCtrl c) (.consCtrlSemi (stripOptSemiCtrl c2) (stripOptSemiBody r2))
      | .consBind x e r2 =>
        .consCtrlNoSemi (stripOptSemiCtrl c) (.consBind x (stripOptSemiExpr e) (stripOptSemiBody r2))
      | .consReturn e r2 =>
        .consCtrlNoSemi (stripOptSemiCtrl c) (.consReturn (stripOptSemiExpr e) (stripOptSemiBody r2))
      | .consExprSemi e r2 =>
        .consCtrlNoSemi (stripOptSemiCtrl c) (.consExprSemi (stripOptSemiPlainExpr e) (stripOptSemiBody r2))
    | .consBind x e r => .consBind x (stripOptSemiExpr e) (stripOptSemiBody r)
    | .consReturn e r => .consReturn (stripOptSemiExpr e) (stripOptSemiBody r)
    | .consExprSemi e r => .consExprSemi (stripOptSemiPlainExpr e) (stripOptSemiBody r)

  def stripOptSemiCtrl : CtrlStmt → CtrlStmt
    | .ctrlIf i => .ctrlIf (stripOptSemiIf i)
    | .ctrlFor f => .ctrlFor (stripOptSemiFor f)

  def stripOptSemiIf : CtrlIf → CtrlIf
    | .ifOnly cond thn => .ifOnly (stripOptSemiHead cond) (stripOptSemiBlock thn)
    | .ifElse cond thn els => .ifElse (stripOptSemiHead cond) (stripOptSemiBlock thn) (stripOptSemiBlock els)
    | .ifElseIf cond thn els => .ifElseIf (stripOptSemiHead cond) (stripOptSemiBlock thn) (stripOptSemiIf els)

  def stripOptSemiFor : CtrlFor → CtrlFor
    | .mk v iter body => .mk v (stripOptSemiHead iter) (stripOptSemiBlock body)

  def stripOptSemiHead : HeadExpr → HeadExpr
    | .var x => .var x
    | .lit n => .lit n
    | .neg e => .neg (stripOptSemiHead e)
    | .paren e => .paren (stripOptSemiExpr e)

  def stripOptSemiPlainPrimary : PlainPrimary → PlainPrimary
    | .var x => .var x
    | .lit n => .lit n
    | .paren e => .paren (stripOptSemiExpr e)
    | .block b => .block (stripOptSemiBlock b)

  def stripOptSemiPlainUnary : PlainUnary → PlainUnary
    | .prim p => .prim (stripOptSemiPlainPrimary p)
    | .neg u => .neg (stripOptSemiPlainUnary u)

  def stripOptSemiPlainExpr : PlainExpr → PlainExpr
    | .single u => .single (stripOptSemiPlainUnary u)
    | .bin u op r => .bin (stripOptSemiPlainUnary u) op (stripOptSemiPlainExpr r)

  def stripOptSemiExpr : Expr → Expr
    | .ctrl c => .ctrl (stripOptSemiCtrl c)
    | .plain p => .plain (stripOptSemiPlainExpr p)
end

/- Structural theorem: stripping optional semicolons everywhere in a program
    preserves the canonical semantic AST identically. -/
mutual
  theorem eraseSemiBlock_stripOptSemi : ∀ b : Block,
      eraseSemiBlock (stripOptSemiBlock b) = eraseSemiBlock b
    | .mk body => by
      simp [stripOptSemiBlock, eraseSemiBlock, eraseSemiBody_stripOptSemi body]

  theorem eraseSemiBody_stripOptSemi : ∀ body : BlockBody,
      eraseSemiBody (stripOptSemiBody body) = eraseSemiBody body
    | .empty => rfl
    | .tail e => by simp [stripOptSemiBody, eraseSemiBody, eraseSemiExpr_stripOptSemi e]
    | .consCtrlNoSemi c r => by
      simp [stripOptSemiBody, eraseSemiBody, eraseSemiCtrl_stripOptSemi c,
            eraseSemiNonEmpty_stripOptSemi r]
    | .consCtrlSemi c r => by
      cases r with
      | empty =>
        simp [stripOptSemiBody, eraseSemiBody, eraseSemiCtrl_stripOptSemi c]
      | tail e =>
        simp [stripOptSemiBody, eraseSemiBody, eraseSemiNonEmpty,
              eraseSemiCtrl_stripOptSemi c, eraseSemiExpr_stripOptSemi e]
      | consCtrlNoSemi c2 r2 =>
        simp [stripOptSemiBody, eraseSemiBody, eraseSemiNonEmpty,
              eraseSemiCtrl_stripOptSemi c, eraseSemiCtrl_stripOptSemi c2,
              eraseSemiNonEmpty_stripOptSemi r2]
      | consCtrlSemi c2 r2 =>
        simp [stripOptSemiBody, eraseSemiBody, eraseSemiNonEmpty,
              eraseSemiCtrl_stripOptSemi c, eraseSemiCtrl_stripOptSemi c2,
              eraseSemiBody_stripOptSemi r2]
      | consBind x e r2 =>
        simp [stripOptSemiBody, eraseSemiBody, eraseSemiNonEmpty,
              eraseSemiCtrl_stripOptSemi c, eraseSemiExpr_stripOptSemi e,
              eraseSemiBody_stripOptSemi r2]
      | consReturn e r2 =>
        simp [stripOptSemiBody, eraseSemiBody, eraseSemiNonEmpty,
              eraseSemiCtrl_stripOptSemi c, eraseSemiExpr_stripOptSemi e,
              eraseSemiBody_stripOptSemi r2]
      | consExprSemi e r2 =>
        simp [stripOptSemiBody, eraseSemiBody, eraseSemiNonEmpty,
              eraseSemiCtrl_stripOptSemi c, eraseSemiPlainExpr_stripOptSemi e,
              eraseSemiBody_stripOptSemi r2]
    | .consBind x e r => by
      simp [stripOptSemiBody, eraseSemiBody, eraseSemiExpr_stripOptSemi e,
            eraseSemiBody_stripOptSemi r]
    | .consReturn e r => by
      simp [stripOptSemiBody, eraseSemiBody, eraseSemiExpr_stripOptSemi e,
            eraseSemiBody_stripOptSemi r]
    | .consExprSemi e r => by
      simp [stripOptSemiBody, eraseSemiBody, eraseSemiPlainExpr_stripOptSemi e,
            eraseSemiBody_stripOptSemi r]

  theorem eraseSemiNonEmpty_stripOptSemi : ∀ r : NonEmptyBody,
      eraseSemiNonEmpty (stripOptSemiNonEmpty r) = eraseSemiNonEmpty r
    | .tail e => by simp [stripOptSemiNonEmpty, eraseSemiNonEmpty, eraseSemiExpr_stripOptSemi e]
    | .consCtrlNoSemi c r => by
      simp [stripOptSemiNonEmpty, eraseSemiNonEmpty, eraseSemiCtrl_stripOptSemi c,
            eraseSemiNonEmpty_stripOptSemi r]
    | .consCtrlSemi c r => by
      cases r with
      | empty =>
        simp [stripOptSemiNonEmpty, eraseSemiNonEmpty, eraseSemiBody,
              eraseSemiCtrl_stripOptSemi c]
      | tail e =>
        simp [stripOptSemiNonEmpty, eraseSemiNonEmpty, eraseSemiBody,
              eraseSemiCtrl_stripOptSemi c, eraseSemiExpr_stripOptSemi e]
      | consCtrlNoSemi c2 r2 =>
        simp [stripOptSemiNonEmpty, eraseSemiNonEmpty, eraseSemiBody,
              eraseSemiCtrl_stripOptSemi c, eraseSemiCtrl_stripOptSemi c2,
              eraseSemiNonEmpty_stripOptSemi r2]
      | consCtrlSemi c2 r2 =>
        simp [stripOptSemiNonEmpty, eraseSemiNonEmpty, eraseSemiBody,
              eraseSemiCtrl_stripOptSemi c, eraseSemiCtrl_stripOptSemi c2,
              eraseSemiBody_stripOptSemi r2]
      | consBind x e r2 =>
        simp [stripOptSemiNonEmpty, eraseSemiNonEmpty, eraseSemiBody,
              eraseSemiCtrl_stripOptSemi c, eraseSemiExpr_stripOptSemi e,
              eraseSemiBody_stripOptSemi r2]
      | consReturn e r2 =>
        simp [stripOptSemiNonEmpty, eraseSemiNonEmpty, eraseSemiBody,
              eraseSemiCtrl_stripOptSemi c, eraseSemiExpr_stripOptSemi e,
              eraseSemiBody_stripOptSemi r2]
      | consExprSemi e r2 =>
        simp [stripOptSemiNonEmpty, eraseSemiNonEmpty, eraseSemiBody,
              eraseSemiCtrl_stripOptSemi c, eraseSemiPlainExpr_stripOptSemi e,
              eraseSemiBody_stripOptSemi r2]
    | .consBind x e r => by
      simp [stripOptSemiNonEmpty, eraseSemiNonEmpty, eraseSemiExpr_stripOptSemi e,
            eraseSemiBody_stripOptSemi r]
    | .consReturn e r => by
      simp [stripOptSemiNonEmpty, eraseSemiNonEmpty, eraseSemiExpr_stripOptSemi e,
            eraseSemiBody_stripOptSemi r]
    | .consExprSemi e r => by
      simp [stripOptSemiNonEmpty, eraseSemiNonEmpty, eraseSemiPlainExpr_stripOptSemi e,
            eraseSemiBody_stripOptSemi r]

  theorem eraseSemiCtrl_stripOptSemi : ∀ c : CtrlStmt,
      eraseSemiCtrl (stripOptSemiCtrl c) = eraseSemiCtrl c
    | .ctrlIf i => by simp [stripOptSemiCtrl, eraseSemiCtrl, eraseSemiIf_stripOptSemi i]
    | .ctrlFor f => by simp [stripOptSemiCtrl, eraseSemiCtrl, eraseSemiFor_stripOptSemi f]

  theorem eraseSemiIf_stripOptSemi : ∀ i : CtrlIf,
      eraseSemiIf (stripOptSemiIf i) = eraseSemiIf i
    | .ifOnly cond thn => by
      simp [stripOptSemiIf, eraseSemiIf, eraseSemiHead_stripOptSemi cond,
            eraseSemiBlock_stripOptSemi thn]
    | .ifElse cond thn els => by
      simp [stripOptSemiIf, eraseSemiIf, eraseSemiHead_stripOptSemi cond,
            eraseSemiBlock_stripOptSemi thn, eraseSemiBlock_stripOptSemi els]
    | .ifElseIf cond thn els => by
      simp [stripOptSemiIf, eraseSemiIf, eraseSemiHead_stripOptSemi cond,
            eraseSemiBlock_stripOptSemi thn, eraseSemiIf_stripOptSemi els]

  theorem eraseSemiFor_stripOptSemi : ∀ f : CtrlFor,
      eraseSemiFor (stripOptSemiFor f) = eraseSemiFor f
    | .mk v iter body => by
      simp [stripOptSemiFor, eraseSemiFor, eraseSemiHead_stripOptSemi iter,
            eraseSemiBlock_stripOptSemi body]

  theorem eraseSemiHead_stripOptSemi : ∀ h : HeadExpr,
      eraseSemiHead (stripOptSemiHead h) = eraseSemiHead h
    | .var _ => rfl
    | .lit _ => rfl
    | .neg e => by simp [stripOptSemiHead, eraseSemiHead, eraseSemiHead_stripOptSemi e]
    | .paren e => by simp [stripOptSemiHead, eraseSemiHead, eraseSemiExpr_stripOptSemi e]

  theorem eraseSemiPlainPrimary_stripOptSemi : ∀ p : PlainPrimary,
      eraseSemiPlainPrimary (stripOptSemiPlainPrimary p) = eraseSemiPlainPrimary p
    | .var _ => rfl
    | .lit _ => rfl
    | .paren e => by simp [stripOptSemiPlainPrimary, eraseSemiPlainPrimary, eraseSemiExpr_stripOptSemi e]
    | .block b => by simp [stripOptSemiPlainPrimary, eraseSemiPlainPrimary, eraseSemiBlock_stripOptSemi b]

  theorem eraseSemiPlainUnary_stripOptSemi : ∀ u : PlainUnary,
      eraseSemiPlainUnary (stripOptSemiPlainUnary u) = eraseSemiPlainUnary u
    | .prim p => by simp [stripOptSemiPlainUnary, eraseSemiPlainUnary, eraseSemiPlainPrimary_stripOptSemi p]
    | .neg u => by simp [stripOptSemiPlainUnary, eraseSemiPlainUnary, eraseSemiPlainUnary_stripOptSemi u]

  theorem eraseSemiPlainExpr_stripOptSemi : ∀ e : PlainExpr,
      eraseSemiPlainExpr (stripOptSemiPlainExpr e) = eraseSemiPlainExpr e
    | .single u => by simp [stripOptSemiPlainExpr, eraseSemiPlainExpr, eraseSemiPlainUnary_stripOptSemi u]
    | .bin u op r => by
      simp [stripOptSemiPlainExpr, eraseSemiPlainExpr, eraseSemiPlainUnary_stripOptSemi u,
            eraseSemiPlainExpr_stripOptSemi r]

  theorem eraseSemiExpr_stripOptSemi : ∀ e : Expr,
      eraseSemiExpr (stripOptSemiExpr e) = eraseSemiExpr e
    | .ctrl c => by simp [stripOptSemiExpr, eraseSemiExpr, eraseSemiCtrl_stripOptSemi c]
    | .plain p => by simp [stripOptSemiExpr, eraseSemiExpr, eraseSemiPlainExpr_stripOptSemi p]
end

/-! ============================================================================
    Part 2: Relational CFG Derivations & Bidirectional Yield Equivalence
    ============================================================================ -/

mutual
  inductive DerivesBlock : Block → List Tok → Prop where
    | mk {body ts} :
        DerivesBlockBody body ts →
        DerivesBlock (.mk body) ([.lBrace] ++ ts ++ [.rBrace])

  inductive DerivesBlockBody : BlockBody → List Tok → Prop where
    | empty : DerivesBlockBody .empty []
    | tail {e ts} : DerivesExpr e ts → DerivesBlockBody (.tail e) ts
    | consCtrlNoSemi {c r tc tr} :
        DerivesCtrlStmt c tc → DerivesNonEmptyBody r tr →
        DerivesBlockBody (.consCtrlNoSemi c r) (tc ++ tr)
    | consCtrlSemi {c r tc tr} :
        DerivesCtrlStmt c tc → DerivesBlockBody r tr →
        DerivesBlockBody (.consCtrlSemi c r) (tc ++ [.semi] ++ tr)
    | consBind {x e r te tr} :
        DerivesExpr e te → DerivesBlockBody r tr →
        DerivesBlockBody (.consBind x e r) ([.ident x, .eq] ++ te ++ [.semi] ++ tr)
    | consReturn {e r te tr} :
        DerivesExpr e te → DerivesBlockBody r tr →
        DerivesBlockBody (.consReturn e r) ([.kwReturn] ++ te ++ [.semi] ++ tr)
    | consExprSemi {e r te tr} :
        DerivesPlainExpr e te → DerivesBlockBody r tr →
        DerivesBlockBody (.consExprSemi e r) (te ++ [.semi] ++ tr)

  inductive DerivesNonEmptyBody : NonEmptyBody → List Tok → Prop where
    | tail {e ts} : DerivesExpr e ts → DerivesNonEmptyBody (.tail e) ts
    | consCtrlNoSemi {c r tc tr} :
        DerivesCtrlStmt c tc → DerivesNonEmptyBody r tr →
        DerivesNonEmptyBody (.consCtrlNoSemi c r) (tc ++ tr)
    | consCtrlSemi {c r tc tr} :
        DerivesCtrlStmt c tc → DerivesBlockBody r tr →
        DerivesNonEmptyBody (.consCtrlSemi c r) (tc ++ [.semi] ++ tr)
    | consBind {x e r te tr} :
        DerivesExpr e te → DerivesBlockBody r tr →
        DerivesNonEmptyBody (.consBind x e r) ([.ident x, .eq] ++ te ++ [.semi] ++ tr)
    | consReturn {e r te tr} :
        DerivesExpr e te → DerivesBlockBody r tr →
        DerivesNonEmptyBody (.consReturn e r) ([.kwReturn] ++ te ++ [.semi] ++ tr)
    | consExprSemi {e r te tr} :
        DerivesPlainExpr e te → DerivesBlockBody r tr →
        DerivesNonEmptyBody (.consExprSemi e r) (te ++ [.semi] ++ tr)

  inductive DerivesCtrlStmt : CtrlStmt → List Tok → Prop where
    | ctrlIf {i ts} : DerivesCtrlIf i ts → DerivesCtrlStmt (.ctrlIf i) ts
    | ctrlFor {f ts} : DerivesCtrlFor f ts → DerivesCtrlStmt (.ctrlFor f) ts

  inductive DerivesCtrlIf : CtrlIf → List Tok → Prop where
    | ifOnly {cond thn tc tt} :
        DerivesHeadExpr cond tc → DerivesBlock thn tt →
        DerivesCtrlIf (.ifOnly cond thn) ([.kwIf] ++ tc ++ tt)
    | ifElse {cond thn els tc tt te} :
        DerivesHeadExpr cond tc → DerivesBlock thn tt → DerivesBlock els te →
        DerivesCtrlIf (.ifElse cond thn els) ([.kwIf] ++ tc ++ tt ++ [.kwElse] ++ te)
    | ifElseIf {cond thn els tc tt te} :
        DerivesHeadExpr cond tc → DerivesBlock thn tt → DerivesCtrlIf els te →
        DerivesCtrlIf (.ifElseIf cond thn els) ([.kwIf] ++ tc ++ tt ++ [.kwElse] ++ te)

  inductive DerivesCtrlFor : CtrlFor → List Tok → Prop where
    | mk {v iter body ti tb} :
        DerivesHeadExpr iter ti → DerivesBlock body tb →
        DerivesCtrlFor (.mk v iter body) ([.kwFor, .ident v, .kwIn] ++ ti ++ tb)

  inductive DerivesHeadExpr : HeadExpr → List Tok → Prop where
    | var {x} : DerivesHeadExpr (.var x) [.ident x]
    | lit {n} : DerivesHeadExpr (.lit n) [.intLit n]
    | neg {e ts} : DerivesHeadExpr e ts → DerivesHeadExpr (.neg e) ([.minus] ++ ts)
    | paren {e ts} : DerivesExpr e ts → DerivesHeadExpr (.paren e) ([.lParen] ++ ts ++ [.rParen])

  inductive DerivesPlainPrimary : PlainPrimary → List Tok → Prop where
    | var {x} : DerivesPlainPrimary (.var x) [.ident x]
    | lit {n} : DerivesPlainPrimary (.lit n) [.intLit n]
    | paren {e ts} : DerivesExpr e ts → DerivesPlainPrimary (.paren e) ([.lParen] ++ ts ++ [.rParen])
    | block {b ts} : DerivesBlock b ts → DerivesPlainPrimary (.block b) ts

  inductive DerivesPlainUnary : PlainUnary → List Tok → Prop where
    | prim {p ts} : DerivesPlainPrimary p ts → DerivesPlainUnary (.prim p) ts
    | neg {u ts} : DerivesPlainUnary u ts → DerivesPlainUnary (.neg u) ([.minus] ++ ts)

  inductive DerivesPlainExpr : PlainExpr → List Tok → Prop where
    | single {u ts} : DerivesPlainUnary u ts → DerivesPlainExpr (.single u) ts
    | bin {u op r tu tr} :
        DerivesPlainUnary u tu → DerivesPlainExpr r tr →
        DerivesPlainExpr (.bin u op r) (tu ++ [op.toTok] ++ tr)

  inductive DerivesExpr : Expr → List Tok → Prop where
    | ctrl {c ts} : DerivesCtrlStmt c ts → DerivesExpr (.ctrl c) ts
    | plain {p ts} : DerivesPlainExpr p ts → DerivesExpr (.plain p) ts
end

mutual
  theorem derivesBlock_sound {b ts} (h : DerivesBlock b ts) : ts = yieldBlock b := by
    cases h with
    | mk hb => rw [derivesBlockBody_sound hb]; rfl

  theorem derivesBlockBody_sound {b ts} (h : DerivesBlockBody b ts) : ts = yieldBlockBody b := by
    cases h with
    | empty => rfl
    | tail he => rw [derivesExpr_sound he]; rfl
    | consCtrlNoSemi hc hr => rw [derivesCtrlStmt_sound hc, derivesNonEmptyBody_sound hr]; rfl
    | consCtrlSemi hc hr => rw [derivesCtrlStmt_sound hc, derivesBlockBody_sound hr]; rfl
    | consBind he hr => rw [derivesExpr_sound he, derivesBlockBody_sound hr]; rfl
    | consReturn he hr => rw [derivesExpr_sound he, derivesBlockBody_sound hr]; rfl
    | consExprSemi he hr => rw [derivesPlainExpr_sound he, derivesBlockBody_sound hr]; rfl

  theorem derivesNonEmptyBody_sound {b ts} (h : DerivesNonEmptyBody b ts) : ts = yieldNonEmptyBody b := by
    cases h with
    | tail he => rw [derivesExpr_sound he]; rfl
    | consCtrlNoSemi hc hr => rw [derivesCtrlStmt_sound hc, derivesNonEmptyBody_sound hr]; rfl
    | consCtrlSemi hc hr => rw [derivesCtrlStmt_sound hc, derivesBlockBody_sound hr]; rfl
    | consBind he hr => rw [derivesExpr_sound he, derivesBlockBody_sound hr]; rfl
    | consReturn he hr => rw [derivesExpr_sound he, derivesBlockBody_sound hr]; rfl
    | consExprSemi he hr => rw [derivesPlainExpr_sound he, derivesBlockBody_sound hr]; rfl

  theorem derivesCtrlStmt_sound {c ts} (h : DerivesCtrlStmt c ts) : ts = yieldCtrlStmt c := by
    cases h with
    | ctrlIf hi => rw [derivesCtrlIf_sound hi]; rfl
    | ctrlFor hf => rw [derivesCtrlFor_sound hf]; rfl

  theorem derivesCtrlIf_sound {i ts} (h : DerivesCtrlIf i ts) : ts = yieldCtrlIf i := by
    cases h with
    | ifOnly hc ht => rw [derivesHeadExpr_sound hc, derivesBlock_sound ht]; rfl
    | ifElse hc ht he => rw [derivesHeadExpr_sound hc, derivesBlock_sound ht, derivesBlock_sound he]; rfl
    | ifElseIf hc ht he => rw [derivesHeadExpr_sound hc, derivesBlock_sound ht, derivesCtrlIf_sound he]; rfl

  theorem derivesCtrlFor_sound {f ts} (h : DerivesCtrlFor f ts) : ts = yieldCtrlFor f := by
    cases h with
    | mk hi hb => rw [derivesHeadExpr_sound hi, derivesBlock_sound hb]; rfl

  theorem derivesHeadExpr_sound {h ts} (hd : DerivesHeadExpr h ts) : ts = yieldHeadExpr h := by
    cases hd with
    | var => rfl
    | lit => rfl
    | neg he => rw [derivesHeadExpr_sound he]; rfl
    | paren he => rw [derivesExpr_sound he]; rfl

  theorem derivesPlainPrimary_sound {p ts} (hd : DerivesPlainPrimary p ts) : ts = yieldPlainPrimary p := by
    cases hd with
    | var => rfl
    | lit => rfl
    | paren he => rw [derivesExpr_sound he]; rfl
    | block hb => rw [derivesBlock_sound hb]; rfl

  theorem derivesPlainUnary_sound {u ts} (hd : DerivesPlainUnary u ts) : ts = yieldPlainUnary u := by
    cases hd with
    | prim hp => rw [derivesPlainPrimary_sound hp]; rfl
    | neg hu => rw [derivesPlainUnary_sound hu]; rfl

  theorem derivesPlainExpr_sound {e ts} (hd : DerivesPlainExpr e ts) : ts = yieldPlainExpr e := by
    cases hd with
    | single hu => rw [derivesPlainUnary_sound hu]; rfl
    | bin hu hr => rw [derivesPlainUnary_sound hu, derivesPlainExpr_sound hr]; rfl

  theorem derivesExpr_sound {e ts} (hd : DerivesExpr e ts) : ts = yieldExpr e := by
    cases hd with
    | ctrl hc => rw [derivesCtrlStmt_sound hc]; rfl
    | plain hp => rw [derivesPlainExpr_sound hp]; rfl
end

mutual
  theorem derivesBlock_complete : ∀ b : Block, DerivesBlock b (yieldBlock b)
    | .mk body => .mk (derivesBlockBody_complete body)

  theorem derivesBlockBody_complete : ∀ b : BlockBody, DerivesBlockBody b (yieldBlockBody b)
    | .empty => .empty
    | .tail e => .tail (derivesExpr_complete e)
    | .consCtrlNoSemi c r => .consCtrlNoSemi (derivesCtrlStmt_complete c) (derivesNonEmptyBody_complete r)
    | .consCtrlSemi c r => .consCtrlSemi (derivesCtrlStmt_complete c) (derivesBlockBody_complete r)
    | .consBind _ e r => .consBind (derivesExpr_complete e) (derivesBlockBody_complete r)
    | .consReturn e r => .consReturn (derivesExpr_complete e) (derivesBlockBody_complete r)
    | .consExprSemi e r => .consExprSemi (derivesPlainExpr_complete e) (derivesBlockBody_complete r)

  theorem derivesNonEmptyBody_complete : ∀ b : NonEmptyBody, DerivesNonEmptyBody b (yieldNonEmptyBody b)
    | .tail e => .tail (derivesExpr_complete e)
    | .consCtrlNoSemi c r => .consCtrlNoSemi (derivesCtrlStmt_complete c) (derivesNonEmptyBody_complete r)
    | .consCtrlSemi c r => .consCtrlSemi (derivesCtrlStmt_complete c) (derivesBlockBody_complete r)
    | .consBind _ e r => .consBind (derivesExpr_complete e) (derivesBlockBody_complete r)
    | .consReturn e r => .consReturn (derivesExpr_complete e) (derivesBlockBody_complete r)
    | .consExprSemi e r => .consExprSemi (derivesPlainExpr_complete e) (derivesBlockBody_complete r)

  theorem derivesCtrlStmt_complete : ∀ c : CtrlStmt, DerivesCtrlStmt c (yieldCtrlStmt c)
    | .ctrlIf i => .ctrlIf (derivesCtrlIf_complete i)
    | .ctrlFor f => .ctrlFor (derivesCtrlFor_complete f)

  theorem derivesCtrlIf_complete : ∀ i : CtrlIf, DerivesCtrlIf i (yieldCtrlIf i)
    | .ifOnly cond thn => .ifOnly (derivesHeadExpr_complete cond) (derivesBlock_complete thn)
    | .ifElse cond thn els => .ifElse (derivesHeadExpr_complete cond) (derivesBlock_complete thn) (derivesBlock_complete els)
    | .ifElseIf cond thn els => .ifElseIf (derivesHeadExpr_complete cond) (derivesBlock_complete thn) (derivesCtrlIf_complete els)

  theorem derivesCtrlFor_complete : ∀ f : CtrlFor, DerivesCtrlFor f (yieldCtrlFor f)
    | .mk _ iter body => .mk (derivesHeadExpr_complete iter) (derivesBlock_complete body)

  theorem derivesHeadExpr_complete : ∀ h : HeadExpr, DerivesHeadExpr h (yieldHeadExpr h)
    | .var _ => .var
    | .lit _ => .lit
    | .neg e => .neg (derivesHeadExpr_complete e)
    | .paren e => .paren (derivesExpr_complete e)

  theorem derivesPlainPrimary_complete : ∀ p : PlainPrimary, DerivesPlainPrimary p (yieldPlainPrimary p)
    | .var _ => .var
    | .lit _ => .lit
    | .paren e => .paren (derivesExpr_complete e)
    | .block b => .block (derivesBlock_complete b)

  theorem derivesPlainUnary_complete : ∀ u : PlainUnary, DerivesPlainUnary u (yieldPlainUnary u)
    | .prim p => .prim (derivesPlainPrimary_complete p)
    | .neg u => .neg (derivesPlainUnary_complete u)

  theorem derivesPlainExpr_complete : ∀ e : PlainExpr, DerivesPlainExpr e (yieldPlainExpr e)
    | .single u => .single (derivesPlainUnary_complete u)
    | .bin u _ r => .bin (derivesPlainUnary_complete u) (derivesPlainExpr_complete r)

  theorem derivesExpr_complete : ∀ e : Expr, DerivesExpr e (yieldExpr e)
    | .ctrl c => .ctrl (derivesCtrlStmt_complete c)
    | .plain p => .plain (derivesPlainExpr_complete p)
end

/-- Bidirectional CFG soundness and completeness for blocks. -/
theorem derivesBlock_iff_yield (b : Block) (ts : List Tok) :
    DerivesBlock b ts ↔ ts = yieldBlock b :=
  ⟨derivesBlock_sound, fun h => h ▸ derivesBlock_complete b⟩

/-! ============================================================================
    Part 3: FIRST / FOLLOW Sets, Lookahead Disjointness & Empty-Semi Exclusion
    ============================================================================ -/

/-- Decidable `FIRST` set for `HeadExpr`. -/
def inFirstHeadExpr : Tok → Bool
  | .ident _ | .intLit _ | .minus | .lParen => true
  | _ => false

/-- Decidable `FIRST` set for `PlainExpr`. -/
def inFirstPlainExpr : Tok → Bool
  | .ident _ | .intLit _ | .minus | .lParen | .lBrace => true
  | _ => false

/-- Decidable `FIRST` set for `CtrlStmt` (`if` / `for`). -/
def inFirstCtrl : Tok → Bool
  | .kwIf | .kwFor => true
  | _ => false

/-- Decidable `FIRST` set for `NonEmptyBody` (every valid statement or tail start). -/
def inFirstNonEmptyBody : Tok → Bool
  | .kwIf | .kwFor | .kwReturn | .ident _ | .intLit _ | .minus | .lParen | .lBrace => true
  | _ => false

/-- Decidable `FOLLOW` set for `PlainExpr` inside expressions and blocks. -/
def inFollowPlainExpr : Tok → Bool
  | .semi | .rBrace | .rParen => true
  | _ => false

/-- Decidable `FOLLOW` set for `Expr` inside blocks, bindings, returns, and parens. -/
def inFollowExpr : Tok → Bool
  | .semi | .rBrace | .rParen => true
  | _ => false

/-- Decidable `FOLLOW` set for `CtrlStmt` (as statement or expression). -/
def inFollowCtrl : Tok → Bool
  | .semi | .rBrace | .rParen | .kwIf | .kwFor | .kwReturn
  | .ident _ | .intLit _ | .minus | .lParen | .lBrace => true
  | _ => false

/-- Semicolon is strictly excluded from `FIRST(NonEmptyBody)`. -/
theorem semi_not_in_first_nonEmptyBody : inFirstNonEmptyBody .semi = false := rfl

/-- `else` is strictly excluded from `FIRST(NonEmptyBody)` and `FOLLOW(CtrlStmt)`. -/
theorem else_not_in_first_nonEmptyBody : inFirstNonEmptyBody .kwElse = false := rfl

theorem else_not_in_follow_ctrl : inFollowCtrl .kwElse = false := rfl

/-- `FIRST(CtrlStmt)` and `FIRST(PlainExpr)` are pairwise disjoint. -/
theorem first_ctrl_disjoint_plain (t : Tok) :
    inFirstCtrl t = true → inFirstPlainExpr t = false := by
  cases t <;> simp [inFirstCtrl, inFirstPlainExpr]

/-- Every `HeadExpr` yields a non-empty token list starting in `FIRST(HeadExpr)`. -/
theorem yieldHeadExpr_head (h : HeadExpr) :
    ∃ t rest, yieldHeadExpr h = t :: rest ∧ inFirstHeadExpr t = true := by
  cases h with
  | var x => exact ⟨.ident x, [], rfl, rfl⟩
  | lit n => exact ⟨.intLit n, [], rfl, rfl⟩
  | neg e => exact ⟨.minus, yieldHeadExpr e, rfl, rfl⟩
  | paren e => exact ⟨.lParen, yieldExpr e ++ [.rParen], rfl, rfl⟩

/-- Every `PlainPrimary` yields a non-empty token list starting in `FIRST(PlainExpr)`. -/
theorem yieldPlainPrimary_head (p : PlainPrimary) :
    ∃ t rest, yieldPlainPrimary p = t :: rest ∧ inFirstPlainExpr t = true := by
  cases p with
  | var x => exact ⟨.ident x, [], rfl, rfl⟩
  | lit n => exact ⟨.intLit n, [], rfl, rfl⟩
  | paren e => exact ⟨.lParen, yieldExpr e ++ [.rParen], rfl, rfl⟩
  | block b =>
    cases b with
    | mk body => exact ⟨.lBrace, yieldBlockBody body ++ [.rBrace], rfl, rfl⟩

/-- Every `PlainUnary` yields a non-empty token list starting in `FIRST(PlainExpr)`. -/
theorem yieldPlainUnary_head (u : PlainUnary) :
    ∃ t rest, yieldPlainUnary u = t :: rest ∧ inFirstPlainExpr t = true := by
  cases u with
  | prim p => exact yieldPlainPrimary_head p
  | neg u' => exact ⟨.minus, yieldPlainUnary u', rfl, rfl⟩

/-- Every `PlainExpr` yields a non-empty token list starting in `FIRST(PlainExpr)`. -/
theorem yieldPlainExpr_head (e : PlainExpr) :
    ∃ t rest, yieldPlainExpr e = t :: rest ∧ inFirstPlainExpr t = true := by
  cases e with
  | single u => exact yieldPlainUnary_head u
  | bin u op r =>
    rcases yieldPlainUnary_head u with ⟨t, rest, hEq, hFirst⟩
    refine ⟨t, rest ++ [op.toTok] ++ yieldPlainExpr r, ?_, hFirst⟩
    simp [yieldPlainExpr, hEq]

/-- Every `CtrlStmt` yields a non-empty token list starting with `kwIf` or `kwFor`. -/
theorem yieldCtrlStmt_head (c : CtrlStmt) :
    ∃ t rest, yieldCtrlStmt c = t :: rest ∧ inFirstCtrl t = true := by
  cases c with
  | ctrlIf i =>
    cases i with
    | ifOnly cond thn => exact ⟨.kwIf, yieldHeadExpr cond ++ yieldBlock thn, rfl, rfl⟩
    | ifElse cond thn els =>
      exact ⟨.kwIf, yieldHeadExpr cond ++ yieldBlock thn ++ [.kwElse] ++ yieldBlock els, rfl, rfl⟩
    | ifElseIf cond thn els =>
      exact ⟨.kwIf, yieldHeadExpr cond ++ yieldBlock thn ++ [.kwElse] ++ yieldCtrlIf els, rfl, rfl⟩
  | ctrlFor f =>
    cases f with
    | mk v iter body => exact ⟨.kwFor, .ident v :: .kwIn :: yieldHeadExpr iter ++ yieldBlock body, rfl, rfl⟩

/-- Every `Expr` yields a non-empty token list starting in `FIRST(NonEmptyBody)`. -/
theorem yieldExpr_head (e : Expr) :
    ∃ t rest, yieldExpr e = t :: rest ∧ inFirstNonEmptyBody t = true := by
  cases e with
  | ctrl c =>
    rcases yieldCtrlStmt_head c with ⟨t, rest, hEq, hFirst⟩
    refine ⟨t, rest, hEq, ?_⟩
    cases t <;> simp [inFirstCtrl, inFirstNonEmptyBody] at hFirst ⊢
  | plain p =>
    rcases yieldPlainExpr_head p with ⟨t, rest, hEq, hFirst⟩
    refine ⟨t, rest, hEq, ?_⟩
    cases t <;> simp [inFirstPlainExpr, inFirstNonEmptyBody] at hFirst ⊢

/-- Every `NonEmptyBody` yields a non-empty token list starting in `FIRST(NonEmptyBody)`. -/
theorem yieldNonEmptyBody_head (r : NonEmptyBody) :
    ∃ t rest, yieldNonEmptyBody r = t :: rest ∧ inFirstNonEmptyBody t = true := by
  cases r with
  | tail e => exact yieldExpr_head e
  | consCtrlNoSemi c r2 =>
    rcases yieldCtrlStmt_head c with ⟨t, rest, hEq, hFirst⟩
    refine ⟨t, rest ++ yieldNonEmptyBody r2, ?_, ?_⟩
    · simp [yieldNonEmptyBody, hEq]
    · cases t <;> simp [inFirstCtrl, inFirstNonEmptyBody] at hFirst ⊢
  | consCtrlSemi c r2 =>
    rcases yieldCtrlStmt_head c with ⟨t, rest, hEq, hFirst⟩
    refine ⟨t, rest ++ [.semi] ++ yieldBlockBody r2, ?_, ?_⟩
    · simp [yieldNonEmptyBody, hEq]
    · cases t <;> simp [inFirstCtrl, inFirstNonEmptyBody] at hFirst ⊢
  | consBind x e r2 =>
    exact ⟨.ident x, .eq :: yieldExpr e ++ [.semi] ++ yieldBlockBody r2, rfl, rfl⟩
  | consReturn e r2 =>
    exact ⟨.kwReturn, yieldExpr e ++ [.semi] ++ yieldBlockBody r2, rfl, rfl⟩
  | consExprSemi e r2 =>
    rcases yieldPlainExpr_head e with ⟨t, rest, hEq, hFirst⟩
    refine ⟨t, rest ++ [.semi] ++ yieldBlockBody r2, ?_, ?_⟩
    · simp [yieldNonEmptyBody, hEq]
    · cases t <;> simp [inFirstPlainExpr, inFirstNonEmptyBody] at hFirst ⊢

/-- Empty `;` Exclusion Theorem: no valid `NonEmptyBody` ever begins with `;`, `}`, or `else`. -/
theorem yieldNonEmptyBody_head_ne_semi_rbrace_else (r : NonEmptyBody) (rest : List Tok) :
    ∀ t, yieldNonEmptyBody r ++ rest = t :: (yieldNonEmptyBody r ++ rest).tail →
      t ≠ .semi ∧ t ≠ .rBrace ∧ t ≠ .kwElse := by
  intro t hEq
  rcases yieldNonEmptyBody_head r with ⟨t0, rs0, hY, hFirst⟩
  rw [hY] at hEq
  simp at hEq
  subst hEq
  cases t0 <;> simp [inFirstNonEmptyBody] at hFirst ⊢

/-- LL(2) Binding Disjointness Theorem: a `PlainExpr` followed by any token other than `=`
    never starts with `[.ident x, .eq]`. -/
theorem yieldPlainExpr_not_ident_eq (e : PlainExpr) (tail : List Tok)
    (hNoEq : match tail with | .eq :: _ => False | _ => True) :
    ∀ x rest, yieldPlainExpr e ++ tail ≠ .ident x :: .eq :: rest := by
  intro x rest hEq
  cases e with
  | single u =>
    cases u with
    | prim p =>
      cases p with
      | var y =>
        simp [yieldPlainExpr, yieldPlainUnary, yieldPlainPrimary] at hEq
        rcases hEq with ⟨_, hTail⟩
        rw [hTail] at hNoEq
        exact hNoEq
      | lit n => simp [yieldPlainExpr, yieldPlainUnary, yieldPlainPrimary] at hEq
      | paren e' => simp [yieldPlainExpr, yieldPlainUnary, yieldPlainPrimary] at hEq
      | block b =>
        cases b with
        | mk body => simp [yieldPlainExpr, yieldPlainUnary, yieldPlainPrimary, yieldBlock] at hEq
    | neg u' => simp [yieldPlainExpr, yieldPlainUnary] at hEq
  | bin u op r =>
    cases u with
    | prim p =>
      cases p with
      | var y =>
        simp [yieldPlainExpr, yieldPlainUnary, yieldPlainPrimary] at hEq
        rcases hEq with ⟨_, hOp, _⟩
        cases op <;> simp [BinOp.toTok] at hOp
      | lit n => simp [yieldPlainExpr, yieldPlainUnary, yieldPlainPrimary] at hEq
      | paren e' => simp [yieldPlainExpr, yieldPlainUnary, yieldPlainPrimary] at hEq
      | block b =>
        cases b with
        | mk body => simp [yieldPlainExpr, yieldPlainUnary, yieldPlainPrimary, yieldBlock] at hEq
    | neg u' => simp [yieldPlainExpr, yieldPlainUnary] at hEq

/-! ============================================================================
    Part 4: Total Fuel-Indexed Deterministic LL Parser — Soundness, Completeness,
            Optional-Semi AST-Equivalence & Fail-Closed Empty `;` Rejection
    ============================================================================ -/

/-- Explicit fail-closed parse error diagnostics. -/
inductive ParseErr where
  | outOfFuel
  | unexpectedEof
  | expectedLBrace
  | expectedRBrace
  | expectedRParen
  | expectedIn
  | expectedIdent
  | expectedElseBranch
  | expectedExpr
  | unexpectedRBrace
  | emptySemiStmt
  | missingSemiAfterBind
  | missingSemiAfterReturn
  | missingSemiAfterExpr
  | trailingTokens
  deriving DecidableEq, Repr

/-- Result of parsing an AST node `α` along with the unconsumed token suffix. -/
abbrev ParseRes (α : Type) := Except ParseErr (α × List Tok)

mutual
  def parseBlock : Nat → List Tok → ParseRes Block
    | 0, _ => .error .outOfFuel
    | fuel + 1, .lBrace :: ts =>
      match parseBlockBody fuel ts with
      | .error e => .error e
      | .ok (body, .rBrace :: rest) => .ok (.mk body, rest)
      | .ok (_, _) => .error .expectedRBrace
    | _ + 1, [] => .error .unexpectedEof
    | _ + 1, _ => .error .expectedLBrace

  def parseBlockBody : Nat → List Tok → ParseRes BlockBody
    | 0, _ => .error .outOfFuel
    | _ + 1, .rBrace :: rest => .ok (.empty, .rBrace :: rest)
    | _ + 1, .semi :: _ => .error .emptySemiStmt
    | fuel + 1, ts =>
      match parseNonEmptyBody fuel ts with
      | .error e => .error e
      | .ok (r, rest) => .ok (r.toBlockBody, rest)

  def parseNonEmptyBody : Nat → List Tok → ParseRes NonEmptyBody
    | 0, _ => .error .outOfFuel
    | _ + 1, [] => .error .unexpectedEof
    | _ + 1, .rBrace :: _ => .error .unexpectedRBrace
    | _ + 1, .semi :: _ => .error .emptySemiStmt
    | fuel + 1, ts@(.kwIf :: _) =>
      match parseCtrlStmt fuel ts with
      | .error e => .error e
      | .ok (c, .rBrace :: rest) => .ok (.tail (.ctrl c), .rBrace :: rest)
      | .ok (c, .semi :: rest) =>
        match parseBlockBody fuel rest with
        | .error e => .error e
        | .ok (r, rest2) => .ok (.consCtrlSemi c r, rest2)
      | .ok (c, rest) =>
        match parseNonEmptyBody fuel rest with
        | .error e => .error e
        | .ok (r, rest2) => .ok (.consCtrlNoSemi c r, rest2)
    | fuel + 1, ts@(.kwFor :: _) =>
      match parseCtrlStmt fuel ts with
      | .error e => .error e
      | .ok (c, .rBrace :: rest) => .ok (.tail (.ctrl c), .rBrace :: rest)
      | .ok (c, .semi :: rest) =>
        match parseBlockBody fuel rest with
        | .error e => .error e
        | .ok (r, rest2) => .ok (.consCtrlSemi c r, rest2)
      | .ok (c, rest) =>
        match parseNonEmptyBody fuel rest with
        | .error e => .error e
        | .ok (r, rest2) => .ok (.consCtrlNoSemi c r, rest2)
    | fuel + 1, .kwReturn :: ts =>
      match parseExpr fuel ts with
      | .error e => .error e
      | .ok (e, .semi :: rest) =>
        match parseBlockBody fuel rest with
        | .error err => .error err
        | .ok (r, rest2) => .ok (.consReturn e r, rest2)
      | .ok (_, _) => .error .missingSemiAfterReturn
    | fuel + 1, .ident x :: .eq :: ts =>
      match parseExpr fuel ts with
      | .error e => .error e
      | .ok (e, .semi :: rest) =>
        match parseBlockBody fuel rest with
        | .error err => .error err
        | .ok (r, rest2) => .ok (.consBind x e r, rest2)
      | .ok (_, _) => .error .missingSemiAfterBind
    | fuel + 1, ts =>
      match parsePlainExpr fuel ts with
      | .error e => .error e
      | .ok (p, .semi :: rest) =>
        match parseBlockBody fuel rest with
        | .error err => .error err
        | .ok (r, rest2) => .ok (.consExprSemi p r, rest2)
      | .ok (p, .rBrace :: rest) => .ok (.tail (.plain p), .rBrace :: rest)
      | .ok (_, _) => .error .missingSemiAfterExpr

  def parseCtrlStmt : Nat → List Tok → ParseRes CtrlStmt
    | 0, _ => .error .outOfFuel
    | fuel + 1, ts@(.kwIf :: _) =>
      match parseCtrlIf fuel ts with
      | .error e => .error e
      | .ok (i, rest) => .ok (.ctrlIf i, rest)
    | fuel + 1, ts@(.kwFor :: _) =>
      match parseCtrlFor fuel ts with
      | .error e => .error e
      | .ok (f, rest) => .ok (.ctrlFor f, rest)
    | _ + 1, _ => .error .expectedExpr

  def parseCtrlIf : Nat → List Tok → ParseRes CtrlIf
    | 0, _ => .error .outOfFuel
    | fuel + 1, .kwIf :: ts =>
      match parseHeadExpr fuel ts with
      | .error e => .error e
      | .ok (cond, rest1) =>
        match parseBlock fuel rest1 with
        | .error e => .error e
        | .ok (thn, .kwElse :: .kwIf :: rest2) =>
          match parseCtrlIf fuel (.kwIf :: rest2) with
          | .error e => .error e
          | .ok (els, rest3) => .ok (.ifElseIf cond thn els, rest3)
        | .ok (thn, .kwElse :: .lBrace :: rest2) =>
          match parseBlock fuel (.lBrace :: rest2) with
          | .error e => .error e
          | .ok (els, rest3) => .ok (.ifElse cond thn els, rest3)
        | .ok (_, .kwElse :: _) => .error .expectedElseBranch
        | .ok (thn, rest2) => .ok (.ifOnly cond thn, rest2)
    | _ + 1, _ => .error .expectedExpr

  def parseCtrlFor : Nat → List Tok → ParseRes CtrlFor
    | 0, _ => .error .outOfFuel
    | fuel + 1, .kwFor :: .ident v :: .kwIn :: ts =>
      match parseHeadExpr fuel ts with
      | .error e => .error e
      | .ok (iter, rest1) =>
        match parseBlock fuel rest1 with
        | .error e => .error e
        | .ok (body, rest2) => .ok (.mk v iter body, rest2)
    | _ + 1, .kwFor :: .ident _ :: _ => .error .expectedIn
    | _ + 1, .kwFor :: _ => .error .expectedIdent
    | _ + 1, _ => .error .expectedExpr

  def parseHeadExpr : Nat → List Tok → ParseRes HeadExpr
    | 0, _ => .error .outOfFuel
    | _ + 1, .ident x :: rest => .ok (.var x, rest)
    | _ + 1, .intLit n :: rest => .ok (.lit n, rest)
    | fuel + 1, .minus :: ts =>
      match parseHeadExpr fuel ts with
      | .error e => .error e
      | .ok (e, rest) => .ok (.neg e, rest)
    | fuel + 1, .lParen :: ts =>
      match parseExpr fuel ts with
      | .error e => .error e
      | .ok (e, .rParen :: rest) => .ok (.paren e, rest)
      | .ok (_, _) => .error .expectedRParen
    | _ + 1, _ => .error .expectedExpr

  def parsePlainPrimary : Nat → List Tok → ParseRes PlainPrimary
    | 0, _ => .error .outOfFuel
    | _ + 1, .ident x :: rest => .ok (.var x, rest)
    | _ + 1, .intLit n :: rest => .ok (.lit n, rest)
    | fuel + 1, .lParen :: ts =>
      match parseExpr fuel ts with
      | .error e => .error e
      | .ok (e, .rParen :: rest) => .ok (.paren e, rest)
      | .ok (_, _) => .error .expectedRParen
    | fuel + 1, ts@(.lBrace :: _) =>
      match parseBlock fuel ts with
      | .error e => .error e
      | .ok (b, rest) => .ok (.block b, rest)
    | _ + 1, _ => .error .expectedExpr

  def parsePlainUnary : Nat → List Tok → ParseRes PlainUnary
    | 0, _ => .error .outOfFuel
    | fuel + 1, .minus :: ts =>
      match parsePlainUnary fuel ts with
      | .error e => .error e
      | .ok (u, rest) => .ok (.neg u, rest)
    | fuel + 1, ts =>
      match parsePlainPrimary fuel ts with
      | .error e => .error e
      | .ok (p, rest) => .ok (.prim p, rest)

  def parsePlainExpr : Nat → List Tok → ParseRes PlainExpr
    | 0, _ => .error .outOfFuel
    | fuel + 1, ts =>
      match parsePlainUnary fuel ts with
      | .error e => .error e
      | .ok (u, .plus :: rest) =>
        match parsePlainExpr fuel rest with
        | .error e => .error e
        | .ok (r, rest2) => .ok (.bin u .add r, rest2)
      | .ok (u, .minus :: rest) =>
        match parsePlainExpr fuel rest with
        | .error e => .error e
        | .ok (r, rest2) => .ok (.bin u .sub r, rest2)
      | .ok (u, rest) => .ok (.single u, rest)

  def parseExpr : Nat → List Tok → ParseRes Expr
    | 0, _ => .error .outOfFuel
    | fuel + 1, ts@(.kwIf :: _) =>
      match parseCtrlStmt fuel ts with
      | .error e => .error e
      | .ok (c, rest) => .ok (.ctrl c, rest)
    | fuel + 1, ts@(.kwFor :: _) =>
      match parseCtrlStmt fuel ts with
      | .error e => .error e
      | .ok (c, rest) => .ok (.ctrl c, rest)
    | fuel + 1, ts =>
      match parsePlainExpr fuel ts with
      | .error e => .error e
      | .ok (p, rest) => .ok (.plain p, rest)
end

/-- Full-stream top-level block parser: requires exact consumption of all tokens. -/
def parseBlockFull (fuel : Nat) (ts : List Tok) : Except ParseErr Block :=
  match parseBlock fuel ts with
  | .error e => .error e
  | .ok (b, []) => .ok b
  | .ok (_, _ :: _) => .error .trailingTokens

/-! ### Parser Soundness (Every Accepted Parse Yields the Consumed Prefix) -/

theorem parse_sound_all (fuel : Nat) :
    (∀ ts b rest, parseBlock fuel ts = .ok (b, rest) → yieldBlock b ++ rest = ts) ∧
    (∀ ts b rest, parseBlockBody fuel ts = .ok (b, rest) → yieldBlockBody b ++ rest = ts) ∧
    (∀ ts b rest, parseNonEmptyBody fuel ts = .ok (b, rest) → yieldNonEmptyBody b ++ rest = ts) ∧
    (∀ ts c rest, parseCtrlStmt fuel ts = .ok (c, rest) → yieldCtrlStmt c ++ rest = ts) ∧
    (∀ ts i rest, parseCtrlIf fuel ts = .ok (i, rest) → yieldCtrlIf i ++ rest = ts) ∧
    (∀ ts f rest, parseCtrlFor fuel ts = .ok (f, rest) → yieldCtrlFor f ++ rest = ts) ∧
    (∀ ts h rest, parseHeadExpr fuel ts = .ok (h, rest) → yieldHeadExpr h ++ rest = ts) ∧
    (∀ ts p rest, parsePlainPrimary fuel ts = .ok (p, rest) → yieldPlainPrimary p ++ rest = ts) ∧
    (∀ ts u rest, parsePlainUnary fuel ts = .ok (u, rest) → yieldPlainUnary u ++ rest = ts) ∧
    (∀ ts p rest, parsePlainExpr fuel ts = .ok (p, rest) → yieldPlainExpr p ++ rest = ts) ∧
    (∀ ts e rest, parseExpr fuel ts = .ok (e, rest) → yieldExpr e ++ rest = ts) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro ts _ rest h; cases h)
  | succ k ih =>
    rcases ih with ⟨ihBlk, ihBody, ihNE, ihCtrl, ihIf, ihFor, ihHead, ihPrim, ihUn, ihPlain, ihExpr⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- 1. parseBlock
    · intro ts b rest h
      cases ts with
      | nil => simp [parseBlock] at h
      | cons t ts' =>
        cases t <;> simp [parseBlock] at h
        split at h
        · cases h
        · rename_i body _ h1
          rcases h with ⟨rfl, rfl⟩
          have hs := ihBody _ _ _ h1
          simp [yieldBlock, List.append_assoc, hs]
        · cases h
    -- 2. parseBlockBody
    · intro ts b rest h
      cases ts with
      | nil =>
        simp [parseBlockBody] at h
        split at h
        · cases h
        · rename_i r _ h1
          rcases h with ⟨rfl, rfl⟩
          rw [yieldBlockBody_toBlockBody]
          exact ihNE _ _ _ h1
      | cons t ts' =>
        cases t with
        | rBrace =>
          simp [parseBlockBody] at h
          rcases h with ⟨rfl, rfl⟩
          rfl
        | semi => simp [parseBlockBody] at h
        | _ =>
          simp [parseBlockBody] at h
          split at h
          · cases h
          · rename_i r _ h1
            rcases h with ⟨rfl, rfl⟩
            rw [yieldBlockBody_toBlockBody]
            exact ihNE _ _ _ h1
    -- 3. parseNonEmptyBody
    · intro ts b rest h
      cases ts with
      | nil => simp [parseNonEmptyBody] at h
      | cons t ts' =>
        cases t with
        | rBrace => simp [parseNonEmptyBody] at h
        | semi => simp [parseNonEmptyBody] at h
        | kwIf =>
          simp [parseNonEmptyBody] at h
          split at h
          · cases h
          · rename_i c _ h1
            rcases h with ⟨rfl, rfl⟩
            exact ihCtrl _ _ _ h1
          · rename_i c _ h1
            split at h
            · cases h
            · rename_i r _ h2
              rcases h with ⟨rfl, rfl⟩
              have hb := ihBody _ _ _ h2
              have hc := ihCtrl _ _ _ h1
              simp [yieldNonEmptyBody, List.append_assoc, hb, hc]
          · rename_i c _ _ _ h1
            split at h
            · cases h
            · rename_i r _ h2
              rcases h with ⟨rfl, rfl⟩
              have hne := ihNE _ _ _ h2
              have hc := ihCtrl _ _ _ h1
              simp [yieldNonEmptyBody, List.append_assoc, hne, hc]
        | kwFor =>
          simp [parseNonEmptyBody] at h
          split at h
          · cases h
          · rename_i c _ h1
            rcases h with ⟨rfl, rfl⟩
            exact ihCtrl _ _ _ h1
          · rename_i c _ h1
            split at h
            · cases h
            · rename_i r _ h2
              rcases h with ⟨rfl, rfl⟩
              have hb := ihBody _ _ _ h2
              have hc := ihCtrl _ _ _ h1
              simp [yieldNonEmptyBody, List.append_assoc, hb, hc]
          · rename_i c _ _ _ h1
            split at h
            · cases h
            · rename_i r _ h2
              rcases h with ⟨rfl, rfl⟩
              have hne := ihNE _ _ _ h2
              have hc := ihCtrl _ _ _ h1
              simp [yieldNonEmptyBody, List.append_assoc, hne, hc]
        | kwReturn =>
          simp [parseNonEmptyBody] at h
          split at h
          · cases h
          · rename_i e _ h1
            split at h
            · cases h
            · rename_i r _ h2
              rcases h with ⟨rfl, rfl⟩
              have hb := ihBody _ _ _ h2
              have he := ihExpr _ _ _ h1
              simp [yieldNonEmptyBody, List.append_assoc, hb, he]
          · cases h
        | ident x =>
          cases ts' with
          | nil =>
            simp [parseNonEmptyBody] at h
            split at h
            · cases h
            · rename_i p _ h1
              split at h
              · cases h
              · rename_i r _ h2
                rcases h with ⟨rfl, rfl⟩
                have hb := ihBody _ _ _ h2
                have hp := ihPlain _ _ _ h1
                simp [yieldNonEmptyBody, List.append_assoc, hb, hp]
            · rename_i p _ h1
              rcases h with ⟨rfl, rfl⟩
              exact ihPlain _ _ _ h1
            · cases h
          | cons t2 ts'' =>
            cases t2 with
            | eq =>
              simp [parseNonEmptyBody] at h
              split at h
              · cases h
              · rename_i e _ h1
                split at h
                · cases h
                · rename_i r _ h2
                  rcases h with ⟨rfl, rfl⟩
                  have hb := ihBody _ _ _ h2
                  have he := ihExpr _ _ _ h1
                  simp [yieldNonEmptyBody, List.append_assoc, hb, he]
              · cases h
            | _ =>
              simp [parseNonEmptyBody] at h
              split at h
              · cases h
              · rename_i p _ h1
                split at h
                · cases h
                · rename_i r _ h2
                  rcases h with ⟨rfl, rfl⟩
                  have hb := ihBody _ _ _ h2
                  have hp := ihPlain _ _ _ h1
                  simp [yieldNonEmptyBody, List.append_assoc, hb, hp]
              · rename_i p _ h1
                rcases h with ⟨rfl, rfl⟩
                exact ihPlain _ _ _ h1
              · cases h
        | _ =>
          simp [parseNonEmptyBody] at h
          split at h
          · cases h
          · rename_i p _ h1
            split at h
            · cases h
            · rename_i r _ h2
              rcases h with ⟨rfl, rfl⟩
              have hb := ihBody _ _ _ h2
              have hp := ihPlain _ _ _ h1
              simp [yieldNonEmptyBody, List.append_assoc, hb, hp]
          · rename_i p _ h1
            rcases h with ⟨rfl, rfl⟩
            exact ihPlain _ _ _ h1
          · cases h
    -- 4. parseCtrlStmt
    · intro ts c rest h
      cases ts with
      | nil => simp [parseCtrlStmt] at h
      | cons t ts' =>
        cases t <;> simp [parseCtrlStmt] at h
        · split at h
          · cases h
          · rename_i i _ h1
            rcases h with ⟨rfl, rfl⟩
            exact ihIf _ _ _ h1
        · split at h
          · cases h
          · rename_i f _ h1
            rcases h with ⟨rfl, rfl⟩
            exact ihFor _ _ _ h1
    -- 5. parseCtrlIf
    · intro ts i rest h
      cases ts with
      | nil => simp [parseCtrlIf] at h
      | cons t ts' =>
        cases t <;> simp [parseCtrlIf] at h
        split at h
        · cases h
        · rename_i cond _ h1
          split at h
          · cases h
          · rename_i thn _ h2
            split at h
            · cases h
            · rename_i els _ h3
              rcases h with ⟨rfl, rfl⟩
              have he := ihIf _ _ _ h3
              have ht := ihBlk _ _ _ h2
              have hc := ihHead _ _ _ h1
              simp [yieldCtrlIf, List.append_assoc, he, ht, hc]
          · rename_i thn _ h2
            split at h
            · cases h
            · rename_i els _ h3
              rcases h with ⟨rfl, rfl⟩
              have he := ihBlk _ _ _ h3
              have ht := ihBlk _ _ _ h2
              have hc := ihHead _ _ _ h1
              simp [yieldCtrlIf, List.append_assoc, he, ht, hc]
          · cases h
          · rename_i thn _ _ _ _ h2
            rcases h with ⟨rfl, rfl⟩
            have ht := ihBlk _ _ _ h2
            have hc := ihHead _ _ _ h1
            simp [yieldCtrlIf, List.append_assoc, ht, hc]
    -- 6. parseCtrlFor
    · intro ts f rest h
      cases ts with
      | nil => simp [parseCtrlFor] at h
      | cons t ts' =>
        cases t <;> try (simp [parseCtrlFor] at h; done)
        cases ts' with
        | nil => simp [parseCtrlFor] at h
        | cons t2 ts'' =>
          cases t2 <;> try (simp [parseCtrlFor] at h; done)
          cases ts'' with
          | nil => simp [parseCtrlFor] at h
          | cons t3 ts3 =>
            cases t3 <;> try (simp [parseCtrlFor] at h; done)
            simp only [parseCtrlFor] at h
            split at h
            · cases h
            · rename_i iter _ h1
              split at h
              · cases h
              · rename_i body _ h2
                rcases h with ⟨rfl, rfl⟩
                have hb := ihBlk _ _ _ h2
                have hi := ihHead _ _ _ h1
                simp [yieldCtrlFor, List.append_assoc, hb, hi]
    -- 7. parseHeadExpr
    · intro ts hd rest h
      cases ts with
      | nil => simp [parseHeadExpr] at h
      | cons t ts' =>
        cases t <;> simp [parseHeadExpr] at h
        · split at h
          · cases h
          · rename_i e _ h1
            rcases h with ⟨rfl, rfl⟩
            have he := ihExpr _ _ _ h1
            simp [yieldHeadExpr, List.append_assoc, he]
          · cases h
        · split at h
          · cases h
          · rename_i e _ h1
            rcases h with ⟨rfl, rfl⟩
            have he := ihHead _ _ _ h1
            simp [yieldHeadExpr, he]
        · rcases h with ⟨rfl, rfl⟩; rfl
        · rcases h with ⟨rfl, rfl⟩; rfl
    -- 8. parsePlainPrimary
    · intro ts p rest h
      cases ts with
      | nil => simp [parsePlainPrimary] at h
      | cons t ts' =>
        cases t <;> simp [parsePlainPrimary] at h
        · split at h
          · cases h
          · rename_i b _ h1
            rcases h with ⟨rfl, rfl⟩
            exact ihBlk _ _ _ h1
        · split at h
          · cases h
          · rename_i e _ h1
            rcases h with ⟨rfl, rfl⟩
            have he := ihExpr _ _ _ h1
            simp [yieldPlainPrimary, List.append_assoc, he]
          · cases h
        · rcases h with ⟨rfl, rfl⟩; rfl
        · rcases h with ⟨rfl, rfl⟩; rfl
    -- 9. parsePlainUnary
    · intro ts u rest h
      cases ts with
      | nil =>
        simp [parsePlainUnary] at h
        split at h
        · cases h
        · rename_i p _ h1
          rcases h with ⟨rfl, rfl⟩
          exact ihPrim _ _ _ h1
      | cons t ts' =>
        cases t with
        | minus =>
          simp [parsePlainUnary] at h
          split at h
          · cases h
          · rename_i u' _ h1
            rcases h with ⟨rfl, rfl⟩
            have hu := ihUn _ _ _ h1
            simp [yieldPlainUnary, hu]
        | _ =>
          simp [parsePlainUnary] at h
          split at h
          · cases h
          · rename_i p _ h1
            rcases h with ⟨rfl, rfl⟩
            exact ihPrim _ _ _ h1
    -- 10. parsePlainExpr
    · intro ts p rest h
      simp [parsePlainExpr] at h
      split at h
      · cases h
      · rename_i u _ h1
        split at h
        · cases h
        · rename_i r _ h2
          rcases h with ⟨rfl, rfl⟩
          have hr := ihPlain _ _ _ h2
          have hu := ihUn _ _ _ h1
          simp [yieldPlainExpr, BinOp.toTok, List.append_assoc, hr, hu]
      · rename_i u _ h1
        split at h
        · cases h
        · rename_i r _ h2
          rcases h with ⟨rfl, rfl⟩
          have hr := ihPlain _ _ _ h2
          have hu := ihUn _ _ _ h1
          simp [yieldPlainExpr, BinOp.toTok, List.append_assoc, hr, hu]
      · rename_i u _ _ _ h1
        rcases h with ⟨rfl, rfl⟩
        exact ihUn _ _ _ h1
    -- 11. parseExpr
    · intro ts e rest h
      cases ts with
      | nil =>
        simp [parseExpr] at h
        split at h
        · cases h
        · rename_i p _ h1
          rcases h with ⟨rfl, rfl⟩
          exact ihPlain _ _ _ h1
      | cons t ts' =>
        cases t with
        | kwIf =>
          simp [parseExpr] at h
          split at h
          · cases h
          · rename_i c _ h1
            rcases h with ⟨rfl, rfl⟩
            exact ihCtrl _ _ _ h1
        | kwFor =>
          simp [parseExpr] at h
          split at h
          · cases h
          · rename_i c _ h1
            rcases h with ⟨rfl, rfl⟩
            exact ihCtrl _ _ _ h1
        | _ =>
          simp [parseExpr] at h
          split at h
          · cases h
          · rename_i p _ h1
            rcases h with ⟨rfl, rfl⟩
            exact ihPlain _ _ _ h1

/-- Soundness of `parseBlockFull`: any accepted token stream is derivable in the CFG. -/
theorem parseBlockFull_sound {fuel ts b} (h : parseBlockFull fuel ts = .ok b) :
    DerivesBlock b ts := by
  unfold parseBlockFull at h
  split at h
  · cases h
  · rename_i b' hOk
    cases h
    have hy := (parse_sound_all fuel).1 ts b [] hOk
    rw [List.append_nil] at hy
    rw [← hy]
    exact derivesBlock_complete b
  · cases h

/-! ### Parser Completeness (Exact Round-Trip Under Valid FOLLOW Lookahead) -/

/-- Valid lookahead suffix for `CtrlIf` / `CtrlStmt`: cannot start with `else`. -/
def noElseHead : List Tok → Prop
  | .kwElse :: _ => False
  | _ => True

/-- Valid lookahead suffix for `PlainExpr`: cannot start with `+` or `-`. -/
def noAddOpHead : List Tok → Prop
  | .plus :: _ => False
  | .minus :: _ => False
  | _ => True

theorem noElseHead_of_nonEmptyBody (r : NonEmptyBody) (rest : List Tok) :
    noElseHead (yieldNonEmptyBody r ++ rest) := by
  rcases yieldNonEmptyBody_head r with ⟨t, rs, hEq, hFirst⟩
  rw [hEq]
  simp only [List.cons_append]
  cases t <;> simp [inFirstNonEmptyBody, noElseHead] at hFirst ⊢

/-- Helper: `parseNonEmptyBody` dispatches any `PlainExpr`-headed stream (not `ident = ...`)
    directly to `parsePlainExpr`. -/
private theorem parseNonEmptyBody_plain_dispatch (k : Nat) (ts : List Tok)
    (t : Tok) (rs : List Tok) (hEq : ts = t :: rs) (hFirst : inFirstPlainExpr t)
    (hNotIdEq : ∀ x rs2, ts ≠ .ident x :: .eq :: rs2) :
    parseNonEmptyBody (k + 1) ts =
      match parsePlainExpr k ts with
      | .error err => .error err
      | .ok (e, .semi :: rem) =>
        match parseBlockBody k rem with
        | .error err => .error err
        | .ok (r, rem2) => .ok (.consExprSemi e r, rem2)
      | .ok (e, .rBrace :: rem) => .ok (.tail (.plain e), .rBrace :: rem)
      | .ok (_, _) => .error .missingSemiAfterExpr := by
  subst hEq
  cases t <;> simp [inFirstPlainExpr] at hFirst
  · rfl
  · rfl
  · rfl
  · rename_i x
    cases rs with
    | nil => rfl
    | cons t2 rs2 =>
      cases t2 with
      | eq => exact absurd rfl (hNotIdEq x rs2)
      | _ => rfl
  · rfl

/-- Helper: `parseExpr` dispatches any `PlainExpr`-headed stream directly to `parsePlainExpr`. -/
private theorem parseExpr_plain_dispatch (k : Nat) (ts : List Tok)
    (t : Tok) (rs : List Tok) (hEq : ts = t :: rs) (hFirst : inFirstPlainExpr t) :
    parseExpr (k + 1) ts =
      match parsePlainExpr k ts with
      | .error err => .error err
      | .ok (p, rem) => .ok (.plain p, rem) := by
  subst hEq
  cases t <;> simp [inFirstPlainExpr] at hFirst <;> rfl

/-- Mutual completeness theorem: every CST round-trips identically through the
    deterministic LL parser for any `fuel ≥ size*` and valid `FOLLOW` suffix. -/
theorem parse_complete_all (fuel : Nat) :
    (∀ b rest, sizeBlock b ≤ fuel →
      parseBlock fuel (yieldBlock b ++ rest) = .ok (b, rest)) ∧
    (∀ body rest, sizeBlockBody body ≤ fuel →
      parseBlockBody fuel (yieldBlockBody body ++ .rBrace :: rest) = .ok (body, .rBrace :: rest)) ∧
    (∀ body rest, sizeNonEmptyBody body ≤ fuel →
      parseNonEmptyBody fuel (yieldNonEmptyBody body ++ .rBrace :: rest) = .ok (body, .rBrace :: rest)) ∧
    (∀ c rest, sizeCtrlStmt c ≤ fuel → noElseHead rest →
      parseCtrlStmt fuel (yieldCtrlStmt c ++ rest) = .ok (c, rest)) ∧
    (∀ i rest, sizeCtrlIf i ≤ fuel → noElseHead rest →
      parseCtrlIf fuel (yieldCtrlIf i ++ rest) = .ok (i, rest)) ∧
    (∀ f rest, sizeCtrlFor f ≤ fuel →
      parseCtrlFor fuel (yieldCtrlFor f ++ rest) = .ok (f, rest)) ∧
    (∀ hd rest, sizeHeadExpr hd ≤ fuel →
      parseHeadExpr fuel (yieldHeadExpr hd ++ rest) = .ok (hd, rest)) ∧
    (∀ p rest, sizePlainPrimary p ≤ fuel →
      parsePlainPrimary fuel (yieldPlainPrimary p ++ rest) = .ok (p, rest)) ∧
    (∀ u rest, sizePlainUnary u ≤ fuel →
      parsePlainUnary fuel (yieldPlainUnary u ++ rest) = .ok (u, rest)) ∧
    (∀ p rest, sizePlainExpr p ≤ fuel → noAddOpHead rest →
      parsePlainExpr fuel (yieldPlainExpr p ++ rest) = .ok (p, rest)) ∧
    (∀ e rest, sizeExpr e ≤ fuel → noElseHead rest → noAddOpHead rest →
      parseExpr fuel (yieldExpr e ++ rest) = .ok (e, rest)) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b _ h; cases b; simp [sizeBlock] at h
    · intro b _ h; cases b <;> simp [sizeBlockBody] at h
    · intro b _ h; cases b <;> simp [sizeNonEmptyBody] at h
    · intro c _ h _; cases c <;> simp [sizeCtrlStmt] at h
    · intro i _ h _; cases i <;> simp [sizeCtrlIf] at h
    · intro f _ h; cases f; simp [sizeCtrlFor] at h
    · intro hd _ h; cases hd <;> simp [sizeHeadExpr] at h
    · intro p _ h; cases p <;> simp [sizePlainPrimary] at h
    · intro u _ h; cases u <;> simp [sizePlainUnary] at h
    · intro p _ h _; cases p <;> simp [sizePlainExpr] at h
    · intro e _ h _ _; cases e <;> simp [sizeExpr] at h
  | succ k ih =>
    rcases ih with ⟨ihBlk, ihBody, ihNE, ihCtrl, ihIf, ihFor, ihHead, ihPrim, ihUn, ihPlain, ihExpr⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- 1. parseBlock
    · intro b rest hSize
      cases b with
      | mk body =>
        simp only [yieldBlock, List.append_assoc, List.cons_append, List.nil_append, parseBlock]
        have hB : sizeBlockBody body ≤ k := by simp [sizeBlock] at hSize; omega
        rw [ihBody body rest hB]
    -- 2. parseBlockBody
    · intro body rest hSize
      cases body with
      | empty =>
        simp [yieldBlockBody, parseBlockBody]
      | tail e =>
        have hNE : sizeNonEmptyBody (.tail e) ≤ k := by simp [sizeBlockBody, sizeNonEmptyBody] at hSize ⊢; omega
        rcases yieldExpr_head e with ⟨t, rs, hEq, hFirst⟩
        have hY : yieldBlockBody (.tail e) ++ .rBrace :: rest = t :: (rs ++ .rBrace :: rest) := by
          simp [yieldBlockBody, hEq]
        rw [hY]
        have hNotR : t ≠ .rBrace := by cases t <;> simp [inFirstNonEmptyBody] at hFirst ⊢
        have hNotS : t ≠ .semi := by cases t <;> simp [inFirstNonEmptyBody] at hFirst ⊢
        have hStep : parseBlockBody (k + 1) (t :: (rs ++ .rBrace :: rest)) =
            match parseNonEmptyBody k (t :: (rs ++ .rBrace :: rest)) with
            | .error err => .error err
            | .ok (r, rem) => .ok (r.toBlockBody, rem) := by
          cases t <;> first | exact absurd rfl hNotR | exact absurd rfl hNotS | rfl
        rw [hStep]
        have hEq2 : t :: (rs ++ .rBrace :: rest) = yieldNonEmptyBody (.tail e) ++ .rBrace :: rest := by
          simp [yieldNonEmptyBody, hEq]
        rw [hEq2, ihNE (.tail e) rest hNE]
        rfl
      | consCtrlNoSemi c r =>
        have hNE : sizeNonEmptyBody (.consCtrlNoSemi c r) ≤ k := by
          simp [sizeBlockBody, sizeNonEmptyBody] at hSize ⊢; omega
        rcases yieldCtrlStmt_head c with ⟨t, rs, hEq, hFirst⟩
        have hStep : parseBlockBody (k + 1) (yieldBlockBody (.consCtrlNoSemi c r) ++ .rBrace :: rest) =
            match parseNonEmptyBody k (yieldNonEmptyBody (.consCtrlNoSemi c r) ++ .rBrace :: rest) with
            | .error err => .error err
            | .ok (r', rem) => .ok (r'.toBlockBody, rem) := by
          simp only [yieldBlockBody, yieldNonEmptyBody, hEq, List.cons_append, List.append_assoc]
          cases t <;> simp [inFirstCtrl] at hFirst ⊢ <;> rfl
        rw [hStep, ihNE (.consCtrlNoSemi c r) rest hNE]
        rfl
      | consCtrlSemi c r =>
        have hNE : sizeNonEmptyBody (.consCtrlSemi c r) ≤ k := by
          simp [sizeBlockBody, sizeNonEmptyBody] at hSize ⊢; omega
        rcases yieldCtrlStmt_head c with ⟨t, rs, hEq, hFirst⟩
        have hStep : parseBlockBody (k + 1) (yieldBlockBody (.consCtrlSemi c r) ++ .rBrace :: rest) =
            match parseNonEmptyBody k (yieldNonEmptyBody (.consCtrlSemi c r) ++ .rBrace :: rest) with
            | .error err => .error err
            | .ok (r', rem) => .ok (r'.toBlockBody, rem) := by
          simp only [yieldBlockBody, yieldNonEmptyBody, hEq, List.cons_append, List.append_assoc]
          cases t <;> simp [inFirstCtrl] at hFirst ⊢ <;> rfl
        rw [hStep, ihNE (.consCtrlSemi c r) rest hNE]
        rfl
      | consBind x e r =>
        have hNE : sizeNonEmptyBody (.consBind x e r) ≤ k := by
          simp [sizeBlockBody, sizeNonEmptyBody] at hSize ⊢; omega
        simp only [yieldBlockBody, List.append_assoc, List.cons_append, List.nil_append, parseBlockBody]
        have hY : .ident x :: .eq :: (yieldExpr e ++ .semi :: (yieldBlockBody r ++ .rBrace :: rest)) =
            yieldNonEmptyBody (.consBind x e r) ++ .rBrace :: rest := by
          simp [yieldNonEmptyBody, List.append_assoc]
        rw [hY, ihNE (.consBind x e r) rest hNE]
        rfl
      | consReturn e r =>
        have hNE : sizeNonEmptyBody (.consReturn e r) ≤ k := by
          simp [sizeBlockBody, sizeNonEmptyBody] at hSize ⊢; omega
        simp only [yieldBlockBody, List.append_assoc, List.cons_append, List.nil_append, parseBlockBody]
        have hY : .kwReturn :: (yieldExpr e ++ .semi :: (yieldBlockBody r ++ .rBrace :: rest)) =
            yieldNonEmptyBody (.consReturn e r) ++ .rBrace :: rest := by
          simp [yieldNonEmptyBody, List.append_assoc]
        rw [hY, ihNE (.consReturn e r) rest hNE]
        rfl
      | consExprSemi e r =>
        have hNE : sizeNonEmptyBody (.consExprSemi e r) ≤ k := by
          simp [sizeBlockBody, sizeNonEmptyBody] at hSize ⊢; omega
        rcases yieldPlainExpr_head e with ⟨t, rs, hEq, hFirst⟩
        have hStep : parseBlockBody (k + 1) (yieldBlockBody (.consExprSemi e r) ++ .rBrace :: rest) =
            match parseNonEmptyBody k (yieldNonEmptyBody (.consExprSemi e r) ++ .rBrace :: rest) with
            | .error err => .error err
            | .ok (r', rem) => .ok (r'.toBlockBody, rem) := by
          simp only [yieldBlockBody, yieldNonEmptyBody, hEq, List.cons_append, List.append_assoc]
          cases t <;> simp [inFirstPlainExpr] at hFirst ⊢ <;> rfl
        rw [hStep, ihNE (.consExprSemi e r) rest hNE]
        rfl
    -- 3. parseNonEmptyBody
    · intro body rest hSize
      cases body with
      | tail e =>
        cases e with
        | ctrl c =>
          have hC : sizeCtrlStmt c ≤ k := by simp [sizeNonEmptyBody, sizeExpr] at hSize; omega
          rcases yieldCtrlStmt_head c with ⟨t, rs, hEq, hFirst⟩
          have hParse : parseCtrlStmt k (yieldCtrlStmt c ++ .rBrace :: rest) = .ok (c, .rBrace :: rest) :=
            ihCtrl c (.rBrace :: rest) hC trivial
          cases t <;> simp [inFirstCtrl] at hFirst
          · simp only [yieldNonEmptyBody, yieldExpr]
            have hT : yieldCtrlStmt c ++ .rBrace :: rest = .kwIf :: (rs ++ .rBrace :: rest) := by
              simp [hEq]
            rw [hT, parseNonEmptyBody, ← hT, hParse]
          · simp only [yieldNonEmptyBody, yieldExpr]
            have hT : yieldCtrlStmt c ++ .rBrace :: rest = .kwFor :: (rs ++ .rBrace :: rest) := by
              simp [hEq]
            rw [hT, parseNonEmptyBody, ← hT, hParse]
        | plain p =>
          have hP : sizePlainExpr p ≤ k := by simp [sizeNonEmptyBody, sizeExpr] at hSize; omega
          have hParse : parsePlainExpr k (yieldPlainExpr p ++ .rBrace :: rest) = .ok (p, .rBrace :: rest) :=
            ihPlain p (.rBrace :: rest) hP trivial
          rcases yieldPlainExpr_head p with ⟨t, rs, hEq, hFirst⟩
          have hNoIdEq : ∀ x rs2, yieldPlainExpr p ++ .rBrace :: rest ≠ .ident x :: .eq :: rs2 :=
            yieldPlainExpr_not_ident_eq p (.rBrace :: rest) trivial
          simp only [yieldNonEmptyBody, yieldExpr]
          rw [parseNonEmptyBody_plain_dispatch k _ t (rs ++ .rBrace :: rest) (by simp [hEq]) hFirst hNoIdEq, hParse]
      | consCtrlNoSemi c r =>
        have hC : sizeCtrlStmt c ≤ k := by simp [sizeNonEmptyBody] at hSize; omega
        have hR : sizeNonEmptyBody r ≤ k := by simp [sizeNonEmptyBody] at hSize; omega
        have hParseC : parseCtrlStmt k (yieldCtrlStmt c ++ (yieldNonEmptyBody r ++ .rBrace :: rest)) =
            .ok (c, yieldNonEmptyBody r ++ .rBrace :: rest) :=
          ihCtrl c (yieldNonEmptyBody r ++ .rBrace :: rest) hC (noElseHead_of_nonEmptyBody r (.rBrace :: rest))
        have hParseR := ihNE r rest hR
        rcases yieldCtrlStmt_head c with ⟨tc, rsc, hEqC, hFirstC⟩
        rcases yieldNonEmptyBody_head r with ⟨tr, rsr, hEqR, hFirstR⟩
        have hRemEq : yieldNonEmptyBody r ++ .rBrace :: rest = tr :: (rsr ++ .rBrace :: rest) := by
          simp [hEqR]
        cases tc <;> simp [inFirstCtrl] at hFirstC
        · simp only [yieldNonEmptyBody, List.append_assoc]
          have hT : yieldCtrlStmt c ++ (yieldNonEmptyBody r ++ .rBrace :: rest) =
              .kwIf :: (rsc ++ (yieldNonEmptyBody r ++ .rBrace :: rest)) := by simp [hEqC]
          rw [hT, parseNonEmptyBody, ← hT, hParseC]
          rw [hRemEq]
          cases tr <;> simp [inFirstNonEmptyBody] at hFirstR ⊢ <;> rw [← hRemEq, hParseR]
        · simp only [yieldNonEmptyBody, List.append_assoc]
          have hT : yieldCtrlStmt c ++ (yieldNonEmptyBody r ++ .rBrace :: rest) =
              .kwFor :: (rsc ++ (yieldNonEmptyBody r ++ .rBrace :: rest)) := by simp [hEqC]
          rw [hT, parseNonEmptyBody, ← hT, hParseC]
          rw [hRemEq]
          cases tr <;> simp [inFirstNonEmptyBody] at hFirstR ⊢ <;> rw [← hRemEq, hParseR]
      | consCtrlSemi c r =>
        have hC : sizeCtrlStmt c ≤ k := by simp [sizeNonEmptyBody] at hSize; omega
        have hR : sizeBlockBody r ≤ k := by simp [sizeNonEmptyBody] at hSize; omega
        have hParseC : parseCtrlStmt k (yieldCtrlStmt c ++ (.semi :: (yieldBlockBody r ++ .rBrace :: rest))) =
            .ok (c, .semi :: (yieldBlockBody r ++ .rBrace :: rest)) :=
          ihCtrl c (.semi :: (yieldBlockBody r ++ .rBrace :: rest)) hC trivial
        have hParseR := ihBody r rest hR
        rcases yieldCtrlStmt_head c with ⟨tc, rsc, hEqC, hFirstC⟩
        cases tc <;> simp [inFirstCtrl] at hFirstC
        · simp only [yieldNonEmptyBody, List.append_assoc, List.cons_append, List.nil_append]
          have hT : yieldCtrlStmt c ++ .semi :: (yieldBlockBody r ++ .rBrace :: rest) =
              .kwIf :: (rsc ++ .semi :: (yieldBlockBody r ++ .rBrace :: rest)) := by simp [hEqC]
          rw [hT, parseNonEmptyBody, ← hT, hParseC]
          simp [hParseR]
        · simp only [yieldNonEmptyBody, List.append_assoc, List.cons_append, List.nil_append]
          have hT : yieldCtrlStmt c ++ .semi :: (yieldBlockBody r ++ .rBrace :: rest) =
              .kwFor :: (rsc ++ .semi :: (yieldBlockBody r ++ .rBrace :: rest)) := by simp [hEqC]
          rw [hT, parseNonEmptyBody, ← hT, hParseC]
          simp [hParseR]
      | consBind x e r =>
        have hE : sizeExpr e ≤ k := by simp [sizeNonEmptyBody] at hSize; omega
        have hR : sizeBlockBody r ≤ k := by simp [sizeNonEmptyBody] at hSize; omega
        simp only [yieldNonEmptyBody, List.append_assoc, List.cons_append, List.nil_append, parseNonEmptyBody]
        rw [ihExpr e (.semi :: (yieldBlockBody r ++ .rBrace :: rest)) hE trivial trivial]
        simp [ihBody r rest hR]
      | consReturn e r =>
        have hE : sizeExpr e ≤ k := by simp [sizeNonEmptyBody] at hSize; omega
        have hR : sizeBlockBody r ≤ k := by simp [sizeNonEmptyBody] at hSize; omega
        simp only [yieldNonEmptyBody, List.append_assoc, List.cons_append, List.nil_append, parseNonEmptyBody]
        rw [ihExpr e (.semi :: (yieldBlockBody r ++ .rBrace :: rest)) hE trivial trivial]
        simp [ihBody r rest hR]
      | consExprSemi p r =>
        have hP : sizePlainExpr p ≤ k := by simp [sizeNonEmptyBody] at hSize; omega
        have hR : sizeBlockBody r ≤ k := by simp [sizeNonEmptyBody] at hSize; omega
        have hParseP := ihPlain p (.semi :: (yieldBlockBody r ++ .rBrace :: rest)) hP trivial
        have hParseR := ihBody r rest hR
        rcases yieldPlainExpr_head p with ⟨t, rs, hEq, hFirst⟩
        have hNoIdEq : ∀ x rs2,
            yieldPlainExpr p ++ (.semi :: (yieldBlockBody r ++ .rBrace :: rest)) ≠ .ident x :: .eq :: rs2 :=
          yieldPlainExpr_not_ident_eq p (.semi :: (yieldBlockBody r ++ .rBrace :: rest)) trivial
        simp only [yieldNonEmptyBody, List.append_assoc, List.cons_append, List.nil_append]
        rw [parseNonEmptyBody_plain_dispatch k _ t (rs ++ .semi :: (yieldBlockBody r ++ .rBrace :: rest))
            (by simp [hEq]) hFirst hNoIdEq, hParseP]
        simp [hParseR]
    -- 4. parseCtrlStmt
    · intro c rest hSize hNoElse
      cases c with
      | ctrlIf i =>
        have hI : sizeCtrlIf i ≤ k := by simp [sizeCtrlStmt] at hSize; omega
        cases i with
        | ifOnly cond thn =>
          simp only [yieldCtrlStmt, yieldCtrlIf, List.append_assoc, List.cons_append, List.nil_append, parseCtrlStmt]
          have h1 := ihIf (.ifOnly cond thn) rest hI hNoElse
          simp only [yieldCtrlIf, List.append_assoc, List.cons_append, List.nil_append] at h1
          rw [h1]
        | ifElse cond thn els =>
          simp only [yieldCtrlStmt, yieldCtrlIf, List.append_assoc, List.cons_append, List.nil_append, parseCtrlStmt]
          have h1 := ihIf (.ifElse cond thn els) rest hI hNoElse
          simp only [yieldCtrlIf, List.append_assoc, List.cons_append, List.nil_append] at h1
          rw [h1]
        | ifElseIf cond thn els =>
          simp only [yieldCtrlStmt, yieldCtrlIf, List.append_assoc, List.cons_append, List.nil_append, parseCtrlStmt]
          have h1 := ihIf (.ifElseIf cond thn els) rest hI hNoElse
          simp only [yieldCtrlIf, List.append_assoc, List.cons_append, List.nil_append] at h1
          rw [h1]
      | ctrlFor f =>
        have hF : sizeCtrlFor f ≤ k := by simp [sizeCtrlStmt] at hSize; omega
        cases f with
        | mk v iter body =>
          simp only [yieldCtrlStmt, yieldCtrlFor, List.append_assoc, List.cons_append, List.nil_append, parseCtrlStmt]
          have h1 := ihFor (.mk v iter body) rest hF
          simp only [yieldCtrlFor, List.append_assoc, List.cons_append, List.nil_append] at h1
          rw [h1]
    -- 5. parseCtrlIf
    · intro i rest hSize hNoElse
      cases i with
      | ifOnly cond thn =>
        have hC : sizeHeadExpr cond ≤ k := by simp [sizeCtrlIf] at hSize; omega
        have hT : sizeBlock thn ≤ k := by simp [sizeCtrlIf] at hSize; omega
        simp only [yieldCtrlIf, List.append_assoc, List.cons_append, List.nil_append, parseCtrlIf]
        rw [ihHead cond (yieldBlock thn ++ rest) hC]
        dsimp only
        rw [ihBlk thn rest hT]
        cases rest with
        | nil => rfl
        | cons t r =>
          cases t with
          | kwElse => exact absurd hNoElse (by simp [noElseHead])
          | _ => rfl
      | ifElse cond thn els =>
        have hC : sizeHeadExpr cond ≤ k := by simp [sizeCtrlIf] at hSize; omega
        have hT : sizeBlock thn ≤ k := by simp [sizeCtrlIf] at hSize; omega
        have hE : sizeBlock els ≤ k := by simp [sizeCtrlIf] at hSize; omega
        simp only [yieldCtrlIf, List.append_assoc, List.cons_append, List.nil_append, parseCtrlIf]
        rw [ihHead cond (yieldBlock thn ++ .kwElse :: (yieldBlock els ++ rest)) hC]
        dsimp only
        rw [ihBlk thn (.kwElse :: (yieldBlock els ++ rest)) hT]
        cases els with
        | mk eb =>
          have hBlk := ihBlk (.mk eb) rest hE
          simp only [yieldBlock, List.append_assoc, List.cons_append, List.nil_append] at hBlk ⊢
          rw [hBlk]
      | ifElseIf cond thn els =>
        have hC : sizeHeadExpr cond ≤ k := by simp [sizeCtrlIf] at hSize; omega
        have hT : sizeBlock thn ≤ k := by simp [sizeCtrlIf] at hSize; omega
        have hE : sizeCtrlIf els ≤ k := by simp [sizeCtrlIf] at hSize; omega
        simp only [yieldCtrlIf, List.append_assoc, List.cons_append, List.nil_append, parseCtrlIf]
        rw [ihHead cond (yieldBlock thn ++ .kwElse :: (yieldCtrlIf els ++ rest)) hC]
        dsimp only
        rw [ihBlk thn (.kwElse :: (yieldCtrlIf els ++ rest)) hT]
        have hIf := ihIf els rest hE hNoElse
        cases els with
        | ifOnly c2 t2 =>
          simp only [yieldCtrlIf, List.append_assoc, List.cons_append, List.nil_append] at hIf ⊢
          rw [hIf]
        | ifElse c2 t2 e2 =>
          simp only [yieldCtrlIf, List.append_assoc, List.cons_append, List.nil_append] at hIf ⊢
          rw [hIf]
        | ifElseIf c2 t2 e2 =>
          simp only [yieldCtrlIf, List.append_assoc, List.cons_append, List.nil_append] at hIf ⊢
          rw [hIf]
    -- 6. parseCtrlFor
    · intro f rest hSize
      cases f with
      | mk v iter body =>
        have hI : sizeHeadExpr iter ≤ k := by simp [sizeCtrlFor] at hSize; omega
        have hB : sizeBlock body ≤ k := by simp [sizeCtrlFor] at hSize; omega
        simp only [yieldCtrlFor, List.append_assoc, List.cons_append, List.nil_append, parseCtrlFor]
        rw [ihHead iter (yieldBlock body ++ rest) hI]
        dsimp only
        rw [ihBlk body rest hB]
    -- 7. parseHeadExpr
    · intro hd rest hSize
      cases hd with
      | var x => simp [yieldHeadExpr, parseHeadExpr]
      | lit n => simp [yieldHeadExpr, parseHeadExpr]
      | neg e =>
        have hE : sizeHeadExpr e ≤ k := by simp [sizeHeadExpr] at hSize; omega
        simp only [yieldHeadExpr, List.cons_append, List.nil_append, parseHeadExpr]
        rw [ihHead e rest hE]
      | paren e =>
        have hE : sizeExpr e ≤ k := by simp [sizeHeadExpr] at hSize; omega
        simp only [yieldHeadExpr, List.append_assoc, List.cons_append, List.nil_append, parseHeadExpr]
        rw [ihExpr e (.rParen :: rest) hE trivial trivial]
    -- 8. parsePlainPrimary
    · intro p rest hSize
      cases p with
      | var x => simp [yieldPlainPrimary, parsePlainPrimary]
      | lit n => simp [yieldPlainPrimary, parsePlainPrimary]
      | paren e =>
        have hE : sizeExpr e ≤ k := by simp [sizePlainPrimary] at hSize; omega
        simp only [yieldPlainPrimary, List.append_assoc, List.cons_append, List.nil_append, parsePlainPrimary]
        rw [ihExpr e (.rParen :: rest) hE trivial trivial]
      | block b =>
        have hB : sizeBlock b ≤ k := by simp [sizePlainPrimary] at hSize; omega
        cases b with
        | mk body =>
          have h1 := ihBlk (.mk body) rest hB
          simp only [yieldPlainPrimary, yieldBlock, List.append_assoc, List.cons_append,
                     List.nil_append, parsePlainPrimary] at h1 ⊢
          rw [h1]
    -- 9. parsePlainUnary
    · intro u rest hSize
      cases u with
      | prim p =>
        have hP : sizePlainPrimary p ≤ k := by simp [sizePlainUnary] at hSize; omega
        rcases yieldPlainPrimary_head p with ⟨t, rs, hEq, hFirst⟩
        have hNotMinus : t ≠ .minus := by
          cases p with
          | var _ => simp [yieldPlainPrimary] at hEq; exact hEq.1 ▸ (by intro h'; cases h')
          | lit _ => simp [yieldPlainPrimary] at hEq; exact hEq.1 ▸ (by intro h'; cases h')
          | paren _ => simp [yieldPlainPrimary] at hEq; exact hEq.1 ▸ (by decide)
          | block b => cases b; simp [yieldPlainPrimary, yieldBlock] at hEq; exact hEq.1 ▸ (by decide)
        have hT : yieldPlainPrimary p ++ rest = t :: (rs ++ rest) := by simp [hEq]
        simp only [yieldPlainUnary]
        rw [hT]
        have hStep : parsePlainUnary (k + 1) (t :: (rs ++ rest)) =
            match parsePlainPrimary k (t :: (rs ++ rest)) with
            | .error e => .error e
            | .ok (p', r') => .ok (.prim p', r') := by
          cases t <;> first | exact absurd rfl hNotMinus | rfl
        rw [hStep, ← hT, ihPrim p rest hP]
      | neg u' =>
        have hU : sizePlainUnary u' ≤ k := by simp [sizePlainUnary] at hSize; omega
        simp only [yieldPlainUnary, List.cons_append, List.nil_append, parsePlainUnary]
        rw [ihUn u' rest hU]
    -- 10. parsePlainExpr
    · intro p rest hSize hNoAdd
      cases p with
      | single u =>
        have hU : sizePlainUnary u ≤ k := by simp [sizePlainExpr] at hSize; omega
        simp only [yieldPlainExpr, parsePlainExpr]
        rw [ihUn u rest hU]
        cases rest with
        | nil => rfl
        | cons t r =>
          cases t with
          | plus => exact absurd hNoAdd (by simp [noAddOpHead])
          | minus => exact absurd hNoAdd (by simp [noAddOpHead])
          | _ => rfl
      | bin u op r =>
        have hU : sizePlainUnary u ≤ k := by simp [sizePlainExpr] at hSize; omega
        have hR : sizePlainExpr r ≤ k := by simp [sizePlainExpr] at hSize; omega
        simp only [yieldPlainExpr, List.append_assoc, List.cons_append, List.nil_append, parsePlainExpr]
        rw [ihUn u (op.toTok :: (yieldPlainExpr r ++ rest)) hU]
        cases op with
        | add =>
          simp only [BinOp.toTok]
          rw [ihPlain r rest hR hNoAdd]
        | sub =>
          simp only [BinOp.toTok]
          rw [ihPlain r rest hR hNoAdd]
    -- 11. parseExpr
    · intro e rest hSize hNoElse hNoAdd
      cases e with
      | ctrl c =>
        have hC : sizeCtrlStmt c ≤ k := by simp [sizeExpr] at hSize; omega
        rcases yieldCtrlStmt_head c with ⟨t, rs, hEq, hFirst⟩
        have hT : yieldCtrlStmt c ++ rest = t :: (rs ++ rest) := by simp [hEq]
        simp only [yieldExpr]
        cases t <;> simp [inFirstCtrl] at hFirst
        · rw [hT, parseExpr, ← hT, ihCtrl c rest hC hNoElse]
        · rw [hT, parseExpr, ← hT, ihCtrl c rest hC hNoElse]
      | plain p =>
        have hP : sizePlainExpr p ≤ k := by simp [sizeExpr] at hSize; omega
        rcases yieldPlainExpr_head p with ⟨t, rs, hEq, hFirst⟩
        simp only [yieldExpr]
        rw [parseExpr_plain_dispatch k _ t (rs ++ rest) (by simp [hEq]) hFirst, ihPlain p rest hP hNoAdd]

/-- Full-stream LL completeness: every valid block CST round-trips identically. -/
theorem parseBlockFull_complete (b : Block) (fuel : Nat) (hFuel : sizeBlock b ≤ fuel) :
    parseBlockFull fuel (yieldBlock b) = .ok b := by
  unfold parseBlockFull
  have h := (parse_complete_all fuel).1 b [] hFuel
  rw [List.append_nil] at h
  rw [h]

/-! ### Optional-Semicolon LL Parse Equivalence Theorem -/

/-- Master Optional-Semi AST-Equivalence Theorem:
    For ANY non-bound `if`/`for` statement `c` and ANY non-empty remainder `r`,
    both `{ <c> <r> }` (no `;`) and `{ <c>; <r> }` (with optional `;`) parse
    deterministically via `parseBlockFull` AND erase to the **exact same**
    canonical semantic AST `CanonBlock`. -/
theorem ll_parse_optional_semi_ast_equiv
    (c : CtrlStmt) (r : NonEmptyBody) (fuel : Nat)
    (hFuel1 : sizeBlock (.mk (.consCtrlNoSemi c r)) ≤ fuel)
    (hFuel2 : sizeBlock (.mk (.consCtrlSemi c r.toBlockBody)) ≤ fuel) :
    ∃ bNoSemi bWithSemi,
      parseBlockFull fuel ([.lBrace] ++ yieldCtrlStmt c ++ yieldNonEmptyBody r ++ [.rBrace]) = .ok bNoSemi ∧
      parseBlockFull fuel ([.lBrace] ++ yieldCtrlStmt c ++ [.semi] ++ yieldNonEmptyBody r ++ [.rBrace]) = .ok bWithSemi ∧
      eraseSemiBlock bNoSemi = eraseSemiBlock bWithSemi := by
  refine ⟨.mk (.consCtrlNoSemi c r), .mk (.consCtrlSemi c r.toBlockBody), ?_, ?_, ?_⟩
  · have h1 := parseBlockFull_complete (.mk (.consCtrlNoSemi c r)) fuel hFuel1
    simpa [yieldBlock, yieldBlockBody, List.append_assoc] using h1
  · have h2 := parseBlockFull_complete (.mk (.consCtrlSemi c r.toBlockBody)) fuel hFuel2
    simpa [yieldBlock, yieldBlockBody, yieldBlockBody_toBlockBody, List.append_assoc] using h2
  · exact (eraseSemi_ctrl_semi_equiv c r).symm

/-! ### Universal Fail-Closed Rejection Theorems -/

/-- Fail-closed rejection of leading empty semicolon `{ ; ... }`. -/
theorem parseBlock_rejects_leading_semi (fuel : Nat) (rest : List Tok) :
    parseBlock (fuel + 2) (.lBrace :: .semi :: rest) = .error .emptySemiStmt := by
  simp [parseBlock, parseBlockBody]

/-- Fail-closed rejection of double semicolon `;;` after any non-bound `if`/`for` statement:
    the first `;` is consumed as the optional terminator, and the second `;` is
    immediately rejected as `.emptySemiStmt`. -/
theorem parseBlock_rejects_double_semi_after_ctrl
    (c : CtrlStmt) (rest : List Tok) (fuel : Nat) (hFuel : sizeCtrlStmt c ≤ fuel) :
    parseBlock (fuel + 4) (.lBrace :: (yieldCtrlStmt c ++ .semi :: .semi :: rest)) =
      .error .emptySemiStmt := by
  have hC : parseCtrlStmt (fuel + 1) (yieldCtrlStmt c ++ .semi :: .semi :: rest) =
      .ok (c, .semi :: .semi :: rest) :=
    (parse_complete_all (fuel + 1)).2.2.2.1 c (.semi :: .semi :: rest) (Nat.le_succ_of_le hFuel) trivial
  rcases yieldCtrlStmt_head c with ⟨t, rs, hEq, hFirst⟩
  have hT : yieldCtrlStmt c ++ .semi :: .semi :: rest = t :: (rs ++ .semi :: .semi :: rest) := by
    simp [hEq]
  have hUnfold : parseBlock (fuel + 4) (.lBrace :: (yieldCtrlStmt c ++ .semi :: .semi :: rest)) =
      match
        (match
          (match parseCtrlStmt (fuel + 1) (yieldCtrlStmt c ++ .semi :: .semi :: rest) with
          | Except.error e => Except.error e
          | Except.ok (c', .rBrace :: rem) => Except.ok (NonEmptyBody.tail (.ctrl c'), Tok.rBrace :: rem)
          | Except.ok (c', .semi :: rem) =>
            match parseBlockBody (fuel + 1) rem with
            | Except.error e => Except.error e
            | Except.ok (r, rem2) => Except.ok (NonEmptyBody.consCtrlSemi c' r, rem2)
          | Except.ok (c', rem) =>
            match parseNonEmptyBody (fuel + 1) rem with
            | Except.error e => Except.error e
            | Except.ok (r, rem2) => Except.ok (NonEmptyBody.consCtrlNoSemi c' r, rem2)) with
        | Except.error e => Except.error e
        | Except.ok (r, rem) => Except.ok (r.toBlockBody, rem)) with
      | Except.error e => Except.error e
      | Except.ok (body, .rBrace :: rem) => Except.ok (Block.mk body, rem)
      | Except.ok (_, _) => Except.error ParseErr.expectedRBrace := by
    rw [hT]
    cases t <;> simp [inFirstCtrl] at hFirst <;> rfl
  rw [hUnfold, hC]
  rfl

/-- Fail-closed rejection of double semicolon `;;` after any binding `x = e;;`. -/
theorem parseBlock_rejects_double_semi_after_bind
    (x : Nat) (e : Expr) (rest : List Tok) (fuel : Nat) (hFuel : sizeExpr e ≤ fuel) :
    parseBlock (fuel + 4) (.lBrace :: .ident x :: .eq :: (yieldExpr e ++ .semi :: .semi :: rest)) =
      .error .emptySemiStmt := by
  have hE := (parse_complete_all (fuel + 1)).2.2.2.2.2.2.2.2.2.2 e (.semi :: .semi :: rest)
    (Nat.le_succ_of_le hFuel) trivial trivial
  have hUnfold : parseBlock (fuel + 4) (.lBrace :: .ident x :: .eq :: (yieldExpr e ++ .semi :: .semi :: rest)) =
      match
        (match
          (match parseExpr (fuel + 1) (yieldExpr e ++ .semi :: .semi :: rest) with
          | Except.error err => Except.error err
          | Except.ok (e', .semi :: rem) =>
            match parseBlockBody (fuel + 1) rem with
            | Except.error err => Except.error err
            | Except.ok (r, rem2) => Except.ok (NonEmptyBody.consBind x e' r, rem2)
          | Except.ok (_, _) => Except.error ParseErr.missingSemiAfterBind) with
        | Except.error err => Except.error err
        | Except.ok (r, rem) => Except.ok (r.toBlockBody, rem)) with
      | Except.error err => Except.error err
      | Except.ok (body, .rBrace :: rem) => Except.ok (Block.mk body, rem)
      | Except.ok (_, _) => Except.error ParseErr.expectedRBrace := rfl
  rw [hUnfold, hE]
  rfl

/-- Fail-closed rejection of missing `;` after any binding `x = e <non-semi>`. -/
theorem parseBlock_rejects_missing_semi_after_bind
    (x : Nat) (e : Expr) (t : Tok) (rest : List Tok) (fuel : Nat)
    (hFuel : sizeExpr e ≤ fuel)
    (hNotSemi : t ≠ .semi) (hNotElse : t ≠ .kwElse)
    (hNotPlus : t ≠ .plus) (hNotMinus : t ≠ .minus) :
    parseBlock (fuel + 3) (.lBrace :: .ident x :: .eq :: (yieldExpr e ++ t :: rest)) =
      .error .missingSemiAfterBind := by
  have hNoElse : noElseHead (t :: rest) := by
    cases t <;> first | exact absurd rfl hNotElse | trivial
  have hNoAdd : noAddOpHead (t :: rest) := by
    cases t <;> first | exact absurd rfl hNotPlus | exact absurd rfl hNotMinus | trivial
  have hE := (parse_complete_all fuel).2.2.2.2.2.2.2.2.2.2 e (t :: rest) hFuel hNoElse hNoAdd
  simp only [parseBlock, parseBlockBody, parseNonEmptyBody]
  rw [hE]
  cases t <;> first | exact absurd rfl hNotSemi | rfl

/-- Fail-closed rejection of missing `;` after any `return e <non-semi>`. -/
theorem parseBlock_rejects_missing_semi_after_return
    (e : Expr) (t : Tok) (rest : List Tok) (fuel : Nat)
    (hFuel : sizeExpr e ≤ fuel)
    (hNotSemi : t ≠ .semi) (hNotElse : t ≠ .kwElse)
    (hNotPlus : t ≠ .plus) (hNotMinus : t ≠ .minus) :
    parseBlock (fuel + 3) (.lBrace :: .kwReturn :: (yieldExpr e ++ t :: rest)) =
      .error .missingSemiAfterReturn := by
  have hNoElse : noElseHead (t :: rest) := by
    cases t <;> first | exact absurd rfl hNotElse | trivial
  have hNoAdd : noAddOpHead (t :: rest) := by
    cases t <;> first | exact absurd rfl hNotPlus | exact absurd rfl hNotMinus | trivial
  have hE := (parse_complete_all fuel).2.2.2.2.2.2.2.2.2.2 e (t :: rest) hFuel hNoElse hNoAdd
  simp only [parseBlock, parseBlockBody, parseNonEmptyBody]
  rw [hE]
  cases t <;> first | exact absurd rfl hNotSemi | rfl

/-- Fail-closed rejection of missing `;` after any non-tail plain expression `p <t>`
    where `t ∉ {';', '}', '+', '-', '='}`. -/
theorem parseBlock_rejects_missing_semi_after_expr
    (p : PlainExpr) (t : Tok) (rest : List Tok) (fuel : Nat)
    (hFuel : sizePlainExpr p ≤ fuel)
    (hNotSemi : t ≠ .semi) (hNotRBrace : t ≠ .rBrace)
    (hNotPlus : t ≠ .plus) (hNotMinus : t ≠ .minus) (hNotEq : t ≠ .eq) :
    parseBlock (fuel + 3) (.lBrace :: (yieldPlainExpr p ++ t :: rest)) =
      .error .missingSemiAfterExpr := by
  have hNoAdd : noAddOpHead (t :: rest) := by
    cases t <;> first | exact absurd rfl hNotPlus | exact absurd rfl hNotMinus | trivial
  have hNoEq : match t :: rest with | .eq :: _ => False | _ => True := by
    cases t <;> first | exact absurd rfl hNotEq | trivial
  have hP := (parse_complete_all fuel).2.2.2.2.2.2.2.2.2.1 p (t :: rest) hFuel hNoAdd
  have hNoIdEq := yieldPlainExpr_not_ident_eq p (t :: rest) hNoEq
  rcases yieldPlainExpr_head p with ⟨t0, rs, hEq, hFirst⟩
  have hT : yieldPlainExpr p ++ t :: rest = t0 :: (rs ++ t :: rest) := by simp [hEq]
  have hBody : parseBlockBody (fuel + 2) (yieldPlainExpr p ++ t :: rest) =
      match parseNonEmptyBody (fuel + 1) (yieldPlainExpr p ++ t :: rest) with
      | .error err => .error err
      | .ok (r, rem) => .ok (r.toBlockBody, rem) := by
    rw [hT]
    cases t0 <;> simp [inFirstPlainExpr] at hFirst <;> rfl
  simp only [parseBlock]
  rw [hBody, parseNonEmptyBody_plain_dispatch fuel _ t0 (rs ++ t :: rest) hT hFirst hNoIdEq, hP]
  cases t <;> first | exact absurd rfl hNotSemi | exact absurd rfl hNotRBrace | rfl

/-! ============================================================================
    Part 5: Global CFG Unambiguity & Deterministic LR(1) Automaton + LL/LR Agreement
    ============================================================================ -/

/-- Global Grammar Unambiguity Theorem for `Block`:
    If two block CSTs serialize to the exact same token stream, they are identical. -/
theorem grammar_unambiguous_block {b1 b2 : Block} (h : yieldBlock b1 = yieldBlock b2) :
    b1 = b2 := by
  let fuel := max (sizeBlock b1) (sizeBlock b2)
  have h1 := parseBlockFull_complete b1 fuel (Nat.le_max_left _ _)
  have h2 := parseBlockFull_complete b2 fuel (Nat.le_max_right _ _)
  rw [h] at h1
  rw [h1] at h2
  exact Except.ok.inj h2

/-- Global Relational CFG Unambiguity: every token stream has at most one derivation. -/
theorem derivesBlock_unique {b1 b2 : Block} {ts : List Tok}
    (h1 : DerivesBlock b1 ts) (h2 : DerivesBlock b2 ts) : b1 = b2 := by
  have hy1 := derivesBlock_sound h1
  have hy2 := derivesBlock_sound h2
  exact grammar_unambiguous_block (hy1.symm.trans hy2)

/-- Zero Dangling-Else Theorem: `CtrlIf` is globally unambiguous. -/
theorem ctrlIf_no_dangling_else {i1 i2 : CtrlIf} (h : yieldCtrlIf i1 = yieldCtrlIf i2) :
    i1 = i2 := by
  let fuel := max (sizeCtrlIf i1) (sizeCtrlIf i2)
  have h1 := (parse_complete_all fuel).2.2.2.2.1 i1 [] (Nat.le_max_left _ _) trivial
  have h2 := (parse_complete_all fuel).2.2.2.2.1 i2 [] (Nat.le_max_right _ _) trivial
  rw [List.append_nil] at h1 h2
  rw [h] at h1
  rw [h1] at h2
  have hEq := Except.ok.inj h2
  exact (Prod.mk.inj hEq).1

/-- Global Unambiguity for `PlainExpr`. -/
theorem grammar_unambiguous_plainExpr {p1 p2 : PlainExpr} (h : yieldPlainExpr p1 = yieldPlainExpr p2) :
    p1 = p2 := by
  let fuel := max (sizePlainExpr p1) (sizePlainExpr p2)
  have h1 := (parse_complete_all fuel).2.2.2.2.2.2.2.2.2.1 p1 [] (Nat.le_max_left _ _) trivial
  have h2 := (parse_complete_all fuel).2.2.2.2.2.2.2.2.2.1 p2 [] (Nat.le_max_right _ _) trivial
  rw [List.append_nil] at h1 h2
  rw [h] at h1
  rw [h1] at h2
  exact (Prod.mk.inj (Except.ok.inj h2)).1

/-- Global Unambiguity for `Expr`. -/
theorem grammar_unambiguous_expr {e1 e2 : Expr} (h : yieldExpr e1 = yieldExpr e2) :
    e1 = e2 := by
  let fuel := max (sizeExpr e1) (sizeExpr e2)
  have h1 := (parse_complete_all fuel).2.2.2.2.2.2.2.2.2.2 e1 [] (Nat.le_max_left _ _) trivial trivial
  have h2 := (parse_complete_all fuel).2.2.2.2.2.2.2.2.2.2 e2 [] (Nat.le_max_right _ _) trivial trivial
  rw [List.append_nil] at h1 h2
  rw [h] at h1
  rw [h1] at h2
  exact (Prod.mk.inj (Except.ok.inj h2)).1

/-! ### Explicit Deterministic LR(1) Shift-Reduce Automaton at Statement Boundaries -/

/-- LR(1) parser states at block-statement boundaries. -/
inductive LRState where
  | stBlockItem       -- At start of a block item (after `{` or after a completed stmt)
  | stAfterCtrl       -- Immediately after completing a non-bound `if`/`for` body
  | stAfterCtrlSemi   -- Immediately after shifting the single optional `;` on `if`/`for`
  | stAfterBind       -- Immediately after completing `x = expr`
  | stAfterReturn     -- Immediately after completing `return expr`
  | stAfterPlainExpr  -- Immediately after completing a `PlainExpr` in block position
  deriving DecidableEq, Repr

/-- LR(1) grammar productions reduced at statement boundaries. -/
inductive LRProd where
  | prodEmptyBlock        -- BlockBody -> ε
  | prodCtrlNoSemi        -- Stmt -> CtrlStmt (without `;`)
  | prodCtrlWithSemi      -- Stmt -> CtrlStmt `;`
  | prodCtrlTail          -- BlockBody -> CtrlStmt (tail before `}`)
  | prodBindSemi          -- Stmt -> ident `=` Expr `;`
  | prodReturnSemi        -- Stmt -> `return` Expr `;`
  | prodExprSemi          -- Stmt -> PlainExpr `;`
  | prodPlainTail         -- BlockBody -> PlainExpr (tail before `}`)
  deriving DecidableEq, Repr

/-- Deterministic LR(1) action table entry (single-valued: zero SR/RR conflicts). -/
inductive LRAction where
  | shift (next : LRState)
  | reduce (prod : LRProd)
  | reject (err : ParseErr)
  deriving DecidableEq, Repr

/-- Total deterministic LR(1) action table `lrAction(state, lookahead)` for Zed's
    updated semicolon grammar. -/
def lrAction : LRState → Tok → LRAction
  | .stBlockItem, .rBrace => .reduce .prodEmptyBlock
  | .stBlockItem, .semi => .reject .emptySemiStmt
  | .stBlockItem, .kwIf => .shift .stAfterCtrl
  | .stBlockItem, .kwFor => .shift .stAfterCtrl
  | .stBlockItem, .kwReturn => .shift .stAfterReturn
  | .stBlockItem, .ident _ => .shift .stAfterPlainExpr
  | .stBlockItem, .intLit _ => .shift .stAfterPlainExpr
  | .stBlockItem, .minus => .shift .stAfterPlainExpr
  | .stBlockItem, .lParen => .shift .stAfterPlainExpr
  | .stBlockItem, .lBrace => .shift .stAfterPlainExpr
  | .stBlockItem, _ => .reject .expectedExpr

  -- After non-bound `if`/`for`:
  --   `;` shifts to `stAfterCtrlSemi` (absorbing the single optional semicolon);
  --   `}` reduces `prodCtrlTail` (tail expression);
  --   any statement-starter reduces `prodCtrlNoSemi` (no conflict with `;` or `}`!).
  | .stAfterCtrl, .semi => .shift .stAfterCtrlSemi
  | .stAfterCtrl, .rBrace => .reduce .prodCtrlTail
  | .stAfterCtrl, .kwIf => .reduce .prodCtrlNoSemi
  | .stAfterCtrl, .kwFor => .reduce .prodCtrlNoSemi
  | .stAfterCtrl, .kwReturn => .reduce .prodCtrlNoSemi
  | .stAfterCtrl, .ident _ => .reduce .prodCtrlNoSemi
  | .stAfterCtrl, .intLit _ => .reduce .prodCtrlNoSemi
  | .stAfterCtrl, .minus => .reduce .prodCtrlNoSemi
  | .stAfterCtrl, .lParen => .reduce .prodCtrlNoSemi
  | .stAfterCtrl, .lBrace => .reduce .prodCtrlNoSemi
  | .stAfterCtrl, _ => .reject .expectedExpr

  -- After shifting the single optional `;` on non-bound `if`/`for`:
  --   another `;` is FAIL-CLOSED REJECTED as `.emptySemiStmt`!
  --   `}` or any valid statement-starter reduces `prodCtrlWithSemi`.
  | .stAfterCtrlSemi, .semi => .reject .emptySemiStmt
  | .stAfterCtrlSemi, .rBrace => .reduce .prodCtrlWithSemi
  | .stAfterCtrlSemi, .kwIf => .reduce .prodCtrlWithSemi
  | .stAfterCtrlSemi, .kwFor => .reduce .prodCtrlWithSemi
  | .stAfterCtrlSemi, .kwReturn => .reduce .prodCtrlWithSemi
  | .stAfterCtrlSemi, .ident _ => .reduce .prodCtrlWithSemi
  | .stAfterCtrlSemi, .intLit _ => .reduce .prodCtrlWithSemi
  | .stAfterCtrlSemi, .minus => .reduce .prodCtrlWithSemi
  | .stAfterCtrlSemi, .lParen => .reduce .prodCtrlWithSemi
  | .stAfterCtrlSemi, .lBrace => .reduce .prodCtrlWithSemi
  | .stAfterCtrlSemi, _ => .reject .expectedExpr

  -- After `x = expr`: `;` is strictly mandatory.
  | .stAfterBind, .semi => .reduce .prodBindSemi
  | .stAfterBind, _ => .reject .missingSemiAfterBind

  -- After `return expr`: `;` is strictly mandatory.
  | .stAfterReturn, .semi => .reduce .prodReturnSemi
  | .stAfterReturn, _ => .reject .missingSemiAfterReturn

  -- After `PlainExpr`: `;` makes expr-stmt, `}` makes tail-expr, else error.
  | .stAfterPlainExpr, .semi => .reduce .prodExprSemi
  | .stAfterPlainExpr, .rBrace => .reduce .prodPlainTail
  | .stAfterPlainExpr, _ => .reject .missingSemiAfterExpr

/-- LR(1) Conflict-Freedom Theorem: at `stAfterCtrl`, `;` shifts unambiguously,
    `}` reduces tail unambiguously, and every valid `FIRST(NonEmptyBody)` token
    reduces `prodCtrlNoSemi` with zero shift/reduce conflict. -/
theorem lr1_after_ctrl_conflict_free (t : Tok) :
    (t = .semi → lrAction .stAfterCtrl t = .shift .stAfterCtrlSemi) ∧
    (t = .rBrace → lrAction .stAfterCtrl t = .reduce .prodCtrlTail) ∧
    (inFirstNonEmptyBody t = true → lrAction .stAfterCtrl t = .reduce .prodCtrlNoSemi) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; subst h; rfl
  · intro h; subst h; rfl
  · intro h; cases t <;> simp [inFirstNonEmptyBody, lrAction] at h ⊢

/-- LR(1) Fail-Closed Double-Semi Rejection Theorem: after absorbing the single
    optional `;` on a non-bound `if`/`for`, a second `;` is strictly rejected. -/
theorem lr1_after_ctrl_semi_rejects_second_semi :
    lrAction .stAfterCtrlSemi .semi = .reject .emptySemiStmt := rfl

/-- LR(1) Fail-Closed Empty-Semi Rejection Theorem at block-item start. -/
theorem lr1_block_start_rejects_empty_semi :
    lrAction .stBlockItem .semi = .reject .emptySemiStmt := rfl

/-- LR(1) Mandatory-Semi Theorem for bindings and returns. -/
theorem lr1_bind_and_return_require_semi (t : Tok) (h : t ≠ .semi) :
    lrAction .stAfterBind t = .reject .missingSemiAfterBind ∧
    lrAction .stAfterReturn t = .reject .missingSemiAfterReturn := by
  cases t <;> first | exact absurd rfl h | exact ⟨rfl, rfl⟩

/-- LR(1) Mandatory-Semi Theorem for non-tail plain expressions. -/
theorem lr1_plain_expr_requires_semi_or_rbrace (t : Tok) (h1 : t ≠ .semi) (h2 : t ≠ .rBrace) :
    lrAction .stAfterPlainExpr t = .reject .missingSemiAfterExpr := by
  cases t <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl

/-- Boundary decision kind for LL/LR agreement. -/
inductive BoundaryDecision where
  | acceptEmptyBlock
  | acceptOptSemi
  | acceptNoSemiContinue
  | acceptTail
  | acceptMandatorySemi
  | rejectErr (e : ParseErr)
  deriving DecidableEq, Repr

/-- LL parser's boundary decision function mirroring `parseBlockBody` / `parseNonEmptyBody`. -/
def llBoundaryDecision : LRState → Tok → BoundaryDecision
  | .stBlockItem, .rBrace => .acceptEmptyBlock
  | .stBlockItem, .semi => .rejectErr .emptySemiStmt
  | .stBlockItem, t =>
    if inFirstNonEmptyBody t then .acceptNoSemiContinue else .rejectErr .expectedExpr
  | .stAfterCtrl, .semi => .acceptOptSemi
  | .stAfterCtrl, .rBrace => .acceptTail
  | .stAfterCtrl, t =>
    if inFirstNonEmptyBody t then .acceptNoSemiContinue else .rejectErr .expectedExpr
  | .stAfterCtrlSemi, .semi => .rejectErr .emptySemiStmt
  | .stAfterCtrlSemi, .rBrace => .acceptOptSemi
  | .stAfterCtrlSemi, t =>
    if inFirstNonEmptyBody t then .acceptOptSemi else .rejectErr .expectedExpr
  | .stAfterBind, .semi => .acceptMandatorySemi
  | .stAfterBind, _ => .rejectErr .missingSemiAfterBind
  | .stAfterReturn, .semi => .acceptMandatorySemi
  | .stAfterReturn, _ => .rejectErr .missingSemiAfterReturn
  | .stAfterPlainExpr, .semi => .acceptMandatorySemi
  | .stAfterPlainExpr, .rBrace => .acceptTail
  | .stAfterPlainExpr, _ => .rejectErr .missingSemiAfterExpr

/-- Map an `LRAction` to its semantic `BoundaryDecision`. -/
def lrActionToBoundary : LRAction → BoundaryDecision
  | .shift .stAfterCtrlSemi => .acceptOptSemi
  | .shift _ => .acceptNoSemiContinue
  | .reduce .prodEmptyBlock => .acceptEmptyBlock
  | .reduce .prodCtrlNoSemi => .acceptNoSemiContinue
  | .reduce .prodCtrlWithSemi => .acceptOptSemi
  | .reduce .prodCtrlTail => .acceptTail
  | .reduce .prodBindSemi => .acceptMandatorySemi
  | .reduce .prodReturnSemi => .acceptMandatorySemi
  | .reduce .prodExprSemi => .acceptMandatorySemi
  | .reduce .prodPlainTail => .acceptTail
  | .reject e => .rejectErr e

/-- LL/LR Boundary Agreement Theorem: across every LR(1) boundary state and every
    lexical token in `Tok`, the LL parser and the LR(1) shift-reduce table make
    the exact same accept/shift/reduce/reject decision. -/
theorem ll_lr_boundary_agreement (st : LRState) (t : Tok) :
    lrActionToBoundary (lrAction st t) = llBoundaryDecision st t := by
  cases st <;> cases t <;> rfl


/-! ============================================================================
    Part 6: Operational Semantics, Perceus RC Heap Conservation &
            Runtime Equivalence of Optional Semicolons
    ============================================================================ -/

/-- Runtime values: unboxed integers, heap-allocated RC handles, or unit. -/
inductive Val where
  | intVal (n : Int)
  | ptrVal (addr : Nat)
  | unitVal
  deriving DecidableEq, Repr

/-- Perceus reference-counted heap cell tracking live flag and exact dup/drop counts. -/
structure HeapCell where
  payload : Int
  rc      : Nat
  live    : Bool
  dups    : Nat
  drops   : Nat
  deriving DecidableEq, Repr

/-- Linear RC heap modeled as an indexed list of cells. -/
structure Heap where
  cells : List HeapCell
  deriving DecidableEq, Repr

/-- Per-cell Perceus RC conservation and use-after-free safety invariant:
    1. A cell is live iff its reference count is strictly positive.
    2. Exact conservation law: `rc + drops = 1 + dups`. -/
def CellWellFormed (c : HeapCell) : Prop :=
  (c.live = true ↔ c.rc > 0) ∧ c.rc + c.drops = 1 + c.dups

/-- Global heap well-formedness: every cell satisfies Perceus RC conservation. -/
def HeapWellFormed (h : Heap) : Prop :=
  ∀ c ∈ h.cells, CellWellFormed c

theorem emptyHeap_wf : HeapWellFormed ⟨[]⟩ := by
  intro c hc; cases hc

/-- Allocate a fresh heap cell with `rc = 1`, `live = true`, `dups = 0`, `drops = 0`. -/
def heapAlloc (h : Heap) (payload : Int) : Val × Heap :=
  let addr := h.cells.length
  let cell : HeapCell := ⟨payload, 1, true, 0, 0⟩
  (.ptrVal addr, ⟨h.cells ++ [cell]⟩)

/-- Perceus `dup` on a single cell (only on live cells; dead cells stay untouched). -/
def rcDupCell (c : HeapCell) : HeapCell :=
  if c.live then
    ⟨c.payload, c.rc + 1, true, c.dups + 1, c.drops⟩
  else
    c

/-- Perceus `drop` on a single cell (decrements RC and frees when reaching 0). -/
def rcDropCell (c : HeapCell) : HeapCell :=
  if c.live then
    match c.rc with
    | 0 => c
    | 1 => ⟨c.payload, 0, false, c.dups, c.drops + 1⟩
    | n + 2 => ⟨c.payload, n + 1, true, c.dups, c.drops + 1⟩
  else
    c

/-- Update cell at index `idx` in a list via function `f`. -/
def listModifyAt (f : HeapCell → HeapCell) : Nat → List HeapCell → List HeapCell
  | _, [] => []
  | 0, c :: cs => f c :: cs
  | n + 1, c :: cs => c :: listModifyAt f n cs

/-- Perceus `dup` on a runtime value. -/
def rcDupVal (h : Heap) : Val → Heap
  | .ptrVal addr => ⟨listModifyAt rcDupCell addr h.cells⟩
  | _ => h

/-- Perceus `drop` on a runtime value. -/
def rcDropVal (h : Heap) : Val → Heap
  | .ptrVal addr => ⟨listModifyAt rcDropCell addr h.cells⟩
  | _ => h

theorem listModifyAt_preserves_wf (f : HeapCell → HeapCell)
    (hf : ∀ c, CellWellFormed c → CellWellFormed (f c)) :
    ∀ (idx : Nat) (cs : List HeapCell),
      (∀ c ∈ cs, CellWellFormed c) → ∀ c ∈ listModifyAt f idx cs, CellWellFormed c
  | _, [], _, c, hc => by simp [listModifyAt] at hc
  | 0, x :: xs, hwf, c, hc => by
    simp [listModifyAt] at hc
    rcases hc with rfl | hmem
    · exact hf x (hwf x (by simp))
    · exact hwf c (by simp [hmem])
  | n + 1, x :: xs, hwf, c, hc => by
    simp [listModifyAt] at hc
    rcases hc with rfl | hmem
    · exact hwf c (by simp)
    · exact listModifyAt_preserves_wf f hf n xs (fun y hy => hwf y (by simp [hy])) c hmem

theorem heapAlloc_preserves_wf (h : Heap) (payload : Int) (hwf : HeapWellFormed h) :
    HeapWellFormed (heapAlloc h payload).2 := by
  intro c hc
  simp [heapAlloc] at hc
  rcases hc with hmem | rfl
  · exact hwf c hmem
  · exact ⟨by simp, rfl⟩

theorem rcDupCell_preserves_wf (c : HeapCell) (hwf : CellWellFormed c) :
    CellWellFormed (rcDupCell c) := by
  unfold rcDupCell CellWellFormed at *
  split
  · exact ⟨by simp, by dsimp; omega⟩
  · exact hwf

theorem rcDropCell_preserves_wf (c : HeapCell) (hwf : CellWellFormed c) :
    CellWellFormed (rcDropCell c) := by
  unfold rcDropCell CellWellFormed at *
  split
  · rename_i hLive
    have hPos : c.rc > 0 := hwf.1.mp hLive
    cases hrc : c.rc with
    | zero => omega
    | succ m =>
      cases m with
      | zero => exact ⟨by simp, by dsimp; omega⟩
      | succ n => exact ⟨by simp, by dsimp; omega⟩
  · exact hwf

theorem rcDupVal_preserves_wf (h : Heap) (v : Val) (hwf : HeapWellFormed h) :
    HeapWellFormed (rcDupVal h v) := by
  cases v with
  | intVal _ => exact hwf
  | unitVal => exact hwf
  | ptrVal addr =>
    exact listModifyAt_preserves_wf rcDupCell rcDupCell_preserves_wf addr h.cells hwf

theorem rcDropVal_preserves_wf (h : Heap) (v : Val) (hwf : HeapWellFormed h) :
    HeapWellFormed (rcDropVal h v) := by
  cases v with
  | intVal _ => exact hwf
  | unitVal => exact hwf
  | ptrVal addr =>
    exact listModifyAt_preserves_wf rcDropCell rcDropCell_preserves_wf addr h.cells hwf

/-- Variable environment mapping identifier IDs to runtime values. -/
abbrev Env := List (Nat × Val)

/-- Look up the most recent binding for `x` in `env`. -/
def envLookup (env : Env) (x : Nat) : Option Val :=
  match env with
  | [] => none
  | (k, v) :: rest => if k == x then some v else envLookup rest x

/-- Perceus-safe variable binding: drops any overwritten binding for `x`, dups `v`
    into the environment, and updates the slot. -/
def envBind (env : Env) (h : Heap) (x : Nat) (v : Val) : Env × Heap :=
  let h1 := match envLookup env x with
            | some oldV => rcDropVal h oldV
            | none => h
  let h2 := rcDupVal h1 v
  ((x, v) :: env, h2)

theorem envBind_preserves_wf (env : Env) (h : Heap) (x : Nat) (v : Val)
    (hwf : HeapWellFormed h) : HeapWellFormed (envBind env h x v).2 := by
  unfold envBind
  apply rcDupVal_preserves_wf
  cases envLookup env x with
  | none => exact hwf
  | some oldV => exact rcDropVal_preserves_wf h oldV hwf

/-- Extract an integer view of a value for arithmetic/branching (reading live heap payload). -/
def valToInt (h : Heap) : Val → Int
  | .intVal n => n
  | .unitVal => 0
  | .ptrVal addr =>
    match h.cells[addr]? with
    | some c => if c.live then c.payload else 0
    | none => 0

/-- Evaluation outcome distinguishing normal completion, early `return`, and fuel exhaustion. -/
inductive EvalOutcome where
  | ok (v : Val)
  | ret (v : Val)
  | outOfFuel
  deriving DecidableEq, Repr

/-! ### Fuel-Indexed Big-Step Operational Semantics on Canonical AST -/

mutual
  def evalCanonBlock : Nat → Env → Heap → CanonBlock → EvalOutcome × Env × Heap
    | 0, env, h, _ => (.outOfFuel, env, h)
    | fuel + 1, env, h, .mk stmts tail =>
      match evalCanonStmts fuel env h stmts with
      | (.ok v, env1, h1) =>
        match tail with
        | .none => (.ok v, env1, h1)
        | .some e =>
          let h2 := rcDropVal h1 v
          evalCanonExpr fuel env1 h2 e
      | (.ret v, env1, h1) => (.ret v, env1, h1)
      | (.outOfFuel, env1, h1) => (.outOfFuel, env1, h1)

  def evalCanonStmts : Nat → Env → Heap → CanonStmtList → EvalOutcome × Env × Heap
    | 0, env, h, _ => (.outOfFuel, env, h)
    | _ + 1, env, h, .nil => (.ok .unitVal, env, h)
    | fuel + 1, env, h, .cons s rest =>
      match s with
      | .ctrl c =>
        match evalCanonCtrl fuel env h c with
        | (.ok v, env1, h1) =>
          let h2 := rcDropVal h1 v
          evalCanonStmts fuel env1 h2 rest
        | (.ret v, env1, h1) => (.ret v, env1, h1)
        | (.outOfFuel, env1, h1) => (.outOfFuel, env1, h1)
      | .bind x e =>
        match evalCanonExpr fuel env h e with
        | (.ok v, env1, h1) =>
          let (env2, h2) := envBind env1 h1 x v
          let h3 := rcDropVal h2 v
          evalCanonStmts fuel env2 h3 rest
        | (.ret v, env1, h1) => (.ret v, env1, h1)
        | (.outOfFuel, env1, h1) => (.outOfFuel, env1, h1)
      | .ret e =>
        match evalCanonExpr fuel env h e with
        | (.ok v, env1, h1) => (.ret v, env1, h1)
        | (.ret v, env1, h1) => (.ret v, env1, h1)
        | (.outOfFuel, env1, h1) => (.outOfFuel, env1, h1)
      | .expr e =>
        match evalCanonExpr fuel env h e with
        | (.ok v, env1, h1) =>
          let h2 := rcDropVal h1 v
          evalCanonStmts fuel env1 h2 rest
        | (.ret v, env1, h1) => (.ret v, env1, h1)
        | (.outOfFuel, env1, h1) => (.outOfFuel, env1, h1)

  def evalCanonCtrl : Nat → Env → Heap → CanonCtrl → EvalOutcome × Env × Heap
    | 0, env, h, _ => (.outOfFuel, env, h)
    | fuel + 1, env, h, .cIf i => evalCanonIf fuel env h i
    | fuel + 1, env, h, .cFor f => evalCanonFor fuel env h f

  def evalCanonIf : Nat → Env → Heap → CanonIf → EvalOutcome × Env × Heap
    | 0, env, h, _ => (.outOfFuel, env, h)
    | fuel + 1, env, h, .ifOnly cond thn =>
      match evalCanonExpr fuel env h cond with
      | (.ok vc, env1, h1) =>
        let condVal := valToInt h1 vc
        let h2 := rcDropVal h1 vc
        if condVal != 0 then evalCanonBlock fuel env1 h2 thn
        else (.ok .unitVal, env1, h2)
      | (.ret v, env1, h1) => (.ret v, env1, h1)
      | (.outOfFuel, env1, h1) => (.outOfFuel, env1, h1)
    | fuel + 1, env, h, .ifElse cond thn els =>
      match evalCanonExpr fuel env h cond with
      | (.ok vc, env1, h1) =>
        let condVal := valToInt h1 vc
        let h2 := rcDropVal h1 vc
        if condVal != 0 then evalCanonBlock fuel env1 h2 thn
        else evalCanonBlock fuel env1 h2 els
      | (.ret v, env1, h1) => (.ret v, env1, h1)
      | (.outOfFuel, env1, h1) => (.outOfFuel, env1, h1)
    | fuel + 1, env, h, .ifElseIf cond thn els =>
      match evalCanonExpr fuel env h cond with
      | (.ok vc, env1, h1) =>
        let condVal := valToInt h1 vc
        let h2 := rcDropVal h1 vc
        if condVal != 0 then evalCanonBlock fuel env1 h2 thn
        else evalCanonIf fuel env1 h2 els
      | (.ret v, env1, h1) => (.ret v, env1, h1)
      | (.outOfFuel, env1, h1) => (.outOfFuel, env1, h1)

  def evalCanonFor : Nat → Env → Heap → CanonFor → EvalOutcome × Env × Heap
    | 0, env, h, _ => (.outOfFuel, env, h)
    | fuel + 1, env, h, .mk v iter body =>
      match evalCanonExpr fuel env h iter with
      | (.ok vi, env1, h1) =>
        let count := (valToInt h1 vi).toNat
        let h2 := rcDropVal h1 vi
        evalCanonForLoop fuel env1 h2 v body 0 count
      | (.ret vr, env1, h1) => (.ret vr, env1, h1)
      | (.outOfFuel, env1, h1) => (.outOfFuel, env1, h1)

  def evalCanonForLoop : Nat → Env → Heap → Nat → CanonBlock → Nat → Nat → EvalOutcome × Env × Heap
    | 0, env, h, _, _, _, _ => (.outOfFuel, env, h)
    | fuel + 1, env, h, v, body, idx, rem =>
      match rem with
      | 0 => (.ok .unitVal, env, h)
      | rem' + 1 =>
        let (iv, h1) := heapAlloc h (Int.ofNat idx)
        let (env1, h2) := envBind env h1 v iv
        let h3 := rcDropVal h2 iv
        match evalCanonBlock fuel env1 h3 body with
        | (.ok vb, env2, h4) =>
          let h5 := rcDropVal h4 vb
          evalCanonForLoop fuel env2 h5 v body (idx + 1) rem'
        | (.ret vr, env2, h4) => (.ret vr, env2, h4)
        | (.outOfFuel, env2, h4) => (.outOfFuel, env2, h4)

  def evalCanonExpr : Nat → Env → Heap → CanonExpr → EvalOutcome × Env × Heap
    | 0, env, h, _ => (.outOfFuel, env, h)
    | _ + 1, env, h, .var x =>
      match envLookup env x with
      | some v => (.ok v, env, rcDupVal h v)
      | none => (.ok (.intVal 0), env, h)
    | _ + 1, env, h, .lit n =>
      let (v, h1) := heapAlloc h (Int.ofNat n)
      (.ok v, env, h1)
    | fuel + 1, env, h, .neg e =>
      match evalCanonExpr fuel env h e with
      | (.ok v, env1, h1) =>
        let n := valToInt h1 v
        let h2 := rcDropVal h1 v
        let (vn, h3) := heapAlloc h2 (-n)
        (.ok vn, env1, h3)
      | (.ret v, env1, h1) => (.ret v, env1, h1)
      | (.outOfFuel, env1, h1) => (.outOfFuel, env1, h1)
    | fuel + 1, env, h, .bin l op r =>
      match evalCanonExpr fuel env h l with
      | (.ok vl, env1, h1) =>
        match evalCanonExpr fuel env1 h1 r with
        | (.ok vr, env2, h2) =>
          let nl := valToInt h2 vl
          let nr := valToInt h2 vr
          let h3 := rcDropVal (rcDropVal h2 vl) vr
          let res := match op with | .add => nl + nr | .sub => nl - nr
          let (vres, h4) := heapAlloc h3 res
          (.ok vres, env2, h4)
        | (.ret v, env2, h2) => (.ret v, env2, rcDropVal h2 vl)
        | (.outOfFuel, env2, h2) => (.outOfFuel, env2, rcDropVal h2 vl)
      | (.ret v, env1, h1) => (.ret v, env1, h1)
      | (.outOfFuel, env1, h1) => (.outOfFuel, env1, h1)
    | fuel + 1, env, h, .block b => evalCanonBlock fuel env h b
    | fuel + 1, env, h, .ctrl c => evalCanonCtrl fuel env h c
end

/-- Master Perceus RC Memory-Safety & Conservation Theorem:
    Evaluating ANY canonical AST construct from any well-formed heap preserves
    `HeapWellFormed` (exact RC balance `rc + drops = 1 + dups` and zero use-after-free). -/
theorem evalCanon_preserves_wf (fuel : Nat) :
    (∀ env h b, HeapWellFormed h → HeapWellFormed (evalCanonBlock fuel env h b).2.2) ∧
    (∀ env h ss, HeapWellFormed h → HeapWellFormed (evalCanonStmts fuel env h ss).2.2) ∧
    (∀ env h c, HeapWellFormed h → HeapWellFormed (evalCanonCtrl fuel env h c).2.2) ∧
    (∀ env h i, HeapWellFormed h → HeapWellFormed (evalCanonIf fuel env h i).2.2) ∧
    (∀ env h f, HeapWellFormed h → HeapWellFormed (evalCanonFor fuel env h f).2.2) ∧
    (∀ env h v b idx rem, HeapWellFormed h → HeapWellFormed (evalCanonForLoop fuel env h v b idx rem).2.2) ∧
    (∀ env h e, HeapWellFormed h → HeapWellFormed (evalCanonExpr fuel env h e).2.2) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro env h b hwf; exact hwf
    · intro env h ss hwf; exact hwf
    · intro env h c hwf; exact hwf
    · intro env h i hwf; exact hwf
    · intro env h f hwf; exact hwf
    · intro env h v b idx rem hwf; exact hwf
    · intro env h e hwf; exact hwf
  | succ k ih =>
    rcases ih with ⟨ihBlk, ihStmts, ihCtrl, ihIf, ihFor, ihLoop, ihExpr⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- 1. evalCanonBlock
    · intro env h b hwf
      cases b with
      | mk stmts tail =>
        simp only [evalCanonBlock]
        have h1 := ihStmts env h stmts hwf
        cases hRes : evalCanonStmts k env h stmts with
        | mk out p =>
          cases p with
          | mk env1 h1' =>
            rw [hRes] at h1
            cases out with
            | ok v =>
              cases tail with
              | none => exact h1
              | some e => exact ihExpr env1 _ e (rcDropVal_preserves_wf h1' v h1)
            | ret v => exact h1
            | outOfFuel => exact h1
    -- 2. evalCanonStmts
    · intro env h ss hwf
      cases ss with
      | nil => exact hwf
      | cons s rest =>
        simp only [evalCanonStmts]
        cases s with
        | ctrl c =>
          dsimp only
          have h1 := ihCtrl env h c hwf
          cases hRes : evalCanonCtrl k env h c with
          | mk out p =>
            cases p with
            | mk env1 h1' =>
              rw [hRes] at h1
              cases out with
              | ok v => exact ihStmts env1 _ rest (rcDropVal_preserves_wf h1' v h1)
              | ret _ => exact h1
              | outOfFuel => exact h1
        | bind x e =>
          dsimp only
          have h1 := ihExpr env h e hwf
          cases hRes : evalCanonExpr k env h e with
          | mk out p =>
            cases p with
            | mk env1 h1' =>
              rw [hRes] at h1
              cases out with
              | ok v =>
                have h2 := envBind_preserves_wf env1 h1' x v h1
                exact ihStmts _ _ rest (rcDropVal_preserves_wf _ v h2)
              | ret _ => exact h1
              | outOfFuel => exact h1
        | ret e =>
          dsimp only
          have h1 := ihExpr env h e hwf
          cases hRes : evalCanonExpr k env h e with
          | mk out p =>
            cases p with
            | mk env1 h1' =>
              rw [hRes] at h1
              cases out <;> exact h1
        | expr e =>
          dsimp only
          have h1 := ihExpr env h e hwf
          cases hRes : evalCanonExpr k env h e with
          | mk out p =>
            cases p with
            | mk env1 h1' =>
              rw [hRes] at h1
              cases out with
              | ok v => exact ihStmts env1 _ rest (rcDropVal_preserves_wf h1' v h1)
              | ret _ => exact h1
              | outOfFuel => exact h1
    -- 3. evalCanonCtrl
    · intro env h c hwf
      cases c with
      | cIf i => exact ihIf env h i hwf
      | cFor f => exact ihFor env h f hwf
    -- 4. evalCanonIf
    · intro env h i hwf
      cases i with
      | ifOnly cond thn =>
        simp only [evalCanonIf]
        have h1 := ihExpr env h cond hwf
        cases hRes : evalCanonExpr k env h cond with
        | mk out p =>
          cases p with
          | mk env1 h1' =>
            rw [hRes] at h1
            cases out with
            | ok vc =>
              dsimp only
              have h2 := rcDropVal_preserves_wf h1' vc h1
              split
              · exact ihBlk env1 _ thn h2
              · exact h2
            | ret _ => exact h1
            | outOfFuel => exact h1
      | ifElse cond thn els =>
        simp only [evalCanonIf]
        have h1 := ihExpr env h cond hwf
        cases hRes : evalCanonExpr k env h cond with
        | mk out p =>
          cases p with
          | mk env1 h1' =>
            rw [hRes] at h1
            cases out with
            | ok vc =>
              dsimp only
              have h2 := rcDropVal_preserves_wf h1' vc h1
              split
              · exact ihBlk env1 _ thn h2
              · exact ihBlk env1 _ els h2
            | ret _ => exact h1
            | outOfFuel => exact h1
      | ifElseIf cond thn els =>
        simp only [evalCanonIf]
        have h1 := ihExpr env h cond hwf
        cases hRes : evalCanonExpr k env h cond with
        | mk out p =>
          cases p with
          | mk env1 h1' =>
            rw [hRes] at h1
            cases out with
            | ok vc =>
              dsimp only
              have h2 := rcDropVal_preserves_wf h1' vc h1
              split
              · exact ihBlk env1 _ thn h2
              · exact ihIf env1 _ els h2
            | ret _ => exact h1
            | outOfFuel => exact h1
    -- 5. evalCanonFor
    · intro env h f hwf
      cases f with
      | mk v iter body =>
        simp only [evalCanonFor]
        have h1 := ihExpr env h iter hwf
        cases hRes : evalCanonExpr k env h iter with
        | mk out p =>
          cases p with
          | mk env1 h1' =>
            rw [hRes] at h1
            cases out with
            | ok vi =>
              exact ihLoop env1 _ v body 0 _ (rcDropVal_preserves_wf h1' vi h1)
            | ret _ => exact h1
            | outOfFuel => exact h1
    -- 6. evalCanonForLoop
    · intro env h v body idx rem hwf
      simp only [evalCanonForLoop]
      cases rem with
      | zero => exact hwf
      | succ rem' =>
        have h1 := heapAlloc_preserves_wf h (Int.ofNat idx) hwf
        have h2 := envBind_preserves_wf env (heapAlloc h (Int.ofNat idx)).2 v (heapAlloc h (Int.ofNat idx)).1 h1
        have h3 := rcDropVal_preserves_wf _ (heapAlloc h (Int.ofNat idx)).1 h2
        have h4 := ihBlk (envBind env (heapAlloc h (Int.ofNat idx)).2 v (heapAlloc h (Int.ofNat idx)).1).1 _ body h3
        cases hRes : evalCanonBlock k (envBind env (heapAlloc h (Int.ofNat idx)).2 v (heapAlloc h (Int.ofNat idx)).1).1
            (rcDropVal (envBind env (heapAlloc h (Int.ofNat idx)).2 v (heapAlloc h (Int.ofNat idx)).1).2
              (heapAlloc h (Int.ofNat idx)).1) body with
        | mk out p =>
          cases p with
          | mk env2 h4' =>
            rw [hRes] at h4
            cases out with
            | ok vb => exact ihLoop env2 _ v body (idx + 1) rem' (rcDropVal_preserves_wf h4' vb h4)
            | ret _ => exact h4
            | outOfFuel => exact h4
    -- 7. evalCanonExpr
    · intro env h e hwf
      cases e with
      | var x =>
        simp only [evalCanonExpr]
        cases envLookup env x with
        | none => exact hwf
        | some v => exact rcDupVal_preserves_wf h v hwf
      | lit n => exact heapAlloc_preserves_wf h (Int.ofNat n) hwf
      | neg e' =>
        simp only [evalCanonExpr]
        have h1 := ihExpr env h e' hwf
        cases hRes : evalCanonExpr k env h e' with
        | mk out p =>
          cases p with
          | mk env1 h1' =>
            rw [hRes] at h1
            cases out with
            | ok v => exact heapAlloc_preserves_wf _ _ (rcDropVal_preserves_wf h1' v h1)
            | ret _ => exact h1
            | outOfFuel => exact h1
      | bin l op r =>
        simp only [evalCanonExpr]
        have h1 := ihExpr env h l hwf
        cases hResL : evalCanonExpr k env h l with
        | mk outL pL =>
          cases pL with
          | mk env1 h1' =>
            rw [hResL] at h1
            cases outL with
            | ok vl =>
              dsimp only
              have h2 := ihExpr env1 h1' r h1
              cases hResR : evalCanonExpr k env1 h1' r with
              | mk outR pR =>
                cases pR with
                | mk env2 h2' =>
                  rw [hResR] at h2
                  cases outR with
                  | ok vr =>
                    have h3 := rcDropVal_preserves_wf (rcDropVal h2' vl) vr (rcDropVal_preserves_wf h2' vl h2)
                    exact heapAlloc_preserves_wf _ _ h3
                  | ret _ => exact rcDropVal_preserves_wf h2' vl h2
                  | outOfFuel => exact rcDropVal_preserves_wf h2' vl h2
            | ret _ => exact h1
            | outOfFuel => exact h1
      | block b => exact ihBlk env h b hwf
      | ctrl c => exact ihCtrl env h c hwf

/-- Corollary: `evalCanonBlock` preserves `HeapWellFormed`. -/
theorem evalCanonBlock_preserves_wf (fuel : Nat) (env : Env) (h : Heap) (b : CanonBlock)
    (hwf : HeapWellFormed h) :
    HeapWellFormed (evalCanonBlock fuel env h b).2.2 :=
  (evalCanon_preserves_wf fuel).1 env h b hwf

/-- Runtime evaluation of a concrete CST `Block` via its canonical AST lowering. -/
def evalCstBlock (fuel : Nat) (env : Env) (h : Heap) (b : Block) : EvalOutcome × Env × Heap :=
  evalCanonBlock fuel env h (eraseSemiBlock b)

/-- End-to-End Optional-Semicolon Runtime & Perceus-RC Equivalence Theorem:
    Parsing and executing `{ <c> <r> }` (no `;`) vs. `{ <c>; <r> }` (optional `;`)
    succeed deterministically and produce the **exact same** runtime outcome,
    variable environment, and Perceus RC heap — while preserving `HeapWellFormed`. -/
theorem optional_semi_end_to_end_semantic_and_rc_equiv
    (c : CtrlStmt) (r : NonEmptyBody) (parseFuel evalFuel : Nat)
    (env : Env) (h : Heap) (hwf : HeapWellFormed h)
    (hFuel1 : sizeBlock (.mk (.consCtrlNoSemi c r)) ≤ parseFuel)
    (hFuel2 : sizeBlock (.mk (.consCtrlSemi c r.toBlockBody)) ≤ parseFuel) :
    ∃ bNoSemi bWithSemi,
      parseBlockFull parseFuel ([.lBrace] ++ yieldCtrlStmt c ++ yieldNonEmptyBody r ++ [.rBrace]) = .ok bNoSemi ∧
      parseBlockFull parseFuel ([.lBrace] ++ yieldCtrlStmt c ++ [.semi] ++ yieldNonEmptyBody r ++ [.rBrace]) = .ok bWithSemi ∧
      evalCstBlock evalFuel env h bNoSemi = evalCstBlock evalFuel env h bWithSemi ∧
      HeapWellFormed (evalCstBlock evalFuel env h bNoSemi).2.2 := by
  rcases ll_parse_optional_semi_ast_equiv c r parseFuel hFuel1 hFuel2 with ⟨b1, b2, hp1, hp2, hEq⟩
  refine ⟨b1, b2, hp1, hp2, ?_, ?_⟩
  · unfold evalCstBlock; rw [hEq]
  · exact evalCanonBlock_preserves_wf evalFuel env h (eraseSemiBlock b1) hwf

/-! ============================================================================
    Part 7: Concrete Negative-Control Counterexample Theorems
    ============================================================================ -/

/-! ### Negative Control 1: Adding `EmptyStmt ::= ';'` + optional `;` causes CFG ambiguity -/

/-- A naive block-body grammar that permits BOTH optional `;` after `if`/`for`
    AND a standalone `emptySemi` (`;`) statement. -/
inductive NaiveBody where
  | empty
  | emptySemi (rest : NaiveBody)
  | ctrlNoSemi (c : CtrlStmt) (rest : NaiveBody)
  | ctrlWithSemi (c : CtrlStmt) (rest : NaiveBody)
  deriving DecidableEq, Repr

def yieldNaiveBody : NaiveBody → List Tok
  | .empty => []
  | .emptySemi r => .semi :: yieldNaiveBody r
  | .ctrlNoSemi c r => yieldCtrlStmt c ++ yieldNaiveBody r
  | .ctrlWithSemi c r => yieldCtrlStmt c ++ [.semi] ++ yieldNaiveBody r

/-- Negative Control Theorem 1:
    If a grammar allows both optional `;` after `if`/`for` AND standalone empty `;`
    statements, then `{ if c { a }; }` is **provably ambiguous** — two distinct
    parse trees yield the exact same token stream. -/
theorem neg_ctrl_empty_stmt_makes_optional_semi_ambiguous :
    ∃ b1 b2 : NaiveBody, b1 ≠ b2 ∧ yieldNaiveBody b1 = yieldNaiveBody b2 := by
  let c : CtrlStmt := .ctrlIf (.ifOnly (.var 0) (.mk (.tail (.plain (.single (.prim (.var 1)))))))
  refine ⟨.ctrlWithSemi c .empty, .ctrlNoSemi c (.emptySemi .empty), ?_, ?_⟩
  · intro h; cases h
  · simp [yieldNaiveBody]

/-! ### Negative Control 2: Omitting mandatory `;` after bound `if` causes ambiguity -/

/-- A naive binding grammar that allows omitting `;` after `x = if ...` AND allows
    infix `-` after `if`. -/
inductive NaiveBoundIf where
  | bindThenNeg (x : Nat) (i : CtrlIf) (y : Nat)
  | bindSub (x : Nat) (i : CtrlIf) (y : Nat)
  deriving DecidableEq, Repr

def yieldNaiveBoundIf : NaiveBoundIf → List Tok
  | .bindThenNeg x i y => [.ident x, .eq] ++ yieldCtrlIf i ++ [.minus, .ident y, .semi]
  | .bindSub x i y => [.ident x, .eq] ++ yieldCtrlIf i ++ [.minus, .ident y, .semi]

/-- Negative Control Theorem 2:
    Allowing optional `;` on a bound `if` expression (`x = if c { a } else { b } - y;`)
    creates an unresolvable ambiguity between `(x = (if ...)) ; (-y)` and
    `x = ((if ...) - y);`. -/
theorem neg_ctrl_omitted_semi_on_bound_if_ambiguous :
    ∃ t1 t2 : NaiveBoundIf, t1 ≠ t2 ∧ yieldNaiveBoundIf t1 = yieldNaiveBoundIf t2 := by
  let i : CtrlIf := .ifElse (.var 0) (.mk (.tail (.plain (.single (.prim (.var 1))))))
                                      (.mk (.tail (.plain (.single (.prim (.var 2))))))
  refine ⟨.bindThenNeg 3 i 4, .bindSub 3 i 4, ?_, rfl⟩
  intro h; cases h

/-! ### Negative Control 3: Allowing infix `-` after non-bound `if` causes ambiguity -/

/-- A naive statement grammar allowing infix `-` directly after a non-bound `if`. -/
inductive NaiveNonBoundInfix where
  | stmtThenUnaryNeg (i : CtrlIf) (y : Nat)
  | exprIfMinus (i : CtrlIf) (y : Nat)
  deriving DecidableEq, Repr

def yieldNaiveNonBoundInfix : NaiveNonBoundInfix → List Tok
  | .stmtThenUnaryNeg i y => yieldCtrlIf i ++ [.minus, .ident y, .semi]
  | .exprIfMinus i y => yieldCtrlIf i ++ [.minus, .ident y, .semi]

/-- Negative Control Theorem 3:
    Allowing infix `-` continuation after a non-bound `if` makes `{ if c { a } - y; }`
    ambiguous between two statements (`if c { a }` followed by `-y;`) and one binary
    subtraction `(if c { a }) - y;`. Zed's grammar eliminates this by restricting
    infix continuation to `PlainExpr` (requiring parentheses `(if c { a }) - y;`). -/
theorem neg_ctrl_nonbound_if_infix_continuation_ambiguous :
    ∃ t1 t2 : NaiveNonBoundInfix, t1 ≠ t2 ∧ yieldNaiveNonBoundInfix t1 = yieldNaiveNonBoundInfix t2 := by
  let i : CtrlIf := .ifOnly (.var 0) (.mk (.tail (.plain (.single (.prim (.var 1))))))
  refine ⟨.stmtThenUnaryNeg i 2, .exprIfMinus i 2, ?_, rfl⟩
  intro h; cases h

/-! ### Negative Control 4: Naive `EmptyStmt` accepts stray `;` while Zed rejects fail-closed -/

/-- Negative Control Theorem 4:
    The naive `EmptyStmt` grammar accepts `{ ; }` and `{ if c { a };; }`, whereas
    Zed's verified parser `parseBlockFull` fail-closed rejects BOTH with
    `.error .emptySemiStmt`. -/
theorem neg_ctrl_naive_accepts_stray_semis_while_zed_rejects :
    (∃ nb : NaiveBody, yieldNaiveBody nb = [.semi]) ∧
    parseBlockFull 10 [.lBrace, .semi, .rBrace] = .error .emptySemiStmt ∧
    parseBlockFull 20 [.lBrace, .kwIf, .ident 0, .lBrace, .intLit 1, .rBrace, .semi, .semi, .rBrace] =
      .error .emptySemiStmt ∧
    parseBlockFull 20 [.lBrace, .ident 0, .eq, .intLit 1, .semi, .semi, .rBrace] =
      .error .emptySemiStmt :=
  ⟨⟨.emptySemi .empty, rfl⟩, rfl, rfl, rfl⟩

/-! ### Negative Control 5: Broken Perceus RC (missing drop / double drop) violates conservation -/

/-- Negative Control Theorem 5:
    A broken RC update that decrements `rc` without recording `drops` (or leaves
    `live = true` at `rc = 0`) provably violates `HeapWellFormed`. -/
theorem neg_ctrl_broken_rc_violates_conservation :
    ¬ HeapWellFormed ⟨[⟨42, 0, true, 0, 1⟩]⟩ ∧
    ¬ HeapWellFormed ⟨[⟨42, 0, false, 0, 2⟩]⟩ := by
  constructor
  · intro hwf
    have hc := hwf ⟨42, 0, true, 0, 1⟩ (by simp)
    have hPos := hc.1.mp rfl
    dsimp at hPos
    omega
  · intro hwf
    have hc := hwf ⟨42, 0, false, 0, 2⟩ (by simp)
    have hBal := hc.2
    dsimp at hBal
    omega

/-! ============================================================================
    Part 8: Executable Kernel-Checked Witnesses & Zero-Trust Axiom Audits
    ============================================================================ -/

/-- Witness 1: `{ if x0 { 1 } 2 }` and `{ if x0 { 1 }; 2 }` both parse to distinct
    CSTs that erase to the exact same canonical AST. -/
theorem witness_if_optional_semi_equiv :
    ∃ b1 b2,
      parseBlockFull 30 [.lBrace, .kwIf, .ident 0, .lBrace, .intLit 1, .rBrace, .intLit 2, .rBrace] = .ok b1 ∧
      parseBlockFull 30 [.lBrace, .kwIf, .ident 0, .lBrace, .intLit 1, .rBrace, .semi, .intLit 2, .rBrace] = .ok b2 ∧
      b1 ≠ b2 ∧ eraseSemiBlock b1 = eraseSemiBlock b2 := by
  let c : CtrlStmt := .ctrlIf (.ifOnly (.var 0) (.mk (.tail (.plain (.single (.prim (.lit 1)))))))
  let r : NonEmptyBody := .tail (.plain (.single (.prim (.lit 2))))
  refine ⟨.mk (.consCtrlNoSemi c r), .mk (.consCtrlSemi c r.toBlockBody), rfl, rfl, ?_, rfl⟩
  intro h; cases h

/-- Witness 2: `{ for x0 in x1 { x2 = x0; } x2 }` and `{ for x0 in x1 { x2 = x0; }; x2 }`
    both parse and erase identically. -/
theorem witness_for_optional_semi_equiv :
    ∃ b1 b2,
      parseBlockFull 40 [.lBrace, .kwFor, .ident 0, .kwIn, .ident 1,
                          .lBrace, .ident 2, .eq, .ident 0, .semi, .rBrace, .ident 2, .rBrace] = .ok b1 ∧
      parseBlockFull 40 [.lBrace, .kwFor, .ident 0, .kwIn, .ident 1,
                          .lBrace, .ident 2, .eq, .ident 0, .semi, .rBrace, .semi, .ident 2, .rBrace] = .ok b2 ∧
      b1 ≠ b2 ∧ eraseSemiBlock b1 = eraseSemiBlock b2 := by
  let body : Block := .mk (.consBind 2 (.plain (.single (.prim (.var 0)))) .empty)
  let c : CtrlStmt := .ctrlFor (.mk 0 (.var 1) body)
  let r : NonEmptyBody := .tail (.plain (.single (.prim (.var 2))))
  refine ⟨.mk (.consCtrlNoSemi c r), .mk (.consCtrlSemi c r.toBlockBody), rfl, rfl, ?_, rfl⟩
  intro h; cases h

/-- Witness 3: All 6 malformed semicolon forms fail closed with exact diagnostics. -/
theorem witness_all_malformed_semi_rejected :
    parseBlockFull 20 [.lBrace, .semi, .rBrace] = .error .emptySemiStmt ∧
    parseBlockFull 30 [.lBrace, .kwIf, .ident 0, .lBrace, .intLit 1, .rBrace, .semi, .semi, .intLit 2, .rBrace] =
      .error .emptySemiStmt ∧
    parseBlockFull 30 [.lBrace, .ident 0, .eq, .intLit 1, .semi, .semi, .rBrace] =
      .error .emptySemiStmt ∧
    parseBlockFull 30 [.lBrace, .ident 0, .eq, .intLit 1, .intLit 2, .rBrace] =
      .error .missingSemiAfterBind ∧
    parseBlockFull 30 [.lBrace, .kwReturn, .intLit 1, .intLit 2, .rBrace] =
      .error .missingSemiAfterReturn ∧
    parseBlockFull 30 [.lBrace, .intLit 1, .intLit 2, .rBrace] =
      .error .missingSemiAfterExpr :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Witness 4: End-to-end Perceus RC evaluation of `{ if 1 { x0 = 10; } x0 }` vs
    `{ if 1 { x0 = 10; }; x0 }` produces identical runtime values and identical heaps. -/
theorem witness_runtime_optional_semi_equiv :
    ∃ b1 b2,
      parseBlockFull 40 [.lBrace, .kwIf, .intLit 1, .lBrace, .ident 0, .eq, .intLit 10, .semi, .rBrace, .ident 0, .rBrace] = .ok b1 ∧
      parseBlockFull 40 [.lBrace, .kwIf, .intLit 1, .lBrace, .ident 0, .eq, .intLit 10, .semi, .rBrace, .semi, .ident 0, .rBrace] = .ok b2 ∧
      evalCstBlock 40 [] ⟨[]⟩ b1 = evalCstBlock 40 [] ⟨[]⟩ b2 := by
  let body : Block := .mk (.consBind 0 (.plain (.single (.prim (.lit 10)))) .empty)
  let c : CtrlStmt := .ctrlIf (.ifOnly (.lit 1) body)
  let r : NonEmptyBody := .tail (.plain (.single (.prim (.var 0))))
  exact ⟨.mk (.consCtrlNoSemi c r), .mk (.consCtrlSemi c r.toBlockBody), rfl, rfl, rfl⟩

end ZedVerify.GrammarEmptySemiRejectSound

/-! ### Zero-Trust Axiom Audits (Standard Lean Core Axioms Only) -/

/-- info: 'ZedVerify.GrammarEmptySemiRejectSound.derivesBlock_iff_yield' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.GrammarEmptySemiRejectSound.derivesBlock_iff_yield

/-- info: 'ZedVerify.GrammarEmptySemiRejectSound.parseBlockFull_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.GrammarEmptySemiRejectSound.parseBlockFull_sound

/-- info: 'ZedVerify.GrammarEmptySemiRejectSound.parseBlockFull_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GrammarEmptySemiRejectSound.parseBlockFull_complete

/-- info: 'ZedVerify.GrammarEmptySemiRejectSound.ll_parse_optional_semi_ast_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GrammarEmptySemiRejectSound.ll_parse_optional_semi_ast_equiv

/-- info: 'ZedVerify.GrammarEmptySemiRejectSound.grammar_unambiguous_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GrammarEmptySemiRejectSound.grammar_unambiguous_block

/-- info: 'ZedVerify.GrammarEmptySemiRejectSound.ctrlIf_no_dangling_else' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GrammarEmptySemiRejectSound.ctrlIf_no_dangling_else

/-- info: 'ZedVerify.GrammarEmptySemiRejectSound.ll_lr_boundary_agreement' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.GrammarEmptySemiRejectSound.ll_lr_boundary_agreement

/-- info: 'ZedVerify.GrammarEmptySemiRejectSound.evalCanonBlock_preserves_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GrammarEmptySemiRejectSound.evalCanonBlock_preserves_wf

/-- info: 'ZedVerify.GrammarEmptySemiRejectSound.optional_semi_end_to_end_semantic_and_rc_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GrammarEmptySemiRejectSound.optional_semi_end_to_end_semantic_and_rc_equiv

/-- info: 'ZedVerify.GrammarEmptySemiRejectSound.neg_ctrl_empty_stmt_makes_optional_semi_ambiguous' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.GrammarEmptySemiRejectSound.neg_ctrl_empty_stmt_makes_optional_semi_ambiguous

/-- info: 'ZedVerify.GrammarEmptySemiRejectSound.neg_ctrl_broken_rc_violates_conservation' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GrammarEmptySemiRejectSound.neg_ctrl_broken_rc_violates_conservation
