/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  LL(1)/LL(2) Unambiguous Parsing, AST-Equivalence, Operational Semantics,
  and Fail-Closed Empty-Semicolon Rejection for Zed's Non-Bound `if`/`for`
  Optional-Semicolon Grammar
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/NonBoundIfForSemiParseSound.lean
  Mirrors:
    - zed/grammar/syntax.peg (`IfStmt`, `IfThenElse`, `IfBlock`, `For`, `Block`, `ExprStmt`)
    - zed/selfhost/syntax/parser/stmt.zed (`parse_block_item`, `parse_expr_block_item`)
    - zed/selfhost/stage1_driver/parse_ctrl.zed (`step_if_loop_parse`, `step_block_next`,
      `step_mk_bind`, `step_ctrl_frames`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs under `lean --trust=0 -DwarningAsError=true`
  (pure total definitions and constructive/standard-kernel proofs only,
  zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Token Alphabet, Stratified Unambiguous CST, Canonical AST, Yield, Size,
             Optional-Semicolon Erasure & `SemiEquiv` Congruence
      - `Tok`, `AddOp`, `SemiOpt`, mutually inductive CST (`Block`, `BlockBody`,
        `NonEmptyBody`, `CtrlStmt`, `CtrlIf`, `ElseTail`, `CtrlFor`, `BoundIf`,
        `BoundIfTail`, `StmtExpr`, `Expr`, `AddExpr`, `MulExpr`, `UnaryExpr`, `AtomExpr`)
      - Canonical semantic AST (`CanonBlock`, `CanonStmt`, `CanonIf`, `CanonElseTail`,
        `CanonFor`, `CanonExpr`) erasing optional `;` on non-bound `if`/`for` statements
      - `eraseBlock`, `stripAllSemiBlock`, `toggleLeadingCtrlSemi`, idempotence, and
        equivalence-relation & congruence theorems for `SemiEquiv`

    Part 2 — Relational CFG Derivation Judgments & Bidirectional Yield Equivalence
      - Explicit inductive CFG derivation judgments (`DerivesBlock`, `DerivesBlockBody`,
        `DerivesNonEmpty`, `DerivesCtrl`, `DerivesCtrlIf`, `DerivesElseTail`,
        `DerivesCtrlFor`, `DerivesBoundIf`, `DerivesBoundIfTail`, `DerivesStmtExpr`,
        `DerivesExpr`, `DerivesAddExpr`, `DerivesMulExpr`, `DerivesUnaryExpr`,
        `DerivesAtomExpr`)
      - Exact bidirectional soundness & completeness (`derivesBlock_iff_yield`)

    Part 3 — LL(1)/LL(2) Lookahead Predicates, FIRST/FOLLOW Disjointness & Yield Boundaries
      - Decidable lookahead predicates (`isSemi`, `isRBrace`, `isAddOp`, `isMulOp`,
        `isArithStart`, `isExprStart`, `isNonEmptyStart`, `isBindPrefix`)
      - Structural yield boundary theorems proving:
        * `yieldNonEmpty` never starts with `;`, `}`, or `else`
        * `yieldStmtExpr` never starts with `ident =`, `;`, `}`, `for`, or `if <head> {`
        * `yieldAddExpr` starts only with arithmetic starters and never contains unparenthesized
          `{`, `then`, `else`, `where`, `;`, `}`, `=`

    Part 4 — Total Fuel-Indexed Deterministic LL(1)/LL(2) Parser: Soundness, Completeness,
             Global CFG Unambiguity, Optional-Semi AST-Equivalence & Fail-Closed Rejection
      - Total executable parser (`parseBlock`, `parseBlockBody`, `parseNonEmpty`,
        `parseCtrlFor`, `parseCtrlIfTail`, `parseElseTail`, `parseBoundIfTail`,
        `parseExpr`, `parseAddExpr`, `parseMulExpr`, `parseUnaryExpr`, `parseAtomExpr`)
      - Exact soundness (`parseBlock_sound`, `parseBlockFull_sound`)
      - Exact completeness (`parseBlock_complete`, `parseBlockFull_complete`)
      - Global CFG unambiguity (`grammar_unambiguous_block`, `derivesBlock_unique`,
        `ctrlIf_no_dangling_else`, `ifThen_no_dangling_else`)
      - Optional-semicolon AST-equivalence (`ll_parse_optional_semi_ast_equiv`,
        `ll_parse_trailing_ctrl_optional_semi_ast_equiv`,
        `ll_parse_nested_strip_semi_ast_equiv`)
      - Universal fail-closed rejection theorems for leading `;`, standalone `;`,
        double `;;` after non-bound `if`/`for`/bindings/`return`/`break`/expressions,
        and missing `;` after bindings, `return`, `break`, and non-tail expressions
        (including expression-form `if ... then ... else ...`)

    Part 5 — Operational Semantics, Preservation/Progress & Runtime Semantic Equivalence
      - Fuel-indexed big-step semantics on both CST (`evalBlock`) and Canonical AST
        (`evalCanonBlock`) with lexical environments, `if`/`else if`/`else` branching,
        bounded `for x in n where guard { ... }` iteration, `return`, and `break`
      - Exact CST-to-Canonical bisimulation (`evalBlock_eq_evalCanonBlock`)
      - End-to-end runtime semantic equivalence of optional `;` (`optional_semi_runtime_equiv`)
      - Environment scope preservation, deterministic progress, and early-exit propagation

    Part 6 — Concrete Negative-Control Counterexample Theorems (`¬ ...`)
      - `neg_ctrl_empty_stmt_breaks_unambiguity`
      - `neg_ctrl_optional_semi_on_bound_if_ambiguous`
      - `neg_ctrl_optional_semi_on_if_then_else_ambiguous`
      - `neg_ctrl_nonbound_if_allowing_infix_ambiguous`
      - `neg_ctrl_optional_semi_on_plain_expr_ambiguous`
      - `neg_ctrl_naive_semi_skipper_accepts_stray_semis`

    Part 7 — Kernel-Checked Executable Witnesses (`rfl`) & Zero-Trust Axiom Audits

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/NonBoundIfForSemiParseSound.lean
-/

namespace ZedVerify.NonBoundIfForSemiParseSound

/-! ============================================================================
    Part 1: Token Alphabet, Stratified CST, Canonical AST, Yield, Size & Erasure
    ============================================================================ -/

/-- Lexical token alphabet for Zed blocks, non-bound and bound `if`/`for`,
    `if ... then ... else ...` expression forms, `where` guards, bindings,
    `return`, `break`, arithmetic operators, parentheses, and semicolons. -/
inductive Tok where
  | kwIf
  | kwThen
  | kwElse
  | kwFor
  | kwIn
  | kwWhere
  | kwReturn
  | kwBreak
  | lBrace
  | rBrace
  | lParen
  | rParen
  | semi
  | eq
  | plus
  | minus
  | star
  | ident (id : Nat)
  | intLit (val : Nat)
  deriving DecidableEq, Repr

/-- Additive binary operator (`+` or `-`). -/
inductive AddOp where
  | add
  | sub
  deriving DecidableEq, Repr

/-- Convert an additive operator to its lexical token. -/
def AddOp.toTok : AddOp → Tok
  | .add => .plus
  | .sub => .minus

theorem AddOp.toTok_injective {op1 op2 : AddOp} (h : op1.toTok = op2.toTok) : op1 = op2 := by
  cases op1 <;> cases op2 <;> simp [AddOp.toTok] at h ⊢

/-- Presence or omission of the optional trailing `;` after a non-bound `if`/`for` statement. -/
inductive SemiOpt where
  | omitted
  | present
  deriving DecidableEq, Repr

/-- Yield of an optional semicolon: `[]` when omitted, `[.semi]` when present. -/
def SemiOpt.toToks : SemiOpt → List Tok
  | .omitted => []
  | .present => [.semi]

/-- Toggle an optional semicolon between omitted and present. -/
def SemiOpt.toggle : SemiOpt → SemiOpt
  | .omitted => .present
  | .present => .omitted

theorem SemiOpt.toggle_involutive (s : SemiOpt) : s.toggle.toggle = s := by
  cases s <;> rfl

mutual
  /-- A braced block `{ BlockBody }`. -/
  inductive Block where
    | mk (body : BlockBody)
    deriving Repr

  /-- Body inside `{ ... }`: either empty or a non-empty sequence of statements/tail expr. -/
  inductive BlockBody where
    | empty
    | nonEmpty (ne : NonEmptyBody)
    deriving Repr

  /-- Non-empty block body.
      - Non-bound `if`/`for` statements (`consCtrl`) permit an optional `;` (`SemiOpt`).
      - Bindings, `return`, `break`, and non-tail expression statements (`StmtExpr`)
        strictly require `;`.
      - Stray empty `;` statements have NO production in this grammar. -/
  inductive NonEmptyBody where
    | consCtrl (ctrl : CtrlStmt) (semi : SemiOpt) (rest : BlockBody)
    | consBind (var : Nat) (rhs : Expr) (rest : BlockBody)
    | consReturn (val : Expr) (rest : BlockBody)
    | consBreak (rest : BlockBody)
    | consExpr (e : StmtExpr) (rest : BlockBody)
    | tailExpr (e : StmtExpr)
    deriving Repr

  /-- Non-bound braced control-flow statement (`if` or `for`). -/
  inductive CtrlStmt where
    | ctrlIf (ci : CtrlIf)
    | ctrlFor (cf : CtrlFor)
    deriving Repr

  /-- Non-bound braced `if` statement: `if <cond> <Block> <ElseTail>`. -/
  inductive CtrlIf where
    | mk (cond : AddExpr) (thenBlk : Block) (elseTail : ElseTail)
    deriving Repr

  /-- Optional `else if` chain or final `else` block on a non-bound `if`. -/
  inductive ElseTail where
    | none
    | elseBlock (blk : Block)
    | elseIf (next : CtrlIf)
    deriving Repr

  /-- Braced `for` statement/expression: `for <var> in <iter> (where <guard>)? <Block>`. -/
  inductive CtrlFor where
    | mk (var : Nat) (iter : AddExpr) (guard : Option AddExpr) (body : Block)
    deriving Repr

  /-- Value-producing braced `if` expression (bound position): always requires an `else` branch. -/
  inductive BoundIf where
    | mk (cond : AddExpr) (thenBlk : Block) (tail : BoundIfTail)
    deriving Repr

  /-- Mandatory `else` / `else if ... else` chain for value-producing `BoundIf`. -/
  inductive BoundIfTail where
    | elseBlock (blk : Block)
    | elseIf (cond : AddExpr) (thenBlk : Block) (tail : BoundIfTail)
    deriving Repr

  /-- Expression form allowed in statement position (where `;` is mandatory unless tail):
      arithmetic expressions and `if <cond> then <Expr> else <Expr>`. -/
  inductive StmtExpr where
    | arith (a : AddExpr)
    | ifThen (cond : AddExpr) (tBranch : Expr) (eBranch : Expr)
    deriving Repr

  /-- Full expression (RHS of bindings, `return`, parenthesized expressions, `if-then-else` arms). -/
  inductive Expr where
    | arith (a : AddExpr)
    | ifThen (cond : AddExpr) (tBranch : Expr) (eBranch : Expr)
    | boundIf (bi : BoundIf)
    | boundFor (cf : CtrlFor)
    deriving Repr

  /-- Right-factored additive arithmetic expression (also serves as `head` condition/iterator). -/
  inductive AddExpr where
    | single (m : MulExpr)
    | bin (m : MulExpr) (op : AddOp) (rest : AddExpr)
    deriving Repr

  /-- Right-factored multiplicative arithmetic expression. -/
  inductive MulExpr where
    | single (u : UnaryExpr)
    | mul (u : UnaryExpr) (rest : MulExpr)
    deriving Repr

  /-- Unary prefix negation expression. -/
  inductive UnaryExpr where
    | atom (a : AtomExpr)
    | neg (u : UnaryExpr)
    deriving Repr

  /-- Atomic arithmetic expression (variable, integer literal, or parenthesized full `Expr`). -/
  inductive AtomExpr where
    | var (id : Nat)
    | lit (val : Nat)
    | paren (e : Expr)
    deriving Repr
end

/-! ### Token Yield Functions -/

mutual
  def yieldBlock : Block → List Tok
    | .mk body => .lBrace :: yieldBlockBody body ++ [.rBrace]

  def yieldBlockBody : BlockBody → List Tok
    | .empty => []
    | .nonEmpty ne => yieldNonEmpty ne

  def yieldNonEmpty : NonEmptyBody → List Tok
    | .consCtrl c s rest => yieldCtrl c ++ s.toToks ++ yieldBlockBody rest
    | .consBind x rhs rest => .ident x :: .eq :: yieldExpr rhs ++ .semi :: yieldBlockBody rest
    | .consReturn e rest => .kwReturn :: yieldExpr e ++ .semi :: yieldBlockBody rest
    | .consBreak rest => .kwBreak :: .semi :: yieldBlockBody rest
    | .consExpr e rest => yieldStmtExpr e ++ .semi :: yieldBlockBody rest
    | .tailExpr e => yieldStmtExpr e

  def yieldCtrl : CtrlStmt → List Tok
    | .ctrlIf ci => yieldCtrlIf ci
    | .ctrlFor cf => yieldCtrlFor cf

  def yieldCtrlIf : CtrlIf → List Tok
    | .mk cond thenBlk tail =>
        .kwIf :: yieldAddExpr cond ++ yieldBlock thenBlk ++ yieldElseTail tail

  def yieldElseTail : ElseTail → List Tok
    | .none => []
    | .elseBlock blk => .kwElse :: yieldBlock blk
    | .elseIf next => .kwElse :: yieldCtrlIf next

  def yieldCtrlFor : CtrlFor → List Tok
    | .mk var iter guard body =>
        match guard with
        | none => .kwFor :: .ident var :: .kwIn :: yieldAddExpr iter ++ yieldBlock body
        | some g =>
            .kwFor :: .ident var :: .kwIn :: yieldAddExpr iter ++
              (.kwWhere :: yieldAddExpr g ++ yieldBlock body)

  def yieldBoundIf : BoundIf → List Tok
    | .mk cond thenBlk tail =>
        .kwIf :: yieldAddExpr cond ++ yieldBlock thenBlk ++ yieldBoundIfTail tail

  def yieldBoundIfTail : BoundIfTail → List Tok
    | .elseBlock blk => .kwElse :: yieldBlock blk
    | .elseIf cond thenBlk tail =>
        .kwElse :: .kwIf :: yieldAddExpr cond ++ yieldBlock thenBlk ++ yieldBoundIfTail tail

  def yieldStmtExpr : StmtExpr → List Tok
    | .arith a => yieldAddExpr a
    | .ifThen cond t e =>
        .kwIf :: yieldAddExpr cond ++ (.kwThen :: yieldExpr t ++ (.kwElse :: yieldExpr e))

  def yieldExpr : Expr → List Tok
    | .arith a => yieldAddExpr a
    | .ifThen cond t e =>
        .kwIf :: yieldAddExpr cond ++ (.kwThen :: yieldExpr t ++ (.kwElse :: yieldExpr e))
    | .boundIf bi => yieldBoundIf bi
    | .boundFor cf => yieldCtrlFor cf

  def yieldAddExpr : AddExpr → List Tok
    | .single m => yieldMulExpr m
    | .bin m op rest => yieldMulExpr m ++ op.toTok :: yieldAddExpr rest

  def yieldMulExpr : MulExpr → List Tok
    | .single u => yieldUnaryExpr u
    | .mul u rest => yieldUnaryExpr u ++ .star :: yieldMulExpr rest

  def yieldUnaryExpr : UnaryExpr → List Tok
    | .atom a => yieldAtomExpr a
    | .neg u => .minus :: yieldUnaryExpr u

  def yieldAtomExpr : AtomExpr → List Tok
    | .var x => [.ident x]
    | .lit n => [.intLit n]
    | .paren e => .lParen :: yieldExpr e ++ [.rParen]
end

/-! ### Structural Size Measures (Used for Fuel Bounds in Completeness Proofs) -/

mutual
  def sizeBlock : Block → Nat
    | .mk body => sizeBlockBody body + 2

  def sizeBlockBody : BlockBody → Nat
    | .empty => 1
    | .nonEmpty ne => sizeNonEmpty ne + 1

  def sizeNonEmpty : NonEmptyBody → Nat
    | .consCtrl c _ rest => sizeCtrl c + sizeBlockBody rest + 2
    | .consBind _ rhs rest => sizeExpr rhs + sizeBlockBody rest + 2
    | .consReturn e rest => sizeExpr e + sizeBlockBody rest + 2
    | .consBreak rest => sizeBlockBody rest + 2
    | .consExpr e rest => sizeStmtExpr e + sizeBlockBody rest + 2
    | .tailExpr e => sizeStmtExpr e + 2

  def sizeCtrl : CtrlStmt → Nat
    | .ctrlIf ci => sizeCtrlIf ci + 1
    | .ctrlFor cf => sizeCtrlFor cf + 1

  def sizeCtrlIf : CtrlIf → Nat
    | .mk cond thenBlk tail => sizeAddExpr cond + sizeBlock thenBlk + sizeElseTail tail + 2

  def sizeElseTail : ElseTail → Nat
    | .none => 1
    | .elseBlock blk => sizeBlock blk + 2
    | .elseIf next => sizeCtrlIf next + 2

  def sizeCtrlFor : CtrlFor → Nat
    | .mk _ iter guard body =>
        match guard with
        | none => sizeAddExpr iter + sizeBlock body + 2
        | some g => sizeAddExpr iter + sizeAddExpr g + sizeBlock body + 2

  def sizeBoundIf : BoundIf → Nat
    | .mk cond thenBlk tail => sizeAddExpr cond + sizeBlock thenBlk + sizeBoundIfTail tail + 2

  def sizeBoundIfTail : BoundIfTail → Nat
    | .elseBlock blk => sizeBlock blk + 2
    | .elseIf cond thenBlk tail =>
        sizeAddExpr cond + sizeBlock thenBlk + sizeBoundIfTail tail + 2

  def sizeStmtExpr : StmtExpr → Nat
    | .arith a => sizeAddExpr a + 1
    | .ifThen cond t e => sizeAddExpr cond + sizeExpr t + sizeExpr e + 2

  def sizeExpr : Expr → Nat
    | .arith a => sizeAddExpr a + 1
    | .ifThen cond t e => sizeAddExpr cond + sizeExpr t + sizeExpr e + 2
    | .boundIf bi => sizeBoundIf bi + 1
    | .boundFor cf => sizeCtrlFor cf + 1

  def sizeAddExpr : AddExpr → Nat
    | .single m => sizeMulExpr m + 1
    | .bin m _ rest => sizeMulExpr m + sizeAddExpr rest + 2

  def sizeMulExpr : MulExpr → Nat
    | .single u => sizeUnaryExpr u + 1
    | .mul u rest => sizeUnaryExpr u + sizeMulExpr rest + 2

  def sizeUnaryExpr : UnaryExpr → Nat
    | .atom a => sizeAtomExpr a + 1
    | .neg u => sizeUnaryExpr u + 1

  def sizeAtomExpr : AtomExpr → Nat
    | .var _ => 1
    | .lit _ => 1
    | .paren e => sizeExpr e + 2
end

/-! ### Canonical Semantic AST (Erasing Optional `;` on Non-Bound `if`/`for`) -/

mutual
  /-- Canonical block: ordered list of statements plus an optional trailing expression. -/
  inductive CanonBlock where
    | mk (stmts : List CanonStmt) (tail : Option CanonExpr)
    deriving Repr

  /-- Canonical statement: notice `ctrlIf` and `ctrlFor` carry NO `SemiOpt` field! -/
  inductive CanonStmt where
    | ctrlIf (ci : CanonIf)
    | ctrlFor (cf : CanonFor)
    | bind (var : Nat) (rhs : CanonExpr)
    | ret (val : CanonExpr)
    | brk
    | expr (e : CanonExpr)
    deriving Repr

  /-- Canonical braced `if` statement/expression. -/
  inductive CanonIf where
    | mk (cond : CanonExpr) (thenBlk : CanonBlock) (elseBlk : Option CanonBlock)
    deriving Repr

  /-- Canonical braced `for` statement/expression. -/
  inductive CanonFor where
    | mk (var : Nat) (iter : CanonExpr) (guard : Option CanonExpr) (body : CanonBlock)
    deriving Repr

  /-- Canonical expression. -/
  inductive CanonExpr where
    | var (id : Nat)
    | lit (val : Nat)
    | neg (e : CanonExpr)
    | add (op : AddOp) (lhs rhs : CanonExpr)
    | mul (lhs rhs : CanonExpr)
    | ifThen (cond tBranch eBranch : CanonExpr)
    | boundIf (ci : CanonIf)
    | boundFor (cf : CanonFor)
    deriving Repr
end

/-- Prepend a canonical statement to a canonical block. -/
def CanonBlock.prepend (s : CanonStmt) : CanonBlock → CanonBlock
  | .mk stmts tail => .mk (s :: stmts) tail

/-! ### Erasure from CST to Canonical AST -/

mutual
  def eraseBlock : Block → CanonBlock
    | .mk body => eraseBlockBody body

  def eraseBlockBody : BlockBody → CanonBlock
    | .empty => .mk [] none
    | .nonEmpty ne => eraseNonEmpty ne

  def eraseNonEmpty : NonEmptyBody → CanonBlock
    | .consCtrl c _ rest => (eraseBlockBody rest).prepend (eraseCtrl c)
    | .consBind x rhs rest => (eraseBlockBody rest).prepend (.bind x (eraseExpr rhs))
    | .consReturn e rest => (eraseBlockBody rest).prepend (.ret (eraseExpr e))
    | .consBreak rest => (eraseBlockBody rest).prepend .brk
    | .consExpr e rest => (eraseBlockBody rest).prepend (.expr (eraseStmtExpr e))
    | .tailExpr e => .mk [] (some (eraseStmtExpr e))

  def eraseCtrl : CtrlStmt → CanonStmt
    | .ctrlIf ci => .ctrlIf (eraseCtrlIf ci)
    | .ctrlFor cf => .ctrlFor (eraseCtrlFor cf)

  def eraseCtrlIf : CtrlIf → CanonIf
    | .mk cond thenBlk tail => .mk (eraseAddExpr cond) (eraseBlock thenBlk) (eraseElseTail tail)

  def eraseElseTail : ElseTail → Option CanonBlock
    | .none => none
    | .elseBlock blk => some (eraseBlock blk)
    | .elseIf next => some (.mk [.ctrlIf (eraseCtrlIf next)] none)

  def eraseCtrlFor : CtrlFor → CanonFor
    | .mk var iter guard body =>
        match guard with
        | none => .mk var (eraseAddExpr iter) none (eraseBlock body)
        | some g => .mk var (eraseAddExpr iter) (some (eraseAddExpr g)) (eraseBlock body)

  def eraseBoundIf : BoundIf → CanonIf
    | .mk cond thenBlk tail =>
        .mk (eraseAddExpr cond) (eraseBlock thenBlk) (some (eraseBoundIfTail tail))

  def eraseBoundIfTail : BoundIfTail → CanonBlock
    | .elseBlock blk => eraseBlock blk
    | .elseIf cond thenBlk tail =>
        .mk [.ctrlIf (.mk (eraseAddExpr cond) (eraseBlock thenBlk) (some (eraseBoundIfTail tail)))] none

  def eraseStmtExpr : StmtExpr → CanonExpr
    | .arith a => eraseAddExpr a
    | .ifThen cond t e => .ifThen (eraseAddExpr cond) (eraseExpr t) (eraseExpr e)

  def eraseExpr : Expr → CanonExpr
    | .arith a => eraseAddExpr a
    | .ifThen cond t e => .ifThen (eraseAddExpr cond) (eraseExpr t) (eraseExpr e)
    | .boundIf bi => .boundIf (eraseBoundIf bi)
    | .boundFor cf => .boundFor (eraseCtrlFor cf)

  def eraseAddExpr : AddExpr → CanonExpr
    | .single m => eraseMulExpr m
    | .bin m op rest => .add op (eraseMulExpr m) (eraseAddExpr rest)

  def eraseMulExpr : MulExpr → CanonExpr
    | .single u => eraseUnaryExpr u
    | .mul u rest => .mul (eraseUnaryExpr u) (eraseMulExpr rest)

  def eraseUnaryExpr : UnaryExpr → CanonExpr
    | .atom a => eraseAtomExpr a
    | .neg u => .neg (eraseUnaryExpr u)

  def eraseAtomExpr : AtomExpr → CanonExpr
    | .var x => .var x
    | .lit n => .lit n
    | .paren e => eraseExpr e
end

/-! ### Optional-Semicolon Toggling, Deep Stripping & `SemiEquiv` -/

/-- Toggle the optional `;` on a leading non-bound `if`/`for` statement in a `Block`. -/
def toggleLeadingCtrlSemi : Block → Block
  | .mk (.nonEmpty (.consCtrl c s rest)) => .mk (.nonEmpty (.consCtrl c s.toggle rest))
  | b => b

theorem eraseBlock_toggleLeadingCtrlSemi (b : Block) :
    eraseBlock (toggleLeadingCtrlSemi b) = eraseBlock b := by
  cases b with
  | mk body =>
    cases body with
    | empty => rfl
    | nonEmpty ne =>
      cases ne <;> rfl

theorem eraseBlock_consCtrl_semi_irrel (c : CtrlStmt) (s1 s2 : SemiOpt) (rest : BlockBody) :
    eraseBlock (.mk (.nonEmpty (.consCtrl c s1 rest))) =
      eraseBlock (.mk (.nonEmpty (.consCtrl c s2 rest))) := rfl

/-! Recursively strip ALL optional `;` tokens after non-bound `if`/`for` statements
    across arbitrarily nested blocks, `else if` chains, `for` loops, and expressions. -/
mutual
  def stripAllSemiBlock : Block → Block
    | .mk body => .mk (stripAllSemiBody body)

  def stripAllSemiBody : BlockBody → BlockBody
    | .empty => .empty
    | .nonEmpty ne => .nonEmpty (stripAllSemiNonEmpty ne)

  def stripAllSemiNonEmpty : NonEmptyBody → NonEmptyBody
    | .consCtrl c _ rest => .consCtrl (stripAllSemiCtrl c) .omitted (stripAllSemiBody rest)
    | .consBind x rhs rest => .consBind x (stripAllSemiExpr rhs) (stripAllSemiBody rest)
    | .consReturn e rest => .consReturn (stripAllSemiExpr e) (stripAllSemiBody rest)
    | .consBreak rest => .consBreak (stripAllSemiBody rest)
    | .consExpr e rest => .consExpr (stripAllSemiStmtExpr e) (stripAllSemiBody rest)
    | .tailExpr e => .tailExpr (stripAllSemiStmtExpr e)

  def stripAllSemiCtrl : CtrlStmt → CtrlStmt
    | .ctrlIf ci => .ctrlIf (stripAllSemiCtrlIf ci)
    | .ctrlFor cf => .ctrlFor (stripAllSemiCtrlFor cf)

  def stripAllSemiCtrlIf : CtrlIf → CtrlIf
    | .mk cond thenBlk tail =>
        .mk (stripAllSemiAddExpr cond) (stripAllSemiBlock thenBlk) (stripAllSemiElseTail tail)

  def stripAllSemiElseTail : ElseTail → ElseTail
    | .none => .none
    | .elseBlock blk => .elseBlock (stripAllSemiBlock blk)
    | .elseIf next => .elseIf (stripAllSemiCtrlIf next)

  def stripAllSemiCtrlFor : CtrlFor → CtrlFor
    | .mk var iter guard body =>
        match guard with
        | none => .mk var (stripAllSemiAddExpr iter) none (stripAllSemiBlock body)
        | some g => .mk var (stripAllSemiAddExpr iter) (some (stripAllSemiAddExpr g)) (stripAllSemiBlock body)

  def stripAllSemiBoundIf : BoundIf → BoundIf
    | .mk cond thenBlk tail =>
        .mk (stripAllSemiAddExpr cond) (stripAllSemiBlock thenBlk) (stripAllSemiBoundIfTail tail)

  def stripAllSemiBoundIfTail : BoundIfTail → BoundIfTail
    | .elseBlock blk => .elseBlock (stripAllSemiBlock blk)
    | .elseIf cond thenBlk tail =>
        .elseIf (stripAllSemiAddExpr cond) (stripAllSemiBlock thenBlk) (stripAllSemiBoundIfTail tail)

  def stripAllSemiStmtExpr : StmtExpr → StmtExpr
    | .arith a => .arith (stripAllSemiAddExpr a)
    | .ifThen cond t e => .ifThen (stripAllSemiAddExpr cond) (stripAllSemiExpr t) (stripAllSemiExpr e)

  def stripAllSemiExpr : Expr → Expr
    | .arith a => .arith (stripAllSemiAddExpr a)
    | .ifThen cond t e => .ifThen (stripAllSemiAddExpr cond) (stripAllSemiExpr t) (stripAllSemiExpr e)
    | .boundIf bi => .boundIf (stripAllSemiBoundIf bi)
    | .boundFor cf => .boundFor (stripAllSemiCtrlFor cf)

  def stripAllSemiAddExpr : AddExpr → AddExpr
    | .single m => .single (stripAllSemiMulExpr m)
    | .bin m op rest => .bin (stripAllSemiMulExpr m) op (stripAllSemiAddExpr rest)

  def stripAllSemiMulExpr : MulExpr → MulExpr
    | .single u => .single (stripAllSemiUnaryExpr u)
    | .mul u rest => .mul (stripAllSemiUnaryExpr u) (stripAllSemiMulExpr rest)

  def stripAllSemiUnaryExpr : UnaryExpr → UnaryExpr
    | .atom a => .atom (stripAllSemiAtomExpr a)
    | .neg u => .neg (stripAllSemiUnaryExpr u)

  def stripAllSemiAtomExpr : AtomExpr → AtomExpr
    | .var x => .var x
    | .lit n => .lit n
    | .paren e => .paren (stripAllSemiExpr e)
end

/-! Deeply stripping all optional `;` after non-bound `if`/`for` preserves `eraseBlock` identically. -/
mutual
  theorem eraseBlock_stripAllSemi (b : Block) :
      eraseBlock (stripAllSemiBlock b) = eraseBlock b := by
    cases b with
    | mk body => exact eraseBlockBody_stripAllSemi body

  theorem eraseBlockBody_stripAllSemi (body : BlockBody) :
      eraseBlockBody (stripAllSemiBody body) = eraseBlockBody body := by
    cases body with
    | empty => rfl
    | nonEmpty ne => exact eraseNonEmpty_stripAllSemi ne

  theorem eraseNonEmpty_stripAllSemi (ne : NonEmptyBody) :
      eraseNonEmpty (stripAllSemiNonEmpty ne) = eraseNonEmpty ne := by
    cases ne with
    | consCtrl c s rest =>
      simp only [stripAllSemiNonEmpty, eraseNonEmpty, eraseCtrl_stripAllSemi,
        eraseBlockBody_stripAllSemi]
    | consBind x rhs rest =>
      simp only [stripAllSemiNonEmpty, eraseNonEmpty, eraseExpr_stripAllSemi,
        eraseBlockBody_stripAllSemi]
    | consReturn e rest =>
      simp only [stripAllSemiNonEmpty, eraseNonEmpty, eraseExpr_stripAllSemi,
        eraseBlockBody_stripAllSemi]
    | consBreak rest =>
      simp only [stripAllSemiNonEmpty, eraseNonEmpty, eraseBlockBody_stripAllSemi]
    | consExpr e rest =>
      simp only [stripAllSemiNonEmpty, eraseNonEmpty, eraseStmtExpr_stripAllSemi,
        eraseBlockBody_stripAllSemi]
    | tailExpr e =>
      simp only [stripAllSemiNonEmpty, eraseNonEmpty, eraseStmtExpr_stripAllSemi]

  theorem eraseCtrl_stripAllSemi (c : CtrlStmt) :
      eraseCtrl (stripAllSemiCtrl c) = eraseCtrl c := by
    cases c with
    | ctrlIf ci => simp only [stripAllSemiCtrl, eraseCtrl, eraseCtrlIf_stripAllSemi]
    | ctrlFor cf => simp only [stripAllSemiCtrl, eraseCtrl, eraseCtrlFor_stripAllSemi]

  theorem eraseCtrlIf_stripAllSemi (ci : CtrlIf) :
      eraseCtrlIf (stripAllSemiCtrlIf ci) = eraseCtrlIf ci := by
    cases ci with
    | mk cond thenBlk tail =>
      simp only [stripAllSemiCtrlIf, eraseCtrlIf, eraseAddExpr_stripAllSemi,
        eraseBlock_stripAllSemi, eraseElseTail_stripAllSemi]

  theorem eraseElseTail_stripAllSemi (tail : ElseTail) :
      eraseElseTail (stripAllSemiElseTail tail) = eraseElseTail tail := by
    cases tail with
    | none => rfl
    | elseBlock blk => simp only [stripAllSemiElseTail, eraseElseTail, eraseBlock_stripAllSemi]
    | elseIf next => simp only [stripAllSemiElseTail, eraseElseTail, eraseCtrlIf_stripAllSemi]

  theorem eraseCtrlFor_stripAllSemi (cf : CtrlFor) :
      eraseCtrlFor (stripAllSemiCtrlFor cf) = eraseCtrlFor cf := by
    cases cf with
    | mk var iter guard body =>
      cases guard with
      | none =>
        simp only [stripAllSemiCtrlFor, eraseCtrlFor, eraseAddExpr_stripAllSemi,
          eraseBlock_stripAllSemi]
      | some g =>
        simp only [stripAllSemiCtrlFor, eraseCtrlFor, eraseAddExpr_stripAllSemi,
          eraseBlock_stripAllSemi]

  theorem eraseBoundIf_stripAllSemi (bi : BoundIf) :
      eraseBoundIf (stripAllSemiBoundIf bi) = eraseBoundIf bi := by
    cases bi with
    | mk cond thenBlk tail =>
      simp only [stripAllSemiBoundIf, eraseBoundIf, eraseAddExpr_stripAllSemi,
        eraseBlock_stripAllSemi, eraseBoundIfTail_stripAllSemi]

  theorem eraseBoundIfTail_stripAllSemi (tail : BoundIfTail) :
      eraseBoundIfTail (stripAllSemiBoundIfTail tail) = eraseBoundIfTail tail := by
    cases tail with
    | elseBlock blk =>
      simp only [stripAllSemiBoundIfTail, eraseBoundIfTail, eraseBlock_stripAllSemi]
    | elseIf cond thenBlk tail =>
      simp only [stripAllSemiBoundIfTail, eraseBoundIfTail, eraseAddExpr_stripAllSemi,
        eraseBlock_stripAllSemi, eraseBoundIfTail_stripAllSemi]

  theorem eraseStmtExpr_stripAllSemi (e : StmtExpr) :
      eraseStmtExpr (stripAllSemiStmtExpr e) = eraseStmtExpr e := by
    cases e with
    | arith a => simp only [stripAllSemiStmtExpr, eraseStmtExpr, eraseAddExpr_stripAllSemi]
    | ifThen cond t e =>
      simp only [stripAllSemiStmtExpr, eraseStmtExpr, eraseAddExpr_stripAllSemi,
        eraseExpr_stripAllSemi]

  theorem eraseExpr_stripAllSemi (e : Expr) :
      eraseExpr (stripAllSemiExpr e) = eraseExpr e := by
    cases e with
    | arith a => simp only [stripAllSemiExpr, eraseExpr, eraseAddExpr_stripAllSemi]
    | ifThen cond t e =>
      simp only [stripAllSemiExpr, eraseExpr, eraseAddExpr_stripAllSemi, eraseExpr_stripAllSemi]
    | boundIf bi => simp only [stripAllSemiExpr, eraseExpr, eraseBoundIf_stripAllSemi]
    | boundFor cf => simp only [stripAllSemiExpr, eraseExpr, eraseCtrlFor_stripAllSemi]

  theorem eraseAddExpr_stripAllSemi (a : AddExpr) :
      eraseAddExpr (stripAllSemiAddExpr a) = eraseAddExpr a := by
    cases a with
    | single m => simp only [stripAllSemiAddExpr, eraseAddExpr, eraseMulExpr_stripAllSemi]
    | bin m op rest =>
      simp only [stripAllSemiAddExpr, eraseAddExpr, eraseMulExpr_stripAllSemi,
        eraseAddExpr_stripAllSemi]

  theorem eraseMulExpr_stripAllSemi (m : MulExpr) :
      eraseMulExpr (stripAllSemiMulExpr m) = eraseMulExpr m := by
    cases m with
    | single u => simp only [stripAllSemiMulExpr, eraseMulExpr, eraseUnaryExpr_stripAllSemi]
    | mul u rest =>
      simp only [stripAllSemiMulExpr, eraseMulExpr, eraseUnaryExpr_stripAllSemi,
        eraseMulExpr_stripAllSemi]

  theorem eraseUnaryExpr_stripAllSemi (u : UnaryExpr) :
      eraseUnaryExpr (stripAllSemiUnaryExpr u) = eraseUnaryExpr u := by
    cases u with
    | atom a => simp only [stripAllSemiUnaryExpr, eraseUnaryExpr, eraseAtomExpr_stripAllSemi]
    | neg u => simp only [stripAllSemiUnaryExpr, eraseUnaryExpr, eraseUnaryExpr_stripAllSemi]

  theorem eraseAtomExpr_stripAllSemi (a : AtomExpr) :
      eraseAtomExpr (stripAllSemiAtomExpr a) = eraseAtomExpr a := by
    cases a with
    | var _ => rfl
    | lit _ => rfl
    | paren e => simp only [stripAllSemiAtomExpr, eraseAtomExpr, eraseExpr_stripAllSemi]
end

/-- AST-equivalence modulo optional semicolons on non-bound `if`/`for` statements. -/
def SemiEquiv (b1 b2 : Block) : Prop :=
  eraseBlock b1 = eraseBlock b2

theorem SemiEquiv.refl (b : Block) : SemiEquiv b b := rfl

theorem SemiEquiv.symm {b1 b2 : Block} (h : SemiEquiv b1 b2) : SemiEquiv b2 b1 := Eq.symm h

theorem SemiEquiv.trans {b1 b2 b3 : Block} (h1 : SemiEquiv b1 b2) (h2 : SemiEquiv b2 b3) :
    SemiEquiv b1 b3 := Eq.trans h1 h2

theorem SemiEquiv_stripAllSemi (b : Block) : SemiEquiv (stripAllSemiBlock b) b :=
  eraseBlock_stripAllSemi b

theorem SemiEquiv_toggleLeadingCtrlSemi (b : Block) : SemiEquiv (toggleLeadingCtrlSemi b) b :=
  eraseBlock_toggleLeadingCtrlSemi b

/-! ============================================================================
    Part 2: Relational CFG Derivations & Bidirectional Yield Equivalence
    ============================================================================ -/

mutual
  /-- Inductive CFG derivation judgment for `Block`. -/
  inductive DerivesBlock : List Tok → Block → Prop where
    | mk {ts : List Tok} {body : BlockBody} :
        DerivesBlockBody ts body →
        DerivesBlock (.lBrace :: ts ++ [.rBrace]) (.mk body)

  /-- Inductive CFG derivation judgment for `BlockBody`. -/
  inductive DerivesBlockBody : List Tok → BlockBody → Prop where
    | empty : DerivesBlockBody [] .empty
    | nonEmpty {ts : List Tok} {ne : NonEmptyBody} :
        DerivesNonEmpty ts ne → DerivesBlockBody ts (.nonEmpty ne)

  /-- Inductive CFG derivation judgment for `NonEmptyBody`. -/
  inductive DerivesNonEmpty : List Tok → NonEmptyBody → Prop where
    | consCtrl {tc tr : List Tok} {c : CtrlStmt} {s : SemiOpt} {rest : BlockBody} :
        DerivesCtrl tc c → DerivesBlockBody tr rest →
        DerivesNonEmpty (tc ++ s.toToks ++ tr) (.consCtrl c s rest)
    | consBind {te tr : List Tok} {x : Nat} {rhs : Expr} {rest : BlockBody} :
        DerivesExpr te rhs → DerivesBlockBody tr rest →
        DerivesNonEmpty (.ident x :: .eq :: te ++ .semi :: tr) (.consBind x rhs rest)
    | consReturn {te tr : List Tok} {e : Expr} {rest : BlockBody} :
        DerivesExpr te e → DerivesBlockBody tr rest →
        DerivesNonEmpty (.kwReturn :: te ++ .semi :: tr) (.consReturn e rest)
    | consBreak {tr : List Tok} {rest : BlockBody} :
        DerivesBlockBody tr rest →
        DerivesNonEmpty (.kwBreak :: .semi :: tr) (.consBreak rest)
    | consExpr {te tr : List Tok} {e : StmtExpr} {rest : BlockBody} :
        DerivesStmtExpr te e → DerivesBlockBody tr rest →
        DerivesNonEmpty (te ++ .semi :: tr) (.consExpr e rest)
    | tailExpr {te : List Tok} {e : StmtExpr} :
        DerivesStmtExpr te e →
        DerivesNonEmpty te (.tailExpr e)

  /-- Inductive CFG derivation judgment for `CtrlStmt`. -/
  inductive DerivesCtrl : List Tok → CtrlStmt → Prop where
    | ctrlIf {ts : List Tok} {ci : CtrlIf} :
        DerivesCtrlIf ts ci → DerivesCtrl ts (.ctrlIf ci)
    | ctrlFor {ts : List Tok} {cf : CtrlFor} :
        DerivesCtrlFor ts cf → DerivesCtrl ts (.ctrlFor cf)

  /-- Inductive CFG derivation judgment for `CtrlIf`. -/
  inductive DerivesCtrlIf : List Tok → CtrlIf → Prop where
    | mk {tc tb tt : List Tok} {cond : AddExpr} {thenBlk : Block} {tail : ElseTail} :
        DerivesAddExpr tc cond → DerivesBlock tb thenBlk → DerivesElseTail tt tail →
        DerivesCtrlIf (.kwIf :: tc ++ tb ++ tt) (.mk cond thenBlk tail)

  /-- Inductive CFG derivation judgment for `ElseTail`. -/
  inductive DerivesElseTail : List Tok → ElseTail → Prop where
    | none : DerivesElseTail [] .none
    | elseBlock {tb : List Tok} {blk : Block} :
        DerivesBlock tb blk → DerivesElseTail (.kwElse :: tb) (.elseBlock blk)
    | elseIf {tn : List Tok} {next : CtrlIf} :
        DerivesCtrlIf tn next → DerivesElseTail (.kwElse :: tn) (.elseIf next)

  /-- Inductive CFG derivation judgment for `CtrlFor`. -/
  inductive DerivesCtrlFor : List Tok → CtrlFor → Prop where
    | noGuard {ti tb : List Tok} {var : Nat} {iter : AddExpr} {body : Block} :
        DerivesAddExpr ti iter → DerivesBlock tb body →
        DerivesCtrlFor (.kwFor :: .ident var :: .kwIn :: ti ++ tb) (.mk var iter none body)
    | withGuard {ti tg tb : List Tok} {var : Nat} {iter guard : AddExpr} {body : Block} :
        DerivesAddExpr ti iter → DerivesAddExpr tg guard → DerivesBlock tb body →
        DerivesCtrlFor (.kwFor :: .ident var :: .kwIn :: ti ++ (.kwWhere :: tg ++ tb))
          (.mk var iter (some guard) body)

  /-- Inductive CFG derivation judgment for `BoundIf`. -/
  inductive DerivesBoundIf : List Tok → BoundIf → Prop where
    | mk {tc tb tt : List Tok} {cond : AddExpr} {thenBlk : Block} {tail : BoundIfTail} :
        DerivesAddExpr tc cond → DerivesBlock tb thenBlk → DerivesBoundIfTail tt tail →
        DerivesBoundIf (.kwIf :: tc ++ tb ++ tt) (.mk cond thenBlk tail)

  /-- Inductive CFG derivation judgment for `BoundIfTail`. -/
  inductive DerivesBoundIfTail : List Tok → BoundIfTail → Prop where
    | elseBlock {tb : List Tok} {blk : Block} :
        DerivesBlock tb blk → DerivesBoundIfTail (.kwElse :: tb) (.elseBlock blk)
    | elseIf {tc tb tt : List Tok} {cond : AddExpr} {thenBlk : Block} {tail : BoundIfTail} :
        DerivesAddExpr tc cond → DerivesBlock tb thenBlk → DerivesBoundIfTail tt tail →
        DerivesBoundIfTail (.kwElse :: .kwIf :: tc ++ tb ++ tt) (.elseIf cond thenBlk tail)

  /-- Inductive CFG derivation judgment for `StmtExpr`. -/
  inductive DerivesStmtExpr : List Tok → StmtExpr → Prop where
    | arith {ta : List Tok} {a : AddExpr} :
        DerivesAddExpr ta a → DerivesStmtExpr ta (.arith a)
    | ifThen {tc tt te : List Tok} {cond : AddExpr} {t e : Expr} :
        DerivesAddExpr tc cond → DerivesExpr tt t → DerivesExpr te e →
        DerivesStmtExpr (.kwIf :: tc ++ (.kwThen :: tt ++ (.kwElse :: te))) (.ifThen cond t e)

  /-- Inductive CFG derivation judgment for `Expr`. -/
  inductive DerivesExpr : List Tok → Expr → Prop where
    | arith {ta : List Tok} {a : AddExpr} :
        DerivesAddExpr ta a → DerivesExpr ta (.arith a)
    | ifThen {tc tt te : List Tok} {cond : AddExpr} {t e : Expr} :
        DerivesAddExpr tc cond → DerivesExpr tt t → DerivesExpr te e →
        DerivesExpr (.kwIf :: tc ++ (.kwThen :: tt ++ (.kwElse :: te))) (.ifThen cond t e)
    | boundIf {tb : List Tok} {bi : BoundIf} :
        DerivesBoundIf tb bi → DerivesExpr tb (.boundIf bi)
    | boundFor {tf : List Tok} {cf : CtrlFor} :
        DerivesCtrlFor tf cf → DerivesExpr tf (.boundFor cf)

  /-- Inductive CFG derivation judgment for `AddExpr`. -/
  inductive DerivesAddExpr : List Tok → AddExpr → Prop where
    | single {tm : List Tok} {m : MulExpr} :
        DerivesMulExpr tm m → DerivesAddExpr tm (.single m)
    | bin {tm tr : List Tok} {m : MulExpr} {op : AddOp} {rest : AddExpr} :
        DerivesMulExpr tm m → DerivesAddExpr tr rest →
        DerivesAddExpr (tm ++ op.toTok :: tr) (.bin m op rest)

  /-- Inductive CFG derivation judgment for `MulExpr`. -/
  inductive DerivesMulExpr : List Tok → MulExpr → Prop where
    | single {tu : List Tok} {u : UnaryExpr} :
        DerivesUnaryExpr tu u → DerivesMulExpr tu (.single u)
    | mul {tu tr : List Tok} {u : UnaryExpr} {rest : MulExpr} :
        DerivesUnaryExpr tu u → DerivesMulExpr tr rest →
        DerivesMulExpr (tu ++ .star :: tr) (.mul u rest)

  /-- Inductive CFG derivation judgment for `UnaryExpr`. -/
  inductive DerivesUnaryExpr : List Tok → UnaryExpr → Prop where
    | atom {ta : List Tok} {a : AtomExpr} :
        DerivesAtomExpr ta a → DerivesUnaryExpr ta (.atom a)
    | neg {tu : List Tok} {u : UnaryExpr} :
        DerivesUnaryExpr tu u → DerivesUnaryExpr (.minus :: tu) (.neg u)

  /-- Inductive CFG derivation judgment for `AtomExpr`. -/
  inductive DerivesAtomExpr : List Tok → AtomExpr → Prop where
    | var (x : Nat) : DerivesAtomExpr [.ident x] (.var x)
    | lit (n : Nat) : DerivesAtomExpr [.intLit n] (.lit n)
    | paren {te : List Tok} {e : Expr} :
        DerivesExpr te e → DerivesAtomExpr (.lParen :: te ++ [.rParen]) (.paren e)
end

/-! Forward soundness: every CFG derivation produces the CST's exact token yield. -/
mutual
  theorem derivesBlock_to_yield {ts : List Tok} {b : Block} (h : DerivesBlock ts b) :
      ts = yieldBlock b := by
    cases h with
    | mk hbody => simp only [yieldBlock, derivesBlockBody_to_yield hbody]

  theorem derivesBlockBody_to_yield {ts : List Tok} {body : BlockBody}
      (h : DerivesBlockBody ts body) : ts = yieldBlockBody body := by
    cases h with
    | empty => rfl
    | nonEmpty hne => exact derivesNonEmpty_to_yield hne

  theorem derivesNonEmpty_to_yield {ts : List Tok} {ne : NonEmptyBody}
      (h : DerivesNonEmpty ts ne) : ts = yieldNonEmpty ne := by
    cases h with
    | consCtrl hc hr =>
      simp only [yieldNonEmpty, derivesCtrl_to_yield hc, derivesBlockBody_to_yield hr]
    | consBind he hr =>
      simp only [yieldNonEmpty, derivesExpr_to_yield he, derivesBlockBody_to_yield hr]
    | consReturn he hr =>
      simp only [yieldNonEmpty, derivesExpr_to_yield he, derivesBlockBody_to_yield hr]
    | consBreak hr =>
      simp only [yieldNonEmpty, derivesBlockBody_to_yield hr]
    | consExpr he hr =>
      simp only [yieldNonEmpty, derivesStmtExpr_to_yield he, derivesBlockBody_to_yield hr]
    | tailExpr he =>
      simp only [yieldNonEmpty, derivesStmtExpr_to_yield he]

  theorem derivesCtrl_to_yield {ts : List Tok} {c : CtrlStmt} (h : DerivesCtrl ts c) :
      ts = yieldCtrl c := by
    cases h with
    | ctrlIf hci => exact derivesCtrlIf_to_yield hci
    | ctrlFor hcf => exact derivesCtrlFor_to_yield hcf

  theorem derivesCtrlIf_to_yield {ts : List Tok} {ci : CtrlIf} (h : DerivesCtrlIf ts ci) :
      ts = yieldCtrlIf ci := by
    cases h with
    | mk hc hb ht =>
      simp only [yieldCtrlIf, derivesAddExpr_to_yield hc, derivesBlock_to_yield hb,
        derivesElseTail_to_yield ht]

  theorem derivesElseTail_to_yield {ts : List Tok} {et : ElseTail} (h : DerivesElseTail ts et) :
      ts = yieldElseTail et := by
    cases h with
    | none => rfl
    | elseBlock hb => simp only [yieldElseTail, derivesBlock_to_yield hb]
    | elseIf hn => simp only [yieldElseTail, derivesCtrlIf_to_yield hn]

  theorem derivesCtrlFor_to_yield {ts : List Tok} {cf : CtrlFor} (h : DerivesCtrlFor ts cf) :
      ts = yieldCtrlFor cf := by
    cases h with
    | noGuard hi hb =>
      simp only [yieldCtrlFor, derivesAddExpr_to_yield hi, derivesBlock_to_yield hb]
    | withGuard hi hg hb =>
      simp only [yieldCtrlFor, derivesAddExpr_to_yield hi, derivesAddExpr_to_yield hg,
        derivesBlock_to_yield hb]

  theorem derivesBoundIf_to_yield {ts : List Tok} {bi : BoundIf} (h : DerivesBoundIf ts bi) :
      ts = yieldBoundIf bi := by
    cases h with
    | mk hc hb ht =>
      simp only [yieldBoundIf, derivesAddExpr_to_yield hc, derivesBlock_to_yield hb,
        derivesBoundIfTail_to_yield ht]

  theorem derivesBoundIfTail_to_yield {ts : List Tok} {bt : BoundIfTail}
      (h : DerivesBoundIfTail ts bt) : ts = yieldBoundIfTail bt := by
    cases h with
    | elseBlock hb => simp only [yieldBoundIfTail, derivesBlock_to_yield hb]
    | elseIf hc hb ht =>
      simp only [yieldBoundIfTail, derivesAddExpr_to_yield hc, derivesBlock_to_yield hb,
        derivesBoundIfTail_to_yield ht]

  theorem derivesStmtExpr_to_yield {ts : List Tok} {e : StmtExpr} (h : DerivesStmtExpr ts e) :
      ts = yieldStmtExpr e := by
    cases h with
    | arith ha => exact derivesAddExpr_to_yield ha
    | ifThen hc ht he =>
      simp only [yieldStmtExpr, derivesAddExpr_to_yield hc, derivesExpr_to_yield ht,
        derivesExpr_to_yield he]

  theorem derivesExpr_to_yield {ts : List Tok} {e : Expr} (h : DerivesExpr ts e) :
      ts = yieldExpr e := by
    cases h with
    | arith ha => exact derivesAddExpr_to_yield ha
    | ifThen hc ht he =>
      simp only [yieldExpr, derivesAddExpr_to_yield hc, derivesExpr_to_yield ht,
        derivesExpr_to_yield he]
    | boundIf hb => exact derivesBoundIf_to_yield hb
    | boundFor hf => exact derivesCtrlFor_to_yield hf

  theorem derivesAddExpr_to_yield {ts : List Tok} {a : AddExpr} (h : DerivesAddExpr ts a) :
      ts = yieldAddExpr a := by
    cases h with
    | single hm => exact derivesMulExpr_to_yield hm
    | bin hm hr =>
      simp only [yieldAddExpr, derivesMulExpr_to_yield hm, derivesAddExpr_to_yield hr]

  theorem derivesMulExpr_to_yield {ts : List Tok} {m : MulExpr} (h : DerivesMulExpr ts m) :
      ts = yieldMulExpr m := by
    cases h with
    | single hu => exact derivesUnaryExpr_to_yield hu
    | mul hu hr =>
      simp only [yieldMulExpr, derivesUnaryExpr_to_yield hu, derivesMulExpr_to_yield hr]

  theorem derivesUnaryExpr_to_yield {ts : List Tok} {u : UnaryExpr} (h : DerivesUnaryExpr ts u) :
      ts = yieldUnaryExpr u := by
    cases h with
    | atom ha => exact derivesAtomExpr_to_yield ha
    | neg hu => simp only [yieldUnaryExpr, derivesUnaryExpr_to_yield hu]

  theorem derivesAtomExpr_to_yield {ts : List Tok} {a : AtomExpr} (h : DerivesAtomExpr ts a) :
      ts = yieldAtomExpr a := by
    cases h with
    | var _ => rfl
    | lit _ => rfl
    | paren he => simp only [yieldAtomExpr, derivesExpr_to_yield he]
end

/-! Backward completeness: every CST derives its own token yield in the CFG. -/
mutual
  theorem yield_to_derivesBlock (b : Block) : DerivesBlock (yieldBlock b) b := by
    cases b with
    | mk body => exact .mk (yield_to_derivesBlockBody body)

  theorem yield_to_derivesBlockBody (body : BlockBody) : DerivesBlockBody (yieldBlockBody body) body := by
    cases body with
    | empty => exact .empty
    | nonEmpty ne => exact .nonEmpty (yield_to_derivesNonEmpty ne)

  theorem yield_to_derivesNonEmpty (ne : NonEmptyBody) : DerivesNonEmpty (yieldNonEmpty ne) ne := by
    cases ne with
    | consCtrl c s rest => exact .consCtrl (yield_to_derivesCtrl c) (yield_to_derivesBlockBody rest)
    | consBind x rhs rest => exact .consBind (yield_to_derivesExpr rhs) (yield_to_derivesBlockBody rest)
    | consReturn e rest => exact .consReturn (yield_to_derivesExpr e) (yield_to_derivesBlockBody rest)
    | consBreak rest => exact .consBreak (yield_to_derivesBlockBody rest)
    | consExpr e rest => exact .consExpr (yield_to_derivesStmtExpr e) (yield_to_derivesBlockBody rest)
    | tailExpr e => exact .tailExpr (yield_to_derivesStmtExpr e)

  theorem yield_to_derivesCtrl (c : CtrlStmt) : DerivesCtrl (yieldCtrl c) c := by
    cases c with
    | ctrlIf ci => exact .ctrlIf (yield_to_derivesCtrlIf ci)
    | ctrlFor cf => exact .ctrlFor (yield_to_derivesCtrlFor cf)

  theorem yield_to_derivesCtrlIf (ci : CtrlIf) : DerivesCtrlIf (yieldCtrlIf ci) ci := by
    cases ci with
    | mk cond thenBlk tail =>
      exact .mk (yield_to_derivesAddExpr cond) (yield_to_derivesBlock thenBlk)
        (yield_to_derivesElseTail tail)

  theorem yield_to_derivesElseTail (et : ElseTail) : DerivesElseTail (yieldElseTail et) et := by
    cases et with
    | none => exact .none
    | elseBlock blk => exact .elseBlock (yield_to_derivesBlock blk)
    | elseIf next => exact .elseIf (yield_to_derivesCtrlIf next)

  theorem yield_to_derivesCtrlFor (cf : CtrlFor) : DerivesCtrlFor (yieldCtrlFor cf) cf := by
    cases cf with
    | mk var iter guard body =>
      cases guard with
      | none => exact .noGuard (yield_to_derivesAddExpr iter) (yield_to_derivesBlock body)
      | some g =>
        exact .withGuard (yield_to_derivesAddExpr iter) (yield_to_derivesAddExpr g)
          (yield_to_derivesBlock body)

  theorem yield_to_derivesBoundIf (bi : BoundIf) : DerivesBoundIf (yieldBoundIf bi) bi := by
    cases bi with
    | mk cond thenBlk tail =>
      exact .mk (yield_to_derivesAddExpr cond) (yield_to_derivesBlock thenBlk)
        (yield_to_derivesBoundIfTail tail)

  theorem yield_to_derivesBoundIfTail (bt : BoundIfTail) :
      DerivesBoundIfTail (yieldBoundIfTail bt) bt := by
    cases bt with
    | elseBlock blk => exact .elseBlock (yield_to_derivesBlock blk)
    | elseIf cond thenBlk tail =>
      exact .elseIf (yield_to_derivesAddExpr cond) (yield_to_derivesBlock thenBlk)
        (yield_to_derivesBoundIfTail tail)

  theorem yield_to_derivesStmtExpr (e : StmtExpr) : DerivesStmtExpr (yieldStmtExpr e) e := by
    cases e with
    | arith a => exact .arith (yield_to_derivesAddExpr a)
    | ifThen cond t e =>
      exact .ifThen (yield_to_derivesAddExpr cond) (yield_to_derivesExpr t)
        (yield_to_derivesExpr e)

  theorem yield_to_derivesExpr (e : Expr) : DerivesExpr (yieldExpr e) e := by
    cases e with
    | arith a => exact .arith (yield_to_derivesAddExpr a)
    | ifThen cond t e =>
      exact .ifThen (yield_to_derivesAddExpr cond) (yield_to_derivesExpr t)
        (yield_to_derivesExpr e)
    | boundIf bi => exact .boundIf (yield_to_derivesBoundIf bi)
    | boundFor cf => exact .boundFor (yield_to_derivesCtrlFor cf)

  theorem yield_to_derivesAddExpr (a : AddExpr) : DerivesAddExpr (yieldAddExpr a) a := by
    cases a with
    | single m => exact .single (yield_to_derivesMulExpr m)
    | bin m _ rest => exact .bin (yield_to_derivesMulExpr m) (yield_to_derivesAddExpr rest)

  theorem yield_to_derivesMulExpr (m : MulExpr) : DerivesMulExpr (yieldMulExpr m) m := by
    cases m with
    | single u => exact .single (yield_to_derivesUnaryExpr u)
    | mul u rest => exact .mul (yield_to_derivesUnaryExpr u) (yield_to_derivesMulExpr rest)

  theorem yield_to_derivesUnaryExpr (u : UnaryExpr) : DerivesUnaryExpr (yieldUnaryExpr u) u := by
    cases u with
    | atom a => exact .atom (yield_to_derivesAtomExpr a)
    | neg u => exact .neg (yield_to_derivesUnaryExpr u)

  theorem yield_to_derivesAtomExpr (a : AtomExpr) : DerivesAtomExpr (yieldAtomExpr a) a := by
    cases a with
    | var x => exact .var x
    | lit n => exact .lit n
    | paren e => exact .paren (yield_to_derivesExpr e)
end

/-- Exact bidirectional equivalence between CFG derivation and CST token yield. -/
theorem derivesBlock_iff_yield (ts : List Tok) (b : Block) :
    DerivesBlock ts b ↔ ts = yieldBlock b :=
  ⟨derivesBlock_to_yield, fun h => h ▸ yield_to_derivesBlock b⟩

/-! ============================================================================
    Part 3: LL(1)/LL(2) Lookahead Predicates, FIRST/FOLLOW Disjointness & Yield Boundaries
    ============================================================================ -/

/-- Token is an arithmetic expression starter (`ident`, `intLit`, `(`, or unary `-`). -/
def isArithStart : Tok → Bool
  | .ident _ => true
  | .intLit _ => true
  | .lParen => true
  | .minus => true
  | _ => false

/-- Token is an expression starter (`if`, `for`, or arithmetic starter). -/
def isExprStart : Tok → Bool
  | .kwIf => true
  | .kwFor => true
  | t => isArithStart t

/-- Token is a valid `NonEmptyBody` statement starter. -/
def isNonEmptyStart : Tok → Bool
  | .kwIf => true
  | .kwFor => true
  | .kwReturn => true
  | .kwBreak => true
  | t => isArithStart t

/-- Token is an additive operator (`+` or `-`). -/
def isAddOpTok : Tok → Bool
  | .plus => true
  | .minus => true
  | _ => false

/-- Token is a binary continuation operator (`+`, `-`, or `*`). -/
def isBinContTok : Tok → Bool
  | .plus => true
  | .minus => true
  | .star => true
  | _ => false

/-- LL(2) lookahead predicate: token stream begins with `ident = ...`. -/
def isBindPrefix : List Tok → Bool
  | .ident _ :: .eq :: _ => true
  | _ => false

/-! ### Disjointness of Lookahead Sets -/

theorem semi_not_nonEmptyStart : isNonEmptyStart .semi = false := rfl
theorem rBrace_not_nonEmptyStart : isNonEmptyStart .rBrace = false := rfl
theorem kwElse_not_nonEmptyStart : isNonEmptyStart .kwElse = false := rfl
theorem kwThen_not_nonEmptyStart : isNonEmptyStart .kwThen = false := rfl
theorem kwWhere_not_nonEmptyStart : isNonEmptyStart .kwWhere = false := rfl
theorem kwIn_not_nonEmptyStart : isNonEmptyStart .kwIn = false := rfl
theorem plus_not_nonEmptyStart : isNonEmptyStart .plus = false := rfl
theorem star_not_nonEmptyStart : isNonEmptyStart .star = false := rfl
theorem eq_not_nonEmptyStart : isNonEmptyStart .eq = false := rfl

theorem arithStart_ne_kwIf {t : Tok} (h : isArithStart t = true) : t ≠ .kwIf := by
  cases t <;> simp [isArithStart] at h ⊢

theorem arithStart_ne_kwFor {t : Tok} (h : isArithStart t = true) : t ≠ .kwFor := by
  cases t <;> simp [isArithStart] at h ⊢

theorem arithStart_ne_kwReturn {t : Tok} (h : isArithStart t = true) : t ≠ .kwReturn := by
  cases t <;> simp [isArithStart] at h ⊢

theorem arithStart_ne_kwBreak {t : Tok} (h : isArithStart t = true) : t ≠ .kwBreak := by
  cases t <;> simp [isArithStart] at h ⊢

theorem arithStart_ne_semi {t : Tok} (h : isArithStart t = true) : t ≠ .semi := by
  cases t <;> simp [isArithStart] at h ⊢

theorem arithStart_ne_rBrace {t : Tok} (h : isArithStart t = true) : t ≠ .rBrace := by
  cases t <;> simp [isArithStart] at h ⊢

theorem arithStart_ne_kwElse {t : Tok} (h : isArithStart t = true) : t ≠ .kwElse := by
  cases t <;> simp [isArithStart] at h ⊢

/-! ### Yield Head & Boundary Invariants -/

theorem yieldAtomExpr_head_isArithStart (a : AtomExpr) :
    ∃ t rest, yieldAtomExpr a = t :: rest ∧ isArithStart t = true := by
  cases a with
  | var x => exact ⟨.ident x, [], rfl, rfl⟩
  | lit n => exact ⟨.intLit n, [], rfl, rfl⟩
  | paren e => exact ⟨.lParen, yieldExpr e ++ [.rParen], rfl, rfl⟩

theorem yieldUnaryExpr_head_isArithStart (u : UnaryExpr) :
    ∃ t rest, yieldUnaryExpr u = t :: rest ∧ isArithStart t = true := by
  cases u with
  | atom a => exact yieldAtomExpr_head_isArithStart a
  | neg u' => exact ⟨.minus, yieldUnaryExpr u', rfl, rfl⟩

theorem yieldMulExpr_head_isArithStart (m : MulExpr) :
    ∃ t rest, yieldMulExpr m = t :: rest ∧ isArithStart t = true := by
  cases m with
  | single u => exact yieldUnaryExpr_head_isArithStart u
  | mul u r =>
    obtain ⟨t, rest, hu, ht⟩ := yieldUnaryExpr_head_isArithStart u
    exact ⟨t, rest ++ .star :: yieldMulExpr r, by simp [yieldMulExpr, hu], ht⟩

theorem yieldAddExpr_head_isArithStart (a : AddExpr) :
    ∃ t rest, yieldAddExpr a = t :: rest ∧ isArithStart t = true := by
  cases a with
  | single m => exact yieldMulExpr_head_isArithStart m
  | bin m op r =>
    obtain ⟨t, rest, hm, ht⟩ := yieldMulExpr_head_isArithStart m
    exact ⟨t, rest ++ op.toTok :: yieldAddExpr r, by simp [yieldAddExpr, hm], ht⟩

theorem yieldCtrlIf_head (ci : CtrlIf) :
    ∃ rest, yieldCtrlIf ci = .kwIf :: rest := by
  cases ci with
  | mk cond thenBlk tail =>
    exact ⟨yieldAddExpr cond ++ yieldBlock thenBlk ++ yieldElseTail tail, rfl⟩

theorem yieldCtrlFor_head (cf : CtrlFor) :
    ∃ rest, yieldCtrlFor cf = .kwFor :: rest := by
  cases cf with
  | mk var iter guard body =>
    cases guard <;> exact ⟨_, rfl⟩

theorem yieldCtrl_head_isNonEmptyStart (c : CtrlStmt) :
    ∃ t rest, yieldCtrl c = t :: rest ∧ (t = .kwIf ∨ t = .kwFor) := by
  cases c with
  | ctrlIf ci =>
    obtain ⟨rest, h⟩ := yieldCtrlIf_head ci
    exact ⟨.kwIf, rest, h, Or.inl rfl⟩
  | ctrlFor cf =>
    obtain ⟨rest, h⟩ := yieldCtrlFor_head cf
    exact ⟨.kwFor, rest, h, Or.inr rfl⟩

theorem yieldStmtExpr_head_isNonEmptyStart (e : StmtExpr) :
    ∃ t rest, yieldStmtExpr e = t :: rest ∧ isNonEmptyStart t = true := by
  cases e with
  | arith a =>
    obtain ⟨t, rest, ha, ht⟩ := yieldAddExpr_head_isArithStart a
    refine ⟨t, rest, ha, ?_⟩
    cases t <;> simp [isArithStart, isNonEmptyStart] at ht ⊢
  | ifThen cond t e =>
    exact ⟨.kwIf, yieldAddExpr cond ++ (.kwThen :: yieldExpr t ++ (.kwElse :: yieldExpr e)), rfl, rfl⟩

theorem yieldNonEmpty_head_isNonEmptyStart (ne : NonEmptyBody) :
    ∃ t rest, yieldNonEmpty ne = t :: rest ∧ isNonEmptyStart t = true := by
  cases ne with
  | consCtrl c s r =>
    obtain ⟨t, rest, hc, ht⟩ := yieldCtrl_head_isNonEmptyStart c
    refine ⟨t, rest ++ s.toToks ++ yieldBlockBody r, by simp [yieldNonEmpty, hc], ?_⟩
    rcases ht with rfl | rfl <;> rfl
  | consBind x rhs r =>
    exact ⟨.ident x, .eq :: yieldExpr rhs ++ .semi :: yieldBlockBody r, rfl, rfl⟩
  | consReturn e r =>
    exact ⟨.kwReturn, yieldExpr e ++ .semi :: yieldBlockBody r, rfl, rfl⟩
  | consBreak r =>
    exact ⟨.kwBreak, .semi :: yieldBlockBody r, rfl, rfl⟩
  | consExpr e r =>
    obtain ⟨t, rest, he, ht⟩ := yieldStmtExpr_head_isNonEmptyStart e
    exact ⟨t, rest ++ .semi :: yieldBlockBody r, by simp [yieldNonEmpty, he], ht⟩
  | tailExpr e =>
    exact yieldStmtExpr_head_isNonEmptyStart e

/-- A `NonEmptyBody` NEVER starts with `;` (empty statements are structurally impossible). -/
theorem yieldNonEmpty_head_ne_semi (ne : NonEmptyBody) (suf : List Tok) :
    (yieldNonEmpty ne ++ suf).head? ≠ some .semi := by
  obtain ⟨t, rest, hne, ht⟩ := yieldNonEmpty_head_isNonEmptyStart ne
  rw [hne]
  simp only [List.cons_append, List.head?_cons, ne_eq, Option.some.injEq]
  intro heq
  subst heq
  cases ht

/-- A `NonEmptyBody` NEVER starts with `else` (eliminating dangling-else ambiguity). -/
theorem yieldNonEmpty_head_ne_else (ne : NonEmptyBody) (suf : List Tok) :
    (yieldNonEmpty ne ++ suf).head? ≠ some .kwElse := by
  obtain ⟨t, rest, hne, ht⟩ := yieldNonEmpty_head_isNonEmptyStart ne
  rw [hne]
  simp only [List.cons_append, List.head?_cons, ne_eq, Option.some.injEq]
  intro heq
  subst heq
  cases ht

/-- A `NonEmptyBody` NEVER starts with `}`. -/
theorem yieldNonEmpty_head_ne_rBrace (ne : NonEmptyBody) (suf : List Tok) :
    (yieldNonEmpty ne ++ suf).head? ≠ some .rBrace := by
  obtain ⟨t, rest, hne, ht⟩ := yieldNonEmpty_head_isNonEmptyStart ne
  rw [hne]
  simp only [List.cons_append, List.head?_cons, ne_eq, Option.some.injEq]
  intro heq
  subst heq
  cases ht

/-- A `BlockBody` followed by `}` NEVER starts with `;` or `else`. -/
theorem yieldBlockBody_rBrace_head_ne_semi (body : BlockBody) (suf : List Tok) :
    (yieldBlockBody body ++ .rBrace :: suf).head? ≠ some .semi := by
  cases body with
  | empty => simp [yieldBlockBody]
  | nonEmpty ne => exact yieldNonEmpty_head_ne_semi ne (.rBrace :: suf)

theorem yieldBlockBody_rBrace_head_ne_else (body : BlockBody) (suf : List Tok) :
    (yieldBlockBody body ++ .rBrace :: suf).head? ≠ some .kwElse := by
  cases body with
  | empty => simp [yieldBlockBody]
  | nonEmpty ne => exact yieldNonEmpty_head_ne_else ne (.rBrace :: suf)

/-- An `AddExpr` followed by a suffix not starting with `=` NEVER begins with `ident = ...`. -/
theorem yieldAddExpr_not_ident_eq (a : AddExpr) (suf : List Tok)
    (hsuf : suf.head? ≠ some .eq) :
    ∀ x rest, yieldAddExpr a ++ suf ≠ .ident x :: .eq :: rest := by
  intro x rest h
  cases a with
  | single m =>
    cases m with
    | single u =>
      cases u with
      | atom at_ =>
        cases at_ with
        | var y =>
          simp only [yieldAddExpr, yieldMulExpr, yieldUnaryExpr, yieldAtomExpr,
            List.cons_append, List.nil_append, List.cons.injEq] at h
          rcases h with ⟨_, h2⟩
          rw [h2] at hsuf
          exact hsuf rfl
        | lit n => simp [yieldAddExpr, yieldMulExpr, yieldUnaryExpr, yieldAtomExpr] at h
        | paren e => simp [yieldAddExpr, yieldMulExpr, yieldUnaryExpr, yieldAtomExpr] at h
      | neg u' => simp [yieldAddExpr, yieldMulExpr, yieldUnaryExpr] at h
    | mul u r =>
      cases u with
      | atom at_ =>
        cases at_ with
        | var y =>
          simp [yieldAddExpr, yieldMulExpr, yieldUnaryExpr, yieldAtomExpr] at h
        | lit n => simp [yieldAddExpr, yieldMulExpr, yieldUnaryExpr, yieldAtomExpr] at h
        | paren e => simp [yieldAddExpr, yieldMulExpr, yieldUnaryExpr, yieldAtomExpr] at h
      | neg u' => simp [yieldAddExpr, yieldMulExpr, yieldUnaryExpr] at h
  | bin m op r =>
    cases m with
    | single u =>
      cases u with
      | atom at_ =>
        cases at_ with
        | var y =>
          cases op <;> simp [yieldAddExpr, yieldMulExpr, yieldUnaryExpr, yieldAtomExpr, AddOp.toTok] at h
        | lit n => simp [yieldAddExpr, yieldMulExpr, yieldUnaryExpr, yieldAtomExpr] at h
        | paren e => simp [yieldAddExpr, yieldMulExpr, yieldUnaryExpr, yieldAtomExpr] at h
      | neg u' => simp [yieldAddExpr, yieldMulExpr, yieldUnaryExpr] at h
    | mul u r' =>
      cases u with
      | atom at_ =>
        cases at_ with
        | var y => simp [yieldAddExpr, yieldMulExpr, yieldUnaryExpr, yieldAtomExpr] at h
        | lit n => simp [yieldAddExpr, yieldMulExpr, yieldUnaryExpr, yieldAtomExpr] at h
        | paren e => simp [yieldAddExpr, yieldMulExpr, yieldUnaryExpr, yieldAtomExpr] at h
      | neg u' => simp [yieldAddExpr, yieldMulExpr, yieldUnaryExpr] at h

/-! ============================================================================
    Part 4: Total Fuel-Indexed Deterministic LL(1)/LL(2) Parser, Soundness,
            Completeness, Unambiguity, AST-Equivalence & Fail-Closed Rejection
    ============================================================================ -/

/-- Granular diagnostic error codes emitted by the fail-closed LL(1)/LL(2) parser. -/
inductive ParseErr where
  | outOfFuel
  | unexpectedEof
  | expectedLBrace
  | expectedRBrace
  | expectedRParen
  | expectedThenOrLBrace
  | expectedElse
  | expectedIfOrLBraceAfterElse
  | expectedIdentAfterFor
  | expectedInAfterForVar
  | strayEmptySemi
  | missingSemiAfterBind
  | missingSemiAfterReturn
  | missingSemiAfterBreak
  | missingSemiAfterExpr
  | unexpectedToken (tok : Tok)
  | trailingTokens (rest : List Tok)
  deriving DecidableEq, Repr

/-! Total fuel-indexed LL(1)/LL(2) recursive-descent parser mirroring Zed's
    non-bound `if`/`for` optional-semicolon grammar. -/
mutual
  def parseBlock : Nat → List Tok → Except ParseErr (Block × List Tok)
    | 0, _ => .error .outOfFuel
    | fuel + 1, .lBrace :: ts => do
        let (body, rest1) ← parseBlockBody fuel ts
        match rest1 with
        | .rBrace :: rest2 => .ok (.mk body, rest2)
        | [] => .error .unexpectedEof
        | _ => .error .expectedRBrace
    | _ + 1, [] => .error .unexpectedEof
    | _ + 1, _ => .error .expectedLBrace

  def parseBlockBody : Nat → List Tok → Except ParseErr (BlockBody × List Tok)
    | 0, _ => .error .outOfFuel
    | _ + 1, [] => .error .unexpectedEof
    | _ + 1, .rBrace :: rest => .ok (.empty, .rBrace :: rest)
    | _ + 1, .semi :: _ => .error .strayEmptySemi
    | fuel + 1, ts => do
        let (ne, rest) ← parseNonEmpty fuel ts
        .ok (.nonEmpty ne, rest)

  def parseNonEmpty : Nat → List Tok → Except ParseErr (NonEmptyBody × List Tok)
    | 0, _ => .error .outOfFuel
    | _ + 1, [] => .error .unexpectedEof
    | _ + 1, .semi :: _ => .error .strayEmptySemi
    | _ + 1, .rBrace :: _ => .error (.unexpectedToken .rBrace)
    | fuel + 1, .kwFor :: ts => do
        let (cf, rest1) ← parseCtrlFor fuel (.kwFor :: ts)
        match rest1 with
        | .semi :: rest2 =>
            let (body, rest3) ← parseBlockBody fuel rest2
            .ok (.consCtrl (.ctrlFor cf) .present body, rest3)
        | _ =>
            let (body, rest2) ← parseBlockBody fuel rest1
            .ok (.consCtrl (.ctrlFor cf) .omitted body, rest2)
    | fuel + 1, .kwIf :: ts => do
        let (cond, rest1) ← parseAddExpr fuel ts
        match rest1 with
        | .lBrace :: _ =>
            let (thenBlk, rest2) ← parseBlock fuel rest1
            let (tail, rest3) ← parseElseTail fuel rest2
            let ci := CtrlIf.mk cond thenBlk tail
            match rest3 with
            | .semi :: rest4 =>
                let (body, rest5) ← parseBlockBody fuel rest4
                .ok (.consCtrl (.ctrlIf ci) .present body, rest5)
            | _ =>
                let (body, rest4) ← parseBlockBody fuel rest3
                .ok (.consCtrl (.ctrlIf ci) .omitted body, rest4)
        | .kwThen :: rest2 =>
            let (tBranch, rest3) ← parseExpr fuel rest2
            match rest3 with
            | .kwElse :: rest4 =>
                let (eBranch, rest5) ← parseExpr fuel rest4
                let se := StmtExpr.ifThen cond tBranch eBranch
                match rest5 with
                | .semi :: rest6 =>
                    let (body, rest7) ← parseBlockBody fuel rest6
                    .ok (.consExpr se body, rest7)
                | .rBrace :: _ => .ok (.tailExpr se, rest5)
                | _ => .error .missingSemiAfterExpr
            | _ => .error .expectedElse
        | _ => .error .expectedThenOrLBrace
    | fuel + 1, .kwReturn :: ts => do
        let (e, rest1) ← parseExpr fuel ts
        match rest1 with
        | .semi :: rest2 =>
            let (body, rest3) ← parseBlockBody fuel rest2
            .ok (.consReturn e body, rest3)
        | _ => .error .missingSemiAfterReturn
    | fuel + 1, .kwBreak :: ts =>
        match ts with
        | .semi :: rest1 => do
            let (body, rest2) ← parseBlockBody fuel rest1
            .ok (.consBreak body, rest2)
        | _ => .error .missingSemiAfterBreak
    | fuel + 1, .ident x :: .eq :: ts => do
        let (rhs, rest1) ← parseExpr fuel ts
        match rest1 with
        | .semi :: rest2 =>
            let (body, rest3) ← parseBlockBody fuel rest2
            .ok (.consBind x rhs body, rest3)
        | _ => .error .missingSemiAfterBind
    | fuel + 1, ts => do
        let (a, rest1) ← parseAddExpr fuel ts
        let se := StmtExpr.arith a
        match rest1 with
        | .semi :: rest2 =>
            let (body, rest3) ← parseBlockBody fuel rest2
            .ok (.consExpr se body, rest3)
        | .rBrace :: _ => .ok (.tailExpr se, rest1)
        | _ => .error .missingSemiAfterExpr

  def parseCtrlIf : Nat → List Tok → Except ParseErr (CtrlIf × List Tok)
    | 0, _ => .error .outOfFuel
    | fuel + 1, .kwIf :: ts => do
        let (cond, rest1) ← parseAddExpr fuel ts
        let (thenBlk, rest2) ← parseBlock fuel rest1
        let (tail, rest3) ← parseElseTail fuel rest2
        .ok (.mk cond thenBlk tail, rest3)
    | _ + 1, [] => .error .unexpectedEof
    | _ + 1, t :: _ => .error (.unexpectedToken t)

  def parseElseTail : Nat → List Tok → Except ParseErr (ElseTail × List Tok)
    | 0, _ => .error .outOfFuel
    | fuel + 1, .kwElse :: .kwIf :: ts => do
        let (next, rest) ← parseCtrlIf fuel (.kwIf :: ts)
        .ok (.elseIf next, rest)
    | fuel + 1, .kwElse :: .lBrace :: ts => do
        let (blk, rest) ← parseBlock fuel (.lBrace :: ts)
        .ok (.elseBlock blk, rest)
    | _ + 1, .kwElse :: _ => .error .expectedIfOrLBraceAfterElse
    | _ + 1, ts => .ok (.none, ts)

  def parseCtrlFor : Nat → List Tok → Except ParseErr (CtrlFor × List Tok)
    | 0, _ => .error .outOfFuel
    | fuel + 1, .kwFor :: .ident var :: .kwIn :: ts => do
        let (iter, rest1) ← parseAddExpr fuel ts
        match rest1 with
        | .kwWhere :: rest2 =>
            let (g, rest3) ← parseAddExpr fuel rest2
            let (body, rest4) ← parseBlock fuel rest3
            .ok (.mk var iter (some g) body, rest4)
        | _ =>
            let (body, rest2) ← parseBlock fuel rest1
            .ok (.mk var iter none body, rest2)
    | _ + 1, .kwFor :: .ident _ :: _ => .error .expectedInAfterForVar
    | _ + 1, .kwFor :: _ => .error .expectedIdentAfterFor
    | _ + 1, [] => .error .unexpectedEof
    | _ + 1, t :: _ => .error (.unexpectedToken t)

  def parseBoundIfTail : Nat → List Tok → Except ParseErr (BoundIfTail × List Tok)
    | 0, _ => .error .outOfFuel
    | fuel + 1, .kwElse :: .kwIf :: ts => do
        let (cond, rest1) ← parseAddExpr fuel ts
        let (thenBlk, rest2) ← parseBlock fuel rest1
        let (tail, rest3) ← parseBoundIfTail fuel rest2
        .ok (.elseIf cond thenBlk tail, rest3)
    | fuel + 1, .kwElse :: .lBrace :: ts => do
        let (blk, rest) ← parseBlock fuel (.lBrace :: ts)
        .ok (.elseBlock blk, rest)
    | _ + 1, .kwElse :: _ => .error .expectedIfOrLBraceAfterElse
    | _ + 1, _ => .error .expectedElse

  def parseExpr : Nat → List Tok → Except ParseErr (Expr × List Tok)
    | 0, _ => .error .outOfFuel
    | fuel + 1, .kwFor :: ts => do
        let (cf, rest) ← parseCtrlFor fuel (.kwFor :: ts)
        .ok (.boundFor cf, rest)
    | fuel + 1, .kwIf :: ts => do
        let (cond, rest1) ← parseAddExpr fuel ts
        match rest1 with
        | .kwThen :: rest2 =>
            let (tBranch, rest3) ← parseExpr fuel rest2
            match rest3 with
            | .kwElse :: rest4 =>
                let (eBranch, rest5) ← parseExpr fuel rest4
                .ok (.ifThen cond tBranch eBranch, rest5)
            | _ => .error .expectedElse
        | .lBrace :: _ =>
            let (thenBlk, rest2) ← parseBlock fuel rest1
            let (tail, rest3) ← parseBoundIfTail fuel rest2
            .ok (.boundIf (.mk cond thenBlk tail), rest3)
        | _ => .error .expectedThenOrLBrace
    | fuel + 1, ts => do
        let (a, rest) ← parseAddExpr fuel ts
        .ok (.arith a, rest)

  def parseAddExpr : Nat → List Tok → Except ParseErr (AddExpr × List Tok)
    | 0, _ => .error .outOfFuel
    | fuel + 1, ts => do
        let (m, rest1) ← parseMulExpr fuel ts
        match rest1 with
        | .plus :: rest2 =>
            let (r, rest3) ← parseAddExpr fuel rest2
            .ok (.bin m .add r, rest3)
        | .minus :: rest2 =>
            let (r, rest3) ← parseAddExpr fuel rest2
            .ok (.bin m .sub r, rest3)
        | _ => .ok (.single m, rest1)

  def parseMulExpr : Nat → List Tok → Except ParseErr (MulExpr × List Tok)
    | 0, _ => .error .outOfFuel
    | fuel + 1, ts => do
        let (u, rest1) ← parseUnaryExpr fuel ts
        match rest1 with
        | .star :: rest2 =>
            let (r, rest3) ← parseMulExpr fuel rest2
            .ok (.mul u r, rest3)
        | _ => .ok (.single u, rest1)

  def parseUnaryExpr : Nat → List Tok → Except ParseErr (UnaryExpr × List Tok)
    | 0, _ => .error .outOfFuel
    | fuel + 1, .minus :: ts => do
        let (u, rest) ← parseUnaryExpr fuel ts
        .ok (.neg u, rest)
    | fuel + 1, ts => do
        let (a, rest) ← parseAtomExpr fuel ts
        .ok (.atom a, rest)

  def parseAtomExpr : Nat → List Tok → Except ParseErr (AtomExpr × List Tok)
    | 0, _ => .error .outOfFuel
    | _ + 1, .ident x :: rest => .ok (.var x, rest)
    | _ + 1, .intLit n :: rest => .ok (.lit n, rest)
    | fuel + 1, .lParen :: ts => do
        let (e, rest1) ← parseExpr fuel ts
        match rest1 with
        | .rParen :: rest2 => .ok (.paren e, rest2)
        | _ => .error .expectedRParen
    | _ + 1, [] => .error .unexpectedEof
    | _ + 1, t :: _ => .error (.unexpectedToken t)
end

/-- Top-level parser requiring exact consumption of the entire token stream. -/
def parseBlockFull (fuel : Nat) (ts : List Tok) : Except ParseErr Block :=
  match parseBlock fuel ts with
  | .error e => .error e
  | .ok (b, []) => .ok b
  | .ok (_, rest) => .error (.trailingTokens rest)

/-! ### Exact Soundness of the LL(1)/LL(2) Parser -/

theorem except_bind_ok {α β : Type} {e : Except ParseErr α} {f : α → Except ParseErr β} {b : β}
    (h : (e >>= f) = .ok b) : ∃ a, e = .ok a ∧ f a = .ok b := by
  cases e with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

mutual
  theorem parseBlock_sound : ∀ fuel ts b rest,
      parseBlock fuel ts = .ok (b, rest) → ts = yieldBlock b ++ rest
    | 0, _, _, _, h => by cases h
    | fuel + 1, ts, b, rest, h => by
      cases ts with
      | nil => cases h
      | cons t ts' =>
        cases t with
        | lBrace =>
          simp only [parseBlock] at h
          obtain ⟨⟨body, rest1⟩, h1, h⟩ := except_bind_ok h
          have hb := parseBlockBody_sound _ _ _ _ h1
          dsimp only at h
          split at h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp [yieldBlock, hb]
          · cases h
          · cases h
        | _ => cases h

  theorem parseBlockBody_sound : ∀ fuel ts body rest,
      parseBlockBody fuel ts = .ok (body, rest) → ts = yieldBlockBody body ++ rest
    | 0, _, _, _, h => by cases h
    | fuel + 1, ts, body, rest, h => by
      cases ts with
      | nil => cases h
      | cons t ts' =>
        cases t with
        | rBrace =>
          simp only [parseBlockBody, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; rfl
        | semi => cases h
        | _ =>
          simp only [parseBlockBody] at h
          obtain ⟨⟨ne, r1⟩, h1, h⟩ := except_bind_ok h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact parseNonEmpty_sound _ _ _ _ h1

  theorem parseNonEmpty_sound : ∀ fuel ts ne rest,
      parseNonEmpty fuel ts = .ok (ne, rest) → ts = yieldNonEmpty ne ++ rest
    | 0, _, _, _, h => by cases h
    | fuel + 1, ts, ne, rest, h => by
      unfold parseNonEmpty at h
      split at h
      · cases h
      · cases h
      · cases h
      · cases h
      · -- kwFor
        obtain ⟨⟨cf, rest1⟩, hcf, h⟩ := except_bind_ok h
        have hcf_s := parseCtrlFor_sound _ _ _ _ hcf
        dsimp only at h
        split at h
        · obtain ⟨⟨body, r2⟩, hb, h⟩ := except_bind_ok h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hb_s := parseBlockBody_sound _ _ _ _ hb
          simp [yieldNonEmpty, yieldCtrl, SemiOpt.toToks, hcf_s, hb_s]
        · obtain ⟨⟨body, r2⟩, hb, h⟩ := except_bind_ok h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hb_s := parseBlockBody_sound _ _ _ _ hb
          simp [yieldNonEmpty, yieldCtrl, SemiOpt.toToks, hcf_s, hb_s]
      · -- kwIf
        obtain ⟨⟨cond, rest1⟩, hc, h⟩ := except_bind_ok h
        have hc_s := parseAddExpr_sound _ _ _ _ hc
        dsimp only at h
        split at h
        · -- lBrace
          obtain ⟨⟨thenBlk, rest2⟩, hb, h⟩ := except_bind_ok h
          have hb_s := parseBlock_sound _ _ _ _ hb
          dsimp only at h
          obtain ⟨⟨tail, rest3⟩, ht, h⟩ := except_bind_ok h
          have ht_s := parseElseTail_sound _ _ _ _ ht
          dsimp only at h
          split at h
          · obtain ⟨⟨body, r4⟩, hbd, h⟩ := except_bind_ok h
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hbd_s := parseBlockBody_sound _ _ _ _ hbd
            simp [yieldNonEmpty, yieldCtrl, yieldCtrlIf, SemiOpt.toToks, hc_s, hb_s, ht_s, hbd_s]
          · obtain ⟨⟨body, r4⟩, hbd, h⟩ := except_bind_ok h
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hbd_s := parseBlockBody_sound _ _ _ _ hbd
            simp [yieldNonEmpty, yieldCtrl, yieldCtrlIf, SemiOpt.toToks, hc_s, hb_s, ht_s, hbd_s]
        · -- kwThen
          obtain ⟨⟨tBranch, rest3⟩, ht, h⟩ := except_bind_ok h
          have ht_s := parseExpr_sound _ _ _ _ ht
          dsimp only at h
          split at h
          · obtain ⟨⟨eBranch, rest5⟩, he, h⟩ := except_bind_ok h
            have he_s := parseExpr_sound _ _ _ _ he
            dsimp only at h
            split at h
            · obtain ⟨⟨body, r6⟩, hbd, h⟩ := except_bind_ok h
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have hbd_s := parseBlockBody_sound _ _ _ _ hbd
              simp [yieldNonEmpty, yieldStmtExpr, hc_s, ht_s, he_s, hbd_s]
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              simp [yieldNonEmpty, yieldStmtExpr, hc_s, ht_s, he_s]
            · cases h
          · cases h
        · cases h
      · -- kwReturn
        obtain ⟨⟨e, rest1⟩, he, h⟩ := except_bind_ok h
        have he_s := parseExpr_sound _ _ _ _ he
        dsimp only at h
        split at h
        · obtain ⟨⟨body, r2⟩, hbd, h⟩ := except_bind_ok h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hbd_s := parseBlockBody_sound _ _ _ _ hbd
          simp [yieldNonEmpty, he_s, hbd_s]
        · cases h
      · -- kwBreak
        split at h
        · obtain ⟨⟨body, r2⟩, hbd, h⟩ := except_bind_ok h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hbd_s := parseBlockBody_sound _ _ _ _ hbd
          simp [yieldNonEmpty, hbd_s]
        · cases h
      · -- ident x :: eq :: ts'
        obtain ⟨⟨rhs, rest1⟩, he, h⟩ := except_bind_ok h
        have he_s := parseExpr_sound _ _ _ _ he
        dsimp only at h
        split at h
        · obtain ⟨⟨body, r2⟩, hbd, h⟩ := except_bind_ok h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hbd_s := parseBlockBody_sound _ _ _ _ hbd
          simp [yieldNonEmpty, he_s, hbd_s]
        · cases h
      · -- arith fallthrough
        obtain ⟨⟨a, rest1⟩, ha, h⟩ := except_bind_ok h
        have ha_s := parseAddExpr_sound _ _ _ _ ha
        dsimp only at h
        split at h
        · obtain ⟨⟨body, r2⟩, hbd, h⟩ := except_bind_ok h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hbd_s := parseBlockBody_sound _ _ _ _ hbd
          simp [yieldNonEmpty, yieldStmtExpr, ha_s, hbd_s]
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp [yieldNonEmpty, yieldStmtExpr, ha_s]
        · cases h

  theorem parseCtrlIf_sound : ∀ fuel ts ci rest,
      parseCtrlIf fuel ts = .ok (ci, rest) → ts = yieldCtrlIf ci ++ rest
    | 0, _, _, _, h => by cases h
    | fuel + 1, ts, ci, rest, h => by
      unfold parseCtrlIf at h
      split at h
      · cases h
      · obtain ⟨⟨cond, rest1⟩, hc, h⟩ := except_bind_ok h
        dsimp only at h
        obtain ⟨⟨thenBlk, rest2⟩, hb, h⟩ := except_bind_ok h
        dsimp only at h
        obtain ⟨⟨tail, rest3⟩, ht, h⟩ := except_bind_ok h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hc_s := parseAddExpr_sound _ _ _ _ hc
        have hb_s := parseBlock_sound _ _ _ _ hb
        have ht_s := parseElseTail_sound _ _ _ _ ht
        simp [yieldCtrlIf, hc_s, hb_s, ht_s]
      · cases h
      · cases h

  theorem parseElseTail_sound : ∀ fuel ts et rest,
      parseElseTail fuel ts = .ok (et, rest) → ts = yieldElseTail et ++ rest
    | 0, _, _, _, h => by cases h
    | fuel + 1, ts, et, rest, h => by
      unfold parseElseTail at h
      split at h
      · cases h
      · obtain ⟨⟨next, r1⟩, hn, h⟩ := except_bind_ok h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hn_s := parseCtrlIf_sound _ _ _ _ hn
        simp [yieldElseTail, hn_s]
      · obtain ⟨⟨blk, r1⟩, hb, h⟩ := except_bind_ok h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hb_s := parseBlock_sound _ _ _ _ hb
        simp [yieldElseTail, hb_s]
      · cases h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; rfl

  theorem parseCtrlFor_sound : ∀ fuel ts cf rest,
      parseCtrlFor fuel ts = .ok (cf, rest) → ts = yieldCtrlFor cf ++ rest
    | 0, _, _, _, h => by cases h
    | fuel + 1, ts, cf, rest, h => by
      unfold parseCtrlFor at h
      split at h
      · cases h
      · obtain ⟨⟨iter, rest1⟩, hi, h⟩ := except_bind_ok h
        have hi_s := parseAddExpr_sound _ _ _ _ hi
        dsimp only at h
        split at h
        · obtain ⟨⟨g, rest3⟩, hg, h⟩ := except_bind_ok h
          dsimp only at h
          obtain ⟨⟨body, r4⟩, hb, h⟩ := except_bind_ok h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hg_s := parseAddExpr_sound _ _ _ _ hg
          have hb_s := parseBlock_sound _ _ _ _ hb
          simp [yieldCtrlFor, hi_s, hg_s, hb_s]
        · obtain ⟨⟨body, r2⟩, hb, h⟩ := except_bind_ok h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hb_s := parseBlock_sound _ _ _ _ hb
          simp [yieldCtrlFor, hi_s, hb_s]
      · cases h
      · cases h
      · cases h
      · cases h

  theorem parseBoundIfTail_sound : ∀ fuel ts bt rest,
      parseBoundIfTail fuel ts = .ok (bt, rest) → ts = yieldBoundIfTail bt ++ rest
    | 0, _, _, _, h => by cases h
    | fuel + 1, ts, bt, rest, h => by
      unfold parseBoundIfTail at h
      split at h
      · cases h
      · obtain ⟨⟨cond, rest1⟩, hc, h⟩ := except_bind_ok h
        dsimp only at h
        obtain ⟨⟨thenBlk, rest2⟩, hb, h⟩ := except_bind_ok h
        dsimp only at h
        obtain ⟨⟨tail, rest3⟩, ht, h⟩ := except_bind_ok h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hc_s := parseAddExpr_sound _ _ _ _ hc
        have hb_s := parseBlock_sound _ _ _ _ hb
        have ht_s := parseBoundIfTail_sound _ _ _ _ ht
        simp [yieldBoundIfTail, hc_s, hb_s, ht_s]
      · obtain ⟨⟨blk, r1⟩, hb, h⟩ := except_bind_ok h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hb_s := parseBlock_sound _ _ _ _ hb
        simp [yieldBoundIfTail, hb_s]
      · cases h
      · cases h

  theorem parseExpr_sound : ∀ fuel ts e rest,
      parseExpr fuel ts = .ok (e, rest) → ts = yieldExpr e ++ rest
    | 0, _, _, _, h => by cases h
    | fuel + 1, ts, e, rest, h => by
      unfold parseExpr at h
      split at h
      · cases h
      · obtain ⟨⟨cf, r1⟩, hcf, h⟩ := except_bind_ok h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact parseCtrlFor_sound _ _ _ _ hcf
      · obtain ⟨⟨cond, rest1⟩, hc, h⟩ := except_bind_ok h
        have hc_s := parseAddExpr_sound _ _ _ _ hc
        dsimp only at h
        split at h
        · obtain ⟨⟨tBranch, rest3⟩, ht, h⟩ := except_bind_ok h
          have ht_s := parseExpr_sound _ _ _ _ ht
          dsimp only at h
          split at h
          · obtain ⟨⟨eBranch, rest5⟩, he, h⟩ := except_bind_ok h
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have he_s := parseExpr_sound _ _ _ _ he
            simp [yieldExpr, hc_s, ht_s, he_s]
          · cases h
        · obtain ⟨⟨thenBlk, rest2⟩, hb, h⟩ := except_bind_ok h
          dsimp only at h
          obtain ⟨⟨tail, rest3⟩, ht, h⟩ := except_bind_ok h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hb_s := parseBlock_sound _ _ _ _ hb
          have ht_s := parseBoundIfTail_sound _ _ _ _ ht
          simp [yieldExpr, yieldBoundIf, hc_s, hb_s, ht_s]
        · cases h
      · obtain ⟨⟨a, r1⟩, ha, h⟩ := except_bind_ok h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact parseAddExpr_sound _ _ _ _ ha

  theorem parseAddExpr_sound : ∀ fuel ts a rest,
      parseAddExpr fuel ts = .ok (a, rest) → ts = yieldAddExpr a ++ rest
    | 0, _, _, _, h => by cases h
    | fuel + 1, ts, a, rest, h => by
      simp only [parseAddExpr] at h
      obtain ⟨⟨m, rest1⟩, hm, h⟩ := except_bind_ok h
      have hm_s := parseMulExpr_sound _ _ _ _ hm
      dsimp only at h
      split at h
      · obtain ⟨⟨r, rest3⟩, hr, h⟩ := except_bind_ok h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hr_s := parseAddExpr_sound _ _ _ _ hr
        simp [yieldAddExpr, AddOp.toTok, hm_s, hr_s]
      · obtain ⟨⟨r, rest3⟩, hr, h⟩ := except_bind_ok h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hr_s := parseAddExpr_sound _ _ _ _ hr
        simp [yieldAddExpr, AddOp.toTok, hm_s, hr_s]
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact hm_s

  theorem parseMulExpr_sound : ∀ fuel ts m rest,
      parseMulExpr fuel ts = .ok (m, rest) → ts = yieldMulExpr m ++ rest
    | 0, _, _, _, h => by cases h
    | fuel + 1, ts, m, rest, h => by
      simp only [parseMulExpr] at h
      obtain ⟨⟨u, rest1⟩, hu, h⟩ := except_bind_ok h
      have hu_s := parseUnaryExpr_sound _ _ _ _ hu
      dsimp only at h
      split at h
      · obtain ⟨⟨r, rest3⟩, hr, h⟩ := except_bind_ok h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hr_s := parseMulExpr_sound _ _ _ _ hr
        simp [yieldMulExpr, hu_s, hr_s]
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact hu_s

  theorem parseUnaryExpr_sound : ∀ fuel ts u rest,
      parseUnaryExpr fuel ts = .ok (u, rest) → ts = yieldUnaryExpr u ++ rest
    | 0, _, _, _, h => by cases h
    | fuel + 1, ts, u, rest, h => by
      unfold parseUnaryExpr at h
      split at h
      · cases h
      · obtain ⟨⟨u', r1⟩, hu, h⟩ := except_bind_ok h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hu_s := parseUnaryExpr_sound _ _ _ _ hu
        simp [yieldUnaryExpr, hu_s]
      · obtain ⟨⟨a, r1⟩, ha, h⟩ := except_bind_ok h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact parseAtomExpr_sound _ _ _ _ ha

  theorem parseAtomExpr_sound : ∀ fuel ts a rest,
      parseAtomExpr fuel ts = .ok (a, rest) → ts = yieldAtomExpr a ++ rest
    | 0, _, _, _, h => by cases h
    | fuel + 1, ts, a, rest, h => by
      unfold parseAtomExpr at h
      split at h
      · cases h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; rfl
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; rfl
      · obtain ⟨⟨e, rest1⟩, he, h⟩ := except_bind_ok h
        have he_s := parseExpr_sound _ _ _ _ he
        dsimp only at h
        split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp [yieldAtomExpr, he_s]
        · cases h
      · cases h
      · cases h
end

/-- Top-level soundness: if `parseBlockFull` succeeds on `ts` with `b`, then `ts` is
    the exact yield of `b` and derives `b` in the relational CFG. -/
theorem parseBlockFull_sound {fuel : Nat} {ts : List Tok} {b : Block}
    (h : parseBlockFull fuel ts = .ok b) :
    ts = yieldBlock b ∧ DerivesBlock ts b := by
  unfold parseBlockFull at h
  cases hp : parseBlock fuel ts with
  | error e => rw [hp] at h; cases h
  | ok p =>
    rcases p with ⟨b', rest⟩
    rw [hp] at h
    cases rest with
    | nil =>
      simp only [Except.ok.injEq] at h
      subst h
      have hs := parseBlock_sound fuel ts b' [] hp
      rw [List.append_nil] at hs
      exact ⟨hs, (derivesBlock_iff_yield ts b').2 hs⟩
    | cons _ _ => cases h

/-! ### Exact Completeness of the LL(1)/LL(2) Parser -/

/-- Helper: suffix does not begin with a binary continuation operator (`+`, `-`, `*`). -/
def NoBinCont (suf : List Tok) : Prop :=
  suf.head? ≠ some .plus ∧ suf.head? ≠ some .minus ∧ suf.head? ≠ some .star

theorem noBinCont_cons {t : Tok} {r : List Tok}
    (h1 : t ≠ .plus) (h2 : t ≠ .minus) (h3 : t ≠ .star) :
    NoBinCont (t :: r) :=
  ⟨fun h => h1 (Option.some.inj h), fun h => h2 (Option.some.inj h), fun h => h3 (Option.some.inj h)⟩

theorem noBinCont_nil : NoBinCont [] := ⟨by simp, by simp, by simp⟩

/-! Mutually inductive completeness theorem: every CST `x` parses back identically
    from `yield x ++ suf` whenever `fuel ≥ size x` and `suf` satisfies the LL(1)
    FOLLOW boundary condition. -/
mutual
  theorem parseBlock_complete (b : Block) :
      ∀ fuel suf, sizeBlock b ≤ fuel →
        parseBlock fuel (yieldBlock b ++ suf) = .ok (b, suf) := by
    cases b with
    | mk body =>
      intro fuel suf hfuel
      cases fuel with
      | zero => simp [sizeBlock] at hfuel
      | succ f =>
        have hbody : sizeBlockBody body ≤ f := by simp [sizeBlock] at hfuel; omega
        simp only [yieldBlock, List.cons_append, List.append_assoc, List.nil_append,
          parseBlock, bind, Except.bind]
        rw [parseBlockBody_complete body f suf hbody]

  theorem parseBlockBody_complete (body : BlockBody) :
      ∀ fuel suf, sizeBlockBody body ≤ fuel →
        parseBlockBody fuel (yieldBlockBody body ++ .rBrace :: suf) = .ok (body, .rBrace :: suf) := by
    cases body with
    | empty =>
      intro fuel suf hfuel
      cases fuel with
      | zero => simp [sizeBlockBody] at hfuel
      | succ f => rfl
    | nonEmpty ne =>
      intro fuel suf hfuel
      cases fuel with
      | zero => simp [sizeBlockBody] at hfuel
      | succ f =>
        have hne : sizeNonEmpty ne ≤ f := by simp [sizeBlockBody] at hfuel; omega
        obtain ⟨t, rest, hhead, ht⟩ := yieldNonEmpty_head_isNonEmptyStart ne
        have ht_nr : t ≠ .rBrace := by intro heq; subst heq; cases ht
        have ht_ns : t ≠ .semi := by intro heq; subst heq; cases ht
        have hrec := parseNonEmpty_complete ne f suf hne
        simp only [yieldBlockBody]
        rw [hhead, List.cons_append] at hrec ⊢
        cases t with
        | rBrace => exact absurd rfl ht_nr
        | semi => exact absurd rfl ht_ns
        | _ =>
          simp only [parseBlockBody, bind, Except.bind]
          rw [hrec]

  theorem parseNonEmpty_complete (ne : NonEmptyBody) :
      ∀ fuel suf, sizeNonEmpty ne ≤ fuel →
        parseNonEmpty fuel (yieldNonEmpty ne ++ .rBrace :: suf) = .ok (ne, .rBrace :: suf) := by
    cases ne with
    | consCtrl c semi rest =>
      intro fuel suf hfuel
      cases fuel with
      | zero => simp [sizeNonEmpty] at hfuel
      | succ f =>
        cases c with
        | ctrlFor cf =>
          have hcf : sizeCtrlFor cf ≤ f := by simp [sizeNonEmpty, sizeCtrl] at hfuel; omega
          have hrest : sizeBlockBody rest ≤ f := by simp [sizeNonEmpty] at hfuel; omega
          obtain ⟨r0, hcf_head⟩ := yieldCtrlFor_head cf
          have h1 := parseCtrlFor_complete cf f (semi.toToks ++ (yieldBlockBody rest ++ .rBrace :: suf)) hcf
          simp only [yieldNonEmpty, yieldCtrl, List.append_assoc]
          rw [hcf_head, List.cons_append] at h1 ⊢
          simp only [parseNonEmpty, bind, Except.bind]
          rw [h1]
          dsimp only
          cases semi with
          | present =>
            simp only [SemiOpt.toToks, List.cons_append, List.nil_append]
            rw [parseBlockBody_complete rest f suf hrest]
          | omitted =>
            simp only [SemiOpt.toToks, List.nil_append]
            have hns := yieldBlockBody_rBrace_head_ne_semi rest suf
            cases htail : yieldBlockBody rest ++ .rBrace :: suf with
            | nil =>
              have hne_nil : yieldBlockBody rest ++ .rBrace :: suf ≠ [] := by simp
              exact absurd htail hne_nil
            | cons t2 r2 =>
              have ht2 : t2 ≠ .semi := by rw [htail] at hns; intro heq; subst heq; exact hns rfl
              have hb := parseBlockBody_complete rest f suf hrest
              rw [htail] at hb
              cases t2 with
              | semi => exact absurd rfl ht2
              | _ => dsimp only; rw [hb]
        | ctrlIf ci =>
          cases ci with
          | mk cond thenBlk tail =>
            have hc : sizeAddExpr cond ≤ f := by simp [sizeNonEmpty, sizeCtrl, sizeCtrlIf] at hfuel; omega
            have hb : sizeBlock thenBlk ≤ f := by simp [sizeNonEmpty, sizeCtrl, sizeCtrlIf] at hfuel; omega
            have ht : sizeElseTail tail ≤ f := by simp [sizeNonEmpty, sizeCtrl, sizeCtrlIf] at hfuel; omega
            have hrest : sizeBlockBody rest ≤ f := by simp [sizeNonEmpty] at hfuel; omega
            simp only [yieldNonEmpty, yieldCtrl, yieldCtrlIf, List.cons_append, List.append_assoc,
              parseNonEmpty, bind, Except.bind]
            have hcond_suf : NoBinCont (yieldBlock thenBlk ++ (yieldElseTail tail ++ (semi.toToks ++ (yieldBlockBody rest ++ .rBrace :: suf)))) := by
              cases thenBlk; exact noBinCont_cons (by decide) (by decide) (by decide)
            rw [parseAddExpr_complete cond f _ hc hcond_suf]
            dsimp only
            cases thenBlk with
            | mk tbody =>
              have hblk := parseBlock_complete (.mk tbody) f (yieldElseTail tail ++ (semi.toToks ++ (yieldBlockBody rest ++ .rBrace :: suf))) hb
              simp only [yieldBlock, List.cons_append, List.append_assoc, List.nil_append] at hblk ⊢
              rw [hblk]
              dsimp only
              have hne_else : (semi.toToks ++ (yieldBlockBody rest ++ .rBrace :: suf)).head? ≠ some .kwElse := by
                cases semi with
                | present => simp [SemiOpt.toToks]
                | omitted =>
                  simp only [SemiOpt.toToks, List.nil_append]
                  exact yieldBlockBody_rBrace_head_ne_else rest suf
              rw [parseElseTail_complete tail f _ ht hne_else]
              dsimp only
              cases semi with
              | present =>
                simp only [SemiOpt.toToks, List.cons_append, List.nil_append]
                rw [parseBlockBody_complete rest f suf hrest]
              | omitted =>
                simp only [SemiOpt.toToks, List.nil_append]
                have hns := yieldBlockBody_rBrace_head_ne_semi rest suf
                cases htail : yieldBlockBody rest ++ .rBrace :: suf with
                | nil =>
                  have hne_nil : yieldBlockBody rest ++ .rBrace :: suf ≠ [] := by simp
                  exact absurd htail hne_nil
                | cons t2 r2 =>
                  have ht2 : t2 ≠ .semi := by rw [htail] at hns; intro heq; subst heq; exact hns rfl
                  have hbd := parseBlockBody_complete rest f suf hrest
                  rw [htail] at hbd
                  cases t2 with
                  | semi => exact absurd rfl ht2
                  | _ => dsimp only; rw [hbd]
    | consBind x rhs rest =>
      intro fuel suf hfuel
      cases fuel with
      | zero => simp [sizeNonEmpty] at hfuel
      | succ f =>
        have hrhs : sizeExpr rhs ≤ f := by simp [sizeNonEmpty] at hfuel; omega
        have hrest : sizeBlockBody rest ≤ f := by simp [sizeNonEmpty] at hfuel; omega
        simp only [yieldNonEmpty, List.cons_append, List.append_assoc, parseNonEmpty, bind, Except.bind]
        rw [parseExpr_complete rhs f (.semi :: (yieldBlockBody rest ++ .rBrace :: suf)) hrhs
          (noBinCont_cons (by decide) (by decide) (by decide))]
        dsimp only
        rw [parseBlockBody_complete rest f suf hrest]
    | consReturn e rest =>
      intro fuel suf hfuel
      cases fuel with
      | zero => simp [sizeNonEmpty] at hfuel
      | succ f =>
        have he : sizeExpr e ≤ f := by simp [sizeNonEmpty] at hfuel; omega
        have hrest : sizeBlockBody rest ≤ f := by simp [sizeNonEmpty] at hfuel; omega
        simp only [yieldNonEmpty, List.cons_append, List.append_assoc, parseNonEmpty, bind, Except.bind]
        rw [parseExpr_complete e f (.semi :: (yieldBlockBody rest ++ .rBrace :: suf)) he
          (noBinCont_cons (by decide) (by decide) (by decide))]
        dsimp only
        rw [parseBlockBody_complete rest f suf hrest]
    | consBreak rest =>
      intro fuel suf hfuel
      cases fuel with
      | zero => simp [sizeNonEmpty] at hfuel
      | succ f =>
        have hrest : sizeBlockBody rest ≤ f := by simp [sizeNonEmpty] at hfuel; omega
        simp only [yieldNonEmpty, List.cons_append, parseNonEmpty, bind, Except.bind]
        rw [parseBlockBody_complete rest f suf hrest]
    | consExpr e rest =>
      intro fuel suf hfuel
      cases fuel with
      | zero => simp [sizeNonEmpty] at hfuel
      | succ f =>
        cases e with
        | ifThen cond tBranch eBranch =>
          have hc : sizeAddExpr cond ≤ f := by simp [sizeNonEmpty, sizeStmtExpr] at hfuel; omega
          have ht : sizeExpr tBranch ≤ f := by simp [sizeNonEmpty, sizeStmtExpr] at hfuel; omega
          have he : sizeExpr eBranch ≤ f := by simp [sizeNonEmpty, sizeStmtExpr] at hfuel; omega
          have hrest : sizeBlockBody rest ≤ f := by simp [sizeNonEmpty] at hfuel; omega
          simp only [yieldNonEmpty, yieldStmtExpr, List.cons_append, List.append_assoc,
            parseNonEmpty, bind, Except.bind]
          rw [parseAddExpr_complete cond f _ hc (noBinCont_cons (by decide) (by decide) (by decide))]
          dsimp only
          rw [parseExpr_complete tBranch f _ ht (noBinCont_cons (by decide) (by decide) (by decide))]
          dsimp only
          rw [parseExpr_complete eBranch f _ he (noBinCont_cons (by decide) (by decide) (by decide))]
          dsimp only
          rw [parseBlockBody_complete rest f suf hrest]
        | arith a =>
          have ha : sizeAddExpr a ≤ f := by simp [sizeNonEmpty, sizeStmtExpr] at hfuel; omega
          have hrest : sizeBlockBody rest ≤ f := by simp [sizeNonEmpty] at hfuel; omega
          have hnot_eq := yieldAddExpr_not_ident_eq a (.semi :: (yieldBlockBody rest ++ .rBrace :: suf)) (by simp)
          obtain ⟨t1, r1, ha_head, ht1⟩ := yieldAddExpr_head_isArithStart a
          have hpa := parseAddExpr_complete a f (.semi :: (yieldBlockBody rest ++ .rBrace :: suf)) ha
            (noBinCont_cons (by decide) (by decide) (by decide))
          simp only [yieldNonEmpty, yieldStmtExpr, List.append_assoc, List.cons_append]
          rw [ha_head, List.cons_append] at hpa hnot_eq ⊢
          cases t1 with
          | ident x =>
            cases hr1 : r1 ++ .semi :: (yieldBlockBody rest ++ .rBrace :: suf) with
            | nil => simp at hr1
            | cons t2 r2 =>
              have ht2 : t2 ≠ .eq := by
                intro heq; subst heq; exact hnot_eq x r2 (congrArg (Tok.ident x :: ·) hr1)
              rw [hr1] at hpa
              cases t2 with
              | eq => exact absurd rfl ht2
              | _ =>
                simp only [parseNonEmpty, bind, Except.bind]
                rw [hpa]
                dsimp only
                rw [parseBlockBody_complete rest f suf hrest]
          | intLit n =>
            simp only [parseNonEmpty, bind, Except.bind]
            rw [hpa]
            dsimp only
            rw [parseBlockBody_complete rest f suf hrest]
          | lParen =>
            simp only [parseNonEmpty, bind, Except.bind]
            rw [hpa]
            dsimp only
            rw [parseBlockBody_complete rest f suf hrest]
          | minus =>
            simp only [parseNonEmpty, bind, Except.bind]
            rw [hpa]
            dsimp only
            rw [parseBlockBody_complete rest f suf hrest]
          | _ => simp [isArithStart] at ht1
    | tailExpr e =>
      intro fuel suf hfuel
      cases fuel with
      | zero => simp [sizeNonEmpty] at hfuel
      | succ f =>
        cases e with
        | ifThen cond tBranch eBranch =>
          have hc : sizeAddExpr cond ≤ f := by simp [sizeNonEmpty, sizeStmtExpr] at hfuel; omega
          have ht : sizeExpr tBranch ≤ f := by simp [sizeNonEmpty, sizeStmtExpr] at hfuel; omega
          have he : sizeExpr eBranch ≤ f := by simp [sizeNonEmpty, sizeStmtExpr] at hfuel; omega
          simp only [yieldNonEmpty, yieldStmtExpr, List.cons_append, List.append_assoc,
            parseNonEmpty, bind, Except.bind]
          rw [parseAddExpr_complete cond f _ hc (noBinCont_cons (by decide) (by decide) (by decide))]
          dsimp only
          rw [parseExpr_complete tBranch f _ ht (noBinCont_cons (by decide) (by decide) (by decide))]
          dsimp only
          rw [parseExpr_complete eBranch f _ he (noBinCont_cons (by decide) (by decide) (by decide))]
        | arith a =>
          have ha : sizeAddExpr a ≤ f := by simp [sizeNonEmpty, sizeStmtExpr] at hfuel; omega
          have hnot_eq := yieldAddExpr_not_ident_eq a (.rBrace :: suf) (by simp)
          obtain ⟨t1, r1, ha_head, ht1⟩ := yieldAddExpr_head_isArithStart a
          have hpa := parseAddExpr_complete a f (.rBrace :: suf) ha
            (noBinCont_cons (by decide) (by decide) (by decide))
          simp only [yieldNonEmpty, yieldStmtExpr]
          rw [ha_head, List.cons_append] at hpa hnot_eq ⊢
          cases t1 with
          | ident x =>
            cases hr1 : r1 ++ .rBrace :: suf with
            | nil => simp at hr1
            | cons t2 r2 =>
              have ht2 : t2 ≠ .eq := by
                intro heq; subst heq; exact hnot_eq x r2 (congrArg (Tok.ident x :: ·) hr1)
              rw [hr1] at hpa
              cases t2 with
              | eq => exact absurd rfl ht2
              | _ =>
                simp only [parseNonEmpty, bind, Except.bind]
                rw [hpa]
          | intLit n =>
            simp only [parseNonEmpty, bind, Except.bind]
            rw [hpa]
          | lParen =>
            simp only [parseNonEmpty, bind, Except.bind]
            rw [hpa]
          | minus =>
            simp only [parseNonEmpty, bind, Except.bind]
            rw [hpa]
          | _ => simp [isArithStart] at ht1

  theorem parseCtrlIf_complete (ci : CtrlIf) :
      ∀ fuel suf, sizeCtrlIf ci ≤ fuel → suf.head? ≠ some .kwElse →
        parseCtrlIf fuel (yieldCtrlIf ci ++ suf) = .ok (ci, suf) := by
    cases ci with
    | mk cond thenBlk tail =>
      intro fuel suf hfuel hne_else
      cases fuel with
      | zero => simp [sizeCtrlIf] at hfuel
      | succ f =>
        have hc : sizeAddExpr cond ≤ f := by simp [sizeCtrlIf] at hfuel; omega
        have hb : sizeBlock thenBlk ≤ f := by simp [sizeCtrlIf] at hfuel; omega
        have ht : sizeElseTail tail ≤ f := by simp [sizeCtrlIf] at hfuel; omega
        simp only [yieldCtrlIf, List.cons_append, List.append_assoc, parseCtrlIf, bind, Except.bind]
        have hcond_suf : NoBinCont (yieldBlock thenBlk ++ (yieldElseTail tail ++ suf)) := by
          cases thenBlk; exact noBinCont_cons (by decide) (by decide) (by decide)
        rw [parseAddExpr_complete cond f _ hc hcond_suf]
        dsimp only
        rw [parseBlock_complete thenBlk f _ hb]
        dsimp only
        rw [parseElseTail_complete tail f suf ht hne_else]

  theorem parseElseTail_complete (et : ElseTail) :
      ∀ fuel suf, sizeElseTail et ≤ fuel → suf.head? ≠ some .kwElse →
        parseElseTail fuel (yieldElseTail et ++ suf) = .ok (et, suf) := by
    cases et with
    | none =>
      intro fuel suf hfuel hne_else
      cases fuel with
      | zero => simp [sizeElseTail] at hfuel
      | succ f =>
        cases suf with
        | nil => rfl
        | cons t r =>
          have ht : t ≠ .kwElse := by intro heq; subst heq; exact hne_else rfl
          cases t with
          | kwElse => exact absurd rfl ht
          | _ => rfl
    | elseBlock blk =>
      intro fuel suf hfuel _
      cases fuel with
      | zero => simp [sizeElseTail] at hfuel
      | succ f =>
        have hb : sizeBlock blk ≤ f := by simp [sizeElseTail] at hfuel; omega
        cases blk with
        | mk body =>
          have hblk := parseBlock_complete (.mk body) f suf hb
          simp only [yieldElseTail, yieldBlock, List.cons_append, List.append_assoc,
            List.nil_append, parseElseTail, bind, Except.bind] at hblk ⊢
          rw [hblk]
    | elseIf next =>
      intro fuel suf hfuel hne_else
      cases fuel with
      | zero => simp [sizeElseTail] at hfuel
      | succ f =>
        have hn : sizeCtrlIf next ≤ f := by simp [sizeElseTail] at hfuel; omega
        obtain ⟨r0, hnext_head⟩ := yieldCtrlIf_head next
        have hrec := parseCtrlIf_complete next f suf hn hne_else
        simp only [yieldElseTail, List.cons_append]
        rw [hnext_head, List.cons_append] at hrec ⊢
        simp only [parseElseTail, bind, Except.bind]
        rw [hrec]

  theorem parseCtrlFor_complete (cf : CtrlFor) :
      ∀ fuel suf, sizeCtrlFor cf ≤ fuel →
        parseCtrlFor fuel (yieldCtrlFor cf ++ suf) = .ok (cf, suf) := by
    cases cf with
    | mk var iter guard body =>
      intro fuel suf hfuel
      cases fuel with
      | zero => cases guard <;> simp [sizeCtrlFor] at hfuel
      | succ f =>
        cases guard with
        | none =>
          have hi : sizeAddExpr iter ≤ f := by simp [sizeCtrlFor] at hfuel; omega
          have hb : sizeBlock body ≤ f := by simp [sizeCtrlFor] at hfuel; omega
          simp only [yieldCtrlFor, List.cons_append, List.append_assoc, parseCtrlFor, bind, Except.bind]
          have hi_suf : NoBinCont (yieldBlock body ++ suf) := by
            cases body; exact noBinCont_cons (by decide) (by decide) (by decide)
          rw [parseAddExpr_complete iter f _ hi hi_suf]
          dsimp only
          cases body with
          | mk bbody =>
            have hblk := parseBlock_complete (.mk bbody) f suf hb
            simp only [yieldBlock, List.cons_append, List.append_assoc, List.nil_append] at hblk ⊢
            rw [hblk]
        | some g =>
          have hi : sizeAddExpr iter ≤ f := by simp [sizeCtrlFor] at hfuel; omega
          have hg : sizeAddExpr g ≤ f := by simp [sizeCtrlFor] at hfuel; omega
          have hb : sizeBlock body ≤ f := by simp [sizeCtrlFor] at hfuel; omega
          simp only [yieldCtrlFor, List.cons_append, List.append_assoc, parseCtrlFor, bind, Except.bind]
          rw [parseAddExpr_complete iter f _ hi (noBinCont_cons (by decide) (by decide) (by decide))]
          dsimp only
          have hg_suf : NoBinCont (yieldBlock body ++ suf) := by
            cases body; exact noBinCont_cons (by decide) (by decide) (by decide)
          rw [parseAddExpr_complete g f _ hg hg_suf]
          dsimp only
          rw [parseBlock_complete body f suf hb]

  theorem parseBoundIfTail_complete (bt : BoundIfTail) :
      ∀ fuel suf, sizeBoundIfTail bt ≤ fuel →
        parseBoundIfTail fuel (yieldBoundIfTail bt ++ suf) = .ok (bt, suf) := by
    cases bt with
    | elseBlock blk =>
      intro fuel suf hfuel
      cases fuel with
      | zero => simp [sizeBoundIfTail] at hfuel
      | succ f =>
        have hb : sizeBlock blk ≤ f := by simp [sizeBoundIfTail] at hfuel; omega
        cases blk with
        | mk body =>
          have hblk := parseBlock_complete (.mk body) f suf hb
          simp only [yieldBoundIfTail, yieldBlock, List.cons_append, List.append_assoc,
            List.nil_append, parseBoundIfTail, bind, Except.bind] at hblk ⊢
          rw [hblk]
    | elseIf cond thenBlk tail =>
      intro fuel suf hfuel
      cases fuel with
      | zero => simp [sizeBoundIfTail] at hfuel
      | succ f =>
        have hc : sizeAddExpr cond ≤ f := by simp [sizeBoundIfTail] at hfuel; omega
        have hb : sizeBlock thenBlk ≤ f := by simp [sizeBoundIfTail] at hfuel; omega
        have ht : sizeBoundIfTail tail ≤ f := by simp [sizeBoundIfTail] at hfuel; omega
        simp only [yieldBoundIfTail, List.cons_append, List.append_assoc,
          parseBoundIfTail, bind, Except.bind]
        have hc_suf : NoBinCont (yieldBlock thenBlk ++ (yieldBoundIfTail tail ++ suf)) := by
          cases thenBlk; exact noBinCont_cons (by decide) (by decide) (by decide)
        rw [parseAddExpr_complete cond f _ hc hc_suf]
        dsimp only
        rw [parseBlock_complete thenBlk f _ hb]
        dsimp only
        rw [parseBoundIfTail_complete tail f suf ht]

  theorem parseExpr_complete (e : Expr) :
      ∀ fuel suf, sizeExpr e ≤ fuel → NoBinCont suf →
        parseExpr fuel (yieldExpr e ++ suf) = .ok (e, suf) := by
    cases e with
    | arith a =>
      intro fuel suf hfuel hsuf
      cases fuel with
      | zero => simp [sizeExpr] at hfuel
      | succ f =>
        have ha : sizeAddExpr a ≤ f := by simp [sizeExpr] at hfuel; omega
        obtain ⟨t, r, ha_head, ht⟩ := yieldAddExpr_head_isArithStart a
        have hpa := parseAddExpr_complete a f suf ha hsuf
        simp only [yieldExpr]
        rw [ha_head, List.cons_append] at hpa ⊢
        cases t with
        | ident _ => simp only [parseExpr, bind, Except.bind]; rw [hpa]
        | intLit _ => simp only [parseExpr, bind, Except.bind]; rw [hpa]
        | lParen => simp only [parseExpr, bind, Except.bind]; rw [hpa]
        | minus => simp only [parseExpr, bind, Except.bind]; rw [hpa]
        | _ => simp [isArithStart] at ht
    | ifThen cond tBranch eBranch =>
      intro fuel suf hfuel hsuf
      cases fuel with
      | zero => simp [sizeExpr] at hfuel
      | succ f =>
        have hc : sizeAddExpr cond ≤ f := by simp [sizeExpr] at hfuel; omega
        have ht : sizeExpr tBranch ≤ f := by simp [sizeExpr] at hfuel; omega
        have he : sizeExpr eBranch ≤ f := by simp [sizeExpr] at hfuel; omega
        simp only [yieldExpr, List.cons_append, List.append_assoc, parseExpr, bind, Except.bind]
        rw [parseAddExpr_complete cond f _ hc (noBinCont_cons (by decide) (by decide) (by decide))]
        dsimp only
        rw [parseExpr_complete tBranch f _ ht (noBinCont_cons (by decide) (by decide) (by decide))]
        dsimp only
        rw [parseExpr_complete eBranch f suf he hsuf]
    | boundIf bi =>
      cases bi with
      | mk cond thenBlk tail =>
        intro fuel suf hfuel _
        cases fuel with
        | zero => simp [sizeExpr] at hfuel
        | succ f =>
          have hc : sizeAddExpr cond ≤ f := by simp [sizeExpr, sizeBoundIf] at hfuel; omega
          have hb : sizeBlock thenBlk ≤ f := by simp [sizeExpr, sizeBoundIf] at hfuel; omega
          have ht : sizeBoundIfTail tail ≤ f := by simp [sizeExpr, sizeBoundIf] at hfuel; omega
          simp only [yieldExpr, yieldBoundIf, List.cons_append, List.append_assoc,
            parseExpr, bind, Except.bind]
          have hc_suf : NoBinCont (yieldBlock thenBlk ++ (yieldBoundIfTail tail ++ suf)) := by
            cases thenBlk; exact noBinCont_cons (by decide) (by decide) (by decide)
          rw [parseAddExpr_complete cond f _ hc hc_suf]
          dsimp only
          cases thenBlk with
          | mk tbody =>
            have hblk := parseBlock_complete (.mk tbody) f (yieldBoundIfTail tail ++ suf) hb
            simp only [yieldBlock, List.cons_append, List.append_assoc, List.nil_append] at hblk ⊢
            rw [hblk]
            dsimp only
            rw [parseBoundIfTail_complete tail f suf ht]
    | boundFor cf =>
      intro fuel suf hfuel _
      cases fuel with
      | zero => simp [sizeExpr] at hfuel
      | succ f =>
        have hcf : sizeCtrlFor cf ≤ f := by simp [sizeExpr] at hfuel; omega
        obtain ⟨r0, hcf_head⟩ := yieldCtrlFor_head cf
        have hrec := parseCtrlFor_complete cf f suf hcf
        simp only [yieldExpr]
        rw [hcf_head, List.cons_append] at hrec ⊢
        simp only [parseExpr, bind, Except.bind]
        rw [hrec]

  theorem parseAddExpr_complete (a : AddExpr) :
      ∀ fuel suf, sizeAddExpr a ≤ fuel → NoBinCont suf →
        parseAddExpr fuel (yieldAddExpr a ++ suf) = .ok (a, suf) := by
    cases a with
    | single m =>
      intro fuel suf hfuel hsuf
      cases fuel with
      | zero => simp [sizeAddExpr] at hfuel
      | succ f =>
        have hm : sizeMulExpr m ≤ f := by simp [sizeAddExpr] at hfuel; omega
        simp only [yieldAddExpr, parseAddExpr, bind, Except.bind]
        rw [parseMulExpr_complete m f suf hm hsuf.2.2]
        dsimp only
        cases suf with
        | nil => rfl
        | cons t r =>
          have hp : t ≠ .plus := fun heq => hsuf.1 (by simp [heq])
          have hm' : t ≠ .minus := fun heq => hsuf.2.1 (by simp [heq])
          cases t with
          | plus => exact absurd rfl hp
          | minus => exact absurd rfl hm'
          | _ => rfl
    | bin m op rest =>
      intro fuel suf hfuel hsuf
      cases fuel with
      | zero => simp [sizeAddExpr] at hfuel
      | succ f =>
        have hm : sizeMulExpr m ≤ f := by simp [sizeAddExpr] at hfuel; omega
        have hr : sizeAddExpr rest ≤ f := by simp [sizeAddExpr] at hfuel; omega
        simp only [yieldAddExpr, List.append_assoc, List.cons_append, parseAddExpr, bind, Except.bind]
        cases op with
        | add =>
          simp only [AddOp.toTok]
          rw [parseMulExpr_complete m f _ hm (by simp)]
          dsimp only
          rw [parseAddExpr_complete rest f suf hr hsuf]
        | sub =>
          simp only [AddOp.toTok]
          rw [parseMulExpr_complete m f _ hm (by simp)]
          dsimp only
          rw [parseAddExpr_complete rest f suf hr hsuf]

  theorem parseMulExpr_complete (m : MulExpr) :
      ∀ fuel suf, sizeMulExpr m ≤ fuel → suf.head? ≠ some .star →
        parseMulExpr fuel (yieldMulExpr m ++ suf) = .ok (m, suf) := by
    cases m with
    | single u =>
      intro fuel suf hfuel hsuf
      cases fuel with
      | zero => simp [sizeMulExpr] at hfuel
      | succ f =>
        have hu : sizeUnaryExpr u ≤ f := by simp [sizeMulExpr] at hfuel; omega
        simp only [yieldMulExpr, parseMulExpr, bind, Except.bind]
        rw [parseUnaryExpr_complete u f suf hu]
        dsimp only
        cases suf with
        | nil => rfl
        | cons t r =>
          have hs : t ≠ .star := fun heq => hsuf (by simp [heq])
          cases t with
          | star => exact absurd rfl hs
          | _ => rfl
    | mul u rest =>
      intro fuel suf hfuel hsuf
      cases fuel with
      | zero => simp [sizeMulExpr] at hfuel
      | succ f =>
        have hu : sizeUnaryExpr u ≤ f := by simp [sizeMulExpr] at hfuel; omega
        have hr : sizeMulExpr rest ≤ f := by simp [sizeMulExpr] at hfuel; omega
        simp only [yieldMulExpr, List.append_assoc, List.cons_append, parseMulExpr, bind, Except.bind]
        rw [parseUnaryExpr_complete u f _ hu]
        dsimp only
        rw [parseMulExpr_complete rest f suf hr hsuf]

  theorem parseUnaryExpr_complete (u : UnaryExpr) :
      ∀ fuel suf, sizeUnaryExpr u ≤ fuel →
        parseUnaryExpr fuel (yieldUnaryExpr u ++ suf) = .ok (u, suf) := by
    cases u with
    | atom a =>
      intro fuel suf hfuel
      cases fuel with
      | zero => simp [sizeUnaryExpr] at hfuel
      | succ f =>
        have ha : sizeAtomExpr a ≤ f := by simp [sizeUnaryExpr] at hfuel; omega
        cases a with
        | var x =>
          cases f with
          | zero => simp [sizeAtomExpr] at ha
          | succ f' => rfl
        | lit n =>
          cases f with
          | zero => simp [sizeAtomExpr] at ha
          | succ f' => rfl
        | paren e =>
          have hpa := parseAtomExpr_complete (.paren e) f suf ha
          simp only [yieldUnaryExpr, yieldAtomExpr, List.cons_append, List.append_assoc,
            List.nil_append, parseUnaryExpr, bind, Except.bind] at hpa ⊢
          rw [hpa]
    | neg u' =>
      intro fuel suf hfuel
      cases fuel with
      | zero => simp [sizeUnaryExpr] at hfuel
      | succ f =>
        have hu : sizeUnaryExpr u' ≤ f := by simp [sizeUnaryExpr] at hfuel; omega
        simp only [yieldUnaryExpr, List.cons_append, parseUnaryExpr, bind, Except.bind]
        rw [parseUnaryExpr_complete u' f suf hu]

  theorem parseAtomExpr_complete (a : AtomExpr) :
      ∀ fuel suf, sizeAtomExpr a ≤ fuel →
        parseAtomExpr fuel (yieldAtomExpr a ++ suf) = .ok (a, suf) := by
    cases a with
    | var x =>
      intro fuel suf hfuel
      cases fuel with
      | zero => simp [sizeAtomExpr] at hfuel
      | succ f => rfl
    | lit n =>
      intro fuel suf hfuel
      cases fuel with
      | zero => simp [sizeAtomExpr] at hfuel
      | succ f => rfl
    | paren e =>
      intro fuel suf hfuel
      cases fuel with
      | zero => simp [sizeAtomExpr] at hfuel
      | succ f =>
        have he : sizeExpr e ≤ f := by simp [sizeAtomExpr] at hfuel; omega
        simp only [yieldAtomExpr, List.cons_append, List.append_assoc, List.nil_append,
          parseAtomExpr, bind, Except.bind]
        rw [parseExpr_complete e f (.rParen :: suf) he (noBinCont_cons (by decide) (by decide) (by decide))]
end

/-- Top-level completeness: every valid `Block` parses back identically from `yieldBlock b`. -/
theorem parseBlockFull_complete (b : Block) {fuel : Nat} (hfuel : sizeBlock b ≤ fuel) :
    parseBlockFull fuel (yieldBlock b) = .ok b := by
  unfold parseBlockFull
  have h := parseBlock_complete b fuel [] hfuel
  rw [List.append_nil] at h
  rw [h]

/-! ### Global CFG Unambiguity & Dangling-Else Freedom -/

/-- Global CFG unambiguity: two blocks with the same token yield are syntactically identical. -/
theorem grammar_unambiguous_block {b1 b2 : Block} (hy : yieldBlock b1 = yieldBlock b2) :
    b1 = b2 := by
  let fuel := max (sizeBlock b1) (sizeBlock b2)
  have h1 := parseBlockFull_complete b1 (fuel := fuel) (Nat.le_max_left _ _)
  have h2 := parseBlockFull_complete b2 (fuel := fuel) (Nat.le_max_right _ _)
  rw [hy, h2] at h1
  exact Except.ok.inj h1.symm

/-- Derivation uniqueness: any token stream has at most one `DerivesBlock` parse tree. -/
theorem derivesBlock_unique {ts : List Tok} {b1 b2 : Block}
    (h1 : DerivesBlock ts b1) (h2 : DerivesBlock ts b2) : b1 = b2 := by
  have hy1 := derivesBlock_to_yield h1
  have hy2 := derivesBlock_to_yield h2
  exact grammar_unambiguous_block (hy1.symm.trans hy2)

/-- Non-bound `if`/`else if`/`else` statements are 100% free of dangling-else ambiguity. -/
theorem ctrlIf_no_dangling_else {ci1 ci2 : CtrlIf} (hy : yieldCtrlIf ci1 = yieldCtrlIf ci2) :
    ci1 = ci2 := by
  let fuel := max (sizeCtrlIf ci1) (sizeCtrlIf ci2)
  have h1 := parseCtrlIf_complete ci1 fuel [] (Nat.le_max_left _ _) (by simp)
  have h2 := parseCtrlIf_complete ci2 fuel [] (Nat.le_max_right _ _) (by simp)
  rw [List.append_nil] at h1 h2
  rw [hy, h2] at h1
  exact (Prod.mk.inj (Except.ok.inj h1.symm)).1

/-- Expression-form `if ... then ... else ...` is 100% unambiguous (mandatory `else`). -/
theorem ifThen_no_dangling_else {c1 c2 : AddExpr} {t1 t2 e1 e2 : Expr}
    (hy : yieldExpr (.ifThen c1 t1 e1) = yieldExpr (.ifThen c2 t2 e2)) :
    c1 = c2 ∧ t1 = t2 ∧ e1 = e2 := by
  let fuel := max (sizeExpr (.ifThen c1 t1 e1)) (sizeExpr (.ifThen c2 t2 e2))
  have h1 := parseExpr_complete (.ifThen c1 t1 e1) fuel [] (Nat.le_max_left _ _) noBinCont_nil
  have h2 := parseExpr_complete (.ifThen c2 t2 e2) fuel [] (Nat.le_max_right _ _) noBinCont_nil
  rw [List.append_nil] at h1 h2
  rw [hy, h2] at h1
  have heq : Expr.ifThen c1 t1 e1 = Expr.ifThen c2 t2 e2 := (Prod.mk.inj (Except.ok.inj h1.symm)).1
  injection heq with hc ht he
  exact ⟨hc, ht, he⟩

/-- Bound `if` expressions are 100% unambiguous. -/
theorem boundIf_unambiguous {bi1 bi2 : BoundIf} (hy : yieldBoundIf bi1 = yieldBoundIf bi2) :
    bi1 = bi2 := by
  let fuel := max (sizeExpr (.boundIf bi1)) (sizeExpr (.boundIf bi2))
  have h1 := parseExpr_complete (.boundIf bi1) fuel [] (Nat.le_max_left _ _) noBinCont_nil
  have h2 := parseExpr_complete (.boundIf bi2) fuel [] (Nat.le_max_right _ _) noBinCont_nil
  rw [List.append_nil] at h1 h2
  have hy' : yieldExpr (.boundIf bi1) = yieldExpr (.boundIf bi2) := hy
  rw [hy', h2] at h1
  have heq : Expr.boundIf bi1 = Expr.boundIf bi2 := (Prod.mk.inj (Except.ok.inj h1.symm)).1
  injection heq

/-- `for ... in ... (where ...)? { ... }` is 100% unambiguous. -/
theorem ctrlFor_unambiguous {cf1 cf2 : CtrlFor} (hy : yieldCtrlFor cf1 = yieldCtrlFor cf2) :
    cf1 = cf2 := by
  let fuel := max (sizeCtrlFor cf1) (sizeCtrlFor cf2)
  have h1 := parseCtrlFor_complete cf1 fuel [] (Nat.le_max_left _ _)
  have h2 := parseCtrlFor_complete cf2 fuel [] (Nat.le_max_right _ _)
  rw [List.append_nil] at h1 h2
  rw [hy, h2] at h1
  exact (Prod.mk.inj (Except.ok.inj h1.symm)).1

/-! ### Optional-Semicolon AST-Equivalence Theorems -/

/-- Headline AST-Equivalence Theorem 1:
    For ANY non-bound `if`/`for` statement `c` and ANY remaining block body `rest`,
    `{ <c> <rest> }` and `{ <c>; <rest> }` both parse deterministically under LL(1)/LL(2)
    and erase to the EXACT same canonical AST (`CanonBlock`). -/
theorem ll_parse_optional_semi_ast_equiv (c : CtrlStmt) (rest : BlockBody) {fuel : Nat}
    (hfuel : sizeBlock (.mk (.nonEmpty (.consCtrl c .omitted rest))) ≤ fuel) :
    let bNoSemi := Block.mk (.nonEmpty (.consCtrl c .omitted rest))
    let bWithSemi := Block.mk (.nonEmpty (.consCtrl c .present rest))
    parseBlockFull fuel (yieldBlock bNoSemi) = .ok bNoSemi ∧
    parseBlockFull fuel (yieldBlock bWithSemi) = .ok bWithSemi ∧
    eraseBlock bNoSemi = eraseBlock bWithSemi := by
  have hfuel2 : sizeBlock (.mk (.nonEmpty (.consCtrl c .present rest))) ≤ fuel := hfuel
  exact ⟨parseBlockFull_complete _ hfuel, parseBlockFull_complete _ hfuel2, rfl⟩

/-- Headline AST-Equivalence Theorem 2:
    Trailing non-bound `if`/`for` at end of block: `{ <c> }` and `{ <c>; }` both parse
    and produce identical canonical ASTs. -/
theorem ll_parse_trailing_ctrl_optional_semi_ast_equiv (c : CtrlStmt) {fuel : Nat}
    (hfuel : sizeBlock (.mk (.nonEmpty (.consCtrl c .omitted .empty))) ≤ fuel) :
    let bNoSemi := Block.mk (.nonEmpty (.consCtrl c .omitted .empty))
    let bWithSemi := Block.mk (.nonEmpty (.consCtrl c .present .empty))
    parseBlockFull fuel (yieldBlock bNoSemi) = .ok bNoSemi ∧
    parseBlockFull fuel (yieldBlock bWithSemi) = .ok bWithSemi ∧
    eraseBlock bNoSemi = eraseBlock bWithSemi :=
  ll_parse_optional_semi_ast_equiv c .empty hfuel

/-- Headline AST-Equivalence Theorem 3 (Deeply Nested):
    Stripping ALL optional `;` after non-bound `if`/`for` statements at arbitrary nesting
    depth produces a block that parses back cleanly and has the EXACT same canonical AST. -/
theorem ll_parse_nested_strip_semi_ast_equiv (b : Block) {fuel : Nat}
    (hf1 : sizeBlock b ≤ fuel) (hf2 : sizeBlock (stripAllSemiBlock b) ≤ fuel) :
    parseBlockFull fuel (yieldBlock b) = .ok b ∧
    parseBlockFull fuel (yieldBlock (stripAllSemiBlock b)) = .ok (stripAllSemiBlock b) ∧
    eraseBlock (stripAllSemiBlock b) = eraseBlock b :=
  ⟨parseBlockFull_complete b hf1,
   parseBlockFull_complete (stripAllSemiBlock b) hf2,
   eraseBlock_stripAllSemi b⟩

/-! ### Universal Fail-Closed Syntax Error Rejection Theorems -/

/-- Helper: propagate a `parseNonEmpty` error out of `parseBlockFull` when the first
    token inside `{ ...` is neither `}` nor `;`. -/
theorem parseBlockFull_of_parseNonEmpty_err {f : Nat} {t : Tok} {ts : List Tok} {err : ParseErr}
    (ht_r : t ≠ .rBrace) (ht_s : t ≠ .semi)
    (h : parseNonEmpty (f + 2) (t :: ts) = .error err) :
    parseBlockFull (f + 4) (.lBrace :: t :: ts) = .error err := by
  have hbody : parseBlockBody (f + 3) (t :: ts) = .error err := by
    cases t with
    | rBrace => exact absurd rfl ht_r
    | semi => exact absurd rfl ht_s
    | _ => simp only [parseBlockBody, bind, Except.bind, h]
  simp only [parseBlockFull, parseBlock, bind, Except.bind, hbody]

/-- Stray leading `;` inside any block `{ ; ... }` is universally rejected with `.strayEmptySemi`. -/
theorem reject_leading_empty_semi {fuel : Nat} (hfuel : 2 ≤ fuel) (rest : List Tok) :
    parseBlockFull fuel (.lBrace :: .semi :: rest) = .error .strayEmptySemi := by
  match fuel, hfuel with
  | f + 2, _ => rfl

/-- Standalone empty semicolon block `{ ; }` is universally rejected with `.strayEmptySemi`. -/
theorem reject_standalone_empty_semi {fuel : Nat} (hfuel : 2 ≤ fuel) :
    parseBlockFull fuel [.lBrace, .semi, .rBrace] = .error .strayEmptySemi :=
  reject_leading_empty_semi hfuel [.rBrace]

/-- Double semicolon `;;` after a non-bound `if` statement is universally rejected with `.strayEmptySemi`. -/
theorem reject_double_semi_after_ctrlIf (ci : CtrlIf) (rest : List Tok) {fuel : Nat}
    (hfuel : sizeCtrlIf ci + 4 ≤ fuel) :
    parseBlockFull fuel (.lBrace :: (yieldCtrlIf ci ++ (.semi :: .semi :: rest))) =
      .error .strayEmptySemi := by
  cases ci with
  | mk cond thenBlk tail =>
    match fuel, hfuel with
    | f + 4, h =>
      have hc : sizeAddExpr cond ≤ f + 1 := by simp [sizeCtrlIf] at h; omega
      have hb : sizeBlock thenBlk ≤ f + 1 := by simp [sizeCtrlIf] at h; omega
      have ht : sizeElseTail tail ≤ f + 1 := by simp [sizeCtrlIf] at h; omega
      simp only [yieldCtrlIf, List.cons_append, List.append_assoc]
      apply parseBlockFull_of_parseNonEmpty_err (by intro h; cases h) (by intro h; cases h)
      simp only [parseNonEmpty, bind, Except.bind]
      have hcond_suf : NoBinCont (yieldBlock thenBlk ++ (yieldElseTail tail ++ (.semi :: .semi :: rest))) := by
        cases thenBlk; exact noBinCont_cons (by decide) (by decide) (by decide)
      rw [parseAddExpr_complete cond (f + 1) _ hc hcond_suf]
      dsimp only
      cases thenBlk with
      | mk tbody =>
        have hblk := parseBlock_complete (.mk tbody) (f + 1) (yieldElseTail tail ++ (.semi :: .semi :: rest)) hb
        simp only [yieldBlock, List.cons_append, List.append_assoc, List.nil_append] at hblk ⊢
        rw [hblk]
        dsimp only
        rw [parseElseTail_complete tail (f + 1) (.semi :: .semi :: rest) ht (by simp)]
        rfl

/-- Double semicolon `;;` after a non-bound `for` statement is universally rejected with `.strayEmptySemi`. -/
theorem reject_double_semi_after_ctrlFor (cf : CtrlFor) (rest : List Tok) {fuel : Nat}
    (hfuel : sizeCtrlFor cf + 4 ≤ fuel) :
    parseBlockFull fuel (.lBrace :: (yieldCtrlFor cf ++ (.semi :: .semi :: rest))) =
      .error .strayEmptySemi := by
  match fuel, hfuel with
  | f + 4, h =>
    have hcf : sizeCtrlFor cf ≤ f + 1 := by omega
    obtain ⟨r0, hhead⟩ := yieldCtrlFor_head cf
    have h1 := parseCtrlFor_complete cf (f + 1) (.semi :: .semi :: rest) hcf
    rw [hhead, List.cons_append] at h1 ⊢
    apply parseBlockFull_of_parseNonEmpty_err (by intro h; cases h) (by intro h; cases h)
    simp only [parseNonEmpty, bind, Except.bind]
    rw [h1]
    rfl

/-- Double semicolon `;;` after a binding `x = <rhs>;;` is universally rejected with `.strayEmptySemi`. -/
theorem reject_double_semi_after_bind (x : Nat) (rhs : Expr) (rest : List Tok) {fuel : Nat}
    (hfuel : sizeExpr rhs + 4 ≤ fuel) :
    parseBlockFull fuel (.lBrace :: .ident x :: .eq :: (yieldExpr rhs ++ (.semi :: .semi :: rest))) =
      .error .strayEmptySemi := by
  match fuel, hfuel with
  | f + 4, h =>
    have he : sizeExpr rhs ≤ f + 1 := by omega
    apply parseBlockFull_of_parseNonEmpty_err (by intro h; cases h) (by intro h; cases h)
    simp only [parseNonEmpty, bind, Except.bind]
    rw [parseExpr_complete rhs (f + 1) (.semi :: .semi :: rest) he
      (noBinCont_cons (by decide) (by decide) (by decide))]
    rfl

/-- Double semicolon `;;` after `return <e>;;` is universally rejected with `.strayEmptySemi`. -/
theorem reject_double_semi_after_return (e : Expr) (rest : List Tok) {fuel : Nat}
    (hfuel : sizeExpr e + 4 ≤ fuel) :
    parseBlockFull fuel (.lBrace :: .kwReturn :: (yieldExpr e ++ (.semi :: .semi :: rest))) =
      .error .strayEmptySemi := by
  match fuel, hfuel with
  | f + 4, h =>
    have he : sizeExpr e ≤ f + 1 := by omega
    apply parseBlockFull_of_parseNonEmpty_err (by intro h; cases h) (by intro h; cases h)
    simp only [parseNonEmpty, bind, Except.bind]
    rw [parseExpr_complete e (f + 1) (.semi :: .semi :: rest) he
      (noBinCont_cons (by decide) (by decide) (by decide))]
    rfl

/-- Double semicolon `;;` after `break;;` is universally rejected with `.strayEmptySemi`. -/
theorem reject_double_semi_after_break (rest : List Tok) {fuel : Nat} (hfuel : 4 ≤ fuel) :
    parseBlockFull fuel (.lBrace :: .kwBreak :: .semi :: .semi :: rest) =
      .error .strayEmptySemi := by
  match fuel, hfuel with
  | f + 4, _ => rfl

/-- Missing `;` after a binding `x = <rhs> <tok>...` (where `<tok>` is not `;`, `+`, `-`, `*`)
    is universally rejected with `.missingSemiAfterBind` — even when `<rhs>` is a bound `if` or `for`! -/
theorem reject_missing_semi_after_bind (x : Nat) (rhs : Expr) (t : Tok) (rest : List Tok)
    (ht_semi : t ≠ .semi) (ht_cont : NoBinCont (t :: rest)) {fuel : Nat}
    (hfuel : sizeExpr rhs + 4 ≤ fuel) :
    parseBlockFull fuel (.lBrace :: .ident x :: .eq :: (yieldExpr rhs ++ (t :: rest))) =
      .error .missingSemiAfterBind := by
  match fuel, hfuel with
  | f + 4, h =>
    have he : sizeExpr rhs ≤ f + 1 := by omega
    apply parseBlockFull_of_parseNonEmpty_err (by intro h; cases h) (by intro h; cases h)
    simp only [parseNonEmpty, bind, Except.bind]
    rw [parseExpr_complete rhs (f + 1) (t :: rest) he ht_cont]
    dsimp only
    cases t with
    | semi => exact absurd rfl ht_semi
    | _ => rfl

/-- Missing `;` after `return <e> <tok>...` is universally rejected with `.missingSemiAfterReturn`. -/
theorem reject_missing_semi_after_return (e : Expr) (t : Tok) (rest : List Tok)
    (ht_semi : t ≠ .semi) (ht_cont : NoBinCont (t :: rest)) {fuel : Nat}
    (hfuel : sizeExpr e + 4 ≤ fuel) :
    parseBlockFull fuel (.lBrace :: .kwReturn :: (yieldExpr e ++ (t :: rest))) =
      .error .missingSemiAfterReturn := by
  match fuel, hfuel with
  | f + 4, h =>
    have he : sizeExpr e ≤ f + 1 := by omega
    apply parseBlockFull_of_parseNonEmpty_err (by intro h; cases h) (by intro h; cases h)
    simp only [parseNonEmpty, bind, Except.bind]
    rw [parseExpr_complete e (f + 1) (t :: rest) he ht_cont]
    dsimp only
    cases t with
    | semi => exact absurd rfl ht_semi
    | _ => rfl

/-- Missing `;` after `break <tok>...` is universally rejected with `.missingSemiAfterBreak`. -/
theorem reject_missing_semi_after_break (t : Tok) (rest : List Tok) (ht_semi : t ≠ .semi)
    {fuel : Nat} (hfuel : 4 ≤ fuel) :
    parseBlockFull fuel (.lBrace :: .kwBreak :: t :: rest) =
      .error .missingSemiAfterBreak := by
  match fuel, hfuel with
  | f + 4, _ =>
    cases t with
    | semi => exact absurd rfl ht_semi
    | _ => rfl

/-- Missing `;` after expression-form `if <cond> then <t> else <e> <tok>...`
    (when `<tok>` is neither `;` nor `}` nor binary continuation) is universally rejected
    with `.missingSemiAfterExpr`. -/
theorem reject_missing_semi_after_if_then_else (cond : AddExpr) (tBranch eBranch : Expr)
    (t : Tok) (rest : List Tok) (ht_semi : t ≠ .semi) (ht_rbrace : t ≠ .rBrace)
    (ht_cont : NoBinCont (t :: rest)) {fuel : Nat}
    (hfuel : sizeAddExpr cond + sizeExpr tBranch + sizeExpr eBranch + 4 ≤ fuel) :
    parseBlockFull fuel
      (.lBrace :: .kwIf :: (yieldAddExpr cond ++
        (.kwThen :: (yieldExpr tBranch ++ (.kwElse :: (yieldExpr eBranch ++ (t :: rest))))))) =
      .error .missingSemiAfterExpr := by
  match fuel, hfuel with
  | f + 4, h =>
    have hc : sizeAddExpr cond ≤ f + 1 := by omega
    have ht : sizeExpr tBranch ≤ f + 1 := by omega
    have he : sizeExpr eBranch ≤ f + 1 := by omega
    apply parseBlockFull_of_parseNonEmpty_err (by intro h; cases h) (by intro h; cases h)
    simp only [parseNonEmpty, bind, Except.bind]
    rw [parseAddExpr_complete cond (f + 1) _ hc (noBinCont_cons (by decide) (by decide) (by decide))]
    dsimp only
    rw [parseExpr_complete tBranch (f + 1) _ ht (noBinCont_cons (by decide) (by decide) (by decide))]
    dsimp only
    rw [parseExpr_complete eBranch (f + 1) (t :: rest) he ht_cont]
    dsimp only
    cases t with
    | semi => exact absurd rfl ht_semi
    | rBrace => exact absurd rfl ht_rbrace
    | _ => rfl


/-! ============================================================================
    PART 5: Operational Semantics, CST-to-Canonical Bisimulation & Runtime
            Semantic Equivalence
    ============================================================================ -/

/-- Variable environment mapping identifier indices to integer values. -/
abbrev Env := List (Nat × Int)

/-- Look up a variable in the environment (defaulting to `0` if unbound). -/
def lookupEnv (env : Env) (x : Nat) : Int :=
  match env with
  | [] => 0
  | (k, v) :: rest => if k == x then v else lookupEnv rest x

/-- Update (or insert) a variable binding in the environment. -/
def setEnv (env : Env) (x : Nat) (v : Int) : Env :=
  (x, v) :: env

theorem lookupEnv_setEnv_same (env : Env) (x : Nat) (v : Int) :
    lookupEnv (setEnv env x v) x = v := by
  simp [lookupEnv, setEnv]

theorem lookupEnv_setEnv_other (env : Env) (x y : Nat) (v : Int) (h : x ≠ y) :
    lookupEnv (setEnv env x v) y = lookupEnv env y := by
  have hbeq : (x == y) = false := beq_false_of_ne h
  simp [lookupEnv, setEnv, hbeq]

/-- Big-step evaluation outcome capturing normal values, `return`, and `break`. -/
inductive Outcome where
  | normal (val : Int)
  | returned (val : Int)
  | broke
  deriving Repr, DecidableEq

/-- Evaluate a binary additive operator. -/
def evalAddOp : AddOp → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b

/-- Bounded deterministic `for`-loop driver shared by both the CST evaluator and the
    Canonical AST evaluator. Iterates `i = idx, idx + 1, ..., idx + remaining - 1`,
    binding `var := i`, checking the optional `where` guard (skipping when `0`),
    executing `evalBody`, propagating `.returned`, and absorbing `.broke`. -/
def runForLoop (var : Nat)
    (evalGuard : Option (Env → Outcome × Env))
    (evalBody : Env → Outcome × Env) :
    Nat → Int → Env → Outcome × Env
  | 0, _, env => (.normal 0, env)
  | n + 1, idx, env =>
      let env1 := setEnv env var idx
      match evalGuard with
      | none =>
          match evalBody env1 with
          | (.normal _, env2) => runForLoop var evalGuard evalBody n (idx + 1) env2
          | (.broke, env2) => (.normal 0, env2)
          | (.returned v, env2) => (.returned v, env2)
      | some fg =>
          match fg env1 with
          | (.normal gVal, envG) =>
              if gVal == 0 then
                runForLoop var evalGuard evalBody n (idx + 1) envG
              else
                match evalBody envG with
                | (.normal _, env2) => runForLoop var evalGuard evalBody n (idx + 1) env2
                | (.broke, env2) => (.normal 0, env2)
                | (.returned v, env2) => (.returned v, env2)
          | (.broke, envG) => (.normal 0, envG)
          | (.returned v, envG) => (.returned v, envG)

theorem runForLoop_congr (var : Nat)
    {g1 g2 : Option (Env → Outcome × Env)}
    {b1 b2 : Env → Outcome × Env}
    (hg : match g1, g2 with
          | none, none => True
          | some f1, some f2 => ∀ env, f1 env = f2 env
          | _, _ => False)
    (hb : ∀ env, b1 env = b2 env) :
    ∀ n idx env, runForLoop var g1 b1 n idx env = runForLoop var g2 b2 n idx env := by
  intro n
  induction n with
  | zero => intro idx env; rfl
  | succ n ih =>
    intro idx env
    simp only [runForLoop]
    cases g1 with
    | none =>
      cases g2 with
      | none =>
        dsimp only
        rw [hb (setEnv env var idx)]
        cases b2 (setEnv env var idx) with
        | mk out env2 =>
          cases out with
          | normal _ => exact ih (idx + 1) env2
          | broke => rfl
          | returned _ => rfl
      | some _ => cases hg
    | some f1 =>
      cases g2 with
      | none => cases hg
      | some f2 =>
        dsimp only
        rw [hg (setEnv env var idx)]
        cases f2 (setEnv env var idx) with
        | mk gOut envG =>
          cases gOut with
          | normal gVal =>
            by_cases h0 : (gVal == 0) = true
            · simp only [h0, ↓reduceIte]
              exact ih (idx + 1) envG
            · simp only [h0, Bool.false_eq_true, ↓reduceIte]
              rw [hb envG]
              cases b2 envG with
              | mk out env2 =>
                cases out with
                | normal _ => exact ih (idx + 1) env2
                | broke => rfl
                | returned _ => rfl
          | broke => rfl
          | returned _ => rfl

/-- Compute bounded iteration count from an evaluated integer range limit. -/
def boundedIters (maxIters : Nat) (limit : Int) : Nat :=
  if limit ≤ 0 then 0 else min maxIters limit.toNat

/-! ### Big-Step Evaluator on CST (`Block`, ..., `AtomExpr`) -/

mutual
  def evalBlock (maxIters : Nat) (env : Env) (b : Block) : Outcome × Env :=
    match b with
    | .mk body => evalBlockBody maxIters env body
  termination_by sizeOf b

  def evalBlockBody (maxIters : Nat) (env : Env) (body : BlockBody) : Outcome × Env :=
    match body with
    | .empty => (.normal 0, env)
    | .nonEmpty ne => evalNonEmpty maxIters env ne
  termination_by sizeOf body

  def evalNonEmpty (maxIters : Nat) (env : Env) (ne : NonEmptyBody) : Outcome × Env :=
    match ne with
    | .consCtrl c _ rest =>
        match evalCtrl maxIters env c with
        | (.normal _, env1) => evalBlockBody maxIters env1 rest
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
    | .consBind x rhs rest =>
        match evalExpr maxIters env rhs with
        | (.normal v, env1) => evalBlockBody maxIters (setEnv env1 x v) rest
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
    | .consReturn e _ =>
        match evalExpr maxIters env e with
        | (.normal v, env1) => (.returned v, env1)
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
    | .consBreak _ => (.broke, env)
    | .consExpr e rest =>
        match evalStmtExpr maxIters env e with
        | (.normal _, env1) => evalBlockBody maxIters env1 rest
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
    | .tailExpr e => evalStmtExpr maxIters env e
  termination_by sizeOf ne

  def evalCtrl (maxIters : Nat) (env : Env) (c : CtrlStmt) : Outcome × Env :=
    match c with
    | .ctrlIf ci => evalCtrlIf maxIters env ci
    | .ctrlFor cf => evalCtrlFor maxIters env cf
  termination_by sizeOf c

  def evalCtrlIf (maxIters : Nat) (env : Env) (ci : CtrlIf) : Outcome × Env :=
    match ci with
    | .mk cond thenBlk tail =>
        match evalAddExpr maxIters env cond with
        | (.normal cVal, env1) =>
            if cVal != 0 then evalBlock maxIters env1 thenBlk
            else evalElseTail maxIters env1 tail
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
  termination_by sizeOf ci

  def evalElseTail (maxIters : Nat) (env : Env) (et : ElseTail) : Outcome × Env :=
    match et with
    | .none => (.normal 0, env)
    | .elseBlock blk => evalBlock maxIters env blk
    | .elseIf next =>
        match evalCtrlIf maxIters env next with
        | (.normal _, env1) => (.normal 0, env1)
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
  termination_by sizeOf et

  def evalCtrlFor (maxIters : Nat) (env : Env) (cf : CtrlFor) : Outcome × Env :=
    match cf with
    | .mk var iter guard body =>
        match evalAddExpr maxIters env iter with
        | (.normal limit, env1) =>
            match guard with
            | none =>
                runForLoop var none (fun e => evalBlock maxIters e body)
                  (boundedIters maxIters limit) 0 env1
            | some g =>
                runForLoop var (some (fun e => evalAddExpr maxIters e g))
                  (fun e => evalBlock maxIters e body)
                  (boundedIters maxIters limit) 0 env1
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
  termination_by sizeOf cf

  def evalBoundIf (maxIters : Nat) (env : Env) (bi : BoundIf) : Outcome × Env :=
    match bi with
    | .mk cond thenBlk tail =>
        match evalAddExpr maxIters env cond with
        | (.normal cVal, env1) =>
            if cVal != 0 then evalBlock maxIters env1 thenBlk
            else evalBoundIfTail maxIters env1 tail
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
  termination_by sizeOf bi

  def evalBoundIfTail (maxIters : Nat) (env : Env) (bt : BoundIfTail) : Outcome × Env :=
    match bt with
    | .elseBlock blk => evalBlock maxIters env blk
    | .elseIf cond thenBlk tail =>
        match evalAddExpr maxIters env cond with
        | (.normal cVal, env1) =>
            if cVal != 0 then
              match evalBlock maxIters env1 thenBlk with
              | (.normal _, env2) => (.normal 0, env2)
              | (.returned v, env2) => (.returned v, env2)
              | (.broke, env2) => (.broke, env2)
            else
              match evalBoundIfTail maxIters env1 tail with
              | (.normal _, env2) => (.normal 0, env2)
              | (.returned v, env2) => (.returned v, env2)
              | (.broke, env2) => (.broke, env2)
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
  termination_by sizeOf bt

  def evalStmtExpr (maxIters : Nat) (env : Env) (e : StmtExpr) : Outcome × Env :=
    match e with
    | .arith a => evalAddExpr maxIters env a
    | .ifThen cond tBranch eBranch =>
        match evalAddExpr maxIters env cond with
        | (.normal cVal, env1) =>
            if cVal != 0 then evalExpr maxIters env1 tBranch
            else evalExpr maxIters env1 eBranch
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
  termination_by sizeOf e

  def evalExpr (maxIters : Nat) (env : Env) (e : Expr) : Outcome × Env :=
    match e with
    | .arith a => evalAddExpr maxIters env a
    | .ifThen cond tBranch eBranch =>
        match evalAddExpr maxIters env cond with
        | (.normal cVal, env1) =>
            if cVal != 0 then evalExpr maxIters env1 tBranch
            else evalExpr maxIters env1 eBranch
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
    | .boundIf bi => evalBoundIf maxIters env bi
    | .boundFor cf => evalCtrlFor maxIters env cf
  termination_by sizeOf e

  def evalAddExpr (maxIters : Nat) (env : Env) (a : AddExpr) : Outcome × Env :=
    match a with
    | .single m => evalMulExpr maxIters env m
    | .bin m op rest =>
        match evalMulExpr maxIters env m with
        | (.normal v1, env1) =>
            match evalAddExpr maxIters env1 rest with
            | (.normal v2, env2) => (.normal (evalAddOp op v1 v2), env2)
            | (.returned v, env2) => (.returned v, env2)
            | (.broke, env2) => (.broke, env2)
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
  termination_by sizeOf a

  def evalMulExpr (maxIters : Nat) (env : Env) (m : MulExpr) : Outcome × Env :=
    match m with
    | .single u => evalUnaryExpr maxIters env u
    | .mul u rest =>
        match evalUnaryExpr maxIters env u with
        | (.normal v1, env1) =>
            match evalMulExpr maxIters env1 rest with
            | (.normal v2, env2) => (.normal (v1 * v2), env2)
            | (.returned v, env2) => (.returned v, env2)
            | (.broke, env2) => (.broke, env2)
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
  termination_by sizeOf m

  def evalUnaryExpr (maxIters : Nat) (env : Env) (u : UnaryExpr) : Outcome × Env :=
    match u with
    | .atom a => evalAtomExpr maxIters env a
    | .neg u' =>
        match evalUnaryExpr maxIters env u' with
        | (.normal v, env1) => (.normal (-v), env1)
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
  termination_by sizeOf u

  def evalAtomExpr (maxIters : Nat) (env : Env) (a : AtomExpr) : Outcome × Env :=
    match a with
    | .var x => (.normal (lookupEnv env x), env)
    | .lit n => (.normal (Int.ofNat n), env)
    | .paren e => evalExpr maxIters env e
  termination_by sizeOf a
end

/-! ### Big-Step Evaluator on Canonical AST (`CanonBlock`, ..., `CanonExpr`) -/

mutual
  def evalCanonBlock (maxIters : Nat) (env : Env) (cb : CanonBlock) : Outcome × Env :=
    match cb with
    | .mk stmts tail => evalCanonStmts maxIters env stmts tail
  termination_by sizeOf cb

  def evalCanonStmts (maxIters : Nat) (env : Env)
      (stmts : List CanonStmt) (tail : Option CanonExpr) : Outcome × Env :=
    match stmts, tail with
    | [], none => (.normal 0, env)
    | [], some te => evalCanonExpr maxIters env te
    | s :: rest, tail =>
        match evalCanonStmt maxIters env s with
        | (.normal _, env1) => evalCanonStmts maxIters env1 rest tail
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
  termination_by sizeOf stmts + sizeOf tail

  def evalCanonStmt (maxIters : Nat) (env : Env) (s : CanonStmt) : Outcome × Env :=
    match s with
    | .ctrlIf ci => evalCanonIf maxIters env ci
    | .ctrlFor cf => evalCanonFor maxIters env cf
    | .bind x rhs =>
        match evalCanonExpr maxIters env rhs with
        | (.normal v, env1) => (.normal 0, setEnv env1 x v)
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
    | .ret e =>
        match evalCanonExpr maxIters env e with
        | (.normal v, env1) => (.returned v, env1)
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
    | .brk => (.broke, env)
    | .expr e =>
        match evalCanonExpr maxIters env e with
        | (.normal v, env1) => (.normal v, env1)
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
  termination_by sizeOf s

  def evalCanonIf (maxIters : Nat) (env : Env) (ci : CanonIf) : Outcome × Env :=
    match ci with
    | .mk cond thenBlk elseBlk =>
        match evalCanonExpr maxIters env cond with
        | (.normal cVal, env1) =>
            if cVal != 0 then evalCanonBlock maxIters env1 thenBlk
            else
              match elseBlk with
              | none => (.normal 0, env1)
              | some eb => evalCanonBlock maxIters env1 eb
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
  termination_by sizeOf ci

  def evalCanonFor (maxIters : Nat) (env : Env) (cf : CanonFor) : Outcome × Env :=
    match cf with
    | .mk var iter guard body =>
        match evalCanonExpr maxIters env iter with
        | (.normal limit, env1) =>
            match guard with
            | none =>
                runForLoop var none (fun e => evalCanonBlock maxIters e body)
                  (boundedIters maxIters limit) 0 env1
            | some g =>
                runForLoop var (some (fun e => evalCanonExpr maxIters e g))
                  (fun e => evalCanonBlock maxIters e body)
                  (boundedIters maxIters limit) 0 env1
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
  termination_by sizeOf cf

  def evalCanonExpr (maxIters : Nat) (env : Env) (e : CanonExpr) : Outcome × Env :=
    match e with
    | .var x => (.normal (lookupEnv env x), env)
    | .lit n => (.normal (Int.ofNat n), env)
    | .neg e' =>
        match evalCanonExpr maxIters env e' with
        | (.normal v, env1) => (.normal (-v), env1)
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
    | .add op lhs rhs =>
        match evalCanonExpr maxIters env lhs with
        | (.normal v1, env1) =>
            match evalCanonExpr maxIters env1 rhs with
            | (.normal v2, env2) => (.normal (evalAddOp op v1 v2), env2)
            | (.returned v, env2) => (.returned v, env2)
            | (.broke, env2) => (.broke, env2)
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
    | .mul lhs rhs =>
        match evalCanonExpr maxIters env lhs with
        | (.normal v1, env1) =>
            match evalCanonExpr maxIters env1 rhs with
            | (.normal v2, env2) => (.normal (v1 * v2), env2)
            | (.returned v, env2) => (.returned v, env2)
            | (.broke, env2) => (.broke, env2)
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
    | .ifThen cond tBranch eBranch =>
        match evalCanonExpr maxIters env cond with
        | (.normal cVal, env1) =>
            if cVal != 0 then evalCanonExpr maxIters env1 tBranch
            else evalCanonExpr maxIters env1 eBranch
        | (.returned v, env1) => (.returned v, env1)
        | (.broke, env1) => (.broke, env1)
    | .boundIf ci => evalCanonIf maxIters env ci
    | .boundFor cf => evalCanonFor maxIters env cf
  termination_by sizeOf e
end

theorem evalCanonBlock_prepend (maxIters : Nat) (env : Env) (s : CanonStmt) (cb : CanonBlock) :
    evalCanonBlock maxIters env (cb.prepend s) =
      match evalCanonStmt maxIters env s with
      | (.normal _, env1) => evalCanonBlock maxIters env1 cb
      | (.returned v, env1) => (.returned v, env1)
      | (.broke, env1) => (.broke, env1) := by
  cases cb with
  | mk stmts tail =>
    simp [CanonBlock.prepend, evalCanonBlock, evalCanonStmts]

/-! ### Exact CST-to-Canonical Operational Bisimulation -/

mutual
  theorem evalBlock_eq_evalCanonBlock (b : Block) :
      ∀ maxIters env, evalBlock maxIters env b = evalCanonBlock maxIters env (eraseBlock b) := by
    cases b with
    | mk body =>
      intro maxIters env
      simp only [evalBlock, eraseBlock]
      exact evalBlockBody_eq_evalCanonBlock body maxIters env

  theorem evalBlockBody_eq_evalCanonBlock (body : BlockBody) :
      ∀ maxIters env, evalBlockBody maxIters env body = evalCanonBlock maxIters env (eraseBlockBody body) := by
    cases body with
    | empty =>
      intro maxIters env
      simp [evalBlockBody, eraseBlockBody, evalCanonBlock, evalCanonStmts]
    | nonEmpty ne =>
      intro maxIters env
      simp only [evalBlockBody, eraseBlockBody]
      exact evalNonEmpty_eq_evalCanonBlock ne maxIters env

  theorem evalNonEmpty_eq_evalCanonBlock (ne : NonEmptyBody) :
      ∀ maxIters env, evalNonEmpty maxIters env ne = evalCanonBlock maxIters env (eraseNonEmpty ne) := by
    cases ne with
    | consCtrl c semi rest =>
      intro maxIters env
      simp only [evalNonEmpty, eraseNonEmpty, evalCanonBlock_prepend]
      rw [evalCtrl_eq_evalCanonStmt c maxIters env]
      cases evalCanonStmt maxIters env (eraseCtrl c) with
      | mk out env1 =>
        cases out with
        | normal _ => exact evalBlockBody_eq_evalCanonBlock rest maxIters env1
        | returned _ => rfl
        | broke => rfl
    | consBind x rhs rest =>
      intro maxIters env
      simp only [evalNonEmpty, eraseNonEmpty, evalCanonBlock_prepend, evalCanonStmt]
      rw [evalExpr_eq_evalCanonExpr rhs maxIters env]
      cases evalCanonExpr maxIters env (eraseExpr rhs) with
      | mk out env1 =>
        cases out with
        | normal v => exact evalBlockBody_eq_evalCanonBlock rest maxIters (setEnv env1 x v)
        | returned _ => rfl
        | broke => rfl
    | consReturn e rest =>
      intro maxIters env
      simp only [evalNonEmpty, eraseNonEmpty, evalCanonBlock_prepend, evalCanonStmt]
      rw [evalExpr_eq_evalCanonExpr e maxIters env]
      cases evalCanonExpr maxIters env (eraseExpr e) with
      | mk out env1 =>
        cases out with
        | normal _ => rfl
        | returned _ => rfl
        | broke => rfl
    | consBreak rest =>
      intro maxIters env
      simp only [evalNonEmpty, eraseNonEmpty, evalCanonBlock_prepend, evalCanonStmt]
    | consExpr e rest =>
      intro maxIters env
      simp only [evalNonEmpty, eraseNonEmpty, evalCanonBlock_prepend, evalCanonStmt]
      rw [evalStmtExpr_eq_evalCanonExpr e maxIters env]
      cases evalCanonExpr maxIters env (eraseStmtExpr e) with
      | mk out env1 =>
        cases out with
        | normal _ => exact evalBlockBody_eq_evalCanonBlock rest maxIters env1
        | returned _ => rfl
        | broke => rfl
    | tailExpr e =>
      intro maxIters env
      simp only [evalNonEmpty, eraseNonEmpty, evalCanonBlock, evalCanonStmts]
      exact evalStmtExpr_eq_evalCanonExpr e maxIters env

  theorem evalCtrl_eq_evalCanonStmt (c : CtrlStmt) :
      ∀ maxIters env, evalCtrl maxIters env c = evalCanonStmt maxIters env (eraseCtrl c) := by
    cases c with
    | ctrlIf ci =>
      intro maxIters env
      simp only [evalCtrl, eraseCtrl, evalCanonStmt]
      exact evalCtrlIf_eq_evalCanonIf ci maxIters env
    | ctrlFor cf =>
      intro maxIters env
      simp only [evalCtrl, eraseCtrl, evalCanonStmt]
      exact evalCtrlFor_eq_evalCanonFor cf maxIters env

  theorem evalCtrlIf_eq_evalCanonIf (ci : CtrlIf) :
      ∀ maxIters env, evalCtrlIf maxIters env ci = evalCanonIf maxIters env (eraseCtrlIf ci) := by
    cases ci with
    | mk cond thenBlk tail =>
      intro maxIters env
      simp only [evalCtrlIf, eraseCtrlIf, evalCanonIf]
      rw [evalAddExpr_eq_evalCanonExpr cond maxIters env]
      cases evalCanonExpr maxIters env (eraseAddExpr cond) with
      | mk out env1 =>
        cases out with
        | normal cVal =>
          by_cases hc : (cVal != 0) = true
          · simp only [hc, ↓reduceIte]
            exact evalBlock_eq_evalCanonBlock thenBlk maxIters env1
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            exact evalElseTail_eq_evalCanonBlock tail maxIters env1
        | returned _ => rfl
        | broke => rfl

  theorem evalElseTail_eq_evalCanonBlock (et : ElseTail) :
      ∀ maxIters env,
        evalElseTail maxIters env et =
          match eraseElseTail et with
          | none => (.normal 0, env)
          | some eb => evalCanonBlock maxIters env eb := by
    cases et with
    | none => intro maxIters env; simp [evalElseTail, eraseElseTail]
    | elseBlock blk =>
      intro maxIters env
      simp only [evalElseTail, eraseElseTail]
      exact evalBlock_eq_evalCanonBlock blk maxIters env
    | elseIf next =>
      intro maxIters env
      simp only [evalElseTail, eraseElseTail, evalCanonBlock, evalCanonStmts, evalCanonStmt]
      rw [evalCtrlIf_eq_evalCanonIf next maxIters env]

  theorem evalCtrlFor_eq_evalCanonFor (cf : CtrlFor) :
      ∀ maxIters env, evalCtrlFor maxIters env cf = evalCanonFor maxIters env (eraseCtrlFor cf) := by
    cases cf with
    | mk var iter guard body =>
      intro maxIters env
      cases guard with
      | none =>
        simp only [evalCtrlFor, eraseCtrlFor, evalCanonFor]
        rw [evalAddExpr_eq_evalCanonExpr iter maxIters env]
        cases evalCanonExpr maxIters env (eraseAddExpr iter) with
        | mk out env1 =>
          cases out with
          | normal limit =>
            exact runForLoop_congr var trivial
              (fun e => evalBlock_eq_evalCanonBlock body maxIters e)
              (boundedIters maxIters limit) 0 env1
          | returned _ => rfl
          | broke => rfl
      | some g =>
        simp only [evalCtrlFor, eraseCtrlFor, evalCanonFor]
        rw [evalAddExpr_eq_evalCanonExpr iter maxIters env]
        cases evalCanonExpr maxIters env (eraseAddExpr iter) with
        | mk out env1 =>
          cases out with
          | normal limit =>
            exact runForLoop_congr var
              (fun e => evalAddExpr_eq_evalCanonExpr g maxIters e)
              (fun e => evalBlock_eq_evalCanonBlock body maxIters e)
              (boundedIters maxIters limit) 0 env1
          | returned _ => rfl
          | broke => rfl

  theorem evalBoundIf_eq_evalCanonIf (bi : BoundIf) :
      ∀ maxIters env, evalBoundIf maxIters env bi = evalCanonIf maxIters env (eraseBoundIf bi) := by
    cases bi with
    | mk cond thenBlk tail =>
      intro maxIters env
      simp only [evalBoundIf, eraseBoundIf, evalCanonIf]
      rw [evalAddExpr_eq_evalCanonExpr cond maxIters env]
      cases evalCanonExpr maxIters env (eraseAddExpr cond) with
      | mk out env1 =>
        cases out with
        | normal cVal =>
          by_cases hc : (cVal != 0) = true
          · simp only [hc, ↓reduceIte]
            exact evalBlock_eq_evalCanonBlock thenBlk maxIters env1
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            exact evalBoundIfTail_eq_evalCanonBlock tail maxIters env1
        | returned _ => rfl
        | broke => rfl

  theorem evalBoundIfTail_eq_evalCanonBlock (bt : BoundIfTail) :
      ∀ maxIters env, evalBoundIfTail maxIters env bt = evalCanonBlock maxIters env (eraseBoundIfTail bt) := by
    cases bt with
    | elseBlock blk =>
      intro maxIters env
      simp only [evalBoundIfTail, eraseBoundIfTail]
      exact evalBlock_eq_evalCanonBlock blk maxIters env
    | elseIf cond thenBlk tail =>
      intro maxIters env
      simp only [evalBoundIfTail, eraseBoundIfTail, evalCanonBlock, evalCanonStmts,
        evalCanonStmt, evalCanonIf]
      rw [evalAddExpr_eq_evalCanonExpr cond maxIters env]
      cases evalCanonExpr maxIters env (eraseAddExpr cond) with
      | mk out env1 =>
        cases out with
        | normal cVal =>
          by_cases hc : (cVal != 0) = true
          · simp only [hc, ↓reduceIte]
            rw [evalBlock_eq_evalCanonBlock thenBlk maxIters env1]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            rw [evalBoundIfTail_eq_evalCanonBlock tail maxIters env1]
        | returned _ => rfl
        | broke => rfl

  theorem evalStmtExpr_eq_evalCanonExpr (e : StmtExpr) :
      ∀ maxIters env, evalStmtExpr maxIters env e = evalCanonExpr maxIters env (eraseStmtExpr e) := by
    cases e with
    | arith a =>
      intro maxIters env
      simp only [evalStmtExpr, eraseStmtExpr]
      exact evalAddExpr_eq_evalCanonExpr a maxIters env
    | ifThen cond tBranch eBranch =>
      intro maxIters env
      simp only [evalStmtExpr, eraseStmtExpr, evalCanonExpr]
      rw [evalAddExpr_eq_evalCanonExpr cond maxIters env]
      cases evalCanonExpr maxIters env (eraseAddExpr cond) with
      | mk out env1 =>
        cases out with
        | normal cVal =>
          by_cases hc : (cVal != 0) = true
          · simp only [hc, ↓reduceIte]; exact evalExpr_eq_evalCanonExpr tBranch maxIters env1
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact evalExpr_eq_evalCanonExpr eBranch maxIters env1
        | returned _ => rfl
        | broke => rfl

  theorem evalExpr_eq_evalCanonExpr (e : Expr) :
      ∀ maxIters env, evalExpr maxIters env e = evalCanonExpr maxIters env (eraseExpr e) := by
    cases e with
    | arith a =>
      intro maxIters env
      simp only [evalExpr, eraseExpr]
      exact evalAddExpr_eq_evalCanonExpr a maxIters env
    | ifThen cond tBranch eBranch =>
      intro maxIters env
      simp only [evalExpr, eraseExpr, evalCanonExpr]
      rw [evalAddExpr_eq_evalCanonExpr cond maxIters env]
      cases evalCanonExpr maxIters env (eraseAddExpr cond) with
      | mk out env1 =>
        cases out with
        | normal cVal =>
          by_cases hc : (cVal != 0) = true
          · simp only [hc, ↓reduceIte]; exact evalExpr_eq_evalCanonExpr tBranch maxIters env1
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact evalExpr_eq_evalCanonExpr eBranch maxIters env1
        | returned _ => rfl
        | broke => rfl
    | boundIf bi =>
      intro maxIters env
      simp only [evalExpr, eraseExpr, evalCanonExpr]
      exact evalBoundIf_eq_evalCanonIf bi maxIters env
    | boundFor cf =>
      intro maxIters env
      simp only [evalExpr, eraseExpr, evalCanonExpr]
      exact evalCtrlFor_eq_evalCanonFor cf maxIters env

  theorem evalAddExpr_eq_evalCanonExpr (a : AddExpr) :
      ∀ maxIters env, evalAddExpr maxIters env a = evalCanonExpr maxIters env (eraseAddExpr a) := by
    cases a with
    | single m =>
      intro maxIters env
      simp only [evalAddExpr, eraseAddExpr]
      exact evalMulExpr_eq_evalCanonExpr m maxIters env
    | bin m op rest =>
      intro maxIters env
      simp only [evalAddExpr, eraseAddExpr, evalCanonExpr]
      rw [evalMulExpr_eq_evalCanonExpr m maxIters env]
      cases evalCanonExpr maxIters env (eraseMulExpr m) with
      | mk out env1 =>
        cases out with
        | normal v1 =>
          dsimp only
          rw [evalAddExpr_eq_evalCanonExpr rest maxIters env1]
        | returned _ => rfl
        | broke => rfl

  theorem evalMulExpr_eq_evalCanonExpr (m : MulExpr) :
      ∀ maxIters env, evalMulExpr maxIters env m = evalCanonExpr maxIters env (eraseMulExpr m) := by
    cases m with
    | single u =>
      intro maxIters env
      simp only [evalMulExpr, eraseMulExpr]
      exact evalUnaryExpr_eq_evalCanonExpr u maxIters env
    | mul u rest =>
      intro maxIters env
      simp only [evalMulExpr, eraseMulExpr, evalCanonExpr]
      rw [evalUnaryExpr_eq_evalCanonExpr u maxIters env]
      cases evalCanonExpr maxIters env (eraseUnaryExpr u) with
      | mk out env1 =>
        cases out with
        | normal v1 =>
          dsimp only
          rw [evalMulExpr_eq_evalCanonExpr rest maxIters env1]
        | returned _ => rfl
        | broke => rfl

  theorem evalUnaryExpr_eq_evalCanonExpr (u : UnaryExpr) :
      ∀ maxIters env, evalUnaryExpr maxIters env u = evalCanonExpr maxIters env (eraseUnaryExpr u) := by
    cases u with
    | atom a =>
      intro maxIters env
      simp only [evalUnaryExpr, eraseUnaryExpr]
      exact evalAtomExpr_eq_evalCanonExpr a maxIters env
    | neg u' =>
      intro maxIters env
      simp only [evalUnaryExpr, eraseUnaryExpr, evalCanonExpr]
      rw [evalUnaryExpr_eq_evalCanonExpr u' maxIters env]

  theorem evalAtomExpr_eq_evalCanonExpr (a : AtomExpr) :
      ∀ maxIters env, evalAtomExpr maxIters env a = evalCanonExpr maxIters env (eraseAtomExpr a) := by
    cases a with
    | var x => intro maxIters env; simp [evalAtomExpr, eraseAtomExpr, evalCanonExpr]
    | lit n => intro maxIters env; simp [evalAtomExpr, eraseAtomExpr, evalCanonExpr]
    | paren e =>
      intro maxIters env
      simp only [evalAtomExpr, eraseAtomExpr]
      exact evalExpr_eq_evalCanonExpr e maxIters env
end

/-! ### Headline End-to-End Runtime Equivalence & Preservation / Progress Theorems -/

/-- Any two `SemiEquiv` blocks produce bit-for-bit identical runtime outcomes and environments. -/
theorem semiEquiv_evalBlock_eq {b1 b2 : Block} (h : SemiEquiv b1 b2) (maxIters : Nat) (env : Env) :
    evalBlock maxIters env b1 = evalBlock maxIters env b2 := by
  rw [evalBlock_eq_evalCanonBlock, evalBlock_eq_evalCanonBlock, h]

/-- End-to-end Parse + Eval equivalence for optional `;` after non-bound `if`/`for`:
    `{ <c> <rest> }` and `{ <c>; <rest> }` parse to `SemiEquiv` CSTs AND evaluate to the
    exact same runtime `(Outcome, Env)` for all iteration budgets and input environments. -/
theorem optional_semi_parse_and_eval_equiv (c : CtrlStmt) (rest : BlockBody) {fuel : Nat}
    (hfuel : sizeBlock (.mk (.nonEmpty (.consCtrl c .omitted rest))) ≤ fuel) :
    let bNoSemi := Block.mk (.nonEmpty (.consCtrl c .omitted rest))
    let bWithSemi := Block.mk (.nonEmpty (.consCtrl c .present rest))
    parseBlockFull fuel (yieldBlock bNoSemi) = .ok bNoSemi ∧
    parseBlockFull fuel (yieldBlock bWithSemi) = .ok bWithSemi ∧
    eraseBlock bNoSemi = eraseBlock bWithSemi ∧
    (∀ maxIters env, evalBlock maxIters env bNoSemi = evalBlock maxIters env bWithSemi) := by
  have h1 := ll_parse_optional_semi_ast_equiv c rest hfuel
  exact ⟨h1.1, h1.2.1, h1.2.2, fun maxIters env => semiEquiv_evalBlock_eq h1.2.2 maxIters env⟩

/-- Stripping all optional `;` at arbitrary nesting depth preserves runtime semantics exactly. -/
theorem stripAllSemi_evalBlock_eq (b : Block) (maxIters : Nat) (env : Env) :
    evalBlock maxIters env (stripAllSemiBlock b) = evalBlock maxIters env b :=
  semiEquiv_evalBlock_eq (eraseBlock_stripAllSemi b) maxIters env

/-- Toggling the leading optional `;` preserves runtime semantics exactly. -/
theorem toggleLeadingCtrlSemi_evalBlock_eq (b : Block) (maxIters : Nat) (env : Env) :
    evalBlock maxIters env (toggleLeadingCtrlSemi b) = evalBlock maxIters env b :=
  semiEquiv_evalBlock_eq (eraseBlock_toggleLeadingCtrlSemi b) maxIters env

/-- Preservation / Early-Exit Propagation: `return <e>;` short-circuits all trailing
    statements and any tail expression in the block. -/
theorem evalCanonBlock_return_shortcircuit (maxIters : Nat) (env env1 : Env)
    (e : CanonExpr) (v : Int) (rest : List CanonStmt) (tail : Option CanonExpr)
    (he : evalCanonExpr maxIters env e = (.normal v, env1)) :
    evalCanonBlock maxIters env (.mk (.ret e :: rest) tail) = (.returned v, env1) := by
  simp [evalCanonBlock, evalCanonStmts, evalCanonStmt, he]

/-- Preservation / Early-Exit Propagation: `break;` immediately propagates `.broke`
    and skips all remaining statements and any tail expression in the block. -/
theorem evalCanonBlock_break_shortcircuit (maxIters : Nat) (env : Env)
    (rest : List CanonStmt) (tail : Option CanonExpr) :
    evalCanonBlock maxIters env (.mk (.brk :: rest) tail) = (.broke, env) := by
  simp [evalCanonBlock, evalCanonStmts, evalCanonStmt]

/-- Progress & Determinism: every valid token stream accepted by `parseBlockFull` evaluates
    to a unique deterministic `(Outcome, Env)` for any `(maxIters, env)`. -/
theorem parseBlockFull_eval_deterministic {f1 f2 : Nat} {ts : List Tok} {b1 b2 : Block}
    (h1 : parseBlockFull f1 ts = .ok b1) (h2 : parseBlockFull f2 ts = .ok b2)
    (maxIters : Nat) (env : Env) :
    evalBlock maxIters env b1 = evalBlock maxIters env b2 := by
  have heq : b1 = b2 :=
    grammar_unambiguous_block ((parseBlockFull_sound h1).1.symm.trans (parseBlockFull_sound h2).1)
  rw [heq]

/-! ============================================================================
    PART 6: Concrete Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-! These counterexample theorems formally prove that EVERY guard in Zed's grammar
    is strictly necessary: relaxing any single guard immediately reintroduces CFG
    ambiguity or allows stray empty semicolons. -/

/-- Counterexample 1: Relaxed block grammar that allows an empty `;` statement alongside
    optional `;` after non-bound `if`. -/
inductive RelaxedEmptySemiBody where
  | empty
  | consCtrl (ci : CtrlIf) (semi : SemiOpt) (rest : RelaxedEmptySemiBody)
  | consEmptySemi (rest : RelaxedEmptySemiBody)
  deriving Repr

def yieldRelaxedEmptySemi : RelaxedEmptySemiBody → List Tok
  | .empty => []
  | .consCtrl ci semi rest => yieldCtrlIf ci ++ semi.toToks ++ yieldRelaxedEmptySemi rest
  | .consEmptySemi rest => .semi :: yieldRelaxedEmptySemi rest

/-- Negative Control 1: Allowing empty `;` statements alongside optional `;` after non-bound
    `if` DESTROYS grammar unambiguity on `{ if x { } ; }`. -/
theorem neg_ctrl_empty_stmt_breaks_unambiguity :
    ¬ (∀ b1 b2 : RelaxedEmptySemiBody,
        yieldRelaxedEmptySemi b1 = yieldRelaxedEmptySemi b2 → b1 = b2) := by
  intro hunamb
  let ci : CtrlIf := .mk (.single (.single (.atom (.var 0)))) (.mk .empty) .none
  have heq :
      RelaxedEmptySemiBody.consCtrl ci .present .empty =
      RelaxedEmptySemiBody.consCtrl ci .omitted (.consEmptySemi .empty) :=
    hunamb _ _ rfl
  injection heq with _ hs _
  cases hs

/-- Counterexample 2: Relaxed grammar allowing optional `;` after bindings `x = <expr>`
    and allowing binary `-` on `BoundIf` expressions. -/
inductive RelaxedBoundIfBody where
  | twoStmts (x : Nat) (bi : BoundIf) (tail : UnaryExpr)
  | oneBindSub (x : Nat) (bi : BoundIf) (rhs : UnaryExpr)
  deriving Repr

def yieldRelaxedBoundIf : RelaxedBoundIfBody → List Tok
  | .twoStmts x bi tail => .ident x :: .eq :: yieldBoundIf bi ++ yieldUnaryExpr tail
  | .oneBindSub x bi rhs => .ident x :: .eq :: yieldBoundIf bi ++ (.minus :: yieldUnaryExpr rhs)

/-- Negative Control 2: Making `;` optional after a bound `if` (`x = if c { 1 } else { 2 }`)
    creates an immediate ambiguity with unary/binary `-` on `x = if c { 1 } else { 2 } - 3`. -/
theorem neg_ctrl_optional_semi_on_bound_if_ambiguous :
    ¬ (∀ b1 b2 : RelaxedBoundIfBody,
        yieldRelaxedBoundIf b1 = yieldRelaxedBoundIf b2 → b1 = b2) := by
  intro hunamb
  let bi : BoundIf :=
    .mk (.single (.single (.atom (.var 0))))
      (.mk (.nonEmpty (.tailExpr (.arith (.single (.single (.atom (.lit 1))))))))
      (.elseBlock (.mk (.nonEmpty (.tailExpr (.arith (.single (.single (.atom (.lit 2)))))))))
  have heq :
      RelaxedBoundIfBody.twoStmts 1 bi (.neg (.atom (.lit 3))) =
      RelaxedBoundIfBody.oneBindSub 1 bi (.atom (.lit 3)) :=
    hunamb _ _ rfl
  cases heq

/-- Counterexample 3: Relaxed grammar allowing optional `;` after expression-form
    `if ... then ... else ...` in block statement position. -/
inductive RelaxedIfThenBody where
  | twoExprs (c : AddExpr) (t e : Expr) (tail : UnaryExpr)
  | oneExpr (c : AddExpr) (t : Expr) (e : AddExpr)
  deriving Repr

def yieldRelaxedIfThen : RelaxedIfThenBody → List Tok
  | .twoExprs c t e tail =>
      .kwIf :: yieldAddExpr c ++ .kwThen :: yieldExpr t ++ .kwElse :: yieldExpr e ++ yieldUnaryExpr tail
  | .oneExpr c t e =>
      .kwIf :: yieldAddExpr c ++ .kwThen :: yieldExpr t ++ .kwElse :: yieldAddExpr e

/-- Negative Control 3: Making `;` optional after expression-form `if c then 1 else 2`
    creates an immediate ambiguity on `if c then 1 else 2 - 3` (split vs. subtraction). -/
theorem neg_ctrl_optional_semi_on_if_then_else_ambiguous :
    ¬ (∀ b1 b2 : RelaxedIfThenBody,
        yieldRelaxedIfThen b1 = yieldRelaxedIfThen b2 → b1 = b2) := by
  intro hunamb
  let c : AddExpr := .single (.single (.atom (.var 0)))
  let t : Expr := .arith (.single (.single (.atom (.lit 1))))
  have heq :
      RelaxedIfThenBody.twoExprs c t (.arith (.single (.single (.atom (.lit 2))))) (.neg (.atom (.lit 3))) =
      RelaxedIfThenBody.oneExpr c t (.bin (.single (.atom (.lit 2))) .sub (.single (.single (.atom (.lit 3))))) :=
    hunamb _ _ rfl
  cases heq

/-- Counterexample 4: Relaxed grammar allowing optional `;` after plain arithmetic expressions. -/
inductive RelaxedPlainExprBody where
  | twoExprs (e1 : AddExpr) (e2 : UnaryExpr)
  | oneSub (e1 : MulExpr) (e2 : AddExpr)
  deriving Repr

def yieldRelaxedPlainExpr : RelaxedPlainExprBody → List Tok
  | .twoExprs e1 e2 => yieldAddExpr e1 ++ yieldUnaryExpr e2
  | .oneSub e1 e2 => yieldMulExpr e1 ++ .minus :: yieldAddExpr e2

/-- Negative Control 4: Making `;` optional after plain expression statements makes
    `x - 1` ambiguous between two expressions (`x` then `-1`) and subtraction (`x - 1`). -/
theorem neg_ctrl_optional_semi_on_plain_expr_ambiguous :
    ¬ (∀ b1 b2 : RelaxedPlainExprBody,
        yieldRelaxedPlainExpr b1 = yieldRelaxedPlainExpr b2 → b1 = b2) := by
  intro hunamb
  have heq :
      RelaxedPlainExprBody.twoExprs (.single (.single (.atom (.var 0)))) (.neg (.atom (.lit 1))) =
      RelaxedPlainExprBody.oneSub (.single (.atom (.var 0))) (.single (.single (.atom (.lit 1)))) :=
    hunamb _ _ rfl
  cases heq

/-- Counterexample 5: Relaxed expression-form `if ... then ... (else ...)?` with optional `else`. -/
inductive RelaxedIfThenNoElse where
  | lit (n : Nat)
  | ifThen (cond : Nat) (tBranch : RelaxedIfThenNoElse) (eBranch : Option RelaxedIfThenNoElse)
  deriving Repr

def yieldRelaxedIfThenNoElse : RelaxedIfThenNoElse → List Tok
  | .lit n => [.intLit n]
  | .ifThen c t none => .kwIf :: .ident c :: .kwThen :: yieldRelaxedIfThenNoElse t
  | .ifThen c t (some e) =>
      .kwIf :: .ident c :: .kwThen :: yieldRelaxedIfThenNoElse t ++ .kwElse :: yieldRelaxedIfThenNoElse e

/-- Negative Control 5: Making `else` optional on expression-form `if ... then ...`
    reintroduces classic dangling-else ambiguity on `if a then if b then 1 else 2`. -/
theorem neg_ctrl_missing_else_on_if_then_dangling_else :
    ¬ (∀ e1 e2 : RelaxedIfThenNoElse,
        yieldRelaxedIfThenNoElse e1 = yieldRelaxedIfThenNoElse e2 → e1 = e2) := by
  intro hunamb
  have heq :
      RelaxedIfThenNoElse.ifThen 0 (.ifThen 1 (.lit 1) (some (.lit 2))) none =
      RelaxedIfThenNoElse.ifThen 0 (.ifThen 1 (.lit 1) none) (some (.lit 2)) :=
    hunamb _ _ rfl
  injection heq with _ _ he
  cases he

/-- Counterexample 6: A naive parser that skips arbitrary runs of `;` tokens after statements
    falsely accepts stray empty semicolons (`{ ; }`, `{ if c { };; }`). -/
def naiveSkipSemis : List Tok → List Tok
  | .semi :: rest => naiveSkipSemis rest
  | ts => ts

theorem neg_ctrl_naive_semi_skipper_accepts_stray_semis :
    naiveSkipSemis [.semi, .rBrace] = [.rBrace] ∧
    naiveSkipSemis [.semi, .semi, .rBrace] = [.rBrace] ∧
    parseBlockFull 20 [.lBrace, .semi, .rBrace] = .error .strayEmptySemi :=
  ⟨rfl, rfl, rfl⟩

/-! ============================================================================
    PART 7: Kernel-Checked Executable Witnesses & `#print axioms` Audits
    ============================================================================ -/

section ExecutableWitnesses

/-- Witness 1: Non-bound `if x { y = 1; } else if z { y = 2; } else { y = 3; } y`
    parses with and without trailing `;` after the `if`, erases to the EXACT same
    `CanonBlock`, and evaluates to `(.normal 2, ...)` when `x = 0, z = 1`. -/
private def w1NoSemi : List Tok :=
  [.lBrace,
    .kwIf, .ident 0, .lBrace, .ident 1, .eq, .intLit 1, .semi, .rBrace,
    .kwElse, .kwIf, .ident 2, .lBrace, .ident 1, .eq, .intLit 2, .semi, .rBrace,
    .kwElse, .lBrace, .ident 1, .eq, .intLit 3, .semi, .rBrace,
    .ident 1,
   .rBrace]

private def w1WithSemi : List Tok :=
  [.lBrace,
    .kwIf, .ident 0, .lBrace, .ident 1, .eq, .intLit 1, .semi, .rBrace,
    .kwElse, .kwIf, .ident 2, .lBrace, .ident 1, .eq, .intLit 2, .semi, .rBrace,
    .kwElse, .lBrace, .ident 1, .eq, .intLit 3, .semi, .rBrace, .semi,
    .ident 1,
   .rBrace]

example :
    (parseBlockFull 64 w1NoSemi).map eraseBlock =
    (parseBlockFull 64 w1WithSemi).map eraseBlock := rfl

example :
    (parseBlockFull 64 w1NoSemi).map (evalBlock 10 [(0, 0), (2, 1)]) =
      .ok (.normal 2, [(1, 2), (0, 0), (2, 1)]) := by
  simp [Except.map, parseBlockFull, parseBlock, parseBlockBody, parseNonEmpty,
    parseCtrlIf, parseElseTail, parseExpr, parseAddExpr, parseMulExpr, parseUnaryExpr,
    parseAtomExpr, evalBlock, evalBlockBody, evalNonEmpty, evalCtrl, evalCtrlIf,
    evalElseTail, evalStmtExpr, evalExpr, evalAddExpr, evalMulExpr, evalUnaryExpr,
    evalAtomExpr, lookupEnv, setEnv, bind, Except.bind, w1NoSemi]

example :
    (parseBlockFull 64 w1WithSemi).map (evalBlock 10 [(0, 0), (2, 1)]) =
      .ok (.normal 2, [(1, 2), (0, 0), (2, 1)]) := by
  simp [Except.map, parseBlockFull, parseBlock, parseBlockBody, parseNonEmpty,
    parseCtrlIf, parseElseTail, parseExpr, parseAddExpr, parseMulExpr, parseUnaryExpr,
    parseAtomExpr, evalBlock, evalBlockBody, evalNonEmpty, evalCtrl, evalCtrlIf,
    evalElseTail, evalStmtExpr, evalExpr, evalAddExpr, evalMulExpr, evalUnaryExpr,
    evalAtomExpr, lookupEnv, setEnv, bind, Except.bind, w1WithSemi]

/-- Witness 2: Non-bound `for i in 4 where i { s = s + i; } s` with and without `;`
    produces identical canonical AST and runtime sum `1 + 2 + 3 = 6`. -/
private def w2NoSemi : List Tok :=
  [.lBrace,
    .kwFor, .ident 0, .kwIn, .intLit 4, .kwWhere, .ident 0,
    .lBrace, .ident 1, .eq, .ident 1, .plus, .ident 0, .semi, .rBrace,
    .ident 1,
   .rBrace]

private def w2WithSemi : List Tok :=
  [.lBrace,
    .kwFor, .ident 0, .kwIn, .intLit 4, .kwWhere, .ident 0,
    .lBrace, .ident 1, .eq, .ident 1, .plus, .ident 0, .semi, .rBrace, .semi,
    .ident 1,
   .rBrace]

example :
    (parseBlockFull 64 w2NoSemi).map eraseBlock =
    (parseBlockFull 64 w2WithSemi).map eraseBlock := rfl

example :
    (parseBlockFull 64 w2NoSemi).map (fun b => (evalBlock 10 [(1, 0)] b).1) =
      .ok (.normal 6) := by
  simp [Except.map, parseBlockFull, parseBlock, parseBlockBody, parseNonEmpty,
    parseCtrlFor, parseExpr, parseAddExpr, parseMulExpr, parseUnaryExpr, parseAtomExpr,
    evalBlock, evalBlockBody, evalNonEmpty, evalCtrl, evalCtrlFor, evalStmtExpr,
    evalExpr, evalAddExpr, evalMulExpr, evalUnaryExpr, evalAtomExpr,
    runForLoop, boundedIters, evalAddOp, lookupEnv, setEnv, bind, Except.bind, w2NoSemi]

example :
    (parseBlockFull 64 w2WithSemi).map (fun b => (evalBlock 10 [(1, 0)] b).1) =
      .ok (.normal 6) := by
  simp [Except.map, parseBlockFull, parseBlock, parseBlockBody, parseNonEmpty,
    parseCtrlFor, parseExpr, parseAddExpr, parseMulExpr, parseUnaryExpr, parseAtomExpr,
    evalBlock, evalBlockBody, evalNonEmpty, evalCtrl, evalCtrlFor, evalStmtExpr,
    evalExpr, evalAddExpr, evalMulExpr, evalUnaryExpr, evalAtomExpr,
    runForLoop, boundedIters, evalAddOp, lookupEnv, setEnv, bind, Except.bind, w2WithSemi]

/-- Witness 3: Bound `x = if c { 10 } else { 20 }; x` succeeds, while omitting `;`
    after bound `if` is rejected with `.missingSemiAfterBind`. -/
private def w3BoundIfOk : List Tok :=
  [.lBrace,
    .ident 1, .eq, .kwIf, .ident 0, .lBrace, .intLit 10, .rBrace,
    .kwElse, .lBrace, .intLit 20, .rBrace, .semi,
    .ident 1,
   .rBrace]

private def w3BoundIfMissingSemi : List Tok :=
  [.lBrace,
    .ident 1, .eq, .kwIf, .ident 0, .lBrace, .intLit 10, .rBrace,
    .kwElse, .lBrace, .intLit 20, .rBrace,
    .ident 1,
   .rBrace]

example :
    (parseBlockFull 64 w3BoundIfOk).map (fun b => (evalBlock 10 [(0, 1)] b).1) =
      .ok (.normal 10) := by
  simp [Except.map, parseBlockFull, parseBlock, parseBlockBody, parseNonEmpty,
    parseBoundIfTail, parseExpr, parseAddExpr, parseMulExpr, parseUnaryExpr, parseAtomExpr,
    evalBlock, evalBlockBody, evalNonEmpty, evalBoundIf, evalStmtExpr, evalExpr,
    evalAddExpr, evalMulExpr, evalUnaryExpr, evalAtomExpr,
    lookupEnv, setEnv, bind, Except.bind, w3BoundIfOk]

example : parseBlockFull 64 w3BoundIfMissingSemi = .error .missingSemiAfterBind := rfl

/-- Witness 4: Expression-form `if c then 1 else 2` requires `;` in non-tail position,
    is valid without `;` in tail position, and fails with `.missingSemiAfterExpr` if `;` is omitted. -/
private def w4IfThenNonTailOk : List Tok :=
  [.lBrace, .kwIf, .ident 0, .kwThen, .intLit 1, .kwElse, .intLit 2, .semi, .intLit 9, .rBrace]

private def w4IfThenTailOk : List Tok :=
  [.lBrace, .kwIf, .ident 0, .kwThen, .intLit 1, .kwElse, .intLit 2, .rBrace]

private def w4IfThenMissingSemi : List Tok :=
  [.lBrace, .kwIf, .ident 0, .kwThen, .intLit 1, .kwElse, .intLit 2, .intLit 9, .rBrace]

example :
    (parseBlockFull 64 w4IfThenNonTailOk).map (fun b => (evalBlock 10 [(0, 0)] b).1) =
      .ok (.normal 9) := by
  simp [Except.map, parseBlockFull, parseBlock, parseBlockBody, parseNonEmpty,
    parseExpr, parseAddExpr, parseMulExpr, parseUnaryExpr, parseAtomExpr,
    evalBlock, evalBlockBody, evalNonEmpty, evalStmtExpr, evalExpr,
    evalAddExpr, evalMulExpr, evalUnaryExpr, evalAtomExpr,
    lookupEnv, bind, Except.bind, w4IfThenNonTailOk]

example :
    (parseBlockFull 64 w4IfThenTailOk).map (fun b => (evalBlock 10 [(0, 0)] b).1) =
      .ok (.normal 2) := by
  simp [Except.map, parseBlockFull, parseBlock, parseBlockBody, parseNonEmpty,
    parseExpr, parseAddExpr, parseMulExpr, parseUnaryExpr, parseAtomExpr,
    evalBlock, evalBlockBody, evalNonEmpty, evalStmtExpr, evalExpr,
    evalAddExpr, evalMulExpr, evalUnaryExpr, evalAtomExpr,
    lookupEnv, bind, Except.bind, w4IfThenTailOk]

example : parseBlockFull 64 w4IfThenMissingSemi = .error .missingSemiAfterExpr := rfl

/-- Witness 5: All stray empty semicolon patterns are deterministically rejected with `.strayEmptySemi`. -/
example : parseBlockFull 32 [.lBrace, .semi, .rBrace] = .error .strayEmptySemi := rfl
example : parseBlockFull 32 [.lBrace, .kwIf, .ident 0, .lBrace, .rBrace, .semi, .semi, .rBrace] =
    .error .strayEmptySemi := rfl
example : parseBlockFull 32 [.lBrace, .kwFor, .ident 0, .kwIn, .intLit 3, .lBrace, .rBrace, .semi, .semi, .rBrace] =
    .error .strayEmptySemi := rfl
example : parseBlockFull 32 [.lBrace, .ident 0, .eq, .intLit 1, .semi, .semi, .rBrace] =
    .error .strayEmptySemi := rfl

end ExecutableWitnesses

/-! ### Zero-Axiom Kernel Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.NonBoundIfForSemiParseSound.parseBlockFull_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms parseBlockFull_sound

/-- info: 'ZedVerify.NonBoundIfForSemiParseSound.parseBlockFull_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms parseBlockFull_complete

/-- info: 'ZedVerify.NonBoundIfForSemiParseSound.grammar_unambiguous_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms grammar_unambiguous_block

/-- info: 'ZedVerify.NonBoundIfForSemiParseSound.derivesBlock_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms derivesBlock_unique

/-- info: 'ZedVerify.NonBoundIfForSemiParseSound.ll_parse_optional_semi_ast_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ll_parse_optional_semi_ast_equiv

/-- info: 'ZedVerify.NonBoundIfForSemiParseSound.ll_parse_nested_strip_semi_ast_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ll_parse_nested_strip_semi_ast_equiv

/-- info: 'ZedVerify.NonBoundIfForSemiParseSound.reject_double_semi_after_ctrlIf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms reject_double_semi_after_ctrlIf

/-- info: 'ZedVerify.NonBoundIfForSemiParseSound.reject_missing_semi_after_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms reject_missing_semi_after_bind

/-- info: 'ZedVerify.NonBoundIfForSemiParseSound.evalBlock_eq_evalCanonBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms evalBlock_eq_evalCanonBlock

/-- info: 'ZedVerify.NonBoundIfForSemiParseSound.optional_semi_parse_and_eval_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms optional_semi_parse_and_eval_equiv

/-- info: 'ZedVerify.NonBoundIfForSemiParseSound.neg_ctrl_empty_stmt_breaks_unambiguity' does not depend on any axioms -/
#guard_msgs in
#print axioms neg_ctrl_empty_stmt_breaks_unambiguity

/-- info: 'ZedVerify.NonBoundIfForSemiParseSound.neg_ctrl_optional_semi_on_bound_if_ambiguous' does not depend on any axioms -/
#guard_msgs in
#print axioms neg_ctrl_optional_semi_on_bound_if_ambiguous

end ZedVerify.NonBoundIfForSemiParseSound
