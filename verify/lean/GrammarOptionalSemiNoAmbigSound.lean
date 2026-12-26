/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs (Final v0.9.1 Rule):
  LL(1) Unambiguity of Strict No-Semicolon Non-Bound `if`/`for` Statements,
  Fail-Closed `E_SYN_EMPTY_STMT` Rejection of Any Trailing/Stray `;`,
  and Record-Block Lint Equivalence (`W_REDUNDANT_BLOCK_RETURN`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/GrammarOptionalSemiNoAmbigSound.lean
  Mirrors:
    - zed/grammar/syntax.peg (`IfStmt`, `For`, `Block`, `ExprStmt`)
    - zed/selfhost/syntax/parser/stmt.zed (`parse_block_item`, `parse_expr_block_item`)
    - zed/selfhost/stage1_driver/parse_ctrl.zed (`step_if_loop_parse`, `step_block_next`,
      `step_mk_bind`, `step_ctrl_frames`)
    - zed/selfhost/syntax/ast/dot_assign.zed (`da_diag_bare_with_exposed`,
      `da_diag_empty_block_value`, `da_diag_dup_def`)
    - zed/selfhost/check/block_check/analyze_forms.zed
      (Form 1 bare-tail vs Form 2 dot-exposed closed-record synthesis)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and standard-kernel proofs only;
  zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Token Alphabet, Stratified LL(1) CST, Canonical AST, Yield & Size
      - `Tok`, `AddOp`, mutually inductive CST (`Block`, `BlockBody`, `NonEmptyBody`,
        `CtrlStmt`, `CtrlIf`, `ElseTail`, `CtrlFor`, `RecordLit`, `FieldList`,
        `Expr`, `AddExpr`, `MulExpr`, `UnaryExpr`, `AtomExpr`)
      - Canonical semantic AST (`CanonBlock`, `CanonStmt`, `CanonIf`, `CanonElseTail`,
        `CanonFor`, `CanonExpr`) and `eraseBlock`
      - Non-bound `if`/`for` terminate strictly at `}` with NO trailing `;`

    Part 2 — Relational CFG Derivations & Bidirectional Yield Equivalence
      - Explicit inductive CFG derivation judgments (`DerivesBlock`, `DerivesBlockBody`,
        `DerivesNonEmpty`, `DerivesCtrl`, `DerivesCtrlIf`, `DerivesElseTail`,
        `DerivesCtrlFor`, `DerivesRecordLit`, `DerivesFieldList`, `DerivesExpr`,
        `DerivesAddExpr`, `DerivesMulExpr`, `DerivesUnaryExpr`, `DerivesAtomExpr`)
      - Bidirectional soundness & completeness (`derivesBlock_iff_yield`)

    Part 3 — Explicit LL(1) FIRST / FOLLOW Sets, Disjointness, Predictive Table &
             Structural Yield Boundaries
      - Explicit `NonTerm`, `ProdId`, `ll1Predict`
      - Pairwise LL(1) disjointness theorems across all nonterminals, including
        `ntAfterCtrl` strictly REJECTING `.semi` (`E_SYN_EMPTY_STMT`), accepting `}` or
        `FIRST(NonEmptyBody)`, and rejecting `else`
      - Structural yield boundary lemmas proving `yieldNonEmpty` never starts with
        `;`, `}`, or `else`, and every nonterminal's yield head lies in its `FIRST` set

    Part 4 — Total Fuel-Indexed Deterministic LL(1) Parser: Soundness, Completeness,
             Global CFG Unambiguity, Parse-Format Round-Trip & `E_SYN_EMPTY_STMT` Rejection
      - Total executable LL(1) parser (`parseBlock`, `parseBlockBody`, `parseNonEmpty`,
        `parseCtrlFor`, `parseCtrlIf`, `parseElseTail`, `parseRecordLit`, `parseExpr`,
        `parseAddExpr`, `parseMulExpr`, `parseUnaryExpr`, `parseAtomExpr`) with
        explicit `ParseError` (`emptySemicolon` = `E_SYN_EMPTY_STMT`, `missingSemicolon`,
        `unexpectedToken`, `unexpectedEof`, `outOfFuel`)
      - Exact soundness (`parseBlock_sound`, `parseBlockFull_sound`) and completeness /
        parse-format round-trip (`parseBlock_complete`, `parseBlockFull_complete`)
      - Global CFG unambiguity (`grammar_unambiguous_block`, `derivesBlock_unique`,
        `ctrlIf_no_dangling_else`)
      - Universal fail-closed `E_SYN_EMPTY_STMT` theorems on standalone `;`, leading `;`,
        SINGLE trailing `;` after non-bound `if`/`for` (`hard_error_trailing_semi_after_ctrl`),
        and double `;;` after any statement (`hard_error_double_semi_after_*`),
        plus `hard_error_missing_semi_after_bind`

    Part 5 — Operational Semantics & Record-Block Lint Equivalence (`W_REDUNDANT_BLOCK_RETURN`)
      - Big-step evaluators (`evalBlock`, `evalCanonBlock`) with lexical environments,
        dot-exposed record accumulation, `if`/`else if`/`else`, bounded `for ... where`,
        `return`, and `break`
      - Free-variable analysis (`freeVarsCanonExpr`), environment-agreement theorem
        (`evalCanonExpr_env_agree`), four-form block classifier (`BlockForm`),
        soundness gate (`CanLintRecordBlock`), and rewrite (`lintRewriteRecordBlock`)
      - Record-block lint semantic equivalence (`lint_record_block_eval_equiv`),
        exposed-form preservation (`lint_record_block_form_exposed`), CST round-trip
        parse equivalence (`lint_record_block_cst_roundtrip`), and unified master
        theorem (`grammar_no_semi_and_record_lint_master_sound`)

    Part 6 — Constructive Negative-Control Counterexample Theorems (`¬ ...`)
      - 8 concrete counterexamples proving each grammar and lint precondition is
        strictly necessary

    Part 7 — Kernel-Checked Executable Witnesses & Zero-Trust Axiom Audits (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/GrammarOptionalSemiNoAmbigSound.lean
-/

namespace ZedVerify.GrammarOptionalSemiNoAmbigSound

/-! ============================================================================
    Part 1: Token Alphabet, Stratified LL(1) CST, Canonical AST, Yield, Size &
            Optional-Semicolon Erasure
    ============================================================================ -/

/-- Terminal token alphabet for Zed's block, control-flow, expression, and
    record-literal grammar. -/
inductive Tok where
  | lbrace
  | rbrace
  | lparen
  | rparen
  | semi
  | comma
  | colon
  | dot
  | eq
  | kwIf
  | kwElse
  | kwFor
  | kwIn
  | kwWhere
  | kwReturn
  | kwBreak
  | plus
  | minus
  | star
  | ident (id : Nat)
  | intLit (n : Nat)
  deriving DecidableEq, Repr

/-- Additive binary operator. -/
inductive AddOp where
  | add
  | sub
  deriving DecidableEq, Repr

/-- Token emitted by an additive operator. -/
def AddOp.toTok : AddOp → Tok
  | .add => .plus
  | .sub => .minus

mutual

/-- A braced block `{ <body > }`. -/
inductive Block where
  | mk (body : BlockBody)

/-- Either an empty block body or a non-empty sequence of statements/tail expr. -/
inductive BlockBody where
  | empty
  | nonEmpty (ne : NonEmptyBody)

/-- Non-empty block body with strictly LL(1) v0.9.1 statement boundaries:
    - Non-bound `if`/`for` statements terminate strictly at `}` with NO trailing `;`
      (any trailing `;` is FORBIDDEN and produces `E_SYN_EMPTY_STMT`).
    - Bindings (`x = e;`), dot-field exposures (`.f = e;`), `return e;`, `break;`,
      and non-tail expression statements (`e;`) require a mandatory `;`.
    - No empty `;` statement production exists anywhere in the grammar. -/
inductive NonEmptyBody where
  | ctrlLast (c : CtrlStmt)
  | ctrlSeq (c : CtrlStmt) (rest : NonEmptyBody)
  | bindSeq (x : Nat) (e : Expr) (rest : BlockBody)
  | dotSeq (f : Nat) (e : Expr) (rest : BlockBody)
  | retSeq (e : Expr) (rest : BlockBody)
  | brkSeq (rest : BlockBody)
  | exprSemi (e : Expr) (rest : BlockBody)
  | exprTail (e : Expr)

/-- Non-bound control-flow statement (`if` or `for`). -/
inductive CtrlStmt where
  | ifStmt (ci : CtrlIf)
  | forStmt (cf : CtrlFor)

/-- Non-bound `if cond { ... } else ...` statement. -/
inductive CtrlIf where
  | mk (cond : AddExpr) (thenBlk : Block) (tail : ElseTail)

/-- Optional `else if` / `else` tail of a `CtrlIf`. -/
inductive ElseTail where
  | none
  | elseBlk (blk : Block)
  | elseIf (ci : CtrlIf)

/-- Non-bound `for x in bound (where guard)? { ... }` statement. -/
inductive CtrlFor where
  | mk (var : Nat) (bound : AddExpr) (guard : Option AddExpr) (body : Block)

/-- Non-empty closed record literal `{ f1: e1, f2: e2, ... }`.
    Note: empty `{}` is an empty block, not a record literal, matching Zed's
    block/record disambiguation. -/
inductive RecordLit where
  | mk (fields : FieldList)

/-- Non-empty comma-separated list of `ident : Expr` record fields. -/
inductive FieldList where
  | single (f : Nat) (e : Expr)
  | cons (f : Nat) (e : Expr) (rest : FieldList)

/-- Expression: either an arithmetic expression or a record literal `{ f: e, ... }`. -/
inductive Expr where
  | arith (a : AddExpr)
  | recLit (r : RecordLit)

/-- Additive expression `m (+ m | - m)*` represented right-associatively for LL(1). -/
inductive AddExpr where
  | base (m : MulExpr)
  | bin (m : MulExpr) (op : AddOp) (rest : AddExpr)

/-- Multiplicative expression `u (* u)*` represented right-associatively for LL(1). -/
inductive MulExpr where
  | base (u : UnaryExpr)
  | mul (u : UnaryExpr) (rest : MulExpr)

/-- Unary expression (`-u` or atom). -/
inductive UnaryExpr where
  | atom (a : AtomExpr)
  | neg (u : UnaryExpr)

/-- Atomic expression: integer literal, variable identifier, or parenthesized expr. -/
inductive AtomExpr where
  | intLit (n : Nat)
  | var (x : Nat)
  | paren (e : Expr)

end

/-! ### Token Yield Functions (Canonical No-Semi Formatter) -/

mutual

def yieldBlock : Block → List Tok
  | .mk body => .lbrace :: yieldBlockBody body ++ [.rbrace]

def yieldBlockBody : BlockBody → List Tok
  | .empty => []
  | .nonEmpty ne => yieldNonEmpty ne

def yieldNonEmpty : NonEmptyBody → List Tok
  | .ctrlLast c => yieldCtrl c
  | .ctrlSeq c rest => yieldCtrl c ++ yieldNonEmpty rest
  | .bindSeq x e rest => .ident x :: .eq :: yieldExpr e ++ (.semi :: yieldBlockBody rest)
  | .dotSeq f e rest => .dot :: .ident f :: .eq :: yieldExpr e ++ (.semi :: yieldBlockBody rest)
  | .retSeq e rest => .kwReturn :: yieldExpr e ++ (.semi :: yieldBlockBody rest)
  | .brkSeq rest => .kwBreak :: .semi :: yieldBlockBody rest
  | .exprSemi e rest => yieldExpr e ++ (.semi :: yieldBlockBody rest)
  | .exprTail e => yieldExpr e

def yieldCtrl : CtrlStmt → List Tok
  | .ifStmt ci => yieldCtrlIf ci
  | .forStmt cf => yieldCtrlFor cf

def yieldCtrlIf : CtrlIf → List Tok
  | .mk cond thenBlk tail =>
      .kwIf :: yieldAddExpr cond ++ yieldBlock thenBlk ++ yieldElseTail tail

def yieldElseTail : ElseTail → List Tok
  | .none => []
  | .elseBlk blk => .kwElse :: yieldBlock blk
  | .elseIf ci => .kwElse :: yieldCtrlIf ci

def yieldCtrlFor : CtrlFor → List Tok
  | .mk var bound none body =>
      .kwFor :: .ident var :: .kwIn :: yieldAddExpr bound ++ yieldBlock body
  | .mk var bound (some g) body =>
      .kwFor :: .ident var :: .kwIn :: yieldAddExpr bound ++
        (.kwWhere :: yieldAddExpr g ++ yieldBlock body)

def yieldRecordLit : RecordLit → List Tok
  | .mk fields => .lbrace :: yieldFieldList fields ++ [.rbrace]

def yieldFieldList : FieldList → List Tok
  | .single f e => .ident f :: .colon :: yieldExpr e
  | .cons f e rest => .ident f :: .colon :: yieldExpr e ++ (.comma :: yieldFieldList rest)

def yieldExpr : Expr → List Tok
  | .arith a => yieldAddExpr a
  | .recLit r => yieldRecordLit r

def yieldAddExpr : AddExpr → List Tok
  | .base m => yieldMulExpr m
  | .bin m op rest => yieldMulExpr m ++ (op.toTok :: yieldAddExpr rest)

def yieldMulExpr : MulExpr → List Tok
  | .base u => yieldUnaryExpr u
  | .mul u rest => yieldUnaryExpr u ++ (.star :: yieldMulExpr rest)

def yieldUnaryExpr : UnaryExpr → List Tok
  | .atom a => yieldAtomExpr a
  | .neg u => .minus :: yieldUnaryExpr u

def yieldAtomExpr : AtomExpr → List Tok
  | .intLit n => [.intLit n]
  | .var x => [.ident x]
  | .paren e => .lparen :: yieldExpr e ++ [.rparen]

end

/-! ### Structural Size Measures (for Parser Fuel Bounds) -/

mutual

def sizeBlock : Block → Nat
  | .mk body => sizeBlockBody body + 2

def sizeBlockBody : BlockBody → Nat
  | .empty => 1
  | .nonEmpty ne => sizeNonEmpty ne + 1

def sizeNonEmpty : NonEmptyBody → Nat
  | .ctrlLast c => sizeCtrl c + 2
  | .ctrlSeq c rest => sizeCtrl c + sizeNonEmpty rest + 2
  | .bindSeq _ e rest => sizeExpr e + sizeBlockBody rest + 4
  | .dotSeq _ e rest => sizeExpr e + sizeBlockBody rest + 5
  | .retSeq e rest => sizeExpr e + sizeBlockBody rest + 3
  | .brkSeq rest => sizeBlockBody rest + 3
  | .exprSemi e rest => sizeExpr e + sizeBlockBody rest + 2
  | .exprTail e => sizeExpr e + 2

def sizeCtrl : CtrlStmt → Nat
  | .ifStmt ci => sizeCtrlIf ci + 1
  | .forStmt cf => sizeCtrlFor cf + 1

def sizeCtrlIf : CtrlIf → Nat
  | .mk cond thenBlk tail => sizeAddExpr cond + sizeBlock thenBlk + sizeElseTail tail + 2

def sizeElseTail : ElseTail → Nat
  | .none => 1
  | .elseBlk blk => sizeBlock blk + 2
  | .elseIf ci => sizeCtrlIf ci + 2

def sizeCtrlFor : CtrlFor → Nat
  | .mk _ bound none body => sizeAddExpr bound + sizeBlock body + 4
  | .mk _ bound (some g) body => sizeAddExpr bound + sizeAddExpr g + sizeBlock body + 5

def sizeRecordLit : RecordLit → Nat
  | .mk fields => sizeFieldList fields + 3

def sizeFieldList : FieldList → Nat
  | .single _ e => sizeExpr e + 3
  | .cons _ e rest => sizeExpr e + sizeFieldList rest + 4

def sizeExpr : Expr → Nat
  | .arith a => sizeAddExpr a + 1
  | .recLit r => sizeRecordLit r + 1

def sizeAddExpr : AddExpr → Nat
  | .base m => sizeMulExpr m + 1
  | .bin m _ rest => sizeMulExpr m + sizeAddExpr rest + 2

def sizeMulExpr : MulExpr → Nat
  | .base u => sizeUnaryExpr u + 1
  | .mul u rest => sizeUnaryExpr u + sizeMulExpr rest + 2

def sizeUnaryExpr : UnaryExpr → Nat
  | .atom a => sizeAtomExpr a + 1
  | .neg u => sizeUnaryExpr u + 2

def sizeAtomExpr : AtomExpr → Nat
  | .intLit _ => 2
  | .var _ => 2
  | .paren e => sizeExpr e + 3

end

/-! ### Canonical Semantic AST -/

mutual

/-- Canonical block representation: a flat list of prefix statements and an
    optional bare tail expression. -/
inductive CanonBlock where
  | mk (stmts : List CanonStmt) (tail : Option CanonExpr)

/-- Canonical statement inside a block. -/
inductive CanonStmt where
  | ifStmt (ci : CanonIf)
  | forStmt (cf : CanonFor)
  | bind (x : Nat) (e : CanonExpr)
  | dotField (f : Nat) (e : CanonExpr)
  | ret (e : CanonExpr)
  | brk
  | exprStmt (e : CanonExpr)

inductive CanonIf where
  | mk (cond : CanonExpr) (thenBlk : CanonBlock) (tail : CanonElseTail)

inductive CanonElseTail where
  | none
  | elseBlk (blk : CanonBlock)
  | elseIf (ci : CanonIf)

inductive CanonFor where
  | mk (var : Nat) (bound : CanonExpr) (guard : Option CanonExpr) (body : CanonBlock)

inductive CanonExpr where
  | intLit (n : Nat)
  | var (x : Nat)
  | neg (e : CanonExpr)
  | add (lhs rhs : CanonExpr)
  | sub (lhs rhs : CanonExpr)
  | mul (lhs rhs : CanonExpr)
  | recLit (fields : List (Nat × CanonExpr))

end

/-! ### CST-to-Canonical Lowering -/

mutual

def eraseBlock : Block → CanonBlock
  | .mk body => eraseBlockBody body

def eraseBlockBody : BlockBody → CanonBlock
  | .empty => .mk [] none
  | .nonEmpty ne => eraseNonEmpty ne

def eraseNonEmpty : NonEmptyBody → CanonBlock
  | .ctrlLast c => .mk [eraseCtrl c] none
  | .ctrlSeq c rest =>
      match eraseNonEmpty rest with
      | .mk stmts tail => .mk (eraseCtrl c :: stmts) tail
  | .bindSeq x e rest =>
      match eraseBlockBody rest with
      | .mk stmts tail => .mk (.bind x (eraseExpr e) :: stmts) tail
  | .dotSeq f e rest =>
      match eraseBlockBody rest with
      | .mk stmts tail => .mk (.dotField f (eraseExpr e) :: stmts) tail
  | .retSeq e rest =>
      match eraseBlockBody rest with
      | .mk stmts tail => .mk (.ret (eraseExpr e) :: stmts) tail
  | .brkSeq rest =>
      match eraseBlockBody rest with
      | .mk stmts tail => .mk (.brk :: stmts) tail
  | .exprSemi e rest =>
      match eraseBlockBody rest with
      | .mk stmts tail => .mk (.exprStmt (eraseExpr e) :: stmts) tail
  | .exprTail e => .mk [] (some (eraseExpr e))

def eraseCtrl : CtrlStmt → CanonStmt
  | .ifStmt ci => .ifStmt (eraseCtrlIf ci)
  | .forStmt cf => .forStmt (eraseCtrlFor cf)

def eraseCtrlIf : CtrlIf → CanonIf
  | .mk cond thenBlk tail =>
      .mk (eraseAddExpr cond) (eraseBlock thenBlk) (eraseElseTail tail)

def eraseElseTail : ElseTail → CanonElseTail
  | .none => .none
  | .elseBlk blk => .elseBlk (eraseBlock blk)
  | .elseIf ci => .elseIf (eraseCtrlIf ci)

def eraseCtrlFor : CtrlFor → CanonFor
  | .mk var bound none body =>
      .mk var (eraseAddExpr bound) none (eraseBlock body)
  | .mk var bound (some g) body =>
      .mk var (eraseAddExpr bound) (some (eraseAddExpr g)) (eraseBlock body)

def eraseRecordLit : RecordLit → List (Nat × CanonExpr)
  | .mk fields => eraseFieldList fields

def eraseFieldList : FieldList → List (Nat × CanonExpr)
  | .single f e => [(f, eraseExpr e)]
  | .cons f e rest => (f, eraseExpr e) :: eraseFieldList rest

def eraseExpr : Expr → CanonExpr
  | .arith a => eraseAddExpr a
  | .recLit r => .recLit (eraseRecordLit r)

def eraseAddExpr : AddExpr → CanonExpr
  | .base m => eraseMulExpr m
  | .bin m .add rest => .add (eraseMulExpr m) (eraseAddExpr rest)
  | .bin m .sub rest => .sub (eraseMulExpr m) (eraseAddExpr rest)

def eraseMulExpr : MulExpr → CanonExpr
  | .base u => eraseUnaryExpr u
  | .mul u rest => .mul (eraseUnaryExpr u) (eraseMulExpr rest)

def eraseUnaryExpr : UnaryExpr → CanonExpr
  | .atom a => eraseAtomExpr a
  | .neg u => .neg (eraseUnaryExpr u)

def eraseAtomExpr : AtomExpr → CanonExpr
  | .intLit n => .intLit n
  | .var x => .var x
  | .paren e => eraseExpr e

end

/-- Canonical v0.9.1 block formatter (strictly emits NO trailing `;` after non-bound `if`/`for`). -/
def formatBlock (b : Block) : List Tok :=
  yieldBlock b

/-! ============================================================================
    Part 2: Relational CFG Derivations & Bidirectional Yield Equivalence
    ============================================================================ -/

mutual

inductive DerivesBlock : Block → List Tok → Prop where
  | mk {body ts} :
      DerivesBlockBody body ts →
      DerivesBlock (.mk body) (.lbrace :: ts ++ [.rbrace])

inductive DerivesBlockBody : BlockBody → List Tok → Prop where
  | empty : DerivesBlockBody .empty []
  | nonEmpty {ne ts} : DerivesNonEmpty ne ts → DerivesBlockBody (.nonEmpty ne) ts

inductive DerivesNonEmpty : NonEmptyBody → List Tok → Prop where
  | ctrlLast {c ts} :
      DerivesCtrl c ts →
      DerivesNonEmpty (.ctrlLast c) ts
  | ctrlSeq {c rest ts1 ts2} :
      DerivesCtrl c ts1 →
      DerivesNonEmpty rest ts2 →
      DerivesNonEmpty (.ctrlSeq c rest) (ts1 ++ ts2)
  | bindSeq {x e rest ts1 ts2} :
      DerivesExpr e ts1 →
      DerivesBlockBody rest ts2 →
      DerivesNonEmpty (.bindSeq x e rest) (.ident x :: .eq :: ts1 ++ (.semi :: ts2))
  | dotSeq {f e rest ts1 ts2} :
      DerivesExpr e ts1 →
      DerivesBlockBody rest ts2 →
      DerivesNonEmpty (.dotSeq f e rest) (.dot :: .ident f :: .eq :: ts1 ++ (.semi :: ts2))
  | retSeq {e rest ts1 ts2} :
      DerivesExpr e ts1 →
      DerivesBlockBody rest ts2 →
      DerivesNonEmpty (.retSeq e rest) (.kwReturn :: ts1 ++ (.semi :: ts2))
  | brkSeq {rest ts} :
      DerivesBlockBody rest ts →
      DerivesNonEmpty (.brkSeq rest) (.kwBreak :: .semi :: ts)
  | exprSemi {e rest ts1 ts2} :
      DerivesExpr e ts1 →
      DerivesBlockBody rest ts2 →
      DerivesNonEmpty (.exprSemi e rest) (ts1 ++ (.semi :: ts2))
  | exprTail {e ts} :
      DerivesExpr e ts →
      DerivesNonEmpty (.exprTail e) ts

inductive DerivesCtrl : CtrlStmt → List Tok → Prop where
  | ifStmt {ci ts} : DerivesCtrlIf ci ts → DerivesCtrl (.ifStmt ci) ts
  | forStmt {cf ts} : DerivesCtrlFor cf ts → DerivesCtrl (.forStmt cf) ts

inductive DerivesCtrlIf : CtrlIf → List Tok → Prop where
  | mk {cond thenBlk tail ts1 ts2 ts3} :
      DerivesAddExpr cond ts1 →
      DerivesBlock thenBlk ts2 →
      DerivesElseTail tail ts3 →
      DerivesCtrlIf (.mk cond thenBlk tail) (.kwIf :: ts1 ++ ts2 ++ ts3)

inductive DerivesElseTail : ElseTail → List Tok → Prop where
  | none : DerivesElseTail .none []
  | elseBlk {blk ts} : DerivesBlock blk ts → DerivesElseTail (.elseBlk blk) (.kwElse :: ts)
  | elseIf {ci ts} : DerivesCtrlIf ci ts → DerivesElseTail (.elseIf ci) (.kwElse :: ts)

inductive DerivesCtrlFor : CtrlFor → List Tok → Prop where
  | noGuard {var bound body ts1 ts2} :
      DerivesAddExpr bound ts1 →
      DerivesBlock body ts2 →
      DerivesCtrlFor (.mk var bound none body) (.kwFor :: .ident var :: .kwIn :: ts1 ++ ts2)
  | withGuard {var bound g body ts1 ts2 ts3} :
      DerivesAddExpr bound ts1 →
      DerivesAddExpr g ts2 →
      DerivesBlock body ts3 →
      DerivesCtrlFor (.mk var bound (some g) body)
        (.kwFor :: .ident var :: .kwIn :: ts1 ++ (.kwWhere :: ts2 ++ ts3))

inductive DerivesRecordLit : RecordLit → List Tok → Prop where
  | mk {fields ts} :
      DerivesFieldList fields ts →
      DerivesRecordLit (.mk fields) (.lbrace :: ts ++ [.rbrace])

inductive DerivesFieldList : FieldList → List Tok → Prop where
  | single {f e ts} :
      DerivesExpr e ts →
      DerivesFieldList (.single f e) (.ident f :: .colon :: ts)
  | cons {f e rest ts1 ts2} :
      DerivesExpr e ts1 →
      DerivesFieldList rest ts2 →
      DerivesFieldList (.cons f e rest) (.ident f :: .colon :: ts1 ++ (.comma :: ts2))

inductive DerivesExpr : Expr → List Tok → Prop where
  | arith {a ts} : DerivesAddExpr a ts → DerivesExpr (.arith a) ts
  | recLit {r ts} : DerivesRecordLit r ts → DerivesExpr (.recLit r) ts

inductive DerivesAddExpr : AddExpr → List Tok → Prop where
  | base {m ts} : DerivesMulExpr m ts → DerivesAddExpr (.base m) ts
  | bin {m op rest ts1 ts2} :
      DerivesMulExpr m ts1 →
      DerivesAddExpr rest ts2 →
      DerivesAddExpr (.bin m op rest) (ts1 ++ (op.toTok :: ts2))

inductive DerivesMulExpr : MulExpr → List Tok → Prop where
  | base {u ts} : DerivesUnaryExpr u ts → DerivesMulExpr (.base u) ts
  | mul {u rest ts1 ts2} :
      DerivesUnaryExpr u ts1 →
      DerivesMulExpr rest ts2 →
      DerivesMulExpr (.mul u rest) (ts1 ++ (.star :: ts2))

inductive DerivesUnaryExpr : UnaryExpr → List Tok → Prop where
  | atom {a ts} : DerivesAtomExpr a ts → DerivesUnaryExpr (.atom a) ts
  | neg {u ts} : DerivesUnaryExpr u ts → DerivesUnaryExpr (.neg u) (.minus :: ts)

inductive DerivesAtomExpr : AtomExpr → List Tok → Prop where
  | intLit {n} : DerivesAtomExpr (.intLit n) [.intLit n]
  | var {x} : DerivesAtomExpr (.var x) [.ident x]
  | paren {e ts} : DerivesExpr e ts → DerivesAtomExpr (.paren e) (.lparen :: ts ++ [.rparen])

end

mutual

theorem derivesBlock_sound {b ts} (h : DerivesBlock b ts) : yieldBlock b = ts := by
  cases h with
  | mk hb => simp [yieldBlock, derivesBlockBody_sound hb]

theorem derivesBlockBody_sound {body ts} (h : DerivesBlockBody body ts) :
    yieldBlockBody body = ts := by
  cases h with
  | empty => rfl
  | nonEmpty hne => exact derivesNonEmpty_sound hne

theorem derivesNonEmpty_sound {ne ts} (h : DerivesNonEmpty ne ts) : yieldNonEmpty ne = ts := by
  cases h with
  | ctrlLast hc => simp [yieldNonEmpty, derivesCtrl_sound hc]
  | ctrlSeq hc hr => simp [yieldNonEmpty, derivesCtrl_sound hc, derivesNonEmpty_sound hr]
  | bindSeq he hr => simp [yieldNonEmpty, derivesExpr_sound he, derivesBlockBody_sound hr]
  | dotSeq he hr => simp [yieldNonEmpty, derivesExpr_sound he, derivesBlockBody_sound hr]
  | retSeq he hr => simp [yieldNonEmpty, derivesExpr_sound he, derivesBlockBody_sound hr]
  | brkSeq hr => simp [yieldNonEmpty, derivesBlockBody_sound hr]
  | exprSemi he hr => simp [yieldNonEmpty, derivesExpr_sound he, derivesBlockBody_sound hr]
  | exprTail he => simp [yieldNonEmpty, derivesExpr_sound he]

theorem derivesCtrl_sound {c ts} (h : DerivesCtrl c ts) : yieldCtrl c = ts := by
  cases h with
  | ifStmt hci => exact derivesCtrlIf_sound hci
  | forStmt hcf => exact derivesCtrlFor_sound hcf

theorem derivesCtrlIf_sound {ci ts} (h : DerivesCtrlIf ci ts) : yieldCtrlIf ci = ts := by
  cases h with
  | mk hc hb ht =>
    simp [yieldCtrlIf, derivesAddExpr_sound hc, derivesBlock_sound hb, derivesElseTail_sound ht]

theorem derivesElseTail_sound {tail ts} (h : DerivesElseTail tail ts) :
    yieldElseTail tail = ts := by
  cases h with
  | none => rfl
  | elseBlk hb => simp [yieldElseTail, derivesBlock_sound hb]
  | elseIf hci => simp [yieldElseTail, derivesCtrlIf_sound hci]

theorem derivesCtrlFor_sound {cf ts} (h : DerivesCtrlFor cf ts) : yieldCtrlFor cf = ts := by
  cases h with
  | noGuard hb hbody =>
    simp [yieldCtrlFor, derivesAddExpr_sound hb, derivesBlock_sound hbody]
  | withGuard hb hg hbody =>
    simp [yieldCtrlFor, derivesAddExpr_sound hb, derivesAddExpr_sound hg, derivesBlock_sound hbody]

theorem derivesRecordLit_sound {r ts} (h : DerivesRecordLit r ts) : yieldRecordLit r = ts := by
  cases h with
  | mk hf => simp [yieldRecordLit, derivesFieldList_sound hf]

theorem derivesFieldList_sound {fl ts} (h : DerivesFieldList fl ts) : yieldFieldList fl = ts := by
  cases h with
  | single he => simp [yieldFieldList, derivesExpr_sound he]
  | cons he hr => simp [yieldFieldList, derivesExpr_sound he, derivesFieldList_sound hr]

theorem derivesExpr_sound {e ts} (h : DerivesExpr e ts) : yieldExpr e = ts := by
  cases h with
  | arith ha => exact derivesAddExpr_sound ha
  | recLit hr => exact derivesRecordLit_sound hr

theorem derivesAddExpr_sound {a ts} (h : DerivesAddExpr a ts) : yieldAddExpr a = ts := by
  cases h with
  | base hm => exact derivesMulExpr_sound hm
  | bin hm hr => simp [yieldAddExpr, derivesMulExpr_sound hm, derivesAddExpr_sound hr]

theorem derivesMulExpr_sound {m ts} (h : DerivesMulExpr m ts) : yieldMulExpr m = ts := by
  cases h with
  | base hu => exact derivesUnaryExpr_sound hu
  | mul hu hr => simp [yieldMulExpr, derivesUnaryExpr_sound hu, derivesMulExpr_sound hr]

theorem derivesUnaryExpr_sound {u ts} (h : DerivesUnaryExpr u ts) : yieldUnaryExpr u = ts := by
  cases h with
  | atom ha => exact derivesAtomExpr_sound ha
  | neg hu => simp [yieldUnaryExpr, derivesUnaryExpr_sound hu]

theorem derivesAtomExpr_sound {a ts} (h : DerivesAtomExpr a ts) : yieldAtomExpr a = ts := by
  cases h with
  | intLit => rfl
  | var => rfl
  | paren he => simp [yieldAtomExpr, derivesExpr_sound he]

end

mutual

theorem derivesBlock_complete (b : Block) : DerivesBlock b (yieldBlock b) := by
  cases b with
  | mk body => exact .mk (derivesBlockBody_complete body)

theorem derivesBlockBody_complete (body : BlockBody) :
    DerivesBlockBody body (yieldBlockBody body) := by
  cases body with
  | empty => exact .empty
  | nonEmpty ne => exact .nonEmpty (derivesNonEmpty_complete ne)

theorem derivesNonEmpty_complete (ne : NonEmptyBody) :
    DerivesNonEmpty ne (yieldNonEmpty ne) := by
  cases ne with
  | ctrlLast c => exact .ctrlLast (derivesCtrl_complete c)
  | ctrlSeq c rest => exact .ctrlSeq (derivesCtrl_complete c) (derivesNonEmpty_complete rest)
  | bindSeq x e rest => exact .bindSeq (derivesExpr_complete e) (derivesBlockBody_complete rest)
  | dotSeq f e rest => exact .dotSeq (derivesExpr_complete e) (derivesBlockBody_complete rest)
  | retSeq e rest => exact .retSeq (derivesExpr_complete e) (derivesBlockBody_complete rest)
  | brkSeq rest => exact .brkSeq (derivesBlockBody_complete rest)
  | exprSemi e rest => exact .exprSemi (derivesExpr_complete e) (derivesBlockBody_complete rest)
  | exprTail e => exact .exprTail (derivesExpr_complete e)

theorem derivesCtrl_complete (c : CtrlStmt) : DerivesCtrl c (yieldCtrl c) := by
  cases c with
  | ifStmt ci => exact .ifStmt (derivesCtrlIf_complete ci)
  | forStmt cf => exact .forStmt (derivesCtrlFor_complete cf)

theorem derivesCtrlIf_complete (ci : CtrlIf) : DerivesCtrlIf ci (yieldCtrlIf ci) := by
  cases ci with
  | mk cond thenBlk tail =>
    exact .mk (derivesAddExpr_complete cond) (derivesBlock_complete thenBlk)
      (derivesElseTail_complete tail)

theorem derivesElseTail_complete (tail : ElseTail) : DerivesElseTail tail (yieldElseTail tail) := by
  cases tail with
  | none => exact .none
  | elseBlk blk => exact .elseBlk (derivesBlock_complete blk)
  | elseIf ci => exact .elseIf (derivesCtrlIf_complete ci)

theorem derivesCtrlFor_complete (cf : CtrlFor) : DerivesCtrlFor cf (yieldCtrlFor cf) := by
  cases cf with
  | mk var bound guard body =>
    cases guard with
    | none => exact .noGuard (derivesAddExpr_complete bound) (derivesBlock_complete body)
    | some g =>
      exact .withGuard (derivesAddExpr_complete bound) (derivesAddExpr_complete g)
        (derivesBlock_complete body)

theorem derivesRecordLit_complete (r : RecordLit) : DerivesRecordLit r (yieldRecordLit r) := by
  cases r with
  | mk fields => exact .mk (derivesFieldList_complete fields)

theorem derivesFieldList_complete (fl : FieldList) : DerivesFieldList fl (yieldFieldList fl) := by
  cases fl with
  | single f e => exact .single (derivesExpr_complete e)
  | cons f e rest => exact .cons (derivesExpr_complete e) (derivesFieldList_complete rest)

theorem derivesExpr_complete (e : Expr) : DerivesExpr e (yieldExpr e) := by
  cases e with
  | arith a => exact .arith (derivesAddExpr_complete a)
  | recLit r => exact .recLit (derivesRecordLit_complete r)

theorem derivesAddExpr_complete (a : AddExpr) : DerivesAddExpr a (yieldAddExpr a) := by
  cases a with
  | base m => exact .base (derivesMulExpr_complete m)
  | bin m op rest => exact .bin (derivesMulExpr_complete m) (derivesAddExpr_complete rest)

theorem derivesMulExpr_complete (m : MulExpr) : DerivesMulExpr m (yieldMulExpr m) := by
  cases m with
  | base u => exact .base (derivesUnaryExpr_complete u)
  | mul u rest => exact .mul (derivesUnaryExpr_complete u) (derivesMulExpr_complete rest)

theorem derivesUnaryExpr_complete (u : UnaryExpr) : DerivesUnaryExpr u (yieldUnaryExpr u) := by
  cases u with
  | atom a => exact .atom (derivesAtomExpr_complete a)
  | neg u => exact .neg (derivesUnaryExpr_complete u)

theorem derivesAtomExpr_complete (a : AtomExpr) : DerivesAtomExpr a (yieldAtomExpr a) := by
  cases a with
  | intLit _ => exact .intLit
  | var _ => exact .var
  | paren e => exact .paren (derivesExpr_complete e)

end

theorem derivesBlock_iff_yield (b : Block) (ts : List Tok) :
    DerivesBlock b ts ↔ yieldBlock b = ts := by
  constructor
  · exact derivesBlock_sound
  · intro h; subst h; exact derivesBlock_complete b

/-! ============================================================================
    Part 3: Explicit LL(1) FIRST / FOLLOW Sets, Disjointness, Predictive Table &
            Structural Yield Boundaries
    ============================================================================ -/

/-- Decidable FIRST predicate for `AtomExpr`. -/
def isAtomStart : Tok → Bool
  | .intLit _ => true
  | .ident _ => true
  | .lparen => true
  | _ => false

/-- Decidable FIRST predicate for `AddExpr` / `MulExpr` / `UnaryExpr`. -/
def isArithStart : Tok → Bool
  | .minus => true
  | t => isAtomStart t

/-- Decidable FIRST predicate for `Expr` (arithmetic or record literal `{ f: e }`). -/
def isExprStart : Tok → Bool
  | .lbrace => true
  | t => isArithStart t

/-- Decidable FIRST predicate for `CtrlStmt` (`if` or `for`). -/
def isCtrlStart : Tok → Bool
  | .kwIf => true
  | .kwFor => true
  | _ => false

/-- Decidable FIRST predicate for `NonEmptyBody`.
    Critically, `Tok.semi`, `Tok.rbrace`, and `Tok.kwElse` are all `false`. -/
def isNonEmptyStart : Tok → Bool
  | .kwIf => true
  | .kwFor => true
  | .dot => true
  | .kwReturn => true
  | .kwBreak => true
  | t => isExprStart t

/-- Nonterminals of the LL(1) predictive table. -/
inductive NonTerm where
  | ntBlock
  | ntBlockBody
  | ntNonEmpty
  | ntAfterCtrl
  | ntAfterIdent
  | ntAfterExpr
  | ntElseTail
  | ntAfterElse
  | ntForGuard
  | ntFieldTail
  | ntExpr
  | ntAddTail
  | ntMulTail
  | ntUnary
  | ntAtom
  deriving DecidableEq, Repr

/-- Production identifiers in the LL(1) predictive parsing table. -/
inductive ProdId where
  | pBlock
  | pBodyEmpty
  | pBodyNonEmpty
  | pNeCtrl
  | pNeDot
  | pNeReturn
  | pNeBreak
  | pNeIdent
  | pNeNonIdentExpr
  | pAfterCtrlEnd
  | pAfterCtrlNext
  | pAfterIdentBind
  | pAfterIdentExpr
  | pAfterExprSemi
  | pAfterExprEnd
  | pElseSome
  | pElseNone
  | pAfterElseBlock
  | pAfterElseIf
  | pForGuardSome
  | pForGuardNone
  | pFieldComma
  | pFieldEnd
  | pExprRecord
  | pExprArith
  | pAddPlus
  | pAddMinus
  | pAddEnd
  | pMulStar
  | pMulEnd
  | pUnaryNeg
  | pUnaryAtom
  | pAtomInt
  | pAtomVar
  | pAtomParen
  deriving DecidableEq, Repr

/-- Explicit single-token LL(1) predictive table `M[NonTerm, Tok]` for the final v0.9.1 rule.
    Crucially, `M[ntAfterCtrl, .semi] = none` (FORBIDDEN -> `E_SYN_EMPTY_STMT`)! -/
def ll1Predict : NonTerm → Tok → Option ProdId
  | .ntBlock, .lbrace => some .pBlock
  | .ntBlock, _ => none
  | .ntBlockBody, .rbrace => some .pBodyEmpty
  | .ntBlockBody, t => if isNonEmptyStart t then some .pBodyNonEmpty else none
  | .ntNonEmpty, .kwIf => some .pNeCtrl
  | .ntNonEmpty, .kwFor => some .pNeCtrl
  | .ntNonEmpty, .dot => some .pNeDot
  | .ntNonEmpty, .kwReturn => some .pNeReturn
  | .ntNonEmpty, .kwBreak => some .pNeBreak
  | .ntNonEmpty, .ident _ => some .pNeIdent
  | .ntNonEmpty, t => if isExprStart t then some .pNeNonIdentExpr else none
  | .ntAfterCtrl, .rbrace => some .pAfterCtrlEnd
  | .ntAfterCtrl, t => if isNonEmptyStart t then some .pAfterCtrlNext else none
  | .ntAfterIdent, .eq => some .pAfterIdentBind
  | .ntAfterIdent, .plus => some .pAfterIdentExpr
  | .ntAfterIdent, .minus => some .pAfterIdentExpr
  | .ntAfterIdent, .star => some .pAfterIdentExpr
  | .ntAfterIdent, .semi => some .pAfterIdentExpr
  | .ntAfterIdent, .rbrace => some .pAfterIdentExpr
  | .ntAfterIdent, _ => none
  | .ntAfterExpr, .semi => some .pAfterExprSemi
  | .ntAfterExpr, .rbrace => some .pAfterExprEnd
  | .ntAfterExpr, _ => none
  | .ntElseTail, .kwElse => some .pElseSome
  | .ntElseTail, .rbrace => some .pElseNone
  | .ntElseTail, t => if isNonEmptyStart t then some .pElseNone else none
  | .ntAfterElse, .lbrace => some .pAfterElseBlock
  | .ntAfterElse, .kwIf => some .pAfterElseIf
  | .ntAfterElse, _ => none
  | .ntForGuard, .kwWhere => some .pForGuardSome
  | .ntForGuard, .lbrace => some .pForGuardNone
  | .ntForGuard, _ => none
  | .ntFieldTail, .comma => some .pFieldComma
  | .ntFieldTail, .rbrace => some .pFieldEnd
  | .ntFieldTail, _ => none
  | .ntExpr, .lbrace => some .pExprRecord
  | .ntExpr, t => if isArithStart t then some .pExprArith else none
  | .ntAddTail, .plus => some .pAddPlus
  | .ntAddTail, .minus => some .pAddMinus
  | .ntAddTail, .semi => some .pAddEnd
  | .ntAddTail, .rbrace => some .pAddEnd
  | .ntAddTail, .rparen => some .pAddEnd
  | .ntAddTail, .comma => some .pAddEnd
  | .ntAddTail, .lbrace => some .pAddEnd
  | .ntAddTail, .kwWhere => some .pAddEnd
  | .ntAddTail, _ => none
  | .ntMulTail, .star => some .pMulStar
  | .ntMulTail, .plus => some .pMulEnd
  | .ntMulTail, .minus => some .pMulEnd
  | .ntMulTail, .semi => some .pMulEnd
  | .ntMulTail, .rbrace => some .pMulEnd
  | .ntMulTail, .rparen => some .pMulEnd
  | .ntMulTail, .comma => some .pMulEnd
  | .ntMulTail, .lbrace => some .pMulEnd
  | .ntMulTail, .kwWhere => some .pMulEnd
  | .ntMulTail, _ => none
  | .ntUnary, .minus => some .pUnaryNeg
  | .ntUnary, t => if isAtomStart t then some .pUnaryAtom else none
  | .ntAtom, .intLit _ => some .pAtomInt
  | .ntAtom, .ident _ => some .pAtomVar
  | .ntAtom, .lparen => some .pAtomParen
  | .ntAtom, _ => none

/-! ### LL(1) Table Disjointness & Boundary Theorems -/

theorem isNonEmptyStart_semi_false : isNonEmptyStart .semi = false := rfl
theorem isNonEmptyStart_rbrace_false : isNonEmptyStart .rbrace = false := rfl
theorem isNonEmptyStart_else_false : isNonEmptyStart .kwElse = false := rfl
theorem isNonEmptyStart_eq_false : isNonEmptyStart .eq = false := rfl
theorem isNonEmptyStart_plus_false : isNonEmptyStart .plus = false := rfl
theorem isNonEmptyStart_star_false : isNonEmptyStart .star = false := rfl
theorem isNonEmptyStart_comma_false : isNonEmptyStart .comma = false := rfl
theorem isNonEmptyStart_colon_false : isNonEmptyStart .colon = false := rfl
theorem isNonEmptyStart_rparen_false : isNonEmptyStart .rparen = false := rfl

theorem isExprStart_semi_false : isExprStart .semi = false := rfl
theorem isExprStart_rbrace_false : isExprStart .rbrace = false := rfl
theorem isExprStart_else_false : isExprStart .kwElse = false := rfl
theorem isExprStart_if_false : isExprStart .kwIf = false := rfl
theorem isExprStart_for_false : isExprStart .kwFor = false := rfl
theorem isExprStart_dot_false : isExprStart .dot = false := rfl
theorem isExprStart_return_false : isExprStart .kwReturn = false := rfl
theorem isExprStart_break_false : isExprStart .kwBreak = false := rfl

theorem isArithStart_lbrace_false : isArithStart .lbrace = false := rfl

/-- Core LL(1) theorem: `ntBlockBody` rejects leading `;` (hard error). -/
theorem ll1_blockBody_rejects_semi : ll1Predict .ntBlockBody .semi = none := rfl

/-- Core LL(1) theorem: `ntNonEmpty` rejects leading `;` (hard error). -/
theorem ll1_nonEmpty_rejects_semi : ll1Predict .ntNonEmpty .semi = none := rfl

/-- Core LL(1) theorem (FINAL v0.9.1 RULE): `ntAfterCtrl` strictly REJECTS `.semi`
    (forbidden -> `E_SYN_EMPTY_STMT`), closes on `}`, continues on any `FIRST(NonEmptyBody)`,
    and rejects `else`. -/
theorem ll1_afterCtrl_partition :
    ll1Predict .ntAfterCtrl .semi = none ∧
    ll1Predict .ntAfterCtrl .rbrace = some .pAfterCtrlEnd ∧
    ll1Predict .ntAfterCtrl .kwElse = none ∧
    (∀ t, isNonEmptyStart t = true → ll1Predict .ntAfterCtrl t = some .pAfterCtrlNext) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro t ht
  cases t <;> simp [isNonEmptyStart, isExprStart, isArithStart, isAtomStart] at ht <;>
    simp [ll1Predict, isNonEmptyStart, isExprStart, isArithStart, isAtomStart]

/-- Core LL(1) theorem: `ntElseTail` greedily binds `else` (no dangling-else),
    cleanly exits on `}` or any `FIRST(NonEmptyBody)`, and rejects `.semi`. -/
theorem ll1_elseTail_no_conflict :
    ll1Predict .ntElseTail .kwElse = some .pElseSome ∧
    ll1Predict .ntElseTail .semi = none ∧
    ll1Predict .ntElseTail .rbrace = some .pElseNone ∧
    (∀ t, isNonEmptyStart t = true → ll1Predict .ntElseTail t = some .pElseNone) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro t ht
  cases t <;> simp [isNonEmptyStart, isExprStart, isArithStart, isAtomStart] at ht <;>
    simp [ll1Predict, isNonEmptyStart, isExprStart, isArithStart, isAtomStart]

/-- Core LL(1) theorem: `ntExpr` cleanly separates record literals `{ f: e }`
    from arithmetic expressions on a single lookahead token. -/
theorem ll1_expr_record_vs_arith_disjoint :
    ll1Predict .ntExpr .lbrace = some .pExprRecord ∧
    (∀ t, isArithStart t = true → ll1Predict .ntExpr t = some .pExprArith) := by
  refine ⟨rfl, ?_⟩
  intro t ht
  cases t <;> simp [isArithStart, isAtomStart] at ht <;>
    simp [ll1Predict, isArithStart, isAtomStart]

/-! ### Structural Yield Boundary Lemmas -/

theorem yieldAtomExpr_nonempty (a : AtomExpr) :
    ∃ t rest, yieldAtomExpr a = t :: rest ∧ isAtomStart t = true := by
  cases a with
  | intLit n => exact ⟨.intLit n, [], rfl, rfl⟩
  | var x => exact ⟨.ident x, [], rfl, rfl⟩
  | paren e => exact ⟨.lparen, yieldExpr e ++ [.rparen], rfl, rfl⟩

theorem yieldUnaryExpr_nonempty (u : UnaryExpr) :
    ∃ t rest, yieldUnaryExpr u = t :: rest ∧ isArithStart t = true := by
  cases u with
  | atom a =>
    rcases yieldAtomExpr_nonempty a with ⟨t, rest, h, ht⟩
    refine ⟨t, rest, h, ?_⟩
    cases t <;> simp [isAtomStart] at ht <;> rfl
  | neg u =>
    exact ⟨.minus, yieldUnaryExpr u, rfl, rfl⟩

theorem yieldMulExpr_nonempty (m : MulExpr) :
    ∃ t rest, yieldMulExpr m = t :: rest ∧ isArithStart t = true := by
  cases m with
  | base u => exact yieldUnaryExpr_nonempty u
  | mul u mr =>
    rcases yieldUnaryExpr_nonempty u with ⟨t, rest, h, ht⟩
    exact ⟨t, rest ++ (.star :: yieldMulExpr mr), by simp [yieldMulExpr, h], ht⟩

theorem yieldAddExpr_nonempty (a : AddExpr) :
    ∃ t rest, yieldAddExpr a = t :: rest ∧ isArithStart t = true := by
  cases a with
  | base m => exact yieldMulExpr_nonempty m
  | bin m op ar =>
    rcases yieldMulExpr_nonempty m with ⟨t, rest, h, ht⟩
    exact ⟨t, rest ++ (op.toTok :: yieldAddExpr ar), by simp [yieldAddExpr, h], ht⟩

theorem yieldRecordLit_nonempty (r : RecordLit) :
    ∃ rest, yieldRecordLit r = .lbrace :: rest := by
  cases r with
  | mk fl => exact ⟨yieldFieldList fl ++ [.rbrace], rfl⟩

theorem yieldExpr_nonempty (e : Expr) :
    ∃ t rest, yieldExpr e = t :: rest ∧ isExprStart t = true := by
  cases e with
  | arith a =>
    rcases yieldAddExpr_nonempty a with ⟨t, rest, h, ht⟩
    refine ⟨t, rest, h, ?_⟩
    cases t <;> simp [isArithStart, isAtomStart] at ht <;> rfl
  | recLit r =>
    rcases yieldRecordLit_nonempty r with ⟨rest, h⟩
    exact ⟨.lbrace, rest, h, rfl⟩

theorem yieldCtrl_nonempty (c : CtrlStmt) :
    ∃ t rest, yieldCtrl c = t :: rest ∧ isCtrlStart t = true := by
  cases c with
  | ifStmt ci =>
    cases ci with
    | mk cond thenBlk tail =>
      exact ⟨.kwIf, yieldAddExpr cond ++ yieldBlock thenBlk ++ yieldElseTail tail, rfl, rfl⟩
  | forStmt cf =>
    cases cf with
    | mk var bound guard body =>
      cases guard with
      | none =>
        exact ⟨.kwFor, .ident var :: .kwIn :: yieldAddExpr bound ++ yieldBlock body, rfl, rfl⟩
      | some g =>
        exact ⟨.kwFor, .ident var :: .kwIn :: yieldAddExpr bound ++
          (.kwWhere :: yieldAddExpr g ++ yieldBlock body), rfl, rfl⟩

theorem yieldNonEmpty_nonempty (ne : NonEmptyBody) :
    ∃ t rest, yieldNonEmpty ne = t :: rest ∧ isNonEmptyStart t = true := by
  cases ne with
  | ctrlLast c =>
    rcases yieldCtrl_nonempty c with ⟨t, rest, h, ht⟩
    refine ⟨t, rest, h, ?_⟩
    cases t <;> simp [isCtrlStart] at ht <;> rfl
  | ctrlSeq c nr =>
    rcases yieldCtrl_nonempty c with ⟨t, rest, h, ht⟩
    refine ⟨t, rest ++ yieldNonEmpty nr, by simp [yieldNonEmpty, h], ?_⟩
    cases t <;> simp [isCtrlStart] at ht <;> rfl
  | bindSeq x e rest =>
    exact ⟨.ident x, .eq :: yieldExpr e ++ (.semi :: yieldBlockBody rest), rfl, rfl⟩
  | dotSeq f e rest =>
    exact ⟨.dot, .ident f :: .eq :: yieldExpr e ++ (.semi :: yieldBlockBody rest), rfl, rfl⟩
  | retSeq e rest =>
    exact ⟨.kwReturn, yieldExpr e ++ (.semi :: yieldBlockBody rest), rfl, rfl⟩
  | brkSeq rest =>
    exact ⟨.kwBreak, .semi :: yieldBlockBody rest, rfl, rfl⟩
  | exprSemi e rest =>
    rcases yieldExpr_nonempty e with ⟨t, r, h, ht⟩
    refine ⟨t, r ++ (.semi :: yieldBlockBody rest), by simp [yieldNonEmpty, h], ?_⟩
    cases t <;> simp [isExprStart, isArithStart, isAtomStart] at ht <;> rfl
  | exprTail e =>
    rcases yieldExpr_nonempty e with ⟨t, r, h, ht⟩
    refine ⟨t, r, h, ?_⟩
    cases t <;> simp [isExprStart, isArithStart, isAtomStart] at ht <;> rfl

theorem yieldNonEmpty_head_ne_semi (ne : NonEmptyBody) (rest : List Tok) :
    yieldNonEmpty ne ≠ .semi :: rest := by
  rcases yieldNonEmpty_nonempty ne with ⟨t, r, h, ht⟩
  intro heq
  rw [h] at heq
  cases heq
  exact Bool.noConfusion ht

theorem yieldNonEmpty_head_ne_rbrace (ne : NonEmptyBody) (rest : List Tok) :
    yieldNonEmpty ne ≠ .rbrace :: rest := by
  rcases yieldNonEmpty_nonempty ne with ⟨t, r, h, ht⟩
  intro heq
  rw [h] at heq
  cases heq
  exact Bool.noConfusion ht

theorem yieldNonEmpty_head_ne_else (ne : NonEmptyBody) (rest : List Tok) :
    yieldNonEmpty ne ≠ .kwElse :: rest := by
  rcases yieldNonEmpty_nonempty ne with ⟨t, r, h, ht⟩
  intro heq
  rw [h] at heq
  cases heq
  exact Bool.noConfusion ht

theorem yieldBlockBody_head_ne_semi (body : BlockBody) (rest : List Tok) :
    yieldBlockBody body ≠ .semi :: rest := by
  cases body with
  | empty => intro h; cases h
  | nonEmpty ne => exact yieldNonEmpty_head_ne_semi ne rest

theorem yieldExpr_head_ne_semi (e : Expr) (rest : List Tok) :
    yieldExpr e ≠ .semi :: rest := by
  rcases yieldExpr_nonempty e with ⟨t, r, h, ht⟩
  intro heq
  rw [h] at heq
  cases heq
  exact Bool.noConfusion ht

theorem yieldExpr_head_ne_rbrace (e : Expr) (rest : List Tok) :
    yieldExpr e ≠ .rbrace :: rest := by
  rcases yieldExpr_nonempty e with ⟨t, r, h, ht⟩
  intro heq
  rw [h] at heq
  cases heq
  exact Bool.noConfusion ht

theorem yieldExpr_head_ne_if (e : Expr) (rest : List Tok) :
    yieldExpr e ≠ .kwIf :: rest := by
  rcases yieldExpr_nonempty e with ⟨t, r, h, ht⟩
  intro heq
  rw [h] at heq
  cases heq
  exact Bool.noConfusion ht

theorem yieldExpr_head_ne_for (e : Expr) (rest : List Tok) :
    yieldExpr e ≠ .kwFor :: rest := by
  rcases yieldExpr_nonempty e with ⟨t, r, h, ht⟩
  intro heq
  rw [h] at heq
  cases heq
  exact Bool.noConfusion ht

/-- Crucial LL(1) separation: no `Expr` can begin with `ident = ...`. -/
theorem yieldExpr_not_ident_eq (e : Expr) (x : Nat) (rest : List Tok) :
    yieldExpr e ≠ .ident x :: .eq :: rest := by
  cases e with
  | recLit r =>
    rcases yieldRecordLit_nonempty r with ⟨r', h⟩
    intro heq
    rw [yieldExpr, h] at heq
    cases heq
  | arith a =>
    cases a with
    | base m =>
      cases m with
      | base u =>
        cases u with
        | neg u' => intro h; cases h
        | atom at' =>
          cases at' with
          | intLit _ => intro h; cases h
          | var _ => intro h; cases h
          | paren _ => intro h; cases h
      | mul u mr =>
        cases u with
        | neg u' => intro h; cases h
        | atom at' =>
          cases at' with
          | intLit _ => intro h; cases h
          | var _ => intro h; simp [yieldExpr, yieldAddExpr, yieldMulExpr, yieldUnaryExpr, yieldAtomExpr] at h
          | paren _ => intro h; cases h
    | bin m op ar =>
      cases m with
      | base u =>
        cases u with
        | neg u' => intro h; cases h
        | atom at' =>
          cases at' with
          | intLit _ => intro h; cases h
          | var _ =>
            cases op <;> intro h <;>
              simp [yieldExpr, yieldAddExpr, yieldMulExpr, yieldUnaryExpr, yieldAtomExpr, AddOp.toTok] at h
          | paren _ => intro h; cases h
      | mul u mr =>
        cases u with
        | neg u' => intro h; cases h
        | atom at' =>
          cases at' with
          | intLit _ => intro h; cases h
          | var _ => intro h; simp [yieldExpr, yieldAddExpr, yieldMulExpr, yieldUnaryExpr, yieldAtomExpr] at h
          | paren _ => intro h; cases h


/-! ============================================================================
    Part 4: Total Fuel-Indexed Deterministic LL(1) Parser: Soundness,
            Completeness, Global CFG Unambiguity, Parse-Format Round-Trip
            & Fail-Closed `E_SYN_EMPTY_STMT` Rejection on Trailing/Stray `;`
    ============================================================================ -/

/-- Explicit parse error diagnostics. Notice that any stray `;` or forbidden trailing `;`
    after non-bound `if`/`for` deterministically produces `emptySemicolon` (`E_SYN_EMPTY_STMT`). -/
inductive ParseError where
  | emptySemicolon
  | missingSemicolon
  | unexpectedToken (tok : Tok)
  | unexpectedEof
  | outOfFuel
  deriving DecidableEq, Repr

/-- Canonical error code alias for `E_SYN_EMPTY_STMT`. -/
def E_SYN_EMPTY_STMT : ParseError := .emptySemicolon

/-- Deterministic result of an LL(1) parse step. -/
inductive ParseResult (α : Type) where
  | ok (val : α) (rest : List Tok)
  | err (e : ParseError)

mutual

def parseBlock : Nat → List Tok → ParseResult Block
  | 0, _ => .err .outOfFuel
  | fuel + 1, ts =>
      match ts with
      | .lbrace :: rest0 =>
          match parseBlockBody fuel rest0 with
          | .ok body (.rbrace :: rest) => .ok (.mk body) rest
          | .ok _ (t :: _) => .err (.unexpectedToken t)
          | .ok _ [] => .err .unexpectedEof
          | .err e => .err e
      | t :: _ => .err (.unexpectedToken t)
      | [] => .err .unexpectedEof

def parseBlockBody : Nat → List Tok → ParseResult BlockBody
  | 0, _ => .err .outOfFuel
  | fuel + 1, ts =>
      match ts with
      | .rbrace :: rest => .ok .empty (.rbrace :: rest)
      | .semi :: _ => .err .emptySemicolon
      | _ =>
          match parseNonEmpty fuel ts with
          | .ok ne rest => .ok (.nonEmpty ne) rest
          | .err e => .err e

def parseNonEmpty : Nat → List Tok → ParseResult NonEmptyBody
  | 0, _ => .err .outOfFuel
  | fuel + 1, ts =>
      match ts with
      | .semi :: _ => .err .emptySemicolon
      | .rbrace :: _ => .err (.unexpectedToken .rbrace)
      | .kwElse :: _ => .err (.unexpectedToken .kwElse)
      | [] => .err .unexpectedEof
      | .kwIf :: _ =>
          match parseCtrl fuel ts with
          | .ok _ (.semi :: _) => .err .emptySemicolon
          | .ok c (.rbrace :: rest) => .ok (.ctrlLast c) (.rbrace :: rest)
          | .ok c rest =>
              match parseNonEmpty fuel rest with
              | .ok nr rem => .ok (.ctrlSeq c nr) rem
              | .err e => .err e
          | .err e => .err e
      | .kwFor :: _ =>
          match parseCtrl fuel ts with
          | .ok _ (.semi :: _) => .err .emptySemicolon
          | .ok c (.rbrace :: rest) => .ok (.ctrlLast c) (.rbrace :: rest)
          | .ok c rest =>
              match parseNonEmpty fuel rest with
              | .ok nr rem => .ok (.ctrlSeq c nr) rem
              | .err e => .err e
          | .err e => .err e
      | .dot :: .ident f :: .eq :: ts' =>
          match parseExpr fuel ts' with
          | .ok e (.semi :: rest) =>
              match parseBlockBody fuel rest with
              | .ok body rem => .ok (.dotSeq f e body) rem
              | .err err => .err err
          | .ok _ [] => .err .unexpectedEof
          | .ok _ (_ :: _) => .err .missingSemicolon
          | .err err => .err err
      | .dot :: t :: _ => .err (.unexpectedToken t)
      | .dot :: [] => .err .unexpectedEof
      | .kwReturn :: ts' =>
          match parseExpr fuel ts' with
          | .ok e (.semi :: rest) =>
              match parseBlockBody fuel rest with
              | .ok body rem => .ok (.retSeq e body) rem
              | .err err => .err err
          | .ok _ [] => .err .unexpectedEof
          | .ok _ (_ :: _) => .err .missingSemicolon
          | .err err => .err err
      | .kwBreak :: .semi :: ts' =>
          match parseBlockBody fuel ts' with
          | .ok body rem => .ok (.brkSeq body) rem
          | .err err => .err err
      | .kwBreak :: [] => .err .unexpectedEof
      | .kwBreak :: (_ :: _) => .err .missingSemicolon
      | .ident x :: .eq :: ts' =>
          match parseExpr fuel ts' with
          | .ok e (.semi :: rest) =>
              match parseBlockBody fuel rest with
              | .ok body rem => .ok (.bindSeq x e body) rem
              | .err err => .err err
          | .ok _ [] => .err .unexpectedEof
          | .ok _ (_ :: _) => .err .missingSemicolon
          | .err err => .err err
      | _ =>
          match parseExpr fuel ts with
          | .ok e (.semi :: rest) =>
              match parseBlockBody fuel rest with
              | .ok body rem => .ok (.exprSemi e body) rem
              | .err err => .err err
          | .ok e (.rbrace :: rest) => .ok (.exprTail e) (.rbrace :: rest)
          | .ok _ [] => .err .unexpectedEof
          | .ok _ (_ :: _) => .err .missingSemicolon
          | .err err => .err err

def parseCtrl : Nat → List Tok → ParseResult CtrlStmt
  | 0, _ => .err .outOfFuel
  | fuel + 1, ts =>
      match ts with
      | .kwIf :: _ =>
          match parseCtrlIf fuel ts with
          | .ok ci rest => .ok (.ifStmt ci) rest
          | .err e => .err e
      | .kwFor :: _ =>
          match parseCtrlFor fuel ts with
          | .ok cf rest => .ok (.forStmt cf) rest
          | .err e => .err e
      | t :: _ => .err (.unexpectedToken t)
      | [] => .err .unexpectedEof

def parseCtrlIf : Nat → List Tok → ParseResult CtrlIf
  | 0, _ => .err .outOfFuel
  | fuel + 1, ts =>
      match ts with
      | .kwIf :: ts' =>
          match parseAddExpr fuel ts' with
          | .ok cond rest1 =>
              match parseBlock fuel rest1 with
              | .ok thenBlk rest2 =>
                  match parseElseTail fuel rest2 with
                  | .ok tail rest3 => .ok (.mk cond thenBlk tail) rest3
                  | .err e => .err e
              | .err e => .err e
          | .err e => .err e
      | t :: _ => .err (.unexpectedToken t)
      | [] => .err .unexpectedEof

def parseElseTail : Nat → List Tok → ParseResult ElseTail
  | 0, _ => .err .outOfFuel
  | fuel + 1, ts =>
      match ts with
      | .kwElse :: .kwIf :: rest0 =>
          match parseCtrlIf fuel (.kwIf :: rest0) with
          | .ok ci rest => .ok (.elseIf ci) rest
          | .err e => .err e
      | .kwElse :: .lbrace :: rest0 =>
          match parseBlock fuel (.lbrace :: rest0) with
          | .ok blk rest => .ok (.elseBlk blk) rest
          | .err e => .err e
      | .kwElse :: t :: _ => .err (.unexpectedToken t)
      | .kwElse :: [] => .err .unexpectedEof
      | _ => .ok .none ts

def parseCtrlFor : Nat → List Tok → ParseResult CtrlFor
  | 0, _ => .err .outOfFuel
  | fuel + 1, ts =>
      match ts with
      | .kwFor :: .ident v :: .kwIn :: ts' =>
          match parseAddExpr fuel ts' with
          | .ok bound (.kwWhere :: rest1) =>
              match parseAddExpr fuel rest1 with
              | .ok g rest2 =>
                  match parseBlock fuel rest2 with
                  | .ok body rest3 => .ok (.mk v bound (some g) body) rest3
                  | .err e => .err e
              | .err e => .err e
          | .ok bound rest1 =>
              match parseBlock fuel rest1 with
              | .ok body rest2 => .ok (.mk v bound none body) rest2
              | .err e => .err e
          | .err e => .err e
      | t :: _ => .err (.unexpectedToken t)
      | [] => .err .unexpectedEof

def parseRecordLit : Nat → List Tok → ParseResult RecordLit
  | 0, _ => .err .outOfFuel
  | fuel + 1, ts =>
      match ts with
      | .lbrace :: ts' =>
          match parseFieldList fuel ts' with
          | .ok fl (.rbrace :: rest) => .ok (.mk fl) rest
          | .ok _ (t :: _) => .err (.unexpectedToken t)
          | .ok _ [] => .err .unexpectedEof
          | .err e => .err e
      | t :: _ => .err (.unexpectedToken t)
      | [] => .err .unexpectedEof

def parseFieldList : Nat → List Tok → ParseResult FieldList
  | 0, _ => .err .outOfFuel
  | fuel + 1, ts =>
      match ts with
      | .ident f :: .colon :: ts' =>
          match parseExpr fuel ts' with
          | .ok e (.comma :: rest) =>
              match parseFieldList fuel rest with
              | .ok fl rem => .ok (.cons f e fl) rem
              | .err err => .err err
          | .ok e rest => .ok (.single f e) rest
          | .err err => .err err
      | t :: _ => .err (.unexpectedToken t)
      | [] => .err .unexpectedEof

def parseExpr : Nat → List Tok → ParseResult Expr
  | 0, _ => .err .outOfFuel
  | fuel + 1, ts =>
      match ts with
      | .lbrace :: _ =>
          match parseRecordLit fuel ts with
          | .ok r rest => .ok (.recLit r) rest
          | .err e => .err e
      | _ =>
          match parseAddExpr fuel ts with
          | .ok a rest => .ok (.arith a) rest
          | .err e => .err e

def parseAddExpr : Nat → List Tok → ParseResult AddExpr
  | 0, _ => .err .outOfFuel
  | fuel + 1, ts =>
      match parseMulExpr fuel ts with
      | .ok m (.plus :: rest) =>
          match parseAddExpr fuel rest with
          | .ok ar rem => .ok (.bin m .add ar) rem
          | .err e => .err e
      | .ok m (.minus :: rest) =>
          match parseAddExpr fuel rest with
          | .ok ar rem => .ok (.bin m .sub ar) rem
          | .err e => .err e
      | .ok m rest => .ok (.base m) rest
      | .err e => .err e

def parseMulExpr : Nat → List Tok → ParseResult MulExpr
  | 0, _ => .err .outOfFuel
  | fuel + 1, ts =>
      match parseUnaryExpr fuel ts with
      | .ok u (.star :: rest) =>
          match parseMulExpr fuel rest with
          | .ok mr rem => .ok (.mul u mr) rem
          | .err e => .err e
      | .ok u rest => .ok (.base u) rest
      | .err e => .err e

def parseUnaryExpr : Nat → List Tok → ParseResult UnaryExpr
  | 0, _ => .err .outOfFuel
  | fuel + 1, ts =>
      match ts with
      | .minus :: ts' =>
          match parseUnaryExpr fuel ts' with
          | .ok u rest => .ok (.neg u) rest
          | .err e => .err e
      | _ =>
          match parseAtomExpr fuel ts with
          | .ok a rest => .ok (.atom a) rest
          | .err e => .err e

def parseAtomExpr : Nat → List Tok → ParseResult AtomExpr
  | 0, _ => .err .outOfFuel
  | fuel + 1, ts =>
      match ts with
      | .intLit n :: rest => .ok (.intLit n) rest
      | .ident x :: rest => .ok (.var x) rest
      | .lparen :: ts' =>
          match parseExpr fuel ts' with
          | .ok e (.rparen :: rest) => .ok (.paren e) rest
          | .ok _ (t :: _) => .err (.unexpectedToken t)
          | .ok _ [] => .err .unexpectedEof
          | .err e => .err e
      | t :: _ => .err (.unexpectedToken t)
      | [] => .err .unexpectedEof

end

/-- Full-input LL(1) block parser requiring complete consumption of the token stream. -/
def parseBlockFull (fuel : Nat) (ts : List Tok) : ParseResult Block :=
  match parseBlock fuel ts with
  | .ok b [] => .ok b []
  | .ok _ (t :: _) => .err (.unexpectedToken t)
  | .err e => .err e

/-! ### Parser Soundness (`parse* fuel ts = .ok x rem → ts = yield* x ++ rem`) -/

mutual

theorem parseBlock_sound : ∀ fuel ts b rem,
    parseBlock fuel ts = .ok b rem → ts = yieldBlock b ++ rem
  | 0, _, _, _, h => by simp [parseBlock] at h
  | fuel + 1, ts, b, rem, h => by
      simp only [parseBlock] at h
      split at h
      · next rest0 =>
        split at h
        · next body rest hbody =>
            cases h
            have h1 := parseBlockBody_sound fuel rest0 body (.rbrace :: rem) hbody
            simp [yieldBlock, h1]
        · cases h
        · cases h
        · cases h
      · cases h
      · cases h

theorem parseBlockBody_sound : ∀ fuel ts body rem,
    parseBlockBody fuel ts = .ok body rem → ts = yieldBlockBody body ++ rem
  | 0, _, _, _, h => by simp [parseBlockBody] at h
  | fuel + 1, ts, body, rem, h => by
      simp only [parseBlockBody] at h
      split at h
      · cases h; rfl
      · cases h
      · split at h
        · next ne rest hne =>
            cases h
            exact parseNonEmpty_sound fuel ts ne rem hne
        · cases h

theorem parseNonEmpty_sound : ∀ fuel ts ne rem,
    parseNonEmpty fuel ts = .ok ne rem → ts = yieldNonEmpty ne ++ rem
  | 0, _, _, _, h => by simp [parseNonEmpty] at h
  | fuel + 1, ts, ne, rem, h => by
      simp only [parseNonEmpty] at h
      split at h
      · cases h
      · cases h
      · cases h
      · cases h
      · -- kwIf
        split at h
        · cases h
        · next c rest hc =>
            cases h
            have h1 := parseCtrl_sound fuel _ c (.rbrace :: rest) hc
            simp [yieldNonEmpty, h1]
        · next c rest _ _ hc =>
            split at h
            · next nr r hnr =>
                cases h
                have h1 := parseCtrl_sound fuel _ c rest hc
                have h2 := parseNonEmpty_sound fuel rest nr rem hnr
                simp [yieldNonEmpty, h1, h2]
            · cases h
        · cases h
      · -- kwFor
        split at h
        · cases h
        · next c rest hc =>
            cases h
            have h1 := parseCtrl_sound fuel _ c (.rbrace :: rest) hc
            simp [yieldNonEmpty, h1]
        · next c rest _ _ hc =>
            split at h
            · next nr r hnr =>
                cases h
                have h1 := parseCtrl_sound fuel _ c rest hc
                have h2 := parseNonEmpty_sound fuel rest nr rem hnr
                simp [yieldNonEmpty, h1, h2]
            · cases h
        · cases h
      · -- dot ident eq
        next f ts' =>
        split at h
        · next e rest he =>
            split at h
            · next body r hb =>
                cases h
                have h1 := parseExpr_sound fuel ts' e (.semi :: rest) he
                have h2 := parseBlockBody_sound fuel rest body rem hb
                simp [yieldNonEmpty, h1, h2]
            · cases h
        · cases h
        · cases h
        · cases h
      · cases h
      · cases h
      · -- kwReturn
        next ts' =>
        split at h
        · next e rest he =>
            split at h
            · next body r hb =>
                cases h
                have h1 := parseExpr_sound fuel ts' e (.semi :: rest) he
                have h2 := parseBlockBody_sound fuel rest body rem hb
                simp [yieldNonEmpty, h1, h2]
            · cases h
        · cases h
        · cases h
        · cases h
      · -- kwBreak semi
        next ts' =>
        split at h
        · next body r hb =>
            cases h
            have h2 := parseBlockBody_sound fuel ts' body rem hb
            simp [yieldNonEmpty, h2]
        · cases h
      · cases h
      · cases h
      · -- ident eq
        next x ts' =>
        split at h
        · next e rest he =>
            split at h
            · next body r hb =>
                cases h
                have h1 := parseExpr_sound fuel ts' e (.semi :: rest) he
                have h2 := parseBlockBody_sound fuel rest body rem hb
                simp [yieldNonEmpty, h1, h2]
            · cases h
        · cases h
        · cases h
        · cases h
      · -- fallback expr
        split at h
        · next e rest he =>
            split at h
            · next body r hb =>
                cases h
                have h1 := parseExpr_sound fuel ts e (.semi :: rest) he
                have h2 := parseBlockBody_sound fuel rest body rem hb
                simp [yieldNonEmpty, h1, h2]
            · cases h
        · next e rest he =>
            cases h
            exact parseExpr_sound fuel ts e (.rbrace :: rest) he
        · cases h
        · cases h
        · cases h

theorem parseCtrl_sound : ∀ fuel ts c rem,
    parseCtrl fuel ts = .ok c rem → ts = yieldCtrl c ++ rem
  | 0, _, _, _, h => by simp [parseCtrl] at h
  | fuel + 1, ts, c, rem, h => by
      simp only [parseCtrl] at h
      split at h
      · split at h
        · next ci rest hci => cases h; exact parseCtrlIf_sound fuel _ ci rem hci
        · cases h
      · split at h
        · next cf rest hcf => cases h; exact parseCtrlFor_sound fuel _ cf rem hcf
        · cases h
      · cases h
      · cases h

theorem parseCtrlIf_sound : ∀ fuel ts ci rem,
    parseCtrlIf fuel ts = .ok ci rem → ts = yieldCtrlIf ci ++ rem
  | 0, _, _, _, h => by simp [parseCtrlIf] at h
  | fuel + 1, ts, ci, rem, h => by
      simp only [parseCtrlIf] at h
      split at h
      · next ts' =>
        split at h
        · next cond r1 h1 =>
            split at h
            · next blk r2 h2 =>
                split at h
                · next tail r3 h3 =>
                    cases h
                    have e1 := parseAddExpr_sound fuel ts' cond r1 h1
                    have e2 := parseBlock_sound fuel r1 blk r2 h2
                    have e3 := parseElseTail_sound fuel r2 tail rem h3
                    simp [yieldCtrlIf, e1, e2, e3, List.append_assoc]
                · cases h
            · cases h
        · cases h
      · cases h
      · cases h

theorem parseElseTail_sound : ∀ fuel ts tail rem,
    parseElseTail fuel ts = .ok tail rem → ts = yieldElseTail tail ++ rem
  | 0, _, _, _, h => by simp [parseElseTail] at h
  | fuel + 1, ts, tail, rem, h => by
      simp only [parseElseTail] at h
      split at h
      · next rest0 =>
        split at h
        · next ci r hci =>
            cases h
            have e1 := parseCtrlIf_sound fuel (.kwIf :: rest0) ci rem hci
            simp [yieldElseTail, e1]
        · cases h
      · next rest0 =>
        split at h
        · next blk r hblk =>
            cases h
            have e1 := parseBlock_sound fuel (.lbrace :: rest0) blk rem hblk
            simp [yieldElseTail, e1]
        · cases h
      · cases h
      · cases h
      · cases h; rfl

theorem parseCtrlFor_sound : ∀ fuel ts cf rem,
    parseCtrlFor fuel ts = .ok cf rem → ts = yieldCtrlFor cf ++ rem
  | 0, _, _, _, h => by simp [parseCtrlFor] at h
  | fuel + 1, ts, cf, rem, h => by
      simp only [parseCtrlFor] at h
      split at h
      · next v ts' =>
        split at h
        · next bound r1 h1 =>
            split at h
            · next g r2 h2 =>
                split at h
                · next body r3 h3 =>
                    cases h
                    have e1 := parseAddExpr_sound fuel ts' bound (.kwWhere :: r1) h1
                    have e2 := parseAddExpr_sound fuel r1 g r2 h2
                    have e3 := parseBlock_sound fuel r2 body rem h3
                    simp [yieldCtrlFor, e1, e2, e3, List.append_assoc]
                · cases h
            · cases h
        · next bound r1 _ h1 =>
            split at h
            · next body r2 h2 =>
                cases h
                have e1 := parseAddExpr_sound fuel ts' bound r1 h1
                have e2 := parseBlock_sound fuel r1 body rem h2
                simp [yieldCtrlFor, e1, e2, List.append_assoc]
            · cases h
        · cases h
      · cases h
      · cases h

theorem parseRecordLit_sound : ∀ fuel ts r rem,
    parseRecordLit fuel ts = .ok r rem → ts = yieldRecordLit r ++ rem
  | 0, _, _, _, h => by simp [parseRecordLit] at h
  | fuel + 1, ts, r, rem, h => by
      simp only [parseRecordLit] at h
      split at h
      · next ts' =>
        split at h
        · next fl rest hfl =>
            cases h
            have e1 := parseFieldList_sound fuel ts' fl (.rbrace :: rem) hfl
            simp [yieldRecordLit, e1]
        · cases h
        · cases h
        · cases h
      · cases h
      · cases h

theorem parseFieldList_sound : ∀ fuel ts fl rem,
    parseFieldList fuel ts = .ok fl rem → ts = yieldFieldList fl ++ rem
  | 0, _, _, _, h => by simp [parseFieldList] at h
  | fuel + 1, ts, fl, rem, h => by
      simp only [parseFieldList] at h
      split at h
      · next f ts' =>
        split at h
        · next e rest he =>
            split at h
            · next fl' r hfl =>
                cases h
                have e1 := parseExpr_sound fuel ts' e (.comma :: rest) he
                have e2 := parseFieldList_sound fuel rest fl' rem hfl
                simp [yieldFieldList, e1, e2]
            · cases h
        · next e rest _ he =>
            cases h
            have e1 := parseExpr_sound fuel ts' e rem he
            simp [yieldFieldList, e1]
        · cases h
      · cases h
      · cases h

theorem parseExpr_sound : ∀ fuel ts e rem,
    parseExpr fuel ts = .ok e rem → ts = yieldExpr e ++ rem
  | 0, _, _, _, h => by simp [parseExpr] at h
  | fuel + 1, ts, e, rem, h => by
      simp only [parseExpr] at h
      split at h
      · split at h
        · next r rest hr => cases h; exact parseRecordLit_sound fuel _ r rem hr
        · cases h
      · split at h
        · next a rest ha => cases h; exact parseAddExpr_sound fuel ts a rem ha
        · cases h

theorem parseAddExpr_sound : ∀ fuel ts a rem,
    parseAddExpr fuel ts = .ok a rem → ts = yieldAddExpr a ++ rem
  | 0, _, _, _, h => by simp [parseAddExpr] at h
  | fuel + 1, ts, a, rem, h => by
      simp only [parseAddExpr] at h
      split at h
      · next m rest hm =>
          split at h
          · next ar r ha =>
              cases h
              have e1 := parseMulExpr_sound fuel ts m (.plus :: rest) hm
              have e2 := parseAddExpr_sound fuel rest ar rem ha
              simp [yieldAddExpr, AddOp.toTok, e1, e2]
          · cases h
      · next m rest hm =>
          split at h
          · next ar r ha =>
              cases h
              have e1 := parseMulExpr_sound fuel ts m (.minus :: rest) hm
              have e2 := parseAddExpr_sound fuel rest ar rem ha
              simp [yieldAddExpr, AddOp.toTok, e1, e2]
          · cases h
      · next m rest _ _ hm =>
          cases h
          exact parseMulExpr_sound fuel ts m rem hm
      · cases h

theorem parseMulExpr_sound : ∀ fuel ts m rem,
    parseMulExpr fuel ts = .ok m rem → ts = yieldMulExpr m ++ rem
  | 0, _, _, _, h => by simp [parseMulExpr] at h
  | fuel + 1, ts, m, rem, h => by
      simp only [parseMulExpr] at h
      split at h
      · next u rest hu =>
          split at h
          · next mr r hm =>
              cases h
              have e1 := parseUnaryExpr_sound fuel ts u (.star :: rest) hu
              have e2 := parseMulExpr_sound fuel rest mr rem hm
              simp [yieldMulExpr, e1, e2]
          · cases h
      · next u rest _ hu =>
          cases h
          exact parseUnaryExpr_sound fuel ts u rem hu
      · cases h

theorem parseUnaryExpr_sound : ∀ fuel ts u rem,
    parseUnaryExpr fuel ts = .ok u rem → ts = yieldUnaryExpr u ++ rem
  | 0, _, _, _, h => by simp [parseUnaryExpr] at h
  | fuel + 1, ts, u, rem, h => by
      simp only [parseUnaryExpr] at h
      split at h
      · next ts' =>
        split at h
        · next u' rest hu =>
            cases h
            have e1 := parseUnaryExpr_sound fuel ts' u' rem hu
            simp [yieldUnaryExpr, e1]
        · cases h
      · split at h
        · next a rest ha => cases h; exact parseAtomExpr_sound fuel ts a rem ha
        · cases h

theorem parseAtomExpr_sound : ∀ fuel ts a rem,
    parseAtomExpr fuel ts = .ok a rem → ts = yieldAtomExpr a ++ rem
  | 0, _, _, _, h => by simp [parseAtomExpr] at h
  | fuel + 1, ts, a, rem, h => by
      simp only [parseAtomExpr] at h
      split at h
      · cases h; rfl
      · cases h; rfl
      · next ts' =>
        split at h
        · next e rest he =>
            cases h
            have e1 := parseExpr_sound fuel ts' e (.rparen :: rem) he
            simp [yieldAtomExpr, e1]
        · cases h
        · cases h
        · cases h
      · cases h
      · cases h

end

theorem parseBlockFull_sound {fuel ts b} (h : parseBlockFull fuel ts = .ok b []) :
    yieldBlock b = ts := by
  unfold parseBlockFull at h
  cases hp : parseBlock fuel ts with
  | err e => rw [hp] at h; cases h
  | ok b' rest =>
    rw [hp] at h
    cases rest with
    | nil =>
      cases h
      have h1 := parseBlock_sound fuel ts b [] hp
      simpa using h1.symm
    | cons _ _ => cases h

/-! ### Parser Completeness (`size* x ≤ fuel → parse* fuel (yield* x ++ suf) = .ok x suf`) -/

/-- Suffix does not begin with an additive or multiplicative operator. -/
def SafeAddSuf (suf : List Tok) : Prop :=
  (∀ r, suf ≠ .plus :: r) ∧ (∀ r, suf ≠ .minus :: r) ∧ (∀ r, suf ≠ .star :: r)

/-- Suffix does not begin with `*`. -/
def SafeMulSuf (suf : List Tok) : Prop :=
  ∀ r, suf ≠ .star :: r

/-- Suffix does not begin with `else`. -/
def SafeElseSuf (suf : List Tok) : Prop :=
  ∀ r, suf ≠ .kwElse :: r

/-- Suffix is safe for `FieldList` (neither arithmetic operator nor `,`). -/
def SafeFieldSuf (suf : List Tok) : Prop :=
  SafeAddSuf suf ∧ (∀ r, suf ≠ .comma :: r)

theorem safeAddSuf_semi (r : List Tok) : SafeAddSuf (.semi :: r) :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem safeAddSuf_rbrace (r : List Tok) : SafeAddSuf (.rbrace :: r) :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem safeAddSuf_rparen (r : List Tok) : SafeAddSuf (.rparen :: r) :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem safeAddSuf_comma (r : List Tok) : SafeAddSuf (.comma :: r) :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem safeAddSuf_lbrace (r : List Tok) : SafeAddSuf (.lbrace :: r) :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem safeAddSuf_where (r : List Tok) : SafeAddSuf (.kwWhere :: r) :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem safeElseSuf_semi (r : List Tok) : SafeElseSuf (.semi :: r) :=
  fun _ h => by cases h

theorem safeElseSuf_rbrace (r : List Tok) : SafeElseSuf (.rbrace :: r) :=
  fun _ h => by cases h

theorem safeElseSuf_nonEmpty (ne : NonEmptyBody) (suf : List Tok) :
    SafeElseSuf (yieldNonEmpty ne ++ suf) := by
  intro r h
  rcases yieldNonEmpty_nonempty ne with ⟨t, rest, hne, ht⟩
  rw [hne, List.cons_append] at h
  cases h
  exact Bool.noConfusion ht

mutual

theorem parseBlock_complete : ∀ (b : Block) (suf : List Tok) (fuel : Nat),
    sizeBlock b ≤ fuel →
    parseBlock fuel (yieldBlock b ++ suf) = .ok b suf
  | .mk body, suf, 0, h => by simp [sizeBlock] at h
  | .mk body, suf, fuel + 1, h => by
      have hf : sizeBlockBody body ≤ fuel := by simp [sizeBlock] at h; omega
      have h1 := parseBlockBody_complete body suf fuel hf
      simp [yieldBlock, parseBlock, List.append_assoc, h1]

theorem parseBlockBody_complete : ∀ (body : BlockBody) (suf : List Tok) (fuel : Nat),
    sizeBlockBody body ≤ fuel →
    parseBlockBody fuel (yieldBlockBody body ++ (.rbrace :: suf)) = .ok body (.rbrace :: suf)
  | .empty, suf, 0, h => by simp [sizeBlockBody] at h
  | .empty, suf, _ + 1, _ => rfl
  | .nonEmpty ne, suf, 0, h => by simp [sizeBlockBody] at h
  | .nonEmpty ne, suf, fuel + 1, h => by
      have hf : sizeNonEmpty ne ≤ fuel := by simp [sizeBlockBody] at h; omega
      rcases yieldNonEmpty_nonempty ne with ⟨t, rest, hne, ht⟩
      have h1 := parseNonEmpty_complete ne suf fuel hf
      rw [yieldBlockBody, hne, List.cons_append]
      rw [hne, List.cons_append] at h1
      cases t <;> simp [isNonEmptyStart, isExprStart, isArithStart, isAtomStart] at ht <;>
        simp [parseBlockBody, h1]

theorem parseNonEmpty_complete : ∀ (ne : NonEmptyBody) (suf : List Tok) (fuel : Nat),
    sizeNonEmpty ne ≤ fuel →
    parseNonEmpty fuel (yieldNonEmpty ne ++ (.rbrace :: suf)) = .ok ne (.rbrace :: suf)
  | .ctrlLast c, suf, 0, h => by simp [sizeNonEmpty] at h
  | .ctrlLast c, suf, fuel + 1, h => by
      have hfc : sizeCtrl c ≤ fuel := by simp [sizeNonEmpty] at h; omega
      rcases yieldCtrl_nonempty c with ⟨t, rest, hc, ht⟩
      have h1 := parseCtrl_complete c (.rbrace :: suf) fuel hfc (safeElseSuf_rbrace suf)
      rw [yieldNonEmpty, hc, List.cons_append]
      rw [hc, List.cons_append] at h1
      cases t <;> simp [isCtrlStart] at ht <;> simp [parseNonEmpty, h1]
  | .ctrlSeq c nr, suf, 0, h => by simp [sizeNonEmpty] at h
  | .ctrlSeq c nr, suf, fuel + 1, h => by
      have hfc : sizeCtrl c ≤ fuel := by simp [sizeNonEmpty] at h; omega
      have hfn : sizeNonEmpty nr ≤ fuel := by simp [sizeNonEmpty] at h; omega
      rcases yieldCtrl_nonempty c with ⟨t, rest, hc, ht⟩
      rcases yieldNonEmpty_nonempty nr with ⟨tn, rn, hnr, htn⟩
      have h2 := parseNonEmpty_complete nr suf fuel hfn
      have h1 := parseCtrl_complete c (yieldNonEmpty nr ++ (.rbrace :: suf)) fuel hfc
        (safeElseSuf_nonEmpty nr (.rbrace :: suf))
      rw [yieldNonEmpty, List.append_assoc, hc, List.cons_append, hnr, List.cons_append]
      rw [hc, List.cons_append, hnr, List.cons_append] at h1
      rw [hnr, List.cons_append] at h2
      cases t <;> simp [isCtrlStart] at ht <;>
        (cases tn <;> simp [isNonEmptyStart, isExprStart, isArithStart, isAtomStart] at htn <;>
          simp [parseNonEmpty, h1, h2])
  | .bindSeq x e body, suf, 0, h => by simp [sizeNonEmpty] at h
  | .bindSeq x e body, suf, fuel + 1, h => by
      have hfe : sizeExpr e ≤ fuel := by simp [sizeNonEmpty] at h; omega
      have hfb : sizeBlockBody body ≤ fuel := by simp [sizeNonEmpty] at h; omega
      have h1 := parseExpr_complete e (.semi :: (yieldBlockBody body ++ (.rbrace :: suf))) fuel
        hfe (safeAddSuf_semi _)
      have h2 := parseBlockBody_complete body suf fuel hfb
      simp [yieldNonEmpty, parseNonEmpty, List.append_assoc, h1, h2]
  | .dotSeq f e body, suf, 0, h => by simp [sizeNonEmpty] at h
  | .dotSeq f e body, suf, fuel + 1, h => by
      have hfe : sizeExpr e ≤ fuel := by simp [sizeNonEmpty] at h; omega
      have hfb : sizeBlockBody body ≤ fuel := by simp [sizeNonEmpty] at h; omega
      have h1 := parseExpr_complete e (.semi :: (yieldBlockBody body ++ (.rbrace :: suf))) fuel
        hfe (safeAddSuf_semi _)
      have h2 := parseBlockBody_complete body suf fuel hfb
      simp [yieldNonEmpty, parseNonEmpty, List.append_assoc, h1, h2]
  | .retSeq e body, suf, 0, h => by simp [sizeNonEmpty] at h
  | .retSeq e body, suf, fuel + 1, h => by
      have hfe : sizeExpr e ≤ fuel := by simp [sizeNonEmpty] at h; omega
      have hfb : sizeBlockBody body ≤ fuel := by simp [sizeNonEmpty] at h; omega
      have h1 := parseExpr_complete e (.semi :: (yieldBlockBody body ++ (.rbrace :: suf))) fuel
        hfe (safeAddSuf_semi _)
      have h2 := parseBlockBody_complete body suf fuel hfb
      simp [yieldNonEmpty, parseNonEmpty, List.append_assoc, h1, h2]
  | .brkSeq body, suf, 0, h => by simp [sizeNonEmpty] at h
  | .brkSeq body, suf, fuel + 1, h => by
      have hfb : sizeBlockBody body ≤ fuel := by simp [sizeNonEmpty] at h; omega
      have h2 := parseBlockBody_complete body suf fuel hfb
      simp [yieldNonEmpty, parseNonEmpty, h2]
  | .exprSemi e body, suf, 0, h => by simp [sizeNonEmpty] at h
  | .exprSemi e body, suf, fuel + 1, h => by
      have hfe : sizeExpr e ≤ fuel := by simp [sizeNonEmpty] at h; omega
      have hfb : sizeBlockBody body ≤ fuel := by simp [sizeNonEmpty] at h; omega
      have h1 := parseExpr_complete e (.semi :: (yieldBlockBody body ++ (.rbrace :: suf))) fuel
        hfe (safeAddSuf_semi _)
      have h2 := parseBlockBody_complete body suf fuel hfb
      rcases yieldExpr_nonempty e with ⟨t, rest, he, ht⟩
      rw [yieldNonEmpty, List.append_assoc, he, List.cons_append]
      rw [he, List.cons_append] at h1
      cases t with
      | ident x =>
        cases rest with
        | nil => simp [List.nil_append] at h1; simp [parseNonEmpty, h1, h2]
        | cons t2 r2 =>
          cases t2 with
          | eq => exact absurd he (yieldExpr_not_ident_eq e x r2)
          | _ => simp [List.cons_append] at h1; simp [parseNonEmpty, h1, h2]
      | _ =>
        simp [isExprStart, isArithStart, isAtomStart] at ht <;>
          simp [parseNonEmpty, h1, h2]
  | .exprTail e, suf, 0, h => by simp [sizeNonEmpty] at h
  | .exprTail e, suf, fuel + 1, h => by
      have hfe : sizeExpr e ≤ fuel := by simp [sizeNonEmpty] at h; omega
      have h1 := parseExpr_complete e (.rbrace :: suf) fuel hfe (safeAddSuf_rbrace _)
      rcases yieldExpr_nonempty e with ⟨t, rest, he, ht⟩
      rw [yieldNonEmpty, he, List.cons_append]
      rw [he, List.cons_append] at h1
      cases t with
      | ident x =>
        cases rest with
        | nil => simp [List.nil_append] at h1; simp [parseNonEmpty, h1]
        | cons t2 r2 =>
          cases t2 with
          | eq => exact absurd he (yieldExpr_not_ident_eq e x r2)
          | _ => simp [List.cons_append] at h1; simp [parseNonEmpty, h1]
      | _ =>
        simp [isExprStart, isArithStart, isAtomStart] at ht <;>
          simp [parseNonEmpty, h1]

theorem parseCtrl_complete : ∀ (c : CtrlStmt) (suf : List Tok) (fuel : Nat),
    sizeCtrl c ≤ fuel → SafeElseSuf suf →
    parseCtrl fuel (yieldCtrl c ++ suf) = .ok c suf
  | .ifStmt ci, suf, 0, h, _ => by simp [sizeCtrl] at h
  | .ifStmt ci, suf, fuel + 1, h, hsuf => by
      have hf : sizeCtrlIf ci ≤ fuel := by simp [sizeCtrl] at h; omega
      have h1 := parseCtrlIf_complete ci suf fuel hf hsuf
      cases ci with
      | mk cond thenBlk tail =>
        simp [yieldCtrl, yieldCtrlIf, parseCtrl] at h1 ⊢
        rw [h1]
  | .forStmt cf, suf, 0, h, _ => by simp [sizeCtrl] at h
  | .forStmt cf, suf, fuel + 1, h, _ => by
      have hf : sizeCtrlFor cf ≤ fuel := by simp [sizeCtrl] at h; omega
      have h1 := parseCtrlFor_complete cf suf fuel hf
      cases cf with
      | mk var bound guard body =>
        cases guard <;>
          (simp [yieldCtrl, yieldCtrlFor, parseCtrl] at h1 ⊢; rw [h1])

theorem parseCtrlIf_complete : ∀ (ci : CtrlIf) (suf : List Tok) (fuel : Nat),
    sizeCtrlIf ci ≤ fuel → SafeElseSuf suf →
    parseCtrlIf fuel (yieldCtrlIf ci ++ suf) = .ok ci suf
  | .mk cond thenBlk tail, suf, 0, h, _ => by simp [sizeCtrlIf] at h
  | .mk cond thenBlk tail, suf, fuel + 1, h, hsuf => by
      have hf1 : sizeAddExpr cond ≤ fuel := by simp [sizeCtrlIf] at h; omega
      have hf2 : sizeBlock thenBlk ≤ fuel := by simp [sizeCtrlIf] at h; omega
      have hf3 : sizeElseTail tail ≤ fuel := by simp [sizeCtrlIf] at h; omega
      cases thenBlk with
      | mk tbody =>
        have h1 := parseAddExpr_complete cond
          (yieldBlock (.mk tbody) ++ (yieldElseTail tail ++ suf)) fuel hf1
          (by simpa [yieldBlock] using safeAddSuf_lbrace _)
        have h2 := parseBlock_complete (.mk tbody) (yieldElseTail tail ++ suf) fuel hf2
        have h3 := parseElseTail_complete tail suf fuel hf3 hsuf
        simp [yieldCtrlIf, parseCtrlIf, List.append_assoc, h1, h2, h3]

theorem parseElseTail_complete : ∀ (tail : ElseTail) (suf : List Tok) (fuel : Nat),
    sizeElseTail tail ≤ fuel → SafeElseSuf suf →
    parseElseTail fuel (yieldElseTail tail ++ suf) = .ok tail suf
  | .none, suf, 0, h, _ => by simp [sizeElseTail] at h
  | .none, suf, _ + 1, _, hsuf => by
      cases suf with
      | nil => rfl
      | cons t r =>
        cases t with
        | kwElse => exact absurd rfl (hsuf r)
        | _ => rfl
  | .elseBlk blk, suf, 0, h, _ => by simp [sizeElseTail] at h
  | .elseBlk blk, suf, fuel + 1, h, _ => by
      have hf : sizeBlock blk ≤ fuel := by simp [sizeElseTail] at h; omega
      have h1 := parseBlock_complete blk suf fuel hf
      cases blk with
      | mk body =>
        simp [yieldElseTail, yieldBlock, parseElseTail] at h1 ⊢
        rw [h1]
  | .elseIf ci, suf, 0, h, _ => by simp [sizeElseTail] at h
  | .elseIf ci, suf, fuel + 1, h, hsuf => by
      have hf : sizeCtrlIf ci ≤ fuel := by simp [sizeElseTail] at h; omega
      have h1 := parseCtrlIf_complete ci suf fuel hf hsuf
      cases ci with
      | mk cond thenBlk tail =>
        simp [yieldElseTail, yieldCtrlIf, parseElseTail] at h1 ⊢
        rw [h1]

theorem parseCtrlFor_complete : ∀ (cf : CtrlFor) (suf : List Tok) (fuel : Nat),
    sizeCtrlFor cf ≤ fuel →
    parseCtrlFor fuel (yieldCtrlFor cf ++ suf) = .ok cf suf
  | .mk v bound none body, suf, 0, h => by simp [sizeCtrlFor] at h
  | .mk v bound none body, suf, fuel + 1, h => by
      have hf1 : sizeAddExpr bound ≤ fuel := by simp [sizeCtrlFor] at h; omega
      have hf2 : sizeBlock body ≤ fuel := by simp [sizeCtrlFor] at h; omega
      cases body with
      | mk tbody =>
        have h1 := parseAddExpr_complete bound (yieldBlock (.mk tbody) ++ suf) fuel hf1
          (by simpa [yieldBlock] using safeAddSuf_lbrace _)
        have h2 := parseBlock_complete (.mk tbody) suf fuel hf2
        simp [yieldCtrlFor, yieldBlock, parseCtrlFor, List.append_assoc] at h1 h2 ⊢
        simp [h1, h2]
  | .mk v bound (some g) body, suf, 0, h => by simp [sizeCtrlFor] at h
  | .mk v bound (some g) body, suf, fuel + 1, h => by
      have hf1 : sizeAddExpr bound ≤ fuel := by simp [sizeCtrlFor] at h; omega
      have hf2 : sizeAddExpr g ≤ fuel := by simp [sizeCtrlFor] at h; omega
      have hf3 : sizeBlock body ≤ fuel := by simp [sizeCtrlFor] at h; omega
      cases body with
      | mk tbody =>
        have h1 := parseAddExpr_complete bound
          (.kwWhere :: (yieldAddExpr g ++ (yieldBlock (.mk tbody) ++ suf))) fuel hf1
          (safeAddSuf_where _)
        have h2 := parseAddExpr_complete g (yieldBlock (.mk tbody) ++ suf) fuel hf2
          (by simpa [yieldBlock] using safeAddSuf_lbrace _)
        have h3 := parseBlock_complete (.mk tbody) suf fuel hf3
        simp [yieldCtrlFor, parseCtrlFor, List.append_assoc, h1, h2, h3]

theorem parseRecordLit_complete : ∀ (r : RecordLit) (suf : List Tok) (fuel : Nat),
    sizeRecordLit r ≤ fuel →
    parseRecordLit fuel (yieldRecordLit r ++ suf) = .ok r suf
  | .mk fl, suf, 0, h => by simp [sizeRecordLit] at h
  | .mk fl, suf, fuel + 1, h => by
      have hf : sizeFieldList fl ≤ fuel := by simp [sizeRecordLit] at h; omega
      have h1 := parseFieldList_complete fl (.rbrace :: suf) fuel hf
        ⟨safeAddSuf_rbrace suf, (fun _ h => by cases h)⟩
      simp [yieldRecordLit, parseRecordLit, List.append_assoc, h1]

theorem parseFieldList_complete : ∀ (fl : FieldList) (suf : List Tok) (fuel : Nat),
    sizeFieldList fl ≤ fuel → SafeFieldSuf suf →
    parseFieldList fuel (yieldFieldList fl ++ suf) = .ok fl suf
  | .single f e, suf, 0, h, _ => by simp [sizeFieldList] at h
  | .single f e, suf, fuel + 1, h, hsuf => by
      have hf : sizeExpr e ≤ fuel := by simp [sizeFieldList] at h; omega
      have h1 := parseExpr_complete e suf fuel hf hsuf.1
      simp only [yieldFieldList, List.cons_append, parseFieldList, h1]
      cases suf with
      | nil => rfl
      | cons t r =>
        cases t with
        | comma => exact absurd rfl (hsuf.2 r)
        | _ => rfl
  | .cons f e rest, suf, 0, h, _ => by simp [sizeFieldList] at h
  | .cons f e rest, suf, fuel + 1, h, hsuf => by
      have hf1 : sizeExpr e ≤ fuel := by simp [sizeFieldList] at h; omega
      have hf2 : sizeFieldList rest ≤ fuel := by simp [sizeFieldList] at h; omega
      have h1 := parseExpr_complete e (.comma :: (yieldFieldList rest ++ suf)) fuel hf1
        (safeAddSuf_comma _)
      have h2 := parseFieldList_complete rest suf fuel hf2 hsuf
      simp [yieldFieldList, parseFieldList, List.append_assoc, h1, h2]

theorem parseExpr_complete : ∀ (e : Expr) (suf : List Tok) (fuel : Nat),
    sizeExpr e ≤ fuel → SafeAddSuf suf →
    parseExpr fuel (yieldExpr e ++ suf) = .ok e suf
  | .arith a, suf, 0, h, _ => by simp [sizeExpr] at h
  | .arith a, suf, fuel + 1, h, hsuf => by
      have hf : sizeAddExpr a ≤ fuel := by simp [sizeExpr] at h; omega
      have h1 := parseAddExpr_complete a suf fuel hf hsuf
      rcases yieldAddExpr_nonempty a with ⟨t, rest, ha, ht⟩
      rw [yieldExpr, ha, List.cons_append]
      rw [ha, List.cons_append] at h1
      cases t <;> simp [isArithStart, isAtomStart] at ht <;> simp [parseExpr, h1]
  | .recLit r, suf, 0, h, _ => by simp [sizeExpr] at h
  | .recLit r, suf, fuel + 1, h, _ => by
      have hf : sizeRecordLit r ≤ fuel := by simp [sizeExpr] at h; omega
      have h1 := parseRecordLit_complete r suf fuel hf
      rcases yieldRecordLit_nonempty r with ⟨rest, hr⟩
      rw [yieldExpr, hr, List.cons_append]
      rw [hr, List.cons_append] at h1
      simp [parseExpr, h1]

theorem parseAddExpr_complete : ∀ (a : AddExpr) (suf : List Tok) (fuel : Nat),
    sizeAddExpr a ≤ fuel → SafeAddSuf suf →
    parseAddExpr fuel (yieldAddExpr a ++ suf) = .ok a suf
  | .base m, suf, 0, h, _ => by simp [sizeAddExpr] at h
  | .base m, suf, fuel + 1, h, hsuf => by
      have hf : sizeMulExpr m ≤ fuel := by simp [sizeAddExpr] at h; omega
      have h1 := parseMulExpr_complete m suf fuel hf hsuf.2.2
      simp only [yieldAddExpr, parseAddExpr, h1]
      cases suf with
      | nil => rfl
      | cons t r =>
        cases t with
        | plus => exact absurd rfl (hsuf.1 r)
        | minus => exact absurd rfl (hsuf.2.1 r)
        | _ => rfl
  | .bin m op ar, suf, 0, h, _ => by simp [sizeAddExpr] at h
  | .bin m op ar, suf, fuel + 1, h, hsuf => by
      have hf1 : sizeMulExpr m ≤ fuel := by simp [sizeAddExpr] at h; omega
      have hf2 : sizeAddExpr ar ≤ fuel := by simp [sizeAddExpr] at h; omega
      cases op with
      | add =>
        have h1 := parseMulExpr_complete m (.plus :: (yieldAddExpr ar ++ suf)) fuel hf1
          (fun _ h => by cases h)
        have h2 := parseAddExpr_complete ar suf fuel hf2 hsuf
        simp [yieldAddExpr, AddOp.toTok, parseAddExpr, List.append_assoc, h1, h2]
      | sub =>
        have h1 := parseMulExpr_complete m (.minus :: (yieldAddExpr ar ++ suf)) fuel hf1
          (fun _ h => by cases h)
        have h2 := parseAddExpr_complete ar suf fuel hf2 hsuf
        simp [yieldAddExpr, AddOp.toTok, parseAddExpr, List.append_assoc, h1, h2]

theorem parseMulExpr_complete : ∀ (m : MulExpr) (suf : List Tok) (fuel : Nat),
    sizeMulExpr m ≤ fuel → SafeMulSuf suf →
    parseMulExpr fuel (yieldMulExpr m ++ suf) = .ok m suf
  | .base u, suf, 0, h, _ => by simp [sizeMulExpr] at h
  | .base u, suf, fuel + 1, h, hsuf => by
      have hf : sizeUnaryExpr u ≤ fuel := by simp [sizeMulExpr] at h; omega
      have h1 := parseUnaryExpr_complete u suf fuel hf
      simp only [yieldMulExpr, parseMulExpr, h1]
      cases suf with
      | nil => rfl
      | cons t r =>
        cases t with
        | star => exact absurd rfl (hsuf r)
        | _ => rfl
  | .mul u mr, suf, 0, h, _ => by simp [sizeMulExpr] at h
  | .mul u mr, suf, fuel + 1, h, hsuf => by
      have hf1 : sizeUnaryExpr u ≤ fuel := by simp [sizeMulExpr] at h; omega
      have hf2 : sizeMulExpr mr ≤ fuel := by simp [sizeMulExpr] at h; omega
      have h1 := parseUnaryExpr_complete u (.star :: (yieldMulExpr mr ++ suf)) fuel hf1
      have h2 := parseMulExpr_complete mr suf fuel hf2 hsuf
      simp [yieldMulExpr, parseMulExpr, List.append_assoc, h1, h2]

theorem parseUnaryExpr_complete : ∀ (u : UnaryExpr) (suf : List Tok) (fuel : Nat),
    sizeUnaryExpr u ≤ fuel →
    parseUnaryExpr fuel (yieldUnaryExpr u ++ suf) = .ok u suf
  | .atom a, suf, 0, h => by simp [sizeUnaryExpr] at h
  | .atom a, suf, fuel + 1, h => by
      have hf : sizeAtomExpr a ≤ fuel := by simp [sizeUnaryExpr] at h; omega
      have h1 := parseAtomExpr_complete a suf fuel hf
      rcases yieldAtomExpr_nonempty a with ⟨t, rest, ha, ht⟩
      rw [yieldUnaryExpr, ha, List.cons_append]
      rw [ha, List.cons_append] at h1
      cases t <;> simp [isAtomStart] at ht <;> simp [parseUnaryExpr, h1]
  | .neg u, suf, 0, h => by simp [sizeUnaryExpr] at h
  | .neg u, suf, fuel + 1, h => by
      have hf : sizeUnaryExpr u ≤ fuel := by simp [sizeUnaryExpr] at h; omega
      have h1 := parseUnaryExpr_complete u suf fuel hf
      simp [yieldUnaryExpr, parseUnaryExpr, h1]

theorem parseAtomExpr_complete : ∀ (a : AtomExpr) (suf : List Tok) (fuel : Nat),
    sizeAtomExpr a ≤ fuel →
    parseAtomExpr fuel (yieldAtomExpr a ++ suf) = .ok a suf
  | .intLit _, _, 0, h => by simp [sizeAtomExpr] at h
  | .intLit _, _, _ + 1, _ => rfl
  | .var _, _, 0, h => by simp [sizeAtomExpr] at h
  | .var _, _, _ + 1, _ => rfl
  | .paren e, suf, 0, h => by simp [sizeAtomExpr] at h
  | .paren e, suf, fuel + 1, h => by
      have hf : sizeExpr e ≤ fuel := by simp [sizeAtomExpr] at h; omega
      have h1 := parseExpr_complete e (.rparen :: suf) fuel hf (safeAddSuf_rparen suf)
      simp [yieldAtomExpr, parseAtomExpr, List.append_assoc, h1]

end

theorem parseBlockFull_complete (b : Block) (fuel : Nat) (h : sizeBlock b ≤ fuel) :
    parseBlockFull fuel (yieldBlock b) = .ok b [] := by
  unfold parseBlockFull
  have h1 : parseBlock fuel (yieldBlock b) = .ok b [] := by
    simpa using parseBlock_complete b [] fuel h
  rw [h1]


/-! ### Global CFG Unambiguity, Parse-Format Round-Trip & `E_SYN_EMPTY_STMT` Rejection -/

/-- Exact Parse-Format Round-Trip Theorem (`parse (format ast) = ok ast`):
    formatting any block under the v0.9.1 no-semicolon rule parses back identically. -/
theorem parse_format_roundtrip (b : Block) (fuel : Nat) (h : sizeBlock b ≤ fuel) :
    parseBlockFull fuel (formatBlock b) = .ok b [] :=
  parseBlockFull_complete b fuel h

/-- Global CFG unambiguity for blocks: identical token yields force identical CSTs. -/
theorem grammar_unambiguous_block {b1 b2 : Block} (h : yieldBlock b1 = yieldBlock b2) :
    b1 = b2 := by
  let fuel := max (sizeBlock b1) (sizeBlock b2)
  have h1 := parseBlockFull_complete b1 fuel (Nat.le_max_left _ _)
  have h2 := parseBlockFull_complete b2 fuel (Nat.le_max_right _ _)
  rw [h] at h1
  rw [h1] at h2
  cases h2
  rfl

/-- Relational CFG derivation uniqueness for blocks. -/
theorem derivesBlock_unique {b1 b2 : Block} {ts : List Tok}
    (h1 : DerivesBlock b1 ts) (h2 : DerivesBlock b2 ts) : b1 = b2 := by
  apply grammar_unambiguous_block
  rw [derivesBlock_sound h1, derivesBlock_sound h2]

/-- No dangling-else ambiguity: any two `if`/`else` blocks with the same yield are identical. -/
theorem ctrlIf_no_dangling_else {ci1 ci2 : CtrlIf}
    (h : yieldBlock (.mk (.nonEmpty (.ctrlLast (.ifStmt ci1)))) =
         yieldBlock (.mk (.nonEmpty (.ctrlLast (.ifStmt ci2))))) :
    ci1 = ci2 := by
  have heq := grammar_unambiguous_block h
  cases heq
  rfl

/-! ### Universal Fail-Closed `E_SYN_EMPTY_STMT` Rejection Theorems -/

/-- Hard error on standalone empty semicolon `{ ; }`. -/
theorem hard_error_standalone_semi (fuel : Nat) (hf : 2 ≤ fuel) :
    parseBlockFull fuel [.lbrace, .semi, .rbrace] = .err E_SYN_EMPTY_STMT := by
  cases fuel with
  | zero => omega
  | succ f1 =>
    cases f1 with
    | zero => omega
    | succ f2 => rfl

/-- Hard error on any block beginning with an empty semicolon `{ ; ... }`. -/
theorem hard_error_leading_semi (rest : List Tok) (fuel : Nat) (hf : 2 ≤ fuel) :
    parseBlockFull fuel (.lbrace :: .semi :: rest) = .err E_SYN_EMPTY_STMT := by
  cases fuel with
  | zero => omega
  | succ f1 =>
    cases f1 with
    | zero => omega
    | succ f2 => rfl

/-- FINAL v0.9.1 RULE: ANY single trailing semicolon `{ <ctrl>; ... }` after a non-bound
    `if` or `for` statement deterministically produces `E_SYN_EMPTY_STMT` (`.emptySemicolon`)! -/
theorem hard_error_trailing_semi_after_ctrl (c : CtrlStmt) (rest : List Tok) (fuel : Nat)
    (hf : sizeCtrl c + 3 ≤ fuel) :
    parseBlock fuel (.lbrace :: (yieldCtrl c ++ (.semi :: rest))) =
      .err E_SYN_EMPTY_STMT := by
  cases fuel with
  | zero => omega
  | succ f1 =>
    cases f1 with
    | zero => omega
    | succ f2 =>
      cases f2 with
      | zero => omega
      | succ f3 =>
        have hfc : sizeCtrl c ≤ f3 := by omega
        rcases yieldCtrl_nonempty c with ⟨t, rc, hc, ht⟩
        have h1 := parseCtrl_complete c (.semi :: rest) f3 hfc (safeElseSuf_semi _)
        rw [hc, List.cons_append] at h1 ⊢
        cases t <;> simp [isCtrlStart] at ht <;>
          simp [parseBlock, parseBlockBody, parseNonEmpty, h1, E_SYN_EMPTY_STMT]

/-- Corollary: Double semicolon `{ <ctrl>;; ... }` after a non-bound `if`/`for` statement
    is unconditionally rejected with `E_SYN_EMPTY_STMT`. -/
theorem hard_error_double_semi_after_ctrl (c : CtrlStmt) (rest : List Tok) (fuel : Nat)
    (hf : sizeCtrl c + 3 ≤ fuel) :
    parseBlock fuel (.lbrace :: (yieldCtrl c ++ (.semi :: .semi :: rest))) =
      .err E_SYN_EMPTY_STMT :=
  hard_error_trailing_semi_after_ctrl c (.semi :: rest) fuel hf

/-- Hard error on double semicolon `{ x = e;; ... }` after a binding statement. -/
theorem hard_error_double_semi_after_bind (x : Nat) (e : Expr) (rest : List Tok)
    (fuel : Nat) (hf : sizeExpr e + 4 ≤ fuel) :
    parseBlock fuel (.lbrace :: .ident x :: .eq :: (yieldExpr e ++ (.semi :: .semi :: rest))) =
      .err .emptySemicolon := by
  cases fuel with
  | zero => omega
  | succ f1 =>
    cases f1 with
    | zero => omega
    | succ f2 =>
      cases f2 with
      | zero => omega
      | succ f3 =>
        cases f3 with
        | zero => omega
        | succ f4 =>
          have hfe : sizeExpr e ≤ f4 + 1 := by omega
          have h1 := parseExpr_complete e (.semi :: .semi :: rest) (f4 + 1) hfe (safeAddSuf_semi _)
          simp [parseBlock, parseBlockBody, parseNonEmpty, h1]

/-- Hard error on double semicolon `{ .f = e;; ... }` after a dot-field statement. -/
theorem hard_error_double_semi_after_dot (f : Nat) (e : Expr) (rest : List Tok)
    (fuel : Nat) (hf : sizeExpr e + 4 ≤ fuel) :
    parseBlock fuel
      (.lbrace :: .dot :: .ident f :: .eq :: (yieldExpr e ++ (.semi :: .semi :: rest))) =
      .err .emptySemicolon := by
  cases fuel with
  | zero => omega
  | succ f1 =>
    cases f1 with
    | zero => omega
    | succ f2 =>
      cases f2 with
      | zero => omega
      | succ f3 =>
        cases f3 with
        | zero => omega
        | succ f4 =>
          have hfe : sizeExpr e ≤ f4 + 1 := by omega
          have h1 := parseExpr_complete e (.semi :: .semi :: rest) (f4 + 1) hfe (safeAddSuf_semi _)
          simp [parseBlock, parseBlockBody, parseNonEmpty, h1]

/-- Hard error on double semicolon `{ return e;; ... }` after a `return` statement. -/
theorem hard_error_double_semi_after_ret (e : Expr) (rest : List Tok)
    (fuel : Nat) (hf : sizeExpr e + 4 ≤ fuel) :
    parseBlock fuel (.lbrace :: .kwReturn :: (yieldExpr e ++ (.semi :: .semi :: rest))) =
      .err .emptySemicolon := by
  cases fuel with
  | zero => omega
  | succ f1 =>
    cases f1 with
    | zero => omega
    | succ f2 =>
      cases f2 with
      | zero => omega
      | succ f3 =>
        cases f3 with
        | zero => omega
        | succ f4 =>
          have hfe : sizeExpr e ≤ f4 + 1 := by omega
          have h1 := parseExpr_complete e (.semi :: .semi :: rest) (f4 + 1) hfe (safeAddSuf_semi _)
          simp [parseBlock, parseBlockBody, parseNonEmpty, h1]

/-- Hard error on double semicolon `{ break;; ... }` after a `break` statement. -/
theorem hard_error_double_semi_after_brk (rest : List Tok) (fuel : Nat) (hf : 4 ≤ fuel) :
    parseBlock fuel (.lbrace :: .kwBreak :: .semi :: .semi :: rest) = .err .emptySemicolon := by
  cases fuel with
  | zero => omega
  | succ f1 =>
    cases f1 with
    | zero => omega
    | succ f2 =>
      cases f2 with
      | zero => omega
      | succ f3 =>
        cases f3 with
        | zero => omega
        | succ f4 => rfl

/-- Hard error on double semicolon `{ e;; ... }` after a non-tail expression statement. -/
theorem hard_error_double_semi_after_expr (e : Expr) (rest : List Tok)
    (fuel : Nat) (hf : sizeExpr e + 4 ≤ fuel) :
    parseBlock fuel (.lbrace :: (yieldExpr e ++ (.semi :: .semi :: rest))) =
      .err .emptySemicolon := by
  cases fuel with
  | zero => omega
  | succ f1 =>
    cases f1 with
    | zero => omega
    | succ f2 =>
      cases f2 with
      | zero => omega
      | succ f3 =>
        cases f3 with
        | zero => omega
        | succ f4 =>
          have hfe : sizeExpr e ≤ f4 + 1 := by omega
          have h1 := parseExpr_complete e (.semi :: .semi :: rest) (f4 + 1) hfe (safeAddSuf_semi _)
          rcases yieldExpr_nonempty e with ⟨t, re, he, ht⟩
          rw [he, List.cons_append] at h1 ⊢
          cases t with
          | ident x =>
            cases re with
            | nil =>
              simp [List.nil_append] at h1
              simp [parseBlock, parseBlockBody, parseNonEmpty, h1]
            | cons t2 r2 =>
              cases t2 with
              | eq => exact absurd he (yieldExpr_not_ident_eq e x r2)
              | _ =>
                simp [List.cons_append] at h1
                simp [parseBlock, parseBlockBody, parseNonEmpty, h1]
          | _ =>
            simp [isExprStart, isArithStart, isAtomStart] at ht <;>
              simp [parseBlock, parseBlockBody, parseNonEmpty, h1]

/-- Hard error on missing semicolon after a binding `{ x = e }`. -/
theorem hard_error_missing_semi_after_bind (x : Nat) (e : Expr) (rest : List Tok)
    (fuel : Nat) (hf : sizeExpr e + 3 ≤ fuel) :
    parseBlock fuel (.lbrace :: .ident x :: .eq :: (yieldExpr e ++ (.rbrace :: rest))) =
      .err .missingSemicolon := by
  cases fuel with
  | zero => omega
  | succ f1 =>
    cases f1 with
    | zero => omega
    | succ f2 =>
      cases f2 with
      | zero => omega
      | succ f3 =>
        have hfe : sizeExpr e ≤ f3 := by omega
        have h1 := parseExpr_complete e (.rbrace :: rest) f3 hfe (safeAddSuf_rbrace rest)
        simp [parseBlock, parseBlockBody, parseNonEmpty, h1]

/-! ============================================================================
    Part 5: Operational Semantics & Record-Block Lint Equivalence
            (`W_REDUNDANT_BLOCK_RETURN`)
    ============================================================================ -/

/-- Runtime values: integers, closed records (ordered field-value pairs), and unit. -/
inductive Val where
  | intVal (n : Int)
  | recVal (fields : List (Nat × Val))
  | unitVal

/-- Lexical variable environment. -/
abbrev Env := List (Nat × Val)

/-- Look up the most recent binding for variable `x`. -/
def envLookup : Env → Nat → Option Val
  | [], _ => none
  | (y, v) :: rest, x => if y == x then some v else envLookup rest x

/-- Bind `x ↦ v` in the lexical environment. -/
def envBind (env : Env) (x : Nat) (v : Val) : Env := (x, v) :: env

/-- Evaluation outcome for expressions and blocks. -/
inductive EvalOutcome where
  | val (v : Val)
  | ret (v : Val)
  | brk
  | err

/-- Evaluation outcome for statement sequences with exposed dot-field accumulator. -/
inductive StmtsOutcome where
  | cont (env : Env) (acc : List (Nat × Val))
  | ret (v : Val)
  | brk
  | err

/-- Evaluation outcome for record literal field lists. -/
inductive FieldsOutcome where
  | ok (fields : List (Nat × Val))
  | err

/-! ### Pure Structural Expression Evaluator & Fuel-Indexed Block/Control Semantics -/

mutual

def evalCanonExpr (env : Env) : CanonExpr → Option Val
  | .intLit n => some (.intVal (Int.ofNat n))
  | .var x => envLookup env x
  | .neg e =>
      match evalCanonExpr env e with
      | some (.intVal n) => some (.intVal (-n))
      | _ => none
  | .add e1 e2 =>
      match evalCanonExpr env e1, evalCanonExpr env e2 with
      | some (.intVal n1), some (.intVal n2) => some (.intVal (n1 + n2))
      | _, _ => none
  | .sub e1 e2 =>
      match evalCanonExpr env e1, evalCanonExpr env e2 with
      | some (.intVal n1), some (.intVal n2) => some (.intVal (n1 - n2))
      | _, _ => none
  | .mul e1 e2 =>
      match evalCanonExpr env e1, evalCanonExpr env e2 with
      | some (.intVal n1), some (.intVal n2) => some (.intVal (n1 * n2))
      | _, _ => none
  | .recLit fields =>
      match evalCanonFields env fields with
      | .ok vs => some (.recVal vs)
      | .err => none

def evalCanonFields (env : Env) : List (Nat × CanonExpr) → FieldsOutcome
  | [] => .ok []
  | (f, e) :: rest =>
      match evalCanonExpr env e with
      | some v =>
          match evalCanonFields env rest with
          | .ok vs => .ok ((f, v) :: vs)
          | .err => .err
      | none => .err

end

mutual

def evalCanonBlock (fuel : Nat) (env : Env) (b : CanonBlock) : EvalOutcome :=
  match fuel, b with
  | 0, _ => .err
  | fuel + 1, .mk stmts tail =>
      match evalCanonStmts fuel env [] stmts with
      | .cont env' acc =>
          match tail, acc with
          | some e, [] =>
              match evalCanonExpr env' e with
              | some v => .val v
              | none => .err
          | some _, _ :: _ => .err
          | none, [] => .val .unitVal
          | none, _ :: _ => .val (.recVal acc)
      | .ret v => .ret v
      | .brk => .brk
      | .err => .err
termination_by (fuel, 0)

def evalCanonStmts (fuel : Nat) (env : Env) (acc : List (Nat × Val))
    (stmts : List CanonStmt) : StmtsOutcome :=
  match stmts with
  | [] => .cont env acc
  | s :: rest =>
      match s with
      | .ifStmt ci =>
          match evalCanonIf fuel env ci with
          | .val _ => evalCanonStmts fuel env acc rest
          | .ret v => .ret v
          | .brk => .brk
          | .err => .err
      | .forStmt cf =>
          match evalCanonFor fuel env cf with
          | .val _ => evalCanonStmts fuel env acc rest
          | .ret v => .ret v
          | .brk => .brk
          | .err => .err
      | .bind x e =>
          match evalCanonExpr env e with
          | some v => evalCanonStmts fuel (envBind env x v) acc rest
          | none => .err
      | .dotField f e =>
          match evalCanonExpr env e with
          | some v => evalCanonStmts fuel (envBind env f v) (acc ++ [(f, v)]) rest
          | none => .err
      | .ret e =>
          match evalCanonExpr env e with
          | some v => .ret v
          | none => .err
      | .brk => .brk
      | .exprStmt e =>
          match evalCanonExpr env e with
          | some _ => evalCanonStmts fuel env acc rest
          | none => .err
termination_by (fuel, stmts.length + 1)

def evalCanonIf (fuel : Nat) (env : Env) (ci : CanonIf) : EvalOutcome :=
  match fuel, ci with
  | 0, _ => .err
  | fuel + 1, .mk cond thenBlk tail =>
      match evalCanonExpr env cond with
      | some (.intVal n) =>
          if n != 0 then evalCanonBlock fuel env thenBlk
          else evalCanonElseTail fuel env tail
      | _ => .err
termination_by (fuel, 0)

def evalCanonElseTail (fuel : Nat) (env : Env) (tail : CanonElseTail) : EvalOutcome :=
  match fuel, tail with
  | 0, _ => .err
  | _ + 1, .none => .val .unitVal
  | fuel + 1, .elseBlk blk => evalCanonBlock fuel env blk
  | fuel + 1, .elseIf ci => evalCanonIf fuel env ci
termination_by (fuel, 0)

def evalCanonFor (fuel : Nat) (env : Env) (cf : CanonFor) : EvalOutcome :=
  match fuel, cf with
  | 0, _ => .err
  | fuel + 1, .mk v bound guard body =>
      match evalCanonExpr env bound with
      | some (.intVal n) =>
          if n < 0 then .val .unitVal
          else evalCanonForIter fuel env v 0 n.toNat guard body
      | _ => .err
termination_by (fuel, 0)

def evalCanonForIter (fuel : Nat) (env : Env) (v i limit : Nat)
    (guard : Option CanonExpr) (body : CanonBlock) : EvalOutcome :=
  match fuel with
  | 0 => .err
  | fuel + 1 =>
      if i < limit then
        let env' := envBind env v (.intVal (Int.ofNat i))
        match guard with
        | none =>
            match evalCanonBlock fuel env' body with
            | .val _ => evalCanonForIter fuel env v (i + 1) limit guard body
            | .brk => .val .unitVal
            | .ret rv => .ret rv
            | .err => .err
        | some g =>
            match evalCanonExpr env' g with
            | some (.intVal gn) =>
                if gn != 0 then
                  match evalCanonBlock fuel env' body with
                  | .val _ => evalCanonForIter fuel env v (i + 1) limit guard body
                  | .brk => .val .unitVal
                  | .ret rv => .ret rv
                  | .err => .err
                else
                  evalCanonForIter fuel env v (i + 1) limit guard body
            | _ => .err
      else .val .unitVal
termination_by (fuel, 0)

end

/-- Direct CST big-step semantics defined via erasure-respecting evaluation. -/
def evalBlock (fuel : Nat) (env : Env) (b : Block) : EvalOutcome :=
  evalCanonBlock fuel env (eraseBlock b)

/-- CST-to-Canonical exact bisimulation. -/
theorem evalBlock_eq_evalCanonBlock (fuel : Nat) (env : Env) (b : Block) :
    evalBlock fuel env b = evalCanonBlock fuel env (eraseBlock b) := rfl

/-- End-to-end parse-format-eval round-trip soundness under the v0.9.1 no-semicolon rule. -/
theorem no_semi_parse_format_eval_sound (b : Block) (fuel evalFuel : Nat) (env : Env)
    (hf : sizeBlock b ≤ fuel) :
    match parseBlockFull fuel (formatBlock b) with
    | .ok b' [] => b' = b ∧ evalBlock evalFuel env b' = evalBlock evalFuel env b
    | _ => False := by
  rw [parse_format_roundtrip b fuel hf]
  exact ⟨rfl, rfl⟩

/-! ### Free-Variable Analysis & Environment-Agreement Theorem -/

mutual

def freeVarsCanonExpr : CanonExpr → List Nat
  | .intLit _ => []
  | .var x => [x]
  | .neg e => freeVarsCanonExpr e
  | .add e1 e2 => freeVarsCanonExpr e1 ++ freeVarsCanonExpr e2
  | .sub e1 e2 => freeVarsCanonExpr e1 ++ freeVarsCanonExpr e2
  | .mul e1 e2 => freeVarsCanonExpr e1 ++ freeVarsCanonExpr e2
  | .recLit fields => freeVarsCanonFields fields

def freeVarsCanonFields : List (Nat × CanonExpr) → List Nat
  | [] => []
  | (_, e) :: rest => freeVarsCanonExpr e ++ freeVarsCanonFields rest

end

/-- Two environments agree on every variable in `xs`. -/
def EnvAgreeOn (xs : List Nat) (env1 env2 : Env) : Prop :=
  ∀ x, x ∈ xs → envLookup env1 x = envLookup env2 x

theorem envAgreeOn_append_left {xs ys : List Nat} {env1 env2 : Env}
    (h : EnvAgreeOn (xs ++ ys) env1 env2) : EnvAgreeOn xs env1 env2 :=
  fun x hx => h x (List.mem_append_left ys hx)

theorem envAgreeOn_append_right {xs ys : List Nat} {env1 env2 : Env}
    (h : EnvAgreeOn (xs ++ ys) env1 env2) : EnvAgreeOn ys env1 env2 :=
  fun x hx => h x (List.mem_append_right xs hx)

theorem envAgreeOn_bind_fresh {xs : List Nat} {env : Env} {f : Nat} {v : Val}
    (hfresh : f ∉ xs) : EnvAgreeOn xs (envBind env f v) env := by
  intro x hx
  have hne : f ≠ x := fun heq => hfresh (heq ▸ hx)
  simp [envBind, envLookup, beq_iff_eq, hne]

mutual

/-- Environment-agreement theorem: evaluating a `CanonExpr` depends solely on the
    bindings of its free variables. -/
theorem evalCanonExpr_env_agree : ∀ (env1 env2 : Env) (e : CanonExpr),
    EnvAgreeOn (freeVarsCanonExpr e) env1 env2 →
    evalCanonExpr env1 e = evalCanonExpr env2 e
  | _, _, .intLit _, _ => rfl
  | env1, env2, .var x, h => h x (List.Mem.head [])
  | env1, env2, .neg e, h => by
      simp [evalCanonExpr, evalCanonExpr_env_agree env1 env2 e h]
  | env1, env2, .add e1 e2, h => by
      have h1 := evalCanonExpr_env_agree env1 env2 e1 (envAgreeOn_append_left h)
      have h2 := evalCanonExpr_env_agree env1 env2 e2 (envAgreeOn_append_right h)
      simp [evalCanonExpr, h1, h2]
  | env1, env2, .sub e1 e2, h => by
      have h1 := evalCanonExpr_env_agree env1 env2 e1 (envAgreeOn_append_left h)
      have h2 := evalCanonExpr_env_agree env1 env2 e2 (envAgreeOn_append_right h)
      simp [evalCanonExpr, h1, h2]
  | env1, env2, .mul e1 e2, h => by
      have h1 := evalCanonExpr_env_agree env1 env2 e1 (envAgreeOn_append_left h)
      have h2 := evalCanonExpr_env_agree env1 env2 e2 (envAgreeOn_append_right h)
      simp [evalCanonExpr, h1, h2]
  | env1, env2, .recLit fields, h => by
      have hf := evalCanonFields_env_agree env1 env2 fields h
      simp [evalCanonExpr, hf]

theorem evalCanonFields_env_agree : ∀ (env1 env2 : Env)
    (fields : List (Nat × CanonExpr)),
    EnvAgreeOn (freeVarsCanonFields fields) env1 env2 →
    evalCanonFields env1 fields = evalCanonFields env2 fields
  | _, _, [], _ => rfl
  | env1, env2, (_, e) :: rest, h => by
      have h1 := evalCanonExpr_env_agree env1 env2 e (envAgreeOn_append_left h)
      have h2 := evalCanonFields_env_agree env1 env2 rest (envAgreeOn_append_right h)
      simp [evalCanonFields, h1, h2]

end

/-! ### Record-Block Four-Form Classifier & Lint Rewrite Equivalence -/

/-- Zed's four-form block classification (`analyze_forms.zed` / `dot_assign/model.zed`). -/
inductive BlockForm where
  | empty
  | bare
  | exposed
  | mixed
  deriving DecidableEq, Repr

/-- Whether a statement list contains at least one `.f = e;` dot-field statement. -/
def hasDotStmt : List CanonStmt → Bool
  | [] => false
  | .dotField _ _ :: _ => true
  | _ :: rest => hasDotStmt rest

/-- Classify a canonical block into one of Zed's four block forms. -/
def classifyBlockForm : CanonBlock → BlockForm
  | .mk stmts none => if hasDotStmt stmts then .exposed else .empty
  | .mk stmts (some _) => if hasDotStmt stmts then .mixed else .bare

/-- No-cross-field-shadowing invariant: for every field `(f, e)` preceding `rest`,
    `f` does not appear free in any expression of `rest`. -/
def NoCrossFieldShadow : List (Nat × CanonExpr) → Prop
  | [] => True
  | (f, _) :: rest => f ∉ freeVarsCanonFields rest ∧ NoCrossFieldShadow rest

/-- Distinct field names invariant (`da_diag_dup_def`). -/
def DistinctFieldNames : List (Nat × CanonExpr) → Prop
  | [] => True
  | (f, _) :: rest => (∀ g e, (g, e) ∈ rest → g ≠ f) ∧ DistinctFieldNames rest

/-- Convert record fields `[(f1, e1), ..., (fk, ek)]` into dot-field statements
    `[.f1 = e1;, ..., .fk = ek;]`. -/
def fieldsToDotStmts : List (Nat × CanonExpr) → List CanonStmt
  | [] => []
  | (f, e) :: rest => .dotField f e :: fieldsToDotStmts rest

/-- Record-block lint soundness precondition for `{ stmts; { f1: e1, ..., fk: ek } }`. -/
def CanLintRecordBlock (stmts : List CanonStmt) (fields : List (Nat × CanonExpr)) : Prop :=
  fields ≠ [] ∧
  hasDotStmt stmts = false ∧
  DistinctFieldNames fields ∧
  NoCrossFieldShadow fields

/-- Record-block lint rewrite: replaces trailing `{ f1: e1, ..., fk: ek }` with
    `.f1 = e1; ...; .fk = ek;` and clears the bare tail. -/
def lintRewriteRecordBlock (stmts : List CanonStmt) (fields : List (Nat × CanonExpr)) :
    CanonBlock :=
  .mk (stmts ++ fieldsToDotStmts fields) none

/-- Helper: `hasDotStmt` distributes over list append. -/
theorem hasDotStmt_append (s1 s2 : List CanonStmt) :
    hasDotStmt (s1 ++ s2) = (hasDotStmt s1 || hasDotStmt s2) := by
  induction s1 with
  | nil => rfl
  | cons s rest ih =>
    cases s <;> simp [hasDotStmt, ih]

/-- Non-empty `fieldsToDotStmts` always has `hasDotStmt = true`. -/
theorem hasDotStmt_fieldsToDotStmts_nonempty {fields : List (Nat × CanonExpr)}
    (hne : fields ≠ []) : hasDotStmt (fieldsToDotStmts fields) = true := by
  cases fields with
  | nil => exact absurd rfl hne
  | cons fe rest =>
    cases fe with
    | mk f e => rfl

/-- The rewritten block is always classified as `BlockForm.exposed` (never `mixed` or `empty`). -/
theorem lint_record_block_form_exposed {stmts : List CanonStmt}
    {fields : List (Nat × CanonExpr)} (h : CanLintRecordBlock stmts fields) :
    classifyBlockForm (lintRewriteRecordBlock stmts fields) = .exposed := by
  simp [lintRewriteRecordBlock, classifyBlockForm, hasDotStmt_append,
    hasDotStmt_fieldsToDotStmts_nonempty h.1]

/-- Exact composition law for `evalCanonStmts` over list append (at identical fuel!). -/
theorem evalCanonStmts_append (fuel : Nat) (env : Env) (acc : List (Nat × Val))
    (s1 s2 : List CanonStmt) :
    evalCanonStmts fuel env acc (s1 ++ s2) =
      match evalCanonStmts fuel env acc s1 with
      | .cont env1 acc1 => evalCanonStmts fuel env1 acc1 s2
      | .ret v => .ret v
      | .brk => .brk
      | .err => .err := by
  induction s1 generalizing env acc with
  | nil => simp [evalCanonStmts]
  | cons s rest ih =>
    cases s with
    | ifStmt ci =>
      simp only [List.cons_append, evalCanonStmts]
      cases evalCanonIf fuel env ci <;> simp [ih]
    | forStmt cf =>
      simp only [List.cons_append, evalCanonStmts]
      cases evalCanonFor fuel env cf <;> simp [ih]
    | bind x e =>
      simp only [List.cons_append, evalCanonStmts]
      cases evalCanonExpr env e <;> simp [ih]
    | dotField f e =>
      simp only [List.cons_append, evalCanonStmts]
      cases evalCanonExpr env e <;> simp [ih]
    | ret e =>
      simp only [List.cons_append, evalCanonStmts]
      cases evalCanonExpr env e <;> rfl
    | brk => simp [evalCanonStmts]
    | exprStmt e =>
      simp only [List.cons_append, evalCanonStmts]
      cases evalCanonExpr env e <;> simp [ih]

/-- Evaluating a dot-free prefix `stmts` starting from `acc = []` preserves `acc = []`. -/
theorem evalCanonStmts_noDot_preserves_empty_acc (fuel : Nat) (env : Env)
    (stmts : List CanonStmt) (env' : Env) (acc' : List (Nat × Val))
    (hnd : hasDotStmt stmts = false)
    (h : evalCanonStmts fuel env [] stmts = .cont env' acc') :
    acc' = [] := by
  induction stmts generalizing env with
  | nil => simp [evalCanonStmts] at h; exact h.2
  | cons s rest ih =>
    cases s with
    | dotField _ _ => simp [hasDotStmt] at hnd
    | ifStmt ci =>
      simp [hasDotStmt] at hnd
      simp only [evalCanonStmts] at h
      cases hci : evalCanonIf fuel env ci with
      | val _ => rw [hci] at h; exact ih env hnd h
      | ret _ => rw [hci] at h; cases h
      | brk => rw [hci] at h; cases h
      | err => rw [hci] at h; cases h
    | forStmt cf =>
      simp [hasDotStmt] at hnd
      simp only [evalCanonStmts] at h
      cases hcf : evalCanonFor fuel env cf with
      | val _ => rw [hcf] at h; exact ih env hnd h
      | ret _ => rw [hcf] at h; cases h
      | brk => rw [hcf] at h; cases h
      | err => rw [hcf] at h; cases h
    | bind x e =>
      simp [hasDotStmt] at hnd
      simp only [evalCanonStmts] at h
      cases he : evalCanonExpr env e with
      | some v => rw [he] at h; exact ih (envBind env x v) hnd h
      | none => rw [he] at h; cases h
    | ret e =>
      simp only [evalCanonStmts] at h
      cases he : evalCanonExpr env e <;> rw [he] at h <;> cases h
    | brk => simp [evalCanonStmts] at h
    | exprStmt e =>
      simp [hasDotStmt] at hnd
      simp only [evalCanonStmts] at h
      cases he : evalCanonExpr env e with
      | some _ => rw [he] at h; exact ih env hnd h
      | none => rw [he] at h; cases h

/-- Exact dot-field evaluation equivalence: under `NoCrossFieldShadow`, evaluating
    `fieldsToDotStmts fields` succeeds with `acc ++ vs` iff `evalCanonFields` succeeds
    with `vs`, and errors iff `evalCanonFields` errors! -/
theorem evalCanonStmts_fieldsToDotStmts_iff_evalCanonFields (fuel : Nat)
    (env : Env) (acc : List (Nat × Val)) (fields : List (Nat × CanonExpr))
    (hshad : NoCrossFieldShadow fields) :
    (∀ vs, evalCanonFields env fields = .ok vs →
      ∃ env', evalCanonStmts fuel env acc (fieldsToDotStmts fields) = .cont env' (acc ++ vs)) ∧
    (evalCanonFields env fields = .err →
      evalCanonStmts fuel env acc (fieldsToDotStmts fields) = .err) := by
  induction fields generalizing env acc with
  | nil =>
    constructor
    · intro vs h; simp [evalCanonFields] at h; subst h
      exact ⟨env, by simp [fieldsToDotStmts, evalCanonStmts]⟩
    · intro h; simp [evalCanonFields] at h
  | cons fe rest ih =>
    rcases fe with ⟨f, e⟩
    constructor
    · intro vs h
      simp only [evalCanonFields] at h
      cases he : evalCanonExpr env e with
      | none => rw [he] at h; cases h
      | some v =>
        rw [he] at h
        cases hr : evalCanonFields env rest with
        | err => rw [hr] at h; cases h
        | ok vs' =>
          rw [hr] at h; cases h
          have hagree : EnvAgreeOn (freeVarsCanonFields rest) (envBind env f v) env :=
            envAgreeOn_bind_fresh hshad.1
          have hr' : evalCanonFields (envBind env f v) rest = .ok vs' := by
            rw [evalCanonFields_env_agree (envBind env f v) env rest hagree]
            exact hr
          rcases (ih (envBind env f v) (acc ++ [(f, v)]) hshad.2).1 vs' hr' with ⟨env', ih1⟩
          refine ⟨env', ?_⟩
          simp [fieldsToDotStmts, evalCanonStmts, he, ih1, List.append_assoc]
    · intro h
      simp only [evalCanonFields] at h
      cases he : evalCanonExpr env e with
      | none => simp [fieldsToDotStmts, evalCanonStmts, he]
      | some v =>
        rw [he] at h
        cases hr : evalCanonFields env rest with
        | ok _ => rw [hr] at h; cases h
        | err =>
          have hagree : EnvAgreeOn (freeVarsCanonFields rest) (envBind env f v) env :=
            envAgreeOn_bind_fresh hshad.1
          have hr' : evalCanonFields (envBind env f v) rest = .err := by
            rw [evalCanonFields_env_agree (envBind env f v) env rest hagree]
            exact hr
          have ih2 := (ih (envBind env f v) (acc ++ [(f, v)]) hshad.2).2 hr'
          simp [fieldsToDotStmts, evalCanonStmts, he, ih2]

/-- Non-empty `fields` implies `evalCanonFields env fields = .ok vs` produces a non-empty `vs`. -/
theorem evalCanonFields_nonempty {env : Env} {fields : List (Nat × CanonExpr)}
    {vs : List (Nat × Val)} (hne : fields ≠ []) (h : evalCanonFields env fields = .ok vs) :
    vs ≠ [] := by
  cases fields with
  | nil => exact absurd rfl hne
  | cons fe rest =>
    rcases fe with ⟨f, e⟩
    simp only [evalCanonFields] at h
    cases he : evalCanonExpr env e with
    | none => rw [he] at h; cases h
    | some v =>
      rw [he] at h
      cases hr : evalCanonFields env rest with
      | err => rw [hr] at h; cases h
      | ok vs' => rw [hr] at h; cases h; intro hc; cases hc

/-- MAIN RECORD-BLOCK LINT EQUIVALENCE THEOREM:
    Under `CanLintRecordBlock stmts fields`, rewriting `{ stmts; { f1: e1, ..., fk: ek } }`
    into `{ stmts; .f1 = e1; ...; .fk = ek; }` preserves big-step operational semantics
    identically for EVERY fuel bound and EVERY lexical environment (including early
    `return`, `break`, and error propagation)! -/
theorem lint_record_block_eval_equiv (fuel : Nat) (env : Env)
    (stmts : List CanonStmt) (fields : List (Nat × CanonExpr))
    (hcan : CanLintRecordBlock stmts fields) :
    evalCanonBlock fuel env (lintRewriteRecordBlock stmts fields) =
      evalCanonBlock fuel env (.mk stmts (some (.recLit fields))) := by
  cases fuel with
  | zero => simp [evalCanonBlock]
  | succ f =>
    simp only [lintRewriteRecordBlock, evalCanonBlock, evalCanonStmts_append]
    cases hs : evalCanonStmts f env [] stmts with
    | ret v => rfl
    | brk => rfl
    | err => rfl
    | cont env' acc' =>
      have hacc : acc' = [] :=
        evalCanonStmts_noDot_preserves_empty_acc f env stmts env' acc' hcan.2.1 hs
      subst hacc
      have hiff := evalCanonStmts_fieldsToDotStmts_iff_evalCanonFields f env' [] fields hcan.2.2.2
      cases hf : evalCanonFields env' fields with
      | err =>
        have herr := hiff.2 hf
        simp [evalCanonExpr, hf, herr]
      | ok vs =>
        rcases hiff.1 vs hf with ⟨env'', hcont⟩
        have hvsne := evalCanonFields_nonempty hcan.1 hf
        cases vs with
        | nil => exact absurd rfl hvsne
        | cons vh vt =>
          simp [evalCanonExpr, hf, hcont]

/-! ### CST-Level Record-Block Lint Rewrite & LL(1) Round-Trip Soundness -/

/-- Convert a CST `FieldList` into a CST `NonEmptyBody` of `.f = e;` dot-field statements. -/
def fieldListToDotNonEmpty : FieldList → NonEmptyBody
  | .single f e => .dotSeq f e .empty
  | .cons f e rest => .dotSeq f e (.nonEmpty (fieldListToDotNonEmpty rest))

/-- Rewrite a trailing record literal in a CST `NonEmptyBody` into dot-field statements. -/
def lintRewriteCstNonEmpty : NonEmptyBody → NonEmptyBody
  | .ctrlLast c => .ctrlLast c
  | .ctrlSeq c rest => .ctrlSeq c (lintRewriteCstNonEmpty rest)
  | .bindSeq x e (.nonEmpty rest) => .bindSeq x e (.nonEmpty (lintRewriteCstNonEmpty rest))
  | .bindSeq x e .empty => .bindSeq x e .empty
  | .dotSeq f e rest => .dotSeq f e rest
  | .retSeq e rest => .retSeq e rest
  | .brkSeq rest => .brkSeq rest
  | .exprSemi e (.nonEmpty rest) => .exprSemi e (.nonEmpty (lintRewriteCstNonEmpty rest))
  | .exprSemi e .empty => .exprSemi e .empty
  | .exprTail (.recLit (.mk fl)) => fieldListToDotNonEmpty fl
  | .exprTail e => .exprTail e

/-- Rewrite a trailing record literal in a CST `Block` into dot-field statements. -/
def lintRewriteCstBlock : Block → Block
  | .mk .empty => .mk .empty
  | .mk (.nonEmpty ne) => .mk (.nonEmpty (lintRewriteCstNonEmpty ne))

/-- Erasure of `fieldListToDotNonEmpty fl` equals `fieldsToDotStmts (eraseFieldList fl)`. -/
theorem eraseNonEmpty_fieldListToDotNonEmpty : ∀ (fl : FieldList),
    eraseNonEmpty (fieldListToDotNonEmpty fl) = .mk (fieldsToDotStmts (eraseFieldList fl)) none
  | .single _ _ => rfl
  | .cons f e rest => by
      have ih := eraseNonEmpty_fieldListToDotNonEmpty rest
      simp [fieldListToDotNonEmpty, eraseNonEmpty, eraseBlockBody, ih,
        eraseFieldList, fieldsToDotStmts]

/-- CST-level record-block lint round-trip theorem: the rewritten CST parses back
    uniquely under the LL(1) parser `parseBlockFull`! -/
theorem lint_record_block_cst_roundtrip (b : Block) (fuel : Nat)
    (hf : sizeBlock (lintRewriteCstBlock b) ≤ fuel) :
    parseBlockFull fuel (yieldBlock (lintRewriteCstBlock b)) =
      .ok (lintRewriteCstBlock b) [] :=
  parseBlockFull_complete (lintRewriteCstBlock b) fuel hf

/-- Exact CST-to-Canonical correspondence for a trailing record literal after a
    non-bound `if`/`for` statement (no trailing `;`):
    `{ <ctrl> { f1: e1, ..., fk: ek } }` rewritten to `{ <ctrl> .f1 = e1; ...; .fk = ek; }`
    erases to `lintRewriteRecordBlock [eraseCtrl c] (eraseFieldList fl)`! -/
theorem eraseBlock_lintRewriteCstBlock_ctrl_rec (c : CtrlStmt) (fl : FieldList) :
    eraseBlock (lintRewriteCstBlock (.mk (.nonEmpty (.ctrlSeq c (.exprTail (.recLit (.mk fl))))))) =
      lintRewriteRecordBlock [eraseCtrl c] (eraseFieldList fl) := by
  simp [lintRewriteCstBlock, lintRewriteCstNonEmpty, eraseBlock, eraseBlockBody, eraseNonEmpty,
    eraseNonEmpty_fieldListToDotNonEmpty, lintRewriteRecordBlock]

/-- UNIFIED MASTER SOUNDNESS THEOREM (Final v0.9.1 Rule + `W_REDUNDANT_BLOCK_RETURN`):
    For any non-bound `if`/`for` control statement `c` and trailing record literal `fl`
    satisfying `DistinctFieldNames` and `NoCrossFieldShadow`:
      1. `{ <ctrl> { fields } }` (NO `;`) parses uniquely under LL(1) (`parse (format ast) = ok ast`).
      2. ANY trailing semicolon `{ <ctrl>; ... }` deterministically produces `E_SYN_EMPTY_STMT`,
         and standalone `{ ; }` produces `E_SYN_EMPTY_STMT`.
      3. Rewriting the trailing record literal to `.f = e;` dot-field statements produces a
         valid LL(1) CST with `BlockForm.exposed` that evaluates identically to the original
         block for every fuel bound and every lexical environment! -/
theorem grammar_no_semi_and_record_lint_master_sound
    (c : CtrlStmt) (fl : FieldList) (fuel : Nat) (env : Env)
    (hdist : DistinctFieldNames (eraseFieldList fl))
    (hshad : NoCrossFieldShadow (eraseFieldList fl))
    (hfOrig : sizeBlock (.mk (.nonEmpty (.ctrlSeq c (.exprTail (.recLit (.mk fl)))))) ≤ fuel)
    (hfRew : sizeBlock (lintRewriteCstBlock
      (.mk (.nonEmpty (.ctrlSeq c (.exprTail (.recLit (.mk fl))))))) ≤ fuel)
    (hfCtrl : sizeCtrl c + 3 ≤ fuel) :
    let orig := Block.mk (.nonEmpty (.ctrlSeq c (.exprTail (.recLit (.mk fl)))))
    let rew := lintRewriteCstBlock orig
    parseBlockFull fuel (yieldBlock orig) = .ok orig [] ∧
    parseBlockFull fuel (yieldBlock rew) = .ok rew [] ∧
    parseBlockFull fuel [.lbrace, .semi, .rbrace] = .err E_SYN_EMPTY_STMT ∧
    parseBlock fuel (.lbrace :: (yieldCtrl c ++ [.semi, .rbrace])) = .err E_SYN_EMPTY_STMT ∧
    classifyBlockForm (eraseBlock rew) = .exposed ∧
    evalBlock fuel env rew = evalBlock fuel env orig := by
  have hne : eraseFieldList fl ≠ [] := by
    cases fl <;> intro h <;> cases h
  have hcan : CanLintRecordBlock [eraseCtrl c] (eraseFieldList fl) :=
    ⟨hne, by cases c <;> rfl, hdist, hshad⟩
  have hge2 : 2 ≤ fuel := by omega
  refine ⟨parseBlockFull_complete _ fuel hfOrig,
          parseBlockFull_complete _ fuel hfRew,
          hard_error_standalone_semi fuel hge2,
          hard_error_trailing_semi_after_ctrl c [.rbrace] fuel hfCtrl,
          ?_, ?_⟩
  · rw [eraseBlock_lintRewriteCstBlock_ctrl_rec]
    exact lint_record_block_form_exposed hcan
  · simp only [evalBlock, eraseBlock_lintRewriteCstBlock_ctrl_rec]
    have heq := lint_record_block_eval_equiv fuel env [eraseCtrl c] (eraseFieldList fl) hcan
    simpa [eraseBlock, eraseBlockBody, eraseNonEmpty, eraseExpr, eraseRecordLit] using heq


/-! ============================================================================
    Part 6: Constructive Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Negative Control 1: Adding an empty-statement production (`;`) to a grammar
    with optional `;` after `if`/`for` destroys unambiguity — two distinct trees
    yield the exact same token stream `{ if 1 { 2 }; }`. -/
inductive BrokenEmptyStmtBody where
  | ctrlWithOptSemi (c : CtrlStmt) (semi : Bool)
  | ctrlThenEmptySemi (c : CtrlStmt) (semi : Bool)

def yieldBrokenEmptyStmt : BrokenEmptyStmtBody → List Tok
  | .ctrlWithOptSemi c false => .lbrace :: yieldCtrl c ++ [.rbrace]
  | .ctrlWithOptSemi c true => .lbrace :: yieldCtrl c ++ [.semi, .rbrace]
  | .ctrlThenEmptySemi c false => .lbrace :: yieldCtrl c ++ [.semi, .rbrace]
  | .ctrlThenEmptySemi c true => .lbrace :: yieldCtrl c ++ [.semi, .semi, .rbrace]

theorem neg_ctrl_empty_stmt_breaks_ll1_unambiguity :
    ¬ (∀ t1 t2 : BrokenEmptyStmtBody,
        yieldBrokenEmptyStmt t1 = yieldBrokenEmptyStmt t2 → t1 = t2) := by
  intro h
  let c : CtrlStmt :=
    .ifStmt (.mk (.base (.base (.atom (.intLit 1))))
      (.mk (.nonEmpty (.exprTail (.arith (.base (.base (.atom (.intLit 2)))))))) .none)
  have heq : yieldBrokenEmptyStmt (.ctrlWithOptSemi c true) =
             yieldBrokenEmptyStmt (.ctrlThenEmptySemi c false) := rfl
  have htrees := h _ _ heq
  cases htrees

/-- Negative Control 2: Allowing optional `;` after bindings makes `{ x = 1 - 2 }`
    ambiguous between `{ x = (1 - 2) }` and `{ x = 1; (-2) }`. -/
inductive BrokenOptSemiBind where
  | singleBind (x : Nat) (e : AddExpr)
  | bindThenExpr (x : Nat) (e1 : AddExpr) (e2 : AddExpr)

def yieldBrokenOptSemiBind : BrokenOptSemiBind → List Tok
  | .singleBind x e => .lbrace :: .ident x :: .eq :: yieldAddExpr e ++ [.rbrace]
  | .bindThenExpr x e1 e2 =>
      .lbrace :: .ident x :: .eq :: yieldAddExpr e1 ++ yieldAddExpr e2 ++ [.rbrace]

theorem neg_ctrl_optional_semi_on_bind_ambiguous :
    ¬ (∀ t1 t2 : BrokenOptSemiBind,
        yieldBrokenOptSemiBind t1 = yieldBrokenOptSemiBind t2 → t1 = t2) := by
  intro h
  let t1 : BrokenOptSemiBind :=
    .singleBind 0 (.bin (.base (.atom (.intLit 1))) .sub (.base (.base (.atom (.intLit 2)))))
  let t2 : BrokenOptSemiBind :=
    .bindThenExpr 0 (.base (.base (.atom (.intLit 1)))) (.base (.base (.neg (.atom (.intLit 2)))))
  have heq : yieldBrokenOptSemiBind t1 = yieldBrokenOptSemiBind t2 := rfl
  have htrees := h t1 t2 heq
  simp [t1, t2] at htrees

/-- Negative Control 3: Allowing optional `;` after plain expressions makes
    `{ 1 - 2 }` ambiguous between single subtraction and two statements `1; (-2)`. -/
inductive BrokenOptSemiExpr where
  | oneExpr (e : AddExpr)
  | twoExprs (e1 e2 : AddExpr)

def yieldBrokenOptSemiExpr : BrokenOptSemiExpr → List Tok
  | .oneExpr e => .lbrace :: yieldAddExpr e ++ [.rbrace]
  | .twoExprs e1 e2 => .lbrace :: yieldAddExpr e1 ++ yieldAddExpr e2 ++ [.rbrace]

theorem neg_ctrl_optional_semi_on_plain_expr_ambiguous :
    ¬ (∀ t1 t2 : BrokenOptSemiExpr,
        yieldBrokenOptSemiExpr t1 = yieldBrokenOptSemiExpr t2 → t1 = t2) := by
  intro h
  let t1 : BrokenOptSemiExpr :=
    .oneExpr (.bin (.base (.atom (.intLit 1))) .sub (.base (.base (.atom (.intLit 2)))))
  let t2 : BrokenOptSemiExpr :=
    .twoExprs (.base (.base (.atom (.intLit 1)))) (.base (.base (.neg (.atom (.intLit 2)))))
  have heq : yieldBrokenOptSemiExpr t1 = yieldBrokenOptSemiExpr t2 := rfl
  have htrees := h t1 t2 heq
  simp [t1, t2] at htrees

/-- Negative Control 4: Allowing infix `-` continuation after a non-bound `if`
    statement makes `{ if 1 { 2 } - 3 }` ambiguous between `(if 1 { 2 }) - 3`
    and `if 1 { 2 }; (-3)`. -/
inductive BrokenIfInfix where
  | ifMinusExpr (c : CtrlStmt) (rhs : AddExpr)
  | ifThenNegExpr (c : CtrlStmt) (rhs : UnaryExpr)

def yieldBrokenIfInfix : BrokenIfInfix → List Tok
  | .ifMinusExpr c rhs => .lbrace :: yieldCtrl c ++ (.minus :: yieldAddExpr rhs) ++ [.rbrace]
  | .ifThenNegExpr c rhs => .lbrace :: yieldCtrl c ++ yieldUnaryExpr (.neg rhs) ++ [.rbrace]

theorem neg_ctrl_nonbound_if_infix_continuation_ambiguous :
    ¬ (∀ t1 t2 : BrokenIfInfix,
        yieldBrokenIfInfix t1 = yieldBrokenIfInfix t2 → t1 = t2) := by
  intro h
  let c : CtrlStmt :=
    .ifStmt (.mk (.base (.base (.atom (.intLit 1))))
      (.mk (.nonEmpty (.exprTail (.arith (.base (.base (.atom (.intLit 2)))))))) .none)
  let t1 : BrokenIfInfix := .ifMinusExpr c (.base (.base (.atom (.intLit 3))))
  let t2 : BrokenIfInfix := .ifThenNegExpr c (.atom (.intLit 3))
  have heq : yieldBrokenIfInfix t1 = yieldBrokenIfInfix t2 := rfl
  have htrees := h t1 t2 heq
  simp [t1, t2] at htrees

/-- Negative Control 5: A naive parser that skips leading `;` tokens silently
    accepts `{ ; }` instead of raising `.err .emptySemicolon`. -/
def naiveSemiSkipParse (fuel : Nat) (ts : List Tok) : ParseResult Block :=
  match ts with
  | .lbrace :: rest => parseBlockFull fuel (.lbrace :: rest.dropWhile (· == .semi))
  | _ => parseBlockFull fuel ts

theorem neg_ctrl_naive_semi_skipper_accepts_empty_semi :
    ¬ (naiveSemiSkipParse 10 [.lbrace, .semi, .rbrace] = .err .emptySemicolon) := by
  intro h
  cases h

/-- Negative Control 6: Dropping `NoCrossFieldShadow` breaks record-block lint
    equivalence on `{ x = 10; { x: 1, y: x } }` (original evaluates `y` to `10`,
    rewritten `.x = 1; .y = x;` evaluates `y` to `1`!). -/
theorem neg_ctrl_record_lint_shadowing_breaks_equiv :
    ¬ (evalCanonBlock 5 [] (lintRewriteRecordBlock [.bind 0 (.intLit 10)] [(0, .intLit 1), (1, .var 0)]) =
       evalCanonBlock 5 [] (.mk [.bind 0 (.intLit 10)] (some (.recLit [(0, .intLit 1), (1, .var 0)])))) := by
  intro h
  simp [lintRewriteRecordBlock, fieldsToDotStmts, evalCanonBlock, evalCanonStmts,
    evalCanonExpr, evalCanonFields, envBind, envLookup] at h

/-- Negative Control 7: Dropping `fields ≠ []` breaks record-block lint equivalence
    on an empty trailing record literal `{ {} }` (`unitVal ≠ recVal []` and form
    degrades from `bare` to `empty`). -/
theorem neg_ctrl_record_lint_empty_record_breaks_equiv :
    ¬ (evalCanonBlock 5 [] (lintRewriteRecordBlock [] []) =
       evalCanonBlock 5 [] (.mk [] (some (.recLit [])))) := by
  intro h
  simp [lintRewriteRecordBlock, fieldsToDotStmts, evalCanonBlock, evalCanonStmts,
    evalCanonExpr, evalCanonFields] at h

/-- Negative Control 8: Dropping `hasDotStmt stmts = false` breaks record-block
    lint equivalence on `{ .a = 1; { b: 2 } }` (original is `mixed` → `.err`,
    whereas the rewritten block evaluates to `.val (.recVal [(0, 1), (1, 2)])`). -/
theorem neg_ctrl_record_lint_prefix_dot_breaks_equiv :
    ¬ (evalCanonBlock 5 [] (lintRewriteRecordBlock [.dotField 0 (.intLit 1)] [(1, .intLit 2)]) =
       evalCanonBlock 5 [] (.mk [.dotField 0 (.intLit 1)] (some (.recLit [(1, .intLit 2)])))) := by
  intro h
  simp [lintRewriteRecordBlock, fieldsToDotStmts, evalCanonBlock, evalCanonStmts,
    evalCanonExpr, envBind] at h

/-! ============================================================================
    Part 7: Kernel-Checked Executable Witnesses & Zero-Trust Axiom Audits
    ============================================================================ -/

/-- Witness 1 (FINAL v0.9.1 RULE): `{ if 1 { 2 } 3 }` parses cleanly under LL(1)
    and round-trips `formatBlock`, while `{ if 1 { 2 }; 3 }` produces `E_SYN_EMPTY_STMT`. -/
theorem witness_if_no_semi_parses_and_semi_rejected :
    let tsNoSemi : List Tok :=
      [.lbrace, .kwIf, .intLit 1, .lbrace, .intLit 2, .rbrace, .intLit 3, .rbrace]
    let tsWithSemi : List Tok :=
      [.lbrace, .kwIf, .intLit 1, .lbrace, .intLit 2, .rbrace, .semi, .intLit 3, .rbrace]
    (match parseBlockFull 25 tsNoSemi with
     | .ok b [] => formatBlock b = tsNoSemi
     | _ => False) ∧
    parseBlockFull 25 tsWithSemi = .err E_SYN_EMPTY_STMT := ⟨rfl, rfl⟩

/-- Witness 2 (FINAL v0.9.1 RULE): `{ for i in 3 where i { i } 42 }` parses cleanly under LL(1)
    and round-trips `formatBlock`, while `{ for i in 3 where i { i }; 42 }` produces `E_SYN_EMPTY_STMT`. -/
theorem witness_for_where_no_semi_parses_and_semi_rejected :
    let tsNoSemi : List Tok :=
      [.lbrace, .kwFor, .ident 0, .kwIn, .intLit 3, .kwWhere, .ident 0,
       .lbrace, .ident 0, .rbrace, .intLit 42, .rbrace]
    let tsWithSemi : List Tok :=
      [.lbrace, .kwFor, .ident 0, .kwIn, .intLit 3, .kwWhere, .ident 0,
       .lbrace, .ident 0, .rbrace, .semi, .intLit 42, .rbrace]
    (match parseBlockFull 30 tsNoSemi with
     | .ok b [] => formatBlock b = tsNoSemi
     | _ => False) ∧
    parseBlockFull 30 tsWithSemi = .err E_SYN_EMPTY_STMT := ⟨rfl, rfl⟩

/-- Witness 3: Hard `E_SYN_EMPTY_STMT` on empty `;`, single `;` and double `;;` after `if`/`for`,
    and double `;;` after bind. -/
theorem witness_hard_error_empty_and_trailing_semi :
    parseBlockFull 20 [.lbrace, .semi, .rbrace] = .err E_SYN_EMPTY_STMT ∧
    parseBlockFull 25 [.lbrace, .kwIf, .intLit 1, .lbrace, .intLit 2, .rbrace,
      .semi, .rbrace] = .err E_SYN_EMPTY_STMT ∧
    parseBlockFull 25 [.lbrace, .kwIf, .intLit 1, .lbrace, .intLit 2, .rbrace,
      .semi, .semi, .rbrace] = .err E_SYN_EMPTY_STMT ∧
    parseBlockFull 25 [.lbrace, .kwFor, .ident 0, .kwIn, .intLit 2, .lbrace, .intLit 1, .rbrace,
      .semi, .rbrace] = .err E_SYN_EMPTY_STMT ∧
    parseBlockFull 25 [.lbrace, .ident 0, .eq, .intLit 1, .semi, .semi, .rbrace] =
      .err E_SYN_EMPTY_STMT :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Witness 4: Record-block lint rewrite `{ if 1 { 2 } { a: 10, b: 20 } }` ->
    `{ if 1 { 2 } .a = 10; .b = 20; }` parses cleanly and evaluates identically. -/
theorem witness_record_block_lint_parse_and_eval_equiv :
    let tsOrig : List Tok :=
      [.lbrace, .kwIf, .intLit 1, .lbrace, .intLit 2, .rbrace,
       .lbrace, .ident 0, .colon, .intLit 10, .comma, .ident 1, .colon, .intLit 20, .rbrace,
       .rbrace]
    let tsRew : List Tok :=
      [.lbrace, .kwIf, .intLit 1, .lbrace, .intLit 2, .rbrace,
       .dot, .ident 0, .eq, .intLit 10, .semi,
       .dot, .ident 1, .eq, .intLit 20, .semi,
       .rbrace]
    match parseBlockFull 35 tsOrig, parseBlockFull 35 tsRew with
    | .ok bOrig [], .ok bRew [] =>
        evalBlock 10 [] bRew = evalBlock 10 [] bOrig ∧
        classifyBlockForm (eraseBlock bOrig) = .bare ∧
        classifyBlockForm (eraseBlock bRew) = .exposed
    | _, _ => False :=
  ⟨by
      simp [evalBlock, eraseBlock, eraseBlockBody, eraseNonEmpty, eraseCtrl, eraseCtrlIf,
        eraseAddExpr, eraseMulExpr, eraseUnaryExpr, eraseAtomExpr, eraseElseTail,
        eraseExpr, eraseRecordLit, eraseFieldList, evalCanonBlock, evalCanonStmts,
        evalCanonIf, evalCanonExpr, evalCanonFields, envBind],
   rfl, rfl⟩

end ZedVerify.GrammarOptionalSemiNoAmbigSound

/-! ### Zero-Trust Axiom Audits (`#guard_msgs`) -/

/-- info: 'ZedVerify.GrammarOptionalSemiNoAmbigSound.grammar_unambiguous_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GrammarOptionalSemiNoAmbigSound.grammar_unambiguous_block

/-- info: 'ZedVerify.GrammarOptionalSemiNoAmbigSound.parse_format_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GrammarOptionalSemiNoAmbigSound.parse_format_roundtrip

/--
info: 'ZedVerify.GrammarOptionalSemiNoAmbigSound.hard_error_standalone_semi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.GrammarOptionalSemiNoAmbigSound.hard_error_standalone_semi

/--
info: 'ZedVerify.GrammarOptionalSemiNoAmbigSound.hard_error_trailing_semi_after_ctrl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.GrammarOptionalSemiNoAmbigSound.hard_error_trailing_semi_after_ctrl

/--
info: 'ZedVerify.GrammarOptionalSemiNoAmbigSound.hard_error_double_semi_after_ctrl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.GrammarOptionalSemiNoAmbigSound.hard_error_double_semi_after_ctrl

/--
info: 'ZedVerify.GrammarOptionalSemiNoAmbigSound.lint_record_block_eval_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.GrammarOptionalSemiNoAmbigSound.lint_record_block_eval_equiv

/--
info: 'ZedVerify.GrammarOptionalSemiNoAmbigSound.grammar_no_semi_and_record_lint_master_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.GrammarOptionalSemiNoAmbigSound.grammar_no_semi_and_record_lint_master_sound

/-- info: 'ZedVerify.GrammarOptionalSemiNoAmbigSound.neg_ctrl_empty_stmt_breaks_ll1_unambiguity' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.GrammarOptionalSemiNoAmbigSound.neg_ctrl_empty_stmt_breaks_ll1_unambiguity

/--
info: 'ZedVerify.GrammarOptionalSemiNoAmbigSound.neg_ctrl_record_lint_shadowing_breaks_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.GrammarOptionalSemiNoAmbigSound.neg_ctrl_record_lint_shadowing_breaks_equiv
