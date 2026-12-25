/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Equivalence of Trailing Anonymous Record Literals `{ f1: e1, ..., fk: ek }`
  in Blocks, `for`, and `loop` Constructs vs Dot-Setting `.f1 = e1; ... .fk = ek;`,
  and Soundness of Empty-Statement `;` Rejection.

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BlockTrailingRecDotAssignSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — Lexical Tokens, Core AST, Four-Form Block Classifier & Loop Constructs
      - `VarId`, `FieldId`, `Token`, `Expr`, `Stmt`, `Block`, `ForSpec`, `LoopSpec`
      - Structural AST omitting any empty-statement node by construction
      - Static four-form block classification (`BlockForm`, `classifyBlock`)

    Part 2 — Deterministic Fuel-Indexed Parser & Soundness of Empty-Statement `;` Rejection
      - `ParseError` (`emptyStatement`, `missingSemicolon`, `unexpectedToken`, ...)
      - Total parsers: `parseExpr`, `parseStmt`, `parseBlockItems`, `parseBlock`, `parseFor`, `parseLoop`
      - Hard rejection of `;` at block start, sole `{ ; }`, double `;;`, mid-block, `for`, and `loop`
      - Parser well-formedness invariant: successful parses never consume an empty statement

    Part 3 — Canonical Sorted Records, Observable Traces & Big-Step Semantics
      - `Val`, `Env`, `Trace`, `EvalOutcome`, `EvalRes`
      - Canonical sorted record algebra (`recInsertSorted`, `recCanon`, `recLookup`, extensionality)
      - Big-step evaluators: `evalExpr`, `evalFieldExprs`, `evalStmt`, `evalStmts`, `evalBlock`,
        `evalFor`, `evalLoop`
      - Environment coincidence (`evalExpr_env_agree`, `evalFieldExprs_env_agree`)
      - Sequential composition (`evalStmts_append`) preserving outcomes, exposed fields, and traces

    Part 4 — Trailing Anonymous Record Literal vs Dot-Assign Equivalence & Round-Trip
      - Side conditions: `fieldsNoDup`, `noFieldCapture`, `blockHasNoDotAssigns`, `fs ≠ []`
      - Desugaring & sugaring transformations for blocks, `for`, and `loop`
      - Lockstep simulation (`evalFieldExprs_eq_evalDotStmts`)
      - Main Theorem 1: `block_trailing_rec_dot_assign_equiv`
      - Main Theorem 2: `for_trailing_rec_dot_assign_equiv`
      - Main Theorem 3: `loop_trailing_rec_dot_assign_equiv`
      - Round-trip preservation, four-form preservation, and pure field reorder equivalence

    Part 5 — Negative Counterexample & Boundary Theorems (Necessity of Every Side Condition)
      - Dropping `noFieldCapture` in blocks, `for`, and `loop`
      - Dropping `fs ≠ []` (`{}` empty record vs empty block `vUnit`)
      - Dropping `blockHasNoDotAssigns` (merging with prior dot-exposed fields / bare-with-exposed)
      - Dropping `fieldsNoDup` (duplicate exposed keys)
      - Dropping purity for field reordering (observable trace divergence)
      - Concrete empty-statement rejection witnesses across blocks, `for`, and `loop`

    Part 6 — Kernel-Checked Executable Witnesses (`rfl` / `decide`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/BlockTrailingRecDotAssignSound.lean
-/

namespace ZedVerify.BlockTrailingRecDotAssignSound

/-! ============================================================================
    Part 1: Lexical Tokens, Core AST, Four-Form Block Classifier & Loop Constructs
    ============================================================================ -/

/-- Variable identifier (canonical interned `Nat` symbol ID). -/
abbrev VarId := Nat

/-- Record / dot-exposed field identifier (canonical interned `Nat` key). -/
abbrev FieldId := Nat

/-- Surface lexical tokens for Zed blocks, `for`, `loop`, record literals, and dot-assigns. -/
inductive Token where
  | lBrace    : Token
  | rBrace    : Token
  | semi      : Token
  | dot       : Token
  | eq        : Token
  | colon     : Token
  | comma     : Token
  | kwFor     : Token
  | kwIn      : Token
  | kwLoop    : Token
  | kwReturn  : Token
  | kwBreak   : Token
  | kwEmit    : Token
  | kwTrap    : Token
  | plus      : Token
  | minus     : Token
  | ident     : VarId → Token
  | intLit    : Int → Token
  | boolLit   : Bool → Token
  deriving DecidableEq, Repr

/-- Core Zed expression AST including anonymous record literals `{ f1: e1, ..., fk: ek }`. -/
inductive Expr where
  | litInt    : Int → Expr
  | litBool   : Bool → Expr
  | var       : VarId → Expr
  | add       : Expr → Expr → Expr
  | sub       : Expr → Expr → Expr
  | ltOp      : Expr → Expr → Expr
  | eqOp      : Expr → Expr → Expr
  | fieldProj : Expr → FieldId → Expr
  | recordLit : List (FieldId × Expr) → Expr
  | emitExpr  : Nat → Expr → Expr
  | trapExpr  : Nat → Expr
  deriving Repr

/- Decidable structural equality for `Expr` and `List (FieldId × Expr)`. -/
mutual
  def beqExpr : Expr → Expr → Bool
    | .litInt a, .litInt b => a == b
    | .litBool a, .litBool b => a == b
    | .var a, .var b => a == b
    | .add a1 a2, .add b1 b2 => beqExpr a1 b1 && beqExpr a2 b2
    | .sub a1 a2, .sub b1 b2 => beqExpr a1 b1 && beqExpr a2 b2
    | .ltOp a1 a2, .ltOp b1 b2 => beqExpr a1 b1 && beqExpr a2 b2
    | .eqOp a1 a2, .eqOp b1 b2 => beqExpr a1 b1 && beqExpr a2 b2
    | .fieldProj e1 f1, .fieldProj e2 f2 => beqExpr e1 e2 && f1 == f2
    | .recordLit fs1, .recordLit fs2 => beqFieldExprs fs1 fs2
    | .emitExpr t1 e1, .emitExpr t2 e2 => t1 == t2 && beqExpr e1 e2
    | .trapExpr c1, .trapExpr c2 => c1 == c2
    | _, _ => false

  def beqFieldExprs : List (FieldId × Expr) → List (FieldId × Expr) → Bool
    | [], [] => true
    | (f1, e1) :: r1, (f2, e2) :: r2 => f1 == f2 && beqExpr e1 e2 && beqFieldExprs r1 r2
    | _, _ => false
end

/-- Core Zed block statement AST.
    By design there is NO empty-statement constructor: `;` alone is never valid syntax. -/
inductive Stmt where
  | localBind  : VarId → Expr → Stmt
  | dotAssign  : FieldId → Expr → Stmt
  | exprStmt   : Expr → Stmt
  | returnStmt : Expr → Stmt
  | breakStmt  : Option Expr → Stmt
  deriving Repr

/-- Core Zed block: a sequence of statements plus an optional trailing bare expression. -/
structure Block where
  stmts : List Stmt
  tail  : Option Expr
  deriving Repr

/-- Core Zed `for x in 0..count { ... }` construct. -/
structure ForSpec where
  iterVar : VarId
  count   : Nat
  body    : Block
  deriving Repr

/-- Core Zed `loop i { ... }` construct with explicit initial exposed fields,
    termination guard expression, fuel bound, and per-iteration step block. -/
structure LoopSpec where
  iterVar    : VarId
  fuel       : Nat
  initFields : List (FieldId × Expr)
  guard      : Expr
  stepBody   : Block
  deriving Repr

/-- Static four-form block classification aligned with `zed/selfhost/check/block_check/dot_assign.zed`. -/
inductive BlockForm where
  | form0Empty           : BlockForm
  | form1BareTail        : BlockForm
  | form2DotExposed      : List FieldId → BlockForm
  | form3Diverges        : BlockForm
  | errBareWithExposed   : BlockForm
  | errDupExposedField   : FieldId → BlockForm
  deriving DecidableEq, Repr

/-- Returns `true` iff a statement list contains a top-level `return` or `break`. -/
def stmtsDiverge : List Stmt → Bool
  | [] => false
  | .returnStmt _ :: _ => true
  | .breakStmt _ :: _ => true
  | _ :: rest => stmtsDiverge rest

/-- Extracts dot-exposed field identifiers declared in a statement list in source order. -/
def exposedFieldsOf : List Stmt → List FieldId
  | [] => []
  | .dotAssign f _ :: rest => f :: exposedFieldsOf rest
  | _ :: rest => exposedFieldsOf rest

/-- Returns `some f` for the first duplicate field key in a list, or `none` if all are unique. -/
def firstDupField : List FieldId → Option FieldId
  | [] => none
  | f :: rest =>
    if rest.contains f then some f else firstDupField rest

/-- Classifies a block according to Zed's four-form block rules. -/
def classifyBlock (b : Block) : BlockForm :=
  if stmtsDiverge b.stmts then
    .form3Diverges
  else
    let exps := exposedFieldsOf b.stmts
    match firstDupField exps with
    | some dup => .errDupExposedField dup
    | none =>
      match exps, b.tail with
      | [], none => .form0Empty
      | [], some _ => .form1BareTail
      | _ :: _, none => .form2DotExposed exps
      | _ :: _, some _ => .errBareWithExposed

/-! ============================================================================
    Part 2: Deterministic Parser & Soundness of Empty-Statement `;` Rejection
    ============================================================================ -/

/-- Parse failure diagnostics for the surface block/`for`/`loop` grammar. -/
inductive ParseError where
  | emptyStatement   : ParseError
  | missingSemicolon : ParseError
  | unexpectedToken  : ParseError
  | unclosedBrace    : ParseError
  | outOfFuel        : ParseError
  deriving DecidableEq, Repr

/-- Parse result returning the parsed AST node and remaining unconsumed token stream. -/
abbrev ParseRes (α : Type) := Except ParseError (α × List Token)

/- Fuel-indexed deterministic recursive-descent parser for expressions, including
   anonymous record literals `{ f1: e1, ..., fk: ek }`. -/
mutual
  def parseExpr : Nat → List Token → ParseRes Expr
    | 0, _ => .error .outOfFuel
    | fuel + 1, ts =>
      match parseAtom fuel ts with
      | .error e => .error e
      | .ok (lhs, rest) => parseExprRest fuel lhs rest

  def parseExprRest : Nat → Expr → List Token → ParseRes Expr
    | 0, _, _ => .error .outOfFuel
    | fuel + 1, lhs, .plus :: rest =>
      match parseAtom fuel rest with
      | .error e => .error e
      | .ok (rhs, rest') => parseExprRest fuel (.add lhs rhs) rest'
    | fuel + 1, lhs, .minus :: rest =>
      match parseAtom fuel rest with
      | .error e => .error e
      | .ok (rhs, rest') => parseExprRest fuel (.sub lhs rhs) rest'
    | fuel + 1, lhs, .dot :: .ident f :: rest =>
      parseExprRest fuel (.fieldProj lhs f) rest
    | _ + 1, lhs, rest => .ok (lhs, rest)

  def parseAtom : Nat → List Token → ParseRes Expr
    | 0, _ => .error .outOfFuel
    | _ + 1, .intLit n :: rest => .ok (.litInt n, rest)
    | _ + 1, .boolLit b :: rest => .ok (.litBool b, rest)
    | _ + 1, .ident v :: rest => .ok (.var v, rest)
    | fuel + 1, .kwEmit :: .intLit tag :: rest =>
      match parseAtom fuel rest with
      | .error e => .error e
      | .ok (arg, rest') => .ok (.emitExpr tag.toNat arg, rest')
    | _ + 1, .kwTrap :: .intLit code :: rest => .ok (.trapExpr code.toNat, rest)
    | fuel + 1, .lBrace :: .rBrace :: rest =>
      let _ := fuel
      .ok (.recordLit [], rest)
    | fuel + 1, .lBrace :: rest =>
      match parseRecordFields fuel rest with
      | .error e => .error e
      | .ok (fs, rest') => .ok (.recordLit fs, rest')
    | _ + 1, _ => .error .unexpectedToken

  def parseRecordFields : Nat → List Token → ParseRes (List (FieldId × Expr))
    | 0, _ => .error .outOfFuel
    | fuel + 1, .ident f :: .colon :: rest =>
      match parseExpr fuel rest with
      | .error e => .error e
      | .ok (e, .comma :: .rBrace :: rest') => .ok ([(f, e)], rest')
      | .ok (e, .comma :: rest') =>
        match parseRecordFields fuel rest' with
        | .error err => .error err
        | .ok (more, rest'') => .ok ((f, e) :: more, rest'')
      | .ok (e, .rBrace :: rest') => .ok ([(f, e)], rest')
      | .ok (_, _) => .error .unexpectedToken
    | _ + 1, _ => .error .unexpectedToken
end

/-- Parses a single statement ending in `;`.
    Critically, a leading `Token.semi` ALWAYS fails closed with `ParseError.emptyStatement`. -/
def parseStmt (fuel : Nat) (ts : List Token) : ParseRes Stmt :=
  match ts with
  | .semi :: _ => .error .emptyStatement
  | .dot :: .ident f :: .eq :: rest =>
    match parseExpr fuel rest with
    | .error e => .error e
    | .ok (rhs, .semi :: rest') => .ok (.dotAssign f rhs, rest')
    | .ok (_, _) => .error .missingSemicolon
  | .ident v :: .eq :: rest =>
    match parseExpr fuel rest with
    | .error e => .error e
    | .ok (rhs, .semi :: rest') => .ok (.localBind v rhs, rest')
    | .ok (_, _) => .error .missingSemicolon
  | .kwReturn :: rest =>
    match parseExpr fuel rest with
    | .error e => .error e
    | .ok (rhs, .semi :: rest') => .ok (.returnStmt rhs, rest')
    | .ok (_, _) => .error .missingSemicolon
  | .kwBreak :: .semi :: rest => .ok (.breakStmt none, rest)
  | .kwBreak :: rest =>
    match parseExpr fuel rest with
    | .error e => .error e
    | .ok (rhs, .semi :: rest') => .ok (.breakStmt (some rhs), rest')
    | .ok (_, _) => .error .missingSemicolon
  | _ =>
    match parseExpr fuel ts with
    | .error e => .error e
    | .ok (e, .semi :: rest') => .ok (.exprStmt e, rest')
    | .ok (_, _) => .error .missingSemicolon

/-- Parses the interior items of a `{ ... }` block until `Token.rBrace`.
    - Rejects any empty `;` statement immediately with `ParseError.emptyStatement`.
    - Supports an optional trailing bare expression (e.g., `{ f1: e1, ..., fk: ek }`)
      immediately before `}`. -/
def parseBlockItems : Nat → List Token → ParseRes (List Stmt × Option Expr)
  | 0, _ => .error .outOfFuel
  | _ + 1, .rBrace :: rest => .ok (([], none), rest)
  | _ + 1, .semi :: _ => .error .emptyStatement
  | _ + 1, [] => .error .unclosedBrace
  | fuel + 1, ts =>
    -- Determine whether the next item is a statement (terminated by `;`) or a trailing expression before `}`.
    match ts with
    | .dot :: .ident _ :: .eq :: _ =>
      match parseStmt fuel ts with
      | .error e => .error e
      | .ok (s, rest') =>
        match parseBlockItems fuel rest' with
        | .error e => .error e
        | .ok ((ss, tail), rest'') => .ok ((s :: ss, tail), rest'')
    | .ident _ :: .eq :: _ =>
      match parseStmt fuel ts with
      | .error e => .error e
      | .ok (s, rest') =>
        match parseBlockItems fuel rest' with
        | .error e => .error e
        | .ok ((ss, tail), rest'') => .ok ((s :: ss, tail), rest'')
    | .kwReturn :: _ =>
      match parseStmt fuel ts with
      | .error e => .error e
      | .ok (s, rest') =>
        match parseBlockItems fuel rest' with
        | .error e => .error e
        | .ok ((ss, tail), rest'') => .ok ((s :: ss, tail), rest'')
    | .kwBreak :: _ =>
      match parseStmt fuel ts with
      | .error e => .error e
      | .ok (s, rest') =>
        match parseBlockItems fuel rest' with
        | .error e => .error e
        | .ok ((ss, tail), rest'') => .ok ((s :: ss, tail), rest'')
    | _ =>
      match parseExpr fuel ts with
      | .error e => .error e
      | .ok (e, .rBrace :: rest') => .ok (([], some e), rest')
      | .ok (e, .semi :: rest') =>
        match parseBlockItems fuel rest' with
        | .error err => .error err
        | .ok ((ss, tail), rest'') => .ok ((.exprStmt e :: ss, tail), rest'')
      | .ok (_, _) => .error .missingSemicolon

/-- Parses a braced block `{ ... }`. -/
def parseBlock (fuel : Nat) (ts : List Token) : ParseRes Block :=
  match ts with
  | .lBrace :: rest =>
    match parseBlockItems fuel rest with
    | .error e => .error e
    | .ok ((stmts, tail), rest') => .ok ({ stmts := stmts, tail := tail }, rest')
  | _ => .error .unexpectedToken

/-- Parses `for x in n { ... }`. -/
def parseFor (fuel : Nat) (ts : List Token) : ParseRes ForSpec :=
  match ts with
  | .kwFor :: .ident x :: .kwIn :: .intLit n :: rest =>
    match parseBlock fuel rest with
    | .error e => .error e
    | .ok (b, rest') => .ok ({ iterVar := x, count := n.toNat, body := b }, rest')
  | _ => .error .unexpectedToken

/-- Parses `loop x { ... }` (given static fuel, initial fields, and guard for execution). -/
def parseLoop (fuel : Nat) (ts : List Token) : ParseRes (VarId × Block) :=
  match ts with
  | .kwLoop :: .ident x :: rest =>
    match parseBlock fuel rest with
    | .error e => .error e
    | .ok (b, rest') => .ok ((x, b), rest')
  | _ => .error .unexpectedToken

/-! ### Empty-Statement `;` Rejection Soundness Theorems -/

/-- `parseStmt` unconditionally rejects a leading `;` with `ParseError.emptyStatement`. -/
theorem parseStmt_rejects_semi (fuel : Nat) (rest : List Token) :
    parseStmt fuel (.semi :: rest) = .error .emptyStatement := by
  rfl

/-- `parseBlockItems` unconditionally rejects a leading `;` (for any positive fuel). -/
theorem parseBlockItems_rejects_leading_semi (fuel : Nat) (rest : List Token) :
    parseBlockItems (fuel + 1) (.semi :: rest) = .error .emptyStatement := by
  rfl

/-- `parseBlock` unconditionally rejects `{ ; ... }` with `ParseError.emptyStatement`. -/
theorem parseBlock_rejects_leading_semi (fuel : Nat) (rest : List Token) :
    parseBlock (fuel + 1) (.lBrace :: .semi :: rest) = .error .emptyStatement := by
  rfl

/-- `parseBlock` rejects a sole empty statement `{ ; }` with `ParseError.emptyStatement`. -/
theorem parseBlock_rejects_sole_semi (fuel : Nat) :
    parseBlock (fuel + 1) [.lBrace, .semi, .rBrace] = .error .emptyStatement := by
  rfl

/-- `parseBlock` rejects double semicolons `{ .f = n;; ... }` after a dot-assign. -/
theorem parseBlock_rejects_double_semi_after_dotAssign
    (fuel : Nat) (f : FieldId) (n : Int) (rest : List Token) :
    parseBlock (fuel + 3) (.lBrace :: .dot :: .ident f :: .eq :: .intLit n :: .semi :: .semi :: rest)
      = .error .emptyStatement := by
  simp [parseBlock, parseBlockItems, parseStmt, parseExpr, parseAtom, parseExprRest]

/-- `parseBlock` rejects double semicolons `{ x = n;; ... }` after a local bind. -/
theorem parseBlock_rejects_double_semi_after_localBind
    (fuel : Nat) (x : VarId) (n : Int) (rest : List Token) :
    parseBlock (fuel + 3) (.lBrace :: .ident x :: .eq :: .intLit n :: .semi :: .semi :: rest)
      = .error .emptyStatement := by
  simp [parseBlock, parseBlockItems, parseStmt, parseExpr, parseAtom, parseExprRest]

/-- `parseFor` rejects `for x in n { ; ... }` with `ParseError.emptyStatement`. -/
theorem parseFor_rejects_leading_semi (fuel : Nat) (x : VarId) (n : Int) (rest : List Token) :
    parseFor (fuel + 1) (.kwFor :: .ident x :: .kwIn :: .intLit n :: .lBrace :: .semi :: rest)
      = .error .emptyStatement := by
  rfl

/-- `parseLoop` rejects `loop x { ; ... }` with `ParseError.emptyStatement`. -/
theorem parseLoop_rejects_leading_semi (fuel : Nat) (x : VarId) (rest : List Token) :
    parseLoop (fuel + 1) (.kwLoop :: .ident x :: .lBrace :: .semi :: rest)
      = .error .emptyStatement := by
  rfl

/-- Soundness of empty-statement rejection: if `parseBlockItems` succeeds on `ts`,
    then `ts` cannot start with `Token.semi`. -/
theorem parseBlockItems_ok_not_leading_semi
    (fuel : Nat) (ts : List Token) (res : (List Stmt × Option Expr) × List Token)
    (h : parseBlockItems fuel ts = .ok res) :
    ∀ rest, ts ≠ .semi :: rest := by
  intro rest hEq
  subst hEq
  cases fuel with
  | zero => simp [parseBlockItems] at h
  | succ f => simp [parseBlockItems] at h

/-- Soundness of empty-statement rejection for `parseStmt`: no successful statement
    parse can begin with `Token.semi`. -/
theorem parseStmt_ok_not_leading_semi
    (fuel : Nat) (ts : List Token) (res : Stmt × List Token)
    (h : parseStmt fuel ts = .ok res) :
    ∀ rest, ts ≠ .semi :: rest := by
  intro rest hEq
  subst hEq
  simp [parseStmt] at h

/-! ============================================================================
    Part 3: Canonical Sorted Records, Observable Traces & Big-Step Semantics
    ============================================================================ -/

/-- Runtime values. -/
inductive Val where
  | vInt  : Int → Val
  | vBool : Bool → Val
  | vUnit : Val
  | vRec  : List (FieldId × Val) → Val
  | vList : List Val → Val
  deriving Repr

/-- Variable environment mapping `VarId` to `Option Val`. -/
abbrev Env := VarId → Option Val

/-- Functional environment update. -/
def envSet (env : Env) (x : VarId) (v : Val) : Env :=
  fun y => if y == x then some v else env y

/-- Observable side-effect trace produced by `emitExpr`. -/
abbrev Trace := List (Nat × Val)

/-- Evaluation outcome of an expression, block, `for`, or `loop`. -/
inductive EvalOutcome where
  | ok   : Val → EvalOutcome
  | ret  : Val → EvalOutcome
  | brk  : Option Val → EvalOutcome
  | trap : Nat → EvalOutcome
  deriving Repr

/-- Full big-step evaluation result: outcome plus observable effect trace. -/
structure EvalRes where
  outcome : EvalOutcome
  trace   : Trace
  deriving Repr

/-! ### Canonical Sorted Record Algebra -/

/-- Inserts `(k, v)` into a key-sorted association list, replacing any existing key `k`. -/
def recInsertSorted (k : FieldId) (v : Val) : List (FieldId × Val) → List (FieldId × Val)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k < k' then (k, v) :: (k', v') :: rest
    else if k == k' then (k, v) :: rest
    else (k', v') :: recInsertSorted k v rest

/-- Canonicalizes an association list of record fields into strictly ascending `FieldId` order
    with last-write-wins semantics on duplicate keys. -/
def recCanon : List (FieldId × Val) → List (FieldId × Val)
  | [] => []
  | (k, v) :: rest =>
    let tailCanon := recCanon rest
    -- Preserve last-write-wins when canonicalizing left-to-right:
    -- fold from left using `recInsertSorted`.
    let _ := tailCanon
    ((k, v) :: rest).foldl (fun acc kv => recInsertSorted kv.1 kv.2 acc) []

/-- Left-to-right fold canonicalizer (exact definition matching `recCanon` for all lists). -/
def recCanonFold (fs : List (FieldId × Val)) : List (FieldId × Val) :=
  fs.foldl (fun acc kv => recInsertSorted kv.1 kv.2 acc) []

theorem recCanon_eq_fold (fs : List (FieldId × Val)) :
    recCanon fs = recCanonFold fs := by
  cases fs with
  | nil => rfl
  | cons kv rest => rfl

/-- Looks up a field key in a record association list. -/
def recLookup (k : FieldId) : List (FieldId × Val) → Option Val
  | [] => none
  | (k', v') :: rest => if k == k' then some v' else recLookup k rest

/-- Strictly ascending key order predicate for canonical records. -/
def isSortedFields : List (FieldId × Val) → Prop
  | [] => True
  | [_] => True
  | (k1, _) :: (k2, v2) :: rest => k1 < k2 ∧ isSortedFields ((k2, v2) :: rest)

theorem recLookup_insertSorted_self (k : FieldId) (v : Val) (xs : List (FieldId × Val)) :
    recLookup k (recInsertSorted k v xs) = some v := by
  induction xs with
  | nil => simp [recInsertSorted, recLookup]
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    unfold recInsertSorted
    split
    · simp [recLookup]
    · split
      · simp [recLookup]
      · rename_i hlt heq
        simp [recLookup, heq, ih]

theorem recLookup_insertSorted_other (k1 k2 : FieldId) (v : Val) (xs : List (FieldId × Val))
    (hne : k1 ≠ k2) :
    recLookup k1 (recInsertSorted k2 v xs) = recLookup k1 xs := by
  induction xs with
  | nil =>
    have hbeq : (k1 == k2) = false := beq_false_of_ne hne
    simp [recInsertSorted, recLookup, hbeq]
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    unfold recInsertSorted
    split
    · have hbeq : (k1 == k2) = false := beq_false_of_ne hne
      simp [recLookup, hbeq]
    · split
      · rename_i _ heq
        have hk2 : k2 = k' := eq_of_beq heq
        subst hk2
        have hbeq : (k1 == k2) = false := beq_false_of_ne hne
        simp [recLookup, hbeq]
      · simp only [recLookup]
        split
        · rfl
        · exact ih

theorem recInsertSorted_comm (k1 k2 : FieldId) (v1 v2 : Val) (xs : List (FieldId × Val))
    (hne : k1 ≠ k2) :
    recInsertSorted k1 v1 (recInsertSorted k2 v2 xs) =
    recInsertSorted k2 v2 (recInsertSorted k1 v1 xs) := by
  induction xs with
  | nil =>
    unfold recInsertSorted
    by_cases h12 : k1 < k2
    · have h21 : ¬ (k2 < k1) := Nat.not_lt.mpr (Nat.le_of_lt h12)
      have heq21 : (k2 == k1) = false := beq_false_of_ne (Ne.symm hne)
      simp [recInsertSorted, h12, h21, heq21]
    · have h21 : k2 < k1 := Nat.lt_of_le_of_ne (Nat.not_lt.mp h12) (Ne.symm hne)
      have heq12 : (k1 == k2) = false := beq_false_of_ne hne
      simp [recInsertSorted, h12, h21, heq12]
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    by_cases h1k : k1 < k' <;> by_cases h2k : k2 < k'
    · by_cases h12 : k1 < k2
      · have h21 : ¬ (k2 < k1) := Nat.not_lt.mpr (Nat.le_of_lt h12)
        have heq21 : (k2 == k1) = false := beq_false_of_ne (Ne.symm hne)
        simp [recInsertSorted, h1k, h2k, h12, h21, heq21]
      · have h21 : k2 < k1 := Nat.lt_of_le_of_ne (Nat.not_lt.mp h12) (Ne.symm hne)
        have heq12 : (k1 == k2) = false := beq_false_of_ne hne
        simp [recInsertSorted, h1k, h2k, h12, h21, heq12]
    · have h12 : k1 < k2 := Nat.lt_of_lt_of_le h1k (Nat.not_lt.mp h2k)
      have h21 : ¬ (k2 < k1) := Nat.not_lt.mpr (Nat.le_of_lt h12)
      have heq21 : (k2 == k1) = false := beq_false_of_ne (Ne.symm hne)
      by_cases h2e : k2 == k'
      · simp [recInsertSorted, h1k, h2k, h2e, h12, h21, heq21]
      · simp [recInsertSorted, h1k, h2k, h2e, h21, heq21]
    · have h21 : k2 < k1 := Nat.lt_of_lt_of_le h2k (Nat.not_lt.mp h1k)
      have h12 : ¬ (k1 < k2) := Nat.not_lt.mpr (Nat.le_of_lt h21)
      have heq12 : (k1 == k2) = false := beq_false_of_ne hne
      by_cases h1e : k1 == k'
      · simp [recInsertSorted, h1k, h2k, h1e, h12, h21, heq12]
      · simp [recInsertSorted, h1k, h2k, h1e, h12, heq12]
    · by_cases h1e : k1 == k'
      · have hk1 : k1 = k' := eq_of_beq h1e
        subst hk1
        have h2e : (k2 == k1) = false := beq_false_of_ne (Ne.symm hne)
        simp [recInsertSorted, h1k, h2k, h2e]
      · by_cases h2e : k2 == k'
        · have hk2 : k2 = k' := eq_of_beq h2e
          subst hk2
          simp [recInsertSorted, h1k, h2k, h1e]
        · simp [recInsertSorted, h1k, h2k, h1e, h2e, ih]

theorem isSortedFields_replace_val (k : FieldId) (v1 v2 : Val) (rest : List (FieldId × Val))
    (hs : isSortedFields ((k, v1) :: rest)) :
    isSortedFields ((k, v2) :: rest) := by
  cases rest with
  | nil => trivial
  | cons kv r => exact hs

/-- Helper: inserting into an already-sorted list preserves strict ascending key order. -/
theorem recInsertSorted_sorted (k : FieldId) (v : Val) (xs : List (FieldId × Val))
    (hs : isSortedFields xs) :
    isSortedFields (recInsertSorted k v xs) := by
  induction xs with
  | nil => simp [recInsertSorted, isSortedFields]
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    cases rest with
    | nil =>
      unfold recInsertSorted
      split
      · rename_i hlt
        exact ⟨hlt, trivial⟩
      · split
        · trivial
        · rename_i hlt heq
          have hgt : k' < k := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (fun h => heq (beq_iff_eq.mpr h.symm))
          exact ⟨hgt, trivial⟩
    | cons kv2 rest2 =>
      rcases kv2 with ⟨k2, v2⟩
      rcases hs with ⟨hk12, hs2⟩
      unfold recInsertSorted
      split
      · rename_i hlt
        exact ⟨hlt, hk12, hs2⟩
      · split
        · rename_i _ heq
          have hkeq : k = k' := eq_of_beq heq
          subst hkeq
          exact ⟨hk12, hs2⟩
        · rename_i hlt heq
          have hgt : k' < k := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (fun h => heq (beq_iff_eq.mpr h.symm))
          have ih' := ih hs2
          by_cases hlt2 : k < k2
          · simp [recInsertSorted, hlt2]
            exact ⟨hgt, hlt2, hs2⟩
          · by_cases heq2 : (k == k2) = true
            · have hkeq2 : k = k2 := eq_of_beq heq2
              subst hkeq2
              simp [recInsertSorted, hlt2]
              exact ⟨hk12, isSortedFields_replace_val k v2 v rest2 hs2⟩
            · simp [recInsertSorted, hlt2, heq2] at ih' ⊢
              exact ⟨hk12, ih'⟩

/-- `recCanon` always produces a strictly sorted field list. -/
theorem recCanon_sorted (fs : List (FieldId × Val)) : isSortedFields (recCanon fs) := by
  rw [recCanon_eq_fold]
  unfold recCanonFold
  suffices ∀ acc, isSortedFields acc → isSortedFields (fs.foldl (fun a kv => recInsertSorted kv.1 kv.2 a) acc) from
    this [] trivial
  induction fs with
  | nil => intro acc h; exact h
  | cons kv rest ih =>
    intro acc h
    exact ih (recInsertSorted kv.1 kv.2 acc) (recInsertSorted_sorted kv.1 kv.2 acc h)

/-! ### Big-Step Evaluators -/

/- Big-step evaluation of expressions and field expression lists (strict left-to-right). -/
mutual
  def evalExpr (env : Env) : Expr → EvalRes
    | .litInt n => { outcome := .ok (.vInt n), trace := [] }
    | .litBool b => { outcome := .ok (.vBool b), trace := [] }
    | .var x =>
      match env x with
      | some v => { outcome := .ok v, trace := [] }
      | none => { outcome := .trap 1, trace := [] }
    | .add e1 e2 =>
      let r1 := evalExpr env e1
      match r1.outcome with
      | .ok (.vInt a) =>
        let r2 := evalExpr env e2
        match r2.outcome with
        | .ok (.vInt b) => { outcome := .ok (.vInt (a + b)), trace := r1.trace ++ r2.trace }
        | .ok _ => { outcome := .trap 2, trace := r1.trace ++ r2.trace }
        | other => { outcome := other, trace := r1.trace ++ r2.trace }
      | .ok _ => { outcome := .trap 2, trace := r1.trace }
      | other => { outcome := other, trace := r1.trace }
    | .sub e1 e2 =>
      let r1 := evalExpr env e1
      match r1.outcome with
      | .ok (.vInt a) =>
        let r2 := evalExpr env e2
        match r2.outcome with
        | .ok (.vInt b) => { outcome := .ok (.vInt (a - b)), trace := r1.trace ++ r2.trace }
        | .ok _ => { outcome := .trap 2, trace := r1.trace ++ r2.trace }
        | other => { outcome := other, trace := r1.trace ++ r2.trace }
      | .ok _ => { outcome := .trap 2, trace := r1.trace }
      | other => { outcome := other, trace := r1.trace }
    | .ltOp e1 e2 =>
      let r1 := evalExpr env e1
      match r1.outcome with
      | .ok (.vInt a) =>
        let r2 := evalExpr env e2
        match r2.outcome with
        | .ok (.vInt b) => { outcome := .ok (.vBool (decide (a < b))), trace := r1.trace ++ r2.trace }
        | .ok _ => { outcome := .trap 2, trace := r1.trace ++ r2.trace }
        | other => { outcome := other, trace := r1.trace ++ r2.trace }
      | .ok _ => { outcome := .trap 2, trace := r1.trace }
      | other => { outcome := other, trace := r1.trace }
    | .eqOp e1 e2 =>
      let r1 := evalExpr env e1
      match r1.outcome with
      | .ok (.vInt a) =>
        let r2 := evalExpr env e2
        match r2.outcome with
        | .ok (.vInt b) => { outcome := .ok (.vBool (a == b)), trace := r1.trace ++ r2.trace }
        | .ok _ => { outcome := .trap 2, trace := r1.trace ++ r2.trace }
        | other => { outcome := other, trace := r1.trace ++ r2.trace }
      | .ok _ => { outcome := .trap 2, trace := r1.trace }
      | other => { outcome := other, trace := r1.trace }
    | .fieldProj e f =>
      let r := evalExpr env e
      match r.outcome with
      | .ok (.vRec fs) =>
        match recLookup f fs with
        | some v => { outcome := .ok v, trace := r.trace }
        | none => { outcome := .trap 3, trace := r.trace }
      | .ok _ => { outcome := .trap 3, trace := r.trace }
      | other => { outcome := other, trace := r.trace }
    | .recordLit fs =>
      match evalFieldExprs env fs with
      | .ok (kvs, tr) => { outcome := .ok (.vRec (recCanon kvs)), trace := tr }
      | .error (out, tr) => { outcome := out, trace := tr }
    | .emitExpr tag e =>
      let r := evalExpr env e
      match r.outcome with
      | .ok v => { outcome := .ok v, trace := r.trace ++ [(tag, v)] }
      | other => { outcome := other, trace := r.trace }
    | .trapExpr code => { outcome := .trap code, trace := [] }

  def evalFieldExprs (env : Env) :
      List (FieldId × Expr) → Except (EvalOutcome × Trace) (List (FieldId × Val) × Trace)
    | [] => .ok ([], [])
    | (f, e) :: rest =>
      let r := evalExpr env e
      match r.outcome with
      | .ok v =>
        match evalFieldExprs env rest with
        | .ok (kvs, trRest) => .ok ((f, v) :: kvs, r.trace ++ trRest)
        | .error (out, trRest) => .error (out, r.trace ++ trRest)
      | other => .error (other, r.trace)
end

/-- Intermediate result of evaluating a sequence of statements inside a block. -/
inductive StmtsRes where
  | cont : Env → List (FieldId × Val) → Trace → StmtsRes
  | stop : EvalOutcome → Trace → StmtsRes

/-- Evaluates a single statement, updating `env`, accumulated dot-exposed fields `exps`,
    and trace. Notice that `.f = e;` binds `f` in `env` for subsequent statements AND
    records `(f, v)` in the block's exposed field list! -/
def evalStmt (env : Env) (exps : List (FieldId × Val)) : Stmt → StmtsRes
  | .localBind x e =>
    let r := evalExpr env e
    match r.outcome with
    | .ok v => .cont (envSet env x v) exps r.trace
    | other => .stop other r.trace
  | .dotAssign f e =>
    let r := evalExpr env e
    match r.outcome with
    | .ok v => .cont (envSet env f v) (exps ++ [(f, v)]) r.trace
    | other => .stop other r.trace
  | .exprStmt e =>
    let r := evalExpr env e
    match r.outcome with
    | .ok _ => .cont env exps r.trace
    | other => .stop other r.trace
  | .returnStmt e =>
    let r := evalExpr env e
    match r.outcome with
    | .ok v => .stop (.ret v) r.trace
    | other => .stop other r.trace
  | .breakStmt none => .stop (.brk none) []
  | .breakStmt (some e) =>
    let r := evalExpr env e
    match r.outcome with
    | .ok v => .stop (.brk (some v)) r.trace
    | other => .stop other r.trace

/-- Evaluates a list of statements sequentially, threading `(env, exps, trace)`. -/
def evalStmts (env : Env) (exps : List (FieldId × Val)) : List Stmt → StmtsRes
  | [] => .cont env exps []
  | s :: rest =>
    match evalStmt env exps s with
    | .stop out tr => .stop out tr
    | .cont env' exps' tr1 =>
      match evalStmts env' exps' rest with
      | .stop out tr2 => .stop out (tr1 ++ tr2)
      | .cont env'' exps'' tr2 => .cont env'' exps'' (tr1 ++ tr2)

/-- Big-step evaluation of a Zed block according to four-form semantics:
    - If `stmts` stops (`ret`/`brk`/`trap`), propagate immediately.
    - If `exps` is non-empty and `tail` is `none`, yield `vRec (recCanon exps)` (Form 2).
    - If `exps` is empty and `tail = some e`, evaluate `e` in `env'` (Form 1).
    - If `exps` is empty and `tail = none`, yield `vUnit` (Form 0).
    - If both `exps` is non-empty and `tail = some _`, trap with code 4 (bare-with-exposed error). -/
def evalBlock (env : Env) (b : Block) : EvalRes :=
  match evalStmts env [] b.stmts with
  | .stop out tr => { outcome := out, trace := tr }
  | .cont env' exps tr1 =>
    match exps, b.tail with
    | [], none => { outcome := .ok .vUnit, trace := tr1 }
    | [], some e =>
      let r := evalExpr env' e
      { outcome := r.outcome, trace := tr1 ++ r.trace }
    | _ :: _, none =>
      { outcome := .ok (.vRec (recCanon exps)), trace := tr1 }
    | _ :: _, some _ =>
      { outcome := .trap 4, trace := tr1 }

/-- Helper executing `for` iterations `idx, idx + 1, ..., idx + rem - 1`. -/
def evalForAux (env : Env) (iterVar : VarId) (body : Block) :
    Nat → Nat → List Val → Trace → EvalRes
  | 0, _, acc, tr => { outcome := .ok (.vList acc), trace := tr }
  | rem + 1, idx, acc, tr =>
    let r := evalBlock (envSet env iterVar (.vInt (Int.ofNat idx))) body
    match r.outcome with
    | .ok v => evalForAux env iterVar body rem (idx + 1) (acc ++ [v]) (tr ++ r.trace)
    | .brk none => { outcome := .ok (.vList acc), trace := tr ++ r.trace }
    | .brk (some v) => { outcome := .ok v, trace := tr ++ r.trace }
    | .ret v => { outcome := .ret v, trace := tr ++ r.trace }
    | .trap c => { outcome := .trap c, trace := tr ++ r.trace }

/-- Big-step evaluation of `for x in 0..count { body }`. -/
def evalFor (env : Env) (f : ForSpec) : EvalRes :=
  evalForAux env f.iterVar f.body f.count 0 [] []

/-- Binds a list of `(FieldId, Val)` pairs into an environment. -/
def envBindFields (env : Env) : List (FieldId × Val) → Env
  | [] => env
  | (f, v) :: rest => envBindFields (envSet env f v) rest

/-- Helper executing `loop` iterations up to `rem` steps.
    On each iteration where `guard` evaluates to `vBool true`, `stepBody` is evaluated
    with `iterVar ↦ idx` and all current loop state fields bound in scope; the resulting
    record `vRec nextFs` becomes the next loop state. -/
def evalLoopAux (baseEnv : Env) (iterVar : VarId) (guard : Expr) (stepBody : Block) :
    Nat → Nat → List (FieldId × Val) → Trace → EvalRes
  | 0, _, state, tr => { outcome := .ok (.vRec (recCanon state)), trace := tr }
  | rem + 1, idx, state, tr =>
    let iterEnv := envSet (envBindFields baseEnv state) iterVar (.vInt (Int.ofNat idx))
    let rg := evalExpr iterEnv guard
    match rg.outcome with
    | .ok (.vBool false) =>
      { outcome := .ok (.vRec (recCanon state)), trace := tr ++ rg.trace }
    | .ok (.vBool true) =>
      let rb := evalBlock iterEnv stepBody
      match rb.outcome with
      | .ok (.vRec nextState) =>
        evalLoopAux baseEnv iterVar guard stepBody rem (idx + 1) nextState (tr ++ rg.trace ++ rb.trace)
      | .ok _ =>
        { outcome := .trap 5, trace := tr ++ rg.trace ++ rb.trace }
      | .brk none =>
        { outcome := .ok (.vRec (recCanon state)), trace := tr ++ rg.trace ++ rb.trace }
      | .brk (some v) =>
        { outcome := .ok v, trace := tr ++ rg.trace ++ rb.trace }
      | .ret v =>
        { outcome := .ret v, trace := tr ++ rg.trace ++ rb.trace }
      | .trap c =>
        { outcome := .trap c, trace := tr ++ rg.trace ++ rb.trace }
    | .ok _ => { outcome := .trap 6, trace := tr ++ rg.trace }
    | other => { outcome := other, trace := tr ++ rg.trace }

/-- Big-step evaluation of `loop i { initial ...; while guard; stepBody }`. -/
def evalLoop (env : Env) (l : LoopSpec) : EvalRes :=
  match evalFieldExprs env l.initFields with
  | .error (out, tr) => { outcome := out, trace := tr }
  | .ok (initState, tr0) =>
    evalLoopAux env l.iterVar l.guard l.stepBody l.fuel 0 initState tr0

/-! ### Sequential Composition & Environment Coincidence Lemmas -/

/- Free variable check for expressions and field expression lists. -/
mutual
  def freeInExpr (v : VarId) : Expr → Bool
    | .litInt _ => false
    | .litBool _ => false
    | .var x => x == v
    | .add e1 e2 => freeInExpr v e1 || freeInExpr v e2
    | .sub e1 e2 => freeInExpr v e1 || freeInExpr v e2
    | .ltOp e1 e2 => freeInExpr v e1 || freeInExpr v e2
    | .eqOp e1 e2 => freeInExpr v e1 || freeInExpr v e2
    | .fieldProj e _ => freeInExpr v e
    | .recordLit fs => freeInFieldExprs v fs
    | .emitExpr _ e => freeInExpr v e
    | .trapExpr _ => false

  def freeInFieldExprs (v : VarId) : List (FieldId × Expr) → Bool
    | [] => false
    | (_, e) :: rest => freeInExpr v e || freeInFieldExprs v rest
end

/- Environment coincidence: if `env1` and `env2` agree on all variables free in `e`,
   then `evalExpr env1 e = evalExpr env2 e` (and similarly for `evalFieldExprs`). -/
mutual
  theorem evalExpr_env_agree (env1 env2 : Env) (e : Expr)
      (h : ∀ x, freeInExpr x e = true → env1 x = env2 x) :
      evalExpr env1 e = evalExpr env2 e := by
    cases e with
    | litInt n => rfl
    | litBool b => rfl
    | var x =>
      have hx : env1 x = env2 x := h x (by simp [freeInExpr])
      simp [evalExpr, hx]
    | add e1 e2 =>
      have h1 := evalExpr_env_agree env1 env2 e1 (fun x hx => h x (by simp [freeInExpr, hx]))
      have h2 := evalExpr_env_agree env1 env2 e2 (fun x hx => h x (by simp [freeInExpr, hx]))
      simp [evalExpr, h1, h2]
    | sub e1 e2 =>
      have h1 := evalExpr_env_agree env1 env2 e1 (fun x hx => h x (by simp [freeInExpr, hx]))
      have h2 := evalExpr_env_agree env1 env2 e2 (fun x hx => h x (by simp [freeInExpr, hx]))
      simp [evalExpr, h1, h2]
    | ltOp e1 e2 =>
      have h1 := evalExpr_env_agree env1 env2 e1 (fun x hx => h x (by simp [freeInExpr, hx]))
      have h2 := evalExpr_env_agree env1 env2 e2 (fun x hx => h x (by simp [freeInExpr, hx]))
      simp [evalExpr, h1, h2]
    | eqOp e1 e2 =>
      have h1 := evalExpr_env_agree env1 env2 e1 (fun x hx => h x (by simp [freeInExpr, hx]))
      have h2 := evalExpr_env_agree env1 env2 e2 (fun x hx => h x (by simp [freeInExpr, hx]))
      simp [evalExpr, h1, h2]
    | fieldProj e1 f =>
      have h1 := evalExpr_env_agree env1 env2 e1 (fun x hx => h x (by simp [freeInExpr, hx]))
      simp [evalExpr, h1]
    | recordLit fs =>
      have hf := evalFieldExprs_env_agree env1 env2 fs (fun x hx => h x (by simp [freeInExpr, hx]))
      simp [evalExpr, hf]
    | emitExpr tag e1 =>
      have h1 := evalExpr_env_agree env1 env2 e1 (fun x hx => h x (by simp [freeInExpr, hx]))
      simp [evalExpr, h1]
    | trapExpr code => rfl

  theorem evalFieldExprs_env_agree (env1 env2 : Env) (fs : List (FieldId × Expr))
      (h : ∀ x, freeInFieldExprs x fs = true → env1 x = env2 x) :
      evalFieldExprs env1 fs = evalFieldExprs env2 fs := by
    cases fs with
    | nil => rfl
    | cons fe rest =>
      rcases fe with ⟨f, e⟩
      have he := evalExpr_env_agree env1 env2 e (fun x hx => h x (by simp [freeInFieldExprs, hx]))
      have hr := evalFieldExprs_env_agree env1 env2 rest (fun x hx => h x (by simp [freeInFieldExprs, hx]))
      simp [evalFieldExprs, he, hr]
end

/-- Sequential composition of statement lists preserves outcomes, environments,
    exposed fields, and observable traces. -/
theorem evalStmts_append (env : Env) (exps : List (FieldId × Val)) (s1 s2 : List Stmt) :
    evalStmts env exps (s1 ++ s2) =
      match evalStmts env exps s1 with
      | .stop out tr1 => .stop out tr1
      | .cont env1 exps1 tr1 =>
        match evalStmts env1 exps1 s2 with
        | .stop out tr2 => .stop out (tr1 ++ tr2)
        | .cont env2 exps2 tr2 => .cont env2 exps2 (tr1 ++ tr2) := by
  induction s1 generalizing env exps with
  | nil =>
    simp only [List.nil_append, evalStmts]
    cases evalStmts env exps s2 <;> simp
  | cons s rest ih =>
    simp only [List.cons_append, evalStmts]
    cases h1 : evalStmt env exps s with
    | stop out tr => simp
    | cont env' exps' tr1 =>
      simp only []
      rw [ih env' exps']
      cases h2 : evalStmts env' exps' rest with
      | stop out tr2 => simp
      | cont env'' exps'' tr2 =>
        simp only []
        cases evalStmts env'' exps'' s2 with
        | stop out tr3 => simp [List.append_assoc]
        | cont env3 exps3 tr3 => simp [List.append_assoc]

/-- Statement evaluation with no `dotAssign` statements never populates `exps`. -/
def blockHasNoDotAssigns : List Stmt → Bool
  | [] => true
  | .dotAssign _ _ :: _ => false
  | _ :: rest => blockHasNoDotAssigns rest

theorem evalStmts_noDotAssigns_exps (env : Env) (stmts : List Stmt)
    (hNoDot : blockHasNoDotAssigns stmts = true)
    (env' : Env) (exps' : List (FieldId × Val)) (tr : Trace)
    (hEval : evalStmts env [] stmts = .cont env' exps' tr) :
    exps' = [] := by
  induction stmts generalizing env env' exps' tr with
  | nil =>
    simp [evalStmts] at hEval
    exact hEval.2.1
  | cons s rest ih =>
    cases s with
    | dotAssign f e =>
      simp [blockHasNoDotAssigns] at hNoDot
    | localBind x e =>
      simp only [blockHasNoDotAssigns] at hNoDot
      simp only [evalStmts, evalStmt] at hEval
      cases hOut : (evalExpr env e).outcome with
      | ok v =>
        simp only [hOut] at hEval
        cases hRest : evalStmts (envSet env x v) [] rest with
        | stop _ _ => simp [hRest] at hEval
        | cont env2 exps2 tr2 =>
          simp only [hRest, StmtsRes.cont.injEq] at hEval
          have hEmpty := ih (envSet env x v) hNoDot env2 exps2 tr2 hRest
          rw [← hEval.2.1, hEmpty]
      | ret _ => simp [hOut] at hEval
      | brk _ => simp [hOut] at hEval
      | trap _ => simp [hOut] at hEval
    | exprStmt e =>
      simp only [blockHasNoDotAssigns] at hNoDot
      simp only [evalStmts, evalStmt] at hEval
      cases hOut : (evalExpr env e).outcome with
      | ok v =>
        simp only [hOut] at hEval
        cases hRest : evalStmts env [] rest with
        | stop _ _ => simp [hRest] at hEval
        | cont env2 exps2 tr2 =>
          simp only [hRest, StmtsRes.cont.injEq] at hEval
          have hEmpty := ih env hNoDot env2 exps2 tr2 hRest
          rw [← hEval.2.1, hEmpty]
      | ret _ => simp [hOut] at hEval
      | brk _ => simp [hOut] at hEval
      | trap _ => simp [hOut] at hEval
    | returnStmt e =>
      simp only [evalStmts, evalStmt] at hEval
      cases hOut : (evalExpr env e).outcome <;> simp [hOut] at hEval
    | breakStmt oe =>
      cases oe with
      | none => simp [evalStmts, evalStmt] at hEval
      | some e =>
        simp only [evalStmts, evalStmt] at hEval
        cases hOut : (evalExpr env e).outcome <;> simp [hOut] at hEval

/-! ============================================================================
    Part 4: Trailing Anonymous Record Literal vs Dot-Assign Equivalence
    ============================================================================ -/

/-- Side condition 1: all field names in `fs` are distinct. -/
def fieldsNoDup : List (FieldId × Expr) → Bool
  | [] => true
  | (f, _) :: rest => !(rest.any (fun kv => kv.1 == f)) && fieldsNoDup rest

/-- Side condition 2 (no field capture): no field `f` bound earlier in `fs`
    occurs free in any later field expression of `fs`. -/
def noFieldCapture : List (FieldId × Expr) → Bool
  | [] => true
  | (f, _) :: rest => !(freeInFieldExprs f rest) && noFieldCapture rest

/-- Converts record literal fields `[(f1, e1), ..., (fk, ek)]` to dot-setting statements
    `[.f1 = e1;, ..., .fk = ek;]`. -/
def fieldsToDotStmts (fs : List (FieldId × Expr)) : List Stmt :=
  fs.map (fun kv => .dotAssign kv.1 kv.2)

/-- Rewrites a block ending in a non-empty trailing anonymous record literal
    `{ stmts; { f1: e1, ..., fk: ek } }` into `{ stmts; .f1 = e1; ... .fk = ek; }`. -/
def desugarTrailingRecBlock (b : Block) : Block :=
  match b.tail with
  | some (.recordLit (fe :: rest)) =>
    { stmts := b.stmts ++ fieldsToDotStmts (fe :: rest), tail := none }
  | _ => b

/-- Splits a statement list into `(prefixWithoutTrailingDots, trailingDotFields)`. -/
def splitTrailingDotStmts : List Stmt → List Stmt × List (FieldId × Expr)
  | [] => ([], [])
  | s :: rest =>
    let (pre, dots) := splitTrailingDotStmts rest
    match pre, s with
    | [], .dotAssign f e => ([], (f, e) :: dots)
    | _, _ => (s :: pre, dots)

/-- Rewrites a Form-2 block ending in dot-assigns into a Form-1 block ending in a
    trailing anonymous record literal. -/
def sugarDotAssignBlock (b : Block) : Block :=
  match b.tail with
  | none =>
    let (pre, dots) := splitTrailingDotStmts b.stmts
    match dots with
    | [] => b
    | _ :: _ => { stmts := pre, tail := some (.recordLit dots) }
  | some _ => b

/-- Lifts `desugarTrailingRecBlock` to `ForSpec`. -/
def desugarTrailingRecFor (f : ForSpec) : ForSpec :=
  { f with body := desugarTrailingRecBlock f.body }

/-- Lifts `desugarTrailingRecBlock` to `LoopSpec`. -/
def desugarTrailingRecLoop (l : LoopSpec) : LoopSpec :=
  { l with stepBody := desugarTrailingRecBlock l.stepBody }

/-- Key lockstep simulation lemma:
    Under `noFieldCapture fs = true`, evaluating `fieldsToDotStmts fs` from `(env, acc)`
    yields the exact same values (appended onto `acc`) and exact same observable `Trace`
    (or exact same divergence/trap outcome and trace) as `evalFieldExprs env fs`. -/
theorem evalDotStmts_lockstep (env : Env) (acc : List (FieldId × Val))
    (fs : List (FieldId × Expr)) (hNoCap : noFieldCapture fs = true) :
    match evalFieldExprs env fs with
    | .ok (kvs, tr) =>
      ∃ env', evalStmts env acc (fieldsToDotStmts fs) = .cont env' (acc ++ kvs) tr
    | .error (out, tr) =>
      evalStmts env acc (fieldsToDotStmts fs) = .stop out tr := by
  induction fs generalizing env acc with
  | nil =>
    simp [evalFieldExprs, fieldsToDotStmts, evalStmts]
  | cons fe rest ih =>
    rcases fe with ⟨f, e⟩
    simp only [noFieldCapture, Bool.and_eq_true, Bool.not_eq_true'] at hNoCap
    rcases hNoCap with ⟨hNotFree, hRestNoCap⟩
    simp only [evalFieldExprs, fieldsToDotStmts, List.map_cons, evalStmts, evalStmt]
    cases hOut : (evalExpr env e).outcome with
    | ok v =>
      simp only []
      have hAgree : evalFieldExprs (envSet env f v) rest = evalFieldExprs env rest := by
        apply evalFieldExprs_env_agree
        intro x hx
        unfold envSet
        have hne : x ≠ f := by
          intro hEq
          subst hEq
          rw [hNotFree] at hx
          contradiction
        simp [beq_false_of_ne hne]
      have hIH := ih (envSet env f v) (acc ++ [(f, v)]) hRestNoCap
      rw [hAgree] at hIH
      cases hRestEval : evalFieldExprs env rest with
      | ok pair =>
        rcases pair with ⟨kvs, trRest⟩
        rw [hRestEval] at hIH
        rcases hIH with ⟨env', hEq⟩
        simp only [fieldsToDotStmts] at hEq
        refine ⟨env', ?_⟩
        rw [hEq]
        simp [List.append_assoc]
      | error errPair =>
        rcases errPair with ⟨out, trRest⟩
        rw [hRestEval] at hIH
        simp only [fieldsToDotStmts] at hIH
        simp only [hIH]
    | ret rv => rfl
    | brk bv => rfl
    | trap c => rfl

/-- Helper: if `evalFieldExprs env fs = .ok (kvs, tr)` and `fs ≠ []`, then `kvs ≠ []`. -/
theorem evalFieldExprs_ok_nonempty (env : Env) (fe : FieldId × Expr) (rest : List (FieldId × Expr))
    (kvs : List (FieldId × Val)) (tr : Trace)
    (h : evalFieldExprs env (fe :: rest) = .ok (kvs, tr)) :
    kvs ≠ [] := by
  rcases fe with ⟨f, e⟩
  simp only [evalFieldExprs] at h
  cases hOut : (evalExpr env e).outcome with
  | ok v =>
    simp only [hOut] at h
    cases hRest : evalFieldExprs env rest with
    | ok pair =>
      simp only [hRest, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact List.cons_ne_nil _ _
    | error _ => simp [hRest] at h
  | ret _ => simp [hOut] at h
  | brk _ => simp [hOut] at h
  | trap _ => simp [hOut] at h

/-! ### MAIN THEOREM 1: Block Trailing Anonymous Record Literal vs Dot-Assign Equivalence -/

/-- **Main Theorem 1 (`block_trailing_rec_dot_assign_equiv`)**:
    For any environment `env`, prefix statement list `stmts` containing no prior dot-assigns
    (`blockHasNoDotAssigns stmts = true`), and non-empty field list `fe :: rest` satisfying
    `noFieldCapture (fe :: rest) = true`:
    evaluating `{ stmts; { f1: e1, ..., fk: ek } }` produces the EXACT same `EvalRes`
    (identical `EvalOutcome` and identical `Trace`) as evaluating
    `{ stmts; .f1 = e1; ... .fk = ek; }`. -/
theorem block_trailing_rec_dot_assign_equiv
    (env : Env) (stmts : List Stmt) (fe : FieldId × Expr) (rest : List (FieldId × Expr))
    (hNoDot : blockHasNoDotAssigns stmts = true)
    (hNoCap : noFieldCapture (fe :: rest) = true) :
    evalBlock env { stmts := stmts, tail := some (.recordLit (fe :: rest)) } =
    evalBlock env { stmts := stmts ++ fieldsToDotStmts (fe :: rest), tail := none } := by
  unfold evalBlock
  rw [evalStmts_append]
  cases hPre : evalStmts env [] stmts with
  | stop out tr1 =>
    rfl
  | cont env' exps' tr1 =>
    have hExpsEmpty : exps' = [] := evalStmts_noDotAssigns_exps env stmts hNoDot env' exps' tr1 hPre
    subst hExpsEmpty
    simp only [evalExpr]
    have hLock := evalDotStmts_lockstep env' [] (fe :: rest) hNoCap
    cases hFields : evalFieldExprs env' (fe :: rest) with
    | error errPair =>
      rcases errPair with ⟨out, tr2⟩
      rw [hFields] at hLock
      rw [hLock]
    | ok pair =>
      rcases pair with ⟨kvs, tr2⟩
      rw [hFields] at hLock
      rcases hLock with ⟨env'', hStmtsEq⟩
      rw [hStmtsEq]
      have hNonEmpty : kvs ≠ [] := evalFieldExprs_ok_nonempty env' fe rest kvs tr2 hFields
      cases kvs with
      | nil => exact absurd rfl hNonEmpty
      | cons kv kvsRest =>
        simp

/-- Corollary in terms of `desugarTrailingRecBlock`: whenever `b` has no prior dot-assigns
    and any trailing record literal satisfies `noFieldCapture`, `desugarTrailingRecBlock b`
    is observationally identical to `b` in every environment. -/
theorem desugarTrailingRecBlock_equiv (env : Env) (b : Block)
    (hNoDot : blockHasNoDotAssigns b.stmts = true)
    (hNoCap : match b.tail with
              | some (.recordLit fs) => noFieldCapture fs = true
              | _ => True) :
    evalBlock env b = evalBlock env (desugarTrailingRecBlock b) := by
  cases b with
  | mk stmts tail =>
    cases tail with
    | none => rfl
    | some e =>
      cases e with
      | recordLit fs =>
        cases fs with
        | nil => rfl
        | cons fe rest =>
          exact block_trailing_rec_dot_assign_equiv env stmts fe rest hNoDot hNoCap
      | litInt _ => rfl
      | litBool _ => rfl
      | var _ => rfl
      | add _ _ => rfl
      | sub _ _ => rfl
      | ltOp _ _ => rfl
      | eqOp _ _ => rfl
      | fieldProj _ _ => rfl
      | emitExpr _ _ => rfl
      | trapExpr _ => rfl

/-! ### MAIN THEOREM 2: `for` Loop Trailing Record Literal vs Dot-Assign Equivalence -/

/-- Helper proving `evalForAux` preserves equivalence whenever two bodies are equivalent
    in every environment. -/
theorem evalForAux_body_congr (env : Env) (iterVar : VarId) (b1 b2 : Block)
    (hBody : ∀ e, evalBlock e b1 = evalBlock e b2) :
    ∀ rem idx acc tr,
      evalForAux env iterVar b1 rem idx acc tr =
      evalForAux env iterVar b2 rem idx acc tr := by
  intro rem
  induction rem with
  | zero =>
    intro idx acc tr
    rfl
  | succ rem' ih =>
    intro idx acc tr
    simp only [evalForAux]
    rw [hBody (envSet env iterVar (.vInt (Int.ofNat idx)))]
    cases (evalBlock (envSet env iterVar (.vInt (Int.ofNat idx))) b2).outcome with
    | ok v => exact ih (idx + 1) (acc ++ [v]) _
    | brk ov => cases ov <;> rfl
    | ret v => rfl
    | trap c => rfl

/-- **Main Theorem 2 (`for_trailing_rec_dot_assign_equiv`)**:
    For any `ForSpec` whose body satisfies the non-capture and no-prior-dot-assign
    side conditions, desugaring a trailing anonymous record literal `{ f1: e1, ..., fk: ek }`
    into `.f1 = e1; ... .fk = ek;` preserves `evalFor` identically across ALL iteration counts. -/
theorem for_trailing_rec_dot_assign_equiv (env : Env) (f : ForSpec)
    (hNoDot : blockHasNoDotAssigns f.body.stmts = true)
    (hNoCap : match f.body.tail with
              | some (.recordLit fs) => noFieldCapture fs = true
              | _ => True) :
    evalFor env f = evalFor env (desugarTrailingRecFor f) := by
  unfold evalFor desugarTrailingRecFor
  exact evalForAux_body_congr env f.iterVar f.body (desugarTrailingRecBlock f.body)
    (fun e => desugarTrailingRecBlock_equiv e f.body hNoDot hNoCap)
    f.count 0 [] []

/-! ### MAIN THEOREM 3: `loop` Construct Trailing Record Literal vs Dot-Assign Equivalence -/

/-- Helper proving `evalLoopAux` preserves equivalence whenever two step bodies are
    equivalent in every environment. -/
theorem evalLoopAux_body_congr (baseEnv : Env) (iterVar : VarId) (guard : Expr)
    (b1 b2 : Block) (hBody : ∀ e, evalBlock e b1 = evalBlock e b2) :
    ∀ rem idx state tr,
      evalLoopAux baseEnv iterVar guard b1 rem idx state tr =
      evalLoopAux baseEnv iterVar guard b2 rem idx state tr := by
  intro rem
  induction rem with
  | zero =>
    intro idx state tr
    rfl
  | succ rem' ih =>
    intro idx state tr
    simp only [evalLoopAux]
    cases (evalExpr (envSet (envBindFields baseEnv state) iterVar (.vInt (Int.ofNat idx))) guard).outcome with
    | ok v =>
      cases v with
      | vBool cond =>
        cases cond with
        | false => rfl
        | true =>
          simp only []
          rw [hBody (envSet (envBindFields baseEnv state) iterVar (.vInt (Int.ofNat idx)))]
          cases (evalBlock (envSet (envBindFields baseEnv state) iterVar (.vInt (Int.ofNat idx))) b2).outcome with
          | ok nv =>
            cases nv with
            | vRec nextState => exact ih (idx + 1) nextState _
            | vInt _ => rfl
            | vBool _ => rfl
            | vUnit => rfl
            | vList _ => rfl
          | brk ov => cases ov <;> rfl
          | ret rv => rfl
          | trap c => rfl
      | vInt _ => rfl
      | vUnit => rfl
      | vRec _ => rfl
      | vList _ => rfl
    | ret _ => rfl
    | brk _ => rfl
    | trap _ => rfl

/-- **Main Theorem 3 (`loop_trailing_rec_dot_assign_equiv`)**:
    For any `LoopSpec` whose `stepBody` satisfies the non-capture and no-prior-dot-assign
    side conditions, desugaring a trailing anonymous record literal `{ f1: e1, ..., fk: ek }`
    into `.f1 = e1; ... .fk = ek;` preserves `evalLoop` identically across ALL fuel bounds,
    initial states, guards, early `break`/`return`, and observable traces. -/
theorem loop_trailing_rec_dot_assign_equiv (env : Env) (l : LoopSpec)
    (hNoDot : blockHasNoDotAssigns l.stepBody.stmts = true)
    (hNoCap : match l.stepBody.tail with
              | some (.recordLit fs) => noFieldCapture fs = true
              | _ => True) :
    evalLoop env l = evalLoop env (desugarTrailingRecLoop l) := by
  unfold evalLoop desugarTrailingRecLoop
  cases evalFieldExprs env l.initFields with
  | error _ => rfl
  | ok pair =>
    exact evalLoopAux_body_congr env l.iterVar l.guard l.stepBody
      (desugarTrailingRecBlock l.stepBody)
      (fun e => desugarTrailingRecBlock_equiv e l.stepBody hNoDot hNoCap)
      l.fuel 0 pair.1 pair.2

/-! ### Round-Trip, Four-Form Preservation & Pure Field Reordering -/

theorem splitTrailingDotStmts_fieldsToDotStmts (fs : List (FieldId × Expr)) :
    splitTrailingDotStmts (fieldsToDotStmts fs) = ([], fs) := by
  induction fs with
  | nil => rfl
  | cons fe rest ih =>
    rcases fe with ⟨f, e⟩
    simp only [fieldsToDotStmts] at ih ⊢
    simp [splitTrailingDotStmts, ih]

theorem splitTrailingDotStmts_append_noDot (pre : List Stmt) (fs : List (FieldId × Expr))
    (hNoDot : blockHasNoDotAssigns pre = true) :
    splitTrailingDotStmts (pre ++ fieldsToDotStmts fs) = (pre, fs) := by
  induction pre with
  | nil =>
    simp [splitTrailingDotStmts_fieldsToDotStmts]
  | cons s rest ih =>
    cases s with
    | dotAssign _ _ => simp [blockHasNoDotAssigns] at hNoDot
    | localBind x e =>
      simp only [blockHasNoDotAssigns] at hNoDot
      simp [List.cons_append, splitTrailingDotStmts, ih hNoDot]
    | exprStmt e =>
      simp only [blockHasNoDotAssigns] at hNoDot
      simp [List.cons_append, splitTrailingDotStmts, ih hNoDot]
    | returnStmt e =>
      simp only [blockHasNoDotAssigns] at hNoDot
      simp [List.cons_append, splitTrailingDotStmts, ih hNoDot]
    | breakStmt oe =>
      simp only [blockHasNoDotAssigns] at hNoDot
      simp [List.cons_append, splitTrailingDotStmts, ih hNoDot]

/-- Syntactic round-trip: sugaring a desugared trailing-record block recovers the
    exact original block AST. -/
theorem sugar_after_desugar_roundtrip (stmts : List Stmt)
    (fe : FieldId × Expr) (rest : List (FieldId × Expr))
    (hNoDot : blockHasNoDotAssigns stmts = true) :
    sugarDotAssignBlock (desugarTrailingRecBlock { stmts := stmts, tail := some (.recordLit (fe :: rest)) }) =
    { stmts := stmts, tail := some (.recordLit (fe :: rest)) } := by
  simp [desugarTrailingRecBlock, sugarDotAssignBlock, splitTrailingDotStmts_append_noDot stmts (fe :: rest) hNoDot]

theorem exposedFieldsOf_append (s1 s2 : List Stmt) :
    exposedFieldsOf (s1 ++ s2) = exposedFieldsOf s1 ++ exposedFieldsOf s2 := by
  induction s1 with
  | nil => rfl
  | cons s rest ih =>
    cases s <;> simp [exposedFieldsOf, ih]

theorem exposedFieldsOf_noDot (stmts : List Stmt) (h : blockHasNoDotAssigns stmts = true) :
    exposedFieldsOf stmts = [] := by
  induction stmts with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | dotAssign _ _ => simp [blockHasNoDotAssigns] at h
    | localBind _ _ => simp [blockHasNoDotAssigns] at h; simp [exposedFieldsOf, ih h]
    | exprStmt _ => simp [blockHasNoDotAssigns] at h; simp [exposedFieldsOf, ih h]
    | returnStmt _ => simp [blockHasNoDotAssigns] at h; simp [exposedFieldsOf, ih h]
    | breakStmt _ => simp [blockHasNoDotAssigns] at h; simp [exposedFieldsOf, ih h]

theorem exposedFieldsOf_fieldsToDotStmts (fs : List (FieldId × Expr)) :
    exposedFieldsOf (fieldsToDotStmts fs) = fs.map Prod.fst := by
  induction fs with
  | nil => rfl
  | cons fe rest ih =>
    rcases fe with ⟨f, e⟩
    simp only [fieldsToDotStmts] at ih ⊢
    simp [exposedFieldsOf, ih]

theorem stmtsDiverge_append (s1 s2 : List Stmt) :
    stmtsDiverge (s1 ++ s2) = (stmtsDiverge s1 || stmtsDiverge s2) := by
  induction s1 with
  | nil => rfl
  | cons s rest ih =>
    cases s <;> simp [stmtsDiverge, ih]

theorem stmtsDiverge_fieldsToDotStmts (fs : List (FieldId × Expr)) :
    stmtsDiverge (fieldsToDotStmts fs) = false := by
  induction fs with
  | nil => rfl
  | cons fe rest ih =>
    rcases fe with ⟨f, e⟩
    simp only [fieldsToDotStmts] at ih ⊢
    simp [stmtsDiverge, ih]

theorem firstDupField_none_of_fieldsNoDup (fs : List (FieldId × Expr))
    (h : fieldsNoDup fs = true) :
    firstDupField (fs.map Prod.fst) = none := by
  induction fs with
  | nil => rfl
  | cons fe rest ih =>
    rcases fe with ⟨f, e⟩
    simp only [fieldsNoDup, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨hNotAny, hRest⟩
    simp only [List.map_cons, firstDupField]
    have hNotMem : (rest.map Prod.fst).contains f = false := by
      clear ih hRest
      induction rest with
      | nil => rfl
      | cons kv r ihR =>
        simp only [List.any_cons, Bool.or_eq_false_iff] at hNotAny
        rcases hNotAny with ⟨hNe, hR⟩
        simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff]
        have hSymm : (f == kv.1) = false := by
          cases hEq : (f == kv.1)
          · rfl
          · have : f = kv.1 := eq_of_beq hEq
            subst this
            simp at hNe
        exact ⟨hSymm, ihR hR⟩
    rw [hNotMem]
    simp [ih hRest]

/-- Four-form preservation: desugaring a non-diverging Form-1 block with a unique-key
    non-empty trailing record literal produces a valid Form-2 dot-exposed block exposing
    the exact same field keys. -/
theorem fourForm_desugar_form1_to_form2 (stmts : List Stmt)
    (fe : FieldId × Expr) (rest : List (FieldId × Expr))
    (hNoDiv : stmtsDiverge stmts = false)
    (hNoDot : blockHasNoDotAssigns stmts = true)
    (hNoDup : fieldsNoDup (fe :: rest) = true) :
    classifyBlock { stmts := stmts, tail := some (.recordLit (fe :: rest)) } = .form1BareTail ∧
    classifyBlock (desugarTrailingRecBlock { stmts := stmts, tail := some (.recordLit (fe :: rest)) }) =
      .form2DotExposed ((fe :: rest).map Prod.fst) := by
  constructor
  · simp [classifyBlock, hNoDiv, exposedFieldsOf_noDot stmts hNoDot, firstDupField]
  · have hDup := firstDupField_none_of_fieldsNoDup (fe :: rest) hNoDup
    simp only [List.map_cons] at hDup
    simp [desugarTrailingRecBlock, classifyBlock, stmtsDiverge_append, hNoDiv,
      stmtsDiverge_fieldsToDotStmts, exposedFieldsOf_append,
      exposedFieldsOf_noDot stmts hNoDot, exposedFieldsOf_fieldsToDotStmts, hDup]

/- Pure expression predicate (contains no `emitExpr` or `trapExpr`). -/
mutual
  def isPureExpr : Expr → Bool
    | .litInt _ => true
    | .litBool _ => true
    | .var _ => true
    | .add e1 e2 => isPureExpr e1 && isPureExpr e2
    | .sub e1 e2 => isPureExpr e1 && isPureExpr e2
    | .ltOp e1 e2 => isPureExpr e1 && isPureExpr e2
    | .eqOp e1 e2 => isPureExpr e1 && isPureExpr e2
    | .fieldProj e _ => isPureExpr e
    | .recordLit fs => isPureFieldExprs fs
    | .emitExpr _ _ => false
    | .trapExpr _ => false

  def isPureFieldExprs : List (FieldId × Expr) → Bool
    | [] => true
    | (_, e) :: rest => isPureExpr e && isPureFieldExprs rest
end

/- Pure expressions always emit an empty trace. -/
mutual
  theorem isPureExpr_trace_nil (env : Env) (e : Expr) (hp : isPureExpr e = true) :
      (evalExpr env e).trace = [] := by
    cases e with
    | litInt _ => rfl
    | litBool _ => rfl
    | var x =>
      simp only [evalExpr]
      cases env x <;> rfl
    | add e1 e2 =>
      simp only [isPureExpr, Bool.and_eq_true] at hp
      have h1 := isPureExpr_trace_nil env e1 hp.1
      have h2 := isPureExpr_trace_nil env e2 hp.2
      simp only [evalExpr]
      cases (evalExpr env e1).outcome with
      | ok v1 =>
        cases v1 with
        | vInt _ =>
          cases (evalExpr env e2).outcome with
          | ok v2 => cases v2 <;> simp [h1, h2]
          | ret _ => simp [h1, h2]
          | brk _ => simp [h1, h2]
          | trap _ => simp [h1, h2]
        | _ => simp [h1]
      | _ => simp [h1]
    | sub e1 e2 =>
      simp only [isPureExpr, Bool.and_eq_true] at hp
      have h1 := isPureExpr_trace_nil env e1 hp.1
      have h2 := isPureExpr_trace_nil env e2 hp.2
      simp only [evalExpr]
      cases (evalExpr env e1).outcome with
      | ok v1 =>
        cases v1 with
        | vInt _ =>
          cases (evalExpr env e2).outcome with
          | ok v2 => cases v2 <;> simp [h1, h2]
          | ret _ => simp [h1, h2]
          | brk _ => simp [h1, h2]
          | trap _ => simp [h1, h2]
        | _ => simp [h1]
      | _ => simp [h1]
    | ltOp e1 e2 =>
      simp only [isPureExpr, Bool.and_eq_true] at hp
      have h1 := isPureExpr_trace_nil env e1 hp.1
      have h2 := isPureExpr_trace_nil env e2 hp.2
      simp only [evalExpr]
      cases (evalExpr env e1).outcome with
      | ok v1 =>
        cases v1 with
        | vInt _ =>
          cases (evalExpr env e2).outcome with
          | ok v2 => cases v2 <;> simp [h1, h2]
          | ret _ => simp [h1, h2]
          | brk _ => simp [h1, h2]
          | trap _ => simp [h1, h2]
        | _ => simp [h1]
      | _ => simp [h1]
    | eqOp e1 e2 =>
      simp only [isPureExpr, Bool.and_eq_true] at hp
      have h1 := isPureExpr_trace_nil env e1 hp.1
      have h2 := isPureExpr_trace_nil env e2 hp.2
      simp only [evalExpr]
      cases (evalExpr env e1).outcome with
      | ok v1 =>
        cases v1 with
        | vInt _ =>
          cases (evalExpr env e2).outcome with
          | ok v2 => cases v2 <;> simp [h1, h2]
          | ret _ => simp [h1, h2]
          | brk _ => simp [h1, h2]
          | trap _ => simp [h1, h2]
        | _ => simp [h1]
      | _ => simp [h1]
    | fieldProj e1 f =>
      have h1 := isPureExpr_trace_nil env e1 hp
      simp only [evalExpr]
      cases (evalExpr env e1).outcome with
      | ok v1 =>
        cases v1 with
        | vRec fs => cases hL : recLookup f fs <;> simp [h1, hL]
        | _ => simp [h1]
      | _ => simp [h1]
    | recordLit fs =>
      have hf := isPureFieldExprs_trace_nil env fs hp
      simp only [evalExpr]
      cases hfe : evalFieldExprs env fs with
      | ok pair =>
        rcases pair with ⟨kvs, tr⟩
        exact hf.1 kvs tr hfe
      | error errPair =>
        rcases errPair with ⟨out, tr⟩
        exact hf.2 out tr hfe
    | emitExpr _ _ => simp [isPureExpr] at hp
    | trapExpr _ => simp [isPureExpr] at hp

  theorem isPureFieldExprs_trace_nil (env : Env) (fs : List (FieldId × Expr))
      (hp : isPureFieldExprs fs = true) :
      (∀ kvs tr, evalFieldExprs env fs = .ok (kvs, tr) → tr = []) ∧
      (∀ out tr, evalFieldExprs env fs = .error (out, tr) → tr = []) := by
    cases fs with
    | nil =>
      constructor
      · intro kvs tr h; simp [evalFieldExprs] at h; exact h.2
      · intro out tr h; simp [evalFieldExprs] at h
    | cons fe rest =>
      rcases fe with ⟨f, e⟩
      simp only [isPureFieldExprs, Bool.and_eq_true] at hp
      have he := isPureExpr_trace_nil env e hp.1
      have hr := isPureFieldExprs_trace_nil env rest hp.2
      constructor
      · intro kvs tr h
        simp only [evalFieldExprs] at h
        cases hOut : (evalExpr env e).outcome with
        | ok v =>
          simp only [hOut] at h
          cases hR : evalFieldExprs env rest with
          | ok pair =>
            simp only [hR, Except.ok.injEq, Prod.mk.injEq] at h
            rw [← h.2, he, hr.1 pair.1 pair.2 hR]
            rfl
          | error _ => simp [hR] at h
        | ret _ => simp [hOut] at h
        | brk _ => simp [hOut] at h
        | trap _ => simp [hOut] at h
      · intro out tr h
        simp only [evalFieldExprs] at h
        cases hOut : (evalExpr env e).outcome with
        | ok v =>
          simp only [hOut] at h
          cases hR : evalFieldExprs env rest with
          | ok _ => simp [hR] at h
          | error errPair =>
            simp only [hR, Except.error.injEq, Prod.mk.injEq] at h
            rw [← h.2, he, hr.2 errPair.1 errPair.2 hR]
            rfl
        | ret _ => simp only [hOut, Except.error.injEq, Prod.mk.injEq] at h; rw [← h.2, he]
        | brk _ => simp only [hOut, Except.error.injEq, Prod.mk.injEq] at h; rw [← h.2, he]
        | trap _ => simp only [hOut, Except.error.injEq, Prod.mk.injEq] at h; rw [← h.2, he]
end

/-- Order-independence of two pure, non-capturing, distinct-key dot-assigns:
    `.f1 = e1; .f2 = e2;` and `.f2 = e2; .f1 = e1;` evaluate to the exact same canonical
    record and empty trace whenever both expressions succeed. -/
theorem pure_two_dot_assigns_comm (env : Env) (f1 f2 : FieldId) (e1 e2 : Expr)
    (v1 v2 : Val)
    (hne : f1 ≠ f2)
    (hp1 : isPureExpr e1 = true)
    (hp2 : isPureExpr e2 = true)
    (hNoCap12 : freeInExpr f1 e2 = false)
    (hNoCap21 : freeInExpr f2 e1 = false)
    (hEval1 : (evalExpr env e1).outcome = .ok v1)
    (hEval2 : (evalExpr env e2).outcome = .ok v2) :
    evalBlock env { stmts := [.dotAssign f1 e1, .dotAssign f2 e2], tail := none } =
    evalBlock env { stmts := [.dotAssign f2 e2, .dotAssign f1 e1], tail := none } := by
  have ht1 := isPureExpr_trace_nil env e1 hp1
  have ht2 := isPureExpr_trace_nil env e2 hp2
  have hAgree2 : evalExpr (envSet env f1 v1) e2 = evalExpr env e2 := by
    apply evalExpr_env_agree
    intro x hx
    unfold envSet
    have hxf : x ≠ f1 := by
      intro hEq; subst hEq; rw [hNoCap12] at hx; contradiction
    simp [beq_false_of_ne hxf]
  have hAgree1 : evalExpr (envSet env f2 v2) e1 = evalExpr env e1 := by
    apply evalExpr_env_agree
    intro x hx
    unfold envSet
    have hxf : x ≠ f2 := by
      intro hEq; subst hEq; rw [hNoCap21] at hx; contradiction
    simp [beq_false_of_ne hxf]
  have hCanon : recCanon [(f1, v1), (f2, v2)] = recCanon [(f2, v2), (f1, v1)] := by
    simp only [recCanon, List.foldl]
    exact recInsertSorted_comm f2 f1 v2 v1 [] (Ne.symm hne)
  simp [evalBlock, evalStmts, evalStmt, hEval1, hEval2, hAgree1, hAgree2, ht1, ht2, hCanon]

/-! ============================================================================
    Part 5: Negative Counterexample & Boundary Theorems
            (Proving Every Side Condition Is Necessary!)
    ============================================================================ -/

/-- Counterexample 1 (Dropping `noFieldCapture` in a block):
    In environment `a ↦ 10`, `{ a: 1, b: a }` evaluates to `{ a: 1, b: 10 }`,
    whereas `.a = 1; .b = a;` captures the newly bound `a = 1` and evaluates to `{ a: 1, b: 1 }`. -/
theorem counterexample_drop_noFieldCapture_block :
    let env : Env := envSet (fun _ => none) 0 (.vInt 10)
    let fs : List (FieldId × Expr) := [(0, .litInt 1), (1, .var 0)]
    evalBlock env { stmts := [], tail := some (.recordLit fs) } ≠
    evalBlock env { stmts := fieldsToDotStmts fs, tail := none } := by
  intro env fs hEq
  have h1 : evalBlock env { stmts := [], tail := some (.recordLit fs) } =
      { outcome := .ok (.vRec [(0, .vInt 1), (1, .vInt 10)]), trace := [] } := rfl
  have h2 : evalBlock env { stmts := fieldsToDotStmts fs, tail := none } =
      { outcome := .ok (.vRec [(0, .vInt 1), (1, .vInt 1)]), trace := [] } := rfl
  rw [h1, h2] at hEq
  injection hEq with hOut _
  injection hOut with hVal
  injection hVal with hList
  injection hList with _ hTail
  injection hTail with hHead _
  injection hHead with _ hV
  injection hV with hInt
  omega

/-- Counterexample 2 (Dropping `fs ≠ []`):
    A trailing empty record literal `{}` yields `vRec []`, whereas an empty block with zero
    dot-assigns yields `vUnit`. -/
theorem counterexample_drop_fieldsNonEmpty :
    let env : Env := fun _ => none
    evalBlock env { stmts := [], tail := some (.recordLit []) } ≠
    evalBlock env { stmts := fieldsToDotStmts [], tail := none } := by
  intro env hEq
  have h1 : evalBlock env { stmts := [], tail := some (.recordLit []) } =
      { outcome := .ok (.vRec []), trace := [] } := rfl
  have h2 : evalBlock env { stmts := fieldsToDotStmts [], tail := none } =
      { outcome := .ok .vUnit, trace := [] } := rfl
  rw [h1, h2] at hEq
  injection hEq with hOut _
  injection hOut with hVal
  contradiction

/-- Counterexample 3 (Dropping `blockHasNoDotAssigns`):
    With a prior `.0 = 1;` in `stmts`, `{ .0 = 1; { 1: 2 } }` is rejected as bare-with-exposed
    (static `errBareWithExposed`, dynamic `trap 4`), whereas `{ .0 = 1; .1 = 2; }` succeeds
    with `{ 0: 1, 1: 2 }`. -/
theorem counterexample_drop_noPriorDotAssigns :
    let env : Env := fun _ => none
    let pre : List Stmt := [.dotAssign 0 (.litInt 1)]
    let fs : List (FieldId × Expr) := [(1, .litInt 2)]
    classifyBlock { stmts := pre, tail := some (.recordLit fs) } = .errBareWithExposed ∧
    evalBlock env { stmts := pre, tail := some (.recordLit fs) } ≠
    evalBlock env { stmts := pre ++ fieldsToDotStmts fs, tail := none } := by
  refine ⟨rfl, ?_⟩
  intro hEq
  have h1 : evalBlock (fun _ => none) { stmts := [.dotAssign 0 (.litInt 1)], tail := some (.recordLit [(1, .litInt 2)]) } =
      { outcome := .trap 4, trace := [] } := rfl
  have h2 : evalBlock (fun _ => none) { stmts := [.dotAssign 0 (.litInt 1)] ++ fieldsToDotStmts [(1, .litInt 2)], tail := none } =
      { outcome := .ok (.vRec [(0, .vInt 1), (1, .vInt 2)]), trace := [] } := rfl
  rw [h1, h2] at hEq
  injection hEq with hOut _
  contradiction

/-- Counterexample 4 (Dropping `fieldsNoDup`):
    Duplicate field keys `[(0, 1), (0, 2)]` violate `fieldsNoDup` and fail static
    four-form classification with `errDupExposedField 0` after desugaring. -/
theorem counterexample_drop_fieldsNoDup :
    let fs : List (FieldId × Expr) := [(0, .litInt 1), (0, .litInt 2)]
    fieldsNoDup fs = false ∧
    classifyBlock (desugarTrailingRecBlock { stmts := [], tail := some (.recordLit fs) }) =
      .errDupExposedField 0 := by
  exact ⟨rfl, rfl⟩

/-- Counterexample 5 (Dropping `noFieldCapture` inside `for`):
    Inside `for i in 0..1`, `{ a: 1, b: a }` (outer `a = 10`) differs from `.a = 1; .b = a;`. -/
theorem counterexample_drop_noFieldCapture_for :
    let env : Env := envSet (fun _ => none) 0 (.vInt 10)
    let f : ForSpec := {
      iterVar := 9,
      count := 1,
      body := { stmts := [], tail := some (.recordLit [(0, .litInt 1), (1, .var 0)]) }
    }
    evalFor env f ≠ evalFor env (desugarTrailingRecFor f) := by
  intro env f hEq
  have h1 : evalFor env f =
      { outcome := .ok (.vList [.vRec [(0, .vInt 1), (1, .vInt 10)]]), trace := [] } := rfl
  have h2 : evalFor env (desugarTrailingRecFor f) =
      { outcome := .ok (.vList [.vRec [(0, .vInt 1), (1, .vInt 1)]]), trace := [] } := rfl
  rw [h1, h2] at hEq
  injection hEq with hOut _
  injection hOut with hVal
  injection hVal with hList
  injection hList with hRec _
  injection hRec with hFields
  injection hFields with _ hTail
  injection hTail with hHead _
  injection hHead with _ hV
  injection hV with hInt
  omega

/-- Counterexample 6 (Dropping `noFieldCapture` inside `loop`):
    Inside a 1-step `loop`, `{ a: 1, b: a }` reads the previous state `a = 10` whereas
    `.a = 1; .b = a;` captures the newly assigned `a = 1`. -/
theorem counterexample_drop_noFieldCapture_loop :
    let env : Env := fun _ => none
    let l : LoopSpec := {
      iterVar := 9,
      fuel := 1,
      initFields := [(0, .litInt 10), (1, .litInt 0)],
      guard := .litBool true,
      stepBody := { stmts := [], tail := some (.recordLit [(0, .litInt 1), (1, .var 0)]) }
    }
    evalLoop env l ≠ evalLoop env (desugarTrailingRecLoop l) := by
  intro env l hEq
  have h1 : evalLoop env l =
      { outcome := .ok (.vRec [(0, .vInt 1), (1, .vInt 10)]), trace := [] } := rfl
  have h2 : evalLoop env (desugarTrailingRecLoop l) =
      { outcome := .ok (.vRec [(0, .vInt 1), (1, .vInt 1)]), trace := [] } := rfl
  rw [h1, h2] at hEq
  injection hEq with hOut _
  injection hOut with hVal
  injection hVal with hFields
  injection hFields with _ hTail
  injection hTail with hHead _
  injection hHead with _ hV
  injection hV with hInt
  omega

/-- Counterexample 7 (Dropping purity for field reordering):
    Swapping two effectful `emitExpr` dot-assigns changes the observable `Trace`, even when
    the resulting canonical record is identical. -/
theorem counterexample_impure_reorder_changes_trace :
    let env : Env := fun _ => none
    let b1 : Block := { stmts := [.dotAssign 0 (.emitExpr 1 (.litInt 10)),
                                  .dotAssign 1 (.emitExpr 2 (.litInt 20))], tail := none }
    let b2 : Block := { stmts := [.dotAssign 1 (.emitExpr 2 (.litInt 20)),
                                  .dotAssign 0 (.emitExpr 1 (.litInt 10))], tail := none }
    evalBlock env b1 ≠ evalBlock env b2 := by
  intro env b1 b2 hEq
  have h1 : evalBlock env b1 =
      { outcome := .ok (.vRec [(0, .vInt 10), (1, .vInt 20)]),
        trace := [(1, .vInt 10), (2, .vInt 20)] } := rfl
  have h2 : evalBlock env b2 =
      { outcome := .ok (.vRec [(0, .vInt 10), (1, .vInt 20)]),
        trace := [(2, .vInt 20), (1, .vInt 10)] } := rfl
  rw [h1, h2] at hEq
  injection hEq with _ hTr
  injection hTr with hHead _
  injection hHead with hTag _
  omega

/-- Counterexample 8 (Empty-statement rejection across blocks, `for`, and `loop`):
    No AST can be produced from `{ ; }`, `{ x = 1; ; }`, `for i in 3 { ; }`, or `loop i { ; }`. -/
theorem counterexample_empty_stmt_rejected_all_constructs :
    (¬ ∃ b rest, parseBlock 10 [.lBrace, .semi, .rBrace] = .ok (b, rest)) ∧
    (¬ ∃ b rest, parseBlock 10 [.lBrace, .ident 0, .eq, .intLit 1, .semi, .semi, .rBrace] = .ok (b, rest)) ∧
    (¬ ∃ f rest, parseFor 10 [.kwFor, .ident 0, .kwIn, .intLit 3, .lBrace, .semi, .rBrace] = .ok (f, rest)) ∧
    (¬ ∃ l rest, parseLoop 10 [.kwLoop, .ident 0, .lBrace, .semi, .rBrace] = .ok (l, rest)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨b, rest, h⟩; cases h
  · rintro ⟨b, rest, h⟩; simp [parseBlock, parseBlockItems, parseStmt, parseExpr, parseAtom, parseExprRest] at h
  · rintro ⟨f, rest, h⟩; cases h
  · rintro ⟨l, rest, h⟩; cases h

/-! ============================================================================
    Part 6: Kernel-Checked Executable Witnesses (`rfl`)
    ============================================================================ -/

/-- Witness 1: Parse + evaluate equivalence on a 2-field trailing record block vs dot-assigns. -/
theorem witness_parse_and_eval_block :
    let toksRec : List Token :=
      [.lBrace, .ident 0, .eq, .intLit 5, .semi,
       .lBrace, .ident 1, .colon, .ident 0, .comma,
                .ident 2, .colon, .ident 0, .plus, .intLit 1, .rBrace,
       .rBrace]
    let toksDot : List Token :=
      [.lBrace, .ident 0, .eq, .intLit 5, .semi,
       .dot, .ident 1, .eq, .ident 0, .semi,
       .dot, .ident 2, .eq, .ident 0, .plus, .intLit 1, .semi,
       .rBrace]
    match parseBlock 20 toksRec, parseBlock 20 toksDot with
    | .ok (b1, []), .ok (b2, []) =>
      evalBlock (fun _ => none) b1 = evalBlock (fun _ => none) b2 ∧
      evalBlock (fun _ => none) b1 = { outcome := .ok (.vRec [(1, .vInt 5), (2, .vInt 6)]), trace := [] }
    | _, _ => False := by
  exact ⟨rfl, rfl⟩

/-- Witness 2: `for i in 0..3` producing 3 records via trailing record literal vs dot-assigns. -/
theorem witness_for_3_iters :
    let f : ForSpec := {
      iterVar := 0,
      count := 3,
      body := { stmts := [], tail := some (.recordLit [(1, .var 0), (2, .add (.var 0) (.litInt 10))]) }
    }
    evalFor (fun _ => none) f = evalFor (fun _ => none) (desugarTrailingRecFor f) ∧
    evalFor (fun _ => none) f = {
      outcome := .ok (.vList [
        .vRec [(1, .vInt 0), (2, .vInt 10)],
        .vRec [(1, .vInt 1), (2, .vInt 11)],
        .vRec [(1, .vInt 2), (2, .vInt 12)]
      ]),
      trace := []
    } := by
  exact ⟨rfl, rfl⟩

/-- Witness 3: `loop i` summing `0 + 1 + 2 = 3` while `i < 3` via trailing record vs dot-assigns. -/
theorem witness_loop_sum_3 :
    let l : LoopSpec := {
      iterVar := 0,
      fuel := 5,
      initFields := [(1, .litInt 0)],
      guard := .ltOp (.var 0) (.litInt 3),
      stepBody := { stmts := [], tail := some (.recordLit [(1, .add (.var 1) (.var 0))]) }
    }
    evalLoop (fun _ => none) l = evalLoop (fun _ => none) (desugarTrailingRecLoop l) ∧
    evalLoop (fun _ => none) l = { outcome := .ok (.vRec [(1, .vInt 3)]), trace := [] } := by
  exact ⟨rfl, rfl⟩

end ZedVerify.BlockTrailingRecDotAssignSound
