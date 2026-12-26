/-
  Zero-Trust Lean 4.36.0 Formal Soundness & Unambiguity Proofs (User Req #53):
  Phase-2 Grammar Extension Allowing Omitted Trailing Semicolons on Non-Bound
  `if` / `for` Statements and Fail-Closed Rejection of Empty `;` Statements

  Repository: ZedPL/zedc
  Module: verify/lean/GrammarPhase2ElidableSemiUnambigSound.lean
  Dependencies: Pure `Init` only (zero external imports, zero axioms beyond `propext`).
  Verification:
    1. `lean --trust=0 -DwarningAsError=true -o /working_dir/out.olean verify/lean/GrammarPhase2ElidableSemiUnambigSound.lean`
    2. `leanchecker --fresh` / axiom audit
-/

namespace GrammarPhase2ElidableSemiUnambigSound

/-! ## 1. Token Alphabet, Expressions, Stratified Phase-2 CST, Canonical AST, and Errors -/

/-- Lexer token alphabet for the Phase-2 statement and expression grammar. -/
inductive Tok where
  | kwIf
  | kwElse
  | kwFor
  | kwIn
  | kwReturn
  | ident (id : Nat)
  | lit (val : Nat)
  | eq
  | semi
  | dot
  | lbrace
  | rbrace
  deriving DecidableEq, Repr

/-- Atomic expression operand (variable reference or natural literal). -/
inductive Atom where
  | var (id : Nat)
  | lit (val : Nat)
  deriving DecidableEq, Repr

/-- Expression-form syntax (RHS of bindings and dot-exposed field assignments).
    Includes value-producing `if ... { ... } else { ... }` and `for x in d { ... }`. -/
inductive Expr where
  | var (id : Nat)
  | lit (val : Nat)
  | ifExpr (cond : Atom) (thenE elseE : Expr)
  | forExpr (binder : Nat) (dom : Atom) (bodyE : Expr)
  deriving DecidableEq, Repr

mutual
  /-- Concrete Syntax Tree (CST) for Phase-2 statements.
      - Non-bound `ifStmt`, `ifElseStmt`, and `forStmt` carry `semiElided : Bool`:
        `true` means the trailing `;` was omitted (canonical Phase-2 form);
        `false` means a single backward-compatible trailing `;` was present.
      - Bound `bindStmt` (`x = rhs;`), dot-exposed `dotBindStmt` (`.f = rhs;`),
        `returnStmt` (`return a;`), and `exprStmt` (`a;`) ALWAYS require a mandatory `;`.
      - Notably, there is NO `emptyStmt` constructor: bare `;` is unrepresentable in valid CSTs. -/
  inductive CstStmt where
    | ifStmt (cond : Atom) (thenB : CstBlock) (semiElided : Bool)
    | ifElseStmt (cond : Atom) (thenB elseB : CstBlock) (semiElided : Bool)
    | forStmt (binder : Nat) (dom : Atom) (body : CstBlock) (semiElided : Bool)
    | bindStmt (lhs : Nat) (rhs : Expr)
    | dotBindStmt (fld : Nat) (rhs : Expr)
    | returnStmt (val : Atom)
    | exprStmt (e : Atom)
    deriving DecidableEq

  /-- Sequence of statements inside a block. -/
  inductive CstBlock where
    | nil
    | cons (hd : CstStmt) (tl : CstBlock)
    deriving DecidableEq
end

mutual
  /-- Canonical AST obtained by erasing the `semiElided` surface token bit on `if`/`for`. -/
  inductive CanonStmt where
    | ifStmt (cond : Atom) (thenB : CanonBlock)
    | ifElseStmt (cond : Atom) (thenB elseB : CanonBlock)
    | forStmt (binder : Nat) (dom : Atom) (body : CanonBlock)
    | bindStmt (lhs : Nat) (rhs : Expr)
    | dotBindStmt (fld : Nat) (rhs : Expr)
    | returnStmt (val : Atom)
    | exprStmt (e : Atom)
    deriving DecidableEq

  /-- Canonical block statement sequence. -/
  inductive CanonBlock where
    | nil
    | cons (hd : CanonStmt) (tl : CanonBlock)
    deriving DecidableEq
end

/-- Structured fail-closed parser diagnostics. -/
inductive ParseErr where
  | emptyStmt
  | missingSemi
  | unexpectedTok
  | unexpectedEof
  | outOfFuel
  deriving DecidableEq, Repr

/-- Deterministic parse outcome carrying either a parsed value and remaining tokens, or an error. -/
inductive ParseRes (α : Type) where
  | ok (val : α) (rest : List Tok)
  | err (e : ParseErr)
  deriving DecidableEq, Repr

/-! ## 2. Token Yield (Unparsing), Erasure, Canonical Formatting, and Fuel Measures -/

def yieldAtom : Atom → List Tok
  | .var id => [.ident id]
  | .lit val => [.lit val]

def yieldExpr : Expr → List Tok
  | .var id => [.ident id]
  | .lit val => [.lit val]
  | .ifExpr c t e =>
      [.kwIf] ++ yieldAtom c ++ [.lbrace] ++ yieldExpr t ++ [.rbrace, .kwElse, .lbrace] ++ yieldExpr e ++ [.rbrace]
  | .forExpr x d b =>
      [.kwFor, .ident x, .kwIn] ++ yieldAtom d ++ [.lbrace] ++ yieldExpr b ++ [.rbrace]

/-- Emits `[]` when the trailing semicolon is elided (`true`), or `[.semi]` when explicit (`false`). -/
def elideSemiTok : Bool → List Tok
  | true => []
  | false => [.semi]

mutual
  def yieldStmt : CstStmt → List Tok
    | .ifStmt c tb elided =>
        [.kwIf] ++ yieldAtom c ++ [.lbrace] ++ yieldBlock tb ++ [.rbrace] ++ elideSemiTok elided
    | .ifElseStmt c tb eb elided =>
        [.kwIf] ++ yieldAtom c ++ [.lbrace] ++ yieldBlock tb ++ [.rbrace, .kwElse, .lbrace] ++
        yieldBlock eb ++ [.rbrace] ++ elideSemiTok elided
    | .forStmt x d b elided =>
        [.kwFor, .ident x, .kwIn] ++ yieldAtom d ++ [.lbrace] ++ yieldBlock b ++ [.rbrace] ++ elideSemiTok elided
    | .bindStmt x rhs => [.ident x, .eq] ++ yieldExpr rhs ++ [.semi]
    | .dotBindStmt f rhs => [.dot, .ident f, .eq] ++ yieldExpr rhs ++ [.semi]
    | .returnStmt a => [.kwReturn] ++ yieldAtom a ++ [.semi]
    | .exprStmt a => yieldAtom a ++ [.semi]

  def yieldBlock : CstBlock → List Tok
    | .nil => []
    | .cons hd tl => yieldStmt hd ++ yieldBlock tl
end

/-- Token yield of a brace-delimited block `{ ... }`. -/
def yieldWrappedBlock (b : CstBlock) : List Tok :=
  [.lbrace] ++ yieldBlock b ++ [.rbrace]

mutual
  /-- Erases the optional-semicolon bit from a CST statement. -/
  def eraseStmt : CstStmt → CanonStmt
    | .ifStmt c tb _ => .ifStmt c (eraseBlock tb)
    | .ifElseStmt c tb eb _ => .ifElseStmt c (eraseBlock tb) (eraseBlock eb)
    | .forStmt x d b _ => .forStmt x d (eraseBlock b)
    | .bindStmt x rhs => .bindStmt x rhs
    | .dotBindStmt f rhs => .dotBindStmt f rhs
    | .returnStmt a => .returnStmt a
    | .exprStmt a => .exprStmt a

  def eraseBlock : CstBlock → CanonBlock
    | .nil => .nil
    | .cons hd tl => .cons (eraseStmt hd) (eraseBlock tl)
end

mutual
  /-- Canonical Phase-2 CST lowering: always elides trailing `;` on non-bound `if`/`for`. -/
  def canonStmt : CanonStmt → CstStmt
    | .ifStmt c tb => .ifStmt c (canonBlock tb) true
    | .ifElseStmt c tb eb => .ifElseStmt c (canonBlock tb) (canonBlock eb) true
    | .forStmt x d b => .forStmt x d (canonBlock b) true
    | .bindStmt x rhs => .bindStmt x rhs
    | .dotBindStmt f rhs => .dotBindStmt f rhs
    | .returnStmt a => .returnStmt a
    | .exprStmt a => .exprStmt a

  def canonBlock : CanonBlock → CstBlock
    | .nil => .nil
    | .cons hd tl => .cons (canonStmt hd) (canonBlock tl)
end

/-- Canonical Phase-2 formatter on CST blocks. -/
def formatBlock (b : CstBlock) : List Tok :=
  yieldBlock (canonBlock (eraseBlock b))

mutual
  /-- Predicate asserting that every non-bound `if`/`for` in a CST omits its trailing `;`. -/
  def isCanonicalStmt : CstStmt → Bool
    | .ifStmt _ tb elided => elided && isCanonicalBlock tb
    | .ifElseStmt _ tb eb elided => elided && isCanonicalBlock tb && isCanonicalBlock eb
    | .forStmt _ _ b elided => elided && isCanonicalBlock b
    | .bindStmt _ _ => true
    | .dotBindStmt _ _ => true
    | .returnStmt _ => true
    | .exprStmt _ => true

  def isCanonicalBlock : CstBlock → Bool
    | .nil => true
    | .cons hd tl => isCanonicalStmt hd && isCanonicalBlock tl
end

/-- Predicate indicating whether a statement ends with a mandatory or explicit `;`. -/
def CstStmt.endsWithSemi : CstStmt → Bool
  | .ifStmt _ _ elided => !elided
  | .ifElseStmt _ _ _ elided => !elided
  | .forStmt _ _ _ elided => !elided
  | .bindStmt _ _ => true
  | .dotBindStmt _ _ => true
  | .returnStmt _ => true
  | .exprStmt _ => true

/-- Structural fuel measures guaranteeing total termination of the recursive-descent parser. -/
def exprFuel : Expr → Nat
  | .var _ | .lit _ => 1
  | .ifExpr _ t e => Nat.max (exprFuel t) (exprFuel e) + 1
  | .forExpr _ _ b => exprFuel b + 1

mutual
  def stmtFuel : CstStmt → Nat
    | .ifStmt _ tb _ => blockFuel tb + 1
    | .ifElseStmt _ tb eb _ => Nat.max (blockFuel tb) (blockFuel eb) + 1
    | .forStmt _ _ b _ => blockFuel b + 1
    | .bindStmt _ rhs => exprFuel rhs + 1
    | .dotBindStmt _ rhs => exprFuel rhs + 1
    | .returnStmt _ => 1
    | .exprStmt _ => 1

  def blockFuel : CstBlock → Nat
    | .nil => 1
    | .cons hd tl => Nat.max (stmtFuel hd) (blockFuel tl) + 1
end

/-! ## 3. Canonical Erasure & Formatting Algebraic Properties -/

mutual
  theorem eraseStmt_canonStmt (s : CanonStmt) : eraseStmt (canonStmt s) = s := by
    cases s with
    | ifStmt c tb => simp [canonStmt, eraseStmt, eraseBlock_canonBlock]
    | ifElseStmt c tb eb => simp [canonStmt, eraseStmt, eraseBlock_canonBlock]
    | forStmt x d b => simp [canonStmt, eraseStmt, eraseBlock_canonBlock]
    | bindStmt x rhs => rfl
    | dotBindStmt f rhs => rfl
    | returnStmt a => rfl
    | exprStmt a => rfl

  theorem eraseBlock_canonBlock (b : CanonBlock) : eraseBlock (canonBlock b) = b := by
    cases b with
    | nil => rfl
    | cons hd tl =>
        simp [canonBlock, eraseBlock, eraseStmt_canonStmt, eraseBlock_canonBlock]
end

mutual
  theorem isCanonicalStmt_canonStmt (s : CanonStmt) : isCanonicalStmt (canonStmt s) = true := by
    cases s with
    | ifStmt c tb => simp [canonStmt, isCanonicalStmt, isCanonicalBlock_canonBlock]
    | ifElseStmt c tb eb => simp [canonStmt, isCanonicalStmt, isCanonicalBlock_canonBlock]
    | forStmt x d b => simp [canonStmt, isCanonicalStmt, isCanonicalBlock_canonBlock]
    | bindStmt _ _ => rfl
    | dotBindStmt _ _ => rfl
    | returnStmt _ => rfl
    | exprStmt _ => rfl

  theorem isCanonicalBlock_canonBlock (b : CanonBlock) : isCanonicalBlock (canonBlock b) = true := by
    cases b with
    | nil => rfl
    | cons hd tl =>
        simp [canonBlock, isCanonicalBlock, isCanonicalStmt_canonStmt, isCanonicalBlock_canonBlock]
end

/-- Canonical formatting is strictly idempotent. -/
theorem formatBlock_idempotent (b : CstBlock) :
    formatBlock (canonBlock (eraseBlock b)) = formatBlock b := by
  simp [formatBlock, eraseBlock_canonBlock]

/-! ## 4. Total Fuel-Indexed Deterministic LL(2) Parser with Explicit Error Classification -/

def bindRes {α β : Type} (r : ParseRes α) (f : α → List Tok → ParseRes β) : ParseRes β :=
  match r with
  | .ok v rest => f v rest
  | .err e => .err e

def expectTok (tok : Tok) (onMismatch : ParseErr := .unexpectedTok) : List Tok → ParseRes Unit
  | t :: rest => if t = tok then .ok () rest else .err onMismatch
  | [] => .err onMismatch

def parseAtom : List Tok → ParseRes Atom
  | .ident id :: rest => .ok (.var id) rest
  | .lit val :: rest => .ok (.lit val) rest
  | [] => .err .unexpectedEof
  | _ :: _ => .err .unexpectedTok

def parseForHead : List Tok → ParseRes (Nat × Atom)
  | .ident x :: .kwIn :: rest =>
      bindRes (parseAtom rest) fun d r1 => .ok (x, d) r1
  | [] => .err .unexpectedEof
  | _ :: _ => .err .unexpectedTok

/-- Consumes at most one optional trailing `;` on a non-bound `if`/`for` statement.
    Returns `semiElided = false` if a single `;` was consumed, or `true` if omitted. -/
def parseElidableSemi : List Tok → Bool × List Tok
  | .semi :: rest => (false, rest)
  | rest => (true, rest)

/-- Total deterministic expression parser. -/
def parseExpr : Nat → List Tok → ParseRes Expr
  | 0, _ => .err .outOfFuel
  | _ + 1, [] => .err .unexpectedEof
  | fuel + 1, t :: rest =>
      match t with
      | .ident id => .ok (.var id) rest
      | .lit val => .ok (.lit val) rest
      | .kwIf =>
          bindRes (parseAtom rest) fun c r1 =>
          bindRes (expectTok .lbrace .unexpectedTok r1) fun _ r2 =>
          bindRes (parseExpr fuel r2) fun te r3 =>
          bindRes (expectTok .rbrace .unexpectedTok r3) fun _ r4 =>
          bindRes (expectTok .kwElse .unexpectedTok r4) fun _ r5 =>
          bindRes (expectTok .lbrace .unexpectedTok r5) fun _ r6 =>
          bindRes (parseExpr fuel r6) fun ee r7 =>
          bindRes (expectTok .rbrace .unexpectedTok r7) fun _ r8 =>
          .ok (.ifExpr c te ee) r8
      | .kwFor =>
          bindRes (parseForHead rest) fun (x, d) r1 =>
          bindRes (expectTok .lbrace .unexpectedTok r1) fun _ r2 =>
          bindRes (parseExpr fuel r2) fun be r3 =>
          bindRes (expectTok .rbrace .unexpectedTok r3) fun _ r4 =>
          .ok (.forExpr x d be) r4
      | _ => .err .unexpectedTok

mutual
  /-- Total deterministic Phase-2 statement parser.
      - Non-bound `if` (with optional `else`) and `for` accept 0 or 1 trailing `;`.
      - Bound `x = expr;`, dot-bind `.f = expr;`, `return a;`, and `a;` require mandatory `;`
        and fail closed with `.err .missingSemi` when `;` is omitted.
      - Leading `.semi` fails closed with `.err .emptyStmt`. -/
  def parseStmt : Nat → List Tok → ParseRes CstStmt
    | 0, _ => .err .outOfFuel
    | _ + 1, [] => .err .unexpectedEof
    | fuel + 1, t :: rest =>
        match t with
        | .semi => .err .emptyStmt
        | .kwIf =>
            bindRes (parseAtom rest) fun c r1 =>
            bindRes (expectTok .lbrace .unexpectedTok r1) fun _ r2 =>
            bindRes (parseBlock fuel r2) fun tb r3 =>
            bindRes (expectTok .rbrace .unexpectedTok r3) fun _ r4 =>
            match r4 with
            | .kwElse :: r5 =>
                bindRes (expectTok .lbrace .unexpectedTok r5) fun _ r6 =>
                bindRes (parseBlock fuel r6) fun eb r7 =>
                bindRes (expectTok .rbrace .unexpectedTok r7) fun _ r8 =>
                let (elided, r9) := parseElidableSemi r8
                .ok (.ifElseStmt c tb eb elided) r9
            | _ =>
                let (elided, r5) := parseElidableSemi r4
                .ok (.ifStmt c tb elided) r5
        | .kwFor =>
            bindRes (parseForHead rest) fun (x, d) r1 =>
            bindRes (expectTok .lbrace .unexpectedTok r1) fun _ r2 =>
            bindRes (parseBlock fuel r2) fun b r3 =>
            bindRes (expectTok .rbrace .unexpectedTok r3) fun _ r4 =>
            let (elided, r5) := parseElidableSemi r4
            .ok (.forStmt x d b elided) r5
        | .ident x =>
            match rest with
            | .eq :: r1 =>
                bindRes (parseExpr fuel r1) fun rhs r2 =>
                bindRes (expectTok .semi .missingSemi r2) fun _ r3 =>
                .ok (.bindStmt x rhs) r3
            | r1 =>
                bindRes (expectTok .semi .missingSemi r1) fun _ r2 =>
                .ok (.exprStmt (.var x)) r2
        | .dot =>
            match rest with
            | .ident f :: .eq :: r1 =>
                bindRes (parseExpr fuel r1) fun rhs r2 =>
                bindRes (expectTok .semi .missingSemi r2) fun _ r3 =>
                .ok (.dotBindStmt f rhs) r3
            | _ => .err .unexpectedTok
        | .kwReturn =>
            bindRes (parseAtom rest) fun a r1 =>
            bindRes (expectTok .semi .missingSemi r1) fun _ r2 =>
            .ok (.returnStmt a) r2
        | .lit v =>
            bindRes (expectTok .semi .missingSemi rest) fun _ r1 =>
            .ok (.exprStmt (.lit v)) r1
        | _ => .err .unexpectedTok

  /-- Total deterministic Phase-2 block body parser.
      Terminates cleanly on `[]` or `.rbrace :: _`; rejects any `.semi` with `.err .emptyStmt`. -/
  def parseBlock : Nat → List Tok → ParseRes CstBlock
    | 0, _ => .err .outOfFuel
    | _ + 1, [] => .ok .nil []
    | _ + 1, .rbrace :: rest => .ok .nil (.rbrace :: rest)
    | _ + 1, .semi :: _ => .err .emptyStmt
    | fuel + 1, t :: rest =>
        bindRes (parseStmt fuel (t :: rest)) fun hd r1 =>
        bindRes (parseBlock fuel r1) fun tl r2 =>
        .ok (.cons hd tl) r2
end

/-- Parses a brace-delimited block `{ ... }` requiring exact closing `}`. -/
def parseWrappedBlock (fuel : Nat) (ts : List Tok) : ParseRes CstBlock :=
  bindRes (expectTok .lbrace .unexpectedTok ts) fun _ r1 =>
  bindRes (parseBlock fuel r1) fun blk r2 =>
  bindRes (expectTok .rbrace .unexpectedTok r2) fun _ r3 =>
  .ok blk r3

/-! ## 5. FIRST / FOLLOW Disjointness Lemmas (LL(2) Non-Overlap Invariants) -/

/-- A token stream is safe to follow an elided `if`/`for` statement iff it does not start
    with `.semi` (which would be consumed as explicit `;`) or `.kwElse` (which would attach
    as an `else` arm to an `if` without `else`). -/
def SafeFollow (ts : List Tok) : Prop :=
  (∀ r, ts ≠ .semi :: r) ∧ (∀ r, ts ≠ .kwElse :: r)

/-- A token stream is a valid block terminator (`[]` or starting with `.rbrace`). -/
def BlockEnd (ts : List Tok) : Prop :=
  ts = [] ∨ ∃ r, ts = .rbrace :: r

theorem safeFollow_nil : SafeFollow [] := by
  exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem safeFollow_rbrace (r : List Tok) : SafeFollow (.rbrace :: r) := by
  exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem safeFollow_of_blockEnd {ts : List Tok} (h : BlockEnd ts) : SafeFollow ts := by
  rcases h with rfl | ⟨r, rfl⟩
  · exact safeFollow_nil
  · exact safeFollow_rbrace r

/-- Every valid statement's token yield starts with a token in
    `{kwIf, kwFor, ident, dot, kwReturn, lit}` — strictly disjoint from
    `{semi, kwElse, rbrace}`! -/
theorem yieldStmt_head_disjoint (s : CstStmt) (rest : List Tok) :
    SafeFollow (yieldStmt s ++ rest) ∧ (∀ r, yieldStmt s ++ rest ≠ .rbrace :: r) ∧
    (yieldStmt s ++ rest ≠ []) := by
  cases s with
  | ifStmt c tb elided =>
      simp only [yieldStmt, List.cons_append, List.nil_append]
      exact ⟨⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩, (fun _ h => by cases h), (fun h => by cases h)⟩
  | ifElseStmt c tb eb elided =>
      simp only [yieldStmt, List.cons_append, List.nil_append]
      exact ⟨⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩, (fun _ h => by cases h), (fun h => by cases h)⟩
  | forStmt x d b elided =>
      simp only [yieldStmt, List.cons_append, List.nil_append]
      exact ⟨⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩, (fun _ h => by cases h), (fun h => by cases h)⟩
  | bindStmt x rhs =>
      simp only [yieldStmt, List.cons_append, List.nil_append]
      exact ⟨⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩, (fun _ h => by cases h), (fun h => by cases h)⟩
  | dotBindStmt f rhs =>
      simp only [yieldStmt, List.cons_append, List.nil_append]
      exact ⟨⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩, (fun _ h => by cases h), (fun h => by cases h)⟩
  | returnStmt a =>
      simp only [yieldStmt, List.cons_append, List.nil_append]
      exact ⟨⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩, (fun _ h => by cases h), (fun h => by cases h)⟩
  | exprStmt a =>
      cases a with
      | var id =>
          simp only [yieldStmt, yieldAtom, List.cons_append, List.nil_append]
          exact ⟨⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩, (fun _ h => by cases h), (fun h => by cases h)⟩
      | lit val =>
          simp only [yieldStmt, yieldAtom, List.cons_append, List.nil_append]
          exact ⟨⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩, (fun _ h => by cases h), (fun h => by cases h)⟩

/-- Any block followed by a valid `BlockEnd` satisfies `SafeFollow`: it can NEVER start
    with `.semi` or `.kwElse`. -/
theorem yieldBlock_safeFollow (b : CstBlock) {rest : List Tok} (hend : BlockEnd rest) :
    SafeFollow (yieldBlock b ++ rest) := by
  cases b with
  | nil =>
      simpa [yieldBlock] using safeFollow_of_blockEnd hend
  | cons hd tl =>
      have h := (yieldStmt_head_disjoint hd (yieldBlock tl ++ rest)).1
      simpa [yieldBlock, List.append_assoc] using h

/-- No valid CST block ever yields a leading `.semi` token. -/
theorem yieldBlock_never_starts_with_semi (b : CstBlock) (r : List Tok) :
    yieldBlock b ≠ .semi :: r := by
  have h := (yieldBlock_safeFollow b (Or.inl rfl)).1 r
  simpa using h

/-! ## 6. Parser Soundness (Exact Token Yield Preservation) -/

theorem expectTok_sound {tok : Tok} {err : ParseErr} {ts rest : List Tok}
    (h : expectTok tok err ts = .ok () rest) : ts = tok :: rest := by
  cases ts with
  | nil => cases h
  | cons t tl =>
      simp [expectTok] at h
      split at h
      · subst_vars; cases h; rfl
      · cases h

theorem parseAtom_sound {ts rest : List Tok} {a : Atom}
    (h : parseAtom ts = .ok a rest) : ts = yieldAtom a ++ rest := by
  cases ts with
  | nil => cases h
  | cons t tl =>
      cases t <;> simp [parseAtom] at h
      · rcases h with ⟨rfl, rfl⟩; rfl
      · rcases h with ⟨rfl, rfl⟩; rfl

theorem parseForHead_sound {ts rest : List Tok} {x : Nat} {d : Atom}
    (h : parseForHead ts = .ok (x, d) rest) : ts = .ident x :: .kwIn :: yieldAtom d ++ rest := by
  cases ts with
  | nil => cases h
  | cons t1 r1 =>
      cases t1 with
      | ident id =>
          cases r1 with
          | nil => simp [parseForHead] at h
          | cons t2 r2 =>
              cases t2 with
              | kwIn =>
                  simp [parseForHead, bindRes] at h
                  cases ha : parseAtom r2 with
                  | err e => simp [ha] at h
                  | ok a r3 =>
                      simp [ha] at h
                      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
                      have hEq := parseAtom_sound ha
                      simp [hEq]
              | kwIf | kwElse | kwFor | kwReturn | ident _ | lit _ | eq | semi | dot | lbrace | rbrace =>
                  simp [parseForHead] at h
      | kwIf | kwElse | kwFor | kwIn | kwReturn | lit _ | eq | semi | dot | lbrace | rbrace =>
          simp [parseForHead] at h

theorem parseElidableSemi_sound (ts : List Tok) :
    ts = elideSemiTok (parseElidableSemi ts).1 ++ (parseElidableSemi ts).2 := by
  cases ts with
  | nil => rfl
  | cons t r =>
      cases t <;> rfl

theorem parseExpr_sound :
    ∀ (fuel : Nat) (ts rest : List Tok) (e : Expr),
      parseExpr fuel ts = .ok e rest → ts = yieldExpr e ++ rest
  | 0, _, _, _, h => by cases h
  | _ + 1, [], _, _, h => by cases h
  | fuel + 1, t :: r0, rest, e, h => by
      cases t with
      | ident id =>
          simp [parseExpr] at h
          rcases h with ⟨rfl, rfl⟩; rfl
      | lit val =>
          simp [parseExpr] at h
          rcases h with ⟨rfl, rfl⟩; rfl
      | kwIf =>
          simp [parseExpr, bindRes] at h
          cases h1 : parseAtom r0 with
          | err _ => simp [h1] at h
          | ok c r1 =>
            simp [h1] at h
            cases h2 : expectTok .lbrace .unexpectedTok r1 with
            | err _ => simp [h2] at h
            | ok _ r2 =>
              simp [h2] at h
              cases h3 : parseExpr fuel r2 with
              | err _ => simp [h3] at h
              | ok te r3 =>
                simp [h3] at h
                cases h4 : expectTok .rbrace .unexpectedTok r3 with
                | err _ => simp [h4] at h
                | ok _ r4 =>
                  simp [h4] at h
                  cases h5 : expectTok .kwElse .unexpectedTok r4 with
                  | err _ => simp [h5] at h
                  | ok _ r5 =>
                    simp [h5] at h
                    cases h6 : expectTok .lbrace .unexpectedTok r5 with
                    | err _ => simp [h6] at h
                    | ok _ r6 =>
                      simp [h6] at h
                      cases h7 : parseExpr fuel r6 with
                      | err _ => simp [h7] at h
                      | ok ee r7 =>
                        simp [h7] at h
                        cases h8 : expectTok .rbrace .unexpectedTok r7 with
                        | err _ => simp [h8] at h
                        | ok _ r8 =>
                          simp [h8] at h
                          rcases h with ⟨rfl, rfl⟩
                          have s1 := parseAtom_sound h1
                          have s2 := expectTok_sound h2
                          have s3 := parseExpr_sound fuel r2 r3 te h3
                          have s4 := expectTok_sound h4
                          have s5 := expectTok_sound h5
                          have s6 := expectTok_sound h6
                          have s7 := parseExpr_sound fuel r6 r7 ee h7
                          have s8 := expectTok_sound h8
                          simp [yieldExpr, s1, s2, s3, s4, s5, s6, s7, s8, List.append_assoc]
      | kwFor =>
          simp [parseExpr, bindRes] at h
          cases h1 : parseForHead r0 with
          | err _ => simp [h1] at h
          | ok p r1 =>
            rcases p with ⟨x, d⟩
            simp [h1] at h
            cases h2 : expectTok .lbrace .unexpectedTok r1 with
            | err _ => simp [h2] at h
            | ok _ r2 =>
              simp [h2] at h
              cases h3 : parseExpr fuel r2 with
              | err _ => simp [h3] at h
              | ok be r3 =>
                simp [h3] at h
                cases h4 : expectTok .rbrace .unexpectedTok r3 with
                | err _ => simp [h4] at h
                | ok _ r4 =>
                  simp [h4] at h
                  rcases h with ⟨rfl, rfl⟩
                  have s1 := parseForHead_sound h1
                  have s2 := expectTok_sound h2
                  have s3 := parseExpr_sound fuel r2 r3 be h3
                  have s4 := expectTok_sound h4
                  simp [yieldExpr, s1, s2, s3, s4, List.append_assoc]
      | kwElse | kwIn | kwReturn | eq | semi | dot | lbrace | rbrace =>
          simp [parseExpr] at h

mutual
  /-- Statement parser soundness: every successful parse reconstructs the exact consumed prefix. -/
  theorem parseStmt_sound :
      ∀ (fuel : Nat) (ts rest : List Tok) (s : CstStmt),
        parseStmt fuel ts = .ok s rest → ts = yieldStmt s ++ rest
    | 0, _, _, _, h => by cases h
    | _ + 1, [], _, _, h => by cases h
    | fuel + 1, t :: r0, rest, s, h => by
        cases t with
        | semi | kwElse | kwIn | eq | lbrace | rbrace =>
            simp [parseStmt] at h
        | kwIf =>
            simp [parseStmt, bindRes] at h
            cases h1 : parseAtom r0 with
            | err _ => simp [h1] at h
            | ok c r1 =>
              simp [h1] at h
              cases h2 : expectTok .lbrace .unexpectedTok r1 with
              | err _ => simp [h2] at h
              | ok _ r2 =>
                simp [h2] at h
                cases h3 : parseBlock fuel r2 with
                | err _ => simp [h3] at h
                | ok tb r3 =>
                  simp [h3] at h
                  cases h4 : expectTok .rbrace .unexpectedTok r3 with
                  | err _ => simp [h4] at h
                  | ok _ r4 =>
                    simp [h4] at h
                    have s1 := parseAtom_sound h1
                    have s2 := expectTok_sound h2
                    have s3 := parseBlock_sound fuel r2 r3 tb h3
                    have s4 := expectTok_sound h4
                    cases r4 with
                    | nil =>
                        simp [parseElidableSemi] at h
                        rcases h with ⟨rfl, rfl⟩
                        simp [yieldStmt, elideSemiTok, s1, s2, s3, s4, List.append_assoc]
                    | cons t4 r4' =>
                        cases t4 with
                        | kwElse =>
                            simp at h
                            cases h6 : expectTok .lbrace .unexpectedTok r4' with
                            | err _ => simp [h6] at h
                            | ok _ r6 =>
                              simp [h6] at h
                              cases h7 : parseBlock fuel r6 with
                              | err _ => simp [h7] at h
                              | ok eb r7 =>
                                simp [h7] at h
                                cases h8 : expectTok .rbrace .unexpectedTok r7 with
                                | err _ => simp [h8] at h
                                | ok _ r8 =>
                                  simp [h8] at h
                                  rcases h with ⟨rfl, rfl⟩
                                  have s6 := expectTok_sound h6
                                  have s7 := parseBlock_sound fuel r6 r7 eb h7
                                  have s8 := expectTok_sound h8
                                  have s9 := parseElidableSemi_sound r8
                                  simp [yieldStmt, s1, s2, s3, s4, s6, s7, s8, List.append_assoc]
                                  exact s9
                        | semi =>
                            simp [parseElidableSemi] at h
                            rcases h with ⟨rfl, rfl⟩
                            simp [yieldStmt, elideSemiTok, s1, s2, s3, s4, List.append_assoc]
                        | kwIf | kwFor | kwIn | kwReturn | ident _ | lit _ | eq | dot | lbrace | rbrace =>
                            simp [parseElidableSemi] at h
                            rcases h with ⟨rfl, rfl⟩
                            simp [yieldStmt, elideSemiTok, s1, s2, s3, s4, List.append_assoc]
        | kwFor =>
            simp [parseStmt, bindRes] at h
            cases h1 : parseForHead r0 with
            | err _ => simp [h1] at h
            | ok p r1 =>
              rcases p with ⟨x, d⟩
              simp [h1] at h
              cases h2 : expectTok .lbrace .unexpectedTok r1 with
              | err _ => simp [h2] at h
              | ok _ r2 =>
                simp [h2] at h
                cases h3 : parseBlock fuel r2 with
                | err _ => simp [h3] at h
                | ok b r3 =>
                  simp [h3] at h
                  cases h4 : expectTok .rbrace .unexpectedTok r3 with
                  | err _ => simp [h4] at h
                  | ok _ r4 =>
                    simp [h4] at h
                    rcases h with ⟨rfl, rfl⟩
                    have s1 := parseForHead_sound h1
                    have s2 := expectTok_sound h2
                    have s3 := parseBlock_sound fuel r2 r3 b h3
                    have s4 := expectTok_sound h4
                    have s5 := parseElidableSemi_sound r4
                    simp [yieldStmt, s1, s2, s3, s4, List.append_assoc]
                    exact s5
        | ident x =>
            cases r0 with
            | nil =>
                simp [parseStmt, bindRes, expectTok] at h
            | cons t1 r1 =>
                cases t1 with
                | eq =>
                    simp [parseStmt, bindRes] at h
                    cases h1 : parseExpr fuel r1 with
                    | err _ => simp [h1] at h
                    | ok rhs r2 =>
                      simp [h1] at h
                      cases h2 : expectTok .semi .missingSemi r2 with
                      | err _ => simp [h2] at h
                      | ok _ r3 =>
                        simp [h2] at h
                        rcases h with ⟨rfl, rfl⟩
                        have s1 := parseExpr_sound fuel r1 r2 rhs h1
                        have s2 := expectTok_sound h2
                        simp [yieldStmt, s1, s2, List.append_assoc]
                | semi =>
                    simp [parseStmt, bindRes, expectTok] at h
                    rcases h with ⟨rfl, rfl⟩
                    rfl
                | kwIf | kwElse | kwFor | kwIn | kwReturn | ident _ | lit _ | dot | lbrace | rbrace =>
                    simp [parseStmt, bindRes, expectTok] at h
        | dot =>
            cases r0 with
            | nil => simp [parseStmt] at h
            | cons t1 r1 =>
              cases t1 with
              | ident f =>
                  cases r1 with
                  | nil => simp [parseStmt] at h
                  | cons t2 r2 =>
                      cases t2 with
                      | eq =>
                          simp [parseStmt, bindRes] at h
                          cases h1 : parseExpr fuel r2 with
                          | err _ => simp [h1] at h
                          | ok rhs r3 =>
                            simp [h1] at h
                            cases h2 : expectTok .semi .missingSemi r3 with
                            | err _ => simp [h2] at h
                            | ok _ r4 =>
                              simp [h2] at h
                              rcases h with ⟨rfl, rfl⟩
                              have s1 := parseExpr_sound fuel r2 r3 rhs h1
                              have s2 := expectTok_sound h2
                              simp [yieldStmt, s1, s2, List.append_assoc]
                      | kwIf | kwElse | kwFor | kwIn | kwReturn | ident _ | lit _ | semi | dot | lbrace | rbrace =>
                          simp [parseStmt] at h
              | kwIf | kwElse | kwFor | kwIn | kwReturn | lit _ | eq | semi | dot | lbrace | rbrace =>
                  simp [parseStmt] at h
        | kwReturn =>
            simp [parseStmt, bindRes] at h
            cases h1 : parseAtom r0 with
            | err _ => simp [h1] at h
            | ok a r1 =>
              simp [h1] at h
              cases h2 : expectTok .semi .missingSemi r1 with
              | err _ => simp [h2] at h
              | ok _ r2 =>
                simp [h2] at h
                rcases h with ⟨rfl, rfl⟩
                have s1 := parseAtom_sound h1
                have s2 := expectTok_sound h2
                simp [yieldStmt, s1, s2, List.append_assoc]
        | lit v =>
            simp [parseStmt, bindRes] at h
            cases h1 : expectTok .semi .missingSemi r0 with
            | err _ => simp [h1] at h
            | ok _ r1 =>
              simp [h1] at h
              rcases h with ⟨rfl, rfl⟩
              have s1 := expectTok_sound h1
              simp [yieldStmt, yieldAtom, s1]

  /-- Block parser soundness: every successful block parse reconstructs the exact consumed prefix. -/
  theorem parseBlock_sound :
      ∀ (fuel : Nat) (ts rest : List Tok) (b : CstBlock),
        parseBlock fuel ts = .ok b rest → ts = yieldBlock b ++ rest
    | 0, _, _, _, h => by cases h
    | _ + 1, [], _, _, h => by
        simp [parseBlock] at h
        rcases h with ⟨rfl, rfl⟩; rfl
    | _ + 1, .rbrace :: r0, _, _, h => by
        simp [parseBlock] at h
        rcases h with ⟨rfl, rfl⟩; rfl
    | _ + 1, .semi :: _, _, _, h => by
        simp [parseBlock] at h
    | fuel + 1, t :: r0, rest, b, h => by
        cases t with
        | rbrace =>
            simp [parseBlock] at h
            rcases h with ⟨rfl, rfl⟩; rfl
        | semi =>
            simp [parseBlock] at h
        | kwIf | kwElse | kwFor | kwIn | kwReturn | ident _ | lit _ | eq | dot | lbrace =>
            simp only [parseBlock, bindRes] at h
            split at h
            · rename_i hd r1 h1
              split at h
              · rename_i tl r2 h2
                cases h
                have s1 := parseStmt_sound fuel _ r1 hd h1
                have s2 := parseBlock_sound fuel r1 rest tl h2
                simp [yieldBlock, s1, s2, List.append_assoc]
              · cases h
            · cases h
end

theorem parseWrappedBlock_sound {fuel : Nat} {ts rest : List Tok} {b : CstBlock}
    (h : parseWrappedBlock fuel ts = .ok b rest) : ts = yieldWrappedBlock b ++ rest := by
  simp [parseWrappedBlock, bindRes] at h
  cases h1 : expectTok .lbrace .unexpectedTok ts with
  | err _ => simp [h1] at h
  | ok _ r1 =>
    simp [h1] at h
    cases h2 : parseBlock fuel r1 with
    | err _ => simp [h2] at h
    | ok blk r2 =>
      simp [h2] at h
      cases h3 : expectTok .rbrace .unexpectedTok r2 with
      | err _ => simp [h3] at h
      | ok _ r3 =>
        simp [h3] at h
        rcases h with ⟨rfl, rfl⟩
        have s1 := expectTok_sound h1
        have s2 := parseBlock_sound fuel r1 r2 blk h2
        have s3 := expectTok_sound h3
        simp [yieldWrappedBlock, s1, s2, s3, List.append_assoc]

/-! ## 7. Completeness (Left-Inverse) and Global Grammar Unambiguity Theorems -/

theorem parseAtom_yield (a : Atom) (rest : List Tok) :
    parseAtom (yieldAtom a ++ rest) = .ok a rest := by
  cases a <;> rfl

theorem parseElidableSemi_true {rest : List Tok} (h : ∀ r, rest ≠ .semi :: r) :
    parseElidableSemi rest = (true, rest) := by
  cases rest with
  | nil => rfl
  | cons t r =>
      cases t with
      | semi => exact absurd rfl (h r)
      | kwIf | kwElse | kwFor | kwIn | kwReturn | ident _ | lit _ | eq | dot | lbrace | rbrace => rfl

theorem parseElidableSemi_false (rest : List Tok) :
    parseElidableSemi (.semi :: rest) = (false, rest) := rfl

theorem parseExpr_yield (e : Expr) :
    ∀ (fuel : Nat) (rest : List Tok), exprFuel e ≤ fuel →
      parseExpr fuel (yieldExpr e ++ rest) = .ok e rest := by
  induction e with
  | var id =>
      intro fuel rest hf
      cases fuel with
      | zero => exact absurd hf (Nat.not_succ_le_zero _)
      | succ f => rfl
  | lit val =>
      intro fuel rest hf
      cases fuel with
      | zero => exact absurd hf (Nat.not_succ_le_zero _)
      | succ f => rfl
  | ifExpr c t e iht ihe =>
      intro fuel rest hf
      cases fuel with
      | zero => exact absurd hf (Nat.not_succ_le_zero _)
      | succ f =>
          simp [exprFuel] at hf
          have ht : exprFuel t ≤ f := Nat.le_trans (Nat.le_max_left _ _) hf
          have he : exprFuel e ≤ f := Nat.le_trans (Nat.le_max_right _ _) hf
          simp [yieldExpr, List.append_assoc, parseExpr, bindRes, parseAtom_yield, expectTok,
                iht f _ ht, ihe f _ he]
  | forExpr x d b ihb =>
      intro fuel rest hf
      cases fuel with
      | zero => exact absurd hf (Nat.not_succ_le_zero _)
      | succ f =>
          simp [exprFuel] at hf
          simp [yieldExpr, List.append_assoc, parseExpr, bindRes, parseForHead, parseAtom_yield,
                expectTok, ihb f _ hf]

mutual
  /-- Completeness (Left-Inverse) for `parseStmt`: for any `s : CstStmt` and any `SafeFollow rest`,
      parsing `yieldStmt s ++ rest` with sufficient fuel recovers the exact CST `s` and `rest`. -/
  theorem parseStmt_yield (s : CstStmt) (fuel : Nat) (rest : List Tok)
      (hf : stmtFuel s ≤ fuel) (hsafe : SafeFollow rest) :
      parseStmt fuel (yieldStmt s ++ rest) = .ok s rest := by
    cases fuel with
    | zero =>
        cases s <;> exact absurd hf (Nat.not_succ_le_zero _)
    | succ f =>
        cases s with
        | ifStmt c tb elided =>
            simp [stmtFuel] at hf
            have htb := parseBlock_yield tb f (.rbrace :: (elideSemiTok elided ++ rest)) hf (Or.inr ⟨_, rfl⟩)
            cases elided with
            | true =>
                simp only [elideSemiTok, List.nil_append] at htb
                simp [yieldStmt, elideSemiTok, List.append_assoc, parseStmt, bindRes,
                      parseAtom_yield, expectTok, htb]
                cases rest with
                | nil => rfl
                | cons t r =>
                    cases t with
                    | kwElse => exact absurd rfl (hsafe.2 r)
                    | semi => exact absurd rfl (hsafe.1 r)
                    | kwIf | kwFor | kwIn | kwReturn | ident _ | lit _ | eq | dot | lbrace | rbrace => rfl
            | false =>
                simp only [elideSemiTok, List.cons_append, List.nil_append] at htb
                simp [yieldStmt, elideSemiTok, List.append_assoc, parseStmt, bindRes,
                      parseAtom_yield, expectTok, htb, parseElidableSemi]
        | ifElseStmt c tb eb elided =>
            simp [stmtFuel] at hf
            have htb_f : blockFuel tb ≤ f := Nat.le_trans (Nat.le_max_left _ _) hf
            have heb_f : blockFuel eb ≤ f := Nat.le_trans (Nat.le_max_right _ _) hf
            have htb := parseBlock_yield tb f
              (.rbrace :: .kwElse :: .lbrace :: (yieldBlock eb ++ (.rbrace :: (elideSemiTok elided ++ rest))))
              htb_f (Or.inr ⟨_, rfl⟩)
            have heb := parseBlock_yield eb f (.rbrace :: (elideSemiTok elided ++ rest)) heb_f (Or.inr ⟨_, rfl⟩)
            cases elided with
            | true =>
                simp only [elideSemiTok, List.nil_append] at htb heb
                simp [yieldStmt, elideSemiTok, List.append_assoc, parseStmt, bindRes,
                      parseAtom_yield, expectTok, htb, heb, parseElidableSemi_true hsafe.1]
            | false =>
                simp only [elideSemiTok, List.cons_append, List.nil_append] at htb heb
                simp [yieldStmt, elideSemiTok, List.append_assoc, parseStmt, bindRes,
                      parseAtom_yield, expectTok, htb, heb, parseElidableSemi]
        | forStmt x d b elided =>
            simp [stmtFuel] at hf
            have hb := parseBlock_yield b f (.rbrace :: (elideSemiTok elided ++ rest)) hf (Or.inr ⟨_, rfl⟩)
            cases elided with
            | true =>
                simp only [elideSemiTok, List.nil_append] at hb
                simp [yieldStmt, elideSemiTok, List.append_assoc, parseStmt, bindRes,
                      parseForHead, parseAtom_yield, expectTok, hb, parseElidableSemi_true hsafe.1]
            | false =>
                simp only [elideSemiTok, List.cons_append, List.nil_append] at hb
                simp [yieldStmt, elideSemiTok, List.append_assoc, parseStmt, bindRes,
                      parseForHead, parseAtom_yield, expectTok, hb, parseElidableSemi]
        | bindStmt x rhs =>
            simp [stmtFuel] at hf
            have he := parseExpr_yield rhs f (.semi :: rest) hf
            simp [yieldStmt, List.append_assoc, parseStmt, bindRes, he, expectTok]
        | dotBindStmt f_id rhs =>
            simp [stmtFuel] at hf
            have he := parseExpr_yield rhs f (.semi :: rest) hf
            simp [yieldStmt, List.append_assoc, parseStmt, bindRes, he, expectTok]
        | returnStmt a =>
            simp [yieldStmt, List.append_assoc, parseStmt, bindRes, parseAtom_yield, expectTok]
        | exprStmt a =>
            cases a with
            | var id =>
                simp [yieldStmt, yieldAtom, parseStmt, bindRes, expectTok]
            | lit val =>
                simp [yieldStmt, yieldAtom, parseStmt, bindRes, expectTok]

  /-- Completeness (Left-Inverse) for `parseBlock`: for any `b : CstBlock` and `BlockEnd rest`,
      parsing `yieldBlock b ++ rest` with `fuel >= blockFuel b` recovers `b` and `rest` uniquely. -/
  theorem parseBlock_yield (b : CstBlock) (fuel : Nat) (rest : List Tok)
      (hf : blockFuel b ≤ fuel) (hend : BlockEnd rest) :
      parseBlock fuel (yieldBlock b ++ rest) = .ok b rest := by
    cases fuel with
    | zero =>
        cases b <;> exact absurd hf (Nat.not_succ_le_zero _)
    | succ f =>
        cases b with
        | nil =>
            rcases hend with rfl | ⟨r, rfl⟩
            · rfl
            · rfl
        | cons hd tl =>
            simp [blockFuel] at hf
            have hhd_f : stmtFuel hd ≤ f := Nat.le_trans (Nat.le_max_left _ _) hf
            have htl_f : blockFuel tl ≤ f := Nat.le_trans (Nat.le_max_right _ _) hf
            have hsafe_tl : SafeFollow (yieldBlock tl ++ rest) := yieldBlock_safeFollow tl hend
            have hhd := parseStmt_yield hd f (yieldBlock tl ++ rest) hhd_f hsafe_tl
            have htl := parseBlock_yield tl f rest htl_f hend
            have hdisj := yieldStmt_head_disjoint hd (yieldBlock tl ++ rest)
            cases hts : yieldStmt hd ++ (yieldBlock tl ++ rest) with
            | nil => exact absurd hts hdisj.2.2
            | cons t0 r0 =>
                have hne_semi : t0 ≠ .semi := fun h => by subst h; exact hdisj.1.1 r0 hts
                have hne_rbrace : t0 ≠ .rbrace := fun h => by subst h; exact hdisj.2.1 r0 hts
                have hhd' : parseStmt f (t0 :: r0) = .ok hd (yieldBlock tl ++ rest) := by
                  simpa [hts] using hhd
                have hgoal : parseBlock (f + 1) (t0 :: r0) = .ok (.cons hd tl) rest := by
                  cases t0 with
                  | semi => exact absurd rfl hne_semi
                  | rbrace => exact absurd rfl hne_rbrace
                  | kwIf | kwElse | kwFor | kwIn | kwReturn | ident _ | lit _ | eq | dot | lbrace =>
                      simp [parseBlock, bindRes, hhd', htl]
                simpa [yieldBlock, List.append_assoc, hts] using hgoal
end

/-- Completeness for brace-delimited blocks `{ ... }`. -/
theorem parseWrappedBlock_yield (b : CstBlock) (fuel : Nat) (rest : List Tok)
    (hf : blockFuel b ≤ fuel) :
    parseWrappedBlock fuel (yieldWrappedBlock b ++ rest) = .ok b rest := by
  have hb := parseBlock_yield b fuel (.rbrace :: rest) hf (Or.inr ⟨rest, rfl⟩)
  simp [yieldWrappedBlock, List.append_assoc, parseWrappedBlock, bindRes, expectTok, hb]

/-- **Main Unambiguity Theorem (Block Level)**:
    The Phase-2 grammar with elidable semicolons on non-bound `if`/`for` is globally unambiguous:
    identical token yields imply identical concrete syntax trees (`CstBlock`). -/
theorem yieldBlock_injective (b1 b2 : CstBlock) (h : yieldBlock b1 = yieldBlock b2) :
    b1 = b2 := by
  let fuel := Nat.max (blockFuel b1) (blockFuel b2)
  have h1 := parseBlock_yield b1 fuel [] (Nat.le_max_left _ _) (Or.inl rfl)
  have h2 := parseBlock_yield b2 fuel [] (Nat.le_max_right _ _) (Or.inl rfl)
  simp only [List.append_nil] at h1 h2
  rw [h] at h1
  rw [h1] at h2
  cases h2
  rfl

/-- **Main Unambiguity Theorem (Wrapped Block Level)**:
    Identical `{ ... }` token streams imply identical concrete syntax trees. -/
theorem yieldWrappedBlock_injective (b1 b2 : CstBlock)
    (h : yieldWrappedBlock b1 = yieldWrappedBlock b2) : b1 = b2 := by
  let fuel := Nat.max (blockFuel b1) (blockFuel b2)
  have h1 := parseWrappedBlock_yield b1 fuel [] (Nat.le_max_left _ _)
  have h2 := parseWrappedBlock_yield b2 fuel [] (Nat.le_max_right _ _)
  simp only [List.append_nil] at h1 h2
  rw [h] at h1
  rw [h1] at h2
  cases h2
  rfl

/-- **Canonical Formatter Roundtrip Theorem**:
    Formatting any CST block `b` produces a token stream that parses back into a canonical CST
    with the exact same erased canonical AST and zero unnecessary trailing semicolons. -/
theorem formatBlock_roundtrip (b : CstBlock) :
    ∃ cb : CstBlock,
      parseBlock (blockFuel cb) (formatBlock b) = .ok cb [] ∧
      eraseBlock cb = eraseBlock b ∧
      isCanonicalBlock cb = true := by
  refine ⟨canonBlock (eraseBlock b), ?_, ?_, ?_⟩
  · have h := parseBlock_yield (canonBlock (eraseBlock b)) (blockFuel (canonBlock (eraseBlock b)))
      [] (Nat.le_refl _) (Or.inl rfl)
    simpa [formatBlock] using h
  · exact eraseBlock_canonBlock (eraseBlock b)
  · exact isCanonicalBlock_canonBlock (eraseBlock b)

/-! ## 8. Empty Semicolon Rejection (`E_EMPTY_STMT`) & Mandatory Semicolon Enforcement -/

/-- A leading bare `;` in any block is ALWAYS rejected with `.err .emptyStmt`. -/
theorem parseBlock_rejects_leading_semi (fuel : Nat) (rest : List Tok) :
    parseBlock (fuel + 1) (.semi :: rest) = .err .emptyStmt := rfl

/-- A leading bare `;` immediately after `{` is ALWAYS rejected with `.err .emptyStmt`. -/
theorem parseWrappedBlock_rejects_leading_semi (fuel : Nat) (rest : List Tok) :
    parseWrappedBlock (fuel + 1) (.lbrace :: .semi :: rest) = .err .emptyStmt := rfl

/-- Double semicolon `;;` after any statement that already ends with `;` (including non-bound
    `if`/`for` with explicit `;`, `bindStmt`, `dotBindStmt`, `returnStmt`, `exprStmt`)
    is ALWAYS rejected with `.err .emptyStmt`. -/
theorem parseBlock_rejects_stray_semi_after_stmt (s : CstStmt) (fuel : Nat) (rest : List Tok)
    (hs : s.endsWithSemi = true) (hf : stmtFuel s ≤ fuel) :
    parseBlock (fuel + 1) (yieldStmt s ++ (.semi :: rest)) = .err .emptyStmt := by
  have hstmt : parseStmt fuel (yieldStmt s ++ (.semi :: rest)) = .ok s (.semi :: rest) := by
    cases fuel with
    | zero =>
        cases s <;> exact absurd hf (Nat.not_succ_le_zero _)
    | succ f =>
        cases s with
        | ifStmt c tb elided =>
            cases elided with
            | true => simp [CstStmt.endsWithSemi] at hs
            | false =>
                simp [stmtFuel] at hf
                have htb := parseBlock_yield tb f (.rbrace :: .semi :: .semi :: rest) hf (Or.inr ⟨_, rfl⟩)
                simp [yieldStmt, elideSemiTok, List.append_assoc, parseStmt, bindRes,
                      parseAtom_yield, expectTok, htb, parseElidableSemi]
        | ifElseStmt c tb eb elided =>
            cases elided with
            | true => simp [CstStmt.endsWithSemi] at hs
            | false =>
                simp [stmtFuel] at hf
                have htb := parseBlock_yield tb f
                  (.rbrace :: .kwElse :: .lbrace :: (yieldBlock eb ++ (.rbrace :: .semi :: .semi :: rest)))
                  (Nat.le_trans (Nat.le_max_left _ _) hf) (Or.inr ⟨_, rfl⟩)
                have heb := parseBlock_yield eb f (.rbrace :: .semi :: .semi :: rest)
                  (Nat.le_trans (Nat.le_max_right _ _) hf) (Or.inr ⟨_, rfl⟩)
                simp [yieldStmt, elideSemiTok, List.append_assoc, parseStmt, bindRes,
                      parseAtom_yield, expectTok, htb, heb, parseElidableSemi]
        | forStmt x d b elided =>
            cases elided with
            | true => simp [CstStmt.endsWithSemi] at hs
            | false =>
                simp [stmtFuel] at hf
                have hb := parseBlock_yield b f (.rbrace :: .semi :: .semi :: rest) hf (Or.inr ⟨_, rfl⟩)
                simp [yieldStmt, elideSemiTok, List.append_assoc, parseStmt, bindRes,
                      parseForHead, parseAtom_yield, expectTok, hb, parseElidableSemi]
        | bindStmt x rhs =>
            simp [stmtFuel] at hf
            have he := parseExpr_yield rhs f (.semi :: .semi :: rest) hf
            simp [yieldStmt, List.append_assoc, parseStmt, bindRes, he, expectTok]
        | dotBindStmt f_id rhs =>
            simp [stmtFuel] at hf
            have he := parseExpr_yield rhs f (.semi :: .semi :: rest) hf
            simp [yieldStmt, List.append_assoc, parseStmt, bindRes, he, expectTok]
        | returnStmt a =>
            simp [yieldStmt, List.append_assoc, parseStmt, bindRes, parseAtom_yield, expectTok]
        | exprStmt a =>
            cases a with
            | var id => simp [yieldStmt, yieldAtom, parseStmt, bindRes, expectTok]
            | lit val => simp [yieldStmt, yieldAtom, parseStmt, bindRes, expectTok]
  have hdisj := yieldStmt_head_disjoint s (.semi :: rest)
  cases hts : yieldStmt s ++ (.semi :: rest) with
  | nil => exact absurd hts hdisj.2.2
  | cons t0 r0 =>
      have hne_semi : t0 ≠ .semi := fun h => by subst h; exact hdisj.1.1 r0 hts
      have hne_rbrace : t0 ≠ .rbrace := fun h => by subst h; exact hdisj.2.1 r0 hts
      have hstmt' : parseStmt fuel (t0 :: r0) = .ok s (.semi :: rest) := by simpa [hts] using hstmt
      cases fuel with
      | zero =>
          cases s <;> exact absurd hf (Nat.not_succ_le_zero _)
      | succ f =>
          cases t0 with
          | semi => exact absurd rfl hne_semi
          | rbrace => exact absurd rfl hne_rbrace
          | kwIf | kwElse | kwFor | kwIn | kwReturn | ident _ | lit _ | eq | dot | lbrace =>
              simp [parseBlock, bindRes, hstmt']

/-- Omitting the mandatory `;` after a bound expression statement `x = rhs` (including bound `if`/`for`)
    followed by any non-semicolon token fails closed with `.err .missingSemi`. -/
theorem parseStmt_rejects_bind_without_semi (x : Nat) (rhs : Expr) (fuel : Nat) (rest : List Tok)
    (hf : exprFuel rhs ≤ fuel) (hnoSemi : ∀ r, rest ≠ .semi :: r) :
    parseStmt (fuel + 1) (.ident x :: .eq :: (yieldExpr rhs ++ rest)) = .err .missingSemi := by
  have he := parseExpr_yield rhs fuel rest hf
  simp [parseStmt, bindRes, he]
  cases rest with
  | nil => rfl
  | cons t r =>
      cases t with
      | semi => exact absurd rfl (hnoSemi r)
      | kwIf | kwElse | kwFor | kwIn | kwReturn | ident _ | lit _ | eq | dot | lbrace | rbrace =>
          simp [expectTok]

/-- Omitting the mandatory `;` after a dot-exposed field binding `.f = rhs`
    followed by any non-semicolon token fails closed with `.err .missingSemi`. -/
theorem parseStmt_rejects_dotBind_without_semi (f_id : Nat) (rhs : Expr) (fuel : Nat) (rest : List Tok)
    (hf : exprFuel rhs ≤ fuel) (hnoSemi : ∀ r, rest ≠ .semi :: r) :
    parseStmt (fuel + 1) (.dot :: .ident f_id :: .eq :: (yieldExpr rhs ++ rest)) = .err .missingSemi := by
  have he := parseExpr_yield rhs fuel rest hf
  simp [parseStmt, bindRes, he]
  cases rest with
  | nil => rfl
  | cons t r =>
      cases t with
      | semi => exact absurd rfl (hnoSemi r)
      | kwIf | kwElse | kwFor | kwIn | kwReturn | ident _ | lit _ | eq | dot | lbrace | rbrace =>
          simp [expectTok]

/-! ## 9. Operational Semantics & Semantic Preservation Across Semicolon Elision -/

/-- Execution state: local variable store, dot-exposed block field store, and optional return value. -/
structure ExecState where
  vars : Nat → Nat
  fields : Nat → Nat
  ret : Option Nat

def ExecState.setVar (st : ExecState) (x v : Nat) : ExecState :=
  { st with vars := fun k => if k = x then v else st.vars k }

def ExecState.setField (st : ExecState) (f v : Nat) : ExecState :=
  { st with fields := fun k => if k = f then v else st.fields k }

def evalAtom (st : ExecState) : Atom → Nat
  | .var id => st.vars id
  | .lit val => val

/-- Deterministic big-step expression evaluator (bounded `for` iterates `dom` times accumulating body). -/
def evalExpr (st : ExecState) : Expr → Nat
  | .var id => st.vars id
  | .lit val => val
  | .ifExpr c t e => if evalAtom st c ≠ 0 then evalExpr st t else evalExpr st e
  | .forExpr x d b =>
      let rec loop (n acc : Nat) : Nat :=
        match n with
        | 0 => acc
        | k + 1 => loop k (acc + evalExpr (st.setVar x k) b)
      loop (evalAtom st d) 0

/-- Bounded loop combinator shared by CST and canonical AST evaluators. -/
def evalForLoop (step : Nat → ExecState → ExecState) : Nat → ExecState → ExecState
  | 0, st => st
  | k + 1, st =>
      match st.ret with
      | some _ => st
      | none => evalForLoop step k (step k st)

theorem evalForLoop_congr {f g : Nat → ExecState → ExecState}
    (h : ∀ k st, f k st = g k st) :
    ∀ n st, evalForLoop f n st = evalForLoop g n st
  | 0, _ => rfl
  | k + 1, st => by
      simp [evalForLoop]
      cases st.ret with
      | some _ => rfl
      | none =>
          simp [h k st, evalForLoop_congr h k (g k st)]

mutual
  /-- Direct big-step evaluator on `CstStmt` (independent of `eraseStmt`). -/
  def evalCstStmt (st : ExecState) : CstStmt → ExecState
    | .ifStmt c tb _ =>
        if evalAtom st c ≠ 0 then evalCstBlock st tb else st
    | .ifElseStmt c tb eb _ =>
        if evalAtom st c ≠ 0 then evalCstBlock st tb else evalCstBlock st eb
    | .forStmt x d b _ =>
        evalForLoop (fun k s => evalCstBlock (s.setVar x k) b) (evalAtom st d) st
    | .bindStmt x rhs =>
        st.setVar x (evalExpr st rhs)
    | .dotBindStmt f rhs =>
        st.setField f (evalExpr st rhs)
    | .returnStmt a =>
        { st with ret := some (evalAtom st a) }
    | .exprStmt _ => st

  def evalCstBlock (st : ExecState) : CstBlock → ExecState
    | .nil => st
    | .cons hd tl =>
        match st.ret with
        | some _ => st
        | none => evalCstBlock (evalCstStmt st hd) tl
end

mutual
  /-- Big-step evaluator on canonical AST `CanonStmt`. -/
  def evalCanonStmt (st : ExecState) : CanonStmt → ExecState
    | .ifStmt c tb =>
        if evalAtom st c ≠ 0 then evalCanonBlock st tb else st
    | .ifElseStmt c tb eb =>
        if evalAtom st c ≠ 0 then evalCanonBlock st tb else evalCanonBlock st eb
    | .forStmt x d b =>
        evalForLoop (fun k s => evalCanonBlock (s.setVar x k) b) (evalAtom st d) st
    | .bindStmt x rhs =>
        st.setVar x (evalExpr st rhs)
    | .dotBindStmt f rhs =>
        st.setField f (evalExpr st rhs)
    | .returnStmt a =>
        { st with ret := some (evalAtom st a) }
    | .exprStmt _ => st

  def evalCanonBlock (st : ExecState) : CanonBlock → ExecState
    | .nil => st
    | .cons hd tl =>
        match st.ret with
        | some _ => st
        | none => evalCanonBlock (evalCanonStmt st hd) tl
end

mutual
  /-- Direct CST evaluation is extensionally identical to erased canonical AST evaluation. -/
  theorem evalCstStmt_eq_evalCanonStmt (s : CstStmt) (st : ExecState) :
      evalCstStmt st s = evalCanonStmt st (eraseStmt s) := by
    cases s with
    | ifStmt c tb elided =>
        simp [evalCstStmt, evalCanonStmt, eraseStmt, evalCstBlock_eq_evalCanonBlock]
    | ifElseStmt c tb eb elided =>
        simp [evalCstStmt, evalCanonStmt, eraseStmt, evalCstBlock_eq_evalCanonBlock]
    | forStmt x d b elided =>
        simp only [evalCstStmt, evalCanonStmt, eraseStmt]
        exact evalForLoop_congr (fun k s => evalCstBlock_eq_evalCanonBlock b (s.setVar x k)) (evalAtom st d) st
    | bindStmt _ _ => rfl
    | dotBindStmt _ _ => rfl
    | returnStmt _ => rfl
    | exprStmt _ => rfl

  theorem evalCstBlock_eq_evalCanonBlock (b : CstBlock) (st : ExecState) :
      evalCstBlock st b = evalCanonBlock st (eraseBlock b) := by
    cases b with
    | nil => rfl
    | cons hd tl =>
        simp [evalCstBlock, evalCanonBlock, eraseBlock]
        cases st.ret with
        | some _ => rfl
        | none =>
            simp [evalCstStmt_eq_evalCanonStmt, evalCstBlock_eq_evalCanonBlock]
end

/-- **Semicolon Elision Semantic Preservation Theorem**:
    Two CST blocks with identical erased canonical ASTs (differing only in whether trailing `;`
    was elided on non-bound `if`/`for` statements) have identical operational semantics. -/
theorem elide_semi_preserves_semantics (b1 b2 : CstBlock) (st : ExecState)
    (h : eraseBlock b1 = eraseBlock b2) :
    evalCstBlock st b1 = evalCstBlock st b2 := by
  rw [evalCstBlock_eq_evalCanonBlock, evalCstBlock_eq_evalCanonBlock, h]

/-- **End-to-End Parse-Format-Reparse-Eval Soundness Theorem**:
    Formatting any CST block `b` into canonical Phase-2 syntax (omitting trailing `;` on all
    non-bound `if`/`for` statements), re-parsing it, and evaluating produces the exact same
    runtime `ExecState` as evaluating `b` directly. -/
theorem e2e_parse_format_eval_sound (b : CstBlock) (st : ExecState) :
    ∃ cb : CstBlock,
      parseBlock (blockFuel cb) (formatBlock b) = .ok cb [] ∧
      isCanonicalBlock cb = true ∧
      evalCstBlock st cb = evalCstBlock st b := by
  rcases formatBlock_roundtrip b with ⟨cb, hparse, herase, hcanon⟩
  exact ⟨cb, hparse, hcanon, elide_semi_preserves_semantics cb b st herase⟩

/-! ## 10. Executable Counterexample & Refutation Theorems via `decide` -/

/-- Sample 1: Non-bound `if` without trailing `;` followed by `x = 1;` parses cleanly. -/
def exIfNoSemiTokens : List Tok :=
  [.lbrace, .kwIf, .ident 0, .lbrace, .ident 1, .eq, .lit 10, .semi, .rbrace,
   .ident 2, .eq, .lit 1, .semi, .rbrace]

def exIfNoSemiCst : CstBlock :=
  .cons (.ifStmt (.var 0) (.cons (.bindStmt 1 (.lit 10)) .nil) true)
    (.cons (.bindStmt 2 (.lit 1)) .nil)

theorem ex_if_no_semi_parses :
    parseWrappedBlock 10 exIfNoSemiTokens = .ok exIfNoSemiCst [] := by decide

/-- Sample 2: Non-bound `if ... else ...` without trailing `;` followed by dot-exposed `.f = 2;`
    parses unambiguously without confusing `.f = 2;` as a postfix continuation. -/
def exIfElseThenDotBindTokens : List Tok :=
  [.lbrace, .kwIf, .ident 0, .lbrace, .ident 1, .eq, .lit 1, .semi, .rbrace,
   .kwElse, .lbrace, .ident 1, .eq, .lit 2, .semi, .rbrace,
   .dot, .ident 5, .eq, .lit 99, .semi, .rbrace]

def exIfElseThenDotBindCst : CstBlock :=
  .cons (.ifElseStmt (.var 0) (.cons (.bindStmt 1 (.lit 1)) .nil)
          (.cons (.bindStmt 1 (.lit 2)) .nil) true)
    (.cons (.dotBindStmt 5 (.lit 99)) .nil)

theorem ex_if_else_then_dot_bind_parses :
    parseWrappedBlock 10 exIfElseThenDotBindTokens = .ok exIfElseThenDotBindCst [] := by decide

/-- Sample 3: Non-bound `for` without trailing `;` followed by `return x;` parses cleanly. -/
def exForNoSemiTokens : List Tok :=
  [.lbrace, .kwFor, .ident 0, .kwIn, .lit 3, .lbrace, .ident 1, .eq, .ident 0, .semi, .rbrace,
   .kwReturn, .ident 1, .semi, .rbrace]

def exForNoSemiCst : CstBlock :=
  .cons (.forStmt 0 (.lit 3) (.cons (.bindStmt 1 (.var 0)) .nil) true)
    (.cons (.returnStmt (.var 1)) .nil)

theorem ex_for_no_semi_parses :
    parseWrappedBlock 10 exForNoSemiTokens = .ok exForNoSemiCst [] := by decide

/-- Sample 4: Backward-compatible single `;` on non-bound `if` parses with `semiElided = false`
    and erases to the EXACT same canonical AST as the elided form, while having a distinct token yield. -/
def exIfWithSemiTokens : List Tok :=
  [.lbrace, .kwIf, .ident 0, .lbrace, .ident 1, .eq, .lit 10, .semi, .rbrace, .semi,
   .ident 2, .eq, .lit 1, .semi, .rbrace]

def exIfWithSemiCst : CstBlock :=
  .cons (.ifStmt (.var 0) (.cons (.bindStmt 1 (.lit 10)) .nil) false)
    (.cons (.bindStmt 2 (.lit 1)) .nil)

theorem ex_if_with_semi_compat_and_canon_equiv :
    parseWrappedBlock 10 exIfWithSemiTokens = .ok exIfWithSemiCst [] ∧
    eraseBlock exIfWithSemiCst = eraseBlock exIfNoSemiCst ∧
    yieldBlock exIfWithSemiCst ≠ yieldBlock exIfNoSemiCst ∧
    formatBlock exIfWithSemiCst = yieldBlock exIfNoSemiCst := by decide

/-- Refutation 1: Bare empty statement `{ ; }` is rejected with `.err .emptyStmt`. -/
theorem refutation_bare_empty_semi :
    parseWrappedBlock 10 [.lbrace, .semi, .rbrace] = .err .emptyStmt := by decide

/-- Refutation 2: Double semicolon after non-bound `if`: `{ if x { y = 1; };; }`
    is rejected with `.err .emptyStmt`. -/
theorem refutation_double_semi_after_if :
    parseWrappedBlock 10
      [.lbrace, .kwIf, .ident 0, .lbrace, .ident 1, .eq, .lit 1, .semi, .rbrace,
       .semi, .semi, .rbrace] = .err .emptyStmt := by decide

/-- Refutation 3: Double semicolon after non-bound `for`: `{ for i in 2 { y = 1; };; }`
    is rejected with `.err .emptyStmt`. -/
theorem refutation_double_semi_after_for :
    parseWrappedBlock 10
      [.lbrace, .kwFor, .ident 0, .kwIn, .lit 2, .lbrace, .ident 1, .eq, .lit 1, .semi, .rbrace,
       .semi, .semi, .rbrace] = .err .emptyStmt := by decide

/-- Refutation 4: Double semicolon after a binding `{ x = 1;; }` is rejected with `.err .emptyStmt`. -/
theorem refutation_double_semi_after_bind :
    parseWrappedBlock 10 [.lbrace, .ident 0, .eq, .lit 1, .semi, .semi, .rbrace] =
      .err .emptyStmt := by decide

/-- Refutation 5: Bound `if` expression without trailing `;` (`{ x = if c { 1 } else { 2 } y = 3; }`)
    is rejected with `.err .missingSemi`. -/
theorem refutation_bound_if_missing_semi :
    parseWrappedBlock 10
      [.lbrace, .ident 0, .eq, .kwIf, .ident 1, .lbrace, .lit 1, .rbrace,
       .kwElse, .lbrace, .lit 2, .rbrace, .ident 2, .eq, .lit 3, .semi, .rbrace] =
      .err .missingSemi := by decide

/-- Refutation 6: Bound `for` expression without trailing `;` (`{ x = for i in 2 { 1 } y = 3; }`)
    is rejected with `.err .missingSemi`. -/
theorem refutation_bound_for_missing_semi :
    parseWrappedBlock 10
      [.lbrace, .ident 0, .eq, .kwFor, .ident 1, .kwIn, .lit 2, .lbrace, .lit 1, .rbrace,
       .ident 2, .eq, .lit 3, .semi, .rbrace] =
      .err .missingSemi := by decide

/-- Refutation 7: Dot-exposed field binding without trailing `;` (`{ .f = 1 x = 2; }`)
    is rejected with `.err .missingSemi`. -/
theorem refutation_dot_bind_missing_semi :
    parseWrappedBlock 10
      [.lbrace, .dot, .ident 0, .eq, .lit 1, .ident 1, .eq, .lit 2, .semi, .rbrace] =
      .err .missingSemi := by decide

/-- Refutation 8: `return` statement without trailing `;` (`{ return 1 x = 2; }`)
    is rejected with `.err .missingSemi`. -/
theorem refutation_return_missing_semi :
    parseWrappedBlock 10
      [.lbrace, .kwReturn, .lit 1, .ident 0, .eq, .lit 2, .semi, .rbrace] =
      .err .missingSemi := by decide

/-- Concrete operational semantics verification: elided and explicit-semi `if` blocks produce
    identical final variable values and return state. -/
def emptyExecState : ExecState := { vars := fun _ => 0, fields := fun _ => 0, ret := none }

theorem ex_eval_elided_vs_explicit_if :
    (evalCstBlock (emptyExecState.setVar 0 1) exIfNoSemiCst).vars 1 = 10 ∧
    (evalCstBlock (emptyExecState.setVar 0 1) exIfWithSemiCst).vars 1 = 10 ∧
    (evalCstBlock (emptyExecState.setVar 0 1) exIfNoSemiCst).vars 2 = 1 ∧
    (evalCstBlock (emptyExecState.setVar 0 1) exIfWithSemiCst).vars 2 = 1 := by
  simp [exIfNoSemiCst, exIfWithSemiCst, evalCstBlock, evalCstStmt, evalExpr, evalAtom,
        emptyExecState, ExecState.setVar]

end GrammarPhase2ElidableSemiUnambigSound
