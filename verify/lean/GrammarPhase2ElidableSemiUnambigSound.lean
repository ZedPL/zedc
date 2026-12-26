/-
  Zero-Trust Lean 4.36.0 Formal Soundness & Unambiguity Proofs (Final v0.9.1 Rule):
  Strict No-Semicolon Termination of Non-Bound `if` / `for` Statements,
  Mandatory Semicolons on Bound/Expression Forms, and Fail-Closed `E_SYN_EMPTY_STMT`
  Rejection of Any Trailing or Stray `;`

  Repository: ZedPL/zedc
  Module: verify/lean/GrammarPhase2ElidableSemiUnambigSound.lean
  Dependencies: Pure `Init` only (zero external imports, zero axioms beyond standard kernel).
  Verification:
    1. `lean --trust=0 -DwarningAsError=true verify/lean/GrammarPhase2ElidableSemiUnambigSound.lean`
    2. `bash scripts/check_lean_proofs.sh verify/lean/GrammarPhase2ElidableSemiUnambigSound.lean`
-/

namespace GrammarPhase2ElidableSemiUnambigSound

/-! ## 1. Token Alphabet, Expressions, Stratified v0.9.1 AST, and Diagnostics -/

/-- Lexer token alphabet for the v0.9.1 statement and expression grammar. -/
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
  deriving DecidableEq

/-- Atomic expression operand (variable reference or natural literal). -/
inductive Atom where
  | var (id : Nat)
  | lit (val : Nat)
  deriving DecidableEq

/-- Expression-form syntax (RHS of bindings and dot-exposed field assignments).
    Includes value-producing `if ... { ... } else { ... }` and `for x in d { ... }`. -/
inductive Expr where
  | var (id : Nat)
  | lit (val : Nat)
  | ifExpr (cond : Atom) (thenE elseE : Expr)
  | forExpr (binder : Nat) (dom : Atom) (bodyE : Expr)
  deriving DecidableEq

mutual
  /-- Concrete/Canonical Syntax Tree for v0.9.1 statements:
      - Non-bound `ifStmt`, `ifElseStmt`, and `forStmt` terminate strictly at `}` with NO trailing `;`.
      - Any trailing `;` after non-bound `if`/`for` (or any stray `;`) is FORBIDDEN (`E_SYN_EMPTY_STMT`).
      - Bound `bindStmt` (`x = rhs;`), dot-exposed `dotBindStmt` (`.f = rhs;`),
        `returnStmt` (`return a;`), and `exprStmt` (`a;`) ALWAYS require a mandatory `;`.
      - There is NO `emptyStmt` constructor: bare `;` is unrepresentable in valid ASTs. -/
  inductive CstStmt where
    | ifStmt (cond : Atom) (thenB : CstBlock)
    | ifElseStmt (cond : Atom) (thenB elseB : CstBlock)
    | forStmt (binder : Nat) (dom : Atom) (body : CstBlock)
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

/-- Structured fail-closed parser diagnostics (`emptyStmt` models `E_SYN_EMPTY_STMT`). -/
inductive ParseErr where
  | emptyStmt
  | missingSemi
  | unexpectedTok
  | unexpectedEof
  | outOfFuel
  deriving DecidableEq

/-- Canonical diagnostic alias for `E_SYN_EMPTY_STMT`. -/
def E_SYN_EMPTY_STMT : ParseErr := .emptyStmt

/-- Deterministic parse outcome carrying either a parsed value and remaining tokens, or an error. -/
inductive ParseRes (α : Type) where
  | ok (val : α) (rest : List Tok)
  | err (e : ParseErr)
  deriving DecidableEq

/-! ## 2. Token Yield (Canonical Formatter) and Fuel Measures -/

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

mutual
  /-- Canonical v0.9.1 token emitter:
      non-bound `if`/`if..else`/`for` strictly terminate at `}` with NO trailing `;`. -/
  def yieldStmt : CstStmt → List Tok
    | .ifStmt c tb =>
        [.kwIf] ++ yieldAtom c ++ [.lbrace] ++ yieldBlock tb ++ [.rbrace]
    | .ifElseStmt c tb eb =>
        [.kwIf] ++ yieldAtom c ++ [.lbrace] ++ yieldBlock tb ++ [.rbrace, .kwElse, .lbrace] ++
        yieldBlock eb ++ [.rbrace]
    | .forStmt x d b =>
        [.kwFor, .ident x, .kwIn] ++ yieldAtom d ++ [.lbrace] ++ yieldBlock b ++ [.rbrace]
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

/-- Canonical v0.9.1 formatter on blocks (never emits trailing `;` on non-bound `if`/`for`). -/
def formatBlock (b : CstBlock) : List Tok :=
  yieldBlock b

/-- Predicate indicating whether a statement requires a mandatory trailing `;`
    (false for non-bound `if`/`for`, which strictly forbid trailing `;`). -/
def CstStmt.requiresSemi : CstStmt → Bool
  | .ifStmt _ _ => false
  | .ifElseStmt _ _ _ => false
  | .forStmt _ _ _ => false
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
    | .ifStmt _ tb => blockFuel tb + 1
    | .ifElseStmt _ tb eb => Nat.max (blockFuel tb) (blockFuel eb) + 1
    | .forStmt _ _ b => blockFuel b + 1
    | .bindStmt _ rhs => exprFuel rhs + 1
    | .dotBindStmt _ rhs => exprFuel rhs + 1
    | .returnStmt _ => 1
    | .exprStmt _ => 1

  def blockFuel : CstBlock → Nat
    | .nil => 1
    | .cons hd tl => Nat.max (stmtFuel hd) (blockFuel tl) + 1
end

/-! ## 3. Total Fuel-Indexed Deterministic LL(2) Parser with `E_SYN_EMPTY_STMT` Enforcement -/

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

/-- Strictly forbids any trailing `;` immediately after a non-bound `if`/`for` closing `}`:
    produces `E_SYN_EMPTY_STMT` (`.err .emptyStmt`) deterministically. -/
def rejectTrailingSemi : List Tok → ParseRes Unit
  | .semi :: _ => .err .emptyStmt
  | rest => .ok () rest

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
  /-- Total deterministic v0.9.1 statement parser:
      - Non-bound `if` (with optional `else`) and `for` terminate strictly at `}` and
        reject ANY trailing `;` with `E_SYN_EMPTY_STMT` (`.err .emptyStmt`).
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
                bindRes (rejectTrailingSemi r8) fun _ r9 =>
                .ok (.ifElseStmt c tb eb) r9
            | _ =>
                bindRes (rejectTrailingSemi r4) fun _ r5 =>
                .ok (.ifStmt c tb) r5
        | .kwFor =>
            bindRes (parseForHead rest) fun (x, d) r1 =>
            bindRes (expectTok .lbrace .unexpectedTok r1) fun _ r2 =>
            bindRes (parseBlock fuel r2) fun b r3 =>
            bindRes (expectTok .rbrace .unexpectedTok r3) fun _ r4 =>
            bindRes (rejectTrailingSemi r4) fun _ r5 =>
            .ok (.forStmt x d b) r5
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

  /-- Total deterministic v0.9.1 block body parser.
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

/-! ## 4. FIRST / FOLLOW Disjointness Lemmas (LL(2) Non-Overlap Invariants) -/

/-- A token stream is safe to follow a non-bound `if`/`for` statement iff it does not start
    with `.semi` (forbidden -> `E_SYN_EMPTY_STMT`) or `.kwElse` (which attaches as an `else` arm). -/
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
  | ifStmt c tb =>
      simp only [yieldStmt, List.cons_append, List.nil_append]
      exact ⟨⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩, (fun _ h => by cases h), (fun h => by cases h)⟩
  | ifElseStmt c tb eb =>
      simp only [yieldStmt, List.cons_append, List.nil_append]
      exact ⟨⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩, (fun _ h => by cases h), (fun h => by cases h)⟩
  | forStmt x d b =>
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

/-- No valid block ever yields a leading `.semi` token. -/
theorem yieldBlock_never_starts_with_semi (b : CstBlock) (r : List Tok) :
    yieldBlock b ≠ .semi :: r := by
  have h := (yieldBlock_safeFollow b (Or.inl rfl)).1 r
  simpa using h

/-! ## 5. Parser Soundness (Exact Token Yield Preservation) -/

theorem expectTok_sound {tok : Tok} {err : ParseErr} {ts rest : List Tok}
    (h : expectTok tok err ts = .ok () rest) : ts = tok :: rest := by
  cases ts with
  | nil => cases h
  | cons t tl =>
      simp [expectTok] at h
      split at h
      · subst_vars; cases h; rfl
      · cases h

theorem rejectTrailingSemi_sound {ts rest : List Tok}
    (h : rejectTrailingSemi ts = .ok () rest) : ts = rest := by
  cases ts with
  | nil => cases h; rfl
  | cons t tl =>
      cases t with
      | semi => cases h
      | kwIf | kwElse | kwFor | kwIn | kwReturn | ident _ | lit _ | eq | dot | lbrace | rbrace =>
          cases h; rfl

theorem rejectTrailingSemi_of_no_semi {ts : List Tok} (h : ∀ r, ts ≠ .semi :: r) :
    rejectTrailingSemi ts = .ok () ts := by
  cases ts with
  | nil => rfl
  | cons t r =>
      cases t with
      | semi => exact absurd rfl (h r)
      | kwIf | kwElse | kwFor | kwIn | kwReturn | ident _ | lit _ | eq | dot | lbrace | rbrace => rfl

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
                        simp [rejectTrailingSemi] at h
                        rcases h with ⟨rfl, rfl⟩
                        simp [yieldStmt, s1, s2, s3, s4, List.append_assoc]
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
                                  cases h9 : rejectTrailingSemi r8 with
                                  | err _ => simp [h9] at h
                                  | ok _ r9 =>
                                    simp [h9] at h
                                    rcases h with ⟨rfl, rfl⟩
                                    have s6 := expectTok_sound h6
                                    have s7 := parseBlock_sound fuel r6 r7 eb h7
                                    have s8 := expectTok_sound h8
                                    have s9 := rejectTrailingSemi_sound h9
                                    simp [yieldStmt, s1, s2, s3, s4, s6, s7, s8, s9, List.append_assoc]
                        | semi =>
                            simp [rejectTrailingSemi] at h
                        | kwIf | kwFor | kwIn | kwReturn | ident _ | lit _ | eq | dot | lbrace | rbrace =>
                            simp [rejectTrailingSemi] at h
                            rcases h with ⟨rfl, rfl⟩
                            simp [yieldStmt, s1, s2, s3, s4, List.append_assoc]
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
                    cases h5 : rejectTrailingSemi r4 with
                    | err _ => simp [h5] at h
                    | ok _ r5 =>
                      simp [h5] at h
                      rcases h with ⟨rfl, rfl⟩
                      have s1 := parseForHead_sound h1
                      have s2 := expectTok_sound h2
                      have s3 := parseBlock_sound fuel r2 r3 b h3
                      have s4 := expectTok_sound h4
                      have s5 := rejectTrailingSemi_sound h5
                      simp [yieldStmt, s1, s2, s3, s4, s5, List.append_assoc]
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

/-! ## 6. Completeness (Left-Inverse), Global Unambiguity & Parse-Format Round-Trip -/

theorem parseAtom_yield (a : Atom) (rest : List Tok) :
    parseAtom (yieldAtom a ++ rest) = .ok a rest := by
  cases a <;> rfl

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
      parsing `yieldStmt s ++ rest` with sufficient fuel recovers `s` and `rest` identically. -/
  theorem parseStmt_yield (s : CstStmt) (fuel : Nat) (rest : List Tok)
      (hf : stmtFuel s ≤ fuel) (hsafe : SafeFollow rest) :
      parseStmt fuel (yieldStmt s ++ rest) = .ok s rest := by
    cases fuel with
    | zero =>
        cases s <;> exact absurd hf (Nat.not_succ_le_zero _)
    | succ f =>
        cases s with
        | ifStmt c tb =>
            simp [stmtFuel] at hf
            have htb := parseBlock_yield tb f (.rbrace :: rest) hf (Or.inr ⟨_, rfl⟩)
            simp [yieldStmt, List.append_assoc, parseStmt, bindRes,
                  parseAtom_yield, expectTok, htb]
            cases rest with
            | nil => rfl
            | cons t r =>
                cases t with
                | kwElse => exact absurd rfl (hsafe.2 r)
                | semi => exact absurd rfl (hsafe.1 r)
                | kwIf | kwFor | kwIn | kwReturn | ident _ | lit _ | eq | dot | lbrace | rbrace => rfl
        | ifElseStmt c tb eb =>
            simp [stmtFuel] at hf
            have htb_f : blockFuel tb ≤ f := Nat.le_trans (Nat.le_max_left _ _) hf
            have heb_f : blockFuel eb ≤ f := Nat.le_trans (Nat.le_max_right _ _) hf
            have htb := parseBlock_yield tb f
              (.rbrace :: .kwElse :: .lbrace :: (yieldBlock eb ++ (.rbrace :: rest)))
              htb_f (Or.inr ⟨_, rfl⟩)
            have heb := parseBlock_yield eb f (.rbrace :: rest) heb_f (Or.inr ⟨_, rfl⟩)
            simp [yieldStmt, List.append_assoc, parseStmt, bindRes,
                  parseAtom_yield, expectTok, htb, heb, rejectTrailingSemi_of_no_semi hsafe.1]
        | forStmt x d b =>
            simp [stmtFuel] at hf
            have hb := parseBlock_yield b f (.rbrace :: rest) hf (Or.inr ⟨_, rfl⟩)
            simp [yieldStmt, List.append_assoc, parseStmt, bindRes,
                  parseForHead, parseAtom_yield, expectTok, hb, rejectTrailingSemi_of_no_semi hsafe.1]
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
    The v0.9.1 no-semicolon non-bound `if`/`for` grammar is globally unambiguous:
    identical token yields imply identical ASTs (`CstBlock`). -/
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
    Identical `{ ... }` token streams imply identical ASTs. -/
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

/-- **Exact Parse-Format Round-Trip Theorem (`parse (format ast) = ok ast`)**:
    Formatting any block `b` under the v0.9.1 no-semicolon rule produces a token stream
    that parses back to the exact AST `b` with empty remainder. -/
theorem formatBlock_roundtrip (b : CstBlock) :
    parseBlock (blockFuel b) (formatBlock b) = .ok b [] := by
  have h := parseBlock_yield b (blockFuel b) [] (Nat.le_refl _) (Or.inl rfl)
  simpa [formatBlock] using h

/-! ## 7. `E_SYN_EMPTY_STMT` Rejection (Including Single `;` After `if`/`for`) & Mandatory `;` -/

/-- A leading bare `;` in any block is ALWAYS rejected with `E_SYN_EMPTY_STMT` (`.err .emptyStmt`). -/
theorem parseBlock_rejects_leading_semi (fuel : Nat) (rest : List Tok) :
    parseBlock (fuel + 1) (.semi :: rest) = .err E_SYN_EMPTY_STMT := rfl

/-- A leading bare `;` immediately after `{` is ALWAYS rejected with `E_SYN_EMPTY_STMT`. -/
theorem parseWrappedBlock_rejects_leading_semi (fuel : Nat) (rest : List Tok) :
    parseWrappedBlock (fuel + 1) (.lbrace :: .semi :: rest) = .err E_SYN_EMPTY_STMT := rfl

/-- FINAL v0.9.1 RULE: ANY trailing `;` immediately after ANY statement — including a single `;`
    after non-bound `if`, `if ... else`, or `for`, OR a second `;` after `bindStmt`/`dotBindStmt`/
    `returnStmt`/`exprStmt` — is ALWAYS rejected with `E_SYN_EMPTY_STMT` (`.err .emptyStmt`)! -/
theorem parseBlock_rejects_stray_semi_after_any_stmt (s : CstStmt) (fuel : Nat) (rest : List Tok)
    (hf : stmtFuel s ≤ fuel) :
    parseBlock (fuel + 1) (yieldStmt s ++ (.semi :: rest)) = .err E_SYN_EMPTY_STMT := by
  cases fuel with
  | zero =>
      cases s <;> exact absurd hf (Nat.not_succ_le_zero _)
  | succ f =>
      cases s with
      | ifStmt c tb =>
          simp [stmtFuel] at hf
          have htb := parseBlock_yield tb f (.rbrace :: .semi :: rest) hf (Or.inr ⟨_, rfl⟩)
          simp [yieldStmt, List.append_assoc, parseBlock, parseStmt, bindRes,
                parseAtom_yield, expectTok, htb, rejectTrailingSemi, E_SYN_EMPTY_STMT]
      | ifElseStmt c tb eb =>
          simp [stmtFuel] at hf
          have htb := parseBlock_yield tb f
            (.rbrace :: .kwElse :: .lbrace :: (yieldBlock eb ++ (.rbrace :: .semi :: rest)))
            (Nat.le_trans (Nat.le_max_left _ _) hf) (Or.inr ⟨_, rfl⟩)
          have heb := parseBlock_yield eb f (.rbrace :: .semi :: rest)
            (Nat.le_trans (Nat.le_max_right _ _) hf) (Or.inr ⟨_, rfl⟩)
          simp [yieldStmt, List.append_assoc, parseBlock, parseStmt, bindRes,
                parseAtom_yield, expectTok, htb, heb, rejectTrailingSemi, E_SYN_EMPTY_STMT]
      | forStmt x d b =>
          simp [stmtFuel] at hf
          have hb := parseBlock_yield b f (.rbrace :: .semi :: rest) hf (Or.inr ⟨_, rfl⟩)
          simp [yieldStmt, List.append_assoc, parseBlock, parseStmt, bindRes,
                parseForHead, parseAtom_yield, expectTok, hb, rejectTrailingSemi, E_SYN_EMPTY_STMT]
      | bindStmt x rhs =>
          simp [stmtFuel] at hf
          have he := parseExpr_yield rhs f (.semi :: .semi :: rest) hf
          simp [yieldStmt, List.append_assoc, parseBlock, parseStmt, bindRes, he, expectTok, E_SYN_EMPTY_STMT]
      | dotBindStmt f_id rhs =>
          simp [stmtFuel] at hf
          have he := parseExpr_yield rhs f (.semi :: .semi :: rest) hf
          simp [yieldStmt, List.append_assoc, parseBlock, parseStmt, bindRes, he, expectTok, E_SYN_EMPTY_STMT]
      | returnStmt a =>
          simp [yieldStmt, List.append_assoc, parseBlock, parseStmt, bindRes, parseAtom_yield, expectTok, E_SYN_EMPTY_STMT]
      | exprStmt a =>
          cases a with
          | var id => simp [yieldStmt, yieldAtom, parseBlock, parseStmt, bindRes, expectTok, E_SYN_EMPTY_STMT]
          | lit val => simp [yieldStmt, yieldAtom, parseBlock, parseStmt, bindRes, expectTok, E_SYN_EMPTY_STMT]

/-- Corollary: Single trailing `;` after a non-bound `if` is unconditionally `E_SYN_EMPTY_STMT`. -/
theorem parseBlock_rejects_semi_after_nonbound_if (c : Atom) (tb : CstBlock) (fuel : Nat) (rest : List Tok)
    (hf : blockFuel tb + 1 ≤ fuel) :
    parseBlock (fuel + 1) (yieldStmt (.ifStmt c tb) ++ (.semi :: rest)) = .err E_SYN_EMPTY_STMT :=
  parseBlock_rejects_stray_semi_after_any_stmt (.ifStmt c tb) fuel rest hf

/-- Corollary: Single trailing `;` after a non-bound `if ... else` is unconditionally `E_SYN_EMPTY_STMT`. -/
theorem parseBlock_rejects_semi_after_nonbound_ifElse (c : Atom) (tb eb : CstBlock) (fuel : Nat) (rest : List Tok)
    (hf : Nat.max (blockFuel tb) (blockFuel eb) + 1 ≤ fuel) :
    parseBlock (fuel + 1) (yieldStmt (.ifElseStmt c tb eb) ++ (.semi :: rest)) = .err E_SYN_EMPTY_STMT :=
  parseBlock_rejects_stray_semi_after_any_stmt (.ifElseStmt c tb eb) fuel rest hf

/-- Corollary: Single trailing `;` after a non-bound `for` is unconditionally `E_SYN_EMPTY_STMT`. -/
theorem parseBlock_rejects_semi_after_nonbound_for (x : Nat) (d : Atom) (b : CstBlock) (fuel : Nat) (rest : List Tok)
    (hf : blockFuel b + 1 ≤ fuel) :
    parseBlock (fuel + 1) (yieldStmt (.forStmt x d b) ++ (.semi :: rest)) = .err E_SYN_EMPTY_STMT :=
  parseBlock_rejects_stray_semi_after_any_stmt (.forStmt x d b) fuel rest hf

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

/-! ## 8. Operational Semantics & End-to-End Parse-Format-Eval Soundness -/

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

/-- Bounded loop combinator. -/
def evalForLoop (step : Nat → ExecState → ExecState) : Nat → ExecState → ExecState
  | 0, st => st
  | k + 1, st =>
      match st.ret with
      | some _ => st
      | none => evalForLoop step k (step k st)

mutual
  /-- Direct big-step evaluator on `CstStmt`. -/
  def evalCstStmt (st : ExecState) : CstStmt → ExecState
    | .ifStmt c tb =>
        if evalAtom st c ≠ 0 then evalCstBlock st tb else st
    | .ifElseStmt c tb eb =>
        if evalAtom st c ≠ 0 then evalCstBlock st tb else evalCstBlock st eb
    | .forStmt x d b =>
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

/-- **End-to-End Parse-Format-Reparse-Eval Soundness Theorem**:
    Formatting any block `b` under the v0.9.1 no-semicolon rule, re-parsing it, and
    evaluating produces the exact AST `b` and exact same runtime `ExecState`. -/
theorem e2e_parse_format_eval_sound (b : CstBlock) (st : ExecState) :
    match parseBlock (blockFuel b) (formatBlock b) with
    | .ok b' [] => b' = b ∧ evalCstBlock st b' = evalCstBlock st b
    | _ => False := by
  rw [formatBlock_roundtrip b]
  exact ⟨rfl, rfl⟩

/-! ## 9. Executable Witnesses & Fail-Closed Refutation Theorems via `decide` -/

/-- Sample 1: Non-bound `if` without trailing `;` followed by `x = 1;` parses cleanly. -/
def exIfNoSemiTokens : List Tok :=
  [.lbrace, .kwIf, .ident 0, .lbrace, .ident 1, .eq, .lit 10, .semi, .rbrace,
   .ident 2, .eq, .lit 1, .semi, .rbrace]

def exIfNoSemiCst : CstBlock :=
  .cons (.ifStmt (.var 0) (.cons (.bindStmt 1 (.lit 10)) .nil))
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
          (.cons (.bindStmt 1 (.lit 2)) .nil))
    (.cons (.dotBindStmt 5 (.lit 99)) .nil)

theorem ex_if_else_then_dot_bind_parses :
    parseWrappedBlock 10 exIfElseThenDotBindTokens = .ok exIfElseThenDotBindCst [] := by decide

/-- Sample 3: Non-bound `for` without trailing `;` followed by `return x;` parses cleanly. -/
def exForNoSemiTokens : List Tok :=
  [.lbrace, .kwFor, .ident 0, .kwIn, .lit 3, .lbrace, .ident 1, .eq, .ident 0, .semi, .rbrace,
   .kwReturn, .ident 1, .semi, .rbrace]

def exForNoSemiCst : CstBlock :=
  .cons (.forStmt 0 (.lit 3) (.cons (.bindStmt 1 (.var 0)) .nil))
    (.cons (.returnStmt (.var 1)) .nil)

theorem ex_for_no_semi_parses :
    parseWrappedBlock 10 exForNoSemiTokens = .ok exForNoSemiCst [] := by decide

/-- Refutation 1 (FINAL v0.9.1 RULE): Single trailing `;` after non-bound `if`
    `{ if x { y = 10; }; z = 1; }` is FORBIDDEN and produces `E_SYN_EMPTY_STMT`. -/
def exIfWithSemiTokens : List Tok :=
  [.lbrace, .kwIf, .ident 0, .lbrace, .ident 1, .eq, .lit 10, .semi, .rbrace, .semi,
   .ident 2, .eq, .lit 1, .semi, .rbrace]

theorem refutation_single_semi_after_if :
    parseWrappedBlock 10 exIfWithSemiTokens = .err E_SYN_EMPTY_STMT := by decide

/-- Refutation 2 (FINAL v0.9.1 RULE): Single trailing `;` after non-bound `if ... else`
    is FORBIDDEN and produces `E_SYN_EMPTY_STMT`. -/
theorem refutation_single_semi_after_if_else :
    parseWrappedBlock 10
      [.lbrace, .kwIf, .ident 0, .lbrace, .ident 1, .eq, .lit 1, .semi, .rbrace,
       .kwElse, .lbrace, .ident 1, .eq, .lit 2, .semi, .rbrace, .semi, .rbrace] =
      .err E_SYN_EMPTY_STMT := by decide

/-- Refutation 3 (FINAL v0.9.1 RULE): Single trailing `;` after non-bound `for`
    is FORBIDDEN and produces `E_SYN_EMPTY_STMT`. -/
theorem refutation_single_semi_after_for :
    parseWrappedBlock 10
      [.lbrace, .kwFor, .ident 0, .kwIn, .lit 2, .lbrace, .ident 1, .eq, .lit 1, .semi, .rbrace,
       .semi, .rbrace] = .err E_SYN_EMPTY_STMT := by decide

/-- Refutation 4: Bare empty statement `{ ; }` is rejected with `E_SYN_EMPTY_STMT`. -/
theorem refutation_bare_empty_semi :
    parseWrappedBlock 10 [.lbrace, .semi, .rbrace] = .err E_SYN_EMPTY_STMT := by decide

/-- Refutation 5: Double semicolon after non-bound `if` is rejected with `E_SYN_EMPTY_STMT`. -/
theorem refutation_double_semi_after_if :
    parseWrappedBlock 10
      [.lbrace, .kwIf, .ident 0, .lbrace, .ident 1, .eq, .lit 1, .semi, .rbrace,
       .semi, .semi, .rbrace] = .err E_SYN_EMPTY_STMT := by decide

/-- Refutation 6: Double semicolon after non-bound `for` is rejected with `E_SYN_EMPTY_STMT`. -/
theorem refutation_double_semi_after_for :
    parseWrappedBlock 10
      [.lbrace, .kwFor, .ident 0, .kwIn, .lit 2, .lbrace, .ident 1, .eq, .lit 1, .semi, .rbrace,
       .semi, .semi, .rbrace] = .err E_SYN_EMPTY_STMT := by decide

/-- Refutation 7: Double semicolon after a binding `{ x = 1;; }` is rejected with `E_SYN_EMPTY_STMT`. -/
theorem refutation_double_semi_after_bind :
    parseWrappedBlock 10 [.lbrace, .ident 0, .eq, .lit 1, .semi, .semi, .rbrace] =
      .err E_SYN_EMPTY_STMT := by decide

/-- Refutation 8: Bound `if` expression without trailing `;` (`{ x = if c { 1 } else { 2 } y = 3; }`)
    is rejected with `.err .missingSemi`. -/
theorem refutation_bound_if_missing_semi :
    parseWrappedBlock 10
      [.lbrace, .ident 0, .eq, .kwIf, .ident 1, .lbrace, .lit 1, .rbrace,
       .kwElse, .lbrace, .lit 2, .rbrace, .ident 2, .eq, .lit 3, .semi, .rbrace] =
      .err .missingSemi := by decide

/-- Refutation 9: Bound `for` expression without trailing `;` (`{ x = for i in 2 { 1 } y = 3; }`)
    is rejected with `.err .missingSemi`. -/
theorem refutation_bound_for_missing_semi :
    parseWrappedBlock 10
      [.lbrace, .ident 0, .eq, .kwFor, .ident 1, .kwIn, .lit 2, .lbrace, .lit 1, .rbrace,
       .ident 2, .eq, .lit 3, .semi, .rbrace] =
      .err .missingSemi := by decide

/-- Refutation 10: Dot-exposed field binding without trailing `;` (`{ .f = 1 x = 2; }`)
    is rejected with `.err .missingSemi`. -/
theorem refutation_dot_bind_missing_semi :
    parseWrappedBlock 10
      [.lbrace, .dot, .ident 0, .eq, .lit 1, .ident 1, .eq, .lit 2, .semi, .rbrace] =
      .err .missingSemi := by decide

/-- Refutation 11: `return` statement without trailing `;` (`{ return 1 x = 2; }`)
    is rejected with `.err .missingSemi`. -/
theorem refutation_return_missing_semi :
    parseWrappedBlock 10
      [.lbrace, .kwReturn, .lit 1, .ident 0, .eq, .lit 2, .semi, .rbrace] =
      .err .missingSemi := by decide

/-- Concrete operational semantics verification for canonical no-semicolon `if` block. -/
def emptyExecState : ExecState := { vars := fun _ => 0, fields := fun _ => 0, ret := none }

theorem ex_eval_if_no_semi :
    (evalCstBlock (emptyExecState.setVar 0 1) exIfNoSemiCst).vars 1 = 10 ∧
    (evalCstBlock (emptyExecState.setVar 0 1) exIfNoSemiCst).vars 2 = 1 := by
  simp [exIfNoSemiCst, evalCstBlock, evalCstStmt, evalExpr, evalAtom,
        emptyExecState, ExecState.setVar]

/-! ## 10. Zero-Trust Kernel Axiom Audits (`#guard_msgs`) -/

/-- info: 'GrammarPhase2ElidableSemiUnambigSound.yieldBlock_injective' depends on axioms: [propext] -/
#guard_msgs in #print axioms yieldBlock_injective
/-- info: 'GrammarPhase2ElidableSemiUnambigSound.formatBlock_roundtrip' depends on axioms: [propext] -/
#guard_msgs in #print axioms formatBlock_roundtrip
/-- info: 'GrammarPhase2ElidableSemiUnambigSound.parseBlock_rejects_semi_after_nonbound_if' depends on axioms: [propext] -/
#guard_msgs in #print axioms parseBlock_rejects_semi_after_nonbound_if
/-- info: 'GrammarPhase2ElidableSemiUnambigSound.parseBlock_rejects_semi_after_nonbound_for' depends on axioms: [propext] -/
#guard_msgs in #print axioms parseBlock_rejects_semi_after_nonbound_for
/-- info: 'GrammarPhase2ElidableSemiUnambigSound.parseStmt_rejects_bind_without_semi' depends on axioms: [propext] -/
#guard_msgs in #print axioms parseStmt_rejects_bind_without_semi
/-- info: 'GrammarPhase2ElidableSemiUnambigSound.e2e_parse_format_eval_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms e2e_parse_format_eval_sound

end GrammarPhase2ElidableSemiUnambigSound
