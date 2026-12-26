/-!
# ZedPL v0.9.1 Empty-Statement & Non-Bound Control Semicolon Rejection (`E_SYN_EMPTY_STMT`)

Standalone, zero-trust Lean 4 formal proof (`Init` only; zero Mathlib; zero `sorry`/`admit`/`axiom`).
Verify:
  `lean --trust=0 -DwarningAsError=true verify/lean/v091_empty_stmt_reject_proof.lean`

Proves that rejecting BOTH stray `;` statements and trailing `;` after non-bound statement-position
`if`/`for` blocks (`E_SYN_EMPTY_STMT`) preserves LL(1)/deterministic statement-boundary parsing:
1. Pairwise disjointness of `FIRST`/`FOLLOW` statement-boundary sets with `.semi` excluded.
2. Exact LL(1) boundary-state identity: `ll1Table .afterNonBoundCtrl = ll1Table .blockBodyStart`.
3. Total fuel-indexed LL(1) parser soundness, completeness, global CFG unambiguity,
   prefix-freeness, and cross-fuel determinism.
4. Universal fail-closed `E_SYN_EMPTY_STMT` rejection for block-start stray `;`, mid-block stray `;`,
   trailing `;` after non-bound `if`/`for`, and double `;;` after any statement.
5. Contrast soundness for bound `x = if ...;` / `x = for ...;` (mandatory `;`, `.E_SYN_MISSING_SEMI`
   when omitted).
6. Negative-control counterexamples proving that allowing empty `;` alongside optional trailing `;`
   breaks unambiguity and breaks LL(1) boundary-state identity.
-/

namespace ZedVerify.V091EmptyStmtReject

/-! ## 1. Token Alphabet, Diagnostics, Grammar AST, Canonical Yield & Depth -/

inductive Tok where
  | ident (id : Nat)
  | lit (n : Nat)
  | kwIf
  | kwElse
  | kwFor
  | kwIn
  | kwReturn
  | lbrace
  | rbrace
  | eq
  | semi
  deriving DecidableEq

/-- Canonical parser diagnostic codes (`E_SYN_EMPTY_STMT` for stray/forbidden `;`). -/
inductive DiagCode where
  | E_SYN_EMPTY_STMT
  | E_SYN_MISSING_SEMI
  | E_SYN_UNEXPECTED_TOK
  | E_SYN_OUT_OF_FUEL
  deriving DecidableEq

inductive SimpleExpr where
  | var (id : Nat)
  | num (n : Nat)
  deriving DecidableEq

mutual
  inductive Expr where
    | simple (s : SimpleExpr)
    | ifExpr (cond : Expr) (thenB : BlockBody) (elseB : BlockBody)
    | forExpr (var : Nat) (iter : Expr) (body : BlockBody)
    deriving DecidableEq

  inductive ElseTail where
    | none
    | elseBlk (b : BlockBody)
    | elseIf (cond : Expr) (thenB : BlockBody) (rest : ElseTail)
    deriving DecidableEq

  /-- Statement AST: intentionally contains NO empty-statement constructor, and
      non-bound `ifStmt`/`forStmt` carry NO trailing `;`. -/
  inductive Stmt where
    | ifStmt (cond : Expr) (thenB : BlockBody) (tail : ElseTail)
    | forStmt (var : Nat) (iter : Expr) (body : BlockBody)
    | bind (lhs : Nat) (rhs : Expr)
    | ret (e : Expr)
    | exprStmt (s : SimpleExpr)
    deriving DecidableEq

  inductive BlockBody where
    | empty
    | tail (s : SimpleExpr)
    | cons (st : Stmt) (rest : BlockBody)
    deriving DecidableEq
end

def yieldSimple : SimpleExpr → List Tok
  | .var id => [.ident id]
  | .num n => [.lit n]

mutual
  def yieldExpr : Expr → List Tok
    | .simple s => yieldSimple s
    | .ifExpr c t e =>
        [.kwIf] ++ yieldExpr c ++ ([.lbrace] ++ yieldBody t ++ [.rbrace])
          ++ [.kwElse] ++ ([.lbrace] ++ yieldBody e ++ [.rbrace])
    | .forExpr v it b =>
        [.kwFor, .ident v, .kwIn] ++ yieldExpr it ++ ([.lbrace] ++ yieldBody b ++ [.rbrace])

  def yieldElseTail : ElseTail → List Tok
    | .none => []
    | .elseBlk b => [.kwElse] ++ ([.lbrace] ++ yieldBody b ++ [.rbrace])
    | .elseIf c t r =>
        [.kwElse, .kwIf] ++ yieldExpr c ++ ([.lbrace] ++ yieldBody t ++ [.rbrace]) ++ yieldElseTail r

  def yieldStmt : Stmt → List Tok
    | .ifStmt c t tail =>
        [.kwIf] ++ yieldExpr c ++ ([.lbrace] ++ yieldBody t ++ [.rbrace]) ++ yieldElseTail tail
    | .forStmt v it b =>
        [.kwFor, .ident v, .kwIn] ++ yieldExpr it ++ ([.lbrace] ++ yieldBody b ++ [.rbrace])
    | .bind x rhs => [.ident x, .eq] ++ yieldExpr rhs ++ [.semi]
    | .ret e => [.kwReturn] ++ yieldExpr e ++ [.semi]
    | .exprStmt s => yieldSimple s ++ [.semi]

  def yieldBody : BlockBody → List Tok
    | .empty => []
    | .tail s => yieldSimple s
    | .cons st rest => yieldStmt st ++ yieldBody rest
end

def yieldBlock (b : BlockBody) : List Tok :=
  [.lbrace] ++ yieldBody b ++ [.rbrace]

def yieldStmts : List Stmt → List Tok
  | [] => []
  | st :: rest => yieldStmt st ++ yieldStmts rest

mutual
  def depthExpr : Expr → Nat
    | .simple _ => 0
    | .ifExpr c t e => max (depthExpr c) (max (depthBody t + 1) (depthBody e + 1)) + 1
    | .forExpr _ it b => max (depthExpr it) (depthBody b + 1) + 1

  def depthElseTail : ElseTail → Nat
    | .none => 0
    | .elseBlk b => depthBody b + 2
    | .elseIf c t r => max (depthExpr c) (max (depthBody t + 1) (depthElseTail r)) + 1

  def depthStmt : Stmt → Nat
    | .ifStmt c t tail => max (depthExpr c) (max (depthBody t + 1) (depthElseTail tail)) + 1
    | .forStmt _ it b => max (depthExpr it) (depthBody b + 1) + 1
    | .bind _ rhs => depthExpr rhs + 1
    | .ret e => depthExpr e + 1
    | .exprStmt _ => 0

  def depthBody : BlockBody → Nat
    | .empty => 0
    | .tail _ => 0
    | .cons st rest => max (depthStmt st) (depthBody rest) + 1
end

def depthStmts : List Stmt → Nat
  | [] => 0
  | st :: rest => max (depthStmt st) (depthStmts rest) + 1

/-! ## 2. Explicit LL(1) Statement-Boundary Table & FIRST/FOLLOW Disjointness -/

/-- Statement-boundary nonterminal states in the LL(1) automaton. -/
inductive BoundaryNT where
  | blockBodyStart
  | afterNonBoundCtrl
  | afterElseOpt
  | afterBoundOrRet
  deriving DecidableEq

/-- Deterministic LL(1) single-token lookahead actions. -/
inductive LL1Action where
  | reduceEmpty
  | shiftStmtIf
  | shiftStmtFor
  | shiftStmtRet
  | shiftSimpleHead
  | shiftElse
  | shiftRequiredSemi
  | reject (code : DiagCode)
  deriving DecidableEq

/-- Explicit LL(1) predictive table for statement boundaries.
    Both `blockBodyStart` and `afterNonBoundCtrl` reject `.semi` with `E_SYN_EMPTY_STMT`. -/
def ll1Table : BoundaryNT → Tok → LL1Action
  | .blockBodyStart, .rbrace => .reduceEmpty
  | .blockBodyStart, .kwIf => .shiftStmtIf
  | .blockBodyStart, .kwFor => .shiftStmtFor
  | .blockBodyStart, .kwReturn => .shiftStmtRet
  | .blockBodyStart, .ident _ => .shiftSimpleHead
  | .blockBodyStart, .lit _ => .shiftSimpleHead
  | .blockBodyStart, .semi => .reject .E_SYN_EMPTY_STMT
  | .blockBodyStart, _ => .reject .E_SYN_UNEXPECTED_TOK
  | .afterNonBoundCtrl, .rbrace => .reduceEmpty
  | .afterNonBoundCtrl, .kwIf => .shiftStmtIf
  | .afterNonBoundCtrl, .kwFor => .shiftStmtFor
  | .afterNonBoundCtrl, .kwReturn => .shiftStmtRet
  | .afterNonBoundCtrl, .ident _ => .shiftSimpleHead
  | .afterNonBoundCtrl, .lit _ => .shiftSimpleHead
  | .afterNonBoundCtrl, .semi => .reject .E_SYN_EMPTY_STMT
  | .afterNonBoundCtrl, _ => .reject .E_SYN_UNEXPECTED_TOK
  | .afterElseOpt, .kwElse => .shiftElse
  | .afterElseOpt, .rbrace => .reduceEmpty
  | .afterElseOpt, .kwIf => .shiftStmtIf
  | .afterElseOpt, .kwFor => .shiftStmtFor
  | .afterElseOpt, .kwReturn => .shiftStmtRet
  | .afterElseOpt, .ident _ => .shiftSimpleHead
  | .afterElseOpt, .lit _ => .shiftSimpleHead
  | .afterElseOpt, .semi => .reject .E_SYN_EMPTY_STMT
  | .afterElseOpt, _ => .reject .E_SYN_UNEXPECTED_TOK
  | .afterBoundOrRet, .semi => .shiftRequiredSemi
  | .afterBoundOrRet, _ => .reject .E_SYN_MISSING_SEMI

def isFirstIf : Tok → Bool | .kwIf => true | _ => false
def isFirstFor : Tok → Bool | .kwFor => true | _ => false
def isFirstRet : Tok → Bool | .kwReturn => true | _ => false
def isFirstSimple : Tok → Bool | .ident _ => true | .lit _ => true | _ => false
def isFollowBlockBody : Tok → Bool | .rbrace => true | _ => false

def isValidStmtBoundaryTok (t : Tok) : Bool :=
  isFirstIf t || isFirstFor t || isFirstRet t || isFirstSimple t || isFollowBlockBody t

/-- Theorem 1: All statement-start `FIRST` sets and `FOLLOW(BlockBody) = { '}' }` are
    pairwise disjoint, and `.semi` is strictly excluded from every valid boundary token class. -/
theorem ll1_first_follow_disjoint_and_no_semi (t : Tok) :
    (¬ (isFirstIf t = true ∧ isFirstFor t = true)) ∧
    (¬ (isFirstIf t = true ∧ isFirstRet t = true)) ∧
    (¬ (isFirstIf t = true ∧ isFirstSimple t = true)) ∧
    (¬ (isFirstIf t = true ∧ isFollowBlockBody t = true)) ∧
    (¬ (isFirstFor t = true ∧ isFirstRet t = true)) ∧
    (¬ (isFirstFor t = true ∧ isFirstSimple t = true)) ∧
    (¬ (isFirstFor t = true ∧ isFollowBlockBody t = true)) ∧
    (¬ (isFirstRet t = true ∧ isFirstSimple t = true)) ∧
    (¬ (isFirstRet t = true ∧ isFollowBlockBody t = true)) ∧
    (¬ (isFirstSimple t = true ∧ isFollowBlockBody t = true)) ∧
    (isValidStmtBoundaryTok t = true → t ≠ .semi) := by
  cases t <;> simp [isFirstIf, isFirstFor, isFirstRet, isFirstSimple, isFollowBlockBody,
    isValidStmtBoundaryTok]

/-- Theorem 2: Exact LL(1) boundary-state identity. Forbidding trailing `;` after non-bound
    `if`/`for` makes the post-control boundary state identical to `blockBodyStart` on ALL tokens. -/
theorem ll1_after_nonbound_ctrl_eq_block_start (la : Tok) :
    ll1Table .afterNonBoundCtrl la = ll1Table .blockBodyStart la := by
  cases la <;> rfl

/-- Theorem 3: Every statement-boundary nonterminal deterministically rejects `.semi` with
    `E_SYN_EMPTY_STMT`, while `afterBoundOrRet` requires `.semi` and rejects all other tokens
    with `E_SYN_MISSING_SEMI`. -/
theorem ll1_semi_boundary_discipline (la : Tok) :
    ll1Table .blockBodyStart .semi = .reject .E_SYN_EMPTY_STMT ∧
    ll1Table .afterNonBoundCtrl .semi = .reject .E_SYN_EMPTY_STMT ∧
    ll1Table .afterElseOpt .semi = .reject .E_SYN_EMPTY_STMT ∧
    ll1Table .afterBoundOrRet .semi = .shiftRequiredSemi ∧
    (la ≠ .semi → ll1Table .afterBoundOrRet la = .reject .E_SYN_MISSING_SEMI) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro hne
  cases la <;> first | exact absurd rfl hne | rfl

/-- Auxiliary lemma: every `yieldBody` followed by `.rbrace` starts with a token `≠ .kwElse`
    and `≠ .semi` (so `afterElseOpt` never confuses a following statement with `else` or `;`). -/
theorem yieldBody_head_ne_else_and_semi (b : BlockBody) (rest : List Tok) :
    ((yieldBody b ++ .rbrace :: rest).head? ≠ some .kwElse) ∧
    ((yieldBody b ++ .rbrace :: rest).head? ≠ some .semi) := by
  cases b with
  | empty => simp [yieldBody]
  | tail s => cases s <;> simp [yieldBody, yieldSimple]
  | cons st _ =>
      cases st with
      | ifStmt _ _ _ => simp [yieldBody, yieldStmt]
      | forStmt _ _ _ => simp [yieldBody, yieldStmt]
      | bind _ _ => simp [yieldBody, yieldStmt]
      | ret _ => simp [yieldBody, yieldStmt]
      | exprStmt s => cases s <;> simp [yieldBody, yieldStmt, yieldSimple]

/-! ## 3. Total Fuel-Indexed Deterministic LL(1) Parser -/

inductive ParseRes (α : Type) where
  | ok (val : α) (rest : List Tok)
  | err (code : DiagCode)
  deriving DecidableEq

def ParseRes.bind {α β : Type} : ParseRes α → (α → List Tok → ParseRes β) → ParseRes β
  | .ok v r, k => k v r
  | .err e, _ => .err e

mutual
  def parseExpr : Nat → List Tok → ParseRes Expr
    | 0, _ => .err .E_SYN_OUT_OF_FUEL
    | _ + 1, .ident id :: rest => .ok (.simple (.var id)) rest
    | _ + 1, .lit n :: rest => .ok (.simple (.num n)) rest
    | f + 1, .kwIf :: rest =>
        (parseExpr f rest).bind fun c r1 =>
        (parseBlock f r1).bind fun t r2 =>
          match r2 with
          | .kwElse :: r3 =>
              (parseBlock f r3).bind fun e r4 => .ok (.ifExpr c t e) r4
          | _ => .err .E_SYN_UNEXPECTED_TOK
    | f + 1, .kwFor :: .ident v :: .kwIn :: rest =>
        (parseExpr f rest).bind fun it r1 =>
        (parseBlock f r1).bind fun b r2 => .ok (.forExpr v it b) r2
    | _ + 1, _ => .err .E_SYN_UNEXPECTED_TOK

  def parseElseTail : Nat → List Tok → ParseRes ElseTail
    | 0, _ => .err .E_SYN_OUT_OF_FUEL
    | f + 1, .kwElse :: .kwIf :: rest =>
        (parseExpr f rest).bind fun c r1 =>
        (parseBlock f r1).bind fun t r2 =>
        (parseElseTail f r2).bind fun tail r3 => .ok (.elseIf c t tail) r3
    | f + 1, .kwElse :: rest =>
        (parseBlock f rest).bind fun b r1 => .ok (.elseBlk b) r1
    | _ + 1, ts => .ok .none ts

  def parseStmt : Nat → List Tok → ParseRes Stmt
    | 0, _ => .err .E_SYN_OUT_OF_FUEL
    | f + 1, .kwIf :: rest =>
        (parseExpr f rest).bind fun c r1 =>
        (parseBlock f r1).bind fun t r2 =>
        (parseElseTail f r2).bind fun tail r3 => .ok (.ifStmt c t tail) r3
    | f + 1, .kwFor :: .ident v :: .kwIn :: rest =>
        (parseExpr f rest).bind fun it r1 =>
        (parseBlock f r1).bind fun b r2 => .ok (.forStmt v it b) r2
    | f + 1, .ident x :: .eq :: rest =>
        (parseExpr f rest).bind fun rhs r1 =>
          match r1 with
          | .semi :: r2 => .ok (.bind x rhs) r2
          | _ => .err .E_SYN_MISSING_SEMI
    | f + 1, .kwReturn :: rest =>
        (parseExpr f rest).bind fun e r1 =>
          match r1 with
          | .semi :: r2 => .ok (.ret e) r2
          | _ => .err .E_SYN_MISSING_SEMI
    | _ + 1, .ident x :: .semi :: rest => .ok (.exprStmt (.var x)) rest
    | _ + 1, .lit n :: .semi :: rest => .ok (.exprStmt (.num n)) rest
    | _ + 1, .ident _ :: _ => .err .E_SYN_MISSING_SEMI
    | _ + 1, .lit _ :: _ => .err .E_SYN_MISSING_SEMI
    | _ + 1, .semi :: _ => .err .E_SYN_EMPTY_STMT
    | _ + 1, _ => .err .E_SYN_UNEXPECTED_TOK

  /-- Parses a block body using the exact LL(1) boundary dispatch:
      - `}` closes the block (`.empty`).
      - `;` is unconditionally rejected with `E_SYN_EMPTY_STMT`.
      - `ident`/`lit` before `}` is a tail expression; before `=` or `;` is a statement.
      - Non-bound `if`/`for` parse via `parseStmt` and immediately recurse to `parseBody`
        (which is the exact `blockBodyStart` boundary state, so any trailing `;` triggers
        `E_SYN_EMPTY_STMT`). -/
  def parseBody : Nat → List Tok → ParseRes BlockBody
    | 0, _ => .err .E_SYN_OUT_OF_FUEL
    | _ + 1, .rbrace :: rest => .ok .empty (.rbrace :: rest)
    | _ + 1, .semi :: _ => .err .E_SYN_EMPTY_STMT
    | _ + 1, .ident x :: .rbrace :: rest => .ok (.tail (.var x)) (.rbrace :: rest)
    | _ + 1, .lit n :: .rbrace :: rest => .ok (.tail (.num n)) (.rbrace :: rest)
    | f + 1, ts =>
        (parseStmt f ts).bind fun st r1 =>
        (parseBody f r1).bind fun restBody r2 => .ok (.cons st restBody) r2

  def parseBlock : Nat → List Tok → ParseRes BlockBody
    | 0, _ => .err .E_SYN_OUT_OF_FUEL
    | f + 1, .lbrace :: rest =>
        (parseBody f rest).bind fun b r1 =>
          match r1 with
          | .rbrace :: r2 => .ok b r2
          | _ => .err .E_SYN_UNEXPECTED_TOK
    | _ + 1, _ => .err .E_SYN_UNEXPECTED_TOK
end

/-- Theorem 4 (Parser-Table Agreement): At every statement boundary (`parseBody (f + 1)`),
    a leading `.semi` triggers `E_SYN_EMPTY_STMT` and a leading `.rbrace` reduces `.empty`,
    matching `ll1Table .blockBodyStart` and `ll1Table .afterNonBoundCtrl` exactly. -/
theorem parseBody_matches_ll1Table_boundary (f : Nat) (rest : List Tok) :
    parseBody (f + 1) (.semi :: rest) = .err .E_SYN_EMPTY_STMT ∧
    parseBody (f + 1) (.rbrace :: rest) = .ok .empty (.rbrace :: rest) ∧
    ll1Table .blockBodyStart .semi = .reject .E_SYN_EMPTY_STMT ∧
    ll1Table .afterNonBoundCtrl .semi = .reject .E_SYN_EMPTY_STMT ∧
    ll1Table .blockBodyStart .rbrace = .reduceEmpty ∧
    ll1Table .afterNonBoundCtrl .rbrace = .reduceEmpty :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. Soundness, Completeness, Unambiguity & Cross-Fuel Determinism -/

private theorem bind_ok_iff {α β : Type} (r : ParseRes α) (k : α → List Tok → ParseRes β)
    (v : β) (rest : List Tok) :
    r.bind k = .ok v rest ↔ ∃ a r1, r = .ok a r1 ∧ k a r1 = .ok v rest := by
  cases r with
  | ok a r1 =>
      constructor
      · intro h; exact ⟨a, r1, rfl, h⟩
      · rintro ⟨a', r1', h1, h2⟩; cases h1; exact h2
  | err e => simp [ParseRes.bind]

/-- Mutual soundness: every successful parse reconstructs the consumed token prefix via `yield*`. -/
theorem parse_sound (f : Nat) :
    (∀ ts e rest, parseExpr f ts = .ok e rest → ts = yieldExpr e ++ rest) ∧
    (∀ ts tl rest, parseElseTail f ts = .ok tl rest → ts = yieldElseTail tl ++ rest) ∧
    (∀ ts st rest, parseStmt f ts = .ok st rest → ts = yieldStmt st ++ rest) ∧
    (∀ ts b rest, parseBody f ts = .ok b rest → ts = yieldBody b ++ rest) ∧
    (∀ ts b rest, parseBlock f ts = .ok b rest → ts = yieldBlock b ++ rest) := by
  induction f with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro ts _ rest h <;>
        simp [parseExpr, parseElseTail, parseStmt, parseBody, parseBlock] at h
  | succ f ih =>
      rcases ih with ⟨ihE, ihT, ihS, ihB, ihBlk⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro ts e rest h
        cases ts with
        | nil => simp [parseExpr] at h
        | cons t1 r1 =>
            cases t1 with
            | ident id => simp [parseExpr] at h; rcases h with ⟨rfl, rfl⟩; rfl
            | lit n => simp [parseExpr] at h; rcases h with ⟨rfl, rfl⟩; rfl
            | kwIf =>
                simp only [parseExpr, bind_ok_iff] at h
                rcases h with ⟨c, r2, hc, t, r3, ht, h2⟩
                cases r3 with
                | nil => simp at h2
                | cons tok r4 =>
                    cases tok <;> simp at h2
                    rw [bind_ok_iff] at h2
                    rcases h2 with ⟨eb, r5, heb, hok⟩
                    cases hok
                    have h1 := ihE _ _ _ hc
                    have h2' := ihBlk _ _ _ ht
                    have h3 := ihBlk _ _ _ heb
                    simp [yieldExpr, yieldBlock, h1, h2', h3, List.append_assoc]
            | kwFor =>
                cases r1 with
                | nil => simp [parseExpr] at h
                | cons t2 r2 =>
                    cases t2 with
                    | ident v =>
                        cases r2 with
                        | nil => simp [parseExpr] at h
                        | cons t3 r3 =>
                            cases t3 with
                            | kwIn =>
                                simp only [parseExpr, bind_ok_iff] at h
                                rcases h with ⟨it, r4, hit, b, r5, hb', hok⟩
                                cases hok
                                have h1 := ihE _ _ _ hit
                                have h2 := ihBlk _ _ _ hb'
                                simp [yieldExpr, yieldBlock, h1, h2, List.append_assoc]
                            | _ => simp [parseExpr] at h
                    | _ => simp [parseExpr] at h
            | _ => simp [parseExpr] at h
      · intro ts tl rest h
        cases ts with
        | nil => simp [parseElseTail] at h; rcases h with ⟨rfl, rfl⟩; rfl
        | cons t1 r1 =>
            cases t1 with
            | kwElse =>
                cases r1 with
                | nil =>
                    simp only [parseElseTail, bind_ok_iff] at h
                    rcases h with ⟨b, r2, hb, _⟩
                    have h1 := ihBlk _ _ _ hb
                    simp [yieldBlock] at h1
                | cons t2 r2 =>
                    cases t2 with
                    | kwIf =>
                        simp only [parseElseTail, bind_ok_iff] at h
                        rcases h with ⟨c, r3, hc, t, r4, ht, tail, r5, htl, hok⟩
                        cases hok
                        have h1 := ihE _ _ _ hc
                        have h2 := ihBlk _ _ _ ht
                        have h3 := ihT _ _ _ htl
                        simp [yieldElseTail, yieldBlock, h1, h2, h3, List.append_assoc]
                    | _ =>
                        simp only [parseElseTail, bind_ok_iff] at h
                        rcases h with ⟨b, r3, hb, hok⟩
                        cases hok
                        have h1 := ihBlk _ _ _ hb
                        simp only [yieldElseTail, yieldBlock] at h1 ⊢
                        rw [h1]
                        simp [List.append_assoc]
            | _ => simp [parseElseTail] at h; rcases h with ⟨rfl, rfl⟩; rfl
      · intro ts st rest h
        cases ts with
        | nil => simp [parseStmt] at h
        | cons t1 r1 =>
            cases t1 with
            | kwIf =>
                simp only [parseStmt, bind_ok_iff] at h
                rcases h with ⟨c, r2, hc, t, r3, ht, tail, r4, htl, hok⟩
                cases hok
                have h1 := ihE _ _ _ hc
                have h2 := ihBlk _ _ _ ht
                have h3 := ihT _ _ _ htl
                simp [yieldStmt, yieldBlock, h1, h2, h3, List.append_assoc]
            | kwFor =>
                cases r1 with
                | nil => simp [parseStmt] at h
                | cons t2 r2 =>
                    cases t2 with
                    | ident v =>
                        cases r2 with
                        | nil => simp [parseStmt] at h
                        | cons t3 r3 =>
                            cases t3 with
                            | kwIn =>
                                simp only [parseStmt, bind_ok_iff] at h
                                rcases h with ⟨it, r4, hit, b, r5, hb', hok⟩
                                cases hok
                                have h1 := ihE _ _ _ hit
                                have h2 := ihBlk _ _ _ hb'
                                simp [yieldStmt, yieldBlock, h1, h2, List.append_assoc]
                            | _ => simp [parseStmt] at h
                    | _ => simp [parseStmt] at h
            | ident x =>
                cases r1 with
                | nil => simp [parseStmt] at h
                | cons t2 r2 =>
                    cases t2 <;> simp [parseStmt] at h
                    · rw [bind_ok_iff] at h
                      rcases h with ⟨rhs, r3, hrhs, hsemi⟩
                      cases r3 with
                      | nil => simp at hsemi
                      | cons t3 r4 =>
                          cases t3 <;> simp at hsemi
                          rcases hsemi with ⟨rfl, rfl⟩
                          have h1 := ihE _ _ _ hrhs
                          simp [yieldStmt, h1, List.append_assoc]
                    · rcases h with ⟨rfl, rfl⟩; rfl
            | lit n =>
                cases r1 with
                | nil => simp [parseStmt] at h
                | cons t2 r2 =>
                    cases t2 <;> simp [parseStmt] at h
                    rcases h with ⟨rfl, rfl⟩; rfl
            | kwReturn =>
                simp only [parseStmt, bind_ok_iff] at h
                rcases h with ⟨e, r2, he, hsemi⟩
                cases r2 with
                | nil => simp at hsemi
                | cons t2 r3 =>
                    cases t2 <;> simp at hsemi
                    rcases hsemi with ⟨rfl, rfl⟩
                    have h1 := ihE _ _ _ he
                    simp [yieldStmt, h1, List.append_assoc]
            | _ => simp [parseStmt] at h
      · intro ts b rest h
        have hstep : (parseStmt f ts).bind (fun st r1 =>
            (parseBody f r1).bind fun restBody r2 => .ok (.cons st restBody) r2) = .ok b rest →
            ts = yieldBody b ++ rest := by
          intro hb
          rw [bind_ok_iff] at hb
          rcases hb with ⟨st, r1, hst, hb2⟩
          rw [bind_ok_iff] at hb2
          rcases hb2 with ⟨rb, r2, hrb, hok⟩
          cases hok
          have h1 := ihS _ _ _ hst
          have h2 := ihB _ _ _ hrb
          simp [yieldBody, h1, h2, List.append_assoc]
        cases ts with
        | nil => exact hstep (by simpa [parseBody] using h)
        | cons t1 r1 =>
            cases t1 with
            | rbrace => simp [parseBody] at h; rcases h with ⟨rfl, rfl⟩; rfl
            | semi => simp [parseBody] at h
            | ident x =>
                cases r1 with
                | nil => exact hstep (by simpa [parseBody] using h)
                | cons t2 r2 =>
                    cases t2 with
                    | rbrace => simp [parseBody] at h; rcases h with ⟨rfl, rfl⟩; rfl
                    | _ => exact hstep (by simpa [parseBody] using h)
            | lit n =>
                cases r1 with
                | nil => exact hstep (by simpa [parseBody] using h)
                | cons t2 r2 =>
                    cases t2 with
                    | rbrace => simp [parseBody] at h; rcases h with ⟨rfl, rfl⟩; rfl
                    | _ => exact hstep (by simpa [parseBody] using h)
            | _ => exact hstep (by simpa [parseBody] using h)
      · intro ts b rest h
        cases ts with
        | nil => simp [parseBlock] at h
        | cons t1 r1 =>
            cases t1 <;> simp [parseBlock] at h
            rw [bind_ok_iff] at h
            rcases h with ⟨bd, r2, hbd, hr2⟩
            cases r2 with
            | nil => simp at hr2
            | cons tok r3 =>
                cases tok <;> simp at hr2
                rcases hr2 with ⟨rfl, rfl⟩
                have h1 := ihB _ _ _ hbd
                simp [yieldBlock, h1, List.append_assoc]

/-- Theorem 5 (Block Soundness): Every successful `parseBlock` produces a valid yield prefix. -/
theorem parseBlock_sound (f : Nat) (ts : List Tok) (b : BlockBody) (rest : List Tok)
    (h : parseBlock f ts = .ok b rest) : ts = yieldBlock b ++ rest :=
  (parse_sound f).2.2.2.2 ts b rest h

/-- Mutual completeness: every well-formed AST parses back deterministically for sufficient fuel. -/
theorem parse_complete (f : Nat) :
    (∀ e rest, depthExpr e < f → parseExpr f (yieldExpr e ++ rest) = .ok e rest) ∧
    (∀ tl rest, depthElseTail tl < f → rest.head? ≠ some .kwElse →
      parseElseTail f (yieldElseTail tl ++ rest) = .ok tl rest) ∧
    (∀ st rest, depthStmt st < f → rest.head? ≠ some .kwElse →
      parseStmt f (yieldStmt st ++ rest) = .ok st rest) ∧
    (∀ b rest, depthBody b < f →
      parseBody f (yieldBody b ++ .rbrace :: rest) = .ok b (.rbrace :: rest)) ∧
    (∀ b rest, depthBody b + 1 < f →
      parseBlock f (yieldBlock b ++ rest) = .ok b rest) := by
  induction f with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  | succ f ih =>
      rcases ih with ⟨ihE, ihT, ihS, ihB, ihBlk⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro e rest hf
        cases e with
        | simple s => cases s <;> rfl
        | ifExpr c t eb =>
            simp only [depthExpr] at hf
            have hc := ihE c ((.lbrace :: yieldBody t ++ [.rbrace]) ++ .kwElse :: (.lbrace :: yieldBody eb ++ [.rbrace]) ++ rest) (by omega)
            have ht := ihBlk t (.kwElse :: (.lbrace :: yieldBody eb ++ [.rbrace]) ++ rest) (by omega)
            have heb := ihBlk eb rest (by omega)
            simp only [yieldExpr, yieldBlock, List.append_assoc, List.cons_append, List.nil_append] at hc ht heb ⊢
            simp [parseExpr, hc, ht, heb, ParseRes.bind]
        | forExpr v it b =>
            simp only [depthExpr] at hf
            have hit := ihE it ((.lbrace :: yieldBody b ++ [.rbrace]) ++ rest) (by omega)
            have hb := ihBlk b rest (by omega)
            simp only [yieldExpr, yieldBlock, List.append_assoc, List.cons_append, List.nil_append] at hit hb ⊢
            simp [parseExpr, hit, hb, ParseRes.bind]
      · intro tl rest hf hne
        cases tl with
        | none =>
            cases rest with
            | nil => rfl
            | cons tok _ =>
                cases tok <;> first | exact absurd rfl hne | rfl
        | elseBlk b =>
            simp only [depthElseTail] at hf
            have hb := ihBlk b rest (by omega)
            simp only [yieldElseTail, yieldBlock, List.append_assoc, List.cons_append, List.nil_append] at hb ⊢
            simp [parseElseTail, hb, ParseRes.bind]
        | elseIf c t r =>
            simp only [depthElseTail] at hf
            have hc := ihE c ((.lbrace :: yieldBody t ++ [.rbrace]) ++ yieldElseTail r ++ rest) (by omega)
            have ht := ihBlk t (yieldElseTail r ++ rest) (by omega)
            have hr := ihT r rest (by omega) hne
            simp only [yieldElseTail, yieldBlock, List.append_assoc, List.cons_append, List.nil_append] at hc ht hr ⊢
            simp [parseElseTail, hc, ht, hr, ParseRes.bind]
      · intro st rest hf hne
        cases st with
        | ifStmt c t tail =>
            simp only [depthStmt] at hf
            have hc := ihE c ((.lbrace :: yieldBody t ++ [.rbrace]) ++ yieldElseTail tail ++ rest) (by omega)
            have ht := ihBlk t (yieldElseTail tail ++ rest) (by omega)
            have htl := ihT tail rest (by omega) hne
            simp only [yieldStmt, yieldBlock, List.append_assoc, List.cons_append, List.nil_append] at hc ht htl ⊢
            simp [parseStmt, hc, ht, htl, ParseRes.bind]
        | forStmt v it b =>
            simp only [depthStmt] at hf
            have hit := ihE it ((.lbrace :: yieldBody b ++ [.rbrace]) ++ rest) (by omega)
            have hb := ihBlk b rest (by omega)
            simp only [yieldStmt, yieldBlock, List.append_assoc, List.cons_append, List.nil_append] at hit hb ⊢
            simp [parseStmt, hit, hb, ParseRes.bind]
        | bind x rhs =>
            simp only [depthStmt] at hf
            have hrhs := ihE rhs (.semi :: rest) (by omega)
            simp only [yieldStmt, List.append_assoc, List.cons_append, List.nil_append] at hrhs ⊢
            simp [parseStmt, hrhs, ParseRes.bind]
        | ret e =>
            simp only [depthStmt] at hf
            have he := ihE e (.semi :: rest) (by omega)
            simp only [yieldStmt, List.append_assoc, List.cons_append, List.nil_append] at he ⊢
            simp [parseStmt, he, ParseRes.bind]
        | exprStmt s =>
            cases s <;> rfl
      · intro b rest hf
        cases b with
        | empty => rfl
        | tail s => cases s <;> rfl
        | cons st rb =>
            simp only [depthBody] at hf
            have hne : (yieldBody rb ++ .rbrace :: rest).head? ≠ some .kwElse :=
              (yieldBody_head_ne_else_and_semi rb rest).1
            have hst := ihS st (yieldBody rb ++ .rbrace :: rest) (by omega) hne
            have hrb := ihB rb rest (by omega)
            cases st with
            | ifStmt c t tail =>
                simp only [yieldBody, yieldStmt, List.append_assoc, List.cons_append, List.nil_append] at hst ⊢
                simp [parseBody, hst, hrb, ParseRes.bind]
            | forStmt v it b' =>
                simp only [yieldBody, yieldStmt, List.append_assoc, List.cons_append, List.nil_append] at hst ⊢
                simp [parseBody, hst, hrb, ParseRes.bind]
            | bind x rhs =>
                simp only [yieldBody, yieldStmt, List.append_assoc, List.cons_append, List.nil_append] at hst ⊢
                simp [parseBody, hst, hrb, ParseRes.bind]
            | ret e =>
                simp only [yieldBody, yieldStmt, List.append_assoc, List.cons_append, List.nil_append] at hst ⊢
                simp [parseBody, hst, hrb, ParseRes.bind]
            | exprStmt s =>
                cases s with
                | var x =>
                    simp only [yieldBody, yieldStmt, yieldSimple, List.cons_append, List.nil_append] at hst ⊢
                    simp [parseBody, hst, hrb, ParseRes.bind]
                | num n =>
                    simp only [yieldBody, yieldStmt, yieldSimple, List.cons_append, List.nil_append] at hst ⊢
                    simp [parseBody, hst, hrb, ParseRes.bind]
      · intro b rest hf
        have hbd := ihB b rest (by omega)
        simp only [yieldBlock, List.append_assoc, List.cons_append, List.nil_append] at hbd ⊢
        simp [parseBlock, hbd, ParseRes.bind]

/-- Theorem 6 (Block Completeness): Every valid block parses back to itself with exact remainder. -/
theorem parseBlock_complete (f : Nat) (b : BlockBody) (rest : List Tok)
    (hf : depthBody b + 1 < f) :
    parseBlock f (yieldBlock b ++ rest) = .ok b rest :=
  (parse_complete f).2.2.2.2 b rest hf

/-- Theorem 7 (Global CFG Unambiguity & Prefix-Freeness): Equal yield prefixes force equal ASTs
    and equal remainders. -/
theorem v091_grammar_unambiguous_and_prefix_free
    (b1 b2 : BlockBody) (r1 r2 : List Tok)
    (heq : yieldBlock b1 ++ r1 = yieldBlock b2 ++ r2) :
    b1 = b2 ∧ r1 = r2 := by
  let f := max (depthBody b1) (depthBody b2) + 2
  have h1 := parseBlock_complete f b1 r1 (by omega)
  have h2 := parseBlock_complete f b2 r2 (by omega)
  rw [heq] at h1
  rw [h1] at h2
  injection h2 with hb hr
  exact ⟨hb, hr⟩

/-- Theorem 8 (Cross-Fuel Determinism): Any two successful parses of the same token stream
    at arbitrary fuels `f1`, `f2` produce identical ASTs and remainders. -/
theorem parseBlock_deterministic_across_fuels
    (f1 f2 : Nat) (ts : List Tok) (b1 b2 : BlockBody) (r1 r2 : List Tok)
    (h1 : parseBlock f1 ts = .ok b1 r1)
    (h2 : parseBlock f2 ts = .ok b2 r2) :
    b1 = b2 ∧ r1 = r2 := by
  have hy1 := parseBlock_sound f1 ts b1 r1 h1
  have hy2 := parseBlock_sound f2 ts b2 r2 h2
  exact v091_grammar_unambiguous_and_prefix_free b1 b2 r1 r2 (hy1.symm.trans hy2)

/-! ## 5. Universal Fail-Closed `E_SYN_EMPTY_STMT` Rejection Theorems -/

/-- Theorem 9: Stray `;` at block start (`{ ; ... }`) always fails closed with `E_SYN_EMPTY_STMT`. -/
theorem stray_semi_at_block_start_rejected (f : Nat) (rest : List Tok) :
    parseBlock (f + 2) (.lbrace :: .semi :: rest) = .err .E_SYN_EMPTY_STMT := rfl

/-- Theorem 10: Universal post-statement semicolon rejection!
    Appending `;` after ANY `yieldStmt st` — which covers:
    - trailing `;` after non-bound `if` (`if c { ... };`)
    - trailing `;` after non-bound `for` (`for v in it { ... };`)
    - double `;;` after `bind` (`x = e;;`), `return` (`return e;;`), or `exprStmt` (`e;;`)
    — deterministically fails closed with `E_SYN_EMPTY_STMT`. -/
theorem trailing_or_double_semi_after_any_stmt_rejected
    (st : Stmt) (rest : List Tok) (f : Nat) (hf : depthStmt st < f) :
    parseBody (f + 1) (yieldStmt st ++ .semi :: rest) = .err .E_SYN_EMPTY_STMT := by
  have hst := (parse_complete f).2.2.1 st (.semi :: rest) hf (by simp)
  cases f with
  | zero => omega
  | succ f' =>
      cases st with
      | ifStmt c t tail =>
          simp only [yieldStmt, List.append_assoc, List.cons_append, List.nil_append] at hst ⊢
          simp [parseBody, hst, ParseRes.bind]
      | forStmt v it b =>
          simp only [yieldStmt, List.append_assoc, List.cons_append, List.nil_append] at hst ⊢
          simp [parseBody, hst, ParseRes.bind]
      | bind x rhs =>
          simp only [yieldStmt, List.append_assoc, List.cons_append, List.nil_append] at hst ⊢
          simp [parseBody, hst, ParseRes.bind]
      | ret e =>
          simp only [yieldStmt, List.append_assoc, List.cons_append, List.nil_append] at hst ⊢
          simp [parseBody, hst, ParseRes.bind]
      | exprStmt s =>
          cases s with
          | var x =>
              simp only [yieldStmt, yieldSimple, List.cons_append, List.nil_append] at hst ⊢
              simp [parseBody, hst, ParseRes.bind]
          | num n =>
              simp only [yieldStmt, yieldSimple, List.cons_append, List.nil_append] at hst ⊢
              simp [parseBody, hst, ParseRes.bind]

/-- Corollary 10a: Trailing `;` after non-bound `if` is rejected with `E_SYN_EMPTY_STMT`. -/
theorem nonbound_if_trailing_semi_rejected
    (c : Expr) (t : BlockBody) (tail : ElseTail) (rest : List Tok)
    (f : Nat) (hf : depthStmt (.ifStmt c t tail) < f) :
    parseBody (f + 1) (yieldStmt (.ifStmt c t tail) ++ .semi :: rest) = .err .E_SYN_EMPTY_STMT :=
  trailing_or_double_semi_after_any_stmt_rejected (.ifStmt c t tail) rest f hf

/-- Corollary 10b: Trailing `;` after non-bound `for` is rejected with `E_SYN_EMPTY_STMT`. -/
theorem nonbound_for_trailing_semi_rejected
    (v : Nat) (it : Expr) (b : BlockBody) (rest : List Tok)
    (f : Nat) (hf : depthStmt (.forStmt v it b) < f) :
    parseBody (f + 1) (yieldStmt (.forStmt v it b) ++ .semi :: rest) = .err .E_SYN_EMPTY_STMT :=
  trailing_or_double_semi_after_any_stmt_rejected (.forStmt v it b) rest f hf

/-- Auxiliary lemma: a non-empty list of statements followed by `.semi :: rest` never starts
    with `.kwElse`. -/
private theorem yieldStmts_semi_head_ne_else (sts : List Stmt) (rest : List Tok) :
    (yieldStmts sts ++ .semi :: rest).head? ≠ some .kwElse := by
  cases sts with
  | nil => simp [yieldStmts]
  | cons st _ =>
      cases st with
      | ifStmt _ _ _ => simp [yieldStmts, yieldStmt]
      | forStmt _ _ _ => simp [yieldStmts, yieldStmt]
      | bind _ _ => simp [yieldStmts, yieldStmt]
      | ret _ => simp [yieldStmts, yieldStmt]
      | exprStmt s => cases s <;> simp [yieldStmts, yieldStmt, yieldSimple]

/-- Theorem 11 (Arbitrary Mid-Block Stray `;` Rejection): For ANY prefix sequence of valid
    statements `sts : List Stmt` followed by a stray `;`, `parseBody` deterministically fails
    closed with `E_SYN_EMPTY_STMT`. -/
theorem mid_block_stray_semi_rejected (sts : List Stmt) (rest : List Tok) :
    ∀ f, depthStmts sts < f →
      parseBody f (yieldStmts sts ++ .semi :: rest) = .err .E_SYN_EMPTY_STMT := by
  induction sts with
  | nil =>
      intro f hf
      cases f with
      | zero => omega
      | succ _ => rfl
  | cons st tail ih =>
      intro f hf
      cases f with
      | zero => omega
      | succ f' =>
          simp only [depthStmts] at hf
          have hst := (parse_complete f').2.2.1 st (yieldStmts tail ++ .semi :: rest)
            (by omega) (yieldStmts_semi_head_ne_else tail rest)
          have hrec := ih f' (by omega)
          cases st with
          | ifStmt c t tl =>
              simp only [yieldStmts, yieldStmt, List.append_assoc, List.cons_append, List.nil_append] at hst ⊢
              simp [parseBody, hst, hrec, ParseRes.bind]
          | forStmt v it b =>
              simp only [yieldStmts, yieldStmt, List.append_assoc, List.cons_append, List.nil_append] at hst ⊢
              simp [parseBody, hst, hrec, ParseRes.bind]
          | bind x rhs =>
              simp only [yieldStmts, yieldStmt, List.append_assoc, List.cons_append, List.nil_append] at hst ⊢
              simp [parseBody, hst, hrec, ParseRes.bind]
          | ret e =>
              simp only [yieldStmts, yieldStmt, List.append_assoc, List.cons_append, List.nil_append] at hst ⊢
              simp [parseBody, hst, hrec, ParseRes.bind]
          | exprStmt s =>
              cases s with
              | var x =>
                  simp only [yieldStmts, yieldStmt, yieldSimple, List.cons_append, List.nil_append] at hst ⊢
                  simp [parseBody, hst, hrec, ParseRes.bind]
              | num n =>
                  simp only [yieldStmts, yieldStmt, yieldSimple, List.cons_append, List.nil_append] at hst ⊢
                  simp [parseBody, hst, hrec, ParseRes.bind]

/-- Theorem 12 (Contrast: Bound `if`/`for` Require `;`): Bound expressions `x = e` without
    trailing `;` are rejected with `E_SYN_MISSING_SEMI`, while bound `x = if ...;` and
    `x = for ...;` with `;` are accepted. -/
theorem bound_expr_missing_semi_rejected (x : Nat) (rhs : Expr) (rest : List Tok)
    (hne : rest.head? ≠ some .semi) (f : Nat) (hf : depthExpr rhs < f) :
    parseBody (f + 2) (.ident x :: .eq :: yieldExpr rhs ++ rest) = .err .E_SYN_MISSING_SEMI := by
  have he := (parse_complete f).1 rhs rest hf
  simp only [List.cons_append] at he ⊢
  simp only [parseBody, parseStmt, he, ParseRes.bind]
  cases rest with
  | nil => rfl
  | cons tok _ =>
      cases tok <;> first | exact absurd rfl hne | rfl

theorem bound_if_and_for_with_semi_accepted
    (x v : Nat) (c it : Expr) (t e b : BlockBody) (f : Nat)
    (hf1 : depthBody (.cons (.bind x (.ifExpr c t e)) .empty) + 1 < f)
    (hf2 : depthBody (.cons (.bind x (.forExpr v it b)) .empty) + 1 < f) :
    parseBlock f (yieldBlock (.cons (.bind x (.ifExpr c t e)) .empty)) =
      .ok (.cons (.bind x (.ifExpr c t e)) .empty) [] ∧
    parseBlock f (yieldBlock (.cons (.bind x (.forExpr v it b)) .empty)) =
      .ok (.cons (.bind x (.forExpr v it b)) .empty) [] :=
  ⟨by simpa using parseBlock_complete f (.cons (.bind x (.ifExpr c t e)) .empty) [] hf1,
   by simpa using parseBlock_complete f (.cons (.bind x (.forExpr v it b)) .empty) [] hf2⟩

/-! ## 6. Negative-Control Counterexamples (`¬ ...`) -/

/-- A hypothetical permissive grammar that allows BOTH empty `;` statements AND optional
    trailing `;` on non-bound `if`. -/
inductive PermissiveStmt where
  | emptySemi
  | ifStmt (hasTrailingSemi : Bool)
  deriving DecidableEq

def yieldPermissive : List PermissiveStmt → List Tok
  | [] => []
  | .emptySemi :: rest => .semi :: yieldPermissive rest
  | .ifStmt false :: rest => [.kwIf, .lit 1, .lbrace, .rbrace] ++ yieldPermissive rest
  | .ifStmt true :: rest => [.kwIf, .lit 1, .lbrace, .rbrace, .semi] ++ yieldPermissive rest

/-- Theorem 13 (Negative Control 1): Allowing both empty `;` statements and optional trailing `;`
    after non-bound `if` makes the grammar AMBIGUOUS (`if 1 { };` has two distinct parses). -/
theorem neg_ctrl_permissive_empty_and_opt_semi_ambiguous :
    ¬ (∀ p1 p2 : List PermissiveStmt, yieldPermissive p1 = yieldPermissive p2 → p1 = p2) := by
  intro hUnambig
  have hEq : yieldPermissive [.ifStmt true] = yieldPermissive [.ifStmt false, .emptySemi] := rfl
  have hSame := hUnambig _ _ hEq
  cases hSame

/-- A hypothetical LL(1) table that permits trailing `;` in `afterNonBoundCtrl` while rejecting
    stray `;` in `blockBodyStart`. -/
def brokenOptSemiTable : BoundaryNT → Tok → LL1Action
  | .afterNonBoundCtrl, .semi => .shiftRequiredSemi
  | nt, la => ll1Table nt la

/-- Theorem 14 (Negative Control 2): Permitting trailing `;` in `afterNonBoundCtrl` breaks
    the LL(1) boundary-state identity (`afterNonBoundCtrl ≠ blockBodyStart` on `.semi`). -/
theorem neg_ctrl_opt_semi_breaks_boundary_identity :
    ¬ (∀ la : Tok, brokenOptSemiTable .afterNonBoundCtrl la = brokenOptSemiTable .blockBodyStart la) := by
  intro hId
  have h := hId .semi
  simp [brokenOptSemiTable, ll1Table] at h

/-! ## 7. Kernel-Checked Concrete Witnesses -/

theorem witness_v091_empty_stmt_rejections :
    parseBlock 10 [.lbrace, .semi, .rbrace] = .err .E_SYN_EMPTY_STMT ∧
    parseBlock 10 [.lbrace, .kwIf, .lit 1, .lbrace, .rbrace, .semi, .rbrace] = .err .E_SYN_EMPTY_STMT ∧
    parseBlock 10 [.lbrace, .kwFor, .ident 0, .kwIn, .ident 1, .lbrace, .rbrace, .semi, .rbrace] =
      .err .E_SYN_EMPTY_STMT ∧
    parseBlock 10 [.lbrace, .ident 0, .eq, .lit 1, .semi, .semi, .rbrace] = .err .E_SYN_EMPTY_STMT ∧
    parseBlock 10 [.lbrace, .kwIf, .lit 1, .lbrace, .rbrace, .lit 42, .rbrace] =
      .ok (.cons (.ifStmt (.simple (.num 1)) .empty .none) (.tail (.num 42))) [] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 8. Zero-Trust Axiom Audits (Standard Lean Core Axioms Only) -/

/-- info: 'ZedVerify.V091EmptyStmtReject.ll1_first_follow_disjoint_and_no_semi' depends on axioms: [propext] -/
#guard_msgs in #print axioms ll1_first_follow_disjoint_and_no_semi
/-- info: 'ZedVerify.V091EmptyStmtReject.ll1_after_nonbound_ctrl_eq_block_start' depends on axioms: [propext] -/
#guard_msgs in #print axioms ll1_after_nonbound_ctrl_eq_block_start
/-- info: 'ZedVerify.V091EmptyStmtReject.ll1_semi_boundary_discipline' depends on axioms: [propext] -/
#guard_msgs in #print axioms ll1_semi_boundary_discipline
/-- info: 'ZedVerify.V091EmptyStmtReject.parseBlock_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parseBlock_sound
/-- info: 'ZedVerify.V091EmptyStmtReject.parseBlock_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parseBlock_complete
/-- info: 'ZedVerify.V091EmptyStmtReject.v091_grammar_unambiguous_and_prefix_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms v091_grammar_unambiguous_and_prefix_free
/-- info: 'ZedVerify.V091EmptyStmtReject.parseBlock_deterministic_across_fuels' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parseBlock_deterministic_across_fuels
/-- info: 'ZedVerify.V091EmptyStmtReject.trailing_or_double_semi_after_any_stmt_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms trailing_or_double_semi_after_any_stmt_rejected
/-- info: 'ZedVerify.V091EmptyStmtReject.mid_block_stray_semi_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mid_block_stray_semi_rejected
/-- info: 'ZedVerify.V091EmptyStmtReject.bound_expr_missing_semi_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bound_expr_missing_semi_rejected
/-- info: 'ZedVerify.V091EmptyStmtReject.neg_ctrl_permissive_empty_and_opt_semi_ambiguous' does not depend on any axioms -/
#guard_msgs in #print axioms neg_ctrl_permissive_empty_and_opt_semi_ambiguous
/-- info: 'ZedVerify.V091EmptyStmtReject.neg_ctrl_opt_semi_breaks_boundary_identity' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_ctrl_opt_semi_breaks_boundary_identity

end ZedVerify.V091EmptyStmtReject
