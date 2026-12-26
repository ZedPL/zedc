/-
  Wave 83 — Autonomous Zero-Trust Lean 4.36.0 Formal Proof
  Repository: ZedPL/zedc
  Module: verify/lean/PostBlitzOptionalSemiGrammarSound.lean

  Post-Blitz Grammar Unambiguity & Zero-Conflict LR(1) Soundness:
  Formally proves that Zed's post-blitz statement/expression grammar combining:
    (A) Optional `;` on non-bound `if`/`for` statements,
    (B) Mandatory `;` on ALL bound expressions (`x = e;`, `initial .acc = e;`,
        `.acc = e;`, `.acc' = e;`, including when `e` is an `if`/`for` expression),
    (C) Fail-closed rejection of empty `;` statements (`E_SYN_EMPTY_STMT`), and
    (D) Mandatory explicit `.acc` / `.acc'` dot-prefix on block fields (strictly
        separated from bare local `acc` bindings/reads, rejecting bare `acc' = e;`)
  is **LR(1)-unambiguous with ZERO shift/reduce and ZERO reduce/reduce conflicts**.

  Structure:
    Section 1 — Surface Tokens, Canonical AST (No EmptyStmt / No BarePrime), & Emitters
    Section 2 — Relational Post-Blitz CFG & Structural Rejection Invariants
    Section 3 — Executable Recursive-Descent Parser, CFG Soundness, Completeness,
                Optional-`;` AST Erasure & Syntactic Unambiguity
    Section 4 — Canonical 25-Production Grammar, Sound NULLABLE/FIRST/FOLLOW Closure,
                65-State LR(0)/SLR(1)/LR(1) Automaton & Zero-Conflict Proof
    Section 5 — Executable Table-Driven LR(1) Shift-Reduce Stack Automaton & Determinism
    Section 6 — Dual-Namespace Block Operational Semantics (`.acc`/`.acc'` vs Locals)
                & Zero Accidental Shadowing
    Section 7 — Master Soundness Composition Theorem
    Section 8 — Positive Witnesses & Constructive Negative-Control Counterexamples
    Section 9 — Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`)

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/PostBlitzOptionalSemiGrammarSound.lean
-/

namespace ZedVerify.PostBlitzOptionalSemiGrammarSound

/-! ============================================================================
    Section 1: Surface Tokens, Canonical AST, Emitters & Lexical Separation
    ============================================================================ -/

/-- Surface tokens for Zed's post-blitz block, statement, and expression grammar. -/
inductive Tok where
  | kwIf
  | kwElse
  | kwFor
  | kwIn
  | kwInitial
  | ident (id : Nat)
  | lit (v : Nat)
  | dot
  | prime
  | eq
  | semi
  | lbrace
  | rbrace
  deriving DecidableEq, Repr

/-- Fail-closed diagnostic error codes produced by the post-blitz parser. -/
inductive ParseErr where
  | emptyStmtRejected
  | missingSemicolon
  | barePrimeRejected
  | unexpectedToken
  | unexpectedEof
  | outOfFuel
  deriving DecidableEq, Repr

/-- Deterministic parse outcome. -/
inductive ParseRes (α : Type) where
  | ok (val : α)
  | err (e : ParseErr)
  deriving DecidableEq, Repr

/-- Canonical Expression AST: strictly separates bare `localVar` from `.fieldRead`. -/
inductive Expr where
  | localVar (id : Nat)
  | fieldRead (id : Nat)
  | lit (v : Nat)
  | ifExpr (cond thenE elseE : Expr)
  | forExpr (var : Nat) (iter bodyE : Expr)
  deriving DecidableEq, Repr

/-- Canonical Statement AST: deliberately contains NO `emptyStmt` and NO bare-prime node. -/
inductive Stmt where
  | localBind (x : Nat) (rhs : Expr)
  | fieldInit (x : Nat) (rhs : Expr)
  | fieldAssign (x : Nat) (rhs : Expr)
  | fieldPrime (x : Nat) (rhs : Expr)
  | ifStmt (cond : Expr) (thenB : List Stmt) (elseB : Option (List Stmt))
  | forStmt (var : Nat) (iter : Expr) (body : List Stmt)
  deriving Repr

/-- Canonical token emitter for expressions. -/
def emitExpr : Expr → List Tok
  | .localVar id => [.ident id]
  | .fieldRead id => [.dot, .ident id]
  | .lit v => [.lit v]
  | .ifExpr c t f =>
      .kwIf :: emitExpr c ++ [.lbrace] ++ emitExpr t ++ [.rbrace, .kwElse, .lbrace] ++ emitExpr f ++ [.rbrace]
  | .forExpr v it b =>
      .kwFor :: .ident v :: .kwIn :: emitExpr it ++ [.lbrace] ++ emitExpr b ++ [.rbrace]

mutual
  /-- Canonical token emitter for statements. `keepOptSemi` controls optional `;` on non-bound `if`/`for`. -/
  def emitStmt (keepOptSemi : Bool) : Stmt → List Tok
    | .localBind x rhs => .ident x :: .eq :: emitExpr rhs ++ [.semi]
    | .fieldInit x rhs => .kwInitial :: .dot :: .ident x :: .eq :: emitExpr rhs ++ [.semi]
    | .fieldAssign x rhs => .dot :: .ident x :: .eq :: emitExpr rhs ++ [.semi]
    | .fieldPrime x rhs => .dot :: .ident x :: .prime :: .eq :: emitExpr rhs ++ [.semi]
    | .ifStmt c t none =>
        .kwIf :: emitExpr c ++ [.lbrace] ++ emitStmts keepOptSemi t ++ [.rbrace]
          ++ (if keepOptSemi then [.semi] else [])
    | .ifStmt c t (some f) =>
        .kwIf :: emitExpr c ++ [.lbrace] ++ emitStmts keepOptSemi t
          ++ [.rbrace, .kwElse, .lbrace] ++ emitStmts keepOptSemi f ++ [.rbrace]
          ++ (if keepOptSemi then [.semi] else [])
    | .forStmt v it b =>
        .kwFor :: .ident v :: .kwIn :: emitExpr it ++ [.lbrace] ++ emitStmts keepOptSemi b ++ [.rbrace]
          ++ (if keepOptSemi then [.semi] else [])

  /-- Canonical token emitter for statement sequences. -/
  def emitStmts (keepOptSemi : Bool) : List Stmt → List Tok
    | [] => []
    | s :: ss => emitStmt keepOptSemi s ++ emitStmts keepOptSemi ss
end

/-- Structural fuel measure for expressions. -/
def exprFuel : Expr → Nat
  | .localVar _ | .fieldRead _ | .lit _ => 1
  | .ifExpr c t f => exprFuel c + exprFuel t + exprFuel f + 1
  | .forExpr _ it b => exprFuel it + exprFuel b + 1

mutual
  /-- Structural fuel measure for statements. -/
  def stmtFuel : Stmt → Nat
    | .localBind _ rhs | .fieldInit _ rhs | .fieldAssign _ rhs | .fieldPrime _ rhs => exprFuel rhs + 1
    | .ifStmt c t none => exprFuel c + stmtsFuel t + 2
    | .ifStmt c t (some f) => exprFuel c + stmtsFuel t + stmtsFuel f + 2
    | .forStmt _ it b => exprFuel it + stmtsFuel b + 2

  /-- Structural fuel measure for statement sequences. -/
  def stmtsFuel : List Stmt → Nat
    | [] => 1
    | s :: ss => stmtFuel s + stmtsFuel ss + 1
end

theorem emitExpr_localVar_ne_fieldRead (x y : Nat) :
    emitExpr (.localVar x) ≠ emitExpr (.fieldRead y) := by
  simp [emitExpr]

theorem emitStmt_localBind_ne_fieldAssign (keep : Bool) (x y : Nat) (e1 e2 : Expr) :
    emitStmt keep (.localBind x e1) ≠ emitStmt keep (.fieldAssign y e2) := by
  simp [emitStmt]

theorem emitStmt_fieldAssign_ne_fieldPrime (keep : Bool) (x y : Nat) (e1 e2 : Expr) :
    emitStmt keep (.fieldAssign x e1) ≠ emitStmt keep (.fieldPrime y e2) := by
  intro h
  simp [emitStmt] at h

/-! ============================================================================
    Section 2: Relational Post-Blitz CFG & Structural Rejection Invariants
    ============================================================================ -/

/-- Relational CFG derivation for post-blitz expressions. -/
inductive ExprYields : Expr → List Tok → Prop where
  | localVar (id : Nat) : ExprYields (.localVar id) [.ident id]
  | fieldRead (id : Nat) : ExprYields (.fieldRead id) [.dot, .ident id]
  | lit (v : Nat) : ExprYields (.lit v) [.lit v]
  | ifExpr {c t f tc tt tf} :
      ExprYields c tc → ExprYields t tt → ExprYields f tf →
      ExprYields (.ifExpr c t f)
        (.kwIf :: tc ++ [.lbrace] ++ tt ++ [.rbrace, .kwElse, .lbrace] ++ tf ++ [.rbrace])
  | forExpr {v it b tit tb} :
      ExprYields it tit → ExprYields b tb →
      ExprYields (.forExpr v it b)
        (.kwFor :: .ident v :: .kwIn :: tit ++ [.lbrace] ++ tb ++ [.rbrace])

mutual
  /-- Relational CFG derivation for post-blitz statements.
      Non-bound `if`/`for` allow `hasSemi ∈ {false, true}`; bound forms require `.semi`. -/
  inductive StmtYields : Stmt → List Tok → Prop where
    | localBind {x rhs tr} :
        ExprYields rhs tr →
        StmtYields (.localBind x rhs) (.ident x :: .eq :: tr ++ [.semi])
    | fieldInit {x rhs tr} :
        ExprYields rhs tr →
        StmtYields (.fieldInit x rhs) (.kwInitial :: .dot :: .ident x :: .eq :: tr ++ [.semi])
    | fieldAssign {x rhs tr} :
        ExprYields rhs tr →
        StmtYields (.fieldAssign x rhs) (.dot :: .ident x :: .eq :: tr ++ [.semi])
    | fieldPrime {x rhs tr} :
        ExprYields rhs tr →
        StmtYields (.fieldPrime x rhs) (.dot :: .ident x :: .prime :: .eq :: tr ++ [.semi])
    | ifNoElse {c t tc tt} (hasSemi : Bool) :
        ExprYields c tc → StmtsYields t tt →
        StmtYields (.ifStmt c t none)
          (.kwIf :: tc ++ [.lbrace] ++ tt ++ [.rbrace] ++ (if hasSemi then [.semi] else []))
    | ifElse {c t f tc tt tf} (hasSemi : Bool) :
        ExprYields c tc → StmtsYields t tt → StmtsYields f tf →
        StmtYields (.ifStmt c t (some f))
          (.kwIf :: tc ++ [.lbrace] ++ tt ++ [.rbrace, .kwElse, .lbrace] ++ tf ++ [.rbrace]
            ++ (if hasSemi then [.semi] else []))
    | forStmt {v it b tit tb} (hasSemi : Bool) :
        ExprYields it tit → StmtsYields b tb →
        StmtYields (.forStmt v it b)
          (.kwFor :: .ident v :: .kwIn :: tit ++ [.lbrace] ++ tb ++ [.rbrace]
            ++ (if hasSemi then [.semi] else []))

  /-- Relational CFG derivation for statement sequences. -/
  inductive StmtsYields : List Stmt → List Tok → Prop where
    | nil : StmtsYields [] []
    | cons {s ss ts tss} :
        StmtYields s ts → StmtsYields ss tss →
        StmtsYields (s :: ss) (ts ++ tss)
end

/-- No valid post-blitz statement can begin with a stray `;`. -/
theorem stmtYields_no_leading_semi {s ts} (h : StmtYields s ts) : ∀ r, ts ≠ .semi :: r := by
  cases h <;> intro r hEq <;> cases hEq

/-- No valid post-blitz statement sequence can begin with a stray `;`. -/
theorem stmtsYields_no_leading_semi {ss ts} (h : StmtsYields ss ts) : ∀ r, ts ≠ .semi :: r := by
  cases h with
  | nil => intro r hEq; cases hEq
  | cons hs _ =>
      intro r hEq
      cases hs <;> cases hEq

/-- No valid post-blitz statement can begin with a bare primed identifier `x' ...`. -/
theorem stmtYields_no_bare_prime {s ts} (h : StmtYields s ts) :
    ∀ x r, ts ≠ .ident x :: .prime :: r := by
  cases h <;> intro x r hEq <;> cases hEq

/-- No valid post-blitz statement sequence can begin with a bare primed identifier `x' ...`. -/
theorem stmtsYields_no_bare_prime {ss ts} (h : StmtsYields ss ts) :
    ∀ x r, ts ≠ .ident x :: .prime :: r := by
  cases h with
  | nil => intro x r hEq; cases hEq
  | cons hs _ =>
      intro x r hEq
      cases hs <;> cases hEq

/-- Every emitted expression is a valid CFG derivation. -/
theorem emitExpr_yields (e : Expr) : ExprYields e (emitExpr e) := by
  induction e with
  | localVar id => exact .localVar id
  | fieldRead id => exact .fieldRead id
  | lit v => exact .lit v
  | ifExpr c t f ihc iht ihf => exact .ifExpr ihc iht ihf
  | forExpr v it b ihit ihb => exact .forExpr ihit ihb

mutual
  /-- Every emitted statement (for either `keepOptSemi` setting) is a valid CFG derivation. -/
  theorem emitStmt_yields (keep : Bool) : ∀ (s : Stmt), StmtYields s (emitStmt keep s)
    | .localBind _ rhs => .localBind (emitExpr_yields rhs)
    | .fieldInit _ rhs => .fieldInit (emitExpr_yields rhs)
    | .fieldAssign _ rhs => .fieldAssign (emitExpr_yields rhs)
    | .fieldPrime _ rhs => .fieldPrime (emitExpr_yields rhs)
    | .ifStmt c t none => .ifNoElse keep (emitExpr_yields c) (emitStmts_yields keep t)
    | .ifStmt c t (some f) =>
        .ifElse keep (emitExpr_yields c) (emitStmts_yields keep t) (emitStmts_yields keep f)
    | .forStmt _ it b => .forStmt keep (emitExpr_yields it) (emitStmts_yields keep b)

  /-- Every emitted statement list is a valid CFG derivation. -/
  theorem emitStmts_yields (keep : Bool) : ∀ (ss : List Stmt), StmtsYields ss (emitStmts keep ss)
    | [] => .nil
    | s :: ss => .cons (emitStmt_yields keep s) (emitStmts_yields keep ss)
end

/-! ============================================================================
    Section 3: Executable Recursive-Descent Parser, Soundness, Completeness,
               Optional-`;` AST Erasure & Syntactic Unambiguity
    ============================================================================ -/

/-- Consume an optional trailing `;` after a non-bound `if`/`for` statement. -/
def eatOptSemi : List Tok → List Tok
  | .semi :: rest => rest
  | rest => rest

/-- Executable fuel-indexed predictive parser for post-blitz expressions. -/
def parseExpr : Nat → List Tok → ParseRes (Expr × List Tok)
  | 0, _ => .err .outOfFuel
  | _ + 1, [] => .err .unexpectedEof
  | _ + 1, .ident id :: rest => .ok (.localVar id, rest)
  | _ + 1, .dot :: .ident id :: rest => .ok (.fieldRead id, rest)
  | _ + 1, .dot :: [] => .err .unexpectedEof
  | _ + 1, .dot :: _ :: _ => .err .unexpectedToken
  | _ + 1, .lit v :: rest => .ok (.lit v, rest)
  | fuel + 1, .kwIf :: rest =>
      match parseExpr fuel rest with
      | .err e => .err e
      | .ok (c, .lbrace :: r1) =>
          match parseExpr fuel r1 with
          | .err e => .err e
          | .ok (t, .rbrace :: .kwElse :: .lbrace :: r2) =>
              match parseExpr fuel r2 with
              | .err e => .err e
              | .ok (f, .rbrace :: r3) => .ok (.ifExpr c t f, r3)
              | .ok (_, []) => .err .unexpectedEof
              | .ok (_, _ :: _) => .err .unexpectedToken
          | .ok (_, []) => .err .unexpectedEof
          | .ok (_, _ :: _) => .err .unexpectedToken
      | .ok (_, []) => .err .unexpectedEof
      | .ok (_, _ :: _) => .err .unexpectedToken
  | fuel + 1, .kwFor :: .ident v :: .kwIn :: rest =>
      match parseExpr fuel rest with
      | .err e => .err e
      | .ok (it, .lbrace :: r1) =>
          match parseExpr fuel r1 with
          | .err e => .err e
          | .ok (b, .rbrace :: r2) => .ok (.forExpr v it b, r2)
          | .ok (_, []) => .err .unexpectedEof
          | .ok (_, _ :: _) => .err .unexpectedToken
      | .ok (_, []) => .err .unexpectedEof
      | .ok (_, _ :: _) => .err .unexpectedToken
  | _ + 1, .kwFor :: _ => .err .unexpectedToken
  | _ + 1, _ :: _ => .err .unexpectedToken

mutual
  /-- Executable fuel-indexed predictive parser for post-blitz statements.
      Rejects stray `;` with `.emptyStmtRejected`, bare `x' =` with `.barePrimeRejected`,
      and missing `;` on bound forms with `.missingSemicolon`. -/
  def parseStmt : Nat → List Tok → ParseRes (Stmt × List Tok)
    | 0, _ => .err .outOfFuel
    | _ + 1, [] => .err .unexpectedEof
    | _ + 1, .semi :: _ => .err .emptyStmtRejected
    | _ + 1, .ident _ :: .prime :: _ => .err .barePrimeRejected
    | fuel + 1, .ident x :: .eq :: rest =>
        match parseExpr fuel rest with
        | .err e => .err e
        | .ok (rhs, .semi :: r1) => .ok (.localBind x rhs, r1)
        | .ok (_, _) => .err .missingSemicolon
    | _ + 1, .ident _ :: _ => .err .unexpectedToken
    | fuel + 1, .kwInitial :: .dot :: .ident x :: .eq :: rest =>
        match parseExpr fuel rest with
        | .err e => .err e
        | .ok (rhs, .semi :: r1) => .ok (.fieldInit x rhs, r1)
        | .ok (_, _) => .err .missingSemicolon
    | _ + 1, .kwInitial :: _ => .err .unexpectedToken
    | fuel + 1, .dot :: .ident x :: .eq :: rest =>
        match parseExpr fuel rest with
        | .err e => .err e
        | .ok (rhs, .semi :: r1) => .ok (.fieldAssign x rhs, r1)
        | .ok (_, _) => .err .missingSemicolon
    | fuel + 1, .dot :: .ident x :: .prime :: .eq :: rest =>
        match parseExpr fuel rest with
        | .err e => .err e
        | .ok (rhs, .semi :: r1) => .ok (.fieldPrime x rhs, r1)
        | .ok (_, _) => .err .missingSemicolon
    | _ + 1, .dot :: _ => .err .unexpectedToken
    | fuel + 1, .kwIf :: rest =>
        match parseExpr fuel rest with
        | .err e => .err e
        | .ok (c, .lbrace :: r1) =>
            match parseStmts fuel r1 with
            | .err e => .err e
            | .ok (thenB, .rbrace :: .kwElse :: .lbrace :: r2) =>
                match parseStmts fuel r2 with
                | .err e => .err e
                | .ok (elseB, .rbrace :: r3) =>
                    .ok (.ifStmt c thenB (some elseB), eatOptSemi r3)
                | .ok (_, []) => .err .unexpectedEof
                | .ok (_, _ :: _) => .err .unexpectedToken
            | .ok (thenB, .rbrace :: r2) =>
                .ok (.ifStmt c thenB none, eatOptSemi r2)
            | .ok (_, []) => .err .unexpectedEof
            | .ok (_, _ :: _) => .err .unexpectedToken
        | .ok (_, []) => .err .unexpectedEof
        | .ok (_, _ :: _) => .err .unexpectedToken
    | fuel + 1, .kwFor :: .ident v :: .kwIn :: rest =>
        match parseExpr fuel rest with
        | .err e => .err e
        | .ok (it, .lbrace :: r1) =>
            match parseStmts fuel r1 with
            | .err e => .err e
            | .ok (body, .rbrace :: r2) =>
                .ok (.forStmt v it body, eatOptSemi r2)
            | .ok (_, []) => .err .unexpectedEof
            | .ok (_, _ :: _) => .err .unexpectedToken
        | .ok (_, []) => .err .unexpectedEof
        | .ok (_, _ :: _) => .err .unexpectedToken
    | _ + 1, .kwFor :: _ => .err .unexpectedToken
    | _ + 1, _ :: _ => .err .unexpectedToken

  /-- Executable parser for a statement sequence up to `}` or end-of-input. -/
  def parseStmts : Nat → List Tok → ParseRes (List Stmt × List Tok)
    | 0, _ => .err .outOfFuel
    | _ + 1, [] => .ok ([], [])
    | _ + 1, .rbrace :: rest => .ok ([], .rbrace :: rest)
    | _ + 1, .semi :: _ => .err .emptyStmtRejected
    | fuel + 1, ts =>
        match parseStmt fuel ts with
        | .err e => .err e
        | .ok (s, rest) =>
            match parseStmts fuel rest with
            | .err e => .err e
            | .ok (ss, rest2) => .ok (s :: ss, rest2)
end

/-- Top-level program parser requiring complete consumption of the token stream. -/
def parseProgram (ts : List Tok) : ParseRes (List Stmt) :=
  match parseStmts (ts.length + 1) ts with
  | .err e => .err e
  | .ok (ss, []) => .ok ss
  | .ok (_, _ :: _) => .err .unexpectedToken

/-- CFG Soundness of `parseExpr`: every successful parse corresponds to an `ExprYields` prefix. -/
theorem parseExpr_sound : ∀ fuel ts e rest,
    parseExpr fuel ts = .ok (e, rest) →
    ∃ consumed, ts = consumed ++ rest ∧ ExprYields e consumed := by
  intro fuel
  induction fuel with
  | zero => intro ts e rest h; cases h
  | succ f ih =>
      intro ts e rest h
      cases ts with
      | nil => cases h
      | cons t1 r1 =>
          cases t1 with
          | ident id =>
              simp [parseExpr] at h
              rcases h with ⟨rfl, rfl⟩
              exact ⟨[.ident id], rfl, .localVar id⟩
          | lit v =>
              simp [parseExpr] at h
              rcases h with ⟨rfl, rfl⟩
              exact ⟨[.lit v], rfl, .lit v⟩
          | dot =>
              cases r1 with
              | nil => cases h
              | cons t2 r2 =>
                  cases t2 with
                  | ident id =>
                      simp [parseExpr] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact ⟨[.dot, .ident id], rfl, .fieldRead id⟩
                  | _ => cases h
          | kwIf =>
              simp only [parseExpr] at h
              cases hc : parseExpr f r1 with
              | err err => rw [hc] at h; cases h
              | ok p1 =>
                  rw [hc] at h
                  rcases p1 with ⟨c, r2⟩
                  cases r2 with
                  | nil => cases h
                  | cons t2 r3 =>
                      cases t2 with
                      | lbrace =>
                          dsimp only at h
                          cases ht : parseExpr f r3 with
                          | err err => rw [ht] at h; cases h
                          | ok p2 =>
                              rw [ht] at h
                              rcases p2 with ⟨t, r4⟩
                              cases r4 with
                              | nil => cases h
                              | cons t3 r5 =>
                                  cases t3 with
                                  | rbrace =>
                                      cases r5 with
                                      | nil => cases h
                                      | cons t4 r6 =>
                                          cases t4 with
                                          | kwElse =>
                                              cases r6 with
                                              | nil => cases h
                                              | cons t5 r7 =>
                                                  cases t5 with
                                                  | lbrace =>
                                                      dsimp only at h
                                                      cases hf : parseExpr f r7 with
                                                      | err err => rw [hf] at h; cases h
                                                      | ok p3 =>
                                                          rw [hf] at h
                                                          rcases p3 with ⟨fe, r8⟩
                                                          cases r8 with
                                                          | nil => cases h
                                                          | cons t6 r9 =>
                                                              cases t6 with
                                                              | rbrace =>
                                                                  simp at h
                                                                  rcases h with ⟨rfl, rfl⟩
                                                                  rcases ih _ _ _ hc with ⟨tc, htc, hyc⟩
                                                                  rcases ih _ _ _ ht with ⟨tt, htt, hyt⟩
                                                                  rcases ih _ _ _ hf with ⟨tf, htf, hyf⟩
                                                                  refine ⟨.kwIf :: tc ++ [.lbrace] ++ tt ++ [.rbrace, .kwElse, .lbrace] ++ tf ++ [.rbrace], ?_, .ifExpr hyc hyt hyf⟩
                                                                  rw [htc, htt, htf]
                                                                  simp [List.append_assoc]
                                                              | _ => cases h
                                                  | _ => cases h
                                          | _ => cases h
                                  | _ => cases h
                      | _ => cases h
          | kwFor =>
              cases r1 with
              | nil => cases h
              | cons t2 r2 =>
                  cases t2 with
                  | ident v =>
                      cases r2 with
                      | nil => cases h
                      | cons t3 r3 =>
                          cases t3 with
                          | kwIn =>
                              simp only [parseExpr] at h
                              cases hit : parseExpr f r3 with
                              | err err => rw [hit] at h; cases h
                              | ok p1 =>
                                  rw [hit] at h
                                  rcases p1 with ⟨it, r4⟩
                                  cases r4 with
                                  | nil => cases h
                                  | cons t4 r5 =>
                                      cases t4 with
                                      | lbrace =>
                                          dsimp only at h
                                          cases hb : parseExpr f r5 with
                                          | err err => rw [hb] at h; cases h
                                          | ok p2 =>
                                              rw [hb] at h
                                              rcases p2 with ⟨b, r6⟩
                                              cases r6 with
                                              | nil => cases h
                                              | cons t5 r7 =>
                                                  cases t5 with
                                                  | rbrace =>
                                                      simp at h
                                                      rcases h with ⟨rfl, rfl⟩
                                                      rcases ih _ _ _ hit with ⟨tit, htit, hyit⟩
                                                      rcases ih _ _ _ hb with ⟨tb, htb, hyb⟩
                                                      refine ⟨.kwFor :: .ident v :: .kwIn :: tit ++ [.lbrace] ++ tb ++ [.rbrace], ?_, .forExpr hyit hyb⟩
                                                      rw [htit, htb]
                                                      simp [List.append_assoc]
                                                  | _ => cases h
                                      | _ => cases h
                          | _ => cases h
                  | _ => cases h
          | _ => cases h

/-- Helper relating `eatOptSemi` to an existential optional-semicolon token list. -/
theorem eatOptSemi_spec (ts : List Tok) :
    ∃ (hasSemi : Bool), ts = (if hasSemi then [.semi] else []) ++ eatOptSemi ts := by
  cases ts with
  | nil => exact ⟨false, rfl⟩
  | cons t r =>
      cases t with
      | semi => exact ⟨true, rfl⟩
      | _ => exact ⟨false, rfl⟩

/-- Combined CFG soundness of `parseStmt` and `parseStmts` by induction on fuel. -/
theorem parseStmt_and_stmts_sound : ∀ fuel,
    (∀ ts s rest, parseStmt fuel ts = .ok (s, rest) →
      ∃ consumed, ts = consumed ++ rest ∧ StmtYields s consumed) ∧
    (∀ ts ss rest, parseStmts fuel ts = .ok (ss, rest) →
      ∃ consumed, ts = consumed ++ rest ∧ StmtsYields ss consumed) := by
  intro fuel
  induction fuel with
  | zero =>
      constructor
      · intro ts s rest h; cases h
      · intro ts ss rest h; cases h
  | succ f ih =>
      rcases ih with ⟨ihStmt, ihStmts⟩
      constructor
      · intro ts s rest h
        cases ts with
        | nil => cases h
        | cons t1 r1 =>
            cases t1 with
            | semi => cases h
            | ident x =>
                cases r1 with
                | nil => cases h
                | cons t2 r2 =>
                    cases t2 with
                    | prime => cases h
                    | eq =>
                        simp only [parseStmt] at h
                        cases he : parseExpr f r2 with
                        | err err => rw [he] at h; cases h
                        | ok p =>
                            rw [he] at h
                            rcases p with ⟨rhs, r3⟩
                            cases r3 with
                            | nil => cases h
                            | cons t3 r4 =>
                                cases t3 with
                                | semi =>
                                    simp at h
                                    rcases h with ⟨rfl, rfl⟩
                                    rcases parseExpr_sound f _ _ _ he with ⟨tr, htr, hyr⟩
                                    refine ⟨.ident x :: .eq :: tr ++ [.semi], ?_, .localBind hyr⟩
                                    rw [htr]; simp [List.append_assoc]
                                | _ => cases h
                    | _ => cases h
            | kwInitial =>
                cases r1 with
                | nil => cases h
                | cons t2 r2 =>
                    cases t2 with
                    | dot =>
                        cases r2 with
                        | nil => cases h
                        | cons t3 r3 =>
                            cases t3 with
                            | ident x =>
                                cases r3 with
                                | nil => cases h
                                | cons t4 r4 =>
                                    cases t4 with
                                    | eq =>
                                        simp only [parseStmt] at h
                                        cases he : parseExpr f r4 with
                                        | err err => rw [he] at h; cases h
                                        | ok p =>
                                            rw [he] at h
                                            rcases p with ⟨rhs, r5⟩
                                            cases r5 with
                                            | nil => cases h
                                            | cons t5 r6 =>
                                                cases t5 with
                                                | semi =>
                                                    simp at h
                                                    rcases h with ⟨rfl, rfl⟩
                                                    rcases parseExpr_sound f _ _ _ he with ⟨tr, htr, hyr⟩
                                                    refine ⟨.kwInitial :: .dot :: .ident x :: .eq :: tr ++ [.semi], ?_, .fieldInit hyr⟩
                                                    rw [htr]; simp [List.append_assoc]
                                                | _ => cases h
                                    | _ => cases h
                            | _ => cases h
                    | _ => cases h
            | dot =>
                cases r1 with
                | nil => cases h
                | cons t2 r2 =>
                    cases t2 with
                    | ident x =>
                        cases r2 with
                        | nil => cases h
                        | cons t3 r3 =>
                            cases t3 with
                            | eq =>
                                simp only [parseStmt] at h
                                cases he : parseExpr f r3 with
                                | err err => rw [he] at h; cases h
                                | ok p =>
                                    rw [he] at h
                                    rcases p with ⟨rhs, r4⟩
                                    cases r4 with
                                    | nil => cases h
                                    | cons t4 r5 =>
                                        cases t4 with
                                        | semi =>
                                            simp at h
                                            rcases h with ⟨rfl, rfl⟩
                                            rcases parseExpr_sound f _ _ _ he with ⟨tr, htr, hyr⟩
                                            refine ⟨.dot :: .ident x :: .eq :: tr ++ [.semi], ?_, .fieldAssign hyr⟩
                                            rw [htr]; simp [List.append_assoc]
                                        | _ => cases h
                            | prime =>
                                cases r3 with
                                | nil => cases h
                                | cons t4 r4 =>
                                    cases t4 with
                                    | eq =>
                                        simp only [parseStmt] at h
                                        cases he : parseExpr f r4 with
                                        | err err => rw [he] at h; cases h
                                        | ok p =>
                                            rw [he] at h
                                            rcases p with ⟨rhs, r5⟩
                                            cases r5 with
                                            | nil => cases h
                                            | cons t5 r6 =>
                                                cases t5 with
                                                | semi =>
                                                    simp at h
                                                    rcases h with ⟨rfl, rfl⟩
                                                    rcases parseExpr_sound f _ _ _ he with ⟨tr, htr, hyr⟩
                                                    refine ⟨.dot :: .ident x :: .prime :: .eq :: tr ++ [.semi], ?_, .fieldPrime hyr⟩
                                                    rw [htr]; simp [List.append_assoc]
                                                | _ => cases h
                                    | _ => cases h
                            | _ => cases h
                    | _ => cases h
            | kwIf =>
                simp only [parseStmt] at h
                cases hc : parseExpr f r1 with
                | err err => rw [hc] at h; cases h
                | ok p1 =>
                    rw [hc] at h
                    rcases p1 with ⟨c, r2⟩
                    cases r2 with
                    | nil => cases h
                    | cons t2 r3 =>
                        cases t2 with
                        | lbrace =>
                            dsimp only at h
                            cases ht : parseStmts f r3 with
                            | err err => rw [ht] at h; cases h
                            | ok p2 =>
                                rw [ht] at h
                                rcases p2 with ⟨thenB, r4⟩
                                cases r4 with
                                | nil => cases h
                                | cons t3 r5 =>
                                    cases t3 with
                                    | rbrace =>
                                        cases r5 with
                                        | cons t4 r6 =>
                                            cases ht4 : t4 with
                                            | kwElse =>
                                                cases r6 with
                                                | cons t5 r7 =>
                                                    cases ht5 : t5 with
                                                    | lbrace =>
                                                        rw [ht4, ht5] at h
                                                        dsimp only at h
                                                        cases hf : parseStmts f r7 with
                                                        | err err => rw [hf] at h; cases h
                                                        | ok p3 =>
                                                            rw [hf] at h
                                                            rcases p3 with ⟨elseB, r8⟩
                                                            cases r8 with
                                                            | nil => cases h
                                                            | cons t6 r9 =>
                                                                cases t6 with
                                                                | rbrace =>
                                                                    simp at h
                                                                    rcases h with ⟨rfl, rfl⟩
                                                                    rcases parseExpr_sound f _ _ _ hc with ⟨tc, htc, hyc⟩
                                                                    rcases ihStmts _ _ _ ht with ⟨tt, htt, hyt⟩
                                                                    rcases ihStmts _ _ _ hf with ⟨tf, htf, hyf⟩
                                                                    rcases eatOptSemi_spec r9 with ⟨hs, hhs⟩
                                                                    refine ⟨.kwIf :: tc ++ [.lbrace] ++ tt ++ [.rbrace, .kwElse, .lbrace] ++ tf ++ [.rbrace] ++ (if hs then [.semi] else []), ?_, .ifElse hs hyc hyt hyf⟩
                                                                    rw [htc, htt, htf]; conv => lhs; rw [hhs]
                                                                    simp [List.append_assoc, ht4, ht5]
                                                                | _ => cases h
                                                    | _ =>
                                                        rw [ht4, ht5] at h
                                                        simp [eatOptSemi] at h
                                                        rcases h with ⟨rfl, rfl⟩
                                                        rcases parseExpr_sound f _ _ _ hc with ⟨tc, htc, hyc⟩
                                                        rcases ihStmts _ _ _ ht with ⟨tt, htt, hyt⟩
                                                        refine ⟨.kwIf :: tc ++ [.lbrace] ++ tt ++ [.rbrace] ++ [], ?_, .ifNoElse false hyc hyt⟩
                                                        rw [htc, htt, ht4, ht5]
                                                        simp [List.append_assoc]
                                                | nil =>
                                                    rw [ht4] at h
                                                    simp [eatOptSemi] at h
                                                    rcases h with ⟨rfl, rfl⟩
                                                    rcases parseExpr_sound f _ _ _ hc with ⟨tc, htc, hyc⟩
                                                    rcases ihStmts _ _ _ ht with ⟨tt, htt, hyt⟩
                                                    refine ⟨.kwIf :: tc ++ [.lbrace] ++ tt ++ [.rbrace] ++ [], ?_, .ifNoElse false hyc hyt⟩
                                                    rw [htc, htt, ht4]
                                                    simp [List.append_assoc]
                                            | _ =>
                                                rw [ht4] at h
                                                simp at h
                                                rcases h with ⟨rfl, rfl⟩
                                                rcases parseExpr_sound f _ _ _ hc with ⟨tc, htc, hyc⟩
                                                rcases ihStmts _ _ _ ht with ⟨tt, htt, hyt⟩
                                                rcases eatOptSemi_spec (t4 :: r6) with ⟨hs, hhs⟩
                                                refine ⟨.kwIf :: tc ++ [.lbrace] ++ tt ++ [.rbrace] ++ (if hs then [.semi] else []), ?_, .ifNoElse hs hyc hyt⟩
                                                rw [htc, htt]; conv => lhs; rw [hhs]
                                                rw [ht4]
                                                simp [List.append_assoc]
                                        | nil =>
                                            simp at h
                                            rcases h with ⟨rfl, rfl⟩
                                            rcases parseExpr_sound f _ _ _ hc with ⟨tc, htc, hyc⟩
                                            rcases ihStmts _ _ _ ht with ⟨tt, htt, hyt⟩
                                            refine ⟨.kwIf :: tc ++ [.lbrace] ++ tt ++ [.rbrace] ++ [], ?_, .ifNoElse false hyc hyt⟩
                                            rw [htc, htt]; simp [List.append_assoc, eatOptSemi]
                                    | _ => cases h
                        | _ => cases h
            | kwFor =>
                cases r1 with
                | nil => cases h
                | cons t2 r2 =>
                    cases t2 with
                    | ident v =>
                        cases r2 with
                        | nil => cases h
                        | cons t3 r3 =>
                            cases t3 with
                            | kwIn =>
                                simp only [parseStmt] at h
                                cases hit : parseExpr f r3 with
                                | err err => rw [hit] at h; cases h
                                | ok p1 =>
                                    rw [hit] at h
                                    rcases p1 with ⟨it, r4⟩
                                    cases r4 with
                                    | nil => cases h
                                    | cons t4 r5 =>
                                        cases t4 with
                                        | lbrace =>
                                            dsimp only at h
                                            cases hb : parseStmts f r5 with
                                            | err err => rw [hb] at h; cases h
                                            | ok p2 =>
                                                rw [hb] at h
                                                rcases p2 with ⟨body, r6⟩
                                                cases r6 with
                                                | nil => cases h
                                                | cons t5 r7 =>
                                                    cases t5 with
                                                    | rbrace =>
                                                        simp at h
                                                        rcases h with ⟨rfl, rfl⟩
                                                        rcases parseExpr_sound f _ _ _ hit with ⟨tit, htit, hyit⟩
                                                        rcases ihStmts _ _ _ hb with ⟨tb, htb, hyb⟩
                                                        rcases eatOptSemi_spec r7 with ⟨hs, hhs⟩
                                                        refine ⟨.kwFor :: .ident v :: .kwIn :: tit ++ [.lbrace] ++ tb ++ [.rbrace] ++ (if hs then [.semi] else []), ?_, .forStmt hs hyit hyb⟩
                                                        rw [htit, htb]; conv => lhs; rw [hhs]
                                                        simp [List.append_assoc]
                                                    | _ => cases h
                                        | _ => cases h
                            | _ => cases h
                    | _ => cases h
            | _ => cases h
      · intro ts ss rest h
        cases ts with
        | nil =>
            simp [parseStmts] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨[], rfl, .nil⟩
        | cons t1 r1 =>
            cases ht1 : t1 with
            | rbrace =>
                rw [ht1] at h
                simp [parseStmts] at h
                rcases h with ⟨rfl, rfl⟩
                exact ⟨[], rfl, .nil⟩
            | semi => rw [ht1] at h; cases h
            | _ =>
                have hparse : parseStmts (f + 1) (t1 :: r1) =
                    match parseStmt f (t1 :: r1) with
                    | .err e => .err e
                    | .ok (s, rest) =>
                        match parseStmts f rest with
                        | .err e => .err e
                        | .ok (ss, rest2) => .ok (s :: ss, rest2) := by
                  rw [ht1]; rfl
                rw [hparse] at h
                cases hs : parseStmt f (t1 :: r1) with
                | err err => rw [hs] at h; cases h
                | ok p1 =>
                    rw [hs] at h
                    rcases p1 with ⟨s, r2⟩
                    dsimp only at h
                    cases hss : parseStmts f r2 with
                    | err err => rw [hss] at h; cases h
                    | ok p2 =>
                        rw [hss] at h
                        rcases p2 with ⟨ss', r3⟩
                        simp at h
                        rcases h with ⟨rfl, rfl⟩
                        rcases ihStmt _ _ _ hs with ⟨c1, hc1, hy1⟩
                        rcases ihStmts _ _ _ hss with ⟨c2, hc2, hy2⟩
                        refine ⟨c1 ++ c2, ?_, .cons hy1 hy2⟩
                        rw [← ht1, hc1, hc2, List.append_assoc]

/-- Top-level program parser soundness. -/
theorem parseProgram_sound {ts ss} (h : parseProgram ts = .ok ss) : StmtsYields ss ts := by
  unfold parseProgram at h
  cases hp : parseStmts (ts.length + 1) ts with
  | err _ => rw [hp] at h; cases h
  | ok p =>
      rw [hp] at h
      rcases p with ⟨ss', rest⟩
      cases rest with
      | nil =>
          simp at h; subst h
          rcases (parseStmt_and_stmts_sound (ts.length + 1)).2 ts ss' [] hp with ⟨c, hc, hy⟩
          simp at hc; subst hc; exact hy
      | cons _ _ => cases h

/-- Safe lookahead after an optional-semicolon `if`/`for` statement (no stray `;` or `else`). -/
def safeFollow : List Tok → Prop
  | [] => True
  | t :: _ => t ≠ .semi ∧ t ≠ .kwElse

/-- Completeness of `parseExpr` with respect to `ExprYields` for any trailing suffix. -/
theorem parseExpr_complete {e ts} (h : ExprYields e ts) :
    ∀ fuel rest, exprFuel e ≤ fuel → parseExpr fuel (ts ++ rest) = .ok (e, rest) := by
  induction h with
  | localVar id =>
      intro fuel rest hf
      cases fuel with
      | zero => simp [exprFuel] at hf
      | succ f => simp [parseExpr]
  | fieldRead id =>
      intro fuel rest hf
      cases fuel with
      | zero => simp [exprFuel] at hf
      | succ f => simp [parseExpr]
  | lit v =>
      intro fuel rest hf
      cases fuel with
      | zero => simp [exprFuel] at hf
      | succ f => simp [parseExpr]
  | @ifExpr c t f tc tt tf hc ht hf ihc iht ihf =>
      intro fuel rest hfuel
      cases fuel with
      | zero => simp [exprFuel] at hfuel
      | succ f =>
          simp [exprFuel] at hfuel
          have h1 := ihc f (.lbrace :: (tt ++ .rbrace :: .kwElse :: .lbrace :: (tf ++ .rbrace :: rest))) (by omega)
          have h2 := iht f (.rbrace :: .kwElse :: .lbrace :: (tf ++ .rbrace :: rest)) (by omega)
          have h3 := ihf f (.rbrace :: rest) (by omega)
          simp only [List.cons_append, List.append_assoc, List.nil_append, parseExpr]
          rw [h1]; simp only []
          rw [h2]; simp only []
          rw [h3]
  | @forExpr v it b tit tb hit hb ihit ihb =>
      intro fuel rest hfuel
      cases fuel with
      | zero => simp [exprFuel] at hfuel
      | succ f =>
          simp [exprFuel] at hfuel
          have h1 := ihit f (.lbrace :: (tb ++ .rbrace :: rest)) (by omega)
          have h2 := ihb f (.rbrace :: rest) (by omega)
          simp only [List.cons_append, List.append_assoc, List.nil_append, parseExpr]
          rw [h1]; simp only []
          rw [h2]

/-- A valid statement list always satisfies `safeFollow` (neither `;` nor `else` can start a statement). -/
theorem stmtsYields_safeFollow {ss ts} (h : StmtsYields ss ts) :
    ∀ rest, safeFollow rest → safeFollow (ts ++ rest) := by
  intro rest hrest
  cases h with
  | nil => simpa using hrest
  | cons hs _ =>
      cases hs <;> simp [safeFollow]

/-- Combined completeness of `parseStmt` and `parseStmts` with respect to `StmtYields`/`StmtsYields`. -/
theorem parseStmt_and_stmts_complete :
    (∀ {s ts}, StmtYields s ts → ∀ fuel rest, stmtFuel s ≤ fuel → safeFollow rest →
      parseStmt fuel (ts ++ rest) = .ok (s, rest)) ∧
    (∀ {ss ts}, StmtsYields ss ts → ∀ fuel rest, stmtsFuel ss ≤ fuel →
      (rest = [] ∨ ∃ r', rest = .rbrace :: r') →
      parseStmts fuel (ts ++ rest) = .ok (ss, rest)) := by
  constructor
  · intro s ts h
    -- Prove mutually via StmtYields.recOn
    refine @StmtYields.rec
      (motive_1 := fun s ts _ => ∀ fuel rest, stmtFuel s ≤ fuel → safeFollow rest →
        parseStmt fuel (ts ++ rest) = .ok (s, rest))
      (motive_2 := fun ss ts _ => ∀ fuel rest, stmtsFuel ss ≤ fuel →
        (rest = [] ∨ ∃ r', rest = .rbrace :: r') →
        parseStmts fuel (ts ++ rest) = .ok (ss, rest))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ s ts h
    · -- localBind
      intro x rhs tr hrhs fuel rest hf _
      cases fuel with
      | zero => simp [stmtFuel] at hf
      | succ f =>
          simp [stmtFuel] at hf
          simp only [List.cons_append, List.append_assoc, List.nil_append, parseStmt]
          rw [parseExpr_complete hrhs f (.semi :: rest) hf]
    · -- fieldInit
      intro x rhs tr hrhs fuel rest hf _
      cases fuel with
      | zero => simp [stmtFuel] at hf
      | succ f =>
          simp [stmtFuel] at hf
          simp only [List.cons_append, List.append_assoc, List.nil_append, parseStmt]
          rw [parseExpr_complete hrhs f (.semi :: rest) hf]
    · -- fieldAssign
      intro x rhs tr hrhs fuel rest hf _
      cases fuel with
      | zero => simp [stmtFuel] at hf
      | succ f =>
          simp [stmtFuel] at hf
          simp only [List.cons_append, List.append_assoc, List.nil_append, parseStmt]
          rw [parseExpr_complete hrhs f (.semi :: rest) hf]
    · -- fieldPrime
      intro x rhs tr hrhs fuel rest hf _
      cases fuel with
      | zero => simp [stmtFuel] at hf
      | succ f =>
          simp [stmtFuel] at hf
          simp only [List.cons_append, List.append_assoc, List.nil_append, parseStmt]
          rw [parseExpr_complete hrhs f (.semi :: rest) hf]
    · -- ifNoElse
      intro c t tc tt hasSemi hc _ iht fuel rest hf hsafe
      cases fuel with
      | zero => simp [stmtFuel] at hf
      | succ f =>
          simp [stmtFuel] at hf
          have h1 := parseExpr_complete hc f (.lbrace :: (tt ++ .rbrace :: ((if hasSemi then [.semi] else []) ++ rest))) (by omega)
          have h2 := iht f (.rbrace :: ((if hasSemi then [.semi] else []) ++ rest)) (by omega) (Or.inr ⟨_, rfl⟩)
          simp only [List.cons_append, List.append_assoc, List.nil_append, parseStmt]
          rw [h1]; simp only []
          rw [h2]
          cases hasSemi with
          | true => rfl
          | false =>
              cases rest with
              | nil => rfl
              | cons r0 rs =>
                  simp [safeFollow] at hsafe
                  rcases hsafe with ⟨hneSemi, hneElse⟩
                  cases r0 <;> simp_all [eatOptSemi]
    · -- ifElse
      intro c t fn tc tt tf hasSemi hc _ _ iht ihf fuel rest hf hsafe
      cases fuel with
      | zero => simp [stmtFuel] at hf
      | succ f =>
          simp [stmtFuel] at hf
          have h1 := parseExpr_complete hc f (.lbrace :: (tt ++ .rbrace :: .kwElse :: .lbrace :: (tf ++ .rbrace :: ((if hasSemi then [.semi] else []) ++ rest)))) (by omega)
          have h2 := iht f (.rbrace :: .kwElse :: .lbrace :: (tf ++ .rbrace :: ((if hasSemi then [.semi] else []) ++ rest))) (by omega) (Or.inr ⟨_, rfl⟩)
          have h3 := ihf f (.rbrace :: ((if hasSemi then [.semi] else []) ++ rest)) (by omega) (Or.inr ⟨_, rfl⟩)
          simp only [List.cons_append, List.append_assoc, List.nil_append, parseStmt]
          rw [h1]; simp only []
          rw [h2]; simp only []
          rw [h3]; simp only []
          cases hasSemi with
          | true => rfl
          | false =>
              cases rest with
              | nil => rfl
              | cons r0 rs =>
                  simp [safeFollow] at hsafe
                  rcases hsafe with ⟨hneSemi, _⟩
                  cases r0 <;> simp_all [eatOptSemi]
    · -- forStmt
      intro v it b tit tb hasSemi hit _ ihb fuel rest hf hsafe
      cases fuel with
      | zero => simp [stmtFuel] at hf
      | succ f =>
          simp [stmtFuel] at hf
          have h1 := parseExpr_complete hit f (.lbrace :: (tb ++ .rbrace :: ((if hasSemi then [.semi] else []) ++ rest))) (by omega)
          have h2 := ihb f (.rbrace :: ((if hasSemi then [.semi] else []) ++ rest)) (by omega) (Or.inr ⟨_, rfl⟩)
          simp only [List.cons_append, List.append_assoc, List.nil_append, parseStmt]
          rw [h1]; simp only []
          rw [h2]
          cases hasSemi with
          | true => rfl
          | false =>
              cases rest with
              | nil => rfl
              | cons r0 rs =>
                  simp [safeFollow] at hsafe
                  rcases hsafe with ⟨hneSemi, _⟩
                  cases r0 <;> simp_all [eatOptSemi]
    · -- nil
      intro fuel rest hf hrest
      cases fuel with
      | zero => simp [stmtsFuel] at hf
      | succ f =>
          rcases hrest with rfl | ⟨r', rfl⟩ <;> simp [parseStmts]
    · -- cons
      intro s ss ts tss hs hss ihs ihss fuel rest hf hrest
      cases fuel with
      | zero => simp [stmtsFuel] at hf
      | succ f =>
          simp [stmtsFuel] at hf
          have hrestSafe : safeFollow rest := by
            rcases hrest with rfl | ⟨r', rfl⟩ <;> simp [safeFollow]
          have hsafe := stmtsYields_safeFollow hss rest hrestSafe
          have h1 := ihs f (tss ++ rest) (by omega) hsafe
          have h2 := ihss f rest (by omega) hrest
          have hnotNil : ts ++ (tss ++ rest) ≠ [] := by
            cases hs <;> simp
          have hnotRbrace : ∀ r', ts ++ (tss ++ rest) ≠ .rbrace :: r' := by
            cases hs <;> intro r' <;> simp
          have hnotSemi : ∀ r', ts ++ (tss ++ rest) ≠ .semi :: r' := by
            cases hs <;> intro r' <;> simp
          cases hts : ts ++ (tss ++ rest) with
          | nil => exact absurd hts hnotNil
          | cons t0 r0 =>
              cases t0 with
              | rbrace => exact absurd hts (hnotRbrace r0)
              | semi => exact absurd hts (hnotSemi r0)
              | _ =>
                  rw [List.append_assoc, hts]
                  simp only [parseStmts]
                  rw [← hts, h1]
                  simp only []
                  rw [h2]
  · intro ss ts h
    refine @StmtsYields.rec
      (motive_1 := fun s ts _ => ∀ fuel rest, stmtFuel s ≤ fuel → safeFollow rest →
        parseStmt fuel (ts ++ rest) = .ok (s, rest))
      (motive_2 := fun ss ts _ => ∀ fuel rest, stmtsFuel ss ≤ fuel →
        (rest = [] ∨ ∃ r', rest = .rbrace :: r') →
        parseStmts fuel (ts ++ rest) = .ok (ss, rest))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ss ts h
    · intro x rhs tr hrhs fuel rest hf _
      cases fuel with
      | zero => simp [stmtFuel] at hf
      | succ f =>
          simp [stmtFuel] at hf
          simp only [List.cons_append, List.append_assoc, List.nil_append, parseStmt]
          rw [parseExpr_complete hrhs f (.semi :: rest) hf]
    · intro x rhs tr hrhs fuel rest hf _
      cases fuel with
      | zero => simp [stmtFuel] at hf
      | succ f =>
          simp [stmtFuel] at hf
          simp only [List.cons_append, List.append_assoc, List.nil_append, parseStmt]
          rw [parseExpr_complete hrhs f (.semi :: rest) hf]
    · intro x rhs tr hrhs fuel rest hf _
      cases fuel with
      | zero => simp [stmtFuel] at hf
      | succ f =>
          simp [stmtFuel] at hf
          simp only [List.cons_append, List.append_assoc, List.nil_append, parseStmt]
          rw [parseExpr_complete hrhs f (.semi :: rest) hf]
    · intro x rhs tr hrhs fuel rest hf _
      cases fuel with
      | zero => simp [stmtFuel] at hf
      | succ f =>
          simp [stmtFuel] at hf
          simp only [List.cons_append, List.append_assoc, List.nil_append, parseStmt]
          rw [parseExpr_complete hrhs f (.semi :: rest) hf]
    · intro c t tc tt hasSemi hc _ iht fuel rest hf hsafe
      cases fuel with
      | zero => simp [stmtFuel] at hf
      | succ f =>
          simp [stmtFuel] at hf
          have h1 := parseExpr_complete hc f (.lbrace :: (tt ++ .rbrace :: ((if hasSemi then [.semi] else []) ++ rest))) (by omega)
          have h2 := iht f (.rbrace :: ((if hasSemi then [.semi] else []) ++ rest)) (by omega) (Or.inr ⟨_, rfl⟩)
          simp only [List.cons_append, List.append_assoc, List.nil_append, parseStmt]
          rw [h1]; simp only []
          rw [h2]
          cases hasSemi with
          | true => rfl
          | false =>
              cases rest with
              | nil => rfl
              | cons r0 rs =>
                  simp [safeFollow] at hsafe
                  rcases hsafe with ⟨hneSemi, hneElse⟩
                  cases r0 <;> simp_all [eatOptSemi]
    · intro c t fn tc tt tf hasSemi hc _ _ iht ihf fuel rest hf hsafe
      cases fuel with
      | zero => simp [stmtFuel] at hf
      | succ f =>
          simp [stmtFuel] at hf
          have h1 := parseExpr_complete hc f (.lbrace :: (tt ++ .rbrace :: .kwElse :: .lbrace :: (tf ++ .rbrace :: ((if hasSemi then [.semi] else []) ++ rest)))) (by omega)
          have h2 := iht f (.rbrace :: .kwElse :: .lbrace :: (tf ++ .rbrace :: ((if hasSemi then [.semi] else []) ++ rest))) (by omega) (Or.inr ⟨_, rfl⟩)
          have h3 := ihf f (.rbrace :: ((if hasSemi then [.semi] else []) ++ rest)) (by omega) (Or.inr ⟨_, rfl⟩)
          simp only [List.cons_append, List.append_assoc, List.nil_append, parseStmt]
          rw [h1]; simp only []
          rw [h2]; simp only []
          rw [h3]; simp only []
          cases hasSemi with
          | true => rfl
          | false =>
              cases rest with
              | nil => rfl
              | cons r0 rs =>
                  simp [safeFollow] at hsafe
                  rcases hsafe with ⟨hneSemi, _⟩
                  cases r0 <;> simp_all [eatOptSemi]
    · intro v it b tit tb hasSemi hit _ ihb fuel rest hf hsafe
      cases fuel with
      | zero => simp [stmtFuel] at hf
      | succ f =>
          simp [stmtFuel] at hf
          have h1 := parseExpr_complete hit f (.lbrace :: (tb ++ .rbrace :: ((if hasSemi then [.semi] else []) ++ rest))) (by omega)
          have h2 := ihb f (.rbrace :: ((if hasSemi then [.semi] else []) ++ rest)) (by omega) (Or.inr ⟨_, rfl⟩)
          simp only [List.cons_append, List.append_assoc, List.nil_append, parseStmt]
          rw [h1]; simp only []
          rw [h2]
          cases hasSemi with
          | true => rfl
          | false =>
              cases rest with
              | nil => rfl
              | cons r0 rs =>
                  simp [safeFollow] at hsafe
                  rcases hsafe with ⟨hneSemi, _⟩
                  cases r0 <;> simp_all [eatOptSemi]
    · intro fuel rest hf hrest
      cases fuel with
      | zero => simp [stmtsFuel] at hf
      | succ f =>
          rcases hrest with rfl | ⟨r', rfl⟩ <;> simp [parseStmts]
    · intro s ss ts tss hs hss ihs ihss fuel rest hf hrest
      cases fuel with
      | zero => simp [stmtsFuel] at hf
      | succ f =>
          simp [stmtsFuel] at hf
          have hrestSafe : safeFollow rest := by
            rcases hrest with rfl | ⟨r', rfl⟩ <;> simp [safeFollow]
          have hsafe := stmtsYields_safeFollow hss rest hrestSafe
          have h1 := ihs f (tss ++ rest) (by omega) hsafe
          have h2 := ihss f rest (by omega) hrest
          have hnotNil : ts ++ (tss ++ rest) ≠ [] := by
            cases hs <;> simp
          have hnotRbrace : ∀ r', ts ++ (tss ++ rest) ≠ .rbrace :: r' := by
            cases hs <;> intro r' <;> simp
          have hnotSemi : ∀ r', ts ++ (tss ++ rest) ≠ .semi :: r' := by
            cases hs <;> intro r' <;> simp
          cases hts : ts ++ (tss ++ rest) with
          | nil => exact absurd hts hnotNil
          | cons t0 r0 =>
              cases t0 with
              | rbrace => exact absurd hts (hnotRbrace r0)
              | semi => exact absurd hts (hnotSemi r0)
              | _ =>
                  rw [List.append_assoc, hts]
                  simp only [parseStmts]
                  rw [← hts, h1]
                  simp only []
                  rw [h2]

/-- Round-trip completeness for emitted statement lists (both with and without optional `;`). -/
theorem parseStmts_emitStmts_roundtrip (keep : Bool) (ss : List Stmt) (fuel : Nat)
    (hf : stmtsFuel ss ≤ fuel) :
    parseStmts fuel (emitStmts keep ss) = .ok (ss, []) := by
  have h := parseStmt_and_stmts_complete.2 (emitStmts_yields keep ss) fuel [] hf (Or.inl rfl)
  simpa using h

/-- Optional-`;` AST Erasure: emitting with `keepOptSemi = true` or `false` parses to the EXACT same AST. -/
theorem opt_semi_ast_erasure (ss : List Stmt) (fuel : Nat) (hf : stmtsFuel ss ≤ fuel) :
    parseStmts fuel (emitStmts true ss) = parseStmts fuel (emitStmts false ss) := by
  rw [parseStmts_emitStmts_roundtrip true ss fuel hf,
      parseStmts_emitStmts_roundtrip false ss fuel hf]

/-- Syntactic Unambiguity for Expressions: every derivable token stream has a UNIQUE `Expr` AST. -/
theorem exprYields_unambiguous {e1 e2 ts}
    (h1 : ExprYields e1 ts) (h2 : ExprYields e2 ts) : e1 = e2 := by
  let fuel := max (exprFuel e1) (exprFuel e2)
  have p1 := parseExpr_complete h1 fuel [] (Nat.le_max_left _ _)
  have p2 := parseExpr_complete h2 fuel [] (Nat.le_max_right _ _)
  simp at p1 p2
  rw [p1] at p2
  cases p2
  rfl

/-- Syntactic Unambiguity for Statement Sequences: every derivable token stream has a UNIQUE `List Stmt` AST. -/
theorem stmtsYields_unambiguous {ss1 ss2 ts}
    (h1 : StmtsYields ss1 ts) (h2 : StmtsYields ss2 ts) : ss1 = ss2 := by
  let fuel := max (stmtsFuel ss1) (stmtsFuel ss2)
  have p1 := parseStmt_and_stmts_complete.2 h1 fuel [] (Nat.le_max_left _ _) (Or.inl rfl)
  have p2 := parseStmt_and_stmts_complete.2 h2 fuel [] (Nat.le_max_right _ _) (Or.inl rfl)
  simp at p1 p2
  rw [p1] at p2
  cases p2
  rfl

/-- Fail-closed rejection: leading stray `;` is rejected with `.emptyStmtRejected`. -/
theorem parseStmts_rejects_empty_stmt (fuel : Nat) (rest : List Tok) :
    parseStmts (fuel + 1) (.semi :: rest) = .err .emptyStmtRejected := by
  simp [parseStmts]

/-- Fail-closed rejection: bare primed update `x' = rhs;` is rejected with `.barePrimeRejected`. -/
theorem parseStmt_rejects_bare_prime (fuel x : Nat) (rest : List Tok) :
    parseStmt (fuel + 1) (.ident x :: .prime :: rest) = .err .barePrimeRejected := by
  simp [parseStmt]

/-- Fail-closed rejection: bound local `x = rhs` without trailing `;` is rejected with `.missingSemicolon`. -/
theorem parseStmt_rejects_localBind_missing_semi (fuel x : Nat) (rhs : Expr) (rest : List Tok)
    (hf : exprFuel rhs ≤ fuel) (hnoSemi : ∀ r', rest ≠ .semi :: r') :
    parseStmt (fuel + 1) (.ident x :: .eq :: emitExpr rhs ++ rest) = .err .missingSemicolon := by
  have he := parseExpr_complete (emitExpr_yields rhs) fuel rest hf
  simp only [List.cons_append]
  unfold parseStmt
  rw [he]
  cases rest with
  | nil => rfl
  | cons t r =>
      cases t with
      | semi => exact absurd rfl (hnoSemi r)
      | _ => rfl

/-- Fail-closed rejection: bound `.acc = rhs` without trailing `;` is rejected with `.missingSemicolon`. -/
theorem parseStmt_rejects_fieldAssign_missing_semi (fuel x : Nat) (rhs : Expr) (rest : List Tok)
    (hf : exprFuel rhs ≤ fuel) (hnoSemi : ∀ r', rest ≠ .semi :: r') :
    parseStmt (fuel + 1) (.dot :: .ident x :: .eq :: emitExpr rhs ++ rest) = .err .missingSemicolon := by
  have he := parseExpr_complete (emitExpr_yields rhs) fuel rest hf
  simp only [List.cons_append]
  unfold parseStmt
  rw [he]
  cases rest with
  | nil => rfl
  | cons t r =>
      cases t with
      | semi => exact absurd rfl (hnoSemi r)
      | _ => rfl

/-- Fail-closed rejection: bound `.acc' = rhs` without trailing `;` is rejected with `.missingSemicolon`. -/
theorem parseStmt_rejects_fieldPrime_missing_semi (fuel x : Nat) (rhs : Expr) (rest : List Tok)
    (hf : exprFuel rhs ≤ fuel) (hnoSemi : ∀ r', rest ≠ .semi :: r') :
    parseStmt (fuel + 1) (.dot :: .ident x :: .prime :: .eq :: emitExpr rhs ++ rest) = .err .missingSemicolon := by
  have he := parseExpr_complete (emitExpr_yields rhs) fuel rest hf
  simp only [List.cons_append]
  unfold parseStmt
  rw [he]
  cases rest with
  | nil => rfl
  | cons t r =>
      cases t with
      | semi => exact absurd rfl (hnoSemi r)
      | _ => rfl

/-! ============================================================================
    Section 4: Canonical 25-Production Grammar, Sound NULLABLE/FIRST/FOLLOW
               Closure, 65-State LR(0)/SLR(1)/LR(1) Automaton & Zero Conflicts
    ============================================================================ -/

/-- Terminal token classes for the canonical LR(1) grammar. -/
inductive Term where
  | kwIf | kwElse | kwFor | kwIn | kwInitial
  | ident | lit | dot | prime | eq | semi | lbrace | rbrace | eof
  deriving DecidableEq, Repr

/-- Nonterminal symbols of the 25-production post-blitz grammar. -/
inductive NonTerm where
  | sAug | prog | stmts | stmt | optSemi
  | ifStmt | forStmt | block
  | localBind | fieldInit | fieldAssign | fieldPrime
  | expr
  deriving DecidableEq, Repr

/-- Grammar symbol (terminal or nonterminal). -/
inductive Sym where
  | t (tok : Term)
  | nt (n : NonTerm)
  deriving DecidableEq, Repr

/-- Project a surface token to its terminal class. -/
def tokToTerm : Tok → Term
  | .kwIf => .kwIf | .kwElse => .kwElse | .kwFor => .kwFor
  | .kwIn => .kwIn | .kwInitial => .kwInitial
  | .ident _ => .ident | .lit _ => .lit | .dot => .dot | .prime => .prime
  | .eq => .eq | .semi => .semi | .lbrace => .lbrace | .rbrace => .rbrace

/-- Complete list of all 14 terminals. -/
def allTerms : List Term :=
  [.kwIf, .kwElse, .kwFor, .kwIn, .kwInitial, .ident, .lit, .dot, .prime, .eq, .semi, .lbrace, .rbrace, .eof]

/-- Complete list of all 13 nonterminals. -/
def allNonTerms : List NonTerm :=
  [.sAug, .prog, .stmts, .stmt, .optSemi, .ifStmt, .forStmt, .block,
   .localBind, .fieldInit, .fieldAssign, .fieldPrime, .expr]

/-- Production IDs `0..24` of the augmented post-blitz CFG. -/
def allProds : List Nat := List.range 25

/-- Left-hand side nonterminal for each of the 25 productions. -/
def prodLHS : Nat → NonTerm
  | 0  => .sAug
  | 1  => .prog
  | 2  => .stmts
  | 3  => .stmts
  | 4  => .stmt
  | 5  => .stmt
  | 6  => .stmt
  | 7  => .stmt
  | 8  => .stmt
  | 9  => .stmt
  | 10 => .optSemi
  | 11 => .optSemi
  | 12 => .ifStmt
  | 13 => .ifStmt
  | 14 => .forStmt
  | 15 => .block
  | 16 => .localBind
  | 17 => .fieldInit
  | 18 => .fieldAssign
  | 19 => .fieldPrime
  | 20 => .expr
  | 21 => .expr
  | 22 => .expr
  | 23 => .expr
  | 24 => .expr
  | _  => .sAug

/-- Right-hand side symbol sequence for each of the 25 productions. -/
def prodRHS : Nat → List Sym
  | 0  => [.nt .prog]
  | 1  => [.nt .stmts]
  | 2  => []
  | 3  => [.nt .stmts, .nt .stmt]
  | 4  => [.nt .ifStmt, .nt .optSemi]
  | 5  => [.nt .forStmt, .nt .optSemi]
  | 6  => [.nt .localBind]
  | 7  => [.nt .fieldInit]
  | 8  => [.nt .fieldAssign]
  | 9  => [.nt .fieldPrime]
  | 10 => [.t .semi]
  | 11 => []
  | 12 => [.t .kwIf, .nt .expr, .nt .block]
  | 13 => [.t .kwIf, .nt .expr, .nt .block, .t .kwElse, .nt .block]
  | 14 => [.t .kwFor, .t .ident, .t .kwIn, .nt .expr, .nt .block]
  | 15 => [.t .lbrace, .nt .stmts, .t .rbrace]
  | 16 => [.t .ident, .t .eq, .nt .expr, .t .semi]
  | 17 => [.t .kwInitial, .t .dot, .t .ident, .t .eq, .nt .expr, .t .semi]
  | 18 => [.t .dot, .t .ident, .t .eq, .nt .expr, .t .semi]
  | 19 => [.t .dot, .t .ident, .t .prime, .t .eq, .nt .expr, .t .semi]
  | 20 => [.t .ident]
  | 21 => [.t .dot, .t .ident]
  | 22 => [.t .lit]
  | 23 => [.t .kwIf, .nt .expr, .t .lbrace, .nt .expr, .t .rbrace, .t .kwElse, .t .lbrace, .nt .expr, .t .rbrace]
  | 24 => [.t .kwFor, .t .ident, .t .kwIn, .nt .expr, .t .lbrace, .nt .expr, .t .rbrace]
  | _  => []

/-- Exact `NULLABLE` predicate for nonterminals. -/
def nullableNT : NonTerm → Bool
  | .sAug | .prog | .stmts | .optSemi => true
  | _ => false

/-- Exact `FIRST` sets for nonterminals. -/
def firstNT : NonTerm → List Term
  | .sAug | .prog | .stmts | .stmt => [.kwIf, .kwFor, .ident, .kwInitial, .dot]
  | .optSemi => [.semi]
  | .ifStmt => [.kwIf]
  | .forStmt => [.kwFor]
  | .block => [.lbrace]
  | .localBind => [.ident]
  | .fieldInit => [.kwInitial]
  | .fieldAssign | .fieldPrime => [.dot]
  | .expr => [.ident, .dot, .lit, .kwIf, .kwFor]

/-- Exact `FOLLOW` sets for nonterminals. -/
def followNT : NonTerm → List Term
  | .sAug | .prog => [.eof]
  | .stmts | .stmt | .optSemi | .localBind | .fieldInit | .fieldAssign | .fieldPrime =>
      [.dot, .eof, .kwFor, .ident, .kwIf, .kwInitial, .rbrace]
  | .ifStmt | .forStmt =>
      [.dot, .eof, .kwFor, .ident, .kwIf, .kwInitial, .rbrace, .semi]
  | .block =>
      [.dot, .kwElse, .eof, .kwFor, .ident, .kwIf, .kwInitial, .rbrace, .semi]
  | .expr => [.lbrace, .rbrace, .semi]

/-- `NULLABLE` lifted to symbols and symbol sequences. -/
def symNullable : Sym → Bool
  | .t _ => false
  | .nt n => nullableNT n

def seqNullable : List Sym → Bool
  | [] => true
  | s :: rest => symNullable s && seqNullable rest

/-- `FIRST` lifted to symbols and symbol sequences. -/
def symFirst : Sym → List Term
  | .t a => [a]
  | .nt n => firstNT n

def seqFirst : List Sym → List Term
  | [] => []
  | s :: rest => if symNullable s then symFirst s ++ seqFirst rest else symFirst s

/-- Soundness checker: `nullableNT` is closed under all 25 productions. -/
def checkNullableClosed : Bool :=
  allProds.all fun p =>
    !(seqNullable (prodRHS p)) || nullableNT (prodLHS p)

/-- Soundness checker: `firstNT` is closed under all 25 productions. -/
def checkFirstClosed : Bool :=
  allProds.all fun p =>
    (seqFirst (prodRHS p)).all fun a => a ∈ firstNT (prodLHS p)

/-- Soundness checker: `followNT` is closed under all 25 productions (`eof ∈ FOLLOW(sAug)` + suffix rules). -/
def checkFollowSuffix (lhs : NonTerm) : List Sym → Bool
  | [] => true
  | .t _ :: rest => checkFollowSuffix lhs rest
  | .nt B :: rest =>
      let f1 := (seqFirst rest).all fun a => a ∈ followNT B
      let f2 := !(seqNullable rest) || (followNT lhs).all fun a => a ∈ followNT B
      f1 && f2 && checkFollowSuffix lhs rest

def checkFollowClosed : Bool :=
  (.eof ∈ followNT .sAug) &&
  allProds.all fun p => checkFollowSuffix (prodLHS p) (prodRHS p)

theorem nullable_closure_sound : checkNullableClosed = true := by decide
theorem first_closure_sound : checkFirstClosed = true := by decide
theorem follow_closure_sound : checkFollowClosed = true := by decide

/-- Key structural separation: `;` is NOT in `FIRST(Stmt)` (empty `;` statements rejected). -/
theorem semi_not_in_first_stmt : Term.semi ∉ firstNT .stmt := by decide

/-- Key structural separation: `;` is NOT in `FOLLOW(OptSemi)` (eliminates optional-`;` S/R conflict). -/
theorem semi_not_in_follow_optSemi : Term.semi ∉ followNT .optSemi := by decide

/-- Key structural separation: `else` is NOT in `FOLLOW(IfStmt)` (eliminates dangling-else S/R conflict). -/
theorem else_not_in_follow_ifStmt : Term.kwElse ∉ followNT .ifStmt := by decide

/-- An LR(0) item `⟨prod, dot⟩`. -/
structure Lr0Item where
  prod : Nat
  dot : Nat
  deriving DecidableEq, Repr

/-- An LR(1) item `⟨prod, dot, la⟩`. -/
structure Lr1Item where
  prod : Nat
  dot : Nat
  la : Term
  deriving DecidableEq, Repr

/-- Symbol immediately after the dot in an LR(0) item, if any. -/
def itemNextSym (it : Lr0Item) : Option Sym :=
  (prodRHS it.prod)[it.dot]?

def lr0States : List (List Lr0Item) := [
  [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], -- S0
  [⟨0, 1⟩], -- S1
  [⟨1, 1⟩, ⟨3, 1⟩, ⟨4, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨7, 0⟩, ⟨8, 0⟩, ⟨9, 0⟩, ⟨12, 0⟩, ⟨13, 0⟩, ⟨14, 0⟩, ⟨16, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩, ⟨19, 0⟩], -- S2
  [⟨18, 1⟩, ⟨19, 1⟩], -- S3
  [⟨8, 1⟩], -- S4
  [⟨7, 1⟩], -- S5
  [⟨9, 1⟩], -- S6
  [⟨5, 1⟩, ⟨10, 0⟩, ⟨11, 0⟩], -- S7
  [⟨16, 1⟩], -- S8
  [⟨4, 1⟩, ⟨10, 0⟩, ⟨11, 0⟩], -- S9
  [⟨14, 1⟩], -- S10
  [⟨12, 1⟩, ⟨13, 1⟩, ⟨20, 0⟩, ⟨21, 0⟩, ⟨22, 0⟩, ⟨23, 0⟩, ⟨24, 0⟩], -- S11
  [⟨17, 1⟩], -- S12
  [⟨6, 1⟩], -- S13
  [⟨3, 2⟩], -- S14
  [⟨18, 2⟩, ⟨19, 2⟩], -- S15
  [⟨5, 2⟩], -- S16
  [⟨10, 1⟩], -- S17
  [⟨16, 2⟩, ⟨20, 0⟩, ⟨21, 0⟩, ⟨22, 0⟩, ⟨23, 0⟩, ⟨24, 0⟩], -- S18
  [⟨4, 2⟩], -- S19
  [⟨14, 2⟩], -- S20
  [⟨21, 1⟩], -- S21
  [⟨12, 2⟩, ⟨13, 2⟩, ⟨15, 0⟩], -- S22
  [⟨20, 1⟩], -- S23
  [⟨24, 1⟩], -- S24
  [⟨20, 0⟩, ⟨21, 0⟩, ⟨22, 0⟩, ⟨23, 0⟩, ⟨23, 1⟩, ⟨24, 0⟩], -- S25
  [⟨22, 1⟩], -- S26
  [⟨17, 2⟩], -- S27
  [⟨18, 3⟩, ⟨20, 0⟩, ⟨21, 0⟩, ⟨22, 0⟩, ⟨23, 0⟩, ⟨24, 0⟩], -- S28
  [⟨19, 3⟩], -- S29
  [⟨16, 3⟩], -- S30
  [⟨14, 3⟩, ⟨20, 0⟩, ⟨21, 0⟩, ⟨22, 0⟩, ⟨23, 0⟩, ⟨24, 0⟩], -- S31
  [⟨21, 2⟩], -- S32
  [⟨12, 3⟩, ⟨13, 3⟩], -- S33
  [⟨2, 0⟩, ⟨3, 0⟩, ⟨15, 1⟩], -- S34
  [⟨24, 2⟩], -- S35
  [⟨23, 2⟩], -- S36
  [⟨17, 3⟩], -- S37
  [⟨18, 4⟩], -- S38
  [⟨19, 4⟩, ⟨20, 0⟩, ⟨21, 0⟩, ⟨22, 0⟩, ⟨23, 0⟩, ⟨24, 0⟩], -- S39
  [⟨16, 4⟩], -- S40
  [⟨14, 4⟩, ⟨15, 0⟩], -- S41
  [⟨13, 4⟩, ⟨15, 0⟩], -- S42
  [⟨3, 1⟩, ⟨4, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨7, 0⟩, ⟨8, 0⟩, ⟨9, 0⟩, ⟨12, 0⟩, ⟨13, 0⟩, ⟨14, 0⟩, ⟨15, 2⟩, ⟨16, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩, ⟨19, 0⟩], -- S43
  [⟨20, 0⟩, ⟨21, 0⟩, ⟨22, 0⟩, ⟨23, 0⟩, ⟨24, 0⟩, ⟨24, 3⟩], -- S44
  [⟨20, 0⟩, ⟨21, 0⟩, ⟨22, 0⟩, ⟨23, 0⟩, ⟨23, 3⟩, ⟨24, 0⟩], -- S45
  [⟨17, 4⟩, ⟨20, 0⟩, ⟨21, 0⟩, ⟨22, 0⟩, ⟨23, 0⟩, ⟨24, 0⟩], -- S46
  [⟨18, 5⟩], -- S47
  [⟨19, 5⟩], -- S48
  [⟨14, 5⟩], -- S49
  [⟨13, 5⟩], -- S50
  [⟨15, 3⟩], -- S51
  [⟨24, 4⟩], -- S52
  [⟨23, 4⟩], -- S53
  [⟨17, 5⟩], -- S54
  [⟨19, 6⟩], -- S55
  [⟨20, 0⟩, ⟨21, 0⟩, ⟨22, 0⟩, ⟨23, 0⟩, ⟨24, 0⟩, ⟨24, 5⟩], -- S56
  [⟨23, 5⟩], -- S57
  [⟨17, 6⟩], -- S58
  [⟨24, 6⟩], -- S59
  [⟨23, 6⟩], -- S60
  [⟨24, 7⟩], -- S61
  [⟨20, 0⟩, ⟨21, 0⟩, ⟨22, 0⟩, ⟨23, 0⟩, ⟨23, 7⟩, ⟨24, 0⟩], -- S62
  [⟨23, 8⟩], -- S63
  [⟨23, 9⟩] -- S64
]

def lr0GotoFn : Nat → Sym → Option Nat
  | 0, .nt .prog => some 1
  | 0, .nt .stmts => some 2
  | 2, .t .dot => some 3
  | 2, .nt .fieldAssign => some 4
  | 2, .nt .fieldInit => some 5
  | 2, .nt .fieldPrime => some 6
  | 2, .nt .forStmt => some 7
  | 2, .t .ident => some 8
  | 2, .nt .ifStmt => some 9
  | 2, .t .kwFor => some 10
  | 2, .t .kwIf => some 11
  | 2, .t .kwInitial => some 12
  | 2, .nt .localBind => some 13
  | 2, .nt .stmt => some 14
  | 3, .t .ident => some 15
  | 7, .nt .optSemi => some 16
  | 7, .t .semi => some 17
  | 8, .t .eq => some 18
  | 9, .nt .optSemi => some 19
  | 9, .t .semi => some 17
  | 10, .t .ident => some 20
  | 11, .t .dot => some 21
  | 11, .nt .expr => some 22
  | 11, .t .ident => some 23
  | 11, .t .kwFor => some 24
  | 11, .t .kwIf => some 25
  | 11, .t .lit => some 26
  | 12, .t .dot => some 27
  | 15, .t .eq => some 28
  | 15, .t .prime => some 29
  | 18, .t .dot => some 21
  | 18, .nt .expr => some 30
  | 18, .t .ident => some 23
  | 18, .t .kwFor => some 24
  | 18, .t .kwIf => some 25
  | 18, .t .lit => some 26
  | 20, .t .kwIn => some 31
  | 21, .t .ident => some 32
  | 22, .nt .block => some 33
  | 22, .t .lbrace => some 34
  | 24, .t .ident => some 35
  | 25, .t .dot => some 21
  | 25, .nt .expr => some 36
  | 25, .t .ident => some 23
  | 25, .t .kwFor => some 24
  | 25, .t .kwIf => some 25
  | 25, .t .lit => some 26
  | 27, .t .ident => some 37
  | 28, .t .dot => some 21
  | 28, .nt .expr => some 38
  | 28, .t .ident => some 23
  | 28, .t .kwFor => some 24
  | 28, .t .kwIf => some 25
  | 28, .t .lit => some 26
  | 29, .t .eq => some 39
  | 30, .t .semi => some 40
  | 31, .t .dot => some 21
  | 31, .nt .expr => some 41
  | 31, .t .ident => some 23
  | 31, .t .kwFor => some 24
  | 31, .t .kwIf => some 25
  | 31, .t .lit => some 26
  | 33, .t .kwElse => some 42
  | 34, .nt .stmts => some 43
  | 35, .t .kwIn => some 44
  | 36, .t .lbrace => some 45
  | 37, .t .eq => some 46
  | 38, .t .semi => some 47
  | 39, .t .dot => some 21
  | 39, .nt .expr => some 48
  | 39, .t .ident => some 23
  | 39, .t .kwFor => some 24
  | 39, .t .kwIf => some 25
  | 39, .t .lit => some 26
  | 41, .nt .block => some 49
  | 41, .t .lbrace => some 34
  | 42, .nt .block => some 50
  | 42, .t .lbrace => some 34
  | 43, .t .dot => some 3
  | 43, .nt .fieldAssign => some 4
  | 43, .nt .fieldInit => some 5
  | 43, .nt .fieldPrime => some 6
  | 43, .nt .forStmt => some 7
  | 43, .t .ident => some 8
  | 43, .nt .ifStmt => some 9
  | 43, .t .kwFor => some 10
  | 43, .t .kwIf => some 11
  | 43, .t .kwInitial => some 12
  | 43, .nt .localBind => some 13
  | 43, .t .rbrace => some 51
  | 43, .nt .stmt => some 14
  | 44, .t .dot => some 21
  | 44, .nt .expr => some 52
  | 44, .t .ident => some 23
  | 44, .t .kwFor => some 24
  | 44, .t .kwIf => some 25
  | 44, .t .lit => some 26
  | 45, .t .dot => some 21
  | 45, .nt .expr => some 53
  | 45, .t .ident => some 23
  | 45, .t .kwFor => some 24
  | 45, .t .kwIf => some 25
  | 45, .t .lit => some 26
  | 46, .t .dot => some 21
  | 46, .nt .expr => some 54
  | 46, .t .ident => some 23
  | 46, .t .kwFor => some 24
  | 46, .t .kwIf => some 25
  | 46, .t .lit => some 26
  | 48, .t .semi => some 55
  | 52, .t .lbrace => some 56
  | 53, .t .rbrace => some 57
  | 54, .t .semi => some 58
  | 56, .t .dot => some 21
  | 56, .nt .expr => some 59
  | 56, .t .ident => some 23
  | 56, .t .kwFor => some 24
  | 56, .t .kwIf => some 25
  | 56, .t .lit => some 26
  | 57, .t .kwElse => some 60
  | 59, .t .rbrace => some 61
  | 60, .t .lbrace => some 62
  | 62, .t .dot => some 21
  | 62, .nt .expr => some 63
  | 62, .t .ident => some 23
  | 62, .t .kwFor => some 24
  | 62, .t .kwIf => some 25
  | 62, .t .lit => some 26
  | 63, .t .rbrace => some 64
  | _, _ => none

/-- Check that an LR(0) item set `I` is `closure0`-closed. -/
def isClosure0Closed (I : List Lr0Item) : Bool :=
  I.all fun it =>
    match itemNextSym it with
    | some (.nt B) =>
        allProds.all fun q =>
          if prodLHS q == B then ⟨q, 0⟩ ∈ I else true
    | _ => true

/-- Check that every outgoing transition from state `i` (with items `I`) lands in a valid state containing all shifted items. -/
def isGotoCompleteFor (i : Nat) (I : List Lr0Item) : Bool :=
  I.all fun it =>
    match itemNextSym it with
    | none => true
    | some X =>
        match lr0GotoFn i X with
        | none => false
        | some j =>
            match lr0States[j]? with
            | none => false
            | some J => ⟨it.prod, it.dot + 1⟩ ∈ J

/-- Verify initial state contains `(S_aug -> • Prog)` and all 65 canonical states are closure0- and goto-complete. -/
def checkLr0AutomatonComplete : Bool :=
  (lr0States.length == 65) &&
  (match lr0States[0]? with | some I0 => ⟨0, 0⟩ ∈ I0 | none => false) &&
  (lr0States.all isClosure0Closed) &&
  ((List.range lr0States.length).all fun i =>
    match lr0States[i]? with
    | some I => isGotoCompleteFor i I
    | none => false)

theorem lr0_automaton_complete : checkLr0AutomatonComplete = true := by decide

/-- Does LR(0) state `I` have a shift action on terminal `a`? -/
def stateHasShift (I : List Lr0Item) (a : Term) : Bool :=
  I.any fun it => itemNextSym it == some (.t a)

/-- All reduction productions applicable in LR(0) state `I` on SLR(1) lookahead `a` (excluding accept item `0`). -/
def stateSlr1Reduces (I : List Lr0Item) (a : Term) : List Nat :=
  (I.filter fun it =>
    itemNextSym it == none && it.prod != 0 && (a ∈ followNT (prodLHS it.prod))).map (·.prod)

/-- Does LR(0) state `I` accept on terminal `a`? -/
def stateHasAccept (I : List Lr0Item) (a : Term) : Bool :=
  I.any fun it => itemNextSym it == none && it.prod == 0 && a == .eof

/-- Zero SLR(1) shift/reduce conflicts across all 65 canonical states and all 14 terminals. -/
def checkZeroSRConflicts : Bool :=
  lr0States.all fun I =>
    allTerms.all fun a =>
      !(stateHasShift I a && !(stateSlr1Reduces I a).isEmpty) &&
      !(stateHasShift I a && stateHasAccept I a)

/-- Zero SLR(1) reduce/reduce (or accept/reduce) conflicts across all 65 states and all 14 terminals. -/
def checkZeroRRConflicts : Bool :=
  lr0States.all fun I =>
    allTerms.all fun a =>
      ((stateSlr1Reduces I a).length ≤ 1) &&
      !(stateHasAccept I a && !(stateSlr1Reduces I a).isEmpty)

/-- **Kernel-Verified Zero Shift/Reduce Conflicts** across all 65 states × 14 terminals. -/
theorem slr1_zero_sr_conflicts : checkZeroSRConflicts = true := by decide

/-- **Kernel-Verified Zero Reduce/Reduce Conflicts** across all 65 states × 14 terminals. -/
theorem slr1_zero_rr_conflicts : checkZeroRRConflicts = true := by decide

/-- Helper: every `Term` belongs to `allTerms`. -/
theorem mem_allTerms (a : Term) : a ∈ allTerms := by
  cases a <;> decide

/-- Soundness predicate for an LR(1) item set `I1` relative to its canonical LR(0) core `I0`:
    every LR(1) item's core lies in `I0` and its lookahead lies in `followNT (prodLHS it.prod)`. -/
def Lr1SoundCore (I1 : List Lr1Item) (I0 : List Lr0Item) : Prop :=
  ∀ it ∈ I1, ⟨it.prod, it.dot⟩ ∈ I0 ∧ it.la ∈ followNT (prodLHS it.prod)

/-- **Master LR(1) Zero-Shift/Reduce-Conflict Theorem**:
    For ANY canonical LR(1) state `I1` whose LR(0) core `I0 ∈ lr0States` with sound lookaheads,
    and ANY lookahead terminal `a : Term`, `I1` CANNOT simultaneously contain a shift item on `a`
    and a reduce item on `a`! -/
theorem lr1_zero_shift_reduce_conflicts
    {I1 : List Lr1Item} {I0 : List Lr0Item}
    (hI0 : I0 ∈ lr0States) (hCore : Lr1SoundCore I1 I0)
    (a : Term) (itShift itRed : Lr1Item)
    (hS : itShift ∈ I1) (hR : itRed ∈ I1)
    (hShiftAct : itemNextSym ⟨itShift.prod, itShift.dot⟩ = some (.t a))
    (hRedDone : itemNextSym ⟨itRed.prod, itRed.dot⟩ = none)
    (hRedLa : itRed.la = a) : False := by
  have hAll := slr1_zero_sr_conflicts
  unfold checkZeroSRConflicts at hAll
  rw [List.all_eq_true] at hAll
  have hState := hAll I0 hI0
  rw [List.all_eq_true] at hState
  have hTerm := hState a (mem_allTerms a)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hTerm
  rcases hCore itShift hS with ⟨hS0, _⟩
  rcases hCore itRed hR with ⟨hR0, hRla⟩
  have hHasShift : stateHasShift I0 a = true := by
    unfold stateHasShift
    rw [List.any_eq_true]
    exact ⟨⟨itShift.prod, itShift.dot⟩, hS0, by simp [hShiftAct]⟩
  rw [hRedLa] at hRla
  by_cases h0 : itRed.prod = 0
  · have hAccept : stateHasAccept I0 a = true := by
      unfold stateHasAccept
      rw [List.any_eq_true]
      have haEof : a = .eof := by
        rw [h0] at hRla
        simp [prodLHS, followNT] at hRla
        exact hRla
      exact ⟨⟨itRed.prod, itRed.dot⟩, hR0, by rw [hRedDone, h0, haEof]; rfl⟩
    rw [hHasShift, hAccept] at hTerm
    simp at hTerm
  · have hInRed : itRed.prod ∈ stateSlr1Reduces I0 a := by
      unfold stateSlr1Reduces
      rw [List.mem_map]
      refine ⟨⟨itRed.prod, itRed.dot⟩, ?_, rfl⟩
      rw [List.mem_filter]
      exact ⟨hR0, by simp [hRedDone, h0, hRla]⟩
    have hNonEmpty : (stateSlr1Reduces I0 a).isEmpty = false := by
      cases hList : stateSlr1Reduces I0 a with
      | nil => rw [hList] at hInRed; cases hInRed
      | cons _ _ => rfl
    rw [hHasShift, hNonEmpty] at hTerm
    simp at hTerm

/-- **Master LR(1) Zero-Reduce/Reduce-Conflict Theorem**:
    For ANY canonical LR(1) state `I1` whose LR(0) core `I0 ∈ lr0States` with sound lookaheads,
    and ANY two reduce items `it1, it2 ∈ I1` sharing lookahead `a`, they MUST reduce the EXACT same production! -/
theorem lr1_zero_reduce_reduce_conflicts
    {I1 : List Lr1Item} {I0 : List Lr0Item}
    (hI0 : I0 ∈ lr0States) (hCore : Lr1SoundCore I1 I0)
    (a : Term) (it1 it2 : Lr1Item)
    (h1 : it1 ∈ I1) (h2 : it2 ∈ I1)
    (hDone1 : itemNextSym ⟨it1.prod, it1.dot⟩ = none)
    (hDone2 : itemNextSym ⟨it2.prod, it2.dot⟩ = none)
    (hLa1 : it1.la = a) (hLa2 : it2.la = a) : it1.prod = it2.prod := by
  have hAll := slr1_zero_rr_conflicts
  unfold checkZeroRRConflicts at hAll
  rw [List.all_eq_true] at hAll
  have hState := hAll I0 hI0
  rw [List.all_eq_true] at hState
  have hTerm := hState a (mem_allTerms a)
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hTerm
  rcases hCore it1 h1 with ⟨h10, h1la⟩
  rcases hCore it2 h2 with ⟨h20, h2la⟩
  rw [hLa1] at h1la
  rw [hLa2] at h2la
  by_cases hp1 : it1.prod = 0
  · by_cases hp2 : it2.prod = 0
    · rw [hp1, hp2]
    · have haEof : a = .eof := by
        rw [hp1] at h1la; simp [prodLHS, followNT] at h1la; exact h1la
      have hAcc : stateHasAccept I0 a = true := by
        unfold stateHasAccept; rw [List.any_eq_true]
        exact ⟨⟨it1.prod, it1.dot⟩, h10, by rw [hDone1, hp1, haEof]; rfl⟩
      have hIn2 : it2.prod ∈ stateSlr1Reduces I0 a := by
        unfold stateSlr1Reduces; rw [List.mem_map]
        exact ⟨⟨it2.prod, it2.dot⟩, List.mem_filter.mpr ⟨h20, by simp [hDone2, hp2, h2la]⟩, rfl⟩
      have hNE : (stateSlr1Reduces I0 a).isEmpty = false := by
        cases hL : stateSlr1Reduces I0 a with
        | nil => rw [hL] at hIn2; cases hIn2
        | cons _ _ => rfl
      rw [hAcc, hNE] at hTerm; simp at hTerm
  · by_cases hp2 : it2.prod = 0
    · have haEof : a = .eof := by
        rw [hp2] at h2la; simp [prodLHS, followNT] at h2la; exact h2la
      have hAcc : stateHasAccept I0 a = true := by
        unfold stateHasAccept; rw [List.any_eq_true]
        exact ⟨⟨it2.prod, it2.dot⟩, h20, by rw [hDone2, hp2, haEof]; rfl⟩
      have hIn1 : it1.prod ∈ stateSlr1Reduces I0 a := by
        unfold stateSlr1Reduces; rw [List.mem_map]
        exact ⟨⟨it1.prod, it1.dot⟩, List.mem_filter.mpr ⟨h10, by simp [hDone1, hp1, h1la]⟩, rfl⟩
      have hNE : (stateSlr1Reduces I0 a).isEmpty = false := by
        cases hL : stateSlr1Reduces I0 a with
        | nil => rw [hL] at hIn1; cases hIn1
        | cons _ _ => rfl
      rw [hAcc, hNE] at hTerm; simp at hTerm
    · have hIn1 : it1.prod ∈ stateSlr1Reduces I0 a := by
        unfold stateSlr1Reduces; rw [List.mem_map]
        exact ⟨⟨it1.prod, it1.dot⟩, List.mem_filter.mpr ⟨h10, by simp [hDone1, hp1, h1la]⟩, rfl⟩
      have hIn2 : it2.prod ∈ stateSlr1Reduces I0 a := by
        unfold stateSlr1Reduces; rw [List.mem_map]
        exact ⟨⟨it2.prod, it2.dot⟩, List.mem_filter.mpr ⟨h20, by simp [hDone2, hp2, h2la]⟩, rfl⟩
      have hLen := hTerm.1
      cases hL : stateSlr1Reduces I0 a with
      | nil => rw [hL] at hIn1; cases hIn1
      | cons x xs =>
          rw [hL] at hLen hIn1 hIn2
          cases xs with
          | nil =>
              simp at hIn1 hIn2
              rw [hIn1, hIn2]
          | cons _ _ =>
              simp at hLen

/-- Bare primed update `ident '` has NO shift or reduce action in state S8 (`LocalBind -> ident • eq Expr semi`). -/
theorem lr1_rejects_bare_prime_after_ident :
    (match lr0States[8]? with
     | some I8 => stateHasShift I8 .prime == false && (stateSlr1Reduces I8 .prime).isEmpty
     | none => false) = true := by
  decide

/-! ============================================================================
    Section 5: Executable Table-Driven LR(1) Shift-Reduce Stack Automaton
    ============================================================================ -/

/-- Deterministic LR(1) parser action. -/
inductive Lr1Action where
  | shift (nextState : Nat)
  | reduce (prod : Nat)
  | accept
  | reject
  deriving DecidableEq, Repr

/-- Deterministic LR(1) ACTION table derived directly from the verified 65-state table. -/
def lr1Action (state : Nat) (a : Term) : Lr1Action :=
  match lr0States[state]? with
  | none => .reject
  | some I =>
      if stateHasShift I a then
        match lr0GotoFn state (.t a) with
        | some nxt => .shift nxt
        | none => .reject
      else if stateHasAccept I a then
        .accept
      else
        match stateSlr1Reduces I a with
        | [p] => .reduce p
        | _ => .reject

/-- Single step of the executable LR(1) shift-reduce stack machine. -/
def lr1RunAux : Nat → List Nat → List Term → Bool
  | 0, _, _ => false
  | _, [], _ => false
  | _, _, [] => false
  | fuel + 1, st :: stk, a :: rest =>
      match lr1Action st a with
      | .shift nxt => lr1RunAux fuel (nxt :: st :: stk) rest
      | .reduce p =>
          let popN := (prodRHS p).length
          let stkAfter := (st :: stk).drop popN
          match stkAfter with
          | [] => false
          | top :: _ =>
              match lr0GotoFn top (.nt (prodLHS p)) with
              | some nxt => lr1RunAux fuel (nxt :: stkAfter) (a :: rest)
              | none => false
      | .accept => rest.isEmpty
      | .reject => false

/-- Run the verified 65-state LR(1) automaton on a surface token stream (automatically appending `eof`). -/
def runLr1 (ts : List Tok) : Bool :=
  let terms := ts.map tokToTerm ++ [.eof]
  lr1RunAux (6 * terms.length + 10) [0] terms

/-- The LR(1) ACTION table is deterministic by construction: every `(state, term)` has a unique action. -/
theorem lr1Action_deterministic (st : Nat) (a : Term) :
    ∃ act, lr1Action st a = act ∧ ∀ act', lr1Action st a = act' → act' = act :=
  ⟨lr1Action st a, rfl, fun _ h => h.symm⟩

/-! ============================================================================
    Section 6: Dual-Namespace Operational Semantics (`.acc`/`.acc'` vs Locals)
               & Zero Accidental Shadowing
    ============================================================================ -/

/-- Dual-namespace block runtime state: locals, current `.field` values, and next-step `.field'` values. -/
structure BlockEnv where
  locals : Nat → Nat
  fields : Nat → Nat
  nextFields : Nat → Nat

/-- Functional environment update. -/
def updEnv (f : Nat → Nat) (k v : Nat) : Nat → Nat :=
  fun x => if x == k then v else f x

/-- Pure expression evaluator: `localVar` reads ONLY `env.locals`, `fieldRead` reads ONLY `env.fields`. -/
def evalExpr (env : BlockEnv) : Expr → Nat
  | .localVar id => env.locals id
  | .fieldRead id => env.fields id
  | .lit v => v
  | .ifExpr c t f => if evalExpr env c != 0 then evalExpr env t else evalExpr env f
  | .forExpr _ _ b => evalExpr env b

mutual
  /-- Statement evaluator preserving strict separation between `locals`, `fields`, and `nextFields`. -/
  def evalStmt (env : BlockEnv) : Stmt → BlockEnv
    | .localBind x rhs =>
        { env with locals := updEnv env.locals x (evalExpr env rhs) }
    | .fieldInit x rhs =>
        { env with fields := updEnv env.fields x (evalExpr env rhs) }
    | .fieldAssign x rhs =>
        { env with fields := updEnv env.fields x (evalExpr env rhs) }
    | .fieldPrime x rhs =>
        { env with nextFields := updEnv env.nextFields x (evalExpr env rhs) }
    | .ifStmt c t none =>
        if evalExpr env c != 0 then evalStmts env t else env
    | .ifStmt c t (some f) =>
        if evalExpr env c != 0 then evalStmts env t else evalStmts env f
    | .forStmt _ _ b =>
        evalStmts env b

  /-- Statement-sequence evaluator. -/
  def evalStmts (env : BlockEnv) : List Stmt → BlockEnv
    | [] => env
    | s :: ss => evalStmts (evalStmt env s) ss
end

/-- Zero accidental shadowing: local binding `acc = rhs;` NEVER alters `.acc` or `.acc'`. -/
theorem localBind_preserves_fields_and_nextFields (env : BlockEnv) (x : Nat) (rhs : Expr) :
    (evalStmt env (.localBind x rhs)).fields = env.fields ∧
    (evalStmt env (.localBind x rhs)).nextFields = env.nextFields :=
  ⟨rfl, rfl⟩

/-- Zero accidental shadowing: field assignment `.acc = rhs;` NEVER alters local `acc` or `.acc'`. -/
theorem fieldAssign_preserves_locals_and_nextFields (env : BlockEnv) (x : Nat) (rhs : Expr) :
    (evalStmt env (.fieldAssign x rhs)).locals = env.locals ∧
    (evalStmt env (.fieldAssign x rhs)).nextFields = env.nextFields :=
  ⟨rfl, rfl⟩

/-- Zero accidental shadowing: primed update `.acc' = rhs;` NEVER alters local `acc` or current `.acc`. -/
theorem fieldPrime_preserves_locals_and_fields (env : BlockEnv) (x : Nat) (rhs : Expr) :
    (evalStmt env (.fieldPrime x rhs)).locals = env.locals ∧
    (evalStmt env (.fieldPrime x rhs)).fields = env.fields :=
  ⟨rfl, rfl⟩

/-- Same-name coexistence: `acc = v1; .acc = v2; .acc' = acc;` preserves all three distinct slots. -/
theorem same_name_coexistence (env : BlockEnv) (acc v1 v2 : Nat) :
    let env' := evalStmts env
      [.localBind acc (.lit v1), .fieldAssign acc (.lit v2), .fieldPrime acc (.localVar acc)]
    env'.locals acc = v1 ∧ env'.fields acc = v2 ∧ env'.nextFields acc = v1 := by
  simp [evalStmts, evalStmt, evalExpr, updEnv]

/-! ============================================================================
    Section 7: Master Soundness Composition Theorem
    ============================================================================ -/

/-- **Master Soundness Theorem (`post_blitz_optional_semi_grammar_master_sound`)**:
    Unites all post-blitz grammar guarantees into a single zero-trust kernel theorem:
      1. Sound `NULLABLE`/`FIRST`/`FOLLOW` closure and 65-state LR(0) completeness.
      2. ZERO LR(1) shift/reduce and ZERO LR(1) reduce/reduce conflicts across all 65 states × 14 terminals.
      3. Syntactic unambiguity of post-blitz statement sequences (`StmtsYields`).
      4. Optional-`;` AST erasure on non-bound `if`/`for` statements.
      5. Fail-closed rejection of empty `;` statements (`emptyStmtRejected`),
         missing `;` on bound expressions (`missingSemicolon`), and bare primed `acc' =` (`barePrimeRejected`).
      6. Zero accidental shadowing between `.acc`/`.acc'` block fields and local `acc` bindings. -/
theorem post_blitz_optional_semi_grammar_master_sound :
    -- (1) Closed FIRST/FOLLOW + complete 65-state LR(0) automaton
    (checkNullableClosed = true ∧ checkFirstClosed = true ∧ checkFollowClosed = true ∧
      checkLr0AutomatonComplete = true) ∧
    -- (2) Zero SLR(1)/LR(1) shift/reduce and reduce/reduce conflicts
    (checkZeroSRConflicts = true ∧ checkZeroRRConflicts = true ∧
      Term.semi ∉ followNT .optSemi ∧ Term.kwElse ∉ followNT .ifStmt) ∧
    -- (3) Syntactic unambiguity of the relational CFG
    (∀ ss1 ss2 ts, StmtsYields ss1 ts → StmtsYields ss2 ts → ss1 = ss2) ∧
    -- (4) Optional-`;` AST erasure on non-bound `if`/`for`
    (∀ ss fuel, stmtsFuel ss ≤ fuel →
      parseStmts fuel (emitStmts true ss) = parseStmts fuel (emitStmts false ss)) ∧
    -- (5) Fail-closed rejection of empty `;`, bare prime `x'`, and bound missing `;`
    ((∀ fuel rest, parseStmts (fuel + 1) (.semi :: rest) = .err .emptyStmtRejected) ∧
     (∀ fuel x rest, parseStmt (fuel + 1) (.ident x :: .prime :: rest) = .err .barePrimeRejected) ∧
     (∀ fuel x rhs rest, exprFuel rhs ≤ fuel → (∀ r', rest ≠ .semi :: r') →
       parseStmt (fuel + 1) (.ident x :: .eq :: emitExpr rhs ++ rest) = .err .missingSemicolon)) ∧
    -- (6) Zero accidental shadowing between locals and `.acc`/`.acc'` block fields
    (∀ env x rhs,
      (evalStmt env (.localBind x rhs)).fields = env.fields ∧
      (evalStmt env (.fieldAssign x rhs)).locals = env.locals ∧
      (evalStmt env (.fieldPrime x rhs)).locals = env.locals) := by
  refine ⟨⟨nullable_closure_sound, first_closure_sound, follow_closure_sound, lr0_automaton_complete⟩,
          ⟨slr1_zero_sr_conflicts, slr1_zero_rr_conflicts, semi_not_in_follow_optSemi, else_not_in_follow_ifStmt⟩,
          fun _ _ _ h1 h2 => stmtsYields_unambiguous h1 h2,
          fun ss fuel hf => opt_semi_ast_erasure ss fuel hf,
          ⟨parseStmts_rejects_empty_stmt, parseStmt_rejects_bare_prime, parseStmt_rejects_localBind_missing_semi⟩,
          fun env x rhs => ⟨rfl, rfl, rfl⟩⟩

/-! ============================================================================
    Section 8: Positive Witnesses & Constructive Negative-Control Counterexamples
    ============================================================================ -/

/-- Sample post-blitz program:
    `initial .acc = 0; if .acc { .acc' = if .acc { 1 } else { 2 }; } for i in 10 { .acc = i; };` -/
def samplePostBlitzAst : List Stmt :=
  [ .fieldInit 0 (.lit 0)
  , .ifStmt (.fieldRead 0)
      [.fieldPrime 0 (.ifExpr (.fieldRead 0) (.lit 1) (.lit 2))]
      none
  , .forStmt 1 (.lit 10)
      [.fieldAssign 0 (.localVar 1)]
  ]

/-- Positive Witness 1: Both optional-`;` omitted and optional-`;` present are accepted by the
    65-state LR(1) automaton AND parse to the exact same canonical AST. -/
theorem witness_pos1_lr1_and_ll_opt_semi_parity :
    runLr1 (emitStmts false samplePostBlitzAst) = true ∧
    runLr1 (emitStmts true samplePostBlitzAst) = true ∧
    parseProgram (emitStmts false samplePostBlitzAst) = .ok samplePostBlitzAst ∧
    parseProgram (emitStmts true samplePostBlitzAst) = .ok samplePostBlitzAst := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · have h := parseStmts_emitStmts_roundtrip false samplePostBlitzAst ((emitStmts false samplePostBlitzAst).length + 1) (by decide)
    unfold parseProgram; rw [h]
  · have h := parseStmts_emitStmts_roundtrip true samplePostBlitzAst ((emitStmts true samplePostBlitzAst).length + 1) (by decide)
    unfold parseProgram; rw [h]

/-- Positive Witness 2: Bound `if` with `;` (`x = if .acc { 1 } else { 2 };`) is accepted by LR(1) and LL. -/
theorem witness_pos2_bound_if_with_semi_accepted :
    let ts := [.ident 1, .eq, .kwIf, .dot, .ident 0, .lbrace, .lit 1, .rbrace,
               .kwElse, .lbrace, .lit 2, .rbrace, .semi]
    runLr1 ts = true ∧
    parseProgram ts = .ok [.localBind 1 (.ifExpr (.fieldRead 0) (.lit 1) (.lit 2))] := by
  refine ⟨by decide, ?_⟩
  rfl

/-- Negative Control 1 (Constructive LR(1) Shift/Reduce Conflict Counterexample):
    If the grammar is weakened to allow empty `;` statements (`Stmt -> ';'`), then `;` enters
    `FIRST(Stmt)` and therefore `FOLLOW(OptSemi)`. In state S9 (`Stmt -> IfStmt • OptSemi`,
    containing `OptSemi -> • ';'` and `OptSemi -> •`), lookahead `';'` triggers BOTH a shift
    AND a reduce — a genuine LR(1) shift/reduce conflict! -/
theorem neg_ctrl_1_allowing_empty_stmt_causes_lr1_sr_conflict :
    let weakenedFollowOptSemi := Term.semi :: followNT .optSemi
    let I9 := lr0States[9]!
    -- State S9 has a shift item on `;` (`OptSemi -> • semi`)
    stateHasShift I9 .semi = true ∧
    -- AND under weakened FOLLOW(OptSemi) containing `;`, state S9 ALSO has a reduce item (`OptSemi -> •`) on `;`!
    (I9.any fun it => itemNextSym it == none && it.prod == 11 && (.semi ∈ weakenedFollowOptSemi)) = true := by
  decide

/-- Negative Control 2: Bound `if` without trailing `;` (`x = if .acc { 1 } else { 2 }`) is rejected
    by BOTH the 65-state LR(1) automaton (`false`) AND the LL parser (`.err .missingSemicolon`). -/
theorem neg_ctrl_2_bound_if_missing_semi_rejected :
    let ts := [.ident 1, .eq, .kwIf, .dot, .ident 0, .lbrace, .lit 1, .rbrace,
               .kwElse, .lbrace, .lit 2, .rbrace]
    runLr1 ts = false ∧ parseProgram ts = .err .missingSemicolon := by
  refine ⟨by decide, ?_⟩
  rfl

/-- Negative Control 3: Stray empty `;` AND double semicolon `if 1 { };;` are rejected
    by BOTH the 65-state LR(1) automaton (`false`) AND the LL parser (`.err .emptyStmtRejected`). -/
theorem neg_ctrl_3_stray_and_double_semi_rejected :
    runLr1 [.semi] = false ∧
    parseProgram [.semi] = .err .emptyStmtRejected ∧
    runLr1 [.kwIf, .lit 1, .lbrace, .rbrace, .semi, .semi] = false ∧
    parseProgram [.kwIf, .lit 1, .lbrace, .rbrace, .semi, .semi] = .err .emptyStmtRejected := by
  refine ⟨by decide, rfl, by decide, rfl⟩

/-- Weakened dotless expression grammar where bare `ident` can be EITHER a local OR a block field read. -/
inductive WeakDotlessExprYields : Expr → List Tok → Prop where
  | localVar (id : Nat) : WeakDotlessExprYields (.localVar id) [.ident id]
  | implicitField (id : Nat) : WeakDotlessExprYields (.fieldRead id) [.ident id]

/-- Negative Control 4: Bare primed update `acc' = 1;` is rejected by BOTH LR(1) and LL
    (`.err .barePrimeRejected`), AND dropping the mandatory `.` prefix on field reads makes
    the grammar ambiguous (`[.ident 0]` has two distinct AST derivations). -/
theorem neg_ctrl_4_bare_prime_rejected_and_dotless_ambiguous :
    runLr1 [.ident 0, .prime, .eq, .lit 1, .semi] = false ∧
    parseProgram [.ident 0, .prime, .eq, .lit 1, .semi] = .err .barePrimeRejected ∧
    (∃ e1 e2 ts, e1 ≠ e2 ∧ WeakDotlessExprYields e1 ts ∧ WeakDotlessExprYields e2 ts) := by
  refine ⟨by decide, rfl, .localVar 0, .fieldRead 0, [.ident 0], by decide,
          .localVar 0, .implicitField 0⟩

end ZedVerify.PostBlitzOptionalSemiGrammarSound

/-! ============================================================================
    Section 9: Zero-Trust Kernel Axiom Audits
    ============================================================================ -/

/-- info: 'ZedVerify.PostBlitzOptionalSemiGrammarSound.slr1_zero_sr_conflicts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.PostBlitzOptionalSemiGrammarSound.slr1_zero_sr_conflicts

/-- info: 'ZedVerify.PostBlitzOptionalSemiGrammarSound.slr1_zero_rr_conflicts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.PostBlitzOptionalSemiGrammarSound.slr1_zero_rr_conflicts

/-- info: 'ZedVerify.PostBlitzOptionalSemiGrammarSound.lr1_zero_shift_reduce_conflicts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.PostBlitzOptionalSemiGrammarSound.lr1_zero_shift_reduce_conflicts

/-- info: 'ZedVerify.PostBlitzOptionalSemiGrammarSound.lr1_zero_reduce_reduce_conflicts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.PostBlitzOptionalSemiGrammarSound.lr1_zero_reduce_reduce_conflicts

/-- info: 'ZedVerify.PostBlitzOptionalSemiGrammarSound.stmtsYields_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.PostBlitzOptionalSemiGrammarSound.stmtsYields_unambiguous

/-- info: 'ZedVerify.PostBlitzOptionalSemiGrammarSound.opt_semi_ast_erasure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.PostBlitzOptionalSemiGrammarSound.opt_semi_ast_erasure

/-- info: 'ZedVerify.PostBlitzOptionalSemiGrammarSound.neg_ctrl_1_allowing_empty_stmt_causes_lr1_sr_conflict' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.PostBlitzOptionalSemiGrammarSound.neg_ctrl_1_allowing_empty_stmt_causes_lr1_sr_conflict

/-- info: 'ZedVerify.PostBlitzOptionalSemiGrammarSound.neg_ctrl_2_bound_if_missing_semi_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.PostBlitzOptionalSemiGrammarSound.neg_ctrl_2_bound_if_missing_semi_rejected

/-- info: 'ZedVerify.PostBlitzOptionalSemiGrammarSound.neg_ctrl_3_stray_and_double_semi_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.PostBlitzOptionalSemiGrammarSound.neg_ctrl_3_stray_and_double_semi_rejected

/-- info: 'ZedVerify.PostBlitzOptionalSemiGrammarSound.neg_ctrl_4_bare_prime_rejected_and_dotless_ambiguous' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.PostBlitzOptionalSemiGrammarSound.neg_ctrl_4_bare_prime_rejected_and_dotless_ambiguous

#print axioms ZedVerify.PostBlitzOptionalSemiGrammarSound.post_blitz_optional_semi_grammar_master_sound
