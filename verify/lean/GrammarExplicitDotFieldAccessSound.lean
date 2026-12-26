/-
  Wave 72 — Formal Zero-Trust Lean 4.36.0 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/GrammarExplicitDotFieldAccessSound.lean

  Explicit Dot-Prefix Block Field Access Soundness (`.acc` / `.acc'`):
  Formalizes Zed's mandatory explicit dot-prefix rule for ALL block field reads
  (`.acc`), block field assignments (`.acc = rhs;`), and primed next-state
  block field updates (`.acc' = rhs;`), proving unambiguous lexical separation
  from block-local bindings (`acc = rhs;` / `acc`) and zero accidental shadowing:

    1. **Tokens, AST & Executable LL(3) Predictive Parser (`Tok`, `Expr`, `Stmt`)**:
       - Strictly separates bare local identifiers (`ident x`) from dot-prefixed
         block field reads (`.ident x`), dot-prefixed field assignments
         (`.ident x = rhs;`), and dot-prefixed primed updates (`.ident x' = rhs;`).
       - Fails closed on bare primed updates (`x' = rhs;`) with
         `ParseErr.barePrimedUpdateRejected`.
    2. **Unambiguous Lexical Separation & Parser-Emitter Round-Trip Soundness**:
       - Leading-token and prefix disjointness across all expression and statement
         forms (`localVar` vs `fieldRead`, `localBind` vs `fieldAssign` vs
         `fieldPrimeUpdate`).
       - Complete structural round-trip theorems (`parseExpr_emitExpr_roundtrip`,
         `parseStmt_emitStmt_roundtrip`, `parseStmts_emitStmts_roundtrip`) and
         syntactic injectivity (`emitExpr_injective`, `emitStmts_injective`).
    3. **Dual-Namespace Operational Semantics & Static Discipline Checker**:
       - Models `BlockState` with disjoint `fields`, `nextFields`, and `locals`
         environments, plus `commitPrimed` for loop-step transitions.
       - Decidable static checker (`checkExpr`, `checkStmt`, `checkStmts`)
         enforcing independent `fieldSet` and `localSet` scopes and rejecting
         undeclared field reads or primed updates.
    4. **Zero Accidental Shadowing, Frame Isolation & Non-Interference**:
       - `fieldRead_invariant_under_local_mutation`: arbitrary local bindings
         (even using the identical name `acc`) NEVER shadow or alter `.acc`.
       - `localVar_invariant_under_field_mutation`: arbitrary field assignments
         or primed updates (`.acc = v;` / `.acc' = v;`) NEVER shadow `acc`.
       - `localBind_preserves_fields_and_nextFields`,
         `fieldAssign_preserves_locals_and_nextFields`,
         `fieldPrimeUpdate_preserves_locals_and_current_fields`.
       - `dead_local_bind_noninterference`: prepending a local binding `x = rhs;`
         for any `x` not read as a `localVar` in `ss` leaves final `fields` and
         `nextFields` bit-for-bit identical, even when `.x` and `.x'` are used
         extensively inside `ss`.
       - `checkStmts_eval_ok`: statically verified blocks evaluate cleanly
         without unbound-local or unbound-field faults.
    5. **Master Soundness Composition**:
       - `grammar_explicit_dot_field_access_sound` uniting lexical separation,
         parse unambiguity, bare-prime rejection, zero shadowing, and totality.
    6. **Positive Witnesses & Four Constructive Negative-Control Counterexamples**:
       - Proves that weakening the explicit `.` prefix on reads, weakening the
         `.` prefix on primed updates, dropping `.` in the lexer, or allowing
         locals to satisfy field-update checks each break soundness/unambiguity.
    7. **Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`)**.

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/GrammarExplicitDotFieldAccessSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/GrammarExplicitDotFieldAccessSound.lean
-/

namespace ZedVerify.GrammarExplicitDotFieldAccessSound

/-! ============================================================================
    Section 1: Tokens, AST, Emitters, and Fail-Closed LL(3) Predictive Parser
    ============================================================================ -/

/-- Surface tokens for Zed's DotAssign block expressions and statements. -/
inductive Tok where
  | dot
  | prime
  | eq
  | semi
  | plus
  | lparen
  | rparen
  | lbrace
  | rbrace
  | kwIf
  | kwElse
  | ident (id : Nat)
  | lit (v : Int)
  deriving DecidableEq, Repr

/-- Explicit parser errors, including fail-closed rejection of bare primed updates. -/
inductive ParseErr where
  | barePrimedUpdateRejected (id : Nat)
  | unexpectedToken
  | unexpectedEof
  | missingEq
  | missingSemi
  | missingRparen
  | missingLbrace
  | missingRbrace
  | missingElse
  | outOfFuel
  deriving DecidableEq, Repr

/-- Result monad for executable deterministic parsing and evaluation. -/
inductive Res (ε α : Type) where
  | ok (val : α)
  | err (e : ε)
  deriving DecidableEq, Repr

/-- Expression AST separating bare local reads (`localVar`) from explicit
    dot-prefixed block field reads (`fieldRead`). -/
inductive Expr where
  | lit (v : Int)
  | localVar (id : Nat)
  | fieldRead (id : Nat)
  | add (lhs rhs : Expr)
  deriving DecidableEq, Repr

/-- Statement AST separating bare local bindings (`localBind`), explicit
    dot-prefixed field assignments (`fieldAssign`), explicit dot-prefixed
    primed updates (`fieldPrimeUpdate`), and scoped `if/else` blocks. -/
inductive Stmt where
  | localBind (id : Nat) (rhs : Expr)
  | fieldAssign (id : Nat) (rhs : Expr)
  | fieldPrimeUpdate (id : Nat) (rhs : Expr)
  | ifStmt (cond : Expr) (thenB : List Stmt) (elseB : List Stmt)

/-- Canonical token emitter for expressions.
    Additions are parenthesized so expression streams are prefix-free and LL(1). -/
def emitExpr : Expr → List Tok
  | .lit v        => [.lit v]
  | .localVar x   => [.ident x]
  | .fieldRead x  => [.dot, .ident x]
  | .add l r      => .lparen :: emitExpr l ++ [.plus] ++ emitExpr r ++ [.rparen]

mutual
  /-- Canonical token emitter for statements. -/
  def emitStmt : Stmt → List Tok
    | .localBind x rhs        => .ident x :: .eq :: emitExpr rhs ++ [.semi]
    | .fieldAssign x rhs      => .dot :: .ident x :: .eq :: emitExpr rhs ++ [.semi]
    | .fieldPrimeUpdate x rhs => .dot :: .ident x :: .prime :: .eq :: emitExpr rhs ++ [.semi]
    | .ifStmt c t e           =>
        .kwIf :: emitExpr c ++ [.lbrace] ++ emitStmts t ++
        [.rbrace, .kwElse, .lbrace] ++ emitStmts e ++ [.rbrace]

  /-- Canonical token emitter for statement lists. -/
  def emitStmts : List Stmt → List Tok
    | []      => []
    | s :: ss => emitStmt s ++ emitStmts ss
end

/-- Structural size of an expression (used as parser fuel bound). -/
def exprFuel : Expr → Nat
  | .lit _       => 1
  | .localVar _  => 1
  | .fieldRead _ => 1
  | .add l r     => exprFuel l + exprFuel r + 1

mutual
  /-- Structural size of a statement (used as parser fuel bound). -/
  def stmtFuel : Stmt → Nat
    | .localBind _ rhs        => exprFuel rhs + 1
    | .fieldAssign _ rhs      => exprFuel rhs + 1
    | .fieldPrimeUpdate _ rhs => exprFuel rhs + 1
    | .ifStmt c t e           => exprFuel c + stmtsFuel t + stmtsFuel e + 1

  /-- Structural size of a statement list (used as parser fuel bound). -/
  def stmtsFuel : List Stmt → Nat
    | []      => 1
    | s :: ss => stmtFuel s + stmtsFuel ss + 1
end

/-- Executable LL(2) predictive expression parser.
    - `.lit v`           ↦ `Expr.lit v`
    - `.ident x`         ↦ `Expr.localVar x`
    - `.dot :: .ident x` ↦ `Expr.fieldRead x`
    - `.lparen ...`      ↦ `Expr.add lhs rhs` -/
def parseExpr : Nat → List Tok → Res ParseErr (Expr × List Tok)
  | 0, _ => .err .outOfFuel
  | _ + 1, .lit v :: rest => .ok (.lit v, rest)
  | _ + 1, .ident x :: rest => .ok (.localVar x, rest)
  | _ + 1, .dot :: .ident x :: rest => .ok (.fieldRead x, rest)
  | fuel + 1, .lparen :: rest =>
      match parseExpr fuel rest with
      | .err e => .err e
      | .ok (lhs, .plus :: rest1) =>
          match parseExpr fuel rest1 with
          | .err e => .err e
          | .ok (rhs, .rparen :: rest2) => .ok (.add lhs rhs, rest2)
          | .ok (_, _) => .err .missingRparen
      | .ok (_, _) => .err .unexpectedToken
  | _ + 1, [] => .err .unexpectedEof
  | _ + 1, _ => .err .unexpectedToken

mutual
  /-- Executable LL(3) predictive statement parser.
      Crucially fails closed on bare primed updates (`ident x :: prime :: ...`)
      with `ParseErr.barePrimedUpdateRejected x`. -/
  def parseStmt : Nat → List Tok → Res ParseErr (Stmt × List Tok)
    | 0, _ => .err .outOfFuel
    | _ + 1, .ident x :: .prime :: _ =>
        .err (.barePrimedUpdateRejected x)
    | fuel + 1, .ident x :: .eq :: rest =>
        match parseExpr fuel rest with
        | .err e => .err e
        | .ok (rhs, .semi :: rest1) => .ok (.localBind x rhs, rest1)
        | .ok (_, _) => .err .missingSemi
    | fuel + 1, .dot :: .ident x :: .eq :: rest =>
        match parseExpr fuel rest with
        | .err e => .err e
        | .ok (rhs, .semi :: rest1) => .ok (.fieldAssign x rhs, rest1)
        | .ok (_, _) => .err .missingSemi
    | fuel + 1, .dot :: .ident x :: .prime :: .eq :: rest =>
        match parseExpr fuel rest with
        | .err e => .err e
        | .ok (rhs, .semi :: rest1) => .ok (.fieldPrimeUpdate x rhs, rest1)
        | .ok (_, _) => .err .missingSemi
    | fuel + 1, .kwIf :: rest =>
        match parseExpr fuel rest with
        | .err e => .err e
        | .ok (cond, .lbrace :: rest1) =>
            match parseStmts fuel rest1 with
            | .err e => .err e
            | .ok (thenB, .rbrace :: .kwElse :: .lbrace :: rest2) =>
                match parseStmts fuel rest2 with
                | .err e => .err e
                | .ok (elseB, .rbrace :: rest3) =>
                    .ok (.ifStmt cond thenB elseB, rest3)
                | .ok (_, _) => .err .missingRbrace
            | .ok (_, .rbrace :: _) => .err .missingElse
            | .ok (_, _) => .err .missingRbrace
        | .ok (_, _) => .err .missingLbrace
    | _ + 1, [] => .err .unexpectedEof
    | _ + 1, _ => .err .unexpectedToken

  /-- Executable statement-list parser stopping at `[]` or `.rbrace`. -/
  def parseStmts : Nat → List Tok → Res ParseErr (List Stmt × List Tok)
    | 0, _ => .err .outOfFuel
    | _ + 1, [] => .ok ([], [])
    | _ + 1, .rbrace :: rest => .ok ([], .rbrace :: rest)
    | fuel + 1, toks =>
        match parseStmt fuel toks with
        | .err e => .err e
        | .ok (s, rest1) =>
            match parseStmts fuel rest1 with
            | .err e => .err e
            | .ok (ss, rest2) => .ok (s :: ss, rest2)
end

/-! ============================================================================
    Section 2: Unambiguous Lexical Separation & Parser Round-Trip Soundness
    ============================================================================ -/

/-- Bare local reads and explicit dot-prefixed block field reads are strictly
    disjoint token sequences for all identifiers `x` and `y` (even `x = y`). -/
theorem lexical_read_disjoint (x y : Nat) :
    emitExpr (.localVar x) ≠ emitExpr (.fieldRead y) := by
  simp [emitExpr]

/-- Statement head tokens strictly partition local bindings, dot field
    assignments, and dot primed updates. -/
theorem lexical_stmt_forms_disjoint (x y : Nat) (e1 e2 : Expr) :
    emitStmt (.localBind x e1) ≠ emitStmt (.fieldAssign y e2) ∧
    emitStmt (.localBind x e1) ≠ emitStmt (.fieldPrimeUpdate y e2) ∧
    emitStmt (.fieldAssign x e1) ≠ emitStmt (.fieldPrimeUpdate y e2) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [emitStmt]

/-- Fail-closed lexical guard: ANY token stream beginning with a bare primed
    identifier (`x' ...`) is unconditionally rejected by `parseStmt`. -/
theorem bare_primed_update_rejected (fuel x : Nat) (rest : List Tok) :
    parseStmt (fuel + 1) (.ident x :: .prime :: rest) =
      .err (.barePrimedUpdateRejected x) := by
  rfl

/-- `parseExpr` exactly inverts `emitExpr` for any trailing token suffix `rest`
    whenever `fuel ≥ exprFuel e`. -/
theorem parseExpr_emitExpr_roundtrip (e : Expr) (rest : List Tok) :
    ∀ fuel, exprFuel e ≤ fuel →
      parseExpr fuel (emitExpr e ++ rest) = .ok (e, rest) := by
  induction e generalizing rest with
  | lit v =>
      intro fuel hfuel
      cases fuel with
      | zero => simp [exprFuel] at hfuel
      | succ f => simp [emitExpr, parseExpr]
  | localVar x =>
      intro fuel hfuel
      cases fuel with
      | zero => simp [exprFuel] at hfuel
      | succ f => simp [emitExpr, parseExpr]
  | fieldRead x =>
      intro fuel hfuel
      cases fuel with
      | zero => simp [exprFuel] at hfuel
      | succ f => simp [emitExpr, parseExpr]
  | add l r ihl ihr =>
      intro fuel hfuel
      cases fuel with
      | zero => simp [exprFuel] at hfuel
      | succ f =>
          have hl : exprFuel l ≤ f := by simp [exprFuel] at hfuel; omega
          have hr : exprFuel r ≤ f := by simp [exprFuel] at hfuel; omega
          have h1 : emitExpr (.add l r) ++ rest =
              .lparen :: (emitExpr l ++ (.plus :: (emitExpr r ++ (.rparen :: rest)))) := by
            simp [emitExpr, List.append_assoc]
          rw [h1]
          simp only [parseExpr]
          rw [ihl (.plus :: (emitExpr r ++ (.rparen :: rest))) f hl]
          dsimp only
          rw [ihr (.rparen :: rest) f hr]

/-- No emitted statement can begin with `.rbrace` or be empty. -/
theorem emitStmt_head_ne_rbrace (s : Stmt) (rest : List Tok) :
    (emitStmt s ++ rest ≠ []) ∧
    (∀ t, emitStmt s ++ rest ≠ .rbrace :: t) := by
  cases s with
  | localBind x rhs => simp [emitStmt]
  | fieldAssign x rhs => simp [emitStmt]
  | fieldPrimeUpdate x rhs => simp [emitStmt]
  | ifStmt c t e => simp [emitStmt]

/-- Valid stopping suffix for a block statement list (`[]` or `.rbrace :: _`). -/
def isBlockStop : List Tok → Prop
  | [] => True
  | .rbrace :: _ => True
  | _ => False

mutual
  theorem parseStmt_emitStmt_roundtrip (s : Stmt) (rest : List Tok) :
      ∀ fuel, stmtFuel s ≤ fuel →
        parseStmt fuel (emitStmt s ++ rest) = .ok (s, rest) := by
    cases s with
    | localBind x rhs =>
        intro fuel hfuel
        cases fuel with
        | zero => simp [stmtFuel] at hfuel
        | succ f =>
            have hr : exprFuel rhs ≤ f := by simp [stmtFuel] at hfuel; omega
            have h1 : emitStmt (.localBind x rhs) ++ rest =
                .ident x :: .eq :: (emitExpr rhs ++ (.semi :: rest)) := by
              simp [emitStmt, List.append_assoc]
            rw [h1]
            simp only [parseStmt]
            rw [parseExpr_emitExpr_roundtrip rhs (.semi :: rest) f hr]
    | fieldAssign x rhs =>
        intro fuel hfuel
        cases fuel with
        | zero => simp [stmtFuel] at hfuel
        | succ f =>
            have hr : exprFuel rhs ≤ f := by simp [stmtFuel] at hfuel; omega
            have h1 : emitStmt (.fieldAssign x rhs) ++ rest =
                .dot :: .ident x :: .eq :: (emitExpr rhs ++ (.semi :: rest)) := by
              simp [emitStmt, List.append_assoc]
            rw [h1]
            simp only [parseStmt]
            rw [parseExpr_emitExpr_roundtrip rhs (.semi :: rest) f hr]
    | fieldPrimeUpdate x rhs =>
        intro fuel hfuel
        cases fuel with
        | zero => simp [stmtFuel] at hfuel
        | succ f =>
            have hr : exprFuel rhs ≤ f := by simp [stmtFuel] at hfuel; omega
            have h1 : emitStmt (.fieldPrimeUpdate x rhs) ++ rest =
                .dot :: .ident x :: .prime :: .eq :: (emitExpr rhs ++ (.semi :: rest)) := by
              simp [emitStmt, List.append_assoc]
            rw [h1]
            simp only [parseStmt]
            rw [parseExpr_emitExpr_roundtrip rhs (.semi :: rest) f hr]
    | ifStmt c t e =>
        intro fuel hfuel
        cases fuel with
        | zero => simp [stmtFuel] at hfuel
        | succ f =>
            have hc : exprFuel c ≤ f := by simp [stmtFuel] at hfuel; omega
            have ht : stmtsFuel t ≤ f := by simp [stmtFuel] at hfuel; omega
            have he : stmtsFuel e ≤ f := by simp [stmtFuel] at hfuel; omega
            have h1 : emitStmt (.ifStmt c t e) ++ rest =
                .kwIf :: (emitExpr c ++
                  (.lbrace :: (emitStmts t ++
                    (.rbrace :: .kwElse :: .lbrace :: (emitStmts e ++ (.rbrace :: rest)))))) := by
              simp [emitStmt, List.append_assoc]
            rw [h1]
            simp only [parseStmt]
            rw [parseExpr_emitExpr_roundtrip c _ f hc]
            dsimp only
            rw [parseStmts_emitStmts_roundtrip t (.rbrace :: .kwElse :: .lbrace :: (emitStmts e ++ (.rbrace :: rest))) (by trivial) f ht]
            dsimp only
            rw [parseStmts_emitStmts_roundtrip e (.rbrace :: rest) (by trivial) f he]

  theorem parseStmts_emitStmts_roundtrip (ss : List Stmt) (rest : List Tok)
      (hstop : isBlockStop rest) :
      ∀ fuel, stmtsFuel ss ≤ fuel →
        parseStmts fuel (emitStmts ss ++ rest) = .ok (ss, rest) := by
    cases ss with
    | nil =>
        intro fuel hfuel
        cases fuel with
        | zero => simp [stmtsFuel] at hfuel
        | succ f =>
            cases rest with
            | nil => simp [emitStmts, parseStmts]
            | cons tk tl =>
                cases tk with
                | rbrace => simp [emitStmts, parseStmts]
                | _ => simp [isBlockStop] at hstop
    | cons s tail =>
        intro fuel hfuel
        cases fuel with
        | zero => simp [stmtsFuel] at hfuel
        | succ f =>
            have hs : stmtFuel s ≤ f := by simp [stmtsFuel] at hfuel; omega
            have htl : stmtsFuel tail ≤ f := by simp [stmtsFuel] at hfuel; omega
            have hcat : emitStmts (s :: tail) ++ rest =
                emitStmt s ++ (emitStmts tail ++ rest) := by
              simp [emitStmts, List.append_assoc]
            rw [hcat]
            have hne := emitStmt_head_ne_rbrace s (emitStmts tail ++ rest)
            cases htok : emitStmt s ++ (emitStmts tail ++ rest) with
            | nil => exact absurd htok hne.1
            | cons tk tl =>
                cases tk with
                | rbrace => exact absurd htok (hne.2 tl)
                | _ =>
                    simp only [parseStmts]
                    rw [← htok]
                    rw [parseStmt_emitStmt_roundtrip s (emitStmts tail ++ rest) f hs]
                    dsimp only
                    rw [parseStmts_emitStmts_roundtrip tail rest hstop f htl]
end

/-- Unambiguity (Injectivity) of expression syntax: two expressions that emit
    identical token streams are syntactically identical. -/
theorem emitExpr_injective {e1 e2 : Expr} (h : emitExpr e1 = emitExpr e2) :
    e1 = e2 := by
  let fuel := max (exprFuel e1) (exprFuel e2)
  have h1 := parseExpr_emitExpr_roundtrip e1 [] fuel (Nat.le_max_left _ _)
  have h2 := parseExpr_emitExpr_roundtrip e2 [] fuel (Nat.le_max_right _ _)
  rw [h] at h1
  rw [h1] at h2
  injection h2 with hpair
  exact congrArg Prod.fst hpair

/-- Unambiguity (Injectivity) of block statement-list syntax: two statement
    lists that emit identical token streams are syntactically identical. -/
theorem emitStmts_injective {s1 s2 : List Stmt} (h : emitStmts s1 = emitStmts s2) :
    s1 = s2 := by
  let fuel := max (stmtsFuel s1) (stmtsFuel s2)
  have h1 := parseStmts_emitStmts_roundtrip s1 [] (by trivial) fuel (Nat.le_max_left _ _)
  have h2 := parseStmts_emitStmts_roundtrip s2 [] (by trivial) fuel (Nat.le_max_right _ _)
  rw [h] at h1
  rw [h1] at h2
  injection h2 with hpair
  exact congrArg Prod.fst hpair

/-! ============================================================================
    Section 3: Dual-Namespace Operational Semantics & Static Discipline Checker
    ============================================================================ -/

/-- Decidable finite association environment mapping identifier IDs to values. -/
abbrev Env := List (Nat × Int)

/-- Lookup in an association environment (most recent binding wins). -/
def envGet : Env → Nat → Option Int
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else envGet rest x

/-- Update/insert a binding in an association environment. -/
def envSet (env : Env) (x : Nat) (v : Int) : Env :=
  (x, v) :: env

theorem envGet_envSet_eq (env : Env) (x : Nat) (v : Int) :
    envGet (envSet env x v) x = some v := by
  simp [envSet, envGet]

theorem envGet_envSet_ne (env : Env) {x y : Nat} (v : Int) (hne : x ≠ y) :
    envGet (envSet env x v) y = envGet env y := by
  simp [envSet, envGet, hne]

/-- Dual-namespace block execution state:
    - `fields`:     current-step block-exposed / loop-carrier fields (`.x`)
    - `nextFields`: primed next-step block field updates (`.x' = rhs;`)
    - `locals`:     block-private local bindings (`x = rhs;`) -/
structure BlockState where
  fields     : Env
  nextFields : Env
  locals     : Env
  deriving DecidableEq, Repr

/-- Runtime evaluation errors. -/
inductive EvalErr where
  | unboundLocal (id : Nat)
  | unboundField (id : Nat)
  deriving DecidableEq, Repr

/-- Strict explicit-dot expression evaluator:
    - `localVar x`  reads EXCLUSIVELY from `st.locals` (never falls back to `fields`).
    - `fieldRead x` reads EXCLUSIVELY from `st.fields` (never falls back to `locals`). -/
def evalExpr (st : BlockState) : Expr → Res EvalErr Int
  | .lit v => .ok v
  | .localVar x =>
      match envGet st.locals x with
      | some v => .ok v
      | none   => .err (.unboundLocal x)
  | .fieldRead x =>
      match envGet st.fields x with
      | some v => .ok v
      | none   => .err (.unboundField x)
  | .add l r =>
      match evalExpr st l with
      | .err e => .err e
      | .ok vl =>
          match evalExpr st r with
          | .err e => .err e
          | .ok vr => .ok (vl + vr)

mutual
  /-- Strict explicit-dot statement evaluator.
      - `localBind x rhs`        updates ONLY `st.locals`.
      - `fieldAssign x rhs`      updates ONLY `st.fields`.
      - `fieldPrimeUpdate x rhs` requires `x` in `st.fields` and updates ONLY `st.nextFields`.
      - `ifStmt c t e`           executes the selected branch and restores outer `st.locals`
                                 on exit (block-scoped locals) while propagating `fields`
                                 and `nextFields`. -/
  def evalStmt (st : BlockState) : Stmt → Res EvalErr BlockState
    | .localBind x rhs =>
        match evalExpr st rhs with
        | .err e => .err e
        | .ok v  => .ok { st with locals := envSet st.locals x v }
    | .fieldAssign x rhs =>
        match evalExpr st rhs with
        | .err e => .err e
        | .ok v  => .ok { st with fields := envSet st.fields x v }
    | .fieldPrimeUpdate x rhs =>
        match envGet st.fields x with
        | none => .err (.unboundField x)
        | some _ =>
            match evalExpr st rhs with
            | .err e => .err e
            | .ok v  => .ok { st with nextFields := envSet st.nextFields x v }
    | .ifStmt cond thenB elseB =>
        match evalExpr st cond with
        | .err e => .err e
        | .ok vc =>
            if vc != 0 then
              match evalStmts st thenB with
              | .err e  => .err e
              | .ok st' => .ok { st' with locals := st.locals }
            else
              match evalStmts st elseB with
              | .err e  => .err e
              | .ok st' => .ok { st' with locals := st.locals }

  /-- Sequential statement-list evaluator. -/
  def evalStmts (st : BlockState) : List Stmt → Res EvalErr BlockState
    | []      => .ok st
    | s :: ss =>
        match evalStmt st s with
        | .err e   => .err e
        | .ok st1  => evalStmts st1 ss
end

/-- Commits primed next-state updates (`.x' = ...`) onto `fields` at loop step
    boundary while preserving `locals`. -/
def commitPrimed (st : BlockState) : BlockState :=
  { fields := st.nextFields ++ st.fields, nextFields := [], locals := st.locals }

theorem envGet_append_some (e1 e2 : Env) (x : Nat) (v : Int)
    (h : envGet e1 x = some v) :
    envGet (e1 ++ e2) x = some v := by
  induction e1 with
  | nil => simp [envGet] at h
  | cons hd tl ih =>
      rcases hd with ⟨k, val⟩
      simp only [List.cons_append, envGet] at h ⊢
      by_cases hkx : (k == x) = true
      · simp [hkx] at h ⊢; exact h
      · simp [hkx] at h ⊢; exact ih h

theorem envGet_append_none (e1 e2 : Env) (x : Nat)
    (h : envGet e1 x = none) :
    envGet (e1 ++ e2) x = envGet e2 x := by
  induction e1 with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, val⟩
      simp only [List.cons_append, envGet] at h ⊢
      by_cases hkx : (k == x) = true
      · simp [hkx] at h
      · simp [hkx] at h ⊢; exact ih h

/-- Static discipline checker maintaining two strictly independent scope sets:
    `fieldSet` (declared `.f` fields) and `localSet` (declared `x` locals). -/
def checkExpr (fieldSet localSet : List Nat) : Expr → Bool
  | .lit _       => true
  | .localVar x  => localSet.contains x
  | .fieldRead x => fieldSet.contains x
  | .add l r     => checkExpr fieldSet localSet l && checkExpr fieldSet localSet r

mutual
  /-- Static statement checker returning updated `(fieldSet, localSet)` on success. -/
  def checkStmt (fieldSet localSet : List Nat) : Stmt → Option (List Nat × List Nat)
    | .localBind x rhs =>
        if checkExpr fieldSet localSet rhs then
          some (fieldSet, x :: localSet)
        else
          none
    | .fieldAssign x rhs =>
        if checkExpr fieldSet localSet rhs then
          some (x :: fieldSet, localSet)
        else
          none
    | .fieldPrimeUpdate x rhs =>
        if fieldSet.contains x && checkExpr fieldSet localSet rhs then
          some (fieldSet, localSet)
        else
          none
    | .ifStmt c t e =>
        if checkExpr fieldSet localSet c then
          match checkStmts fieldSet localSet t, checkStmts fieldSet localSet e with
          | some _, some _ => some (fieldSet, localSet)
          | _, _ => none
        else
          none

  /-- Static statement-list checker. -/
  def checkStmts (fieldSet localSet : List Nat) : List Stmt → Option (List Nat × List Nat)
    | [] => some (fieldSet, localSet)
    | s :: ss =>
        match checkStmt fieldSet localSet s with
        | none => none
        | some (fs', ls') => checkStmts fs' ls' ss
end

/-- Soundness invariant linking a static scope set to a runtime environment:
    every identifier recorded in `ids` is bound in `env`. -/
def envCovers (env : Env) (ids : List Nat) : Prop :=
  ∀ x, ids.contains x = true → ∃ v, envGet env x = some v

theorem envCovers_envSet {env : Env} {ids : List Nat} (hcov : envCovers env ids)
    (x : Nat) (v : Int) :
    envCovers (envSet env x v) (x :: ids) := by
  intro y hy
  simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hy
  rcases hy with rfl | hmem
  · exact ⟨v, envGet_envSet_eq env y v⟩
  · by_cases heq : x = y
    · subst heq
      exact ⟨v, envGet_envSet_eq env x v⟩
    · rw [envGet_envSet_ne env v heq]
      exact hcov y hmem

theorem envCovers_mono_envSet {env : Env} {ids : List Nat} (hcov : envCovers env ids)
    (x : Nat) (v : Int) :
    envCovers (envSet env x v) ids := by
  intro y hy
  by_cases heq : x = y
  · subst heq
    exact ⟨v, envGet_envSet_eq env x v⟩
  · rw [envGet_envSet_ne env v heq]
    exact hcov y hy

/-! ============================================================================
    Section 4: Zero Accidental Shadowing, Frame Isolation & Totality Theorems
    ============================================================================ -/

/-- **Zero Accidental Shadowing (Fields immune to Locals)**:
    Reading a block field `.f` produces the EXACT same result regardless of what
    is bound in `locals` — even if a local with the exact same name `f` is bound! -/
theorem fieldRead_invariant_under_local_mutation (F N L1 L2 : Env) (f : Nat) :
    evalExpr { fields := F, nextFields := N, locals := L1 } (.fieldRead f) =
    evalExpr { fields := F, nextFields := N, locals := L2 } (.fieldRead f) := by
  rfl

/-- **Zero Accidental Shadowing (Locals immune to Fields)**:
    Reading a block local `x` produces the EXACT same result regardless of what
    is bound in `fields` or `nextFields` — even if `.x` is assigned or primed! -/
theorem localVar_invariant_under_field_mutation (F1 F2 N1 N2 L : Env) (x : Nat) :
    evalExpr { fields := F1, nextFields := N1, locals := L } (.localVar x) =
    evalExpr { fields := F2, nextFields := N2, locals := L } (.localVar x) := by
  rfl

/-- Frame Isolation 1: `localBind x rhs` NEVER modifies `fields` or `nextFields`,
    even when `x` collides with an existing field name. -/
theorem localBind_preserves_fields_and_nextFields (st st' : BlockState) (x : Nat) (rhs : Expr)
    (h : evalStmt st (.localBind x rhs) = .ok st') :
    st'.fields = st.fields ∧ st'.nextFields = st.nextFields := by
  simp only [evalStmt] at h
  cases he : evalExpr st rhs with
  | err e => rw [he] at h; cases h
  | ok v =>
      rw [he] at h
      injection h with hst
      subst hst
      exact ⟨rfl, rfl⟩

/-- Frame Isolation 2: `fieldAssign x rhs` NEVER modifies `locals` or `nextFields`,
    even when `x` collides with an existing local variable name. -/
theorem fieldAssign_preserves_locals_and_nextFields (st st' : BlockState) (x : Nat) (rhs : Expr)
    (h : evalStmt st (.fieldAssign x rhs) = .ok st') :
    st'.locals = st.locals ∧ st'.nextFields = st.nextFields := by
  simp only [evalStmt] at h
  cases he : evalExpr st rhs with
  | err e => rw [he] at h; cases h
  | ok v =>
      rw [he] at h
      injection h with hst
      subst hst
      exact ⟨rfl, rfl⟩

/-- Frame Isolation 3: `fieldPrimeUpdate x rhs` NEVER modifies `locals` or
    current-step `fields`, updating ONLY `nextFields[x]`. -/
theorem fieldPrimeUpdate_preserves_locals_and_current_fields
    (st st' : BlockState) (x : Nat) (rhs : Expr)
    (h : evalStmt st (.fieldPrimeUpdate x rhs) = .ok st') :
    st'.locals = st.locals ∧
    st'.fields = st.fields ∧
    ∃ v, evalExpr st rhs = .ok v ∧ st'.nextFields = envSet st.nextFields x v := by
  simp only [evalStmt] at h
  cases hf : envGet st.fields x with
  | none => rw [hf] at h; cases h
  | some _ =>
      rw [hf] at h
      cases he : evalExpr st rhs with
      | err e => rw [he] at h; cases h
      | ok v =>
          rw [he] at h
          injection h with hst
          subst hst
          exact ⟨rfl, rfl, v, rfl, rfl⟩

/-- Same-Name Coexistence Theorem:
    When field `.x` holds `vf` and local `x` holds `vl`, evaluating
    `.x' = .x + x;` writes `vf + vl` to `nextFields[x]`, preserves `fields[x] = vf`
    and `locals[x] = vl`, and after `commitPrimed` advances `fields[x]` to `vf + vl`
    while `locals[x]` remains `vl`. -/
theorem same_name_field_and_local_coexistence
    (st : BlockState) (x : Nat) (vf vl : Int)
    (hf : envGet st.fields x = some vf)
    (hl : envGet st.locals x = some vl) :
    ∃ st',
      evalStmt st (.fieldPrimeUpdate x (.add (.fieldRead x) (.localVar x))) = .ok st' ∧
      envGet st'.fields x = some vf ∧
      envGet st'.locals x = some vl ∧
      envGet st'.nextFields x = some (vf + vl) ∧
      envGet (commitPrimed st').fields x = some (vf + vl) ∧
      envGet (commitPrimed st').locals x = some vl := by
  refine ⟨{ st with nextFields := envSet st.nextFields x (vf + vl) }, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [evalStmt, evalExpr, hf, hl]
  · exact hf
  · exact hl
  · exact envGet_envSet_eq st.nextFields x (vf + vl)
  · exact envGet_append_some _ _ x (vf + vl) (envGet_envSet_eq st.nextFields x (vf + vl))
  · exact hl

/-- Predicate: `x` does NOT appear as a `localVar` read in an expression
    (note: `.fieldRead x` IS permitted and does NOT count!). -/
def noLocalReadExpr (x : Nat) : Expr → Prop
  | .lit _       => True
  | .localVar y  => y ≠ x
  | .fieldRead _ => True
  | .add l r     => noLocalReadExpr x l ∧ noLocalReadExpr x r

mutual
  /-- Predicate: `x` does NOT appear as a `localVar` read anywhere in a statement
      (reads of `.x`, assignments `.x = ...`, and primed updates `.x' = ...` ARE
      all permitted!). -/
  def noLocalReadStmt (x : Nat) : Stmt → Prop
    | .localBind _ rhs        => noLocalReadExpr x rhs
    | .fieldAssign _ rhs      => noLocalReadExpr x rhs
    | .fieldPrimeUpdate _ rhs => noLocalReadExpr x rhs
    | .ifStmt c t e           =>
        noLocalReadExpr x c ∧ noLocalReadStmts x t ∧ noLocalReadStmts x e

  def noLocalReadStmts (x : Nat) : List Stmt → Prop
    | []      => True
    | s :: ss => noLocalReadStmt x s ∧ noLocalReadStmts x ss
end

/-- Two local environments agree everywhere except possibly at `x`. -/
def localsAgreeExcept (x : Nat) (L1 L2 : Env) : Prop :=
  ∀ y, y ≠ x → envGet L1 y = envGet L2 y

theorem localsAgreeExcept_envSet_same (x : Nat) (L : Env) (v : Int) :
    localsAgreeExcept x (envSet L x v) L := by
  intro y hy
  exact envGet_envSet_ne L v (Ne.symm hy)

theorem localsAgreeExcept_envSet_both (x z : Nat) (L1 L2 : Env) (v : Int)
    (h : localsAgreeExcept x L1 L2) :
    localsAgreeExcept x (envSet L1 z v) (envSet L2 z v) := by
  intro y hy
  by_cases hzy : z = y
  · subst hzy
    rw [envGet_envSet_eq, envGet_envSet_eq]
  · rw [envGet_envSet_ne L1 v hzy, envGet_envSet_ne L2 v hzy]
    exact h y hy

/-- Expression evaluation is invariant under changing `locals[x]` whenever `x`
    does not appear as a `localVar` in `e` — even if `.fieldRead x` appears! -/
theorem evalExpr_local_noninterference (x : Nat) (F N L1 L2 : Env) (e : Expr)
    (hagree : localsAgreeExcept x L1 L2)
    (hno : noLocalReadExpr x e) :
    evalExpr { fields := F, nextFields := N, locals := L1 } e =
    evalExpr { fields := F, nextFields := N, locals := L2 } e := by
  induction e with
  | lit v => rfl
  | localVar y =>
      simp only [evalExpr]
      rw [hagree y hno]
  | fieldRead y => rfl
  | add l r ihl ihr =>
      simp only [evalExpr]
      rw [ihl hno.1, ihr hno.2]

mutual
  /-- Statement evaluation preserves exact `fields` and `nextFields` (and
      `localsAgreeExcept x`) whenever `x` is not read as a `localVar` — even if
      `.x`, `.x = ...`, and `.x' = ...` are used throughout the statement! -/
  theorem evalStmt_local_noninterference (x : Nat) (F N L1 L2 : Env) (s : Stmt)
      (hagree : localsAgreeExcept x L1 L2)
      (hno : noLocalReadStmt x s) :
      match evalStmt { fields := F, nextFields := N, locals := L1 } s,
            evalStmt { fields := F, nextFields := N, locals := L2 } s with
      | .ok s1, .ok s2 =>
          s1.fields = s2.fields ∧ s1.nextFields = s2.nextFields ∧
          localsAgreeExcept x s1.locals s2.locals
      | .err e1, .err e2 => e1 = e2
      | _, _ => False := by
    cases s with
    | localBind z rhs =>
        simp only [evalStmt]
        rw [evalExpr_local_noninterference x F N L1 L2 rhs hagree hno]
        cases evalExpr { fields := F, nextFields := N, locals := L2 } rhs with
        | err e => rfl
        | ok v => exact ⟨rfl, rfl, localsAgreeExcept_envSet_both x z L1 L2 v hagree⟩
    | fieldAssign z rhs =>
        simp only [evalStmt]
        rw [evalExpr_local_noninterference x F N L1 L2 rhs hagree hno]
        cases evalExpr { fields := F, nextFields := N, locals := L2 } rhs with
        | err e => rfl
        | ok v => exact ⟨rfl, rfl, hagree⟩
    | fieldPrimeUpdate z rhs =>
        simp only [evalStmt]
        cases envGet F z with
        | none => rfl
        | some _ =>
            rw [evalExpr_local_noninterference x F N L1 L2 rhs hagree hno]
            cases evalExpr { fields := F, nextFields := N, locals := L2 } rhs with
            | err e => rfl
            | ok v => exact ⟨rfl, rfl, hagree⟩
    | ifStmt c t e =>
        simp only [evalStmt]
        rw [evalExpr_local_noninterference x F N L1 L2 c hagree hno.1]
        cases evalExpr { fields := F, nextFields := N, locals := L2 } c with
        | err er => rfl
        | ok vc =>
            by_cases hcond : (vc != 0) = true
            · simp only [hcond, ↓reduceIte]
              have hbr := evalStmts_local_noninterference x F N L1 L2 t hagree hno.2.1
              cases ht1 : evalStmts { fields := F, nextFields := N, locals := L1 } t <;>
              cases ht2 : evalStmts { fields := F, nextFields := N, locals := L2 } t <;>
              simp [ht1, ht2] at hbr ⊢
              · exact ⟨hbr.1, hbr.2.1, hagree⟩
              · exact hbr
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
              have hbr := evalStmts_local_noninterference x F N L1 L2 e hagree hno.2.2
              cases he1 : evalStmts { fields := F, nextFields := N, locals := L1 } e <;>
              cases he2 : evalStmts { fields := F, nextFields := N, locals := L2 } e <;>
              simp [he1, he2] at hbr ⊢
              · exact ⟨hbr.1, hbr.2.1, hagree⟩
              · exact hbr

  theorem evalStmts_local_noninterference (x : Nat) (F N L1 L2 : Env) (ss : List Stmt)
      (hagree : localsAgreeExcept x L1 L2)
      (hno : noLocalReadStmts x ss) :
      match evalStmts { fields := F, nextFields := N, locals := L1 } ss,
            evalStmts { fields := F, nextFields := N, locals := L2 } ss with
      | .ok s1, .ok s2 =>
          s1.fields = s2.fields ∧ s1.nextFields = s2.nextFields ∧
          localsAgreeExcept x s1.locals s2.locals
      | .err e1, .err e2 => e1 = e2
      | _, _ => False := by
    cases ss with
    | nil => exact ⟨rfl, rfl, hagree⟩
    | cons s tail =>
        simp only [evalStmts]
        have hs := evalStmt_local_noninterference x F N L1 L2 s hagree hno.1
        cases h1 : evalStmt { fields := F, nextFields := N, locals := L1 } s <;>
        cases h2 : evalStmt { fields := F, nextFields := N, locals := L2 } s <;>
        simp [h1, h2] at hs ⊢
        · rcases hs with ⟨hf, hn, hl⟩
          rename_i st1 st2
          have hst1 : st1 = { fields := st2.fields, nextFields := st2.nextFields, locals := st1.locals } := by
            cases st1; simp_all
          have hst2 : st2 = { fields := st2.fields, nextFields := st2.nextFields, locals := st2.locals } := by
            cases st2; rfl
          rw [hst1, hst2]
          exact evalStmts_local_noninterference x st2.fields st2.nextFields st1.locals st2.locals tail hl hno.2
        · exact hs
end

/-- **Dead Local Binding Non-Interference Corollary**:
    Prepending `x = rhs;` (for any `rhs` evaluating to `v`) to a block `ss` that
    never reads `localVar x` leaves the resulting `fields` and `nextFields`
    strictly identical — even if `ss` reads `.x`, assigns `.x = ...`, and primes
    `.x' = ...`! -/
theorem dead_local_bind_noninterference
    (st stBase stWithBind : BlockState) (x : Nat) (rhs : Expr) (v : Int) (ss : List Stmt)
    (hrhs : evalExpr st rhs = .ok v)
    (hno : noLocalReadStmts x ss)
    (hbase : evalStmts st ss = .ok stBase)
    (hbind : evalStmts st (.localBind x rhs :: ss) = .ok stWithBind) :
    stWithBind.fields = stBase.fields ∧ stWithBind.nextFields = stBase.nextFields := by
  simp only [evalStmts, evalStmt, hrhs] at hbind
  have hni := evalStmts_local_noninterference x st.fields st.nextFields
    (envSet st.locals x v) st.locals ss (localsAgreeExcept_envSet_same x st.locals v) hno
  have hst : { fields := st.fields, nextFields := st.nextFields, locals := st.locals } = st := by
    cases st; rfl
  rw [hst, hbase, hbind] at hni
  exact ⟨hni.1, hni.2.1⟩

/-- Static-checker soundness for expressions: well-checked expressions evaluate
    without unbound-local or unbound-field errors. -/
theorem checkExpr_eval_ok (st : BlockState) (fs ls : List Nat) (e : Expr)
    (hf : envCovers st.fields fs) (hl : envCovers st.locals ls)
    (hchk : checkExpr fs ls e = true) :
    ∃ v, evalExpr st e = .ok v := by
  induction e with
  | lit v => exact ⟨v, rfl⟩
  | localVar x =>
      simp only [checkExpr] at hchk
      rcases hl x hchk with ⟨v, hv⟩
      exact ⟨v, by simp [evalExpr, hv]⟩
  | fieldRead x =>
      simp only [checkExpr] at hchk
      rcases hf x hchk with ⟨v, hv⟩
      exact ⟨v, by simp [evalExpr, hv]⟩
  | add l r ihl ihr =>
      simp only [checkExpr, Bool.and_eq_true] at hchk
      rcases ihl hchk.1 with ⟨vl, hvl⟩
      rcases ihr hchk.2 with ⟨vr, hvr⟩
      exact ⟨vl + vr, by simp [evalExpr, hvl, hvr]⟩

mutual
  /-- Static-checker totality for statements: every statement passing `checkStmt`
      evaluates cleanly and preserves `envCovers` for both namespaces. -/
  theorem checkStmt_eval_ok (st : BlockState) (fs ls fs' ls' : List Nat) (s : Stmt)
      (hf : envCovers st.fields fs) (hl : envCovers st.locals ls)
      (hchk : checkStmt fs ls s = some (fs', ls')) :
      ∃ st', evalStmt st s = .ok st' ∧ envCovers st'.fields fs' ∧ envCovers st'.locals ls' := by
    cases s with
    | localBind x rhs =>
        simp only [checkStmt] at hchk
        split at hchk
        · rename_i he
          injection hchk with hp
          have hfs : fs = fs' := congrArg Prod.fst hp
          have hls : x :: ls = ls' := congrArg Prod.snd hp
          subst hfs; subst hls
          rcases checkExpr_eval_ok st fs ls rhs hf hl he with ⟨v, hv⟩
          exact ⟨{ st with locals := envSet st.locals x v },
            by simp [evalStmt, hv], hf, envCovers_envSet hl x v⟩
        · cases hchk
    | fieldAssign x rhs =>
        simp only [checkStmt] at hchk
        split at hchk
        · rename_i he
          injection hchk with hp
          have hfs : x :: fs = fs' := congrArg Prod.fst hp
          have hls : ls = ls' := congrArg Prod.snd hp
          subst hfs; subst hls
          rcases checkExpr_eval_ok st fs ls rhs hf hl he with ⟨v, hv⟩
          exact ⟨{ st with fields := envSet st.fields x v },
            by simp [evalStmt, hv], envCovers_envSet hf x v, hl⟩
        · cases hchk
    | fieldPrimeUpdate x rhs =>
        simp only [checkStmt] at hchk
        split at hchk
        · rename_i hboth
          simp only [Bool.and_eq_true] at hboth
          injection hchk with hp
          have hfs : fs = fs' := congrArg Prod.fst hp
          have hls : ls = ls' := congrArg Prod.snd hp
          subst hfs; subst hls
          rcases hf x hboth.1 with ⟨vf, hvf⟩
          rcases checkExpr_eval_ok st fs ls rhs hf hl hboth.2 with ⟨v, hv⟩
          exact ⟨{ st with nextFields := envSet st.nextFields x v },
            by simp [evalStmt, hvf, hv], hf, hl⟩
        · cases hchk
    | ifStmt c t e =>
        simp only [checkStmt] at hchk
        split at hchk
        · rename_i hc
          cases ht : checkStmts fs ls t with
          | none => rw [ht] at hchk; cases hchk
          | some p1 =>
              cases he : checkStmts fs ls e with
              | none => rw [ht, he] at hchk; cases hchk
              | some p2 =>
                  rw [ht, he] at hchk
                  injection hchk with hp
                  have hfs : fs = fs' := congrArg Prod.fst hp
                  have hls : ls = ls' := congrArg Prod.snd hp
                  subst hfs; subst hls
                  rcases checkExpr_eval_ok st fs ls c hf hl hc with ⟨vc, hvc⟩
                  by_cases hcond : (vc != 0) = true
                  · rcases checkStmts_eval_ok st fs ls p1.1 p1.2 t hf hl ht with ⟨st1, hst1, _, _⟩
                    have hcov : envCovers st1.fields fs :=
                      checkStmts_preserves_fields_subset st st1 fs ls p1.1 p1.2 t hf hl ht hst1
                    exact ⟨{ st1 with locals := st.locals },
                      by simp [evalStmt, hvc, hcond, hst1], hcov, hl⟩
                  · rcases checkStmts_eval_ok st fs ls p2.1 p2.2 e hf hl he with ⟨st2, hst2, _, _⟩
                    have hcov : envCovers st2.fields fs :=
                      checkStmts_preserves_fields_subset st st2 fs ls p2.1 p2.2 e hf hl he hst2
                    exact ⟨{ st2 with locals := st.locals },
                      by simp [evalStmt, hvc, hcond, hst2], hcov, hl⟩
        · cases hchk

  theorem checkStmts_eval_ok (st : BlockState) (fs ls fs' ls' : List Nat) (ss : List Stmt)
      (hf : envCovers st.fields fs) (hl : envCovers st.locals ls)
      (hchk : checkStmts fs ls ss = some (fs', ls')) :
      ∃ st', evalStmts st ss = .ok st' ∧ envCovers st'.fields fs' ∧ envCovers st'.locals ls' := by
    cases ss with
    | nil =>
        simp only [checkStmts] at hchk
        injection hchk with hp
        have hfs : fs = fs' := congrArg Prod.fst hp
        have hls : ls = ls' := congrArg Prod.snd hp
        subst hfs; subst hls
        exact ⟨st, rfl, hf, hl⟩
    | cons s tail =>
        simp only [checkStmts] at hchk
        cases hs : checkStmt fs ls s with
        | none => rw [hs] at hchk; cases hchk
        | some p =>
            rw [hs] at hchk
            rcases checkStmt_eval_ok st fs ls p.1 p.2 s hf hl hs with ⟨st1, hst1, hf1, hl1⟩
            rcases checkStmts_eval_ok st1 p.1 p.2 fs' ls' tail hf1 hl1 hchk with ⟨st2, hst2, hf2, hl2⟩
            exact ⟨st2, by simp [evalStmts, hst1, hst2], hf2, hl2⟩

  /-- Helper: evaluating any checked statement preserves coverage of the
      initial `fieldSet` (fields are only added, never removed). -/
  theorem checkStmt_preserves_fields_subset (st st' : BlockState)
      (fs ls fs' ls' : List Nat) (s : Stmt)
      (hf : envCovers st.fields fs) (hl : envCovers st.locals ls)
      (hchk : checkStmt fs ls s = some (fs', ls'))
      (heval : evalStmt st s = .ok st') :
      envCovers st'.fields fs := by
    cases s with
    | localBind x rhs =>
        have hfr := localBind_preserves_fields_and_nextFields st st' x rhs heval
        rw [hfr.1]; exact hf
    | fieldAssign x rhs =>
        simp only [evalStmt] at heval
        cases hr : evalExpr st rhs with
        | err e => rw [hr] at heval; cases heval
        | ok v =>
            rw [hr] at heval
            injection heval with hst
            subst hst
            exact envCovers_mono_envSet hf x v
    | fieldPrimeUpdate x rhs =>
        have hfr := fieldPrimeUpdate_preserves_locals_and_current_fields st st' x rhs heval
        rw [hfr.2.1]; exact hf
    | ifStmt c t e =>
        simp only [checkStmt] at hchk
        split at hchk
        · cases ht : checkStmts fs ls t with
          | none => rw [ht] at hchk; cases hchk
          | some p1 =>
              cases he : checkStmts fs ls e with
              | none => rw [ht, he] at hchk; cases hchk
              | some p2 =>
                  simp only [evalStmt] at heval
                  cases hc : evalExpr st c with
                  | err er => rw [hc] at heval; cases heval
                  | ok vc =>
                      rw [hc] at heval
                      by_cases hcond : (vc != 0) = true
                      · simp only [hcond, ↓reduceIte] at heval
                        cases hbr : evalStmts st t with
                        | err er => rw [hbr] at heval; cases heval
                        | ok st1 =>
                            rw [hbr] at heval
                            injection heval with hst
                            subst hst
                            exact checkStmts_preserves_fields_subset st st1 fs ls p1.1 p1.2 t hf hl ht hbr
                      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at heval
                        cases hbr : evalStmts st e with
                        | err er => rw [hbr] at heval; cases heval
                        | ok st2 =>
                            rw [hbr] at heval
                            injection heval with hst
                            subst hst
                            exact checkStmts_preserves_fields_subset st st2 fs ls p2.1 p2.2 e hf hl he hbr
        · cases hchk

  theorem checkStmts_preserves_fields_subset (st st' : BlockState)
      (fs ls fs' ls' : List Nat) (ss : List Stmt)
      (hf : envCovers st.fields fs) (hl : envCovers st.locals ls)
      (hchk : checkStmts fs ls ss = some (fs', ls'))
      (heval : evalStmts st ss = .ok st') :
      envCovers st'.fields fs := by
    cases ss with
    | nil =>
        simp only [evalStmts] at heval
        injection heval with hst
        subst hst
        exact hf
    | cons s tail =>
        simp only [checkStmts] at hchk
        cases hs : checkStmt fs ls s with
        | none => rw [hs] at hchk; cases hchk
        | some p =>
            rw [hs] at hchk
            simp only [evalStmts] at heval
            cases hst1 : evalStmt st s with
            | err e => rw [hst1] at heval; cases heval
            | ok st1 =>
                rw [hst1] at heval
                have hcov1 : envCovers st1.fields p.1 := by
                  rcases checkStmt_eval_ok st fs ls p.1 p.2 s hf hl hs with ⟨st1', h1', hf1', _⟩
                  rw [hst1] at h1'
                  injection h1' with heq
                  subst heq
                  exact hf1'
                have hl1 : envCovers st1.locals p.2 := by
                  rcases checkStmt_eval_ok st fs ls p.1 p.2 s hf hl hs with ⟨st1', h1', _, hl1'⟩
                  rw [hst1] at h1'
                  injection h1' with heq
                  subst heq
                  exact hl1'
                have hsub2 : envCovers st'.fields p.1 :=
                  checkStmts_preserves_fields_subset st1 st' p.1 p.2 fs' ls' tail hcov1 hl1 hchk heval
                intro x hx
                have hmem_p1 : p.1.contains x = true := by
                  cases s with
                  | localBind _ _ =>
                      simp only [checkStmt] at hs
                      split at hs
                      · injection hs with hp; rw [← congrArg Prod.fst hp]; exact hx
                      · cases hs
                  | fieldAssign y _ =>
                      simp only [checkStmt] at hs
                      split at hs
                      · injection hs with hp
                        rw [← congrArg Prod.fst hp]
                        simp only [List.contains_cons, Bool.or_eq_true]
                        exact Or.inr hx
                      · cases hs
                  | fieldPrimeUpdate _ _ =>
                      simp only [checkStmt] at hs
                      split at hs
                      · injection hs with hp; rw [← congrArg Prod.fst hp]; exact hx
                      · cases hs
                  | ifStmt _ t e =>
                      simp only [checkStmt] at hs
                      split at hs
                      · cases ht : checkStmts fs ls t <;> cases he : checkStmts fs ls e <;>
                        simp [ht, he] at hs
                        rw [← congrArg Prod.fst hs]; exact hx
                      · cases hs
                exact hsub2 x hmem_p1
end

/-! ============================================================================
    Section 5: Master Soundness Composition Theorem
    ============================================================================ -/

/-- **Master Theorem — Explicit Dot-Prefix Block Field Access Soundness**:
    Unites all five guarantees of Zed's explicit `.acc` / `.acc'` rule:
    1. Unambiguous lexical separation between `localVar` and `fieldRead`.
    2. Exact parser-emitter round-trip and syntactic injectivity for blocks.
    3. Fail-closed rejection of bare primed updates (`x' = rhs;`).
    4. Zero accidental shadowing (fields immune to locals, locals immune to fields).
    5. Static-checker totality (well-checked blocks evaluate with zero lookup faults). -/
theorem grammar_explicit_dot_field_access_sound :
    (∀ x y : Nat, emitExpr (.localVar x) ≠ emitExpr (.fieldRead y)) ∧
    (∀ s1 s2 : List Stmt, emitStmts s1 = emitStmts s2 → s1 = s2) ∧
    (∀ fuel x : Nat, ∀ rest : List Tok,
      parseStmt (fuel + 1) (.ident x :: .prime :: rest) = .err (.barePrimedUpdateRejected x)) ∧
    (∀ F N L1 L2 : Env, ∀ f : Nat,
      evalExpr { fields := F, nextFields := N, locals := L1 } (.fieldRead f) =
      evalExpr { fields := F, nextFields := N, locals := L2 } (.fieldRead f)) ∧
    (∀ F1 F2 N1 N2 L : Env, ∀ x : Nat,
      evalExpr { fields := F1, nextFields := N1, locals := L } (.localVar x) =
      evalExpr { fields := F2, nextFields := N2, locals := L } (.localVar x)) ∧
    (∀ st fs ls fs' ls' ss,
      envCovers st.fields fs → envCovers st.locals ls →
      checkStmts fs ls ss = some (fs', ls') →
      ∃ st', evalStmts st ss = .ok st' ∧ envCovers st'.fields fs' ∧ envCovers st'.locals ls') := by
  refine ⟨lexical_read_disjoint, ?_, bare_primed_update_rejected,
          fieldRead_invariant_under_local_mutation,
          localVar_invariant_under_field_mutation, ?_⟩
  · intro s1 s2 h
    exact emitStmts_injective h
  · intro st fs ls fs' ls' ss hf hl hchk
    exact checkStmts_eval_ok st fs ls fs' ls' ss hf hl hchk

/-! ============================================================================
    Section 6: Concrete Positive Witnesses & Fail-Closed Negative Controls
    ============================================================================ -/

/-- Canonical identifier `acc` (ID = 0) used across witnesses & negative controls. -/
def ID_ACC : Nat := 0

/-- Positive Witness 1:
    Block with initial field `.acc = 10`, introducing colliding local `acc = 3`,
    and updating `.acc' = .acc + acc;`.
    - Parses unambiguously from its emitted token stream.
    - Passes `checkStmts [ID_ACC] []`.
    - Evaluates to `fields[acc] = 10`, `locals[acc] = 3`, `nextFields[acc] = 13`.
    - After `commitPrimed`, `fields[acc] = 13` while `locals[acc]` stays `3`. -/
def posProgCoexist : List Stmt :=
  [ .localBind ID_ACC (.lit 3)
  , .fieldPrimeUpdate ID_ACC (.add (.fieldRead ID_ACC) (.localVar ID_ACC))
  ]

def posInitState : BlockState :=
  { fields := [(ID_ACC, 10)], nextFields := [], locals := [] }

theorem witness_pos1_coexisting_field_and_local_sound :
    parseStmts (stmtsFuel posProgCoexist) (emitStmts posProgCoexist) = .ok (posProgCoexist, []) ∧
    (checkStmts [ID_ACC] [] posProgCoexist).isSome = true ∧
    match evalStmts posInitState posProgCoexist with
    | .ok st' =>
        envGet st'.fields ID_ACC = some 10 ∧
        envGet st'.locals ID_ACC = some 3 ∧
        envGet st'.nextFields ID_ACC = some 13 ∧
        envGet (commitPrimed st').fields ID_ACC = some 13 ∧
        envGet (commitPrimed st').locals ID_ACC = some 3
    | .err _ => False := by
  refine ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Positive Witness 2:
    Nested `if` branch binding a colliding local `acc = 100;` while reading
    outer `.acc` (10) and updating `.acc' = .acc + acc;` — outer local `acc = 3`
    is restored on exit and `.acc` was never shadowed! -/
def posProgNestedIf : List Stmt :=
  [ .localBind ID_ACC (.lit 3)
  , .ifStmt (.lit 1)
      [ .localBind ID_ACC (.lit 100)
      , .fieldPrimeUpdate ID_ACC (.add (.fieldRead ID_ACC) (.localVar ID_ACC))
      ]
      [ .fieldPrimeUpdate ID_ACC (.fieldRead ID_ACC) ]
  ]

theorem witness_pos2_nested_if_no_shadowing :
    parseStmts (stmtsFuel posProgNestedIf) (emitStmts posProgNestedIf) = .ok (posProgNestedIf, []) ∧
    (checkStmts [ID_ACC] [] posProgNestedIf).isSome = true ∧
    match evalStmts posInitState posProgNestedIf with
    | .ok st' =>
        envGet st'.fields ID_ACC = some 10 ∧
        envGet st'.locals ID_ACC = some 3 ∧
        envGet st'.nextFields ID_ACC = some 110
    | .err _ => False := by
  refine ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩⟩

/-! ### Negative-Control Models (Proving Safety Guards Cannot Be Weakened) -/

/-- Weakened implicit-lookup evaluator (OMITS mandatory `.` prefix on reads):
    resolves bare `x` by checking `locals` first, falling back to `fields`. -/
def evalImplicitReadWeak (st : BlockState) (x : Nat) : Option Int :=
  match envGet st.locals x with
  | some v => some v
  | none   => envGet st.fields x

/-- **Negative Control 1 — Omitting `.` on Field Reads Causes Silent Shadowing**:
    Under the weakened implicit-lookup rule, adding a local `acc = 999;` silently
    hijacks a read of `acc` from `10` (the block field) to `999`, whereas Zed's
    explicit `.acc` read remains stably `10`. -/
theorem neg_ctrl_1_implicit_bare_field_read_shadowed_by_local :
    let stBefore : BlockState := { fields := [(ID_ACC, 10)], nextFields := [], locals := [] }
    let stAfter  : BlockState := { fields := [(ID_ACC, 10)], nextFields := [], locals := [(ID_ACC, 999)] }
    evalImplicitReadWeak stBefore ID_ACC = some 10 ∧
    evalImplicitReadWeak stAfter ID_ACC = some 999 ∧
    evalImplicitReadWeak stBefore ID_ACC ≠ evalImplicitReadWeak stAfter ID_ACC ∧
    evalExpr stBefore (.fieldRead ID_ACC) = .ok 10 ∧
    evalExpr stAfter (.fieldRead ID_ACC) = .ok 10 := by
  decide

/-- Weakened bare primed-update semantics (OMITS mandatory `.` on primed updates):
    when `x' = v;` is written without a leading `.`, a local-first resolver
    redirects the update to `locals` if a local `x` exists, silently leaving
    `nextFields[x]` stale! -/
def evalBarePrimeUpdateWeak (st : BlockState) (x : Nat) (v : Int) : BlockState :=
  match envGet st.locals x with
  | some _ => { st with locals := envSet st.locals x v }
  | none   => { st with nextFields := envSet st.nextFields x v }

/-- **Negative Control 2 — Omitting `.` on Primed Updates Breaks Fail-Closed Rejection & Hijacks Target**:
    1. Zed's strict LL(3) parser rejects bare `acc' = 11;` with `barePrimedUpdateRejected`.
    2. In a weakened semantics allowing bare `acc' = 11;` with local-first target
       resolution, a colliding local `acc = 3` silently hijacks the primed update
       away from `nextFields`, leaving `nextFields[acc] = none` instead of `some 11`! -/
theorem neg_ctrl_2_bare_primed_update_rejected_and_weak_hijacks_target :
    let barePrimeToks : List Tok := [.ident ID_ACC, .prime, .eq, .lit 11, .semi]
    let stWithLocal : BlockState := { fields := [(ID_ACC, 10)], nextFields := [], locals := [(ID_ACC, 3)] }
    parseStmt 8 barePrimeToks = .err (.barePrimedUpdateRejected ID_ACC) ∧
    envGet (evalBarePrimeUpdateWeak stWithLocal ID_ACC 11).nextFields ID_ACC = none ∧
    envGet (evalBarePrimeUpdateWeak stWithLocal ID_ACC 11).locals ID_ACC = some 11 ∧
    match evalStmt stWithLocal (.fieldPrimeUpdate ID_ACC (.lit 11)) with
    | .ok stStrict =>
        envGet stStrict.nextFields ID_ACC = some 11 ∧
        envGet stStrict.locals ID_ACC = some 3
    | .err _ => False := by
  refine ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩⟩

/-- Weakened dotless expression emitter (OMITS `.dot` prefix on `fieldRead`). -/
def emitExprWeakNoDot : Expr → List Tok
  | .lit v       => [.lit v]
  | .localVar x  => [.ident x]
  | .fieldRead x => [.ident x]
  | .add l r     => .lparen :: emitExprWeakNoDot l ++ [.plus] ++ emitExprWeakNoDot r ++ [.rparen]

/-- **Negative Control 3 — Dropping `.dot` in the Lexer Causes Lexical Ambiguity**:
    Without the leading `.dot` token, `Expr.localVar 0` and `Expr.fieldRead 0`
    are distinct AST nodes that emit the EXACT same token stream `[.ident 0]`,
    destroying syntactic injectivity! -/
theorem neg_ctrl_3_dotless_lexer_collides_local_and_field :
    Expr.localVar ID_ACC ≠ Expr.fieldRead ID_ACC ∧
    emitExprWeakNoDot (.localVar ID_ACC) = emitExprWeakNoDot (.fieldRead ID_ACC) ∧
    emitExpr (.localVar ID_ACC) ≠ emitExpr (.fieldRead ID_ACC) := by
  decide

/-- **Negative Control 4 — Undeclared Field Primed Update Rejected Even When Local Exists**:
    Even if a local variable `acc` is in scope (`localSet = [ID_ACC]`), attempting
    to write `.acc' = 1;` without an existing block field (`fieldSet = []`) fails
    closed in BOTH `checkStmt` (`none`) and `evalStmt` (`.err (.unboundField 0)`). -/
theorem neg_ctrl_4_undeclared_field_prime_rejected_despite_local :
    let stOnlyLocal : BlockState := { fields := [], nextFields := [], locals := [(ID_ACC, 42)] }
    checkStmt [] [ID_ACC] (.fieldPrimeUpdate ID_ACC (.lit 1)) = none ∧
    evalStmt stOnlyLocal (.fieldPrimeUpdate ID_ACC (.lit 1)) = .err (.unboundField ID_ACC) := by
  exact ⟨rfl, rfl⟩

end ZedVerify.GrammarExplicitDotFieldAccessSound

/-! ============================================================================
    Section 7: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.GrammarExplicitDotFieldAccessSound.lexical_read_disjoint' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.GrammarExplicitDotFieldAccessSound.lexical_read_disjoint

/-- info: 'ZedVerify.GrammarExplicitDotFieldAccessSound.bare_primed_update_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.GrammarExplicitDotFieldAccessSound.bare_primed_update_rejected

/-- info: 'ZedVerify.GrammarExplicitDotFieldAccessSound.emitExpr_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GrammarExplicitDotFieldAccessSound.emitExpr_injective

/-- info: 'ZedVerify.GrammarExplicitDotFieldAccessSound.emitStmts_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GrammarExplicitDotFieldAccessSound.emitStmts_injective

/-- info: 'ZedVerify.GrammarExplicitDotFieldAccessSound.fieldRead_invariant_under_local_mutation' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.GrammarExplicitDotFieldAccessSound.fieldRead_invariant_under_local_mutation

/-- info: 'ZedVerify.GrammarExplicitDotFieldAccessSound.localVar_invariant_under_field_mutation' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.GrammarExplicitDotFieldAccessSound.localVar_invariant_under_field_mutation

/-- info: 'ZedVerify.GrammarExplicitDotFieldAccessSound.same_name_field_and_local_coexistence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GrammarExplicitDotFieldAccessSound.same_name_field_and_local_coexistence

/-- info: 'ZedVerify.GrammarExplicitDotFieldAccessSound.dead_local_bind_noninterference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GrammarExplicitDotFieldAccessSound.dead_local_bind_noninterference

/-- info: 'ZedVerify.GrammarExplicitDotFieldAccessSound.grammar_explicit_dot_field_access_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GrammarExplicitDotFieldAccessSound.grammar_explicit_dot_field_access_sound

/-- info: 'ZedVerify.GrammarExplicitDotFieldAccessSound.witness_pos1_coexisting_field_and_local_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GrammarExplicitDotFieldAccessSound.witness_pos1_coexisting_field_and_local_sound

/-- info: 'ZedVerify.GrammarExplicitDotFieldAccessSound.witness_pos2_nested_if_no_shadowing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GrammarExplicitDotFieldAccessSound.witness_pos2_nested_if_no_shadowing

/-- info: 'ZedVerify.GrammarExplicitDotFieldAccessSound.neg_ctrl_1_implicit_bare_field_read_shadowed_by_local' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.GrammarExplicitDotFieldAccessSound.neg_ctrl_1_implicit_bare_field_read_shadowed_by_local

/-- info: 'ZedVerify.GrammarExplicitDotFieldAccessSound.neg_ctrl_2_bare_primed_update_rejected_and_weak_hijacks_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GrammarExplicitDotFieldAccessSound.neg_ctrl_2_bare_primed_update_rejected_and_weak_hijacks_target

/-- info: 'ZedVerify.GrammarExplicitDotFieldAccessSound.neg_ctrl_3_dotless_lexer_collides_local_and_field' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.GrammarExplicitDotFieldAccessSound.neg_ctrl_3_dotless_lexer_collides_local_and_field

/-- info: 'ZedVerify.GrammarExplicitDotFieldAccessSound.neg_ctrl_4_undeclared_field_prime_rejected_despite_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GrammarExplicitDotFieldAccessSound.neg_ctrl_4_undeclared_field_prime_rejected_despite_local
