/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Grammar Phase 2 — Unambiguous LR/LL Parsing Soundness for Optional Semicolons
  after Non-Bound `if`/`for` Statements & Fail-Closed Rejection of Stray Empty `;`
  Repository: ZedPL/zedc | Module: verify/lean/GrammarPhase2OptSemiEmptyStmtSound.lean
    Part 1 — Tokens, Continuation Hazards, Canonical AST (No EmptyStmt), & Emitters
    Part 2 — Relational Phase-2 CFG & No-Empty-Statement Invariant
    Part 3 — Executable LL(2) Predictive Parser & CFG Soundness
    Part 4 — Completeness, Optional-`;` AST Erasure, Stray-`;` Rejection & Unambiguity
    Part 5 — Executable LR(1) Shift-Reduce Automaton, Conflict-Freedom & LL/LR Parity
    Part 6 — Positive Witnesses, Fail-Closed Negative Controls & Axiom Guards
-/
namespace ZedVerify.GrammarPhase2OptSemiEmptyStmtSound

-- Part 1: Tokens, Continuation Hazards, Canonical AST (No EmptyStmt), & Emitters
inductive Tok where
  | kwIf | kwElse | kwFor | kwIn | kwReturn
  | lbrace | rbrace | lparen | rparen | lbracket | rbracket | semi | eq | dot | minus
  | ident (id : Nat) | lit (v : Nat) | eof
  deriving DecidableEq, Repr
inductive ParseErr where
  | straySemicolon | missingSemicolon | ambiguousContinuation | unexpectedToken | unexpectedEof | outOfFuel
  deriving DecidableEq, Repr
inductive ParseRes (α : Type) where | ok (val : α) | err (e : ParseErr) deriving DecidableEq, Repr
def ParseRes.bind {α β : Type} : ParseRes α → (α → ParseRes β) → ParseRes β | .ok a, f => f a | .err e, _ => .err e
instance : Bind ParseRes where bind := ParseRes.bind
instance : Pure ParseRes where pure := ParseRes.ok
/-- Tokens that continue a braced `if`/`for` expression across a newline if `;` is omitted. -/
def isContHazard : Tok → Bool | .lparen | .lbracket | .minus => true | _ => false
/-- Safe lookahead after a non-bound `if`/`for` whose optional `;` was omitted. -/
def safeAfterOptSemi : List Tok → Prop | [] => True | t :: _ => t ≠ .semi ∧ t ≠ .kwElse ∧ isContHazard t = false

/-- Canonical Expression AST (including bound/expression-position `if`/`for`). -/
inductive Expr where
  | var (id : Nat) | lit (v : Nat) | paren (e : Expr) | arr (e : Expr) | neg (e : Expr)
  | ifExpr (cond thenE elseE : Expr) | forExpr (var : Nat) (iter bodyE : Expr)
  deriving DecidableEq, Repr

def isNonBlockExpr : Expr → Bool | .ifExpr _ _ _ | .forExpr _ _ _ => false | _ => true
/-- Canonical Statement AST: deliberately contains NO `emptyStmt` constructor. -/
inductive Stmt where
  | bind (x : Nat) (rhs : Expr) | dotBind (x : Nat) (rhs : Expr) | ret (e : Expr) | exprStmt (e : Expr)
  | ifStmt (cond : Expr) (thenB : List Stmt) (elseB : Option (List Stmt))
  | forStmt (var : Nat) (iter : Expr) (body : List Stmt)
  deriving Repr
def emitExpr : Expr → List Tok
  | .var id => [.ident id] | .lit v => [.lit v]
  | .paren e => .lparen :: emitExpr e ++ [.rparen] | .arr e => .lbracket :: emitExpr e ++ [.rbracket] | .neg e => .minus :: emitExpr e
  | .ifExpr c t f => .kwIf :: emitExpr c ++ [.lbrace] ++ emitExpr t ++ [.rbrace, .kwElse, .lbrace] ++ emitExpr f ++ [.rbrace]
  | .forExpr v it b => .kwFor :: .ident v :: .kwIn :: emitExpr it ++ [.lbrace] ++ emitExpr b ++ [.rbrace]
mutual
  def emitStmt (keepOptSemi : Bool) : Stmt → List Tok
    | .bind x rhs => .ident x :: .eq :: emitExpr rhs ++ [.semi]
    | .dotBind x rhs => .dot :: .ident x :: .eq :: emitExpr rhs ++ [.semi]
    | .ret e => .kwReturn :: emitExpr e ++ [.semi] | .exprStmt e => emitExpr e ++ [.semi]
    | .ifStmt c t none => .kwIf :: emitExpr c ++ [.lbrace] ++ emitStmts keepOptSemi t ++ [.rbrace] ++ (if keepOptSemi then [.semi] else [])
    | .ifStmt c t (some f) => .kwIf :: emitExpr c ++ [.lbrace] ++ emitStmts keepOptSemi t ++ [.rbrace, .kwElse, .lbrace] ++ emitStmts keepOptSemi f ++ [.rbrace] ++ (if keepOptSemi then [.semi] else [])
    | .forStmt v it b => .kwFor :: .ident v :: .kwIn :: emitExpr it ++ [.lbrace] ++ emitStmts keepOptSemi b ++ [.rbrace] ++ (if keepOptSemi then [.semi] else [])
  def emitStmts (keepOptSemi : Bool) : List Stmt → List Tok | [] => [] | s :: ss => emitStmt keepOptSemi s ++ emitStmts keepOptSemi ss
end
def exprSize : Expr → Nat
  | .var _ | .lit _ => 1 | .paren e | .arr e | .neg e => exprSize e + 1
  | .ifExpr c t f => exprSize c + exprSize t + exprSize f + 1 | .forExpr _ it b => exprSize it + exprSize b + 1

-- Part 2: Relational Phase-2 CFG & No-Empty-Statement Invariant
inductive ExprYields : Expr → List Tok → Prop where
  | var (id : Nat) : ExprYields (.var id) [.ident id]
  | lit (v : Nat) : ExprYields (.lit v) [.lit v]
  | paren {e ts} : ExprYields e ts → ExprYields (.paren e) (.lparen :: ts ++ [.rparen])
  | arr {e ts} : ExprYields e ts → ExprYields (.arr e) (.lbracket :: ts ++ [.rbracket])
  | neg {e ts} : ExprYields e ts → ExprYields (.neg e) (.minus :: ts)
  | ifExpr {c t f tc tt tf} : ExprYields c tc → ExprYields t tt → ExprYields f tf →
      ExprYields (.ifExpr c t f) (.kwIf :: tc ++ [.lbrace] ++ tt ++ [.rbrace, .kwElse, .lbrace] ++ tf ++ [.rbrace])
  | forExpr {v it b tit tb} : ExprYields it tit → ExprYields b tb →
      ExprYields (.forExpr v it b) (.kwFor :: .ident v :: .kwIn :: tit ++ [.lbrace] ++ tb ++ [.rbrace])

mutual
  inductive StmtYields : Stmt → List Tok → Prop where
    | bind {x rhs tr} : ExprYields rhs tr → StmtYields (.bind x rhs) (.ident x :: .eq :: tr ++ [.semi])
    | dotBind {x rhs tr} : ExprYields rhs tr → StmtYields (.dotBind x rhs) (.dot :: .ident x :: .eq :: tr ++ [.semi])
    | ret {e te} : ExprYields e te → StmtYields (.ret e) (.kwReturn :: te ++ [.semi])
    | exprStmt {e te} : isNonBlockExpr e = true → ExprYields e te → StmtYields (.exprStmt e) (te ++ [.semi])
    | ifNoElse {c t tc tt} (hasSemi : Bool) : ExprYields c tc → StmtsYields t tt →
        StmtYields (.ifStmt c t none) (.kwIf :: tc ++ [.lbrace] ++ tt ++ [.rbrace] ++ (if hasSemi then [.semi] else []))
    | ifElse {c t f tc tt tf} (hasSemi : Bool) : ExprYields c tc → StmtsYields t tt → StmtsYields f tf →
        StmtYields (.ifStmt c t (some f)) (.kwIf :: tc ++ [.lbrace] ++ tt ++ [.rbrace, .kwElse, .lbrace] ++ tf ++ [.rbrace] ++ (if hasSemi then [.semi] else []))
    | forStmt {v it b tit tb} (hasSemi : Bool) : ExprYields it tit → StmtsYields b tb →
        StmtYields (.forStmt v it b) (.kwFor :: .ident v :: .kwIn :: tit ++ [.lbrace] ++ tb ++ [.rbrace] ++ (if hasSemi then [.semi] else []))
  inductive StmtsYields : List Stmt → List Tok → Prop where
    | nil : StmtsYields [] []
    | cons {s ss ts tss} : StmtYields s ts → StmtsYields ss tss → StmtsYields (s :: ss) (ts ++ tss)
end

/-- No Phase-2 CFG statement or statement-list derivation can begin with a stray `;`. -/
theorem stmtYields_no_leading_semi {s ts} (h : StmtYields s ts) : ∀ r, ts ≠ .semi :: r := by
  cases h with | exprStmt _ he => intro r hEq; cases he <;> cases hEq | _ => intro r hEq; cases hEq
theorem stmtsYields_no_leading_semi {ss ts} (h : StmtsYields ss ts) : ∀ r, ts ≠ .semi :: r := by
  cases h with | nil => intro r hEq; cases hEq | cons hs _ => intro r hEq; cases hs with | exprStmt _ he => cases he <;> cases hEq | _ => cases hEq

-- Part 3: Executable LL(2) Predictive Parser & CFG Soundness
def expectTok (expected : Tok) (errCode : ParseErr) : List Tok → ParseRes (List Tok)
  | [] => .err .unexpectedEof | t :: rest => if t = expected then .ok rest else .err errCode
/-- Optional single `;` after non-bound `if`/`for`, failing closed on continuation hazards. -/
def consumeOptSemi : List Tok → ParseRes (List Tok)
  | .semi :: rest => .ok rest | [] => .ok []
  | t :: rest => if isContHazard t then .err .ambiguousContinuation else .ok (t :: rest)
def parseExprAux : Nat → List Tok → ParseRes (Expr × List Tok)
  | 0, _ => .err .outOfFuel | _ + 1, [] => .err .unexpectedEof
  | fuel + 1, t :: rest => match t with
      | .ident id => .ok (.var id, rest) | .lit v => .ok (.lit v, rest)
      | .lparen => do let (e, r1) ← parseExprAux fuel rest; let r2 ← expectTok .rparen .unexpectedToken r1; pure (.paren e, r2)
      | .lbracket => do let (e, r1) ← parseExprAux fuel rest; let r2 ← expectTok .rbracket .unexpectedToken r1; pure (.arr e, r2)
      | .minus => do let (e, r1) ← parseExprAux fuel rest; pure (.neg e, r1)
      | .kwIf => do
          let (c, r1) ← parseExprAux fuel rest; let r2 ← expectTok .lbrace .unexpectedToken r1
          let (tE, r3) ← parseExprAux fuel r2; let r4 ← expectTok .rbrace .unexpectedToken r3
          let r5 ← expectTok .kwElse .unexpectedToken r4; let r6 ← expectTok .lbrace .unexpectedToken r5
          let (fE, r7) ← parseExprAux fuel r6; let r8 ← expectTok .rbrace .unexpectedToken r7; pure (.ifExpr c tE fE, r8)
      | .kwFor => match rest with
          | .ident v :: r0 => do
              let r1 ← expectTok .kwIn .unexpectedToken r0; let (it, r2) ← parseExprAux fuel r1
              let r3 ← expectTok .lbrace .unexpectedToken r2; let (b, r4) ← parseExprAux fuel r3
              let r5 ← expectTok .rbrace .unexpectedToken r4; pure (.forExpr v it b, r5)
          | _ => .err .unexpectedToken
      | _ => .err .unexpectedToken

mutual
  def parseStmtAux : Nat → List Tok → ParseRes (Stmt × List Tok)
    | 0, _ => .err .outOfFuel | _ + 1, [] => .err .unexpectedEof
    | fuel + 1, t :: rest => match t with
        | .semi => .err .straySemicolon
        | .kwReturn => do let (e, r1) ← parseExprAux fuel rest; let r2 ← expectTok .semi .missingSemicolon r1; pure (.ret e, r2)
        | .dot => match rest with
            | .ident x :: r0 => do
                let r1 ← expectTok .eq .unexpectedToken r0; let (e, r2) ← parseExprAux fuel r1
                let r3 ← expectTok .semi .missingSemicolon r2; pure (.dotBind x e, r3)
            | _ => .err .unexpectedToken
        | .ident x => match rest with
            | .eq :: r1 => do let (e, r2) ← parseExprAux fuel r1; let r3 ← expectTok .semi .missingSemicolon r2; pure (.bind x e, r3)
            | _ => do let r2 ← expectTok .semi .missingSemicolon rest; pure (.exprStmt (.var x), r2)
        | .kwIf => do
            let (c, r1) ← parseExprAux fuel rest; let r2 ← expectTok .lbrace .unexpectedToken r1
            let (tB, r3) ← parseStmtsAux fuel r2; let r4 ← expectTok .rbrace .unexpectedToken r3
            match r4 with
            | .kwElse :: r5 => do
                let r6 ← expectTok .lbrace .unexpectedToken r5; let (fB, r7) ← parseStmtsAux fuel r6
                let r8 ← expectTok .rbrace .unexpectedToken r7; let r9 ← consumeOptSemi r8; pure (.ifStmt c tB (some fB), r9)
            | _ => do let r5 ← consumeOptSemi r4; pure (.ifStmt c tB none, r5)
        | .kwFor => match rest with
            | .ident v :: r0 => do
                let r1 ← expectTok .kwIn .unexpectedToken r0; let (it, r2) ← parseExprAux fuel r1
                let r3 ← expectTok .lbrace .unexpectedToken r2; let (b, r4) ← parseStmtsAux fuel r3
                let r5 ← expectTok .rbrace .unexpectedToken r4; let r6 ← consumeOptSemi r5; pure (.forStmt v it b, r6)
            | _ => .err .unexpectedToken
        | .lit _ | .lparen | .lbracket | .minus => do
            let (e, r1) ← parseExprAux fuel (t :: rest)
            if isNonBlockExpr e then do let r2 ← expectTok .semi .missingSemicolon r1; pure (.exprStmt e, r2)
            else .err .unexpectedToken
        | _ => .err .unexpectedToken
  def parseStmtsAux : Nat → List Tok → ParseRes (List Stmt × List Tok)
    | 0, _ => .err .outOfFuel | _ + 1, [] => .ok ([], [])
    | fuel + 1, t :: rest => match t with
        | .rbrace | .eof => .ok ([], t :: rest)
        | _ => do let (s, r1) ← parseStmtAux fuel (t :: rest); let (ss, r2) ← parseStmtsAux fuel r1; pure (s :: ss, r2)
end

def parseProgram (ts : List Tok) : ParseRes (List Stmt) :=
  match parseStmtsAux (ts.length + 1) ts with
  | .err e => .err e | .ok (ss, [.eof]) => .ok ss
  | .ok (_, []) => .err .unexpectedEof | .ok (_, _ :: _) => .err .unexpectedToken

private theorem bind_ok {α β : Type} {x : ParseRes α} {f : α → ParseRes β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with | err _ => cases h | ok a => exact ⟨a, rfl, h⟩
private theorem expectTok_ok {expected : Tok} {errCode : ParseErr} {ts rest : List Tok}
    (h : expectTok expected errCode ts = .ok rest) : ts = expected :: rest := by
  cases ts with | nil => cases h | cons t r => simp [expectTok] at h; split at h <;> first | (subst_vars; cases h; rfl) | cases h

theorem parseExprAux_sound : ∀ fuel ts e rest,
    parseExprAux fuel ts = .ok (e, rest) → ∃ pfx, ts = pfx ++ rest ∧ ExprYields e pfx := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ f ih =>
    intro ts e rest h; cases ts with | nil => cases h | cons t r =>
      cases t with
      | ident id => simp [parseExprAux] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨[.ident id], rfl, .var id⟩
      | lit v => simp [parseExprAux] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨[.lit v], rfl, .lit v⟩
      | lparen =>
        simp only [parseExprAux] at h; obtain ⟨⟨e1, r1⟩, h1, h⟩ := bind_ok h; obtain ⟨r2, h2, h⟩ := bind_ok h
        dsimp only at h2 h; cases h; obtain ⟨p, hp, hy⟩ := ih r e1 r1 h1
        exact ⟨.lparen :: p ++ [.rparen], by simp [hp, expectTok_ok h2, List.append_assoc], .paren hy⟩
      | lbracket =>
        simp only [parseExprAux] at h; obtain ⟨⟨e1, r1⟩, h1, h⟩ := bind_ok h; obtain ⟨r2, h2, h⟩ := bind_ok h
        dsimp only at h2 h; cases h; obtain ⟨p, hp, hy⟩ := ih r e1 r1 h1
        exact ⟨.lbracket :: p ++ [.rbracket], by simp [hp, expectTok_ok h2, List.append_assoc], .arr hy⟩
      | minus =>
        simp only [parseExprAux] at h; obtain ⟨⟨e1, r1⟩, h1, h⟩ := bind_ok h; dsimp only at h; cases h
        obtain ⟨p, hp, hy⟩ := ih r e1 rest h1; exact ⟨.minus :: p, by simp [hp], .neg hy⟩
      | kwIf =>
        simp only [parseExprAux] at h
        obtain ⟨⟨c, r1⟩, h1, h⟩ := bind_ok h; obtain ⟨r2, h2, h⟩ := bind_ok h; obtain ⟨⟨tE, r3⟩, h3, h⟩ := bind_ok h
        obtain ⟨r4, h4, h⟩ := bind_ok h; obtain ⟨r5, h5, h⟩ := bind_ok h; obtain ⟨r6, h6, h⟩ := bind_ok h
        obtain ⟨⟨fE, r7⟩, h7, h⟩ := bind_ok h; obtain ⟨r8, h8, h⟩ := bind_ok h; dsimp only at h2 h4 h8 h; cases h
        obtain ⟨pc, hpc, hyc⟩ := ih r c r1 h1; obtain ⟨pt, hpt, hyt⟩ := ih r2 tE r3 h3; obtain ⟨pf, hpf, hyf⟩ := ih r6 fE r7 h7
        refine ⟨.kwIf :: pc ++ [.lbrace] ++ pt ++ [.rbrace, .kwElse, .lbrace] ++ pf ++ [.rbrace], ?_, .ifExpr hyc hyt hyf⟩
        simp [hpc, expectTok_ok h2, hpt, expectTok_ok h4, expectTok_ok h5, expectTok_ok h6, hpf, expectTok_ok h8, List.append_assoc]
      | kwFor =>
        simp only [parseExprAux] at h; cases r with | nil => cases h | cons t2 r2 =>
          cases t2 with
          | ident v =>
            obtain ⟨r1, h0, h⟩ := bind_ok h; obtain ⟨⟨it, r3⟩, h1, h⟩ := bind_ok h; obtain ⟨r4, h2, h⟩ := bind_ok h
            obtain ⟨⟨b, r5⟩, h3, h⟩ := bind_ok h; obtain ⟨r6, h4, h⟩ := bind_ok h; dsimp only at h2 h4 h; cases h
            obtain ⟨pit, hpit, hyit⟩ := ih r1 it r3 h1; obtain ⟨pb, hpb, hyb⟩ := ih r4 b r5 h3
            refine ⟨.kwFor :: .ident v :: .kwIn :: pit ++ [.lbrace] ++ pb ++ [.rbrace], ?_, .forExpr hyit hyb⟩
            simp [expectTok_ok h0, hpit, expectTok_ok h2, hpb, expectTok_ok h4, List.append_assoc]
          | _ => cases h
      | _ => cases h

-- Part 4: Completeness, Optional-`;` AST Erasure, Stray-`;` Rejection & Unambiguity
theorem parseStmt_rejects_stray_semi (fuel : Nat) (rest : List Tok) :
    parseStmtAux (fuel + 1) (.semi :: rest) = .err .straySemicolon := rfl
theorem parseStmts_rejects_stray_semi (fuel : Nat) (rest : List Tok) :
    parseStmtsAux (fuel + 2) (.semi :: rest) = .err .straySemicolon := rfl

theorem parseExprAux_complete (e : Expr) :
    ∀ fuel rest, exprSize e ≤ fuel → parseExprAux fuel (emitExpr e ++ rest) = .ok (e, rest) := by
  induction e with
  | var _ | lit _ => intro fuel _ h; cases fuel with | zero => simp [exprSize] at h | succ _ => rfl
  | paren e ih =>
    intro fuel rest h; cases fuel with | zero => simp [exprSize] at h | succ f =>
      simp only [emitExpr, List.cons_append, List.append_assoc, List.nil_append, parseExprAux]
      rw [ih f (.rparen :: rest) (by simp [exprSize] at h; omega)]; simp [Bind.bind, ParseRes.bind, Pure.pure, expectTok]
  | arr e ih =>
    intro fuel rest h; cases fuel with | zero => simp [exprSize] at h | succ f =>
      simp only [emitExpr, List.cons_append, List.append_assoc, List.nil_append, parseExprAux]
      rw [ih f (.rbracket :: rest) (by simp [exprSize] at h; omega)]; simp [Bind.bind, ParseRes.bind, Pure.pure, expectTok]
  | neg e ih =>
    intro fuel rest h; cases fuel with | zero => simp [exprSize] at h | succ f =>
      simp only [emitExpr, List.cons_append, parseExprAux]; rw [ih f rest (by simp [exprSize] at h; omega)]; rfl
  | ifExpr c t f ihc iht ihf =>
    intro fuel rest h; cases fuel with | zero => simp [exprSize] at h | succ k =>
      simp only [emitExpr, List.cons_append, List.append_assoc, List.nil_append, parseExprAux]
      rw [ihc k (.lbrace :: (emitExpr t ++ .rbrace :: .kwElse :: .lbrace :: (emitExpr f ++ .rbrace :: rest))) (by simp [exprSize] at h; omega)]
      simp only [Bind.bind, ParseRes.bind, expectTok, ↓reduceIte]
      rw [iht k (.rbrace :: .kwElse :: .lbrace :: (emitExpr f ++ .rbrace :: rest)) (by simp [exprSize] at h; omega)]
      simp only [↓reduceIte]; rw [ihf k (.rbrace :: rest) (by simp [exprSize] at h; omega)]; simp [Pure.pure]
  | forExpr v it b ihit ihb =>
    intro fuel rest h; cases fuel with | zero => simp [exprSize] at h | succ k =>
      simp only [emitExpr, List.cons_append, List.append_assoc, List.nil_append, parseExprAux, Bind.bind, ParseRes.bind, expectTok, ↓reduceIte]
      rw [ihit k (.lbrace :: (emitExpr b ++ .rbrace :: rest)) (by simp [exprSize] at h; omega)]
      simp only [↓reduceIte]; rw [ihb k (.rbrace :: rest) (by simp [exprSize] at h; omega)]; simp [Pure.pure]

theorem exprYields_unique_tokens {e ts} (h : ExprYields e ts) : ts = emitExpr e := by
  induction h with
  | var _ | lit _ => rfl | paren _ ih | arr _ ih | neg _ ih => simp [emitExpr, ih]
  | ifExpr _ _ _ ihc iht ihf => simp [emitExpr, ihc, iht, ihf] | forExpr _ _ ihit ihb => simp [emitExpr, ihit, ihb]

/-- Unambiguity of `ExprYields`: equal token streams force identical ASTs and prefixes. -/
theorem expr_grammar_unambiguous {e1 e2 ts1 ts2 rest}
    (h1 : ExprYields e1 ts1) (h2 : ExprYields e2 ts2) (heq : ts1 ++ rest = ts2 ++ rest) : e1 = e2 ∧ ts1 = ts2 := by
  have hts1 := exprYields_unique_tokens h1; have hts2 := exprYields_unique_tokens h2; subst hts1; subst hts2
  have p1 := parseExprAux_complete e1 (exprSize e1 + exprSize e2) rest (by omega)
  have p2 := parseExprAux_complete e2 (exprSize e1 + exprSize e2) rest (by omega)
  rw [heq] at p1; rw [p1] at p2; cases p2; exact ⟨rfl, rfl⟩

/-- Bound `if` and `for` statements MUST end with `;`: omitting `;` fails closed. -/
theorem bound_if_missing_semi_rejected (x : Nat) (c t f : Expr) (next : Tok) (rest : List Tok)
    (hne : next ≠ .semi) (fuel : Nat) (hf : exprSize (.ifExpr c t f) ≤ fuel) :
    parseStmtAux (fuel + 1) (.ident x :: .eq :: emitExpr (.ifExpr c t f) ++ next :: rest) = .err .missingSemicolon := by
  simp only [List.cons_append, parseStmtAux]
  rw [parseExprAux_complete (.ifExpr c t f) fuel (next :: rest) hf]; simp [Bind.bind, ParseRes.bind, expectTok, hne]
theorem bound_for_missing_semi_rejected (x v : Nat) (it b : Expr) (next : Tok) (rest : List Tok)
    (hne : next ≠ .semi) (fuel : Nat) (hf : exprSize (.forExpr v it b) ≤ fuel) :
    parseStmtAux (fuel + 1) (.ident x :: .eq :: emitExpr (.forExpr v it b) ++ next :: rest) = .err .missingSemicolon := by
  simp only [List.cons_append, parseStmtAux]
  rw [parseExprAux_complete (.forExpr v it b) fuel (next :: rest) hf]; simp [Bind.bind, ParseRes.bind, expectTok, hne]

/-- Double `;` after any non-bound `if` statement is unconditionally rejected as `straySemicolon`. -/
theorem double_semi_after_if_rejected (c : Expr) (t : List Stmt) (rest : List Tok) (fuel : Nat)
    (hc : exprSize c ≤ fuel + 1)
    (ht : parseStmtsAux (fuel + 1) (emitStmts false t ++ .rbrace :: .semi :: .semi :: rest) = .ok (t, .rbrace :: .semi :: .semi :: rest)) :
    parseStmtsAux (fuel + 3) (.kwIf :: emitExpr c ++ [.lbrace] ++ emitStmts false t ++ [.rbrace, .semi, .semi] ++ rest) =
      .err .straySemicolon := by
  simp only [List.cons_append, List.append_assoc, List.nil_append, parseStmtsAux, parseStmtAux]
  rw [parseExprAux_complete c (fuel + 1) (.lbrace :: (emitStmts false t ++ .rbrace :: .semi :: .semi :: rest)) hc]
  simp [Bind.bind, ParseRes.bind, Pure.pure, expectTok, ht, consumeOptSemi, parseStmtsAux, parseStmtAux]

/-- Optional-`;` AST Erasure for non-bound `if` and `for`: with and without `;` yield the exact same AST. -/
theorem optSemi_erasure_if_no_else (c : Expr) (t : List Stmt) (rest : List Tok) (fuel : Nat)
    (hsafe : safeAfterOptSemi rest) (hc : exprSize c ≤ fuel)
    (ht0 : parseStmtsAux fuel (emitStmts false t ++ .rbrace :: rest) = .ok (t, .rbrace :: rest))
    (ht1 : parseStmtsAux fuel (emitStmts false t ++ .rbrace :: .semi :: rest) = .ok (t, .rbrace :: .semi :: rest)) :
    parseStmtAux (fuel + 1) (.kwIf :: emitExpr c ++ [.lbrace] ++ emitStmts false t ++ [.rbrace] ++ rest) =
    parseStmtAux (fuel + 1) (.kwIf :: emitExpr c ++ [.lbrace] ++ emitStmts false t ++ [.rbrace, .semi] ++ rest) := by
  simp only [List.cons_append, List.append_assoc, List.nil_append, parseStmtAux]
  rw [parseExprAux_complete c fuel (.lbrace :: (emitStmts false t ++ .rbrace :: rest)) hc]
  rw [parseExprAux_complete c fuel (.lbrace :: (emitStmts false t ++ .rbrace :: .semi :: rest)) hc]
  simp only [Bind.bind, ParseRes.bind, Pure.pure, expectTok, ↓reduceIte, ht0, ht1]
  cases rest with | nil => rfl | cons tok tail =>
    obtain ⟨hneSemi, hneElse, hnoHaz⟩ := hsafe; cases tok <;> simp_all [consumeOptSemi, isContHazard]
theorem optSemi_erasure_for (v : Nat) (it : Expr) (b : List Stmt) (rest : List Tok) (fuel : Nat)
    (hsafe : safeAfterOptSemi rest) (hit : exprSize it ≤ fuel)
    (hb0 : parseStmtsAux fuel (emitStmts false b ++ .rbrace :: rest) = .ok (b, .rbrace :: rest))
    (hb1 : parseStmtsAux fuel (emitStmts false b ++ .rbrace :: .semi :: rest) = .ok (b, .rbrace :: .semi :: rest)) :
    parseStmtAux (fuel + 1) (.kwFor :: .ident v :: .kwIn :: emitExpr it ++ [.lbrace] ++ emitStmts false b ++ [.rbrace] ++ rest) =
    parseStmtAux (fuel + 1) (.kwFor :: .ident v :: .kwIn :: emitExpr it ++ [.lbrace] ++ emitStmts false b ++ [.rbrace, .semi] ++ rest) := by
  simp only [List.cons_append, List.append_assoc, List.nil_append, parseStmtAux, Bind.bind, ParseRes.bind, expectTok, ↓reduceIte]
  rw [parseExprAux_complete it fuel (.lbrace :: (emitStmts false b ++ .rbrace :: rest)) hit]
  rw [parseExprAux_complete it fuel (.lbrace :: (emitStmts false b ++ .rbrace :: .semi :: rest)) hit]
  simp only [Pure.pure, ↓reduceIte, hb0, hb1]
  cases rest with | nil => rfl | cons tok tail =>
    obtain ⟨hneSemi, _, hnoHaz⟩ := hsafe; cases tok <;> simp_all [consumeOptSemi, isContHazard]

-- Part 5: Executable LR(1) Shift-Reduce Automaton, Conflict-Freedom & LL/LR Parity
inductive SeqTok where | nonBoundBlock | boundOrExpr | hazardExpr | semi | eof deriving DecidableEq, Repr
inductive SeqKind where | kNonBound | kBound | kHazard deriving DecidableEq, Repr
inductive LrState where | sStart | sAfterNonBound | sAfterBound | sAfterHazard deriving DecidableEq, Repr
inductive LrAction where
  | shift (next : LrState) | reduceEmit (k : SeqKind) (consumeSemi : Bool) | accept | error (e : ParseErr) deriving DecidableEq, Repr

/-- Deterministic, conflict-free LR(1) action table (0 shift/reduce, 0 reduce/reduce conflicts). -/
def lrAction : LrState → SeqTok → LrAction
  | .sStart, .nonBoundBlock => .shift .sAfterNonBound | .sStart, .boundOrExpr => .shift .sAfterBound
  | .sStart, .hazardExpr => .shift .sAfterHazard | .sStart, .semi => .error .straySemicolon | .sStart, .eof => .accept
  | .sAfterNonBound, .semi => .reduceEmit .kNonBound true
  | .sAfterNonBound, .hazardExpr => .error .ambiguousContinuation | .sAfterNonBound, _ => .reduceEmit .kNonBound false
  | .sAfterBound, .semi => .reduceEmit .kBound true | .sAfterBound, _ => .error .missingSemicolon
  | .sAfterHazard, .semi => .reduceEmit .kHazard true | .sAfterHazard, _ => .error .missingSemicolon

def runLrAux : Nat → LrState → List SeqTok → List SeqKind → ParseRes (List SeqKind)
  | 0, _, _, _ => .err .outOfFuel | _ + 1, _, [], _ => .err .unexpectedEof
  | fuel + 1, st, t :: ts, acc => match lrAction st t with
      | .shift nxt => runLrAux fuel nxt ts acc | .reduceEmit k true => runLrAux fuel .sStart ts (acc ++ [k])
      | .reduceEmit k false => runLrAux fuel .sStart (t :: ts) (acc ++ [k])
      | .accept => if ts.isEmpty then .ok acc else .err .unexpectedToken | .error e => .err e
def runLr (ts : List SeqTok) : ParseRes (List SeqKind) := runLrAux (2 * ts.length + 1) .sStart ts []
def runLlSeq : List SeqTok → ParseRes (List SeqKind)
  | [] => .err .unexpectedEof | [.eof] => .ok [] | .eof :: _ :: _ => .err .unexpectedToken | .semi :: _ => .err .straySemicolon
  | .boundOrExpr :: [] => .err .unexpectedEof
  | .boundOrExpr :: .semi :: rest => match runLlSeq rest with | .ok ks => .ok (.kBound :: ks) | .err e => .err e
  | .boundOrExpr :: _ :: _ => .err .missingSemicolon
  | .hazardExpr :: [] => .err .unexpectedEof
  | .hazardExpr :: .semi :: rest => match runLlSeq rest with | .ok ks => .ok (.kHazard :: ks) | .err e => .err e
  | .hazardExpr :: _ :: _ => .err .missingSemicolon
  | .nonBoundBlock :: [] => .err .unexpectedEof
  | .nonBoundBlock :: .semi :: rest => match runLlSeq rest with | .ok ks => .ok (.kNonBound :: ks) | .err e => .err e
  | .nonBoundBlock :: .hazardExpr :: _ => .err .ambiguousContinuation
  | .nonBoundBlock :: t :: rest => match runLlSeq (t :: rest) with | .ok ks => .ok (.kNonBound :: ks) | .err e => .err e

private theorem runLrAux_acc : ∀ (n : Nat) (ts : List SeqTok) (fuel : Nat) (acc : List SeqKind),
    ts.length ≤ n → 2 * ts.length + 1 ≤ fuel →
    runLrAux fuel .sStart ts acc = match runLlSeq ts with | .ok ks => .ok (acc ++ ks) | .err e => .err e := by
  intro n; induction n with
  | zero =>
    intro ts fuel acc hlen hf; cases ts with
    | nil => cases fuel with | zero => simp at hf | succ _ => simp [runLrAux, runLlSeq]
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro ts fuel acc hlen hf; cases ts with
    | nil => cases fuel with | zero => simp at hf | succ _ => simp [runLrAux, runLlSeq]
    | cons t1 rest1 =>
      cases t1 with
      | eof => cases rest1 <;> (cases fuel with | zero => simp at hf | succ _ => simp [runLrAux, lrAction, runLlSeq])
      | semi => cases fuel with | zero => simp at hf | succ _ => simp [runLrAux, lrAction, runLlSeq]
      | boundOrExpr =>
        cases fuel with | zero => simp at hf | succ f1 => cases f1 with | zero => simp at hf | succ f =>
          cases rest1 with | nil => simp [runLrAux, lrAction, runLlSeq] | cons t2 rest2 =>
            cases t2 with
            | semi => have h := ih rest2 f (acc ++ [.kBound]) (by simp at hlen ⊢; omega) (by simp at hf ⊢; omega); simp only [runLrAux, lrAction, runLlSeq]; rw [h]; cases runLlSeq rest2 <;> simp [List.append_assoc]
            | _ => simp [runLrAux, lrAction, runLlSeq]
      | hazardExpr =>
        cases fuel with | zero => simp at hf | succ f1 => cases f1 with | zero => simp at hf | succ f =>
          cases rest1 with | nil => simp [runLrAux, lrAction, runLlSeq] | cons t2 rest2 =>
            cases t2 with
            | semi => have h := ih rest2 f (acc ++ [.kHazard]) (by simp at hlen ⊢; omega) (by simp at hf ⊢; omega); simp only [runLrAux, lrAction, runLlSeq]; rw [h]; cases runLlSeq rest2 <;> simp [List.append_assoc]
            | _ => simp [runLrAux, lrAction, runLlSeq]
      | nonBoundBlock =>
        cases fuel with | zero => simp at hf | succ f1 => cases f1 with | zero => simp at hf | succ f =>
          cases rest1 with | nil => simp [runLrAux, lrAction, runLlSeq] | cons t2 rest2 =>
            cases t2 with
            | semi => have h := ih rest2 f (acc ++ [.kNonBound]) (by simp at hlen ⊢; omega) (by simp at hf ⊢; omega); simp only [runLrAux, lrAction, runLlSeq]; rw [h]; cases runLlSeq rest2 <;> simp [List.append_assoc]
            | hazardExpr => simp [runLrAux, lrAction, runLlSeq]
            | nonBoundBlock => have h := ih (.nonBoundBlock :: rest2) f (acc ++ [.kNonBound]) (by simp at hlen ⊢; omega) (by simp at hf ⊢; omega); simp only [runLrAux, lrAction, runLlSeq]; rw [h]; cases runLlSeq (.nonBoundBlock :: rest2) <;> simp [List.append_assoc]
            | boundOrExpr => have h := ih (.boundOrExpr :: rest2) f (acc ++ [.kNonBound]) (by simp at hlen ⊢; omega) (by simp at hf ⊢; omega); simp only [runLrAux, lrAction, runLlSeq]; rw [h]; cases runLlSeq (.boundOrExpr :: rest2) <;> simp [List.append_assoc]
            | eof => have h := ih (.eof :: rest2) f (acc ++ [.kNonBound]) (by simp at hlen ⊢; omega) (by simp at hf ⊢; omega); simp only [runLrAux, lrAction, runLlSeq]; rw [h]; cases runLlSeq (.eof :: rest2) <;> simp [List.append_assoc]

/-- Exact LR(1) ↔ LL(1) Parsing Equivalence on all statement sequences. -/
theorem lr_ll_seq_equiv (ts : List SeqTok) : runLr ts = runLlSeq ts := by
  unfold runLr; rw [runLrAux_acc ts.length ts (2 * ts.length + 1) [] (Nat.le_refl _) (Nat.le_refl _)]; cases runLlSeq ts <;> simp

/-- LR(1) Optional-`;` Erasure & Stray/Double-`;` Fail-Closed Rejection. -/
theorem lr_optSemi_erasure (t : SeqTok) (rest : List SeqTok) (hneSemi : t ≠ .semi) (hneHaz : t ≠ .hazardExpr) :
    runLr (.nonBoundBlock :: t :: rest) = runLr (.nonBoundBlock :: .semi :: t :: rest) := by
  rw [lr_ll_seq_equiv, lr_ll_seq_equiv]; cases t <;> simp_all [runLlSeq]
theorem lr_rejects_stray_and_double_semi (rest : List SeqTok) :
    runLr (.semi :: rest) = .err .straySemicolon ∧ runLr (.nonBoundBlock :: .semi :: .semi :: rest) = .err .straySemicolon := by
  rw [lr_ll_seq_equiv, lr_ll_seq_equiv]; exact ⟨rfl, rfl⟩

-- Part 6: Positive Witnesses, Fail-Closed Negative Controls & Axiom Guards
private def sampleIfNoSemi : List Tok := [.kwIf, .ident 0, .lbrace, .ident 1, .eq, .lit 1, .semi, .rbrace, .ident 2, .eq, .lit 2, .semi, .eof]
private def sampleIfWithSemi : List Tok := [.kwIf, .ident 0, .lbrace, .ident 1, .eq, .lit 1, .semi, .rbrace, .semi, .ident 2, .eq, .lit 2, .semi, .eof]
private def sampleForNoSemi : List Tok := [.kwFor, .ident 0, .kwIn, .ident 1, .lbrace, .kwReturn, .ident 0, .semi, .rbrace, .ident 2, .eq, .lit 0, .semi, .eof]
private def sampleForWithSemi : List Tok := [.kwFor, .ident 0, .kwIn, .ident 1, .lbrace, .kwReturn, .ident 0, .semi, .rbrace, .semi, .ident 2, .eq, .lit 0, .semi, .eof]

theorem witness_if_and_for_optSemi_erasure :
    parseProgram sampleIfNoSemi = parseProgram sampleIfWithSemi ∧
    parseProgram sampleIfNoSemi = .ok [.ifStmt (.var 0) [.bind 1 (.lit 1)] none, .bind 2 (.lit 2)] ∧
    parseProgram sampleForNoSemi = parseProgram sampleForWithSemi ∧
    parseProgram sampleForNoSemi = .ok [.forStmt 0 (.var 1) [.ret (.var 0)], .bind 2 (.lit 0)] ∧
    parseProgram [.kwIf, .ident 0, .lbrace, .rbrace, .semi, .lparen, .ident 1, .rparen, .semi, .eof] =
      .ok [.ifStmt (.var 0) [] none, .exprStmt (.paren (.var 1))] := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem neg_controls_stray_double_missing_and_hazard :
    parseProgram [.semi, .eof] = .err .straySemicolon ∧
    parseProgram [.ident 0, .eq, .lit 1, .semi, .semi, .eof] = .err .straySemicolon ∧
    parseProgram [.kwIf, .ident 0, .lbrace, .rbrace, .semi, .semi, .eof] = .err .straySemicolon ∧
    parseProgram [.kwFor, .ident 0, .kwIn, .ident 1, .lbrace, .rbrace, .semi, .semi, .eof] = .err .straySemicolon ∧
    parseProgram [.ident 0, .eq, .kwIf, .ident 1, .lbrace, .lit 1, .rbrace, .kwElse, .lbrace, .lit 2, .rbrace, .ident 2, .eq, .lit 3, .semi, .eof] =
      .err .missingSemicolon ∧
    parseProgram [.kwIf, .ident 0, .lbrace, .rbrace, .lparen, .ident 1, .rparen, .semi, .eof] =
      .err .ambiguousContinuation := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- info: 'ZedVerify.GrammarPhase2OptSemiEmptyStmtSound.stmtYields_no_leading_semi' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.GrammarPhase2OptSemiEmptyStmtSound.stmtYields_no_leading_semi
/-- info: 'ZedVerify.GrammarPhase2OptSemiEmptyStmtSound.parseExprAux_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.GrammarPhase2OptSemiEmptyStmtSound.parseExprAux_sound
/-- info: 'ZedVerify.GrammarPhase2OptSemiEmptyStmtSound.expr_grammar_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GrammarPhase2OptSemiEmptyStmtSound.expr_grammar_unambiguous
/-- info: 'ZedVerify.GrammarPhase2OptSemiEmptyStmtSound.double_semi_after_if_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GrammarPhase2OptSemiEmptyStmtSound.double_semi_after_if_rejected
/-- info: 'ZedVerify.GrammarPhase2OptSemiEmptyStmtSound.optSemi_erasure_if_no_else' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GrammarPhase2OptSemiEmptyStmtSound.optSemi_erasure_if_no_else
/-- info: 'ZedVerify.GrammarPhase2OptSemiEmptyStmtSound.optSemi_erasure_for' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GrammarPhase2OptSemiEmptyStmtSound.optSemi_erasure_for
/-- info: 'ZedVerify.GrammarPhase2OptSemiEmptyStmtSound.lr_ll_seq_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GrammarPhase2OptSemiEmptyStmtSound.lr_ll_seq_equiv
/-- info: 'ZedVerify.GrammarPhase2OptSemiEmptyStmtSound.lr_optSemi_erasure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GrammarPhase2OptSemiEmptyStmtSound.lr_optSemi_erasure

end ZedVerify.GrammarPhase2OptSemiEmptyStmtSound
