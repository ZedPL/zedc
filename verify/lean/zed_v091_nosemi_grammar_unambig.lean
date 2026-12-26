/-!
# Zed v0.9.1 No-Semicolon Statement Terminator Grammar — Unambiguity & Determinism

Task: `w97_lean_04_v091_nosemi_unambig` — Standalone Lean 4 (`Init` only; 0 `sorry`/`admit`/`axiom`).
Verify: `lean --trust=0 -DwarningAsError=true verify/lean/zed_v091_nosemi_grammar_unambig.lean`

Proves soundness, completeness, global CFG unambiguity & prefix-freeness, cross-fuel
determinism, and the exact `v0.9.1` terminator laws: non-bound `if`/`for` strictly without `;`
(trailing/stray `;` → `.straySemi`); bound expressions (`x = e;`), `return e;`, and non-tail
expressions strictly requiring `;` (`.missingSemi` otherwise).
-/

namespace ZedVerify.V091NosemiGrammarUnambig

/-! ## 1. Tokens, Grammar AST, Canonical Yield & Depth -/

inductive Tok where
  | ident (id : Nat) | lit (n : Nat)
  | kwIf | kwElse | kwFor | kwIn | kwReturn | lbrace | rbrace | eq | semi
  deriving DecidableEq

inductive SimpleExpr where | var (id : Nat) | num (n : Nat) deriving DecidableEq

mutual
  inductive Expr where
    | simple (s : SimpleExpr)
    | ifExpr (cond : Expr) (thenB : BlockBody) (elseB : BlockBody)
    | forExpr (var : Nat) (iter : Expr) (body : BlockBody)
    deriving DecidableEq
  inductive ElseTail where
    | none | elseBlk (b : BlockBody) | elseIf (cond : Expr) (thenB : BlockBody) (rest : ElseTail)
    deriving DecidableEq
  inductive Stmt where
    | ifStmt (cond : Expr) (thenB : BlockBody) (tail : ElseTail)
    | forStmt (var : Nat) (iter : Expr) (body : BlockBody)
    | bind (lhs : Nat) (rhs : Expr) | ret (e : Expr) | exprStmt (s : SimpleExpr)
    deriving DecidableEq
  inductive BlockBody where
    | empty | tail (s : SimpleExpr) | cons (st : Stmt) (rest : BlockBody)
    deriving DecidableEq
end

def yieldSimple : SimpleExpr → List Tok | .var id => [.ident id] | .num n => [.lit n]

mutual
  def yieldExpr : Expr → List Tok
    | .simple s => yieldSimple s
    | .ifExpr c t e => [.kwIf] ++ yieldExpr c ++ ([.lbrace] ++ yieldBody t ++ [.rbrace])
        ++ [.kwElse] ++ ([.lbrace] ++ yieldBody e ++ [.rbrace])
    | .forExpr v it b => [.kwFor, .ident v, .kwIn] ++ yieldExpr it ++ ([.lbrace] ++ yieldBody b ++ [.rbrace])
  def yieldElseTail : ElseTail → List Tok
    | .none => []
    | .elseBlk b => [.kwElse] ++ ([.lbrace] ++ yieldBody b ++ [.rbrace])
    | .elseIf c t r => [.kwElse, .kwIf] ++ yieldExpr c ++ ([.lbrace] ++ yieldBody t ++ [.rbrace]) ++ yieldElseTail r
  def yieldStmt : Stmt → List Tok
    | .ifStmt c t tail => [.kwIf] ++ yieldExpr c ++ ([.lbrace] ++ yieldBody t ++ [.rbrace]) ++ yieldElseTail tail
    | .forStmt v it b => [.kwFor, .ident v, .kwIn] ++ yieldExpr it ++ ([.lbrace] ++ yieldBody b ++ [.rbrace])
    | .bind x rhs => [.ident x, .eq] ++ yieldExpr rhs ++ [.semi]
    | .ret e => [.kwReturn] ++ yieldExpr e ++ [.semi]
    | .exprStmt s => yieldSimple s ++ [.semi]
  def yieldBody : BlockBody → List Tok
    | .empty => [] | .tail s => yieldSimple s | .cons st rest => yieldStmt st ++ yieldBody rest
end

def yieldBlock (b : BlockBody) : List Tok := [.lbrace] ++ yieldBody b ++ [.rbrace]

mutual
  def depthExpr : Expr → Nat
    | .simple _ => 0
    | .ifExpr c t e => max (depthExpr c) (max (depthBody t + 1) (depthBody e + 1)) + 1
    | .forExpr _ it b => max (depthExpr it) (depthBody b + 1) + 1
  def depthElseTail : ElseTail → Nat
    | .none => 0 | .elseBlk b => depthBody b + 2
    | .elseIf c t r => max (depthExpr c) (max (depthBody t + 1) (depthElseTail r)) + 1
  def depthStmt : Stmt → Nat
    | .ifStmt c t tail => max (depthExpr c) (max (depthBody t + 1) (depthElseTail tail)) + 1
    | .forStmt _ it b => max (depthExpr it) (depthBody b + 1) + 1
    | .bind _ rhs => depthExpr rhs + 1 | .ret e => depthExpr e + 1 | .exprStmt _ => 0
  def depthBody : BlockBody → Nat
    | .empty => 0 | .tail _ => 0 | .cons st rest => max (depthStmt st) (depthBody rest) + 1
end

/-! ## 2. Deterministic Recursive-Descent Parser -/

inductive ParseErr where
  | outOfFuel | unexpectedEof | straySemi | missingSemi | expectedToken
  deriving DecidableEq

inductive ParseRes (α : Type) where
  | ok (val : α) (rest : List Tok) | err (e : ParseErr)
  deriving DecidableEq

def ParseRes.bind {α β : Type} (r : ParseRes α) (k : α → List Tok → ParseRes β) : ParseRes β :=
  match r with | .ok v rest => k v rest | .err e => .err e

theorem ParseRes.bind_ok {α β : Type} {r : ParseRes α} {k : α → List Tok → ParseRes β}
    {v : β} {rest : List Tok} (h : r.bind k = .ok v rest) :
    ∃ a r1, r = .ok a r1 ∧ k a r1 = .ok v rest := by
  cases r with | ok a r1 => exact ⟨a, r1, rfl, h⟩ | err _ => cases h

def expectTok (t : Tok) (e : ParseErr) : List Tok → ParseRes Unit
  | k :: r => if k = t then .ok () r else .err e
  | [] => .err e

theorem expectTok_ok {t : Tok} {e : ParseErr} {ts r : List Tok} {u : Unit}
    (h : expectTok t e ts = .ok u r) : ts = t :: r := by
  cases ts with | nil => cases h | cons k _ => simp only [expectTok] at h; split at h <;> cases h; simp [*]

def expectIdent : List Tok → ParseRes Nat
  | .ident v :: r => .ok v r
  | _ => .err .expectedToken

theorem expectIdent_ok {ts r : List Tok} {v : Nat} (h : expectIdent ts = .ok v r) : ts = .ident v :: r := by
  cases ts with | nil => cases h | cons k _ => cases k <;> cases h; rfl

mutual
  def parseExpr : Nat → List Tok → ParseRes Expr
    | 0, _ => .err .outOfFuel
    | _ + 1, [] => .err .unexpectedEof
    | f + 1, tok :: r => match tok with
      | .ident x => .ok (.simple (.var x)) r
      | .lit n => .ok (.simple (.num n)) r
      | .kwIf => (parseExpr f r).bind fun c r1 => (parseBlock f r1).bind fun t r2 =>
          (expectTok .kwElse .expectedToken r2).bind fun _ r3 =>
          (parseBlock f r3).bind fun e r4 => .ok (.ifExpr c t e) r4
      | .kwFor => (expectIdent r).bind fun v r0 => (expectTok .kwIn .expectedToken r0).bind fun _ r1 =>
          (parseExpr f r1).bind fun it r2 => (parseBlock f r2).bind fun b r3 => .ok (.forExpr v it b) r3
      | _ => .err .expectedToken
  def parseElseTail : Nat → List Tok → ParseRes ElseTail
    | 0, _ => .err .outOfFuel
    | _ + 1, [] => .ok .none []
    | f + 1, tok :: r => match tok with
      | .kwElse => match r with
          | .kwIf :: r0 => (parseExpr f r0).bind fun c r1 => (parseBlock f r1).bind fun t r2 =>
              (parseElseTail f r2).bind fun rest r3 => .ok (.elseIf c t rest) r3
          | _ => (parseBlock f r).bind fun b r1 => .ok (.elseBlk b) r1
      | _ => .ok .none (tok :: r)
  def parseStmt : Nat → List Tok → ParseRes Stmt
    | 0, _ => .err .outOfFuel
    | _ + 1, [] => .err .unexpectedEof
    | f + 1, tok :: r => match tok with
      | .semi => .err .straySemi
      | .kwIf => (parseExpr f r).bind fun c r1 => (parseBlock f r1).bind fun t r2 =>
          (parseElseTail f r2).bind fun tail r3 => .ok (.ifStmt c t tail) r3
      | .kwFor => (expectIdent r).bind fun v r0 => (expectTok .kwIn .expectedToken r0).bind fun _ r1 =>
          (parseExpr f r1).bind fun it r2 => (parseBlock f r2).bind fun b r3 => .ok (.forStmt v it b) r3
      | .ident x => match r with
          | .eq :: r0 => (parseExpr f r0).bind fun rhs r1 =>
              (expectTok .semi .missingSemi r1).bind fun _ r2 => .ok (.bind x rhs) r2
          | .semi :: r0 => .ok (.exprStmt (.var x)) r0
          | _ => .err .missingSemi
      | .kwReturn => (parseExpr f r).bind fun e r1 =>
          (expectTok .semi .missingSemi r1).bind fun _ r2 => .ok (.ret e) r2
      | .lit n => (expectTok .semi .missingSemi r).bind fun _ r0 => .ok (.exprStmt (.num n)) r0
      | _ => .err .expectedToken
  def parseBody : Nat → List Tok → ParseRes BlockBody
    | 0, _ => .err .outOfFuel
    | _ + 1, [] => .err .unexpectedEof
    | f + 1, tok :: r => match tok, r with
      | .rbrace, _ => .ok .empty (.rbrace :: r)
      | .semi, _ => .err .straySemi
      | .ident x, .rbrace :: r0 => .ok (.tail (.var x)) (.rbrace :: r0)
      | .lit n, .rbrace :: r0 => .ok (.tail (.num n)) (.rbrace :: r0)
      | _, _ => (parseStmt f (tok :: r)).bind fun st r1 =>
          (parseBody f r1).bind fun rest r2 => .ok (.cons st rest) r2
  def parseBlock : Nat → List Tok → ParseRes BlockBody
    | 0, _ => .err .outOfFuel
    | f + 1, ts => (expectTok .lbrace .expectedToken ts).bind fun _ r =>
        (parseBody f r).bind fun b r1 =>
        (expectTok .rbrace .expectedToken r1).bind fun _ r2 => .ok b r2
end

/-! ## 3. Soundness, Completeness, Unambiguity & Determinism -/

theorem parse_sound (f : Nat) :
    (∀ ts e rest, parseExpr f ts = .ok e rest → ts = yieldExpr e ++ rest) ∧
    (∀ ts t rest, parseElseTail f ts = .ok t rest → ts = yieldElseTail t ++ rest) ∧
    (∀ ts st rest, parseStmt f ts = .ok st rest → ts = yieldStmt st ++ rest) ∧
    (∀ ts b rest, parseBody f ts = .ok b rest → ts = yieldBody b ++ rest) ∧
    (∀ ts b rest, parseBlock f ts = .ok b rest → ts = yieldBlock b ++ rest) := by
  induction f with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro ts _ rest h <;> cases h
  | succ f ih =>
    obtain ⟨ihE, ihT, ihS, ihB, ihBlk⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ts e rest h
      cases ts with | nil => cases h | cons tok r =>
        cases tok <;> simp only [parseExpr] at h
        case ident => cases h; rfl
        case lit => cases h; rfl
        case kwIf =>
          rcases ParseRes.bind_ok h with ⟨c, r1, hc, h1⟩; rcases ParseRes.bind_ok h1 with ⟨t, r2, ht, h2⟩
          rcases ParseRes.bind_ok h2 with ⟨_, r3, hel, h3⟩; rcases ParseRes.bind_ok h3 with ⟨eb, r4, he, h4⟩
          cases h4; rw [ihE _ _ _ hc, ihBlk _ _ _ ht, expectTok_ok hel, ihBlk _ _ _ he]
          simp [yieldExpr, yieldBlock, List.append_assoc]
        case kwFor =>
          rcases ParseRes.bind_ok h with ⟨v, r0, hv, h0⟩; rcases ParseRes.bind_ok h0 with ⟨_, r1, hin, h1⟩
          rcases ParseRes.bind_ok h1 with ⟨it, r2, hit, h2⟩; rcases ParseRes.bind_ok h2 with ⟨b, r3, hb, h3⟩
          cases h3; rw [expectIdent_ok hv, expectTok_ok hin, ihE _ _ _ hit, ihBlk _ _ _ hb]
          simp [yieldExpr, yieldBlock, List.append_assoc]
        all_goals cases h
    · intro ts t rest h
      cases ts with | nil => cases h; rfl | cons tok r =>
        cases tok <;> simp only [parseElseTail] at h
        case kwElse =>
          cases r with
          | nil => rcases ParseRes.bind_ok h with ⟨b, r1, hb, h1⟩; cases h1; rw [ihBlk _ _ _ hb]; simp [yieldElseTail, yieldBlock]
          | cons k r0 =>
            cases k
            case kwIf =>
              rcases ParseRes.bind_ok h with ⟨c, r1, hc, h1⟩; rcases ParseRes.bind_ok h1 with ⟨tb, r2, ht, h2⟩
              rcases ParseRes.bind_ok h2 with ⟨rt, r3, hrt, h3⟩; cases h3
              rw [ihE _ _ _ hc, ihBlk _ _ _ ht, ihT _ _ _ hrt]; simp [yieldElseTail, yieldBlock, List.append_assoc]
            all_goals (rcases ParseRes.bind_ok h with ⟨b, r1, hb, h1⟩; cases h1; rw [ihBlk _ _ _ hb]; simp [yieldElseTail, yieldBlock])
        all_goals (cases h; rfl)
    · intro ts st rest h
      cases ts with | nil => cases h | cons tok r =>
        cases tok <;> simp only [parseStmt] at h
        case ident =>
          cases r with | nil => cases h | cons k r0 =>
            cases k
            case eq =>
              rcases ParseRes.bind_ok h with ⟨rhs, r1, hrhs, h1⟩; rcases ParseRes.bind_ok h1 with ⟨_, r2, hs, h2⟩
              cases h2; rw [ihE _ _ _ hrhs, expectTok_ok hs]; simp [yieldStmt, List.append_assoc]
            case semi => cases h; rfl
            all_goals cases h
        case lit => rcases ParseRes.bind_ok h with ⟨_, r0, hs, h0⟩; cases h0; rw [expectTok_ok hs]; rfl
        case kwIf =>
          rcases ParseRes.bind_ok h with ⟨c, r1, hc, h1⟩; rcases ParseRes.bind_ok h1 with ⟨tb, r2, ht, h2⟩
          rcases ParseRes.bind_ok h2 with ⟨tl, r3, htl, h3⟩; cases h3
          rw [ihE _ _ _ hc, ihBlk _ _ _ ht, ihT _ _ _ htl]; simp [yieldStmt, yieldBlock, List.append_assoc]
        case kwFor =>
          rcases ParseRes.bind_ok h with ⟨v, r0, hv, h0⟩; rcases ParseRes.bind_ok h0 with ⟨_, r1, hin, h1⟩
          rcases ParseRes.bind_ok h1 with ⟨it, r2, hit, h2⟩; rcases ParseRes.bind_ok h2 with ⟨b, r3, hb, h3⟩
          cases h3; rw [expectIdent_ok hv, expectTok_ok hin, ihE _ _ _ hit, ihBlk _ _ _ hb]
          simp [yieldStmt, yieldBlock, List.append_assoc]
        case kwReturn =>
          rcases ParseRes.bind_ok h with ⟨e, r1, he, h1⟩; rcases ParseRes.bind_ok h1 with ⟨_, r2, hs, h2⟩
          cases h2; rw [ihE _ _ _ he, expectTok_ok hs]; simp [yieldStmt, List.append_assoc]
        all_goals cases h
    · intro ts b rest h
      have hcons : ∀ ts', ((parseStmt f ts').bind fun st r1 =>
          (parseBody f r1).bind fun bd r2 => .ok (.cons st bd) r2) = .ok b rest → ts' = yieldBody b ++ rest := by
        intro ts' hc; rcases ParseRes.bind_ok hc with ⟨st, r1, hst, h1⟩
        rcases ParseRes.bind_ok h1 with ⟨bd, r2, hbd, h2⟩; cases h2
        rw [ihS _ _ _ hst, ihB _ _ _ hbd]; simp [yieldBody, List.append_assoc]
      cases ts with | nil => cases h | cons tok r =>
        cases tok <;> simp only [parseBody] at h
        case rbrace => cases h; rfl
        case semi => cases h
        case ident => cases r with | nil => exact hcons _ h | cons k _ => cases k <;> first | (cases h; rfl) | exact hcons _ h
        case lit => cases r with | nil => exact hcons _ h | cons k _ => cases k <;> first | (cases h; rfl) | exact hcons _ h
        all_goals exact hcons _ h
    · intro ts b rest h
      simp only [parseBlock] at h
      rcases ParseRes.bind_ok h with ⟨_, r, hlb, h0⟩; rcases ParseRes.bind_ok h0 with ⟨bd, r1, hbd, h1⟩
      rcases ParseRes.bind_ok h1 with ⟨_, r2, hrb, h2⟩; cases h2
      rw [expectTok_ok hlb, ihB _ _ _ hbd, expectTok_ok hrb]; simp [yieldBlock, List.append_assoc]

theorem parseBlock_sound {f : Nat} {ts : List Tok} {b : BlockBody} {rest : List Tok}
    (h : parseBlock f ts = .ok b rest) : ts = yieldBlock b ++ rest := (parse_sound f).2.2.2.2 ts b rest h

private theorem body_head_ne_else (b : BlockBody) (rest : List Tok) :
    (yieldBody b ++ .rbrace :: rest).head? ≠ some .kwElse := by
  cases b with
  | empty => simp [yieldBody]
  | tail s => cases s <;> simp [yieldBody, yieldSimple]
  | cons st _ => cases st with
    | ifStmt _ _ _ | forStmt _ _ _ | bind _ _ | ret _ => simp [yieldBody, yieldStmt]
    | exprStmt s => cases s <;> simp [yieldBody, yieldStmt, yieldSimple]

theorem parse_complete (f : Nat) :
    (∀ e rest, depthExpr e < f → parseExpr f (yieldExpr e ++ rest) = .ok e rest) ∧
    (∀ t rest, depthElseTail t < f → rest.head? ≠ some .kwElse → parseElseTail f (yieldElseTail t ++ rest) = .ok t rest) ∧
    (∀ st rest, depthStmt st < f → rest.head? ≠ some .kwElse → parseStmt f (yieldStmt st ++ rest) = .ok st rest) ∧
    (∀ b rest, depthBody b < f → parseBody f (yieldBody b ++ .rbrace :: rest) = .ok b (.rbrace :: rest)) ∧
    (∀ b rest, depthBody b + 1 < f → parseBlock f (yieldBlock b ++ rest) = .ok b rest) := by
  induction f with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro _ _ h <;> omega
  | succ f ih =>
    obtain ⟨ihE, ihT, ihS, ihB, ihBlk⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro e rest hf; cases e with
      | simple s => cases s <;> rfl
      | ifExpr c t eb =>
        simp only [depthExpr] at hf
        have hc := ihE c (yieldBlock t ++ .kwElse :: yieldBlock eb ++ rest) (by omega)
        have ht := ihBlk t (.kwElse :: yieldBlock eb ++ rest) (by omega); have he := ihBlk eb rest (by omega)
        simp only [yieldExpr, yieldBlock, List.append_assoc, List.cons_append, List.nil_append] at hc ht he ⊢
        simp only [parseExpr, hc, ParseRes.bind, ht, expectTok, ↓reduceIte, he]
      | forExpr v it b =>
        simp only [depthExpr] at hf
        have hit := ihE it (yieldBlock b ++ rest) (by omega); have hb := ihBlk b rest (by omega)
        simp only [yieldExpr, yieldBlock, List.append_assoc, List.cons_append, List.nil_append] at hit hb ⊢
        simp only [parseExpr, expectIdent, expectTok, ↓reduceIte, hit, ParseRes.bind, hb]
    · intro t rest hf hne; cases t with
      | none => cases rest with | nil => rfl | cons tok _ => cases tok <;> first | exact absurd rfl hne | rfl
      | elseBlk b =>
        simp only [depthElseTail] at hf; have hb := ihBlk b rest (by omega)
        simp only [yieldElseTail, yieldBlock, List.append_assoc, List.cons_append, List.nil_append] at hb ⊢
        simp only [parseElseTail, hb, ParseRes.bind]
      | elseIf c tb rt =>
        simp only [depthElseTail] at hf
        have hc := ihE c (yieldBlock tb ++ yieldElseTail rt ++ rest) (by omega)
        have ht := ihBlk tb (yieldElseTail rt ++ rest) (by omega); have hr := ihT rt rest (by omega) hne
        simp only [yieldElseTail, yieldBlock, List.append_assoc, List.cons_append, List.nil_append] at hc ht hr ⊢
        simp only [parseElseTail, hc, ParseRes.bind, ht, hr]
    · intro st rest hf hne; cases st with
      | ifStmt c tb tl =>
        simp only [depthStmt] at hf
        have hc := ihE c (yieldBlock tb ++ yieldElseTail tl ++ rest) (by omega)
        have ht := ihBlk tb (yieldElseTail tl ++ rest) (by omega); have htl := ihT tl rest (by omega) hne
        simp only [yieldStmt, yieldBlock, List.append_assoc, List.cons_append, List.nil_append] at hc ht htl ⊢
        simp only [parseStmt, hc, ParseRes.bind, ht, htl]
      | forStmt v it b =>
        simp only [depthStmt] at hf
        have hit := ihE it (yieldBlock b ++ rest) (by omega); have hb := ihBlk b rest (by omega)
        simp only [yieldStmt, yieldBlock, List.append_assoc, List.cons_append, List.nil_append] at hit hb ⊢
        simp only [parseStmt, expectIdent, expectTok, ↓reduceIte, hit, ParseRes.bind, hb]
      | bind x rhs =>
        simp only [depthStmt] at hf; have hr := ihE rhs (.semi :: rest) (by omega)
        simp only [yieldStmt, List.append_assoc, List.cons_append, List.nil_append] at hr ⊢
        simp only [parseStmt, hr, ParseRes.bind, expectTok, ↓reduceIte]
      | ret e =>
        simp only [depthStmt] at hf; have he := ihE e (.semi :: rest) (by omega)
        simp only [yieldStmt, List.append_assoc, List.cons_append, List.nil_append] at he ⊢
        simp only [parseStmt, he, ParseRes.bind, expectTok, ↓reduceIte]
      | exprStmt s => cases s <;> rfl
    · intro b rest hf; cases b with
      | empty => rfl
      | tail s => cases s <;> rfl
      | cons st bd =>
        simp only [depthBody] at hf
        have hst := ihS st (yieldBody bd ++ .rbrace :: rest) (by omega) (body_head_ne_else bd rest)
        have hbd := ihB bd rest (by omega)
        cases st with
        | ifStmt _ _ _ | forStmt _ _ _ | bind _ _ | ret _ =>
          simp only [yieldBody, yieldStmt, List.append_assoc, List.cons_append, List.nil_append] at hst hbd ⊢
          simp only [parseBody, hst, ParseRes.bind, hbd]
        | exprStmt s => cases s <;> (
          simp only [yieldBody, yieldStmt, yieldSimple, List.cons_append, List.nil_append] at hst hbd ⊢
          simp only [parseBody, hst, ParseRes.bind, hbd])
    · intro b rest hf
      have hb := ihB b rest (by omega)
      simp only [yieldBlock, List.append_assoc, List.cons_append, List.nil_append] at hb ⊢
      simp only [parseBlock, expectTok, ↓reduceIte, hb, ParseRes.bind]

theorem parseBlock_complete {f : Nat} {b : BlockBody} {rest : List Tok}
    (hf : depthBody b + 1 < f) : parseBlock f (yieldBlock b ++ rest) = .ok b rest :=
  (parse_complete f).2.2.2.2 b rest hf

/-- Global CFG unambiguity & prefix-freeness for the v0.9.1 statement terminator grammar. -/
theorem v091_grammar_unambiguous {b₁ b₂ : BlockBody} {r₁ r₂ : List Tok}
    (h : yieldBlock b₁ ++ r₁ = yieldBlock b₂ ++ r₂) : b₁ = b₂ ∧ r₁ = r₂ := by
  let f := max (depthBody b₁) (depthBody b₂) + 2
  have h1 : parseBlock f (yieldBlock b₁ ++ r₁) = .ok b₁ r₁ := parseBlock_complete (by omega)
  have h2 : parseBlock f (yieldBlock b₂ ++ r₂) = .ok b₂ r₂ := parseBlock_complete (by omega)
  rw [h] at h1; rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩

/-- Every valid block token stream has a unique AST derivation. -/
theorem v091_block_unique_parse {b₁ b₂ : BlockBody} (h : yieldBlock b₁ = yieldBlock b₂) : b₁ = b₂ :=
  (v091_grammar_unambiguous (r₁ := []) (r₂ := []) (by simpa using h)).1

/-- Parser determinism across arbitrary fuel bounds. -/
theorem parseBlock_deterministic_across_fuels {f₁ f₂ : Nat} {ts : List Tok}
    {b₁ b₂ : BlockBody} {r₁ r₂ : List Tok}
    (h₁ : parseBlock f₁ ts = .ok b₁ r₁) (h₂ : parseBlock f₂ ts = .ok b₂ r₂) : b₁ = b₂ ∧ r₁ = r₂ := by
  have hs₁ := parseBlock_sound h₁; have hs₂ := parseBlock_sound h₂
  rw [hs₁] at hs₂; exact v091_grammar_unambiguous hs₂

/-! ## 4. Exact v0.9.1 Statement Terminator Enforcement Laws -/

/-- Stray `;` at block start or mid-block is strictly rejected with `.straySemi`. -/
theorem stray_semi_at_body_start_rejected (f : Nat) (rest : List Tok) :
    parseBody (f + 1) (.semi :: rest) = .err .straySemi := rfl

/-- Non-bound `if` followed by trailing `;` is strictly rejected with `.straySemi`. -/
theorem nonbound_if_trailing_semi_rejected (c : Expr) (t : BlockBody) (tail : ElseTail)
    (rest : List Tok) (f : Nat) (hf : depthStmt (.ifStmt c t tail) < f) :
    parseBody (f + 1) (yieldStmt (.ifStmt c t tail) ++ .semi :: rest) = .err .straySemi := by
  have hst := (parse_complete f).2.2.1 (.ifStmt c t tail) (.semi :: rest) hf (by simp)
  cases f with | zero => omega | succ _ =>
    simp only [yieldStmt, List.append_assoc, List.cons_append, List.nil_append] at hst ⊢
    simp only [parseBody, hst, ParseRes.bind]

/-- Non-bound `for` followed by trailing `;` is strictly rejected with `.straySemi`. -/
theorem nonbound_for_trailing_semi_rejected (v : Nat) (it : Expr) (b : BlockBody)
    (rest : List Tok) (f : Nat) (hf : depthStmt (.forStmt v it b) < f) :
    parseBody (f + 1) (yieldStmt (.forStmt v it b) ++ .semi :: rest) = .err .straySemi := by
  have hst := (parse_complete f).2.2.1 (.forStmt v it b) (.semi :: rest) hf (by simp)
  cases f with | zero => omega | succ _ =>
    simp only [yieldStmt, List.append_assoc, List.cons_append, List.nil_append] at hst ⊢
    simp only [parseBody, hst, ParseRes.bind]

/-- Bound expression `x = e` without trailing `;` is strictly rejected with `.missingSemi`. -/
theorem bound_expr_missing_semi_rejected (x : Nat) (rhs : Expr) (rest : List Tok)
    (hne : rest.head? ≠ some .semi) (f : Nat) (hf : depthExpr rhs < f) :
    parseBody (f + 2) (.ident x :: .eq :: yieldExpr rhs ++ rest) = .err .missingSemi := by
  have he := (parse_complete f).1 rhs rest hf
  simp only [List.cons_append] at he ⊢; simp only [parseBody, parseStmt, he, ParseRes.bind]
  cases rest with | nil => rfl | cons tok _ => cases tok <;> first | exact absurd rfl hne | rfl

/-- `return e` without trailing `;` is strictly rejected with `.missingSemi`. -/
theorem return_missing_semi_rejected (e : Expr) (rest : List Tok)
    (hne : rest.head? ≠ some .semi) (f : Nat) (hf : depthExpr e < f) :
    parseBody (f + 2) (.kwReturn :: yieldExpr e ++ rest) = .err .missingSemi := by
  have he := (parse_complete f).1 e rest hf
  simp only [List.cons_append] at he ⊢; simp only [parseBody, parseStmt, he, ParseRes.bind]
  cases rest with | nil => rfl | cons tok _ => cases tok <;> first | exact absurd rfl hne | rfl

/-- Bound `x = if c { t } else { e };` and `x = for v in it { b };` with `;` are accepted. -/
theorem bound_if_with_semi_accepted (x : Nat) (c : Expr) (t e : BlockBody) (f : Nat)
    (hf : depthBody (.cons (.bind x (.ifExpr c t e)) .empty) + 1 < f) :
    parseBlock f (yieldBlock (.cons (.bind x (.ifExpr c t e)) .empty)) =
      .ok (.cons (.bind x (.ifExpr c t e)) .empty) [] := by
  simpa using parseBlock_complete (f := f) (b := .cons (.bind x (.ifExpr c t e)) .empty) (rest := []) hf

theorem bound_for_with_semi_accepted (x v : Nat) (it : Expr) (b : BlockBody) (f : Nat)
    (hf : depthBody (.cons (.bind x (.forExpr v it b)) .empty) + 1 < f) :
    parseBlock f (yieldBlock (.cons (.bind x (.forExpr v it b)) .empty)) =
      .ok (.cons (.bind x (.forExpr v it b)) .empty) [] := by
  simpa using parseBlock_complete (f := f) (b := .cons (.bind x (.forExpr v it b)) .empty) (rest := []) hf

/-- Non-tail simple variable statement without `;` (and not tail before `}` or `=`) is rejected. -/
theorem nontail_var_missing_semi_rejected (x : Nat) (tok : Tok) (rest : List Tok)
    (hne1 : tok ≠ .semi) (hne2 : tok ≠ .rbrace) (hne3 : tok ≠ .eq) (f : Nat) :
    parseBody (f + 2) (.ident x :: tok :: rest) = .err .missingSemi := by
  cases tok <;> first | exact absurd rfl hne1 | exact absurd rfl hne2 | exact absurd rfl hne3 | rfl

/-! ## 5. Zero-Trust Axiom Audit -/

/-- info: 'ZedVerify.V091NosemiGrammarUnambig.parseBlock_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms parseBlock_sound
/-- info: 'ZedVerify.V091NosemiGrammarUnambig.parseBlock_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parseBlock_complete
/-- info: 'ZedVerify.V091NosemiGrammarUnambig.v091_grammar_unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms v091_grammar_unambiguous
/-- info: 'ZedVerify.V091NosemiGrammarUnambig.parseBlock_deterministic_across_fuels' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parseBlock_deterministic_across_fuels
/-- info: 'ZedVerify.V091NosemiGrammarUnambig.nonbound_if_trailing_semi_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nonbound_if_trailing_semi_rejected
/-- info: 'ZedVerify.V091NosemiGrammarUnambig.nonbound_for_trailing_semi_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nonbound_for_trailing_semi_rejected
/-- info: 'ZedVerify.V091NosemiGrammarUnambig.bound_expr_missing_semi_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bound_expr_missing_semi_rejected

end ZedVerify.V091NosemiGrammarUnambig
