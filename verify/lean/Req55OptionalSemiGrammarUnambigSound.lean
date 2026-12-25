/-
  Zero-Trust Lean 4.36.0 Formal Soundness & Unambiguity Proofs (Req #55):
  Optional-Semicolon Grammar for Statement-Form `if` / `for`, Mandatory-Semicolon
  Separation for Expression-Form Bindings, and Fail-Closed Empty `;` Rejection
  Repository: ZedPL/zedc | Module: verify/lean/Req55OptionalSemiGrammarUnambigSound.lean
  Self-contained (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`).
-/

namespace Req55OptionalSemiGrammarUnambigSound

/-! ## 1. Token Alphabet, Expressions, Stratified CST, and Canonical AST -/

inductive Tok where
  | kwIf | kwElse | kwFor | kwIn | ident (n : Nat) | lit (v : Nat) | eq | semi | lbrace | rbrace
  deriving DecidableEq, Repr

inductive Atom where | var (n : Nat) | lit (v : Nat) deriving DecidableEq, Repr

inductive Expr where
  | var (n : Nat) | lit (v : Nat)
  | ifExpr (cond : Atom) (thenE elseE : Expr) | forExpr (binder : Nat) (dom : Atom) (bodyE : Expr)
  deriving DecidableEq, Repr

mutual
  inductive CstStmt where
    | ifStmt (cond : Atom) (thenB : CstStmts) (hasSemi : Bool)
    | forStmt (binder : Nat) (dom : Atom) (body : CstStmts) (hasSemi : Bool)
    | bindStmt (lhs : Nat) (rhs : Expr) | exprStmt (e : Atom)
    deriving DecidableEq, Repr
  inductive CstStmts where | nil | cons (hd : CstStmt) (tl : CstStmts) deriving DecidableEq, Repr
end

mutual
  inductive CanonStmt where
    | ifStmt (cond : Atom) (thenB : CanonStmts) | forStmt (binder : Nat) (dom : Atom) (body : CanonStmts)
    | bindStmt (lhs : Nat) (rhs : Expr) | exprStmt (e : Atom)
    deriving DecidableEq, Repr
  inductive CanonStmts where | nil | cons (hd : CanonStmt) (tl : CanonStmts) deriving DecidableEq, Repr
end

/-! ## 2. Token Yield, Optional-Semicolon Erasure, and Fuel Measures -/

def yieldAtom : Atom → List Tok | .var n => [.ident n] | .lit v => [.lit v]
def yieldExpr : Expr → List Tok
  | .var n => [.ident n] | .lit v => [.lit v]
  | .ifExpr c t e => [.kwIf] ++ yieldAtom c ++ [.lbrace] ++ yieldExpr t ++ [.rbrace, .kwElse, .lbrace] ++ yieldExpr e ++ [.rbrace]
  | .forExpr x d b => [.kwFor, .ident x, .kwIn] ++ yieldAtom d ++ [.lbrace] ++ yieldExpr b ++ [.rbrace]
def optSemiTok : Bool → List Tok | true => [.semi] | false => []
def CstStmt.hasOptSemi : CstStmt → Bool
  | .ifStmt _ _ s | .forStmt _ _ _ s => s | .bindStmt _ _ | .exprStmt _ => true

mutual
  def yieldStmt : CstStmt → List Tok
    | .ifStmt c tb s => [.kwIf] ++ yieldAtom c ++ [.lbrace] ++ yieldStmts tb ++ [.rbrace] ++ optSemiTok s
    | .forStmt x d b s => [.kwFor, .ident x, .kwIn] ++ yieldAtom d ++ [.lbrace] ++ yieldStmts b ++ [.rbrace] ++ optSemiTok s
    | .bindStmt x rhs => [.ident x, .eq] ++ yieldExpr rhs ++ [.semi]
    | .exprStmt a => yieldAtom a ++ [.semi]
  def yieldStmts : CstStmts → List Tok | .nil => [] | .cons hd tl => yieldStmt hd ++ yieldStmts tl
end

def yieldBlock (ss : CstStmts) : List Tok := [.lbrace] ++ yieldStmts ss ++ [.rbrace]

mutual
  def eraseStmt : CstStmt → CanonStmt
    | .ifStmt c tb _ => .ifStmt c (eraseStmts tb) | .forStmt x d b _ => .forStmt x d (eraseStmts b)
    | .bindStmt x rhs => .bindStmt x rhs | .exprStmt a => .exprStmt a
  def eraseStmts : CstStmts → CanonStmts | .nil => .nil | .cons hd tl => .cons (eraseStmt hd) (eraseStmts tl)
end

def exprFuel : Expr → Nat
  | .var _ | .lit _ => 1 | .ifExpr _ t e => Nat.max (exprFuel t) (exprFuel e) + 1 | .forExpr _ _ b => exprFuel b + 1

mutual
  def stmtFuel : CstStmt → Nat
    | .ifStmt _ tb _ => stmtsFuel tb + 1 | .forStmt _ _ b _ => stmtsFuel b + 1
    | .bindStmt _ rhs => exprFuel rhs + 1 | .exprStmt _ => 1
  def stmtsFuel : CstStmts → Nat | .nil => 1 | .cons hd tl => Nat.max (stmtFuel hd) (stmtsFuel tl) + 1
end

/-! ## 3. Total Fuel-Indexed Deterministic LL(2) Parser -/

def seq {α β : Type} (o : Option α) (f : α → Option β) : Option β := match o with | some a => f a | none => none
def expect (tok : Tok) : List Tok → Option (List Tok) | t :: rest => if t = tok then some rest else none | [] => none
def parseBraced {α : Type} (p : List Tok → Option (α × List Tok)) (ts : List Tok) : Option (α × List Tok) :=
  seq (expect .lbrace ts) fun r1 => seq (p r1) fun (v, r2) => seq (expect .rbrace r2) fun r3 => some (v, r3)
def parseAtom : List Tok → Option (Atom × List Tok)
  | .ident n :: rest => some (.var n, rest) | .lit v :: rest => some (.lit v, rest) | _ => none
def parseForHead : List Tok → Option (Nat × Atom × List Tok)
  | .ident x :: .kwIn :: rest => seq (parseAtom rest) fun (d, r1) => some (x, d, r1) | _ => none
def parseOptSemi : List Tok → Bool × List Tok | .semi :: rest => (true, rest) | rest => (false, rest)

def parseExpr : Nat → List Tok → Option (Expr × List Tok)
  | 0, _ | _ + 1, [] => none
  | fuel + 1, t :: rest => match t with
      | .kwIf =>
          seq (parseAtom rest) fun (c, r1) => seq (parseBraced (parseExpr fuel) r1) fun (te, r2) =>
          seq (expect .kwElse r2) fun r3 => seq (parseBraced (parseExpr fuel) r3) fun (ee, r4) => some (.ifExpr c te ee, r4)
      | .kwFor => seq (parseForHead rest) fun (x, d, r1) => seq (parseBraced (parseExpr fuel) r1) fun (be, r2) => some (.forExpr x d be, r2)
      | .ident n => some (.var n, rest) | .lit v => some (.lit v, rest) | _ => none

mutual
  def parseStmt : Nat → List Tok → Option (CstStmt × List Tok)
    | 0, _ | _ + 1, [] => none
    | fuel + 1, t :: rest => match t with
        | .kwIf =>
            seq (parseAtom rest) fun (c, r1) => seq (parseBraced (parseStmts fuel) r1) fun (tb, r2) =>
              some (.ifStmt c tb (parseOptSemi r2).1, (parseOptSemi r2).2)
        | .kwFor =>
            seq (parseForHead rest) fun (x, d, r1) => seq (parseBraced (parseStmts fuel) r1) fun (b, r2) =>
              some (.forStmt x d b (parseOptSemi r2).1, (parseOptSemi r2).2)
        | .ident x => match rest with
            | .eq :: r0 => seq (parseExpr fuel r0) fun (rhs, r1) => seq (expect .semi r1) fun r2 => some (.bindStmt x rhs, r2)
            | .semi :: r0 => some (.exprStmt (.var x), r0) | _ => none
        | .lit v => match rest with | .semi :: r0 => some (.exprStmt (.lit v), r0) | _ => none
        | _ => none

  def parseStmts : Nat → List Tok → Option (CstStmts × List Tok)
    | 0, _ => none
    | _ + 1, .rbrace :: rest => some (.nil, .rbrace :: rest)
    | _ + 1, .semi :: _ => none
    | fuel + 1, ts => seq (parseStmt fuel ts) fun (hd, r1) => seq (parseStmts fuel r1) fun (tl, r2) => some (.cons hd tl, r2)
end

def parseBlock (fuel : Nat) : List Tok → Option CstStmts
  | .lbrace :: rest => seq (parseStmts fuel rest) fun (ss, r1) => match r1 with | [.rbrace] => some ss | _ => none
  | _ => none

/-! ## 4. Soundness & Fuel Monotonicity of the Deterministic Parser -/

theorem seq_some {α β : Type} {o : Option α} {f : α → Option β} {b : β} (h : seq o f = some b) :
    ∃ a, o = some a ∧ f a = some b := by cases o with | none => contradiction | some a => exact ⟨a, rfl, h⟩

theorem expect_sound {tok : Tok} {ts rest : List Tok} (h : expect tok ts = some rest) : tok :: rest = ts := by
  cases ts with | nil => contradiction | cons _ _ => simp [expect] at h; rcases h with ⟨rfl, rfl⟩; rfl

theorem parseAtom_sound {ts rest : List Tok} {a : Atom} (h : parseAtom ts = some (a, rest)) : yieldAtom a ++ rest = ts := by
  cases ts with | nil => contradiction | cons t _ => cases t <;> simp [parseAtom] at h <;> (rcases h with ⟨rfl, rfl⟩; rfl)

theorem parseForHead_sound {ts rest : List Tok} {x : Nat} {d : Atom} (h : parseForHead ts = some (x, d, rest)) :
    .ident x :: .kwIn :: (yieldAtom d ++ rest) = ts := by
  cases ts with | nil => contradiction | cons t1 r0 => cases t1 with
  | ident _ => cases r0 with | nil => contradiction | cons t2 _ => cases t2 with
    | kwIn =>
        rcases seq_some h with ⟨⟨_, _⟩, ha, h1⟩
        injection h1 with hp; injection hp with hx hp2; injection hp2 with hd hr; subst hx; subst hd; subst hr
        rw [parseAtom_sound ha]
    | _ => contradiction
  | _ => contradiction

theorem parseOptSemi_sound (ts : List Tok) : optSemiTok (parseOptSemi ts).1 ++ (parseOptSemi ts).2 = ts := by
  cases ts with | nil => rfl | cons t _ => cases t <;> rfl

theorem parseBraced_sound {α : Type} {p : List Tok → Option (α × List Tok)} {y : α → List Tok}
    (hp : ∀ ts v r, p ts = some (v, r) → y v ++ r = ts) {ts rest : List Tok} {v : α}
    (h : parseBraced p ts = some (v, rest)) : .lbrace :: (y v ++ .rbrace :: rest) = ts := by
  rcases seq_some h with ⟨_, hlb, h1⟩; rcases seq_some h1 with ⟨⟨_, _⟩, hv, h2⟩; rcases seq_some h2 with ⟨_, hrb, h3⟩
  injection h3 with hp'; injection hp' with h1' h2'; subst h1'; subst h2'
  rw [expect_sound hrb, hp _ _ _ hv, expect_sound hlb]

theorem parseBraced_mono {α : Type} {p1 p2 : List Tok → Option (α × List Tok)}
    (hm : ∀ ts v r, p1 ts = some (v, r) → p2 ts = some (v, r)) {ts rest : List Tok} {v : α}
    (h : parseBraced p1 ts = some (v, rest)) : parseBraced p2 ts = some (v, rest) := by
  rcases seq_some h with ⟨_, hlb, h1⟩; rcases seq_some h1 with ⟨⟨_, _⟩, hv, h2⟩; rcases seq_some h2 with ⟨_, hrb, h3⟩
  simp only [parseBraced, seq, hlb, hm _ _ _ hv, hrb, h3]

theorem parseExpr_sound : ∀ fuel ts e rest, parseExpr fuel ts = some (e, rest) → yieldExpr e ++ rest = ts
  | 0, _, _, _, h | _ + 1, [], _, _, h => by contradiction
  | fuel + 1, t :: _, _, _, h => by
      cases t with
      | kwIf =>
          rcases seq_some h with ⟨⟨_, _⟩, ha, h1⟩; rcases seq_some h1 with ⟨⟨_, _⟩, ht, h2⟩
          rcases seq_some h2 with ⟨_, hel, h3⟩; rcases seq_some h3 with ⟨⟨_, _⟩, he, h4⟩
          injection h4 with hp; injection hp with hpe hpr; subst hpe; subst hpr
          simp only [yieldExpr, List.append_assoc, List.cons_append, List.nil_append]
          rw [parseBraced_sound (parseExpr_sound fuel) he, expect_sound hel, parseBraced_sound (parseExpr_sound fuel) ht, parseAtom_sound ha]
      | kwFor =>
          rcases seq_some h with ⟨⟨_, _, _⟩, hf, h1⟩; rcases seq_some h1 with ⟨⟨_, _⟩, hb, h2⟩
          injection h2 with hp; injection hp with hpe hpr; subst hpe; subst hpr
          simp only [yieldExpr, List.append_assoc, List.cons_append, List.nil_append]
          rw [parseBraced_sound (parseExpr_sound fuel) hb, parseForHead_sound hf]
      | ident _ => simp [parseExpr] at h; rcases h with ⟨rfl, rfl⟩; rfl
      | lit _ => simp [parseExpr] at h; rcases h with ⟨rfl, rfl⟩; rfl
      | kwElse | kwIn | eq | semi | lbrace | rbrace => contradiction

theorem parseStmt_and_stmts_sound : ∀ fuel,
    (∀ ts s rest, parseStmt fuel ts = some (s, rest) → yieldStmt s ++ rest = ts) ∧
    (∀ ts ss rest, parseStmts fuel ts = some (ss, rest) → yieldStmts ss ++ rest = ts)
  | 0 => ⟨fun _ _ _ h => by contradiction, fun _ _ _ h => by contradiction⟩
  | fuel + 1 => by
      rcases parseStmt_and_stmts_sound fuel with ⟨ihStmt, ihStmts⟩
      have hcons : ∀ ts ss rest,
          seq (parseStmt fuel ts) (fun (hd, r1) => seq (parseStmts fuel r1) fun (tl, r2) => some (CstStmts.cons hd tl, r2)) =
            some (ss, rest) → yieldStmts ss ++ rest = ts := by
        intro ts ss rest h; rcases seq_some h with ⟨⟨_, _⟩, hhd, h1⟩; rcases seq_some h1 with ⟨⟨_, _⟩, htl, h2⟩
        injection h2 with hp; injection hp with hps hpr; subst hps; subst hpr
        simp only [yieldStmts, List.append_assoc]; rw [ihStmts _ _ _ htl, ihStmt _ _ _ hhd]
      refine ⟨?_, ?_⟩
      · intro ts s rest h; cases ts with | nil => contradiction | cons t tl =>
        cases t with
        | kwIf =>
            rcases seq_some h with ⟨⟨_, _⟩, ha, h1⟩; rcases seq_some h1 with ⟨⟨_, r2⟩, htb, h2⟩
            injection h2 with hp; injection hp with hps hpr; subst hps; subst hpr
            simp only [yieldStmt, List.append_assoc, List.cons_append, List.nil_append]
            rw [parseOptSemi_sound r2, parseBraced_sound ihStmts htb, parseAtom_sound ha]
        | kwFor =>
            rcases seq_some h with ⟨⟨_, _, _⟩, hf, h1⟩; rcases seq_some h1 with ⟨⟨_, r2⟩, hb, h2⟩
            injection h2 with hp; injection hp with hps hpr; subst hps; subst hpr
            simp only [yieldStmt, List.append_assoc, List.cons_append, List.nil_append]
            rw [parseOptSemi_sound r2, parseBraced_sound ihStmts hb, parseForHead_sound hf]
        | ident _ =>
            cases tl with | nil => contradiction | cons t1 _ => cases t1 with
            | eq =>
                rcases seq_some h with ⟨⟨_, _⟩, he, h1⟩; rcases seq_some h1 with ⟨_, hsemi, h2⟩
                injection h2 with hp; injection hp with hps hpr; subst hps; subst hpr
                simp only [yieldStmt, List.append_assoc, List.cons_append, List.nil_append]
                rw [expect_sound hsemi, parseExpr_sound fuel _ _ _ he]
            | semi => simp [parseStmt] at h; rcases h with ⟨rfl, rfl⟩; rfl
            | _ => contradiction
        | lit _ =>
            cases tl with | nil => contradiction | cons t1 _ =>
            cases t1 with | semi => simp [parseStmt] at h; rcases h with ⟨rfl, rfl⟩; rfl | _ => contradiction
        | kwElse | kwIn | eq | semi | lbrace | rbrace => contradiction
      · intro ts ss rest h; cases ts with
        | nil => exact hcons [] ss rest h
        | cons t _ => cases t with
            | rbrace => simp [parseStmts] at h; rcases h with ⟨rfl, rfl⟩; rfl
            | semi => contradiction | _ => exact hcons _ ss rest h

/-- Theorem 1 (Parser Soundness): Every accepted block yields the exact input token stream. -/
theorem parseBlock_sound {fuel : Nat} {ts : List Tok} {ss : CstStmts} (h : parseBlock fuel ts = some ss) :
    yieldBlock ss = ts := by
  cases ts with | nil => contradiction | cons t tl => cases t with
  | lbrace =>
      rcases seq_some h with ⟨⟨ss', r1⟩, hs, hr⟩; cases r1 with | nil => contradiction | cons t1 r2 =>
      cases t1 with
      | rbrace => cases r2 with
          | cons _ _ => contradiction
          | nil => injection hr with hss; subst hss; simp [yieldBlock, (parseStmt_and_stmts_sound fuel).2 tl ss' [.rbrace] hs]
      | _ => contradiction
  | _ => contradiction

theorem parseExpr_mono : ∀ {f1 f2 : Nat} {ts : List Tok} {e : Expr} {rem : List Tok},
    f1 ≤ f2 → parseExpr f1 ts = some (e, rem) → parseExpr f2 ts = some (e, rem)
  | 0, _, _, _, _, _, h | _ + 1, _ + 1, [], _, _, _, h => by contradiction
  | _ + 1, 0, _, _, _, hle, _ => by omega
  | f1 + 1, f2 + 1, t :: _, _, _, hle, h => by
      have hle' := Nat.le_of_succ_le_succ hle
      cases t with
      | kwIf =>
          rcases seq_some h with ⟨⟨_, _⟩, ha, h1⟩; rcases seq_some h1 with ⟨⟨_, _⟩, ht, h2⟩
          rcases seq_some h2 with ⟨_, hel, h3⟩; rcases seq_some h3 with ⟨⟨_, _⟩, he, h4⟩
          simp only [parseExpr, seq, ha, parseBraced_mono (fun _ _ _ => parseExpr_mono hle') ht, hel,
                     parseBraced_mono (fun _ _ _ => parseExpr_mono hle') he, h4]
      | kwFor =>
          rcases seq_some h with ⟨⟨_, _, _⟩, hf, h1⟩; rcases seq_some h1 with ⟨⟨_, _⟩, hb, h2⟩
          simp only [parseExpr, seq, hf, parseBraced_mono (fun _ _ _ => parseExpr_mono hle') hb, h2]
      | ident _ | lit _ | kwElse | kwIn | eq | semi | lbrace | rbrace => exact h

theorem parseStmt_and_stmts_mono : ∀ {f1 f2 : Nat}, f1 ≤ f2 →
    (∀ ts s rem, parseStmt f1 ts = some (s, rem) → parseStmt f2 ts = some (s, rem)) ∧
    (∀ ts ss rem, parseStmts f1 ts = some (ss, rem) → parseStmts f2 ts = some (ss, rem))
  | 0, _, _ => ⟨fun _ _ _ h => by contradiction, fun _ _ _ h => by contradiction⟩
  | _ + 1, 0, hle => by omega
  | f1 + 1, f2 + 1, hle => by
      have hle' := Nat.le_of_succ_le_succ hle; rcases parseStmt_and_stmts_mono hle' with ⟨ihS, ihL⟩
      have hcons : ∀ ts ss rem,
          seq (parseStmt f1 ts) (fun (hd, r1) => seq (parseStmts f1 r1) fun (tl, r2) => some (CstStmts.cons hd tl, r2)) = some (ss, rem) →
          seq (parseStmt f2 ts) (fun (hd, r1) => seq (parseStmts f2 r1) fun (tl, r2) => some (CstStmts.cons hd tl, r2)) = some (ss, rem) := by
        intro ts ss rem h; rcases seq_some h with ⟨⟨_, _⟩, hhd, h1⟩; rcases seq_some h1 with ⟨⟨_, _⟩, htl, h2⟩
        simp only [seq, ihS _ _ _ hhd, ihL _ _ _ htl, h2]
      refine ⟨?_, ?_⟩
      · intro ts s rem h; cases ts with | nil => contradiction | cons t tl =>
        cases t with
        | kwIf => rcases seq_some h with ⟨⟨_, _⟩, ha, h1⟩; rcases seq_some h1 with ⟨⟨_, _⟩, htb, h2⟩; simp only [parseStmt, seq, ha, parseBraced_mono ihL htb, h2]
        | kwFor => rcases seq_some h with ⟨⟨_, _, _⟩, hf, h1⟩; rcases seq_some h1 with ⟨⟨_, _⟩, hb, h2⟩; simp only [parseStmt, seq, hf, parseBraced_mono ihL hb, h2]
        | ident _ => cases tl with | nil => contradiction | cons t1 _ => cases t1 with
            | eq => rcases seq_some h with ⟨⟨_, _⟩, he, h1⟩; rcases seq_some h1 with ⟨_, hsemi, h2⟩; simp only [parseStmt, seq, parseExpr_mono hle' he, hsemi, h2]
            | _ => exact h
        | lit _ | kwElse | kwIn | eq | semi | lbrace | rbrace => exact h
      · intro ts ss rem h; cases ts with
        | nil => exact hcons [] ss rem h
        | cons t _ => cases t with | rbrace | semi => exact h | _ => exact hcons _ ss rem h

/-! ## 5. Completeness & CFG Unambiguity -/

def GoodFollow : List Tok → Prop | .semi :: _ => False | _ => True
theorem parseAtom_complete (a : Atom) (tail : List Tok) : parseAtom (yieldAtom a ++ tail) = some (a, tail) := by cases a <;> rfl
theorem parseForHead_complete (x : Nat) (d : Atom) (tail : List Tok) :
    parseForHead (.ident x :: .kwIn :: (yieldAtom d ++ tail)) = some (x, d, tail) := by simp only [parseForHead, seq, parseAtom_complete]

theorem parseExpr_complete : ∀ (e : Expr) (tail : List Tok) (fuel : Nat),
    exprFuel e ≤ fuel → parseExpr fuel (yieldExpr e ++ tail) = some (e, tail)
  | .var _, _, _ + 1, _ | .lit _, _, _ + 1, _ => rfl
  | .ifExpr _ t e, _, fuel + 1, hf => by
      have hf' := Nat.le_of_succ_le_succ hf
      simp only [yieldExpr, List.append_assoc, List.cons_append, List.nil_append, parseExpr, parseBraced, seq, parseAtom_complete,
                 expect, ite_true, parseExpr_complete t _ fuel (Nat.le_trans (Nat.le_max_left _ _) hf'),
                 parseExpr_complete e _ fuel (Nat.le_trans (Nat.le_max_right _ _) hf')]
  | .forExpr _ _ b, _, fuel + 1, hf => by
      simp only [yieldExpr, List.append_assoc, List.cons_append, List.nil_append, parseExpr, parseBraced, seq,
                 parseForHead_complete, expect, ite_true, parseExpr_complete b _ fuel (Nat.le_of_succ_le_succ hf)]
  | e, _, 0, hf => by cases e <;> simp [exprFuel] at hf

theorem yieldStmts_rbrace_good (ss : CstStmts) (tail : List Tok) : GoodFollow (yieldStmts ss ++ .rbrace :: tail) := by
  cases ss with | nil => trivial | cons hd _ => cases hd with | exprStmt a => cases a <;> trivial | _ => trivial
theorem parseOptSemi_good {tail : List Tok} (hg : GoodFollow tail) : parseOptSemi tail = (false, tail) := by
  cases tail with | nil => rfl | cons t _ => cases t with | semi => exact False.elim hg | _ => rfl

mutual
  theorem parseStmt_complete : ∀ (s : CstStmt) (tail : List Tok) (fuel : Nat),
      stmtFuel s ≤ fuel → (s.hasOptSemi = false → GoodFollow tail) → parseStmt fuel (yieldStmt s ++ tail) = some (s, tail)
    | s, _, 0, hf, _ => by cases s <;> simp [stmtFuel] at hf
    | .ifStmt _ tb hasSemi, _, fuel + 1, hf, hgood => by
        simp only [yieldStmt, List.append_assoc, List.cons_append, List.nil_append, parseStmt, parseBraced, seq,
                   parseAtom_complete, expect, ite_true, parseStmts_complete tb _ fuel (Nat.le_of_succ_le_succ hf)]
        cases hasSemi with | false => simp only [optSemiTok, List.nil_append, parseOptSemi_good (hgood rfl)] | true => rfl
    | .forStmt _ _ b hasSemi, _, fuel + 1, hf, hgood => by
        simp only [yieldStmt, List.append_assoc, List.cons_append, List.nil_append, parseStmt, parseBraced, seq,
                   parseForHead_complete, expect, ite_true, parseStmts_complete b _ fuel (Nat.le_of_succ_le_succ hf)]
        cases hasSemi with | false => simp only [optSemiTok, List.nil_append, parseOptSemi_good (hgood rfl)] | true => rfl
    | .bindStmt _ rhs, _, fuel + 1, hf, _ => by
        simp only [yieldStmt, List.append_assoc, List.cons_append, List.nil_append, parseStmt, seq,
                   parseExpr_complete rhs _ fuel (Nat.le_of_succ_le_succ hf), expect, ite_true]
    | .exprStmt a, _, _ + 1, _, _ => by cases a <;> rfl

  theorem parseStmts_complete : ∀ (ss : CstStmts) (tail : List Tok) (fuel : Nat),
      stmtsFuel ss ≤ fuel → parseStmts fuel (yieldStmts ss ++ .rbrace :: tail) = some (ss, .rbrace :: tail)
    | ss, _, 0, hf => by cases ss <;> simp [stmtsFuel] at hf
    | .nil, _, _ + 1, _ => rfl
    | .cons hd tl, tail, fuel + 1, hf => by
        have hf' := Nat.le_of_succ_le_succ hf
        have h1 := parseStmt_complete hd (yieldStmts tl ++ .rbrace :: tail) fuel (Nat.le_trans (Nat.le_max_left _ _) hf') (fun _ => yieldStmts_rbrace_good tl tail)
        have h2 := parseStmts_complete tl tail fuel (Nat.le_trans (Nat.le_max_right _ _) hf')
        cases hd with
        | exprStmt a => cases a <;> (simp only [yieldStmts, yieldStmt, yieldAtom, List.cons_append, List.nil_append, parseStmts, seq]; simp only [yieldStmt, yieldAtom, List.cons_append, List.nil_append] at h1; simp only [h1, h2])
        | _ => simp only [yieldStmts, yieldStmt, List.append_assoc, List.cons_append, List.nil_append, parseStmts, seq]; simp only [yieldStmt, List.append_assoc, List.cons_append, List.nil_append] at h1; simp only [h1, h2]
end

/-- Theorem 2 (Parser Completeness): Every well-formed CST block parses back identically. -/
theorem parseBlock_complete (ss : CstStmts) (fuel : Nat) (hf : stmtsFuel ss ≤ fuel) : parseBlock fuel (yieldBlock ss) = some ss := by
  simp only [yieldBlock, List.cons_append, List.nil_append, parseBlock, seq, parseStmts_complete ss [] fuel hf]

/-- Theorem 3 (Grammar Unambiguity): Equal token yields imply identical CSTs. -/
theorem grammar_unambiguous (ss₁ ss₂ : CstStmts) (hy : yieldBlock ss₁ = yieldBlock ss₂) : ss₁ = ss₂ := by
  let fuel := Nat.max (stmtsFuel ss₁) (stmtsFuel ss₂)
  have h1 := parseBlock_complete ss₁ fuel (Nat.le_max_left _ _); have h2 := parseBlock_complete ss₂ fuel (Nat.le_max_right _ _)
  rw [hy] at h1; rw [h1] at h2; injection h2

/-! ## 6. Optional-Semicolon Canonical Preservation & Expression Separation -/

/-- Theorem 4 (Optional-Semicolon Canonical AST Preservation):
    Non-bound `if`/`for` statements with or without `;` parse deterministically to the same canonical AST. -/
theorem optional_semi_if_for_canon_preservation (c d : Atom) (x : Nat) (tb b tl : CstStmts) :
    let ifNo := CstStmts.cons (.ifStmt c tb false) tl; let ifSe := CstStmts.cons (.ifStmt c tb true) tl
    let forNo := CstStmts.cons (.forStmt x d b false) tl; let forSe := CstStmts.cons (.forStmt x d b true) tl
    parseBlock (stmtsFuel ifNo) (yieldBlock ifNo) = some ifNo ∧
    parseBlock (stmtsFuel ifSe) (yieldBlock ifSe) = some ifSe ∧ eraseStmts ifNo = eraseStmts ifSe ∧
    parseBlock (stmtsFuel forNo) (yieldBlock forNo) = some forNo ∧
    parseBlock (stmtsFuel forSe) (yieldBlock forSe) = some forSe ∧ eraseStmts forNo = eraseStmts forSe :=
  ⟨parseBlock_complete _ _ (Nat.le_refl _), parseBlock_complete _ _ (Nat.le_refl _), rfl,
   parseBlock_complete _ _ (Nat.le_refl _), parseBlock_complete _ _ (Nat.le_refl _), rfl⟩

/-- Theorem 5 (Expression-Form Binding Separation & Mandatory `;`):
    Expression-form `if` bindings stay separated as `CanonStmt.bindStmt` and omitting `;` fails closed. -/
theorem expr_binding_separated_and_mandatory_semi (x : Nat) (c : Atom) (t e : Expr) (tl : CstStmts) :
    let blk := CstStmts.cons (.bindStmt x (.ifExpr c t e)) tl
    parseBlock (stmtsFuel blk) (yieldBlock blk) = some blk ∧
    eraseStmt (.bindStmt x (.ifExpr c t e)) = CanonStmt.bindStmt x (.ifExpr c t e) ∧
    (∀ fuel, parseBlock fuel ([.lbrace, .ident x, .eq] ++ yieldExpr (.ifExpr c t e) ++ [.rbrace]) = none) := by
  refine ⟨parseBlock_complete _ _ (Nat.le_refl _), rfl, ?_⟩
  intro fuel; cases fuel with | zero => rfl | succ f1 => cases f1 with | zero => rfl | succ f2 =>
  simp only [List.cons_append, List.nil_append, parseBlock, parseStmts, parseStmt]
  cases he : parseExpr f2 (yieldExpr (.ifExpr c t e) ++ [.rbrace]) with
  | none => rfl
  | some p =>
      rcases p with ⟨_, rem⟩
      have hm := parseExpr_mono (Nat.le_max_left f2 (exprFuel (.ifExpr c t e))) he
      have hc := parseExpr_complete (.ifExpr c t e) [.rbrace] (Nat.max f2 (exprFuel (.ifExpr c t e))) (Nat.le_max_right _ _)
      rw [hc] at hm; injection hm with hp; injection hp with _ hrem; subst hrem; simp [seq, expect]

/-! ## 7. Fail-Closed Empty `;` Rejection -/

/-- Theorem 6 (Universal Fail-Closed Empty Semicolon Rejection):
    Any stray `;` at statement boundary—leading `{ ; ... }` or double `;;` after `if`—is rejected. -/
theorem parseStmts_rejects_stray_semi (fuel : Nat) (rest : List Tok) : parseStmts fuel (.semi :: rest) = none := by cases fuel <;> rfl
theorem parseBlock_rejects_leading_semi (fuel : Nat) (rest : List Tok) : parseBlock fuel (.lbrace :: .semi :: rest) = none := by
  simp [parseBlock, seq, parseStmts_rejects_stray_semi]

theorem parseBlock_rejects_double_semi_after_if (fuel : Nat) (c : Atom) (tb : CstStmts) (rest : List Tok) :
    parseBlock fuel (.lbrace :: yieldStmt (.ifStmt c tb true) ++ .semi :: rest) = none := by
  cases fuel with | zero => rfl | succ f1 =>
  let ts := yieldStmt (.ifStmt c tb true) ++ .semi :: rest
  have hts : parseBlock (f1 + 1) (.lbrace :: ts) =
      seq (seq (parseStmt f1 ts) fun (hd, r1) => seq (parseStmts f1 r1) fun (tl, r2) => some (CstStmts.cons hd tl, r2))
        (fun (ss, r1) => match r1 with | [.rbrace] => some ss | _ => none) := by
    simp only [ts, yieldStmt, optSemiTok, List.append_assoc, List.cons_append, List.nil_append, parseBlock, parseStmts]
  rw [show (.lbrace :: yieldStmt (.ifStmt c tb true) ++ .semi :: rest) = .lbrace :: ts from rfl, hts]
  cases hs : parseStmt f1 ts with
  | none => rfl
  | some p =>
      rcases p with ⟨s, rem⟩
      have hm := (parseStmt_and_stmts_mono (Nat.le_max_left f1 (stmtFuel (.ifStmt c tb true)))).1 ts s rem hs
      have hc := parseStmt_complete (.ifStmt c tb true) (.semi :: rest)
                   (Nat.max f1 (stmtFuel (.ifStmt c tb true))) (Nat.le_max_right _ _) (by intro h; contradiction)
      rw [hc] at hm; injection hm with hp; injection hp with _ hrem; subst hrem; simp [seq, parseStmts_rejects_stray_semi]

/-! ## 8. Negative-Control / Counterexample Theorems (Buggy Variants Fail) -/

inductive BuggyStmt where | ifAtomStmt (cond body : Atom) (hasSemi : Bool) | emptyStmt deriving DecidableEq, Repr
def buggyYieldStmt : BuggyStmt → List Tok
  | .ifAtomStmt c a s => [.kwIf] ++ yieldAtom c ++ [.lbrace] ++ yieldAtom a ++ [.semi, .rbrace] ++ optSemiTok s
  | .emptyStmt => [.semi]
def buggyYieldBlock (bs : List BuggyStmt) : List Tok := [.lbrace] ++ bs.flatMap buggyYieldStmt ++ [.rbrace]

/-- Counterexample 1: Permitting `emptyStmt` alongside optional `;` makes `{ if c { a; }; }` ambiguous. -/
theorem buggy_empty_stmt_grammar_ambiguous :
    ∃ b₁ b₂ : List BuggyStmt, b₁ ≠ b₂ ∧ buggyYieldBlock b₁ = buggyYieldBlock b₂ := by
  refine ⟨[.ifAtomStmt (.var 0) (.var 1) true], [.ifAtomStmt (.var 0) (.var 1) false, .emptyStmt], ?_, rfl⟩; decide

def buggyParseBindOptSemi (fuel : Nat) : List Tok → Option (CstStmt × List Tok)
  | .ident x :: .eq :: rest =>
      seq (parseExpr fuel rest) fun (rhs, r1) => match r1 with | .semi :: r2 => some (.bindStmt x rhs, r2) | _ => some (.bindStmt x rhs, r1)
  | ts => parseStmt fuel ts

/-- Counterexample 2: Making `;` optional on `bindStmt` accepts un-terminated `x = if c { 1 } else { 2 } y = 3;`. -/
theorem buggy_opt_bind_semi_violates_separation :
    let toks : List Tok :=
      [.lbrace, .ident 0, .eq, .kwIf, .ident 1, .lbrace, .lit 1, .rbrace,
       .kwElse, .lbrace, .lit 2, .rbrace, .ident 2, .eq, .lit 3, .semi, .rbrace]
    (∃ s rem, buggyParseBindOptSemi 5 toks.tail = some (s, rem)) ∧ (∀ fuel, parseBlock fuel toks = none) := by
  refine ⟨⟨.bindStmt 0 (.ifExpr (.var 1) (.lit 1) (.lit 2)), [.ident 2, .eq, .lit 3, .semi, .rbrace], rfl⟩, ?_⟩
  intro fuel
  cases fuel with | zero => rfl | succ f1 => cases f1 with | zero => rfl | succ f2 =>
  cases f2 with | zero => rfl | succ f3 => cases f3 with | zero => rfl | succ _ => rfl

end Req55OptionalSemiGrammarUnambigSound

#print axioms Req55OptionalSemiGrammarUnambigSound.parseBlock_sound
#print axioms Req55OptionalSemiGrammarUnambigSound.parseBlock_complete
#print axioms Req55OptionalSemiGrammarUnambigSound.grammar_unambiguous
#print axioms Req55OptionalSemiGrammarUnambigSound.optional_semi_if_for_canon_preservation
#print axioms Req55OptionalSemiGrammarUnambigSound.expr_binding_separated_and_mandatory_semi
#print axioms Req55OptionalSemiGrammarUnambigSound.parseStmts_rejects_stray_semi
#print axioms Req55OptionalSemiGrammarUnambigSound.parseBlock_rejects_leading_semi
#print axioms Req55OptionalSemiGrammarUnambigSound.parseBlock_rejects_double_semi_after_if
#print axioms Req55OptionalSemiGrammarUnambigSound.buggy_empty_stmt_grammar_ambiguous
#print axioms Req55OptionalSemiGrammarUnambigSound.buggy_opt_bind_semi_violates_separation
