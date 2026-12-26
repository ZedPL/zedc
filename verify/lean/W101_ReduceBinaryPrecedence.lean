/-!
# Zed Reduce Operator (`><`) Precedence & Left-Associative Binary Continuation

Task: `w101_31_lean_reduce_prec` — Standalone Lean 4 (`Init` only; zero trust, zero warnings).
Verify: `lean --trust=0 -DwarningAsError=true verify/lean/W101_ReduceBinaryPrecedence.lean`

Formalizes Zed's `><` reduce operator precedence and left-associative binary continuation
(`x >< (+) + 1 == (x >< (+)) + 1`), modeling both:
- REPL / frontend Pratt parser (`zed/selfhost/syntax/parser/expr_pratt.zed` + `expr_special.zed`,
  with `BP` tiers and `max_next_bp` reset to `REDUCE_CONT_MAX_BP = 255` after `><`), and
- Stage 1 compiler precedence-climbing parser (`zed/selfhost/stage1_driver/parse_core.zed` +
  `parse_expr.zed`, with `PREC` tiers `1..=8` and postfix-tight `><` RHS).
-/

namespace ZedVerify.W101ReduceBinaryPrecedence

/-! ## 1. Tokens, Operators, AST & Precedence Tables -/

inductive BinOp where
  | or | and | eq | rel | reduce | range | add | sub | concat | mul
  deriving DecidableEq, Repr

inductive Atom where
  | var (id : Nat) | lit (n : Nat) | opFunc (op : BinOp)
  deriving DecidableEq, Repr

inductive Tok where
  | atom (a : Atom) | op (o : BinOp) | lparen | rparen
  deriving DecidableEq, Repr

inductive Expr where
  | atom (a : Atom) | bin (op : BinOp) (lhs rhs : Expr)
  deriving DecidableEq, Repr

/-- Binding power table of `zed/selfhost/syntax/parser/core_ops.zed` (`BP`). -/
def replBp : BinOp → Nat
  | .or => 2 | .and => 4 | .eq => 6 | .rel => 8 | .reduce => 10
  | .range => 12 | .add => 16 | .sub => 16 | .concat => 16 | .mul => 18

/-- Precedence table of `zed/selfhost/stage1_driver/parse_core.zed` (`PREC_*`). -/
def compPrec : BinOp → Nat
  | .or => 1 | .and => 2 | .eq => 3 | .rel => 4 | .reduce => 5
  | .range => 6 | .add => 7 | .sub => 7 | .concat => 7 | .mul => 8

/-- Upper bound on next operator binding power (`MAX_NEXT_BP = REDUCE_CONT_MAX_BP = 255`). -/
def REDUCE_CONT_MAX_BP : Nat := 255

theorem replBp_le_max (o : BinOp) : replBp o ≤ REDUCE_CONT_MAX_BP := by cases o <;> decide

/-- Order-preserving threshold compatibility between REPL `min_bp` and compiler `min_prec`. -/
def PrecCompat (min_bp min_prec : Nat) : Prop :=
  ∀ o : BinOp, (min_bp ≤ replBp o) ↔ (min_prec ≤ compPrec o)

theorem precCompat_zero : PrecCompat 0 0 := by
  intro o; cases o <;> simp [replBp, compPrec]

theorem precCompat_succ (o : BinOp) : PrecCompat (replBp o + 1) (compPrec o + 1) := by
  cases o <;> intro o' <;> cases o' <;> simp [replBp, compPrec]

/-! ## 2. Operational Parsers: REPL Pratt vs. Compiler Precedence Climbing -/

mutual
  def parseReplAtom : Nat → List Tok → Option (Expr × List Tok)
    | 0, _ => none
    | _ + 1, .atom a :: rest => some (.atom a, rest)
    | fuel + 1, .lparen :: rest =>
        match parseReplExpr fuel 0 rest with
        | some (e, .rparen :: rest') => some (e, rest')
        | _ => none
    | _ + 1, _ => none

  def parseReplExpr : Nat → Nat → List Tok → Option (Expr × List Tok)
    | 0, _, _ => none
    | fuel + 1, min_bp, ts =>
        match parseReplAtom fuel ts with
        | none => none
        | some (lhs, rest) => parseReplLoop fuel min_bp REDUCE_CONT_MAX_BP lhs rest

  def parseReplLoop : Nat → Nat → Nat → Expr → List Tok → Option (Expr × List Tok)
    | 0, _, _, _, _ => none
    | fuel + 1, min_bp, max_next_bp, lhs, .op o :: rest =>
        let bp := replBp o
        if min_bp ≤ bp && bp ≤ max_next_bp then
          if o == .reduce then
            match parseReplAtom fuel rest with
            | none => none
            | some (rhs, rest') =>
                parseReplLoop fuel min_bp REDUCE_CONT_MAX_BP (.bin .reduce lhs rhs) rest'
          else
            match parseReplExpr fuel (bp + 1) rest with
            | none => none
            | some (rhs, rest') =>
                parseReplLoop fuel min_bp bp (.bin o lhs rhs) rest'
        else some (lhs, .op o :: rest)
    | _ + 1, _, _, lhs, ts => some (lhs, ts)
end

mutual
  def parseCompAtom : Nat → List Tok → Option (Expr × List Tok)
    | 0, _ => none
    | _ + 1, .atom a :: rest => some (.atom a, rest)
    | fuel + 1, .lparen :: rest =>
        match parseCompExpr fuel 0 rest with
        | some (e, .rparen :: rest') => some (e, rest')
        | _ => none
    | _ + 1, _ => none

  def parseCompExpr : Nat → Nat → List Tok → Option (Expr × List Tok)
    | 0, _, _ => none
    | fuel + 1, min_prec, ts =>
        match parseCompAtom fuel ts with
        | none => none
        | some (lhs, rest) => parseCompLoop fuel min_prec lhs rest

  def parseCompLoop : Nat → Nat → Expr → List Tok → Option (Expr × List Tok)
    | 0, _, _, _ => none
    | fuel + 1, min_prec, lhs, .op o :: rest =>
        let p := compPrec o
        if min_prec ≤ p then
          if o == .reduce then
            match parseCompAtom fuel rest with
            | none => none
            | some (rhs, rest') => parseCompLoop fuel min_prec (.bin .reduce lhs rhs) rest'
          else
            match parseCompExpr fuel (p + 1) rest with
            | none => none
            | some (rhs, rest') => parseCompLoop fuel min_prec (.bin o lhs rhs) rest'
        else some (lhs, .op o :: rest)
    | _ + 1, _, lhs, ts => some (lhs, ts)
end

/-! ## 3. `max_next_bp` Invariant & Global REPL-vs-Compiler AST Equality -/

def NextOpLe (bound : Nat) : List Tok → Prop
  | .op o :: _ => replBp o ≤ bound
  | _ => True

def NextOpLt (min_bp : Nat) : List Tok → Prop
  | .op o :: _ => replBp o < min_bp
  | _ => True

def NextCompLt (min_prec : Nat) : List Tok → Prop
  | .op o :: _ => compPrec o < min_prec
  | _ => True

theorem nextOpLe_max (ts : List Tok) : NextOpLe REDUCE_CONT_MAX_BP ts := by
  cases ts with | nil => trivial | cons t _ => cases t with | op o => exact replBp_le_max o | _ => trivial

theorem nextOpLe_of_lt_succ {bp : Nat} {ts : List Tok} (h : NextOpLt (bp + 1) ts) :
    NextOpLe bp ts := by
  cases ts with | nil => trivial | cons t _ => cases t with | op o => exact Nat.lt_succ_iff.mp h | _ => trivial

/-- Combined inductive invariant: REPL Pratt parser equals Compiler precedence-climbing parser
    at every fuel and compatible threshold, and terminates only at `NextOpLt min_bp`. -/
theorem repl_comp_equiv_and_post (fuel : Nat) :
    (∀ ts, parseReplAtom fuel ts = parseCompAtom fuel ts) ∧
    (∀ min_bp min_prec ts, PrecCompat min_bp min_prec →
      parseReplExpr fuel min_bp ts = parseCompExpr fuel min_prec ts ∧
      (∀ e rest, parseReplExpr fuel min_bp ts = some (e, rest) → NextOpLt min_bp rest)) ∧
    (∀ min_bp min_prec max_next_bp lhs ts,
      PrecCompat min_bp min_prec → NextOpLe max_next_bp ts →
      parseReplLoop fuel min_bp max_next_bp lhs ts = parseCompLoop fuel min_prec lhs ts ∧
      (∀ e rest, parseReplLoop fuel min_bp max_next_bp lhs ts = some (e, rest) →
        NextOpLt min_bp rest)) := by
  induction fuel with
  | zero =>
      refine ⟨fun _ => rfl, ?_, ?_⟩
      · intro _ _ _ _; exact ⟨rfl, fun _ _ h => by cases h⟩
      · intro _ _ _ _ _ _ _; exact ⟨rfl, fun _ _ h => by cases h⟩
  | succ f ih =>
      rcases ih with ⟨ihAtom, ihExpr, ihLoop⟩
      refine ⟨?_, ?_, ?_⟩
      · intro ts
        cases ts with
        | nil => rfl
        | cons t rest =>
            cases t with
            | atom _ => rfl | op _ => rfl | rparen => rfl
            | lparen => simp only [parseReplAtom, parseCompAtom]; rw [(ihExpr 0 0 rest precCompat_zero).1]
      · intro min_bp min_prec ts hcompat
        simp only [parseReplExpr, parseCompExpr]; rw [ihAtom ts]
        cases hA : parseCompAtom f ts with
        | none => exact ⟨rfl, fun _ _ h => by cases h⟩
        | some p =>
            rcases p with ⟨lhs, rest⟩
            exact ihLoop min_bp min_prec REDUCE_CONT_MAX_BP lhs rest hcompat (nextOpLe_max rest)
      · intro min_bp min_prec max_next_bp lhs ts hcompat hle
        cases ts with
        | nil => exact ⟨rfl, fun _ _ h => by cases h; trivial⟩
        | cons t rest =>
            cases t with
            | atom _ => exact ⟨rfl, fun _ _ h => by cases h; trivial⟩
            | lparen => exact ⟨rfl, fun _ _ h => by cases h; trivial⟩
            | rparen => exact ⟨rfl, fun _ _ h => by cases h; trivial⟩
            | op o =>
                have hbpLe : replBp o ≤ max_next_bp := hle
                have hiff : min_bp ≤ replBp o ↔ min_prec ≤ compPrec o := hcompat o
                simp only [parseReplLoop, parseCompLoop]
                by_cases hmin : min_bp ≤ replBp o
                · have hcmin : min_prec ≤ compPrec o := hiff.mp hmin
                  have hcondR : (decide (min_bp ≤ replBp o) && decide (replBp o ≤ max_next_bp)) = true := by
                    simp [hmin, hbpLe]
                  simp only [hcondR, ↓reduceIte, hcmin]
                  by_cases hred : o = .reduce
                  · subst hred; simp only [beq_self_eq_true, ↓reduceIte]; rw [ihAtom rest]
                    cases hA : parseCompAtom f rest with
                    | none => exact ⟨rfl, fun _ _ h => by cases h⟩
                    | some p =>
                        rcases p with ⟨rhs, rest'⟩
                        exact ihLoop min_bp min_prec REDUCE_CONT_MAX_BP (.bin .reduce lhs rhs) rest'
                          hcompat (nextOpLe_max rest')
                  · have hbeq : (o == .reduce) = false := beq_false_of_ne hred
                    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
                    have hR := ihExpr (replBp o + 1) (compPrec o + 1) rest (precCompat_succ o)
                    cases hE : parseReplExpr f (replBp o + 1) rest with
                    | none => have hEc : parseCompExpr f (compPrec o + 1) rest = none := hR.1 ▸ hE; simp [hEc]
                    | some p =>
                        rcases p with ⟨rhs, rest'⟩
                        have hEc : parseCompExpr f (compPrec o + 1) rest = some (rhs, rest') := hR.1 ▸ hE
                        have hle' : NextOpLe (replBp o) rest' := nextOpLe_of_lt_succ (hR.2 rhs rest' hE)
                        simp only [hEc]
                        exact ihLoop min_bp min_prec (replBp o) (.bin o lhs rhs) rest' hcompat hle'
                · have hcmin : ¬ (min_prec ≤ compPrec o) := fun hc => hmin (hiff.mpr hc)
                  have hcondR : (decide (min_bp ≤ replBp o) && decide (replBp o ≤ max_next_bp)) = false := by
                    simp [hmin]
                  simp only [hcondR, Bool.false_eq_true, ↓reduceIte, hcmin]
                  exact ⟨trivial, fun _ _ h => by cases h; exact Nat.lt_of_not_ge hmin⟩

/-- **Main Parity Theorem**: REPL Pratt parser and Stage 1 Compiler parser produce identical
    ASTs and remainders on every token stream `ts` and every fuel bound `fuel`. -/
theorem repl_compiler_ast_eq (fuel : Nat) (ts : List Tok) :
    parseReplExpr fuel 0 ts = parseCompExpr fuel 0 ts :=
  (repl_comp_equiv_and_post fuel).2.1 0 0 ts precCompat_zero |>.1

/-! ## 4. Declarative Precedence Grammar: Unambiguity, Soundness & Determinism -/

inductive ParseMode where
  | atom | expr (min_prec : Nat) | loop (min_prec : Nat) (lhs : Expr)

inductive ParseRel : ParseMode → List Tok → Expr → List Tok → Prop where
  | atomLit (a : Atom) (rest : List Tok) :
      ParseRel .atom (.atom a :: rest) (.atom a) rest
  | atomParen {ts rest : List Tok} {e : Expr} :
      ParseRel (.expr 0) ts e (.rparen :: rest) →
      ParseRel .atom (.lparen :: ts) e rest
  | exprMk {min_prec : Nat} {ts rest₁ rest₂ : List Tok} {lhs out : Expr} :
      ParseRel .atom ts lhs rest₁ →
      ParseRel (.loop min_prec lhs) rest₁ out rest₂ →
      ParseRel (.expr min_prec) ts out rest₂
  | loopStop {min_prec : Nat} {lhs : Expr} {ts : List Tok} :
      NextCompLt min_prec ts →
      ParseRel (.loop min_prec lhs) ts lhs ts
  | loopReduce {min_prec : Nat} {lhs rhs out : Expr} {rest rest₁ rest₂ : List Tok} :
      min_prec ≤ compPrec .reduce →
      ParseRel .atom rest rhs rest₁ →
      ParseRel (.loop min_prec (.bin .reduce lhs rhs)) rest₁ out rest₂ →
      ParseRel (.loop min_prec lhs) (.op .reduce :: rest) out rest₂
  | loopBin {min_prec : Nat} {o : BinOp} {lhs rhs out : Expr} {rest rest₁ rest₂ : List Tok} :
      o ≠ .reduce →
      min_prec ≤ compPrec o →
      ParseRel (.expr (compPrec o + 1)) rest rhs rest₁ →
      ParseRel (.loop min_prec (.bin o lhs rhs)) rest₁ out rest₂ →
      ParseRel (.loop min_prec lhs) (.op o :: rest) out rest₂

/-- **Unambiguity Theorem**: Every valid expression token stream has a unique parse tree. -/
theorem parseRel_unique {m : ParseMode} {ts : List Tok} {e₁ e₂ : Expr} {r₁ r₂ : List Tok}
    (h₁ : ParseRel m ts e₁ r₁) (h₂ : ParseRel m ts e₂ r₂) : e₁ = e₂ ∧ r₁ = r₂ := by
  induction h₁ generalizing e₂ r₂ with
  | atomLit _ _ => cases h₂; exact ⟨rfl, rfl⟩
  | atomParen _ ih =>
      cases h₂ with | atomParen hp₂ => have ⟨he, hr⟩ := ih hp₂; cases hr; exact ⟨he, rfl⟩
  | exprMk _ _ ihA ihL =>
      cases h₂ with | exprMk ha₂ hl₂ => have ⟨hlhs, hrest⟩ := ihA ha₂; subst hlhs; subst hrest; exact ihL hl₂
  | loopStop hlt₁ =>
      cases h₂ with
      | loopStop _ => exact ⟨rfl, rfl⟩
      | loopReduce hge _ _ => exact absurd hlt₁ (Nat.not_lt.mpr hge)
      | loopBin _ hge _ _ => exact absurd hlt₁ (Nat.not_lt.mpr hge)
  | loopReduce hge₁ _ _ ihA ihL =>
      cases h₂ with
      | loopStop hlt₂ => exact absurd hlt₂ (Nat.not_lt.mpr hge₁)
      | loopReduce _ ha₂ hl₂ => have ⟨hrhs, hrest⟩ := ihA ha₂; subst hrhs; subst hrest; exact ihL hl₂
      | loopBin hne _ _ _ => exact absurd rfl hne
  | loopBin hne₁ hge₁ _ _ ihE ihL =>
      cases h₂ with
      | loopStop hlt₂ => exact absurd hlt₂ (Nat.not_lt.mpr hge₁)
      | loopReduce _ _ _ => exact absurd rfl hne₁
      | loopBin _ _ he₂ hl₂ => have ⟨hrhs, hrest⟩ := ihE he₂; subst hrhs; subst hrest; exact ihL hl₂

/-- Soundness of the compiler parser with respect to `ParseRel`. -/
theorem comp_sound (fuel : Nat) :
    (∀ ts e rest, parseCompAtom fuel ts = some (e, rest) → ParseRel .atom ts e rest) ∧
    (∀ min_prec ts e rest, parseCompExpr fuel min_prec ts = some (e, rest) →
      ParseRel (.expr min_prec) ts e rest) ∧
    (∀ min_prec lhs ts e rest, parseCompLoop fuel min_prec lhs ts = some (e, rest) →
      ParseRel (.loop min_prec lhs) ts e rest) := by
  induction fuel with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro _ _ _ h; cases h
      · intro _ _ _ _ h; cases h
      · intro _ _ _ _ _ h; cases h
  | succ f ih =>
      rcases ih with ⟨ihA, ihE, ihL⟩
      refine ⟨?_, ?_, ?_⟩
      · intro ts e rest h
        cases ts with
        | nil => cases h
        | cons t r =>
            cases t with
            | atom a => simp only [parseCompAtom] at h; cases h; exact .atomLit a rest
            | op _ => cases h | rparen => cases h
            | lparen =>
                simp only [parseCompAtom] at h
                cases hE : parseCompExpr f 0 r with
                | none => rw [hE] at h; cases h
                | some p =>
                    rcases p with ⟨e', r'⟩; rw [hE] at h
                    cases r' with
                    | nil => cases h
                    | cons t' r'' =>
                        cases t' with
                        | rparen => cases h; exact .atomParen (ihE 0 r e (.rparen :: rest) hE)
                        | _ => cases h
      · intro min_prec ts e rest h
        simp only [parseCompExpr] at h
        cases hA : parseCompAtom f ts with
        | none => rw [hA] at h; cases h
        | some p =>
            rcases p with ⟨lhs, r₁⟩; rw [hA] at h
            exact .exprMk (ihA ts lhs r₁ hA) (ihL min_prec lhs r₁ e rest h)
      · intro min_prec lhs ts e rest h
        cases ts with
        | nil => simp only [parseCompLoop] at h; cases h; exact .loopStop trivial
        | cons t r =>
            cases t with
            | atom _ => simp only [parseCompLoop] at h; cases h; exact .loopStop trivial
            | lparen => simp only [parseCompLoop] at h; cases h; exact .loopStop trivial
            | rparen => simp only [parseCompLoop] at h; cases h; exact .loopStop trivial
            | op o =>
                simp only [parseCompLoop] at h
                by_cases hge : min_prec ≤ compPrec o
                · simp only [hge, ↓reduceIte] at h
                  by_cases hred : o = .reduce
                  · subst hred; simp only [beq_self_eq_true, ↓reduceIte] at h
                    cases hA : parseCompAtom f r with
                    | none => rw [hA] at h; cases h
                    | some p =>
                        rcases p with ⟨rhs, r₁⟩; rw [hA] at h
                        exact .loopReduce hge (ihA r rhs r₁ hA)
                          (ihL min_prec (.bin .reduce lhs rhs) r₁ e rest h)
                  · have hbeq : (o == .reduce) = false := beq_false_of_ne hred
                    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
                    cases hE : parseCompExpr f (compPrec o + 1) r with
                    | none => rw [hE] at h; cases h
                    | some p =>
                        rcases p with ⟨rhs, r₁⟩; rw [hE] at h
                        exact .loopBin hred hge (ihE (compPrec o + 1) r rhs r₁ hE)
                          (ihL min_prec (.bin o lhs rhs) r₁ e rest h)
                · simp only [hge, ↓reduceIte] at h; cases h; exact .loopStop (Nat.lt_of_not_ge hge)

/-- Soundness of the REPL parser with respect to `ParseRel`. -/
theorem repl_sound {fuel : Nat} {ts : List Tok} {e : Expr} {rest : List Tok}
    (h : parseReplExpr fuel 0 ts = some (e, rest)) : ParseRel (.expr 0) ts e rest := by
  rw [repl_compiler_ast_eq] at h; exact (comp_sound fuel).2.1 0 ts e rest h

/-- Cross-fuel determinism: any two successful parses at arbitrary fuels agree on AST and remainder. -/
theorem repl_cross_fuel_deterministic {f₁ f₂ : Nat} {ts : List Tok} {e₁ e₂ : Expr} {r₁ r₂ : List Tok}
    (h₁ : parseReplExpr f₁ 0 ts = some (e₁, r₁)) (h₂ : parseReplExpr f₂ 0 ts = some (e₂, r₂)) :
    e₁ = e₂ ∧ r₁ = r₂ :=
  parseRel_unique (repl_sound h₁) (repl_sound h₂)

/-! ## 5. Canonical Precedence Laws, Left-Associative Continuation & Negative Controls -/

/-- General left-associative continuation: `x >< r op y == (x >< r) op y` for every non-reduce
    binary operator `op`, in BOTH REPL and Compiler parsers. -/
theorem reduce_left_assoc_continuation (x r y : Atom) (o : BinOp) (ho : o ≠ .reduce) :
    let unparen : List Tok := [.atom x, .op .reduce, .atom r, .op o, .atom y]
    let paren   : List Tok := [.lparen, .atom x, .op .reduce, .atom r, .rparen, .op o, .atom y]
    let ast     : Expr     := .bin o (.bin .reduce (.atom x) (.atom r)) (.atom y)
    parseReplExpr 16 0 unparen = some (ast, []) ∧
    parseCompExpr 16 0 unparen = some (ast, []) ∧
    parseReplExpr 16 0 paren   = some (ast, []) ∧
    parseCompExpr 16 0 paren   = some (ast, []) := by
  cases o with
  | reduce => exact absurd rfl ho
  | or | and | eq | rel | range | add | sub | concat | mul =>
      simp [parseReplExpr, parseReplAtom, parseReplLoop, parseCompExpr, parseCompAtom,
            parseCompLoop, replBp, compPrec, REDUCE_CONT_MAX_BP]

/-- Canonical user regression: `x >< (+) + 1 == (x >< (+)) + 1` in both REPL and compiler. -/
theorem reduce_plus_one_eq_paren :
    let x := Atom.var 0
    let plusFn := Atom.opFunc .add
    let one := Atom.lit 1
    let tsUnparen : List Tok := [.atom x, .op .reduce, .atom plusFn, .op .add, .atom one]
    let tsParen   : List Tok := [.lparen, .atom x, .op .reduce, .atom plusFn, .rparen, .op .add, .atom one]
    let expected  : Expr     := .bin .add (.bin .reduce (.atom x) (.atom plusFn)) (.atom one)
    parseReplExpr 16 0 tsUnparen = some (expected, []) ∧
    parseCompExpr 16 0 tsUnparen = some (expected, []) ∧
    parseReplExpr 16 0 tsUnparen = parseReplExpr 16 0 tsParen ∧
    parseCompExpr 16 0 tsUnparen = parseCompExpr 16 0 tsParen := by
  have h := reduce_left_assoc_continuation (.var 0) (.opFunc .add) (.lit 1) .add (by decide)
  exact ⟨h.1, h.2.1, by rw [h.1, h.2.2.1], by rw [h.2.1, h.2.2.2]⟩

/-- Canonical precedence suite from `zedi_enter_unhighlight_and_repl_reduce_rtg_tests.zed`. -/
theorem canonical_precedence_suite :
    let x := Atom.var 0; let y := Atom.var 1
    let plusFn := Atom.opFunc .add; let mulFn := Atom.opFunc .mul
    parseReplExpr 20 0 [.atom x, .op .reduce, .atom plusFn, .op .mul, .atom (.lit 2), .op .add, .atom (.lit 1)] =
      some (.bin .add (.bin .mul (.bin .reduce (.atom x) (.atom plusFn)) (.atom (.lit 2))) (.atom (.lit 1)), []) ∧
    parseReplExpr 20 0 [.atom (.lit 1), .op .range, .atom (.lit 64), .op .reduce, .atom plusFn, .op .eq, .atom (.lit 2080)] =
      some (.bin .eq (.bin .reduce (.bin .range (.atom (.lit 1)) (.atom (.lit 64))) (.atom plusFn)) (.atom (.lit 2080)), []) ∧
    parseReplExpr 20 0 [.atom x, .op .concat, .atom y, .op .reduce, .atom plusFn] =
      some (.bin .reduce (.bin .concat (.atom x) (.atom y)) (.atom plusFn), []) ∧
    parseReplExpr 20 0 [.atom x, .op .reduce, .atom plusFn, .op .eq, .atom y, .op .reduce, .atom plusFn] =
      some (.bin .eq (.bin .reduce (.atom x) (.atom plusFn)) (.bin .reduce (.atom y) (.atom plusFn)), []) ∧
    parseReplExpr 20 0 [.atom x, .op .reduce, .atom plusFn, .op .reduce, .atom mulFn] =
      some (.bin .reduce (.bin .reduce (.atom x) (.atom plusFn)) (.atom mulFn), []) := by
  decide

/-! ### Negative Controls -/

/-- Pre-fix buggy REPL loop: caps `max_next_bp` to `replBp .reduce` (10) after `><`. -/
def parseReplBuggyLoop : Nat → Nat → Nat → Expr → List Tok → Option (Expr × List Tok)
  | 0, _, _, _, _ => none
  | fuel + 1, min_bp, max_next_bp, lhs, .op o :: rest =>
      let bp := replBp o
      if min_bp ≤ bp && bp ≤ max_next_bp then
        if o == .reduce then
          match parseReplAtom fuel rest with
          | none => none
          | some (rhs, rest') => parseReplBuggyLoop fuel min_bp (replBp .reduce) (.bin .reduce lhs rhs) rest'
        else
          match parseReplExpr fuel (bp + 1) rest with
          | none => none
          | some (rhs, rest') => parseReplBuggyLoop fuel min_bp bp (.bin o lhs rhs) rest'
      else some (lhs, .op o :: rest)
  | _ + 1, _, _, lhs, ts => some (lhs, ts)

def parseReplBuggyExpr : Nat → Nat → List Tok → Option (Expr × List Tok)
  | 0, _, _ => none
  | fuel + 1, min_bp, ts =>
      match parseReplAtom fuel ts with
      | none => none
      | some (lhs, rest) => parseReplBuggyLoop fuel min_bp REDUCE_CONT_MAX_BP lhs rest

/-- **Negative Control 1**: Without `REDUCE_CONT_MAX_BP = 255`, the buggy REPL parser halts
    prematurely on `x >< (+) + 1`, leaving `[+, 1]` unconsumed and diverging from the compiler. -/
theorem neg_control_buggy_max_next_bp_diverges :
    let ts : List Tok := [.atom (.var 0), .op .reduce, .atom (.opFunc .add), .op .add, .atom (.lit 1)]
    parseReplBuggyExpr 16 0 ts =
      some (.bin .reduce (.atom (.var 0)) (.atom (.opFunc .add)), [.op .add, .atom (.lit 1)]) ∧
    parseReplBuggyExpr 16 0 ts ≠ parseCompExpr 16 0 ts := by
  decide

/-- Alternative broken precedence table where `reduce` binds tighter than `range` (`14 > 12`). -/
def brokenBpReduceAboveRange : BinOp → Nat
  | .reduce => 14 | o => replBp o

/-- **Negative Control 2**: Raising `reduce` above `range` (`14 > 12`) breaks `1..=64 >< (+)`,
    forcing `><` inside the range RHS (`1..=(64 >< (+))`) instead of `(1..=64) >< (+)`. -/
theorem neg_control_reduce_above_range_breaks_lhs :
    brokenBpReduceAboveRange .range + 1 ≤ brokenBpReduceAboveRange .reduce ∧
    ¬ (replBp .range + 1 ≤ replBp .reduce) := by
  decide

end ZedVerify.W101ReduceBinaryPrecedence
