/-!
# ZedPL v0.9.1 Statement-List Grammar & `E_SYN_EMPTY_STMT` Rejection (W101)

Standalone, zero-trust Lean 4 proof (`Init` only; no Mathlib; fully machine-checked).
Verify: `lean --trust=0 -DwarningAsError=true verify/lean/W101_V091EmptyStmtRejection.lean`

Formalizes the ZedPL v0.9.1 statement-list grammar with `E_SYN_EMPTY_STMT` and proves:
1. Mutual round-trip completeness of the strict parser and global CFG unambiguity.
2. Universal fail-closed `E_SYN_EMPTY_STMT` rejection for every stray `;` (leading, mid-block,
   double `;;`) and every trailing `;` after any non-bound `if`/`for` statement.
3. Universal acceptance of value-producing `x = if ... { ... } else { ... };` and
   `x = for ... { ... };` bindings (and `E_SYN_MISSING_SEMI` when their `;` is omitted).
-/

namespace ZedVerify.W101_V091EmptyStmtRejection

/-! ## 1. Tokens, Diagnostics, AST, Canonical Yield & Fuel Depth -/

inductive Tok where
  | ident (id : Nat) | lit (n : Nat)
  | kwIf | kwElse | kwFor | kwIn | lbrace | rbrace | eq | semi
  deriving DecidableEq, Repr

inductive DiagCode where
  | E_SYN_EMPTY_STMT | E_SYN_MISSING_SEMI | E_SYN_UNEXPECTED_TOK | E_SYN_OUT_OF_FUEL
  deriving DecidableEq, Repr

inductive ParseRes (α : Type) where
  | ok (val : α) (rest : List Tok) | err (code : DiagCode)
  deriving DecidableEq, Repr

inductive Atom where
  | var (id : Nat) | num (n : Nat)
  deriving DecidableEq, Repr

mutual
  inductive Expr where
    | atom (a : Atom)
    | ifExpr (cond : Expr) (thenB : Block) (elseB : Block)
    | forExpr (var : Nat) (iter : Expr) (body : Block)
    deriving DecidableEq, Repr
  inductive ElseBranch where
    | noElse | elseBlock (b : Block) | elseIf (cond : Expr) (thenB : Block) (next : ElseBranch)
    deriving DecidableEq, Repr
  inductive Stmt where
    | bind (lhs : Nat) (rhs : Expr) | exprStmt (a : Atom)
    | nonBoundIf (cond : Expr) (thenB : Block) (elseB : ElseBranch)
    | nonBoundFor (var : Nat) (iter : Expr) (body : Block)
    deriving DecidableEq, Repr
  inductive StmtList where
    | nil | cons (head : Stmt) (tail : StmtList)
    deriving DecidableEq, Repr
  inductive Block where
    | mk (stmts : StmtList) (tail : Option Atom)
    deriving DecidableEq, Repr
end

def yieldAtom : Atom → List Tok | .var id => [.ident id] | .num n => [.lit n]

mutual
  def yieldExpr : Expr → List Tok
    | .atom a => yieldAtom a
    | .ifExpr c t e => .kwIf :: (yieldExpr c ++ (yieldBlock t ++ (.kwElse :: yieldBlock e)))
    | .forExpr v it b => .kwFor :: .ident v :: .kwIn :: (yieldExpr it ++ yieldBlock b)
  def yieldElse : ElseBranch → List Tok
    | .noElse => []
    | .elseBlock b => .kwElse :: yieldBlock b
    | .elseIf c t n => .kwElse :: .kwIf :: (yieldExpr c ++ (yieldBlock t ++ yieldElse n))
  def yieldStmt : Stmt → List Tok
    | .bind lhs rhs => .ident lhs :: .eq :: (yieldExpr rhs ++ [.semi])
    | .exprStmt a => yieldAtom a ++ [.semi]
    | .nonBoundIf c t e => .kwIf :: (yieldExpr c ++ (yieldBlock t ++ yieldElse e))
    | .nonBoundFor v it b => .kwFor :: .ident v :: .kwIn :: (yieldExpr it ++ yieldBlock b)
  def yieldStmtList : StmtList → List Tok
    | .nil => [] | .cons s ss => yieldStmt s ++ yieldStmtList ss
  def yieldBlockBody : Block → List Tok
    | .mk stmts none => yieldStmtList stmts | .mk stmts (some a) => yieldStmtList stmts ++ yieldAtom a
  def yieldBlock : Block → List Tok | b => .lbrace :: (yieldBlockBody b ++ [.rbrace])
end

mutual
  def depthExpr : Expr → Nat
    | .atom _ => 1
    | .ifExpr c t e => 1 + max (depthExpr c) (max (depthBlock t) (depthBlock e))
    | .forExpr _ it b => 1 + max (depthExpr it) (depthBlock b)
  def depthElse : ElseBranch → Nat
    | .noElse => 1 | .elseBlock b => 1 + depthBlock b
    | .elseIf c t n => 1 + max (depthExpr c) (max (depthBlock t) (depthElse n))
  def depthStmt : Stmt → Nat
    | .bind _ rhs => 1 + depthExpr rhs | .exprStmt _ => 1
    | .nonBoundIf c t e => 1 + max (depthExpr c) (max (depthBlock t) (depthElse e))
    | .nonBoundFor _ it b => 1 + max (depthExpr it) (depthBlock b)
  def depthStmtList : StmtList → Nat
    | .nil => 1 | .cons s ss => 1 + max (depthStmt s) (depthStmtList ss)
  def depthBlock : Block → Nat | .mk stmts _ => 1 + depthStmtList stmts
end

/-! ## 2. Strict Deterministic Parser (`E_SYN_EMPTY_STMT` on All Stray/Forbidden `;`) -/

mutual
  def parseExpr (fuel : Nat) (toks : List Tok) : ParseRes Expr := match fuel with
    | 0 => .err .E_SYN_OUT_OF_FUEL
    | f + 1 => match toks with
      | .ident id :: rest => .ok (.atom (.var id)) rest
      | .lit n :: rest => .ok (.atom (.num n)) rest
      | .kwIf :: rest => match parseExpr f rest with
        | .err e => .err e
        | .ok c r1 => match parseBlock f r1 with
          | .err e => .err e
          | .ok t (.kwElse :: r2) => match parseBlock f r2 with
            | .err e => .err e | .ok eb r3 => .ok (.ifExpr c t eb) r3
          | .ok _ _ => .err .E_SYN_UNEXPECTED_TOK
      | .kwFor :: .ident v :: .kwIn :: rest => match parseExpr f rest with
        | .err e => .err e
        | .ok it r1 => match parseBlock f r1 with
          | .err e => .err e | .ok b r2 => .ok (.forExpr v it b) r2
      | _ => .err .E_SYN_UNEXPECTED_TOK

  def parseElse (fuel : Nat) (toks : List Tok) : ParseRes ElseBranch := match fuel with
    | 0 => .err .E_SYN_OUT_OF_FUEL
    | f + 1 => match toks with
      | .kwElse :: .kwIf :: rest => match parseExpr f rest with
        | .err e => .err e
        | .ok c r1 => match parseBlock f r1 with
          | .err e => .err e
          | .ok t r2 => match parseElse f r2 with
            | .err e => .err e | .ok nx r3 => .ok (.elseIf c t nx) r3
      | .kwElse :: rest => match parseBlock f rest with
        | .err e => .err e | .ok b r1 => .ok (.elseBlock b) r1
      | rest => .ok .noElse rest

  def parseStmt (fuel : Nat) (toks : List Tok) : ParseRes Stmt := match fuel with
    | 0 => .err .E_SYN_OUT_OF_FUEL
    | f + 1 => match toks with
      | .semi :: _ => .err .E_SYN_EMPTY_STMT
      | .ident lhs :: .eq :: rest => match parseExpr f rest with
        | .err e => .err e
        | .ok rhs (.semi :: r1) => .ok (.bind lhs rhs) r1
        | .ok _ _ => .err .E_SYN_MISSING_SEMI
      | .ident id :: .semi :: rest => .ok (.exprStmt (.var id)) rest
      | .lit n :: .semi :: rest => .ok (.exprStmt (.num n)) rest
      | .kwIf :: rest => match parseExpr f rest with
        | .err e => .err e
        | .ok c r1 => match parseBlock f r1 with
          | .err e => .err e
          | .ok t r2 => match parseElse f r2 with
            | .err e => .err e | .ok eb r3 => .ok (.nonBoundIf c t eb) r3
      | .kwFor :: .ident v :: .kwIn :: rest => match parseExpr f rest with
        | .err e => .err e
        | .ok it r1 => match parseBlock f r1 with
          | .err e => .err e | .ok b r2 => .ok (.nonBoundFor v it b) r2
      | _ => .err .E_SYN_UNEXPECTED_TOK

  def parseStmtList (fuel : Nat) (toks : List Tok) : ParseRes StmtList := match fuel with
    | 0 => .err .E_SYN_OUT_OF_FUEL
    | f + 1 => match toks with
      | [] => .ok .nil []
      | .semi :: _ => .err .E_SYN_EMPTY_STMT
      | ts => match parseStmt f ts with
        | .err e => .err e
        | .ok s r1 => match parseStmtList f r1 with
          | .err e => .err e | .ok ss r2 => .ok (.cons s ss) r2

  def parseBlockBody (fuel : Nat) (toks : List Tok) : ParseRes Block := match fuel with
    | 0 => .err .E_SYN_OUT_OF_FUEL
    | f + 1 => match toks with
      | .rbrace :: rest => .ok (.mk .nil none) (.rbrace :: rest)
      | .semi :: _ => .err .E_SYN_EMPTY_STMT
      | .ident id :: .rbrace :: rest => .ok (.mk .nil (some (.var id))) (.rbrace :: rest)
      | .lit n :: .rbrace :: rest => .ok (.mk .nil (some (.num n))) (.rbrace :: rest)
      | ts => match parseStmt f ts with
        | .err e => .err e
        | .ok s r1 => match parseBlockBody f r1 with
          | .err e => .err e | .ok (.mk ss tail) r2 => .ok (.mk (.cons s ss) tail) r2

  def parseBlock (fuel : Nat) (toks : List Tok) : ParseRes Block := match fuel with
    | 0 => .err .E_SYN_OUT_OF_FUEL
    | f + 1 => match toks with
      | .lbrace :: rest => match parseBlockBody f rest with
        | .err e => .err e | .ok b (.rbrace :: r1) => .ok b r1 | .ok _ _ => .err .E_SYN_UNEXPECTED_TOK
      | _ => .err .E_SYN_UNEXPECTED_TOK
end

/-! ## 3. Boundary Predicates, Step Unfolding & Round-Trip Completeness -/

def NotElse : List Tok → Prop | .kwElse :: _ => False | _ => True

private theorem notElse_append_stmtList (sl : StmtList) (rest : List Tok) (h : NotElse rest) :
    NotElse (yieldStmtList sl ++ rest) := by
  cases sl with
  | nil => simpa [yieldStmtList] using h
  | cons s _ => cases s with
    | bind _ _ | nonBoundIf _ _ _ | nonBoundFor _ _ _ => simp [yieldStmtList, yieldStmt, NotElse]
    | exprStmt a => cases a <;> simp [yieldStmtList, yieldStmt, yieldAtom, NotElse]

private theorem notElse_blockBody (b : Block) (rest : List Tok) :
    NotElse (yieldBlockBody b ++ .rbrace :: rest) := by
  cases b with | mk stmts tail =>
  cases tail with
  | none => simpa [yieldBlockBody] using notElse_append_stmtList stmts (.rbrace :: rest) trivial
  | some a =>
    have hA : NotElse (yieldAtom a ++ .rbrace :: rest) := by cases a <;> simp [yieldAtom, NotElse]
    simpa [yieldBlockBody, List.append_assoc] using
      notElse_append_stmtList stmts (yieldAtom a ++ .rbrace :: rest) hA

private theorem parseStmtList_cons_stmt (f : Nat) (s : Stmt) (r : List Tok) :
    parseStmtList (f + 1) (yieldStmt s ++ r) =
      match parseStmt f (yieldStmt s ++ r) with
      | .err e => .err e
      | .ok s' r1 => match parseStmtList f r1 with
        | .err e => .err e | .ok ss r2 => .ok (.cons s' ss) r2 := by
  cases s with
  | bind _ _ | nonBoundIf _ _ _ | nonBoundFor _ _ _ => simp [yieldStmt, parseStmtList]
  | exprStmt a => cases a <;> simp [yieldStmt, yieldAtom, parseStmtList]

private theorem parseBlockBody_cons_stmt (f : Nat) (s : Stmt) (r : List Tok) :
    parseBlockBody (f + 1) (yieldStmt s ++ r) =
      match parseStmt f (yieldStmt s ++ r) with
      | .err e => .err e
      | .ok s' r1 => match parseBlockBody f r1 with
        | .err e => .err e | .ok (.mk ss tail) r2 => .ok (.mk (.cons s' ss) tail) r2 := by
  cases s with
  | bind _ _ | nonBoundIf _ _ _ | nonBoundFor _ _ _ => simp [yieldStmt, parseBlockBody]
  | exprStmt a => cases a <;> simp [yieldStmt, yieldAtom, parseBlockBody]

private theorem parseElse_elseBlock (f : Nat) (b : Block) (r : List Tok) :
    parseElse (f + 1) (.kwElse :: (yieldBlock b ++ r)) =
      match parseBlock f (yieldBlock b ++ r) with
      | .err e => .err e | .ok b' r1 => .ok (.elseBlock b') r1 := by simp [yieldBlock, parseElse]

mutual
  theorem roundtrip_expr (e : Expr) (rest : List Tok) (fuel : Nat) (hf : depthExpr e ≤ fuel) :
      parseExpr fuel (yieldExpr e ++ rest) = .ok e rest := by
    cases fuel with
    | zero => cases e <;> simp [depthExpr] at hf
    | succ f => cases e with
      | atom a => cases a <;> simp [yieldExpr, yieldAtom, parseExpr]
      | ifExpr c t eb =>
        simp only [depthExpr] at hf
        have ihc := roundtrip_expr c (yieldBlock t ++ (.kwElse :: (yieldBlock eb ++ rest))) f (by omega)
        have iht := roundtrip_block t (.kwElse :: (yieldBlock eb ++ rest)) f (by omega)
        have ihe := roundtrip_block eb rest f (by omega)
        simp [yieldExpr, List.append_assoc, parseExpr, ihc, iht, ihe]
      | forExpr _ it b =>
        simp only [depthExpr] at hf
        have ihi := roundtrip_expr it (yieldBlock b ++ rest) f (by omega)
        have ihb := roundtrip_block b rest f (by omega)
        simp [yieldExpr, List.append_assoc, parseExpr, ihi, ihb]

  theorem roundtrip_else (eb : ElseBranch) (rest : List Tok) (hRest : NotElse rest)
      (fuel : Nat) (hf : depthElse eb ≤ fuel) :
      parseElse fuel (yieldElse eb ++ rest) = .ok eb rest := by
    cases fuel with
    | zero => cases eb <;> simp [depthElse] at hf
    | succ f => cases eb with
      | noElse => cases rest with
        | nil => simp [yieldElse, parseElse]
        | cons t _ => cases t with
          | kwElse => cases hRest
          | ident _ | lit _ | kwIf | kwFor | kwIn | lbrace | rbrace | eq | semi =>
              simp [yieldElse, parseElse]
      | elseBlock b =>
        simp only [depthElse] at hf
        simp [yieldElse, parseElse_elseBlock, roundtrip_block b rest f (by omega)]
      | elseIf c t nx =>
        simp only [depthElse] at hf
        have ihc := roundtrip_expr c (yieldBlock t ++ (yieldElse nx ++ rest)) f (by omega)
        have iht := roundtrip_block t (yieldElse nx ++ rest) f (by omega)
        have ihn := roundtrip_else nx rest hRest f (by omega)
        simp [yieldElse, List.append_assoc, parseElse, ihc, iht, ihn]

  theorem roundtrip_stmt (s : Stmt) (rest : List Tok) (hRest : NotElse rest)
      (fuel : Nat) (hf : depthStmt s ≤ fuel) :
      parseStmt fuel (yieldStmt s ++ rest) = .ok s rest := by
    cases fuel with
    | zero => cases s <;> simp [depthStmt] at hf
    | succ f => cases s with
      | bind _ rhs =>
        simp only [depthStmt] at hf
        simp [yieldStmt, List.append_assoc, parseStmt, roundtrip_expr rhs (.semi :: rest) f (by omega)]
      | exprStmt a => cases a <;> simp [yieldStmt, yieldAtom, parseStmt]
      | nonBoundIf c t eb =>
        simp only [depthStmt] at hf
        have ihc := roundtrip_expr c (yieldBlock t ++ (yieldElse eb ++ rest)) f (by omega)
        have iht := roundtrip_block t (yieldElse eb ++ rest) f (by omega)
        have ihe := roundtrip_else eb rest hRest f (by omega)
        simp [yieldStmt, List.append_assoc, parseStmt, ihc, iht, ihe]
      | nonBoundFor _ it b =>
        simp only [depthStmt] at hf
        have ihi := roundtrip_expr it (yieldBlock b ++ rest) f (by omega)
        have ihb := roundtrip_block b rest f (by omega)
        simp [yieldStmt, List.append_assoc, parseStmt, ihi, ihb]

  theorem roundtrip_stmtList (sl : StmtList) (fuel : Nat) (hf : depthStmtList sl ≤ fuel) :
      parseStmtList fuel (yieldStmtList sl) = .ok sl [] := by
    cases fuel with
    | zero => cases sl <;> simp [depthStmtList] at hf
    | succ f => cases sl with
      | nil => simp [yieldStmtList, parseStmtList]
      | cons s ss =>
        simp only [depthStmtList] at hf
        have hne : NotElse (yieldStmtList ss) := by simpa using notElse_append_stmtList ss [] trivial
        have ihs := roundtrip_stmt s (yieldStmtList ss) hne f (by omega)
        have ihss := roundtrip_stmtList ss f (by omega)
        simp [yieldStmtList, parseStmtList_cons_stmt, ihs, ihss]

  theorem roundtrip_blockBody (stmts : StmtList) (tail : Option Atom) (rest : List Tok)
      (fuel : Nat) (hf : depthStmtList stmts ≤ fuel) :
      parseBlockBody fuel (yieldBlockBody (.mk stmts tail) ++ .rbrace :: rest) =
        .ok (.mk stmts tail) (.rbrace :: rest) := by
    cases fuel with
    | zero => cases stmts <;> simp [depthStmtList] at hf
    | succ f => cases stmts with
      | nil => cases tail with
        | none => simp [yieldBlockBody, yieldStmtList, parseBlockBody]
        | some a => cases a <;> simp [yieldBlockBody, yieldStmtList, yieldAtom, parseBlockBody]
      | cons s ss =>
        simp only [depthStmtList] at hf
        have hne := notElse_blockBody (.mk ss tail) rest
        have ihs := roundtrip_stmt s (yieldBlockBody (.mk ss tail) ++ .rbrace :: rest) hne f (by omega)
        have ihss := roundtrip_blockBody ss tail rest f (by omega)
        have hEq : yieldBlockBody (.mk (.cons s ss) tail) ++ .rbrace :: rest =
            yieldStmt s ++ (yieldBlockBody (.mk ss tail) ++ .rbrace :: rest) := by
          cases tail <;> simp [yieldBlockBody, yieldStmtList, List.append_assoc]
        rw [hEq, parseBlockBody_cons_stmt]; simp [ihs, ihss]

  theorem roundtrip_block (b : Block) (rest : List Tok) (fuel : Nat) (hf : depthBlock b ≤ fuel) :
      parseBlock fuel (yieldBlock b ++ rest) = .ok b rest := by
    cases fuel with
    | zero => cases b; simp [depthBlock] at hf
    | succ f => cases b with | mk stmts tail =>
      simp only [depthBlock] at hf
      simp [yieldBlock, List.append_assoc, parseBlock, roundtrip_blockBody stmts tail rest f (by omega)]
end

theorem stmtList_unambiguous {sl₁ sl₂ : StmtList}
    (h : yieldStmtList sl₁ = yieldStmtList sl₂) : sl₁ = sl₂ := by
  let fuel := max (depthStmtList sl₁) (depthStmtList sl₂)
  have h1 := roundtrip_stmtList sl₁ fuel (Nat.le_max_left _ _)
  have h2 := roundtrip_stmtList sl₂ fuel (Nat.le_max_right _ _)
  rw [h] at h1; rw [h1] at h2; injection h2

theorem block_unambiguous {b₁ b₂ : Block} (h : yieldBlock b₁ = yieldBlock b₂) : b₁ = b₂ := by
  let fuel := max (depthBlock b₁) (depthBlock b₂)
  have h1 := roundtrip_block b₁ [] fuel (Nat.le_max_left _ _)
  have h2 := roundtrip_block b₂ [] fuel (Nat.le_max_right _ _)
  rw [h] at h1; rw [h1] at h2; injection h2

/-! ## 4. Universal Fail-Closed `E_SYN_EMPTY_STMT` Rejection Theorems -/

theorem reject_stray_semi_top (fuel : Nat) (rest : List Tok) :
    parseStmtList (fuel + 1) (.semi :: rest) = .err .E_SYN_EMPTY_STMT := rfl

theorem reject_stray_semi_block_start (fuel : Nat) (rest : List Tok) :
    parseBlock (fuel + 2) (.lbrace :: .semi :: rest) = .err .E_SYN_EMPTY_STMT := rfl

theorem reject_stray_semi_after_prefix (sl : StmtList) (rest : List Tok)
    (fuel : Nat) (hf : depthStmtList sl ≤ fuel) :
    parseStmtList fuel (yieldStmtList sl ++ .semi :: rest) = .err .E_SYN_EMPTY_STMT := by
  cases fuel with
  | zero => cases sl <;> simp [depthStmtList] at hf
  | succ f => cases sl with
    | nil => simp [yieldStmtList, parseStmtList]
    | cons s ss =>
      simp only [depthStmtList] at hf
      have hne := notElse_append_stmtList ss (.semi :: rest) trivial
      have hStep := roundtrip_stmt s (yieldStmtList ss ++ .semi :: rest) hne f (by omega)
      have hRec := reject_stray_semi_after_prefix ss rest f (by omega)
      simp [yieldStmtList, List.append_assoc, parseStmtList_cons_stmt, hStep, hRec]

private theorem reject_stray_semi_blockBody (sl : StmtList) (rest : List Tok)
    (fuel : Nat) (hf : depthStmtList sl ≤ fuel) :
    parseBlockBody fuel (yieldStmtList sl ++ .semi :: rest) = .err .E_SYN_EMPTY_STMT := by
  cases fuel with
  | zero => cases sl <;> simp [depthStmtList] at hf
  | succ f => cases sl with
    | nil => simp [yieldStmtList, parseBlockBody]
    | cons s ss =>
      simp only [depthStmtList] at hf
      have hne := notElse_append_stmtList ss (.semi :: rest) trivial
      have hStep := roundtrip_stmt s (yieldStmtList ss ++ .semi :: rest) hne f (by omega)
      have hRec := reject_stray_semi_blockBody ss rest f (by omega)
      simp [yieldStmtList, List.append_assoc, parseBlockBody_cons_stmt, hStep, hRec]

theorem reject_stray_semi_in_block (sl : StmtList) (rest : List Tok) (fuel : Nat)
    (hf : depthStmtList sl ≤ fuel) :
    parseBlock (fuel + 1) (.lbrace :: (yieldStmtList sl ++ .semi :: rest)) = .err .E_SYN_EMPTY_STMT := by
  simp [parseBlock, reject_stray_semi_blockBody sl rest fuel hf]

/-- Every trailing `;` after ANY non-bound `if` statement fails closed with `E_SYN_EMPTY_STMT`. -/
theorem reject_trailing_semi_nonbound_if (c : Expr) (t : Block) (eb : ElseBranch) (rest : List Tok)
    (fuel : Nat) (hf : depthStmtList (.cons (.nonBoundIf c t eb) .nil) ≤ fuel) :
    parseStmtList fuel (yieldStmt (.nonBoundIf c t eb) ++ .semi :: rest) = .err .E_SYN_EMPTY_STMT := by
  simpa [yieldStmtList, List.append_nil] using
    reject_stray_semi_after_prefix (.cons (.nonBoundIf c t eb) .nil) rest fuel hf

theorem reject_trailing_semi_nonbound_if_in_block (c : Expr) (t : Block) (eb : ElseBranch)
    (rest : List Tok) (fuel : Nat) (hf : depthStmtList (.cons (.nonBoundIf c t eb) .nil) ≤ fuel) :
    parseBlock (fuel + 1) (.lbrace :: (yieldStmt (.nonBoundIf c t eb) ++ .semi :: rest)) =
      .err .E_SYN_EMPTY_STMT := by
  simpa [yieldStmtList, List.append_nil] using
    reject_stray_semi_in_block (.cons (.nonBoundIf c t eb) .nil) rest fuel hf

/-- Every trailing `;` after ANY non-bound `for` statement fails closed with `E_SYN_EMPTY_STMT`. -/
theorem reject_trailing_semi_nonbound_for (v : Nat) (it : Expr) (b : Block) (rest : List Tok)
    (fuel : Nat) (hf : depthStmtList (.cons (.nonBoundFor v it b) .nil) ≤ fuel) :
    parseStmtList fuel (yieldStmt (.nonBoundFor v it b) ++ .semi :: rest) = .err .E_SYN_EMPTY_STMT := by
  simpa [yieldStmtList, List.append_nil] using
    reject_stray_semi_after_prefix (.cons (.nonBoundFor v it b) .nil) rest fuel hf

theorem reject_trailing_semi_nonbound_for_in_block (v : Nat) (it : Expr) (b : Block)
    (rest : List Tok) (fuel : Nat) (hf : depthStmtList (.cons (.nonBoundFor v it b) .nil) ≤ fuel) :
    parseBlock (fuel + 1) (.lbrace :: (yieldStmt (.nonBoundFor v it b) ++ .semi :: rest)) =
      .err .E_SYN_EMPTY_STMT := by
  simpa [yieldStmtList, List.append_nil] using
    reject_stray_semi_in_block (.cons (.nonBoundFor v it b) .nil) rest fuel hf

/-- Double semicolon after any binding (`x = e;;`) fails closed with `E_SYN_EMPTY_STMT`. -/
theorem reject_double_semi_after_bind (lhs : Nat) (rhs : Expr) (rest : List Tok) (fuel : Nat)
    (hf : depthStmtList (.cons (.bind lhs rhs) .nil) ≤ fuel) :
    parseStmtList fuel (yieldStmt (.bind lhs rhs) ++ .semi :: rest) = .err .E_SYN_EMPTY_STMT := by
  simpa [yieldStmtList, List.append_nil] using
    reject_stray_semi_after_prefix (.cons (.bind lhs rhs) .nil) rest fuel hf

/-! ## 5. Acceptance of Value-Producing `x = if ... {};` & `x = for ... {};` Bindings -/

/-- Value-producing `x = if cond { ... } else { ... };` bindings remain accepted. -/
theorem accept_bound_if_stmt (lhs : Nat) (c : Expr) (t eb : Block) (fuel : Nat)
    (hf : depthStmtList (.cons (.bind lhs (.ifExpr c t eb)) .nil) ≤ fuel) :
    parseStmtList fuel (yieldStmt (.bind lhs (.ifExpr c t eb))) =
      .ok (.cons (.bind lhs (.ifExpr c t eb)) .nil) [] := by
  simpa [yieldStmtList, List.append_nil] using
    roundtrip_stmtList (.cons (.bind lhs (.ifExpr c t eb)) .nil) fuel hf

/-- Value-producing `x = for v in iter { ... };` bindings remain accepted. -/
theorem accept_bound_for_stmt (lhs v : Nat) (it : Expr) (b : Block) (fuel : Nat)
    (hf : depthStmtList (.cons (.bind lhs (.forExpr v it b)) .nil) ≤ fuel) :
    parseStmtList fuel (yieldStmt (.bind lhs (.forExpr v it b))) =
      .ok (.cons (.bind lhs (.forExpr v it b)) .nil) [] := by
  simpa [yieldStmtList, List.append_nil] using
    roundtrip_stmtList (.cons (.bind lhs (.forExpr v it b)) .nil) fuel hf

/-- Value-producing `x = if cond { ... } else { ... };` inside a block remains accepted. -/
theorem accept_bound_if_in_block (lhs : Nat) (c : Expr) (t eb : Block) (tail : Option Atom)
    (fuel : Nat) (hf : depthBlock (.mk (.cons (.bind lhs (.ifExpr c t eb)) .nil) tail) ≤ fuel) :
    parseBlock fuel (yieldBlock (.mk (.cons (.bind lhs (.ifExpr c t eb)) .nil) tail)) =
      .ok (.mk (.cons (.bind lhs (.ifExpr c t eb)) .nil) tail) [] := by
  simpa [List.append_nil] using
    roundtrip_block (.mk (.cons (.bind lhs (.ifExpr c t eb)) .nil) tail) [] fuel hf

/-- Omitting the mandatory `;` on any binding (`x = if ...`, `x = for ...`) yields `E_SYN_MISSING_SEMI`. -/
theorem reject_bind_missing_semi (lhs : Nat) (rhs : Expr) (rest : List Tok)
    (hNoSemi : ∀ r, rest ≠ .semi :: r) (fuel : Nat) (hf : depthExpr rhs ≤ fuel) :
    parseStmt (fuel + 1) (.ident lhs :: .eq :: (yieldExpr rhs ++ rest)) = .err .E_SYN_MISSING_SEMI := by
  have ih := roundtrip_expr rhs rest fuel hf
  simp only [parseStmt, ih]

/-! ## 6. Concrete Grounded Witnesses (`x = if c {} else {};` vs `if c {};` / `for i in xs {};`) -/

private def emptyBlk : Block := .mk .nil none

theorem witness_accept_bound_if_empty :
    parseStmtList 10
      [.ident 0, .eq, .kwIf, .ident 1, .lbrace, .rbrace, .kwElse, .lbrace, .rbrace, .semi] =
      .ok (.cons (.bind 0 (.ifExpr (.atom (.var 1)) emptyBlk emptyBlk)) .nil) [] := rfl
theorem witness_reject_nonbound_if_semi :
    parseStmtList 10 [.kwIf, .ident 1, .lbrace, .rbrace, .semi] = .err .E_SYN_EMPTY_STMT := rfl
theorem witness_reject_nonbound_for_semi :
    parseStmtList 10 [.kwFor, .ident 2, .kwIn, .ident 3, .lbrace, .rbrace, .semi] =
      .err .E_SYN_EMPTY_STMT := rfl
theorem witness_reject_stray_semi_block :
    parseBlock 10 [.lbrace, .semi, .rbrace] = .err .E_SYN_EMPTY_STMT := rfl

end ZedVerify.W101_V091EmptyStmtRejection
