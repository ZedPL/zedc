/-
  Zero-Trust Lean 4.36.0 Formal Soundness & Complexity Proofs (#443 — CLAUDE_AUDIT S45 + S46):
  Cached Primary Expression Parsing (`Parser.parsed_primary`), Exact AST & Diagnostics
  Equivalence on All Token Streams (Valid, Malformed, and Truncated), Linear Token-Visit
  Complexity Eliminating `2^d` Exponential Re-Parsing on Nested `if`/`for`, and `S46`
  Optional-Semicolon Continuation Disambiguation for `{ `(`, `[`, `-` }`.
  Repository: ZedPL/zedc | Module: verify/lean/SyntaxS45CachedPrimaryLinearParseSound.lean
  Self-contained (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`).
-/

namespace SyntaxS45CachedPrimaryLinearParseSound

/-! ## 1. Token Alphabet, Diagnostics, AST, and Primary Cache -/

/-- Core token alphabet covering braced `if`/`for` blocks, binary operators,
    and postfix calls, field accesses, and index expressions. -/
inductive Tok where
  | kwIf
  | kwElse
  | kwFor
  | kwIn
  | ident (n : Nat)
  | lit (v : Nat)
  | lBrace
  | rBrace
  | lParen
  | rParen
  | lBracket
  | rBracket
  | semi
  | dot
  | plus
  | minus
  | star
  | eqEq
  deriving DecidableEq

/-- Binary operators supported in expression continuations. -/
inductive BinOp where
  | add
  | sub
  | mul
  | eq
  deriving DecidableEq

/-- Parser diagnostics, including the `S46` missing-semicolon disambiguation warning. -/
inductive Diag where
  | expectedExpr (pos : Nat)
  | expectedToken (pos : Nat) (expected : Tok)
  | s46MissingSemiWarning (pos : Nat) (tok : Tok)
  deriving DecidableEq

mutual
  /-- AST expressions including nested `if`/`for` blocks, binary operators,
      and postfix calls, field accesses, and index operations. -/
  inductive Expr where
    | lit (v : Nat)
    | var (n : Nat)
    | group (inner : Expr)
    | ifExpr (cond : Expr) (thenItems : BlockItems) (elseItems : ElseOpt)
    | forExpr (binder : Nat) (dom : Expr) (bodyItems : BlockItems)
    | call (callee : Expr) (arg : Expr)
    | field (target : Expr) (name : Nat)
    | index (target : Expr) (idx : Expr)
    | binop (op : BinOp) (lhs rhs : Expr)
    | error
    deriving DecidableEq

  /-- A statement or trailing value expression inside a `{ ... }` block. -/
  inductive BlockItem where
    | stmt (e : Expr)
    | tail (e : Expr)
    deriving DecidableEq

  /-- Linked list of block items inside a block body. -/
  inductive BlockItems where
    | nil
    | cons (hd : BlockItem) (tl : BlockItems)
    deriving DecidableEq

  /-- Optional `else` block branch for `if` expressions. -/
  inductive ElseOpt where
    | noElse
    | withElse (items : BlockItems)
    deriving DecidableEq
end

/-- Cached primary expression entry stored in `Parser.parsed_primary` when
    `try_parse_opt_semi_ctrl` backtracks to full expression parsing. -/
structure PrimaryCache where
  startPos : Nat
  expr : Expr
  endPos : Nat
  diags : List Diag
  deriving DecidableEq

/-- Projection of `PrimaryCache` to the canonical `Option (Nat × Expr)` pair. -/
def PrimaryCache.toPair (c : Option PrimaryCache) : Option (Nat × Expr) :=
  c.map fun entry => (entry.startPos, entry.expr)

/-- Instrumented parse result tracking AST value, end cursor, diagnostics,
    total parser steps, and the list of freshly parsed primary start positions. -/
structure ParseRes (α : Type) where
  val : α
  endPos : Nat
  diags : List Diag
  steps : Nat
  freshStarts : List Nat
  deriving DecidableEq

/-- Exact semantic equivalence of two parse results (ignoring step counts and visit logs). -/
def ParseRes.equiv {α : Type} (a b : ParseRes α) : Prop :=
  a.val = b.val ∧ a.endPos = b.endPos ∧ a.diags = b.diags

/-! ## 2. Token Classification & S46 Continuation Predicates -/

/-- Maps a token to a binary operator if it is one. -/
def tokToBinOp : Tok → Option BinOp
  | .plus => some .add
  | .minus => some .sub
  | .star => some .mul
  | .eqEq => some .eq
  | _ => none

/-- Reports whether a token can continue a preceding expression via postfix or infix syntax.
    Mirrors former helper is_expr_continuation_tok (refactored/removed from `zed/selfhost/syntax/parser/stmt.zed`). -/
def isExprContinuationTok : Tok → Bool
  | .lParen | .lBracket | .dot | .plus | .minus | .star | .eqEq => true
  | _ => false

/-- Reports whether a token can legally begin a new standalone expression statement
    (including parenthesized expressions, array literals `[...]`, and unary negation `-x`). -/
def canStartExprStmt : Tok → Bool
  | .lit _ | .ident _ | .kwIf | .kwFor | .lParen | .lBracket | .minus => true
  | _ => false

/-- The exact `S46` ambiguous continuation set `{ `(`, `[`, `-` }`. -/
def isAmbiguousS46Tok : Tok → Bool
  | .lParen | .lBracket | .minus => true
  | _ => false

/-- Reports whether an expression is a braced `if` or `for` eligible for optional `;`. -/
def isOptSemiCtrlExpr : Expr → Bool
  | .ifExpr _ _ _ | .forExpr _ _ _ => true
  | _ => false

/-- Returns the `S46` warning diagnostic list when backtracking across an ambiguous token. -/
def s46WarnDiags (pos : Nat) (toks : List Tok) : List Diag :=
  match toks[pos]? with
  | some t => if isAmbiguousS46Tok t then [.s46MissingSemiWarning pos t] else []
  | none => []

/-- Helper to check whether the token at `pos` equals `t`. -/
def peekIs (toks : List Tok) (pos : Nat) (t : Tok) : Bool :=
  toks[pos]? == some t

/-- Helper to check whether `pos` is at `}` or EOF. -/
def atBlockEnd (toks : List Tok) (pos : Nat) : Bool :=
  match toks[pos]? with
  | none => true
  | some .rBrace => true
  | some _ => false

/-! ## 3. Uncached Backtracking Parser (`parseUncached`) -/

mutual
  /-- Uncached primary expression parser (no `parsed_primary` cache). -/
  def parsePrimaryUncached : Nat → List Tok → Nat → ParseRes Expr
    | 0, _, pos => ⟨.error, pos, [.expectedExpr pos], 1, []⟩
    | fuel + 1, toks, pos =>
      match toks[pos]? with
      | some (.lit v) => ⟨.lit v, pos + 1, [], 1, [pos]⟩
      | some (.ident n) => ⟨.var n, pos + 1, [], 1, [pos]⟩
      | some .lParen =>
        let r1 := parsePrimaryUncached fuel toks (pos + 1)
        let r2 := parsePostfixUncached fuel toks r1.endPos r1.val
        let r3 := parseBinopUncached fuel toks r2.endPos r2.val
        let ds := r1.diags ++ r2.diags ++ r3.diags
        let st := 1 + r1.steps + r2.steps + r3.steps
        let fs := pos :: (r1.freshStarts ++ r2.freshStarts ++ r3.freshStarts)
        if peekIs toks r3.endPos .rParen then
          ⟨.group r3.val, r3.endPos + 1, ds, st, fs⟩
        else
          ⟨.group r3.val, r3.endPos, ds ++ [Diag.expectedToken r3.endPos .rParen], st, fs⟩
      | some .kwIf =>
        let rc := parsePrimaryUncached fuel toks (pos + 1)
        if peekIs toks rc.endPos .lBrace then
          let rt := parseBlockUncached fuel toks (rc.endPos + 1)
          let (pAfterThen, dThenClose) :=
            if peekIs toks rt.endPos .rBrace then (rt.endPos + 1, [])
            else (rt.endPos, [Diag.expectedToken rt.endPos .rBrace])
          if peekIs toks pAfterThen .kwElse && peekIs toks (pAfterThen + 1) .lBrace then
            let re := parseBlockUncached fuel toks (pAfterThen + 2)
            let (pEnd, dElseClose) :=
              if peekIs toks re.endPos .rBrace then (re.endPos + 1, [])
              else (re.endPos, [Diag.expectedToken re.endPos .rBrace])
            ⟨.ifExpr rc.val rt.val (.withElse re.val), pEnd,
              rc.diags ++ rt.diags ++ dThenClose ++ re.diags ++ dElseClose,
              1 + rc.steps + rt.steps + re.steps,
              pos :: (rc.freshStarts ++ rt.freshStarts ++ re.freshStarts)⟩
          else
            ⟨.ifExpr rc.val rt.val .noElse, pAfterThen,
              rc.diags ++ rt.diags ++ dThenClose,
              1 + rc.steps + rt.steps,
              pos :: (rc.freshStarts ++ rt.freshStarts)⟩
        else
          ⟨.ifExpr rc.val .nil .noElse, rc.endPos,
            rc.diags ++ [Diag.expectedToken rc.endPos .lBrace],
            1 + rc.steps, pos :: rc.freshStarts⟩
      | some .kwFor =>
        let (binder, p1, d1) :=
          match toks[pos + 1]? with
          | some (.ident n) => (n, pos + 2, [])
          | _ => (0, pos + 1, [Diag.expectedToken (pos + 1) (.ident 0)])
        let (p2, d2) :=
          if peekIs toks p1 .kwIn then (p1 + 1, [])
          else (p1, [Diag.expectedToken p1 .kwIn])
        let rd := parsePrimaryUncached fuel toks p2
        if peekIs toks rd.endPos .lBrace then
          let rb := parseBlockUncached fuel toks (rd.endPos + 1)
          let (pEnd, dClose) :=
            if peekIs toks rb.endPos .rBrace then (rb.endPos + 1, [])
            else (rb.endPos, [Diag.expectedToken rb.endPos .rBrace])
          ⟨.forExpr binder rd.val rb.val, pEnd,
            d1 ++ d2 ++ rd.diags ++ rb.diags ++ dClose,
            1 + rd.steps + rb.steps,
            pos :: (rd.freshStarts ++ rb.freshStarts)⟩
        else
          ⟨.forExpr binder rd.val .nil, rd.endPos,
            d1 ++ d2 ++ rd.diags ++ [Diag.expectedToken rd.endPos .lBrace],
            1 + rd.steps, pos :: rd.freshStarts⟩
      | _ => ⟨.error, pos, [.expectedExpr pos], 1, []⟩

  /-- Uncached postfix chain parser: calls `(arg)`, fields `.ident`, indices `[idx]`. -/
  def parsePostfixUncached : Nat → List Tok → Nat → Expr → ParseRes Expr
    | 0, _, pos, lhs => ⟨lhs, pos, [], 1, []⟩
    | fuel + 1, toks, pos, lhs =>
      match toks[pos]? with
      | some .lParen =>
        let a1 := parsePrimaryUncached fuel toks (pos + 1)
        let a2 := parsePostfixUncached fuel toks a1.endPos a1.val
        let a3 := parseBinopUncached fuel toks a2.endPos a2.val
        let (pNext, dClose) :=
          if peekIs toks a3.endPos .rParen then (a3.endPos + 1, [])
          else (a3.endPos, [Diag.expectedToken a3.endPos .rParen])
        let rest := parsePostfixUncached fuel toks pNext (.call lhs a3.val)
        ⟨rest.val, rest.endPos,
          a1.diags ++ a2.diags ++ a3.diags ++ dClose ++ rest.diags,
          1 + a1.steps + a2.steps + a3.steps + rest.steps,
          a1.freshStarts ++ a2.freshStarts ++ a3.freshStarts ++ rest.freshStarts⟩
      | some .lBracket =>
        let a1 := parsePrimaryUncached fuel toks (pos + 1)
        let a2 := parsePostfixUncached fuel toks a1.endPos a1.val
        let a3 := parseBinopUncached fuel toks a2.endPos a2.val
        let (pNext, dClose) :=
          if peekIs toks a3.endPos .rBracket then (a3.endPos + 1, [])
          else (a3.endPos, [Diag.expectedToken a3.endPos .rBracket])
        let rest := parsePostfixUncached fuel toks pNext (.index lhs a3.val)
        ⟨rest.val, rest.endPos,
          a1.diags ++ a2.diags ++ a3.diags ++ dClose ++ rest.diags,
          1 + a1.steps + a2.steps + a3.steps + rest.steps,
          a1.freshStarts ++ a2.freshStarts ++ a3.freshStarts ++ rest.freshStarts⟩
      | some .dot =>
        match toks[pos + 1]? with
        | some (.ident n) =>
          let rest := parsePostfixUncached fuel toks (pos + 2) (.field lhs n)
          ⟨rest.val, rest.endPos, rest.diags, 1 + rest.steps, rest.freshStarts⟩
        | _ =>
          let rest := parsePostfixUncached fuel toks (pos + 1) (.field lhs 0)
          ⟨rest.val, rest.endPos,
            [Diag.expectedToken (pos + 1) (.ident 0)] ++ rest.diags,
            1 + rest.steps, rest.freshStarts⟩
      | _ => ⟨lhs, pos, [], 1, []⟩

  /-- Uncached left-associative binary operator loop. -/
  def parseBinopUncached : Nat → List Tok → Nat → Expr → ParseRes Expr
    | 0, _, pos, lhs => ⟨lhs, pos, [], 1, []⟩
    | fuel + 1, toks, pos, lhs =>
      match toks[pos]?.bind tokToBinOp with
      | some op =>
        let r1 := parsePrimaryUncached fuel toks (pos + 1)
        let r2 := parsePostfixUncached fuel toks r1.endPos r1.val
        let rest := parseBinopUncached fuel toks r2.endPos (.binop op lhs r2.val)
        ⟨rest.val, rest.endPos,
          r1.diags ++ r2.diags ++ rest.diags,
          1 + r1.steps + r2.steps + rest.steps,
          r1.freshStarts ++ r2.freshStarts ++ rest.freshStarts⟩
      | none => ⟨lhs, pos, [], 1, []⟩

  /-- Uncached block item parser: runs `try_parse_opt_semi_ctrl` on `if`/`for`,
      and on continuation-token failure BACKTRACKS and re-parses the primary from `pos`. -/
  def parseBlockItemUncached : Nat → List Tok → Nat → ParseRes BlockItem
    | 0, _, pos => ⟨.stmt .error, pos, [.expectedExpr pos], 1, []⟩
    | fuel + 1, toks, pos =>
      if peekIs toks pos .kwIf || peekIs toks pos .kwFor then
        let rp := parsePrimaryUncached fuel toks pos
        if isOptSemiCtrlExpr rp.val then
          if peekIs toks rp.endPos .semi then
            ⟨.stmt rp.val, rp.endPos + 1, rp.diags, 1 + rp.steps, rp.freshStarts⟩
          else if atBlockEnd toks rp.endPos then
            ⟨.tail rp.val, rp.endPos, rp.diags, 1 + rp.steps, rp.freshStarts⟩
          else
            match toks[rp.endPos]? with
            | some t =>
              if !isExprContinuationTok t then
                ⟨.stmt rp.val, rp.endPos, rp.diags, 1 + rp.steps, rp.freshStarts⟩
              else
                -- Backtrack to `pos` and RE-PARSE primary from scratch (exponential on nested `if`).
                let warn := s46WarnDiags rp.endPos toks
                let r1 := parsePrimaryUncached fuel toks pos
                let r2 := parsePostfixUncached fuel toks r1.endPos r1.val
                let r3 := parseBinopUncached fuel toks r2.endPos r2.val
                let ds := warn ++ r1.diags ++ r2.diags ++ r3.diags
                let st := 1 + rp.steps + 1 + r1.steps + r2.steps + r3.steps
                let fs := rp.freshStarts ++ r1.freshStarts ++ r2.freshStarts ++ r3.freshStarts
                if peekIs toks r3.endPos .semi then
                  ⟨.stmt r3.val, r3.endPos + 1, ds, st, fs⟩
                else if atBlockEnd toks r3.endPos then
                  ⟨.tail r3.val, r3.endPos, ds, st, fs⟩
                else
                  ⟨.stmt r3.val, r3.endPos, ds ++ [Diag.expectedToken r3.endPos .semi], st, fs⟩
            | none => ⟨.tail rp.val, rp.endPos, rp.diags, 1 + rp.steps, rp.freshStarts⟩
        else
          -- Non-opt-semi control expr (or fuel=0): backtrack and re-parse from `pos`.
          let r1 := parsePrimaryUncached fuel toks pos
          let r2 := parsePostfixUncached fuel toks r1.endPos r1.val
          let r3 := parseBinopUncached fuel toks r2.endPos r2.val
          let ds := r1.diags ++ r2.diags ++ r3.diags
          let st := 1 + rp.steps + 1 + r1.steps + r2.steps + r3.steps
          let fs := rp.freshStarts ++ r1.freshStarts ++ r2.freshStarts ++ r3.freshStarts
          if peekIs toks r3.endPos .semi then
            ⟨.stmt r3.val, r3.endPos + 1, ds, st, fs⟩
          else if atBlockEnd toks r3.endPos then
            ⟨.tail r3.val, r3.endPos, ds, st, fs⟩
          else if r3.endPos == pos then
            ⟨.stmt r3.val, pos + 1, ds ++ [Diag.expectedToken pos .semi], st + 1, fs⟩
          else
            ⟨.stmt r3.val, r3.endPos, ds ++ [Diag.expectedToken r3.endPos .semi], st, fs⟩
      else
        let r1 := parsePrimaryUncached fuel toks pos
        let r2 := parsePostfixUncached fuel toks r1.endPos r1.val
        let r3 := parseBinopUncached fuel toks r2.endPos r2.val
        let ds := r1.diags ++ r2.diags ++ r3.diags
        let st := 1 + 1 + r1.steps + r2.steps + r3.steps
        let fs := r1.freshStarts ++ r2.freshStarts ++ r3.freshStarts
        if peekIs toks r3.endPos .semi then
          ⟨.stmt r3.val, r3.endPos + 1, ds, st, fs⟩
        else if atBlockEnd toks r3.endPos then
          ⟨.tail r3.val, r3.endPos, ds, st, fs⟩
        else if r3.endPos == pos then
          ⟨.stmt r3.val, pos + 1, ds ++ [Diag.expectedToken pos .semi], st + 1, fs⟩
        else
          ⟨.stmt r3.val, r3.endPos, ds ++ [Diag.expectedToken r3.endPos .semi], st, fs⟩

  /-- Uncached block parser looping over items until `}` or EOF. -/
  def parseBlockUncached : Nat → List Tok → Nat → ParseRes BlockItems
    | 0, _, pos => ⟨.nil, pos, [], 1, []⟩
    | fuel + 1, toks, pos =>
      if atBlockEnd toks pos then
        ⟨.nil, pos, [], 1, []⟩
      else
        let ri := parseBlockItemUncached fuel toks pos
        if ri.endPos ≤ pos then
          ⟨.cons ri.val .nil, ri.endPos, ri.diags, 1 + ri.steps, ri.freshStarts⟩
        else
          let rest := parseBlockUncached fuel toks ri.endPos
          ⟨.cons ri.val rest.val, rest.endPos,
            ri.diags ++ rest.diags,
            1 + ri.steps + rest.steps,
            ri.freshStarts ++ rest.freshStarts⟩
end

/-- Uncached expression entry point (`parsePrimary` + `parsePostfix` + `parseBinop`). -/
def parseExprUncached (fuel : Nat) (toks : List Tok) (pos : Nat) : ParseRes Expr :=
  let r1 := parsePrimaryUncached fuel toks pos
  let r2 := parsePostfixUncached fuel toks r1.endPos r1.val
  let r3 := parseBinopUncached fuel toks r2.endPos r2.val
  ⟨r3.val, r3.endPos, r1.diags ++ r2.diags ++ r3.diags,
    1 + r1.steps + r2.steps + r3.steps,
    r1.freshStarts ++ r2.freshStarts ++ r3.freshStarts⟩

/-- Top-level uncached block parser for any token stream. -/
def parseUncached (toks : List Tok) : ParseRes BlockItems :=
  parseBlockUncached (3 * toks.length + 4) toks 0

/-! ## 4. Cached Linear-Time Parser (`parseCached` with `Parser.parsed_primary`) -/

mutual
  /-- Cached primary expression parser carrying `parsed_primary : Option PrimaryCache`.
      On a cache hit at `entry.startPos == pos`, returns the cached `(expr, endPos, diags)`
      in 1 step with 0 fresh primary visits. -/
  def parsePrimaryCached : Nat → List Tok → Nat → Option PrimaryCache → ParseRes Expr
    | fuel, toks, pos, some entry =>
      if entry.startPos == pos then
        ⟨entry.expr, entry.endPos, entry.diags, 1, []⟩
      else
        parsePrimaryCachedFresh fuel toks pos
    | 0, _, pos, none => ⟨.error, pos, [.expectedExpr pos], 1, []⟩
    | fuel + 1, toks, pos, none =>
      match toks[pos]? with
      | some (.lit v) => ⟨.lit v, pos + 1, [], 1, [pos]⟩
      | some (.ident n) => ⟨.var n, pos + 1, [], 1, [pos]⟩
      | some .lParen =>
        let r1 := parsePrimaryCached fuel toks (pos + 1) none
        let r2 := parsePostfixCached fuel toks r1.endPos r1.val
        let r3 := parseBinopCached fuel toks r2.endPos r2.val
        let ds := r1.diags ++ r2.diags ++ r3.diags
        let st := 1 + r1.steps + r2.steps + r3.steps
        let fs := pos :: (r1.freshStarts ++ r2.freshStarts ++ r3.freshStarts)
        if peekIs toks r3.endPos .rParen then
          ⟨.group r3.val, r3.endPos + 1, ds, st, fs⟩
        else
          ⟨.group r3.val, r3.endPos, ds ++ [Diag.expectedToken r3.endPos .rParen], st, fs⟩
      | some .kwIf =>
        let rc := parsePrimaryCached fuel toks (pos + 1) none
        if peekIs toks rc.endPos .lBrace then
          let rt := parseBlockCached fuel toks (rc.endPos + 1)
          let (pAfterThen, dThenClose) :=
            if peekIs toks rt.endPos .rBrace then (rt.endPos + 1, [])
            else (rt.endPos, [Diag.expectedToken rt.endPos .rBrace])
          if peekIs toks pAfterThen .kwElse && peekIs toks (pAfterThen + 1) .lBrace then
            let re := parseBlockCached fuel toks (pAfterThen + 2)
            let (pEnd, dElseClose) :=
              if peekIs toks re.endPos .rBrace then (re.endPos + 1, [])
              else (re.endPos, [Diag.expectedToken re.endPos .rBrace])
            ⟨.ifExpr rc.val rt.val (.withElse re.val), pEnd,
              rc.diags ++ rt.diags ++ dThenClose ++ re.diags ++ dElseClose,
              1 + rc.steps + rt.steps + re.steps,
              pos :: (rc.freshStarts ++ rt.freshStarts ++ re.freshStarts)⟩
          else
            ⟨.ifExpr rc.val rt.val .noElse, pAfterThen,
              rc.diags ++ rt.diags ++ dThenClose,
              1 + rc.steps + rt.steps,
              pos :: (rc.freshStarts ++ rt.freshStarts)⟩
        else
          ⟨.ifExpr rc.val .nil .noElse, rc.endPos,
            rc.diags ++ [Diag.expectedToken rc.endPos .lBrace],
            1 + rc.steps, pos :: rc.freshStarts⟩
      | some .kwFor =>
        let (binder, p1, d1) :=
          match toks[pos + 1]? with
          | some (.ident n) => (n, pos + 2, [])
          | _ => (0, pos + 1, [Diag.expectedToken (pos + 1) (.ident 0)])
        let (p2, d2) :=
          if peekIs toks p1 .kwIn then (p1 + 1, [])
          else (p1, [Diag.expectedToken p1 .kwIn])
        let rd := parsePrimaryCached fuel toks p2 none
        if peekIs toks rd.endPos .lBrace then
          let rb := parseBlockCached fuel toks (rd.endPos + 1)
          let (pEnd, dClose) :=
            if peekIs toks rb.endPos .rBrace then (rb.endPos + 1, [])
            else (rb.endPos, [Diag.expectedToken rb.endPos .rBrace])
          ⟨.forExpr binder rd.val rb.val, pEnd,
            d1 ++ d2 ++ rd.diags ++ rb.diags ++ dClose,
            1 + rd.steps + rb.steps,
            pos :: (rd.freshStarts ++ rb.freshStarts)⟩
        else
          ⟨.forExpr binder rd.val .nil, rd.endPos,
            d1 ++ d2 ++ rd.diags ++ [Diag.expectedToken rd.endPos .lBrace],
            1 + rd.steps, pos :: rd.freshStarts⟩
      | _ => ⟨.error, pos, [.expectedExpr pos], 1, []⟩

  /-- Cache-miss fallback when a stale cache entry has `entry.startPos ≠ pos`. -/
  def parsePrimaryCachedFresh : Nat → List Tok → Nat → ParseRes Expr
    | 0, _, pos => ⟨.error, pos, [.expectedExpr pos], 1, []⟩
    | fuel + 1, toks, pos => parsePrimaryCached fuel toks pos none

  /-- Cached postfix chain parser. -/
  def parsePostfixCached : Nat → List Tok → Nat → Expr → ParseRes Expr
    | 0, _, pos, lhs => ⟨lhs, pos, [], 1, []⟩
    | fuel + 1, toks, pos, lhs =>
      match toks[pos]? with
      | some .lParen =>
        let a1 := parsePrimaryCached fuel toks (pos + 1) none
        let a2 := parsePostfixCached fuel toks a1.endPos a1.val
        let a3 := parseBinopCached fuel toks a2.endPos a2.val
        let (pNext, dClose) :=
          if peekIs toks a3.endPos .rParen then (a3.endPos + 1, [])
          else (a3.endPos, [Diag.expectedToken a3.endPos .rParen])
        let rest := parsePostfixCached fuel toks pNext (.call lhs a3.val)
        ⟨rest.val, rest.endPos,
          a1.diags ++ a2.diags ++ a3.diags ++ dClose ++ rest.diags,
          1 + a1.steps + a2.steps + a3.steps + rest.steps,
          a1.freshStarts ++ a2.freshStarts ++ a3.freshStarts ++ rest.freshStarts⟩
      | some .lBracket =>
        let a1 := parsePrimaryCached fuel toks (pos + 1) none
        let a2 := parsePostfixCached fuel toks a1.endPos a1.val
        let a3 := parseBinopCached fuel toks a2.endPos a2.val
        let (pNext, dClose) :=
          if peekIs toks a3.endPos .rBracket then (a3.endPos + 1, [])
          else (a3.endPos, [Diag.expectedToken a3.endPos .rBracket])
        let rest := parsePostfixCached fuel toks pNext (.index lhs a3.val)
        ⟨rest.val, rest.endPos,
          a1.diags ++ a2.diags ++ a3.diags ++ dClose ++ rest.diags,
          1 + a1.steps + a2.steps + a3.steps + rest.steps,
          a1.freshStarts ++ a2.freshStarts ++ a3.freshStarts ++ rest.freshStarts⟩
      | some .dot =>
        match toks[pos + 1]? with
        | some (.ident n) =>
          let rest := parsePostfixCached fuel toks (pos + 2) (.field lhs n)
          ⟨rest.val, rest.endPos, rest.diags, 1 + rest.steps, rest.freshStarts⟩
        | _ =>
          let rest := parsePostfixCached fuel toks (pos + 1) (.field lhs 0)
          ⟨rest.val, rest.endPos,
            [Diag.expectedToken (pos + 1) (.ident 0)] ++ rest.diags,
            1 + rest.steps, rest.freshStarts⟩
      | _ => ⟨lhs, pos, [], 1, []⟩

  /-- Cached left-associative binary operator loop. -/
  def parseBinopCached : Nat → List Tok → Nat → Expr → ParseRes Expr
    | 0, _, pos, lhs => ⟨lhs, pos, [], 1, []⟩
    | fuel + 1, toks, pos, lhs =>
      match toks[pos]?.bind tokToBinOp with
      | some op =>
        let r1 := parsePrimaryCached fuel toks (pos + 1) none
        let r2 := parsePostfixCached fuel toks r1.endPos r1.val
        let rest := parseBinopCached fuel toks r2.endPos (.binop op lhs r2.val)
        ⟨rest.val, rest.endPos,
          r1.diags ++ r2.diags ++ rest.diags,
          1 + r1.steps + r2.steps + rest.steps,
          r1.freshStarts ++ r2.freshStarts ++ rest.freshStarts⟩
      | none => ⟨lhs, pos, [], 1, []⟩

  /-- Cached block item parser: when `try_parse_opt_semi_ctrl` backtracks, stores
      `parsed_primary := some ⟨pos, rp.val, rp.endPos, rp.diags⟩` so the fallback
      expression parse reuses the already-parsed primary in O(1) without re-parsing. -/
  def parseBlockItemCached : Nat → List Tok → Nat → ParseRes BlockItem
    | 0, _, pos => ⟨.stmt .error, pos, [.expectedExpr pos], 1, []⟩
    | fuel + 1, toks, pos =>
      if peekIs toks pos .kwIf || peekIs toks pos .kwFor then
        let rp := parsePrimaryCached fuel toks pos none
        if isOptSemiCtrlExpr rp.val then
          if peekIs toks rp.endPos .semi then
            ⟨.stmt rp.val, rp.endPos + 1, rp.diags, 1 + rp.steps, rp.freshStarts⟩
          else if atBlockEnd toks rp.endPos then
            ⟨.tail rp.val, rp.endPos, rp.diags, 1 + rp.steps, rp.freshStarts⟩
          else
            match toks[rp.endPos]? with
            | some t =>
              if !isExprContinuationTok t then
                ⟨.stmt rp.val, rp.endPos, rp.diags, 1 + rp.steps, rp.freshStarts⟩
              else
                let warn := s46WarnDiags rp.endPos toks
                let cache : PrimaryCache := ⟨pos, rp.val, rp.endPos, rp.diags⟩
                let r1 := parsePrimaryCached fuel toks pos (some cache)
                let r2 := parsePostfixCached fuel toks r1.endPos r1.val
                let r3 := parseBinopCached fuel toks r2.endPos r2.val
                let ds := warn ++ r1.diags ++ r2.diags ++ r3.diags
                let st := 1 + rp.steps + 1 + r1.steps + r2.steps + r3.steps
                let fs := rp.freshStarts ++ r1.freshStarts ++ r2.freshStarts ++ r3.freshStarts
                if peekIs toks r3.endPos .semi then
                  ⟨.stmt r3.val, r3.endPos + 1, ds, st, fs⟩
                else if atBlockEnd toks r3.endPos then
                  ⟨.tail r3.val, r3.endPos, ds, st, fs⟩
                else
                  ⟨.stmt r3.val, r3.endPos, ds ++ [Diag.expectedToken r3.endPos .semi], st, fs⟩
            | none => ⟨.tail rp.val, rp.endPos, rp.diags, 1 + rp.steps, rp.freshStarts⟩
        else
          let cache : PrimaryCache := ⟨pos, rp.val, rp.endPos, rp.diags⟩
          let r1 := parsePrimaryCached fuel toks pos (some cache)
          let r2 := parsePostfixCached fuel toks r1.endPos r1.val
          let r3 := parseBinopCached fuel toks r2.endPos r2.val
          let ds := r1.diags ++ r2.diags ++ r3.diags
          let st := 1 + rp.steps + 1 + r1.steps + r2.steps + r3.steps
          let fs := rp.freshStarts ++ r1.freshStarts ++ r2.freshStarts ++ r3.freshStarts
          if peekIs toks r3.endPos .semi then
            ⟨.stmt r3.val, r3.endPos + 1, ds, st, fs⟩
          else if atBlockEnd toks r3.endPos then
            ⟨.tail r3.val, r3.endPos, ds, st, fs⟩
          else if r3.endPos == pos then
            ⟨.stmt r3.val, pos + 1, ds ++ [Diag.expectedToken pos .semi], st + 1, fs⟩
          else
            ⟨.stmt r3.val, r3.endPos, ds ++ [Diag.expectedToken r3.endPos .semi], st, fs⟩
      else
        let r1 := parsePrimaryCached fuel toks pos none
        let r2 := parsePostfixCached fuel toks r1.endPos r1.val
        let r3 := parseBinopCached fuel toks r2.endPos r2.val
        let ds := r1.diags ++ r2.diags ++ r3.diags
        let st := 1 + 1 + r1.steps + r2.steps + r3.steps
        let fs := r1.freshStarts ++ r2.freshStarts ++ r3.freshStarts
        if peekIs toks r3.endPos .semi then
          ⟨.stmt r3.val, r3.endPos + 1, ds, st, fs⟩
        else if atBlockEnd toks r3.endPos then
          ⟨.tail r3.val, r3.endPos, ds, st, fs⟩
        else if r3.endPos == pos then
          ⟨.stmt r3.val, pos + 1, ds ++ [Diag.expectedToken pos .semi], st + 1, fs⟩
        else
          ⟨.stmt r3.val, r3.endPos, ds ++ [Diag.expectedToken r3.endPos .semi], st, fs⟩

  /-- Cached block parser looping over items until `}` or EOF. -/
  def parseBlockCached : Nat → List Tok → Nat → ParseRes BlockItems
    | 0, _, pos => ⟨.nil, pos, [], 1, []⟩
    | fuel + 1, toks, pos =>
      if atBlockEnd toks pos then
        ⟨.nil, pos, [], 1, []⟩
      else
        let ri := parseBlockItemCached fuel toks pos
        if ri.endPos ≤ pos then
          ⟨.cons ri.val .nil, ri.endPos, ri.diags, 1 + ri.steps, ri.freshStarts⟩
        else
          let rest := parseBlockCached fuel toks ri.endPos
          ⟨.cons ri.val rest.val, rest.endPos,
            ri.diags ++ rest.diags,
            1 + ri.steps + rest.steps,
            ri.freshStarts ++ rest.freshStarts⟩
end

/-- Cached expression entry point carrying `parsed_primary : Option PrimaryCache`. -/
def parseExprCached (fuel : Nat) (toks : List Tok) (pos : Nat)
    (cache : Option PrimaryCache) : ParseRes Expr :=
  let r1 := parsePrimaryCached fuel toks pos cache
  let r2 := parsePostfixCached fuel toks r1.endPos r1.val
  let r3 := parseBinopCached fuel toks r2.endPos r2.val
  ⟨r3.val, r3.endPos, r1.diags ++ r2.diags ++ r3.diags,
    1 + r1.steps + r2.steps + r3.steps,
    r1.freshStarts ++ r2.freshStarts ++ r3.freshStarts⟩

/-- Top-level cached block parser for any token stream. -/
def parseCached (toks : List Tok) : ParseRes BlockItems :=
  parseBlockCached (3 * toks.length + 4) toks 0

/-! ## 5. Exact AST, EndPos, and Diagnostics Equivalence (`parseCached == parseUncached`) -/

/-- Cache hit on a matching `startPos` returns the cached `(expr, endPos, diags)` in 1 step
    with zero fresh primary parses. -/
theorem parsePrimaryCached_hit (fuel : Nat) (toks : List Tok) (pos : Nat)
    (e : Expr) (endP : Nat) (ds : List Diag) :
    parsePrimaryCached fuel toks pos (some ⟨pos, e, endP, ds⟩) =
      ⟨e, endP, ds, 1, []⟩ := by
  simp [parsePrimaryCached]

/-- Stale cache entry with `entry.startPos ≠ pos` is rejected and falls back to fresh parsing. -/
theorem parsePrimaryCached_stale_miss (fuel : Nat) (toks : List Tok) (pos : Nat)
    (entry : PrimaryCache) (hne : entry.startPos ≠ pos) :
    parsePrimaryCached (fuel + 1) toks pos (some entry) =
      parsePrimaryCached fuel toks pos none := by
  have hbeq : (entry.startPos == pos) = false := by
    cases h : (entry.startPos == pos) with
    | false => rfl
    | true => exact False.elim (hne (beq_iff_eq.mp h))
  simp [parsePrimaryCached, hbeq, parsePrimaryCachedFresh]

/-- Simultaneous exact equivalence of `parseCached` and `parseUncached` across all 5 mutually
    recursive parser stages for EVERY fuel, EVERY token stream (valid, malformed, or truncated),
    and EVERY starting cursor position. -/
theorem parsers_equiv_all (fuel : Nat) (toks : List Tok) :
    (∀ pos, ParseRes.equiv (parsePrimaryCached fuel toks pos none)
                           (parsePrimaryUncached fuel toks pos)) ∧
    (∀ pos lhs, ParseRes.equiv (parsePostfixCached fuel toks pos lhs)
                               (parsePostfixUncached fuel toks pos lhs)) ∧
    (∀ pos lhs, ParseRes.equiv (parseBinopCached fuel toks pos lhs)
                               (parseBinopUncached fuel toks pos lhs)) ∧
    (∀ pos, ParseRes.equiv (parseBlockItemCached fuel toks pos)
                           (parseBlockItemUncached fuel toks pos)) ∧
    (∀ pos, ParseRes.equiv (parseBlockCached fuel toks pos)
                           (parseBlockUncached fuel toks pos)) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _; simp [ParseRes.equiv, parsePrimaryCached, parsePrimaryUncached]
    · intro _ _; simp [ParseRes.equiv, parsePostfixCached, parsePostfixUncached]
    · intro _ _; simp [ParseRes.equiv, parseBinopCached, parseBinopUncached]
    · intro _; simp [ParseRes.equiv, parseBlockItemCached, parseBlockItemUncached]
    · intro _; simp [ParseRes.equiv, parseBlockCached, parseBlockUncached]
  | succ f ih =>
    rcases ih with ⟨ihPrim, ihPost, ihBin, ihItem, ihBlk⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- parsePrimary
      intro pos
      unfold ParseRes.equiv
      simp only [parsePrimaryCached, parsePrimaryUncached]
      cases toks[pos]? with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some tk =>
        cases tk with
        | lit _ => exact ⟨rfl, rfl, rfl⟩
        | ident _ => exact ⟨rfl, rfl, rfl⟩
        | lParen =>
          have ⟨h1v, h1p, h1d⟩ := ihPrim (pos + 1)
          have ⟨h2v, h2p, h2d⟩ := ihPost (parsePrimaryUncached f toks (pos + 1)).endPos
            (parsePrimaryUncached f toks (pos + 1)).val
          have ⟨h3v, h3p, h3d⟩ := ihBin
            (parsePostfixUncached f toks (parsePrimaryUncached f toks (pos + 1)).endPos
              (parsePrimaryUncached f toks (pos + 1)).val).endPos
            (parsePostfixUncached f toks (parsePrimaryUncached f toks (pos + 1)).endPos
              (parsePrimaryUncached f toks (pos + 1)).val).val
          simp only [h1p, h1v, h1d, h2p, h2v, h2d, h3p, h3v, h3d]
          split <;> exact ⟨rfl, rfl, rfl⟩
        | kwIf =>
          have ⟨hcv, hcp, hcd⟩ := ihPrim (pos + 1)
          simp only [hcp, hcv, hcd]
          cases peekIs toks (parsePrimaryUncached f toks (pos + 1)).endPos .lBrace
          · simp
          · simp only [↓reduceIte]
            have ⟨htv, htp, htd⟩ := ihBlk ((parsePrimaryUncached f toks (pos + 1)).endPos + 1)
            simp only [htp, htv, htd]
            let pA :=
              (if peekIs toks (parseBlockUncached f toks ((parsePrimaryUncached f toks (pos + 1)).endPos + 1)).endPos .rBrace then
                ((parseBlockUncached f toks ((parsePrimaryUncached f toks (pos + 1)).endPos + 1)).endPos + 1, ([] : List Diag))
              else
                ((parseBlockUncached f toks ((parsePrimaryUncached f toks (pos + 1)).endPos + 1)).endPos,
                  [Diag.expectedToken (parseBlockUncached f toks ((parsePrimaryUncached f toks (pos + 1)).endPos + 1)).endPos .rBrace])).1
            have ⟨hev, hep, hed⟩ := ihBlk (pA + 2)
            simp only [pA] at hev hep hed
            cases (peekIs toks pA .kwElse && peekIs toks (pA + 1) .lBrace)
            · simp
            · simp [hev, hep, hed]
        | kwFor =>
          cases toks[pos + 1]? with
          | none =>
            dsimp only
            cases peekIs toks (pos + 1) .kwIn
            · have ⟨hdv, hdp, hdd⟩ := ihPrim (pos + 1)
              have ⟨hbv, hbp, hbd⟩ := ihBlk ((parsePrimaryUncached f toks (pos + 1)).endPos + 1)
              simp only [Bool.false_eq_true, ↓reduceIte, hdv, hdp, hdd]
              cases peekIs toks (parsePrimaryUncached f toks (pos + 1)).endPos .lBrace <;>
                simp [hbv, hbp, hbd]
            · have ⟨hdv, hdp, hdd⟩ := ihPrim (pos + 1 + 1)
              have ⟨hbv, hbp, hbd⟩ := ihBlk ((parsePrimaryUncached f toks (pos + 1 + 1)).endPos + 1)
              simp only [↓reduceIte, hdv, hdp, hdd]
              cases peekIs toks (parsePrimaryUncached f toks (pos + 1 + 1)).endPos .lBrace <;>
                simp [hbv, hbp, hbd]
          | some tk1 =>
            cases tk1 with
            | ident _ =>
              dsimp only
              cases peekIs toks (pos + 2) .kwIn
              · have ⟨hdv, hdp, hdd⟩ := ihPrim (pos + 2)
                have ⟨hbv, hbp, hbd⟩ := ihBlk ((parsePrimaryUncached f toks (pos + 2)).endPos + 1)
                simp only [Bool.false_eq_true, ↓reduceIte, hdv, hdp, hdd]
                cases peekIs toks (parsePrimaryUncached f toks (pos + 2)).endPos .lBrace <;>
                  simp [hbv, hbp, hbd]
              · have ⟨hdv, hdp, hdd⟩ := ihPrim (pos + 2 + 1)
                have ⟨hbv, hbp, hbd⟩ := ihBlk ((parsePrimaryUncached f toks (pos + 2 + 1)).endPos + 1)
                simp only [↓reduceIte, hdv, hdp, hdd]
                cases peekIs toks (parsePrimaryUncached f toks (pos + 2 + 1)).endPos .lBrace <;>
                  simp [hbv, hbp, hbd]
            | _ =>
              dsimp only
              cases peekIs toks (pos + 1) .kwIn
              · have ⟨hdv, hdp, hdd⟩ := ihPrim (pos + 1)
                have ⟨hbv, hbp, hbd⟩ := ihBlk ((parsePrimaryUncached f toks (pos + 1)).endPos + 1)
                simp only [Bool.false_eq_true, ↓reduceIte, hdv, hdp, hdd]
                cases peekIs toks (parsePrimaryUncached f toks (pos + 1)).endPos .lBrace <;>
                  simp [hbv, hbp, hbd]
              · have ⟨hdv, hdp, hdd⟩ := ihPrim (pos + 1 + 1)
                have ⟨hbv, hbp, hbd⟩ := ihBlk ((parsePrimaryUncached f toks (pos + 1 + 1)).endPos + 1)
                simp only [↓reduceIte, hdv, hdp, hdd]
                cases peekIs toks (parsePrimaryUncached f toks (pos + 1 + 1)).endPos .lBrace <;>
                  simp [hbv, hbp, hbd]
        | _ => exact ⟨rfl, rfl, rfl⟩
    · -- parsePostfix
      intro pos lhs
      unfold ParseRes.equiv
      simp only [parsePostfixCached, parsePostfixUncached]
      cases toks[pos]? with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some tk =>
        cases tk with
        | lParen =>
          have ⟨h1v, h1p, h1d⟩ := ihPrim (pos + 1)
          have ⟨h2v, h2p, h2d⟩ := ihPost (parsePrimaryUncached f toks (pos + 1)).endPos
            (parsePrimaryUncached f toks (pos + 1)).val
          have ⟨h3v, h3p, h3d⟩ := ihBin
            (parsePostfixUncached f toks (parsePrimaryUncached f toks (pos + 1)).endPos
              (parsePrimaryUncached f toks (pos + 1)).val).endPos
            (parsePostfixUncached f toks (parsePrimaryUncached f toks (pos + 1)).endPos
              (parsePrimaryUncached f toks (pos + 1)).val).val
          let r3u := parseBinopUncached f toks
            (parsePostfixUncached f toks (parsePrimaryUncached f toks (pos + 1)).endPos
              (parsePrimaryUncached f toks (pos + 1)).val).endPos
            (parsePostfixUncached f toks (parsePrimaryUncached f toks (pos + 1)).endPos
              (parsePrimaryUncached f toks (pos + 1)).val).val
          let pNext := (if peekIs toks r3u.endPos .rParen then (r3u.endPos + 1, ([] : List Diag))
                        else (r3u.endPos, [Diag.expectedToken r3u.endPos .rParen])).1
          have ⟨hrv, hrp, hrd⟩ := ihPost pNext (.call lhs r3u.val)
          simp [pNext, r3u, h1p, h1v, h1d, h2p, h2v, h2d, h3p, h3v, h3d, hrv, hrp, hrd]
        | lBracket =>
          have ⟨h1v, h1p, h1d⟩ := ihPrim (pos + 1)
          have ⟨h2v, h2p, h2d⟩ := ihPost (parsePrimaryUncached f toks (pos + 1)).endPos
            (parsePrimaryUncached f toks (pos + 1)).val
          have ⟨h3v, h3p, h3d⟩ := ihBin
            (parsePostfixUncached f toks (parsePrimaryUncached f toks (pos + 1)).endPos
              (parsePrimaryUncached f toks (pos + 1)).val).endPos
            (parsePostfixUncached f toks (parsePrimaryUncached f toks (pos + 1)).endPos
              (parsePrimaryUncached f toks (pos + 1)).val).val
          let r3u := parseBinopUncached f toks
            (parsePostfixUncached f toks (parsePrimaryUncached f toks (pos + 1)).endPos
              (parsePrimaryUncached f toks (pos + 1)).val).endPos
            (parsePostfixUncached f toks (parsePrimaryUncached f toks (pos + 1)).endPos
              (parsePrimaryUncached f toks (pos + 1)).val).val
          let pNext := (if peekIs toks r3u.endPos .rBracket then (r3u.endPos + 1, ([] : List Diag))
                        else (r3u.endPos, [Diag.expectedToken r3u.endPos .rBracket])).1
          have ⟨hrv, hrp, hrd⟩ := ihPost pNext (.index lhs r3u.val)
          simp [pNext, r3u, h1p, h1v, h1d, h2p, h2v, h2d, h3p, h3v, h3d, hrv, hrp, hrd]
        | dot =>
          cases toks[pos + 1]? with
          | none =>
            have ⟨hrv, hrp, hrd⟩ := ihPost (pos + 1) (.field lhs 0)
            simp [hrv, hrp, hrd]
          | some tk1 =>
            cases tk1 with
            | ident n =>
              have ⟨hrv, hrp, hrd⟩ := ihPost (pos + 2) (.field lhs n)
              simp [hrv, hrp, hrd]
            | _ =>
              have ⟨hrv, hrp, hrd⟩ := ihPost (pos + 1) (.field lhs 0)
              simp [hrv, hrp, hrd]
        | _ => exact ⟨rfl, rfl, rfl⟩
    · -- parseBinop
      intro pos lhs
      unfold ParseRes.equiv
      simp only [parseBinopCached, parseBinopUncached]
      cases toks[pos]?.bind tokToBinOp with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some op =>
        have ⟨h1v, h1p, h1d⟩ := ihPrim (pos + 1)
        have ⟨h2v, h2p, h2d⟩ := ihPost (parsePrimaryUncached f toks (pos + 1)).endPos
          (parsePrimaryUncached f toks (pos + 1)).val
        have ⟨h3v, h3p, h3d⟩ := ihBin
          (parsePostfixUncached f toks (parsePrimaryUncached f toks (pos + 1)).endPos
            (parsePrimaryUncached f toks (pos + 1)).val).endPos
          (.binop op lhs
            (parsePostfixUncached f toks (parsePrimaryUncached f toks (pos + 1)).endPos
              (parsePrimaryUncached f toks (pos + 1)).val).val)
        simp [h1p, h1v, h1d, h2p, h2v, h2d, h3p, h3v, h3d]
    · -- parseBlockItem (cache hit == re-parse!)
      intro pos
      unfold ParseRes.equiv
      simp only [parseBlockItemCached, parseBlockItemUncached]
      have ⟨h1v, h1p, h1d⟩ := ihPrim pos
      have ⟨h2v, h2p, h2d⟩ := ihPost (parsePrimaryUncached f toks pos).endPos
        (parsePrimaryUncached f toks pos).val
      have ⟨h3v, h3p, h3d⟩ := ihBin
        (parsePostfixUncached f toks (parsePrimaryUncached f toks pos).endPos
          (parsePrimaryUncached f toks pos).val).endPos
        (parsePostfixUncached f toks (parsePrimaryUncached f toks pos).endPos
          (parsePrimaryUncached f toks pos).val).val
      cases (peekIs toks pos .kwIf || peekIs toks pos .kwFor)
      · simp only [Bool.false_eq_true, ↓reduceIte, h1p, h1v, h1d, h2p, h2v, h2d, h3p, h3v, h3d]
        split
        · exact ⟨rfl, rfl, rfl⟩
        · split
          · exact ⟨rfl, rfl, rfl⟩
          · split <;> exact ⟨rfl, rfl, rfl⟩
      · simp only [↓reduceIte, h1v, h1p, h1d]
        cases isOptSemiCtrlExpr (parsePrimaryUncached f toks pos).val
        · simp only [Bool.false_eq_true, ↓reduceIte, parsePrimaryCached, beq_self_eq_true,
            h2p, h2v, h2d, h3p, h3v, h3d]
          split
          · exact ⟨rfl, rfl, rfl⟩
          · split
            · exact ⟨rfl, rfl, rfl⟩
            · split <;> exact ⟨rfl, rfl, rfl⟩
        · simp only [↓reduceIte]
          cases peekIs toks (parsePrimaryUncached f toks pos).endPos .semi
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases atBlockEnd toks (parsePrimaryUncached f toks pos).endPos
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases toks[(parsePrimaryUncached f toks pos).endPos]? with
              | none => exact ⟨rfl, rfl, rfl⟩
              | some t =>
                cases hcont : (!isExprContinuationTok t)
                · simp only [hcont, Bool.false_eq_true, ↓reduceIte, parsePrimaryCached, beq_self_eq_true,
                    h2p, h2v, h2d, h3p, h3v, h3d]
                  split
                  · exact ⟨rfl, rfl, rfl⟩
                  · split <;> exact ⟨rfl, rfl, rfl⟩
                · simp [hcont]
            · simp
          · simp
    · -- parseBlock
      intro pos
      unfold ParseRes.equiv
      simp only [parseBlockCached, parseBlockUncached]
      cases atBlockEnd toks pos
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨hiv, hip, hid⟩ := ihItem pos
        have ⟨hrv, hrp, hrd⟩ := ihBlk (parseBlockItemUncached f toks pos).endPos
        simp only [hiv, hip, hid]
        by_cases hle : (parseBlockItemUncached f toks pos).endPos ≤ pos
        · simp [hle]
        · simp [hle, hrv, hrp, hrd]
      · simp

/-- Exact AST, end-position, and diagnostics equivalence for `parseExprCached` vs `parseExprUncached`
    on EVERY token stream (valid, malformed, or truncated). -/
theorem parseExprCached_equiv_uncached (fuel : Nat) (toks : List Tok) (pos : Nat) :
    ParseRes.equiv (parseExprCached fuel toks pos none) (parseExprUncached fuel toks pos) := by
  have ⟨hP, hPo, hB, _, _⟩ := parsers_equiv_all fuel toks
  have ⟨h1v, h1p, h1d⟩ := hP pos
  have ⟨h2v, h2p, h2d⟩ := hPo (parsePrimaryUncached fuel toks pos).endPos
    (parsePrimaryUncached fuel toks pos).val
  have ⟨h3v, h3p, h3d⟩ := hB
    (parsePostfixUncached fuel toks (parsePrimaryUncached fuel toks pos).endPos
      (parsePrimaryUncached fuel toks pos).val).endPos
    (parsePostfixUncached fuel toks (parsePrimaryUncached fuel toks pos).endPos
      (parsePrimaryUncached fuel toks pos).val).val
  simp [parseExprCached, parseExprUncached, ParseRes.equiv,
    h1p, h1v, h1d, h2p, h2v, h2d, h3p, h3v, h3d]

/-- Exact AST, end-position, and diagnostics equivalence when `parseExprCached` is invoked with
    a valid cached primary entry from `parsePrimaryUncached`. -/
theorem parseExprCached_with_cache_equiv (fuel : Nat) (toks : List Tok) (pos : Nat) :
    let rp := parsePrimaryUncached fuel toks pos
    let cache : PrimaryCache := ⟨pos, rp.val, rp.endPos, rp.diags⟩
    ParseRes.equiv (parseExprCached fuel toks pos (some cache))
                   (parseExprUncached fuel toks pos) := by
  intro rp cache
  have ⟨_, hPo, hB, _, _⟩ := parsers_equiv_all fuel toks
  have ⟨h2v, h2p, h2d⟩ := hPo rp.endPos rp.val
  have ⟨h3v, h3p, h3d⟩ := hB
    (parsePostfixUncached fuel toks rp.endPos rp.val).endPos
    (parsePostfixUncached fuel toks rp.endPos rp.val).val
  simp [parseExprCached, parseExprUncached, cache, rp,
    parsePrimaryCached, ParseRes.equiv, h2p, h2v, h2d, h3p, h3v, h3d]

/-- Top-level Exact AST, EndPos, and Diagnostics Equivalence theorem:
    for EVERY token stream `toks` (valid, malformed, or truncated), `parseCached` produces
    the EXACT same `(BlockItems, endPos, Diagnostics)` as `parseUncached`. -/
theorem parseCached_equiv_parseUncached (toks : List Tok) :
    ParseRes.equiv (parseCached toks) (parseUncached toks) :=
  (parsers_equiv_all (3 * toks.length + 4) toks).2.2.2.2 0

/-- Corollary: `parseCached` and `parseUncached` produce identical ASTs and diagnostics
    on malformed and truncated token streams. -/
theorem parseCached_equiv_on_malformed_examples :
    ParseRes.equiv (parseCached [.kwIf, .ident 0, .lBrace, .lit 1])
                   (parseUncached [.kwIf, .ident 0, .lBrace, .lit 1]) ∧
    ParseRes.equiv (parseCached [.kwFor, .kwIn, .plus])
                   (parseUncached [.kwFor, .kwIn, .plus]) ∧
    ParseRes.equiv (parseCached [.rParen, .plus, .lParen])
                   (parseUncached [.rParen, .plus, .lParen]) :=
  ⟨parseCached_equiv_parseUncached _,
   parseCached_equiv_parseUncached _,
   parseCached_equiv_parseUncached _⟩

/-! ## 6. Strictly Increasing Primary-Start Log & Linear Complexity Bound -/

/-- A list of natural numbers is strictly increasing. -/
def StrictlyInc : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x < y ∧ StrictlyInc (y :: rest)

/-- All elements in `xs` lie in the half-open interval `[lo, hi)`. -/
def InRange (lo hi : Nat) (xs : List Nat) : Prop :=
  ∀ x, x ∈ xs → lo ≤ x ∧ x < hi

/-- Counts how many times position `p` appears in a visit log. -/
def countPos (p : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x == p then 1 else 0) + countPos p xs

theorem inRange_nil (lo hi : Nat) : InRange lo hi [] := by
  intro x hx; cases hx

theorem inRange_mono {lo lo' hi hi' : Nat} {xs : List Nat}
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') (h : InRange lo hi xs) : InRange lo' hi' xs := by
  intro x hx
  have ⟨h1, h2⟩ := h x hx
  omega

theorem strictlyInc_cons {a lo hi : Nat} {xs : List Nat}
    (hlt : a < lo) (hinc : StrictlyInc xs) (hrng : InRange lo hi xs) :
    StrictlyInc (a :: xs) := by
  cases xs with
  | nil => trivial
  | cons y ys =>
    refine ⟨?_, hinc⟩
    have ⟨hlo, _⟩ := hrng y (List.Mem.head ys)
    omega

theorem strictlyInc_append {lo mid hi : Nat} {xs ys : List Nat}
    (hx : StrictlyInc xs) (hy : StrictlyInc ys)
    (hrx : InRange lo mid xs) (hry : InRange mid hi ys) :
    StrictlyInc (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.cons_append, List.nil_append]
      have ⟨_, hlt⟩ := hrx a (List.Mem.head [])
      exact strictlyInc_cons hlt hy hry
    | cons b bs =>
      simp only [List.cons_append]
      refine ⟨hx.1, ih hx.2 ?_⟩
      intro x hx'
      exact hrx x (List.Mem.tail a hx')

theorem inRange_append {lo mid hi : Nat} {xs ys : List Nat}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi)
    (hrx : InRange lo mid xs) (hry : InRange mid hi ys) :
    InRange lo hi (xs ++ ys) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · have ⟨a, b⟩ := hrx x h; omega
  · have ⟨a, b⟩ := hry x h; omega

theorem inRange_cons {lo hi : Nat} {a : Nat} {xs : List Nat}
    (ha : lo ≤ a ∧ a < hi) (hxs : InRange lo hi xs) : InRange lo hi (a :: xs) := by
  intro x hx
  cases hx with
  | head => exact ha
  | tail _ h => exact hxs x h

theorem countPos_zero_of_lt {p : Nat} {xs : List Nat}
    (h : ∀ x, x ∈ xs → p < x) : countPos p xs = 0 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hy : p < y := h y (List.Mem.head ys)
    have hne : (y == p) = false := by
      cases hEq : (y == p) with
      | false => rfl
      | true =>
        have : y = p := beq_iff_eq.mp hEq
        omega
    have hrest : countPos p ys = 0 := ih (fun x hx => h x (List.Mem.tail y hx))
    simp [countPos, hne, hrest]

theorem strictlyInc_tail_gt {a : Nat} {xs : List Nat}
    (h : StrictlyInc (a :: xs)) : ∀ x, x ∈ xs → a < x := by
  induction xs generalizing a with
  | nil => intro x hx; cases hx
  | cons b bs ih =>
    intro x hx
    cases hx with
    | head => exact h.1
    | tail _ ht =>
      have hab := h.1
      have hbx := ih h.2 x ht
      omega

/-- Any strictly increasing list of positions visits every position AT MOST ONCE. -/
theorem strictlyInc_count_le_one {xs : List Nat} (h : StrictlyInc xs) :
    ∀ p, countPos p xs ≤ 1 := by
  induction xs with
  | nil => intro _; simp [countPos]
  | cons a as ih =>
    intro p
    cases hEq : (a == p) with
    | false =>
      have htail : StrictlyInc as := by
        cases as with
        | nil => trivial
        | cons _ _ => exact h.2
      simp only [countPos, hEq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih htail p
    | true =>
      have hap : a = p := beq_iff_eq.mp hEq
      subst hap
      have hgt := strictlyInc_tail_gt h
      have hzero := countPos_zero_of_lt hgt
      simp [countPos, hzero]

/-- Any strictly increasing list of positions in `[lo, hi)` has length at most `hi - lo`. -/
theorem strictlyInc_length_le_range {lo hi : Nat} {xs : List Nat}
    (hinc : StrictlyInc xs) (hrng : InRange lo hi xs) : xs.length ≤ hi - lo := by
  induction xs generalizing lo with
  | nil => simp
  | cons a as ih =>
    have ⟨haLo, haHi⟩ := hrng a (List.Mem.head as)
    have hgt := strictlyInc_tail_gt hinc
    have htailInc : StrictlyInc as := by
      cases as with
      | nil => trivial
      | cons _ _ => exact hinc.2
    have htailRng : InRange (a + 1) hi as := by
      intro x hx
      have hax := hgt x hx
      have ⟨_, hxHi⟩ := hrng x (List.Mem.tail a hx)
      omega
    have hlen := ih htailInc htailRng
    simp only [List.length_cons]
    omega

theorem lt_length_of_getElem?_eq_some {α : Type} {xs : List α} {pos : Nat} {t : α}
    (h : xs[pos]? = some t) : pos < xs.length := by
  cases hlt : Nat.decLt pos xs.length with
  | isTrue hp => exact hp
  | isFalse hnp =>
    have hge : xs.length ≤ pos := Nat.le_of_not_lt hnp
    rw [List.getElem?_eq_none hge] at h
    cases h

theorem lt_length_of_peekIs {toks : List Tok} {pos : Nat} {t : Tok}
    (h : peekIs toks pos t = true) : pos < toks.length := by
  unfold peekIs at h
  cases hg : toks[pos]? with
  | none => simp [hg] at h
  | some _ => exact lt_length_of_getElem?_eq_some hg

theorem lt_length_of_not_atBlockEnd {toks : List Tok} {pos : Nat}
    (h : atBlockEnd toks pos = false) : pos < toks.length := by
  unfold atBlockEnd at h
  cases hg : toks[pos]? with
  | none => simp [hg] at h
  | some _ => exact lt_length_of_getElem?_eq_some hg

/-- Master simultaneous invariant for `parseCached`:
    1. Cursor monotonicity & bounds (`pos ≤ endPos ≤ toks.length`),
    2. Amortized linear step bound (`C = 32` steps per consumed token),
    3. Surplus credit on every token-consuming call so loops telescope cleanly,
    4. Strictly increasing `freshStarts` inside `[pos, endPos)`. -/
theorem parseCached_linear_and_nodup_invariants (fuel : Nat) (toks : List Tok) :
    (∀ pos, pos ≤ toks.length →
      let r := parsePrimaryCached fuel toks pos none
      pos ≤ r.endPos ∧ r.endPos ≤ toks.length ∧
      r.steps ≤ 32 * (r.endPos - pos) + 1 ∧
      (pos < r.endPos → r.steps + 12 ≤ 32 * (r.endPos - pos)) ∧
      StrictlyInc r.freshStarts ∧ InRange pos r.endPos r.freshStarts) ∧
    (∀ pos lhs, pos ≤ toks.length →
      let r := parsePostfixCached fuel toks pos lhs
      pos ≤ r.endPos ∧ r.endPos ≤ toks.length ∧
      r.steps ≤ 32 * (r.endPos - pos) + 1 ∧
      (pos < r.endPos → r.steps + 12 ≤ 32 * (r.endPos - pos)) ∧
      StrictlyInc r.freshStarts ∧ InRange pos r.endPos r.freshStarts) ∧
    (∀ pos lhs, pos ≤ toks.length →
      let r := parseBinopCached fuel toks pos lhs
      pos ≤ r.endPos ∧ r.endPos ≤ toks.length ∧
      r.steps ≤ 32 * (r.endPos - pos) + 1 ∧
      (pos < r.endPos → r.steps + 12 ≤ 32 * (r.endPos - pos)) ∧
      StrictlyInc r.freshStarts ∧ InRange pos r.endPos r.freshStarts) ∧
    (∀ pos, pos ≤ toks.length →
      let r := parseBlockItemCached fuel toks pos
      pos ≤ r.endPos ∧ r.endPos ≤ toks.length ∧
      r.steps ≤ 32 * (r.endPos - pos) + 8 ∧
      (pos < r.endPos → r.steps + 2 ≤ 32 * (r.endPos - pos)) ∧
      StrictlyInc r.freshStarts ∧ InRange pos r.endPos r.freshStarts) ∧
    (∀ pos, pos ≤ toks.length →
      let r := parseBlockCached fuel toks pos
      pos ≤ r.endPos ∧ r.endPos ≤ toks.length ∧
      r.steps ≤ 32 * (r.endPos - pos) + 9 ∧
      StrictlyInc r.freshStarts ∧ InRange pos r.endPos r.freshStarts) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro pos hle; simp only [parsePrimaryCached]
      exact ⟨Nat.le_refl _, hle, by omega, by omega, trivial, inRange_nil _ _⟩
    · intro pos _ hle; simp only [parsePostfixCached]
      exact ⟨Nat.le_refl _, hle, by omega, by omega, trivial, inRange_nil _ _⟩
    · intro pos _ hle; simp only [parseBinopCached]
      exact ⟨Nat.le_refl _, hle, by omega, by omega, trivial, inRange_nil _ _⟩
    · intro pos hle; simp only [parseBlockItemCached]
      exact ⟨Nat.le_refl _, hle, by omega, by omega, trivial, inRange_nil _ _⟩
    · intro pos hle; simp only [parseBlockCached]
      exact ⟨Nat.le_refl _, hle, by omega, trivial, inRange_nil _ _⟩
  | succ f ih =>
    rcases ih with ⟨ihPrim, ihPost, ihBin, ihItem, ihBlk⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- parsePrimaryCached
      intro pos hle
      dsimp only
      simp only [parsePrimaryCached]
      cases htok : toks[pos]? with
      | none =>
        dsimp only
        exact ⟨Nat.le_refl _, hle, by omega, by omega, trivial, inRange_nil _ _⟩
      | some tk =>
        have hposLt := lt_length_of_getElem?_eq_some htok
        cases tk with
        | lit _ =>
          dsimp only
          refine ⟨by omega, by omega, by omega, fun _ => by omega, trivial, ?_⟩
          exact inRange_cons ⟨Nat.le_refl _, by omega⟩ (inRange_nil _ _)
        | ident _ =>
          dsimp only
          refine ⟨by omega, by omega, by omega, fun _ => by omega, trivial, ?_⟩
          exact inRange_cons ⟨Nat.le_refl _, by omega⟩ (inRange_nil _ _)
        | lParen =>
          dsimp only
          have ⟨h1a, h1b, h1s, _, h1i, h1r⟩ := ihPrim (pos + 1) (by omega)
          generalize parsePrimaryCached f toks (pos + 1) none = r1 at *
          have ⟨h2a, h2b, h2s, _, h2i, h2r⟩ := ihPost r1.endPos r1.val h1b
          generalize parsePostfixCached f toks r1.endPos r1.val = r2 at *
          have ⟨h3a, h3b, h3s, _, h3i, h3r⟩ := ihBin r2.endPos r2.val h2b
          generalize parseBinopCached f toks r2.endPos r2.val = r3 at *
          have hInc12 := strictlyInc_append h1i h2i h1r h2r
          have hRng12 := inRange_append h1a h2a h1r h2r
          have hInc123 := strictlyInc_append hInc12 h3i hRng12 h3r
          have hRng123 := inRange_append (Nat.le_trans h1a h2a) h3a hRng12 h3r
          cases hp : peekIs toks r3.endPos .rParen with
          | true =>
            have h3lt := lt_length_of_peekIs hp
            simp only [↓reduceIte]
            refine ⟨by omega, by omega, by omega, fun _ => by omega,
              strictlyInc_cons (by omega) hInc123 hRng123,
              inRange_cons ⟨Nat.le_refl _, by omega⟩ (inRange_mono (by omega) (by omega) hRng123)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨by omega, by omega, by omega, fun _ => by omega,
              strictlyInc_cons (by omega) hInc123 hRng123,
              inRange_cons ⟨Nat.le_refl _, by omega⟩ (inRange_mono (by omega) (Nat.le_refl _) hRng123)⟩
        | kwIf =>
          dsimp only
          have ⟨hca, hcb, hcs, _, hci, hcr⟩ := ihPrim (pos + 1) (by omega)
          generalize parsePrimaryCached f toks (pos + 1) none = rc at *
          cases hlb : peekIs toks rc.endPos .lBrace with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨by omega, hcb, by omega, fun _ => by omega,
              strictlyInc_cons (by omega) hci hcr,
              inRange_cons ⟨Nat.le_refl _, by omega⟩ (inRange_mono (by omega) (Nat.le_refl _) hcr)⟩
          | true =>
            have hclt := lt_length_of_peekIs hlb
            simp only [↓reduceIte]
            have ⟨hta, htb, hts, hti, htr⟩ := ihBlk (rc.endPos + 1) (by omega)
            generalize parseBlockCached f toks (rc.endPos + 1) = rt at *
            have hIncCT := strictlyInc_append hci hti hcr (inRange_mono (by omega) (Nat.le_refl _) htr)
            have hRngCT := inRange_append hca (by omega) hcr (inRange_mono (by omega) (Nat.le_refl _) htr)
            have hpA :
                let pair := if peekIs toks rt.endPos .rBrace then (rt.endPos + 1, ([] : List Diag))
                            else (rt.endPos, [Diag.expectedToken rt.endPos .rBrace])
                rt.endPos ≤ pair.1 ∧ pair.1 ≤ toks.length := by
              cases hrb : peekIs toks rt.endPos .rBrace with
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨Nat.le_refl _, htb⟩
              | true =>
                have hrlt := lt_length_of_peekIs hrb
                simp only [↓reduceIte]; omega
            dsimp only at hpA
            generalize (if peekIs toks rt.endPos .rBrace then (rt.endPos + 1, ([] : List Diag))
                        else (rt.endPos, [Diag.expectedToken rt.endPos .rBrace])) = pairA at *
            cases helse : (peekIs toks pairA.1 .kwElse && peekIs toks (pairA.1 + 1) .lBrace) with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨by omega, hpA.2, by omega, fun _ => by omega,
                strictlyInc_cons (by omega) hIncCT hRngCT,
                inRange_cons ⟨Nat.le_refl _, by omega⟩ (inRange_mono (by omega) hpA.1 hRngCT)⟩
            | true =>
              have helse1 : peekIs toks (pairA.1 + 1) .lBrace = true := (Bool.and_eq_true _ _).mp helse |>.2
              have hpA1lt := lt_length_of_peekIs helse1
              simp only [↓reduceIte]
              have ⟨hea, heb, hes, hei, her⟩ := ihBlk (pairA.1 + 2) (by omega)
              generalize parseBlockCached f toks (pairA.1 + 2) = re at *
              have hIncCTE := strictlyInc_append hIncCT hei
                (inRange_mono (Nat.le_refl _) (by omega) hRngCT) her
              have hRngCTE := inRange_append (by omega) hea
                (inRange_mono (Nat.le_refl _) (by omega) hRngCT) her
              have hpE :
                  let pairE := if peekIs toks re.endPos .rBrace then (re.endPos + 1, ([] : List Diag))
                               else (re.endPos, [Diag.expectedToken re.endPos .rBrace])
                  re.endPos ≤ pairE.1 ∧ pairE.1 ≤ toks.length := by
                cases hrb2 : peekIs toks re.endPos .rBrace with
                | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨Nat.le_refl _, heb⟩
                | true =>
                  have hr2lt := lt_length_of_peekIs hrb2
                  simp only [↓reduceIte]; omega
              dsimp only at hpE
              generalize (if peekIs toks re.endPos .rBrace then (re.endPos + 1, ([] : List Diag))
                          else (re.endPos, [Diag.expectedToken re.endPos .rBrace])) = pairE at *
              refine ⟨by omega, hpE.2, by omega, fun _ => by omega,
                strictlyInc_cons (by omega) hIncCTE hRngCTE,
                inRange_cons ⟨Nat.le_refl _, by omega⟩ (inRange_mono (by omega) hpE.1 hRngCTE)⟩
        | kwFor =>
          dsimp only
          have hp1B :
              let t1p := match toks[pos + 1]? with
                | some (.ident n) => (n, pos + 2, ([] : List Diag))
                | _ => (0, pos + 1, [Diag.expectedToken (pos + 1) (.ident 0)])
              pos + 1 ≤ t1p.2.1 ∧ t1p.2.1 ≤ toks.length := by
            cases hn : toks[pos + 1]? with
            | none => dsimp only; omega
            | some t1 =>
              cases t1 with
              | ident _ => dsimp only; have := lt_length_of_getElem?_eq_some hn; omega
              | _ => dsimp only; omega
          dsimp only at hp1B
          generalize (match toks[pos + 1]? with
            | some (.ident n) => (n, pos + 2, ([] : List Diag))
            | _ => (0, pos + 1, [Diag.expectedToken (pos + 1) (.ident 0)])) = t1p at *
          have hp2B :
              let t2p := if peekIs toks t1p.2.1 .kwIn then (t1p.2.1 + 1, ([] : List Diag))
                         else (t1p.2.1, [Diag.expectedToken t1p.2.1 .kwIn])
              t1p.2.1 ≤ t2p.1 ∧ t2p.1 ≤ toks.length := by
            cases hin : peekIs toks t1p.2.1 .kwIn with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨Nat.le_refl _, hp1B.2⟩
            | true => have := lt_length_of_peekIs hin; simp only [↓reduceIte]; omega
          dsimp only at hp2B
          generalize (if peekIs toks t1p.2.1 .kwIn then (t1p.2.1 + 1, ([] : List Diag))
                      else (t1p.2.1, [Diag.expectedToken t1p.2.1 .kwIn])) = t2p at *
          have ⟨hda, hdb, hds, _, hdi, hdr⟩ := ihPrim t2p.1 hp2B.2
          generalize parsePrimaryCached f toks t2p.1 none = rd at *
          cases hlb : peekIs toks rd.endPos .lBrace with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨by omega, hdb, by omega, fun _ => by omega,
              strictlyInc_cons (by omega) hdi hdr,
              inRange_cons ⟨Nat.le_refl _, by omega⟩ (inRange_mono (by omega) (Nat.le_refl _) hdr)⟩
          | true =>
            have hdlt := lt_length_of_peekIs hlb
            simp only [↓reduceIte]
            have ⟨hba, hbb, hbs, hbi, hbr⟩ := ihBlk (rd.endPos + 1) (by omega)
            generalize parseBlockCached f toks (rd.endPos + 1) = rb at *
            have hIncDB := strictlyInc_append hdi hbi hdr (inRange_mono (by omega) (Nat.le_refl _) hbr)
            have hRngDB := inRange_append hda (by omega) hdr (inRange_mono (by omega) (Nat.le_refl _) hbr)
            have hpE :
                let pairE := if peekIs toks rb.endPos .rBrace then (rb.endPos + 1, ([] : List Diag))
                             else (rb.endPos, [Diag.expectedToken rb.endPos .rBrace])
                rb.endPos ≤ pairE.1 ∧ pairE.1 ≤ toks.length := by
              cases hrb : peekIs toks rb.endPos .rBrace with
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨Nat.le_refl _, hbb⟩
              | true => have := lt_length_of_peekIs hrb; simp only [↓reduceIte]; omega
            dsimp only at hpE
            generalize (if peekIs toks rb.endPos .rBrace then (rb.endPos + 1, ([] : List Diag))
                        else (rb.endPos, [Diag.expectedToken rb.endPos .rBrace])) = pairE at *
            refine ⟨by omega, hpE.2, by omega, fun _ => by omega,
              strictlyInc_cons (by omega) hIncDB hRngDB,
              inRange_cons ⟨Nat.le_refl _, by omega⟩ (inRange_mono (by omega) hpE.1 hRngDB)⟩
        | _ =>
          dsimp only
          exact ⟨Nat.le_refl _, hle, by omega, by omega, trivial, inRange_nil _ _⟩
    · -- parsePostfixCached
      intro pos lhs hle
      dsimp only
      simp only [parsePostfixCached]
      cases htok : toks[pos]? with
      | none =>
        dsimp only
        exact ⟨Nat.le_refl _, hle, by omega, by omega, trivial, inRange_nil _ _⟩
      | some tk =>
        have hposLt := lt_length_of_getElem?_eq_some htok
        cases tk with
        | lParen =>
          dsimp only
          have ⟨h1a, h1b, h1s, _, h1i, h1r⟩ := ihPrim (pos + 1) (by omega)
          generalize parsePrimaryCached f toks (pos + 1) none = a1 at *
          have ⟨h2a, h2b, h2s, _, h2i, h2r⟩ := ihPost a1.endPos a1.val h1b
          generalize parsePostfixCached f toks a1.endPos a1.val = a2 at *
          have ⟨h3a, h3b, h3s, _, h3i, h3r⟩ := ihBin a2.endPos a2.val h2b
          generalize parseBinopCached f toks a2.endPos a2.val = a3 at *
          have hpN :
              let pairN := if peekIs toks a3.endPos .rParen then (a3.endPos + 1, ([] : List Diag))
                           else (a3.endPos, [Diag.expectedToken a3.endPos .rParen])
              a3.endPos ≤ pairN.1 ∧ pairN.1 ≤ toks.length := by
            cases hrp : peekIs toks a3.endPos .rParen with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨Nat.le_refl _, h3b⟩
            | true => have := lt_length_of_peekIs hrp; simp only [↓reduceIte]; omega
          dsimp only at hpN
          generalize (if peekIs toks a3.endPos .rParen then (a3.endPos + 1, ([] : List Diag))
                      else (a3.endPos, [Diag.expectedToken a3.endPos .rParen])) = pairN at *
          have ⟨hra, hrb, hrs, _, hri, hrr⟩ := ihPost pairN.1 (.call lhs a3.val) hpN.2
          generalize parsePostfixCached f toks pairN.1 (.call lhs a3.val) = rest at *
          have hInc12 := strictlyInc_append h1i h2i h1r h2r
          have hRng12 := inRange_append h1a h2a h1r h2r
          have hInc123 := strictlyInc_append hInc12 h3i hRng12 h3r
          have hRng123 := inRange_append (Nat.le_trans h1a h2a) h3a hRng12 h3r
          have hIncAll := strictlyInc_append hInc123 hri
            (inRange_mono (Nat.le_refl _) hpN.1 hRng123) hrr
          have hpN1 := hpN.1
          have hRngAll := inRange_append (by omega) hra
            (inRange_mono (lo' := pos) (by omega) hpN1 hRng123) hrr
          refine ⟨by omega, hrb, by omega, fun _ => by omega, hIncAll, hRngAll⟩
        | lBracket =>
          dsimp only
          have ⟨h1a, h1b, h1s, _, h1i, h1r⟩ := ihPrim (pos + 1) (by omega)
          generalize parsePrimaryCached f toks (pos + 1) none = a1 at *
          have ⟨h2a, h2b, h2s, _, h2i, h2r⟩ := ihPost a1.endPos a1.val h1b
          generalize parsePostfixCached f toks a1.endPos a1.val = a2 at *
          have ⟨h3a, h3b, h3s, _, h3i, h3r⟩ := ihBin a2.endPos a2.val h2b
          generalize parseBinopCached f toks a2.endPos a2.val = a3 at *
          have hpN :
              let pairN := if peekIs toks a3.endPos .rBracket then (a3.endPos + 1, ([] : List Diag))
                           else (a3.endPos, [Diag.expectedToken a3.endPos .rBracket])
              a3.endPos ≤ pairN.1 ∧ pairN.1 ≤ toks.length := by
            cases hrp : peekIs toks a3.endPos .rBracket with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨Nat.le_refl _, h3b⟩
            | true => have := lt_length_of_peekIs hrp; simp only [↓reduceIte]; omega
          dsimp only at hpN
          generalize (if peekIs toks a3.endPos .rBracket then (a3.endPos + 1, ([] : List Diag))
                      else (a3.endPos, [Diag.expectedToken a3.endPos .rBracket])) = pairN at *
          have ⟨hra, hrb, hrs, _, hri, hrr⟩ := ihPost pairN.1 (.index lhs a3.val) hpN.2
          generalize parsePostfixCached f toks pairN.1 (.index lhs a3.val) = rest at *
          have hInc12 := strictlyInc_append h1i h2i h1r h2r
          have hRng12 := inRange_append h1a h2a h1r h2r
          have hInc123 := strictlyInc_append hInc12 h3i hRng12 h3r
          have hRng123 := inRange_append (Nat.le_trans h1a h2a) h3a hRng12 h3r
          have hIncAll := strictlyInc_append hInc123 hri
            (inRange_mono (Nat.le_refl _) hpN.1 hRng123) hrr
          have hpN1 := hpN.1
          have hRngAll := inRange_append (by omega) hra
            (inRange_mono (lo' := pos) (by omega) hpN1 hRng123) hrr
          refine ⟨by omega, hrb, by omega, fun _ => by omega, hIncAll, hRngAll⟩
        | dot =>
          dsimp only
          cases hn : toks[pos + 1]? with
          | none =>
            dsimp only
            have ⟨hra, hrb, hrs, _, hri, hrr⟩ := ihPost (pos + 1) (.field lhs 0) (by omega)
            refine ⟨by omega, hrb, by omega, fun _ => by omega, hri,
              inRange_mono (by omega) (Nat.le_refl _) hrr⟩
          | some tk1 =>
            have hlt1 := lt_length_of_getElem?_eq_some hn
            cases tk1 with
            | ident n =>
              dsimp only
              have ⟨hra, hrb, hrs, _, hri, hrr⟩ := ihPost (pos + 2) (.field lhs n) (by omega)
              refine ⟨by omega, hrb, by omega, fun _ => by omega, hri,
                inRange_mono (by omega) (Nat.le_refl _) hrr⟩
            | _ =>
              dsimp only
              have ⟨hra, hrb, hrs, _, hri, hrr⟩ := ihPost (pos + 1) (.field lhs 0) (by omega)
              refine ⟨by omega, hrb, by omega, fun _ => by omega, hri,
                inRange_mono (by omega) (Nat.le_refl _) hrr⟩
        | _ =>
          dsimp only
          exact ⟨Nat.le_refl _, hle, by omega, by omega, trivial, inRange_nil _ _⟩
    · -- parseBinopCached
      intro pos lhs hle
      dsimp only
      simp only [parseBinopCached]
      cases htok : toks[pos]? with
      | none =>
        simp only [Option.bind_none]
        exact ⟨Nat.le_refl _, hle, by omega, by omega, trivial, inRange_nil _ _⟩
      | some tk =>
        have hposLt := lt_length_of_getElem?_eq_some htok
        simp only [Option.bind_some]
        cases hop : tokToBinOp tk with
        | none =>
          dsimp only
          exact ⟨Nat.le_refl _, hle, by omega, by omega, trivial, inRange_nil _ _⟩
        | some op =>
          dsimp only
          have ⟨h1a, h1b, h1s, _, h1i, h1r⟩ := ihPrim (pos + 1) (by omega)
          generalize parsePrimaryCached f toks (pos + 1) none = r1 at *
          have ⟨h2a, h2b, h2s, _, h2i, h2r⟩ := ihPost r1.endPos r1.val h1b
          generalize parsePostfixCached f toks r1.endPos r1.val = r2 at *
          have ⟨h3a, h3b, h3s, _, h3i, h3r⟩ := ihBin r2.endPos (.binop op lhs r2.val) h2b
          generalize parseBinopCached f toks r2.endPos (.binop op lhs r2.val) = r3 at *
          have hInc12 := strictlyInc_append h1i h2i h1r h2r
          have hRng12 := inRange_append h1a h2a h1r h2r
          have hIncAll := strictlyInc_append hInc12 h3i hRng12 h3r
          have hRngAll := inRange_append (by omega) h3a
            (inRange_mono (lo' := pos) (by omega) (Nat.le_refl _) hRng12) h3r
          refine ⟨by omega, h3b, by omega, fun _ => by omega, hIncAll, hRngAll⟩
    · -- parseBlockItemCached
      intro pos hle
      dsimp only
      simp only [parseBlockItemCached]
      cases hctl : (peekIs toks pos .kwIf || peekIs toks pos .kwFor) with
      | true =>
        simp only [↓reduceIte]
        have ⟨hpa, hpb, hps, hpsGt, hpi, hpr⟩ := ihPrim pos hle
        generalize parsePrimaryCached f toks pos none = rp at *
        cases hopt : isOptSemiCtrlExpr rp.val with
        | true =>
          simp only [↓reduceIte]
          cases hsemi : peekIs toks rp.endPos .semi with
          | true =>
            have hslt := lt_length_of_peekIs hsemi
            simp only [↓reduceIte]
            refine ⟨by omega, by omega, by omega, fun _ => by omega, hpi,
              inRange_mono (Nat.le_refl _) (by omega) hpr⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hend : atBlockEnd toks rp.endPos with
            | true =>
              simp only [↓reduceIte]
              refine ⟨hpa, hpb, by omega, fun hlt => by have := hpsGt hlt; omega, hpi, hpr⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases hnext : toks[rp.endPos]? with
              | none =>
                dsimp only
                refine ⟨hpa, hpb, by omega, fun hlt => by have := hpsGt hlt; omega, hpi, hpr⟩
              | some t =>
                dsimp only
                cases hcont : (!isExprContinuationTok t) with
                | true =>
                  simp only [↓reduceIte]
                  refine ⟨hpa, hpb, by omega, fun hlt => by have := hpsGt hlt; omega, hpi, hpr⟩
                | false =>
                  -- Cache hit path: `r1.freshStarts = []`, `r1.steps = 1`, `r1.endPos = rp.endPos`!
                  simp only [Bool.false_eq_true, ↓reduceIte, parsePrimaryCached, beq_self_eq_true,
                    List.append_nil]
                  have ⟨h2a, h2b, h2s, h2sGt, h2i, h2r⟩ := ihPost rp.endPos rp.val hpb
                  generalize parsePostfixCached f toks rp.endPos rp.val = r2 at *
                  have ⟨h3a, h3b, h3s, h3sGt, h3i, h3r⟩ := ihBin r2.endPos r2.val h2b
                  generalize parseBinopCached f toks r2.endPos r2.val = r3 at *
                  have hIncP2 := strictlyInc_append hpi h2i hpr h2r
                  have hRngP2 := inRange_append hpa h2a hpr h2r
                  have hIncAll := strictlyInc_append hIncP2 h3i hRngP2 h3r
                  have hRngAll := inRange_append (Nat.le_trans hpa h2a) h3a hRngP2 h3r
                  have hStepBound : (pos < r3.endPos →
                      1 + rp.steps + 1 + 1 + r2.steps + r3.steps + 2 ≤ 32 * (r3.endPos - pos)) := by
                    intro hlt
                    by_cases hp1 : pos < rp.endPos
                    · have := hpsGt hp1; omega
                    · by_cases hp2 : rp.endPos < r2.endPos
                      · have := h2sGt hp2; omega
                      · have hp3 : r2.endPos < r3.endPos := by omega
                        have := h3sGt hp3; omega
                  cases hsemi2 : peekIs toks r3.endPos .semi with
                  | true =>
                    have hslt := lt_length_of_peekIs hsemi2
                    simp only [↓reduceIte]
                    refine ⟨by omega, by omega, by omega, fun _ => by omega, hIncAll,
                      inRange_mono (Nat.le_refl _) (by omega) hRngAll⟩
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    cases hend2 : atBlockEnd toks r3.endPos with
                    | true =>
                      simp only [↓reduceIte]
                      exact ⟨by omega, h3b, by omega, hStepBound, hIncAll, hRngAll⟩
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      exact ⟨by omega, h3b, by omega, hStepBound, hIncAll, hRngAll⟩
        | false =>
          -- Non-opt-semi control expr cache hit path
          simp only [Bool.false_eq_true, ↓reduceIte, parsePrimaryCached, beq_self_eq_true,
            List.append_nil]
          have ⟨h2a, h2b, h2s, h2sGt, h2i, h2r⟩ := ihPost rp.endPos rp.val hpb
          generalize parsePostfixCached f toks rp.endPos rp.val = r2 at *
          have ⟨h3a, h3b, h3s, h3sGt, h3i, h3r⟩ := ihBin r2.endPos r2.val h2b
          generalize parseBinopCached f toks r2.endPos r2.val = r3 at *
          have hIncP2 := strictlyInc_append hpi h2i hpr h2r
          have hRngP2 := inRange_append hpa h2a hpr h2r
          have hIncAll := strictlyInc_append hIncP2 h3i hRngP2 h3r
          have hRngAll := inRange_append (Nat.le_trans hpa h2a) h3a hRngP2 h3r
          have hStepBound : (pos < r3.endPos →
              1 + rp.steps + 1 + 1 + r2.steps + r3.steps + 2 ≤ 32 * (r3.endPos - pos)) := by
            intro hlt
            by_cases hp1 : pos < rp.endPos
            · have := hpsGt hp1; omega
            · by_cases hp2 : rp.endPos < r2.endPos
              · have := h2sGt hp2; omega
              · have hp3 : r2.endPos < r3.endPos := by omega
                have := h3sGt hp3; omega
          cases hsemi2 : peekIs toks r3.endPos .semi with
          | true =>
            have hslt := lt_length_of_peekIs hsemi2
            simp only [↓reduceIte]
            refine ⟨by omega, by omega, by omega, fun _ => by omega, hIncAll,
              inRange_mono (Nat.le_refl _) (by omega) hRngAll⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hend2 : atBlockEnd toks r3.endPos with
            | true =>
              simp only [↓reduceIte]
              exact ⟨by omega, h3b, by omega, hStepBound, hIncAll, hRngAll⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases heq : (r3.endPos == pos) with
              | true =>
                have hposEq : r3.endPos = pos := beq_iff_eq.mp heq
                have hlt := lt_length_of_not_atBlockEnd hend2
                simp only [↓reduceIte]
                refine ⟨by omega, by omega, by omega, fun _ => by omega, hIncAll,
                  inRange_mono (Nat.le_refl _) (by omega) hRngAll⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact ⟨by omega, h3b, by omega, hStepBound, hIncAll, hRngAll⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨h1a, h1b, h1s, h1sGt, h1i, h1r⟩ := ihPrim pos hle
        generalize parsePrimaryCached f toks pos none = r1 at *
        have ⟨h2a, h2b, h2s, h2sGt, h2i, h2r⟩ := ihPost r1.endPos r1.val h1b
        generalize parsePostfixCached f toks r1.endPos r1.val = r2 at *
        have ⟨h3a, h3b, h3s, h3sGt, h3i, h3r⟩ := ihBin r2.endPos r2.val h2b
        generalize parseBinopCached f toks r2.endPos r2.val = r3 at *
        have hInc12 := strictlyInc_append h1i h2i h1r h2r
        have hRng12 := inRange_append h1a h2a h1r h2r
        have hIncAll := strictlyInc_append hInc12 h3i hRng12 h3r
        have hRngAll := inRange_append (Nat.le_trans h1a h2a) h3a hRng12 h3r
        have hStepBound : (pos < r3.endPos →
            1 + 1 + r1.steps + r2.steps + r3.steps + 2 ≤ 32 * (r3.endPos - pos)) := by
          intro hlt
          by_cases hp1 : pos < r1.endPos
          · have := h1sGt hp1; omega
          · by_cases hp2 : r1.endPos < r2.endPos
            · have := h2sGt hp2; omega
            · have hp3 : r2.endPos < r3.endPos := by omega
              have := h3sGt hp3; omega
        cases hsemi2 : peekIs toks r3.endPos .semi with
        | true =>
          have hslt := lt_length_of_peekIs hsemi2
          simp only [↓reduceIte]
          refine ⟨by omega, by omega, by omega, fun _ => by omega, hIncAll,
            inRange_mono (Nat.le_refl _) (by omega) hRngAll⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hend2 : atBlockEnd toks r3.endPos with
          | true =>
            simp only [↓reduceIte]
            exact ⟨by omega, h3b, by omega, hStepBound, hIncAll, hRngAll⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases heq : (r3.endPos == pos) with
            | true =>
              have hposEq : r3.endPos = pos := beq_iff_eq.mp heq
              have hlt := lt_length_of_not_atBlockEnd hend2
              simp only [↓reduceIte]
              refine ⟨by omega, by omega, by omega, fun _ => by omega, hIncAll,
                inRange_mono (Nat.le_refl _) (by omega) hRngAll⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨by omega, h3b, by omega, hStepBound, hIncAll, hRngAll⟩
    · -- parseBlockCached
      intro pos hle
      dsimp only
      simp only [parseBlockCached]
      cases hend : atBlockEnd toks pos with
      | true =>
        simp only [↓reduceIte]
        exact ⟨Nat.le_refl _, hle, by omega, trivial, inRange_nil _ _⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨hia, hib, his, hisGt, hii, hir⟩ := ihItem pos hle
        generalize parseBlockItemCached f toks pos = ri at *
        by_cases hprog : ri.endPos ≤ pos
        · simp only [hprog, ↓reduceIte]
          exact ⟨hia, hib, by omega, hii, hir⟩
        · simp only [hprog, ↓reduceIte]
          have hlt : pos < ri.endPos := by omega
          have hisSurplus := hisGt hlt
          have ⟨hra, hrb, hrs, hri, hrr⟩ := ihBlk ri.endPos hib
          exact ⟨by omega, hrb, by omega,
            strictlyInc_append hii hri hir hrr,
            inRange_append hia hra hir hrr⟩

/-- Linear Step Bound Theorem: for EVERY token stream `toks` (valid, malformed, or truncated),
    `parseCached toks` executes at most `32 * toks.length + 9` total steps! -/
theorem parseCached_linear_steps (toks : List Tok) :
    (parseCached toks).steps ≤ 32 * toks.length + 9 := by
  have ⟨_, hEnd, hSteps, _, _⟩ :=
    (parseCached_linear_and_nodup_invariants (3 * toks.length + 4) toks).2.2.2.2 0 (Nat.zero_le _)
  unfold parseCached
  omega

/-- At-Most-Once Primary-Start Theorem: for EVERY token stream `toks` and EVERY token position `p`,
    `parseCached toks` freshly parses a primary expression at position `p` AT MOST ONCE! -/
theorem parseCached_primary_at_most_once (toks : List Tok) (p : Nat) :
    countPos p (parseCached toks).freshStarts ≤ 1 := by
  have ⟨_, _, _, hInc, _⟩ :=
    (parseCached_linear_and_nodup_invariants (3 * toks.length + 4) toks).2.2.2.2 0 (Nat.zero_le _)
  exact strictlyInc_count_le_one hInc p

/-- Total Fresh Primary Parses Bound: `parseCached toks` performs at most `toks.length`
    fresh primary parses across the entire token stream. -/
theorem parseCached_freshStarts_le_length (toks : List Tok) :
    (parseCached toks).freshStarts.length ≤ toks.length := by
  have ⟨_, hEnd, _, hInc, hRng⟩ :=
    (parseCached_linear_and_nodup_invariants (3 * toks.length + 4) toks).2.2.2.2 0 (Nat.zero_le _)
  have hlen := strictlyInc_length_le_range hInc hRng
  unfold parseCached at *
  omega

/-! ## 7. Exponential Blowup Lower Bound for `parseUncached` on Nested `if` Expressions -/

/-- Family of `d`-deep nested `if` expressions with trailing `+ 1` continuation:
    - `nestedIf 0 = 1`
    - `nestedIf (d + 1) = if x0 { nestedIf d } else { 0 } + 1` -/
def nestedIf : Nat → List Tok
  | 0 => [.lit 1]
  | d + 1 =>
    [.kwIf, .ident 0, .lBrace] ++ nestedIf d ++
      [.rBrace, .kwElse, .lBrace, .lit 0, .rBrace, .plus, .lit 1]

/-- Exact token length of `nestedIf d` is strictly linear: `10 * d + 1`. -/
theorem nestedIf_length (d : Nat) : (nestedIf d).length = 10 * d + 1 := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp [nestedIf, List.length_append, ih]
    omega

/-- Helper: indexing into `pre ++ mid ++ suf` at `pre.length + i` when `i < mid.length`. -/
theorem getElem?_pre_mid_suf {α : Type} (pre mid suf : List α) (i : Nat) (hi : i < mid.length) :
    (pre ++ mid ++ suf)[pre.length + i]? = mid[i]? := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left hi]

theorem getElem?_pre_mid_suf_exact {α : Type} (pre mid suf : List α) :
    (pre ++ mid ++ suf)[pre.length + mid.length]? = suf[0]? := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

/-- Structural induction proving `parseBlockItemUncached` on `nestedIf d` embedded at `pre.length`
    (followed by `}` or EOF) consumes the entire `nestedIf d` AND takes at least `2 ^ d` steps! -/
theorem parseBlockItemUncached_nestedIf_exp :
    ∀ (d fuel : Nat) (pre suf : List Tok),
      3 * d + 4 ≤ fuel →
      (suf = [] ∨ ∃ suf', suf = .rBrace :: suf') →
      let toks := pre ++ nestedIf d ++ suf
      let r := parseBlockItemUncached fuel toks pre.length
      r.endPos = pre.length + (nestedIf d).length ∧ r.steps ≥ 2 ^ d := by
  intro d
  induction d with
  | zero =>
    intro fuel pre suf hfuel hsuf
    dsimp only
    cases fuel with
    | zero => omega
    | succ f1 =>
      cases f1 with
      | zero => omega
      | succ f2 =>
        have h0 : (pre ++ nestedIf 0 ++ suf)[pre.length]? = some (.lit 1) := by
          simp [nestedIf]
        have h1 : (pre ++ nestedIf 0 ++ suf)[pre.length + 1]? = suf[0]? := by
          simpa [nestedIf] using getElem?_pre_mid_suf_exact pre [.lit 1] suf
        have hAtEnd : atBlockEnd (pre ++ nestedIf 0 ++ suf) (pre.length + 1) = true := by
          unfold atBlockEnd; rw [h1]
          rcases hsuf with rfl | ⟨_, rfl⟩ <;> rfl
        have hNotSemi : peekIs (pre ++ nestedIf 0 ++ suf) (pre.length + 1) .semi = false := by
          unfold peekIs; rw [h1]
          rcases hsuf with rfl | ⟨_, rfl⟩ <;> rfl
        have hPost : parsePostfixUncached (f2 + 1) (pre ++ nestedIf 0 ++ suf) (pre.length + 1) (.lit 1) =
            ⟨.lit 1, pre.length + 1, [], 1, []⟩ := by
          simp only [parsePostfixUncached, h1]
          rcases hsuf with rfl | ⟨_, rfl⟩ <;> rfl
        have hBin : parseBinopUncached (f2 + 1) (pre ++ nestedIf 0 ++ suf) (pre.length + 1) (.lit 1) =
            ⟨.lit 1, pre.length + 1, [], 1, []⟩ := by
          simp only [parseBinopUncached, h1]
          rcases hsuf with rfl | ⟨_, rfl⟩ <;> rfl
        have hNotIf : peekIs (pre ++ nestedIf 0 ++ suf) pre.length .kwIf = false := by
          unfold peekIs; rw [h0]; rfl
        have hNotFor : peekIs (pre ++ nestedIf 0 ++ suf) pre.length .kwFor = false := by
          unfold peekIs; rw [h0]; rfl
        simp only [parseBlockItemUncached, hNotIf, hNotFor, Bool.false_or, Bool.false_eq_true,
          ↓reduceIte, parsePrimaryUncached, h0, hPost, hBin, hNotSemi, hAtEnd]
        refine ⟨?_, by omega⟩
        simp [nestedIf]
  | succ k ih =>
    intro fuel pre suf hfuel hsuf
    dsimp only
    cases fuel with
    | zero => omega
    | succ f1 =>
      cases f1 with
      | zero => omega
      | succ f2 =>
        cases f2 with
        | zero => omega
        | succ f3 =>
          cases f3 with
          | zero => omega
          | succ f4 =>
            let toks := pre ++ nestedIf (k + 1) ++ suf
            let preIn := pre ++ [.kwIf, .ident 0, .lBrace]
            let sufIn := [.rBrace, .kwElse, .lBrace, .lit 0, .rBrace, .plus, .lit 1] ++ suf
            have hToksEq : toks = preIn ++ nestedIf k ++ sufIn := by
              simp only [toks, preIn, sufIn, nestedIf, List.append_assoc]
            have hPreInLen : preIn.length = pre.length + 3 := by
              simp [preIn]
            have ht0 : toks[pre.length]? = some .kwIf := by simp [toks, nestedIf]
            have ht1 : toks[pre.length + 1]? = some (.ident 0) := by simp [toks, nestedIf]
            have ht2 : toks[pre.length + 2]? = some .lBrace := by simp [toks, nestedIf]
            have hIH := ih (f4 + 1) preIn sufIn (by omega) (Or.inr ⟨_, rfl⟩)
            dsimp only at hIH
            rw [← hToksEq, hPreInLen] at hIH
            rcases hIH with ⟨hInnerEnd, hInnerSteps⟩
            let pAfterInner := pre.length + 3 + (nestedIf k).length
            have hSufAt : ∀ j, toks[pAfterInner + j]? = sufIn[j]? := by
              intro j
              rw [hToksEq, List.append_assoc, List.getElem?_append_right (by rw [hPreInLen]; omega)]
              have hsub : pAfterInner + j - preIn.length = (nestedIf k).length + j := by
                rw [hPreInLen]; omega
              rw [hsub, List.getElem?_append_right (Nat.le_add_right _ _)]
              simp
            have ha0 : toks[pAfterInner]? = some .rBrace := by simpa [sufIn] using hSufAt 0
            have ha1 : toks[pAfterInner + 1]? = some .kwElse := by simpa [sufIn] using hSufAt 1
            have ha2 : toks[pAfterInner + 2]? = some .lBrace := by simpa [sufIn] using hSufAt 2
            have ha3 : toks[pAfterInner + 3]? = some (.lit 0) := by simpa [sufIn] using hSufAt 3
            have ha4 : toks[pAfterInner + 4]? = some .rBrace := by simpa [sufIn] using hSufAt 4
            have ha5 : toks[pAfterInner + 5]? = some .plus := by simpa [sufIn] using hSufAt 5
            have ha6 : toks[pAfterInner + 6]? = some (.lit 1) := by simpa [sufIn] using hSufAt 6
            have ha7 : toks[pAfterInner + 7]? = suf[0]? := by simpa [sufIn] using hSufAt 7
            have hInnerNotEnd : atBlockEnd toks (pre.length + 3) = false := by
              cases k with
              | zero =>
                have h3 : toks[pre.length + 3]? = some (.lit 1) := by
                  rw [hToksEq, ← hPreInLen]; simp [nestedIf]
                simp [atBlockEnd, h3]
              | succ k' =>
                have h3 : toks[pre.length + 3]? = some .kwIf := by
                  rw [hToksEq, ← hPreInLen]; simp [nestedIf]
                simp [atBlockEnd, h3]
            have hPrimStep :
                let rp := parsePrimaryUncached (f4 + 3) toks pre.length
                isOptSemiCtrlExpr rp.val = true ∧
                rp.endPos = pAfterInner + 5 ∧
                rp.steps ≥ 2 ^ k := by
              have hBlkThen :
                  (parseBlockUncached (f4 + 2) toks (pre.length + 3)).endPos = pAfterInner ∧
                  (parseBlockUncached (f4 + 2) toks (pre.length + 3)).steps ≥ 2 ^ k := by
                have hEnd0 : atBlockEnd toks pAfterInner = true := by simp [atBlockEnd, ha0]
                have hProg : ¬ (pre.length + 3 + (nestedIf k).length ≤ pre.length + 3) := by
                  rw [nestedIf_length]; omega
                rw [show f4 + 2 = (f4 + 1) + 1 from rfl]
                simp only [parseBlockUncached, hInnerNotEnd, Bool.false_eq_true, ↓reduceIte,
                  hInnerEnd, hProg]
                rw [show pre.length + 3 + (nestedIf k).length = pAfterInner from rfl]
                simp only [hEnd0, ↓reduceIte]
                exact ⟨trivial, by omega⟩
              have hBlkElse :
                  (parseBlockUncached (f4 + 2) toks (pAfterInner + 3)).endPos = pAfterInner + 4 := by
                have hNotEnd3 : atBlockEnd toks (pAfterInner + 3) = false := by simp [atBlockEnd, ha3]
                have hEnd4 : atBlockEnd toks (pAfterInner + 4) = true := by simp [atBlockEnd, ha4]
                have hNotSemi4 : peekIs toks (pAfterInner + 4) .semi = false := by simp [peekIs, ha4]
                have hItem3 : (parseBlockItemUncached (f4 + 1) toks (pAfterInner + 3)).endPos = pAfterInner + 4 := by
                  have hNotIf3 : peekIs toks (pAfterInner + 3) .kwIf = false := by simp [peekIs, ha3]
                  have hNotFor3 : peekIs toks (pAfterInner + 3) .kwFor = false := by simp [peekIs, ha3]
                  cases f4 with
                  | zero =>
                    have hNotSemi3 : peekIs toks (pAfterInner + 3) .semi = false := by simp [peekIs, ha3]
                    simp [parseBlockItemUncached, hNotIf3, hNotFor3, parsePrimaryUncached,
                      parsePostfixUncached, parseBinopUncached, hNotSemi3, hNotEnd3]
                  | succ f5 =>
                    simp [parseBlockItemUncached, hNotIf3, hNotFor3, parsePrimaryUncached, ha3,
                      parsePostfixUncached, parseBinopUncached, ha4, tokToBinOp, hNotSemi4, hEnd4]
                have hNil4 : parseBlockUncached (f4 + 1) toks (pAfterInner + 4) =
                    ⟨.nil, pAfterInner + 4, [], 1, []⟩ := by
                  simp [parseBlockUncached, hEnd4]
                have hProg3 : ¬ (pAfterInner + 4 ≤ pAfterInner + 3) := by omega
                rw [show f4 + 2 = (f4 + 1) + 1 from rfl]
                simp only [parseBlockUncached, hNotEnd3, Bool.false_eq_true, ↓reduceIte,
                  hItem3, hProg3, hNil4]
              have hCond : parsePrimaryUncached (f4 + 2) toks (pre.length + 1) =
                  ⟨.var 0, pre.length + 2, [], 1, [pre.length + 1]⟩ := by
                rw [show f4 + 2 = (f4 + 1) + 1 from rfl]
                simp [parsePrimaryUncached, ht1]
              have hLb2 : peekIs toks (pre.length + 2) .lBrace = true := by simp [peekIs, ht2]
              have hRb0 : peekIs toks pAfterInner .rBrace = true := by simp [peekIs, ha0]
              have hEl1 : peekIs toks (pAfterInner + 1) .kwElse = true := by simp [peekIs, ha1]
              have hLb2' : peekIs toks (pAfterInner + 1 + 1) .lBrace = true := by
                simpa [Nat.add_assoc] using (show peekIs toks (pAfterInner + 2) .lBrace = true by simp [peekIs, ha2])
              have hRb4 : peekIs toks (pAfterInner + 4) .rBrace = true := by simp [peekIs, ha4]
              have hBlkElse' : (parseBlockUncached (f4 + 2) toks (pAfterInner + 1 + 2)).endPos = pAfterInner + 4 := by
                simpa [Nat.add_assoc] using hBlkElse
              have hBlkThen' : (parseBlockUncached (f4 + 2) toks (pre.length + 2 + 1)).endPos = pAfterInner := by
                simpa [Nat.add_assoc] using hBlkThen.1
              have hTsteps' : (parseBlockUncached (f4 + 2) toks (pre.length + 2 + 1)).steps ≥ 2 ^ k := by
                simpa [Nat.add_assoc] using hBlkThen.2
              dsimp only
              rw [show f4 + 3 = (f4 + 2) + 1 from rfl]
              simp only [parsePrimaryUncached, ht0, hCond, hLb2, ↓reduceIte, hBlkThen',
                hRb0, hEl1, hLb2', Bool.and_self, hBlkElse', hRb4, isOptSemiCtrlExpr]
              exact ⟨trivial, trivial, by omega⟩
            have hPost5 : parsePostfixUncached (f4 + 3) toks (pAfterInner + 5)
                (parsePrimaryUncached (f4 + 3) toks pre.length).val =
                ⟨(parsePrimaryUncached (f4 + 3) toks pre.length).val, pAfterInner + 5, [], 1, []⟩ := by
              rw [show f4 + 3 = (f4 + 2) + 1 from rfl]
              simp [parsePostfixUncached, ha5]
            have hEnd7 : atBlockEnd toks (pAfterInner + 7) = true := by
              unfold atBlockEnd; rw [ha7]
              rcases hsuf with rfl | ⟨_, rfl⟩ <;> rfl
            have hNotSemi7 : peekIs toks (pAfterInner + 7) .semi = false := by
              unfold peekIs; rw [ha7]
              rcases hsuf with rfl | ⟨_, rfl⟩ <;> rfl
            have hPost7 : parsePostfixUncached (f4 + 2) toks (pAfterInner + 7) (.lit 1) =
                ⟨.lit 1, pAfterInner + 7, [], 1, []⟩ := by
              rw [show f4 + 2 = (f4 + 1) + 1 from rfl]
              simp only [parsePostfixUncached, ha7]
              rcases hsuf with rfl | ⟨_, rfl⟩ <;> rfl
            have hBin7 : parseBinopUncached (f4 + 2) toks (pAfterInner + 7)
                (.binop .add (parsePrimaryUncached (f4 + 3) toks pre.length).val (.lit 1)) =
                ⟨.binop .add (parsePrimaryUncached (f4 + 3) toks pre.length).val (.lit 1),
                  pAfterInner + 7, [], 1, []⟩ := by
              rw [show f4 + 2 = (f4 + 1) + 1 from rfl]
              simp only [parseBinopUncached, ha7]
              rcases hsuf with rfl | ⟨_, rfl⟩ <;> rfl
            have hBin5 : (parseBinopUncached (f4 + 3) toks (pAfterInner + 5)
                (parsePrimaryUncached (f4 + 3) toks pre.length).val).endPos = pAfterInner + 7 := by
              have ha6' : toks[pAfterInner + 5 + 1]? = some (.lit 1) := by simpa [Nat.add_assoc] using ha6
              have hPrim6 : parsePrimaryUncached (f4 + 2) toks (pAfterInner + 5 + 1) =
                  ⟨.lit 1, pAfterInner + 7, [], 1, [pAfterInner + 5 + 1]⟩ := by
                rw [show f4 + 2 = (f4 + 1) + 1 from rfl]
                simp [parsePrimaryUncached, ha6']
              rw [show f4 + 3 = (f4 + 2) + 1 from rfl]
              simp only [parseBinopUncached, ha5, Option.bind_some, tokToBinOp, hPrim6, hPost7, hBin7]
            have hIsIf : peekIs toks pre.length .kwIf = true := by simp [peekIs, ht0]
            have hNotSemi5 : peekIs toks (pAfterInner + 5) .semi = false := by simp [peekIs, ha5]
            have hNotEnd5 : atBlockEnd toks (pAfterInner + 5) = false := by simp [atBlockEnd, ha5]
            rcases hPrimStep with ⟨hOpt, hPrimEnd, hPrimSteps⟩
            change (parseBlockItemUncached ((f4 + 3) + 1) toks pre.length).endPos =
                pre.length + (nestedIf (k + 1)).length ∧
              (parseBlockItemUncached ((f4 + 3) + 1) toks pre.length).steps ≥ 2 ^ (k + 1)
            simp only [parseBlockItemUncached, hIsIf, Bool.true_or, ↓reduceIte,
              hOpt, hPrimEnd, hNotSemi5, Bool.false_eq_true, hNotEnd5, ha5,
              isExprContinuationTok, Bool.not_true, hPost5, hBin5, hNotSemi7, hEnd7]
            refine ⟨?_, ?_⟩
            · simp only [pAfterInner, nestedIf, List.length_append, List.length_cons, List.length_nil]
              omega
            · have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
                rw [Nat.pow_succ]; omega
              omega

/-- Exponential Blowup Theorem for `parseUncached`:
    on `d`-deep nested `if` expressions (`nestedIf d`, length `10 * d + 1`),
    `parseUncached` executes AT LEAST `2 ^ d` steps! -/
theorem parseUncached_nestedIf_exponential (d : Nat) :
    (parseUncached (nestedIf d)).steps ≥ 2 ^ d := by
  unfold parseUncached
  have hlen := nestedIf_length d
  have hfuel : 3 * d + 4 ≤ 3 * (nestedIf d).length + 3 := by omega
  have hItem := parseBlockItemUncached_nestedIf_exp d (3 * (nestedIf d).length + 3) [] [] hfuel (Or.inl rfl)
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at hItem
  have hNotEnd : atBlockEnd (nestedIf d) 0 = false := by
    cases d <;> rfl
  have hProg : ¬ (parseBlockItemUncached (3 * (nestedIf d).length + 3) (nestedIf d) 0).endPos ≤ 0 := by
    rw [hItem.1, hlen]; omega
  simp only [parseBlockUncached, hNotEnd, Bool.false_eq_true, ↓reduceIte, hProg]
  omega

/-- Combined S45 Main Theorem: on `nestedIf d`, `parseCached` and `parseUncached` produce the
    EXACT same `(BlockItems, endPos, Diagnostics)`, while `parseUncached` suffers exponential
    `≥ 2 ^ d` blowup and `parseCached` runs in strictly linear `≤ 320 * d + 41` steps
    parsing every primary start position at most once! -/
theorem s45_cached_eliminates_exponential_blowup (d : Nat) :
    ParseRes.equiv (parseCached (nestedIf d)) (parseUncached (nestedIf d)) ∧
    (parseUncached (nestedIf d)).steps ≥ 2 ^ d ∧
    (parseCached (nestedIf d)).steps ≤ 320 * d + 41 ∧
    (∀ p, countPos p (parseCached (nestedIf d)).freshStarts ≤ 1) := by
  refine ⟨parseCached_equiv_parseUncached (nestedIf d),
    parseUncached_nestedIf_exponential d, ?_,
    parseCached_primary_at_most_once (nestedIf d)⟩
  have hlin := parseCached_linear_steps (nestedIf d)
  have hlen := nestedIf_length d
  omega

/-- Concrete Separation Witness (`d = 14`): `parseUncached` takes `≥ 16384` steps while
    `parseCached` takes `≤ 4521` steps on the exact same 141-token input. -/
theorem s45_concrete_separation_d14 :
    (parseCached (nestedIf 14)).steps < (parseUncached (nestedIf 14)).steps := by
  have ⟨_, hexp, hlin, _⟩ := s45_cached_eliminates_exponential_blowup 14
  omega

/-! ## 8. `S46` Continuation Disambiguation After Braced `if`/`for` -/

/-- Exact overlap characterization: a token can BOTH continue a preceding `if`/`for` expression
    AND begin a new standalone expression statement iff it is in `{ `(`, `[`, `-` }`. -/
theorem s46_ambiguous_iff_overlap (t : Tok) :
    isAmbiguousS46Tok t = true ↔
      (isExprContinuationTok t = true ∧ canStartExprStmt t = true) := by
  cases t <;> simp [isAmbiguousS46Tok, isExprContinuationTok, canStartExprStmt]

/-- Unambiguity predicate for omitting `;` after a braced `if`/`for` statement:
    no token at the next position can simultaneously continue the expression and start a new statement. -/
def CanOmitSemiUnambiguously (next : Option Tok) : Prop :=
  ¬ (∃ t, next = some t ∧ isExprContinuationTok t = true ∧ canStartExprStmt t = true)

/-- Main `S46` Theorem: after a braced `if`/`for` statement, omitting `;` is unambiguous
    if and only if the next token is NOT in `{ `(`, `[`, `-` }`! -/
theorem s46_omit_semi_unambiguous_iff (next : Option Tok) :
    CanOmitSemiUnambiguously next ↔
      (next ≠ some .lParen ∧ next ≠ some .lBracket ∧ next ≠ some .minus) := by
  cases next with
  | none =>
    constructor
    · intro _; exact ⟨by decide, by decide, by decide⟩
    · intro _ ⟨t, ht, _, _⟩; cases ht
  | some t =>
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · intro heq; cases heq; exact h ⟨.lParen, rfl, rfl, rfl⟩
      · intro heq; cases heq; exact h ⟨.lBracket, rfl, rfl, rfl⟩
      · intro heq; cases heq; exact h ⟨.minus, rfl, rfl, rfl⟩
    · intro ⟨h1, h2, h3⟩ ⟨t', ht', hcont, hstart⟩
      cases ht'
      have hamb := (s46_ambiguous_iff_overlap t).mpr ⟨hcont, hstart⟩
      cases t <;> simp [isAmbiguousS46Tok] at hamb
      · exact h1 rfl
      · exact h2 rfl
      · exact h3 rfl

/-- Non-ambiguous continuation operators (`+`, `*`, `==`, `.`) can continue an expression
    but cannot start a standalone statement, so continuation is the unique parse without warning. -/
theorem s46_non_ambiguous_continuation_no_warning (pos : Nat) (toks : List Tok) (t : Tok)
    (ht : toks[pos]? = some t)
    (hPure : t = .plus ∨ t = .star ∨ t = .eqEq ∨ t = .dot) :
    isExprContinuationTok t = true ∧ canStartExprStmt t = false ∧ s46WarnDiags pos toks = [] := by
  rcases hPure with rfl | rfl | rfl | rfl <;>
    simp [isExprContinuationTok, canStartExprStmt, s46WarnDiags, ht, isAmbiguousS46Tok]

/-- Statement-only starters (`lit`, `ident`, `if`, `for`) cannot continue an expression,
    so omitting `;` after a braced `if`/`for` unambiguously starts a new statement with no warning. -/
theorem s46_stmt_only_starter_no_warning (pos : Nat) (toks : List Tok) (t : Tok)
    (ht : toks[pos]? = some t)
    (hStmt : (∃ v, t = .lit v) ∨ (∃ n, t = .ident n) ∨ t = .kwIf ∨ t = .kwFor) :
    isExprContinuationTok t = false ∧ canStartExprStmt t = true ∧ s46WarnDiags pos toks = [] := by
  rcases hStmt with ⟨v, rfl⟩ | ⟨n, rfl⟩ | rfl | rfl <;>
    simp [isExprContinuationTok, canStartExprStmt, s46WarnDiags, ht, isAmbiguousS46Tok]

/-- `S46` Warning Emission Theorem: whenever the next token after a braced `if`/`for` is in
    `{ `(`, `[`, `-` }`, `s46WarnDiags` emits the exact `s46MissingSemiWarning pos t` diagnostic. -/
theorem s46_ambiguous_emits_warning (pos : Nat) (toks : List Tok) (t : Tok)
    (ht : toks[pos]? = some t) (hamb : isAmbiguousS46Tok t = true) :
    s46WarnDiags pos toks = [.s46MissingSemiWarning pos t] := by
  simp [s46WarnDiags, ht, hamb]

/-- `S46` End-to-End Disambiguation for `(`:
    1. `if x0 { 1 } (2)` emits `s46MissingSemiWarning 5 .lParen` and deterministically parses
       as a single call expression `(if x0 { 1 })(2)` under BOTH `parseCached` and `parseUncached`.
    2. Inserting `;` (`if x0 { 1 }; (2)`) eliminates the warning and deterministically parses
       as TWO separate block items (`stmt (if x0 { 1 })` followed by `tail (group 2)`). -/
theorem s46_disambiguation_lparen :
    let toksNoSemi : List Tok := [.kwIf, .ident 0, .lBrace, .lit 1, .rBrace, .lParen, .lit 2, .rParen]
    let toksWithSemi : List Tok := [.kwIf, .ident 0, .lBrace, .lit 1, .rBrace, .semi, .lParen, .lit 2, .rParen]
    (parseCached toksNoSemi).diags = [.s46MissingSemiWarning 5 .lParen] ∧
    (parseCached toksNoSemi).val =
      .cons (.tail (.call (.ifExpr (.var 0) (.cons (.tail (.lit 1)) .nil) .noElse) (.lit 2))) .nil ∧
    ParseRes.equiv (parseCached toksNoSemi) (parseUncached toksNoSemi) ∧
    (parseCached toksWithSemi).diags = [] ∧
    (parseCached toksWithSemi).val =
      .cons (.stmt (.ifExpr (.var 0) (.cons (.tail (.lit 1)) .nil) .noElse))
            (.cons (.tail (.group (.lit 2))) .nil) := by
  refine ⟨by simp [parseCached, parseBlockCached, parseBlockItemCached, parsePrimaryCached, parsePostfixCached, parseBinopCached, peekIs, atBlockEnd, isOptSemiCtrlExpr, isExprContinuationTok, s46WarnDiags, isAmbiguousS46Tok, tokToBinOp], by simp [parseCached, parseBlockCached, parseBlockItemCached, parsePrimaryCached, parsePostfixCached, parseBinopCached, peekIs, atBlockEnd, isOptSemiCtrlExpr, isExprContinuationTok, s46WarnDiags, isAmbiguousS46Tok, tokToBinOp], parseCached_equiv_parseUncached _, by simp [parseCached, parseBlockCached, parseBlockItemCached, parsePrimaryCached, parsePostfixCached, parseBinopCached, peekIs, atBlockEnd, isOptSemiCtrlExpr, tokToBinOp], by simp [parseCached, parseBlockCached, parseBlockItemCached, parsePrimaryCached, parsePostfixCached, parseBinopCached, peekIs, atBlockEnd, isOptSemiCtrlExpr, tokToBinOp]⟩

/-- `S46` End-to-End Disambiguation for `[`:
    1. `if x0 { 1 } [2]` emits `s46MissingSemiWarning 5 .lBracket` and deterministically parses
       as a single index expression `(if x0 { 1 })[2]` under BOTH `parseCached` and `parseUncached`.
    2. Inserting `;` suppresses the `s46MissingSemiWarning` and separates the `if` statement. -/
theorem s46_disambiguation_lbracket :
    let toksNoSemi : List Tok := [.kwIf, .ident 0, .lBrace, .lit 1, .rBrace, .lBracket, .lit 2, .rBracket]
    let toksWithSemi : List Tok := [.kwIf, .ident 0, .lBrace, .lit 1, .rBrace, .semi, .lit 2]
    (parseCached toksNoSemi).diags = [.s46MissingSemiWarning 5 .lBracket] ∧
    (parseCached toksNoSemi).val =
      .cons (.tail (.index (.ifExpr (.var 0) (.cons (.tail (.lit 1)) .nil) .noElse) (.lit 2))) .nil ∧
    ParseRes.equiv (parseCached toksNoSemi) (parseUncached toksNoSemi) ∧
    (parseCached toksWithSemi).diags = [] ∧
    (parseCached toksWithSemi).val =
      .cons (.stmt (.ifExpr (.var 0) (.cons (.tail (.lit 1)) .nil) .noElse))
            (.cons (.tail (.lit 2)) .nil) := by
  refine ⟨by simp [parseCached, parseBlockCached, parseBlockItemCached, parsePrimaryCached, parsePostfixCached, parseBinopCached, peekIs, atBlockEnd, isOptSemiCtrlExpr, isExprContinuationTok, s46WarnDiags, isAmbiguousS46Tok, tokToBinOp], by simp [parseCached, parseBlockCached, parseBlockItemCached, parsePrimaryCached, parsePostfixCached, parseBinopCached, peekIs, atBlockEnd, isOptSemiCtrlExpr, isExprContinuationTok, s46WarnDiags, isAmbiguousS46Tok, tokToBinOp], parseCached_equiv_parseUncached _, by simp [parseCached, parseBlockCached, parseBlockItemCached, parsePrimaryCached, parsePostfixCached, parseBinopCached, peekIs, atBlockEnd, isOptSemiCtrlExpr, tokToBinOp], by simp [parseCached, parseBlockCached, parseBlockItemCached, parsePrimaryCached, parsePostfixCached, parseBinopCached, peekIs, atBlockEnd, isOptSemiCtrlExpr, tokToBinOp]⟩

/-- `S46` End-to-End Disambiguation for `-`:
    1. `for x0 in x1 { 1 } - 2` emits `s46MissingSemiWarning 7 .minus` and deterministically
       parses as subtraction `(for x0 in x1 { 1 }) - 2` under BOTH `parseCached` and `parseUncached`.
    2. Inserting `;` suppresses the `s46MissingSemiWarning` and terminates the `for` statement. -/
theorem s46_disambiguation_minus_for :
    let toksNoSemi : List Tok := [.kwFor, .ident 0, .kwIn, .ident 1, .lBrace, .lit 1, .rBrace, .minus, .lit 2]
    let toksWithSemi : List Tok := [.kwFor, .ident 0, .kwIn, .ident 1, .lBrace, .lit 1, .rBrace, .semi, .lit 2]
    (parseCached toksNoSemi).diags = [.s46MissingSemiWarning 7 .minus] ∧
    (parseCached toksNoSemi).val =
      .cons (.tail (.binop .sub (.forExpr 0 (.var 1) (.cons (.tail (.lit 1)) .nil)) (.lit 2))) .nil ∧
    ParseRes.equiv (parseCached toksNoSemi) (parseUncached toksNoSemi) ∧
    (parseCached toksWithSemi).diags = [] ∧
    (parseCached toksWithSemi).val =
      .cons (.stmt (.forExpr 0 (.var 1) (.cons (.tail (.lit 1)) .nil)))
            (.cons (.tail (.lit 2)) .nil) := by
  refine ⟨by simp [parseCached, parseBlockCached, parseBlockItemCached, parsePrimaryCached, parsePostfixCached, parseBinopCached, peekIs, atBlockEnd, isOptSemiCtrlExpr, isExprContinuationTok, s46WarnDiags, isAmbiguousS46Tok, tokToBinOp], by simp [parseCached, parseBlockCached, parseBlockItemCached, parsePrimaryCached, parsePostfixCached, parseBinopCached, peekIs, atBlockEnd, isOptSemiCtrlExpr, isExprContinuationTok, s46WarnDiags, isAmbiguousS46Tok, tokToBinOp], parseCached_equiv_parseUncached _, by simp [parseCached, parseBlockCached, parseBlockItemCached, parsePrimaryCached, parsePostfixCached, parseBinopCached, peekIs, atBlockEnd, isOptSemiCtrlExpr, tokToBinOp], by simp [parseCached, parseBlockCached, parseBlockItemCached, parsePrimaryCached, parsePostfixCached, parseBinopCached, peekIs, atBlockEnd, isOptSemiCtrlExpr, tokToBinOp]⟩

/-- Unambiguous optional `;` after braced `if` followed by a new statement `2`:
    zero diagnostics, two distinct block items, and identical under cached & uncached parsers. -/
theorem s46_unambiguous_opt_semi_after_if :
    let toks : List Tok := [.kwIf, .ident 0, .lBrace, .lit 1, .rBrace, .lit 2]
    (parseCached toks).diags = [] ∧
    (parseCached toks).val =
      .cons (.stmt (.ifExpr (.var 0) (.cons (.tail (.lit 1)) .nil) .noElse))
            (.cons (.tail (.lit 2)) .nil) ∧
    ParseRes.equiv (parseCached toks) (parseUncached toks) := by
  refine ⟨by simp [parseCached, parseBlockCached, parseBlockItemCached, parsePrimaryCached, parsePostfixCached, parseBinopCached, peekIs, atBlockEnd, isOptSemiCtrlExpr, isExprContinuationTok, tokToBinOp], by simp [parseCached, parseBlockCached, parseBlockItemCached, parsePrimaryCached, parsePostfixCached, parseBinopCached, peekIs, atBlockEnd, isOptSemiCtrlExpr, isExprContinuationTok, tokToBinOp], parseCached_equiv_parseUncached _⟩

/-! ## 9. Negative Controls & Boundary Counterexamples -/

/-- Buggy cache reader that forgets to check `entry.startPos == pos`. -/
def buggyParsePrimaryUncheckedCache (fuel : Nat) (toks : List Tok) (pos : Nat)
    (cache : Option PrimaryCache) : ParseRes Expr :=
  match cache with
  | some entry => ⟨entry.expr, entry.endPos, entry.diags, 1, []⟩
  | none => parsePrimaryCached fuel toks pos none

/-- Negative Control 1: Omitting the `entry.startPos == pos` check corrupts the AST when a
    stale cache entry from position `0` is queried at position `1`, whereas `parsePrimaryCached`
    rejects the stale entry and matches `parsePrimaryUncached`. -/
theorem buggy_unchecked_cache_corrupts_ast :
    let toks : List Tok := [.lit 1, .lit 2]
    let stale : PrimaryCache := ⟨0, .lit 1, 1, []⟩
    (buggyParsePrimaryUncheckedCache 4 toks 1 (some stale)).val ≠
      (parsePrimaryUncached 3 toks 1).val ∧
    ParseRes.equiv (parsePrimaryCached 4 toks 1 (some stale))
                   (parsePrimaryUncached 3 toks 1) := by
  refine ⟨by simp [buggyParsePrimaryUncheckedCache, parsePrimaryUncached], ?_⟩
  rw [parsePrimaryCached_stale_miss 3 [.lit 1, .lit 2] 1 ⟨0, .lit 1, 1, []⟩ (by decide)]
  exact (parsers_equiv_all 3 [.lit 1, .lit 2]).1 1

/-- Negative Control 2: Every token in `{ `(`, `[`, `-` }` violates `CanOmitSemiUnambiguously`. -/
theorem s46_negative_control_ambiguous_tokens_fail_unambiguity :
    ¬ CanOmitSemiUnambiguously (some .lParen) ∧
    ¬ CanOmitSemiUnambiguously (some .lBracket) ∧
    ¬ CanOmitSemiUnambiguously (some .minus) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; exact ((s46_omit_semi_unambiguous_iff (some .lParen)).mp h).1 rfl
  · intro h; exact ((s46_omit_semi_unambiguous_iff (some .lBracket)).mp h).2.1 rfl
  · intro h; exact ((s46_omit_semi_unambiguous_iff (some .minus)).mp h).2.2 rfl

/-- Projection consistency: `PrimaryCache.toPair` faithfully exposes `(startPos, expr)`. -/
theorem primaryCache_toPair_sound (pos : Nat) (e : Expr) (endP : Nat) (ds : List Diag) :
    PrimaryCache.toPair (some ⟨pos, e, endP, ds⟩) = some (pos, e) := rfl

end SyntaxS45CachedPrimaryLinearParseSound
