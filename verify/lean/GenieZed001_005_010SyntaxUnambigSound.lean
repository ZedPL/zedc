/-
  Wave 66 — Zero-Trust Soundness of ZED-001, ZED-005, and ZED-010 Surface Syntax Extensions.
  (1) ZED-010: Contextual field keywords `desc`/`test`/`emit` preserve statement & sort grammars.
  (2) ZED-005: Record `with`-punning (`r with { x }` / `{ x: }`) is unambiguous & desugars soundly.
  (3) ZED-001: Optional trailing `;` after `test { ... }` is unambiguous & AST-equivalent.
  (4) Executable counterexample refutations (`decide`) + `#guard_msgs` kernel audit.
-/
namespace ZedSyntax001_005_010

/-! ## 1. Lexical Tokens & Contextual Field Keywords (ZED-010 Foundation) -/
inductive Kw where | kwFn | kwTest | kwDesc | kwEmit | kwWith | kwIf | kwReturn
  deriving DecidableEq, Repr
inductive Tok where
  | ident (id : Nat) | intLit (n : Int) | kw (k : Kw)
  | lBrace | rBrace | colon | eq | semi | comma | dot | arrow
  deriving DecidableEq, Repr
def idDesc : Nat := 9001
def idTest : Nat := 9002
def idEmit : Nat := 9003
def isContextualFieldKw : Kw → Bool | .kwDesc | .kwTest | .kwEmit => true | _ => false
def tokAsStrictIdent : Tok → Option Nat | .ident s => some s | _ => none
def tokAsFieldName (allowCtx : Bool) : Tok → Option Nat
  | .ident s => some s
  | .kw .kwDesc => if allowCtx then some idDesc else none
  | .kw .kwTest => if allowCtx then some idTest else none
  | .kw .kwEmit => if allowCtx then some idEmit else none
  | _ => none
theorem tokAsFieldName_extends_strict (t : Tok) (s : Nat) (h : tokAsStrictIdent t = some s) :
    tokAsFieldName true t = some s := by cases t <;> simp_all [tokAsStrictIdent, tokAsFieldName]
theorem tokAsFieldName_false_eq_strict (t : Tok) :
    tokAsFieldName false t = tokAsStrictIdent t := by cases t with | kw k => cases k <;> rfl | _ => rfl
theorem tokAsFieldName_rejects_hard_kw (k : Kw) (h : isContextualFieldKw k = false) :
    tokAsFieldName true (.kw k) = none := by cases k <;> simp_all [isContextualFieldKw, tokAsFieldName]
private theorem tokAsFieldName_mono {t : Tok} {f : Nat} (h : tokAsFieldName false t = some f) :
    tokAsFieldName true t = some f := by
  rw [tokAsFieldName_false_eq_strict] at h; exact tokAsFieldName_extends_strict t f h

/-! ## 2. Expressions, Record `with`-Punning & Operational Semantics (ZED-005) -/
inductive AtomExpr where
  | lit (n : Int) | var (v : Nat) | fieldGet (baseVar fld : Nat) | recLit (fld : Nat) (val : Int)
  deriving DecidableEq, Repr
inductive WithItem where
  | explicit (fld : Nat) (val : AtomExpr) | punBare (fld : Nat) | punColon (fld : Nat)
  deriving DecidableEq, Repr
inductive SurfExpr where | atom (a : AtomExpr) | recWith (baseVar : Nat) (items : List WithItem)
  deriving DecidableEq, Repr
structure CoreUpdate where
  fld : Nat
  val : AtomExpr
  deriving DecidableEq, Repr
inductive CoreExpr where | atom (a : AtomExpr) | recWith (baseVar : Nat) (updates : List CoreUpdate)
  deriving DecidableEq, Repr
def desugarWithItem : WithItem → CoreUpdate
  | .explicit f v => ⟨f, v⟩ | .punBare f => ⟨f, .var f⟩ | .punColon f => ⟨f, .var f⟩
def desugarExpr : SurfExpr → CoreExpr
  | .atom a => .atom a | .recWith b us => .recWith b (us.map desugarWithItem)
theorem desugar_punBare_eq_explicit (f : Nat) :
    desugarWithItem (.punBare f) = desugarWithItem (.explicit f (.var f)) := rfl
theorem desugar_punColon_eq_explicit (f : Nat) :
    desugarWithItem (.punColon f) = desugarWithItem (.explicit f (.var f)) := rfl
inductive Val where | vInt (n : Int) | vRec (fs : List (Nat × Int)) | vErr deriving DecidableEq, Repr
abbrev Env := Nat → Val
def lookupField : List (Nat × Int) → Nat → Option Int
  | [], _ => none | (k, v) :: rest, f => if k == f then some v else lookupField rest f
def setField (fs : List (Nat × Int)) (f : Nat) (v : Int) : List (Nat × Int) := (f, v) :: fs
def evalAtom (env : Env) : AtomExpr → Val
  | .lit n => .vInt n
  | .var v => env v
  | .fieldGet b f => match env b with
    | .vRec fs => match lookupField fs f with | some n => .vInt n | none => .vErr
    | _ => .vErr
  | .recLit f n => .vRec [(f, n)]
def applyCoreUpdates (env : Env) (fs : List (Nat × Int)) : List CoreUpdate → Val
  | [] => .vRec fs
  | u :: rest => match evalAtom env u.val with
    | .vInt n => applyCoreUpdates env (setField fs u.fld n) rest | _ => .vErr
def applySurfUpdates (env : Env) (fs : List (Nat × Int)) : List WithItem → Val
  | [] => .vRec fs
  | .explicit f v :: rest => match evalAtom env v with
    | .vInt n => applySurfUpdates env (setField fs f n) rest | _ => .vErr
  | .punBare f :: rest | .punColon f :: rest => match env f with
    | .vInt n => applySurfUpdates env (setField fs f n) rest | _ => .vErr
def evalSurfExpr (env : Env) : SurfExpr → Val
  | .atom a => evalAtom env a
  | .recWith b us => match env b with | .vRec fs => applySurfUpdates env fs us | _ => .vErr
def evalCoreExpr (env : Env) : CoreExpr → Val
  | .atom a => evalAtom env a
  | .recWith b us => match env b with | .vRec fs => applyCoreUpdates env fs us | _ => .vErr
theorem applySurfUpdates_eq_core (env : Env) (fs : List (Nat × Int)) (us : List WithItem) :
    applySurfUpdates env fs us = applyCoreUpdates env fs (us.map desugarWithItem) := by
  induction us generalizing fs with
  | nil => rfl
  | cons u rest ih =>
    cases u with
    | explicit f v =>
      simp only [applySurfUpdates, List.map_cons, desugarWithItem, applyCoreUpdates]
      cases evalAtom env v <;> simp [ih]
    | punBare f | punColon f =>
      simp only [applySurfUpdates, List.map_cons, desugarWithItem, applyCoreUpdates, evalAtom]
      cases env f <;> simp [ih]
theorem evalSurfExpr_eq_evalCoreExpr (env : Env) (e : SurfExpr) :
    evalSurfExpr env e = evalCoreExpr env (desugarExpr e) := by
  cases e with
  | atom _ => rfl
  | recWith b us =>
    simp only [evalSurfExpr, desugarExpr, evalCoreExpr]
    cases env b <;> simp [applySurfUpdates_eq_core]
theorem evalWith_punBare_equiv_explicit (env : Env) (b f : Nat) (us : List WithItem) :
    evalSurfExpr env (.recWith b (.punBare f :: us)) =
    evalSurfExpr env (.recWith b (.explicit f (.var f) :: us)) := by
  simp [evalSurfExpr_eq_evalCoreExpr, desugarExpr, desugarWithItem]
theorem evalWith_punColon_equiv_explicit (env : Env) (b f : Nat) (us : List WithItem) :
    evalSurfExpr env (.recWith b (.punColon f :: us)) =
    evalSurfExpr env (.recWith b (.explicit f (.var f) :: us)) := by
  simp [evalSurfExpr_eq_evalCoreExpr, desugarExpr, desugarWithItem]

/-! ## 3. Deterministic & Relational Expression / `with`-Item Parsers -/
def parseAtom (allowCtx : Bool) : List Tok → Option (AtomExpr × List Tok)
  | .intLit n :: rest => some (.lit n, rest)
  | .ident b :: .dot :: fldTok :: rest =>
    match tokAsFieldName allowCtx fldTok with | some f => some (.fieldGet b f, rest) | none => none
  | .ident v :: rest => some (.var v, rest)
  | .lBrace :: fldTok :: .colon :: .intLit n :: .rBrace :: rest =>
    match tokAsFieldName allowCtx fldTok with | some f => some (.recLit f n, rest) | none => none
  | _ => none
def parseWithItem (allowCtx : Bool) : List Tok → Option (WithItem × List Tok)
  | fldTok :: .eq :: rest =>
    match tokAsFieldName allowCtx fldTok, parseAtom allowCtx rest with
    | some f, some (v, rest') => some (.explicit f v, rest') | _, _ => none
  | fldTok :: .colon :: .comma :: rest =>
    match tokAsFieldName allowCtx fldTok with
    | some f => some (.punColon f, .comma :: rest) | none => none
  | fldTok :: .colon :: .rBrace :: rest =>
    match tokAsFieldName allowCtx fldTok with
    | some f => some (.punColon f, .rBrace :: rest) | none => none
  | fldTok :: .comma :: rest =>
    match tokAsFieldName allowCtx fldTok with
    | some f => some (.punBare f, .comma :: rest) | none => none
  | fldTok :: .rBrace :: rest =>
    match tokAsFieldName allowCtx fldTok with
    | some f => some (.punBare f, .rBrace :: rest) | none => none
  | _ => none
def parseWithItemsAux (allowCtx : Bool) (fuel : Nat) (ts : List Tok) :
    Option (List WithItem × List Tok) :=
  match fuel with
  | 0 => none
  | k + 1 => match ts with
    | .rBrace :: rest => some ([], rest)
    | ts => match parseWithItem allowCtx ts with
      | some (u, .comma :: rest) => match parseWithItemsAux allowCtx k rest with
        | some (us, rest') => some (u :: us, rest') | none => none
      | some (u, .rBrace :: rest) => some ([u], rest)
      | _ => none
def parseSurfExpr (allowCtx : Bool) : List Tok → Option (SurfExpr × List Tok)
  | .ident b :: .kw .kwWith :: .lBrace :: rest =>
    match parseWithItemsAux allowCtx (rest.length + 1) rest with
    | some (us, rest') => some (.recWith b us, rest') | none => none
  | ts => match parseAtom allowCtx ts with | some (a, rest) => some (.atom a, rest) | none => none
inductive WithItemRel (allowCtx : Bool) : List Tok → WithItem → List Tok → Prop where
  | explicit (ft : Tok) (f : Nat) (v : AtomExpr) (r r' : List Tok) :
      tokAsFieldName allowCtx ft = some f → parseAtom allowCtx r = some (v, r') →
      WithItemRel allowCtx (ft :: .eq :: r) (.explicit f v) r'
  | punColonComma (ft : Tok) (f : Nat) (r : List Tok) :
      tokAsFieldName allowCtx ft = some f →
      WithItemRel allowCtx (ft :: .colon :: .comma :: r) (.punColon f) (.comma :: r)
  | punColonRBrace (ft : Tok) (f : Nat) (r : List Tok) :
      tokAsFieldName allowCtx ft = some f →
      WithItemRel allowCtx (ft :: .colon :: .rBrace :: r) (.punColon f) (.rBrace :: r)
  | punBareComma (ft : Tok) (f : Nat) (r : List Tok) :
      tokAsFieldName allowCtx ft = some f →
      WithItemRel allowCtx (ft :: .comma :: r) (.punBare f) (.comma :: r)
  | punBareRBrace (ft : Tok) (f : Nat) (r : List Tok) :
      tokAsFieldName allowCtx ft = some f →
      WithItemRel allowCtx (ft :: .rBrace :: r) (.punBare f) (.rBrace :: r)
theorem withItemRel_unambiguous {allowCtx : Bool} {ts r1 r2 : List Tok} {u1 u2 : WithItem}
    (h1 : WithItemRel allowCtx ts u1 r1) (h2 : WithItemRel allowCtx ts u2 r2) :
    u1 = u2 ∧ r1 = r2 := by cases h1 <;> cases h2 <;> simp_all
theorem parseWithItem_sound_complete (allowCtx : Bool) (ts : List Tok) (u : WithItem)
    (rest : List Tok) :
    parseWithItem allowCtx ts = some (u, rest) ↔ WithItemRel allowCtx ts u rest := by
  constructor
  · intro h; unfold parseWithItem at h; split at h
    · split at h <;> simp_all; rcases h with ⟨rfl, rfl⟩; exact .explicit _ _ _ _ _ ‹_› ‹_›
    · split at h <;> simp_all; rcases h with ⟨rfl, rfl⟩; exact .punColonComma _ _ _ ‹_›
    · split at h <;> simp_all; rcases h with ⟨rfl, rfl⟩; exact .punColonRBrace _ _ _ ‹_›
    · split at h <;> simp_all; rcases h with ⟨rfl, rfl⟩; exact .punBareComma _ _ _ ‹_›
    · split at h <;> simp_all; rcases h with ⟨rfl, rfl⟩; exact .punBareRBrace _ _ _ ‹_›
    · simp at h
  · intro h; cases h <;> simp_all [parseWithItem]

/-! ## 4. Contextual Keywords & Statement Grammar Preservation (ZED-010) -/
inductive SortDir where | asc | desc deriving DecidableEq, Repr
def parseSortDir : List Tok → SortDir × List Tok
  | .kw .kwDesc :: rest => (.desc, rest) | ts => (.asc, ts)
def parseTestCasesAux : Nat → List Tok → Option (List (Int × Int) × List Tok)
  | 0, _ => none
  | _ + 1, .rBrace :: rest => some ([], rest)
  | fuel + 1, .intLit a :: .arrow :: .intLit b :: .comma :: rest =>
    match parseTestCasesAux fuel rest with
    | some (cs, rest') => some ((a, b) :: cs, rest') | none => none
  | _ + 1, .intLit a :: .arrow :: .intLit b :: .rBrace :: rest => some ([(a, b)], rest)
  | _ + 1, _ => none
def parseTestBlock : List Tok → Option (List (Int × Int) × List Tok)
  | .kw .kwTest :: .lBrace :: rest => parseTestCasesAux (rest.length + 1) rest | _ => none
inductive Stmt where
  | emitStmt (e : SurfExpr) | testStmt (cases : List (Int × Int)) | exprStmt (e : SurfExpr)
  deriving DecidableEq, Repr
def parseStmt (allowCtx : Bool) : List Tok → Option (Stmt × List Tok)
  | .kw .kwEmit :: rest => match parseSurfExpr allowCtx rest with
    | some (e, .semi :: rest') => some (.emitStmt e, rest') | _ => none
  | .kw .kwTest :: .lBrace :: rest => match parseTestCasesAux (rest.length + 1) rest with
    | some (cs, rest') => some (.testStmt cs, rest') | none => none
  | ts => match parseSurfExpr allowCtx ts with
    | some (e, .semi :: rest') => some (.exprStmt e, rest') | _ => none
inductive StmtRel (allowCtx : Bool) : List Tok → Stmt → List Tok → Prop where
  | emit (r r' : List Tok) (e : SurfExpr) :
      parseSurfExpr allowCtx r = some (e, .semi :: r') →
      StmtRel allowCtx (.kw .kwEmit :: r) (.emitStmt e) r'
  | testBlock (r r' : List Tok) (cs : List (Int × Int)) :
      parseTestCasesAux (r.length + 1) r = some (cs, r') →
      StmtRel allowCtx (.kw .kwTest :: .lBrace :: r) (.testStmt cs) r'
  | expr (ts r' : List Tok) (e : SurfExpr) :
      (∀ r, ts ≠ .kw .kwEmit :: r) → (∀ r, ts ≠ .kw .kwTest :: .lBrace :: r) →
      parseSurfExpr allowCtx ts = some (e, .semi :: r') →
      StmtRel allowCtx ts (.exprStmt e) r'
theorem stmtRel_unambiguous {allowCtx : Bool} {ts r1 r2 : List Tok} {s1 s2 : Stmt}
    (h1 : StmtRel allowCtx ts s1 r1) (h2 : StmtRel allowCtx ts s2 r2) : s1 = s2 ∧ r1 = r2 := by
  cases h1 with
  | emit r _ _ he1 => cases h2 with
    | emit _ _ _ he2 => simp [he1] at he2; exact ⟨by rw [he2.1], he2.2⟩
    | expr _ _ _ hne _ _ => exact absurd rfl (hne r)
  | testBlock r _ _ hc1 => cases h2 with
    | testBlock _ _ _ hc2 => simp [hc1] at hc2; exact ⟨by rw [hc2.1], hc2.2⟩
    | expr _ _ _ _ hnt _ => exact absurd rfl (hnt r)
  | expr _ _ _ hne1 hnt1 he1 => cases h2 with
    | emit r _ _ _ => exact absurd rfl (hne1 r)
    | testBlock r _ _ _ => exact absurd rfl (hnt1 r)
    | expr _ _ _ _ _ he2 => simp [he1] at he2; exact ⟨by rw [he2.1], he2.2⟩
theorem parseAtom_preserves_base {ts r : List Tok} {a : AtomExpr}
    (h : parseAtom false ts = some (a, r)) : parseAtom true ts = some (a, r) := by
  unfold parseAtom at h ⊢; split at h
  · exact h
  · split at h <;> simp_all [tokAsFieldName_mono]
  · exact h
  · split at h <;> simp_all [tokAsFieldName_mono]
  · simp at h
theorem parseWithItem_preserves_base {ts r : List Tok} {u : WithItem}
    (h : parseWithItem false ts = some (u, r)) : parseWithItem true ts = some (u, r) := by
  have hrel := (parseWithItem_sound_complete false ts u r).1 h
  apply (parseWithItem_sound_complete true ts u r).2
  cases hrel with
  | explicit ft f v r0 _ hf ha =>
    exact .explicit ft f v r0 _ (tokAsFieldName_mono hf) (parseAtom_preserves_base ha)
  | punColonComma ft f r0 hf => exact .punColonComma ft f r0 (tokAsFieldName_mono hf)
  | punColonRBrace ft f r0 hf => exact .punColonRBrace ft f r0 (tokAsFieldName_mono hf)
  | punBareComma ft f r0 hf => exact .punBareComma ft f r0 (tokAsFieldName_mono hf)
  | punBareRBrace ft f r0 hf => exact .punBareRBrace ft f r0 (tokAsFieldName_mono hf)
private theorem parseWithItemsAux_preserves_base (fuel : Nat) {ts r : List Tok}
    {us : List WithItem} (h : parseWithItemsAux false fuel ts = some (us, r)) :
    parseWithItemsAux true fuel ts = some (us, r) := by
  induction fuel generalizing ts us r with
  | zero => simp [parseWithItemsAux] at h
  | succ k ih =>
    simp only [parseWithItemsAux] at h ⊢; split at h
    · exact h
    · split at h
      · rename_i u rest hi; simp only [parseWithItem_preserves_base hi]
        split at h
        · rename_i us' r' hr; simp [ih hr, h]
        · simp at h
      · rename_i u rest hi; simp [parseWithItem_preserves_base hi, h]
      · simp at h
theorem parseSurfExpr_preserves_base {ts r : List Tok} {e : SurfExpr}
    (h : parseSurfExpr false ts = some (e, r)) : parseSurfExpr true ts = some (e, r) := by
  unfold parseSurfExpr at h ⊢; split at h
  · split at h <;> first | (rename_i _ _ hw; simp [parseWithItemsAux_preserves_base _ hw, h]) | simp at h
  · split at h <;> first | (rename_i _ _ ha; simp [parseAtom_preserves_base ha, h]) | simp at h
theorem parseStmt_preserves_base {ts r : List Tok} {s : Stmt}
    (h : parseStmt false ts = some (s, r)) : parseStmt true ts = some (s, r) := by
  unfold parseStmt at h ⊢; split at h
  · split at h <;> first | (rename_i _ _ he; simp [parseSurfExpr_preserves_base he, h]) | simp at h
  · exact h
  · split at h <;> first | (rename_i _ _ he; simp [parseSurfExpr_preserves_base he, h]) | simp at h

/-! ## 5. Optional Trailing Semicolon After Inline Test Blocks (ZED-001) -/
structure FnDecl where
  name : Nat
  body : SurfExpr
  tests : List (Int × Int)
  deriving DecidableEq, Repr
def startsWithSemi : List Tok → Bool | .semi :: _ => true | _ => false
def stripOptSemi : List Tok → List Tok | .semi :: rest => rest | ts => ts
private theorem stripOptSemi_of_not_semi {ts : List Tok} (h : startsWithSemi ts = false) :
    stripOptSemi ts = ts := by
  cases ts with | nil => rfl | cons t _ => cases t <;> simp_all [startsWithSemi, stripOptSemi]
def parseFnDecl (allowCtx : Bool) : List Tok → Option (FnDecl × List Tok)
  | .kw .kwFn :: .ident name :: .eq :: rest =>
    match parseSurfExpr allowCtx rest with
    | some (body, .semi :: rest') => some (⟨name, body, []⟩, rest')
    | some (body, rest') => match parseTestBlock rest' with
      | some (cs, afterTest) => some (⟨name, body, cs⟩, stripOptSemi afterTest) | none => none
    | none => none
  | _ => none
def parseProgAux (allowCtx : Bool) : Nat → List Tok → Option (List FnDecl)
  | 0, [] => some [] | 0, _ :: _ => none | _ + 1, [] => some []
  | fuel + 1, ts => match parseFnDecl allowCtx ts with
    | some (d, rest) => match parseProgAux allowCtx fuel rest with
      | some ds => some (d :: ds) | none => none
    | none => none
def parseProg (allowCtx : Bool) (ts : List Tok) : Option (List FnDecl) :=
  parseProgAux allowCtx (ts.length + 1) ts
inductive DeclRel (allowCtx : Bool) : List Tok → FnDecl → List Tok → Prop where
  | plain (name : Nat) (body : SurfExpr) (r r' : List Tok) :
      parseSurfExpr allowCtx r = some (body, .semi :: r') →
      DeclRel allowCtx (.kw .kwFn :: .ident name :: .eq :: r) ⟨name, body, []⟩ r'
  | withTestNoSemi (name : Nat) (body : SurfExpr) (cs : List (Int × Int)) (r r1 r2 : List Tok) :
      parseSurfExpr allowCtx r = some (body, r1) → startsWithSemi r1 = false →
      parseTestBlock r1 = some (cs, r2) → startsWithSemi r2 = false →
      DeclRel allowCtx (.kw .kwFn :: .ident name :: .eq :: r) ⟨name, body, cs⟩ r2
  | withTestOptSemi (name : Nat) (body : SurfExpr) (cs : List (Int × Int)) (r r1 r2 : List Tok) :
      parseSurfExpr allowCtx r = some (body, r1) → startsWithSemi r1 = false →
      parseTestBlock r1 = some (cs, .semi :: r2) →
      DeclRel allowCtx (.kw .kwFn :: .ident name :: .eq :: r) ⟨name, body, cs⟩ r2
theorem declRel_unambiguous {allowCtx : Bool} {ts r1 r2 : List Tok} {d1 d2 : FnDecl}
    (h1 : DeclRel allowCtx ts d1 r1) (h2 : DeclRel allowCtx ts d2 r2) : d1 = d2 ∧ r1 = r2 := by
  cases h1 with
  | plain _ _ _ _ he1 => cases h2 with
    | plain _ _ _ _ he2 => simp [he1] at he2; exact ⟨by rw [he2.1], he2.2⟩
    | withTestNoSemi _ _ _ _ _ _ he2 hns _ _ | withTestOptSemi _ _ _ _ _ _ he2 hns _ =>
      simp [he1] at he2; rw [← he2.2] at hns; simp [startsWithSemi] at hns
  | withTestNoSemi _ _ _ _ _ _ he1 hns1 ht1 hnsR1 => cases h2 with
    | plain _ _ _ _ he2 => simp [he1] at he2; rw [he2.2] at hns1; simp [startsWithSemi] at hns1
    | withTestNoSemi _ _ _ _ _ _ he2 _ ht2 _ =>
      simp [he1] at he2; rcases he2 with ⟨rfl, rfl⟩; simp [ht1] at ht2; exact ⟨by rw [ht2.1], ht2.2⟩
    | withTestOptSemi _ _ _ _ _ _ he2 _ ht2 =>
      simp [he1] at he2; rcases he2 with ⟨rfl, rfl⟩; simp [ht1] at ht2
      rw [ht2.2] at hnsR1; simp [startsWithSemi] at hnsR1
  | withTestOptSemi _ _ _ _ _ _ he1 hns1 ht1 => cases h2 with
    | plain _ _ _ _ he2 => simp [he1] at he2; rw [he2.2] at hns1; simp [startsWithSemi] at hns1
    | withTestNoSemi _ _ _ _ _ _ he2 _ ht2 hnsR2 =>
      simp [he1] at he2; rcases he2 with ⟨rfl, rfl⟩; simp [ht1] at ht2
      rw [← ht2.2] at hnsR2; simp [startsWithSemi] at hnsR2
    | withTestOptSemi _ _ _ _ _ _ he2 _ ht2 =>
      simp [he1] at he2; rcases he2 with ⟨rfl, rfl⟩; simp [ht1] at ht2; exact ⟨by rw [ht2.1], ht2.2⟩
theorem zed001_opt_semi_decl_equiv (allowCtx : Bool) (name : Nat) (body : SurfExpr)
    (cs : List (Int × Int)) (r r1 r2 rS r1S : List Tok)
    (he : parseSurfExpr allowCtx r = some (body, r1)) (hns1 : startsWithSemi r1 = false)
    (htNo : parseTestBlock r1 = some (cs, r2)) (hns2 : startsWithSemi r2 = false)
    (heS : parseSurfExpr allowCtx rS = some (body, r1S)) (hns1S : startsWithSemi r1S = false)
    (htSemi : parseTestBlock r1S = some (cs, .semi :: r2)) :
    parseFnDecl allowCtx (.kw .kwFn :: .ident name :: .eq :: rS) =
    parseFnDecl allowCtx (.kw .kwFn :: .ident name :: .eq :: r) := by
  have h1 : parseFnDecl allowCtx (.kw .kwFn :: .ident name :: .eq :: r) =
      some (⟨name, body, cs⟩, r2) := by
    cases r1 with
    | nil => simp [parseFnDecl, he, htNo, stripOptSemi_of_not_semi hns2]
    | cons t _ => cases t <;> simp_all [startsWithSemi, parseFnDecl, stripOptSemi_of_not_semi hns2]
  have h2 : parseFnDecl allowCtx (.kw .kwFn :: .ident name :: .eq :: rS) =
      some (⟨name, body, cs⟩, r2) := by
    cases r1S with
    | nil => simp [parseFnDecl, heS, htSemi, stripOptSemi]
    | cons t _ => cases t <;> simp_all [startsWithSemi, parseFnDecl, stripOptSemi]
  rw [h1, h2]

/-! ## 6. Executable Counterexample Refutations & Positive Witness (`decide`) -/
inductive BuggyDecl where | fnD (d : FnDecl) | emptyD deriving DecidableEq, Repr
def buggyParseTwo (ts : List Tok) : List (List BuggyDecl) :=
  let optA := match parseFnDecl true ts with | some (d, []) => [[.fnD d]] | _ => []
  let optB := match ts with
    | .kw .kwFn :: .ident n :: .eq :: .intLit v :: .kw .kwTest :: .lBrace ::
      .intLit a :: .arrow :: .intLit b :: .rBrace :: .semi :: [] =>
      [[.fnD ⟨n, .atom (.lit v), [(a, b)]⟩, .emptyD]]
    | _ => []
  optA ++ optB
/-- CE1 (ZED-001): Empty `;` declarations make `fn f = 1 test { 0 -> 1 };` ambiguous (2 parses). -/
theorem ce_zed001_empty_decl_breaks_unambiguity :
    (buggyParseTwo [.kw .kwFn, .ident 1, .eq, .intLit 1, .kw .kwTest, .lBrace,
      .intLit 0, .arrow, .intLit 1, .rBrace, .semi]).length = 2 := by decide
/-- CE2 (ZED-001): Double trailing semicolon `test { 0 -> 1 };;` is strictly rejected. -/
theorem ce_zed001_double_semi_rejected :
    parseProg true [.kw .kwFn, .ident 1, .eq, .intLit 1, .kw .kwTest, .lBrace,
      .intLit 0, .arrow, .intLit 1, .rBrace, .semi, .semi] = none := by decide
/-- CE3 (ZED-005): Buggy `r with { x } ~> r with { x = r.x }` disagrees with lexical punning. -/
theorem ce_zed005_record_self_read_unsound :
    let env : Env := fun id => if id == 1 then .vRec [(2, 10)] else if id == 2 then .vInt 99 else .vErr
    evalSurfExpr env (.recWith 1 [.punBare 2]) ≠
    evalSurfExpr env (.recWith 1 [.explicit 2 (.fieldGet 1 2)]) := by decide
/-- CE4 (ZED-005): Colon-with-value `r with { x: 1 }` is rejected in `with`-update syntax. -/
theorem ce_zed005_colon_value_rejected :
    parseSurfExpr true
      [.ident 1, .kw .kwWith, .lBrace, .ident 2, .colon, .intLit 1, .rBrace] = none := by decide
def buggyParseStmtNoKw : List Tok → Option (Stmt × List Tok)
  | .kw .kwEmit :: rest => parseStmt false (.ident idEmit :: rest)
  | .kw .kwTest :: rest => parseStmt false (.ident idTest :: rest)
  | ts => parseStmt false ts
/-- CE5 (ZED-010): Demoting `emit` unconditionally breaks `emit 7;` statement parsing. -/
theorem ce_zed010_demoting_emit_breaks_stmt :
    buggyParseStmtNoKw [.kw .kwEmit, .intLit 7, .semi] = none ∧
    parseStmt true [.kw .kwEmit, .intLit 7, .semi] = some (.emitStmt (.atom (.lit 7)), []) := by decide
/-- CE6 (ZED-010): Demoting `test` unconditionally breaks `test { 1 -> 2 }` parsing. -/
theorem ce_zed010_demoting_test_breaks_block :
    buggyParseStmtNoKw [.kw .kwTest, .lBrace, .intLit 1, .arrow, .intLit 2, .rBrace] = none ∧
    parseStmt true [.kw .kwTest, .lBrace, .intLit 1, .arrow, .intLit 2, .rBrace] =
      some (.testStmt [(1, 2)], []) := by decide
/-- CE7 (ZED-010): Hard keywords (`if`, `return`) are rejected in field positions. -/
theorem ce_zed010_hard_kw_rejected_as_field :
    parseAtom true [.ident 1, .dot, .kw .kwIf] = none ∧
    parseAtom true [.lBrace, .kw .kwReturn, .colon, .intLit 1, .rBrace] = none := by decide
/-- Positive witness composing ZED-001 + ZED-005 + ZED-010 together in one program. -/
theorem witness_zed001_005_010_composed :
    let bodyPun : List Tok :=
      [.ident 1, .kw .kwWith, .lBrace, .kw .kwDesc, .comma, .kw .kwTest, .colon, .comma,
       .kw .kwEmit, .eq, .ident 1, .dot, .kw .kwEmit, .rBrace]
    let testPart : List Tok := [.kw .kwTest, .lBrace, .intLit 1, .arrow, .intLit 42, .rBrace]
    let progNoSemi : List Tok := [.kw .kwFn, .ident 0, .eq] ++ bodyPun ++ testPart
    let progWithSemi : List Tok := progNoSemi ++ [.semi]
    let env : Env := fun id =>
      if id == 1 then .vRec [(idDesc, 1), (idTest, 2), (idEmit, 3)]
      else if id == idDesc then .vInt 10 else if id == idTest then .vInt 20 else .vErr
    let expected := SurfExpr.recWith 1
      [.punBare idDesc, .punColon idTest, .explicit idEmit (.fieldGet 1 idEmit)]
    parseProg true progWithSemi = parseProg true progNoSemi ∧
    parseSurfExpr true bodyPun = some (expected, []) ∧
    evalSurfExpr env expected = evalCoreExpr env (desugarExpr expected) ∧
    evalCoreExpr env (desugarExpr expected) =
      .vRec [(idEmit, 3), (idTest, 20), (idDesc, 10), (idDesc, 1), (idTest, 2), (idEmit, 3)] ∧
    parseSortDir [.kw .kwDesc] = (.desc, []) := by decide

/-! ## 7. Zero-Trust Kernel Axiom Audit (`#guard_msgs`) -/
/-- info: 'ZedSyntax001_005_010.withItemRel_unambiguous' depends on axioms: [propext] -/
#guard_msgs in #print axioms withItemRel_unambiguous
/-- info: 'ZedSyntax001_005_010.evalSurfExpr_eq_evalCoreExpr' depends on axioms: [propext] -/
#guard_msgs in #print axioms evalSurfExpr_eq_evalCoreExpr
/-- info: 'ZedSyntax001_005_010.stmtRel_unambiguous' depends on axioms: [propext] -/
#guard_msgs in #print axioms stmtRel_unambiguous
/-- info: 'ZedSyntax001_005_010.parseStmt_preserves_base' depends on axioms: [propext] -/
#guard_msgs in #print axioms parseStmt_preserves_base
/-- info: 'ZedSyntax001_005_010.declRel_unambiguous' depends on axioms: [propext] -/
#guard_msgs in #print axioms declRel_unambiguous
/-- info: 'ZedSyntax001_005_010.zed001_opt_semi_decl_equiv' depends on axioms: [propext] -/
#guard_msgs in #print axioms zed001_opt_semi_decl_equiv
/-- info: 'ZedSyntax001_005_010.witness_zed001_005_010_composed' depends on axioms: [propext] -/
#guard_msgs in #print axioms witness_zed001_005_010_composed

end ZedSyntax001_005_010
