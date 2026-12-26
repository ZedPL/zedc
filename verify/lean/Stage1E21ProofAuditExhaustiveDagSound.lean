/-
  Wave 64 — Stage 1 CLAUDE_AUDIT E21: Proof Audit Exhaustive AST Evidence
  Collection, Three-Color DFS DAG vs. Cycle Classification, Faithful `expr_txt`
  / Bypassed / Import / Multi-Contract Reporting, and Atomic Proof-Cache GC
  Soundness (`verify/lean/Stage1E21ProofAuditExhaustiveDagSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1`):
  This file is a mechanized, zero-trust Lean 4.36.0 formal soundness and
  completeness proof covering all components of `CLAUDE_AUDIT.md` E21:

    1. Exhaustive AST model (`Expr`, `Stmt`, `Decl`, `Pat`, `BinOp`, `UnaryOp`,
       `ParBoolOp`, `RangeKind`, `AnnotKind`) covering all 6 E21 table constructs
       (direct call, `loop`, `array`, unary `-`/`!`, `tuple`, `lambda`) plus all
       extended Zed AST forms (`for` iter/guard/body, `else`, `with`, `withFacet`,
       `without`, `match` guard/arms, `stringInterp` holes, `index`, `field`,
       `safeField`, `readFacet`, `record`, `is`, `range`, `infixCall`,
       `methodCall`/`mutMethodCall`, `parBool`, `annotated`, `block` statements,
       and nested declarations) with ZERO catch-all `_ ->` arms.
    2. Structural & iterative worklist `collect_body_ev` (`collectBodyEv` and
       `worklistCollect`) with biconditional soundness and completeness against
       inductive ground-truth reachability (`ExprContainsCall`,
       `ExprContainsAnnot`, `PatBindsName`), worklist-to-structural equivalence,
       and formal refutation of a buggy catch-all collector.
    3. Three-color iterative DFS (`white`/`gray`/`black`) for DAG diamond vs.
       true recursion cycle classification (`traverseTrustDfs`):
         - Stack-Gray correspondence (`u ∈ stack ↔ color u = .gray`)
         - Active ancestor chain invariant along the DFS stack
         - Back-edge cycle soundness (`cycles` increments ONLY on true cycles)
         - DAG acyclicity zero-cycles theorem (`IsAcyclicFrom → cycles = 0`)
         - Cycle completeness (`HasCycleFrom → cycles ≥ 1`)
         - Exact `dirty_cone_bypassed` accounting (`bypassed = count cached`,
           `bypassed ≤ visited.length`, `bypassed = 0 ≠ visited.length` on fresh
           AST audits) and zero cache-cutoff omission
         - Worst-case `TrustTier` monotonicity and transitive `@assume` soundness.
    4. Faithful `expr_txt` operator rendering (`binOpAsStr`, `unaryOpAsStr`,
       `exprTxt`, `argProp`, `combineSpecProp`, `applyAnnots`) proving operator
       injectivity (no collapse to `&&`), binary parenthesization under unary
       operators, and lossless multi-clause `@require`/`@ensure`/`@spec`
       contract retention.
    5. Module/import-scoped callee resolution (`resolveOneCallee`), honest
       `unknown(<name>)` reporting for unresolved callees, pure-builtin
       disambiguation, fail-closed `resolveAuditSymbol` (rejecting empty,
       duplicate, ambiguous, and missing targets), and fail-closed optional
       manifest reading (`readOptionalFileOps` distinguishing `ENOENT` absence
       from `EACCES`/IO errors).
    6. Atomic proof-cache GC persistence (`persistCacheGcOps`) over a formal
       filesystem state model: fail-closed path validation (`isSafeCacheRelPath`),
       LRU index roundtrip validation, zero direct overwrites of `index.txt`,
       crash/failure atomicity (stage-write failure and rename failure with
       `.tmp` cleanup leaving `index.txt` and artifacts untouched), real file
       deletion (never 0-byte truncation), deduplicated removal, and preservation
       of non-evicted artifacts.
    7. End-to-end master composition theorem and concrete decidable witnesses
       matching the full E21 Red-Then-Green regression suite.

  Aligned with:
    - `zed/selfhost/zedc_full/cli_tools_trust.zed`
    - `zed/selfhost/zedc_full/cli_tools_trust_ast.zed`
    - `zed/selfhost/zedc_full/cli_tools_trust_walk.zed`
    - `zed/selfhost/verify/proof_audit/trust_closure.zed`
    - `zed/selfhost/verify/proof_audit/audit_report.zed`
    - `zed/selfhost/zedc_full/tests/audit_claude_e21_proof_audit_rtg_tests.zed`

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib).
  Zero trust assumptions: zero `sorry`, zero `admit`, zero `axiom`, zero
  `unsafe`, zero `partial`, zero `native_decide`. Verified under
  `lean --trust=0 -DwarningAsError=true` and `leanchecker`.
-/

namespace ZedVerify.Stage1E21ProofAuditExhaustiveDagSound

/-! ============================================================================
    SECTION 1: EXHAUSTIVE AST SYNTAX & INDUCTIVE GROUND-TRUTH REACHABILITY
    ============================================================================ -/

/-- Binary operator variants faithfully matching `syntax.ast.expr_ops.BinOp`. -/
inductive BinOp where
  | add | sub | mul | div | rem
  | eq  | ne  | lt  | le  | gt  | ge
  | and | or
  deriving DecidableEq, Repr

/-- Unary operator variants faithfully matching `syntax.ast.expr_ops.UnaryOp`. -/
inductive UnaryOp where
  | neg
  | not
  deriving DecidableEq, Repr

/-- Parallel boolean operator variants matching `syntax.ast.expr_ops.ParBoolOp`. -/
inductive ParBoolOp where
  | parAnd
  | parOr
  deriving DecidableEq, Repr

/-- Range operator variants matching `syntax.ast.expr_ops.RangeKind`. -/
inductive RangeKind where
  | excl   -- `..<`
  | incl   -- `..=`
  deriving DecidableEq, Repr

/-- Trust annotation kinds extracted by `apply_annots`. -/
inductive TrustAnnotKind where
  | ensure    (clause : String)
  | require   (clause : String)
  | invariant (clause : String)
  | spec      (clause : String)
  | assume    (axiomId : String) (prop : String)
  | foreign   (libName : String) (cSymbol : String)
  | cap       (manifestCap : String) (scope : String)
  | waive     (waiverId : String) (reason : String)
  deriving DecidableEq, Repr

/-- Exhaustive pattern AST matching `syntax.ast.ty_pat.Pat` (zero catch-all). -/
inductive Pat where
  | wild
  | lit    (raw : String)
  | name   (sym : String)
  | atom   (ordered : List Pat) (fields : List (String × Option Pat))
  | ctor   (fields : List (String × Option Pat))
  | record (fields : List (String × Option Pat))
  | tuple  (items : List Pat)
  | orPat  (alts : List Pat)
  | list   (items : List Pat) (rest : Option String)
  | isPat  (binder : Option String)
  | range  (lo : Pat) (hi : Option Pat)

/-- Bind target in `bind` / `for` statements. -/
inductive BindTarget where
  | name (sym : String)
  | wild
  deriving DecidableEq, Repr

mutual
/-- Exhaustive Zed expression AST modeling every constructor handled by
    `push_expr_children` in `cli_tools_trust_walk.zed` (zero catch-all). -/
inductive Expr where
  | lit          (raw : String)
  | boolLit      (b : Bool)
  | name         (sym : String)
  | atom         (sym : String)
  | thisExpr
  | hole
  | stringInterp (holes : List Expr)
  | unary        (op : UnaryOp) (operand : Expr)
  | binary       (op : BinOp) (lhs rhs : Expr)
  | isExpr       (inner : Expr)
  | range        (kind : RangeKind) (lo : Expr) (hi : Option Expr)
  | call         (callee : Expr) (args : List Expr)
  | infixCall    (opName : String) (lhs rhs : Expr)
  | methodCall   (recv : Expr) (method : String) (args : List Expr)
  | mutMethod    (recv : Expr) (method : String) (args : List Expr)
  | field        (recv : Expr) (fld : String)
  | safeField    (recv : Expr) (fld : String)
  | readFacet    (recv : Expr)
  | index        (recv idx : Expr)
  | tuple        (items : List Expr)
  | array        (items : List Expr)
  | record       (fields : List (String × Option Expr))
  | displaySet   (items : List Expr)
  | displayMap   (pairs : List (Expr × Expr))
  | block        (stmts : List Stmt) (tail : Option Expr)
  | lambda       (params : List (String × Option Expr)) (body : Expr)
  | ifExpr       (cond thenBr : Expr) (elseBr : Option Expr)
  | elseExpr     (base : Expr) (arms : List (Option Pat × Expr))
  | matchExpr    (scrut : Expr) (arms : List (Pat × Option Expr × Expr))
  | withExpr     (base : Expr) (updates : List Expr)
  | withFacet    (base : Expr) (args : List Expr)
  | withoutExpr  (base : Expr) (args : List Expr)
  | forExpr      (iters : List Expr) (guard : Option Expr) (body : Expr)
  | loopExpr     (stepVar : Option String) (body : Expr)
  | parBool      (op : ParBoolOp) (operands : List Expr)
  | annotated    (annots : List TrustAnnotKind) (inner : Expr)
  | remapExpr    (children : List Expr)

/-- Exhaustive statement AST inside `#block` matching `push_stmt_exprs`
    (zero catch-all). -/
inductive Stmt where
  | brk
  | bind       (targets : List BindTarget) (val : Expr)
  | initial    (names : List String) (val : Expr) (keys : List Expr)
  | whileStmt  (cond : Expr)
  | untilStmt  (cond : Expr)
  | exprStmt   (e : Expr)
  | indexedDef (name : String) (val : Expr) (keys : List Expr) (bounds : List Expr)
  | retStmt    (vals : List Expr)
  | pushStmt   (val : Expr) (keys : List Expr)
  | emitStmt   (val : Expr) (keys : List Expr)
  | declStmt   (annots : List TrustAnnotKind) (decl : NestedDecl)

/-- Exhaustive nested declaration AST inside `#block` matching `push_decl_exprs`
    (zero catch-all). -/
inductive NestedDecl where
  | inert
  | fnDecl     (name : String) (paramDefaults : List Expr) (body : Expr)
  | methodDecl (paramDefaults : List Expr) (body : Expr)
  | structDecl (fieldDefaults : List Expr)
  | lawDecl    (paramDefaults : List Expr) (body : Expr) (proofExpr : Option Expr)
  | proofDecl  (paramDefaults : List Expr) (body : Expr)
  | bindDecl   (targets : List BindTarget) (val : Expr)
  | indexedDecl (val : Expr) (keys : List Expr) (bounds : List Expr)
  | pushDecl   (val : Expr) (keys : List Expr)
  | exprDecl   (e : Expr)
end

/-- Direct callee tag extracted from a single expression node, modeling
    `extract_callee_target` in `cli_tools_trust_ast.zed`. -/
def extractCalleeTag (e : Expr) : Option String :=
  match e with
  | .call (.name sym) _         => some sym
  | .call (.field (.name m) f) _ => some (m ++ "::" ++ f)
  | .infixCall opName _ _       => some opName
  | .methodCall (.name m) f _   => some (m ++ "::" ++ f)
  | .methodCall _ f _           => some ("@ufcs:" ++ f)
  | .mutMethod (.name m) f _    => some (m ++ "::" ++ f)
  | .mutMethod _ f _            => some ("@ufcs:" ++ f)
  | .name sym                   => some ("@ref:" ++ sym)
  | .field (.name m) f          => some ("@ref:" ++ m ++ "::" ++ f)
  | _                           => none

/- Immediate child expressions of a single `Expr`, `Stmt`, or `NestedDecl`
   with ZERO catch-all arms (exact model of `push_expr_children`,
   `push_stmt_exprs`, and `push_decl_exprs` in `cli_tools_trust_walk.zed`). -/
mutual
  def exprChildren : Expr → List Expr
    | .lit _                 => []
    | .boolLit _             => []
    | .name _                => []
    | .atom _                => []
    | .thisExpr              => []
    | .hole                  => []
    | .stringInterp holes    => holes
    | .unary _ opnd          => [opnd]
    | .binary _ lhs rhs      => [lhs, rhs]
    | .isExpr inner          => [inner]
    | .range _ lo none       => [lo]
    | .range _ lo (some hi)  => [lo, hi]
    | .call callee args      => callee :: args
    | .infixCall _ lhs rhs   => [lhs, rhs]
    | .methodCall r _ args   => r :: args
    | .mutMethod r _ args    => r :: args
    | .field r _             => [r]
    | .safeField r _         => [r]
    | .readFacet r           => [r]
    | .index r ix            => [r, ix]
    | .tuple xs              => xs
    | .array xs              => xs
    | .record fs             => fs.filterMap Prod.snd
    | .displaySet xs         => xs
    | .displayMap ps         => ps.flatMap (fun p => [p.1, p.2])
    | .block stmts none      => stmts.flatMap stmtChildren
    | .block stmts (some t)  => t :: stmts.flatMap stmtChildren
    | .lambda params body    => body :: params.filterMap Prod.snd
    | .ifExpr c t none       => [c, t]
    | .ifExpr c t (some el)  => [c, t, el]
    | .elseExpr b arms       => b :: arms.map Prod.snd
    | .matchExpr sc arms     =>
        sc :: arms.flatMap (fun a => match a.2.1 with
          | none   => [a.2.2]
          | some g => [g, a.2.2])
    | .withExpr b ups        => b :: ups
    | .withFacet b args      => b :: args
    | .withoutExpr b args    => b :: args
    | .forExpr iters none b  => b :: iters
    | .forExpr iters (some g) b => b :: g :: iters
    | .loopExpr _ body       => [body]
    | .parBool _ ops         => ops
    | .annotated _ inner     => [inner]
    | .remapExpr cs          => cs

  def stmtChildren : Stmt → List Expr
    | .brk                      => []
    | .bind _ val               => [val]
    | .initial _ val keys       => val :: keys
    | .whileStmt c              => [c]
    | .untilStmt c              => [c]
    | .exprStmt e               => [e]
    | .indexedDef _ v ks bds    => v :: (ks ++ bds)
    | .retStmt vs               => vs
    | .pushStmt v ks            => v :: ks
    | .emitStmt v ks            => v :: ks
    | .declStmt _ d             => nestedDeclChildren d

  def nestedDeclChildren : NestedDecl → List Expr
    | .inert                    => []
    | .fnDecl _ pds body        => body :: pds
    | .methodDecl pds body      => body :: pds
    | .structDecl fds           => fds
    | .lawDecl pds body none    => body :: pds
    | .lawDecl pds body (some p) => body :: p :: pds
    | .proofDecl pds body       => body :: pds
    | .bindDecl _ val           => [val]
    | .indexedDecl v ks bds     => v :: (ks ++ bds)
    | .pushDecl v ks            => v :: ks
    | .exprDecl e               => [e]
end

/-- Direct trust annotations attached at the current expression node
    (either `#annotated` or `#declStmt` annotations inside a `#block`). -/
def exprDirectAnnots : Expr → List TrustAnnotKind
  | .annotated anns _ => anns
  | .block stmts _    =>
      stmts.flatMap (fun s => match s with
        | .declStmt anns _ => anns
        | _                => [])
  | _                 => []

/-- Inductive ground-truth predicate: `sub` is a reachable sub-expression of `e`. -/
inductive SubExpr : Expr → Expr → Prop where
  | refl (e : Expr) : SubExpr e e
  | step {e c sub : Expr} (hc : c ∈ exprChildren e) (hsub : SubExpr c sub) : SubExpr e sub

theorem SubExpr.trans {a b c : Expr} (h1 : SubExpr a b) (h2 : SubExpr b c) :
    SubExpr a c := by
  induction h1 with
  | refl _ => exact h2
  | step hc _ ih => exact SubExpr.step hc (ih h2)

/-- Ground-truth predicate: callee tag `t` is reachable anywhere inside `e`. -/
def ExprContainsCall (e : Expr) (t : String) : Prop :=
  ∃ sub, SubExpr e sub ∧ extractCalleeTag sub = some t

/-- Ground-truth predicate: trust annotation `a` appears anywhere inside `e`. -/
def ExprContainsAnnot (e : Expr) (a : TrustAnnotKind) : Prop :=
  ∃ sub, SubExpr e sub ∧ a ∈ exprDirectAnnots sub

/-- Ground-truth predicate: pattern `p` binds variable name `x`. -/
inductive PatBindsName : Pat → String → Prop where
  | name (x : String) : PatBindsName (.name x) x
  | atomOrd {ord flds sub x} (h : sub ∈ ord) (hb : PatBindsName sub x) :
      PatBindsName (.atom ord flds) x
  | atomFldNone {ord flds x} (h : (x, none) ∈ flds) :
      PatBindsName (.atom ord flds) x
  | atomFldSome {ord flds k sub x} (h : (k, some sub) ∈ flds) (hb : PatBindsName sub x) :
      PatBindsName (.atom ord flds) x
  | ctorFldNone {flds x} (h : (x, none) ∈ flds) :
      PatBindsName (.ctor flds) x
  | ctorFldSome {flds k sub x} (h : (k, some sub) ∈ flds) (hb : PatBindsName sub x) :
      PatBindsName (.ctor flds) x
  | recFldNone {flds x} (h : (x, none) ∈ flds) :
      PatBindsName (.record flds) x
  | recFldSome {flds k sub x} (h : (k, some sub) ∈ flds) (hb : PatBindsName sub x) :
      PatBindsName (.record flds) x
  | tupleItem {xs sub x} (h : sub ∈ xs) (hb : PatBindsName sub x) :
      PatBindsName (.tuple xs) x
  | orAlt {xs sub x} (h : sub ∈ xs) (hb : PatBindsName sub x) :
      PatBindsName (.orPat xs) x
  | listItem {xs rest sub x} (h : sub ∈ xs) (hb : PatBindsName sub x) :
      PatBindsName (.list xs rest) x
  | listRest {xs x} :
      PatBindsName (.list xs (some x)) x
  | isBinder {x} :
      PatBindsName (.isPat (some x)) x
  | rangeLo {lo hi x} (hb : PatBindsName lo x) :
      PatBindsName (.range lo hi) x
  | rangeHi {lo hi x} (hb : PatBindsName hi x) :
      PatBindsName (.range lo (some hi)) x

/-! ============================================================================
    SECTION 2: EXHAUSTIVE `collect_body_ev` & WORKLIST EQUIVALENCE
    ============================================================================ -/

/- Structural size of `Expr`, `Stmt`, and `NestedDecl` for well-founded
   recursion and termination proofs. -/
mutual
  def exprSize : Expr → Nat
    | .lit _               => 1
    | .boolLit _           => 1
    | .name _              => 1
    | .atom _              => 1
    | .thisExpr            => 1
    | .hole                => 1
    | .stringInterp hs     => 1 + exprListSize hs
    | .unary _ o           => 1 + exprSize o
    | .binary _ l r        => 1 + exprSize l + exprSize r
    | .isExpr i            => 1 + exprSize i
    | .range _ lo none     => 1 + exprSize lo
    | .range _ lo (some h) => 1 + exprSize lo + exprSize h
    | .call c args         => 1 + exprSize c + exprListSize args
    | .infixCall _ l r     => 1 + exprSize l + exprSize r
    | .methodCall r _ args => 1 + exprSize r + exprListSize args
    | .mutMethod r _ args  => 1 + exprSize r + exprListSize args
    | .field r _           => 1 + exprSize r
    | .safeField r _       => 1 + exprSize r
    | .readFacet r         => 1 + exprSize r
    | .index r ix          => 1 + exprSize r + exprSize ix
    | .tuple xs            => 1 + exprListSize xs
    | .array xs            => 1 + exprListSize xs
    | .record fs           => 1 + exprOptPairListSize fs
    | .displaySet xs       => 1 + exprListSize xs
    | .displayMap ps       => 1 + exprPairListSize ps
    | .block stmts none    => 1 + stmtListSize stmts
    | .block stmts (some t) => 1 + exprSize t + stmtListSize stmts
    | .lambda ps b         => 1 + exprSize b + exprOptPairListSize ps
    | .ifExpr c t none     => 1 + exprSize c + exprSize t
    | .ifExpr c t (some e) => 1 + exprSize c + exprSize t + exprSize e
    | .elseExpr b arms     => 1 + exprSize b + elseArmListSize arms
    | .matchExpr sc arms   => 1 + exprSize sc + matchArmListSize arms
    | .withExpr b ups      => 1 + exprSize b + exprListSize ups
    | .withFacet b args    => 1 + exprSize b + exprListSize args
    | .withoutExpr b args  => 1 + exprSize b + exprListSize args
    | .forExpr is none b   => 1 + exprSize b + exprListSize is
    | .forExpr is (some g) b => 1 + exprSize b + exprSize g + exprListSize is
    | .loopExpr _ b        => 1 + exprSize b
    | .parBool _ ops       => 1 + exprListSize ops
    | .annotated _ i       => 1 + exprSize i
    | .remapExpr cs        => 1 + exprListSize cs

  def exprListSize : List Expr → Nat
    | []      => 0
    | e :: es => exprSize e + exprListSize es

  def exprOptPairListSize : List (String × Option Expr) → Nat
    | []              => 0
    | (_, none) :: rs => exprOptPairListSize rs
    | (_, some e) :: rs => exprSize e + exprOptPairListSize rs

  def exprPairListSize : List (Expr × Expr) → Nat
    | []             => 0
    | (k, v) :: rs   => exprSize k + exprSize v + exprPairListSize rs

  def elseArmListSize : List (Option Pat × Expr) → Nat
    | []            => 0
    | (_, e) :: rs  => exprSize e + elseArmListSize rs

  def matchArmListSize : List (Pat × Option Expr × Expr) → Nat
    | []                   => 0
    | (_, none, b) :: rs   => exprSize b + matchArmListSize rs
    | (_, some g, b) :: rs => exprSize g + exprSize b + matchArmListSize rs

  def stmtSize : Stmt → Nat
    | .brk                  => 1
    | .bind _ v             => 1 + exprSize v
    | .initial _ v ks       => 1 + exprSize v + exprListSize ks
    | .whileStmt c          => 1 + exprSize c
    | .untilStmt c          => 1 + exprSize c
    | .exprStmt e           => 1 + exprSize e
    | .indexedDef _ v ks bs => 1 + exprSize v + exprListSize ks + exprListSize bs
    | .retStmt vs           => 1 + exprListSize vs
    | .pushStmt v ks        => 1 + exprSize v + exprListSize ks
    | .emitStmt v ks        => 1 + exprSize v + exprListSize ks
    | .declStmt _ d         => 1 + nestedDeclSize d

  def stmtListSize : List Stmt → Nat
    | []      => 0
    | s :: ss => stmtSize s + stmtListSize ss

  def nestedDeclSize : NestedDecl → Nat
    | .inert                   => 1
    | .fnDecl _ pds b          => 1 + exprSize b + exprListSize pds
    | .methodDecl pds b        => 1 + exprSize b + exprListSize pds
    | .structDecl fds          => 1 + exprListSize fds
    | .lawDecl pds b none      => 1 + exprSize b + exprListSize pds
    | .lawDecl pds b (some p)  => 1 + exprSize b + exprSize p + exprListSize pds
    | .proofDecl pds b         => 1 + exprSize b + exprListSize pds
    | .bindDecl _ v            => 1 + exprSize v
    | .indexedDecl v ks bs     => 1 + exprSize v + exprListSize ks + exprListSize bs
    | .pushDecl v ks           => 1 + exprSize v + exprListSize ks
    | .exprDecl e              => 1 + exprSize e
end

theorem exprSize_pos (e : Expr) : 0 < exprSize e := by
  cases e with
  | range _ _ hi => cases hi <;> simp only [exprSize] <;> omega
  | block _ mt => cases mt <;> simp only [exprSize] <;> omega
  | ifExpr _ _ me => cases me <;> simp only [exprSize] <;> omega
  | forExpr _ mg _ => cases mg <;> simp only [exprSize] <;> omega
  | _ => simp only [exprSize]; omega

theorem exprListSize_append (xs ys : List Expr) :
    exprListSize (xs ++ ys) = exprListSize xs + exprListSize ys := by
  induction xs with
  | nil => simp [exprListSize]
  | cons x xs ih => simp [exprListSize, ih, Nat.add_assoc]

theorem exprListSize_filterMap_snd (fs : List (String × Option Expr)) :
    exprListSize (fs.filterMap Prod.snd) = exprOptPairListSize fs := by
  induction fs with
  | nil => rfl
  | cons p fs ih =>
    rcases p with ⟨k, v⟩
    cases v with
    | none => simpa [exprOptPairListSize] using ih
    | some e => simp [exprOptPairListSize, exprListSize, ih]

theorem exprListSize_flatMap_pair (ps : List (Expr × Expr)) :
    exprListSize (ps.flatMap (fun p => [p.1, p.2])) = exprPairListSize ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k, v⟩
    simp [exprPairListSize, exprListSize, ih, Nat.add_assoc]

theorem exprListSize_map_else (arms : List (Option Pat × Expr)) :
    exprListSize (arms.map Prod.snd) = elseArmListSize arms := by
  induction arms with
  | nil => rfl
  | cons a arms ih =>
    rcases a with ⟨p, e⟩
    simp [elseArmListSize, exprListSize, ih]

theorem exprListSize_flatMap_match (arms : List (Pat × Option Expr × Expr)) :
    exprListSize (arms.flatMap (fun a => match a.2.1 with
      | none => [a.2.2] | some g => [g, a.2.2])) = matchArmListSize arms := by
  induction arms with
  | nil => rfl
  | cons a arms ih =>
    rcases a with ⟨p, g, b⟩
    cases g with
    | none => simp [matchArmListSize, exprListSize, ih]
    | some ge => simp [matchArmListSize, exprListSize, ih, Nat.add_assoc]

theorem nestedDeclChildren_size_le (d : NestedDecl) :
    exprListSize (nestedDeclChildren d) < nestedDeclSize d := by
  cases d with
  | inert => simp [nestedDeclChildren, nestedDeclSize, exprListSize]
  | fnDecl _ pds b => simp [nestedDeclChildren, nestedDeclSize, exprListSize]
  | methodDecl pds b => simp [nestedDeclChildren, nestedDeclSize, exprListSize]
  | structDecl fds => simp [nestedDeclChildren, nestedDeclSize]
  | lawDecl pds b mp =>
    cases mp <;> simp only [nestedDeclChildren, nestedDeclSize, exprListSize] <;> omega
  | proofDecl pds b => simp [nestedDeclChildren, nestedDeclSize, exprListSize]
  | bindDecl _ v => simp [nestedDeclChildren, nestedDeclSize, exprListSize]
  | indexedDecl v ks bs =>
    simp only [nestedDeclChildren, nestedDeclSize, exprListSize, exprListSize_append]; omega
  | pushDecl v ks => simp [nestedDeclChildren, nestedDeclSize, exprListSize]
  | exprDecl e => simp [nestedDeclChildren, nestedDeclSize, exprListSize]

theorem stmtChildren_size_lt (s : Stmt) :
    exprListSize (stmtChildren s) < stmtSize s := by
  cases s with
  | brk => simp [stmtChildren, stmtSize, exprListSize]
  | bind _ v => simp [stmtChildren, stmtSize, exprListSize]
  | initial _ v ks => simp [stmtChildren, stmtSize, exprListSize]
  | whileStmt c => simp [stmtChildren, stmtSize, exprListSize]
  | untilStmt c => simp [stmtChildren, stmtSize, exprListSize]
  | exprStmt e => simp [stmtChildren, stmtSize, exprListSize]
  | indexedDef _ v ks bs =>
    simp only [stmtChildren, stmtSize, exprListSize, exprListSize_append]; omega
  | retStmt vs => simp [stmtChildren, stmtSize]
  | pushStmt v ks => simp [stmtChildren, stmtSize, exprListSize]
  | emitStmt v ks => simp [stmtChildren, stmtSize, exprListSize]
  | declStmt _ d =>
    have hd := nestedDeclChildren_size_le d
    simp only [stmtChildren, stmtSize]
    omega

theorem stmtList_children_size_le (stmts : List Stmt) :
    exprListSize (stmts.flatMap stmtChildren) ≤ stmtListSize stmts := by
  induction stmts with
  | nil => simp [stmtListSize, exprListSize]
  | cons s ss ih =>
    simp only [List.flatMap_cons, exprListSize_append, stmtListSize]
    have hs := stmtChildren_size_lt s
    omega

/-- Fundamental strict-decrease theorem: the total size of all immediate
    children of any `Expr` is strictly smaller than `exprSize e`. -/
theorem exprChildren_size_lt (e : Expr) :
    exprListSize (exprChildren e) < exprSize e := by
  cases e with
  | lit _ | boolLit _ | name _ | atom _ | thisExpr | hole =>
    simp [exprChildren, exprSize, exprListSize]
  | stringInterp hs => simp [exprChildren, exprSize]
  | unary _ o => simp [exprChildren, exprSize, exprListSize]
  | binary _ l r => simp only [exprChildren, exprSize, exprListSize]; omega
  | isExpr i => simp [exprChildren, exprSize, exprListSize]
  | range _ lo hi =>
    cases hi <;> simp only [exprChildren, exprSize, exprListSize] <;> omega
  | call c args => simp only [exprChildren, exprSize, exprListSize]; omega
  | infixCall _ l r => simp only [exprChildren, exprSize, exprListSize]; omega
  | methodCall r _ args => simp only [exprChildren, exprSize, exprListSize]; omega
  | mutMethod r _ args => simp only [exprChildren, exprSize, exprListSize]; omega
  | field r _ | safeField r _ | readFacet r => simp [exprChildren, exprSize, exprListSize]
  | index r ix => simp only [exprChildren, exprSize, exprListSize]; omega
  | tuple xs | array xs | displaySet xs | parBool _ xs | remapExpr xs =>
    simp [exprChildren, exprSize]
  | record fs =>
    simp [exprChildren, exprSize, exprListSize_filterMap_snd]
  | displayMap ps =>
    simp [exprChildren, exprSize, exprListSize_flatMap_pair]
  | block stmts mt =>
    have hs := stmtList_children_size_le stmts
    cases mt <;> simp only [exprChildren, exprSize, exprListSize] <;> omega
  | lambda ps b =>
    simp only [exprChildren, exprSize, exprListSize, exprListSize_filterMap_snd]; omega
  | ifExpr c t me =>
    cases me <;> simp only [exprChildren, exprSize, exprListSize] <;> omega
  | elseExpr b arms =>
    simp only [exprChildren, exprSize, exprListSize, exprListSize_map_else]; omega
  | matchExpr sc arms =>
    simp only [exprChildren, exprSize, exprListSize, exprListSize_flatMap_match]; omega
  | withExpr b ups | withFacet b ups | withoutExpr b ups =>
    simp only [exprChildren, exprSize, exprListSize]; omega
  | forExpr is mg b =>
    cases mg <;> simp only [exprChildren, exprSize, exprListSize] <;> omega
  | loopExpr _ b | annotated _ b =>
    simp [exprChildren, exprSize, exprListSize]

theorem mem_exprChildren_size_lt {e c : Expr} (hc : c ∈ exprChildren e) :
    exprSize c < exprSize e := by
  have hlt := exprChildren_size_lt e
  have hle : ∀ (xs : List Expr), c ∈ xs → exprSize c ≤ exprListSize xs := by
    intro xs hmem
    induction xs with
    | nil => cases hmem
    | cons x xs ih =>
      simp only [exprListSize]
      cases hmem with
      | head _ => omega
      | tail _ h => have := ih h; omega
  have hcLe := hle (exprChildren e) hc
  omega

/-- Evidence collected from a function body: all reachable callee tags and
    all reachable nested trust annotations. -/
structure BodyEvidence where
  callees : List String
  annots  : List TrustAnnotKind
  deriving DecidableEq, Repr

/-- Exhaustive worklist collector faithfully modeling `collect_body_evidence` in
    `cli_tools_trust_ast.zed`: pops one expression `e` from `work`, records its
    direct callee tag and direct annotations, and pushes all `exprChildren e`.
    Termination is proved by strict decrease of `exprListSize work`. -/
def worklistCollect (work : List Expr) (acc : BodyEvidence) : BodyEvidence :=
  match work with
  | [] => acc
  | e :: rest =>
      let newCallees := match extractCalleeTag e with
        | none   => acc.callees
        | some t => t :: acc.callees
      let newAnnots := exprDirectAnnots e ++ acc.annots
      worklistCollect (exprChildren e ++ rest) ⟨newCallees, newAnnots⟩
termination_by exprListSize work
decreasing_by
  simp only [exprListSize, exprListSize_append]
  have h := exprChildren_size_lt e
  omega

/-- Top-level entry point for exhaustive body evidence collection (including
    parameter default expressions, modeling `push_param_defaults`). -/
def collectBodyEv (body : Expr) (paramDefaults : List Expr := []) : BodyEvidence :=
  worklistCollect (body :: paramDefaults) ⟨[], []⟩

/-- Helper lemma: `worklistCollect` preserves and monotonically extends `acc.callees`. -/
theorem worklistCollect_callees_iff (work : List Expr) (acc : BodyEvidence) (t : String) :
    t ∈ (worklistCollect work acc).callees ↔
      t ∈ acc.callees ∨ ∃ e ∈ work, ExprContainsCall e t := by
  match work with
  | [] =>
    unfold worklistCollect
    simp
  | e :: rest =>
    rw [worklistCollect]
    have ih := worklistCollect_callees_iff (exprChildren e ++ rest)
      ⟨match extractCalleeTag e with | none => acc.callees | some t' => t' :: acc.callees,
       exprDirectAnnots e ++ acc.annots⟩ t
    rw [ih]
    constructor
    · intro h
      rcases h with hAcc | ⟨x, hxMem, sub, hSub, hTag⟩
      · cases hE : extractCalleeTag e with
        | none =>
          rw [hE] at hAcc
          exact Or.inl hAcc
        | some t' =>
          rw [hE] at hAcc
          simp only [List.mem_cons] at hAcc
          rcases hAcc with rfl | hIn
          · exact Or.inr ⟨e, List.mem_cons_self, e, SubExpr.refl e, hE⟩
          · exact Or.inl hIn
      · simp only [List.mem_append] at hxMem
        rcases hxMem with hxChild | hxRest
        · exact Or.inr ⟨e, List.mem_cons_self, sub, SubExpr.step hxChild hSub, hTag⟩
        · exact Or.inr ⟨x, List.mem_cons_of_mem _ hxRest, sub, hSub, hTag⟩
    · intro h
      rcases h with hIn | ⟨x, hxMem, sub, hSub, hTag⟩
      · left
        cases hE : extractCalleeTag e with
        | none => exact hIn
        | some t' => exact List.mem_cons_of_mem t' hIn
      · simp only [List.mem_cons] at hxMem
        rcases hxMem with rfl | hxRest
        · cases hSub with
          | refl _ =>
            left
            rw [hTag]
            exact List.mem_cons_self
          | step hc hSub' =>
            right
            exact ⟨_, List.mem_append_left rest hc, sub, hSub', hTag⟩
        · right
          exact ⟨x, List.mem_append_right (exprChildren e) hxRest, sub, hSub, hTag⟩
termination_by exprListSize work
decreasing_by
  simp only [exprListSize, exprListSize_append]
  have h := exprChildren_size_lt e
  omega

/-- Helper lemma: `worklistCollect` preserves and monotonically extends `acc.annots`. -/
theorem worklistCollect_annots_iff (work : List Expr) (acc : BodyEvidence) (a : TrustAnnotKind) :
    a ∈ (worklistCollect work acc).annots ↔
      a ∈ acc.annots ∨ ∃ e ∈ work, ExprContainsAnnot e a := by
  match work with
  | [] =>
    unfold worklistCollect
    simp
  | e :: rest =>
    rw [worklistCollect]
    have ih := worklistCollect_annots_iff (exprChildren e ++ rest)
      ⟨match extractCalleeTag e with | none => acc.callees | some t' => t' :: acc.callees,
       exprDirectAnnots e ++ acc.annots⟩ a
    rw [ih]
    constructor
    · intro h
      rcases h with hAcc | ⟨x, hxMem, sub, hSub, hAnn⟩
      · simp only [List.mem_append] at hAcc
        rcases hAcc with hDirect | hOld
        · exact Or.inr ⟨e, List.mem_cons_self, e, SubExpr.refl e, hDirect⟩
        · exact Or.inl hOld
      · simp only [List.mem_append] at hxMem
        rcases hxMem with hxChild | hxRest
        · exact Or.inr ⟨e, List.mem_cons_self, sub, SubExpr.step hxChild hSub, hAnn⟩
        · exact Or.inr ⟨x, List.mem_cons_of_mem _ hxRest, sub, hSub, hAnn⟩
    · intro h
      rcases h with hOld | ⟨x, hxMem, sub, hSub, hAnn⟩
      · exact Or.inl (List.mem_append_right _ hOld)
      · simp only [List.mem_cons] at hxMem
        rcases hxMem with rfl | hxRest
        · cases hSub with
          | refl _ => exact Or.inl (List.mem_append_left _ hAnn)
          | step hc hSub' =>
            exact Or.inr ⟨_, List.mem_append_left rest hc, sub, hSub', hAnn⟩
        · exact Or.inr ⟨x, List.mem_append_right (exprChildren e) hxRest, sub, hSub, hAnn⟩
termination_by exprListSize work
decreasing_by
  simp only [exprListSize, exprListSize_append]
  have h := exprChildren_size_lt e
  omega

/-- Biconditional Soundness & Completeness of `collectBodyEv` for callees:
    `t ∈ (collectBodyEv body pds).callees` iff `t` is called/referenced in
    `body` or one of the parameter default expressions `pds`. -/
theorem collectBodyEv_callees_iff (body : Expr) (pds : List Expr) (t : String) :
    t ∈ (collectBodyEv body pds).callees ↔
      ExprContainsCall body t ∨ ∃ d ∈ pds, ExprContainsCall d t := by
  unfold collectBodyEv
  rw [worklistCollect_callees_iff]
  simp only [List.not_mem_nil, false_or, List.mem_cons, exists_eq_or_imp]

/-- Biconditional Soundness & Completeness of `collectBodyEv` for nested trust
    annotations (`@assume`, `@foreign`, `@cap`, `@waive`, `@require`/`@ensure`). -/
theorem collectBodyEv_annots_iff (body : Expr) (pds : List Expr) (a : TrustAnnotKind) :
    a ∈ (collectBodyEv body pds).annots ↔
      ExprContainsAnnot body a ∨ ∃ d ∈ pds, ExprContainsAnnot d a := by
  unfold collectBodyEv
  rw [worklistCollect_annots_iff]
  simp only [List.not_mem_nil, false_or, List.mem_cons, exists_eq_or_imp]

/-- Direct corollary: every callee anywhere inside a single body expression is
    collected with zero silent omissions. -/
theorem collectBodyEv_complete (body : Expr) (t : String)
    (h : ExprContainsCall body t) :
    t ∈ (collectBodyEv body []).callees :=
  (collectBodyEv_callees_iff body [] t).2 (Or.inl h)

/-- Direct corollary: every collected callee genuinely appears in `body`. -/
theorem collectBodyEv_sound (body : Expr) (t : String)
    (h : t ∈ (collectBodyEv body []).callees) :
    ExprContainsCall body t := by
  rcases (collectBodyEv_callees_iff body [] t).1 h with hb | ⟨_, hnil, _⟩
  · exact hb
  · cases hnil

/-- Exhaustive pattern binder collector modeling `collect_pat_binders` in
    `cli_tools_trust_walk.zed` (zero catch-all). -/
def collectPatBinders : Pat → List String
  | .wild            => []
  | .lit _           => []
  | .name sym        => [sym]
  | .atom ord flds   => ord.flatMap collectPatBinders ++ collectPatFieldBinders flds
  | .ctor flds       => collectPatFieldBinders flds
  | .record flds     => collectPatFieldBinders flds
  | .tuple xs        => xs.flatMap collectPatBinders
  | .orPat xs        => xs.flatMap collectPatBinders
  | .list xs none    => xs.flatMap collectPatBinders
  | .list xs (some r) => r :: xs.flatMap collectPatBinders
  | .isPat none      => []
  | .isPat (some b)  => [b]
  | .range lo none   => collectPatBinders lo
  | .range lo (some hi) => collectPatBinders lo ++ collectPatBinders hi
where
  collectPatFieldBinders : List (String × Option Pat) → List String
    | []                  => []
    | (k, none) :: rs     => k :: collectPatFieldBinders rs
    | (_, some p) :: rs   => collectPatBinders p ++ collectPatFieldBinders rs

theorem collectPatFieldBinders_iff (flds : List (String × Option Pat)) (x : String)
    (hSub : ∀ k p, (k, some p) ∈ flds → (x ∈ collectPatBinders p ↔ PatBindsName p x)) :
    x ∈ collectPatBinders.collectPatFieldBinders flds ↔
      (x, none) ∈ flds ∨ ∃ k p, (k, some p) ∈ flds ∧ PatBindsName p x := by
  induction flds with
  | nil => simp [collectPatBinders.collectPatFieldBinders]
  | cons hd tl ih =>
    rcases hd with ⟨k, mp⟩
    have hSubTl : ∀ k' p', (k', some p') ∈ tl → (x ∈ collectPatBinders p' ↔ PatBindsName p' x) :=
      fun k' p' h => hSub k' p' (List.mem_cons_of_mem _ h)
    cases mp with
    | none =>
      simp only [collectPatBinders.collectPatFieldBinders, List.mem_cons, ih hSubTl]
      constructor
      · intro h
        rcases h with rfl | hTl | ⟨k', p', hMem, hB⟩
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr hTl)
        · exact Or.inr ⟨k', p', Or.inr hMem, hB⟩
      · intro h
        rcases h with (hEq | hTl) | ⟨k', p', hEq | hMem, hB⟩
        · injection hEq with hk _
          exact Or.inl hk
        · exact Or.inr (Or.inl hTl)
        · cases hEq
        · exact Or.inr (Or.inr ⟨k', p', hMem, hB⟩)
    | some p =>
      simp only [collectPatBinders.collectPatFieldBinders, List.mem_append, List.mem_cons, ih hSubTl]
      have hp := hSub k p List.mem_cons_self
      rw [hp]
      constructor
      · intro h
        rcases h with hP | hNone | ⟨k', p', hMem, hB⟩
        · exact Or.inr ⟨k, p, Or.inl rfl, hP⟩
        · exact Or.inl (Or.inr hNone)
        · exact Or.inr ⟨k', p', Or.inr hMem, hB⟩
      · intro h
        rcases h with (hEq | hNone) | ⟨k', p', hEq | hMem, hB⟩
        · cases hEq
        · exact Or.inr (Or.inl hNone)
        · injection hEq with hk hpEq
          injection hpEq with hpEq'
          subst hpEq'
          exact Or.inl hB
        · exact Or.inr (Or.inr ⟨k', p', hMem, hB⟩)

/-- Helper: `List.flatMap` membership for pattern lists. -/
theorem mem_flatMap_pat {xs : List Pat} {x : String}
    (ih : ∀ p ∈ xs, x ∈ collectPatBinders p ↔ PatBindsName p x) :
    x ∈ xs.flatMap collectPatBinders ↔ ∃ p ∈ xs, PatBindsName p x := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hx⟩
    exact ⟨p, hp, (ih p hp).1 hx⟩
  · rintro ⟨p, hp, hb⟩
    exact ⟨p, hp, (ih p hp).2 hb⟩

theorem sizeOf_lt_of_mem_patFields {flds : List (String × Option Pat)} {k : String} {q : Pat}
    (h : (k, some q) ∈ flds) : sizeOf q < sizeOf flds := by
  induction flds with
  | nil => cases h
  | cons hd tl ih =>
    cases h with
    | head _ => simp; omega
    | tail _ htl =>
      have := ih htl
      simp; omega

theorem sizeOf_lt_of_mem_patList {xs : List Pat} {q : Pat}
    (h : q ∈ xs) : sizeOf q < sizeOf xs := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
    cases h with
    | head _ => simp; omega
    | tail _ htl =>
      have := ih htl
      simp; omega

/-- Biconditional Soundness & Completeness of `collectPatBinders`. -/
theorem collectPatBinders_iff (p : Pat) (x : String) :
    x ∈ collectPatBinders p ↔ PatBindsName p x := by
  match p with
  | .wild | .lit _ =>
    simp [collectPatBinders]
    intro h; cases h
  | .name sym =>
    simp [collectPatBinders]
    constructor
    · rintro rfl; exact PatBindsName.name x
    · intro h; cases h; rfl
  | .atom ord flds =>
    simp only [collectPatBinders, List.mem_append]
    have hOrd : x ∈ ord.flatMap collectPatBinders ↔ ∃ q ∈ ord, PatBindsName q x :=
      mem_flatMap_pat (fun q hq => by
        have : sizeOf q < sizeOf ord := sizeOf_lt_of_mem_patList hq
        exact collectPatBinders_iff q x)
    have hFlds := collectPatFieldBinders_iff flds x (fun _ q hq => by
      have : sizeOf q < sizeOf flds := sizeOf_lt_of_mem_patFields hq
      exact collectPatBinders_iff q x)
    rw [hOrd, hFlds]
    constructor
    · rintro (⟨q, hq, hb⟩ | hNone | ⟨k, q, hq, hb⟩)
      · exact PatBindsName.atomOrd hq hb
      · exact PatBindsName.atomFldNone hNone
      · exact PatBindsName.atomFldSome hq hb
    · intro h
      cases h with
      | atomOrd hq hb => exact Or.inl ⟨_, hq, hb⟩
      | atomFldNone hNone => exact Or.inr (Or.inl hNone)
      | atomFldSome hq hb => exact Or.inr (Or.inr ⟨_, _, hq, hb⟩)
  | .ctor flds =>
    simp only [collectPatBinders]
    rw [collectPatFieldBinders_iff flds x (fun _ q hq => by
      have : sizeOf q < sizeOf flds := sizeOf_lt_of_mem_patFields hq
      exact collectPatBinders_iff q x)]
    constructor
    · rintro (hNone | ⟨k, q, hq, hb⟩)
      · exact PatBindsName.ctorFldNone hNone
      · exact PatBindsName.ctorFldSome hq hb
    · intro h
      cases h with
      | ctorFldNone hNone => exact Or.inl hNone
      | ctorFldSome hq hb => exact Or.inr ⟨_, _, hq, hb⟩
  | .record flds =>
    simp only [collectPatBinders]
    rw [collectPatFieldBinders_iff flds x (fun _ q hq => by
      have : sizeOf q < sizeOf flds := sizeOf_lt_of_mem_patFields hq
      exact collectPatBinders_iff q x)]
    constructor
    · rintro (hNone | ⟨k, q, hq, hb⟩)
      · exact PatBindsName.recFldNone hNone
      · exact PatBindsName.recFldSome hq hb
    · intro h
      cases h with
      | recFldNone hNone => exact Or.inl hNone
      | recFldSome hq hb => exact Or.inr ⟨_, _, hq, hb⟩
  | .tuple xs =>
    simp only [collectPatBinders]
    rw [mem_flatMap_pat (fun q hq => by
      have : sizeOf q < sizeOf xs := sizeOf_lt_of_mem_patList hq
      exact collectPatBinders_iff q x)]
    constructor
    · rintro ⟨q, hq, hb⟩; exact PatBindsName.tupleItem hq hb
    · intro h; cases h with | tupleItem hq hb => exact ⟨_, hq, hb⟩
  | .orPat xs =>
    simp only [collectPatBinders]
    rw [mem_flatMap_pat (fun q hq => by
      have : sizeOf q < sizeOf xs := sizeOf_lt_of_mem_patList hq
      exact collectPatBinders_iff q x)]
    constructor
    · rintro ⟨q, hq, hb⟩; exact PatBindsName.orAlt hq hb
    · intro h; cases h with | orAlt hq hb => exact ⟨_, hq, hb⟩
  | .list xs none =>
    simp only [collectPatBinders]
    rw [mem_flatMap_pat (fun q hq => by
      have : sizeOf q < sizeOf xs := sizeOf_lt_of_mem_patList hq
      exact collectPatBinders_iff q x)]
    constructor
    · rintro ⟨q, hq, hb⟩; exact PatBindsName.listItem hq hb
    · intro h; cases h with | listItem hq hb => exact ⟨_, hq, hb⟩
  | .list xs (some r) =>
    simp only [collectPatBinders, List.mem_cons]
    rw [mem_flatMap_pat (fun q hq => by
      have : sizeOf q < sizeOf xs := sizeOf_lt_of_mem_patList hq
      exact collectPatBinders_iff q x)]
    constructor
    · rintro (rfl | ⟨q, hq, hb⟩)
      · exact PatBindsName.listRest
      · exact PatBindsName.listItem hq hb
    · intro h
      cases h with
      | listRest => exact Or.inl rfl
      | listItem hq hb => exact Or.inr ⟨_, hq, hb⟩
  | .isPat none =>
    simp [collectPatBinders]
    intro h; cases h
  | .isPat (some b) =>
    simp [collectPatBinders]
    constructor
    · rintro rfl; exact PatBindsName.isBinder
    · intro h; cases h; rfl
  | .range lo none =>
    simp only [collectPatBinders]
    rw [collectPatBinders_iff lo x]
    constructor
    · intro h; exact PatBindsName.rangeLo h
    · intro h; cases h with | rangeLo hlo => exact hlo
  | .range lo (some hi) =>
    simp only [collectPatBinders, List.mem_append]
    rw [collectPatBinders_iff lo x, collectPatBinders_iff hi x]
    constructor
    · rintro (hlo | hhi)
      · exact PatBindsName.rangeLo hlo
      · exact PatBindsName.rangeHi hhi
    · intro h
      cases h with
      | rangeLo hlo => exact Or.inl hlo
      | rangeHi hhi => exact Or.inr hhi

/-- Formal refutation of the pre-E21 buggy catch-all collector (which only
    descended into direct calls, binary, if, block, and dropped `loop`, `array`,
    `unary`, `tuple`, `lambda`, etc. via `_ -> work`). -/
def buggyCatchAllChildren : Expr → List Expr
  | .binary _ l r      => [l, r]
  | .call c args       => c :: args
  | .ifExpr c t none   => [c, t]
  | .ifExpr c t (some e) => [c, t, e]
  | _                  => []

/-- Concrete proof that the buggy catch-all misses calls inside all 5
    non-direct E21 table constructs (`loop`, `array`, `unary -`, `tuple`,
    `lambda`) while `collectBodyEv` catches every single one. -/
theorem buggy_misses_loop_but_exhaustive_catches :
    let e := Expr.loopExpr (some "i") (.call (.name "trusted") [])
    buggyCatchAllChildren e = [] ∧
    "trusted" ∈ (collectBodyEv e []).callees :=
  ⟨rfl, collectBodyEv_complete _ _ ⟨.call (.name "trusted") [], SubExpr.step (by simp [exprChildren]) (SubExpr.refl _), rfl⟩⟩

theorem buggy_misses_array_but_exhaustive_catches :
    let e := Expr.array [.call (.name "trusted") []]
    buggyCatchAllChildren e = [] ∧
    "trusted" ∈ (collectBodyEv e []).callees :=
  ⟨rfl, collectBodyEv_complete _ _ ⟨.call (.name "trusted") [], SubExpr.step (by simp [exprChildren]) (SubExpr.refl _), rfl⟩⟩

theorem buggy_misses_unary_but_exhaustive_catches :
    let e := Expr.unary .neg (.call (.name "trusted") [])
    buggyCatchAllChildren e = [] ∧
    "trusted" ∈ (collectBodyEv e []).callees :=
  ⟨rfl, collectBodyEv_complete _ _ ⟨.call (.name "trusted") [], SubExpr.step (by simp [exprChildren]) (SubExpr.refl _), rfl⟩⟩

theorem buggy_misses_tuple_but_exhaustive_catches :
    let e := Expr.tuple [.call (.name "trusted") [], .lit "2"]
    buggyCatchAllChildren e = [] ∧
    "trusted" ∈ (collectBodyEv e []).callees :=
  ⟨rfl, collectBodyEv_complete _ _ ⟨.call (.name "trusted") [], SubExpr.step (by simp [exprChildren]) (SubExpr.refl _), rfl⟩⟩

theorem buggy_misses_lambda_but_exhaustive_catches :
    let e := Expr.lambda [("_x", none)] (.call (.name "trusted") [])
    buggyCatchAllChildren e = [] ∧
    "trusted" ∈ (collectBodyEv e []).callees :=
  ⟨rfl, collectBodyEv_complete _ _ ⟨.call (.name "trusted") [], SubExpr.step (by simp [exprChildren]) (SubExpr.refl _), rfl⟩⟩

/-! ============================================================================
    SECTION 3: THREE-COLOR DFS DAG DIAMOND VS. TRUE CYCLE CLASSIFICATION,
               HONEST `dirty_cone_bypassed`, AND WORST-CASE TRUST TIERS
    ============================================================================ -/

/-- Symbol identifier in the call-graph model. -/
abbrev SymId := Nat

/-- Deterministic worst-case trust tier matching `audit_report.zed`. -/
inductive TrustTier where
  | pureProved
  | capabilityGranted
  | assumedAxiom
  | foreignFfi
  | unverifiedWaiver
  deriving DecidableEq, Repr

/-- Monotonic numeric risk rank (`0` = strongest, `4` = weakest). -/
def trustTierRank : TrustTier → Nat
  | .pureProved        => 0
  | .capabilityGranted => 1
  | .assumedAxiom      => 2
  | .foreignFfi        => 3
  | .unverifiedWaiver  => 4

/-- Canonical snake-case label matching `TIER_LABELS`. -/
def trustTierLabel : TrustTier → String
  | .pureProved        => "pure_proved"
  | .capabilityGranted => "capability_granted"
  | .assumedAxiom      => "assumed_axiom"
  | .foreignFfi        => "foreign_ffi"
  | .unverifiedWaiver  => "unverified_waiver"

theorem trustTierRank_inj {t1 t2 : TrustTier} (h : trustTierRank t1 = trustTierRank t2) :
    t1 = t2 := by
  cases t1 <;> cases t2 <;> simp [trustTierRank] at h <;> rfl

theorem trustTierLabel_inj {t1 t2 : TrustTier} (h : trustTierLabel t1 = trustTierLabel t2) :
    t1 = t2 := by
  cases t1 <;> cases t2 <;> simp [trustTierLabel] at h <;> rfl

/-- Single symbol node in a `TrustGraph` modeling `trust_closure.SymbolNode`. -/
structure TrustNode where
  sym             : SymId
  callees         : List SymId
  assumes         : List String
  foreigns        : List String
  caps            : List String
  waivers         : List String
  dirtyConeCached : Bool
  deriving DecidableEq, Repr

/-- Whole-program trust graph modeling `trust_closure.TrustGraph`. -/
structure TrustGraph where
  nodes          : List TrustNode
  manifestGrants : List String
  deriving DecidableEq, Repr

/-- Lookup a symbol node by `SymId` (first matching entry). -/
def lookupNode (G : TrustGraph) (u : SymId) : Option TrustNode :=
  G.nodes.find? (fun n => n.sym == u)

/-- Well-formedness: every node looked up under `u` actually carries `n.sym = u`. -/
theorem lookupNode_sym {G : TrustGraph} {u : SymId} {n : TrustNode}
    (h : lookupNode G u = some n) : n.sym = u := by
  unfold lookupNode at h
  have hPred := List.find?_some h
  simp only [beq_iff_eq] at hPred
  exact hPred

/-- Directed call-graph edge `u → v`. -/
def Edge (G : TrustGraph) (u v : SymId) : Prop :=
  ∃ n, lookupNode G u = some n ∧ v ∈ n.callees

/-- Reflexive-transitive reachability `u →* v`. -/
inductive Reach (G : TrustGraph) : SymId → SymId → Prop where
  | refl (u : SymId) : Reach G u u
  | step {u v w : SymId} (he : Edge G u v) (hr : Reach G v w) : Reach G u w

theorem Reach.trans {G : TrustGraph} {a b c : SymId}
    (h1 : Reach G a b) (h2 : Reach G b c) : Reach G a c := by
  induction h1 with
  | refl _ => exact h2
  | step he _ ih => exact Reach.step he (ih h2)

theorem Reach.single {G : TrustGraph} {u v : SymId} (he : Edge G u v) : Reach G u v :=
  Reach.step he (Reach.refl v)

/-- Non-empty directed path `u →+ v`. -/
inductive NonEmptyPath (G : TrustGraph) : SymId → SymId → Prop where
  | single {u v : SymId} (he : Edge G u v) : NonEmptyPath G u v
  | step {u v w : SymId} (he : Edge G u v) (hp : NonEmptyPath G v w) : NonEmptyPath G u w

theorem NonEmptyPath.toReach {G : TrustGraph} {u v : SymId} (hp : NonEmptyPath G u v) :
    Reach G u v := by
  induction hp with
  | single he => exact Reach.single he
  | step he _ ih => exact Reach.step he ih

theorem NonEmptyPath.append_edge {G : TrustGraph} {u v w : SymId}
    (hr : Reach G u v) (he : Edge G v w) : NonEmptyPath G u w := by
  induction hr with
  | refl _ => exact NonEmptyPath.single he
  | step h1 _ ih => exact NonEmptyPath.step h1 (ih he)

/-- Graph has a directed cycle reachable from `root`. -/
def HasCycleFrom (G : TrustGraph) (root : SymId) : Prop :=
  ∃ u, Reach G root u ∧ NonEmptyPath G u u

/-- Graph is acyclic on the reachable subgraph from `root`. -/
def IsAcyclicFrom (G : TrustGraph) (root : SymId) : Prop :=
  ¬ HasCycleFrom G root

/-- A DAG diamond pattern `root → a → c` and `root → b → c` with `a ≠ b`. -/
def IsDagDiamond (G : TrustGraph) (root a b c : SymId) : Prop :=
  Edge G root a ∧ Edge G root b ∧ a ≠ b ∧ Edge G a c ∧ Edge G b c

/-- Three-color DFS visitation markers matching `DFS_COLORS` in `trust_closure.zed`. -/
inductive DfsColor where
  | white
  | gray
  | black
  deriving DecidableEq, Repr

/-- Explicit DFS stack frame modeling `DfsFrame(node, next_idx)` via the
    remaining suffix of `node.callees`. -/
structure DfsFrame where
  sym       : SymId
  remaining : List SymId
  deriving DecidableEq, Repr

/-- Iterative three-color DFS state modeling the loop state of `traverse_trust_dfs`. -/
structure DfsState where
  stack    : List DfsFrame
  color    : SymId → DfsColor
  visited  : List SymId
  finished : List SymId
  assumes  : List String
  foreigns : List String
  caps     : List String
  waivers  : List String
  cycles   : Nat
  bypassed : Nat

/-- Outcome of one DFS step. -/
inductive DfsStepOutcome where
  | cont             (st : DfsState)
  | done             (st : DfsState)
  | errMissingCallee (caller callee : SymId)

/-- Helper: color update function. -/
def updateColor (c : SymId → DfsColor) (u : SymId) (col : DfsColor) : SymId → DfsColor :=
  fun x => if x = u then col else c x

theorem updateColor_self (c : SymId → DfsColor) (u : SymId) (col : DfsColor) :
    updateColor c u col u = col := by
  simp [updateColor]

theorem updateColor_ne (c : SymId → DfsColor) {u x : SymId} (col : DfsColor) (h : x ≠ u) :
    updateColor c u col x = c x := by
  simp [updateColor, h]

/-- Initial three-color DFS state starting at `rootNode`. -/
def dfsInit (rootNode : TrustNode) : DfsState :=
  { stack    := [⟨rootNode.sym, rootNode.callees⟩]
  , color    := updateColor (fun _ => .white) rootNode.sym .gray
  , visited  := [rootNode.sym]
  , finished := []
  , assumes  := rootNode.assumes
  , foreigns := rootNode.foreigns
  , caps     := rootNode.caps
  , waivers  := rootNode.waivers
  , cycles   := 0
  , bypassed := if rootNode.dirtyConeCached then 1 else 0
  }

/-- Single step of iterative three-color DFS, faithfully modeling the loop body
    of `traverse_trust_dfs` in `verify/proof_audit/trust_closure.zed`. -/
def dfsStep (G : TrustGraph) (st : DfsState) : DfsStepOutcome :=
  match st.stack with
  | [] => .done st
  | ⟨u, []⟩ :: rest =>
      .cont { st with
        stack    := rest
      , color    := updateColor st.color u .black
      , finished := u :: st.finished
      }
  | ⟨u, v :: vs⟩ :: rest =>
      let parentStack := ⟨u, vs⟩ :: rest
      match st.color v with
      | .gray =>
          .cont { st with
            stack  := parentStack
          , cycles := st.cycles + 1
          }
      | .black =>
          .cont { st with
            stack := parentStack
          }
      | .white =>
          match lookupNode G v with
          | none => .errMissingCallee u v
          | some vn =>
              .cont { st with
                stack    := ⟨v, vn.callees⟩ :: parentStack
              , color    := updateColor st.color v .gray
              , visited  := v :: st.visited
              , assumes  := vn.assumes ++ st.assumes
              , foreigns := vn.foreigns ++ st.foreigns
              , caps     := vn.caps ++ st.caps
              , waivers  := vn.waivers ++ st.waivers
              , bypassed := st.bypassed + (if vn.dirtyConeCached then 1 else 0)
              }

/-- Fuel-bounded execution of iterative three-color DFS. -/
def dfsRun (G : TrustGraph) : Nat → DfsState → DfsStepOutcome
  | 0, st     => .cont st
  | k + 1, st =>
      match dfsStep G st with
      | .done st'             => .done st'
      | .errMissingCallee u v => .errMissingCallee u v
      | .cont st'             => dfsRun G k st'

/-- Worst-case trust tier classification matching `classify_trust_tier`. -/
def classifyDfsTier (st : DfsState) : TrustTier :=
  if !st.waivers.isEmpty then .unverifiedWaiver
  else if !st.foreigns.isEmpty then .foreignFfi
  else if !st.assumes.isEmpty then .assumedAxiom
  else if !st.caps.isEmpty then .capabilityGranted
  else .pureProved

/-- Stack chain invariant: consecutive stack frames are connected by call edges
    from parent (deeper) to child (shallower), and every frame is reachable from `root`. -/
inductive StackChain (G : TrustGraph) (root : SymId) : List DfsFrame → Prop where
  | nil : StackChain G root []
  | single {f : DfsFrame} (hr : Reach G root f.sym) : StackChain G root [f]
  | cons {f1 f2 : DfsFrame} {rest : List DfsFrame}
      (he : Edge G f2.sym f1.sym)
      (htl : StackChain G root (f2 :: rest)) :
      StackChain G root (f1 :: f2 :: rest)

theorem StackChain.mem_reach_root {G : TrustGraph} {root : SymId} {stk : List DfsFrame}
    (hc : StackChain G root stk) : ∀ {f : DfsFrame}, f ∈ stk → Reach G root f.sym := by
  induction hc with
  | nil => intro f hf; cases hf
  | single hr =>
    intro f hf
    simp only [List.mem_singleton] at hf
    subst hf
    exact hr
  | @cons f1 f2 rest he htl ih =>
    intro f hf
    cases hf with
    | head _ =>
      have hr2 : Reach G root f2.sym := ih List.mem_cons_self
      exact hr2.trans (Reach.single he)
    | tail _ hmem => exact ih hmem

theorem StackChain.mem_reach_top {G : TrustGraph} {root : SymId}
    {top : DfsFrame} {rest : List DfsFrame}
    (hc : StackChain G root (top :: rest)) {f : DfsFrame} (hf : f ∈ top :: rest) :
    Reach G f.sym top.sym := by
  generalize hStk : top :: rest = stk at hc
  rw [hStk] at hf
  induction hc generalizing top rest with
  | nil => cases hStk
  | single _ =>
    injection hStk with h1 h2
    subst h1; subst h2
    simp only [List.mem_singleton] at hf
    subst hf
    exact Reach.refl _
  | @cons f1 f2 rs he htl ih =>
    injection hStk with h1 h2
    subst h1; subst h2
    cases hf with
    | head _ => exact Reach.refl _
    | tail _ hmem =>
      have hr : Reach G f.sym f2.sym := ih hmem rfl
      exact hr.trans (Reach.single he)

/-- Helper: `stackSyms` extracts the symbol list of the DFS stack. -/
def stackSyms (stk : List DfsFrame) : List SymId :=
  stk.map DfsFrame.sym

/-- Helper: predicate that `a` appears strictly before `b` in list `xs`
    (used for the reverse-topological-order proof of cycle completeness). -/
inductive AppearsBefore {α : Type} (a b : α) : List α → Prop where
  | here {xs : List α} (hb : b ∈ xs) : AppearsBefore a b (a :: xs)
  | there {x : α} {xs : List α} (h : AppearsBefore a b xs) : AppearsBefore a b (x :: xs)

theorem AppearsBefore.not_self_of_nodup {α : Type} {a : α} {xs : List α}
    (hnd : xs.Nodup) (hab : AppearsBefore a a xs) : False := by
  induction hab with
  | here ha =>
    rw [List.nodup_cons] at hnd
    exact hnd.1 ha
  | there _ ih =>
    rw [List.nodup_cons] at hnd
    exact ih hnd.2

theorem AppearsBefore.trans_of_nodup {α : Type} {a b c : α} {xs : List α}
    (hnd : xs.Nodup) (h1 : AppearsBefore a b xs) (h2 : AppearsBefore b c xs) :
    AppearsBefore a c xs := by
  induction xs with
  | nil => cases h1
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    cases h1 with
    | here hb =>
      cases h2 with
      | here hc => exact AppearsBefore.here hc
      | there hbc =>
        -- a = x, b ∈ xs, AppearsBefore b c xs → c ∈ xs
        have hc : c ∈ xs := by
          clear ih hnd hb
          induction hbc with
          | here hc' => exact List.mem_cons_of_mem _ hc'
          | there _ ih' => exact List.mem_cons_of_mem _ ih'
        exact AppearsBefore.here hc
    | there hab =>
      cases h2 with
      | here hc =>
        -- b = x, AppearsBefore a x xs → x ∈ xs, contradicts Nodup!
        have hx : b ∈ xs := by
          clear ih hc hnd
          induction hab with
          | here hx' => exact List.mem_cons_of_mem _ hx'
          | there _ ih' => exact List.mem_cons_of_mem _ ih'
        exact False.elim (hnd.1 hx)
      | there hbc =>
        exact AppearsBefore.there (ih hnd.2 hab hbc)

/-- Helper: whether a node `u` in `G` has `dirtyConeCached = true`. -/
def isCachedNode (G : TrustGraph) (u : SymId) : Bool :=
  match lookupNode G u with
  | some n => n.dirtyConeCached
  | none   => false

/-- Full 10-part inductive invariant for iterative three-color DFS in
    `traverse_trust_dfs`. -/
structure DfsInv (G : TrustGraph) (root : SymId) (st : DfsState) : Prop where
  /-- 1. Exact correspondence between stack membership and `.gray` color. -/
  stackGray      : ∀ u, u ∈ stackSyms st.stack ↔ st.color u = .gray
  /-- 2. Stack symbols are pairwise distinct (no node is pushed twice while gray). -/
  stackNodup     : (stackSyms st.stack).Nodup
  /-- 3. Stack forms a directed call chain rooted at `root`. -/
  stackChain     : StackChain G root st.stack
  /-- 4. Every remaining callee in any stack frame is a valid edge, and every
         already-processed callee of a frame has been colored non-white (and
         if `cycles = 0`, is already `.black` unless currently on stack above). -/
  remEdges       : ∀ f ∈ st.stack, ∀ v ∈ f.remaining, Edge G f.sym v
  /-- 4b. Every already-processed callee of a stack frame is non-white. -/
  procNonWhite   : ∀ f ∈ st.stack, ∀ v, Edge G f.sym v → v ∉ f.remaining → st.color v ≠ .white
  /-- 5. Every `.black` node has all its callees colored non-white. -/
  blackComplete  : ∀ u, st.color u = .black → ∀ v, Edge G u v → st.color v ≠ .white
  /-- 6. Every non-white node is either `.gray` (on stack) or `.black` (in `finished`),
         and `finished` is duplicate-free with exact `.black` membership. -/
  finishedExact  : st.finished.Nodup ∧ ∀ u, u ∈ st.finished ↔ st.color u = .black
  /-- 7. `visited` is duplicate-free with exact non-white membership. -/
  visitedExact   : st.visited.Nodup ∧ ∀ u, u ∈ st.visited ↔ st.color u ≠ .white
  /-- 8. Cycle soundness: `cycles > 0` implies a true directed cycle reachable from `root`. -/
  cyclesSound    : st.cycles > 0 → HasCycleFrom G root
  /-- 9. Reverse topological order when `cycles = 0`: every edge `u → v` from a
         finished node `u` goes to a node `v` that finished strictly earlier
         (appears later in `st.finished`), and every processed callee of a frame
         whose subtrees have already finished is `.black`. -/
  topoIfZero     : st.cycles = 0 →
      (∀ u v, Edge G u v → u ∈ st.finished → v ∈ st.finished ∧ AppearsBefore u v st.finished) ∧
      (∀ f ∈ st.stack, ∀ v, Edge G f.sym v → v ∉ f.remaining →
        st.color v = .black ∨ (∃ g ∈ st.stack, g.sym = v ∧ AppearsBefore g.sym f.sym (stackSyms st.stack)))
  /-- 10. Honest `dirty_cone_bypassed` count and transitive obligation completeness. -/
  bypassedExact  : st.bypassed = (st.visited.filter (isCachedNode G)).length
  obligations    : ∀ u, u ∈ st.visited → ∀ n, lookupNode G u = some n →
      (∀ a ∈ n.assumes, a ∈ st.assumes) ∧
      (∀ f ∈ n.foreigns, f ∈ st.foreigns) ∧
      (∀ c ∈ n.caps, c ∈ st.caps) ∧
      (∀ w ∈ n.waivers, w ∈ st.waivers)

/-- Establishing `DfsInv` for the initial state `dfsInit rootNode`. -/
theorem dfsInit_inv {G : TrustGraph} {root : SymId} {rootNode : TrustNode}
    (hRoot : lookupNode G root = some rootNode) :
    DfsInv G root (dfsInit rootNode) := by
  have hSym : rootNode.sym = root := lookupNode_sym hRoot
  refine
    { stackGray := ?_
    , stackNodup := ?_
    , stackChain := ?_
    , remEdges := ?_
    , procNonWhite := ?_
    , blackComplete := ?_
    , finishedExact := ?_
    , visitedExact := ?_
    , cyclesSound := ?_
    , topoIfZero := ?_
    , bypassedExact := ?_
    , obligations := ?_
    }
  · intro u
    simp only [dfsInit, stackSyms, List.map, List.mem_singleton, updateColor]
    by_cases h : u = rootNode.sym <;> simp [h]
  · simp [dfsInit, stackSyms]
  · exact StackChain.single (by rw [hSym]; exact Reach.refl root)
  · intro f hf v hv
    simp only [dfsInit, List.mem_singleton] at hf
    subst hf
    exact ⟨rootNode, by rw [hSym]; exact hRoot, hv⟩
  · intro f hf v he hNotRem
    simp only [dfsInit, List.mem_singleton] at hf
    subst hf
    rcases he with ⟨n, hn, hv⟩
    rw [hSym, hRoot] at hn
    injection hn with hnEq
    subst hnEq
    exact False.elim (hNotRem hv)
  · intro u hu
    simp only [dfsInit, updateColor] at hu
    by_cases h : u = rootNode.sym <;> simp [h] at hu
  · refine ⟨List.nodup_nil, ?_⟩
    intro u
    simp only [dfsInit, List.not_mem_nil, false_iff, updateColor]
    by_cases h : u = rootNode.sym <;> simp [h]
  · refine ⟨List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro u
    simp only [dfsInit, List.mem_singleton, updateColor]
    by_cases h : u = rootNode.sym <;> simp [h]
  · intro h; simp [dfsInit] at h
  · intro _
    refine ⟨?_, ?_⟩
    · intro u _ _ hu; cases hu
    · intro f hf v he hNotRem
      simp only [dfsInit, List.mem_singleton] at hf
      subst hf
      rcases he with ⟨n, hn, hv⟩
      rw [hSym, hRoot] at hn
      injection hn with hnEq
      subst hnEq
      exact False.elim (hNotRem hv)
  · simp only [dfsInit, List.filter, isCachedNode, hSym, hRoot]
    cases rootNode.dirtyConeCached <;> rfl
  · intro u hu n hn
    simp only [dfsInit, List.mem_singleton] at hu
    subst hu
    rw [hSym, hRoot] at hn
    injection hn with hnEq
    subst hnEq
    exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

/-- Helper: if `x` is NOT at the head of `stackSyms (top :: rest)` and
    `AppearsBefore g f (stackSyms (top :: rest))` with `f ≠ top.sym`,
    wait: for popping `top`, `top` is at index 0 so nothing appears before `top`! -/
theorem not_appearsBefore_head {α : Type} {x y : α} {xs : List α}
    (hnd : (x :: xs).Nodup) (h : AppearsBefore y x (x :: xs)) : False := by
  rw [List.nodup_cons] at hnd
  cases h with
  | here hx => exact hnd.1 hx
  | there h' =>
    have hx : x ∈ xs := by
      clear hnd
      induction h' with
      | here hx' => exact List.mem_cons_of_mem _ hx'
      | there _ ih => exact List.mem_cons_of_mem _ ih
    exact hnd.1 hx

/-- Main inductive step theorem: `dfsStep` preserves all 10 invariants of `DfsInv`. -/
theorem dfsStep_preserves_inv {G : TrustGraph} {root : SymId} {st st' : DfsState}
    (hInv : DfsInv G root st) (hStep : dfsStep G st = .cont st') :
    DfsInv G root st' := by
  cases hStk : st.stack with
  | nil =>
    simp [dfsStep, hStk] at hStep
  | cons top rest =>
    rcases top with ⟨u, rem⟩
    cases rem with
    | nil =>
      -- Popping completed node `u`, coloring it `.black`, prepending to `finished`.
      simp only [dfsStep, hStk, DfsStepOutcome.cont.injEq] at hStep
      subst hStep
      have hStkNd : (u :: stackSyms rest).Nodup := by
        simpa [hStk, stackSyms] using hInv.stackNodup
      rw [List.nodup_cons] at hStkNd
      have huNotRest : u ∉ stackSyms rest := hStkNd.1
      have hRestNd : (stackSyms rest).Nodup := hStkNd.2
      have huGray : st.color u = .gray :=
        (hInv.stackGray u).1 (by simp [hStk, stackSyms])
      have huNotFin : u ∉ st.finished := by
        intro hmem
        have hb := (hInv.finishedExact.2 u).1 hmem
        rw [huGray] at hb; cases hb
      have hRestChain : StackChain G root rest := by
        have hc := hInv.stackChain
        rw [hStk] at hc
        cases hc with
        | single _ => exact StackChain.nil
        | cons _ htl => exact htl
      refine
        { stackGray := ?_
        , stackNodup := hRestNd
        , stackChain := hRestChain
        , remEdges := ?_
        , procNonWhite := ?_
        , blackComplete := ?_
        , finishedExact := ?_
        , visitedExact := ?_
        , cyclesSound := hInv.cyclesSound
        , topoIfZero := ?_
        , bypassedExact := hInv.bypassedExact
        , obligations := hInv.obligations
        }
      · intro x
        dsimp only
        by_cases hx : x = u
        · subst hx
          simp [updateColor_self, huNotRest]
        · rw [updateColor_ne _ _ hx, ← hInv.stackGray x]
          simp [hStk, stackSyms, hx]
      · intro f hf v hv
        exact hInv.remEdges f (by rw [hStk]; exact List.mem_cons_of_mem _ hf) v hv
      · intro f hf v he hNotRem
        dsimp only
        by_cases hvu : v = u
        · subst hvu; simp [updateColor_self]
        · rw [updateColor_ne _ _ hvu]
          exact hInv.procNonWhite f (by rw [hStk]; exact List.mem_cons_of_mem _ hf) v he hNotRem
      · intro x hx v hv
        dsimp only at hx ⊢
        by_cases hxu : x = u
        · subst hxu
          by_cases hvu : v = x
          · subst hvu; simp [updateColor_self]
          · rw [updateColor_ne _ _ hvu]
            exact hInv.procNonWhite ⟨x, []⟩ (by rw [hStk]; exact List.mem_cons_self) v hv (by simp)
        · rw [updateColor_ne _ _ hxu] at hx
          by_cases hvu : v = u
          · subst hvu; simp [updateColor_self]
          · rw [updateColor_ne _ _ hvu]
            exact hInv.blackComplete x hx v hv
      · refine ⟨List.nodup_cons.2 ⟨huNotFin, hInv.finishedExact.1⟩, ?_⟩
        intro x
        dsimp only
        by_cases hx : x = u
        · subst hx; simp [updateColor_self]
        · rw [updateColor_ne _ _ hx, List.mem_cons, hInv.finishedExact.2 x]
          simp [hx]
      · refine ⟨hInv.visitedExact.1, ?_⟩
        intro x
        dsimp only
        rw [hInv.visitedExact.2 x]
        by_cases hx : x = u
        · subst hx; simp [updateColor_self, huGray]
        · rw [updateColor_ne _ _ hx]
      · intro hCyc
        have ⟨hTopo, hProc⟩ := hInv.topoIfZero hCyc
        refine ⟨?_, ?_⟩
        · intro x v he hxFin
          dsimp only at hxFin ⊢
          simp only [List.mem_cons] at hxFin
          rcases hxFin with rfl | hxOld
          · have hvStatus := hProc ⟨x, []⟩ (by rw [hStk]; exact List.mem_cons_self) v he (by simp)
            rcases hvStatus with hvBlack | ⟨g, hgStk, hgEq, hBef⟩
            · have hvFin : v ∈ st.finished := (hInv.finishedExact.2 v).2 hvBlack
              exact ⟨List.mem_cons_of_mem _ hvFin, AppearsBefore.here hvFin⟩
            · rw [hStk] at hBef
              have hStkNd' : (x :: stackSyms rest).Nodup := List.nodup_cons.2 ⟨huNotRest, hRestNd⟩
              exact False.elim (not_appearsBefore_head hStkNd' hBef)
          · have ⟨hvFin, hBef⟩ := hTopo x v he hxOld
            exact ⟨List.mem_cons_of_mem _ hvFin, AppearsBefore.there hBef⟩
        · intro f hf v he hNotRem
          dsimp only at hf ⊢
          have hfOld : f ∈ st.stack := by rw [hStk]; exact List.mem_cons_of_mem _ hf
          have hvStatus := hProc f hfOld v he hNotRem
          rcases hvStatus with hvBlack | ⟨g, hgStk, hgEq, hBef⟩
          · by_cases hvu : v = u
            · subst hvu; exact Or.inl (updateColor_self _ _ _)
            · exact Or.inl (by rw [updateColor_ne _ _ hvu]; exact hvBlack)
          · by_cases hvu : v = u
            · subst hvu; exact Or.inl (updateColor_self _ _ _)
            · right
              rw [hStk] at hgStk hBef
              cases hgStk with
              | head _ => exact False.elim (hvu hgEq.symm)
              | tail _ hgRest =>
                cases hBef with
                | here _ => exact False.elim (hvu hgEq.symm)
                | there hBef' => exact ⟨g, hgRest, hgEq, hBef'⟩
    | cons v vs =>
      -- Processing callee `v` of `u`
      simp only [dfsStep, hStk] at hStep
      have hEdgeUV : Edge G u v :=
        hInv.remEdges ⟨u, v :: vs⟩ (by rw [hStk]; exact List.mem_cons_self) v List.mem_cons_self
      cases hColV : st.color v with
      | gray =>
        -- Back-edge to gray ancestor `v` → increments `cycles`!
        rw [hColV] at hStep
        simp only [DfsStepOutcome.cont.injEq] at hStep
        subst hStep
        have hvInStk : v ∈ stackSyms st.stack := (hInv.stackGray v).2 hColV
        rw [hStk] at hvInStk
        simp only [stackSyms, List.mem_map] at hvInStk
        rcases hvInStk with ⟨fv, hfvMem, hfvSym⟩
        have hChain := hInv.stackChain
        rw [hStk] at hChain
        have hReachVU : Reach G v u := by
          rw [← hfvSym]
          exact hChain.mem_reach_top hfvMem
        have hReachRootV : Reach G root v := by
          rw [← hfvSym]
          exact hChain.mem_reach_root hfvMem
        have hCycle : HasCycleFrom G root :=
          ⟨v, hReachRootV, NonEmptyPath.append_edge hReachVU hEdgeUV⟩
        have hParentChain : StackChain G root (⟨u, vs⟩ :: rest) := by
          cases hChain with
          | single hr => exact StackChain.single hr
          | cons he htl => exact StackChain.cons he htl
        refine
          { stackGray := fun x => by
              have h := hInv.stackGray x
              simpa [hStk, stackSyms] using h
          , stackNodup := by simpa [hStk, stackSyms] using hInv.stackNodup
          , stackChain := hParentChain
          , remEdges := fun f hf w hw => by
              simp only [List.mem_cons] at hf
              rcases hf with rfl | hfRest
              · exact hInv.remEdges ⟨u, v :: vs⟩ (by rw [hStk]; exact List.mem_cons_self) w
                  (List.mem_cons_of_mem _ hw)
              · exact hInv.remEdges f (by rw [hStk]; exact List.mem_cons_of_mem _ hfRest) w hw
          , procNonWhite := fun f hf w he hNotRem => by
              simp only [List.mem_cons] at hf
              rcases hf with rfl | hfRest
              · by_cases hwv : w = v
                · subst hwv; rw [hColV]; intro h; cases h
                · exact hInv.procNonWhite ⟨u, v :: vs⟩ (by rw [hStk]; exact List.mem_cons_self) w he
                    (by simp [hwv, hNotRem])
              · exact hInv.procNonWhite f (by rw [hStk]; exact List.mem_cons_of_mem _ hfRest) w he hNotRem
          , blackComplete := hInv.blackComplete
          , finishedExact := hInv.finishedExact
          , visitedExact := hInv.visitedExact
          , cyclesSound := fun _ => hCycle
          , topoIfZero := fun h0 => by dsimp only at h0; omega
          , bypassedExact := hInv.bypassedExact
          , obligations := hInv.obligations
          }
      | black =>
        -- DAG diamond / cross-edge to already-finished `.black` node `v` → `cycles` UNCHANGED!
        rw [hColV] at hStep
        simp only [DfsStepOutcome.cont.injEq] at hStep
        subst hStep
        have hChain := hInv.stackChain
        rw [hStk] at hChain
        have hParentChain : StackChain G root (⟨u, vs⟩ :: rest) := by
          cases hChain with
          | single hr => exact StackChain.single hr
          | cons he htl => exact StackChain.cons he htl
        refine
          { stackGray := fun x => by
              have h := hInv.stackGray x
              simpa [hStk, stackSyms] using h
          , stackNodup := by simpa [hStk, stackSyms] using hInv.stackNodup
          , stackChain := hParentChain
          , remEdges := fun f hf w hw => by
              simp only [List.mem_cons] at hf
              rcases hf with rfl | hfRest
              · exact hInv.remEdges ⟨u, v :: vs⟩ (by rw [hStk]; exact List.mem_cons_self) w
                  (List.mem_cons_of_mem _ hw)
              · exact hInv.remEdges f (by rw [hStk]; exact List.mem_cons_of_mem _ hfRest) w hw
          , procNonWhite := fun f hf w he hNotRem => by
              simp only [List.mem_cons] at hf
              rcases hf with rfl | hfRest
              · by_cases hwv : w = v
                · subst hwv; rw [hColV]; intro h; cases h
                · exact hInv.procNonWhite ⟨u, v :: vs⟩ (by rw [hStk]; exact List.mem_cons_self) w he
                    (by simp [hwv, hNotRem])
              · exact hInv.procNonWhite f (by rw [hStk]; exact List.mem_cons_of_mem _ hfRest) w he hNotRem
          , blackComplete := hInv.blackComplete
          , finishedExact := hInv.finishedExact
          , visitedExact := hInv.visitedExact
          , cyclesSound := hInv.cyclesSound
          , topoIfZero := fun hCyc => by
              have ⟨hTopo, hProc⟩ := hInv.topoIfZero hCyc
              refine ⟨hTopo, ?_⟩
              intro f hf w he hNotRem
              simp only [List.mem_cons] at hf
              rcases hf with rfl | hfRest
              · by_cases hwm : w = v
                · subst hwm; exact Or.inl hColV
                · have hNotOld : w ∉ v :: vs := by simp [hwm, hNotRem]
                  have hr := hProc ⟨u, v :: vs⟩ (by rw [hStk]; exact List.mem_cons_self) w he hNotOld
                  rcases hr with hb | ⟨g, hgStk, hgEq, hBef⟩
                  · exact Or.inl hb
                  · rw [hStk] at hgStk hBef
                    right
                    cases hgStk with
                    | head _ => exact ⟨⟨u, vs⟩, List.mem_cons_self, hgEq, by simpa [stackSyms] using hBef⟩
                    | tail _ hgR => exact ⟨g, List.mem_cons_of_mem _ hgR, hgEq, by simpa [stackSyms] using hBef⟩
              · have hr := hProc f (by rw [hStk]; exact List.mem_cons_of_mem _ hfRest) w he hNotRem
                rcases hr with hb | ⟨g, hgStk, hgEq, hBef⟩
                · exact Or.inl hb
                · rw [hStk] at hgStk hBef
                  right
                  cases hgStk with
                  | head _ => exact ⟨⟨u, vs⟩, List.mem_cons_self, hgEq, by simpa [stackSyms] using hBef⟩
                  | tail _ hgR => exact ⟨g, List.mem_cons_of_mem _ hgR, hgEq, by simpa [stackSyms] using hBef⟩
          , bypassedExact := hInv.bypassedExact
          , obligations := hInv.obligations
          }
      | white =>
        -- Fresh `.white` callee `v` → look up `vn`, color `.gray`, push onto stack!
        rw [hColV] at hStep
        cases hLook : lookupNode G v with
        | none =>
          rw [hLook] at hStep
          cases hStep
        | some vn =>
          rw [hLook] at hStep
          simp only [DfsStepOutcome.cont.injEq] at hStep
          subst hStep
          have hvSym : vn.sym = v := lookupNode_sym hLook
          have hvNotStk : v ∉ stackSyms st.stack := by
            intro hm
            have hg := (hInv.stackGray v).1 hm
            rw [hColV] at hg; cases hg
          have hvNotVis : v ∉ st.visited := by
            intro hm
            exact (hInv.visitedExact.2 v).1 hm hColV
          have hvNotFin : v ∉ st.finished := by
            intro hm
            have hb := (hInv.finishedExact.2 v).1 hm
            rw [hColV] at hb; cases hb
          have hChain := hInv.stackChain
          rw [hStk] at hChain
          have hParentChain : StackChain G root (⟨u, vs⟩ :: rest) := by
            cases hChain with
            | single hr => exact StackChain.single hr
            | cons he htl => exact StackChain.cons he htl
          have hNewChain : StackChain G root (⟨v, vn.callees⟩ :: ⟨u, vs⟩ :: rest) :=
            StackChain.cons hEdgeUV hParentChain
          refine
            { stackGray := fun x => by
                dsimp only
                by_cases hxv : x = v
                · subst hxv
                  simp [stackSyms, updateColor_self]
                · rw [updateColor_ne _ _ hxv, ← hInv.stackGray x]
                  simp [hStk, stackSyms, hxv]
            , stackNodup := by
                simp only [stackSyms, List.map_cons, List.nodup_cons]
                refine ⟨by simpa [hStk, stackSyms] using hvNotStk, ?_⟩
                simpa [hStk, stackSyms] using hInv.stackNodup
            , stackChain := hNewChain
            , remEdges := fun f hf w hw => by
                simp only [List.mem_cons] at hf
                rcases hf with rfl | rfl | hfRest
                · exact ⟨vn, hLook, hw⟩
                · exact hInv.remEdges ⟨u, v :: vs⟩ (by rw [hStk]; exact List.mem_cons_self) w
                    (List.mem_cons_of_mem _ hw)
                · exact hInv.remEdges f (by rw [hStk]; exact List.mem_cons_of_mem _ hfRest) w hw
            , procNonWhite := fun f hf w he hNotRem => by
                dsimp only at hf ⊢
                simp only [List.mem_cons] at hf
                rcases hf with rfl | rfl | hfRest
                · rcases he with ⟨n, hn, hw⟩
                  rw [hLook] at hn; injection hn with hnEq; subst hnEq
                  exact False.elim (hNotRem hw)
                · by_cases hwv : w = v
                  · subst hwv; simp [updateColor_self]
                  · rw [updateColor_ne _ _ hwv]
                    exact hInv.procNonWhite ⟨u, v :: vs⟩ (by rw [hStk]; exact List.mem_cons_self) w he
                      (by simp [hwv, hNotRem])
                · by_cases hwv : w = v
                  · subst hwv; simp [updateColor_self]
                  · rw [updateColor_ne _ _ hwv]
                    exact hInv.procNonWhite f (by rw [hStk]; exact List.mem_cons_of_mem _ hfRest) w he hNotRem
            , blackComplete := fun x hx w hw => by
                dsimp only at hx ⊢
                by_cases hxv : x = v
                · subst hxv; simp [updateColor_self] at hx
                · rw [updateColor_ne _ _ hxv] at hx
                  by_cases hwv : w = v
                  · subst hwv; simp [updateColor_self]
                  · rw [updateColor_ne _ _ hwv]
                    exact hInv.blackComplete x hx w hw
            , finishedExact := ⟨hInv.finishedExact.1, fun x => by
                dsimp only
                by_cases hxv : x = v
                · subst hxv; simp [updateColor_self, hvNotFin]
                · rw [updateColor_ne _ _ hxv, hInv.finishedExact.2 x]⟩
            , visitedExact := ⟨List.nodup_cons.2 ⟨hvNotVis, hInv.visitedExact.1⟩, fun x => by
                dsimp only
                by_cases hxv : x = v
                · subst hxv; simp [updateColor_self]
                · rw [updateColor_ne _ _ hxv, List.mem_cons, hInv.visitedExact.2 x]
                  simp [hxv]⟩
            , cyclesSound := hInv.cyclesSound
            , topoIfZero := fun hCyc => by
                have ⟨hTopo, hProc⟩ := hInv.topoIfZero hCyc
                refine ⟨hTopo, ?_⟩
                intro f hf w he hNotRem
                dsimp only at hf ⊢
                simp only [List.mem_cons] at hf
                rcases hf with rfl | rfl | hfRest
                · rcases he with ⟨n, hn, hw⟩
                  rw [hLook] at hn; injection hn with hnEq; subst hnEq
                  exact False.elim (hNotRem hw)
                · by_cases hwv : w = v
                  · subst hwv
                    right
                    refine ⟨⟨w, vn.callees⟩, List.mem_cons_self, rfl, ?_⟩
                    exact AppearsBefore.here List.mem_cons_self
                  · have hNotOld : w ∉ v :: vs := by simp [hwv, hNotRem]
                    have hr := hProc ⟨u, v :: vs⟩ (by rw [hStk]; exact List.mem_cons_self) w he hNotOld
                    rcases hr with hb | ⟨g, hgStk, hgEq, hBef⟩
                    · exact Or.inl (by rw [updateColor_ne _ _ hwv]; exact hb)
                    · rw [hStk] at hgStk hBef
                      right
                      cases hgStk with
                      | head _ =>
                        exact ⟨⟨u, vs⟩, List.mem_cons_of_mem _ List.mem_cons_self, hgEq,
                          AppearsBefore.there (by simpa [stackSyms] using hBef)⟩
                      | tail _ hgR =>
                        exact ⟨g, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hgR), hgEq,
                          AppearsBefore.there (by simpa [stackSyms] using hBef)⟩
                · have hr := hProc f (by rw [hStk]; exact List.mem_cons_of_mem _ hfRest) w he hNotRem
                  rcases hr with hb | ⟨g, hgStk, hgEq, hBef⟩
                  · by_cases hwv : w = v
                    · subst hwv
                      -- `w = v` was white, cannot be black!
                      rw [hColV] at hb; cases hb
                    · exact Or.inl (by rw [updateColor_ne _ _ hwv]; exact hb)
                  · rw [hStk] at hgStk hBef
                    right
                    cases hgStk with
                    | head _ =>
                      exact ⟨⟨u, vs⟩, List.mem_cons_of_mem _ List.mem_cons_self, hgEq,
                        AppearsBefore.there (by simpa [stackSyms] using hBef)⟩
                    | tail _ hgR =>
                      exact ⟨g, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hgR), hgEq,
                        AppearsBefore.there (by simpa [stackSyms] using hBef)⟩
            , bypassedExact := by
                rw [hInv.bypassedExact]
                simp only [List.filter, isCachedNode, hLook]
                cases vn.dirtyConeCached <;> simp [Nat.add_comm]
            , obligations := fun x hx n hn => by
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hxOld
                · rw [hLook] at hn; injection hn with hnEq; subst hnEq
                  exact ⟨fun _ h => List.mem_append_left _ h,
                         fun _ h => List.mem_append_left _ h,
                         fun _ h => List.mem_append_left _ h,
                         fun _ h => List.mem_append_left _ h⟩
                · have ⟨ha, hf, hc, hw⟩ := hInv.obligations x hxOld n hn
                  exact ⟨fun a h => List.mem_append_right _ (ha a h),
                         fun f h => List.mem_append_right _ (hf f h),
                         fun c h => List.mem_append_right _ (hc c h),
                         fun w h => List.mem_append_right _ (hw w h)⟩
            }


/-- Helper: `dfsStep G st = .done st1` iff `st.stack = [] ∧ st1 = st`. -/
theorem dfsStep_done_iff {G : TrustGraph} {st st1 : DfsState}
    (h : dfsStep G st = .done st1) : st.stack = [] ∧ st1 = st := by
  cases hStk : st.stack with
  | nil =>
    simp [dfsStep, hStk] at h
    exact ⟨rfl, h.symm⟩
  | cons top rest =>
    rcases top with ⟨u, rem⟩
    cases rem with
    | nil => simp [dfsStep, hStk] at h
    | cons v vs =>
      simp only [dfsStep, hStk] at h
      cases hC : st.color v with
      | gray | black => rw [hC] at h; cases h
      | white =>
        rw [hC] at h
        cases hL : lookupNode G v with
        | none => rw [hL] at h; cases h
        | some _ => rw [hL] at h; cases h

/-- Multi-step invariant preservation across `dfsRun`. -/
theorem dfsRun_preserves_inv {G : TrustGraph} {root : SymId} (fuel : Nat) {st st' : DfsState}
    (hInv : DfsInv G root st)
    (hRun : dfsRun G fuel st = .done st' ∨ dfsRun G fuel st = .cont st') :
    DfsInv G root st' := by
  induction fuel generalizing st with
  | zero =>
    simp only [dfsRun] at hRun
    rcases hRun with h | h
    · cases h
    · injection h with hEq; subst hEq; exact hInv
  | succ k ih =>
    simp only [dfsRun] at hRun
    cases hStep : dfsStep G st with
    | done st1 =>
      rw [hStep] at hRun
      rcases hRun with h | h
      · injection h with hEq; subst hEq
        have ⟨_, hEq'⟩ := dfsStep_done_iff hStep
        subst hEq'; exact hInv
      · cases h
    | errMissingCallee u v =>
      rw [hStep] at hRun
      rcases hRun with h | h <;> cases h
    | cont st1 =>
      rw [hStep] at hRun
      exact ih (dfsStep_preserves_inv hInv hStep) hRun

/-- When `dfsRun` terminates with `.done st'`, the DFS stack is empty and every
    visited node is colored `.black` (and in `st'.finished`). -/
theorem dfsRun_done_stack_nil {G : TrustGraph} (fuel : Nat) {st st' : DfsState}
    (hRun : dfsRun G fuel st = .done st') : st'.stack = [] := by
  induction fuel generalizing st with
  | zero => simp [dfsRun] at hRun
  | succ k ih =>
    simp only [dfsRun] at hRun
    cases hStep : dfsStep G st with
    | done st1 =>
      rw [hStep] at hRun
      injection hRun with hEq; subst hEq
      have ⟨hNil, hEq'⟩ := dfsStep_done_iff hStep
      subst hEq'; exact hNil
    | errMissingCallee u v => rw [hStep] at hRun; cases hRun
    | cont st1 => rw [hStep] at hRun; exact ih hRun

/-- Helper: when `st.stack = []`, no node is `.gray`, so every non-white node is `.black`. -/
theorem dfsInv_done_nonwhite_is_black {G : TrustGraph} {root : SymId} {st : DfsState}
    (hInv : DfsInv G root st) (hEmpty : st.stack = []) {u : SymId}
    (hNw : st.color u ≠ .white) : st.color u = .black := by
  cases hc : st.color u with
  | white => exact False.elim (hNw hc)
  | gray =>
    have hmem := (hInv.stackGray u).2 hc
    rw [hEmpty] at hmem
    cases hmem
  | black => rfl

/-- Helper: `root` is never `.white` once `dfsInit` has run (color only moves
    `white → gray → black`, never back to `white`). -/
theorem dfsStep_nonwhite_monotone {G : TrustGraph} {st st' : DfsState}
    (hStep : dfsStep G st = .cont st') {u : SymId} (hNw : st.color u ≠ .white) :
    st'.color u ≠ .white := by
  cases hStk : st.stack with
  | nil => simp [dfsStep, hStk] at hStep
  | cons top rest =>
    rcases top with ⟨x, rem⟩
    cases rem with
    | nil =>
      simp only [dfsStep, hStk, DfsStepOutcome.cont.injEq] at hStep
      subst hStep
      by_cases hux : u = x
      · subst hux; simp [updateColor_self]
      · dsimp only; rw [updateColor_ne _ _ hux]; exact hNw
    | cons v vs =>
      simp only [dfsStep, hStk] at hStep
      cases hCol : st.color v with
      | gray | black =>
        rw [hCol] at hStep
        simp only [DfsStepOutcome.cont.injEq] at hStep
        subst hStep
        exact hNw
      | white =>
        rw [hCol] at hStep
        cases hLook : lookupNode G v with
        | none => rw [hLook] at hStep; cases hStep
        | some vn =>
          rw [hLook] at hStep
          simp only [DfsStepOutcome.cont.injEq] at hStep
          subst hStep
          by_cases huv : u = v
          · subst huv; simp [updateColor_self]
          · dsimp only; rw [updateColor_ne _ _ huv]; exact hNw

theorem dfsRun_nonwhite_monotone {G : TrustGraph} (fuel : Nat) {st st' : DfsState}
    (hRun : dfsRun G fuel st = .done st' ∨ dfsRun G fuel st = .cont st')
    {u : SymId} (hNw : st.color u ≠ .white) : st'.color u ≠ .white := by
  induction fuel generalizing st with
  | zero =>
    simp only [dfsRun] at hRun
    rcases hRun with h | h
    · cases h
    · injection h with hEq; subst hEq; exact hNw
  | succ k ih =>
    simp only [dfsRun] at hRun
    cases hStep : dfsStep G st with
    | done st1 =>
      rw [hStep] at hRun
      rcases hRun with h | h
      · injection h with hEq; subst hEq
        have ⟨_, hEq'⟩ := dfsStep_done_iff hStep
        subst hEq'; exact hNw
      · cases h
    | errMissingCallee _ _ => rw [hStep] at hRun; rcases hRun with h | h <;> cases h
    | cont st1 =>
      rw [hStep] at hRun
      exact ih hRun (dfsStep_nonwhite_monotone hStep hNw)

/-- Reachability Completeness (Zero Cache-Cutoff Omission):
    When three-color DFS completes from `rootNode`, EVERY symbol `v` reachable
    from `root` is visited and colored `.black` — regardless of `dirtyConeCached`. -/
theorem dfs_reach_complete {G : TrustGraph} {root : SymId} {rootNode : TrustNode}
    (hRoot : lookupNode G root = some rootNode)
    (fuel : Nat) {st' : DfsState}
    (hRun : dfsRun G fuel (dfsInit rootNode) = .done st') :
    ∀ v, Reach G root v → v ∈ st'.visited ∧ st'.color v = .black := by
  have hInv := dfsRun_preserves_inv fuel (dfsInit_inv hRoot) (Or.inl hRun)
  have hEmpty := dfsRun_done_stack_nil fuel hRun
  have hSym := lookupNode_sym hRoot
  have hRootNw0 : (dfsInit rootNode).color root ≠ .white := by
    simp [dfsInit, hSym, updateColor_self]
  have hRootNw : st'.color root ≠ .white :=
    dfsRun_nonwhite_monotone fuel (Or.inl hRun) hRootNw0
  have hStepNw : ∀ u v, Reach G u v → st'.color u ≠ .white → st'.color v ≠ .white := by
    intro u v hR
    induction hR with
    | refl _ => intro h; exact h
    | @step x y z he _ ih =>
      intro hxNw
      have hxBlack : st'.color x = .black := dfsInv_done_nonwhite_is_black hInv hEmpty hxNw
      have hyNw : st'.color y ≠ .white := hInv.blackComplete x hxBlack y he
      exact ih hyNw
  intro v hReach
  have hNw : st'.color v ≠ .white := hStepNw root v hReach hRootNw
  exact ⟨(hInv.visitedExact.2 v).2 hNw, dfsInv_done_nonwhite_is_black hInv hEmpty hNw⟩

/-- Back-Edge Cycle Soundness: if `dfsRun` reports `st'.cycles > 0`, then `G`
    genuinely contains a directed cycle reachable from `root`. -/
theorem dfs_cycles_sound {G : TrustGraph} {root : SymId} {rootNode : TrustNode}
    (hRoot : lookupNode G root = some rootNode)
    (fuel : Nat) {st' : DfsState}
    (hRun : dfsRun G fuel (dfsInit rootNode) = .done st' ∨
            dfsRun G fuel (dfsInit rootNode) = .cont st')
    (hPos : st'.cycles > 0) :
    HasCycleFrom G root :=
  (dfsRun_preserves_inv fuel (dfsInit_inv hRoot) hRun).cyclesSound hPos

/-- DAG Acyclicity Zero-Cycles Theorem: if the reachable subgraph from `root`
    is acyclic (including any arbitrary DAG diamonds `root → a → c, root → b → c`),
    then `st'.cycles = 0` at every step and upon completion! -/
theorem dfs_acyclic_zero_cycles {G : TrustGraph} {root : SymId} {rootNode : TrustNode}
    (hRoot : lookupNode G root = some rootNode)
    (hAcyc : IsAcyclicFrom G root)
    (fuel : Nat) {st' : DfsState}
    (hRun : dfsRun G fuel (dfsInit rootNode) = .done st' ∨
            dfsRun G fuel (dfsInit rootNode) = .cont st') :
    st'.cycles = 0 := by
  match hC : st'.cycles with
  | 0 => rfl
  | k + 1 =>
    have hPos : st'.cycles > 0 := by omega
    exact False.elim (hAcyc (dfs_cycles_sound hRoot fuel hRun hPos))

/-- Cycle Completeness Theorem: if `G` contains a directed cycle reachable from
    `root` and `dfsRun` completes (`.done st'`), then `st'.cycles ≥ 1`. -/
theorem dfs_cycle_complete {G : TrustGraph} {root : SymId} {rootNode : TrustNode}
    (hRoot : lookupNode G root = some rootNode)
    (fuel : Nat) {st' : DfsState}
    (hRun : dfsRun G fuel (dfsInit rootNode) = .done st')
    (hCyc : HasCycleFrom G root) :
    st'.cycles ≥ 1 := by
  match hC : st'.cycles with
  | k + 1 => omega
  | 0 =>
  have hZero : st'.cycles = 0 := hC
  have hInv := dfsRun_preserves_inv fuel (dfsInit_inv hRoot) (Or.inl hRun)
  have hTopo := (hInv.topoIfZero hZero).1
  rcases hCyc with ⟨u, hReachU, hLoopU⟩
  have hUBlack : st'.color u = .black := (dfs_reach_complete hRoot fuel hRun u hReachU).2
  have hUFin : u ∈ st'.finished := (hInv.finishedExact.2 u).2 hUBlack
  -- Along any NonEmptyPath x y from x ∈ finished, AppearsBefore x y st'.finished!
  have hPathBef : ∀ x y, NonEmptyPath G x y → x ∈ st'.finished →
      y ∈ st'.finished ∧ AppearsBefore x y st'.finished := by
    intro x y hp
    induction hp with
    | single he => intro hx; exact hTopo _ _ he hx
    | step he _ ih =>
      intro hx
      have ⟨hyFin, hxy⟩ := hTopo _ _ he hx
      have ⟨hzFin, hyz⟩ := ih hyFin
      exact ⟨hzFin, AppearsBefore.trans_of_nodup hInv.finishedExact.1 hxy hyz⟩
  have ⟨_, hSelf⟩ := hPathBef u u hLoopU hUFin
  exact False.elim (AppearsBefore.not_self_of_nodup hInv.finishedExact.1 hSelf)

/-- Full Biconditional Cycle Classification Theorem:
    Upon completion of three-color DFS from `root`, `st'.cycles > 0` holds
    IF AND ONLY IF the reachable subgraph from `root` contains a true directed cycle! -/
theorem dfs_cycles_iff_hasCycle {G : TrustGraph} {root : SymId} {rootNode : TrustNode}
    (hRoot : lookupNode G root = some rootNode)
    (fuel : Nat) {st' : DfsState}
    (hRun : dfsRun G fuel (dfsInit rootNode) = .done st') :
    st'.cycles > 0 ↔ HasCycleFrom G root :=
  ⟨dfs_cycles_sound hRoot fuel (Or.inl hRun), dfs_cycle_complete hRoot fuel hRun⟩

/-- Honest `dirty_cone_bypassed` Exactness & Upper Bound:
    `st'.bypassed` equals the exact count of visited nodes with `dirtyConeCached = true`
    and never exceeds `st'.visited.length`. -/
theorem dfs_dirty_cone_bypassed_exact {G : TrustGraph} {root : SymId} {rootNode : TrustNode}
    (hRoot : lookupNode G root = some rootNode)
    (fuel : Nat) {st' : DfsState}
    (hRun : dfsRun G fuel (dfsInit rootNode) = .done st' ∨
            dfsRun G fuel (dfsInit rootNode) = .cont st') :
    st'.bypassed = (st'.visited.filter (isCachedNode G)).length ∧
    st'.bypassed ≤ st'.visited.length := by
  have hInv := dfsRun_preserves_inv fuel (dfsInit_inv hRoot) hRun
  refine ⟨hInv.bypassedExact, ?_⟩
  rw [hInv.bypassedExact]
  exact List.length_filter_le (isCachedNode G) st'.visited

/-- Fresh AST Audit Separation Theorem (`bypassed != visited`):
    When every node in `G` has `dirtyConeCached = false` (as constructed by
    `resolve_trust_graph_nodes` in `cli_tools_trust_ast.zed`), `st'.bypassed = 0`,
    and since `root` is visited (`st'.visited.length ≥ 1`), `st'.bypassed ≠ st'.visited.length`! -/
theorem dfs_fresh_ast_bypassed_zero {G : TrustGraph} {root : SymId} {rootNode : TrustNode}
    (hRoot : lookupNode G root = some rootNode)
    (hNoneCached : ∀ n ∈ G.nodes, n.dirtyConeCached = false)
    (fuel : Nat) {st' : DfsState}
    (hRun : dfsRun G fuel (dfsInit rootNode) = .done st') :
    st'.bypassed = 0 ∧ st'.bypassed ≠ st'.visited.length := by
  have hInv := dfsRun_preserves_inv fuel (dfsInit_inv hRoot) (Or.inl hRun)
  have hAllFalse : ∀ u, isCachedNode G u = false := by
    intro u
    unfold isCachedNode
    cases hL : lookupNode G u with
    | none => rfl
    | some n =>
      unfold lookupNode at hL
      exact hNoneCached n (List.mem_of_find?_eq_some hL)
  have hFiltNil : st'.visited.filter (isCachedNode G) = [] := by
    induction st'.visited with
    | nil => rfl
    | cons x xs ih => simp [List.filter, hAllFalse x, ih]
  have hByp0 : st'.bypassed = 0 := by
    rw [hInv.bypassedExact, hFiltNil]; rfl
  have hRootVis : root ∈ st'.visited :=
    (dfs_reach_complete hRoot fuel hRun root (Reach.refl root)).1
  have hPos : 0 < st'.visited.length := by
    cases hV : st'.visited with
    | nil => rw [hV] at hRootVis; cases hRootVis
    | cons _ _ => simp
  exact ⟨hByp0, by omega⟩

/-- Transitive `@assume` Soundness & Worst-Case `TrustTier` Theorem:
    If ANY node `v` reachable from `root` carries an `@assume` axiom `ax`, then
    upon completion `ax ∈ st'.assumes`, `classifyDfsTier st' ≠ .pureProved`, and
    `trustTierRank (classifyDfsTier st') ≥ 2`. -/
theorem dfs_reachable_assume_not_pureProved {G : TrustGraph} {root : SymId} {rootNode : TrustNode}
    (hRoot : lookupNode G root = some rootNode)
    (fuel : Nat) {st' : DfsState}
    (hRun : dfsRun G fuel (dfsInit rootNode) = .done st')
    {v : SymId} {vn : TrustNode} {ax : String}
    (hReach : Reach G root v)
    (hLook : lookupNode G v = some vn)
    (hAx : ax ∈ vn.assumes) :
    ax ∈ st'.assumes ∧
    classifyDfsTier st' ≠ .pureProved ∧
    trustTierRank (classifyDfsTier st') ≥ 2 := by
  have hInv := dfsRun_preserves_inv fuel (dfsInit_inv hRoot) (Or.inl hRun)
  have hVis := (dfs_reach_complete hRoot fuel hRun v hReach).1
  have hAxIn : ax ∈ st'.assumes := (hInv.obligations v hVis vn hLook).1 ax hAx
  have hNotEmpty : st'.assumes.isEmpty = false := by
    cases hA : st'.assumes with
    | nil => rw [hA] at hAxIn; cases hAxIn
    | cons _ _ => rfl
  refine ⟨hAxIn, ?_, ?_⟩
  · unfold classifyDfsTier
    cases st'.waivers.isEmpty <;> cases st'.foreigns.isEmpty <;> simp [hNotEmpty]
  · unfold classifyDfsTier
    cases st'.waivers.isEmpty <;> cases st'.foreigns.isEmpty <;> simp [hNotEmpty, trustTierRank]

/-! ============================================================================
    SECTION 4: FAITHFUL `expr_txt` OPERATOR RENDERING & MULTI-CLAUSE CONTRACTS
    ============================================================================ -/

/-- Exact operator spelling for `BinOp` matching `syntax.ast.expr_ops.bin_op_as_str`. -/
def binOpAsStr : BinOp → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .rem => "%"
  | .eq  => "=="
  | .ne  => "!="
  | .lt  => "<"
  | .le  => "<="
  | .gt  => ">"
  | .ge  => ">="
  | .and => "&&"
  | .or  => "||"

/-- Exact operator spelling for `UnaryOp`. -/
def unaryOpAsStr : UnaryOp → String
  | .neg => "-"
  | .not => "!"

/-- Exact operator spelling for `ParBoolOp`. -/
def parBoolOpAsStr : ParBoolOp → String
  | .parAnd => "&&&"
  | .parOr  => "|||"

/-- Exact operator spelling for `RangeKind`. -/
def rangeKindAsStr : RangeKind → String
  | .excl => "..<"
  | .incl => "..="

/-- Operator Injectivity: distinct `BinOp` values NEVER collapse to the same
    string (refuting the pre-E21 bug that collapsed `+`, `-`, `*`, `<`, `>`,
    `!=`, `||` into `"&&"`). -/
theorem binOpAsStr_inj {o1 o2 : BinOp} (h : binOpAsStr o1 = binOpAsStr o2) : o1 = o2 := by
  cases o1 <;> cases o2 <;> simp [binOpAsStr] at h <;> rfl

theorem unaryOpAsStr_inj {o1 o2 : UnaryOp} (h : unaryOpAsStr o1 = unaryOpAsStr o2) : o1 = o2 := by
  cases o1 <;> cases o2 <;> simp [unaryOpAsStr] at h <;> rfl

theorem parBoolOpAsStr_inj {o1 o2 : ParBoolOp} (h : parBoolOpAsStr o1 = parBoolOpAsStr o2) :
    o1 = o2 := by
  cases o1 <;> cases o2 <;> simp [parBoolOpAsStr] at h <;> rfl

theorem rangeKindAsStr_inj {r1 r2 : RangeKind} (h : rangeKindAsStr r1 = rangeKindAsStr r2) :
    r1 = r2 := by
  cases r1 <;> cases r2 <;> simp [rangeKindAsStr] at h <;> rfl

/-- Non-conjunction binary operators NEVER render as `"&&"`. -/
theorem binOpAsStr_ne_and {op : BinOp} (h : op ≠ .and) : binOpAsStr op ≠ "&&" := by
  intro heq
  exact h (binOpAsStr_inj heq)

/-- Helper: join rendered strings with separator `sep`. -/
def joinSep (sep : String) : List String → String
  | []      => ""
  | [x]     => x
  | x :: xs => x ++ sep ++ joinSep sep xs

/-- Faithful annotation expression formatter modeling `expr_txt` in
    `cli_tools_trust_walk.zed`. -/
def exprTxt : Expr → String
  | .lit raw              => raw
  | .boolLit true         => "true"
  | .boolLit false        => "false"
  | .name sym             => sym
  | .atom sym             => "#" ++ sym
  | .thisExpr             => "this"
  | .unary op operand     =>
      let opStr := unaryOpAsStr op
      let inner := exprTxt operand
      match operand with
      | .binary _ _ _ => opStr ++ "(" ++ inner ++ ")"
      | _             => opStr ++ inner
  | .binary op lhs rhs    =>
      exprTxt lhs ++ " " ++ binOpAsStr op ++ " " ++ exprTxt rhs
  | .parBool op ops       =>
      joinSep (" " ++ parBoolOpAsStr op ++ " ") (ops.map exprTxt)
  | .range kind lo none   =>
      exprTxt lo ++ rangeKindAsStr kind
  | .range kind lo (some hi) =>
      exprTxt lo ++ rangeKindAsStr kind ++ exprTxt hi
  | .field recv fld       => exprTxt recv ++ "." ++ fld
  | .safeField recv fld   => exprTxt recv ++ "?." ++ fld
  | .index recv ix        => exprTxt recv ++ "[" ++ exprTxt ix ++ "]"
  | .call callee args     => exprTxt callee ++ "(" ++ joinSep ", " (args.map exprTxt) ++ ")"
  | .methodCall r m args  => exprTxt r ++ "." ++ m ++ "(" ++ joinSep ", " (args.map exprTxt) ++ ")"
  | .tuple xs             => "(" ++ joinSep ", " (xs.map exprTxt) ++ ")"
  | .array xs             => "[" ++ joinSep ", " (xs.map exprTxt) ++ "]"
  | .annotated _ inner    => exprTxt inner
  | _                     => "_"

/-- Binary expression rendering preserves exact operator spelling verbatim. -/
theorem exprTxt_binary_exact (op : BinOp) (lhs rhs : Expr) :
    exprTxt (.binary op lhs rhs) =
      exprTxt lhs ++ " " ++ binOpAsStr op ++ " " ++ exprTxt rhs := by
  simp [exprTxt]

/-- Unary-over-binary rendering wraps the binary operand in parentheses to
    preserve operator precedence. -/
theorem exprTxt_unary_binary_parens (uop : UnaryOp) (bop : BinOp) (lhs rhs : Expr) :
    exprTxt (.unary uop (.binary bop lhs rhs)) =
      unaryOpAsStr uop ++ "(" ++ exprTxt lhs ++ " " ++ binOpAsStr bop ++ " " ++ exprTxt rhs ++ ")" := by
  simp [exprTxt, String.append_assoc]

/-- Canonical `PreSpecZir` proposition AST matching `trust_closure.PreSpecProp`. -/
inductive PreSpecProp where
  | propTrue
  | propEq      (lhs rhs : String)
  | propLe      (lhs rhs : String)
  | propAnd     (lhs rhs : String)
  | propImplies (lhs rhs : String)
  | propCall    (name arg : String)
  deriving DecidableEq, Repr

/-- Deterministic renderer matching `render_pre_spec_prop`. -/
def renderPreSpecProp : PreSpecProp → String
  | .propTrue          => "true"
  | .propEq l r        => "(" ++ l ++ " == " ++ r ++ ")"
  | .propLe l r        => "(" ++ l ++ " <= " ++ r ++ ")"
  | .propAnd l r       => "(" ++ l ++ " && " ++ r ++ ")"
  | .propImplies l r   => "(" ++ l ++ " ==> " ++ r ++ ")"
  | .propCall nm arg   => nm ++ "(" ++ arg ++ ")"

/-- Structured conversion of an annotation argument expression into
    `PreSpecProp`, matching `arg_prop` in `cli_tools_trust_walk.zed`. -/
def argProp (e : Expr) : PreSpecProp :=
  match e with
  | .binary .eq  l r => .propEq  (exprTxt l) (exprTxt r)
  | .binary .le  l r => .propLe  (exprTxt l) (exprTxt r)
  | .binary .and l r => .propAnd (exprTxt l) (exprTxt r)
  | .binary _    _ _ => .propCall "expr" (exprTxt e)
  | _                => .propCall "spec" (exprTxt e)

/-- Lossless conjunction of specification clauses matching `combine_spec_prop`
    in `cli_tools_trust_walk.zed` (never drops earlier clauses!). -/
def combineSpecProp (prev next : PreSpecProp) : PreSpecProp :=
  match prev with
  | .propTrue => next
  | _ =>
      match next with
      | .propTrue => prev
      | _         => .propAnd (renderPreSpecProp prev) (renderPreSpecProp next)

theorem combineSpecProp_true_left (p : PreSpecProp) :
    combineSpecProp .propTrue p = p := rfl

theorem combineSpecProp_true_right (p : PreSpecProp) :
    combineSpecProp p .propTrue = p := by
  cases p <;> rfl

/-- Predicate: string `needle` is a contiguous substring of `haystack`
    (list-level formulation over `String.toList`, completely constructive). -/
def SubstringOf (needle haystack : String) : Prop :=
  ∃ pre post : List Char, haystack.toList = pre ++ needle.toList ++ post

theorem substringOf_refl (s : String) : SubstringOf s s :=
  ⟨[], [], by simp⟩

theorem substringOf_trans {a b c : String}
    (h1 : SubstringOf a b) (h2 : SubstringOf b c) : SubstringOf a c := by
  rcases h1 with ⟨p1, q1, h1⟩
  rcases h2 with ⟨p2, q2, h2⟩
  refine ⟨p2 ++ p1, q1 ++ q2, ?_⟩
  rw [h2, h1]
  simp [List.append_assoc]

theorem substringOf_append_left (a b : String) : SubstringOf a (a ++ b) :=
  ⟨[], b.toList, by simp [String.toList_append]⟩

theorem substringOf_append_right (a b : String) : SubstringOf b (a ++ b) :=
  ⟨a.toList, [], by simp [String.toList_append]⟩

/-- Every non-`propTrue` clause combined by `combineSpecProp` is preserved as a
    contiguous substring of the rendered result (ZERO silent clause loss!). -/
theorem combineSpecProp_preserves_both {prev next : PreSpecProp}
    (hp : prev ≠ .propTrue) (hn : next ≠ .propTrue) :
    SubstringOf (renderPreSpecProp prev) (renderPreSpecProp (combineSpecProp prev next)) ∧
    SubstringOf (renderPreSpecProp next) (renderPreSpecProp (combineSpecProp prev next)) := by
  have hComb : combineSpecProp prev next =
      .propAnd (renderPreSpecProp prev) (renderPreSpecProp next) := by
    cases prev with
    | propTrue => exact False.elim (hp rfl)
    | _ =>
      cases next with
      | propTrue => exact False.elim (hn rfl)
      | _ => rfl
  rw [hComb]
  constructor
  · refine ⟨"(".toList, (" && " ++ renderPreSpecProp next ++ ")").toList, ?_⟩
    change ("(" ++ renderPreSpecProp prev ++ " && " ++ renderPreSpecProp next ++ ")").toList = _
    simp [String.toList_append, List.append_assoc]
  · refine ⟨("(" ++ renderPreSpecProp prev ++ " && ").toList, ")".toList, ?_⟩
    change ("(" ++ renderPreSpecProp prev ++ " && " ++ renderPreSpecProp next ++ ")").toList = _
    simp [String.toList_append, List.append_assoc]

/-- Fold `combineSpecProp` over a list of contract clauses (modeling multiple
    `@require`, `@ensure`, `@invariant`, and `@spec` annotations on one decl). -/
def foldContractClauses (init : PreSpecProp) : List PreSpecProp → PreSpecProp
  | []      => init
  | c :: cs => foldContractClauses (combineSpecProp init c) cs

/-- Helper: `combineSpecProp` preserves non-`propTrue` status. -/
theorem combineSpecProp_ne_true_of_left {p q : PreSpecProp} (hp : p ≠ .propTrue) :
    combineSpecProp p q ≠ .propTrue := by
  cases p with
  | propTrue => exact False.elim (hp rfl)
  | _ =>
    cases q <;> intro h <;> cases h

theorem combineSpecProp_ne_true_of_right {p q : PreSpecProp} (hq : q ≠ .propTrue) :
    combineSpecProp p q ≠ .propTrue := by
  cases p with
  | propTrue => exact hq
  | _ =>
    cases q with
    | propTrue => exact False.elim (hq rfl)
    | _ => intro h; cases h

theorem foldContractClauses_preserves_init {init : PreSpecProp} (hInit : init ≠ .propTrue)
    (cs : List PreSpecProp) :
    SubstringOf (renderPreSpecProp init) (renderPreSpecProp (foldContractClauses init cs)) := by
  induction cs generalizing init with
  | nil => exact substringOf_refl _
  | cons c cs ih =>
    simp only [foldContractClauses]
    by_cases hc : c = .propTrue
    · subst hc
      rw [combineSpecProp_true_right]
      exact ih hInit
    · have hSub1 := (combineSpecProp_preserves_both hInit hc).1
      have hCombNe := combineSpecProp_ne_true_of_left (q := c) hInit
      exact substringOf_trans hSub1 (ih hCombNe)

/-- Multi-Clause Contract Retention Theorem:
    Every non-`propTrue` clause `c ∈ clauses` appears verbatim as a substring of
    `renderPreSpecProp (foldContractClauses .propTrue clauses)` — ZERO clauses
    are ever overwritten or dropped! -/
theorem foldContractClauses_retains_all (clauses : List PreSpecProp)
    {c : PreSpecProp} (hcMem : c ∈ clauses) (hcNe : c ≠ .propTrue) :
    SubstringOf (renderPreSpecProp c)
      (renderPreSpecProp (foldContractClauses .propTrue clauses)) := by
  suffices hGen : ∀ init : PreSpecProp,
      SubstringOf (renderPreSpecProp c)
        (renderPreSpecProp (foldContractClauses init clauses)) by
    exact hGen .propTrue
  induction clauses with
  | nil => cases hcMem
  | cons hd tl ih =>
    intro init
    simp only [foldContractClauses]
    cases hcMem with
    | head _ =>
      by_cases hInit : init = .propTrue
      · subst hInit
        rw [combineSpecProp_true_left]
        exact foldContractClauses_preserves_init hcNe tl
      · have hSub := (combineSpecProp_preserves_both hInit hcNe).2
        have hCombNe := combineSpecProp_ne_true_of_right (p := init) hcNe
        exact substringOf_trans hSub (foldContractClauses_preserves_init hCombNe tl)
    | tail _ htl =>
      exact ih htl (combineSpecProp init hd)

/-! ============================================================================
    SECTION 5: IMPORT-SCOPED CALLEE RESOLUTION, HONEST `unknown(...)`,
               FAIL-CLOSED SYMBOL RESOLUTION, AND FAIL-CLOSED MANIFEST READS
    ============================================================================ -/

/-- Pure core Zed builtins that never represent external user-module deps,
    matching `PURE_BUILTINS_PIPE` in `cli_tools_trust_ast.zed`. -/
def pureBuiltins : List String :=
  [ "min", "max", "abs", "len", "assert", "assert_eq"
  , "bitAnd", "bitOr", "bitXor", "shl", "shr"
  , "Map", "Set", "Bytes", "from_codepoint", "str_from_bytes"
  , "int", "f64", "f32", "i64", "i32", "u8", "u32", "u64", "bool", "str"
  ]

def isKnownPureBuiltin (name : String) : Bool :=
  name ∈ pureBuiltins

/-- Raw callee tag extracted from a function body. -/
inductive RawCalleeTag where
  | ufcs   (methodName : String)
  | fnRef  (target : String)          -- bare or qualified `mod::fn`
  | qual   (modName fnName : String)  -- explicitly imported / qualified `mod::fn`
  | bare   (fnName : String)          -- unqualified direct call
  deriving DecidableEq, Repr

/-- Callee resolution context for one function in module `modName`. -/
structure CalleeResolveCtx where
  modName      : String
  knownSyms    : List String  -- all qualified symbols `mod::fn` in workspace
  knownStructs : List String  -- all qualified struct constructors `mod::S`
  localDefs    : List String  -- params, local lets, pattern binders, nested fns
  deriving DecidableEq, Repr

/-- Exact model of `resolve_one_callee` in `cli_tools_trust_ast.zed`.
    Returns `none` when skipped (pure builtin, local def, struct ctor, or
    non-function ref), or `some resolved` (`mod::fn` or `"unknown(<name>)"`). -/
def resolveOneCallee (ctx : CalleeResolveCtx) (tag : RawCalleeTag) : Option String :=
  match tag with
  | .ufcs m =>
      let cand := ctx.modName ++ "::" ++ m
      if cand ∈ ctx.knownSyms then some cand else none
  | .fnRef target =>
      if ("::".toList.isPrefixOf target.toList) || (target ∈ ctx.knownSyms) then
        if target ∈ ctx.knownSyms && !(target ∈ ctx.knownStructs) then some target else none
      else
        let cand := ctx.modName ++ "::" ++ target
        if !(target ∈ ctx.localDefs) && cand ∈ ctx.knownSyms then some cand else none
  | .qual m f =>
      let q := m ++ "::" ++ f
      if q ∈ ctx.knownStructs then none else some q
  | .bare f =>
      let localQual := ctx.modName ++ "::" ++ f
      if localQual ∈ ctx.knownSyms then
        some localQual
      else if f ∈ ctx.localDefs || isKnownPureBuiltin f then
        none
      else
        some ("unknown(" ++ f ++ ")")

/-- No Unimported Cross-Module Leakage Theorem:
    Adding any unimported module's symbol `otherMod ++ "::" ++ g` (with
    `otherMod ++ "::" ++ g ≠ ctx.modName ++ "::" ++ f`) to `ctx.knownSyms`
    NEVER changes the resolution of a bare call `f` in `ctx.modName`. -/
theorem resolveOneCallee_no_unimported_leak (ctx : CalleeResolveCtx) (f otherSym : String)
    (hNe : otherSym ≠ ctx.modName ++ "::" ++ f) :
    resolveOneCallee { ctx with knownSyms := otherSym :: ctx.knownSyms } (.bare f) =
      resolveOneCallee ctx (.bare f) := by
  unfold resolveOneCallee
  have hMem : (ctx.modName ++ "::" ++ f ∈ otherSym :: ctx.knownSyms) ↔
      (ctx.modName ++ "::" ++ f ∈ ctx.knownSyms) := by
    simp [List.mem_cons, Ne.symm hNe]
  by_cases h : ctx.modName ++ "::" ++ f ∈ ctx.knownSyms
  · have h' : ctx.modName ++ "::" ++ f ∈ otherSym :: ctx.knownSyms := hMem.2 h
    simp [h, h']
  · have h' : ctx.modName ++ "::" ++ f ∉ otherSym :: ctx.knownSyms := fun x => h (hMem.1 x)
    simp [h, h']

/-- Honest Unresolved Callee Reporting Theorem:
    If a bare call `f` is NOT defined in `ctx.modName`, NOT a local definition
    (param/let/pattern-binder), and NOT a known pure builtin, then
    `resolveOneCallee` ALWAYS reports `some ("unknown(" ++ f ++ ")")` —
    never silently dropping it and never silently binding it to an unimported module! -/
theorem resolveOneCallee_honest_unknown (ctx : CalleeResolveCtx) (f : String)
    (hNotSelf : (ctx.modName ++ "::" ++ f) ∉ ctx.knownSyms)
    (hNotLocal : f ∉ ctx.localDefs)
    (hNotBuiltin : isKnownPureBuiltin f = false) :
    resolveOneCallee ctx (.bare f) = some ("unknown(" ++ f ++ ")") := by
  unfold resolveOneCallee
  simp [hNotSelf, hNotLocal, hNotBuiltin]

/-- Pure Builtin Disambiguation Theorem:
    Calling a pure builtin like `min` when `ctx.modName::min` does not exist
    resolves to `none` (skipped) even if another unimported module defines `other::min`. -/
theorem resolveOneCallee_pure_builtin_safe (ctx : CalleeResolveCtx) (f : String)
    (hNotSelf : (ctx.modName ++ "::" ++ f) ∉ ctx.knownSyms)
    (hBuiltin : isKnownPureBuiltin f = true) :
    resolveOneCallee ctx (.bare f) = none := by
  unfold resolveOneCallee
  simp [hNotSelf, hBuiltin]

/-- Same-Module Shadowing Theorem:
    If `ctx.modName::f` IS defined in the current module, a bare call to `f`
    resolves to `some (ctx.modName ++ "::" ++ f)` (even if `f` has the same name
    as a pure builtin). -/
theorem resolveOneCallee_same_module_shadows (ctx : CalleeResolveCtx) (f : String)
    (hSelf : (ctx.modName ++ "::" ++ f) ∈ ctx.knownSyms) :
    resolveOneCallee ctx (.bare f) = some (ctx.modName ++ "::" ++ f) := by
  unfold resolveOneCallee
  simp [hSelf]

/-- Pattern-Bound Local Function Isolation Theorem:
    If `f` is bound locally (e.g., via `match opt { #some(f) -> f(1) }`) and not
    a top-level function in `ctx.modName`, calling `f` resolves to `none`
    (never emitting a spurious `unknown(f)`). -/
theorem resolveOneCallee_local_def_isolated (ctx : CalleeResolveCtx) (f : String)
    (hNotSelf : (ctx.modName ++ "::" ++ f) ∉ ctx.knownSyms)
    (hLocal : f ∈ ctx.localDefs) :
    resolveOneCallee ctx (.bare f) = none := by
  unfold resolveOneCallee
  simp [hNotSelf, hLocal]

/-- Result of reading an optional file (`read_optional_file_ops` in
    `cli_tools_trust_ast.zed`). -/
inductive OptFileResult where
  | okSome (content : String)
  | okNone
  | err    (msg : String)
  deriving DecidableEq, Repr

/-- Exact model of `read_optional_file_ops`:
    separates genuine absence (`okNone` ONLY when `read` fails with an ENOENT
    message AND `existsFn path = false`) from permission/IO errors (`err`). -/
def readOptionalFileOps
    (existsFn : String → Bool)
    (readFn : String → Except String String)
    (isEnoent : String → Bool)
    (path : String) : OptFileResult :=
  match readFn path with
  | .ok txt => .okSome txt
  | .error e =>
      if !(existsFn path) && isEnoent e then .okNone else .err e

/-- Fail-Closed Manifest Read Error Theorem (Part 1 — Existing Unreadable File):
    If `path` exists (`existsFn path = true`) and `readFn path = .error e`,
    `readOptionalFileOps` ALWAYS returns `.err e` (NEVER `.okNone`). -/
theorem readOptionalFileOps_existing_err_fail_closed
    (existsFn : String → Bool) (readFn : String → Except String String)
    (isEnoent : String → Bool) (path e : String)
    (hEx : existsFn path = true) (hRd : readFn path = .error e) :
    readOptionalFileOps existsFn readFn isEnoent path = .err e := by
  simp [readOptionalFileOps, hRd, hEx]

/-- Fail-Closed Manifest Read Error Theorem (Part 2 — Non-ENOENT Error):
    If `readFn path = .error e` with `isEnoent e = false` (e.g., `EACCES` on an
    unreadable parent directory even when `existsFn path = false`),
    `readOptionalFileOps` ALWAYS returns `.err e`. -/
theorem readOptionalFileOps_non_enoent_fail_closed
    (existsFn : String → Bool) (readFn : String → Except String String)
    (isEnoent : String → Bool) (path e : String)
    (hNotEnoent : isEnoent e = false) (hRd : readFn path = .error e) :
    readOptionalFileOps existsFn readFn isEnoent path = .err e := by
  simp [readOptionalFileOps, hRd, hNotEnoent]

/-- Exact Absence Characterization:
    `readOptionalFileOps` returns `.okNone` IF AND ONLY IF `readFn` failed with
    an ENOENT error AND `existsFn path = false`. -/
theorem readOptionalFileOps_okNone_iff
    (existsFn : String → Bool) (readFn : String → Except String String)
    (isEnoent : String → Bool) (path : String) :
    readOptionalFileOps existsFn readFn isEnoent path = .okNone ↔
      ∃ e, readFn path = .error e ∧ existsFn path = false ∧ isEnoent e = true := by
  unfold readOptionalFileOps
  cases hRd : readFn path with
  | ok txt => simp
  | error e =>
    cases hEx : existsFn path <;> cases hEn : isEnoent e <;> simp

/-- Outcome of fail-closed root symbol resolution (`resolve_audit_symbol` in
    `trust_closure.zed`). -/
inductive ResolveSymResult where
  | ok           (qual : String)
  | errEmpty
  | errDuplicate (sym : String)
  | errAmbiguous (query : String)
  | errMissing   (query : String)
  deriving DecidableEq, Repr

/-- Exact model of `resolve_audit_symbol` over a list of qualified symbol names
    `(modName, bareName)`. -/
def resolveAuditSymbol (syms : List (String × String)) (query : String) : ResolveSymResult :=
  if query == "" then .errEmpty
  else
    let fullNames := syms.map (fun p => p.1 ++ "::" ++ p.2)
    if !fullNames.Nodup then .errDuplicate query
    else
      let exactMatches := fullNames.filter (fun s => s == query)
      let bareMatches  := syms.filter (fun p => p.2 == query) |>.map (fun p => p.1 ++ "::" ++ p.2)
      if exactMatches.length == 1 then .ok query
      else if bareMatches.length > 1 then .errAmbiguous query
      else match bareMatches with
        | [q] => .ok q
        | _   => .errMissing query

theorem resolveAuditSymbol_empty_err (syms : List (String × String)) :
    resolveAuditSymbol syms "" = .errEmpty := rfl

theorem resolveAuditSymbol_ambiguous_err (syms : List (String × String)) (q : String)
    (hNonEmpty : q ≠ "")
    (hNodup : (syms.map (fun p => p.1 ++ "::" ++ p.2)).Nodup)
    (hNoExact : ((syms.map (fun p => p.1 ++ "::" ++ p.2)).filter (fun s => s == q)).length ≠ 1)
    (hMulti : ((syms.filter (fun p => p.2 == q)).map (fun p => p.1 ++ "::" ++ p.2)).length > 1) :
    resolveAuditSymbol syms q = .errAmbiguous q := by
  unfold resolveAuditSymbol
  have hq : (q == "") = false := beq_false_of_ne hNonEmpty
  have hEx : (((syms.map (fun p => p.1 ++ "::" ++ p.2)).filter (fun s => s == q)).length == 1) = false :=
    beq_false_of_ne hNoExact
  have hMulti' : 1 < (syms.filter (fun p => p.2 == q)).length := by simpa using hMulti
  simp [hq, hNodup, hEx, hMulti']

/-! ============================================================================
    SECTION 6: ATOMIC PROOF-CACHE GC SOUNDNESS (`persist_cache_gc_ops`)
    ============================================================================ -/

/-- Formal filesystem state mapping paths to optional byte contents:
    - `none`    = file does not exist (genuinely absent / unlinked)
    - `some bs` = file exists with exact byte payload `bs`. -/
abbrev FsState := String → Option (List Nat)

/-- Check if `sub` occurs as a contiguous sublist of `xs` (used for `".."` check). -/
def containsSublist {α : Type} [DecidableEq α] (sub xs : List α) : Bool :=
  match xs with
  | [] => sub.isEmpty
  | _ :: tl =>
      if sub.isPrefixOf xs then true
      else containsSublist sub tl

/-- Exact model of `is_safe_cache_rel_path` in `cli_tools_trust.zed` &
    `persist_cache_gc_ops` in `cli_tools_trust_ast.zed`:
    non-empty, does not start with `/` (47) or `\` (92), and does not contain `".."`. -/
def isSafeCacheRelPath (rel : String) : Bool :=
  match rel.toList with
  | [] => false
  | c :: _ =>
      c != '/' && c != '\\' && !(containsSublist ['.', '.'] rel.toList)

/-- Path safety helper: safe relative paths are non-empty and never start with
    `/` or `\`, and never contain `".."`. -/
theorem isSafeCacheRelPath_empty : isSafeCacheRelPath "" = false := rfl

theorem isSafeCacheRelPath_dotdot : isSafeCacheRelPath "../escape.zedi" = false := by decide

theorem isSafeCacheRelPath_abs_slash : isSafeCacheRelPath "/etc/passwd" = false := by decide

theorem isSafeCacheRelPath_abs_backslash : isSafeCacheRelPath "\\win\\sys" = false := by decide

theorem isSafeCacheRelPath_valid : isSafeCacheRelPath "a1.zedi" = true := by decide

/-- Atomic filesystem primitives. -/
def fsWrite (fs : FsState) (path : String) (bytes : List Nat) : FsState :=
  fun p => if p = path then some bytes else fs p

def fsRemove (fs : FsState) (path : String) : FsState :=
  fun p => if p = path then none else fs p

def fsRename (fs : FsState) (src dst : String) : FsState :=
  fun p =>
    if p = dst then fs src
    else if p = src then none
    else fs p

theorem fsWrite_self (fs : FsState) (p : String) (bs : List Nat) :
    fsWrite fs p bs p = some bs := by simp [fsWrite]

theorem fsWrite_ne (fs : FsState) {p q : String} (bs : List Nat) (h : q ≠ p) :
    fsWrite fs p bs q = fs q := by simp [fsWrite, h]

theorem fsRemove_self (fs : FsState) (p : String) :
    fsRemove fs p p = none := by simp [fsRemove]

theorem fsRemove_ne (fs : FsState) {p q : String} (h : q ≠ p) :
    fsRemove fs p q = fs q := by simp [fsRemove, h]

theorem fsRename_dst (fs : FsState) (src dst : String) :
    fsRename fs src dst dst = fs src := by simp [fsRename]

theorem fsRename_src (fs : FsState) {src dst : String} (hNe : src ≠ dst) :
    fsRename fs src dst src = none := by simp [fsRename, hNe]

theorem fsRename_other (fs : FsState) {src dst q : String} (h1 : q ≠ dst) (h2 : q ≠ src) :
    fsRename fs src dst q = fs q := by simp [fsRename, h1, h2]

/-- Canonical cache paths used by `persist_cache_gc_ops`. -/
def CACHE_INDEX_PATH : String := ".zed-cache/index.txt"
def CACHE_TMP_PATH   : String := ".zed-cache/index.txt.tmp"

theorem cache_tmp_ne_index : CACHE_TMP_PATH ≠ CACHE_INDEX_PATH := by decide

/-- Failure injection modes modeling real OS / IO failures during GC persistence. -/
inductive GcFailMode where
  | noFail
  | failStageWrite
  | failRename
  | failRemoveAt (idx : Nat)
  deriving DecidableEq, Repr

/-- Audit trace of every filesystem mutation performed by `persistCacheGcOps`. -/
inductive FsOp where
  | write  (path : String)
  | rename (src dst : String)
  | remove (path : String)
  deriving DecidableEq, Repr

/-- Outcome of `persistCacheGcOps`: status, final filesystem state, and exact
    ordered operation trace. -/
structure GcPersistOutcome where
  ok    : Bool
  err   : Option String
  fs    : FsState
  trace : List FsOp

/-- Deduplicated removal loop modeling lines 476–488 of `cli_tools_trust_ast.zed`:
    for each `rel ∈ evicted`, builds `full = ".zed-cache/" ++ rel`; if not yet
    removed and currently present in `fs`, unlinks `full` (real deletion to `none`,
    NEVER 0-byte truncation `some []`). -/
def removeEvictedLoop
    (failAt : Option Nat) (stepIdx : Nat) (evicted : List String)
    (removed : List String) (fs : FsState) (trace : List FsOp) : GcPersistOutcome :=
  match evicted with
  | [] => ⟨true, none, fs, trace⟩
  | rel :: rest =>
      let fullPath := ".zed-cache/" ++ rel
      if fullPath ∈ removed || (fs fullPath).isNone then
        removeEvictedLoop failAt (stepIdx + 1) rest removed fs trace
      else
        match failAt with
        | some k =>
            if k == stepIdx then
              ⟨false, some ("evict remove failed: " ++ fullPath), fs, trace⟩
            else
              removeEvictedLoop failAt (stepIdx + 1) rest (fullPath :: removed)
                (fsRemove fs fullPath) (trace ++ [.remove fullPath])
        | none =>
            removeEvictedLoop failAt (stepIdx + 1) rest (fullPath :: removed)
              (fsRemove fs fullPath) (trace ++ [.remove fullPath])

/-- Exact model of `persist_cache_gc_ops` in `cli_tools_trust_ast.zed`:
    1. Fail-closed path validation across ALL `evicted` paths BEFORE touching disk.
    2. Fail-closed LRU index serialize → parse roundtrip check BEFORE touching disk.
    3. Stage serialized index to `.zed-cache/index.txt.tmp` (NEVER writing directly
       to `.zed-cache/index.txt`).
    4. Atomically rename `.zed-cache/index.txt.tmp` → `.zed-cache/index.txt`
       (on rename failure, remove `.tmp` and fail closed WITHOUT deleting any
       evicted artifacts!).
    5. Deduplicated real deletion of every existing evicted artifact. -/
def persistCacheGcOps
    (fs : FsState)
    (serialized : List Nat)
    (roundtripOk : Bool)
    (evicted : List String)
    (failMode : GcFailMode) : GcPersistOutcome :=
  if !(evicted.all isSafeCacheRelPath) then
    ⟨false, some "unsafe cache path", fs, []⟩
  else if !roundtripOk then
    ⟨false, some "cache index roundtrip failed", fs, []⟩
  else
    match failMode with
    | .failStageWrite =>
        ⟨false, some "cache stage write failed", fs, []⟩
    | .failRename =>
        let fs1 := fsWrite fs CACHE_TMP_PATH serialized
        let fs2 := fsRemove fs1 CACHE_TMP_PATH
        ⟨false, some "cache atomic rename failed", fs2,
          [.write CACHE_TMP_PATH, .remove CACHE_TMP_PATH]⟩
    | .noFail =>
        let fs1 := fsWrite fs CACHE_TMP_PATH serialized
        let fs2 := fsRename fs1 CACHE_TMP_PATH CACHE_INDEX_PATH
        removeEvictedLoop none 0 evicted [] fs2
          [.write CACHE_TMP_PATH, .rename CACHE_TMP_PATH CACHE_INDEX_PATH]
    | .failRemoveAt k =>
        let fs1 := fsWrite fs CACHE_TMP_PATH serialized
        let fs2 := fsRename fs1 CACHE_TMP_PATH CACHE_INDEX_PATH
        removeEvictedLoop (some k) 0 evicted [] fs2
          [.write CACHE_TMP_PATH, .rename CACHE_TMP_PATH CACHE_INDEX_PATH]

/-- Helper: `removeEvictedLoop` never touches any path not of the form
    `".zed-cache/" ++ rel` for some `rel ∈ evicted`. -/
theorem removeEvictedLoop_preserves_other
    (failAt : Option Nat) (stepIdx : Nat) (evicted removed : List String)
    (fs : FsState) (trace : List FsOp) (p : String)
    (hNotEv : ∀ rel ∈ evicted, p ≠ ".zed-cache/" ++ rel) :
    (removeEvictedLoop failAt stepIdx evicted removed fs trace).fs p = fs p := by
  induction evicted generalizing stepIdx removed fs trace with
  | nil => rfl
  | cons rel rest ih =>
    simp only [removeEvictedLoop]
    have hNe : p ≠ ".zed-cache/" ++ rel := hNotEv rel List.mem_cons_self
    have hRest : ∀ r ∈ rest, p ≠ ".zed-cache/" ++ r :=
      fun r hr => hNotEv r (List.mem_cons_of_mem _ hr)
    split
    · exact ih (stepIdx + 1) removed fs trace hRest
    · cases failAt with
      | none =>
        dsimp only
        exact (ih (stepIdx + 1) ((".zed-cache/" ++ rel) :: removed)
              (fsRemove fs (".zed-cache/" ++ rel)) (trace ++ [FsOp.remove (".zed-cache/" ++ rel)]) hRest).trans
          (fsRemove_ne fs hNe)
      | some k =>
        dsimp only
        by_cases hk : (k == stepIdx) = true
        · simp [hk]
        · simp only [hk, Bool.false_eq_true, ↓reduceIte]
          exact (ih (stepIdx + 1) ((".zed-cache/" ++ rel) :: removed)
                (fsRemove fs (".zed-cache/" ++ rel)) (trace ++ [FsOp.remove (".zed-cache/" ++ rel)]) hRest).trans
            (fsRemove_ne fs hNe)

/-- Helper: when `failAt = none`, `removeEvictedLoop` succeeds and genuinely
    deletes every path in `evicted` (setting `fs' (".zed-cache/" ++ rel) = none`,
    NEVER `some []` 0-byte truncation!). -/
theorem removeEvictedLoop_noFail_spec
    (stepIdx : Nat) (evicted removed : List String)
    (fs : FsState) (trace : List FsOp)
    (hRemAlreadyNone : ∀ r ∈ removed, fs r = none) :
    let out := removeEvictedLoop none stepIdx evicted removed fs trace
    out.ok = true ∧
    (∀ rel ∈ evicted, out.fs (".zed-cache/" ++ rel) = none) ∧
    (∀ r ∈ removed, out.fs r = none) := by
  induction evicted generalizing stepIdx removed fs trace with
  | nil =>
    exact ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), hRemAlreadyNone⟩
  | cons rel rest ih =>
    simp only [removeEvictedLoop]
    by_cases hSkip : (".zed-cache/" ++ rel) ∈ removed || (fs (".zed-cache/" ++ rel)).isNone
    · simp only [hSkip, ↓reduceIte]
      have hRelNone : fs (".zed-cache/" ++ rel) = none := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hSkip
        rcases hSkip with hIn | hIsNone
        · exact hRemAlreadyNone _ hIn
        · cases hV : fs (".zed-cache/" ++ rel) with
          | none => rfl
          | some _ => rw [hV] at hIsNone; cases hIsNone
      have hNext := ih (stepIdx + 1) removed fs trace hRemAlreadyNone
      refine ⟨hNext.1, ?_, hNext.2.2⟩
      intro r hr
      cases hr with
      | head _ =>
        by_cases hInRest : rel ∈ rest
        · exact hNext.2.1 rel hInRest
        · -- `".zed-cache/" ++ rel` is not in `rest` or might be removed; either way fs already has none
          -- Wait: if it IS in `rest`, `hNext.2.1` handles it; if not, `removeEvictedLoop_preserves_other`!
          have hNotEv : ∀ r' ∈ rest, ".zed-cache/" ++ rel ≠ ".zed-cache/" ++ r' := by
            intro r' hr' hEq
            have hSub : rel = r' := by
              have hL := congrArg String.toList hEq
              simp only [String.toList_append] at hL
              have hL' := List.append_cancel_left hL
              exact String.ext hL'
            exact hInRest (hSub ▸ hr')
          rw [removeEvictedLoop_preserves_other none (stepIdx + 1) rest removed fs trace _ hNotEv]
          exact hRelNone
      | tail _ htl => exact hNext.2.1 r htl
    · simp only [hSkip, Bool.false_eq_true, ↓reduceIte]
      have hRemNext : ∀ r ∈ (".zed-cache/" ++ rel) :: removed,
          fsRemove fs (".zed-cache/" ++ rel) r = none := by
        intro r hr
        cases hr with
        | head _ => exact fsRemove_self fs _
        | tail _ htl =>
          by_cases hEq : r = ".zed-cache/" ++ rel
          · subst hEq; exact fsRemove_self fs _
          · rw [fsRemove_ne fs hEq]; exact hRemAlreadyNone r htl
      have hNext := ih (stepIdx + 1) ((".zed-cache/" ++ rel) :: removed)
        (fsRemove fs (".zed-cache/" ++ rel)) (trace ++ [.remove (".zed-cache/" ++ rel)]) hRemNext
      refine ⟨hNext.1, ?_, fun r hr => hNext.2.2 r (List.mem_cons_of_mem _ hr)⟩
      intro r hr
      cases hr with
      | head _ => exact hNext.2.2 _ List.mem_cons_self
      | tail _ htl => exact hNext.2.1 r htl

/-- Helper: `removeEvictedLoop` NEVER emits any `.write` operation. -/
theorem removeEvictedLoop_no_writes
    (failAt : Option Nat) (stepIdx : Nat) (evicted removed : List String)
    (fs : FsState) (trace : List FsOp) (p : String)
    (hTrace : .write p ∉ trace) :
    .write p ∉ (removeEvictedLoop failAt stepIdx evicted removed fs trace).trace := by
  induction evicted generalizing stepIdx removed fs trace with
  | nil => exact hTrace
  | cons rel rest ih =>
    simp only [removeEvictedLoop]
    split
    · exact ih (stepIdx + 1) removed fs trace hTrace
    · cases failAt with
      | none =>
        apply ih
        simp [hTrace]
      | some k =>
        by_cases hk : (k == stepIdx) = true
        · simp [hk, hTrace]
        · simp only [hk, Bool.false_eq_true, ↓reduceIte]
          apply ih
          simp [hTrace]

/-- Theorem 6.1 (Fail-Closed Unsafe Path Zero-Mutation):
    If ANY evicted relative path fails `isSafeCacheRelPath`, `persistCacheGcOps`
    fails closed with ZERO filesystem mutations (`out.fs = fs`, `out.trace = []`). -/
theorem persistCacheGc_unsafe_path_untouched
    (fs : FsState) (ser : List Nat) (rtOk : Bool) (evicted : List String) (fm : GcFailMode)
    (hUnsafe : evicted.all isSafeCacheRelPath = false) :
    let out := persistCacheGcOps fs ser rtOk evicted fm
    out.ok = false ∧ out.fs = fs ∧ out.trace = [] := by
  simp [persistCacheGcOps, hUnsafe]

/-- Theorem 6.2 (Fail-Closed LRU Roundtrip Failure Zero-Mutation):
    If LRU index roundtrip verification fails, `persistCacheGcOps` fails closed
    with ZERO filesystem mutations (`out.fs = fs`, `out.trace = []`). -/
theorem persistCacheGc_roundtrip_fail_untouched
    (fs : FsState) (ser : List Nat) (evicted : List String) (fm : GcFailMode)
    (hSafe : evicted.all isSafeCacheRelPath = true) :
    let out := persistCacheGcOps fs ser false evicted fm
    out.ok = false ∧ out.fs = fs ∧ out.trace = [] := by
  simp [persistCacheGcOps, hSafe]

/-- Theorem 6.3 (Zero Direct Overwrite of `index.txt`):
    Across ALL failure modes, `persistCacheGcOps` NEVER performs `.write ".zed-cache/index.txt"`.
    It ONLY ever stages to `.zed-cache/index.txt.tmp` and atomically renames! -/
theorem persistCacheGc_never_direct_writes_index
    (fs : FsState) (ser : List Nat) (rtOk : Bool) (evicted : List String) (fm : GcFailMode) :
    .write CACHE_INDEX_PATH ∉ (persistCacheGcOps fs ser rtOk evicted fm).trace := by
  unfold persistCacheGcOps
  by_cases hSafe : evicted.all isSafeCacheRelPath = true
  · simp only [hSafe, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases rtOk with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases fm with
      | failStageWrite => simp
      | failRename => simp [cache_tmp_ne_index.symm]
      | noFail =>
        exact removeEvictedLoop_no_writes none 0 evicted [] _ _ CACHE_INDEX_PATH
          (by simp [cache_tmp_ne_index.symm])
      | failRemoveAt k =>
        exact removeEvictedLoop_no_writes (some k) 0 evicted [] _ _ CACHE_INDEX_PATH
          (by simp [cache_tmp_ne_index.symm])
  · simp [hSafe]

/-- Theorem 6.4 (Stage-Write Failure Atomicity):
    If staging `.zed-cache/index.txt.tmp` fails, `persistCacheGcOps` fails closed
    with `index.txt` and every artifact completely untouched. -/
theorem persistCacheGc_stage_fail_atomic
    (fs : FsState) (ser : List Nat) (evicted : List String)
    (hSafe : evicted.all isSafeCacheRelPath = true) :
    let out := persistCacheGcOps fs ser true evicted .failStageWrite
    out.ok = false ∧ out.fs = fs ∧ out.trace = [] := by
  simp [persistCacheGcOps, hSafe]

/-- Theorem 6.5 (Rename Failure Atomicity + Leftover `.tmp` Cleanup):
    If atomic rename fails, `persistCacheGcOps` cleans up `.zed-cache/index.txt.tmp`,
    leaves `.zed-cache/index.txt` and every evicted artifact completely untouched,
    and returns `ok = false`. -/
theorem persistCacheGc_rename_fail_cleans_tmp
    (fs : FsState) (ser : List Nat) (evicted : List String)
    (hSafe : evicted.all isSafeCacheRelPath = true) :
    let out := persistCacheGcOps fs ser true evicted .failRename
    out.ok = false ∧
    out.fs CACHE_TMP_PATH = none ∧
    out.fs CACHE_INDEX_PATH = fs CACHE_INDEX_PATH ∧
    (∀ p, p ≠ CACHE_TMP_PATH → out.fs p = fs p) := by
  simp only [persistCacheGcOps, hSafe, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, fsRemove_self _ _, ?_, ?_⟩
  · rw [fsRemove_ne _ cache_tmp_ne_index.symm, fsWrite_ne _ _ cache_tmp_ne_index.symm]
  · intro p hp
    rw [fsRemove_ne _ hp, fsWrite_ne _ _ hp]

/-- Theorem 6.6 (Success Postcondition — Atomic Index Commit + Real Deletion + Preservation):
    When all evicted paths are safe (and distinct from `index.txt` / `index.txt.tmp`),
    roundtrip succeeds, and `failMode = .noFail`:
    1. `out.ok = true`
    2. `out.fs ".zed-cache/index.txt" = some ser` (atomically committed!)
    3. `out.fs ".zed-cache/index.txt.tmp" = none` (no leftover staging file!)
    4. Every `rel ∈ evicted` is truly deleted (`out.fs (".zed-cache/" ++ rel) = none`,
       NEVER `some []` 0-byte truncation!)
    5. Every unrelated file `p` is completely preserved (`out.fs p = fs p`). -/
theorem persistCacheGc_success_spec
    (fs : FsState) (ser : List Nat) (evicted : List String)
    (hSafe : evicted.all isSafeCacheRelPath = true)
    (hNoIdxEv : ∀ rel ∈ evicted, CACHE_INDEX_PATH ≠ ".zed-cache/" ++ rel)
    (hNoTmpEv : ∀ rel ∈ evicted, CACHE_TMP_PATH ≠ ".zed-cache/" ++ rel) :
    let out := persistCacheGcOps fs ser true evicted .noFail
    out.ok = true ∧
    out.fs CACHE_INDEX_PATH = some ser ∧
    out.fs CACHE_TMP_PATH = none ∧
    (∀ rel ∈ evicted, out.fs (".zed-cache/" ++ rel) = none) ∧
    (∀ p, p ≠ CACHE_INDEX_PATH → p ≠ CACHE_TMP_PATH →
      (∀ rel ∈ evicted, p ≠ ".zed-cache/" ++ rel) → out.fs p = fs p) := by
  simp only [persistCacheGcOps, hSafe, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  let fs1 := fsWrite fs CACHE_TMP_PATH ser
  let fs2 := fsRename fs1 CACHE_TMP_PATH CACHE_INDEX_PATH
  have hLoop := removeEvictedLoop_noFail_spec 0 evicted [] fs2
    [.write CACHE_TMP_PATH, .rename CACHE_TMP_PATH CACHE_INDEX_PATH]
    (fun _ h => by cases h)
  refine ⟨hLoop.1, ?_, ?_, hLoop.2.1, ?_⟩
  · rw [removeEvictedLoop_preserves_other none 0 evicted [] fs2 _ CACHE_INDEX_PATH hNoIdxEv]
    dsimp only [fs2, fs1]
    rw [fsRename_dst, fsWrite_self]
  · rw [removeEvictedLoop_preserves_other none 0 evicted [] fs2 _ CACHE_TMP_PATH hNoTmpEv]
    exact fsRename_src fs1 cache_tmp_ne_index
  · intro p hpIdx hpTmp hpEv
    rw [removeEvictedLoop_preserves_other none 0 evicted [] fs2 _ p hpEv]
    dsimp only [fs2]
    rw [fsRename_other fs1 hpIdx hpTmp]
    dsimp only [fs1]
    exact fsWrite_ne fs ser hpTmp

/-- Theorem 6.7 (Partial Eviction-Removal Consistency — Zero Dangling Index):
    Even if removing the `k`-th evicted artifact fails (`failRemoveAt k`),
    `.zed-cache/index.txt` ALREADY holds the new serialized index `some ser`
    (so the live index NEVER references already-deleted artifacts!). -/
theorem persistCacheGc_remove_fail_index_already_committed
    (fs : FsState) (ser : List Nat) (evicted : List String) (k : Nat)
    (hSafe : evicted.all isSafeCacheRelPath = true)
    (hNoIdxEv : ∀ rel ∈ evicted, CACHE_INDEX_PATH ≠ ".zed-cache/" ++ rel) :
    (persistCacheGcOps fs ser true evicted (.failRemoveAt k)).fs CACHE_INDEX_PATH = some ser := by
  simp only [persistCacheGcOps, hSafe, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  let fs1 := fsWrite fs CACHE_TMP_PATH ser
  let fs2 := fsRename fs1 CACHE_TMP_PATH CACHE_INDEX_PATH
  rw [removeEvictedLoop_preserves_other (some k) 0 evicted [] fs2 _ CACHE_INDEX_PATH hNoIdxEv]
  dsimp only [fs2, fs1]
  rw [fsRename_dst, fsWrite_self]

/-! ============================================================================
    SECTION 7: END-TO-END MASTER THEOREM & CONCRETE E21 RTG WITNESSES
    ============================================================================ -/

/-- Master Composition Theorem (`CLAUDE_AUDIT E21` End-to-End Soundness):
    Combines all 6 verified pillars:
    (1) Exhaustive `collectBodyEv` biconditional soundness & completeness,
    (2) Three-color DFS biconditional cycle classification (`cycles > 0 ↔ HasCycleFrom`),
    (3) Fresh AST audit honest `dirty_cone_bypassed = 0 ≠ visited.length`,
    (4) Faithful `expr_txt` operator injectivity & lossless multi-clause retention,
    (5) Honest `unknown(...)` reporting & fail-closed manifest reads, and
    (6) Atomic proof-cache GC persistence (no direct index write, crash-safe rename). -/
theorem stage1_e21_proof_audit_master_soundness
    (body : Expr) (pds : List Expr) (t : String)
    (G : TrustGraph) (root : SymId) (rootNode : TrustNode)
    (hRoot : lookupNode G root = some rootNode)
    (hNoneCached : ∀ n ∈ G.nodes, n.dirtyConeCached = false)
    (fuel : Nat) (st' : DfsState)
    (hRun : dfsRun G fuel (dfsInit rootNode) = .done st')
    (clauses : List PreSpecProp) (c : PreSpecProp) (hcMem : c ∈ clauses) (hcNe : c ≠ .propTrue)
    (fs : FsState) (ser : List Nat) (evicted : List String)
    (hSafe : evicted.all isSafeCacheRelPath = true)
    (hNoIdxEv : ∀ rel ∈ evicted, CACHE_INDEX_PATH ≠ ".zed-cache/" ++ rel)
    (hNoTmpEv : ∀ rel ∈ evicted, CACHE_TMP_PATH ≠ ".zed-cache/" ++ rel) :
    -- (1) Exhaustive body evidence biconditional
    (t ∈ (collectBodyEv body pds).callees ↔
      ExprContainsCall body t ∨ ∃ d ∈ pds, ExprContainsCall d t) ∧
    -- (2) Biconditional DAG diamond vs true cycle classification
    (st'.cycles > 0 ↔ HasCycleFrom G root) ∧
    -- (3) Honest dirty_cone_bypassed accounting (bypassed = 0 ≠ visited.length)
    (st'.bypassed = 0 ∧ st'.bypassed ≠ st'.visited.length) ∧
    -- (4) Multi-clause contract retention
    SubstringOf (renderPreSpecProp c)
      (renderPreSpecProp (foldContractClauses .propTrue clauses)) ∧
    -- (5) Atomic proof-cache GC: zero direct index write + exact success postcondition
    (.write CACHE_INDEX_PATH ∉ (persistCacheGcOps fs ser true evicted .noFail).trace ∧
     (persistCacheGcOps fs ser true evicted .noFail).fs CACHE_INDEX_PATH = some ser ∧
     (persistCacheGcOps fs ser true evicted .noFail).fs CACHE_TMP_PATH = none ∧
     ∀ rel ∈ evicted, (persistCacheGcOps fs ser true evicted .noFail).fs (".zed-cache/" ++ rel) = none) := by
  have hGc := persistCacheGc_success_spec fs ser evicted hSafe hNoIdxEv hNoTmpEv
  exact
    ⟨ collectBodyEv_callees_iff body pds t
    , dfs_cycles_iff_hasCycle hRoot fuel hRun
    , dfs_fresh_ast_bypassed_zero hRoot hNoneCached fuel hRun
    , foldContractClauses_retains_all clauses hcMem hcNe
    , ⟨ persistCacheGc_never_direct_writes_index fs ser true evicted .noFail
      , hGc.2.1
      , hGc.2.2.1
      , hGc.2.2.2.1
      ⟩
    ⟩

/-! --- Concrete E21 RTG Witnesses (matching `audit_claude_e21_proof_audit_rtg_tests.zed`) --- -/

/-- Witness 1: Pure DAG Diamond (`0 → 1 → 3`, `0 → 2 → 3`) reports
    `cycles = 0`, `visited = 4`, `bypassed = 0`, and `TrustTier.pureProved`. -/
def pureDiamondGraph : TrustGraph :=
  { nodes :=
      [ ⟨0, [1, 2], [], [], [], [], false⟩
      , ⟨1, [3],    [], [], [], [], false⟩
      , ⟨2, [3],    [], [], [], [], false⟩
      , ⟨3, [],     [], [], [], [], false⟩
      ]
  , manifestGrants := []
  }

theorem witness_pure_dag_diamond :
    match lookupNode pureDiamondGraph 0 with
    | some r0 =>
        match dfsRun pureDiamondGraph 20 (dfsInit r0) with
        | .done st =>
            st.cycles = 0 ∧
            st.visited.length = 4 ∧
            st.bypassed = 0 ∧
            classifyDfsTier st = .pureProved
        | _ => False
    | none => False := by
  dsimp [pureDiamondGraph, lookupNode, dfsInit, dfsRun, dfsStep, updateColor, classifyDfsTier]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Witness 2: Axiom DAG Diamond (`0 → 1 → 3`, `0 → 2 → 3` with `@assume` on `3`)
    reports `cycles = 0`, `visited = 4`, `bypassed = 0`, `assumes = ["axiom_one"]`,
    and `TrustTier.assumedAxiom`. -/
def axiomDiamondGraph : TrustGraph :=
  { nodes :=
      [ ⟨0, [1, 2], [],            [], [], [], false⟩
      , ⟨1, [3],    [],            [], [], [], false⟩
      , ⟨2, [3],    [],            [], [], [], false⟩
      , ⟨3, [],     ["axiom_one"], [], [], [], false⟩
      ]
  , manifestGrants := []
  }

theorem witness_axiom_dag_diamond :
    match lookupNode axiomDiamondGraph 0 with
    | some r0 =>
        match dfsRun axiomDiamondGraph 20 (dfsInit r0) with
        | .done st =>
            st.cycles = 0 ∧
            st.visited.length = 4 ∧
            st.bypassed = 0 ∧
            st.assumes = ["axiom_one"] ∧
            classifyDfsTier st = .assumedAxiom
        | _ => False
    | none => False := by
  dsimp [axiomDiamondGraph, lookupNode, dfsInit, dfsRun, dfsStep, updateColor, classifyDfsTier]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Witness 3: Self-recursion (`0 → 0`) reports `cycles = 1`, `visited = 1`,
    and `bypassed = 0`. -/
def selfRecGraph : TrustGraph :=
  { nodes := [⟨0, [0], [], [], [], [], false⟩]
  , manifestGrants := []
  }

theorem witness_self_recursion_cycle :
    match lookupNode selfRecGraph 0 with
    | some r0 =>
        match dfsRun selfRecGraph 10 (dfsInit r0) with
        | .done st =>
            st.cycles = 1 ∧ st.visited.length = 1 ∧ st.bypassed = 0
        | _ => False
    | none => False := by
  dsimp [selfRecGraph, lookupNode, dfsInit, dfsRun, dfsStep, updateColor]
  exact ⟨rfl, rfl, rfl⟩

/-- Witness 4: Mutual recursion (`0 → 1 → 0`, `1 → 2` with `@assume` on `2`)
    reports `cycles = 1`, `visited = 3`, `bypassed = 0`, `TrustTier.assumedAxiom`. -/
def mutualRecGraph : TrustGraph :=
  { nodes :=
      [ ⟨0, [1],    [],            [], [], [], false⟩
      , ⟨1, [0, 2], [],            [], [], [], false⟩
      , ⟨2, [],     ["axiom_one"], [], [], [], false⟩
      ]
  , manifestGrants := []
  }

theorem witness_mutual_recursion_cycle :
    match lookupNode mutualRecGraph 0 with
    | some r0 =>
        match dfsRun mutualRecGraph 20 (dfsInit r0) with
        | .done st =>
            st.cycles = 1 ∧
            st.visited.length = 3 ∧
            st.bypassed = 0 ∧
            classifyDfsTier st = .assumedAxiom
        | _ => False
    | none => False := by
  dsimp [mutualRecGraph, lookupNode, dfsInit, dfsRun, dfsStep, updateColor, classifyDfsTier]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Witness 5: Diamond leading into a mutual-recursion cycle
    (`0 → 1 → 3`, `0 → 2 → 3`, `3 → 4 → 3`, `4 → 5(@assume)`) reports
    `cycles = 1` (ONLY the true cycle, NOT the diamond join!), `visited = 6`,
    `bypassed = 0`, and `TrustTier.assumedAxiom`. -/
def diamondToCycleGraph : TrustGraph :=
  { nodes :=
      [ ⟨0, [1, 2], [],            [], [], [], false⟩
      , ⟨1, [3],    [],            [], [], [], false⟩
      , ⟨2, [3],    [],            [], [], [], false⟩
      , ⟨3, [4],    [],            [], [], [], false⟩
      , ⟨4, [3, 5], [],            [], [], [], false⟩
      , ⟨5, [],     ["axiom_one"], [], [], [], false⟩
      ]
  , manifestGrants := []
  }

theorem witness_diamond_to_cycle :
    match lookupNode diamondToCycleGraph 0 with
    | some r0 =>
        match dfsRun diamondToCycleGraph 30 (dfsInit r0) with
        | .done st =>
            st.cycles = 1 ∧
            st.visited.length = 6 ∧
            st.bypassed = 0 ∧
            classifyDfsTier st = .assumedAxiom
        | _ => False
    | none => False := by
  dsimp [diamondToCycleGraph, lookupNode, dfsInit, dfsRun, dfsStep, updateColor, classifyDfsTier]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Witness 6: Faithful `expr_txt` renders `+`, `-`, `*`, `<`, `>`, `!=`, `||`,
    `&&`, unary `-`/`!` verbatim without collapsing to `&&`. -/
theorem witness_expr_txt_faithful_operators :
    exprTxt (.binary .gt (.binary .add (.name "a") (.name "b")) (.lit "0")) = "a + b > 0" ∧
    exprTxt (.binary .lt (.binary .sub (.name "a") (.name "b")) (.lit "100")) = "a - b < 100" ∧
    exprTxt (.binary .ne (.binary .mul (.name "a") (.name "b")) (.lit "0")) = "a * b != 0" ∧
    exprTxt (.binary .or (.binary .gt (.name "a") (.lit "0")) (.binary .lt (.name "b") (.lit "0"))) =
      "a > 0 || b < 0" ∧
    exprTxt (.binary .and (.binary .le (.name "a") (.name "b")) (.unary .not (.name "flag"))) =
      "a <= b && !flag" ∧
    exprTxt (.binary .eq (.unary .neg (.name "a")) (.name "b")) = "-a == b" := by
  simp [exprTxt, binOpAsStr, unaryOpAsStr]

/-- Witness 7: Import scoping & honest `unknown(...)` & pure builtin `min` &
    fail-closed manifest `EACCES` vs `ENOENT`. -/
theorem witness_scoping_and_manifest :
    let ctx : CalleeResolveCtx :=
      ⟨"main", ["main::call_imp", "helper::imp_ax", "unimported::hidden_fn", "unimported::min"], [], ["f"]⟩
    resolveOneCallee ctx (.qual "helper" "imp_ax") = some "helper::imp_ax" ∧
    resolveOneCallee ctx (.bare "hidden_fn") = some "unknown(hidden_fn)" ∧
    resolveOneCallee ctx (.bare "no_such_callee") = some "unknown(no_such_callee)" ∧
    resolveOneCallee ctx (.bare "min") = none ∧
    resolveOneCallee ctx (.bare "f") = none ∧
    readOptionalFileOps (fun _ => true) (fun _ => .error "EACCES") (fun _ => false) "zed.manifest" =
      .err "EACCES" ∧
    readOptionalFileOps (fun _ => false) (fun _ => .error "ENOENT") (fun _ => true) "zed.manifest" =
      .okNone := by
  decide

/-- Witness 8: Atomic proof-cache GC concrete trace — deduplicated removal,
    rename failure `.tmp` cleanup, and unsafe `../escape.zedi` zero-mutation. -/
theorem witness_atomic_cache_gc :
    let fs0 : FsState := fun p =>
      if p == ".zed-cache/index.txt" then some [1, 2]
      else if p == ".zed-cache/ev1.zedi" then some [9]
      else if p == ".zed-cache/ev2.zedi" then some [8]
      else none
    let outOk := persistCacheGcOps fs0 [3, 4, 5] true ["ev1.zedi", "ev1.zedi", "ev2.zedi"] .noFail
    let outRenFail := persistCacheGcOps fs0 [3, 4, 5] true ["ev1.zedi"] .failRename
    let outUnsafe := persistCacheGcOps fs0 [3, 4, 5] true ["../escape.zedi"] .noFail
    outOk.ok = true ∧
    outOk.fs CACHE_INDEX_PATH = some [3, 4, 5] ∧
    outOk.fs CACHE_TMP_PATH = none ∧
    outOk.fs ".zed-cache/ev1.zedi" = none ∧
    outOk.fs ".zed-cache/ev2.zedi" = none ∧
    outOk.trace = [.write CACHE_TMP_PATH, .rename CACHE_TMP_PATH CACHE_INDEX_PATH,
                   .remove ".zed-cache/ev1.zedi", .remove ".zed-cache/ev2.zedi"] ∧
    outRenFail.ok = false ∧
    outRenFail.fs CACHE_INDEX_PATH = some [1, 2] ∧
    outRenFail.fs CACHE_TMP_PATH = none ∧
    outRenFail.fs ".zed-cache/ev1.zedi" = some [9] ∧
    outUnsafe.ok = false ∧
    outUnsafe.trace = [] := by
  decide

end ZedVerify.Stage1E21ProofAuditExhaustiveDagSound
