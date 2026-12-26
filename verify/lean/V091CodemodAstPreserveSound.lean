/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Pre-`v0.9.1` AST Codemod (Non-Bound `if`/`for` Semicolon Stripping &
  Mandatory `.acc`/`.acc'`/`.acc*.m` Loop Dot-Prefix Insertion) —
  Grammar Compliance, Strict Idempotence, Core-AST Erasure Invariance, and
  Big-Step Operational Semantic Preservation
  Repository: ZedPL/zedc
  Module: verify/lean/V091CodemodAstPreserveSound.lean
  Task:   w95_lean_09_v091_codemod
  Mirrors:
    - scripts/codemod_v091_grammar.py (`CodemodWalker`, `transform_source`)
    - scripts/tests/test_codemod_v091_grammar.py (Tests 01–32)
    - zed/selfhost/syntax/post_blitz_grammar_rules.zed
      (`E_SYN_EMPTY_STMT`, `E_SYN_MISSING_SEMI`, `E_SYN_UNDOTTED_FIELD_REF`)

  Formalizes the pre-`v0.9.1` AST codemod rules:
    1. Trailing `;` stripping: strips `hasSemi` to `false` ONLY on non-bound braced
       `if { ... } [else { ... }]` and `for x in iter [where g] { ... }` statements;
       strictly preserves `hasSemi = true` on bound `x = if ...;`, `ys = for ...;`,
       `if c then a else b;`, `loop { ... };`, `match ... { ... };`, `return e;`,
       record literals, and expression statements.
    2. Mandatory `.acc` / `.acc'` / `.acc*.method(...)` dot-prefix insertion:
       inside any `loop` declaring `initial .acc = initExpr`, rewrites unshadowed bare
       `acc` -> `.acc`, `acc' = e` -> `.acc' = e`, `acc*.m(a)` -> `.acc*.m(a)`, and
       punned `{ acc: }` / `p with { acc }` -> `{ acc: .acc }` / `p with { acc = .acc }`,
       while NEVER touching:
         - `initial .acc = initExpr` RHS (evaluated in outer scope before `.acc` enters body),
         - already-dotted `.acc` / `.acc'` / `.acc*.m(...)` (no double dot),
         - string literals (while still rewriting live `${...}` string interpolations),
         - member accesses `obj.acc` and explicit field labels `{ acc: e }` / `with { acc = e }`,
         - private non-dotted `initial tmp = ...` loop variables,
         - shadowed bindings from lambdas (`map`/`foldl`), `match` patterns, `for` binders,
           nested `loop` index variables or non-dotted `initial` declarations, and
           nested block locals (which shadow reads while preserving primed writes to outer `.acc'`).

  Sections:
    1. Identifiers, Scope Tracking (`CodemodScope`), and Surface AST (`SurfExpr`..`SurfStmtList`)
    2. Pre-`v0.9.1` Scope-Aware AST Codemod (`codemodExpr`..`codemodStmtList`)
    3. Legacy Well-Formedness (`legacySemiWF`) & Strict `v0.9.1` Compliance (`isV091Compliant`)
    4. Compliance, Fixpoint & Universal Strict Idempotence Theorems
    5. Canonical Core AST (`CoreExpr`..`CoreStmtList`), Erasure & Exact Erasure Invariance
    6. First-Order Runtime Values, Environments & Fuel-Indexed Big-Step Semantics
       (`evalCore`, `evalLegacy`, `evalV091`)
    7. Exact Bisimulation (`evalLegacy = evalCore ∘ erase`, `evalV091 = evalCore ∘ erase`)
       and Master Operational Semantic Preservation Theorem (`codemod_preserves_semantics`)
    8. Executable Positive Witnesses (Mirroring `test_codemod_v091_grammar.py`)
    9. Negative-Control Counterexample Theorems (`¬ ...` / `≠ ...`)
   10. Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`)

  Pure Lean 4 `Init` (zero imports, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`).
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/V091CodemodAstPreserveSound.lean
-/

namespace ZedVerify.V091CodemodAstPreserveSound

/-! ============================================================================
    Section 1: Identifiers, Scope Tracking, and Surface AST
    ============================================================================ -/

abbrev Var      := Nat
abbrev MethodId := Nat
abbrev TagId    := Nat

/-- Mutating method ID for `.out*.push(elem)` on list accumulators. -/
def METHOD_PUSH : MethodId := 0

/-- Scope of active `initial .acc` loop accumulator fields during AST traversal.
    Separates `dotReads` from `dotWrites` so a nested block local `acc = .acc + 10;`
    shadows subsequent reads of `acc` while keeping primed writes `acc' = acc;`
    targeting the enclosing loop's `.acc'` (matching `test_22`). -/
structure CodemodScope where
  dotReads  : List Var
  dotWrites : List Var
  deriving DecidableEq, Repr

namespace CodemodScope

def empty : CodemodScope := ⟨[], []⟩

def hasRead (sc : CodemodScope) (x : Var) : Bool :=
  sc.dotReads.contains x

def hasWrite (sc : CodemodScope) (x : Var) : Bool :=
  sc.dotWrites.contains x

/-- Shadow `x` for reads only (used by local bindings, lambda params, `for` binders, `match` patterns). -/
def shadowRead (sc : CodemodScope) (x : Var) : CodemodScope :=
  ⟨sc.dotReads.filter (fun v => v != x), sc.dotWrites⟩

/-- Enter a `loop` body with optional index variable `idxVar`, dotted `initial .f` fields
    `dotFields`, and private non-dotted `initial v` variables `nondotFields`. -/
def enterLoop (sc : CodemodScope) (idxVar : Option Var)
    (dotFields nondotFields : List Var) : CodemodScope :=
  let keepRead := fun v =>
    !nondotFields.contains v &&
    match idxVar with
    | some iv => v != iv
    | none    => true
  let keepWrite := fun v => !nondotFields.contains v
  ⟨dotFields ++ sc.dotReads.filter keepRead,
   dotFields ++ sc.dotWrites.filter keepWrite⟩

end CodemodScope

/-- Distinguishes `initial .acc = e;` (dotted loop output field) from
    `initial tmp = e;` (private non-dotted loop variable). -/
inductive LoopInitKind where
  | dotted
  | nonDotted
  deriving DecidableEq, Repr

mutual
  /-- Surface expression AST covering pre-`v0.9.1` and migrated `v0.9.1` Zed expressions. -/
  inductive SurfExpr where
    | intLit       (n : Int)
    | boolLit      (b : Bool)
    | strLit       (s : String)
    | strInterp    (prefixStr : String) (expr : SurfExpr) (suffixStr : String)
    | var          (x : Var)
    | dotVar       (x : Var)
    | add          (lhs rhs : SurfExpr)
    | lt           (lhs rhs : SurfExpr)
    | memberAccess (obj : SurfExpr) (field : Var)
    | recordLit    (fields : SurfFieldList)
    | withUpdate   (base : SurfExpr) (fields : SurfFieldList)
    | listLit      (elems : List Int)
    | taggedLit    (tag : TagId) (payload : SurfExpr)
    | mapLam       (xs : SurfExpr) (param : Var) (body : SurfExpr)
    | foldLam      (xs : SurfExpr) (init : SurfExpr) (accParam elemParam : Var) (body : SurfExpr)
    | ifThenElse   (cond thenE elseE : SurfExpr)
    | boundIf      (cond : SurfExpr) (thenB elseB : SurfStmtList)
    | boundFor     (binder : Var) (iter guard : SurfExpr) (body : SurfStmtList)
    | matchExpr    (scrut : SurfExpr) (tag : TagId) (patVar : Var) (matchArm defaultArm : SurfExpr)
    | loopExpr     (idxVar : Option Var) (inits : LoopInitList) (cond : SurfExpr)
                   (body : SurfStmtList) (resultField : Var)
    deriving DecidableEq, Repr

  /-- Record / struct / `with` field entry (either punned `{ acc: }` or explicit `{ acc: e }`). -/
  inductive SurfField where
    | punField      (field : Var)
    | explicitField (field : Var) (val : SurfExpr)
    deriving DecidableEq, Repr

  inductive SurfFieldList where
    | nil
    | cons (hd : SurfField) (tl : SurfFieldList)
    deriving DecidableEq, Repr

  /-- Single `initial` declaration in a `loop` header. -/
  inductive LoopInit where
    | mk (kind : LoopInitKind) (name : Var) (initExpr : SurfExpr)
    deriving DecidableEq, Repr

  inductive LoopInitList where
    | nil
    | cons (hd : LoopInit) (tl : LoopInitList)
    deriving DecidableEq, Repr

  /-- Surface statement AST carrying explicit `hasSemi : Bool` flags to model
      trailing `;` stripping on non-bound `if`/`for` vs. mandatory `;` on all other statements. -/
  inductive SurfStmt where
    | letBind         (x : Var) (rhs : SurfExpr) (hasSemi : Bool)
    | nonBoundIf      (cond : SurfExpr) (thenB elseB : SurfStmtList) (hasSemi : Bool)
    | nonBoundFor     (binder : Var) (iter guard : SurfExpr) (body : SurfStmtList) (hasSemi : Bool)
    | primedAssign    (x : Var) (rhs : SurfExpr) (hasSemi : Bool)
    | dotPrimedAssign (x : Var) (rhs : SurfExpr) (hasSemi : Bool)
    | mutCall         (x : Var) (method : MethodId) (arg : SurfExpr) (hasSemi : Bool)
    | dotMutCall      (x : Var) (method : MethodId) (arg : SurfExpr) (hasSemi : Bool)
    | returnStmt      (val : SurfExpr) (hasSemi : Bool)
    | exprStmt        (expr : SurfExpr) (hasSemi : Bool)
    deriving DecidableEq, Repr

  inductive SurfStmtList where
    | nil
    | cons (hd : SurfStmt) (tl : SurfStmtList)
    deriving DecidableEq, Repr
end

/-- Extracts all dotted `initial .f` field names from a `LoopInitList`. -/
def collectDotInits : LoopInitList → List Var
  | .nil => []
  | .cons (.mk .dotted name _) tl => name :: collectDotInits tl
  | .cons (.mk .nonDotted _ _) tl => collectDotInits tl

/-- Extracts all private non-dotted `initial v` variable names from a `LoopInitList`. -/
def collectNonDotInits : LoopInitList → List Var
  | .nil => []
  | .cons (.mk .nonDotted name _) tl => name :: collectNonDotInits tl
  | .cons (.mk .dotted _ _) tl => collectNonDotInits tl

/-- Computes the child `CodemodScope` upon entering a `loop` body. -/
def loopBodyScope (sc : CodemodScope) (idxVar : Option Var) (inits : LoopInitList) : CodemodScope :=
  sc.enterLoop idxVar (collectDotInits inits) (collectNonDotInits inits)

/-- Computes the updated `CodemodScope` for statements following `s` in the same block. -/
def stmtNextScope (sc : CodemodScope) : SurfStmt → CodemodScope
  | .letBind x _ _ => sc.shadowRead x
  | _              => sc

/-! ============================================================================
    Section 2: Pre-`v0.9.1` Scope-Aware AST Codemod
    ============================================================================ -/

mutual
  /-- Rewrites a surface expression under active loop dot-field scope `sc`. -/
  def codemodExpr (sc : CodemodScope) : SurfExpr → SurfExpr
    | .intLit n  => .intLit n
    | .boolLit b => .boolLit b
    | .strLit s  => .strLit s
    | .strInterp pre e suf => .strInterp pre (codemodExpr sc e) suf
    | .var x =>
      if sc.hasRead x then .dotVar x else .var x
    | .dotVar x => .dotVar x
    | .add l r => .add (codemodExpr sc l) (codemodExpr sc r)
    | .lt l r  => .lt (codemodExpr sc l) (codemodExpr sc r)
    | .memberAccess obj f => .memberAccess (codemodExpr sc obj) f
    | .recordLit fs => .recordLit (codemodFields sc fs)
    | .withUpdate base fs => .withUpdate (codemodExpr sc base) (codemodFields sc fs)
    | .listLit xs => .listLit xs
    | .taggedLit tag p => .taggedLit tag (codemodExpr sc p)
    | .mapLam xs p body =>
      .mapLam (codemodExpr sc xs) p (codemodExpr (sc.shadowRead p) body)
    | .foldLam xs init p1 p2 body =>
      .foldLam (codemodExpr sc xs) (codemodExpr sc init) p1 p2
        (codemodExpr ((sc.shadowRead p1).shadowRead p2) body)
    | .ifThenElse c t e =>
      .ifThenElse (codemodExpr sc c) (codemodExpr sc t) (codemodExpr sc e)
    | .boundIf c tb eb =>
      .boundIf (codemodExpr sc c) (codemodStmtList sc tb) (codemodStmtList sc eb)
    | .boundFor b iter g body =>
      let scBody := sc.shadowRead b
      .boundFor b (codemodExpr sc iter) (codemodExpr scBody g) (codemodStmtList scBody body)
    | .matchExpr scrut tag pv mArm dArm =>
      .matchExpr (codemodExpr sc scrut) tag pv
        (codemodExpr (sc.shadowRead pv) mArm) (codemodExpr sc dArm)
    | .loopExpr idx inits cond body resF =>
      -- `initial` RHS expressions are rewritten in the OUTER scope `sc` (`test_14`).
      let inits' := codemodLoopInits sc inits
      let scBody := loopBodyScope sc idx inits
      .loopExpr idx inits' (codemodExpr scBody cond) (codemodStmtList scBody body) resF

  /-- Rewrites a single record/struct/`with` field, unpunning active loop dot-fields (`test_18`). -/
  def codemodField (sc : CodemodScope) : SurfField → SurfField
    | .punField f =>
      if sc.hasRead f then .explicitField f (.dotVar f) else .punField f
    | .explicitField f v => .explicitField f (codemodExpr sc v)

  def codemodFields (sc : CodemodScope) : SurfFieldList → SurfFieldList
    | .nil => .nil
    | .cons hd tl => .cons (codemodField sc hd) (codemodFields sc tl)

  def codemodLoopInit (sc : CodemodScope) : LoopInit → LoopInit
    | .mk k name e => .mk k name (codemodExpr sc e)

  def codemodLoopInits (sc : CodemodScope) : LoopInitList → LoopInitList
    | .nil => .nil
    | .cons hd tl => .cons (codemodLoopInit sc hd) (codemodLoopInits sc tl)

  /-- Rewrites a surface statement: strips `;` ONLY on `nonBoundIf`/`nonBoundFor`,
      and inserts `.` on active `dotWrites` for `primedAssign`/`mutCall`. -/
  def codemodStmt (sc : CodemodScope) : SurfStmt → SurfStmt
    | .letBind x rhs hs =>
      .letBind x (codemodExpr sc rhs) hs
    | .nonBoundIf c tb eb _ =>
      .nonBoundIf (codemodExpr sc c) (codemodStmtList sc tb) (codemodStmtList sc eb) false
    | .nonBoundFor b iter g body _ =>
      let scBody := sc.shadowRead b
      .nonBoundFor b (codemodExpr sc iter) (codemodExpr scBody g) (codemodStmtList scBody body) false
    | .primedAssign x rhs hs =>
      if sc.hasWrite x then
        .dotPrimedAssign x (codemodExpr sc rhs) hs
      else
        .primedAssign x (codemodExpr sc rhs) hs
    | .dotPrimedAssign x rhs hs =>
      .dotPrimedAssign x (codemodExpr sc rhs) hs
    | .mutCall x m arg hs =>
      if sc.hasWrite x then
        .dotMutCall x m (codemodExpr sc arg) hs
      else
        .mutCall x m (codemodExpr sc arg) hs
    | .dotMutCall x m arg hs =>
      .dotMutCall x m (codemodExpr sc arg) hs
    | .returnStmt v hs =>
      .returnStmt (codemodExpr sc v) hs
    | .exprStmt e hs =>
      .exprStmt (codemodExpr sc e) hs

  def codemodStmtList (sc : CodemodScope) : SurfStmtList → SurfStmtList
    | .nil => .nil
    | .cons hd tl =>
      .cons (codemodStmt sc hd) (codemodStmtList (stmtNextScope sc hd) tl)
end

/-- Top-level codemod entry point on a statement block in the empty outer scope. -/
def codemodProgram (prog : SurfStmtList) : SurfStmtList :=
  codemodStmtList CodemodScope.empty prog

/-! ### Helper Lemmas: `collectDotInits`, `collectNonDotInits`, `stmtNextScope` Invariance -/

theorem collectDotInits_codemod (sc : CodemodScope) :
    ∀ inits : LoopInitList, collectDotInits (codemodLoopInits sc inits) = collectDotInits inits
  | .nil => rfl
  | .cons (.mk .dotted name e) tl => by
    simp [codemodLoopInits, codemodLoopInit, collectDotInits, collectDotInits_codemod sc tl]
  | .cons (.mk .nonDotted name e) tl => by
    simp [codemodLoopInits, codemodLoopInit, collectDotInits, collectDotInits_codemod sc tl]

theorem collectNonDotInits_codemod (sc : CodemodScope) :
    ∀ inits : LoopInitList,
      collectNonDotInits (codemodLoopInits sc inits) = collectNonDotInits inits
  | .nil => rfl
  | .cons (.mk .dotted name e) tl => by
    simp [codemodLoopInits, codemodLoopInit, collectNonDotInits, collectNonDotInits_codemod sc tl]
  | .cons (.mk .nonDotted name e) tl => by
    simp [codemodLoopInits, codemodLoopInit, collectNonDotInits, collectNonDotInits_codemod sc tl]

theorem loopBodyScope_codemod (sc : CodemodScope) (idx : Option Var) (inits : LoopInitList) :
    loopBodyScope sc idx (codemodLoopInits sc inits) = loopBodyScope sc idx inits := by
  simp [loopBodyScope, collectDotInits_codemod, collectNonDotInits_codemod]

theorem stmtNextScope_codemod (sc : CodemodScope) (s : SurfStmt) :
    stmtNextScope sc (codemodStmt sc s) = stmtNextScope sc s := by
  cases s with
  | letBind x rhs hs => rfl
  | nonBoundIf c tb eb hs => rfl
  | nonBoundFor b it g bd hs => rfl
  | primedAssign x rhs hs =>
    simp only [codemodStmt]
    split <;> rfl
  | dotPrimedAssign x rhs hs => rfl
  | mutCall x m arg hs =>
    simp only [codemodStmt]
    split <;> rfl
  | dotMutCall x m arg hs => rfl
  | returnStmt v hs => rfl
  | exprStmt e hs => rfl

/-! ============================================================================
    Section 3: Legacy Well-Formedness & Strict `v0.9.1` Grammar Compliance
    ============================================================================ -/

mutual
  /-- Legacy pre-`v0.9.1` semicolon well-formedness: all statements EXCEPT non-bound
      `if`/`for` (which may have `hasSemi = true` or `false` in legacy code) have
      their mandatory trailing semicolon `hasSemi = true`. -/
  def legacySemiWFExpr : SurfExpr → Bool
    | .intLit _ | .boolLit _ | .strLit _ | .var _ | .dotVar _ | .listLit _ => true
    | .strInterp _ e _ => legacySemiWFExpr e
    | .add l r | .lt l r => legacySemiWFExpr l && legacySemiWFExpr r
    | .memberAccess o _ => legacySemiWFExpr o
    | .recordLit fs => legacySemiWFFields fs
    | .withUpdate b fs => legacySemiWFExpr b && legacySemiWFFields fs
    | .taggedLit _ p => legacySemiWFExpr p
    | .mapLam xs _ bd => legacySemiWFExpr xs && legacySemiWFExpr bd
    | .foldLam xs init _ _ bd =>
      legacySemiWFExpr xs && legacySemiWFExpr init && legacySemiWFExpr bd
    | .ifThenElse c t e =>
      legacySemiWFExpr c && legacySemiWFExpr t && legacySemiWFExpr e
    | .boundIf c tb eb =>
      legacySemiWFExpr c && legacySemiWFStmtList tb && legacySemiWFStmtList eb
    | .boundFor _ it g bd =>
      legacySemiWFExpr it && legacySemiWFExpr g && legacySemiWFStmtList bd
    | .matchExpr sc _ _ ma da =>
      legacySemiWFExpr sc && legacySemiWFExpr ma && legacySemiWFExpr da
    | .loopExpr _ inits c bd _ =>
      legacySemiWFLoopInits inits && legacySemiWFExpr c && legacySemiWFStmtList bd

  def legacySemiWFField : SurfField → Bool
    | .punField _ => true
    | .explicitField _ v => legacySemiWFExpr v

  def legacySemiWFFields : SurfFieldList → Bool
    | .nil => true
    | .cons hd tl => legacySemiWFField hd && legacySemiWFFields tl

  def legacySemiWFLoopInit : LoopInit → Bool
    | .mk _ _ e => legacySemiWFExpr e

  def legacySemiWFLoopInits : LoopInitList → Bool
    | .nil => true
    | .cons hd tl => legacySemiWFLoopInit hd && legacySemiWFLoopInits tl

  def legacySemiWFStmt : SurfStmt → Bool
    | .letBind _ rhs hs => hs && legacySemiWFExpr rhs
    | .nonBoundIf c tb eb _ =>
      legacySemiWFExpr c && legacySemiWFStmtList tb && legacySemiWFStmtList eb
    | .nonBoundFor _ it g bd _ =>
      legacySemiWFExpr it && legacySemiWFExpr g && legacySemiWFStmtList bd
    | .primedAssign _ rhs hs | .dotPrimedAssign _ rhs hs => hs && legacySemiWFExpr rhs
    | .mutCall _ _ arg hs | .dotMutCall _ _ arg hs => hs && legacySemiWFExpr arg
    | .returnStmt v hs => hs && legacySemiWFExpr v
    | .exprStmt e hs => hs && legacySemiWFExpr e

  def legacySemiWFStmtList : SurfStmtList → Bool
    | .nil => true
    | .cons hd tl => legacySemiWFStmt hd && legacySemiWFStmtList tl
end

mutual
  /-- Strict `v0.9.1` grammar compliance predicate:
      1. Every `nonBoundIf`/`nonBoundFor` has `hasSemi = false` (zero `E_SYN_EMPTY_STMT`).
      2. Every other statement has `hasSemi = true` (zero `E_SYN_MISSING_SEMI`).
      3. Zero bare `var x` or `punField x` when `sc.hasRead x = true` (`E_SYN_UNDOTTED_FIELD_REF`).
      4. Zero bare `primedAssign x` or `mutCall x` when `sc.hasWrite x = true` (`E_SYN_UNDOTTED_FIELD_REF`). -/
  def isV091CompliantExpr (sc : CodemodScope) : SurfExpr → Bool
    | .intLit _ | .boolLit _ | .strLit _ | .dotVar _ | .listLit _ => true
    | .strInterp _ e _ => isV091CompliantExpr sc e
    | .var x => !sc.hasRead x
    | .add l r | .lt l r => isV091CompliantExpr sc l && isV091CompliantExpr sc r
    | .memberAccess o _ => isV091CompliantExpr sc o
    | .recordLit fs => isV091CompliantFields sc fs
    | .withUpdate b fs => isV091CompliantExpr sc b && isV091CompliantFields sc fs
    | .taggedLit _ p => isV091CompliantExpr sc p
    | .mapLam xs p bd =>
      isV091CompliantExpr sc xs && isV091CompliantExpr (sc.shadowRead p) bd
    | .foldLam xs init p1 p2 bd =>
      isV091CompliantExpr sc xs && isV091CompliantExpr sc init &&
      isV091CompliantExpr ((sc.shadowRead p1).shadowRead p2) bd
    | .ifThenElse c t e =>
      isV091CompliantExpr sc c && isV091CompliantExpr sc t && isV091CompliantExpr sc e
    | .boundIf c tb eb =>
      isV091CompliantExpr sc c && isV091CompliantStmtList sc tb && isV091CompliantStmtList sc eb
    | .boundFor b it g bd =>
      let scBody := sc.shadowRead b
      isV091CompliantExpr sc it && isV091CompliantExpr scBody g && isV091CompliantStmtList scBody bd
    | .matchExpr scrut _ pv ma da =>
      isV091CompliantExpr sc scrut && isV091CompliantExpr (sc.shadowRead pv) ma &&
      isV091CompliantExpr sc da
    | .loopExpr idx inits c bd _ =>
      let scBody := loopBodyScope sc idx inits
      isV091CompliantLoopInits sc inits && isV091CompliantExpr scBody c &&
      isV091CompliantStmtList scBody bd

  def isV091CompliantField (sc : CodemodScope) : SurfField → Bool
    | .punField f => !sc.hasRead f
    | .explicitField _ v => isV091CompliantExpr sc v

  def isV091CompliantFields (sc : CodemodScope) : SurfFieldList → Bool
    | .nil => true
    | .cons hd tl => isV091CompliantField sc hd && isV091CompliantFields sc tl

  def isV091CompliantLoopInit (sc : CodemodScope) : LoopInit → Bool
    | .mk _ _ e => isV091CompliantExpr sc e

  def isV091CompliantLoopInits (sc : CodemodScope) : LoopInitList → Bool
    | .nil => true
    | .cons hd tl => isV091CompliantLoopInit sc hd && isV091CompliantLoopInits sc tl

  def isV091CompliantStmt (sc : CodemodScope) : SurfStmt → Bool
    | .letBind _ rhs hs => hs && isV091CompliantExpr sc rhs
    | .nonBoundIf c tb eb hs =>
      !hs && isV091CompliantExpr sc c &&
      isV091CompliantStmtList sc tb && isV091CompliantStmtList sc eb
    | .nonBoundFor b it g bd hs =>
      let scBody := sc.shadowRead b
      !hs && isV091CompliantExpr sc it &&
      isV091CompliantExpr scBody g && isV091CompliantStmtList scBody bd
    | .primedAssign x rhs hs => hs && !sc.hasWrite x && isV091CompliantExpr sc rhs
    | .dotPrimedAssign _ rhs hs => hs && isV091CompliantExpr sc rhs
    | .mutCall x _ arg hs => hs && !sc.hasWrite x && isV091CompliantExpr sc arg
    | .dotMutCall _ _ arg hs => hs && isV091CompliantExpr sc arg
    | .returnStmt v hs => hs && isV091CompliantExpr sc v
    | .exprStmt e hs => hs && isV091CompliantExpr sc e

  def isV091CompliantStmtList (sc : CodemodScope) : SurfStmtList → Bool
    | .nil => true
    | .cons hd tl =>
      isV091CompliantStmt sc hd && isV091CompliantStmtList (stmtNextScope sc hd) tl
end

/-! ============================================================================
    Section 4: Grammar Compliance, Fixpoint & Universal Strict Idempotence
    ============================================================================ -/

mutual
  theorem codemodExpr_compliant (sc : CodemodScope) :
      ∀ e : SurfExpr, legacySemiWFExpr e = true →
        isV091CompliantExpr sc (codemodExpr sc e) = true
    | .intLit _, _ => rfl
    | .boolLit _, _ => rfl
    | .strLit _, _ => rfl
    | .dotVar _, _ => rfl
    | .listLit _, _ => rfl
    | .strInterp _ e _, h => by
      simp only [codemodExpr, isV091CompliantExpr]
      exact codemodExpr_compliant sc e h
    | .var x, _ => by
      simp only [codemodExpr]
      cases h : sc.hasRead x <;> simp [isV091CompliantExpr, h]
    | .add l r, h => by
      simp only [legacySemiWFExpr, Bool.and_eq_true] at h
      simp [codemodExpr, isV091CompliantExpr, codemodExpr_compliant sc l h.1,
            codemodExpr_compliant sc r h.2]
    | .lt l r, h => by
      simp only [legacySemiWFExpr, Bool.and_eq_true] at h
      simp [codemodExpr, isV091CompliantExpr, codemodExpr_compliant sc l h.1,
            codemodExpr_compliant sc r h.2]
    | .memberAccess o _, h => by
      simp [codemodExpr, isV091CompliantExpr, codemodExpr_compliant sc o h]
    | .recordLit fs, h => by
      simp [codemodExpr, isV091CompliantExpr, codemodFields_compliant sc fs h]
    | .withUpdate b fs, h => by
      simp only [legacySemiWFExpr, Bool.and_eq_true] at h
      simp [codemodExpr, isV091CompliantExpr, codemodExpr_compliant sc b h.1,
            codemodFields_compliant sc fs h.2]
    | .taggedLit _ p, h => by
      simp [codemodExpr, isV091CompliantExpr, codemodExpr_compliant sc p h]
    | .mapLam xs p bd, h => by
      simp only [legacySemiWFExpr, Bool.and_eq_true] at h
      simp [codemodExpr, isV091CompliantExpr, codemodExpr_compliant sc xs h.1,
            codemodExpr_compliant (sc.shadowRead p) bd h.2]
    | .foldLam xs init p1 p2 bd, h => by
      simp only [legacySemiWFExpr, Bool.and_eq_true] at h
      simp [codemodExpr, isV091CompliantExpr,
            codemodExpr_compliant sc xs h.1.1,
            codemodExpr_compliant sc init h.1.2,
            codemodExpr_compliant ((sc.shadowRead p1).shadowRead p2) bd h.2]
    | .ifThenElse c t e, h => by
      simp only [legacySemiWFExpr, Bool.and_eq_true] at h
      simp [codemodExpr, isV091CompliantExpr,
            codemodExpr_compliant sc c h.1.1,
            codemodExpr_compliant sc t h.1.2,
            codemodExpr_compliant sc e h.2]
    | .boundIf c tb eb, h => by
      simp only [legacySemiWFExpr, Bool.and_eq_true] at h
      simp [codemodExpr, isV091CompliantExpr,
            codemodExpr_compliant sc c h.1.1,
            codemodStmtList_compliant sc tb h.1.2,
            codemodStmtList_compliant sc eb h.2]
    | .boundFor b it g bd, h => by
      simp only [legacySemiWFExpr, Bool.and_eq_true] at h
      simp [codemodExpr, isV091CompliantExpr,
            codemodExpr_compliant sc it h.1.1,
            codemodExpr_compliant (sc.shadowRead b) g h.1.2,
            codemodStmtList_compliant (sc.shadowRead b) bd h.2]
    | .matchExpr scrut _ pv ma da, h => by
      simp only [legacySemiWFExpr, Bool.and_eq_true] at h
      simp [codemodExpr, isV091CompliantExpr,
            codemodExpr_compliant sc scrut h.1.1,
            codemodExpr_compliant (sc.shadowRead pv) ma h.1.2,
            codemodExpr_compliant sc da h.2]
    | .loopExpr idx inits c bd _, h => by
      simp only [legacySemiWFExpr, Bool.and_eq_true] at h
      simp only [codemodExpr, isV091CompliantExpr, loopBodyScope_codemod, Bool.and_eq_true]
      exact ⟨⟨codemodLoopInits_compliant sc inits h.1.1,
              codemodExpr_compliant (loopBodyScope sc idx inits) c h.1.2⟩,
             codemodStmtList_compliant (loopBodyScope sc idx inits) bd h.2⟩

  theorem codemodField_compliant (sc : CodemodScope) :
      ∀ f : SurfField, legacySemiWFField f = true →
        isV091CompliantField sc (codemodField sc f) = true
    | .punField f, _ => by
      simp only [codemodField]
      cases h : sc.hasRead f <;> simp [isV091CompliantField, isV091CompliantExpr, h]
    | .explicitField _ v, h => by
      simp [codemodField, isV091CompliantField, codemodExpr_compliant sc v h]

  theorem codemodFields_compliant (sc : CodemodScope) :
      ∀ fs : SurfFieldList, legacySemiWFFields fs = true →
        isV091CompliantFields sc (codemodFields sc fs) = true
    | .nil, _ => rfl
    | .cons hd tl, h => by
      simp only [legacySemiWFFields, Bool.and_eq_true] at h
      simp [codemodFields, isV091CompliantFields,
            codemodField_compliant sc hd h.1, codemodFields_compliant sc tl h.2]

  theorem codemodLoopInit_compliant (sc : CodemodScope) :
      ∀ li : LoopInit, legacySemiWFLoopInit li = true →
        isV091CompliantLoopInit sc (codemodLoopInit sc li) = true
    | .mk _ _ e, h => by
      simp [codemodLoopInit, isV091CompliantLoopInit, codemodExpr_compliant sc e h]

  theorem codemodLoopInits_compliant (sc : CodemodScope) :
      ∀ lis : LoopInitList, legacySemiWFLoopInits lis = true →
        isV091CompliantLoopInits sc (codemodLoopInits sc lis) = true
    | .nil, _ => rfl
    | .cons hd tl, h => by
      simp only [legacySemiWFLoopInits, Bool.and_eq_true] at h
      simp [codemodLoopInits, isV091CompliantLoopInits,
            codemodLoopInit_compliant sc hd h.1, codemodLoopInits_compliant sc tl h.2]

  theorem codemodStmt_compliant (sc : CodemodScope) :
      ∀ s : SurfStmt, legacySemiWFStmt s = true →
        isV091CompliantStmt sc (codemodStmt sc s) = true
    | .letBind _ rhs _, h => by
      simp only [legacySemiWFStmt, Bool.and_eq_true] at h
      simp [codemodStmt, isV091CompliantStmt, h.1, codemodExpr_compliant sc rhs h.2]
    | .nonBoundIf c tb eb _, h => by
      simp only [legacySemiWFStmt, Bool.and_eq_true] at h
      simp [codemodStmt, isV091CompliantStmt,
            codemodExpr_compliant sc c h.1.1,
            codemodStmtList_compliant sc tb h.1.2,
            codemodStmtList_compliant sc eb h.2]
    | .nonBoundFor b it g bd _, h => by
      simp only [legacySemiWFStmt, Bool.and_eq_true] at h
      simp [codemodStmt, isV091CompliantStmt,
            codemodExpr_compliant sc it h.1.1,
            codemodExpr_compliant (sc.shadowRead b) g h.1.2,
            codemodStmtList_compliant (sc.shadowRead b) bd h.2]
    | .primedAssign x rhs _, h => by
      simp only [legacySemiWFStmt, Bool.and_eq_true] at h
      simp only [codemodStmt]
      cases hw : sc.hasWrite x <;>
        simp [isV091CompliantStmt, h.1, hw, codemodExpr_compliant sc rhs h.2]
    | .dotPrimedAssign _ rhs _, h => by
      simp only [legacySemiWFStmt, Bool.and_eq_true] at h
      simp [codemodStmt, isV091CompliantStmt, h.1, codemodExpr_compliant sc rhs h.2]
    | .mutCall x _ arg _, h => by
      simp only [legacySemiWFStmt, Bool.and_eq_true] at h
      simp only [codemodStmt]
      cases hw : sc.hasWrite x <;>
        simp [isV091CompliantStmt, h.1, hw, codemodExpr_compliant sc arg h.2]
    | .dotMutCall _ _ arg _, h => by
      simp only [legacySemiWFStmt, Bool.and_eq_true] at h
      simp [codemodStmt, isV091CompliantStmt, h.1, codemodExpr_compliant sc arg h.2]
    | .returnStmt v _, h => by
      simp only [legacySemiWFStmt, Bool.and_eq_true] at h
      simp [codemodStmt, isV091CompliantStmt, h.1, codemodExpr_compliant sc v h.2]
    | .exprStmt e _, h => by
      simp only [legacySemiWFStmt, Bool.and_eq_true] at h
      simp [codemodStmt, isV091CompliantStmt, h.1, codemodExpr_compliant sc e h.2]

  theorem codemodStmtList_compliant (sc : CodemodScope) :
      ∀ ss : SurfStmtList, legacySemiWFStmtList ss = true →
        isV091CompliantStmtList sc (codemodStmtList sc ss) = true
    | .nil, _ => rfl
    | .cons hd tl, h => by
      simp only [legacySemiWFStmtList, Bool.and_eq_true] at h
      simp only [codemodStmtList, isV091CompliantStmtList, stmtNextScope_codemod, Bool.and_eq_true]
      exact ⟨codemodStmt_compliant sc hd h.1,
             codemodStmtList_compliant (stmtNextScope sc hd) tl h.2⟩
end

/-- **Theorem 1 (`codemod_v091_compliant`)**: Every semicolon-well-formed legacy program is
    transformed into a strictly `v0.9.1`-compliant program (zero `E_SYN_EMPTY_STMT`,
    zero `E_SYN_MISSING_SEMI`, zero `E_SYN_UNDOTTED_FIELD_REF`). -/
theorem codemod_v091_compliant (prog : SurfStmtList)
    (hwf : legacySemiWFStmtList prog = true) :
    isV091CompliantStmtList CodemodScope.empty (codemodProgram prog) = true :=
  codemodStmtList_compliant CodemodScope.empty prog hwf

/-! ### Universal Strict Idempotence (`codemod (codemod p) = codemod p`) -/

mutual
  theorem codemodExpr_idem (sc : CodemodScope) :
      ∀ e : SurfExpr, codemodExpr sc (codemodExpr sc e) = codemodExpr sc e
    | .intLit _ | .boolLit _ | .strLit _ | .dotVar _ | .listLit _ => rfl
    | .strInterp _ e _ => by simp [codemodExpr, codemodExpr_idem sc e]
    | .var x => by
      simp only [codemodExpr]
      cases h : sc.hasRead x <;> simp [codemodExpr, h]
    | .add l r => by simp [codemodExpr, codemodExpr_idem sc l, codemodExpr_idem sc r]
    | .lt l r => by simp [codemodExpr, codemodExpr_idem sc l, codemodExpr_idem sc r]
    | .memberAccess o _ => by simp [codemodExpr, codemodExpr_idem sc o]
    | .recordLit fs => by simp [codemodExpr, codemodFields_idem sc fs]
    | .withUpdate b fs => by simp [codemodExpr, codemodExpr_idem sc b, codemodFields_idem sc fs]
    | .taggedLit _ p => by simp [codemodExpr, codemodExpr_idem sc p]
    | .mapLam xs p bd => by
      simp [codemodExpr, codemodExpr_idem sc xs, codemodExpr_idem (sc.shadowRead p) bd]
    | .foldLam xs init p1 p2 bd => by
      simp [codemodExpr, codemodExpr_idem sc xs, codemodExpr_idem sc init,
            codemodExpr_idem ((sc.shadowRead p1).shadowRead p2) bd]
    | .ifThenElse c t e => by
      simp [codemodExpr, codemodExpr_idem sc c, codemodExpr_idem sc t, codemodExpr_idem sc e]
    | .boundIf c tb eb => by
      simp [codemodExpr, codemodExpr_idem sc c,
            codemodStmtList_idem sc tb, codemodStmtList_idem sc eb]
    | .boundFor b it g bd => by
      simp [codemodExpr, codemodExpr_idem sc it,
            codemodExpr_idem (sc.shadowRead b) g,
            codemodStmtList_idem (sc.shadowRead b) bd]
    | .matchExpr scrut _ pv ma da => by
      simp [codemodExpr, codemodExpr_idem sc scrut,
            codemodExpr_idem (sc.shadowRead pv) ma, codemodExpr_idem sc da]
    | .loopExpr idx inits c bd _ => by
      simp [codemodExpr, loopBodyScope_codemod, codemodLoopInits_idem sc inits,
            codemodExpr_idem (loopBodyScope sc idx inits) c,
            codemodStmtList_idem (loopBodyScope sc idx inits) bd]

  theorem codemodField_idem (sc : CodemodScope) :
      ∀ f : SurfField, codemodField sc (codemodField sc f) = codemodField sc f
    | .punField f => by
      simp only [codemodField]
      cases h : sc.hasRead f <;> simp [codemodField, codemodExpr, h]
    | .explicitField _ v => by simp [codemodField, codemodExpr_idem sc v]

  theorem codemodFields_idem (sc : CodemodScope) :
      ∀ fs : SurfFieldList, codemodFields sc (codemodFields sc fs) = codemodFields sc fs
    | .nil => rfl
    | .cons hd tl => by simp [codemodFields, codemodField_idem sc hd, codemodFields_idem sc tl]

  theorem codemodLoopInit_idem (sc : CodemodScope) :
      ∀ li : LoopInit, codemodLoopInit sc (codemodLoopInit sc li) = codemodLoopInit sc li
    | .mk _ _ e => by simp [codemodLoopInit, codemodExpr_idem sc e]

  theorem codemodLoopInits_idem (sc : CodemodScope) :
      ∀ lis : LoopInitList,
        codemodLoopInits sc (codemodLoopInits sc lis) = codemodLoopInits sc lis
    | .nil => rfl
    | .cons hd tl => by
      simp [codemodLoopInits, codemodLoopInit_idem sc hd, codemodLoopInits_idem sc tl]

  theorem codemodStmt_idem (sc : CodemodScope) :
      ∀ s : SurfStmt, codemodStmt sc (codemodStmt sc s) = codemodStmt sc s
    | .letBind _ rhs _ => by simp [codemodStmt, codemodExpr_idem sc rhs]
    | .nonBoundIf c tb eb _ => by
      simp [codemodStmt, codemodExpr_idem sc c,
            codemodStmtList_idem sc tb, codemodStmtList_idem sc eb]
    | .nonBoundFor b it g bd _ => by
      simp [codemodStmt, codemodExpr_idem sc it,
            codemodExpr_idem (sc.shadowRead b) g,
            codemodStmtList_idem (sc.shadowRead b) bd]
    | .primedAssign x rhs _ => by
      simp only [codemodStmt]
      cases hw : sc.hasWrite x <;> simp [codemodStmt, hw, codemodExpr_idem sc rhs]
    | .dotPrimedAssign _ rhs _ => by simp [codemodStmt, codemodExpr_idem sc rhs]
    | .mutCall x _ arg _ => by
      simp only [codemodStmt]
      cases hw : sc.hasWrite x <;> simp [codemodStmt, hw, codemodExpr_idem sc arg]
    | .dotMutCall _ _ arg _ => by simp [codemodStmt, codemodExpr_idem sc arg]
    | .returnStmt v _ => by simp [codemodStmt, codemodExpr_idem sc v]
    | .exprStmt e _ => by simp [codemodStmt, codemodExpr_idem sc e]

  theorem codemodStmtList_idem (sc : CodemodScope) :
      ∀ ss : SurfStmtList, codemodStmtList sc (codemodStmtList sc ss) = codemodStmtList sc ss
    | .nil => rfl
    | .cons hd tl => by
      simp [codemodStmtList, stmtNextScope_codemod, codemodStmt_idem sc hd,
            codemodStmtList_idem (stmtNextScope sc hd) tl]
end

/-- **Theorem 2 (`codemod_idempotent`)**: Running the pre-`v0.9.1` codemod twice produces
    the exact same AST as running it once (zero second-pass edits, no double-dot). -/
theorem codemod_idempotent (prog : SurfStmtList) :
    codemodProgram (codemodProgram prog) = codemodProgram prog :=
  codemodStmtList_idem CodemodScope.empty prog

/-! ### Fixpoint Theorem for Already-Compliant `v0.9.1` Code -/

mutual
  theorem codemodExpr_fixpoint (sc : CodemodScope) :
      ∀ e : SurfExpr, isV091CompliantExpr sc e = true → codemodExpr sc e = e
    | .intLit _, _ | .boolLit _, _ | .strLit _, _ | .dotVar _, _ | .listLit _, _ => rfl
    | .strInterp _ e _, h => by simp [codemodExpr, codemodExpr_fixpoint sc e h]
    | .var x, h => by
      simp only [isV091CompliantExpr, Bool.not_eq_true'] at h
      simp [codemodExpr, h]
    | .add l r, h => by
      simp only [isV091CompliantExpr, Bool.and_eq_true] at h
      simp [codemodExpr, codemodExpr_fixpoint sc l h.1, codemodExpr_fixpoint sc r h.2]
    | .lt l r, h => by
      simp only [isV091CompliantExpr, Bool.and_eq_true] at h
      simp [codemodExpr, codemodExpr_fixpoint sc l h.1, codemodExpr_fixpoint sc r h.2]
    | .memberAccess o _, h => by simp [codemodExpr, codemodExpr_fixpoint sc o h]
    | .recordLit fs, h => by simp [codemodExpr, codemodFields_fixpoint sc fs h]
    | .withUpdate b fs, h => by
      simp only [isV091CompliantExpr, Bool.and_eq_true] at h
      simp [codemodExpr, codemodExpr_fixpoint sc b h.1, codemodFields_fixpoint sc fs h.2]
    | .taggedLit _ p, h => by simp [codemodExpr, codemodExpr_fixpoint sc p h]
    | .mapLam xs p bd, h => by
      simp only [isV091CompliantExpr, Bool.and_eq_true] at h
      simp [codemodExpr, codemodExpr_fixpoint sc xs h.1,
            codemodExpr_fixpoint (sc.shadowRead p) bd h.2]
    | .foldLam xs init p1 p2 bd, h => by
      simp only [isV091CompliantExpr, Bool.and_eq_true] at h
      simp [codemodExpr, codemodExpr_fixpoint sc xs h.1.1,
            codemodExpr_fixpoint sc init h.1.2,
            codemodExpr_fixpoint ((sc.shadowRead p1).shadowRead p2) bd h.2]
    | .ifThenElse c t e, h => by
      simp only [isV091CompliantExpr, Bool.and_eq_true] at h
      simp [codemodExpr, codemodExpr_fixpoint sc c h.1.1,
            codemodExpr_fixpoint sc t h.1.2, codemodExpr_fixpoint sc e h.2]
    | .boundIf c tb eb, h => by
      simp only [isV091CompliantExpr, Bool.and_eq_true] at h
      simp [codemodExpr, codemodExpr_fixpoint sc c h.1.1,
            codemodStmtList_fixpoint sc tb h.1.2, codemodStmtList_fixpoint sc eb h.2]
    | .boundFor b it g bd, h => by
      simp only [isV091CompliantExpr, Bool.and_eq_true] at h
      simp [codemodExpr, codemodExpr_fixpoint sc it h.1.1,
            codemodExpr_fixpoint (sc.shadowRead b) g h.1.2,
            codemodStmtList_fixpoint (sc.shadowRead b) bd h.2]
    | .matchExpr scrut _ pv ma da, h => by
      simp only [isV091CompliantExpr, Bool.and_eq_true] at h
      simp [codemodExpr, codemodExpr_fixpoint sc scrut h.1.1,
            codemodExpr_fixpoint (sc.shadowRead pv) ma h.1.2,
            codemodExpr_fixpoint sc da h.2]
    | .loopExpr idx inits c bd _, h => by
      simp only [isV091CompliantExpr, Bool.and_eq_true] at h
      simp [codemodExpr, codemodLoopInits_fixpoint sc inits h.1.1,
            codemodExpr_fixpoint (loopBodyScope sc idx inits) c h.1.2,
            codemodStmtList_fixpoint (loopBodyScope sc idx inits) bd h.2]

  theorem codemodField_fixpoint (sc : CodemodScope) :
      ∀ f : SurfField, isV091CompliantField sc f = true → codemodField sc f = f
    | .punField f, h => by
      simp only [isV091CompliantField, Bool.not_eq_true'] at h
      simp [codemodField, h]
    | .explicitField _ v, h => by simp [codemodField, codemodExpr_fixpoint sc v h]

  theorem codemodFields_fixpoint (sc : CodemodScope) :
      ∀ fs : SurfFieldList, isV091CompliantFields sc fs = true → codemodFields sc fs = fs
    | .nil, _ => rfl
    | .cons hd tl, h => by
      simp only [isV091CompliantFields, Bool.and_eq_true] at h
      simp [codemodFields, codemodField_fixpoint sc hd h.1, codemodFields_fixpoint sc tl h.2]

  theorem codemodLoopInit_fixpoint (sc : CodemodScope) :
      ∀ li : LoopInit, isV091CompliantLoopInit sc li = true → codemodLoopInit sc li = li
    | .mk _ _ e, h => by simp [codemodLoopInit, codemodExpr_fixpoint sc e h]

  theorem codemodLoopInits_fixpoint (sc : CodemodScope) :
      ∀ lis : LoopInitList, isV091CompliantLoopInits sc lis = true →
        codemodLoopInits sc lis = lis
    | .nil, _ => rfl
    | .cons hd tl, h => by
      simp only [isV091CompliantLoopInits, Bool.and_eq_true] at h
      simp [codemodLoopInits, codemodLoopInit_fixpoint sc hd h.1,
            codemodLoopInits_fixpoint sc tl h.2]

  theorem codemodStmt_fixpoint (sc : CodemodScope) :
      ∀ s : SurfStmt, isV091CompliantStmt sc s = true → codemodStmt sc s = s
    | .letBind _ rhs _, h => by
      simp only [isV091CompliantStmt, Bool.and_eq_true] at h
      simp [codemodStmt, codemodExpr_fixpoint sc rhs h.2]
    | .nonBoundIf c tb eb hs, h => by
      simp only [isV091CompliantStmt, Bool.and_eq_true, Bool.not_eq_true'] at h
      cases hs
      · simp [codemodStmt, codemodExpr_fixpoint sc c h.1.1.2,
              codemodStmtList_fixpoint sc tb h.1.2, codemodStmtList_fixpoint sc eb h.2]
      · exact Bool.noConfusion h.1.1.1
    | .nonBoundFor b it g bd hs, h => by
      simp only [isV091CompliantStmt, Bool.and_eq_true, Bool.not_eq_true'] at h
      cases hs
      · simp [codemodStmt, codemodExpr_fixpoint sc it h.1.1.2,
              codemodExpr_fixpoint (sc.shadowRead b) g h.1.2,
              codemodStmtList_fixpoint (sc.shadowRead b) bd h.2]
      · exact Bool.noConfusion h.1.1.1
    | .primedAssign x rhs _, h => by
      simp only [isV091CompliantStmt, Bool.and_eq_true, Bool.not_eq_true'] at h
      simp [codemodStmt, h.1.2, codemodExpr_fixpoint sc rhs h.2]
    | .dotPrimedAssign _ rhs _, h => by
      simp only [isV091CompliantStmt, Bool.and_eq_true] at h
      simp [codemodStmt, codemodExpr_fixpoint sc rhs h.2]
    | .mutCall x _ arg _, h => by
      simp only [isV091CompliantStmt, Bool.and_eq_true, Bool.not_eq_true'] at h
      simp [codemodStmt, h.1.2, codemodExpr_fixpoint sc arg h.2]
    | .dotMutCall _ _ arg _, h => by
      simp only [isV091CompliantStmt, Bool.and_eq_true] at h
      simp [codemodStmt, codemodExpr_fixpoint sc arg h.2]
    | .returnStmt v _, h => by
      simp only [isV091CompliantStmt, Bool.and_eq_true] at h
      simp [codemodStmt, codemodExpr_fixpoint sc v h.2]
    | .exprStmt e _, h => by
      simp only [isV091CompliantStmt, Bool.and_eq_true] at h
      simp [codemodStmt, codemodExpr_fixpoint sc e h.2]

  theorem codemodStmtList_fixpoint (sc : CodemodScope) :
      ∀ ss : SurfStmtList, isV091CompliantStmtList sc ss = true → codemodStmtList sc ss = ss
    | .nil, _ => rfl
    | .cons hd tl, h => by
      simp only [isV091CompliantStmtList, Bool.and_eq_true] at h
      simp [codemodStmtList, codemodStmt_fixpoint sc hd h.1,
            codemodStmtList_fixpoint (stmtNextScope sc hd) tl h.2]
end

/-- **Theorem 3 (`codemod_fixpoint_of_compliant`)**: Any program that is already `v0.9.1`-compliant
    is an exact fixpoint of `codemodProgram`. -/
theorem codemod_fixpoint_of_compliant (prog : SurfStmtList)
    (hcomp : isV091CompliantStmtList CodemodScope.empty prog = true) :
    codemodProgram prog = prog :=
  codemodStmtList_fixpoint CodemodScope.empty prog hcomp

/-! ============================================================================
    Section 5: Canonical Core AST, Erasure & Exact Erasure Invariance
    ============================================================================ -/

mutual
  /-- Canonical Core Expression AST:
      - Eliminates the syntactic distinction between bare `var x` (when `x ∈ dotReads`)
        and `dotVar x`, lowering both to `loopField x`.
      - Eliminates record field punning, lowering `{ x: }` to explicit `(x, coreExpr)`. -/
  inductive CoreExpr where
    | intLit       (n : Int)
    | boolLit      (b : Bool)
    | strLit       (s : String)
    | strInterp    (prefixStr : String) (expr : CoreExpr) (suffixStr : String)
    | localVar     (x : Var)
    | loopField    (x : Var)
    | add          (lhs rhs : CoreExpr)
    | lt           (lhs rhs : CoreExpr)
    | memberAccess (obj : CoreExpr) (field : Var)
    | recordLit    (fields : CoreFieldList)
    | withUpdate   (base : CoreExpr) (fields : CoreFieldList)
    | listLit      (elems : List Int)
    | taggedLit    (tag : TagId) (payload : CoreExpr)
    | mapLam       (xs : CoreExpr) (param : Var) (body : CoreExpr)
    | foldLam      (xs : CoreExpr) (init : CoreExpr) (accParam elemParam : Var) (body : CoreExpr)
    | ifThenElse   (cond thenE elseE : CoreExpr)
    | boundIf      (cond : CoreExpr) (thenB elseB : CoreStmtList)
    | boundFor     (binder : Var) (iter guard : CoreExpr) (body : CoreStmtList)
    | matchExpr    (scrut : CoreExpr) (tag : TagId) (patVar : Var) (matchArm defaultArm : CoreExpr)
    | loopExpr     (idxVar : Option Var) (inits : CoreLoopInitList) (cond : CoreExpr)
                   (body : CoreStmtList) (resultField : Var)
    deriving DecidableEq, Repr

  inductive CoreFieldList where
    | nil
    | cons (field : Var) (val : CoreExpr) (tl : CoreFieldList)
    deriving DecidableEq, Repr

  inductive CoreLoopInitList where
    | nil
    | cons (kind : LoopInitKind) (name : Var) (initExpr : CoreExpr) (tl : CoreLoopInitList)
    deriving DecidableEq, Repr

  /-- Canonical Core Statement AST:
      - Erases `hasSemi` completely (purely surface punctuation).
      - Resolves primed writes and mutating calls unambiguously to either
        `setLoopField`/`mutLoopField` (dotted loop fields) or `setPrivLoop`/`mutPrivLoop`. -/
  inductive CoreStmt where
    | letBind      (x : Var) (rhs : CoreExpr)
    | nonBoundIf   (cond : CoreExpr) (thenB elseB : CoreStmtList)
    | nonBoundFor  (binder : Var) (iter guard : CoreExpr) (body : CoreStmtList)
    | setLoopField (x : Var) (rhs : CoreExpr)
    | setPrivLoop  (x : Var) (rhs : CoreExpr)
    | mutLoopField (x : Var) (method : MethodId) (arg : CoreExpr)
    | mutPrivLoop  (x : Var) (method : MethodId) (arg : CoreExpr)
    | returnStmt   (val : CoreExpr)
    | exprStmt     (expr : CoreExpr)
    deriving DecidableEq, Repr

  inductive CoreStmtList where
    | nil
    | cons (hd : CoreStmt) (tl : CoreStmtList)
    deriving DecidableEq, Repr
end

mutual
  /-- Lowers a surface expression under scope `sc` to canonical `CoreExpr`. -/
  def eraseExpr (sc : CodemodScope) : SurfExpr → CoreExpr
    | .intLit n  => .intLit n
    | .boolLit b => .boolLit b
    | .strLit s  => .strLit s
    | .strInterp pre e suf => .strInterp pre (eraseExpr sc e) suf
    | .var x => if sc.hasRead x then .loopField x else .localVar x
    | .dotVar x => .loopField x
    | .add l r => .add (eraseExpr sc l) (eraseExpr sc r)
    | .lt l r  => .lt (eraseExpr sc l) (eraseExpr sc r)
    | .memberAccess o f => .memberAccess (eraseExpr sc o) f
    | .recordLit fs => .recordLit (eraseFields sc fs)
    | .withUpdate b fs => .withUpdate (eraseExpr sc b) (eraseFields sc fs)
    | .listLit xs => .listLit xs
    | .taggedLit tag p => .taggedLit tag (eraseExpr sc p)
    | .mapLam xs p bd => .mapLam (eraseExpr sc xs) p (eraseExpr (sc.shadowRead p) bd)
    | .foldLam xs init p1 p2 bd =>
      .foldLam (eraseExpr sc xs) (eraseExpr sc init) p1 p2
        (eraseExpr ((sc.shadowRead p1).shadowRead p2) bd)
    | .ifThenElse c t e =>
      .ifThenElse (eraseExpr sc c) (eraseExpr sc t) (eraseExpr sc e)
    | .boundIf c tb eb =>
      .boundIf (eraseExpr sc c) (eraseStmtList sc tb) (eraseStmtList sc eb)
    | .boundFor b it g bd =>
      let scBody := sc.shadowRead b
      .boundFor b (eraseExpr sc it) (eraseExpr scBody g) (eraseStmtList scBody bd)
    | .matchExpr scrut tag pv ma da =>
      .matchExpr (eraseExpr sc scrut) tag pv
        (eraseExpr (sc.shadowRead pv) ma) (eraseExpr sc da)
    | .loopExpr idx inits c bd resF =>
      let scBody := loopBodyScope sc idx inits
      .loopExpr idx (eraseLoopInits sc inits) (eraseExpr scBody c) (eraseStmtList scBody bd) resF

  def eraseFields (sc : CodemodScope) : SurfFieldList → CoreFieldList
    | .nil => .nil
    | .cons (.punField f) tl =>
      let v := if sc.hasRead f then CoreExpr.loopField f else CoreExpr.localVar f
      .cons f v (eraseFields sc tl)
    | .cons (.explicitField f v) tl =>
      .cons f (eraseExpr sc v) (eraseFields sc tl)

  def eraseLoopInits (sc : CodemodScope) : LoopInitList → CoreLoopInitList
    | .nil => .nil
    | .cons (.mk k name e) tl =>
      .cons k name (eraseExpr sc e) (eraseLoopInits sc tl)

  def eraseStmt (sc : CodemodScope) : SurfStmt → CoreStmt
    | .letBind x rhs _ => .letBind x (eraseExpr sc rhs)
    | .nonBoundIf c tb eb _ =>
      .nonBoundIf (eraseExpr sc c) (eraseStmtList sc tb) (eraseStmtList sc eb)
    | .nonBoundFor b it g bd _ =>
      let scBody := sc.shadowRead b
      .nonBoundFor b (eraseExpr sc it) (eraseExpr scBody g) (eraseStmtList scBody bd)
    | .primedAssign x rhs _ =>
      if sc.hasWrite x then .setLoopField x (eraseExpr sc rhs)
      else .setPrivLoop x (eraseExpr sc rhs)
    | .dotPrimedAssign x rhs _ => .setLoopField x (eraseExpr sc rhs)
    | .mutCall x m arg _ =>
      if sc.hasWrite x then .mutLoopField x m (eraseExpr sc arg)
      else .mutPrivLoop x m (eraseExpr sc arg)
    | .dotMutCall x m arg _ => .mutLoopField x m (eraseExpr sc arg)
    | .returnStmt v _ => .returnStmt (eraseExpr sc v)
    | .exprStmt e _ => .exprStmt (eraseExpr sc e)

  def eraseStmtList (sc : CodemodScope) : SurfStmtList → CoreStmtList
    | .nil => .nil
    | .cons hd tl => .cons (eraseStmt sc hd) (eraseStmtList (stmtNextScope sc hd) tl)
end

/-! ### Exact Core-AST Erasure Preservation (`erase (codemod p) = erase p`) -/

mutual
  theorem eraseExpr_codemod (sc : CodemodScope) :
      ∀ e : SurfExpr, eraseExpr sc (codemodExpr sc e) = eraseExpr sc e
    | .intLit _ | .boolLit _ | .strLit _ | .dotVar _ | .listLit _ => rfl
    | .strInterp _ e _ => by simp [codemodExpr, eraseExpr, eraseExpr_codemod sc e]
    | .var x => by
      simp only [codemodExpr]
      cases h : sc.hasRead x <;> simp [eraseExpr, h]
    | .add l r => by simp [codemodExpr, eraseExpr, eraseExpr_codemod sc l, eraseExpr_codemod sc r]
    | .lt l r => by simp [codemodExpr, eraseExpr, eraseExpr_codemod sc l, eraseExpr_codemod sc r]
    | .memberAccess o _ => by simp [codemodExpr, eraseExpr, eraseExpr_codemod sc o]
    | .recordLit fs => by simp [codemodExpr, eraseExpr, eraseFields_codemod sc fs]
    | .withUpdate b fs => by
      simp [codemodExpr, eraseExpr, eraseExpr_codemod sc b, eraseFields_codemod sc fs]
    | .taggedLit _ p => by simp [codemodExpr, eraseExpr, eraseExpr_codemod sc p]
    | .mapLam xs p bd => by
      simp [codemodExpr, eraseExpr, eraseExpr_codemod sc xs, eraseExpr_codemod (sc.shadowRead p) bd]
    | .foldLam xs init p1 p2 bd => by
      simp [codemodExpr, eraseExpr, eraseExpr_codemod sc xs, eraseExpr_codemod sc init,
            eraseExpr_codemod ((sc.shadowRead p1).shadowRead p2) bd]
    | .ifThenElse c t e => by
      simp [codemodExpr, eraseExpr, eraseExpr_codemod sc c,
            eraseExpr_codemod sc t, eraseExpr_codemod sc e]
    | .boundIf c tb eb => by
      simp [codemodExpr, eraseExpr, eraseExpr_codemod sc c,
            eraseStmtList_codemod sc tb, eraseStmtList_codemod sc eb]
    | .boundFor b it g bd => by
      simp [codemodExpr, eraseExpr, eraseExpr_codemod sc it,
            eraseExpr_codemod (sc.shadowRead b) g,
            eraseStmtList_codemod (sc.shadowRead b) bd]
    | .matchExpr scrut _ pv ma da => by
      simp [codemodExpr, eraseExpr, eraseExpr_codemod sc scrut,
            eraseExpr_codemod (sc.shadowRead pv) ma, eraseExpr_codemod sc da]
    | .loopExpr idx inits c bd _ => by
      simp [codemodExpr, eraseExpr, loopBodyScope_codemod, eraseLoopInits_codemod sc inits,
            eraseExpr_codemod (loopBodyScope sc idx inits) c,
            eraseStmtList_codemod (loopBodyScope sc idx inits) bd]

  theorem eraseFields_codemod (sc : CodemodScope) :
      ∀ fs : SurfFieldList, eraseFields sc (codemodFields sc fs) = eraseFields sc fs
    | .nil => rfl
    | .cons (.punField f) tl => by
      simp only [codemodFields, codemodField]
      cases h : sc.hasRead f <;> simp [eraseFields, eraseExpr, h, eraseFields_codemod sc tl]
    | .cons (.explicitField f v) tl => by
      simp [codemodFields, codemodField, eraseFields, eraseExpr_codemod sc v,
            eraseFields_codemod sc tl]

  theorem eraseLoopInits_codemod (sc : CodemodScope) :
      ∀ lis : LoopInitList, eraseLoopInits sc (codemodLoopInits sc lis) = eraseLoopInits sc lis
    | .nil => rfl
    | .cons (.mk k name e) tl => by
      simp [codemodLoopInits, codemodLoopInit, eraseLoopInits, eraseExpr_codemod sc e,
            eraseLoopInits_codemod sc tl]

  theorem eraseStmt_codemod (sc : CodemodScope) :
      ∀ s : SurfStmt, eraseStmt sc (codemodStmt sc s) = eraseStmt sc s
    | .letBind _ rhs _ => by simp [codemodStmt, eraseStmt, eraseExpr_codemod sc rhs]
    | .nonBoundIf c tb eb _ => by
      simp [codemodStmt, eraseStmt, eraseExpr_codemod sc c,
            eraseStmtList_codemod sc tb, eraseStmtList_codemod sc eb]
    | .nonBoundFor b it g bd _ => by
      simp [codemodStmt, eraseStmt, eraseExpr_codemod sc it,
            eraseExpr_codemod (sc.shadowRead b) g,
            eraseStmtList_codemod (sc.shadowRead b) bd]
    | .primedAssign x rhs _ => by
      simp only [codemodStmt]
      cases hw : sc.hasWrite x <;> simp [eraseStmt, hw, eraseExpr_codemod sc rhs]
    | .dotPrimedAssign _ rhs _ => by simp [codemodStmt, eraseStmt, eraseExpr_codemod sc rhs]
    | .mutCall x _ arg _ => by
      simp only [codemodStmt]
      cases hw : sc.hasWrite x <;> simp [eraseStmt, hw, eraseExpr_codemod sc arg]
    | .dotMutCall _ _ arg _ => by simp [codemodStmt, eraseStmt, eraseExpr_codemod sc arg]
    | .returnStmt v _ => by simp [codemodStmt, eraseStmt, eraseExpr_codemod sc v]
    | .exprStmt e _ => by simp [codemodStmt, eraseStmt, eraseExpr_codemod sc e]

  theorem eraseStmtList_codemod (sc : CodemodScope) :
      ∀ ss : SurfStmtList, eraseStmtList sc (codemodStmtList sc ss) = eraseStmtList sc ss
    | .nil => rfl
    | .cons hd tl => by
      simp [codemodStmtList, eraseStmtList, stmtNextScope_codemod,
            eraseStmt_codemod sc hd, eraseStmtList_codemod (stmtNextScope sc hd) tl]
end

/-- **Theorem 4 (`erase_codemod_eq`)**: The pre-`v0.9.1` codemod preserves the canonical
    semantic Core AST identically for EVERY program. -/
theorem erase_codemod_eq (prog : SurfStmtList) :
    eraseStmtList CodemodScope.empty (codemodProgram prog) =
      eraseStmtList CodemodScope.empty prog :=
  eraseStmtList_codemod CodemodScope.empty prog

/-! ============================================================================
    Section 6: First-Order Runtime Values, Environments & Big-Step Semantics
    ============================================================================ -/

/-- First-order runtime values for Zed expressions. -/
inductive Val where
  | vUnit
  | vInt    (n : Int)
  | vBool   (b : Bool)
  | vStr    (s : String)
  | vList   (xs : List Int)
  | vRecord (fields : List (Var × Int))
  | vTagged (tag : TagId) (payload : Int)
  deriving DecidableEq, Repr

/-- Evaluation / strict-grammar errors. -/
inductive EvalErr where
  | outOfFuel
  | unboundVar (x : Var)
  | unboundLoopField (x : Var)
  | typeMismatch
  | eSynEmptyStmt
  | eSynMissingSemi
  | eSynUndottedFieldRef (x : Var)
  deriving DecidableEq, Repr

instance [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .error e1, .error e2 =>
    if h : e1 = e2 then isTrue (congrArg Except.error h)
    else isFalse (fun hc => h (Except.error.inj hc))
  | .ok a1, .ok a2 =>
    if h : a1 = a2 then isTrue (congrArg Except.ok h)
    else isFalse (fun hc => h (Except.ok.inj hc))
  | .error _, .ok _ => isFalse (fun hc => by cases hc)
  | .ok _, .error _ => isFalse (fun hc => by cases hc)

abbrev ValEnv := List (Var × Val)

def envLookup (env : ValEnv) (x : Var) : Option Val :=
  match env with
  | [] => none
  | (k, v) :: tl => if k == x then some v else envLookup tl x

def envSet (env : ValEnv) (x : Var) (v : Val) : ValEnv :=
  (x, v) :: env

def recFieldLookup (fs : List (Var × Int)) (f : Var) : Option Int :=
  match fs with
  | [] => none
  | (k, v) :: tl => if k == f then some v else recFieldLookup tl f

def recFieldMerge (base updates : List (Var × Int)) : List (Var × Int) :=
  updates ++ base

/-- Runtime state for an executing block/loop:
    - `locals`: lexical variable bindings
    - `dotCurr` / `dotNext`: current & next-iteration values of `initial .acc` fields
    - `privNext`: next-iteration updates of private non-dotted `initial tmp` loop variables -/
structure ExecState where
  locals   : ValEnv
  dotCurr  : ValEnv
  dotNext  : ValEnv
  privNext : ValEnv
  deriving DecidableEq, Repr

def ExecState.empty : ExecState := ⟨[], [], [], []⟩

/-- Result of executing a statement list: either normal completion with `(lastVal, state')`
    or early `return val`. -/
inductive StmtOutcome where
  | normal (val : Val) (st : ExecState)
  | ret    (val : Val)
  deriving DecidableEq, Repr

def valToStr : Val → String
  | .vUnit       => "()"
  | .vInt n      => toString n
  | .vBool b     => toString b
  | .vStr s      => s
  | .vList xs    => toString xs
  | .vRecord _   => "{...}"
  | .vTagged t n => s!"#{t}({n})"

def valAsInt : Val → Except EvalErr Int
  | .vInt n => .ok n
  | _       => .error .typeMismatch

def valAsBool : Val → Except EvalErr Bool
  | .vBool b => .ok b
  | _        => .error .typeMismatch

def valAsList : Val → Except EvalErr (List Int)
  | .vList xs => .ok xs
  | _         => .error .typeMismatch

def applyMutMethod (m : MethodId) (recv arg : Val) : Except EvalErr Val :=
  if m == METHOD_PUSH then
    match recv, arg with
    | .vList xs, .vInt n => .ok (.vList (xs ++ [n]))
    | _, _               => .error .typeMismatch
  else
    .error .typeMismatch

/-- Overlay `updates` onto `base` for next-iteration loop state transition. -/
def commitLoopUpdates (base updates : ValEnv) : ValEnv :=
  updates ++ base

/-! ### 6.1 Canonical Core Big-Step Evaluator (`evalCore`) -/

mutual
  def evalCoreExpr (fuel : Nat) (st : ExecState) (e : CoreExpr) : Except EvalErr Val :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match e with
      | .intLit n  => .ok (.vInt n)
      | .boolLit b => .ok (.vBool b)
      | .strLit s  => .ok (.vStr s)
      | .strInterp pre inner suf => do
        let v ← evalCoreExpr k st inner
        .ok (.vStr (pre ++ valToStr v ++ suf))
      | .localVar x =>
        match envLookup st.locals x with
        | some v => .ok v
        | none   => .error (.unboundVar x)
      | .loopField x =>
        match envLookup st.dotCurr x with
        | some v => .ok v
        | none   => .error (.unboundLoopField x)
      | .add l r => do
        let vl ← evalCoreExpr k st l
        let vr ← evalCoreExpr k st r
        let nl ← valAsInt vl
        let nr ← valAsInt vr
        .ok (.vInt (nl + nr))
      | .lt l r => do
        let vl ← evalCoreExpr k st l
        let vr ← evalCoreExpr k st r
        let nl ← valAsInt vl
        let nr ← valAsInt vr
        .ok (.vBool (nl < nr))
      | .memberAccess obj f => do
        let vo ← evalCoreExpr k st obj
        match vo with
        | .vRecord fs =>
          match recFieldLookup fs f with
          | some n => .ok (.vInt n)
          | none   => .error .typeMismatch
        | _ => .error .typeMismatch
      | .recordLit fs => do
        let rfs ← evalCoreFields k st fs
        .ok (.vRecord rfs)
      | .withUpdate base fs => do
        let vb ← evalCoreExpr k st base
        match vb with
        | .vRecord bfs => do
          let ufs ← evalCoreFields k st fs
          .ok (.vRecord (recFieldMerge bfs ufs))
        | _ => .error .typeMismatch
      | .listLit xs => .ok (.vList xs)
      | .taggedLit tag p => do
        let vp ← evalCoreExpr k st p
        let np ← valAsInt vp
        .ok (.vTagged tag np)
      | .mapLam xs p body => do
        let vxs ← evalCoreExpr k st xs
        let elems ← valAsList vxs
        let mapped ← evalCoreMapList k st p body elems
        .ok (.vList mapped)
      | .foldLam xs init p1 p2 body => do
        let vxs ← evalCoreExpr k st xs
        let elems ← valAsList vxs
        let vinit ← evalCoreExpr k st init
        let acc0 ← valAsInt vinit
        let res ← evalCoreFoldList k st p1 p2 body acc0 elems
        .ok (.vInt res)
      | .ifThenElse c t e => do
        let vc ← evalCoreExpr k st c
        let b ← valAsBool vc
        if b then evalCoreExpr k st t else evalCoreExpr k st e
      | .boundIf c tb eb => do
        let vc ← evalCoreExpr k st c
        let b ← valAsBool vc
        let out ← evalCoreStmtList k st (if b then tb else eb)
        match out with
        | .normal v _ => .ok v
        | .ret v      => .ok v
      | .boundFor binder iter guard body => do
        let vit ← evalCoreExpr k st iter
        let elems ← valAsList vit
        let out ← evalCoreForList k st binder guard body elems
        .ok (.vList out)
      | .matchExpr scrut tag pv mArm dArm => do
        let vs ← evalCoreExpr k st scrut
        match vs with
        | .vTagged t n =>
          if t == tag then
            evalCoreExpr k { st with locals := envSet st.locals pv (.vInt n) } mArm
          else
            evalCoreExpr k st dArm
        | _ => evalCoreExpr k st dArm
      | .loopExpr idx inits cond body resF => do
        let (dots, nondots) ← evalCoreLoopInits k st inits
        let stLoop : ExecState := {
          locals   := nondots ++ st.locals,
          dotCurr  := dots ++ st.dotCurr,
          dotNext  := [],
          privNext := []
        }
        let finalDot ← evalCoreLoopIter k stLoop idx 0 cond body
        match envLookup finalDot resF with
        | some v => .ok v
        | none   => .error (.unboundLoopField resF)

  termination_by structural fuel

  def evalCoreFields (fuel : Nat) (st : ExecState) (fs : CoreFieldList) :
      Except EvalErr (List (Var × Int)) :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match fs with
      | .nil => .ok []
      | .cons f e tl => do
        let v ← evalCoreExpr k st e
        let n ← valAsInt v
        let rest ← evalCoreFields k st tl
        .ok ((f, n) :: rest)

  termination_by structural fuel

  def evalCoreMapList (fuel : Nat) (st : ExecState) (p : Var) (body : CoreExpr)
      (elems : List Int) : Except EvalErr (List Int) :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match elems with
      | [] => .ok []
      | x :: tl => do
        let v ← evalCoreExpr k { st with locals := envSet st.locals p (.vInt x) } body
        let n ← valAsInt v
        let rest ← evalCoreMapList k st p body tl
        .ok (n :: rest)

  termination_by structural fuel

  def evalCoreFoldList (fuel : Nat) (st : ExecState) (p1 p2 : Var) (body : CoreExpr)
      (acc : Int) (elems : List Int) : Except EvalErr Int :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match elems with
      | [] => .ok acc
      | x :: tl => do
        let loc1 := envSet (envSet st.locals p1 (.vInt acc)) p2 (.vInt x)
        let v ← evalCoreExpr k { st with locals := loc1 } body
        let acc' ← valAsInt v
        evalCoreFoldList k st p1 p2 body acc' tl

  termination_by structural fuel

  def evalCoreForList (fuel : Nat) (st : ExecState) (binder : Var)
      (guard : CoreExpr) (body : CoreStmtList) (elems : List Int) : Except EvalErr (List Int) :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match elems with
      | [] => .ok []
      | x :: tl => do
        let stIter := { st with locals := envSet st.locals binder (.vInt x) }
        let vg ← evalCoreExpr k stIter guard
        let keep ← valAsBool vg
        if keep then
          let out ← evalCoreStmtList k stIter body
          match out with
          | .normal v _ | .ret v => do
            let n ← valAsInt v
            let rest ← evalCoreForList k st binder guard body tl
            .ok (n :: rest)
        else
          evalCoreForList k st binder guard body tl

  termination_by structural fuel

  def evalCoreLoopInits (fuel : Nat) (st : ExecState) (inits : CoreLoopInitList) :
      Except EvalErr (ValEnv × ValEnv) :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match inits with
      | .nil => .ok ([], [])
      | .cons .dotted name e tl => do
        let v ← evalCoreExpr k st e
        let (dots, nondots) ← evalCoreLoopInits k st tl
        .ok ((name, v) :: dots, nondots)
      | .cons .nonDotted name e tl => do
        let v ← evalCoreExpr k st e
        let (dots, nondots) ← evalCoreLoopInits k st tl
        .ok (dots, (name, v) :: nondots)

  termination_by structural fuel

  def evalCoreLoopIter (fuel : Nat) (st : ExecState) (idx : Option Var) (iter : Int)
      (cond : CoreExpr) (body : CoreStmtList) : Except EvalErr ValEnv :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 => do
      let stWithIdx := match idx with
        | some iv => { st with locals := envSet st.locals iv (.vInt iter) }
        | none    => st
      let vc ← evalCoreExpr k stWithIdx cond
      let cont ← valAsBool vc
      if !cont then
        .ok stWithIdx.dotCurr
      else
        let out ← evalCoreStmtList k stWithIdx body
        match out with
        | .ret _ => .ok stWithIdx.dotCurr
        | .normal _ st' =>
          let nextSt : ExecState := {
            locals   := commitLoopUpdates st.locals st'.privNext,
            dotCurr  := commitLoopUpdates st.dotCurr st'.dotNext,
            dotNext  := [],
            privNext := []
          }
          evalCoreLoopIter k nextSt idx (iter + 1) cond body

  termination_by structural fuel

  def evalCoreNonBoundFor (fuel : Nat) (st : ExecState) (binder : Var)
      (guard : CoreExpr) (body : CoreStmtList) (elems : List Int) : Except EvalErr StmtOutcome :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match elems with
      | [] => .ok (.normal .vUnit st)
      | x :: tl => do
        let stIter := { st with locals := envSet st.locals binder (.vInt x) }
        let vg ← evalCoreExpr k stIter guard
        let keep ← valAsBool vg
        if keep then
          let out ← evalCoreStmtList k stIter body
          match out with
          | .ret v => .ok (.ret v)
          | .normal _ st' =>
            let stNext := { st with dotNext := st'.dotNext, privNext := st'.privNext }
            evalCoreNonBoundFor k stNext binder guard body tl
        else
          evalCoreNonBoundFor k st binder guard body tl

  termination_by structural fuel

  def evalCoreStmt (fuel : Nat) (st : ExecState) (s : CoreStmt) : Except EvalErr StmtOutcome :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match s with
      | .letBind x rhs => do
        let v ← evalCoreExpr k st rhs
        .ok (.normal .vUnit { st with locals := envSet st.locals x v })
      | .nonBoundIf c tb eb => do
        let vc ← evalCoreExpr k st c
        let b ← valAsBool vc
        let out ← evalCoreStmtList k st (if b then tb else eb)
        match out with
        | .ret v => .ok (.ret v)
        | .normal _ st' =>
          .ok (.normal .vUnit { st with dotNext := st'.dotNext, privNext := st'.privNext })
      | .nonBoundFor binder iter guard body => do
        let vit ← evalCoreExpr k st iter
        let elems ← valAsList vit
        evalCoreNonBoundFor k st binder guard body elems
      | .setLoopField x rhs => do
        let v ← evalCoreExpr k st rhs
        .ok (.normal .vUnit { st with dotNext := envSet st.dotNext x v })
      | .setPrivLoop x rhs => do
        let v ← evalCoreExpr k st rhs
        .ok (.normal .vUnit { st with privNext := envSet st.privNext x v })
      | .mutLoopField x m arg => do
        let recv ← match envLookup st.dotCurr x with
          | some v => .ok v
          | none   => .error (.unboundLoopField x)
        let va ← evalCoreExpr k st arg
        let v' ← applyMutMethod m recv va
        .ok (.normal .vUnit { st with dotNext := envSet st.dotNext x v' })
      | .mutPrivLoop x m arg => do
        let recv ← match envLookup st.locals x with
          | some v => .ok v
          | none   => .error (.unboundVar x)
        let va ← evalCoreExpr k st arg
        let v' ← applyMutMethod m recv va
        .ok (.normal .vUnit { st with privNext := envSet st.privNext x v' })
      | .returnStmt v => do
        let rv ← evalCoreExpr k st v
        .ok (.ret rv)
      | .exprStmt e => do
        let v ← evalCoreExpr k st e
        .ok (.normal v st)

  termination_by structural fuel

  def evalCoreStmtList (fuel : Nat) (st : ExecState) (ss : CoreStmtList) :
      Except EvalErr StmtOutcome :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match ss with
      | .nil => .ok (.normal .vUnit st)
      | .cons hd tl => do
        let out ← evalCoreStmt k st hd
        match out with
        | .ret v => .ok (.ret v)
        | .normal v st' =>
          match tl with
          | .nil => .ok (.normal v st')
          | .cons _ _ => evalCoreStmtList k st' tl
  termination_by structural fuel
end

/-! ### 6.2 Legacy Pre-`v0.9.1` Surface Big-Step Evaluator (`evalLegacy`) -/

mutual
  /-- Legacy evaluator: accepts optional `;` on non-bound `if`/`for`, requires `;` on all other
      statements, and resolves bare `var x`, `primedAssign x`, `mutCall x`, and `punField x`
      using `sc : CodemodScope` (matching pre-`v0.9.1` Zed semantics). -/
  def evalLegacyExpr (fuel : Nat) (sc : CodemodScope) (st : ExecState)
      (e : SurfExpr) : Except EvalErr Val :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match e with
      | .intLit n  => .ok (.vInt n)
      | .boolLit b => .ok (.vBool b)
      | .strLit s  => .ok (.vStr s)
      | .strInterp pre inner suf => do
        let v ← evalLegacyExpr k sc st inner
        .ok (.vStr (pre ++ valToStr v ++ suf))
      | .var x =>
        if sc.hasRead x then
          match envLookup st.dotCurr x with
          | some v => .ok v
          | none   => .error (.unboundLoopField x)
        else
          match envLookup st.locals x with
          | some v => .ok v
          | none   => .error (.unboundVar x)
      | .dotVar x =>
        match envLookup st.dotCurr x with
        | some v => .ok v
        | none   => .error (.unboundLoopField x)
      | .add l r => do
        let vl ← evalLegacyExpr k sc st l
        let vr ← evalLegacyExpr k sc st r
        let nl ← valAsInt vl
        let nr ← valAsInt vr
        .ok (.vInt (nl + nr))
      | .lt l r => do
        let vl ← evalLegacyExpr k sc st l
        let vr ← evalLegacyExpr k sc st r
        let nl ← valAsInt vl
        let nr ← valAsInt vr
        .ok (.vBool (nl < nr))
      | .memberAccess obj f => do
        let vo ← evalLegacyExpr k sc st obj
        match vo with
        | .vRecord fs =>
          match recFieldLookup fs f with
          | some n => .ok (.vInt n)
          | none   => .error .typeMismatch
        | _ => .error .typeMismatch
      | .recordLit fs => do
        let rfs ← evalLegacyFields k sc st fs
        .ok (.vRecord rfs)
      | .withUpdate base fs => do
        let vb ← evalLegacyExpr k sc st base
        match vb with
        | .vRecord bfs => do
          let ufs ← evalLegacyFields k sc st fs
          .ok (.vRecord (recFieldMerge bfs ufs))
        | _ => .error .typeMismatch
      | .listLit xs => .ok (.vList xs)
      | .taggedLit tag p => do
        let vp ← evalLegacyExpr k sc st p
        let np ← valAsInt vp
        .ok (.vTagged tag np)
      | .mapLam xs p body => do
        let vxs ← evalLegacyExpr k sc st xs
        let elems ← valAsList vxs
        let mapped ← evalLegacyMapList k (sc.shadowRead p) st p body elems
        .ok (.vList mapped)
      | .foldLam xs init p1 p2 body => do
        let vxs ← evalLegacyExpr k sc st xs
        let elems ← valAsList vxs
        let vinit ← evalLegacyExpr k sc st init
        let acc0 ← valAsInt vinit
        let res ← evalLegacyFoldList k ((sc.shadowRead p1).shadowRead p2) st p1 p2 body acc0 elems
        .ok (.vInt res)
      | .ifThenElse c t e => do
        let vc ← evalLegacyExpr k sc st c
        let b ← valAsBool vc
        if b then evalLegacyExpr k sc st t else evalLegacyExpr k sc st e
      | .boundIf c tb eb => do
        let vc ← evalLegacyExpr k sc st c
        let b ← valAsBool vc
        let out ← evalLegacyStmtList k sc st (if b then tb else eb)
        match out with
        | .normal v _ => .ok v
        | .ret v      => .ok v
      | .boundFor binder iter guard body => do
        let vit ← evalLegacyExpr k sc st iter
        let elems ← valAsList vit
        let out ← evalLegacyForList k (sc.shadowRead binder) st binder guard body elems
        .ok (.vList out)
      | .matchExpr scrut tag pv mArm dArm => do
        let vs ← evalLegacyExpr k sc st scrut
        match vs with
        | .vTagged t n =>
          if t == tag then
            evalLegacyExpr k (sc.shadowRead pv)
              { st with locals := envSet st.locals pv (.vInt n) } mArm
          else
            evalLegacyExpr k sc st dArm
        | _ => evalLegacyExpr k sc st dArm
      | .loopExpr idx inits cond body resF => do
        let (dots, nondots) ← evalLegacyLoopInits k sc st inits
        let scBody := loopBodyScope sc idx inits
        let stLoop : ExecState := {
          locals   := nondots ++ st.locals,
          dotCurr  := dots ++ st.dotCurr,
          dotNext  := [],
          privNext := []
        }
        let finalDot ← evalLegacyLoopIter k scBody stLoop idx 0 cond body
        match envLookup finalDot resF with
        | some v => .ok v
        | none   => .error (.unboundLoopField resF)

  termination_by structural fuel

  def evalLegacyFields (fuel : Nat) (sc : CodemodScope) (st : ExecState) (fs : SurfFieldList) :
      Except EvalErr (List (Var × Int)) :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match fs with
      | .nil => .ok []
      | .cons (.punField f) tl => do
        let v ← evalLegacyExpr k sc st (.var f)
        let n ← valAsInt v
        let rest ← evalLegacyFields k sc st tl
        .ok ((f, n) :: rest)
      | .cons (.explicitField f e) tl => do
        let v ← evalLegacyExpr k sc st e
        let n ← valAsInt v
        let rest ← evalLegacyFields k sc st tl
        .ok ((f, n) :: rest)

  termination_by structural fuel

  def evalLegacyMapList (fuel : Nat) (scBody : CodemodScope) (st : ExecState)
      (p : Var) (body : SurfExpr) (elems : List Int) : Except EvalErr (List Int) :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match elems with
      | [] => .ok []
      | x :: tl => do
        let v ← evalLegacyExpr k scBody { st with locals := envSet st.locals p (.vInt x) } body
        let n ← valAsInt v
        let rest ← evalLegacyMapList k scBody st p body tl
        .ok (n :: rest)

  termination_by structural fuel

  def evalLegacyFoldList (fuel : Nat) (scBody : CodemodScope) (st : ExecState)
      (p1 p2 : Var) (body : SurfExpr) (acc : Int) (elems : List Int) : Except EvalErr Int :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match elems with
      | [] => .ok acc
      | x :: tl => do
        let loc1 := envSet (envSet st.locals p1 (.vInt acc)) p2 (.vInt x)
        let v ← evalLegacyExpr k scBody { st with locals := loc1 } body
        let acc' ← valAsInt v
        evalLegacyFoldList k scBody st p1 p2 body acc' tl

  termination_by structural fuel

  def evalLegacyForList (fuel : Nat) (scBody : CodemodScope) (st : ExecState) (binder : Var)
      (guard : SurfExpr) (body : SurfStmtList) (elems : List Int) : Except EvalErr (List Int) :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match elems with
      | [] => .ok []
      | x :: tl => do
        let stIter := { st with locals := envSet st.locals binder (.vInt x) }
        let vg ← evalLegacyExpr k scBody stIter guard
        let keep ← valAsBool vg
        if keep then
          let out ← evalLegacyStmtList k scBody stIter body
          match out with
          | .normal v _ | .ret v => do
            let n ← valAsInt v
            let rest ← evalLegacyForList k scBody st binder guard body tl
            .ok (n :: rest)
        else
          evalLegacyForList k scBody st binder guard body tl

  termination_by structural fuel

  def evalLegacyLoopInits (fuel : Nat) (sc : CodemodScope) (st : ExecState)
      (inits : LoopInitList) : Except EvalErr (ValEnv × ValEnv) :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match inits with
      | .nil => .ok ([], [])
      | .cons (.mk .dotted name e) tl => do
        let v ← evalLegacyExpr k sc st e
        let (dots, nondots) ← evalLegacyLoopInits k sc st tl
        .ok ((name, v) :: dots, nondots)
      | .cons (.mk .nonDotted name e) tl => do
        let v ← evalLegacyExpr k sc st e
        let (dots, nondots) ← evalLegacyLoopInits k sc st tl
        .ok (dots, (name, v) :: nondots)

  termination_by structural fuel

  def evalLegacyLoopIter (fuel : Nat) (scBody : CodemodScope) (st : ExecState)
      (idx : Option Var) (iter : Int) (cond : SurfExpr)
      (body : SurfStmtList) : Except EvalErr ValEnv :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 => do
      let stWithIdx := match idx with
        | some iv => { st with locals := envSet st.locals iv (.vInt iter) }
        | none    => st
      let vc ← evalLegacyExpr k scBody stWithIdx cond
      let cont ← valAsBool vc
      if !cont then
        .ok stWithIdx.dotCurr
      else
        let out ← evalLegacyStmtList k scBody stWithIdx body
        match out with
        | .ret _ => .ok stWithIdx.dotCurr
        | .normal _ st' =>
          let nextSt : ExecState := {
            locals   := commitLoopUpdates st.locals st'.privNext,
            dotCurr  := commitLoopUpdates st.dotCurr st'.dotNext,
            dotNext  := [],
            privNext := []
          }
          evalLegacyLoopIter k scBody nextSt idx (iter + 1) cond body

  termination_by structural fuel

  def evalLegacyNonBoundFor (fuel : Nat) (scBody : CodemodScope) (st : ExecState) (binder : Var)
      (guard : SurfExpr) (body : SurfStmtList) (elems : List Int) : Except EvalErr StmtOutcome :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match elems with
      | [] => .ok (.normal .vUnit st)
      | x :: tl => do
        let stIter := { st with locals := envSet st.locals binder (.vInt x) }
        let vg ← evalLegacyExpr k scBody stIter guard
        let keep ← valAsBool vg
        if keep then
          let out ← evalLegacyStmtList k scBody stIter body
          match out with
          | .ret v => .ok (.ret v)
          | .normal _ st' =>
            let stNext := { st with dotNext := st'.dotNext, privNext := st'.privNext }
            evalLegacyNonBoundFor k scBody stNext binder guard body tl
        else
          evalLegacyNonBoundFor k scBody st binder guard body tl

  termination_by structural fuel

  def evalLegacyStmt (fuel : Nat) (sc : CodemodScope) (st : ExecState)
      (s : SurfStmt) : Except EvalErr StmtOutcome :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match s with
      | .letBind x rhs hs =>
        if !hs then .error .eSynMissingSemi
        else do
          let v ← evalLegacyExpr k sc st rhs
          .ok (.normal .vUnit { st with locals := envSet st.locals x v })
      | .nonBoundIf c tb eb _ => do
        let vc ← evalLegacyExpr k sc st c
        let b ← valAsBool vc
        let out ← evalLegacyStmtList k sc st (if b then tb else eb)
        match out with
        | .ret v => .ok (.ret v)
        | .normal _ st' =>
          .ok (.normal .vUnit { st with dotNext := st'.dotNext, privNext := st'.privNext })
      | .nonBoundFor binder iter guard body _ => do
        let vit ← evalLegacyExpr k sc st iter
        let elems ← valAsList vit
        evalLegacyNonBoundFor k (sc.shadowRead binder) st binder guard body elems
      | .primedAssign x rhs hs =>
        if !hs then .error .eSynMissingSemi
        else do
          let v ← evalLegacyExpr k sc st rhs
          if sc.hasWrite x then
            .ok (.normal .vUnit { st with dotNext := envSet st.dotNext x v })
          else
            .ok (.normal .vUnit { st with privNext := envSet st.privNext x v })
      | .dotPrimedAssign x rhs hs =>
        if !hs then .error .eSynMissingSemi
        else do
          let v ← evalLegacyExpr k sc st rhs
          .ok (.normal .vUnit { st with dotNext := envSet st.dotNext x v })
      | .mutCall x m arg hs =>
        if !hs then .error .eSynMissingSemi
        else if sc.hasWrite x then do
          let recv ← match envLookup st.dotCurr x with
            | some v => .ok v
            | none   => .error (.unboundLoopField x)
          let va ← evalLegacyExpr k sc st arg
          let v' ← applyMutMethod m recv va
          .ok (.normal .vUnit { st with dotNext := envSet st.dotNext x v' })
        else do
          let recv ← match envLookup st.locals x with
            | some v => .ok v
            | none   => .error (.unboundVar x)
          let va ← evalLegacyExpr k sc st arg
          let v' ← applyMutMethod m recv va
          .ok (.normal .vUnit { st with privNext := envSet st.privNext x v' })
      | .dotMutCall x m arg hs =>
        if !hs then .error .eSynMissingSemi
        else do
          let recv ← match envLookup st.dotCurr x with
            | some v => .ok v
            | none   => .error (.unboundLoopField x)
          let va ← evalLegacyExpr k sc st arg
          let v' ← applyMutMethod m recv va
          .ok (.normal .vUnit { st with dotNext := envSet st.dotNext x v' })
      | .returnStmt v hs =>
        if !hs then .error .eSynMissingSemi
        else do
          let rv ← evalLegacyExpr k sc st v
          .ok (.ret rv)
      | .exprStmt e hs =>
        if !hs then .error .eSynMissingSemi
        else do
          let v ← evalLegacyExpr k sc st e
          .ok (.normal v st)

  termination_by structural fuel

  def evalLegacyStmtList (fuel : Nat) (sc : CodemodScope) (st : ExecState)
      (ss : SurfStmtList) : Except EvalErr StmtOutcome :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match ss with
      | .nil => .ok (.normal .vUnit st)
      | .cons hd tl => do
        let out ← evalLegacyStmt k sc st hd
        match out with
        | .ret v => .ok (.ret v)
        | .normal v st' =>
          match tl with
          | .nil => .ok (.normal v st')
          | .cons _ _ => evalLegacyStmtList k (stmtNextScope sc hd) st' tl
  termination_by structural fuel
end

/-! ### 6.3 Strict `v0.9.1` Surface Big-Step Evaluator (`evalV091`) -/

mutual
  /-- Strict `v0.9.1` evaluator:
      - Rejects `hasSemi = true` on non-bound `if`/`for` with `.eSynEmptyStmt` (`E_SYN_EMPTY_STMT`).
      - Rejects `hasSemi = false` on all other statements with `.eSynMissingSemi` (`E_SYN_MISSING_SEMI`).
      - Rejects bare `var x`, `punField x`, `primedAssign x`, and `mutCall x` when `x` is an
        active loop dot-field with `.eSynUndottedFieldRef x` (`E_SYN_UNDOTTED_FIELD_REF`). -/
  def evalV091Expr (fuel : Nat) (sc : CodemodScope) (st : ExecState)
      (e : SurfExpr) : Except EvalErr Val :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match e with
      | .intLit n  => .ok (.vInt n)
      | .boolLit b => .ok (.vBool b)
      | .strLit s  => .ok (.vStr s)
      | .strInterp pre inner suf => do
        let v ← evalV091Expr k sc st inner
        .ok (.vStr (pre ++ valToStr v ++ suf))
      | .var x =>
        if sc.hasRead x then
          .error (.eSynUndottedFieldRef x)
        else
          match envLookup st.locals x with
          | some v => .ok v
          | none   => .error (.unboundVar x)
      | .dotVar x =>
        match envLookup st.dotCurr x with
        | some v => .ok v
        | none   => .error (.unboundLoopField x)
      | .add l r => do
        let vl ← evalV091Expr k sc st l
        let vr ← evalV091Expr k sc st r
        let nl ← valAsInt vl
        let nr ← valAsInt vr
        .ok (.vInt (nl + nr))
      | .lt l r => do
        let vl ← evalV091Expr k sc st l
        let vr ← evalV091Expr k sc st r
        let nl ← valAsInt vl
        let nr ← valAsInt vr
        .ok (.vBool (nl < nr))
      | .memberAccess obj f => do
        let vo ← evalV091Expr k sc st obj
        match vo with
        | .vRecord fs =>
          match recFieldLookup fs f with
          | some n => .ok (.vInt n)
          | none   => .error .typeMismatch
        | _ => .error .typeMismatch
      | .recordLit fs => do
        let rfs ← evalV091Fields k sc st fs
        .ok (.vRecord rfs)
      | .withUpdate base fs => do
        let vb ← evalV091Expr k sc st base
        match vb with
        | .vRecord bfs => do
          let ufs ← evalV091Fields k sc st fs
          .ok (.vRecord (recFieldMerge bfs ufs))
        | _ => .error .typeMismatch
      | .listLit xs => .ok (.vList xs)
      | .taggedLit tag p => do
        let vp ← evalV091Expr k sc st p
        let np ← valAsInt vp
        .ok (.vTagged tag np)
      | .mapLam xs p body => do
        let vxs ← evalV091Expr k sc st xs
        let elems ← valAsList vxs
        let mapped ← evalV091MapList k (sc.shadowRead p) st p body elems
        .ok (.vList mapped)
      | .foldLam xs init p1 p2 body => do
        let vxs ← evalV091Expr k sc st xs
        let elems ← valAsList vxs
        let vinit ← evalV091Expr k sc st init
        let acc0 ← valAsInt vinit
        let res ← evalV091FoldList k ((sc.shadowRead p1).shadowRead p2) st p1 p2 body acc0 elems
        .ok (.vInt res)
      | .ifThenElse c t e => do
        let vc ← evalV091Expr k sc st c
        let b ← valAsBool vc
        if b then evalV091Expr k sc st t else evalV091Expr k sc st e
      | .boundIf c tb eb => do
        let vc ← evalV091Expr k sc st c
        let b ← valAsBool vc
        let out ← evalV091StmtList k sc st (if b then tb else eb)
        match out with
        | .normal v _ => .ok v
        | .ret v      => .ok v
      | .boundFor binder iter guard body => do
        let vit ← evalV091Expr k sc st iter
        let elems ← valAsList vit
        let out ← evalV091ForList k (sc.shadowRead binder) st binder guard body elems
        .ok (.vList out)
      | .matchExpr scrut tag pv mArm dArm => do
        let vs ← evalV091Expr k sc st scrut
        match vs with
        | .vTagged t n =>
          if t == tag then
            evalV091Expr k (sc.shadowRead pv)
              { st with locals := envSet st.locals pv (.vInt n) } mArm
          else
            evalV091Expr k sc st dArm
        | _ => evalV091Expr k sc st dArm
      | .loopExpr idx inits cond body resF => do
        let (dots, nondots) ← evalV091LoopInits k sc st inits
        let scBody := loopBodyScope sc idx inits
        let stLoop : ExecState := {
          locals   := nondots ++ st.locals,
          dotCurr  := dots ++ st.dotCurr,
          dotNext  := [],
          privNext := []
        }
        let finalDot ← evalV091LoopIter k scBody stLoop idx 0 cond body
        match envLookup finalDot resF with
        | some v => .ok v
        | none   => .error (.unboundLoopField resF)

  termination_by structural fuel

  def evalV091Fields (fuel : Nat) (sc : CodemodScope) (st : ExecState) (fs : SurfFieldList) :
      Except EvalErr (List (Var × Int)) :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match fs with
      | .nil => .ok []
      | .cons (.punField f) tl =>
        if sc.hasRead f then
          .error (.eSynUndottedFieldRef f)
        else do
          let v ← evalV091Expr k sc st (.var f)
          let n ← valAsInt v
          let rest ← evalV091Fields k sc st tl
          .ok ((f, n) :: rest)
      | .cons (.explicitField f e) tl => do
        let v ← evalV091Expr k sc st e
        let n ← valAsInt v
        let rest ← evalV091Fields k sc st tl
        .ok ((f, n) :: rest)

  termination_by structural fuel

  def evalV091MapList (fuel : Nat) (scBody : CodemodScope) (st : ExecState)
      (p : Var) (body : SurfExpr) (elems : List Int) : Except EvalErr (List Int) :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match elems with
      | [] => .ok []
      | x :: tl => do
        let v ← evalV091Expr k scBody { st with locals := envSet st.locals p (.vInt x) } body
        let n ← valAsInt v
        let rest ← evalV091MapList k scBody st p body tl
        .ok (n :: rest)

  termination_by structural fuel

  def evalV091FoldList (fuel : Nat) (scBody : CodemodScope) (st : ExecState)
      (p1 p2 : Var) (body : SurfExpr) (acc : Int) (elems : List Int) : Except EvalErr Int :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match elems with
      | [] => .ok acc
      | x :: tl => do
        let loc1 := envSet (envSet st.locals p1 (.vInt acc)) p2 (.vInt x)
        let v ← evalV091Expr k scBody { st with locals := loc1 } body
        let acc' ← valAsInt v
        evalV091FoldList k scBody st p1 p2 body acc' tl

  termination_by structural fuel

  def evalV091ForList (fuel : Nat) (scBody : CodemodScope) (st : ExecState) (binder : Var)
      (guard : SurfExpr) (body : SurfStmtList) (elems : List Int) : Except EvalErr (List Int) :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match elems with
      | [] => .ok []
      | x :: tl => do
        let stIter := { st with locals := envSet st.locals binder (.vInt x) }
        let vg ← evalV091Expr k scBody stIter guard
        let keep ← valAsBool vg
        if keep then
          let out ← evalV091StmtList k scBody stIter body
          match out with
          | .normal v _ | .ret v => do
            let n ← valAsInt v
            let rest ← evalV091ForList k scBody st binder guard body tl
            .ok (n :: rest)
        else
          evalV091ForList k scBody st binder guard body tl

  termination_by structural fuel

  def evalV091LoopInits (fuel : Nat) (sc : CodemodScope) (st : ExecState)
      (inits : LoopInitList) : Except EvalErr (ValEnv × ValEnv) :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match inits with
      | .nil => .ok ([], [])
      | .cons (.mk .dotted name e) tl => do
        let v ← evalV091Expr k sc st e
        let (dots, nondots) ← evalV091LoopInits k sc st tl
        .ok ((name, v) :: dots, nondots)
      | .cons (.mk .nonDotted name e) tl => do
        let v ← evalV091Expr k sc st e
        let (dots, nondots) ← evalV091LoopInits k sc st tl
        .ok (dots, (name, v) :: nondots)

  termination_by structural fuel

  def evalV091LoopIter (fuel : Nat) (scBody : CodemodScope) (st : ExecState)
      (idx : Option Var) (iter : Int) (cond : SurfExpr)
      (body : SurfStmtList) : Except EvalErr ValEnv :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 => do
      let stWithIdx := match idx with
        | some iv => { st with locals := envSet st.locals iv (.vInt iter) }
        | none    => st
      let vc ← evalV091Expr k scBody stWithIdx cond
      let cont ← valAsBool vc
      if !cont then
        .ok stWithIdx.dotCurr
      else
        let out ← evalV091StmtList k scBody stWithIdx body
        match out with
        | .ret _ => .ok stWithIdx.dotCurr
        | .normal _ st' =>
          let nextSt : ExecState := {
            locals   := commitLoopUpdates st.locals st'.privNext,
            dotCurr  := commitLoopUpdates st.dotCurr st'.dotNext,
            dotNext  := [],
            privNext := []
          }
          evalV091LoopIter k scBody nextSt idx (iter + 1) cond body

  termination_by structural fuel

  def evalV091NonBoundFor (fuel : Nat) (scBody : CodemodScope) (st : ExecState) (binder : Var)
      (guard : SurfExpr) (body : SurfStmtList) (elems : List Int) : Except EvalErr StmtOutcome :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match elems with
      | [] => .ok (.normal .vUnit st)
      | x :: tl => do
        let stIter := { st with locals := envSet st.locals binder (.vInt x) }
        let vg ← evalV091Expr k scBody stIter guard
        let keep ← valAsBool vg
        if keep then
          let out ← evalV091StmtList k scBody stIter body
          match out with
          | .ret v => .ok (.ret v)
          | .normal _ st' =>
            let stNext := { st with dotNext := st'.dotNext, privNext := st'.privNext }
            evalV091NonBoundFor k scBody stNext binder guard body tl
        else
          evalV091NonBoundFor k scBody st binder guard body tl

  termination_by structural fuel

  def evalV091Stmt (fuel : Nat) (sc : CodemodScope) (st : ExecState)
      (s : SurfStmt) : Except EvalErr StmtOutcome :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match s with
      | .letBind x rhs hs =>
        if !hs then .error .eSynMissingSemi
        else do
          let v ← evalV091Expr k sc st rhs
          .ok (.normal .vUnit { st with locals := envSet st.locals x v })
      | .nonBoundIf c tb eb hs =>
        if hs then .error .eSynEmptyStmt
        else do
          let vc ← evalV091Expr k sc st c
          let b ← valAsBool vc
          let out ← evalV091StmtList k sc st (if b then tb else eb)
          match out with
          | .ret v => .ok (.ret v)
          | .normal _ st' =>
            .ok (.normal .vUnit { st with dotNext := st'.dotNext, privNext := st'.privNext })
      | .nonBoundFor binder iter guard body hs =>
        if hs then .error .eSynEmptyStmt
        else do
          let vit ← evalV091Expr k sc st iter
          let elems ← valAsList vit
          evalV091NonBoundFor k (sc.shadowRead binder) st binder guard body elems
      | .primedAssign x rhs hs =>
        if !hs then .error .eSynMissingSemi
        else if sc.hasWrite x then .error (.eSynUndottedFieldRef x)
        else do
          let v ← evalV091Expr k sc st rhs
          .ok (.normal .vUnit { st with privNext := envSet st.privNext x v })
      | .dotPrimedAssign x rhs hs =>
        if !hs then .error .eSynMissingSemi
        else do
          let v ← evalV091Expr k sc st rhs
          .ok (.normal .vUnit { st with dotNext := envSet st.dotNext x v })
      | .mutCall x m arg hs =>
        if !hs then .error .eSynMissingSemi
        else if sc.hasWrite x then .error (.eSynUndottedFieldRef x)
        else do
          let recv ← match envLookup st.locals x with
            | some v => .ok v
            | none   => .error (.unboundVar x)
          let va ← evalV091Expr k sc st arg
          let v' ← applyMutMethod m recv va
          .ok (.normal .vUnit { st with privNext := envSet st.privNext x v' })
      | .dotMutCall x m arg hs =>
        if !hs then .error .eSynMissingSemi
        else do
          let recv ← match envLookup st.dotCurr x with
            | some v => .ok v
            | none   => .error (.unboundLoopField x)
          let va ← evalV091Expr k sc st arg
          let v' ← applyMutMethod m recv va
          .ok (.normal .vUnit { st with dotNext := envSet st.dotNext x v' })
      | .returnStmt v hs =>
        if !hs then .error .eSynMissingSemi
        else do
          let rv ← evalV091Expr k sc st v
          .ok (.ret rv)
      | .exprStmt e hs =>
        if !hs then .error .eSynMissingSemi
        else do
          let v ← evalV091Expr k sc st e
          .ok (.normal v st)

  termination_by structural fuel

  def evalV091StmtList (fuel : Nat) (sc : CodemodScope) (st : ExecState)
      (ss : SurfStmtList) : Except EvalErr StmtOutcome :=
    match fuel with
    | 0 => .error .outOfFuel
    | k + 1 =>
      match ss with
      | .nil => .ok (.normal .vUnit st)
      | .cons hd tl => do
        let out ← evalV091Stmt k sc st hd
        match out with
        | .ret v => .ok (.ret v)
        | .normal v st' =>
          match tl with
          | .nil => .ok (.normal v st')
          | .cons _ _ => evalV091StmtList k (stmtNextScope sc hd) st' tl
  termination_by structural fuel
end

/-! ============================================================================
    Section 7: Bisimulation & Master Operational Semantic Preservation Theorem
    ============================================================================ -/

/-! ### 7.1 Legacy Semantics = Core Semantics ∘ Erasure (under `legacySemiWF`) -/

mutual
  theorem evalLegacyExpr_eq_evalCore (fuel : Nat) (sc : CodemodScope) (st : ExecState) :
      ∀ e : SurfExpr, legacySemiWFExpr e = true →
        evalLegacyExpr fuel sc st e = evalCoreExpr fuel st (eraseExpr sc e) := by
    intro e hwf
    cases fuel with
    | zero => simp [evalLegacyExpr, evalCoreExpr]
    | succ k =>
      cases e with
      | intLit _ | boolLit _ | strLit _ | dotVar _ | listLit _ =>
        simp [evalLegacyExpr, evalCoreExpr, eraseExpr]
      | strInterp pre inner suf =>
        simp only [evalLegacyExpr, evalCoreExpr, eraseExpr]
        rw [evalLegacyExpr_eq_evalCore k sc st inner hwf]
      | var x =>
        simp only [evalLegacyExpr, eraseExpr]
        cases h : sc.hasRead x <;> simp [evalCoreExpr]
      | add l r =>
        simp only [legacySemiWFExpr, Bool.and_eq_true] at hwf
        simp only [evalLegacyExpr, evalCoreExpr, eraseExpr]
        rw [evalLegacyExpr_eq_evalCore k sc st l hwf.1,
            evalLegacyExpr_eq_evalCore k sc st r hwf.2]
      | lt l r =>
        simp only [legacySemiWFExpr, Bool.and_eq_true] at hwf
        simp only [evalLegacyExpr, evalCoreExpr, eraseExpr]
        rw [evalLegacyExpr_eq_evalCore k sc st l hwf.1,
            evalLegacyExpr_eq_evalCore k sc st r hwf.2]
      | memberAccess obj f =>
        simp only [evalLegacyExpr, evalCoreExpr, eraseExpr]
        rw [evalLegacyExpr_eq_evalCore k sc st obj hwf]
      | recordLit fs =>
        simp only [evalLegacyExpr, evalCoreExpr, eraseExpr]
        rw [evalLegacyFields_eq_evalCore k sc st fs hwf]
      | withUpdate base fs =>
        simp only [legacySemiWFExpr, Bool.and_eq_true] at hwf
        simp only [evalLegacyExpr, evalCoreExpr, eraseExpr]
        rw [evalLegacyExpr_eq_evalCore k sc st base hwf.1,
            evalLegacyFields_eq_evalCore k sc st fs hwf.2]
      | taggedLit tag p =>
        simp only [evalLegacyExpr, evalCoreExpr, eraseExpr]
        rw [evalLegacyExpr_eq_evalCore k sc st p hwf]
      | mapLam xs p body =>
        simp only [legacySemiWFExpr, Bool.and_eq_true] at hwf
        simp only [evalLegacyExpr, evalCoreExpr, eraseExpr]
        rw [evalLegacyExpr_eq_evalCore k sc st xs hwf.1]
        cases evalCoreExpr k st (eraseExpr sc xs) with
        | error _ => rfl
        | ok vxs =>
          simp only [bind, Except.bind]
          cases valAsList vxs with
          | error _ => rfl
          | ok elems =>
            dsimp only
            rw [evalLegacyMapList_eq_evalCore k (sc.shadowRead p) st p body elems hwf.2]
      | foldLam xs init p1 p2 body =>
        simp only [legacySemiWFExpr, Bool.and_eq_true] at hwf
        simp only [evalLegacyExpr, evalCoreExpr, eraseExpr]
        rw [evalLegacyExpr_eq_evalCore k sc st xs hwf.1.1]
        cases evalCoreExpr k st (eraseExpr sc xs) with
        | error _ => rfl
        | ok vxs =>
          simp only [bind, Except.bind]
          cases valAsList vxs with
          | error _ => rfl
          | ok elems =>
            dsimp only
            rw [evalLegacyExpr_eq_evalCore k sc st init hwf.1.2]
            cases evalCoreExpr k st (eraseExpr sc init) with
            | error _ => rfl
            | ok vi =>
              dsimp only
              cases valAsInt vi with
              | error _ => rfl
              | ok acc0 =>
                dsimp only
                rw [evalLegacyFoldList_eq_evalCore k ((sc.shadowRead p1).shadowRead p2)
                      st p1 p2 body acc0 elems hwf.2]
      | ifThenElse c t e =>
        simp only [legacySemiWFExpr, Bool.and_eq_true] at hwf
        simp only [evalLegacyExpr, evalCoreExpr, eraseExpr]
        rw [evalLegacyExpr_eq_evalCore k sc st c hwf.1.1]
        cases evalCoreExpr k st (eraseExpr sc c) with
        | error _ => rfl
        | ok vc =>
          simp only [bind, Except.bind]
          cases valAsBool vc with
          | error _ => rfl
          | ok b =>
            cases b
            · exact evalLegacyExpr_eq_evalCore k sc st e hwf.2
            · exact evalLegacyExpr_eq_evalCore k sc st t hwf.1.2
      | boundIf c tb eb =>
        simp only [legacySemiWFExpr, Bool.and_eq_true] at hwf
        simp only [evalLegacyExpr, evalCoreExpr, eraseExpr]
        rw [evalLegacyExpr_eq_evalCore k sc st c hwf.1.1]
        cases evalCoreExpr k st (eraseExpr sc c) with
        | error _ => rfl
        | ok vc =>
          simp only [bind, Except.bind]
          cases valAsBool vc with
          | error _ => rfl
          | ok b =>
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [evalLegacyStmtList_eq_evalCore k sc st eb hwf.2]
            · simp only [↓reduceIte]
              rw [evalLegacyStmtList_eq_evalCore k sc st tb hwf.1.2]
      | boundFor binder iter guard body =>
        simp only [legacySemiWFExpr, Bool.and_eq_true] at hwf
        simp only [evalLegacyExpr, evalCoreExpr, eraseExpr]
        rw [evalLegacyExpr_eq_evalCore k sc st iter hwf.1.1]
        cases evalCoreExpr k st (eraseExpr sc iter) with
        | error _ => rfl
        | ok vit =>
          simp only [bind, Except.bind]
          cases valAsList vit with
          | error _ => rfl
          | ok elems =>
            dsimp only
            rw [evalLegacyForList_eq_evalCore k (sc.shadowRead binder) st binder guard body
                  elems hwf.1.2 hwf.2]
      | matchExpr scrut tag pv mArm dArm =>
        simp only [legacySemiWFExpr, Bool.and_eq_true] at hwf
        simp only [evalLegacyExpr, evalCoreExpr, eraseExpr]
        rw [evalLegacyExpr_eq_evalCore k sc st scrut hwf.1.1]
        cases evalCoreExpr k st (eraseExpr sc scrut) with
        | error _ => rfl
        | ok vs =>
          simp only [bind, Except.bind]
          cases vs with
          | vTagged t n =>
            by_cases ht : (t == tag) = true
            · simp only [ht, ↓reduceIte]
              exact evalLegacyExpr_eq_evalCore k (sc.shadowRead pv)
                { st with locals := envSet st.locals pv (.vInt n) } mArm hwf.1.2
            · simp only [ht, Bool.false_eq_true, ↓reduceIte]
              exact evalLegacyExpr_eq_evalCore k sc st dArm hwf.2
          | _ => exact evalLegacyExpr_eq_evalCore k sc st dArm hwf.2
      | loopExpr idx inits cond body resF =>
        simp only [legacySemiWFExpr, Bool.and_eq_true] at hwf
        simp only [evalLegacyExpr, evalCoreExpr, eraseExpr]
        rw [evalLegacyLoopInits_eq_evalCore k sc st inits hwf.1.1]
        cases evalCoreLoopInits k st (eraseLoopInits sc inits) with
        | error _ => rfl
        | ok dn =>
          simp only [bind, Except.bind]
          rw [evalLegacyLoopIter_eq_evalCore k (loopBodyScope sc idx inits)
                { locals := dn.2 ++ st.locals, dotCurr := dn.1 ++ st.dotCurr,
                  dotNext := [], privNext := [] }
                idx 0 cond body hwf.1.2 hwf.2]

  theorem evalLegacyFields_eq_evalCore (fuel : Nat) (sc : CodemodScope) (st : ExecState) :
      ∀ fs : SurfFieldList, legacySemiWFFields fs = true →
        evalLegacyFields fuel sc st fs = evalCoreFields fuel st (eraseFields sc fs) := by
    intro fs hwf
    cases fuel with
    | zero => simp [evalLegacyFields, evalCoreFields]
    | succ k =>
      cases fs with
      | nil => simp [evalLegacyFields, evalCoreFields, eraseFields]
      | cons hd tl =>
        simp only [legacySemiWFFields, Bool.and_eq_true] at hwf
        cases hd with
        | punField f =>
          simp only [evalLegacyFields, eraseFields, evalCoreFields]
          have hv : evalLegacyExpr k sc st (.var f) =
              evalCoreExpr k st (if sc.hasRead f then CoreExpr.loopField f else CoreExpr.localVar f) :=
            evalLegacyExpr_eq_evalCore k sc st (.var f) rfl
          rw [hv]
          cases evalCoreExpr k st (if sc.hasRead f then CoreExpr.loopField f else CoreExpr.localVar f) with
          | error _ => rfl
          | ok v =>
            simp only [bind, Except.bind]
            cases valAsInt v with
            | error _ => rfl
            | ok n =>
              rw [evalLegacyFields_eq_evalCore k sc st tl hwf.2]
        | explicitField f e =>
          simp only [evalLegacyFields, eraseFields, evalCoreFields]
          rw [evalLegacyExpr_eq_evalCore k sc st e hwf.1]
          cases evalCoreExpr k st (eraseExpr sc e) with
          | error _ => rfl
          | ok v =>
            simp only [bind, Except.bind]
            cases valAsInt v with
            | error _ => rfl
            | ok n =>
              rw [evalLegacyFields_eq_evalCore k sc st tl hwf.2]

  theorem evalLegacyMapList_eq_evalCore (fuel : Nat) (scBody : CodemodScope) (st : ExecState)
      (p : Var) (body : SurfExpr) :
      ∀ elems : List Int, legacySemiWFExpr body = true →
        evalLegacyMapList fuel scBody st p body elems =
          evalCoreMapList fuel st p (eraseExpr scBody body) elems := by
    intro elems hwf
    cases fuel with
    | zero => simp [evalLegacyMapList, evalCoreMapList]
    | succ k =>
      cases elems with
      | nil => simp [evalLegacyMapList, evalCoreMapList]
      | cons x tl =>
        simp only [evalLegacyMapList, evalCoreMapList]
        rw [evalLegacyExpr_eq_evalCore k scBody
              { st with locals := envSet st.locals p (.vInt x) } body hwf]
        cases evalCoreExpr k { st with locals := envSet st.locals p (.vInt x) }
                (eraseExpr scBody body) with
        | error _ => rfl
        | ok v =>
          simp only [bind, Except.bind]
          cases valAsInt v with
          | error _ => rfl
          | ok n =>
            rw [evalLegacyMapList_eq_evalCore k scBody st p body tl hwf]

  theorem evalLegacyFoldList_eq_evalCore (fuel : Nat) (scBody : CodemodScope) (st : ExecState)
      (p1 p2 : Var) (body : SurfExpr) (acc : Int) :
      ∀ elems : List Int, legacySemiWFExpr body = true →
        evalLegacyFoldList fuel scBody st p1 p2 body acc elems =
          evalCoreFoldList fuel st p1 p2 (eraseExpr scBody body) acc elems := by
    intro elems hwf
    cases fuel with
    | zero => simp [evalLegacyFoldList, evalCoreFoldList]
    | succ k =>
      cases elems with
      | nil => simp [evalLegacyFoldList, evalCoreFoldList]
      | cons x tl =>
        simp only [evalLegacyFoldList, evalCoreFoldList]
        let loc1 := envSet (envSet st.locals p1 (.vInt acc)) p2 (.vInt x)
        rw [evalLegacyExpr_eq_evalCore k scBody { st with locals := loc1 } body hwf]
        cases evalCoreExpr k { st with locals := loc1 } (eraseExpr scBody body) with
        | error _ => rfl
        | ok v =>
          simp only [bind, Except.bind]
          cases valAsInt v with
          | error _ => rfl
          | ok acc' =>
            exact evalLegacyFoldList_eq_evalCore k scBody st p1 p2 body acc' tl hwf

  theorem evalLegacyForList_eq_evalCore (fuel : Nat) (scBody : CodemodScope) (st : ExecState)
      (binder : Var) (guard : SurfExpr) (body : SurfStmtList) :
      ∀ elems : List Int, legacySemiWFExpr guard = true → legacySemiWFStmtList body = true →
        evalLegacyForList fuel scBody st binder guard body elems =
          evalCoreForList fuel st binder (eraseExpr scBody guard) (eraseStmtList scBody body) elems := by
    intro elems hg hb
    cases fuel with
    | zero => simp [evalLegacyForList, evalCoreForList]
    | succ k =>
      cases elems with
      | nil => simp [evalLegacyForList, evalCoreForList]
      | cons x tl =>
        simp only [evalLegacyForList, evalCoreForList]
        let stIter := { st with locals := envSet st.locals binder (.vInt x) }
        rw [evalLegacyExpr_eq_evalCore k scBody stIter guard hg]
        cases evalCoreExpr k stIter (eraseExpr scBody guard) with
        | error _ => rfl
        | ok vg =>
          simp only [bind, Except.bind]
          cases valAsBool vg with
          | error _ => rfl
          | ok keep =>
            cases keep
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact evalLegacyForList_eq_evalCore k scBody st binder guard body tl hg hb
            · simp only [↓reduceIte]
              rw [evalLegacyStmtList_eq_evalCore k scBody stIter body hb]
              cases evalCoreStmtList k stIter (eraseStmtList scBody body) with
              | error _ => rfl
              | ok out =>
                dsimp only
                cases out with
                | normal v _ | ret v =>
                  dsimp only
                  cases valAsInt v with
                  | error _ => rfl
                  | ok n =>
                    dsimp only
                    rw [evalLegacyForList_eq_evalCore k scBody st binder guard body tl hg hb]

  theorem evalLegacyLoopInits_eq_evalCore (fuel : Nat) (sc : CodemodScope) (st : ExecState) :
      ∀ inits : LoopInitList, legacySemiWFLoopInits inits = true →
        evalLegacyLoopInits fuel sc st inits = evalCoreLoopInits fuel st (eraseLoopInits sc inits) := by
    intro inits hwf
    cases fuel with
    | zero => simp [evalLegacyLoopInits, evalCoreLoopInits]
    | succ k =>
      cases inits with
      | nil => simp [evalLegacyLoopInits, evalCoreLoopInits, eraseLoopInits]
      | cons hd tl =>
        simp only [legacySemiWFLoopInits, Bool.and_eq_true] at hwf
        cases hd with
        | mk kind name e =>
          cases kind <;>
          · simp only [evalLegacyLoopInits, eraseLoopInits, evalCoreLoopInits]
            rw [evalLegacyExpr_eq_evalCore k sc st e hwf.1]
            cases evalCoreExpr k st (eraseExpr sc e) with
            | error _ => rfl
            | ok v =>
              simp only [bind, Except.bind]
              rw [evalLegacyLoopInits_eq_evalCore k sc st tl hwf.2]

  theorem evalLegacyLoopIter_eq_evalCore (fuel : Nat) (scBody : CodemodScope) (st : ExecState)
      (idx : Option Var) (iter : Int) (cond : SurfExpr) (body : SurfStmtList) :
      legacySemiWFExpr cond = true → legacySemiWFStmtList body = true →
        evalLegacyLoopIter fuel scBody st idx iter cond body =
          evalCoreLoopIter fuel st idx iter (eraseExpr scBody cond) (eraseStmtList scBody body) := by
    intro hc hb
    cases fuel with
    | zero => simp [evalLegacyLoopIter, evalCoreLoopIter]
    | succ k =>
      unfold evalLegacyLoopIter evalCoreLoopIter
      dsimp only
      let stWithIdx := match idx with
        | some iv => { st with locals := envSet st.locals iv (.vInt iter) }
        | none    => st
      rw [evalLegacyExpr_eq_evalCore k scBody stWithIdx cond hc]
      cases evalCoreExpr k stWithIdx (eraseExpr scBody cond) with
      | error _ => rfl
      | ok vc =>
        simp only [bind, Except.bind]
        cases valAsBool vc with
        | error _ => rfl
        | ok cont =>
          cases cont
          · rfl
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [evalLegacyStmtList_eq_evalCore k scBody stWithIdx body hb]
            cases evalCoreStmtList k stWithIdx (eraseStmtList scBody body) with
            | error _ => rfl
            | ok out =>
              cases out with
              | ret _ => rfl
              | normal _ st' =>
                exact evalLegacyLoopIter_eq_evalCore k scBody
                  { locals := commitLoopUpdates st.locals st'.privNext,
                    dotCurr := commitLoopUpdates st.dotCurr st'.dotNext,
                    dotNext := [], privNext := [] }
                  idx (iter + 1) cond body hc hb

  theorem evalLegacyNonBoundFor_eq_evalCore (fuel : Nat) (scBody : CodemodScope) (st : ExecState)
      (binder : Var) (guard : SurfExpr) (body : SurfStmtList) :
      ∀ elems : List Int, legacySemiWFExpr guard = true → legacySemiWFStmtList body = true →
        evalLegacyNonBoundFor fuel scBody st binder guard body elems =
          evalCoreNonBoundFor fuel st binder (eraseExpr scBody guard)
            (eraseStmtList scBody body) elems := by
    intro elems hg hb
    cases fuel with
    | zero => simp [evalLegacyNonBoundFor, evalCoreNonBoundFor]
    | succ k =>
      cases elems with
      | nil => simp [evalLegacyNonBoundFor, evalCoreNonBoundFor]
      | cons x tl =>
        simp only [evalLegacyNonBoundFor, evalCoreNonBoundFor]
        let stIter := { st with locals := envSet st.locals binder (.vInt x) }
        rw [evalLegacyExpr_eq_evalCore k scBody stIter guard hg]
        cases evalCoreExpr k stIter (eraseExpr scBody guard) with
        | error _ => rfl
        | ok vg =>
          simp only [bind, Except.bind]
          cases valAsBool vg with
          | error _ => rfl
          | ok keep =>
            cases keep
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact evalLegacyNonBoundFor_eq_evalCore k scBody st binder guard body tl hg hb
            · simp only [↓reduceIte]
              rw [evalLegacyStmtList_eq_evalCore k scBody stIter body hb]
              cases evalCoreStmtList k stIter (eraseStmtList scBody body) with
              | error _ => rfl
              | ok out =>
                cases out with
                | ret _ => rfl
                | normal _ st' =>
                  exact evalLegacyNonBoundFor_eq_evalCore k scBody
                    { st with dotNext := st'.dotNext, privNext := st'.privNext }
                    binder guard body tl hg hb

  theorem evalLegacyStmt_eq_evalCore (fuel : Nat) (sc : CodemodScope) (st : ExecState) :
      ∀ s : SurfStmt, legacySemiWFStmt s = true →
        evalLegacyStmt fuel sc st s = evalCoreStmt fuel st (eraseStmt sc s) := by
    intro s hwf
    cases fuel with
    | zero => simp [evalLegacyStmt, evalCoreStmt]
    | succ k =>
      cases s with
      | letBind x rhs hs =>
        simp only [legacySemiWFStmt, Bool.and_eq_true] at hwf
        simp only [evalLegacyStmt, evalCoreStmt, eraseStmt, hwf.1, Bool.not_true,
                   Bool.false_eq_true, ↓reduceIte]
        rw [evalLegacyExpr_eq_evalCore k sc st rhs hwf.2]
      | nonBoundIf c tb eb _ =>
        simp only [legacySemiWFStmt, Bool.and_eq_true] at hwf
        simp only [evalLegacyStmt, evalCoreStmt, eraseStmt]
        rw [evalLegacyExpr_eq_evalCore k sc st c hwf.1.1]
        cases evalCoreExpr k st (eraseExpr sc c) with
        | error _ => rfl
        | ok vc =>
          simp only [bind, Except.bind]
          cases valAsBool vc with
          | error _ => rfl
          | ok b =>
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [evalLegacyStmtList_eq_evalCore k sc st eb hwf.2]
            · simp only [↓reduceIte]
              rw [evalLegacyStmtList_eq_evalCore k sc st tb hwf.1.2]
      | nonBoundFor binder iter guard body _ =>
        simp only [legacySemiWFStmt, Bool.and_eq_true] at hwf
        simp only [evalLegacyStmt, evalCoreStmt, eraseStmt]
        rw [evalLegacyExpr_eq_evalCore k sc st iter hwf.1.1]
        cases evalCoreExpr k st (eraseExpr sc iter) with
        | error _ => rfl
        | ok vit =>
          simp only [bind, Except.bind]
          cases valAsList vit with
          | error _ => rfl
          | ok elems =>
            exact evalLegacyNonBoundFor_eq_evalCore k (sc.shadowRead binder) st binder guard body
              elems hwf.1.2 hwf.2
      | primedAssign x rhs hs =>
        simp only [legacySemiWFStmt, Bool.and_eq_true] at hwf
        simp only [evalLegacyStmt, eraseStmt, hwf.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hw : sc.hasWrite x <;>
        · simp only [evalCoreStmt, Bool.false_eq_true, ↓reduceIte]
          rw [evalLegacyExpr_eq_evalCore k sc st rhs hwf.2]
      | dotPrimedAssign x rhs hs =>
        simp only [legacySemiWFStmt, Bool.and_eq_true] at hwf
        simp only [evalLegacyStmt, evalCoreStmt, eraseStmt, hwf.1, Bool.not_true,
                   Bool.false_eq_true, ↓reduceIte]
        rw [evalLegacyExpr_eq_evalCore k sc st rhs hwf.2]
      | mutCall x m arg hs =>
        simp only [legacySemiWFStmt, Bool.and_eq_true] at hwf
        simp only [evalLegacyStmt, eraseStmt, hwf.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hw : sc.hasWrite x <;>
        · simp only [evalCoreStmt, Bool.false_eq_true, ↓reduceIte]
          rw [evalLegacyExpr_eq_evalCore k sc st arg hwf.2]
      | dotMutCall x m arg hs =>
        simp only [legacySemiWFStmt, Bool.and_eq_true] at hwf
        simp only [evalLegacyStmt, evalCoreStmt, eraseStmt, hwf.1, Bool.not_true,
                   Bool.false_eq_true, ↓reduceIte]
        rw [evalLegacyExpr_eq_evalCore k sc st arg hwf.2]
      | returnStmt v hs =>
        simp only [legacySemiWFStmt, Bool.and_eq_true] at hwf
        simp only [evalLegacyStmt, evalCoreStmt, eraseStmt, hwf.1, Bool.not_true,
                   Bool.false_eq_true, ↓reduceIte]
        rw [evalLegacyExpr_eq_evalCore k sc st v hwf.2]
      | exprStmt e hs =>
        simp only [legacySemiWFStmt, Bool.and_eq_true] at hwf
        simp only [evalLegacyStmt, evalCoreStmt, eraseStmt, hwf.1, Bool.not_true,
                   Bool.false_eq_true, ↓reduceIte]
        rw [evalLegacyExpr_eq_evalCore k sc st e hwf.2]

  theorem evalLegacyStmtList_eq_evalCore (fuel : Nat) (sc : CodemodScope) (st : ExecState) :
      ∀ ss : SurfStmtList, legacySemiWFStmtList ss = true →
        evalLegacyStmtList fuel sc st ss = evalCoreStmtList fuel st (eraseStmtList sc ss) := by
    intro ss hwf
    cases fuel with
    | zero => simp [evalLegacyStmtList, evalCoreStmtList]
    | succ k =>
      cases ss with
      | nil => simp [evalLegacyStmtList, evalCoreStmtList, eraseStmtList]
      | cons hd tl =>
        simp only [legacySemiWFStmtList, Bool.and_eq_true] at hwf
        simp only [evalLegacyStmtList, eraseStmtList, evalCoreStmtList]
        rw [evalLegacyStmt_eq_evalCore k sc st hd hwf.1]
        cases evalCoreStmt k st (eraseStmt sc hd) with
        | error _ => rfl
        | ok out =>
          simp only [bind, Except.bind]
          cases out with
          | ret _ => rfl
          | normal v st' =>
            cases tl with
            | nil => rfl
            | cons hd2 tl2 =>
              exact evalLegacyStmtList_eq_evalCore k (stmtNextScope sc hd) st'
                (.cons hd2 tl2) hwf.2
end

/-! ### 7.2 Strict `v0.9.1` Semantics = Core Semantics ∘ Erasure (under `isV091Compliant`) -/

mutual
  theorem evalV091Expr_eq_evalCore (fuel : Nat) (sc : CodemodScope) (st : ExecState) :
      ∀ e : SurfExpr, isV091CompliantExpr sc e = true →
        evalV091Expr fuel sc st e = evalCoreExpr fuel st (eraseExpr sc e) := by
    intro e hcomp
    cases fuel with
    | zero => simp [evalV091Expr, evalCoreExpr]
    | succ k =>
      cases e with
      | intLit _ | boolLit _ | strLit _ | dotVar _ | listLit _ =>
        simp [evalV091Expr, evalCoreExpr, eraseExpr]
      | strInterp pre inner suf =>
        simp only [evalV091Expr, evalCoreExpr, eraseExpr]
        rw [evalV091Expr_eq_evalCore k sc st inner hcomp]
      | var x =>
        simp only [isV091CompliantExpr, Bool.not_eq_true'] at hcomp
        simp [evalV091Expr, eraseExpr, evalCoreExpr, hcomp]
      | add l r =>
        simp only [isV091CompliantExpr, Bool.and_eq_true] at hcomp
        simp only [evalV091Expr, evalCoreExpr, eraseExpr]
        rw [evalV091Expr_eq_evalCore k sc st l hcomp.1,
            evalV091Expr_eq_evalCore k sc st r hcomp.2]
      | lt l r =>
        simp only [isV091CompliantExpr, Bool.and_eq_true] at hcomp
        simp only [evalV091Expr, evalCoreExpr, eraseExpr]
        rw [evalV091Expr_eq_evalCore k sc st l hcomp.1,
            evalV091Expr_eq_evalCore k sc st r hcomp.2]
      | memberAccess obj f =>
        simp only [evalV091Expr, evalCoreExpr, eraseExpr]
        rw [evalV091Expr_eq_evalCore k sc st obj hcomp]
      | recordLit fs =>
        simp only [evalV091Expr, evalCoreExpr, eraseExpr]
        rw [evalV091Fields_eq_evalCore k sc st fs hcomp]
      | withUpdate base fs =>
        simp only [isV091CompliantExpr, Bool.and_eq_true] at hcomp
        simp only [evalV091Expr, evalCoreExpr, eraseExpr]
        rw [evalV091Expr_eq_evalCore k sc st base hcomp.1,
            evalV091Fields_eq_evalCore k sc st fs hcomp.2]
      | taggedLit tag p =>
        simp only [evalV091Expr, evalCoreExpr, eraseExpr]
        rw [evalV091Expr_eq_evalCore k sc st p hcomp]
      | mapLam xs p body =>
        simp only [isV091CompliantExpr, Bool.and_eq_true] at hcomp
        simp only [evalV091Expr, evalCoreExpr, eraseExpr]
        rw [evalV091Expr_eq_evalCore k sc st xs hcomp.1]
        cases evalCoreExpr k st (eraseExpr sc xs) with
        | error _ => rfl
        | ok vxs =>
          simp only [bind, Except.bind]
          cases valAsList vxs with
          | error _ => rfl
          | ok elems =>
            dsimp only
            rw [evalV091MapList_eq_evalCore k (sc.shadowRead p) st p body elems hcomp.2]
      | foldLam xs init p1 p2 body =>
        simp only [isV091CompliantExpr, Bool.and_eq_true] at hcomp
        simp only [evalV091Expr, evalCoreExpr, eraseExpr]
        rw [evalV091Expr_eq_evalCore k sc st xs hcomp.1.1]
        cases evalCoreExpr k st (eraseExpr sc xs) with
        | error _ => rfl
        | ok vxs =>
          simp only [bind, Except.bind]
          cases valAsList vxs with
          | error _ => rfl
          | ok elems =>
            dsimp only
            rw [evalV091Expr_eq_evalCore k sc st init hcomp.1.2]
            cases evalCoreExpr k st (eraseExpr sc init) with
            | error _ => rfl
            | ok vi =>
              dsimp only
              cases valAsInt vi with
              | error _ => rfl
              | ok acc0 =>
                dsimp only
                rw [evalV091FoldList_eq_evalCore k ((sc.shadowRead p1).shadowRead p2)
                      st p1 p2 body acc0 elems hcomp.2]
      | ifThenElse c t e =>
        simp only [isV091CompliantExpr, Bool.and_eq_true] at hcomp
        simp only [evalV091Expr, evalCoreExpr, eraseExpr]
        rw [evalV091Expr_eq_evalCore k sc st c hcomp.1.1]
        cases evalCoreExpr k st (eraseExpr sc c) with
        | error _ => rfl
        | ok vc =>
          simp only [bind, Except.bind]
          cases valAsBool vc with
          | error _ => rfl
          | ok b =>
            cases b
            · exact evalV091Expr_eq_evalCore k sc st e hcomp.2
            · exact evalV091Expr_eq_evalCore k sc st t hcomp.1.2
      | boundIf c tb eb =>
        simp only [isV091CompliantExpr, Bool.and_eq_true] at hcomp
        simp only [evalV091Expr, evalCoreExpr, eraseExpr]
        rw [evalV091Expr_eq_evalCore k sc st c hcomp.1.1]
        cases evalCoreExpr k st (eraseExpr sc c) with
        | error _ => rfl
        | ok vc =>
          simp only [bind, Except.bind]
          cases valAsBool vc with
          | error _ => rfl
          | ok b =>
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [evalV091StmtList_eq_evalCore k sc st eb hcomp.2]
            · simp only [↓reduceIte]
              rw [evalV091StmtList_eq_evalCore k sc st tb hcomp.1.2]
      | boundFor binder iter guard body =>
        simp only [isV091CompliantExpr, Bool.and_eq_true] at hcomp
        simp only [evalV091Expr, evalCoreExpr, eraseExpr]
        rw [evalV091Expr_eq_evalCore k sc st iter hcomp.1.1]
        cases evalCoreExpr k st (eraseExpr sc iter) with
        | error _ => rfl
        | ok vit =>
          simp only [bind, Except.bind]
          cases valAsList vit with
          | error _ => rfl
          | ok elems =>
            dsimp only
            rw [evalV091ForList_eq_evalCore k (sc.shadowRead binder) st binder guard body
                  elems hcomp.1.2 hcomp.2]
      | matchExpr scrut tag pv mArm dArm =>
        simp only [isV091CompliantExpr, Bool.and_eq_true] at hcomp
        simp only [evalV091Expr, evalCoreExpr, eraseExpr]
        rw [evalV091Expr_eq_evalCore k sc st scrut hcomp.1.1]
        cases evalCoreExpr k st (eraseExpr sc scrut) with
        | error _ => rfl
        | ok vs =>
          simp only [bind, Except.bind]
          cases vs with
          | vTagged t n =>
            by_cases ht : (t == tag) = true
            · simp only [ht, ↓reduceIte]
              exact evalV091Expr_eq_evalCore k (sc.shadowRead pv)
                { st with locals := envSet st.locals pv (.vInt n) } mArm hcomp.1.2
            · simp only [ht, Bool.false_eq_true, ↓reduceIte]
              exact evalV091Expr_eq_evalCore k sc st dArm hcomp.2
          | _ => exact evalV091Expr_eq_evalCore k sc st dArm hcomp.2
      | loopExpr idx inits cond body resF =>
        simp only [isV091CompliantExpr, Bool.and_eq_true] at hcomp
        simp only [evalV091Expr, evalCoreExpr, eraseExpr]
        rw [evalV091LoopInits_eq_evalCore k sc st inits hcomp.1.1]
        cases evalCoreLoopInits k st (eraseLoopInits sc inits) with
        | error _ => rfl
        | ok dn =>
          simp only [bind, Except.bind]
          rw [evalV091LoopIter_eq_evalCore k (loopBodyScope sc idx inits)
                { locals := dn.2 ++ st.locals, dotCurr := dn.1 ++ st.dotCurr,
                  dotNext := [], privNext := [] }
                idx 0 cond body hcomp.1.2 hcomp.2]

  theorem evalV091Fields_eq_evalCore (fuel : Nat) (sc : CodemodScope) (st : ExecState) :
      ∀ fs : SurfFieldList, isV091CompliantFields sc fs = true →
        evalV091Fields fuel sc st fs = evalCoreFields fuel st (eraseFields sc fs) := by
    intro fs hcomp
    cases fuel with
    | zero => simp [evalV091Fields, evalCoreFields]
    | succ k =>
      cases fs with
      | nil => simp [evalV091Fields, evalCoreFields, eraseFields]
      | cons hd tl =>
        simp only [isV091CompliantFields, Bool.and_eq_true] at hcomp
        cases hd with
        | punField f =>
          have hf : sc.hasRead f = false := by
            simpa [isV091CompliantField, Bool.not_eq_true'] using hcomp.1
          simp only [evalV091Fields, eraseFields, evalCoreFields, hf, Bool.false_eq_true, ↓reduceIte]
          have hv : evalV091Expr k sc st (.var f) = evalCoreExpr k st (.localVar f) := by
            have h1 := evalV091Expr_eq_evalCore k sc st (.var f) (by simp [isV091CompliantExpr, hf])
            simpa [eraseExpr, hf] using h1
          rw [hv]
          cases evalCoreExpr k st (.localVar f) with
          | error _ => rfl
          | ok v =>
            simp only [bind, Except.bind]
            cases valAsInt v with
            | error _ => rfl
            | ok n =>
              rw [evalV091Fields_eq_evalCore k sc st tl hcomp.2]
        | explicitField f e =>
          simp only [evalV091Fields, eraseFields, evalCoreFields]
          rw [evalV091Expr_eq_evalCore k sc st e hcomp.1]
          cases evalCoreExpr k st (eraseExpr sc e) with
          | error _ => rfl
          | ok v =>
            simp only [bind, Except.bind]
            cases valAsInt v with
            | error _ => rfl
            | ok n =>
              rw [evalV091Fields_eq_evalCore k sc st tl hcomp.2]

  theorem evalV091MapList_eq_evalCore (fuel : Nat) (scBody : CodemodScope) (st : ExecState)
      (p : Var) (body : SurfExpr) :
      ∀ elems : List Int, isV091CompliantExpr scBody body = true →
        evalV091MapList fuel scBody st p body elems =
          evalCoreMapList fuel st p (eraseExpr scBody body) elems := by
    intro elems hcomp
    cases fuel with
    | zero => simp [evalV091MapList, evalCoreMapList]
    | succ k =>
      cases elems with
      | nil => simp [evalV091MapList, evalCoreMapList]
      | cons x tl =>
        simp only [evalV091MapList, evalCoreMapList]
        rw [evalV091Expr_eq_evalCore k scBody
              { st with locals := envSet st.locals p (.vInt x) } body hcomp]
        cases evalCoreExpr k { st with locals := envSet st.locals p (.vInt x) }
                (eraseExpr scBody body) with
        | error _ => rfl
        | ok v =>
          simp only [bind, Except.bind]
          cases valAsInt v with
          | error _ => rfl
          | ok n =>
            rw [evalV091MapList_eq_evalCore k scBody st p body tl hcomp]

  theorem evalV091FoldList_eq_evalCore (fuel : Nat) (scBody : CodemodScope) (st : ExecState)
      (p1 p2 : Var) (body : SurfExpr) (acc : Int) :
      ∀ elems : List Int, isV091CompliantExpr scBody body = true →
        evalV091FoldList fuel scBody st p1 p2 body acc elems =
          evalCoreFoldList fuel st p1 p2 (eraseExpr scBody body) acc elems := by
    intro elems hcomp
    cases fuel with
    | zero => simp [evalV091FoldList, evalCoreFoldList]
    | succ k =>
      cases elems with
      | nil => simp [evalV091FoldList, evalCoreFoldList]
      | cons x tl =>
        simp only [evalV091FoldList, evalCoreFoldList]
        let loc1 := envSet (envSet st.locals p1 (.vInt acc)) p2 (.vInt x)
        rw [evalV091Expr_eq_evalCore k scBody { st with locals := loc1 } body hcomp]
        cases evalCoreExpr k { st with locals := loc1 } (eraseExpr scBody body) with
        | error _ => rfl
        | ok v =>
          simp only [bind, Except.bind]
          cases valAsInt v with
          | error _ => rfl
          | ok acc' =>
            exact evalV091FoldList_eq_evalCore k scBody st p1 p2 body acc' tl hcomp

  theorem evalV091ForList_eq_evalCore (fuel : Nat) (scBody : CodemodScope) (st : ExecState)
      (binder : Var) (guard : SurfExpr) (body : SurfStmtList) :
      ∀ elems : List Int,
        isV091CompliantExpr scBody guard = true → isV091CompliantStmtList scBody body = true →
        evalV091ForList fuel scBody st binder guard body elems =
          evalCoreForList fuel st binder (eraseExpr scBody guard) (eraseStmtList scBody body) elems := by
    intro elems hg hb
    cases fuel with
    | zero => simp [evalV091ForList, evalCoreForList]
    | succ k =>
      cases elems with
      | nil => simp [evalV091ForList, evalCoreForList]
      | cons x tl =>
        simp only [evalV091ForList, evalCoreForList]
        let stIter := { st with locals := envSet st.locals binder (.vInt x) }
        rw [evalV091Expr_eq_evalCore k scBody stIter guard hg]
        cases evalCoreExpr k stIter (eraseExpr scBody guard) with
        | error _ => rfl
        | ok vg =>
          simp only [bind, Except.bind]
          cases valAsBool vg with
          | error _ => rfl
          | ok keep =>
            cases keep
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact evalV091ForList_eq_evalCore k scBody st binder guard body tl hg hb
            · simp only [↓reduceIte]
              rw [evalV091StmtList_eq_evalCore k scBody stIter body hb]
              cases evalCoreStmtList k stIter (eraseStmtList scBody body) with
              | error _ => rfl
              | ok out =>
                dsimp only
                cases out with
                | normal v _ | ret v =>
                  dsimp only
                  cases valAsInt v with
                  | error _ => rfl
                  | ok n =>
                    dsimp only
                    rw [evalV091ForList_eq_evalCore k scBody st binder guard body tl hg hb]

  theorem evalV091LoopInits_eq_evalCore (fuel : Nat) (sc : CodemodScope) (st : ExecState) :
      ∀ inits : LoopInitList, isV091CompliantLoopInits sc inits = true →
        evalV091LoopInits fuel sc st inits = evalCoreLoopInits fuel st (eraseLoopInits sc inits) := by
    intro inits hcomp
    cases fuel with
    | zero => simp [evalV091LoopInits, evalCoreLoopInits]
    | succ k =>
      cases inits with
      | nil => simp [evalV091LoopInits, evalCoreLoopInits, eraseLoopInits]
      | cons hd tl =>
        simp only [isV091CompliantLoopInits, Bool.and_eq_true] at hcomp
        cases hd with
        | mk kind name e =>
          cases kind <;>
          · simp only [evalV091LoopInits, eraseLoopInits, evalCoreLoopInits]
            rw [evalV091Expr_eq_evalCore k sc st e hcomp.1]
            cases evalCoreExpr k st (eraseExpr sc e) with
            | error _ => rfl
            | ok v =>
              simp only [bind, Except.bind]
              rw [evalV091LoopInits_eq_evalCore k sc st tl hcomp.2]

  theorem evalV091LoopIter_eq_evalCore (fuel : Nat) (scBody : CodemodScope) (st : ExecState)
      (idx : Option Var) (iter : Int) (cond : SurfExpr) (body : SurfStmtList) :
      isV091CompliantExpr scBody cond = true → isV091CompliantStmtList scBody body = true →
        evalV091LoopIter fuel scBody st idx iter cond body =
          evalCoreLoopIter fuel st idx iter (eraseExpr scBody cond) (eraseStmtList scBody body) := by
    intro hc hb
    cases fuel with
    | zero => simp [evalV091LoopIter, evalCoreLoopIter]
    | succ k =>
      unfold evalV091LoopIter evalCoreLoopIter
      dsimp only
      let stWithIdx := match idx with
        | some iv => { st with locals := envSet st.locals iv (.vInt iter) }
        | none    => st
      rw [evalV091Expr_eq_evalCore k scBody stWithIdx cond hc]
      cases evalCoreExpr k stWithIdx (eraseExpr scBody cond) with
      | error _ => rfl
      | ok vc =>
        simp only [bind, Except.bind]
        cases valAsBool vc with
        | error _ => rfl
        | ok cont =>
          cases cont
          · rfl
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [evalV091StmtList_eq_evalCore k scBody stWithIdx body hb]
            cases evalCoreStmtList k stWithIdx (eraseStmtList scBody body) with
            | error _ => rfl
            | ok out =>
              cases out with
              | ret _ => rfl
              | normal _ st' =>
                exact evalV091LoopIter_eq_evalCore k scBody
                  { locals := commitLoopUpdates st.locals st'.privNext,
                    dotCurr := commitLoopUpdates st.dotCurr st'.dotNext,
                    dotNext := [], privNext := [] }
                  idx (iter + 1) cond body hc hb

  theorem evalV091NonBoundFor_eq_evalCore (fuel : Nat) (scBody : CodemodScope) (st : ExecState)
      (binder : Var) (guard : SurfExpr) (body : SurfStmtList) :
      ∀ elems : List Int,
        isV091CompliantExpr scBody guard = true → isV091CompliantStmtList scBody body = true →
        evalV091NonBoundFor fuel scBody st binder guard body elems =
          evalCoreNonBoundFor fuel st binder (eraseExpr scBody guard)
            (eraseStmtList scBody body) elems := by
    intro elems hg hb
    cases fuel with
    | zero => simp [evalV091NonBoundFor, evalCoreNonBoundFor]
    | succ k =>
      cases elems with
      | nil => simp [evalV091NonBoundFor, evalCoreNonBoundFor]
      | cons x tl =>
        simp only [evalV091NonBoundFor, evalCoreNonBoundFor]
        let stIter := { st with locals := envSet st.locals binder (.vInt x) }
        rw [evalV091Expr_eq_evalCore k scBody stIter guard hg]
        cases evalCoreExpr k stIter (eraseExpr scBody guard) with
        | error _ => rfl
        | ok vg =>
          simp only [bind, Except.bind]
          cases valAsBool vg with
          | error _ => rfl
          | ok keep =>
            cases keep
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact evalV091NonBoundFor_eq_evalCore k scBody st binder guard body tl hg hb
            · simp only [↓reduceIte]
              rw [evalV091StmtList_eq_evalCore k scBody stIter body hb]
              cases evalCoreStmtList k stIter (eraseStmtList scBody body) with
              | error _ => rfl
              | ok out =>
                cases out with
                | ret _ => rfl
                | normal _ st' =>
                  exact evalV091NonBoundFor_eq_evalCore k scBody
                    { st with dotNext := st'.dotNext, privNext := st'.privNext }
                    binder guard body tl hg hb

  theorem evalV091Stmt_eq_evalCore (fuel : Nat) (sc : CodemodScope) (st : ExecState) :
      ∀ s : SurfStmt, isV091CompliantStmt sc s = true →
        evalV091Stmt fuel sc st s = evalCoreStmt fuel st (eraseStmt sc s) := by
    intro s hcomp
    cases fuel with
    | zero => simp [evalV091Stmt, evalCoreStmt]
    | succ k =>
      cases s with
      | letBind x rhs hs =>
        simp only [isV091CompliantStmt, Bool.and_eq_true] at hcomp
        simp only [evalV091Stmt, evalCoreStmt, eraseStmt, hcomp.1, Bool.not_true,
                   Bool.false_eq_true, ↓reduceIte]
        rw [evalV091Expr_eq_evalCore k sc st rhs hcomp.2]
      | nonBoundIf c tb eb hs =>
        simp only [isV091CompliantStmt, Bool.and_eq_true, Bool.not_eq_true'] at hcomp
        simp only [evalV091Stmt, evalCoreStmt, eraseStmt, hcomp.1.1.1, Bool.false_eq_true, ↓reduceIte]
        rw [evalV091Expr_eq_evalCore k sc st c hcomp.1.1.2]
        cases evalCoreExpr k st (eraseExpr sc c) with
        | error _ => rfl
        | ok vc =>
          simp only [bind, Except.bind]
          cases valAsBool vc with
          | error _ => rfl
          | ok b =>
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [evalV091StmtList_eq_evalCore k sc st eb hcomp.2]
            · simp only [↓reduceIte]
              rw [evalV091StmtList_eq_evalCore k sc st tb hcomp.1.2]
      | nonBoundFor binder iter guard body hs =>
        simp only [isV091CompliantStmt, Bool.and_eq_true, Bool.not_eq_true'] at hcomp
        simp only [evalV091Stmt, evalCoreStmt, eraseStmt, hcomp.1.1.1, Bool.false_eq_true, ↓reduceIte]
        rw [evalV091Expr_eq_evalCore k sc st iter hcomp.1.1.2]
        cases evalCoreExpr k st (eraseExpr sc iter) with
        | error _ => rfl
        | ok vit =>
          simp only [bind, Except.bind]
          cases valAsList vit with
          | error _ => rfl
          | ok elems =>
            exact evalV091NonBoundFor_eq_evalCore k (sc.shadowRead binder) st binder guard body
              elems hcomp.1.2 hcomp.2
      | primedAssign x rhs hs =>
        simp only [isV091CompliantStmt, Bool.and_eq_true, Bool.not_eq_true'] at hcomp
        simp only [evalV091Stmt, eraseStmt, evalCoreStmt, hcomp.1.1, hcomp.1.2,
                   Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [evalV091Expr_eq_evalCore k sc st rhs hcomp.2]
      | dotPrimedAssign x rhs hs =>
        simp only [isV091CompliantStmt, Bool.and_eq_true] at hcomp
        simp only [evalV091Stmt, evalCoreStmt, eraseStmt, hcomp.1, Bool.not_true,
                   Bool.false_eq_true, ↓reduceIte]
        rw [evalV091Expr_eq_evalCore k sc st rhs hcomp.2]
      | mutCall x m arg hs =>
        simp only [isV091CompliantStmt, Bool.and_eq_true, Bool.not_eq_true'] at hcomp
        simp only [evalV091Stmt, eraseStmt, evalCoreStmt, hcomp.1.1, hcomp.1.2,
                   Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [evalV091Expr_eq_evalCore k sc st arg hcomp.2]
      | dotMutCall x m arg hs =>
        simp only [isV091CompliantStmt, Bool.and_eq_true] at hcomp
        simp only [evalV091Stmt, evalCoreStmt, eraseStmt, hcomp.1, Bool.not_true,
                   Bool.false_eq_true, ↓reduceIte]
        rw [evalV091Expr_eq_evalCore k sc st arg hcomp.2]
      | returnStmt v hs =>
        simp only [isV091CompliantStmt, Bool.and_eq_true] at hcomp
        simp only [evalV091Stmt, evalCoreStmt, eraseStmt, hcomp.1, Bool.not_true,
                   Bool.false_eq_true, ↓reduceIte]
        rw [evalV091Expr_eq_evalCore k sc st v hcomp.2]
      | exprStmt e hs =>
        simp only [isV091CompliantStmt, Bool.and_eq_true] at hcomp
        simp only [evalV091Stmt, evalCoreStmt, eraseStmt, hcomp.1, Bool.not_true,
                   Bool.false_eq_true, ↓reduceIte]
        rw [evalV091Expr_eq_evalCore k sc st e hcomp.2]

  theorem evalV091StmtList_eq_evalCore (fuel : Nat) (sc : CodemodScope) (st : ExecState) :
      ∀ ss : SurfStmtList, isV091CompliantStmtList sc ss = true →
        evalV091StmtList fuel sc st ss = evalCoreStmtList fuel st (eraseStmtList sc ss) := by
    intro ss hcomp
    cases fuel with
    | zero => simp [evalV091StmtList, evalCoreStmtList]
    | succ k =>
      cases ss with
      | nil => simp [evalV091StmtList, evalCoreStmtList, eraseStmtList]
      | cons hd tl =>
        simp only [isV091CompliantStmtList, Bool.and_eq_true] at hcomp
        simp only [evalV091StmtList, eraseStmtList, evalCoreStmtList]
        rw [evalV091Stmt_eq_evalCore k sc st hd hcomp.1]
        cases evalCoreStmt k st (eraseStmt sc hd) with
        | error _ => rfl
        | ok out =>
          simp only [bind, Except.bind]
          cases out with
          | ret _ => rfl
          | normal v st' =>
            cases tl with
            | nil => rfl
            | cons hd2 tl2 =>
              exact evalV091StmtList_eq_evalCore k (stmtNextScope sc hd) st'
                (.cons hd2 tl2) hcomp.2
end

/-! ### 7.3 Master Operational Semantic Preservation Theorems -/

/-- **Theorem 5 (`codemodExpr_preserves_semantics`)**: For every fuel `fuel`, scope `sc`,
    execution state `st`, and semicolon-well-formed legacy expression `e`, strict `v0.9.1`
    evaluation of `codemodExpr sc e` produces the EXACT same outcome as legacy evaluation of `e`. -/
theorem codemodExpr_preserves_semantics (fuel : Nat) (sc : CodemodScope) (st : ExecState)
    (e : SurfExpr) (hwf : legacySemiWFExpr e = true) :
    evalV091Expr fuel sc st (codemodExpr sc e) = evalLegacyExpr fuel sc st e := by
  rw [evalV091Expr_eq_evalCore fuel sc st (codemodExpr sc e) (codemodExpr_compliant sc e hwf),
      eraseExpr_codemod sc e,
      ← evalLegacyExpr_eq_evalCore fuel sc st e hwf]

/-- **Theorem 6 (`codemodStmtList_preserves_semantics`)**: Statement-list semantic preservation
    under any active scope `sc`. -/
theorem codemodStmtList_preserves_semantics (fuel : Nat) (sc : CodemodScope) (st : ExecState)
    (ss : SurfStmtList) (hwf : legacySemiWFStmtList ss = true) :
    evalV091StmtList fuel sc st (codemodStmtList sc ss) = evalLegacyStmtList fuel sc st ss := by
  rw [evalV091StmtList_eq_evalCore fuel sc st (codemodStmtList sc ss)
        (codemodStmtList_compliant sc ss hwf),
      eraseStmtList_codemod sc ss,
      ← evalLegacyStmtList_eq_evalCore fuel sc st ss hwf]

/-- **Master Theorem (`codemod_preserves_semantics`)**:
    For EVERY fuel `fuel`, initial state `st`, and semicolon-well-formed pre-`v0.9.1` program `prog`:
      1. `codemodProgram prog` is strictly `v0.9.1`-compliant,
      2. `codemodProgram` is idempotent (`codemodProgram (codemodProgram prog) = codemodProgram prog`),
      3. `codemodProgram` preserves the canonical Core AST identically, and
      4. Strict `v0.9.1` execution of `codemodProgram prog` produces the EXACT same result
         as legacy execution of `prog` (and both equal canonical Core execution). -/
theorem codemod_preserves_semantics (fuel : Nat) (st : ExecState)
    (prog : SurfStmtList) (hwf : legacySemiWFStmtList prog = true) :
    isV091CompliantStmtList CodemodScope.empty (codemodProgram prog) = true ∧
    codemodProgram (codemodProgram prog) = codemodProgram prog ∧
    eraseStmtList CodemodScope.empty (codemodProgram prog) =
      eraseStmtList CodemodScope.empty prog ∧
    evalV091StmtList fuel CodemodScope.empty st (codemodProgram prog) =
      evalLegacyStmtList fuel CodemodScope.empty st prog ∧
    evalV091StmtList fuel CodemodScope.empty st (codemodProgram prog) =
      evalCoreStmtList fuel st (eraseStmtList CodemodScope.empty prog) := by
  refine ⟨codemod_v091_compliant prog hwf,
          codemod_idempotent prog,
          erase_codemod_eq prog,
          codemodStmtList_preserves_semantics fuel CodemodScope.empty st prog hwf,
          ?_⟩
  simp only [codemodProgram]
  rw [codemodStmtList_preserves_semantics fuel CodemodScope.empty st prog hwf,
      evalLegacyStmtList_eq_evalCore fuel CodemodScope.empty st prog hwf]

/-! ============================================================================
    Section 8: Executable Positive Witnesses (Mirroring `test_codemod_v091_grammar.py`)
    ============================================================================ -/

section PositiveWitnesses

private def V_ACC   : Var := 0
private def V_I     : Var := 1
private def V_OUTER : Var := 2
private def V_TMP   : Var := 3
private def V_X     : Var := 4
private def V_RES   : Var := 5
private def V_R     : Var := 6
private def V_OUT   : Var := 7
private def TAG_ERR : TagId := 1

/-- Witness 1 (`test_06`, `test_12`): Non-bound `if` inside loop strips `;` and dots `.acc`/`.acc'`,
    while outer bound `res = loop ...;` keeps its mandatory `;`. -/
def progWitness1 : SurfStmtList :=
  .cons
    (.letBind V_RES
      (.loopExpr (some V_I)
        (.cons (.mk .dotted V_ACC (.intLit 0)) .nil)
        (.lt (.var V_I) (.intLit 2))
        (.cons
          (.nonBoundIf (.lt (.intLit 0) (.var V_I))
            (.cons (.primedAssign V_ACC (.add (.var V_ACC) (.var V_I)) true) .nil)
            .nil
            true)  -- legacy trailing `;` on non-bound `if`
          .nil)
        V_ACC)
      true)
    (.cons (.returnStmt (.var V_RES) true) .nil)

theorem witness_01_nonbound_if_and_loop_dot :
    isV091CompliantStmtList CodemodScope.empty (codemodProgram progWitness1) = true ∧
    evalV091StmtList 16 CodemodScope.empty ExecState.empty (codemodProgram progWitness1) =
      .ok (.ret (.vInt 1)) ∧
    evalLegacyStmtList 16 CodemodScope.empty ExecState.empty progWitness1 =
      .ok (.ret (.vInt 1)) :=
  ⟨rfl, rfl, rfl⟩

/-- Witness 2 (`test_14`): `initial .acc = acc + 1;` evaluates RHS in outer scope (NOT dotted),
    then dots `.acc` and `.acc'` inside the loop body. -/
def progWitness2 : SurfStmtList :=
  .cons (.letBind V_ACC (.intLit 10) true)
    (.cons
      (.returnStmt
        (.loopExpr (some V_I)
          (.cons (.mk .dotted V_ACC (.add (.var V_ACC) (.intLit 1))) .nil)
          (.lt (.var V_I) (.intLit 2))
          (.cons (.primedAssign V_ACC (.add (.var V_ACC) (.var V_I)) true) .nil)
          V_ACC)
        true)
      .nil)

theorem witness_02_initial_rhs_reads_outer_param :
    isV091CompliantStmtList CodemodScope.empty (codemodProgram progWitness2) = true ∧
    evalV091StmtList 16 CodemodScope.empty ExecState.empty (codemodProgram progWitness2) =
      .ok (.ret (.vInt 12)) ∧
    evalLegacyStmtList 16 CodemodScope.empty ExecState.empty progWitness2 =
      .ok (.ret (.vInt 12)) :=
  ⟨rfl, rfl, rfl⟩

/-- Witness 3 (`test_13`): Mutating method call `out*.push(i);` rewritten to `.out*.push(i);`. -/
def progWitness3 : SurfStmtList :=
  .cons
    (.returnStmt
      (.loopExpr (some V_I)
        (.cons (.mk .dotted V_OUT (.listLit [])) .nil)
        (.lt (.var V_I) (.intLit 3))
        (.cons (.mutCall V_OUT METHOD_PUSH (.var V_I) true) .nil)
        V_OUT)
      true)
    .nil

theorem witness_03_mutating_method_call_dot :
    isV091CompliantStmtList CodemodScope.empty (codemodProgram progWitness3) = true ∧
    evalV091StmtList 24 CodemodScope.empty ExecState.empty (codemodProgram progWitness3) =
      .ok (.ret (.vList [0, 1, 2])) ∧
    evalLegacyStmtList 24 CodemodScope.empty ExecState.empty progWitness3 =
      .ok (.ret (.vList [0, 1, 2])) :=
  ⟨rfl, rfl, rfl⟩

/-- Witness 4 (`test_16`, `test_17`, `test_18`): Member access `r.acc` (untouched field name),
    explicit label `{ outer: r.acc }`, and punned `{ acc: }` unpunned to `{ acc: .acc }`. -/
def progWitness4 : SurfStmtList :=
  .cons (.letBind V_R (.recordLit (.cons (.explicitField V_ACC (.intLit 42)) .nil)) true)
    (.cons
      (.returnStmt
        (.loopExpr (some V_I)
          (.cons (.mk .dotted V_ACC (.intLit 5)) .nil)
          (.lt (.var V_I) (.intLit 1))
          (.cons
            (.letBind V_X
              (.memberAccess
                (.withUpdate (.recordLit (.cons (.punField V_ACC) .nil))
                  (.cons (.explicitField V_OUTER (.memberAccess (.var V_R) V_ACC)) .nil))
                V_ACC)
              true)
            (.cons
              (.primedAssign V_ACC (.add (.var V_X) (.memberAccess (.var V_R) V_ACC)) true)
              .nil))
          V_ACC)
        true)
      .nil)

theorem witness_04_member_access_and_unpun :
    isV091CompliantStmtList CodemodScope.empty (codemodProgram progWitness4) = true ∧
    evalV091StmtList 24 CodemodScope.empty ExecState.empty (codemodProgram progWitness4) =
      .ok (.ret (.vInt 47)) ∧
    evalLegacyStmtList 24 CodemodScope.empty ExecState.empty progWitness4 =
      .ok (.ret (.vInt 47)) :=
  ⟨rfl, rfl, rfl⟩

/-- Witness 5 (`test_19`, `test_20`, `test_21`): Lambda shadowing `map(acc -> acc + 1)` vs
    outer capture `foldl(..., (tmp, res) -> tmp + res + acc)`, plus `match` pattern shadowing. -/
def progWitness5 : SurfStmtList :=
  .cons
    (.returnStmt
      (.loopExpr (some V_I)
        (.cons (.mk .dotted V_ACC (.intLit 10)) .nil)
        (.lt (.var V_I) (.intLit 1))
        (.cons
          (.letBind V_X
            (.foldLam
              (.mapLam (.listLit [1, 2]) V_ACC (.add (.var V_ACC) (.intLit 1)))
              (.matchExpr (.taggedLit TAG_ERR (.intLit 3)) TAG_ERR V_ACC
                (.add (.var V_ACC) (.intLit 1))
                (.var V_ACC))
              V_TMP V_RES
              (.add (.add (.var V_TMP) (.var V_RES)) (.var V_ACC)))
            true)
          (.cons (.primedAssign V_ACC (.var V_X) true) .nil))
        V_ACC)
      true)
    .nil

theorem witness_05_lambda_and_match_shadowing :
    isV091CompliantStmtList CodemodScope.empty (codemodProgram progWitness5) = true ∧
    evalV091StmtList 24 CodemodScope.empty ExecState.empty (codemodProgram progWitness5) =
      .ok (.ret (.vInt 29)) ∧
    evalLegacyStmtList 24 CodemodScope.empty ExecState.empty progWitness5 =
      .ok (.ret (.vInt 29)) :=
  ⟨rfl, rfl, rfl⟩

/-- Witness 6 (`test_22`): Nested block local `acc = acc + 10; acc' = acc;`
    rewrites RHS of `acc = ...` to `.acc + 10`, shadows subsequent read `acc` inside the block,
    keeps primed write `.acc' = acc`, and restores `.acc` after the `if` block exits! -/
def progWitness6 : SurfStmtList :=
  .cons
    (.returnStmt
      (.loopExpr (some V_I)
        (.cons (.mk .dotted V_ACC (.intLit 1)) .nil)
        (.lt (.var V_I) (.intLit 2))
        (.cons
          (.nonBoundIf (.boolLit true)
            (.cons (.letBind V_ACC (.add (.var V_ACC) (.intLit 10)) true)
              (.cons (.primedAssign V_ACC (.var V_ACC) true) .nil))
            .nil
            true)
          .nil)
        V_ACC)
      true)
    .nil

theorem witness_06_nested_local_shadows_read_keeps_primed_write :
    isV091CompliantStmtList CodemodScope.empty (codemodProgram progWitness6) = true ∧
    evalV091StmtList 24 CodemodScope.empty ExecState.empty (codemodProgram progWitness6) =
      .ok (.ret (.vInt 21)) ∧
    evalLegacyStmtList 24 CodemodScope.empty ExecState.empty progWitness6 =
      .ok (.ret (.vInt 21)) :=
  ⟨rfl, rfl, rfl⟩

/-- Witness 7 (`test_23`): Nested loop with private non-dotted `initial acc = 10`
    shadows outer `.acc` while outer `.outer` remains dotted. -/
def progWitness7 : SurfStmtList :=
  .cons
    (.returnStmt
      (.loopExpr (some V_I)
        (.cons (.mk .dotted V_ACC (.intLit 0))
          (.cons (.mk .dotted V_OUTER (.intLit 5)) .nil))
        (.lt (.var V_I) (.intLit 1))
        (.cons
          (.letBind V_X
            (.loopExpr (some V_TMP)
              (.cons (.mk .nonDotted V_ACC (.intLit 10))
                (.cons (.mk .dotted V_RES (.intLit 0)) .nil))
              (.lt (.var V_TMP) (.intLit 1))
              (.cons (.primedAssign V_RES (.add (.var V_ACC) (.var V_OUTER)) true) .nil)
              V_RES)
            true)
          (.cons (.primedAssign V_ACC (.add (.var V_ACC) (.var V_X)) true) .nil))
        V_ACC)
      true)
    .nil

theorem witness_07_nested_loop_nondot_shadow_and_outer_capture :
    isV091CompliantStmtList CodemodScope.empty (codemodProgram progWitness7) = true ∧
    evalV091StmtList 24 CodemodScope.empty ExecState.empty (codemodProgram progWitness7) =
      .ok (.ret (.vInt 15)) ∧
    evalLegacyStmtList 24 CodemodScope.empty ExecState.empty progWitness7 =
      .ok (.ret (.vInt 15)) :=
  ⟨rfl, rfl, rfl⟩

end PositiveWitnesses

/-! ============================================================================
    Section 9: Negative-Control Counterexample Theorems (`¬ ...` / `≠ ...`)
    ============================================================================ -/

section NegativeControls

private def NC_ACC : Var := 0
private def NC_I   : Var := 1
private def NC_X   : Var := 2

/-- **Negative Control 1 (`neg_ctrl_unmigrated_nonbound_if_semi_rejected_by_v091`)**:
    An unmigrated legacy non-bound `if` with trailing `;` (`hasSemi = true`) is accepted by
    `evalLegacy` but deterministically rejected by strict `evalV091` with `.eSynEmptyStmt`
    (`E_SYN_EMPTY_STMT`), whereas `codemodProgram` repairs it cleanly. -/
def ncLegacyNonBoundIfSemi : SurfStmtList :=
  .cons (.nonBoundIf (.boolLit true) (.cons (.letBind NC_X (.intLit 1) true) .nil) .nil true)
    (.cons (.returnStmt (.intLit 7) true) .nil)

theorem neg_ctrl_unmigrated_nonbound_if_semi_rejected_by_v091 :
    evalV091StmtList 32 CodemodScope.empty ExecState.empty ncLegacyNonBoundIfSemi =
      .error .eSynEmptyStmt ∧
    evalLegacyStmtList 32 CodemodScope.empty ExecState.empty ncLegacyNonBoundIfSemi =
      .ok (.ret (.vInt 7)) ∧
    evalV091StmtList 32 CodemodScope.empty ExecState.empty (codemodProgram ncLegacyNonBoundIfSemi) =
      .ok (.ret (.vInt 7)) :=
  ⟨rfl, rfl, rfl⟩

/-- **Negative Control 2 (`neg_ctrl_unmigrated_undotted_acc_rejected_by_v091`)**:
    An unmigrated loop referencing bare `acc` under `initial .acc = 0;` is accepted by
    `evalLegacy` but deterministically rejected by strict `evalV091` with
    `.eSynUndottedFieldRef 0` (`E_SYN_UNDOTTED_FIELD_REF`). -/
def ncLegacyUndottedAcc : SurfStmtList :=
  .cons
    (.returnStmt
      (.loopExpr (some NC_I)
        (.cons (.mk .dotted NC_ACC (.intLit 0)) .nil)
        (.lt (.var NC_I) (.intLit 2))
        (.cons (.primedAssign NC_ACC (.add (.var NC_ACC) (.intLit 3)) true) .nil)
        NC_ACC)
      true)
    .nil

theorem neg_ctrl_unmigrated_undotted_acc_rejected_by_v091 :
    evalV091StmtList 32 CodemodScope.empty ExecState.empty ncLegacyUndottedAcc =
      .error (.eSynUndottedFieldRef NC_ACC) ∧
    evalLegacyStmtList 32 CodemodScope.empty ExecState.empty ncLegacyUndottedAcc =
      .ok (.ret (.vInt 6)) ∧
    evalV091StmtList 32 CodemodScope.empty ExecState.empty (codemodProgram ncLegacyUndottedAcc) =
      .ok (.ret (.vInt 6)) :=
  ⟨rfl, rfl, rfl⟩

/-- **Negative Control 3 (`neg_ctrl_naive_strip_bound_if_breaks_v091`)**:
    A buggy codemod that strips `;` from a BOUND `x = if true { 1 } else { 2 };`
    violates `isV091Compliant` and is rejected by `evalV091` with `.eSynMissingSemi`
    (`E_SYN_MISSING_SEMI`). -/
def ncBuggyStrippedBoundIf : SurfStmtList :=
  .cons
    (.letBind NC_X
      (.boundIf (.boolLit true)
        (.cons (.exprStmt (.intLit 1) true) .nil)
        (.cons (.exprStmt (.intLit 2) true) .nil))
      false)  -- buggy: stripped `;` from bound `if`!
    (.cons (.returnStmt (.var NC_X) true) .nil)

theorem neg_ctrl_naive_strip_bound_if_breaks_v091 :
    isV091CompliantStmtList CodemodScope.empty ncBuggyStrippedBoundIf = false ∧
    evalV091StmtList 32 CodemodScope.empty ExecState.empty ncBuggyStrippedBoundIf =
      .error .eSynMissingSemi :=
  ⟨rfl, rfl⟩

/-- **Negative Control 4 (`neg_ctrl_naive_dot_ignores_lambda_shadow_corrupts_semantics`)**:
    A buggy codemod that blindly dots `acc` inside `xs.map(acc -> acc + 1)` without
    shadowing the lambda parameter produces `[101, 101]` instead of `[2, 3]`,
    breaking semantic preservation (`evalV091 ≠ evalLegacy`). -/
def ncExprOrigLambdaShadow : SurfExpr :=
  .mapLam (.listLit [1, 2]) NC_ACC (.add (.var NC_ACC) (.intLit 1))

def ncExprBuggyLambdaDot : SurfExpr :=
  .mapLam (.listLit [1, 2]) NC_ACC (.add (.dotVar NC_ACC) (.intLit 1))

theorem neg_ctrl_naive_dot_ignores_lambda_shadow_corrupts_semantics :
    let sc : CodemodScope := ⟨[NC_ACC], [NC_ACC]⟩
    let st : ExecState := { ExecState.empty with dotCurr := [(NC_ACC, .vInt 100)] }
    evalV091Expr 32 sc st ncExprBuggyLambdaDot ≠ evalLegacyExpr 32 sc st ncExprOrigLambdaShadow := by
  intro sc st h
  have h1 : evalV091Expr 32 sc st ncExprBuggyLambdaDot = .ok (.vList [101, 101]) := rfl
  have h2 : evalLegacyExpr 32 sc st ncExprOrigLambdaShadow = .ok (.vList [2, 3]) := rfl
  rw [h1, h2] at h
  cases h

/-- **Negative Control 5 (`neg_ctrl_naive_dot_ignores_local_shadow_corrupts_semantics`)**:
    A buggy codemod that fails to shadow reads after `acc = .acc + 10;` rewrites
    `.acc' = acc;` to `.acc' = .acc;`, leaving `.acc` at `1` instead of `11`! -/
def ncBuggyLocalShadow : SurfStmtList :=
  .cons
    (.returnStmt
      (.loopExpr (some NC_I)
        (.cons (.mk .dotted NC_ACC (.intLit 1)) .nil)
        (.lt (.var NC_I) (.intLit 1))
        (.cons
          (.nonBoundIf (.boolLit true)
            (.cons (.letBind NC_ACC (.add (.dotVar NC_ACC) (.intLit 10)) true)
              (.cons (.dotPrimedAssign NC_ACC (.dotVar NC_ACC) true) .nil)) -- buggy `.acc`!
            .nil
            false)
          .nil)
        NC_ACC)
      true)
    .nil

def ncOrigLocalShadow : SurfStmtList :=
  .cons
    (.returnStmt
      (.loopExpr (some NC_I)
        (.cons (.mk .dotted NC_ACC (.intLit 1)) .nil)
        (.lt (.var NC_I) (.intLit 1))
        (.cons
          (.nonBoundIf (.boolLit true)
            (.cons (.letBind NC_ACC (.add (.var NC_ACC) (.intLit 10)) true)
              (.cons (.primedAssign NC_ACC (.var NC_ACC) true) .nil))
            .nil
            true)
          .nil)
        NC_ACC)
      true)
    .nil

theorem neg_ctrl_naive_dot_ignores_local_shadow_corrupts_semantics :
    evalV091StmtList 32 CodemodScope.empty ExecState.empty ncBuggyLocalShadow ≠
      evalLegacyStmtList 32 CodemodScope.empty ExecState.empty ncOrigLocalShadow := by
  intro h
  have h1 : evalV091StmtList 32 CodemodScope.empty ExecState.empty ncBuggyLocalShadow =
      .ok (.ret (.vInt 1)) := rfl
  have h2 : evalLegacyStmtList 32 CodemodScope.empty ExecState.empty ncOrigLocalShadow =
      .ok (.ret (.vInt 11)) := rfl
  rw [h1, h2] at h
  cases h

/-- **Negative Control 6 (`neg_ctrl_naive_dot_rewrites_initial_rhs_corrupts_semantics`)**:
    A buggy codemod that rewrites `initial .acc = acc + 1;` to `initial .acc = .acc + 1;`
    fails with `.unboundLoopField 0` instead of reading outer local `acc = 10`. -/
def ncBuggyInitialRhsDot : SurfStmtList :=
  .cons (.letBind NC_ACC (.intLit 10) true)
    (.cons
      (.returnStmt
        (.loopExpr (some NC_I)
          (.cons (.mk .dotted NC_ACC (.add (.dotVar NC_ACC) (.intLit 1))) .nil) -- buggy `.acc` in RHS!
          (.lt (.var NC_I) (.intLit 1))
          (.cons (.dotPrimedAssign NC_ACC (.dotVar NC_ACC) true) .nil)
          NC_ACC)
        true)
      .nil)

def ncOrigInitialRhs : SurfStmtList :=
  .cons (.letBind NC_ACC (.intLit 10) true)
    (.cons
      (.returnStmt
        (.loopExpr (some NC_I)
          (.cons (.mk .dotted NC_ACC (.add (.var NC_ACC) (.intLit 1))) .nil)
          (.lt (.var NC_I) (.intLit 1))
          (.cons (.primedAssign NC_ACC (.var NC_ACC) true) .nil)
          NC_ACC)
        true)
      .nil)

theorem neg_ctrl_naive_dot_rewrites_initial_rhs_corrupts_semantics :
    evalV091StmtList 32 CodemodScope.empty ExecState.empty ncBuggyInitialRhsDot ≠
      evalLegacyStmtList 32 CodemodScope.empty ExecState.empty ncOrigInitialRhs := by
  intro h
  have h1 : evalV091StmtList 32 CodemodScope.empty ExecState.empty ncBuggyInitialRhsDot =
      .error (.unboundLoopField NC_ACC) := rfl
  have h2 : evalLegacyStmtList 32 CodemodScope.empty ExecState.empty ncOrigInitialRhs =
      .ok (.ret (.vInt 11)) := rfl
  rw [h1, h2] at h
  cases h

end NegativeControls

/-! ============================================================================
    Section 10: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.V091CodemodAstPreserveSound.codemod_v091_compliant' depends on axioms: [propext] -/
#guard_msgs in
#print axioms codemod_v091_compliant

/-- info: 'ZedVerify.V091CodemodAstPreserveSound.codemod_idempotent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms codemod_idempotent

/-- info: 'ZedVerify.V091CodemodAstPreserveSound.codemod_fixpoint_of_compliant' depends on axioms: [propext] -/
#guard_msgs in
#print axioms codemod_fixpoint_of_compliant

/-- info: 'ZedVerify.V091CodemodAstPreserveSound.erase_codemod_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms erase_codemod_eq

/-- info: 'ZedVerify.V091CodemodAstPreserveSound.codemodExpr_preserves_semantics' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms codemodExpr_preserves_semantics

/-- info: 'ZedVerify.V091CodemodAstPreserveSound.codemodStmtList_preserves_semantics' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms codemodStmtList_preserves_semantics

/-- info: 'ZedVerify.V091CodemodAstPreserveSound.codemod_preserves_semantics' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms codemod_preserves_semantics

/-- info: 'ZedVerify.V091CodemodAstPreserveSound.neg_ctrl_unmigrated_nonbound_if_semi_rejected_by_v091' depends on axioms: [propext] -/
#guard_msgs in
#print axioms neg_ctrl_unmigrated_nonbound_if_semi_rejected_by_v091

/-- info: 'ZedVerify.V091CodemodAstPreserveSound.neg_ctrl_naive_dot_ignores_lambda_shadow_corrupts_semantics' depends on axioms: [propext] -/
#guard_msgs in
#print axioms neg_ctrl_naive_dot_ignores_lambda_shadow_corrupts_semantics

/-- info: 'ZedVerify.V091CodemodAstPreserveSound.neg_ctrl_naive_dot_ignores_local_shadow_corrupts_semantics' depends on axioms: [propext] -/
#guard_msgs in
#print axioms neg_ctrl_naive_dot_ignores_local_shadow_corrupts_semantics

/-- info: 'ZedVerify.V091CodemodAstPreserveSound.neg_ctrl_naive_dot_rewrites_initial_rhs_corrupts_semantics' depends on axioms: [propext] -/
#guard_msgs in
#print axioms neg_ctrl_naive_dot_rewrites_initial_rhs_corrupts_semantics

end ZedVerify.V091CodemodAstPreserveSound
