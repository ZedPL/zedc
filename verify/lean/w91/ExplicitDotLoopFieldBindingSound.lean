/-
  Wave 91 (`w91_lean_13_dot_acc_explicit`) — Unambiguity and Shadowing-Freedom of
  Explicit `.acc` / `.acc'` Generation-Loop Field Bindings vs Block-Local Variables
  (`verify/lean/w91/ExplicitDotLoopFieldBindingSound.lean`).

  Standalone, zero-trust Lean 4 proof (pure core `Init` only; zero external imports;
  zero `sorry`, `admit`, `axiom`, `unsafe`, `partial`, or `native_decide`).

  Grounded in ZedPL's normative `DotAssign` (`R9-04`) generation-loop specification:
    * `design/03-core-calculus-and-semantics/04-generations-and-recursion.md` §4.1
    * `design/03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks-part2.md`
    * `zed/selfhost/check/gen/dot_loop.zed` (`LoopGenExposure`, `collect_loop_gen_exposure`)
    * `zed/selfhost/check/block_check/branches_loop.zed`, `zed/selfhost/diag/diag_catalog_part3.zed`
      (`E_BLOCK_BARE_WITH_EXPOSED`, `E_DOT_ON_STATE_UPDATE`), `zed/selfhost/diag/diag_catalog_part2a.zed`
      (`E_RES_DUPLICATE`), and `zed/selfhost/check/gen/loop_check.zed` (`E_GEN_PRIMED_READ`)

  Formalizes and proves:
    1. Scoped key-value store algebra (`storeGet`, `storeSet`, `storeMerge`) with exact
       lookup, commutativity, and left-biased overlay lemmas.
    2. Syntactic & semantic namespace separation between explicit dot-prefixed generation
       field references (`.acc` / `.acc'`), bare primed references (`acc'`), and block-local
       / step-local variables (`bareLocal`), with distinct record keys `FieldKey.base` vs
       `FieldKey.primed`.
    3. Static resolution & well-formedness (`LoopDeclTable.WellFormed`, `resolveRead`,
       `resolveWrite`):
         - `.acc` always resolves deterministically to `genPrevSlot` (generation `t - 1`),
           independent of enclosing block-local or step-local variables.
         - `.acc'` always resolves deterministically to `genNextSlot` (generation `t`) in
           step bodies, and fails closed with `errPrimedReadInWhileGuard` (`E_GEN_PRIMED_READ`)
           in pre-step `while` guards.
         - Top-level `.acc' = e` resolves strictly to `genNextSlot`, whereas nested `.acc' = e`
           inside `if`/`match` or outside a loop fails closed with `errDotOnNestedStateUpdate`
           (`E_DOT_ON_STATE_UPDATE`).
         - Bare local bindings cannot shadow declared generation variables
           (`errGenNameShadowedByLocal`), and dot-exposed vs bare local writes target
           provably disjoint slots.
    4. Big-step operational semantics (`evalExpr`, `evalStmt`, `evalStmts`, `commitGeneration`,
       `runLoop`, `extractFinalRecord`) including nested block-local scopes (`nestedBlock`)
       and automatic carry-forward of unwritten generation variables:
         - Outer block-local environment invariance across arbitrary multi-iteration loops.
         - Mid-step `genPrev` immutability (no in-place clobbering before commit).
         - Exact carry-forward and promotion laws for `commitGeneration`.
         - Nested block-local isolation (inner `{ acc = ...; }` never clobbers `genPrev` or
           leaks into outer step-locals or `extractFinalRecord`).
         - End-to-end multi-iteration non-interference: arbitrarily mutating or replacing
           enclosing block-locals leaves `genPrev` and `extractFinalRecord` bit-for-bit
           identical for dot-self-contained loop bodies.
         - Exact final-record key membership & private/outer exclusion.
         - Form 3 bare `acc` (`s_{N-1}`) vs `acc'` (`s_N`) distinction and four-form
           exclusivity (`E_BLOCK_BARE_WITH_EXPOSED`).
    5. Eight negative-control counterexample theorems (`neg_ctrl_*`) refuting buggy
       compiler variants.
    6. Ten executable `rfl`/`decide` witnesses and zero-trust `#guard_msgs in #print axioms`
       audits.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/w91/ExplicitDotLoopFieldBindingSound.lean
-/

namespace ZedVerify.W91.ExplicitDotLoopFieldBindingSound

/-! ## Section 1: Identifiers, Values, Scoped Stores & Overlay Algebra -/

abbrev Ident := String
abbrev Val := Int
abbrev Store := List (Ident × Val)

/-- Look up the first binding of `x` in an association-list store. -/
def storeGet : Store → Ident → Option Val
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else storeGet rest x

/-- Functional update of `x` in `s`, preserving first-match semantics. -/
def storeSet : Store → Ident → Val → Store
  | [], x, v => [(x, v)]
  | (k, cur) :: rest, x, v =>
      if k == x then (k, v) :: rest else (k, cur) :: storeSet rest x v

/-- Boolean membership predicate for a store key. -/
def storeHas (s : Store) (x : Ident) : Bool :=
  (storeGet s x).isSome

/-- List of keys present in a store. -/
def storeKeys (s : Store) : List Ident :=
  s.map Prod.fst

/-- Left-biased deduplicating store merge: entries in `hi` override entries in `lo`;
    entries absent from `hi` carry forward from `lo` without growing the list. -/
def storeMerge : Store → Store → Store
  | [], lo => lo
  | (k, v) :: rest, lo => storeSet (storeMerge rest lo) k v

theorem storeGet_nil (x : Ident) : storeGet [] x = none := rfl

theorem storeGet_set_same (s : Store) (x : Ident) (v : Val) :
    storeGet (storeSet s x v) x = some v := by
  induction s with
  | nil =>
      simp [storeSet, storeGet]
  | cons hd tl ih =>
      rcases hd with ⟨k, cur⟩
      by_cases h : k = x
      · subst h
        simp [storeSet, storeGet]
      · have hne : (k == x) = false := beq_false_of_ne h
        simp [storeSet, storeGet, hne, ih]

theorem storeGet_set_other (s : Store) {x y : Ident} (hxy : x ≠ y) (v : Val) :
    storeGet (storeSet s x v) y = storeGet s y := by
  induction s with
  | nil =>
      have hne : (x == y) = false := beq_false_of_ne hxy
      simp [storeSet, storeGet, hne]
  | cons hd tl ih =>
      rcases hd with ⟨k, cur⟩
      by_cases hkx : k = x
      · subst hkx
        have hne : (k == y) = false := beq_false_of_ne hxy
        simp [storeSet, storeGet, hne]
      · have hne1 : (k == x) = false := beq_false_of_ne hkx
        by_cases hky : k = y
        · subst hky
          simp [storeSet, storeGet, hne1]
        · have hne2 : (k == y) = false := beq_false_of_ne hky
          simp [storeSet, storeGet, hne1, hne2, ih]

theorem storeHas_set_same (s : Store) (x : Ident) (v : Val) :
    storeHas (storeSet s x v) x = true := by
  simp [storeHas, storeGet_set_same]

theorem storeHas_set_other (s : Store) {x y : Ident} (hxy : x ≠ y) (v : Val) :
    storeHas (storeSet s x v) y = storeHas s y := by
  simp [storeHas, storeGet_set_other s hxy v]

theorem storeGet_merge_left (hi lo : Store) (x : Ident) (v : Val)
    (h : storeGet hi x = some v) :
    storeGet (storeMerge hi lo) x = some v := by
  induction hi with
  | nil =>
      simp [storeGet] at h
  | cons hd tl ih =>
      rcases hd with ⟨k, cur⟩
      by_cases hkx : k = x
      · subst hkx
        simp only [storeGet, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact storeGet_set_same (storeMerge tl lo) k cur
      · have hne : (k == x) = false := beq_false_of_ne hkx
        simp only [storeGet, hne, Bool.false_eq_true, ↓reduceIte] at h
        rw [storeMerge, storeGet_set_other (storeMerge tl lo) hkx cur]
        exact ih h

theorem storeGet_merge_right (hi lo : Store) (x : Ident)
    (h : storeGet hi x = none) :
    storeGet (storeMerge hi lo) x = storeGet lo x := by
  induction hi with
  | nil =>
      rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, cur⟩
      by_cases hkx : k = x
      · subst hkx
        simp [storeGet] at h
      · have hne : (k == x) = false := beq_false_of_ne hkx
        simp only [storeGet, hne, Bool.false_eq_true, ↓reduceIte] at h
        rw [storeMerge, storeGet_set_other (storeMerge tl lo) hkx cur]
        exact ih h

theorem storeGet_merge_eq (hi lo : Store) (x : Ident) :
    storeGet (storeMerge hi lo) x =
      match storeGet hi x with
      | some v => some v
      | none => storeGet lo x := by
  cases h : storeGet hi x with
  | some v => exact storeGet_merge_left hi lo x v h
  | none => exact storeGet_merge_right hi lo x h

/-! ## Section 2: Syntax, Field Keys, Nesting Context & Declaration Metadata -/

/-- Final-frame record keys distinguish base `.acc` from primed `.acc'` syntactically. -/
inductive FieldKey where
  | base (name : Ident)
  | primed (name : Ident)
  deriving DecidableEq, Repr

theorem fieldKey_base_ne_primed (x y : Ident) :
    FieldKey.base x ≠ FieldKey.primed y := by
  intro h
  cases h

/-- Name references appearing in expressions inside a `loop` body or guard. -/
inductive NameRef where
  /-- Bare identifier `x`: lexical lookup (`stepLocals` > `genPrev` > `outer`). -/
  | bareLocal (name : Ident)
  /-- Bare primed identifier `x'`: reads current-step `genNext` (frame `t`). -/
  | barePrimed (name : Ident)
  /-- Explicit dot-prefixed base field `.acc`: strictly reads `genPrev` (frame `t - 1`). -/
  | dotFieldBase (name : Ident)
  /-- Explicit dot-prefixed primed field `.acc'`: strictly reads `genNext` (frame `t`). -/
  | dotFieldPrimed (name : Ident)
  deriving DecidableEq, Repr

/-- Write targets on the LHS of a binding statement inside a `loop`. -/
inductive WriteTarget where
  /-- Bare step-local binding `tmp = e;`. -/
  | localBind (name : Ident)
  /-- Top-level dot-exposed step-local binding `.y = e;`. -/
  | dotStepLocal (name : Ident)
  /-- Private primed generation update `acc' = e;`. -/
  | primedUpdate (name : Ident)
  /-- Explicit top-level dot-exposed primed generation update `.acc' = e;`. -/
  | dotPrimedUpdate (name : Ident)
  deriving DecidableEq, Repr

/-- Lexical nesting context for `E_DOT_ON_STATE_UPDATE` enforcement. -/
inductive NestCtx where
  | topLevelLoop
  | nestedBranch
  | outsideLoop
  deriving DecidableEq, Repr

/-- Static loop declaration table mirroring `LoopGenExposure` in
    `zed/selfhost/check/gen/dot_loop.zed`. -/
structure LoopDeclTable where
  /-- All generation variables declared by `initial` in this loop. -/
  genVars : List Ident
  /-- Generation variables exposed as `.x` via `initial .x = e0;`. -/
  exposedBase : List Ident
  /-- Generation variables exposed as `.x'` via top-level `.x' = e;`. -/
  exposedPrimed : List Ident
  /-- Step-local bindings exposed as `.y` via top-level `.y = e;`. -/
  exposedStepLocals : List Ident
  /-- Private step-local bindings `tmp = e;`. -/
  privateStepLocals : List Ident
  deriving DecidableEq, Repr

/-- Static well-formedness of a `LoopDeclTable`:
    1. Every `.x` in `exposedBase` is a declared generation variable.
    2. Every `.x'` in `exposedPrimed` is a declared generation variable.
    3. Generation variables are disjoint from both exposed and private step-locals.
    4. Exposed step-locals are disjoint from private step-locals (`E_RES_DUPLICATE`). -/
structure LoopDeclTable.WellFormed (tbl : LoopDeclTable) : Prop where
  exposedBase_sub : ∀ x, x ∈ tbl.exposedBase → x ∈ tbl.genVars
  exposedPrimed_sub : ∀ x, x ∈ tbl.exposedPrimed → x ∈ tbl.genVars
  gen_disj_exposedStep : ∀ x, x ∈ tbl.genVars → x ∉ tbl.exposedStepLocals
  gen_disj_privateStep : ∀ x, x ∈ tbl.genVars → x ∉ tbl.privateStepLocals
  exposedStep_disj_privateStep : ∀ x, x ∈ tbl.exposedStepLocals → x ∉ tbl.privateStepLocals

/-- Decidable well-formedness checker matching `LoopDeclTable.WellFormed`. -/
def checkDeclTableWF (tbl : LoopDeclTable) : Bool :=
  tbl.exposedBase.all (fun x => tbl.genVars.contains x) &&
  tbl.exposedPrimed.all (fun x => tbl.genVars.contains x) &&
  tbl.genVars.all (fun x => !tbl.exposedStepLocals.contains x && !tbl.privateStepLocals.contains x) &&
  tbl.exposedStepLocals.all (fun x => !tbl.privateStepLocals.contains x)

/-! ## Section 3: Static Resolution, Unambiguity & Shadowing-Freedom Theorems -/

/-- Target slot or static diagnostic produced by name/binding resolution. -/
inductive ResolvedTarget where
  | genPrevSlot (name : Ident)
  | genNextSlot (name : Ident)
  | stepLocalSlot (name : Ident)
  | outerLocalSlot (name : Ident)
  | errUnexposedDotField (key : FieldKey)
  | errDotOnNestedStateUpdate (name : Ident)
  | errDuplicateBinding (name : Ident)
  | errGenNameShadowedByLocal (name : Ident)
  | errPrimedReadInWhileGuard (name : Ident)
  | errUndeclaredGenVar (name : Ident)
  | errUnboundName (name : Ident)
  deriving DecidableEq, Repr

/-- Deterministic static resolution of a `NameRef`.
    - `.acc` (`dotFieldBase`) checks ONLY `tbl.exposedBase` (never `outerKeys` or step-locals).
    - `.acc'` (`dotFieldPrimed`) rejects pre-step `while` guards (`E_GEN_PRIMED_READ`) and
      otherwise checks ONLY `tbl.exposedPrimed` (never `genPrev`, `outerKeys`, or step-locals).
    - `barePrimed` rejects pre-step `while` guards and checks ONLY `tbl.genVars`.
    - `bareLocal` resolves lexically: step-locals > `genVars` > `outerKeys`. -/
def resolveRead (tbl : LoopDeclTable) (inWhileGuard : Bool)
    (outerKeys : List Ident) : NameRef → ResolvedTarget
  | .dotFieldBase x =>
      if tbl.exposedBase.contains x then
        .genPrevSlot x
      else
        .errUnexposedDotField (.base x)
  | .dotFieldPrimed x =>
      if inWhileGuard then
        .errPrimedReadInWhileGuard x
      else if tbl.exposedPrimed.contains x then
        .genNextSlot x
      else
        .errUnexposedDotField (.primed x)
  | .barePrimed x =>
      if inWhileGuard then
        .errPrimedReadInWhileGuard x
      else if tbl.genVars.contains x then
        .genNextSlot x
      else
        .errUndeclaredGenVar x
  | .bareLocal x =>
      if tbl.exposedStepLocals.contains x || tbl.privateStepLocals.contains x then
        .stepLocalSlot x
      else if tbl.genVars.contains x then
        .genPrevSlot x
      else if outerKeys.contains x then
        .outerLocalSlot x
      else
        .errUnboundName x

/-- Deterministic static resolution of a `WriteTarget` under nesting context `ctx`.
    - `dotPrimedUpdate` (`.acc' = e`) is allowed ONLY at `topLevelLoop` for `x ∈ tbl.exposedPrimed`;
      any nested or outside-loop occurrence fails closed with `errDotOnNestedStateUpdate`.
    - `primedUpdate` (`acc' = e`) is allowed inside `topLevelLoop` or `nestedBranch` for `x ∈ tbl.genVars`.
    - `localBind` (`tmp = e`) cannot shadow any declared `genVar` or `exposedStepLocal`.
    - `dotStepLocal` (`.y = e`) is allowed at `topLevelLoop` for `y ∈ tbl.exposedStepLocals`
      and cannot shadow `genVars` or `privateStepLocals`. -/
def resolveWrite (tbl : LoopDeclTable) (ctx : NestCtx) : WriteTarget → ResolvedTarget
  | .dotPrimedUpdate x =>
      match ctx with
      | .topLevelLoop =>
          if tbl.exposedPrimed.contains x then
            .genNextSlot x
          else
            .errUnexposedDotField (.primed x)
      | .nestedBranch => .errDotOnNestedStateUpdate x
      | .outsideLoop => .errDotOnNestedStateUpdate x
  | .primedUpdate x =>
      match ctx with
      | .outsideLoop => .errUndeclaredGenVar x
      | _ =>
          if tbl.genVars.contains x then
            .genNextSlot x
          else
            .errUndeclaredGenVar x
  | .dotStepLocal x =>
      match ctx with
      | .topLevelLoop =>
          if tbl.genVars.contains x then
            .errGenNameShadowedByLocal x
          else if tbl.privateStepLocals.contains x then
            .errDuplicateBinding x
          else if tbl.exposedStepLocals.contains x then
            .stepLocalSlot x
          else
            .errUnexposedDotField (.base x)
      | _ => .errDotOnNestedStateUpdate x
  | .localBind x =>
      if tbl.genVars.contains x then
        .errGenNameShadowedByLocal x
      else if tbl.exposedStepLocals.contains x then
        .errDuplicateBinding x
      else
        .stepLocalSlot x

/-- Theorem 1 (Unambiguity of `.acc` reads):
    Every explicit dot-prefixed base field read `.acc` for `acc ∈ tbl.exposedBase`
    resolves deterministically to `genPrevSlot acc`, regardless of `inWhileGuard`
    and regardless of any colliding names in `outerKeys`. -/
theorem resolveRead_dotFieldBase_unambiguous
    (tbl : LoopDeclTable) (inWhileGuard : Bool) (outerKeys : List Ident)
    {x : Ident} (hx : x ∈ tbl.exposedBase) :
    resolveRead tbl inWhileGuard outerKeys (.dotFieldBase x) = .genPrevSlot x := by
  simp [resolveRead, hx]

/-- Theorem 2 (Unambiguity of `.acc'` reads):
    Outside a pre-step `while` guard, every explicit dot-prefixed primed read `.acc'`
    for `acc ∈ tbl.exposedPrimed` resolves deterministically to `genNextSlot acc`,
    regardless of any colliding names in `outerKeys`. -/
theorem resolveRead_dotFieldPrimed_unambiguous
    (tbl : LoopDeclTable) (outerKeys : List Ident)
    {x : Ident} (hx : x ∈ tbl.exposedPrimed) :
    resolveRead tbl false outerKeys (.dotFieldPrimed x) = .genNextSlot x := by
  simp [resolveRead, hx]

/-- Theorem 3 (`E_GEN_PRIMED_READ` in pre-step `while` guard):
    Reading `.acc'` (or bare `acc'`) inside a pre-step `while` guard always fails closed
    with `errPrimedReadInWhileGuard`, never silently reading `genPrev` or `outer`. -/
theorem resolveRead_dotFieldPrimed_rejected_in_while
    (tbl : LoopDeclTable) (outerKeys : List Ident) (x : Ident) :
    resolveRead tbl true outerKeys (.dotFieldPrimed x) = .errPrimedReadInWhileGuard x := by
  rfl

theorem resolveRead_barePrimed_rejected_in_while
    (tbl : LoopDeclTable) (outerKeys : List Ident) (x : Ident) :
    resolveRead tbl true outerKeys (.barePrimed x) = .errPrimedReadInWhileGuard x := by
  rfl

/-- Theorem 4 (Shadowing-freedom of `.acc` and `.acc'` reads):
    Explicit `.acc` and `.acc'` resolution is completely invariant under arbitrary
    changes to the enclosing block-local environment `outerKeys`. -/
theorem resolveRead_dotFieldBase_outer_invariant
    (tbl : LoopDeclTable) (inWhileGuard : Bool) (outer1 outer2 : List Ident) (x : Ident) :
    resolveRead tbl inWhileGuard outer1 (.dotFieldBase x) =
      resolveRead tbl inWhileGuard outer2 (.dotFieldBase x) := by
  rfl

theorem resolveRead_dotFieldPrimed_outer_invariant
    (tbl : LoopDeclTable) (inWhileGuard : Bool) (outer1 outer2 : List Ident) (x : Ident) :
    resolveRead tbl inWhileGuard outer1 (.dotFieldPrimed x) =
      resolveRead tbl inWhileGuard outer2 (.dotFieldPrimed x) := by
  rfl

/-- Theorem 5 (Never hijacked by outer or step-local slots):
    `.dotFieldBase x` never resolves to `.outerLocalSlot` or `.stepLocalSlot`,
    and `.dotFieldPrimed x` never resolves to `.outerLocalSlot`, `.stepLocalSlot`, or `.genPrevSlot`. -/
theorem resolveRead_dotFieldBase_never_outer_or_step
    (tbl : LoopDeclTable) (g : Bool) (outerKeys : List Ident) (x y : Ident) :
    resolveRead tbl g outerKeys (.dotFieldBase x) ≠ .outerLocalSlot y ∧
    resolveRead tbl g outerKeys (.dotFieldBase x) ≠ .stepLocalSlot y := by
  simp only [resolveRead]
  cases tbl.exposedBase.contains x <;> simp

theorem resolveRead_dotFieldPrimed_never_outer_step_or_prev
    (tbl : LoopDeclTable) (g : Bool) (outerKeys : List Ident) (x y : Ident) :
    resolveRead tbl g outerKeys (.dotFieldPrimed x) ≠ .outerLocalSlot y ∧
    resolveRead tbl g outerKeys (.dotFieldPrimed x) ≠ .stepLocalSlot y ∧
    resolveRead tbl g outerKeys (.dotFieldPrimed x) ≠ .genPrevSlot y := by
  simp only [resolveRead]
  cases g <;> cases tbl.exposedPrimed.contains x <;> simp

/-- Theorem 6 (Top-level `.acc' = e` write unambiguity vs nested `E_DOT_ON_STATE_UPDATE`):
    Top-level `.acc' = e` resolves strictly to `genNextSlot acc`, whereas any `.acc' = e`
    inside a nested branch or outside a loop is rejected with `errDotOnNestedStateUpdate`. -/
theorem resolveWrite_dotPrimed_topLevel_unambiguous
    (tbl : LoopDeclTable) {x : Ident} (hx : x ∈ tbl.exposedPrimed) :
    resolveWrite tbl .topLevelLoop (.dotPrimedUpdate x) = .genNextSlot x := by
  simp [resolveWrite, hx]

theorem resolveWrite_dotPrimed_nested_rejected
    (tbl : LoopDeclTable) (x : Ident) :
    resolveWrite tbl .nestedBranch (.dotPrimedUpdate x) = .errDotOnNestedStateUpdate x := by
  rfl

theorem resolveWrite_dotPrimed_outside_rejected
    (tbl : LoopDeclTable) (x : Ident) :
    resolveWrite tbl .outsideLoop (.dotPrimedUpdate x) = .errDotOnNestedStateUpdate x := by
  rfl

/-- Theorem 7 (Block-local / step-local writes cannot shadow generation variables):
    Writing a bare `localBind x` when `x ∈ tbl.genVars` always fails closed with
    `errGenNameShadowedByLocal x`, and writing `localBind x` when `x ∈ tbl.exposedStepLocals`
    fails closed with `errDuplicateBinding x` (`E_RES_DUPLICATE`). -/
theorem resolveWrite_localBind_cannot_shadow_genVar
    (tbl : LoopDeclTable) (ctx : NestCtx) {x : Ident} (hx : x ∈ tbl.genVars) :
    resolveWrite tbl ctx (.localBind x) = .errGenNameShadowedByLocal x := by
  simp [resolveWrite, hx]

theorem resolveWrite_localBind_rejects_duplicate_exposed
    (tbl : LoopDeclTable) (hwf : tbl.WellFormed) (ctx : NestCtx)
    {x : Ident} (hx : x ∈ tbl.exposedStepLocals) :
    resolveWrite tbl ctx (.localBind x) = .errDuplicateBinding x := by
  have hnotgen : x ∉ tbl.genVars := fun hgen => hwf.gen_disj_exposedStep x hgen hx
  simp [resolveWrite, hnotgen, hx]

/-- Theorem 8 (Disjointness of `.acc'` writes and bare local writes):
    For any valid top-level `.acc'` write and any valid `localBind y` write under a
    well-formed declaration table, the resolved targets are provably distinct slots. -/
theorem resolveWrite_dotPrimed_disjoint_from_localBind
    (tbl : LoopDeclTable) (ctx : NestCtx)
    {x y : Ident} (hx : x ∈ tbl.exposedPrimed)
    (hy1 : y ∉ tbl.genVars) (hy2 : y ∉ tbl.exposedStepLocals) :
    resolveWrite tbl .topLevelLoop (.dotPrimedUpdate x) ≠
      resolveWrite tbl ctx (.localBind y) := by
  simp [resolveWrite, hx, hy1, hy2]

/-! ## Section 4: Operational Semantics, Nested Block Isolation & Non-Interference -/

/-- Expression language for loop bodies, conditions, and Form 3 return tails. -/
inductive Expr where
  | lit (n : Val)
  | ref (r : NameRef)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | ite (cond tBranch fBranch : Expr)
  deriving DecidableEq, Repr

/-- Loop body statements, including conditional branches and nested block-local scopes. -/
inductive LoopStmt where
  | assign (ctx : NestCtx) (lhs : WriteTarget) (rhs : Expr)
  | ifBranch (cond : Expr) (thenStmts : List LoopStmt) (elseStmts : List LoopStmt)
  /-- Nested block `{ local1 = e1; ...; innerStmts }` whose bare locals live in an
      isolated inner scope that never escapes to `genPrev`, outer `stepLocals`, or `outer`. -/
  | nestedBlock (blockLocals : List (Ident × Expr)) (innerStmts : List LoopStmt)

/-- Runtime state of a generation loop during step `t`. -/
structure LoopState where
  /-- Enclosing block-local variables outside the loop (strictly read-only to loop). -/
  outer : Store
  /-- Committed generation `t - 1` (or `initial` values at `t = 0`). -/
  genPrev : Store
  /-- Generation `t` being constructed during the current step. -/
  genNext : Store
  /-- Top-level step-local variables for the current step. -/
  stepLocals : Store
  deriving DecidableEq, Repr

/-- Evaluate an expression under `tbl`, `inWhileGuard`, `st`, and an optional nested
    block-local environment `innerLocals` (which can only satisfy `bareLocal`, NEVER
    explicit `.acc` / `.acc'` dot-field references). -/
def evalExpr (tbl : LoopDeclTable) (inWhileGuard : Bool)
    (st : LoopState) (innerLocals : Store := []) : Expr → Option Val
  | .lit n => some n
  | .ref r =>
      match r with
      | .bareLocal x =>
          match storeGet innerLocals x with
          | some v => some v
          | none =>
              match resolveRead tbl inWhileGuard (storeKeys st.outer) (.bareLocal x) with
              | .stepLocalSlot k => storeGet st.stepLocals k
              | .genPrevSlot k => storeGet st.genPrev k
              | .outerLocalSlot k => storeGet st.outer k
              | _ => none
      | _ =>
          match resolveRead tbl inWhileGuard (storeKeys st.outer) r with
          | .genPrevSlot k => storeGet st.genPrev k
          | .genNextSlot k => storeGet st.genNext k
          | .stepLocalSlot k => storeGet st.stepLocals k
          | .outerLocalSlot k => storeGet st.outer k
          | _ => none
  | .add a b =>
      match evalExpr tbl inWhileGuard st innerLocals a,
            evalExpr tbl inWhileGuard st innerLocals b with
      | some va, some vb => some (va + vb)
      | _, _ => none
  | .sub a b =>
      match evalExpr tbl inWhileGuard st innerLocals a,
            evalExpr tbl inWhileGuard st innerLocals b with
      | some va, some vb => some (va - vb)
      | _, _ => none
  | .mul a b =>
      match evalExpr tbl inWhileGuard st innerLocals a,
            evalExpr tbl inWhileGuard st innerLocals b with
      | some va, some vb => some (va * vb)
      | _, _ => none
  | .ite c t f =>
      match evalExpr tbl inWhileGuard st innerLocals c with
      | some vc =>
          if vc != 0 then
            evalExpr tbl inWhileGuard st innerLocals t
          else
            evalExpr tbl inWhileGuard st innerLocals f
      | none => none

/-- Evaluate a list of nested block-local bindings sequentially into `innerLocals`. -/
def evalBlockLocals (tbl : LoopDeclTable) (st : LoopState) :
    List (Ident × Expr) → Store → Option Store
  | [], acc => some acc
  | (k, e) :: rest, acc =>
      match evalExpr tbl false st acc e with
      | some v => evalBlockLocals tbl st rest (storeSet acc k v)
      | none => none

/-- Apply a resolved write target to `LoopState`.
    Notice that writes ONLY ever touch `genNext` or `stepLocals` (never `outer` or `genPrev`). -/
def applyWrite (tbl : LoopDeclTable) (ctx : NestCtx) (lhs : WriteTarget)
    (v : Val) (st : LoopState) : Option LoopState :=
  match resolveWrite tbl ctx lhs with
  | .genNextSlot k => some { st with genNext := storeSet st.genNext k v }
  | .stepLocalSlot k => some { st with stepLocals := storeSet st.stepLocals k v }
  | _ => none

mutual
  /-- Evaluate a single loop statement with explicit `innerLocals` scope. -/
  def evalStmt (tbl : LoopDeclTable) (innerLocals : Store) :
      LoopStmt → LoopState → Option LoopState
    | .assign ctx lhs rhs, st =>
        match evalExpr tbl false st innerLocals rhs with
        | some v => applyWrite tbl ctx lhs v st
        | none => none
    | .ifBranch cond tStmts fStmts, st =>
        match evalExpr tbl false st innerLocals cond with
        | some vc =>
            if vc != 0 then
              evalStmts tbl innerLocals tStmts st
            else
              evalStmts tbl innerLocals fStmts st
        | none => none
    | .nestedBlock bLocals innerStmts, st =>
        match evalBlockLocals tbl st bLocals innerLocals with
        | some inner' =>
            -- Execute `innerStmts` with `inner'` in scope; any `stepLocals` writes
            -- inside the nested block do not escape to the outer loop's `stepLocals`.
            match evalStmts tbl inner' innerStmts st with
            | some st' => some { st' with stepLocals := st.stepLocals }
            | none => none
        | none => none

  /-- Evaluate a sequence of loop statements. -/
  def evalStmts (tbl : LoopDeclTable) (innerLocals : Store) :
      List LoopStmt → LoopState → Option LoopState
    | [], st => some st
    | s :: rest, st =>
        match evalStmt tbl innerLocals s st with
        | some st' => evalStmts tbl innerLocals rest st'
        | none => none
end

/-- End-of-step generation commit with automatic carry-forward:
    `genPrev' = storeMerge st.genNext st.genPrev`, `genNext' = []`, `stepLocals' = []`,
    and `outer` is preserved identically. -/
def commitGeneration (st : LoopState) : LoopState :=
  { outer := st.outer
    genPrev := storeMerge st.genNext st.genPrev
    genNext := []
    stepLocals := [] }

/-- Execute one full loop iteration (evaluate body, then commit generation). -/
def runStep (tbl : LoopDeclTable) (body : List LoopStmt) (st : LoopState) : Option LoopState :=
  match evalStmts tbl [] body st with
  | some st' => some (commitGeneration st')
  | none => none

/-- Execute `n` loop iterations starting from `st`. -/
def runLoop (tbl : LoopDeclTable) (body : List LoopStmt) : Nat → LoopState → Option LoopState
  | 0, st => some st
  | n + 1, st =>
      match runStep tbl body st with
      | some st' => runLoop tbl body n st'
      | none => none

/-- Extract the exposed final-frame record from a committed `LoopState`:
    - Every `x ∈ tbl.exposedBase` produces `(.base x, v)` from `st.genPrev`.
    - Every `x ∈ tbl.exposedPrimed` produces `(.primed x, v)` from `st.genPrev`.
    Private generation variables, private step-locals, and outer block-locals are excluded. -/
def extractFinalRecord (tbl : LoopDeclTable) (st : LoopState) : List (FieldKey × Val) :=
  let baseFields := tbl.exposedBase.filterMap (fun x =>
    (storeGet st.genPrev x).map (fun v => (FieldKey.base x, v)))
  let primedFields := tbl.exposedPrimed.filterMap (fun x =>
    (storeGet st.genPrev x).map (fun v => (FieldKey.primed x, v)))
  baseFields ++ primedFields

/-! ### Preservation & Isolation Theorems -/

theorem applyWrite_preserves_outer_and_genPrev
    (tbl : LoopDeclTable) (ctx : NestCtx) (lhs : WriteTarget)
    (v : Val) (st st' : LoopState)
    (h : applyWrite tbl ctx lhs v st = some st') :
    st'.outer = st.outer ∧ st'.genPrev = st.genPrev := by
  unfold applyWrite at h
  cases hr : resolveWrite tbl ctx lhs <;> simp [hr] at h
  · subst h; exact ⟨rfl, rfl⟩
  · subst h; exact ⟨rfl, rfl⟩

theorem evalStmt_and_evalStmts_preserve_outer_genPrev
    (tbl : LoopDeclTable) :
    (∀ (inner : Store) (s : LoopStmt) (st st' : LoopState),
      evalStmt tbl inner s st = some st' →
      st'.outer = st.outer ∧ st'.genPrev = st.genPrev) ∧
    (∀ (inner : Store) (ss : List LoopStmt) (st st' : LoopState),
      evalStmts tbl inner ss st = some st' →
      st'.outer = st.outer ∧ st'.genPrev = st.genPrev) := by
  have main : ∀ (n : Nat),
      (∀ (inner : Store) (s : LoopStmt) (st st' : LoopState),
        sizeOf s ≤ n → evalStmt tbl inner s st = some st' →
        st'.outer = st.outer ∧ st'.genPrev = st.genPrev) ∧
      (∀ (inner : Store) (ss : List LoopStmt) (st st' : LoopState),
        sizeOf ss ≤ n → evalStmts tbl inner ss st = some st' →
        st'.outer = st.outer ∧ st'.genPrev = st.genPrev) := by
    intro n
    induction n with
    | zero =>
        constructor
        · intro inner s st st' hsz
          cases s <;> simp at hsz
        · intro inner ss st st' hsz
          cases ss <;> simp at hsz
    | succ k ih =>
        constructor
        · intro inner s st st' hsz hev
          cases s with
          | assign ctx lhs rhs =>
              simp only [evalStmt] at hev
              cases hval : evalExpr tbl false st inner rhs with
              | none => simp [hval] at hev
              | some v =>
                  simp [hval] at hev
                  exact applyWrite_preserves_outer_and_genPrev tbl ctx lhs v st st' hev
          | ifBranch cond tStmts fStmts =>
              simp only [evalStmt] at hev
              cases hc : evalExpr tbl false st inner cond with
              | none => simp [hc] at hev
              | some vc =>
                  simp only [hc] at hev
                  by_cases hnz : (vc != 0) = true
                  · simp only [hnz, ite_true] at hev
                    have hle : sizeOf tStmts ≤ k := by
                      simp at hsz; omega
                    exact ih.2 inner tStmts st st' hle hev
                  · simp only [hnz, Bool.false_eq_true, ite_false] at hev
                    have hle : sizeOf fStmts ≤ k := by
                      simp at hsz; omega
                    exact ih.2 inner fStmts st st' hle hev
          | nestedBlock bLocals innerStmts =>
              simp only [evalStmt] at hev
              cases hbl : evalBlockLocals tbl st bLocals inner with
              | none => simp [hbl] at hev
              | some inner' =>
                  simp only [hbl] at hev
                  cases his : evalStmts tbl inner' innerStmts st with
                  | none => simp [his] at hev
                  | some stMid =>
                      simp only [his, Option.some.injEq] at hev
                      have hle : sizeOf innerStmts ≤ k := by
                        simp at hsz; omega
                      have hmid := ih.2 inner' innerStmts st stMid hle his
                      subst hev
                      exact hmid
        · intro inner ss st st' hsz hev
          cases ss with
          | nil =>
              simp only [evalStmts, Option.some.injEq] at hev
              subst hev
              exact ⟨rfl, rfl⟩
          | cons s rest =>
              simp only [evalStmts] at hev
              cases hs : evalStmt tbl inner s st with
              | none => simp [hs] at hev
              | some stMid =>
                  simp only [hs] at hev
                  have hle1 : sizeOf s ≤ k := by
                    simp at hsz; omega
                  have hle2 : sizeOf rest ≤ k := by
                    simp at hsz; omega
                  have h1 := ih.1 inner s st stMid hle1 hs
                  have h2 := ih.2 inner rest stMid st' hle2 hev
                  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  constructor
  · intro inner s st st' h
    exact (main (sizeOf s)).1 inner s st st' (Nat.le_refl _) h
  · intro inner ss st st' h
    exact (main (sizeOf ss)).2 inner ss st st' (Nat.le_refl _) h

/-- Theorem 9 (Mid-step `genPrev` immutability):
    No sequence of statements inside a loop step can overwrite `genPrev` before `commitGeneration`. -/
theorem evalStmts_preserves_genPrev
    (tbl : LoopDeclTable) (inner : Store) (ss : List LoopStmt) (st st' : LoopState)
    (h : evalStmts tbl inner ss st = some st') :
    st'.genPrev = st.genPrev :=
  (evalStmt_and_evalStmts_preserve_outer_genPrev tbl).2 inner ss st st' h |>.2

/-- Theorem 10 (Outer block-local invariance across single step):
    Executing one full loop step never mutates `st.outer`. -/
theorem runStep_preserves_outer
    (tbl : LoopDeclTable) (body : List LoopStmt) (st st' : LoopState)
    (h : runStep tbl body st = some st') :
    st'.outer = st.outer := by
  unfold runStep at h
  cases hev : evalStmts tbl [] body st with
  | none => simp [hev] at h
  | some stMid =>
      simp only [hev, Option.some.injEq] at h
      subst h
      exact (evalStmt_and_evalStmts_preserve_outer_genPrev tbl).2 [] body st stMid hev |>.1

/-- Theorem 11 (Multi-iteration outer block-local invariance):
    For any iteration count `n`, running the loop preserves `st.outer` bit-for-bit. -/
theorem runLoop_preserves_outer
    (tbl : LoopDeclTable) (body : List LoopStmt) (n : Nat) (st st' : LoopState)
    (h : runLoop tbl body n st = some st') :
    st'.outer = st.outer := by
  induction n generalizing st with
  | zero =>
      simp only [runLoop, Option.some.injEq] at h
      subst h
      rfl
  | succ k ih =>
      simp only [runLoop] at h
      cases hstep : runStep tbl body st with
      | none => simp [hstep] at h
      | some stMid =>
          simp only [hstep] at h
          have h1 := runStep_preserves_outer tbl body st stMid hstep
          have h2 := ih stMid h
          exact h2.trans h1

/-- Theorem 12 (Nested block-local isolation):
    Executing a `nestedBlock` preserves `outer`, `genPrev`, and the enclosing step's `stepLocals`. -/
theorem nestedBlock_preserves_outer_genPrev_stepLocals
    (tbl : LoopDeclTable) (inner : Store) (bLocals : List (Ident × Expr))
    (innerStmts : List LoopStmt) (st st' : LoopState)
    (h : evalStmt tbl inner (.nestedBlock bLocals innerStmts) st = some st') :
    st'.outer = st.outer ∧ st'.genPrev = st.genPrev ∧ st'.stepLocals = st.stepLocals := by
  have h1 := (evalStmt_and_evalStmts_preserve_outer_genPrev tbl).1 inner
    (.nestedBlock bLocals innerStmts) st st' h
  simp only [evalStmt] at h
  cases hbl : evalBlockLocals tbl st bLocals inner with
  | none => simp [hbl] at h
  | some inner' =>
      simp only [hbl] at h
      cases his : evalStmts tbl inner' innerStmts st with
      | none => simp [his] at h
      | some stMid =>
          simp only [his, Option.some.injEq] at h
          subst h
          exact ⟨h1.1, h1.2, rfl⟩

/-- Theorem 13 (Generation commit promotion & automatic carry-forward):
    Written `genNext` fields promote to `genPrev`; unwritten `genPrev` fields carry forward
    automatically without requiring explicit `x' = x`. -/
theorem commitGeneration_written_promoted (st : LoopState) (x : Ident) (v : Val)
    (h : storeGet st.genNext x = some v) :
    storeGet (commitGeneration st).genPrev x = some v :=
  storeGet_merge_left st.genNext st.genPrev x v h

theorem commitGeneration_unwritten_carry_forward (st : LoopState) (x : Ident)
    (h : storeGet st.genNext x = none) :
    storeGet (commitGeneration st).genPrev x = storeGet st.genPrev x :=
  storeGet_merge_right st.genNext st.genPrev x h

/-! ### End-to-End Multi-Iteration Outer Non-Interference -/

/-- Predicate characterizing expressions that reference ONLY explicit `.acc`/`.acc'`
    or bare primed `acc'` fields (never bare lexical variables that could reach `outer`). -/
def DotSelfContainedExpr : Expr → Prop
  | .lit _ => True
  | .ref (.dotFieldBase _) => True
  | .ref (.dotFieldPrimed _) => True
  | .ref (.barePrimed _) => True
  | .ref (.bareLocal _) => False
  | .add a b => DotSelfContainedExpr a ∧ DotSelfContainedExpr b
  | .sub a b => DotSelfContainedExpr a ∧ DotSelfContainedExpr b
  | .mul a b => DotSelfContainedExpr a ∧ DotSelfContainedExpr b
  | .ite c t f => DotSelfContainedExpr c ∧ DotSelfContainedExpr t ∧ DotSelfContainedExpr f

/-- Inductive predicate characterizing loop statements whose expressions are all
    dot-self-contained. -/
inductive DotSelfContainedStmt : LoopStmt → Prop where
  | assign (ctx : NestCtx) (lhs : WriteTarget) (rhs : Expr) :
      DotSelfContainedExpr rhs → DotSelfContainedStmt (.assign ctx lhs rhs)
  | ifBranch (cond : Expr) (ts fs : List LoopStmt) :
      DotSelfContainedExpr cond →
      (∀ s, s ∈ ts → DotSelfContainedStmt s) →
      (∀ s, s ∈ fs → DotSelfContainedStmt s) →
      DotSelfContainedStmt (.ifBranch cond ts fs)
  | nestedBlock (bLocals : List (Ident × Expr)) (innerStmts : List LoopStmt) :
      (∀ p, p ∈ bLocals → DotSelfContainedExpr p.2) →
      (∀ s, s ∈ innerStmts → DotSelfContainedStmt s) →
      DotSelfContainedStmt (.nestedBlock bLocals innerStmts)

def DotSelfContainedStmts (ss : List LoopStmt) : Prop :=
  ∀ s, s ∈ ss → DotSelfContainedStmt s

/-- Theorem 14 (Expression-level outer & inner-local non-interference):
    For any `DotSelfContainedExpr`, evaluating it is completely independent of both
    the enclosing block-local store `outer` and any nested `innerLocals` store! -/
theorem evalExpr_dotSelfContained_invariant
    (tbl : LoopDeclTable) (g : Bool) (e : Expr) (he : DotSelfContainedExpr e)
    (o1 o2 gp gn sl il1 il2 : Store) :
    evalExpr tbl g ⟨o1, gp, gn, sl⟩ il1 e = evalExpr tbl g ⟨o2, gp, gn, sl⟩ il2 e := by
  induction e with
  | lit _ => rfl
  | ref r =>
      cases r with
      | bareLocal _ => exact False.elim he
      | barePrimed x =>
          simp only [evalExpr, resolveRead]
          cases g <;> cases tbl.genVars.contains x <;> rfl
      | dotFieldBase x =>
          simp only [evalExpr, resolveRead]
          cases tbl.exposedBase.contains x <;> rfl
      | dotFieldPrimed x =>
          simp only [evalExpr, resolveRead]
          cases g <;> cases tbl.exposedPrimed.contains x <;> rfl
  | add a b iha ihb =>
      simp only [evalExpr, iha he.1, ihb he.2]
  | sub a b iha ihb =>
      simp only [evalExpr, iha he.1, ihb he.2]
  | mul a b iha ihb =>
      simp only [evalExpr, iha he.1, ihb he.2]
  | ite c t f ihc iht ihf =>
      simp only [evalExpr, ihc he.1, iht he.2.1, ihf he.2.2]

theorem evalBlockLocals_dotSelfContained_same_isSome
    (tbl : LoopDeclTable) (bLocals : List (Ident × Expr))
    (hb : ∀ p, p ∈ bLocals → DotSelfContainedExpr p.2)
    (o1 o2 gp gn sl il1 il2 : Store) :
    (evalBlockLocals tbl ⟨o1, gp, gn, sl⟩ bLocals il1).isSome =
      (evalBlockLocals tbl ⟨o2, gp, gn, sl⟩ bLocals il2).isSome := by
  induction bLocals generalizing il1 il2 with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, e⟩
      have he : DotSelfContainedExpr e := hb (k, e) (List.Mem.head _)
      have htl : ∀ p, p ∈ tl → DotSelfContainedExpr p.2 :=
        fun p hp => hb p (List.Mem.tail _ hp)
      have heq := evalExpr_dotSelfContained_invariant tbl false e he o1 o2 gp gn sl il1 il2
      simp only [evalBlockLocals]
      rw [heq]
      cases evalExpr tbl false ⟨o2, gp, gn, sl⟩ il2 e with
      | none => rfl
      | some v => exact ih htl (storeSet il1 k v) (storeSet il2 k v)

/-- Relation: two `LoopState`s agree on all loop-internal stores (`genPrev`, `genNext`, `stepLocals`),
    while their enclosing `outer` stores may differ arbitrarily. -/
def LoopInternalsEq (s1 s2 : LoopState) : Prop :=
  s1.genPrev = s2.genPrev ∧ s1.genNext = s2.genNext ∧ s1.stepLocals = s2.stepLocals

/-- Option lifting of `LoopInternalsEq`. -/
def OptLoopInternalsEq : Option LoopState → Option LoopState → Prop
  | none, none => True
  | some s1, some s2 => LoopInternalsEq s1 s2
  | _, _ => False

theorem evalStmt_and_evalStmts_dotSelfContained_noninterference
    (tbl : LoopDeclTable) :
    (∀ (s : LoopStmt), DotSelfContainedStmt s → ∀
       (o1 o2 gp gn sl il1 il2 : Store),
      OptLoopInternalsEq
        (evalStmt tbl il1 s ⟨o1, gp, gn, sl⟩)
        (evalStmt tbl il2 s ⟨o2, gp, gn, sl⟩)) ∧
    (∀ (ss : List LoopStmt), DotSelfContainedStmts ss → ∀
       (o1 o2 gp gn sl il1 il2 : Store),
      OptLoopInternalsEq
        (evalStmts tbl il1 ss ⟨o1, gp, gn, sl⟩)
        (evalStmts tbl il2 ss ⟨o2, gp, gn, sl⟩)) := by
  have main : ∀ (n : Nat),
      (∀ (s : LoopStmt), sizeOf s ≤ n → DotSelfContainedStmt s →
        ∀ (o1 o2 gp gn sl il1 il2 : Store),
        OptLoopInternalsEq
          (evalStmt tbl il1 s ⟨o1, gp, gn, sl⟩)
          (evalStmt tbl il2 s ⟨o2, gp, gn, sl⟩)) ∧
      (∀ (ss : List LoopStmt), sizeOf ss ≤ n → DotSelfContainedStmts ss →
        ∀ (o1 o2 gp gn sl il1 il2 : Store),
        OptLoopInternalsEq
          (evalStmts tbl il1 ss ⟨o1, gp, gn, sl⟩)
          (evalStmts tbl il2 ss ⟨o2, gp, gn, sl⟩)) := by
    intro n
    induction n with
    | zero =>
        constructor
        · intro s hsz; cases s <;> simp at hsz
        · intro ss hsz; cases ss <;> simp at hsz
    | succ k ih =>
        constructor
        · intro s hsz hs o1 o2 gp gn sl il1 il2
          cases hs with
          | assign ctx lhs rhs hrhs =>
              simp only [evalStmt]
              have heq := evalExpr_dotSelfContained_invariant tbl false rhs hrhs o1 o2 gp gn sl il1 il2
              rw [heq]
              cases evalExpr tbl false ⟨o2, gp, gn, sl⟩ il2 rhs with
              | none => trivial
              | some v =>
                  unfold applyWrite
                  cases resolveWrite tbl ctx lhs <;> simp [OptLoopInternalsEq, LoopInternalsEq]
          | ifBranch cond ts fs hcond hts hfs =>
              simp only [evalStmt]
              have heq := evalExpr_dotSelfContained_invariant tbl false cond hcond o1 o2 gp gn sl il1 il2
              rw [heq]
              cases evalExpr tbl false ⟨o2, gp, gn, sl⟩ il2 cond with
              | none => trivial
              | some vc =>
                  by_cases hnz : (vc != 0) = true
                  · simp only [hnz, ite_true]
                    have hle : sizeOf ts ≤ k := by simp at hsz; omega
                    exact ih.2 ts hle hts o1 o2 gp gn sl il1 il2
                  · simp only [hnz, Bool.false_eq_true, ite_false]
                    have hle : sizeOf fs ≤ k := by simp at hsz; omega
                    exact ih.2 fs hle hfs o1 o2 gp gn sl il1 il2
          | nestedBlock bLocals innerStmts hbLocals hinner =>
              simp only [evalStmt]
              have hsame := evalBlockLocals_dotSelfContained_same_isSome
                tbl bLocals hbLocals o1 o2 gp gn sl il1 il2
              cases hb1 : evalBlockLocals tbl ⟨o1, gp, gn, sl⟩ bLocals il1 with
              | none =>
                  cases hb2 : evalBlockLocals tbl ⟨o2, gp, gn, sl⟩ bLocals il2 with
                  | none => trivial
                  | some _ => simp [hb1, hb2] at hsame
              | some il1' =>
                  cases hb2 : evalBlockLocals tbl ⟨o2, gp, gn, sl⟩ bLocals il2 with
                  | none => simp [hb1, hb2] at hsame
                  | some il2' =>
                      have hle : sizeOf innerStmts ≤ k := by simp at hsz; omega
                      have hsub := ih.2 innerStmts hle hinner o1 o2 gp gn sl il1' il2'
                      cases he1 : evalStmts tbl il1' innerStmts ⟨o1, gp, gn, sl⟩ with
                      | none =>
                          cases he2 : evalStmts tbl il2' innerStmts ⟨o2, gp, gn, sl⟩ with
                          | none => simp [he1, he2, OptLoopInternalsEq]
                          | some _ => simp [he1, he2, OptLoopInternalsEq] at hsub
                      | some st1' =>
                          cases he2 : evalStmts tbl il2' innerStmts ⟨o2, gp, gn, sl⟩ with
                          | none => simp [he1, he2, OptLoopInternalsEq] at hsub
                          | some st2' =>
                              simp [he1, he2, OptLoopInternalsEq, LoopInternalsEq] at hsub ⊢
                              exact ⟨hsub.1, hsub.2.1⟩
        · intro ss hsz hss o1 o2 gp gn sl il1 il2
          cases ss with
          | nil =>
              simp [evalStmts, OptLoopInternalsEq, LoopInternalsEq]
          | cons s rest =>
              simp only [evalStmts]
              have hle1 : sizeOf s ≤ k := by simp at hsz; omega
              have hle2 : sizeOf rest ≤ k := by simp at hsz; omega
              have hs1 : DotSelfContainedStmt s := hss s (List.Mem.head _)
              have hrest : DotSelfContainedStmts rest :=
                fun x hx => hss x (List.Mem.tail _ hx)
              have hstep := ih.1 s hle1 hs1 o1 o2 gp gn sl il1 il2
              cases he1 : evalStmt tbl il1 s ⟨o1, gp, gn, sl⟩ with
              | none =>
                  cases he2 : evalStmt tbl il2 s ⟨o2, gp, gn, sl⟩ with
                  | none => trivial
                  | some _ => simp [he1, he2, OptLoopInternalsEq] at hstep
              | some st1 =>
                  cases he2 : evalStmt tbl il2 s ⟨o2, gp, gn, sl⟩ with
                  | none => simp [he1, he2, OptLoopInternalsEq] at hstep
                  | some st2 =>
                      simp only [he1, he2, OptLoopInternalsEq, LoopInternalsEq] at hstep
                      rcases st1 with ⟨so1, sgp1, sgn1, ssl1⟩
                      rcases st2 with ⟨so2, sgp2, sgn2, ssl2⟩
                      simp only at hstep
                      rcases hstep with ⟨hgp, hgn, hsl⟩
                      subst hgp; subst hgn; subst hsl
                      exact ih.2 rest hle2 hrest so1 so2 sgp1 sgn1 ssl1 il1 il2
  constructor
  · intro s hs o1 o2 gp gn sl il1 il2
    exact (main (sizeOf s)).1 s (Nat.le_refl _) hs o1 o2 gp gn sl il1 il2
  · intro ss hss o1 o2 gp gn sl il1 il2
    exact (main (sizeOf ss)).2 ss (Nat.le_refl _) hss o1 o2 gp gn sl il1 il2

/-- Theorem 15 (End-to-End Multi-Iteration Non-Interference):
    For any dot-self-contained loop body and any number of iterations `n`, arbitrarily
    replacing the enclosing block-local environment `o1` with `o2` leaves both `genPrev`
    and the final exposed record `extractFinalRecord` bit-for-bit identical. -/
theorem runLoop_dotSelfContained_outer_noninterference
    (tbl : LoopDeclTable) (body : List LoopStmt) (hbody : DotSelfContainedStmts body)
    (n : Nat) (o1 o2 gp gn sl : Store) :
    OptLoopInternalsEq
      (runLoop tbl body n ⟨o1, gp, gn, sl⟩)
      (runLoop tbl body n ⟨o2, gp, gn, sl⟩) := by
  induction n generalizing o1 o2 gp gn sl with
  | zero =>
      simp [runLoop, OptLoopInternalsEq, LoopInternalsEq]
  | succ k ih =>
      simp only [runLoop, runStep]
      have hstep := (evalStmt_and_evalStmts_dotSelfContained_noninterference tbl).2
        body hbody o1 o2 gp gn sl [] []
      cases he1 : evalStmts tbl [] body ⟨o1, gp, gn, sl⟩ with
      | none =>
          cases he2 : evalStmts tbl [] body ⟨o2, gp, gn, sl⟩ with
          | none => trivial
          | some _ => simp [he1, he2, OptLoopInternalsEq] at hstep
      | some st1 =>
          cases he2 : evalStmts tbl [] body ⟨o2, gp, gn, sl⟩ with
          | none => simp [he1, he2, OptLoopInternalsEq] at hstep
          | some st2 =>
              simp only [he1, he2, OptLoopInternalsEq, LoopInternalsEq] at hstep
              rcases st1 with ⟨so1, sgp1, sgn1, ssl1⟩
              rcases st2 with ⟨so2, sgp2, sgn2, ssl2⟩
              simp only at hstep
              rcases hstep with ⟨hgp, hgn, _⟩
              subst hgp; subst hgn
              simp only [commitGeneration]
              exact ih so1 so2 (storeMerge sgn1 sgp1) [] []

theorem extractFinalRecord_outer_noninterference
    (tbl : LoopDeclTable) (body : List LoopStmt) (hbody : DotSelfContainedStmts body)
    (n : Nat) (o1 o2 gp gn sl : Store)
    (st1 st2 : LoopState)
    (h1 : runLoop tbl body n ⟨o1, gp, gn, sl⟩ = some st1)
    (h2 : runLoop tbl body n ⟨o2, gp, gn, sl⟩ = some st2) :
    extractFinalRecord tbl st1 = extractFinalRecord tbl st2 := by
  have hni := runLoop_dotSelfContained_outer_noninterference tbl body hbody n o1 o2 gp gn sl
  rw [h1, h2] at hni
  simp only [OptLoopInternalsEq, LoopInternalsEq] at hni
  simp [extractFinalRecord, hni.1]

/-! ### Exposed Record Fidelity, Private Exclusion, and Form 3 `acc` vs `acc'` Distinction -/

/-- Theorem 16 (Exact exposed record membership):
    Every entry `(k, v)` in `extractFinalRecord tbl st` is either `(.base x, v)` with
    `x ∈ tbl.exposedBase` or `(.primed x, v)` with `x ∈ tbl.exposedPrimed`.
    Private generation variables, private step-locals, and outer locals NEVER leak. -/
theorem extractFinalRecord_keys_sound
    (tbl : LoopDeclTable) (st : LoopState) (k : FieldKey) (v : Val)
    (h : (k, v) ∈ extractFinalRecord tbl st) :
    (∃ x, k = .base x ∧ x ∈ tbl.exposedBase ∧ storeGet st.genPrev x = some v) ∨
    (∃ x, k = .primed x ∧ x ∈ tbl.exposedPrimed ∧ storeGet st.genPrev x = some v) := by
  unfold extractFinalRecord at h
  rw [List.mem_append] at h
  rcases h with hb | hp
  · left
    rw [List.mem_filterMap] at hb
    rcases hb with ⟨x, hx, hmap⟩
    cases hg : storeGet st.genPrev x with
    | none => simp [hg] at hmap
    | some v0 =>
        simp [hg] at hmap
        rcases hmap with ⟨hk, hv⟩
        exact ⟨x, hk.symm, hx, by rw [← hv]; exact hg⟩
  · right
    rw [List.mem_filterMap] at hp
    rcases hp with ⟨x, hx, hmap⟩
    cases hg : storeGet st.genPrev x with
    | none => simp [hg] at hmap
    | some v0 =>
        simp [hg] at hmap
        rcases hmap with ⟨hk, hv⟩
        exact ⟨x, hk.symm, hx, by rw [← hv]; exact hg⟩

/-- Corollary: A private generation variable (not in `exposedBase` or `exposedPrimed`)
    never appears in `extractFinalRecord`. -/
theorem extractFinalRecord_hides_private_var
    (tbl : LoopDeclTable) (st : LoopState) (x : Ident) (v : Val)
    (hnb : x ∉ tbl.exposedBase) (hnp : x ∉ tbl.exposedPrimed) :
    (FieldKey.base x, v) ∉ extractFinalRecord tbl st ∧
    (FieldKey.primed x, v) ∉ extractFinalRecord tbl st := by
  constructor
  · intro h
    rcases extractFinalRecord_keys_sound tbl st (.base x) v h with
      ⟨y, hy, hmem, _⟩ | ⟨y, hy, _, _⟩
    · injection hy with hxy; subst hxy; exact hnb hmem
    · cases hy
  · intro h
    rcases extractFinalRecord_keys_sound tbl st (.primed x) v h with
      ⟨y, hy, _, _⟩ | ⟨y, hy, hmem, _⟩
    · cases hy
    · injection hy with hxy; subst hxy; exact hnp hmem

/-- Theorem 17 (Form 3 bare `acc` vs `acc'` pre-commit distinction):
    At the end of a step before `commitGeneration`, when `acc` has been updated from `vPrev`
    to `vNext` (`vPrev ≠ vNext`), reading bare `acc` returns the penultimate value `vPrev`,
    while reading `acc'` returns the final updated value `vNext`. -/
theorem form3_bare_acc_vs_primed_acc_distinct
    (tbl : LoopDeclTable) (hwf : tbl.WellFormed) (st : LoopState)
    (x : Ident) (vPrev vNext : Val)
    (hx : x ∈ tbl.genVars)
    (hp : storeGet st.genPrev x = some vPrev)
    (hn : storeGet st.genNext x = some vNext)
    (hne : vPrev ≠ vNext) :
    evalExpr tbl false st [] (.ref (.bareLocal x)) = some vPrev ∧
    evalExpr tbl false st [] (.ref (.barePrimed x)) = some vNext ∧
    evalExpr tbl false st [] (.ref (.bareLocal x)) ≠
      evalExpr tbl false st [] (.ref (.barePrimed x)) := by
  have hnotExp : x ∉ tbl.exposedStepLocals := hwf.gen_disj_exposedStep x hx
  have hnotPriv : x ∉ tbl.privateStepLocals := hwf.gen_disj_privateStep x hx
  have hbare : evalExpr tbl false st [] (.ref (.bareLocal x)) = some vPrev := by
    simp [evalExpr, storeGet, resolveRead, hnotExp, hnotPriv, hx, hp]
  have hprim : evalExpr tbl false st [] (.ref (.barePrimed x)) = some vNext := by
    simp [evalExpr, resolveRead, hx, hn]
  refine ⟨hbare, hprim, ?_⟩
  rw [hbare, hprim]
  intro heq
  injection heq with hv
  exact hne hv

/-! ## Section 5: Four-Form Block/Loop Exclusivity (`E_BLOCK_BARE_WITH_EXPOSED`) -/

inductive LoopForm where
  | form0Effect
  | form2DotRecord
  | form3BareReturn
  | errBareWithExposed
  | errMultipleBare
  deriving DecidableEq, Repr

def classifyLoopForm (exposedCount bareTailCount : Nat) : LoopForm :=
  if bareTailCount > 1 then
    .errMultipleBare
  else if exposedCount > 0 && bareTailCount > 0 then
    .errBareWithExposed
  else if exposedCount > 0 then
    .form2DotRecord
  else if bareTailCount == 1 then
    .form3BareReturn
  else
    .form0Effect

/-- Theorem 18 (Four-form exclusivity):
    Mixing any dot-exposed field (`exposedCount > 0`) with a bare trailing expression
    (`bareTailCount = 1`) always fails closed with `errBareWithExposed`. -/
theorem classifyLoopForm_rejects_mixed (e : Nat) (he : e > 0) :
    classifyLoopForm e 1 = .errBareWithExposed := by
  unfold classifyLoopForm
  have h1 : ¬ (1 > 1) := by omega
  simp [h1, he]

theorem classifyLoopForm_form2_requires_no_bare (e b : Nat)
    (h : classifyLoopForm e b = .form2DotRecord) :
    e > 0 ∧ b = 0 := by
  unfold classifyLoopForm at h
  by_cases hb1 : b > 1
  · simp [hb1] at h
  · by_cases heb : e > 0 ∧ b > 0
    · simp [hb1, heb.1, heb.2] at h
    · by_cases he : e > 0
      · have hb0 : b = 0 := by omega
        exact ⟨he, hb0⟩
      · simp [hb1, he] at h
        by_cases hbeq : b = 1
        · simp [hbeq] at h
        · simp [hbeq] at h

/-! ## Section 6: Negative-Control Refutation Theorems (`neg_ctrl_*`) -/

/-- Buggy resolver #1: checks `outer` before `genPrev` for `.dotFieldBase`. -/
def buggyResolveReadOuterFirst (tbl : LoopDeclTable) (outerKeys : List Ident) :
    NameRef → ResolvedTarget
  | .dotFieldBase x =>
      if outerKeys.contains x then .outerLocalSlot x
      else if tbl.exposedBase.contains x then .genPrevSlot x
      else .errUnexposedDotField (.base x)
  | r => resolveRead tbl false outerKeys r

/-- Negative Control 1: Outer-first lookup allows an outer `acc = 999` to hijack `.acc`. -/
theorem neg_ctrl_outer_first_lookup_hijacks_dot_acc :
    let tbl : LoopDeclTable := ⟨["acc"], ["acc"], ["acc"], [], []⟩
    buggyResolveReadOuterFirst tbl ["acc"] (.dotFieldBase "acc") = .outerLocalSlot "acc" ∧
    resolveRead tbl false ["acc"] (.dotFieldBase "acc") = .genPrevSlot "acc" := by
  decide

/-- Buggy resolver #2: checks `stepLocals` before `genPrev` for `.dotFieldBase`. -/
def buggyResolveReadStepLocalFirst (tbl : LoopDeclTable) (stepLocalKeys : List Ident) :
    NameRef → ResolvedTarget
  | .dotFieldBase x =>
      if stepLocalKeys.contains x then .stepLocalSlot x
      else if tbl.exposedBase.contains x then .genPrevSlot x
      else .errUnexposedDotField (.base x)
  | r => resolveRead tbl false [] r

/-- Negative Control 2: Step-local-first lookup allows a colliding step local to hijack `.acc`. -/
theorem neg_ctrl_step_local_hijacks_dot_acc :
    let tbl : LoopDeclTable := ⟨["acc"], ["acc"], ["acc"], [], []⟩
    buggyResolveReadStepLocalFirst tbl ["acc"] (.dotFieldBase "acc") = .stepLocalSlot "acc" ∧
    resolveRead tbl false [] (.dotFieldBase "acc") = .genPrevSlot "acc" := by
  decide

/-- Buggy write #3: mutates `outer` when `x` exists in `outer`. -/
def buggyApplyWriteMutatesOuter (x : Ident) (v : Val) (st : LoopState) : LoopState :=
  if storeHas st.outer x then { st with outer := storeSet st.outer x v }
  else { st with genNext := storeSet st.genNext x v }

/-- Negative Control 3: Outer-mutating write clobbers enclosing `acc = 999` with `42`. -/
theorem neg_ctrl_write_mutates_outer_local :
    let st0 : LoopState := ⟨[("acc", 999)], [("acc", 0)], [], []⟩
    storeGet (buggyApplyWriteMutatesOuter "acc" 42 st0).outer "acc" = some 42 ∧
    storeGet st0.outer "acc" = some 999 := by
  decide

/-- Buggy write #4: updates `genPrev` in place instead of `genNext`. -/
def buggyApplyWriteInPlaceGenPrev (x : Ident) (v : Val) (st : LoopState) : LoopState :=
  { st with genPrev := storeSet st.genPrev x v }

/-- Negative Control 4: In-place `genPrev` clobber corrupts simultaneous Fibonacci step
    (`prev' = curr; curr' = prev + curr;` computes `1 + 1 = 2` instead of `0 + 1 = 1`). -/
theorem neg_ctrl_inplace_clobber_genPrev :
    let st0 : LoopState := ⟨[], [("prev", 0), ("curr", 1)], [], []⟩
    let stBug1 := buggyApplyWriteInPlaceGenPrev "prev" 1 st0
    let buggySum := match storeGet stBug1.genPrev "prev", storeGet stBug1.genPrev "curr" with
      | some a, some b => some (a + b)
      | _, _ => none
    let tbl : LoopDeclTable := ⟨["prev", "curr"], ["prev", "curr"], ["prev", "curr"], [], []⟩
    let stOk1 := applyWrite tbl .topLevelLoop (.dotPrimedUpdate "prev") 1 st0
    let okSum := stOk1.bind (fun s =>
      evalExpr tbl false s [] (.add (.ref (.dotFieldBase "prev")) (.ref (.dotFieldBase "curr"))))
    buggySum = some 2 ∧ okSum = some 1 ∧ buggySum ≠ okSum := by
  decide

/-- Buggy commit #5: replaces `genPrev` with `genNext`, dropping unwritten accumulators. -/
def buggyCommitNoCarryForward (st : LoopState) : LoopState :=
  { outer := st.outer, genPrev := st.genNext, genNext := [], stepLocals := [] }

/-- Negative Control 5: Dropping carry-forward loses unwritten `.flag = 5` after one step. -/
theorem neg_ctrl_missing_carry_forward :
    let stMid : LoopState := ⟨[], [("acc", 1), ("flag", 5)], [("acc", 6)], []⟩
    storeGet (buggyCommitNoCarryForward stMid).genPrev "flag" = none ∧
    storeGet (commitGeneration stMid).genPrev "flag" = some 5 := by
  decide

/-- Buggy write resolver #6: ignores `NestCtx` and allows `.acc' = e` inside nested branches. -/
def buggyResolveWriteIgnoreNest (tbl : LoopDeclTable) : WriteTarget → ResolvedTarget
  | .dotPrimedUpdate x =>
      if tbl.exposedPrimed.contains x then .genNextSlot x
      else .errUnexposedDotField (.primed x)
  | w => resolveWrite tbl .topLevelLoop w

/-- Negative Control 6: Ignoring nesting allows illegal nested `.acc' = e` instead of
    raising `E_DOT_ON_STATE_UPDATE`. -/
theorem neg_ctrl_nested_dot_primed_allowed :
    let tbl : LoopDeclTable := ⟨["acc"], ["acc"], ["acc"], [], []⟩
    buggyResolveWriteIgnoreNest tbl (.dotPrimedUpdate "acc") = .genNextSlot "acc" ∧
    resolveWrite tbl .nestedBranch (.dotPrimedUpdate "acc") = .errDotOnNestedStateUpdate "acc" := by
  decide

/-- Buggy read resolver #7: ignores `inWhileGuard` and allows `.acc'` in `while` guard. -/
def buggyResolveReadIgnoreWhile (tbl : LoopDeclTable) (outerKeys : List Ident) :
    NameRef → ResolvedTarget
  | .dotFieldPrimed x =>
      if tbl.exposedPrimed.contains x then .genNextSlot x
      else .errUnexposedDotField (.primed x)
  | r => resolveRead tbl true outerKeys r

/-- Negative Control 7: Allowing `.acc'` in a pre-step `while` guard reads uncomputed
    `genNext = []` (`none`) instead of failing closed with `E_GEN_PRIMED_READ`. -/
theorem neg_ctrl_while_guard_primed_read_allowed :
    let tbl : LoopDeclTable := ⟨["acc"], ["acc"], ["acc"], [], []⟩
    let st0 : LoopState := ⟨[], [("acc", 10)], [], []⟩
    buggyResolveReadIgnoreWhile tbl [] (.dotFieldPrimed "acc") = .genNextSlot "acc" ∧
    storeGet st0.genNext "acc" = none ∧
    resolveRead tbl true [] (.dotFieldPrimed "acc") = .errPrimedReadInWhileGuard "acc" := by
  decide

/-- Negative Control 8: Form 3 loop ending in bare `acc` instead of `acc'` returns the
    penultimate state `40` instead of the final updated state `50`. -/
theorem neg_ctrl_bare_acc_tail_returns_penultimate :
    let tbl : LoopDeclTable := ⟨["acc"], [], [], [], []⟩
    let stEndOfStep : LoopState := ⟨[], [("acc", 40)], [("acc", 50)], []⟩
    evalExpr tbl false stEndOfStep [] (.ref (.bareLocal "acc")) = some 40 ∧
    evalExpr tbl false stEndOfStep [] (.ref (.barePrimed "acc")) = some 50 := by
  decide

/-! ## Section 7: Concrete Executable Witnesses (`rfl` / `decide`) -/

/-- Witness 1: Colliding outer `acc = 999` is completely untouched while `.acc` / `.acc'`
    accumulates `0 + 10*5 = 50` over 5 iterations. -/
theorem witness_01_outer_collision_isolated :
    let tbl : LoopDeclTable := ⟨["acc"], ["acc"], ["acc"], [], []⟩
    let body : List LoopStmt :=
      [.assign .topLevelLoop (.dotPrimedUpdate "acc") (.add (.ref (.dotFieldBase "acc")) (.lit 10))]
    let initSt : LoopState := ⟨[("acc", 999)], [("acc", 0)], [], []⟩
    (runLoop tbl body 5 initSt).map (fun s => (extractFinalRecord tbl s, s.outer)) =
      some ([(.base "acc", 50), (.primed "acc", 50)], [("acc", 999)]) := by
  rfl

/-- Witness 2: Simultaneous Fibonacci updates (`prev' = curr`, `curr' = prev + curr`)
    with colliding outer `prev = 777`, `curr = 888` over 4 iterations yields `(3, 5)`. -/
theorem witness_02_fibonacci_simultaneous_no_clobber :
    let tbl : LoopDeclTable := ⟨["prev", "curr"], ["prev", "curr"], ["prev", "curr"], [], []⟩
    let body : List LoopStmt :=
      [ .assign .topLevelLoop (.dotPrimedUpdate "prev") (.ref (.dotFieldBase "curr")),
        .assign .topLevelLoop (.dotPrimedUpdate "curr")
          (.add (.ref (.dotFieldBase "prev")) (.ref (.dotFieldBase "curr"))) ]
    let initSt : LoopState :=
      ⟨[("prev", 777), ("curr", 888)], [("prev", 0), ("curr", 1)], [], []⟩
    (runLoop tbl body 4 initSt).map
      (fun s => (storeGet s.genPrev "prev", storeGet s.genPrev "curr", s.outer)) =
      some (some 3, some 5, [("prev", 777), ("curr", 888)]) := by
  rfl

/-- Witness 3: Conditional branch carry-forward: `.flag` is never written in the loop body
    and carries forward `5` across 3 iterations while `.acc` advances `1 -> 6 -> 11 -> 16`. -/
theorem witness_03_carry_forward_conditional :
    let tbl : LoopDeclTable := ⟨["acc", "flag"], ["acc", "flag"], ["acc"], [], []⟩
    let body : List LoopStmt :=
      [.assign .topLevelLoop (.dotPrimedUpdate "acc")
        (.add (.ref (.dotFieldBase "acc")) (.ref (.dotFieldBase "flag")))]
    let initSt : LoopState := ⟨[("flag", -99)], [("acc", 1), ("flag", 5)], [], []⟩
    (runLoop tbl body 3 initSt).map (fun s => extractFinalRecord tbl s) =
      some [(.base "acc", 16), (.base "flag", 5), (.primed "acc", 16)] := by
  rfl

/-- Witness 4: Nested block `{ acc = 42; ... }` shadows bare `acc` locally inside the block,
    yet explicit `.acc` inside the same nested block still reads `genPrev.acc`, and the
    nested local never escapes to `genPrev` or `outer`. -/
theorem witness_04_nested_block_local_isolation :
    let tbl : LoopDeclTable := ⟨["acc"], ["acc"], ["acc"], [], []⟩
    let body : List LoopStmt :=
      [ .nestedBlock [("acc", .lit 42)]
          [ .assign .nestedBranch (.primedUpdate "acc")
              (.add (.ref (.dotFieldBase "acc")) (.ref (.bareLocal "acc"))) ] ]
    let initSt : LoopState := ⟨[("acc", 999)], [("acc", 10)], [], []⟩
    (runLoop tbl body 2 initSt).map
      (fun s => (storeGet s.genPrev "acc", s.outer, s.stepLocals)) =
      some (some 94, [("acc", 999)], []) := by
  rfl

/-- Witness 5: Private generation variable `helper` is hidden from `extractFinalRecord`,
    while exposed `.acc` is visible. -/
theorem witness_05_private_gen_hidden :
    let tbl : LoopDeclTable := ⟨["acc", "helper"], ["acc"], ["acc"], [], []⟩
    let body : List LoopStmt :=
      [ .assign .topLevelLoop (.primedUpdate "helper") (.add (.ref (.bareLocal "helper")) (.lit 2)),
        .assign .topLevelLoop (.dotPrimedUpdate "acc")
          (.add (.ref (.dotFieldBase "acc")) (.ref (.bareLocal "helper"))) ]
    let initSt : LoopState := ⟨[], [("acc", 0), ("helper", 1)], [], []⟩
    (runLoop tbl body 3 initSt).map (fun s => extractFinalRecord tbl s) =
      some [(.base "acc", 9), (.primed "acc", 9)] := by
  rfl

/-- Witness 6: Non-colliding outer local `scale = 5` remains readable via `bareLocal "scale"`
    while colliding outer `acc = 999` is ignored by `.acc`. -/
theorem witness_06_outer_non_colliding_readable :
    let tbl : LoopDeclTable := ⟨["acc"], ["acc"], ["acc"], [], []⟩
    let body : List LoopStmt :=
      [.assign .topLevelLoop (.dotPrimedUpdate "acc")
        (.add (.ref (.dotFieldBase "acc")) (.ref (.bareLocal "scale")))]
    let initSt : LoopState := ⟨[("acc", 999), ("scale", 5)], [("acc", 2)], [], []⟩
    (runLoop tbl body 4 initSt).map (fun s => storeGet s.genPrev "acc") =
      some (some 22) := by
  rfl

/-- Witness 7: Reading `.acc'` after `.acc' = .acc + 3` in the same step reads the newly
    computed `genNext` value (`13`), while `.acc` still reads `genPrev` (`10`). -/
theorem witness_07_intra_step_dot_primed_read :
    let tbl : LoopDeclTable := ⟨["acc", "doubled"], ["acc", "doubled"], ["acc", "doubled"], [], []⟩
    let body : List LoopStmt :=
      [ .assign .topLevelLoop (.dotPrimedUpdate "acc") (.add (.ref (.dotFieldBase "acc")) (.lit 3)),
        .assign .topLevelLoop (.dotPrimedUpdate "doubled")
          (.add (.ref (.dotFieldPrimed "acc")) (.ref (.dotFieldBase "acc"))) ]
    let initSt : LoopState := ⟨[("acc", 999)], [("acc", 10), ("doubled", 0)], [], []⟩
    (runLoop tbl body 1 initSt).map
      (fun s => (storeGet s.genPrev "acc", storeGet s.genPrev "doubled")) =
      some (some 13, some 23) := by
  rfl

/-- Witness 8: Decidable well-formedness check accepts valid table and rejects duplicate
    exposed/private step-local binding (`E_RES_DUPLICATE`). -/
theorem witness_08_decl_table_wf_check :
    checkDeclTableWF ⟨["acc"], ["acc"], ["acc"], ["out"], ["tmp"]⟩ = true ∧
    checkDeclTableWF ⟨["acc"], ["acc"], ["acc"], ["x"], ["x"]⟩ = false ∧
    checkDeclTableWF ⟨["acc"], ["acc"], ["acc"], ["acc"], []⟩ = false := by
  decide

/-- Witness 9: Top-level `.acc' = e` accepted, nested `.acc' = e` rejected (`E_DOT_ON_STATE_UPDATE`),
    and pre-step `while` `.acc'` read rejected (`E_GEN_PRIMED_READ`). -/
theorem witness_09_static_gates :
    let tbl : LoopDeclTable := ⟨["acc"], ["acc"], ["acc"], [], []⟩
    resolveWrite tbl .topLevelLoop (.dotPrimedUpdate "acc") = .genNextSlot "acc" ∧
    resolveWrite tbl .nestedBranch (.dotPrimedUpdate "acc") = .errDotOnNestedStateUpdate "acc" ∧
    resolveRead tbl true [] (.dotFieldPrimed "acc") = .errPrimedReadInWhileGuard "acc" := by
  decide

/-- Witness 10: Four-form exclusivity and distinct `FieldKey.base` vs `FieldKey.primed`. -/
theorem witness_10_four_form_and_field_keys :
    classifyLoopForm 1 1 = .errBareWithExposed ∧
    classifyLoopForm 2 0 = .form2DotRecord ∧
    classifyLoopForm 0 1 = .form3BareReturn ∧
    (FieldKey.base "acc" != FieldKey.primed "acc") = true := by
  decide

/-! ## Section 8: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`) -/

/--
info: 'ZedVerify.W91.ExplicitDotLoopFieldBindingSound.resolveRead_dotFieldBase_unambiguous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms resolveRead_dotFieldBase_unambiguous

/--
info: 'ZedVerify.W91.ExplicitDotLoopFieldBindingSound.resolveRead_dotFieldPrimed_unambiguous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms resolveRead_dotFieldPrimed_unambiguous

/--
info: 'ZedVerify.W91.ExplicitDotLoopFieldBindingSound.resolveWrite_dotPrimed_disjoint_from_localBind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms resolveWrite_dotPrimed_disjoint_from_localBind

/--
info: 'ZedVerify.W91.ExplicitDotLoopFieldBindingSound.runLoop_preserves_outer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms runLoop_preserves_outer

/--
info: 'ZedVerify.W91.ExplicitDotLoopFieldBindingSound.evalStmts_preserves_genPrev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms evalStmts_preserves_genPrev

/--
info: 'ZedVerify.W91.ExplicitDotLoopFieldBindingSound.nestedBlock_preserves_outer_genPrev_stepLocals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms nestedBlock_preserves_outer_genPrev_stepLocals

/--
info: 'ZedVerify.W91.ExplicitDotLoopFieldBindingSound.runLoop_dotSelfContained_outer_noninterference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms runLoop_dotSelfContained_outer_noninterference

/--
info: 'ZedVerify.W91.ExplicitDotLoopFieldBindingSound.extractFinalRecord_outer_noninterference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms extractFinalRecord_outer_noninterference

/--
info: 'ZedVerify.W91.ExplicitDotLoopFieldBindingSound.extractFinalRecord_keys_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms extractFinalRecord_keys_sound

/--
info: 'ZedVerify.W91.ExplicitDotLoopFieldBindingSound.form3_bare_acc_vs_primed_acc_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms form3_bare_acc_vs_primed_acc_distinct

/--
info: 'ZedVerify.W91.ExplicitDotLoopFieldBindingSound.classifyLoopForm_form2_requires_no_bare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms classifyLoopForm_form2_requires_no_bare

/--
info: 'ZedVerify.W91.ExplicitDotLoopFieldBindingSound.neg_ctrl_inplace_clobber_genPrev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms neg_ctrl_inplace_clobber_genPrev

/--
info: 'ZedVerify.W91.ExplicitDotLoopFieldBindingSound.witness_01_outer_collision_isolated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms witness_01_outer_collision_isolated

/--
info: 'ZedVerify.W91.ExplicitDotLoopFieldBindingSound.witness_04_nested_block_local_isolation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms witness_04_nested_block_local_isolation

end ZedVerify.W91.ExplicitDotLoopFieldBindingSound
