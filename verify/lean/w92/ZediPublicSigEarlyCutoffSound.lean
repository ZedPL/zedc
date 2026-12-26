/-!
# Soundness of `.zedi` Public-Export Signature Early Cutoff

Mechanized zero-trust Lean 4 formalization and proof of ZedC's `.zedi`
public-export signature early-cutoff optimization
(`zed/selfhost/driver/zedi_codec.zed`, `zed/selfhost/driver/zedi_cache.zed`,
`zed/selfhost/driver/global_cache_cutoff.zed`,
`zed/selfhost/driver/global_cache/cache_key.zed`).

## What is proved
1. **Type, Effect, Capability, and ABI Algebra**:
   - Models Zed value types (`ZedTy`, including primitives, range-refined integers,
     arrays, tuples, nominal structs/unions), callable signatures (`ExportSig` with
     parameter types, return type, effect rows, capability port sets, and
     ABI-visible inline constants), and compiler ABI tags (`AbiTag`).
2. **Canonical `.zedi` Public-Export Interface Extraction**:
   - `extractZediInterface` projects a `ModuleSource` onto its canonical sorted
     public `ExportSig` list, discarding implementation bodies and all private
     (`isPublic = false`) declarations.
   - Proves that body-only edits, arbitrary private-declaration churn (additions,
     deletions, signature/body edits), and permutations of distinct public
     declarations preserve `extractZediInterface` bit-for-bit.
3. **Separate-Compilation Downstream Checker & Non-Interference**:
   - Models an executable expression and module checker (`checkExpr`, `checkDecl`,
     `checkModule`) that verifies cross-module calls and constant references
     exclusively through upstream `.zedi` interfaces, enforcing ABI compatibility,
     argument/return type matching, effect-row containment, capability-port
     containment, and inline-constant consistency.
   - Proves `checkModule_preserved_by_iface_eq` and
     `bodyOnlyEdit_preserves_downstream_check`: any body-only edit to an upstream
     module leaving its `.zedi` public interface unchanged preserves the exact
     check validity of every downstream module.
4. **Workspace DAG Incremental Early-Cutoff Soundness**:
   - Models topologically ordered multi-module workspaces, full cold re-checking
     (`checkWorkspaceCold`), and incremental early-cutoff re-checking
     (`checkWorkspaceIncremental`) that re-checks edited roots and skips all
     unedited downstream modules whenever upstream `.zedi` interfaces match.
   - Proves `transitive_early_cutoff_sound` (equivalence with full cold re-check
     across arbitrary transitive dependency chains) and `digest_cutoff_sound`
     (bridging structural interface equality to content-addressed `.zedi` digests
     under explicit injectivity).
5. **Negative Counterexample Theorems & Executable Witnesses**:
   - Proves 9 negative counterexample theorems demonstrating necessity of each
     cutoff invariant (return type, parameter type, effect row, capability port,
     ABI tag, visibility downgrade, inline constant, self-recheck requirement,
     and hash injectivity).
   - Provides kernel-checked executable witnesses via `rfl` and `decide` on a
     3-module workspace DAG (`ModCore -> ModMid -> ModApp`).

Pure core Lean 4 (`Init` only): standalone zero-dependency proof, fully total
and kernel-verified with zero trust assumptions.
-/

namespace ZedVerify.W92.ZediPublicSigEarlyCutoffSound

/-! ## Part 1: Identifiers, ABI Tags, Types, Effects, Capabilities, and Signatures -/

abbrev ModId := Nat
abbrev SymId := Nat
abbrev EffectId := Nat
abbrev CapId := Nat
abbrev Digest := Nat

/-- Compiler ABI & target metadata baked into every `.zedi` summary. -/
structure AbiTag where
  abiVersion : Nat
  targetTripleId : Nat
  callingConv : Nat
  deriving Repr, DecidableEq

/-- ABI-visible compile-time constant value (folded across module boundaries). -/
inductive ConstVal where
  | cInt (n : Int)
  | cBool (b : Bool)
  | cUnit
  deriving Repr, DecidableEq

/-- Core Zed value type algebra. -/
inductive ZedTy where
  | tyInt
  | tyBool
  | tyStr
  | tyUnit
  | tyBytes
  | tyIntRange (lo : Int) (hi : Int)
  | tyArr (elem : ZedTy)
  | tyTuple (fst : ZedTy) (snd : ZedTy)
  | tyStruct (id : Nat) (layoutHash : Nat)
  | tyUnion (id : Nat) (layoutHash : Nat)
  deriving Repr, DecidableEq

/-- Public callable/value contract exported in a `.zedi` interface. -/
structure ExportSig where
  sym : SymId
  params : List ZedTy
  retTy : ZedTy
  effects : List EffectId
  caps : List CapId
  inlineConst : Option ConstVal
  deriving Repr, DecidableEq

/-- Canonical `.zedi` public interface summary for a single compiled module. -/
structure ZediInterface where
  modId : ModId
  abi : AbiTag
  schemaVersion : Nat
  exports : List ExportSig
  deriving Repr, DecidableEq

/-! ## Part 2: Expression Language & Module Source Representation -/

mutual
  /-- Core Zed expression AST supporting local calls, cross-module calls,
      cross-module inline constants, effects, and capability port uses. -/
  inductive Expr where
    | eLitInt (n : Int)
    | eLitBool (b : Bool)
    | eLitStr (tag : Nat)
    | eLitUnit
    | eLocal (idx : Nat)
    | eLocalCall (sym : SymId) (args : ExprList)
    | eExtCall (targetMod : ModId) (sym : SymId) (args : ExprList)
    | eExtConst (targetMod : ModId) (sym : SymId) (expectedConst : Option ConstVal)
    | eIf (cond : Expr) (thn : Expr) (els : Expr)
    | eLet (val : Expr) (body : Expr)
    | ePerform (eff : EffectId) (arg : Expr)
    | eUseCap (cap : CapId) (arg : Expr)
    deriving Repr, DecidableEq

  inductive ExprList where
    | nil
    | cons (hd : Expr) (tl : ExprList)
    deriving Repr, DecidableEq
end

/-- A single top-level declaration inside a Zed module. -/
structure Decl where
  sym : SymId
  isPublic : Bool
  params : List ZedTy
  retTy : ZedTy
  effects : List EffectId
  caps : List CapId
  inlineConst : Option ConstVal
  body : Expr
  deriving Repr, DecidableEq

/-- Complete source unit of a Zed module (interface + private helpers + bodies). -/
structure ModuleSource where
  modId : ModId
  abi : AbiTag
  deps : List ModId
  decls : List Decl
  deriving Repr, DecidableEq

/-! ## Part 3: Canonical `.zedi` Export-Signature Extraction -/

/-- Project a single declaration to its public `ExportSig` (dropping `body`). -/
def declToExportSig (d : Decl) : ExportSig :=
  { sym := d.sym
    params := d.params
    retTy := d.retTy
    effects := d.effects
    caps := d.caps
    inlineConst := d.inlineConst }

/-- Insertion of an `ExportSig` into a `sym`-sorted list. -/
def insertExportSorted (x : ExportSig) : List ExportSig → List ExportSig
  | [] => [x]
  | y :: ys =>
    if x.sym ≤ y.sym then
      x :: y :: ys
    else
      y :: insertExportSorted x ys

/-- Deterministic canonical sort of exported signatures by `sym`. -/
def sortExports : List ExportSig → List ExportSig
  | [] => []
  | x :: xs => insertExportSorted x (sortExports xs)

/-- Filter to public declarations and project to `ExportSig` (raw order). -/
def rawPublicExports : List Decl → List ExportSig
  | [] => []
  | d :: ds =>
    if d.isPublic then
      declToExportSig d :: rawPublicExports ds
    else
      rawPublicExports ds

/-- Extract the canonical `.zedi` public interface summary of a module. -/
def extractZediInterface (schemaVersion : Nat) (m : ModuleSource) : ZediInterface :=
  { modId := m.modId
    abi := m.abi
    schemaVersion := schemaVersion
    exports := sortExports (rawPublicExports m.decls) }

/-! ### Sorting & Permutation Properties of Canonical Exports -/

theorem insertExportSorted_comm_of_ne (x y : ExportSig) (hne : x.sym ≠ y.sym)
    (xs : List ExportSig) :
    insertExportSorted x (insertExportSorted y xs) =
      insertExportSorted y (insertExportSorted x xs) := by
  have hne' : (x.sym : Nat) ≠ (y.sym : Nat) := hne
  induction xs with
  | nil =>
    simp only [insertExportSorted]
    by_cases hxy : x.sym ≤ y.sym
    · have hyx : ¬ y.sym ≤ x.sym := fun h => hne' (Nat.le_antisymm hxy h)
      simp [hxy, hyx]
    · have hyx : y.sym ≤ x.sym := Nat.le_of_not_ge hxy
      simp [hxy, hyx]
  | cons z zs ih =>
    simp only [insertExportSorted]
    by_cases hyz : y.sym ≤ z.sym
    · by_cases hxz : x.sym ≤ z.sym
      · by_cases hxy : x.sym ≤ y.sym
        · have hyx : ¬ y.sym ≤ x.sym := fun h => hne' (Nat.le_antisymm hxy h)
          simp [hyz, hxz, hxy, hyx, insertExportSorted]
        · have hyx : y.sym ≤ x.sym := Nat.le_of_not_ge hxy
          simp [hyz, hxz, hxy, hyx, insertExportSorted]
      · have hxy : ¬ x.sym ≤ y.sym := fun h => hxz (Nat.le_trans h hyz)
        simp [hyz, hxz, hxy, insertExportSorted]
    · by_cases hxz : x.sym ≤ z.sym
      · have hyx : ¬ y.sym ≤ x.sym := fun h => hyz (Nat.le_trans h hxz)
        simp [hyz, hxz, hyx, insertExportSorted]
      · simp [hyz, hxz, insertExportSorted, ih]

/-- Predicate that a list of `ExportSig` has pairwise distinct symbol IDs. -/
def DistinctSyms : List ExportSig → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x.sym ≠ y.sym) ∧ DistinctSyms xs

/-- Inductive permutation relation on `ExportSig` lists. -/
inductive ExportPerm : List ExportSig → List ExportSig → Prop where
  | nil : ExportPerm [] []
  | cons (x : ExportSig) {l1 l2 : List ExportSig} :
      ExportPerm l1 l2 → ExportPerm (x :: l1) (x :: l2)
  | swap (x y : ExportSig) (l : List ExportSig) :
      ExportPerm (y :: x :: l) (x :: y :: l)
  | trans {l1 l2 l3 : List ExportSig} :
      ExportPerm l1 l2 → ExportPerm l2 l3 → ExportPerm l1 l3

theorem exportPerm_mem {l1 l2 : List ExportSig} (hp : ExportPerm l1 l2) :
    ∀ z, z ∈ l1 ↔ z ∈ l2 := by
  induction hp with
  | nil => intro z; exact Iff.rfl
  | cons x _ ih =>
    intro z
    simp only [List.mem_cons]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr ((ih z).mp h)
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr ((ih z).mpr h)
  | swap x y l =>
    intro z
    simp only [List.mem_cons]
    constructor
    · rintro (rfl | rfl | h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
    · rintro (rfl | rfl | h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
  | trans _ _ ih1 ih2 =>
    intro z
    exact Iff.trans (ih1 z) (ih2 z)

theorem exportPerm_distinctSyms {l1 l2 : List ExportSig} (hp : ExportPerm l1 l2) :
    DistinctSyms l1 → DistinctSyms l2 := by
  induction hp with
  | nil => intro h; exact h
  | cons x hp ih =>
    rintro ⟨hfresh, hdist⟩
    refine ⟨?_, ih hdist⟩
    intro y hy
    exact hfresh y ((exportPerm_mem hp y).mpr hy)
  | swap x y l =>
    rintro ⟨hy_fresh, hx_fresh, hdist⟩
    refine ⟨?_, ?_, hdist⟩
    · intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Ne.symm (hy_fresh x (List.Mem.head _))
      · exact hx_fresh z hz
    · intro z hz
      exact hy_fresh z (List.Mem.tail _ hz)
  | trans _ _ ih1 ih2 =>
    intro h
    exact ih2 (ih1 h)

/-- Canonical sorting is invariant under any permutation of distinct-symbol exports. -/
theorem sortExports_perm_eq {l1 l2 : List ExportSig}
    (hp : ExportPerm l1 l2) (hdist : DistinctSyms l1) :
    sortExports l1 = sortExports l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    simp only [sortExports]
    rw [ih hdist.2]
  | swap x y l =>
    simp only [sortExports]
    have hne : y.sym ≠ x.sym := hdist.1 x (List.Mem.head _)
    exact insertExportSorted_comm_of_ne y x hne (sortExports l)
  | trans hp1 _ ih1 ih2 =>
    have hdist2 : DistinctSyms _ := exportPerm_distinctSyms hp1 hdist
    exact Eq.trans (ih1 hdist) (ih2 hdist2)

/-! ## Part 4: Separate-Compilation Downstream Module Checker -/

/-- Association-list lookup of a `ZediInterface` by `ModId`. -/
def lookupIface (env : List (ModId × ZediInterface)) (mid : ModId) : Option ZediInterface :=
  match env with
  | [] => none
  | (k, v) :: rest => if k == mid then some v else lookupIface rest mid

/-- Lookup an exported signature in a `.zedi` interface by `SymId`. -/
def lookupExport (exports : List ExportSig) (sym : SymId) : Option ExportSig :=
  match exports with
  | [] => none
  | e :: rest => if e.sym == sym then some e else lookupExport rest sym

/-- Lookup a local declaration in a module by `SymId`. -/
def lookupLocalDecl (decls : List Decl) (sym : SymId) : Option Decl :=
  match decls with
  | [] => none
  | d :: rest => if d.sym == sym then some d else lookupLocalDecl rest sym

/-- Decidable membership of a `Nat` in a `List Nat`. -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || memNat x ys

/-- Subset check on `Nat` lists (used for effect rows and capability port sets). -/
def subsetNat (sub sup : List Nat) : Bool :=
  sub.all (fun x => memNat x sup)

/-- Safe indexed lookup into local variable type context. -/
def lookupLocalTy : List ZedTy → Nat → Option ZedTy
  | [], _ => none
  | t :: _, 0 => some t
  | _ :: ts, n + 1 => lookupLocalTy ts n

mutual
  /-- Executable separate-compilation expression checker.
      Cross-module calls and constants consult ONLY `env` (the `.zedi` public
      interfaces of dependencies), never upstream bodies or private helpers. -/
  def checkExpr
      (env : List (ModId × ZediInterface))
      (callerAbi : AbiTag)
      (localDecls : List Decl)
      (locals : List ZedTy)
      (allowedEffs : List EffectId)
      (allowedCaps : List CapId) : Expr → Option ZedTy
    | .eLitInt _ => some .tyInt
    | .eLitBool _ => some .tyBool
    | .eLitStr _ => some .tyStr
    | .eLitUnit => some .tyUnit
    | .eLocal idx => lookupLocalTy locals idx
    | .eLocalCall sym args =>
      match lookupLocalDecl localDecls sym with
      | none => none
      | some callee =>
        if subsetNat callee.effects allowedEffs && subsetNat callee.caps allowedCaps then
          if checkExprList env callerAbi localDecls locals allowedEffs allowedCaps args callee.params
          then some callee.retTy
          else none
        else none
    | .eExtCall targetMod sym args =>
      match lookupIface env targetMod with
      | none => none
      | some iface =>
        if iface.abi == callerAbi then
          match lookupExport iface.exports sym with
          | none => none
          | some sig =>
            if subsetNat sig.effects allowedEffs && subsetNat sig.caps allowedCaps then
              if checkExprList env callerAbi localDecls locals allowedEffs allowedCaps args sig.params
              then some sig.retTy
              else none
            else none
        else none
    | .eExtConst targetMod sym expectedConst =>
      match lookupIface env targetMod with
      | none => none
      | some iface =>
        if iface.abi == callerAbi then
          match lookupExport iface.exports sym with
          | none => none
          | some sig =>
            if sig.params.isEmpty &&
               subsetNat sig.effects allowedEffs &&
               subsetNat sig.caps allowedCaps &&
               (match expectedConst with
                | none => true
                | some c => sig.inlineConst == some c)
            then some sig.retTy
            else none
        else none
    | .eIf cond thn els =>
      match checkExpr env callerAbi localDecls locals allowedEffs allowedCaps cond with
      | some .tyBool =>
        match checkExpr env callerAbi localDecls locals allowedEffs allowedCaps thn,
              checkExpr env callerAbi localDecls locals allowedEffs allowedCaps els with
        | some t1, some t2 => if t1 == t2 then some t1 else none
        | _, _ => none
      | _ => none
    | .eLet val body =>
      match checkExpr env callerAbi localDecls locals allowedEffs allowedCaps val with
      | none => none
      | some tv => checkExpr env callerAbi localDecls (tv :: locals) allowedEffs allowedCaps body
    | .ePerform eff arg =>
      if memNat eff allowedEffs then
        checkExpr env callerAbi localDecls locals allowedEffs allowedCaps arg
      else none
    | .eUseCap cap arg =>
      if memNat cap allowedCaps then
        checkExpr env callerAbi localDecls locals allowedEffs allowedCaps arg
      else none

  /-- Check an argument list against expected parameter types. -/
  def checkExprList
      (env : List (ModId × ZediInterface))
      (callerAbi : AbiTag)
      (localDecls : List Decl)
      (locals : List ZedTy)
      (allowedEffs : List EffectId)
      (allowedCaps : List CapId) : ExprList → List ZedTy → Bool
    | .nil, [] => true
    | .cons e es, t :: ts =>
      match checkExpr env callerAbi localDecls locals allowedEffs allowedCaps e with
      | some te =>
        (te == t) &&
          checkExprList env callerAbi localDecls locals allowedEffs allowedCaps es ts
      | none => false
    | _, _ => false
end

/-- Check a single declaration `d` in module `m` against upstream `.zedi` interfaces `env`. -/
def checkDecl (env : List (ModId × ZediInterface)) (m : ModuleSource) (d : Decl) : Bool :=
  match checkExpr env m.abi m.decls d.params d.effects d.caps d.body with
  | some actualRet => actualRet == d.retTy
  | none => false

/-- Check that every declared dependency of `m` is present in `env` with a matching ABI. -/
def depsAvailable (env : List (ModId × ZediInterface)) (abi : AbiTag) (deps : List ModId) : Bool :=
  deps.all (fun dep =>
    match lookupIface env dep with
    | some iface => iface.abi == abi
    | none => false)

mutual
  /-- Check that all external module references inside an expression are declared in `deps`. -/
  def exprClosedUnderDeps (deps : List ModId) : Expr → Bool
    | .eLitInt _ => true
    | .eLitBool _ => true
    | .eLitStr _ => true
    | .eLitUnit => true
    | .eLocal _ => true
    | .eLocalCall _ args => exprListClosedUnderDeps deps args
    | .eExtCall targetMod _ args => memNat targetMod deps && exprListClosedUnderDeps deps args
    | .eExtConst targetMod _ _ => memNat targetMod deps
    | .eIf c t f =>
      exprClosedUnderDeps deps c && exprClosedUnderDeps deps t && exprClosedUnderDeps deps f
    | .eLet v b => exprClosedUnderDeps deps v && exprClosedUnderDeps deps b
    | .ePerform _ arg => exprClosedUnderDeps deps arg
    | .eUseCap _ arg => exprClosedUnderDeps deps arg

  /-- Check that all external module references inside an argument list are declared in `deps`. -/
  def exprListClosedUnderDeps (deps : List ModId) : ExprList → Bool
    | .nil => true
    | .cons e es => exprClosedUnderDeps deps e && exprListClosedUnderDeps deps es
end

/-- Complete separate-compilation check of module `m` against `.zedi` environment `env`.
    Enforces:
    1. All declared `m.deps` are present in `env` with matching `m.abi`.
    2. Every external reference in `m`'s declarations targets a declared dependency in `m.deps`.
    3. Every declaration in `m` type-, effect-, and capability-checks. -/
def checkModule (env : List (ModId × ZediInterface)) (m : ModuleSource) : Bool :=
  depsAvailable env m.abi m.deps &&
  m.decls.all (fun d => exprClosedUnderDeps m.deps d.body && checkDecl env m d)

/-! ## Part 5: Non-Interference & Body-Only Edit Preservation Theorems -/

/-- Two interface environments agree on a set of dependency module IDs. -/
def EnvAgreesOn (deps : List ModId) (env1 env2 : List (ModId × ZediInterface)) : Prop :=
  ∀ mid, memNat mid deps = true → lookupIface env1 mid = lookupIface env2 mid

mutual
  /-- Core non-interference theorem: `checkExpr` depends ONLY on the `.zedi` interfaces
      of the module's declared dependencies. -/
  theorem checkExpr_env_congr
      {deps : List ModId} {env1 env2 : List (ModId × ZediInterface)}
      (hagree : EnvAgreesOn deps env1 env2)
      (callerAbi : AbiTag) (localDecls : List Decl)
      (allowedEffs : List EffectId) (allowedCaps : List CapId)
      (e : Expr) (locals : List ZedTy)
      (hclosed : exprClosedUnderDeps deps e = true) :
      checkExpr env1 callerAbi localDecls locals allowedEffs allowedCaps e =
      checkExpr env2 callerAbi localDecls locals allowedEffs allowedCaps e := by
    match e with
    | .eLitInt _ => rfl
    | .eLitBool _ => rfl
    | .eLitStr _ => rfl
    | .eLitUnit => rfl
    | .eLocal _ => rfl
    | .eLocalCall sym args =>
      simp only [exprClosedUnderDeps] at hclosed
      simp only [checkExpr]
      cases lookupLocalDecl localDecls sym with
      | none => rfl
      | some callee =>
        dsimp only
        rw [checkExprList_env_congr hagree callerAbi localDecls allowedEffs allowedCaps
              args locals callee.params hclosed]
    | .eExtCall targetMod sym args =>
      simp only [exprClosedUnderDeps, Bool.and_eq_true] at hclosed
      simp only [checkExpr, hagree targetMod hclosed.1]
      cases lookupIface env2 targetMod with
      | none => rfl
      | some iface =>
        dsimp only
        cases (iface.abi == callerAbi) with
        | false => rfl
        | true =>
          cases lookupExport iface.exports sym with
          | none => rfl
          | some sig =>
            dsimp only
            rw [checkExprList_env_congr hagree callerAbi localDecls allowedEffs allowedCaps
                  args locals sig.params hclosed.2]
    | .eExtConst targetMod sym expectedConst =>
      simp only [exprClosedUnderDeps] at hclosed
      simp only [checkExpr, hagree targetMod hclosed]
    | .eIf c t f =>
      simp only [exprClosedUnderDeps, Bool.and_eq_true] at hclosed
      simp only [checkExpr]
      rw [checkExpr_env_congr hagree callerAbi localDecls allowedEffs allowedCaps
            c locals hclosed.1.1]
      rw [checkExpr_env_congr hagree callerAbi localDecls allowedEffs allowedCaps
            t locals hclosed.1.2]
      rw [checkExpr_env_congr hagree callerAbi localDecls allowedEffs allowedCaps
            f locals hclosed.2]
    | .eLet v b =>
      simp only [exprClosedUnderDeps, Bool.and_eq_true] at hclosed
      simp only [checkExpr]
      rw [checkExpr_env_congr hagree callerAbi localDecls allowedEffs allowedCaps
            v locals hclosed.1]
      cases checkExpr env2 callerAbi localDecls locals allowedEffs allowedCaps v with
      | none => rfl
      | some tv =>
        exact checkExpr_env_congr hagree callerAbi localDecls allowedEffs allowedCaps
          b (tv :: locals) hclosed.2
    | .ePerform eff arg =>
      simp only [exprClosedUnderDeps] at hclosed
      simp only [checkExpr]
      rw [checkExpr_env_congr hagree callerAbi localDecls allowedEffs allowedCaps
            arg locals hclosed]
    | .eUseCap cap arg =>
      simp only [exprClosedUnderDeps] at hclosed
      simp only [checkExpr]
      rw [checkExpr_env_congr hagree callerAbi localDecls allowedEffs allowedCaps
            arg locals hclosed]

  /-- Non-interference for argument-list typechecking. -/
  theorem checkExprList_env_congr
      {deps : List ModId} {env1 env2 : List (ModId × ZediInterface)}
      (hagree : EnvAgreesOn deps env1 env2)
      (callerAbi : AbiTag) (localDecls : List Decl)
      (allowedEffs : List EffectId) (allowedCaps : List CapId)
      (es : ExprList) (locals : List ZedTy) (params : List ZedTy)
      (hclosed : exprListClosedUnderDeps deps es = true) :
      checkExprList env1 callerAbi localDecls locals allowedEffs allowedCaps es params =
      checkExprList env2 callerAbi localDecls locals allowedEffs allowedCaps es params := by
    match es, params with
    | .nil, [] => rfl
    | .nil, _ :: _ => rfl
    | .cons _ _, [] => rfl
    | .cons hd tl, t :: ts =>
      simp only [exprListClosedUnderDeps, Bool.and_eq_true] at hclosed
      simp only [checkExprList]
      rw [checkExpr_env_congr hagree callerAbi localDecls allowedEffs allowedCaps
            hd locals hclosed.1]
      rw [checkExprList_env_congr hagree callerAbi localDecls allowedEffs allowedCaps
            tl locals ts hclosed.2]
end

theorem depsAvailable_congr
    {deps : List ModId} {env1 env2 : List (ModId × ZediInterface)}
    (hagree : EnvAgreesOn deps env1 env2) (abi : AbiTag) :
    depsAvailable env1 abi deps = depsAvailable env2 abi deps := by
  simp only [depsAvailable]
  induction deps with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.all_cons]
    have hd : lookupIface env1 d = lookupIface env2 d := by
      apply hagree d
      simp [memNat]
    have hrest : EnvAgreesOn ds env1 env2 := by
      intro mid hmid
      apply hagree mid
      simp [memNat, hmid]
    rw [hd, ih hrest]

/-- Module-level check preservation: if two `.zedi` environments agree on all
    dependencies of `m`, `checkModule` returns the exact same `Bool`. -/
theorem checkModule_preserved_by_iface_eq
    {env1 env2 : List (ModId × ZediInterface)} {m : ModuleSource}
    (hagree : EnvAgreesOn m.deps env1 env2) :
    checkModule env1 m = checkModule env2 m := by
  simp only [checkModule]
  rw [depsAvailable_congr hagree m.abi]
  congr 1
  have hdecl :
      ∀ (ds : List Decl),
        ds.all (fun d => exprClosedUnderDeps m.deps d.body && checkDecl env1 m d) =
        ds.all (fun d => exprClosedUnderDeps m.deps d.body && checkDecl env2 m d) := by
    intro ds
    induction ds with
    | nil => rfl
    | cons d rest ih =>
      simp only [List.all_cons]
      rw [ih]
      cases hcl : exprClosedUnderDeps m.deps d.body with
      | false => simp
      | true =>
        simp only [Bool.true_and]
        unfold checkDecl
        rw [checkExpr_env_congr hagree m.abi m.decls d.effects d.caps d.body d.params hcl]
  exact hdecl m.decls

/-! ### Body-Only Edit Relations & Interface Preservation -/

/-- A strict body-only edit to a module: same `modId`, `abi`, `deps`, and identical
    public export list (bodies and private declarations may change arbitrarily). -/
structure BodyOnlyEdit (m1 m2 : ModuleSource) : Prop where
  sameModId : m1.modId = m2.modId
  sameAbi : m1.abi = m2.abi
  sameDeps : m1.deps = m2.deps
  samePublicExports : rawPublicExports m1.decls = rawPublicExports m2.decls

/-- A generalized body-only + public-declaration-reorder edit: public declarations
    with distinct symbol IDs may also be reordered in the source file. -/
structure ReorderBodyOnlyEdit (m1 m2 : ModuleSource) : Prop where
  sameModId : m1.modId = m2.modId
  sameAbi : m1.abi = m2.abi
  sameDeps : m1.deps = m2.deps
  distinctPublic : DistinctSyms (rawPublicExports m1.decls)
  permPublicExports : ExportPerm (rawPublicExports m1.decls) (rawPublicExports m2.decls)

/-- Any `BodyOnlyEdit` preserves the extracted `.zedi` interface identically. -/
theorem bodyOnlyEdit_preserves_zedi_interface {m1 m2 : ModuleSource} (sv : Nat)
    (hedit : BodyOnlyEdit m1 m2) :
    extractZediInterface sv m1 = extractZediInterface sv m2 := by
  simp only [extractZediInterface, hedit.sameModId, hedit.sameAbi, hedit.samePublicExports]

/-- Any `ReorderBodyOnlyEdit` preserves the canonical sorted `.zedi` interface identically. -/
theorem reorderBodyOnlyEdit_preserves_zedi_interface {m1 m2 : ModuleSource} (sv : Nat)
    (hedit : ReorderBodyOnlyEdit m1 m2) :
    extractZediInterface sv m1 = extractZediInterface sv m2 := by
  simp only [extractZediInterface, hedit.sameModId, hedit.sameAbi]
  congr 1
  exact sortExports_perm_eq hedit.permPublicExports hedit.distinctPublic

/-- Appending or prepending private declarations (`isPublic = false`) is completely
    invisible to `rawPublicExports` and `extractZediInterface`. -/
theorem private_decls_invisible (privs : List Decl) (pubRest : List Decl)
    (hallPriv : ∀ d ∈ privs, d.isPublic = false) :
    rawPublicExports (privs ++ pubRest) = rawPublicExports pubRest := by
  induction privs with
  | nil => rfl
  | cons p ps ih =>
    have hp : p.isPublic = false := hallPriv p (List.Mem.head _)
    have hps : ∀ d ∈ ps, d.isPublic = false := fun d hd => hallPriv d (List.Mem.tail _ hd)
    simp only [List.cons_append, rawPublicExports, hp]
    exact ih hps

/-- Updating a single upstream module's interface in an environment. -/
def updateIface (env : List (ModId × ZediInterface)) (mid : ModId) (iface : ZediInterface) :
    List (ModId × ZediInterface) :=
  (mid, iface) :: env

theorem lookupIface_update_same (env : List (ModId × ZediInterface)) (mid : ModId)
    (iface : ZediInterface) :
    lookupIface (updateIface env mid iface) mid = some iface := by
  simp [updateIface, lookupIface]

theorem lookupIface_update_other (env : List (ModId × ZediInterface)) (mid k : ModId)
    (iface : ZediInterface) (hne : mid ≠ k) :
    lookupIface (updateIface env mid iface) k = lookupIface env k := by
  have hbeq : (mid == k) = false := by
    cases h : (mid == k) with
    | false => rfl
    | true => exact False.elim (hne (beq_iff_eq.mp h))
  simp [updateIface, lookupIface, hbeq]

/-- Single-upstream body-only edit soundness: replacing upstream `u1` with `u2`
    under `BodyOnlyEdit u1 u2` preserves the exact check validity of ANY downstream
    module `d`! -/
theorem bodyOnlyEdit_preserves_downstream_check
    (sv : Nat) (baseEnv : List (ModId × ZediInterface))
    (u1 u2 d : ModuleSource)
    (hedit : BodyOnlyEdit u1 u2) :
    checkModule (updateIface baseEnv u2.modId (extractZediInterface sv u2)) d =
    checkModule (updateIface baseEnv u1.modId (extractZediInterface sv u1)) d := by
  have hiface : extractZediInterface sv u1 = extractZediInterface sv u2 :=
    bodyOnlyEdit_preserves_zedi_interface sv hedit
  rw [hedit.sameModId, hiface]

/-- Generalized single-upstream soundness with public declaration reordering. -/
theorem reorderBodyOnlyEdit_preserves_downstream_check
    (sv : Nat) (baseEnv : List (ModId × ZediInterface))
    (u1 u2 d : ModuleSource)
    (hedit : ReorderBodyOnlyEdit u1 u2) :
    checkModule (updateIface baseEnv u2.modId (extractZediInterface sv u2)) d =
    checkModule (updateIface baseEnv u1.modId (extractZediInterface sv u1)) d := by
  have hiface : extractZediInterface sv u1 = extractZediInterface sv u2 :=
    reorderBodyOnlyEdit_preserves_zedi_interface sv hedit
  rw [hedit.sameModId, hiface]

/-! ## Part 6: Multi-Module Workspace DAG & Incremental Early-Cutoff Planner -/

/-- A workspace is a topologically ordered list of modules (upstream dependencies
    appear earlier than downstream dependents). -/
abbrev Workspace := List ModuleSource

/-- Build the `.zedi` interface environment for a workspace. -/
def buildWorkspaceEnv (sv : Nat) : Workspace → List (ModId × ZediInterface)
  | [] => []
  | m :: ms => (m.modId, extractZediInterface sv m) :: buildWorkspaceEnv sv ms

/-- Lookup cached check result for a module ID. -/
def lookupCheckResult (res : List (ModId × Bool)) (mid : ModId) : Option Bool :=
  match res with
  | [] => none
  | (k, v) :: rest => if k == mid then some v else lookupCheckResult rest mid

/-- Cold full-workspace check: checks every module in `ws` against `env` from scratch. -/
def checkWorkspaceCold (env : List (ModId × ZediInterface)) : Workspace → List (ModId × Bool)
  | [] => []
  | m :: ms => (m.modId, checkModule env m) :: checkWorkspaceCold env ms

/-- Early-cutoff check for a pair of old/new module lists (aligned by position):
    - If `mOld == mNew` AND `cutoffActive` (all previously processed modules kept
      identical `.zedi` interfaces), we **skip** re-checking `mNew` and reuse the
      cached `oldOk` result in O(1)!
    - Otherwise we re-check `mNew` against `newEnv`.
    - If `extractZediInterface sv mOld != extractZediInterface sv mNew`, `cutoffActive`
      becomes `false` for all subsequent (downstream) modules in the topological order. -/
def checkWorkspaceIncrementalAux
    (sv : Nat)
    (newEnv : List (ModId × ZediInterface))
    (cutoffActive : Bool) :
    Workspace → Workspace → List (ModId × Bool) → List (ModId × Bool)
  | [], [], _ => []
  | mOld :: oldRest, mNew :: newRest, (_, oldOk) :: resRest =>
    let ifaceUnchanged :=
      (mOld.modId == mNew.modId) &&
      (extractZediInterface sv mOld == extractZediInterface sv mNew)
    let ok :=
      if cutoffActive && (mOld == mNew) then
        oldOk
      else
        checkModule newEnv mNew
    let nextCutoff := cutoffActive && ifaceUnchanged
    (mNew.modId, ok) :: checkWorkspaceIncrementalAux sv newEnv nextCutoff oldRest newRest resRest
  | _, newRest, _ => checkWorkspaceCold newEnv newRest

/-- Top-level incremental workspace check with `.zedi` early cutoff. -/
def checkWorkspaceIncremental
    (sv : Nat) (oldWs newWs : Workspace) (oldResults : List (ModId × Bool)) :
    List (ModId × Bool) :=
  checkWorkspaceIncrementalAux sv (buildWorkspaceEnv sv newWs) true oldWs newWs oldResults

/-- Every module pair in `(oldWs, newWs)` preserves its `.zedi` interface. -/
def AllInterfacesPreserved (sv : Nat) : Workspace → Workspace → Prop
  | [], [] => True
  | m1 :: r1, m2 :: r2 =>
    m1.modId = m2.modId ∧
    extractZediInterface sv m1 = extractZediInterface sv m2 ∧
    AllInterfacesPreserved sv r1 r2
  | _, _ => False

/-- If all modules in `(oldWs, newWs)` preserve their `.zedi` interface, the built
    workspace environments are bit-for-bit identical! -/
theorem buildWorkspaceEnv_eq_of_allInterfacesPreserved
    (sv : Nat) :
    ∀ {oldWs newWs : Workspace},
      AllInterfacesPreserved sv oldWs newWs →
      buildWorkspaceEnv sv oldWs = buildWorkspaceEnv sv newWs
  | [], [], _ => rfl
  | m1 :: r1, m2 :: r2, ⟨hId, hIface, hRest⟩ => by
    simp only [buildWorkspaceEnv, hId, hIface]
    rw [buildWorkspaceEnv_eq_of_allInterfacesPreserved sv hRest]

/-- **Main End-to-End Transitive Early-Cutoff Soundness Theorem**:
    Suppose `oldResults = checkWorkspaceCold (buildWorkspaceEnv sv oldWs) oldWs`.
    Whenever a set of edits transforms `oldWs` into `newWs` such that every module's
    `.zedi` public interface is preserved (`AllInterfacesPreserved sv oldWs newWs`),
    the incremental early-cutoff checker (which skips re-checking ALL unedited
    downstream modules in O(1)) produces the EXACT SAME result list as a full
    cold re-check of `newWs` from scratch! -/
theorem transitive_early_cutoff_sound
    (sv : Nat) (oldWs newWs : Workspace)
    (hPres : AllInterfacesPreserved sv oldWs newWs) :
    checkWorkspaceIncremental sv oldWs newWs
      (checkWorkspaceCold (buildWorkspaceEnv sv oldWs) oldWs) =
    checkWorkspaceCold (buildWorkspaceEnv sv newWs) newWs := by
  have hEnv : buildWorkspaceEnv sv oldWs = buildWorkspaceEnv sv newWs :=
    buildWorkspaceEnv_eq_of_allInterfacesPreserved sv hPres
  unfold checkWorkspaceIncremental
  suffices hAux :
      ∀ (ws1 ws2 : Workspace),
        AllInterfacesPreserved sv ws1 ws2 →
        checkWorkspaceIncrementalAux sv (buildWorkspaceEnv sv newWs) true ws1 ws2
          (checkWorkspaceCold (buildWorkspaceEnv sv oldWs) ws1) =
        checkWorkspaceCold (buildWorkspaceEnv sv newWs) ws2 by
    exact hAux oldWs newWs hPres
  intro ws1 ws2 hP
  induction ws1 generalizing ws2 with
  | nil =>
    cases ws2 with
    | nil => rfl
    | cons _ _ => exact False.elim hP
  | cons m1 r1 ih =>
    cases ws2 with
    | nil => exact False.elim hP
    | cons m2 r2 =>
      rcases hP with ⟨hId, hIface, hRest⟩
      simp only [checkWorkspaceCold, checkWorkspaceIncrementalAux]
      have hIdBeq : (m1.modId == m2.modId) = true := beq_iff_eq.mpr hId
      have hIfBeq : (extractZediInterface sv m1 == extractZediInterface sv m2) = true :=
        beq_iff_eq.mpr hIface
      simp only [hIdBeq, hIfBeq, Bool.and_self, Bool.true_and]
      congr 1
      · cases hEq : (m1 == m2) with
        | false => simp
        | true =>
          have hm : m1 = m2 := beq_iff_eq.mp hEq
          simp [hm, hEnv]
      · exact ih r2 hRest

/-! ### Unconditional Topological-DAG Early-Cutoff Soundness (Cutoff + Dirty-Cone Fallback) -/

/-- Topological cold check: each module in a topologically ordered workspace is checked
    against the `.zedi` interfaces of strictly earlier (upstream) modules in `prefixEnv`. -/
def checkWorkspaceColdTopo
    (sv : Nat) (prefixEnv : List (ModId × ZediInterface)) : Workspace → List (ModId × Bool)
  | [] => []
  | m :: ms =>
    let ok := checkModule prefixEnv m
    let nextEnv := updateIface prefixEnv m.modId (extractZediInterface sv m)
    (m.modId, ok) :: checkWorkspaceColdTopo sv nextEnv ms

/-- Topological incremental check with `.zedi` early cutoff AND automatic dirty-cone
    invalidation fallback when any upstream `.zedi` interface changes. -/
def checkWorkspaceIncrementalTopoAux
    (sv : Nat)
    (newPrefixEnv : List (ModId × ZediInterface))
    (cutoffActive : Bool) :
    Workspace → Workspace → List (ModId × Bool) → List (ModId × Bool)
  | [], [], _ => []
  | mOld :: oldRest, mNew :: newRest, (_, oldOk) :: resRest =>
    let ok :=
      if cutoffActive && (mOld == mNew) then
        oldOk
      else
        checkModule newPrefixEnv mNew
    let ifaceUnchanged :=
      (mOld.modId == mNew.modId) &&
      (extractZediInterface sv mOld == extractZediInterface sv mNew)
    let nextCutoff := cutoffActive && ifaceUnchanged
    let nextEnv := updateIface newPrefixEnv mNew.modId (extractZediInterface sv mNew)
    (mNew.modId, ok) ::
      checkWorkspaceIncrementalTopoAux sv nextEnv nextCutoff oldRest newRest resRest
  | _, newRest, _ => checkWorkspaceColdTopo sv newPrefixEnv newRest

/-- Top-level topological incremental early-cutoff checker. -/
def checkWorkspaceIncrementalTopo
    (sv : Nat) (oldWs newWs : Workspace) (oldResults : List (ModId × Bool)) :
    List (ModId × Bool) :=
  checkWorkspaceIncrementalTopoAux sv [] true oldWs newWs oldResults

theorem checkWorkspaceIncrementalTopoAux_sound
    (sv : Nat) :
    ∀ (oldWs newWs : Workspace)
      (oldPrefixEnv newPrefixEnv : List (ModId × ZediInterface))
      (cutoffActive : Bool),
      (cutoffActive = true → oldPrefixEnv = newPrefixEnv) →
      checkWorkspaceIncrementalTopoAux sv newPrefixEnv cutoffActive oldWs newWs
        (checkWorkspaceColdTopo sv oldPrefixEnv oldWs) =
      checkWorkspaceColdTopo sv newPrefixEnv newWs
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => rfl
  | mOld :: oldRest, mNew :: newRest, oldEnv, newEnv, cutoffActive, hInv => by
    simp only [checkWorkspaceColdTopo, checkWorkspaceIncrementalTopoAux]
    congr 1
    · cases hCut : cutoffActive with
      | false => simp
      | true =>
        cases hEq : (mOld == mNew) with
        | false => simp
        | true =>
          have hm : mOld = mNew := beq_iff_eq.mp hEq
          have henv : oldEnv = newEnv := hInv hCut
          simp [hm, henv]
    · apply checkWorkspaceIncrementalTopoAux_sound sv oldRest newRest
      intro hNext
      cases hCut : cutoffActive with
      | false => simp [hCut] at hNext
      | true =>
        simp only [hCut, Bool.true_and, Bool.and_eq_true, beq_iff_eq] at hNext
        rcases hNext with ⟨hId, hIface⟩
        have henv : oldEnv = newEnv := hInv hCut
        simp only [updateIface, henv, hId, hIface]

/-- **Unconditional Topological DAG Soundness**: For ANY two workspaces `oldWs` and `newWs`
    (whether edits are body-only, signature-breaking, ABI-breaking, or even length-changing),
    `checkWorkspaceIncrementalTopo` produces the EXACT SAME result as a full cold re-check!
    When upstream `.zedi` interfaces stay identical, unedited downstream modules are skipped
    in O(1); when any upstream `.zedi` changes, downstream modules are automatically re-checked. -/
theorem incremental_topo_early_cutoff_always_sound
    (sv : Nat) (oldWs newWs : Workspace) :
    checkWorkspaceIncrementalTopo sv oldWs newWs
      (checkWorkspaceColdTopo sv [] oldWs) =
    checkWorkspaceColdTopo sv [] newWs :=
  checkWorkspaceIncrementalTopoAux_sound sv oldWs newWs [] [] true (fun _ => rfl)

/-! ## Part 7: Content-Addressed `.zedi` Digest Bridge (Zero-Axiom Injectivity) -/

/-- Explicit collision-resistance / injectivity hypothesis for a `.zedi` digest function.
    Stated explicitly as a theorem hypothesis to maintain zero-trust hygiene. -/
def DigestInjective (hashIface : ZediInterface → Digest) : Prop :=
  ∀ i1 i2, hashIface i1 = hashIface i2 → i1 = i2

/-- If a `.zedi` digest function is injective on interfaces, matching digests imply
    downstream module check preservation. -/
theorem digest_cutoff_sound
    (sv : Nat) (hashIface : ZediInterface → Digest)
    (hInj : DigestInjective hashIface)
    (baseEnv : List (ModId × ZediInterface))
    (u1 u2 d : ModuleSource)
    (hSameId : u1.modId = u2.modId)
    (hDigestEq : hashIface (extractZediInterface sv u1) = hashIface (extractZediInterface sv u2)) :
    checkModule (updateIface baseEnv u2.modId (extractZediInterface sv u2)) d =
    checkModule (updateIface baseEnv u1.modId (extractZediInterface sv u1)) d := by
  have hIfaceEq : extractZediInterface sv u1 = extractZediInterface sv u2 :=
    hInj _ _ hDigestEq
  rw [hSameId, hIfaceEq]

/-! ## Part 8: Concrete 3-Module Workspace & Executable Witnesses (`rfl` / `decide`) -/

def abiV1 : AbiTag := { abiVersion := 1, targetTripleId := 100, callingConv := 1 }
def abiV2 : AbiTag := { abiVersion := 2, targetTripleId := 100, callingConv := 1 }

/-- Module 1 (`ModCore`, v1): exports `add1` (sym 10 : Int -> Int) and
    inline constant `magic` (sym 11 : Int = 42), plus private helper `priv1` (sym 99). -/
def modCoreV1 : ModuleSource :=
  { modId := 1
    abi := abiV1
    deps := []
    decls :=
      [ { sym := 99
          isPublic := false
          params := [.tyInt]
          retTy := .tyInt
          effects := []
          caps := []
          inlineConst := none
          body := .eLocal 0 }
      , { sym := 10
          isPublic := true
          params := [.tyInt]
          retTy := .tyInt
          effects := []
          caps := []
          inlineConst := none
          body := .eLocalCall 99 (.cons (.eLocal 0) .nil) }
      , { sym := 11
          isPublic := true
          params := []
          retTy := .tyInt
          effects := []
          caps := []
          inlineConst := some (.cInt 42)
          body := .eLitInt 42 } ] }

/-- Module 1 (`ModCore`, v2 — body-only + private-helper churn edit):
    - `priv1` deleted and replaced by two new private helpers `privA` (sym 98) and `privB` (sym 97)
    - `add1` body rewritten to use `eLet` and `eIf`
    - Public signatures (`sym 10`, `sym 11`) completely unchanged! -/
def modCoreV2BodyEdit : ModuleSource :=
  { modId := 1
    abi := abiV1
    deps := []
    decls :=
      [ { sym := 98
          isPublic := false
          params := [.tyInt]
          retTy := .tyBool
          effects := [7]
          caps := [3]
          inlineConst := none
          body := .ePerform 7 (.eUseCap 3 (.eLitBool true)) }
      , { sym := 10
          isPublic := true
          params := [.tyInt]
          retTy := .tyInt
          effects := []
          caps := []
          inlineConst := none
          body := .eLet (.eLitInt 1) (.eIf (.eLitBool true) (.eLocal 1) (.eLocal 0)) }
      , { sym := 97
          isPublic := false
          params := []
          retTy := .tyStr
          effects := []
          caps := []
          inlineConst := none
          body := .eLitStr 555 }
      , { sym := 11
          isPublic := true
          params := []
          retTy := .tyInt
          effects := []
          caps := []
          inlineConst := some (.cInt 42)
          body := .eLet (.eLitBool false) (.eLitInt 42) } ] }

/-- Module 1 (`ModCore`, v2 reordered): public declarations `11` and `10` swapped. -/
def modCoreV2Reordered : ModuleSource :=
  { modId := 1
    abi := abiV1
    deps := []
    decls :=
      [ { sym := 11
          isPublic := true
          params := []
          retTy := .tyInt
          effects := []
          caps := []
          inlineConst := some (.cInt 42)
          body := .eLitInt 42 }
      , { sym := 10
          isPublic := true
          params := [.tyInt]
          retTy := .tyInt
          effects := []
          caps := []
          inlineConst := none
          body := .eLocal 0 } ] }

/-- Module 2 (`ModMid`): depends on `ModCore` (1), calls `ModCore.add1` (10)
    and references `ModCore.magic` (11 = 42), exports `add2` (20 : Int -> Int). -/
def modMid : ModuleSource :=
  { modId := 2
    abi := abiV1
    deps := [1]
    decls :=
      [ { sym := 20
          isPublic := true
          params := [.tyInt]
          retTy := .tyInt
          effects := []
          caps := []
          inlineConst := none
          body :=
            .eLet (.eExtConst 1 11 (some (.cInt 42)))
              (.eExtCall 1 10 (.cons (.eLocal 1) .nil)) } ] }

/-- Module 3 (`ModApp`): transitively depends on `ModCore` (1) and `ModMid` (2). -/
def modApp : ModuleSource :=
  { modId := 3
    abi := abiV1
    deps := [1, 2]
    decls :=
      [ { sym := 30
          isPublic := true
          params := [.tyInt]
          retTy := .tyInt
          effects := []
          caps := []
          inlineConst := none
          body :=
            .eExtCall 2 20 (.cons (.eExtCall 1 10 (.cons (.eLocal 0) .nil)) .nil) } ] }

def wsV1 : Workspace := [modCoreV1, modMid, modApp]
def wsV2BodyEdit : Workspace := [modCoreV2BodyEdit, modMid, modApp]
def wsV2Reordered : Workspace := [modCoreV2Reordered, modMid, modApp]

/-- Witness 1: Cold check of `wsV1` passes for all 3 modules. -/
theorem witness_wsV1_cold_ok :
    checkWorkspaceCold (buildWorkspaceEnv 1 wsV1) wsV1 = [(1, true), (2, true), (3, true)] := rfl

/-- Witness 2: Body-only + private-churn edit preserves `.zedi` interface identically. -/
theorem witness_body_edit_same_zedi :
    extractZediInterface 1 modCoreV1 = extractZediInterface 1 modCoreV2BodyEdit := rfl

/-- Witness 3: Reordering public declarations preserves canonical sorted `.zedi` interface. -/
theorem witness_reorder_same_zedi :
    extractZediInterface 1 modCoreV1 = extractZediInterface 1 modCoreV2Reordered := rfl

/-- Witness 4: Incremental early-cutoff check on `wsV2BodyEdit` matches cold re-check
    and validates all 3 modules. -/
theorem witness_incremental_body_edit_ok :
    checkWorkspaceIncremental 1 wsV1 wsV2BodyEdit
      (checkWorkspaceCold (buildWorkspaceEnv 1 wsV1) wsV1) =
    [(1, true), (2, true), (3, true)] := rfl

/-- Witness 5: Incremental early-cutoff check on `wsV2Reordered` matches cold re-check. -/
theorem witness_incremental_reorder_ok :
    checkWorkspaceIncremental 1 wsV1 wsV2Reordered
      (checkWorkspaceCold (buildWorkspaceEnv 1 wsV1) wsV1) =
    checkWorkspaceCold (buildWorkspaceEnv 1 wsV2Reordered) wsV2Reordered := rfl

/-- Witness 6: Topological incremental check on body-only edit skips `modMid` and `modApp`
    and matches topological cold check identically. -/
theorem witness_topo_body_edit_cutoff_hit :
    checkWorkspaceIncrementalTopo 1 wsV1 wsV2BodyEdit
      (checkWorkspaceColdTopo 1 [] wsV1) =
    [(1, true), (2, true), (3, true)] := rfl

/-! ## Part 9: Negative Counterexample Theorems (Necessity of Every Cutoff Invariant) -/

/-- Counterexample 1: Changing an exported function's return type (`tyInt` -> `tyBool`)
    changes the `.zedi` interface and invalidates downstream `modMid`. -/
def modCoreBadRetTy : ModuleSource :=
  { modId := 1
    abi := abiV1
    deps := []
    decls :=
      [ { sym := 10
          isPublic := true
          params := [.tyInt]
          retTy := .tyBool
          effects := []
          caps := []
          inlineConst := none
          body := .eLitBool true }
      , { sym := 11
          isPublic := true
          params := []
          retTy := .tyInt
          effects := []
          caps := []
          inlineConst := some (.cInt 42)
          body := .eLitInt 42 } ] }

theorem counterexample_public_return_type_change_breaks_downstream :
    extractZediInterface 1 modCoreV1 ≠ extractZediInterface 1 modCoreBadRetTy ∧
    checkModule (buildWorkspaceEnv 1 [modCoreV1]) modMid = true ∧
    checkModule (buildWorkspaceEnv 1 [modCoreBadRetTy]) modMid = false := by
  decide

/-- Counterexample 2: Changing an exported function's parameter type (`tyInt` -> `tyStr`)
    changes the `.zedi` interface and invalidates downstream `modMid`. -/
def modCoreBadParamTy : ModuleSource :=
  { modId := 1
    abi := abiV1
    deps := []
    decls :=
      [ { sym := 10
          isPublic := true
          params := [.tyStr]
          retTy := .tyInt
          effects := []
          caps := []
          inlineConst := none
          body := .eLitInt 0 }
      , { sym := 11
          isPublic := true
          params := []
          retTy := .tyInt
          effects := []
          caps := []
          inlineConst := some (.cInt 42)
          body := .eLitInt 42 } ] }

theorem counterexample_public_param_type_change_breaks_downstream :
    extractZediInterface 1 modCoreV1 ≠ extractZediInterface 1 modCoreBadParamTy ∧
    checkModule (buildWorkspaceEnv 1 [modCoreV1]) modMid = true ∧
    checkModule (buildWorkspaceEnv 1 [modCoreBadParamTy]) modMid = false := by
  decide

/-- Counterexample 3: Adding an effect (`effects := [7]`) to an exported function
    changes the `.zedi` interface and breaks pure downstream caller `modMid`. -/
def modCoreAddedEffect : ModuleSource :=
  { modId := 1
    abi := abiV1
    deps := []
    decls :=
      [ { sym := 10
          isPublic := true
          params := [.tyInt]
          retTy := .tyInt
          effects := [7]
          caps := []
          inlineConst := none
          body := .ePerform 7 (.eLocal 0) }
      , { sym := 11
          isPublic := true
          params := []
          retTy := .tyInt
          effects := []
          caps := []
          inlineConst := some (.cInt 42)
          body := .eLitInt 42 } ] }

theorem counterexample_public_effect_added_breaks_downstream :
    extractZediInterface 1 modCoreV1 ≠ extractZediInterface 1 modCoreAddedEffect ∧
    checkModule (buildWorkspaceEnv 1 [modCoreV1]) modMid = true ∧
    checkModule (buildWorkspaceEnv 1 [modCoreAddedEffect]) modMid = false := by
  decide

/-- Counterexample 4: Adding a capability port requirement (`caps := [3]`) to an
    exported function changes `.zedi` and breaks sandboxed downstream caller `modMid`. -/
def modCoreAddedCap : ModuleSource :=
  { modId := 1
    abi := abiV1
    deps := []
    decls :=
      [ { sym := 10
          isPublic := true
          params := [.tyInt]
          retTy := .tyInt
          effects := []
          caps := [3]
          inlineConst := none
          body := .eUseCap 3 (.eLocal 0) }
      , { sym := 11
          isPublic := true
          params := []
          retTy := .tyInt
          effects := []
          caps := []
          inlineConst := some (.cInt 42)
          body := .eLitInt 42 } ] }

theorem counterexample_public_cap_added_breaks_downstream :
    extractZediInterface 1 modCoreV1 ≠ extractZediInterface 1 modCoreAddedCap ∧
    checkModule (buildWorkspaceEnv 1 [modCoreV1]) modMid = true ∧
    checkModule (buildWorkspaceEnv 1 [modCoreAddedCap]) modMid = false := by
  decide

/-- Counterexample 5: Changing the upstream `AbiTag` (`abiV1` -> `abiV2`) while
    keeping all exported symbol types identical invalidates downstream `modMid`. -/
def modCoreAbiBump : ModuleSource :=
  { modCoreV1 with abi := abiV2 }

theorem counterexample_abi_tag_change_breaks_downstream :
    extractZediInterface 1 modCoreV1 ≠ extractZediInterface 1 modCoreAbiBump ∧
    checkModule (buildWorkspaceEnv 1 [modCoreV1]) modMid = true ∧
    checkModule (buildWorkspaceEnv 1 [modCoreAbiBump]) modMid = false := by
  decide

/-- Counterexample 6: Downgrading an exported symbol from `isPublic = true` to
    `isPublic = false` removes it from `.zedi` and breaks downstream `modMid`. -/
def modCoreHideSym10 : ModuleSource :=
  { modId := 1
    abi := abiV1
    deps := []
    decls :=
      [ { sym := 10
          isPublic := false
          params := [.tyInt]
          retTy := .tyInt
          effects := []
          caps := []
          inlineConst := none
          body := .eLocal 0 }
      , { sym := 11
          isPublic := true
          params := []
          retTy := .tyInt
          effects := []
          caps := []
          inlineConst := some (.cInt 42)
          body := .eLitInt 42 } ] }

theorem counterexample_visibility_downgrade_breaks_downstream :
    extractZediInterface 1 modCoreV1 ≠ extractZediInterface 1 modCoreHideSym10 ∧
    checkModule (buildWorkspaceEnv 1 [modCoreV1]) modMid = true ∧
    checkModule (buildWorkspaceEnv 1 [modCoreHideSym10]) modMid = false := by
  decide

/-- Counterexample 7: Changing an ABI-visible inline constant (`42` -> `99`) changes
    `.zedi` and invalidates downstream `modMid` which folds `ModCore.magic = 42`. -/
def modCoreConstChanged : ModuleSource :=
  { modId := 1
    abi := abiV1
    deps := []
    decls :=
      [ { sym := 10
          isPublic := true
          params := [.tyInt]
          retTy := .tyInt
          effects := []
          caps := []
          inlineConst := none
          body := .eLocal 0 }
      , { sym := 11
          isPublic := true
          params := []
          retTy := .tyInt
          effects := []
          caps := []
          inlineConst := some (.cInt 99)
          body := .eLitInt 99 } ] }

theorem counterexample_inline_const_change_breaks_downstream :
    extractZediInterface 1 modCoreV1 ≠ extractZediInterface 1 modCoreConstChanged ∧
    checkModule (buildWorkspaceEnv 1 [modCoreV1]) modMid = true ∧
    checkModule (buildWorkspaceEnv 1 [modCoreConstChanged]) modMid = false := by
  decide

/-- Counterexample 8: A body-only edit can introduce a type error inside the EDITED
    module itself even though its `.zedi` interface is unchanged! Thus early cutoff
    may skip *downstream* dependents, but MUST still re-check the edited module itself. -/
def modCoreBrokenBody : ModuleSource :=
  { modId := 1
    abi := abiV1
    deps := []
    decls :=
      [ { sym := 10
          isPublic := true
          params := [.tyInt]
          retTy := .tyInt
          effects := []
          caps := []
          inlineConst := none
          body := .eLitBool true } -- body returns Bool, declared retTy is Int!
      , { sym := 11
          isPublic := true
          params := []
          retTy := .tyInt
          effects := []
          caps := []
          inlineConst := some (.cInt 42)
          body := .eLitInt 42 } ] }

theorem counterexample_edited_module_must_still_be_rechecked :
    extractZediInterface 1 modCoreV1 = extractZediInterface 1 modCoreBrokenBody ∧
    checkModule (buildWorkspaceEnv 1 [modCoreBrokenBody]) modCoreBrokenBody = false ∧
    checkWorkspaceIncremental 1 wsV1 [modCoreBrokenBody, modMid, modApp]
      (checkWorkspaceCold (buildWorkspaceEnv 1 wsV1) wsV1) =
      [(1, false), (2, true), (3, true)] := by
  decide

/-- Counterexample 9: A non-injective (colliding) hash function falsely reports
    equal digests on a signature-breaking edit, proving why collision-free hashing
    (`DigestInjective`) is strictly required for digest-based early cutoff. -/
def badConstantHash (_ : ZediInterface) : Digest := 0

theorem counterexample_colliding_hash_unsound :
    badConstantHash (extractZediInterface 1 modCoreV1) =
      badConstantHash (extractZediInterface 1 modCoreBadRetTy) ∧
    checkModule (buildWorkspaceEnv 1 [modCoreV1]) modMid = true ∧
    checkModule (buildWorkspaceEnv 1 [modCoreBadRetTy]) modMid = false := by
  decide

/-- Witness 7: On a signature-breaking edit (`modCoreBadRetTy`), the topological
    incremental checker disables early cutoff and invalidates both downstream `modMid` and transitive `modApp`,
    matching cold check identically. -/
theorem witness_topo_breaking_edit_invalidates_downstream :
    checkWorkspaceIncrementalTopo 1 wsV1 [modCoreBadRetTy, modMid, modApp]
      (checkWorkspaceColdTopo 1 [] wsV1) =
    [(1, true), (2, false), (3, false)] := rfl

end ZedVerify.W92.ZediPublicSigEarlyCutoffSound
