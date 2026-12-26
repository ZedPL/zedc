/-
  Wave 70 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/CodexF1ModuleScopeBoundaryPreservationSound.lean

  Codex F1 Module-Scope Boundary Preservation Soundness:
  Formalizes module-scoped declaration isolation, selective public imports,
  and qualified alias rewriting into canonical `ScopedKey`-indexed Core IR,
  proving:
    1. Module-scoped declaration isolation (`ScopedKey` injectivity across
       distinct modules, even for identical symbol names).
    2. Strict visibility boundary preservation across unqualified lookups,
       selective public imports (`import m.{s}`), and alias-qualified
       references (`a.s`): no cross-module reference can ever resolve a
       private (`priv`) declaration.
    3. Qualified alias rewriting soundness: lowering `SurfaceExpr` to
       `CoreExpr` preserves exact multi-step evaluation semantics, and
       fresh alias alpha-renaming preserves the lowered `CoreExpr`.
    4. Alpha-equivalence of private helpers: renaming any local `priv` helper
       `old ↦ new` (fresh in `m0`) preserves all public exports, all
       sibling-module resolution and evaluation, and exact evaluation inside
       `m0` under `renameUnqualExpr old new`.
    5. Same-named private helper non-interference: replacing the body of a
       private helper `h` in module `mB` cannot interfere with resolution or
       evaluation of a same-named private helper `h` in any closed module
       `mA ≠ mB`.
    6. Five constructive negative-control counterexamples proving each
       precondition is necessary.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexF1ModuleScopeBoundaryPreservationSound.lean
-/

namespace ZedVerify.CodexF1ModuleScopeBoundaryPreservationSound

/-! ## Section 1: Core Identifiers, Visibility, Surface & Canonical Core IR -/

abbrev ModId := String
abbrev SymId := String
abbrev AliasId := String

structure ScopedKey where
  modId : ModId
  sym   : SymId
  deriving DecidableEq, Repr

inductive Visibility where | pub | priv deriving DecidableEq, Repr

inductive SurfaceExpr where
  | lit    : Int → SurfaceExpr
  | unqual : SymId → SurfaceExpr
  | qual   : AliasId → SymId → SurfaceExpr
  | add    : SurfaceExpr → SurfaceExpr → SurfaceExpr
  | neg    : SurfaceExpr → SurfaceExpr
  deriving DecidableEq, Repr

inductive CoreExpr where
  | lit : Int → CoreExpr
  | ref : ScopedKey → CoreExpr
  | add : CoreExpr → CoreExpr → CoreExpr
  | neg : CoreExpr → CoreExpr
  deriving DecidableEq, Repr

structure Decl where
  name : SymId
  vis  : Visibility
  body : SurfaceExpr
  deriving DecidableEq, Repr

inductive ImportDecl where
  | selective : ModId → SymId → ImportDecl
  | alias     : ModId → AliasId → ImportDecl
  deriving DecidableEq, Repr

structure ModuleUnit where
  id      : ModId
  decls   : List Decl
  imports : List ImportDecl
  deriving DecidableEq, Repr

abbrev Program := List ModuleUnit

/-! ## Section 2: Scoped Resolution, Qualified Alias Rewriting & Operational Semantics -/

def findModule : Program → ModId → Option ModuleUnit
  | [], _ => none
  | m :: ms, target => if m.id == target then some m else findModule ms target

def findDecl : List Decl → SymId → Option Decl
  | [], _ => none
  | d :: ds, target => if d.name == target then some d else findDecl ds target

def lookupLocal (p : Program) (m : ModId) (s : SymId) : Option Decl :=
  match findModule p m with
  | none => none
  | some mu => findDecl mu.decls s

def lookupPub (p : Program) (m : ModId) (s : SymId) : Option Decl :=
  match lookupLocal p m s with
  | some d => if d.vis == .pub then some d else none
  | none => none

def resolveSelective (p : Program) : List ImportDecl → SymId → Option ScopedKey
  | [], _ => none
  | .selective tgt sym :: rest, s =>
      if sym == s then
        match lookupPub p tgt s with
        | some _ => some ⟨tgt, s⟩
        | none => resolveSelective p rest s
      else resolveSelective p rest s
  | .alias _ _ :: rest, s => resolveSelective p rest s

def resolveAlias : List ImportDecl → AliasId → Option ModId
  | [], _ => none
  | .alias tgt a :: rest, query => if a == query then some tgt else resolveAlias rest query
  | .selective _ _ :: rest, query => resolveAlias rest query

def rewriteExpr (p : Program) (cur : ModuleUnit) : SurfaceExpr → Option CoreExpr
  | .lit n => some (.lit n)
  | .unqual s =>
      match findDecl cur.decls s with
      | some _ => some (.ref ⟨cur.id, s⟩)
      | none =>
          match resolveSelective p cur.imports s with
          | some k => some (.ref k)
          | none => none
  | .qual a s =>
      match resolveAlias cur.imports a with
      | none => none
      | some tgt =>
          match lookupPub p tgt s with
          | some _ => some (.ref ⟨tgt, s⟩)
          | none => none
  | .add e1 e2 =>
      match rewriteExpr p cur e1, rewriteExpr p cur e2 with
      | some c1, some c2 => some (.add c1 c2)
      | _, _ => none
  | .neg e =>
      match rewriteExpr p cur e with
      | some c => some (.neg c)
      | none => none

def evalCore (p : Program) : Nat → CoreExpr → Option Int
  | 0, _ => none
  | _ + 1, .lit n => some n
  | fuel + 1, .ref k =>
      match findModule p k.modId with
      | none => none
      | some mu =>
          match findDecl mu.decls k.sym with
          | none => none
          | some d =>
              match rewriteExpr p mu d.body with
              | none => none
              | some c => evalCore p fuel c
  | fuel + 1, .add e1 e2 =>
      match evalCore p fuel e1, evalCore p fuel e2 with
      | some v1, some v2 => some (v1 + v2)
      | _, _ => none
  | fuel + 1, .neg e =>
      match evalCore p fuel e with
      | some v => some (-v)
      | none => none

def evalSurface (p : Program) (cur : ModuleUnit) : Nat → SurfaceExpr → Option Int
  | 0, _ => none
  | _ + 1, .lit n => some n
  | fuel + 1, .unqual s =>
      match findDecl cur.decls s with
      | some _ => evalCore p (fuel + 1) (.ref ⟨cur.id, s⟩)
      | none =>
          match resolveSelective p cur.imports s with
          | some k => evalCore p (fuel + 1) (.ref k)
          | none => none
  | fuel + 1, .qual a s =>
      match resolveAlias cur.imports a with
      | none => none
      | some tgt =>
          match lookupPub p tgt s with
          | some _ => evalCore p (fuel + 1) (.ref ⟨tgt, s⟩)
          | none => none
  | fuel + 1, .add e1 e2 =>
      match evalSurface p cur fuel e1, evalSurface p cur fuel e2 with
      | some v1, some v2 => some (v1 + v2)
      | _, _ => none
  | fuel + 1, .neg e =>
      match evalSurface p cur fuel e with
      | some v => some (-v)
      | none => none

/-! ## Section 3: Isolation, Visibility Boundaries & Alias Rewriting Soundness -/

theorem scoped_key_injective {m1 m2 : ModId} {s : SymId} (hne : m1 ≠ m2) :
    (⟨m1, s⟩ : ScopedKey) ≠ ⟨m2, s⟩ :=
  fun h => hne (congrArg ScopedKey.modId h)

theorem lookupPub_vis_eq_pub {p : Program} {m : ModId} {s : SymId} {d : Decl}
    (h : lookupPub p m s = some d) : d.vis = .pub := by
  unfold lookupPub at h
  cases hloc : lookupLocal p m s with
  | none => simp [hloc] at h
  | some d0 =>
      simp only [hloc] at h
      split at h
      · rename_i hvis; cases h; exact beq_iff_eq.mp hvis
      · cases h

theorem resolveSelective_requires_pub (p : Program) (imps : List ImportDecl) (s : SymId)
    {k : ScopedKey} (h : resolveSelective p imps s = some k) :
    ∃ d, lookupPub p k.modId k.sym = some d ∧ d.vis = .pub := by
  induction imps with
  | nil => simp [resolveSelective] at h
  | cons imp rest ih =>
      cases imp with
      | alias _ _ => exact ih h
      | selective tgt sym =>
          simp only [resolveSelective] at h
          by_cases hsym : (sym == s) = true
          · simp only [hsym, ↓reduceIte] at h
            cases hpub : lookupPub p tgt s with
            | none => simp only [hpub] at h; exact ih h
            | some d => simp only [hpub] at h; cases h; exact ⟨d, hpub, lookupPub_vis_eq_pub hpub⟩
          · simp only [hsym, Bool.false_eq_true, ↓reduceIte] at h; exact ih h

def CoreRespectsBoundary (p : Program) (curId : ModId) : CoreExpr → Prop
  | .lit _ => True
  | .ref k => k.modId = curId ∨ ∃ d, lookupPub p k.modId k.sym = some d ∧ d.vis = .pub
  | .add c1 c2 => CoreRespectsBoundary p curId c1 ∧ CoreRespectsBoundary p curId c2
  | .neg c => CoreRespectsBoundary p curId c

theorem rewrite_qual_requires_alias_and_pub {p : Program} {cur : ModuleUnit}
    {a : AliasId} {s : SymId} {k : ScopedKey}
    (h : rewriteExpr p cur (.qual a s) = some (.ref k)) :
    resolveAlias cur.imports a = some k.modId ∧
      ∃ d, lookupPub p k.modId k.sym = some d ∧ d.vis = .pub := by
  simp only [rewriteExpr] at h
  cases hal : resolveAlias cur.imports a with
  | none => simp [hal] at h
  | some tgt =>
      simp only [hal] at h
      cases hpub : lookupPub p tgt s with
      | none => simp [hpub] at h
      | some d => simp only [hpub] at h; cases h; exact ⟨rfl, d, hpub, lookupPub_vis_eq_pub hpub⟩

theorem rewriteExpr_preserves_boundary (p : Program) (cur : ModuleUnit)
    (e : SurfaceExpr) {c : CoreExpr} (h : rewriteExpr p cur e = some c) :
    CoreRespectsBoundary p cur.id c := by
  induction e generalizing c with
  | lit _ => simp [rewriteExpr] at h; cases h; trivial
  | unqual s =>
      simp only [rewriteExpr] at h
      cases hloc : findDecl cur.decls s with
      | some _ => simp only [hloc] at h; cases h; exact Or.inl rfl
      | none =>
          simp only [hloc] at h
          cases hsel : resolveSelective p cur.imports s with
          | none => simp [hsel] at h
          | some k =>
              simp only [hsel] at h; cases h
              exact Or.inr (resolveSelective_requires_pub p cur.imports s hsel)
  | qual a s =>
      simp only [rewriteExpr] at h
      cases hal : resolveAlias cur.imports a with
      | none => simp [hal] at h
      | some tgt =>
          simp only [hal] at h
          cases hpub : lookupPub p tgt s with
          | none => simp [hpub] at h
          | some d =>
              simp only [hpub] at h; cases h
              exact Or.inr ⟨d, hpub, lookupPub_vis_eq_pub hpub⟩
  | add e1 e2 ih1 ih2 =>
      simp only [rewriteExpr] at h
      cases h1 : rewriteExpr p cur e1 with
      | none => simp [h1] at h
      | some c1 =>
          cases h2 : rewriteExpr p cur e2 with
          | none => simp [h1, h2] at h
          | some c2 => simp only [h1, h2] at h; cases h; exact ⟨ih1 h1, ih2 h2⟩
  | neg e1 ih1 =>
      simp only [rewriteExpr] at h
      cases h1 : rewriteExpr p cur e1 with
      | none => simp [h1] at h
      | some c1 => simp only [h1] at h; cases h; simp only [CoreRespectsBoundary]; exact ih1 h1

theorem evalSurface_eq_rewrite_evalCore (p : Program) (cur : ModuleUnit)
    (fuel : Nat) (e : SurfaceExpr) :
    evalSurface p cur fuel e =
      match rewriteExpr p cur e with
      | none => none
      | some c => evalCore p fuel c := by
  induction fuel generalizing e with
  | zero => cases rewriteExpr p cur e <;> simp [evalSurface, evalCore]
  | succ n ih =>
      cases e with
      | lit _ => simp [evalSurface, rewriteExpr, evalCore]
      | unqual s =>
          simp only [evalSurface, rewriteExpr]
          cases findDecl cur.decls s with
          | some _ => simp
          | none => cases resolveSelective p cur.imports s <;> simp
      | qual a s =>
          simp only [evalSurface, rewriteExpr]
          cases resolveAlias cur.imports a with
          | none => simp
          | some tgt => cases hpub : lookupPub p tgt s <;> simp [hpub]
      | add e1 e2 =>
          simp only [evalSurface, rewriteExpr]; rw [ih e1, ih e2]
          cases rewriteExpr p cur e1 with
          | none => simp
          | some c1 =>
              cases rewriteExpr p cur e2 with
              | none => simp only []; cases evalCore p n c1 <;> rfl
              | some c2 => simp [evalCore]
      | neg e1 =>
          simp only [evalSurface, rewriteExpr]; rw [ih e1]
          cases rewriteExpr p cur e1 <;> simp [evalCore]

def NoQualAlias (a : AliasId) : SurfaceExpr → Prop
  | .lit _ | .unqual _ => True
  | .qual al _ => al ≠ a
  | .add e1 e2 => NoQualAlias a e1 ∧ NoQualAlias a e2
  | .neg e => NoQualAlias a e

def renameAliasImport (oldA newA : AliasId) : ImportDecl → ImportDecl
  | .alias tgt a => .alias tgt (if a == oldA then newA else a)
  | .selective tgt s => .selective tgt s

def renameAliasExpr (oldA newA : AliasId) : SurfaceExpr → SurfaceExpr
  | .lit n => .lit n
  | .unqual s => .unqual s
  | .qual a s => .qual (if a == oldA then newA else a) s
  | .add e1 e2 => .add (renameAliasExpr oldA newA e1) (renameAliasExpr oldA newA e2)
  | .neg e => .neg (renameAliasExpr oldA newA e)

theorem resolveAlias_rename (imps : List ImportDecl) (oldA newA a : AliasId)
    (hfresh : resolveAlias imps newA = none) (hne : a ≠ newA) :
    resolveAlias (imps.map (renameAliasImport oldA newA)) (if a == oldA then newA else a) =
      resolveAlias imps a := by
  induction imps with
  | nil => simp [resolveAlias]
  | cons imp rest ih =>
      cases imp with
      | selective _ _ =>
          simp only [List.map_cons, renameAliasImport, resolveAlias] at hfresh ⊢
          exact ih hfresh
      | alias tgt al =>
          simp only [List.map_cons, renameAliasImport, resolveAlias] at hfresh ⊢
          by_cases hnew : (al == newA) = true
          · simp [hnew] at hfresh
          · simp only [hnew, Bool.false_eq_true, ↓reduceIte] at hfresh
            by_cases hal_old : (al == oldA) = true <;> by_cases ha_old : (a == oldA) = true
            · simp [beq_iff_eq.mp hal_old, beq_iff_eq.mp ha_old]
            · have h1 : (newA == a) = false := beq_false_of_ne (Ne.symm hne)
              have h2 : (al == a) = false := by
                have h_eq : al = oldA := beq_iff_eq.mp hal_old; subst h_eq
                exact beq_false_of_ne (fun heq => ha_old (beq_iff_eq.mpr heq.symm))
              simp only [hal_old, ha_old, ↓reduceIte, Bool.false_eq_true, h1, h2]
              simpa [ha_old] using ih hfresh
            · have h1 : (al == newA) = false := by cases h : (al == newA) <;> simp_all
              have h2 : (al == a) = false := by
                have h_eq : a = oldA := beq_iff_eq.mp ha_old; subst h_eq
                cases h : (al == a) <;> simp_all
              simp only [hal_old, ha_old, ↓reduceIte, Bool.false_eq_true, h1, h2]
              simpa [ha_old] using ih hfresh
            · simp only [hal_old, ha_old, Bool.false_eq_true, ↓reduceIte]
              by_cases hmatch : (al == a) = true
              · simp [hmatch]
              · simp only [hmatch, Bool.false_eq_true, ↓reduceIte]
                simpa [ha_old] using ih hfresh

theorem resolveSelective_renameAlias (p : Program) (imps : List ImportDecl)
    (oldA newA : AliasId) (s : SymId) :
    resolveSelective p (imps.map (renameAliasImport oldA newA)) s =
      resolveSelective p imps s := by
  induction imps with
  | nil => rfl
  | cons imp rest ih =>
      cases imp with
      | alias _ _ => exact ih
      | selective tgt sym =>
          simp only [List.map_cons, renameAliasImport, resolveSelective]
          by_cases hsym : (sym == s) = true
          · simp only [hsym, ↓reduceIte]; cases lookupPub p tgt s <;> simp [ih]
          · simp only [hsym, Bool.false_eq_true, ↓reduceIte]; exact ih

theorem rewriteExpr_renameAlias (p : Program) (cur : ModuleUnit) (oldA newA : AliasId)
    (e : SurfaceExpr) (hfresh : resolveAlias cur.imports newA = none)
    (hno : NoQualAlias newA e) :
    rewriteExpr p { cur with imports := cur.imports.map (renameAliasImport oldA newA) }
      (renameAliasExpr oldA newA e) = rewriteExpr p cur e := by
  induction e with
  | lit _ => rfl
  | unqual _ => simp only [renameAliasExpr, rewriteExpr]; rw [resolveSelective_renameAlias]
  | qual a _ => simp only [renameAliasExpr, rewriteExpr]; rw [resolveAlias_rename _ _ _ a hfresh hno]
  | add _ _ ih1 ih2 => simp only [renameAliasExpr, rewriteExpr]; rw [ih1 hno.1, ih2 hno.2]
  | neg _ ih1 => simp only [renameAliasExpr, rewriteExpr]; rw [ih1 hno]

/-! ## Section 4: Private Helper Alpha-Equivalence & Same-Named Non-Interference -/

def NoUnqualSym (s : SymId) : SurfaceExpr → Prop
  | .lit _ | .qual _ _ => True
  | .unqual x => x ≠ s
  | .add e1 e2 => NoUnqualSym s e1 ∧ NoUnqualSym s e2
  | .neg e => NoUnqualSym s e

def renameUnqualExpr (old new : SymId) : SurfaceExpr → SurfaceExpr
  | .lit n => .lit n
  | .unqual s => .unqual (if s == old then new else s)
  | .qual a s => .qual a s
  | .add e1 e2 => .add (renameUnqualExpr old new e1) (renameUnqualExpr old new e2)
  | .neg e => .neg (renameUnqualExpr old new e)

def renameDecl (old new : SymId) (d : Decl) : Decl :=
  { name := if d.name == old then new else d.name
    vis  := d.vis
    body := renameUnqualExpr old new d.body }

def renamePrivMod (m0 : ModId) (old new : SymId) (m : ModuleUnit) : ModuleUnit :=
  if m.id == m0 then { m with decls := m.decls.map (renameDecl old new) } else m

def renamePrivProg (m0 : ModId) (old new : SymId) (p : Program) : Program :=
  p.map (renamePrivMod m0 old new)

def renameCoreKey (m0 : ModId) (old new : SymId) : CoreExpr → CoreExpr
  | .lit n => .lit n
  | .ref k => .ref (if k.modId == m0 && k.sym == old then ⟨m0, new⟩ else k)
  | .add c1 c2 => .add (renameCoreKey m0 old new c1) (renameCoreKey m0 old new c2)
  | .neg c => .neg (renameCoreKey m0 old new c)

structure ValidPrivRename (p : Program) (m0 : ModId) (old new : SymId) : Prop where
  old_ne_new : old ≠ new
  old_local  : ∀ mu ∈ p, mu.id = m0 → (findDecl mu.decls old).isSome = true
  old_priv   : ∀ mu ∈ p, mu.id = m0 → ∀ d ∈ mu.decls, d.name = old → d.vis = .priv
  new_fresh  : ∀ mu ∈ p, mu.id = m0 → findDecl mu.decls new = none
  new_unused : ∀ mu ∈ p, mu.id = m0 → ∀ d ∈ mu.decls, NoUnqualSym new d.body

theorem findModule_mem {p : Program} {m : ModId} {mu : ModuleUnit}
    (h : findModule p m = some mu) : mu ∈ p ∧ mu.id = m := by
  induction p with
  | nil => simp [findModule] at h
  | cons x xs ih =>
      simp only [findModule] at h
      by_cases hx : (x.id == m) = true
      · simp only [hx, ↓reduceIte] at h; cases h; exact ⟨List.Mem.head _, beq_iff_eq.mp hx⟩
      · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
        have ⟨hmem, hid⟩ := ih h; exact ⟨List.Mem.tail _ hmem, hid⟩

theorem findDecl_mem {ds : List Decl} {s : SymId} {d : Decl}
    (h : findDecl ds s = some d) : d ∈ ds ∧ d.name = s := by
  induction ds with
  | nil => simp [findDecl] at h
  | cons x xs ih =>
      simp only [findDecl] at h
      by_cases hx : (x.name == s) = true
      · simp only [hx, ↓reduceIte] at h; cases h; exact ⟨List.Mem.head _, beq_iff_eq.mp hx⟩
      · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
        have ⟨hmem, hname⟩ := ih h; exact ⟨List.Mem.tail _ hmem, hname⟩

theorem findModule_renamePrivProg (p : Program) (m0 : ModId) (old new : SymId) (m : ModId) :
    findModule (renamePrivProg m0 old new p) m =
      (findModule p m).map (renamePrivMod m0 old new) := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
      simp only [renamePrivProg, List.map_cons, findModule]
      have hid : (renamePrivMod m0 old new x).id = x.id := by unfold renamePrivMod; split <;> rfl
      rw [hid]
      by_cases hx : (x.id == m) = true
      · simp [hx]
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]; exact ih

theorem findDecl_rename_comm (ds : List Decl) (old new s : SymId)
    (hfresh : findDecl ds new = none) (hne : s ≠ new) :
    findDecl (ds.map (renameDecl old new)) (if s == old then new else s) =
      (findDecl ds s).map (renameDecl old new) := by
  induction ds with
  | nil => simp [findDecl]
  | cons d rest ih =>
      simp only [List.map_cons, findDecl] at hfresh ⊢
      by_cases hdnew : (d.name == new) = true
      · simp [hdnew] at hfresh
      · simp only [hdnew, Bool.false_eq_true, ↓reduceIte] at hfresh
        by_cases hdold : (d.name == old) = true <;> by_cases hsold : (s == old) = true
        · have h1 : (renameDecl old new d).name = new := by simp [renameDecl, hdold]
          have h2 : (d.name == s) = true := by rw [beq_iff_eq.mp hdold, beq_iff_eq.mp hsold]; simp
          simp [hsold, h1, h2]
        · have h1 : ((renameDecl old new d).name == s) = false := by
            simp only [renameDecl, hdold, ↓reduceIte]; exact beq_false_of_ne (Ne.symm hne)
          have h2 : (d.name == s) = false := by
            have h_eq : d.name = old := beq_iff_eq.mp hdold; subst h_eq
            exact beq_false_of_ne (fun heq => hsold (beq_iff_eq.mpr heq.symm))
          simp only [hsold, Bool.false_eq_true, ↓reduceIte, h1, h2]
          simpa [hsold] using ih hfresh
        · have h1 : ((renameDecl old new d).name == new) = false := by
            simp only [renameDecl, hdold, Bool.false_eq_true, ↓reduceIte]
            cases h : (d.name == new) <;> simp_all
          have h2 : (d.name == s) = false := by
            have h_eq : s = old := beq_iff_eq.mp hsold; subst h_eq
            cases h : (d.name == s) <;> simp_all
          simp only [hsold, ↓reduceIte, h1, h2, Bool.false_eq_true]
          simpa [hsold] using ih hfresh
        · have hname : (renameDecl old new d).name = d.name := by simp [renameDecl, hdold]
          simp only [hsold, Bool.false_eq_true, ↓reduceIte, hname]
          by_cases hmatch : (d.name == s) = true
          · simp [hmatch]
          · simp only [hmatch, Bool.false_eq_true, ↓reduceIte]
            simpa [hsold] using ih hfresh

theorem findDecl_rename_old_none (ds : List Decl) (old new : SymId) (hne : old ≠ new) :
    findDecl (ds.map (renameDecl old new)) old = none := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
      simp only [List.map_cons, renameDecl, findDecl]
      by_cases hd : (d.name == old) = true
      · have hno : (new == old) = false := beq_false_of_ne (Ne.symm hne)
        simp only [hd, ↓reduceIte, hno, Bool.false_eq_true]; exact ih
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact ih

theorem findDecl_rename_new_priv (ds : List Decl) (old new : SymId)
    (hfresh : findDecl ds new = none)
    (hpriv : ∀ d ∈ ds, d.name = old → d.vis = .priv)
    {d' : Decl} (h : findDecl (ds.map (renameDecl old new)) new = some d') :
    d'.vis = .priv := by
  induction ds with
  | nil => simp [findDecl] at h
  | cons d rest ih =>
      simp only [List.map_cons, renameDecl, findDecl] at hfresh h
      by_cases hdnew : (d.name == new) = true
      · simp [hdnew] at hfresh
      · simp only [hdnew, Bool.false_eq_true, ↓reduceIte] at hfresh
        by_cases hdold : (d.name == old) = true
        · simp only [hdold, ↓reduceIte, beq_self_eq_true] at h
          cases h; exact hpriv d (List.Mem.head _) (beq_iff_eq.mp hdold)
        · simp only [hdold, Bool.false_eq_true, ↓reduceIte, hdnew] at h
          exact ih hfresh (fun x hx => hpriv x (List.Mem.tail _ hx)) h

theorem lookupPub_isSome_renamePrivProg {p : Program} {m0 : ModId} {old new : SymId}
    (hv : ValidPrivRename p m0 old new) (m : ModId) (s : SymId) :
    (lookupPub (renamePrivProg m0 old new p) m s).isSome = (lookupPub p m s).isSome := by
  unfold lookupPub lookupLocal; rw [findModule_renamePrivProg]
  cases hm : findModule p m with
  | none => rfl
  | some mu =>
      have ⟨hmem, _⟩ := findModule_mem hm
      simp only [Option.map_some]
      by_cases hm0 : mu.id = m0
      · have hmod : renamePrivMod m0 old new mu = { mu with decls := mu.decls.map (renameDecl old new) } := by
          simp [renamePrivMod, hm0]
        rw [hmod]
        by_cases hsold : s = old
        · subst hsold
          rw [findDecl_rename_old_none mu.decls s new hv.old_ne_new]
          cases hfd : findDecl mu.decls s with
          | none => rfl
          | some d =>
              have ⟨hdmem, hdname⟩ := findDecl_mem hfd
              simp [hv.old_priv mu hmem hm0 d hdmem hdname]
        · by_cases hsnew : s = new
          · subst hsnew
            have hfr := hv.new_fresh mu hmem hm0; rw [hfr]
            cases hfd : findDecl (mu.decls.map (renameDecl old s)) s with
            | none => rfl
            | some d' =>
                simp [findDecl_rename_new_priv mu.decls old s hfr (hv.old_priv mu hmem hm0) hfd]
          · have hfr := hv.new_fresh mu hmem hm0
            have hcomm := findDecl_rename_comm mu.decls old new s hfr hsnew
            have hbeq : (s == old) = false := beq_false_of_ne hsold
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hcomm; rw [hcomm]
            cases findDecl mu.decls s with
            | none => rfl
            | some d => simp only [Option.map_some, renameDecl]; cases d.vis <;> rfl
      · have hmod : renamePrivMod m0 old new mu = mu := by
          simp [renamePrivMod, beq_false_of_ne hm0]
        rw [hmod]

theorem resolveSelective_renamePrivProg {p : Program} {m0 : ModId} {old new : SymId}
    (hv : ValidPrivRename p m0 old new) (imps : List ImportDecl) (s : SymId) :
    resolveSelective (renamePrivProg m0 old new p) imps s = resolveSelective p imps s := by
  induction imps with
  | nil => rfl
  | cons imp rest ih =>
      cases imp with
      | alias _ _ => exact ih
      | selective tgt sym =>
          simp only [resolveSelective]
          by_cases hsym : (sym == s) = true
          · simp only [hsym, ↓reduceIte]
            have his := lookupPub_isSome_renamePrivProg hv tgt s
            cases h1 : lookupPub (renamePrivProg m0 old new p) tgt s <;>
              cases h2 : lookupPub p tgt s <;> simp_all
          · simp only [hsym, Bool.false_eq_true, ↓reduceIte]; exact ih

theorem rewriteExpr_other_mod_renamePrivProg {p : Program} {m0 : ModId} {old new : SymId}
    (hv : ValidPrivRename p m0 old new) (cur : ModuleUnit) (e : SurfaceExpr) :
    rewriteExpr (renamePrivProg m0 old new p) cur e = rewriteExpr p cur e := by
  induction e with
  | lit _ => rfl
  | unqual _ => simp only [rewriteExpr]; rw [resolveSelective_renamePrivProg hv]
  | qual a s =>
      simp only [rewriteExpr]
      cases resolveAlias cur.imports a with
      | none => rfl
      | some tgt =>
          have his := lookupPub_isSome_renamePrivProg hv tgt s
          cases h1 : lookupPub (renamePrivProg m0 old new p) tgt s <;>
            cases h2 : lookupPub p tgt s <;> simp_all
  | add _ _ ih1 ih2 => simp only [rewriteExpr, ih1, ih2]
  | neg _ ih1 => simp only [rewriteExpr, ih1]

theorem lookupPub_m0_old_none {p : Program} {m0 : ModId} {old new : SymId}
    (hv : ValidPrivRename p m0 old new) : lookupPub p m0 old = none := by
  unfold lookupPub lookupLocal
  cases hm : findModule p m0 with
  | none => rfl
  | some mu =>
      have ⟨hmem, hid⟩ := findModule_mem hm
      simp only []
      cases hfd : findDecl mu.decls old with
      | none => rfl
      | some d =>
          have ⟨hdmem, hdname⟩ := findDecl_mem hfd
          simp [hv.old_priv mu hmem hid d hdmem hdname]

theorem rewriteExpr_m0_renamePrivProg {p : Program} {m0 : ModId} {old new : SymId}
    (hv : ValidPrivRename p m0 old new) (mu : ModuleUnit)
    (hmem : mu ∈ p) (hid : mu.id = m0) (e : SurfaceExpr) (hno : NoUnqualSym new e) :
    rewriteExpr (renamePrivProg m0 old new p) (renamePrivMod m0 old new mu)
      (renameUnqualExpr old new e) =
      (rewriteExpr p mu e).map (renameCoreKey m0 old new) := by
  have hmod : renamePrivMod m0 old new mu = { mu with decls := mu.decls.map (renameDecl old new) } := by
    simp [renamePrivMod, hid]
  rw [hmod]
  induction e with
  | lit _ => rfl
  | unqual s =>
      simp only [renameUnqualExpr, rewriteExpr]
      rw [findDecl_rename_comm mu.decls old new s (hv.new_fresh mu hmem hid) hno]
      cases hfd : findDecl mu.decls s with
      | some _ =>
          simp only [Option.map_some, renameCoreKey, hid, beq_self_eq_true, Bool.true_and]
          by_cases hs : (s == old) = true <;> simp [hs]
      | none =>
          have hs_ne_old : s ≠ old := by
            intro heq; subst heq; have hloc := hv.old_local mu hmem hid; simp [hfd] at hloc
          simp only [Option.map_none, beq_false_of_ne hs_ne_old, Bool.false_eq_true, ↓reduceIte]
          rw [resolveSelective_renamePrivProg hv]
          cases hsel : resolveSelective p mu.imports s with
          | none => rfl
          | some k =>
              simp only [Option.map_some, renameCoreKey]
              have hne_key : (k.modId == m0 && k.sym == old) = false := by
                cases h : (k.modId == m0 && k.sym == old)
                · rfl
                · exfalso
                  have ⟨hm_eq, hs_eq⟩ := Bool.and_eq_true_iff.mp h
                  have ⟨_, hpub, _⟩ := resolveSelective_requires_pub p mu.imports s hsel
                  rw [beq_iff_eq.mp hm_eq, beq_iff_eq.mp hs_eq, lookupPub_m0_old_none hv] at hpub
                  cases hpub
              simp [hne_key]
  | qual a s =>
      simp only [renameUnqualExpr, rewriteExpr]
      cases resolveAlias mu.imports a with
      | none => rfl
      | some tgt =>
          have his := lookupPub_isSome_renamePrivProg hv tgt s
          cases h1 : lookupPub (renamePrivProg m0 old new p) tgt s with
          | none =>
              cases h2 : lookupPub p tgt s with
              | none => simp [h1, h2]
              | some _ => simp [h1, h2] at his
          | some _ =>
              cases h2 : lookupPub p tgt s with
              | none => simp [h1, h2] at his
              | some _ =>
                  have hne_key : (tgt == m0 && s == old) = false := by
                    cases h : (tgt == m0 && s == old)
                    · rfl
                    · exfalso
                      have ⟨hm_eq, hs_eq⟩ := Bool.and_eq_true_iff.mp h
                      rw [beq_iff_eq.mp hm_eq, beq_iff_eq.mp hs_eq, lookupPub_m0_old_none hv] at h2
                      cases h2
                  simp [h1, h2, renameCoreKey, hne_key]
  | add e1 e2 ih1 ih2 =>
      simp only [renameUnqualExpr, rewriteExpr]; rw [ih1 hno.1, ih2 hno.2]
      cases rewriteExpr p mu e1 <;> cases rewriteExpr p mu e2 <;> rfl
  | neg e1 ih1 =>
      simp only [renameUnqualExpr, rewriteExpr]; rw [ih1 hno]
      cases rewriteExpr p mu e1 <;> rfl

theorem renameCoreKey_id_of_boundary {p : Program} {m0 curId : ModId} {old new : SymId}
    (hv : ValidPrivRename p m0 old new) (hne : curId ≠ m0) {c : CoreExpr}
    (hb : CoreRespectsBoundary p curId c) :
    renameCoreKey m0 old new c = c := by
  induction c with
  | lit _ => rfl
  | ref k =>
      simp only [renameCoreKey]
      cases hb with
      | inl hloc => simp [beq_false_of_ne (hloc ▸ hne)]
      | inr hpub =>
          have ⟨_, hlp, _⟩ := hpub
          have hne_key : (k.modId == m0 && k.sym == old) = false := by
            cases h : (k.modId == m0 && k.sym == old)
            · rfl
            · exfalso
              have ⟨hm_eq, hs_eq⟩ := Bool.and_eq_true_iff.mp h
              rw [beq_iff_eq.mp hm_eq, beq_iff_eq.mp hs_eq, lookupPub_m0_old_none hv] at hlp
              cases hlp
          simp [hne_key]
  | add _ _ ih1 ih2 => simp only [renameCoreKey, ih1 hb.1, ih2 hb.2]
  | neg _ ih1 => simp only [renameCoreKey, ih1 hb]

def CoreNoNewInMod (m0 : ModId) (new : SymId) : CoreExpr → Prop
  | .lit _ => True
  | .ref k => k.modId = m0 → k.sym ≠ new
  | .add c1 c2 => CoreNoNewInMod m0 new c1 ∧ CoreNoNewInMod m0 new c2
  | .neg c => CoreNoNewInMod m0 new c

theorem rewriteExpr_noNewInMod {p : Program} {m0 : ModId} {old new : SymId}
    (hv : ValidPrivRename p m0 old new) (mu : ModuleUnit) (hmem : mu ∈ p)
    (e : SurfaceExpr) {c : CoreExpr} (hrew : rewriteExpr p mu e = some c) :
    CoreNoNewInMod m0 new c := by
  induction e generalizing c with
  | lit _ => simp [rewriteExpr] at hrew; cases hrew; trivial
  | unqual s =>
      simp only [rewriteExpr] at hrew
      cases hfd : findDecl mu.decls s with
      | some _ =>
          simp only [hfd] at hrew; cases hrew
          intro hid hseq; subst hseq
          have hfr := hv.new_fresh mu hmem hid; rw [hfr] at hfd; cases hfd
      | none =>
          simp only [hfd] at hrew
          cases hsel : resolveSelective p mu.imports s with
          | none => simp [hsel] at hrew
          | some k =>
              simp only [hsel] at hrew; cases hrew
              intro hid hseq
              have ⟨_, hpub, _⟩ := resolveSelective_requires_pub p mu.imports s hsel
              rw [hid, hseq] at hpub; unfold lookupPub lookupLocal at hpub
              cases hm : findModule p m0 with
              | none => simp [hm] at hpub
              | some mu0 =>
                  have ⟨hmem0, hid0⟩ := findModule_mem hm
                  simp [hm, hv.new_fresh mu0 hmem0 hid0] at hpub
  | qual a s =>
      simp only [rewriteExpr] at hrew
      cases hal : resolveAlias mu.imports a with
      | none => simp [hal] at hrew
      | some tgt =>
          simp only [hal] at hrew
          cases hpub : lookupPub p tgt s with
          | none => simp [hpub] at hrew
          | some _ =>
              simp only [hpub] at hrew; cases hrew
              intro hid hseq
              simp only at hid hseq; subst hid; subst hseq
              unfold lookupPub lookupLocal at hpub
              cases hm : findModule p tgt with
              | none => simp [hm] at hpub
              | some mu0 =>
                  have ⟨hmem0, hid0⟩ := findModule_mem hm
                  simp [hm, hv.new_fresh mu0 hmem0 hid0] at hpub
  | add e1 e2 ih1 ih2 =>
      simp only [rewriteExpr] at hrew
      cases h1 : rewriteExpr p mu e1 with
      | none => simp [h1] at hrew
      | some c1 =>
          cases h2 : rewriteExpr p mu e2 with
          | none => simp [h1, h2] at hrew
          | some c2 => simp only [h1, h2] at hrew; cases hrew; exact ⟨ih1 h1, ih2 h2⟩
  | neg e1 ih1 =>
      simp only [rewriteExpr] at hrew
      cases h1 : rewriteExpr p mu e1 with
      | none => simp [h1] at hrew
      | some c1 => simp only [h1] at hrew; cases hrew; simp only [CoreNoNewInMod]; exact ih1 h1

theorem evalCore_renamePrivProg {p : Program} {m0 : ModId} {old new : SymId}
    (hv : ValidPrivRename p m0 old new) (fuel : Nat) (c : CoreExpr)
    (hno : CoreNoNewInMod m0 new c) :
    evalCore (renamePrivProg m0 old new p) fuel (renameCoreKey m0 old new c) =
      evalCore p fuel c := by
  induction fuel generalizing c with
  | zero => simp [evalCore]
  | succ n ih =>
      cases c with
      | lit _ => rfl
      | ref k =>
          simp only [renameCoreKey, evalCore]
          have hmod_id : (if (k.modId == m0 && k.sym == old) = true then ({ modId := m0, sym := new } : ScopedKey) else k).modId = k.modId := by
            by_cases h : (k.modId == m0 && k.sym == old) = true
            · have hm_eq : k.modId = m0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
              have hs_eq : k.sym = old := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
              simp [hm_eq, hs_eq]
            · simp [h]
          rw [hmod_id, findModule_renamePrivProg]
          cases hm : findModule p k.modId with
          | none => rfl
          | some mu =>
              have ⟨hmem, hid⟩ := findModule_mem hm
              simp only [Option.map_some]
              by_cases hm0 : k.modId = m0
              · have hmu_id : mu.id = m0 := hid.trans hm0
                have hsym_eq : (if (k.modId == m0 && k.sym == old) = true then ({ modId := m0, sym := new } : ScopedKey) else k).sym =
                    if k.sym == old then new else k.sym := by
                  by_cases hs : (k.sym == old) = true <;> simp [hm0, hs]
                rw [hsym_eq]
                have hrmod : renamePrivMod m0 old new mu = { mu with decls := mu.decls.map (renameDecl old new) } := by
                  simp [renamePrivMod, hmu_id]
                rw [hrmod, findDecl_rename_comm mu.decls old new k.sym (hv.new_fresh mu hmem hmu_id) (hno hm0)]
                cases hfd : findDecl mu.decls k.sym with
                | none => rfl
                | some d =>
                    have ⟨hdmem, _⟩ := findDecl_mem hfd
                    simp only [Option.map_some, renameDecl]
                    rw [← hrmod, rewriteExpr_m0_renamePrivProg hv mu hmem hmu_id d.body
                      (hv.new_unused mu hmem hmu_id d hdmem)]
                    cases hrb : rewriteExpr p mu d.body with
                    | none => rfl
                    | some cbody =>
                        simp only [Option.map_some]
                        exact ih cbody (rewriteExpr_noNewInMod hv mu hmem d.body hrb)
              · have hne_m : (k.modId == m0) = false := beq_false_of_ne hm0
                have hne_mu : (mu.id == m0) = false := beq_false_of_ne (hid ▸ hm0)
                simp only [hne_m, Bool.false_and, Bool.false_eq_true, ↓reduceIte, renamePrivMod, hne_mu]
                cases hfd : findDecl mu.decls k.sym with
                | none => rfl
                | some d =>
                    simp only []
                    rw [rewriteExpr_other_mod_renamePrivProg hv mu d.body]
                    cases hrb : rewriteExpr p mu d.body with
                    | none => rfl
                    | some cbody =>
                        have hrc := renameCoreKey_id_of_boundary hv (hid ▸ hm0)
                          (rewriteExpr_preserves_boundary p mu d.body hrb)
                        have heq := ih cbody (rewriteExpr_noNewInMod hv mu hmem d.body hrb)
                        rw [hrc] at heq
                        exact heq
      | add c1 c2 => simp only [renameCoreKey, evalCore]; rw [ih c1 hno.1, ih c2 hno.2]
      | neg c1 => simp only [renameCoreKey, evalCore]; rw [ih c1 hno]

/-- Theorem 7 (Private Helper Alpha-Equivalence — Inside `m0` & Across All Sibling Modules). -/
theorem private_helper_alpha_equivalence {p : Program} {m0 : ModId} {old new : SymId}
    (hv : ValidPrivRename p m0 old new) (fuel : Nat) :
    (∀ mu ∈ p, mu.id = m0 → ∀ e, NoUnqualSym new e →
        evalSurface (renamePrivProg m0 old new p) (renamePrivMod m0 old new mu) fuel
          (renameUnqualExpr old new e) = evalSurface p mu fuel e) ∧
    (∀ mu ∈ p, mu.id ≠ m0 → ∀ e,
        evalSurface (renamePrivProg m0 old new p) mu fuel e = evalSurface p mu fuel e) := by
  constructor
  · intro mu hmem hid e hno
    rw [evalSurface_eq_rewrite_evalCore, evalSurface_eq_rewrite_evalCore,
      rewriteExpr_m0_renamePrivProg hv mu hmem hid e hno]
    cases hrew : rewriteExpr p mu e with
    | none => rfl
    | some c =>
        simp only [Option.map_some]
        exact evalCore_renamePrivProg hv fuel c (rewriteExpr_noNewInMod hv mu hmem e hrew)
  · intro mu hmem hne e
    rw [evalSurface_eq_rewrite_evalCore, evalSurface_eq_rewrite_evalCore,
      rewriteExpr_other_mod_renamePrivProg hv mu e]
    cases hrew : rewriteExpr p mu e with
    | none => rfl
    | some c =>
        have hrc := renameCoreKey_id_of_boundary hv hne (rewriteExpr_preserves_boundary p mu e hrew)
        have heq := evalCore_renamePrivProg hv fuel c (rewriteExpr_noNewInMod hv mu hmem e hrew)
        rw [hrc] at heq
        exact heq

def replacePrivDecl (h : SymId) (newBody : SurfaceExpr) (d : Decl) : Decl :=
  if d.name == h && d.vis == .priv then { d with body := newBody } else d

def replacePrivInProg (mB : ModId) (h : SymId) (newBody : SurfaceExpr) (p : Program) : Program :=
  p.map fun m =>
    if m.id == mB then { m with decls := m.decls.map (replacePrivDecl h newBody) } else m

def CoreNoModRef (mB : ModId) : CoreExpr → Prop
  | .lit _ => True
  | .ref k => k.modId ≠ mB
  | .add c1 c2 => CoreNoModRef mB c1 ∧ CoreNoModRef mB c2
  | .neg c => CoreNoModRef mB c

def ProgramClosedFrom (p : Program) (mB : ModId) : Prop :=
  ∀ mu ∈ p, mu.id ≠ mB → ∀ d ∈ mu.decls, ∀ c, rewriteExpr p mu d.body = some c → CoreNoModRef mB c

theorem findModule_replacePrivInProg_ne (p : Program) (mB : ModId) (h : SymId)
    (newBody : SurfaceExpr) {m : ModId} (hne : m ≠ mB) :
    findModule (replacePrivInProg mB h newBody p) m = findModule p m := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
      simp only [replacePrivInProg, List.map_cons, findModule] at ih ⊢
      by_cases hxb : (x.id == mB) = true
      · have hxm : (x.id == m) = false := beq_false_of_ne (fun heq => hne (heq.symm.trans (beq_iff_eq.mp hxb)))
        simp only [hxb, ↓reduceIte, hxm, Bool.false_eq_true]; exact ih
      · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
        by_cases hxm : (x.id == m) = true
        · simp [hxm]
        · simp only [hxm, Bool.false_eq_true, ↓reduceIte]; exact ih

theorem findDecl_replacePrivDecl_pub (ds : List Decl) (h : SymId) (newBody : SurfaceExpr) (s : SymId) :
    (match findDecl (ds.map (replacePrivDecl h newBody)) s with
     | some d => if d.vis == Visibility.pub then some d else none
     | none => none).isSome =
    (match findDecl ds s with
     | some d => if d.vis == Visibility.pub then some d else none
     | none => none).isSome := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
      simp only [List.map_cons, findDecl]
      have hname : (replacePrivDecl h newBody d).name = d.name := by unfold replacePrivDecl; split <;> rfl
      have hvis : (replacePrivDecl h newBody d).vis = d.vis := by unfold replacePrivDecl; split <;> rfl
      rw [hname]
      by_cases hmatch : (d.name == s) = true
      · simp only [hmatch, ↓reduceIte, hvis]; cases d.vis <;> rfl
      · simp only [hmatch, Bool.false_eq_true, ↓reduceIte]; exact ih

theorem lookupPub_isSome_replacePrivInProg (p : Program) (mB : ModId) (h : SymId)
    (newBody : SurfaceExpr) (m : ModId) (s : SymId) :
    (lookupPub (replacePrivInProg mB h newBody p) m s).isSome = (lookupPub p m s).isSome := by
  unfold lookupPub lookupLocal
  by_cases hm : m = mB
  · subst hm
    induction p with
    | nil => rfl
    | cons x xs ih =>
        simp only [replacePrivInProg, List.map_cons, findModule] at ih ⊢
        by_cases hx : (x.id == m) = true
        · simp only [hx, ↓reduceIte]; exact findDecl_replacePrivDecl_pub x.decls h newBody s
        · simp only [hx, Bool.false_eq_true, ↓reduceIte]; exact ih
  · rw [findModule_replacePrivInProg_ne p mB h newBody hm]

theorem rewriteExpr_replacePrivInProg (p : Program) (mB : ModId) (h : SymId)
    (newBody : SurfaceExpr) (cur : ModuleUnit) (e : SurfaceExpr) :
    rewriteExpr (replacePrivInProg mB h newBody p) cur e = rewriteExpr p cur e := by
  have hsel : ∀ imps s, resolveSelective (replacePrivInProg mB h newBody p) imps s =
      resolveSelective p imps s := by
    intro imps s
    induction imps with
    | nil => rfl
    | cons imp rest ih =>
        cases imp with
        | alias _ _ => exact ih
        | selective tgt sym =>
            simp only [resolveSelective]
            by_cases hsym : (sym == s) = true
            · simp only [hsym, ↓reduceIte]
              have his := lookupPub_isSome_replacePrivInProg p mB h newBody tgt s
              cases h1 : lookupPub (replacePrivInProg mB h newBody p) tgt s <;>
                cases h2 : lookupPub p tgt s <;> simp_all
            · simp only [hsym, Bool.false_eq_true, ↓reduceIte]; exact ih
  induction e with
  | lit _ => rfl
  | unqual _ => simp only [rewriteExpr, hsel]
  | qual a s =>
      simp only [rewriteExpr]
      cases resolveAlias cur.imports a with
      | none => rfl
      | some tgt =>
          have his := lookupPub_isSome_replacePrivInProg p mB h newBody tgt s
          cases h1 : lookupPub (replacePrivInProg mB h newBody p) tgt s <;>
            cases h2 : lookupPub p tgt s <;> simp_all
  | add _ _ ih1 ih2 => simp only [rewriteExpr, ih1, ih2]
  | neg _ ih1 => simp only [rewriteExpr, ih1]

/-- Theorem 8 (Same-Named Private Helper Non-Interference). -/
theorem evalCore_same_named_priv_non_interference (p : Program) (mB : ModId) (h : SymId)
    (newBody : SurfaceExpr) (hclosed : ProgramClosedFrom p mB) (fuel : Nat) (c : CoreExpr)
    (hno : CoreNoModRef mB c) :
    evalCore (replacePrivInProg mB h newBody p) fuel c = evalCore p fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ n ih =>
      cases c with
      | lit _ => rfl
      | ref k =>
          simp only [evalCore]
          rw [findModule_replacePrivInProg_ne p mB h newBody hno]
          cases hm : findModule p k.modId with
          | none => rfl
          | some mu =>
              have ⟨hmem, hid⟩ := findModule_mem hm
              simp only []
              cases hfd : findDecl mu.decls k.sym with
              | none => rfl
              | some d =>
                  have ⟨hdmem, _⟩ := findDecl_mem hfd
                  simp only []
                  rw [rewriteExpr_replacePrivInProg]
                  cases hrb : rewriteExpr p mu d.body with
                  | none => rfl
                  | some cbody =>
                      exact ih cbody (hclosed mu hmem (hid ▸ hno) d hdmem cbody hrb)
      | add c1 c2 => simp only [evalCore, ih c1 hno.1, ih c2 hno.2]
      | neg c1 => simp only [evalCore, ih c1 hno]

theorem same_named_private_helper_non_interference (p : Program) (mA : ModuleUnit)
    (mB : ModId) (h : SymId) (newBody : SurfaceExpr)
    (hne : mA.id ≠ mB) (hown : (findDecl mA.decls h).isSome = true)
    (hclosed : ProgramClosedFrom p mB) (fuel : Nat) :
    evalSurface (replacePrivInProg mB h newBody p) mA fuel (.unqual h) =
      evalSurface p mA fuel (.unqual h) := by
  rw [evalSurface_eq_rewrite_evalCore, evalSurface_eq_rewrite_evalCore, rewriteExpr_replacePrivInProg]
  simp only [rewriteExpr]
  cases hfd : findDecl mA.decls h with
  | none => simp [hfd] at hown
  | some _ =>
      exact evalCore_same_named_priv_non_interference p mB h newBody hclosed fuel
        (.ref ⟨mA.id, h⟩) hne

/-! ## Section 5: Constructive Negative-Control Counterexamples -/

def flatLookup : List Decl → SymId → Option Int
  | [], _ => none
  | d :: ds, s =>
      if d.name == s then (match d.body with | .lit n => some n | _ => none)
      else flatLookup ds s

/-- Counterexample 1: Flat unscoped linking collides same-named private helpers across modules. -/
theorem neg_flat_unscoped_collision :
    let mA : ModuleUnit := ⟨"modA", [⟨"helper", .priv, .lit 10⟩], []⟩
    let mB : ModuleUnit := ⟨"modB", [⟨"helper", .priv, .lit 99⟩], []⟩
    let prog : Program := [mB, mA]
    flatLookup (prog.flatMap ModuleUnit.decls) "helper" = some 99 ∧
      evalSurface prog mA 3 (.unqual "helper") = some 10 := by
  decide

def resolveSelectiveUnsafe (p : Program) : List ImportDecl → SymId → Option ScopedKey
  | [], _ => none
  | .selective tgt sym :: rest, s =>
      if sym == s then
        match lookupLocal p tgt s with
        | some _ => some ⟨tgt, s⟩
        | none => resolveSelectiveUnsafe p rest s
      else resolveSelectiveUnsafe p rest s
  | .alias _ _ :: rest, s => resolveSelectiveUnsafe p rest s

/-- Counterexample 2: Dropping the `pub` guard in selective imports leaks private helpers. -/
theorem neg_unguarded_selective_import_leaks_priv :
    let mB : ModuleUnit := ⟨"modB", [⟨"secret", .priv, .lit 77⟩], []⟩
    let mA : ModuleUnit := ⟨"modA", [], [.selective "modB" "secret"]⟩
    let prog : Program := [mA, mB]
    resolveSelectiveUnsafe prog mA.imports "secret" = some ⟨"modB", "secret"⟩ ∧
      rewriteExpr prog mA (.unqual "secret") = none := by
  decide

def rewriteQualUnsafe (p : Program) (cur : ModuleUnit) (a : AliasId) (s : SymId) : Option CoreExpr :=
  match resolveAlias cur.imports a with
  | none => none
  | some tgt => match lookupLocal p tgt s with | some _ => some (.ref ⟨tgt, s⟩) | none => none

/-- Counterexample 3: Dropping the `pub` guard in qualified alias rewriting leaks private helpers. -/
theorem neg_unguarded_qualified_alias_leaks_priv :
    let mB : ModuleUnit := ⟨"modB", [⟨"secret", .priv, .lit 77⟩], []⟩
    let mA : ModuleUnit := ⟨"modA", [], [.alias "modB" "b"]⟩
    let prog : Program := [mA, mB]
    rewriteQualUnsafe prog mA "b" "secret" = some (.ref ⟨"modB", "secret"⟩) ∧
      rewriteExpr prog mA (.qual "b" "secret") = none := by
  decide

/-- Counterexample 4: Renaming a private helper without freshness captures an existing declaration. -/
theorem neg_rename_without_freshness_captures :
    let mA : ModuleUnit := ⟨"modA", [⟨"existing", .pub, .lit 20⟩, ⟨"old", .priv, .lit 10⟩], []⟩
    let prog : Program := [mA]
    evalSurface prog mA 3 (.unqual "old") = some 10 ∧
      evalSurface (renamePrivProg "modA" "old" "existing" prog)
        (renamePrivMod "modA" "old" "existing" mA) 3
        (renameUnqualExpr "old" "existing" (.unqual "old")) = some 20 := by
  decide

/-- Counterexample 5: Renaming a `pub` symbol breaks sibling selective imports. -/
theorem neg_rename_pub_breaks_sibling :
    let mA : ModuleUnit := ⟨"modA", [⟨"api", .pub, .lit 42⟩], []⟩
    let mB : ModuleUnit := ⟨"modB", [], [.selective "modA" "api"]⟩
    let prog : Program := [mA, mB]
    evalSurface prog mB 3 (.unqual "api") = some 42 ∧
      evalSurface (renamePrivProg "modA" "api" "api_v2" prog) mB 3 (.unqual "api") = none := by
  decide

end ZedVerify.CodexF1ModuleScopeBoundaryPreservationSound
