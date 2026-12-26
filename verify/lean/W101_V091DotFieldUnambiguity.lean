/-
  ZedPL v0.9.1 — Explicit `.field` / `.field'` Loop-State Scoping Unambiguity
  and Pre-Flip <-> Post-Codemod Well-Scoped Loop AST Bijection.
  Module: verify/lean/W101_V091DotFieldUnambiguity.lean
  Self-contained stdlib-only Lean 4 proof (pure Init, zero unproven assumptions,
  zero warnings under `lean --trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.W101.V091DotFieldUnambiguity

/-! ## Section 1: Identifiers, Stores, Split Loop Environments & Namespace Partition -/
abbrev Name := Nat
abbrev Val := Int
abbrev Store := Name → Option Val
namespace Store
def empty : Store := fun _ => none
def set (s : Store) (k : Name) (v : Val) : Store := fun x => if x == k then some v else s x
def merge (prev next : Store) : Store := fun f => match next f with | some v => some v | none => prev f
theorem set_eq (s : Store) (k : Name) (v : Val) : (s.set k v) k = some v := by simp [set]
theorem set_ne (s : Store) {k x : Name} (h : x ≠ k) (v : Val) : (s.set k v) x = s x := by
  simp [set, beq_false_of_ne h]
end Store
structure LoopEnv where
  locals : Store
  fields : Store
  nexts  : Store
namespace LoopEnv
def empty : LoopEnv := ⟨Store.empty, Store.empty, Store.empty⟩
def setLocal (env : LoopEnv) (x : Name) (v : Val) : LoopEnv := { env with locals := env.locals.set x v }
def setField (env : LoopEnv) (f : Name) (v : Val) : LoopEnv := { env with fields := env.fields.set f v }
def setNext (env : LoopEnv) (f : Name) (v : Val) : LoopEnv := { env with nexts := env.nexts.set f v }
def commitStep (outerLocals : Store) (env : LoopEnv) : LoopEnv :=
  { locals := outerLocals, fields := Store.merge env.fields env.nexts, nexts := Store.empty }
end LoopEnv
inductive RefKind where
  | localVar | dotField | dotPrime
  deriving DecidableEq, Repr
/-- `v0.9.1` partitioned resolution: each syntactic kind reads strictly one store. -/
def resolveV091 (env : LoopEnv) : RefKind → Name → Option Val
  | .localVar, x => env.locals x
  | .dotField, f => env.fields f
  | .dotPrime, f => env.nexts f
/-- Legacy pre-flip unpartitioned resolution: bare `x` checks locals, then fields. -/
def resolveLegacy (env : LoopEnv) (x : Name) : Option Val :=
  match env.locals x with | some v => some v | none => env.fields x

/-! ## Section 2: Zero Shadowing Ambiguity in `v0.9.1` (and Legacy Negative Control) -/
theorem refKind_pairwise_disjoint :
    RefKind.localVar ≠ RefKind.dotField ∧
    RefKind.localVar ≠ RefKind.dotPrime ∧
    RefKind.dotField ≠ RefKind.dotPrime :=
  ⟨by decide, by decide, by decide⟩
theorem resolveV091_dotField_invariant_under_local (env : LoopEnv) (x f : Name) (v : Val) :
    resolveV091 (env.setLocal x v) .dotField f = resolveV091 env .dotField f := rfl
theorem resolveV091_dotPrime_invariant_under_local (env : LoopEnv) (x f : Name) (v : Val) :
    resolveV091 (env.setLocal x v) .dotPrime f = resolveV091 env .dotPrime f := rfl
theorem resolveV091_local_invariant_under_field (env : LoopEnv) (f x : Name) (v : Val) :
    resolveV091 (env.setField f v) .localVar x = resolveV091 env .localVar x := rfl
theorem resolveV091_local_invariant_under_next (env : LoopEnv) (f x : Name) (v : Val) :
    resolveV091 (env.setNext f v) .localVar x = resolveV091 env .localVar x := rfl
/-- Zero shadowing ambiguity: a local, `.field`, and `.field'` sharing the same
    identifier `n` coexist with independent values in one `LoopEnv`. -/
theorem resolveV091_same_name_coexistence (env : LoopEnv) (n : Name) (vL vF vN : Val) :
    let env' := ((env.setLocal n vL).setField n vF).setNext n vN
    resolveV091 env' .localVar n = some vL ∧
    resolveV091 env' .dotField n = some vF ∧
    resolveV091 env' .dotPrime n = some vN := by
  simp [resolveV091, LoopEnv.setLocal, LoopEnv.setField, LoopEnv.setNext, Store.set_eq]
/-- Negative control: in pre-flip un-dotted syntax, binding a local with the same
    name as a loop field silently shadows the loop field. -/
theorem legacy_bare_ident_shadowing_ambiguity (n : Name) (vF vL : Val) (hne : vL ≠ vF) :
    let env0 := LoopEnv.empty.setField n vF
    resolveLegacy env0 n = some vF ∧
    resolveLegacy (env0.setLocal n vL) n = some vL ∧
    resolveLegacy (env0.setLocal n vL) n ≠ resolveLegacy env0 n := by
  simp [resolveLegacy, LoopEnv.empty, LoopEnv.setField, LoopEnv.setLocal, Store.empty,
        Store.set_eq, hne]

/-! ## Section 3: Pre-Flip and Post-Codemod Loop ASTs & Well-Scopedness -/
inductive PreExpr where
  | lit (v : Val) | bare (x : Name) | add (e1 e2 : PreExpr) | sub (e1 e2 : PreExpr)
  deriving DecidableEq, Repr
inductive PreStmt where
  | letLocal (x : Name) (rhs : PreExpr) | assignPrime (f : Name) (rhs : PreExpr)
  deriving DecidableEq, Repr
structure PreLoop where
  fields     : List Name
  initLocals : List Name
  body       : List PreStmt
  ret        : PreExpr
  deriving DecidableEq, Repr
inductive PostExpr where
  | lit (v : Val) | localVar (x : Name) | dotField (f : Name)
  | add (e1 e2 : PostExpr) | sub (e1 e2 : PostExpr)
  deriving DecidableEq, Repr
inductive PostStmt where
  | letLocal (x : Name) (rhs : PostExpr) | assignDotPrime (f : Name) (rhs : PostExpr)
  deriving DecidableEq, Repr
structure PostLoop where
  fields     : List Name
  initLocals : List Name
  body       : List PostStmt
  ret        : PostExpr
  deriving DecidableEq, Repr
def DisjointNames (xs ys : List Name) : Prop := ∀ x, x ∈ xs → x ∉ ys
def PreExpr.WellScoped (fields locals : List Name) : PreExpr → Prop
  | .lit _     => True
  | .bare x    => x ∈ fields ∨ x ∈ locals
  | .add e1 e2 => e1.WellScoped fields locals ∧ e2.WellScoped fields locals
  | .sub e1 e2 => e1.WellScoped fields locals ∧ e2.WellScoped fields locals
def PreBody.WellScoped (fields : List Name) : List Name → List PreStmt → Prop
  | _, [] => True
  | locals, .letLocal x rhs :: rest =>
      x ∉ fields ∧ rhs.WellScoped fields locals ∧ PreBody.WellScoped fields (x :: locals) rest
  | locals, .assignPrime f rhs :: rest =>
      f ∈ fields ∧ rhs.WellScoped fields locals ∧ PreBody.WellScoped fields locals rest
def PreBody.localsAfter : List Name → List PreStmt → List Name
  | locals, [] => locals
  | locals, .letLocal x _ :: rest => PreBody.localsAfter (x :: locals) rest
  | locals, .assignPrime _ _ :: rest => PreBody.localsAfter locals rest
def PreLoop.Valid (L : PreLoop) : Prop :=
  DisjointNames L.fields L.initLocals ∧
  PreBody.WellScoped L.fields L.initLocals L.body ∧
  L.ret.WellScoped L.fields (PreBody.localsAfter L.initLocals L.body)
def PostExpr.WellScoped (fields locals : List Name) : PostExpr → Prop
  | .lit _      => True
  | .localVar x => x ∈ locals
  | .dotField f => f ∈ fields
  | .add e1 e2  => e1.WellScoped fields locals ∧ e2.WellScoped fields locals
  | .sub e1 e2  => e1.WellScoped fields locals ∧ e2.WellScoped fields locals
def PostBody.WellScoped (fields : List Name) : List Name → List PostStmt → Prop
  | _, [] => True
  | locals, .letLocal x rhs :: rest =>
      rhs.WellScoped fields locals ∧ PostBody.WellScoped fields (x :: locals) rest
  | locals, .assignDotPrime f rhs :: rest =>
      f ∈ fields ∧ rhs.WellScoped fields locals ∧ PostBody.WellScoped fields locals rest
def PostBody.DisjointWellScoped (fields : List Name) : List Name → List PostStmt → Prop
  | _, [] => True
  | locals, .letLocal x rhs :: rest =>
      x ∉ fields ∧ rhs.WellScoped fields locals ∧ PostBody.DisjointWellScoped fields (x :: locals) rest
  | locals, .assignDotPrime f rhs :: rest =>
      f ∈ fields ∧ rhs.WellScoped fields locals ∧ PostBody.DisjointWellScoped fields locals rest
def PostBody.localsAfter : List Name → List PostStmt → List Name
  | locals, [] => locals
  | locals, .letLocal x _ :: rest => PostBody.localsAfter (x :: locals) rest
  | locals, .assignDotPrime _ _ :: rest => PostBody.localsAfter locals rest
def PostLoop.WellScoped (M : PostLoop) : Prop :=
  PostBody.WellScoped M.fields M.initLocals M.body ∧
  M.ret.WellScoped M.fields (PostBody.localsAfter M.initLocals M.body)
def PostLoop.DisjointWellScoped (M : PostLoop) : Prop :=
  DisjointNames M.fields M.initLocals ∧
  PostBody.DisjointWellScoped M.fields M.initLocals M.body ∧
  M.ret.WellScoped M.fields (PostBody.localsAfter M.initLocals M.body)
theorem PostBody.disjoint_implies_wellScoped (fields : List Name) :
    ∀ (locals : List Name) (stmts : List PostStmt),
      PostBody.DisjointWellScoped fields locals stmts → PostBody.WellScoped fields locals stmts
  | _, [], _ => trivial
  | locals, .letLocal x _ :: rest, ⟨_, hrhs, hrest⟩ =>
      ⟨hrhs, PostBody.disjoint_implies_wellScoped fields (x :: locals) rest hrest⟩
  | locals, .assignDotPrime _ _ :: rest, ⟨hf, hrhs, hrest⟩ =>
      ⟨hf, hrhs, PostBody.disjoint_implies_wellScoped fields locals rest hrest⟩
theorem PostLoop.disjoint_implies_wellScoped (M : PostLoop) (h : M.DisjointWellScoped) :
    M.WellScoped :=
  ⟨PostBody.disjoint_implies_wellScoped M.fields M.initLocals M.body h.2.1, h.2.2⟩

/-! ## Section 4: Codemod (`codemodLoop`), Inverse (`uncodemodLoop`), and Exact Bijection -/
def codemodExpr (fields : List Name) : PreExpr → PostExpr
  | .lit v     => .lit v
  | .bare x    => if x ∈ fields then .dotField x else .localVar x
  | .add e1 e2 => .add (codemodExpr fields e1) (codemodExpr fields e2)
  | .sub e1 e2 => .sub (codemodExpr fields e1) (codemodExpr fields e2)
def codemodStmt (fields : List Name) : PreStmt → PostStmt
  | .letLocal x rhs    => .letLocal x (codemodExpr fields rhs)
  | .assignPrime f rhs => .assignDotPrime f (codemodExpr fields rhs)
def codemodBody (fields : List Name) : List PreStmt → List PostStmt
  | [] => [] | s :: ss => codemodStmt fields s :: codemodBody fields ss
def codemodLoop (L : PreLoop) : PostLoop :=
  ⟨L.fields, L.initLocals, codemodBody L.fields L.body, codemodExpr L.fields L.ret⟩
def uncodemodExpr : PostExpr → PreExpr
  | .lit v => .lit v | .localVar x => .bare x | .dotField f => .bare f
  | .add e1 e2 => .add (uncodemodExpr e1) (uncodemodExpr e2)
  | .sub e1 e2 => .sub (uncodemodExpr e1) (uncodemodExpr e2)
def uncodemodStmt : PostStmt → PreStmt
  | .letLocal x rhs => .letLocal x (uncodemodExpr rhs)
  | .assignDotPrime f rhs => .assignPrime f (uncodemodExpr rhs)
def uncodemodBody : List PostStmt → List PreStmt
  | [] => [] | s :: ss => uncodemodStmt s :: uncodemodBody ss
def uncodemodLoop (M : PostLoop) : PreLoop :=
  ⟨M.fields, M.initLocals, uncodemodBody M.body, uncodemodExpr M.ret⟩
theorem localsAfter_codemodBody (fields : List Name) :
    ∀ (locals : List Name) (stmts : List PreStmt),
      PostBody.localsAfter locals (codemodBody fields stmts) = PreBody.localsAfter locals stmts
  | _, [] => rfl
  | locals, .letLocal x _ :: rest => localsAfter_codemodBody fields (x :: locals) rest
  | locals, .assignPrime _ _ :: rest => localsAfter_codemodBody fields locals rest
theorem localsAfter_uncodemodBody :
    ∀ (locals : List Name) (stmts : List PostStmt),
      PreBody.localsAfter locals (uncodemodBody stmts) = PostBody.localsAfter locals stmts
  | _, [] => rfl
  | locals, .letLocal x _ :: rest => localsAfter_uncodemodBody (x :: locals) rest
  | locals, .assignDotPrime _ _ :: rest => localsAfter_uncodemodBody locals rest
theorem disjoint_cons_of_not_mem {fields locals : List Name} {x : Name}
    (hdisj : DisjointNames fields locals) (hnot : x ∉ fields) :
    DisjointNames fields (x :: locals) := by
  intro y hy hmem
  rcases List.mem_cons.mp hmem with rfl | hmem'
  · exact hnot hy
  · exact hdisj y hy hmem'
theorem codemodExpr_wellScoped {fields locals : List Name} (e : PreExpr)
    (he : e.WellScoped fields locals) : (codemodExpr fields e).WellScoped fields locals := by
  induction e with
  | lit _ => trivial
  | bare x =>
      simp only [codemodExpr]
      by_cases hxf : x ∈ fields
      · simp [hxf, PostExpr.WellScoped]
      · simp only [hxf, ↓reduceIte, PostExpr.WellScoped]
        rcases he with h | h
        · exact False.elim (hxf h)
        · exact h
  | add _ _ ih1 ih2 => exact ⟨ih1 he.1, ih2 he.2⟩
  | sub _ _ ih1 ih2 => exact ⟨ih1 he.1, ih2 he.2⟩
theorem codemodBody_disjointWellScoped (fields : List Name) :
    ∀ (locals : List Name) (stmts : List PreStmt),
      PreBody.WellScoped fields locals stmts →
      PostBody.DisjointWellScoped fields locals (codemodBody fields stmts)
  | _, [], _ => trivial
  | locals, .letLocal x rhs :: rest, ⟨hxf, hrhs, hrest⟩ =>
      ⟨hxf, codemodExpr_wellScoped rhs hrhs,
       codemodBody_disjointWellScoped fields (x :: locals) rest hrest⟩
  | locals, .assignPrime _ rhs :: rest, ⟨hf, hrhs, hrest⟩ =>
      ⟨hf, codemodExpr_wellScoped rhs hrhs,
       codemodBody_disjointWellScoped fields locals rest hrest⟩
theorem codemodLoop_preserves_valid (L : PreLoop) (hL : L.Valid) :
    (codemodLoop L).DisjointWellScoped := by
  rcases hL with ⟨hdisj, hbody, hret⟩
  refine ⟨hdisj, codemodBody_disjointWellScoped L.fields L.initLocals L.body hbody, ?_⟩
  simp only [codemodLoop, localsAfter_codemodBody]
  exact codemodExpr_wellScoped L.ret hret
theorem uncodemodExpr_wellScoped {fields locals : List Name} (e : PostExpr)
    (he : e.WellScoped fields locals) : (uncodemodExpr e).WellScoped fields locals := by
  induction e with
  | lit _ => trivial
  | localVar _ => exact Or.inr he
  | dotField _ => exact Or.inl he
  | add _ _ ih1 ih2 => exact ⟨ih1 he.1, ih2 he.2⟩
  | sub _ _ ih1 ih2 => exact ⟨ih1 he.1, ih2 he.2⟩
theorem uncodemodBody_wellScoped (fields : List Name) :
    ∀ (locals : List Name) (stmts : List PostStmt),
      PostBody.DisjointWellScoped fields locals stmts →
      PreBody.WellScoped fields locals (uncodemodBody stmts)
  | _, [], _ => trivial
  | locals, .letLocal x rhs :: rest, ⟨hxf, hrhs, hrest⟩ =>
      ⟨hxf, uncodemodExpr_wellScoped rhs hrhs,
       uncodemodBody_wellScoped fields (x :: locals) rest hrest⟩
  | locals, .assignDotPrime _ rhs :: rest, ⟨hf, hrhs, hrest⟩ =>
      ⟨hf, uncodemodExpr_wellScoped rhs hrhs,
       uncodemodBody_wellScoped fields locals rest hrest⟩
theorem uncodemodLoop_preserves_valid (M : PostLoop) (hM : M.DisjointWellScoped) :
    (uncodemodLoop M).Valid := by
  rcases hM with ⟨hdisj, hbody, hret⟩
  refine ⟨hdisj, uncodemodBody_wellScoped M.fields M.initLocals M.body hbody, ?_⟩
  simp only [uncodemodLoop, localsAfter_uncodemodBody]
  exact uncodemodExpr_wellScoped M.ret hret
theorem uncodemodExpr_codemodExpr (fields : List Name) (e : PreExpr) :
    uncodemodExpr (codemodExpr fields e) = e := by
  induction e with
  | lit _ => rfl
  | bare x => by_cases h : x ∈ fields <;> simp [codemodExpr, uncodemodExpr, h]
  | add _ _ ih1 ih2 => simp [codemodExpr, uncodemodExpr, ih1, ih2]
  | sub _ _ ih1 ih2 => simp [codemodExpr, uncodemodExpr, ih1, ih2]
theorem uncodemodBody_codemodBody (fields : List Name) :
    ∀ stmts : List PreStmt, uncodemodBody (codemodBody fields stmts) = stmts
  | [] => rfl
  | .letLocal _ _ :: rest => by
      simp [codemodBody, codemodStmt, uncodemodBody, uncodemodStmt,
            uncodemodExpr_codemodExpr, uncodemodBody_codemodBody fields rest]
  | .assignPrime _ _ :: rest => by
      simp [codemodBody, codemodStmt, uncodemodBody, uncodemodStmt,
            uncodemodExpr_codemodExpr, uncodemodBody_codemodBody fields rest]
theorem uncodemodLoop_codemodLoop (L : PreLoop) : uncodemodLoop (codemodLoop L) = L := by
  cases L
  simp [codemodLoop, uncodemodLoop, uncodemodBody_codemodBody, uncodemodExpr_codemodExpr]
theorem codemodExpr_uncodemodExpr {fields locals : List Name}
    (hdisj : DisjointNames fields locals) (e : PostExpr) (he : e.WellScoped fields locals) :
    codemodExpr fields (uncodemodExpr e) = e := by
  induction e with
  | lit _ => rfl
  | localVar x =>
      have hnot : x ∉ fields := fun hxf => hdisj x hxf he
      simp [uncodemodExpr, codemodExpr, hnot]
  | dotField f =>
      have hf : f ∈ fields := he
      simp [uncodemodExpr, codemodExpr, hf]
  | add _ _ ih1 ih2 => simp [uncodemodExpr, codemodExpr, ih1 he.1, ih2 he.2]
  | sub _ _ ih1 ih2 => simp [uncodemodExpr, codemodExpr, ih1 he.1, ih2 he.2]
theorem codemodBody_uncodemodBody (fields : List Name) :
    ∀ (locals : List Name) (stmts : List PostStmt),
      DisjointNames fields locals →
      PostBody.DisjointWellScoped fields locals stmts →
      codemodBody fields (uncodemodBody stmts) = stmts ∧
      DisjointNames fields (PostBody.localsAfter locals stmts)
  | locals, [], hdisj, _ => ⟨rfl, hdisj⟩
  | locals, .letLocal x rhs :: rest, hdisj, ⟨hxf, hrhs, hrest⟩ => by
      have ⟨hbody, hdisjEnd⟩ := codemodBody_uncodemodBody fields (x :: locals) rest
        (disjoint_cons_of_not_mem hdisj hxf) hrest
      exact ⟨by simp [uncodemodBody, uncodemodStmt, codemodBody, codemodStmt,
                      codemodExpr_uncodemodExpr hdisj rhs hrhs, hbody], hdisjEnd⟩
  | locals, .assignDotPrime _ rhs :: rest, hdisj, ⟨_, hrhs, hrest⟩ => by
      have ⟨hbody, hdisjEnd⟩ := codemodBody_uncodemodBody fields locals rest hdisj hrest
      exact ⟨by simp [uncodemodBody, uncodemodStmt, codemodBody, codemodStmt,
                      codemodExpr_uncodemodExpr hdisj rhs hrhs, hbody], hdisjEnd⟩
theorem codemodLoop_uncodemodLoop (M : PostLoop) (hM : M.DisjointWellScoped) :
    codemodLoop (uncodemodLoop M) = M := by
  rcases hM with ⟨hdisj, hbody, hret⟩
  have ⟨hbEq, hdisjEnd⟩ := codemodBody_uncodemodBody M.fields M.initLocals M.body hdisj hbody
  have hrEq := codemodExpr_uncodemodExpr hdisjEnd M.ret hret
  cases M; simp only [uncodemodLoop, codemodLoop] at hbEq hrEq ⊢; rw [hbEq, hrEq]
structure LoopBijection (α β : Type) where
  toFun     : α → β
  invFun    : β → α
  left_inv  : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b
abbrev ValidPreLoop := { L : PreLoop // L.Valid }
abbrev DisjointPostLoop := { M : PostLoop // M.DisjointWellScoped }
def v091CodemodBijection : LoopBijection ValidPreLoop DisjointPostLoop where
  toFun     := fun ⟨L, hL⟩ => ⟨codemodLoop L, codemodLoop_preserves_valid L hL⟩
  invFun    := fun ⟨M, hM⟩ => ⟨uncodemodLoop M, uncodemodLoop_preserves_valid M hM⟩
  left_inv  := fun ⟨L, _⟩ => Subtype.ext (uncodemodLoop_codemodLoop L)
  right_inv := fun ⟨M, hM⟩ => Subtype.ext (codemodLoop_uncodemodLoop M hM)
theorem v091Codemod_bijective :
    Function.Injective v091CodemodBijection.toFun ∧
    Function.Surjective v091CodemodBijection.toFun :=
  ⟨fun _ _ h => by simpa [v091CodemodBijection.left_inv] using congrArg v091CodemodBijection.invFun h,
   fun b => ⟨v091CodemodBijection.invFun b, v091CodemodBijection.right_inv b⟩⟩
theorem v091_strictly_extends_preFlip :
    ∃ M : PostLoop, M.WellScoped ∧ ¬ M.DisjointWellScoped := by
  refine ⟨⟨[0], [0], [.assignDotPrime 0 (.add (.dotField 0) (.localVar 0))], .dotField 0⟩, ?_, ?_⟩
  · simp [PostLoop.WellScoped, PostBody.WellScoped, PostExpr.WellScoped]
  · intro ⟨hdisj, _, _⟩; exact hdisj 0 (by simp) (by simp)

/-! ## Section 5: Operational Semantics, Codemod Soundness & Multi-Iteration Parity -/
def evalPreExpr (env : LoopEnv) : PreExpr → Option Val
  | .lit v => some v | .bare x => resolveLegacy env x
  | .add e1 e2 => do let v1 ← evalPreExpr env e1; let v2 ← evalPreExpr env e2; some (v1 + v2)
  | .sub e1 e2 => do let v1 ← evalPreExpr env e1; let v2 ← evalPreExpr env e2; some (v1 - v2)
def evalPostExpr (env : LoopEnv) : PostExpr → Option Val
  | .lit v => some v | .localVar x => resolveV091 env .localVar x
  | .dotField f => resolveV091 env .dotField f
  | .add e1 e2 => do let v1 ← evalPostExpr env e1; let v2 ← evalPostExpr env e2; some (v1 + v2)
  | .sub e1 e2 => do let v1 ← evalPostExpr env e1; let v2 ← evalPostExpr env e2; some (v1 - v2)
def execPreBody (env : LoopEnv) : List PreStmt → Option LoopEnv
  | [] => some env
  | .letLocal x rhs :: rest => do let v ← evalPreExpr env rhs; execPreBody (env.setLocal x v) rest
  | .assignPrime f rhs :: rest => do let v ← evalPreExpr env rhs; execPreBody (env.setNext f v) rest
def execPostBody (env : LoopEnv) : List PostStmt → Option LoopEnv
  | [] => some env
  | .letLocal x rhs :: rest => do let v ← evalPostExpr env rhs; execPostBody (env.setLocal x v) rest
  | .assignDotPrime f rhs :: rest => do let v ← evalPostExpr env rhs; execPostBody (env.setNext f v) rest
def runPreLoop : Nat → PreLoop → LoopEnv → Option Val
  | 0, L, env => evalPreExpr env L.ret
  | n + 1, L, env => do let env' ← execPreBody env L.body; runPreLoop n L (env'.commitStep env.locals)
def runPostLoop : Nat → PostLoop → LoopEnv → Option Val
  | 0, M, env => evalPostExpr env M.ret
  | n + 1, M, env => do let env' ← execPostBody env M.body; runPostLoop n M (env'.commitStep env.locals)
structure EnvHygiene (fields : List Name) (env : LoopEnv) : Prop where
  localsNoFields : ∀ f, f ∈ fields → env.locals f = none
  fieldsOnlyDecl : ∀ x, x ∉ fields → env.fields x = none
  nextsOnlyDecl  : ∀ x, x ∉ fields → env.nexts x = none
theorem EnvHygiene.setLocal {fields : List Name} {env : LoopEnv}
    (h : EnvHygiene fields env) {x : Name} (hnot : x ∉ fields) (v : Val) :
    EnvHygiene fields (env.setLocal x v) where
  localsNoFields := fun f hf => by
    have hne : f ≠ x := fun heq => hnot (heq ▸ hf)
    simp [LoopEnv.setLocal, Store.set_ne env.locals hne v, h.localsNoFields f hf]
  fieldsOnlyDecl := h.fieldsOnlyDecl
  nextsOnlyDecl  := h.nextsOnlyDecl
theorem EnvHygiene.setNext {fields : List Name} {env : LoopEnv}
    (h : EnvHygiene fields env) {f : Name} (hf : f ∈ fields) (v : Val) :
    EnvHygiene fields (env.setNext f v) where
  localsNoFields := h.localsNoFields
  fieldsOnlyDecl := h.fieldsOnlyDecl
  nextsOnlyDecl  := fun x hx => by
    have hne : x ≠ f := fun heq => hx (heq ▸ hf)
    simp [LoopEnv.setNext, Store.set_ne env.nexts hne v, h.nextsOnlyDecl x hx]
theorem EnvHygiene.commitStep {fields : List Name} {outerLocals : Store} {env : LoopEnv}
    (hOuter : ∀ f, f ∈ fields → outerLocals f = none) (h : EnvHygiene fields env) :
    EnvHygiene fields (env.commitStep outerLocals) where
  localsNoFields := hOuter
  fieldsOnlyDecl := fun x hx => by
    simp [LoopEnv.commitStep, Store.merge, h.nextsOnlyDecl x hx, h.fieldsOnlyDecl x hx]
  nextsOnlyDecl  := fun _ _ => rfl
theorem evalPostExpr_codemod {fields : List Name} {env : LoopEnv}
    (h : EnvHygiene fields env) (e : PreExpr) :
    evalPostExpr env (codemodExpr fields e) = evalPreExpr env e := by
  induction e with
  | lit _ => rfl
  | bare x =>
      by_cases hxf : x ∈ fields
      · simp [codemodExpr, evalPostExpr, evalPreExpr, resolveV091, resolveLegacy, hxf,
              h.localsNoFields x hxf]
      · simp only [codemodExpr, hxf, ↓reduceIte, evalPostExpr, evalPreExpr, resolveV091, resolveLegacy]
        cases env.locals x with
        | none => exact (h.fieldsOnlyDecl x hxf).symm
        | some _ => rfl
  | add _ _ ih1 ih2 => simp [codemodExpr, evalPostExpr, evalPreExpr, ih1, ih2]
  | sub _ _ ih1 ih2 => simp [codemodExpr, evalPostExpr, evalPreExpr, ih1, ih2]
theorem execPostBody_codemod (fields : List Name) :
    ∀ (locals : List Name) (stmts : List PreStmt) (env : LoopEnv),
      PreBody.WellScoped fields locals stmts → EnvHygiene fields env →
      execPostBody env (codemodBody fields stmts) = execPreBody env stmts ∧
      ∀ env', execPreBody env stmts = some env' → EnvHygiene fields env'
  | _, [], env, _, hEnv => ⟨rfl, fun _ hEq => by cases hEq; exact hEnv⟩
  | locals, .letLocal x rhs :: rest, env, ⟨hxf, _, hrest⟩, hEnv => by
      simp only [codemodBody, codemodStmt, execPostBody, execPreBody, evalPostExpr_codemod hEnv rhs]
      cases evalPreExpr env rhs with
      | none => exact ⟨rfl, fun _ h => by cases h⟩
      | some v => exact execPostBody_codemod fields (x :: locals) rest (env.setLocal x v)
                    hrest (hEnv.setLocal hxf v)
  | locals, .assignPrime f rhs :: rest, env, ⟨hf, _, hrest⟩, hEnv => by
      simp only [codemodBody, codemodStmt, execPostBody, execPreBody, evalPostExpr_codemod hEnv rhs]
      cases evalPreExpr env rhs with
      | none => exact ⟨rfl, fun _ h => by cases h⟩
      | some v => exact execPostBody_codemod fields locals rest (env.setNext f v)
                    hrest (hEnv.setNext hf v)
theorem runPostLoop_codemod (L : PreLoop) (hL : L.Valid) :
    ∀ (n : Nat) (env : LoopEnv), EnvHygiene L.fields env →
      runPostLoop n (codemodLoop L) env = runPreLoop n L env
  | 0, env, hEnv => evalPostExpr_codemod hEnv L.ret
  | n + 1, env, hEnv => by
      have ⟨hBodyEq, hBodyHyg⟩ := execPostBody_codemod L.fields L.initLocals L.body env hL.2.1 hEnv
      simp only [runPostLoop, runPreLoop, codemodLoop, hBodyEq]
      cases hStep : execPreBody env L.body with
      | none => rfl
      | some env' =>
          exact runPostLoop_codemod L hL n (env'.commitStep env.locals)
            ((hBodyHyg env' hStep).commitStep hEnv.localsNoFields)

/-! ## Section 6: Executable Witnesses (`rfl`) -/
private def samplePreLoop : PreLoop :=
  ⟨[0], [1], [.letLocal 2 (.add (.bare 0) (.bare 1)), .assignPrime 0 (.bare 2)], .bare 0⟩
private def samplePostLoop : PostLoop :=
  ⟨[0], [1], [.letLocal 2 (.add (.dotField 0) (.localVar 1)), .assignDotPrime 0 (.localVar 2)], .dotField 0⟩
private def sampleEnv : LoopEnv := (LoopEnv.empty.setField 0 10).setLocal 1 3
theorem witness_codemod_exact : codemodLoop samplePreLoop = samplePostLoop := rfl
theorem witness_roundtrip_exact : uncodemodLoop (codemodLoop samplePreLoop) = samplePreLoop := rfl
theorem witness_run_3_steps_parity :
    runPostLoop 3 samplePostLoop sampleEnv = some 19 ∧
    runPreLoop 3 samplePreLoop sampleEnv = some 19 := ⟨rfl, rfl⟩

end ZedVerify.W101.V091DotFieldUnambiguity
