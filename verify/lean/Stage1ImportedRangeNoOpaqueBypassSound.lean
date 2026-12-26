/-
  Stage1ImportedRangeNoOpaqueBypassSound.lean
  CLAUDE S61: Cross-Module Imported Function/Constant Range Soundness (Zero Opaque Bypass).

  Zero-trust Lean 4.36 formalization (pure Lean 4 core + Init, zero external imports):
    1. Closed integer refinement range domain `IntRange` (`int[lo..=hi]`), subtyping,
       interval arithmetic (`add`, `sub`, `neg`), and lattice join (`join`).
    2. Multi-module range environments (`MultiModuleEnv`) mapping imported constants and
       imported functions to optional declared/proven ranges (`Option IntRange`), where
       missing or unannotated symbols fail closed (`none`), with linking compositionality.
    3. Guard narrowing (`lt`, `le`, `ge`, `gt`, `eq`, `ne`), local environment narrowing,
       and fail-closed abstract expression evaluation (`evalRange`).
    4. Strict zero-bypass range checker (`checkRangeStrict`) and array-bounds checker
       (`checkArrReadStrict`), proving every statically accepted array read is in-bounds.
    5. Negative-control counterexamples modeling the legacy `is_imp_opaque` bypass
       (`static_range_check.zed` / `static_range_check_env.zed`) causing runtime OOB reads
       that `checkArrReadStrict` rejects, plus a positive verified cross-module witness.
-/

namespace Stage1ImportedRangeNoOpaqueBypassSound

/-! ## 1. Closed Integer Ranges `int[lo..=hi]` and Interval Algebra -/

structure IntRange where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

namespace IntRange

def singleton (k : Int) : IntRange := ⟨k, k⟩
def mem (r : IntRange) (x : Int) : Prop := r.lo ≤ x ∧ x ≤ r.hi
def SubRange (r1 r2 : IntRange) : Prop := r2.lo ≤ r1.lo ∧ r1.hi ≤ r2.hi
def subRangeBool (r1 r2 : IntRange) : Bool := decide (r2.lo ≤ r1.lo) && decide (r1.hi ≤ r2.hi)
def add (r1 r2 : IntRange) : IntRange := ⟨r1.lo + r2.lo, r1.hi + r2.hi⟩
def sub (r1 r2 : IntRange) : IntRange := ⟨r1.lo - r2.hi, r1.hi - r2.lo⟩
def neg (r : IntRange) : IntRange := ⟨-r.hi, -r.lo⟩
def join (r1 r2 : IntRange) : IntRange := ⟨min r1.lo r2.lo, max r1.hi r2.hi⟩

/-- Theorem 1: Range subtyping is reflexive. -/
theorem subRange_refl (r : IntRange) : SubRange r r :=
  ⟨Int.le_refl r.lo, Int.le_refl r.hi⟩

/-- Theorem 2: Range subtyping is transitive. -/
theorem subRange_trans {r1 r2 r3 : IntRange}
    (h12 : SubRange r1 r2) (h23 : SubRange r2 r3) : SubRange r1 r3 :=
  ⟨Int.le_trans h23.1 h12.1, Int.le_trans h12.2 h23.2⟩

/-- Theorem 3: Boolean `subRangeBool` reflects propositional `SubRange`. -/
theorem subRangeBool_iff (r1 r2 : IntRange) :
    subRangeBool r1 r2 = true ↔ SubRange r1 r2 := by
  simp only [subRangeBool, SubRange, Bool.and_eq_true, decide_eq_true_eq]

/-- Theorem 4: Semantic subsumption soundness for `SubRange`. -/
theorem subRange_sound {r1 r2 : IntRange} {x : Int}
    (hsub : SubRange r1 r2) (hx : r1.mem x) : r2.mem x :=
  ⟨Int.le_trans hsub.1 hx.1, Int.le_trans hx.2 hsub.2⟩

/-- Theorem 5: Interval addition is sound. -/
theorem addRange_sound {r1 r2 : IntRange} {x y : Int}
    (hx : r1.mem x) (hy : r2.mem y) : (r1.add r2).mem (x + y) :=
  ⟨Int.add_le_add hx.1 hy.1, Int.add_le_add hx.2 hy.2⟩

/-- Theorem 6: Interval subtraction is sound. -/
theorem subRange_arith_sound {r1 r2 : IntRange} {x y : Int}
    (hx : r1.mem x) (hy : r2.mem y) : (r1.sub r2).mem (x - y) := by
  simp only [sub, mem] at hx hy ⊢; omega

/-- Theorem 7: Interval negation is sound. -/
theorem negRange_sound {r : IntRange} {x : Int}
    (hx : r.mem x) : r.neg.mem (-x) := by
  simp only [neg, mem] at hx ⊢; omega

/-- Theorem 8: Left membership soundness for interval join. -/
theorem joinRange_sound_left {r1 r2 : IntRange} {x : Int}
    (hx : r1.mem x) : (r1.join r2).mem x :=
  ⟨Int.le_trans (Int.min_le_left r1.lo r2.lo) hx.1,
   Int.le_trans hx.2 (Int.le_max_left r1.hi r2.hi)⟩

/-- Theorem 9: Right membership soundness for interval join. -/
theorem joinRange_sound_right {r1 r2 : IntRange} {y : Int}
    (hy : r2.mem y) : (r1.join r2).mem y :=
  ⟨Int.le_trans (Int.min_le_right r1.lo r2.lo) hy.1,
   Int.le_trans hy.2 (Int.le_max_right r1.hi r2.hi)⟩

/-- Theorem 10: Interval join is the least upper bound with respect to `SubRange`. -/
theorem joinRange_lub (r1 r2 t : IntRange) :
    SubRange (r1.join r2) t ↔ SubRange r1 t ∧ SubRange r2 t := by
  simp only [join, SubRange]
  constructor
  · rintro ⟨hlo, hhi⟩
    exact ⟨⟨Int.le_trans hlo (Int.min_le_left _ _), Int.le_trans (Int.le_max_left _ _) hhi⟩,
           ⟨Int.le_trans hlo (Int.min_le_right _ _), Int.le_trans (Int.le_max_right _ _) hhi⟩⟩
  · rintro ⟨⟨hlo1, hhi1⟩, ⟨hlo2, hhi2⟩⟩
    exact ⟨Int.le_min.mpr ⟨hlo1, hlo2⟩, Int.max_le.mpr ⟨hhi1, hhi2⟩⟩

end IntRange

/-! ## 2. Multi-Module Range Environments & Fail-Closed Cross-Module Lookup -/

abbrev ModuleId := Nat
abbrev SymId := Nat
abbrev VarId := Nat

structure ConstRangeSig where
  sym : SymId
  range : Option IntRange
  deriving DecidableEq, Repr

structure FnRangeSig where
  sym : SymId
  paramRange : Option IntRange
  retRange : Option IntRange
  deriving DecidableEq, Repr

structure ModuleRangeInterface where
  modId : ModuleId
  consts : List ConstRangeSig
  fns : List FnRangeSig
  deriving DecidableEq, Repr

abbrev MultiModuleEnv := List ModuleRangeInterface

structure RuntimeModules where
  evalConst : ModuleId → SymId → Int
  evalFn : ModuleId → SymId → Int → Int

def lookupModule : MultiModuleEnv → ModuleId → Option ModuleRangeInterface
  | [], _ => none
  | m :: rest, mid => if m.modId == mid then some m else lookupModule rest mid

def lookupConstInList : List ConstRangeSig → SymId → Option ConstRangeSig
  | [], _ => none
  | c :: rest, sid => if c.sym == sid then some c else lookupConstInList rest sid

def lookupFnInList : List FnRangeSig → SymId → Option FnRangeSig
  | [], _ => none
  | f :: rest, sid => if f.sym == sid then some f else lookupFnInList rest sid

def lookupConstRange (mm : MultiModuleEnv) (mid : ModuleId) (sid : SymId) : Option IntRange :=
  match lookupModule mm mid with
  | none => none
  | some m => match lookupConstInList m.consts sid with | none => none | some cs => cs.range

def lookupFnSig (mm : MultiModuleEnv) (mid : ModuleId) (sid : SymId) : Option FnRangeSig :=
  match lookupModule mm mid with | none => none | some m => lookupFnInList m.fns sid

def paramAdmissible (paramRange : Option IntRange) (v : Int) : Prop :=
  match paramRange with | none => True | some p => p.mem v

def ModuleSound (m : ModuleRangeInterface) (ρ : RuntimeModules) : Prop :=
  (∀ sid cs r, lookupConstInList m.consts sid = some cs →
    cs.range = some r → r.mem (ρ.evalConst m.modId sid)) ∧
  (∀ sid fs r v, lookupFnInList m.fns sid = some fs →
    fs.retRange = some r → paramAdmissible fs.paramRange v →
    r.mem (ρ.evalFn m.modId sid v))

def MultiModuleSound (mm : MultiModuleEnv) (ρ : RuntimeModules) : Prop :=
  ∀ m, m ∈ mm → ModuleSound m ρ

def mergeModules (mm1 mm2 : MultiModuleEnv) : MultiModuleEnv := mm1 ++ mm2

private theorem lookupModule_mem {mm : MultiModuleEnv} {mid : ModuleId} {m : ModuleRangeInterface}
    (h : lookupModule mm mid = some m) : m ∈ mm ∧ m.modId = mid := by
  induction mm with
  | nil => simp [lookupModule] at h
  | cons hd tl ih =>
    simp only [lookupModule] at h
    cases hEq : (hd.modId == mid) with
    | true =>
      simp only [hEq, ite_true, Option.some.injEq] at h
      subst h; exact ⟨List.Mem.head tl, eq_of_beq hEq⟩
    | false =>
      simp only [hEq, Bool.false_eq_true, ite_false] at h
      have ⟨hmem, hmid⟩ := ih h; exact ⟨List.Mem.tail hd hmem, hmid⟩

/-- Theorem 11: Soundness of cross-module constant range lookup. -/
theorem lookupConst_sound {mm : MultiModuleEnv} {ρ : RuntimeModules}
    {mid : ModuleId} {sid : SymId} {r : IntRange}
    (hsound : MultiModuleSound mm ρ) (hlook : lookupConstRange mm mid sid = some r) :
    r.mem (ρ.evalConst mid sid) := by
  unfold lookupConstRange at hlook
  cases hmod : lookupModule mm mid with
  | none => simp [hmod] at hlook
  | some m =>
    simp only [hmod] at hlook
    cases hcs : lookupConstInList m.consts sid with
    | none => simp [hcs] at hlook
    | some cs =>
      simp only [hcs] at hlook
      have ⟨hmem, hmid⟩ := lookupModule_mem hmod
      rw [← hmid]; exact (hsound m hmem).1 sid cs r hcs hlook

/-- Theorem 12: Soundness of cross-module function return range lookup. -/
theorem lookupFn_sound {mm : MultiModuleEnv} {ρ : RuntimeModules}
    {mid : ModuleId} {sid : SymId} {fs : FnRangeSig} {r : IntRange} {v : Int}
    (hsound : MultiModuleSound mm ρ) (hlook : lookupFnSig mm mid sid = some fs)
    (hret : fs.retRange = some r) (harg : paramAdmissible fs.paramRange v) :
    r.mem (ρ.evalFn mid sid v) := by
  unfold lookupFnSig at hlook
  cases hmod : lookupModule mm mid with
  | none => simp [hmod] at hlook
  | some m =>
    simp only [hmod] at hlook
    have ⟨hmem, hmid⟩ := lookupModule_mem hmod
    rw [← hmid]; exact (hsound m hmem).2 sid fs r v hlook hret harg

/-- Theorem 13: Unlisted module or constant (or `none` range) fails closed (`none`). -/
theorem lookupConst_unknown_fails_closed (mm : MultiModuleEnv) (mid : ModuleId) (sid : SymId)
    (hmiss : lookupModule mm mid = none ∨
      ∃ m, lookupModule mm mid = some m ∧
        (lookupConstInList m.consts sid = none ∨
         ∃ cs, lookupConstInList m.consts sid = some cs ∧ cs.range = none)) :
    lookupConstRange mm mid sid = none := by
  unfold lookupConstRange
  rcases hmiss with hnone | ⟨m, hmod, hcnone | ⟨cs, hcs, hrnone⟩⟩
  · simp [hnone]
  · simp [hmod, hcnone]
  · simp [hmod, hcs, hrnone]

/-- Theorem 14: Unlisted module or function fails closed (`none` in `lookupFnSig`). -/
theorem lookupFn_unknown_fails_closed (mm : MultiModuleEnv) (mid : ModuleId) (sid : SymId)
    (hmiss : lookupModule mm mid = none ∨
      ∃ m, lookupModule mm mid = some m ∧ lookupFnInList m.fns sid = none) :
    lookupFnSig mm mid sid = none := by
  unfold lookupFnSig
  rcases hmiss with hnone | ⟨m, hmod, hfnone⟩
  · simp [hnone]
  · simp [hmod, hfnone]

/-- Theorem 15: Linking two sound multi-module environments preserves `MultiModuleSound`. -/
theorem moduleEnv_compose_sound {mm1 mm2 : MultiModuleEnv} {ρ : RuntimeModules}
    (h1 : MultiModuleSound mm1 ρ) (h2 : MultiModuleSound mm2 ρ) :
    MultiModuleSound (mergeModules mm1 mm2) ρ := by
  intro m hm
  rcases List.mem_append.mp hm with hm1 | hm2
  · exact h1 m hm1
  · exact h2 m hm2

/-- Theorem 16: Prepending a module with disjoint `modId` preserves existing lookups. -/
theorem moduleEnv_import_monotone (mNew : ModuleRangeInterface) (mm : MultiModuleEnv)
    (mid : ModuleId) (hne : mNew.modId ≠ mid) :
    lookupModule (mNew :: mm) mid = lookupModule mm mid := by
  simp only [lookupModule, beq_false_of_ne hne, Bool.false_eq_true, ite_false]

/-! ## 3. Guard Narrowing, Local Environments, and Abstract Expression Evaluation -/

inductive Guard where
  | lt (v : VarId) (k : Int) | le (v : VarId) (k : Int) | ge (v : VarId) (k : Int)
  | gt (v : VarId) (k : Int) | eq (v : VarId) (k : Int) | ne (v : VarId) (k : Int)
  deriving DecidableEq, Repr

inductive Expr where
  | lit (k : Int)
  | localVar (v : VarId)
  | impConst (mid : ModuleId) (sid : SymId)
  | impCall (mid : ModuleId) (sid : SymId) (arg : Expr)
  | add (e1 e2 : Expr)
  | sub (e1 e2 : Expr)
  | neg (e : Expr)
  | ite (g : Guard) (thenBranch elseBranch : Expr)
  | elseExpr (base fallback : Expr) (useFallback : Bool)
  deriving DecidableEq, Repr

abbrev LocalValEnv := VarId → Int
abbrev LocalRangeEnv := VarId → Option IntRange

def LocalEnvSound (le : LocalRangeEnv) (σ : LocalValEnv) : Prop :=
  ∀ v r, le v = some r → r.mem (σ v)

def evalGuard (σ : LocalValEnv) : Guard → Bool
  | .lt v k => decide (σ v < k)  | .le v k => decide (σ v ≤ k)
  | .ge v k => decide (σ v ≥ k)  | .gt v k => decide (σ v > k)
  | .eq v k => decide (σ v = k)  | .ne v k => decide (σ v ≠ k)

def evalExpr (ρ : RuntimeModules) (σ : LocalValEnv) : Expr → Int
  | .lit k => k
  | .localVar v => σ v
  | .impConst mid sid => ρ.evalConst mid sid
  | .impCall mid sid arg => ρ.evalFn mid sid (evalExpr ρ σ arg)
  | .add e1 e2 => evalExpr ρ σ e1 + evalExpr ρ σ e2
  | .sub e1 e2 => evalExpr ρ σ e1 - evalExpr ρ σ e2
  | .neg e => -(evalExpr ρ σ e)
  | .ite g t e => if evalGuard σ g then evalExpr ρ σ t else evalExpr ρ σ e
  | .elseExpr base fb useFb => if useFb then evalExpr ρ σ fb else evalExpr ρ σ base

def Guard.var : Guard → VarId
  | .lt v _ | .le v _ | .ge v _ | .gt v _ | .eq v _ | .ne v _ => v

def narrowRange (r : IntRange) (g : Guard) (branch : Bool) : IntRange :=
  match g, branch with
  | .lt _ k, true  => ⟨r.lo, min r.hi (k - 1)⟩ | .lt _ k, false => ⟨max r.lo k, r.hi⟩
  | .le _ k, true  => ⟨r.lo, min r.hi k⟩       | .le _ k, false => ⟨max r.lo (k + 1), r.hi⟩
  | .ge _ k, true  => ⟨max r.lo k, r.hi⟩       | .ge _ k, false => ⟨r.lo, min r.hi (k - 1)⟩
  | .gt _ k, true  => ⟨max r.lo (k + 1), r.hi⟩ | .gt _ k, false => ⟨r.lo, min r.hi k⟩
  | .eq _ k, true  => ⟨max r.lo k, min r.hi k⟩ | .eq _ _, false => r
  | .ne _ _, true  => r                        | .ne _ k, false => ⟨max r.lo k, min r.hi k⟩

def narrowLocalEnv (le : LocalRangeEnv) (g : Guard) (branch : Bool) : LocalRangeEnv :=
  fun v =>
    if v == g.var then
      match le v with
      | some r => some (narrowRange r g branch)
      | none => match g, branch with
        | .eq _ k, true | .ne _ k, false => some (IntRange.singleton k)
        | _, _ => none
    else le v

/-- Theorem 17: Guard narrowing on the true branch is sound. -/
theorem narrowRange_true_sound {r : IntRange} {σ : LocalValEnv} {g : Guard}
    (hr : r.mem (σ g.var)) (hg : evalGuard σ g = true) :
    (narrowRange r g true).mem (σ g.var) := by
  cases g with
  | lt _ _ => simp only [Guard.var, evalGuard, decide_eq_true_eq] at hr hg ⊢; exact ⟨hr.1, Int.le_min.mpr ⟨hr.2, by omega⟩⟩
  | le _ _ => simp only [Guard.var, evalGuard, decide_eq_true_eq] at hr hg ⊢; exact ⟨hr.1, Int.le_min.mpr ⟨hr.2, hg⟩⟩
  | ge _ _ => simp only [Guard.var, evalGuard, decide_eq_true_eq] at hr hg ⊢; exact ⟨Int.max_le.mpr ⟨hr.1, hg⟩, hr.2⟩
  | gt _ _ => simp only [Guard.var, evalGuard, decide_eq_true_eq] at hr hg ⊢; exact ⟨Int.max_le.mpr ⟨hr.1, by omega⟩, hr.2⟩
  | eq _ _ => simp only [Guard.var, evalGuard, decide_eq_true_eq] at hr hg ⊢; exact ⟨Int.max_le.mpr ⟨hr.1, by omega⟩, Int.le_min.mpr ⟨hr.2, by omega⟩⟩
  | ne _ _ => simpa [narrowRange] using hr

/-- Theorem 18: Guard narrowing on the false branch is sound. -/
theorem narrowRange_false_sound {r : IntRange} {σ : LocalValEnv} {g : Guard}
    (hr : r.mem (σ g.var)) (hg : evalGuard σ g = false) :
    (narrowRange r g false).mem (σ g.var) := by
  cases g with
  | lt _ _ => simp only [Guard.var, evalGuard, decide_eq_false_iff_not] at hr hg ⊢; exact ⟨Int.max_le.mpr ⟨hr.1, by omega⟩, hr.2⟩
  | le _ _ => simp only [Guard.var, evalGuard, decide_eq_false_iff_not] at hr hg ⊢; exact ⟨Int.max_le.mpr ⟨hr.1, by omega⟩, hr.2⟩
  | ge _ _ => simp only [Guard.var, evalGuard, decide_eq_false_iff_not] at hr hg ⊢; exact ⟨hr.1, Int.le_min.mpr ⟨hr.2, by omega⟩⟩
  | gt _ _ => simp only [Guard.var, evalGuard, decide_eq_false_iff_not] at hr hg ⊢; exact ⟨hr.1, Int.le_min.mpr ⟨hr.2, by omega⟩⟩
  | eq _ _ => simpa [narrowRange] using hr
  | ne _ _ => simp only [Guard.var, evalGuard, decide_eq_false_iff_not] at hr hg ⊢; exact ⟨Int.max_le.mpr ⟨hr.1, by omega⟩, Int.le_min.mpr ⟨hr.2, by omega⟩⟩

/-- Theorem 19: Narrowing a sound local environment preserves soundness on the active branch. -/
theorem narrowLocalEnv_sound {le : LocalRangeEnv} {σ : LocalValEnv} {g : Guard} {b : Bool}
    (hle : LocalEnvSound le σ) (hg : evalGuard σ g = b) :
    LocalEnvSound (narrowLocalEnv le g b) σ := by
  intro v r hv
  unfold narrowLocalEnv at hv
  cases hEq : (v == g.var) with
  | false => simp only [hEq, Bool.false_eq_true, ite_false] at hv; exact hle v r hv
  | true =>
    simp only [hEq, ite_true] at hv
    have hvEq : v = g.var := eq_of_beq hEq; subst hvEq
    cases hlev : le g.var with
    | some r0 =>
      simp only [hlev, Option.some.injEq] at hv; subst hv
      cases b with
      | true => exact narrowRange_true_sound (hle g.var r0 hlev) hg
      | false => exact narrowRange_false_sound (hle g.var r0 hlev) hg
    | none =>
      simp only [hlev] at hv
      cases g with
      | eq _ k =>
        cases b with
        | true =>
          simp only [Option.some.injEq] at hv; subst hv
          simp only [evalGuard, decide_eq_true_eq] at hg
          simp only [IntRange.singleton, IntRange.mem, Guard.var]; omega
        | false => cases hv
      | ne _ k =>
        cases b with
        | false =>
          simp only [Option.some.injEq] at hv; subst hv
          simp only [evalGuard, decide_eq_false_iff_not] at hg
          simp only [IntRange.singleton, IntRange.mem, Guard.var]; omega
        | true => cases hv
      | lt _ _ | le _ _ | ge _ _ | gt _ _ => cases b <;> cases hv

/-- Fail-closed abstract interval evaluator over cross-module expressions. -/
def evalRange (mm : MultiModuleEnv) (le : LocalRangeEnv) : Expr → Option IntRange
  | .lit k => some (IntRange.singleton k)
  | .localVar v => le v
  | .impConst mid sid => lookupConstRange mm mid sid
  | .impCall mid sid arg =>
    match lookupFnSig mm mid sid with
    | none => none
    | some fs =>
      match fs.paramRange with
      | none => fs.retRange
      | some p =>
        match evalRange mm le arg with
        | none => none
        | some ar => if IntRange.subRangeBool ar p then fs.retRange else none
  | .add e1 e2 =>
    match evalRange mm le e1, evalRange mm le e2 with
    | some r1, some r2 => some (r1.add r2) | _, _ => none
  | .sub e1 e2 =>
    match evalRange mm le e1, evalRange mm le e2 with
    | some r1, some r2 => some (r1.sub r2) | _, _ => none
  | .neg e => match evalRange mm le e with | some r => some r.neg | none => none
  | .ite g t e =>
    match evalRange mm (narrowLocalEnv le g true) t,
          evalRange mm (narrowLocalEnv le g false) e with
    | some rt, some re => some (rt.join re) | _, _ => none
  | .elseExpr base fb _ =>
    match evalRange mm le base, evalRange mm le fb with
    | some rb, some rf => some (rb.join rf) | _, _ => none

/-- Theorem 20: Main Inductive Soundness Theorem for `evalRange`. -/
theorem evalRange_sound {mm : MultiModuleEnv} {ρ : RuntimeModules}
    {le : LocalRangeEnv} {σ : LocalValEnv} {e : Expr} {r : IntRange}
    (hmm : MultiModuleSound mm ρ) (hle : LocalEnvSound le σ)
    (heval : evalRange mm le e = some r) :
    r.mem (evalExpr ρ σ e) := by
  induction e generalizing le r with
  | lit k => simp only [evalRange, Option.some.injEq] at heval; subst heval; exact ⟨Int.le_refl k, Int.le_refl k⟩
  | localVar v => exact hle v r heval
  | impConst _ _ => exact lookupConst_sound hmm heval
  | impCall mid sid arg ih =>
    simp only [evalRange] at heval
    cases hsig : lookupFnSig mm mid sid with
    | none => simp [hsig] at heval
    | some fs =>
      simp only [hsig] at heval
      cases hp : fs.paramRange with
      | none => simp only [hp] at heval; exact lookupFn_sound hmm hsig heval (by rw [hp]; trivial)
      | some p =>
        simp only [hp] at heval
        cases harg : evalRange mm le arg with
        | none => simp [harg] at heval
        | some ar =>
          simp only [harg] at heval
          cases hsub : IntRange.subRangeBool ar p with
          | false => simp [hsub] at heval
          | true =>
            simp only [hsub, ite_true] at heval
            have hpMem := IntRange.subRange_sound ((IntRange.subRangeBool_iff ar p).mp hsub) (ih hle harg)
            exact lookupFn_sound hmm hsig heval (by rw [hp]; exact hpMem)
  | add e1 e2 ih1 ih2 =>
    simp only [evalRange] at heval
    cases h1 : evalRange mm le e1 with
    | none => simp [h1] at heval
    | some r1 =>
      cases h2 : evalRange mm le e2 with
      | none => simp [h1, h2] at heval
      | some r2 => simp only [h1, h2, Option.some.injEq] at heval; subst heval; exact IntRange.addRange_sound (ih1 hle h1) (ih2 hle h2)
  | sub e1 e2 ih1 ih2 =>
    simp only [evalRange] at heval
    cases h1 : evalRange mm le e1 with
    | none => simp [h1] at heval
    | some r1 =>
      cases h2 : evalRange mm le e2 with
      | none => simp [h1, h2] at heval
      | some r2 => simp only [h1, h2, Option.some.injEq] at heval; subst heval; exact IntRange.subRange_arith_sound (ih1 hle h1) (ih2 hle h2)
  | neg e ih =>
    simp only [evalRange] at heval
    cases h1 : evalRange mm le e with
    | none => simp [h1] at heval
    | some r1 => simp only [h1, Option.some.injEq] at heval; subst heval; exact IntRange.negRange_sound (ih hle h1)
  | ite g t e iht ihe =>
    simp only [evalRange] at heval
    cases ht : evalRange mm (narrowLocalEnv le g true) t with
    | none => simp [ht] at heval
    | some rt =>
      cases he : evalRange mm (narrowLocalEnv le g false) e with
      | none => simp [ht, he] at heval
      | some re =>
        simp only [ht, he, Option.some.injEq] at heval; subst heval; simp only [evalExpr]
        cases hg : evalGuard σ g with
        | true => simp only [ite_true]; exact IntRange.joinRange_sound_left (iht (narrowLocalEnv_sound hle hg) ht)
        | false => simp only [Bool.false_eq_true, ite_false]; exact IntRange.joinRange_sound_right (ihe (narrowLocalEnv_sound hle hg) he)
  | elseExpr base fb useFb ihb ihf =>
    simp only [evalRange] at heval
    cases hb : evalRange mm le base with
    | none => simp [hb] at heval
    | some rb =>
      cases hf : evalRange mm le fb with
      | none => simp [hb, hf] at heval
      | some rf =>
        simp only [hb, hf, Option.some.injEq] at heval; subst heval; simp only [evalExpr]
        cases useFb with
        | true => simp only [ite_true]; exact IntRange.joinRange_sound_right (ihf hle hf)
        | false => simp only [Bool.false_eq_true, ite_false]; exact IntRange.joinRange_sound_left (ihb hle hb)

/-- Theorem 21: An imported function call with unverified argument fails closed (`none`). -/
theorem evalRange_impCall_arg_reject (mm : MultiModuleEnv) (le : LocalRangeEnv)
    (mid : ModuleId) (sid : SymId) (arg : Expr) (fs : FnRangeSig) (p : IntRange)
    (hsig : lookupFnSig mm mid sid = some fs) (hp : fs.paramRange = some p)
    (hbad : evalRange mm le arg = none ∨
            ∃ ar, evalRange mm le arg = some ar ∧ IntRange.subRangeBool ar p = false) :
    evalRange mm le (.impCall mid sid arg) = none := by
  simp only [evalRange, hsig, hp]
  rcases hbad with hnone | ⟨ar, har, hfalse⟩
  · simp [hnone]
  · simp [har, hfalse]

/-- Theorem 22: Unknown range on either operand of `add` fails closed (`none`). -/
theorem evalRange_unknown_propagates_add (mm : MultiModuleEnv) (le : LocalRangeEnv) (e1 e2 : Expr)
    (h : evalRange mm le e1 = none ∨ evalRange mm le e2 = none) :
    evalRange mm le (.add e1 e2) = none := by
  simp only [evalRange]
  rcases h with h1 | h2
  · simp [h1]
  · cases evalRange mm le e1 <;> simp [h2]

/-- Theorem 23: Unknown range on either branch of `ite` fails closed (`none`). -/
theorem evalRange_unknown_propagates_ite (mm : MultiModuleEnv) (le : LocalRangeEnv)
    (g : Guard) (t e : Expr)
    (h : evalRange mm (narrowLocalEnv le g true) t = none ∨
         evalRange mm (narrowLocalEnv le g false) e = none) :
    evalRange mm le (.ite g t e) = none := by
  simp only [evalRange]
  rcases h with ht | he
  · simp [ht]
  · cases evalRange mm (narrowLocalEnv le g true) t <;> simp [he]

/-! ## 4. Strict Zero-Bypass Checker & Out-of-Bounds Array Read Prevention -/

/-- Strict S61 zero-bypass range checker: NO `is_imp_opaque` bypass for `none` ranges. -/
def checkRangeStrict (mm : MultiModuleEnv) (le : LocalRangeEnv) (e : Expr) (t : IntRange) : Bool :=
  match evalRange mm le e with
  | some iv => IntRange.subRangeBool iv t
  | none =>
    match e with
    | .ite g tb eb =>
      checkRangeStrict mm (narrowLocalEnv le g true) tb t &&
      checkRangeStrict mm (narrowLocalEnv le g false) eb t
    | .elseExpr base fb _ =>
      checkRangeStrict mm le base t && checkRangeStrict mm le fb t
    | _ => false

inductive ArrReadResult where | ok (val : Int) | oob deriving DecidableEq, Repr

def execArrRead (ρ : RuntimeModules) (σ : LocalValEnv) (arr : List Int) (idx : Expr) :
    ArrReadResult :=
  let i := evalExpr ρ σ idx
  if i < 0 then .oob else match arr[i.toNat]? with | some v => .ok v | none => .oob

def checkArrReadStrict (mm : MultiModuleEnv) (le : LocalRangeEnv) (arrLen : Nat) (idx : Expr) :
    Bool :=
  match arrLen with | 0 => false | n + 1 => checkRangeStrict mm le idx ⟨0, Int.ofNat n⟩

/-- Theorem 24: Core S61 Soundness Theorem — `checkRangeStrict` guarantees runtime
    containment in `t` with zero opaque bypass. -/
theorem checkRangeStrict_sound {mm : MultiModuleEnv} {ρ : RuntimeModules}
    {le : LocalRangeEnv} {σ : LocalValEnv} {e : Expr} {t : IntRange}
    (hmm : MultiModuleSound mm ρ) (hle : LocalEnvSound le σ)
    (hchk : checkRangeStrict mm le e t = true) :
    t.mem (evalExpr ρ σ e) := by
  induction e generalizing le with
  | lit _ | localVar _ | impConst _ _ | impCall _ _ _ | add _ _ | sub _ _ | neg _ =>
    unfold checkRangeStrict at hchk
    split at hchk
    · rename_i iv hev
      exact IntRange.subRange_sound ((IntRange.subRangeBool_iff iv t).mp hchk) (evalRange_sound hmm hle hev)
    · simp at hchk
  | ite g tb eb iht ihe =>
    simp only [checkRangeStrict] at hchk
    cases hev : evalRange mm le (.ite g tb eb) with
    | some iv =>
      simp only [hev] at hchk
      exact IntRange.subRange_sound ((IntRange.subRangeBool_iff iv t).mp hchk) (evalRange_sound hmm hle hev)
    | none =>
      simp only [hev] at hchk
      have ⟨ht, he⟩ := Bool.and_eq_true_iff.mp hchk; simp only [evalExpr]
      cases hg : evalGuard σ g with
      | true => simp only [ite_true]; exact iht (narrowLocalEnv_sound hle hg) ht
      | false => simp only [Bool.false_eq_true, ite_false]; exact ihe (narrowLocalEnv_sound hle hg) he
  | elseExpr base fb useFb ihb ihf =>
    simp only [checkRangeStrict] at hchk
    cases hev : evalRange mm le (.elseExpr base fb useFb) with
    | some iv =>
      simp only [hev] at hchk
      exact IntRange.subRange_sound ((IntRange.subRangeBool_iff iv t).mp hchk) (evalRange_sound hmm hle hev)
    | none =>
      simp only [hev] at hchk
      have ⟨hb, hf⟩ := Bool.and_eq_true_iff.mp hchk; simp only [evalExpr]
      cases useFb with
      | true => simp only [ite_true]; exact ihf hle hf
      | false => simp only [Bool.false_eq_true, ite_false]; exact ihb hle hb

/-- Theorem 25: Monotonicity (subsumption) of `checkRangeStrict`. -/
theorem checkRangeStrict_subsumption {mm : MultiModuleEnv} {le : LocalRangeEnv}
    {e : Expr} {t1 t2 : IntRange}
    (hchk : checkRangeStrict mm le e t1 = true) (hsub : IntRange.SubRange t1 t2) :
    checkRangeStrict mm le e t2 = true := by
  induction e generalizing le with
  | lit _ | localVar _ | impConst _ _ | impCall _ _ _ | add _ _ | sub _ _ | neg _ =>
    unfold checkRangeStrict at hchk ⊢
    split at hchk
    · rename_i iv _
      exact (IntRange.subRangeBool_iff iv t2).mpr
        (IntRange.subRange_trans ((IntRange.subRangeBool_iff iv t1).mp hchk) hsub)
    · simp at hchk
  | ite g tb eb iht ihe =>
    simp only [checkRangeStrict] at hchk ⊢
    cases hev : evalRange mm le (.ite g tb eb) with
    | some iv =>
      simp only [hev] at hchk ⊢
      exact (IntRange.subRangeBool_iff iv t2).mpr
        (IntRange.subRange_trans ((IntRange.subRangeBool_iff iv t1).mp hchk) hsub)
    | none =>
      simp only [hev] at hchk ⊢
      have ⟨ht, he⟩ := Bool.and_eq_true_iff.mp hchk
      exact Bool.and_eq_true_iff.mpr ⟨iht ht, ihe he⟩
  | elseExpr base fb useFb ihb ihf =>
    simp only [checkRangeStrict] at hchk ⊢
    cases hev : evalRange mm le (.elseExpr base fb useFb) with
    | some iv =>
      simp only [hev] at hchk ⊢
      exact (IntRange.subRangeBool_iff iv t2).mpr
        (IntRange.subRange_trans ((IntRange.subRangeBool_iff iv t1).mp hchk) hsub)
    | none =>
      simp only [hev] at hchk ⊢
      have ⟨hb, hf⟩ := Bool.and_eq_true_iff.mp hchk
      exact Bool.and_eq_true_iff.mpr ⟨ihb hb, ihf hf⟩

/-- Theorem 26: Main Array-Safety Theorem — `checkArrReadStrict` prevents OOB reads. -/
theorem checkArrReadStrict_prevents_oob {mm : MultiModuleEnv} {ρ : RuntimeModules}
    {le : LocalRangeEnv} {σ : LocalValEnv} {arr : List Int} {idx : Expr}
    (hmm : MultiModuleSound mm ρ) (hle : LocalEnvSound le σ)
    (hchk : checkArrReadStrict mm le arr.length idx = true) :
    execArrRead ρ σ arr idx ≠ .oob := by
  cases hlen : arr.length with
  | zero => rw [hlen] at hchk; simp [checkArrReadStrict] at hchk
  | succ n =>
    rw [hlen] at hchk; simp only [checkArrReadStrict] at hchk
    have hmem : (IntRange.mk 0 (Int.ofNat n)).mem (evalExpr ρ σ idx) :=
      checkRangeStrict_sound hmm hle hchk
    simp only [IntRange.mem] at hmem
    have hlo : (0 : Int) ≤ evalExpr ρ σ idx := hmem.1
    have hhi : evalExpr ρ σ idx ≤ (n : Int) := hmem.2
    have hnonneg : ¬ (evalExpr ρ σ idx < 0) := by omega
    have hlt : (evalExpr ρ σ idx).toNat < arr.length := by rw [hlen]; omega
    unfold execArrRead
    simp only [hnonneg, ite_false, List.getElem?_eq_getElem hlt]
    intro hcontra; cases hcontra

/-- Theorem 27: `checkArrReadStrict` always rejects reads on empty arrays (`arrLen = 0`). -/
theorem checkArrReadStrict_empty_array_rejected (mm : MultiModuleEnv) (le : LocalRangeEnv)
    (idx : Expr) : checkArrReadStrict mm le 0 idx = false := rfl

/-- Theorem 28: Unknown imported constant (`none`) is rejected by `checkRangeStrict`. -/
theorem checkRangeStrict_impConst_unknown_rejected (mm : MultiModuleEnv) (le : LocalRangeEnv)
    (mid : ModuleId) (sid : SymId) (t : IntRange)
    (hunk : lookupConstRange mm mid sid = none) :
    checkRangeStrict mm le (.impConst mid sid) t = false := by
  simp [checkRangeStrict, evalRange, hunk]

/-- Theorem 29: Unknown imported function return (`none`) is rejected by `checkRangeStrict`. -/
theorem checkRangeStrict_impCall_unknown_rejected (mm : MultiModuleEnv) (le : LocalRangeEnv)
    (mid : ModuleId) (sid : SymId) (arg : Expr) (t : IntRange)
    (hunk : lookupFnSig mm mid sid = none ∨
            ∃ fs, lookupFnSig mm mid sid = some fs ∧ fs.retRange = none) :
    checkRangeStrict mm le (.impCall mid sid arg) t = false := by
  have hev : evalRange mm le (.impCall mid sid arg) = none := by
    simp only [evalRange]
    rcases hunk with hnone | ⟨fs, hsig, hrnone⟩
    · simp [hnone]
    · simp only [hsig]
      cases fs.paramRange with
      | none => exact hrnone
      | some p =>
        cases evalRange mm le arg with
        | none => rfl
        | some ar => cases IntRange.subRangeBool ar p <;> simp [hrnone]
  simp [checkRangeStrict, hev]

/-- Theorem 30: `elseExpr` with unknown imported base is rejected by `checkRangeStrict`. -/
theorem checkRangeStrict_else_unknown_base_rejected (mm : MultiModuleEnv) (le : LocalRangeEnv)
    (mid : ModuleId) (sid : SymId) (fb : Expr) (useFb : Bool) (t : IntRange)
    (hunk : lookupConstRange mm mid sid = none) :
    checkRangeStrict mm le (.elseExpr (.impConst mid sid) fb useFb) t = false := by
  simp [checkRangeStrict, evalRange, hunk]

/-! ## 5. Legacy `is_imp_opaque` Bypass Model & Negative-Control Counterexamples -/

/-- Legacy `is_imp_opaque` taint propagation (`static_range_check_env.zed`). -/
def isImpOpaque (mm : MultiModuleEnv) (le : LocalRangeEnv) : Expr → Bool
  | .lit _ | .localVar _ => false
  | .impConst mid sid => (lookupConstRange mm mid sid).isNone
  | .impCall mid sid arg =>
    match lookupFnSig mm mid sid with
    | none => true | some fs => fs.retRange.isNone || isImpOpaque mm le arg
  | .add e1 e2 | .sub e1 e2 =>
    let lo := isImpOpaque mm le e1; let ro := isImpOpaque mm le e2
    (lo || ro) && (lo || (evalRange mm le e1).isSome) && (ro || (evalRange mm le e2).isSome)
  | .neg e => isImpOpaque mm le e
  | .ite g tb eb =>
    let to := isImpOpaque mm (narrowLocalEnv le g true) tb
    let eo := isImpOpaque mm (narrowLocalEnv le g false) eb
    (to || eo) &&
      (to || (evalRange mm (narrowLocalEnv le g true) tb).isSome) &&
      (eo || (evalRange mm (narrowLocalEnv le g false) eb).isSome)
  | .elseExpr base _ _ => isImpOpaque mm le base

/-- Legacy unsound Stage 1 range checker (`static_range_check.zed:115,131`). -/
def checkRangeLegacyBypass (mm : MultiModuleEnv) (le : LocalRangeEnv) (e : Expr)
    (t : IntRange) : Bool :=
  match evalRange mm le e with
  | some iv => IntRange.subRangeBool iv t
  | none =>
    match e with
    | .ite g tb eb =>
      checkRangeLegacyBypass mm (narrowLocalEnv le g true) tb t &&
      checkRangeLegacyBypass mm (narrowLocalEnv le g false) eb t
    | .elseExpr base fb _ =>
      (match evalRange mm le base with
       | some biv => IntRange.subRangeBool biv t
       | none => isImpOpaque mm le base) &&
      checkRangeLegacyBypass mm le fb t
    | _ => isImpOpaque mm le e

def checkArrReadLegacyBypass (mm : MultiModuleEnv) (le : LocalRangeEnv) (arrLen : Nat)
    (idx : Expr) : Bool :=
  match arrLen with | 0 => false | n + 1 => checkRangeLegacyBypass mm le idx ⟨0, Int.ofNat n⟩

private def sampleMM : MultiModuleEnv :=
  [ { modId := 1
      consts := [ { sym := 0, range := none }, { sym := 1, range := some ⟨0, 1⟩ } ]
      fns := [ { sym := 0, paramRange := none, retRange := none }
             , { sym := 1, paramRange := some ⟨0, 1⟩, retRange := some ⟨0, 2⟩ } ] } ]

private def sampleRuntime : RuntimeModules :=
  { evalConst := fun mid sid =>
      if mid == 1 && sid == 0 then 99 else if mid == 1 && sid == 1 then 1 else 0
    evalFn := fun mid sid x =>
      if mid == 1 && sid == 0 then -1 else if mid == 1 && sid == 1 then x + 1 else 0 }

private def emptyLocalRange : LocalRangeEnv := fun _ => none
private def zeroLocalVal : LocalValEnv := fun _ => 0
private def sampleArr4 : List Int := [10, 20, 30, 40]

private theorem sampleMM_sound : MultiModuleSound sampleMM sampleRuntime := by
  intro m hm; simp only [sampleMM, List.mem_singleton] at hm; subst hm
  constructor
  · intro sid cs r hcs hr; unfold lookupConstInList at hcs
    cases h0 : (0 == sid) with
    | true => simp [h0] at hcs; subst hcs; cases hr
    | false =>
      simp only [h0, Bool.false_eq_true, ite_false, lookupConstInList] at hcs
      cases h1 : (1 == sid) with
      | true =>
        simp only [h1, ite_true, Option.some.injEq] at hcs; subst hcs
        simp only [Option.some.injEq] at hr; subst hr
        have hsid : sid = 1 := (eq_of_beq h1).symm; subst hsid
        simp [sampleRuntime, IntRange.mem]
      | false => simp [h1] at hcs
  · intro sid fs r v hfs hr hadm; unfold lookupFnInList at hfs
    cases h0 : (0 == sid) with
    | true => simp [h0] at hfs; subst hfs; cases hr
    | false =>
      simp only [h0, Bool.false_eq_true, ite_false, lookupFnInList] at hfs
      cases h1 : (1 == sid) with
      | true =>
        simp only [h1, ite_true, Option.some.injEq] at hfs; subst hfs
        simp only [Option.some.injEq] at hr; subst hr
        have hsid : sid = 1 := (eq_of_beq h1).symm; subst hsid
        simp only [paramAdmissible, IntRange.mem] at hadm
        change (0 : Int) ≤ v + 1 ∧ v + 1 ≤ 2; omega
      | false => simp [h1] at hfs

/-- Theorem 31 (Counterexample 1): Legacy `is_imp_opaque` bypass accepts unknown imported
    constant `99`, causing runtime OOB on `sampleArr4`, while `checkArrReadStrict` rejects it. -/
theorem legacy_opaque_bypass_unsound_impConst_oob :
    MultiModuleSound sampleMM sampleRuntime ∧
    checkArrReadLegacyBypass sampleMM emptyLocalRange sampleArr4.length (.impConst 1 0) = true ∧
    execArrRead sampleRuntime zeroLocalVal sampleArr4 (.impConst 1 0) = .oob ∧
    checkArrReadStrict sampleMM emptyLocalRange sampleArr4.length (.impConst 1 0) = false :=
  ⟨sampleMM_sound, by decide, by decide, by decide⟩

/-- Theorem 32 (Counterexample 2): Legacy `is_imp_opaque` bypass accepts unknown imported
    function returning `-1`, causing negative-index OOB, while `checkArrReadStrict` rejects it. -/
theorem legacy_opaque_bypass_unsound_impCall_oob :
    MultiModuleSound sampleMM sampleRuntime ∧
    checkArrReadLegacyBypass sampleMM emptyLocalRange sampleArr4.length
      (.impCall 1 0 (.lit 0)) = true ∧
    execArrRead sampleRuntime zeroLocalVal sampleArr4 (.impCall 1 0 (.lit 0)) = .oob ∧
    checkArrReadStrict sampleMM emptyLocalRange sampleArr4.length
      (.impCall 1 0 (.lit 0)) = false :=
  ⟨sampleMM_sound, by decide, by decide, by decide⟩

/-- Theorem 33 (Counterexample 3): Legacy `is_imp_opaque` arithmetic taint (`impConst + 1`)
    bypasses range checking and causes runtime OOB (`100 ≥ 4`), while strict rejects it. -/
theorem legacy_opaque_bypass_unsound_arith_taint_oob :
    MultiModuleSound sampleMM sampleRuntime ∧
    checkArrReadLegacyBypass sampleMM emptyLocalRange sampleArr4.length
      (.add (.impConst 1 0) (.lit 1)) = true ∧
    execArrRead sampleRuntime zeroLocalVal sampleArr4 (.add (.impConst 1 0) (.lit 1)) = .oob ∧
    checkArrReadStrict sampleMM emptyLocalRange sampleArr4.length
      (.add (.impConst 1 0) (.lit 1)) = false :=
  ⟨sampleMM_sound, by decide, by decide, by decide⟩

/-- Theorem 34 (Counterexample 4): Legacy `is_imp_opaque` bypass on `#else` base accepts
    an OOB base value, while `checkArrReadStrict` rejects it. -/
theorem legacy_opaque_bypass_unsound_else_oob :
    MultiModuleSound sampleMM sampleRuntime ∧
    checkArrReadLegacyBypass sampleMM emptyLocalRange sampleArr4.length
      (.elseExpr (.impConst 1 0) (.lit 0) false) = true ∧
    execArrRead sampleRuntime zeroLocalVal sampleArr4
      (.elseExpr (.impConst 1 0) (.lit 0) false) = .oob ∧
    checkArrReadStrict sampleMM emptyLocalRange sampleArr4.length
      (.elseExpr (.impConst 1 0) (.lit 0) false) = false :=
  ⟨sampleMM_sound, by decide, by decide, by decide⟩

/-- Theorem 35 (Positive Witness): Verified cross-module `impCall 1 1 (impConst 1 1) + 1`
    carries proven range `int[1..=3] ⊆ int[0..=3]`, passes `checkArrReadStrict`, and reads `40`. -/
theorem positive_cross_module_verified_read_safe :
    let e := Expr.add (.impCall 1 1 (.impConst 1 1)) (.lit 1)
    MultiModuleSound sampleMM sampleRuntime ∧
    evalRange sampleMM emptyLocalRange e = some ⟨1, 3⟩ ∧
    checkArrReadStrict sampleMM emptyLocalRange sampleArr4.length e = true ∧
    execArrRead sampleRuntime zeroLocalVal sampleArr4 e = .ok 40 :=
  ⟨sampleMM_sound, by decide, by decide, by decide⟩

end Stage1ImportedRangeNoOpaqueBypassSound
