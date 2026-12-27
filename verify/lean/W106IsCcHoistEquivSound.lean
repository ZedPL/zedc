/-
  Zero-Trust Lean 4 Formal Verification (`w106_50_W106IsCcHoistEquivSound`)
  Repository: ZedPL/zedc (Hoisting Workspace `is_cc` Const-Cache Getter Table)
  Module: verify/lean/W106IsCcHoistEquivSound.lean

  Formalizes and machine-checks semantic equivalence, `any_cc = 0` early-exit
  soundness, and O(F) vs O(F^2) work-bound preservation for hoisting the
  workspace `is_cc` const-cache getter table out of
  `optimize_loop_const_cache_hoist_fn` into
  `optimize_loop_const_cache_hoist_workspace`
  (`zed/selfhost/stage1_driver/ir_opt_pgo_v2_helpers.zed`).

  Pure Lean 4 core + `Init` (zero imports, zero `sorry`, zero `admit`,
  zero `axiom`, zero `#eval`, zero `native_decide`, zero `partial`, zero `unsafe`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/W106IsCcHoistEquivSound.lean
-/

namespace ZedVerify.W106IsCcHoistEquivSound

/-! ## Section 1: IR Model, Const-Cache Getter Predicate & Eligibility Guard -/

inductive IrOp where
  | param | constI64 | call (sym : Nat) (arity : Nat) | callWord (sym : Nat)
  | callIndirect | tailCall | tailCallIndirect | wipe
  | brIf | ret | retWord | rcDrop (arg : Nat) | other
  deriving DecidableEq
structure IrFunc where
  cryptosafe : Bool
  numBlocks : Nat
  ops : List IrOp
  hasSecret : Bool
  hasConstCacheEntry : Bool
  allCallsInCcInit : Bool
  pendingCalls : List Nat
  hoistedCalls : List Nat
  deriving DecidableEq
structure WorkspaceEnv where
  fnCnt : Nat
  deriving DecidableEq
def opAllowedInCcGetter : IrOp → Bool
  | .wipe | .callIndirect | .tailCall | .tailCallIndirect | .retWord => false
  | _ => true
def isCcGetter (_env : WorkspaceEnv) (g : IrFunc) : Bool :=
  !g.cryptosafe && decide (g.numBlocks ≥ 3) && !g.ops.isEmpty &&
  (g.ops.head? != some .param) && !g.hasSecret && g.hasConstCacheEntry &&
  g.allCallsInCcInit && g.ops.all opAllowedInCcGetter
def fnEligible (f : IrFunc) : Bool :=
  !f.cryptosafe && decide (f.numBlocks ≥ 2) && !f.ops.isEmpty
def eligibleCount : List IrFunc → Nat
  | [] => 0
  | f :: rest => (if fnEligible f then 1 else 0) + eligibleCount rest
theorem eligibleCount_le_length : ∀ irs : List IrFunc, eligibleCount irs ≤ irs.length
  | [] => Nat.le_refl 0
  | f :: rest => by
    simp only [eligibleCount, List.length_cons]
    have ih := eligibleCount_le_length rest; cases fnEligible f <;> simp <;> omega
theorem eligibleCount_all_eligible :
    ∀ irs : List IrFunc, (∀ f ∈ irs, fnEligible f = true) → eligibleCount irs = irs.length
  | [], _ => rfl
  | f :: rest, hall => by
    have hf : fnEligible f = true := hall f (by simp)
    have ih := eligibleCount_all_eligible rest (fun g hg => hall g (by simp [hg]))
    simp only [eligibleCount, hf, ↓reduceIte, List.length_cons]; omega

/-! ## Section 2: `is_cc` Table Construction, Lookup & `any_cc` Flag -/
def buildIsCcTable (env : WorkspaceEnv) (irs : List IrFunc) : List Nat :=
  irs.map (fun g => if isCcGetter env g then 1 else 0)
def getIsCc (tbl : List Nat) (sym : Nat) : Nat := tbl.getD sym 0
def anyCc : List Nat → Nat
  | [] => 0
  | x :: xs => x + anyCc xs
theorem buildIsCcTable_length (env : WorkspaceEnv) (irs : List IrFunc) :
    (buildIsCcTable env irs).length = irs.length := by simp [buildIsCcTable]
theorem buildIsCcTable_binary (env : WorkspaceEnv) (irs : List IrFunc) :
    ∀ x ∈ buildIsCcTable env irs, x = 0 ∨ x = 1 := by
  intro x hx; simp only [buildIsCcTable, List.mem_map] at hx
  rcases hx with ⟨g, _, rfl⟩; cases isCcGetter env g <;> simp
theorem anyCc_eq_zero_iff_all_zero : ∀ tbl : List Nat, anyCc tbl = 0 ↔ ∀ x ∈ tbl, x = 0
  | [] => by simp [anyCc]
  | x :: xs => by
    simp only [anyCc, Nat.add_eq_zero_iff, List.mem_cons, forall_eq_or_imp]
    rw [anyCc_eq_zero_iff_all_zero xs]
theorem getIsCc_eq_zero_of_all_zero :
    ∀ (tbl : List Nat), (∀ x ∈ tbl, x = 0) → ∀ sym : Nat, getIsCc tbl sym = 0
  | [], _, _ => by simp [getIsCc]
  | x :: _, hall, 0 => by have hx : x = 0 := hall x (by simp); simp [getIsCc, hx]
  | _ :: xs, hall, sym + 1 => by
    simpa [getIsCc] using getIsCc_eq_zero_of_all_zero xs (fun y hy => hall y (by simp [hy])) sym
theorem anyCc_eq_zero_getIsCc_zero {tbl : List Nat} (h : anyCc tbl = 0) (sym : Nat) :
    getIsCc tbl sym = 0 :=
  getIsCc_eq_zero_of_all_zero tbl ((anyCc_eq_zero_iff_all_zero tbl).mp h) sym
theorem anyCc_eq_zero_iff_no_getter (env : WorkspaceEnv) (irs : List IrFunc) :
    anyCc (buildIsCcTable env irs) = 0 ↔ ∀ g ∈ irs, isCcGetter env g = false := by
  rw [anyCc_eq_zero_iff_all_zero]
  constructor
  · intro hall g hg
    have hzero := hall _ (by simp only [buildIsCcTable, List.mem_map]; exact ⟨g, hg, rfl⟩)
    cases hcc : isCcGetter env g
    · rfl
    · simp [hcc] at hzero
  · intro hno x hx
    simp only [buildIsCcTable, List.mem_map] at hx
    rcases hx with ⟨g, hg, rfl⟩; simp [hno g hg]
theorem anyCc_pos_of_getter {env : WorkspaceEnv} {irs : List IrFunc} {g : IrFunc}
    (hg : g ∈ irs) (hcc : isCcGetter env g = true) : anyCc (buildIsCcTable env irs) > 0 := by
  cases h : anyCc (buildIsCcTable env irs) with
  | zero =>
    have hfalse := (anyCc_eq_zero_iff_no_getter env irs).mp h g hg
    rw [hcc] at hfalse; cases hfalse
  | succ _ => exact Nat.succ_pos _

/-! ## Section 3: Bounded Fixed-Point Hoist State Machine -/
def findPending (env : WorkspaceEnv) (isCc : List Nat) : List Nat → Option Nat
  | [] => none
  | sym :: rest =>
    if decide (sym < env.fnCnt) && decide (getIsCc isCc sym ≠ 0) then some sym
    else findPending env isCc rest
def findCcHoist (env : WorkspaceEnv) (isCc : List Nat) (f : IrFunc) : Option Nat :=
  findPending env isCc f.pendingCalls
def removeFirst (sym : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x == sym then xs else x :: removeFirst sym xs
def applyCcHoist (f : IrFunc) (sym : Nat) : IrFunc :=
  { f with pendingCalls := removeFirst sym f.pendingCalls, hoistedCalls := f.hoistedCalls ++ [sym] }
def hoistLoop (env : WorkspaceEnv) (isCc : List Nat) : Nat → IrFunc → Nat → IrFunc × Nat
  | 0, cur, cnt => (cur, cnt)
  | fuel + 1, cur, cnt =>
    match findCcHoist env isCc cur with
    | none => (cur, cnt)
    | some sym => hoistLoop env isCc fuel (applyCcHoist cur sym) (cnt + 1)
theorem findPending_all_zero (env : WorkspaceEnv) (isCc : List Nat)
    (hz : ∀ sym, getIsCc isCc sym = 0) : ∀ cs : List Nat, findPending env isCc cs = none
  | [] => rfl
  | sym :: rest => by
    simp only [findPending, hz sym, ne_eq, not_true_eq_false, decide_false,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact findPending_all_zero env isCc hz rest
theorem hoistLoop_all_zero (env : WorkspaceEnv) (isCc : List Nat)
    (hz : ∀ sym, getIsCc isCc sym = 0) (fuel : Nat) (cur : IrFunc) (cnt : Nat) :
    hoistLoop env isCc fuel cur cnt = (cur, cnt) := by
  cases fuel with
  | zero => rfl
  | succ _ => simp [hoistLoop, findCcHoist, findPending_all_zero env isCc hz]
theorem findPending_mem {env : WorkspaceEnv} {isCc : List Nat} {sym : Nat} :
    ∀ {cs : List Nat}, findPending env isCc cs = some sym → sym ∈ cs
  | [], h => by simp [findPending] at h
  | x :: rest, h => by
    simp only [findPending] at h; split at h
    · cases h; simp
    · exact List.mem_cons_of_mem x (findPending_mem h)
theorem removeFirst_length_of_mem {sym : Nat} :
    ∀ {cs : List Nat}, sym ∈ cs → (removeFirst sym cs).length + 1 = cs.length
  | [], h => by cases h
  | x :: xs, h => by
    simp only [removeFirst]
    by_cases hxeq : x = sym
    · subst hxeq; simp
    · have hne : (x == sym) = false := by simp [hxeq]
      rw [hne]
      have hmem : sym ∈ xs := by
        rcases List.mem_cons.mp h with rfl | hrest
        · exact absurd rfl hxeq
        · exact hrest
      simp [removeFirst_length_of_mem hmem]
theorem applyCcHoist_preserves_total_calls {f : IrFunc} {sym : Nat}
    (hmem : sym ∈ f.pendingCalls) :
    (applyCcHoist f sym).pendingCalls.length + (applyCcHoist f sym).hoistedCalls.length =
      f.pendingCalls.length + f.hoistedCalls.length := by
  simp only [applyCcHoist, List.length_append, List.length_singleton]
  have hrem := removeFirst_length_of_mem hmem; omega
theorem hoistLoop_count_bounds (env : WorkspaceEnv) (isCc : List Nat) :
    ∀ (fuel : Nat) (cur : IrFunc) (cnt : Nat),
      cnt ≤ (hoistLoop env isCc fuel cur cnt).2 ∧ (hoistLoop env isCc fuel cur cnt).2 ≤ cnt + fuel
  | 0, _, _ => by simp [hoistLoop]
  | fuel + 1, cur, cnt => by
    simp only [hoistLoop]
    cases findCcHoist env isCc cur with
    | none => simp
    | some sym =>
      dsimp only
      have ih := hoistLoop_count_bounds env isCc fuel (applyCcHoist cur sym) (cnt + 1); omega
theorem hoistLoop_preserves_total_calls (env : WorkspaceEnv) (isCc : List Nat) :
    ∀ (fuel : Nat) (cur : IrFunc) (cnt : Nat),
      (hoistLoop env isCc fuel cur cnt).1.pendingCalls.length +
      (hoistLoop env isCc fuel cur cnt).1.hoistedCalls.length =
        cur.pendingCalls.length + cur.hoistedCalls.length
  | 0, _, _ => by simp [hoistLoop]
  | fuel + 1, cur, cnt => by
    simp only [hoistLoop]
    cases hfind : findCcHoist env isCc cur with
    | none => simp
    | some sym =>
      dsimp only
      have ih := hoistLoop_preserves_total_calls env isCc fuel (applyCcHoist cur sym) (cnt + 1)
      rw [ih]; exact applyCcHoist_preserves_total_calls (findPending_mem hfind)

theorem hoistLoop_hoisted_delta (env : WorkspaceEnv) (isCc : List Nat) :
    ∀ (fuel : Nat) (cur : IrFunc) (cnt : Nat),
      (hoistLoop env isCc fuel cur cnt).1.hoistedCalls.length =
        cur.hoistedCalls.length + ((hoistLoop env isCc fuel cur cnt).2 - cnt)
  | 0, _, _ => by simp [hoistLoop]
  | fuel + 1, cur, cnt => by
    simp only [hoistLoop]
    cases findCcHoist env isCc cur with
    | none => simp
    | some sym =>
      dsimp only
      have ih := hoistLoop_hoisted_delta env isCc fuel (applyCcHoist cur sym) (cnt + 1)
      have hb := (hoistLoop_count_bounds env isCc fuel (applyCcHoist cur sym) (cnt + 1)).1
      have hlen : (applyCcHoist cur sym).hoistedCalls.length = cur.hoistedCalls.length + 1 := by
        simp [applyCcHoist]
      rw [ih, hlen]; omega

/-! ## Section 4: Unhoisted vs. Hoisted Workspace Passes & Work Accounting -/

structure FnResult where
  func : IrFunc
  hoistCount : Nat
  getterChecks : Nat
  deriving DecidableEq

structure WorkspaceResult where
  funcs : List IrFunc
  totalHoists : Nat
  getterChecks : Nat
  deriving DecidableEq

def maxHoistSteps : Nat := 8

def optFnUnhoisted (env : WorkspaceEnv) (irs : List IrFunc) (irf : IrFunc) : FnResult :=
  if fnEligible irf then
    let (f', c') := hoistLoop env (buildIsCcTable env irs) maxHoistSteps irf 0
    { func := f', hoistCount := c', getterChecks := irs.length }
  else { func := irf, hoistCount := 0, getterChecks := 0 }

def optFnHoisted (env : WorkspaceEnv) (isCc : List Nat) (irf : IrFunc) : FnResult :=
  if fnEligible irf then
    let (f', c') := hoistLoop env isCc maxHoistSteps irf 0
    { func := f', hoistCount := c', getterChecks := 0 }
  else { func := irf, hoistCount := 0, getterChecks := 0 }

def runFnPass (pass : IrFunc → FnResult) : List IrFunc → WorkspaceResult
  | [] => { funcs := [], totalHoists := 0, getterChecks := 0 }
  | f :: rest =>
    let r := pass f; let tail := runFnPass pass rest
    { funcs := r.func :: tail.funcs
      totalHoists := r.hoistCount + tail.totalHoists
      getterChecks := r.getterChecks + tail.getterChecks }

def optWorkspaceNaive (env : WorkspaceEnv) (irs : List IrFunc) : WorkspaceResult :=
  runFnPass (optFnUnhoisted env irs) irs

def optWorkspaceUnhoisted (env : WorkspaceEnv) (irs : List IrFunc) : WorkspaceResult :=
  if anyCc (buildIsCcTable env irs) == 0 then
    { funcs := irs, totalHoists := 0, getterChecks := irs.length }
  else
    let sub := runFnPass (optFnUnhoisted env irs) irs
    { funcs := sub.funcs, totalHoists := sub.totalHoists
      getterChecks := irs.length + sub.getterChecks }

def optWorkspaceHoisted (env : WorkspaceEnv) (irs : List IrFunc) : WorkspaceResult :=
  let isCc := buildIsCcTable env irs
  if anyCc isCc == 0 then { funcs := irs, totalHoists := 0, getterChecks := irs.length }
  else
    let sub := runFnPass (optFnHoisted env isCc) irs
    { funcs := sub.funcs, totalHoists := sub.totalHoists
      getterChecks := irs.length + sub.getterChecks }

/-! ## Section 5: Semantic Equivalence & Early-Exit Soundness Theorems -/

theorem optFn_hoisted_equiv (env : WorkspaceEnv) (irs : List IrFunc) (irf : IrFunc) :
    (optFnHoisted env (buildIsCcTable env irs) irf).func = (optFnUnhoisted env irs irf).func ∧
    (optFnHoisted env (buildIsCcTable env irs) irf).hoistCount =
      (optFnUnhoisted env irs irf).hoistCount := by
  simp only [optFnHoisted, optFnUnhoisted]; cases fnEligible irf <;> simp

theorem runFnPass_semantic_congr {p1 p2 : IrFunc → FnResult}
    (h : ∀ f, (p1 f).func = (p2 f).func ∧ (p1 f).hoistCount = (p2 f).hoistCount) :
    ∀ fs : List IrFunc,
      (runFnPass p1 fs).funcs = (runFnPass p2 fs).funcs ∧
      (runFnPass p1 fs).totalHoists = (runFnPass p2 fs).totalHoists
  | [] => ⟨rfl, rfl⟩
  | f :: rest => by
    have hf := h f; have hr := runFnPass_semantic_congr h rest
    simp only [runFnPass]; exact ⟨by rw [hf.1, hr.1], by rw [hf.2, hr.2]⟩

/-- When `any_cc = 0`, running `optFnHoisted` across all functions is the exact identity. -/
theorem early_exit_sound_when_anyCc_zero (env : WorkspaceEnv) (isCc : List Nat)
    (hz : anyCc isCc = 0) :
    ∀ fs : List IrFunc,
      (runFnPass (optFnHoisted env isCc) fs).funcs = fs ∧
      (runFnPass (optFnHoisted env isCc) fs).totalHoists = 0
  | [] => ⟨rfl, rfl⟩
  | f :: rest => by
    have hzero : ∀ sym, getIsCc isCc sym = 0 := anyCc_eq_zero_getIsCc_zero hz
    have hf : (optFnHoisted env isCc f).func = f ∧ (optFnHoisted env isCc f).hoistCount = 0 := by
      simp only [optFnHoisted]; cases fnEligible f
      · simp
      · simp [hoistLoop_all_zero env isCc hzero maxHoistSteps f 0]
    have hr := early_exit_sound_when_anyCc_zero env isCc hz rest
    simp only [runFnPass]; exact ⟨by rw [hf.1, hr.1], by rw [hf.2, hr.2]⟩

/-- Main Semantic Equivalence 1: Hoisted equals unhoisted baseline on all inputs. -/
theorem optWorkspace_hoisted_equiv_unhoisted (env : WorkspaceEnv) (irs : List IrFunc) :
    (optWorkspaceHoisted env irs).funcs = (optWorkspaceUnhoisted env irs).funcs ∧
    (optWorkspaceHoisted env irs).totalHoists = (optWorkspaceUnhoisted env irs).totalHoists := by
  simp only [optWorkspaceHoisted, optWorkspaceUnhoisted]
  cases (anyCc (buildIsCcTable env irs) == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact runFnPass_semantic_congr (optFn_hoisted_equiv env irs) irs
  · simp

/-- Main Semantic Equivalence 2: Hoisted (with `any_cc = 0` early-exit) equals naive pass. -/
theorem optWorkspace_hoisted_equiv_naive (env : WorkspaceEnv) (irs : List IrFunc) :
    (optWorkspaceHoisted env irs).funcs = (optWorkspaceNaive env irs).funcs ∧
    (optWorkspaceHoisted env irs).totalHoists = (optWorkspaceNaive env irs).totalHoists := by
  simp only [optWorkspaceHoisted, optWorkspaceNaive]
  by_cases hzero : anyCc (buildIsCcTable env irs) = 0
  · simp only [hzero, beq_self_eq_true, ↓reduceIte]
    have hcongr := runFnPass_semantic_congr (optFn_hoisted_equiv env irs) irs
    have hid := early_exit_sound_when_anyCc_zero env (buildIsCcTable env irs) hzero irs
    exact ⟨by rw [← hcongr.1, hid.1], by rw [← hcongr.2, hid.2]⟩
  · have hne : (anyCc (buildIsCcTable env irs) == 0) = false := by simp [hzero]
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact runFnPass_semantic_congr (optFn_hoisted_equiv env irs) irs

theorem runFnPass_length (pass : IrFunc → FnResult) :
    ∀ fs : List IrFunc, (runFnPass pass fs).funcs.length = fs.length
  | [] => rfl
  | _ :: rest => by simp only [runFnPass, List.length_cons]; rw [runFnPass_length pass rest]

theorem optWorkspace_preserves_length (env : WorkspaceEnv) (irs : List IrFunc) :
    (optWorkspaceHoisted env irs).funcs.length = irs.length := by
  simp only [optWorkspaceHoisted]
  cases (anyCc (buildIsCcTable env irs) == 0) <;> simp [runFnPass_length]

theorem runFnPass_hoisted_totalHoists_le (env : WorkspaceEnv) (isCc : List Nat) :
    ∀ fs : List IrFunc,
      (runFnPass (optFnHoisted env isCc) fs).totalHoists ≤ maxHoistSteps * fs.length
  | [] => by simp [runFnPass]
  | f :: rest => by
    have ih := runFnPass_hoisted_totalHoists_le env isCc rest
    have hf : (optFnHoisted env isCc f).hoistCount ≤ maxHoistSteps := by
      simp only [optFnHoisted]; cases fnEligible f
      · simp [maxHoistSteps]
      · simpa using (hoistLoop_count_bounds env isCc maxHoistSteps f 0).2
    simp only [runFnPass, List.length_cons, Nat.mul_succ]; omega

theorem optWorkspace_totalHoists_bound (env : WorkspaceEnv) (irs : List IrFunc) :
    (optWorkspaceHoisted env irs).totalHoists ≤ maxHoistSteps * irs.length := by
  simp only [optWorkspaceHoisted]
  cases (anyCc (buildIsCcTable env irs) == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact runFnPass_hoisted_totalHoists_le env (buildIsCcTable env irs) irs
  · simp

/-! ## Section 6: Exact Work-Bound Theorems (`O(F)` vs `O(F^2)`) -/

theorem runFnPass_hoisted_getterChecks_zero (env : WorkspaceEnv) (isCc : List Nat) :
    ∀ fs : List IrFunc, (runFnPass (optFnHoisted env isCc) fs).getterChecks = 0
  | [] => rfl
  | f :: rest => by
    have ih := runFnPass_hoisted_getterChecks_zero env isCc rest
    have hf : (optFnHoisted env isCc f).getterChecks = 0 := by
      simp only [optFnHoisted]; cases fnEligible f <;> rfl
    simp [runFnPass, hf, ih]

theorem runFnPass_unhoisted_getterChecks_exact (env : WorkspaceEnv) (irs : List IrFunc) :
    ∀ fs : List IrFunc,
      (runFnPass (optFnUnhoisted env irs) fs).getterChecks = eligibleCount fs * irs.length
  | [] => by simp [runFnPass, eligibleCount]
  | f :: rest => by
    have ih := runFnPass_unhoisted_getterChecks_exact env irs rest
    simp only [runFnPass, optFnUnhoisted, eligibleCount]
    cases fnEligible f <;> simp [ih, Nat.add_mul]

/-- Exact `O(F)` Work-Bound: Hoisted workspace pass ALWAYS executes `F` getter checks. -/
theorem hoisted_getterChecks_exact (env : WorkspaceEnv) (irs : List IrFunc) :
    (optWorkspaceHoisted env irs).getterChecks = irs.length := by
  simp only [optWorkspaceHoisted]
  cases (anyCc (buildIsCcTable env irs) == 0) <;> simp [runFnPass_hoisted_getterChecks_zero]

theorem unhoisted_getterChecks_when_anyCc_zero (env : WorkspaceEnv) (irs : List IrFunc)
    (hz : anyCc (buildIsCcTable env irs) = 0) :
    (optWorkspaceUnhoisted env irs).getterChecks = irs.length := by
  simp [optWorkspaceUnhoisted, hz]

/-- Exact `O(F^2)` Work-Bound: When `any_cc > 0`, unhoisted executes `F + E * F` checks. -/
theorem unhoisted_getterChecks_when_anyCc_pos (env : WorkspaceEnv) (irs : List IrFunc)
    (hp : anyCc (buildIsCcTable env irs) > 0) :
    (optWorkspaceUnhoisted env irs).getterChecks = irs.length + eligibleCount irs * irs.length := by
  have hne : (anyCc (buildIsCcTable env irs) == 0) = false := by
    have hnz : anyCc (buildIsCcTable env irs) ≠ 0 := by omega
    simp [hnz]
  simp only [optWorkspaceUnhoisted, hne, Bool.false_eq_true, ↓reduceIte]
  rw [runFnPass_unhoisted_getterChecks_exact]

theorem hoisted_work_le_unhoisted (env : WorkspaceEnv) (irs : List IrFunc) :
    (optWorkspaceHoisted env irs).getterChecks ≤ (optWorkspaceUnhoisted env irs).getterChecks := by
  rw [hoisted_getterChecks_exact]
  by_cases hz : anyCc (buildIsCcTable env irs) = 0
  · rw [unhoisted_getterChecks_when_anyCc_zero env irs hz]; exact Nat.le_refl _
  · rw [unhoisted_getterChecks_when_anyCc_pos env irs (by omega)]; omega

theorem work_saved_when_anyCc_pos (env : WorkspaceEnv) (irs : List IrFunc)
    (hp : anyCc (buildIsCcTable env irs) > 0) :
    (optWorkspaceUnhoisted env irs).getterChecks - (optWorkspaceHoisted env irs).getterChecks =
      eligibleCount irs * irs.length := by
  rw [unhoisted_getterChecks_when_anyCc_pos env irs hp, hoisted_getterChecks_exact]; omega

theorem hoisted_strictly_less_work (env : WorkspaceEnv) (irs : List IrFunc)
    (hp : anyCc (buildIsCcTable env irs) > 0) (he : eligibleCount irs > 0) :
    (optWorkspaceHoisted env irs).getterChecks < (optWorkspaceUnhoisted env irs).getterChecks := by
  have hlen : irs.length > 0 := by have := eligibleCount_le_length irs; omega
  rw [hoisted_getterChecks_exact, unhoisted_getterChecks_when_anyCc_pos env irs hp]
  have hprod : eligibleCount irs * irs.length > 0 := Nat.mul_pos he hlen
  omega

/-- Multiplicative separation: `unhoisted = (F + 1) * hoisted = F^2 + F` while `hoisted = F`. -/
theorem quadratic_vs_linear_all_eligible (env : WorkspaceEnv) (irs : List IrFunc)
    (hp : anyCc (buildIsCcTable env irs) > 0) (hall : ∀ f ∈ irs, fnEligible f = true) :
    (optWorkspaceHoisted env irs).getterChecks = irs.length ∧
    (optWorkspaceUnhoisted env irs).getterChecks = irs.length * irs.length + irs.length ∧
    (optWorkspaceUnhoisted env irs).getterChecks =
      (irs.length + 1) * (optWorkspaceHoisted env irs).getterChecks := by
  have h1 := hoisted_getterChecks_exact env irs
  have h2 := unhoisted_getterChecks_when_anyCc_pos env irs hp
  rw [eligibleCount_all_eligible irs hall] at h2
  refine ⟨h1, by omega, ?_⟩; rw [h1, h2, Nat.add_mul, Nat.one_mul]; omega

/-! ## Section 7: Constructive Asymptotic Family & Negative Controls -/

def sampleGetter : IrFunc :=
  { cryptosafe := false, numBlocks := 3, ops := [.call 0 1, .brIf, .ret]
    hasSecret := false, hasConstCacheEntry := true, allCallsInCcInit := true
    pendingCalls := [], hoistedCalls := [] }

def sampleCaller (sym : Nat) : IrFunc :=
  { cryptosafe := false, numBlocks := 2, ops := [.call sym 0, .rcDrop 0, .ret]
    hasSecret := false, hasConstCacheEntry := false, allCallsInCcInit := false
    pendingCalls := [sym], hoistedCalls := [] }

def mkBenchWorkspace (n : Nat) : List IrFunc :=
  sampleGetter :: List.replicate n (sampleCaller 0)

theorem bench_family_equiv_and_separation (n : Nat) :
    let env : WorkspaceEnv := { fnCnt := n + 1 }
    let ws := mkBenchWorkspace n
    (optWorkspaceHoisted env ws).funcs = (optWorkspaceUnhoisted env ws).funcs ∧
    (optWorkspaceHoisted env ws).getterChecks = n + 1 ∧
    (optWorkspaceUnhoisted env ws).getterChecks = (n + 1) * (n + 1) + (n + 1) := by
  intro env ws
  have hequiv := (optWorkspace_hoisted_equiv_unhoisted env ws).1
  have hpos : anyCc (buildIsCcTable env ws) > 0 :=
    anyCc_pos_of_getter (g := sampleGetter) (by simp [ws, mkBenchWorkspace]) rfl
  have hall : ∀ f ∈ ws, fnEligible f = true := by
    intro f hf; simp only [ws, mkBenchWorkspace, List.mem_cons, List.mem_replicate] at hf
    rcases hf with rfl | ⟨_, rfl⟩ <;> rfl
  have hsep := quadratic_vs_linear_all_eligible env ws hpos hall
  have hlen : ws.length = n + 1 := by simp [ws, mkBenchWorkspace]
  rw [hlen] at hsep; exact ⟨hequiv, hsep.1, hsep.2.1⟩

/-- Negative Control 1: Head-only early-exit (`is_cc[0] = 0`) misses getter at index 1. -/
def buggyHeadOnlyWorkspace (env : WorkspaceEnv) (irs : List IrFunc) : WorkspaceResult :=
  let isCc := buildIsCcTable env irs
  if getIsCc isCc 0 == 0 then { funcs := irs, totalHoists := 0, getterChecks := irs.length }
  else
    let sub := runFnPass (optFnHoisted env isCc) irs
    { funcs := sub.funcs, totalHoists := sub.totalHoists, getterChecks := irs.length }

theorem neg_control_head_only_early_exit_unsound :
    ∃ (env : WorkspaceEnv) (irs : List IrFunc),
      (buggyHeadOnlyWorkspace env irs).totalHoists ≠
        (optWorkspaceUnhoisted env irs).totalHoists := by
  refine ⟨{ fnCnt := 2 }, [sampleCaller 1, sampleGetter], ?_⟩; decide

/-- Negative Control 2: Stale all-zero `is_cc` table breaks per-fn equivalence. -/
theorem neg_control_stale_table_unsound :
    ∃ (env : WorkspaceEnv) (irs : List IrFunc) (f : IrFunc),
      (optFnHoisted env [0, 0] f).hoistCount ≠ (optFnUnhoisted env irs f).hoistCount := by
  refine ⟨{ fnCnt := 2 }, [sampleGetter, sampleCaller 0], sampleCaller 0, ?_⟩; decide

end ZedVerify.W106IsCcHoistEquivSound
