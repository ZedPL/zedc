/-
  Wave 44 — Stage 1 S37 Scope-Aware Array-Bounds Guard Facts Soundness
  (`verify/lean/Stage1S37GuardFactsShadowingSound.lean`).
  Formalizes CLAUDE_AUDIT S37 (`lower_guard_facts.zed`, `lower_guard_facts_ext.zed`):
  1. Invalidating guard facts under local, pattern, and lambda shadowing.
  2. Restricting `.len`/`.byte_len` non-negativity strictly to built-in receivers.
  3. Refusing shadowed module constants during guard constant evaluation.
  4. End-to-end bounds-check elision soundness + three negative-control counterexamples.
-/
namespace ZedVerify.Stage1S37GuardFactsShadowingSound
abbrev Var := Nat
inductive BindKind where | localBind | patBind | lambdaParam deriving DecidableEq, Repr
inductive LenProp where | len | byteLen deriving DecidableEq, Repr
inductive RecvTy where | tInt | tArr | tStr | tBytes | tUserStruct deriving DecidableEq, Repr
inductive Val where
  | vInt (z : Int) | vArr (len : Nat) | vStr (charLen byteLen : Nat)
  | vBytes (byteLen : Nat) | vUserStruct (lenField byteLenField : Int)
  deriving DecidableEq, Repr

def valMatchesTy : Val → RecvTy → Bool
  | .vInt _, .tInt | .vArr _, .tArr | .vStr _ _, .tStr
  | .vBytes _, .tBytes | .vUserStruct _ _, .tUserStruct => true
  | _, _ => false
abbrev RuntimeEnv := Var → Option Val
abbrev TyEnv := Var → Option RecvTy
abbrev ModConsts := Var → Option Int
def emptyEnv {α : Type} : Var → Option α := fun _ => none
def envBind {α : Type} (env : Var → Option α) (x : Var) (v : α) : Var → Option α :=
  fun y => if y == x then some v else env y

def EnvWellTyped (renv : RuntimeEnv) (tenv : TyEnv) : Prop :=
  ∀ x, match renv x, tenv x with
    | some v, some ty => valMatchesTy v ty = true
    | none, none => True
    | _, _ => False

def envBindList (renv : RuntimeEnv) : List (Var × Val) → RuntimeEnv
  | [] => renv
  | (x, v) :: rest => envBindList (envBind renv x v) rest

/-- Strictly built-in receivers whose `.len`/`.byte_len` are guaranteed non-negative. -/
def isBuiltinLenRecv : RecvTy → LenProp → Bool
  | .tArr, .len | .tStr, .len | .tStr, .byteLen | .tBytes, .len | .tBytes, .byteLen => true
  | _, _ => false
def containerLenProp (isByte : Bool) : LenProp := if isByte then .byteLen else .len

def evalLenProp : Val → LenProp → Option Int
  | .vArr n, .len => some (n : Int)
  | .vStr c _, .len => some (c : Int)
  | .vStr _ b, .byteLen => some (b : Int)
  | .vBytes b, .len | .vBytes b, .byteLen => some (b : Int)
  | .vUserStruct lf _, .len => some lf
  | .vUserStruct _ blf, .byteLen => some blf
  | _, _ => none

def evalBuiltinLen (renv : RuntimeEnv) (c : Var) (isByte : Bool) : Option Nat :=
  match renv c, isByte with
  | some (.vArr n), false => some n
  | some (.vStr ch _), false => some ch
  | some (.vStr _ b), true => some b
  | some (.vBytes b), _ => some b
  | _, _ => none

inductive GuardExpr where
  | intLit (k : Int) | var (x : Var) | lenOf (r : Var) (prop : LenProp)
  deriving DecidableEq, Repr

def evalExpr (renv : RuntimeEnv) (mconsts : ModConsts) : GuardExpr → Option Val
  | .intLit k => some (.vInt k)
  | .var x => match renv x with | some v => some v | none => (mconsts x).map Val.vInt
  | .lenOf r prop => match renv r with | some v => (evalLenProp v prop).map Val.vInt | none => none

/-- Scope-aware constant evaluator: refuses module constants shadowed in `tenv`. -/
def evalGuardConst (tenv : TyEnv) (mconsts : ModConsts) : GuardExpr → Option Int
  | .intLit k => some k
  | .var x => match tenv x with | some _ => none | none => mconsts x
  | .lenOf _ _ => none

/-- Buggy pre-S37 constant evaluator: ignores lexical shadowing in `tenv`. -/
def evalGuardConstBuggy (mconsts : ModConsts) : GuardExpr → Option Int
  | .intLit k => some k | .var x => mconsts x | .lenOf _ _ => none

inductive GuardFact where
  | ge0 (x : Var) | ltLen (x c : Var) (isByte : Bool)
  | minLen (c : Var) (isByte : Bool) (k : Nat) | eqConst (x : Var) (k : Int)
  deriving DecidableEq, Repr
abbrev GuardFacts := List GuardFact

def factMentions (x : Var) : GuardFact → Bool
  | .ge0 y | .eqConst y _ => y == x
  | .ltLen y c _ => y == x || c == x
  | .minLen c _ _ => c == x
def invalidateVar (x : Var) (gf : GuardFacts) : GuardFacts := gf.filter (fun f => !factMentions x f)
def invalidateVars (xs : List Var) (gf : GuardFacts) : GuardFacts := xs.foldl (fun acc x => invalidateVar x acc) gf

/-- Scope transition invalidating facts for locally, pattern-, or lambda-shadowed names. -/
def enterShadowScope (_kind : BindKind) (shadowed : List Var) (gf : GuardFacts) : GuardFacts :=
  invalidateVars shadowed gf

def factHolds (renv : RuntimeEnv) : GuardFact → Prop
  | .ge0 x => ∃ z, renv x = some (.vInt z) ∧ 0 ≤ z
  | .ltLen x c isByte => ∃ z n, renv x = some (.vInt z) ∧ evalBuiltinLen renv c isByte = some n ∧ z < (n : Int)
  | .minLen c isByte k => ∃ n, evalBuiltinLen renv c isByte = some n ∧ k ≤ n
  | .eqConst x k => renv x = some (.vInt k)

def FactsSound (renv : RuntimeEnv) (gf : GuardFacts) : Prop := ∀ f ∈ gf, factHolds renv f

/-- Safe `.len`/`.byte_len` non-negativity recording (S37): requires built-in receiver type. -/
def recordLenAssign (tenv : TyEnv) (gf : GuardFacts) (dst r : Var) (prop : LenProp) : GuardFacts :=
  let gf1 := invalidateVar dst gf
  match tenv r with
  | some ty => if isBuiltinLenRecv ty prop then .ge0 dst :: gf1 else gf1
  | none => gf1

/-- Buggy pre-S37 `.len`/`.byte_len` recording: assumes any `.len`/`.byte_len` is `>= 0`. -/
def recordLenAssignBuggy (gf : GuardFacts) (dst : Var) : GuardFacts := .ge0 dst :: gf

inductive GuardCond where
  | geZero (x : Var) | ltRecvLen (x c : Var) (isByte : Bool)
  | lenGeConst (c : Var) (isByte : Bool) (k : Nat) | eqExpr (x : Var) (rhs : GuardExpr)
  | andC (a b : GuardCond)
  deriving DecidableEq, Repr

def evalCond (renv : RuntimeEnv) (mconsts : ModConsts) : GuardCond → Bool
  | .geZero x => match renv x with | some (.vInt z) => decide (0 ≤ z) | _ => false
  | .ltRecvLen x c isByte =>
      match renv x, evalBuiltinLen renv c isByte with
      | some (.vInt z), some n => decide (z < (n : Int)) | _, _ => false
  | .lenGeConst c isByte k =>
      match evalBuiltinLen renv c isByte with | some n => decide (k ≤ n) | none => false
  | .eqExpr x rhs =>
      match renv x, evalExpr renv mconsts rhs with
      | some (.vInt z1), some (.vInt z2) => decide (z1 = z2) | _, _ => false
  | .andC a b => evalCond renv mconsts a && evalCond renv mconsts b

def addCondGuard (tenv : TyEnv) (mconsts : ModConsts) : GuardCond → GuardFacts → GuardFacts
  | .geZero x, gf => match tenv x with | some .tInt => .ge0 x :: gf | _ => gf
  | .ltRecvLen x c isByte, gf =>
      match tenv x, tenv c with
      | some .tInt, some ty => if isBuiltinLenRecv ty (containerLenProp isByte) then .ltLen x c isByte :: gf else gf
      | _, _ => gf
  | .lenGeConst c isByte k, gf =>
      match tenv c with
      | some ty => if isBuiltinLenRecv ty (containerLenProp isByte) then .minLen c isByte k :: gf else gf
      | none => gf
  | .eqExpr x rhs, gf =>
      match tenv x, evalGuardConst tenv mconsts rhs with
      | some .tInt, some k => .eqConst x k :: gf | _, _ => gf
  | .andC a b, gf => addCondGuard tenv mconsts b (addCondGuard tenv mconsts a gf)
def hasFact (f : GuardFact) (gf : GuardFacts) : Bool := gf.any (fun g => g == f)

def hasMinLenAbove (c : Var) (isByte : Bool) (k : Int) (gf : GuardFacts) : Bool :=
  gf.any fun
    | .minLen c' b' n => c' == c && b' == isByte && decide (0 ≤ k ∧ k < (n : Int))
    | _ => false

def isIndexGuarded (tenv : TyEnv) (mconsts : ModConsts) (gf : GuardFacts)
    (c : Var) (ix : GuardExpr) (isByte : Bool) : Bool :=
  match evalGuardConst tenv mconsts ix with
  | some k => hasMinLenAbove c isByte k gf
  | none => match ix with
      | .var x =>
          (hasFact (.ge0 x) gf && hasFact (.ltLen x c isByte) gf) ||
          gf.any (fun | .eqConst y k => y == x && hasMinLenAbove c isByte k gf | _ => false)
      | _ => false

def isIndexGuardedBuggyShadowedConst (mconsts : ModConsts) (gf : GuardFacts)
    (c : Var) (ix : GuardExpr) (isByte : Bool) : Bool :=
  match evalGuardConstBuggy mconsts ix with | some k => hasMinLenAbove c isByte k gf | none => false

def safeIndexCheck (renv : RuntimeEnv) (mconsts : ModConsts)
    (c : Var) (ix : GuardExpr) (isByte : Bool) : Bool :=
  match evalBuiltinLen renv c isByte, evalExpr renv mconsts ix with
  | some n, some (.vInt z) => decide (0 ≤ z ∧ z < (n : Int)) | _, _ => false

/-! ## Section 1: Core Environment & Built-in Receiver Non-Negativity -/
theorem envBind_wellTyped {renv : RuntimeEnv} {tenv : TyEnv} (x : Var) {v : Val} {ty : RecvTy}
    (hwt : EnvWellTyped renv tenv) (hv : valMatchesTy v ty = true) :
    EnvWellTyped (envBind renv x v) (envBind tenv x ty) := by
  intro y; simp only [envBind]; by_cases hyx : (y == x) = true
  · simp [hyx, hv]
  · simp [hyx]; exact hwt y

/-- Theorem 1: `.len` and `.byte_len` on built-in receivers are always non-negative. -/
theorem builtin_len_prop_nonneg {renv : RuntimeEnv} {tenv : TyEnv} {r : Var}
    {ty : RecvTy} {prop : LenProp} {v : Val} {z : Int}
    (hwt : EnvWellTyped renv tenv) (hty : tenv r = some ty) (hrv : renv r = some v)
    (hbi : isBuiltinLenRecv ty prop = true) (heval : evalLenProp v prop = some z) : 0 ≤ z := by
  have hmatch := hwt r; rw [hrv, hty] at hmatch
  cases ty <;> cases prop <;> simp [isBuiltinLenRecv] at hbi <;>
    cases v <;> simp [valMatchesTy] at hmatch <;> simp [evalLenProp] at heval <;> subst heval <;> omega

/-- Theorem 2: Scope-aware constant evaluation is sound and refuses shadowed module constants. -/
theorem evalGuardConst_sound {renv : RuntimeEnv} {tenv : TyEnv} {mconsts : ModConsts}
    {e : GuardExpr} {k : Int} (hwt : EnvWellTyped renv tenv)
    (hc : evalGuardConst tenv mconsts e = some k) : evalExpr renv mconsts e = some (.vInt k) := by
  cases e with
  | intLit z => simp [evalGuardConst] at hc; subst hc; rfl
  | var x =>
      simp only [evalGuardConst] at hc
      cases htx : tenv x with
      | some ty => rw [htx] at hc; cases hc
      | none =>
          rw [htx] at hc
          have hrx : renv x = none := by
            have h := hwt x; rw [htx] at h
            cases hrx0 : renv x with | none => rfl | some v => rw [hrx0] at h; exact False.elim h
          simp [evalExpr, hrx, hc]
  | lenOf _ _ => simp [evalGuardConst] at hc

/-! ## Section 2: Preservation Under Shadowing & Guard Refinement -/
private theorem envBind_ne {α : Type} (env : Var → Option α) (x y : Var) (v : α) (hne : y ≠ x) :
    envBind env x v y = env y := by simp [envBind, beq_false_of_ne hne]

private theorem evalBuiltinLen_envBind_ne (renv : RuntimeEnv) (x c : Var) (v : Val)
    (isByte : Bool) (hne : c ≠ x) :
    evalBuiltinLen (envBind renv x v) c isByte = evalBuiltinLen renv c isByte := by
  simp [evalBuiltinLen, envBind_ne renv x c v hne]

private theorem factHolds_envBind_of_not_mentions {renv : RuntimeEnv} {x : Var} {v : Val}
    {f : GuardFact} (hnm : factMentions x f = false) (hf : factHolds renv f) :
    factHolds (envBind renv x v) f := by
  cases f with
  | ge0 y =>
      have hne : y ≠ x := by simpa [factMentions] using hnm
      rcases hf with ⟨z, hz, hge⟩; exact ⟨z, by rw [envBind_ne renv x y v hne]; exact hz, hge⟩
  | ltLen y c isByte =>
      simp only [factMentions, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnm
      rcases hf with ⟨z, n, hz, hlen, hlt⟩
      exact ⟨z, n, by rw [envBind_ne renv x y v hnm.1]; exact hz,
        by rw [evalBuiltinLen_envBind_ne renv x c v isByte hnm.2]; exact hlen, hlt⟩
  | minLen c isByte k =>
      have hne : c ≠ x := by simpa [factMentions] using hnm
      rcases hf with ⟨n, hlen, hle⟩
      exact ⟨n, by rw [evalBuiltinLen_envBind_ne renv x c v isByte hne]; exact hlen, hle⟩
  | eqConst y k =>
      have hne : y ≠ x := by simpa [factMentions] using hnm
      simpa [factHolds, envBind_ne renv x y v hne] using hf

/-- Theorem 3: Invalidating a shadowed variable preserves soundness under arbitrary re-binding. -/
theorem invalidateVar_preserves_sound {renv : RuntimeEnv} {gf : GuardFacts}
    (x : Var) (v : Val) (hs : FactsSound renv gf) :
    FactsSound (envBind renv x v) (invalidateVar x gf) := by
  intro f hf; simp only [invalidateVar, List.mem_filter, Bool.not_eq_true'] at hf
  exact factHolds_envBind_of_not_mentions hf.2 (hs f hf.1)

/-- Theorem 4: Multi-variable shadowing (patterns, lambdas, local blocks) preserves soundness. -/
theorem enterShadowScope_preserves_sound (kind : BindKind) :
    ∀ (bindings : List (Var × Val)) (renv : RuntimeEnv) (gf : GuardFacts),
      FactsSound renv gf →
      FactsSound (envBindList renv bindings) (enterShadowScope kind (bindings.map Prod.fst) gf) := by
  intro bindings; induction bindings with
  | nil => intro _ _ hs; exact hs
  | cons hd tl ih =>
      intro renv gf hs; rcases hd with ⟨x, v⟩
      simpa [enterShadowScope, invalidateVars, envBindList] using
        ih (envBind renv x v) (invalidateVar x gf) (invalidateVar_preserves_sound x v hs)

private theorem factsSound_cons {renv : RuntimeEnv} {f : GuardFact} {gf : GuardFacts}
    (hf : factHolds renv f) (hs : FactsSound renv gf) : FactsSound renv (f :: gf) := by
  intro g hg; rcases List.mem_cons.mp hg with rfl | hmem; exact hf; exact hs g hmem

/-- Theorem 5: Recording `.len`/`.byte_len` non-negativity preserves soundness for built-in receivers. -/
theorem recordLenAssign_preserves_sound {renv : RuntimeEnv} {tenv : TyEnv} {gf : GuardFacts}
    {dst r : Var} {prop : LenProp} {rv : Val} {z : Int}
    (hwt : EnvWellTyped renv tenv) (hs : FactsSound renv gf)
    (hrv : renv r = some rv) (heval : evalLenProp rv prop = some z) :
    FactsSound (envBind renv dst (.vInt z)) (recordLenAssign tenv gf dst r prop) := by
  have hbase := invalidateVar_preserves_sound dst (.vInt z) hs; simp only [recordLenAssign]
  cases htr : tenv r with
  | none => exact hbase
  | some ty => cases hbi : isBuiltinLenRecv ty prop with
    | false => simpa [hbi] using hbase
    | true =>
        simp only [hbi, ite_true]
        exact factsSound_cons ⟨z, by simp [envBind], builtin_len_prop_nonneg hwt htr hrv hbi heval⟩ hbase

/-- Theorem 6: Conditional guard refinement preserves soundness when the condition holds. -/
theorem addCondGuard_preserves_sound {renv : RuntimeEnv} {tenv : TyEnv} {mconsts : ModConsts} :
    ∀ (cond : GuardCond) (gf : GuardFacts),
      EnvWellTyped renv tenv → FactsSound renv gf → evalCond renv mconsts cond = true →
      FactsSound renv (addCondGuard tenv mconsts cond gf) := by
  intro cond; induction cond with
  | geZero x =>
      intro gf _ hs hc; simp only [addCondGuard]; split
      · apply factsSound_cons _ hs; simp only [evalCond] at hc; split at hc
        · next z hrx => exact ⟨z, hrx, of_decide_eq_true hc⟩
        · cases hc
      · exact hs
  | ltRecvLen x c isByte =>
      intro gf _ hs hc; simp only [addCondGuard]; split
      · split
        · apply factsSound_cons _ hs; simp only [evalCond] at hc; split at hc
          · next z n hrx hlen => exact ⟨z, n, hrx, hlen, of_decide_eq_true hc⟩
          · cases hc
        · exact hs
      · exact hs
  | lenGeConst c isByte k =>
      intro gf _ hs hc; simp only [addCondGuard]; split
      · split
        · apply factsSound_cons _ hs; simp only [evalCond] at hc; split at hc
          · next n hlen => exact ⟨n, hlen, of_decide_eq_true hc⟩
          · cases hc
        · exact hs
      · exact hs
  | eqExpr x rhs =>
      intro gf hwt hs hc; simp only [addCondGuard]; split
      · next k _ hrc =>
        apply factsSound_cons _ hs
        have hrhs := evalGuardConst_sound hwt hrc; simp only [evalCond, hrhs] at hc
        split at hc
        · next z1 z2 hrx h2 => cases h2; have hzk : z1 = k := of_decide_eq_true hc; subst hzk; exact hrx
        · cases hc
      · exact hs
  | andC a b iha ihb =>
      intro gf hwt hs hc; simp only [evalCond, Bool.and_eq_true] at hc
      exact ihb (addCondGuard tenv mconsts a gf) hwt (iha gf hwt hs hc.1) hc.2

/-! ## Section 3: Main Bounds-Check Elision Soundness Theorems -/
private theorem hasMinLenAbove_sound {renv : RuntimeEnv} {gf : GuardFacts}
    {c : Var} {isByte : Bool} {k : Int} (hs : FactsSound renv gf)
    (hm : hasMinLenAbove c isByte k gf = true) :
    ∃ n, evalBuiltinLen renv c isByte = some n ∧ 0 ≤ k ∧ k < (n : Int) := by
  simp only [hasMinLenAbove, List.any_eq_true] at hm; rcases hm with ⟨f, hmem, hpred⟩
  cases f with
  | minLen c' b' m =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred; rcases hpred with ⟨⟨rfl, rfl⟩, hdec⟩
      have hbounds : 0 ≤ k ∧ k < (m : Int) := of_decide_eq_true hdec
      rcases hs (.minLen c' b' m) hmem with ⟨n, hlen, hmn⟩; exact ⟨n, hlen, hbounds.1, by omega⟩
  | _ => cases hpred

/-- Theorem 7: Any index certified by `isIndexGuarded` is guaranteed in-bounds at runtime. -/
theorem isIndexGuarded_sound {renv : RuntimeEnv} {tenv : TyEnv} {mconsts : ModConsts}
    {gf : GuardFacts} {c : Var} {ix : GuardExpr} {isByte : Bool}
    (hwt : EnvWellTyped renv tenv) (hs : FactsSound renv gf)
    (hg : isIndexGuarded tenv mconsts gf c ix isByte = true) :
    safeIndexCheck renv mconsts c ix isByte = true := by
  simp only [isIndexGuarded] at hg
  cases hc : evalGuardConst tenv mconsts ix with
  | some k =>
      rw [hc] at hg; have hev := evalGuardConst_sound hwt hc
      rcases hasMinLenAbove_sound hs hg with ⟨n, hlen, hge, hlt⟩
      simp [safeIndexCheck, hlen, hev, hge, hlt]
  | none =>
      rw [hc] at hg; cases ix with
      | var x =>
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hg
          rcases hg with ⟨hge0, hltLen⟩ | heqC
          · simp only [hasFact, List.any_eq_true, beq_iff_eq] at hge0 hltLen
            rcases hge0 with ⟨f1, hm1, rfl⟩; rcases hltLen with ⟨f2, hm2, rfl⟩
            rcases hs (.ge0 x) hm1 with ⟨z1, hrx1, h0z⟩
            rcases hs (.ltLen x c isByte) hm2 with ⟨z2, n, hrx2, hlen, hzn⟩
            rw [hrx1] at hrx2; cases hrx2; simp [safeIndexCheck, evalExpr, hrx1, hlen, h0z, hzn]
          · simp only [List.any_eq_true] at heqC; rcases heqC with ⟨f, hmem, hpred⟩
            cases f with
            | eqConst y k =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hpred; rcases hpred with ⟨rfl, hm⟩
                have hrx : renv y = some (.vInt k) := hs (.eqConst y k) hmem
                rcases hasMinLenAbove_sound hs hm with ⟨n, hlen, hge, hlt⟩
                simp [safeIndexCheck, evalExpr, hrx, hlen, hge, hlt]
            | _ => cases hpred
      | _ => cases hg

/-- Theorem 8 (Master S37 Soundness): Composing shadowing invalidation, conditional guard
    refinement, and index-guard checking guarantees zero out-of-bounds accesses. -/
theorem master_s37_guard_facts_shadowing_sound
    {renv : RuntimeEnv} {tenv : TyEnv} {mconsts : ModConsts} {gf : GuardFacts}
    (kind : BindKind) (x : Var) (v : Val) (ty : RecvTy)
    (cond : GuardCond) (c : Var) (ix : GuardExpr) (isByte : Bool)
    (hwt : EnvWellTyped renv tenv) (hv : valMatchesTy v ty = true) (hs : FactsSound renv gf)
    (hcond : evalCond (envBind renv x v) mconsts cond = true)
    (hguard : isIndexGuarded (envBind tenv x ty) mconsts
      (addCondGuard (envBind tenv x ty) mconsts cond (enterShadowScope kind [x] gf))
      c ix isByte = true) :
    safeIndexCheck (envBind renv x v) mconsts c ix isByte = true :=
  isIndexGuarded_sound (envBind_wellTyped x hwt hv)
    (addCondGuard_preserves_sound cond _ (envBind_wellTyped x hwt hv)
      (invalidateVar_preserves_sound x v hs) hcond) hguard

/-! ## Section 4: Concrete Negative-Control Counterexamples (Why Pre-S37 Fails) -/
private def vArr : Var := 0
private def vIdx : Var := 1
private def vStruct : Var := 2
private def vConstK : Var := 3

/-- Negative Control 1: Skipping invalidation on local/pattern/lambda shadowing retains the
    stale outer guard when `vIdx` is shadowed with `-1`, permitting an OOB read; S37 rejects it. -/
theorem neg_buggy_local_shadowing_oob :
    let outerRenv := envBind (envBind emptyEnv vArr (.vArr 4)) vIdx (.vInt 1)
    let outerTenv := envBind (envBind emptyEnv vArr .tArr) vIdx .tInt
    let outerGf := addCondGuard outerTenv emptyEnv (.andC (.geZero vIdx) (.ltRecvLen vIdx vArr false)) []
    let innerRenv := envBind outerRenv vIdx (.vInt (-1))
    let innerTenv := envBind outerTenv vIdx .tInt
    FactsSound outerRenv outerGf ∧
    isIndexGuarded innerTenv emptyEnv outerGf vArr (.var vIdx) false = true ∧
    safeIndexCheck innerRenv emptyEnv vArr (.var vIdx) false = false ∧
    isIndexGuarded innerTenv emptyEnv (enterShadowScope .localBind [vIdx] outerGf) vArr (.var vIdx) false = false := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro f hf; simp [addCondGuard, envBind, vArr, vIdx, isBuiltinLenRecv, containerLenProp] at hf
  rcases hf with rfl | rfl
  · exact ⟨1, 4, by decide, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩

/-- Negative Control 2: Untyped `.len`/`.byte_len` non-negativity lets a user struct with
    `.len = -2` fool the buggy rule into certifying `arr[u.len]` as in-bounds; S37 rejects it. -/
theorem neg_buggy_untyped_len_struct_oob :
    let renv0 := envBind (envBind emptyEnv vArr (.vArr 4)) vStruct (.vUserStruct (-2) (-3))
    let tenv0 := envBind (envBind emptyEnv vArr .tArr) vStruct .tUserStruct
    let renv1 := envBind renv0 vIdx (.vInt (-2))
    let tenv1 := envBind tenv0 vIdx .tInt
    let buggyGf := addCondGuard tenv1 emptyEnv (.ltRecvLen vIdx vArr false) (recordLenAssignBuggy [] vIdx)
    let safeGf := addCondGuard tenv1 emptyEnv (.ltRecvLen vIdx vArr false) (recordLenAssign tenv0 [] vIdx vStruct .len)
    isIndexGuarded tenv1 emptyEnv buggyGf vArr (.var vIdx) false = true ∧
    safeIndexCheck renv1 emptyEnv vArr (.var vIdx) false = false ∧
    isIndexGuarded tenv1 emptyEnv safeGf vArr (.var vIdx) false = false := by decide

/-- Negative Control 3: Ignoring lexical shadowing of module constant `K = 0` when shadowed by
    `K = 9` on an array of length `3` certifies an OOB index; S37 refuses the shadowed constant. -/
theorem neg_buggy_shadowed_const_oob :
    let mconsts : ModConsts := envBind emptyEnv vConstK 0
    let renv := envBind (envBind emptyEnv vArr (.vArr 3)) vConstK (.vInt 9)
    let tenv := envBind (envBind emptyEnv vArr .tArr) vConstK .tInt
    let gf := addCondGuard tenv mconsts (.lenGeConst vArr false 3) []
    isIndexGuardedBuggyShadowedConst mconsts gf vArr (.var vConstK) false = true ∧
    safeIndexCheck renv mconsts vArr (.var vConstK) false = false ∧
    isIndexGuarded tenv mconsts gf vArr (.var vConstK) false = false := by decide

#print axioms ZedVerify.Stage1S37GuardFactsShadowingSound.builtin_len_prop_nonneg
#print axioms ZedVerify.Stage1S37GuardFactsShadowingSound.evalGuardConst_sound
#print axioms ZedVerify.Stage1S37GuardFactsShadowingSound.invalidateVar_preserves_sound
#print axioms ZedVerify.Stage1S37GuardFactsShadowingSound.enterShadowScope_preserves_sound
#print axioms ZedVerify.Stage1S37GuardFactsShadowingSound.recordLenAssign_preserves_sound
#print axioms ZedVerify.Stage1S37GuardFactsShadowingSound.addCondGuard_preserves_sound
#print axioms ZedVerify.Stage1S37GuardFactsShadowingSound.isIndexGuarded_sound
#print axioms ZedVerify.Stage1S37GuardFactsShadowingSound.master_s37_guard_facts_shadowing_sound
#print axioms ZedVerify.Stage1S37GuardFactsShadowingSound.neg_buggy_local_shadowing_oob
#print axioms ZedVerify.Stage1S37GuardFactsShadowingSound.neg_buggy_untyped_len_struct_oob
#print axioms ZedVerify.Stage1S37GuardFactsShadowingSound.neg_buggy_shadowed_const_oob

end ZedVerify.Stage1S37GuardFactsShadowingSound
