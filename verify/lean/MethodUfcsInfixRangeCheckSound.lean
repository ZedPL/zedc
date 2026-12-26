/-
  Wave 88 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/MethodUfcsInfixRangeCheckSound.lean

  `CLAUDE_AUDIT S76` Formalization:
  Static Parameter-Range Enforcement & Bounds-Check Elision Soundness across:
    1. Regular struct method calls (`recv.m(args...)`)
    2. UFCS free-function method calls (`recv.f(args...)` -> `f(recv, args...)`)
    3. Infix calls (`lhs ~op~ rhs` -> `op(lhs, rhs)`)
    4. Receiver self-method calls (`this.m(args...)`)
    5. Lambda-wrapped method calls (`(x => recv.m(x))(arg)` — typed and untyped)
    6. Higher-order `.sortBy((a, b) => ...)` pairwise element callback checks
    7. Higher-order `.scan(init, (acc, x) => ...)` and 1-arg `.scan((a, b) => ...)`
       inductive accumulator + element callback checks

  Core Soundness Guarantee:
    Whenever the S76 static checker validates an argument-to-parameter range plan
    (`checkRangePlan` / `checkCallSite`), every array access inside a range-checked
    callee body is guaranteed in-bounds, so eliding runtime bounds checks
    (`evalAccessesElided`) is observationally identical to checked execution
    (`evalAccessesChecked`) with zero out-of-bounds (`.oobTrap`) failures.

  Negative Controls (7 Refutation Theorems `¬ ...`):
    Demonstrate concrete OOB `.oobTrap` counterexamples if ANY of the call forms
    (`methodCall`, `ufcsCall`, `infixCall`, `thisMethodCall`, `lambdaWrapped`,
    `sortByHof`, `scanHof`) skips static parameter-range enforcement.

  Zero external dependencies (pure Lean 4.36 core / `Init` only).
  Zero trust assumptions: ZERO `sorry`, `admit`, `axiom`, `unsafe`,
  `implemented_by`, `native_decide`, or `partial`.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/MethodUfcsInfixRangeCheckSound.lean
-/

namespace ZedVerify.MethodUfcsInfixRangeCheckSound

/-! ## Section 1: Closed Integer Range Lattice (`IntRange`) & Bounds Predicates -/

/-- Closed integer interval `[lo..=hi]` representing Zed's ranged integer type `int[lo..=hi]`. -/
structure IntRange where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr, BEq

namespace IntRange

/-- Propositional membership `lo ≤ v ∧ v ≤ hi`. -/
def InRange (r : IntRange) (v : Int) : Prop :=
  r.lo ≤ v ∧ v ≤ r.hi

/-- Executable decidable membership check. -/
def contains (r : IntRange) (v : Int) : Bool :=
  decide (r.lo ≤ v ∧ v ≤ r.hi)

/-- Propositional range subsumption `sub ⊆ sup`. -/
def Subsumes (sub sup : IntRange) : Prop :=
  sup.lo ≤ sub.lo ∧ sub.hi ≤ sup.hi

/-- Executable decidable subsumption check. -/
def subsumes (sub sup : IntRange) : Bool :=
  decide (sup.lo ≤ sub.lo ∧ sub.hi ≤ sup.hi)

/-- Hull join of two closed integer intervals. -/
def join (a b : IntRange) : IntRange :=
  { lo := min a.lo b.lo, hi := max a.hi b.hi }

/-- Affine shift of a range by a constant offset `k`: `[lo + k ..= hi + k]`. -/
def shift (r : IntRange) (k : Int) : IntRange :=
  { lo := r.lo + k, hi := r.hi + k }

/-- Propositional array-bounds safety: every `v ∈ r` satisfies `0 ≤ v < arrLen`. -/
def InBoundsOf (r : IntRange) (arrLen : Nat) : Prop :=
  0 ≤ r.lo ∧ r.hi < (arrLen : Int)

/-- Executable decidable array-bounds safety check. -/
def inBoundsOf (r : IntRange) (arrLen : Nat) : Bool :=
  decide (0 ≤ r.lo ∧ r.hi < (arrLen : Int))

theorem contains_iff_InRange (r : IntRange) (v : Int) :
    r.contains v = true ↔ r.InRange v := by
  simp [contains, InRange]

theorem subsumes_iff_Subsumes (sub sup : IntRange) :
    sub.subsumes sup = true ↔ sub.Subsumes sup := by
  simp [subsumes, Subsumes]

theorem inBoundsOf_iff_InBoundsOf (r : IntRange) (arrLen : Nat) :
    r.inBoundsOf arrLen = true ↔ r.InBoundsOf arrLen := by
  simp [inBoundsOf, InBoundsOf]

theorem subsumes_refl (r : IntRange) : r.Subsumes r := by
  exact ⟨Int.le_refl _, Int.le_refl _⟩

theorem subsumes_trans {a b c : IntRange}
    (hab : a.Subsumes b) (hbc : b.Subsumes c) : a.Subsumes c := by
  exact ⟨Int.le_trans hbc.1 hab.1, Int.le_trans hab.2 hbc.2⟩

theorem subsumes_sound {sub sup : IntRange} {v : Int}
    (hsub : sub.Subsumes sup) (hv : sub.InRange v) : sup.InRange v := by
  exact ⟨Int.le_trans hsub.1 hv.1, Int.le_trans hv.2 hsub.2⟩

theorem join_sound_left (a b : IntRange) : a.Subsumes (a.join b) := by
  simp only [Subsumes, join]
  omega

theorem join_sound_right (a b : IntRange) : b.Subsumes (a.join b) := by
  simp only [Subsumes, join]
  omega

theorem join_least {a b c : IntRange}
    (ha : a.Subsumes c) (hb : b.Subsumes c) : (a.join b).Subsumes c := by
  simp only [Subsumes, join] at *
  omega

theorem shift_inRange {r : IntRange} {v k : Int}
    (hv : r.InRange v) : (r.shift k).InRange (v + k) := by
  simp only [InRange, shift] at *
  omega

theorem inBoundsOf_implies_validIdx {r : IntRange} {arrLen : Nat} {v : Int}
    (hb : r.InBoundsOf arrLen) (hv : r.InRange v) :
    0 ≤ v ∧ v < (arrLen : Int) := by
  unfold InBoundsOf InRange at *
  omega

theorem subsumes_preserves_inBounds {sub sup : IntRange} {arrLen : Nat}
    (hsub : sub.Subsumes sup) (hb : sup.InBoundsOf arrLen) :
    sub.InBoundsOf arrLen := by
  unfold Subsumes InBoundsOf at *
  omega

end IntRange

/-! ## Section 2: Checked vs. Elided Array Indexing & Callee Body Semantics -/

/-- Runtime outcome of checked array-indexing execution. -/
inductive ExecResult where
  | ok (val : Int)
  | oobTrap
  deriving DecidableEq, Repr

/-- Exact in-bounds predicate for an integer index into `arr`. -/
def InBoundsAccess (arr : List Int) (idx : Int) : Prop :=
  0 ≤ idx ∧ idx < (arr.length : Int)

/-- Runtime-checked array load (`arr[idx]`) trapping `.oobTrap` on out-of-bounds indices. -/
def checkedGet (arr : List Int) (idx : Int) : ExecResult :=
  if decide (0 ≤ idx ∧ idx < (arr.length : Int)) then
    .ok (arr.getD idx.toNat 0)
  else
    .oobTrap

/-- Bounds-check-elided array load used by the backend once S76 static verification passes. -/
def elidedGet (arr : List Int) (idx : Int) : Int :=
  arr.getD idx.toNat 0

theorem checkedGet_eq_elided_of_inBounds (arr : List Int) (idx : Int)
    (h : InBoundsAccess arr idx) :
    checkedGet arr idx = .ok (elidedGet arr idx) := by
  unfold checkedGet elidedGet InBoundsAccess at *
  simp [h.1, h.2]

theorem checkedGet_oobTrap_of_neg (arr : List Int) (idx : Int) (h : idx < 0) :
    checkedGet arr idx = .oobTrap := by
  unfold checkedGet
  have hnot : ¬ (0 ≤ idx ∧ idx < (arr.length : Int)) := by omega
  simp [hnot]

theorem checkedGet_oobTrap_of_ge_len (arr : List Int) (idx : Int)
    (h : (arr.length : Int) ≤ idx) :
    checkedGet arr idx = .oobTrap := by
  unfold checkedGet
  have hnot : ¬ (0 ≤ idx ∧ idx < (arr.length : Int)) := by omega
  simp [hnot]

/-- A single array access `arr[param[paramIdx] + offset]` inside a callee body. -/
structure BodyAccess where
  paramIdx : Nat
  offset   : Int := 0
  deriving DecidableEq, Repr

/-- A callee body parameterized by declared parameter ranges `params` and a list of
    array accesses against a buffer of static length `arrLen`. -/
structure CalleeBody where
  params   : List IntRange
  accesses : List BodyAccess
  arrLen   : Nat
  deriving DecidableEq, Repr

/-- Static well-typedness of a single body access against declared parameter ranges. -/
def accessWellTyped (params : List IntRange) (arrLen : Nat) (acc : BodyAccess) : Bool :=
  match params[acc.paramIdx]? with
  | some pr => (pr.shift acc.offset).inBoundsOf arrLen
  | none    => false

/-- Static well-typedness of a callee body: every array access is proven in-bounds
    from the callee's declared parameter ranges alone (allowing bounds-check elision). -/
def bodyWellTyped (body : CalleeBody) : Bool :=
  body.accesses.all (accessWellTyped body.params body.arrLen)

/-- Runtime-checked evaluation of a sequence of array accesses (summing the loaded elements,
    short-circuiting to `.oobTrap` on the first out-of-bounds index). -/
def evalAccessesChecked (arr : List Int) (env : List Int) : List BodyAccess → ExecResult
  | [] => .ok 0
  | acc :: rest =>
      let idx := env.getD acc.paramIdx 0 + acc.offset
      match checkedGet arr idx with
      | .oobTrap => .oobTrap
      | .ok v =>
          match evalAccessesChecked arr env rest with
          | .oobTrap => .oobTrap
          | .ok s    => .ok (v + s)

/-- Bounds-check-elided evaluation of a sequence of array accesses. -/
def evalAccessesElided (arr : List Int) (env : List Int) : List BodyAccess → Int
  | [] => 0
  | acc :: rest =>
      let idx := env.getD acc.paramIdx 0 + acc.offset
      elidedGet arr idx + evalAccessesElided arr env rest

/-- Propositional environment satisfaction: `env` matches `params` in length and every
    argument value lies inside its declared parameter range. -/
def EnvSatisfiesParams (env : List Int) (params : List IntRange) : Prop :=
  env.length = params.length ∧
    ∀ (i : Nat) (h : i < params.length),
      (params[i]).InRange (env.getD i 0)

theorem accessWellTyped_sound {params : List IntRange} {arrLen : Nat} {acc : BodyAccess}
    {arr env : List Int}
    (hwt : accessWellTyped params arrLen acc = true)
    (hlen : arr.length = arrLen)
    (henv : EnvSatisfiesParams env params) :
    InBoundsAccess arr (env.getD acc.paramIdx 0 + acc.offset) := by
  unfold accessWellTyped at hwt
  cases hget : params[acc.paramIdx]? with
  | none => simp [hget] at hwt
  | some pr =>
      simp [hget] at hwt
      have hlt : acc.paramIdx < params.length := by
        cases hcmp : decide (acc.paramIdx < params.length) with
        | true => exact of_decide_eq_true hcmp
        | false =>
            have hge : params.length ≤ acc.paramIdx := by
              have := of_decide_eq_false hcmp; omega
            have hnone : params[acc.paramIdx]? = none := List.getElem?_eq_none hge
            rw [hnone] at hget
            cases hget
      have hpr_eq : params[acc.paramIdx] = pr := by
        have hsome := List.getElem?_eq_getElem hlt
        rw [hsome] at hget
        exact Option.some.inj hget
      have hv : pr.InRange (env.getD acc.paramIdx 0) := by
        rw [← hpr_eq]
        exact henv.2 acc.paramIdx hlt
      have hshift : (pr.shift acc.offset).InRange (env.getD acc.paramIdx 0 + acc.offset) :=
        IntRange.shift_inRange hv
      have hb : (pr.shift acc.offset).InBoundsOf arrLen :=
        (IntRange.inBoundsOf_iff_InBoundsOf _ _).mp hwt
      have hidx := IntRange.inBoundsOf_implies_validIdx hb hshift
      unfold InBoundsAccess
      rw [hlen]
      exact hidx

theorem evalAccesses_elision_sound {params : List IntRange} {arrLen : Nat}
    {arr env : List Int} (accs : List BodyAccess)
    (hwt : accs.all (accessWellTyped params arrLen) = true)
    (hlen : arr.length = arrLen)
    (henv : EnvSatisfiesParams env params) :
    evalAccessesChecked arr env accs = .ok (evalAccessesElided arr env accs) := by
  induction accs with
  | nil => rfl
  | cons acc rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hwt
      have hhead : InBoundsAccess arr (env.getD acc.paramIdx 0 + acc.offset) :=
        accessWellTyped_sound hwt.1 hlen henv
      have hget := checkedGet_eq_elided_of_inBounds arr _ hhead
      have htail := ih hwt.2
      simp only [evalAccessesChecked, evalAccessesElided, hget, htail]

/-- **Core Body Elision Soundness Theorem**:
    If a callee body is statically well-typed against its declared parameter ranges,
    and the caller supplies runtime arguments satisfying those parameter ranges,
    then bounds-check-elided execution equals checked execution and never traps `.oobTrap`. -/
theorem elided_body_sound (body : CalleeBody) (arr env : List Int)
    (hwt : bodyWellTyped body = true)
    (hlen : arr.length = body.arrLen)
    (henv : EnvSatisfiesParams env body.params) :
    evalAccessesChecked arr env body.accesses = .ok (evalAccessesElided arr env body.accesses) :=
  evalAccesses_elision_sound body.accesses hwt hlen henv

/-! ## Section 3: Argument-to-Parameter Range Plans & All 7 S76 Call Forms -/

/-- One argument-to-parameter range obligation at a call site. -/
structure ArgPlan where
  staticRange : IntRange
  paramRange  : IntRange
  deriving DecidableEq, Repr

/-- Executable check that a single argument's static range is subsumed by its target parameter range. -/
def ArgPlan.checked (p : ArgPlan) : Bool :=
  p.staticRange.subsumes p.paramRange

/-- Executable check that every argument-to-parameter obligation in a call plan holds. -/
def checkRangePlan (plan : List ArgPlan) : Bool :=
  plan.all ArgPlan.checked

/-- Build an argument-to-parameter range plan by zipping argument static ranges with
    declared parameter ranges; returns `none` on arity mismatch (fail-closed). -/
def buildRangePlan : List IntRange → List IntRange → Option (List ArgPlan)
  | [], [] => some []
  | a :: as, p :: ps =>
      match buildRangePlan as ps with
      | some rest => some ({ staticRange := a, paramRange := p } :: rest)
      | none      => none
  | _, _ => none

/-- Check an argument range list against a callee's parameter range list (fail-closed on arity mismatch). -/
def checkArgRanges (argRanges paramRanges : List IntRange) : Bool :=
  match buildRangePlan argRanges paramRanges with
  | some plan => checkRangePlan plan
  | none      => false

/-- Runtime values `vals` satisfy their statically inferred argument ranges `argRanges`. -/
def ArgsMatchStatic (vals : List Int) (argRanges : List IntRange) : Prop :=
  EnvSatisfiesParams vals argRanges

theorem buildRangePlan_length {argRanges paramRanges : List IntRange} {plan : List ArgPlan}
    (hb : buildRangePlan argRanges paramRanges = some plan) :
    argRanges.length = paramRanges.length ∧
      plan.map ArgPlan.staticRange = argRanges ∧
      plan.map ArgPlan.paramRange = paramRanges := by
  induction argRanges generalizing paramRanges plan with
  | nil =>
      cases paramRanges with
      | nil =>
          simp [buildRangePlan] at hb
          subst hb
          simp
      | cons p ps => simp [buildRangePlan] at hb
  | cons a as ih =>
      cases paramRanges with
      | nil => simp [buildRangePlan] at hb
      | cons p ps =>
          simp only [buildRangePlan] at hb
          cases hrest : buildRangePlan as ps with
          | none => simp [hrest] at hb
          | some rest =>
              simp [hrest] at hb
              subst hb
              have h := ih hrest
              simp [h.1, h.2.1, h.2.2]

theorem checkRangePlan_sound (plan : List ArgPlan) (vals : List Int)
    (hchk : checkRangePlan plan = true)
    (hvals : EnvSatisfiesParams vals (plan.map ArgPlan.staticRange)) :
    EnvSatisfiesParams vals (plan.map ArgPlan.paramRange) := by
  rcases hvals with ⟨hlen, hmem⟩
  constructor
  · simpa [List.length_map] using hlen
  · intro i hi
    have hi' : i < plan.length := by simpa [List.length_map] using hi
    have hv : (plan[i].staticRange).InRange (vals.getD i 0) := by
      have h0 := hmem i (by simpa [List.length_map] using hi')
      simpa using h0
    have hall : ∀ p ∈ plan, p.checked = true := List.all_eq_true.mp hchk
    have hp : (plan[i]).checked = true := hall (plan[i]) (List.getElem_mem hi')
    have hsub : (plan[i].staticRange).Subsumes (plan[i].paramRange) :=
      (IntRange.subsumes_iff_Subsumes _ _).mp hp
    have hres := IntRange.subsumes_sound hsub hv
    simpa using hres

theorem checkArgRanges_sound (argRanges paramRanges : List IntRange) (vals : List Int)
    (hchk : checkArgRanges argRanges paramRanges = true)
    (hvals : ArgsMatchStatic vals argRanges) :
    EnvSatisfiesParams vals paramRanges := by
  unfold checkArgRanges at hchk
  cases hb : buildRangePlan argRanges paramRanges with
  | none => simp [hb] at hchk
  | some plan =>
      simp [hb] at hchk
      have ⟨_, hst, hpm⟩ := buildRangePlan_length hb
      rw [← hpm]
      apply checkRangePlan_sound plan vals hchk
      rw [hst]
      exact hvals

/-- Exact mirror of `hof_callback_spec_aux` from `zed/selfhost/stage1_driver/static_range_nested_aux.zed`.
    Returns `(cbArgIdx, elemParam1, elemParam2, accParam)` where `-1` means unused slot. -/
inductive HofKind where
  | map
  | filter
  | sortBy
  | foldl
  | foldr
  | scan
  | reduce
  deriving DecidableEq, Repr

def hofCallbackSpec (kind : HofKind) (argc : Nat) : Int × Int × Int × Int :=
  let isL := (kind == .foldl || kind == .scan) && argc >= 2
  let isPair := kind == .reduce || (kind == .scan && argc == 1) || kind == .sortBy
  if isL then (1, 1, -1, 0)
  else if kind == .foldr && argc >= 2 then (1, 0, -1, 1)
  else if isPair then (0, 0, 1, -1)
  else (0, 0, -1, -1)

/-- The 7 S76 call forms whose static parameter-range enforcement is formalized here. -/
inductive CallForm where
  /-- Regular struct method call `recv.m(args...)` (and mutable `recv*.m(args...)`). -/
  | methodCall
      (argRanges : List IntRange)
      (body      : CalleeBody)
  /-- UFCS free-function call `recv.f(args...)` desugared to `f(recv, args...)`. -/
  | ufcsCall
      (recvRange : IntRange)
      (argRanges : List IntRange)
      (body      : CalleeBody)
  /-- Infix operator call `lhs ~op~ rhs` desugared to `op(lhs, rhs)`. -/
  | infixCall
      (lhsRange : IntRange)
      (rhsRange : IntRange)
      (body     : CalleeBody)
  /-- Receiver self-method call `this.m(args...)` inside an enclosing struct method. -/
  | thisMethodCall
      (thisFieldRange : IntRange)
      (argRanges      : List IntRange)
      (body           : CalleeBody)
  /-- Lambda-wrapped method call `(x => recv.m(x))(arg)` with optional explicit lambda parameter range. -/
  | lambdaWrapped
      (argRange      : IntRange)
      (lamParamRange : Option IntRange)
      (body          : CalleeBody)
  /-- Higher-order `xs.sortBy((a, b) => body)` with receiver element range `elemRange`. -/
  | sortByHof
      (elemRange : IntRange)
      (body      : CalleeBody)
  /-- Higher-order `xs.scan(init, (acc, x) => body)` (when `initRange = some r`) or
      1-arg `xs.scan((a, b) => body)` (when `initRange = none`), with step output range `stepOutRange`. -/
  | scanHof
      (elemRange    : IntRange)
      (initRange    : Option IntRange)
      (stepOutRange : IntRange)
      (body         : CalleeBody)
  deriving DecidableEq, Repr

/-- S76 static parameter-range checker for all 7 call forms. -/
def checkCallSite : CallForm → Bool
  | .methodCall argRanges body =>
      checkArgRanges argRanges body.params
  | .ufcsCall recvRange argRanges body =>
      checkArgRanges (recvRange :: argRanges) body.params
  | .infixCall lhsRange rhsRange body =>
      checkArgRanges [lhsRange, rhsRange] body.params
  | .thisMethodCall _thisFieldRange argRanges body =>
      checkArgRanges argRanges body.params
  | .lambdaWrapped argRange lamParamRange body =>
      match lamParamRange with
      | some lr =>
          argRange.subsumes lr && checkArgRanges [lr] body.params
      | none =>
          checkArgRanges [argRange] body.params
  | .sortByHof elemRange body =>
      -- `hofCallbackSpec .sortBy 1 = (0, 0, 1, -1)`: both element params 0 and 1 checked against `elemRange`
      checkArgRanges [elemRange, elemRange] body.params
  | .scanHof elemRange (some initRange) stepOutRange body =>
      -- `hofCallbackSpec .scan 2 = (1, 1, -1, 0)`: param 0 is `acc` (checked against `initRange` and `stepOutRange`),
      -- param 1 is `elem` (checked against `elemRange`).
      match body.params with
      | [accP, elemP] =>
          initRange.subsumes accP &&
          stepOutRange.subsumes accP &&
          elemRange.subsumes elemP
      | _ => false
  | .scanHof elemRange none stepOutRange body =>
      -- `hofCallbackSpec .scan 1 = (0, 0, 1, -1)`: both params 0 and 1 checked against `elemRange`,
      -- and `stepOutRange` preserved into param 0 across scan steps.
      match body.params with
      | [accP, elemP] =>
          elemRange.subsumes accP &&
          stepOutRange.subsumes accP &&
          elemRange.subsumes elemP
      | _ => false

/-! ### Per-Form Soundness Theorems -/

/-- **Theorem 1 (Struct Method Call Soundness)**:
    Checked `recv.m(args...)` guarantees elided bounds checks in `m`'s body never trap OOB. -/
theorem methodCall_range_elision_sound
    (argRanges : List IntRange) (body : CalleeBody) (arr vals : List Int)
    (hchk : checkCallSite (.methodCall argRanges body) = true)
    (hwt : bodyWellTyped body = true)
    (hlen : arr.length = body.arrLen)
    (hvals : ArgsMatchStatic vals argRanges) :
    evalAccessesChecked arr vals body.accesses = .ok (evalAccessesElided arr vals body.accesses) := by
  have henv := checkArgRanges_sound argRanges body.params vals hchk hvals
  exact elided_body_sound body arr vals hwt hlen henv

/-- **Theorem 2 (UFCS Call Soundness)**:
    Checked `recv.f(args...)` (checking BOTH receiver and explicit args) guarantees
    elided bounds checks in `f`'s body never trap OOB. -/
theorem ufcsCall_range_elision_sound
    (recvRange : IntRange) (argRanges : List IntRange) (body : CalleeBody)
    (arr : List Int) (recvVal : Int) (argVals : List Int)
    (hchk : checkCallSite (.ufcsCall recvRange argRanges body) = true)
    (hwt : bodyWellTyped body = true)
    (hlen : arr.length = body.arrLen)
    (hvals : ArgsMatchStatic (recvVal :: argVals) (recvRange :: argRanges)) :
    evalAccessesChecked arr (recvVal :: argVals) body.accesses =
      .ok (evalAccessesElided arr (recvVal :: argVals) body.accesses) := by
  have henv := checkArgRanges_sound (recvRange :: argRanges) body.params (recvVal :: argVals) hchk hvals
  exact elided_body_sound body arr (recvVal :: argVals) hwt hlen henv

/-- **Theorem 3 (Infix Call Soundness)**:
    Checked `lhs ~op~ rhs` (checking BOTH `lhs` and `rhs`) guarantees elided bounds
    checks in `op`'s body never trap OOB. -/
theorem infixCall_range_elision_sound
    (lhsRange rhsRange : IntRange) (body : CalleeBody)
    (arr : List Int) (lhsVal rhsVal : Int)
    (hchk : checkCallSite (.infixCall lhsRange rhsRange body) = true)
    (hwt : bodyWellTyped body = true)
    (hlen : arr.length = body.arrLen)
    (hlhs : lhsRange.InRange lhsVal)
    (hrhs : rhsRange.InRange rhsVal) :
    evalAccessesChecked arr [lhsVal, rhsVal] body.accesses =
      .ok (evalAccessesElided arr [lhsVal, rhsVal] body.accesses) := by
  have hvals : ArgsMatchStatic [lhsVal, rhsVal] [lhsRange, rhsRange] := by
    refine ⟨rfl, ?_⟩
    intro i hi
    match i with
    | 0 => simpa using hlhs
    | 1 => simpa using hrhs
    | i + 2 => simp at hi; omega
  have henv := checkArgRanges_sound [lhsRange, rhsRange] body.params [lhsVal, rhsVal] hchk hvals
  exact elided_body_sound body arr [lhsVal, rhsVal] hwt hlen henv

/-- **Theorem 4 (`this.m()` Self-Method Call Soundness)**:
    Checked `this.m(args...)` guarantees elided bounds checks in `m`'s body never trap OOB. -/
theorem thisMethodCall_range_elision_sound
    (thisFieldRange : IntRange) (argRanges : List IntRange) (body : CalleeBody)
    (arr vals : List Int)
    (hchk : checkCallSite (.thisMethodCall thisFieldRange argRanges body) = true)
    (hwt : bodyWellTyped body = true)
    (hlen : arr.length = body.arrLen)
    (hvals : ArgsMatchStatic vals argRanges) :
    evalAccessesChecked arr vals body.accesses = .ok (evalAccessesElided arr vals body.accesses) := by
  have henv := checkArgRanges_sound argRanges body.params vals hchk hvals
  exact elided_body_sound body arr vals hwt hlen henv

/-- **Theorem 5 (Lambda-Wrapped Method Call Soundness)**:
    Checked `(x => recv.m(x))(arg)` — both with an explicit lambda parameter range
    (via transitivity of range subsumption) and with an untyped lambda parameter —
    guarantees elided bounds checks in `m`'s body never trap OOB. -/
theorem lambdaWrapped_method_range_elision_sound
    (argRange : IntRange) (lamParamRange : Option IntRange) (body : CalleeBody)
    (arr : List Int) (argVal : Int)
    (hchk : checkCallSite (.lambdaWrapped argRange lamParamRange body) = true)
    (hwt : bodyWellTyped body = true)
    (hlen : arr.length = body.arrLen)
    (harg : argRange.InRange argVal) :
    evalAccessesChecked arr [argVal] body.accesses =
      .ok (evalAccessesElided arr [argVal] body.accesses) := by
  cases lamParamRange with
  | none =>
      have hvals : ArgsMatchStatic [argVal] [argRange] := by
        refine ⟨rfl, ?_⟩
        intro i hi
        match i with
        | 0 => simpa using harg
        | i + 1 => simp at hi
      have henv := checkArgRanges_sound [argRange] body.params [argVal] hchk hvals
      exact elided_body_sound body arr [argVal] hwt hlen henv
  | some lr =>
      simp only [checkCallSite, Bool.and_eq_true] at hchk
      have hsub : argRange.Subsumes lr := (IntRange.subsumes_iff_Subsumes _ _).mp hchk.1
      have hlr : lr.InRange argVal := IntRange.subsumes_sound hsub harg
      have hvals : ArgsMatchStatic [argVal] [lr] := by
        refine ⟨rfl, ?_⟩
        intro i hi
        match i with
        | 0 => simpa using hlr
        | i + 1 => simp at hi
      have henv := checkArgRanges_sound [lr] body.params [argVal] hchk.2 hvals
      exact elided_body_sound body arr [argVal] hwt hlen henv

/-- **Theorem 6 (`.sortBy` Pairwise Callback Soundness)**:
    Checked `xs.sortBy((a, b) => body)` guarantees that for ANY two elements `a, b ∈ xs`,
    elided bounds checks in the comparator body never trap OOB. -/
theorem sortByHof_range_elision_sound
    (elemRange : IntRange) (body : CalleeBody) (arr xs : List Int)
    (hchk : checkCallSite (.sortByHof elemRange body) = true)
    (hwt : bodyWellTyped body = true)
    (hlen : arr.length = body.arrLen)
    (hxs : ∀ x ∈ xs, elemRange.InRange x) :
    ∀ a ∈ xs, ∀ b ∈ xs,
      evalAccessesChecked arr [a, b] body.accesses =
        .ok (evalAccessesElided arr [a, b] body.accesses) := by
  intro a ha b hb
  have hvals : ArgsMatchStatic [a, b] [elemRange, elemRange] := by
    refine ⟨rfl, ?_⟩
    intro i hi
    match i with
    | 0 => simpa using hxs a ha
    | 1 => simpa using hxs b hb
    | i + 2 => simp at hi; omega
  have henv := checkArgRanges_sound [elemRange, elemRange] body.params [a, b] hchk hvals
  exact elided_body_sound body arr [a, b] hwt hlen henv

/-- Checked execution trace of `xs.scan(init, (acc, x) => stepFn acc x)` where each step
    evaluates the callback body's array accesses with runtime bounds checks. -/
def evalScanChecked (arr : List Int) (body : CalleeBody)
    (stepFn : Int → Int → Int) : Int → List Int → Option (List Int)
  | acc, [] => some [acc]
  | acc, x :: rest =>
      match evalAccessesChecked arr [acc, x] body.accesses with
      | .oobTrap => none
      | .ok _ =>
          let nextAcc := stepFn acc x
          match evalScanChecked arr body stepFn nextAcc rest with
          | none => none
          | some tl => some (acc :: tl)

/-- Elided execution trace of `xs.scan(init, (acc, x) => stepFn acc x)`. -/
def evalScanElided (stepFn : Int → Int → Int) : Int → List Int → List Int
  | acc, [] => [acc]
  | acc, x :: rest => acc :: evalScanElided stepFn (stepFn acc x) rest

/-- Helper: build `EnvSatisfiesParams [a, b] [p0, p1]` from individual memberships. -/
theorem envSatisfies_pair {a b : Int} {p0 p1 : IntRange}
    (ha : p0.InRange a) (hb : p1.InRange b) :
    EnvSatisfiesParams [a, b] [p0, p1] := by
  refine ⟨rfl, ?_⟩
  intro i hi
  match i with
  | 0 => simpa using ha
  | 1 => simpa using hb
  | i + 2 => simp at hi; omega

/-- **Theorem 7 (2-Arg `.scan` Inductive Soundness)**:
    For any input list `xs` of arbitrary length, if `xs.scan(init, (acc, x) => body)`
    passes S76 checking and the step function's output respects `stepOutRange`,
    then EVERY iteration of `scan` executes OOB-free with elided bounds checks matching
    checked execution exactly. -/
theorem scanHof_twoArg_inductive_sound
    (elemRange initRange stepOutRange : IntRange)
    (body : CalleeBody) (arr : List Int) (stepFn : Int → Int → Int)
    (hchk : checkCallSite (.scanHof elemRange (some initRange) stepOutRange body) = true)
    (hwt : bodyWellTyped body = true)
    (hlen : arr.length = body.arrLen)
    (hstep : ∀ (p0 p1 : IntRange) (acc x : Int), body.params = [p0, p1] →
        p0.InRange acc → p1.InRange x → stepOutRange.InRange (stepFn acc x))
    (init : Int) (hinit : initRange.InRange init)
    (xs : List Int) (hxs : ∀ x ∈ xs, elemRange.InRange x) :
    evalScanChecked arr body stepFn init xs = some (evalScanElided stepFn init xs) := by
  unfold checkCallSite at hchk
  cases hparams : body.params with
  | nil => simp [hparams] at hchk
  | cons accP rest1 =>
      cases rest1 with
      | nil => simp [hparams] at hchk
      | cons elemP rest2 =>
          cases rest2 with
          | cons _ _ => simp [hparams] at hchk
          | nil =>
              simp only [hparams, Bool.and_eq_true] at hchk
              have hInitSub : initRange.Subsumes accP :=
                (IntRange.subsumes_iff_Subsumes _ _).mp hchk.1.1
              have hStepSub : stepOutRange.Subsumes accP :=
                (IntRange.subsumes_iff_Subsumes _ _).mp hchk.1.2
              have hElemSub : elemRange.Subsumes elemP :=
                (IntRange.subsumes_iff_Subsumes _ _).mp hchk.2
              have hAcc0 : accP.InRange init := IntRange.subsumes_sound hInitSub hinit
              suffices ∀ (acc : Int) (ys : List Int),
                  accP.InRange acc →
                  (∀ y ∈ ys, elemRange.InRange y) →
                  evalScanChecked arr body stepFn acc ys = some (evalScanElided stepFn acc ys) by
                exact this init xs hAcc0 hxs
              intro acc ys
              induction ys generalizing acc with
              | nil =>
                  intro _ _
                  rfl
              | cons y tl ih =>
                  intro hAcc hYs
                  have hyElem : elemP.InRange y :=
                    IntRange.subsumes_sound hElemSub (hYs y (List.mem_cons_self ..))
                  have henv : EnvSatisfiesParams [acc, y] body.params := by
                    rw [hparams]
                    exact envSatisfies_pair hAcc hyElem
                  have hbodyOk := elided_body_sound body arr [acc, y] hwt hlen henv
                  have hNextOut : stepOutRange.InRange (stepFn acc y) :=
                    hstep accP elemP acc y hparams hAcc hyElem
                  have hNextAcc : accP.InRange (stepFn acc y) :=
                    IntRange.subsumes_sound hStepSub hNextOut
                  have htl : ∀ z ∈ tl, elemRange.InRange z :=
                    fun z hz => hYs z (List.mem_cons_of_mem y hz)
                  have hrec := ih (stepFn acc y) hNextAcc htl
                  simp only [evalScanChecked, evalScanElided, hbodyOk, hrec]

/-- **Theorem 8 (1-Arg `.scan` Inductive Soundness)**:
    For any non-empty list `x0 :: xs`, if 1-arg `xs.scan((a, b) => body)` passes S76
    checking and the step output respects `stepOutRange`, then every iteration executes
    OOB-free with elided bounds checks matching checked execution. -/
theorem scanHof_oneArg_inductive_sound
    (elemRange stepOutRange : IntRange)
    (body : CalleeBody) (arr : List Int) (stepFn : Int → Int → Int)
    (hchk : checkCallSite (.scanHof elemRange none stepOutRange body) = true)
    (hwt : bodyWellTyped body = true)
    (hlen : arr.length = body.arrLen)
    (hstep : ∀ (p0 p1 : IntRange) (acc x : Int), body.params = [p0, p1] →
        p0.InRange acc → p1.InRange x → stepOutRange.InRange (stepFn acc x))
    (x0 : Int) (xs : List Int)
    (hxs : ∀ x ∈ x0 :: xs, elemRange.InRange x) :
    evalScanChecked arr body stepFn x0 xs = some (evalScanElided stepFn x0 xs) := by
  have hchk2 : checkCallSite (.scanHof elemRange (some elemRange) stepOutRange body) = true := by
    unfold checkCallSite at hchk ⊢
    exact hchk
  have hx0 : elemRange.InRange x0 := hxs x0 (List.mem_cons_self ..)
  have htl : ∀ x ∈ xs, elemRange.InRange x := fun x hx => hxs x (List.mem_cons_of_mem x0 hx)
  exact scanHof_twoArg_inductive_sound elemRange elemRange stepOutRange body arr stepFn
    hchk2 hwt hlen hstep x0 hx0 xs htl

/-- **Master Unified Dispatch Theorem (`s76_all_call_forms_elision_sound`)**:
    Single unified soundness theorem covering every single-step invocation of all 7
    S76 call forms (`methodCall`, `ufcsCall`, `infixCall`, `thisMethodCall`,
    `lambdaWrapped`, `sortByHof`, and 1-arg/2-arg `scanHof`). -/
def CallForm.body : CallForm → CalleeBody
  | .methodCall _ b => b
  | .ufcsCall _ _ b => b
  | .infixCall _ _ b => b
  | .thisMethodCall _ _ b => b
  | .lambdaWrapped _ _ b => b
  | .sortByHof _ b => b
  | .scanHof _ _ _ b => b

def CallForm.RuntimeArgsValid : CallForm → List Int → Prop
  | .methodCall argRanges _, vals =>
      ArgsMatchStatic vals argRanges
  | .ufcsCall recvRange argRanges _, vals =>
      ArgsMatchStatic vals (recvRange :: argRanges)
  | .infixCall lhsRange rhsRange _, vals =>
      ArgsMatchStatic vals [lhsRange, rhsRange]
  | .thisMethodCall _ argRanges _, vals =>
      ArgsMatchStatic vals argRanges
  | .lambdaWrapped argRange _ _, vals =>
      ArgsMatchStatic vals [argRange]
  | .sortByHof elemRange _, vals =>
      ArgsMatchStatic vals [elemRange, elemRange]
  | .scanHof elemRange (some initRange) _ _, vals =>
      ArgsMatchStatic vals [initRange, elemRange]
  | .scanHof elemRange none _ _, vals =>
      ArgsMatchStatic vals [elemRange, elemRange]

theorem s76_all_call_forms_elision_sound (cf : CallForm) (arr vals : List Int)
    (hchk : checkCallSite cf = true)
    (hwt : bodyWellTyped cf.body = true)
    (hlen : arr.length = cf.body.arrLen)
    (hvals : cf.RuntimeArgsValid vals) :
    evalAccessesChecked arr vals cf.body.accesses =
      .ok (evalAccessesElided arr vals cf.body.accesses) := by
  cases cf with
  | methodCall argRanges body =>
      exact methodCall_range_elision_sound argRanges body arr vals hchk hwt hlen hvals
  | ufcsCall recvRange argRanges body =>
      have henv := checkArgRanges_sound (recvRange :: argRanges) body.params vals hchk hvals
      exact elided_body_sound body arr vals hwt hlen henv
  | infixCall lhsRange rhsRange body =>
      have henv := checkArgRanges_sound [lhsRange, rhsRange] body.params vals hchk hvals
      exact elided_body_sound body arr vals hwt hlen henv
  | thisMethodCall thisFieldRange argRanges body =>
      exact thisMethodCall_range_elision_sound thisFieldRange argRanges body arr vals hchk hwt hlen hvals
  | lambdaWrapped argRange lamParamRange body =>
      rcases hvals with ⟨hvlen, hvmem⟩
      cases vals with
      | nil => simp at hvlen
      | cons v rest =>
          cases rest with
          | cons _ _ => simp at hvlen
          | nil =>
              have hv : argRange.InRange v := by
                have h0 := hvmem 0 (by simp)
                simpa using h0
              exact lambdaWrapped_method_range_elision_sound argRange lamParamRange body arr v
                hchk hwt hlen hv
  | sortByHof elemRange body =>
      have henv := checkArgRanges_sound [elemRange, elemRange] body.params vals hchk hvals
      exact elided_body_sound body arr vals hwt hlen henv
  | scanHof elemRange initOpt stepOutRange body =>
      cases initOpt with
      | some initRange =>
          unfold checkCallSite at hchk
          cases hparams : body.params with
          | nil => simp [hparams] at hchk
          | cons accP r1 =>
              cases r1 with
              | nil => simp [hparams] at hchk
              | cons elemP r2 =>
                  cases r2 with
                  | cons _ _ => simp [hparams] at hchk
                  | nil =>
                      simp only [hparams, Bool.and_eq_true] at hchk
                      rcases hvals with ⟨hvlen, hvmem⟩
                      have h0 : initRange.InRange (vals.getD 0 0) := by
                        simpa using hvmem 0 (by simp)
                      have h1 : elemRange.InRange (vals.getD 1 0) := by
                        simpa using hvmem 1 (by simp)
                      have ha : accP.InRange (vals.getD 0 0) :=
                        IntRange.subsumes_sound ((IntRange.subsumes_iff_Subsumes _ _).mp hchk.1.1) h0
                      have he : elemP.InRange (vals.getD 1 0) :=
                        IntRange.subsumes_sound ((IntRange.subsumes_iff_Subsumes _ _).mp hchk.2) h1
                      have henv : EnvSatisfiesParams vals body.params := by
                        rw [hparams]
                        refine ⟨by simpa using hvlen, ?_⟩
                        intro i hi
                        match i with
                        | 0 => simpa using ha
                        | 1 => simpa using he
                        | i + 2 => simp at hi; omega
                      exact elided_body_sound body arr vals hwt hlen henv
      | none =>
          unfold checkCallSite at hchk
          cases hparams : body.params with
          | nil => simp [hparams] at hchk
          | cons accP r1 =>
              cases r1 with
              | nil => simp [hparams] at hchk
              | cons elemP r2 =>
                  cases r2 with
                  | cons _ _ => simp [hparams] at hchk
                  | nil =>
                      simp only [hparams, Bool.and_eq_true] at hchk
                      rcases hvals with ⟨hvlen, hvmem⟩
                      have h0 : elemRange.InRange (vals.getD 0 0) := by
                        simpa using hvmem 0 (by simp)
                      have h1 : elemRange.InRange (vals.getD 1 0) := by
                        simpa using hvmem 1 (by simp)
                      have ha : accP.InRange (vals.getD 0 0) :=
                        IntRange.subsumes_sound ((IntRange.subsumes_iff_Subsumes _ _).mp hchk.1.1) h0
                      have he : elemP.InRange (vals.getD 1 0) :=
                        IntRange.subsumes_sound ((IntRange.subsumes_iff_Subsumes _ _).mp hchk.2) h1
                      have henv : EnvSatisfiesParams vals body.params := by
                        rw [hparams]
                        refine ⟨by simpa using hvlen, ?_⟩
                        intro i hi
                        match i with
                        | 0 => simpa using ha
                        | 1 => simpa using he
                        | i + 2 => simp at hi; omega
                      exact elided_body_sound body arr vals hwt hlen henv

/-! ## Section 4: Negative-Control Refutation Theorems (`¬ ...`) -/

/-- Shared 4-element table `arr` (`len = 4`, valid indices `0..=3`) for concrete counterexamples. -/
def sampleTable : List Int := [10, 20, 30, 40]

/-- Valid index range `[0..=3]` for `sampleTable`. -/
def idx03 : IntRange := { lo := 0, hi := 3 }

/-- Unchecked wider range `[0..=10]` containing OOB index `7`. -/
def wide010 : IntRange := { lo := 0, hi := 10 }

/-- Single-parameter well-typed callee body reading `arr[p0]`. -/
def unaryIdxBody : CalleeBody :=
  { params := [idx03], accesses := [{ paramIdx := 0 }], arrLen := 4 }

/-- Two-parameter well-typed callee body reading `arr[p0] + arr[p1]`. -/
def binaryIdxBody : CalleeBody :=
  { params := [idx03, idx03], accesses := [{ paramIdx := 0 }, { paramIdx := 1 }], arrLen := 4 }

/-- Buggy checker 1: skips range checking on regular struct `.methodCall`. -/
def buggyCheckerSkipMethod : CallForm → Bool
  | .methodCall _ _ => true
  | cf              => checkCallSite cf

/-- Buggy checker 2: checks explicit args of `.ufcsCall` but skips checking the prepended receiver. -/
def buggyCheckerSkipUfcsRecv : CallForm → Bool
  | .ufcsCall _ argRanges body =>
      match body.params with
      | _ :: tailParams => checkArgRanges argRanges tailParams
      | [] => false
  | cf => checkCallSite cf

/-- Buggy checker 3: checks `lhs` of `.infixCall` but skips checking `rhs`. -/
def buggyCheckerSkipInfixRhs : CallForm → Bool
  | .infixCall lhsRange _ body =>
      match body.params with
      | [p0, _] => lhsRange.subsumes p0
      | _ => false
  | cf => checkCallSite cf

/-- Buggy checker 4: skips range checking on `this.m(args)` self-method calls. -/
def buggyCheckerSkipThisMethod : CallForm → Bool
  | .thisMethodCall _ _ _ => true
  | cf                    => checkCallSite cf

/-- Buggy checker 5: skips range checking on lambda-wrapped method calls `(x => recv.m(x))(arg)`. -/
def buggyCheckerSkipLambdaWrapped : CallForm → Bool
  | .lambdaWrapped _ _ _ => true
  | cf                   => checkCallSite cf

/-- Buggy checker 6: checks `ep1 = 0` of `.sortBy` callback but skips `ep2 = 1`. -/
def buggyCheckerSkipSortBySecond : CallForm → Bool
  | .sortByHof elemRange body =>
      match body.params with
      | [p0, _] => elemRange.subsumes p0
      | _ => false
  | cf => checkCallSite cf

/-- Buggy checker 7: checks element param of `.scan` but skips checking `initRange` against `accP`. -/
def buggyCheckerSkipScanInit : CallForm → Bool
  | .scanHof elemRange (some _) stepOutRange body =>
      match body.params with
      | [accP, elemP] => stepOutRange.subsumes accP && elemRange.subsumes elemP
      | _ => false
  | cf => checkCallSite cf

/-- **Negative Control 1 (`nc1_buggy_method_skip_causes_oob`)**:
    If `.methodCall` skips static parameter-range checking, a well-typed method body
    passes the buggy checker yet traps `.oobTrap` at runtime on `arg = 7`. -/
theorem nc1_buggy_method_skip_causes_oob :
    ¬ (∀ (cf : CallForm) (arr vals : List Int),
        buggyCheckerSkipMethod cf = true →
        bodyWellTyped cf.body = true →
        arr.length = cf.body.arrLen →
        cf.RuntimeArgsValid vals →
        evalAccessesChecked arr vals cf.body.accesses ≠ .oobTrap) := by
  intro h
  let cf := CallForm.methodCall [wide010] unaryIdxBody
  have hbug : buggyCheckerSkipMethod cf = true := rfl
  have hwt : bodyWellTyped cf.body = true := by decide
  have hlen : sampleTable.length = cf.body.arrLen := rfl
  have hval : cf.RuntimeArgsValid [7] := by
    refine ⟨rfl, ?_⟩
    intro i hi
    match i with
    | 0 => simp [wide010, IntRange.InRange]
    | i + 1 => simp at hi
  have hoob : evalAccessesChecked sampleTable [7] cf.body.accesses = .oobTrap := by decide
  exact h cf sampleTable [7] hbug hwt hlen hval hoob

/-- **Negative Control 2 (`nc2_buggy_ufcs_skip_causes_oob`)**:
    If `.ufcsCall` checks explicit args but skips the receiver (`recv.f(arg)`),
    a well-typed UFCS callee traps `.oobTrap` on out-of-range receiver `recv = 7`. -/
theorem nc2_buggy_ufcs_skip_causes_oob :
    ¬ (∀ (cf : CallForm) (arr vals : List Int),
        buggyCheckerSkipUfcsRecv cf = true →
        bodyWellTyped cf.body = true →
        arr.length = cf.body.arrLen →
        cf.RuntimeArgsValid vals →
        evalAccessesChecked arr vals cf.body.accesses ≠ .oobTrap) := by
  intro h
  let cf := CallForm.ufcsCall wide010 [idx03] binaryIdxBody
  have hbug : buggyCheckerSkipUfcsRecv cf = true := by decide
  have hwt : bodyWellTyped cf.body = true := by decide
  have hlen : sampleTable.length = cf.body.arrLen := rfl
  have hval : cf.RuntimeArgsValid [7, 1] := by
    refine ⟨rfl, ?_⟩
    intro i hi
    match i with
    | 0 => simp [wide010, IntRange.InRange]
    | 1 => simp [idx03, IntRange.InRange]
    | i + 2 => simp at hi; omega
  have hoob : evalAccessesChecked sampleTable [7, 1] cf.body.accesses = .oobTrap := by decide
  exact h cf sampleTable [7, 1] hbug hwt hlen hval hoob

/-- **Negative Control 3 (`nc3_buggy_infix_skip_causes_oob`)**:
    If `.infixCall` checks `lhs` but skips `rhs` (`lhs ~op~ rhs`),
    a well-typed infix callee traps `.oobTrap` on out-of-range `rhs = 9`. -/
theorem nc3_buggy_infix_skip_causes_oob :
    ¬ (∀ (cf : CallForm) (arr vals : List Int),
        buggyCheckerSkipInfixRhs cf = true →
        bodyWellTyped cf.body = true →
        arr.length = cf.body.arrLen →
        cf.RuntimeArgsValid vals →
        evalAccessesChecked arr vals cf.body.accesses ≠ .oobTrap) := by
  intro h
  let cf := CallForm.infixCall idx03 wide010 binaryIdxBody
  have hbug : buggyCheckerSkipInfixRhs cf = true := by decide
  have hwt : bodyWellTyped cf.body = true := by decide
  have hlen : sampleTable.length = cf.body.arrLen := rfl
  have hval : cf.RuntimeArgsValid [2, 9] := by
    refine ⟨rfl, ?_⟩
    intro i hi
    match i with
    | 0 => simp [idx03, IntRange.InRange]
    | 1 => simp [wide010, IntRange.InRange]
    | i + 2 => simp at hi; omega
  have hoob : evalAccessesChecked sampleTable [2, 9] cf.body.accesses = .oobTrap := by decide
  exact h cf sampleTable [2, 9] hbug hwt hlen hval hoob

/-- **Negative Control 4 (`nc4_buggy_this_method_skip_causes_oob`)**:
    If `this.m(arg)` skips static parameter-range checking, a well-typed method body
    traps `.oobTrap` at runtime on `arg = 8`. -/
theorem nc4_buggy_this_method_skip_causes_oob :
    ¬ (∀ (cf : CallForm) (arr vals : List Int),
        buggyCheckerSkipThisMethod cf = true →
        bodyWellTyped cf.body = true →
        arr.length = cf.body.arrLen →
        cf.RuntimeArgsValid vals →
        evalAccessesChecked arr vals cf.body.accesses ≠ .oobTrap) := by
  intro h
  let cf := CallForm.thisMethodCall idx03 [wide010] unaryIdxBody
  have hbug : buggyCheckerSkipThisMethod cf = true := rfl
  have hwt : bodyWellTyped cf.body = true := by decide
  have hlen : sampleTable.length = cf.body.arrLen := rfl
  have hval : cf.RuntimeArgsValid [8] := by
    refine ⟨rfl, ?_⟩
    intro i hi
    match i with
    | 0 => simp [wide010, IntRange.InRange]
    | i + 1 => simp at hi
  have hoob : evalAccessesChecked sampleTable [8] cf.body.accesses = .oobTrap := by decide
  exact h cf sampleTable [8] hbug hwt hlen hval hoob

/-- **Negative Control 5 (`nc5_buggy_lambda_wrapped_skip_causes_oob`)**:
    If lambda-wrapped `(x => recv.m(x))(arg)` skips checking, a well-typed wrapped
    method traps `.oobTrap` at runtime on `arg = 6`. -/
theorem nc5_buggy_lambda_wrapped_skip_causes_oob :
    ¬ (∀ (cf : CallForm) (arr vals : List Int),
        buggyCheckerSkipLambdaWrapped cf = true →
        bodyWellTyped cf.body = true →
        arr.length = cf.body.arrLen →
        cf.RuntimeArgsValid vals →
        evalAccessesChecked arr vals cf.body.accesses ≠ .oobTrap) := by
  intro h
  let cf := CallForm.lambdaWrapped wide010 none unaryIdxBody
  have hbug : buggyCheckerSkipLambdaWrapped cf = true := rfl
  have hwt : bodyWellTyped cf.body = true := by decide
  have hlen : sampleTable.length = cf.body.arrLen := rfl
  have hval : cf.RuntimeArgsValid [6] := by
    refine ⟨rfl, ?_⟩
    intro i hi
    match i with
    | 0 => simp [wide010, IntRange.InRange]
    | i + 1 => simp at hi
  have hoob : evalAccessesChecked sampleTable [6] cf.body.accesses = .oobTrap := by decide
  exact h cf sampleTable [6] hbug hwt hlen hval hoob

/-- **Negative Control 6 (`nc6_buggy_sortBy_second_param_skip_causes_oob`)**:
    If `.sortBy((a, b) => ...)` checks only `ep1 = 0` and skips `ep2 = 1` when `p0` is
    wide (`[0..=10]`) and `p1` is narrow (`[0..=3]`), element `5` in `p1` traps `.oobTrap`. -/
theorem nc6_buggy_sortBy_second_param_skip_causes_oob :
    ¬ (∀ (cf : CallForm) (arr vals : List Int),
        buggyCheckerSkipSortBySecond cf = true →
        bodyWellTyped cf.body = true →
        arr.length = cf.body.arrLen →
        cf.RuntimeArgsValid vals →
        evalAccessesChecked arr vals cf.body.accesses ≠ .oobTrap) := by
  intro h
  let asymBody : CalleeBody :=
    { params := [wide010, idx03], accesses := [{ paramIdx := 1 }], arrLen := 4 }
  let cf := CallForm.sortByHof wide010 asymBody
  have hbug : buggyCheckerSkipSortBySecond cf = true := by decide
  have hwt : bodyWellTyped cf.body = true := by decide
  have hlen : sampleTable.length = cf.body.arrLen := rfl
  have hval : cf.RuntimeArgsValid [1, 5] := by
    refine ⟨rfl, ?_⟩
    intro i hi
    match i with
    | 0 => simp [wide010, IntRange.InRange]
    | 1 => simp [wide010, IntRange.InRange]
    | i + 2 => simp at hi; omega
  have hoob : evalAccessesChecked sampleTable [1, 5] cf.body.accesses = .oobTrap := by decide
  exact h cf sampleTable [1, 5] hbug hwt hlen hval hoob

/-- **Negative Control 7 (`nc7_buggy_scan_init_skip_causes_oob`)**:
    If `.scan(init, (acc, x) => ...)` skips checking `initRange` against `accP`,
    an out-of-range initial accumulator `init = 9` traps `.oobTrap` on the very first step. -/
theorem nc7_buggy_scan_init_skip_causes_oob :
    ¬ (∀ (cf : CallForm) (arr vals : List Int),
        buggyCheckerSkipScanInit cf = true →
        bodyWellTyped cf.body = true →
        arr.length = cf.body.arrLen →
        cf.RuntimeArgsValid vals →
        evalAccessesChecked arr vals cf.body.accesses ≠ .oobTrap) := by
  intro h
  let cf := CallForm.scanHof idx03 (some wide010) idx03 binaryIdxBody
  have hbug : buggyCheckerSkipScanInit cf = true := by decide
  have hwt : bodyWellTyped cf.body = true := by decide
  have hlen : sampleTable.length = cf.body.arrLen := rfl
  have hval : cf.RuntimeArgsValid [9, 1] := by
    refine ⟨rfl, ?_⟩
    intro i hi
    match i with
    | 0 => simp [wide010, IntRange.InRange]
    | 1 => simp [idx03, IntRange.InRange]
    | i + 2 => simp at hi; omega
  have hoob : evalAccessesChecked sampleTable [9, 1] cf.body.accesses = .oobTrap := by decide
  exact h cf sampleTable [9, 1] hbug hwt hlen hval hoob

/-! ## Section 5: Executable `rfl` / `decide` Witnesses -/

/-- Witness 1 (`rfl`): Exact `hofCallbackSpec` parity with `hof_callback_spec_aux` in
    `zed/selfhost/stage1_driver/static_range_nested_aux.zed`. -/
theorem witness1_hof_callback_spec_parity :
    hofCallbackSpec .sortBy 1 = (0, 0, 1, -1) ∧
    hofCallbackSpec .scan 2   = (1, 1, -1, 0) ∧
    hofCallbackSpec .scan 1   = (0, 0, 1, -1) ∧
    hofCallbackSpec .foldl 2  = (1, 1, -1, 0) ∧
    hofCallbackSpec .foldr 2  = (1, 0, -1, 1) ∧
    hofCallbackSpec .map 1    = (0, 0, -1, -1) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Witness 2 (`decide`): S76 rejects all 7 negative-control calls while the buggy checkers accept them. -/
theorem witness2_s76_rejects_all_seven_oob_calls :
    let asymBody : CalleeBody :=
      { params := [wide010, idx03], accesses := [{ paramIdx := 1 }], arrLen := 4 }
    checkCallSite (.methodCall [wide010] unaryIdxBody) = false ∧
    checkCallSite (.ufcsCall wide010 [idx03] binaryIdxBody) = false ∧
    checkCallSite (.infixCall idx03 wide010 binaryIdxBody) = false ∧
    checkCallSite (.thisMethodCall idx03 [wide010] unaryIdxBody) = false ∧
    checkCallSite (.lambdaWrapped wide010 none unaryIdxBody) = false ∧
    checkCallSite (.sortByHof wide010 asymBody) = false ∧
    checkCallSite (.scanHof idx03 (some wide010) idx03 binaryIdxBody) = false := by
  decide

/-- Witness 3 (`decide`): Concrete safe `methodCall`, `ufcsCall`, and `infixCall` pass S76
    and match elided execution identically. -/
theorem witness3_method_ufcs_infix_safe :
    let r12 : IntRange := { lo := 1, hi := 2 }
    checkCallSite (.methodCall [r12] unaryIdxBody) = true ∧
    checkCallSite (.ufcsCall r12 [r12] binaryIdxBody) = true ∧
    checkCallSite (.infixCall r12 idx03 binaryIdxBody) = true ∧
    evalAccessesChecked sampleTable [2] unaryIdxBody.accesses = .ok 30 ∧
    evalAccessesElided  sampleTable [2] unaryIdxBody.accesses = 30 ∧
    evalAccessesChecked sampleTable [1, 3] binaryIdxBody.accesses = .ok 60 ∧
    evalAccessesElided  sampleTable [1, 3] binaryIdxBody.accesses = 60 := by
  decide

/-- Witness 4 (`decide`): Concrete safe `this.m()` and typed/untyped lambda-wrapped calls
    pass S76 and match elided execution. -/
theorem witness4_this_and_lambda_wrapped_safe :
    let r12 : IntRange := { lo := 1, hi := 2 }
    checkCallSite (.thisMethodCall idx03 [r12] unaryIdxBody) = true ∧
    checkCallSite (.lambdaWrapped r12 (some idx03) unaryIdxBody) = true ∧
    checkCallSite (.lambdaWrapped r12 none unaryIdxBody) = true ∧
    evalAccessesChecked sampleTable [1] unaryIdxBody.accesses =
      .ok (evalAccessesElided sampleTable [1] unaryIdxBody.accesses) := by
  decide

/-- Witness 5 (`decide`): Concrete safe `.sortBy` and 2-arg `.scan` pass S76 and produce
    exact elided scan traces matching checked execution. -/
theorem witness5_sortBy_and_scan_trace_safe :
    let stepFn : Int → Int → Int := fun acc x => (acc + x) % 4
    checkCallSite (.sortByHof idx03 binaryIdxBody) = true ∧
    checkCallSite (.scanHof idx03 (some idx03) idx03 binaryIdxBody) = true ∧
    evalScanChecked sampleTable binaryIdxBody stepFn 1 [2, 3, 1] =
      some (evalScanElided stepFn 1 [2, 3, 1]) ∧
    evalScanElided stepFn 1 [2, 3, 1] = [1, 3, 2, 3] := by
  decide

/-- Witness 6 (`rfl`): Concrete 1-arg `.scan` trace and checked-vs-elided equality. -/
theorem witness6_oneArg_scan_trace_rfl :
    let stepFn : Int → Int → Int := fun acc x => (acc + x) % 4
    evalScanElided stepFn 2 [1, 2, 3] = [2, 3, 1, 0] := by
  rfl

end ZedVerify.MethodUfcsInfixRangeCheckSound

/-! ## Section 6: Zero-Trust Kernel Axiom Audit -/

/-- info: 'ZedVerify.MethodUfcsInfixRangeCheckSound.elided_body_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MethodUfcsInfixRangeCheckSound.elided_body_sound

/-- info: 'ZedVerify.MethodUfcsInfixRangeCheckSound.methodCall_range_elision_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MethodUfcsInfixRangeCheckSound.methodCall_range_elision_sound

/-- info: 'ZedVerify.MethodUfcsInfixRangeCheckSound.ufcsCall_range_elision_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MethodUfcsInfixRangeCheckSound.ufcsCall_range_elision_sound

/-- info: 'ZedVerify.MethodUfcsInfixRangeCheckSound.infixCall_range_elision_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MethodUfcsInfixRangeCheckSound.infixCall_range_elision_sound

/-- info: 'ZedVerify.MethodUfcsInfixRangeCheckSound.thisMethodCall_range_elision_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MethodUfcsInfixRangeCheckSound.thisMethodCall_range_elision_sound

/-- info: 'ZedVerify.MethodUfcsInfixRangeCheckSound.lambdaWrapped_method_range_elision_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MethodUfcsInfixRangeCheckSound.lambdaWrapped_method_range_elision_sound

/-- info: 'ZedVerify.MethodUfcsInfixRangeCheckSound.sortByHof_range_elision_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MethodUfcsInfixRangeCheckSound.sortByHof_range_elision_sound

/-- info: 'ZedVerify.MethodUfcsInfixRangeCheckSound.scanHof_twoArg_inductive_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MethodUfcsInfixRangeCheckSound.scanHof_twoArg_inductive_sound

/-- info: 'ZedVerify.MethodUfcsInfixRangeCheckSound.scanHof_oneArg_inductive_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MethodUfcsInfixRangeCheckSound.scanHof_oneArg_inductive_sound

/-- info: 'ZedVerify.MethodUfcsInfixRangeCheckSound.s76_all_call_forms_elision_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MethodUfcsInfixRangeCheckSound.s76_all_call_forms_elision_sound

/-- info: 'ZedVerify.MethodUfcsInfixRangeCheckSound.nc1_buggy_method_skip_causes_oob' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.MethodUfcsInfixRangeCheckSound.nc1_buggy_method_skip_causes_oob

/-- info: 'ZedVerify.MethodUfcsInfixRangeCheckSound.nc2_buggy_ufcs_skip_causes_oob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MethodUfcsInfixRangeCheckSound.nc2_buggy_ufcs_skip_causes_oob

/-- info: 'ZedVerify.MethodUfcsInfixRangeCheckSound.nc3_buggy_infix_skip_causes_oob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MethodUfcsInfixRangeCheckSound.nc3_buggy_infix_skip_causes_oob

/-- info: 'ZedVerify.MethodUfcsInfixRangeCheckSound.nc4_buggy_this_method_skip_causes_oob' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.MethodUfcsInfixRangeCheckSound.nc4_buggy_this_method_skip_causes_oob

/-- info: 'ZedVerify.MethodUfcsInfixRangeCheckSound.nc5_buggy_lambda_wrapped_skip_causes_oob' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.MethodUfcsInfixRangeCheckSound.nc5_buggy_lambda_wrapped_skip_causes_oob

/-- info: 'ZedVerify.MethodUfcsInfixRangeCheckSound.nc6_buggy_sortBy_second_param_skip_causes_oob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MethodUfcsInfixRangeCheckSound.nc6_buggy_sortBy_second_param_skip_causes_oob

/-- info: 'ZedVerify.MethodUfcsInfixRangeCheckSound.nc7_buggy_scan_init_skip_causes_oob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MethodUfcsInfixRangeCheckSound.nc7_buggy_scan_init_skip_causes_oob
