/-
  Zero-Trust Lean 4 (`--trust=0`) Formal Proof:
  Reverse-Mode AD (`vjp`) Soundness Through Guarded `Gamma` + `ElseHandle` `ArraySet`
  (`zed/selfhost/zir/ad_vjp/{array_ops,ctrl_flow,ctrl_pb}.zed`):

  (1) In-bounds (`0 ≤ i < xs.length`): the adjoint of `xs` zeroes slot `i` and preserves
      all `j ≠ i`, while `dv += dout[i]` (and sparse-empty `dout = []` safely yields
      `([], 0)`), completely independent of whether the unreachable `#outOfBounds`
      handler returns `[]`, `xs`, or any arbitrary fallback array.
  (2) Out-of-bounds (`i < 0 ∨ xs.length ≤ i`): the guarded `Gamma` takes `else { xs }`,
      so primal is identity on `xs`, the adjoint of `xs` is identity (`dxs = dout`), and
      `dv = 0`; negative control proves unguarded `#outOfBounds -> []` vs `-> xs` diverge.
  (3) Exact primal and VJP equivalence between `RC=1` bounds-checked `bset` (in-place
      mutation when `rc == 1`, CoW when `rc > 1`, identity on OOB), direct
      `ArraySet ... else -> xs`, and guarded `Gamma` + `ElseHandle(ArraySet, #outOfBounds -> [])`
      for both single steps and arbitrary `Theta` loops.
  (4) Exact JVP/VJP dot-product adjointness `⟨dout, δy⟩ = ⟨dxs, δxs⟩ + ⟨dvs, δvs⟩` for
      single steps and `Theta` loops, plus negative controls and explicit `#print axioms`
      guards on every theorem (`--trust=0 -DwarningAsError=true`, zero bypasses).
-/
namespace ZedVerify.AdVjpGammaArraySetSound

/-! ## 1. Core Array, Handler, and Guarded `Gamma` + `ElseHandle` Model -/

abbrev Arr := List Int

/-- Decidable bounds predicate `0 ≤ i < xs.length` used by the `Gamma` guard. -/
def inBounds (xs : Arr) (i : Int) : Bool :=
  decide (0 ≤ i ∧ i < xs.length)

/-- Total element read defaulting to `0` (models `ArrayGet` on valid indices). -/
def getOrZero (xs : Arr) (k : Nat) : Int :=
  xs[k]?.getD 0

/-- Dense zero-filled array of length `n`. -/
def zeroArr (n : Nat) : Arr :=
  List.replicate n 0

/-- Fallible `PrimOp::ArraySet`: returns `some (xs.set i.toNat v)` if `0 ≤ i < xs.length`,
    otherwise raises `#outOfBounds` (`none`). -/
def arraySetOpt (xs : Arr) (i : Int) (v : Int) : Option Arr :=
  if 0 ≤ i ∧ i < xs.length then some (xs.set i.toNat v) else none

/-- `#outOfBounds` handler payload for `ElseHandle(ArraySet(xs, i, v), #outOfBounds -> h)`. -/
inductive OobHandler where
  | empty
  | passthrough
  | constArr (fallback : Arr)
  deriving DecidableEq, Repr

/-- Primal evaluation of an `#outOfBounds` handler arm. -/
def evalHandler (h : OobHandler) (xs : Arr) : Arr :=
  match h with
  | .empty => []
  | .passthrough => xs
  | .constArr fb => fb

/-- Reverse-mode VJP of an `#outOfBounds` handler arm with respect to `(xs, v)`. -/
def vjpHandler (h : OobHandler) (xs dout : Arr) : Arr × Int :=
  match h with
  | .empty => (zeroArr xs.length, 0)
  | .passthrough => (dout, 0)
  | .constArr _ => (zeroArr xs.length, 0)

/-- Primal semantics of `ElseHandle(ArraySet(xs, i, v), #outOfBounds -> h)`. -/
def evalElseHandleSet (h : OobHandler) (xs : Arr) (i : Int) (v : Int) : Arr :=
  match arraySetOpt xs i v with
  | some ys => ys
  | none => evalHandler h xs

/-- Primal semantics of guarded `Gamma(0 ≤ i < xs.length, ElseHandle(ArraySet, h), xs)`. -/
def evalGuardedGammaSet (h : OobHandler) (xs : Arr) (i : Int) (v : Int) : Arr :=
  if inBounds xs i then evalElseHandleSet h xs i v else xs

/-! ## 2. Reverse-Mode VJP Semantics (`zed/selfhost/zir/ad_vjp/array_ops.zed`) -/

/-- Reverse-mode VJP of an in-bounds `ArraySet(xs, i, v)` with sparse-empty cotangent
    guard (`emit_array_set_vjp` in `zed/selfhost/zir/ad_vjp/array_ops.zed`): if `dout = []`, returns `([], 0)`;
    otherwise returns `(dout.set i 0, dout[i])`. -/
def vjpArraySetInBounds (k : Nat) (dout : Arr) : Arr × Int :=
  if dout.isEmpty then ([], 0)
  else (dout.set k 0, getOrZero dout k)

/-- Reverse-mode VJP of `ElseHandle(ArraySet(xs, i, v), #outOfBounds -> h)`. -/
def vjpElseHandleSet (h : OobHandler) (xs : Arr) (i : Int) (dout : Arr) : Arr × Int :=
  match arraySetOpt xs i 0 with
  | some _ => vjpArraySetInBounds i.toNat dout
  | none => vjpHandler h xs dout

/-- Reverse-mode VJP of guarded `Gamma(0 ≤ i < xs.length, ElseHandle(ArraySet, h), xs)`. -/
def vjpGuardedGammaSet (h : OobHandler) (xs : Arr) (i : Int) (dout : Arr) : Arr × Int :=
  if inBounds xs i then vjpElseHandleSet h xs i dout else (dout, 0)

/-- Reverse-mode VJP accumulating into an existing scalar cotangent `dvAcc`. -/
def vjpGuardedGammaSetAcc (h : OobHandler) (xs : Arr) (i : Int) (dout : Arr) (dvAcc : Int) :
    Arr × Int :=
  let (dxs, dv) := vjpGuardedGammaSet h xs i dout
  (dxs, dvAcc + dv)

/-! ## 3. Requirement (1): In-Bounds Adjoint & Handler Invariance -/

theorem inBounds_true_iff (xs : Arr) (i : Int) :
    inBounds xs i = true ↔ (0 ≤ i ∧ i < xs.length) := by
  simp [inBounds]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.inBounds_true_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.inBounds_true_iff

theorem inBounds_primal_eval (h : OobHandler) (xs : Arr) (i : Int) (v : Int)
    (hi : 0 ≤ i ∧ i < xs.length) :
    evalGuardedGammaSet h xs i v = xs.set i.toNat v := by
  simp [evalGuardedGammaSet, evalElseHandleSet, arraySetOpt, inBounds, hi.1, hi.2]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.inBounds_primal_eval' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.inBounds_primal_eval

theorem inBounds_primal_handler_invariant (h₁ h₂ : OobHandler) (xs : Arr) (i : Int) (v : Int)
    (hi : 0 ≤ i ∧ i < xs.length) :
    evalGuardedGammaSet h₁ xs i v = evalGuardedGammaSet h₂ xs i v := by
  rw [inBounds_primal_eval h₁ xs i v hi, inBounds_primal_eval h₂ xs i v hi]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.inBounds_primal_handler_invariant' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.inBounds_primal_handler_invariant

theorem inBounds_vjp_eval (h : OobHandler) (xs : Arr) (i : Int) (dout : Arr)
    (hi : 0 ≤ i ∧ i < xs.length) :
    vjpGuardedGammaSet h xs i dout = vjpArraySetInBounds i.toNat dout := by
  simp [vjpGuardedGammaSet, vjpElseHandleSet, arraySetOpt, inBounds, hi.1, hi.2]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.inBounds_vjp_eval' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.inBounds_vjp_eval

theorem inBounds_vjp_handler_invariant (h₁ h₂ : OobHandler) (xs : Arr) (i : Int) (dout : Arr)
    (hi : 0 ≤ i ∧ i < xs.length) :
    vjpGuardedGammaSet h₁ xs i dout = vjpGuardedGammaSet h₂ xs i dout := by
  rw [inBounds_vjp_eval h₁ xs i dout hi, inBounds_vjp_eval h₂ xs i dout hi]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.inBounds_vjp_handler_invariant' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.inBounds_vjp_handler_invariant

theorem inBounds_vjp_zeroes_slot_i (h : OobHandler) (xs : Arr) (i : Int) (dout : Arr)
    (hi : 0 ≤ i ∧ i < xs.length) (hlen : dout.length = xs.length) :
    (vjpGuardedGammaSet h xs i dout).1[i.toNat]? = some 0 := by
  rw [inBounds_vjp_eval h xs i dout hi]
  have hlt : i.toNat < dout.length := by omega
  have hne : dout.isEmpty = false := by
    cases dout with
    | nil => simp at hlt
    | cons _ _ => rfl
  simp [vjpArraySetInBounds, hne, hlt]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.inBounds_vjp_zeroes_slot_i' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.inBounds_vjp_zeroes_slot_i

theorem inBounds_vjp_preserves_other_slots (h : OobHandler) (xs : Arr) (i : Int) (dout : Arr)
    (j : Nat) (hi : 0 ≤ i ∧ i < xs.length) (hlen : dout.length = xs.length) (hneq : j ≠ i.toNat) :
    (vjpGuardedGammaSet h xs i dout).1[j]? = dout[j]? := by
  rw [inBounds_vjp_eval h xs i dout hi]
  have hlt : i.toNat < dout.length := by omega
  have hne : dout.isEmpty = false := by
    cases dout with
    | nil => simp at hlt
    | cons _ _ => rfl
  simp [vjpArraySetInBounds, hne, List.getElem?_set_ne (Ne.symm hneq)]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.inBounds_vjp_preserves_other_slots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.inBounds_vjp_preserves_other_slots

theorem inBounds_vjp_preserves_len (h : OobHandler) (xs : Arr) (i : Int) (dout : Arr)
    (hi : 0 ≤ i ∧ i < xs.length) (hlen : dout.length = xs.length) :
    (vjpGuardedGammaSet h xs i dout).1.length = xs.length := by
  rw [inBounds_vjp_eval h xs i dout hi]
  have hlt : i.toNat < dout.length := by omega
  have hne : dout.isEmpty = false := by
    cases dout with
    | nil => simp at hlt
    | cons _ _ => rfl
  simp [vjpArraySetInBounds, hne, hlen]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.inBounds_vjp_preserves_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.inBounds_vjp_preserves_len

theorem inBounds_vjp_dv_acc (h : OobHandler) (xs : Arr) (i : Int) (dout : Arr) (dvAcc : Int)
    (hi : 0 ≤ i ∧ i < xs.length) (hlen : dout.length = xs.length) :
    (vjpGuardedGammaSetAcc h xs i dout dvAcc).2 = dvAcc + getOrZero dout i.toNat := by
  unfold vjpGuardedGammaSetAcc
  rw [inBounds_vjp_eval h xs i dout hi]
  have hlt : i.toNat < dout.length := by omega
  have hne : dout.isEmpty = false := by
    cases dout with
    | nil => simp at hlt
    | cons _ _ => rfl
  simp [vjpArraySetInBounds, hne]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.inBounds_vjp_dv_acc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.inBounds_vjp_dv_acc

theorem inBounds_vjp_sparse_empty (h : OobHandler) (xs : Arr) (i : Int) (dvAcc : Int)
    (hi : 0 ≤ i ∧ i < xs.length) :
    vjpGuardedGammaSet h xs i [] = ([], 0) ∧
    (vjpGuardedGammaSetAcc h xs i [] dvAcc).2 = dvAcc := by
  have hv : vjpGuardedGammaSet h xs i [] = ([], 0) := by
    rw [inBounds_vjp_eval h xs i [] hi]
    rfl
  refine ⟨hv, ?_⟩
  simp [vjpGuardedGammaSetAcc, hv]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.inBounds_vjp_sparse_empty' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.inBounds_vjp_sparse_empty

/-! ## 4. Requirement (2): Out-of-Bounds Identity, Zero `dv`, and Unguarded Negative Control -/

theorem oob_inBounds_false (xs : Arr) (i : Int) (hoob : i < 0 ∨ (xs.length : Int) ≤ i) :
    inBounds xs i = false := by
  unfold inBounds
  simp only [decide_eq_false_iff_not]
  omega
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.oob_inBounds_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.oob_inBounds_false

theorem oob_primal_identity (h : OobHandler) (xs : Arr) (i : Int) (v : Int)
    (hoob : i < 0 ∨ (xs.length : Int) ≤ i) :
    evalGuardedGammaSet h xs i v = xs := by
  simp [evalGuardedGammaSet, oob_inBounds_false xs i hoob]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.oob_primal_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.oob_primal_identity

theorem oob_vjp_identity_and_zero_dv (h : OobHandler) (xs : Arr) (i : Int) (dout : Arr)
    (hoob : i < 0 ∨ (xs.length : Int) ≤ i) :
    vjpGuardedGammaSet h xs i dout = (dout, 0) := by
  simp [vjpGuardedGammaSet, oob_inBounds_false xs i hoob]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.oob_vjp_identity_and_zero_dv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.oob_vjp_identity_and_zero_dv

theorem oob_vjp_dv_acc_unchanged (h : OobHandler) (xs : Arr) (i : Int) (dout : Arr) (dvAcc : Int)
    (hoob : i < 0 ∨ (xs.length : Int) ≤ i) :
    vjpGuardedGammaSetAcc h xs i dout dvAcc = (dout, dvAcc) := by
  simp [vjpGuardedGammaSetAcc, oob_vjp_identity_and_zero_dv h xs i dout hoob]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.oob_vjp_dv_acc_unchanged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.oob_vjp_dv_acc_unchanged

/-- Negative control: without the `Gamma` bounds guard, `#outOfBounds -> []` and
    `#outOfBounds -> xs` diverge on out-of-bounds indices under both primal and VJP. -/
theorem oob_unguarded_handlers_diverge :
    evalElseHandleSet .empty [10, 20] 5 99 ≠ evalElseHandleSet .passthrough [10, 20] 5 99 ∧
    vjpElseHandleSet .empty [10, 20] 5 [3, 4] ≠ vjpElseHandleSet .passthrough [10, 20] 5 [3, 4] := by
  decide
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.oob_unguarded_handlers_diverge' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.oob_unguarded_handlers_diverge

/-! ## 5. Requirement (3): `RC=1` Bounds-Checked `bset` Equivalence -/

/-- Perceus reference-counted array cell (`rc = 1` uniquely owned, `rc > 1` shared). -/
structure RcArr where
  rc : Nat
  data : Arr
  deriving DecidableEq, Repr

/-- Bounds-checked `bset`: when `0 ≤ i < data.length`, mutates in place if `rc == 1`
    (`reused = true`) or performs CoW copy if `rc > 1` (`reused = false`); when out of
    bounds, returns the cell unchanged (`reused = false`). -/
def bsetInPlaceOrCow (cell : RcArr) (i : Int) (v : Int) : RcArr × Bool :=
  if inBounds cell.data i then
    if cell.rc == 1 then
      ({ rc := 1, data := cell.data.set i.toNat v }, true)
    else
      ({ rc := 1, data := cell.data.set i.toNat v }, false)
  else
    (cell, false)

/-- Reverse-mode VJP of bounds-checked `bset`. -/
def vjpBset (xs : Arr) (i : Int) (dout : Arr) : Arr × Int :=
  if inBounds xs i then vjpArraySetInBounds i.toNat dout else (dout, 0)

theorem bset_rc1_reuses_in_place_inBounds (cell : RcArr) (i : Int) (v : Int)
    (hrc : cell.rc = 1) (hi : 0 ≤ i ∧ i < cell.data.length) :
    (bsetInPlaceOrCow cell i v).2 = true ∧ (bsetInPlaceOrCow cell i v).1.rc = 1 := by
  simp [bsetInPlaceOrCow, inBounds, hi.1, hi.2, hrc]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.bset_rc1_reuses_in_place_inBounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.bset_rc1_reuses_in_place_inBounds

theorem bset_rc_gt_1_no_inplace_reuse (cell : RcArr) (i : Int) (v : Int)
    (hrc : 2 ≤ cell.rc) :
    (bsetInPlaceOrCow cell i v).2 = false := by
  unfold bsetInPlaceOrCow
  have hne : (cell.rc == 1) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  split <;> simp [hne]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.bset_rc_gt_1_no_inplace_reuse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.bset_rc_gt_1_no_inplace_reuse

theorem bset_primal_eq_direct_else_xs (cell : RcArr) (i : Int) (v : Int) :
    (bsetInPlaceOrCow cell i v).1.data = evalElseHandleSet .passthrough cell.data i v := by
  unfold bsetInPlaceOrCow evalElseHandleSet arraySetOpt inBounds evalHandler
  by_cases hi : 0 ≤ i ∧ i < cell.data.length
  · simp [hi]
    split <;> rfl
  · simp [hi]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.bset_primal_eq_direct_else_xs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.bset_primal_eq_direct_else_xs

theorem bset_primal_eq_guarded_gamma (h : OobHandler) (cell : RcArr) (i : Int) (v : Int) :
    (bsetInPlaceOrCow cell i v).1.data = evalGuardedGammaSet h cell.data i v := by
  unfold bsetInPlaceOrCow evalGuardedGammaSet evalElseHandleSet arraySetOpt inBounds
  by_cases hi : 0 ≤ i ∧ i < cell.data.length
  · simp [hi]
    split <;> rfl
  · simp [hi]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.bset_primal_eq_guarded_gamma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.bset_primal_eq_guarded_gamma

theorem bset_vjp_eq_direct_else_xs (xs : Arr) (i : Int) (dout : Arr) :
    vjpBset xs i dout = vjpElseHandleSet .passthrough xs i dout := by
  unfold vjpBset vjpElseHandleSet arraySetOpt inBounds vjpHandler
  by_cases hi : 0 ≤ i ∧ i < xs.length
  · simp [hi]
  · simp [hi]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.bset_vjp_eq_direct_else_xs' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.bset_vjp_eq_direct_else_xs

theorem bset_vjp_eq_guarded_gamma (h : OobHandler) (xs : Arr) (i : Int) (dout : Arr) :
    vjpBset xs i dout = vjpGuardedGammaSet h xs i dout := by
  unfold vjpBset vjpGuardedGammaSet vjpElseHandleSet arraySetOpt inBounds
  by_cases hi : 0 ≤ i ∧ i < xs.length
  · simp [hi]
  · simp [hi]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.bset_vjp_eq_guarded_gamma' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.bset_vjp_eq_guarded_gamma

/-! ## 6. `Theta` Loop Primal & Reverse-Mode VJP Equivalence -/

theorem guarded_gamma_preserves_len (h : OobHandler) (xs : Arr) (i : Int) (v : Int) :
    (evalGuardedGammaSet h xs i v).length = xs.length := by
  unfold evalGuardedGammaSet evalElseHandleSet arraySetOpt inBounds
  by_cases hi : 0 ≤ i ∧ i < xs.length
  · simp [hi]
  · simp [hi]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.guarded_gamma_preserves_len' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.guarded_gamma_preserves_len

/-- Forward `Theta` loop applying guarded `Gamma` + `ElseHandle(ArraySet, h)` per step. -/
def evalLoopGuarded (h : OobHandler) (xs : Arr) : List (Int × Int) → Arr
  | [] => xs
  | (i, v) :: rest => evalLoopGuarded h (evalGuardedGammaSet h xs i v) rest

/-- Forward `Theta` loop applying direct `ElseHandle(ArraySet, #outOfBounds -> xs)`. -/
def evalLoopDirect (xs : Arr) : List (Int × Int) → Arr
  | [] => xs
  | (i, v) :: rest => evalLoopDirect (evalElseHandleSet .passthrough xs i v) rest

/-- Forward `Theta` loop applying `RC=1` bounds-checked `bset`. -/
def evalLoopBset (cell : RcArr) : List (Int × Int) → RcArr
  | [] => cell
  | (i, v) :: rest => evalLoopBset (bsetInPlaceOrCow cell i v).1 rest

/-- Reverse-mode VJP of a `Theta` loop with guarded `Gamma` + `ElseHandle(ArraySet, h)`.
    Returns `(dxs_init, dvs)` where `dvs` is aligned with `steps`. -/
def vjpLoopGuarded (h : OobHandler) (xs : Arr) : List (Int × Int) → Arr → Arr × List Int
  | [], dout => (dout, [])
  | (i, v) :: rest, dout =>
      let xsNext := evalGuardedGammaSet h xs i v
      let (dxsNext, dvsRest) := vjpLoopGuarded h xsNext rest dout
      let (dxs, dv) := vjpGuardedGammaSet h xs i dxsNext
      (dxs, dv :: dvsRest)

/-- Reverse-mode VJP of a `Theta` loop with direct `ElseHandle(ArraySet, #outOfBounds -> xs)`. -/
def vjpLoopDirect (xs : Arr) : List (Int × Int) → Arr → Arr × List Int
  | [], dout => (dout, [])
  | (i, v) :: rest, dout =>
      let xsNext := evalElseHandleSet .passthrough xs i v
      let (dxsNext, dvsRest) := vjpLoopDirect xsNext rest dout
      let (dxs, dv) := vjpElseHandleSet .passthrough xs i dxsNext
      (dxs, dv :: dvsRest)

/-- Reverse-mode VJP of a `Theta` loop with bounds-checked `bset`. -/
def vjpLoopBset (xs : Arr) : List (Int × Int) → Arr → Arr × List Int
  | [], dout => (dout, [])
  | (i, v) :: rest, dout =>
      let xsNext := (bsetInPlaceOrCow { rc := 1, data := xs } i v).1.data
      let (dxsNext, dvsRest) := vjpLoopBset xsNext rest dout
      let (dxs, dv) := vjpBset xs i dxsNext
      (dxs, dv :: dvsRest)

theorem loop_primal_guarded_eq_direct (h : OobHandler) (xs : Arr) (steps : List (Int × Int)) :
    evalLoopGuarded h xs steps = evalLoopDirect xs steps := by
  induction steps generalizing xs with
  | nil => rfl
  | cons st rest ih =>
      rcases st with ⟨i, v⟩
      simp only [evalLoopGuarded, evalLoopDirect]
      have hstep : evalGuardedGammaSet h xs i v = evalElseHandleSet .passthrough xs i v := by
        rw [← bset_primal_eq_guarded_gamma h { rc := 1, data := xs } i v]
        exact bset_primal_eq_direct_else_xs { rc := 1, data := xs } i v
      rw [hstep]
      exact ih _
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.loop_primal_guarded_eq_direct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.loop_primal_guarded_eq_direct

theorem loop_primal_bset_eq_direct (cell : RcArr) (steps : List (Int × Int)) :
    (evalLoopBset cell steps).data = evalLoopDirect cell.data steps := by
  induction steps generalizing cell with
  | nil => rfl
  | cons st rest ih =>
      rcases st with ⟨i, v⟩
      simp only [evalLoopBset, evalLoopDirect]
      rw [ih, bset_primal_eq_direct_else_xs]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.loop_primal_bset_eq_direct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.loop_primal_bset_eq_direct

theorem loop_primal_bset_rc1_preserved (cell : RcArr) (steps : List (Int × Int))
    (hrc : cell.rc = 1) :
    (evalLoopBset cell steps).rc = 1 := by
  induction steps generalizing cell with
  | nil => exact hrc
  | cons st rest ih =>
      rcases st with ⟨i, v⟩
      simp only [evalLoopBset]
      apply ih
      unfold bsetInPlaceOrCow
      split
      · split <;> rfl
      · exact hrc
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.loop_primal_bset_rc1_preserved' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.loop_primal_bset_rc1_preserved

theorem loop_vjp_guarded_eq_direct (h : OobHandler) (xs : Arr)
    (steps : List (Int × Int)) (dout : Arr) :
    vjpLoopGuarded h xs steps dout = vjpLoopDirect xs steps dout := by
  induction steps generalizing xs with
  | nil => rfl
  | cons st rest ih =>
      rcases st with ⟨i, v⟩
      simp only [vjpLoopGuarded, vjpLoopDirect]
      have hstep : evalGuardedGammaSet h xs i v = evalElseHandleSet .passthrough xs i v := by
        rw [← bset_primal_eq_guarded_gamma h { rc := 1, data := xs } i v]
        exact bset_primal_eq_direct_else_xs { rc := 1, data := xs } i v
      rw [hstep, ih]
      have hvjp : ∀ d, vjpGuardedGammaSet h xs i d = vjpElseHandleSet .passthrough xs i d := by
        intro d
        rw [← bset_vjp_eq_guarded_gamma h xs i d]
        exact bset_vjp_eq_direct_else_xs xs i d
      simp only [hvjp]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.loop_vjp_guarded_eq_direct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.loop_vjp_guarded_eq_direct

theorem loop_vjp_bset_eq_direct (xs : Arr) (steps : List (Int × Int)) (dout : Arr) :
    vjpLoopBset xs steps dout = vjpLoopDirect xs steps dout := by
  induction steps generalizing xs with
  | nil => rfl
  | cons st rest ih =>
      rcases st with ⟨i, v⟩
      simp only [vjpLoopBset, vjpLoopDirect]
      rw [bset_primal_eq_direct_else_xs, ih]
      simp only [bset_vjp_eq_direct_else_xs]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.loop_vjp_bset_eq_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.loop_vjp_bset_eq_direct

theorem loop_vjp_sparse_empty_invariant (h : OobHandler) (xs : Arr) (steps : List (Int × Int)) :
    vjpLoopGuarded h xs steps [] = ([], List.replicate steps.length 0) := by
  induction steps generalizing xs with
  | nil => rfl
  | cons st rest ih =>
      rcases st with ⟨i, v⟩
      simp only [vjpLoopGuarded, ih, List.length_cons, List.replicate_succ]
      by_cases hi : 0 ≤ i ∧ i < xs.length
      · rw [(inBounds_vjp_sparse_empty h xs i 0 hi).1]
      · have hoob : i < 0 ∨ (xs.length : Int) ≤ i := by omega
        rw [oob_vjp_identity_and_zero_dv h xs i [] hoob]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.loop_vjp_sparse_empty_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.loop_vjp_sparse_empty_invariant

/-! ## 7. Exact JVP/VJP Dot-Product Adjointness (`⟨dout, δy⟩ = ⟨dxs, δxs⟩ + ⟨dvs, δvs⟩`) -/

/-- Exact integer inner product `∑ k, a[k] * b[k]`. -/
def dot : Arr → Arr → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

/-- Forward-mode JVP of guarded `Gamma` + `ElseHandle(ArraySet(xs, i, v), h)`. -/
def jvpGuardedGammaSet (xs δxs : Arr) (i : Int) (δv : Int) : Arr :=
  if inBounds xs i then δxs.set i.toNat δv else δxs

/-- Forward-mode JVP of a `Theta` loop over `steps` with scalar tangents `δvs`. -/
def jvpLoopGuarded (xs δxs : Arr) : List (Int × Int) → List Int → Arr
  | [], _ => δxs
  | _, [] => δxs
  | (i, v) :: rest, δv :: δrest =>
      jvpLoopGuarded (evalGuardedGammaSet .empty xs i v) (jvpGuardedGammaSet xs δxs i δv) rest δrest

theorem dot_set_decomp (a b : Arr) (k : Nat) (v : Int)
    (hlen : a.length = b.length) (hk : k < a.length) :
    dot a (b.set k v) = dot (a.set k 0) b + getOrZero a k * v := by
  induction a generalizing b k with
  | nil => simp at hk
  | cons x xs ih =>
      cases b with
      | nil => simp at hlen
      | cons y ys =>
          cases k with
          | zero =>
              simp [dot, getOrZero]
              omega
          | succ k' =>
              simp only [List.length_cons, Nat.succ_inj] at hlen
              have hk' : k' < xs.length := by simp at hk; omega
              simp only [List.set_cons_succ, dot, getOrZero, List.getElem?_cons_succ]
              have hrec := ih ys k' hlen hk'
              unfold getOrZero at hrec
              omega
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.dot_set_decomp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.dot_set_decomp

theorem single_step_vjp_adjointness (h : OobHandler) (xs δxs dout : Arr) (i : Int) (δv : Int)
    (hδ : δxs.length = xs.length) (hd : dout.length = xs.length) :
    dot dout (jvpGuardedGammaSet xs δxs i δv) =
      dot (vjpGuardedGammaSet h xs i dout).1 δxs + (vjpGuardedGammaSet h xs i dout).2 * δv := by
  by_cases hi : 0 ≤ i ∧ i < xs.length
  · rw [inBounds_vjp_eval h xs i dout hi]
    have hlt : i.toNat < dout.length := by omega
    have hne : dout.isEmpty = false := by
      cases dout with
      | nil => simp at hlt
      | cons _ _ => rfl
    simp only [jvpGuardedGammaSet, inBounds, hi.1, hi.2, and_self, decide_true, ↓reduceIte,
      vjpArraySetInBounds, hne, Bool.false_eq_true]
    exact dot_set_decomp dout δxs i.toNat δv (by omega) hlt
  · have hoob : i < 0 ∨ (xs.length : Int) ≤ i := by omega
    have hfb := oob_inBounds_false xs i hoob
    rw [oob_vjp_identity_and_zero_dv h xs i dout hoob]
    simp [jvpGuardedGammaSet, hfb]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.single_step_vjp_adjointness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.single_step_vjp_adjointness

theorem single_step_vjp_sparse_empty_adjointness (h : OobHandler) (xs δxs : Arr)
    (i : Int) (δv : Int) :
    dot [] (jvpGuardedGammaSet xs δxs i δv) =
      dot (vjpGuardedGammaSet h xs i []).1 δxs + (vjpGuardedGammaSet h xs i []).2 * δv := by
  by_cases hi : 0 ≤ i ∧ i < xs.length
  · rw [(inBounds_vjp_sparse_empty h xs i 0 hi).1]
    simp [dot]
  · have hoob : i < 0 ∨ (xs.length : Int) ≤ i := by omega
    rw [oob_vjp_identity_and_zero_dv h xs i [] hoob]
    simp [dot]
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.single_step_vjp_sparse_empty_adjointness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.single_step_vjp_sparse_empty_adjointness

theorem loop_vjp_preserves_len (h : OobHandler) (xs : Arr) (steps : List (Int × Int)) (dout : Arr)
    (hd : dout.length = xs.length) :
    (vjpLoopGuarded h xs steps dout).1.length = xs.length := by
  induction steps generalizing xs with
  | nil => exact hd
  | cons st rest ih =>
      rcases st with ⟨i, v⟩
      simp only [vjpLoopGuarded]
      have hlenNext : (evalGuardedGammaSet h xs i v).length = xs.length :=
        guarded_gamma_preserves_len h xs i v
      have hdNext : (vjpLoopGuarded h (evalGuardedGammaSet h xs i v) rest dout).1.length = xs.length := by
        rw [ih (evalGuardedGammaSet h xs i v) (by omega), hlenNext]
      by_cases hi : 0 ≤ i ∧ i < xs.length
      · exact inBounds_vjp_preserves_len h xs i _ hi hdNext
      · have hoob : i < 0 ∨ (xs.length : Int) ≤ i := by omega
        rw [oob_vjp_identity_and_zero_dv h xs i _ hoob]
        exact hdNext
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.loop_vjp_preserves_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.loop_vjp_preserves_len

theorem loop_vjp_adjointness (h : OobHandler) (xs δxs dout : Arr)
    (steps : List (Int × Int)) (δvs : List Int)
    (hδ : δxs.length = xs.length) (hd : dout.length = xs.length)
    (hsteps : steps.length = δvs.length) :
    dot dout (jvpLoopGuarded xs δxs steps δvs) =
      dot (vjpLoopGuarded h xs steps dout).1 δxs + dot (vjpLoopGuarded h xs steps dout).2 δvs := by
  induction steps generalizing xs δxs δvs with
  | nil =>
      cases δvs with
      | nil => simp [jvpLoopGuarded, vjpLoopGuarded, dot]
      | cons _ _ => simp at hsteps
  | cons st rest ih =>
      cases δvs with
      | nil => simp at hsteps
      | cons δv δrest =>
          rcases st with ⟨i, v⟩
          simp only [List.length_cons, Nat.succ_inj] at hsteps
          simp only [jvpLoopGuarded, vjpLoopGuarded]
          have hxsEq : evalGuardedGammaSet .empty xs i v = evalGuardedGammaSet h xs i v := by
            rw [← bset_primal_eq_guarded_gamma .empty { rc := 1, data := xs } i v]
            exact bset_primal_eq_guarded_gamma h { rc := 1, data := xs } i v
          rw [hxsEq]
          have hlenNext : (evalGuardedGammaSet h xs i v).length = xs.length :=
            guarded_gamma_preserves_len h xs i v
          have hδNext : (jvpGuardedGammaSet xs δxs i δv).length = (evalGuardedGammaSet h xs i v).length := by
            unfold jvpGuardedGammaSet
            split <;> simp [hδ, hlenNext]
          have hdNext : dout.length = (evalGuardedGammaSet h xs i v).length := by omega
          have hrec := ih (evalGuardedGammaSet h xs i v) (jvpGuardedGammaSet xs δxs i δv) δrest hδNext hdNext hsteps
          rw [hrec]
          have hdMid : (vjpLoopGuarded h (evalGuardedGammaSet h xs i v) rest dout).1.length = xs.length := by
            rw [loop_vjp_preserves_len h (evalGuardedGammaSet h xs i v) rest dout hdNext, hlenNext]
          have h1 := single_step_vjp_adjointness h xs δxs
            (vjpLoopGuarded h (evalGuardedGammaSet h xs i v) rest dout).1 i δv hδ hdMid
          rw [h1]
          simp only [dot]
          omega
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.loop_vjp_adjointness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.loop_vjp_adjointness

/-- Negative control: omitting slot-`i` zeroing in `dxs` breaks the VJP adjointness
    identity (`⟨dout, δy⟩ ≠ ⟨dout, δxs⟩ + dout[i] * δv`). -/
theorem missing_slot_zero_violates_adjointness :
    dot [11, 13] (jvpGuardedGammaSet [1, 2] [5, 7] 0 3) ≠
      dot [11, 13] [5, 7] + getOrZero [11, 13] 0 * 3 := by
  decide
/-- info: 'ZedVerify.AdVjpGammaArraySetSound.missing_slot_zero_violates_adjointness' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.AdVjpGammaArraySetSound.missing_slot_zero_violates_adjointness

end ZedVerify.AdVjpGammaArraySetSound
