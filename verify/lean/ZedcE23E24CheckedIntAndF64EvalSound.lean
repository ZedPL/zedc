/-
  Wave 48 — Proof #434: Checked 64-Bit Integer Arithmetic Soundness for RV64 & WASI (E23)
  and Evaluator `#vF64` vs `#vRat` Separation & Parity Soundness (E24 + E22).

  Models & Formally Verifies:
  1. E23 (`target_emit_rv64.zed`, `target_emit_wasi.zed`, `target_emit_wasi_zir.zed`):
     - Signed 64-bit bounds `[-2^63, 2^63 - 1]` and two's-complement wrap `wrapI64`.
     - Checked 64-bit signed `add`, `sub`, `mul`, `neg`, `div`, `mod`, `shl` with explicit
       overflow, shift-range, division-by-zero, and `INT64_MIN / -1` trap guards.
     - Contrast against unguarded RV64 `DIV` (silently yielding `-1` on `b = 0`), proving
       exact mathematical `Int` equality on success and RV64/WASI semantic parity.
     - Reachability filtering from `main`, preserving exact evaluation semantics for every
       reachable call.
  2. E24 + E22 (`ws_eval_val.zed`, `ws_eval_ops.zed`, `ws_eval_ctrl.zed`, `ws_eval_step.zed`):
     - `WsVal` domain with distinct constructors for IEEE-754 floats (`vF64`), exact
       rationals (`vRat`), integers (`vInt`), and failure atoms (`vFail`).
     - Strict `#vF64` vs `#vRat` separation preventing silent float/rational mixing.
     - Fail-fast struct constructor failure propagation (never embedding `vFail` in a field).
     - Match-arm guard backtracking isolation and simultaneous multi-primed loop-state
       updates `(x1', ..., xn') = (e1, ..., en)`, proving exact single-step and multi-step
       equivalence between the workspace evaluator and compiled SSA lowering.

  Standalone zero-trust Lean 4.36 proof (zero imports, zero custom axioms, zero `opaqueInfo`).
-/

namespace ZedVerify.ZedcE23E24CheckedIntAndF64EvalSound

/-! ============================================================================
    PART 1: E23 — CHECKED 64-BIT INTEGER ARITHMETIC FOR RV64 & WASI
    ============================================================================ -/

def I64_MIN : Int := -(2 ^ 63)
def I64_MAX : Int := 2 ^ 63 - 1
def I64_MOD : Int := 2 ^ 64

def inI64Bounds (x : Int) : Prop := I64_MIN ≤ x ∧ x ≤ I64_MAX

def inI64BoundsB (x : Int) : Bool := decide (I64_MIN ≤ x) && decide (x ≤ I64_MAX)

theorem inI64BoundsB_iff (x : Int) : inI64BoundsB x = true ↔ inI64Bounds x := by
  unfold inI64BoundsB inI64Bounds
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- Canonical signed 64-bit two's-complement wraparound (`Int → [-2^63, 2^63 - 1]`). -/
def wrapI64 (x : Int) : Int := ((x - I64_MIN) % I64_MOD) + I64_MIN

theorem i64_mod_pos : (0 : Int) < I64_MOD := by decide
theorem i64_span_lt : I64_MAX - I64_MIN < I64_MOD := by decide

theorem wrapI64_inBounds (x : Int) : inI64Bounds (wrapI64 x) := by
  unfold inI64Bounds wrapI64
  have hpos : (0 : Int) < I64_MOD := i64_mod_pos
  have hge : 0 ≤ (x - I64_MIN) % I64_MOD := Int.emod_nonneg (x - I64_MIN) (Int.ne_of_gt hpos)
  have hlt : (x - I64_MIN) % I64_MOD < I64_MOD := Int.emod_lt_of_pos (x - I64_MIN) hpos
  have hspan : I64_MOD + I64_MIN - 1 = I64_MAX := by decide
  constructor <;> omega

theorem wrapI64_id_of_inBounds {x : Int} (hx : inI64Bounds x) : wrapI64 x = x := by
  unfold inI64Bounds at hx
  unfold wrapI64
  have hlo : 0 ≤ x - I64_MIN := by omega
  have hhi : x - I64_MIN < I64_MOD := by have hs := i64_span_lt; omega
  rw [Int.emod_eq_of_lt hlo hhi]
  omega

/-- Signed 64-bit binary arithmetic operations lowered in RV64 and WASI backends. -/
inductive CheckedBinOp where
  | add | sub | mul | div | mod | shl
  deriving DecidableEq

/-- Execution outcome for checked 64-bit machine arithmetic. -/
inductive TrapResult where
  | ok (v : Int)
  | trapOverflow
  | trapDivByZero
  | trapShiftOutOfRange
  deriving DecidableEq

/-- Exact mathematical integer semantics of binary operations. -/
def mathBinOp (op : CheckedBinOp) (a b : Int) : Int :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => Int.tdiv a b
  | .mod => Int.tmod a b
  | .shl => a * (2 : Int) ^ b.toNat

/-- Unguarded RV64 `DIV` instruction: silently returns `-1` on `b = 0` and `I64_MIN` on `I64_MIN / -1`. -/
def rv64RawDiv (a b : Int) : Int :=
  if b == 0 then -1
  else if a == I64_MIN && b == -1 then I64_MIN
  else wrapI64 (Int.tdiv a b)

/-- Unguarded RV64 `REM` instruction: silently returns `wrapI64 a` on `b = 0` and `0` on `I64_MIN % -1`. -/
def rv64RawRem (a b : Int) : Int :=
  if b == 0 then wrapI64 a
  else if a == I64_MIN && b == -1 then 0
  else wrapI64 (Int.tmod a b)

/-- Witness that unguarded RV64 `DIV` silently corrupts division by zero into `-1`. -/
theorem rv64RawDiv_silent_corrupt_zero (a : Int) : rv64RawDiv a 0 = -1 := by
  simp [rv64RawDiv]

/-- Checked RV64 lowering for binary 64-bit signed arithmetic with explicit trap guards. -/
def evalRv64Checked (op : CheckedBinOp) (a b : Int) : TrapResult :=
  match op with
  | .add => let r := a + b; if inI64BoundsB r then .ok (wrapI64 r) else .trapOverflow
  | .sub => let r := a - b; if inI64BoundsB r then .ok (wrapI64 r) else .trapOverflow
  | .mul => let r := a * b; if inI64BoundsB r then .ok (wrapI64 r) else .trapOverflow
  | .div =>
    if b == 0 then .trapDivByZero
    else if a == I64_MIN && b == -1 then .trapOverflow
    else if inI64BoundsB (Int.tdiv a b) then .ok (rv64RawDiv a b) else .trapOverflow
  | .mod =>
    if b == 0 then .trapDivByZero
    else if a == I64_MIN && b == -1 then .trapOverflow
    else if inI64BoundsB (Int.tmod a b) then .ok (rv64RawRem a b) else .trapOverflow
  | .shl =>
    if decide (0 ≤ b) && decide (b < 64) then
      let r := a * (2 : Int) ^ b.toNat
      if inI64BoundsB r then .ok (wrapI64 r) else .trapOverflow
    else .trapShiftOutOfRange

/-- Checked WASI (`i64.*`) lowering for binary 64-bit signed arithmetic. -/
def evalWasiChecked (op : CheckedBinOp) (a b : Int) : TrapResult :=
  match op with
  | .add => let r := a + b; if inI64BoundsB r then .ok (wrapI64 r) else .trapOverflow
  | .sub => let r := a - b; if inI64BoundsB r then .ok (wrapI64 r) else .trapOverflow
  | .mul => let r := a * b; if inI64BoundsB r then .ok (wrapI64 r) else .trapOverflow
  | .div =>
    if b == 0 then .trapDivByZero
    else if a == I64_MIN && b == -1 then .trapOverflow
    else if inI64BoundsB (Int.tdiv a b) then .ok (wrapI64 (Int.tdiv a b)) else .trapOverflow
  | .mod =>
    if b == 0 then .trapDivByZero
    else if a == I64_MIN && b == -1 then .trapOverflow
    else if inI64BoundsB (Int.tmod a b) then .ok (wrapI64 (Int.tmod a b)) else .trapOverflow
  | .shl =>
    if decide (0 ≤ b) && decide (b < 64) then
      let r := a * (2 : Int) ^ b.toNat
      if inI64BoundsB r then .ok (wrapI64 r) else .trapOverflow
    else .trapShiftOutOfRange

/-- Checked 64-bit signed unary negation (`neg`), trapping on `INT64_MIN`. -/
def evalCheckedNeg (a : Int) : TrapResult :=
  if a == I64_MIN then .trapOverflow
  else if inI64BoundsB (-a) then .ok (wrapI64 (-a)) else .trapOverflow

/-- Theorem: Checked RV64 and WASI lowerings are bit-for-bit semantically identical. -/
theorem rv64_wasi_checked_equiv (op : CheckedBinOp) (a b : Int) :
    evalRv64Checked op a b = evalWasiChecked op a b := by
  cases op <;> simp only [evalRv64Checked, evalWasiChecked]
  · by_cases hb : (b == 0) = true
    · simp [hb]
    · by_cases hm : (a == I64_MIN && b == -1) = true <;> simp [hb, hm, rv64RawDiv]
  · by_cases hb : (b == 0) = true
    · simp [hb]
    · by_cases hm : (a == I64_MIN && b == -1) = true <;> simp [hb, hm, rv64RawRem]

private theorem checked_wrap_ok {x r : Int}
    (h : (if inI64BoundsB x then TrapResult.ok (wrapI64 x) else .trapOverflow) = .ok r) :
    inI64Bounds r ∧ r = x := by
  by_cases hb : inI64BoundsB x = true
  · simp only [hb, ↓reduceIte, TrapResult.ok.injEq] at h
    have hbp := (inI64BoundsB_iff x).mp hb
    rw [wrapI64_id_of_inBounds hbp] at h
    subst h
    exact ⟨hbp, rfl⟩
  · simp [hb] at h

/-- Master E23 Soundness Theorem: whenever checked RV64 binary arithmetic succeeds,
    the machine result lies in `[-2^63, 2^63 - 1]` and equals the exact mathematical `Int`
    result (zero silent two's-complement wraparound, zero RV64 div-by-zero corruption). -/
theorem evalRv64Checked_sound (op : CheckedBinOp) (a b r : Int)
    (hok : evalRv64Checked op a b = .ok r) :
    inI64Bounds r ∧ r = mathBinOp op a b := by
  cases op with
  | add => exact checked_wrap_ok hok
  | sub => exact checked_wrap_ok hok
  | mul => exact checked_wrap_ok hok
  | div =>
    simp only [evalRv64Checked, mathBinOp] at hok ⊢
    by_cases hz : (b == 0) = true
    · simp [hz] at hok
    · by_cases hm : (a == I64_MIN && b == -1) = true
      · simp [hz, hm] at hok
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, hm, rv64RawDiv] at hok
        exact checked_wrap_ok hok
  | mod =>
    simp only [evalRv64Checked, mathBinOp] at hok ⊢
    by_cases hz : (b == 0) = true
    · simp [hz] at hok
    · by_cases hm : (a == I64_MIN && b == -1) = true
      · simp [hz, hm] at hok
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, hm, rv64RawRem] at hok
        exact checked_wrap_ok hok
  | shl =>
    simp only [evalRv64Checked, mathBinOp] at hok ⊢
    by_cases hrng : (decide (0 ≤ b) && decide (b < 64)) = true
    · simp only [hrng, ↓reduceIte] at hok
      exact checked_wrap_ok hok
    · simp [hrng] at hok

/-- Corollary: WASI checked binary arithmetic enjoys identical mathematical exactness. -/
theorem evalWasiChecked_sound (op : CheckedBinOp) (a b r : Int)
    (hok : evalWasiChecked op a b = .ok r) :
    inI64Bounds r ∧ r = mathBinOp op a b := by
  rw [← rv64_wasi_checked_equiv] at hok
  exact evalRv64Checked_sound op a b r hok

theorem checked_div_zero_traps (a : Int) :
    evalRv64Checked .div a 0 = .trapDivByZero := by simp [evalRv64Checked]

theorem checked_mod_zero_traps (a : Int) :
    evalRv64Checked .mod a 0 = .trapDivByZero := by simp [evalRv64Checked]

theorem checked_div_min_neg1_traps :
    evalRv64Checked .div I64_MIN (-1) = .trapOverflow := by decide

theorem checked_mod_min_neg1_traps :
    evalRv64Checked .mod I64_MIN (-1) = .trapOverflow := by decide

theorem checked_shl_oob_traps (a b : Int) (hoob : b < 0 ∨ 64 ≤ b) :
    evalRv64Checked .shl a b = .trapShiftOutOfRange := by
  unfold evalRv64Checked
  cases hoob with
  | inl hneg =>
    have h1 : decide (0 ≤ b) = false := decide_eq_false (by omega)
    simp [h1]
  | inr hhi =>
    have h2 : decide (b < 64) = false := decide_eq_false (by omega)
    simp [h2]

theorem evalCheckedNeg_sound (a r : Int) (hok : evalCheckedNeg a = .ok r) :
    inI64Bounds r ∧ r = -a := by
  unfold evalCheckedNeg at hok
  by_cases hmin : (a == I64_MIN) = true
  · simp [hmin] at hok
  · simp only [hmin, Bool.false_eq_true, ↓reduceIte] at hok
    exact checked_wrap_ok hok

theorem evalCheckedNeg_min_traps : evalCheckedNeg I64_MIN = .trapOverflow := by decide

/-! ============================================================================
    PART 1B: E23 — REACHABILITY FILTERING SEMANTIC PRESERVATION FROM `main`
    ============================================================================ -/

/-- Call-graph expression body for compiled functions (recursive, no derived `Repr`/`BEq`). -/
inductive CallExpr where
  | arg
  | lit (n : Int)
  | bin (op : CheckedBinOp) (lhs rhs : CallExpr)
  | neg (e : CallExpr)
  | call (callee : Nat) (e : CallExpr)

structure FnDef where
  fnId : Nat
  body : CallExpr

def directCallees : CallExpr → List Nat
  | .arg => []
  | .lit _ => []
  | .bin _ l r => directCallees l ++ directCallees r
  | .neg e => directCallees e
  | .call cid e => cid :: directCallees e

def lookupFn : List FnDef → Nat → Option FnDef
  | [], _ => none
  | fn :: rest, fid => if fn.fnId == fid then some fn else lookupFn rest fid

def filterReachable (prog : List FnDef) (keep : Nat → Bool) : List FnDef :=
  prog.filter (fun fn => keep fn.fnId)

def ReachClosed (prog : List FnDef) (mainId : Nat) (keep : Nat → Bool) : Prop :=
  keep mainId = true ∧
  ∀ fid fn, keep fid = true → lookupFn prog fid = some fn →
    ∀ cid, cid ∈ directCallees fn.body → keep cid = true

theorem lookupFn_filterReachable (prog : List FnDef) (keep : Nat → Bool) (fid : Nat)
    (hk : keep fid = true) :
    lookupFn (filterReachable prog keep) fid = lookupFn prog fid := by
  induction prog with
  | nil => rfl
  | cons fn rest ih =>
    unfold filterReachable at ih ⊢
    simp only [List.filter_cons]
    by_cases hmatch : (fn.fnId == fid) = true
    · have heq : fn.fnId = fid := beq_iff_eq.mp hmatch
      have hkf : keep fn.fnId = true := heq ▸ hk
      simp [hkf, lookupFn, hmatch]
    · cases hkf : keep fn.fnId <;> simp [lookupFn, hmatch, ih]

def evalCallExpr (fuel : Nat) (prog : List FnDef) (argVal : Int) : CallExpr → Option TrapResult
  | .arg => some (.ok argVal)
  | .lit n => some (if inI64BoundsB n then .ok n else .trapOverflow)
  | .bin op l r =>
    match evalCallExpr fuel prog argVal l with
    | some (.ok vl) =>
      match evalCallExpr fuel prog argVal r with
      | some (.ok vr) => some (evalRv64Checked op vl vr)
      | other => other
    | other => other
  | .neg e =>
    match evalCallExpr fuel prog argVal e with
    | some (.ok v) => some (evalCheckedNeg v)
    | other => other
  | .call cid e =>
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match evalCallExpr fuel' prog argVal e with
      | some (.ok v) =>
        match lookupFn prog cid with
        | none => none
        | some calleeFn => evalCallExpr fuel' prog v calleeFn.body
      | other => other

private theorem evalCallExpr_zero_indep (p1 p2 : List FnDef) (argVal : Int) (e : CallExpr) :
    evalCallExpr 0 p1 argVal e = evalCallExpr 0 p2 argVal e := by
  induction e with
  | arg => simp [evalCallExpr]
  | lit n => simp [evalCallExpr]
  | bin op l r ihl ihr => simp [evalCallExpr, ihl, ihr]
  | neg e ihe => simp [evalCallExpr, ihe]
  | call cid e _ => simp [evalCallExpr]

theorem evalCallExpr_filter_equiv (fuel : Nat) (prog : List FnDef) (mainId : Nat)
    (keep : Nat → Bool) (hclosed : ReachClosed prog mainId keep) :
    ∀ (e : CallExpr) (argVal : Int),
      (∀ cid, cid ∈ directCallees e → keep cid = true) →
      evalCallExpr fuel (filterReachable prog keep) argVal e = evalCallExpr fuel prog argVal e := by
  induction fuel with
  | zero =>
    intro e argVal _
    exact evalCallExpr_zero_indep (filterReachable prog keep) prog argVal e
  | succ f ihf =>
    intro e argVal hcallees
    induction e with
    | arg => simp [evalCallExpr]
    | lit n => simp [evalCallExpr]
    | bin op l r ihl ihr =>
      have hl : ∀ cid, cid ∈ directCallees l → keep cid = true :=
        fun cid hc => hcallees cid (List.mem_append_left _ hc)
      have hr : ∀ cid, cid ∈ directCallees r → keep cid = true :=
        fun cid hc => hcallees cid (List.mem_append_right _ hc)
      simp only [evalCallExpr, ihl hl, ihr hr]
    | neg e ihe =>
      simp only [evalCallExpr, ihe hcallees]
    | call cid e _ =>
      have hcid : keep cid = true := hcallees cid (List.Mem.head _)
      have he : ∀ c, c ∈ directCallees e → keep c = true :=
        fun c hc => hcallees c (List.Mem.tail _ hc)
      simp only [evalCallExpr]
      rw [ihf e argVal he]
      cases evalCallExpr f prog argVal e with
      | none => rfl
      | some res =>
        cases res with
        | trapOverflow | trapDivByZero | trapShiftOutOfRange => rfl
        | ok v =>
          rw [lookupFn_filterReachable prog keep cid hcid]
          cases hlu : lookupFn prog cid with
          | none => rfl
          | some calleeFn =>
            exact ihf calleeFn.body v (hclosed.2 cid calleeFn hcid hlu)

/-- Main E23 Reachability Theorem: reachability filtering preserves exact semantics
    of calling `main` (and transitively every reachable callee). -/
theorem reachability_filter_preserves_main (fuel : Nat) (prog : List FnDef) (mainId : Nat)
    (keep : Nat → Bool) (hclosed : ReachClosed prog mainId keep) (argVal : Int) :
    evalCallExpr (fuel + 1) (filterReachable prog keep) argVal (.call mainId (.lit argVal)) =
    evalCallExpr (fuel + 1) prog argVal (.call mainId (.lit argVal)) := by
  apply evalCallExpr_filter_equiv (fuel + 1) prog mainId keep hclosed
  intro cid hc
  simp only [directCallees, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  exact hclosed.1

/-! ============================================================================
    PART 2: E24 + E22 — `#vF64` VS `#vRat` SEPARATION, STRUCT FAIL PROPAGATION,
            AND MATCH-GUARD + MULTI-PRIMED LOOP PARITY SOUNDNESS
    ============================================================================ -/

/-- Runtime value domain (`WsVal`) separating IEEE-754 floats (`vF64`), exact rationals
    (`vRat`), integers (`vInt`), and failure atoms (`vFail`).
    No derived `Repr`/`BEq` on this recursive inductive type (zero `opaqueInfo`). -/
inductive WsVal where
  | vInt (n : Int)
  | vF64 (bits : Nat)
  | vRat (num : Int) (den : Nat)
  | vBool (b : Bool)
  | vUnit
  | vAtom (tag : Nat)
  | vFail (tag : Nat)
  | vTuple (elems : List WsVal)
  | vStruct (typeId : Nat) (fields : List (Nat × WsVal))

inductive WsValKind where
  | kInt | kF64 | kRat | kBool | kUnit | kAtom | kFail | kTuple | kStruct
  deriving DecidableEq

def WsVal.kind : WsVal → WsValKind
  | .vInt _ => .kInt
  | .vF64 _ => .kF64
  | .vRat _ _ => .kRat
  | .vBool _ => .kBool
  | .vUnit => .kUnit
  | .vAtom _ => .kAtom
  | .vFail _ => .kFail
  | .vTuple _ => .kTuple
  | .vStruct _ _ => .kStruct

def WsVal.isFail : WsVal → Bool
  | .vFail _ => true
  | _ => false

def TAG_TYPE_MIX : Nat := 101
def TAG_DIV_ZERO : Nat := 102
def TAG_ARITY_MISMATCH : Nat := 103
def TAG_UNBOUND_VAR : Nat := 104
def TAG_NO_MATCH_ARM : Nat := 105
def TAG_NON_BOOL_GUARD : Nat := 106

inductive NumOp where
  | add | sub | mul | div
  deriving DecidableEq

def f64Combine (op : NumOp) (a b : Nat) : Nat :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => if b == 0 then 0x7ff8000000000000 else a / b

def ratApply (op : NumOp) (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) : WsVal :=
  if d1 == 0 || d2 == 0 then .vFail TAG_DIV_ZERO
  else match op with
  | .add => .vRat (n1 * (d2 : Int) + n2 * (d1 : Int)) (d1 * d2)
  | .sub => .vRat (n1 * (d2 : Int) - n2 * (d1 : Int)) (d1 * d2)
  | .mul => .vRat (n1 * n2) (d1 * d2)
  | .div =>
    if n2 == 0 then .vFail TAG_DIV_ZERO
    else if n2 < 0 then .vRat (-(n1 * (d2 : Int))) (d1 * (-n2).toNat)
    else .vRat (n1 * (d2 : Int)) (d1 * n2.toNat)

/-- Strict numeric binary evaluation: propagates `vFail`, dispatches homogeneous types,
    and rejects all cross-kind mixing (including `vF64`/`vRat`) with `vFail TAG_TYPE_MIX`. -/
def evalNumBinOp (op : NumOp) (lhs rhs : WsVal) : WsVal :=
  match lhs, rhs with
  | .vFail t, _ => .vFail t
  | _, .vFail t => .vFail t
  | .vInt a, .vInt b =>
    match op with
    | .add => .vInt (a + b)
    | .sub => .vInt (a - b)
    | .mul => .vInt (a * b)
    | .div => if b == 0 then .vFail TAG_DIV_ZERO else .vInt (Int.tdiv a b)
  | .vF64 a, .vF64 b => .vF64 (f64Combine op a b)
  | .vRat n1 d1, .vRat n2 d2 => ratApply op n1 d1 n2 d2
  | _, _ => .vFail TAG_TYPE_MIX

theorem vF64_ne_vRat (bits : Nat) (num : Int) (den : Nat) :
    WsVal.vF64 bits ≠ WsVal.vRat num den := by intro h; cases h

theorem evalNumBinOp_no_f64_rat_mix (op : NumOp) (bits : Nat) (num : Int) (den : Nat) :
    evalNumBinOp op (.vF64 bits) (.vRat num den) = .vFail TAG_TYPE_MIX := rfl

theorem evalNumBinOp_no_rat_f64_mix (op : NumOp) (num : Int) (den : Nat) (bits : Nat) :
    evalNumBinOp op (.vRat num den) (.vF64 bits) = .vFail TAG_TYPE_MIX := rfl

theorem evalNumBinOp_f64_closed (op : NumOp) (a b : Nat) :
    (evalNumBinOp op (.vF64 a) (.vF64 b)).kind = .kF64 := rfl

theorem evalNumBinOp_rat_closed (op : NumOp) (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat)
    (hd1 : 0 < d1) (hd2 : 0 < d2) :
    (∃ nr dr, 0 < dr ∧ evalNumBinOp op (.vRat n1 d1) (.vRat n2 d2) = .vRat nr dr) ∨
    evalNumBinOp op (.vRat n1 d1) (.vRat n2 d2) = .vFail TAG_DIV_ZERO := by
  have hd1z : (d1 == 0) = false := beq_false_of_ne (Nat.ne_of_gt hd1)
  have hd2z : (d2 == 0) = false := beq_false_of_ne (Nat.ne_of_gt hd2)
  have hprod : 0 < d1 * d2 := Nat.mul_pos hd1 hd2
  cases op with
  | add =>
    exact Or.inl ⟨n1 * (d2 : Int) + n2 * (d1 : Int), d1 * d2, hprod, by
      simp [evalNumBinOp, ratApply, hd1z, hd2z]⟩
  | sub =>
    exact Or.inl ⟨n1 * (d2 : Int) - n2 * (d1 : Int), d1 * d2, hprod, by
      simp [evalNumBinOp, ratApply, hd1z, hd2z]⟩
  | mul =>
    exact Or.inl ⟨n1 * n2, d1 * d2, hprod, by
      simp [evalNumBinOp, ratApply, hd1z, hd2z]⟩
  | div =>
    by_cases hn2 : (n2 == 0) = true
    · exact Or.inr (by simp [evalNumBinOp, ratApply, hd1z, hd2z, hn2])
    · have hn2ne : n2 ≠ 0 := by intro h; subst h; simp at hn2
      by_cases hlt : n2 < 0
      · have hpos : 0 < (-n2).toNat := by omega
        exact Or.inl ⟨-(n1 * (d2 : Int)), d1 * (-n2).toNat, Nat.mul_pos hd1 hpos, by
          simp [evalNumBinOp, ratApply, hd1z, hd2z, hn2, hlt]⟩
      · have hpos : 0 < n2.toNat := by omega
        exact Or.inl ⟨n1 * (d2 : Int), d1 * n2.toNat, Nat.mul_pos hd1 hpos, by
          simp [evalNumBinOp, ratApply, hd1z, hd2z, hn2, hlt]⟩

/-! ============================================================================
    PART 2B: STRUCT CONSTRUCTOR FAILURE PROPAGATION (NO EMBEDDED `#vFail`)
    ============================================================================ -/

def firstFieldFail : List (Nat × WsVal) → Option Nat
  | [] => none
  | (_, .vFail tag) :: _ => some tag
  | (_, _) :: rest => firstFieldFail rest

def evalStructCtor (typeId : Nat) (args : List (Nat × WsVal)) : WsVal :=
  match firstFieldFail args with
  | some tag => .vFail tag
  | none => .vStruct typeId args

theorem firstFieldFail_none_implies_no_fail (args : List (Nat × WsVal))
    (hnone : firstFieldFail args = none) :
    ∀ k v, (k, v) ∈ args → v.isFail = false := by
  induction args with
  | nil => intro _ _ h; cases h
  | cons hd rest ih =>
    rcases hd with ⟨hk, hv⟩
    cases hv with
    | vFail _ => simp [firstFieldFail] at hnone
    | vInt _ | vF64 _ | vRat _ _ | vBool _ | vUnit | vAtom _ | vTuple _ | vStruct _ _ =>
      simp only [firstFieldFail] at hnone
      intro k v hmem
      cases hmem with
      | head => rfl
      | tail _ htail => exact ih hnone k v htail

/-- Struct constructors never store a `#vFail` atom inside any plain field. -/
theorem structCtor_never_embeds_fail (typeId tid : Nat) (args fields : List (Nat × WsVal))
    (hs : evalStructCtor typeId args = .vStruct tid fields) :
    tid = typeId ∧ fields = args ∧ ∀ k v, (k, v) ∈ fields → ∀ tag, v ≠ .vFail tag := by
  unfold evalStructCtor at hs
  cases hf : firstFieldFail args with
  | some _ => simp [hf] at hs
  | none =>
    simp only [hf, WsVal.vStruct.injEq] at hs
    rcases hs with ⟨htid, hfs⟩
    refine ⟨htid.symm, hfs.symm, ?_⟩
    intro k v hmem tag hfail
    subst hfs
    have hnf := firstFieldFail_none_implies_no_fail args hf k v hmem
    subst hfail
    simp [WsVal.isFail] at hnf

theorem structCtor_propagates_any_fail (typeId : Nat) (args : List (Nat × WsVal))
    (k tag : Nat) (hmem : (k, .vFail tag) ∈ args) :
    ∃ failTag, evalStructCtor typeId args = .vFail failTag := by
  unfold evalStructCtor
  cases hf : firstFieldFail args with
  | some ft => exact ⟨ft, rfl⟩
  | none =>
    have hnf := firstFieldFail_none_implies_no_fail args hf k (.vFail tag) hmem
    simp [WsVal.isFail] at hnf

/-! ============================================================================
    PART 2C: MATCH-ARM GUARD EVALUATION & MULTI-PRIMED LOOP-STATE PARITY
    ============================================================================ -/

abbrev WsEnv := List (Nat × WsVal)

def envLookup : WsEnv → Nat → Option WsVal
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else envLookup rest x

inductive EvalExpr where
  | val (v : WsVal)
  | var (x : Nat)
  | numBin (op : NumOp) (l r : EvalExpr)
  | eqInt (l r : EvalExpr)
  | ltInt (l r : EvalExpr)

def evalExpr (env : WsEnv) : EvalExpr → WsVal
  | .val v => v
  | .var x => match envLookup env x with | some v => v | none => .vFail TAG_UNBOUND_VAR
  | .numBin op l r => evalNumBinOp op (evalExpr env l) (evalExpr env r)
  | .eqInt l r =>
    match evalExpr env l, evalExpr env r with
    | .vFail t, _ => .vFail t
    | _, .vFail t => .vFail t
    | .vInt a, .vInt b => .vBool (a == b)
    | _, _ => .vFail TAG_TYPE_MIX
  | .ltInt l r =>
    match evalExpr env l, evalExpr env r with
    | .vFail t, _ => .vFail t
    | _, .vFail t => .vFail t
    | .vInt a, .vInt b => .vBool (decide (a < b))
    | _, _ => .vFail TAG_TYPE_MIX

inductive WsPat where
  | wild | bind (x : Nat) | litInt (n : Int) | rangeIncl (lo hi : Int)
  deriving DecidableEq

def matchPat (p : WsPat) (scrut : WsVal) : Option WsEnv :=
  match p, scrut with
  | .wild, _ => some []
  | .bind x, v => some [(x, v)]
  | .litInt n, .vInt m => if n == m then some [] else none
  | .rangeIncl lo hi, .vInt m => if decide (lo ≤ m) && decide (m ≤ hi) then some [] else none
  | _, _ => none

structure MatchArm where
  pat : WsPat
  guard : Option EvalExpr
  body : EvalExpr

def evalMatchInterp (baseEnv : WsEnv) (scrut : WsVal) : List MatchArm → WsVal
  | [] => .vFail TAG_NO_MATCH_ARM
  | arm :: rest =>
    match matchPat arm.pat scrut with
    | none => evalMatchInterp baseEnv scrut rest
    | some binds =>
      let armEnv := binds ++ baseEnv
      match arm.guard with
      | none => evalExpr armEnv arm.body
      | some gExpr =>
        match evalExpr armEnv gExpr with
        | .vBool true => evalExpr armEnv arm.body
        | .vBool false => evalMatchInterp baseEnv scrut rest
        | .vFail t => .vFail t
        | _ => .vFail TAG_NON_BOOL_GUARD

inductive LoweredArmOutcome where
  | taken (v : WsVal)
  | fallthrough

def evalCompiledArm (baseEnv : WsEnv) (scrut : WsVal) (arm : MatchArm) : LoweredArmOutcome :=
  match matchPat arm.pat scrut with
  | none => .fallthrough
  | some binds =>
    let scopedFrame := binds ++ baseEnv
    match arm.guard with
    | none => .taken (evalExpr scopedFrame arm.body)
    | some gExpr =>
      match evalExpr scopedFrame gExpr with
      | .vBool true => .taken (evalExpr scopedFrame arm.body)
      | .vBool false => .fallthrough
      | .vFail t => .taken (.vFail t)
      | _ => .taken (.vFail TAG_NON_BOOL_GUARD)

def evalMatchCompiled (baseEnv : WsEnv) (scrut : WsVal) : List MatchArm → WsVal
  | [] => .vFail TAG_NO_MATCH_ARM
  | arm :: rest =>
    match evalCompiledArm baseEnv scrut arm with
    | .taken v => v
    | .fallthrough => evalMatchCompiled baseEnv scrut rest

theorem match_guard_backtrack_no_leak (baseEnv : WsEnv) (scrut : WsVal)
    (arm : MatchArm) (rest : List MatchArm) (binds : WsEnv) (gExpr : EvalExpr)
    (hpat : matchPat arm.pat scrut = some binds)
    (hguard : arm.guard = some gExpr)
    (hfalse : evalExpr (binds ++ baseEnv) gExpr = .vBool false) :
    evalMatchInterp baseEnv scrut (arm :: rest) = evalMatchInterp baseEnv scrut rest := by
  simp [evalMatchInterp, hpat, hguard, hfalse]

theorem match_interp_compiled_equiv (baseEnv : WsEnv) (scrut : WsVal) (arms : List MatchArm) :
    evalMatchInterp baseEnv scrut arms = evalMatchCompiled baseEnv scrut arms := by
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
    simp only [evalMatchInterp, evalMatchCompiled, evalCompiledArm]
    cases hpat : matchPat arm.pat scrut with
    | none => simp [ih]
    | some binds =>
      cases hguard : arm.guard with
      | none => simp
      | some gExpr =>
        simp only
        cases evalExpr (binds ++ baseEnv) gExpr with
        | vBool b => cases b <;> simp [ih]
        | vFail _ | vInt _ | vF64 _ | vRat _ _ | vUnit | vAtom _ | vTuple _ | vStruct _ _ => simp

structure MultiPrimeUpdate where
  targets : List Nat
  rhsExprs : List EvalExpr

inductive LoopStepOutcome where
  | nextState (env : WsEnv)
  | trapped (tag : Nat)

def evalRhsList (snapEnv : WsEnv) : List EvalExpr → Sum Nat (List WsVal)
  | [] => .inr []
  | e :: es =>
    match evalExpr snapEnv e with
    | .vFail tag => .inl tag
    | v =>
      match evalRhsList snapEnv es with
      | .inl tag => .inl tag
      | .inr vs => .inr (v :: vs)

def commitPrimedSlots : List Nat → List WsVal → WsEnv → WsEnv
  | [], [], env => env
  | x :: xs, v :: vs, env => (x, v) :: commitPrimedSlots xs vs env
  | _, _, env => env

def evalLoopStepInterp (env : WsEnv) (upd : MultiPrimeUpdate) : LoopStepOutcome :=
  if upd.targets.length != upd.rhsExprs.length then .trapped TAG_ARITY_MISMATCH
  else match evalRhsList env upd.rhsExprs with
    | .inl tag => .trapped tag
    | .inr vals => .nextState (commitPrimedSlots upd.targets vals env)

def evalCompiledTemps (snapEnv : WsEnv) : List Nat → List EvalExpr → Sum Nat (List (Nat × WsVal))
  | [], [] => .inr []
  | x :: xs, e :: es =>
    match evalExpr snapEnv e with
    | .vFail tag => .inl tag
    | v =>
      match evalCompiledTemps snapEnv xs es with
      | .inl tag => .inl tag
      | .inr rest => .inr ((x, v) :: rest)
  | _, _ => .inl TAG_ARITY_MISMATCH

def evalLoopStepCompiled (env : WsEnv) (upd : MultiPrimeUpdate) : LoopStepOutcome :=
  if upd.targets.length != upd.rhsExprs.length then .trapped TAG_ARITY_MISMATCH
  else match evalCompiledTemps env upd.targets upd.rhsExprs with
    | .inl tag => .trapped tag
    | .inr temps => .nextState (temps ++ env)

private theorem compiledTemps_eq_interp (env : WsEnv) (targets : List Nat) (exprs : List EvalExpr)
    (hlen : targets.length = exprs.length) :
    (match evalCompiledTemps env targets exprs with
     | .inl tag => LoopStepOutcome.trapped tag
     | .inr temps => LoopStepOutcome.nextState (temps ++ env)) =
    (match evalRhsList env exprs with
     | .inl tag => LoopStepOutcome.trapped tag
     | .inr vals => LoopStepOutcome.nextState (commitPrimedSlots targets vals env)) := by
  induction targets generalizing exprs with
  | nil =>
    cases exprs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases exprs with
    | nil => simp at hlen
    | cons e es =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [evalCompiledTemps, evalRhsList]
      cases evalExpr env e with
      | vFail _ => rfl
      | vInt _ | vF64 _ | vRat _ _ | vBool _ | vUnit | vAtom _ | vTuple _ | vStruct _ _ =>
        have hrec := ih es hlen
        cases ht : evalCompiledTemps env xs es <;>
        cases hr : evalRhsList env es <;>
        simp [ht, hr] at hrec ⊢
        · exact hrec
        · simp [commitPrimedSlots, hrec]

theorem loop_step_interp_compiled_equiv (env : WsEnv) (upd : MultiPrimeUpdate) :
    evalLoopStepInterp env upd = evalLoopStepCompiled env upd := by
  unfold evalLoopStepInterp evalLoopStepCompiled
  by_cases hlen : upd.targets.length = upd.rhsExprs.length
  · have hne : (upd.targets.length != upd.rhsExprs.length) = false := by simp [hlen]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact (compiledTemps_eq_interp env upd.targets upd.rhsExprs hlen).symm
  · have hne : (upd.targets.length != upd.rhsExprs.length) = true := bne_iff_ne.mpr hlen
    simp [hne]

def runLoopInterp (fuel : Nat) (env : WsEnv) (cond : EvalExpr) (upd : MultiPrimeUpdate) :
    LoopStepOutcome :=
  match fuel with
  | 0 => .nextState env
  | fuel' + 1 =>
    match evalExpr env cond with
    | .vBool false => .nextState env
    | .vBool true =>
      match evalLoopStepInterp env upd with
      | .trapped tag => .trapped tag
      | .nextState env' => runLoopInterp fuel' env' cond upd
    | .vFail tag => .trapped tag
    | _ => .trapped TAG_NON_BOOL_GUARD

def runLoopCompiled (fuel : Nat) (env : WsEnv) (cond : EvalExpr) (upd : MultiPrimeUpdate) :
    LoopStepOutcome :=
  match fuel with
  | 0 => .nextState env
  | fuel' + 1 =>
    match evalExpr env cond with
    | .vBool false => .nextState env
    | .vBool true =>
      match evalLoopStepCompiled env upd with
      | .trapped tag => .trapped tag
      | .nextState env' => runLoopCompiled fuel' env' cond upd
    | .vFail tag => .trapped tag
    | _ => .trapped TAG_NON_BOOL_GUARD

theorem loop_run_interp_compiled_equiv (fuel : Nat) (env : WsEnv) (cond : EvalExpr)
    (upd : MultiPrimeUpdate) :
    runLoopInterp fuel env cond upd = runLoopCompiled fuel env cond upd := by
  induction fuel generalizing env with
  | zero => rfl
  | succ f ih =>
    simp only [runLoopInterp, runLoopCompiled]
    cases evalExpr env cond with
    | vBool b =>
      cases b with
      | false => rfl
      | true =>
        rw [loop_step_interp_compiled_equiv env upd]
        cases evalLoopStepCompiled env upd with
        | trapped _ => rfl
        | nextState env' => exact ih env'
    | vFail _ | vInt _ | vF64 _ | vRat _ _ | vUnit | vAtom _ | vTuple _ | vStruct _ _ => rfl

/-- Simultaneous Swap Witness: `(a', b') = (b, a)` reads pre-step snapshot without clobbering. -/
theorem loop_simultaneous_swap_sound (va vb : Int) :
    let env0 : WsEnv := [(1, .vInt va), (2, .vInt vb)]
    let swapUpd : MultiPrimeUpdate := { targets := [1, 2], rhsExprs := [.var 2, .var 1] }
    match evalLoopStepInterp env0 swapUpd with
    | .nextState env1 => envLookup env1 1 = some (.vInt vb) ∧ envLookup env1 2 = some (.vInt va)
    | .trapped _ => False := by
  simp [evalLoopStepInterp, evalRhsList, evalExpr, envLookup, commitPrimedSlots]

end ZedVerify.ZedcE23E24CheckedIntAndF64EvalSound
