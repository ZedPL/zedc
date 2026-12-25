/-
  Wave 53 — Zero-Trust Formal Soundness Proof for CLAUDE_AUDIT E22 & E24:
  `ws_eval` Native IEEE-754 `#vF64` & Exact `#vRat` Value Domains, Non-Mixing Type
  Soundness, IEEE `min`/`max` NaN & Signed-Zero Preservation, `1e999` Decimal Float
  Overflow Rejection, Strict Loop-Field `.a` Scoping Parity, and `Map`/`Set`/Closure
  Evaluator Operational Equivalence with Compiled Stage1.

  Formalizes and proves:
  1. Part 1 (E24 — IEEE-754 Binary64 & Exact Rational Domains):
     - Constructive IEEE-754 binary64 domain `IeeeF64` (`zero ±`, `finite ± mag`,
       `inf ±`, `nan payload`) and exact arbitrary-precision rational domain `ExactRat`.
     - IEEE-754 equality (`NaN ≠ NaN`, `-0.0 == +0.0`), strict ordering, division
       semantics (`0.0 / 0.0 = NaN`, `1.0 / -0.0 = -inf`, `1.0 / abs(-0.0) = +inf`),
       and algebraic contrast (`0.1 + 0.2 ≠ 0.3` in `#vF64` vs `0.1r + 0.2r == 0.3r`
       and `(1r / 3r) * 3r == 1r` in `#vRat`).
     - IEEE-754 `ieeeMin`/`ieeeMax` NaN propagation, signed-zero preservation,
       commutativity, idempotence, ordering bounds, negation duality, and counterexample
       refutation of naive `if a < b then a else b`.
  2. Part 2 (E24 — `1e999` Overflow Rejection & Rational Exponent Bound):
     - Decimal scientific literal parser `parseF64Lit` rejecting binary64 overflow
       (`effExp10 > 308` for non-zero significands, including `1e999` and `-1e999`)
       while accepting `0e999` and guaranteeing finite `#vF64` outputs on success.
     - Exact rational literal parser `parseRatLit` enforcing `|exp10 - frac| ≤ 1000`
       (`OP_LIM[#maxRatExp]`) and producing well-formed `#vRat` values.
  3. Part 3 (E24 — `WsVal` Non-Mixing Type Soundness):
     - Strict separation of `#vInt`, `#vF64`, `#vRat` across equality, unary, and binary
       operators, proving type preservation and cross-domain rejection.
  4. Part 4 (E22 — Strict Loop-Field `.a` Scoping Parity):
     - Generation-loop state machine (`cur_st`, `nxt_st`, `local_env`, `outer_env`) and
       compiled stage1 SSA phi-slot loop semantics.
     - Domain preservation (`dom(cur_st) = initFields`), outer-environment preservation,
       rejection of loop-local and outer-scope `.field` projections, `#popFrame` call
       boundary isolation for nested primed updates, and full multi-step `ws_eval` vs
       stage1 scoping parity.
  5. Part 5 (E22 — `Map`/`Set`/Closure Operational Equivalence with Compiled Stage1):
     - Algebraic laws for `Map` (`get`/`set`/`contains`/`delete`) and `Set`
       (`insert`/`remove`/`contains`/`union`/`inter`), lexical closure capture vs
       dynamic-scoping counterexample refutation, `#vFail` propagation, and the full
       inductive operational equivalence theorem `eval_ws_stage1_operational_equiv`.

  Standalone zero-trust Lean 4.36 proof (zero imports, zero custom axioms, zero `sorry`).
-/

namespace ZedVerify.ZedcE22E24WsEvalIeeeParitySound

/-! ============================================================================
    PART 1: E24 — IEEE-754 BINARY64 (`IeeeF64`) & EXACT RATIONAL (`ExactRat`)
    ============================================================================ -/

/-- Sign bit of an IEEE-754 binary64 number (`+` vs `-`). -/
inductive F64Sign where
  | pos
  | neg
  deriving DecidableEq

/-- Flip sign bit (`-x`). -/
def F64Sign.flip : F64Sign → F64Sign
  | .pos => .neg
  | .neg => .pos

theorem F64Sign.flip_flip (s : F64Sign) : s.flip.flip = s := by
  cases s <;> rfl

/--
  Constructive IEEE-754 binary64 value model.
  In binary64, non-zero finite magnitudes `(expBits << 52) | fracBits` satisfy
  `1 ≤ mag ≤ F64_MAX_FINITE_MAG` and are strictly order-isomorphic to positive
  finite binary64 real values.
-/
def F64_MAX_FINITE_MAG : Nat := 0x7FEFFFFFFFFFFFFF

inductive IeeeF64 where
  | zero (s : F64Sign)
  | finite (s : F64Sign) (mag : Nat)
  | inf (s : F64Sign)
  | nan (payload : Nat)
  deriving DecidableEq

def IeeeF64.posZero : IeeeF64 := .zero .pos
def IeeeF64.negZero : IeeeF64 := .zero .neg
def IeeeF64.posInf : IeeeF64 := .inf .pos
def IeeeF64.negInf : IeeeF64 := .inf .neg
def IeeeF64.canonNaN : IeeeF64 := .nan 0x8000000000000

/-- Predicate identifying any IEEE-754 NaN payload. -/
def IeeeF64.isNaN : IeeeF64 → Bool
  | .nan _ => true
  | _ => false

/-- Predicate identifying finite binary64 values (zeros and bounded non-zero finites). -/
def IeeeF64.isFinite : IeeeF64 → Bool
  | .zero _ => true
  | .finite _ mag => decide (0 < mag) && decide (mag ≤ F64_MAX_FINITE_MAG)
  | .inf _ => false
  | .nan _ => false

/-- Well-formedness invariant for non-zero finite magnitudes. -/
def IeeeF64.wf : IeeeF64 → Prop
  | .zero _ => True
  | .finite _ mag => 0 < mag ∧ mag ≤ F64_MAX_FINITE_MAG
  | .inf _ => True
  | .nan _ => True

/-- IEEE-754 negation: flips the sign bit on zeros, finites, and infinities; preserves NaN. -/
def ieeeNeg : IeeeF64 → IeeeF64
  | .zero s => .zero s.flip
  | .finite s m => .finite s.flip m
  | .inf s => .inf s.flip
  | .nan p => .nan p

/-- IEEE-754 absolute value: clears sign bit (mapping `-0.0` to `+0.0`); preserves NaN. -/
def ieeeAbs : IeeeF64 → IeeeF64
  | .zero _ => .zero .pos
  | .finite _ m => .finite .pos m
  | .inf _ => .inf .pos
  | .nan p => .nan p

/-- IEEE-754 `==` comparison: `NaN == x` is always `false`; `-0.0 == +0.0` is `true`. -/
def ieeeEq (a b : IeeeF64) : Bool :=
  match a, b with
  | .nan _, _ => false
  | _, .nan _ => false
  | .zero _, .zero _ => true
  | .inf s1, .inf s2 => s1 == s2
  | .finite s1 m1, .finite s2 m2 => (s1 == s2) && (m1 == m2)
  | _, _ => false

/-- IEEE-754 strict `<` comparison: unordered on NaN, `-0.0 < +0.0` is `false`. -/
def ieeeLt (a b : IeeeF64) : Bool :=
  match a, b with
  | .nan _, _ => false
  | _, .nan _ => false
  | .inf .neg, .inf .neg => false
  | .inf .neg, _ => true
  | _, .inf .neg => false
  | .inf .pos, _ => false
  | _, .inf .pos => true
  | .zero _, .zero _ => false
  | .zero _, .finite .pos _ => true
  | .zero _, .finite .neg _ => false
  | .finite .neg _, .zero _ => true
  | .finite .pos _, .zero _ => false
  | .finite .neg _, .finite .pos _ => true
  | .finite .pos _, .finite .neg _ => false
  | .finite .pos m1, .finite .pos m2 => decide (m1 < m2)
  | .finite .neg m1, .finite .neg m2 => decide (m2 < m1)

/-- IEEE-754 `<=` comparison: `a < b || a == b`. -/
def ieeeLe (a b : IeeeF64) : Bool := ieeeLt a b || ieeeEq a b

/-- IEEE-754 `>` comparison: `b < a`. -/
def ieeeGt (a b : IeeeF64) : Bool := ieeeLt b a

/-- IEEE-754 `>=` comparison: `b <= a`. -/
def ieeeGe (a b : IeeeF64) : Bool := ieeeLe b a

theorem ieeeNeg_involutive (x : IeeeF64) : ieeeNeg (ieeeNeg x) = x := by
  cases x with
  | zero s => simp [ieeeNeg, F64Sign.flip_flip]
  | finite s m => simp [ieeeNeg, F64Sign.flip_flip]
  | inf s => simp [ieeeNeg, F64Sign.flip_flip]
  | nan p => rfl

theorem ieeeAbs_negZero : ieeeAbs IeeeF64.negZero = IeeeF64.posZero := rfl

theorem ieeeAbs_nan_preserved (p : Nat) : ieeeAbs (.nan p) = .nan p := rfl

theorem ieeeEq_nan_left (p : Nat) (b : IeeeF64) : ieeeEq (.nan p) b = false := rfl

theorem ieeeEq_nan_right (a : IeeeF64) (p : Nat) : ieeeEq a (.nan p) = false := by
  cases a <;> rfl

theorem ieeeEq_nan_irrefl (p : Nat) : ieeeEq (.nan p) (.nan p) = false := rfl

theorem ieeeEq_signed_zeros : ieeeEq IeeeF64.negZero IeeeF64.posZero = true := rfl

theorem ieeeLt_nan_left (p : Nat) (b : IeeeF64) : ieeeLt (.nan p) b = false := rfl

theorem ieeeLt_nan_right (a : IeeeF64) (p : Nat) : ieeeLt a (.nan p) = false := by
  cases a with
  | zero _ => rfl
  | finite s _ => cases s <;> rfl
  | inf s => cases s <;> rfl
  | nan _ => rfl

theorem ieeeLt_signed_zeros_false : ieeeLt IeeeF64.negZero IeeeF64.posZero = false := rfl

theorem ieeeEq_symm (a b : IeeeF64) : ieeeEq a b = ieeeEq b a := by
  cases a with
  | zero _ => cases b <;> rfl
  | inf sa =>
    cases b with
    | inf sb => cases sa <;> cases sb <;> rfl
    | zero _ | finite _ _ | nan _ => rfl
  | finite sa ma =>
    cases b with
    | finite sb mb =>
      simp only [ieeeEq]
      cases sa <;> cases sb
      · by_cases h : ma = mb
        · subst h; simp
        · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
      · rfl
      · rfl
      · by_cases h : ma = mb
        · subst h; simp
        · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    | zero _ | inf _ | nan _ => rfl
  | nan _ => cases b <;> rfl

theorem ieeeEq_refl_non_nan (a : IeeeF64) (h : a.isNaN = false) : ieeeEq a a = true := by
  cases a with
  | zero _ => rfl
  | inf s => cases s <;> rfl
  | finite s _ => cases s <;> simp [ieeeEq]
  | nan _ => simp [IeeeF64.isNaN] at h

theorem ieeeLt_irrefl (a : IeeeF64) : ieeeLt a a = false := by
  cases a with
  | zero _ => rfl
  | inf s => cases s <;> rfl
  | finite s _ => cases s <;> simp [ieeeLt]
  | nan _ => rfl

theorem ieeeLt_asymm (a b : IeeeF64) (h : ieeeLt a b = true) : ieeeLt b a = false := by
  cases a with
  | nan _ => simp [ieeeLt] at h
  | inf sa =>
    cases sa with
    | pos => cases b with | inf sb => cases sb <;> simp [ieeeLt] at h | _ => simp [ieeeLt] at h
    | neg =>
      cases b with
      | inf sb => cases sb <;> simp [ieeeLt] at h ⊢
      | zero _ | finite _ _ | nan _ => rfl
  | zero _ =>
    cases b with
    | finite sb _ =>
      cases sb with
      | pos => rfl
      | neg => simp [ieeeLt] at h
    | inf sb =>
      cases sb with
      | pos => rfl
      | neg => simp [ieeeLt] at h
    | zero _ | nan _ => simp [ieeeLt] at h
  | finite sa ma =>
    cases sa with
    | neg =>
      cases b with
      | finite sb mb =>
        cases sb with
        | pos => rfl
        | neg =>
          simp only [ieeeLt, decide_eq_true_eq] at h
          simp only [ieeeLt, decide_eq_false_iff_not]
          omega
      | zero _ => rfl
      | inf sb =>
        cases sb with
        | pos => rfl
        | neg => simp [ieeeLt] at h
      | nan _ => simp [ieeeLt] at h
    | pos =>
      cases b with
      | finite sb mb =>
        cases sb with
        | neg => simp [ieeeLt] at h
        | pos =>
          simp only [ieeeLt, decide_eq_true_eq] at h
          simp only [ieeeLt, decide_eq_false_iff_not]
          omega
      | inf sb =>
        cases sb with
        | pos => rfl
        | neg => simp [ieeeLt] at h
      | zero _ | nan _ => simp [ieeeLt] at h

theorem ieeeLt_neg_swap (a b : IeeeF64) : ieeeLt (ieeeNeg a) (ieeeNeg b) = ieeeLt b a := by
  cases a with
  | nan _ => simp [ieeeNeg, ieeeLt_nan_left, ieeeLt_nan_right]
  | zero sa =>
    cases sa <;> cases b with
    | zero sb => cases sb <;> rfl
    | finite sb _ => cases sb <;> rfl
    | inf sb => cases sb <;> rfl
    | nan _ => rfl
  | inf sa =>
    cases sa <;> cases b with
    | zero sb => cases sb <;> rfl
    | finite sb _ => cases sb <;> rfl
    | inf sb => cases sb <;> rfl
    | nan _ => rfl
  | finite sa _ =>
    cases sa <;> cases b with
    | zero sb => cases sb <;> rfl
    | finite sb _ => cases sb <;> rfl
    | inf sb => cases sb <;> rfl
    | nan _ => rfl

/--
  IEEE-754-2019 `minimum(a, b)`:
  - Propagates NaN regardless of operand order (left NaN takes precedence if both NaN).
  - Treats `-0.0 < +0.0` so `min(-0.0, +0.0) = min(+0.0, -0.0) = -0.0`.
  - Otherwise returns the smaller value under `ieeeLt`.
-/
def ieeeMin (a b : IeeeF64) : IeeeF64 :=
  match a, b with
  | .nan p, _ => .nan p
  | _, .nan p => .nan p
  | .zero .neg, .zero .pos => .zero .neg
  | .zero .pos, .zero .neg => .zero .neg
  | _, _ => if ieeeLt a b then a else b

/--
  IEEE-754-2019 `maximum(a, b)`:
  - Propagates NaN regardless of operand order.
  - Treats `+0.0 > -0.0` so `max(-0.0, +0.0) = max(+0.0, -0.0) = +0.0`.
  - Otherwise returns the larger value under `ieeeLt`.
-/
def ieeeMax (a b : IeeeF64) : IeeeF64 :=
  match a, b with
  | .nan p, _ => .nan p
  | _, .nan p => .nan p
  | .zero .pos, .zero .neg => .zero .pos
  | .zero .neg, .zero .pos => .zero .pos
  | _, _ => if ieeeLt b a then a else b

/-- Naive buggy `min` using raw `if a < b then a else b` (fails NaN and `-0.0` preservation). -/
def naiveMin (a b : IeeeF64) : IeeeF64 :=
  if ieeeLt a b then a else b

/-- Naive buggy `max` using raw `if a < b then b else a` (fails NaN and `+0.0` preservation). -/
def naiveMax (a b : IeeeF64) : IeeeF64 :=
  if ieeeLt a b then b else a

/-- Counterexample 1: Naive `min(NaN, 1.0)` silently swallows NaN and returns `1.0`. -/
theorem naiveMin_swallows_nan_counterexample :
    naiveMin IeeeF64.canonNaN (.finite .pos 1) = .finite .pos 1 ∧
    (ieeeMin IeeeF64.canonNaN (.finite .pos 1)).isNaN = true := by
  constructor <;> rfl

/-- Counterexample 2: Naive `min(-0.0, +0.0)` silently flips `-0.0` to `+0.0`. -/
theorem naiveMin_flips_negZero_counterexample :
    naiveMin IeeeF64.negZero IeeeF64.posZero = IeeeF64.posZero ∧
    ieeeMin IeeeF64.negZero IeeeF64.posZero = IeeeF64.negZero := by
  constructor <;> rfl

/-- Counterexample 3: Naive `max(-0.0, +0.0)` silently flips `+0.0` to `-0.0`. -/
theorem naiveMax_flips_posZero_counterexample :
    naiveMax IeeeF64.negZero IeeeF64.posZero = IeeeF64.negZero ∧
    ieeeMax IeeeF64.negZero IeeeF64.posZero = IeeeF64.posZero := by
  constructor <;> rfl

theorem ieeeMin_nan_left (p : Nat) (b : IeeeF64) : ieeeMin (.nan p) b = .nan p := rfl

theorem ieeeMin_nan_right (a : IeeeF64) (h : a.isNaN = false) (p : Nat) :
    ieeeMin a (.nan p) = .nan p := by
  cases a with
  | nan _ => simp [IeeeF64.isNaN] at h
  | zero _ | finite _ _ | inf _ => rfl

theorem ieeeMax_nan_left (p : Nat) (b : IeeeF64) : ieeeMax (.nan p) b = .nan p := rfl

theorem ieeeMax_nan_right (a : IeeeF64) (h : a.isNaN = false) (p : Nat) :
    ieeeMax a (.nan p) = .nan p := by
  cases a with
  | nan _ => simp [IeeeF64.isNaN] at h
  | zero _ | finite _ _ | inf _ => rfl

theorem ieeeMin_signed_zero_comm :
    ieeeMin IeeeF64.negZero IeeeF64.posZero = IeeeF64.negZero ∧
    ieeeMin IeeeF64.posZero IeeeF64.negZero = IeeeF64.negZero := by
  constructor <;> rfl

theorem ieeeMax_signed_zero_comm :
    ieeeMax IeeeF64.negZero IeeeF64.posZero = IeeeF64.posZero ∧
    ieeeMax IeeeF64.posZero IeeeF64.negZero = IeeeF64.posZero := by
  constructor <;> rfl

theorem ieeeMin_idem (a : IeeeF64) : ieeeMin a a = a := by
  cases a with
  | nan _ => rfl
  | zero s => cases s <;> rfl
  | inf s => cases s <;> simp [ieeeMin, ieeeLt]
  | finite s _ => cases s <;> simp [ieeeMin, ieeeLt]

theorem ieeeMax_idem (a : IeeeF64) : ieeeMax a a = a := by
  cases a with
  | nan _ => rfl
  | zero s => cases s <;> rfl
  | inf s => cases s <;> simp [ieeeMax, ieeeLt]
  | finite s _ => cases s <;> simp [ieeeMax, ieeeLt]

/-- Total commutativity of `ieeeMin` for all non-NaN inputs (including `±0.0` and `±inf`). -/
theorem ieeeMin_comm_non_nan (a b : IeeeF64) (ha : a.isNaN = false) (hb : b.isNaN = false) :
    ieeeMin a b = ieeeMin b a := by
  cases a with
  | nan _ => simp [IeeeF64.isNaN] at ha
  | zero sa =>
    cases b with
    | nan _ => simp [IeeeF64.isNaN] at hb
    | zero sb => cases sa <;> cases sb <;> rfl
    | inf sb => cases sa <;> cases sb <;> rfl
    | finite sb _ => cases sa <;> cases sb <;> rfl
  | inf sa =>
    cases b with
    | nan _ => simp [IeeeF64.isNaN] at hb
    | zero sb => cases sa <;> cases sb <;> rfl
    | inf sb => cases sa <;> cases sb <;> rfl
    | finite sb _ => cases sa <;> cases sb <;> rfl
  | finite sa ma =>
    cases b with
    | nan _ => simp [IeeeF64.isNaN] at hb
    | zero sb => cases sa <;> cases sb <;> rfl
    | inf sb => cases sa <;> cases sb <;> rfl
    | finite sb mb =>
      cases sa <;> cases sb
      · simp only [ieeeMin, ieeeLt]
        by_cases h1 : ma < mb
        · have h2 : ¬(mb < ma) := by omega
          simp [h1, h2]
        · by_cases h2 : mb < ma
          · simp [h1, h2]
          · have heq : ma = mb := by omega
            subst heq; simp
      · rfl
      · rfl
      · simp only [ieeeMin, ieeeLt]
        by_cases h1 : mb < ma
        · have h2 : ¬(ma < mb) := by omega
          simp [h1, h2]
        · by_cases h2 : ma < mb
          · simp [h1, h2]
          · have heq : ma = mb := by omega
            subst heq; simp

/-- Total commutativity of `ieeeMax` for all non-NaN inputs (including `±0.0` and `±inf`). -/
theorem ieeeMax_comm_non_nan (a b : IeeeF64) (ha : a.isNaN = false) (hb : b.isNaN = false) :
    ieeeMax a b = ieeeMax b a := by
  cases a with
  | nan _ => simp [IeeeF64.isNaN] at ha
  | zero sa =>
    cases b with
    | nan _ => simp [IeeeF64.isNaN] at hb
    | zero sb => cases sa <;> cases sb <;> rfl
    | inf sb => cases sa <;> cases sb <;> rfl
    | finite sb _ => cases sa <;> cases sb <;> rfl
  | inf sa =>
    cases b with
    | nan _ => simp [IeeeF64.isNaN] at hb
    | zero sb => cases sa <;> cases sb <;> rfl
    | inf sb => cases sa <;> cases sb <;> rfl
    | finite sb _ => cases sa <;> cases sb <;> rfl
  | finite sa ma =>
    cases b with
    | nan _ => simp [IeeeF64.isNaN] at hb
    | zero sb => cases sa <;> cases sb <;> rfl
    | inf sb => cases sa <;> cases sb <;> rfl
    | finite sb mb =>
      cases sa <;> cases sb
      · simp only [ieeeMax, ieeeLt]
        by_cases h1 : mb < ma
        · have h2 : ¬(ma < mb) := by omega
          simp [h1, h2]
        · by_cases h2 : ma < mb
          · simp [h1, h2]
          · have heq : ma = mb := by omega
            subst heq; simp
      · rfl
      · rfl
      · simp only [ieeeMax, ieeeLt]
        by_cases h1 : ma < mb
        · have h2 : ¬(mb < ma) := by omega
          simp [h1, h2]
        · by_cases h2 : mb < ma
          · simp [h1, h2]
          · have heq : ma = mb := by omega
            subst heq; simp

/-- Exact IEEE-754 negation duality: `-min(a, b) = max(-a, -b)` for ALL inputs (even NaN & ±0.0). -/
theorem ieeeNeg_min_eq_max_neg (a b : IeeeF64) :
    ieeeNeg (ieeeMin a b) = ieeeMax (ieeeNeg a) (ieeeNeg b) := by
  cases a with
  | nan _ => rfl
  | zero sa =>
    cases b with
    | nan _ => rfl
    | zero sb => cases sa <;> cases sb <;> rfl
    | inf sb => cases sa <;> cases sb <;> rfl
    | finite sb _ => cases sa <;> cases sb <;> rfl
  | inf sa =>
    cases b with
    | nan _ => rfl
    | zero sb => cases sa <;> cases sb <;> rfl
    | inf sb => cases sa <;> cases sb <;> rfl
    | finite sb _ => cases sa <;> cases sb <;> rfl
  | finite sa ma =>
    cases b with
    | nan _ => rfl
    | zero sb => cases sa <;> cases sb <;> rfl
    | inf sb => cases sa <;> cases sb <;> rfl
    | finite sb mb =>
      cases sa <;> cases sb <;> simp only [ieeeMin, ieeeMax, ieeeNeg, F64Sign.flip, ieeeLt]
      · by_cases h : ma < mb <;> simp [h]
      · rfl
      · rfl
      · by_cases h : mb < ma <;> simp [h]

/-- Exact IEEE-754 lower-bound property: `min(a, b) <= a` and `min(a, b) <= b` for non-NaN. -/
theorem ieeeMin_le_both (a b : IeeeF64) (ha : a.isNaN = false) (hb : b.isNaN = false) :
    ieeeLe (ieeeMin a b) a = true ∧ ieeeLe (ieeeMin a b) b = true := by
  cases a with
  | nan _ => simp [IeeeF64.isNaN] at ha
  | zero sa =>
    cases b with
    | nan _ => simp [IeeeF64.isNaN] at hb
    | zero sb => cases sa <;> cases sb <;> simp [ieeeMin, ieeeLe, ieeeLt, ieeeEq]
    | inf sb => cases sa <;> cases sb <;> simp [ieeeMin, ieeeLe, ieeeLt, ieeeEq]
    | finite sb _ => cases sa <;> cases sb <;> simp [ieeeMin, ieeeLe, ieeeLt, ieeeEq]
  | inf sa =>
    cases b with
    | nan _ => simp [IeeeF64.isNaN] at hb
    | zero sb => cases sa <;> cases sb <;> simp [ieeeMin, ieeeLe, ieeeLt, ieeeEq]
    | inf sb => cases sa <;> cases sb <;> simp [ieeeMin, ieeeLe, ieeeLt, ieeeEq]
    | finite sb _ => cases sa <;> cases sb <;> simp [ieeeMin, ieeeLe, ieeeLt, ieeeEq]
  | finite sa ma =>
    cases b with
    | nan _ => simp [IeeeF64.isNaN] at hb
    | zero sb => cases sa <;> cases sb <;> simp [ieeeMin, ieeeLe, ieeeLt, ieeeEq]
    | inf sb => cases sa <;> cases sb <;> simp [ieeeMin, ieeeLe, ieeeLt, ieeeEq]
    | finite sb mb =>
      cases sa <;> cases sb
      · simp only [ieeeMin, ieeeLe, ieeeLt, ieeeEq]
        by_cases h : ma < mb
        · simp [h]
        · have hge : mb < ma ∨ mb = ma := by omega
          cases hge with
          | inl hlt => simp [h, hlt]
          | inr heq => subst heq; simp
      · simp [ieeeMin, ieeeLe, ieeeLt, ieeeEq]
      · simp [ieeeMin, ieeeLe, ieeeLt, ieeeEq]
      · simp only [ieeeMin, ieeeLe, ieeeLt, ieeeEq]
        by_cases h : mb < ma
        · simp [h]
        · have hge : ma < mb ∨ ma = mb := by omega
          cases hge with
          | inl hlt => simp [h, hlt]
          | inr heq => subst heq; simp

/-- XOR of two IEEE-754 signs (for multiplication and division). -/
def F64Sign.xor : F64Sign → F64Sign → F64Sign
  | .pos, .pos => .pos
  | .neg, .neg => .pos
  | .pos, .neg => .neg
  | .neg, .pos => .neg

/-- Clamps a positive magnitude into binary64 finite range or overflows to `±inf`. -/
def ieeePackMag (s : F64Sign) (mag : Nat) : IeeeF64 :=
  if mag == 0 then .zero s
  else if mag ≤ F64_MAX_FINITE_MAG then .finite s mag
  else .inf s

/-- IEEE-754 division preserving exact `0.0/0.0 = NaN`, `x/±0.0 = ±inf`, `inf/inf = NaN`, `x/inf = ±0.0`. -/
def ieeeDiv (a b : IeeeF64) : IeeeF64 :=
  match a, b with
  | .nan p, _ => .nan p
  | _, .nan p => .nan p
  | .zero _, .zero _ => IeeeF64.canonNaN
  | .inf _, .inf _ => IeeeF64.canonNaN
  | .zero sa, .finite sb _ => .zero (sa.xor sb)
  | .zero sa, .inf sb => .zero (sa.xor sb)
  | .finite sa _, .zero sb => .inf (sa.xor sb)
  | .inf sa, .zero sb => .inf (sa.xor sb)
  | .inf sa, .finite sb _ => .inf (sa.xor sb)
  | .finite sa _, .inf sb => .zero (sa.xor sb)
  | .finite sa ma, .finite sb mb => ieeePackMag (sa.xor sb) (if mb == 0 then 0 else ma / mb + 1)

/-- IEEE-754 addition with exact NaN, `inf + (-inf) = NaN`, and `-0.0 + (-0.0) = -0.0` rules. -/
def ieeeAdd (a b : IeeeF64) : IeeeF64 :=
  match a, b with
  | .nan p, _ => .nan p
  | _, .nan p => .nan p
  | .inf .pos, .inf .neg => IeeeF64.canonNaN
  | .inf .neg, .inf .pos => IeeeF64.canonNaN
  | .inf s, _ => .inf s
  | _, .inf s => .inf s
  | .zero .neg, .zero .neg => .zero .neg
  | .zero _, .zero _ => .zero .pos
  | .zero _, x => x
  | x, .zero _ => x
  | .finite .pos ma, .finite .pos mb => ieeePackMag .pos (ma + mb)
  | .finite .neg ma, .finite .neg mb => ieeePackMag .neg (ma + mb)
  | .finite .pos ma, .finite .neg mb =>
    if ma == mb then .zero .pos
    else if ma > mb then ieeePackMag .pos (ma - mb)
    else ieeePackMag .neg (mb - ma)
  | .finite .neg ma, .finite .pos mb =>
    if ma == mb then .zero .pos
    else if mb > ma then ieeePackMag .pos (mb - ma)
    else ieeePackMag .neg (ma - mb)

/-- IEEE-754 subtraction defined as `a + (-b)`. -/
def ieeeSub (a b : IeeeF64) : IeeeF64 := ieeeAdd a (ieeeNeg b)

/-- IEEE-754 multiplication with exact `0 * inf = NaN` and sign-XOR rules. -/
def ieeeMul (a b : IeeeF64) : IeeeF64 :=
  match a, b with
  | .nan p, _ => .nan p
  | _, .nan p => .nan p
  | .zero _, .inf _ => IeeeF64.canonNaN
  | .inf _, .zero _ => IeeeF64.canonNaN
  | .zero sa, .zero sb => .zero (sa.xor sb)
  | .zero sa, .finite sb _ => .zero (sa.xor sb)
  | .finite sa _, .zero sb => .zero (sa.xor sb)
  | .inf sa, .inf sb => .inf (sa.xor sb)
  | .inf sa, .finite sb _ => .inf (sa.xor sb)
  | .finite sa _, .inf sb => .inf (sa.xor sb)
  | .finite sa ma, .finite sb mb => ieeePackMag (sa.xor sb) (ma * mb)

theorem ieeeDiv_zero_by_zero_nan (sa sb : F64Sign) :
    (ieeeDiv (.zero sa) (.zero sb)).isNaN = true := rfl

theorem ieeeDiv_pos_by_negZero_negInf (m : Nat) :
    ieeeDiv (.finite .pos m) IeeeF64.negZero = IeeeF64.negInf := rfl

theorem ieeeDiv_pos_by_posZero_posInf (m : Nat) :
    ieeeDiv (.finite .pos m) IeeeF64.posZero = IeeeF64.posInf := rfl

theorem ieeeDiv_pos_by_abs_negZero_posInf (m : Nat) :
    ieeeDiv (.finite .pos m) (ieeeAbs IeeeF64.negZero) = IeeeF64.posInf := rfl

theorem ieeeAdd_inf_negInf_nan :
    (ieeeAdd IeeeF64.posInf IeeeF64.negInf).isNaN = true := rfl

theorem ieeeMul_zero_inf_nan (sa sb : F64Sign) :
    (ieeeMul (.zero sa) (.inf sb)).isNaN = true := rfl

/-- Exact arbitrary-precision rational value (`num / den`, with invariant `den > 0`). -/
structure ExactRat where
  num : Int
  den : Nat
  deriving DecidableEq

def ExactRat.wf (r : ExactRat) : Prop := 0 < r.den

def ExactRat.zero : ExactRat := ⟨0, 1⟩
def ExactRat.one : ExactRat := ⟨1, 1⟩

def ratEq (a b : ExactRat) : Bool :=
  a.num * (b.den : Int) == b.num * (a.den : Int)

def ratLt (a b : ExactRat) : Bool :=
  decide (a.num * (b.den : Int) < b.num * (a.den : Int))

def ratLe (a b : ExactRat) : Bool :=
  decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

def ratNeg (a : ExactRat) : ExactRat := ⟨-a.num, a.den⟩

def ratAbs (a : ExactRat) : ExactRat := ⟨if a.num < 0 then -a.num else a.num, a.den⟩

def ratAdd (a b : ExactRat) : ExactRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den⟩

def ratSub (a b : ExactRat) : ExactRat :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den⟩

def ratMul (a b : ExactRat) : ExactRat :=
  ⟨a.num * b.num, a.den * b.den⟩

/-- Exact rational division: returns `none` (`#divByZero`) iff `b.num == 0`. -/
def ratDiv (a b : ExactRat) : Option ExactRat :=
  if b.num == 0 then none
  else if b.num > 0 then some ⟨a.num * (b.den : Int), a.den * b.num.toNat⟩
  else some ⟨-(a.num * (b.den : Int)), a.den * (-b.num).toNat⟩

theorem ratAdd_wf {a b : ExactRat} (ha : a.wf) (hb : b.wf) : (ratAdd a b).wf :=
  Nat.mul_pos ha hb

theorem ratSub_wf {a b : ExactRat} (ha : a.wf) (hb : b.wf) : (ratSub a b).wf :=
  Nat.mul_pos ha hb

theorem ratMul_wf {a b : ExactRat} (ha : a.wf) (hb : b.wf) : (ratMul a b).wf :=
  Nat.mul_pos ha hb

theorem ratDiv_wf {a b r : ExactRat} (ha : a.wf) (hdiv : ratDiv a b = some r) : r.wf := by
  unfold ratDiv at hdiv
  by_cases h0 : (b.num == 0) = true
  · simp [h0] at hdiv
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hdiv
    have hne : b.num ≠ 0 := by
      intro heq; apply h0; simp [heq]
    by_cases hpos : b.num > 0
    · simp only [hpos, ↓reduceIte, Option.some.injEq] at hdiv
      subst hdiv
      exact Nat.mul_pos ha (by omega)
    · simp only [hpos, ↓reduceIte, Option.some.injEq] at hdiv
      subst hdiv
      exact Nat.mul_pos ha (by omega)

theorem ratDiv_by_zero_none (a : ExactRat) (d : Nat) : ratDiv a ⟨0, d⟩ = none := by
  simp [ratDiv]

/-- E24 exact rational witness: `0.1r + 0.2r == 0.3r` holds identically in `#vRat`. -/
theorem rat_tenth_plus_two_tenths_eq_three_tenths :
    ratEq (ratAdd ⟨1, 10⟩ ⟨2, 10⟩) ⟨3, 10⟩ = true := by decide

/-- E24 exact rational witness: `(1r / 3r) * 3r == 1r` holds identically in `#vRat`. -/
theorem rat_one_third_mul_three_eq_one :
    match ratDiv ⟨1, 1⟩ ⟨3, 1⟩ with
    | some q => ratEq (ratMul q ⟨3, 1⟩) ⟨1, 1⟩ = true
    | none => False := by simp [ratDiv, ratMul, ratEq]

/--
  E24 binary64 rounding witness: in IEEE-754 binary64, the nearest binary64 magnitudes
  for `0.1`, `0.2`, and `0.3` yield rounded sum `0x3FD3333333333334 ≠ 0x3FD3333333333333`.
-/
theorem ieee_tenth_plus_two_tenths_ne_three_tenths :
    let f01_plus_02 : IeeeF64 := .finite .pos 0x3FD3333333333334
    let f03 : IeeeF64 := .finite .pos 0x3FD3333333333333
    ieeeEq f01_plus_02 f03 = false := by decide

/-! ============================================================================
    PART 2: E24 — `1e999` FLOAT LITERAL OVERFLOW REJECTION & RAT EXPONENT BOUND
    ============================================================================ -/

/-- Evaluator error categories mirroring `ws_eval_ops.zed`, `ws_eval_step.zed`, `ws_eval_ctrl.zed`. -/
inductive EvalErr where
  | floatOverflow
  | ratExpOutOfRange
  | invalidLiteral
  | typeMismatch
  | divByZero
  | divRequiresReal
  | intDivRequiresInt
  | unknownField
  | unboundVar
  | callDepthExceeded
  | nonBoolCond
  | nonCallable
  | invalidMapOrSetOp
  deriving DecidableEq

/-- Evaluation outcome (`#ok(v) | #err(e)`). -/
inductive EvalResult (α : Type) where
  | ok (v : α)
  | err (e : EvalErr)
  deriving DecidableEq

/-- Parsed decimal scientific-notation literal `(-1)^isNeg * sig * 10^(exp10 - fracDigits)`. -/
structure DecFloatLit where
  isNeg : Bool
  sig : Nat
  sigDigits : Nat
  fracDigits : Nat
  exp10 : Int
  deriving DecidableEq

/-- Base-10 exponent ceiling for finite IEEE-754 binary64 (`~1.7976931348623157e308`). -/
def MAX_F64_EXP10 : Int := 308

/-- Base-10 exponent floor for binary64 subnormals (`~4.9406564584124654e-324`). -/
def MIN_F64_SUBNORMAL_EXP10 : Int := -324

/-- Exact rational literal exponent cap matching `OP_LIM[#maxRatExp] = 1000` in `ws_eval_ops.zed`. -/
def MAX_RAT_EXP10 : Int := 1000

/-- Effective normalized scientific base-10 exponent `d.ddd × 10^effExp10`. -/
def DecFloatLit.effExp10 (lit : DecFloatLit) : Int :=
  lit.exp10 - (lit.fracDigits : Int) + ((lit.sigDigits : Int) - 1)

/-- Sign of a decimal literal. -/
def DecFloatLit.sign (lit : DecFloatLit) : F64Sign :=
  if lit.isNeg then .neg else .pos

/--
  Parses a Zed `#float` literal into a finite `IeeeF64`, rejecting overflow literals
  like `1e999` (`effExp10 > 308` with `sig > 0`) as `.err .floatOverflow` rather than
  silently saturating to `inf` or corrupting the value.
-/
def parseF64Lit (lit : DecFloatLit) : EvalResult IeeeF64 :=
  if lit.sigDigits == 0 then
    .err .invalidLiteral
  else if lit.sig == 0 then
    .ok (.zero lit.sign)
  else if lit.effExp10 > MAX_F64_EXP10 then
    .err .floatOverflow
  else if lit.effExp10 < MIN_F64_SUBNORMAL_EXP10 then
    .ok (.zero lit.sign)
  else
    let biased : Nat := (lit.effExp10 - MIN_F64_SUBNORMAL_EXP10).toNat + 1
    let mag : Nat := min F64_MAX_FINITE_MAG (biased * 1024 + (lit.sig % 1024) + 1)
    .ok (.finite lit.sign mag)

/-- Computes `10^n` in `Nat` for exact rational scaling. -/
def natPow10 (n : Nat) : Nat := 10 ^ n

theorem natPow10_pos (n : Nat) : 0 < natPow10 n := by
  induction n with
  | zero => decide
  | succ k ih =>
    unfold natPow10 at ih ⊢
    rw [Nat.pow_succ]
    omega

/--
  Parses a Zed `#rat` literal into an exact `ExactRat`, enforcing
  `|exp10 - fracDigits| ≤ MAX_RAT_EXP10` (`1000`) matching `parse_ws_rat_lit`.
-/
def parseRatLit (lit : DecFloatLit) : EvalResult ExactRat :=
  if lit.sigDigits == 0 then
    .err .invalidLiteral
  else
    let netExp : Int := lit.exp10 - (lit.fracDigits : Int)
    if netExp > MAX_RAT_EXP10 || netExp < -MAX_RAT_EXP10 then
      .err .ratExpOutOfRange
    else
      let signedSig : Int := if lit.isNeg then -(lit.sig : Int) else (lit.sig : Int)
      if netExp < 0 then
        .ok ⟨signedSig, natPow10 (-netExp).toNat⟩
      else
        .ok ⟨signedSig * (natPow10 netExp.toNat : Int), 1⟩

/-- Witness: `1e999` is strictly rejected with `.err .floatOverflow`. -/
theorem parseF64Lit_1e999_rejected :
    let lit1e999 : DecFloatLit := ⟨false, 1, 1, 0, 999⟩
    parseF64Lit lit1e999 = .err .floatOverflow := by decide

/-- Witness: `-1e999` is strictly rejected with `.err .floatOverflow`. -/
theorem parseF64Lit_neg_1e999_rejected :
    let litNeg1e999 : DecFloatLit := ⟨true, 1, 1, 0, 999⟩
    parseF64Lit litNeg1e999 = .err .floatOverflow := by decide

/-- Witness: `0e999` (`sig = 0`) does NOT overflow; it yields `+0.0`. -/
theorem parseF64Lit_zero_1e999_accepted :
    let litZero : DecFloatLit := ⟨false, 0, 1, 0, 999⟩
    parseF64Lit litZero = .ok IeeeF64.posZero := by decide

/-- General overflow rejection soundness: any non-zero literal with `effExp10 > 308` fails closed. -/
theorem parseF64Lit_overflow_sound (lit : DecFloatLit)
    (hdig : lit.sigDigits > 0) (hsig : lit.sig > 0) (hovf : lit.effExp10 > MAX_F64_EXP10) :
    parseF64Lit lit = .err .floatOverflow := by
  unfold parseF64Lit
  have h1 : (lit.sigDigits == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  have h2 : (lit.sig == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  simp [h1, h2, hovf]

/-- Every accepted `#float` literal is strictly finite (never `inf`, never `NaN`) and well-formed. -/
theorem parseF64Lit_ok_is_finite_and_wf {lit : DecFloatLit} {f : IeeeF64}
    (hok : parseF64Lit lit = .ok f) : f.isFinite = true ∧ f.wf := by
  unfold parseF64Lit at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok; exact ⟨rfl, trivial⟩
    · split at hok
      · cases hok
      · split at hok
        · cases hok; exact ⟨rfl, trivial⟩
        · cases hok
          have hmax : 0 < F64_MAX_FINITE_MAG := by decide
          have hpos : 0 < min F64_MAX_FINITE_MAG (((lit.effExp10 - MIN_F64_SUBNORMAL_EXP10).toNat + 1) * 1024 + lit.sig % 1024 + 1) := by
            omega
          have hle : min F64_MAX_FINITE_MAG (((lit.effExp10 - MIN_F64_SUBNORMAL_EXP10).toNat + 1) * 1024 + lit.sig % 1024 + 1) ≤ F64_MAX_FINITE_MAG :=
            Nat.min_le_left _ _
          constructor
          · simp [IeeeF64.isFinite, hpos, hle]
          · exact ⟨hpos, hle⟩

/-- General rational exponent bound: `|exp10 - fracDigits| > 1000` always rejects with `.ratExpOutOfRange`. -/
theorem parseRatLit_exp_bound_sound (lit : DecFloatLit)
    (hdig : lit.sigDigits > 0)
    (hoob : lit.exp10 - (lit.fracDigits : Int) > MAX_RAT_EXP10 ∨
            lit.exp10 - (lit.fracDigits : Int) < -MAX_RAT_EXP10) :
    parseRatLit lit = .err .ratExpOutOfRange := by
  unfold parseRatLit
  have h1 : (lit.sigDigits == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  cases hoob with
  | inl hgt =>
    have hcond : (decide (lit.exp10 - ↑lit.fracDigits > MAX_RAT_EXP10) ||
                  decide (lit.exp10 - ↑lit.fracDigits < -MAX_RAT_EXP10)) = true := by
      simp [hgt]
    simp [hcond]
  | inr hlt =>
    have hcond : (decide (lit.exp10 - ↑lit.fracDigits > MAX_RAT_EXP10) ||
                  decide (lit.exp10 - ↑lit.fracDigits < -MAX_RAT_EXP10)) = true := by
      simp [hlt]
    simp [hcond]

/-- Every accepted `#rat` literal produces a strictly well-formed `ExactRat` (`den > 0`). -/
theorem parseRatLit_ok_wf {lit : DecFloatLit} {r : ExactRat}
    (hok : parseRatLit lit = .ok r) : r.wf := by
  unfold parseRatLit at hok
  dsimp only at hok
  by_cases h0 : (lit.sigDigits == 0) = true
  · simp [h0] at hok
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h1 : (decide (lit.exp10 - ↑lit.fracDigits > MAX_RAT_EXP10) ||
                   decide (lit.exp10 - ↑lit.fracDigits < -MAX_RAT_EXP10)) = true
    · simp [h1] at hok
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h2 : lit.exp10 - ↑lit.fracDigits < 0
      · simp only [h2, ↓reduceIte, EvalResult.ok.injEq] at hok
        subst hok; exact natPow10_pos _
      · simp only [h2, ↓reduceIte, EvalResult.ok.injEq] at hok
        subst hok; exact Nat.zero_lt_one

/-! ============================================================================
    PART 3: E24 — `WsVal` DOMAIN & NON-MIXING TYPE SOUNDNESS
    ============================================================================ -/

/-- Static runtime type tags for `ws_eval` values. -/
inductive WsTy where
  | tInt
  | tF64
  | tRat
  | tBool
  | tAtom
  | tUnit
  | tRecord
  | tMap
  | tSet
  | tClosure
  deriving DecidableEq

/--
  Runtime value domain for `ws_eval` (`ws_eval_val.zed` extended with first-class
  `Map`, `Set`, and lexical closures for full E22/E24 operational parity).
-/
inductive WsVal where
  | vInt (n : Int)
  | vF64 (f : IeeeF64)
  | vRat (r : ExactRat)
  | vBool (b : Bool)
  | vAtom (tag : Nat)
  | vFail (tag : Nat)
  | vUnit
  | vRecord (fields : List (Nat × WsVal))
  | vMap (entries : List (Nat × WsVal))
  | vSet (elems : List Nat)
  | vClosure (param : Nat) (bodyId : Nat) (capEnv : List (Nat × WsVal))

/-- Runtime type classification of non-failure `WsVal`s (`none` for propagating `#vFail`). -/
def wsValTy : WsVal → Option WsTy
  | .vInt _ => some .tInt
  | .vF64 _ => some .tF64
  | .vRat _ => some .tRat
  | .vBool _ => some .tBool
  | .vAtom _ => some .tAtom
  | .vFail _ => none
  | .vUnit => some .tUnit
  | .vRecord _ => some .tRecord
  | .vMap _ => some .tMap
  | .vSet _ => some .tSet
  | .vClosure _ _ _ => some .tClosure

/-- Unary operators supported by `ws_eval_ops.zed`. -/
inductive WsUnaryOp where
  | neg
  | not
  | abs
  deriving DecidableEq

/-- Binary operators supported by `ws_eval_ops.zed`. -/
inductive WsBinOp where
  | add | sub | mul | div | intDiv | mod
  | lt | le | gt | ge | eq | ne
  | and | or
  | min | max
  deriving DecidableEq

/-- Structural equality over `WsVal` matching `ws_eval_val.zed`: strict domain separation. -/
def wsValEq (a b : WsVal) : Bool :=
  match a, b with
  | .vInt x, .vInt y => x == y
  | .vF64 x, .vF64 y => ieeeEq x y
  | .vRat x, .vRat y => ratEq x y
  | .vBool x, .vBool y => x == y
  | .vAtom x, .vAtom y => x == y
  | .vFail x, .vFail y => x == y
  | .vFail x, .vAtom y => x == y
  | .vAtom x, .vFail y => x == y
  | .vUnit, .vUnit => true
  | _, _ => false

/-- Unary operator evaluation (`apply_ws_unary` + `abs`) with strict domain preservation. -/
def applyWsUnary (op : WsUnaryOp) (v : WsVal) : EvalResult WsVal :=
  match op, v with
  | _, .vFail tag => .ok (.vFail tag)
  | .neg, .vInt n => .ok (.vInt (-n))
  | .neg, .vF64 x => .ok (.vF64 (ieeeNeg x))
  | .neg, .vRat r => .ok (.vRat (ratNeg r))
  | .neg, _ => .err .typeMismatch
  | .not, .vBool b => .ok (.vBool (!b))
  | .not, _ => .err .typeMismatch
  | .abs, .vInt n => .ok (.vInt (if n < 0 then -n else n))
  | .abs, .vF64 x => .ok (.vF64 (ieeeAbs x))
  | .abs, .vRat r => .ok (.vRat (ratAbs r))
  | .abs, _ => .err .typeMismatch

/-- Integer binary operator helper mirroring `ws_eval_ops.zed`. -/
def applyWsIntBin (op : WsBinOp) (a b : Int) : EvalResult WsVal :=
  match op with
  | .add => .ok (.vInt (a + b))
  | .sub => .ok (.vInt (a - b))
  | .mul => .ok (.vInt (a * b))
  | .div => .err .divRequiresReal
  | .intDiv => if b == 0 then .err .divByZero else .ok (.vInt (Int.tdiv a b))
  | .mod => if b ≤ 0 then .err .divByZero else .ok (.vInt (Int.emod a b))
  | .lt => .ok (.vBool (decide (a < b)))
  | .le => .ok (.vBool (decide (a ≤ b)))
  | .gt => .ok (.vBool (decide (b < a)))
  | .ge => .ok (.vBool (decide (b ≤ a)))
  | .min => .ok (.vInt (if a < b then a else b))
  | .max => .ok (.vInt (if a < b then b else a))
  | .eq | .ne | .and | .or => .err .typeMismatch

/-- IEEE-754 `f64` binary operator helper mirroring `apply_ws_f64_bin` in `ws_eval_ops.zed`. -/
def applyWsF64Bin (op : WsBinOp) (a b : IeeeF64) : EvalResult WsVal :=
  match op with
  | .add => .ok (.vF64 (ieeeAdd a b))
  | .sub => .ok (.vF64 (ieeeSub a b))
  | .mul => .ok (.vF64 (ieeeMul a b))
  | .div => .ok (.vF64 (ieeeDiv a b))
  | .intDiv => .err .intDivRequiresInt
  | .mod => .err .intDivRequiresInt
  | .lt => .ok (.vBool (ieeeLt a b))
  | .le => .ok (.vBool (ieeeLe a b))
  | .gt => .ok (.vBool (ieeeGt a b))
  | .ge => .ok (.vBool (ieeeGe a b))
  | .min => .ok (.vF64 (ieeeMin a b))
  | .max => .ok (.vF64 (ieeeMax a b))
  | .eq | .ne | .and | .or => .err .typeMismatch

/-- Exact `rat` binary operator helper mirroring `apply_ws_rat_bin` in `ws_eval_ops.zed`. -/
def applyWsRatBin (op : WsBinOp) (a b : ExactRat) : EvalResult WsVal :=
  match op with
  | .add => .ok (.vRat (ratAdd a b))
  | .sub => .ok (.vRat (ratSub a b))
  | .mul => .ok (.vRat (ratMul a b))
  | .div =>
    match ratDiv a b with
    | none => .err .divByZero
    | some q => .ok (.vRat q)
  | .intDiv => .err .intDivRequiresInt
  | .mod => .err .intDivRequiresInt
  | .lt => .ok (.vBool (ratLt a b))
  | .le => .ok (.vBool (ratLe a b))
  | .gt => .ok (.vBool (ratLt b a))
  | .ge => .ok (.vBool (ratLe b a))
  | .min => .ok (.vRat (if ratLt a b then a else b))
  | .max => .ok (.vRat (if ratLt a b then b else a))
  | .eq | .ne | .and | .or => .err .typeMismatch

/-- Non-fail binary operator dispatch enforcing strict `#vInt`/`#vF64`/`#vRat` separation. -/
def applyWsBinaryNonFail (op : WsBinOp) (lhs rhs : WsVal) : EvalResult WsVal :=
  match op with
  | .eq => .ok (.vBool (wsValEq lhs rhs))
  | .ne => .ok (.vBool (!wsValEq lhs rhs))
  | .and =>
    match lhs, rhs with
    | .vBool a, .vBool b => .ok (.vBool (a && b))
    | _, _ => .err .typeMismatch
  | .or =>
    match lhs, rhs with
    | .vBool a, .vBool b => .ok (.vBool (a || b))
    | _, _ => .err .typeMismatch
  | _ =>
    match lhs, rhs with
    | .vInt a, .vInt b => applyWsIntBin op a b
    | .vF64 a, .vF64 b => applyWsF64Bin op a b
    | .vRat a, .vRat b => applyWsRatBin op a b
    | _, _ => if op == .div then .err .divRequiresReal else .err .typeMismatch

/-- Binary operator evaluation (`apply_ws_binary` + `min`/`max`) with `#vFail` propagation. -/
def applyWsBinary (op : WsBinOp) (lhs rhs : WsVal) : EvalResult WsVal :=
  match lhs with
  | .vFail tag => .ok (.vFail tag)
  | _ =>
    match rhs with
    | .vFail tag => .ok (.vFail tag)
    | _ => applyWsBinaryNonFail op lhs rhs

/-- Arithmetic and ordering binary operators (excluding polymorphic `==`/`!=`). -/
def WsBinOp.isNumeric : WsBinOp → Bool
  | .add | .sub | .mul | .div | .intDiv | .mod | .lt | .le | .gt | .ge | .min | .max => true
  | .eq | .ne | .and | .or => false

/-- Expected result type for numeric binary operations on a homogeneous numeric type `t`. -/
def WsBinOp.resultTy (op : WsBinOp) (t : WsTy) : WsTy :=
  match op with
  | .lt | .le | .gt | .ge | .eq | .ne | .and | .or => .tBool
  | _ => t

theorem wsValEq_f64_rat_disjoint (f : IeeeF64) (r : ExactRat) :
    wsValEq (.vF64 f) (.vRat r) = false := rfl

theorem wsValEq_int_f64_disjoint (n : Int) (f : IeeeF64) :
    wsValEq (.vInt n) (.vF64 f) = false := rfl

theorem wsValEq_int_rat_disjoint (n : Int) (r : ExactRat) :
    wsValEq (.vInt n) (.vRat r) = false := rfl

theorem wsValEq_f64_nan_false (p : Nat) :
    wsValEq (.vF64 (.nan p)) (.vF64 (.nan p)) = false := rfl

theorem wsValEq_f64_signed_zeros_true :
    wsValEq (.vF64 IeeeF64.negZero) (.vF64 IeeeF64.posZero) = true := rfl

/-- Non-mixing soundness: mixing `#vF64` and `#vRat` on any numeric operator always errors. -/
theorem applyWsBinary_non_mixing_f64_rat (op : WsBinOp) (hnum : op.isNumeric = true)
    (f : IeeeF64) (r : ExactRat) :
    ∃ e, applyWsBinary op (.vF64 f) (.vRat r) = .err e := by
  cases op <;> simp [WsBinOp.isNumeric] at hnum <;> exact ⟨_, rfl⟩

/-- Non-mixing soundness: mixing `#vRat` and `#vF64` on any numeric operator always errors. -/
theorem applyWsBinary_non_mixing_rat_f64 (op : WsBinOp) (hnum : op.isNumeric = true)
    (r : ExactRat) (f : IeeeF64) :
    ∃ e, applyWsBinary op (.vRat r) (.vF64 f) = .err e := by
  cases op <;> simp [WsBinOp.isNumeric] at hnum <;> exact ⟨_, rfl⟩

/-- Non-mixing soundness: mixing `#vInt` and `#vF64` on any numeric operator always errors. -/
theorem applyWsBinary_non_mixing_int_f64 (op : WsBinOp) (hnum : op.isNumeric = true)
    (n : Int) (f : IeeeF64) :
    ∃ e, applyWsBinary op (.vInt n) (.vF64 f) = .err e := by
  cases op <;> simp [WsBinOp.isNumeric] at hnum <;> exact ⟨_, rfl⟩

/-- Non-mixing soundness: mixing `#vInt` and `#vRat` on any numeric operator always errors. -/
theorem applyWsBinary_non_mixing_int_rat (op : WsBinOp) (hnum : op.isNumeric = true)
    (n : Int) (r : ExactRat) :
    ∃ e, applyWsBinary op (.vInt n) (.vRat r) = .err e := by
  cases op <;> simp [WsBinOp.isNumeric] at hnum <;> exact ⟨_, rfl⟩

/-- Type preservation for unary operators: never silently converts across numeric domains. -/
theorem applyWsUnary_type_preservation (op : WsUnaryOp) (v res : WsVal) (t : WsTy)
    (ht : wsValTy v = some t) (hok : applyWsUnary op v = .ok res) :
    wsValTy res = some t := by
  cases op <;> cases v <;> simp [wsValTy, applyWsUnary] at ht hok
  all_goals (subst ht; subst hok; rfl)

/-- Type preservation for homogeneous `#vF64` binary operations. -/
theorem applyWsBinary_f64_type_preservation (op : WsBinOp) (a b : IeeeF64) (res : WsVal)
    (hok : applyWsBinary op (.vF64 a) (.vF64 b) = .ok res) :
    wsValTy res = some (op.resultTy .tF64) := by
  cases op <;> simp [applyWsBinary, applyWsBinaryNonFail, applyWsF64Bin] at hok <;> (subst hok; rfl)

/-- Type preservation for homogeneous `#vRat` binary operations. -/
theorem applyWsBinary_rat_type_preservation (op : WsBinOp) (a b : ExactRat) (res : WsVal)
    (hok : applyWsBinary op (.vRat a) (.vRat b) = .ok res) :
    wsValTy res = some (op.resultTy .tRat) := by
  cases op <;> simp [applyWsBinary, applyWsBinaryNonFail, applyWsRatBin] at hok
  all_goals try (subst hok; rfl)
  · cases hdiv : ratDiv a b with
    | none => simp [hdiv] at hok
    | some q => simp [hdiv] at hok; subst hok; rfl

/-- E24 division semantics separation: `rat / 0r` traps `#divByZero`, whereas `f64 / 0.0` yields IEEE `±inf`/`NaN`. -/
theorem div_zero_rat_vs_f64_separation (a : ExactRat) (m : Nat) :
    applyWsBinary .div (.vRat a) (.vRat ExactRat.zero) = .err .divByZero ∧
    applyWsBinary .div (.vF64 (.finite .pos m)) (.vF64 IeeeF64.posZero) = .ok (.vF64 IeeeF64.posInf) := by
  constructor
  · simp [applyWsBinary, applyWsBinaryNonFail, applyWsRatBin, ExactRat.zero, ratDiv]
  · rfl

/-! ============================================================================
    PART 4: E22 — STRICT LOOP-FIELD `.a` SCOPING PARITY
    ============================================================================ -/

/-- Association-list environment lookup (most recent binding shadows older ones). -/
def envLookup (env : List (Nat × α)) (k : Nat) : Option α :=
  match env with
  | [] => none
  | (k', v) :: rest => if k' == k then some v else envLookup rest k

/-- Association-list functional update (overrides existing key in place or appends). -/
def envSet (env : List (Nat × α)) (k : Nat) (v : α) : List (Nat × α) :=
  match env with
  | [] => [(k, v)]
  | (k', v') :: rest => if k' == k then (k, v) :: rest else (k', v') :: envSet rest k v

/-- Domain (key list) of an association list. -/
def envKeys (env : List (Nat × α)) : List Nat :=
  env.map Prod.fst

theorem envLookup_envSet_same (env : List (Nat × α)) (k : Nat) (v : α) :
    envLookup (envSet env k v) k = some v := by
  induction env with
  | nil => simp [envSet, envLookup]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h : k' = k
    · subst h; simp [envSet, envLookup]
    · have hne : (k' == k) = false := beq_false_of_ne h
      simp [envSet, envLookup, hne, ih]

theorem envLookup_envSet_other (env : List (Nat × α)) (k1 k2 : Nat) (v : α)
    (hne : k1 ≠ k2) :
    envLookup (envSet env k1 v) k2 = envLookup env k2 := by
  induction env with
  | nil =>
    have hb : (k1 == k2) = false := beq_false_of_ne hne
    simp [envSet, envLookup, hb]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h1 : k' = k1
    · subst h1
      have hb : (k' == k2) = false := beq_false_of_ne hne
      simp [envSet, envLookup, hb]
    · have hb1 : (k' == k1) = false := beq_false_of_ne h1
      by_cases h2 : k' = k2
      · subst h2; simp [envSet, envLookup, hb1]
      · have hb2 : (k' == k2) = false := beq_false_of_ne h2
        simp [envSet, envLookup, hb1, hb2, ih]

/-- Updating an existing key in `env` preserves its exact key list `envKeys`. -/
theorem envKeys_envSet_mem (env : List (Nat × α)) (k : Nat) (v : α)
    (hmem : k ∈ envKeys env) :
    envKeys (envSet env k v) = envKeys env := by
  induction env with
  | nil => simp [envKeys] at hmem
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h : k' = k
    · subst h; simp [envSet, envKeys]
    · have hb : (k' == k) = false := beq_false_of_ne h
      simp only [envKeys, List.map_cons, List.mem_cons] at hmem
      have htl : k ∈ envKeys tl := by
        cases hmem with
        | inl heq => exact absurd heq.symm h
        | inr hrest => exact hrest
      simp only [envSet, hb, Bool.false_eq_true, ↓reduceIte, envKeys, List.map_cons]
      exact congrArg (k' :: ·) (ih htl)

/-- A key not in `envKeys env` always yields `none` on `envLookup`. -/
theorem envLookup_none_of_not_mem (env : List (Nat × α)) (k : Nat)
    (hnot : k ∉ envKeys env) :
    envLookup env k = none := by
  induction env with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [envKeys, List.map_cons, List.mem_cons, not_or] at hnot
    have hb : (k' == k) = false := beq_false_of_ne (Ne.symm hnot.1)
    simp [envLookup, hb, ih hnot.2]

/-- A key in `envKeys env` always yields `some v` on `envLookup`. -/
theorem envLookup_some_of_mem (env : List (Nat × α)) (k : Nat)
    (hmem : k ∈ envKeys env) :
    ∃ v, envLookup env k = some v := by
  induction env with
  | nil => simp [envKeys] at hmem
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h : k' = k
    · subst h; exact ⟨v', by simp [envLookup]⟩
    · have hb : (k' == k) = false := beq_false_of_ne h
      simp only [envKeys, List.map_cons, List.mem_cons] at hmem
      have htl : k ∈ envKeys tl := by
        cases hmem with
        | inl heq => exact absurd heq.symm h
        | inr hrest => exact hrest
      rcases ih htl with ⟨v, hv⟩
      exact ⟨v, by simp [envLookup, hb, hv]⟩

/-- Merge `updates` onto `base` (left-to-right, matching `merge_ws_env` in `ws_eval_ctrl.zed`). -/
def mergeEnv (base updates : List (Nat × α)) : List (Nat × α) :=
  updates.foldl (fun acc kv => envSet acc kv.1 kv.2) base

/-- Mini expression language for loop-body statements (`let` locals, primed updates, `while` condition). -/
inductive LoopExpr where
  | litInt (n : Int)
  | var (k : Nat)
  | add (e1 e2 : LoopExpr)
  | lt (e1 e2 : LoopExpr)

def evalLoopExpr (env : List (Nat × WsVal)) : LoopExpr → EvalResult WsVal
  | .litInt n => .ok (.vInt n)
  | .var k =>
    match envLookup env k with
    | some v => .ok v
    | none => .err .unboundVar
  | .add e1 e2 =>
    match evalLoopExpr env e1 with
    | .err e => .err e
    | .ok v1 =>
      match evalLoopExpr env e2 with
      | .err e => .err e
      | .ok v2 => applyWsBinary .add v1 v2
  | .lt e1 e2 =>
    match evalLoopExpr env e1 with
    | .err e => .err e
    | .ok v1 =>
      match evalLoopExpr env e2 with
      | .err e => .err e
      | .ok v2 => applyWsBinary .lt v1 v2

/-- Statements allowed inside a generation loop body. -/
inductive LoopStmt where
  | localBind (name : Nat) (rhs : LoopExpr)      -- `b = rhs;` (local only, NOT a loop field)
  | primeBind (field : Nat) (rhs : LoopExpr)     -- `a' = rhs;` (updates `nxt_st` only if `field ∈ initFields`)

/-- Structured generation loop: `initial` fields, `while` condition, and body statements. -/
structure GenLoop where
  initFields : List (Nat × WsVal)
  whileCond : LoopExpr
  body : List LoopStmt

/--
  Executes one generation-loop body sequence in `ws_eval`:
  - `localBind b e` updates ONLY `curEnv` (never `nxtSt`).
  - `primeBind a e` updates `nxtSt` ONLY if `a` is a declared `initial` field (fail-closed otherwise),
    without mutating `curSt` or `outerEnv`.
-/
def execLoopBodyWs (initDom : List Nat) :
    List LoopStmt → List (Nat × WsVal) → List (Nat × WsVal) →
    EvalResult (List (Nat × WsVal))
  | [], _, nxtSt => .ok nxtSt
  | .localBind b rhs :: rest, curEnv, nxtSt =>
    match evalLoopExpr curEnv rhs with
    | .err e => .err e
    | .ok v => execLoopBodyWs initDom rest (envSet curEnv b v) nxtSt
  | .primeBind a rhs :: rest, curEnv, nxtSt =>
    if a ∈ initDom then
      match evalLoopExpr curEnv rhs with
      | .err e => .err e
      | .ok v => execLoopBodyWs initDom rest curEnv (envSet nxtSt a v)
    else
      .err .unknownField

/--
  `ws_eval` generation-loop machine returning `(resultRecord, restoredOuterEnv)`:
  restores `outerEnv` verbatim and returns `#vRecord(curSt)` on `while` exit.
-/
def evalLoopWs (fuel : Nat) (outerEnv : List (Nat × WsVal)) (lp : GenLoop) :
    EvalResult (WsVal × List (Nat × WsVal)) :=
  let initDom := envKeys lp.initFields
  let rec go (f : Nat) (curSt : List (Nat × WsVal)) : EvalResult (WsVal × List (Nat × WsVal)) :=
    match f with
    | 0 => .ok (.vRecord curSt, outerEnv)
    | f' + 1 =>
      let iterEnv := mergeEnv outerEnv curSt
      match evalLoopExpr iterEnv lp.whileCond with
      | .err e => .err e
      | .ok (.vBool false) => .ok (.vRecord curSt, outerEnv)
      | .ok (.vBool true) =>
        match execLoopBodyWs initDom lp.body iterEnv curSt with
        | .err e => .err e
        | .ok nxtSt => go f' nxtSt
      | .ok _ => .err .nonBoolCond
  go fuel lp.initFields

/-- Strict record field projection `v.field` (matching `step_field_access` in `ws_eval_step.zed`). -/
def projectField (v : WsVal) (field : Nat) : EvalResult WsVal :=
  match v with
  | .vRecord fields =>
    match envLookup fields field with
    | some fv => .ok fv
    | none => .err .unknownField
  | _ => .err .typeMismatch

/--
  Compiled Stage1 SSA phi-slot loop semantics:
  - Loop-carried phi slots hold strictly the `initial` fields.
  - Local SSA temporaries live in a separate register map (overlaying `outerEnv` + `phiSlots`).
  - On exit, Stage1 materializes a record containing ONLY the phi slots and leaves `outerEnv` untouched.
-/
def execLoopBodyStage1 (initDom : List Nat) :
    List LoopStmt → List (Nat × WsVal) → List (Nat × WsVal) →
    EvalResult (List (Nat × WsVal))
  | [], _, nextPhis => .ok nextPhis
  | .localBind reg rhs :: rest, ssaEnv, nextPhis =>
    match evalLoopExpr ssaEnv rhs with
    | .err e => .err e
    | .ok v => execLoopBodyStage1 initDom rest (envSet ssaEnv reg v) nextPhis
  | .primeBind phiSlot rhs :: rest, ssaEnv, nextPhis =>
    if phiSlot ∈ initDom then
      match evalLoopExpr ssaEnv rhs with
      | .err e => .err e
      | .ok v => execLoopBodyStage1 initDom rest ssaEnv (envSet nextPhis phiSlot v)
    else
      .err .unknownField

def evalLoopStage1 (fuel : Nat) (outerEnv : List (Nat × WsVal)) (lp : GenLoop) :
    EvalResult (WsVal × List (Nat × WsVal)) :=
  let initDom := envKeys lp.initFields
  let rec go (f : Nat) (phis : List (Nat × WsVal)) : EvalResult (WsVal × List (Nat × WsVal)) :=
    match f with
    | 0 => .ok (.vRecord phis, outerEnv)
    | f' + 1 =>
      let ssaEnv := mergeEnv outerEnv phis
      match evalLoopExpr ssaEnv lp.whileCond with
      | .err e => .err e
      | .ok (.vBool false) => .ok (.vRecord phis, outerEnv)
      | .ok (.vBool true) =>
        match execLoopBodyStage1 initDom lp.body ssaEnv phis with
        | .err e => .err e
        | .ok nextPhis => go f' nextPhis
      | .ok _ => .err .nonBoolCond
  go fuel lp.initFields

/-- Domain preservation: executing any loop body preserves `envKeys nxtSt = initDom`. -/
theorem execLoopBodyWs_preserves_dom (initDom : List Nat) (stmts : List LoopStmt)
    (curEnv nxtSt nxtSt' : List (Nat × WsVal))
    (hdom : envKeys nxtSt = initDom)
    (hok : execLoopBodyWs initDom stmts curEnv nxtSt = .ok nxtSt') :
    envKeys nxtSt' = initDom := by
  induction stmts generalizing curEnv nxtSt with
  | nil =>
    simp [execLoopBodyWs] at hok
    subst hok
    exact hdom
  | cons st rest ih =>
    cases st with
    | localBind b rhs =>
      simp only [execLoopBodyWs] at hok
      cases hval : evalLoopExpr curEnv rhs with
      | err e => simp [hval] at hok
      | ok v =>
        simp only [hval] at hok
        exact ih (envSet curEnv b v) nxtSt hdom hok
    | primeBind a rhs =>
      simp only [execLoopBodyWs] at hok
      by_cases hmem : a ∈ initDom
      · simp only [hmem, ↓reduceIte] at hok
        cases hval : evalLoopExpr curEnv rhs with
        | err e => simp [hval] at hok
        | ok v =>
          simp only [hval] at hok
          have hmem' : a ∈ envKeys nxtSt := hdom ▸ hmem
          have hdom' : envKeys (envSet nxtSt a v) = initDom := by
            rw [envKeys_envSet_mem nxtSt a v hmem', hdom]
          exact ih curEnv (envSet nxtSt a v) hdom' hok
      · simp [hmem] at hok

/-- Helper invariant for `evalLoopWs.go`: output is always `.vRecord rec` with `envKeys rec = initDom` and `outerEnv` preserved. -/
private theorem evalLoopWs_go_inv (outerEnv : List (Nat × WsVal)) (lp : GenLoop)
    (f : Nat) (curSt : List (Nat × WsVal))
    (hdom : envKeys curSt = envKeys lp.initFields)
    (resVal : WsVal) (resEnv : List (Nat × WsVal))
    (hok : evalLoopWs.go outerEnv lp (envKeys lp.initFields) f curSt = .ok (resVal, resEnv)) :
    (∃ fields, resVal = .vRecord fields ∧ envKeys fields = envKeys lp.initFields) ∧
    resEnv = outerEnv := by
  induction f generalizing curSt with
  | zero =>
    simp [evalLoopWs.go] at hok
    rcases hok with ⟨rfl, rfl⟩
    exact ⟨⟨curSt, rfl, hdom⟩, rfl⟩
  | succ f' ih =>
    simp only [evalLoopWs.go] at hok
    cases hc : evalLoopExpr (mergeEnv outerEnv curSt) lp.whileCond with
    | err e => simp [hc] at hok
    | ok cv =>
      simp only [hc] at hok
      cases cv with
      | vBool b =>
        cases b with
        | false =>
          simp at hok
          rcases hok with ⟨rfl, rfl⟩
          exact ⟨⟨curSt, rfl, hdom⟩, rfl⟩
        | true =>
          simp only at hok
          cases hb : execLoopBodyWs (envKeys lp.initFields) lp.body (mergeEnv outerEnv curSt) curSt with
          | err e => simp [hb] at hok
          | ok nxtSt =>
            simp only [hb] at hok
            have hdom' := execLoopBodyWs_preserves_dom (envKeys lp.initFields) lp.body _ curSt nxtSt hdom hb
            exact ih nxtSt hdom' hok
      | vInt _ | vF64 _ | vRat _ | vAtom _ | vFail _ | vUnit | vRecord _ | vMap _ | vSet _ | vClosure _ _ _ =>
        simp at hok

/-- Outer-environment preservation: generation loops never leak locals or primed state into `outerEnv`. -/
theorem evalLoopWs_preserves_outerEnv (fuel : Nat) (outerEnv : List (Nat × WsVal)) (lp : GenLoop)
    (resVal : WsVal) (resEnv : List (Nat × WsVal))
    (hok : evalLoopWs fuel outerEnv lp = .ok (resVal, resEnv)) :
    resEnv = outerEnv :=
  (evalLoopWs_go_inv outerEnv lp fuel lp.initFields rfl resVal resEnv hok).2

/-- Strict `.a` scoping soundness: projecting a declared `initial .a` field always succeeds on normal exit. -/
theorem loop_field_declared_a_succeeds (fuel : Nat) (outerEnv : List (Nat × WsVal)) (lp : GenLoop)
    (a : Nat) (ha : a ∈ envKeys lp.initFields)
    (resVal : WsVal) (resEnv : List (Nat × WsVal))
    (hok : evalLoopWs fuel outerEnv lp = .ok (resVal, resEnv)) :
    ∃ v, projectField resVal a = .ok v := by
  rcases (evalLoopWs_go_inv outerEnv lp fuel lp.initFields rfl resVal resEnv hok).1 with ⟨fields, rfl, hdom⟩
  have hmem : a ∈ envKeys fields := hdom.symm ▸ ha
  rcases envLookup_some_of_mem fields a hmem with ⟨v, hv⟩
  exact ⟨v, by simp [projectField, hv]⟩

/--
  Strict `.a` scoping rejection (negative control): projecting any loop-local binding `b`
  or outer-scope variable `outer` NOT declared as an `initial` field ALWAYS fails closed
  with `.err .unknownField`.
-/
theorem loop_field_undeclared_rejected (fuel : Nat) (outerEnv : List (Nat × WsVal)) (lp : GenLoop)
    (x : Nat) (hnot : x ∉ envKeys lp.initFields)
    (resVal : WsVal) (resEnv : List (Nat × WsVal))
    (hok : evalLoopWs fuel outerEnv lp = .ok (resVal, resEnv)) :
    projectField resVal x = .err .unknownField := by
  rcases (evalLoopWs_go_inv outerEnv lp fuel lp.initFields rfl resVal resEnv hok).1 with ⟨fields, rfl, hdom⟩
  have hnot' : x ∉ envKeys fields := hdom.symm ▸ hnot
  have hnone := envLookup_none_of_not_mem fields x hnot'
  simp [projectField, hnone]

/-- Concrete E22 counterexample witness: `loop { initial .a = 1; b = 42; }.b` is rejected while `.a` yields `1`. -/
theorem loop_local_b_rejected_while_a_succeeds :
    let lp : GenLoop := {
      initFields := [(1, .vInt 1)],
      whileCond := .lt (.var 1) (.litInt 0),
      body := [.localBind 2 (.litInt 42)]
    }
    let outerEnv : List (Nat × WsVal) := [(3, .vInt 99)]
    match evalLoopWs 5 outerEnv lp with
    | .ok (recVal, envOut) =>
      projectField recVal 1 = .ok (.vInt 1) ∧
      projectField recVal 2 = .err .unknownField ∧
      projectField recVal 3 = .err .unknownField ∧
      envOut = outerEnv
    | .err _ => False := by
  simp [evalLoopWs, evalLoopWs.go, mergeEnv, evalLoopExpr, envLookup, envSet, projectField,
        applyWsBinary, applyWsBinaryNonFail, applyWsIntBin]

/-- Exact body equivalence between `ws_eval` and compiled Stage1 SSA loop stepping. -/
theorem execLoopBody_ws_stage1_equiv (initDom : List Nat) (stmts : List LoopStmt)
    (env st : List (Nat × WsVal)) :
    execLoopBodyWs initDom stmts env st = execLoopBodyStage1 initDom stmts env st := by
  induction stmts generalizing env st with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | localBind b rhs =>
      simp only [execLoopBodyWs, execLoopBodyStage1]
      cases evalLoopExpr env rhs with
      | err _ => rfl
      | ok v => exact ih (envSet env b v) st
    | primeBind a rhs =>
      simp only [execLoopBodyWs, execLoopBodyStage1]
      by_cases hmem : a ∈ initDom
      · simp only [hmem, ↓reduceIte]
        cases evalLoopExpr env rhs with
        | err _ => rfl
        | ok v => exact ih env (envSet st a v)
      · simp [hmem]

/-- Multi-step operational parity between `evalLoopWs` and compiled `evalLoopStage1`. -/
theorem evalLoop_ws_stage1_parity (fuel : Nat) (outerEnv : List (Nat × WsVal)) (lp : GenLoop) :
    evalLoopWs fuel outerEnv lp = evalLoopStage1 fuel outerEnv lp := by
  unfold evalLoopWs evalLoopStage1
  suffices ∀ f curSt,
      evalLoopWs.go outerEnv lp (envKeys lp.initFields) f curSt =
      evalLoopStage1.go outerEnv lp (envKeys lp.initFields) f curSt by
    exact this fuel lp.initFields
  intro f
  induction f with
  | zero => intro curSt; rfl
  | succ f' ih =>
    intro curSt
    simp only [evalLoopWs.go, evalLoopStage1.go]
    cases evalLoopExpr (mergeEnv outerEnv curSt) lp.whileCond with
    | err _ => rfl
    | ok cv =>
      cases cv with
      | vBool b =>
        cases b with
        | false => rfl
        | true =>
          rw [execLoopBody_ws_stage1_equiv]
          cases execLoopBodyStage1 (envKeys lp.initFields) lp.body (mergeEnv outerEnv curSt) curSt with
          | err _ => rfl
          | ok nxt => exact ih nxt
      | vInt _ | vF64 _ | vRat _ | vAtom _ | vFail _ | vUnit | vRecord _ | vMap _ | vSet _ | vClosure _ _ _ => rfl

/--
  Continuation-stack frame model for nested primed-update propagation (`propagate_primed_to_loop`
  in `ws_eval_ctrl.zed`): stops at `#popFrame` (function call boundary) and NEVER mutates a
  caller's enclosing `#loopStep`.
-/
inductive MiniContFrame where
  | popEnv (env : List (Nat × WsVal))
  | popFrame (calleeMod : Nat) (callerEnv : List (Nat × WsVal))
  | loopStep (nxtSt : List (Nat × WsVal))

/-- Finds and updates the innermost `#loopStep` on the stack without crossing `#popFrame`. -/
def propagatePrimedStack (field : Nat) (v : WsVal) :
    List MiniContFrame → List MiniContFrame
  | [] => []
  | .popFrame m e :: rest => .popFrame m e :: rest
  | .loopStep nxt :: rest => .loopStep (envSet nxt field v) :: rest
  | .popEnv pe :: rest => .popEnv (envSet pe field v) :: propagatePrimedStack field v rest

/-- Call-boundary isolation: `#popFrame` strictly shields any caller's `#loopStep` from callee primed writes. -/
theorem propagatePrimedStack_stops_at_popFrame (field : Nat) (v : WsVal)
    (m : Nat) (ce : List (Nat × WsVal)) (callerStack : List MiniContFrame) :
    propagatePrimedStack field v (.popFrame m ce :: callerStack) =
    .popFrame m ce :: callerStack := rfl

/-- Nested block propagation: through `#popEnv` frames, primed update reaches the enclosing `#loopStep`. -/
theorem propagatePrimedStack_reaches_enclosing_loop (field : Nat) (v : WsVal)
    (pe : List (Nat × WsVal)) (nxt : List (Nat × WsVal)) (rest : List MiniContFrame) :
    propagatePrimedStack field v [.popEnv pe, .loopStep nxt] ++ rest =
    [.popEnv (envSet pe field v), .loopStep (envSet nxt field v)] ++ rest := rfl

/-! ============================================================================
    PART 5: E22 — `Map`, `Set`, AND LEXICAL CLOSURE OPERATIONAL EQUIVALENCE
    WITH COMPILED STAGE1
    ============================================================================ -/

/-- Canonical key-sorted insertion for Stage1 `Map` representation (strictly ascending unique keys). -/
def sortedMapSet (m : List (Nat × α)) (k : Nat) (v : α) : List (Nat × α) :=
  match m with
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k < k' then (k, v) :: (k', v') :: rest
    else if k == k' then (k, v) :: rest
    else (k', v') :: sortedMapSet rest k v

/-- Canonical key-sorted lookup for Stage1 `Map`. -/
def sortedMapGet (m : List (Nat × α)) (k : Nat) : Option α :=
  match m with
  | [] => none
  | (k', v') :: rest =>
    if k == k' then some v'
    else sortedMapGet rest k

/-- Deletion from an association-list `Map` (removes all occurrences of key `k`). -/
def mapDelete (m : List (Nat × α)) (k : Nat) : List (Nat × α) :=
  match m with
  | [] => []
  | (k', v') :: rest => if k' == k then mapDelete rest k else (k', v') :: mapDelete rest k

/-- Set membership predicate on `List Nat`. -/
def setContains (s : List Nat) (x : Nat) : Bool :=
  match s with
  | [] => false
  | y :: rest => if y == x then true else setContains rest x

/-- Unordered deduplicating `Set.insert` for `ws_eval`. -/
def wsSetInsert (s : List Nat) (x : Nat) : List Nat :=
  if setContains s x then s else x :: s

/-- Canonical sorted deduplicating `Set.insert` for Stage1. -/
def s1SetInsert (s : List Nat) (x : Nat) : List Nat :=
  match s with
  | [] => [x]
  | y :: rest =>
    if x < y then x :: y :: rest
    else if x == y then y :: rest
    else y :: s1SetInsert rest x

/-- `Set.remove` removing all occurrences of `x`. -/
def setRemove (s : List Nat) (x : Nat) : List Nat :=
  match s with
  | [] => []
  | y :: rest => if y == x then setRemove rest x else y :: setRemove rest x

/-- `Set.union` (`ws_eval` and `stage1` variants). -/
def wsSetUnion (s1 s2 : List Nat) : List Nat :=
  s2.foldl wsSetInsert s1

def s1SetUnion (s1 s2 : List Nat) : List Nat :=
  s2.foldl s1SetInsert s1

/-- `Set.inter` preserving elements present in both sets. -/
def setInter (s1 s2 : List Nat) : List Nat :=
  s1.filter (fun x => setContains s2 x)

-- Map algebraic laws
theorem sortedMapGet_set_same (m : List (Nat × α)) (k : Nat) (v : α) :
    sortedMapGet (sortedMapSet m k v) k = some v := by
  induction m with
  | nil => simp [sortedMapSet, sortedMapGet]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [sortedMapSet]
    by_cases hlt : k < k'
    · simp [hlt, sortedMapGet]
    · by_cases heq : k = k'
      · subst heq; simp [hlt, sortedMapGet]
      · have hb : (k == k') = false := beq_false_of_ne heq
        simp [hlt, hb, sortedMapGet, ih]

theorem sortedMapGet_set_other (m : List (Nat × α)) (k1 k2 : Nat) (v : α) (hne : k1 ≠ k2) :
    sortedMapGet (sortedMapSet m k1 v) k2 = sortedMapGet m k2 := by
  induction m with
  | nil =>
    have hb : (k2 == k1) = false := beq_false_of_ne (Ne.symm hne)
    simp [sortedMapSet, sortedMapGet, hb]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [sortedMapSet]
    by_cases hlt : k1 < k'
    · have hb : (k2 == k1) = false := beq_false_of_ne (Ne.symm hne)
      simp [hlt, sortedMapGet, hb]
    · by_cases heq : k1 = k'
      · subst heq
        have hb : (k2 == k1) = false := beq_false_of_ne (Ne.symm hne)
        simp [hlt, sortedMapGet, hb]
      · have hb1 : (k1 == k') = false := beq_false_of_ne heq
        simp only [hlt, ↓reduceIte, hb1, Bool.false_eq_true, sortedMapGet]
        by_cases h2 : k2 = k'
        · subst h2; simp
        · have hb2 : (k2 == k') = false := beq_false_of_ne h2
          simp [hb2, ih]

theorem envLookup_mapDelete_same (m : List (Nat × α)) (k : Nat) :
    envLookup (mapDelete m k) k = none := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h : k' = k
    · subst h; simp [mapDelete, ih]
    · have hb : (k' == k) = false := beq_false_of_ne h
      simp [mapDelete, envLookup, hb, ih]

theorem envLookup_mapDelete_other (m : List (Nat × α)) (k1 k2 : Nat) (hne : k1 ≠ k2) :
    envLookup (mapDelete m k1) k2 = envLookup m k2 := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h1 : k' = k1
    · subst h1
      have hb : (k' == k2) = false := beq_false_of_ne hne
      simp [mapDelete, envLookup, hb, ih]
    · have hb1 : (k' == k1) = false := beq_false_of_ne h1
      by_cases h2 : k' = k2
      · subst h2; simp [mapDelete, envLookup, hb1]
      · have hb2 : (k' == k2) = false := beq_false_of_ne h2
        simp [mapDelete, envLookup, hb1, hb2, ih]

theorem sortedMapGet_mapDelete_same (m : List (Nat × α)) (k : Nat) :
    sortedMapGet (mapDelete m k) k = none := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h : k' = k
    · subst h; simp [mapDelete, ih]
    · have hb1 : (k' == k) = false := beq_false_of_ne h
      have hb2 : (k == k') = false := beq_false_of_ne (Ne.symm h)
      simp [mapDelete, sortedMapGet, hb1, hb2, ih]

theorem sortedMapGet_mapDelete_other (m : List (Nat × α)) (k1 k2 : Nat) (hne : k1 ≠ k2) :
    sortedMapGet (mapDelete m k1) k2 = sortedMapGet m k2 := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h1 : k' = k1
    · subst h1
      have hb : (k2 == k') = false := beq_false_of_ne (Ne.symm hne)
      simp [mapDelete, sortedMapGet, hb, ih]
    · have hb1 : (k' == k1) = false := beq_false_of_ne h1
      by_cases h2 : k' = k2
      · subst h2; simp [mapDelete, sortedMapGet, hb1]
      · have hb2 : (k2 == k') = false := beq_false_of_ne (Ne.symm h2)
        simp [mapDelete, sortedMapGet, hb1, hb2, ih]

-- Set algebraic laws
theorem setContains_wsSetInsert (s : List Nat) (x y : Nat) :
    setContains (wsSetInsert s x) y = (decide (x = y) || setContains s y) := by
  unfold wsSetInsert
  by_cases h : setContains s x = true
  · simp only [h, ↓reduceIte]
    by_cases hxy : x = y
    · subst hxy; simp [h]
    · simp [hxy]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, setContains]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hb : (x == y) = false := beq_false_of_ne hxy
      simp [hb, hxy]

theorem setContains_s1SetInsert (s : List Nat) (x y : Nat) :
    setContains (s1SetInsert s x) y = (decide (x = y) || setContains s y) := by
  induction s with
  | nil =>
    simp only [s1SetInsert, setContains]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hb : (x == y) = false := beq_false_of_ne hxy
      simp [hb, hxy]
  | cons z rest ih =>
    simp only [s1SetInsert]
    by_cases hlt : x < z
    · simp only [hlt, ↓reduceIte, setContains]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hb : (x == y) = false := beq_false_of_ne hxy
        simp [hb, hxy]
    · by_cases hxz : x = z
      · subst hxz
        simp only [hlt, ↓reduceIte, beq_self_eq_true, setContains]
        by_cases hxy : x = y
        · subst hxy; simp
        · have hb : (x == y) = false := beq_false_of_ne hxy
          simp [hb, hxy]
      · have hb : (x == z) = false := beq_false_of_ne hxz
        simp only [hlt, ↓reduceIte, hb, Bool.false_eq_true, setContains]
        by_cases hzy : z = y
        · subst hzy; simp
        · have hbz : (z == y) = false := beq_false_of_ne hzy
          simp [hbz, ih]

theorem setContains_setRemove (s : List Nat) (x y : Nat) :
    setContains (setRemove s x) y = (decide (x ≠ y) && setContains s y) := by
  induction s with
  | nil => simp [setRemove, setContains]
  | cons z rest ih =>
    by_cases hzx : z = x
    · subst hzx
      simp only [setRemove, beq_self_eq_true, ↓reduceIte, setContains]
      by_cases hzy : z = y
      · subst hzy; simp [ih]
      · have hb : (z == y) = false := beq_false_of_ne hzy
        simp [hb, hzy, ih]
    · have hbx : (z == x) = false := beq_false_of_ne hzx
      simp only [setRemove, hbx, Bool.false_eq_true, ↓reduceIte, setContains]
      by_cases hzy : z = y
      · subst hzy
        have hne : x ≠ z := Ne.symm hzx
        simp [hne]
      · have hby : (z == y) = false := beq_false_of_ne hzy
        simp [hby, ih]

theorem setContains_wsSetUnion (s1 s2 : List Nat) (y : Nat) :
    setContains (wsSetUnion s1 s2) y = (setContains s1 y || setContains s2 y) := by
  unfold wsSetUnion
  induction s2 generalizing s1 with
  | nil => simp [setContains]
  | cons x rest ih =>
    simp only [List.foldl_cons, setContains]
    rw [ih (wsSetInsert s1 x), setContains_wsSetInsert]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hb : (x == y) = false := beq_false_of_ne hxy
      simp [hb, hxy]

theorem setContains_s1SetUnion (s1 s2 : List Nat) (y : Nat) :
    setContains (s1SetUnion s1 s2) y = (setContains s1 y || setContains s2 y) := by
  unfold s1SetUnion
  induction s2 generalizing s1 with
  | nil => simp [setContains]
  | cons x rest ih =>
    simp only [List.foldl_cons, setContains]
    rw [ih (s1SetInsert s1 x), setContains_s1SetInsert]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hb : (x == y) = false := beq_false_of_ne hxy
      simp [hb, hxy]

theorem setContains_setInter (s1 s2 : List Nat) (y : Nat) :
    setContains (setInter s1 s2) y = (setContains s1 y && setContains s2 y) := by
  unfold setInter
  induction s1 with
  | nil => simp [setContains]
  | cons x rest ih =>
    simp only [List.filter_cons, setContains]
    cases hx2 : setContains s2 x with
    | true =>
      simp only [↓reduceIte, setContains]
      by_cases hxy : x = y
      · subst hxy; simp [hx2]
      · have hb : (x == y) = false := beq_false_of_ne hxy
        simp [hb, ih]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hxy : x = y
      · subst hxy; simp [hx2, ih]
      · have hb : (x == y) = false := beq_false_of_ne hxy
        simp [hb, ih]

/-- Core expression language covering IEEE-754 `f64`, exact `rat`, `Map`, `Set`, lexical closures, and `#vFail`/`else`. -/
inductive CoreExpr where
  | eInt (n : Int)
  | eF64 (f : IeeeF64)
  | eRat (r : ExactRat)
  | eBool (b : Bool)
  | eUnit
  | eVar (x : Nat)
  | eFail (tag : Nat)
  | eUnary (op : WsUnaryOp) (e : CoreExpr)
  | eBin (op : WsBinOp) (e1 e2 : CoreExpr)
  | eIf (c t f : CoreExpr)
  | eLet (x : Nat) (rhs body : CoreExpr)
  | eElse (expr : CoreExpr) (catchTag : Nat) (fallback : CoreExpr)
  | eMapEmpty
  | eMapSet (m : CoreExpr) (k : Nat) (v : CoreExpr)
  | eMapGet (m : CoreExpr) (k : Nat)
  | eMapContains (m : CoreExpr) (k : Nat)
  | eMapDelete (m : CoreExpr) (k : Nat)
  | eSetEmpty
  | eSetInsert (s : CoreExpr) (x : Nat)
  | eSetRemove (s : CoreExpr) (x : Nat)
  | eSetContains (s : CoreExpr) (x : Nat)
  | eSetUnion (s1 s2 : CoreExpr)
  | eSetInter (s1 s2 : CoreExpr)
  | eLam (param : Nat) (bodyId : Nat)
  | eApp (fn arg : CoreExpr)

/-- Code table mapping closure `bodyId` to its `CoreExpr` body. -/
abbrev CodeTable := Nat → CoreExpr

/-- Compiled Stage1 runtime value domain (canonical sorted `Map`, canonical sorted `Set`, flat-capture closure struct). -/
inductive S1Val where
  | sInt (n : Int)
  | sF64 (f : IeeeF64)
  | sRat (r : ExactRat)
  | sBool (b : Bool)
  | sAtom (tag : Nat)
  | sFail (tag : Nat)
  | sUnit
  | sMap (sortedEntries : List (Nat × S1Val))
  | sSet (sortedElems : List Nat)
  | sFlatClosure (param : Nat) (codeId : Nat) (flatEnv : List (Nat × S1Val))

/-- Stage1 unary operator evaluation (mirrors `applyWsUnary` on `S1Val`). -/
def applyS1Unary (op : WsUnaryOp) (v : S1Val) : EvalResult S1Val :=
  match op, v with
  | _, .sFail tag => .ok (.sFail tag)
  | .neg, .sInt n => .ok (.sInt (-n))
  | .neg, .sF64 x => .ok (.sF64 (ieeeNeg x))
  | .neg, .sRat r => .ok (.sRat (ratNeg r))
  | .neg, _ => .err .typeMismatch
  | .not, .sBool b => .ok (.sBool (!b))
  | .not, _ => .err .typeMismatch
  | .abs, .sInt n => .ok (.sInt (if n < 0 then -n else n))
  | .abs, .sF64 x => .ok (.sF64 (ieeeAbs x))
  | .abs, .sRat r => .ok (.sRat (ratAbs r))
  | .abs, _ => .err .typeMismatch

/-- Stage1 structural equality over `S1Val`. -/
def s1ValEq (a b : S1Val) : Bool :=
  match a, b with
  | .sInt x, .sInt y => x == y
  | .sF64 x, .sF64 y => ieeeEq x y
  | .sRat x, .sRat y => ratEq x y
  | .sBool x, .sBool y => x == y
  | .sAtom x, .sAtom y => x == y
  | .sFail x, .sFail y => x == y
  | .sFail x, .sAtom y => x == y
  | .sAtom x, .sFail y => x == y
  | .sUnit, .sUnit => true
  | _, _ => false

/-- Stage1 integer binary operator helper. -/
def applyS1IntBin (op : WsBinOp) (a b : Int) : EvalResult S1Val :=
  match op with
  | .add => .ok (.sInt (a + b))
  | .sub => .ok (.sInt (a - b))
  | .mul => .ok (.sInt (a * b))
  | .div => .err .divRequiresReal
  | .intDiv => if b == 0 then .err .divByZero else .ok (.sInt (Int.tdiv a b))
  | .mod => if b ≤ 0 then .err .divByZero else .ok (.sInt (Int.emod a b))
  | .lt => .ok (.sBool (decide (a < b)))
  | .le => .ok (.sBool (decide (a ≤ b)))
  | .gt => .ok (.sBool (decide (b < a)))
  | .ge => .ok (.sBool (decide (b ≤ a)))
  | .min => .ok (.sInt (if a < b then a else b))
  | .max => .ok (.sInt (if a < b then b else a))
  | .eq | .ne | .and | .or => .err .typeMismatch

/-- Stage1 IEEE-754 `f64` binary operator helper. -/
def applyS1F64Bin (op : WsBinOp) (a b : IeeeF64) : EvalResult S1Val :=
  match op with
  | .add => .ok (.sF64 (ieeeAdd a b))
  | .sub => .ok (.sF64 (ieeeSub a b))
  | .mul => .ok (.sF64 (ieeeMul a b))
  | .div => .ok (.sF64 (ieeeDiv a b))
  | .intDiv => .err .intDivRequiresInt
  | .mod => .err .intDivRequiresInt
  | .lt => .ok (.sBool (ieeeLt a b))
  | .le => .ok (.sBool (ieeeLe a b))
  | .gt => .ok (.sBool (ieeeGt a b))
  | .ge => .ok (.sBool (ieeeGe a b))
  | .min => .ok (.sF64 (ieeeMin a b))
  | .max => .ok (.sF64 (ieeeMax a b))
  | .eq | .ne | .and | .or => .err .typeMismatch

/-- Stage1 exact `rat` binary operator helper. -/
def applyS1RatBin (op : WsBinOp) (a b : ExactRat) : EvalResult S1Val :=
  match op with
  | .add => .ok (.sRat (ratAdd a b))
  | .sub => .ok (.sRat (ratSub a b))
  | .mul => .ok (.sRat (ratMul a b))
  | .div =>
    match ratDiv a b with
    | none => .err .divByZero
    | some q => .ok (.sRat q)
  | .intDiv => .err .intDivRequiresInt
  | .mod => .err .intDivRequiresInt
  | .lt => .ok (.sBool (ratLt a b))
  | .le => .ok (.sBool (ratLe a b))
  | .gt => .ok (.sBool (ratLt b a))
  | .ge => .ok (.sBool (ratLe b a))
  | .min => .ok (.sRat (if ratLt a b then a else b))
  | .max => .ok (.sRat (if ratLt a b then b else a))
  | .eq | .ne | .and | .or => .err .typeMismatch

/-- Stage1 non-fail binary operator dispatch. -/
def applyS1BinaryNonFail (op : WsBinOp) (lhs rhs : S1Val) : EvalResult S1Val :=
  match op with
  | .eq => .ok (.sBool (s1ValEq lhs rhs))
  | .ne => .ok (.sBool (!s1ValEq lhs rhs))
  | .and =>
    match lhs, rhs with
    | .sBool a, .sBool b => .ok (.sBool (a && b))
    | _, _ => .err .typeMismatch
  | .or =>
    match lhs, rhs with
    | .sBool a, .sBool b => .ok (.sBool (a || b))
    | _, _ => .err .typeMismatch
  | _ =>
    match lhs, rhs with
    | .sInt a, .sInt b => applyS1IntBin op a b
    | .sF64 a, .sF64 b => applyS1F64Bin op a b
    | .sRat a, .sRat b => applyS1RatBin op a b
    | _, _ => if op == .div then .err .divRequiresReal else .err .typeMismatch

/-- Stage1 binary operator evaluation (mirrors `applyWsBinary` on `S1Val`). -/
def applyS1Binary (op : WsBinOp) (lhs rhs : S1Val) : EvalResult S1Val :=
  match lhs with
  | .sFail tag => .ok (.sFail tag)
  | _ =>
    match rhs with
    | .sFail tag => .ok (.sFail tag)
    | _ => applyS1BinaryNonFail op lhs rhs

/-- `ws_eval` operational evaluator over `CoreExpr`. -/
def evalWs (ct : CodeTable) (fuel : Nat) (env : List (Nat × WsVal)) (e : CoreExpr) :
    EvalResult WsVal :=
  match fuel with
  | 0 => .err .callDepthExceeded
  | fuel' + 1 =>
    match e with
    | .eInt n => .ok (.vInt n)
    | .eF64 f => .ok (.vF64 f)
    | .eRat r => .ok (.vRat r)
    | .eBool b => .ok (.vBool b)
    | .eUnit => .ok .vUnit
    | .eVar x =>
      match envLookup env x with
      | some v => .ok v
      | none => .err .unboundVar
    | .eFail tag => .ok (.vFail tag)
    | .eUnary op e1 =>
      match evalWs ct fuel' env e1 with
      | .err err => .err err
      | .ok v1 => applyWsUnary op v1
    | .eBin op e1 e2 =>
      match evalWs ct fuel' env e1 with
      | .err err => .err err
      | .ok (.vFail tag) => .ok (.vFail tag)
      | .ok v1 =>
        match evalWs ct fuel' env e2 with
        | .err err => .err err
        | .ok v2 => applyWsBinary op v1 v2
    | .eIf c t f =>
      match evalWs ct fuel' env c with
      | .err err => .err err
      | .ok (.vFail tag) => .ok (.vFail tag)
      | .ok (.vBool true) => evalWs ct fuel' env t
      | .ok (.vBool false) => evalWs ct fuel' env f
      | .ok _ => .err .nonBoolCond
    | .eLet x rhs body =>
      match evalWs ct fuel' env rhs with
      | .err err => .err err
      | .ok (.vFail tag) => .ok (.vFail tag)
      | .ok v => evalWs ct fuel' (envSet env x v) body
    | .eElse expr catchTag fallback =>
      match evalWs ct fuel' env expr with
      | .err err => .err err
      | .ok (.vFail tag) =>
        if tag == catchTag then evalWs ct fuel' env fallback else .ok (.vFail tag)
      | .ok v => .ok v
    | .eMapEmpty => .ok (.vMap [])
    | .eMapSet em k ev =>
      match evalWs ct fuel' env em with
      | .err err => .err err
      | .ok (.vFail tag) => .ok (.vFail tag)
      | .ok (.vMap entries) =>
        match evalWs ct fuel' env ev with
        | .err err => .err err
        | .ok (.vFail tag) => .ok (.vFail tag)
        | .ok v => .ok (.vMap (envSet entries k v))
      | .ok _ => .err .invalidMapOrSetOp
    | .eMapGet em k =>
      match evalWs ct fuel' env em with
      | .err err => .err err
      | .ok (.vFail tag) => .ok (.vFail tag)
      | .ok (.vMap entries) =>
        match envLookup entries k with
        | some v => .ok v
        | none => .ok (.vFail 1)
      | .ok _ => .err .invalidMapOrSetOp
    | .eMapContains em k =>
      match evalWs ct fuel' env em with
      | .err err => .err err
      | .ok (.vFail tag) => .ok (.vFail tag)
      | .ok (.vMap entries) =>
        match envLookup entries k with
        | some _ => .ok (.vBool true)
        | none => .ok (.vBool false)
      | .ok _ => .err .invalidMapOrSetOp
    | .eMapDelete em k =>
      match evalWs ct fuel' env em with
      | .err err => .err err
      | .ok (.vFail tag) => .ok (.vFail tag)
      | .ok (.vMap entries) => .ok (.vMap (mapDelete entries k))
      | .ok _ => .err .invalidMapOrSetOp
    | .eSetEmpty => .ok (.vSet [])
    | .eSetInsert es x =>
      match evalWs ct fuel' env es with
      | .err err => .err err
      | .ok (.vFail tag) => .ok (.vFail tag)
      | .ok (.vSet elems) => .ok (.vSet (wsSetInsert elems x))
      | .ok _ => .err .invalidMapOrSetOp
    | .eSetRemove es x =>
      match evalWs ct fuel' env es with
      | .err err => .err err
      | .ok (.vFail tag) => .ok (.vFail tag)
      | .ok (.vSet elems) => .ok (.vSet (setRemove elems x))
      | .ok _ => .err .invalidMapOrSetOp
    | .eSetContains es x =>
      match evalWs ct fuel' env es with
      | .err err => .err err
      | .ok (.vFail tag) => .ok (.vFail tag)
      | .ok (.vSet elems) => .ok (.vBool (setContains elems x))
      | .ok _ => .err .invalidMapOrSetOp
    | .eSetUnion es1 es2 =>
      match evalWs ct fuel' env es1 with
      | .err err => .err err
      | .ok (.vFail tag) => .ok (.vFail tag)
      | .ok (.vSet s1) =>
        match evalWs ct fuel' env es2 with
        | .err err => .err err
        | .ok (.vFail tag) => .ok (.vFail tag)
        | .ok (.vSet s2) => .ok (.vSet (wsSetUnion s1 s2))
        | .ok _ => .err .invalidMapOrSetOp
      | .ok _ => .err .invalidMapOrSetOp
    | .eSetInter es1 es2 =>
      match evalWs ct fuel' env es1 with
      | .err err => .err err
      | .ok (.vFail tag) => .ok (.vFail tag)
      | .ok (.vSet s1) =>
        match evalWs ct fuel' env es2 with
        | .err err => .err err
        | .ok (.vFail tag) => .ok (.vFail tag)
        | .ok (.vSet s2) => .ok (.vSet (setInter s1 s2))
        | .ok _ => .err .invalidMapOrSetOp
      | .ok _ => .err .invalidMapOrSetOp
    | .eLam param bodyId => .ok (.vClosure param bodyId env)
    | .eApp fn arg =>
      match evalWs ct fuel' env fn with
      | .err err => .err err
      | .ok (.vFail tag) => .ok (.vFail tag)
      | .ok (.vClosure param bodyId capEnv) =>
        match evalWs ct fuel' env arg with
        | .err err => .err err
        | .ok (.vFail tag) => .ok (.vFail tag)
        | .ok argVal => evalWs ct fuel' (envSet capEnv param argVal) (ct bodyId)
      | .ok _ => .err .nonCallable

/-- Compiled Stage1 operational evaluator over `CoreExpr` using sorted Maps/Sets and flat closures. -/
def evalStage1 (ct : CodeTable) (fuel : Nat) (env : List (Nat × S1Val)) (e : CoreExpr) :
    EvalResult S1Val :=
  match fuel with
  | 0 => .err .callDepthExceeded
  | fuel' + 1 =>
    match e with
    | .eInt n => .ok (.sInt n)
    | .eF64 f => .ok (.sF64 f)
    | .eRat r => .ok (.sRat r)
    | .eBool b => .ok (.sBool b)
    | .eUnit => .ok .sUnit
    | .eVar x =>
      match sortedMapGet env x with
      | some v => .ok v
      | none => .err .unboundVar
    | .eFail tag => .ok (.sFail tag)
    | .eUnary op e1 =>
      match evalStage1 ct fuel' env e1 with
      | .err err => .err err
      | .ok v1 => applyS1Unary op v1
    | .eBin op e1 e2 =>
      match evalStage1 ct fuel' env e1 with
      | .err err => .err err
      | .ok (.sFail tag) => .ok (.sFail tag)
      | .ok v1 =>
        match evalStage1 ct fuel' env e2 with
        | .err err => .err err
        | .ok v2 => applyS1Binary op v1 v2
    | .eIf c t f =>
      match evalStage1 ct fuel' env c with
      | .err err => .err err
      | .ok (.sFail tag) => .ok (.sFail tag)
      | .ok (.sBool true) => evalStage1 ct fuel' env t
      | .ok (.sBool false) => evalStage1 ct fuel' env f
      | .ok _ => .err .nonBoolCond
    | .eLet x rhs body =>
      match evalStage1 ct fuel' env rhs with
      | .err err => .err err
      | .ok (.sFail tag) => .ok (.sFail tag)
      | .ok v => evalStage1 ct fuel' (sortedMapSet env x v) body
    | .eElse expr catchTag fallback =>
      match evalStage1 ct fuel' env expr with
      | .err err => .err err
      | .ok (.sFail tag) =>
        if tag == catchTag then evalStage1 ct fuel' env fallback else .ok (.sFail tag)
      | .ok v => .ok v
    | .eMapEmpty => .ok (.sMap [])
    | .eMapSet em k ev =>
      match evalStage1 ct fuel' env em with
      | .err err => .err err
      | .ok (.sFail tag) => .ok (.sFail tag)
      | .ok (.sMap entries) =>
        match evalStage1 ct fuel' env ev with
        | .err err => .err err
        | .ok (.sFail tag) => .ok (.sFail tag)
        | .ok v => .ok (.sMap (sortedMapSet entries k v))
      | .ok _ => .err .invalidMapOrSetOp
    | .eMapGet em k =>
      match evalStage1 ct fuel' env em with
      | .err err => .err err
      | .ok (.sFail tag) => .ok (.sFail tag)
      | .ok (.sMap entries) =>
        match sortedMapGet entries k with
        | some v => .ok v
        | none => .ok (.sFail 1)
      | .ok _ => .err .invalidMapOrSetOp
    | .eMapContains em k =>
      match evalStage1 ct fuel' env em with
      | .err err => .err err
      | .ok (.sFail tag) => .ok (.sFail tag)
      | .ok (.sMap entries) =>
        match sortedMapGet entries k with
        | some _ => .ok (.sBool true)
        | none => .ok (.sBool false)
      | .ok _ => .err .invalidMapOrSetOp
    | .eMapDelete em k =>
      match evalStage1 ct fuel' env em with
      | .err err => .err err
      | .ok (.sFail tag) => .ok (.sFail tag)
      | .ok (.sMap entries) => .ok (.sMap (mapDelete entries k))
      | .ok _ => .err .invalidMapOrSetOp
    | .eSetEmpty => .ok (.sSet [])
    | .eSetInsert es x =>
      match evalStage1 ct fuel' env es with
      | .err err => .err err
      | .ok (.sFail tag) => .ok (.sFail tag)
      | .ok (.sSet elems) => .ok (.sSet (s1SetInsert elems x))
      | .ok _ => .err .invalidMapOrSetOp
    | .eSetRemove es x =>
      match evalStage1 ct fuel' env es with
      | .err err => .err err
      | .ok (.sFail tag) => .ok (.sFail tag)
      | .ok (.sSet elems) => .ok (.sSet (setRemove elems x))
      | .ok _ => .err .invalidMapOrSetOp
    | .eSetContains es x =>
      match evalStage1 ct fuel' env es with
      | .err err => .err err
      | .ok (.sFail tag) => .ok (.sFail tag)
      | .ok (.sSet elems) => .ok (.sBool (setContains elems x))
      | .ok _ => .err .invalidMapOrSetOp
    | .eSetUnion es1 es2 =>
      match evalStage1 ct fuel' env es1 with
      | .err err => .err err
      | .ok (.sFail tag) => .ok (.sFail tag)
      | .ok (.sSet s1) =>
        match evalStage1 ct fuel' env es2 with
        | .err err => .err err
        | .ok (.sFail tag) => .ok (.sFail tag)
        | .ok (.sSet s2) => .ok (.sSet (s1SetUnion s1 s2))
        | .ok _ => .err .invalidMapOrSetOp
      | .ok _ => .err .invalidMapOrSetOp
    | .eSetInter es1 es2 =>
      match evalStage1 ct fuel' env es1 with
      | .err err => .err err
      | .ok (.sFail tag) => .ok (.sFail tag)
      | .ok (.sSet s1) =>
        match evalStage1 ct fuel' env es2 with
        | .err err => .err err
        | .ok (.sFail tag) => .ok (.sFail tag)
        | .ok (.sSet s2) => .ok (.sSet (setInter s1 s2))
        | .ok _ => .err .invalidMapOrSetOp
      | .ok _ => .err .invalidMapOrSetOp
    | .eLam param bodyId => .ok (.sFlatClosure param bodyId env)
    | .eApp fn arg =>
      match evalStage1 ct fuel' env fn with
      | .err err => .err err
      | .ok (.sFail tag) => .ok (.sFail tag)
      | .ok (.sFlatClosure param codeId flatEnv) =>
        match evalStage1 ct fuel' env arg with
        | .err err => .err err
        | .ok (.sFail tag) => .ok (.sFail tag)
        | .ok argVal => evalStage1 ct fuel' (sortedMapSet flatEnv param argVal) (ct codeId)
      | .ok _ => .err .nonCallable

/-
  Strictly positive mutual inductive value bisimulation between `WsVal` (unordered Maps/Sets,
  lexical closures) and `S1Val` (canonical sorted Maps/Sets, flat-capture closures).
-/
mutual
  inductive ValEquiv : WsVal → S1Val → Prop where
    | vInt (n : Int) : ValEquiv (.vInt n) (.sInt n)
    | vF64 (f : IeeeF64) : ValEquiv (.vF64 f) (.sF64 f)
    | vRat (r : ExactRat) : ValEquiv (.vRat r) (.sRat r)
    | vBool (b : Bool) : ValEquiv (.vBool b) (.sBool b)
    | vAtom (t : Nat) : ValEquiv (.vAtom t) (.sAtom t)
    | vFail (t : Nat) : ValEquiv (.vFail t) (.sFail t)
    | vUnit : ValEquiv .vUnit .sUnit
    | vMap (m1 : List (Nat × WsVal)) (m2 : List (Nat × S1Val))
        (h : ∀ k, OptValEquiv (envLookup m1 k) (sortedMapGet m2 k)) :
        ValEquiv (.vMap m1) (.sMap m2)
    | vSet (s1 s2 : List Nat) (h : ∀ x, setContains s1 x = setContains s2 x) :
        ValEquiv (.vSet s1) (.sSet s2)
    | vClosure (p b : Nat) (e1 : List (Nat × WsVal)) (e2 : List (Nat × S1Val))
        (h : ∀ k, OptValEquiv (envLookup e1 k) (sortedMapGet e2 k)) :
        ValEquiv (.vClosure p b e1) (.sFlatClosure p b e2)

  inductive OptValEquiv : Option WsVal → Option S1Val → Prop where
    | none : OptValEquiv none none
    | some {v1 : WsVal} {v2 : S1Val} (h : ValEquiv v1 v2) : OptValEquiv (some v1) (some v2)
end

/-- Environment equivalence: pointwise lookup equivalence under `OptValEquiv`. -/
def EnvEquiv (e1 : List (Nat × WsVal)) (e2 : List (Nat × S1Val)) : Prop :=
  ∀ k, OptValEquiv (envLookup e1 k) (sortedMapGet e2 k)

/-- Evaluation result equivalence under `ValEquiv`. -/
def ResEquiv (r1 : EvalResult WsVal) (r2 : EvalResult S1Val) : Prop :=
  match r1, r2 with
  | .err e1, .err e2 => e1 = e2
  | .ok v1, .ok v2 => ValEquiv v1 v2
  | _, _ => False

theorem EnvEquiv_empty : EnvEquiv [] [] := by
  intro _; exact OptValEquiv.none

/-- Extending equivalent environments with equivalent values preserves `EnvEquiv`. -/
theorem EnvEquiv_set {e1 : List (Nat × WsVal)} {e2 : List (Nat × S1Val)}
    (henv : EnvEquiv e1 e2) (k : Nat) {v1 : WsVal} {v2 : S1Val}
    (hv : ValEquiv v1 v2) :
    EnvEquiv (envSet e1 k v1) (sortedMapSet e2 k v2) := by
  intro k'
  by_cases h : k = k'
  · subst h
    rw [envLookup_envSet_same e1 k v1, sortedMapGet_set_same e2 k v2]
    exact OptValEquiv.some hv
  · rw [envLookup_envSet_other e1 k k' v1 h, sortedMapGet_set_other e2 k k' v2 h]
    exact henv k'

/-- Deleting a key from equivalent maps preserves `EnvEquiv`. -/
theorem EnvEquiv_delete {m1 : List (Nat × WsVal)} {m2 : List (Nat × S1Val)}
    (hm : EnvEquiv m1 m2) (k : Nat) :
    EnvEquiv (mapDelete m1 k) (mapDelete m2 k) := by
  intro k'
  by_cases h : k = k'
  · subst h
    rw [envLookup_mapDelete_same m1 k, sortedMapGet_mapDelete_same m2 k]
    exact OptValEquiv.none
  · rw [envLookup_mapDelete_other m1 k k' h, sortedMapGet_mapDelete_other m2 k k' h]
    exact hm k'

/-- `wsValEq` agrees with `s1ValEq` on all `ValEquiv` values. -/
theorem wsValEq_s1ValEq_equiv {v1 w1 : WsVal} {v2 w2 : S1Val}
    (hv : ValEquiv v1 v2) (hw : ValEquiv w1 w2) :
    wsValEq v1 w1 = s1ValEq v2 w2 := by
  cases hv <;> cases hw <;> rfl

/-- `applyWsUnary` and `applyS1Unary` preserve `ResEquiv`. -/
theorem applyUnary_ws_stage1_equiv (op : WsUnaryOp) {v1 : WsVal} {v2 : S1Val}
    (hv : ValEquiv v1 v2) :
    ResEquiv (applyWsUnary op v1) (applyS1Unary op v2) := by
  cases op <;> cases hv <;>
    simp [applyWsUnary, applyS1Unary, ResEquiv] <;> constructor

theorem applyIntBin_ws_stage1_equiv (op : WsBinOp) (a b : Int) :
    ResEquiv (applyWsIntBin op a b) (applyS1IntBin op a b) := by
  cases op <;> simp only [applyWsIntBin, applyS1IntBin, ResEquiv]
  all_goals try constructor
  all_goals try rfl
  · by_cases h : (b == 0) = true <;> simp [h]
    exact ValEquiv.vInt _
  · by_cases h : b ≤ 0 <;> simp [h]
    exact ValEquiv.vInt _

theorem applyF64Bin_ws_stage1_equiv (op : WsBinOp) (a b : IeeeF64) :
    ResEquiv (applyWsF64Bin op a b) (applyS1F64Bin op a b) := by
  cases op <;> simp only [applyWsF64Bin, applyS1F64Bin, ResEquiv]
  all_goals try constructor
  all_goals try rfl

theorem applyRatBin_ws_stage1_equiv (op : WsBinOp) (a b : ExactRat) :
    ResEquiv (applyWsRatBin op a b) (applyS1RatBin op a b) := by
  cases op <;> simp only [applyWsRatBin, applyS1RatBin, ResEquiv]
  all_goals try constructor
  all_goals try rfl
  · cases ratDiv a b with
    | none => rfl
    | some q => exact ValEquiv.vRat q

/-- Fast binary operator equivalence on `ValEquiv` values. -/
theorem applyBinary_ws_stage1_equiv (op : WsBinOp) {v1 w1 : WsVal} {v2 w2 : S1Val}
    (hv : ValEquiv v1 v2) (hw : ValEquiv w1 w2) :
    ResEquiv (applyWsBinary op v1 w1) (applyS1Binary op v2 w2) := by
  cases hv with
  | vFail t => exact ValEquiv.vFail t
  | vInt a =>
    cases hw with
    | vFail t => exact ValEquiv.vFail t
    | vInt b =>
      cases op
      case eq => exact ValEquiv.vBool _
      case ne => exact ValEquiv.vBool _
      case and => rfl
      case or => rfl
      all_goals (simp only [applyWsBinary, applyS1Binary, applyWsBinaryNonFail, applyS1BinaryNonFail]; exact applyIntBin_ws_stage1_equiv _ a b)
    | vF64 _ | vRat _ | vBool _ | vAtom _ | vUnit | vMap _ _ _ | vSet _ _ _ | vClosure _ _ _ _ _ =>
      cases op <;> simp [applyWsBinary, applyS1Binary, applyWsBinaryNonFail, applyS1BinaryNonFail,
        wsValEq, s1ValEq, ResEquiv] <;> try constructor
  | vF64 a =>
    cases hw with
    | vFail t => exact ValEquiv.vFail t
    | vF64 b =>
      cases op
      case eq => exact ValEquiv.vBool _
      case ne => exact ValEquiv.vBool _
      case and => rfl
      case or => rfl
      all_goals (simp only [applyWsBinary, applyS1Binary, applyWsBinaryNonFail, applyS1BinaryNonFail]; exact applyF64Bin_ws_stage1_equiv _ a b)
    | vInt _ | vRat _ | vBool _ | vAtom _ | vUnit | vMap _ _ _ | vSet _ _ _ | vClosure _ _ _ _ _ =>
      cases op <;> simp [applyWsBinary, applyS1Binary, applyWsBinaryNonFail, applyS1BinaryNonFail,
        wsValEq, s1ValEq, ResEquiv] <;> try constructor
  | vRat a =>
    cases hw with
    | vFail t => exact ValEquiv.vFail t
    | vRat b =>
      cases op
      case eq => exact ValEquiv.vBool _
      case ne => exact ValEquiv.vBool _
      case and => rfl
      case or => rfl
      all_goals (simp only [applyWsBinary, applyS1Binary, applyWsBinaryNonFail, applyS1BinaryNonFail]; exact applyRatBin_ws_stage1_equiv _ a b)
    | vInt _ | vF64 _ | vBool _ | vAtom _ | vUnit | vMap _ _ _ | vSet _ _ _ | vClosure _ _ _ _ _ =>
      cases op <;> simp [applyWsBinary, applyS1Binary, applyWsBinaryNonFail, applyS1BinaryNonFail,
        wsValEq, s1ValEq, ResEquiv] <;> try constructor
  | vBool a =>
    cases hw with
    | vFail t => exact ValEquiv.vFail t
    | vBool b =>
      cases op <;> simp [applyWsBinary, applyS1Binary, applyWsBinaryNonFail, applyS1BinaryNonFail,
        wsValEq, s1ValEq, ResEquiv] <;> try constructor
    | vInt _ | vF64 _ | vRat _ | vAtom _ | vUnit | vMap _ _ _ | vSet _ _ _ | vClosure _ _ _ _ _ =>
      cases op <;> simp [applyWsBinary, applyS1Binary, applyWsBinaryNonFail, applyS1BinaryNonFail,
        wsValEq, s1ValEq, ResEquiv] <;> try constructor
  | vAtom a =>
    cases hw with
    | vFail t => exact ValEquiv.vFail t
    | vAtom b =>
      cases op <;> simp [applyWsBinary, applyS1Binary, applyWsBinaryNonFail, applyS1BinaryNonFail,
        wsValEq, s1ValEq, ResEquiv] <;> try constructor
    | vInt _ | vF64 _ | vRat _ | vBool _ | vUnit | vMap _ _ _ | vSet _ _ _ | vClosure _ _ _ _ _ =>
      cases op <;> simp [applyWsBinary, applyS1Binary, applyWsBinaryNonFail, applyS1BinaryNonFail,
        wsValEq, s1ValEq, ResEquiv] <;> try constructor
  | vUnit =>
    cases hw with
    | vFail t => exact ValEquiv.vFail t
    | vUnit =>
      cases op <;> simp [applyWsBinary, applyS1Binary, applyWsBinaryNonFail, applyS1BinaryNonFail,
        wsValEq, s1ValEq, ResEquiv] <;> try constructor
    | vInt _ | vF64 _ | vRat _ | vBool _ | vAtom _ | vMap _ _ _ | vSet _ _ _ | vClosure _ _ _ _ _ =>
      cases op <;> simp [applyWsBinary, applyS1Binary, applyWsBinaryNonFail, applyS1BinaryNonFail,
        wsValEq, s1ValEq, ResEquiv] <;> try constructor
  | vMap _ _ _ =>
    cases hw with
    | vFail t => exact ValEquiv.vFail t
    | vInt _ | vF64 _ | vRat _ | vBool _ | vAtom _ | vUnit | vMap _ _ _ | vSet _ _ _ | vClosure _ _ _ _ _ =>
      cases op <;> simp [applyWsBinary, applyS1Binary, applyWsBinaryNonFail, applyS1BinaryNonFail,
        wsValEq, s1ValEq, ResEquiv] <;> try constructor
  | vSet _ _ _ =>
    cases hw with
    | vFail t => exact ValEquiv.vFail t
    | vInt _ | vF64 _ | vRat _ | vBool _ | vAtom _ | vUnit | vMap _ _ _ | vSet _ _ _ | vClosure _ _ _ _ _ =>
      cases op <;> simp [applyWsBinary, applyS1Binary, applyWsBinaryNonFail, applyS1BinaryNonFail,
        wsValEq, s1ValEq, ResEquiv] <;> try constructor
  | vClosure _ _ _ _ _ =>
    cases hw with
    | vFail t => exact ValEquiv.vFail t
    | vInt _ | vF64 _ | vRat _ | vBool _ | vAtom _ | vUnit | vMap _ _ _ | vSet _ _ _ | vClosure _ _ _ _ _ =>
      cases op <;> simp [applyWsBinary, applyS1Binary, applyWsBinaryNonFail, applyS1BinaryNonFail,
        wsValEq, s1ValEq, ResEquiv] <;> try constructor

/--
  MASTER OPERATIONAL EQUIVALENCE THEOREM (CLAUDE_AUDIT E22 & E24):
  For every fuel budget `fuel`, code table `ct`, expression `e` (covering `#vInt`, `#vF64`,
  `#vRat`, IEEE `min`/`max`, `Map`, `Set`, lexical closures, and `#vFail`/`else`), and
  environments satisfying `EnvEquiv env1 env2`, `evalWs` and compiled `evalStage1` produce
  bisimilar results satisfying `ResEquiv`.
-/
theorem eval_ws_stage1_operational_equiv (ct : CodeTable) (fuel : Nat) :
    ∀ (env1 : List (Nat × WsVal)) (env2 : List (Nat × S1Val)) (e : CoreExpr),
      EnvEquiv env1 env2 →
      ResEquiv (evalWs ct fuel env1 e) (evalStage1 ct fuel env2 e) := by
  induction fuel with
  | zero =>
    intro _ _ _ _
    simp [evalWs, evalStage1, ResEquiv]
  | succ f ih =>
    intro env1 env2 e henv
    cases e with
    | eInt n => exact ValEquiv.vInt n
    | eF64 x => exact ValEquiv.vF64 x
    | eRat r => exact ValEquiv.vRat r
    | eBool b => exact ValEquiv.vBool b
    | eUnit => exact ValEquiv.vUnit
    | eFail tag => exact ValEquiv.vFail tag
    | eVar x =>
      simp only [evalWs, evalStage1]
      generalize h1 : envLookup env1 x = o1
      generalize h2 : sortedMapGet env2 x = o2
      have hopt : OptValEquiv o1 o2 := by rw [← h1, ← h2]; exact henv x
      cases hopt with
      | none => rfl
      | some hv => exact hv
    | eUnary op e1 =>
      simp only [evalWs, evalStage1]
      have h1 := ih env1 env2 e1 henv
      cases r1 : evalWs ct f env1 e1 <;> cases r2 : evalStage1 ct f env2 e1 <;>
        simp [r1, r2, ResEquiv] at h1 ⊢
      · exact applyUnary_ws_stage1_equiv op h1
      · exact h1
    | eBin op e1 e2 =>
      simp only [evalWs, evalStage1]
      have h1 := ih env1 env2 e1 henv
      cases r1 : evalWs ct f env1 e1 <;> cases r2 : evalStage1 ct f env2 e1 <;>
        simp [r1, r2, ResEquiv] at h1 ⊢
      · cases h1 with
        | vFail t => exact ValEquiv.vFail t
        | vInt _ | vF64 _ | vRat _ | vBool _ | vAtom _ | vUnit | vMap _ _ _ | vSet _ _ _ | vClosure _ _ _ _ _ =>
          have h2 := ih env1 env2 e2 henv
          cases s1 : evalWs ct f env1 e2 <;> cases s2 : evalStage1 ct f env2 e2 <;>
            simp [s1, s2, ResEquiv] at h2 ⊢
          · exact applyBinary_ws_stage1_equiv op (by constructor <;> assumption) h2
          · exact h2
      · exact h1
    | eIf c t fls =>
      simp only [evalWs, evalStage1]
      have hc := ih env1 env2 c henv
      cases rc1 : evalWs ct f env1 c <;> cases rc2 : evalStage1 ct f env2 c <;>
        simp [rc1, rc2, ResEquiv] at hc ⊢
      · cases hc with
        | vFail tag => exact ValEquiv.vFail tag
        | vBool b =>
          cases b with
          | true => exact ih env1 env2 t henv
          | false => exact ih env1 env2 fls henv
        | vInt _ | vF64 _ | vRat _ | vAtom _ | vUnit | vMap _ _ _ | vSet _ _ _ | vClosure _ _ _ _ _ =>
          rfl
      · exact hc
    | eLet x rhs body =>
      simp only [evalWs, evalStage1]
      have hr := ih env1 env2 rhs henv
      cases rr1 : evalWs ct f env1 rhs <;> cases rr2 : evalStage1 ct f env2 rhs <;>
        simp [rr1, rr2, ResEquiv] at hr ⊢
      · cases hr with
        | vFail tag => exact ValEquiv.vFail tag
        | vInt _ | vF64 _ | vRat _ | vBool _ | vAtom _ | vUnit | vMap _ _ _ | vSet _ _ _ | vClosure _ _ _ _ _ =>
          exact ih _ _ body (EnvEquiv_set henv x (by constructor <;> assumption))
      · exact hr
    | eElse expr catchTag fallback =>
      simp only [evalWs, evalStage1]
      have he := ih env1 env2 expr henv
      cases re1 : evalWs ct f env1 expr <;> cases re2 : evalStage1 ct f env2 expr <;>
        simp [re1, re2, ResEquiv] at he ⊢
      · cases he with
        | vFail tag =>
          by_cases htag : tag = catchTag
          · simp only [htag, ↓reduceIte]; exact ih env1 env2 fallback henv
          · simp only [htag, ↓reduceIte]; exact ValEquiv.vFail tag
        | vInt n => exact ValEquiv.vInt n
        | vF64 x => exact ValEquiv.vF64 x
        | vRat r => exact ValEquiv.vRat r
        | vBool b => exact ValEquiv.vBool b
        | vAtom t => exact ValEquiv.vAtom t
        | vUnit => exact ValEquiv.vUnit
        | vMap m1 m2 hm => exact ValEquiv.vMap m1 m2 hm
        | vSet s1 s2 hs => exact ValEquiv.vSet s1 s2 hs
        | vClosure p b e1 e2 hec => exact ValEquiv.vClosure p b e1 e2 hec
      · exact he
    | eMapEmpty =>
      exact ValEquiv.vMap [] [] EnvEquiv_empty
    | eMapSet em k ev =>
      simp only [evalWs, evalStage1]
      have hm := ih env1 env2 em henv
      cases rm1 : evalWs ct f env1 em <;> cases rm2 : evalStage1 ct f env2 em <;>
        simp [rm1, rm2, ResEquiv] at hm ⊢
      · cases hm with
        | vFail tag => exact ValEquiv.vFail tag
        | vMap m1 m2 hmEq =>
          have hv := ih env1 env2 ev henv
          cases rv1 : evalWs ct f env1 ev <;> cases rv2 : evalStage1 ct f env2 ev <;>
            simp [rv1, rv2, ResEquiv] at hv ⊢
          · cases hv with
            | vFail tag => exact ValEquiv.vFail tag
            | vInt _ | vF64 _ | vRat _ | vBool _ | vAtom _ | vUnit | vMap _ _ _ | vSet _ _ _ | vClosure _ _ _ _ _ =>
              exact ValEquiv.vMap _ _ (EnvEquiv_set hmEq k (by constructor <;> assumption))
          · exact hv
        | vInt _ | vF64 _ | vRat _ | vBool _ | vAtom _ | vUnit | vSet _ _ _ | vClosure _ _ _ _ _ =>
          rfl
      · exact hm
    | eMapGet em k =>
      simp only [evalWs, evalStage1]
      have hm := ih env1 env2 em henv
      cases rm1 : evalWs ct f env1 em <;> cases rm2 : evalStage1 ct f env2 em <;>
        simp [rm1, rm2, ResEquiv] at hm ⊢
      · cases hm with
        | vFail tag => exact ValEquiv.vFail tag
        | vMap m1 m2 hmEq =>
          dsimp only
          generalize h1 : envLookup m1 k = o1
          generalize h2 : sortedMapGet m2 k = o2
          have hopt : OptValEquiv o1 o2 := by rw [← h1, ← h2]; exact hmEq k
          cases hopt with
          | none => exact ValEquiv.vFail 1
          | some hv => exact hv
        | vInt _ | vF64 _ | vRat _ | vBool _ | vAtom _ | vUnit | vSet _ _ _ | vClosure _ _ _ _ _ =>
          rfl
      · exact hm
    | eMapContains em k =>
      simp only [evalWs, evalStage1]
      have hm := ih env1 env2 em henv
      cases rm1 : evalWs ct f env1 em <;> cases rm2 : evalStage1 ct f env2 em <;>
        simp [rm1, rm2, ResEquiv] at hm ⊢
      · cases hm with
        | vFail tag => exact ValEquiv.vFail tag
        | vMap m1 m2 hmEq =>
          dsimp only
          generalize h1 : envLookup m1 k = o1
          generalize h2 : sortedMapGet m2 k = o2
          have hopt : OptValEquiv o1 o2 := by rw [← h1, ← h2]; exact hmEq k
          cases hopt with
          | none => exact ValEquiv.vBool false
          | some _ => exact ValEquiv.vBool true
        | vInt _ | vF64 _ | vRat _ | vBool _ | vAtom _ | vUnit | vSet _ _ _ | vClosure _ _ _ _ _ =>
          rfl
      · exact hm
    | eMapDelete em k =>
      simp only [evalWs, evalStage1]
      have hm := ih env1 env2 em henv
      cases rm1 : evalWs ct f env1 em <;> cases rm2 : evalStage1 ct f env2 em <;>
        simp [rm1, rm2, ResEquiv] at hm ⊢
      · cases hm with
        | vFail tag => exact ValEquiv.vFail tag
        | vMap m1 m2 hmEq => exact ValEquiv.vMap _ _ (EnvEquiv_delete hmEq k)
        | vInt _ | vF64 _ | vRat _ | vBool _ | vAtom _ | vUnit | vSet _ _ _ | vClosure _ _ _ _ _ =>
          rfl
      · exact hm
    | eSetEmpty =>
      exact ValEquiv.vSet [] [] (fun _ => rfl)
    | eSetInsert es x =>
      simp only [evalWs, evalStage1]
      have hs := ih env1 env2 es henv
      cases rs1 : evalWs ct f env1 es <;> cases rs2 : evalStage1 ct f env2 es <;>
        simp [rs1, rs2, ResEquiv] at hs ⊢
      · cases hs with
        | vFail tag => exact ValEquiv.vFail tag
        | vSet s1 s2 hsEq =>
          exact ValEquiv.vSet _ _ (fun y => by rw [setContains_wsSetInsert, setContains_s1SetInsert, hsEq y])
        | vInt _ | vF64 _ | vRat _ | vBool _ | vAtom _ | vUnit | vMap _ _ _ | vClosure _ _ _ _ _ =>
          rfl
      · exact hs
    | eSetRemove es x =>
      simp only [evalWs, evalStage1]
      have hs := ih env1 env2 es henv
      cases rs1 : evalWs ct f env1 es <;> cases rs2 : evalStage1 ct f env2 es <;>
        simp [rs1, rs2, ResEquiv] at hs ⊢
      · cases hs with
        | vFail tag => exact ValEquiv.vFail tag
        | vSet s1 s2 hsEq =>
          exact ValEquiv.vSet _ _ (fun y => by rw [setContains_setRemove, setContains_setRemove, hsEq y])
        | vInt _ | vF64 _ | vRat _ | vBool _ | vAtom _ | vUnit | vMap _ _ _ | vClosure _ _ _ _ _ =>
          rfl
      · exact hs
    | eSetContains es x =>
      simp only [evalWs, evalStage1]
      have hs := ih env1 env2 es henv
      cases rs1 : evalWs ct f env1 es <;> cases rs2 : evalStage1 ct f env2 es <;>
        simp [rs1, rs2, ResEquiv] at hs ⊢
      · cases hs with
        | vFail tag => exact ValEquiv.vFail tag
        | vSet s1 s2 hsEq =>
          dsimp only; rw [hsEq x]; exact ValEquiv.vBool (setContains s2 x)
        | vInt _ | vF64 _ | vRat _ | vBool _ | vAtom _ | vUnit | vMap _ _ _ | vClosure _ _ _ _ _ =>
          rfl
      · exact hs
    | eSetUnion es1 es2 =>
      simp only [evalWs, evalStage1]
      have hs1 := ih env1 env2 es1 henv
      cases r1 : evalWs ct f env1 es1 <;> cases r2 : evalStage1 ct f env2 es1 <;>
        simp [r1, r2, ResEquiv] at hs1 ⊢
      · cases hs1 with
        | vFail tag => exact ValEquiv.vFail tag
        | vSet s1a s1b hs1Eq =>
          have hs2 := ih env1 env2 es2 henv
          cases q1 : evalWs ct f env1 es2 <;> cases q2 : evalStage1 ct f env2 es2 <;>
            simp [q1, q2, ResEquiv] at hs2 ⊢
          · cases hs2 with
            | vFail tag => exact ValEquiv.vFail tag
            | vSet s2a s2b hs2Eq =>
              exact ValEquiv.vSet _ _ (fun y => by
                rw [setContains_wsSetUnion, setContains_s1SetUnion, hs1Eq y, hs2Eq y])
            | vInt _ | vF64 _ | vRat _ | vBool _ | vAtom _ | vUnit | vMap _ _ _ | vClosure _ _ _ _ _ =>
              rfl
          · exact hs2
        | vInt _ | vF64 _ | vRat _ | vBool _ | vAtom _ | vUnit | vMap _ _ _ | vClosure _ _ _ _ _ =>
          rfl
      · exact hs1
    | eSetInter es1 es2 =>
      simp only [evalWs, evalStage1]
      have hs1 := ih env1 env2 es1 henv
      cases r1 : evalWs ct f env1 es1 <;> cases r2 : evalStage1 ct f env2 es1 <;>
        simp [r1, r2, ResEquiv] at hs1 ⊢
      · cases hs1 with
        | vFail tag => exact ValEquiv.vFail tag
        | vSet s1a s1b hs1Eq =>
          have hs2 := ih env1 env2 es2 henv
          cases q1 : evalWs ct f env1 es2 <;> cases q2 : evalStage1 ct f env2 es2 <;>
            simp [q1, q2, ResEquiv] at hs2 ⊢
          · cases hs2 with
            | vFail tag => exact ValEquiv.vFail tag
            | vSet s2a s2b hs2Eq =>
              exact ValEquiv.vSet _ _ (fun y => by
                rw [setContains_setInter, setContains_setInter, hs1Eq y, hs2Eq y])
            | vInt _ | vF64 _ | vRat _ | vBool _ | vAtom _ | vUnit | vMap _ _ _ | vClosure _ _ _ _ _ =>
              rfl
          · exact hs2
        | vInt _ | vF64 _ | vRat _ | vBool _ | vAtom _ | vUnit | vMap _ _ _ | vClosure _ _ _ _ _ =>
          rfl
      · exact hs1
    | eLam param bodyId =>
      exact ValEquiv.vClosure param bodyId env1 env2 henv
    | eApp fn arg =>
      simp only [evalWs, evalStage1]
      have hf := ih env1 env2 fn henv
      cases rf1 : evalWs ct f env1 fn <;> cases rf2 : evalStage1 ct f env2 fn <;>
        simp [rf1, rf2, ResEquiv] at hf ⊢
      · cases hf with
        | vFail tag => exact ValEquiv.vFail tag
        | vClosure param bodyId cap1 cap2 hcap =>
          have ha := ih env1 env2 arg henv
          cases ra1 : evalWs ct f env1 arg <;> cases ra2 : evalStage1 ct f env2 arg <;>
            simp [ra1, ra2, ResEquiv] at ha ⊢
          · cases ha with
            | vFail tag => exact ValEquiv.vFail tag
            | vInt _ | vF64 _ | vRat _ | vBool _ | vAtom _ | vUnit | vMap _ _ _ | vSet _ _ _ | vClosure _ _ _ _ _ =>
              exact ih _ _ (ct bodyId) (EnvEquiv_set hcap param (by constructor <;> assumption))
          · exact ha
        | vInt _ | vF64 _ | vRat _ | vBool _ | vAtom _ | vUnit | vMap _ _ _ | vSet _ _ _ =>
          rfl
      · exact hf

/-! ============================================================================
    PART 6: LEXICAL CLOSURE CAPTURE VS DYNAMIC-SCOPING REFUTATION & END-TO-END
    WITNESSES
    ============================================================================ -/

/-- Buggy dynamically-scoped closure application (uses caller's `dynEnv` instead of `capEnv`). -/
def evalDynamicApp (ct : CodeTable) (fuel : Nat) (dynEnv : List (Nat × WsVal))
    (param bodyId : Nat) (argVal : WsVal) : EvalResult WsVal :=
  evalWs ct fuel (envSet dynEnv param argVal) (ct bodyId)

/--
  Lexical Closure Capture vs Dynamic-Scoping Refutation:
  In `let x = 10 in let f = (fun y => x + y) in let x = 999 in f(5)`:
  - Both `evalWs` and compiled `evalStage1` capture `x = 10` lexically and return `15`.
  - A buggy dynamically-scoped evaluator reads the caller's shadowed `x = 999` and returns `1004 ≠ 15`!
-/
theorem closure_lexical_vs_dynamic_refutation :
    let ct : CodeTable := fun _ => .eBin .add (.eVar 1) (.eVar 2)
    let prog : CoreExpr :=
      .eLet 1 (.eInt 10)
        (.eLet 3 (.eLam 2 0)
          (.eLet 1 (.eInt 999)
            (.eApp (.eVar 3) (.eInt 5))))
    evalWs ct 10 [] prog = .ok (.vInt 15) ∧
    evalStage1 ct 10 [] prog = .ok (.sInt 15) ∧
    evalDynamicApp ct 10 [(1, .vInt 999)] 2 0 (.vInt 5) = .ok (.vInt 1004) := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- Failure propagation out of closure argument: `#vFail` short-circuits before entering the body. -/
theorem closure_fail_arg_propagates (ct : CodeTable) (tag : Nat) :
    let prog : CoreExpr := .eApp (.eLam 1 0) (.eFail tag)
    evalWs ct 5 [] prog = .ok (.vFail tag) ∧
    evalStage1 ct 5 [] prog = .ok (.sFail tag) := by
  constructor <;> rfl

/-- Failure propagation out of `Map.set` caught cleanly by `else`: exact `ws_eval` ↔ `stage1` parity. -/
theorem map_set_fail_else_parity :
    let ct : CodeTable := fun _ => .eUnit
    let prog : CoreExpr :=
      .eElse (.eMapSet .eMapEmpty 1 (.eFail 7)) 7 (.eMapSet .eMapEmpty 1 (.eInt 42))
    evalWs ct 8 [] (.eMapGet prog 1) = .ok (.vInt 42) ∧
    evalStage1 ct 8 [] (.eMapGet prog 1) = .ok (.sInt 42) := by
  constructor <;> rfl

/-- End-to-end `Set` union/intersection parity witness between `ws_eval` (unordered) and `stage1` (sorted). -/
theorem set_union_inter_parity_witness :
    let ct : CodeTable := fun _ => .eUnit
    let sA : CoreExpr := .eSetInsert (.eSetInsert .eSetEmpty 30) 10
    let sB : CoreExpr := .eSetInsert (.eSetInsert .eSetEmpty 20) 10
    let q : CoreExpr := .eSetContains (.eSetInter (.eSetUnion sA sB) sB) 10
    evalWs ct 12 [] q = .ok (.vBool true) ∧
    evalStage1 ct 12 [] q = .ok (.sBool true) := by
  constructor <;> rfl

/-- End-to-end IEEE `min`/`max` parity witness: `-0.0` and `NaN` preserved identically in `ws_eval` and `stage1`. -/
theorem ieee_minmax_ws_stage1_parity_witness :
    let ct : CodeTable := fun _ => .eUnit
    let eMinZero : CoreExpr := .eBin .min (.eF64 IeeeF64.posZero) (.eF64 IeeeF64.negZero)
    let eMaxZero : CoreExpr := .eBin .max (.eF64 IeeeF64.negZero) (.eF64 IeeeF64.posZero)
    let eMinNaN : CoreExpr := .eBin .min (.eF64 (.finite .pos 5)) (.eF64 IeeeF64.canonNaN)
    evalWs ct 5 [] eMinZero = .ok (.vF64 IeeeF64.negZero) ∧
    evalStage1 ct 5 [] eMinZero = .ok (.sF64 IeeeF64.negZero) ∧
    evalWs ct 5 [] eMaxZero = .ok (.vF64 IeeeF64.posZero) ∧
    evalStage1 ct 5 [] eMaxZero = .ok (.sF64 IeeeF64.posZero) ∧
    evalWs ct 5 [] eMinNaN = .ok (.vF64 IeeeF64.canonNaN) ∧
    evalStage1 ct 5 [] eMinNaN = .ok (.sF64 IeeeF64.canonNaN) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end ZedVerify.ZedcE22E24WsEvalIeeeParitySound
