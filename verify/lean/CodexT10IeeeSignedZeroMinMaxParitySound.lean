/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof:
  Codex T10 — Commutative IEEE-754 Min/Max Semantics over Signed Zeros (-0.0, +0.0),
  Finite Ordering, and NaN Propagation Across Both Operand Orders

  Formalizes and machine-proves:
  1. Concrete IEEE-754 binary64 value domain `IeeeF64` distinguishing `-0.0` vs `+0.0`,
     signed non-zero finite magnitudes, `±∞`, and quiet/payloaded `NaN`.
  2. IEEE-754 numeric ordering (`ieeeLt`, `ieeeGt`, `ieeeEq`) vs total ordering
     (`totalOrderLe`, where `-0.0 < +0.0`) and sign-bit observability (`signBit`, `neg`).
  3. Commutative IEEE-754-2019 `ieeeMin`/`ieeeMax` specification, total-order lowered
     implementation (`loweredMin`/`loweredMax`), and guarded x86-64 `minsd`/`maxsd`
     commutative lowering (`x64SafeMin`/`x64SafeMax`).
  4. Expression-level IR evaluation (`F64Expr`) and operand-commutation soundness.
  5. Positive soundness theorems:
     - Exact bit-level commutativity (`ieeeMin_comm`, `ieeeMax_comm`)
     - Signed-zero parity across all four `(-0.0, +0.0)` operand combinations
     - Symmetric NaN propagation across both operand orders
     - Total-order bounds, selection, idempotence, associativity, and negation duality
     - Operational equivalence of `loweredMin`/`loweredMax` and `x64SafeMin`/`x64SafeMax`
       with `ieeeMin`/`ieeeMax` across both operand orders
     - IR expression operand-commutation parity (`evalExpr_commute_sound`)
  6. Fail-closed negative-control counterexample theorems refuting unguarded x86-64
     `minsd`/`maxsd` (`naiveMin`/`naiveMax`) on signed-zero commutativity, left-NaN
     dropping, and sign-bit erasure.
  7. Zero-trust kernel axiom audits (`#guard_msgs in #print axioms`).

  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexT10IeeeSignedZeroMinMaxParitySound.lean
-/

namespace ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound

/-! ## Section 1: IEEE-754 Binary64 Concrete Value Domain & Ordering -/

/-- Sign bit of an IEEE-754 floating-point value (`pos` = 0, `neg` = 1). -/
inductive F64Sign where
  | pos
  | neg
  deriving Repr, DecidableEq

/-- Flip sign bit (`-x`). -/
def F64Sign.flip : F64Sign → F64Sign
  | .pos => .neg
  | .neg => .pos

theorem F64Sign.flip_flip (s : F64Sign) : s.flip.flip = s := by
  cases s <;> rfl

/-- Constructive IEEE-754 binary64 value domain:
    - `zero s`: signed zero (`+0.0` or `-0.0`)
    - `finite s mag`: non-zero finite value with sign `s` and strictly positive magnitude `mag + 1`
    - `inf s`: signed infinity (`+∞` or `-∞`)
    - `nan payload`: quiet/signaling NaN carrying a payload -/
inductive IeeeF64 where
  | zero (s : F64Sign)
  | finite (s : F64Sign) (mag : Nat)
  | inf (s : F64Sign)
  | nan (payload : Nat)
  deriving Repr, DecidableEq

/-- Canonical positive zero (`+0.0`). -/
def posZero : IeeeF64 := .zero .pos

/-- Canonical negative zero (`-0.0`). -/
def negZero : IeeeF64 := .zero .neg

/-- Positive infinity (`+∞`). -/
def posInf : IeeeF64 := .inf .pos

/-- Negative infinity (`-∞`). -/
def negInf : IeeeF64 := .inf .neg

/-- Canonical quiet NaN (`qNaN`). -/
def qNaN : IeeeF64 := .nan 0

/-- Returns `true` iff `x` is any NaN. -/
def isNaN : IeeeF64 → Bool
  | .nan _ => true
  | _ => false

/-- Returns `true` iff `x` is `+0.0` or `-0.0`. -/
def isZero : IeeeF64 → Bool
  | .zero _ => true
  | _ => false

/-- Sign bit predicate (`true` iff negative sign bit is set; `false` on canonical NaN). -/
def signBit : IeeeF64 → Bool
  | .zero .neg => true
  | .finite .neg _ => true
  | .inf .neg => true
  | _ => false

/-- IEEE-754 unary negation (`-x`), flipping sign bit on zeros, finites, and infinities,
    while canonicalizing NaN to `qNaN`. -/
def neg : IeeeF64 → IeeeF64
  | .zero s => .zero s.flip
  | .finite s m => .finite s.flip m
  | .inf s => .inf s.flip
  | .nan _ => qNaN

/-- IEEE-754 numeric equality (`a == b`):
    - `NaN` is never equal to anything (including itself).
    - `-0.0 == +0.0` is `true`.
    - Finite and infinite values compare by sign and magnitude. -/
def ieeeEq : IeeeF64 → IeeeF64 → Bool
  | .nan _, _ => false
  | _, .nan _ => false
  | .zero _, .zero _ => true
  | .finite s1 m1, .finite s2 m2 => decide (s1 = s2 ∧ m1 = m2)
  | .inf s1, .inf s2 => decide (s1 = s2)
  | _, _ => false

/-- IEEE-754 strict numeric less-than (`a < b`):
    - `false` if either operand is `NaN`.
    - `false` if both operands are zeros (`-0.0 < +0.0` is `false`).
    - `-∞ < negative finite < ±0.0 < positive finite < +∞`. -/
def ieeeLt : IeeeF64 → IeeeF64 → Bool
  | .nan _, _ => false
  | _, .nan _ => false
  | .inf .neg, .inf .neg => false
  | .inf .neg, _ => true
  | _, .inf .neg => false
  | .inf .pos, _ => false
  | _, .inf .pos => true
  | .finite .neg m1, .finite .neg m2 => decide (m2 < m1)
  | .finite .neg _, .zero _ => true
  | .finite .neg _, .finite .pos _ => true
  | .zero _, .finite .neg _ => false
  | .zero _, .zero _ => false
  | .zero _, .finite .pos _ => true
  | .finite .pos _, .finite .neg _ => false
  | .finite .pos _, .zero _ => false
  | .finite .pos m1, .finite .pos m2 => decide (m1 < m2)

/-- IEEE-754 strict numeric greater-than (`a > b`), defined as `ieeeLt b a`. -/
def ieeeGt (a b : IeeeF64) : Bool := ieeeLt b a

/-- IEEE-754 `totalOrder` less-or-equal on non-NaN values, which refines numeric ordering
    by ordering `-0.0` strictly below `+0.0`. -/
def totalOrderLe : IeeeF64 → IeeeF64 → Bool
  | .nan _, _ => false
  | _, .nan _ => false
  | .zero .neg, .zero .pos => true
  | .zero .pos, .zero .neg => false
  | .zero .neg, .zero .neg => true
  | .zero .pos, .zero .pos => true
  | a, b => ieeeLt a b || ieeeEq a b

/-- Helper: bit-exact sign-bit merge for two zeros in `min` (`-0.0` wins over `+0.0`). -/
def minZeroSign : F64Sign → F64Sign → F64Sign
  | .pos, .pos => .pos
  | _, _ => .neg

/-- Helper: bit-exact sign-bit merge for two zeros in `max` (`+0.0` wins over `-0.0`). -/
def maxZeroSign : F64Sign → F64Sign → F64Sign
  | .neg, .neg => .neg
  | _, _ => .pos

/-! ## Section 2: Commutative IEEE-754 Min/Max Spec & Lowered Implementations -/

/-- **Reference IEEE-754-2019 `minimum` (`ieeeMin`)**:
    - Propagates `qNaN` if either operand is `NaN`.
    - For signed zeros, returns `-0.0` if either operand is `-0.0`, else `+0.0`.
    - Otherwise returns the numerically smaller operand. -/
def ieeeMin : IeeeF64 → IeeeF64 → IeeeF64
  | .nan _, _ => qNaN
  | _, .nan _ => qNaN
  | .zero s1, .zero s2 => .zero (minZeroSign s1 s2)
  | a, b => if ieeeLt a b then a else b

/-- **Reference IEEE-754-2019 `maximum` (`ieeeMax`)**:
    - Propagates `qNaN` if either operand is `NaN`.
    - For signed zeros, returns `+0.0` if either operand is `+0.0`, else `-0.0`.
    - Otherwise returns the numerically larger operand. -/
def ieeeMax : IeeeF64 → IeeeF64 → IeeeF64
  | .nan _, _ => qNaN
  | _, .nan _ => qNaN
  | .zero s1, .zero s2 => .zero (maxZeroSign s1 s2)
  | a, b => if ieeeGt a b then a else b

/-- **Total-Order Lowered `min` (`loweredMin`)**:
    Guards NaN first, then selects by `totalOrderLe` (treating `-0.0 < +0.0`). -/
def loweredMin (a b : IeeeF64) : IeeeF64 :=
  if isNaN a || isNaN b then qNaN
  else if totalOrderLe a b then a else b

/-- **Total-Order Lowered `max` (`loweredMax`)**:
    Guards NaN first, then selects by `totalOrderLe b a` (treating `+0.0 > -0.0`). -/
def loweredMax (a b : IeeeF64) : IeeeF64 :=
  if isNaN a || isNaN b then qNaN
  else if totalOrderLe b a then a else b

/-- **Raw Hardware x86-64 `minsd` (`naiveMin`)**:
    Evaluates `if a < b then a else b`. Unsound for commutative IEEE-754 `minimum`
    because it returns the second operand on both `(-0.0, +0.0)` ties and `NaN` inputs. -/
def naiveMin (a b : IeeeF64) : IeeeF64 :=
  if ieeeLt a b then a else b

/-- **Raw Hardware x86-64 `maxsd` (`naiveMax`)**:
    Evaluates `if a > b then a else b`. Unsound for commutative IEEE-754 `maximum`
    because it returns the second operand on both `(-0.0, +0.0)` ties and `NaN` inputs. -/
def naiveMax (a b : IeeeF64) : IeeeF64 :=
  if ieeeGt a b then a else b

/-- **Guarded x86-64 Commutative Lowering for `min` (`x64SafeMin`)**:
    Models emitting a NaN guard (`ucomisd` parity check), signed-zero `orpd` tiebreak,
    and `minsd` on the remaining ordered pairs. -/
def x64SafeMin (a b : IeeeF64) : IeeeF64 :=
  if isNaN a || isNaN b then qNaN
  else if isZero a && isZero b then
    if signBit a || signBit b then negZero else posZero
  else naiveMin a b

/-- **Guarded x86-64 Commutative Lowering for `max` (`x64SafeMax`)**:
    Models emitting a NaN guard (`ucomisd` parity check), signed-zero `andpd` tiebreak,
    and `maxsd` on the remaining ordered pairs. -/
def x64SafeMax (a b : IeeeF64) : IeeeF64 :=
  if isNaN a || isNaN b then qNaN
  else if isZero a && isZero b then
    if signBit a && signBit b then negZero else posZero
  else naiveMax a b

/-! ## Section 3: Helper Lemmas for Ordering & Total Order -/

theorem ieeeLt_irrefl (a : IeeeF64) : ieeeLt a a = false := by
  cases a with
  | zero s => cases s <;> rfl
  | finite s m => cases s <;> simp [ieeeLt]
  | inf s => cases s <;> rfl
  | nan p => rfl

theorem ieeeLt_asym {a b : IeeeF64} (h : ieeeLt a b = true) : ieeeLt b a = false := by
  cases a with
  | nan _ => simp [ieeeLt] at h
  | inf s1 =>
    cases s1 <;> cases b with
    | nan _ => simp [ieeeLt] at h
    | inf s2 => cases s2 <;> simp [ieeeLt] at h ⊢
    | finite s2 m2 => cases s2 <;> simp [ieeeLt] at h ⊢
    | zero s2 => cases s2 <;> simp [ieeeLt] at h ⊢
  | zero s1 =>
    cases s1 <;> cases b with
    | nan _ => simp [ieeeLt] at h
    | inf s2 => cases s2 <;> simp [ieeeLt] at h ⊢
    | finite s2 m2 => cases s2 <;> simp [ieeeLt] at h ⊢
    | zero s2 => cases s2 <;> simp [ieeeLt] at h
  | finite s1 m1 =>
    cases s1 <;> cases b with
    | nan _ => simp [ieeeLt] at h
    | inf s2 => cases s2 <;> simp [ieeeLt] at h ⊢
    | zero s2 => cases s2 <;> simp [ieeeLt] at h ⊢
    | finite s2 m2 =>
      cases s2 <;> simp [ieeeLt] at h ⊢ <;> omega

theorem totalOrderLe_refl {a : IeeeF64} (h : isNaN a = false) : totalOrderLe a a = true := by
  cases a with
  | nan _ => simp [isNaN] at h
  | zero s => cases s <;> rfl
  | finite s m => cases s <;> simp [totalOrderLe, ieeeEq]
  | inf s => cases s <;> rfl

theorem totalOrderLe_total {a b : IeeeF64} (ha : isNaN a = false) (hb : isNaN b = false) :
    totalOrderLe a b = true ∨ totalOrderLe b a = true := by
  cases a with
  | nan _ => simp [isNaN] at ha
  | inf s1 =>
    cases s1 <;> cases b with
    | nan _ => simp [isNaN] at hb
    | inf s2 => cases s2 <;> simp [totalOrderLe, ieeeLt, ieeeEq]
    | finite s2 m2 => cases s2 <;> simp [totalOrderLe, ieeeLt, ieeeEq]
    | zero s2 => cases s2 <;> simp [totalOrderLe, ieeeLt, ieeeEq]
  | zero s1 =>
    cases s1 <;> cases b with
    | nan _ => simp [isNaN] at hb
    | inf s2 => cases s2 <;> simp [totalOrderLe, ieeeLt, ieeeEq]
    | finite s2 m2 => cases s2 <;> simp [totalOrderLe, ieeeLt, ieeeEq]
    | zero s2 => cases s2 <;> simp [totalOrderLe]
  | finite s1 m1 =>
    cases s1 <;> cases b with
    | nan _ => simp [isNaN] at hb
    | inf s2 => cases s2 <;> simp [totalOrderLe, ieeeLt, ieeeEq]
    | zero s2 => cases s2 <;> simp [totalOrderLe, ieeeLt, ieeeEq]
    | finite s2 m2 =>
      cases s2 <;> simp [totalOrderLe, ieeeLt, ieeeEq] <;> omega

theorem totalOrderLe_antisymm {a b : IeeeF64}
    (hab : totalOrderLe a b = true) (hba : totalOrderLe b a = true) : a = b := by
  cases a with
  | nan _ => simp [totalOrderLe] at hab
  | inf s1 =>
    cases s1 <;> cases b with
    | nan _ => simp [totalOrderLe] at hab
    | inf s2 => cases s2 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hba ⊢
    | finite s2 m2 => cases s2 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hba
    | zero s2 => cases s2 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hba
  | zero s1 =>
    cases s1 <;> cases b with
    | nan _ => simp [totalOrderLe] at hab
    | inf s2 => cases s2 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hba
    | finite s2 m2 => cases s2 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hba
    | zero s2 => cases s2 <;> simp [totalOrderLe] at hab hba ⊢
  | finite s1 m1 =>
    cases s1 <;> cases b with
    | nan _ => simp [totalOrderLe] at hab
    | inf s2 => cases s2 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hba
    | zero s2 => cases s2 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hba
    | finite s2 m2 =>
      cases s2 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hba ⊢ <;> omega

theorem totalOrderLe_trans {a b c : IeeeF64}
    (hab : totalOrderLe a b = true) (hbc : totalOrderLe b c = true) :
    totalOrderLe a c = true := by
  cases a with
  | nan _ => simp [totalOrderLe] at hab
  | inf s1 =>
    cases s1 <;> cases b with
    | nan _ => simp [totalOrderLe] at hab
    | inf s2 =>
      cases s2 <;> cases c with
      | nan _ => simp [totalOrderLe] at hbc
      | inf s3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
      | finite s3 m3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
      | zero s3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
    | finite s2 m2 =>
      cases s2 <;> cases c with
      | nan _ => simp [totalOrderLe] at hbc
      | inf s3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
      | finite s3 m3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
      | zero s3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
    | zero s2 =>
      cases s2 <;> cases c with
      | nan _ => simp [totalOrderLe] at hbc
      | inf s3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
      | finite s3 m3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
      | zero s3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
  | zero s1 =>
    cases s1 <;> cases b with
    | nan _ => simp [totalOrderLe] at hab
    | inf s2 =>
      cases s2 <;> cases c with
      | nan _ => simp [totalOrderLe] at hbc
      | inf s3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
      | finite s3 m3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
      | zero s3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
    | finite s2 m2 =>
      cases s2 <;> cases c with
      | nan _ => simp [totalOrderLe] at hbc
      | inf s3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
      | finite s3 m3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
      | zero s3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
    | zero s2 =>
      cases s2 <;> cases c with
      | nan _ => simp [totalOrderLe] at hbc
      | inf s3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
      | finite s3 m3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
      | zero s3 => cases s3 <;> simp [totalOrderLe] at hab hbc ⊢
  | finite s1 m1 =>
    cases s1 <;> cases b with
    | nan _ => simp [totalOrderLe] at hab
    | inf s2 =>
      cases s2 <;> cases c with
      | nan _ => simp [totalOrderLe] at hbc
      | inf s3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
      | finite s3 m3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
      | zero s3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
    | zero s2 =>
      cases s2 <;> cases c with
      | nan _ => simp [totalOrderLe] at hbc
      | inf s3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
      | finite s3 m3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
      | zero s3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
    | finite s2 m2 =>
      cases s2 <;> cases c with
      | nan _ => simp [totalOrderLe] at hbc
      | inf s3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
      | zero s3 => cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢
      | finite s3 m3 =>
        cases s3 <;> simp [totalOrderLe, ieeeLt, ieeeEq] at hab hbc ⊢ <;> omega

theorem isNaN_qNaN : isNaN qNaN = true := rfl

theorem loweredMin_nan_left {a b : IeeeF64} (h : isNaN a = true) :
    loweredMin a b = qNaN := by
  simp [loweredMin, h]

theorem loweredMin_nan_right {a b : IeeeF64} (h : isNaN b = true) :
    loweredMin a b = qNaN := by
  simp [loweredMin, h]

theorem loweredMax_nan_left {a b : IeeeF64} (h : isNaN a = true) :
    loweredMax a b = qNaN := by
  simp [loweredMax, h]

theorem loweredMax_nan_right {a b : IeeeF64} (h : isNaN b = true) :
    loweredMax a b = qNaN := by
  simp [loweredMax, h]

theorem loweredMin_of_le {a b : IeeeF64} (ha : isNaN a = false) (hb : isNaN b = false)
    (hab : totalOrderLe a b = true) : loweredMin a b = a := by
  simp [loweredMin, ha, hb, hab]

theorem loweredMin_of_not_le {a b : IeeeF64} (ha : isNaN a = false) (hb : isNaN b = false)
    (hab : totalOrderLe a b = false) : loweredMin a b = b := by
  simp [loweredMin, ha, hb, hab]

theorem loweredMax_of_ge {a b : IeeeF64} (ha : isNaN a = false) (hb : isNaN b = false)
    (hba : totalOrderLe b a = true) : loweredMax a b = a := by
  simp [loweredMax, ha, hb, hba]

theorem loweredMax_of_not_ge {a b : IeeeF64} (ha : isNaN a = false) (hb : isNaN b = false)
    (hba : totalOrderLe b a = false) : loweredMax a b = b := by
  simp [loweredMax, ha, hb, hba]

/-! ## Section 4: Positive Soundness Theorems -/

/-- **Theorem 1 (Total-Order Lowering Parity for `min`)**:
    `loweredMin` is bit-for-bit identical to the IEEE-754 specification `ieeeMin`
    for every pair of `IeeeF64` values (signed zeros, finites, infinities, and NaNs). -/
theorem loweredMin_eq_ieeeMin (a b : IeeeF64) : loweredMin a b = ieeeMin a b := by
  cases a with
  | nan _ => simp [loweredMin, ieeeMin, isNaN]
  | inf s1 =>
    cases s1 <;> cases b with
    | nan _ => simp [loweredMin, ieeeMin, isNaN]
    | inf s2 => cases s2 <;> rfl
    | finite s2 m2 => cases s2 <;> rfl
    | zero s2 => cases s2 <;> rfl
  | zero s1 =>
    cases s1 <;> cases b with
    | nan _ => simp [loweredMin, ieeeMin, isNaN]
    | inf s2 => cases s2 <;> rfl
    | finite s2 m2 => cases s2 <;> rfl
    | zero s2 => cases s2 <;> rfl
  | finite s1 m1 =>
    cases b with
    | nan _ => simp [loweredMin, ieeeMin, isNaN]
    | inf s2 => cases s1 <;> cases s2 <;> rfl
    | zero s2 => cases s1 <;> cases s2 <;> rfl
    | finite s2 m2 =>
      cases s1 <;> cases s2
      · simp only [loweredMin, ieeeMin, isNaN, Bool.or_false, totalOrderLe, ieeeLt, ieeeEq]
        by_cases hlt : m1 < m2
        · simp [hlt]
        · by_cases heq : m1 = m2
          · subst heq; simp
          · simp [hlt, heq]
      · rfl
      · rfl
      · simp only [loweredMin, ieeeMin, isNaN, Bool.or_false, totalOrderLe, ieeeLt, ieeeEq]
        by_cases hlt : m2 < m1
        · simp [hlt]
        · by_cases heq : m1 = m2
          · subst heq; simp
          · simp [hlt, heq]

/-- **Theorem 2 (Total-Order Lowering Parity for `max`)**:
    `loweredMax` is bit-for-bit identical to the IEEE-754 specification `ieeeMax`
    for every pair of `IeeeF64` values. -/
theorem loweredMax_eq_ieeeMax (a b : IeeeF64) : loweredMax a b = ieeeMax a b := by
  cases a with
  | nan _ => simp [loweredMax, ieeeMax, isNaN]
  | inf s1 =>
    cases s1 <;> cases b with
    | nan _ => simp [loweredMax, ieeeMax, isNaN]
    | inf s2 => cases s2 <;> rfl
    | finite s2 m2 => cases s2 <;> rfl
    | zero s2 => cases s2 <;> rfl
  | zero s1 =>
    cases s1 <;> cases b with
    | nan _ => simp [loweredMax, ieeeMax, isNaN]
    | inf s2 => cases s2 <;> rfl
    | finite s2 m2 => cases s2 <;> rfl
    | zero s2 => cases s2 <;> rfl
  | finite s1 m1 =>
    cases b with
    | nan _ => simp [loweredMax, ieeeMax, isNaN]
    | inf s2 => cases s1 <;> cases s2 <;> rfl
    | zero s2 => cases s1 <;> cases s2 <;> rfl
    | finite s2 m2 =>
      cases s1 <;> cases s2
      · simp only [loweredMax, ieeeMax, isNaN, Bool.or_false, totalOrderLe, ieeeGt, ieeeLt, ieeeEq]
        by_cases hlt : m2 < m1
        · simp [hlt]
        · by_cases heq : m2 = m1
          · subst heq; simp
          · simp [hlt, heq]
      · rfl
      · rfl
      · simp only [loweredMax, ieeeMax, isNaN, Bool.or_false, totalOrderLe, ieeeGt, ieeeLt, ieeeEq]
        by_cases hlt : m1 < m2
        · simp [hlt]
        · by_cases heq : m2 = m1
          · subst heq; simp
          · simp [hlt, heq]

/-- **Theorem 3 (Exact Commutativity of `ieeeMin`)**:
    `ieeeMin a b = ieeeMin b a` across all signed zeros, finite numbers, ±∞, and NaNs. -/
theorem ieeeMin_comm (a b : IeeeF64) : ieeeMin a b = ieeeMin b a := by
  rw [← loweredMin_eq_ieeeMin, ← loweredMin_eq_ieeeMin]
  by_cases ha : isNaN a = true
  · simp [loweredMin, ha]
  · by_cases hb : isNaN b = true
    · simp [loweredMin, hb]
    · have ha' : isNaN a = false := by cases h : isNaN a <;> simp_all
      have hb' : isNaN b = false := by cases h : isNaN b <;> simp_all
      simp only [loweredMin, ha', hb', Bool.or_false]
      cases hab : totalOrderLe a b with
      | true =>
        cases hba : totalOrderLe b a with
        | true => simp [totalOrderLe_antisymm hab hba]
        | false => simp
      | false =>
        have hba : totalOrderLe b a = true := by
          rcases totalOrderLe_total ha' hb' with h | h
          · rw [hab] at h; cases h
          · exact h
        simp [hba]

/-- **Theorem 4 (Exact Commutativity of `ieeeMax`)**:
    `ieeeMax a b = ieeeMax b a` across all signed zeros, finite numbers, ±∞, and NaNs. -/
theorem ieeeMax_comm (a b : IeeeF64) : ieeeMax a b = ieeeMax b a := by
  rw [← loweredMax_eq_ieeeMax, ← loweredMax_eq_ieeeMax]
  by_cases ha : isNaN a = true
  · simp [loweredMax, ha]
  · by_cases hb : isNaN b = true
    · simp [loweredMax, hb]
    · have ha' : isNaN a = false := by cases h : isNaN a <;> simp_all
      have hb' : isNaN b = false := by cases h : isNaN b <;> simp_all
      simp only [loweredMax, ha', hb', Bool.or_false]
      cases hba : totalOrderLe b a with
      | true =>
        cases hab : totalOrderLe a b with
        | true => simp [totalOrderLe_antisymm hab hba]
        | false => simp
      | false =>
        have hab : totalOrderLe a b = true := by
          rcases totalOrderLe_total ha' hb' with h | h
          · exact h
          · rw [hba] at h; cases h
        simp [hab]

/-- **Theorem 5 (Signed-Zero Parity for `ieeeMin` and `ieeeMax`)**:
    Both operand orders of `(-0.0, +0.0)` agree bit-exactly:
    `min(-0.0, +0.0) = min(+0.0, -0.0) = -0.0` and `max(-0.0, +0.0) = max(+0.0, -0.0) = +0.0`. -/
theorem ieee_signed_zero_parity :
    ieeeMin negZero posZero = negZero ∧
    ieeeMin posZero negZero = negZero ∧
    ieeeMin negZero negZero = negZero ∧
    ieeeMin posZero posZero = posZero ∧
    ieeeMax negZero posZero = posZero ∧
    ieeeMax posZero negZero = posZero ∧
    ieeeMax negZero negZero = negZero ∧
    ieeeMax posZero posZero = posZero := by
  decide

/-- **Theorem 6 (Symmetric NaN Propagation Across Both Operand Orders)**:
    If either operand is `NaN`, both `ieeeMin` and `ieeeMax` return `qNaN`
    in both `(a, b)` and `(b, a)` operand orders. -/
theorem ieee_nan_propagates_both_orders (a b : IeeeF64)
    (h : isNaN a = true ∨ isNaN b = true) :
    ieeeMin a b = qNaN ∧ ieeeMin b a = qNaN ∧
    ieeeMax a b = qNaN ∧ ieeeMax b a = qNaN := by
  rw [← loweredMin_eq_ieeeMin, ← loweredMin_eq_ieeeMin,
      ← loweredMax_eq_ieeeMax, ← loweredMax_eq_ieeeMax]
  rcases h with ha | hb
  · simp [loweredMin, loweredMax, ha]
  · simp [loweredMin, loweredMax, hb]

/-- **Theorem 7 (Total-Order Bounds & Selection for `ieeeMin`)**:
    For any non-NaN `a, b`, `ieeeMin a b` is non-NaN, lies at or below both `a` and `b`
    in `totalOrderLe`, and equals either `a` or `b`. -/
theorem ieeeMin_order_sound {a b : IeeeF64} (ha : isNaN a = false) (hb : isNaN b = false) :
    isNaN (ieeeMin a b) = false ∧
    totalOrderLe (ieeeMin a b) a = true ∧
    totalOrderLe (ieeeMin a b) b = true ∧
    (ieeeMin a b = a ∨ ieeeMin a b = b) := by
  rw [← loweredMin_eq_ieeeMin]
  simp only [loweredMin, ha, hb, Bool.or_false]
  cases hab : totalOrderLe a b with
  | true =>
    simp [ha, hab, totalOrderLe_refl ha]
  | false =>
    have hba : totalOrderLe b a = true := by
      rcases totalOrderLe_total ha hb with h | h
      · rw [hab] at h; cases h
      · exact h
    simp [hb, hba, totalOrderLe_refl hb]

/-- **Theorem 8 (Total-Order Bounds & Selection for `ieeeMax`)**:
    For any non-NaN `a, b`, `ieeeMax a b` is non-NaN, lies at or above both `a` and `b`
    in `totalOrderLe`, and equals either `a` or `b`. -/
theorem ieeeMax_order_sound {a b : IeeeF64} (ha : isNaN a = false) (hb : isNaN b = false) :
    isNaN (ieeeMax a b) = false ∧
    totalOrderLe a (ieeeMax a b) = true ∧
    totalOrderLe b (ieeeMax a b) = true ∧
    (ieeeMax a b = a ∨ ieeeMax a b = b) := by
  rw [← loweredMax_eq_ieeeMax]
  simp only [loweredMax, ha, hb, Bool.or_false]
  cases hba : totalOrderLe b a with
  | true =>
    simp [ha, hba, totalOrderLe_refl ha]
  | false =>
    have hab : totalOrderLe a b = true := by
      rcases totalOrderLe_total ha hb with h | h
      · exact h
      · rw [hba] at h; cases h
    simp [hb, hab, totalOrderLe_refl hb]

/-- **Theorem 9 (Idempotence on Non-NaN Values)**:
    `ieeeMin a a = a` and `ieeeMax a a = a` whenever `a` is non-NaN. -/
theorem ieee_min_max_idem {a : IeeeF64} (ha : isNaN a = false) :
    ieeeMin a a = a ∧ ieeeMax a a = a := by
  rw [← loweredMin_eq_ieeeMin, ← loweredMax_eq_ieeeMax]
  simp [loweredMin, loweredMax, ha, totalOrderLe_refl ha]

/-- **Theorem 10 (Associativity of `ieeeMin` and `ieeeMax`)**:
    Both `ieeeMin` and `ieeeMax` are strictly associative across all `IeeeF64` values,
    including mixed signed zeros, finite numbers, infinities, and NaNs. -/
theorem ieeeMin_assoc (a b c : IeeeF64) :
    ieeeMin (ieeeMin a b) c = ieeeMin a (ieeeMin b c) := by
  rw [← loweredMin_eq_ieeeMin, ← loweredMin_eq_ieeeMin,
      ← loweredMin_eq_ieeeMin, ← loweredMin_eq_ieeeMin]
  cases ha : isNaN a with
  | true =>
    rw [loweredMin_nan_left ha, loweredMin_nan_left isNaN_qNaN, loweredMin_nan_left ha]
  | false =>
    cases hb : isNaN b with
    | true =>
      rw [loweredMin_nan_right hb, loweredMin_nan_left isNaN_qNaN,
          loweredMin_nan_left hb, loweredMin_nan_right isNaN_qNaN]
    | false =>
      cases hc : isNaN c with
      | true =>
        rw [loweredMin_nan_right hc, loweredMin_nan_right hc, loweredMin_nan_right isNaN_qNaN]
      | false =>
        cases hab : totalOrderLe a b with
        | true =>
          rw [loweredMin_of_le ha hb hab]
          cases hbc : totalOrderLe b c with
          | true =>
            have hac : totalOrderLe a c = true := totalOrderLe_trans hab hbc
            rw [loweredMin_of_le ha hc hac, loweredMin_of_le hb hc hbc, loweredMin_of_le ha hb hab]
          | false =>
            rw [loweredMin_of_not_le hb hc hbc]
        | false =>
          have hba : totalOrderLe b a = true := by
            rcases totalOrderLe_total ha hb with h | h
            · rw [hab] at h; cases h
            · exact h
          rw [loweredMin_of_not_le ha hb hab]
          cases hbc : totalOrderLe b c with
          | true =>
            rw [loweredMin_of_le hb hc hbc, loweredMin_of_not_le ha hb hab]
          | false =>
            have hcb : totalOrderLe c b = true := by
              rcases totalOrderLe_total hb hc with h | h
              · rw [hbc] at h; cases h
              · exact h
            have hca : totalOrderLe c a = true := totalOrderLe_trans hcb hba
            rw [loweredMin_of_not_le hb hc hbc]
            cases hac : totalOrderLe a c with
            | true =>
              rw [loweredMin_of_le ha hc hac]
              exact (totalOrderLe_antisymm hac hca).symm
            | false =>
              rw [loweredMin_of_not_le ha hc hac]

theorem ieeeMax_assoc (a b c : IeeeF64) :
    ieeeMax (ieeeMax a b) c = ieeeMax a (ieeeMax b c) := by
  rw [← loweredMax_eq_ieeeMax, ← loweredMax_eq_ieeeMax,
      ← loweredMax_eq_ieeeMax, ← loweredMax_eq_ieeeMax]
  cases ha : isNaN a with
  | true =>
    rw [loweredMax_nan_left ha, loweredMax_nan_left isNaN_qNaN, loweredMax_nan_left ha]
  | false =>
    cases hb : isNaN b with
    | true =>
      rw [loweredMax_nan_right hb, loweredMax_nan_left isNaN_qNaN,
          loweredMax_nan_left hb, loweredMax_nan_right isNaN_qNaN]
    | false =>
      cases hc : isNaN c with
      | true =>
        rw [loweredMax_nan_right hc, loweredMax_nan_right hc, loweredMax_nan_right isNaN_qNaN]
      | false =>
        cases hba : totalOrderLe b a with
        | true =>
          rw [loweredMax_of_ge ha hb hba]
          cases hcb : totalOrderLe c b with
          | true =>
            have hca : totalOrderLe c a = true := totalOrderLe_trans hcb hba
            rw [loweredMax_of_ge ha hc hca, loweredMax_of_ge hb hc hcb, loweredMax_of_ge ha hb hba]
          | false =>
            rw [loweredMax_of_not_ge hb hc hcb]
        | false =>
          have hab : totalOrderLe a b = true := by
            rcases totalOrderLe_total ha hb with h | h
            · exact h
            · rw [hba] at h; cases h
          rw [loweredMax_of_not_ge ha hb hba]
          cases hcb : totalOrderLe c b with
          | true =>
            rw [loweredMax_of_ge hb hc hcb, loweredMax_of_not_ge ha hb hba]
          | false =>
            have hbc : totalOrderLe b c = true := by
              rcases totalOrderLe_total hb hc with h | h
              · exact h
              · rw [hcb] at h; cases h
            have hac : totalOrderLe a c = true := totalOrderLe_trans hab hbc
            rw [loweredMax_of_not_ge hb hc hcb]
            cases hca : totalOrderLe c a with
            | true =>
              rw [loweredMax_of_ge ha hc hca]
              exact (totalOrderLe_antisymm hac hca).symm
            | false =>
              rw [loweredMax_of_not_ge ha hc hca]

/-- **Theorem 11 (De Morgan Negation Duality)**:
    Negation reverses `ieeeMin` and `ieeeMax` bit-for-bit, including `-(-0.0) = +0.0`. -/
theorem ieee_neg_min_max_duality (a b : IeeeF64) :
    neg (ieeeMin a b) = ieeeMax (neg a) (neg b) ∧
    neg (ieeeMax a b) = ieeeMin (neg a) (neg b) := by
  constructor
  · cases a with
    | nan _ => cases b <;> rfl
    | inf s1 =>
      cases s1 <;> cases b with
      | nan _ => rfl
      | inf s2 => cases s2 <;> rfl
      | finite s2 m2 => cases s2 <;> rfl
      | zero s2 => cases s2 <;> rfl
    | zero s1 =>
      cases s1 <;> cases b with
      | nan _ => rfl
      | inf s2 => cases s2 <;> rfl
      | finite s2 m2 => cases s2 <;> rfl
      | zero s2 => cases s2 <;> rfl
    | finite s1 m1 =>
      cases b with
      | nan _ => rfl
      | inf s2 => cases s1 <;> cases s2 <;> rfl
      | zero s2 => cases s1 <;> cases s2 <;> rfl
      | finite s2 m2 =>
        cases s1 <;> cases s2
        · simp only [ieeeMin, ieeeMax, neg, F64Sign.flip, ieeeGt, ieeeLt]
          by_cases hlt : m1 < m2 <;> simp [hlt]
        · rfl
        · rfl
        · simp only [ieeeMin, ieeeMax, neg, F64Sign.flip, ieeeGt, ieeeLt]
          by_cases hlt : m2 < m1 <;> simp [hlt]
  · cases a with
    | nan _ => cases b <;> rfl
    | inf s1 =>
      cases s1 <;> cases b with
      | nan _ => rfl
      | inf s2 => cases s2 <;> rfl
      | finite s2 m2 => cases s2 <;> rfl
      | zero s2 => cases s2 <;> rfl
    | zero s1 =>
      cases s1 <;> cases b with
      | nan _ => rfl
      | inf s2 => cases s2 <;> rfl
      | finite s2 m2 => cases s2 <;> rfl
      | zero s2 => cases s2 <;> rfl
    | finite s1 m1 =>
      cases b with
      | nan _ => rfl
      | inf s2 => cases s1 <;> cases s2 <;> rfl
      | zero s2 => cases s1 <;> cases s2 <;> rfl
      | finite s2 m2 =>
        cases s1 <;> cases s2
        · simp only [ieeeMin, ieeeMax, neg, F64Sign.flip, ieeeGt, ieeeLt]
          by_cases hlt : m2 < m1 <;> simp [hlt]
        · rfl
        · rfl
        · simp only [ieeeMin, ieeeMax, neg, F64Sign.flip, ieeeGt, ieeeLt]
          by_cases hlt : m1 < m2 <;> simp [hlt]

/-- **Theorem 12 (Guarded x86-64 Lowering Parity Across Both Operand Orders)**:
    `x64SafeMin` and `x64SafeMax` agree bit-for-bit with `ieeeMin` and `ieeeMax`
    and are commutative across both operand orders. -/
theorem x64SafeMin_eq_ieeeMin (a b : IeeeF64) : x64SafeMin a b = ieeeMin a b := by
  cases a with
  | nan _ => simp [x64SafeMin, ieeeMin, isNaN]
  | inf s1 =>
    cases s1 <;> cases b with
    | nan _ => simp [x64SafeMin, ieeeMin, isNaN]
    | inf s2 => cases s2 <;> rfl
    | finite s2 m2 => cases s2 <;> rfl
    | zero s2 => cases s2 <;> rfl
  | zero s1 =>
    cases s1 <;> cases b with
    | nan _ => simp [x64SafeMin, ieeeMin, isNaN]
    | inf s2 => cases s2 <;> rfl
    | finite s2 m2 => cases s2 <;> rfl
    | zero s2 => cases s2 <;> rfl
  | finite s1 m1 =>
    cases s1 <;> cases b with
    | nan _ => simp [x64SafeMin, ieeeMin, isNaN]
    | inf s2 => cases s2 <;> rfl
    | zero s2 => cases s2 <;> rfl
    | finite s2 m2 =>
      cases s2 <;> simp [x64SafeMin, ieeeMin, naiveMin, isNaN, isZero]

theorem x64SafeMax_eq_ieeeMax (a b : IeeeF64) : x64SafeMax a b = ieeeMax a b := by
  cases a with
  | nan _ => simp [x64SafeMax, ieeeMax, isNaN]
  | inf s1 =>
    cases s1 <;> cases b with
    | nan _ => simp [x64SafeMax, ieeeMax, isNaN]
    | inf s2 => cases s2 <;> rfl
    | finite s2 m2 => cases s2 <;> rfl
    | zero s2 => cases s2 <;> rfl
  | zero s1 =>
    cases s1 <;> cases b with
    | nan _ => simp [x64SafeMax, ieeeMax, isNaN]
    | inf s2 => cases s2 <;> rfl
    | finite s2 m2 => cases s2 <;> rfl
    | zero s2 => cases s2 <;> rfl
  | finite s1 m1 =>
    cases s1 <;> cases b with
    | nan _ => simp [x64SafeMax, ieeeMax, isNaN]
    | inf s2 => cases s2 <;> rfl
    | zero s2 => cases s2 <;> rfl
    | finite s2 m2 =>
      cases s2 <;> simp [x64SafeMax, ieeeMax, naiveMax, isNaN, isZero]

theorem x64Safe_operand_order_parity (a b : IeeeF64) :
    x64SafeMin a b = x64SafeMin b a ∧
    x64SafeMax a b = x64SafeMax b a ∧
    loweredMin a b = loweredMin b a ∧
    loweredMax a b = loweredMax b a := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [x64SafeMin_eq_ieeeMin, x64SafeMin_eq_ieeeMin, ieeeMin_comm]
  · rw [x64SafeMax_eq_ieeeMax, x64SafeMax_eq_ieeeMax, ieeeMax_comm]
  · rw [loweredMin_eq_ieeeMin, loweredMin_eq_ieeeMin, ieeeMin_comm]
  · rw [loweredMax_eq_ieeeMax, loweredMax_eq_ieeeMax, ieeeMax_comm]

/-! ## Section 5: IR Expression-Level Operand-Commutation Soundness -/

/-- Pure `f64` IR expressions supporting variables, constants, negation, `fmin`, and `fmax`. -/
inductive F64Expr where
  | var (id : Nat)
  | lit (v : IeeeF64)
  | fneg (e : F64Expr)
  | fmin (lhs rhs : F64Expr)
  | fmax (lhs rhs : F64Expr)
  deriving Repr, DecidableEq

/-- Evaluate `F64Expr` under environment `ρ` using commutative IEEE-754 semantics. -/
def evalExpr (ρ : Nat → IeeeF64) : F64Expr → IeeeF64
  | .var id => ρ id
  | .lit v => v
  | .fneg e => neg (evalExpr ρ e)
  | .fmin l r => ieeeMin (evalExpr ρ l) (evalExpr ρ r)
  | .fmax l r => ieeeMax (evalExpr ρ l) (evalExpr ρ r)

/-- Evaluate `F64Expr` under environment `ρ` using guarded x86-64 lowered semantics. -/
def evalExprX64 (ρ : Nat → IeeeF64) : F64Expr → IeeeF64
  | .var id => ρ id
  | .lit v => v
  | .fneg e => neg (evalExprX64 ρ e)
  | .fmin l r => x64SafeMin (evalExprX64 ρ l) (evalExprX64 ρ r)
  | .fmax l r => x64SafeMax (evalExprX64 ρ l) (evalExprX64 ρ r)

/-- Recursively swap operand order at every `fmin` and `fmax` node. -/
def swapMinMaxArgs : F64Expr → F64Expr
  | .var id => .var id
  | .lit v => .lit v
  | .fneg e => .fneg (swapMinMaxArgs e)
  | .fmin l r => .fmin (swapMinMaxArgs r) (swapMinMaxArgs l)
  | .fmax l r => .fmax (swapMinMaxArgs r) (swapMinMaxArgs l)

/-- **Theorem 13 (IR Expression Operand-Commutation & Backend Parity Soundness)**:
    Commuting operands of all `fmin`/`fmax` nodes in any `F64Expr` preserves exact
    evaluation semantics, and x86-64 guarded lowering matches the IEEE-754 evaluator. -/
theorem evalExpr_commute_sound (ρ : Nat → IeeeF64) (e : F64Expr) :
    evalExpr ρ (swapMinMaxArgs e) = evalExpr ρ e := by
  induction e with
  | var _ => rfl
  | lit _ => rfl
  | fneg e ih => simp [swapMinMaxArgs, evalExpr, ih]
  | fmin l r ihl ihr =>
    simp [swapMinMaxArgs, evalExpr, ihl, ihr, ieeeMin_comm]
  | fmax l r ihl ihr =>
    simp [swapMinMaxArgs, evalExpr, ihl, ihr, ieeeMax_comm]

theorem evalExprX64_parity (ρ : Nat → IeeeF64) (e : F64Expr) :
    evalExprX64 ρ e = evalExpr ρ e := by
  induction e with
  | var _ => rfl
  | lit _ => rfl
  | fneg e ih => simp [evalExprX64, evalExpr, ih]
  | fmin l r ihl ihr =>
    simp [evalExprX64, evalExpr, ihl, ihr, x64SafeMin_eq_ieeeMin]
  | fmax l r ihl ihr =>
    simp [evalExprX64, evalExpr, ihl, ihr, x64SafeMax_eq_ieeeMax]

/-! ## Section 6: Fail-Closed Negative-Control Counterexample Theorems -/

/-- **Negative Control 1 (Unguarded `minsd` Breaks Signed-Zero Commutativity)**:
    `naiveMin (-0.0) (+0.0) = +0.0` while `naiveMin (+0.0) (-0.0) = -0.0`. -/
theorem neg_ctrl_naive_min_breaks_signed_zero_comm :
    naiveMin negZero posZero = posZero ∧
    naiveMin posZero negZero = negZero ∧
    naiveMin negZero posZero ≠ naiveMin posZero negZero := by
  decide

/-- **Negative Control 2 (Unguarded `maxsd` Breaks Signed-Zero Commutativity)**:
    `naiveMax (-0.0) (+0.0) = +0.0` while `naiveMax (+0.0) (-0.0) = -0.0`. -/
theorem neg_ctrl_naive_max_breaks_signed_zero_comm :
    naiveMax negZero posZero = posZero ∧
    naiveMax posZero negZero = negZero ∧
    naiveMax negZero posZero ≠ naiveMax posZero negZero := by
  decide

/-- **Negative Control 3 (Unguarded `minsd` Drops Left-Operand NaN)**:
    `naiveMin qNaN 1.0 = 1.0` while `naiveMin 1.0 qNaN = qNaN`, breaking both
    NaN propagation and operand-order parity. -/
theorem neg_ctrl_naive_min_drops_left_nan :
    let one := IeeeF64.finite .pos 0
    naiveMin qNaN one = one ∧
    naiveMin one qNaN = qNaN ∧
    naiveMin qNaN one ≠ naiveMin one qNaN := by
  decide

/-- **Negative Control 4 (Unguarded `maxsd` Drops Left-Operand NaN)**:
    `naiveMax qNaN 1.0 = 1.0` while `naiveMax 1.0 qNaN = qNaN`. -/
theorem neg_ctrl_naive_max_drops_left_nan :
    let one := IeeeF64.finite .pos 0
    naiveMax qNaN one = one ∧
    naiveMax one qNaN = qNaN ∧
    naiveMax qNaN one ≠ naiveMax one qNaN := by
  decide

/-- **Negative Control 5 (Unguarded `minsd` Violates IEEE-754 Spec on Signed Zeros)**:
    `naiveMin (-0.0) (+0.0) = +0.0 ≠ -0.0 = ieeeMin (-0.0) (+0.0)`,
    and `signBit` directly observes the wrong zero sign. -/
theorem neg_ctrl_naive_min_violates_ieee_spec :
    naiveMin negZero posZero ≠ ieeeMin negZero posZero ∧
    signBit (naiveMin negZero posZero) = false ∧
    signBit (ieeeMin negZero posZero) = true := by
  decide

/-- **Negative Control 6 (Canonicalizing `-0.0` to `+0.0` Breaks Sign-Bit Preservation)**:
    Any optimization that normalizes `-0.0` to `+0.0` before `ieeeMin` flips the
    observable sign bit of `ieeeMin (-0.0) (+0.0)`. -/
def collapseSignedZero : IeeeF64 → IeeeF64
  | .zero _ => posZero
  | x => x

theorem neg_ctrl_zero_collapse_breaks_sign_bit :
    ieeeMin (collapseSignedZero negZero) (collapseSignedZero posZero) = posZero ∧
    ieeeMin negZero posZero = negZero ∧
    signBit (ieeeMin (collapseSignedZero negZero) (collapseSignedZero posZero)) ≠
      signBit (ieeeMin negZero posZero) := by
  decide

/-! ## Section 7: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`) -/

/--
info: 'ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.loweredMin_eq_ieeeMin' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.loweredMin_eq_ieeeMin

/--
info: 'ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.loweredMax_eq_ieeeMax' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.loweredMax_eq_ieeeMax

/--
info: 'ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.ieeeMin_comm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.ieeeMin_comm

/--
info: 'ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.ieeeMax_comm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.ieeeMax_comm

/--
info: 'ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.ieee_signed_zero_parity' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.ieee_signed_zero_parity

/--
info: 'ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.ieee_nan_propagates_both_orders' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.ieee_nan_propagates_both_orders

/--
info: 'ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.ieeeMin_order_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.ieeeMin_order_sound

/--
info: 'ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.ieeeMax_order_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.ieeeMax_order_sound

/--
info: 'ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.ieeeMin_assoc' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.ieeeMin_assoc

/--
info: 'ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.ieeeMax_assoc' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.ieeeMax_assoc

/--
info: 'ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.ieee_neg_min_max_duality' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.ieee_neg_min_max_duality

/--
info: 'ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.x64Safe_operand_order_parity' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.x64Safe_operand_order_parity

/--
info: 'ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.evalExpr_commute_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.evalExpr_commute_sound

/--
info: 'ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.evalExprX64_parity' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.evalExprX64_parity

/--
info: 'ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.neg_ctrl_naive_min_breaks_signed_zero_comm' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.neg_ctrl_naive_min_breaks_signed_zero_comm

/--
info: 'ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.neg_ctrl_naive_min_drops_left_nan' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.neg_ctrl_naive_min_drops_left_nan

/--
info: 'ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.neg_ctrl_zero_collapse_breaks_sign_bit' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound.neg_ctrl_zero_collapse_breaks_sign_bit

end ZedVerify.CodexT10IeeeSignedZeroMinMaxParitySound
