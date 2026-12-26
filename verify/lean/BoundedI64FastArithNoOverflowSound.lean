/-
  Wave 82 (`w82_lean_02_bounded_i64_arith`) — Zero-Trust Lean 4.36.0 Formal Soundness Proof
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BoundedI64FastArithNoOverflowSound.lean

  Bounded-i64 Fast Arithmetic & BigInt Slow-Path / RC Elision Soundness:
  Formalizes Zed's Stage 1 interval-domain range propagation (`[lo1, hi1] op [lo2, hi2]`)
  for binary arithmetic (`+`, `-`, `*`) and control-flow joins (`select`) over Zed's
  62-bit safe small-int domain `[-BI_SAFE_MAX, +BI_SAFE_MAX]` where
  `BI_SAFE_MAX = 2^62 - 1 = 4611686018427387903` (matching `BI_K[#safe]` in
  `zed/selfhost/stage1_driver/ir_opt_bigint_elim_facts.zed` and `aux_eval_bin_rng` in
  `zed/selfhost/stage1_driver/ir_opt_bigint_elim_aux.zed`).

  Proves with zero trust (`lean --trust=0 -DwarningAsError=true`) that whenever static
  interval propagation certifies `[lo, hi] ⊆ [-BI_SAFE_MAX, +BI_SAFE_MAX]`:
    1. **No 62-bit Small-Int Overflow & No 64-bit `i64` Overflow**: Every concrete
       execution of `+`, `-`, `*` on operands in `[lo1, hi1]` and `[lo2, hi2]` produces
       an exact mathematical integer inside `[-BI_SAFE_MAX, +BI_SAFE_MAX] ⊂ [-2^63, 2^63 - 1]`,
       so hardware two's-complement `i64` arithmetic (`wrapI64`) is bit-for-bit identical
       to exact arbitrary-precision `Int` arithmetic.
    2. **Zero Semantic Divergence on Elision**: Stripping `IR_INT_CHECKED` overflow
       checks, eliding `s1_int_add_slow` / `s1_int_sub_slow` / `s1_int_mul_slow` slow-path
       calls, and eliding `s1_int_drop` (`IR_INT_RC_GUARD`) calls on interval-certified
       values yields bit-identical register values, tags (`.small`), and live BigInt heap
       balance (`liveBigInts`) to the unoptimized checked BigInt + RC reference machine.
    3. **Zero Runtime Overhead on Proven-Bounded Regions**: Every certified instruction
       incurs `overflowChecks = 0`, `slowPathCalls = 0`, `rcGuardChecks = 0`,
       `rcDrops = 0`, and `heapAllocs = 0`.
    4. **Fail-Closed Discipline & Necessary Preconditions**: Whenever an operand is `.top`
       or the interval result exceeds `BI_SAFE_MAX`, the pass fails closed (retaining
       `IR_INT_CHECKED` and `s1_int_drop`). Four constructive negative-control
       counterexamples prove that dropping any precondition causes silent wraparound
       divergence or a live BigInt memory leak.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/BoundedI64FastArithNoOverflowSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/BoundedI64FastArithNoOverflowSound.lean
-/

namespace ZedVerify.BoundedI64FastArithNoOverflowSound

/-! ## Section 1: 62-Bit Small-Int Bounds & Signed 64-Bit Two's-Complement Model -/

/-- Maximum safe 62-bit small-int magnitude: `2^62 - 1` (`BI_K[#safe]` in Stage 1). -/
def SMALL_I62_MAX : Int := 4611686018427387903

/-- Symmetric minimum safe 62-bit small-int value: `-(2^62 - 1)` (`0 - BI_K[#safe]`). -/
def SMALL_I62_MIN : Int := -4611686018427387903

/-- Minimum signed 64-bit two's-complement integer: `-2^63`. -/
def I64_MIN : Int := -9223372036854775808

/-- Maximum signed 64-bit two's-complement integer: `2^63 - 1`. -/
def I64_MAX : Int := 9223372036854775807

/-- Unsigned 64-bit modulus: `2^64`. -/
def I64_MOD : Int := 18446744073709551616

theorem small_i62_max_eq_pow : SMALL_I62_MAX = (2 ^ 62 : Int) - 1 := by decide
theorem small_i62_min_eq_neg_max : SMALL_I62_MIN = -SMALL_I62_MAX := by decide
theorem i64_min_eq_pow : I64_MIN = -(2 ^ 63 : Int) := by decide
theorem i64_max_eq_pow : I64_MAX = (2 ^ 63 : Int) - 1 := by decide
theorem i64_mod_eq_pow : I64_MOD = (2 ^ 64 : Int) := by decide

/-- Membership predicate for Zed's safe 62-bit small-int range `[-BI_SAFE_MAX, +BI_SAFE_MAX]`. -/
def inSafeI62 (x : Int) : Prop :=
  SMALL_I62_MIN ≤ x ∧ x ≤ SMALL_I62_MAX

/-- Decidable Boolean check matching `in_safe_i62(lo, hi)` in `ir_opt_bigint_elim_facts.zed`. -/
def inSafeI62IntervalBool (lo hi : Int) : Bool :=
  decide (lo ≤ hi ∧ SMALL_I62_MIN ≤ lo ∧ hi ≤ SMALL_I62_MAX)

/-- Decidable single-value check for safe 62-bit small-int membership. -/
def inSafeI62Bool (x : Int) : Bool :=
  inSafeI62IntervalBool x x

/-- Membership predicate for signed 64-bit two's-complement integers `[-2^63, 2^63 - 1]`. -/
def inI64 (x : Int) : Prop :=
  I64_MIN ≤ x ∧ x ≤ I64_MAX

/-- Exact signed 64-bit two's-complement wraparound function `Z → [-2^63, 2^63 - 1]`. -/
def wrapI64 (x : Int) : Int :=
  ((x - I64_MIN) % I64_MOD) + I64_MIN

theorem inSafeI62IntervalBool_eq_true_iff (lo hi : Int) :
    inSafeI62IntervalBool lo hi = true ↔
      (lo ≤ hi ∧ SMALL_I62_MIN ≤ lo ∧ hi ≤ SMALL_I62_MAX) := by
  unfold inSafeI62IntervalBool
  exact decide_eq_true_iff

theorem inSafeI62Bool_eq_true_iff (x : Int) :
    inSafeI62Bool x = true ↔ inSafeI62 x := by
  unfold inSafeI62Bool inSafeI62
  rw [inSafeI62IntervalBool_eq_true_iff]
  constructor
  · intro ⟨_, hlo, hhi⟩; exact ⟨hlo, hhi⟩
  · intro ⟨hlo, hhi⟩; exact ⟨Int.le_refl x, hlo, hhi⟩

theorem inSafeI62_implies_inI64 {x : Int} (h : inSafeI62 x) : inI64 x := by
  unfold inSafeI62 SMALL_I62_MIN SMALL_I62_MAX at h
  unfold inI64 I64_MIN I64_MAX
  omega

/-- Any value in `[-2^63, 2^63 - 1]` is fixed by signed 64-bit two's-complement wraparound. -/
theorem wrapI64_id_of_inI64 {x : Int} (h : inI64 x) : wrapI64 x = x := by
  unfold inI64 I64_MIN I64_MAX at h
  unfold wrapI64 I64_MIN I64_MOD
  have h0 : 0 ≤ x - -9223372036854775808 := by omega
  have h1 : x - -9223372036854775808 < 18446744073709551616 := by omega
  rw [Int.emod_eq_of_lt h0 h1]
  omega

/-- Every 62-bit safe small-int is fixed by `wrapI64`. -/
theorem wrapI64_id_of_inSafeI62 {x : Int} (h : inSafeI62 x) : wrapI64 x = x :=
  wrapI64_id_of_inI64 (inSafeI62_implies_inI64 h)

/-- Single-step addition headroom: sum of two safe 62-bit ints never overflows `i64`. -/
theorem add_headroom_inI64 {a b : Int} (ha : inSafeI62 a) (hb : inSafeI62 b) :
    inI64 (a + b) := by
  unfold inSafeI62 SMALL_I62_MIN SMALL_I62_MAX at ha hb
  unfold inI64 I64_MIN I64_MAX
  omega

/-- Single-step subtraction headroom: difference of two safe 62-bit ints never overflows `i64`. -/
theorem sub_headroom_inI64 {a b : Int} (ha : inSafeI62 a) (hb : inSafeI62 b) :
    inI64 (a - b) := by
  unfold inSafeI62 SMALL_I62_MIN SMALL_I62_MAX at ha hb
  unfold inI64 I64_MIN I64_MAX
  omega

/-! ## Section 2: Interval Abstract Domain & Soundness for `+`, `-`, `*` -/

/-- Binary arithmetic operators subject to bounded-`i64` fast-path lowering. -/
inductive ArithOp where
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

/-- Exact arbitrary-precision mathematical semantics of `ArithOp`. -/
def evalExact (op : ArithOp) (x y : Int) : Int :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y

/-- Raw hardware `i64` wrapping semantics of `ArithOp`. -/
def evalRawI64 (op : ArithOp) (x y : Int) : Int :=
  wrapI64 (evalExact op x y)

/-- Closed integer interval `[lo, hi]`. -/
structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Abstract value in the Stage 1 bounded-`i62` interval lattice. -/
inductive AbsVal where
  | interval (iv : Interval)
  | top
  deriving DecidableEq, Repr

/-- Concretization relation `γ : AbsVal → Set Int`.
    An `.interval ⟨lo, hi⟩` certifies both `lo ≤ v ≤ hi` AND that the entire interval
    lies inside Zed's safe 62-bit small-int window `[-BI_SAFE_MAX, +BI_SAFE_MAX]`. -/
def AbsVal.contains (a : AbsVal) (v : Int) : Prop :=
  match a with
  | .interval iv =>
      iv.lo ≤ v ∧ v ≤ iv.hi ∧ SMALL_I62_MIN ≤ iv.lo ∧ iv.hi ≤ SMALL_I62_MAX
  | .top => True

/-- Every value contained in an `.interval` abstract value is a safe 62-bit small-int. -/
theorem AbsVal.interval_contains_inSafeI62 {iv : Interval} {v : Int}
    (h : (AbsVal.interval iv).contains v) : inSafeI62 v := by
  rcases h with ⟨hlo, hhi, hsmin, hsmax⟩
  exact ⟨Int.le_trans hsmin hlo, Int.le_trans hhi hsmax⟩

/-- Exact singleton interval abstraction for a constant `k`. -/
def absConst (k : Int) : AbsVal :=
  if inSafeI62Bool k then .interval ⟨k, k⟩ else .top

theorem absConst_sound (k : Int) : (absConst k).contains k := by
  unfold absConst
  cases hk : inSafeI62Bool k with
  | false => trivial
  | true =>
    have hsafe : inSafeI62 k := (inSafeI62Bool_eq_true_iff k).mp hk
    exact ⟨Int.le_refl k, Int.le_refl k, hsafe.1, hsafe.2⟩

/-- Abstract join (hull) for `select` / CFG merge points. -/
def AbsVal.join (a b : AbsVal) : AbsVal :=
  match a, b with
  | .interval i1, .interval i2 =>
      let lo := min i1.lo i2.lo
      let hi := max i1.hi i2.hi
      if inSafeI62IntervalBool lo hi then .interval ⟨lo, hi⟩ else .top
  | _, _ => .top

theorem AbsVal.join_sound_left {a b : AbsVal} {v : Int} (h : a.contains v) :
    (a.join b).contains v := by
  cases a with
  | top =>
    cases b <;> trivial
  | interval i1 =>
    cases b with
    | top => trivial
    | interval i2 =>
      simp only [AbsVal.join]
      split
      · rename_i hok
        have hb := (inSafeI62IntervalBool_eq_true_iff _ _).mp hok
        rcases h with ⟨hlo, hhi, _, _⟩
        refine ⟨Int.le_trans (Int.min_le_left i1.lo i2.lo) hlo,
                Int.le_trans hhi (Int.le_max_left i1.hi i2.hi), hb.2.1, hb.2.2⟩
      · trivial

theorem AbsVal.join_sound_right {a b : AbsVal} {v : Int} (h : b.contains v) :
    (a.join b).contains v := by
  cases a with
  | top =>
    cases b <;> trivial
  | interval i1 =>
    cases b with
    | top => trivial
    | interval i2 =>
      simp only [AbsVal.join]
      split
      · rename_i hok
        have hb := (inSafeI62IntervalBool_eq_true_iff _ _).mp hok
        rcases h with ⟨hlo, hhi, _, _⟩
        refine ⟨Int.le_trans (Int.min_le_right i1.lo i2.lo) hlo,
                Int.le_trans hhi (Int.le_max_right i1.hi i2.hi), hb.2.1, hb.2.2⟩
      · trivial

/-- Interval addition transfer: `[lo1, hi1] + [lo2, hi2] = [lo1 + lo2, hi1 + hi2]`,
    failing closed to `.top` if the sum interval exceeds `[-BI_SAFE_MAX, +BI_SAFE_MAX]`. -/
def evalAddInterval (i1 i2 : Interval) : AbsVal :=
  let lo := i1.lo + i2.lo
  let hi := i1.hi + i2.hi
  if inSafeI62IntervalBool lo hi then .interval ⟨lo, hi⟩ else .top

/-- Interval subtraction transfer: `[lo1, hi1] - [lo2, hi2] = [lo1 - hi2, hi1 - lo2]`,
    failing closed to `.top` if the difference interval exceeds `[-BI_SAFE_MAX, +BI_SAFE_MAX]`. -/
def evalSubInterval (i1 i2 : Interval) : AbsVal :=
  let lo := i1.lo - i2.hi
  let hi := i1.hi - i2.lo
  if inSafeI62IntervalBool lo hi then .interval ⟨lo, hi⟩ else .top

/-- Signed integer absolute value helper (total on `Int`). -/
def intAbs (x : Int) : Int :=
  if x < 0 then -x else x

/-- Interval multiplication transfer matching `aux_eval_bin_rng` in
    `zed/selfhost/stage1_driver/ir_opt_bigint_elim_aux.zed`:
    guards product magnitude via `ma == 0 || mb == 0 || ma ≤ BI_SAFE_MAX / mb`,
    then computes the exact 4-corner hull `[min(p0,p1,p2,p3), max(p0,p1,p2,p3)]`
    and verifies `in_safe_i62(lo, hi)`. -/
def evalMulInterval (i1 i2 : Interval) : AbsVal :=
  let ma := max (intAbs i1.lo) (intAbs i1.hi)
  let mb := max (intAbs i2.lo) (intAbs i2.hi)
  if ma == 0 || mb == 0 then
    .interval ⟨0, 0⟩
  else if ma ≤ SMALL_I62_MAX / mb then
    let p0 := i1.lo * i2.lo
    let p1 := i1.lo * i2.hi
    let p2 := i1.hi * i2.lo
    let p3 := i1.hi * i2.hi
    let lo := min (min p0 p1) (min p2 p3)
    let hi := max (max p0 p1) (max p2 p3)
    if inSafeI62IntervalBool lo hi then .interval ⟨lo, hi⟩ else .top
  else
    .top

/-- Unified binary interval transfer function for `+`, `-`, `*`. -/
def evalBinAbs (op : ArithOp) (a b : AbsVal) : AbsVal :=
  match a, b with
  | .interval i1, .interval i2 =>
      match op with
      | .add => evalAddInterval i1 i2
      | .sub => evalSubInterval i1 i2
      | .mul => evalMulInterval i1 i2
  | _, _ => .top

/-- Soundness of interval addition `[lo1, hi1] + [lo2, hi2]`. -/
theorem evalAddInterval_sound {i1 i2 : Interval} {x y : Int}
    (hx : (AbsVal.interval i1).contains x)
    (hy : (AbsVal.interval i2).contains y) :
    (evalAddInterval i1 i2).contains (x + y) := by
  unfold evalAddInterval
  dsimp only
  split
  · rename_i hok
    have hb := (inSafeI62IntervalBool_eq_true_iff _ _).mp hok
    rcases hx with ⟨hxlo, hxhi, _, _⟩
    rcases hy with ⟨hylo, hyhi, _, _⟩
    exact ⟨Int.add_le_add hxlo hylo, Int.add_le_add hxhi hyhi, hb.2.1, hb.2.2⟩
  · trivial

/-- Soundness of interval subtraction `[lo1, hi1] - [lo2, hi2]`. -/
theorem evalSubInterval_sound {i1 i2 : Interval} {x y : Int}
    (hx : (AbsVal.interval i1).contains x)
    (hy : (AbsVal.interval i2).contains y) :
    (evalSubInterval i1 i2).contains (x - y) := by
  unfold evalSubInterval
  dsimp only
  split
  · rename_i hok
    have hb := (inSafeI62IntervalBool_eq_true_iff _ _).mp hok
    rcases hx with ⟨hxlo, hxhi, _, _⟩
    rcases hy with ⟨hylo, hyhi, _, _⟩
    dsimp only [AbsVal.contains]
    exact ⟨by omega, by omega, hb.2.1, hb.2.2⟩
  · trivial

/-- Helper: `intAbs x = 0 → x = 0`. -/
private theorem eq_zero_of_intAbs_eq_zero {x : Int} (h : intAbs x = 0) : x = 0 := by
  unfold intAbs at h
  split at h <;> omega

/-- Helper: if `max (intAbs lo) (intAbs hi) = 0` and `lo ≤ x ≤ hi`, then `x = 0`. -/
private theorem eq_zero_of_interval_max_abs_zero {lo hi x : Int}
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hmax : max (intAbs lo) (intAbs hi) = 0) : x = 0 := by
  have h1 : 0 ≤ intAbs lo := by unfold intAbs; split <;> omega
  have h2 : 0 ≤ intAbs hi := by unfold intAbs; split <;> omega
  have hlo0 : intAbs lo = 0 := by
    have hle : intAbs lo ≤ max (intAbs lo) (intAbs hi) := Int.le_max_left _ _
    omega
  have hhi0 : intAbs hi = 0 := by
    have hle : intAbs hi ≤ max (intAbs lo) (intAbs hi) := Int.le_max_right _ _
    omega
  have hl := eq_zero_of_intAbs_eq_zero hlo0
  have hh := eq_zero_of_intAbs_eq_zero hhi0
  omega

/-- Helper: multiplying an inequality by a non-positive integer reverses direction. -/
private theorem mul_le_mul_of_nonpos_right {a b c : Int} (hab : a ≤ b) (hc : c ≤ 0) :
    b * c ≤ a * c := by
  have hnc : 0 ≤ -c := by omega
  have hmul : a * (-c) ≤ b * (-c) := Int.mul_le_mul_of_nonneg_right hab hnc
  have h1 : a * (-c) = -(a * c) := Int.mul_neg a c
  have h2 : b * (-c) = -(b * c) := Int.mul_neg b c
  omega

/-- Helper: for any fixed `y` and `lo ≤ x ≤ hi`, `x * y` lies between `lo * y` and `hi * y`. -/
private theorem mul_between_fixed_right (lo hi x y : Int) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    min (lo * y) (hi * y) ≤ x * y ∧ x * y ≤ max (lo * y) (hi * y) := by
  by_cases hy : 0 ≤ y
  · have h1 : lo * y ≤ x * y := Int.mul_le_mul_of_nonneg_right hlo hy
    have h2 : x * y ≤ hi * y := Int.mul_le_mul_of_nonneg_right hhi hy
    exact ⟨Int.le_trans (Int.min_le_left _ _) h1, Int.le_trans h2 (Int.le_max_right _ _)⟩
  · have hy' : y ≤ 0 := by omega
    have h1 : hi * y ≤ x * y := mul_le_mul_of_nonpos_right hhi hy'
    have h2 : x * y ≤ lo * y := mul_le_mul_of_nonpos_right hlo hy'
    exact ⟨Int.le_trans (Int.min_le_right _ _) h1, Int.le_trans h2 (Int.le_max_left _ _)⟩

/-- Helper: for any fixed `x` and `lo ≤ y ≤ hi`, `x * y` lies between `x * lo` and `x * hi`. -/
private theorem mul_between_fixed_left (x lo hi y : Int) (hlo : lo ≤ y) (hhi : y ≤ hi) :
    min (x * lo) (x * hi) ≤ x * y ∧ x * y ≤ max (x * lo) (x * hi) := by
  have h := mul_between_fixed_right lo hi y x hlo hhi
  rw [Int.mul_comm lo x, Int.mul_comm hi x, Int.mul_comm y x] at h
  exact h

/-- Bilinear 4-corner bound for integer multiplication over `[lo1, hi1] × [lo2, hi2]`. -/
theorem mul_four_corner_bounds {lo1 hi1 lo2 hi2 x y : Int}
    (hxlo : lo1 ≤ x) (hxhi : x ≤ hi1) (hylo : lo2 ≤ y) (hyhi : y ≤ hi2) :
    min (min (lo1 * lo2) (lo1 * hi2)) (min (hi1 * lo2) (hi1 * hi2)) ≤ x * y ∧
    x * y ≤ max (max (lo1 * lo2) (lo1 * hi2)) (max (hi1 * lo2) (hi1 * hi2)) := by
  have hyb := mul_between_fixed_left x lo2 hi2 y hylo hyhi
  have hlo2 := mul_between_fixed_right lo1 hi1 x lo2 hxlo hxhi
  have hhi2 := mul_between_fixed_right lo1 hi1 x hi2 hxlo hxhi
  constructor
  · have hmin_lo2 : min (min (lo1 * lo2) (lo1 * hi2)) (min (hi1 * lo2) (hi1 * hi2)) ≤ x * lo2 := by
      have h1 : min (min (lo1 * lo2) (lo1 * hi2)) (min (hi1 * lo2) (hi1 * hi2)) ≤ lo1 * lo2 :=
        Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _)
      have h2 : min (min (lo1 * lo2) (lo1 * hi2)) (min (hi1 * lo2) (hi1 * hi2)) ≤ hi1 * lo2 :=
        Int.le_trans (Int.min_le_right _ _) (Int.min_le_left _ _)
      exact Int.le_trans (Int.le_min.mpr ⟨h1, h2⟩) hlo2.1
    have hmin_hi2 : min (min (lo1 * lo2) (lo1 * hi2)) (min (hi1 * lo2) (hi1 * hi2)) ≤ x * hi2 := by
      have h1 : min (min (lo1 * lo2) (lo1 * hi2)) (min (hi1 * lo2) (hi1 * hi2)) ≤ lo1 * hi2 :=
        Int.le_trans (Int.min_le_left _ _) (Int.min_le_right _ _)
      have h2 : min (min (lo1 * lo2) (lo1 * hi2)) (min (hi1 * lo2) (hi1 * hi2)) ≤ hi1 * hi2 :=
        Int.le_trans (Int.min_le_right _ _) (Int.min_le_right _ _)
      exact Int.le_trans (Int.le_min.mpr ⟨h1, h2⟩) hhi2.1
    exact Int.le_trans (Int.le_min.mpr ⟨hmin_lo2, hmin_hi2⟩) hyb.1
  · have hmax_lo2 : x * lo2 ≤ max (max (lo1 * lo2) (lo1 * hi2)) (max (hi1 * lo2) (hi1 * hi2)) := by
      have h1 : lo1 * lo2 ≤ max (max (lo1 * lo2) (lo1 * hi2)) (max (hi1 * lo2) (hi1 * hi2)) :=
        Int.le_trans (Int.le_max_left _ _) (Int.le_max_left _ _)
      have h2 : hi1 * lo2 ≤ max (max (lo1 * lo2) (lo1 * hi2)) (max (hi1 * lo2) (hi1 * hi2)) :=
        Int.le_trans (Int.le_max_left _ _) (Int.le_max_right _ _)
      exact Int.le_trans hlo2.2 (Int.max_le.mpr ⟨h1, h2⟩)
    have hmax_hi2 : x * hi2 ≤ max (max (lo1 * lo2) (lo1 * hi2)) (max (hi1 * lo2) (hi1 * hi2)) := by
      have h1 : lo1 * hi2 ≤ max (max (lo1 * lo2) (lo1 * hi2)) (max (hi1 * lo2) (hi1 * hi2)) :=
        Int.le_trans (Int.le_max_right _ _) (Int.le_max_left _ _)
      have h2 : hi1 * hi2 ≤ max (max (lo1 * lo2) (lo1 * hi2)) (max (hi1 * lo2) (hi1 * hi2)) :=
        Int.le_trans (Int.le_max_right _ _) (Int.le_max_right _ _)
      exact Int.le_trans hhi2.2 (Int.max_le.mpr ⟨h1, h2⟩)
    exact Int.le_trans hyb.2 (Int.max_le.mpr ⟨hmax_lo2, hmax_hi2⟩)

/-- Soundness of interval multiplication `[lo1, hi1] * [lo2, hi2]`. -/
theorem evalMulInterval_sound {i1 i2 : Interval} {x y : Int}
    (hx : (AbsVal.interval i1).contains x)
    (hy : (AbsVal.interval i2).contains y) :
    (evalMulInterval i1 i2).contains (x * y) := by
  rcases hx with ⟨hxlo, hxhi, _, _⟩
  rcases hy with ⟨hylo, hyhi, _, _⟩
  unfold evalMulInterval
  dsimp only
  split
  · rename_i hzero
    have hprod0 : x * y = 0 := by
      cases Bool.or_eq_true_iff.mp hzero with
      | inl hma =>
        have hma0 : max (intAbs i1.lo) (intAbs i1.hi) = 0 := beq_iff_eq.mp hma
        have hx0 := eq_zero_of_interval_max_abs_zero hxlo hxhi hma0
        simp [hx0]
      | inr hmb =>
        have hmb0 : max (intAbs i2.lo) (intAbs i2.hi) = 0 := beq_iff_eq.mp hmb
        have hy0 := eq_zero_of_interval_max_abs_zero hylo hyhi hmb0
        simp [hy0]
    rw [hprod0]
    exact ⟨Int.le_refl 0, Int.le_refl 0, by decide, by decide⟩
  · split
    · split
      · rename_i hok
        have hb := (inSafeI62IntervalBool_eq_true_iff _ _).mp hok
        have h4 := mul_four_corner_bounds hxlo hxhi hylo hyhi
        exact ⟨h4.1, h4.2, hb.2.1, hb.2.2⟩
      · trivial
    · trivial

/-- Unified soundness of interval-domain propagation for `+`, `-`, and `*`. -/
theorem evalBinAbs_sound (op : ArithOp) {a b : AbsVal} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) :
    (evalBinAbs op a b).contains (evalExact op x y) := by
  cases a with
  | top => cases b <;> trivial
  | interval i1 =>
    cases b with
    | top => trivial
    | interval i2 =>
      cases op with
      | add => exact evalAddInterval_sound hx hy
      | sub => exact evalSubInterval_sound hx hy
      | mul => exact evalMulInterval_sound hx hy

/-- Key No-Overflow Corollary: whenever `evalBinAbs op a b = .interval iv`,
    (1) the exact result never overflows 62-bit small-int,
    (2) the exact result never overflows 64-bit `i64`, and
    (3) raw hardware `i64` arithmetic equals exact mathematical `Int` arithmetic. -/
theorem evalBinAbs_interval_no_overflow (op : ArithOp) {a b : AbsVal} {iv : Interval}
    {x y : Int} (hx : a.contains x) (hy : b.contains y)
    (heval : evalBinAbs op a b = .interval iv) :
    inSafeI62 (evalExact op x y) ∧
    inI64 (evalExact op x y) ∧
    evalRawI64 op x y = evalExact op x y := by
  have hcont : (AbsVal.interval iv).contains (evalExact op x y) := by
    rw [← heval]
    exact evalBinAbs_sound op hx hy
  have hsafe : inSafeI62 (evalExact op x y) := AbsVal.interval_contains_inSafeI62 hcont
  have hi64 : inI64 (evalExact op x y) := inSafeI62_implies_inI64 hsafe
  exact ⟨hsafe, hi64, wrapI64_id_of_inI64 hi64⟩

/-- Whenever `evalBinAbs op a b = .interval iv`, both input abstract values must be intervals. -/
theorem evalBinAbs_interval_inputs {op : ArithOp} {a b : AbsVal} {iv : Interval}
    (heval : evalBinAbs op a b = .interval iv) :
    ∃ i1 i2, a = .interval i1 ∧ b = .interval i2 := by
  cases a with
  | top => simp [evalBinAbs] at heval
  | interval i1 =>
    cases b with
    | top => simp [evalBinAbs] at heval
    | interval i2 => exact ⟨i1, i2, rfl, rfl⟩

/-! ## Section 3: Concrete IR, Tagged BigInt + RC Machine, and Selective Elision Pass -/

/-- Runtime representation tag for Zed arbitrary-precision `int`:
    `.small` = inline 62-bit small-int (no heap allocation, no RC);
    `.bigint` = heap-allocated BigInt (requires `s1_int_drop`). -/
inductive ValTag where
  | small
  | bigint
  deriving DecidableEq, Repr

/-- Runtime integer value pairing exact mathematical payload with its representation tag. -/
structure TaggedInt where
  val : Int
  tag : ValTag
  deriving DecidableEq, Repr

/-- Canonical tagged-int encoding: values in `[-BI_SAFE_MAX, +BI_SAFE_MAX]` stay `.small`,
    while out-of-range values promote to heap-allocated `.bigint`. -/
def encodeTaggedInt (n : Int) : TaggedInt :=
  if inSafeI62Bool n then ⟨n, .small⟩ else ⟨n, .bigint⟩

theorem encodeTaggedInt_of_inSafeI62 {n : Int} (h : inSafeI62 n) :
    encodeTaggedInt n = ⟨n, .small⟩ := by
  unfold encodeTaggedInt
  have hb : inSafeI62Bool n = true := (inSafeI62Bool_eq_true_iff n).mpr h
  simp [hb]

/-- SSA-style Stage 1 IR instructions modeling checked arithmetic, `select`, and `s1_int_drop`. -/
inductive Instr where
  | constI64 (dst : Nat) (k : Int)
  | arith (dst : Nat) (op : ArithOp) (lhs rhs : Nat) (checked : Bool)
  | select (dst : Nat) (cond lhs rhs : Nat)
  | intDrop (src : Nat) (elided : Bool)
  deriving DecidableEq, Repr

/-- A linear program / basic block sequence of Stage 1 IR instructions. -/
abbrev Prog := List Instr

/-- Abstract register environment mapping virtual register IDs to `AbsVal`. -/
abbrev AbsEnv := Nat → AbsVal

/-- Update an abstract register environment at `dst`. -/
def AbsEnv.set (e : AbsEnv) (dst : Nat) (v : AbsVal) : AbsEnv :=
  fun r => if r = dst then v else e r

/-- Concrete register file mapping virtual register IDs to `TaggedInt`. -/
abbrev RegFile := Nat → TaggedInt

/-- Update a concrete register file at `dst`. -/
def RegFile.set (regs : RegFile) (dst : Nat) (v : TaggedInt) : RegFile :=
  fun r => if r = dst then v else regs r

/-- Runtime cost & memory-accounting metrics for comparing checked vs. elided execution. -/
structure CostMetrics where
  overflowChecks : Nat := 0
  slowPathCalls : Nat := 0
  rcGuardChecks : Nat := 0
  rcDrops : Nat := 0
  heapAllocs : Nat := 0
  heapFrees : Nat := 0
  deriving DecidableEq, Repr

/-- Concrete machine state: register file, live heap BigInt count, and cost counters. -/
structure MachineState where
  regs : RegFile
  liveBigInts : Int := 0
  cost : CostMetrics := {}

/-- Execute a single IR instruction on `MachineState`.
    - `arith dst op lhs rhs true` (`IR_INT_CHECKED`): checks both operands' tags and whether
      the result fits in `[-BI_SAFE_MAX, +BI_SAFE_MAX]`. If both operands are `.small` and
      the result fits, takes the fast branch (1 overflow check, 0 slow calls); otherwise
      calls `s1_int_{add,sub,mul}_slow` (1 slow call, 1 heap alloc if result is `.bigint`).
    - `arith dst op lhs rhs false` (elided fast `i64`): executes raw `evalRawI64 op a.val b.val`,
      writes `.small` directly with 0 overflow checks, 0 slow calls, 0 heap allocs.
    - `intDrop src false` (`s1_int_drop` with `IR_INT_RC_GUARD`): checks tag (1 RC guard check);
      if `.bigint`, decrements `liveBigInts` and increments `rcDrops` & `heapFrees`.
    - `intDrop src true` (elided `s1_int_drop`): complete no-op (0 cost, 0 heap change). -/
def execInstr (st : MachineState) (ins : Instr) : MachineState :=
  match ins with
  | .constI64 dst k =>
      let tv := encodeTaggedInt k
      let allocs := if tv.tag == .bigint then 1 else 0
      let liveDelta : Int := if tv.tag == .bigint then 1 else 0
      { regs := st.regs.set dst tv
        liveBigInts := st.liveBigInts + liveDelta
        cost := { st.cost with heapAllocs := st.cost.heapAllocs + allocs } }
  | .arith dst op lhs rhs checked =>
      let a := st.regs lhs
      let b := st.regs rhs
      if checked then
        let exact := evalExact op a.val b.val
        let fitsSmall := inSafeI62Bool exact
        if a.tag == .small && b.tag == .small && fitsSmall then
          { regs := st.regs.set dst ⟨exact, .small⟩
            liveBigInts := st.liveBigInts
            cost := { st.cost with overflowChecks := st.cost.overflowChecks + 1 } }
        else
          let tv := encodeTaggedInt exact
          let allocs := if tv.tag == .bigint then 1 else 0
          let liveDelta : Int := if tv.tag == .bigint then 1 else 0
          { regs := st.regs.set dst tv
            liveBigInts := st.liveBigInts + liveDelta
            cost := { st.cost with
              overflowChecks := st.cost.overflowChecks + 1
              slowPathCalls := st.cost.slowPathCalls + 1
              heapAllocs := st.cost.heapAllocs + allocs } }
      else
        let raw := evalRawI64 op a.val b.val
        { regs := st.regs.set dst ⟨raw, .small⟩
          liveBigInts := st.liveBigInts
          cost := st.cost }
  | .select dst cond lhs rhs =>
      let cv := st.regs cond
      let chosen := if cv.val != 0 then st.regs lhs else st.regs rhs
      { regs := st.regs.set dst chosen
        liveBigInts := st.liveBigInts
        cost := st.cost }
  | .intDrop src elided =>
      if elided then
        st
      else
        let sv := st.regs src
        if sv.tag == .bigint then
          { regs := st.regs
            liveBigInts := st.liveBigInts - 1
            cost := { st.cost with
              rcGuardChecks := st.cost.rcGuardChecks + 1
              rcDrops := st.cost.rcDrops + 1
              heapFrees := st.cost.heapFrees + 1 } }
        else
          { regs := st.regs
            liveBigInts := st.liveBigInts
            cost := { st.cost with rcGuardChecks := st.cost.rcGuardChecks + 1 } }

/-- Multi-step execution of a program `Prog`. -/
def execProg (st : MachineState) (p : Prog) : MachineState :=
  match p with
  | [] => st
  | ins :: rest => execProg (execInstr st ins) rest

/-- Abstract transfer function for a single instruction. -/
def analyzeInstr (ae : AbsEnv) (ins : Instr) : AbsEnv :=
  match ins with
  | .constI64 dst k => ae.set dst (absConst k)
  | .arith dst op lhs rhs _ => ae.set dst (evalBinAbs op (ae lhs) (ae rhs))
  | .select dst _ lhs rhs => ae.set dst ((ae lhs).join (ae rhs))
  | .intDrop _ _ => ae

/-- Predicate: `a` is a statically certified safe 62-bit small-int interval. -/
def AbsVal.isInterval (a : AbsVal) : Bool :=
  match a with
  | .interval _ => true
  | .top => false

/-- Fail-closed selective elision for a single instruction:
    - Strips `checked := false` on `arith` iff `evalBinAbs op (ae lhs) (ae rhs)` is `.interval _`.
    - Elides `intDrop` (`elided := true`) iff `ae src` is `.interval _`.
    - Leaves all uncertified instructions fail-closed (`checked` / `elided` unchanged). -/
def optimizeInstr (ae : AbsEnv) (ins : Instr) : Instr :=
  match ins with
  | .constI64 dst k => .constI64 dst k
  | .arith dst op lhs rhs checked =>
      if checked && (evalBinAbs op (ae lhs) (ae rhs)).isInterval then
        .arith dst op lhs rhs false
      else
        .arith dst op lhs rhs checked
  | .select dst cond lhs rhs => .select dst cond lhs rhs
  | .intDrop src elided =>
      if !elided && (ae src).isInterval then
        .intDrop src true
      else
        .intDrop src elided

/-- Forward pass combining interval propagation and fail-closed selective elision. -/
def optimizeProg (ae : AbsEnv) (p : Prog) : Prog :=
  match p with
  | [] => []
  | ins :: rest =>
      let ins' := optimizeInstr ae ins
      let ae' := analyzeInstr ae ins
      ins' :: optimizeProg ae' rest

/-- Predicate characterizing a program where every instruction is certified safe-bounded
    under the forward interval analysis from `ae`. -/
def allCertifiedBounded (ae : AbsEnv) (p : Prog) : Prop :=
  match p with
  | [] => True
  | ins :: rest =>
      (match ins with
       | .constI64 _ k => inSafeI62 k
       | .arith _ op lhs rhs _ => (evalBinAbs op (ae lhs) (ae rhs)).isInterval = true
       | .select _ _ _ _ => True
       | .intDrop src _ => (ae src).isInterval = true) ∧
      allCertifiedBounded (analyzeInstr ae ins) rest

/-! ## Section 4: Environment Soundness, Exact Bisimulation, and Zero-Overhead Theorems -/

/-- Soundness invariant linking an abstract environment `ae` and concrete register file `regs`:
    whenever `ae r = .interval iv`, register `r` holds a `.small` tagged value inside `iv`. -/
def envSound (ae : AbsEnv) (regs : RegFile) : Prop :=
  ∀ r : Nat,
    (ae r).contains (regs r).val ∧
    ((ae r).isInterval = true → (regs r).tag = .small)

/-- Abstract interpretation preserves `envSound` across any single instruction
    (for both checked and unchecked valid instructions). -/
theorem analyzeInstr_preserves_envSound {ae : AbsEnv} {st : MachineState} {ins : Instr}
    (hs : envSound ae st.regs)
    (hchk : ∀ dst op lhs rhs, ins = .arith dst op lhs rhs false →
            (evalBinAbs op (ae lhs) (ae rhs)).isInterval = true) :
    envSound (analyzeInstr ae ins) (execInstr st ins).regs := by
  intro r
  cases ins with
  | constI64 dst k =>
    simp only [analyzeInstr, execInstr, AbsEnv.set, RegFile.set]
    by_cases hr : r = dst
    · subst hr
      simp only [↓reduceIte]
      constructor
      · unfold encodeTaggedInt
        split <;> exact absConst_sound k
      · intro his
        unfold absConst at his
        cases hk : inSafeI62Bool k with
        | false => simp [hk, AbsVal.isInterval] at his
        | true =>
          have hsafe := (inSafeI62Bool_eq_true_iff k).mp hk
          rw [encodeTaggedInt_of_inSafeI62 hsafe]
    · simp only [hr, ↓reduceIte]
      exact hs r
  | arith dst op lhs rhs checked =>
    simp only [analyzeInstr, execInstr, AbsEnv.set]
    by_cases hr : r = dst
    · subst hr
      simp only [↓reduceIte]
      cases checked with
      | true =>
        simp only [↓reduceIte]
        have hsound := evalBinAbs_sound op (hs lhs).1 (hs rhs).1
        split
        · simp only [RegFile.set, ↓reduceIte]
          exact ⟨hsound, fun _ => trivial⟩
        · simp only [RegFile.set, ↓reduceIte]
          constructor
          · unfold encodeTaggedInt
            split <;> exact hsound
          · intro his
            cases hev : evalBinAbs op (ae lhs) (ae rhs) with
            | top => simp [hev, AbsVal.isInterval] at his
            | interval iv =>
              have hno := evalBinAbs_interval_no_overflow op (hs lhs).1 (hs rhs).1 hev
              rw [encodeTaggedInt_of_inSafeI62 hno.1]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, RegFile.set]
        have his : (evalBinAbs op (ae lhs) (ae rhs)).isInterval = true :=
          hchk r op lhs rhs rfl
        cases hev : evalBinAbs op (ae lhs) (ae rhs) with
        | top => simp [hev, AbsVal.isInterval] at his
        | interval iv =>
          have hno := evalBinAbs_interval_no_overflow op (hs lhs).1 (hs rhs).1 hev
          have hcont : (AbsVal.interval iv).contains (evalExact op (st.regs lhs).val (st.regs rhs).val) := by
            rw [← hev]; exact evalBinAbs_sound op (hs lhs).1 (hs rhs).1
          rw [hno.2.2]
          exact ⟨hcont, fun _ => trivial⟩
    · simp only [hr, ↓reduceIte]
      cases checked with
      | true =>
        simp only [↓reduceIte]
        split <;> simp only [RegFile.set, hr, ↓reduceIte] <;> exact hs r
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, RegFile.set, hr]
        exact hs r
  | select dst cond lhs rhs =>
    simp only [analyzeInstr, execInstr, AbsEnv.set, RegFile.set]
    by_cases hr : r = dst
    · subst hr
      simp only [↓reduceIte]
      split
      · constructor
        · exact AbsVal.join_sound_left (hs lhs).1
        · intro his
          cases hl : ae lhs with
          | top =>
            cases hr' : ae rhs <;> simp [hl, hr', AbsVal.join, AbsVal.isInterval] at his
          | interval i1 =>
            exact (hs lhs).2 (by simp [hl, AbsVal.isInterval])
      · constructor
        · exact AbsVal.join_sound_right (hs rhs).1
        · intro his
          cases hl : ae lhs with
          | top =>
            cases hr' : ae rhs <;> simp [hl, hr', AbsVal.join, AbsVal.isInterval] at his
          | interval i1 =>
            cases hr' : ae rhs with
            | top => simp [hl, hr', AbsVal.join, AbsVal.isInterval] at his
            | interval i2 =>
              exact (hs rhs).2 (by simp [hr', AbsVal.isInterval])
    · simp only [hr, ↓reduceIte]
      exact hs r
  | intDrop src elided =>
    simp only [analyzeInstr, execInstr]
    cases elided with
    | true => exact hs r
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split <;> exact hs r

/-- Semantic equivalence of two machine states: identical register file and live BigInt balance. -/
def stateSemEq (s1 s2 : MachineState) : Prop :=
  s1.regs = s2.regs ∧ s1.liveBigInts = s2.liveBigInts

/-- Single-step exact bisimulation: `optimizeInstr ae ins` produces the EXACT same
    register file and `liveBigInts` as `ins` on any state satisfying `envSound ae`. -/
theorem execInstr_optimizeInstr_exact {ae : AbsEnv} {s1 s2 : MachineState} {ins : Instr}
    (hs : envSound ae s1.regs) (heq : stateSemEq s1 s2) :
    stateSemEq (execInstr s1 ins) (execInstr s2 (optimizeInstr ae ins)) := by
  rcases heq with ⟨hregs, hlive⟩
  cases ins with
  | constI64 dst k =>
    simp [optimizeInstr, execInstr, stateSemEq, hregs, hlive]
  | arith dst op lhs rhs checked =>
    unfold optimizeInstr
    cases checked with
    | false =>
      simp [execInstr, stateSemEq, hregs, hlive]
    | true =>
      simp only [Bool.true_and]
      cases his : (evalBinAbs op (ae lhs) (ae rhs)).isInterval with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, execInstr, stateSemEq, hregs, hlive]
        split <;> exact ⟨rfl, rfl⟩
      | true =>
        simp only [↓reduceIte]
        cases hev : evalBinAbs op (ae lhs) (ae rhs) with
        | top => simp [hev, AbsVal.isInterval] at his
        | interval iv =>
          rcases evalBinAbs_interval_inputs hev with ⟨i1, i2, ha1, ha2⟩
          have htag1 : (s1.regs lhs).tag = .small := (hs lhs).2 (by simp [ha1, AbsVal.isInterval])
          have htag2 : (s1.regs rhs).tag = .small := (hs rhs).2 (by simp [ha2, AbsVal.isInterval])
          have hno := evalBinAbs_interval_no_overflow op (hs lhs).1 (hs rhs).1 hev
          have hfits : inSafeI62Bool (evalExact op (s1.regs lhs).val (s1.regs rhs).val) = true :=
            (inSafeI62Bool_eq_true_iff _).mpr hno.1
          simp only [execInstr, stateSemEq, hregs, hlive, ↓reduceIte, Bool.false_eq_true]
          rw [← hregs]
          simp only [htag1, htag2, hfits, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          rw [hno.2.2]
          exact ⟨rfl, trivial⟩
  | select dst cond lhs rhs =>
    simp [optimizeInstr, execInstr, stateSemEq, hregs, hlive]
  | intDrop src elided =>
    unfold optimizeInstr
    cases elided with
    | true =>
      simp [execInstr, stateSemEq, hregs, hlive]
    | false =>
      simp only [Bool.not_false, Bool.true_and]
      cases his : (ae src).isInterval with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, execInstr, stateSemEq, hregs, hlive]
        split <;> exact ⟨rfl, rfl⟩
      | true =>
        simp only [↓reduceIte]
        have htag : (s1.regs src).tag = .small := (hs src).2 his
        simp only [execInstr, stateSemEq, hregs, hlive, Bool.false_eq_true, ↓reduceIte]
        rw [← hregs, htag]
        simp

/-- A checked-only source program (all `arith` have `checked = true`, all `intDrop` have `elided = false`). -/
def isUnoptimizedProg (p : Prog) : Prop :=
  match p with
  | [] => True
  | ins :: rest =>
      (match ins with
       | .arith _ _ _ _ checked => checked = true
       | .intDrop _ elided => elided = false
       | _ => True) ∧
      isUnoptimizedProg rest

/-- Multi-step exact bisimulation: optimizing any unoptimized program `p` with `optimizeProg`
    produces ZERO semantic divergence (identical final register file and `liveBigInts`). -/
theorem optimizeProg_zero_divergence (p : Prog) :
    ∀ (ae : AbsEnv) (s1 s2 : MachineState),
      isUnoptimizedProg p →
      envSound ae s1.regs →
      stateSemEq s1 s2 →
      stateSemEq (execProg s1 p) (execProg s2 (optimizeProg ae p)) := by
  induction p with
  | nil =>
    intro _ _ _ _ _ heq
    exact heq
  | cons ins rest ih =>
    intro ae s1 s2 hunopt hs heq
    rcases hunopt with ⟨hins, hrest⟩
    have hstepEq : stateSemEq (execInstr s1 ins) (execInstr s2 (optimizeInstr ae ins)) :=
      execInstr_optimizeInstr_exact (ins := ins) hs heq
    have hchk : ∀ dst op lhs rhs, ins = .arith dst op lhs rhs false →
        (evalBinAbs op (ae lhs) (ae rhs)).isInterval = true := by
      intro dst op lhs rhs heqIns
      subst heqIns
      simp at hins
    have hs' := analyzeInstr_preserves_envSound hs hchk
    simp only [execProg, optimizeProg]
    exact ih (analyzeInstr ae ins) (execInstr s1 ins) (execInstr s2 (optimizeInstr ae ins))
      hrest hs' hstepEq

/-- Zero-overhead cost theorem: on any unoptimized program where `allCertifiedBounded ae p`
    holds, executing `optimizeProg ae p` adds ZERO overflow checks, ZERO slow-path calls,
    ZERO RC guard checks, ZERO `s1_int_drop` drops, and ZERO heap allocations! -/
theorem optimizeProg_zero_overhead (p : Prog) :
    ∀ (ae : AbsEnv) (st : MachineState),
      isUnoptimizedProg p →
      allCertifiedBounded ae p →
      (execProg st (optimizeProg ae p)).cost = st.cost := by
  induction p with
  | nil =>
    intro _ _ _ _
    rfl
  | cons ins rest ih =>
    intro ae st hunopt hcert
    rcases hunopt with ⟨hins, hrest⟩
    rcases hcert with ⟨hcertIns, hcertRest⟩
    simp only [optimizeProg, execProg]
    have hstepCost : (execInstr st (optimizeInstr ae ins)).cost = st.cost := by
      cases ins with
      | constI64 dst k =>
        simp only [optimizeInstr, execInstr]
        have htv : encodeTaggedInt k = ⟨k, .small⟩ := encodeTaggedInt_of_inSafeI62 hcertIns
        simp [htv]
      | arith dst op lhs rhs checked =>
        have hc : checked = true := hins
        subst hc
        simp only [optimizeInstr, hcertIns, Bool.and_self, ↓reduceIte, execInstr,
                   Bool.false_eq_true]
      | select dst cond lhs rhs =>
        simp only [optimizeInstr, execInstr]
      | intDrop src elided =>
        have he : elided = false := hins
        subst he
        simp only [optimizeInstr, hcertIns, Bool.not_false, Bool.and_self, ↓reduceIte, execInstr]
    rw [ih (analyzeInstr ae ins) (execInstr st (optimizeInstr ae ins)) hrest hcertRest, hstepCost]

/-- Fail-closed preservation theorem: if `evalBinAbs op (ae lhs) (ae rhs) = .top`,
    `optimizeInstr` strictly preserves `checked = true` (never elides overflow check). -/
theorem optimizeInstr_fail_closed_arith {ae : AbsEnv} {dst lhs rhs : Nat} {op : ArithOp}
    (htop : evalBinAbs op (ae lhs) (ae rhs) = .top) :
    optimizeInstr ae (.arith dst op lhs rhs true) = .arith dst op lhs rhs true := by
  simp [optimizeInstr, htop, AbsVal.isInterval]

/-- Fail-closed preservation theorem: if `ae src = .top`, `optimizeInstr` strictly
    preserves `s1_int_drop` (`elided = false`). -/
theorem optimizeInstr_fail_closed_drop {ae : AbsEnv} {src : Nat}
    (htop : ae src = .top) :
    optimizeInstr ae (.intDrop src false) = .intDrop src false := by
  simp [optimizeInstr, htop, AbsVal.isInterval]

/-! ## Section 5: Master Soundness Theorem -/

/-- Master Soundness Theorem (`w82_lean_02_bounded_i64_arith`):
    Combines all five pillars of bounded-`i64` fast arithmetic & BigInt slow-path / RC elision:
      1. Interval-domain soundness for `+`, `-`, `*` (`evalBinAbs_sound`),
      2. Certified no-overflow & raw `i64` = exact `Int` identity (`evalBinAbs_interval_no_overflow`),
      3. Zero semantic divergence across whole-program optimization (`optimizeProg_zero_divergence`),
      4. Zero overflow checks, slow-path calls, `s1_int_drop` guards/drops, and heap allocations
         on certified-bounded regions (`optimizeProg_zero_overhead`),
      5. Fail-closed retention of `IR_INT_CHECKED` and `s1_int_drop` on `.top` inputs. -/
theorem bounded_i64_fast_arith_no_overflow_master_sound :
    (∀ (op : ArithOp) (a b : AbsVal) (x y : Int),
        a.contains x → b.contains y →
        (evalBinAbs op a b).contains (evalExact op x y)) ∧
    (∀ (op : ArithOp) (a b : AbsVal) (iv : Interval) (x y : Int),
        a.contains x → b.contains y →
        evalBinAbs op a b = .interval iv →
        inSafeI62 (evalExact op x y) ∧
        inI64 (evalExact op x y) ∧
        evalRawI64 op x y = evalExact op x y) ∧
    (∀ (p : Prog) (ae : AbsEnv) (s : MachineState),
        isUnoptimizedProg p →
        envSound ae s.regs →
        stateSemEq (execProg s p) (execProg s (optimizeProg ae p))) ∧
    (∀ (p : Prog) (ae : AbsEnv) (s : MachineState),
        isUnoptimizedProg p →
        allCertifiedBounded ae p →
        (execProg s (optimizeProg ae p)).cost = s.cost) ∧
    (∀ (ae : AbsEnv) (dst lhs rhs : Nat) (op : ArithOp),
        evalBinAbs op (ae lhs) (ae rhs) = .top →
        optimizeInstr ae (.arith dst op lhs rhs true) = .arith dst op lhs rhs true) ∧
    (∀ (ae : AbsEnv) (src : Nat),
        ae src = .top →
        optimizeInstr ae (.intDrop src false) = .intDrop src false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro op a b x y hx hy
    exact evalBinAbs_sound op hx hy
  · intro op a b iv x y hx hy hev
    exact evalBinAbs_interval_no_overflow op hx hy hev
  · intro p ae s hunopt hs
    exact optimizeProg_zero_divergence p ae s s hunopt hs ⟨rfl, rfl⟩
  · intro p ae s hunopt hcert
    exact optimizeProg_zero_overhead p ae s hunopt hcert
  · intro ae dst lhs rhs op htop
    exact optimizeInstr_fail_closed_arith htop
  · intro ae src htop
    exact optimizeInstr_fail_closed_drop htop

/-! ## Section 6: Positive Witnesses & Constructive Negative-Control Counterexamples -/

/-- Helper: initial empty abstract environment (`top` everywhere) and zeroed concrete state. -/
def emptyAbsEnv : AbsEnv := fun _ => .top
def zeroRegFile : RegFile := fun _ => ⟨0, .small⟩
def initState : MachineState := { regs := zeroRegFile, liveBigInts := 0, cost := {} }

/-- Positive Witness 1: Bounded polynomial kernel `(a + b) * (c - d)` with `s1_int_drop`
    guards on all temporaries. Every arithmetic op and drop is elided with bit-identical
    output and `0` runtime overhead. -/
def posBoundedKernel : Prog :=
  [ .constI64 0 1000000
  , .constI64 1 250000
  , .constI64 2 500000
  , .constI64 3 125000
  , .arith 4 .add 0 1 true
  , .arith 5 .sub 2 3 true
  , .arith 6 .mul 4 5 true
  , .intDrop 4 false
  , .intDrop 5 false
  , .intDrop 6 false
  ]

theorem pos_witness_1_bounded_kernel_zero_overhead_and_exact :
    let optP := optimizeProg emptyAbsEnv posBoundedKernel
    let sRef := execProg initState posBoundedKernel
    let sOpt := execProg initState optP
    sOpt.regs 6 = sRef.regs 6 ∧
    sOpt.regs 6 = ⟨468750000000, .small⟩ ∧
    sOpt.liveBigInts = 0 ∧
    sOpt.cost = { overflowChecks := 0, slowPathCalls := 0, rcGuardChecks := 0,
                  rcDrops := 0, heapAllocs := 0, heapFrees := 0 } ∧
    sRef.cost.overflowChecks = 3 ∧
    sRef.cost.rcGuardChecks = 3 := by
  decide

/-- Positive Witness 2: Mixed program containing a bounded `+` followed by an overflowing
    `BI_SAFE_MAX + 1` addition and `s1_int_drop`. The bounded op is elided, while the
    overflowing op and its `s1_int_drop` fail closed and match exact BigInt semantics. -/
def posMixedFailClosedProg : Prog :=
  [ .constI64 0 100
  , .constI64 1 200
  , .arith 2 .add 0 1 true
  , .intDrop 2 false
  , .constI64 3 SMALL_I62_MAX
  , .constI64 4 1
  , .arith 5 .add 3 4 true
  , .intDrop 5 false
  ]

theorem pos_witness_2_mixed_fail_closed_exact :
    let optP := optimizeProg emptyAbsEnv posMixedFailClosedProg
    let sRef := execProg initState posMixedFailClosedProg
    let sOpt := execProg initState optP
    sOpt.regs 2 = sRef.regs 2 ∧
    sOpt.regs 5 = sRef.regs 5 ∧
    sOpt.regs 5 = ⟨4611686018427387904, .bigint⟩ ∧
    sOpt.liveBigInts = 0 ∧
    sRef.liveBigInts = 0 ∧
    sOpt.cost.overflowChecks = 1 ∧
    sOpt.cost.slowPathCalls = 1 ∧
    sOpt.cost.rcDrops = 1 := by
  decide

/-- Negative Control 1 (Addition Overflow):
    `BI_SAFE_MAX + 1` exceeds 62-bit small-int bounds (`evalAddInterval = .top`), and
    `I64_MAX + 1` wraps in `i64` to `I64_MIN`, diverging from exact mathematical addition. -/
theorem neg_control_1_add_overflow_necessity :
    evalAddInterval ⟨SMALL_I62_MAX, SMALL_I62_MAX⟩ ⟨1, 1⟩ = .top ∧
    evalRawI64 .add I64_MAX 1 ≠ evalExact .add I64_MAX 1 ∧
    evalRawI64 .add I64_MAX 1 = I64_MIN := by
  decide

/-- Negative Control 2 (Subtraction Overflow):
    `SMALL_I62_MIN - 1` underflows 62-bit small-int bounds (`evalSubInterval = .top`), and
    `I64_MIN - 1` wraps in `i64` to `I64_MAX`, diverging from exact mathematical subtraction. -/
theorem neg_control_2_sub_overflow_necessity :
    evalSubInterval ⟨SMALL_I62_MIN, SMALL_I62_MIN⟩ ⟨1, 1⟩ = .top ∧
    evalRawI64 .sub I64_MIN 1 ≠ evalExact .sub I64_MIN 1 ∧
    evalRawI64 .sub I64_MIN 1 = I64_MAX := by
  decide

/-- Negative Control 3 (Multiplication Overflow):
    `2^31 * 2^31 = 2^62 > BI_SAFE_MAX` (`evalMulInterval = .top`), and `2^32 * 2^32`
    wraps in `i64` to `0`, diverging from exact `2^64`. -/
theorem neg_control_3_mul_overflow_necessity :
    evalMulInterval ⟨2147483648, 2147483648⟩ ⟨2147483648, 2147483648⟩ = .top ∧
    evalRawI64 .mul 4294967296 4294967296 ≠ evalExact .mul 4294967296 4294967296 ∧
    evalRawI64 .mul 4294967296 4294967296 = 0 := by
  decide

/-- Negative Control 4 (Unsafe `s1_int_drop` Elision Leaks Live BigInt):
    Unsafely eliding `s1_int_drop` on an unbounded overflowing value (`BI_SAFE_MAX + 1`)
    leaves `liveBigInts = 1 ≠ 0`, whereas the reference machine frees it (`liveBigInts = 0`). -/
def negUnsafeDropElideProg : Prog :=
  [ .constI64 0 SMALL_I62_MAX
  , .constI64 1 1
  , .arith 2 .add 0 1 true
  , .intDrop 2 true
  ]

def negRefDropKeepProg : Prog :=
  [ .constI64 0 SMALL_I62_MAX
  , .constI64 1 1
  , .arith 2 .add 0 1 true
  , .intDrop 2 false
  ]

theorem neg_control_4_unsafe_drop_elision_leaks_bigint :
    let sRef := execProg initState negRefDropKeepProg
    let sBad := execProg initState negUnsafeDropElideProg
    sRef.liveBigInts = 0 ∧
    sBad.liveBigInts = 1 ∧
    sBad.liveBigInts ≠ sRef.liveBigInts := by
  decide

end ZedVerify.BoundedI64FastArithNoOverflowSound

#print axioms ZedVerify.BoundedI64FastArithNoOverflowSound.bounded_i64_fast_arith_no_overflow_master_sound
