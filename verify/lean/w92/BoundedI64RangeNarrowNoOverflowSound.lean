/-
  Wave 92 — Formal Zero-Trust Lean 4 Soundness Proof
  Task: w92_lean_11_i64_range_narrow
  Repository: ZedPL/zedc
  Module: verify/lean/w92/BoundedI64RangeNarrowNoOverflowSound.lean

  Soundness of Interval-Guided BigInt -> Unboxed i64 Narrowing:
    1. Exact machine integer bounds (`I64_MIN = -2^63`, `I64_MAX = 2^63 - 1`,
       `I64_MOD = 2^64`) and safe narrowing window (`SAFE_MIN = -2^62`,
       `SAFE_MAX = 2^62 - 1`), with decidable checkers and closure theorems
       proving zero overflow for `add`, `sub`, `neg`, `abs`, and `2 * x`
       whenever operands lie in `[-2^62, 2^62 - 1]`.
    2. Exact two's-complement unboxed `i64` machine arithmetic (`wrapI64`,
       `i64Add`, `i64Sub`, `i64Neg`, `i64Mul`, `i64Div`, `i64Rem`) proving
       `wrapI64 x = x ↔ InI64 x` and exact agreement between hardware
       two's-complement operations and arbitrary-precision `Int` (BigInt)
       operations within the safe window.
    3. Complete interval abstract domain (`Interval`: `bot`, `bounded lo hi`,
       `top`) with well-formedness (`WF`), concretization (`gamma`), lattice
       order (`le`), `join`, `meet`, `fitsSafe`, `fitsI64`, branch refinement
       (`refineLe`, `refineGe`, `refineSafeGuard`), and abstract transfer
       functions (`ivAdd`, `ivSub`, `ivNeg`, `ivMul` via exact 4-corner
       min/max, `ivMin`, `ivMax`, `ivAbs`, `ivClamp`)—all proved sound and
       well-formedness-preserving.
    4. SSA/expression IR (`Expr`) with BigInt semantics (`evalBig`), abstract
       interval analysis (`evalInterval`), lowered unboxed/boxed IR
       (`NarrowExpr`), checked no-overflow semantics (`evalNarrowChecked`),
       unchecked wrapping hardware semantics (`evalNarrowWrap`), and the
       interval-guided narrowing pass (`narrowExpr`): proves
       `evalNarrowChecked env (narrowExpr aenv e) = some (evalBig env e)` and
       `evalNarrowWrap env (narrowExpr aenv e) = evalBig env e`, plus a
       bounded loop-induction accumulation zero-overflow theorem.
    5. Concrete executable witnesses verified by kernel reduction (`rfl` /
       `decide`).
    6. Negative counterexample theorems proving exact tightness of
       `[-2^62, 2^62 - 1]` on both lower and upper bounds for `add`/`sub`,
       negation overflow on `I64_MIN`, necessity of interval checks for `mul`
       even inside `[-2^62, 2^62 - 1]`, and unsoundness of unguarded narrowing.

  Zero-Trust Guarantee:
    ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `unsafe`, ZERO `partial`,
    ZERO `native_decide`, ZERO external imports (pure core Lean 4).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/w92/BoundedI64RangeNarrowNoOverflowSound.lean
-/

namespace ZedVerify.BoundedI64RangeNarrowNoOverflowSound

/-! ## Section 1: Exact Machine Bounds & Safe Narrowing Window `[-2^62, 2^62 - 1]` -/

/-- Minimum signed 64-bit two's-complement integer: `-2^63`. -/
def I64_MIN : Int := -(2 ^ 63)

/-- Maximum signed 64-bit two's-complement integer: `2^63 - 1`. -/
def I64_MAX : Int := 2 ^ 63 - 1

/-- Modulus of signed 64-bit two's-complement arithmetic: `2^64`. -/
def I64_MOD : Int := 2 ^ 64

/-- Lower bound of the safe single-step BigInt -> i64 narrowing window: `-2^62`. -/
def SAFE_MIN : Int := -(2 ^ 62)

/-- Upper bound of the safe single-step BigInt -> i64 narrowing window: `2^62 - 1`. -/
def SAFE_MAX : Int := 2 ^ 62 - 1

/-- Predicate: integer `x` fits in signed 64-bit `i64` without overflow. -/
def InI64 (x : Int) : Prop := I64_MIN ≤ x ∧ x ≤ I64_MAX

/-- Predicate: integer `x` lies inside the safe narrowing window `[-2^62, 2^62 - 1]`. -/
def InSafeWindow (x : Int) : Prop := SAFE_MIN ≤ x ∧ x ≤ SAFE_MAX

/-- Decidable boolean check for `InI64`. -/
def inI64Bool (x : Int) : Bool := decide (I64_MIN ≤ x) && decide (x ≤ I64_MAX)

/-- Decidable boolean check for `InSafeWindow`. -/
def inSafeBool (x : Int) : Bool := decide (SAFE_MIN ≤ x) && decide (x ≤ SAFE_MAX)

theorem inI64Bool_eq_true_iff (x : Int) : inI64Bool x = true ↔ InI64 x := by
  simp [inI64Bool, InI64]

theorem inSafeBool_eq_true_iff (x : Int) : inSafeBool x = true ↔ InSafeWindow x := by
  simp [inSafeBool, InSafeWindow]

theorem i64_mod_pos : (0 : Int) < I64_MOD := by
  decide

theorem i64_bounds_span : I64_MAX - I64_MIN + 1 = I64_MOD := by
  decide

theorem safe_min_le_max : SAFE_MIN ≤ SAFE_MAX := by
  decide

theorem i64_min_le_safe_min : I64_MIN ≤ SAFE_MIN := by
  decide

theorem safe_max_le_i64_max : SAFE_MAX ≤ I64_MAX := by
  decide

/-- Every integer in `[-2^62, 2^62 - 1]` fits in signed `i64`. -/
theorem inSafeWindow_implies_inI64 {x : Int} (hx : InSafeWindow x) : InI64 x := by
  rcases hx with ⟨hlo, hhi⟩
  constructor
  · exact Int.le_trans i64_min_le_safe_min hlo
  · exact Int.le_trans hhi safe_max_le_i64_max

/-- Addition of any two values in `[-2^62, 2^62 - 1]` never overflows `i64`. -/
theorem safe_add_inI64 {x y : Int} (hx : InSafeWindow x) (hy : InSafeWindow y) :
    InI64 (x + y) := by
  rcases hx with ⟨hxlo, hxhi⟩
  rcases hy with ⟨hylo, hyhi⟩
  unfold InI64 I64_MIN I64_MAX
  simp only [SAFE_MIN, SAFE_MAX] at hxlo hxhi hylo hyhi
  omega

/-- Subtraction of any two values in `[-2^62, 2^62 - 1]` never overflows `i64`. -/
theorem safe_sub_inI64 {x y : Int} (hx : InSafeWindow x) (hy : InSafeWindow y) :
    InI64 (x - y) := by
  rcases hx with ⟨hxlo, hxhi⟩
  rcases hy with ⟨hylo, hyhi⟩
  unfold InI64 I64_MIN I64_MAX
  simp only [SAFE_MIN, SAFE_MAX] at hxlo hxhi hylo hyhi
  omega

/-- Negation of any value in `[-2^62, 2^62 - 1]` never overflows `i64`. -/
theorem safe_neg_inI64 {x : Int} (hx : InSafeWindow x) : InI64 (-x) := by
  rcases hx with ⟨hxlo, hxhi⟩
  unfold InI64 I64_MIN I64_MAX
  simp only [SAFE_MIN, SAFE_MAX] at hxlo hxhi
  omega

/-- Absolute value of any value in `[-2^62, 2^62 - 1]` never overflows `i64`. -/
theorem safe_abs_inI64 {x : Int} (hx : InSafeWindow x) :
    InI64 (if x < 0 then -x else x) := by
  split
  · exact safe_neg_inI64 hx
  · exact inSafeWindow_implies_inI64 hx

/-- Doubling (`2 * x`) any value in `[-2^62, 2^62 - 1]` never overflows `i64`. -/
theorem safe_double_inI64 {x : Int} (hx : InSafeWindow x) : InI64 (2 * x) := by
  rcases hx with ⟨hxlo, hxhi⟩
  unfold InI64 I64_MIN I64_MAX
  simp only [SAFE_MIN, SAFE_MAX] at hxlo hxhi
  omega

/-- Minimum of two `InSafeWindow` values remains in `InSafeWindow`. -/
theorem safe_min_closed {x y : Int} (hx : InSafeWindow x) (hy : InSafeWindow y) :
    InSafeWindow (min x y) := by
  rcases hx with ⟨hxlo, hxhi⟩
  rcases hy with ⟨hylo, hyhi⟩
  constructor <;> omega

/-- Maximum of two `InSafeWindow` values remains in `InSafeWindow`. -/
theorem safe_max_closed {x y : Int} (hx : InSafeWindow x) (hy : InSafeWindow y) :
    InSafeWindow (max x y) := by
  rcases hx with ⟨hxlo, hxhi⟩
  rcases hy with ⟨hylo, hyhi⟩
  constructor <;> omega

/-! ## Section 2: Two's-Complement Unboxed `i64` Arithmetic & Exact Equivalence -/

/-- Exact signed 64-bit two's-complement wrap-around into `[I64_MIN, I64_MAX]`. -/
def wrapI64 (x : Int) : Int :=
  ((x - I64_MIN) % I64_MOD) + I64_MIN

/-- Unboxed two's-complement `i64` addition. -/
def i64Add (x y : Int) : Int := wrapI64 (x + y)

/-- Unboxed two's-complement `i64` subtraction. -/
def i64Sub (x y : Int) : Int := wrapI64 (x - y)

/-- Unboxed two's-complement `i64` negation. -/
def i64Neg (x : Int) : Int := wrapI64 (-x)

/-- Unboxed two's-complement `i64` multiplication. -/
def i64Mul (x y : Int) : Int := wrapI64 (x * y)

/-- Unboxed two's-complement `i64` truncating division (0 on div-by-zero). -/
def i64Div (x y : Int) : Int := if y = 0 then 0 else wrapI64 (Int.tdiv x y)

/-- Unboxed two's-complement `i64` truncating remainder (0 on div-by-zero). -/
def i64Rem (x y : Int) : Int := if y = 0 then 0 else wrapI64 (Int.tmod x y)

/-- `wrapI64` always lands inside `[I64_MIN, I64_MAX]`. -/
theorem wrapI64_inI64 (x : Int) : InI64 (wrapI64 x) := by
  unfold InI64 wrapI64
  have hmod_pos : (0 : Int) < I64_MOD := i64_mod_pos
  have hnonneg : 0 ≤ (x - I64_MIN) % I64_MOD := Int.emod_nonneg (x - I64_MIN) (Int.ne_of_gt hmod_pos)
  have hlt : (x - I64_MIN) % I64_MOD < I64_MOD := Int.emod_lt_of_pos (x - I64_MIN) hmod_pos
  have hspan : I64_MAX - I64_MIN + 1 = I64_MOD := i64_bounds_span
  omega

/-- Zero-overflow identity: `wrapI64 x = x` whenever `x` fits in `i64`. -/
theorem wrapI64_eq_self {x : Int} (hx : InI64 x) : wrapI64 x = x := by
  rcases hx with ⟨hlo, hhi⟩
  unfold wrapI64
  have hspan : I64_MAX - I64_MIN + 1 = I64_MOD := i64_bounds_span
  have hnonneg : 0 ≤ x - I64_MIN := by omega
  have hlt : x - I64_MIN < I64_MOD := by omega
  rw [Int.emod_eq_of_lt hnonneg hlt]
  omega

/-- `wrapI64` is idempotent. -/
theorem wrapI64_idempotent (x : Int) : wrapI64 (wrapI64 x) = wrapI64 x :=
  wrapI64_eq_self (wrapI64_inI64 x)

/-- Exact characterization: `wrapI64 x = x` if and only if `x` is in `InI64`. -/
theorem wrapI64_eq_self_iff (x : Int) : wrapI64 x = x ↔ InI64 x := by
  constructor
  · intro h
    rw [← h]
    exact wrapI64_inI64 x
  · exact wrapI64_eq_self

/-- Any value strictly below `I64_MIN` overflows under `wrapI64`. -/
theorem wrapI64_ne_self_of_lt_min {x : Int} (h : x < I64_MIN) : wrapI64 x ≠ x := by
  intro heq
  have hIn := (wrapI64_eq_self_iff x).mp heq
  exact Int.not_le.mpr h hIn.1

/-- Any value strictly above `I64_MAX` overflows under `wrapI64`. -/
theorem wrapI64_ne_self_of_gt_max {x : Int} (h : I64_MAX < x) : wrapI64 x ≠ x := by
  intro heq
  have hIn := (wrapI64_eq_self_iff x).mp heq
  exact Int.not_le.mpr h hIn.2

/-- Hardware `i64Add` equals exact BigInt addition for operands in `[-2^62, 2^62 - 1]`. -/
theorem i64Add_eq_big_of_safe {x y : Int} (hx : InSafeWindow x) (hy : InSafeWindow y) :
    i64Add x y = x + y :=
  wrapI64_eq_self (safe_add_inI64 hx hy)

/-- Hardware `i64Sub` equals exact BigInt subtraction for operands in `[-2^62, 2^62 - 1]`. -/
theorem i64Sub_eq_big_of_safe {x y : Int} (hx : InSafeWindow x) (hy : InSafeWindow y) :
    i64Sub x y = x - y :=
  wrapI64_eq_self (safe_sub_inI64 hx hy)

/-- Hardware `i64Neg` equals exact BigInt negation for operands in `[-2^62, 2^62 - 1]`. -/
theorem i64Neg_eq_big_of_safe {x : Int} (hx : InSafeWindow x) :
    i64Neg x = -x :=
  wrapI64_eq_self (safe_neg_inI64 hx)

/-- Magnitude bound for truncated division: `|Int.tdiv x y| ≤ |x|`. -/
theorem tdiv_abs_le (x y : Int) :
    Int.natAbs (Int.tdiv x y) ≤ Int.natAbs x := by
  rw [Int.natAbs_tdiv]
  exact Nat.div_le_self (Int.natAbs x) (Int.natAbs y)

/-- Truncated division of any `InSafeWindow` value by any non-zero divisor never
    triggers the `I64_MIN / -1` overflow trap. -/
theorem safe_tdiv_inI64 {x y : Int} (hx : InSafeWindow x) :
    InI64 (Int.tdiv x y) := by
  have habs : Int.natAbs (Int.tdiv x y) ≤ Int.natAbs x := tdiv_abs_le x y
  rcases hx with ⟨hxlo, hxhi⟩
  unfold InI64 I64_MIN I64_MAX
  simp only [SAFE_MIN, SAFE_MAX] at hxlo hxhi
  omega

/-- Hardware `i64Div` equals exact BigInt `Int.tdiv` for `InSafeWindow` dividends. -/
theorem i64Div_eq_big_of_safe {x y : Int} (hx : InSafeWindow x) (hy : y ≠ 0) :
    i64Div x y = Int.tdiv x y := by
  unfold i64Div
  simp only [hy, ↓reduceIte]
  exact wrapI64_eq_self (safe_tdiv_inI64 hx)

/-! ## Section 3: Complete Interval Abstract Domain & Transfer Soundness -/

/-- Abstract integer interval domain: empty (`bot`), closed `[lo, hi]`, or unbounded (`top`). -/
inductive Interval where
  | bot
  | bounded (lo hi : Int)
  | top
  deriving DecidableEq, Repr

namespace Interval

/-- Well-formedness: a bounded interval must satisfy `lo ≤ hi`. -/
def WF : Interval → Prop
  | bot           => True
  | bounded lo hi => lo ≤ hi
  | top           => True

/-- Normalize a possibly inverted `[lo, hi]` pair into a well-formed interval. -/
def mkBounded (lo hi : Int) : Interval :=
  if lo ≤ hi then bounded lo hi else bot

theorem mkBounded_wf (lo hi : Int) : WF (mkBounded lo hi) := by
  unfold mkBounded
  split <;> simp [WF, *]

/-- Concretization `γ(iv)` of an abstract interval. -/
def gamma : Interval → Int → Prop
  | bot,           _ => False
  | bounded lo hi, x => lo ≤ x ∧ x ≤ hi
  | top,           _ => True

theorem gamma_mkBounded (lo hi x : Int) :
    gamma (mkBounded lo hi) x ↔ (lo ≤ x ∧ x ≤ hi) := by
  unfold mkBounded
  split
  · simp [gamma]
  · simp only [gamma, false_iff]
    omega

/-- Constant singleton interval `[c, c]`. -/
def const (c : Int) : Interval := bounded c c

theorem const_wf (c : Int) : WF (const c) := Int.le_refl c

theorem const_sound (c : Int) : gamma (const c) c :=
  ⟨Int.le_refl c, Int.le_refl c⟩

/-- The safe narrowing window interval `[-2^62, 2^62 - 1]`. -/
def safeWindow : Interval := bounded SAFE_MIN SAFE_MAX

/-- The full signed 64-bit interval `[-2^63, 2^63 - 1]`. -/
def i64Window : Interval := bounded I64_MIN I64_MAX

theorem safeWindow_wf : WF safeWindow := safe_min_le_max

theorem i64Window_wf : WF i64Window := by
  unfold WF i64Window I64_MIN I64_MAX
  decide

/-- Abstract lattice order `a ⊑ b`. -/
def le : Interval → Interval → Prop
  | bot,             _               => True
  | _,               top             => True
  | bounded l1 h1,   bounded l2 h2   => l2 ≤ l1 ∧ h1 ≤ h2
  | bounded _ _,     bot             => False
  | top,             bot             => False
  | top,             bounded _ _     => False

/-- Soundness of lattice order with respect to concretization `γ`. -/
theorem le_implies_gamma {a b : Interval} {x : Int} (hle : le a b) (hx : gamma a x) :
    gamma b x := by
  cases a with
  | bot => cases hx
  | top =>
    cases b with
    | bot => cases hle
    | bounded _ _ => cases hle
    | top => trivial
  | bounded l1 h1 =>
    cases b with
    | bot => cases hle
    | top => trivial
    | bounded l2 h2 =>
      rcases hle with ⟨hl, hh⟩
      rcases hx with ⟨hx1, hx2⟩
      exact ⟨Int.le_trans hl hx1, Int.le_trans hx2 hh⟩

/-- Least upper bound (join) of two intervals. -/
def join : Interval → Interval → Interval
  | bot,             b               => b
  | a,               bot             => a
  | top,             _               => top
  | _,               top             => top
  | bounded l1 h1,   bounded l2 h2   => bounded (min l1 l2) (max h1 h2)

theorem join_wf {a b : Interval} (ha : WF a) (hb : WF b) : WF (join a b) := by
  cases a with
  | bot => exact hb
  | top => cases b <;> trivial
  | bounded l1 h1 =>
    cases b with
    | bot => exact ha
    | top => trivial
    | bounded l2 h2 =>
      simp only [join, WF] at *
      omega

theorem join_sound_left {a b : Interval} {x : Int} (hx : gamma a x) :
    gamma (join a b) x := by
  cases a with
  | bot => cases hx
  | top => cases b <;> trivial
  | bounded l1 h1 =>
    cases b with
    | bot => exact hx
    | top => simp [join, gamma]
    | bounded l2 h2 =>
      rcases hx with ⟨hx1, hx2⟩
      simp only [join, gamma]
      omega

theorem join_sound_right {a b : Interval} {x : Int} (hx : gamma b x) :
    gamma (join a b) x := by
  cases a with
  | bot => exact hx
  | top => cases b <;> trivial
  | bounded l1 h1 =>
    cases b with
    | bot => cases hx
    | top => simp [join, gamma]
    | bounded l2 h2 =>
      rcases hx with ⟨hx1, hx2⟩
      simp only [join, gamma]
      omega

/-- Greatest lower bound (meet / intersection) of two intervals. -/
def meet : Interval → Interval → Interval
  | bot,             _               => bot
  | _,               bot             => bot
  | top,             b               => b
  | a,               top             => a
  | bounded l1 h1,   bounded l2 h2   => mkBounded (max l1 l2) (min h1 h2)

theorem meet_wf {a b : Interval} (ha : WF a) (hb : WF b) : WF (meet a b) := by
  cases a with
  | bot => trivial
  | top => cases b <;> exact hb
  | bounded l1 h1 =>
    cases b with
    | bot => trivial
    | top => exact ha
    | bounded l2 h2 => exact mkBounded_wf _ _

theorem meet_sound {a b : Interval} {x : Int} (ha : gamma a x) (hb : gamma b x) :
    gamma (meet a b) x := by
  cases a with
  | bot => cases ha
  | top => cases b <;> exact hb
  | bounded l1 h1 =>
    cases b with
    | bot => cases hb
    | top => exact ha
    | bounded l2 h2 =>
      simp only [meet, gamma_mkBounded]
      rcases ha with ⟨ha1, ha2⟩
      rcases hb with ⟨hb1, hb2⟩
      omega

/-- Decidable check: every concrete value in `iv` lies inside `[-2^62, 2^62 - 1]`. -/
def fitsSafe : Interval → Bool
  | bot           => true
  | bounded lo hi => decide (SAFE_MIN ≤ lo) && decide (lo ≤ hi) && decide (hi ≤ SAFE_MAX)
  | top           => false

/-- Decidable check: every concrete value in `iv` lies inside `[-2^63, 2^63 - 1]`. -/
def fitsI64 : Interval → Bool
  | bot           => true
  | bounded lo hi => decide (I64_MIN ≤ lo) && decide (lo ≤ hi) && decide (hi ≤ I64_MAX)
  | top           => false

theorem fitsSafe_implies_inSafeWindow {iv : Interval} {x : Int}
    (hfit : fitsSafe iv = true) (hx : gamma iv x) : InSafeWindow x := by
  cases iv with
  | bot => cases hx
  | top => simp [fitsSafe] at hfit
  | bounded lo hi =>
    simp only [fitsSafe, Bool.and_eq_true, decide_eq_true_eq] at hfit
    rcases hfit with ⟨⟨h1, _⟩, h3⟩
    rcases hx with ⟨hx1, hx2⟩
    exact ⟨Int.le_trans h1 hx1, Int.le_trans hx2 h3⟩

theorem fitsI64_implies_inI64 {iv : Interval} {x : Int}
    (hfit : fitsI64 iv = true) (hx : gamma iv x) : InI64 x := by
  cases iv with
  | bot => cases hx
  | top => simp [fitsI64] at hfit
  | bounded lo hi =>
    simp only [fitsI64, Bool.and_eq_true, decide_eq_true_eq] at hfit
    rcases hfit with ⟨⟨h1, _⟩, h3⟩
    rcases hx with ⟨hx1, hx2⟩
    exact ⟨Int.le_trans h1 hx1, Int.le_trans hx2 h3⟩

theorem fitsSafe_implies_fitsI64 {iv : Interval} (h : fitsSafe iv = true) :
    fitsI64 iv = true := by
  cases iv with
  | bot => rfl
  | top => simp [fitsSafe] at h
  | bounded lo hi =>
    simp only [fitsSafe, fitsI64, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨Int.le_trans i64_min_le_safe_min h1, h2⟩, Int.le_trans h3 safe_max_le_i64_max⟩

/-- Abstract interval addition. -/
def ivAdd : Interval → Interval → Interval
  | bot,             _               => bot
  | _,               bot             => bot
  | top,             _               => top
  | _,               top             => top
  | bounded l1 h1,   bounded l2 h2   => bounded (l1 + l2) (h1 + h2)

theorem ivAdd_wf {a b : Interval} (ha : WF a) (hb : WF b) : WF (ivAdd a b) := by
  cases a with
  | bot => trivial
  | top => cases b <;> trivial
  | bounded l1 h1 =>
    cases b with
    | bot => trivial
    | top => trivial
    | bounded l2 h2 =>
      simp only [ivAdd, WF] at *
      omega

theorem ivAdd_sound {a b : Interval} {x y : Int} (hx : gamma a x) (hy : gamma b y) :
    gamma (ivAdd a b) (x + y) := by
  cases a with
  | bot => cases hx
  | top =>
    cases b with
    | bot => cases hy
    | top => trivial
    | bounded _ _ => trivial
  | bounded l1 h1 =>
    cases b with
    | bot => cases hy
    | top => trivial
    | bounded l2 h2 =>
      rcases hx with ⟨hx1, hx2⟩
      rcases hy with ⟨hy1, hy2⟩
      simp only [ivAdd, gamma]
      omega

/-- Abstract interval subtraction. -/
def ivSub : Interval → Interval → Interval
  | bot,             _               => bot
  | _,               bot             => bot
  | top,             _               => top
  | _,               top             => top
  | bounded l1 h1,   bounded l2 h2   => bounded (l1 - h2) (h1 - l2)

theorem ivSub_wf {a b : Interval} (ha : WF a) (hb : WF b) : WF (ivSub a b) := by
  cases a with
  | bot => trivial
  | top => cases b <;> trivial
  | bounded l1 h1 =>
    cases b with
    | bot => trivial
    | top => trivial
    | bounded l2 h2 =>
      simp only [ivSub, WF] at *
      omega

theorem ivSub_sound {a b : Interval} {x y : Int} (hx : gamma a x) (hy : gamma b y) :
    gamma (ivSub a b) (x - y) := by
  cases a with
  | bot => cases hx
  | top =>
    cases b with
    | bot => cases hy
    | top => trivial
    | bounded _ _ => trivial
  | bounded l1 h1 =>
    cases b with
    | bot => cases hy
    | top => trivial
    | bounded l2 h2 =>
      rcases hx with ⟨hx1, hx2⟩
      rcases hy with ⟨hy1, hy2⟩
      simp only [ivSub, gamma]
      omega

/-- Abstract interval negation. -/
def ivNeg : Interval → Interval
  | bot           => bot
  | top           => top
  | bounded lo hi => bounded (-hi) (-lo)

theorem ivNeg_wf {a : Interval} (ha : WF a) : WF (ivNeg a) := by
  cases a with
  | bot => trivial
  | top => trivial
  | bounded lo hi =>
    simp only [ivNeg, WF] at *
    omega

theorem ivNeg_sound {a : Interval} {x : Int} (hx : gamma a x) :
    gamma (ivNeg a) (-x) := by
  cases a with
  | bot => cases hx
  | top => trivial
  | bounded lo hi =>
    rcases hx with ⟨h1, h2⟩
    simp only [ivNeg, gamma]
    omega

/-- Helper: minimum of four integers. -/
def min4 (a b c d : Int) : Int := min (min a b) (min c d)

/-- Helper: maximum of four integers. -/
def max4 (a b c d : Int) : Int := max (max a b) (max c d)

theorem min4_le_max4 (a b c d : Int) : min4 a b c d ≤ max4 a b c d := by
  unfold min4 max4
  omega

/-- Bilinear bound lemma: for `x ∈ [l1, h1]` and `y ∈ [l2, h2]`, `x * y` is
    bounded below by `min (l1 * y) (h1 * y)` and above by `max (l1 * y) (h1 * y)`. -/
private theorem mul_between_left {l1 h1 x y : Int} (hl : l1 ≤ x) (hh : x ≤ h1) :
    min (l1 * y) (h1 * y) ≤ x * y ∧ x * y ≤ max (l1 * y) (h1 * y) := by
  by_cases hy : 0 ≤ y
  · have hm1 : l1 * y ≤ x * y := Int.mul_le_mul_of_nonneg_right hl hy
    have hm2 : x * y ≤ h1 * y := Int.mul_le_mul_of_nonneg_right hh hy
    constructor <;> omega
  · have hy' : y ≤ 0 := by omega
    have hm1 : x * y ≤ l1 * y := Int.mul_le_mul_of_nonpos_right hl hy'
    have hm2 : h1 * y ≤ x * y := Int.mul_le_mul_of_nonpos_right hh hy'
    constructor <;> omega

/-- Bilinear bound lemma on the right operand. -/
private theorem mul_between_right {x l2 h2 y : Int} (hl : l2 ≤ y) (hh : y ≤ h2) :
    min (x * l2) (x * h2) ≤ x * y ∧ x * y ≤ max (x * l2) (x * h2) := by
  have h := mul_between_left (y := x) hl hh
  rw [Int.mul_comm l2 x, Int.mul_comm h2 x, Int.mul_comm y x] at h
  exact h

/-- Abstract interval multiplication using exact 4-corner extrema. -/
def ivMul : Interval → Interval → Interval
  | bot,             _               => bot
  | _,               bot             => bot
  | top,             _               => top
  | _,               top             => top
  | bounded l1 h1,   bounded l2 h2   =>
      let p1 := l1 * l2
      let p2 := l1 * h2
      let p3 := h1 * l2
      let p4 := h1 * h2
      bounded (min4 p1 p2 p3 p4) (max4 p1 p2 p3 p4)

theorem ivMul_wf {a b : Interval} (_ha : WF a) (_hb : WF b) : WF (ivMul a b) := by
  cases a with
  | bot => trivial
  | top => cases b <;> trivial
  | bounded l1 h1 =>
    cases b with
    | bot => trivial
    | top => trivial
    | bounded l2 h2 => exact min4_le_max4 _ _ _ _

theorem ivMul_sound {a b : Interval} {x y : Int} (hx : gamma a x) (hy : gamma b y) :
    gamma (ivMul a b) (x * y) := by
  cases a with
  | bot => cases hx
  | top =>
    cases b with
    | bot => cases hy
    | top => trivial
    | bounded _ _ => trivial
  | bounded l1 h1 =>
    cases b with
    | bot => cases hy
    | top => trivial
    | bounded l2 h2 =>
      rcases hx with ⟨hx1, hx2⟩
      rcases hy with ⟨hy1, hy2⟩
      have hxy := mul_between_left (y := y) hx1 hx2
      have hl1 := mul_between_right (x := l1) hy1 hy2
      have hh1 := mul_between_right (x := h1) hy1 hy2
      simp only [ivMul, gamma, min4, max4]
      omega

/-- Abstract interval minimum. -/
def ivMin : Interval → Interval → Interval
  | bot,             _               => bot
  | _,               bot             => bot
  | top,             _               => top
  | _,               top             => top
  | bounded l1 h1,   bounded l2 h2   => bounded (min l1 l2) (min h1 h2)

theorem ivMin_wf {a b : Interval} (ha : WF a) (hb : WF b) : WF (ivMin a b) := by
  cases a with
  | bot => trivial
  | top => cases b <;> trivial
  | bounded l1 h1 =>
    cases b with
    | bot => trivial
    | top => trivial
    | bounded l2 h2 =>
      simp only [ivMin, WF] at *
      omega

theorem ivMin_sound {a b : Interval} {x y : Int} (hx : gamma a x) (hy : gamma b y) :
    gamma (ivMin a b) (min x y) := by
  cases a with
  | bot => cases hx
  | top =>
    cases b with
    | bot => cases hy
    | top => trivial
    | bounded _ _ => trivial
  | bounded l1 h1 =>
    cases b with
    | bot => cases hy
    | top => trivial
    | bounded l2 h2 =>
      rcases hx with ⟨hx1, hx2⟩
      rcases hy with ⟨hy1, hy2⟩
      simp only [ivMin, gamma]
      omega

/-- Abstract interval maximum. -/
def ivMax : Interval → Interval → Interval
  | bot,             _               => bot
  | _,               bot             => bot
  | top,             _               => top
  | _,               top             => top
  | bounded l1 h1,   bounded l2 h2   => bounded (max l1 l2) (max h1 h2)

theorem ivMax_wf {a b : Interval} (ha : WF a) (hb : WF b) : WF (ivMax a b) := by
  cases a with
  | bot => trivial
  | top => cases b <;> trivial
  | bounded l1 h1 =>
    cases b with
    | bot => trivial
    | top => trivial
    | bounded l2 h2 =>
      simp only [ivMax, WF] at *
      omega

theorem ivMax_sound {a b : Interval} {x y : Int} (hx : gamma a x) (hy : gamma b y) :
    gamma (ivMax a b) (max x y) := by
  cases a with
  | bot => cases hx
  | top =>
    cases b with
    | bot => cases hy
    | top => trivial
    | bounded _ _ => trivial
  | bounded l1 h1 =>
    cases b with
    | bot => cases hy
    | top => trivial
    | bounded l2 h2 =>
      rcases hx with ⟨hx1, hx2⟩
      rcases hy with ⟨hy1, hy2⟩
      simp only [ivMax, gamma]
      omega

/-- Abstract interval absolute value. -/
def ivAbs : Interval → Interval
  | bot           => bot
  | top           => top
  | bounded lo hi =>
      if 0 ≤ lo then bounded lo hi
      else if hi ≤ 0 then bounded (-hi) (-lo)
      else bounded 0 (max (-lo) hi)

theorem ivAbs_wf {a : Interval} (ha : WF a) : WF (ivAbs a) := by
  cases a with
  | bot => trivial
  | top => trivial
  | bounded lo hi =>
    simp only [WF] at ha
    simp only [ivAbs]
    split
    · exact ha
    · split
      · simp only [WF]; omega
      · simp only [WF]; omega

theorem ivAbs_sound {a : Interval} {x : Int} (hx : gamma a x) :
    gamma (ivAbs a) (if x < 0 then -x else x) := by
  cases a with
  | bot => cases hx
  | top => trivial
  | bounded lo hi =>
    rcases hx with ⟨h1, h2⟩
    simp only [ivAbs]
    split
    · split <;> simp only [gamma] <;> omega
    · split
      · split <;> simp only [gamma] <;> omega
      · split <;> simp only [gamma] <;> omega

/-- Abstract interval clamping to `[cLo, cHi]` (for `cLo ≤ cHi`). -/
def ivClamp (iv : Interval) (cLo cHi : Int) : Interval :=
  if cLo ≤ cHi then
    ivMin (ivMax iv (const cLo)) (const cHi)
  else
    bot

theorem ivClamp_sound {a : Interval} {x cLo cHi : Int}
    (hx : gamma a x) (hord : cLo ≤ cHi) :
    gamma (ivClamp a cLo cHi) (min (max x cLo) cHi) := by
  unfold ivClamp
  simp only [hord, ↓reduceIte]
  exact ivMin_sound (ivMax_sound hx (const_sound cLo)) (const_sound cHi)

/-- Path-sensitive refinement: refine `iv` by upper bound `x ≤ k`. -/
def refineLe (iv : Interval) (k : Int) : Interval :=
  match iv with
  | bot           => bot
  | top           => top
  | bounded lo hi => mkBounded lo (min hi k)

/-- Path-sensitive refinement: refine `iv` by lower bound `k ≤ x`. -/
def refineGe (iv : Interval) (k : Int) : Interval :=
  match iv with
  | bot           => bot
  | top           => top
  | bounded lo hi => mkBounded (max lo k) hi

/-- Runtime safe-window guard refinement: `if SAFE_MIN ≤ x && x ≤ SAFE_MAX`. -/
def refineSafeGuard (iv : Interval) : Interval :=
  meet iv safeWindow

theorem refineLe_sound {iv : Interval} {x k : Int} (hx : gamma iv x) (hle : x ≤ k) :
    gamma (refineLe iv k) x := by
  cases iv with
  | bot => cases hx
  | top => trivial
  | bounded lo hi =>
    rcases hx with ⟨h1, h2⟩
    simp only [refineLe, gamma_mkBounded]
    omega

theorem refineGe_sound {iv : Interval} {x k : Int} (hx : gamma iv x) (hge : k ≤ x) :
    gamma (refineGe iv k) x := by
  cases iv with
  | bot => cases hx
  | top => trivial
  | bounded lo hi =>
    rcases hx with ⟨h1, h2⟩
    simp only [refineGe, gamma_mkBounded]
    omega

theorem refineSafeGuard_sound {iv : Interval} {x : Int}
    (hx : gamma iv x) (hsafe : InSafeWindow x) :
    gamma (refineSafeGuard iv) x :=
  meet_sound hx hsafe

theorem refineSafeGuard_fitsSafe {iv : Interval} :
    fitsSafe (refineSafeGuard iv) = true := by
  cases iv with
  | bot => rfl
  | top =>
    simp only [refineSafeGuard, meet, safeWindow, fitsSafe, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨Int.le_refl SAFE_MIN, safe_min_le_max⟩, Int.le_refl SAFE_MAX⟩
  | bounded lo hi =>
    dsimp only [refineSafeGuard, meet, safeWindow, mkBounded]
    split
    · simp only [fitsSafe, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · rfl

/-! ### Safe-Window Closure Theorems on Intervals -/

/-- If both operand intervals fit in `[-2^62, 2^62 - 1]`, their sum interval
    fits in `i64` with zero overflow. -/
theorem ivAdd_fitsI64_of_fitsSafe {a b : Interval}
    (ha : fitsSafe a = true) (hb : fitsSafe b = true) :
    fitsI64 (ivAdd a b) = true := by
  cases a with
  | bot => rfl
  | top => simp [fitsSafe] at ha
  | bounded l1 h1 =>
    cases b with
    | bot => rfl
    | top => simp [fitsSafe] at hb
    | bounded l2 h2 =>
      simp only [fitsSafe, Bool.and_eq_true, decide_eq_true_eq] at ha hb
      simp only [ivAdd, fitsI64, Bool.and_eq_true, decide_eq_true_eq]
      unfold I64_MIN I64_MAX
      simp only [SAFE_MIN, SAFE_MAX] at ha hb
      omega

/-- If both operand intervals fit in `[-2^62, 2^62 - 1]`, their difference
    interval fits in `i64` with zero overflow. -/
theorem ivSub_fitsI64_of_fitsSafe {a b : Interval}
    (ha : fitsSafe a = true) (hb : fitsSafe b = true) :
    fitsI64 (ivSub a b) = true := by
  cases a with
  | bot => rfl
  | top => simp [fitsSafe] at ha
  | bounded l1 h1 =>
    cases b with
    | bot => rfl
    | top => simp [fitsSafe] at hb
    | bounded l2 h2 =>
      simp only [fitsSafe, Bool.and_eq_true, decide_eq_true_eq] at ha hb
      simp only [ivSub, fitsI64, Bool.and_eq_true, decide_eq_true_eq]
      unfold I64_MIN I64_MAX
      simp only [SAFE_MIN, SAFE_MAX] at ha hb
      omega

/-- If an operand interval fits in `[-2^62, 2^62 - 1]`, its negation fits in
    `i64` with zero overflow. -/
theorem ivNeg_fitsI64_of_fitsSafe {a : Interval} (ha : fitsSafe a = true) :
    fitsI64 (ivNeg a) = true := by
  cases a with
  | bot => rfl
  | top => simp [fitsSafe] at ha
  | bounded lo hi =>
    simp only [fitsSafe, Bool.and_eq_true, decide_eq_true_eq] at ha
    simp only [ivNeg, fitsI64, Bool.and_eq_true, decide_eq_true_eq]
    unfold I64_MIN I64_MAX
    simp only [SAFE_MIN, SAFE_MAX] at ha
    omega

/-- If an operand interval fits in `[-2^62, 2^62 - 1]`, its absolute value fits
    in `i64` with zero overflow. -/
theorem ivAbs_fitsI64_of_fitsSafe {a : Interval} (ha : fitsSafe a = true) :
    fitsI64 (ivAbs a) = true := by
  cases a with
  | bot => rfl
  | top => simp [fitsSafe] at ha
  | bounded lo hi =>
    simp only [fitsSafe, Bool.and_eq_true, decide_eq_true_eq] at ha
    simp only [ivAbs]
    split
    · simp only [fitsI64, Bool.and_eq_true, decide_eq_true_eq]
      unfold I64_MIN I64_MAX
      simp only [SAFE_MIN, SAFE_MAX] at ha
      omega
    · split
      · simp only [fitsI64, Bool.and_eq_true, decide_eq_true_eq]
        unfold I64_MIN I64_MAX
        simp only [SAFE_MIN, SAFE_MAX] at ha
        omega
      · simp only [fitsI64, Bool.and_eq_true, decide_eq_true_eq]
        unfold I64_MIN I64_MAX
        simp only [SAFE_MIN, SAFE_MAX] at ha
        omega

end Interval

/-! ## Section 4: BigInt IR, Interval Analysis, Narrowing Pass & Soundness Proofs -/

/-- Source arbitrary-precision BigInt expression IR with SSA let-bindings and
    conditionals. -/
inductive Expr where
  | var   (id : Nat)
  | lit   (c : Int)
  | add   (e1 e2 : Expr)
  | sub   (e1 e2 : Expr)
  | neg   (e1 : Expr)
  | mul   (e1 e2 : Expr)
  | minE  (e1 e2 : Expr)
  | maxE  (e1 e2 : Expr)
  | absE  (e1 : Expr)
  | iteLe (c1 c2 tBranch fBranch : Expr)
  | letIn (id : Nat) (rhs body : Expr)
  deriving DecidableEq, Repr

/-- Update an environment at variable `id`. -/
def updateEnv {α : Type} (env : Nat → α) (id : Nat) (v : α) : Nat → α :=
  fun k => if k = id then v else env k

/-- Exact arbitrary-precision BigInt semantics over `Int`. -/
def evalBig (env : Nat → Int) : Expr → Int
  | .var id          => env id
  | .lit c           => c
  | .add e1 e2       => evalBig env e1 + evalBig env e2
  | .sub e1 e2       => evalBig env e1 - evalBig env e2
  | .neg e1          => -(evalBig env e1)
  | .mul e1 e2       => evalBig env e1 * evalBig env e2
  | .minE e1 e2      => min (evalBig env e1) (evalBig env e2)
  | .maxE e1 e2      => max (evalBig env e1) (evalBig env e2)
  | .absE e1         => let v := evalBig env e1; if v < 0 then -v else v
  | .iteLe c1 c2 t f => if evalBig env c1 ≤ evalBig env c2 then evalBig env t else evalBig env f
  | .letIn id rhs b  => evalBig (updateEnv env id (evalBig env rhs)) b

/-- Abstract interval analyzer for `Expr`. -/
def evalInterval (aenv : Nat → Interval) : Expr → Interval
  | .var id          => aenv id
  | .lit c           => Interval.const c
  | .add e1 e2       => Interval.ivAdd (evalInterval aenv e1) (evalInterval aenv e2)
  | .sub e1 e2       => Interval.ivSub (evalInterval aenv e1) (evalInterval aenv e2)
  | .neg e1          => Interval.ivNeg (evalInterval aenv e1)
  | .mul e1 e2       => Interval.ivMul (evalInterval aenv e1) (evalInterval aenv e2)
  | .minE e1 e2      => Interval.ivMin (evalInterval aenv e1) (evalInterval aenv e2)
  | .maxE e1 e2      => Interval.ivMax (evalInterval aenv e1) (evalInterval aenv e2)
  | .absE e1         => Interval.ivAbs (evalInterval aenv e1)
  | .iteLe _ _ t f   => Interval.join (evalInterval aenv t) (evalInterval aenv f)
  | .letIn id rhs b  => evalInterval (updateEnv aenv id (evalInterval aenv rhs)) b

/-- Environment soundness: every variable's runtime value lies in its abstract interval. -/
def EnvSound (env : Nat → Int) (aenv : Nat → Interval) : Prop :=
  ∀ id, Interval.gamma (aenv id) (env id)

theorem updateEnv_sound {env : Nat → Int} {aenv : Nat → Interval}
    (hs : EnvSound env aenv) {id : Nat} {v : Int} {iv : Interval}
    (hv : Interval.gamma iv v) :
    EnvSound (updateEnv env id v) (updateEnv aenv id iv) := by
  intro k
  unfold updateEnv
  split
  · exact hv
  · exact hs k

/-- Soundness of the abstract interval analyzer over the full expression IR. -/
theorem evalInterval_sound (e : Expr) :
    ∀ {env : Nat → Int} {aenv : Nat → Interval},
      EnvSound env aenv → Interval.gamma (evalInterval aenv e) (evalBig env e) := by
  induction e with
  | var id =>
    intro env aenv hs
    exact hs id
  | lit c =>
    intro env aenv _
    exact Interval.const_sound c
  | add e1 e2 ih1 ih2 =>
    intro env aenv hs
    exact Interval.ivAdd_sound (ih1 hs) (ih2 hs)
  | sub e1 e2 ih1 ih2 =>
    intro env aenv hs
    exact Interval.ivSub_sound (ih1 hs) (ih2 hs)
  | neg e1 ih1 =>
    intro env aenv hs
    exact Interval.ivNeg_sound (ih1 hs)
  | mul e1 e2 ih1 ih2 =>
    intro env aenv hs
    exact Interval.ivMul_sound (ih1 hs) (ih2 hs)
  | minE e1 e2 ih1 ih2 =>
    intro env aenv hs
    exact Interval.ivMin_sound (ih1 hs) (ih2 hs)
  | maxE e1 e2 ih1 ih2 =>
    intro env aenv hs
    exact Interval.ivMax_sound (ih1 hs) (ih2 hs)
  | absE e1 ih1 =>
    intro env aenv hs
    exact Interval.ivAbs_sound (ih1 hs)
  | iteLe c1 c2 t f _ _ iht ihf =>
    intro env aenv hs
    simp only [evalBig, evalInterval]
    split
    · exact Interval.join_sound_left (iht hs)
    · exact Interval.join_sound_right (ihf hs)
  | letIn id rhs body ihr ihb =>
    intro env aenv hs
    exact ihb (updateEnv_sound hs (ihr hs))

/-- Representation tag for lowered IR operations: unboxed `i64` vs boxed `BigInt`. -/
inductive ReprKind where
  | i64
  | bigInt
  deriving DecidableEq, Repr

/-- Lowered target IR where every arithmetic operation explicitly selects
    either unboxed hardware `i64` execution or boxed `BigInt` execution. -/
inductive NarrowExpr where
  | var    (id : Nat)
  | lit    (k : ReprKind) (c : Int)
  | add    (k : ReprKind) (e1 e2 : NarrowExpr)
  | sub    (k : ReprKind) (e1 e2 : NarrowExpr)
  | neg    (k : ReprKind) (e1 : NarrowExpr)
  | mul    (k : ReprKind) (e1 e2 : NarrowExpr)
  | minE   (k : ReprKind) (e1 e2 : NarrowExpr)
  | maxE   (k : ReprKind) (e1 e2 : NarrowExpr)
  | absE   (k : ReprKind) (e1 : NarrowExpr)
  | iteLe  (c1 c2 tBranch fBranch : NarrowExpr)
  | letIn  (id : Nat) (rhs body : NarrowExpr)
  deriving DecidableEq, Repr

/-- Checked semantics for `NarrowExpr`: returns `none` if ANY `ReprKind.i64`
    operation or operand overflows `[I64_MIN, I64_MAX]`. -/
def evalNarrowChecked (env : Nat → Int) : NarrowExpr → Option Int
  | .var id => some (env id)
  | .lit .bigInt c => some c
  | .lit .i64 c => if inI64Bool c then some c else none
  | .add .bigInt e1 e2 =>
      match evalNarrowChecked env e1, evalNarrowChecked env e2 with
      | some v1, some v2 => some (v1 + v2)
      | _, _ => none
  | .add .i64 e1 e2 =>
      match evalNarrowChecked env e1, evalNarrowChecked env e2 with
      | some v1, some v2 =>
          if inI64Bool v1 && inI64Bool v2 && inI64Bool (v1 + v2) then
            some (v1 + v2)
          else none
      | _, _ => none
  | .sub .bigInt e1 e2 =>
      match evalNarrowChecked env e1, evalNarrowChecked env e2 with
      | some v1, some v2 => some (v1 - v2)
      | _, _ => none
  | .sub .i64 e1 e2 =>
      match evalNarrowChecked env e1, evalNarrowChecked env e2 with
      | some v1, some v2 =>
          if inI64Bool v1 && inI64Bool v2 && inI64Bool (v1 - v2) then
            some (v1 - v2)
          else none
      | _, _ => none
  | .neg .bigInt e1 =>
      match evalNarrowChecked env e1 with
      | some v1 => some (-v1)
      | none => none
  | .neg .i64 e1 =>
      match evalNarrowChecked env e1 with
      | some v1 =>
          if inI64Bool v1 && inI64Bool (-v1) then some (-v1) else none
      | none => none
  | .mul .bigInt e1 e2 =>
      match evalNarrowChecked env e1, evalNarrowChecked env e2 with
      | some v1, some v2 => some (v1 * v2)
      | _, _ => none
  | .mul .i64 e1 e2 =>
      match evalNarrowChecked env e1, evalNarrowChecked env e2 with
      | some v1, some v2 =>
          if inI64Bool v1 && inI64Bool v2 && inI64Bool (v1 * v2) then
            some (v1 * v2)
          else none
      | _, _ => none
  | .minE .bigInt e1 e2 =>
      match evalNarrowChecked env e1, evalNarrowChecked env e2 with
      | some v1, some v2 => some (min v1 v2)
      | _, _ => none
  | .minE .i64 e1 e2 =>
      match evalNarrowChecked env e1, evalNarrowChecked env e2 with
      | some v1, some v2 =>
          if inI64Bool v1 && inI64Bool v2 && inI64Bool (min v1 v2) then
            some (min v1 v2)
          else none
      | _, _ => none
  | .maxE .bigInt e1 e2 =>
      match evalNarrowChecked env e1, evalNarrowChecked env e2 with
      | some v1, some v2 => some (max v1 v2)
      | _, _ => none
  | .maxE .i64 e1 e2 =>
      match evalNarrowChecked env e1, evalNarrowChecked env e2 with
      | some v1, some v2 =>
          if inI64Bool v1 && inI64Bool v2 && inI64Bool (max v1 v2) then
            some (max v1 v2)
          else none
      | _, _ => none
  | .absE .bigInt e1 =>
      match evalNarrowChecked env e1 with
      | some v1 => some (if v1 < 0 then -v1 else v1)
      | none => none
  | .absE .i64 e1 =>
      match evalNarrowChecked env e1 with
      | some v1 =>
          let r := if v1 < 0 then -v1 else v1
          if inI64Bool v1 && inI64Bool r then some r else none
      | none => none
  | .iteLe c1 c2 t f =>
      match evalNarrowChecked env c1, evalNarrowChecked env c2 with
      | some v1, some v2 =>
          if v1 ≤ v2 then evalNarrowChecked env t else evalNarrowChecked env f
      | _, _ => none
  | .letIn id rhs body =>
      match evalNarrowChecked env rhs with
      | some vr => evalNarrowChecked (updateEnv env id vr) body
      | none => none

/-- Unchecked hardware wrapping semantics for `NarrowExpr`: executes every
    `ReprKind.i64` operation using raw two's-complement `wrapI64` without
    any runtime overflow guards. -/
def evalNarrowWrap (env : Nat → Int) : NarrowExpr → Int
  | .var id             => env id
  | .lit .bigInt c      => c
  | .lit .i64 c         => wrapI64 c
  | .add .bigInt e1 e2  => evalNarrowWrap env e1 + evalNarrowWrap env e2
  | .add .i64 e1 e2     => i64Add (evalNarrowWrap env e1) (evalNarrowWrap env e2)
  | .sub .bigInt e1 e2  => evalNarrowWrap env e1 - evalNarrowWrap env e2
  | .sub .i64 e1 e2     => i64Sub (evalNarrowWrap env e1) (evalNarrowWrap env e2)
  | .neg .bigInt e1     => -(evalNarrowWrap env e1)
  | .neg .i64 e1        => i64Neg (evalNarrowWrap env e1)
  | .mul .bigInt e1 e2  => evalNarrowWrap env e1 * evalNarrowWrap env e2
  | .mul .i64 e1 e2     => i64Mul (evalNarrowWrap env e1) (evalNarrowWrap env e2)
  | .minE .bigInt e1 e2 => min (evalNarrowWrap env e1) (evalNarrowWrap env e2)
  | .minE .i64 e1 e2    => wrapI64 (min (evalNarrowWrap env e1) (evalNarrowWrap env e2))
  | .maxE .bigInt e1 e2 => max (evalNarrowWrap env e1) (evalNarrowWrap env e2)
  | .maxE .i64 e1 e2    => wrapI64 (max (evalNarrowWrap env e1) (evalNarrowWrap env e2))
  | .absE .bigInt e1    => let v := evalNarrowWrap env e1; if v < 0 then -v else v
  | .absE .i64 e1       => let v := evalNarrowWrap env e1; wrapI64 (if v < 0 then -v else v)
  | .iteLe c1 c2 t f    => if evalNarrowWrap env c1 ≤ evalNarrowWrap env c2 then evalNarrowWrap env t else evalNarrowWrap env f
  | .letIn id rhs body  => evalNarrowWrap (updateEnv env id (evalNarrowWrap env rhs)) body

/-- Interval-guided BigInt -> unboxed `i64` narrowing pass.
    Uses the safe window `[-2^62, 2^62 - 1]` (`fitsSafe`) for single-step
    additive/unary ops (`add`, `sub`, `neg`, `abs`) and full interval
    containment (`fitsI64`) for operands & results (including `mul`, `min`,
    `max`, `lit`). -/
def narrowExpr (aenv : Nat → Interval) : Expr → NarrowExpr
  | .var id => .var id
  | .lit c =>
      let k := if Interval.fitsI64 (Interval.const c) then ReprKind.i64 else ReprKind.bigInt
      .lit k c
  | .add e1 e2 =>
      let iv1 := evalInterval aenv e1
      let iv2 := evalInterval aenv e2
      let ivR := Interval.ivAdd iv1 iv2
      let k := if (Interval.fitsSafe iv1 && Interval.fitsSafe iv2) ||
                  (Interval.fitsI64 iv1 && Interval.fitsI64 iv2 && Interval.fitsI64 ivR)
               then ReprKind.i64 else ReprKind.bigInt
      .add k (narrowExpr aenv e1) (narrowExpr aenv e2)
  | .sub e1 e2 =>
      let iv1 := evalInterval aenv e1
      let iv2 := evalInterval aenv e2
      let ivR := Interval.ivSub iv1 iv2
      let k := if (Interval.fitsSafe iv1 && Interval.fitsSafe iv2) ||
                  (Interval.fitsI64 iv1 && Interval.fitsI64 iv2 && Interval.fitsI64 ivR)
               then ReprKind.i64 else ReprKind.bigInt
      .sub k (narrowExpr aenv e1) (narrowExpr aenv e2)
  | .neg e1 =>
      let iv1 := evalInterval aenv e1
      let ivR := Interval.ivNeg iv1
      let k := if Interval.fitsSafe iv1 || (Interval.fitsI64 iv1 && Interval.fitsI64 ivR)
               then ReprKind.i64 else ReprKind.bigInt
      .neg k (narrowExpr aenv e1)
  | .mul e1 e2 =>
      let iv1 := evalInterval aenv e1
      let iv2 := evalInterval aenv e2
      let ivR := Interval.ivMul iv1 iv2
      let k := if Interval.fitsI64 iv1 && Interval.fitsI64 iv2 && Interval.fitsI64 ivR
               then ReprKind.i64 else ReprKind.bigInt
      .mul k (narrowExpr aenv e1) (narrowExpr aenv e2)
  | .minE e1 e2 =>
      let iv1 := evalInterval aenv e1
      let iv2 := evalInterval aenv e2
      let k := if Interval.fitsI64 iv1 && Interval.fitsI64 iv2
               then ReprKind.i64 else ReprKind.bigInt
      .minE k (narrowExpr aenv e1) (narrowExpr aenv e2)
  | .maxE e1 e2 =>
      let iv1 := evalInterval aenv e1
      let iv2 := evalInterval aenv e2
      let k := if Interval.fitsI64 iv1 && Interval.fitsI64 iv2
               then ReprKind.i64 else ReprKind.bigInt
      .maxE k (narrowExpr aenv e1) (narrowExpr aenv e2)
  | .absE e1 =>
      let iv1 := evalInterval aenv e1
      let ivR := Interval.ivAbs iv1
      let k := if Interval.fitsSafe iv1 || (Interval.fitsI64 iv1 && Interval.fitsI64 ivR)
               then ReprKind.i64 else ReprKind.bigInt
      .absE k (narrowExpr aenv e1)
  | .iteLe c1 c2 t f =>
      .iteLe (narrowExpr aenv c1) (narrowExpr aenv c2)
             (narrowExpr aenv t) (narrowExpr aenv f)
  | .letIn id rhs body =>
      let aenv' := updateEnv aenv id (evalInterval aenv rhs)
      .letIn id (narrowExpr aenv rhs) (narrowExpr aenv' body)

/-- Main Zero-Overflow Theorem: Under any sound interval environment, executing
    the narrowed IR under checked `i64` semantics NEVER overflows and returns
    `some (evalBig env e)`. -/
theorem narrowExpr_zero_overflow (e : Expr) :
    ∀ {env : Nat → Int} {aenv : Nat → Interval},
      EnvSound env aenv →
      evalNarrowChecked env (narrowExpr aenv e) = some (evalBig env e) := by
  induction e with
  | var id =>
    intro env aenv _
    rfl
  | lit c =>
    intro env aenv _
    simp only [narrowExpr, evalBig]
    split
    · rename_i hfit
      have hc : InI64 c := Interval.fitsI64_implies_inI64 hfit (Interval.const_sound c)
      have hb : inI64Bool c = true := (inI64Bool_eq_true_iff c).mpr hc
      simp [evalNarrowChecked, hb]
    · simp [evalNarrowChecked]
  | add e1 e2 ih1 ih2 =>
    intro env aenv hs
    have h1 := evalInterval_sound e1 hs
    have h2 := evalInterval_sound e2 hs
    simp only [narrowExpr, evalBig]
    split
    · rename_i hcond
      simp only [evalNarrowChecked, ih1 hs, ih2 hs]
      have hbounds : InI64 (evalBig env e1) ∧ InI64 (evalBig env e2) ∧
          InI64 (evalBig env e1 + evalBig env e2) := by
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hcond
        rcases hcond with ⟨hs1, hs2⟩ | ⟨⟨hi1, hi2⟩, hir⟩
        · have hx := Interval.fitsSafe_implies_inSafeWindow hs1 h1
          have hy := Interval.fitsSafe_implies_inSafeWindow hs2 h2
          exact ⟨inSafeWindow_implies_inI64 hx, inSafeWindow_implies_inI64 hy, safe_add_inI64 hx hy⟩
        · exact ⟨Interval.fitsI64_implies_inI64 hi1 h1,
                 Interval.fitsI64_implies_inI64 hi2 h2,
                 Interval.fitsI64_implies_inI64 hir (Interval.ivAdd_sound h1 h2)⟩
      have hb1 : inI64Bool (evalBig env e1) = true := (inI64Bool_eq_true_iff _).mpr hbounds.1
      have hb2 : inI64Bool (evalBig env e2) = true := (inI64Bool_eq_true_iff _).mpr hbounds.2.1
      have hbr : inI64Bool (evalBig env e1 + evalBig env e2) = true :=
        (inI64Bool_eq_true_iff _).mpr hbounds.2.2
      simp [hb1, hb2, hbr]
    · simp only [evalNarrowChecked, ih1 hs, ih2 hs]
  | sub e1 e2 ih1 ih2 =>
    intro env aenv hs
    have h1 := evalInterval_sound e1 hs
    have h2 := evalInterval_sound e2 hs
    simp only [narrowExpr, evalBig]
    split
    · rename_i hcond
      simp only [evalNarrowChecked, ih1 hs, ih2 hs]
      have hbounds : InI64 (evalBig env e1) ∧ InI64 (evalBig env e2) ∧
          InI64 (evalBig env e1 - evalBig env e2) := by
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hcond
        rcases hcond with ⟨hs1, hs2⟩ | ⟨⟨hi1, hi2⟩, hir⟩
        · have hx := Interval.fitsSafe_implies_inSafeWindow hs1 h1
          have hy := Interval.fitsSafe_implies_inSafeWindow hs2 h2
          exact ⟨inSafeWindow_implies_inI64 hx, inSafeWindow_implies_inI64 hy, safe_sub_inI64 hx hy⟩
        · exact ⟨Interval.fitsI64_implies_inI64 hi1 h1,
                 Interval.fitsI64_implies_inI64 hi2 h2,
                 Interval.fitsI64_implies_inI64 hir (Interval.ivSub_sound h1 h2)⟩
      have hb1 : inI64Bool (evalBig env e1) = true := (inI64Bool_eq_true_iff _).mpr hbounds.1
      have hb2 : inI64Bool (evalBig env e2) = true := (inI64Bool_eq_true_iff _).mpr hbounds.2.1
      have hbr : inI64Bool (evalBig env e1 - evalBig env e2) = true :=
        (inI64Bool_eq_true_iff _).mpr hbounds.2.2
      simp [hb1, hb2, hbr]
    · simp only [evalNarrowChecked, ih1 hs, ih2 hs]
  | neg e1 ih1 =>
    intro env aenv hs
    have h1 := evalInterval_sound e1 hs
    simp only [narrowExpr, evalBig]
    split
    · rename_i hcond
      simp only [evalNarrowChecked, ih1 hs]
      have hbounds : InI64 (evalBig env e1) ∧ InI64 (-(evalBig env e1)) := by
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hcond
        rcases hcond with hs1 | ⟨hi1, hir⟩
        · have hx := Interval.fitsSafe_implies_inSafeWindow hs1 h1
          exact ⟨inSafeWindow_implies_inI64 hx, safe_neg_inI64 hx⟩
        · exact ⟨Interval.fitsI64_implies_inI64 hi1 h1,
                 Interval.fitsI64_implies_inI64 hir (Interval.ivNeg_sound h1)⟩
      have hb1 : inI64Bool (evalBig env e1) = true := (inI64Bool_eq_true_iff _).mpr hbounds.1
      have hbr : inI64Bool (-(evalBig env e1)) = true := (inI64Bool_eq_true_iff _).mpr hbounds.2
      simp [hb1, hbr]
    · simp only [evalNarrowChecked, ih1 hs]
  | mul e1 e2 ih1 ih2 =>
    intro env aenv hs
    have h1 := evalInterval_sound e1 hs
    have h2 := evalInterval_sound e2 hs
    simp only [narrowExpr, evalBig]
    split
    · rename_i hcond
      simp only [evalNarrowChecked, ih1 hs, ih2 hs]
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨hi1, hi2⟩, hir⟩
      have hb1 : inI64Bool (evalBig env e1) = true :=
        (inI64Bool_eq_true_iff _).mpr (Interval.fitsI64_implies_inI64 hi1 h1)
      have hb2 : inI64Bool (evalBig env e2) = true :=
        (inI64Bool_eq_true_iff _).mpr (Interval.fitsI64_implies_inI64 hi2 h2)
      have hbr : inI64Bool (evalBig env e1 * evalBig env e2) = true :=
        (inI64Bool_eq_true_iff _).mpr (Interval.fitsI64_implies_inI64 hir (Interval.ivMul_sound h1 h2))
      simp [hb1, hb2, hbr]
    · simp only [evalNarrowChecked, ih1 hs, ih2 hs]
  | minE e1 e2 ih1 ih2 =>
    intro env aenv hs
    have h1 := evalInterval_sound e1 hs
    have h2 := evalInterval_sound e2 hs
    simp only [narrowExpr, evalBig]
    split
    · rename_i hcond
      simp only [evalNarrowChecked, ih1 hs, ih2 hs]
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨hi1, hi2⟩
      have hIn1 := Interval.fitsI64_implies_inI64 hi1 h1
      have hIn2 := Interval.fitsI64_implies_inI64 hi2 h2
      have hInR : InI64 (min (evalBig env e1) (evalBig env e2)) := by
        rcases hIn1 with ⟨a1, b1⟩
        rcases hIn2 with ⟨a2, b2⟩
        constructor <;> omega
      have hb1 : inI64Bool (evalBig env e1) = true := (inI64Bool_eq_true_iff _).mpr hIn1
      have hb2 : inI64Bool (evalBig env e2) = true := (inI64Bool_eq_true_iff _).mpr hIn2
      have hbr : inI64Bool (min (evalBig env e1) (evalBig env e2)) = true :=
        (inI64Bool_eq_true_iff _).mpr hInR
      simp [hb1, hb2, hbr]
    · simp only [evalNarrowChecked, ih1 hs, ih2 hs]
  | maxE e1 e2 ih1 ih2 =>
    intro env aenv hs
    have h1 := evalInterval_sound e1 hs
    have h2 := evalInterval_sound e2 hs
    simp only [narrowExpr, evalBig]
    split
    · rename_i hcond
      simp only [evalNarrowChecked, ih1 hs, ih2 hs]
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨hi1, hi2⟩
      have hIn1 := Interval.fitsI64_implies_inI64 hi1 h1
      have hIn2 := Interval.fitsI64_implies_inI64 hi2 h2
      have hInR : InI64 (max (evalBig env e1) (evalBig env e2)) := by
        rcases hIn1 with ⟨a1, b1⟩
        rcases hIn2 with ⟨a2, b2⟩
        constructor <;> omega
      have hb1 : inI64Bool (evalBig env e1) = true := (inI64Bool_eq_true_iff _).mpr hIn1
      have hb2 : inI64Bool (evalBig env e2) = true := (inI64Bool_eq_true_iff _).mpr hIn2
      have hbr : inI64Bool (max (evalBig env e1) (evalBig env e2)) = true :=
        (inI64Bool_eq_true_iff _).mpr hInR
      simp [hb1, hb2, hbr]
    · simp only [evalNarrowChecked, ih1 hs, ih2 hs]
  | absE e1 ih1 =>
    intro env aenv hs
    have h1 := evalInterval_sound e1 hs
    simp only [narrowExpr, evalBig]
    split
    · rename_i hcond
      simp only [evalNarrowChecked, ih1 hs]
      have hbounds : InI64 (evalBig env e1) ∧
          InI64 (if evalBig env e1 < 0 then -(evalBig env e1) else evalBig env e1) := by
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hcond
        rcases hcond with hs1 | ⟨hi1, hir⟩
        · have hx := Interval.fitsSafe_implies_inSafeWindow hs1 h1
          exact ⟨inSafeWindow_implies_inI64 hx, safe_abs_inI64 hx⟩
        · exact ⟨Interval.fitsI64_implies_inI64 hi1 h1,
                 Interval.fitsI64_implies_inI64 hir (Interval.ivAbs_sound h1)⟩
      have hb1 : inI64Bool (evalBig env e1) = true := (inI64Bool_eq_true_iff _).mpr hbounds.1
      have hbr : inI64Bool (if evalBig env e1 < 0 then -(evalBig env e1) else evalBig env e1) = true :=
        (inI64Bool_eq_true_iff _).mpr hbounds.2
      simp [hb1, hbr]
    · simp only [evalNarrowChecked, ih1 hs]
  | iteLe c1 c2 t f ihc1 ihc2 iht ihf =>
    intro env aenv hs
    simp only [narrowExpr, evalNarrowChecked, evalBig, ihc1 hs, ihc2 hs]
    split
    · exact iht hs
    · exact ihf hs
  | letIn id rhs body ihr ihb =>
    intro env aenv hs
    simp only [narrowExpr, evalNarrowChecked, evalBig, ihr hs]
    exact ihb (updateEnv_sound hs (evalInterval_sound rhs hs))

/-- General Equivalence Lemma: Whenever a `NarrowExpr` evaluates without
    overflow under checked semantics (`evalNarrowChecked env ne = some v`),
    unchecked two's-complement hardware execution (`evalNarrowWrap env ne`)
    produces the exact same integer `v`. -/
theorem evalNarrowWrap_eq_of_checked (ne : NarrowExpr) :
    ∀ {env : Nat → Int} {v : Int},
      evalNarrowChecked env ne = some v → evalNarrowWrap env ne = v := by
  induction ne with
  | var id =>
    intro env v h
    simp only [evalNarrowChecked, Option.some.injEq] at h
    exact h
  | lit k c =>
    intro env v h
    cases k with
    | bigInt =>
      simp only [evalNarrowChecked, Option.some.injEq] at h
      exact h
    | i64 =>
      simp only [evalNarrowChecked] at h
      split at h
      · rename_i hb
        simp only [Option.some.injEq] at h
        rw [← h]
        exact wrapI64_eq_self ((inI64Bool_eq_true_iff c).mp hb)
      · cases h
  | add k e1 e2 ih1 ih2 =>
    intro env v h
    cases k with
    | bigInt =>
      simp only [evalNarrowChecked] at h
      cases h1 : evalNarrowChecked env e1 with
      | none => simp [h1] at h
      | some v1 =>
        cases h2 : evalNarrowChecked env e2 with
        | none => simp [h1, h2] at h
        | some v2 =>
          simp [h1, h2] at h
          rw [evalNarrowWrap, ih1 h1, ih2 h2, h]
    | i64 =>
      simp only [evalNarrowChecked] at h
      cases h1 : evalNarrowChecked env e1 with
      | none => simp [h1] at h
      | some v1 =>
        cases h2 : evalNarrowChecked env e2 with
        | none => simp [h1, h2] at h
        | some v2 =>
          simp only [h1, h2] at h
          split at h
          · rename_i hb
            simp only [Option.some.injEq] at h
            simp only [Bool.and_eq_true] at hb
            rw [evalNarrowWrap, ih1 h1, ih2 h2, ← h]
            exact wrapI64_eq_self ((inI64Bool_eq_true_iff _).mp hb.2)
          · cases h
  | sub k e1 e2 ih1 ih2 =>
    intro env v h
    cases k with
    | bigInt =>
      simp only [evalNarrowChecked] at h
      cases h1 : evalNarrowChecked env e1 with
      | none => simp [h1] at h
      | some v1 =>
        cases h2 : evalNarrowChecked env e2 with
        | none => simp [h1, h2] at h
        | some v2 =>
          simp [h1, h2] at h
          rw [evalNarrowWrap, ih1 h1, ih2 h2, h]
    | i64 =>
      simp only [evalNarrowChecked] at h
      cases h1 : evalNarrowChecked env e1 with
      | none => simp [h1] at h
      | some v1 =>
        cases h2 : evalNarrowChecked env e2 with
        | none => simp [h1, h2] at h
        | some v2 =>
          simp only [h1, h2] at h
          split at h
          · rename_i hb
            simp only [Option.some.injEq] at h
            simp only [Bool.and_eq_true] at hb
            rw [evalNarrowWrap, ih1 h1, ih2 h2, ← h]
            exact wrapI64_eq_self ((inI64Bool_eq_true_iff _).mp hb.2)
          · cases h
  | neg k e1 ih1 =>
    intro env v h
    cases k with
    | bigInt =>
      simp only [evalNarrowChecked] at h
      cases h1 : evalNarrowChecked env e1 with
      | none => simp [h1] at h
      | some v1 =>
        simp [h1] at h
        rw [evalNarrowWrap, ih1 h1, h]
    | i64 =>
      simp only [evalNarrowChecked] at h
      cases h1 : evalNarrowChecked env e1 with
      | none => simp [h1] at h
      | some v1 =>
        simp only [h1] at h
        split at h
        · rename_i hb
          simp only [Option.some.injEq] at h
          simp only [Bool.and_eq_true] at hb
          rw [evalNarrowWrap, ih1 h1, ← h]
          exact wrapI64_eq_self ((inI64Bool_eq_true_iff _).mp hb.2)
        · cases h
  | mul k e1 e2 ih1 ih2 =>
    intro env v h
    cases k with
    | bigInt =>
      simp only [evalNarrowChecked] at h
      cases h1 : evalNarrowChecked env e1 with
      | none => simp [h1] at h
      | some v1 =>
        cases h2 : evalNarrowChecked env e2 with
        | none => simp [h1, h2] at h
        | some v2 =>
          simp [h1, h2] at h
          rw [evalNarrowWrap, ih1 h1, ih2 h2, h]
    | i64 =>
      simp only [evalNarrowChecked] at h
      cases h1 : evalNarrowChecked env e1 with
      | none => simp [h1] at h
      | some v1 =>
        cases h2 : evalNarrowChecked env e2 with
        | none => simp [h1, h2] at h
        | some v2 =>
          simp only [h1, h2] at h
          split at h
          · rename_i hb
            simp only [Option.some.injEq] at h
            simp only [Bool.and_eq_true] at hb
            rw [evalNarrowWrap, ih1 h1, ih2 h2, ← h]
            exact wrapI64_eq_self ((inI64Bool_eq_true_iff _).mp hb.2)
          · cases h
  | minE k e1 e2 ih1 ih2 =>
    intro env v h
    cases k with
    | bigInt =>
      simp only [evalNarrowChecked] at h
      cases h1 : evalNarrowChecked env e1 with
      | none => simp [h1] at h
      | some v1 =>
        cases h2 : evalNarrowChecked env e2 with
        | none => simp [h1, h2] at h
        | some v2 =>
          simp [h1, h2] at h
          rw [evalNarrowWrap, ih1 h1, ih2 h2, h]
    | i64 =>
      simp only [evalNarrowChecked] at h
      cases h1 : evalNarrowChecked env e1 with
      | none => simp [h1] at h
      | some v1 =>
        cases h2 : evalNarrowChecked env e2 with
        | none => simp [h1, h2] at h
        | some v2 =>
          simp only [h1, h2] at h
          split at h
          · rename_i hb
            simp only [Option.some.injEq] at h
            simp only [Bool.and_eq_true] at hb
            rw [evalNarrowWrap, ih1 h1, ih2 h2, ← h]
            exact wrapI64_eq_self ((inI64Bool_eq_true_iff _).mp hb.2)
          · cases h
  | maxE k e1 e2 ih1 ih2 =>
    intro env v h
    cases k with
    | bigInt =>
      simp only [evalNarrowChecked] at h
      cases h1 : evalNarrowChecked env e1 with
      | none => simp [h1] at h
      | some v1 =>
        cases h2 : evalNarrowChecked env e2 with
        | none => simp [h1, h2] at h
        | some v2 =>
          simp [h1, h2] at h
          rw [evalNarrowWrap, ih1 h1, ih2 h2, h]
    | i64 =>
      simp only [evalNarrowChecked] at h
      cases h1 : evalNarrowChecked env e1 with
      | none => simp [h1] at h
      | some v1 =>
        cases h2 : evalNarrowChecked env e2 with
        | none => simp [h1, h2] at h
        | some v2 =>
          simp only [h1, h2] at h
          split at h
          · rename_i hb
            simp only [Option.some.injEq] at h
            simp only [Bool.and_eq_true] at hb
            rw [evalNarrowWrap, ih1 h1, ih2 h2, ← h]
            exact wrapI64_eq_self ((inI64Bool_eq_true_iff _).mp hb.2)
          · cases h
  | absE k e1 ih1 =>
    intro env v h
    cases k with
    | bigInt =>
      simp only [evalNarrowChecked] at h
      cases h1 : evalNarrowChecked env e1 with
      | none => simp [h1] at h
      | some v1 =>
        simp [h1] at h
        rw [evalNarrowWrap, ih1 h1, h]
    | i64 =>
      simp only [evalNarrowChecked] at h
      cases h1 : evalNarrowChecked env e1 with
      | none => simp [h1] at h
      | some v1 =>
        simp only [h1] at h
        by_cases hb : (inI64Bool v1 && inI64Bool (if v1 < 0 then -v1 else v1)) = true
        · simp only [hb, ↓reduceIte, Option.some.injEq] at h
          simp only [Bool.and_eq_true] at hb
          rw [evalNarrowWrap, ih1 h1, ← h]
          exact wrapI64_eq_self ((inI64Bool_eq_true_iff _).mp hb.2)
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
          cases h
  | iteLe c1 c2 t f ihc1 ihc2 iht ihf =>
    intro env v h
    simp only [evalNarrowChecked] at h
    cases hc1 : evalNarrowChecked env c1 with
    | none => simp [hc1] at h
    | some v1 =>
      cases hc2 : evalNarrowChecked env c2 with
      | none => simp [hc1, hc2] at h
      | some v2 =>
        simp only [hc1, hc2] at h
        rw [evalNarrowWrap, ihc1 hc1, ihc2 hc2]
        split at h
        · rename_i hle
          simp only [hle, ↓reduceIte]
          exact iht h
        · rename_i hgt
          simp only [hgt, ↓reduceIte]
          exact ihf h
  | letIn id rhs body ihr ihb =>
    intro env v h
    simp only [evalNarrowChecked] at h
    cases hr : evalNarrowChecked env rhs with
    | none => simp [hr] at h
    | some vr =>
      simp only [hr] at h
      rw [evalNarrowWrap, ihr hr]
      exact ihb h

/-- End-to-End Compiler Correctness Theorem: Running the interval-narrowed
    program on raw, unchecked two's-complement `i64` hardware produces the
    EXACT same integer as arbitrary-precision BigInt execution. -/
theorem narrowExpr_wrap_exact_eq_big (e : Expr) {env : Nat → Int} {aenv : Nat → Interval}
    (hs : EnvSound env aenv) :
    evalNarrowWrap env (narrowExpr aenv e) = evalBig env e :=
  evalNarrowWrap_eq_of_checked (narrowExpr aenv e) (narrowExpr_zero_overflow e hs)

/-! ### Bounded Loop-Induction Accumulation Soundness -/

/-- BigInt linear loop accumulator: `n` iterations of `acc := acc + step`. -/
def loopAccumBig (acc step : Int) : Nat → Int
  | 0     => acc
  | n + 1 => loopAccumBig (acc + step) step n

/-- Unboxed wrapping `i64` linear loop accumulator: `n` iterations of `acc := i64Add acc step`. -/
def loopAccumI64 (acc step : Int) : Nat → Int
  | 0     => acc
  | n + 1 => loopAccumI64 (i64Add acc step) step n

theorem loopAccumBig_closed_form (acc step : Int) (n : Nat) :
    loopAccumBig acc step n = acc + (n : Int) * step := by
  induction n generalizing acc with
  | zero => simp [loopAccumBig]
  | succ k ih =>
    simp only [loopAccumBig, ih]
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]
    omega

/-- Monotonicity helper: if `acc` and `acc + n * step` are both in `[-2^62, 2^62 - 1]`,
    then every intermediate iterate `acc + k * step` for `k ≤ n` stays in `[-2^62, 2^62 - 1]`. -/
private theorem linear_step_inSafeWindow {acc step : Int} {n k : Nat}
    (h0 : InSafeWindow acc)
    (hn : InSafeWindow (acc + (n : Int) * step))
    (hk : k ≤ n) :
    InSafeWindow (acc + (k : Int) * step) := by
  rcases h0 with ⟨h0lo, h0hi⟩
  rcases hn with ⟨hnlo, hnhi⟩
  have hkn : (k : Int) ≤ (n : Int) := Int.ofNat_le.mpr hk
  have hk0 : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
  by_cases hstep : 0 ≤ step
  · have h1 : 0 ≤ (k : Int) * step := Int.mul_nonneg hk0 hstep
    have h2 : (k : Int) * step ≤ (n : Int) * step := Int.mul_le_mul_of_nonneg_right hkn hstep
    constructor <;> omega
  · have hstep' : step ≤ 0 := by omega
    have h1 : (k : Int) * step ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hk0 hstep'
    have h2 : (n : Int) * step ≤ (k : Int) * step := Int.mul_le_mul_of_nonpos_right hkn hstep'
    constructor <;> omega

/-- Loop-Induction Zero-Overflow Theorem: If the initial accumulator `acc`,
    the final accumulator `acc + n * step`, and the loop stride `step` all lie
    within `[-2^62, 2^62 - 1]`, then the unboxed `i64` loop executes with zero
    overflow and equals the BigInt loop exactly. -/
theorem loopAccumI64_eq_big_of_safe (n : Nat) :
    ∀ {acc step : Int},
      InSafeWindow acc →
      InSafeWindow step →
      InSafeWindow (acc + (n : Int) * step) →
      loopAccumI64 acc step n = loopAccumBig acc step n := by
  induction n with
  | zero =>
    intro acc step _ _ _
    rfl
  | succ k ih =>
    intro acc step hacc hstep hfinal
    simp only [loopAccumI64, loopAccumBig]
    have hadd : i64Add acc step = acc + step := i64Add_eq_big_of_safe hacc hstep
    rw [hadd]
    have h1 : InSafeWindow (acc + step) := by
      have hk := linear_step_inSafeWindow (n := k + 1) (k := 1) hacc hfinal (by omega)
      simp only [Int.ofNat_one, Int.one_mul] at hk
      exact hk
    have hfinal' : InSafeWindow ((acc + step) + (k : Int) * step) := by
      have heq : (acc + step) + (k : Int) * step = acc + ((k + 1 : Nat) : Int) * step := by
        have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
        rw [hcast, Int.add_mul, Int.one_mul]
        omega
      rw [heq]
      exact hfinal
    exact ih h1 hstep hfinal'

/-! ## Section 5: Concrete Executable Witnesses (Kernel-Verified via `rfl` / `decide`) -/

/-- Witness 1: Exact numerical values of machine and safe window constants. -/
theorem witness_constants :
    I64_MIN = -9223372036854775808 ∧
    I64_MAX =  9223372036854775807 ∧
    SAFE_MIN = -4611686018427387904 ∧
    SAFE_MAX =  4611686018427387903 ∧
    I64_MOD = 18446744073709551616 := by
  decide

/-- Witness 2: Exact boundary arithmetic at the four corners of `[-2^62, 2^62 - 1]`. -/
theorem witness_safe_corners_no_overflow :
    i64Add SAFE_MIN SAFE_MIN = I64_MIN ∧
    i64Add SAFE_MAX SAFE_MAX = 9223372036854775806 ∧
    i64Sub SAFE_MAX SAFE_MIN = I64_MAX ∧
    i64Sub SAFE_MIN SAFE_MAX = I64_MIN + 1 ∧
    i64Neg SAFE_MIN = 4611686018427387904 := by
  decide

/-- Concrete sample environment with variables inside `[-2^62, 2^62 - 1]`. -/
def sampleEnvSafe : Nat → Int
  | 0 => SAFE_MAX
  | 1 => SAFE_MIN
  | 2 => 1000000
  | _ => 0

/-- Sound abstract environment for `sampleEnvSafe`. -/
def sampleAEnvSafe : Nat → Interval
  | 0 => Interval.safeWindow
  | 1 => Interval.safeWindow
  | 2 => Interval.bounded 0 1000000
  | _ => Interval.const 0

/-- Sample SSA expression: `let x3 = (v0 - v1) in if v2 ≤ 1000000 then (v2 * v2) + (-v1) else v0`. -/
def sampleExpr : Expr :=
  .letIn 3 (.sub (.var 0) (.var 1))
    (.iteLe (.var 2) (.lit 1000000)
      (.add (.mul (.var 2) (.var 2)) (.neg (.var 1)))
      (.var 0))

/-- Witness 3: The narrowing pass emits unboxed `ReprKind.i64` for every
    arithmetic node of `sampleExpr` when intervals fit `[-2^62, 2^62 - 1]`. -/
theorem witness_sampleExpr_narrowed_to_i64 :
    narrowExpr sampleAEnvSafe sampleExpr =
      .letIn 3 (.sub .i64 (.var 0) (.var 1))
        (.iteLe (.var 2) (.lit .i64 1000000)
          (.add .i64 (.mul .i64 (.var 2) (.var 2)) (.neg .i64 (.var 1)))
          (.var 0)) := by
  rfl

/-- Witness 4: Checked, wrapping `i64`, and BigInt evaluations of `sampleExpr`
    all agree identically on `4611687018427387904`. -/
theorem witness_sampleExpr_exec_agreement :
    evalBig sampleEnvSafe sampleExpr = 4611687018427387904 ∧
    evalNarrowWrap sampleEnvSafe (narrowExpr sampleAEnvSafe sampleExpr) = 4611687018427387904 ∧
    evalNarrowChecked sampleEnvSafe (narrowExpr sampleAEnvSafe sampleExpr) = some 4611687018427387904 := by
  decide

/-- Witness 5: When an operand's interval is unbounded (`top`), `narrowExpr`
    safely falls back to `ReprKind.bigInt` without overflowing. -/
def sampleAEnvTop : Nat → Interval
  | _ => Interval.top

theorem witness_fallback_to_bigInt :
    narrowExpr sampleAEnvTop (.add (.var 0) (.var 1)) =
      .add .bigInt (.var 0) (.var 1) := by
  rfl

/-- Witness 6: Concrete loop accumulation witness matching BigInt and `i64`. -/
theorem witness_loop_accum :
    loopAccumI64 (-4000000000000000000) 1000000000000000000 8 =
      loopAccumBig (-4000000000000000000) 1000000000000000000 8 ∧
    loopAccumI64 (-4000000000000000000) 1000000000000000000 8 = 4000000000000000000 := by
  decide

/-! ## Section 6: Negative Counterexample Theorems (Tightness & Necessity) -/

/-- Counterexample 1 (Lower-Bound Tightness of `-2^62`):
    Stepping just 1 below `SAFE_MIN` (`x = -2^62 - 1`) with `y = SAFE_MIN`
    causes signed 64-bit underflow: `x + y = -2^63 - 1` wraps to `I64_MAX`,
    disagreeing with BigInt addition. -/
theorem counterexample_below_safe_min_add_overflow :
    ∃ x y : Int,
      ¬ InSafeWindow x ∧
      InSafeWindow y ∧
      x = SAFE_MIN - 1 ∧
      i64Add x y = I64_MAX ∧
      i64Add x y ≠ x + y := by
  refine ⟨SAFE_MIN - 1, SAFE_MIN, ?_, ?_, rfl, ?_, ?_⟩
  · unfold InSafeWindow SAFE_MIN SAFE_MAX; omega
  · unfold InSafeWindow SAFE_MIN SAFE_MAX; omega
  · decide
  · decide

/-- Counterexample 2 (Upper-Bound Tightness of `2^62 - 1` on Addition):
    Stepping just 1 above `SAFE_MAX` (`x = 2^62`, `y = 2^62`) causes signed
    64-bit overflow: `x + y = 2^63` wraps to `I64_MIN`, disagreeing with
    BigInt addition. -/
theorem counterexample_above_safe_max_add_overflow :
    ∃ x y : Int,
      ¬ InSafeWindow x ∧
      ¬ InSafeWindow y ∧
      x = SAFE_MAX + 1 ∧
      y = SAFE_MAX + 1 ∧
      i64Add x y = I64_MIN ∧
      i64Add x y ≠ x + y := by
  refine ⟨SAFE_MAX + 1, SAFE_MAX + 1, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · unfold InSafeWindow SAFE_MIN SAFE_MAX; omega
  · unfold InSafeWindow SAFE_MIN SAFE_MAX; omega
  · decide
  · decide

/-- Counterexample 3 (Single-Operand Upper-Bound Tightness on Subtraction):
    Even with `y = SAFE_MIN` inside the safe window, stepping `x` just 1 above
    `SAFE_MAX` (`x = 2^62`) causes `x - y = 2^63` to wrap to `I64_MIN`. -/
theorem counterexample_above_safe_max_sub_overflow :
    ∃ x y : Int,
      ¬ InSafeWindow x ∧
      InSafeWindow y ∧
      x = SAFE_MAX + 1 ∧
      i64Sub x y = I64_MIN ∧
      i64Sub x y ≠ x - y := by
  refine ⟨SAFE_MAX + 1, SAFE_MIN, ?_, ?_, rfl, ?_, ?_⟩
  · unfold InSafeWindow SAFE_MIN SAFE_MAX; omega
  · unfold InSafeWindow SAFE_MIN SAFE_MAX; omega
  · decide
  · decide

/-- Counterexample 4 (Negation Overflow Outside `[-2^62, 2^62 - 1]`):
    `I64_MIN = -2^63` is representable in `i64`, yet lies outside
    `[-2^62, 2^62 - 1]` and overflows under `i64Neg` (`i64Neg I64_MIN = I64_MIN ≠ 2^63`). -/
theorem counterexample_neg_overflow_at_i64_min :
    ∃ x : Int,
      InI64 x ∧
      ¬ InSafeWindow x ∧
      i64Neg x = I64_MIN ∧
      i64Neg x ≠ -x := by
  refine ⟨I64_MIN, ?_, ?_, ?_, ?_⟩
  · unfold InI64 I64_MIN I64_MAX; omega
  · unfold InSafeWindow I64_MIN SAFE_MIN SAFE_MAX; omega
  · decide
  · decide

/-- Counterexample 5 (Safe Window Alone Is Insufficient for Multiplication):
    Both `x = 2^32` and `y = 2^32` lie strictly inside `[-2^62, 2^62 - 1]`,
    yet `x * y = 2^64` wraps to `0 ≠ 2^64`. This proves why `narrowExpr` must
    check `fitsI64 (ivMul iv1 iv2)` for multiplication rather than `fitsSafe`. -/
theorem counterexample_mul_overflow_inside_safe_window :
    ∃ x y : Int,
      InSafeWindow x ∧
      InSafeWindow y ∧
      i64Mul x y = 0 ∧
      i64Mul x y ≠ x * y := by
  refine ⟨2 ^ 32, 2 ^ 32, ?_, ?_, ?_, ?_⟩
  · unfold InSafeWindow SAFE_MIN SAFE_MAX; omega
  · unfold InSafeWindow SAFE_MIN SAFE_MAX; omega
  · decide
  · decide

/-- Counterexample 6 (Unsoundness of Unguarded Narrowing):
    A naive compiler pass that lowers `Expr.add` to `NarrowExpr.add .i64`
    without verifying interval bounds breaks semantic preservation on
    out-of-window inputs (`v0 = 2^62, v1 = 2^62`): checked execution traps
    with `none` and wrapping hardware execution diverges from BigInt. -/
theorem counterexample_unguarded_narrowing_unsound :
    ∃ (env : Nat → Int) (e : Expr) (bad : NarrowExpr),
      evalNarrowChecked env bad = none ∧
      evalNarrowWrap env bad ≠ evalBig env e := by
  let env : Nat → Int := fun k => if k = 0 then SAFE_MAX + 1 else SAFE_MAX + 1
  let e : Expr := .add (.var 0) (.var 1)
  let bad : NarrowExpr := .add .i64 (.var 0) (.var 1)
  refine ⟨env, e, bad, ?_, ?_⟩
  · decide
  · decide

end ZedVerify.BoundedI64RangeNarrowNoOverflowSound
