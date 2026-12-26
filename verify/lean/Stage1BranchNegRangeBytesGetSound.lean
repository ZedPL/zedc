/-
  Wave 58 — CLAUDE S60 Branch-Narrowed Subtraction (`c - x`, `-x`),
  Unreachable Const Pruning & `Bytes.get` Guard Soundness
  (`verify/lean/Stage1BranchNegRangeBytesGetSound.lean`).

  Zero-trust Lean 4.36 formalization (pure Lean 4 core + `Init`, zero external
  imports) of Stage 1 S60:
  1. Closed integer interval abstract domain over signed 64-bit integers
     (`[I64_MIN, I64_MAX]`), branch guard narrowing (`<`, `<=`, `>`, `>=`,
     `=`, `!=`, conjunctions), monotonicity, and `else`-branch negation.
  2. Overflow-safe interval arithmetic for `-x` and `c - x` under `x < 0`
     branch guards, explicitly handling the `I64_MIN` (`-2^63`) overflow
     boundary (`-I64_MIN = I64_MAX + 1`), including negative counterexamples
     proving naive unguarded clamping is unsound.
  3. Unreachable constant pruning: proving that an empty intersection between
     a caller constant `[k, k]` and a branch guard holds iff the constant
     contradicts the guard, plus full semantic preservation of dead-branch pruning.
  4. `Bytes.get(i)` guard equivalence to `[int].get(i)`: identical bounds
     predicate (`0 <= i /\ i < len`), exact value correspondence under
     `Bytes.toIntArray`, static interval bounds-check elimination, and
     negative/out-of-bounds rejection properties.
  5. End-to-end S60 integration connecting branch-narrowed subtraction,
     unreachable constant pruning, and `Bytes.get` / `[int].get` bounds safety.
-/

namespace ZedVerify.Stage1BranchNegRangeBytesGetSound

/-! ## 1. Signed 64-Bit Domain, Closed Intervals, and Branch Guard Narrowing -/

/-- Minimum signed 64-bit integer: `-2^63`. -/
def I64_MIN : Int := -9223372036854775808

/-- Maximum signed 64-bit integer: `2^63 - 1`. -/
def I64_MAX : Int := 9223372036854775807

/-- Membership predicate for signed 64-bit integers. -/
def InI64 (z : Int) : Prop := I64_MIN ≤ z ∧ z ≤ I64_MAX

/-- Closed integer interval `[lo, hi]`. Empty iff `lo > hi`. -/
structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Concrete membership in a closed interval. -/
def Interval.contains (iv : Interval) (z : Int) : Prop :=
  iv.lo ≤ z ∧ z ≤ iv.hi

/-- Decidable emptiness check (`lo > hi`). -/
def Interval.isEmpty (iv : Interval) : Bool :=
  decide (iv.lo > iv.hi)

/-- Full signed 64-bit integer interval `[I64_MIN, I64_MAX]`. -/
def Interval.topI64 : Interval :=
  ⟨I64_MIN, I64_MAX⟩

/-- Singleton interval `[c, c]` representing a known constant `c`. -/
def Interval.const (c : Int) : Interval :=
  ⟨c, c⟩

/-- Interval intersection `[max a.lo b.lo, min a.hi b.hi]`. -/
def Interval.intersect (a b : Interval) : Interval :=
  ⟨max a.lo b.lo, min a.hi b.hi⟩

/-- Branch condition AST over a single integer variable `x`. -/
inductive BranchGuard where
  | lt (k : Int)
  | le (k : Int)
  | gt (k : Int)
  | ge (k : Int)
  | eq (k : Int)
  | ne (k : Int)
  | and (g₁ g₂ : BranchGuard)
  deriving DecidableEq, Repr

/-- Concrete semantics of a branch guard at integer value `x`. -/
def evalGuard : BranchGuard → Int → Prop
  | .lt k, x => x < k
  | .le k, x => x ≤ k
  | .gt k, x => x > k
  | .ge k, x => x ≥ k
  | .eq k, x => x = k
  | .ne k, x => x ≠ k
  | .and g₁ g₂, x => evalGuard g₁ x ∧ evalGuard g₂ x

/-- Boolean evaluator for `BranchGuard`. -/
def evalGuardBool : BranchGuard → Int → Bool
  | .lt k, x => decide (x < k)
  | .le k, x => decide (x ≤ k)
  | .gt k, x => decide (x > k)
  | .ge k, x => decide (x ≥ k)
  | .eq k, x => decide (x = k)
  | .ne k, x => decide (x ≠ k)
  | .and g₁ g₂, x => evalGuardBool g₁ x && evalGuardBool g₂ x

/-- Logical negation of an atomic guard (for `else`-branch narrowing). -/
def negGuardAtom : BranchGuard → Option BranchGuard
  | .lt k => some (.ge k)
  | .le k => some (.gt k)
  | .gt k => some (.le k)
  | .ge k => some (.lt k)
  | .eq k => some (.ne k)
  | .ne k => some (.eq k)
  | .and _ _ => none

/-- Abstract interval narrowing under a branch guard `g`. -/
def narrowInterval (iv : Interval) : BranchGuard → Interval
  | .lt k => ⟨iv.lo, min iv.hi (k - 1)⟩
  | .le k => ⟨iv.lo, min iv.hi k⟩
  | .gt k => ⟨max iv.lo (k + 1), iv.hi⟩
  | .ge k => ⟨max iv.lo k, iv.hi⟩
  | .eq k => iv.intersect (Interval.const k)
  | .ne k =>
    if iv.lo = k then ⟨k + 1, iv.hi⟩
    else if iv.hi = k then ⟨iv.lo, k - 1⟩
    else iv
  | .and g₁ g₂ => narrowInterval (narrowInterval iv g₁) g₂

/-- Narrowing for the `else` branch of a guard `g`. -/
def narrowElse (iv : Interval) (g : BranchGuard) : Interval :=
  match negGuardAtom g with
  | some ng => narrowInterval iv ng
  | none => iv

/-- Theorem 1: `evalGuardBool` agrees exactly with `evalGuard`. -/
theorem evalGuardBool_iff (g : BranchGuard) (x : Int) :
    evalGuardBool g x = true ↔ evalGuard g x := by
  induction g with
  | lt k => simp [evalGuardBool, evalGuard]
  | le k => simp [evalGuardBool, evalGuard]
  | gt k => simp [evalGuardBool, evalGuard]
  | ge k => simp [evalGuardBool, evalGuard]
  | eq k => simp [evalGuardBool, evalGuard]
  | ne k => simp [evalGuardBool, evalGuard]
  | and g₁ g₂ ih₁ ih₂ =>
    simp [evalGuardBool, evalGuard, Bool.and_eq_true, ih₁, ih₂]

/-- Theorem 2: Interval intersection is exact for membership. -/
theorem intersect_contains_iff (a b : Interval) (z : Int) :
    (a.intersect b).contains z ↔ a.contains z ∧ b.contains z := by
  simp only [Interval.intersect, Interval.contains]
  omega

/-- Theorem 3: `isEmpty` holds if and only if no integer lies in the interval. -/
theorem isEmpty_iff_no_member (iv : Interval) :
    iv.isEmpty = true ↔ ∀ z : Int, ¬ iv.contains z := by
  simp only [Interval.isEmpty, Interval.contains, decide_eq_true_eq]
  constructor
  · intro h z hz
    omega
  · intro h
    by_cases hle : iv.lo ≤ iv.hi
    · exfalso
      exact h iv.lo ⟨Int.le_refl iv.lo, hle⟩
    · omega

/-- Theorem 4: Narrowing never widens an interval (`lo` only increases, `hi` only decreases). -/
theorem narrowInterval_shrink (iv : Interval) (g : BranchGuard) :
    iv.lo ≤ (narrowInterval iv g).lo ∧ (narrowInterval iv g).hi ≤ iv.hi := by
  induction g generalizing iv with
  | lt k => simp only [narrowInterval]; omega
  | le k => simp only [narrowInterval]; omega
  | gt k => simp only [narrowInterval]; omega
  | ge k => simp only [narrowInterval]; omega
  | eq k => simp only [narrowInterval, Interval.intersect, Interval.const]; omega
  | ne k =>
    simp only [narrowInterval]
    split
    · dsimp only; omega
    · split
      · dsimp only; omega
      · exact ⟨Int.le_refl _, Int.le_refl _⟩
  | and g₁ g₂ ih₁ ih₂ =>
    simp only [narrowInterval]
    have h1 := ih₁ iv
    have h2 := ih₂ (narrowInterval iv g₁)
    omega

/-- Theorem 5: Soundness of `narrowInterval` for every `BranchGuard`. -/
theorem narrowInterval_sound (iv : Interval) (g : BranchGuard) (x : Int)
    (hmem : iv.contains x) (hg : evalGuard g x) :
    (narrowInterval iv g).contains x := by
  induction g generalizing iv with
  | lt k => simp only [narrowInterval, Interval.contains, evalGuard] at *; omega
  | le k => simp only [narrowInterval, Interval.contains, evalGuard] at *; omega
  | gt k => simp only [narrowInterval, Interval.contains, evalGuard] at *; omega
  | ge k => simp only [narrowInterval, Interval.contains, evalGuard] at *; omega
  | eq k =>
    simp only [narrowInterval, Interval.intersect, Interval.const, Interval.contains, evalGuard] at *
    omega
  | ne k =>
    simp only [narrowInterval, Interval.contains, evalGuard] at *
    split
    · dsimp only; omega
    · split
      · dsimp only; omega
      · exact hmem
  | and g₁ g₂ ih₁ ih₂ =>
    simp only [narrowInterval, evalGuard] at *
    exact ih₂ (narrowInterval iv g₁) (ih₁ iv hmem hg.1) hg.2

/-- Theorem 6: Soundness of `negGuardAtom` for all atomic guards. -/
theorem negGuardAtom_sound (g ng : BranchGuard) (x : Int)
    (h : negGuardAtom g = some ng) :
    evalGuard ng x ↔ ¬ evalGuard g x := by
  cases g with
  | lt k => simp only [negGuardAtom, Option.some.injEq] at h; subst h; simp only [evalGuard]; omega
  | le k => simp only [negGuardAtom, Option.some.injEq] at h; subst h; simp only [evalGuard]; omega
  | gt k => simp only [negGuardAtom, Option.some.injEq] at h; subst h; simp only [evalGuard]; omega
  | ge k => simp only [negGuardAtom, Option.some.injEq] at h; subst h; simp only [evalGuard]; omega
  | eq k => simp only [negGuardAtom, Option.some.injEq] at h; subst h; simp only [evalGuard]
  | ne k => simp only [negGuardAtom, Option.some.injEq] at h; subst h; simp only [evalGuard]; omega
  | and _ _ => simp [negGuardAtom] at h

/-- Theorem 7: Soundness of `narrowElse` when the guard evaluates to false. -/
theorem narrowElse_sound (iv : Interval) (g : BranchGuard) (x : Int)
    (hmem : iv.contains x) (hng : ¬ evalGuard g x) :
    (narrowElse iv g).contains x := by
  unfold narrowElse
  cases h : negGuardAtom g with
  | none => exact hmem
  | some ng =>
    have hsat : evalGuard ng x := (negGuardAtom_sound g ng x h).2 hng
    exact narrowInterval_sound iv ng x hmem hsat

/-- Theorem 8: Narrowing `topI64` by `x < 0` yields exactly `[I64_MIN, -1]`. -/
theorem narrow_topI64_lt_zero :
    narrowInterval Interval.topI64 (.lt 0) = ⟨I64_MIN, -1⟩ := by
  decide

/-! ## 2. Branch-Narrowed Subtraction (`c - x`, `-x`) & `I64_MIN` Overflow Safety -/

/-- Exact arbitrary-precision interval negation: `-[lo, hi] = [-hi, -lo]`. -/
def intervalNeg (iv : Interval) : Interval :=
  ⟨-iv.hi, -iv.lo⟩

/-- Exact arbitrary-precision constant subtraction: `c - [lo, hi] = [c - hi, c - lo]`. -/
def intervalSubConst (c : Int) (iv : Interval) : Interval :=
  ⟨c - iv.hi, c - iv.lo⟩

/-- Overflow-checked 64-bit abstract result for unary negation and `c - x`. -/
inductive CheckedInterval where
  | safe (iv : Interval)
  | mayOverflow (mathIv : Interval)
  deriving DecidableEq, Repr

/-- Checked 64-bit interval transfer for `-x`. -/
def checkedNegI64 (iv : Interval) : CheckedInterval :=
  if iv.isEmpty then
    .safe iv
  else
    let r := intervalNeg iv
    if I64_MIN ≤ r.lo ∧ r.hi ≤ I64_MAX then .safe r else .mayOverflow r

/-- Checked 64-bit interval transfer for `c - x`. -/
def checkedSubConstI64 (c : Int) (iv : Interval) : CheckedInterval :=
  if iv.isEmpty then
    .safe iv
  else
    let r := intervalSubConst c iv
    if I64_MIN ≤ r.lo ∧ r.hi ≤ I64_MAX then .safe r else .mayOverflow r

/-- Concrete checked 64-bit negation (returns `none` on `I64_MIN` overflow). -/
def checkedNegVal (x : Int) : Option Int :=
  if I64_MIN ≤ -x ∧ -x ≤ I64_MAX then some (-x) else none

/-- Concrete checked 64-bit subtraction `c - x` (returns `none` on overflow). -/
def checkedSubVal (c x : Int) : Option Int :=
  if I64_MIN ≤ c - x ∧ c - x ≤ I64_MAX then some (c - x) else none

/-- Two's complement 64-bit wrapping arithmetic (`mod 2^64` mapped to `[-2^63, 2^63-1]`). -/
def wrapI64 (z : Int) : Int :=
  let m : Int := 18446744073709551616
  let r := z % m
  if r > I64_MAX then r - m else r

/-- Theorem 9: Mathematical soundness of `intervalNeg`. -/
theorem intervalNeg_sound (iv : Interval) (x : Int) (h : iv.contains x) :
    (intervalNeg iv).contains (-x) := by
  simp only [intervalNeg, Interval.contains] at *
  omega

/-- Theorem 10: Mathematical soundness of `intervalSubConst`. -/
theorem intervalSubConst_sound (c : Int) (iv : Interval) (x : Int) (h : iv.contains x) :
    (intervalSubConst c iv).contains (c - x) := by
  simp only [intervalSubConst, Interval.contains] at *
  omega

/-- Theorem 11: Soundness of `checkedNegI64`: `.safe r` guarantees no overflow and containment. -/
theorem checkedNegI64_sound (iv r : Interval) (x : Int)
    (hsafe : checkedNegI64 iv = .safe r) (hmem : iv.contains x) :
    checkedNegVal x = some (-x) ∧ r.contains (-x) ∧ InI64 (-x) := by
  unfold checkedNegI64 at hsafe
  cases hempty : iv.isEmpty with
  | true =>
    exfalso
    exact (isEmpty_iff_no_member iv).1 hempty x hmem
  | false =>
    simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hsafe
    split at hsafe
    · rename_i hbounds
      injection hsafe with hr
      subst hr
      have hneg := intervalNeg_sound iv x hmem
      have hi64 : InI64 (-x) := by
        simp only [InI64, intervalNeg, Interval.contains] at *
        omega
      refine ⟨?_, hneg, hi64⟩
      simp only [checkedNegVal]
      simp [hi64.1, hi64.2]
    · cases hsafe

/-- Theorem 12: Soundness of `checkedSubConstI64`: `.safe r` guarantees no overflow and containment. -/
theorem checkedSubConstI64_sound (c : Int) (iv r : Interval) (x : Int)
    (hsafe : checkedSubConstI64 c iv = .safe r) (hmem : iv.contains x) :
    checkedSubVal c x = some (c - x) ∧ r.contains (c - x) ∧ InI64 (c - x) := by
  unfold checkedSubConstI64 at hsafe
  cases hempty : iv.isEmpty with
  | true =>
    exfalso
    exact (isEmpty_iff_no_member iv).1 hempty x hmem
  | false =>
    simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hsafe
    split at hsafe
    · rename_i hbounds
      injection hsafe with hr
      subst hr
      have hsub := intervalSubConst_sound c iv x hmem
      have hi64 : InI64 (c - x) := by
        simp only [InI64, intervalSubConst, Interval.contains] at *
        omega
      refine ⟨?_, hsub, hi64⟩
      simp only [checkedSubVal]
      simp [hi64.1, hi64.2]
    · cases hsafe

/-- Theorem 13: Exact equivalence between `0 - x` and `-x` in checked interval arithmetic. -/
theorem checkedSubConst_zero_eq_checkedNeg (iv : Interval) :
    checkedSubConstI64 0 iv = checkedNegI64 iv := by
  unfold checkedSubConstI64 checkedNegI64 intervalSubConst intervalNeg
  simp

/-- Theorem 14: Under `x < 0 ∧ x > I64_MIN`, `-x` is strictly positive and overflow-free `[1, I64_MAX]`. -/
theorem neg_under_lt_zero_and_gt_min_safe :
    checkedNegI64 (narrowInterval Interval.topI64 (.and (.lt 0) (.gt I64_MIN))) =
      .safe ⟨1, I64_MAX⟩ := by
  decide

/-- Theorem 15: Concrete consequence of Theorem 14 for any `x ∈ topI64` with `x < 0 ∧ x > I64_MIN`. -/
theorem neg_under_lt_zero_and_gt_min_concrete (x : Int)
    (hi64 : InI64 x) (hlt : x < 0) (hgt : x > I64_MIN) :
    checkedNegVal x = some (-x) ∧ 1 ≤ -x ∧ -x ≤ I64_MAX := by
  have hmem : (narrowInterval Interval.topI64 (.and (.lt 0) (.gt I64_MIN))).contains x :=
    narrowInterval_sound Interval.topI64 (.and (.lt 0) (.gt I64_MIN)) x hi64 ⟨hlt, hgt⟩
  have hres := checkedNegI64_sound _ ⟨1, I64_MAX⟩ x neg_under_lt_zero_and_gt_min_safe hmem
  exact ⟨hres.1, hres.2.1.1, hres.2.1.2⟩

/-- Theorem 16 (Negative/Counterexample): Under `x < 0` alone on `topI64`, `-x` MUST report
    `.mayOverflow`, witnessed concretely by `x = I64_MIN`. -/
theorem neg_under_lt_zero_only_mayOverflow :
    checkedNegI64 (narrowInterval Interval.topI64 (.lt 0)) =
      .mayOverflow ⟨1, I64_MAX + 1⟩ ∧
    evalGuard (.lt 0) I64_MIN ∧
    checkedNegVal I64_MIN = none := by
  refine ⟨by decide, ?_, by decide⟩
  unfold evalGuard I64_MIN
  omega

/-- Theorem 17: For `c = -1` and `x < 0` on `topI64`, `(-1) - x` NEVER overflows, even at `I64_MIN`. -/
theorem subConst_neg_one_under_lt_zero_safe :
    checkedSubConstI64 (-1) (narrowInterval Interval.topI64 (.lt 0)) =
      .safe ⟨0, I64_MAX⟩ := by
  decide

/-- Theorem 18 (Negative/Counterexample): For any `c ≥ 0`, `c - x` under `x < 0` alone on `topI64`
    overflows at `x = I64_MIN`, so `checkedSubConstI64` returns `.mayOverflow`. -/
theorem subConst_nonneg_under_lt_zero_mayOverflow (c : Int) (hc : 0 ≤ c) :
    checkedSubConstI64 c (narrowInterval Interval.topI64 (.lt 0)) =
      .mayOverflow ⟨c + 1, c - I64_MIN⟩ ∧
    checkedSubVal c I64_MIN = none := by
  have hnar : narrowInterval Interval.topI64 (.lt 0) = ⟨I64_MIN, -1⟩ := narrow_topI64_lt_zero
  rw [hnar]
  constructor
  · unfold checkedSubConstI64 intervalSubConst Interval.isEmpty I64_MIN I64_MAX
    have h1 : ¬ ((-9223372036854775808 : Int) > -1) := by omega
    have h2 : ¬ (-9223372036854775808 ≤ c - -1 ∧ c - -9223372036854775808 ≤ 9223372036854775807) := by
      omega
    simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte, h2]
    congr 1
  · unfold checkedSubVal I64_MIN I64_MAX
    have hbad : ¬ (-9223372036854775808 ≤ c - -9223372036854775808 ∧
        c - -9223372036854775808 ≤ 9223372036854775807) := by omega
    simp only [hbad, ↓reduceIte]

/-- Theorem 19: General overflow-free condition for `c - x` over a bounded interval `[lo, hi]`. -/
theorem subConst_bounded_interval_safe (c lo hi : Int)
    (hvalid : lo ≤ hi)
    (hlo : I64_MIN ≤ c - hi)
    (hhi : c - lo ≤ I64_MAX) :
    checkedSubConstI64 c ⟨lo, hi⟩ = .safe ⟨c - hi, c - lo⟩ := by
  unfold checkedSubConstI64 intervalSubConst Interval.isEmpty
  have hne : ¬ (lo > hi) := by omega
  simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, hlo, hhi, and_self]

/-- Theorem 20 (Negative/Counterexample): A buggy naive rule that clamps `-x` under `x < 0`
    to `[1, I64_MAX]` without checking `x > I64_MIN` is unsound both mathematically and in
    wrapping 64-bit two's complement arithmetic at `x = I64_MIN`. -/
theorem buggy_clamp_neg_under_lt_zero_unsound :
    let clamped : Interval := ⟨1, I64_MAX⟩
    InI64 I64_MIN ∧
    evalGuard (.lt 0) I64_MIN ∧
    ¬ clamped.contains (-I64_MIN) ∧
    wrapI64 (-I64_MIN) = I64_MIN ∧
    ¬ clamped.contains (wrapI64 (-I64_MIN)) := by
  have hwrap : wrapI64 (-I64_MIN) = I64_MIN := by decide
  refine ⟨?_, ?_, ?_, hwrap, ?_⟩
  · unfold InI64 I64_MIN I64_MAX; omega
  · unfold evalGuard I64_MIN; omega
  · unfold Interval.contains I64_MIN I64_MAX; dsimp only; omega
  · rw [hwrap]; unfold Interval.contains I64_MIN I64_MAX; dsimp only; omega

/-! ## 3. Unreachable Constant Pruning (Empty Intersection with Contradictory Guard) -/

/-- Branch-unreachability check: true iff narrowing `iv` by `g` yields an empty interval. -/
def isBranchUnreachable (iv : Interval) (g : BranchGuard) : Bool :=
  (narrowInterval iv g).isEmpty

/-- Small expression IR with branch guards, unary negation, and constant subtraction. -/
inductive BranchExpr where
  | ret (v : Int)
  | negVar
  | subConstVar (c : Int)
  | ifGuard (g : BranchGuard) (thenBr elseBr : BranchExpr)
  deriving DecidableEq, Repr

/-- Concrete evaluation of `BranchExpr` at integer `x`. -/
def evalBranchExpr : BranchExpr → Int → Int
  | .ret v, _ => v
  | .negVar, x => -x
  | .subConstVar c, x => c - x
  | .ifGuard g t f, x =>
    if evalGuardBool g x then evalBranchExpr t x else evalBranchExpr f x

/-- Interval-guided unreachable-branch pruner. -/
def pruneBranchExpr (iv : Interval) : BranchExpr → BranchExpr
  | .ret v => .ret v
  | .negVar => .negVar
  | .subConstVar c => .subConstVar c
  | .ifGuard g t f =>
    let ivThen := narrowInterval iv g
    let ivElse := narrowElse iv g
    if ivThen.isEmpty then
      pruneBranchExpr ivElse f
    else if ivElse.isEmpty then
      pruneBranchExpr ivThen t
    else
      .ifGuard g (pruneBranchExpr ivThen t) (pruneBranchExpr ivElse f)

/-- Theorem 21: If a caller constant `k` contradicts `g`, narrowing `[k, k]` by `g` is empty. -/
theorem const_contradicts_guard_empty (k : Int) (g : BranchGuard)
    (hcontra : ¬ evalGuard g k) :
    (narrowInterval (Interval.const k) g).isEmpty = true := by
  induction g with
  | lt m =>
    unfold narrowInterval Interval.const Interval.isEmpty
    simp only [evalGuard] at hcontra
    simp only [decide_eq_true_eq]
    omega
  | le m =>
    unfold narrowInterval Interval.const Interval.isEmpty
    simp only [evalGuard] at hcontra
    simp only [decide_eq_true_eq]
    omega
  | gt m =>
    unfold narrowInterval Interval.const Interval.isEmpty
    simp only [evalGuard] at hcontra
    simp only [decide_eq_true_eq]
    omega
  | ge m =>
    unfold narrowInterval Interval.const Interval.isEmpty
    simp only [evalGuard] at hcontra
    simp only [decide_eq_true_eq]
    omega
  | eq m =>
    unfold narrowInterval Interval.intersect Interval.const Interval.isEmpty
    simp only [evalGuard] at hcontra
    simp only [decide_eq_true_eq]
    omega
  | ne m =>
    unfold narrowInterval Interval.const Interval.isEmpty
    simp only [evalGuard] at hcontra
    have hkm : k = m := by omega
    subst hkm
    simp only [↓reduceIte, decide_eq_true_eq]
    omega
  | and g₁ g₂ ih₁ ih₂ =>
    simp only [narrowInterval, evalGuard] at *
    by_cases h1 : evalGuard g₁ k
    · have h2 : ¬ evalGuard g₂ k := fun h2 => hcontra ⟨h1, h2⟩
      have hmem1 : (narrowInterval (Interval.const k) g₁).contains k :=
        narrowInterval_sound (Interval.const k) g₁ k ⟨Int.le_refl k, Int.le_refl k⟩ h1
      have hsh1 := narrowInterval_shrink (Interval.const k) g₁
      have heq1 : narrowInterval (Interval.const k) g₁ = Interval.const k := by
        cases hres : narrowInterval (Interval.const k) g₁ with
        | mk lo hi =>
          rw [hres] at hmem1 hsh1
          simp only [Interval.contains, Interval.const] at *
          congr <;> omega
      rw [heq1]
      exact ih₂ h2
    · have hempty1 : (narrowInterval (Interval.const k) g₁).isEmpty = true := ih₁ h1
      rw [isEmpty_iff_no_member] at hempty1 ⊢
      intro z hz
      have hm := narrowInterval_shrink (narrowInterval (Interval.const k) g₁) g₂
      unfold Interval.contains at hz
      exact hempty1 z ⟨by omega, by omega⟩

/-- Theorem 22: Exact biconditional for caller-constant branch unreachability. -/
theorem const_guard_empty_iff_contradiction (k : Int) (g : BranchGuard) :
    isBranchUnreachable (Interval.const k) g = true ↔ ¬ evalGuard g k := by
  unfold isBranchUnreachable
  constructor
  · intro hempty hsat
    have hmem := narrowInterval_sound (Interval.const k) g k ⟨Int.le_refl k, Int.le_refl k⟩ hsat
    exact (isEmpty_iff_no_member _).1 hempty k hmem
  · exact const_contradicts_guard_empty k g

/-- Theorem 23: General soundness of unreachable-branch detection for arbitrary intervals. -/
theorem unreachable_branch_never_taken (iv : Interval) (g : BranchGuard) (x : Int)
    (hunreach : isBranchUnreachable iv g = true) (hmem : iv.contains x) :
    ¬ evalGuard g x := by
  intro hg
  have hmem' := narrowInterval_sound iv g x hmem hg
  exact (isEmpty_iff_no_member _).1 hunreach x hmem'

/-- Theorem 24: Full semantic preservation of `pruneBranchExpr`. -/
theorem pruneBranchExpr_sound (e : BranchExpr) (iv : Interval) (x : Int)
    (hmem : iv.contains x) :
    evalBranchExpr (pruneBranchExpr iv e) x = evalBranchExpr e x := by
  induction e generalizing iv with
  | ret v => rfl
  | negVar => rfl
  | subConstVar c => rfl
  | ifGuard g t f iht ihf =>
    simp only [pruneBranchExpr]
    split
    · rename_i hThenEmpty
      have hng : ¬ evalGuard g x :=
        unreachable_branch_never_taken iv g x hThenEmpty hmem
      have hbf : evalGuardBool g x = false := by
        cases hb : evalGuardBool g x with
        | false => rfl
        | true => exfalso; exact hng ((evalGuardBool_iff g x).1 hb)
      simp only [evalBranchExpr, hbf, Bool.false_eq_true, ↓reduceIte]
      exact ihf (narrowElse iv g) (narrowElse_sound iv g x hmem hng)
    · rename_i hThenNotEmpty
      split
      · rename_i hElseEmpty
        have hg : evalGuard g x := by
          by_cases hgx : evalGuard g x
          · exact hgx
          · exfalso
            have hmemE := narrowElse_sound iv g x hmem hgx
            exact (isEmpty_iff_no_member _).1 hElseEmpty x hmemE
        have hbt : evalGuardBool g x = true := (evalGuardBool_iff g x).2 hg
        simp only [evalBranchExpr, hbt, ↓reduceIte]
        exact iht (narrowInterval iv g) (narrowInterval_sound iv g x hmem hg)
      · rename_i hElseNotEmpty
        simp only [evalBranchExpr]
        cases hb : evalGuardBool g x with
        | true =>
          simp only [↓reduceIte]
          have hg := (evalGuardBool_iff g x).1 hb
          exact iht (narrowInterval iv g) (narrowInterval_sound iv g x hmem hg)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hng : ¬ evalGuard g x := fun hg => by
            have := (evalGuardBool_iff g x).2 hg
            rw [hb] at this
            cases this
          exact ihf (narrowElse iv g) (narrowElse_sound iv g x hmem hng)

/-- Theorem 25: Caller constant `k ≥ 0` prunes `if x < 0 then thenBr else ret v` directly to `ret v`. -/
theorem prune_const_nonneg_contradicts_lt_zero (k v : Int) (thenBr : BranchExpr) (hk : 0 ≤ k) :
    pruneBranchExpr (Interval.const k) (.ifGuard (.lt 0) thenBr (.ret v)) = .ret v := by
  have hempty : (narrowInterval (Interval.const k) (.lt 0)).isEmpty = true := by
    apply const_contradicts_guard_empty k (.lt 0)
    simp only [evalGuard]
    omega
  simp [pruneBranchExpr, hempty]

/-- Theorem 26 (Negative/Rejection): A non-contradictory interval `[-5, 5]` does NOT prune either
    arm of `if x < 0`, preserving both branches. -/
theorem non_contradictory_interval_not_pruned :
    isBranchUnreachable ⟨-5, 5⟩ (.lt 0) = false ∧
    (narrowElse ⟨-5, 5⟩ (.lt 0)).isEmpty = false ∧
    pruneBranchExpr ⟨-5, 5⟩ (.ifGuard (.lt 0) .negVar (.ret 0)) =
      .ifGuard (.lt 0) .negVar (.ret 0) := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## 4. `Bytes.get(i)` Guard Equivalence to `[int].get(i)` -/

/-- Byte buffer modeled as a finite sequence of `UInt8` values. -/
structure Bytes where
  data : List UInt8
  deriving DecidableEq, Repr

/-- Length of a `Bytes` buffer. -/
def Bytes.len (b : Bytes) : Nat :=
  b.data.length

/-- Canonical Stage 1 bounds-guard predicate shared by `Bytes.get` and `[int].get`. -/
def inBoundsGuard (len : Nat) (i : Int) : Prop :=
  0 ≤ i ∧ i < (len : Int)

/-- BranchGuard representation of the bounds check `0 ≤ i ∧ i < len`. -/
def indexGuard (len : Nat) : BranchGuard :=
  .and (.ge 0) (.lt (len : Int))

/-- Static interval bounds check: non-empty interval fully contained in `[0, len - 1]`. -/
def intervalInBounds (len : Nat) (iv : Interval) : Bool :=
  !iv.isEmpty && decide (0 ≤ iv.lo ∧ iv.hi < (len : Int))

/-- Checked `Bytes.get(b, i)` returning `some byte` iff `inBoundsGuard b.len i`. -/
def Bytes.get (b : Bytes) (i : Int) : Option UInt8 :=
  if 0 ≤ i ∧ i < (b.data.length : Int) then
    b.data[i.toNat]?
  else
    none

/-- Checked `[int].get(arr, i)` returning `some elem` iff `inBoundsGuard arr.length i`. -/
def intArrayGet (arr : List Int) (i : Int) : Option Int :=
  if 0 ≤ i ∧ i < (arr.length : Int) then
    arr[i.toNat]?
  else
    none

/-- Widening view of `Bytes` as `[int]` (each byte widened to `0..255`). -/
def Bytes.toIntArray (b : Bytes) : List Int :=
  b.data.map (fun u => (u.toNat : Int))

/-- Helper: `i.toNat < len` whenever `0 ≤ i ∧ i < (len : Int)`. -/
private theorem int_toNat_lt_of_inBounds {len : Nat} {i : Int}
    (h : inBoundsGuard len i) : i.toNat < len := by
  unfold inBoundsGuard at h
  omega

/-- Theorem 27: `Bytes.get b i` succeeds if and only if `inBoundsGuard b.len i` holds. -/
theorem bytes_get_isSome_iff_guard (b : Bytes) (i : Int) :
    (Bytes.get b i).isSome = true ↔ inBoundsGuard b.len i := by
  unfold Bytes.get Bytes.len inBoundsGuard
  by_cases h : 0 ≤ i ∧ i < (b.data.length : Int)
  · have hlt : i.toNat < b.data.length := int_toNat_lt_of_inBounds h
    simp [h, hlt]
  · simp [h]

/-- Theorem 28: `[int].get arr i` succeeds if and only if `inBoundsGuard arr.length i` holds. -/
theorem intArray_get_isSome_iff_guard (arr : List Int) (i : Int) :
    (intArrayGet arr i).isSome = true ↔ inBoundsGuard arr.length i := by
  unfold intArrayGet inBoundsGuard
  by_cases h : 0 ≤ i ∧ i < (arr.length : Int)
  · have hlt : i.toNat < arr.length := int_toNat_lt_of_inBounds h
    simp [h, hlt]
  · simp [h]

/-- Theorem 29 (Core Guard Equivalence): For any `Bytes` and `[int]` of equal length,
    `Bytes.get b i` succeeds if and only if `[int].get arr i` succeeds. -/
theorem bytes_get_guard_equiv_intArray_get (b : Bytes) (arr : List Int) (i : Int)
    (hlen : b.len = arr.length) :
    (Bytes.get b i).isSome = true ↔ (intArrayGet arr i).isSome = true := by
  rw [bytes_get_isSome_iff_guard, intArray_get_isSome_iff_guard, hlen]

/-- Theorem 30: Exact value equivalence between `intArrayGet b.toIntArray i` and `Bytes.get b i`. -/
theorem bytes_get_value_equiv_toIntArray (b : Bytes) (i : Int) :
    intArrayGet b.toIntArray i = (Bytes.get b i).map (fun u => (u.toNat : Int)) := by
  unfold intArrayGet Bytes.get Bytes.toIntArray
  simp only [List.length_map]
  by_cases h : 0 ≤ i ∧ i < (b.data.length : Int)
  · simp [h]
  · simp [h]

/-- Theorem 31: Any byte returned by `Bytes.get` lies in `[0, 255]`. -/
theorem bytes_get_result_range (b : Bytes) (i : Int) (u : UInt8)
    (_h : Bytes.get b i = some u) :
    0 ≤ (u.toNat : Int) ∧ (u.toNat : Int) ≤ 255 := by
  have hlt : u.toNat < 256 := u.toNat_lt
  omega

/-- Theorem 32 (Negative/Rejection): Negative indices always fail for both `Bytes.get` and `[int].get`. -/
theorem bytes_and_intArray_get_negative_none (b : Bytes) (arr : List Int) (i : Int)
    (hneg : i < 0) :
    Bytes.get b i = none ∧ intArrayGet arr i = none := by
  have h1 : ¬ (0 ≤ i ∧ i < (b.data.length : Int)) := by omega
  have h2 : ¬ (0 ≤ i ∧ i < (arr.length : Int)) := by omega
  simp [Bytes.get, intArrayGet, h1, h2]

/-- Theorem 33 (Negative/Rejection): Out-of-bounds indices (`i ≥ len`, including off-by-one `i = len`)
    always fail for both `Bytes.get` and `[int].get`. -/
theorem bytes_and_intArray_get_oob_none (b : Bytes) (arr : List Int) (i : Int)
    (hb : (b.len : Int) ≤ i) (ha : (arr.length : Int) ≤ i) :
    Bytes.get b i = none ∧ intArrayGet arr i = none := by
  unfold Bytes.len at hb
  have h1 : ¬ (0 ≤ i ∧ i < (b.data.length : Int)) := by omega
  have h2 : ¬ (0 ≤ i ∧ i < (arr.length : Int)) := by omega
  simp [Bytes.get, intArrayGet, h1, h2]

/-- Theorem 34 (Negative/Rejection): An empty `Bytes` buffer returns `none` for every integer index. -/
theorem bytes_get_empty_always_none (i : Int) :
    Bytes.get ⟨[]⟩ i = none := by
  unfold Bytes.get
  have h : ¬ (0 ≤ i ∧ i < (0 : Int)) := by omega
  simp [h]

/-- Theorem 35: `indexGuard len` in the `BranchGuard` AST is equivalent to `inBoundsGuard len`. -/
theorem indexGuard_equiv_inBoundsGuard (len : Nat) (i : Int) :
    evalGuard (indexGuard len) i ↔ inBoundsGuard len i := by
  simp only [indexGuard, evalGuard, inBoundsGuard]

/-- Theorem 36: Static bounds-check elimination soundness for both `Bytes.get` and `[int].get`. -/
theorem intervalInBounds_sound_both (b : Bytes) (arr : List Int) (iv : Interval) (i : Int)
    (hlen : b.len = arr.length)
    (hok : intervalInBounds b.len iv = true)
    (hmem : iv.contains i) :
    (Bytes.get b i).isSome = true ∧ (intArrayGet arr i).isSome = true := by
  unfold intervalInBounds at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  have hguard : inBoundsGuard b.len i := by
    unfold inBoundsGuard Interval.contains at *
    omega
  have hb : (Bytes.get b i).isSome = true := (bytes_get_isSome_iff_guard b i).2 hguard
  have ha : (intArrayGet arr i).isSome = true := (bytes_get_guard_equiv_intArray_get b arr i hlen).1 hb
  exact ⟨hb, ha⟩

/-! ## 5. End-to-End S60 Integration: Branch-Narrowed Subtraction + Pruning + `Bytes.get` -/

/-- Theorem 37 (End-to-End S60 Positive Soundness):
    When `x` is guarded by `-(b.len : Int) ≤ x ∧ x < 0` on a non-empty buffer
    with `b.len ≤ I64_MAX`, `(-1) - x` is statically proven overflow-free in
    `[0, b.len - 1]`, unlocking safe `Bytes.get` and `[int].get` access. -/
theorem s60_e2e_neg_branch_bytes_get_safe (b : Bytes) (x : Int)
    (hne : 0 < b.len)
    (hfit : (b.len : Int) ≤ I64_MAX)
    (_hi64 : InI64 x)
    (hlo : -(b.len : Int) ≤ x)
    (hlt : x < 0) :
    let iv := narrowInterval Interval.topI64 (.and (.ge (-(b.len : Int))) (.lt 0))
    checkedSubConstI64 (-1) iv = .safe ⟨0, (b.len : Int) - 1⟩ ∧
    intervalInBounds b.len ⟨0, (b.len : Int) - 1⟩ = true ∧
    (Bytes.get b ((-1) - x)).isSome = true ∧
    (intArrayGet b.toIntArray ((-1) - x)).isSome = true := by
  have hmin : I64_MIN ≤ -(b.len : Int) := by
    unfold I64_MIN I64_MAX at *
    omega
  have hiv : narrowInterval Interval.topI64 (.and (.ge (-(b.len : Int))) (.lt 0)) =
      ⟨-(b.len : Int), -1⟩ := by
    simp only [narrowInterval, Interval.topI64]
    have hm1 : max I64_MIN (-(b.len : Int)) = -(b.len : Int) := by omega
    have hm2 : min I64_MAX (-1 : Int) = -1 := by decide
    simp [hm1, hm2]
  have hsub : checkedSubConstI64 (-1) ⟨-(b.len : Int), -1⟩ = .safe ⟨0, (b.len : Int) - 1⟩ := by
    have hres := subConst_bounded_interval_safe (-1) (-(b.len : Int)) (-1)
      (by omega)
      (by unfold I64_MIN; omega)
      (by unfold I64_MAX at *; omega)
    have heq : (⟨-1 - -1, -1 - -(b.len : Int)⟩ : Interval) = ⟨0, (b.len : Int) - 1⟩ := by
      congr 1 <;> omega
    rw [heq] at hres
    exact hres
  have hib : intervalInBounds b.len ⟨0, (b.len : Int) - 1⟩ = true := by
    unfold intervalInBounds Interval.isEmpty
    have h1 : ¬ ((0 : Int) > (b.len : Int) - 1) := by omega
    have h2 : (b.len : Int) - 1 < (b.len : Int) := by omega
    simp [decide_eq_false h1, h2]
  have hmem : (⟨0, (b.len : Int) - 1⟩ : Interval).contains ((-1) - x) := by
    unfold Interval.contains
    dsimp only
    omega
  have hlen : b.len = b.toIntArray.length := by
    simp [Bytes.len, Bytes.toIntArray]
  have hboth := intervalInBounds_sound_both b b.toIntArray ⟨0, (b.len : Int) - 1⟩ ((-1) - x)
    hlen hib hmem
  rw [hiv]
  exact ⟨hsub, hib, hboth.1, hboth.2⟩

/-- Theorem 38 (End-to-End S60 Unreachable Pruning):
    When a caller passes constant `0` into `if x < 0 then (-1 - x) else 0`,
    the `x < 0` arm (whose `-1 - 0 = -1` would be out of bounds for `Bytes.get`)
    is statically detected as unreachable and pruned to `ret 0`. -/
theorem s60_e2e_const_zero_prunes_dead_oob_branch (b : Bytes) :
    isBranchUnreachable (Interval.const 0) (.lt 0) = true ∧
    pruneBranchExpr (Interval.const 0) (.ifGuard (.lt 0) (.subConstVar (-1)) (.ret 0)) = .ret 0 ∧
    Bytes.get b ((-1) - 0) = none := by
  refine ⟨by decide, by decide, ?_⟩
  exact (bytes_and_intArray_get_negative_none b [] (-1 - 0) (by omega)).1

/-- Theorem 39 (End-to-End Negative Control):
    Without the lower bound `x ≥ -(b.len : Int)`, even when `x < 0 ∧ x > I64_MIN`
    avoids integer overflow, `(-1) - x` can exceed `b.len - 1`, causing both
    `Bytes.get` and `[int].get` to return `none` and `intervalInBounds` to reject. -/
theorem s60_e2e_negative_control_unbounded_neg_oob :
    let b : Bytes := ⟨[10, 20, 30, 40]⟩
    let x : Int := -10
    InI64 x ∧
    evalGuard (.and (.lt 0) (.gt I64_MIN)) x ∧
    checkedSubVal (-1) x = some 9 ∧
    Bytes.get b ((-1) - x) = none ∧
    intArrayGet b.toIntArray ((-1) - x) = none ∧
    intervalInBounds b.len ⟨0, I64_MAX⟩ = false := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩
  · unfold InI64 I64_MIN I64_MAX; omega
  · simp only [evalGuard, I64_MIN]; omega

end ZedVerify.Stage1BranchNegRangeBytesGetSound
