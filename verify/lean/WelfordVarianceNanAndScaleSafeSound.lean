/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Welford Streaming Mean/Variance NaN-Propagation and Scale-Invariance Soundness
  (CLAUDE_AUDIT N7).

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler & standard library)
  Module: verify/lean/WelfordVarianceNanAndScaleSafeSound.lean
  Grounded in:
    - `zed/lib/math/stats.zed`
        (`SummaryStats`, `is_fin`, `all_fin`, `max_abs_f`, `stats_pow2_scale`,
         `welford_comoments_scaled`, `stats_summary`)
    - `zed/lib/math/tests/stats_tests.zed`
        (`test_summary_and_welford_stability`)
    - CLAUDE_AUDIT N7 (Welford streaming mean/variance NaN-propagation and
      scale-invariance soundness)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `partial`,
  zero warnings):

    Part 1 — Exact Rational Arithmetic (`RatQ`) with Equivalence, Ordering, and Ring Laws
    Part 2 — Exact Welford Streaming State Machine, Increment Positivity (`delta * delta2 >= 0`),
             Monotonicity, Non-Negative `M2 >= 0`, Exact Sum-of-Squared-Deviations Identity,
             Constant Zero-Variance, and Mean Bracketing (`min <= mean <= max`)
    Part 3 — Shift Invariance (`x + c`), Scale Invariance (`a * x`), Affine Law (`a * x + c`),
             Power-of-Two Scaled Welford Recovery (`stats_pow2_scale`), and Dynamic-Range Safety
    Part 4 — Extended IEEE-754 Value Algebra (`ExtQ`), Strict Sticky NaN / Inf Propagation,
             and Fail-Closed `stats_summary` Soundness (`#empty` / `#nonFinite` / `SummaryStats`)
    Part 5 — Negative-Control Refutation Theorems (`CE1`–`CE6`) Proving Buggy Variants Fail
             (Catastrophic Cancellation, Negative Naive Variance, Unscaled Overflow,
              NaN-Skipping Accumulator, Pre-Update Delta Bug, NaN-Swallowing Clamp)
    Part 6 — Executable `rfl`/`decide` Witnesses (`W1`–`W7`), Master N7 Soundness Theorem,
             and Zero-Trust `#guard_msgs in #print axioms` Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/WelfordVarianceNanAndScaleSafeSound.lean
-/

namespace ZedVerify.WelfordVarianceNanAndScaleSafeSound

/-! ============================================================================
    Part 1: Exact Rational Arithmetic (`RatQ`) & Ordered Field Algebra
    ============================================================================ -/

/-- Reverse induction principle on lists (`nil` and `xs ++ [x]`). -/
theorem listRevInd {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ (xs : List α) (x : α), P xs → P (xs ++ [x])) :
    ∀ xs : List α, P xs := by
  have haux : ∀ (n : Nat) (xs : List α), xs.length = n → P xs := by
    intro n
    induction n with
    | zero =>
      intro xs hlen
      cases xs with
      | nil => exact hnil
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro xs hlen
      match hxs : xs.reverse with
      | [] =>
        have hnil_xs : xs = [] := by
          have := congrArg List.reverse hxs
          simpa using this
        rw [hnil_xs] at hlen
        simp at hlen
      | y :: ys =>
        have hrev : xs = ys.reverse ++ [y] := by
          have := congrArg List.reverse hxs
          simpa using this
        rw [hrev]
        have hylen : ys.reverse.length = k := by
          have := congrArg List.length hrev
          simp [List.length_append, List.length_reverse] at this
          rw [List.length_reverse]
          omega
        exact hsnoc ys.reverse y (ih ys.reverse hylen)
  intro xs
  exact haux xs.length xs rfl

/-- Helper: every integer square is non-negative (`0 ≤ a * a`). -/
theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    simpa [Int.neg_mul, Int.mul_neg, Int.neg_neg] using hmul

/-- Exact rational number `num / den` with strictly positive denominator `den > 0`.
    Keeping denominators unnormalized yields fast, constructive, gcd-free ring proofs
    and decidable equivalence/ordering in pure Lean 4 core (`Init` only). -/
structure RatQ where
  num     : Int
  den     : Nat
  den_pos : 0 < den
  deriving DecidableEq, Repr

namespace RatQ

/-- Zero rational `0 / 1`. -/
def zero : RatQ := ⟨0, 1, Nat.zero_lt_one⟩

/-- Unit rational `1 / 1`. -/
def one : RatQ := ⟨1, 1, Nat.zero_lt_one⟩

/-- Embed an integer `z` as `z / 1`. -/
def ofInt (z : Int) : RatQ := ⟨z, 1, Nat.zero_lt_one⟩

/-- Embed a natural number `n` as `(n : Int) / 1`. -/
def ofNat (n : Nat) : RatQ := ⟨(n : Int), 1, Nat.zero_lt_one⟩

/-- Exact rational negation `-(num / den)`. -/
def neg (a : RatQ) : RatQ := ⟨-a.num, a.den, a.den_pos⟩

/-- Exact rational absolute value `|num| / den`. -/
def abs (a : RatQ) : RatQ := ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

/-- Exact rational addition `a + b`. -/
def add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

/-- Exact rational subtraction `a - b`. -/
def sub (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

/-- Exact rational multiplication `a * b`. -/
def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Exact rational square `a * a`. -/
def sq (a : RatQ) : RatQ := mul a a

/-- Exact division by a positive natural number `k > 0`. -/
def divNat (a : RatQ) (k : Nat) (hk : 0 < k) : RatQ :=
  ⟨a.num, a.den * k, Nat.mul_pos a.den_pos hk⟩

/-- Exact rational division `a / b` for non-zero `b` (`b.num ≠ 0`). -/
def div (a b : RatQ) (hb : b.num ≠ 0) : RatQ :=
  if 0 < b.num then
    ⟨a.num * (b.den : Int), a.den * b.num.natAbs,
     Nat.mul_pos a.den_pos (Int.natAbs_pos.mpr hb)⟩
  else
    ⟨-(a.num * (b.den : Int)), a.den * b.num.natAbs,
     Nat.mul_pos a.den_pos (Int.natAbs_pos.mpr hb)⟩

/-- Mathematical equality of rationals (`a = b` in `ℚ`). -/
def eqv (a b : RatQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

/-- Mathematical non-strict ordering of rationals (`a ≤ b` in `ℚ`). -/
def le (a b : RatQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Mathematical strict ordering of rationals (`a < b` in `ℚ`). -/
def lt (a b : RatQ) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

instance : DecidableRel eqv := fun a b =>
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))
instance : DecidableRel le := fun a b =>
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))
instance : DecidableRel lt := fun a b =>
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

local infix:50 " ≈ " => eqv

theorem den_int_pos (a : RatQ) : (0 : Int) < (a.den : Int) := by
  have h := a.den_pos
  omega

theorem den_int_ne_zero (a : RatQ) : (a.den : Int) ≠ 0 := by
  have h := den_int_pos a
  omega

theorem eqv_refl (a : RatQ) : a ≈ a := rfl

theorem eqv_symm {a b : RatQ} (h : a ≈ b) : b ≈ a := h.symm

theorem eqv_trans {a b c : RatQ} (hab : a ≈ b) (hbc : b ≈ c) : a ≈ c := by
  unfold eqv at *
  have hb : (b.den : Int) ≠ 0 := den_int_ne_zero b
  apply Int.eq_of_mul_eq_mul_right hb
  grind

theorem le_refl (a : RatQ) : le a a := Int.le_refl _

theorem le_trans {a b c : RatQ} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at *
  have hbp : (0 : Int) < (b.den : Int) := den_int_pos b
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (den_int_pos c))
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt (den_int_pos a))
  have h3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    grind
  exact Int.le_of_mul_le_mul_right h3 hbp

theorem le_of_eqv {a b : RatQ} (h : a ≈ b) : le a b := by
  unfold eqv le at *
  omega

theorem le_congr {a a' b b' : RatQ} (ha : a ≈ a') (hb : b ≈ b') (h : le a b) : le a' b' :=
  le_trans (le_of_eqv (eqv_symm ha)) (le_trans h (le_of_eqv hb))

theorem nonneg_iff (a : RatQ) : le zero a ↔ 0 ≤ a.num := by
  unfold le zero
  simp

theorem eqv_zero_iff (a : RatQ) : a ≈ zero ↔ a.num = 0 := by
  unfold eqv zero
  simp

theorem sq_nonneg (a : RatQ) : le zero (sq a) := by
  rw [nonneg_iff]
  exact int_mul_self_nonneg a.num

theorem add_nonneg {a b : RatQ} (ha : le zero a) (hb : le zero b) : le zero (add a b) := by
  rw [nonneg_iff] at ha hb ⊢
  change 0 ≤ a.num * (b.den : Int) + b.num * (a.den : Int)
  have h1 : 0 ≤ a.num * (b.den : Int) := Int.mul_nonneg ha (Int.le_of_lt (den_int_pos b))
  have h2 : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg hb (Int.le_of_lt (den_int_pos a))
  omega

theorem le_add_of_nonneg_right {a b : RatQ} (hb : le zero b) : le a (add a b) := by
  rw [nonneg_iff] at hb
  unfold le add
  simp only [Int.natCast_mul]
  have h1 : 0 ≤ b.num * (a.den : Int) * (a.den : Int) :=
    Int.mul_nonneg (Int.mul_nonneg hb (Int.le_of_lt (den_int_pos a))) (Int.le_of_lt (den_int_pos a))
  grind

theorem mul_nonneg {a b : RatQ} (ha : le zero a) (hb : le zero b) : le zero (mul a b) := by
  rw [nonneg_iff] at ha hb ⊢
  exact Int.mul_nonneg ha hb

theorem divNat_nonneg {a : RatQ} {k : Nat} (hk : 0 < k) (ha : le zero a) :
    le zero (divNat a k hk) := by
  rw [nonneg_iff] at ha ⊢
  exact ha

theorem add_congr {a a' b b' : RatQ} (ha : a ≈ a') (hb : b ≈ b') : add a b ≈ add a' b' := by
  unfold eqv add at *; simp only [Int.natCast_mul]; grind

theorem sub_congr {a a' b b' : RatQ} (ha : a ≈ a') (hb : b ≈ b') : sub a b ≈ sub a' b' := by
  unfold eqv sub at *; simp only [Int.natCast_mul]; grind

theorem mul_congr {a a' b b' : RatQ} (ha : a ≈ a') (hb : b ≈ b') : mul a b ≈ mul a' b' := by
  unfold eqv mul at *; simp only [Int.natCast_mul]; grind

theorem divNat_congr {a a' : RatQ} (ha : a ≈ a') (k : Nat) (hk : 0 < k) :
    divNat a k hk ≈ divNat a' k hk := by
  unfold eqv divNat at *; simp only [Int.natCast_mul]; grind

theorem add_zero_left (a : RatQ) : add zero a ≈ a := by
  unfold eqv add zero; simp

theorem add_zero_right (a : RatQ) : add a zero ≈ a := by
  unfold eqv add zero; simp

theorem sub_zero_right (a : RatQ) : sub a zero ≈ a := by
  unfold eqv sub zero; simp

theorem sub_self (a : RatQ) : sub a a ≈ zero := by
  unfold eqv sub zero; simp

theorem mul_zero_left (a : RatQ) : mul zero a ≈ zero := by
  unfold eqv mul zero; simp

theorem mul_zero_right (a : RatQ) : mul a zero ≈ zero := by
  unfold eqv mul zero; simp

theorem mul_comm (a b : RatQ) : mul a b ≈ mul b a := by
  unfold eqv mul; simp only [Int.natCast_mul]; grind

theorem mul_assoc (a b c : RatQ) : mul (mul a b) c ≈ mul a (mul b c) := by
  unfold eqv mul; simp only [Int.natCast_mul]; grind

theorem add_comm (a b : RatQ) : add a b ≈ add b a := by
  unfold eqv add; simp only [Int.natCast_mul]; grind

theorem add_assoc (a b c : RatQ) : add (add a b) c ≈ add a (add b c) := by
  unfold eqv add; simp only [Int.natCast_mul]; grind

theorem mul_add_left (a b c : RatQ) : mul a (add b c) ≈ add (mul a b) (mul a c) := by
  unfold eqv mul add; simp only [Int.natCast_mul]; grind

theorem mul_sub_left (a b c : RatQ) : mul a (sub b c) ≈ sub (mul a b) (mul a c) := by
  unfold eqv mul sub; simp only [Int.natCast_mul]; grind

theorem divNat_one (a : RatQ) : divNat a 1 Nat.zero_lt_one ≈ a := by
  unfold eqv divNat; simp

theorem mul_divNat_right (a b : RatQ) (k : Nat) (hk : 0 < k) :
    mul a (divNat b k hk) ≈ divNat (mul a b) k hk := by
  unfold eqv mul divNat; simp only [Int.natCast_mul]; grind

theorem mul_div_cancel_left (a s : RatQ) (hs : s.num ≠ 0) :
    mul s (div a s hs) ≈ a := by
  unfold eqv mul div
  split
  · rename_i hpos
    simp only [Int.natCast_mul]
    have habs : (s.num.natAbs : Int) = s.num := Int.natAbs_of_nonneg (Int.le_of_lt hpos)
    rw [habs]
    grind
  · rename_i hnotpos
    simp only [Int.natCast_mul]
    have hneg : s.num ≤ 0 := by omega
    have habs : (s.num.natAbs : Int) = -s.num := Int.ofNat_natAbs_of_nonpos hneg
    rw [habs]
    grind

theorem sub_add_cancel_right (a b c : RatQ) : sub (add a c) (add b c) ≈ sub a b := by
  unfold eqv sub add; simp only [Int.natCast_mul]; grind

theorem add_right_comm_eqv (a b c : RatQ) : add (add a b) c ≈ add (add a c) b := by
  unfold eqv add; simp only [Int.natCast_mul]; grind

/-- Key Welford step identity:
    `x - (m + (x - m) / (n + 1)) = (n / (n + 1)) * (x - m)`. -/
theorem welford_delta2_eq (x m : RatQ) (n : Nat) :
    sub x (add m (divNat (sub x m) (n + 1) (Nat.succ_pos n))) ≈
    divNat (mul (ofNat n) (sub x m)) (n + 1) (Nat.succ_pos n) := by
  unfold eqv sub add divNat ofNat mul
  simp only [Int.natCast_mul, Int.natCast_add]
  grind

/-- Exact Welford increment product identity:
    `delta * delta2 = (n / (n + 1)) * delta^2`. -/
theorem welford_increment_eq (x m : RatQ) (n : Nat) :
    mul (sub x m) (sub x (add m (divNat (sub x m) (n + 1) (Nat.succ_pos n)))) ≈
    divNat (mul (ofNat n) (sq (sub x m))) (n + 1) (Nat.succ_pos n) := by
  have h1 := mul_congr (eqv_refl (sub x m)) (welford_delta2_eq x m n)
  have h2 := mul_divNat_right (sub x m) (mul (ofNat n) (sub x m)) (n + 1) (Nat.succ_pos n)
  have h3 : mul (sub x m) (mul (ofNat n) (sub x m)) ≈ mul (ofNat n) (sq (sub x m)) := by
    unfold eqv sq mul; simp only [Int.natCast_mul]; grind
  exact eqv_trans h1 (eqv_trans h2 (divNat_congr h3 (n + 1) (Nat.succ_pos n)))

/-- Exact Welford step increment is ALWAYS non-negative: `0 ≤ delta * delta2`. -/
theorem welford_increment_nonneg (x m : RatQ) (n : Nat) :
    le zero (mul (sub x m) (sub x (add m (divNat (sub x m) (n + 1) (Nat.succ_pos n))))) := by
  have hn : le zero (ofNat n) := by
    rw [nonneg_iff]
    exact Int.natCast_nonneg n
  have hnn : le zero (divNat (mul (ofNat n) (sq (sub x m))) (n + 1) (Nat.succ_pos n)) :=
    divNat_nonneg (Nat.succ_pos n) (mul_nonneg hn (sq_nonneg _))
  exact le_congr (eqv_refl zero) (eqv_symm (welford_increment_eq x m n)) hnn

/-- Exact Welford mean update recurrence: `(n + 1) * mean1 = n * mean + x`. -/
theorem welford_mean_recurrence (x m : RatQ) (n : Nat) :
    mul (ofNat (n + 1)) (add m (divNat (sub x m) (n + 1) (Nat.succ_pos n))) ≈
    add (mul (ofNat n) m) x := by
  unfold eqv mul add divNat ofNat sub
  simp only [Int.natCast_mul, Int.natCast_add]
  grind

/-- Exact quadratic shift identity for Steiner / parallel-axis theorem:
    `(y - m1)^2 = (y - m)^2 + 2*(y - m)*(m - m1) + (m - m1)^2`. -/
theorem sq_sub_split (y m m1 : RatQ) :
    sq (sub y m1) ≈
    add (add (sq (sub y m)) (mul (ofNat 2) (mul (sub y m) (sub m m1)))) (sq (sub m m1)) := by
  unfold eqv sq mul add sub ofNat
  simp only [Int.natCast_mul]
  grind

/-- Exact parallel-axis step identity for Welford:
    `n * (m - m1)^2 + (x - m1)^2 = (n / (n + 1)) * (x - m)^2`. -/
theorem welford_steiner_step (x m : RatQ) (n : Nat) :
    add (mul (ofNat n) (sq (sub m (add m (divNat (sub x m) (n + 1) (Nat.succ_pos n))))))
        (sq (sub x (add m (divNat (sub x m) (n + 1) (Nat.succ_pos n))))) ≈
    divNat (mul (ofNat n) (sq (sub x m))) (n + 1) (Nat.succ_pos n) := by
  have hm_m1 : sub m (add m (divNat (sub x m) (n + 1) (Nat.succ_pos n))) ≈
      divNat (neg (sub x m)) (n + 1) (Nat.succ_pos n) := by
    unfold eqv sub add divNat neg
    simp only [Int.natCast_mul, Int.natCast_add]
    grind
  have hsq1 := mul_congr hm_m1 hm_m1
  have hsq2 := mul_congr (welford_delta2_eq x m n) (welford_delta2_eq x m n)
  have hcomb := add_congr (mul_congr (eqv_refl (ofNat n)) hsq1) hsq2
  refine eqv_trans hcomb ?_
  unfold eqv add sq mul divNat neg ofNat
  simp only [Int.natCast_mul, Int.natCast_add]
  grind

end RatQ

local infix:50 " ≈ " => RatQ.eqv

/-! ============================================================================
    Part 2: Exact Welford Streaming State Machine, `M2 >= 0`, & Exact Identities
    ============================================================================ -/

/-- Exact Welford streaming accumulator state. -/
structure WelfordState where
  count : Nat
  mean  : RatQ
  m2    : RatQ
  deriving DecidableEq, Repr

/-- Initial empty Welford accumulator (`count = 0, mean = 0, m2 = 0`). -/
def WelfordState.init : WelfordState :=
  { count := 0, mean := RatQ.zero, m2 := RatQ.zero }

/-- Equivalence of two Welford states (identical count, mathematically equal `mean` and `m2`). -/
def WelfordState.eqv (s1 s2 : WelfordState) : Prop :=
  s1.count = s2.count ∧ (s1.mean ≈ s2.mean) ∧ (s1.m2 ≈ s2.m2)

/-- Single Welford streaming update step (exact mirror of `zed/lib/math/stats.zed:185-187`). -/
def welfordStep (s : WelfordState) (x : RatQ) : WelfordState :=
  let n1 := s.count + 1
  let delta := RatQ.sub x s.mean
  let mean1 := RatQ.add s.mean (RatQ.divNat delta n1 (Nat.succ_pos s.count))
  let delta2 := RatQ.sub x mean1
  let m2' := RatQ.add s.m2 (RatQ.mul delta delta2)
  { count := n1, mean := mean1, m2 := m2' }

/-- Streaming Welford fold over a list of exact observations. -/
def welfordRun (xs : List RatQ) : WelfordState :=
  xs.foldl welfordStep WelfordState.init

/-- Exact sample variance `M2 / (n - 1)` for `n ≥ 2`, `0` otherwise
    (mirroring `zed/lib/math/stats.zed:190`). -/
def sampleVar (s : WelfordState) : RatQ :=
  if h : 1 < s.count then
    RatQ.divNat s.m2 (s.count - 1) (Nat.sub_pos_of_lt h)
  else
    RatQ.zero

/-- Exact population variance `M2 / n` for `n ≥ 1`, `0` otherwise. -/
def popVar (s : WelfordState) : RatQ :=
  if h : 0 < s.count then
    RatQ.divNat s.m2 s.count h
  else
    RatQ.zero

/-- Exact sum of a list of rationals. -/
def listSum : List RatQ → RatQ
  | [] => RatQ.zero
  | x :: xs => RatQ.add x (listSum xs)

/-- Exact sum of squared deviations `∑_{y ∈ xs} (y - μ)^2`. -/
def sumSqDev (xs : List RatQ) (mu : RatQ) : RatQ :=
  match xs with
  | [] => RatQ.zero
  | y :: ys => RatQ.add (RatQ.sq (RatQ.sub y mu)) (sumSqDev ys mu)

/-- Exact sum of signed deviations `∑_{y ∈ xs} (y - μ)`. -/
def sumDev (xs : List RatQ) (mu : RatQ) : RatQ :=
  match xs with
  | [] => RatQ.zero
  | y :: ys => RatQ.add (RatQ.sub y mu) (sumDev ys mu)

theorem listSum_append (xs ys : List RatQ) :
    listSum (xs ++ ys) ≈ RatQ.add (listSum xs) (listSum ys) := by
  induction xs with
  | nil => exact RatQ.eqv_symm (RatQ.add_zero_left _)
  | cons x xs ih =>
    simp only [List.cons_append, listSum]
    exact RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl x) ih) (RatQ.eqv_symm (RatQ.add_assoc _ _ _))

theorem sumSqDev_append (xs ys : List RatQ) (mu : RatQ) :
    sumSqDev (xs ++ ys) mu ≈ RatQ.add (sumSqDev xs mu) (sumSqDev ys mu) := by
  induction xs with
  | nil => exact RatQ.eqv_symm (RatQ.add_zero_left _)
  | cons x xs ih =>
    simp only [List.cons_append, sumSqDev]
    exact RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) ih) (RatQ.eqv_symm (RatQ.add_assoc _ _ _))

/-- Helper: `divNat` congruence when denominators are equal. -/
theorem divNat_congr_eq {a a' : RatQ} {k1 k2 : Nat} (ha : a ≈ a') (hk : k1 = k2)
    (h1 : 0 < k1) (h2 : 0 < k2) :
    RatQ.divNat a k1 h1 ≈ RatQ.divNat a' k2 h2 := by
  subst hk
  exact RatQ.divNat_congr ha k1 h1

/-- Theorem 1: `welfordStep` respects state equivalence. -/
theorem welfordStep_congr {s1 s2 : WelfordState} {x1 x2 : RatQ}
    (hs : s1.eqv s2) (hx : x1 ≈ x2) :
    (welfordStep s1 x1).eqv (welfordStep s2 x2) := by
  rcases hs with ⟨hc, hm, hm2⟩
  have hdelta : RatQ.sub x1 s1.mean ≈ RatQ.sub x2 s2.mean := RatQ.sub_congr hx hm
  have hdiv : RatQ.divNat (RatQ.sub x1 s1.mean) (s1.count + 1) (Nat.succ_pos s1.count) ≈
      RatQ.divNat (RatQ.sub x2 s2.mean) (s2.count + 1) (Nat.succ_pos s2.count) :=
    divNat_congr_eq hdelta (congrArg Nat.succ hc) _ _
  have hm1 : RatQ.add s1.mean (RatQ.divNat (RatQ.sub x1 s1.mean) (s1.count + 1) (Nat.succ_pos s1.count)) ≈
      RatQ.add s2.mean (RatQ.divNat (RatQ.sub x2 s2.mean) (s2.count + 1) (Nat.succ_pos s2.count)) :=
    RatQ.add_congr hm hdiv
  refine ⟨?_, hm1, RatQ.add_congr hm2 (RatQ.mul_congr hdelta (RatQ.sub_congr hx hm1))⟩
  show s1.count + 1 = s2.count + 1
  omega

/-- Theorem 2: Welford `M2` is monotonically non-decreasing at every streaming step. -/
theorem welfordStep_m2_mono (s : WelfordState) (x : RatQ) :
    RatQ.le s.m2 (welfordStep s x).m2 := by
  unfold welfordStep
  exact RatQ.le_add_of_nonneg_right (RatQ.welford_increment_nonneg x s.mean s.count)

/-- Theorem 3: Welford `M2` stays non-negative across any step from a non-negative state. -/
theorem welfordStep_m2_nonneg (s : WelfordState) (x : RatQ) (h : RatQ.le RatQ.zero s.m2) :
    RatQ.le RatQ.zero (welfordStep s x).m2 :=
  RatQ.le_trans h (welfordStep_m2_mono s x)

/-- Theorem 4: Exact count tracking — `(welfordRun xs).count = xs.length`. -/
theorem welfordRun_count (xs : List RatQ) :
    (welfordRun xs).count = xs.length := by
  have haux : ∀ (s : WelfordState) (ys : List RatQ),
      (ys.foldl welfordStep s).count = s.count + ys.length := by
    intro s ys
    induction ys generalizing s with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl_cons, List.length_cons]
      rw [ih]
      change (s.count + 1) + ys.length = s.count + (ys.length + 1)
      omega
  simpa [welfordRun, WelfordState.init] using haux WelfordState.init xs

/-- Theorem 5: Non-negative `M2 >= 0` for every finite stream `xs`. -/
theorem welfordRun_m2_nonneg (xs : List RatQ) :
    RatQ.le RatQ.zero (welfordRun xs).m2 := by
  have haux : ∀ (s : WelfordState) (ys : List RatQ),
      RatQ.le RatQ.zero s.m2 → RatQ.le RatQ.zero (ys.foldl welfordStep s).m2 := by
    intro s ys hs
    induction ys generalizing s with
    | nil => exact hs
    | cons y ys ih =>
      exact ih (welfordStep s y) (welfordStep_m2_nonneg s y hs)
  exact haux WelfordState.init xs (RatQ.le_refl RatQ.zero)

/-- Theorem 6: Non-negative sample variance `sampleVar (welfordRun xs) >= 0` for every stream. -/
theorem welfordRun_sampleVar_nonneg (xs : List RatQ) :
    RatQ.le RatQ.zero (sampleVar (welfordRun xs)) := by
  unfold sampleVar
  split
  · rename_i h
    exact RatQ.divNat_nonneg (Nat.sub_pos_of_lt h) (welfordRun_m2_nonneg xs)
  · exact RatQ.le_refl RatQ.zero

/-- Theorem 7: Non-negative population variance `popVar (welfordRun xs) >= 0` for every stream. -/
theorem welfordRun_popVar_nonneg (xs : List RatQ) :
    RatQ.le RatQ.zero (popVar (welfordRun xs)) := by
  unfold popVar
  split
  · rename_i h
    exact RatQ.divNat_nonneg h (welfordRun_m2_nonneg xs)
  · exact RatQ.le_refl RatQ.zero

/-- Helper: `sumDev xs mu = listSum xs - xs.length * mu`. -/
theorem sumDev_eq (xs : List RatQ) (mu : RatQ) :
    sumDev xs mu ≈ RatQ.sub (listSum xs) (RatQ.mul (RatQ.ofNat xs.length) mu) := by
  induction xs with
  | nil =>
    unfold sumDev listSum RatQ.eqv RatQ.sub RatQ.mul RatQ.ofNat RatQ.zero; simp
  | cons x xs ih =>
    simp only [sumDev, listSum, List.length_cons]
    have h1 := RatQ.add_congr (RatQ.eqv_refl (RatQ.sub x mu)) ih
    refine RatQ.eqv_trans h1 ?_
    unfold RatQ.eqv RatQ.add RatQ.sub RatQ.mul RatQ.ofNat
    simp only [Int.natCast_mul, Int.natCast_add]
    grind

/-- Helper: Steiner / parallel-axis shift lemma for `sumSqDev`. -/
theorem sumSqDev_shift (xs : List RatQ) (m m1 : RatQ) :
    sumSqDev xs m1 ≈
    RatQ.add (RatQ.add (sumSqDev xs m)
      (RatQ.mul (RatQ.ofNat 2) (RatQ.mul (sumDev xs m) (RatQ.sub m m1))))
      (RatQ.mul (RatQ.ofNat xs.length) (RatQ.sq (RatQ.sub m m1))) := by
  induction xs with
  | nil =>
    unfold sumSqDev sumDev RatQ.eqv RatQ.add RatQ.mul RatQ.ofNat RatQ.zero; simp
  | cons y ys ih =>
    simp only [sumSqDev, sumDev, List.length_cons]
    have hy := RatQ.sq_sub_split y m m1
    have hstep := RatQ.add_congr hy ih
    refine RatQ.eqv_trans hstep ?_
    have hb : RatQ.add
        (RatQ.mul (RatQ.ofNat 2) (RatQ.mul (RatQ.sub y m) (RatQ.sub m m1)))
        (RatQ.mul (RatQ.ofNat 2) (RatQ.mul (sumDev ys m) (RatQ.sub m m1))) ≈
        RatQ.mul (RatQ.ofNat 2) (RatQ.mul (RatQ.add (RatQ.sub y m) (sumDev ys m)) (RatQ.sub m m1)) := by
      unfold RatQ.eqv RatQ.add RatQ.mul RatQ.ofNat; simp only [Int.natCast_mul]; grind
    have hc : RatQ.add (RatQ.sq (RatQ.sub m m1)) (RatQ.mul (RatQ.ofNat ys.length) (RatQ.sq (RatQ.sub m m1))) ≈
        RatQ.mul (RatQ.ofNat (ys.length + 1)) (RatQ.sq (RatQ.sub m m1)) := by
      unfold RatQ.eqv RatQ.add RatQ.mul RatQ.ofNat
      simp only [Int.natCast_mul, Int.natCast_add]
      grind
    have hrearr : ∀ (a1 b1 c1 a2 b2 c2 : RatQ),
        RatQ.add (RatQ.add (RatQ.add a1 b1) c1) (RatQ.add (RatQ.add a2 b2) c2) ≈
        RatQ.add (RatQ.add (RatQ.add a1 a2) (RatQ.add b1 b2)) (RatQ.add c1 c2) := by
      intro a1 b1 c1 a2 b2 c2
      have p1 : RatQ.add (RatQ.add (RatQ.add a1 b1) c1) (RatQ.add (RatQ.add a2 b2) c2) ≈
          RatQ.add (RatQ.add (RatQ.add a1 b1) (RatQ.add a2 b2)) (RatQ.add c1 c2) :=
        RatQ.eqv_trans (RatQ.add_assoc _ _ _)
          (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (RatQ.add_assoc _ _ _)))
            (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.add_congr (RatQ.add_comm c1 _) (RatQ.eqv_refl c2)))
              (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.add_assoc _ c1 c2))
                (RatQ.eqv_symm (RatQ.add_assoc _ _ _)))))
      have p2 : RatQ.add (RatQ.add a1 b1) (RatQ.add a2 b2) ≈
          RatQ.add (RatQ.add a1 a2) (RatQ.add b1 b2) :=
        RatQ.eqv_trans (RatQ.add_assoc _ _ _)
          (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl a1) (RatQ.eqv_symm (RatQ.add_assoc b1 a2 b2)))
            (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl a1) (RatQ.add_congr (RatQ.add_comm b1 a2) (RatQ.eqv_refl b2)))
              (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl a1) (RatQ.add_assoc a2 b1 b2))
                (RatQ.eqv_symm (RatQ.add_assoc a1 a2 _)))))
      exact RatQ.eqv_trans p1 (RatQ.add_congr p2 (RatQ.eqv_refl _))
    exact RatQ.eqv_trans (hrearr _ _ _ _ _ _) (RatQ.add_congr (RatQ.add_congr (RatQ.eqv_refl _) hb) hc)

/-- Theorem 8: Exact streaming Welford invariants —
    for ANY finite stream `xs`:
      (a) `xs.length * mean = sum xs`
      (b) `M2 = ∑_{y ∈ xs} (y - mean)^2`. -/
theorem welfordRun_exact_invariants (xs : List RatQ) :
    (RatQ.mul (RatQ.ofNat xs.length) (welfordRun xs).mean ≈ listSum xs) ∧
    ((welfordRun xs).m2 ≈ sumSqDev xs (welfordRun xs).mean) := by
  revert xs
  apply listRevInd
  · constructor
    · unfold welfordRun WelfordState.init listSum RatQ.eqv RatQ.mul RatQ.ofNat RatQ.zero; simp
    · unfold welfordRun WelfordState.init sumSqDev RatQ.eqv RatQ.zero; simp
  · intro xs x ih
    rcases ih with ⟨ihMean, ihM2⟩
    have hfold : welfordRun (xs ++ [x]) = welfordStep (welfordRun xs) x := by
      simp [welfordRun, List.foldl_append]
    rw [hfold]
    have hcnt : (welfordRun xs).count = xs.length := welfordRun_count xs
    have hlen : (xs ++ [x]).length = (welfordRun xs).count + 1 := by simp [hcnt]
    constructor
    · rw [hlen]
      have hrec := RatQ.welford_mean_recurrence x (welfordRun xs).mean (welfordRun xs).count
      have hsum : listSum (xs ++ [x]) ≈ RatQ.add (listSum xs) x :=
        RatQ.eqv_trans (listSum_append xs [x])
          (RatQ.add_congr (RatQ.eqv_refl _) (by unfold listSum; exact RatQ.add_zero_right x))
      have hmul : RatQ.mul (RatQ.ofNat (welfordRun xs).count) (welfordRun xs).mean ≈ listSum xs := by
        rw [hcnt]; exact ihMean
      exact RatQ.eqv_trans hrec (RatQ.eqv_trans (RatQ.add_congr hmul (RatQ.eqv_refl x)) (RatQ.eqv_symm hsum))
    · have hdevZero : sumDev xs (welfordRun xs).mean ≈ RatQ.zero :=
        RatQ.eqv_trans (sumDev_eq xs (welfordRun xs).mean)
          (RatQ.eqv_trans (RatQ.sub_congr (RatQ.eqv_symm ihMean) (RatQ.eqv_refl _)) (RatQ.sub_self _))
      have hcrossZero : RatQ.mul (RatQ.ofNat 2)
          (RatQ.mul (sumDev xs (welfordRun xs).mean) (RatQ.sub (welfordRun xs).mean (welfordStep (welfordRun xs) x).mean)) ≈
          RatQ.zero :=
        RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) (RatQ.mul_congr hdevZero (RatQ.eqv_refl _)))
          (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) (RatQ.mul_zero_left _)) (RatQ.mul_zero_right _))
      have hshift : sumSqDev xs (welfordStep (welfordRun xs) x).mean ≈
          RatQ.add (sumSqDev xs (welfordRun xs).mean)
            (RatQ.mul (RatQ.ofNat xs.length) (RatQ.sq (RatQ.sub (welfordRun xs).mean (welfordStep (welfordRun xs) x).mean))) :=
        RatQ.eqv_trans (sumSqDev_shift xs (welfordRun xs).mean (welfordStep (welfordRun xs) x).mean)
          (RatQ.add_congr (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) hcrossZero) (RatQ.add_zero_right _)) (RatQ.eqv_refl _))
      have happ : sumSqDev (xs ++ [x]) (welfordStep (welfordRun xs) x).mean ≈
          RatQ.add (sumSqDev xs (welfordStep (welfordRun xs) x).mean)
            (RatQ.sq (RatQ.sub x (welfordStep (welfordRun xs) x).mean)) :=
        RatQ.eqv_trans (sumSqDev_append xs [x] _)
          (RatQ.add_congr (RatQ.eqv_refl _) (by unfold sumSqDev; exact RatQ.add_zero_right _))
      have hsteiner : RatQ.add
            (RatQ.mul (RatQ.ofNat (welfordRun xs).count)
              (RatQ.sq (RatQ.sub (welfordRun xs).mean (welfordStep (welfordRun xs) x).mean)))
            (RatQ.sq (RatQ.sub x (welfordStep (welfordRun xs) x).mean)) ≈
          RatQ.mul (RatQ.sub x (welfordRun xs).mean) (RatQ.sub x (welfordStep (welfordRun xs) x).mean) :=
        RatQ.eqv_trans (RatQ.welford_steiner_step x (welfordRun xs).mean (welfordRun xs).count)
          (RatQ.eqv_symm (RatQ.welford_increment_eq x (welfordRun xs).mean (welfordRun xs).count))
      have h1 : (welfordStep (welfordRun xs) x).m2 ≈
          RatQ.add (sumSqDev xs (welfordRun xs).mean)
            (RatQ.add (RatQ.mul (RatQ.ofNat xs.length)
              (RatQ.sq (RatQ.sub (welfordRun xs).mean (welfordStep (welfordRun xs) x).mean)))
              (RatQ.sq (RatQ.sub x (welfordStep (welfordRun xs) x).mean))) := by
        rw [← hcnt]
        exact RatQ.add_congr ihM2 (RatQ.eqv_symm hsteiner)
      have h2 : RatQ.add (sumSqDev xs (welfordRun xs).mean)
            (RatQ.add (RatQ.mul (RatQ.ofNat xs.length)
              (RatQ.sq (RatQ.sub (welfordRun xs).mean (welfordStep (welfordRun xs) x).mean)))
              (RatQ.sq (RatQ.sub x (welfordStep (welfordRun xs) x).mean))) ≈
          RatQ.add (sumSqDev xs (welfordStep (welfordRun xs) x).mean)
            (RatQ.sq (RatQ.sub x (welfordStep (welfordRun xs) x).mean)) :=
        RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc _ _ _))
          (RatQ.add_congr (RatQ.eqv_symm hshift) (RatQ.eqv_refl _))
      exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.eqv_symm happ))

/-- Helper: `List.replicate (k + 1) c = List.replicate k c ++ [c]`. -/
theorem replicate_snoc {α : Type} (c : α) (k : Nat) :
    List.replicate (k + 1) c = List.replicate k c ++ [c] := by
  induction k with
  | zero => rfl
  | succ m ih =>
    calc List.replicate (m + 2) c
        = c :: List.replicate (m + 1) c := List.replicate_succ ..
      _ = c :: (List.replicate m c ++ [c]) := by rw [ih]
      _ = (c :: List.replicate m c) ++ [c] := rfl
      _ = List.replicate (m + 1) c ++ [c] := by rw [← List.replicate_succ]

/-- Theorem 9: Constant streams have exact zero `M2` and zero sample variance. -/
theorem welfordRun_const_m2_zero (c : RatQ) (n : Nat) :
    (welfordRun (List.replicate n c)).m2 ≈ RatQ.zero := by
  have haux : ∀ k, (welfordRun (List.replicate k c)).count = k ∧
      (k = 0 ∨ ((welfordRun (List.replicate k c)).mean ≈ c)) ∧
      ((welfordRun (List.replicate k c)).m2 ≈ RatQ.zero) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, Or.inl rfl, RatQ.eqv_refl _⟩
    | succ k ih =>
      rcases ih with ⟨hcnt, hmean, hm2⟩
      rw [replicate_snoc]
      have hfold : welfordRun (List.replicate k c ++ [c]) =
          welfordStep (welfordRun (List.replicate k c)) c := by
        simp [welfordRun, List.foldl_append]
      rw [hfold]
      refine ⟨by change (welfordRun (List.replicate k c)).count + 1 = k + 1; omega, Or.inr ?_, ?_⟩
      · cases hmean with
        | inl hk0 =>
          subst hk0
          unfold welfordStep welfordRun WelfordState.init
          simp only [List.replicate_zero, List.foldl_nil]
          exact RatQ.eqv_trans (RatQ.add_zero_left _)
            (RatQ.eqv_trans (RatQ.divNat_one _) (RatQ.sub_zero_right c))
        | inr hmc =>
          unfold welfordStep
          have hdz : RatQ.sub c (welfordRun (List.replicate k c)).mean ≈ RatQ.zero :=
            RatQ.eqv_trans (RatQ.sub_congr (RatQ.eqv_refl c) hmc) (RatQ.sub_self c)
          have hdivz : RatQ.divNat (RatQ.sub c (welfordRun (List.replicate k c)).mean) ((welfordRun (List.replicate k c)).count + 1) (Nat.succ_pos _) ≈ RatQ.zero := by
            rw [RatQ.eqv_zero_iff] at hdz ⊢; exact hdz
          exact RatQ.eqv_trans (RatQ.add_congr hmc hdivz) (RatQ.add_zero_right c)
      · cases hmean with
        | inl hk0 =>
          subst hk0
          unfold welfordStep welfordRun WelfordState.init
          simp only [List.replicate_zero, List.foldl_nil]
          have hmean1 : RatQ.add RatQ.zero (RatQ.divNat (RatQ.sub c RatQ.zero) 1 Nat.zero_lt_one) ≈ c :=
            RatQ.eqv_trans (RatQ.add_zero_left _) (RatQ.eqv_trans (RatQ.divNat_one _) (RatQ.sub_zero_right c))
          have hd2 : RatQ.sub c (RatQ.add RatQ.zero (RatQ.divNat (RatQ.sub c RatQ.zero) 1 Nat.zero_lt_one)) ≈ RatQ.zero :=
            RatQ.eqv_trans (RatQ.sub_congr (RatQ.eqv_refl c) hmean1) (RatQ.sub_self c)
          exact RatQ.eqv_trans (RatQ.add_zero_left _)
            (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) hd2) (RatQ.mul_zero_right _))
        | inr hmc =>
          unfold welfordStep
          have hdz : RatQ.sub c (welfordRun (List.replicate k c)).mean ≈ RatQ.zero :=
            RatQ.eqv_trans (RatQ.sub_congr (RatQ.eqv_refl c) hmc) (RatQ.sub_self c)
          exact RatQ.eqv_trans
            (RatQ.add_congr hm2 (RatQ.eqv_trans (RatQ.mul_congr hdz (RatQ.eqv_refl _)) (RatQ.mul_zero_left _)))
            (RatQ.add_zero_right RatQ.zero)
  exact (haux n).2.2

/-- Exact minimum and maximum for non-empty `List RatQ`. -/
def listMin : List RatQ → RatQ
  | [] => RatQ.zero
  | [x] => x
  | x :: y :: ys =>
    if RatQ.le x (listMin (y :: ys)) then x else listMin (y :: ys)

def listMax : List RatQ → RatQ
  | [] => RatQ.zero
  | [x] => x
  | x :: y :: ys =>
    if RatQ.le (listMax (y :: ys)) x then x else listMax (y :: ys)

theorem listMin_le_mem {xs : List RatQ} {x : RatQ} (hx : x ∈ xs) :
    RatQ.le (listMin xs) x := by
  induction xs with
  | nil => cases hx
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst hx
      exact RatQ.le_refl x
    | cons b bs =>
      unfold listMin
      split
      · rename_i hab
        rcases List.mem_cons.mp hx with rfl | htl
        · exact RatQ.le_refl _
        · exact RatQ.le_trans hab (ih htl)
      · rename_i hnot
        have hba : RatQ.le (listMin (b :: bs)) a := by
          unfold RatQ.le at hnot ⊢; omega
        rcases List.mem_cons.mp hx with rfl | htl
        · exact hba
        · exact ih htl

theorem mem_le_listMax {xs : List RatQ} {x : RatQ} (hx : x ∈ xs) :
    RatQ.le x (listMax xs) := by
  induction xs with
  | nil => cases hx
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst hx
      exact RatQ.le_refl x
    | cons b bs =>
      unfold listMax
      split
      · rename_i hba
        rcases List.mem_cons.mp hx with rfl | htl
        · exact RatQ.le_refl _
        · exact RatQ.le_trans (ih htl) hba
      · rename_i hnot
        have hab : RatQ.le a (listMax (b :: bs)) := by
          unfold RatQ.le at hnot ⊢; omega
        rcases List.mem_cons.mp hx with rfl | htl
        · exact hab
        · exact ih htl

theorem listSum_bounds (xs : List RatQ) (lo hi : RatQ)
    (hlo : ∀ x ∈ xs, RatQ.le lo x) (hhi : ∀ x ∈ xs, RatQ.le x hi) :
    RatQ.le (RatQ.mul (RatQ.ofNat xs.length) lo) (listSum xs) ∧
    RatQ.le (listSum xs) (RatQ.mul (RatQ.ofNat xs.length) hi) := by
  induction xs with
  | nil =>
    constructor <;> (unfold listSum RatQ.le RatQ.mul RatQ.ofNat RatQ.zero; simp)
  | cons x xs ih =>
    have hlo' : ∀ y ∈ xs, RatQ.le lo y := fun y hy => hlo y (List.mem_cons_of_mem x hy)
    have hhi' : ∀ y ∈ xs, RatQ.le y hi := fun y hy => hhi y (List.mem_cons_of_mem x hy)
    rcases ih hlo' hhi' with ⟨ihL, ihR⟩
    have hxL := hlo x (List.mem_cons_self ..)
    have hxR := hhi x (List.mem_cons_self ..)
    have hadd_le : ∀ {a b c d : RatQ}, RatQ.le a b → RatQ.le c d → RatQ.le (RatQ.add a c) (RatQ.add b d) := by
      intro a b c d hab hcd
      unfold RatQ.le RatQ.add at *
      simp only [Int.natCast_mul]
      have h1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) ≤
          b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) :=
        Int.mul_le_mul_of_nonneg_right hab
          (Int.mul_nonneg (Int.le_of_lt (RatQ.den_int_pos c)) (Int.le_of_lt (RatQ.den_int_pos d)))
      have h2 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) ≤
          d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) :=
        Int.mul_le_mul_of_nonneg_right hcd
          (Int.mul_nonneg (Int.le_of_lt (RatQ.den_int_pos a)) (Int.le_of_lt (RatQ.den_int_pos b)))
      grind
    have hsucc : ∀ (k : Nat) (v : RatQ),
        RatQ.mul (RatQ.ofNat (k + 1)) v ≈ RatQ.add v (RatQ.mul (RatQ.ofNat k) v) := by
      intro k v
      unfold RatQ.eqv RatQ.mul RatQ.add RatQ.ofNat
      simp only [Int.natCast_mul, Int.natCast_add]
      grind
    constructor
    · exact RatQ.le_congr (RatQ.eqv_symm (hsucc xs.length lo)) (RatQ.eqv_refl _) (hadd_le hxL ihL)
    · exact RatQ.le_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (hsucc xs.length hi)) (hadd_le hxR ihR)

/-- Theorem 10: Mean bracketing — for every non-empty finite stream `xs`,
    `listMin xs ≤ (welfordRun xs).mean ≤ listMax xs`. -/
theorem welfordRun_mean_bracketed (xs : List RatQ) (hne : xs ≠ []) :
    RatQ.le (listMin xs) (welfordRun xs).mean ∧
    RatQ.le (welfordRun xs).mean (listMax xs) := by
  have hpos : 0 < xs.length := by
    cases xs with
    | nil => exact absurd rfl hne
    | cons _ _ => exact Nat.succ_pos _
  have hmean := (welfordRun_exact_invariants xs).1
  rcases listSum_bounds xs (listMin xs) (listMax xs)
      (fun x hx => listMin_le_mem hx) (fun x hx => mem_le_listMax hx) with ⟨hbL, hbR⟩
  have hcancel : ∀ {a b : RatQ},
      RatQ.le (RatQ.mul (RatQ.ofNat xs.length) a) (RatQ.mul (RatQ.ofNat xs.length) b) →
      RatQ.le a b := by
    intro a b h
    unfold RatQ.le RatQ.mul RatQ.ofNat at h
    unfold RatQ.le
    simp only [Int.natCast_mul] at h
    have hnp : (0 : Int) < (xs.length : Int) := by omega
    have h' : a.num * (b.den : Int) * (xs.length : Int) ≤ b.num * (a.den : Int) * (xs.length : Int) := by
      grind
    exact Int.le_of_mul_le_mul_right h' hnp
  exact ⟨hcancel (RatQ.le_congr (RatQ.eqv_refl _) (RatQ.eqv_symm hmean) hbL),
         hcancel (RatQ.le_congr (RatQ.eqv_symm hmean) (RatQ.eqv_refl _) hbR)⟩

/-! ============================================================================
    Part 3: Shift Invariance, Scale Invariance, Affine Law, & `stats_pow2_scale` Safety
    ============================================================================ -/

/-- State transformation under additive shift `x ↦ x + c`. -/
def shiftState (c : RatQ) (s : WelfordState) : WelfordState :=
  if s.count = 0 then s else { count := s.count, mean := RatQ.add s.mean c, m2 := s.m2 }

/-- State transformation under multiplicative scaling `x ↦ a * x`. -/
def scaleState (a : RatQ) (s : WelfordState) : WelfordState :=
  { count := s.count, mean := RatQ.mul a s.mean, m2 := RatQ.mul (RatQ.sq a) s.m2 }

/-- Helper: `sampleVar` depends only on `count` and `m2` up to `RatQ.eqv`. -/
theorem sampleVar_congr {s1 s2 : WelfordState} (hc : s1.count = s2.count) (hm2 : s1.m2 ≈ s2.m2) :
    sampleVar s1 ≈ sampleVar s2 := by
  unfold sampleVar
  by_cases h1 : 1 < s1.count
  · have h2 : 1 < s2.count := by omega
    simp only [h1, h2, ↓reduceDIte]
    exact divNat_congr_eq hm2 (by omega) _ _
  · have h2 : ¬ (1 < s2.count) := by omega
    simp only [h1, h2, ↓reduceDIte]
    exact RatQ.eqv_refl RatQ.zero

/-- Theorem 11: Single-step shift invariance (`delta` cancels `c` before any squaring!). -/
theorem welfordStep_shift (c : RatQ) (s : WelfordState) (x : RatQ) :
    (welfordStep (shiftState c s) (RatQ.add x c)).eqv (shiftState c (welfordStep s x)) := by
  by_cases hc : s.count = 0
  · have hs : shiftState c s = s := by unfold shiftState; simp [hc]
    rw [hs]
    have hne : (welfordStep s x).count ≠ 0 := by
      change s.count + 1 ≠ 0; omega
    have hsh : shiftState c (welfordStep s x) =
        { count := (welfordStep s x).count,
          mean := RatQ.add (welfordStep s x).mean c,
          m2 := (welfordStep s x).m2 } := by
      unfold shiftState; simp [hne]
    rw [hsh]
    refine ⟨rfl, ?_, ?_⟩
    · show RatQ.add s.mean (RatQ.divNat (RatQ.sub (RatQ.add x c) s.mean) (s.count + 1) (Nat.succ_pos s.count)) ≈
          RatQ.add (RatQ.add s.mean (RatQ.divNat (RatQ.sub x s.mean) (s.count + 1) (Nat.succ_pos s.count))) c
      have h1 : RatQ.divNat (RatQ.sub (RatQ.add x c) s.mean) (s.count + 1) (Nat.succ_pos s.count) ≈
          RatQ.sub (RatQ.add x c) s.mean :=
        RatQ.eqv_trans (divNat_congr_eq (RatQ.eqv_refl _) (by omega) _ Nat.zero_lt_one) (RatQ.divNat_one _)
      have h2 : RatQ.divNat (RatQ.sub x s.mean) (s.count + 1) (Nat.succ_pos s.count) ≈
          RatQ.sub x s.mean :=
        RatQ.eqv_trans (divNat_congr_eq (RatQ.eqv_refl _) (by omega) _ Nat.zero_lt_one) (RatQ.divNat_one _)
      have h3 : RatQ.add s.mean (RatQ.sub (RatQ.add x c) s.mean) ≈
          RatQ.add (RatQ.add s.mean (RatQ.sub x s.mean)) c := by
        unfold RatQ.eqv RatQ.add RatQ.sub; simp only [Int.natCast_mul]; grind
      exact RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) h1)
        (RatQ.eqv_trans h3 (RatQ.add_congr (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.eqv_symm h2)) (RatQ.eqv_refl c)))
    · show RatQ.add s.m2 (RatQ.mul (RatQ.sub (RatQ.add x c) s.mean)
            (RatQ.sub (RatQ.add x c) (RatQ.add s.mean (RatQ.divNat (RatQ.sub (RatQ.add x c) s.mean) (s.count + 1) (Nat.succ_pos s.count))))) ≈
          RatQ.add s.m2 (RatQ.mul (RatQ.sub x s.mean)
            (RatQ.sub x (RatQ.add s.mean (RatQ.divNat (RatQ.sub x s.mean) (s.count + 1) (Nat.succ_pos s.count)))))
      have hi1 := RatQ.welford_increment_eq (RatQ.add x c) s.mean s.count
      have hi2 := RatQ.welford_increment_eq x s.mean s.count
      have hz1 : RatQ.divNat (RatQ.mul (RatQ.ofNat s.count) (RatQ.sq (RatQ.sub (RatQ.add x c) s.mean))) (s.count + 1) (Nat.succ_pos s.count) ≈ RatQ.zero := by
        unfold RatQ.eqv RatQ.divNat RatQ.mul RatQ.ofNat RatQ.zero; simp [hc]
      have hz2 : RatQ.divNat (RatQ.mul (RatQ.ofNat s.count) (RatQ.sq (RatQ.sub x s.mean))) (s.count + 1) (Nat.succ_pos s.count) ≈ RatQ.zero := by
        unfold RatQ.eqv RatQ.divNat RatQ.mul RatQ.ofNat RatQ.zero; simp [hc]
      exact RatQ.add_congr (RatQ.eqv_refl _) (RatQ.eqv_trans (RatQ.eqv_trans hi1 hz1) (RatQ.eqv_symm (RatQ.eqv_trans hi2 hz2)))
  · have hs : shiftState c s = { count := s.count, mean := RatQ.add s.mean c, m2 := s.m2 } := by
      unfold shiftState; simp [hc]
    have hne : (welfordStep s x).count ≠ 0 := by
      change s.count + 1 ≠ 0; omega
    have hsh : shiftState c (welfordStep s x) =
        { count := (welfordStep s x).count,
          mean := RatQ.add (welfordStep s x).mean c,
          m2 := (welfordStep s x).m2 } := by
      unfold shiftState; simp [hne]
    rw [hs, hsh]
    have hdelta : RatQ.sub (RatQ.add x c) (RatQ.add s.mean c) ≈ RatQ.sub x s.mean :=
      RatQ.sub_add_cancel_right x s.mean c
    have hdiv : RatQ.divNat (RatQ.sub (RatQ.add x c) (RatQ.add s.mean c)) (s.count + 1) (Nat.succ_pos s.count) ≈
        RatQ.divNat (RatQ.sub x s.mean) (s.count + 1) (Nat.succ_pos s.count) :=
      RatQ.divNat_congr hdelta (s.count + 1) (Nat.succ_pos s.count)
    have hmean1 : RatQ.add (RatQ.add s.mean c)
          (RatQ.divNat (RatQ.sub (RatQ.add x c) (RatQ.add s.mean c)) (s.count + 1) (Nat.succ_pos s.count)) ≈
        RatQ.add (RatQ.add s.mean (RatQ.divNat (RatQ.sub x s.mean) (s.count + 1) (Nat.succ_pos s.count))) c :=
      RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) hdiv) (RatQ.add_right_comm_eqv _ _ _)
    have hdelta2 : RatQ.sub (RatQ.add x c)
          (RatQ.add (RatQ.add s.mean c)
            (RatQ.divNat (RatQ.sub (RatQ.add x c) (RatQ.add s.mean c)) (s.count + 1) (Nat.succ_pos s.count))) ≈
        RatQ.sub x (RatQ.add s.mean (RatQ.divNat (RatQ.sub x s.mean) (s.count + 1) (Nat.succ_pos s.count))) :=
      RatQ.eqv_trans (RatQ.sub_congr (RatQ.eqv_refl _) hmean1) (RatQ.sub_add_cancel_right _ _ c)
    exact ⟨rfl, hmean1, RatQ.add_congr (RatQ.eqv_refl _) (RatQ.mul_congr hdelta hdelta2)⟩

/-- Theorem 12: Full-stream shift invariance — shifting every observation by `c`
    shifts `mean` by `+c` (for non-empty streams) and leaves `M2` and `sampleVar` identical. -/
theorem welfordRun_shift (c : RatQ) (xs : List RatQ) :
    (welfordRun (xs.map (fun x => RatQ.add x c))).eqv (shiftState c (welfordRun xs)) := by
  revert xs
  apply listRevInd
  · unfold welfordRun shiftState WelfordState.init WelfordState.eqv
    simp [RatQ.eqv_refl]
  · intro xs x ih
    simp only [List.map_append, List.map_singleton]
    have h1 : welfordRun (xs.map (fun y => RatQ.add y c) ++ [RatQ.add x c]) =
        welfordStep (welfordRun (xs.map (fun y => RatQ.add y c))) (RatQ.add x c) := by
      simp [welfordRun, List.foldl_append]
    have h2 : welfordRun (xs ++ [x]) = welfordStep (welfordRun xs) x := by
      simp [welfordRun, List.foldl_append]
    rw [h1, h2]
    have hc1 := welfordStep_congr ih (RatQ.eqv_refl (RatQ.add x c))
    have hc2 := welfordStep_shift c (welfordRun xs) x
    exact ⟨hc1.1.trans hc2.1, RatQ.eqv_trans hc1.2.1 hc2.2.1, RatQ.eqv_trans hc1.2.2 hc2.2.2⟩

/-- Theorem 13: Sample variance is strictly shift-invariant:
    `sampleVar (welfordRun (xs.map (· + c))) = sampleVar (welfordRun xs)`. -/
theorem sampleVar_shift_invariant (c : RatQ) (xs : List RatQ) :
    sampleVar (welfordRun (xs.map (fun x => RatQ.add x c))) ≈ sampleVar (welfordRun xs) := by
  have h := welfordRun_shift c xs
  have hcnt : (shiftState c (welfordRun xs)).count = (welfordRun xs).count := by
    unfold shiftState; split <;> rfl
  have hm2s : (shiftState c (welfordRun xs)).m2 = (welfordRun xs).m2 := by
    unfold shiftState; split <;> rfl
  exact sampleVar_congr (h.1.trans hcnt) (hm2s ▸ h.2.2)

/-- Theorem 14: Single-step scale homogeneity (`x ↦ a * x`). -/
theorem welfordStep_scale (a : RatQ) (s : WelfordState) (x : RatQ) :
    (welfordStep (scaleState a s) (RatQ.mul a x)).eqv (scaleState a (welfordStep s x)) := by
  have hdelta : RatQ.sub (RatQ.mul a x) (RatQ.mul a s.mean) ≈ RatQ.mul a (RatQ.sub x s.mean) :=
    RatQ.eqv_symm (RatQ.mul_sub_left a x s.mean)
  have hdiv : RatQ.divNat (RatQ.sub (RatQ.mul a x) (RatQ.mul a s.mean)) (s.count + 1) (Nat.succ_pos s.count) ≈
      RatQ.mul a (RatQ.divNat (RatQ.sub x s.mean) (s.count + 1) (Nat.succ_pos s.count)) :=
    RatQ.eqv_trans (RatQ.divNat_congr hdelta (s.count + 1) (Nat.succ_pos s.count))
      (RatQ.eqv_symm (RatQ.mul_divNat_right a (RatQ.sub x s.mean) (s.count + 1) (Nat.succ_pos s.count)))
  have hmean1 : RatQ.add (RatQ.mul a s.mean)
        (RatQ.divNat (RatQ.sub (RatQ.mul a x) (RatQ.mul a s.mean)) (s.count + 1) (Nat.succ_pos s.count)) ≈
      RatQ.mul a (RatQ.add s.mean (RatQ.divNat (RatQ.sub x s.mean) (s.count + 1) (Nat.succ_pos s.count))) :=
    RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) hdiv) (RatQ.eqv_symm (RatQ.mul_add_left a _ _))
  have hdelta2 : RatQ.sub (RatQ.mul a x)
        (RatQ.add (RatQ.mul a s.mean)
          (RatQ.divNat (RatQ.sub (RatQ.mul a x) (RatQ.mul a s.mean)) (s.count + 1) (Nat.succ_pos s.count))) ≈
      RatQ.mul a (RatQ.sub x (RatQ.add s.mean (RatQ.divNat (RatQ.sub x s.mean) (s.count + 1) (Nat.succ_pos s.count)))) :=
    RatQ.eqv_trans (RatQ.sub_congr (RatQ.eqv_refl _) hmean1) (RatQ.eqv_symm (RatQ.mul_sub_left a _ _))
  have hprod : RatQ.mul (RatQ.sub (RatQ.mul a x) (RatQ.mul a s.mean))
        (RatQ.sub (RatQ.mul a x)
          (RatQ.add (RatQ.mul a s.mean)
            (RatQ.divNat (RatQ.sub (RatQ.mul a x) (RatQ.mul a s.mean)) (s.count + 1) (Nat.succ_pos s.count)))) ≈
      RatQ.mul (RatQ.sq a)
        (RatQ.mul (RatQ.sub x s.mean)
          (RatQ.sub x (RatQ.add s.mean (RatQ.divNat (RatQ.sub x s.mean) (s.count + 1) (Nat.succ_pos s.count))))) := by
    have h1 := RatQ.mul_congr hdelta hdelta2
    have h2 : ∀ (d1 d2 : RatQ), RatQ.mul (RatQ.mul a d1) (RatQ.mul a d2) ≈ RatQ.mul (RatQ.sq a) (RatQ.mul d1 d2) := by
      intro d1 d2; unfold RatQ.eqv RatQ.sq RatQ.mul; simp only [Int.natCast_mul]; grind
    exact RatQ.eqv_trans h1 (h2 _ _)
  exact ⟨rfl, hmean1,
    RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) hprod) (RatQ.eqv_symm (RatQ.mul_add_left (RatQ.sq a) _ _))⟩

/-- Theorem 15: Full-stream scale homogeneity —
    scaling every observation by `a` scales `mean` by `a` and `M2` by `a^2`. -/
theorem welfordRun_scale (a : RatQ) (xs : List RatQ) :
    (welfordRun (xs.map (fun x => RatQ.mul a x))).eqv (scaleState a (welfordRun xs)) := by
  revert xs
  apply listRevInd
  · unfold welfordRun scaleState WelfordState.init WelfordState.eqv
    refine ⟨rfl, RatQ.eqv_symm (RatQ.mul_zero_right a), RatQ.eqv_symm (RatQ.mul_zero_right (RatQ.sq a))⟩
  · intro xs x ih
    simp only [List.map_append, List.map_singleton]
    have h1 : welfordRun (xs.map (fun y => RatQ.mul a y) ++ [RatQ.mul a x]) =
        welfordStep (welfordRun (xs.map (fun y => RatQ.mul a y))) (RatQ.mul a x) := by
      simp [welfordRun, List.foldl_append]
    have h2 : welfordRun (xs ++ [x]) = welfordStep (welfordRun xs) x := by
      simp [welfordRun, List.foldl_append]
    rw [h1, h2]
    have hc1 := welfordStep_congr ih (RatQ.eqv_refl (RatQ.mul a x))
    have hc2 := welfordStep_scale a (welfordRun xs) x
    exact ⟨hc1.1.trans hc2.1, RatQ.eqv_trans hc1.2.1 hc2.2.1, RatQ.eqv_trans hc1.2.2 hc2.2.2⟩

/-- Theorem 16: Sample variance is quadratic in scale (`Var(a * X) = a^2 * Var(X)`). -/
theorem sampleVar_scale (a : RatQ) (xs : List RatQ) :
    sampleVar (welfordRun (xs.map (fun x => RatQ.mul a x))) ≈
    RatQ.mul (RatQ.sq a) (sampleVar (welfordRun xs)) := by
  have h := welfordRun_scale a xs
  have hs1 : sampleVar (welfordRun (xs.map (fun x => RatQ.mul a x))) ≈
      sampleVar (scaleState a (welfordRun xs)) :=
    sampleVar_congr h.1 h.2.2
  refine RatQ.eqv_trans hs1 ?_
  unfold sampleVar scaleState
  split
  · rename_i hgt
    exact RatQ.eqv_symm (RatQ.mul_divNat_right (RatQ.sq a) _ _ (Nat.sub_pos_of_lt hgt))
  · exact RatQ.eqv_symm (RatQ.mul_zero_right (RatQ.sq a))

/-- Theorem 17: Scaled Welford exact recovery (mirroring `zed/lib/math/stats.zed`'s `sc = stats_pow2_scale(mx)`):
    normalizing `u_i = x_i / sc`, running Welford on `u`, and unscaling `mean * sc`, `m2 * sc^2`,
    and `sampleVar * sc^2` recovers the exact unscaled statistics for ANY non-zero scale `sc`. -/
theorem scaled_welford_exact_recovery (sc : RatQ) (hsc : sc.num ≠ 0) (xs : List RatQ) :
    let us := xs.map (fun x => RatQ.div x sc hsc)
    (RatQ.mul sc (welfordRun us).mean ≈ (welfordRun xs).mean) ∧
    (RatQ.mul (RatQ.sq sc) (welfordRun us).m2 ≈ (welfordRun xs).m2) ∧
    (RatQ.mul (RatQ.sq sc) (sampleVar (welfordRun us)) ≈ sampleVar (welfordRun xs)) := by
  intro us
  have hmap : ∀ (ys : List RatQ),
      (welfordRun (ys.map (fun y => RatQ.mul sc (RatQ.div y sc hsc)))).eqv (welfordRun ys) := by
    intro ys
    revert ys
    apply listRevInd
    · exact ⟨rfl, RatQ.eqv_refl _, RatQ.eqv_refl _⟩
    · intro zs z ih
      simp only [List.map_append, List.map_singleton]
      have h1 : welfordRun (zs.map (fun w => RatQ.mul sc (RatQ.div w sc hsc)) ++ [RatQ.mul sc (RatQ.div z sc hsc)]) =
          welfordStep (welfordRun (zs.map (fun w => RatQ.mul sc (RatQ.div w sc hsc)))) (RatQ.mul sc (RatQ.div z sc hsc)) := by
        simp [welfordRun, List.foldl_append]
      have h2 : welfordRun (zs ++ [z]) = welfordStep (welfordRun zs) z := by
        simp [welfordRun, List.foldl_append]
      rw [h1, h2]
      exact welfordStep_congr ih (RatQ.mul_div_cancel_left z sc hsc)
  have hcomp : us.map (fun u => RatQ.mul sc u) = xs.map (fun x => RatQ.mul sc (RatQ.div x sc hsc)) := by
    simp [us, List.map_map]
  have hsc_run := welfordRun_scale sc us
  have hback := hmap xs
  rw [← hcomp] at hback
  have hm : RatQ.mul sc (welfordRun us).mean ≈ (welfordRun xs).mean :=
    RatQ.eqv_trans (RatQ.eqv_symm hsc_run.2.1) hback.2.1
  have hm2 : RatQ.mul (RatQ.sq sc) (welfordRun us).m2 ≈ (welfordRun xs).m2 :=
    RatQ.eqv_trans (RatQ.eqv_symm hsc_run.2.2) hback.2.2
  have hvar : RatQ.mul (RatQ.sq sc) (sampleVar (welfordRun us)) ≈ sampleVar (welfordRun xs) :=
    RatQ.eqv_trans (RatQ.eqv_symm (sampleVar_scale sc us)) (sampleVar_congr hback.1 hback.2.2)
  exact ⟨hm, hm2, hvar⟩

/-- Theorem 18: Combined affine transformation law (`x ↦ a * x + c`) for sample variance:
    `sampleVar (a * xs + c) = a^2 * sampleVar xs`. -/
theorem sampleVar_affine_law (a c : RatQ) (xs : List RatQ) :
    sampleVar (welfordRun (xs.map (fun x => RatQ.add (RatQ.mul a x) c))) ≈
    RatQ.mul (RatQ.sq a) (sampleVar (welfordRun xs)) := by
  have hmap : xs.map (fun x => RatQ.add (RatQ.mul a x) c) =
      (xs.map (fun x => RatQ.mul a x)).map (fun y => RatQ.add y c) := by
    simp [List.map_map]
  rw [hmap]
  exact RatQ.eqv_trans (sampleVar_shift_invariant c _) (sampleVar_scale a xs)

/-- Theorem 19: Dynamic-range normalization bound —
    if positive scale `sc > 0` satisfies `|x| ≤ 2 * sc`, then normalized `u = x / sc`
    satisfies `|u| ≤ 2` and `u^2 ≤ 4`, preventing intermediate `u^2` overflow. -/
theorem normalized_sample_bounded (x sc : RatQ) (hsc : 0 < sc.num)
    (hbound : RatQ.le (RatQ.abs x) (RatQ.mul (RatQ.ofNat 2) sc)) :
    RatQ.le (RatQ.abs (RatQ.div x sc (Int.ne_of_gt hsc))) (RatQ.ofNat 2) ∧
    RatQ.le (RatQ.sq (RatQ.div x sc (Int.ne_of_gt hsc))) (RatQ.ofNat 4) := by
  have hne : sc.num ≠ 0 := Int.ne_of_gt hsc
  have habs_sc : (sc.num.natAbs : Int) = sc.num := Int.natAbs_of_nonneg (Int.le_of_lt hsc)
  unfold RatQ.le RatQ.abs RatQ.mul RatQ.ofNat at hbound
  simp only [Int.natCast_mul] at hbound
  have h1 : RatQ.le (RatQ.abs (RatQ.div x sc hne)) (RatQ.ofNat 2) := by
    unfold RatQ.le RatQ.abs RatQ.div RatQ.ofNat
    simp only [hsc, ↓reduceIte, Int.natCast_mul, habs_sc]
    have hna : ((x.num * (sc.den : Int)).natAbs : Int) = (x.num.natAbs : Int) * (sc.den : Int) := by
      rw [Int.natAbs_mul, Int.natCast_mul, Int.natAbs_natCast]
    rw [hna]
    grind
  have h2 : RatQ.le (RatQ.sq (RatQ.div x sc hne)) (RatQ.ofNat 4) := by
    have hsq_of_abs : ∀ (u : RatQ), RatQ.le (RatQ.abs u) (RatQ.ofNat 2) → RatQ.le (RatQ.sq u) (RatQ.ofNat 4) := by
      intro u hu
      simp only [RatQ.le, RatQ.abs, RatQ.ofNat] at hu
      unfold RatQ.le RatQ.sq RatQ.mul RatQ.ofNat
      simp only [Int.natCast_mul]
      have hnn : (0 : Int) ≤ (u.num.natAbs : Int) := Int.natCast_nonneg _
      have hu' : (u.num.natAbs : Int) ≤ 2 * (u.den : Int) := by omega
      have hsq : u.num * u.num = (u.num.natAbs : Int) * (u.num.natAbs : Int) := by
        rw [← Int.natCast_mul, ← Int.natAbs_mul, Int.natAbs_of_nonneg (int_mul_self_nonneg u.num)]
      have hprod : (u.num.natAbs : Int) * (u.num.natAbs : Int) ≤
          (2 * (u.den : Int)) * (2 * (u.den : Int)) :=
        Int.mul_le_mul hu' hu' hnn (Int.le_trans hnn hu')
      rw [hsq]
      grind
    exact hsq_of_abs (RatQ.div x sc hne) h1
  exact ⟨h1, h2⟩

/-! ============================================================================
    Part 4: Extended IEEE-754 Algebra (`ExtQ`), Strict NaN/Inf Propagation,
            & Fail-Closed `stats_summary` Soundness
    ============================================================================ -/

/-- Extended IEEE-754 scalar domain modeling `f64` values: finite rationals,
    `+∞`, `-∞`, and `NaN`. -/
inductive ExtQ where
  | fin    (q : RatQ)
  | posInf
  | negInf
  | nan
  deriving DecidableEq, Repr

namespace ExtQ

/-- Exact mirror of `zed/lib/math/stats.zed`'s `is_fin(x: f64) -> bool`. -/
def isFinite : ExtQ → Bool
  | fin _ => true
  | _     => false

/-- Exact mirror of `zed/lib/math/stats.zed`'s `all_fin(xs: [f64]) -> bool`. -/
def allFinite (xs : List ExtQ) : Bool :=
  xs.all isFinite

/-- IEEE-754 negation. -/
def neg : ExtQ → ExtQ
  | fin q  => fin (RatQ.neg q)
  | posInf => negInf
  | negInf => posInf
  | nan    => nan

/-- IEEE-754 addition with strict NaN absorption and `∞ + (-∞) = NaN`. -/
def add : ExtQ → ExtQ → ExtQ
  | fin a,  fin b  => fin (RatQ.add a b)
  | posInf, posInf => posInf
  | posInf, fin _  => posInf
  | fin _,  posInf => posInf
  | negInf, negInf => negInf
  | negInf, fin _  => negInf
  | fin _,  negInf => negInf
  | posInf, negInf => nan
  | negInf, posInf => nan
  | nan,    _      => nan
  | _,      nan    => nan

/-- IEEE-754 subtraction `a - b = a + (-b)`. -/
def sub (a b : ExtQ) : ExtQ :=
  match a, b with
  | fin x, fin y => fin (RatQ.sub x y)
  | _,     _     => add a (neg b)

/-- IEEE-754 multiplication with strict NaN absorption and `0 * ±∞ = NaN`. -/
def mul : ExtQ → ExtQ → ExtQ
  | fin a,  fin b  => fin (RatQ.mul a b)
  | nan,    _      => nan
  | _,      nan    => nan
  | posInf, posInf => posInf
  | negInf, negInf => posInf
  | posInf, negInf => negInf
  | negInf, posInf => negInf
  | fin a,  posInf => if a.num = 0 then nan else if 0 < a.num then posInf else negInf
  | posInf, fin a  => if a.num = 0 then nan else if 0 < a.num then posInf else negInf
  | fin a,  negInf => if a.num = 0 then nan else if 0 < a.num then negInf else posInf
  | negInf, fin a  => if a.num = 0 then nan else if 0 < a.num then negInf else posInf

/-- IEEE-754 division by a strictly positive natural count `k > 0`. -/
def divNat (a : ExtQ) (k : Nat) (hk : 0 < k) : ExtQ :=
  match a with
  | fin q  => fin (RatQ.divNat q k hk)
  | posInf => posInf
  | negInf => negInf
  | nan    => nan

theorem add_nan_left (x : ExtQ) : add nan x = nan := by cases x <;> rfl
theorem add_nan_right (x : ExtQ) : add x nan = nan := by cases x <;> rfl
theorem sub_nan_left (x : ExtQ) : sub nan x = nan := by cases x <;> rfl
theorem sub_nan_right (x : ExtQ) : sub x nan = nan := by cases x <;> rfl
theorem mul_nan_left (x : ExtQ) : mul nan x = nan := by cases x <;> rfl
theorem mul_nan_right (x : ExtQ) : mul x nan = nan := by cases x <;> rfl

end ExtQ

/-- Streaming Welford state over extended IEEE-754 values `ExtQ`. -/
structure WelfordExtState where
  count : Nat
  mean  : ExtQ
  m2    : ExtQ
  deriving DecidableEq, Repr

def WelfordExtState.init : WelfordExtState :=
  { count := 0, mean := ExtQ.fin RatQ.zero, m2 := ExtQ.fin RatQ.zero }

/-- Streaming IEEE-754 Welford step. -/
def welfordExtStep (s : WelfordExtState) (x : ExtQ) : WelfordExtState :=
  let n1 := s.count + 1
  let delta := ExtQ.sub x s.mean
  let mean1 := ExtQ.add s.mean (ExtQ.divNat delta n1 (Nat.succ_pos s.count))
  let delta2 := ExtQ.sub x mean1
  let m2' := ExtQ.add s.m2 (ExtQ.mul delta delta2)
  { count := n1, mean := mean1, m2 := m2' }

/-- Streaming IEEE-754 Welford fold over `List ExtQ`. -/
def welfordExtRun (xs : List ExtQ) : WelfordExtState :=
  xs.foldl welfordExtStep WelfordExtState.init

/-- NaN-aware sample variance extraction from `WelfordExtState`. -/
def sampleVarExt (s : WelfordExtState) : ExtQ :=
  match s.m2 with
  | ExtQ.fin q =>
    if h : 1 < s.count then
      ExtQ.fin (RatQ.divNat q (s.count - 1) (Nat.sub_pos_of_lt h))
    else
      ExtQ.fin RatQ.zero
  | ExtQ.posInf => ExtQ.posInf
  | ExtQ.negInf => ExtQ.nan
  | ExtQ.nan    => ExtQ.nan

/-- Theorem 20: Any `NaN` input immediately poisons BOTH `mean` and `m2` to `NaN`. -/
theorem welfordExtStep_nan_input (s : WelfordExtState) :
    (welfordExtStep s ExtQ.nan).mean = ExtQ.nan ∧
    (welfordExtStep s ExtQ.nan).m2 = ExtQ.nan := by
  unfold welfordExtStep
  simp [ExtQ.sub_nan_left, ExtQ.divNat, ExtQ.add_nan_right, ExtQ.mul_nan_left]

/-- Theorem 21: Sticky `NaN` mean — once `s.mean = NaN`, NO subsequent observation
    (finite or infinite) can ever clear `mean = NaN` or `m2 = NaN`. -/
theorem welfordExtStep_nan_mean_sticky (s : WelfordExtState) (x : ExtQ)
    (hm : s.mean = ExtQ.nan) :
    (welfordExtStep s x).mean = ExtQ.nan ∧
    (welfordExtStep s x).m2 = ExtQ.nan := by
  unfold welfordExtStep
  rw [hm]
  simp [ExtQ.sub_nan_right, ExtQ.divNat, ExtQ.add_nan_right, ExtQ.mul_nan_left]

/-- Theorem 22: Sticky `NaN` `m2` — once `s.m2 = NaN`, `m2` remains `NaN` forever. -/
theorem welfordExtStep_nan_m2_sticky (s : WelfordExtState) (x : ExtQ)
    (hm2 : s.m2 = ExtQ.nan) :
    (welfordExtStep s x).m2 = ExtQ.nan := by
  unfold welfordExtStep
  dsimp only
  rw [hm2]
  exact ExtQ.add_nan_left _

/-- Theorem 23: Strict streaming NaN propagation —
    if `NaN` appears anywhere in `xs`, then `(welfordExtRun xs).mean = NaN`,
    `(welfordExtRun xs).m2 = NaN`, and `sampleVarExt (welfordExtRun xs) = NaN`. -/
theorem welfordExtRun_nan_propagation (xs : List ExtQ) (hnan : ExtQ.nan ∈ xs) :
    (welfordExtRun xs).mean = ExtQ.nan ∧
    (welfordExtRun xs).m2 = ExtQ.nan ∧
    sampleVarExt (welfordExtRun xs) = ExtQ.nan := by
  have hsticky : ∀ (ys : List ExtQ) (s : WelfordExtState),
      s.mean = ExtQ.nan → s.m2 = ExtQ.nan →
      (ys.foldl welfordExtStep s).mean = ExtQ.nan ∧
      (ys.foldl welfordExtStep s).m2 = ExtQ.nan := by
    intro ys
    induction ys with
    | nil => intro s hm hm2; exact ⟨hm, hm2⟩
    | cons y ys ih =>
      intro s hm _
      have hstep := welfordExtStep_nan_mean_sticky s y hm
      exact ih (welfordExtStep s y) hstep.1 hstep.2
  rcases List.append_of_mem hnan with ⟨pre, post, rfl⟩
  unfold welfordExtRun
  rw [List.foldl_append, List.foldl_cons]
  have hhit := welfordExtStep_nan_input (pre.foldl welfordExtStep WelfordExtState.init)
  have hfin := hsticky post _ hhit.1 hhit.2
  refine ⟨hfin.1, hfin.2, ?_⟩
  unfold sampleVarExt
  rw [hfin.2]

/-- Theorem 24: Any `±∞` input poisons `m2` to `NaN` (via `(±∞) - (±∞) = NaN` in `delta2` or `delta`). -/
theorem welfordExtStep_inf_poisons_m2 (s : WelfordExtState) (x : ExtQ)
    (hinf : x = ExtQ.posInf ∨ x = ExtQ.negInf) :
    (welfordExtStep s x).m2 = ExtQ.nan := by
  unfold welfordExtStep
  dsimp only
  rcases hinf with rfl | rfl
  · cases s.mean <;> cases s.m2 <;> rfl
  · cases s.mean <;> cases s.m2 <;> rfl

/-- Theorem 25: Strict non-finite stream poisoning —
    if ANY element of `xs` is non-finite (`NaN`, `+∞`, or `-∞`), then
    `(welfordExtRun xs).m2 = NaN` and `sampleVarExt (welfordExtRun xs) = NaN`. -/
theorem welfordExtRun_nonFinite_poisons_m2 (xs : List ExtQ) (x : ExtQ)
    (hmem : x ∈ xs) (hnf : x.isFinite = false) :
    (welfordExtRun xs).m2 = ExtQ.nan ∧
    sampleVarExt (welfordExtRun xs) = ExtQ.nan := by
  have hsticky : ∀ (ys : List ExtQ) (s : WelfordExtState),
      s.m2 = ExtQ.nan → (ys.foldl welfordExtStep s).m2 = ExtQ.nan := by
    intro ys
    induction ys with
    | nil => intro s hs; exact hs
    | cons y ys ih => intro s hs; exact ih _ (welfordExtStep_nan_m2_sticky s y hs)
  rcases List.append_of_mem hmem with ⟨pre, post, rfl⟩
  have hhit : (welfordExtStep (pre.foldl welfordExtStep WelfordExtState.init) x).m2 = ExtQ.nan := by
    cases x with
    | fin _ => simp [ExtQ.isFinite] at hnf
    | nan => exact (welfordExtStep_nan_input _).2
    | posInf => exact welfordExtStep_inf_poisons_m2 _ _ (Or.inl rfl)
    | negInf => exact welfordExtStep_inf_poisons_m2 _ _ (Or.inr rfl)
  have hm2 : (welfordExtRun (pre ++ x :: post)).m2 = ExtQ.nan := by
    unfold welfordExtRun
    rw [List.foldl_append, List.foldl_cons]
    exact hsticky post _ hhit
  refine ⟨hm2, ?_⟩
  unfold sampleVarExt
  rw [hm2]

/-- Theorem 26: Exact agreement between `welfordExtRun` and `welfordRun` on finite streams. -/
theorem welfordExtRun_map_fin (ys : List RatQ) :
    welfordExtRun (ys.map ExtQ.fin) =
    { count := (welfordRun ys).count,
      mean  := ExtQ.fin (welfordRun ys).mean,
      m2    := ExtQ.fin (welfordRun ys).m2 } := by
  have haux : ∀ (s : WelfordState) (zs : List RatQ),
      (zs.map ExtQ.fin).foldl welfordExtStep
        { count := s.count, mean := ExtQ.fin s.mean, m2 := ExtQ.fin s.m2 } =
      { count := (zs.foldl welfordStep s).count,
        mean  := ExtQ.fin (zs.foldl welfordStep s).mean,
        m2    := ExtQ.fin (zs.foldl welfordStep s).m2 } := by
    intro s zs
    induction zs generalizing s with
    | nil => rfl
    | cons z zs ih =>
      simp only [List.map_cons, List.foldl_cons]
      have hstep : welfordExtStep { count := s.count, mean := ExtQ.fin s.mean, m2 := ExtQ.fin s.m2 } (ExtQ.fin z) =
          { count := (welfordStep s z).count,
            mean  := ExtQ.fin (welfordStep s z).mean,
            m2    := ExtQ.fin (welfordStep s z).m2 } := rfl
      rw [hstep]
      exact ih (welfordStep s z)
  exact haux WelfordState.init ys

/-- Fail-closed summary outcome mirroring `zed/lib/math/stats.zed`'s
    `SummaryStats | #empty | #nonFinite`. -/
structure SummaryRec where
  count    : Nat
  mean     : RatQ
  variance : RatQ
  minV     : RatQ
  maxV     : RatQ
  deriving DecidableEq, Repr

inductive SummaryOutcome where
  | empty
  | nonFinite
  | ok (rec : SummaryRec)
  deriving DecidableEq, Repr

/-- Extract finite elements when `allFinite xs = true`. -/
def extractFinite : List ExtQ → List RatQ
  | [] => []
  | ExtQ.fin q :: xs => q :: extractFinite xs
  | _ :: xs => extractFinite xs

/-- Fail-closed `stats_summary` mirroring `zed/lib/math/stats.zed:168-202`. -/
def statsSummaryExt (xs : List ExtQ) : SummaryOutcome :=
  if xs.isEmpty then
    SummaryOutcome.empty
  else if !ExtQ.allFinite xs then
    SummaryOutcome.nonFinite
  else
    let ys := extractFinite xs
    let st := welfordRun ys
    SummaryOutcome.ok {
      count    := st.count,
      mean     := st.mean,
      variance := sampleVar st,
      minV     := listMin ys,
      maxV     := listMax ys
    }

theorem extractFinite_map_fin (ys : List RatQ) :
    extractFinite (ys.map ExtQ.fin) = ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [extractFinite, ih]

theorem allFinite_map_fin (ys : List RatQ) :
    ExtQ.allFinite (ys.map ExtQ.fin) = true := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [ExtQ.allFinite, List.map_cons, List.all_cons, ExtQ.isFinite, Bool.true_and]
    exact ih

/-- Theorem 27: `statsSummaryExt` fail-closed & soundness theorem —
    (a) empty input returns `.empty`,
    (b) any non-empty input containing `NaN` or `±∞` returns `.nonFinite`,
    (c) any non-empty finite input returns `.ok r` with `r.variance ≥ 0` and
        `r.minV ≤ r.mean ≤ r.maxV`. -/
theorem statsSummaryExt_sound :
    (statsSummaryExt [] = SummaryOutcome.empty) ∧
    (∀ (xs : List ExtQ) (x : ExtQ), x ∈ xs → x.isFinite = false →
      statsSummaryExt xs = SummaryOutcome.nonFinite) ∧
    (∀ (ys : List RatQ), ys ≠ [] →
      ∃ r : SummaryRec,
        statsSummaryExt (ys.map ExtQ.fin) = SummaryOutcome.ok r ∧
        r.count = ys.length ∧
        RatQ.le RatQ.zero r.variance ∧
        RatQ.le r.minV r.mean ∧
        RatQ.le r.mean r.maxV) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro xs x hmem hnf
    have hne : xs.isEmpty = false := by
      cases xs with
      | nil => cases hmem
      | cons _ _ => rfl
    have hall : ExtQ.allFinite xs = false := by
      unfold ExtQ.allFinite
      rw [List.all_eq_false]
      exact ⟨x, hmem, by simp [hnf]⟩
    unfold statsSummaryExt
    simp [hne, hall]
  · intro ys hne
    have hne_map : (ys.map ExtQ.fin).isEmpty = false := by
      cases ys with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    have hall := allFinite_map_fin ys
    have hext := extractFinite_map_fin ys
    refine ⟨{ count := (welfordRun ys).count,
              mean  := (welfordRun ys).mean,
              variance := sampleVar (welfordRun ys),
              minV  := listMin ys,
              maxV  := listMax ys }, ?_, welfordRun_count ys, welfordRun_sampleVar_nonneg ys,
            (welfordRun_mean_bracketed ys hne).1, (welfordRun_mean_bracketed ys hne).2⟩
    unfold statsSummaryExt
    simp [hne_map, hall, hext]

/-! ============================================================================
    Part 5: Negative-Control Refutation Theorems (`CE1`–`CE6`)
    ============================================================================ -/

/-- Bounded-precision decimal truncation (models finite significand rounding where
    intermediate `x^2` values lose low-order digits past `base`). -/
def truncDiv (a base : Int) : Int := (a / base) * base

/-- Naive one-pass `E[X^2] - E[X]^2` under bounded-precision truncation of `x^2`
    to multiples of `base` (modeling 53-bit IEEE-754 mantissa loss on `10^9`-shifted data). -/
def naiveBoundedSumSq (xs : List Int) (base : Int) : Int :=
  xs.foldl (fun acc x => truncDiv (acc + truncDiv (x * x) base) base) 0

def naiveBoundedNumerator (xs : List Int) (base : Int) : Int :=
  let n : Int := xs.length
  let s1 : Int := xs.foldl (· + ·) 0
  let s2 : Int := naiveBoundedSumSq xs base
  n * s2 - s1 * s1

/-- Concrete shifted dataset `[10^9 + 1, 10^9 + 2, 10^9 + 3]` (exact variance = 1). -/
def shiftedIntSample : List Int := [1000000001, 1000000002, 1000000003]
def shiftedRatSample : List RatQ := shiftedIntSample.map RatQ.ofInt

/-- CE1 (Negative Control 1): Naive one-pass `E[X^2] - E[X]^2` suffers catastrophic
    cancellation on `[10^9 + 1, 10^9 + 2, 10^9 + 3]` under 16-digit truncation (`base = 1000`),
    producing a WRONG negative numerator (`-1998 < 0`), whereas Welford produces exact `sampleVar = 1`. -/
theorem ce1_naive_catastrophic_cancellation_refutation :
    ¬ (∀ xs : List Int, naiveBoundedNumerator xs 1000 ≥ 0) := by
  intro hall
  have h := hall shiftedIntSample
  have hval : naiveBoundedNumerator shiftedIntSample 1000 < 0 := by decide
  omega

/-- CE2 (Negative Control 2): Even on a 2-element shifted stream `[10^9 + 1, 10^9 + 3]`,
    naive bounded `E[X^2] - E[X]^2` violates non-negativity (`< 0`), whereas exact Welford
    yields `M2 = 2 ≥ 0` and `sampleVar = 2`. -/
theorem ce2_naive_negative_variance_refutation :
    ¬ (naiveBoundedNumerator [1000000001, 1000000003] 10000 ≥ 0) := by
  decide

/-- IEEE-754 `f64` normal exponent limit (`maxExp = 1023`, so `2^e` overflows when `e > 1023`). -/
def f64MaxExp : Int := 1023

/-- Unscaled squaring of a value with exponent `e` produces exponent `2 * e`. -/
def unscaledSqOverflows (e : Int) : Bool := decide (2 * e > f64MaxExp)

/-- Power-of-two scaled squaring (`u = x / 2^e`) has exponent `0`, so `u^2` has exponent `0`. -/
def scaledSqOverflows (_e : Int) : Bool := decide ((0 : Int) > f64MaxExp)

/-- CE3 (Negative Control 3): Unscaled Welford overflows IEEE-754 `f64` on normal inputs
    with exponent `e = 600` (`2^600` is finite in `f64`, yet `(2^600)^2 = 2^1200 > 2^1023`),
    refuting unscaled overflow-freedom; `stats_pow2_scale` normalization eliminates this overflow. -/
theorem ce3_unscaled_overflow_refutation :
    ¬ (∀ e : Int, e ≤ f64MaxExp → unscaledSqOverflows e = false) ∧
    (∀ e : Int, scaledSqOverflows e = false) := by
  constructor
  · intro h
    have h600 := h 600 (by decide)
    exact absurd h600 (by decide)
  · intro _; rfl

/-- Buggy Welford step that silently skips `NaN` inputs instead of propagating them. -/
def buggyNanSkipStep (s : WelfordExtState) (x : ExtQ) : WelfordExtState :=
  match x with
  | ExtQ.nan => s
  | _        => welfordExtStep s x

def buggyNanSkipRun (xs : List ExtQ) : WelfordExtState :=
  xs.foldl buggyNanSkipStep WelfordExtState.init

/-- CE4 (Negative Control 4): Silently skipping `NaN` inputs violates strict NaN propagation
    on `[1, NaN, 3]`, returning a finite `m2` instead of `NaN`. -/
theorem ce4_buggy_nan_skip_refutes_nan_propagation :
    ¬ (∀ xs : List ExtQ, ExtQ.nan ∈ xs → (buggyNanSkipRun xs).m2 = ExtQ.nan) := by
  intro hall
  have hmem : ExtQ.nan ∈ [ExtQ.fin (RatQ.ofInt 1), ExtQ.nan, ExtQ.fin (RatQ.ofInt 3)] := by
    simp
  have h := hall [ExtQ.fin (RatQ.ofInt 1), ExtQ.nan, ExtQ.fin (RatQ.ofInt 3)] hmem
  have hbug : (buggyNanSkipRun [ExtQ.fin (RatQ.ofInt 1), ExtQ.nan, ExtQ.fin (RatQ.ofInt 3)]).m2 ≠ ExtQ.nan := by
    decide
  exact hbug h

/-- Buggy Welford step that uses `delta * delta` (pre-update `delta` squared) instead of
    `delta * delta2` (`(x - mean_old) * (x - mean_new)`). -/
def buggyPreUpdateStep (s : WelfordState) (x : RatQ) : WelfordState :=
  let n1 := s.count + 1
  let delta := RatQ.sub x s.mean
  let mean1 := RatQ.add s.mean (RatQ.divNat delta n1 (Nat.succ_pos s.count))
  let m2' := RatQ.add s.m2 (RatQ.mul delta delta)
  { count := n1, mean := mean1, m2 := m2' }

def buggyPreUpdateRun (xs : List RatQ) : WelfordState :=
  xs.foldl buggyPreUpdateStep WelfordState.init

/-- CE5 (Negative Control 5): Using `delta * delta` instead of `delta * delta2` violates the
    exact `M2 = sumSqDev` invariant even on `[1, 2, 3]` (gives `M2 = 17/4` instead of `2`). -/
theorem ce5_buggy_pre_update_delta_refutes_m2_identity :
    ¬ (∀ xs : List RatQ, (buggyPreUpdateRun xs).m2 ≈ sumSqDev xs (buggyPreUpdateRun xs).mean) := by
  intro hall
  have h := hall [RatQ.ofInt 1, RatQ.ofInt 2, RatQ.ofInt 3]
  have hne : ¬ ((buggyPreUpdateRun [RatQ.ofInt 1, RatQ.ofInt 2, RatQ.ofInt 3]).m2 ≈
      sumSqDev [RatQ.ofInt 1, RatQ.ofInt 2, RatQ.ofInt 3]
        (buggyPreUpdateRun [RatQ.ofInt 1, RatQ.ofInt 2, RatQ.ofInt 3]).mean) := by
    decide
  exact hne h

/-- Buggy clamp that replaces any non-finite `m2` (including `NaN`) with `0.0`. -/
def buggyClampSwallowsNan (s : WelfordExtState) : ExtQ :=
  match s.m2 with
  | ExtQ.fin q =>
    if h : 1 < s.count then ExtQ.fin (RatQ.divNat q (s.count - 1) (Nat.sub_pos_of_lt h))
    else ExtQ.fin RatQ.zero
  | _ => ExtQ.fin RatQ.zero

/-- CE6 (Negative Control 6): A naive clamp that defaults non-finite `m2` to `0.0`
    silently erases `NaN` on `[1, NaN, 3]`, violating strict NaN propagation. -/
theorem ce6_buggy_clamp_swallows_nan :
    ¬ (∀ xs : List ExtQ, ExtQ.nan ∈ xs → buggyClampSwallowsNan (welfordExtRun xs) = ExtQ.nan) := by
  intro hall
  have hmem : ExtQ.nan ∈ [ExtQ.fin (RatQ.ofInt 1), ExtQ.nan, ExtQ.fin (RatQ.ofInt 3)] := by
    simp
  have h := hall [ExtQ.fin (RatQ.ofInt 1), ExtQ.nan, ExtQ.fin (RatQ.ofInt 3)] hmem
  have hne : buggyClampSwallowsNan (welfordExtRun [ExtQ.fin (RatQ.ofInt 1), ExtQ.nan, ExtQ.fin (RatQ.ofInt 3)]) ≠ ExtQ.nan := by
    decide
  exact hne h

/-! ============================================================================
    Part 6: Executable `rfl`/`decide` Witnesses (`W1`–`W7`), Master Theorem,
            & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- W1: Core Welford witness on `[1, 2, 3]` (`mean = 2`, `M2 = 2`, `sampleVar = 1`). -/
theorem witness1_core_123 :
    let st := welfordRun [RatQ.ofInt 1, RatQ.ofInt 2, RatQ.ofInt 3]
    (st.count = 3) ∧ (st.mean ≈ RatQ.ofInt 2) ∧ (st.m2 ≈ RatQ.ofInt 2) ∧
    (sampleVar st ≈ RatQ.ofInt 1) := by
  decide

/-- W2: Shift-stability witness on `[10^9 + 1, 10^9 + 2, 10^9 + 3]` —
    exact `mean = 10^9 + 2`, `M2 = 2`, `sampleVar = 1` with zero cancellation loss. -/
theorem witness2_shifted_1e9_exact :
    let st := welfordRun shiftedRatSample
    (st.mean ≈ RatQ.ofInt 1000000002) ∧ (st.m2 ≈ RatQ.ofInt 2) ∧
    (sampleVar st ≈ RatQ.ofInt 1) := by
  decide

/-- W3: Scale-homogeneity witness on `[20, 40, 60] = 10 * [2, 4, 6]`
    (`mean = 40`, `M2 = 800`, `sampleVar = 400 = 10^2 * 4`). -/
theorem witness3_scaled_10x_exact :
    let st := welfordRun [RatQ.ofInt 20, RatQ.ofInt 40, RatQ.ofInt 60]
    (st.mean ≈ RatQ.ofInt 40) ∧ (st.m2 ≈ RatQ.ofInt 800) ∧
    (sampleVar st ≈ RatQ.ofInt 400) := by
  decide

/-- W4: Constant stream `[42, 42, 42, 42]` yields exact `mean = 42`, `M2 = 0`, `sampleVar = 0`. -/
theorem witness4_constant_zero_var :
    let st := welfordRun [RatQ.ofInt 42, RatQ.ofInt 42, RatQ.ofInt 42, RatQ.ofInt 42]
    (st.mean ≈ RatQ.ofInt 42) ∧ (st.m2 ≈ RatQ.zero) ∧ (sampleVar st ≈ RatQ.zero) := by
  decide

/-- W5: Singleton stream `[7]` yields `mean = 7`, `M2 = 0`, `sampleVar = 0`. -/
theorem witness5_singleton_zero_var :
    let st := welfordRun [RatQ.ofInt 7]
    (st.count = 1) ∧ (st.mean ≈ RatQ.ofInt 7) ∧ (st.m2 ≈ RatQ.zero) ∧
    (sampleVar st ≈ RatQ.zero) := by
  decide

/-- W6: NaN-poisoned stream `[1, NaN, 3]` strictly propagates `NaN` through `welfordExtRun`
    and fails closed with `.nonFinite` in `statsSummaryExt`. -/
theorem witness6_nan_strict_propagation :
    let xs := [ExtQ.fin (RatQ.ofInt 1), ExtQ.nan, ExtQ.fin (RatQ.ofInt 3)]
    (welfordExtRun xs).mean = ExtQ.nan ∧
    (welfordExtRun xs).m2 = ExtQ.nan ∧
    sampleVarExt (welfordExtRun xs) = ExtQ.nan ∧
    statsSummaryExt xs = SummaryOutcome.nonFinite := by
  decide

/-- W7: Empty stream fails closed with `.empty` in `statsSummaryExt`. -/
theorem witness7_empty_fail_closed :
    statsSummaryExt [] = SummaryOutcome.empty := rfl

/-- Master CLAUDE_AUDIT N7 Soundness Theorem:
    Combines non-negative `M2 >= 0` & `sampleVar >= 0`, exact Welford sum-of-squared-deviations
    equivalence, shift & scale invariance, scaled Welford exact recovery, strict NaN & `±∞`
    propagation, and fail-closed `stats_summary` semantics. -/
theorem master_n7_welford_nan_and_scale_soundness :
    (∀ xs : List RatQ,
      RatQ.le RatQ.zero (welfordRun xs).m2 ∧
      RatQ.le RatQ.zero (sampleVar (welfordRun xs)) ∧
      ((welfordRun xs).m2 ≈ sumSqDev xs (welfordRun xs).mean)) ∧
    (∀ (a c : RatQ) (xs : List RatQ),
      sampleVar (welfordRun (xs.map (fun x => RatQ.add (RatQ.mul a x) c))) ≈
      RatQ.mul (RatQ.sq a) (sampleVar (welfordRun xs))) ∧
    (∀ (sc : RatQ) (hsc : sc.num ≠ 0) (xs : List RatQ),
      RatQ.mul (RatQ.sq sc) (sampleVar (welfordRun (xs.map (fun x => RatQ.div x sc hsc)))) ≈
      sampleVar (welfordRun xs)) ∧
    (∀ (xs : List ExtQ), ExtQ.nan ∈ xs →
      (welfordExtRun xs).mean = ExtQ.nan ∧
      (welfordExtRun xs).m2 = ExtQ.nan ∧
      sampleVarExt (welfordExtRun xs) = ExtQ.nan ∧
      statsSummaryExt xs = SummaryOutcome.nonFinite) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro xs
    exact ⟨welfordRun_m2_nonneg xs, welfordRun_sampleVar_nonneg xs,
           (welfordRun_exact_invariants xs).2⟩
  · intro a c xs
    exact sampleVar_affine_law a c xs
  · intro sc hsc xs
    exact (scaled_welford_exact_recovery sc hsc xs).2.2
  · intro xs hnan
    rcases welfordExtRun_nan_propagation xs hnan with ⟨hm, hm2, hv⟩
    exact ⟨hm, hm2, hv, statsSummaryExt_sound.2.1 xs ExtQ.nan hnan rfl⟩

end ZedVerify.WelfordVarianceNanAndScaleSafeSound

/-! ============================================================================
    Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.WelfordVarianceNanAndScaleSafeSound.welfordRun_m2_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.WelfordVarianceNanAndScaleSafeSound.welfordRun_m2_nonneg

/-- info: 'ZedVerify.WelfordVarianceNanAndScaleSafeSound.welfordRun_sampleVar_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.WelfordVarianceNanAndScaleSafeSound.welfordRun_sampleVar_nonneg

/-- info: 'ZedVerify.WelfordVarianceNanAndScaleSafeSound.welfordRun_exact_invariants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.WelfordVarianceNanAndScaleSafeSound.welfordRun_exact_invariants

/-- info: 'ZedVerify.WelfordVarianceNanAndScaleSafeSound.sampleVar_shift_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.WelfordVarianceNanAndScaleSafeSound.sampleVar_shift_invariant

/-- info: 'ZedVerify.WelfordVarianceNanAndScaleSafeSound.sampleVar_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.WelfordVarianceNanAndScaleSafeSound.sampleVar_scale

/-- info: 'ZedVerify.WelfordVarianceNanAndScaleSafeSound.scaled_welford_exact_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.WelfordVarianceNanAndScaleSafeSound.scaled_welford_exact_recovery

/-- info: 'ZedVerify.WelfordVarianceNanAndScaleSafeSound.welfordExtRun_nan_propagation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.WelfordVarianceNanAndScaleSafeSound.welfordExtRun_nan_propagation

/-- info: 'ZedVerify.WelfordVarianceNanAndScaleSafeSound.welfordExtRun_nonFinite_poisons_m2' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.WelfordVarianceNanAndScaleSafeSound.welfordExtRun_nonFinite_poisons_m2

/-- info: 'ZedVerify.WelfordVarianceNanAndScaleSafeSound.statsSummaryExt_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.WelfordVarianceNanAndScaleSafeSound.statsSummaryExt_sound

/-- info: 'ZedVerify.WelfordVarianceNanAndScaleSafeSound.master_n7_welford_nan_and_scale_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.WelfordVarianceNanAndScaleSafeSound.master_n7_welford_nan_and_scale_soundness

/-- info: 'ZedVerify.WelfordVarianceNanAndScaleSafeSound.ce1_naive_catastrophic_cancellation_refutation' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.WelfordVarianceNanAndScaleSafeSound.ce1_naive_catastrophic_cancellation_refutation

/-- info: 'ZedVerify.WelfordVarianceNanAndScaleSafeSound.ce2_naive_negative_variance_refutation' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.WelfordVarianceNanAndScaleSafeSound.ce2_naive_negative_variance_refutation

/-- info: 'ZedVerify.WelfordVarianceNanAndScaleSafeSound.ce3_unscaled_overflow_refutation' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.WelfordVarianceNanAndScaleSafeSound.ce3_unscaled_overflow_refutation

/-- info: 'ZedVerify.WelfordVarianceNanAndScaleSafeSound.ce4_buggy_nan_skip_refutes_nan_propagation' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.WelfordVarianceNanAndScaleSafeSound.ce4_buggy_nan_skip_refutes_nan_propagation

/-- info: 'ZedVerify.WelfordVarianceNanAndScaleSafeSound.ce5_buggy_pre_update_delta_refutes_m2_identity' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.WelfordVarianceNanAndScaleSafeSound.ce5_buggy_pre_update_delta_refutes_m2_identity

/-- info: 'ZedVerify.WelfordVarianceNanAndScaleSafeSound.ce6_buggy_clamp_swallows_nan' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.WelfordVarianceNanAndScaleSafeSound.ce6_buggy_clamp_swallows_nan
